import Port435
import KantorovichInterface

/-!
# The noncompact quadratic dual principle via a countable compactification

Encode x by all coordinatewise clippings of x. Each finite-radius
cost is continuous on the compact product of boxes, with no tail
cost on the diagonal. The map is an embedding of measurable spaces.
After pulling back a coupling, dominated convergence recovers the
unbounded Euclidean cost.
-/

open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Kantorovich

abbrev ClipSpace (d : ℕ) := (n : ℕ) → Fin d → Icc (-(n:ℝ)) (n:ℝ)
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Z" => ClipSpace d

def clip (x : E) : Z :=
  fun n j => projIcc (-(n:ℝ)) (n:ℝ) (neg_le_self (by positivity)) (x j)

theorem clip_cont : Continuous (clip (d := d)) :=
  continuous_pi fun _ => continuous_pi fun i =>
    continuous_projIcc.comp (PiLp.continuous_apply 2 (fun _ => ℝ) i)

theorem clip_exact (x : E) {n : ℕ} (hn : ‖x‖ ≤ (n:ℝ)) (i : Fin d) :
    ((clip x n i : ℝ)) = x i := by
  have h : |x i| ≤ (n:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hn
  unfold clip
  rw [projIcc_of_mem _ (abs_le.mp h)]

theorem clip_embedding : MeasurableEmbedding (clip (d := d)) := by
  apply clip_cont.measurableEmbedding
  intro x y h
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
  apply PiLp.ext
  intro i
  rw [← clip_exact x ((le_max_left _ _).trans hn.le) i,
      ← clip_exact y ((le_max_right _ _).trans hn.le) i,h]

def clipCost (n : ℕ) (p : Z × Z) : ℝ :=
  ∑ i, ((p.1 n i:ℝ) - (p.2 n i:ℝ))^2

theorem clipCost_cont (n : ℕ) : Continuous (clipCost (d := d) n) := by
  unfold clipCost
  fun_prop

theorem clipCost_nn (n : ℕ) (p : Z × Z) : 0 ≤ clipCost n p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem clamp_contraction (x y n : ℝ) :
    |max (-n) (min n x) - max (-n) (min n y)| ≤ |x-y| := by
  rw [max_comm (-n),max_comm (-n)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  have h := abs_max_sub_max_le_abs (-x) (-y) (-n)
  rw [max_neg_neg,max_neg_neg,min_comm x,min_comm y,neg_sub_neg,neg_sub_neg,
    abs_sub_comm (min n y),abs_sub_comm y] at h
  exact h

theorem clipCost_le (n : ℕ) (x y : E) :
    clipCost n (clip x,clip y) ≤ ‖x-y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simp only [clip,coe_projIcc,PiLp.sub_apply,Real.norm_eq_abs]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (clamp_contraction _ _ _) _)

theorem clipCost_eventually (x y : E) :
    ∀ᶠ n : ℕ in atTop, clipCost n (clip x,clip y) = ‖x-y‖^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)] with n hx hy
  rw [EuclideanSpace.norm_sq_eq]
  simp only [clipCost,clip_exact x hx,clip_exact y hy,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

def undo : Z → E := (clip_embedding (d := d)).invFun
theorem undo_meas : Measurable (undo (d := d)) := clip_embedding.measurable_invFun
theorem undo_clip (x : E) : undo (clip x) = x := clip_embedding.leftInverse_invFun x

def decode (p : Z × Z) : E × E := (undo p.1,undo p.2)
theorem decode_meas : Measurable (decode (d := d)) :=
  (undo_meas.comp measurable_fst).prodMk (undo_meas.comp measurable_snd)

variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {P : Measure (ClipSpace d × ClipSpace d)}

theorem decode_marginal (h1 : P.fst = μ.map clip) (h2 : P.snd = ν.map clip) :
    (P.map decode).fst = μ ∧ (P.map decode).snd = ν := by
  have he : undo (d := d) ∘ clip = id := funext undo_clip
  constructor
  · rw [Measure.fst,Measure.map_map measurable_fst decode_meas]
    change P.map (undo ∘ Prod.fst) = μ
    rw [← Measure.map_map undo_meas measurable_fst, show P.map Prod.fst = μ.map clip from h1,
      Measure.map_map undo_meas clip_cont.measurable,he,Measure.map_id]
  · rw [Measure.snd,Measure.map_map measurable_snd decode_meas]
    change P.map (undo ∘ Prod.snd) = ν
    rw [← Measure.map_map undo_meas measurable_snd, show P.map Prod.snd = ν.map clip from h2,
      Measure.map_map undo_meas clip_cont.measurable,he,Measure.map_id]

theorem clip_range (μ : Measure E) :
    ∀ᵐ z ∂μ.map clip, z ∈ range clip := by
  apply (ae_map_iff clip_cont.measurable.aemeasurable clip_embedding.measurableSet_range).mpr
  exact Eventually.of_forall (fun _ => mem_range_self _)

theorem clip_pair_range (h1 : P.fst = μ.map clip) (h2 : P.snd = ν.map clip) :
    ∀ᵐ p ∂P, p.1 ∈ range clip ∧ p.2 ∈ range clip := by
  have h₁ := clip_range μ
  have h₂ := clip_range ν
  rw [← h1] at h₁
  rw [← h2] at h₂
  exact Eventually.and (ae_of_ae_map measurable_fst.aemeasurable h₁)
    (ae_of_ae_map measurable_snd.aemeasurable h₂)

theorem coupled_integrable {π : Measure (E × E)} (hπ : π.fst = μ) (hπ' : π.snd = ν)
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) :
    Integrable (fun p => ‖p.1-p.2‖^2) π := by
  have h1 : MeasurePreserving Prod.fst π μ := ⟨measurable_fst,hπ⟩
  have h2 : MeasurePreserving Prod.snd π ν := ⟨measurable_snd,hπ'⟩
  have h : MemLp (fun p => p.1-p.2) 2 π :=
    (hm.comp_measurePreserving h1).sub (hn.comp_measurePreserving h2)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem decode_limit (h1 : P.fst = μ.map clip) (h2 : P.snd = ν.map clip)
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) :
    Tendsto (fun n => ∫ z, clipCost n z ∂P) atTop
      (𝓝 (∫ p, ‖p.1-p.2‖^2 ∂P.map decode)) := by
  obtain ⟨hπ,hπ'⟩ := decode_marginal h1 h2
  have he : MeasurePreserving decode P (P.map decode) := ⟨decode_meas,rfl⟩
  have hi := he.integrable_comp_of_integrable (coupled_integrable hπ hπ' hm hn)
  have hc : Continuous (fun p : E × E => ‖p.1-p.2‖^2) := by fun_prop
  rw [integral_map decode_meas.aemeasurable hc.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (clipCost_cont n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [clip_pair_range h1 h2] with p hp
    obtain ⟨x,hx⟩ := hp.1
    obtain ⟨y,hy⟩ := hp.2
    rw [show p = (clip x,clip y) from Prod.ext hx.symm hy.symm]
    simp only [Function.comp_apply,decode,undo_clip,Real.norm_eq_abs,
      abs_of_nonneg (clipCost_nn n _)]
    exact clipCost_le n _ _
  · filter_upwards [clip_pair_range h1 h2] with p hp
    obtain ⟨x,hx⟩ := hp.1
    obtain ⟨y,hy⟩ := hp.2
    rw [show p = (clip x,clip y) from Prod.ext hx.symm hy.symm]
    simp only [decode,undo_clip]
    exact tendsto_nhds_of_eventually_eq (clipCost_eventually x y)

theorem static_of_compact (H : ∀ d : ℕ, CompactDual (ClipSpace d)) : Stein.StaticDual := by
  intro d _ μ ν hμ hν hm hn A hA
  have h₁ : IsProbabilityMeasure (μ.map clip) :=
    ConvexMix.probability_map clip_cont.measurable.aemeasurable
  have h₂ : IsProbabilityMeasure (ν.map clip) :=
    ConvexMix.probability_map clip_cont.measurable.aemeasurable
  have hdual (f g : ClipSpace d → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ x y, ∃ n, f y - g x ≤ clipCost n (x,y)) :
      (∫ y, f y ∂ν.map clip) - (∫ x, g x ∂μ.map clip) ≤ A := by
    rw [integral_map clip_cont.measurable.aemeasurable hf.aestronglyMeasurable,
      integral_map clip_cont.measurable.aemeasurable hg.aestronglyMeasurable]
    apply hA _ _ (hf.comp clip_cont) (hg.comp clip_cont)
    · obtain ⟨B,hB⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hf
      obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hg
      refine ⟨max 0 (max B C),le_max_left _ _,fun x => ?_⟩
      simp only [Function.comp_apply,← Real.norm_eq_abs]
      exact ⟨(hB _).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hC _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    · intro x y
      obtain ⟨n,hn⟩ := hfg (clip x) (clip y)
      exact hn.trans (clipCost_le n x y)
  obtain ⟨π,hπ,hx,hy,hc⟩ := H d _ _ h₁ h₂ A clipCost clipCost_cont clipCost_nn hdual
  obtain ⟨hx',hy'⟩ := decode_marginal hx hy
  have hπ' : IsProbabilityMeasure (π.map decode) :=
    ConvexMix.probability_map decode_meas.aemeasurable
  have hb := le_of_tendsto (decode_limit hx hy hm hn) (Eventually.of_forall hc)
  unfold transportSq
  apply iInf_le_of_le (π.map decode)
  apply iInf_le_of_le (show IsProbabilityMeasure (π.map decode) ∧
      (π.map decode).fst = μ ∧ (π.map decode).snd = ν ∧
      Integrable (fun z => ‖z.1-z.2‖^2) (π.map decode) from
      ⟨hπ',hx',hy',coupled_integrable hx' hy' hm hn⟩)
  exact EReal.coe_le_coe_iff.mpr hb

end ConvexMix.Kantorovich
