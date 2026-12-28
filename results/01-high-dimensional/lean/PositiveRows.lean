import VolumeRows

/-!
# The Gaussian row estimate in every positive dimension

The previously instantiated dynamic-dual interface was only requested in
dimension at least two. For the row estimate the compact-duality argument
and the smooth-potential tests work without this restriction. Apply the
bound to each test before passing to the limit of the approximations.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Stein Schedule.Gaussian ConvexMix.Group

variable {d l k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian E

namespace Stein
open ConvexMix.Kantorovich

/-- Combine the compactification in KantorovichLimit and the smooth
test construction in PotentialApprox, with no lower dimension cutoff. -/
theorem potential_transport {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) {A : ℝ}
    (hA : ∀ F : Potential d, (∫ x, F.φ 1 x ∂ν) - (∫ x, F.φ 0 x ∂μ) ≤ A) :
    transportSq μ ν ≤ (↑A : EReal) := by
  have h₁ : IsProbabilityMeasure (μ.map clip) := probability_map clip_cont.measurable.aemeasurable
  have h₂ : IsProbabilityMeasure (ν.map clip) := probability_map clip_cont.measurable.aemeasurable
  have hdual (f g : ClipSpace d → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ x y, ∃ n, f y - g x ≤ clipCost n (x,y)) :
      (∫ y, f y ∂ν.map clip) - (∫ x, g x ∂μ.map clip) ≤ A := by
    rw [integral_map clip_cont.aemeasurable hf.aestronglyMeasurable,
      integral_map clip_cont.aemeasurable hg.aestronglyMeasurable]
    obtain ⟨B,hB⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hf
    obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hg
    let c := (∫ x, f (clip x) ∂ν) - (∫ x, g (clip x) ∂μ)
    have hc : ContinuousAt (fun δ : ℝ => c/(1+δ)) 0 := by fun_prop (disch := norm_num)
    have ht : Tendsto (fun δ : ℝ => c/(1+δ)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
      simpa using hc.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine Approx.scaled_gap (atom_approx d) potential_join hδ
      (hf.comp clip_cont) (hg.comp clip_cont) (M := max B C) ?_ ?_ hA
    · intro x
      simp only [← Real.norm_eq_abs]
      exact ⟨(hB _).trans (le_max_left _ _),(hC _).trans (le_max_right _ _)⟩
    · intro x y
      obtain ⟨n,hxy⟩ := hfg (clip x) (clip y)
      exact hxy.trans (clipCost_le n x y)
  obtain ⟨π,hπ,hx,hy,hc⟩ := compact_dual (ClipSpace d) _ _ h₁ h₂ A
    clipCost clipCost_cont clipCost_nn hdual
  obtain ⟨hx',hy'⟩ := decode_marginal hx hy
  have hπ' : IsProbabilityMeasure (π.map decode) := probability_map decode_meas.aemeasurable
  have hb := le_of_tendsto (decode_limit hx hy hm hn) (Eventually.of_forall hc)
  unfold transportSq
  apply iInf_le_of_le (π.map decode)
  apply iInf_le_of_le (show IsProbabilityMeasure (π.map decode) ∧
      (π.map decode).fst = μ ∧ (π.map decode).snd = ν ∧
      Integrable (fun z => ‖z.1-z.2‖^2) (π.map decode) from
      ⟨hπ',hx',hy',coupled_integrable hx' hy' hm hn⟩)
  exact EReal.coe_le_coe_iff.mpr hb

/-- The clock estimate at a fixed potential, as in GaussAction. -/
theorem moving_gap {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {l : ℝ} (hl : 2000 ≤ l) (hm : MemLp id 2 μ) (hn : MemLp id 2 ν)
    (hv : SpeedBound μ ν l) (F : Potential d) :
    (∫ x, F.φ 1 x ∂ν) - (∫ x, F.φ 0 x ∂μ) ≤ (d:ℝ)/l * lengthG l ^ 2 := by
  let C := (d:ℝ)/l * lengthG l ^ 2
  let M (t : ℝ) := (∫ p, moving F l t p ∂μ.prod ν) - C*clock l t
  let D (t : ℝ) := (∫ p, movingD F l t p ∂μ.prod ν) - C*clockRate l t
  have hc : ContinuousOn M (Icc (0:ℝ) 1) := (moving_mean_cont hl F).sub
    (continuous_const.mul (clock_cont hl)).continuousOn
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt M (D t) t :=
    (moving_mean_deriv hl hm hn F t ht).sub ((clock_deriv hl t).hasDerivAt.const_mul C)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope M D zero_lt_one hc hd
  obtain ⟨Ω,m,ρ,p,hρ,hp,hw⟩ := hv t ht
  have hle : D t ≤ 0 := sub_nonpos.mpr (moving_action hl hm hn hp F ht hw)
  have h0 (p) : moving F l 0 p = F.φ 0 p.1 := by rw [moving,clock_zero,(endpoints p).1]
  have h1 (p) : moving F l 1 p = F.φ 1 p.2 := by rw [moving,clock_one hl,(endpoints p).2]
  simp only [M,h0,h1,integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,clock_zero,
    clock_one hl,mul_one,mul_zero,sub_zero,div_one] at he
  change _ ≤ C
  linarith only [he,hle]

end Stein

theorem SteinLimit.positive_transport {μ : Measure E} (h : SteinLimit μ) (hd : 1 ≤ d)
    (hm : MemLp id 2 μ) : RowTransport μ := by
  obtain ⟨hμ,ν,hν,hinput⟩ := h
  intro l hl
  let μ₀ : ProbabilityMeasure E := ⟨μ,hμ⟩
  let A := (d:ℝ)/l * lengthG l ^ 2
  have hl' : (2000:ℝ) ≤ l := by exact_mod_cast hl
  have hlim : Tendsto (fun i => sumLaw l (ν i)) atTop (𝓝 (sumLaw l μ₀)) :=
    ((sumLaw_continuous l).tendsto μ₀).comp hν
  have : IsProbabilityMeasure ((iid μ l).map normalizedSum) :=
    probability_map sum_cont.measurable.aemeasurable
  have ht : transportSq ((iid μ l).map normalizedSum) γ ≤ (↑A : EReal) := by
    apply potential_transport (sum_square_integrable hm l) gauss_mem
    intro F
    apply le_of_tendsto ((tendsto_const_nhds (x := ∫ x, F.φ 1 x ∂γ)).sub
      (F.tendsto_slice (by simp : (0:ℝ) ∈ Icc 0 1) hlim))
    filter_upwards with i
    obtain ⟨hi,hmi,T,hT,hs,hid,htr⟩ := hinput i
    have ibp := matrixIBP_of_symmetric hs hT hid
    have : IsProbabilityMeasure ((iid (ν i : Measure E) l).map normalizedSum) :=
      probability_map sum_cont.measurable.aemeasurable
    exact moving_gap hl' (sum_square_integrable hmi l) gauss_mem
      (sum_speed hl hmi hi hT hs (ibp.mean_eq_one hi) htr ibp) F
  apply lt_of_le_of_lt ht
  apply EReal.coe_lt_coe_iff.mpr
  have hc : lengthG l ^ 2 < 0.59 ^ 2 :=
    pow_lt_pow_left₀ (length_bound59 hl') (lengthG_pos hl').le (by norm_num)
  have hp : 0 < (d:ℝ)/l := by positivity
  exact (mul_lt_mul_of_pos_left hc hp).trans_eq (by ring)

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem volume_transport_positive (hd : 1 ≤ d) (hi : Geometry.Iso K.uniform (K.white L)) :
    RowTransport (K.uniform.map (K.white L)) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  apply (K.stein_limit L hi).positive_transport hd
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hc.aemeasurable).mpr
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _))

theorem lemma5_volume_positive (hd : 1 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hl : 2000 ≤ l) :
    ∃ Q : Measure (E × (Fin l → K.K)), IsProbabilityMeasure Q ∧
      Q.fst = stdGaussian E ∧ Q.snd = Measure.pi (fun _ : Fin l => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.2 - Real.sqrt l • z.1‖^2 ∂Q) ≤ 0.59^2*d :=
  K.gaussian_of_transport L (K.volume_transport_positive L hd hi) hl

theorem lemma5_pair_positive (hd : 1 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1) :
    ∃ P : Measure ((Fin l → K.K) × (Fin k → K.K)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => K.uniform) ∧
      P.snd = Measure.pi (fun _ : Fin k => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.1 + rowSum (K.white L) z.2‖^2 ∂P)/4 ≤ 0.35*d :=
  K.couple_white_rows L hi hl hk hdiff (K.volume_transport_positive L hd hi)

end Body
end ConvexMix
