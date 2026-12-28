import RowTransport
import SteinLimitDefs
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Stein Schedule.Gaussian ConvexMix.Group

/-!
# Passing the quantitative row estimate through weak limits

The bounded endpoint tests of the smooth transport dual are continuous
for weak convergence of both marginals. We keep the sharper closed
clock-length bound through this limit, and spend its strict numerical
slack only afterwards. Neither the coupling nor the Stein matrix must
be selected along a convergent subsequence.
-/

variable {d l k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian E

namespace Stein
namespace Potential

/-- Integrating the Hamilton--Jacobi inequality along a single chord. -/
theorem gap_le_cost (F : Potential d) (x y : E) :
    F.φ 1 y - F.φ 0 x ≤ ‖x-y‖^2 := by
  let u := fun t : ℝ => x + t • (y-x)
  let g := fun t => F.φ t (u t)
  let D := fun t => F.dt t (u t) + ∑ i, ⟪y-x,axis i⟫ * F.dx t i (u t)
  have hg : ContinuousOn g (Icc (0:ℝ) 1) :=
    F.cont.comp (f := fun t => (t,u t)) (by unfold u; fun_prop)
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt g (D t) t := by
    apply F.along t ht u (y-x)
    simpa only [one_smul,id_eq] using
      (((hasDerivAt_id t).smul_const (y-x)).const_add x)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g D zero_lt_one hg hd
  have h₀ : u 0 = x := by simp [u]
  have h₁ : u 1 = y := by simp [u]
  simp only [g,h₀,h₁,sub_zero,div_one] at he
  rw [← he,norm_sub_rev,← atom_parseval]
  have hsq : (∑ i, ⟪y-x,axis i⟫ * F.dx t i (u t)) ≤
      ∑ i, (⟪y-x,axis i⟫^2 + F.dx t i (u t)^2/4) := by
    apply Finset.sum_le_sum
    intro i _
    linarith only [sq_nonneg (⟪y-x,axis i⟫-F.dx t i (u t)/2)]
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hsq
  unfold D
  linarith only [hsq,F.subsolution t ht (u t)]

theorem gap_le_transport (F : Potential d) (μ ν : Measure E) :
    (↑((∫ y, F.φ 1 y ∂ν) - (∫ x, F.φ 0 x ∂μ)) : EReal) ≤ transportSq μ ν := by
  unfold transportSq
  refine le_iInf fun π => le_iInf fun h => ?_
  obtain ⟨hp,rfl,rfl,hi⟩ := h
  apply EReal.coe_le_coe_iff.mpr
  have h0 := Approx.slice_cont F (show (0:ℝ) ∈ Icc 0 1 by simp)
  have h1 := Approx.slice_cont F (show (1:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨B,_,hb,_⟩ := F.bounded
  have hX : Integrable (fun p : E × E => F.φ 0 p.1) π :=
    Integrable.of_bound (h0.comp continuous_fst).aestronglyMeasurable B
      (Eventually.of_forall fun p => hb _ (by simp) p.1)
  have hY : Integrable (fun p : E × E => F.φ 1 p.2) π :=
    Integrable.of_bound (h1.comp continuous_snd).aestronglyMeasurable B
      (Eventually.of_forall fun p => hb _ (by simp) p.2)
  rw [Measure.snd,Measure.fst,integral_map measurable_snd.aemeasurable h1.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable h0.aestronglyMeasurable,← integral_sub hY hX]
  exact integral_mono (hY.sub hX) hi (fun p => F.gap_le_cost _ _)

theorem tendsto_slice (F : Potential d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {ι : Type*} {l : Filter ι} {m : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hm : Tendsto m l (𝓝 μ)) :
    Tendsto (fun i => ∫ x, F.φ t x ∂(m i : Measure E)) l
      (𝓝 (∫ x, F.φ t x ∂(μ : Measure E))) := by
  obtain ⟨B,_,hb,_⟩ := F.bounded
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
    (BoundedContinuousFunction.ofNormedAddCommGroup _ (Approx.slice_cont F ht) B (hb t ht))

end Potential

/-- A transport bound is closed under simultaneous weak convergence of
its two probability marginals. Only the limit laws require L² moments. -/
theorem transport_limit (hd : 2 ≤ d) {ι : Type*} {l : Filter ι} [l.NeBot]
    {m n : ι → ProbabilityMeasure E} {μ ν : ProbabilityMeasure E}
    {a : ι → ℝ} {A : ℝ} (hm : Tendsto m l (𝓝 μ)) (hn : Tendsto n l (𝓝 ν))
    (ha : Tendsto a l (𝓝 A)) (hi : MemLp id 2 (μ : Measure E))
    (hj : MemLp id 2 (ν : Measure E))
    (h : ∀ᶠ i in l, transportSq (m i : Measure E) (n i : Measure E) ≤ (↑(a i) : EReal)) :
    transportSq (μ : Measure E) (ν : Measure E) ≤ (↑A : EReal) := by
  apply Kantorovich.static_dual.smooth d hd (μ : Measure E) (ν : Measure E) inferInstance inferInstance hi hj
  intro F
  refine le_of_tendsto_of_tendsto
    ((F.tendsto_slice (by simp : (1:ℝ) ∈ Icc 0 1) hn).sub
      (F.tendsto_slice (by simp : (0:ℝ) ∈ Icc 0 1) hm)) ha ?_
  filter_upwards [h] with i he
  exact EReal.coe_le_coe_iff.mp ((F.gap_le_transport (m i) (n i)).trans he)

def sumLaw (l : ℕ) (μ : ProbabilityMeasure E) : ProbabilityMeasure E :=
  (ProbabilityMeasure.pi (fun _ : Fin l => μ)).map normalizedSum

theorem sumLaw_continuous (l : ℕ) : Continuous (sumLaw (d := d) l) := by
  have hp : Continuous (fun μ : ProbabilityMeasure E =>
      ProbabilityMeasure.pi (fun _ : Fin l => μ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact (ProbabilityMeasure.continuous_map sum_cont).comp hp

theorem sum_square_integrable {μ : Measure E} [IsProbabilityMeasure μ]
    (hm : MemLp id 2 μ) (l : ℕ) : MemLp id 2 ((iid μ l).map normalizedSum) := by
  apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable sum_cont.aemeasurable).mpr
  exact (memLp_finsetSum Finset.univ (fun i _ => mem_slot hm (h := l) i)).const_smul
    (Real.sqrt l)⁻¹

end Stein

theorem SteinInput.closed_transport {μ : Measure E} [IsProbabilityMeasure μ] (h : SteinInput μ)
    (hd : 2 ≤ d) (hl : 2000 ≤ l) (hm : MemLp id 2 μ) (hi : Geometry.Iso μ id) :
    transportSq ((iid μ l).map normalizedSum) γ ≤
      (↑((d:ℝ)/l * lengthG l ^ 2 : ℝ) : EReal) := by
  have : IsProbabilityMeasure ((iid μ l).map normalizedSum) :=
    probability_map sum_cont.measurable.aemeasurable
  obtain ⟨T,hT,hs,hid,htr⟩ := h
  have ibp := matrixIBP_of_symmetric hs hT hid
  exact moving_transport hd (by exact_mod_cast hl) (sum_square_integrable hm l) gauss_mem
    (sum_speed hl hm hi hT hs (ibp.mean_eq_one hi) htr ibp)

/-- A fixed bound for the Gaussian rotation clock survives passage to
the limit. Only then is it rounded up to the 0.59 row constant. -/
theorem SteinLimit.transport {μ : Measure E} (h : SteinLimit μ) (hd : 2 ≤ d)
    (hm : MemLp id 2 μ) : RowTransport μ := by
  obtain ⟨hμ,ν,hν,hinput⟩ := h
  intro l hl
  let μ₀ : ProbabilityMeasure E := ⟨μ,hμ⟩
  let G : ProbabilityMeasure E := ⟨γ,inferInstance⟩
  let A := (d:ℝ)/l * lengthG l ^ 2
  have hlim : Tendsto (fun i => sumLaw l (ν i)) atTop (𝓝 (sumLaw l μ₀)) :=
    ((sumLaw_continuous l).tendsto μ₀).comp hν
  have ht : transportSq ((iid μ l).map normalizedSum) γ ≤ (↑A : EReal) := by
    refine transport_limit hd hlim (tendsto_const_nhds (x := G)) (tendsto_const_nhds (x := A))
      (sum_square_integrable hm l) gauss_mem ?_
    filter_upwards with i
    obtain ⟨hi,hmi,hsi⟩ := hinput i
    exact hsi.closed_transport hd hl hmi hi
  apply lt_of_le_of_lt ht
  apply EReal.coe_lt_coe_iff.mpr
  have hl' : (2000:ℝ) ≤ l := by exact_mod_cast hl
  have hc : lengthG l ^ 2 < 0.59 ^ 2 :=
    pow_lt_pow_left₀ (length_bound59 hl') (lengthG_pos hl').le (by norm_num)
  have hp : 0 < (d:ℝ)/l := by positivity
  exact (mul_lt_mul_of_pos_left hc hp).trans_eq (by ring)

variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem SteinLimit.row_transport (hd : 2 ≤ d)
    (h : SteinLimit (K.uniform.map (K.white L))) :
    RowTransport (K.uniform.map (K.white L)) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  apply h.transport hd
  exact (memLp_map_measure_iff continuous_id.aestronglyMeasurable hc.aemeasurable).mpr
    (hc.memLp_of_hasCompactSupport (.of_compactSpace _))

theorem Body.lemma5_rows_limit (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinLimit (K.uniform.map (K.white L)))
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1) :
    ∃ P : Measure ((Fin l → K.K) × (Fin k → K.K)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => K.uniform) ∧
      P.snd = Measure.pi (fun _ : Fin k => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.1 + rowSum (K.white L) z.2‖^2 ∂P)/4 ≤ 0.35*d :=
  K.couple_white_rows L hi hl hk hdiff (SteinLimit.row_transport K L hd h)

end ConvexMix

