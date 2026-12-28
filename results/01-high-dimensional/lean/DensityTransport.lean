import DensityEnergy
import DensityContrast
import AttainCost

/-! Sharp change-of-density coupling, including the endpoint z = 1. -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath
open Stein
variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P G z : ℝ}

/-- The dual action is bounded by the energy of a quadratic time change. -/
theorem transport_upper (hd : 2 ≤ d) (hY : Continuous Y) (hp : 0 ≤ P)
    (hg : 0 ≤ G) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hP : Poincare μ Y P)
    (hG : Contrast μ ν G) (hlo : ENNReal.ofReal (1-z) • μ ≤ ν) :
    transportSq (μ.map Y) (ν.map Y) ≤ (↑(4*P*G/(1+Real.sqrt (1-z))^2 : ℝ) : EReal) := by
  have hm (ρ : Measure X) [IsProbabilityMeasure ρ] : MemLp id 2 (ρ.map Y) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hY.measurable.aemeasurable).mpr
      (hY.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.measurable.aemeasurable).mpr inferInstance
  apply Kantorovich.static_dual.smooth d hd _ _ (hi μ) (hi ν) (hm μ) (hm ν)
  intro F
  rw [integral_map hY.measurable.aemeasurable
        (Approx.slice_cont F (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).aestronglyMeasurable,
      integral_map hY.measurable.aemeasurable
        (Approx.slice_cont F (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)).aestronglyMeasurable]
  let q := Real.sqrt (1-z)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  let m (t : ℝ) := (1-weight q t)*mean μ Y F t + weight q t*mean ν Y F t
  let v (t : ℝ) := (1-weight q t)*drift μ Y F t + weight q t*drift ν Y F t +
    rate q t*(mean ν Y F t - mean μ Y F t)
  have hv (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt m (v t) t := by
    have hh := weight_deriv q t
    unfold m v
    convert (((hh.const_sub 1).mul (mean_deriv μ hY F ht)).add
      (hh.mul (mean_deriv ν hY F ht))) using 1
    ring
  have hw : ContinuousOn (weight q) (Icc (0:ℝ) 1) :=
    fun t _ => (weight_deriv q t).continuousAt.continuousWithinAt
  have hc : ContinuousOn m (Icc (0:ℝ) 1) :=
    ((continuousOn_const.sub hw).mul (mean_cont μ hY F)).add (hw.mul (mean_cont ν hY F))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope m v zero_lt_one hc hv
  simp only [m,weight_one hq,weight_zero,sub_zero,sub_self,zero_mul,one_mul,
    zero_add,add_zero,div_one] at he
  change mean ν Y F 1 - mean μ Y F 0 ≤ _
  rw [← he]
  obtain ⟨ha,hb⟩ := drift_estimates hY hlo hz1 F ht
  exact energy hp hg hz hz1 hq (Real.sq_sqrt (sub_nonneg.mpr hz1)) ht ha hb
    (mean_square hY hp hg hP hG F ht)

/-- Lemma 6, first assertion. The bound is attained by an actual probability
measure on the original pair of compact spaces. -/
theorem density_coupling (hd : 2 ≤ d) (hY : Continuous Y) (inj : Function.Injective Y)
    (hp : 0 ≤ P) (hP : Poincare μ Y P) {g : X → ℝ}
    (hg : MemLp g 2 μ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ᵐ x ∂μ, -z ≤ g x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (1 + g x))) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      (∫ p, ‖Y p.1 - Y p.2‖^2 ∂π) ≤ 4*P*(∫ x, g x ^ 2 ∂μ)/(1+Real.sqrt (1-z))^2 := by
  obtain ⟨hc,hlo⟩ := contrast_of_density hg hz hz1 hl hν
  exact attain hY inj (transport_upper hd hY hp (integral_nonneg fun _ => sq_nonneg _)
    hz hz1 hP hc hlo)
end ConvexMix.DensityPath
