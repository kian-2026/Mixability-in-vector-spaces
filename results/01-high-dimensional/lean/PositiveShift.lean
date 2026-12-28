import PositiveRows

/-!
# The two assertions of Lemma 6 without the dimension cutoff

Use the unrestricted smooth dual of PositiveRows in the quadratic
change of time from DensityTransport. The normalisation of the tilted
law, the score construction and the Borel selector are dimension free.
-/
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath
open Stein
variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P G z : ℝ}

theorem transport_upper_all (hY : Continuous Y) (hp : 0 ≤ P)
    (hg : 0 ≤ G) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hP : Poincare μ Y P)
    (hG : Contrast μ ν G) (hlo : ENNReal.ofReal (1-z) • μ ≤ ν) :
    transportSq (μ.map Y) (ν.map Y) ≤ (↑(4*P*G/(1+Real.sqrt (1-z))^2 : ℝ) : EReal) := by
  have hm (ρ : Measure X) [IsProbabilityMeasure ρ] : MemLp id 2 (ρ.map Y) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hY.measurable.aemeasurable).mpr
      (hY.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (ρ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y) := hi μ
  have : IsProbabilityMeasure (ν.map Y) := hi ν
  apply potential_transport (hm μ) (hm ν)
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

theorem lemma6_cost_positive (hY : Continuous Y) (inj : Function.Injective Y)
    (hp : 0 ≤ P) (hP : Poincare μ Y P) {g : X → ℝ} (hg : MemLp g 2 μ)
    (hg0 : (∫ x, g x ∂μ) = 0) (hz : 0 ≤ z) (hz1 : z ≤ 1) (hl : ∀ᵐ x ∂μ, -z ≤ g x) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.fst = μ ∧
      π.snd = μ.withDensity (fun x => ENNReal.ofReal (1 + g x)) ∧
      (∫ p, ‖Y p.1 - Y p.2‖^2 ∂π) ≤ 4*P*(∫ x, g x ^ 2 ∂μ)/(1+Real.sqrt (1-z))^2 := by
  have hn : 0 ≤ᵐ[μ] fun x => 1+g x := by
    filter_upwards [hl] with x hx
    change 0 ≤ 1+g x
    linarith
  have hi := hg.integrable (by norm_num)
  have : IsProbabilityMeasure (changed μ g) := by
    constructor
    unfold changed
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1+g x) ((integrable_const (1:ℝ)).add hi) hn,
      integral_add (integrable_const _) hi, hg0,integral_const,probReal_univ]
    simp
  obtain ⟨hC,hlo⟩ := contrast_of_density (ν := changed μ g) hg hz hz1 hl rfl
  exact attain (ν := changed μ g) hY inj (transport_upper_all (ν := changed μ g) hY hp (integral_nonneg fun _ => sq_nonneg _)
    hz hz1 hP hC hlo)

end ConvexMix.DensityPath

namespace ConvexMix.Body
open DensityPath
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {P α κ z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem lemma6_shift_positive (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hpair : α = 1.482 ∧ κ = 1.482 ∨ α = 6.3 ∧ κ = 1.04)
    (hz1 : z ≤ 1) :
    ∃ R : Kernel ({w : E // α*‖w‖ ≤ z} × K.K) K.K, IsMarkovKernel R ∧
      ∀ w, let π := K.uniform.compProd (R.comap (Prod.mk w) measurable_prodMk_left)
           IsProbabilityMeasure π ∧ π.fst = K.uniform ∧
           (∫ p, K.white L p.2 - K.white L p.1 ∂π) = w.val ∧
           (∫ p, ‖K.white L p.1 - K.white L p.2‖^2 ∂π) ≤
              (4*P*κ^2/(1+Real.sqrt (1-z))^2)*‖w.val‖^2 ∧
           ∃ g : K.K → ℝ, Measurable g ∧ (∫ x, g x ∂K.uniform) = 0 ∧
             (∀ᵐ x ∂K.uniform, |g x| ≤ α*‖w.val‖) ∧
             (∫ x, g x ^ 2 ∂K.uniform) ≤ (κ*‖w.val‖)^2 ∧
             π.snd = K.uniform.withDensity (fun x => ENNReal.ofReal (1 + g x)) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : Nonempty K.K := nonempty_of_isProbabilityMeasure K.uniform
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have ha : 0 ≤ α := by rcases hpair with h|h <;> linarith [h.1]
  have hinj : Function.Injective (K.white L) :=
    fun _ _ he => Subtype.ext (sub_left_inj.mp (L.injective he))
  have hstep (w : E) (hw : α*‖w‖ ≤ z) :
      ∃ π, TiltFeasible K.uniform (K.white L) α κ (stepCost P κ z) w π := by
    obtain ⟨g,hm,hg,hb,h2,hv⟩ := K.score_shift L hi hpair w
    have hz := (mul_nonneg ha (norm_nonneg w)).trans hw
    have hl : ∀ᵐ x ∂K.uniform, -z ≤ g x :=
      Eventually.of_forall fun x => (abs_le.mp ((hb x).trans hw)).1
    have hm2 : MemLp g 2 K.uniform := MemLp.of_bound hm.aestronglyMeasurable (α*‖w‖)
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
    obtain ⟨π,hπ,h1,hs,hcost⟩ := lemma6_cost_positive hc hinj hp hP hm2 hg hz hz1 hl
    refine ⟨π,hπ,h1,?_,?_,?_,?_⟩
    · rw [hs]
      exact (law_band hm hg (hw.trans hz1) hb).2
    · have ht := (contrast_of_density hm2 hz hz1 hl hs).1
      exact fun f cf => (ht f cf).trans
        (mul_le_mul_of_nonneg_right h2 (integral_nonneg fun _ => sq_nonneg _))
    · rw [hs]
      exact (changed_mean hc (K.white_center_vector L) hm (hw.trans hz1) hb).trans hv
    · exact hcost.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4*P))
        (sq_nonneg (1+Real.sqrt (1-z)))).trans_eq (by unfold stepCost; ring))
  obtain ⟨π,hm,hπ⟩ := measurable_tilt hc ha hz1 hstep
  let Q : Kernel {w : E // α*‖w‖ ≤ z} (K.K × K.K) := ⟨π,hm⟩
  have : IsMarkovKernel Q := ⟨fun w => (hπ w).1⟩
  refine ⟨Q.condKernel, inferInstance, ?_⟩
  intro w
  have heq : K.uniform.compProd (Q.condKernel.comap (Prod.mk w) measurable_prodMk_left) = Q w := by
    have hfirst : Q.fst w = K.uniform := (hπ w).2.1
    have hdis : (Q.fst.compProd Q.condKernel) w = Q w := by rw [Kernel.disintegrate]
    apply Eq.trans _ hdis
    ext S hs
    rw [Measure.compProd_apply hs, Kernel.compProd_apply hs, hfirst]
    rfl
  rw [heq]
  exact displacement hc (K.white_center_vector L) ha (w.property.trans hz1) (hπ w)

end ConvexMix.Body

