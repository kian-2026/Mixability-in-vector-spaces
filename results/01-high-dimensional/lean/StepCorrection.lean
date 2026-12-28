import LemmaSix
import ScheduleRecord
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-!
# Measurable one-step correction in a four-row schedule

The current residual itself records a failed row. Above the incoming
radius the output is the input, so the residual remains above every
subsequent radius. The capped square charge is then exactly one.
-/

section Scalar
variable {E : Type*} [NormedAddCommGroup E] {b c r : ℝ}

def charge (b : ℝ) (v : E) : ℝ := min 1 (‖v‖^2/b^2)

def fee (b c : ℝ) (v : E) : ℝ := if ‖v‖ ≤ b then c*‖v‖/b else 0

theorem charge_nonneg (b : ℝ) (v : E) : 0 ≤ charge b v :=
  le_min zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem charge_le (b : ℝ) (v : E) : charge b v ≤ 1 := min_le_left _ _

theorem charge_in (hb : 0 < b) {v : E} (hv : ‖v‖ ≤ b) :
    charge b v = ‖v‖^2/b^2 :=
  min_eq_right ((div_le_one (by positivity : 0 < b^2)).mpr
    (pow_le_pow_left₀ (norm_nonneg _) hv _))

theorem charge_out (hb : 0 < b) {v : E} (hv : b < ‖v‖) :
    charge b v = 1 :=
  min_eq_left ((one_le_div (by positivity : 0 < b^2)).mpr
    (pow_le_pow_left₀ hb.le hv.le _))

theorem fee_bounds (hb : 0 < b) (hc : 0 ≤ c) (v : E) :
    0 ≤ fee b c v ∧ fee b c v ≤ c ∧ (fee b c v)^2 ≤ c^2*charge b v := by
  unfold fee
  split
  · rename_i hv
    refine ⟨by positivity,(div_le_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hv hc),?_⟩
    rw [charge_in hb hv,div_pow,mul_pow,mul_div_assoc]
  · exact ⟨le_rfl,hc,by simpa using mul_nonneg (sq_nonneg c) (charge_nonneg b v)⟩

theorem charge_continuous (b : ℝ) : Continuous (charge (E := E) b) :=
  continuous_const.min ((continuous_id.norm.pow 2).div_const _)

theorem fee_measurable [MeasurableSpace E] [BorelSpace E] (b c : ℝ) :
    Measurable (fee (E := E) b c) :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    ((measurable_const.mul measurable_id.norm).div_const _) measurable_const

end Scalar

section Joint
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {R : ProbabilityTheory.Kernel (E × X) X} [IsMarkovKernel R]

def joint (μ : Measure X) (R : ProbabilityTheory.Kernel (E × X) X) :=
  ProbabilityTheory.Kernel.const E μ ⊗ₖ R

instance joint_markov : IsMarkovKernel (joint μ R) := by
  unfold joint
  infer_instance

theorem joint_law (v : E) :
    joint μ R v = μ.compProd (R.comap (Prod.mk v) measurable_prodMk_left) := by
  ext S hs
  rw [joint,ProbabilityTheory.Kernel.compProd_apply hs,Measure.compProd_apply hs,
    ProbabilityTheory.Kernel.const_apply]
  rfl

theorem joint_fst (v : E) : (joint μ R v).fst = μ := by
  rw [joint_law,Measure.fst_compProd]

theorem joint_id {v : E} (h : ∀ x, R (v,x) = Measure.dirac x) :
    joint μ R v = μ.map (fun x => (x,x)) := by
  have he : R.comap (Prod.mk v) measurable_prodMk_left =
      ProbabilityTheory.Kernel.deterministic id measurable_id :=
    ProbabilityTheory.Kernel.ext fun x => (h x).trans
      (ProbabilityTheory.Kernel.deterministic_apply measurable_id x).symm
  rw [joint_law,he,Measure.compProd_deterministic]
  rfl

theorem band_of_increment {ν : Measure X} [IsProbabilityMeasure ν] {a : ℝ} {g : X → ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hg : ∀ᵐ x ∂μ, |g x| ≤ a)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (1+g x))) : Band μ (1-a) (1+a) ν := by
  have hl : ENNReal.ofReal (1-a) • μ ≤ ν := by
    rw [← withDensity_const,hν]
    apply withDensity_mono
    filter_upwards [hg] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hx).1])
  have hu : ν ≤ ENNReal.ofReal (1+a) • μ := by
    rw [← withDensity_const,hν]
    apply withDensity_mono
    filter_upwards [hg] with x hx
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hx).2])
  intro S _
  have hS : (ENNReal.ofReal (1+a) • μ) S ≠ ⊤ := by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hp := And.intro (ENNReal.toReal_mono (measure_ne_top _ _) (hl S))
    (ENNReal.toReal_mono hS (hu S))
  simpa only [Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1),ENNReal.toReal_ofReal (add_nonneg zero_le_one ha)]
    using hp

end Joint

/-- A correction reads one fresh input, using the current residual as
its only state. Both the conditional output law and the conditional
next-state estimate are recorded for every possible incoming residual. -/
structure Correction {E X : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [MeasurableSpace X] (μ : Measure X) (Y : X → E) (r b c : ℝ) where
  R : ProbabilityTheory.Kernel (E × X) X
  markov : IsMarkovKernel R
  hold : ∀ v : E, b < ‖v‖ → ∀ x, R (v,x) = Measure.dirac x
  band : ∀ v, Band μ (1-fee b c v) (1+fee b c v) (joint μ R v).snd
  drop : ∀ v, (∫ p, charge r (v-(Y p.2-Y p.1)) ∂joint μ R v) ≤ charge b v
  contraction : ∀ v : E, ‖v‖ ≤ b →
    (∫ p, ‖v-(Y p.2-Y p.1)‖^2/r^2 ∂joint μ R v) ≤ ‖v‖^2/b^2

attribute [instance] Correction.markov

end ConvexMix.Schedule
