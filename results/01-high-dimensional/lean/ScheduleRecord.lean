import ScheduleRows
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
From local conditional bounds to the row ledger of Proposition 2. The Markov
kernels here range over histories. The kernel and the history space may change
at each correction. No independence of distinct rows is used.
-/
open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : ProbabilityTheory.Kernel X Y} [IsMarkovKernel κ]
    {c h u p : ℝ} {xs : List ℝ}

/-- Conditional estimate (19) for one active history, using the displacement
law of this history. Its conditional mean need not be an independent draw. -/
theorem active {v : E} {s b r A : ℝ} {Δ : X → E}
    (hr : 0 < r) (hb : 0 < b) (rad : (b-s)^2+(A-1)*s^2 ≤ r^2)
    (hi : Integrable Δ μ) (hi₂ : Integrable (fun x => ‖Δ x‖^2) μ)
    (hm : ∫ x, Δ x ∂μ = (s/b) • v)
    (hs : ∫ x, ‖Δ x‖^2 ∂μ ≤ A * ‖(s/b) • v‖^2) :
    ∫ x, ‖v - Δ x‖^2/r^2 ∂μ ≤ ‖v‖^2/b^2 := by
  rw [integral_div]
  refine radius_contraction hb hr (sq_nonneg _) rad ?_
  have hinner := (hi.const_inner (𝕜 := ℝ) v).const_mul (2:ℝ)
  simp_rw [norm_sub_sq_real]
  have hi₃ : Integrable (fun x => ‖v‖^2 - 2*inner ℝ v (Δ x)) μ :=
    (integrable_const _).sub hinner
  rw [integral_add hi₃ hi₂,
    integral_sub (integrable_const _) hinner,integral_const_mul,integral_inner hi,
    integral_const,probReal_univ,one_smul,hm,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  apply (add_le_add le_rfl hs).trans_eq
  field_simp
  ring

omit [IsProbabilityMeasure μ] [IsMarkovKernel κ] in
/-- The conditional mean bound integrates to an unconditional one, also
when the output history lives on a different space. -/
theorem kernel_drop {V : X → ℝ} {W : Y → ℝ} (hi : Integrable V μ)
    (hj : Integrable W (κ ∘ₘ μ)) (h : ∀ᵐ x ∂μ, (∫ y, W y ∂κ x) ≤ V x) :
    (∫ y, W y ∂(κ ∘ₘ μ)) ≤ ∫ x, V x ∂μ := by
  have hi' : Integrable W ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by
    rwa [ProbabilityTheory.Kernel.comp_apply,ProbabilityTheory.Kernel.const_apply]
  have he := ProbabilityTheory.Kernel.integral_comp hi'
  rw [ProbabilityTheory.Kernel.comp_apply,ProbabilityTheory.Kernel.const_apply] at he
  rw [he]
  exact integral_mono_ae hi'.integral_comp hi h

/-- Integrate the predictable bound bᵢ² ≤ c² V before the next correction.
The argument uses a scalar square at the mean, avoiding an extra second
moment assumption on bᵢ. -/
theorem expected_cost {V g : X → ℝ} (hc : 0 ≤ c) (hi : Integrable V μ)
    (hn : 0 ≤ᵐ[μ] V) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, (g x)^2 ≤ c^2 * V x) :
    ∫ x, g x ∂μ ≤ c * Real.sqrt (∫ x, V x ∂μ) := by
  let m := ∫ x, g x ∂μ
  have hV := integral_nonneg_of_ae hn
  have hmul := hi.const_mul (c^2)
  have ht : (fun x => 2*m*g x) ≤ᵐ[μ] (fun x => c^2*V x + m^2) := by
    filter_upwards [h] with x hx
    linarith [sq_nonneg (g x-m)]
  have ha := integral_mono_ae (hg.const_mul _) (hmul.add (integrable_const _)) ht
  simp only [Pi.add_apply] at ha
  rw [integral_add hmul (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at ha
  apply (le_abs_self _).trans
  rw [← abs_of_nonneg (show 0 ≤ c * Real.sqrt (∫ x, V x ∂μ) by positivity),← sq_le_sq,
    mul_pow,Real.sq_sqrt hV]
  linarith only [ha]

omit [IsMarkovKernel κ] in
/-- One step of the row induction, with the cost measured on the history
before the step and the new normalized charge on the extended history. -/
theorem Record.advance {V g : X → ℝ} {W : Y → ℝ}
    (ledger : Record xs u (∫ x, V x ∂μ) h)
    (hc : 0 ≤ c) (hi : Integrable V μ) (hn : 0 ≤ᵐ[μ] V)
    (hg : Integrable g μ) (hcost : ∀ᵐ x ∂μ, (g x)^2 ≤ c^2 * V x)
    (hj : Integrable W (κ ∘ₘ μ)) (hdrop : ∀ᵐ x ∂μ, (∫ y, W y ∂κ x) ≤ V x) :
    Record (c::xs) u (∫ y, W y ∂(κ ∘ₘ μ)) ((∫ x, g x ∂μ)+h) :=
  .cons ledger (kernel_drop hi hj hdrop) (expected_cost hc hi hn hg hcost)

theorem Record.lower {p' : ℝ} (ledger : Record xs u p h) (hp : p' ≤ p) :
    Record xs u p' h := by
  cases ledger with
  | nil hu => exact .nil (hp.trans hu)
  | cons rest drop cost => exact .cons rest (hp.trans drop) cost

/-- The last two candidates consume no correction positions. Only their
joint conditional failure probability needs to be bounded by the charge. -/
theorem Record.terminal {V : X → ℝ} {A : Set Y}
    (ledger : Record xs u (∫ x, V x ∂μ) h) (hi : Integrable V μ) (hA : MeasurableSet A)
    (hj : ∀ᵐ x ∂μ, (κ x).real A ≤ V x) :
    Record xs u ((κ ∘ₘ μ).real A) h := by
  apply ledger.lower
  rw [← integral_indicator_one hA]
  have ha : Integrable (A.indicator (1 : Y → ℝ)) (κ ∘ₘ μ) := (integrable_const (1:ℝ)).indicator hA
  apply kernel_drop hi ha
  simpa only [integral_indicator_one hA] using hj

end ConvexMix.Schedule
