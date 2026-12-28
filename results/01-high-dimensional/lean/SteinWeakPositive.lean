import SteinWeakIdentity

/-!
# Positivity and the Stein field on the original law

The common weak limit preserves positivity of each scalar quadratic
form. Checking a countable dense family gives one full-measure set
on which all the quadratic forms are nonnegative.
-/

open MeasureTheory Filter Matrix Set
open scoped RealInnerProductSpace Topology BoundedContinuousFunction Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Stein.Field
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → ProbabilityMeasure X} {μ : Measure X} [IsProbabilityMeasure μ]

omit [MetricSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
private theorem abs_continuous : Continuous (fun z : Lp ℝ 2 μ => |z|) := by
  have he : (fun z : Lp ℝ 2 μ => |z|) = fun z => Lp.posPart z + Lp.posPart (-z) := by
    funext z
    apply Lp.ext
    filter_upwards [Lp.coeFn_abs z,Lp.coeFn_add (Lp.posPart z) (Lp.posPart (-z)),
      Lp.coeFn_posPart z,Lp.coeFn_posPart (-z),Lp.coeFn_neg z] with x hx ha hp hn hm
    rw [hx,ha,Pi.add_apply,hp,hn,hm,Pi.neg_apply]
    rcases le_total 0 (z x) with h|h
    · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
  rw [he]
  exact Lp.continuous_posPart.add (Lp.continuous_posPart.comp continuous_neg)

theorem Weak.nonneg [μ.WeaklyRegular] {U : ℕ → X → ℝ} {u : X → ℝ} (h : Weak ν μ U u)
    (hp : ∀ n, ∀ᵐ x ∂(ν n : Measure X), 0 ≤ U n x) : ∀ᵐ x ∂μ, 0 ≤ u x := by
  let z := h.2.1.toLp u
  have he : (z : X → ℝ) =ᵐ[μ] u := h.2.1.coeFn_toLp
  have hh (f : X →ᵇ ℝ) : (∫ x, u x*f x ∂μ) ≤ ∫ x, u x*|f| x ∂μ := by
    refine le_of_tendsto_of_tendsto' (h.2.2 f) (h.2.2 |f|) ?_
    intro n
    apply integral_mono_ae ((h.1 n).integrable_mul (test_mem _ f))
      ((h.1 n).integrable_mul (test_mem _ |f|))
    filter_upwards [hp n] with x hx
    exact mul_le_mul_of_nonneg_left (le_abs_self (f x)) hx
  have hz : ⟪z,z⟫ ≤ ⟪z,|z|⟫ := by
    refine (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by norm_num)).induction_on
      (p := fun y => ⟪z,y⟫ ≤ ⟪z,|y|⟫) z
      (isClosed_le (continuous_const.inner continuous_id) (continuous_const.inner abs_continuous)) ?_
    intro f
    have ha : |BoundedContinuousFunction.toLp 2 μ ℝ f| =
        BoundedContinuousFunction.toLp 2 μ ℝ |f| := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_abs (BoundedContinuousFunction.toLp 2 μ ℝ f),
        BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
        BoundedContinuousFunction.coeFn_toLp 2 μ ℝ |f|] with x hx hy hw
      rw [hx,hy,hw]
      rfl
    rw [ha,pairing,pairing]
    rw [integral_congr_ae (he.mono fun x hx => congrArg (· * f x) hx),
      integral_congr_ae (he.mono fun x hx => congrArg (· * |f| x) hx)]
    exact hh f
  have heq : z = |z| := by
    have hnorm : ‖z - |z|‖^2 ≤ 0 := by
      rw [norm_sub_sq_real,norm_abs_eq_norm]
      rw [real_inner_self_eq_norm_sq] at hz
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (z - |z|)]))
  have ha : (z : X → ℝ) =ᵐ[μ] fun x => |z x| := by
    exact (congrArg (fun f : Lp ℝ 2 μ => (f : X → ℝ)) heq).eventuallyEq.trans (Lp.coeFn_abs z)
  filter_upwards [he,ha] with x hx hy
  exact hx ▸ hy.ge.trans' (abs_nonneg _)

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℝ

theorem Entries.positive [μ.WeaklyRegular] {T : ℕ → X → M} {U : X → M}
    (h : Entries ν μ T U) (hs : ∀ n, ∀ᵐ x ∂(ν n : Measure X), (T n x).PosSemidef) :
    ∀ᵐ x ∂μ, (U x).PosSemidef := by
  have hsym := h.symm (fun n => (hs n).mono fun _ hx => hx.isHermitian)
  have he (v : Fin d → ℝ) : ∀ᵐ x ∂μ, 0 ≤ star v ⬝ᵥ (U x) *ᵥ v := by
    have w : Weak ν μ (fun n x => star v ⬝ᵥ T n x *ᵥ v)
        (fun x => star v ⬝ᵥ U x *ᵥ v) := by
      have hw (i : Fin d) :
          Weak ν μ (fun n x => (T n x *ᵥ v) i) (fun x => (U x *ᵥ v) i) := by
        simpa only [Matrix.mulVec,dotProduct,mul_comm (v _)] using
          weak_sum (fun j => (h i j).const_mul (v j))
      exact weak_sum (fun i => (hw i).const_mul (star v i))
    exact w.nonneg fun n => (hs n).mono fun _ hx => (posSemidef_iff_dotProduct_mulVec.mp hx).2 v
  let a := TopologicalSpace.denseSeq (Fin d → ℝ)
  filter_upwards [hsym,ae_all_iff.mpr fun i => he (a i)] with x hx ha
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hx,?_⟩
  intro v
  apply (TopologicalSpace.denseRange_denseSeq (Fin d → ℝ)).induction_on
    (p := fun u => 0 ≤ star u ⬝ᵥ U x *ᵥ u) v _ ha
  exact isClosed_le continuous_const (by simp only [Matrix.mulVec,dotProduct]; fun_prop)

end ConvexMix.Stein.Field
