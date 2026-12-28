import PriceBudget
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Exponential control along one row of clipped negative prices

The tilt is 3/4. The chord slope divided by 3/4 is strictly smaller than
1.49. We use the rational enlargement directly so that the recombination
of all four rows is an identity. A row can see its own past without any
independence assumption across rows.
-/

open MeasureTheory Filter Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Price

theorem exp_three_quarters : Real.exp 0.75 < 1 + 0.75*1.49 := by
  have h := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)
  rw [← Real.exp_nat_mul] at h
  apply (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (show (4:ℕ) ≠ 0 by decide)).mp
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*0.75 = (3:ℕ)*1 by norm_num]
  exact h.trans (by norm_num)

theorem chord_price {x M : ℝ} (hM : 0 < M) (hx : x ∈ Icc 0 M) :
    Real.exp (0.75/M*x) ≤ 1 + (0.75/M*1.49)*x := by
  have h0 := div_nonneg hx.1 hM.le
  have h1 := (div_le_one hM).mpr hx.2
  have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (0.75:ℝ))
    (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [show 0.75/M*x = x/M*0.75 by ring]
  rw [show 0.75/M*1.49*x = (x/M)*(0.75*1.49) by ring]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left exp_three_quarters.le h0]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem pullback_weight {m : MeasurableSpace Ω} (hsub : m ≤ mΩ)
    {H Z z : Ω → ℝ} (hh : Measurable[m] H) (hZ : Integrable Z μ)
    (hhZ : Integrable (fun w => H w * Z w) μ) (hz : z =ᵐ[μ] μ[Z | m]) :
    Integrable (fun w => H w * z w) μ ∧
    (∫ w, H w * Z w ∂μ) = (∫ w, H w * z w ∂μ) := by
  have he : μ[H * Z | m] =ᵐ[μ] fun w => H w * z w := by
    refine (condExp_mul_of_stronglyMeasurable_left hh.stronglyMeasurable hhZ hZ).trans ?_
    filter_upwards [hz] with w hw
    rw [Pi.mul_apply,hw]
  refine ⟨integrable_condExp.congr he,?_⟩
  exact (integral_condExp hsub (μ := μ) (f := H*Z)).symm.trans (integral_congr_ae he)

theorem exponential_step {m : MeasurableSpace Ω} (hsub : m ≤ mΩ)
    {M : ℝ} (hM : 0 < M) {Z z R : Ω → ℝ}
    (hZ : Measurable[mΩ] Z) (hZb : ∀ w, Z w ∈ Icc 0 M)
    (hz : Measurable[m] z) (hmean : z =ᵐ[μ] μ[Z | m])
    (hr : Measurable[m] R) (hr₀ : ∀ w, 0 ≤ R w) (hi : Integrable R μ) :
    let T := fun w => R w * Real.exp (0.75/M * (Z w - 1.49*z w))
    Integrable T μ ∧ (∫ w, T w ∂μ) ≤ (∫ w, R w ∂μ) := by
  let : MeasurableSpace Ω := mΩ
  let c := 0.75/M * 1.49
  have hc : 0 ≤ c := by unfold c; positivity
  let H := fun w => R w * Real.exp (-(c * z w))
  have hm : Measurable[m] H :=
    hr.mul (Real.measurable_exp.comp (measurable_const.mul hz).neg)
  have h₀ (w) : 0 ≤ H w := mul_nonneg (hr₀ w) (Real.exp_pos _).le
  have h1 : 0 ≤ᵐ[μ] μ[Z | m] := condExp_nonneg (Eventually.of_forall fun w => (hZb w).1)
  have hI : Integrable H μ := by
    apply hi.mono (hm.mono hsub le_rfl).aestronglyMeasurable
    filter_upwards [hmean,h1] with w hw hw'
    have hzw : 0 ≤ z w := hw.symm ▸ hw'
    simp only [Real.norm_eq_abs,abs_of_nonneg (h₀ w),abs_of_nonneg (hr₀ w)]
    exact mul_le_of_le_one_right (hr₀ w)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hzw)))
  have hbound : ∀ᵐ w ∂μ, ‖Z w‖ ≤ M :=
    Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hZb w).1]; exact (hZb w).2
  have hIZ := hI.mul_bdd hZ.aestronglyMeasurable hbound
  obtain ⟨hIz,he⟩ := pullback_weight hsub hm (Integrable.of_bound hZ.aestronglyMeasurable M hbound)
    hIZ hmean
  let T := fun w => R w * Real.exp (0.75/M * (Z w - 1.49*z w))
  have ht (w) : T w ≤ H w + c*(H w * Z w) := by
    have e : T w = H w * Real.exp (0.75/M * Z w) := by
      dsimp [T,H,c]
      rw [mul_assoc,← Real.exp_add]
      ring_nf
    rw [e]
    exact (mul_le_mul_of_nonneg_left (chord_price hM (hZb w)) (h₀ w)).trans_eq
      (by unfold c; ring)
  have ht' (w) : H w + c*(H w * z w) ≤ R w := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*z w)) (h₀ w)
    have he' : H w * Real.exp (c*z w) = R w := by
      dsimp [H]
      rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
    linarith only [hh,he']
  have htM : Measurable[mΩ] T := (hr.mono hsub le_rfl).mul
    (Real.measurable_exp.comp (measurable_const.mul
      (hZ.sub (measurable_const.mul (hz.mono hsub le_rfl)))))
  have hU : Integrable (fun w => H w + c*(H w * Z w)) μ := hI.add (hIZ.const_mul c)
  have hV : Integrable (fun w => H w + c*(H w * z w)) μ := hI.add (hIz.const_mul c)
  have htI : Integrable T μ := by
    apply hU.mono' htM.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (show 0 ≤ T w from mul_nonneg (hr₀ w) (Real.exp_pos _).le)]
    exact ht w
  refine ⟨htI,(integral_mono htI hU ht).trans (le_trans ?_ (integral_mono hV hi ht'))⟩
  rw [integral_add hI (hIZ.const_mul c),integral_add hI (hIz.const_mul c),
    integral_const_mul,integral_const_mul,he]

def truncated (M r : ℝ) := min (max (-r) 0) M

variable {n : ℕ} {M : ℝ} {x z : Fin n → Ω → ℝ}

/-- A row label for each slot, and the information available immediately
before it. We require increasing information only within a given row.
The numbering may be any order respecting the chronology of each row. -/
structure RowHistory (μ : Measure Ω) (x z : Fin n → Ω → ℝ) (M : ℝ) where
  row : Fin n → Fin 4
  past : Fin n → MeasurableSpace Ω
  sub : ∀ i, past i ≤ mΩ
  mono : ∀ j i, j < i → row j = row i → past j ≤ past i
  seen : ∀ j i, j < i → row j = row i → Measurable[past i] (x j)
  predictable : ∀ i, Measurable[past i] (z i)
  mean : ∀ i, z i =ᵐ[μ] μ[fun w => truncated M (x i w) | past i]

theorem trunc_bounds (hM : 0 < M) (r : ℝ) : truncated M r ∈ Icc 0 M :=
  ⟨le_min (le_max_right _ _) hM.le,min_le_right _ _⟩

theorem trunc_meas {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun w => truncated M (g w)) :=
  (hg.neg.max measurable_const).min measurable_const

def score (M : ℝ) (x z : Fin n → Ω → ℝ) (s : Finset (Fin n)) (w : Ω) :=
  ∑ i ∈ s, 0.75/M * (truncated M (x i w) - 1.49*z i w)

namespace RowHistory

def W (H : RowHistory μ x z M) (r : Fin 4) : Ω → ℝ :=
  score M x z (Finset.univ.filter (fun i => H.row i = r))

theorem iterate (H : RowHistory μ x z M) (hM : 0 < M) (hx : ∀ i, Measurable (x i))
    (r : Fin 4) (s : Finset (Fin n)) (hr : ∀ i ∈ s, H.row i = r) :
    Integrable (fun w => Real.exp (score M x z s w)) μ ∧
    (∫ w, Real.exp (score M x z s w) ∂μ) ≤ 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp [score]
  | insert i s hlt ih =>
    have hi := hr i (Finset.mem_insert_self _ _)
    have hs (j) (hj : j ∈ s) := hr j (Finset.mem_insert_of_mem hj)
    have hmi (j) (hj : j ∈ s) : H.row j = H.row i := (hs j hj).trans hi.symm
    have hm : Measurable[H.past i] (fun w => Real.exp (score M x z s w)) := by
      apply Real.measurable_exp.comp
      exact Finset.measurable_sum s (fun j hj => measurable_const.mul
        ((trunc_meas (mΩ := H.past i) (H.seen j i (hlt j hj) (hmi j hj))).sub
          (measurable_const.mul ((H.predictable j).mono
            (H.mono j i (hlt j hj) (hmi j hj)) le_rfl))))
    obtain ⟨hint,hbound⟩ := ih hs
    obtain ⟨hu,hu'⟩ := exponential_step (H.sub i) hM (trunc_meas (hx i))
      (fun w => trunc_bounds hM (x i w)) (H.predictable i) (H.mean i) hm
      (fun _ => (Real.exp_pos _).le) hint
    have hni : i ∉ s := fun hn => (hlt i hn).false
    have he (w) : Real.exp (score M x z (insert i s) w) =
        Real.exp (score M x z s w) *
          Real.exp (0.75/M * (truncated M (x i w) - 1.49*z i w)) := by
      rw [score,Finset.sum_insert hni,add_comm,Real.exp_add]; rfl
    simp_rw [he]
    exact ⟨hu,hu'.trans hbound⟩

theorem moment (H : RowHistory μ x z M) (hM : 0 < M) (hx : ∀ i, Measurable (x i))
    (r : Fin 4) :
    Integrable (fun w => Real.exp (H.W r w)) μ ∧
    (∫ w, Real.exp (H.W r w) ∂μ) ≤ 1 :=
  H.iterate hM hx r _ fun _ hi => (Finset.mem_filter.mp hi).2

theorem score_int (H : RowHistory μ x z M) (hM : 0 < M) (hx : ∀ i, Measurable (x i))
    (r : Fin 4) : Integrable (H.W r) μ := by
  have hZ (i) : Integrable (fun w => truncated M (x i w)) μ := by
    apply Integrable.of_bound (trunc_meas (hx i)).aestronglyMeasurable M
    filter_upwards with w
    rw [Real.norm_eq_abs,abs_of_nonneg (trunc_bounds hM _).1]
    exact (trunc_bounds hM _).2
  have hz (i) : Integrable (z i) μ := integrable_condExp.congr (H.mean i).symm
  exact integrable_finsetSum (Finset.univ.filter (fun i => H.row i = r)) fun i _ =>
    ((hZ i).sub ((hz i).const_mul (1.49:ℝ))).const_mul (0.75/M)

omit [IsProbabilityMeasure μ] in
theorem recombine (H : RowHistory μ x z M) (hM : 0 < M)
    {m : Ω → ℝ} (ht : ∀ᵐ w ∂μ, m w = ∑ i, z i w) :
    ∀ᵐ w ∂μ, (∑ i, min (max (-x i w) 0) M) =
      1.49 * m w + M/0.75 * ∑ i, H.W i w := by
  filter_upwards [ht] with w hw
  rw [hw]
  unfold W score truncated
  rw [Finset.sum_fiberwise,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  field_simp
  ring

end RowHistory
end ConvexMix.Price
