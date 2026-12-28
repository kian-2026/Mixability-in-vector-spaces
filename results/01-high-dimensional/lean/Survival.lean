import Interior
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
namespace Tail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ}

def surv (μ : Measure X) (f : X → ℝ) (u : ℝ) := μ.real {i | u < f i}

/-- Four-point form of log concavity of the survival function. -/
def LC (μ : Measure X) (f : X → ℝ) : Prop :=
  ∀ u v h : ℝ, u ≤ v → 0 ≤ h →
    surv μ f u * surv μ f (v+h) ≤ surv μ f (u+h) * surv μ f v

theorem step (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (h2 : (∫ x, f x ^ 2 ∂μ) = 1) (hc : LC μ f) {u : ℝ} (hu : 0 ≤ u) :
    surv μ f (u+4) ≤ (1/3)*surv μ f u := by
  have hb := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun i => sq_nonneg (f i)) hi 4
  have hp : surv μ f 2 ≤ 1/4 := by
    have h : {i | 2 < f i} ⊆ {i | 4 ≤ f i ^ 2} := by
      intro i hi
      change 2 < f i at hi
      change 4 ≤ f i^2
      nlinarith
    unfold surv
    linarith [measureReal_mono (μ := μ) h]
  have hm : 3/4 ≤ surv μ f (-2) := by
    have h : {i | -2 < f i}ᶜ ⊆ {i | 4 ≤ f i ^ 2} := by
      intro i hi
      have hn : f i ≤ -2 := not_lt.mp hi
      change 4 ≤ f i^2
      nlinarith
    have hh := measureReal_mono (μ := μ) h
    rw [measureReal_compl (measurableSet_lt measurable_const hf),
      show μ.real univ = 1 by simp [Measure.real_def]] at hh
    unfold surv
    linarith
  have ht := hc (-2) u 4 (by linarith) (by norm_num)
  norm_num at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hp
    (show 0 ≤ surv μ f u from measureReal_nonneg), mul_le_mul_of_nonneg_right hm
    (show 0 ≤ surv μ f (u+4) from measureReal_nonneg)]

theorem tail (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (h2 : (∫ x, f x ^ 2 ∂μ) = 1) (hc : LC μ f) {s : ℝ} (hs : 0 ≤ s) :
    surv μ f s ≤ 2*Real.exp (-(1/8*s)) := by
  have hl (k : ℕ) : surv μ f (k*4) ≤ (1/3:ℝ)^k := by
    induction k with
    | zero => simp [surv, measureReal_le_one]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ']
      exact (step hf hi h2 hc (by positivity : (0:ℝ) ≤ k*4)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  let k := ⌊s/4⌋₊
  have hk : (k:ℝ) ≤ s/4 := Nat.floor_le (by positivity)
  have hk' : s/4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h0 : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0:ℝ) < 1/2) (by norm_num)).le.trans
      (by norm_num)
  have h1 : (1/3:ℝ) ≤ Real.exp (-(1/2)) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  calc
    _ ≤ surv μ f (k*4) := measureReal_mono (fun x h => lt_of_le_of_lt (by linarith : (k:ℝ)*4 ≤ s) h)
    _ ≤ _ := hl k
    _ ≤ Real.exp (-(1/2))^k := pow_le_pow_left₀ (by norm_num) h1 _
    _ ≤ Real.exp (1/2)*Real.exp (-(1/8*s)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

theorem tails_two (hf : Measurable f) (hi : Integrable (fun x => f x ^ 2) μ)
    (h2 : (∫ x, f x ^ 2 ∂μ) = 1) (hc : LC μ f) (hn : LC μ (fun x => -f x))
    {s : ℝ} (hs : 0 ≤ s) :
    μ.real {i | s < |f i|} ≤ 4*Real.exp (-(1/8*s)) := by
  have sub : {i | s < |f i|} ⊆ {i | s < f i} ∪ {i | s < -f i} := by
    intro i h
    change s < |f i| at h
    rcases le_total 0 (f i) with hi|hi
    · exact Or.inl (by rwa [abs_of_nonneg hi] at h)
    · exact Or.inr (by rwa [abs_of_nonpos hi] at h)
  have hh := tail hf.neg (by simpa only [neg_sq] using hi : Integrable (fun x => (-f x)^2) μ)
    (by simpa using h2) hn hs
  have hg := tail hf hi h2 hc hs
  apply ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans
  unfold surv at hh hg
  simp only [Pi.neg_apply] at hh
  linarith



theorem cap_mass (hf : Measurable f) (hfi : Integrable f μ)
    (hi : Integrable (fun x => f x ^ 2) μ)
    (h0 : (∫ x, f x ∂μ) = 0) (h2 : (∫ x, f x ^ 2 ∂μ) = 1)
    (hc : LC μ f) (hn : LC μ (fun x => -f x)) :
    (1/128:ℝ)^2 ≤ μ.real {i | f i ≤ -(1/128)} := by
  let G := fun x => max (|f x|-4) 0 ^ 2
  have hg : Integrable G μ := by
    refine hi.mono' (by unfold G; fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [G,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (max (|f x|-4) 0))]
    rw [← sq_abs (f x)]
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le (by linarith) (abs_nonneg _)
  have hb : (∫ x, G x ∂μ) ≤ 2/3 := by
    rw [hg.integral_eq_integral_meas_lt (Eventually.of_forall (fun x => sq_nonneg _))]
    let q := fun t : ℝ => μ.real {x | t < f x ^ 2}
    have hq : (∫ t in Ioi (0:ℝ), q t) = 1 :=
      (hi.integral_eq_integral_meas_lt (Eventually.of_forall fun x => sq_nonneg _)).symm.trans h2
    have hqi : Integrable q (volume.restrict (Ioi (0:ℝ))) := by
      by_contra hbad
      exact zero_ne_one ((integral_undef hbad).symm.trans hq)
    have he : (∫ t in Ioi (0:ℝ), 2/3*q t) = 2/3 := by
      rw [integral_const_mul,hq,mul_one]
    apply le_trans _ he.le
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
      (hqi.const_mul (2/3)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    let s := Real.sqrt t
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have e : s^2 = t := Real.sq_sqrt ht'
    have ht₁ := step hf hi h2 hc hs
    have ht₂ := step (f := fun x => -f x) (μ := μ) hf.neg (by simpa using hi)
      (by simpa using h2) hn hs
    have ht₃ : surv μ f s ≤ q t := by
      refine measureReal_mono ?_
      intro x hx
      change t < f x ^ 2
      change s < f x at hx
      nlinarith
    have ht₄ : surv μ (fun x => -f x) s ≤ q t := by
      refine measureReal_mono ?_
      intro x hx
      change t < f x ^ 2
      change s < -f x at hx
      nlinarith
    have sub : {x | t < G x} ⊆ {x | s+4 < f x} ∪ {x | s+4 < -f x} := by
      intro i hx
      have hlim : s < max (|f i|-4) 0 :=
        (Real.sqrt_lt' (by
          by_contra! h
          have hz := le_antisymm h (le_max_right _ _)
          change t < max (|f i|-4) 0 ^ 2 at hx
          rw [hz] at hx; linarith)).mpr hx
      have hy := (lt_max_iff.mp hlim).resolve_right (not_lt.mpr hs)
      rcases le_total 0 (f i) with hv|hv
      · rw [abs_of_nonneg hv] at hy
        left;change s+4 < f i;linarith
      · rw [abs_of_nonpos hv] at hy
        right;change s+4 < -f i;linarith
    change μ.real {x | t < G x} ≤ 2/3*q t
    apply ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans
    unfold surv at ht₁ ht₂ ht₃ ht₄
    linarith
  have hlim : 1/24 ≤ ∫ x, |f x| ∂μ := by
    have h := integral_mono hi ((hfi.abs.const_mul 8).add hg) (fun x => by
      change f x ^ 2 ≤ 8*|f x|+max (|f x|-4) 0 ^2
      rw [← sq_abs (f x)]
      rcases le_total (|f x|-4) 0 with he|he
      · rw [max_eq_right he]; nlinarith [abs_nonneg (f x)]
      · rw [max_eq_left he]; nlinarith)
    simp only [Pi.add_apply] at h
    rw [integral_add (hfi.abs.const_mul 8) hg,integral_const_mul] at h
    linarith
  let A := {i | f i ≤ -(1/128)}
  have hA : MeasurableSet A := measurableSet_le hf measurable_const
  let r := (1/128:ℝ)
  have hl := (hfi.abs.sub hfi).const_mul r
  have hu := (integrable_const (2*r^2) (μ := μ)).add (hi.const_mul (r^2))
  have hj : Integrable (A.indicator (1:X → ℝ)) μ := (integrable_const _).indicator hA
  have h := integral_mono hl (hu.add hj) (fun i => by
    change r*(|f i|-f i) ≤ 2*r^2 + r^2*f i^2 + A.indicator 1 i
    by_cases hh : i ∈ A
    · rw [indicator_of_mem hh,Pi.one_apply]
      change f i ≤ -(1/128) at hh
      rw [abs_of_nonpos (by linarith : f i ≤ 0)]
      nlinarith [sq_nonneg (r*f i+1)]
    · rw [indicator_of_notMem hh]
      have hx : -(1/128) < f i := not_le.mp hh
      unfold r
      rcases le_total 0 (f i) with he|he
      · rw [abs_of_nonneg he]; nlinarith
      · rw [abs_of_nonpos he]; nlinarith)
  have heq := integral_add hu hj
  simp only [Pi.add_apply] at heq
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [heq] at h
  rw [integral_const_mul,integral_sub hfi.abs hfi] at h
  rw [integral_add (integrable_const _) (hi.const_mul (r^2)),integral_const,
    integral_const_mul,integral_indicator_one hA, h0,h2] at h
  simp only [r,A,show μ.real univ = 1 by simp [Measure.real_def], one_smul] at h
  linarith
end Tail
end ConvexMix
