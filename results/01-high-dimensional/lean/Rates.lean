import Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

/-- The candidate estimate with the exponents in the manuscript.
The average marginal here includes the rows that fail to balance. -/
def BlockEstimate (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b A : ℝ) : Prop :=
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
    ∃ L : Measure (Fin n → X), IsProbabilityMeasure L ∧
      L.real (success c n)ᶜ ≤ A / (d:ℝ)^6 ∧
      Close μ (A * (d:ℝ)^(-(1/8:ℝ))) (avg L) t

def rate (A : ℝ) (d : ℕ) := A * (d:ℝ)^(-(1/8:ℝ)) + 2 * Real.sqrt A / (d:ℝ)^2

theorem rate_zero (A : ℝ) : Tendsto (rate A) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp h
  have hq : Tendsto (fun d : ℕ => (d:ℝ)^2) atTop atTop := by
    simpa only [pow_two] using h.atTop_mul_atTop₀ h
  unfold rate
  simpa only [rate, Function.comp_def, mul_zero, add_zero] using
    (hp.const_mul A).add (hq.const_div_atTop (2 * Real.sqrt A))

theorem raw_from_blocks {μ : Measure X} {a b A : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hn : d ≤ n) (hn' : n ≤ 2*d+1) (h : BlockEstimate c n μ a b A) :
    Raw c n μ a b (rate A d) := by
  intro t ht hct bt
  obtain ⟨L, hL, h1, h2⟩ := h t ht hct bt
  have hk : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : (n:ℝ)-1 ≤ 2*d := sub_le_iff_le_add.mpr (by exact_mod_cast hn')
  have h0 := Real.rpow_pos_of_pos (show 0 < (d:ℝ) by positivity) (-(1/8:ℝ))
  refine ⟨L, hL, ?_, ?_⟩
  · calc
      _ ≤ (2*(d:ℝ))^2*(A/(d:ℝ)^6) :=
        mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hk) hk' 2) h1 measureReal_nonneg
          (sq_nonneg _)
      _ = (2*Real.sqrt A/(d:ℝ)^2)^2 := by
        rw [div_pow, mul_pow 2 (Real.sqrt A), Real.sq_sqrt hA.le]
        field_simp
      _ ≤ (rate A d)^2 := pow_le_pow_left₀ (by positivity)
        (le_add_of_nonneg_left (mul_nonneg hA.le h0.le)) 2
  · exact fun s hs => (h2 s hs).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) measureReal_nonneg)

/-- End-to-end reduction to two analytic inputs: the coupled-block estimate
and a controlled replacement for failed marginals. -/
theorem high_from_blocks {a b A C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A) (hC : 0 ≤ C)
    (family : ∀ d, Set (Model d))
    (h : ∀ᶠ d in atTop, ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      BlockEstimate K.c k K.μ a b A ∧ Partners K.c k K.μ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K ∈ family d, ∀ ν : Measure K.X,
      IsProbabilityMeasure ν → Centered K.c ν → Band K.μ a b ν →
      ∀ n ≥ d+1, Mix K.c n ν := by
  apply high_from_raw ha hab hC family (rate A) (rate_zero A)
  filter_upwards [h, eventually_ge_atTop 1] with d h₁ hd
  have hd' : 0 < d := hd
  refine ⟨?_, fun K hK k hk hk' => ?_⟩
  · unfold rate
    exact add_pos_of_pos_of_nonneg
      (mul_pos hA (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)
  · obtain ⟨h₂,h₃⟩ := h₁ K hK k hk hk'
    exact ⟨raw_from_blocks hA hd' (by omega) hk' h₂,h₃⟩
end ConvexMix
