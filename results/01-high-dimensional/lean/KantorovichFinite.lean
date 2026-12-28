import KantorovichTests

/-!
# Finite-dimensional duality with prescribed marginal tests

The separating hyperplane may a priori have zero cost coefficient.
Two scalar integral comparisons force it to be strictly positive.
After division, the remaining coefficients define admissible continuous
potentials. This also treats empty test lists and zero primal bounds.
-/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Kantorovich
variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    {I : Type*} [Fintype I] {μ ν : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : ℝ}

omit [T2Space Z] [SecondCountableTopology Z] in
theorem coefficient_pos {a r : ℝ} {f g : Z → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : Z × Z → ℝ)
    (hs : (∫ x, f x ∂μ) + (∫ y, g y ∂ν) + a*A < r)
    (ht : ∀ x y : Z, ∀ b ≥ c (x,y), r < f x + g y + a*b) : 0 < a := by
  obtain ⟨x,hx⟩ := exists_le_integral
    (hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
  obtain ⟨y,hy⟩ := exists_le_integral
    (hg.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _))
  by_contra! ha
  have hu := ht x y (max A (c (x,y))) (le_max_right _ _)
  have hb := mul_le_mul_of_nonpos_left (le_max_left A (c (x,y))) ha
  linarith

omit [T2Space Z] [SecondCountableTopology Z] in
theorem eliminate_separator {a r : ℝ} {f g : Z → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : Z × Z → ℝ)
    (hs : (∫ x, f x ∂μ) + (∫ y, g y ∂ν) + a*A < r)
    (ht : ∀ x y : Z, ∀ b ≥ c (x,y), r < f x + g y + a*b)
    (hdual : ∀ F G : Z → ℝ, Continuous F → Continuous G →
      (∀ x y, F y - G x ≤ c (x,y)) → (∫ y, F y ∂ν) - (∫ x, G x ∂μ) ≤ A) : False := by
  have ha := coefficient_pos hf hg c hs ht
  have h := hdual (fun y => (r - g y)/a) (fun x => f x/a)
    ((continuous_const.sub hg).div_const _) (hf.div_const _) (by
      intro x y
      rw [← sub_div,div_le_iff₀ ha]
      linarith [ht x y _ le_rfl])
  have hi := hg.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  rw [integral_div, integral_sub (integrable_const _) hi, integral_const,
    probReal_univ, one_smul,integral_div, ← sub_div,div_le_iff₀ ha] at h
  linarith

/-- A single plan satisfies all finite marginal constraints and the
cost bound, for an arbitrary continuous cost on a compact product. -/
theorem finite_solution (F G : Z → I → ℝ)
    (hf : ∀ i, Continuous fun z => F z i) (hg : ∀ i, Continuous fun z => G z i)
    (c : Z × Z → ℝ) (hc : Continuous c)
    (hdual : ∀ f g : Z → ℝ, Continuous f → Continuous g →
      (∀ x y, f y - g x ≤ c (x,y)) → (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A) :
    ∃ P : ProbabilityMeasure (Z × Z),
      (∀ i, (∫ z, F z.1 i + G z.2 i ∂(P : Measure (Z × Z))) =
        (∫ x, F x i ∂μ) + (∫ y, G y i ∂ν)) ∧ (∫ z, c z ∂(P : Measure (Z × Z))) ≤ A := by
  let V := fun z : Z × Z => F z.1 + G z.2
  have hV (i : I) : Continuous fun z => V z i :=
    ((hf i).comp continuous_fst).add ((hg i).comp continuous_snd)
  have hfi (i) : Integrable (fun x => F x i) μ :=
    (hf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi (i) : Integrable (fun y => G y i) ν :=
    (hg i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let v := (∫ x, F x ∂μ) + (∫ y, G y ∂ν)
  suffices h : (v,A) ∈ epi V c by
    obtain ⟨P,hP,hcP⟩ := h
    refine ⟨P,fun i => ?_,hcP⟩
    have h := hP i
    simp only [v,V,Pi.add_apply,eval_integral hfi,eval_integral hgi] at h
    exact h
  by_contra hn
  obtain ⟨L,a,r,hr,he⟩ := separate hV hc hn
  apply eliminate_separator (a := a) (r := r)
    (L.continuous.comp (continuous_pi hf)) (L.continuous.comp (continuous_pi hg)) c _ _ hdual
  · simp only [Function.comp_apply,L.integral_comp_comm (Integrable.of_eval hfi),
      L.integral_comp_comm (Integrable.of_eval hgi)]
    rw [← map_add]
    exact hr
  · intro x y b hb
    simp only [Function.comp_apply]
    rw [← map_add]
    exact he (x,y) b hb

end ConvexMix.Kantorovich
