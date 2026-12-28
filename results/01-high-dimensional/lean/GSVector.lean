import ShiftScores

/-!
# From one-dimensional scores to exact changes of mean

The strict slack in both pairs of directional constants allows a finite
convex-hull argument. No compactness hypothesis about the class of scores
is needed. Scaling a score for a point on a slightly smaller sphere gives
the requested mean, including targets on the boundary of the unit ball.
-/

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace DirectionalScore
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X} [IsProbabilityMeasure μ] {F : X → E} {A B : ℝ}

/-- Vectors obtainable with fixed bounds on the centered density change. -/
def targets (μ : Measure X) (F : X → E) (A B : ℝ) : Set E :=
  {v | ∃ q : X → ℝ, Measurable q ∧ (∫ x, q x ∂μ) = 0 ∧ (∀ x, |q x| ≤ A) ∧
    (∫ x, q x ^ 2 ∂μ) ≤ B ^ 2 ∧ (∫ x, q x • F x ∂μ) = v}

private theorem score_int {g : X → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ A) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable A
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem score_sq_int {g : X → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ A) :
    Integrable (fun x => g x ^ 2) μ := by
  apply Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (A^2)
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

omit [IsProbabilityMeasure μ] in
private theorem score_vec_int (hf : Integrable F μ) {g : X → ℝ} (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ A) : Integrable (fun x => g x • F x) μ :=
  hf.bdd_smul A hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem combo_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) (x y : ℝ) :
    (a*x + b*y)^2 ≤ a*x^2 + b*y^2 := by
  calc
    _ ≤ (a*x + b*y)^2 + a*b*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = (a+b)*(a*x^2+b*y^2) := by ring
    _ = _ := by rw [hs,one_mul]

theorem convex_targets (hf : Integrable F μ) : Convex ℝ (targets μ F A B) := by
  rintro _ ⟨p, hp, hp0, hp1, hp2, rfl⟩ _ ⟨q, hq, hq0, hq1, hq2, rfl⟩ a b ha hb hs
  refine ⟨fun x => a*p x + b*q x,
    (measurable_const.mul hp).add (measurable_const.mul hq), ?_, ?_, ?_, ?_⟩
  · rw [integral_add ((score_int hp hp1).const_mul a) ((score_int hq hq1).const_mul b),
      integral_const_mul, integral_const_mul, hp0, hq0, mul_zero, mul_zero, add_zero]
  · intro x
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hp1 x) ha)
      (mul_le_mul_of_nonneg_left (hq1 x) hb)).trans
    rw [← add_mul, hs, one_mul]
  · have hi := (score_sq_int (μ := μ) hp hp1).const_mul a
    have hj := (score_sq_int (μ := μ) hq hq1).const_mul b
    have h := integral_mono_of_nonneg (f := fun x => (a*p x + b*q x)^2)
      (g := fun x => a*p x^2 + b*q x^2)
      (Eventually.of_forall fun _ => sq_nonneg _) (hi.add hj)
      (Eventually.of_forall fun x => combo_sq ha hb hs (p x) (q x))
    rw [integral_add hi hj, integral_const_mul, integral_const_mul] at h
    apply h.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hp2 ha)
      (mul_le_mul_of_nonneg_left hq2 hb)).trans
    rw [← add_mul, hs, one_mul]
  · simp_rw [add_smul, mul_smul]
    rw [integral_add (f := fun x => a • p x • F x) (g := fun x => b • q x • F x)
        ((score_vec_int hf hp hp1).smul a)
        ((score_vec_int hf hq hq1).smul b), integral_smul, integral_smul]

variable [FiniteDimensional ℝ E]

omit [IsProbabilityMeasure μ] in
/-- A finite family of realizable mean vectors already covers the smaller
ball by convex combinations. -/
theorem finite_targets (hf : Integrable F μ) (ha : 0 ≤ A)
    (hs : ∀ u : E, ‖u‖ = 1 → DirectionalScore μ (fun x => ⟪F x, u⟫) A B)
    {r : ℝ} (hr : r < 1) :
    ∃ t : Finset E, (t : Set E) ⊆ targets μ F A B ∧
      closedBall (0:E) r ⊆ convexHull ℝ (t : Set E) := by
  have hn : (targets μ F A B).Nonempty := by
    refine ⟨0, fun _ => 0, measurable_const, ?_, ?_, ?_, ?_⟩
    · simp
    · intro x; simpa using ha
    · simpa using sq_nonneg B
    · simp
  apply Shift.finite_directions hn
  intro u hu
  obtain ⟨q, hq, hq0, hq1, hq2, hp⟩ := hs u hu
  refine ⟨_, ⟨q, hq, hq0, hq1, hq2, rfl⟩, ?_⟩
  rw [← integral_inner (score_vec_int hf hq hq1)]
  simp only [real_inner_smul_right]
  simp_rw [real_inner_comm u] at hp
  exact hr.trans_le hp

/-- Scale the score obtained by convex interpolation at radius r to an
arbitrary prescribed target. -/
theorem realize (hf : Integrable F μ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ u : E, ‖u‖ = 1 → DirectionalScore μ (fun x => ⟪F x, u⟫) A B)
    {r α κ : ℝ} (hr : 0 < r) (hr' : r < 1) (hα : A ≤ α*r) (hκ : B ≤ κ*r) (w : E) :
    ∃ g : X → ℝ, Measurable g ∧ (∫ x, g x ∂μ) = 0 ∧ (∀ x, |g x| ≤ α*‖w‖) ∧
      (∫ x, g x ^ 2 ∂μ) ≤ (κ*‖w‖)^2 ∧ (∫ x, g x • F x ∂μ) = w := by
  by_cases hw : w = 0
  · exact ⟨fun _ => 0, measurable_const, by simp, by simp [hw], by simp [hw], by simp [hw]⟩
  have hw' := norm_pos_iff.mpr hw
  obtain ⟨t, ht, hc⟩ := finite_targets hf ha hs hr'
  let v := (r/‖w‖) • w
  have hv : v ∈ closedBall (0:E) r := by
    rw [mem_closedBall, dist_zero_right]
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw'.ne']
  obtain ⟨q, hq, hq0, hq1, hq2, hvq⟩ := convexHull_min ht (convex_targets hf) (hc hv)
  let c := ‖w‖/r
  have hcp : 0 ≤ c := by unfold c; positivity
  have hscale {x y : ℝ} (h : x ≤ y*r) : c*x ≤ y*‖w‖ := by
    apply (mul_le_mul_of_nonneg_left h hcp).trans
    unfold c
    field_simp
    exact le_rfl
  refine ⟨fun x => c*q x, measurable_const.mul hq, ?_, ?_, ?_, ?_⟩
  · rw [integral_const_mul, hq0, mul_zero]
  · intro x
    rw [abs_mul, abs_of_nonneg hcp]
    exact hscale ((hq1 x).trans hα)
  · simp_rw [mul_pow c]
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left hq2 (sq_nonneg c)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hcp hb) (hscale hκ) 2
  · simp_rw [mul_smul]
    rw [integral_smul, hvq]
    unfold v c
    rw [smul_smul, div_mul_div_cancel₀ hr.ne', div_self hw'.ne', one_smul]

end DirectionalScore

namespace Body
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- For either parameter pair in the density-change lemma there is a
centered perturbation realizing the entire vector w with both norm bounds.
No density positivity condition is needed until defining the new measure. -/
theorem score_shift (hi : Geometry.Iso K.uniform (K.white L)) {α κ : ℝ}
    (hp : α = 1.482 ∧ κ = 1.482 ∨ α = 6.3 ∧ κ = 1.04) (w : E) :
    ∃ g : K.K → ℝ, Measurable g ∧ (∫ x, g x ∂K.uniform) = 0 ∧
      (∀ x, |g x| ≤ α*‖w‖) ∧ (∫ x, g x ^ 2 ∂K.uniform) ≤ (κ*‖w‖)^2 ∧
      (∫ x, g x • K.white L x ∂K.uniform) = w := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hf : Integrable (K.white L) K.uniform :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact DirectionalScore.realize (r := 0.999999) hf (by norm_num) (by norm_num)
      (K.median_score_margin L hi) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w
  · exact DirectionalScore.realize (r := 0.999999) hf (by norm_num) (by norm_num)
      (K.truncated_score_margin L hi) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w

end Body
end ConvexMix
