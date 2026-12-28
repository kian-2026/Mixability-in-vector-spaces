import WhiteBall

/-!
# One-sided moments at a median

Use the conditional probability on the strictly positive half of the
projection. Its survival function is exactly twice the original survival
function with the threshold clipped from below at zero, including at
negative thresholds. The four-point inequality is preserved. The residual
life and layer-cake argument of WhiteBall now applies without an atom at
the origin in the conditional space.
-/
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Tail
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ}

theorem surv_antitone (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    Antitone (surv μ f) := fun _ _ h => measureReal_mono (fun _ hx => lt_of_le_of_lt h hx)

/-- Conditioning on positivity clips the thresholds in the four-point
form of log concavity. The two crossing cases use monotonicity. -/
theorem LC.positive_threshold (hc : LC μ f) {u v t : ℝ} (huv : u ≤ v) (ht : 0 ≤ t) :
    surv μ f (max u 0) * surv μ f (max (v+t) 0) ≤
      surv μ f (max (u+t) 0) * surv μ f (max v 0) := by
  rcases le_total v 0 with hv | hv
  · rw [max_eq_right (huv.trans hv),max_eq_right hv,mul_comm (surv μ f 0)]
    exact mul_le_mul_of_nonneg_right
      (surv_antitone μ f (max_le_max (by linarith) le_rfl)) measureReal_nonneg
  rw [max_eq_left hv,max_eq_left (add_nonneg hv ht)]
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu,max_eq_left (add_nonneg hu ht)]
    exact hc u v t huv ht
  rw [max_eq_right hu]
  have h := hc 0 v t hv ht
  rw [zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (surv_antitone μ f (max_le (by linarith) ht)) measureReal_nonneg)

omit [IsProbabilityMeasure μ] in
theorem conditional_surv (hm : Measurable f) (t : ℝ) :
    let s := {x | 0 < f x}
    let ρ := (2:ℝ≥0∞) • μ.comap (Subtype.val : s → X)
    surv ρ (fun x => f x.val) t = 2 * surv μ f (max t 0) := by
  let s := {x | 0 < f x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have he : Subtype.val '' {x : s | t < f x.val} = {x | max t 0 < f x} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact max_lt (show t < f y.val from hy) (show 0 < f y.val from y.property)
    · intro hx
      obtain ⟨ht,h0⟩ := max_lt_iff.mp (show max t 0 < f x from hx)
      exact ⟨⟨x,h0⟩,ht,rfl⟩
  change (((2:ℝ≥0∞) • μ.comap (Subtype.val : s → X)) {x : s | t < f x.val}).toReal =
    2 * (μ {x | max t 0 < f x}).toReal
  rw [Measure.smul_apply,smul_eq_mul,
    (MeasurableEmbedding.subtype_coe hs).comap_apply,he,ENNReal.toReal_mul,ENNReal.toReal_ofNat]

omit [IsProbabilityMeasure μ] in
theorem conditional_integral (hm : Measurable f) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
    let s := {x | 0 < f x}
    let ρ := (2:ℝ≥0∞) • μ.comap (Subtype.val : s → X)
    (∫ x, φ (f x.val) ∂ρ) = 2 * (∫ x, φ (max (f x) 0) ∂μ) := by
  let s := {x | 0 < f x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have he : (∫ x in s, φ (f x) ∂μ) = ∫ x, φ (max (f x) 0) ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx,max_eq_left (le_of_lt hx)]
    · rw [Set.indicator_of_notMem hx,max_eq_right (not_lt.mp hx),hφ]
  dsimp only
  rw [integral_smul_measure,ENNReal.toReal_ofNat,smul_eq_mul,
    integral_subtype_comap hs (fun x => φ (f x)),he]

/-- For a centered-at-median projection the second raw moment of its
positive part is at most four times the square of its first moment. -/
theorem median_moment (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) {M : ℝ} (hb : ∀ x, f x ≤ M) :
    (∫ x, (max (f x) 0)^2 ∂μ) ≤ 4 * (∫ x, max (f x) 0 ∂μ)^2 := by
  let s := {x | 0 < f x}
  let ρ := (2:ℝ≥0∞) • μ.comap (Subtype.val : s → X)
  let g := fun x : s => f x.val
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have hp : IsProbabilityMeasure ρ := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    simp only [ρ,Measure.smul_apply,smul_eq_mul,(MeasurableEmbedding.subtype_coe hs).comap_apply,
      image_univ,Subtype.range_coe,ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    change 2 * surv μ f 0 = 1
    rw [h0]
    norm_num
  have ht (t : ℝ) : surv ρ g t = 2 * surv μ f (max t 0) := conditional_surv hm t
  have hgc : LC ρ g := by
    intro u v t huv ht'
    rw [ht,ht,ht,ht]
    linarith only [hc.positive_threshold huv ht']
  have hgi : Integrable g ρ := by
    apply Integrable.comp_measurable _ measurable_subtype_coe
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      (MeasurableEmbedding.subtype_coe hs).map_comap,Subtype.range_coe]
    exact hi.integrableOn.smul_measure (by norm_num)
  have h := second_le_twice_mean_sq (f := g) (fun x => x.property) hgc
    (hm.comp measurable_subtype_coe) hgi (M := M) (fun x => hb x.val)
  have h1 : (∫ x, g x ∂ρ) = 2 * ∫ x, max (f x) 0 ∂μ :=
    conditional_integral hm id rfl
  have h2 : (∫ x, g x^2 ∂ρ) = 2 * ∫ x, (max (f x) 0)^2 ∂μ :=
    conditional_integral hm (fun x => x^2) (by norm_num)
  rw [h1,h2] at h
  linarith

omit [IsProbabilityMeasure μ] in
theorem surv_cap {M t : ℝ} (ht : t < M) :
    surv μ (fun x => min (f x) M) t = surv μ f t := by
  simp [surv,ht]

omit [IsProbabilityMeasure μ] in
theorem LC.cap (hc : LC μ f) (M : ℝ) : LC μ (fun x => min (f x) M) := by
  intro u v t huv ht
  by_cases h : v+t < M
  · rw [surv_cap (show u < M by linarith),surv_cap h,
      surv_cap (show u+t < M by linarith),surv_cap (show v < M by linarith)]
    exact hc u v t huv ht
  · have hz : surv μ (fun x => min (f x) M) (v+t) = 0 := by
      simp [surv,h]
    rw [hz,mul_zero]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- Bounded support can be dropped. Monotone convergence also proves
integrability of the second moment, so the displayed inequality does not
rely on a default integral value. -/
theorem median_moment_integrable (hc : LC μ f) (h0 : surv μ f 0 = 1/2)
    (hm : Measurable f) (hi : Integrable f μ) :
    Integrable (fun x => (max (f x) 0)^2) μ ∧
    (∫ x, (max (f x) 0)^2 ∂μ) ≤ 4 * (∫ x, max (f x) 0 ∂μ)^2 := by
  let g := fun (n : ℕ) x => min (f x) ((n:ℝ)+1)
  let v := fun (n : ℕ) x => (max (g n x) 0)^2
  let V := fun x => (max (f x) 0)^2
  let B := 4 * (∫ x, max (f x) 0 ∂μ)^2
  have hgm (n) : Measurable (g n) := hm.min measurable_const
  have hgi (n) : Integrable (g n) μ := hi.inf (integrable_const _)
  have hvm (n) : Measurable (v n) := ((hgm n).max measurable_const).pow_const _
  have hVm : Measurable V := (hm.max measurable_const).pow_const _
  have hvi (n) : Integrable (v n) μ := by
    apply (integrable_const (((n:ℝ)+1)^2)).mono' (hvm n).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ v n x from sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (min_le_right _ _) (by positivity)) _
  have hvb (n) : (∫ x, v n x ∂μ) ≤ B := by
    have ht : surv μ (g n) 0 = 1/2 :=
      (surv_cap (show (0:ℝ) < n+1 by positivity)).trans h0
    have hl := median_moment (hc.cap _) ht (hgm n) (hgi n) (fun x => min_le_right _ _)
    have hp : 0 ≤ (∫ x, max (g n x) 0 ∂μ) := integral_nonneg (fun _ => le_max_right _ _)
    have hh : (∫ x, max (g n x) 0 ∂μ) ≤ ∫ x, max (f x) 0 ∂μ :=
      integral_mono ((hgi n).sup (integrable_const _)) (hi.sup (integrable_const _))
        (fun _ => max_le_max (min_le_left _ _) le_rfl)
    exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hh 2) (by norm_num))
  have hlim : (fun x => ENNReal.ofReal (V x)) = fun x => ⨆ n, ENNReal.ofReal (v n x) := by
    funext x
    obtain ⟨n,hn⟩ := exists_nat_gt (f x)
    apply le_antisymm
    · apply le_iSup_of_le n
      simp [v,g,min_eq_left (show f x ≤ (n:ℝ)+1 by linarith),V]
    · exact iSup_le fun m => ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (min_le_left _ _) le_rfl) _)
  have hmono : Monotone fun n x => ENNReal.ofReal (v n x) := by
    intro i j hij x
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hij) 1)) le_rfl) _)
  have hle : (∫⁻ x, ENNReal.ofReal (V x) ∂μ) ≤ ENNReal.ofReal B := by
    rw [hlim,lintegral_iSup (fun n => (hvm n).ennreal_ofReal) hmono]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hvi n) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hvb n)
  have hnn : 0 ≤ᵐ[μ] V := Eventually.of_forall fun _ => sq_nonneg _
  exact ⟨⟨hVm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩,
    (integral_eq_lintegral_of_nonneg_ae hnn hVm.aestronglyMeasurable).le.trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hle)⟩

end ConvexMix.Tail
