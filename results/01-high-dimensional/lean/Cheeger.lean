import Shift
open MeasureTheory Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Shift

variable {X E : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [NormedAddCommGroup E] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → E}
  {ψ r : ℝ}

/-- The local form of the L¹ Cheeger bound needed here.
For a 1-Lipschitz function, the gradient norm vanishes on any open
region of local constancy and is at most one almost everywhere. -/
def Cheeger (μ : Measure X) (F : X → E) (ψ : ℝ) : Prop :=
  ∀ (f : E → ℝ), LipschitzWith 1 f → ∀ B : Set E, IsClosed B →
    (∀ z ∉ B, ∀ᶠ y in 𝓝 z, f y = f z) →
    ∃ t : ℝ, (∫ x, |f (F x)-t| ∂μ) ≤ ψ * μ.real (F ⁻¹' B)

/-- A function constant on each of two separated sets controls their
smaller mass via its deviation from *any* scalar center. -/
private theorem gap {A U : Set X} {g : X → ℝ} {l u t : ℝ} (hg : Continuous g)
    (ha : MeasurableSet A) (hu : MeasurableSet U) (hs : A ⊆ U)
    (hl : ∀ x ∈ A, g x = l) (hr : ∀ x ∉ U, g x = u) :
    (u-l) * min (μ.real A) (μ.real Uᶜ) ≤ ∫ x, |g x-t| ∂μ := by
  let f := A.indicator (fun _ => |l-t|)
  let h := Uᶜ.indicator (fun _ => |u-t|)
  have hf : Integrable f μ := (integrable_const _).indicator ha
  have hh : Integrable h μ := (integrable_const _).indicator hu.compl
  have hi : Integrable (fun x => |g x-t|) μ :=
    (hg.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ x, f x + h x ≤ |g x-t| := by
    intro x
    dsimp only [f,h]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_notMem (show x ∉ Uᶜ from not_not.mpr (hs hx)),
        hl x hx, add_zero]
    rw [indicator_of_notMem hx, zero_add]
    by_cases hy : x ∈ U
    · rw [indicator_of_notMem (show x ∉ Uᶜ from not_not.mpr hy)]
      exact abs_nonneg _
    rw [indicator_of_mem (show x ∈ Uᶜ from hy), hr x hy]
  have hint := integral_mono (hf.add hh) hi hpoint
  rw [integral_add' hf hh] at hint
  dsimp only [f,h] at hint
  rw [integral_indicator_const _ ha, integral_indicator_const _ hu.compl,
    smul_eq_mul, smul_eq_mul] at hint
  apply le_trans _ hint
  rw [mul_comm]
  have hlower : u-l ≤ |l-t| + |u-t| := by
    linarith [neg_le_abs (l-t), le_abs_self (u-t)]
  apply (mul_le_mul_of_nonneg_left hlower
    (le_min measureReal_nonneg measureReal_nonneg)).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

/-- The Cheeger inequality gives expansion in the image norm, exactly
at the required radius. A thin plateau at the inner end of the ramp
keeps the entire gradient region disjoint from the closed initial set. -/
theorem cheeger_expansion (hf : Continuous F) (hψ : 0 < ψ) (hr : 0 < r)
    (hc : Cheeger μ F ψ) : ImageExpansion μ F ψ r := by
  intro A hA
  let U := {y | ∃ x ∈ A, ‖F y - F x‖ ≤ r}
  change r / ψ * min (μ.real A) (μ.real Uᶜ) ≤ μ.real (U \ A)
  rcases A.eq_empty_or_nonempty with ha | ha
  · rw [ha, measureReal_empty, min_eq_left measureReal_nonneg, mul_zero]
    exact measureReal_nonneg
  let S := F '' A
  let d := fun z => infDist z S
  have hS : IsCompact S := hA.isCompact.image hf
  have hd : Continuous d := continuous_infDist_pt S
  have hu : U = {x | d (F x) ≤ r} := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      exact (infDist_le_dist_of_mem (show F y ∈ S from ⟨y,hy,rfl⟩)).trans
        (by rwa [dist_eq_norm])
    · intro hx
      obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hS.exists_infDist_eq_dist (ha.image F) (F x)
      exact ⟨y,hy,by rw [← dist_eq_norm, ← he]; exact hx⟩
  have hu' : MeasurableSet U := hu.symm ▸
    (isClosed_le (hd.comp hf) continuous_const).measurableSet
  have hsub : A ⊆ U := fun x hx => ⟨x,hx,by simpa using hr.le⟩
  have hzero (x : X) (hx : x ∈ A) : d (F x) = 0 :=
    infDist_zero_of_mem (show F x ∈ S from ⟨x,hx,rfl⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ hψ, mul_comm (μ.real (U \ A))]
  apply le_of_forall_pos_lt_add
  intro e he
  let l := min (e/2) r
  have hl : 0 < l := lt_min (by positivity) hr
  have hlr : l ≤ r := min_le_right _ _
  let f := fun z => min (max (d z) l) r
  let B := {z | l ≤ d z ∧ d z ≤ r}
  have hB : IsClosed B :=
    (isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)
  have hlip : LipschitzWith 1 f := ((lipschitz_infDist_pt S).max_const l).min_const r
  have hflat : ∀ z ∉ B, ∀ᶠ y in 𝓝 z, f y = f z := by
    intro z hz
    by_cases h : d z < l
    · filter_upwards [(hd.tendsto z).eventually (eventually_lt_nhds h)] with y hy
      dsimp only [f]
      rw [max_eq_right h.le, max_eq_right hy.le]
    have hu : r < d z := lt_of_not_ge fun hh => hz ⟨not_lt.mp h,hh⟩
    filter_upwards [(hd.tendsto z).eventually (eventually_gt_nhds hu)] with y hy
    dsimp only [f]
    rw [min_eq_right (hu.le.trans (le_max_left _ _)),
      min_eq_right (hy.le.trans (le_max_left _ _))]
  obtain ⟨t,ht⟩ := hc f hlip B hB hflat
  have hB' : F ⁻¹' B ⊆ U \ A := by
    intro x hx
    refine ⟨by rw [hu]; exact hx.2, ?_⟩
    intro hx'
    exact hl.not_ge (hzero x hx' ▸ (show l ≤ d (F x) from hx.1))
  have hA' : ∀ x ∈ A, f (F x) = l := by
    intro x hx
    dsimp only [f]
    rw [hzero x hx, max_eq_right hl.le, min_eq_left hlr]
  have hU' : ∀ x ∉ U, f (F x) = r := by
    intro x hx
    rw [hu] at hx
    exact min_eq_right ((lt_of_not_ge hx).le.trans (le_max_left _ _))
  have hgap := (gap (μ := μ) (t := t) (hlip.continuous.comp hf)
      hA.measurableSet hu' hsub hA' hU').trans
    (ht.trans (mul_le_mul_of_nonneg_left (measureReal_mono hB') hψ.le))
  have hle := mul_le_of_le_one_right hl.le
    ((min_le_left (μ.real A) (μ.real Uᶜ)).trans measureReal_le_one)
  linarith [show l ≤ e/2 from min_le_left _ _]

variable [NormedSpace ℝ E]

/-- The usual L¹ Cheeger inequality restricted to 1-Lipschitz tests.
The derivative norm is the ordinary Euclidean gradient norm in coordinates. -/
def CheegerL1 (μ : Measure X) (F : X → E) (ψ : ℝ) : Prop :=
  ∀ f : E → ℝ, LipschitzWith 1 f → ∃ t : ℝ,
    (∫ x, |f (F x)-t| ∂μ) ≤ ψ * ∫ x, ‖fderiv ℝ f (F x)‖ ∂μ

omit [CompactSpace X] in
theorem CheegerL1.localized (h : CheegerL1 μ F ψ) (hF : Continuous F)
    (hψ : 0 ≤ ψ) : Cheeger μ F ψ := by
  intro f hf B hB hflat
  obtain ⟨t,ht⟩ := h f hf
  refine ⟨t,ht.trans (mul_le_mul_of_nonneg_left ?_ hψ)⟩
  have hm := (hB.preimage hF).measurableSet
  rw [← integral_indicator_one hm]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    ((integrable_const (1:ℝ)).indicator hm)
  filter_upwards with x
  by_cases hx : F x ∈ B
  · rw [indicator_of_mem (show x ∈ F ⁻¹' B from hx)]
    exact norm_fderiv_le_of_lipschitz ℝ hf
  · rw [indicator_of_notMem (show x ∉ F ⁻¹' B from hx)]
    have he : f =ᶠ[𝓝 (F x)] Function.const E (f (F x)) := hflat _ hx
    rw [he.fderiv_eq, fderiv_const]
    simp

theorem CheegerL1.expansion (h : CheegerL1 μ F ψ) (hF : Continuous F)
    (hψ : 0 < ψ) (hr : 0 < r) : ImageExpansion μ F ψ r :=
  cheeger_expansion hF hψ hr (h.localized hF hψ.le)

end ConvexMix.Shift
