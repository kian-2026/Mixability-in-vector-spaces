import Poincare
import Cheeger
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Maps.Proper.Basic
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Shift
variable {X E : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsProbabilityMeasure μ]
  {F : X → E} {ψ : ℝ}

/-- The L¹ Cheeger inequality for locally Lipschitz tests. -/
def CheegerFull (μ : Measure X) (F : X → E) (ψ : ℝ) : Prop :=
  ∀ f : E → ℝ, LocallyLipschitz f → ∃ t : ℝ,
    (∫ x, |f (F x)-t| ∂μ) ≤ ψ * ∫ x, ‖fderiv ℝ f (F x)‖ ∂μ

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem CheegerFull.one (h : CheegerFull μ F ψ) : CheegerL1 μ F ψ :=
  fun f hf => h f hf.locallyLipschitz

private theorem closed_prob {S : ℝ → Set X}
    (hs : IsClosed {z : ℝ × X | z.2 ∈ S z.1}) :
    IsClosed {t : ℝ | 1/2 ≤ μ.real (S t)} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro t ht
  have hh : μ (S t) < ENNReal.ofReal (1/2) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (not_le.mp ht)
  rw [(S t).measure_eq_iInf_isOpen μ] at hh
  simp only [iInf_lt_iff] at hh
  obtain ⟨U,hu,ho,hlt⟩ := hh
  let D := {z : ℝ × X | z.2 ∈ S z.1} ∩ Prod.snd ⁻¹' Uᶜ
  have hd : IsClosed D := hs.inter (ho.isClosed_compl.preimage continuous_snd)
  refine ⟨(Prod.fst '' D)ᶜ,?_,(isClosedMap_fst_of_compactSpace _ hd).isOpen_compl,?_⟩
  · intro s h
    have hsub : S s ⊆ U := fun x hx => by
      by_contra hno
      exact h ⟨(s,x),⟨hx,hno⟩,rfl⟩
    exact not_le.mpr ((measureReal_mono hsub).trans_lt
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hlt))
  · rintro ⟨⟨_,x⟩,⟨hx,hn⟩,rfl⟩
    exact hn (hu hx)

/-- A median exists even when the scalar law has atoms. Use the two
closed sets of thresholds with at least half the mass on one side. -/
theorem median {f : X → ℝ} (hf : Continuous f) :
    ∃ m : ℝ, 1/2 ≤ μ.real {x | f x ≤ m} ∧ 1/2 ≤ μ.real {x | m ≤ f x} := by
  let A := fun t => {x | f x ≤ t}
  let B := fun t => {x | t ≤ f x}
  have hA : IsClosed {t | 1/2 ≤ μ.real (A t)} :=
    closed_prob (isClosed_le (hf.comp continuous_snd) continuous_fst)
  have hB : IsClosed {t | 1/2 ≤ μ.real (B t)} :=
    closed_prob (isClosed_le continuous_fst (hf.comp continuous_snd))
  have hcov : (univ : Set ℝ) ⊆ {t | 1/2 ≤ μ.real (A t)} ∪ {t | 1/2 ≤ μ.real (B t)} := by
    intro t _
    have he : A t ∪ B t = univ := eq_univ_of_forall fun x => le_total (f x) t
    have hh := measureReal_union_le (μ := μ) (A t) (B t)
    rw [he, probReal_univ] at hh
    rcases le_total (1/2) (μ.real (A t)) with h|h
    · exact Or.inl h
    · exact Or.inr (show 1/2 ≤ μ.real (B t) by linarith)
  obtain ⟨u,hu⟩ := (isCompact_range hf).bddAbove
  obtain ⟨l,hl⟩ := (isCompact_range hf).bddBelow
  have hau : A u = univ := eq_univ_of_forall fun x => hu (mem_range_self x)
  have hbl : B l = univ := eq_univ_of_forall fun x => hl (mem_range_self x)
  obtain ⟨m,_,hm⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ hA hB hcov
    ⟨u,mem_univ _,show 1/2 ≤ μ.real (A u) by rw [hau,probReal_univ]; norm_num⟩
    ⟨l,mem_univ _,show 1/2 ≤ μ.real (B l) by rw [hbl,probReal_univ]; norm_num⟩
  exact ⟨m,hm⟩

private def signed (t : ℝ) := t * |t|

private theorem signed_deriv (t : ℝ) : HasDerivAt signed (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [abs_of_neg h, show 2 * -t = -(2*t) by ring]
    have hh : HasDerivAt (fun x : ℝ => -(x^2)) (-(2*t)) t := by
      simpa using! ((hasDerivAt_id' t).pow 2).neg
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with x hx
    simp only [signed,abs_of_neg hx]
    ring
  · subst t
    rw [abs_zero,mul_zero,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_id.abs.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ≠ 0 := hx
    rw [slope_def_field]
    simp [signed, hn]
  · rw [abs_of_pos h]
    have hh : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with x hx
    simp [signed,abs_of_pos hx,sq]

private theorem signed_smooth : ContDiff ℝ 1 signed := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (signed_deriv x).differentiableAt, ?_⟩
  rw [show deriv signed = fun x => 2*|x| from funext fun x => (signed_deriv x).deriv]
  fun_prop

private theorem median_abs {f : X → ℝ} (hf : Continuous f) (t : ℝ)
    (hl : 1/2 ≤ μ.real {x | f x ≤ 0}) (hu : 1/2 ≤ μ.real {x | 0 ≤ f x}) :
    (∫ x, |f x| ∂μ) ≤ ∫ x, |f x-t| ∂μ := by
  have hset : ∃ A, MeasurableSet A ∧ 1/2 ≤ μ.real A ∧
      ∀ x ∈ A, |f x| + |t| = |f x-t| := by
    rcases le_total 0 t with h|h
    · refine ⟨_,(isClosed_le hf continuous_const).measurableSet,hl,?_⟩
      intro x hx
      change f x ≤ 0 at hx
      rw [abs_of_nonpos hx, abs_of_nonneg h, abs_of_nonpos (sub_nonpos.mpr (hx.trans h))]
      ring
    · refine ⟨_,(isClosed_le continuous_const hf).measurableSet,hu,?_⟩
      intro x hx
      change 0 ≤ f x at hx
      rw [abs_of_nonneg hx, abs_of_nonpos h, abs_of_nonneg (sub_nonneg.mpr (h.trans hx))]
      ring
  obtain ⟨A,hm,hA,hpt⟩ := hset
  have i₁ : Integrable (fun x => |f x|) μ :=
    hf.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun x => |f x-t|) μ :=
    (hf.sub continuous_const).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₃ := (integrable_const (μ := μ) (2*|t|)).indicator hm
  have i₄ := integrable_const (μ := μ) |t|
  have h := integral_mono (i₁.add i₃) (i₂.add i₄) (by
    intro x
    change |f x| + A.indicator (fun _ => 2*|t|) x ≤ |f x-t| + |t|
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← hpt x hx]
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      simpa using abs_add_le (f x - t) t)
  rw [integral_add' i₁ i₃, integral_add' i₂ i₄, integral_indicator_const _ hm,
    integral_const, smul_eq_mul, probReal_univ, one_smul] at h
  linarith [mul_le_mul_of_nonneg_right hA (abs_nonneg t)]

variable {d : ℕ}
local notation "H" => (EuclideanSpace ℝ (Fin d))
variable {Y : X → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure μ] in
/-- Restrict the locally Lipschitz test to a compact neighborhood and
transfer Rademacher's theorem through the absolutely continuous law. -/
theorem diff_on_sample (hY : Continuous Y) (hac : μ.map Y ≪ volume)
    {f : H → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f (Y x) := by
  let S := Metric.cthickening 1 (range Y)
  have hs : IsCompact S := (isCompact_range hY).cthickening
  obtain ⟨M,hM⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  have hd : ∀ᵐ z ∂volume, z ∈ S → DifferentiableWithinAt ℝ f S z :=
    hM.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_of_ae_map hY.measurable.aemeasurable (hac.ae_le hd)] with x hx
  have hu : S ∈ 𝓝 (Y x) := mem_nhdsSet_iff_forall.mp
    (Metric.cthickening_mem_nhdsSet _ zero_lt_one) _ (mem_range_self x)
  exact (hx (mem_of_mem_nhds hu)).differentiableAt hu

/-- Young's inequality for the derivative of the signed square. -/
private theorem young_bound {f : H → ℝ} {z : H} (hz : DifferentiableAt ℝ f z)
    (ψ : ℝ) :
    ψ * ‖fderiv ℝ (signed ∘ f) z‖ ≤
      (1/2) * f z ^ 2 + 2 * ψ^2 * ‖fderiv ℝ f z‖^2 := by
  rw [((signed_deriv _).comp_hasFDerivAt z hz.hasFDerivAt).fderiv, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * |f z|)]
  have h := sq_nonneg (|f z| - 2*ψ*‖fderiv ℝ f z‖)
  rw [sub_sq, sq_abs] at h
  linarith

/-- Cheeger's inequality with the exact constant 4ψ². Center at a median,
apply the L¹ bound to the signed square and absorb half the variance. -/
theorem CheegerFull.poincare (h : CheegerFull μ Y ψ) (hY : Continuous Y)
    (hac : μ.map Y ≪ volume) (hψ : 0 ≤ ψ) : Poincare μ Y (4*ψ^2) := by
  intro f hf
  have hy : Continuous (fun x => f (Y x)) := hf.continuous.comp hY
  obtain ⟨m,hl,hu⟩ := median (μ := μ) hy
  let g := fun z => f z - m
  have hg : LocallyLipschitz g := hf.sub (LipschitzWith.const m).locallyLipschitz
  let q := signed ∘ g
  have hq : LocallyLipschitz q := signed_smooth.locallyLipschitz.comp hg
  obtain ⟨t,ht⟩ := h q hq
  have hlow : 1/2 ≤ μ.real {x | q (Y x) ≤ 0} := by
    apply hl.trans
    refine measureReal_mono ?_
    intro x hx
    change f (Y x) ≤ m at hx
    change (f (Y x)-m)*|f (Y x)-m| ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (abs_nonneg _)
  have hhigh : 1/2 ≤ μ.real {x | 0 ≤ q (Y x)} := by
    apply hu.trans
    refine measureReal_mono ?_
    intro x hx
    change m ≤ f (Y x) at hx
    change 0 ≤ (f (Y x)-m)*|f (Y x)-m|
    exact mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg _)
  have hmed := median_abs (hq.continuous.comp hY) t hlow hhigh
  have hqeq (x : X) : |q (Y x)| = g (Y x)^2 := by
    simp only [q,Function.comp_apply,signed,abs_mul,abs_abs,← sq,sq_abs]
  simp only [Function.comp_apply,hqeq] at hmed
  have hs : Integrable (fun x => g (Y x)^2) μ :=
    ((hg.continuous.comp hY).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 := hs.const_mul (1/2)
  have h2 := (Poincare.energy (μ := μ) hY hg).const_mul (2*ψ^2)
  have henergy : ψ * (∫ x, ‖fderiv ℝ q (Y x)‖ ∂μ) ≤
      (1/2) * (∫ x, g (Y x)^2 ∂μ) + 2*ψ^2 * (∫ x, ‖fderiv ℝ g (Y x)‖^2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add' h1 h2]
    refine integral_mono_of_nonneg
      (Eventually.of_forall (fun _ => mul_nonneg hψ (norm_nonneg _))) (h1.add h2) ?_
    filter_upwards [diff_on_sample hY hac hg] with x hx using young_bound hx ψ
  have hbound : (∫ x, g (Y x)^2 ∂μ) ≤ 4*ψ^2 * ∫ x, ‖fderiv ℝ g (Y x)‖^2 ∂μ := by
    linarith [hmed.trans ht]
  refine ⟨m,?_⟩
  simp only [g, fderiv_sub_const] at hbound
  exact hbound

end ConvexMix.Shift
