import Port435
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Probability.Kernel.CondDistrib
import Iteration
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Integral

open MeasureTheory Set Filter Topology Metric
open scoped BoundedContinuousFunction
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Shift

/-!
## Compact Hall coupling

Rather than discretizing the measures, use finitely many continuous
observables at a time. A separating hyperplane supplies two scalar tests
whose integral comparison follows from Hall's bound on closed level sets.
-/

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y] [CompactSpace Y]
  {ν η : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
  {p q : Y → X}

private theorem integ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) {P : Measure X} [IsFiniteMeasure P] :
    Integrable f P :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Hall's inequality implies the corresponding inequality for integrals
of continuous test functions. Negative values are allowed. -/
theorem hall_integral
    (h : ∀ A : Set X, IsClosed A → ν A ≤ η (q '' (p ⁻¹' A)))
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ z, f (p z) ≤ g (q z)) :
    (∫ x, f x ∂ν) ≤ ∫ x, g x ∂η := by
  obtain ⟨m,hm⟩ := ((isCompact_range hf).union (isCompact_range hg)).bddBelow
  let F := fun x => f x - m
  let G := fun x => g x - m
  have hF : 0 ≤ᵐ[ν] F :=
    Eventually.of_forall fun x => sub_nonneg.mpr (hm (Or.inl (mem_range_self x)))
  have hG : 0 ≤ᵐ[η] G :=
    Eventually.of_forall fun x => sub_nonneg.mpr (hm (Or.inr (mem_range_self x)))
  have iF : Integrable F ν := (integ hf).sub (integrable_const m)
  have iG : Integrable G η := (integ hg).sub (integrable_const m)
  have aux : (∫ x, F x ∂ν) ≤ ∫ x, G x ∂η := by
    rw [integral_eq_lintegral_of_nonneg_ae hF iF.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hG iG.aestronglyMeasurable]
    apply ENNReal.toReal_mono iG.lintegral_lt_top.ne
    rw [lintegral_eq_lintegral_meas_le ν hF iF.aemeasurable,
      lintegral_eq_lintegral_meas_le η hG iG.aemeasurable]
    apply lintegral_mono
    intro t
    apply (h {x | t ≤ F x} (isClosed_le continuous_const
      (hf.sub continuous_const))).trans
    apply measure_mono
    rintro _ ⟨z,hz,rfl⟩
    exact (show t ≤ F (p z) from hz).trans (sub_le_sub (hfg z) le_rfl)
  dsimp only [F, G] at aux
  rw [integral_sub (integ hf) (integrable_const _),
    integral_sub (integ hg) (integrable_const _)] at aux
  simpa using aux

private theorem int_eval {I : Type*} [Fintype I] {F : X → I → ℝ}
    (hF : Continuous F) (P : Measure X) [IsFiniteMeasure P] (i : I) :
    (∫ z, F z ∂P) i = ∫ z, F z i ∂P :=
  eval_integral (fun j => integ ((continuous_apply j).comp hF)) i

private theorem compact_expectations {I : Type*} [Fintype I] {F : X → I → ℝ}
    (hF : Continuous F) :
    IsClosed (range (fun P : ProbabilityMeasure X => ∫ z, F z ∂(P : Measure X))) := by
  apply IsCompact.isClosed
  apply isCompact_range
  apply continuous_pi_iff.mpr
  intro i
  simp_rw [int_eval hF]
  exact ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun z => F z i, (continuous_apply i).comp hF⟩ : C(X,ℝ))

private theorem convex_expectations {I : Type*} [Fintype I] {F : X → I → ℝ}
    (hF : Continuous F) :
    Convex ℝ (range (fun P : ProbabilityMeasure X => ∫ z, F z ∂(P : Measure X))) := by
  rintro _ ⟨P,rfl⟩ _ ⟨Q,rfl⟩ a b ha hb hab
  let A := ENNReal.ofReal a • (P : Measure X)
  let B := ENNReal.ofReal b • (Q : Measure X)
  have hi : IsProbabilityMeasure (A+B) := by
    constructor
    simp only [A, B, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨⟨A+B,hi⟩, ?_⟩
  change (∫ z, F z ∂(A+B)) = _
  rw [integral_add_measure ((integ hF (P := (P : Measure X))).smul_measure ENNReal.ofReal_ne_top)
    ((integ hF (P := (Q : Measure X))).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- Every finite family of tests can be matched by one law on Y. -/
theorem hall_finite (hp : Continuous p) (hq : Continuous q)
    (h : ∀ A : Set X, IsClosed A → ν A ≤ η (q '' (p ⁻¹' A)))
    {I : Type*} [Fintype I] {F G : X → I → ℝ} (hf : Continuous F) (hg : Continuous G) :
    ∃ P : ProbabilityMeasure Y, (∫ z, F (p z) + G (q z) ∂(P : Measure Y)) =
      (∫ x, F x ∂ν) + (∫ x, G x ∂η) := by
  let H := fun z => F (p z) + G (q z)
  have hc : Continuous H := (hf.comp hp).add (hg.comp hq)
  change _ ∈ range (fun P : ProbabilityMeasure Y => ∫ z, H z ∂(P : Measure Y))
  by_contra hno
  obtain ⟨L,c,hL,ht⟩ := geometric_hahn_banach_closed_point
    (convex_expectations hc) (compact_expectations hc) hno
  have hz : ∀ z, L (F (p z)) ≤ c - L (G (q z)) := by
    intro z
    have hx : H z ∈ range (fun P : ProbabilityMeasure Y => ∫ z, H z ∂(P : Measure Y)) :=
      ⟨⟨Measure.dirac z, inferInstance⟩, integral_dirac H z⟩
    apply le_sub_iff_add_le.mpr
    rw [← map_add]
    exact (hL _ hx).le
  have hh := hall_integral h (L.continuous.comp hf)
    (continuous_const.sub (L.continuous.comp hg)) hz
  change (∫ x, L (F x) ∂ν) ≤ ∫ x, c - L (G x) ∂η at hh
  rw [integral_sub (g := fun x => L (G x)) (integrable_const _) (integ (L.continuous.comp hg)),
    L.integral_comp_comm (integ hf), L.integral_comp_comm (integ hg)] at hh
  rw [map_add] at ht
  simp only [integral_const, probReal_univ, one_smul] at hh
  exact ht.not_ge (le_sub_iff_add_le.mp hh)

/-- A compact space Y parametrizes the admissible pairs (p z, q z).
It suffices to assume Hall's condition for closed subsets of X. -/
theorem hall_coupling (hp : Continuous p) (hq : Continuous q)
    (h : ∀ A : Set X, IsClosed A → ν A ≤ η (q '' (p ⁻¹' A))) :
    ∃ P : Measure Y, IsProbabilityMeasure P ∧ P.map p = ν ∧ P.map q = η := by
  classical
  let T := fun i : (X →ᵇ ℝ) × (X →ᵇ ℝ) =>
    {P : ProbabilityMeasure Y | (∫ z, i.1 (p z) + i.2 (q z) ∂(P : Measure Y)) =
      (∫ x, i.1 x ∂ν) + (∫ x, i.2 x ∂η)}
  have ht : ∀ i, IsClosed (T i) := by
    intro i
    have hc : Continuous (fun z => i.1 (p z) + i.2 (q z)) :=
      (i.1.continuous.comp hp).add (i.2.continuous.comp hq)
    exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hc⟩ : C(Y,ℝ))) continuous_const
  have hfin (s : Finset ((X →ᵇ ℝ) × (X →ᵇ ℝ))) : (⋂ i ∈ s, T i).Nonempty := by
    let F := fun x : X => fun i : s => i.val.1 x
    let G := fun x : X => fun i : s => i.val.2 x
    have hf : Continuous F := continuous_pi_iff.mpr (fun i => i.val.1.continuous)
    have hg : Continuous G := continuous_pi_iff.mpr (fun i => i.val.2.continuous)
    obtain ⟨P,hP⟩ := hall_finite hp hq h hf hg
    refine ⟨P, mem_iInter₂.mpr (fun i hi => ?_)⟩
    have e := congrFun hP ⟨i,hi⟩
    rw [Pi.add_apply, int_eval hf, int_eval hg, int_eval
      (show Continuous (fun z => F (p z) + G (q z)) from (hf.comp hp).add (hg.comp hq))] at e
    exact e
  obtain ⟨P,hP⟩ := CompactSpace.iInter_nonempty ht hfin
  refine ⟨P, P.prop, ?_, ?_⟩
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hp.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    have he := mem_iInter.mp hP (f,0)
    simpa [T] using he
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hq.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    have he := mem_iInter.mp hP (0,g)
    simpa [T] using he

/-- Exact bounded-distance coupling on a compact metric space. -/
theorem near_coupling {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A : Set X, IsClosed A → ν A ≤ η (cthickening r A)) :
    ∃ P : Measure (X × X), IsProbabilityMeasure P ∧ P.map Prod.fst = ν ∧
      P.map Prod.snd = η ∧ ∀ᵐ z ∂P, dist z.1 z.2 ≤ r := by
  let R := {z : X × X | dist z.1 z.2 ≤ r}
  have hc : IsClosed R := isClosed_le (continuous_fst.dist continuous_snd) continuous_const
  let : CompactSpace R := isCompact_iff_compactSpace.mp hc.isCompact
  let p := fun z : R => z.val.1
  let q := fun z : R => z.val.2
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hh : ∀ A : Set X, IsClosed A → ν A ≤ η (q '' (p ⁻¹' A)) := by
    intro A ha
    apply (h A ha).trans
    apply measure_mono
    rw [ha.isCompact.cthickening_eq_biUnion_closedBall hr]
    intro y hy
    obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp hy
    have hd' : dist x y ≤ r := by rw [dist_comm]; exact mem_closedBall.mp hd
    exact ⟨⟨(x,y),hd'⟩,hx,rfl⟩
  obtain ⟨P,hP,h₁,h₂⟩ := hall_coupling hp hq hh
  refine ⟨P.map Subtype.val, ConvexMix.probability_map
    measurable_subtype_coe.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_subtype_coe]
    exact h₁
  · rw [Measure.map_map measurable_snd measurable_subtype_coe]
    exact h₂
  · rw [ae_map_iff measurable_subtype_coe.aemeasurable hc.measurableSet]
    exact Eventually.of_forall fun z => z.property

/-- The shell between a closed set and its r-neighborhood separates the
set from the outside. This form of isoperimetry is the geometric input. -/
def Expansion (μ : Measure X) (ψ r : ℝ) : Prop :=
  ∀ A : Set X, IsClosed A → r / ψ * min (μ.real A) (μ.real (cthickening r A)ᶜ) ≤
    μ.real (cthickening r A \ A)

variable {μ : Measure X} {a b δ ψ r : ℝ}

omit [CompactSpace X] in
/-- Both the direct and the complementary deficit are controlled, with
the same constants as in the small-displacement estimate. -/
theorem hall_of_expansion (ha : 0 < a) (hψ : 0 < ψ)
    (hd : δ ≤ a/2) (hr : 2*ψ*δ ≤ a*r)
    (he : Expansion μ ψ r) (hb : Band μ a b ν) (hc : Close μ δ η ν) :
    ∀ A : Set X, IsClosed A → ν A ≤ η (cthickening r A) := by
  intro A hA
  let U := cthickening r A
  let B := U \ A
  have hU : MeasurableSet U := isClosed_cthickening.measurableSet
  have hB : MeasurableSet B := hU.diff hA.measurableSet
  have hsub : A ⊆ U := self_subset_cthickening A
  have hsmall : δ ≤ (a/2) * (r/ψ) := by
    rw [← mul_div_assoc, le_div_iff₀ hψ]
    linarith
  have hpay : δ * min (μ.real A) (μ.real Uᶜ) ≤ (a/2) * μ.real B := by
    apply (mul_le_mul_of_nonneg_right hsmall
      (le_min measureReal_nonneg measureReal_nonneg)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (he A hA) (by positivity)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.real A ≤ η.real U
  have hn : 0 ≤ μ.real B := measureReal_nonneg
  rcases le_total (μ.real A) (μ.real Uᶜ) with h | h
  · rw [min_eq_left h] at hpay
    have hgap : a/2 * μ.real B ≤ η.real B := by
      linarith [mul_le_mul_of_nonneg_right hd hn, (hb B hB).1,
        (abs_le.mp (hc B hB)).1]
    rw [show η.real B = η.real U - η.real A from measureReal_sdiff hsub hA.measurableSet] at hgap
    linarith [(abs_le.mp (hc A hA.measurableSet)).1]
  · rw [min_eq_right h] at hpay
    have hgap := (hb B hB).1
    rw [show ν.real B = ν.real U - ν.real A from measureReal_sdiff hsub hA.measurableSet] at hgap
    have hc' := (abs_le.mp (hc Uᶜ hU.compl)).2
    rw [measureReal_compl hU, measureReal_compl hU, probReal_univ, probReal_univ] at hc'
    linarith [mul_nonneg ha.le hn]

/-- A uniform density perturbation admits an exact coupling with the
claimed displacement bound on any compact metric probability space
satisfying the expansion inequality. -/
theorem near_of_expansion (ha : 0 < a) (hψ : 0 < ψ)
    (hd0 : 0 ≤ δ) (hd : δ ≤ a/2) (he : Expansion μ ψ (2*ψ*δ/a))
    (hb : Band μ a b ν) (hc : Close μ δ η ν) :
    ∃ P : Measure (X × X), IsProbabilityMeasure P ∧ P.map Prod.fst = ν ∧
      P.map Prod.snd = η ∧ ∀ᵐ z ∂P, dist z.1 z.2 ≤ 2*ψ*δ/a := by
  apply near_coupling (by positivity)
  exact hall_of_expansion ha hψ hd (by rw [mul_div_cancel₀ _ ha.ne']) he hb hc

section Directions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : ℝ}

/-- Support in every unit direction gives a finite family whose convex
hull contains the requested closed ball, even at boundary targets. -/
theorem finite_directions {s : Set E} (hs : s.Nonempty)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ s, R < inner ℝ u v) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧ closedBall (0:E) R ⊆ convexHull ℝ (t : Set E) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper_real _
  let U := fun v : s => {u : E | R < inner ℝ u v.val}
  have ho : ∀ v, IsOpen (U v) := fun v =>
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcover : sphere (0:E) 1 ⊆ ⋃ v, U v := by
    intro u hu
    obtain ⟨v,hv,hv'⟩ := h u (by simpa [mem_sphere] using hu)
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,hv'⟩
  obtain ⟨t,ht⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover U ho hcover
  obtain ⟨z,hz⟩ := hs
  let T := insert z (t.image Subtype.val)
  refine ⟨T, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact v.property
  intro w hw
  have hw' : ‖w‖ ≤ R := by simpa [mem_closedBall] using hw
  by_contra hno
  obtain ⟨L,c,hL,hl⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (T.finite_toSet.isCompact_convexHull ℝ).isClosed hno
  let u := (InnerProductSpace.toDual ℝ E).symm L
  have hu : ∀ x, inner ℝ u x = L x := fun _ => InnerProductSpace.toDual_symm_apply
  have hv : ∀ x ∈ T, inner ℝ u x < inner ℝ u w := by
    intro x hx
    rw [hu, hu]
    exact (hL _ (subset_convexHull ℝ _ hx)).trans hl
  have hn : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hab := hv z (Finset.mem_insert_self _ _)
    simp [he] at hab
  have hdir : ‖u‖⁻¹ • u ∈ sphere (0:E) 1 := by
    simp [norm_smul, hn.ne']
  obtain ⟨v,hv',hlow⟩ := mem_iUnion₂.mp (ht hdir)
  change R < inner ℝ (‖u‖⁻¹ • u) v.val at hlow
  have him : v.val ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v,hv',rfl⟩)
  have hhi := (hv v.val him).trans_le
    ((real_inner_le_norm u w).trans (mul_le_mul_of_nonneg_left hw' hn.le))
  rw [real_inner_smul_left, lt_inv_mul_iff₀ hn] at hlow
  exact hhi.not_ge hlow.le

variable [IsProbabilityMeasure μ] {F : X → E}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem scaled_real {P : Measure X} {t : ℝ} (ht : 0 ≤ t) (A : Set X) :
    (ENNReal.ofReal t • P).real A = t * P.real A := by
  simp only [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht]

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem scaled_finite (P : Measure X) [IsFiniteMeasure P] (t : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal t • P) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [FiniteDimensional ℝ E] in
/-- The perturbation is δ times the centered indicator of a Borel set.
On a projection halfspace this is the centered sign tilt up to null sets. -/
theorem tilt (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (hb : Band μ a b ν) (hd : 0 ≤ δ) (hda : δ ≤ a)
    (A : Set X) :
    ∃ η : Measure X, IsProbabilityMeasure η ∧ Close μ δ η ν ∧
      (∫ x, F x ∂η) - (∫ x, F x ∂ν) = δ • (∫ x in A, F x ∂μ) := by
  let c := δ * μ.real A
  have cn : 0 ≤ c := mul_nonneg hd measureReal_nonneg
  have cd : c ≤ δ := mul_le_of_le_one_right hd measureReal_le_one
  let D := ENNReal.ofReal c • μ
  let M := ENNReal.ofReal δ • μ.restrict A
  have : IsFiniteMeasure D := scaled_finite μ c
  have : IsFiniteMeasure M := scaled_finite (μ.restrict A) δ
  have hD : D ≤ ν := by
    apply Measure.le_iff.mpr
    intro S hs
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change D.real S ≤ ν.real S
    rw [scaled_real cn]
    exact (mul_le_mul_of_nonneg_right (cd.trans hda) measureReal_nonneg).trans (hb S hs).1
  let η := ν - D + M
  have hs : ∀ S : Set X, MeasurableSet S →
      η.real S = ν.real S + δ * μ.real (S ∩ A) - c * μ.real S := by
    intro S hS
    have h := congrArg (fun P : Measure X => P.real S) (Measure.sub_add_cancel_of_le hD)
    change (ν - D + D).real S = ν.real S at h
    rw [measureReal_add_apply, scaled_real cn] at h
    dsimp only [η]
    rw [measureReal_add_apply, scaled_real hd, measureReal_restrict_apply hS]
    linarith
  refine ⟨η, isProbabilityMeasure_iff_real.mpr ?_, ?_, ?_⟩
  · rw [hs univ MeasurableSet.univ, univ_inter, probReal_univ, probReal_univ]
    dsimp [c]
    ring
  · intro S hS
    rw [hs S hS, abs_le]
    have ha := mul_le_mul_of_nonneg_right cd (measureReal_nonneg (μ := μ) (s := S))
    have hu := mul_le_mul_of_nonneg_left (measureReal_mono
      (show S ∩ A ⊆ S from inter_subset_left) (μ := μ)) hd
    constructor
    · linarith [mul_nonneg hd (measureReal_nonneg (μ := μ) (s := S ∩ A))]
    · linarith [mul_nonneg cn (measureReal_nonneg (μ := μ) (s := S))]
  · have h := congrArg (fun P : Measure X => ∫ x, F x ∂P) (Measure.sub_add_cancel_of_le hD)
    change (∫ x, F x ∂(ν - D + D)) = (∫ x, F x ∂ν) at h
    rw [integral_add_measure (integ hf) (integ hf), integral_smul_measure, hz, smul_zero,
      add_zero] at h
    dsimp only [η]
    rw [integral_add_measure (integ hf) (integ hf), h, integral_smul_measure,
      ENNReal.toReal_ofReal hd, add_sub_cancel_left]

/-- Twice the mean positive part equals the absolute first moment when
the projection has mean zero. -/
private theorem positive_part {f : X → ℝ} (hf : Continuous f)
    (hz : (∫ x, f x ∂μ) = 0) :
    2 * (∫ x in {x | 0 ≤ f x}, f x ∂μ) = (∫ x, |f x| ∂μ) := by
  let A := {x | 0 ≤ f x}
  have hm : MeasurableSet A := (isClosed_le continuous_const hf).measurableSet
  have he : (fun x => 2 * A.indicator f x) = (fun x => |f x| + f x) := by
    funext x
    by_cases h : 0 ≤ f x
    · rw [indicator_of_mem (show x ∈ A from h), abs_of_nonneg h, two_mul]
    · rw [indicator_of_notMem (show x ∉ A from h), abs_of_neg (lt_of_not_ge h)]
      ring
  rw [← integral_indicator hm, ← integral_const_mul, he,
    integral_add (integ hf.abs) (integ hf), hz, add_zero]

/-- Mean displacements realizable by a perturbed marginal. -/
def Targets (μ ν : Measure X) (δ : ℝ) (F : X → E) : Set E :=
  {w | ∃ η : Measure X, IsProbabilityMeasure η ∧ Close μ δ η ν ∧
    (∫ x, F x ∂η) - (∫ x, F x ∂ν) = w}

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem convex_targets (hf : Continuous F) : Convex ℝ (Targets μ ν δ F) := by
  rintro _ ⟨P,hP,hcP,rfl⟩ _ ⟨Q,hQ,hcQ,rfl⟩ α β hα hβ hsum
  let A := ENNReal.ofReal α • P
  let B := ENNReal.ofReal β • Q
  have : IsFiniteMeasure A := scaled_finite P α
  have : IsFiniteMeasure B := scaled_finite Q β
  have hi : IsProbabilityMeasure (A+B) := by
    constructor
    simp only [A, B, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hα hβ, hsum, ENNReal.ofReal_one]
  refine ⟨A+B,hi,?_,?_⟩
  · intro S hs
    rw [measureReal_add_apply, scaled_real hα, scaled_real hβ]
    calc
      _ = |α * (P.real S - ν.real S) + β * (Q.real S - ν.real S)| := by
        congr 1
        linear_combination (ν.real S) * hsum
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        apply (add_le_add (mul_le_mul_of_nonneg_left (hcP S hs) hα)
          (mul_le_mul_of_nonneg_left (hcQ S hs) hβ)).trans
        rw [← add_mul, hsum, one_mul]
  · rw [integral_add_measure (integ hf) (integ hf), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hα, ENNReal.toReal_ofReal hβ, smul_sub, smul_sub,
      sub_add_sub_comm, ← add_smul, hsum, one_smul]

/-- The finite displacement family may be fixed before the target is known.
The lower projection bound is only a first absolute moment assumption. -/
theorem target_family (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (hb : Band μ a b ν) (hd : 0 ≤ δ) (hda : δ ≤ a)
    (hproj : ∀ u : E, ‖u‖ = 1 → 2 * R < δ * (∫ x, |inner ℝ u (F x)| ∂μ)) :
    ∃ t : Finset E, (t : Set E) ⊆ Targets μ ν δ F ∧
      closedBall (0:E) R ⊆ convexHull ℝ (t : Set E) := by
  let : ProperSpace E := FiniteDimensional.proper_real _
  have hn : (Targets μ ν δ F).Nonempty := by
    refine ⟨0,ν,inferInstance,?_,sub_self _⟩
    intro S _
    simp only [sub_self, abs_zero]
    exact mul_nonneg hd measureReal_nonneg
  apply finite_directions hn
  intro u hu
  let f := fun x => inner ℝ u (F x)
  let A := {x | 0 ≤ f x}
  have hc : Continuous f := continuous_const.inner hf
  have hzero : (∫ x, f x ∂μ) = 0 := by
    dsimp only [f]
    rw [integral_inner (integ hf), hz, inner_zero_right]
  have hpos := positive_part hc hzero
  have ht : δ • (∫ x in A, F x ∂μ) ∈ Targets μ ν δ F := tilt hf hz hb hd hda A
  refine ⟨_,ht,?_⟩
  rw [real_inner_smul_right, ← integral_inner (integ hf)]
  have hp := hproj u hu
  change 2 * R < δ * (∫ x, |f x| ∂μ) at hp
  rw [← hpos] at hp
  change R < δ * (∫ x in {x | 0 ≤ f x}, f x ∂μ)
  linarith

/-- Any target in the ball gives a probability on pairs, with exact
mean displacement, the prescribed first marginal, the pointwise distance
bound and the required eventwise density error for its second marginal. -/
theorem prescribed_shift (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (ha : 0 < a) (hψ : 0 < ψ) (hd : 0 ≤ δ) (hda : δ ≤ a/2)
    (he : Expansion μ ψ (2*ψ*δ/a)) (hb : Band μ a b ν)
    (hproj : ∀ u : E, ‖u‖ = 1 → 2 * R < δ * (∫ x, |inner ℝ u (F x)| ∂μ))
    (w : E) (hw : ‖w‖ ≤ R) :
    ∃ P : Measure (X × X), IsProbabilityMeasure P ∧ P.map Prod.fst = ν ∧
      Close μ δ (P.map Prod.snd) ν ∧ (∀ᵐ z ∂P, dist z.1 z.2 ≤ 2*ψ*δ/a) ∧
      (∫ z, F z.2 - F z.1 ∂P) = w := by
  obtain ⟨t,ht,hcover⟩ := target_family hf hz hb hd (by linarith) hproj
  obtain ⟨η,hη,hc,hm⟩ := convexHull_min ht (convex_targets hf)
    (hcover (show w ∈ closedBall (0:E) R by simpa [mem_closedBall] using hw))
  obtain ⟨P,hP,h₁,h₂,hnear⟩ := near_of_expansion ha hψ hd hda he hb hc
  refine ⟨P,hP,h₁,h₂.symm ▸ hc,hnear,?_⟩
  rw [← h₁, ← h₂, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable] at hm
  rw [integral_sub (f := fun z : X × X => F z.2) (g := fun z : X × X => F z.1)
    (integ (hf.comp continuous_snd)) (integ (hf.comp continuous_fst))]
  exact hm

variable [MeasurableSpace E] [BorelSpace E]

/-- Finite nonnegative barycentric coordinates of unit total mass. -/
abbrev Weights (I : Type*) [Fintype I] : Set (I → ℝ) :=
  { f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 }

omit [FiniteDimensional ℝ E] in
/-- On an affinely independent family, barycentric weights can be
chosen measurably on the whole space (with arbitrary values off the hull). -/
private theorem simple_weights (s : Finset E) (hs : s.Nonempty)
    (ha : AffineIndependent ℝ (Subtype.val : s → E)) :
    ∃ f : E → Weights s, Measurable f ∧
      ∀ x ∈ convexHull ℝ (s : Set E), ∑ i : s, (f x).val i • i.val = x := by
  classical
  have hne : Nonempty s := by obtain ⟨z,hz⟩ := hs; exact ⟨⟨z,hz⟩⟩
  have closed : IsClosed (Weights s) := by
    have eq : Weights s = (⋂ i : s, {f : s → ℝ | 0 ≤ f i}) ∩ {f | ∑ i, f i = 1} := by
      ext f
      simp [Weights]
    rw [eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  have : PolishSpace (Weights s) := closed.polishSpace
  have : Nonempty (Weights s) := by
    obtain ⟨i⟩ := hne
    refine ⟨⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩⟩
    · by_cases hj : j = i <;> simp [hj]
    · simp
  let p := fun w : Weights s => ∑ i : s, w.val i • i.val
  have hp : Continuous p := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
  have hin : Function.Injective p := by
    intro u v h
    apply Subtype.ext
    funext i
    exact ha.eq_of_sum_eq_sum (u.property.2.trans v.property.2.symm) h i (Finset.mem_univ i)
  have he := hp.measurableEmbedding hin
  refine ⟨he.invFun, he.measurable_invFun, ?_⟩
  intro x hx
  obtain ⟨w,hw,ht,hx'⟩ := Finset.mem_convexHull'.mp hx
  let v : Weights s := ⟨fun i => w i.val, fun i => hw _ i.property,
    (Finset.sum_attach s w).trans ht⟩
  have hv : p v = x := (Finset.sum_attach s (fun y => w y • y)).trans hx'
  change p (he.invFun x) = x
  rw [← hv, he.leftInverse_invFun]

omit [FiniteDimensional ℝ E] in
/-- Select a witness by the first simplex containing the target.
The parameter space of witnesses can itself be a space of measures. -/
theorem finite_selector {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    (t : Finset E) (G : E → Z → Prop)
    (h : ∀ s : Finset E, s ⊆ t → ∃ k : Weights s → Z, Measurable k ∧
      ∀ w, G (∑ i : s, w.val i • i.val) (k w)) :
    ∃ f : E → Z, Measurable f ∧ ∀ x ∈ convexHull ℝ (t : Set E), G x (f x) := by
  classical
  let S := t.powerset.filter (fun s : Finset E => s.Nonempty ∧
    AffineIndependent ℝ (Subtype.val : s → E))
  have aux : ∀ C : Finset (Finset E), C ⊆ S →
      ∃ f : E → Z, Measurable f ∧ ∀ s ∈ C, ∀ x ∈ convexHull ℝ (s : Set E), G x (f x) := by
    intro C
    induction C using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => Classical.arbitrary Z, measurable_const, by simp⟩
    | @insert s C _ ih =>
      intro hC
      obtain ⟨f,hf,hfx⟩ := ih ((Finset.subset_insert _ _).trans hC)
      obtain ⟨ht,hs,ha⟩ := Finset.mem_filter.mp (hC (Finset.mem_insert_self s C))
      obtain ⟨k,hk,hk'⟩ := h s (Finset.mem_powerset.mp ht)
      obtain ⟨g,hg,hg'⟩ := simple_weights s hs ha
      let A := convexHull ℝ (s : Set E)
      have hm : MeasurableSet A := (s.finite_toSet.isCompact_convexHull ℝ).measurableSet
      refine ⟨A.piecewise (k ∘ g) f, (hk.comp hg).piecewise hm hf, ?_⟩
      intro s' hs' x hx
      by_cases hA : x ∈ A
      · rw [piecewise_eq_of_mem _ _ _ hA]
        have hv := hk' (g x)
        rw [hg' x hA] at hv
        exact hv
      · rw [piecewise_eq_of_notMem _ _ _ hA]
        exact hfx s' ((Finset.mem_insert.mp hs').resolve_left (by rintro rfl; exact hA hx)) x hx
  obtain ⟨f,hf,hfx⟩ := aux S (Finset.Subset.refl _)
  refine ⟨f,hf,?_⟩
  intro x hx
  rw [convexHull_eq_union] at hx
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨ha,hx⟩ := mem_iUnion.mp hx
  exact hfx s (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty.mp hno] at hx
    simp at hx, ha⟩) x hx

/-- Properties of the joint law of the old and new points. -/
structure Law (μ ν : Measure X) (δ r : ℝ) (F : X → E) (w : E) (P : Measure (X × X)) : Prop where
  prob : IsProbabilityMeasure P
  first : P.map Prod.fst = ν
  close : Close μ δ (P.map Prod.snd) ν
  near : ∀ᵐ z ∂P, dist z.1 z.2 ≤ r
  mean : (∫ z, F z.2 - F z.1 ∂P) = w

variable {I : Type*} [Fintype I]

private def mixt (P : I → Measure (X × X)) (w : Weights I) :=
  ∑ i : I, ENNReal.ofReal (w.val i) • P i

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem mixt_meas (P : I → Measure (X × X)) : Measurable (mixt P) := by
  apply Measure.measurable_of_measurable_coe
  intro S _
  simp only [mixt, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal).mul measurable_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
private theorem mixt_law (hf : Continuous F) {v : I → E} {P : I → Measure (X × X)}
    (h : ∀ i, Law μ ν δ r F (v i) (P i)) (w : Weights I) :
    Law μ ν δ r F (∑ i, w.val i • v i) (mixt P w) := by
  have hp : ∀ i, IsProbabilityMeasure (P i) := fun i => (h i).prob
  have hreal (S : Set (X × X)) : (mixt P w).real S = ∑ i, w.val i * (P i).real S := by
    rw [mixt, Measure.real_def, Measure.finsetSum_apply, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun i _ => scaled_real (w.property.1 i) _
    · intro i _
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hmap (p : X × X → X) (hm : Measurable p) (S : Set X) (hs : MeasurableSet S) :
      ((mixt P w).map p).real S = ∑ i, w.val i * ((P i).map p).real S := by
    simp only [Measure.real_def, Measure.map_apply hm hs]
    exact hreal _
  have hprob : IsProbabilityMeasure (mixt P w) := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [hreal]
    simpa only [probReal_univ, mul_one] using w.property.2
  refine ⟨hprob,?_,?_,?_,?_⟩
  · ext S hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ((mixt P w).map Prod.fst).real S = ν.real S
    rw [hmap _ measurable_fst S hs]
    simp_rw [fun i => (h i).first]
    rw [← Finset.sum_mul, w.property.2, one_mul]
  · intro S hs
    rw [hmap _ measurable_snd S hs]
    let f := fun i => ((P i).map Prod.snd).real S
    have he : (∑ i, w.val i * f i) - ν.real S = ∑ i, w.val i * (f i - ν.real S) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w.property.2, one_mul]
    change |(∑ i, w.val i * f i) - ν.real S| ≤ _
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, w.val i * (δ * μ.real S) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (w.property.1 i)]
        exact mul_le_mul_of_nonneg_left ((h i).close S hs) (w.property.1 i)
      _ = _ := by rw [← Finset.sum_mul, w.property.2, one_mul]
  · rw [ae_iff, mixt, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [Measure.smul_apply, smul_eq_mul, ae_iff.mp (h i).near, mul_zero]
  · have hi : Continuous (fun z : X × X => F z.2 - F z.1) :=
      (hf.comp continuous_snd).sub (hf.comp continuous_fst)
    rw [mixt, integral_finsetSum_measure (fun i _ =>
      (integ hi (P := P i)).smul_measure ENNReal.ofReal_ne_top)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (w.property.1 i), (h i).mean]

open ProbabilityTheory

/-- A single Markov kernel indexed by the full ball of targets.
Each output is the *joint* law of the old and the new point. -/
theorem joint_shift (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (ha : 0 < a) (hψ : 0 < ψ) (hd : 0 ≤ δ) (hda : δ ≤ a/2)
    (he : Expansion μ ψ (2*ψ*δ/a)) (hb : Band μ a b ν)
    (hproj : ∀ u : E, ‖u‖ = 1 → 2 * R < δ * (∫ x, |inner ℝ u (F x)| ∂μ)) :
    ∃ P : Kernel (closedBall (0:E) R) (X × X), IsMarkovKernel P ∧
      ∀ w, Law μ ν δ (2*ψ*δ/a) F w.val (P w) := by
  classical
  obtain ⟨t,ht,hcover⟩ := target_family hf hz hb hd (by linarith) hproj
  let G := Law μ ν δ (2*ψ*δ/a) F
  have hlocal : ∀ s : Finset E, s ⊆ t →
      ∃ k : Weights s → Measure (X × X), Measurable k ∧
        ∀ w, G (∑ i : s, w.val i • i.val) (k w) := by
    intro s hs
    have hx : ∀ i : s, ∃ P, G i.val P := by
      intro i
      obtain ⟨η,hη,hc,hm⟩ := ht (hs i.property)
      obtain ⟨P,hP,h₁,h₂,hnear⟩ := near_of_expansion ha hψ hd hda he hb hc
      refine ⟨P,hP,h₁,h₂.symm ▸ hc,hnear,?_⟩
      rw [← h₁, ← h₂, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
        integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable] at hm
      rw [integral_sub (f := fun z : X × X => F z.2) (g := fun z : X × X => F z.1)
        (integ (hf.comp continuous_snd)) (integ (hf.comp continuous_fst))]
      exact hm
    choose P hP using hx
    exact ⟨mixt P, mixt_meas P, mixt_law hf hP⟩
  obtain ⟨f,hf',hg⟩ := finite_selector t G hlocal
  let P : Kernel (closedBall (0:E) R) (X × X) :=
    ⟨fun w => f w.val,hf'.comp measurable_subtype_coe⟩
  have hP : ∀ w : closedBall (0:E) R, G w.val (P w) :=
    fun w => hg w.val (hcover w.property)
  exact ⟨P,⟨fun w => (hP w).prob⟩, hP⟩

/-- Jointly Borel kernel of the new point, indexed by the target and
the old point. Disintegration preserves the shift, the density error and
the distance bound for every target, without a target-dependent exception. -/
theorem shift_kernel (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (ha : 0 < a) (hψ : 0 < ψ) (hd : 0 ≤ δ) (hda : δ ≤ a/2)
    (he : Expansion μ ψ (2*ψ*δ/a)) (hb : Band μ a b ν)
    (hproj : ∀ u : E, ‖u‖ = 1 → 2 * R < δ * (∫ x, |inner ℝ u (F x)| ∂μ)) :
    ∃ K : Kernel ((closedBall (0:E) R) × X) X, IsMarkovKernel K ∧
      ∀ w, Law μ ν δ (2*ψ*δ/a) F w.val
        (ν.compProd (K.comap (Prod.mk w) measurable_prodMk_left)) := by
  obtain ⟨P,hP,hL⟩ := joint_shift hf hz ha hψ hd hda he hb hproj
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  refine ⟨P.condKernel, inferInstance, ?_⟩
  intro w
  have heq : ν.compProd (P.condKernel.comap (Prod.mk w) measurable_prodMk_left) = P w := by
    have hfirst : P.fst w = ν := (hL w).first
    have hdis : (P.fst.compProd P.condKernel) w = P w := by
      rw [Kernel.disintegrate]
    apply Eq.trans _ hdis
    ext S hs
    rw [Measure.compProd_apply hs, Kernel.compProd_apply hs, hfirst]
    rfl
  rw [heq]
  exact hL w

/-- Paper normalization. A lower bound c on the absolute first
projection moment suffices for density error 4R/c and radius 8ψR/(ac). -/
theorem small_shift {c : ℝ} (hf : Continuous F) (hz : (∫ x, F x ∂μ) = 0)
    (ha : 0 < a) (hψ : 0 < ψ) (hc : 0 < c) (hR : 0 < R) (hsmall : 8*R ≤ a*c)
    (he : Expansion μ ψ (8*ψ*R/(a*c))) (hb : Band μ a b ν)
    (hproj : ∀ u : E, ‖u‖ = 1 → c ≤ ∫ x, |inner ℝ u (F x)| ∂μ) :
    ∃ K : Kernel ((closedBall (0:E) R) × X) X, IsMarkovKernel K ∧
      ∀ w, Law μ ν (4*R/c) (8*ψ*R/(a*c)) F w.val
        (ν.compProd (K.comap (Prod.mk w) measurable_prodMk_left)) := by
  have hd : 0 ≤ 4*R/c := by positivity
  have hda : 4*R/c ≤ a/2 := (div_le_iff₀ hc).mpr (by linarith)
  have heq : 8*ψ*R/(a*c) = 2*ψ*(4*R/c)/a := by ring
  rw [heq] at he ⊢
  apply shift_kernel hf hz ha hψ hd hda he hb
  intro u hu
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (hproj u hu) hd)
  rw [div_mul_cancel₀ _ hc.ne']
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- The same cap lower bound used for the inverse-depth estimate gives
a uniform first-moment bound for the directional perturbations. -/
theorem projection_of_caps {ρ : ℝ} (hf : Continuous F) (hρ : 0 < ρ)
    (hcap : ∀ u : E →L[ℝ] ℝ, ρ^2 ≤ μ.real {x | u (F x) ≤ -ρ * ‖u‖})
    (v : E) (hv : ‖v‖ = 1) : ρ^3 ≤ ∫ x, |inner ℝ v (F x)| ∂μ := by
  let : ProperSpace E := FiniteDimensional.proper_real _
  have h := hcap (InnerProductSpace.toDual ℝ E v)
  simp only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map, hv, mul_one] at h
  have hi : Continuous (fun x => |inner ℝ v (F x)|) := (continuous_const.inner hf).abs
  have hs : {x | inner ℝ v (F x) ≤ -ρ} ⊆ {x | ρ ≤ |inner ℝ v (F x)|} := by
    intro x hx
    change ρ ≤ |inner ℝ v (F x)|
    change inner ℝ v (F x) ≤ -ρ at hx
    linarith [neg_le_abs (inner ℝ v (F x))]
  calc
    ρ^3 = ρ * ρ^2 := by ring
    _ ≤ ρ * μ.real {x | ρ ≤ |inner ℝ v (F x)|} :=
      mul_le_mul_of_nonneg_left (h.trans (measureReal_mono hs)) hρ.le
    _ ≤ _ := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall (fun x => abs_nonneg _)) (integ hi) ρ

/-- Expansion in the image coordinates. The domain may still use its
original norm (for instance the sup norm on a product of real lines). -/
def ImageExpansion (μ : Measure X) (F : X → E) (ψ r : ℝ) : Prop :=
  ∀ A : Set X, IsClosed A →
    let U := {y | ∃ x ∈ A, ‖F y - F x‖ ≤ r}
    r / ψ * min (μ.real A) (μ.real Uᶜ) ≤ μ.real (U \ A)

/-- A small displacement in whitened coordinates, with both marginal
statements on the original space. No metric change is exported. -/
theorem whitened_shift {ρ : ℝ} (hf : Continuous F) (hi : Function.Injective F)
    (hz : (∫ x, F x ∂μ) = 0) (ha : 0 < a) (hψ : 0 < ψ) (hρ : 0 < ρ)
    (hR : 0 < R) (hsmall : 8*R ≤ a*ρ^3)
    (he : ImageExpansion μ F ψ (8*ψ*R/(a*ρ^3))) (hb : Band μ a b ν)
    (hcap : ∀ u : E →L[ℝ] ℝ, ρ^2 ≤ μ.real {x | u (F x) ≤ -ρ * ‖u‖}) :
    ∃ K : Kernel ((closedBall (0:E) R) × X) X, IsMarkovKernel K ∧
      ∀ w, let P := ν.compProd (K.comap (Prod.mk w) measurable_prodMk_left)
           P.map Prod.fst = ν ∧ Close μ (4*R/ρ^3) (P.map Prod.snd) ν ∧
           (∀ᵐ z ∂P, ‖F z.2 - F z.1‖ ≤ 8*ψ*R/(a*ρ^3)) ∧
           (∫ z, F z.2 - F z.1 ∂P) = w.val := by
  have hproj := projection_of_caps hf hρ hcap
  let metric := (MetricSpace.induced F hi inferInstance).replaceTopology
    (hf.isClosedEmbedding hi).isEmbedding.toIsInducing.eq_induced
  let _ : MetricSpace X := metric
  let r := 8*ψ*R/(a*ρ^3)
  have hex : Expansion μ ψ r := by
    intro A hA
    have heq : cthickening r A = {y | ∃ x ∈ A, ‖F y - F x‖ ≤ r} := by
      rw [hA.isCompact.cthickening_eq_biUnion_closedBall (by dsimp [r]; positivity)]
      ext y
      simp only [mem_iUnion, mem_closedBall, mem_ofPred_eq, exists_prop]
      change (∃ x ∈ A, dist (F y) (F x) ≤ r) ↔ _
      simp only [dist_eq_norm]
    rw [heq]
    exact he A hA
  obtain ⟨K,hK,hL⟩ := small_shift hf hz ha hψ (by positivity : 0 < ρ^3) hR hsmall hex hb hproj
  refine ⟨K,hK,fun w => ⟨(hL w).first, (hL w).close, ?_, (hL w).mean⟩⟩
  filter_upwards [(hL w).near] with z hz'
  change dist (F z.1) (F z.2) ≤ _ at hz'
  rwa [dist_comm, dist_eq_norm] at hz'

end Directions
end ConvexMix.Shift
