import CompactMix
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

variable {Ω X I : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω] [MeasurableSpace X]

/-- Drop the probability normalization of the source measure, including its zero case. -/
theorem finite_constraints {β : Measure X} [IsFiniteMeasure β]
    (U : I → Set Ω) (hu : ∀ i, IsOpen (U i))
    (f : X → I → ℝ) (hf : ∀ i, Integrable (fun x => f x i) β)
    (h : ∀ᵐ x ∂β, feasible U (f x)) :
    ∃ W : Measure Ω, IsFiniteMeasure W ∧ W univ = β univ ∧
      ∀ i, W.real (U i) ≤ ∫ x, f x i ∂β := by
  by_cases hβ : β = 0
  · subst β
    exact ⟨0,inferInstance,by simp, fun _ => by simp⟩
  have h0 := Measure.measure_univ_ne_zero.mpr hβ
  have ht := measure_ne_top β univ
  let ν := (β univ)⁻¹ • β
  have hν : IsProbabilityMeasure ν := by
    constructor
    exact ENNReal.inv_mul_cancel h0 ht
  have ac : ν ≪ β := Measure.AbsolutelyContinuous.rfl.smul_left _
  obtain ⟨P,hP⟩ := integrate_feasible (μ := ν) U hu f
    (fun i => (hf i).smul_measure (ENNReal.inv_ne_top.mpr h0)) (show ∀ᵐ x ∂ν, feasible U (f x) from ac h)
  let W := β univ • (P : Measure Ω)
  have hW : W univ = β univ := by simp [W]
  refine ⟨W, ⟨hW ▸ ?_⟩, hW, ?_⟩
  · exact measure_lt_top _ _
  intro i
  change ((β univ) * ((P : Measure Ω) (U i))).toReal ≤ _
  rw [ENNReal.toReal_mul]
  refine (mul_le_mul_of_nonneg_left (hP i) ENNReal.toReal_nonneg).trans_eq ?_
  dsimp only [ν]
  rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h0 ht, ENNReal.toReal_one, one_mul]

variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]
    {d m : ℕ} {c : Fin d → X → ℝ}

def AnchorAt (c : Fin d → X → ℝ) (m : ℕ) (μ : Measure X) (x : X) (h : ℝ) : Prop :=
  ∃ P : ProbabilityMeasure (Row c (m+1)),
    (∀ U : Set X, IsOpen U → (P : Measure (Row c (m+1))).real (ev 0 ⁻¹' U) ≤ U.indicator 1 x) ∧
    ∀ i : Fin m, ∀ U : Set X, IsOpen U →
      (P : Measure (Row c (m+1))).real (ev i.succ ⁻¹' U) ≤ 2*h*μ.real U

omit [SecondCountableTopology X] in
theorem project_le {Y : Type*} [MeasurableSpace Y] {P : Measure Y}
    [IsFiniteMeasure P] {g : Y → X} (hg : Measurable g)
    {ν : Measure X} [IsFiniteMeasure ν] [ν.OuterRegular]
    (h : ∀ U, IsOpen U → P.real (g ⁻¹' U) ≤ ν.real U) :
    P.map g ≤ ν := by
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hu => ?_
  apply (measure_mono hs : P.map g s ≤ P.map g U).trans
  rw [Measure.map_apply hg hu.measurableSet]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h U hu)

theorem aggregate_anchors [CompactSpace (Row c (m+1))]
    {μ β : Measure X} [IsProbabilityMeasure μ] [IsFiniteMeasure β]
    {H : X → ℝ} (hH : Integrable H β)
    (hp : ∀ᵐ x ∂β, 0 ≤ H x) (ha : ∀ᵐ x ∂β, AnchorAt c m μ x (H x)) :
    ∃ W : Measure (Row c (m+1)), IsFiniteMeasure W ∧ W univ = β univ ∧
      W.map (ev 0) = β ∧ ∀ i : Fin m, ∀ s : Set X, MeasurableSet s →
        W.real (ev i.succ ⁻¹' s) ≤ 2*(∫ x, H x ∂β)*μ.real s := by
  let O := {U : Set X // IsOpen U}
  let J := Fin (m+1) × O
  let U : J → Set (Row c (m+1)) := fun j => ev j.1 ⁻¹' j.2.val
  let b : X → J → ℝ := fun x j =>
    if j.1 = 0 then j.2.val.indicator 1 x else 2*H x*μ.real j.2.val
  have ho (j : J) : IsOpen (U j) :=
    j.2.property.preimage ((continuous_apply j.1).comp continuous_subtype_val)
  have hi (j : J) : Integrable (fun x => b x j) β := by
    unfold b
    by_cases he : j.1 = 0
    · simp only [he, ite_true]
      exact (integrable_const (1:ℝ)).indicator j.2.property.measurableSet
    · simp only [ite_eq_right he]
      exact (hH.const_mul 2).mul_const _
  have hw : ∀ᵐ x ∂β, feasible U (b x) := by
    filter_upwards [ha] with x hx
    obtain ⟨P,h0,h1⟩ := hx
    refine ⟨P, ?_⟩
    rintro ⟨i,V⟩
    induction i using Fin.cases with
    | zero => simpa [U,b] using h0 V.val V.property
    | succ i => simpa [U,b] using h1 i V.val V.property
  obtain ⟨W,hW,mass,hw'⟩ := finite_constraints U ho b hi hw
  refine ⟨W,hW,mass,?_,?_⟩
  · apply Measure.eq_of_le_of_measure_univ_eq
    · apply project_le (mev 0)
      intro V hv
      simpa only [U,b, ite_true, integral_indicator_one hv.measurableSet] using hw' (0,⟨V,hv⟩)
    · rw [Measure.map_apply (mev 0) MeasurableSet.univ, preimage_univ, mass]
  · intro i s hs
    let M := 2*(∫ x, H x ∂β)
    have hm : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg_of_ae hp)
    let ν := ENNReal.ofReal M • μ
    have hn : IsFiniteMeasure ν :=
      ⟨lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))⟩
    have hv (V : Set X) : ν.real V = M*μ.real V := by
      simp only [ν, Measure.real_def, Measure.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hm]
    have hh : W.map (ev i.succ) ≤ ν := by
      apply project_le (mev i.succ)
      intro V hV
      rw [hv]
      simpa only [U,b, Fin.succ_ne_zero, ite_false, integral_mul_const, integral_const_mul, M]
        using hw' (i.succ, ⟨V,hV⟩)
    change W.real _ ≤ M*μ.real s
    rw [← hv, Measure.real_def, ← Measure.map_apply (mev i.succ) hs]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hh s)
end ConvexMix
