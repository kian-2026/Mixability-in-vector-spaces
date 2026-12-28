import TiltDefs
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Regular

open MeasureTheory Set Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath

/-!
# A measurable choice of couplings with a prescribed shift

Intersect each compact fibre successively with complements of basic open
sets, retaining a constraint exactly when the fibre stays nonempty. This
gives measurable preimages of all basic open sets without a uniqueness
hypothesis on optimal couplings. The final measure-valued map is measurable
for the evaluation sigma-algebra.
-/
section Selection
variable {W P : Type} [MeasurableSpace W] [TopologicalSpace P]

private def Hit (S : W → Set P) (C : Set P) := {w | (S w ∩ C).Nonempty}

private structure Good (S : W → Set P) : Prop where
  closed : ∀ w, IsClosed (S w)
  nonempty : ∀ w, (S w).Nonempty
  hit : ∀ C, IsClosed C → MeasurableSet (Hit S C)

open Classical in
private def shrink (S : W → Set P) (C : Set P) (w : W) :=
  if (S w ∩ C).Nonempty then S w ∩ C else S w

private theorem shrink_good {S : W → Set P} (h : Good S) {C : Set P} (hc : IsClosed C) :
    Good (shrink S C) := by
  classical
  constructor
  · intro w
    unfold shrink
    split
    · exact (h.closed w).inter hc
    · exact h.closed w
  · intro w
    unfold shrink
    split
    · assumption
    · exact h.nonempty w
  · intro D hd
    have e : Hit (shrink S C) D =
        (Hit S C ∩ Hit S (C ∩ D)) ∪ ((Hit S C)ᶜ ∩ Hit S D) := by
      ext w
      simp only [Hit,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,shrink]
      split
      · rename_i hw
        simp [hw, inter_assoc]
      · rename_i hw
        simp [hw]
    rw [e]
    exact ((h.hit C hc).inter (h.hit _ (hc.inter hd))).union
      ((h.hit C hc).compl.inter (h.hit D hd))

variable [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace P] [SecondCountableTopology P] [Nonempty P]

/-- A closed graph with nonempty fibres in a compact second-countable
space admits a selector whose open preimages are measurable. -/
private theorem compact_selector {G : W → P → Prop}
    (hcl : IsClosed {q : W × P | G q.1 q.2}) (hne : ∀ w, ∃ p, G w p) :
    ∃ u : W → P, (∀ w, G w (u w)) ∧ ∀ U, IsOpen U → MeasurableSet (u ⁻¹' U) := by
  classical
  obtain ⟨B,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis P
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨D,hd,_,_⟩ := hb.exists_subset_of_mem_open (mem_univ p) isOpen_univ
  obtain ⟨U,rfl⟩ := hc.exists_eq_range ⟨D,hd⟩
  have ho (i : ℕ) : IsOpen (U i) := hb.isOpen (mem_range_self i)
  let S : ℕ → W → Set P :=
    Nat.rec (motive := fun _ => W → Set P) (fun w => {p | G w p})
      (fun i s => shrink s (U i)ᶜ)
  have hg (i : ℕ) : Good (S i) := by
    induction i with
    | zero =>
      constructor
      · intro w
        exact hcl.preimage (continuous_const.prodMk continuous_id :
          Continuous (fun p : P => (w,p)))
      · exact hne
      · intro C hC
        have he : Hit (S 0) C =
            Prod.fst '' ({q : W × P | G q.1 q.2} ∩ Prod.snd ⁻¹' C) := by
          ext w
          constructor
          · rintro ⟨z,hz,hCz⟩
            exact ⟨(w,z),⟨hz,hCz⟩,rfl⟩
          · rintro ⟨⟨w,z⟩,⟨hz,hCz⟩,rfl⟩
            exact ⟨z,hz,hCz⟩
        rw [he]
        exact (isClosedMap_fst_of_compactSpace _
          (hcl.inter (hC.preimage continuous_snd))).measurableSet
    | succ i ih => exact shrink_good ih (ho i).isClosed_compl
  have hh (w : W) : (⋂ i, S i w).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      _ (fun i => (hg i).nonempty w) ((hg 0).closed w).isCompact (fun i => (hg i).closed w)
    intro i
    change shrink (S i) (U i)ᶜ w ⊆ S i w
    unfold shrink
    split
    · exact inter_subset_left
    · exact Subset.rfl
  choose u hu using hh
  have mem (i : ℕ) (w : W) := mem_iInter.mp (hu w) i
  refine ⟨u,fun w => mem 0 w,?_⟩
  have hbasic (i : ℕ) : MeasurableSet (u ⁻¹' U i) := by
    have he : u ⁻¹' U i = (Hit (S i) (U i)ᶜ)ᶜ := by
      ext w
      change u w ∈ U i ↔ ¬ (S i w ∩ (U i)ᶜ).Nonempty
      constructor
      · intro hw hne'
        have ha := mem (i+1) w
        change u w ∈ shrink (S i) (U i)ᶜ w at ha
        rw [shrink, ite_eq_left hne'] at ha
        exact ha.2 hw
      · intro hn
        by_contra hno
        exact hn ⟨_,mem i w,hno⟩
    rw [he]
    exact ((hg i).hit _ (ho i).isClosed_compl).compl
  intro O hO
  have he : u ⁻¹' O = ⋃ i : ℕ, ⋃ (_ : U i ⊆ O), u ⁻¹' U i := by
    ext w
    simp only [mem_preimage,mem_iUnion,exists_prop]
    constructor
    · intro hw
      obtain ⟨_,⟨i,rfl⟩,hi,hs⟩ := hb.exists_subset_of_mem_open hw hO
      exact ⟨i,hs,hi⟩
    · rintro ⟨i,hs,hi⟩
      exact hs hi
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hbasic i

end Selection

section Tests

variable {T W : Type} [MeasurableSpace T] [MetricSpace T] [BorelSpace T] [CompactSpace T]
    [MeasurableSpace W]

private theorem cont_test {f : T → ℝ} (hf : Continuous f) :
    Continuous (fun p : ProbabilityMeasure T => ∫ x, f x ∂(p : Measure T)) :=
  ProbabilityMeasure.continuous_integral_continuousMap (⟨f,hf⟩ : C(T,ℝ))

private theorem select_meas (u : W → ProbabilityMeasure T)
    (hu : ∀ U, IsOpen U → MeasurableSet (u ⁻¹' U)) :
    Measurable (fun w => (u w : Measure T)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set T | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen
  intro U hU
  change IsOpen U at hU
  apply measurable_of_Ioi
  intro r
  apply hu {p : ProbabilityMeasure T | r < (p : Measure T) U}
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  change r < (p : Measure T) U at hp
  rw [hU.measure_eq_biSup_integral_continuous] at hp
  simp only [lt_iSup_iff,exists_prop] at hp
  obtain ⟨f,hf,hs,hn,hm,hp⟩ := hp
  refine ⟨{q : ProbabilityMeasure T | r < ENNReal.ofReal (∫ x, f x ∂(q : Measure T))},
    ?_,isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (cont_test hf)),hp⟩
  intro q hq
  change r < (q : Measure T) U
  rw [hU.measure_eq_biSup_integral_continuous]
  simp only [lt_iSup_iff,exists_prop]
  exact ⟨f,hf,hs,hn,hm,hq⟩

private theorem measure_of_test {σ ρ : Measure T} [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (h : ∀ f : T → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
       (∫ x, f x ∂σ) ≤ ∫ x, f x ∂ρ) : σ ≤ ρ := by
  apply Measure.le_iff.mpr
  intro S _
  rw [S.measure_eq_iInf_isOpen ρ]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hu => (measure_mono hs).trans ?_
  rw [hu.measure_eq_biSup_integral_continuous,hu.measure_eq_biSup_integral_continuous]
  exact iSup_mono fun f => iSup_mono fun hf => iSup_mono fun _ =>
    iSup_mono fun hn => iSup_mono fun _ => ENNReal.ofReal_le_ofReal (h f hf hn)

private theorem band_of_tests {μ ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ f : T → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
       a * (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν ∧ (∫ x, f x ∂ν) ≤ b * ∫ x, f x ∂μ) :
    Band μ a b ν := by
  have hfinite (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
    ⟨by simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using
      (ENNReal.ofReal_lt_top (r := c))⟩
  let := hfinite a
  let := hfinite b
  have hl : ENNReal.ofReal a • μ ≤ ν := by
    apply measure_of_test
    intro f hf hn
    rw [integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul]
    exact (h f hf hn).1
  have hr : ν ≤ ENNReal.ofReal b • μ := by
    apply measure_of_test
    intro f hf hn
    rw [integral_smul_measure,ENNReal.toReal_ofReal hb,smul_eq_mul]
    exact (h f hf hn).2
  intro S _
  have hS := And.intro (ENNReal.toReal_mono (measure_ne_top _ _) (hl S))
    (ENNReal.toReal_mono (measure_ne_top _ _) (hr S))
  simpa only [Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] using hS

end Tests

section Tilt

variable {d : ℕ}
variable {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Y : X → (EuclideanSpace ℝ (Fin d))} {α κ A z : ℝ}

set_option maxHeartbeats 500000 in
private theorem closed_tilt (hY : Continuous Y) (ha : 0 ≤ α) (hz : z ≤ 1) :
    IsClosed {p : {w : (EuclideanSpace ℝ (Fin d)) // α*‖w‖ ≤ z} × ProbabilityMeasure (X × X) |
      TiltFeasible μ Y α κ A p.1.val (p.2 : Measure (X × X))} := by
  let P := {w : (EuclideanSpace ℝ (Fin d)) // α*‖w‖ ≤ z} × ProbabilityMeasure (X × X)
  let V := fun p : P => p.1.val
  let F := fun p : P => p.2.map Prod.fst
  let M := fun p : P => p.2.map Prod.snd
  let S := {p : P | TiltFeasible μ Y α κ A (V p) (p.2 : Measure (X × X))}
  have hv : Continuous V := continuous_subtype_val.comp continuous_fst
  have hf : Continuous F := (ProbabilityMeasure.continuous_map continuous_fst).comp continuous_snd
  have hm : Continuous M := (ProbabilityMeasure.continuous_map continuous_snd).comp continuous_snd
  have hl (p : P) : 0 ≤ 1-α*‖V p‖ := sub_nonneg.mpr (p.1.property.trans hz)
  have hu (p : P) : 0 ≤ 1+α*‖V p‖ := add_nonneg zero_le_one (mul_nonneg ha (norm_nonneg _))
  change IsClosed S
  apply isClosed_of_closure_subset
  intro p hp
  have extendClosed {Q : P → Prop} (c : IsClosed {q | Q q})
      (h : ∀ q, TiltFeasible μ Y α κ A (V q) (q.2 : Measure (X × X)) → Q q) : Q p :=
    closure_minimal (s := S) (fun q hq => h q hq) c hp
  refine ⟨inferInstance,?_,?_,?_,?_,?_⟩
  · let μ₀ : ProbabilityMeasure X := ⟨μ,inferInstance⟩
    have he : F p = μ₀ :=
      extendClosed (isClosed_eq hf (continuous_const (y := μ₀)))
        (fun _ hq => ProbabilityMeasure.toMeasure_injective hq.2.1)
    exact congrArg ProbabilityMeasure.toMeasure he
  · refine band_of_tests (μ := μ) (ν := (M p : Measure X)) (hl p) (hu p) ?_
    intro f hfc hn
    have htest := (cont_test hfc).comp hm
    constructor
    · exact extendClosed (isClosed_le
        ((continuous_const.sub (continuous_const.mul hv.norm)).mul continuous_const) htest)
        (fun q hq => (hq.2.2.1.integrals (hl q) (hu q) hfc hn).1)
    · exact extendClosed (isClosed_le htest
        ((continuous_const.add (continuous_const.mul hv.norm)).mul continuous_const))
        (fun q hq => (hq.2.2.1.integrals (hl q) (hu q) hfc hn).2)
  · intro f hfc
    exact extendClosed (isClosed_le ((((cont_test hfc).comp hm).sub continuous_const).pow 2)
      (((continuous_const.mul hv.norm).pow 2).mul continuous_const))
      (fun _ hq => hq.2.2.2.1 f hfc)
  · apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro l
    have hc : Continuous (fun q : P => l (∫ x, Y x ∂(M q : Measure X))) := by
      have ht := (cont_test (l.continuous.comp hY)).comp hm
      convert ht using 1
      funext q
      exact (l.integral_comp_comm (hY.integrable_of_hasCompactSupport
        (μ := (M q : Measure X)) (.of_compactSpace _))).symm
    exact extendClosed (isClosed_eq hc (l.continuous.comp hv))
      (fun q hq => congrArg l hq.2.2.2.2.1)
  · have hc : Continuous (fun x : X × X => ‖Y x.1 - Y x.2‖^2) :=
      ((hY.comp continuous_fst).sub (hY.comp continuous_snd)).norm.pow 2
    exact extendClosed (isClosed_le ((cont_test hc).comp continuous_snd)
      (continuous_const.mul (hv.norm.pow 2))) (fun q hq => hq.2.2.2.2.2)

private theorem choose_measures {W T : Type} [MeasurableSpace W] [TopologicalSpace W]
    [OpensMeasurableSpace W] [MeasurableSpace T] [MetricSpace T] [BorelSpace T]
    [CompactSpace T] [Nonempty T] (G : W → Measure T → Prop)
    (hc : IsClosed {p : W × ProbabilityMeasure T | G p.1 p.2})
    (he : ∀ w, ∃ π, IsProbabilityMeasure π ∧ G w π) :
    ∃ π : W → Measure T, Measurable π ∧ ∀ w, G w (π w) := by
  obtain ⟨x⟩ := ‹Nonempty T›
  let _ : Nonempty (ProbabilityMeasure T) := ⟨⟨Measure.dirac x,inferInstance⟩⟩
  have hn (w : W) : ∃ π : ProbabilityMeasure T, G w π := by
    obtain ⟨π,hi,hπ⟩ := he w
    exact ⟨⟨π,hi⟩,hπ⟩
  obtain ⟨u,hu,hm⟩ := compact_selector (W := W) (P := ProbabilityMeasure T)
    (G := fun w π => G w π) hc hn
  exact ⟨fun w => (u w : Measure T),select_meas (T := T) u hm,hu⟩

/-- A family of pointwise admissible couplings on the permitted shift ball
can be chosen measurably without weakening any of the constants. -/
theorem measurable_tilt (hY : Continuous Y) (ha : 0 ≤ α) (hz : z ≤ 1)
    (h : ∀ w : (EuclideanSpace ℝ (Fin d)), α*‖w‖ ≤ z → ∃ π, TiltFeasible μ Y α κ A w π) :
    ∃ π : {w : (EuclideanSpace ℝ (Fin d)) // α*‖w‖ ≤ z} → Measure (X × X), Measurable π ∧
       ∀ w, TiltFeasible μ Y α κ A w.val (π w) := by
  obtain ⟨x₀, _⟩ := (Eventually.of_forall (f := ae μ) fun _ => trivial).exists
  let _ : Nonempty X := ⟨x₀⟩
  refine choose_measures (W := {w : (EuclideanSpace ℝ (Fin d)) // α*‖w‖ ≤ z}) (T := X × X)
    (fun w π => TiltFeasible μ Y α κ A w.val π)
    (closed_tilt (μ := μ) (κ := κ) (A := A) hY ha hz) ?_
  intro w
  obtain ⟨π,hπ⟩ := h w.val w.property
  exact ⟨π,hπ.1,hπ⟩

end Tilt
end ConvexMix.DensityPath

