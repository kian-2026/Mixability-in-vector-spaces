import RowTranscript

open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-!
# Executing a certified route

Each new pair is added by composition-product. The first projection is
fresh even though its partner depends on the past. Thus the original
row consists of independent samples, independent also of the initial
history. The ledger tracks the terminal charge and the exact sum of
expected predictable bounds.
-/

variable {X H Ω E : Type} [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableSpace Ω] {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : Measure H} [IsProbabilityMeasure Q] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {xs : List ℝ} {P t r b c u : ℝ}

private theorem iid_insert (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → X) × X => Fin.cons (α := fun _ => X) p.2 p.1)
      ((Measure.pi (fun _ : Fin n => μ)).prod μ) (Measure.pi fun _ : Fin (n+1) => μ) := by
  have hswap : MeasurePreserving Prod.swap ((Measure.pi (fun _ : Fin n => μ)).prod μ)
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) := ⟨measurable_swap,Measure.prod_swap⟩
  have he := (MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)).comp hswap
  have heq : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm ∘
        Prod.swap) = (fun p : (Fin n → X) × X => Fin.cons (α := fun _ => X) p.2 p.1) := by
    funext p
    exact Fin.insertNth_zero' p.2 p.1
  rwa [heq] at he

private theorem iid_step {n : ℕ} {start : H → Ω} {inputs : Fin n → H → X}
    (hi : MeasurePreserving (fun h => (start h,fun i => inputs i h))
      Q (ρ.prod (Measure.pi fun _ : Fin n => μ)))
    {J : ProbabilityTheory.Kernel H (X × X)} [IsMarkovKernel J]
    (hj : ∀ h, (J h).fst = μ) :
    MeasurePreserving (fun p : H × X × X =>
      (start p.1, Fin.cons (α := fun _ => X) p.2.1 (fun i => inputs i p.1)))
      (Q.compProd J) (ρ.prod (Measure.pi fun _ : Fin (n+1) => μ)) := by
  have proj : MeasurePreserving (Prod.map (id : H → H) (@Prod.fst X X))
      (Q.compProd J) (Q.prod μ) := by
    refine ⟨measurable_id.prodMap measurable_fst,?_⟩
    have he : J.map Prod.fst = ProbabilityTheory.Kernel.const H μ :=
      (ProbabilityTheory.Kernel.fst_eq J).symm.trans
        (ProbabilityTheory.Kernel.ext fun h => hj h)
    rw [← Measure.compProd_map measurable_fst,he,Measure.compProd_const]
  exact ((MeasurePreserving.id ρ).prod (iid_insert n)).comp
    ((measurePreserving_prodAssoc ρ (Measure.pi fun _ : Fin n => μ) μ).comp
      ((hi.prod (.id μ)).comp proj))

variable [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
    {Y : X → E} {v : Ω → E}

namespace Correction
variable (C : Correction μ Y r b c) {V : H → E} (hv : Measurable V)

def pair : ProbabilityTheory.Kernel H (X × X) :=
  (joint μ C.R).comap V hv

instance next_markov : IsMarkovKernel (C.pair hv) := by unfold pair; infer_instance

omit [BorelSpace E] [SecondCountableTopology E] in
theorem fresh (h : H) : (C.pair hv h).fst = μ := joint_fst (V h)

omit [BorelSpace E] [SecondCountableTopology E] in
theorem forget :
    MeasurePreserving Prod.fst (Q.compProd (C.pair hv)) Q :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

def latest (hb : 0 < b) (hc : 0 ≤ c ∧ c ≤ 1) :
    Forecast μ (Q.compProd (C.pair hv)) where
  A := H
  mA := inferInstance
  view := Prod.fst
  read := measurable_fst
  output := fun p => p.2.2
  meas := measurable_snd.snd
  predict := (C.pair hv).snd
  markov := inferInstance
  cost := fun h => fee b c (V h)
  measurable_cost := (fee_measurable b c).comp hv
  bounds := fun h =>
    ⟨(fee_bounds hb hc.1 (V h)).1,(fee_bounds hb hc.1 (V h)).2.1.trans hc.2⟩
  band := fun h => C.band (V h)
  law := by
    rw [(C.forget (Q := Q) hv).map_eq,ProbabilityTheory.Kernel.snd_eq,
      Measure.compProd_map measurable_snd]
    rfl

omit [SecondCountableTopology E] in
include hv in
theorem fee_int (Q : Measure H) [IsProbabilityMeasure Q] (hb : 0 < b) (hc : 0 ≤ c) :
    Integrable (fun h => fee b c (V h)) Q := by
  refine Integrable.of_bound ((fee_measurable b c).comp hv).aestronglyMeasurable c ?_
  filter_upwards with h
  rw [Real.norm_of_nonneg (fee_bounds hb hc (V h)).1]
  exact (fee_bounds hb hc (V h)).2.1

omit [SecondCountableTopology E] in
include hv in
theorem charge_int (Q : Measure H) [IsProbabilityMeasure Q] (b : ℝ) :
    Integrable (fun h => charge b (V h)) Q := by
  refine Integrable.of_bound ((charge_continuous b).measurable.comp hv).aestronglyMeasurable 1 ?_
  filter_upwards with h
  rw [Real.norm_of_nonneg (charge_nonneg b (V h))]
  exact charge_le _ _

theorem apply_record {h : ℝ} (hY : Measurable Y) (hb : 0 < b) (hc : 0 ≤ c ∧ c ≤ 1)
    (hl : Record xs u (∫ w, charge b (V w) ∂Q) h) :
    Record (c::xs) u
      (∫ p, charge r (V p.1 - (Y p.2.2-Y p.2.1)) ∂Q.compProd (C.pair hv))
      ((∫ p, (C.latest (Q := Q) hv hb hc).bill p ∂Q.compProd (C.pair hv)) + h) := by
  have hbill : (∫ p, (C.latest (Q := Q) hv hb hc).bill p ∂Q.compProd (C.pair hv)) =
      ∫ w, fee b c (V w) ∂Q := by
    change (∫ p, fee b c (V p.1) ∂Q.compProd (C.pair hv)) = _
    rw [← integral_map (φ := Prod.fst) (f := fun w => fee b c (V w))
      measurable_fst.aemeasurable ((fee_measurable b c).comp hv).aestronglyMeasurable,
      (C.forget (Q := Q) hv).map_eq]
  rw [hbill]
  have h0 := charge_int hv Q b
  refine Record.cons hl ?_ (expected_cost hc.1 h0
    (Eventually.of_forall fun _ => charge_nonneg _ _) (fee_int hv Q hb hc.1)
    (Eventually.of_forall fun w => (fee_bounds hb hc.1 (V w)).2.2))
  have hnext : Measurable (fun p : H × X × X => V p.1 - (Y p.2.2-Y p.2.1)) :=
    (hv.comp measurable_fst).sub ((hY.comp measurable_snd.snd).sub (hY.comp measurable_snd.fst))
  have hj := charge_int hnext (Q.compProd (C.pair hv)) r
  rw [Measure.integral_compProd hj]
  have hint := ((Measure.integrable_compProd_iff hj.aestronglyMeasurable).mp hj).2
  simp only [Real.norm_of_nonneg (charge_nonneg _ _)] at hint
  exact integral_mono hint h0 (fun w => C.drop (V w))

end Correction

namespace Transcript

variable [StandardBorelSpace X]

def startOnly [StandardBorelSpace Ω] (μ : Measure X) (Y : X → E)
    (hu : (∫ w, charge b (v w) ∂ρ) ≤ u) :
    Transcript μ Y ρ v [] b u where
  H := Ω
  mH := inferInstance
  std := inferInstance
  Q := ρ
  prob := inferInstance
  start := id
  start_m := measurable_id
  input := fun i => Fin.elim0 i
  input_m := fun i => Fin.elim0 i
  iid := by
    constructor
    · exact measurable_id.prodMk (Measurable.of_eval fun i => Fin.elim0 i)
    · rw [Measure.pi_of_empty _ (fun i => Fin.elim0 i),Measure.prod_dirac]
      congr 1
      funext a
      exact Prod.ext rfl (funext fun i => Fin.elim0 i)
  slot := fun i => Fin.elim0 i
  initial := fun i => Fin.elim0 i
  earlier := fun i => Fin.elim0 i
  seen := fun i => Fin.elim0 i
  seen_input := fun i => Fin.elim0 i
  record := by simpa using (Record.nil (u := u) hu)

set_option maxHeartbeats 600000 in
def extend (T : Transcript μ Y ρ v xs b u)
    (C : Correction μ Y t b c) (hY : Measurable Y) (hv : Measurable v)
    (hb : 0 < b) (hc : 0 ≤ c ∧ c ≤ 1) : Transcript μ Y ρ v (c::xs) t u := by
  let m := T.residual_measurable hY hv
  let R := C.pair m
  let Q' := T.Q.compProd R
  have hp : MeasurePreserving Prod.fst Q' T.Q := C.forget m
  let B : Forecast μ Q' := C.latest (Q := T.Q) m hb hc
  let Z : Fin (xs.length+1) → Forecast μ Q' :=
    Fin.cons B (fun i => (T.slot i).pull hp)
  let U : Fin (xs.length+1) → T.H × X × X → X :=
    Fin.cons (fun p => p.2.1) (fun i p => T.input i p.1)
  have hz0 : Z 0 = B := Fin.cons_zero _ _
  have hzs (i : Fin xs.length) : Z i.succ = (T.slot i).pull hp := Fin.cons_succ _ _ _
  have hu0 : U 0 = fun p => p.2.1 := Fin.cons_zero _ _
  have hus (i : Fin xs.length) : U i.succ = fun p => T.input i p.1 := Fin.cons_succ _ _ _
  refine ⟨T.H × X × X,inferInstance,inferInstance,Q',inferInstance,
    T.start ∘ Prod.fst,T.start_m.comp measurable_fst,U,?_,?_,Z,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [hu0]; exact measurable_snd.fst
    | succ i => rw [hus]; exact (T.input_m i).comp measurable_fst
  · have he (p : T.H × X × X) : (fun i => U i p) =
        Fin.cons (α := fun _ => X) p.2.1 (fun i => T.input i p.1) := by
      funext i
      cases i using Fin.cases with
      | zero => rw [hu0,Fin.cons_zero]
      | succ i => rw [hus,Fin.cons_succ]
    change MeasurePreserving (fun p => (T.start p.1,fun i => U i p)) Q' _
    simp_rw [he]
    exact iid_step T.iid (C.fresh m)
  · intro i
    cases i using Fin.cases with
    | zero => rw [hz0]; exact observed_pull T.start_m Prod.fst
    | succ i =>
      rw [hzs,Forecast.pull_past]
      exact observed_pull (T.initial i) Prod.fst
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      rw [hzs,Forecast.pull_past]
      cases i using Fin.cases with
      | zero => rw [hz0]; exact MeasurableSpace.comap_mono (T.slot j).sub
      | succ i =>
        rw [hzs,Forecast.pull_past]
        exact MeasurableSpace.comap_mono (T.earlier i j (Fin.succ_lt_succ_iff.mp hij))
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      rw [hzs]
      cases i using Fin.cases with
      | zero => rw [hz0]; exact observed_pull (T.slot j).meas Prod.fst
      | succ i =>
        rw [hzs,Forecast.pull_past]
        exact observed_pull (T.seen i j (Fin.succ_lt_succ_iff.mp hij)) Prod.fst
  · intro i j hij
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      rw [hus]
      cases i using Fin.cases with
      | zero => rw [hz0]; exact observed_pull (T.input_m j) Prod.fst
      | succ i =>
        rw [hzs,Forecast.pull_past]
        exact observed_pull (T.seen_input i j (Fin.succ_lt_succ_iff.mp hij)) Prod.fst
  · have eres (p : T.H × X × X) :
        v ((T.start ∘ Prod.fst) p) - ∑ i, (Y ((Z i).output p)-Y (U i p)) =
          T.residual p.1 - (Y p.2.2-Y p.2.1) := by
      rw [Fin.sum_univ_succ]
      simp only [hz0,hu0,hzs,hus]
      rw [add_comm,← sub_sub]
      rfl
    have ebill : (∑ i, ∫ h, (Z i).bill h ∂Q') =
        (∫ h, B.bill h ∂Q') + ∑ i, ∫ h, (T.slot i).bill h ∂T.Q := by
      rw [Fin.sum_univ_succ,hz0]
      apply congrArg (_ + ·)
      exact Finset.sum_congr rfl (fun i _ => by rw [hzs,Forecast.pull_bill])
    change Record (c::xs) u
      (∫ p, charge t (v ((T.start ∘ Prod.fst) p) -
        ∑ i : Fin (xs.length+1), (Y ((Z i).output p)-Y (U i p))) ∂Q')
      (∑ i : Fin (xs.length+1), ∫ h, (Z i).bill h ∂Q')
    rw [ebill]
    simp_rw [eres]
    exact C.apply_record m hY hb hc T.record

end Transcript

/-- Realize every correction, starting from an arbitrary random history.
Its joint law with the fresh inputs is the product law. -/
theorem Route.run {d : ℕ} [StandardBorelSpace Ω] (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (route : Route P xs t b) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (v : Ω → EuclideanSpace ℝ (Fin d)) (hv : Measurable v)
    (hu : (∫ w, charge b (v w) ∂ρ) ≤ u) :
    Nonempty (Transcript K.uniform (K.white L) ρ v xs t u) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hY : Measurable (K.white L) :=
    (L.continuous.comp (continuous_subtype_val.sub continuous_const)).measurable
  induction route with
  | nil ht => exact ⟨Transcript.startOnly _ _ hu⟩
  | cons st route ih =>
    obtain ⟨T⟩ := ih hu
    obtain ⟨C⟩ := Step.correction K L hd hi hp hP st
    exact ⟨T.extend C hY hv (st.1.trans_le st.2.1) st.coefficient⟩

end ConvexMix.Schedule

