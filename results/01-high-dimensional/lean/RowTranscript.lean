import StepRealize

open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-!
# Histories for a row of successive corrections

A slot remembers a measurable view of its past, the conditional law of
its output and the cost known from that view. The exact joint law is
retained under any measure-preserving pullback. This permits later
couplings to add information outside the row without enlarging its past.
-/

variable {X H J Ω E : Type} [MeasurableSpace X] [mH : MeasurableSpace H]
    [mJ : MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure X} {Q : Measure H} {Q' : Measure J}

structure Forecast (μ : Measure X) (Q : Measure H) where
  A : Type
  mA : MeasurableSpace A
  view : H → A
  read : Measurable view
  output : H → X
  meas : Measurable output
  predict : ProbabilityTheory.Kernel A X
  markov : IsMarkovKernel predict
  cost : A → ℝ
  measurable_cost : Measurable cost
  bounds : ∀ a, 0 ≤ cost a ∧ cost a ≤ 1
  band : ∀ a, Band μ (1-cost a) (1+cost a) (predict a)
  law : Q.map (fun h => (view h,output h)) = (Q.map view).compProd predict

attribute [instance] Forecast.mA Forecast.markov

namespace Forecast

variable (F : Forecast μ Q)

abbrev past := MeasurableSpace.comap F.view F.mA
theorem sub : F.past ≤ mH := F.read.comap_le
theorem observed : Measurable[F.past] F.view := Measurable.of_comap_le le_rfl
def bill (h : H) := F.cost (F.view h)
theorem bill_measurable : Measurable F.bill := F.measurable_cost.comp F.read
theorem predictable : Measurable[F.past] F.bill := F.measurable_cost.comp F.observed
theorem bill_int [IsFiniteMeasure Q] : Integrable F.bill Q := by
  apply Integrable.of_bound F.bill_measurable.aestronglyMeasurable 1
  filter_upwards with h
  unfold bill
  rw [Real.norm_of_nonneg (F.bounds _).1]
  exact (F.bounds _).2

def pull {π : J → H} (hπ : MeasurePreserving π Q' Q) : Forecast μ Q' where
  A := F.A
  mA := F.mA
  view := F.view ∘ π
  read := F.read.comp hπ.measurable
  output := F.output ∘ π
  meas := F.meas.comp hπ.measurable
  predict := F.predict
  markov := F.markov
  cost := F.cost
  measurable_cost := F.measurable_cost
  bounds := F.bounds
  band := F.band
  law := by
    change Q'.map ((fun h => (F.view h,F.output h)) ∘ π) =
      (Q'.map (F.view ∘ π)).compProd F.predict
    rw [← Measure.map_map (F.read.prodMk F.meas) hπ.measurable,
      ← Measure.map_map F.read hπ.measurable,hπ.map_eq]
    exact F.law

theorem pull_bill {π : J → H} (hπ : MeasurePreserving π Q' Q) :
    (∫ j, (F.pull hπ).bill j ∂Q') = ∫ h, F.bill h ∂Q := by
  change (∫ j, F.bill (π j) ∂Q') = _
  rw [← integral_map hπ.measurable.aemeasurable F.bill_measurable.aestronglyMeasurable,hπ.map_eq]

theorem pull_past {π : J → H} (hπ : MeasurePreserving π Q' Q) :
    (F.pull hπ).past = MeasurableSpace.comap π F.past :=
  (MeasurableSpace.comap_comp (m := F.mA) (f := F.view) (g := π)).symm

end Forecast

omit mH mJ in
theorem observed_pull {m : MeasurableSpace H} {T : Type} [MeasurableSpace T]
    {f : H → T} (hf : Measurable[m] f) (π : J → H) :
    Measurable[MeasurableSpace.comap π m] (f ∘ π) :=
  hf.comp (Measurable.of_comap_le le_rfl)

variable [MeasurableSpace E] [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
    {ρ : Measure Ω} {Y : X → E} {v : Ω → E} {xs : List ℝ} {t r b c u : ℝ}

/-- A transcript is numbered in reverse chronological order as in
`Route`. In particular index zero is the most recent correction. -/
structure Transcript (μ : Measure X) (Y : X → E) (ρ : Measure Ω) (v : Ω → E)
    (xs : List ℝ) (t u : ℝ) where
  H : Type
  mH : MeasurableSpace H
  std : StandardBorelSpace H
  Q : Measure H
  prob : IsProbabilityMeasure Q
  start : H → Ω
  start_m : Measurable start
  input : Fin xs.length → H → X
  input_m : ∀ i, Measurable (input i)
  iid : MeasurePreserving (fun h => (start h,fun i => input i h))
    Q (ρ.prod (Measure.pi fun _ : Fin xs.length => μ))
  slot : Fin xs.length → Forecast μ Q
  initial : ∀ i, Measurable[(slot i).past] start
  earlier : ∀ i j, i < j → (slot j).past ≤ (slot i).past
  seen : ∀ i j, i < j → Measurable[(slot i).past] (slot j).output
  seen_input : ∀ i j, i < j → Measurable[(slot i).past] (input j)
  record : Record xs u
    (∫ h, charge t (v (start h) - ∑ i, (Y ((slot i).output h)-Y (input i h))) ∂Q)
    (∑ i, ∫ h, (slot i).bill h ∂Q)

attribute [instance] Transcript.mH Transcript.std Transcript.prob

namespace Transcript
variable (T : Transcript μ Y ρ v xs t u)

def output (i : Fin xs.length) := (T.slot i).output
def residual (h : T.H) := v (T.start h) - ∑ i, (Y (T.output i h)-Y (T.input i h))

theorem residual_measurable (hY : Measurable Y) (hv : Measurable v) :
    Measurable T.residual :=
  (hv.comp T.start_m).sub (Finset.measurable_sum _ fun i _ =>
    (hY.comp (T.slot i).meas).sub (hY.comp (T.input_m i)))

end Transcript

