import ForecastLaw
import RowGlue

/-! A predicted slot and a locally completed row before common coupling. -/
open MeasureTheory ProbabilityTheory Filter Set
open ConvexMix.Group
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule
variable {X H J : Type} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace J]
    {μ σ : Measure X} {Q : Measure H} {Q' : Measure J}

structure Ticket (μ σ : Measure X) (Q : Measure H) where
  base : Measure X
  F : Forecast base Q
  tag : Bool
  tagged : tag = true → ∀ w, F.bill w = 0 ∧ F.κ w = σ
  free : tag = false → base = μ

def Ticket.ordinary (σ : Measure X) (F : Forecast μ Q) : Ticket μ σ Q :=
  ⟨μ,F,false,by simp,fun _ => rfl⟩

def Ticket.tilted (μ : Measure X) (F : Forecast σ Q)
    (h : ∀ w, F.bill w = 0 ∧ F.κ w = σ) : Ticket μ σ Q :=
  ⟨σ,F,true,fun _ => h,by simp⟩

def Ticket.pull (T : Ticket μ σ Q) {p : J → H} (hp : MeasurePreserving p Q' Q) :
    Ticket μ σ Q' where
  base := T.base
  F := T.F.pull hp
  tag := T.tag
  tagged := fun h w => T.tagged h (p w)
  free := T.free

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A local row with the opposite sum and its own original inputs.
Slots are numbered backwards, as in the validated schedule. -/
structure Completed (μ σ : Measure X) (Y : X → E) (ξ : Measure E)
    (l t : ℕ) (xs : List ℝ) (u : ℝ) where
  H : Type
  mH : MeasurableSpace H
  std : StandardBorelSpace H
  Q : Measure H
  prob : IsProbabilityMeasure Q
  orig : H → E × (Fin l → X)
  iid : MeasurePreserving orig Q (ξ.prod (Measure.pi fun _ => μ))
  slot : Fin l → Ticket μ σ Q
  count : (Finset.univ.filter (fun i => (slot i).tag = true)).card = t
  earlier : ∀ i j, i < j → (slot j).F.past ≤ (slot i).F.past
  seen : ∀ i j, i < j → Measurable[(slot i).F.past] (slot j).F.output
  bad : Set H
  event : MeasurableSet bad
  success : ∀ᵐ h ∂Q, h ∉ bad →
    rowSum Y (fun i => (slot i).F.output h) =
      rowSum Y (orig h).2 - (1/2:ℝ) • (orig h).1
  cost : ℝ
  record : Record xs u (Q.real bad) cost
  bound : (∑ i, ∫ h, (slot i).F.bill h ∂Q) ≤ cost + 2

attribute [instance] Completed.mH Completed.std Completed.prob
end ConvexMix.Schedule
