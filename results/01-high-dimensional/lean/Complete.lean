import Assembly
import Base
import Tower
import Reservations
import CrossView
import InitialView
import Last

/-!
# Joint sampling is a theorem
The final reduction uses only the external analysis input. In particular
it does not require an abstract sampling or a depth hypothesis.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Group

theorem joint_assembly : JointAssembly := by
  filter_upwards [eventually_ge_atTop 32768] with d hd
  intro K L t ht hu n _ _ S C hC hinit hm l he
  obtain ⟨T⟩ := K.make_tower L S (fun j => K.make_base L S hC j (hinit j)) hm
  obtain ⟨e,hy,hz⟩ := reindex S he
  have hres := reserve hd
  refine ⟨T.Ω,inferInstance,T.law,inferInstance,⟨{
    L := L
    unit := hu
    S := T.score
    sMeas := T.sMeas
    Y := T.Y
    Z := T.Z
    A := fun j => T.orig (e (.inr (.inr j)))
    aMeas := fun j => (T.orig_law _).1
    untouched := fun j => (T.orig_law _).2
    initial := T.initial
    initialSum := fun w => (T.occupy e hy hz w).trans (T.orig_sum w)
    mpos := hres.1
    msize := hres.2.1
    cross := T.cross
    update := T.update
    yMeas := T.yMeas
    last := T.last
  }⟩⟩

/-- The prescribed common-law statement, relative to the two external
analysis results. Joint sampling and repair are constructed internally. -/
theorem prescribed_of_analysis {a b H : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hH : 0 ≤ H) (hx : AnalysisInput H) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν :=
  prescribed_from_parts ha ha' hb hH hx joint_assembly

/-- Wang's high-dimensional statement, relative to the same two inputs. -/
theorem wang_of_analysis {H : ℝ} (hH : 0 ≤ H) (hx : AnalysisInput H) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform :=
  wang_from_parts hH hx joint_assembly
end ConvexMix.Body
