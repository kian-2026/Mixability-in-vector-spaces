import GapExplicit
import VolumeRows
import ActualKLS149963Endpoints

/-! The unconditional 14.9963 bound from the upstream 14 proof already
suffices for the row schedule with P = 25. -/
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)

theorem verified_gap25 (hd : 1 ≤ d) : K.WhiteGap 25 := by
  have h : KLS.universalPoincareConstant ≤ 25 :=
    KLS149963.universalPoincareUpper_lt_fifteen.le.trans (by norm_num)
  simpa using K.whiteGap_of_universal (C := 25) hd (by simpa using h)

theorem verified_volumeGap25 (hd : 1 ≤ d) : VolumeGap d 25 := by
  intro Q
  obtain ⟨L,hi⟩ := Q.exists_white
  exact ⟨L,hi,Q.verified_gap25 hd L hi⟩

end ConvexMix.Body
