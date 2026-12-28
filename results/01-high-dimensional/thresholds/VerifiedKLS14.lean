import GapExplicit
import VolumeRows
import KLSConstantImprovement.OriginalQuartic13999Endpoint

/-! The upstream 13.999 universal Poincaré theorem supplies the spectral
estimate for each whitened volume law in positive dimension. -/
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)

theorem verified_gap14 (hd : 1 ≤ d) : K.WhiteGap 14 :=
  (K.whiteGaps_of_universal14 hd
    KLSConstantImprovement.OriginalQuartic13999Endpoint.universal_poincare_lt_fourteen.le).1

theorem verified_volumeGap14 (hd : 1 ≤ d) : VolumeGap d 14 := by
  intro Q
  obtain ⟨L,hi⟩ := Q.exists_white
  exact ⟨L,hi,Q.verified_gap14 hd L hi⟩

end ConvexMix.Body
