import WhiteBall
import WhitenedRays
import LogVolume

/-! Assemble the cap and depth bounds on the original probability space. -/
open MeasureTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "E" => (EuclideanSpace ℝ (Fin d))

theorem caps_iso (L : (Fin d → ℝ) ≃L[ℝ] E)
    (iso : Geometry.Iso K.uniform (K.white L)) (h : LogVolume d) : K.Caps L (1/128) := by
  have hlc := K.log_caps L h
  have hx : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf (v : E) : Continuous (fun i => ⟪K.white L i,v⟫) := hx.inner continuous_const
  have hi (v : E) : Integrable (fun i => ⟪K.white L i,v⟫ ^ 2) K.uniform :=
    ((hf v).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (v : E) : Tail.LC K.uniform (fun i => -⟪K.white L i,v⟫) := by
    simpa only [inner_neg_right] using hlc (-v)
  intro w
  by_cases hw : w = 0
  · subst w
    norm_num [Measure.real_def]
  let u := (InnerProductSpace.toDual ℝ E).symm w
  have he : ‖u‖ = ‖w‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map w
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • u
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,he,hp.ne']
  have hf' := (hf v).integrable_of_hasCompactSupport
    (μ := K.uniform) (HasCompactSupport.of_compactSpace _)
  apply (Tail.cap_mass (hf v).measurable hf' (hi v) (iso v hv).1 (iso v hv).2
    (hlc v) (hn v)).trans
  refine measureReal_mono ?_
  intro i hi'
  change ⟪K.white L i,‖w‖⁻¹ • u⟫ ≤ -(1/128) at hi'
  rw [real_inner_smul_right,real_inner_comm,InnerProductSpace.toDual_symm_apply,
    inv_mul_le_iff₀ hp,mul_comm] at hi'
  exact hi'

/-- The same isotropic chart supplies the small-depth bound, an absolute
lower bound for caps near the origin, and both tails of each coordinate. -/
theorem ray_input (hd : 9000 ≤ d) (h : LogVolume d) : K.RayInput (1/128) 4 (1/8) := by
  obtain ⟨L,iso⟩ := K.exists_white
  have hlc := K.log_caps L h
  have hx : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf (v : E) : Continuous (fun i => ⟪K.white L i,v⟫) := hx.inner continuous_const
  have hi (v : E) : Integrable (fun i => ⟪K.white L i,v⟫ ^ 2) K.uniform :=
    ((hf v).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (v : E) : Tail.LC K.uniform (fun i => -⟪K.white L i,v⟫) := by
    simpa only [inner_neg_right] using hlc (-v)
  refine ⟨Geometry.rare_of_interior (τ := K.atRay d) hd hx.measurable iso
    (K.imageBody L) (K.imageBody_convex L) (K.imageBody_compact L)
    (K.white_ball L iso hlc) (K.white_volume L) (K.interior_rays L (by omega))
    (Eventually.of_forall (K.attained_white L (by omega))),L,?_,?_⟩
  · exact K.caps_iso L iso h
  · intro j s hs
    let v : E := EuclideanSpace.single j 1
    have hv : ‖v‖ = 1 := by simp [v]
    have ht := Tail.tails_two (hf v).measurable (hi v) (iso v hv).2 (hlc v) (hn v) hs
    simpa [v,EuclideanSpace.inner_single_right] using ht

end ConvexMix.Body
