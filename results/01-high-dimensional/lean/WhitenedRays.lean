import Interior
import Attain
import Restoration
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

open scoped RealInnerProductSpace
namespace Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => (EuclideanSpace ℝ (Fin d))
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem interior_rays (hd : 0 < d) :
    Geometry.InteriorRays K.uniform (K.white L) ((fun v => L (v - K.centroid)) '' K.K) := by
  intro p hp
  let F : V → E := fun v => L (v - K.centroid)
  have hf : Continuous F := L.continuous.comp (continuous_id.sub continuous_const)
  have hi : Function.Injective F := fun a b hab => sub_left_inj.mp (L.injective hab)
  obtain ⟨v,hv,rfl⟩ := interior_subset hp
  let x : K.K := ⟨v,hv⟩
  have hx : x.val ∈ interior K.K := by
    rw [mem_interior_iff_mem_nhds]
    have hh := (hf.tendsto v) (mem_interior_iff_mem_nhds.mp hp)
    change F ⁻¹' (F '' K.K) ∈ 𝓝 v at hh
    rw [Set.preimage_image_eq _ hi] at hh
    exact hh
  refine ⟨K.frac x,F ∘ K.tip x,K.frac_meas hx,hf.measurable.comp (K.tip_meas hx),
    Eventually.of_forall (K.frac_range x),K.frac_cdf hd hx,?_,?_,?_⟩
  · exact (K.frac_independent hd hx).comp measurable_id hf.measurable
  · exact Eventually.of_forall fun z => ⟨K.tip x z,K.tip_mem hx z,rfl⟩
  · filter_upwards with z
    change L (z.val-K.centroid) = (1-K.frac x z) • L (x.val-K.centroid) +
      K.frac x z • L (K.tip x z-K.centroid)
    rw [← map_smul,← map_smul,← map_add]
    apply congrArg L
    conv_lhs => rw [K.line hx z]
    rw [smul_sub,smul_sub,sub_smul (1:ℝ) _ K.centroid,one_smul]
    abel

theorem attained_white (hd : 0 < d) (j : K.K) :
    ∃ v : E, ‖v‖ = 1 ∧ K.uniform.real
       {i | 0 ≤ ⟪K.white L i,v⟫ + ⟪K.white L j,v⟫/(d:ℝ)} ≤ K.atRay d j := by
  obtain ⟨w,hw,hmin⟩ := K.attain hd (K.reflected d j)
  let u := (InnerProductSpace.toDual ℝ E).symm (-(w.comp L.symm.toContinuousLinearMap))
  have he (x : V) : ⟪L x,u⟫ = -w x := by
    rw [real_inner_comm]
    simp [u,InnerProductSpace.toDual_symm_apply]
  have hn : u ≠ 0 := by
    intro h
    apply hw
    ext x
    simpa [h] using (he x).symm
  refine ⟨‖u‖⁻¹ • u, by simp [norm_smul,(norm_pos_iff.mpr hn).ne'], ?_⟩
  apply le_trans _ hmin
  refine measureReal_mono ?_
  intro i h
  change 0 ≤ ⟪K.white L i,‖u‖⁻¹ • u⟫ + ⟪K.white L j,‖u‖⁻¹ • u⟫/(d:ℝ) at h
  simp only [white, real_inner_smul_right, he] at h
  have hl : 0 ≤ -w (i.val-K.centroid) + (-w (j.val-K.centroid))/(d:ℝ) := by
    apply nonneg_of_mul_nonneg_right _ (inv_pos.mpr (norm_pos_iff.mpr hn))
    rw [mul_add, ← mul_div_assoc]
    exact h
  change w (i.val-K.reflected d j) ≤ 0
  rw [reflected, sub_sub_eq_add_sub,map_sub,map_add,map_smul,smul_eq_mul]
  rw [div_eq_inv_mul, map_sub w i.val] at hl
  linarith
end Body
end ConvexMix
