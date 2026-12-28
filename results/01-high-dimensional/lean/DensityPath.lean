import PotentialApprox
import Kantorovich

/-!
Sharp dynamic cost for changing a density, without assuming a velocity field.
Use short straight lines ending at a fixed time to test the spatial differential.
-/
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

namespace ConvexMix.DensityPath
open Stein
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem time_at (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x : E) :
    HasDerivAt (fun s => F.φ s x) (F.dt t x) t := by
  simpa using F.along t ht (fun _ => x) 0 (hasDerivAt_const t x)

theorem line_cost (F : Potential d) {t h : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hh : 0 < h) (hlt : h < t) (x w : E) :
    F.φ t (x+h • w) - F.φ (t-h) x ≤ h*‖w‖^2 := by
  let u : ℝ → E := fun s => x+(s-(t-h)) • w
  let j : ℝ → ℝ := fun s => F.φ s (u s)
  let v : ℝ → ℝ := fun s => F.dt s (u s) + ∑ i, ⟪w,axis i⟫ * F.dx s i (u s)
  have hc : ContinuousOn j (Icc (t-h) t) := by
    apply F.cont.comp (f := fun s => (s,u s))
    · exact (continuous_id.prodMk (by unfold u; fun_prop)).continuousOn
    · intro r hr
      exact ⟨⟨(sub_nonneg.mpr hlt.le).trans hr.1,hr.2.trans ht.2.le⟩,mem_univ _⟩
  have hd (s : ℝ) (hs : s ∈ Ioo (t-h) t) : HasDerivAt j (v s) s := by
    refine F.along s ⟨lt_trans (sub_pos.mpr hlt) hs.1,hs.2.trans ht.2⟩ u w ?_
    simpa [u] using (((hasDerivAt_id' s).sub_const (t-h)).smul_const w).const_add x
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope j v (sub_lt_self t hh) hc hd
  have hpt := F.subsolution s ⟨lt_trans (sub_pos.mpr hlt) hs.1,hs.2.trans ht.2⟩ (u s)
  have hsum : (∑ i, ⟪w,axis i⟫ * F.dx s i (u s)) ≤
      ∑ i, (⟪w,axis i⟫^2 + (F.dx s i (u s))^2/4) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (⟪w,axis i⟫ - F.dx s i (u s)/2)]
  rw [Finset.sum_add_distrib,atom_parseval,← Finset.sum_div] at hsum
  have hv : v s ≤ ‖w‖^2 := by unfold v; linarith
  rw [he,show t-(t-h)=h by ring] at hv
  have hm := (div_le_iff₀ hh).mp hv
  simpa [j,u,show t-(t-h)=h by ring,mul_comm] using hm

theorem spatial_cost (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x w : E) :
    fderiv ℝ (F.φ t) x w + F.dt t x ≤ ‖w‖^2 := by
  have hv : HasDerivAt (fun h : ℝ => x + h • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have ha : HasDerivAt (fun h : ℝ => F.φ t (x+h • w)) (fderiv ℝ (F.φ t) x w) 0 := by
    have he := (((F.testφ t ht).1.differentiable one_ne_zero).differentiableAt
      (x := x+(0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hv
    simpa [Function.comp_def] using he
  have hb : HasDerivAt (fun h : ℝ => F.φ (t-h) x) (-(F.dt t x)) 0 := by
    have H : HasDerivAt (fun s => F.φ s x) (F.dt t x) (t-0) := by
      simpa using time_at F ht x
    simpa [Function.comp_def] using H.comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub t)
  have he := (ha.sub hb).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  rw [sub_neg_eq_add] at he
  apply le_of_tendsto he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)] with h hh hlt
  change 0 < h at hh
  simp only [zero_add,Pi.sub_apply,zero_smul,add_zero,sub_zero,sub_self,smul_eq_mul]
  exact (inv_mul_le_iff₀ hh).mpr (line_cost F ht hh hlt x w)

theorem slope_control (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (x : E) :
    ‖fderiv ℝ (F.φ t) x‖^2 ≤ -4*F.dt t x := by
  have h := spatial_cost F ht x ((1/2 : ℝ) • grad (F.φ t) x)
  rw [← grad_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  unfold grad at h
  rw [LinearIsometryEquiv.norm_map] at h
  linarith

end ConvexMix.DensityPath
