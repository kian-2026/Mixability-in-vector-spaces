import RepeatedCut

/-!
From the one-dimensional mean absolute deviation bound to the half-volume
cuts for repeated anchors. For a minimizer of the integrated positive
part, the first variation in the minimizing direction makes its value
exactly the volume of the cut.
-/
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- A unit-ball argument for every plane through the short target.
Any nonzero plane has strictly negative values on its open neighborhood. -/
theorem short_minimizer (iso : Geometry.Iso K.uniform (K.white L))
    {y : V} (hy : ‖L (y-K.centroid)‖ < 1) :
    ∃ v : Plane d, ∀ w, K.phi y 1 v ≤ K.phi y 1 w := by
  have hball := K.white_ball L iso (K.log_caps L (BM.all_volumes d))
  let U := {z : V | ‖L (z-K.centroid)‖ < 1}
  have hU : IsOpen U := isOpen_lt
    (L.continuous.comp (continuous_id.sub continuous_const)).norm continuous_const
  have hsub : U ⊆ K.K := by
    intro z hz
    obtain ⟨a,ha,he⟩ := hball (show L (z-K.centroid) ∈ ball (0:E) 1 from
      mem_ball_zero_iff.mpr hz)
    have he' : a-K.centroid = z-K.centroid := L.injective he
    exact (sub_left_inj.mp he') ▸ ha
  apply min_cost
  intro w
  by_cases hw : w = 0
  · simpa [hw] using K.pos
  have hb : ∃ z ∈ U, w z < w y := by
    by_contra! h
    have ht : IsLocalMin w y := by
      filter_upwards [hU.mem_nhds (show y ∈ U from hy)] with z hz
      exact h z hz
    exact hw (ht.hasFDerivAt_eq_zero w.hasFDerivAt)
  have ho := hU.inter (isOpen_lt w.continuous (continuous_const (y := w y)))
  apply (ho.measure_pos volume (show (U ∩ {z | w z < w y}).Nonempty from hb)).trans_le
  apply measure_mono
  intro z hz
  exact ⟨hsub hz.1,by change w (z-y) ≤ 0; rw [map_sub]; exact sub_nonpos.mpr (le_of_lt hz.2)⟩

/-- Two times the hinge is the absolute deviation plus a linear test.
The linear functional can point in any direction in the original chart. -/
theorem half_hinge {y : V} (hy : ‖L (y-K.centroid)‖ ≤ 2/3)
    (mad : ∀ (v : E →L[ℝ] ℝ) (t : ℝ), ‖v‖ * 2/3 ≤
      ∫ x, |v (K.white L x) - t| ∂K.uniform) (w : Plane d) :
    volume.real K.K ≤ 2 * K.phi y 1 w := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let u := w.comp L.symm.toContinuousLinearMap
  let t : ℝ := 1 + w (y-K.centroid)
  let f (x : K.K) := u (K.white L x)
  have hu (z : V) : u (L z) = w z := by simp [u]
  have ht : -‖u‖*2/3 ≤ w (y-K.centroid) := by
    have hm := (u.le_opNorm (L (y-K.centroid))).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rw [hu,Real.norm_eq_abs] at hm
    linarith [(abs_le.mp hm).1]
  have hf : Continuous f :=
    u.continuous.comp (L.continuous.comp (continuous_subtype_val.sub continuous_const))
  have hi : Integrable f K.uniform :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, f x ∂K.uniform) = 0 := by
    let v := (InnerProductSpace.toDual ℝ E).symm u
    have h (x : K.K) : f x = ⟪K.white L x,v⟫ := by
      rw [real_inner_comm]
      simp [v,f,InnerProductSpace.toDual_symm_apply]
    simp_rw [h]
    exact K.white_mean L v
  have hv : 1 ≤ 2 * ∫ x, max (t-f x) 0 ∂K.uniform := by
    have eq (x : K.K) : 2*max (t-f x) 0 = |f x-t| + (t-f x) := by
      rcases le_total (f x) t with h|h
      · rw [max_eq_left (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_right (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [← integral_const_mul]
    simp_rw [eq]
    rw [integral_add (f := fun x => |f x-t|) (g := fun x => t-f x)
      (hi.sub (integrable_const _)).abs ((integrable_const _).sub hi),
      integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he]
    have hm : ‖u‖*2/3 ≤ ∫ x, |f x-t| ∂K.uniform := mad u t
    change 1 ≤ _ + (1 + w (y-K.centroid) - 0)
    linarith only [ht,hm]
  have eq (x : K.K) : t-f x = 1-w (x.val-y) := by
    unfold t f white
    rw [hu,map_sub,map_sub,map_sub]
    ring
  simp_rw [eq] at hv
  rw [uniform,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    integral_subtype_comap K.compact.measurableSet (fun z => max (1-w (z-y)) 0)] at hv
  change 1 ≤ 2*((volume.real K.K)⁻¹ * K.phi y 1 w) at hv
  have hv' := mul_le_mul_of_nonneg_left hv K.volume_pos.le
  have hpos := K.volume_pos
  field_simp at hv'
  linarith

/-- At the minimum, use the same plane for the first variation. This
removes the linear part of the integral exactly. -/
theorem hinge_volume (y : V) (v : Plane d)
    (hv : ∀ w, K.phi y 1 v ≤ K.phi y 1 w) :
    K.phi y 1 v = volume.real (K.K ∩ {z | v (z-y) ≤ 1}) := by
  let A := {z | v (z-y) ≤ 1}
  have hA : IsClosed A := isClosed_le
    (v.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hcmp := K.compact.inter_right hA
  have eq (z : V) : max (1-v (z-y)) 0 = A.indicator (fun z => 1-v (z-y)) z := by
    by_cases h : z ∈ A
    · rw [Set.indicator_of_mem h,max_eq_left (sub_nonneg.mpr h)]
    · rw [Set.indicator_of_notMem h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hi : IntegrableOn (fun z => v (z-y)) (K.K ∩ A) volume :=
    (v.continuous.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact hcmp
  have hm : (∫ z in K.K ∩ A, v (z-y) ∂volume) = 0 :=
    K.cut_first_moment y v v (null_kink y v) hv
  have hc : Integrable (fun _ => (1:ℝ)) (volume.restrict (K.K ∩ A)) :=
    integrableOn_const hcmp.measure_ne_top
  unfold phi
  simp_rw [eq]
  rw [integral_indicator hA.measurableSet,Measure.restrict_restrict hA.measurableSet,inter_comm,
    integral_sub hc hi,hm,sub_zero,setIntegral_const,
    smul_eq_mul,mul_one]

/-- Every target of whitened norm at most 2/3 is the centroid of a cut
of volume at least half the ambient volume. -/
theorem half_cut_of_mad (iso : Geometry.Iso K.uniform (K.white L))
    (mad : ∀ (v : E →L[ℝ] ℝ) (t : ℝ), ‖v‖ * 2/3 ≤
      ∫ x, |v (K.white L x) - t| ∂K.uniform)
    {y : V} (hy : ‖L (y-K.centroid)‖ ≤ 2/3) :
    ∃ Q : Body d, Q.K ⊆ K.K ∧ volume.real K.K ≤ 2*volume.real Q.K ∧ Q.centroid = y := by
  obtain ⟨v,hv⟩ := K.short_minimizer L iso (lt_of_le_of_lt hy (by norm_num))
  let A := {z | v (z-y) ≤ 1}
  have hA : IsClosed A := isClosed_le
    (v.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hcv : Convex ℝ A := by
    have he : A = {z | v z ≤ 1 + v y} := by
      ext z
      simp only [A,mem_ofPred_eq,map_sub,sub_le_iff_le_add]
    rw [he]
    exact convex_halfSpace_le v.toLinearMap.isLinear _
  have hsize := K.half_hinge L hy mad v
  rw [K.hinge_volume y v hv] at hsize
  have hpos : 0 < volume.real (K.K ∩ A) :=
    pos_of_mul_pos_right (K.volume_pos.trans_le hsize) (by norm_num)
  let Q : Body d := ⟨K.K ∩ A,K.compact.inter_right hA,K.convex.inter hcv,
    (ENNReal.toReal_pos_iff.mp hpos).1⟩
  refine ⟨Q,inter_subset_left,hsize,Q.centroid_of_moments y ?_⟩
  intro j
  exact K.cut_first_moment y v (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin d => ℝ) j) (null_kink y v) hv

theorem halfCuts_of_mad (iso : Geometry.Iso K.uniform (K.white L))
    (mad : ∀ (v : E →L[ℝ] ℝ) (t : ℝ), ‖v‖ * 2/3 ≤
      ∫ x, |v (K.white L x) - t| ∂K.uniform) :
    K.HalfCuts (fun x => ‖K.white L x‖) := by
  intro n _ _
  filter_upwards with x
  intro k _ hk _ hr
  let m := ((n-k:ℕ):ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast (show 0 < n-k by omega)
  let y := K.centroid - ((k:ℝ)/m) • (x.val - K.centroid)
  have he : y - K.centroid = -(((k:ℝ)/m) • (x.val - K.centroid)) := by unfold y; abel
  have hy : ‖L (y-K.centroid)‖ ≤ 2/3 := by
    rw [he,map_neg,map_smul,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div,div_le_iff₀ hm]
    unfold m
    rw [Nat.cast_sub hk.le]
    exact hr
  obtain ⟨Q,hq,hv,hc⟩ := K.half_cut_of_mad L iso mad hy
  refine ⟨Q,hq,hv,fun j => ?_⟩
  rw [hc]
  change (k:ℝ) * (x.val j-K.centroid j) + m * ((y - K.centroid) j) = 0
  rw [he,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  field_simp
  ring

end ConvexMix.Body
