import Bodies
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Topology

/-!
# A cut with prescribed centroid

Differentiate the integral of a hinge function at a minimum. Its derivative
in each direction is the corresponding centered first moment on the cut.
The exceptional hyperplane has zero ambient mass by hypothesis.
-/

open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

abbrev Plane (d : ℕ) := (Fin d → ℝ) →L[ℝ] ℝ
variable {d : ℕ} (B : Body d) (y : Fin d → ℝ)

def phi (a : ℝ) (v : Plane d) :=
  ∫ z in B.K, max (a - v (z-y)) 0 ∂volume

/-- Off the hinge, the scalar one-sided truncation is locally affine. -/
private theorem hinge_deriv (p q : ℝ) (hp : p ≠ 1) :
    HasDerivAt (fun t : ℝ => max (1-p + t*q) 0) (if p ≤ 1 then q else 0) 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1-p + t*q) q 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const q).const_add (1-p)
  rcases lt_or_gt_of_ne hp with h | h
  · rw [ite_eq_left h.le]
    apply hd.congr_of_eventuallyEq
    have h0 : 0 < 1-p + (0:ℝ)*q := by linarith
    filter_upwards [hd.continuousAt.tendsto.eventually (eventually_gt_nhds h0)] with t ht
    exact max_eq_left ht.le
  · rw [ite_eq_right (not_le.mpr h)]
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    have h0 : 1-p + (0:ℝ)*q < 0 := by linarith
    filter_upwards [hd.continuousAt.tendsto.eventually (eventually_lt_nhds h0)] with t ht
    exact max_eq_right ht.le

/-- Compactness makes each directional Lipschitz bound integrable.
The first variation at the minimum gives all centered linear moments. -/
theorem cut_first_moment (v w : Plane d)
    (hn : ∀ᵐ z ∂volume, v (z-y) ≠ 1)
    (hv : ∀ u, B.phi y 1 v ≤ B.phi y 1 u) :
    (∫ z in B.K ∩ {z | v (z-y) ≤ 1}, w (z-y) ∂volume) = 0 := by
  let A := {z | v (z-y) ≤ 1}
  let f := fun z => w (z-y)
  let F := fun (t : ℝ) z => max (1-v (z-y) + t * f z) 0
  have hA : MeasurableSet A := (isClosed_le
    (v.continuous.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hf : Continuous f := w.continuous.comp (continuous_id.sub continuous_const)
  have hF : ∀ t, Continuous (F t) := by
    intro t
    exact ((continuous_const.sub (v.continuous.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul hf)).max continuous_const
  have hlip : ∀ᵐ z ∂volume.restrict B.K,
      LipschitzOnWith (Real.nnabs (f z)) (fun t => F t z) univ := by
    filter_upwards with z
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs]
    dsimp only [F]
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    rw [show 1-v (z-y) + a*f z - (1-v (z-y) + b*f z) = f z * (a-b) by ring, abs_mul]
  have hdiff : ∀ᵐ z ∂volume.restrict B.K,
      HasDerivAt (fun t => F t z) (A.indicator f z) 0 := by
    filter_upwards [ae_restrict_of_ae hn] with z hz
    rw [Set.indicator]
    exact hinge_deriv (v (z-y)) (f z) hz
  obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume.restrict B.K) (F := F) (F' := A.indicator f)
    (bound := f) (x₀ := (0:ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).continuousOn.integrableOn_compact B.compact)
    (hf.measurable.indicator hA).aestronglyMeasurable hlip
    (hf.continuousOn.integrableOn_compact B.compact) hdiff
  have hid : ∀ t : ℝ, (∫ z in B.K, F t z ∂volume) = B.phi y 1 (v - t • w) := by
    intro t
    apply integral_congr_ae
    filter_upwards with z
    simp only [F, f, sub_apply, smul_apply, smul_eq_mul]
    rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]
  have hmin : IsLocalMin (fun t => ∫ z in B.K, F t z ∂volume) 0 := by
    filter_upwards with t
    change (∫ z in B.K, F 0 z ∂volume) ≤ (∫ z in B.K, F t z ∂volume)
    rw [hid, hid, zero_smul, sub_zero]
    exact hv _
  have he := hmin.hasDerivAt_eq_zero hder
  rw [integral_indicator hA, Measure.restrict_restrict hA, inter_comm] at he
  exact he

/-- Converting the unnormalized coordinate moments into the barycenter
of the uniform law on the body subtype. -/
theorem centroid_of_moments
    (hm : ∀ j : Fin d, (∫ z in B.K, z j - y j ∂volume) = 0) : B.centroid = y := by
  funext j
  have hpos : 0 < volume.real B.K :=
    ENNReal.toReal_pos B.pos.ne' B.compact.measure_lt_top.ne
  have h := hm j
  rw [integral_sub ((continuous_apply j).continuousOn.integrableOn_compact B.compact)
    (integrableOn_const B.compact.measure_ne_top), setIntegral_const, smul_eq_mul,
    sub_eq_zero] at h
  unfold centroid uniform
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_subtype_comap B.compact.measurableSet (fun z => z j), h]
  exact inv_mul_cancel_left₀ hpos.ne' _

/-- A minimum of the integrated hinge produces a compact convex subbody.
It has the prescribed centroid and retains at least a fraction 1/H of the
ambient volume, whenever every closed halfspace through y has this bound. -/
theorem cut_with_centroid {H : ℝ} (hH : 0 < H)
    (hdep : ∀ w : Plane d, volume.real B.K ≤ H * volume.real (B.K ∩ {z | w (z-y) ≤ 0}))
    (hn : ∀ v : Plane d, ∀ᵐ z ∂volume, v (z-y) ≠ 1)
    (hmin : ∃ v : Plane d, ∀ w, B.phi y 1 v ≤ B.phi y 1 w) :
    ∃ Q : Body d, Q.K ⊆ B.K ∧ Q.centroid = y ∧ volume.real B.K ≤ H * volume.real Q.K := by
  obtain ⟨v, hv⟩ := hmin
  let A := {z | v (z-y) ≤ 1}
  have hclosed : IsClosed A := isClosed_le
    (v.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hconvex : Convex ℝ A := by
    have he : A = {z | v z ≤ 1 + v y} := by
      ext z
      simp only [A, mem_ofPred_eq, map_sub, sub_le_iff_le_add]
    rw [he]
    exact convex_halfSpace_le v.toLinearMap.isLinear _
  have hcp := B.compact.inter_right hclosed
  have hs : B.K ∩ {z | v (z-y) ≤ 0} ⊆ B.K ∩ A := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change v (z-y) ≤ 1
    exact le_trans (show v (z-y) ≤ 0 from hz.2) zero_le_one
  have hsize := (hdep v).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono hs hcp.measure_ne_top) hH.le)
  have hpos : 0 < volume.real B.K :=
    ENNReal.toReal_pos B.pos.ne' B.compact.measure_lt_top.ne
  have hq := pos_of_mul_pos_right (hpos.trans_le hsize) hH.le
  let Q : Body d := ⟨B.K ∩ A, hcp, B.convex.inter hconvex, (ENNReal.toReal_pos_iff.mp hq).1⟩
  refine ⟨Q, inter_subset_left, Q.centroid_of_moments y ?_, hsize⟩
  intro j
  exact B.cut_first_moment y v (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin d => ℝ) j) (hn v) hv

end ConvexMix.Body
