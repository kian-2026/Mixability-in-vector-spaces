import HalfVolume
import UniformVolume
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Cuts at interior points and at means of dominated laws

The same minimizing halfspace works simultaneously for every probability
measure with a given expectation. In particular, its relative volume is
at least the reciprocal of each admissible density bound.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)

private theorem grant_integrability {η : Measure V} {D : ℝ}
    (hη : η ≤ ENNReal.ofReal D • ((volume K.K)⁻¹ • volume.restrict K.K)) :
    Integrable (fun x : V => x) η := by
  have h : Integrable (fun x : V => x) (volume.restrict K.K) :=
    continuous_id.continuousOn.integrableOn_compact K.compact
  exact ((h.smul_measure (ENNReal.inv_ne_top.mpr K.pos.ne')).smul_measure
    ENNReal.ofReal_ne_top).mono_measure hη

/-- Domination by volume puts the barycentre in the open interior. -/
theorem interior_of_dominated_mean {y : V} {η : Measure V} [IsProbabilityMeasure η]
    {D : ℝ} (hη : η ≤ ENNReal.ofReal D • ((volume K.K)⁻¹ • volume.restrict K.K))
    (hm : (∫ x, x ∂η) = y) : y ∈ interior K.K := by
  have hin : ∀ᵐ x ∂η, x ∈ interior K.K := by
    rw [ae_iff]
    apply le_zero_iff.mp
    apply (hη _).trans
    rw [Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply' K.compact.measurableSet]
    have hz : volume ({x | ¬ x ∈ interior K.K} ∩ K.K) = 0 :=
      measure_mono_null (t := frontier K.K) (fun _ h => ⟨subset_closure h.2,h.1⟩)
        (K.convex.addHaar_frontier volume)
    rw [hz,smul_zero,smul_zero]
  by_contra hy
  obtain ⟨w,hw⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hy
  have hi := K.grant_integrability hη
  have hi' : Integrable (fun x => w x) η := w.integrable_comp hi
  have he : (∫ x, w y - w x ∂η) = 0 := by
    rw [integral_sub (integrable_const _) hi', integral_const, probReal_univ, one_smul,
      w.integral_comp_comm hi, hm, sub_self]
  have hnn : 0 ≤ᵐ[η] fun x => w y - w x := by
    filter_upwards [hin] with x hx
    exact sub_nonneg.mpr (hw x hx).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hi')).mp he
  obtain ⟨x,hx,heq⟩ := (hin.and hz).exists
  exact (sub_pos.mpr (hw x hx)).ne' heq

/-- A lower bound on every hinge integral from the law of a dominated point. -/
theorem dominated_hinge {y : V} {η : Measure V} [IsProbabilityMeasure η]
    {D : ℝ} (hD : 0 < D)
    (hη : η ≤ ENNReal.ofReal D • ((volume K.K)⁻¹ • volume.restrict K.K))
    (hm : (∫ x, x ∂η) = y) (w : Plane d) :
    1/D ≤ K.phi y 1 w / volume.real K.K := by
  have hi := K.grant_integrability hη
  let f (x : V) := w (x-y)
  have hsub : Integrable (fun x : V => x-y) η := hi.sub (integrable_const y)
  have hi' : Integrable f η := w.integrable_comp hsub
  have he : (∫ x, f x ∂η) = 0 := by
    unfold f
    rw [w.integral_comp_comm hsub, integral_sub hi
      (integrable_const _), integral_const, probReal_univ, one_smul, hm, sub_self, map_zero]
  have hh := ((K.cost_integrable y 1 w).smul_measure
    (ENNReal.inv_ne_top.mpr K.pos.ne')).smul_measure (ENNReal.ofReal_ne_top (r := D))
  have h₀ : (1:ℝ) ≤ ∫ x, max (1 - w (x-y)) 0 ∂η := by
    have hz : (∫ x, 1 - f x ∂η) = 1 := by
      rw [integral_sub (integrable_const _) hi', he, integral_const, probReal_univ,
        one_smul, sub_zero]
    exact hz.symm.le.trans (integral_mono ((integrable_const _).sub hi') (hh.mono_measure hη)
      (fun x => le_max_left _ _))
  have h := h₀.trans (integral_mono_measure hη
    (Eventually.of_forall fun x => le_max_right _ _) hh)
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul] at h
  rw [div_le_iff₀ hD, div_eq_mul_inv, mul_comm _ D, mul_comm (K.phi y 1 w)]
  exact h

/-- Every closed halfspace through an interior point cuts positive volume. -/
theorem cap_volume_pos_of_interior {y : V} (hy : y ∈ interior K.K) (w : Plane d) :
    0 < volume (K.K ∩ {z | w (z-y) ≤ 0}) := by
  by_cases hw : w = 0
  · simpa [hw] using K.pos
  have hb : ∃ z ∈ interior K.K, w z < w y := by
    by_contra! h
    have ht : IsLocalMin w y := by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz
      exact h z hz
    exact hw (ht.hasFDerivAt_eq_zero w.hasFDerivAt)
  have ho := isOpen_interior (s := K.K) |>.inter
    (isOpen_lt w.continuous (continuous_const (y := w y)))
  apply (ho.measure_pos volume (show (interior K.K ∩ {z | w z < w y}).Nonempty from hb)).trans_le
  apply measure_mono
  intro z hz
  exact ⟨interior_subset hz.1,by change w (z-y) ≤ 0; rw [map_sub]; exact sub_nonpos.mpr (le_of_lt hz.2)⟩

/-- Lemma 1. At the chosen interior point, one halfspace cut works for
all the dominated laws in the second assertion simultaneously. -/
theorem lemma1_interior {y : V} (hy : y ∈ interior K.K) :
    ∃ (Q : Body d) (v : Plane d), Q.K = K.K ∩ {z | v (z-y) ≤ 1} ∧
      Q.K ⊆ K.K ∧ Q.centroid = y ∧ K.depth y ≤ volume.real Q.K / volume.real K.K ∧
      ∀ (η : Measure V), IsProbabilityMeasure η → ∀ D : ℝ, 0 < D →
        η ≤ ENNReal.ofReal D • ((volume K.K)⁻¹ • volume.restrict K.K) →
        (∫ x, x ∂η) = y → 1 / D ≤ volume.real Q.K / volume.real K.K := by
  obtain ⟨v, hv⟩ := K.min_cost y (K.cap_volume_pos_of_interior hy)
  let A := {z : V | v (z-y) ≤ 1}
  have hA : IsClosed A := isClosed_le
    (v.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hcv : Convex ℝ A := by
    have he : A = {z | v z ≤ 1 + v y} := by
      ext z
      simp only [A,mem_ofPred_eq,map_sub,sub_le_iff_le_add]
    rw [he]
    exact convex_halfSpace_le v.toLinearMap.isLinear _
  have hs : K.K ∩ {z | v (z-y) ≤ 0} ⊆ K.K ∩ A := by
    intro z hz
    exact ⟨hz.1, le_trans (show v (z-y) ≤ 0 from hz.2) zero_le_one⟩
  let Q : Body d := ⟨K.K ∩ A,K.compact.inter_right hA,K.convex.inter hcv,
    (K.cap_volume_pos_of_interior hy v).trans_le (measure_mono hs)⟩
  refine ⟨Q, v, rfl, inter_subset_left, Q.centroid_of_moments y ?_, ?_, ?_⟩
  · intro j
    exact K.cut_first_moment y v (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℝ) j) (null_kink y v) hv
  · apply (K.depth_le y v).trans
    rw [K.uniform_real]
    apply div_le_div_of_nonneg_right _ K.volume_pos.le
    apply measureReal_mono _ Q.compact.measure_ne_top
    rintro _ ⟨z,hz,rfl⟩
    exact hs ⟨z.property,hz⟩
  · intro η hη D hD hd hm
    have h := K.dominated_hinge hD hd hm v
    rw [K.hinge_volume y v hv] at h
    exact h

/-- Lemma 1 in the dominated-law formulation. -/
theorem lemma1_dominated {y : V} {η : Measure V} [IsProbabilityMeasure η]
    {D : ℝ} (hD : 0 < D)
    (hη : η ≤ ENNReal.ofReal D • ((volume K.K)⁻¹ • volume.restrict K.K))
    (hm : (∫ x, x ∂η) = y) :
    y ∈ interior K.K ∧ ∃ Q : Body d, Q.K ⊆ K.K ∧ Q.centroid = y ∧
      max (K.depth y) (1/D) ≤ volume.real Q.K / volume.real K.K := by
  have hy := K.interior_of_dominated_mean hη hm
  obtain ⟨Q,_,_,hq,hc,ht,hd⟩ := K.lemma1_interior hy
  exact ⟨hy,Q,hq,hc,max_le ht (hd η inferInstance D hD hη hm)⟩

end ConvexMix.Body
