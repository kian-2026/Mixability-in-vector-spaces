import Radial
import Depth
import Halfspace
import Cut
import Probability
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace Body
variable {d m : ℕ} {K : Body d} {r M c a b A : ℝ}
local notation "V" => (Fin d → ℝ)
local notation "E" => (EuclideanSpace ℝ (Fin d))

/-- The positive-depth version of the cut lemma. No minimizer, interior
witness or differentiability hypothesis is required from the caller. -/
theorem positive_depth_cut (K : Body d) {y : V} (hy : 0 < K.depth y) :
    ∃ Q : Body d, Q.K ⊆ K.K ∧ Q.centroid = y ∧
      volume.real K.K ≤ (K.depth y)⁻¹ * volume.real Q.K :=
  cut_with_centroid K y (inv_pos.mpr hy) (K.cut_input hy) (null_kink y) (K.minimizing_cut hy)

def atRay (K : Body d) (m : ℕ) (x : K.K) := K.depth (K.reflected m x)

def white (K : Body d) (L : V ≃L[ℝ] E) (x : K.K) := L (x.val-K.centroid)

def Caps (K : Body d) (L : V ≃L[ℝ] E) (r : ℝ) : Prop :=
  ∀ w : E →L[ℝ] ℝ, r^2 ≤ K.uniform.real {x | w (K.white L x) ≤ -r * ‖w‖}

theorem bulk {L : V ≃L[ℝ] E} (h : K.Caps L r)
    {y : V} (hy : ‖L (y-K.centroid)‖ ≤ r) : r^2 ≤ K.depth y := by
  apply le_ciInf
  intro w
  let u := w.comp L.symm.toContinuousLinearMap
  apply (h u).trans
  refine measureReal_mono ?_
  intro z hz
  have he (v : V) : u (L v) = w v := by simp [u]
  change u (L (z.val-K.centroid)) ≤ -r * ‖u‖ at hz
  rw [he] at hz
  have hi := (u.le_opNorm (L (y-K.centroid))).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [he, Real.norm_eq_abs] at hi
  change w (z.val - y) ≤ 0
  rw [show z.val - y = (z.val-K.centroid)-(y-K.centroid) by abel,map_sub]
  linarith [(abs_le.mp hi).1]

theorem bulk_ray {L : V ≃L[ℝ] E} (hd : 0 < d) (h : K.Caps L r) (x : K.K)
    (hx : ‖K.white L x‖ ≤ r*d) : r^2 ≤ K.atRay d x := by
  apply bulk h
  have hp : 0 < (d:ℝ) := by positivity
  rw [reflected, sub_right_comm, sub_self, zero_sub, map_neg, map_smul, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  exact (inv_mul_le_iff₀ hp).mpr (hx.trans_eq (mul_comm r (d:ℝ)))

def momentConstant (r M c : ℝ) := ((r^2)⁻¹)^2 + M * ((Nat.factorial 58:ℝ) / (c*r)^58) + 8

/-- The geometric data here are all at the single endpoint m=d. -/
def RayInput (K : Body d) (r M c : ℝ) : Prop :=
  (∀ s : ℝ, 0 ≤ s → (d:ℝ)*s ≤ 1 →
    K.uniform.real {i | K.atRay d i ≤ s^4} ≤ (60*(d:ℝ)^2*Real.sqrt d*s)^d) ∧
  ∃ L : V ≃L[ℝ] E, K.Caps L r ∧ ∀ j : Fin d, ∀ s : ℝ, 0 ≤ s →
    K.uniform.real {i | s < |K.white L i j|} ≤ M * Real.exp (-(c*s))

theorem all_depths (hd : 9000 ≤ d) (hm : d ≤ m) (hr : 0 < r) (hM : 0 ≤ M)
    (hc : 0 < c) (h : K.RayInput r M c) :
    (∀ᵐ i ∂K.uniform, 0 < K.atRay m i) ∧
    Integrable (fun i => (K.atRay m i)⁻¹) K.uniform ∧
    Integrable (fun i => (K.atRay m i)⁻¹ ^ 2) K.uniform ∧
    (∫ i, (K.atRay m i)⁻¹ ^ 2 ∂K.uniform) ≤ momentConstant r M c := by
  obtain ⟨hrare,L,hcap,htail⟩ := h
  have h0 : r^2 ≤ K.depth K.centroid := bulk hcap (by simpa using hr.le)
  have hseg (x) : min (r^2) (K.atRay d x) ≤ K.atRay m x :=
    (min_le_min_right _ h0).trans (K.depth_segment (by omega) hm x)
  have hpos : ∀ᵐ i ∂K.uniform, 0 < K.atRay d i := by
    have hz := hrare 0 le_rfl (by simp)
    have hd0 : d ≠ 0 := by omega
    rw [ae_iff]
    simp only [not_lt]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    simp only [zero_pow (by decide : (4:ℕ) ≠ 0),mul_zero,zero_pow hd0] at hz
    exact le_antisymm hz measureReal_nonneg
  refine ⟨hpos.mono (fun i hi => (lt_min (by positivity) hi).trans_le (hseg i)),?_⟩
  have hx : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  exact depth_moment_projection (x := K.white L) (τ := K.atRay d)
    (σ := K.atRay m) hd hr hM hc hx
    (K.measurable_depth.comp (K.reflected_continuous m).measurable)
    (Eventually.of_forall hseg)
    (Eventually.of_forall (K.bulk_ray (by omega) hcap)) htail hrare

/-- The law on each cut comes from the m-point estimate, not from an
induction hypothesis asserting exact complete mixability in dimension d. -/
theorem restore (hd : 9000 ≤ d) (hm : d ≤ m) (hu : m ≤ 2*d)
    (hr : 0 < r) (hM : 0 ≤ M) (hc : 0 < c) (h : K.RayInput r M c)
    (ha : a ≤ 1) (hb : 1 ≤ b) (hA : 0 < A) (hs : rate A d ≤ 1/4)
    (blocks : ∀ Q : Body d, BlockEstimate Q.coords m Q.uniform a b A) :
    Partners K.coords (m+1) K.uniform (momentConstant r M c) := by
  have := K.rowsCompact (m+1)
  obtain ⟨hpos,h₁,h₂,h₃⟩ := all_depths hd hm hr hM hc h
  apply partners_of_anchors h₁ h₂ h₃ (hpos.mono (fun _ hi => (inv_pos.mpr hi).le))
  filter_upwards [hpos] with x hx
  obtain ⟨Q,hi,hy,hv⟩ := K.positive_depth_cut (y := K.reflected m x) hx
  apply anchor_of_blocks (by omega) ha hb hA (by omega) hm (by omega) hs hi hv _ (blocks Q)
  rw [hy]
  exact K.reflected_eq (by omega) x
end Body
end ConvexMix
