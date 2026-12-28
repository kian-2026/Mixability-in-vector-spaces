import MainAsymptotic
import PriceNormalize
import Mathlib.Analysis.Convex.Integral

/-!
# Reflected points for arbitrary real divisors

Work in the original coordinates. The centred point -x/t in the paper
corresponds to g - (x-g)/t. No regularity of the boundary is used.
-/
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)

/-- The reflected point with real divisor, in unnormalised coordinates. -/
def reflectedReal (t : ℝ) (x : V) : V :=
  K.centroid - t⁻¹ • (x - K.centroid)

/-- Halfspace depth along the reflected ray. -/
def atRayReal (t : ℝ) (x : K.K) : ℝ := K.depth (K.reflectedReal t x.val)

theorem reflectedReal_nat (m : ℕ) (x : K.K) :
    K.reflectedReal (m : ℝ) x.val = K.reflected m x := rfl

theorem atRayReal_nat (m : ℕ) (x : K.K) :
    K.atRayReal (m : ℝ) x = K.atRay m x := rfl

/-- The expectation of the radial endpoint is the reflected point. -/
theorem integral_tip_eq_reflected (hd : 0 < d) {x : K.K} (hx : x.val ∈ interior K.K) :
    Integrable (K.tip x) K.uniform ∧
    (∫ z, K.tip x z ∂K.uniform) = K.reflectedReal d x.val := by
  obtain ⟨C,hC⟩ := K.compact.isBounded.exists_norm_le
  have ht : Integrable (K.tip x) K.uniform := Integrable.of_bound
    (K.tip_meas hx).aestronglyMeasurable C (Eventually.of_forall fun z => hC _ (K.tip_mem hx z))
  refine ⟨ht, ?_⟩
  have hb := Geometry.BetaRay.of_law hd (K.frac_meas hx)
    (Eventually.of_forall (K.frac_range x)) (Geometry.law_of_cdf hd (K.frac_meas hx)
      (Eventually.of_forall (K.frac_range x)) (K.frac_cdf hd hx))
  have hi := K.frac_independent hd hx
  have hf := hb.bdd.integral
  have he : K.centroid = (1 - (d : ℝ)/(d+1)) • x.val +
      ((d : ℝ)/(d+1)) • (∫ z, K.tip x z ∂K.uniform) := by
    calc
      K.centroid = ∫ z : K.K, z.val ∂K.uniform :=
        (funext (eval_integral (f := fun z : K.K => z.val) (fun j => K.integ j K.uniform))).symm
      _ = ∫ z, ((1 - K.frac x z) • x.val + K.frac x z • K.tip x z) ∂K.uniform :=
        integral_congr_ae (Eventually.of_forall (K.line hx))
      _ = _ := by
        have hv : Integrable (fun z => (1 - K.frac x z) • x.val) K.uniform :=
          ((integrable_const (1 : ℝ)).sub hf).smul_const x.val
        rw [integral_add hv
              (hi.integrable_smul hf ht), integral_smul_const,
            hi.integral_fun_smul_eq_smul_integral hf.aestronglyMeasurable ht.aestronglyMeasurable,
            integral_sub (integrable_const _) hf, hb.first, integral_const]
        simp
  have hp : 0 < (d:ℝ) := by positivity
  funext j
  have hj := congrFun he j
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul] at hj
  simp only [reflectedReal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp at hj ⊢
  linarith

/-- At the endpoint t=d, the reflected point is the barycentre of a law on K. -/
theorem reflectedReal_mem (hd : 0 < d) {x : V} (hx : x ∈ interior K.K) :
    K.reflectedReal d x ∈ K.K := by
  let a : K.K := ⟨x,interior_subset hx⟩
  obtain ⟨hi,he⟩ := K.integral_tip_eq_reflected hd (x := a) hx
  rw [← show a.val = x from rfl, ← he]
  exact K.convex.integral_mem K.compact.isClosed (Eventually.of_forall (K.tip_mem hx)) hi

/-- Openness of the invertible affine map upgrades membership to interior membership. -/
theorem reflectedReal_endpoint_interior (hd : 0 < d) {x : V} (hx : x ∈ interior K.K) :
    K.reflectedReal d x ∈ interior K.K := by
  have hp : (d : ℝ) ≠ 0 := by positivity
  let F : V → V := fun y => K.centroid - (d:ℝ) • (y - K.centroid)
  have hc : Continuous F := by unfold F; fun_prop
  have he : F (K.reflectedReal d x) = x := by
    unfold F reflectedReal
    rw [sub_right_comm, sub_self, zero_sub, smul_neg, smul_inv_smul₀ hp]
    abel
  have hN : interior K.K ∈ 𝓝 (F (K.reflectedReal d x)) := he.symm ▸ isOpen_interior.mem_nhds hx
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((hc.tendsto _) hN) ?_
  intro y hy
  have h := K.reflectedReal_mem hd (x := F y) hy
  unfold reflectedReal F at h
  rw [sub_right_comm, sub_self, zero_sub, smul_neg, inv_smul_smul₀ hp] at h
  simpa [sub_eq_add_neg, add_comm, add_assoc, add_left_comm] using h

/-- The interior conclusion holds for all real t ≥ d, in every positive dimension. -/
theorem reflectedReal_interior (hd : 0 < d) {t : ℝ} (ht : (d : ℝ) ≤ t)
    {x : V} (hx : x ∈ interior K.K) : K.reflectedReal t x ∈ interior K.K := by
  have hp : 0 < (d : ℝ) := by positivity
  have htp := hp.trans_le ht
  have h := K.convex.interior (K.reflectedReal_endpoint_interior hd hx)
    K.centroid_interior (div_nonneg hp.le htp.le)
    (sub_nonneg.mpr ((div_le_one htp).mpr ht)) (add_sub_cancel _ _)
  have he : ((d : ℝ) / t) • K.reflectedReal d x +
      (1 - (d : ℝ) / t) • K.centroid = K.reflectedReal t x := by
    funext j
    simp only [reflectedReal,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  exact he ▸ h

/-- Along each segment of reflected points the depth is bounded from below
by the smaller of the centroid and endpoint depths. -/
theorem depth_segment_real (hd : 0 < d) {t : ℝ} (ht : (d:ℝ) ≤ t) (x : K.K) :
    min (K.depth K.centroid) (K.atRay d x) ≤ K.atRayReal t x := by
  have hp : 0 < (d:ℝ) := by positivity
  apply le_ciInf
  intro w
  by_cases h : 0 ≤ w (x.val-K.centroid)
  · apply (min_le_right _ _).trans
    apply (K.depth_le _ w).trans
    refine measureReal_mono ?_
    intro z hz
    change w (z.val-K.reflectedReal d x.val) ≤ 0 at hz
    change w (z.val-K.reflectedReal t x.val) ≤ 0
    have hi : t⁻¹ ≤ (d:ℝ)⁻¹ := (inv_le_inv₀ (hp.trans_le ht) hp).mpr ht
    rw [reflectedReal,sub_sub_eq_add_sub,map_sub,map_add,map_smul,smul_eq_mul] at hz ⊢
    linarith [mul_le_mul_of_nonneg_right hi h]
  · apply (min_le_left _ _).trans
    apply (K.depth_le _ w).trans
    refine measureReal_mono ?_
    intro z hz
    change w (z.val-K.centroid) ≤ 0 at hz
    change w (z.val-K.reflectedReal t x.val) ≤ 0
    rw [reflectedReal,sub_sub_eq_add_sub,map_sub,map_add,map_smul,smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hp.trans_le ht).le)
      (le_of_not_ge h),map_sub w z.val K.centroid]

/-- The small-depth bound, parameterised by s itself. The fourth root is
written as two real square roots to avoid any floating-point arithmetic. -/
theorem reflected_small_depth (hd : 9000 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hu : s ≤ ((d:ℝ)^14)⁻¹) :
    K.uniform.real {x | K.atRayReal d x ≤ s} ≤
      (60 * (d:ℝ)^2 * Real.sqrt d * Real.sqrt (Real.sqrt s))^d := by
  let u := Real.sqrt (Real.sqrt s)
  have he : u^4 = s := by
    rw [show u^4 = (u^2)^2 by ring]
    dsimp only [u]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hs]
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hdu : (d:ℝ)*u ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) zero_le_one
    rw [mul_pow, he, one_pow]
    calc
      _ ≤ (d:ℝ)^4 * ((d:ℝ)^14)⁻¹ := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_right₀ h1 (by decide)
  have h := (K.ray_input hd (BM.all_volumes d)).1 u (Real.sqrt_nonneg _) hdu
  rw [he] at h
  exact h

/-- The inverse depth has a uniform second moment for every real divisor at
least d. The right-hand side is independent of d, t and the convex body. -/
theorem depth_unconditional_real (hd : 9000 ≤ d) {t : ℝ} (ht : (d:ℝ) ≤ t) :
    (∀ᵐ i ∂K.uniform, 0 < K.atRayReal t i) ∧
    Integrable (fun i => (K.atRayReal t i)⁻¹) K.uniform ∧
    Integrable (fun i => (K.atRayReal t i)⁻¹ ^ 2) K.uniform ∧
    (∫ i, (K.atRayReal t i)⁻¹ ^ 2 ∂K.uniform) ≤ momentConstant (1/128) 4 (1/8) := by
  obtain ⟨hrare,L,hcap,htail⟩ := K.ray_input hd (BM.all_volumes d)
  have h0 : ((1:ℝ)/128)^2 ≤ K.depth K.centroid := bulk hcap (by simp)
  have hseg (x) : min (((1:ℝ)/128)^2) (K.atRay d x) ≤ K.atRayReal t x :=
    (min_le_min_right _ h0).trans (K.depth_segment_real (by omega) ht x)
  have hpos := (K.depth_unconditional hd le_rfl).1
  refine ⟨hpos.mono (fun i hi => (lt_min (by positivity) hi).trans_le (hseg i)),?_⟩
  have hx : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  have hm : Measurable (K.atRayReal t) :=
    K.measurable_depth.comp (show Continuous (fun x : K.K => K.reflectedReal t x.val) by
      unfold reflectedReal
      fun_prop).measurable
  exact depth_moment_projection (x := K.white L) (τ := K.atRay d)
    (σ := K.atRayReal t) hd (by norm_num) (by norm_num) (by norm_num) hx hm
    (Eventually.of_forall hseg)
    (Eventually.of_forall (K.bulk_ray (by omega) hcap)) htail hrare

/-- The supremum in Lemma 2 is over real t, including the endpoint t=d. -/
theorem depth_real_sup (hd : 9000 ≤ d) :
    (⨆ t : Set.Ici (d:ℝ), ∫ i, (K.atRayReal t.val i)⁻¹ ^ 2 ∂K.uniform) ≤
        momentConstant (1/128) 4 (1/8) :=
  ciSup_le (fun t => (K.depth_unconditional_real hd t.property).2.2.2)

end ConvexMix.Body

