import SteinFlow
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Gaussian integration by parts by rotation

Differentiate the expectation of ⟪u,Y⟫ f(X) under a rotation of two
independent standard Gaussian vectors. The derivative is dominated by an
integrable quadratic function of the original pair.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian E

def rot (t : ℝ) (p : E × E) : E × E := ContinuousLinearMap.rotation t p

theorem rot_cont (t : ℝ) : Continuous (rot (d := d) t) :=
  (ContinuousLinearMap.rotation t).continuous

theorem rot_zero (p : E × E) : rot 0 p = p := by
  simp [rot,ContinuousLinearMap.rotation_apply]

theorem rot_bound (t : ℝ) (p : E × E) :
    ‖(rot t p).1‖ ≤ ‖p.1‖+‖p.2‖ ∧ ‖(rot t p).2‖ ≤ ‖p.1‖+‖p.2‖ := by
  have b (a : ℝ) (x : E) (ha : |a| ≤ 1) : ‖a • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg x)).trans (one_mul _).le
  simp only [rot,ContinuousLinearMap.rotation_apply]
  exact ⟨(norm_add_le _ _).trans (add_le_add (b _ _ (Real.abs_cos_le_one _))
    (b _ _ (Real.abs_sin_le_one _))), (norm_add_le _ _).trans
    (add_le_add (b _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one _))
      (b _ _ (Real.abs_cos_le_one _)))⟩

def observable (f : E → ℝ) (u : E) (p : E × E) : ℝ := ⟪u,p.2⟫ * f p.1

def generator (f : E → ℝ) (u : E) (p : E × E) : ℝ :=
  -⟪u,p.1⟫ * f p.1 + ⟪u,p.2⟫ * ⟪grad f p.1,p.2⟫

theorem derive_rotation {f : E → ℝ} (hf : ContDiff ℝ 1 f) (u : E) (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => observable f u (rot s p)) (generator f u (rot t p)) t := by
  have ha : HasDerivAt (fun s => (rot s p).1) (rot t p).2 t :=
    ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)
  have hb : HasDerivAt (fun s => (rot s p).2) (-(rot t p).1) t := by
    have h := ((Real.hasDerivAt_sin t).neg.smul_const p.1).add
      ((Real.hasDerivAt_cos t).smul_const p.2)
    simp only [rot,ContinuousLinearMap.rotation_apply,neg_add,← neg_smul]
    exact h
  have h₁ := (hasDerivAt_const t u).inner ℝ hb
  have h₂ := (hf.differentiable one_ne_zero (rot t p).1).hasFDerivAt.comp_hasDerivAt t ha
  rw [inner_neg_right,inner_zero_left,add_zero] at h₁
  rw [generator,grad_apply]
  exact h₁.mul h₂

def envelope (B : ℝ) (u : E) (p : E × E) : ℝ :=
  ‖u‖ * (‖p.1‖+‖p.2‖) * B + (‖u‖ * B) * (‖p.1‖+‖p.2‖)^2

theorem envelope_int (B : ℝ) (u : E) : Integrable (envelope B u) ((γ).prod γ) := by
  have hh : MemLp (fun p : E × E => ‖p.1‖+‖p.2‖) 2 ((γ).prod γ) :=
    (gauss_mem.norm.comp_fst γ).add (gauss_mem.norm.comp_snd γ)
  exact (((hh.integrable (by norm_num)).const_mul ‖u‖).mul_const B).add
    (((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh).const_mul _)

theorem generator_bound {f : E → ℝ} (u : E) {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B ∧ ‖grad f x‖ ≤ B) (p : E × E) (t : ℝ) :
    ‖generator f u (rot t p)‖ ≤ envelope B u p := by
  obtain ⟨ha,hb⟩ := rot_bound t p
  have hb0 := (norm_nonneg _).trans (hB 0).1
  unfold generator envelope
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_neg,Real.norm_eq_abs (⟪u,_⟫),
    Real.norm_eq_abs (⟪u,_⟫),Real.norm_eq_abs (⟪grad f _,_⟫)]
  apply add_le_add
  · exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (hB _).1 (norm_nonneg _) (by positivity)
  · rw [show (‖u‖ * B) * (‖p.1‖ + ‖p.2‖)^2 =
        ‖u‖ * (‖p.1‖+‖p.2‖) * (B * (‖p.1‖+‖p.2‖)) by ring]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hB _).2 hb (norm_nonneg _) hb0)) (abs_nonneg _) (by positivity)

theorem generator_mean {f : E → ℝ} (hf : BoundedTest f) (u : E) :
    Integrable (generator f u) ((γ).prod γ) ∧
    (∫ p, generator f u p ∂(γ).prod γ) = 0 := by
  obtain ⟨hc,B,hB⟩ := hf
  have ho : Continuous (observable f u) :=
    (continuous_const.inner continuous_snd).mul (hc.continuous.comp continuous_fst)
  have hg : Continuous (generator f u) :=
    ((continuous_const.inner continuous_fst).neg.mul
      (hc.continuous.comp continuous_fst)).add
      ((continuous_const.inner continuous_snd).mul
        (((grad_cont hc).comp continuous_fst).inner continuous_snd))
  have hint : Integrable (observable f u) ((γ).prod γ) :=
    (((gauss_mem.integrable (by norm_num)).const_inner (𝕜 := ℝ) u).comp_snd γ).mul_bdd
      (hc.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun _ => (hB _).1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (γ).prod γ) (F := fun t p => observable f u (rot t p))
    (F' := fun t p => generator f u (rot t p)) (s := Set.univ)
    (show univ ∈ 𝓝 (0:ℝ) from univ_mem)
    (Eventually.of_forall fun t => (ho.comp (rot_cont t)).aestronglyMeasurable)
    (by simpa only [rot_zero] using hint)
    (hg.comp (rot_cont 0)).aestronglyMeasurable
    (Eventually.of_forall fun p t _ => generator_bound u hB p t)
    (envelope_int B u) (Eventually.of_forall fun p t _ => derive_rotation hc u p t)
  have he (t : ℝ) :
      (∫ p, observable f u (rot t p) ∂(γ).prod γ) =
        ∫ p, observable f u p ∂(γ).prod γ := by
    have hr : ((γ).prod γ).map (rot t) = (γ).prod γ :=
      IsGaussian.map_rotation_eq_self integral_id_stdGaussian t
    rw [← integral_map (rot_cont t).measurable.aemeasurable ho.aestronglyMeasurable,hr]
  simp only [rot_zero,he] at h
  exact ⟨h.1,h.2.unique (hasDerivAt_const _ _)⟩

theorem gauss_cov (u v : E) : (∫ g, ⟪u,g⟫ * ⟪v,g⟫ ∂γ) = ⟪v,u⟫ := by
  have h (x : E) : Integrable (fun g => ⟪x,g⟫^2) γ :=
    (IsGaussian.memLp_dual γ ((InnerProductSpace.toDual ℝ E) x) 2 (by norm_num)).integrable_sq
  have h2 : Integrable (fun g => (2:ℝ) * (⟪u,g⟫ * ⟪v,g⟫)) γ :=
    ((IsGaussian.memLp_dual γ ((InnerProductSpace.toDual ℝ E) u) 2 (by norm_num)).integrable_mul
      (IsGaussian.memLp_dual γ ((InnerProductSpace.toDual ℝ E) v) 2 (by norm_num))).const_mul _
  have he (g : E) : ⟪u+v,g⟫^2 = ⟪u,g⟫^2 + 2*(⟪u,g⟫*⟪v,g⟫) + ⟪v,g⟫^2 := by
    rw [inner_add_left]
    ring
  have hq := gauss_sq (u+v)
  simp only [he] at hq
  rw [integral_add (f := fun g => ⟪u,g⟫^2 + 2*(⟪u,g⟫*⟪v,g⟫)) ((h u).add h2) (h v),
    integral_add (h u) h2,integral_const_mul,gauss_sq,gauss_sq,norm_add_sq_real] at hq
  rw [real_inner_comm]
  linarith

/-- Integration by parts on Euclidean space, with no assumed Gaussian identity. -/
theorem gaussian_ibp : GaussianIBP := by
  intro d f hf u
  let G := stdGaussian (EuclideanSpace ℝ (Fin d))
  obtain ⟨hg,he⟩ := generator_mean hf u
  obtain ⟨hc,B,hB⟩ := hf
  have hI : Integrable (fun g => ⟪u,g⟫ * f g) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    exact ((gauss_mem.integrable (by norm_num)).const_inner (𝕜 := ℝ) u).mul_bdd
      hc.continuous.aestronglyMeasurable (Eventually.of_forall fun x => (hB x).1)
  have hJ : Integrable (fun p => ⟪u,p.2⟫ * ⟪grad f p.1,p.2⟫) (G.prod G) := by
    have h := hg.add (hI.comp_fst G)
    apply h.congr
    filter_upwards with p
    simp [generator]
  unfold generator at he
  simp only [neg_mul] at he
  have hi : Integrable (fun p => -(⟪u,p.1⟫ * f p.1)) (G.prod G) := (hI.comp_fst G).neg
  rw [integral_add hi hJ,integral_neg,integral_prod _ (hI.comp_fst G),
    integral_prod _ hJ] at he
  simp only [integral_const,probReal_univ,one_smul,G,gauss_cov] at he
  linarith

theorem gaussian_from_action (hdyn : DynamicBound) : GaussianEstimate :=
  gaussian_of_dynamics gaussian_ibp hdyn

end ConvexMix.Stein
