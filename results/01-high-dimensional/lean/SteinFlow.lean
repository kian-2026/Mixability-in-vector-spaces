import Port435
import Stein

/-!
# A square-integrable velocity for the Gaussian interpolation

Use t, the standard deviation of the added Gaussian, as time. The
unprojected path can have a large derivative near t = 1. After testing
against functions of the interpolated point, the constant random field
(I − τ(X))G gives exactly the same flux and has finite action.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian E

def scale (t : ℝ) := Real.sqrt (1-t^2)

def path (t : ℝ) (p : E × E) : E := scale t • p.1 + t • p.2

def tangent (t : ℝ) (p : E × E) : E := p.2 - (t / scale t) • p.1

theorem endpoints (p : E × E) : path 0 p = p.1 ∧ path 1 p = p.2 := by
  simp [path,scale]

theorem scale_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < scale t :=
  Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2])

theorem tangent_spec {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (p : E × E) :
    HasDerivAt (fun r => path r p) (tangent t p) t := by
  have hp : 1-t^2 ≠ 0 := (show 0 < 1-t^2 by nlinarith [ht.1,ht.2]).ne'
  have H : HasDerivAt scale (-(t/scale t)) t := by
    have h := (((hasDerivAt_id' t).fun_pow 2).const_sub 1).sqrt hp
    unfold scale
    convert h using 1
    norm_num [Pi.pow_apply]
    ring
  have h := (H.smul_const p.1).add ((hasDerivAt_id' t).smul_const p.2)
  rw [one_smul,neg_smul,add_comm _ p.2,← sub_eq_add_neg] at h
  exact h

def BoundedTest (f : E → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B ∧ ‖grad f x‖ ≤ B

def GaussianIBP : Prop :=
  ∀ d : ℕ, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, BoundedTest f →
    ∀ u, (∫ z, ⟪u,z⟫ * f z ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∫ z, ⟪grad f z,u⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem gauss_sq (u : E) : (∫ g, ⟪u,g⟫^2 ∂γ) = ‖u‖^2 := by
  let L := (InnerProductSpace.toDual ℝ E) u
  have hv := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable,
    integral_strongDual_stdGaussian] at hv
  simpa [L] using hv

theorem gauss_mem : MemLp (fun g : E => g) 2 γ :=
  IsGaussian.memLp_id _ _ (by norm_num)

omit [IsProbabilityMeasure μ] in
theorem random_mem {u : E → E} (hu : Measurable u) (hm : MemLp u 2 μ) :
    MemLp (fun p : E × E => ⟪u p.1,p.2⟫) 2 (μ.prod γ) := by
  have hmeas : Measurable (fun p : E × E => ⟪u p.1,p.2⟫) :=
    (continuous_fst.inner continuous_snd).measurable.comp
      ((hu.comp measurable_fst).prodMk measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hj := (memLp_two_iff_integrable_sq_norm gauss_mem.aestronglyMeasurable).mp (gauss_mem (d := d))
  apply (hi.mul_prod hj).mono' ((hmeas.norm.pow_const 2).aestronglyMeasurable)
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

def flux (τ : Fin d → E → E) (i : Fin d) (p : E × E) : ℝ := ⟪axis i - τ i p.1,p.2⟫

theorem flux_mem {τ : Fin d → E → E} (hk : IsKernel μ τ) (i : Fin d) :
    MemLp (flux τ i) 2 (μ.prod γ) :=
  random_mem (u := fun x => axis i - τ i x) (measurable_const.sub (hk i).1)
    ((memLp_const _).sub (hk i).2.1)

theorem flux_cost {τ : Fin d → E → E} (hk : IsKernel μ τ) :
    (∑ i, ∫ p, (flux τ i p)^2 ∂μ.prod γ) = matrixError μ τ := by
  apply Finset.sum_congr rfl
  intro i _
  have hint := (memLp_two_iff_integrable_sq_norm (flux_mem hk i).aestronglyMeasurable).mp (flux_mem hk i)
  simp only [Real.norm_eq_abs,sq_abs] at hint
  rw [integral_prod _ hint]
  simp only [flux,gauss_sq,norm_sub_rev (axis i)]

theorem flux_action {τ : Fin d → E → E} (hk : IsKernel μ τ) :
    (∫ _t : ℝ in (0:ℝ)..1, ∑ i, ∫ p, (flux τ i p)^2 ∂μ.prod γ) = matrixError μ τ := by
  rw [intervalIntegral.integral_const,flux_cost hk]
  simp

theorem affine_grad {f : E → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) (z x : E) :
    grad (f ∘ (fun y => s • y + z)) x = s • grad f (s • x+z) := by
  apply ext_inner_right ℝ
  intro u
  let A : E → E := fun y => s • y + z
  have ha : HasFDerivAt A (s • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul s).add_const z
  have hc := ((hf.differentiable one_ne_zero (A x)).hasFDerivAt.comp x ha).fderiv
  rw [real_inner_smul_left,grad_apply,grad_apply]
  change fderiv ℝ (f ∘ A) x u = _
  rw [hc,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem affine_bounded {f : E → ℝ} (hf : BoundedTest f) (s : ℝ) (z : E) :
    BoundedTest (f ∘ (fun y => s • y + z)) := by
  obtain ⟨hc,B,hB⟩ := hf
  refine ⟨hc.comp ((contDiff_id.const_smul s).add contDiff_const),max B (‖s‖*B),?_⟩
  intro x
  refine ⟨(hB _).1.trans (le_max_left _ _),?_⟩
  rw [affine_grad hc,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hB _).2 (norm_nonneg _)).trans (le_max_right _ _)

theorem gradient_flux {f : E → ℝ} (hf : BoundedTest f) (t : ℝ)
    {u : E → E} (hm : MemLp u 2 μ) :
    Integrable (fun p => ⟪grad f (path t p),u p.1⟫) (μ.prod γ) := by
  obtain ⟨hc,B,hB⟩ := hf
  have hpath : Continuous (path (d := d) t) := by unfold path; fun_prop
  exact inner_int (MemLp.of_bound ((grad_cont hc).comp hpath).aestronglyMeasurable B
    (Eventually.of_forall fun p => (hB _).2)) (hm.comp_fst _)

omit [IsProbabilityMeasure μ] in
theorem weight_int {f : E → ℝ} (hf : BoundedTest f) (t : ℝ)
    {g : E × E → ℝ} (hg : Integrable g (μ.prod γ)) :
    Integrable (fun p => g p * f (path t p)) (μ.prod γ) := by
  obtain ⟨hc,B,hB⟩ := hf
  have hpath : Continuous (path (d := d) t) := by unfold path; fun_prop
  exact hg.mul_bdd (hc.continuous.comp hpath).aestronglyMeasurable
    (Eventually.of_forall fun p => (hB _).1)

theorem flux_stein (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {τ : Fin d → E → E} (hk : IsKernel μ τ) (i : Fin d)
    {f : E → ℝ} (hf : BoundedTest f) (t : ℝ) :
    (∫ p, ⟪p.1,axis i⟫ * f (path t p) ∂μ.prod γ) =
      scale t * ∫ p, ⟪grad f (path t p),τ i p.1⟫ ∂μ.prod γ := by
  have hi : Integrable (fun p => ⟪p.1,axis i⟫) (μ.prod γ) :=
    ((cint hs continuous_id).inner_const (𝕜 := ℝ) (axis i)).comp_fst γ
  rw [integral_prod_symm _ (weight_int hf t hi),
    integral_prod_symm _ (gradient_flux hf t (hk i).2.1),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  have h := (hk i).2.2 _ (affine_bounded hf (scale t) (t • g)).1
  simp only [id_eq,affine_grad hf.1,Function.comp_apply,real_inner_smul_left] at h
  rw [integral_const_mul] at h
  exact h

theorem flux_gauss (hb : GaussianIBP)
    {u : E → E} (hu : Measurable u) (hm : MemLp u 2 μ)
    {f : E → ℝ} (hf : BoundedTest f) (t : ℝ) :
    (∫ p, ⟪u p.1,p.2⟫ * f (path t p) ∂μ.prod γ) =
      t * ∫ p, ⟪grad f (path t p),u p.1⟫ ∂μ.prod γ := by
  have hi := (random_mem hu hm).integrable (by norm_num)
  rw [integral_prod _ (weight_int hf t hi),
    integral_prod _ (gradient_flux hf t hm),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have h := hb d _ (affine_bounded hf t (scale t • x)) (u x)
  simp only [affine_grad hf.1,Function.comp_apply,real_inner_smul_left] at h
  rw [integral_const_mul] at h
  simp only [path,add_comm (scale t • x)]
  exact h

theorem weak_velocity (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hb : GaussianIBP) {τ : Fin d → E → E} (hk : IsKernel μ τ) (i : Fin d)
    {f : E → ℝ} (hf : BoundedTest f) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ p, ⟪tangent t p,axis i⟫ * f (path t p) ∂μ.prod γ) =
      ∫ p, flux τ i p * f (path t p) ∂μ.prod γ := by
  have hi : Integrable (fun p => ⟪p.1,axis i⟫) (μ.prod γ) :=
    ((cint hs continuous_id).inner_const (𝕜 := ℝ) (axis i)).comp_fst γ
  have hj : Integrable (fun p => ⟪axis i,p.2⟫) (μ.prod γ) :=
    ((gauss_mem.integrable (by norm_num)).const_inner _).comp_snd _
  have hτ := (random_mem (hk i).1 (hk i).2.1).integrable (by norm_num)
  have h1 := (weight_int hf t hi).const_mul (t / scale t)
  have h2 := weight_int hf t hj
  have h3 := weight_int hf t hτ
  simp only [tangent,flux,inner_sub_left,real_inner_smul_left,sub_mul,
    mul_assoc,real_inner_comm (axis i) (Prod.snd _)]
  rw [integral_sub h2 h1,integral_sub h2 h3,integral_const_mul,flux_gauss hb (hk i).1
    (hk i).2.1 hf t]
  have he := flux_stein hs hk i hf t
  rw [he,← mul_assoc,div_mul_cancel₀ _ (scale_pos ht).ne']

/-- A special case of the dynamic upper bound for quadratic transport.
The two endpoint laws are arbitrary and need not be Gaussian. Each
component of the path derivative is tested against bounded C¹ functions
of the current point. The proposed flux may depend on both endpoints.
The integration interval has length one. -/
def DynamicBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν → MemLp id 2 μ → MemLp id 2 ν →
    ∀ v : Fin d → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ i, MemLp (v i) 2 (μ.prod ν)) →
    (∀ i, ∀ f, BoundedTest f → ∀ t ∈ Ioo (0:ℝ) 1,
      (∫ p, ⟪tangent t p,axis i⟫ * f (path t p) ∂μ.prod ν) =
        ∫ p, v i p * f (path t p) ∂μ.prod ν) →
    transportSq μ ν ≤
      (↑(∫ _t : ℝ in (0:ℝ)..1, ∑ i, ∫ p, (v i p)^2 ∂μ.prod ν) : EReal)

theorem transport_of_dynamics (hd : 2 ≤ d) (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hb : GaussianIBP) (hdyn : DynamicBound)
    {τ : Fin d → E → E} (hk : IsKernel μ τ) :
    transportSq μ γ ≤ (↑(matrixError μ τ) : EReal) := by
  rw [← flux_action hk]
  exact hdyn d hd μ γ inferInstance inferInstance (cmem hs continuous_id) gauss_mem
    (flux τ) (flux_mem hk) (fun i _ hf _ ht => weak_velocity hs hb hk i hf ht)

theorem gaussian_of_dynamics (hb : GaussianIBP) (hdyn : DynamicBound) :
    GaussianEstimate := by
  intro d hd μ hμ _ hcomp hi C hC hp h hh
  obtain ⟨τ,hτ,hq⟩ := normalized_kernel hcomp hi hC hp hh
  have hp' : IsProbabilityMeasure ((iid μ h).map normalizedSum) :=
    ConvexMix.probability_map sum_cont.measurable.aemeasurable
  exact (transport_of_dynamics hd (normalized_compact hcomp h) hb hdyn hτ).trans
    (EReal.coe_le_coe_iff.mpr hq)

end ConvexMix.Stein
