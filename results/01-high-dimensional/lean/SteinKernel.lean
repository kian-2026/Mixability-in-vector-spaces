import External
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A Stein kernel from the spectral gap

The price of a gradient is bounded by Poincaré. Extend it as a continuous
functional on L² and take its Riesz representative. Linear tests determine
its mean, yielding a variance bound of C − 1 for each unit direction.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem represent {M H : Type} [AddCommGroup M] [Module ℝ M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : M →ₗ[ℝ] H) (b : M →ₗ[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f, (b f)^2 ≤ C * ‖A f‖^2) :
    ∃ z : H, ‖z‖^2 ≤ C ∧ ∀ f, ⟪z, A f⟫ = b f := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ A.range_rangeRestrict
  have hs' (x : A.range) : A (s x) = x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hs x)
  have hbound (x : A.range) : ‖(b.comp s) x‖ ≤ Real.sqrt C * ‖x‖ := by
    have ht := h (s x)
    rw [hs'] at ht
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hc]
    exact ht
  let T := (b.comp s).mkContinuous _ hbound
  obtain ⟨g,hg,hg'⟩ := exists_extension_norm_eq A.range T
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map,hg']
    apply (pow_le_pow_left₀ (norm_nonneg _) ((b.comp s).mkContinuous_norm_le
      (Real.sqrt_nonneg _) hbound) 2).trans
    exact (Real.sq_sqrt hc).le
  · intro f
    rw [InnerProductSpace.toDual_symm_apply]
    let x := A.rangeRestrict f
    have he : A (s x - f) = 0 := by
      rw [map_sub,hs']
      exact sub_self _
    have ht := h (s x - f)
    rw [he,norm_zero,map_sub] at ht
    have hf : b (s x) = b f := by nlinarith [sq_nonneg (b (s x) - b f)]
    exact (hg x).trans hf

def grad (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

theorem grad_apply (f : E → ℝ) (x v : E) : ⟪grad f x,v⟫ = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

theorem grad_cont {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (grad f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

def tests (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {f | ContDiff ℝ 1 f}
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin d) => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ 1 f at hf
    change ContDiff ℝ 1 g at hg
    exact hf.add hg
  smul_mem' := by
    intro t f hf
    change ContDiff ℝ 1 f at hf
    exact hf.const_smul t

theorem cd (f : tests d) : ContDiff ℝ 1 f.val := f.2

variable {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

theorem cint {Ω F : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [T2Space Ω]
    [OpensMeasurableSpace Ω] [NormedAddCommGroup F] [SecondCountableTopology Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] (hs : ∃ S, IsCompact S ∧ ν Sᶜ = 0)
    {f : Ω → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨S,hS,hs⟩ := hs
  have ht : Integrable f (ν.restrict S) := hf.continuousOn.integrableOn_compact hS
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)] at ht

theorem cmem {Ω F : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [T2Space Ω]
    [OpensMeasurableSpace Ω] [NormedAddCommGroup F] [SecondCountableTopology Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] (hs : ∃ S, IsCompact S ∧ ν Sᶜ = 0)
    {f : Ω → F} (hf : Continuous f) : MemLp f 2 ν := by
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (cint hs (hf.norm.pow 2))

def gradientMap (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0) :
    tests d →ₗ[ℝ] Lp E 2 μ where
  toFun f := (cmem hs (grad_cont (cd f))).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    change grad (f.val+g.val) x = grad f.val x + grad g.val x
    unfold grad
    rw [fderiv_add ((cd f).differentiable one_ne_zero x)
      ((cd g).differentiable one_ne_zero x),map_add]
  map_smul' t f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply Eventually.of_forall
    intro x
    change grad (t • f.val) x = t • grad f.val x
    unfold grad
    rw [fderiv_const_smul ((cd f).differentiable one_ne_zero x),map_smul]

def testMap (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0) (v : E) :
    tests d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, ⟪x,v⟫ * f.val x ∂μ
  map_add' f g := by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (cint hs ((continuous_id.inner continuous_const).mul
      ((cd f).continuous))) (cint hs ((continuous_id.inner continuous_const).mul
        ((cd g).continuous)))
  map_smul' t f := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ t,integral_const_mul]

theorem projection_price (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) {v : E} (hv : ‖v‖ = 1)
    {C : ℝ} (hp : Poincare μ id C) (f : tests d) :
    (testMap hs v f)^2 ≤ C * ‖gradientMap hs f‖^2 := by
  obtain ⟨t,ht⟩ := hp f.val (cd f).locallyLipschitz
  simp only [id_eq] at ht
  let m := ∫ x, ⟪x,v⟫ * f.val x ∂μ
  obtain ⟨h0,h1⟩ := hi v hv
  simp only [id_eq] at h0 h1
  have hz : (∫ x, ⟪x,v⟫ * (f.val x - t) ∂μ) = m := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => ⟪x,v⟫ * f.val x) (g := fun x => ⟪x,v⟫ * t)
      (cint hs ((continuous_id.inner continuous_const).mul (cd f).continuous))
      (cint hs ((continuous_id.inner continuous_const).mul continuous_const)),integral_mul_const,
      h0,zero_mul,sub_zero]
  have hq : 0 ≤ ∫ x, (f.val x - t - m * ⟪x,v⟫)^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have he (x : E) : (f.val x - t - m * ⟪x,v⟫)^2 =
      (f.val x-t)^2 - 2*m * (⟪x,v⟫ * (f.val x-t)) + m^2 * ⟪x,v⟫^2 := by ring
  have hc : Continuous (fun x : E => ⟪x,v⟫) := continuous_id.inner continuous_const
  have hf : Continuous (fun x : E => f.val x-t) := (cd f).continuous.sub continuous_const
  have h2 : Integrable (fun x => (f.val x-t)^2) μ := cint hs (hf.pow 2)
  have h3 : Integrable (fun x => 2*m * (⟪x,v⟫ * (f.val x-t))) μ := (cint hs (hc.mul hf)).const_mul (2*m)
  simp_rw [he] at hq
  rw [integral_add (f := fun x => (f.val x-t)^2 - 2*m * (⟪x,v⟫ * (f.val x-t)))
    (g := fun x => m^2 * ⟪x,v⟫^2) (h2.sub h3) ((cint hs (hc.pow 2)).const_mul (m^2)),integral_sub h2 h3,
    integral_const_mul,integral_const_mul,hz,h1] at hq
  have hn : ‖gradientMap hs f‖^2 = ∫ x, ‖fderiv ℝ f.val x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have ha : (gradientMap hs f : E → E) =ᵐ[μ] grad f.val :=
      (cmem hs (grad_cont (cd f))).coeFn_toLp
    filter_upwards [ha] with x hx
    rw [hx,real_inner_self_eq_norm_sq,grad,LinearIsometryEquiv.norm_map]
  rw [hn]
  change m^2 ≤ _
  linarith

def Identity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → E)
    (v : E) (T : Ω → E) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ 1 f →
    (∫ x, ⟪X x,v⟫ * f (X x) ∂P) = ∫ x, ⟪grad f (X x), T x⟫ ∂P

theorem kernel (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) {v : E} (hv : ‖v‖ = 1)
    {C : ℝ} (hC : 0 ≤ C) (hp : Poincare μ id C) :
    ∃ T : E → E, Measurable T ∧ MemLp T 2 μ ∧ (∫ x, ‖T x‖^2 ∂μ) ≤ C ∧
      Identity μ id v T := by
  obtain ⟨z,hz,he⟩ := represent _ _ hC (projection_price hs hi hv hp)
  refine ⟨z,(Lp.stronglyMeasurable z).measurable,Lp.memLp z,?_,?_⟩
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def] at hz
    simp_rw [real_inner_self_eq_norm_sq] at hz
    exact hz
  · intro f hf
    let g : tests d := ⟨f,hf⟩
    have ha : (gradientMap hs g : E → E) =ᵐ[μ] grad f := (cmem hs (grad_cont hf)).coeFn_toLp
    change testMap hs v g = _
    rw [← he,real_inner_comm,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx,id_eq]

theorem covariance (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) (u v : E) :
    (∫ x, ⟪x,u⟫ * ⟪x,v⟫ ∂μ) = ⟪u,v⟫ := by
  have H := hi.all_sq (u+v)
  have hc (v : E) : Continuous (fun x : E => ⟪x,v⟫) := continuous_id.inner continuous_const
  have h1 : Integrable (fun x => ⟪x,u⟫^2) μ := cint hs ((hc u).pow 2)
  have h2 : Integrable (fun x => (2:ℝ) * (⟪x,u⟫*⟪x,v⟫)) μ :=
    (cint hs ((hc u).mul (hc v))).const_mul _
  have h3 : Integrable (fun x => ⟪x,v⟫^2) μ := cint hs ((hc v).pow 2)
  have he (x : E) : ⟪x,u+v⟫^2 = ⟪x,u⟫^2 + 2*(⟪x,u⟫*⟪x,v⟫) + ⟪x,v⟫^2 := by
    rw [inner_add_right]
    ring
  simp only [id_eq, he] at H
  rw [integral_add (f := fun x => ⟪x,u⟫^2 + 2*(⟪x,u⟫*⟪x,v⟫)) (h1.add h2) h3,
    integral_add h1 h2,integral_const_mul,norm_add_sq_real] at H
  have hu := hi.all_sq u
  have hv := hi.all_sq v
  simp only [id_eq] at hu hv
  linarith

theorem mean (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) {v : E} {T : E → E} (ht : MemLp T 2 μ)
    (he : Identity μ id v T) : ∫ x, T x ∂μ = v := by
  apply ext_inner_left ℝ
  intro u
  let f := (InnerProductSpace.toDual ℝ E) u
  have h := he f f.contDiff
  have hgrad (x : E) : grad f x = u := by
    rw [grad,f.fderiv]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  have hf (x : E) : f x = ⟪x,u⟫ := by
    dsimp [f]
    rw [real_inner_comm]
  simp only [id_eq,hgrad,hf] at h
  rw [integral_inner (ht.integrable (by norm_num)) u,covariance hs hi,real_inner_comm] at h
  exact h.symm

theorem kernel_error (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) {v : E} (hv : ‖v‖ = 1)
    {C : ℝ} (hC : 0 ≤ C) (hp : Poincare μ id C) :
    ∃ T : E → E, Measurable T ∧ MemLp T 2 μ ∧ Identity μ id v T ∧
      (∫ x, T x-v ∂μ) = 0 ∧ (∫ x, ‖T x-v‖^2 ∂μ) ≤ C-1 := by
  obtain ⟨T,hm,ht,hn,he⟩ := kernel hs hi hv hC hp
  have hμ := mean hs hi ht he
  have hT := ht.integrable (by norm_num)
  refine ⟨T,hm,ht,he,?_,?_⟩
  · rw [integral_sub hT (integrable_const _),hμ,integral_const,probReal_univ,one_smul,sub_self]
  · have h1 := (memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).mp ht
    have h2 := (hT.const_inner (𝕜 := ℝ) v).const_mul (2:ℝ)
    have eq (x : E) : ‖T x-v‖^2 = ‖T x‖^2 - 2 * ⟪v,T x⟫ + ‖v‖^2 := by
      rw [norm_sub_sq_real,real_inner_comm]
    simp_rw [eq]
    rw [integral_add (f := fun x => ‖T x‖^2 - 2 * ⟪v,T x⟫)
      (h1.sub h2) (integrable_const _),integral_sub h1 h2,integral_const_mul,
      integral_inner hT v,hμ,real_inner_self_eq_norm_sq,integral_const,probReal_univ,
      one_smul,hv]
    linarith

end ConvexMix.Stein
