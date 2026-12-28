import Port435
import SteinProduct

/-!
# Stein discrepancy of the normalized law

The adjoint of isometric pullback is a contraction from the original
probability space to square-integrable functions of the statistic alone.
It yields a deterministic Stein field on the law of the normalized sum.
The final step uses a single external transport inequality for one law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d h : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem project_residual {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X R : Ω → E} (hX : Measurable X) (hr : MemLp R 2 P) :
    ∃ U : E → E, Measurable U ∧ MemLp U 2 (P.map X) ∧
      (∫ x, ‖U x‖^2 ∂P.map X) ≤ (∫ x, ‖R x‖^2 ∂P) ∧
      ∀ g : E → E, MemLp g 2 (P.map X) →
        (∫ x, ⟪g x,U x⟫ ∂P.map X) = ∫ x, ⟪g (X x),R x⟫ ∂P := by
  have hm : MeasurePreserving X P (P.map X) := ⟨hX,rfl⟩
  let A : Lp E 2 (P.map X) →ₗᵢ[ℝ] Lp E 2 P := Lp.compMeasurePreservingₗᵢ ℝ X hm
  let r := hr.toLp R
  let u := ContinuousLinearMap.adjoint A.toContinuousLinearMap r
  refine ⟨u,(Lp.stronglyMeasurable u).measurable,Lp.memLp u,?_,?_⟩
  · have hu : ‖u‖ ≤ ‖r‖ := by
      apply ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).le_opNorm r).trans
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul_of_nonneg_right A.norm_toContinuousLinearMap_le
        (norm_nonneg _)).trans (one_mul _).le
    have he := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,
      L2.inner_def] at he
    simp_rw [real_inner_self_eq_norm_sq] at he
    apply he.trans
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hr.coeFn_toLp] with x hx
    change ‖hr.toLp R x‖^2 = _
    rw [hx]
  · intro g hg
    have ht : ⟪hg.toLp g,u⟫ = ⟪(hg.comp_measurePreserving hm).toLp _,r⟫ :=
      ContinuousLinearMap.adjoint_inner_right A.toContinuousLinearMap _ _
    rw [L2.inner_def,L2.inner_def] at ht
    refine Eq.trans ?_ (ht.trans ?_)
    · apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    · apply integral_congr_ae
      filter_upwards [(hg.comp_measurePreserving hm).coeFn_toLp,hr.coeFn_toLp] with x hx hy
      dsimp only [r]
      rw [hx,hy]
      rfl

theorem project_kernel {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X T : Ω → E} {v : E} (hX : Measurable X)
    (hs : ∃ S, IsCompact S ∧ P.map X Sᶜ = 0) (ht : MemLp T 2 P) (he : Identity P X v T) :
    ∃ τ : E → E, Measurable τ ∧ MemLp τ 2 (P.map X) ∧ Identity (P.map X) id v τ ∧
      (∫ x, ‖τ x-v‖^2 ∂P.map X) ≤ (∫ x, ‖T x-v‖^2 ∂P) := by
  obtain ⟨U,hm,hU,hb,hg⟩ := project_residual (R := fun x => T x-v) hX
    (ht.sub (memLp_const v))
  refine ⟨fun x => U x+v,hm.add measurable_const,hU.add (memLp_const v),?_,?_⟩
  · intro f hf
    have hx : MeasurePreserving X P (P.map X) := ⟨hX,rfl⟩
    have hg' := cmem hs (grad_cont hf)
    have hv : MemLp (fun _ => v) 2 (P.map X) := memLp_const _
    have hc : Continuous (fun x => ⟪grad f x,v⟫) := (grad_cont hf).inner (continuous_const (y := v))
    have hl : Continuous (fun x : E => ⟪x,v⟫ * f x) :=
      (continuous_id.inner continuous_const).mul hf.continuous
    simp only [id_eq,inner_add_right]
    rw [integral_map hX.aemeasurable hl.aestronglyMeasurable,he f hf,
      integral_add (inner_int hg' hU) (inner_int hg' hv), hg _ hg',
      integral_map hX.aemeasurable hc.aestronglyMeasurable]
    have h₁ : Integrable (fun x => ⟪grad f (X x),T x-v⟫) P :=
      inner_int (hg'.comp_measurePreserving hx) (ht.sub (memLp_const v))
    have h₂ : Integrable (fun x => ⟪grad f (X x),v⟫) P :=
      inner_int (hg'.comp_measurePreserving hx) (memLp_const v)
    rw [← integral_add h₁ h₂]
    simp only [← inner_add_right,sub_add_cancel]
  · simp only [add_sub_cancel_right]
    exact hb

theorem normalized_compact (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0) (h : ℕ) :
    ∃ S, IsCompact S ∧ (iid μ h).map normalizedSum Sᶜ = 0 := by
  obtain ⟨K,hK,h0⟩ := iid_compact hs h
  have hc := sum_cont (d := d) (h := h)
  refine ⟨normalizedSum '' K,hK.image hc,?_⟩
  rw [Measure.map_apply hc.measurable (hK.image hc).measurableSet.compl]
  apply measure_mono_null _ h0
  exact fun x hx hx' => hx (mem_image_of_mem _ hx')

/-- Standard basis vectors label the rows of the kernel matrix. -/
def axis (i : Fin d) : E := EuclideanSpace.single i 1

def matrixError (μ : Measure E) (τ : Fin d → E → E) : ℝ :=
  ∑ i, ∫ x, ‖τ i x - axis i‖^2 ∂μ

def IsKernel (μ : Measure E) (τ : Fin d → E → E) : Prop :=
  ∀ i, Measurable (τ i) ∧ MemLp (τ i) 2 μ ∧ Identity μ id (axis i) (τ i)

/-- On the actual law of the normalized sum, with no transport
hypothesis and no separate assumption on a Stein kernel. -/
theorem normalized_kernel (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (hi : Geometry.Iso μ id) {C : ℝ} (hC : 0 ≤ C) (hp : Poincare μ id C)
    (hh : 1 ≤ h) :
    ∃ τ : Fin d → E → E, IsKernel ((iid μ h).map normalizedSum) τ ∧
      matrixError ((iid μ h).map normalizedSum) τ ≤ (d:ℝ)*(C-1)/h := by
  let ν := (iid μ h).map normalizedSum
  have hv (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]
  have H (i : Fin d) : ∃ U : E → E,
      (Measurable U ∧ MemLp U 2 ν ∧ Identity ν id (axis i) U) ∧
        (∫ x, ‖U x-axis i‖^2 ∂ν) ≤ (C-1)/h := by
    obtain ⟨T,_,ht,he,hm,hb⟩ := kernel_error hs hi (hv i) hC hp
    obtain ⟨U,hU,hU',hUe,hUb⟩ := project_kernel sum_cont.measurable
      (normalized_compact hs h) (average_mem ht h) (average_identity hs ht he hh)
    refine ⟨U,⟨hU,hU',hUe⟩,hUb.trans ?_⟩
    rw [variance ht hm hh]
    exact div_le_div_of_nonneg_right hb (by positivity)
  choose τ hτ hτ' using H
  refine ⟨τ,hτ,?_⟩
  unfold matrixError
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hτ' i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_assoc]
  exact le_rfl


theorem kernel_centered (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {τ : Fin d → E → E} (hτ : IsKernel μ τ) : ∫ x, x ∂μ = 0 := by
  apply PiLp.ext
  intro i
  have h := (hτ i).2.2 (fun _ => 1) contDiff_const
  have g (x : E) : grad (fun _ => 1) x = 0 := by simp [grad,fderiv_fun_const]
  simp only [id_eq,mul_one,g,inner_zero_left,integral_zero] at h
  simp_rw [real_inner_comm (axis i)] at h
  have hI : Integrable (fun x : E => x) μ := cint hs continuous_id
  rw [integral_inner hI] at h
  simpa [axis,EuclideanSpace.inner_single_left] using h

/-- The square of the Hilbert–Schmidt error, written entry by entry. -/
theorem matrix_error_eq {τ : Fin d → E → E} (hτ : IsKernel μ τ) :
    matrixError μ τ = ∫ x, ∑ i, ∑ j, (τ i x j - if i = j then 1 else 0)^2 ∂μ := by
  have hI (i : Fin d) : Integrable (fun x => ‖τ i x - axis i‖^2) μ := by
    have h : MemLp (fun x => τ i x - axis i) 2 μ := (hτ i).2.1.sub (memLp_const _)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  unfold matrixError
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply integral_congr_ae
  filter_upwards with x
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  simp only [axis,EuclideanSpace.single,PiLp.sub_apply,PiLp.single_apply,Real.norm_eq_abs,sq_abs,eq_comm (a := j)]

def partialAt (f : E → ℝ) (i : Fin d) (x : E) : ℝ := fderiv ℝ f x (axis i)

/-- Equation (2.1) in Ledoux–Nourdin–Peccati, using the gradient of each
partial derivative for the corresponding row of the Hessian. -/
def HessianIdentity (μ : Measure E) (τ : Fin d → E → E) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ 2 f →
    (∫ x, ⟪x,grad f x⟫ ∂μ) = ∫ x, ∑ i, ⟪grad (partialAt f i) x,τ i x⟫ ∂μ

theorem kernel_hessian (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {τ : Fin d → E → E} (hτ : IsKernel μ τ) : HessianIdentity μ τ := by
  intro f hf
  have hpartial (i : Fin d) : ContDiff ℝ 1 (partialAt f i) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hleft (x : E) : ⟪x,grad f x⟫ = ∑ i, ⟪x,axis i⟫ * partialAt f i x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [partialAt,← grad_apply,mul_comm]
    simp [axis,EuclideanSpace.inner_single_right]
  have hI (i : Fin d) : Integrable (fun x => ⟪x,axis i⟫ * partialAt f i x) μ :=
    cint hs ((continuous_id.inner continuous_const).mul (hpartial i).continuous)
  have hJ (i : Fin d) : Integrable (fun x => ⟪grad (partialAt f i) x,τ i x⟫) μ :=
    inner_int (cmem hs (grad_cont (hpartial i))) (hτ i).2.1
  simp_rw [hleft]
  rw [integral_finsetSum _ (fun i _ => hI i),integral_finsetSum _ (fun i _ => hJ i)]
  exact Finset.sum_congr rfl (fun i _ => (hτ i).2.2 _ (hpartial i))

/-- Compact-support specialization of Ledoux, Nourdin and Peccati,
Proposition 3.1 (arXiv:1403.5855v2, p. 23): W₂² ≤ discrepancy².
Here the right side is the error of any specified matrix field.
Testing constants forces centering. -/
def TransportBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure ν → (∃ S, IsCompact S ∧ ν Sᶜ = 0) →
    (∫ x, x ∂ν) = 0 → ∀ τ : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    (∀ i, Measurable (τ i) ∧ MemLp (τ i) 2 ν) → HessianIdentity ν τ →
      transportSq ν (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ (↑(matrixError ν τ) : EReal)

theorem gaussianEstimate (hs : TransportBound) : GaussianEstimate := by
  intro d hd μ hμ _ hcomp hi C hC hp h hh
  obtain ⟨τ,hτ,hb⟩ := normalized_kernel hcomp hi hC hp hh
  have hp' : IsProbabilityMeasure ((iid μ h).map normalizedSum) :=
    ConvexMix.probability_map sum_cont.measurable.aemeasurable
  have hs' := normalized_compact hcomp h
  exact (hs d hd _ hp' hs' (kernel_centered hs' hτ) τ
    (fun i => ⟨(hτ i).1,(hτ i).2.1⟩)
    (kernel_hessian hs' hτ)).trans (EReal.coe_le_coe_iff.mpr hb)

end ConvexMix.Stein
