import PriceMeasure

/-!
# Distance to the linear prices

The norm in the quotient by the finite-dimensional range of the coordinate
map equals the infimum of the L¹ errors. Hahn--Banach gives a contractive
norming functional annihilating every coordinate. No density of continuous
prices is required.
-/
open MeasureTheory Filter Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {u : Fin d → X → ℝ} {f : X → ℝ}

/-- Linear prices, with the coordinates centered before taking a dot product. -/
def linear (u : Fin d → X → ℝ) (v : Fin d → ℝ) (x : X) : ℝ := ∑ i, v i * u i x

/-- The distance in Corollary 1, written explicitly as an infimum over vectors. -/
def distance (μ : Measure X) (u : Fin d → X → ℝ) (f : X → ℝ) : ℝ :=
  ⨅ v : Fin d → ℝ, ∫ x, |f x - linear u v x| ∂μ

theorem linear_integrable (hu : ∀ i, Integrable (u i) μ) (v : Fin d → ℝ) :
    Integrable (linear u v) μ :=
  integrable_finsetSum Finset.univ fun i _ => (hu i).const_mul (v i)

def linearMap (hu : ∀ i, Integrable (u i) μ) :
    (Fin d → ℝ) →ₗ[ℝ] (X →₁[μ] ℝ) where
  toFun v := (linear_integrable hu v).toL1 (linear u v)
  map_add' := by
    intro v w
    rw [← Integrable.toL1_add]
    apply Lp.ext
    refine Integrable.coeFn_toL1 _ |>.trans (EventuallyEq.trans ?_ (Integrable.coeFn_toL1 _).symm)
    exact Eventually.of_forall fun x => by simp [linear, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r v
    simp only [RingHom.id_apply, ← Integrable.toL1_smul]
    apply Lp.ext
    refine Integrable.coeFn_toL1 _ |>.trans (EventuallyEq.trans ?_ (Integrable.coeFn_toL1 _).symm)
    exact Eventually.of_forall fun x => by simp [linear, Finset.mul_sum, mul_assoc]

theorem coord_mem (hu : ∀ i, Integrable (u i) μ) (j : Fin d) :
    (hu j).toL1 (u j) ∈ LinearMap.range (linearMap hu) := by
  refine ⟨Pi.single j 1,?_⟩
  apply Lp.ext
  refine ((linear_integrable hu _).coeFn_toL1).trans (EventuallyEq.trans ?_ (hu j).coeFn_toL1.symm)
  exact Eventually.of_forall fun x => by
    simp [linear, Pi.single_apply, ite_mul]

/-- Explicit distance as the norm of the quotient element. -/
theorem distance_eq_norm (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    distance μ u f = ‖(LinearMap.range (linearMap hu)).mkQL (hf.toL1 f)‖ := by
  let S := LinearMap.range (linearMap hu)
  let R : (Fin d → ℝ) → S := fun v => ⟨linearMap hu v,⟨v,rfl⟩⟩
  have hR : Function.Surjective R := by
    rintro ⟨y,v,hv⟩
    exact ⟨v,Subtype.ext hv⟩
  have hnorm : ‖S.mkQL (hf.toL1 f)‖ = Metric.infDist (hf.toL1 f) (S : Set (X →₁[μ] ℝ)) :=
    QuotientAddGroup.norm_mk (S := S.toAddSubgroup) (hf.toL1 f)
  rw [hnorm,Metric.infDist_eq_iInf]
  refine Eq.trans ?_ (hR.iInf_comp (fun y : S => dist (hf.toL1 f) y.val))
  unfold distance
  refine iInf_congr fun v => ?_
  rw [dist_eq_norm]
  change _ = ‖hf.toL1 f - (linear_integrable hu v).toL1 (linear u v)‖
  rw [← Integrable.toL1_sub,L1.norm_of_fun_eq_integral_norm]
  simp [Real.norm_eq_abs]

theorem distance_nonneg (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    0 ≤ distance μ u f := by
  rw [distance_eq_norm hu hf]
  exact norm_nonneg _

/-- Closedness of the range upgrades distance zero to almost everywhere linearity. -/
theorem linear_of_distance_zero (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ)
    (h : distance μ u f = 0) : ∃ v : Fin d → ℝ, f =ᵐ[μ] linear u v := by
  let S := LinearMap.range (linearMap hu)
  have hs : IsClosed (S : Set (X →₁[μ] ℝ)) := S.closed_of_finiteDimensional
  rw [distance_eq_norm hu hf] at h
  have hz : Metric.infDist (hf.toL1 f) (S : Set (X →₁[μ] ℝ)) = 0 :=
    (QuotientAddGroup.norm_mk (S := S.toAddSubgroup) (hf.toL1 f)).symm.trans h
  have hm := (Metric.mem_closure_iff_infDist_zero ⟨0,S.zero_mem⟩).mpr hz
  rw [hs.closure_eq] at hm
  obtain ⟨v,hv⟩ := hm
  refine ⟨v, hf.coeFn_toL1.symm.trans ?_⟩
  rw [← hv]
  exact (linear_integrable hu v).coeFn_toL1

theorem norming (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    ∃ L : (X →₁[μ] ℝ) →L[ℝ] ℝ, (∀ g, ‖L g‖ ≤ ‖g‖) ∧
      (∀ i, L ((hu i).toL1 (u i)) = 0) ∧ L (hf.toL1 f) = distance μ u f := by
  let S := LinearMap.range (linearMap hu)
  obtain ⟨ℓ,hℓ,he⟩ := exists_dual_vector'' ℝ (S.mkQL (hf.toL1 f))
  refine ⟨ℓ.comp S.mkQL, ?_,?_,?_⟩
  · intro g
    exact (ℓ.le_opNorm (S.mkQL g)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hℓ).trans (Submodule.Quotient.norm_mk_le S g))
  · intro i
    have hz : S.mkQL ((hu i).toL1 (u i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (coord_mem hu i)
    rw [ContinuousLinearMap.comp_apply,hz,map_zero]
  · rw [distance_eq_norm hu hf,ContinuousLinearMap.comp_apply,he]
    rfl

end ConvexMix.Price
