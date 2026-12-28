import PriceDual

/-!
# Corollary 1 of the high-dimensional paper

The fixed-body implication uses exact balancing for the enlarged density
band only. The high-dimensional specialization inherits exactly the two
analytic inputs of the prescribed-marginal theorem.
-/
open MeasureTheory Filter Set
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {u : Fin d → X → ℝ}

/-- It suffices to check every zero-sum row in one common conull set.
The joint law need not be absolutely continuous on the product. -/
def Feasible (μ : Measure X) (u : Fin d → X → ℝ) (n : ℕ) (f : X → ℝ) : Prop :=
  ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧
    ∀ r : Fin n → X, (∀ i, r i ∈ G) → (∀ j, ∑ i, u j (r i) = 0) →
      0 ≤ ∑ i, f (r i)

theorem integral_linear (hu : ∀ i, Integrable (u i) μ) (hc : Centered u μ)
    (v : Fin d → ℝ) : ∫ x, linear u v x ∂μ = 0 := by
  unfold Centered at hc
  unfold linear
  rw [integral_finsetSum Finset.univ (fun i _ => (hu i).const_mul (v i))]
  simp only [integral_const_mul,hc,mul_zero,Finset.sum_const_zero]

/-- The constant price has distance one, including on nonsymmetric bodies. -/
theorem distance_one [IsProbabilityMeasure μ] (hu : ∀ i, Integrable (u i) μ)
    (hc : Centered u μ) : distance μ u (fun _ => 1) = 1 := by
  unfold distance
  have hl (v : Fin d → ℝ) : 1 ≤ ∫ x, |1 - linear u v x| ∂μ := by
    refine le_trans ?_ (abs_integral_le_integral_abs (μ := μ)
      (f := fun x => 1 - linear u v x))
    rw [integral_sub (integrable_const _) (linear_integrable hu v), integral_linear hu hc]
    simp
  apply le_antisymm _ (le_ciInf hl)
  have hb : BddBelow (range (fun v : Fin d → ℝ => ∫ x, |1 - linear u v x| ∂μ)) := by
    exact ⟨1,by rintro _ ⟨v,rfl⟩; exact hl v⟩
  exact (ciInf_le hb 0).trans (by simp [linear])

theorem feasible_one (μ : Measure X) (u : Fin d → X → ℝ) (n : ℕ) :
    Feasible μ u n (fun _ => 1) := by
  refine ⟨univ,Eventually.of_forall fun _ => mem_univ _,fun _ _ _ => ?_⟩
  exact Finset.sum_nonneg fun _ _ => zero_le_one

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {a b c : ℝ} {B : Body d} {ν : Measure B.K} {f : B.K → ℝ}

/-- Integrate a feasible representative along a balanced row. -/
theorem price_nonneg (hn : 0 < n) (hbal : B.Balanced n ν)
    (hac : ν ≪ B.uniform) (hf : Integrable f ν)
    (hfeas : Feasible B.uniform B.coords n f) : 0 ≤ ∫ x, f x ∂ν := by
  obtain ⟨Ω,m,L,Y,_,hm,hzero⟩ := hbal
  obtain ⟨G,hG,hrow⟩ := hfeas
  have hi (i : Fin n) : Integrable f (L.map (Y i)) := by rw [(hm i).2]; exact hf
  have hej (i : Fin n) : ∫ w, f (Y i w) ∂L = ∫ x, f x ∂ν := by
    rw [← integral_map (hm i).1.aemeasurable (hi i).aestronglyMeasurable,(hm i).2]
  have ha : ∀ᵐ w ∂L, ∀ i, Y i w ∈ G := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (hm i).1.aemeasurable
    rw [(hm i).2]
    exact hac.ae_le hG
  have h : 0 ≤ ∫ w, ∑ i, f (Y i w) ∂L := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with w hw
    refine hrow (fun i => Y i w) hw (fun j => ?_)
    have hj := congrFun (hzero w) j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [coords, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_eq_zero,hj]
  rw [integral_finsetSum Finset.univ (f := fun i w => f (Y i w))
    (fun i _ => (hi i).comp_measurable (hm i).1)] at h
  simp only [hej, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by positivity : (0 : ℝ) < n)

/-- The algebraic and measure-theoretic implication at a fixed dimension
and count. No high-dimensional analysis is assumed in this step. -/
theorem strict_price_of_balancing [IsProbabilityMeasure ν]
    (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b)
    (hν : Centered B.coords ν) (hband : Band B.uniform a b ν)
    (hn : 0 < n)
    (hmix : ∀ σ : Measure B.K, IsProbabilityMeasure σ → Centered B.coords σ →
      Band B.uniform ((a-c)/(1+c)) ((b+c)/(1-c)) σ → B.Balanced n σ)
    (hf : Integrable f B.uniform) (hfeas : Feasible B.uniform B.coords n f) :
    c * distance B.uniform B.coords f ≤ ∫ x, f x ∂ν := by
  have hu (j) : Integrable (B.coords j) B.uniform := (B.reg j).2 _ B.prob
  obtain ⟨L,hl,hl0,hld⟩ := norming hu hf
  obtain ⟨σ,hp,hs,Z,hZ,he⟩ := tilt hband hc hca ha hb L hl
  have hcenter : Centered B.coords σ := by
    intro j
    have hj := he (B.coords j) (hu j)
    rw [hl0 j,hν j,mul_zero,sub_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_right hZ.ne'
  have hd := upper hs (div_nonneg (by linarith) (by linarith))
  have hi := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hd
  have hpos := price_nonneg hn (hmix σ hp hcenter hs) (ac hd) hi hfeas
  have h := mul_nonneg hpos hZ.le
  rw [he f hf,hld] at h
  exact sub_nonneg.mp h

/-- Corollary 1. One dimension threshold works for every admissible law,
count and integrable feasible price. The same threshold gives rigidity. -/
theorem strict_price_threshold (hi : IsoperimetricEstimate) (hg : GaussianEstimate)
    (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ f : K.K → ℝ, Integrable f K.uniform → Feasible K.uniform K.coords n f →
        c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) ∧
          ((∫ x, f x ∂ν) = 0 ↔ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) := by
  have hc1 : 0 < 1-c := by linarith
  have ha' : 0 < (a-c)/(1+c) := div_pos (by linarith) (by linarith)
  have ha'' : (a-c)/(1+c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hb' : 1 ≤ (b+c)/(1-c) := (one_le_div hc1).mpr (by linarith)
  obtain ⟨D,hD⟩ := prescribed_threshold hi hg ha' ha'' hb'
  refine ⟨D,?_⟩
  intro d hd K ν hp hν hband n hn f hf hfeas
  have h := strict_price_of_balancing hc hca ha hb hν hband (by omega : 0 < n)
    (fun σ hs hcs hbσ => hD d hd K σ hs hcs hbσ n hn) hf hfeas
  refine ⟨h,?_,?_⟩
  · intro hz
    have hu (j) : Integrable (K.coords j) K.uniform := (K.reg j).2 _ K.prob
    apply linear_of_distance_zero hu hf
    apply le_antisymm _ (distance_nonneg hu hf)
    apply le_of_mul_le_mul_left _ hc
    rw [mul_zero,← hz]
    exact h
  · rintro ⟨v,hv⟩
    rw [integral_congr_ae ((ac (upper hband (by linarith))).ae_le hv)]
    exact integral_linear (fun i => (K.reg i).2 _ hp) hν v

end ConvexMix.Body
