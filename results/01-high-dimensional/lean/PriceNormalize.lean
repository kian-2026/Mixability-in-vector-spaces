import PriceSeparation

/-!
# Normalization of a strict separating price

The best linear correction is obtained inside a compact ball in a
finite-dimensional subspace of L¹. Strict positivity on the constant
centroid row forces a positive norm even though the row itself may have
zero probability.
-/
open MeasureTheory Filter Set Topology
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : ℕ}
    {u : Fin d → X → ℝ} {f : X → ℝ}

theorem nearest_in_subspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (z : E) :
    ∃ y : S, ∀ q : S, ‖z - y.val‖ ≤ ‖z - q.val‖ := by
  have : ProperSpace S := FiniteDimensional.proper ℝ S
  let A := Metric.closedBall (0:S) (2 * ‖z‖)
  have h0 : (0:S) ∈ A := Metric.mem_closedBall_self (by positivity)
  have hcmp : IsCompact A := isCompact_closedBall _ _
  have hcont : Continuous (fun w : S => ‖z - w.val‖) :=
    (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨y,_,hy⟩ := hcmp.exists_isMinOn ⟨0,h0⟩ hcont.continuousOn
  refine ⟨y,fun q => ?_⟩
  by_cases hq : q ∈ A
  · exact hy hq
  · have hz : ‖z - y.val‖ ≤ ‖z‖ := by simpa using hy h0
    have hn : 2 * ‖z‖ < ‖q.val‖ := by
      change 2 * ‖z‖ < ‖q‖
      simpa only [A, Metric.mem_closedBall, dist_zero_right, not_le] using hq
    have ht := norm_sub_norm_le q.val z
    rw [norm_sub_rev] at ht
    linarith

theorem nearest_linear (hu : ∀ i, Integrable (u i) μ) (hf : Integrable f μ) :
    ∃ v : Fin d → ℝ, ∀ w : Fin d → ℝ,
      (∫ x, |f x - linear u v x| ∂μ) ≤ ∫ x, |f x - linear u w x| ∂μ := by
  let S := LinearMap.range (linearMap hu)
  let z := hf.toL1 f
  obtain ⟨y,hy⟩ := nearest_in_subspace S z
  obtain ⟨v,hv⟩ := y.property
  have he (w) : (∫ x, |f x - linear u w x| ∂μ) = ‖z - linearMap hu w‖ := by
    change _ = ‖hf.toL1 f - (linear_integrable hu w).toL1 (linear u w)‖
    rw [← Integrable.toL1_sub,L1.norm_of_fun_eq_integral_norm]
    simp [Real.norm_eq_abs]
  refine ⟨v,fun w => ?_⟩
  rw [he v,he w,hv]
  let q : S := ⟨linearMap hu w,⟨w,rfl⟩⟩
  exact hy q

theorem normalize_distance
    {v : Fin d → ℝ}
    (hmin : ∀ w : Fin d → ℝ, (∫ x, |f x - linear u v x| ∂μ) ≤ ∫ x, |f x - linear u w x| ∂μ)
    {N : ℝ} (hn : 0 < N) (he : (∫ x, |f x - linear u v x| ∂μ) = N) :
    distance μ u (fun x => (f x - linear u v x) / N) = 1 := by
  let g := fun x => (f x - linear u v x) / N
  have hr (w : Fin d → ℝ) :
      (∫ x, |g x - linear u w x| ∂μ) =
      (∫ x, |f x - linear u (v + N • w) x| ∂μ) / N := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    have hlin : linear u (v + N • w) x = linear u v x + N * linear u w x := by
      simp [linear, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin, ← show |N| = N from abs_of_pos hn, ← abs_div]
    simp only [abs_of_pos hn]
    congr 1
    unfold g
    field_simp
    ring
  have hl (w) : 1 ≤ (∫ x, |g x - linear u w x| ∂μ) := by
    rw [hr, one_le_div hn, ← he]
    exact hmin _
  have hb : BddBelow (range (fun w => ∫ x, |g x - linear u w x| ∂μ)) :=
    ⟨1,by rintro _ ⟨w,rfl⟩; exact hl w⟩
  exact le_antisymm ((ciInf_le hb 0).trans (by rw [hr];simp [he,hn.ne'])) (le_ciInf hl)

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {K : Body d} {f : K.K → ℝ}

theorem centroid_interior (K : Body d) : K.centroid ∈ interior K.K := by
  obtain ⟨L,hL⟩ := K.exists_white
  have hu := K.white_ball L hL (K.log_caps L (BM.all_volumes d))
  let F := fun z => L (z - K.centroid)
  have hi : Function.Injective F := fun _ _ h => sub_left_inj.mp (L.injective h)
  have hF : Continuous F := L.continuous.comp (continuous_id.sub continuous_const)
  apply mem_interior_iff_mem_nhds.mpr
  have hnh : K.imageBody L ∈ 𝓝 (F K.centroid) := by
    simp only [F,sub_self,map_zero]
    exact mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) hu
  have hx := (hF.tendsto K.centroid) hnh
  change F ⁻¹' (F '' K.K) ∈ 𝓝 K.centroid at hx
  rw [Set.preimage_image_eq _ hi] at hx
  exact hx

/-- Positivity at the centroid implies positivity on a set of positive volume. -/
theorem price_norm_pos (hf : Continuous f) (hp : ∀ r : Row K.coords n, 0 < ∑ i, f (ev i r)) :
    0 < ∫ x, |f x| ∂K.uniform := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let q : K.K := ⟨K.centroid,interior_subset K.centroid_interior⟩
  let r : Row K.coords n := ⟨fun _ => q,by intro j; simp [q,coords]⟩
  have hq : 0 < f q := by
    have ht := hp r
    simp only [r,ev, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (by positivity : (0 : ℝ) ≤ n)
  let U := {x | 0 < f x}
  have ho : IsOpen U := isOpen_lt continuous_const hf
  obtain ⟨V,hV,hVU⟩ := isOpen_induced_iff.mp ho
  have hqV : K.centroid ∈ V := show q ∈ Subtype.val ⁻¹' V from hVU.symm ▸ hq
  have hv := (hV.inter isOpen_interior).measure_pos volume ⟨K.centroid,hqV,K.centroid_interior⟩
  have hsub : V ∩ interior K.K ⊆ Subtype.val '' U := by
    rintro x ⟨hx,hx'⟩
    refine ⟨⟨x,interior_subset hx'⟩,?_,rfl⟩
    rw [← hVU]
    exact hx
  have hpos : 0 < K.uniform U := by
    rw [uniform,Measure.smul_apply,smul_eq_mul,
      (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr K.compact.measure_lt_top.ne).ne' (hv.trans_le (measure_mono hsub)).ne'
  have hi := hf.abs.integrable_of_hasCompactSupport (μ := K.uniform)
    (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (f := fun x => |f x|) (fun _ => abs_nonneg _) hi).mpr
  exact hpos.trans_le (measure_mono (fun _ hx => (abs_pos.mpr (ne_of_gt hx)).ne'))

/-- The normalization used at the start of the explicit proof. -/
def NormalizedPrice (K : Body d) (n : ℕ) (f : K.K → ℝ) : Prop :=
  Continuous f ∧ (∫ x, f x ∂K.uniform) = 0 ∧ (∫ x, |f x| ∂K.uniform) = 1 ∧
    distance K.uniform K.coords f = 1 ∧ ∀ r : Row K.coords n, 0 < ∑ i, f (ev i r)

theorem normalized_separator (hn : 0 < n) (h : ¬ Mix K.coords n K.uniform) :
    ∃ f, K.NormalizedPrice n f := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨f,hf,h0,hp⟩ := separating_price hn h
  have hi : Integrable f K.uniform :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (j) : Integrable (K.coords j) K.uniform := (K.reg j).2 _ K.prob
  obtain ⟨v,hv⟩ := nearest_linear hu hi
  let g := fun x => f x - linear K.coords v x
  have hg : Continuous g := by
    refine hf.sub (continuous_finsetSum Finset.univ fun j _ => ?_)
    exact continuous_const.mul (((continuous_apply j).comp continuous_subtype_val).sub continuous_const)
  have hg0 : (∫ x, g x ∂K.uniform) = 0 := by
    unfold g
    rw [integral_sub hi (linear_integrable hu v),h0,integral_linear hu K.center,sub_zero]
  have hgp (r : Row K.coords n) : 0 < ∑ i, g (ev i r) := by
    have hr : (∑ i, linear K.coords v (ev i r)) = 0 := by
      unfold linear
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum,show ∑ i, K.coords j (ev i r) = 0 from r.property j,mul_zero]
    unfold g
    rw [Finset.sum_sub_distrib,hr,sub_zero]
    exact hp r
  let N := ∫ x, |g x| ∂K.uniform
  have hN : 0 < N := price_norm_pos hg hgp
  refine ⟨fun x => g x / N, hg.div_const _,?_,?_,normalize_distance hv hN rfl,?_⟩
  · rw [integral_div,hg0,zero_div]
  · simp only [abs_div,abs_of_pos hN,integral_div]
    exact div_self hN.ne'
  · intro r
    rw [← Finset.sum_div]
    exact div_pos (hgp r) hN

end ConvexMix.Body
