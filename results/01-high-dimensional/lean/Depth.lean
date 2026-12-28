import Estimates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ} {τ H : X → ℝ} {E : Set X} {L M c₀ : ℝ}

/-- The cost of the outer shell above the rare-depth cutoff is bounded
uniformly in the dimension. We use just the term of degree 58 of exp. -/
theorem outer_depth_cost (hM : 0 ≤ M) (hc : 0 < c₀)
    (houter : μ.real E ≤ M * d * Real.exp (-(c₀ * Real.sqrt d))) :
    μ.real E * ((d : ℝ)^14)^2 ≤ M * ((Nat.factorial 58 : ℝ) / c₀^58) := by
  have hfac : 0 < (Nat.factorial 58 : ℝ) := by
    exact_mod_cast Nat.factorial_pos 58
  have hx := Real.pow_div_factorial_le_exp (c₀ * Real.sqrt d) (by positivity) 58
  rw [mul_pow, show (Real.sqrt d)^58 = (Real.sqrt d ^ 2)^29 by ring,
      Real.sq_sqrt (by positivity)] at hx
  rw [div_le_iff₀ hfac] at hx
  calc
    _ ≤ M * d * Real.exp (-(c₀ * Real.sqrt d)) * ((d:ℝ)^14)^2 :=
      mul_le_mul_of_nonneg_right houter (sq_nonneg _)
    _ = M * ((d:ℝ)^29 / Real.exp (c₀ * Real.sqrt d)) := by
      rw [Real.exp_neg, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by
        rw [mul_comm, mul_comm (Nat.factorial 58 : ℝ)]
        exact hx)) hM

/-- One dyadic shell of the inverse depth. On raising the base in the
rare-event estimate to the fourth power, d ≥ 9000 absorbs 60^4.
Only the first 56 powers are needed; the other powers cost at most 1. -/
theorem depth_shell_arithmetic (hd : 9000 ≤ d) (j : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ (d:ℝ) * t ≤ 1 ∧
      t^4 = ((d:ℝ)^14 * 2^j)⁻¹ ∧
      (60 * (d:ℝ)^2 * Real.sqrt d * t)^d * ((d:ℝ)^14 * 2^(j+1))^2 ≤
        4 * ((1:ℝ)/2)^j := by
  have hd' : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  have du : 1 ≤ (d:ℝ) := by linarith
  have two : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  let q : ℝ := ((d:ℝ)^14 * 2^j)⁻¹
  let t := Real.sqrt (Real.sqrt q)
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have tq : t^4 = ((d:ℝ)^14 * 2^j)⁻¹ := by
    rw [show t^4 = (t^2)^2 by ring]
    dsimp only [t,q]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have ht : (d:ℝ) * t ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) zero_le_one
    rw [mul_pow, tq, one_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ du (show 4 ≤ 14 by decide)).trans
      (le_mul_of_one_le_right (by positivity) two)
  refine ⟨t,tp,ht,tq,?_⟩
  let b := 60 * (d:ℝ)^2 * Real.sqrt d * t
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have b4 : b^4 ≤ ((d:ℝ)^2 * 2^j)⁻¹ := by
    have h60 : (60:ℝ)^4 ≤ (d:ℝ)^2 := by nlinarith
    calc
      _ = 60^4 / ((d:ℝ)^4 * 2^j) := by
        dsimp only [b]
        rw [mul_pow, tq, mul_pow, show (Real.sqrt d)^4 = (Real.sqrt d ^ 2)^2 by ring,
          Real.sq_sqrt (by positivity)]
        field_simp
      _ ≤ (d:ℝ)^2 / ((d:ℝ)^4 * 2^j) := div_le_div_of_nonneg_right h60 (by positivity)
      _ = _ := by field_simp
  have b1 : b ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) zero_le_one
    rw [one_pow]
    exact b4.trans (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ du) two))
  calc
    _ ≤ ((b^4)^14) * ((d:ℝ)^14 * 2^(j+1))^2 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one bp b1 (by omega))
        (sq_nonneg _)
    _ ≤ (((d:ℝ)^2 * 2^j)⁻¹)^14 * ((d:ℝ)^14 * 2^(j+1))^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b4 14) (sq_nonneg _)
    _ = 4 * (((1:ℝ)/2)^j)^12 := by
      rw [pow_succ,div_pow,one_pow]
      field_simp
      ring
    _ ≤ _ := by
      have hu : ((1:ℝ)/2)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h := pow_le_pow_of_le_one (by positivity) hu (show 1 ≤ 12 by decide)
      rw [pow_one] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)

variable [IsProbabilityMeasure μ]

/-- Integrate the large values of H on disjoint measurable dyadic shells.
The probability comparison is made only almost everywhere; measurability
of the auxiliary depth function is not needed. -/
theorem depth_high_part (hd : 9000 ≤ d) (hm : Measurable H)
    (hseg : ∀ᵐ x ∂μ, H x ≤ max L (τ x)⁻¹)
    (hrare : ∀ t : ℝ, 0 ≤ t → (d : ℝ) * t ≤ 1 →
      μ.real {i | τ i ≤ t^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * t)^d) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x, L < H x → (d:ℝ)^14 ≤ H x → x ∈ S) ∧
      IntegrableOn (fun x => H x ^ 2) S μ ∧ (∫ x in S, H x ^ 2 ∂μ) ≤ 8 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let D := (d:ℝ)^14
  have Dp : 0 < D := by dsimp [D]; positivity
  let U : ℕ → Set X := fun j => {x | L < H x ∧ D * 2^j ≤ H x ∧ H x < D * 2^(j+1)}
  have hu : ∀ j, MeasurableSet (U j) := by
    intro j
    exact (measurableSet_lt measurable_const hm).inter
      ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))
  have hdis : Pairwise (Function.onFun Disjoint U) := by
    have aux : ∀ i j : ℕ, i < j → Disjoint (U i) (U j) := by
      intro i j hij
      refine Set.disjoint_left.mpr (fun x hi hj => ?_)
      have hij' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (show (1:ℝ) ≤ 2 by norm_num) (show i+1 ≤ j by omega)) Dp.le
      exact (not_lt.mpr (hij'.trans hj.2.1)) hi.2.2
    intro i j h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact aux i j hij
    · exact (aux j i hji).symm
  have hsq : ∀ j, ∀ᵐ x ∂μ.restrict (U j), H x ^ 2 ≤ (D * 2^(j+1))^2 := by
    intro j
    filter_upwards [ae_restrict_mem (hu j)] with x hx
    exact pow_le_pow_left₀ ((show 0 ≤ D * 2^j by positivity).trans hx.2.1) hx.2.2.le 2
  have hi : ∀ j, IntegrableOn (fun x => H x ^ 2) (U j) μ := by
    intro j
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable
      ((D * 2^(j+1))^2) ?_
    filter_upwards [hsq j] with x h
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h
  have hj : ∀ j : ℕ, (∫ x in U j, H x ^ 2 ∂μ) ≤ 4 * ((1:ℝ)/2)^j := by
    intro j
    obtain ⟨t,ht,hdt,hq,hnum⟩ := depth_shell_arithmetic hd j
    have hmeas : μ.real (U j) ≤ μ.real {x | τ x ≤ t^4} := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
      apply measure_mono_ae
      filter_upwards [hseg] with x hx
      intro hxu
      have hL' : H x ≤ (τ x)⁻¹ := (le_max_iff.mp hx).resolve_left (not_le.mpr hxu.1)
      have hpos : 0 < τ x := inv_pos.mp
        ((show 0 < D * 2^j by positivity).trans_le (hxu.2.1.trans hL'))
      change τ x ≤ t^4
      rw [hq]
      exact (le_inv_comm₀ hpos (by positivity)).mpr (hxu.2.1.trans hL')
    have hμ := hmeas.trans (hrare t ht hdt)
    calc
      _ ≤ ∫ _ in U j, (D * 2^(j+1))^2 ∂μ :=
        integral_mono_ae (hi j) (integrable_const _) (hsq j)
      _ = μ.real (U j) * (D * 2^(j+1))^2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans hnum
  have hgeom : HasSum (fun j : ℕ => 4 * ((1:ℝ)/2)^j) 8 := by
    rw [show (8:ℝ) = 4*2 by norm_num]
    exact hasSum_geometric_two.mul_left (4:ℝ)
  have hsum : Summable (fun j => ∫ x in U j, H x ^ 2 ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun x => sq_nonneg _)) hj hgeom.summable
  have hsum' : Summable (fun j => ∫ x in U j, ‖H x ^ 2‖ ∂μ) := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsum
  have hInt := integrableOn_iUnion_of_summable_integral_norm hi hsum'
  refine ⟨⋃ j, U j, MeasurableSet.iUnion hu, ?_, hInt, ?_⟩
  · intro x hLx hx
    obtain ⟨j,hlo,hhi⟩ :=
      exists_nat_pow_near ((one_le_div Dp).mpr hx) (show (1:ℝ) < 2 by norm_num)
    exact Set.mem_iUnion.mpr ⟨j,hLx,by
      rw [mul_comm]; exact (le_div_iff₀ Dp).mp hlo,by
      rw [mul_comm]; exact (div_lt_iff₀ Dp).mp hhi⟩
  · rw [integral_iUnion hu hdis hInt, ← hgeom.tsum_eq]
    exact hsum.tsum_le_tsum hj hgeom.summable

/-- Uniform second moment for the pointwise inverse depth of a reflected
anchor. Take τ(x) to be the depth at -x/d, H(x) the inverse depth at -x/t
with t ≥ d, and L the inverse of the central depth lower bound. -/
theorem depth_moment (hd : 9000 ≤ d) (hL : 0 ≤ L) (hM : 0 ≤ M) (hc : 0 < c₀)
    (hm : Measurable H) (he : MeasurableSet E)
    (hn : ∀ᵐ x ∂μ, 0 ≤ H x)
    (hseg : ∀ᵐ x ∂μ, H x ≤ max L (τ x)⁻¹)
    (hbulk : ∀ᵐ x ∂μ, x ∉ E → (τ x)⁻¹ ≤ L)
    (houter : μ.real E ≤ M * d * Real.exp (-(c₀ * Real.sqrt d)))
    (hrare : ∀ t : ℝ, 0 ≤ t → (d : ℝ) * t ≤ 1 →
      μ.real {i | τ i ≤ t^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * t)^d) :
    Integrable H μ ∧ Integrable (fun x => H x ^ 2) μ ∧
      (∫ x, H x ^ 2 ∂μ) ≤ L^2 + M * ((Nat.factorial 58:ℝ) / c₀^58) + 8 := by
  obtain ⟨S,hs,hinc,hsint,hscost⟩ := depth_high_part hd hm hseg hrare
  let D := (d:ℝ)^14
  let B : X → ℝ := fun _ => L^2
  let F := E.indicator (fun _ => D^2)
  let G := S.indicator (fun x => H x ^ 2)
  have hb : Integrable B μ := integrable_const _
  have hf : Integrable F μ := (integrable_const _).indicator he
  have hg : Integrable G μ := hsint.integrable_indicator hs
  have hdom : ∀ᵐ x ∂μ, H x ^ 2 ≤ B x + F x + G x := by
    filter_upwards [hn, hseg, hbulk] with x hp hu hv
    have fb : 0 ≤ F x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    have gb : 0 ≤ G x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    change H x ^ 2 ≤ L^2 + F x + G x
    by_cases h : H x ≤ L
    · exact (pow_le_pow_left₀ hp h 2).trans (by linarith)
    have hmem : x ∈ E := by
      by_contra hx
      exact h (hu.trans (max_le le_rfl (hv hx)))
    by_cases h' : D ≤ H x
    · have gval : G x = H x ^ 2 := Set.indicator_of_mem (hinc x (lt_of_not_ge h) h') _
      rw [gval]
      linarith [pow_nonneg hL 2]
    · have fval : F x = D^2 := Set.indicator_of_mem hmem _
      rw [fval]
      exact (pow_le_pow_left₀ hp (le_of_not_ge h') 2).trans (by linarith [pow_nonneg hL 2])
  have hsq : Integrable (fun x => H x ^ 2) μ :=
    ((hb.add hf).add hg).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun x => sq_nonneg _)) hdom
  have hfirst : Integrable H μ := by
    refine (hsq.add (integrable_const (1:ℝ))).mono_nonneg hm.aestronglyMeasurable hn ?_
    filter_upwards with x
    change H x ≤ H x ^ 2 + 1
    nlinarith [sq_nonneg (H x - 1)]
  refine ⟨hfirst,hsq,?_⟩
  have hbound := integral_mono_ae hsq ((hb.add hf).add hg) hdom
  rw [integral_add' (hb.add hf) hg, integral_add' hb hf] at hbound
  have hB : ∫ x, B x ∂μ = L^2 := by simp [B]
  have hF : ∫ x, F x ∂μ ≤ M * ((Nat.factorial 58:ℝ) / c₀^58) := by
    dsimp only [F]
    rw [integral_indicator_const _ he, smul_eq_mul]
    exact outer_depth_cost hM hc houter
  have hG : ∫ x, G x ∂μ ≤ 8 := by
    dsimp only [G]
    rw [integral_indicator hs]
    exact hscost
  exact hbound.trans (add_le_add (add_le_add hB.le hF) hG)

/-- A union bound over the coordinates of the whitened point. -/
theorem outer_of_projections {x : X → EuclideanSpace ℝ (Fin d)} {r c : ℝ}
    (hr : 0 < r)
    (htail : ∀ j : Fin d, ∀ s : ℝ, 0 ≤ s →
      μ.real {i | s < |x i j|} ≤ M * Real.exp (-(c*s))) :
    μ.real {i | r * d < ‖x i‖} ≤ M * d * Real.exp (-(c*r*Real.sqrt d)) := by
  let F : Fin d → Set X := fun j => {i | r * Real.sqrt d < |x i j|}
  have hu : {i | r * d < ‖x i‖} ⊆ ⋃ j, F j := by
    intro i hi
    by_contra h
    have hb : ∀ j, |x i j| ≤ r * Real.sqrt d :=
      fun j => le_of_not_gt fun hh => h (Set.mem_iUnion.mpr ⟨j,hh⟩)
    change r * d < ‖x i‖ at hi
    apply (not_le.mpr hi)
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, (r * Real.sqrt d)^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb j) _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, Real.sq_sqrt (by positivity)]
        ring
  refine (measureReal_mono hu).trans ((measureReal_iUnion_fintype_le F).trans ?_)
  calc
    _ ≤ ∑ _ : Fin d, M * Real.exp (-(c*(r*Real.sqrt d))) :=
      Finset.sum_le_sum fun j _ => htail j _ (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc c]
      ring

/-- Geometric interface: τ is the depth at -x/d and σ the depth at -x/t.
The zero-depth exceptional set is null by the fourth-power rare estimate. -/
theorem depth_moment_projection {x : X → EuclideanSpace ℝ (Fin d)}
    {r c : ℝ} {σ : X → ℝ} (hd : 9000 ≤ d) (hr : 0 < r) (hM : 0 ≤ M)
    (hc : 0 < c) (hx : Measurable x) (hm : Measurable σ)
    (hseg : ∀ᵐ i ∂μ, min (r^2) (τ i) ≤ σ i)
    (hbulk : ∀ᵐ i ∂μ, ‖x i‖ ≤ r * d → r^2 ≤ τ i)
    (htail : ∀ j : Fin d, ∀ s : ℝ, 0 ≤ s →
      μ.real {i | s < |x i j|} ≤ M * Real.exp (-(c*s)))
    (hrare : ∀ t : ℝ, 0 ≤ t → (d : ℝ) * t ≤ 1 →
      μ.real {i | τ i ≤ t^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * t)^d) :
    Integrable (fun i => (σ i)⁻¹) μ ∧ Integrable (fun i => (σ i)⁻¹ ^ 2) μ ∧
    (∫ i, (σ i)⁻¹ ^ 2 ∂μ) ≤ ((r^2)⁻¹)^2 + M * ((Nat.factorial 58:ℝ) / (c*r)^58) + 8 := by
  have hpos : ∀ᵐ i ∂μ, 0 < τ i := by
    have hd0 : d ≠ 0 := by omega
    have h := hrare 0 le_rfl (by simp)
    simp only [zero_pow (by decide : (4:ℕ) ≠ 0), mul_zero, zero_pow hd0] at h
    have hz : μ.real {i | τ i ≤ 0} = 0 := le_antisymm h measureReal_nonneg
    rw [ae_iff]
    simp only [not_lt]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  have hs : ∀ᵐ i ∂μ, 0 < σ i := by
    filter_upwards [hpos,hseg] with i h h'
    exact lt_of_lt_of_le (lt_min (by positivity) h) h'
  refine depth_moment (τ := τ) hd (by positivity) hM (mul_pos hc hr) hm.inv
    (measurableSet_lt measurable_const hx.norm) ?_ ?_ ?_ (outer_of_projections hr htail) hrare
  · filter_upwards [hs] with i h using (inv_pos.mpr h).le
  · filter_upwards [hs,hpos,hseg] with i hi hp h
    rcases min_le_iff.mp h with h | h
    · exact le_max_of_le_left ((inv_le_inv₀ hi (by positivity)).mpr h)
    · exact le_max_of_le_right ((inv_le_inv₀ hi hp).mpr h)
  · filter_upwards [hpos,hbulk] with i hp hb
    exact fun h => (inv_le_inv₀ hp (by positivity)).mpr (hb (le_of_not_gt h))

end ConvexMix
