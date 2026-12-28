import PriceWitness
import WangHigh

/-!
# Continuous separation, strict positivity, and the asymptotically best price constant

The continuous dual characterization is finite-dimensional and independent
of asymptotic inputs. For integrable tests it suffices to check feasibility
on one common conull subset, as in Corollary 1. The final statement takes
the supremum over constants that work uniformly in every sufficiently
large dimension, without claiming that the supremum is attained.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open Price
variable {d n : ℕ} {K : Body d} {ν : Measure K.K} {f : K.K → ℝ}

/-- A single balanced configuration realizes a cost no greater than the
average under the coupling. This works for every integrable cost. -/
theorem Balanced.pick_row (h : K.Balanced n ν) (hf : Integrable f ν) :
    ∃ r : Row K.coords n, (∑ i, f (ev i r)) ≤ n * ∫ x, f x ∂ν := by
  obtain ⟨Ω,mΩ,P,X,hP,hX,hs⟩ := h
  let R (w : Ω) : Row K.coords n := ⟨fun i => X i w,by
    intro j
    have hj := congrFun (hs w) j
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hj
    simp only [coords,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_eq_zero,hj]⟩
  have hi (i : Fin n) : Integrable (fun w => f (X i w)) P := by
    have hm : MeasurePreserving (X i) P ν := ⟨(hX i).1,(hX i).2⟩
    exact hm.integrable_comp_of_integrable hf
  have he (i : Fin n) : (∫ w, f (X i w) ∂P) = ∫ x, f x ∂ν := by
    have hf' : Integrable f (P.map (X i)) := by rw [(hX i).2]; exact hf
    rw [← integral_map (hX i).1.aemeasurable hf'.aestronglyMeasurable,(hX i).2]
  let g (w : Ω) := (∑ i, f (X i w)) - n * ∫ x, f x ∂ν
  have hi' := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have h0 : (∫ w, g w ∂P) = 0 := by
    unfold g
    rw [integral_sub hi' (integrable_const _),integral_finsetSum _ (fun i _ => hi i)]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      integral_const,probReal_univ,one_smul,sub_self]
  by_contra! h
  have hp (w : Ω) : 0 < g w := sub_pos.mpr (h (R w))
  have hz := (integral_eq_zero_iff_of_nonneg (f := g) (fun w => (hp w).le)
    (hi'.sub (integrable_const _))).mp h0
  obtain ⟨w,hw⟩ := hz.exists
  exact (hp w).ne' hw

theorem balanced_iff_continuous [IsProbabilityMeasure ν] (hn : 0 < n) :
    K.Balanced n ν ↔ ∀ f : K.K → ℝ, Continuous f →
      ∃ r : Row K.coords n, (∑ i, f (ev i r)) ≤ n * ∫ x, f x ∂ν := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  constructor
  · intro h f hc
    exact h.pick_row (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro h
    apply K.realize
    by_contra hm
    obtain ⟨f,hc,h0,hp⟩ := separating_price hn hm
    obtain ⟨r,hr⟩ := h f hc
    rw [h0,mul_zero] at hr
    exact (hp r).not_ge hr

/-- The explicit separation proof can equivalently exclude all normalized prices. -/
theorem balanced_iff_no_separator (hn : 0 < n) :
    K.Balanced n K.uniform ↔ ¬ ∃ g, K.NormalizedPrice n g := by
  constructor
  · rintro h ⟨g,hg,h0,_,_,hp⟩
    obtain ⟨r,hr⟩ := (balanced_iff_continuous hn).mp h g hg
    rw [h0,mul_zero] at hr
    exact (hp r).not_ge hr
  · intro h
    apply K.realize
    by_contra hm
    exact h (normalized_separator hn hm)

/-- A continuous separating function may be shifted by the minimum
average over the compact row space, yielding a negative expectation. -/
theorem negative_feasible_separator [IsProbabilityMeasure ν] (hn : 0 < n)
    (h : ¬ K.Balanced n ν) :
    ∃ g : K.K → ℝ, Continuous g ∧ Feasible K.uniform K.coords n g ∧ (∫ x, g x ∂ν) < 0 := by
  obtain ⟨f,hf,hzero,hpos⟩ := separating_price (K := K) (ν := ν) hn
    (fun hmix => h (K.realize hmix))
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : CompactSpace (Row K.coords n) := K.rowsCompact n
  let x : K.K := ⟨K.centroid,interior_subset K.centroid_interior⟩
  let r₀ : Row K.coords n := ⟨fun _ => x,by intro j; simp [x,coords]⟩
  let F (r : Row K.coords n) := ∑ i, f (ev i r)
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    hf.comp ((continuous_apply i).comp continuous_subtype_val)
  obtain ⟨r,_,hr⟩ := isCompact_univ.exists_isMinOn ⟨r₀,mem_univ _⟩ hc.continuousOn
  let c := F r / n
  have hn' : 0 < (n : ℝ) := by positivity
  have hp : 0 < c := div_pos (hpos r) hn'
  refine ⟨fun y => f y - c,hf.sub continuous_const,⟨univ,
    Eventually.of_forall (fun _ => mem_univ _),?_⟩,?_⟩
  · intro Y _ hY
    have hy : F r ≤ ∑ i, f (Y i) := hr (mem_univ (⟨Y,hY⟩ : Row K.coords n))
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_nonneg.mpr ((mul_div_cancel₀ (F r) hn'.ne').le.trans hy)
  · have hi : Integrable f ν :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi (integrable_const _),hzero,integral_const,probReal_univ,one_smul]
    exact sub_neg.mpr hp

/-- Absolute continuity suffices for the integrable dual formulation.
The common conull set is taken with respect to uniform volume. -/
theorem balanced_iff_feasible [IsProbabilityMeasure ν] (hn : 0 < n)
    (hac : ν ≪ K.uniform) :
    K.Balanced n ν ↔ ∀ g : K.K → ℝ, Integrable g ν → Feasible K.uniform K.coords n g →
      0 ≤ ∫ x, g x ∂ν := by
  refine ⟨fun h _ hi hg => price_nonneg hn h hac hi hg,?_⟩
  intro h
  by_contra hneg
  obtain ⟨g,hg,hf,hc⟩ := negative_feasible_separator hn hneg
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  exact hc.not_ge (h g
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf)

/-- Form of Corollary 1 with strict positivity for every non-linear price. -/
theorem corollary1_strict {a b c : ℝ} (hc : 0 < c) (hca : c < a)
    (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ f : K.K → ℝ, Integrable f K.uniform → Feasible K.uniform K.coords n f →
        (¬ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) →
          0 < distance K.uniform K.coords f ∧
            0 < c * distance K.uniform K.coords f ∧
            c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) := by
  obtain ⟨D,hD⟩ := corollary1_verified hc hca ha hb
  refine ⟨D,?_⟩
  intro d hd K ν hp hν hband n hn f hf hg hnlin
  have hu (i) : Integrable (K.coords i) K.uniform := (K.reg i).2 _ K.prob
  have hpos := lt_of_le_of_ne (distance_nonneg hu hf)
    (fun h => hnlin (linear_of_distance_zero hu hf h.symm))
  exact ⟨hpos,mul_pos hc hpos,(hD d hd K ν hp hν hband n hn f hf hg).1⟩

def volumeConstants : Set ℝ :=
  {c | ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, ∀ f : K.K → ℝ,
      Integrable f K.uniform → Feasible K.uniform K.coords n f →
        c * distance K.uniform K.coords f ≤ ∫ x, f x ∂K.uniform}

theorem volume_constant_mem {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : c ∈ volumeConstants := by
  obtain ⟨D,hD⟩ := corollary1_verified hc hc1 le_rfl le_rfl
  exact ⟨D,fun d hd K n hn f hf hg =>
    (hD d hd K K.uniform K.prob K.center (fun _ _ => by simp) n hn f hf hg).1⟩

/-- The constant test f = 1 proves sharpness, even before taking d to infinity. -/
theorem volume_constant_optimal : IsLUB volumeConstants 1 := by
  constructor
  · rintro c ⟨D,hD⟩
    let Q := simplex D
    have hu (i) : Integrable (Q.coords i) Q.uniform := (Q.reg i).2 _ Q.prob
    have ht := hD D le_rfl Q (D+1) le_rfl (fun _ => 1) (integrable_const _) (feasible_one _ _ _)
    simpa only [distance_one hu Q.center,mul_one,integral_const,probReal_univ,one_smul] using ht
  · intro b hb
    by_contra! h
    obtain ⟨c,hc,hc1⟩ := exists_between (max_lt h zero_lt_one)
    exact (lt_of_le_of_lt (le_max_left _ _) hc).not_ge
      (hb (volume_constant_mem (lt_of_le_of_lt (le_max_right _ _) hc) hc1))

end ConvexMix.Body
