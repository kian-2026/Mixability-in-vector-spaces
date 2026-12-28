import Bodies
import Mathlib.Analysis.Convex.Topology

/-!
# Sharpness of the universal count
The usual simplex in ℝᵈ has d coordinate functions and one remaining
barycentric coordinate. All d+1 coordinate sums must reach one. Adding
these inequalities avoids any separate calculation of the centroid.
-/

open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ} {a b : ℝ}


def simplexSet (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem simplex_interior (d : ℕ) : (interior (simplexSet d)).Nonempty := by
  let U : Set (Fin d → ℝ) := (⋂ i, {x | 0 < x i}) ∩ {x | ∑ i, x i < 1}
  have ho : IsOpen U :=
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hu : U ⊆ simplexSet d := fun x hx =>
    ⟨fun i => le_of_lt (mem_iInter.mp hx.1 i),le_of_lt hx.2⟩
  refine ⟨fun _ => 1/((d:ℝ)+1), interior_maximal hu ho ?_⟩
  constructor
  · exact mem_iInter.mpr fun _ => by dsimp; positivity
  · simp only [mem_ofPred_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)

/-- The standard full-dimensional simplex with the last barycentric
coordinate suppressed. Its vertices are the origin and the d unit vectors. -/
def simplex (d : ℕ) : Body d where
  K := simplexSet d
  compact := by
    have hc : IsClosed (simplexSet d) := by
      change IsClosed ({x : (Fin d → ℝ) | ∀ i, 0 ≤ x i} ∩ {x : (Fin d → ℝ) | ∑ i, x i ≤ 1})
      rw [ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0:(Fin d → ℝ))) (b := 1)) hc
    exact fun x hx => ⟨hx.1,fun i =>
      (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  convex := by
    intro x hx y hy r s hr hs hrs
    refine ⟨fun i => add_nonneg (mul_nonneg hr (hx.1 i)) (mul_nonneg hs (hy.1 i)), ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 hr)
      (mul_le_mul_of_nonneg_left hy.2 hs)).trans_eq (by simpa)
  pos := (isOpen_interior.measure_pos volume (simplex_interior d)).trans_le
    (measure_mono interior_subset)

local notation "V" => (Fin d → ℝ)

/-- An open cap meeting the body has positive mass under any law
that dominates a positive multiple of normalized volume. -/
theorem open_cap_pos (K : Body d) (hi : (interior K.K).Nonempty)
    {ν : Measure K.K} (ha : 0 < a)
    (hν : ∀ s, MeasurableSet s → a * K.uniform.real s ≤ ν.real s)
    {U : Set V} (ho : IsOpen U) {x : V} (hx : x ∈ K.K) (hu : x ∈ U) :
    0 < ν.real ((Subtype.val : K.K → V) ⁻¹' U) := by
  have hcl : x ∈ closure (interior K.K) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  have hpos := (ho.inter isOpen_interior).measure_pos volume
    (mem_closure_iff.mp hcl U ho hu)
  have hsub : U ∩ interior K.K ⊆ Subtype.val '' ((Subtype.val : K.K → V) ⁻¹' U) := by
    rintro y ⟨hy,hy'⟩
    exact ⟨⟨y,interior_subset hy'⟩,hy,rfl⟩
  refine lt_of_lt_of_le (mul_pos ha ?_) (hν _ (ho.measurableSet.preimage measurable_subtype_coe))
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [uniform, Measure.smul_apply,smul_eq_mul,
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr K.compact.measure_lt_top.ne)
    (hpos.trans_le (measure_mono hsub)).ne'

/-- A nonnegative coordinate attaining one cannot have constant row
sum strictly below one. Only the first marginal is needed. -/
theorem coordinate_sum_ge_one (K : Body d) (hi : (interior K.K).Nonempty)
    {ν : Measure K.K} (hn : 0 < n) (ha : 0 < a)
    (hν : ∀ s, MeasurableSet s → a * K.uniform.real s ≤ ν.real s)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Fin n → Ω → K.K}
    (hlaw : ∀ i, Measurable (Y i) ∧ P.map (Y i) = ν)
    (f : V → ℝ) (hf : Continuous f) (h0 : ∀ x ∈ K.K, 0 ≤ f x)
    {v : V} (hv : v ∈ K.K) (hv' : f v = 1)
    (hs : ∀ w, ∑ i, f (Y i w).val = b) : 1 ≤ b := by
  by_contra! hb
  let i : Fin n := ⟨0,hn⟩
  let U := {x : V | b < f x}
  have ho : IsOpen U := isOpen_lt continuous_const hf
  have hpos := K.open_cap_pos hi ha hν ho hv (show b < f v by rw [hv']; exact hb)
  have he : Y i ⁻¹' ((Subtype.val : K.K → V) ⁻¹' U) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    have hle := Finset.single_le_sum (f := fun j => f (Y j w).val)
      (fun j _ => h0 _ (Y j w).property) (Finset.mem_univ i)
    exact (not_lt.mpr (hle.trans_eq (hs w))) hw
  rw [← (hlaw i).2,Measure.real_def,Measure.map_apply (hlaw i).1
    (ho.measurableSet.preimage measurable_subtype_coe),he,measure_empty,ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

/-- The lower density bound alone suffices for the obstruction. -/
theorem simplex_sharp {ν : Measure (simplex d).K} (hn : 0 < n) (ha : 0 < a)
    (hν : ∀ s, MeasurableSet s → a * (simplex d).uniform.real s ≤ ν.real s)
    (h : (simplex d).Balanced n ν) : d+1 ≤ n := by
  obtain ⟨Ω,mΩ,P,Y,_,hlaw,hs⟩ := h
  let K := simplex d
  have hsum (w : Ω) (j : Fin d) : ∑ i, (Y i w).val j = (n:ℝ)*K.centroid j := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (hs w) j
  have he (j : Fin d) : 1 ≤ (n:ℝ)*K.centroid j := by
    let v : V := fun k => if k=j then 1 else 0
    have hv : v ∈ K.K := by
      refine ⟨fun k => ?_,?_⟩
      · dsimp [v]; split <;> norm_num
      · simp [v]
    exact K.coordinate_sum_ge_one (simplex_interior d) hn ha hν hlaw (fun x => x j)
      (continuous_apply _) (fun x hx => hx.1 j) hv (by simp [v]) (fun w => hsum w j)
  have hz : (0:V) ∈ K.K := ⟨fun _ => le_rfl,by simp⟩
  have hr : 1 ≤ (n:ℝ) - ∑ j, (n:ℝ)*K.centroid j := by
    refine K.coordinate_sum_ge_one (simplex_interior d) hn ha hν hlaw (fun x => 1 - ∑ j, x j)
      (by fun_prop) (fun x hx => sub_nonneg.mpr hx.2) hz (by simp) ?_
    intro w
    rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i j => (Y i w).val j)]
    simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hlow : (d:ℝ) ≤ ∑ j, (n:ℝ)*K.centroid j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  exact_mod_cast (show (d:ℝ)+1 ≤ n by linarith)

/-- The standard simplex witnesses sharpness for normalized volume in every dimension. -/
theorem simplex_uniform_sharp (hn : 0 < n)
    (h : (simplex d).Balanced n (simplex d).uniform) : d+1 ≤ n :=
  simplex_sharp hn one_pos (fun _ _ => by simp) h

/-- No smaller positive count works for every convex body. -/
theorem universal_count_lower (hn : 0 < n)
    (h : ∀ K : Body d, K.Balanced n K.uniform) : d+1 ≤ n :=
  simplex_uniform_sharp hn (h (simplex d))

end ConvexMix.Body
