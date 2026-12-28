import SimplexCyclic
import PriceNormalize
import Mathlib.MeasureTheory.Measure.Support

/-!
# The simplex obstruction for general probability laws

Only support at the vertices is needed. In particular no density, let alone
a uniform lower bound on the density, is required. The sum constraint is
an almost-sure constraint at the law's own mean, not the volume centroid.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d n : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "I" => Fin (d+1)

def lawMean (ν : Measure K.K) : V := ∫ x : K.K, x.val ∂ν

theorem lawMean_uniform : K.lawMean K.uniform = K.centroid := by
  funext j
  exact eval_integral (f := fun x : K.K => x.val) (fun i => K.integ i K.uniform) j

/-- All marginals agree with ν, with an arbitrary target mean. -/
def MixAt (n : ℕ) (ν : Measure K.K) (target : V) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → K.K),
    IsProbabilityMeasure P ∧ (∀ i, Measurable (X i) ∧ P.map (X i) = ν) ∧
      ∀ᵐ ω ∂P, (∑ i, (X i ω).val) = (n : ℝ) • target

/-- No other target mean is possible for a constant-sum coupling. -/
theorem MixAt.mean_eq {K : Body d} {ν : Measure K.K} [IsProbabilityMeasure ν]
    {m : Fin d → ℝ} (h : K.MixAt n ν m) (hn : 0 < n) : m = K.lawMean ν := by
  obtain ⟨Ω,mΩ,P,X,hP,hX,hs⟩ := h
  have hi (i : Fin n) : Integrable (fun w => (X i w).val) P := by
    have hh : MeasurePreserving (X i) P ν := ⟨(hX i).1,(hX i).2⟩
    exact hh.integrable_comp_of_integrable
      ((integrable_pi_iff (f := fun x : K.K => x.val)).mpr (fun j => K.integ j ν))
  have he (i : Fin n) : (∫ w, (X i w).val ∂P) = K.lawMean ν := by
    unfold lawMean
    rw [← (hX i).2,integral_map (hX i).1.aemeasurable
      (continuous_subtype_val.aestronglyMeasurable)]
  have hsum := integral_congr_ae hs
  rw [integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul] at hsum
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ] at hsum
  exact smul_right_injective V (by positivity : (n : ℝ) ≠ 0) hsum.symm

theorem full_of_domination {ν : Measure K.K} {a : ℝ} (ha : 0 < a)
    (hν : ∀ s, MeasurableSet s → a*K.uniform.real s ≤ ν.real s) :
    ν.support = univ := by
  rw [Measure.support_eq_forall_isOpen,Set.eq_univ_iff_forall]
  intro x U hx hu
  obtain ⟨A,hA,rfl⟩ := isOpen_induced_iff.mp hu
  have h := K.open_cap_pos ⟨K.centroid,K.centroid_interior⟩ ha hν hA x.property hx
  exact ENNReal.toReal_pos_iff.mp h |>.1

theorem uniform_full : K.uniform.support = univ :=
  K.full_of_domination one_pos (fun _ _ => by simp)

namespace SimplexFrame
variable {K} (S : SimplexFrame K) {ν : Measure K.K}

theorem mean_coord (i : I) (ν : Measure K.K) [IsProbabilityMeasure ν] :
    (∫ x, S.coord i x.val ∂ν) = S.coord i (K.lawMean ν) := by
  have hi : Integrable (fun x : K.K => x.val) ν :=
    integrable_pi_iff.mpr (fun j => K.integ j ν)
  let T := (S.L i).toContinuousLinearMap
  change (∫ x, T x.val + S.b i ∂ν) = T (∫ x, x.val ∂ν) + S.b i
  rw [integral_add (T.integrable_comp hi) (integrable_const _),
    T.integral_comp_comm hi,integral_const,probReal_univ,one_smul]

/-- The estimate needs only the corresponding vertex in the support. -/
theorem vertex_bound {target : Fin d → ℝ} (i : I) (hn : 0 < n)
    (hv : (⟨S.v i,S.mem_vertex i⟩ : K.K) ∈ ν.support) (h : K.MixAt n ν target) :
    1 ≤ (n : ℝ) * S.coord i target := by
  obtain ⟨Ω,targetΩ,P,X,hP,hX,hs⟩ := h
  let a : Fin n := ⟨0,hn⟩
  have hle : ∀ᵐ x ∂ν, S.coord i x.val ≤ n * S.coord i target := by
    rw [← (hX a).2]
    have hm : MeasurableSet {x : K.K | S.coord i x.val ≤ n * S.coord i target} :=
      measurableSet_le ((S.cont i).measurable.comp measurable_subtype_coe) measurable_const
    apply (ae_map_iff (hX a).1.aemeasurable hm).mpr
    filter_upwards [hs] with w hw
    exact (Finset.single_le_sum (f := fun j => S.coord i (X j w).val)
      (fun j _ => S.nonneg i (X j w).property) (Finset.mem_univ a)).trans_eq
      (S.coord_sum i (fun j => (X j w).val) hw)
  by_contra! hc
  let U := {x : K.K | n * S.coord i target < S.coord i x.val}
  have hu : IsOpen U := isOpen_lt continuous_const ((S.cont i).comp continuous_subtype_val)
  have hmem : (⟨S.v i,S.mem_vertex i⟩ : K.K) ∈ U := by
    change n * S.coord i target < S.coord i (S.v i)
    simpa [S.vertex] using hc
  have hpos := (Measure.mem_support_iff_forall _).mp hv U (hu.mem_nhds hmem)
  rw [ae_iff] at hle
  simp only [not_le] at hle
  exact hpos.ne' hle

/-- In the notation of the manuscript, n times the least barycentric
coordinate of the mean must be at least one. -/
theorem minimum_bound {target : Fin d → ℝ} (hn : 0 < n) (hν : ν.support = univ) (h : K.MixAt n ν target) :
    1 ≤ (n : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i => S.coord i target) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => S.coord i target)
  rw [hi]
  exact S.vertex_bound i hn (by rw [hν]; trivial) h

include S in
theorem count_bound {target : Fin d → ℝ} (hn : 0 < n) (hν : ν.support = univ) (h : K.MixAt n ν target) :
    d+1 ≤ n := by
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => S.vertex_bound i hn (by rw [hν]; trivial) h)
  rw [← Finset.mul_sum,S.sum_one,mul_one] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  exact_mod_cast he

include S in
theorem critical_mean {target : Fin d → ℝ} (hν : ν.support = univ) (h : K.MixAt (d+1) ν target) :
    target = K.centroid := by
  have hle (i : I) (_ : i ∈ Finset.univ) : S.coord i K.centroid ≤ S.coord i target := by
    have hi := S.vertex_bound i (Nat.succ_pos _) (by rw [hν]; trivial) h
    rw [S.centroid_coord,div_le_iff₀ (by positivity),mul_comm]
    simpa using hi
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp
    ((S.sum_one K.centroid).trans (S.sum_one target).symm)
  exact S.sep _ _ fun i => (he i (Finset.mem_univ _)).symm

include S in
theorem full_support_critical (ν : Measure K.K) (hν : ν.support = univ)
    (h : K.MixAt (d+1) ν (K.lawMean ν)) : K.lawMean ν = K.centroid :=
  S.critical_mean hν h

end SimplexFrame
end ConvexMix.Body
