import Halfspace
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open ProbabilityTheory
open scoped Pointwise
namespace Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)

def shifted (x : K.K) : Set V := (fun z => -x.val+z) '' K.K

theorem shifted_compact (x : K.K) : IsCompact (K.shifted x) :=
  K.compact.image (continuous_const.add continuous_id)

theorem shifted_convex (x : K.K) : Convex ℝ (K.shifted x) := K.convex.translate _

theorem shifted_mem (x : K.K) (u : V) : u ∈ K.shifted x ↔ x.val+u ∈ K.K := by
  simp only [shifted,Set.image_add_left,neg_neg,mem_preimage]

theorem shifted_nhds {x : K.K} (hx : x.val ∈ interior K.K) : K.shifted x ∈ 𝓝 (0 : V) := by
  rw [shifted,Set.image_add_left,neg_neg]
  exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.mp hx)

def frac (x z : K.K) := gauge (K.shifted x) (z.val-x.val)

def tip (x z : K.K) : V := x.val + (K.frac x z)⁻¹ • (z.val-x.val)

theorem frac_range (x z : K.K) : K.frac x z ∈ Icc (0:ℝ) 1 :=
  ⟨gauge_nonneg _,gauge_le_one_of_mem ((K.shifted_mem x _).mpr
    (by simp))⟩

theorem frac_meas {x : K.K} (hx : x.val ∈ interior K.K) : Measurable (K.frac x) :=
  ((continuous_gauge (K.shifted_convex x) (K.shifted_nhds hx)).comp
    (continuous_subtype_val.sub continuous_const)).measurable

theorem tip_meas {x : K.K} (hx : x.val ∈ interior K.K) : Measurable (K.tip x) :=
  measurable_const.add ((K.frac_meas hx).inv.smul
    (measurable_subtype_coe.sub measurable_const))

theorem frac_zero {x : K.K} (hx : x.val ∈ interior K.K) (z : K.K) :
    K.frac x z = 0 ↔ z.val = x.val := by
  rw [frac,gauge_eq_zero (absorbent_nhds_zero (K.shifted_nhds hx))
    ((K.shifted_compact x).isVonNBounded ℝ),sub_eq_zero]

theorem line {x : K.K} (hx : x.val ∈ interior K.K) (z : K.K) :
    z.val = (1-K.frac x z) • x.val + K.frac x z • K.tip x z := by
  by_cases ht : K.frac x z = 0
  · rw [ht,zero_smul,sub_zero,one_smul,add_zero,(K.frac_zero hx z).mp ht]
  rw [tip,smul_add,smul_inv_smul₀ ht,sub_smul,one_smul]
  abel

theorem tip_mem {x : K.K} (hx : x.val ∈ interior K.K) (z : K.K) : K.tip x z ∈ K.K := by
  rw [tip,← K.shifted_mem]
  apply (K.shifted_compact x).isClosed.closure_eq.subset
  apply (gauge_le_one_iff_mem_closure (K.shifted_convex x) (K.shifted_nhds hx)).mp
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr (K.frac_range x z).1),smul_eq_mul]
  change (K.frac x z)⁻¹ * K.frac x z ≤ 1
  by_cases ht : K.frac x z = 0
  · simp [ht]
  · exact (inv_mul_cancel₀ ht).le

/-- The map from an anchor to a scaled copy of the body preserves the
ray endpoint for every positive scale, including at the anchor itself. -/
def contract (x : K.K) (u : ℝ) (v : V) : V := x.val + u • (v-x.val)

theorem scaled {x z w : K.K} {u : ℝ} (hu : 0 < u)
    (h : w.val = K.contract x u z.val) :
    K.frac x w = u * K.frac x z ∧ K.tip x w = K.tip x z := by
  have hw : w.val - x.val = u • (z.val-x.val) := by rw [h,contract,add_sub_cancel_left]
  have hf : K.frac x w = u * K.frac x z := by
    rw [frac,hw,gauge_smul_of_nonneg hu.le]
    rfl
  refine ⟨hf,?_⟩
  rw [tip,hw,hf,mul_inv_rev,mul_smul,inv_smul_smul₀ hu.ne']
  rfl

theorem contract_mass (x : K.K) {u : ℝ} (hu : 0 ≤ u) (S : Set V) :
    volume (K.contract x u '' S) = ENNReal.ofReal (u^d) * volume S := by
  have eq : K.contract x u '' S =
      (fun v => x.val+v) '' (u • ((fun v => -x.val+v) '' S)) := by
    change _ = (fun v => x.val+v) '' ((fun v => u • v) '' ((fun v => -x.val+v) '' S))
    rw [image_image,image_image]
    congr 1
    funext v
    change x.val + u • (v-x.val) = x.val + u • (-x.val+v)
    rw [sub_eq_neg_add]
  rw [eq,Set.image_add_left,measure_preimage_add,volume.addHaar_smul_of_nonneg hu,
      Set.image_add_left,measure_preimage_add]
  simp


theorem cone_scale {x : K.K} (hx : x.val ∈ interior K.K) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) (S : Set V) :
    Subtype.val '' (K.frac x ⁻¹' Iic u ∩ K.tip x ⁻¹' S) =
    K.contract x u '' (Subtype.val '' (K.tip x ⁻¹' S)) := by
  ext y
  constructor
  · rintro ⟨z,⟨hz,hz'⟩,rfl⟩
    let v := u⁻¹ • (z.val-x.val)
    have hv : x.val + v ∈ K.K := by
      rw [← K.shifted_mem]
      apply (K.shifted_compact x).isClosed.closure_eq.subset
      apply (gauge_le_one_iff_mem_closure (K.shifted_convex x) (K.shifted_nhds hx)).mp
      unfold v
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hu.le),smul_eq_mul,inv_mul_le_iff₀ hu,mul_one]
      exact hz
    let w : K.K := ⟨_,hv⟩
    have e : z.val = K.contract x u w.val := by
      change z.val = x.val + u • ((x.val+v)-x.val)
      rw [add_sub_cancel_left,show v = u⁻¹ • (z.val-x.val) from rfl,smul_inv_smul₀ hu.ne']
      abel
    refine ⟨w.val,⟨w,?_,rfl⟩,e.symm⟩
    change K.tip x w ∈ S
    rw [← (K.scaled hu e).2]
    exact hz'
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    have hmem : K.contract x u w.val ∈ K.K := by
      unfold contract
      rw [← K.shifted_mem]
      apply (K.shifted_convex x).smul_mem_of_zero_mem (mem_of_mem_nhds (K.shifted_nhds hx))
      · rw [K.shifted_mem]; simp
      · exact ⟨hu.le,hu'⟩
    let z : K.K := ⟨_,hmem⟩
    obtain ⟨ht, he⟩ := K.scaled (x := x) (w := z) (z := w) hu rfl
    refine ⟨z,⟨?_,?_⟩,rfl⟩
    · exact ht.trans_le (mul_le_of_le_one_right hu.le (K.frac_range x w).2)
    · change K.tip x z ∈ S
      rw [he]
      exact hw

theorem cone_prob (hd : 0 < d) {x : K.K} (hx : x.val ∈ interior K.K)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (S : Set V) :
    K.uniform (K.frac x ⁻¹' Iic u ∩ K.tip x ⁻¹' S) =
      ENNReal.ofReal (u^d) * K.uniform (K.tip x ⁻¹' S) := by
  simp only [uniform, Measure.smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply]
  rcases hu.eq_or_lt with hu|hu
  · subst u
    have : NeZero d := ⟨hd.ne'⟩
    have hs : Subtype.val '' (K.frac x ⁻¹' Iic 0 ∩ K.tip x ⁻¹' S) ⊆ {x.val} := by
      rintro _ ⟨z,⟨hz,_⟩,rfl⟩
      exact (K.frac_zero hx z).mp (le_antisymm hz (K.frac_range x z).1)
    rw [measure_mono_null hs (measure_singleton _)]
    simp [zero_pow hd.ne']
  · rw [K.cone_scale hx hu hu' S,K.contract_mass x hu.le, mul_left_comm]

theorem frac_cdf (hd : 0 < d) {x : K.K} (hx : x.val ∈ interior K.K)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    K.uniform.real {z | K.frac x z ≤ u} = u^d := by
  have he := K.cone_prob hd hx hu hu' univ
  simp only [preimage_univ, inter_univ, measure_univ,mul_one] at he
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (pow_nonneg hu d))

theorem frac_independent (hd : 0 < d) {x : K.K} (hx : x.val ∈ interior K.K) :
    IndepFun (K.frac x) (K.tip x) K.uniform := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro T S hT _
  let A := K.tip x ⁻¹' S
  let μ := K.uniform
  let t := K.frac x
  have ht : Measurable t := K.frac_meas hx
  have eq : (μ.restrict A).map t = μ A • μ.map t := by
    apply Measure.ext_of_Iic
    intro u
    rw [Measure.map_apply ht measurableSet_Iic,Measure.restrict_apply (ht measurableSet_Iic),
      Measure.smul_apply,smul_eq_mul,Measure.map_apply ht measurableSet_Iic]
    by_cases h0 : 0 ≤ u
    · by_cases h1 : u ≤ 1
      · have hy := K.cone_prob hd hx h0 h1 univ
        simp only [preimage_univ,inter_univ,measure_univ,mul_one] at hy
        rw [K.cone_prob hd hx h0 h1 S,hy,mul_comm]
      · have hu : t ⁻¹' Iic u = univ :=
          eq_univ_of_forall fun z => (K.frac_range x z).2.trans (le_of_not_ge h1)
        rw [hu,univ_inter,measure_univ,mul_one]
    · have hu : t ⁻¹' Iic u = ∅ :=
        eq_empty_of_forall_notMem fun z hz => h0 ((K.frac_range x z).1.trans hz)
      simp [hu]
  have he := congrArg (fun m : Measure ℝ => m T) eq
  rw [Measure.map_apply ht hT, Measure.restrict_apply (ht hT),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply ht hT,mul_comm] at he
  exact he
end Body
end ConvexMix
