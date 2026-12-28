import Simplex
import UniformVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cyclic barycentric shifts of a simplex

We work with any system of affine barycentric coordinates, without assuming
a formula for the centroid or for the volume of a simplex. A cyclic shift
is an affine automorphism. Its volume multiplier is one because it preserves
the whole body, which has positive finite volume.
-/

open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} {K : Body d}
local notation "V" => (Fin d → ℝ)
local notation "I" => Fin (d+1)

/-- Barycentric coordinates, specified by the linear and constant terms.
The vertices and defining half-spaces are part of the data. -/
structure SimplexFrame (K : Body d) where
  L : I → (V →ₗ[ℝ] ℝ)
  b : I → ℝ
  v : I → V
  total : ∀ x : V, (∑ i, (L i x + b i)) = 1
  atVertex : ∀ i j, L i (v j) + b i = if i = j then 1 else 0
  region : ∀ x, x ∈ K.K ↔ ∀ i, 0 ≤ L i x + b i
  sep : ∀ x y, (∀ i, L i x + b i = L i y + b i) → x = y

namespace SimplexFrame
variable (S : SimplexFrame K)

def coord (i : I) (x : V) := S.L i x + S.b i

theorem cont (i : I) : Continuous (S.coord i) :=
  (S.L i).continuous_of_finiteDimensional.add continuous_const

theorem sum_one (x : V) : (∑ i, S.coord i x) = 1 := S.total x

theorem vertex (i j : I) : S.coord i (S.v j) = if i = j then 1 else 0 := S.atVertex i j

theorem mem_vertex (j : I) : S.v j ∈ K.K :=
  (S.region _).mpr fun i => by rw [S.atVertex]; split <;> norm_num

theorem nonneg (i : I) {x : V} (hx : x ∈ K.K) : 0 ≤ S.coord i x := (S.region _).mp hx i

theorem le_one (i : I) {x : V} (hx : x ∈ K.K) : S.coord i x ≤ 1 :=
  (Finset.single_le_sum (f := fun j => S.coord j x)
    (fun j _ => S.nonneg j hx) (Finset.mem_univ i)).trans_eq (S.sum_one x)

/-- Rotate by k positions in the additive group of indices. -/
def rotate (k : I) (x : V) := ∑ i : I, S.coord (i+k) x • S.v i

theorem rotate_cont (k : I) : Continuous (S.rotate k) :=
  continuous_finsetSum _ fun i _ => (S.cont (i+k)).smul continuous_const

theorem rotate_coord (k i : I) (x : V) :
    S.coord i (S.rotate k x) = S.coord (i+k) x := by
  have hs : ∑ j : I, S.coord (j+k) x = 1 :=
    (Equiv.sum_comp (Equiv.addRight k) (fun j => S.coord j x)).trans (S.sum_one x)
  have hL (j : I) : S.L i (S.v j) = (if i = j then 1 else 0) - S.b i :=
    eq_sub_of_add_eq (S.atVertex i j)
  change S.L i (∑ j, S.coord (j+k) x • S.v j) + S.b i = _
  simp only [map_sum,map_smul,smul_eq_mul,hL,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hs,one_mul,sub_add_cancel,mul_ite,mul_one,mul_zero]
  simp

theorem rotate_injective (k : I) : Function.Injective (S.rotate k) := by
  intro x y hxy
  apply S.sep
  intro i
  obtain ⟨j,rfl⟩ := (Equiv.addRight k).surjective i
  change S.coord (j+k) x = S.coord (j+k) y
  rw [← S.rotate_coord,← S.rotate_coord,hxy]

theorem rotate_preimage (k : I) : S.rotate k ⁻¹' K.K = K.K := by
  ext x
  rw [mem_preimage,S.region,S.region]
  change (∀ i, 0 ≤ S.coord i (S.rotate k x)) ↔ ∀ i, 0 ≤ S.coord i x
  simp_rw [S.rotate_coord]
  constructor
  · intro h i
    simpa using h (i-k)
  · exact fun h i => h (i+k)

private theorem rotate_affine (k : I) :
    ∃ A : V ≃ₗ[ℝ] V, S.rotate k = (fun x => A x + S.rotate k 0) := by
  let T : V →ₗ[ℝ] V := ∑ i : I, (S.L (i+k)).smulRight (S.v i)
  have he (x : V) : S.rotate k x = T x + S.rotate k 0 := by
    simp [rotate,coord,T,LinearMap.sum_apply,add_smul,Finset.sum_add_distrib]
  have hi : Function.Injective T := by
    intro x y h
    apply S.rotate_injective k
    rw [he x,he y,h]
  exact ⟨LinearEquiv.ofInjectiveEndo T hi,funext he⟩

theorem volume_rotate (k : I) (A : Set V) : volume (S.rotate k ⁻¹' A) = volume A := by
  obtain ⟨T,hT⟩ := S.rotate_affine k
  let c := ENNReal.ofReal |LinearMap.det T.symm.toLinearMap|
  have hp (B : Set V) : volume (S.rotate k ⁻¹' B) = c * volume B := by
    rw [hT]
    change volume (T ⁻¹' ((fun y => y + S.rotate k 0) ⁻¹' B)) = _
    rw [Measure.addHaar_preimage_linearEquiv,measure_preimage_add_right]
  have he : c = 1 := by
    apply (ENNReal.mul_left_inj K.pos.ne' K.compact.measure_lt_top.ne).mp
    rw [← hp,S.rotate_preimage,one_mul]
  rw [hp,he,one_mul]

def cyclic (k : I) (x : K.K) : K.K :=
  ⟨S.rotate k x.val,show x.val ∈ S.rotate k ⁻¹' K.K from
    (S.rotate_preimage k).symm ▸ x.property⟩

theorem cyclic_law (k : I) : MeasurePreserving (S.cyclic k) K.uniform K.uniform := by
  have hm := (S.rotate_cont k).measurable
  have hc : Measurable (S.cyclic k) := (hm.comp measurable_subtype_coe).subtype_mk
  have hp : (volume : Measure V).map (S.rotate k) = volume := by
    ext A hA
    rw [Measure.map_apply hm hA,S.volume_rotate]
  refine ⟨hc,(MeasurableEmbedding.subtype_coe K.compact.measurableSet).map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe hc]
  change K.uniform.map (S.rotate k ∘ Subtype.val) = _
  rw [← Measure.map_map hm measurable_subtype_coe,K.uniform_map_val,
    Measure.map_smul _ hm.aemeasurable]
  have h := Measure.restrict_map (μ := (volume : Measure V)) hm K.compact.measurableSet
  rw [hp,S.rotate_preimage] at h
  rw [← h]

theorem rotate_sum (x : V) : (∑ k, S.rotate k x) = ∑ i, S.v i := by
  unfold rotate
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (∑ k : I, S.coord (i+k) x) = 1 :=
    (Equiv.sum_comp (Equiv.addLeft i) (fun j => S.coord j x)).trans (S.sum_one x)
  rw [← Finset.sum_smul,hs,one_smul]

theorem centroid_sum : (∑ i, S.v i) = ((d+1 : ℕ) : ℝ) • K.centroid := by
  funext j
  have hp (k : I) : (∫ x, (S.cyclic k x).val j ∂K.uniform) = K.centroid j := by
    have hm : Measurable (fun x : K.K => x.val j) :=
      (measurable_pi_apply j).comp measurable_subtype_coe
    exact (integral_map (S.cyclic_law k).measurable.aemeasurable
      hm.aestronglyMeasurable).symm.trans (by rw [(S.cyclic_law k).map_eq]; rfl)
  have hs (x : K.K) : ∑ k, (S.cyclic k x).val j = (∑ i, S.v i) j := by
    simpa only [Finset.sum_apply,cyclic] using congrFun (S.rotate_sum x.val) j
  have hi (k : I) : Integrable (fun x => (S.cyclic k x).val j) K.uniform :=
    (S.cyclic_law k).integrable_comp_of_integrable (K.integ j K.uniform)
  have he := integral_finsetSum Finset.univ (fun k _ => hi k)
  simp_rw [hs,hp] at he
  simpa only [integral_const,probReal_univ,one_smul,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Pi.smul_apply,smul_eq_mul] using he

include S in
theorem balanced : K.Balanced (d+1) K.uniform :=
  ⟨K.K,inferInstance,K.uniform,S.cyclic,inferInstance,
    fun k => ⟨(S.cyclic_law k).measurable,(S.cyclic_law k).map_eq⟩,
    fun x => (S.rotate_sum x.val).trans S.centroid_sum⟩

theorem coord_sum (i : I) {n : ℕ} (x : Fin n → V) {m : V}
    (h : ∑ k, x k = (n : ℝ) • m) :
    ∑ k, S.coord i (x k) = n * S.coord i m := by
  unfold coord
  rw [Finset.sum_add_distrib,← map_sum,h,map_smul,smul_eq_mul,mul_add,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem centroid_coord (i : I) :
    S.coord i K.centroid = 1 / (d + 1 : ℝ) := by
  have h := S.coord_sum i S.v S.centroid_sum
  simp only [S.vertex,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Nat.cast_add,Nat.cast_one] at h
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans h.symm)

end SimplexFrame

/-! ## The simplex with its last coordinate suppressed -/

private def standardL (d : ℕ) : Fin (d+1) → ((Fin d → ℝ) →ₗ[ℝ] ℝ) :=
  Fin.cons (-(∑ i : Fin d, (LinearMap.proj (φ := fun _ : Fin d => ℝ) i : (Fin d → ℝ) →ₗ[ℝ] ℝ)))
    (fun i => LinearMap.proj (φ := fun _ : Fin d => ℝ) i)

private def standardB (d : ℕ) : Fin (d+1) → ℝ := Fin.cons 1 (fun _ => 0)

private def standardV (d : ℕ) : Fin (d+1) → (Fin d → ℝ) := Fin.cons 0 (fun i => Pi.single i 1)

def standardSimplexFrame (d : ℕ) : (simplex d).SimplexFrame where
  L := standardL d
  b := standardB d
  v := standardV d
  total := by
    intro x
    rw [Fin.sum_univ_succ]
    simp [standardL,standardB,LinearMap.sum_apply]
  atVertex := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [standardL,standardB,standardV,LinearMap.sum_apply,Pi.single_apply,eq_comm]
  region := by
    intro x
    change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1) ↔ _
    rw [Fin.forall_fin_succ]
    simp [standardL,standardB,LinearMap.sum_apply]
    grind
  sep := by
    intro x y h
    funext i
    simpa [standardL,standardB] using h i.succ

theorem simplex_uniform_cyclic (d : ℕ) :
    (simplex d).Balanced (d+1) (simplex d).uniform :=
  (standardSimplexFrame d).balanced
end ConvexMix.Body
