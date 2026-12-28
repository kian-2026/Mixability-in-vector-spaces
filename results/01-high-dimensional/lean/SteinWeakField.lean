import SteinKernel
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak L² fields over varying probability laws

An ultrafilter refining the tails chooses a simultaneous limit
of scalar pairings for every test and every coordinate. These pairings
define a bounded functional on the L² space of the limiting law.
-/

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology BoundedContinuousFunction
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Stein
namespace Field

def tails : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter
instance : tails.NeBot := by unfold tails; infer_instance

theorem tails_le : tails ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)

theorem bounded_limit {f : ℕ → ℝ} {a b : ℝ} (hf : ∀ i, f i ∈ Icc a b) :
    ∃ c ∈ Icc a b, Tendsto f tails (𝓝 c) := by
  obtain ⟨c,hc,hl⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (Ultrafilter.map f (Ultrafilter.of atTop))
    (show Icc a b ∈ Ultrafilter.map f (Ultrafilter.of atTop) from
      Ultrafilter.mem_map.mpr (show f ⁻¹' Icc a b ∈ tails from Eventually.of_forall hf))
  exact ⟨c,hc,hl⟩

variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : ℕ → ProbabilityMeasure X} {μ : Measure X} [IsProbabilityMeasure μ]
    {U : ℕ → X → ℝ} {u : X → ℝ}

def Weak (ν : ℕ → ProbabilityMeasure X) (μ : Measure X) (U : ℕ → X → ℝ) (u : X → ℝ) : Prop :=
  (∀ n, MemLp (U n) 2 (ν n : Measure X)) ∧ MemLp u 2 μ ∧
  ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, U n x * f x ∂(ν n : Measure X)) tails
    (𝓝 (∫ x, u x * f x ∂μ))

abbrev Converges (ν : ℕ → ProbabilityMeasure X) (μ : Measure X) [IsProbabilityMeasure μ] :=
  Tendsto ν atTop (𝓝 (⟨μ,inferInstance⟩ : ProbabilityMeasure X))

theorem Converges.test (h : Converges ν μ) (f : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(ν n : Measure X)) tails (𝓝 (∫ x, f x ∂μ)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f).mono_left tails_le

theorem test_mem (μ : Measure X) [IsFiniteMeasure μ] (f : X →ᵇ ℝ) : MemLp f 2 μ :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖ (Eventually.of_forall f.norm_coe_le_norm)

theorem pairing (z : Lp ℝ 2 μ) (f : X →ᵇ ℝ) :
    ⟪z,BoundedContinuousFunction.toLp 2 μ ℝ f⟫ = ∫ x, z x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f] with x hx
  rw [hx,Real.inner_apply,mul_comm]

omit [MetricSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem sq_norm (z : Lp ℝ 2 μ) :
    ‖z‖^2 = ∫ x, z x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem test_sq (μ : Measure X) [IsProbabilityMeasure μ] (f : X →ᵇ ℝ) :
    ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖^2 = ∫ x, f x ^ 2 ∂μ := by
  rw [sq_norm]
  exact integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f).mono
    fun _ hx => congrArg (· ^ 2) hx)

theorem pairing_sq (hu : MemLp u 2 μ) (f : X →ᵇ ℝ) :
    (∫ x, u x * f x ∂μ)^2 ≤ (∫ x, u x^2 ∂μ) * (∫ x, f x^2 ∂μ) := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (hu.toLp u) (BoundedContinuousFunction.toLp 2 μ ℝ f)) 2
  rw [sq_abs,pairing,mul_pow,sq_norm,test_sq] at h
  have he : (∫ x, hu.toLp u x * f x ∂μ) = ∫ x, u x * f x ∂μ :=
    integral_congr_ae (hu.coeFn_toLp.mono fun _ hx => congrArg (· * _) hx)
  have he' : (∫ x, (hu.toLp u x)^2 ∂μ) = ∫ x, u x ^ 2 ∂μ :=
    integral_congr_ae (hu.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)
  rwa [he,he'] at h

/-- Uniform boundedness of the energies supplies a simultaneous limit
for all scalar tests. The norm bound uses the actual limit of energies. -/
theorem exists_weak (hν : Converges ν μ)
    (hm : ∀ n, MemLp (U n) 2 (ν n : Measure X)) {C : ℝ}
    (hC : ∀ n, (∫ x, U n x ^ 2 ∂(ν n : Measure X)) ≤ C) :
    ∃ u : X → ℝ, Weak ν μ U u ∧ ∃ c : ℝ, (∫ x, u x ^ 2 ∂μ) ≤ c ∧
      Tendsto (fun n => ∫ x, U n x ^ 2 ∂(ν n : Measure X)) tails (𝓝 c) := by
  obtain ⟨c,hc,hlim⟩ := bounded_limit
    (f := fun n => ∫ x, U n x ^ 2 ∂(ν n : Measure X)) (a := 0)
    (fun n => ⟨integral_nonneg (fun x => sq_nonneg _),hC n⟩)
  have hpair (f : X →ᵇ ℝ) :
      ∃ r : ℝ, Tendsto (fun n => ∫ x, U n x * f x ∂(ν n : Measure X)) tails (𝓝 r) := by
    let B := Real.sqrt (C * ‖f‖^2)
    refine (bounded_limit (a := -B) (b := B) (f := fun n => ∫ x, U n x * f x ∂(ν n : Measure X))
      ?_).imp fun _ h => h.2
    intro n
    apply abs_le.mp
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine (pairing_sq (hm n) f).trans (mul_le_mul (hC n) ?_ (integral_nonneg
      (fun _ => sq_nonneg _)) (hc.1.trans hc.2))
    have hb : (∫ x, f x ^ 2 ∂(ν n : Measure X)) ≤ ∫ _ : X, ‖f‖^2 ∂(ν n : Measure X) := by
      refine integral_mono (test_mem _ f).integrable_sq (integrable_const _) ?_
      intro x
      exact sq_le_sq.mpr ((f.norm_coe_le_norm x).trans (le_abs_self _))
    simpa only [integral_const,probReal_univ,one_smul] using hb
  choose b hb using hpair
  let B : (X →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := b
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hb (f+g))
        refine ((hb f).add (hb g)).congr' (Eventually.of_forall fun n => ?_)
        simp only [BoundedContinuousFunction.add_apply,mul_add]
        exact (integral_add ((hm n).integrable_mul (test_mem _ f))
          ((hm n).integrable_mul (test_mem _ g))).symm
      map_smul' := by
        intro a f
        rw [RingHom.id_apply,smul_eq_mul]
        apply tendsto_nhds_unique (hb (a • f))
        refine ((hb f).const_mul a).congr' (Eventually.of_forall fun n => ?_)
        rw [← integral_const_mul]
        simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,mul_left_comm] }
  let A : (X →ᵇ ℝ) →ₗ[ℝ] Lp ℝ 2 μ := (BoundedContinuousFunction.toLp 2 μ ℝ).toLinearMap
  have bound : ∀ f, (B f)^2 ≤ c * ‖A f‖^2 := by
    intro f
    change (b f)^2 ≤ c * ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖^2
    rw [test_sq]
    have ht : Tendsto (fun n => ∫ x, f x ^ 2 ∂(ν n : Measure X)) tails
        (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
      simpa only [sq,BoundedContinuousFunction.mul_apply] using hν.test (f*f)
    exact le_of_tendsto_of_tendsto' ((hb f).pow 2) (hlim.mul ht)
      (fun n => pairing_sq (hm n) f)
  obtain ⟨z,hz,he⟩ := represent A B hc.1 bound
  refine ⟨z,⟨hm,Lp.memLp z,?_⟩,c,by rwa [← sq_norm],hlim⟩
  intro f
  have hf : (∫ x, z x * f x ∂μ) = b f := (pairing z f).symm.trans (he f)
  rw [hf]
  exact hb f

variable {V : ℕ → X → ℝ} {v : X → ℝ}

omit [BorelSpace X] [IsProbabilityMeasure μ] in
theorem Weak.const_mul (h : Weak ν μ U u) (a : ℝ) :
    Weak ν μ (fun n x => a * U n x) (fun x => a * u x) := by
  refine ⟨fun n => (h.1 n).const_mul a,h.2.1.const_mul a,?_⟩
  intro f
  simp_rw [mul_assoc,integral_const_mul]
  exact (h.2.2 f).const_mul a

theorem weak_sum {ι : Type} [Fintype ι] {A : ι → ℕ → X → ℝ} {a : ι → X → ℝ}
    (h : ∀ i, Weak ν μ (A i) (a i)) :
    Weak ν μ (fun n x => ∑ i, A i n x) (fun x => ∑ i, a i x) := by
  refine ⟨fun n => memLp_finsetSum _ (fun i _ => (h i).1 n),
    memLp_finsetSum _ (fun i _ => (h i).2.1),?_⟩
  intro f
  have hi (n : ℕ) (i : ι) :
      Integrable (fun x => A i n x * f x) (ν n : Measure X) :=
    ((h i).1 n).integrable_mul (test_mem _ f)
  have hj (i : ι) : Integrable (fun x => a i x * f x) μ :=
    (h i).2.1.integrable_mul (test_mem _ f)
  simp_rw [Finset.sum_mul,integral_finsetSum _ (fun i _ => hi _ i),
    integral_finsetSum _ (fun i _ => hj i)]
  exact tendsto_finsetSum _ (fun i _ => (h i).2.2 f)

theorem Weak.unique [μ.WeaklyRegular] (hu : Weak ν μ U u) (hv : Weak ν μ V v)
    (he : ∀ n, U n =ᵐ[(ν n : Measure X)] V n) : u =ᵐ[μ] v := by
  let p := hu.2.1.toLp u
  let q := hv.2.1.toLp v
  have hae : (p : X → ℝ) =ᵐ[μ] u := hu.2.1.coeFn_toLp
  have hbe : (q : X → ℝ) =ᵐ[μ] v := hv.2.1.coeFn_toLp
  have hpq : (fun z : Lp ℝ 2 μ => ⟪p,z⟫) = fun z => ⟪q,z⟫ := by
    apply (BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := 2) (by norm_num)).equalizer
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    funext f
    simp only [Function.comp_apply,id_eq,pairing]
    have ht : Tendsto (fun n => ∫ x, V n x * f x ∂(ν n : Measure X)) tails
        (𝓝 (∫ x, p x * f x ∂μ)) := by
      rw [integral_congr_ae (hae.mono fun _ hx => congrArg (· * _) hx)]
      exact (hu.2.2 f).congr' (Eventually.of_forall fun n =>
        integral_congr_ae ((he n).mono fun _ hx => congrArg (· * _) hx))
    rw [integral_congr_ae (hbe.mono fun _ hx => congrArg (· * _) hx)]
    exact tendsto_nhds_unique ht (hv.2.2 f)
  have hpqe : p = q := by
    have ht := congrFun hpq (p - q)
    have hz : ⟪p-q,p-q⟫ = 0 := by rw [inner_sub_left]; exact sub_eq_zero.mpr ht
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [hpqe] at hae
  exact hae.symm.trans hbe

theorem Weak.energy [μ.WeaklyRegular] (hν : Converges ν μ)
    (h : Weak ν μ U u) {C : ℝ}
    (hC : ∀ n, (∫ x, U n x ^ 2 ∂(ν n : Measure X)) ≤ C) :
    ∃ c : ℝ, (∫ x, u x ^ 2 ∂μ) ≤ c ∧
      Tendsto (fun n => ∫ x, U n x ^ 2 ∂(ν n : Measure X)) tails (𝓝 c) := by
  obtain ⟨w,hw,c,hc,hlim⟩ := exists_weak hν h.1 hC
  have he := h.unique hw (fun _ => EventuallyEq.rfl)
  refine ⟨c,?_,hlim⟩
  rw [integral_congr_ae (he.mono fun _ hx => congrArg (· ^ 2) hx)]
  exact hc

/-- Lower semicontinuity of a finite sum of energies with a shared
budget. No convergence of the underlying fields in norm is required. -/
theorem sum_energy [μ.WeaklyRegular] {ι : Type} [Fintype ι]
    {A : ι → ℕ → X → ℝ} {a : ι → X → ℝ} {C : ℝ}
    (hν : Converges ν μ) (h : ∀ i, Weak ν μ (A i) (a i))
    (hC : ∀ n, (∑ i, ∫ x, A i n x ^ 2 ∂(ν n : Measure X)) ≤ C) :
    (∑ i, ∫ x, a i x ^ 2 ∂μ) ≤ C := by
  have hi (i : ι) (n : ℕ) : (∫ x, A i n x ^ 2 ∂(ν n : Measure X)) ≤ C :=
    (Finset.single_le_sum (f := fun j => ∫ x, A j n x ^ 2 ∂(ν n : Measure X))
      (fun j _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ i)).trans (hC n)
  choose c hc ht using fun i => (h i).energy hν (hi i)
  exact (Finset.sum_le_sum fun i _ => hc i).trans
    (le_of_tendsto (tendsto_finsetSum _ fun i _ => ht i) (Eventually.of_forall hC))

end Field
end ConvexMix.Stein
