import SteinWeakField
import SteinTrace

/-!
# Matrix-valued weak limits and the positive trace form

Each coordinate is represented in the same limiting L² space. Factoring
a positive test through its square root writes the trace form as a sum
of squared linear combinations of the entries. Weak lower semicontinuity
therefore retains the full family of trace estimates simultaneously.
-/

open MeasureTheory Filter Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Stein.Field

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → ProbabilityMeasure X} {μ : Measure X} [IsProbabilityMeasure μ]
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "I" => Fin d × Fin d

def Entries (ν : ℕ → ProbabilityMeasure X) (μ : Measure X)
    (T : ℕ → X → M) (U : X → M) : Prop :=
  ∀ i j, Weak ν μ (fun n x => T n x i j) (fun x => U x i j)

omit [MetricSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem entry_mem {U : X → M} (hU : MemLp U 2 μ) (i j : Fin d) :
    MemLp (fun x => U x i j) 2 μ :=
  hU.continuousLinearMap_comp (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

variable {T : ℕ → X → Matrix (Fin d) (Fin d) ℝ} {U : X → Matrix (Fin d) (Fin d) ℝ}

omit [BorelSpace X] [IsProbabilityMeasure μ] in
theorem Entries.mem (h : Entries ν μ T U) : MemLp U 2 μ := by
  let L : (Fin d → Fin d → ℝ) →ₗ[ℝ] M :=
    { toFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : MemLp (fun x => fun i j => U x i j) 2 μ :=
    memLp_pi_iff.mpr (fun i => memLp_pi_iff.mpr (fun j => (h i j).2.1))
  exact he.continuousLinearMap_comp L.toContinuousLinearMap

theorem Entries.symm [μ.WeaklyRegular] (h : Entries ν μ T U)
    (hs : ∀ n, ∀ᵐ x ∂(ν n : Measure X), (T n x).IsHermitian) :
    ∀ᵐ x ∂μ, (U x).IsHermitian := by
  have he (i j : Fin d) : ∀ᵐ x ∂μ, U x j i = U x i j := by
    apply (h j i).unique (h i j)
    intro n
    filter_upwards [hs n] with x hx
    exact congrArg (fun A : M => A i j) (isHermitian_iff_isSymm.mp hx).eq
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (he i))] with x hx
  exact isHermitian_iff_isSymm.mpr (Matrix.ext hx)

theorem Entries.congruent (h : Entries ν μ T U) (B : M) :
    Entries ν μ (fun n x => B * T n x * B) (fun x => B * U x * B) := by
  intro i j
  have hw (k : Fin d) :
      Weak ν μ (fun n x => (B * T n x) i k) (fun x => (B * U x) i k) := by
    simp only [Matrix.mul_apply]
    exact weak_sum (fun l => (h l k).const_mul (B i l))
  simp only [Matrix.mul_apply]
  simpa only [Matrix.mul_apply,mul_comm (B _ j)] using
    weak_sum (fun k => (hw k).const_mul (B k j))

private theorem trace_entries (A : M) (ha : A.IsHermitian) :
    trace (A^2) = ∑ p : I, (A p.1 p.2)^2 := by
  rw [show A^2 = A * Aᴴ by rw [ha.eq,sq], Fintype.sum_prod_type]
  simp [Matrix.trace,Matrix.mul_apply,sq]

omit [MetricSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
private theorem trace_energy {V : X → M} (hm : MemLp V 2 μ)
    (hs : ∀ᵐ x ∂μ, (V x).IsHermitian) :
    (∫ x, trace (V x ^ 2) ∂μ) = ∑ p : I, ∫ x, (V x p.1 p.2)^2 ∂μ := by
  have he : ∀ᵐ x ∂μ, trace (V x ^ 2) = ∑ p : I, (V x p.1 p.2)^2 :=
    hs.mono fun x hx => trace_entries _ hx
  rw [integral_congr_ae he,integral_finsetSum _ (fun p _ => (entry_mem hm p.1 p.2).integrable_sq)]

private theorem trace_congruent {B H A : M} (hb : B * B = H) :
    trace (H * A * H * A) = trace ((B * A * B)^2) := by
  rw [sq,← hb]
  simp only [mul_assoc]
  exact trace_mul_comm _ _ |>.trans (by simp only [mul_assoc])

theorem Entries.transfer [μ.WeaklyRegular] (hν : Converges ν μ)
    (h : Entries ν μ T U)
    (hs : ∀ n, ∀ᵐ x ∂(ν n : Measure X), (T n x).IsHermitian)
    {H : M} (hH : H.PosSemidef) {C : ℝ}
    (ht : ∀ n, (∫ x, trace (H * T n x * H * T n x) ∂(ν n : Measure X)) ≤ C) :
    (∫ x, trace (H * U x * H * U x) ∂μ) ≤ C := by
  let B := CFC.sqrt H
  have hb : B * B = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have bh : Bᴴ = B := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have ha (A : M) (hA : A.IsHermitian) : (B * A * B).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,bh,hA.eq,mul_assoc]
  have w := h.congruent B
  have he (n : ℕ) : MemLp (fun x => B * T n x * B) 2 (ν n : Measure X) := by
    let L : (Fin d → Fin d → ℝ) →ₗ[ℝ] M :=
      { toFun := Matrix.of
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hm : MemLp (fun x => fun i j => (B * T n x * B) i j) 2 (ν n : Measure X) :=
      memLp_pi_iff.mpr (fun i => memLp_pi_iff.mpr (fun j => (w i j).1 n))
    exact hm.continuousLinearMap_comp L.toContinuousLinearMap
  simp_rw [trace_congruent hb]
  rw [trace_energy w.mem ((h.symm hs).mono fun x hx => ha _ hx)]
  apply sum_energy hν (fun p : I => w p.1 p.2)
  intro n
  have htn := ht n
  simp_rw [trace_congruent hb] at htn
  rw [trace_energy (he n) ((hs n).mono fun x hx => ha _ hx)] at htn
  exact htn

theorem exists_matrix (hν : Converges ν μ)
    (hm : ∀ n, MemLp (T n) 2 (ν n : Measure X))
    (hs : ∀ n, ∀ᵐ x ∂(ν n : Measure X), (T n x).IsHermitian)
    {C : ℝ} (ht : ∀ n, (∫ x, trace (T n x ^ 2) ∂(ν n : Measure X)) ≤ C) :
    ∃ U : X → M, Entries ν μ T U := by
  have hc (i j : Fin d) (n : ℕ) : (∫ x, (T n x i j)^2 ∂(ν n : Measure X)) ≤ C := by
    have e := ht n
    rw [trace_energy (hm n) (hs n)] at e
    exact (Finset.single_le_sum (f := fun p : I => ∫ x, (T n x p.1 p.2)^2 ∂(ν n : Measure X))
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ (i,j))).trans e
  choose a ha using fun i j => exists_weak hν
    (fun n => entry_mem (hm n) i j) (hc i j)
  exact ⟨fun x => Matrix.of fun i j => a i j x,fun i j => (ha i j).1⟩

end ConvexMix.Stein.Field
