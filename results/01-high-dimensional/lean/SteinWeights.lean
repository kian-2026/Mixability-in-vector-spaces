import SteinSwap

/-! Testing the two row fields against the interpolating law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
variable {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ
local notation "γ" => stdGaussian E
local notation "W" => (Fin n → E) × E

def AG (U : E → M) (i : Fin n) (p : W) := Matrix.toEuclideanLin (U (p.1 i)) p.2
def BX (U : E → M) (i j : Fin n) (p : W) := Matrix.toEuclideanLin (U (p.1 i)) (p.1 j)
def CG (U : E → M) (i j : Fin n) (p : W) :=
  Matrix.toEuclideanLin (U (p.1 i) * U (p.1 j)) p.2

def Pieces (μ : Measure E) (U : E → M) (n : ℕ) : Prop :=
  (∀ i : Fin n, MemLp (AG U i) 2 (samples μ n)) ∧
  (∀ i j : Fin n, i ≠ j → MemLp (BX U i j) 2 (samples μ n)) ∧
  (∀ i j : Fin n, i ≠ j → MemLp (CG U i j) 2 (samples μ n))

def wt (s : ℝ) (f : E → ℝ) (b : E) (V : W → E) (p : W) :=
  ⟪V p,b⟫ * testWeight s f p

theorem wt_int {s : ℝ} {f : E → ℝ} (hf : BoundedTest f) (b : E)
    {V : W → E} (hv : MemLp V 2 (samples μ n)) :
    Integrable (wt s f b V) (samples μ n) := by
  obtain ⟨B,hB⟩ := hf.2
  have hc : Continuous (testWeight (n := n) s f) := by
    have hd : Continuous (dataPair (n := n) (d := d)) :=
      (sum_cont.comp continuous_fst).prodMk continuous_snd
    exact hf.1.continuous.comp ((show Continuous (path (d := d) s) by unfold path; fun_prop).comp hd)
  exact ((hv.integrable (by norm_num)).inner_const (𝕜 := ℝ) b).mul_bdd
    hc.aestronglyMeasurable (Eventually.of_forall fun _ => (hB _).1)

theorem exchange_one {U : E → M} (hT : MatrixIBP μ (fun x => U x + 1))
    (hm : MemLp id 2 μ) (hu : Pieces μ U n) {f : E → ℝ} (hf : BoundedTest f)
    (s : ℝ) (b : E) (j : Fin n) :
    s * (∫ p, wt s f b (fun z => z.1 j) p ∂samples μ n) =
    (scale s * (Real.sqrt n)⁻¹) *
      ((∫ p, wt s f b (AG U j) p ∂samples μ n) +
       (∫ p, wt s f b Prod.snd p ∂samples μ n)) := by
  have hx : MemLp (fun p : W => p.1 j) 2 (samples μ n) := (mem_slot hm j).comp_fst γ
  have hg : MemLp (Prod.snd : W → E) 2 (samples μ n) := gauss_mem.comp_snd _
  have he (p : W) : ⟪Matrix.toEuclideanLin (U (p.1 j)+1) p.2,b⟫ * testWeight s f p =
      wt s f b (AG U j) p + wt s f b Prod.snd p := by
    simp only [wt,AG,map_add,LinearMap.add_apply,Matrix.toEuclideanLin,
      Matrix.toLpLin_one,LinearMap.id_apply,inner_add_left,add_mul]
  have hi := wt_int (s := s) hf b (hu.1 j)
  have hg' := wt_int (s := s) hf b hg
  rw [← integral_add hi hg']
  have h2 : Integrable (fun p => ⟪Matrix.toEuclideanLin (U (p.1 j)+1) p.2,b⟫ *
      testWeight s f p) (samples μ n) := by
    simp_rw [he]
    exact hi.add hg'
  have h := swap_slot hT hm hf s j (fun _ => b) (fun _ _ _ => rfl) (wt_int hf b hx) h2
  simp_rw [he] at h
  exact h

theorem exchange_pair {U : E → M} (hT : MatrixIBP μ (fun x => U x + 1))
    (hm : MemLp id 2 μ) (hu : Pieces μ U n) {f : E → ℝ} (hf : BoundedTest f)
    (s : ℝ) (b : E) (i j : Fin n) (hij : i ≠ j) :
    s * (∫ p, wt s f b (BX U i j) p ∂samples μ n) =
    (scale s * (Real.sqrt n)⁻¹) *
      ((∫ p, wt s f b (CG U i j) p ∂samples μ n) +
       (∫ p, wt s f b (AG U i) p ∂samples μ n)) := by
  let a := fun x : Fin n → E => LinearMap.adjoint (Matrix.toEuclideanLin (U (x i))) b
  have hfree : ∀ x y, (∀ k, k ≠ j → x k = y k) → a x = a y := by
    intro x y h
    unfold a
    rw [h i hij]
  have hx (p : W) : ⟪p.1 j,a p.1⟫ * testWeight s f p = wt s f b (BX U i j) p := by
    unfold wt BX a
    rw [LinearMap.adjoint_inner_right]
  have he (p : W) : ⟪Matrix.toEuclideanLin (U (p.1 j)+1) p.2,a p.1⟫ * testWeight s f p =
      wt s f b (CG U i j) p + wt s f b (AG U i) p := by
    unfold a
    rw [LinearMap.adjoint_inner_right]
    simp only [wt,CG,AG,map_add,LinearMap.add_apply,Matrix.toEuclideanLin,
      Matrix.toLpLin_one,LinearMap.id_apply,inner_add_left,add_mul,Matrix.toLpLin_mul 2 2 2,
      LinearMap.comp_apply]
  have hi := wt_int (s := s) hf b (hu.2.2 i j hij)
  have hg := wt_int (s := s) hf b (hu.1 i)
  rw [← integral_add hi hg]
  have h := swap_slot hT hm hf s j a hfree
    (by simp_rw [hx]; exact wt_int hf b (hu.2.1 i j hij))
    (by simp_rw [he]; exact hi.add hg)
  simp_rw [hx,he] at h
  exact h

end ConvexMix.Stein
