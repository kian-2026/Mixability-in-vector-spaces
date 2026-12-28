import SteinWeights

/-! Sum the two conditional exchange formulas. -/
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

theorem first_algebra (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (x a g : ℝ) (h : s*x = scale s*(Real.sqrt n)⁻¹*(a+n*g)) :
    g-(s/scale s*(Real.sqrt n)⁻¹)*x = -((n:ℝ)⁻¹*a) := by
  have hp := scale_pos hs
  have hr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh := Real.sq_sqrt hr.le
  field_simp at h ⊢
  linarith only [congrArg (fun t => t*Real.sqrt n) h, congrArg (fun t => s*x*t) hh]

theorem second_algebra (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (x a g : ℝ) (h : s*x = scale s*(Real.sqrt n)⁻¹*(g+(n-1:ℝ)*a)) :
    s/(scale s*Real.sqrt n*(n-1))*x - 1/((n:ℝ)*(n-1))*g = (n:ℝ)⁻¹*a := by
  have hp := scale_pos hs
  have hr : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hz : 0 < (n:ℝ)-1 := by linarith
  have hn' : 0 < (n:ℝ) := by linarith
  have hh := Real.sq_sqrt hn'.le
  field_simp at h ⊢
  linarith only [congrArg (fun t => t*Real.sqrt n) h, congrArg (fun t => s*x*t) hh]

theorem match_one {U : E → M} (hT : MatrixIBP μ (fun x => U x + 1))
    (hm : MemLp id 2 μ) (hu : Pieces μ U n) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (b : E) {f : E → ℝ} (hf : BoundedTest f) :
    (∫ p, ⟪tangent s (dataPair p),b⟫ * f (path s (dataPair p)) ∂samples μ n) =
      ∫ p, (-⟪R1 U p,b⟫) * f (path s (dataPair p)) ∂samples μ n := by
  let X (j : Fin n) := wt s f b (fun z => z.1 j)
  let G := wt (n := n) s f b Prod.snd
  let A (j : Fin n) := wt s f b (AG U j)
  let z := s / scale s * (Real.sqrt n)⁻¹
  have hL (p : W) : ⟪tangent s (dataPair p),b⟫ * f (path s (dataPair p)) =
      G p - z * ∑ j, X j p := by
    unfold G X wt testWeight tangent dataPair normalizedSum z
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,sum_inner,← Finset.sum_mul]
    ring
  have hR (p : W) : (-⟪R1 U p,b⟫) * f (path s (dataPair p)) =
      -((n:ℝ)⁻¹ * ∑ j, A j p) := by
    unfold A wt testWeight AG R1
    rw [real_inner_smul_left,sum_inner,← Finset.sum_mul]
    ring
  have hx (j : Fin n) : Integrable (X j) (samples μ n) :=
    wt_int hf b ((mem_slot hm j).comp_fst γ)
  have ha (j : Fin n) : Integrable (A j) (samples μ n) := wt_int hf b (hu.1 j)
  have hg : Integrable G (samples μ n) := wt_int hf b (gauss_mem.comp_snd _)
  simp_rw [hL,hR]
  rw [integral_sub hg ((integrable_finsetSum _ (fun j _ => hx j)).const_mul _),
    integral_const_mul,integral_finsetSum _ (fun j _ => hx j),integral_neg,
    integral_const_mul,integral_finsetSum _ (fun j _ => ha j)]
  apply first_algebra hn hs
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => exchange_one hT hm hu hf s b j)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

theorem match_two {U : E → M} (hT : MatrixIBP μ (fun x => U x + 1))
    (hm : MemLp id 2 μ) (hu : Pieces μ U n) (hn : 2 ≤ n) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (b : E) {f : E → ℝ} (hf : BoundedTest f) :
    (∫ p, ⟪tangent s (dataPair p),b⟫ * f (path s (dataPair p)) ∂samples μ n) =
      ∫ p, (-⟪R2 U s p,b⟫) * f (path s (dataPair p)) ∂samples μ n := by
  rw [match_one hT hm hu hn hs b hf]
  let A (i : Fin n) := wt s f b (AG U i)
  let B (i j : Fin n) := wt s f b (BX U i j)
  let C (i j : Fin n) := wt s f b (CG U i j)
  let S (D : Fin n → Fin n → W → ℝ) (p : W) := ∑ i, ∑ j ∈ Finset.univ.erase i, D i j p
  let u := s/(scale s * Real.sqrt n * (n-1))
  let v := 1/((n:ℝ)*(n-1))
  have hL (p : W) : (-⟪R1 U p,b⟫) * f (path s (dataPair p)) =
      -((n:ℝ)⁻¹ * ∑ j, A j p) := by
    unfold A wt testWeight AG R1
    rw [real_inner_smul_left,sum_inner,← Finset.sum_mul]
    ring
  have hR (p : W) : (-⟪R2 U s p,b⟫) * f (path s (dataPair p)) =
      -(u*S B p - v*S C p) := by
    unfold B C S wt testWeight BX CG R2 u v
    simp only [inner_sub_left,real_inner_smul_left,sum_inner,← Finset.sum_mul]
    ring
  have hi (D : Fin n → Fin n → W → ℝ) (hd : ∀ i j, i ≠ j → Integrable (D i j) (samples μ n)) :
      Integrable (S D) (samples μ n) ∧
      (∫ p, S D p ∂samples μ n) = ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ p, D i j p ∂samples μ n := by
    have h i := integrable_finsetSum (Finset.univ.erase i)
      (fun j hj => hd i j (Finset.ne_of_mem_erase hj).symm)
    refine ⟨integrable_finsetSum _ (fun i _ => h i),?_⟩
    unfold S
    rw [integral_finsetSum _ (fun i _ => h i)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _
      (fun j hj => hd i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨hb,eb⟩ := hi B fun i j hij => wt_int hf b (hu.2.1 i j hij)
  obtain ⟨hc,ec⟩ := hi C fun i j hij => wt_int hf b (hu.2.2 i j hij)
  have ha (j : Fin n) : Integrable (A j) (samples μ n) := wt_int hf b (hu.1 j)
  simp_rw [hL,hR]
  rw [integral_neg,integral_neg,integral_const_mul,integral_finsetSum _ (fun j _ => ha j),
    integral_sub (hb.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul,eb,ec]
  apply congrArg Neg.neg
  symm
  apply second_algebra hn hs
  rw [Finset.mul_sum,Finset.mul_sum (a := (n:ℝ)-1),← Finset.sum_add_distrib,
    Finset.mul_sum (a := scale s * (Real.sqrt n)⁻¹)]
  apply Finset.sum_congr rfl
  intro i _
  have he : ((Finset.univ.erase i).card:ℝ) = n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega),Nat.cast_one]
  rw [← he,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib,
      Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => exchange_pair hT hm hu hf s b i j
    (Finset.ne_of_mem_erase hj).symm
end ConvexMix.Stein
