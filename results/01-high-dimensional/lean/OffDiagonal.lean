import SteinProduct
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group

/-!
# Off-diagonal second moment of a canonical kernel

On expanding the squared norm, a coordinate appearing only once forces
the corresponding integral to vanish. Each ordered pair leaves only its
own term and the reversed term. No symmetry of the kernel is needed.
-/

namespace OffDiagonal

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : X → X → E} {k : ℕ}

abbrev row (μ : Measure X) (k : ℕ) := Measure.pi (fun _ : Fin k => μ)

theorem pair_preserving {i j : Fin k} (hne : i ≠ j) :
    MeasurePreserving (fun x : Fin k → X => (x i,x j)) (row μ k) (μ.prod μ) := by
  have hi := measurePreserving_eval (fun _ : Fin k => μ) i
  have hj := measurePreserving_eval (fun _ : Fin k => μ) j
  have hind : iIndepFun (fun t : Fin k => Function.eval (β := fun _ => X) t) (row μ k) :=
    iIndepFun_pi (μ := fun _ : Fin k => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨hi.measurable.prodMk hj.measurable,?_⟩
  exact (IndepFun.map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable (hind.indepFun hne)).trans
      (congrArg₂ Measure.prod hi.map_eq hj.map_eq)

private theorem inner_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g h : Ω → E} (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    Integrable (fun x => ⟪g x,h x⟫) P := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp _) (hh.toLp _)).congr
  filter_upwards [hg.coeFn_toLp,hh.coeFn_toLp] with x hx hy
  rw [hx,hy]

omit [InnerProductSpace ℝ E] in
theorem pair_mem (hf : MemLp (Function.uncurry f) 2 (μ.prod μ))
    {i j : Fin k} (hne : i ≠ j) :
    MemLp (fun x : Fin k → X => f (x i) (x j)) 2 (row μ k) :=
  hf.comp_measurePreserving (pair_preserving hne)

omit [InnerProductSpace ℝ E] in
theorem pair_second (hf : MemLp (Function.uncurry f) 2 (μ.prod μ))
    {i j : Fin k} (hne : i ≠ j) :
    (∫ x, ‖f (x i) (x j)‖^2 ∂row μ k) = ∫ z, ‖f z.1 z.2‖^2 ∂μ.prod μ := by
  have he := pair_preserving (μ := μ) hne
  rw [← he.map_eq,integral_map he.measurable.aemeasurable]
  · rw [he.map_eq]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable |>.mp hf).aestronglyMeasurable

private theorem slot (i : Fin (k+1)) {g : (Fin (k+1) → X) → ℝ}
    (hg : Integrable g (row μ (k+1))) :
    (∫ x, g x ∂row μ (k+1)) =
      ∫ y, ∫ z, g (i.insertNth (α := fun _ => X) z y) ∂μ ∂row μ k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) i
  have He : MeasurePreserving e.symm (μ.prod (row μ k)) (row μ (k+1)) :=
    MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (fun _ => μ) i)
  rw [← He.integral_comp' g]
  exact integral_prod_symm (g ∘ e.symm) (He.integrable_comp_of_integrable hg)

variable [CompleteSpace E]

private theorem isolate {g : X → X → E}
    (hc : ∀ᵐ y ∂μ, Integrable (fun x => f x y) μ ∧ (∫ x, f x y ∂μ) = 0)
    {i j r s : Fin k} (hij : j ≠ i) (hr : r ≠ i) (hs : s ≠ i)
    (hi : Integrable (fun x => ⟪f (x i) (x j),g (x r) (x s)⟫) (row μ k)) :
    (∫ x, ⟪f (x i) (x j),g (x r) (x s)⟫ ∂row μ k) = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hij
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hr
    obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq hs
    rw [slot i hi]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    apply integral_eq_zero_of_ae
    filter_upwards [(measurePreserving_eval (fun _ : Fin n => μ) a).quasiMeasurePreserving.ae hc]
      with y hy
    change Integrable (fun x => f x (y a)) μ ∧ (∫ x, f x (y a) ∂μ) = 0 at hy
    simp_rw [real_inner_comm (g (y b) (y c)),integral_inner hy.1,hy.2,inner_zero_right]
    rfl

omit [CompleteSpace E] in
private theorem cross_bound {D : ℝ} (hf : MemLp (Function.uncurry f) 2 (μ.prod μ))
    (hd : (∫ z, ‖f z.1 z.2‖^2 ∂μ.prod μ) ≤ D)
    {i j r s : Fin k} (hij : i ≠ j) (hrs : r ≠ s) :
    (∫ x, ⟪f (x i) (x j),f (x r) (x s)⟫ ∂row μ k) ≤ D := by
  have ha := pair_mem hf hij
  have hb := pair_mem hf hrs
  have h1 := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have h2 := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hle := integral_mono ((inner_int ha hb).const_mul 2) (h1.add h2) (fun x => by
    change 2 * ⟪f (x i) (x j),f (x r) (x s)⟫ ≤ ‖f (x i) (x j)‖^2 + ‖f (x r) (x s)‖^2
    linarith [norm_sub_sq_real (f (x i) (x j)) (f (x r) (x s)),
      sq_nonneg ‖f (x i) (x j)-f (x r) (x s)‖])
  rw [integral_const_mul,integral_add' h1 h2,pair_second hf hij,pair_second hf hrs] at hle
  linarith

private theorem term_bound {D : ℝ} (hf : MemLp (Function.uncurry f) 2 (μ.prod μ))
    (hl : ∀ᵐ y ∂μ, (∫ x, f x y ∂μ) = 0) (hr : ∀ᵐ x ∂μ, (∫ y, f x y ∂μ) = 0)
    (hd : (∫ z, ‖f z.1 z.2‖^2 ∂μ.prod μ) ≤ D)
    {i j r s : Fin k} (hij : i ≠ j) (hrs : r ≠ s) :
    (∫ x, ⟪f (x i) (x j),f (x r) (x s)⟫ ∂row μ k) ≤
      (if r = i then (if s = j then D else 0) else 0) +
      (if r = j then (if s = i then D else 0) else 0) := by
  have hint := inner_int (pair_mem hf hij) (pair_mem hf hrs)
  have hFi := hf.integrable (by norm_num)
  have hL : ∀ᵐ y ∂μ, Integrable (fun x => f x y) μ ∧ (∫ x, f x y ∂μ) = 0 :=
    hFi.prod_left_ae.and hl
  have hR : ∀ᵐ x ∂μ, Integrable (fun y => f x y) μ ∧ (∫ y, f x y ∂μ) = 0 :=
    hFi.prod_right_ae.and hr
  by_cases hri : r = i
  · by_cases hsj : s = j
    · simp [hri,hsj,hij]
      exact (pair_second hf hij).le.trans hd
    · have he := isolate (f := fun y x => f x y) (g := f) hR hij
        (show r ≠ j by rw [hri]; exact hij) hsj hint
      rw [he]
      simp [hri,hij,hsj]
  · by_cases hsi : s = i
    · by_cases hrj : r = j
      · simp [hrj,hsi,hij.symm]
        exact cross_bound hf hd hij hij.symm
      · have he := isolate (f := fun y x => f x y) (g := f) hR hij hrj
          (show s ≠ j by rw [hsi]; exact hij) hint
        simp [he,hri,hrj]
    · have he := isolate (f := f) (g := f) hL hij.symm hri hsi hint
      simp [he,hri,hsi]

omit [CompleteSpace E] in
private theorem mask_sum {i j : Fin k} (hij : i ≠ j) (D : ℝ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      if r = i then (if s = j then D else 0) else 0) = D := by
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [Finset.sum_ite_eq']
  simp [hij.symm]

end OffDiagonal

open OffDiagonal

/-- The ordered off-diagonal sum of a square-integrable, separately centered
kernel. The same bound applies for zero and one samples, where the sum is empty. -/
theorem off_diagonal_sq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : X → X → E} {D : ℝ}
    (hf : MemLp (Function.uncurry f) 2 (μ.prod μ))
    (hl : ∀ᵐ y ∂μ, (∫ x, f x y ∂μ) = 0) (hr : ∀ᵐ x ∂μ, (∫ y, f x y ∂μ) = 0)
    (hd : (∫ z, ‖f z.1 z.2‖^2 ∂μ.prod μ) ≤ D) (k : ℕ) :
    (∫ x, ‖∑ i, ∑ j ∈ Finset.univ.erase i, f (x i) (x j)‖^2
       ∂Measure.pi (fun _ : Fin k => μ)) ≤ 2*(k:ℝ)*(k-1)*D := by
  have hi (i : Fin k) (j : Fin k) (hj : j ∈ Finset.univ.erase i)
      (r : Fin k) (s : Fin k) (hs : s ∈ Finset.univ.erase r) :
      Integrable (fun x => ⟪f (x i) (x j),f (x r) (x s)⟫) (row μ k) :=
    inner_int (pair_mem hf (Finset.mem_erase.mp hj).1.symm)
      (pair_mem hf (Finset.mem_erase.mp hs).1.symm)
  have cost (i j : Fin k) (hj : j ∈ Finset.univ.erase i) :
      (∫ x, ∑ r, ∑ s ∈ Finset.univ.erase r,
        ⟪f (x i) (x j),f (x r) (x s)⟫ ∂row μ k) ≤ D+D := by
    have hij := (Finset.mem_erase.mp hj).1.symm
    rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ (hi i j hj r))]
    conv_rhs =>
      lhs; rw [← mask_sum hij D]
    conv_rhs =>
      rhs; rw [← mask_sum hij.symm D]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    rw [integral_finsetSum _ (hi i j hj r),← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s hs =>
      term_bound hf hl hr hd hij (Finset.mem_erase.mp hs).1.symm
  have hsum : (∑ i : Fin k, ∑ _ ∈ Finset.univ.erase i, (D+D)) = 2*(k:ℝ)*(k-1)*D := by
    cases k with
    | zero => simp
    | succ n =>
      simp [Finset.card_erase_of_mem]
      ring
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j hj =>
        integrable_finsetSum _ fun r _ => integrable_finsetSum _ (hi i j hj r)),← hsum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ (hi i j hj r))]
  exact Finset.sum_le_sum (cost i)


section IndependentParameter

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X} {γ : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] [NormedAddCommGroup E]
    {f g : Z → X → X → E} {a : Z → X → E} {D : ℝ}

private theorem slices {T : Type*} [MeasurableSpace T] {σ : Measure T}
    [IsProbabilityMeasure σ] {b : T × Z → E} (hb : MemLp b 2 (σ.prod γ)) :
    ∀ᵐ z ∂γ, MemLp (fun x => b (x,z)) 2 σ := by
  have hi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  filter_upwards [hb.aestronglyMeasurable.prodMk_right,hi.prod_left_ae] with z hz hz'
  exact (memLp_two_iff_integrable_sq_norm hz).mpr hz'

theorem off_diagonal_mem_param
    (hf : MemLp (fun p : (X × X) × Z => f p.2 p.1.1 p.1.2) 2 ((μ.prod μ).prod γ)) (k : ℕ) :
    MemLp (fun p => ∑ i, ∑ j ∈ Finset.univ.erase i, f p.2 (p.1 i) (p.1 j))
      2 ((Measure.pi fun _ : Fin k => μ).prod γ) := by
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j hj => ?_
  exact hf.comp_measurePreserving
    ((pair_preserving (Finset.mem_erase.mp hj).1.symm).prod (.id γ))

theorem unary_mem_param (ha : MemLp (fun p : X × Z => a p.2 p.1) 2 (μ.prod γ)) (k : ℕ) :
    MemLp (fun p => ∑ i, a p.2 (p.1 i)) 2 ((Measure.pi fun _ : Fin k => μ).prod γ) := by
  refine memLp_finsetSum _ fun i _ => ?_
  exact ha.comp_measurePreserving
    ((measurePreserving_eval (fun _ : Fin k => μ) i).prod (.id γ))

variable [InnerProductSpace ℝ E] [CompleteSpace E]

theorem off_diagonal_sq_param
    (hf : MemLp (fun p : (X × X) × Z => f p.2 p.1.1 p.1.2) 2 ((μ.prod μ).prod γ))
    (hl : ∀ᵐ z ∂γ, ∀ᵐ y ∂μ, (∫ x, f z x y ∂μ) = 0)
    (hr : ∀ᵐ z ∂γ, ∀ᵐ x ∂μ, (∫ y, f z x y ∂μ) = 0)
    (hd : (∫ p, ‖f p.2 p.1.1 p.1.2‖^2 ∂(μ.prod μ).prod γ) ≤ D) (k : ℕ) :
    (∫ p, ‖∑ i, ∑ j ∈ Finset.univ.erase i, f p.2 (p.1 i) (p.1 j)‖^2
       ∂(Measure.pi fun _ : Fin k => μ).prod γ) ≤ 2*(k:ℝ)*(k-1)*D := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsum := off_diagonal_mem_param (f := f) hf k
  have hs := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
  have hpos : 0 ≤ 2*(k:ℝ)*(k-1) := by
    cases k with
    | zero => simp
    | succ n => simp; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hpos)
  rw [integral_prod_symm _ hs,integral_prod_symm _ hi,← integral_const_mul]
  apply integral_mono_ae hs.integral_prod_right (hi.integral_prod_right.const_mul _)
  filter_upwards [slices hf,hl,hr] with z hz hzl hzr
  exact off_diagonal_sq (f := f z) hz hzl hzr le_rfl k

private theorem unary_sq {b : X → E} (hb : MemLp b 2 μ)
    (hc : (∫ x, b x ∂μ) = 0) (k : ℕ) :
    (∫ x, ‖∑ i, b (x i)‖^2 ∂row μ k) = (k:ℝ) * ∫ x, ‖b x‖^2 ∂μ := by
  cases k with
  | zero => simp
  | succ n =>
    have mem (i : Fin (n+1)) : MemLp (fun x => b (x i)) 2 (row μ (n+1)) :=
      hb.comp_measurePreserving (measurePreserving_eval (fun _ => μ) i)
    have hin (i j : Fin (n+1)) := inner_int (mem i) (mem j)
    have hor (i j : Fin (n+1)) (hij : j ≠ i) :
        (∫ x, ⟪b (x i),b (x j)⟫ ∂row μ (n+1)) = 0 := by
      obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hij
      rw [slot i (hin i _)]
      simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      simp_rw [real_inner_comm (b (y r)),integral_inner (hb.integrable (by norm_num)),
        hc,inner_zero_right]
      rfl
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner,inner_sum]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hin i j)]
    have eq (t : ℝ) : ((n+1:ℕ):ℝ) * t = ∑ _ : Fin (n+1), t := by simp
    rw [eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hin i j),
      Finset.sum_eq_single i (fun j _ hij => hor i j hij) (by simp),slot i (hin i i)]
    simp only [Fin.insertNth_apply_same,integral_const,probReal_univ,one_smul]

theorem unary_sq_param
    (ha : MemLp (fun p : X × Z => a p.2 p.1) 2 (μ.prod γ))
    (hc : ∀ᵐ z ∂γ, (∫ x, a z x ∂μ) = 0)
    (hd : (∫ p, ‖a p.2 p.1‖^2 ∂μ.prod γ) ≤ D) (k : ℕ) :
    (∫ p, ‖∑ i, a p.2 (p.1 i)‖^2 ∂(Measure.pi fun _ : Fin k => μ).prod γ) ≤ k*D := by
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hsum := unary_mem_param (a := a) ha k
  have hs := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k))
  rw [integral_prod_symm _ hs,integral_prod_symm _ hi,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [slices ha,hc] with z hz hzc
  exact unary_sq (b := a z) hz hzc k

private theorem unary_orthogonal {b : X → X → E} {c : X → E}
    (hb : MemLp (Function.uncurry b) 2 (μ.prod μ))
    (hl : ∀ᵐ y ∂μ, (∫ x, b x y ∂μ) = 0) (hr : ∀ᵐ x ∂μ, (∫ y, b x y ∂μ) = 0)
    (hc : MemLp c 2 μ) (k : ℕ) :
    (∫ x, ⟪∑ i, c (x i),∑ r, ∑ s ∈ Finset.univ.erase r, b (x r) (x s)⟫ ∂row μ k) = 0 := by
  have hint (r : Fin k) (s : Fin k) (hs : s ∈ Finset.univ.erase r) (i : Fin k) :
      Integrable (fun x => ⟪b (x r) (x s),c (x i)⟫) (row μ k) :=
    inner_int (pair_mem hb (Finset.mem_erase.mp hs).1.symm)
      (hc.comp_measurePreserving (measurePreserving_eval (fun _ => μ) i))
  have hi := hb.integrable (by norm_num)
  have hL : ∀ᵐ y ∂μ, Integrable (fun x => b x y) μ ∧ (∫ x, b x y ∂μ) = 0 :=
    hi.prod_left_ae.and hl
  have hR : ∀ᵐ x ∂μ, Integrable (fun y => b x y) μ ∧ (∫ y, b x y ∂μ) = 0 :=
    hi.prod_right_ae.and hr
  have hswap (x : Fin k → X) :
      ⟪∑ i, c (x i),∑ r, ∑ s ∈ Finset.univ.erase r, b (x r) (x s)⟫ =
      ⟪∑ r, ∑ s ∈ Finset.univ.erase r, b (x r) (x s),∑ i, c (x i)⟫ := real_inner_comm _ _
  simp_rw [hswap,sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s hs =>
    integrable_finsetSum _ fun i _ => hint r s hs i)]
  apply Finset.sum_eq_zero
  intro r _
  rw [integral_finsetSum _ (fun s hs => integrable_finsetSum _ fun i _ => hint r s hs i)]
  apply Finset.sum_eq_zero
  intro s hs
  rw [integral_finsetSum _ (fun i _ => hint r s hs i)]
  apply Finset.sum_eq_zero
  intro i _
  have hsr := (Finset.mem_erase.mp hs).1
  by_cases he : i = r
  · subst i
    exact isolate (f := fun y x => b x y) (g := fun x _ => c x) hR
      hsr.symm hsr.symm hsr.symm (hint r s hs r)
  · exact isolate (f := b) (g := fun x _ => c x) hL hsr he he (hint r s hs i)

/-- A sum over single samples is orthogonal to a separately centered pair sum.
The first-order field need not itself be centered. -/
theorem off_diagonal_orthogonal_param
    (hf : MemLp (fun p : (X × X) × Z => f p.2 p.1.1 p.1.2) 2 ((μ.prod μ).prod γ))
    (hl : ∀ᵐ z ∂γ, ∀ᵐ y ∂μ, (∫ x, f z x y ∂μ) = 0)
    (hr : ∀ᵐ z ∂γ, ∀ᵐ x ∂μ, (∫ y, f z x y ∂μ) = 0)
    (ha : MemLp (fun p : X × Z => a p.2 p.1) 2 (μ.prod γ)) (k : ℕ) :
    (∫ p, ⟪∑ i, a p.2 (p.1 i),∑ i, ∑ j ∈ Finset.univ.erase i, f p.2 (p.1 i) (p.1 j)⟫
       ∂(Measure.pi fun _ : Fin k => μ).prod γ) = 0 := by
  have hint := inner_int (unary_mem_param (a := a) ha k) (off_diagonal_mem_param (f := f) hf k)
  rw [integral_prod_symm _ hint]
  apply integral_eq_zero_of_ae
  filter_upwards [slices hf,hl,hr,slices ha] with z hz hzl hzr hza
  exact unary_orthogonal (b := f z) (c := a z) hz hzl hzr hza k

/-- A pair sum independent of the auxiliary parameter is orthogonal to one
whose kernel is centered in the parameter for almost all pairs. -/
theorem off_diagonal_cross_param {F : X → X → E}
    (hf : MemLp (fun p : (X × X) × Z => F p.1.1 p.1.2) 2 ((μ.prod μ).prod γ))
    (hg : MemLp (fun p : (X × X) × Z => g p.2 p.1.1 p.1.2) 2 ((μ.prod μ).prod γ))
    (hg0 : ∀ᵐ p ∂μ.prod μ, (∫ z, g z p.1 p.2 ∂γ) = 0) (k : ℕ) :
    (∫ p, ⟪∑ i, ∑ j ∈ Finset.univ.erase i, F (p.1 i) (p.1 j),
        ∑ i, ∑ j ∈ Finset.univ.erase i, g p.2 (p.1 i) (p.1 j)⟫
       ∂(Measure.pi fun _ : Fin k => μ).prod γ) = 0 := by
  have hg' := off_diagonal_mem_param (f := g) hg k
  have hint := inner_int (off_diagonal_mem_param (f := fun _ => F) hf k) hg'
  have he : ∀ᵐ p ∂μ.prod μ, Integrable (fun z => g z p.1 p.2) γ ∧
      (∫ z, g z p.1 p.2 ∂γ) = 0 :=
    (hg.integrable (by norm_num)).prod_right_ae.and hg0
  have hev : ∀ᵐ x ∂row μ k, ∀ i j : Fin k, j ≠ i →
      Integrable (fun z => g z (x i) (x j)) γ ∧ (∫ z, g z (x i) (x j) ∂γ) = 0 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : j ≠ i
    · filter_upwards [(pair_preserving h.symm).quasiMeasurePreserving.ae he] with x hx
      exact fun _ => hx
    · exact Eventually.of_forall fun _ hn => (h hn).elim
  rw [integral_prod _ hint]
  apply integral_eq_zero_of_ae
  filter_upwards [hev,(hg'.integrable (by norm_num)).prod_right_ae] with x hx hgx
  rw [integral_inner hgx]
  have hz : (∫ z, ∑ i, ∑ j ∈ Finset.univ.erase i, g z (x i) (x j) ∂γ) = 0 := by
    have hi (i j : Fin k) (hj : j ∈ Finset.univ.erase i) := hx i j (Finset.mem_erase.mp hj).1
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j hj => (hi i j hj).1)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ (fun j hj => (hi i j hj).1)]
    exact Finset.sum_eq_zero fun j hj => (hi i j hj).2
  rw [hz,inner_zero_right]
  rfl

end IndependentParameter
end ConvexMix.Group

