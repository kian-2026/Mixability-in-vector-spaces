import PotentialStatic
import PotentialAtom
import PotentialJoin

/-!
From the static quadratic dual to the bounded smooth Hamilton–Jacobi dual.

Scale both static tests by 1/(1+δ). A quadratic cone based at y now lies
below the initial test. At the terminal time it agrees with the scaled
terminal test at y. Use finitely many centers in a dense sequence. The test
we integrate at the terminal time is clipped only for the convergence
argument. No global uniform continuity is needed.
-/
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Smooth approximation of a single truncated quadratic cone. -/
def AtomApprox (d : ℕ) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin d)) (b l δ ε : ℝ), 0 < δ → 0 < ε →
    ∃ P : Potential d, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      let Q := b - ‖x-y‖^2/(1+δ-t)
      max l Q - 2*ε ≤ P.φ t x ∧ P.φ t x ≤ max l Q

/-- A bounded smooth approximate maximum of two potential tests. -/
def JoinApprox (d : ℕ) : Prop :=
  ∀ (P Q : Potential d) (ε : ℝ), 0 < ε →
    ∃ R : Potential d, ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
      max (P.φ t x) (Q.φ t x) - 2*ε ≤ R.φ t x ∧
      R.φ t x ≤ max (P.φ t x) (Q.φ t x)

namespace Approx

variable {δ M : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

theorem slice_cont (P : Potential d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Continuous (P.φ t) :=
  P.cont.comp_continuous (f := fun x : E => (t,x)) (by fun_prop)
    (fun _ => ⟨ht,mem_univ _⟩)

theorem slice_int (P : Potential d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (μ : Measure E) [IsFiniteMeasure μ] : Integrable (P.φ t) μ := by
  obtain ⟨B,_,h,_⟩ := P.bounded
  exact Integrable.of_bound (slice_cont P ht).aestronglyMeasurable B (Eventually.of_forall (h t ht))

theorem scaled_abs (hd : 0 < δ) {a : ℝ} (ha : |a| ≤ M) : |a/(1+δ)| ≤ M := by
  rw [abs_div,abs_of_pos (show 0 < 1+δ by linarith)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 1+δ)).trans ha

theorem single (atom : AtomApprox d) (hd : 0 < δ) (hg : ∀ x, |g x| ≤ M)
    (hfg : ∀ x y, f y - g x ≤ ‖x-y‖^2) (y : E) (ε : ℝ) (he : 0 < ε) :
    ∃ P : Potential d, (∀ x, P.φ 0 x ≤ g x / (1+δ)) ∧
      ∀ x, max (-M) (f y / (1+δ) - ‖x-y‖^2/δ) ≤ P.φ 1 x + ε := by
  obtain ⟨P,hP⟩ := atom y (f y / (1+δ)) (-M) δ (ε/2) hd (by positivity)
  refine ⟨P,fun x => ?_,fun x => ?_⟩
  · have hu := (hP 0 ⟨le_rfl,zero_le_one⟩ x).2
    rw [sub_zero] at hu
    apply hu.trans
    refine max_le (abs_le.mp (scaled_abs hd (hg x))).1 ?_
    rw [sub_le_comm,← sub_div]
    exact div_le_div_of_nonneg_right (hfg x y) (by positivity)
  · have hl := (hP 1 ⟨zero_le_one,le_rfl⟩ x).1
    rw [show 1+δ-1 = δ by ring] at hl
    linarith

/-- The error budget at a binary merge is shared between its two children.
The bound at time zero is exact at every stage. -/
theorem centers (atom : AtomApprox d) (join : JoinApprox d) (hd : 0 < δ)
    (hg : ∀ x, |g x| ≤ M) (hfg : ∀ x y, f y - g x ≤ ‖x-y‖^2)
    (y : ℕ → E) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ P : Potential d, (∀ x, P.φ 0 x ≤ g x / (1+δ)) ∧
      ∀ i ≤ n, ∀ x, max (-M) (f (y i) / (1+δ) - ‖x-y i‖^2/δ) ≤ P.φ 1 x + ε := by
  induction n generalizing ε with
  | zero =>
    obtain ⟨P,h₀,h₁⟩ := single atom hd hg hfg (y 0) ε he
    exact ⟨P,h₀,fun i hi => (show i = 0 by omega).symm ▸ h₁⟩
  | succ n ih =>
    obtain ⟨P,h₀,h₁⟩ := ih (ε/2) (by positivity)
    obtain ⟨Q,k₀,k₁⟩ := single atom hd hg hfg (y (n+1)) (ε/2) (by positivity)
    obtain ⟨R,hR⟩ := join P Q (ε/4) (by positivity)
    refine ⟨R,fun x => ?_,fun i hi x => ?_⟩
    · exact (hR 0 ⟨le_rfl,zero_le_one⟩ x).2.trans (max_le (h₀ x) (k₀ x))
    · have hx := (hR 1 ⟨zero_le_one,le_rfl⟩ x).1
      rcases Nat.eq_or_lt_of_le hi with heq|hlt
      · subst i
        linarith only [hx,k₁ x,le_max_right (P.φ 1 x) (Q.φ 1 x)]
      · linarith only [hx,h₁ i (by omega) x,le_max_left (P.φ 1 x) (Q.φ 1 x)]

/-- Pointwise recovery at the terminal measure. Once a center approximates a
given point closely enough it is retained by every larger finite test. -/
theorem terminal {y : ℕ → E} (hy : DenseRange y) (hf : Continuous f)
    {ε : ℝ} {Q : ℕ → Potential d}
    (hQ : ∀ n, ∀ i ≤ n, ∀ x, max (-M) (f (y i)/(1+δ) - ‖x-y i‖^2/δ) ≤
      (Q n).φ 1 x + ε) (x : E) :
    Tendsto (fun n => min (f x/(1+δ)) ((Q n).φ 1 x + ε)) atTop (𝓝 (f x/(1+δ))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let V (z : E) := f z/(1+δ) - ‖x-z‖^2/δ
    have hV : Continuous V := by unfold V; fun_prop
    have high : a < V x := by simpa [V] using ha
    obtain ⟨i,hi⟩ := hy.exists_mem_open (isOpen_lt continuous_const hV) ⟨x,high⟩
    filter_upwards [eventually_ge_atTop i] with n hn
    exact lt_min ha (lt_of_lt_of_le (show a < V (y i) from hi)
      ((le_max_right _ _).trans (hQ n i hn x)))
  · intro a ha
    exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt ha

variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {A : ℝ}

/-- Convergence at the terminal measure and domination at the initial measure.
The tolerance is fixed while the number of centers increases. -/
theorem scaled_gap (atom : AtomApprox d) (join : JoinApprox d) (hd : 0 < δ)
    (hf : Continuous f) (hg : Continuous g) (hb : ∀ x, |f x| ≤ M ∧ |g x| ≤ M)
    (hfg : ∀ x y, f y - g x ≤ ‖x-y‖^2)
    (hA : ∀ P : Potential d, (∫ x, P.φ 1 x ∂ν) - (∫ x, P.φ 0 x ∂μ) ≤ A) :
    ((∫ x, f x ∂ν) - (∫ x, g x ∂μ))/(1+δ) ≤ A := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨y,hy⟩ := TopologicalSpace.exists_dense_seq E
  choose Q h₀ h₁ using (fun n => centers atom join hd (fun x => (hb x).2) hfg y n ε he)
  let V (n : ℕ) (x : E) := min (f x/(1+δ)) ((Q n).φ 1 x + ε)
  have hcont (n : ℕ) : Continuous (V n) :=
    (hf.div_const _).min ((slice_cont (Q n) ⟨zero_le_one,le_rfl⟩).add continuous_const)
  have hdom (n : ℕ) (x : E) : ‖V n x‖ ≤ M := by
    have hx := abs_le.mp (scaled_abs hd (hb x).1)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_min hx.1 ((le_max_left _ _).trans (h₁ n 0 (Nat.zero_le n) x)),
      (min_le_left _ _).trans hx.2⟩
  have hlim := tendsto_integral_of_dominated_convergence (μ := ν) (F := V)
    (f := fun x => f x/(1+δ)) (fun _ => M) (fun n => (hcont n).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hdom n))
    (Eventually.of_forall (terminal hy hf h₁))
  have hG : Integrable (fun x => g x/(1+δ)) μ := by
    apply Integrable.of_bound (hg.div_const _).aestronglyMeasurable M
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact scaled_abs hd (hb x).2
  rw [sub_div,← integral_div,← integral_div,sub_le_iff_le_add]
  apply le_of_tendsto hlim
  filter_upwards with n
  have h0 := slice_int (Q n) ⟨le_rfl,zero_le_one⟩ μ
  have h1 := slice_int (Q n) ⟨zero_le_one,le_rfl⟩ ν
  have hv : Integrable (V n) ν :=
    Integrable.of_bound (hcont n).aestronglyMeasurable M (Eventually.of_forall (hdom n))
  have hu : Integrable (fun x => (Q n).φ 1 x + ε) ν := h1.add (integrable_const ε)
  have hu' := integral_mono hv hu (fun x => min_le_right _ _)
  rw [integral_add h1 (integrable_const ε),integral_const,probReal_univ,one_smul] at hu'
  have hv' := integral_mono h0 hG (h₀ n)
  linarith only [hu',hv',hA (Q n)]

end Approx

/-- From static bounded continuous tests to bounded space-time potentials.
No regularity or support restriction on either law beyond StaticDual. -/
theorem smooth_of_static (hs : StaticDual) (atom : ∀ d, AtomApprox d)
    (join : ∀ d, JoinApprox d) : SmoothDual := by
  intro d hd μ ν hμ hν hi hj A hA
  apply hs d hd μ ν hμ hν hi hj A
  intro f g hf hg hb hfg
  obtain ⟨M,_,hM⟩ := hb
  let c := (∫ x, f x ∂ν) - (∫ x, g x ∂μ)
  have hc : ContinuousAt (fun δ : ℝ => c/(1+δ)) 0 := by fun_prop (disch := norm_num)
  have ht : Tendsto (fun δ : ℝ => c/(1+δ)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
    simpa using hc.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact Approx.scaled_gap (atom d) (join d) hδ hf hg hM hfg hA

theorem atom_approx (d : ℕ) : AtomApprox d := by
  intro y b l δ ε hδ hε
  obtain ⟨P,hP⟩ := potential_atom y b l δ ε hδ hε
  refine ⟨P,fun t ht x => ?_⟩
  let q := b - ‖x-y‖^2/(1+δ-t)
  change max l q - 2*ε ≤ P.φ t x ∧ P.φ t x ≤ max l q
  have he : max l q = l + max (q-l) 0 := by
    rcases le_total l q with h|h
    · rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  rw [he,hP t ht]
  obtain ⟨h₁,h₂⟩ := ramp_bounds hε (q-l)
  constructor <;> linarith only [h₁,h₂]

/-- The static dual principle suffices. Both smooth test operations are
constructed explicitly in PotentialAtom and PotentialJoin. -/
theorem StaticDual.smooth (hs : StaticDual) : SmoothDual :=
  smooth_of_static hs atom_approx (fun _ => potential_join)

end ConvexMix.Stein
