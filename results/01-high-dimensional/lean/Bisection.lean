import BMRank
import BMLimit
import BMSplit
import BMBox
import LogVolume
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.BM
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)
variable {A B C D : Set (Fin d → ℝ)} {l u s t : Fin d → ℝ} {a b ε : ℝ}

private theorem cut_low (hA : IsCompact A) (ha : A ⊆ Icc l u) (i : Fin d) (w : ℝ)
    (hw : w ≤ u i) :
    IsCompact (lo A i w) ∧ (lo A i w ⊆ Icc l (Function.update u i w)) ∧
    Function.update u i w ≤ u := by
  refine ⟨lo_compact hA i w,?_,?_⟩
  · intro x hx
    refine ⟨(ha hx.1).1,fun j => ?_⟩
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact hx.2
    · rw [Function.update_of_ne h]; exact (ha hx.1).2 j
  · intro j
    by_cases h : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne h]

private theorem cut_high (hA : IsCompact A) (ha : A ⊆ Icc l u) (i : Fin d) (w : ℝ)
    (hw : l i ≤ w) :
    IsCompact (hi A i w) ∧ (hi A i w ⊆ Icc (Function.update l i w) u) ∧
    l ≤ Function.update l i w := by
  refine ⟨hi_compact hA i w,?_,?_⟩
  · intro x hx
    refine ⟨fun j => ?_,(ha hx.1).2⟩
    by_cases h : j = i
    · subst j; rw [Function.update_self]; exact hx.2
    · rw [Function.update_of_ne h]; exact (ha hx.1).1 j
  · intro j
    by_cases h : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne h]

/-- The thickening is fixed *before* any cut. D records the successive
cuts of this thickening, so its two children add exactly in volume. -/
private def Task (C : Set V) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ (A B D : Set V) (l u s t : V) (a b : ℝ),
    rank ε l u + rank ε s t ≤ n → IsCompact A → IsCompact B → IsCompact D →
    A ⊆ Icc l u → B ⊆ Icc s t → 0 < a → 0 < b → a+b=1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
    (∀ x ∈ Icc l u, ∀ y ∈ Icc s t, a • x + b • y ∈ Metric.cthickening ε C →
      a • x + b • y ∈ D) →
    volume.real A ^ a * volume.real B ^ b ≤ volume.real D

private theorem reduce_left {n : ℕ} (ih : ∀ m < n, Task C ε m) (he : 0 < ε)
    (hr : rank ε l u + rank ε s t ≤ n)
    (hA : IsCompact A) (hB : IsCompact B) (hD : IsCompact D)
    (ha : A ⊆ Icc l u) (hb : B ⊆ Icc s t) (h1 : 0 < a) (h2 : 0 < b) (hs : a+b=1)
    (mix : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C)
    (incl : ∀ x ∈ Icc l u, ∀ y ∈ Icc s t, a • x + b • y ∈ Metric.cthickening ε C →
      a • x + b • y ∈ D)
    (hpos : 0 < volume.real A) (hbne : B.Nonempty) (i : Fin d) (hw : ε < u i-l i) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real D := by
  let w := (l i + u i)/2
  let p := volume.real (lo A i w) / volume.real A
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨div_nonneg measureReal_nonneg hpos.le,
    (div_le_one hpos).mpr (measureReal_mono inter_subset_left hA.measure_lt_top.ne)⟩
  obtain ⟨y,hy⟩ := hbne
  obtain ⟨z,hz,hz'⟩ := split_at hB i (le_trans ((hb hy).1 i) ((hb hy).2 i))
    (fun x hx => ⟨(hb hx).1 i,(hb hx).2 i⟩) hp
  let v := a*w+b*z
  have hw' : w ∈ Icc (l i) (u i) := by unfold w; constructor <;> linarith
  have H₁ : volume.real (lo A i w) ^ a * volume.real (lo B i z) ^ b ≤
      volume.real (lo D i v) := by
    obtain ⟨c₁,s₁,r₁⟩ := cut_low hA ha i w hw'.2
    obtain ⟨c₂,s₂,r₂⟩ := cut_low hB hb i z hz.2
    have hlt := rank_lt he (le_refl l) r₁ i
      (by rw [Function.update_self]; exact hw'.1) (by rw [Function.update_self]; unfold w; linarith)
    have hle := rank_le he (le_refl s) r₂
    apply ih _ (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hlt hle) hr) _ _ _ _ _ _ _ _ _
      le_rfl c₁ c₂ (lo_compact hD i v)
      s₁ s₂ h1 h2 hs (fun x hx y hy => mix x hx.1 y hy.1)
    intro x hx y hy hm
    refine ⟨incl x ⟨hx.1,hx.2.trans r₁⟩ y ⟨hy.1,hy.2.trans r₂⟩ hm,?_⟩
    have hx' := hx.2 i
    have hy' := hy.2 i
    rw [Function.update_self] at hx' hy'
    exact add_le_add (mul_le_mul_of_nonneg_left hx' h1.le) (mul_le_mul_of_nonneg_left hy' h2.le)
  have H₂ : volume.real (hi A i w) ^ a * volume.real (hi B i z) ^ b ≤
      volume.real (hi D i v) := by
    obtain ⟨c₁,s₁,r₁⟩ := cut_high hA ha i w hw'.1
    obtain ⟨c₂,s₂,r₂⟩ := cut_high hB hb i z hz.1
    have hlt := rank_lt he r₁ (le_refl u) i
      (by rw [Function.update_self]; exact hw'.2) (by rw [Function.update_self]; unfold w; linarith)
    have hle := rank_le he r₂ (le_refl t)
    apply ih _ (lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hlt hle) hr) _ _ _ _ _ _ _ _ _
      le_rfl c₁ c₂ (hi_compact hD i v)
      s₁ s₂ h1 h2 hs (fun x hx y hy => mix x hx.1 y hy.1)
    intro x hx y hy hm
    refine ⟨incl x ⟨r₁.trans hx.1,hx.2⟩ y ⟨r₂.trans hy.1,hy.2⟩ hm,?_⟩
    have hx' := hx.1 i
    have hy' := hy.1 i
    rw [Function.update_self] at hx' hy'
    exact add_le_add (mul_le_mul_of_nonneg_left hx' h1.le) (mul_le_mul_of_nonneg_left hy' h2.le)
  have hlo : volume.real (lo A i w) = p*volume.real A := (div_mul_cancel₀ _ hpos.ne').symm
  have hhi : volume.real (hi A i w) = (1-p)*volume.real A := by
    linarith [split_vol hA i w]
  have hhi' : volume.real (hi B i z) = (1-p)*volume.real B := by
    linarith [split_vol hB i z]
  rw [hlo,hz',scale_prod hpos.le measureReal_nonneg hp.1 hs] at H₁
  rw [hhi,hhi',scale_prod hpos.le measureReal_nonneg (sub_nonneg.mpr hp.2) hs] at H₂
  linarith only [H₁,H₂,split_vol hD i v]

private theorem recurse (C : Set V) (he : 0 < ε) (n : ℕ) : Task C ε n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B D l u s t a b hr hA hB hD ha hb h1 h2 hs mix incl
    rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with hz|hp
    · rw [← hz,Real.zero_rpow h1.ne',zero_mul]; exact measureReal_nonneg
    rcases (measureReal_nonneg (μ := volume) (s := B)).eq_or_lt with hz|hq
    · rw [← hz,Real.zero_rpow h2.ne',mul_zero]; exact measureReal_nonneg
    have ne₁ : A.Nonempty := by
      by_contra! he
      simp [he] at hp
    have ne₂ : B.Nonempty := by
      by_contra! he
      simp [he] at hq
    by_cases H : ∀ i, u i-l i ≤ ε
    · by_cases H' : ∀ i, t i-s i ≤ ε
      · apply box_bound hA hB hD ne₁ ne₂ ha hb h1 h2 hs
        exact fun x hx y hy => incl x hx y hy
          (small_mix ne₁ ne₂ ha hb h1 h2 hs he H H' mix x hx y hy)
      · push Not at H'
        obtain ⟨i,hi⟩ := H'
        rw [mul_comm]
        apply reduce_left ih he (by rw [add_comm]; exact hr) hB hA hD hb ha h2 h1
          ((add_comm b a).trans hs) _ _ hq ne₁ i hi
        · intro y hy x hx
          rw [add_comm]; exact mix x hx y hy
        · intro y hy x hx h
          rw [add_comm] at h ⊢
          exact incl x hx y hy h
    · push Not at H
      obtain ⟨i,hi⟩ := H
      exact reduce_left ih he hr hA hB hD ha hb h1 h2 hs mix incl hp ne₂ i hi

/-- Multiplicative Brunn--Minkowski for compact sets by simultaneous
bisection. No regularity of their boundaries is required. -/
theorem multiplicative (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (h1 : 0 < a) (h2 : 0 < b) (hs : a+b=1)
    (mix : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C := by
  obtain ⟨l,u,ha⟩ := enclose hA
  obtain ⟨s,t,hb⟩ := enclose hB
  apply limit hC
  intro ε he
  have hD : IsCompact (Metric.cthickening ε C) :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨Metric.isClosed_cthickening,hC.isBounded.cthickening⟩)
  exact recurse C he _ A B _ l u s t a b le_rfl hA hB hD ha hb h1 h2 hs mix
    (fun _ _ _ _ h => h)

theorem all_volumes (d : ℕ) : Body.LogVolume d := by
  intro A B C hA hB hC _ _ _ a b h1 h2 hs mix
  exact multiplicative hA hB hC h1 h2 hs mix
end ConvexMix.BM
