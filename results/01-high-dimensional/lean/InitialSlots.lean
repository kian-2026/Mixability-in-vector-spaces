import InitialTilt
import RowTranscript
import Mathlib.Probability.Independence.Basic

/-!
# Ordered initial slots for Proposition 2

Before the corrections, a row reads j untouched samples and then t
independently coupled replacements. Indices within each block are in
reverse chronological order. A prediction can use the opposite group
statistic and the complete input-output data of every earlier slot.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

namespace Initial

variable {W A X : Type} [MeasurableSpace W] [MeasurableSpace A] [MeasurableSpace X]
  {t j : ℕ}

abbrev row (π : Measure A) (t : ℕ) := Measure.pi (fun _ : Fin t => π)

def previous (i : Fin t) (w : Fin t → A) : Ioi i → A := fun k => w k.val

theorem prev_meas (i : Fin t) : Measurable (previous (A := A) i) :=
  Measurable.of_eval (fun k => measurable_pi_apply k.val)

private theorem split_one (π : Measure A) [IsProbabilityMeasure π] (i : Fin t) :
    MeasurePreserving (fun w => (previous i w,w i)) (row π t)
      (((row π t).map (previous i)).prod π) := by
  have hind : iIndepFun (fun k : Fin t => Function.eval (β := fun _ => A) k) (row π t) :=
    iIndepFun_pi (μ := fun _ : Fin t => π) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hd : Disjoint (Ioi i) ({i} : Set (Fin t)) := by simp
  have hs := hind.indepFun_set (Ioi i) {i} hd (fun k => measurable_pi_apply k)
  let b : ({i} : Set (Fin t)) := ⟨i,mem_singleton _⟩
  have hi : IndepFun (previous i) (fun w => w i) (row π t) := by
    have h := hs.comp measurable_id (measurable_pi_apply b)
    exact h
  refine ⟨(prev_meas i).prodMk (measurable_pi_apply i),?_⟩
  rw [hi.map_prod_eq_prod_map_map (prev_meas i).aemeasurable
    (measurable_pi_apply i).aemeasurable]
  exact congrArg (Measure.prod _) (measurePreserving_eval (fun _ : Fin t => π) i).map_eq

def history (i : Fin t) (p : W × (Fin t → A)) := (p.1, previous i p.2)

theorem history_meas (i : Fin t) : Measurable (history (W := W) (A := A) i) :=
  measurable_fst.prodMk ((prev_meas i).comp measurable_snd)

theorem history_law (ξ : Measure W) [IsProbabilityMeasure ξ] {π : Measure A}
    [IsProbabilityMeasure π] {σ : Measure X} [IsProbabilityMeasure σ]
    {r : A → X} (hr : MeasurePreserving r π σ) (i : Fin t) :
    (ξ.prod (row π t)).map (fun p => (history i p,r (p.2 i))) =
      ((ξ.prod (row π t)).map (history i)).prod σ := by
  let ν := (row π t).map (previous i)
  have : IsProbabilityMeasure ν := probability_map (prev_meas i).aemeasurable
  have hm : MeasurePreserving (previous i) (row π t) ν := ⟨prev_meas i,rfl⟩
  have h₁ : MeasurePreserving (history i) (ξ.prod (row π t)) (ξ.prod ν) :=
    (MeasurePreserving.id ξ).prod hm
  have h₂ := ((MeasurePreserving.id ν).prod hr).comp (split_one π i)
  have h₃ := (MeasurePreserving.id ξ).prod h₂
  have h₄ := (MeasurePreserving.symm _ (measurePreserving_prodAssoc ξ ν σ)).comp h₃
  rw [h₁.map_eq]
  exact h₄.map_eq

/-- A fresh independent sample forecasts the same law after all earlier observations. -/
def fresh (ξ : Measure W) [IsProbabilityMeasure ξ] {π : Measure A} [IsProbabilityMeasure π]
    {σ : Measure X} [IsProbabilityMeasure σ] {r : A → X} (hr : MeasurePreserving r π σ)
    (i : Fin t) : Forecast σ (ξ.prod (row π t)) where
  A := W × (Ioi i → A)
  mA := inferInstance
  view := history i
  read := history_meas i
  output := fun p => r (p.2 i)
  meas := hr.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  predict := ProbabilityTheory.Kernel.const _ σ
  markov := inferInstance
  cost := fun _ => 0
  measurable_cost := measurable_const
  bounds := fun _ => ⟨le_rfl,zero_le_one⟩
  band := by intro a s _; simp
  law := by rw [Measure.compProd_const]; exact history_law ξ hr i

section Fresh
variable (ξ : Measure W) [IsProbabilityMeasure ξ] {π : Measure A} [IsProbabilityMeasure π]
    {σ : Measure X} [IsProbabilityMeasure σ] {r : A → X} (hr : MeasurePreserving r π σ)

theorem fresh_base (i : Fin t) :
    Measurable[(fresh ξ hr i).past] (Prod.fst : W × (Fin t → A) → W) := by
  have h : Measurable[(fresh ξ hr i).past] (history (W := W) (A := A) i) :=
    (fresh ξ hr i).observed
  exact h.fst

theorem fresh_input {i k : Fin t} (hik : i < k) :
    Measurable[(fresh ξ hr i).past] (fun p : W × (Fin t → A) => p.2 k) :=
  (measurable_pi_apply (⟨k,hik⟩ : Ioi i)).comp
    (measurable_snd.comp (fresh ξ hr i).observed)

theorem fresh_earlier {i k : Fin t} (hik : i < k) :
    (fresh ξ hr k).past ≤ (fresh ξ hr i).past := by
  let m : MeasurableSpace (W × (Fin t → A)) := (fresh ξ hr i).past
  have h : Measurable[m] (history (W := W) (A := A) k) :=
    (fresh_base ξ hr i).prodMk (Measurable.of_eval fun l =>
      fresh_input ξ hr (hik.trans l.property))
  exact h.comap_le

theorem fresh_seen {i k : Fin t} (hik : i < k) :
    Measurable[(fresh ξ hr i).past] (fresh ξ hr k).output :=
  hr.measurable.comp (fresh_input ξ hr hik)

end Fresh
/-- The base, j untouched positions, and t independent replacement pairs. -/
abbrev Ω (W X : Type) (j t : ℕ) := (W × (Fin j → X)) × (Fin t → X × X)

abbrev Q (ξ : Measure W) (μ : Measure X) (π : Measure (X × X)) (j t : ℕ) :=
  (ξ.prod (row μ j)).prod (row π t)

section Slots
variable (ξ : Measure W) (μ : Measure X) (π : Measure (X × X))
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

/-- Untouched slots have their original point as output. -/
def extra (t : ℕ) (i : Fin j) : Forecast μ (Q ξ μ π j t) :=
  (fresh ξ (MeasurePreserving.id μ) i).pull measurePreserving_fst

theorem extra_output (t : ℕ) (i : Fin j) (p : Ω W X j t) :
    (extra ξ μ π t i).output p = p.1.2 i := rfl

theorem extra_bill (t : ℕ) (i : Fin j) (p : Ω W X j t) :
    (extra ξ μ π t i).bill p = 0 := rfl

theorem extra_predict (t : ℕ) (i : Fin j) (a : (extra ξ μ π t i).A) :
    (extra ξ μ π t i).predict a = μ := rfl

theorem extra_earlier (t : ℕ) {i k : Fin j} (hik : i < k) :
    (extra ξ μ π t k).past ≤ (extra ξ μ π t i).past := by
  unfold extra
  rw [Forecast.pull_past, Forecast.pull_past]
  exact MeasurableSpace.comap_mono (fresh_earlier ξ (MeasurePreserving.id μ) hik)

theorem extra_seen (t : ℕ) {i k : Fin j} (hik : i < k) :
    Measurable[(extra ξ μ π t i).past] (extra ξ μ π t k).output := by
  unfold extra
  rw [Forecast.pull_past]
  exact observed_pull (fresh_seen ξ (MeasurePreserving.id μ) hik) Prod.fst

theorem extra_base (t : ℕ) (i : Fin j) :
    Measurable[(extra ξ μ π t i).past] (fun p : Ω W X j t => p.1.1) := by
  unfold extra
  rw [Forecast.pull_past]
  exact observed_pull (fresh_base ξ (MeasurePreserving.id μ) i) Prod.fst

variable {π} {σ : Measure X} [IsProbabilityMeasure σ] (hσ : π.snd = σ)

/-- At a tilted slot the predictor is the second marginal of its coupling. -/
def tilted (j : ℕ) (i : Fin t) : Forecast σ (Q ξ μ π j t) :=
  fresh (ξ.prod (row μ j)) (show MeasurePreserving Prod.snd π σ from ⟨measurable_snd,hσ⟩) i

theorem tilted_output (j : ℕ) (i : Fin t) (p : Ω W X j t) :
    (tilted ξ μ hσ j i).output p = (p.2 i).2 := rfl

theorem tilted_bill (j : ℕ) (i : Fin t) (p : Ω W X j t) :
    (tilted ξ μ hσ j i).bill p = 0 := rfl

theorem tilted_predict (j : ℕ) (i : Fin t) (a : (tilted ξ μ hσ j i).A) :
    (tilted ξ μ hσ j i).predict a = σ := rfl

theorem tilted_earlier (j : ℕ) {i k : Fin t} (hik : i < k) :
    (tilted ξ μ hσ j k).past ≤ (tilted ξ μ hσ j i).past :=
  fresh_earlier _ _ hik

theorem tilted_seen (j : ℕ) {i k : Fin t} (hik : i < k) :
    Measurable[(tilted ξ μ hσ j i).past] (tilted ξ μ hσ j k).output :=
  fresh_seen _ _ hik

theorem tilted_seen_pair (j : ℕ) {i k : Fin t} (hik : i < k) :
    Measurable[(tilted ξ μ hσ j i).past] (fun p : Ω W X j t => p.2 k) :=
  fresh_input _ _ hik

theorem tilted_base (j : ℕ) (i : Fin t) :
    Measurable[(tilted ξ μ hσ j i).past] (Prod.fst : Ω W X j t → W × (Fin j → X)) :=
  fresh_base _ _ i

theorem extra_before_tilted (i : Fin t) (k : Fin j) :
    (extra ξ μ π t k).past ≤ (tilted ξ μ hσ j i).past := by
  unfold extra
  rw [Forecast.pull_past]
  exact (MeasurableSpace.comap_mono (Forecast.sub _)).trans (tilted_base ξ μ hσ j i).comap_le

theorem extra_seen_tilted (i : Fin t) (k : Fin j) :
    Measurable[(tilted ξ μ hσ j i).past] (extra ξ μ π t k).output :=
  (measurable_pi_apply k).comp (tilted_base ξ μ hσ j i).snd

end Slots

section Projection

variable (ξ : Measure W) (μ : Measure X) {π : Measure (X × X)}
  [IsProbabilityMeasure ξ] [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

theorem project_row {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {ρ : Measure A} [IsProbabilityMeasure ρ] {ν : Measure B}
    {f : A → B} (hf : MeasurePreserving f ρ ν) (t : ℕ) :
    MeasurePreserving (fun w : Fin t → A => fun i => f (w i)) (row ρ t) (row ν t) := by
  have : IsProbabilityMeasure (ρ.map f) := probability_map hf.measurable.aemeasurable
  refine ⟨Measurable.of_eval (fun i => hf.measurable.comp (measurable_pi_apply i)),?_⟩
  rw [← hf.map_eq]
  exact Measure.pi_map_pi (f := fun _ => f) (fun _ => hf.measurable.aemeasurable)

theorem input_law (hμ : π.fst = μ) (j t : ℕ) :
    MeasurePreserving (fun p : Ω W X j t => (p.1,fun i => (p.2 i).1))
      (Q ξ μ π j t) ((ξ.prod (row μ j)).prod (row μ t)) :=
  (MeasurePreserving.id _).prod (project_row
    (show MeasurePreserving Prod.fst π μ from ⟨measurable_fst,hμ⟩) t)

theorem output_law {σ : Measure X} (hσ : π.snd = σ) (j t : ℕ) :
    MeasurePreserving (fun p : Ω W X j t => (p.1,fun i => (p.2 i).2))
      (Q ξ μ π j t) ((ξ.prod (row μ j)).prod (row σ t)) :=
  (MeasurePreserving.id _).prod (project_row
    (show MeasurePreserving Prod.snd π σ from ⟨measurable_snd,hσ⟩) t)

/-- Forgetting untouched positions gives exactly the product in initial_bound. -/
theorem residual_law (π : Measure (X × X)) [IsProbabilityMeasure π] (j t : ℕ) :
    MeasurePreserving (fun p : Ω W X j t => (p.1.1,p.2)) (Q ξ μ π j t) (ξ.prod (row π t)) :=
  measurePreserving_fst.prod (MeasurePreserving.id _)

end Projection
end Initial
end ConvexMix.Schedule
