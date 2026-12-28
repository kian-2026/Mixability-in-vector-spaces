import CommonSpace
import LemmaFive
import ScheduleRows

/-! Independent groups and the input law of each partially observed row. -/
open MeasureTheory ProbabilityTheory Set Filter
open ConvexMix.Group
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

variable {d n m a b c e : ℕ} {X : Type} [MeasurableSpace X]
local notation "E" => EuclideanSpace ℝ (Fin d)

def lengths (a b c e : ℕ) : Fin 4 → ℕ := ![a,b,c,e]
def sizes (m : ℕ) := lengths (m/2/2) (m/2-m/2/2) ((m-m/2)/2) (m-m/2-(m-m/2)/2)

theorem sizes_sum (m : ℕ) : ∑ i, sizes m i = m := by
  simp [Fin.sum_univ_succ,sizes,lengths]
  omega

theorem sizes_floor (m : ℕ) (i : Fin 4) : (m:ℝ)/4 - 1 ≤ sizes m i := by
  have h : m ≤ 4 * sizes m i + 4 := by
    fin_cases i <;> simp [sizes,lengths] <;> omega
  have ht : (m:ℝ) ≤ 4 * sizes m i + 4 := by exact_mod_cast h
  linarith

abbrev Pair (X : Type) (a b : ℕ) := (Fin a → X) × (Fin b → X)

def groupTotal (Y : X → E) (p : Pair X a b) := rowSum Y p.1 + rowSum Y p.2

structure Seed (μ : Measure X) (Y : X → E) (len : Fin 4 → ℕ) where
  W : Type
  mW : MeasurableSpace W
  Q : Measure W
  prob : IsProbabilityMeasure Q
  ξ : Fin 4 → Measure E
  law : ∀ i, IsProbabilityMeasure (ξ i)
  finite : ∀ i, MemLp id 2 (ξ i)
  second : ∀ i, (∫ x, ‖x‖^2 ∂ξ i)/4 ≤ 0.35*d
  read : ∀ i, W → E × (Fin (len i) → X)
  preserves : ∀ i, MeasurePreserving (read i) Q ((ξ i).prod (Measure.pi fun _ => μ))
  cancel : ∀ w, (∑ i, (rowSum Y (read i w).2 - (1/2:ℝ) • (read i w).1)) = 0

attribute [instance] Seed.mW Seed.prob Seed.law

def expose (Y : X → E) : ∀ i, Pair X a b × Pair X c e →
    E × (Fin (lengths a b c e i) → X) :=
  Fin.cases (fun w => (groupTotal Y w.2,w.1.1)) <|
    Fin.cases (fun w => (groupTotal Y w.2,w.1.2)) <|
      Fin.cases (fun w => (groupTotal Y w.1,w.2.1)) <|
        Fin.cases (fun w => (groupTotal Y w.1,w.2.2)) (fun i => Fin.elim0 i)

variable {μ : Measure X} [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {Y : X → EuclideanSpace ℝ (Fin d)}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem total_cont (hy : Continuous Y) : Continuous (groupTotal (a:=a) (b:=b) Y) := by
  unfold groupTotal rowSum
  fun_prop

private theorem total_mem (hy : Continuous Y) {P : Measure (Pair X a b)} [IsProbabilityMeasure P] :
    MemLp id 2 (P.map (groupTotal Y)) :=
  (memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (total_cont hy).aemeasurable).mpr
      ((total_cont hy).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem total_second (hy : Continuous Y) {P : Measure (Pair X a b)}
    (h : (∫ z, ‖rowSum Y z.1 + rowSum Y z.2‖^2 ∂P)/4 ≤ 0.35*d) :
    (∫ x, ‖x‖^2 ∂P.map (groupTotal Y))/4 ≤ 0.35*d := by
  rw [integral_map (total_cont hy).aemeasurable
    (show Continuous (fun x : E => ‖x‖^2) by fun_prop).aestronglyMeasurable]
  exact h

/-- The opposite sum and the currently exposed row are independent. The
other row of the same pair is deliberately absent from the observation. -/
theorem seed_of_rows (hy : Continuous Y) {P : Measure (Pair X a b)} {R : Measure (Pair X c e)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (h1 : P.fst = Measure.pi (fun _ => μ)) (h2 : P.snd = Measure.pi (fun _ => μ))
    (h3 : R.fst = Measure.pi (fun _ => μ)) (h4 : R.snd = Measure.pi (fun _ => μ))
    (hp : (∫ z, ‖rowSum Y z.1 + rowSum Y z.2‖^2 ∂P)/4 ≤ 0.35*d)
    (hr : (∫ z, ‖rowSum Y z.1 + rowSum Y z.2‖^2 ∂ R)/4 ≤ 0.35*d) :
    Nonempty (Seed μ Y (lengths a b c e)) := by
  let u := P.map (groupTotal Y)
  let v := R.map (groupTotal Y)
  have hu : MeasurePreserving (groupTotal Y) P u := ⟨(total_cont hy).measurable,rfl⟩
  have hv : MeasurePreserving (groupTotal Y) R v := ⟨(total_cont hy).measurable,rfl⟩
  have hp1 : MeasurePreserving Prod.fst P _ := ⟨measurable_fst,h1⟩
  have hp2 : MeasurePreserving Prod.snd P _ := ⟨measurable_snd,h2⟩
  have hr1 : MeasurePreserving Prod.fst R _ := ⟨measurable_fst,h3⟩
  have hr2 : MeasurePreserving Prod.snd R _ := ⟨measurable_snd,h4⟩
  have hswap : MeasurePreserving Prod.swap (P.prod R) (R.prod P) := Measure.measurePreserving_swap
  have hpu : IsProbabilityMeasure u := probability_map hu.measurable.aemeasurable
  have hpv : IsProbabilityMeasure v := probability_map hv.measurable.aemeasurable
  refine ⟨⟨_,_,P.prod R,inferInstance,![v,v,u,u],?_,?_,?_,expose Y,?_,?_⟩⟩
  · intro i
    fin_cases i
    · exact hpv
    · exact hpv
    · exact hpu
    · exact hpu
  · intro i
    fin_cases i
    · exact total_mem (P:=R) hy
    · exact total_mem (P:=R) hy
    · exact total_mem (P:=P) hy
    · exact total_mem (P:=P) hy
  · intro i
    fin_cases i
    · exact total_second hy hr
    · exact total_second hy hr
    · exact total_second hy hp
    · exact total_second hy hp
  · intro i
    fin_cases i
    · exact (hv.prod hp1).comp hswap
    · exact (hv.prod hp2).comp hswap
    · exact hu.prod hr1
    · exact hu.prod hr2
  · intro w
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    change (rowSum Y w.1.1 - (1/2:ℝ) • groupTotal Y w.2) +
      ((rowSum Y w.1.2 - (1/2:ℝ) • groupTotal Y w.2) +
      ((rowSum Y w.2.1 - (1/2:ℝ) • groupTotal Y w.1) +
      ((rowSum Y w.2.2 - (1/2:ℝ) • groupTotal Y w.1) + 0))) = 0
    unfold groupTotal
    module
end ConvexMix.Schedule
