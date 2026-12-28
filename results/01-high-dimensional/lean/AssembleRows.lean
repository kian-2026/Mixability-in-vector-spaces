import SlotOrder
import Ticket

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory ENNReal
open ConvexMix.Group ConvexMix.Price ConvexMix.Schedule
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

/-!
# Four-row samples from completed local histories

Disintegrate once along the recorded opposite sum and input row. Pull
back each predictive kernel through the resulting measure-preserving
projection. Only the history from that row is used in its own forecast.
-/

variable {d n m D t : ℕ} {P F B C u a : ℝ} {xs : List ℝ}
    (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {σ : Measure K.K} {f : K.K → ℝ}

structure Glued (K : Body d) (σ : Measure K.K) (m t : ℕ)
    (xs : List ℝ) (a : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  Q : Measure Ω
  prob : IsProbabilityMeasure Q
  A : Set Ω
  event : MeasurableSet A
  slot : Fin m → Ticket K.uniform σ Q
  count : (Finset.univ.filter (fun i => (slot i).tag = true)).card = 4*t
  q : Fin 4 → ℝ
  g : Fin 4 → ℝ
  union_bound : Q.real A ≤ ∑ i, q i
  records : ∀ i, Record xs a (q i) (g i)
  cost : (∑ i, ∫ w, (slot i).F.bill w ∂Q) ≤ (∑ i, g i) + 8
  zero : ∀ᵐ w ∂Q, w ∉ A → ∀ j, ∑ i, K.coords j ((slot i).F.output w) = 0
  mono : ∀ j i, j < i → (RowIndex.number m j).1 = (RowIndex.number m i).1 →
    (slot j).F.past ≤ (slot i).F.past
  seen : ∀ j i, j < i → (RowIndex.number m j).1 = (RowIndex.number m i).1 →
    Measurable[(slot i).F.past] (slot j).F.output

attribute [local instance] Glued.mΩ Glued.prob

set_option maxHeartbeats 600000 in
theorem glue_rows (V : Seed K.uniform (K.white L) (sizes m))
    (rows : ∀ i, Nonempty (Completed K.uniform σ (K.white L) (V.ξ i) (sizes m i) t xs a)) :
    Nonempty (Glued K σ m t xs a) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let T := fun i => Classical.choice (rows i)
  obtain ⟨Ω,mΩ,Q,Z,A,hQ,hZ,hA,hunion,hzero⟩ :=
    V.simultaneous (H := fun i => (T i).H)
      (fun i => (T i).Q) (fun i => (T i).orig) (fun i => (T i).iid)
      (fun i => (T i).bad) (fun i => (T i).event)
      (fun i h j => ((T i).slot j).F.output h) (fun i => (T i).success)
  let U := fun p : RowIndex m => ((T p.1).slot p.2).pull (hZ p.1)
  let slot := fun j : Fin m => U (RowIndex.number m j)
  have before (i : Fin 4) (j k : Fin (sizes m i)) (h : j < k) :
      (U ⟨i,k⟩).F.past ≤ (U ⟨i,j⟩).F.past := by
    change (((T i).slot k).F.pull (hZ i)).past ≤ (((T i).slot j).F.pull (hZ i)).past
    rw [Forecast.pull_past,Forecast.pull_past]
    exact MeasurableSpace.comap_mono ((T i).earlier _ _ h)
  have visible (i : Fin 4) (j k : Fin (sizes m i)) (h : j < k) :
      Measurable[(U ⟨i,j⟩).F.past] (U ⟨i,k⟩).F.output := by
    change Measurable[(((T i).slot j).F.pull (hZ i)).past] (((T i).slot k).F.output ∘ Z i)
    rw [Forecast.pull_past]
    exact observed_pull ((T i).seen _ _ h) (Z i)
  refine ⟨⟨Ω,mΩ,Q,hQ,A,hA,slot,?_,(fun i => (T i).Q.real (T i).bad),
    (fun i => (T i).cost),hunion,(fun i => (T i).record),?_,?_,?_,?_⟩⟩
  · exact RowIndex.count (fun p => (U p).tag) t (fun i => (T i).count)
  · have he (i : Fin 4) :
        (∑ j : Fin (sizes m i), ∫ w, (U ⟨i,j⟩).F.bill w ∂Q) ≤ (T i).cost + 2 := by
      apply le_trans _ (T i).bound
      exact Finset.sum_le_sum (fun j _ => (((T i).slot j).F.pull_bill (hZ i)).le)
    apply le_trans (RowIndex.sum (fun p => ∫ w, (U p).F.bill w ∂Q)).le
    apply (Finset.sum_le_sum (fun i _ => he i)).trans_eq
    rw [Finset.sum_add_distrib]
    simp
    norm_num
  · filter_upwards [hzero] with w hw h
    exact RowIndex.coordinates K L (fun p => (U p).F.output w) (hw h)
  · exact fun _ _ hij h => RowIndex.within
      (fun p q => (U q).F.past ≤ (U p).F.past) before hij h
  · exact fun _ _ hij h => RowIndex.within
      (fun p q => Measurable[(U p).F.past] (U q).F.output) visible hij h

private def Glued.history (G : Glued K σ m t xs a)
    {M : ℝ} (hM : 0 < M) (hf : Measurable f) :
    RowHistory G.Q (fun i w => f ((G.slot i).F.output w))
      (fun i w => ∫ x, Price.truncated M (f x) ∂(G.slot i).F.κ w) M where
  row i := (RowIndex.number m i).1
  past i := (G.slot i).F.past
  sub i := (G.slot i).F.sub
  mono := G.mono
  seen j i h h' := hf.comp (G.seen j i h h')
  predictable i := (G.slot i).F.predictable_mean M hf
  mean i := (G.slot i).F.mean hM hf

private theorem ticket_law {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ σ : Measure X} {Q : Measure Ω} (T : Ticket μ σ Q) (w : Ω) :
    (T.tag = true → T.F.bill w = 0 ∧ T.F.κ w = σ) ∧
    (T.tag ≠ true → 0 ≤ T.F.bill w ∧ T.F.bill w ≤ 1 ∧
      Band μ (1-T.F.bill w) (1+T.F.bill w) (T.F.κ w)) := by
  refine ⟨fun h => T.tagged h w,fun h => ⟨(T.F.bill_bounds w).1,(T.F.bill_bounds w).2,?_⟩⟩
  have hb := T.F.κ_band w
  exact Eq.mp (congrArg (fun ν => Band ν (1-T.F.bill w) (1+T.F.bill w) (T.F.κ w))
    (T.free (Bool.eq_false_iff.mpr h))) hb

/-- The tilted version of Proposition 2, including the filtration needed
for the exponential-price argument. -/
theorem four_of_completed (s : RowPlan P D F B C n)
    (V : Seed K.uniform (K.white L) (sizes n))
    (rows : ∀ i, Nonempty (Completed K.uniform σ (K.white L) (V.ξ i) (sizes n i)
      ⌊F*n/4⌋₊ s.costs (variance P (tilt u) F * n / s.radius^2)))
    (htilt : K.TiltedPrice f u σ) (hf : Measurable f) (hM : 0 < 2.52*Real.sqrt d) :
    Nonempty (K.FourRowSample s f u) := by
  obtain ⟨G⟩ := glue_rows K L V rows
  refine ⟨⟨G.Ω,G.mΩ,G.Q,G.prob,G.A,G.event,(fun i => (G.slot i).F.output),
    (fun i => (G.slot i).F.meas),G.zero,G.q,G.g,G.union_bound,
    (fun i => ⟨_,le_rfl,G.records i⟩),σ,htilt,
    Finset.univ.filter (fun i => (G.slot i).tag = true),G.count,
    (fun i => (G.slot i).F.κ),(fun i => (G.slot i).F.κ_markov),
    (fun i => (G.slot i).F.marginal),(fun i => (G.slot i).F.bill),
    (fun i => (G.slot i).F.bill_int),G.cost,?_,Glued.history K G hM hf⟩⟩
  intro i
  filter_upwards with w
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ticket_law (G.slot i) w

/-- The untilted version of Proposition 2, with conditional upper
bounds valid before the joint failure event is removed. -/
theorem untilted_of_completed (s : RowPlan P D F B C n)
    (V : Seed K.uniform (K.white L) (sizes m))
    (rows : ∀ i, Nonempty (Completed K.uniform K.uniform (K.white L) (V.ξ i)
      (sizes m i) 0 s.costs (0.35 * n / s.radius^2))) :
    Nonempty (K.UntiltedSample s m) := by
  obtain ⟨G⟩ := glue_rows K L V rows
  refine ⟨⟨G.Ω,G.mΩ,G.Q,G.prob,G.A,G.event,(fun i => (G.slot i).F.output),
    (fun i => (G.slot i).F.meas),G.zero,G.q,G.g,G.union_bound,
    (fun i => ⟨_,le_rfl,G.records i⟩),
    (fun i => (G.slot i).F.κ),(fun i => (G.slot i).F.κ_markov),
    (fun i => (G.slot i).F.marginal),(fun i => (G.slot i).F.bill),
    (fun i => (G.slot i).F.bill_int),G.cost,?_⟩⟩
  intro i
  filter_upwards with w S hS
  have h := ticket_law (G.slot i) w
  by_cases ht : (G.slot i).tag = true
  · obtain ⟨hb,hκ⟩ := h.1 ht
    rw [hκ,hb,add_zero,one_mul]
  · exact ((h.2 ht).2.2 S hS).2

end ConvexMix.Body

