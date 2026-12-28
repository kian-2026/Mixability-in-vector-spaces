import VolumeRows
import FirstTilt
import RecoverContrast

/-!
# Proposition 2 before flattening the four rows

The two cases use one statement. Each row has its own history, exactly
t marked positions, and the unmarked positions have bounded density
increments. The failure event can be taken to be the set of nonzero
output sums, so the zero-sum statement is pointwise on its complement.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open Schedule ConvexMix.Group

variable {d n m t D : ℕ} {B C P F Q : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

namespace Schedule.Ticket

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ σ : Measure X} {ρ : Measure Ω} (T : Ticket μ σ ρ)

/-- The recorded prediction is a conditional distribution on every
bounded measurable test, and its cost is predictable. -/
theorem conditional [IsProbabilityMeasure ρ] :
    Measurable[T.F.past] T.F.bill ∧
    ∀ (f : X → ℝ) (M : ℝ), Measurable f → (∀ x, ‖f x‖ ≤ M) →
      (fun w => ∫ x, f x ∂T.F.κ w) =ᵐ[ρ] ρ[fun w => f (T.F.output w) | T.F.past] :=
  ⟨T.F.predictable,fun _ _ hf hb => T.F.test_mean hf hb⟩

/-- In an unmarked slot, extract the centred Radon–Nikodym increment
at each history with the asserted essential bound. -/
theorem increment [MetricSpace X] [BorelSpace X] [CompactSpace X]
    [IsProbabilityMeasure μ] (h : T.tag = false) (w : Ω) :
    0 ≤ T.F.bill w ∧ T.F.bill w ≤ 1 ∧
    ∃ g : X → ℝ, Measurable g ∧ (∫ x, g x ∂μ) = 0 ∧
      (∀ᵐ x ∂μ, |g x| ≤ T.F.bill w) ∧
      T.F.κ w = μ.withDensity (fun x => ENNReal.ofReal (1+g x)) := by
  obtain ⟨h0,h1⟩ := T.F.bill_bounds w
  have hb : Band μ (1-T.F.bill w) (1+T.F.bill w) (T.F.κ w) :=
    Eq.mp (congrArg (fun ν => Band ν (1-T.F.bill w) (1+T.F.bill w) (T.F.κ w))
      (T.free h)) (T.F.κ_band w)
  obtain ⟨g,hm,hg,ha,_,he⟩ := DensityPath.recover_contrast h0 h1 hb
    (DensityPath.contrast_of_band h0 h0 h1 hb).1
  exact ⟨h0,h1,g,hm,hg,ha,he⟩

end Schedule.Ticket

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- Chronological indices within each row. The costs of the marked
positions are identically zero, so the sum is precisely the unmarked sum. -/
structure PredictiveRows (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : Measure K.K) (m t D : ℕ) (V B C N : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  ρ : Measure Ω
  prob : IsProbabilityMeasure ρ
  ticket : ∀ i : Fin 4, Fin (sizes m i) → Ticket K.uniform σ ρ
  count : ∀ i, (Finset.univ.filter fun j => (ticket i j).tag = true).card = t
  initial : ∀ i j, (ticket i j).tag = true ↔ j.val < t
  earlier : ∀ i j k, j < k → (ticket i j).F.past ≤ (ticket i k).F.past
  seen : ∀ i j k, j < k → Measurable[(ticket i k).F.past] (ticket i j).F.output
  failure : Set Ω
  measurable : MeasurableSet failure
  zero : ∀ w ∉ failure,
    (∑ i, ∑ j, K.white L ((ticket i j).F.output w)) = 0
  chance : ρ.real failure ≤ 4*V*D/B^2
  cost : (∑ i, ∑ j, ∫ w, (ticket i j).F.bill w ∂ρ) ≤ 4*C*Real.sqrt (V*N)+8

attribute [local instance] PredictiveRows.mΩ PredictiveRows.prob

private theorem build_first {l : ℕ} (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (s : RowPlan P D F B C n) (hdn : d ≤ n)
    {ξ : Measure E} [IsProbabilityMeasure ξ] (hS : MemLp id 2 ξ)
    (ho : (∫ x, ‖x‖^2 ∂ξ)/4 ≤ 0.35*d)
    {σ : Measure K.K} [IsProbabilityMeasure σ]
    {π : Measure (K.K × K.K)} [IsProbabilityMeasure π]
    (hμ : π.fst = K.uniform) (hσ : π.snd = σ)
    (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P*Q)
    (ht : (t:ℝ) ≤ F*n/4) (hl : s.costs.length + t + 2 ≤ l) :
    ∃ U : Completed K.uniform σ (K.white L) ξ l t s.costs (variance P Q F*n/s.radius^2),
      ∀ i k : Fin l, i < k → (U.slot i).tag = true → (U.slot k).tag = true := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : StandardBorelSpace (Fin t → K.K × K.K) := inferInstance
  let j := l - (s.costs.length + t + 2)
  have : StandardBorelSpace (E × (Fin j → K.K)) := inferInstance
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdt : (d:ℝ)*(1/n) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one hn).mpr (by exact_mod_cast hdn)
  have hb := K.start_charge L j s.radius hz hc hS ho hdn ht
  obtain ⟨T⟩ := Route.run K L hd hi hp hP s.steps (Initial.Q ξ K.uniform π j t)
    (startShift K L) Transcript.pre_m hb
  exact T.first_complete hσ hμ hi (by positivity) hdt (by unfold j; omega)

set_option maxHeartbeats 800000 in
theorem proposition2_rows (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hn : d+1 ≤ n) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B)
    (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995) (s : RowPlan P D F B C n)
    {σ : Measure K.K} [IsProbabilityMeasure σ] {π : Measure (K.K × K.K)}
    [IsProbabilityMeasure π] (hμ : π.fst = K.uniform) (hσ : π.snd = σ)
    (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P*Q)
    (hQ : 0 ≤ Q) (hm : 0.995*(n:ℝ) ≤ m)
    (ht : (m = n ∧ (t:ℝ) ≤ F*n/4) ∨ t = 0) :
    Nonempty (K.PredictiveRows L σ m t D (variance P Q F) B C n) := by
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hn' : (9000:ℝ) ≤ n := by exact_mod_cast (show 9000 ≤ n by omega)
  have hm' : (8000:ℝ) ≤ m := by linarith
  obtain ⟨V⟩ := seed_of_transport K L (by omega) hi (K.volume_transport L (by omega) hi)
    (m := m) (by exact_mod_cast hm')
  have ht' : (t:ℝ) ≤ F*n/4 := by
    rcases ht with h|rfl
    · exact h.2
    · rw [Nat.cast_zero]; positivity
  have hl i := s.space (l := sizes m i) (j := t) (by omega) hF'
    (by
      rcases ht with ⟨rfl,h⟩|h
      · exact Or.inl ⟨sizes_floor _ i,h⟩
      · exact Or.inr ⟨by linarith [sizes_floor m i],h⟩)
  have ht0 := fun i => K.build_first L (by omega) hi hp hP s
    (by omega) (V.finite i) (V.second i) hμ hσ hz hc ht' (hl i).2
  choose T first using ht0
  obtain ⟨Ω,mΩ,ρ,Z,A,hρ,hZ,_,hunion,hzero⟩ :=
    V.simultaneous (H := fun i => (T i).H)
      (fun i => (T i).Q) (fun i => (T i).orig) (fun i => (T i).iid)
      (fun i => (T i).bad) (fun i => (T i).event)
      (fun i h j => ((T i).slot j).F.output h) (fun i => (T i).success)
  let U := fun (i : Fin 4) (j : Fin (sizes m i)) => ((T i).slot j.rev).pull (hZ i)
  let S := fun w => ∑ i, ∑ j, K.white L ((U i j).F.output w)
  have hv : 0 ≤ variance P Q F := by unfold variance; positivity
  obtain ⟨he,hg⟩ := s.four hD (by omega) hB hv (fun i => ⟨_,le_rfl,(T i).record⟩)
  refine ⟨⟨Ω,mΩ,ρ,hρ,U,?_,?_,?_,?_,{w | S w ≠ 0},?_,fun _ h => not_not.mp h,?_,?_⟩⟩
  · intro i
    rw [Finset.card_filter]
    exact (Equiv.sum_comp (Fin.revPerm (n := sizes m i))
      (fun j => if ((T i).slot j).tag = true then 1 else 0)).trans
      (by rw [← Finset.card_filter]; exact (T i).count)
  · intro i
    apply tags_first
    · exact fun j k hjk => first i k.rev j.rev (Fin.rev_lt_rev.mpr hjk)
    · rw [Finset.card_filter]
      exact (Equiv.sum_comp (Fin.revPerm (n := sizes m i))
        (fun j => if ((T i).slot j).tag = true then 1 else 0)).trans
        (by rw [← Finset.card_filter]; exact (T i).count)
  · intro i j k hjk
    change (((T i).slot j.rev).F.pull (hZ i)).past ≤ (((T i).slot k.rev).F.pull (hZ i)).past
    rw [Forecast.pull_past, Forecast.pull_past]
    exact MeasurableSpace.comap_mono ((T i).earlier _ _ (Fin.rev_lt_rev.mpr hjk))
  · intro i j k hjk
    change Measurable[(((T i).slot k.rev).F.pull (hZ i)).past]
      (((T i).slot j.rev).F.output ∘ Z i)
    rw [Forecast.pull_past]
    exact observed_pull ((T i).seen _ _ (Fin.rev_lt_rev.mpr hjk)) (Z i)
  · have hy : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
    have hs : Measurable S := Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => hy.measurable.comp (U i j).F.meas
    exact (hs (measurableSet_singleton (0:E))).compl
  · apply le_trans _ (hunion.trans he)
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [hzero] with w hw h
    by_contra ha
    apply h
    apply Eq.trans _ (hw ha)
    exact Finset.sum_congr rfl (fun i _ => Equiv.sum_comp Fin.revPerm
      (fun j => K.white L (((T i).slot j).F.output (Z i w))))
  · apply le_trans _ hg
    have ha (i : Fin 4) : (∑ j, ∫ w, (U i j).F.bill w ∂ρ) ≤ (T i).cost + 2 := by
      apply le_trans _ (T i).bound
      apply le_trans _ (Equiv.sum_comp Fin.revPerm
        (fun j => ∫ w, ((T i).slot j).F.bill w ∂(T i).Q)).le
      exact Finset.sum_le_sum (fun j _ => (((T i).slot j.rev).F.pull_bill (hZ i)).le)
    apply (Finset.sum_le_sum (fun i _ => ha i)).trans_eq
    rw [Finset.sum_add_distrib]
    simp
    norm_num

theorem proposition2_tilted_rows (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hn : d+1 ≤ n) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B)
    (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995) (s : RowPlan P D F B C n)
    {σ : Measure K.K} [IsProbabilityMeasure σ] {π : Measure (K.K × K.K)}
    [IsProbabilityMeasure π] (hμ : π.fst = K.uniform) (hσ : π.snd = σ)
    (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P*Q)
    (hQ : 0 ≤ Q) :
    Nonempty (K.PredictiveRows L σ n ⌊F*n/4⌋₊ D (variance P Q F) B C n) :=
  K.proposition2_rows L hd hi hp hP hn hD hDd hB hF hF' s hμ hσ hz hc hQ
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Or.inl ⟨rfl,Nat.floor_le (by positivity)⟩)

theorem proposition2_untilted_rows (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hn : d+1 ≤ n) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B)
    (hF' : 1-F ≤ 0.995) (s : RowPlan P D F B C n) (hm : 0.995*(n:ℝ) ≤ m) :
    Nonempty (K.PredictiveRows L K.uniform m 0 D 0.35 B C n) := by
  obtain ⟨π,hπ,hμ,hσ,hz,hc⟩ := K.initial_diag L P
  simpa only [variance,mul_zero,zero_mul,zero_div,add_zero] using
    K.proposition2_rows L hd hi hp hP hn hD hDd hB (by linarith) hF' s hμ hσ hz hc
      le_rfl hm (Or.inr (rfl : (0:ℕ) = 0))

end Body
end ConvexMix
