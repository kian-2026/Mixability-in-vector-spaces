import FinishRow
import InitialCharge
import AssembleRows
import TheoremTwo

/-! Both four-row laws from a seed and spectral gap, including all
measurable histories consumed by the price estimates. -/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Schedule
variable {d D n l t m : ℕ} {P Q F B C : ℝ} (K : Body d)
  (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem build_completed (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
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
    Nonempty (Completed K.uniform σ (K.white L) ξ l t s.costs (variance P Q F*n/s.radius^2)) := by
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
  exact T.complete hσ hμ hi (by positivity) hdt (by unfold j; omega)

theorem tilted_from_seed (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995)
    (hn : d+1 ≤ n) (s : RowPlan P D F B C n) (V : Seed K.uniform (K.white L) (sizes n))
    {f : K.K → ℝ} (hf : K.NormalizedPrice n f) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    {σ : Measure K.K} (hσ : K.TiltedPrice f u σ) :
    Nonempty (K.FourRowSample s f u) := by
  have : IsProbabilityMeasure σ := hσ.1
  obtain ⟨π,hπ,hμ,hν,hz,hc⟩ := K.initial_tilt L (by omega) hp hP hu hu' hσ
  have hd' : 0 < d := by omega
  apply K.four_of_completed L s V _ hσ hf.1.measurable (by positivity)
  intro i
  have ht := Nat.floor_le (show 0 ≤ F*n/4 by positivity)
  have hl := s.space (l := sizes n i) (j := ⌊F*n/4⌋₊) (by omega) hF'
    (Or.inl ⟨sizes_floor n i,ht⟩)
  exact K.build_completed L (by omega) hi hp hP s (by omega) (V.finite i) (V.second i)
    hμ hν hz hc ht hl.2

theorem untilted_from_seed (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hF' : 1-F ≤ 0.995) (hn : d+1 ≤ n) (s : RowPlan P D F B C n)
    (hm : 0.995*(n:ℝ) ≤ m) (V : Seed K.uniform (K.white L) (sizes m)) :
    Nonempty (K.UntiltedSample s m) := by
  obtain ⟨π,hπ,hμ,hν,hz,hc⟩ := K.initial_diag L P
  apply K.untilted_of_completed L s V
  intro i
  have ht : ((0:ℕ):ℝ) ≤ F*n/4 := by
    have hF : 0 ≤ F := by linarith
    simp only [Nat.cast_zero]
    positivity
  have hl := s.space (l := sizes m i) (j := 0) (by omega) hF'
    (Or.inr ⟨by linarith [sizes_floor m i],rfl⟩)
  simpa only [variance,mul_zero,zero_mul,zero_div,add_zero] using
    K.build_completed L (by omega) hi hp hP s (by omega) (V.finite i) (V.second i)
      hμ hν hz hc ht hl.2

end ConvexMix.Body
