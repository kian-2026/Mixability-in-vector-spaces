import PriceExponential
import PriceKernels

/-!
# Explicit proof, from four-row estimates to the certified budgets

On the sample space, E is the common failure event, Y is the candidate
row, m is the sum of the predictable truncated negative means, and W i
is the exponential test statistic of row i. The latter is constructed
from the row histories. Its exponential moment and the exact identity
recombining truncated prices are consequences of the predictive laws.
-/
open MeasureTheory Filter Set
open scoped ENNReal ProbabilityTheory
open ProbabilityTheory
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X}
    {n : ℕ} {E : Set Ω}

def excess (M x : ℝ) : ℝ := max (max (-x) 0 - M) 0

theorem excess_cost {M : ℝ} {f : X → ℝ} (hf : Integrable (fun x => excess M (f x)) ν)
    (ht : (∫ x, excess M (f x) ∂ν) ≤ 1/20000)
    (Y : Fin n → Ω → X) (hy : ∀ i, Measurable (Y i))
    (hd : ∀ i, μ.map (Y i) ≤ ENNReal.ofReal 2 • ν) :
    Integrable (fun w => ∑ i, excess M (f (Y i w))) μ ∧
    (∫ w, ∑ i, excess M (f (Y i w)) ∂μ) ≤ n * 0.0001 := by
  have hi := hf.smul_measure (ENNReal.ofReal_ne_top (r := 2))
  have hi' (i) := (hi.mono_measure (hd i)).comp_measurable (hy i)
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hi' i),?_⟩
  rw [integral_finsetSum Finset.univ (f := fun i w => excess M (f (Y i w))) (fun i _ => hi' i)]
  have he (i) : (∫ w, excess M (f (Y i w)) ∂μ) ≤ 0.0001 := by
    rw [← integral_map (hy i).aemeasurable (hi.mono_measure (hd i)).aestronglyMeasurable]
    apply (integral_mono_measure (f := fun x => excess M (f x)) (hd i) (Eventually.of_forall fun _ => le_max_right _ _) hi).trans
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans
  simp

/-- Success and failure are compared on the same sample. The statistic
is evaluated only on E, without conditioning the law on success. -/
theorem loss_account {M : ℝ} (hE : MeasurableSet E)
    (x : Fin n → Ω → ℝ) (m : Ω → ℝ) (W : Fin 4 → Ω → ℝ)
    (hx : Integrable (fun w => ∑ i, x i w) μ) (hm : Integrable m μ)
    (hw : ∀ i, Integrable (W i) μ)
    (he : Integrable (fun w => ∑ i, excess M (x i w)) μ)
    (hs : ∀ᵐ w ∂μ, w ∉ E → 0 ≤ ∑ i, x i w)
    (hc : ∀ᵐ w ∂μ, (∑ i, min (max (-x i w) 0) M) ≤
      1.49 * m w + M/0.75 * ∑ i, W i w) :
    0 ≤ (∫ w, ∑ i, x i w ∂μ) + (∫ w, ∑ i, excess M (x i w) ∂μ) +
      (1.49 * ∫ w in E, m w ∂μ) + M/0.75 * (∑ i, ∫ w in E, W i w ∂μ) := by
  have hw' := integrable_finsetSum Finset.univ (fun i _ => hw i)
  have h1 := (hm.const_mul (1.49:ℝ)).indicator hE
  have h2 := (hw'.const_mul (M/0.75)).indicator hE
  have hxe : Integrable (fun w => (∑ i, x i w) + (∑ i, excess M (x i w))) μ := hx.add he
  have hxe1 : Integrable (fun w => (∑ i, x i w) + (∑ i, excess M (x i w)) + E.indicator (fun z => 1.49 * m z) w) μ := hxe.add h1
  rw [← integral_finsetSum Finset.univ (f := W) (fun i _ => (hw i).integrableOn),
    ← integral_const_mul, ← integral_const_mul, ← integral_indicator hE, ← integral_indicator hE,
    ← integral_add hx he, ← integral_add hxe h1, ← integral_add hxe1 h2]
  apply integral_nonneg_of_ae
  filter_upwards [hs,hc] with w hs' hc'
  by_cases h : w ∈ E
  · simp only [Set.indicator_of_mem h,Pi.zero_apply]
    have hh : 0 ≤ ∑ i, (x i w + excess M (x i w) + min (max (-x i w) 0) M) := by
      refine Finset.sum_nonneg fun i _ => ?_
      unfold excess
      have hle := le_max_left (-x i w) 0
      rcases le_total (max (-x i w) 0) M with h₀|h₀
      · rw [min_eq_left h₀,max_eq_right (sub_nonpos.mpr h₀)]
        linarith
      · rw [min_eq_right h₀,max_eq_left (sub_nonneg.mpr h₀)]
        linarith
    simp only [Finset.sum_add_distrib] at hh
    linarith
  · simp only [Set.indicator_of_notMem h,Pi.zero_apply,add_zero]
    exact add_nonneg (hs' h) (Finset.sum_nonneg fun _ _ => le_max_right _ _)

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price ConvexMix.Schedule
variable {n d D : ℕ} {P F B C u : ℝ} {K : Body d} {f : K.K → ℝ}

/-- Remaining stochastic input. The predictable slot laws and the within-row histories
precede the common event estimate. The exponential tests and all their
moment estimates are constructed below. -/
structure FourRowSample (K : Body d) (s : RowPlan P D F B C n) (f : K.K → ℝ) (u : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  E : Set Ω
  event : MeasurableSet E
  Y : Fin n → Ω → K.K
  meas : ∀ i, Measurable (Y i)
  sum_zero : ∀ᵐ w ∂μ, w ∉ E → ∀ j, ∑ i, K.coords j (Y i w) = 0
  q : Fin 4 → ℝ
  g : Fin 4 → ℝ
  union_bound : μ.real E ≤ ∑ i, q i
  records : ∀ i, ∃ a ≤ variance P (ConvexMix.tilt u) F * n / s.radius^2,
    Record s.costs a (q i) (g i)
  σ : Measure K.K
  tilt : K.TiltedPrice f u σ
  J : Finset (Fin n)
  count : J.card = 4*⌊F*n/4⌋₊
  κ : Fin n → ProbabilityTheory.Kernel Ω K.K
  markov : ∀ i, IsMarkovKernel (κ i)
  marginal : ∀ i, κ i ∘ₘ μ = μ.map (Y i)
  b : Fin n → Ω → ℝ
  bi : ∀ i, Integrable (b i) μ
  cost : (∑ i, ∫ w, b i w ∂μ) ≤ (∑ i, g i)+8
  law : ∀ i, ∀ᵐ w ∂μ,
      (i ∈ J → b i w = 0 ∧ κ i w = σ) ∧
      (i ∉ J → 0 ≤ b i w ∧ b i w ≤ 1 ∧ Band K.uniform (1-b i w) (1+b i w) (κ i w))
  history : RowHistory μ (fun i w => f (Y i w))
    (fun i w => ∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂κ i w) (2.52*Real.sqrt d)

set_option maxHeartbeats 1000000 in
theorem sample_budget {s : RowPlan P D F B C n}
    (hD : 0 < D) (hDd : D ≤ d) (hn : d+1 ≤ n)
    (hP : 0 ≤ P) (hF : 0 ≤ F) (hB : 0 < B) (hC : 0 ≤ C)
    (hf : K.NormalizedPrice n f) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (A : K.FourRowSample s f u)
    (ht : (∫ x, excess (2.52*Real.sqrt d) (f x) ∂K.uniform) ≤ 1/20000)
    (b Q p L : ℝ) (hub : u ≤ b) (hQ : ConvexMix.tilt u ≤ Q)
    (hp₀ : 4*variance P Q F*D/B^2 ≤ p) (hp : 0 < p) (hp' : p < 1/3)
    (hL : Real.log (1/p) ≤ L) :
    0 ≤ budget P D F C b Q p L := by
  let mΩ := A.mΩ
  have := A.prob
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have ht0 : 0 ≤ ConvexMix.tilt u :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu')) (by positivity)
  have hQ0 := ht0.trans hQ
  have hv : 0 ≤ variance P Q F := by unfold variance; positivity
  have hvar : variance P (ConvexMix.tilt u) F ≤ variance P Q F := by
    unfold variance
    gcongr
  have hrec (i) : ∃ a ≤ variance P Q F * n / s.radius^2, Record s.costs a (A.q i) (A.g i) := by
    obtain ⟨a,ha,hr⟩ := A.records i
    exact ⟨a,ha.trans (by gcongr),hr⟩
  have hdn : D ≤ n := by omega
  obtain ⟨hq,hg⟩ := s.four hD hdn hB hv hrec
  have he := A.union_bound.trans (hq.trans hp₀)
  obtain ⟨hdom,S,_,hz,_,_⟩ := slots_of_kernels hf.1 hu hu' A.tilt A.J A.count A.κ
    A.markov A.meas A.marginal A.b A.bi A.cost A.law
  let z := fun i w => ∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂A.κ i w
  let m := fun w => ∑ i, z i w
  have hzi (i) : Integrable (z i) A.μ := by
    have h := S.zi i
    rw [hz] at h
    exact h
  have hd0 : 0 < d := hD.trans_le hDd
  have hM : 0 < 2.52*Real.sqrt d := by positivity
  have hm (i) : Measurable (fun w => f (A.Y i w)) :=
    hf.1.measurable.comp (A.meas i)
  have hwi := A.history.score_int hM hm
  have hmg := A.history.moment hM hm
  have hr := failure_loss_sum A.event he hp hp' hL hwi
    (fun i => (hmg i).1) (fun i => (hmg i).2)
  have hclip := A.history.recombine hM (m := m) (Eventually.of_forall fun _ => rfl)
  have hmi : Integrable m A.μ := integrable_finsetSum Finset.univ (fun i _ => hzi i)
  have hfn : Integrable (fun x => excess (2.52*Real.sqrt d) (f x)) K.uniform :=
    ((((hf.1.neg.max continuous_const).sub continuous_const).max continuous_const :
      Continuous (fun x => max (max (-f x) 0 - 2.52*Real.sqrt d) 0))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  obtain ⟨hxi,hxe⟩ := excess_cost hfn ht A.Y A.meas hdom
  have hs : ∀ᵐ w ∂A.μ, w ∉ A.E → 0 ≤ ∑ i, f (A.Y i w) := by
    filter_upwards [A.sum_zero] with w hw h
    exact (hf.2.2.2.2 ⟨fun i => A.Y i w,hw h⟩).le
  have hfi : Integrable f K.uniform :=
    hf.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (i) := ((hfi.smul_measure ENNReal.ofReal_ne_top).mono_measure
    (hdom i)).comp_measurable (A.meas i)
  have ha := loss_account A.event (fun i w => f (A.Y i w)) m A.history.W
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) hmi hwi hxi hs (hclip.mono fun _ h => h.le)
  have hl := (Real.log_nonneg ((one_le_div hp).mpr (by linarith))).trans hL
  have hc := S.sum hf A.event hi
  apply assemble (d := d) (n := n) (t := ↑⌊F*n/4⌋₊) (by positivity)
    (by exact_mod_cast hdn) (by exact_mod_cast (show d ≤ n by omega)) hv hC hF hu hub
    measureReal_nonneg he hp hl (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _) hg hr
  dsimp only [m,z] at ha hc
  linarith only [ha,hxe,hc]

end ConvexMix.Body
