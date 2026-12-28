import Port435
import PriceKernels
import RepeatedCut
import ScheduleRows

/-!
# The untilted four-row law on a centroid cut

Each predictive upper bound is integrated before the failure event
is discarded. Normalization therefore costs only the reciprocal of
the success probability, with no independence requirements.
-/
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body
open ConvexMix.Price ConvexMix.Schedule
variable {n m d D : ℕ} {P F B C : ℝ} {K Q : Body d}

/-- Input to the untilted part of Proposition 2. The selected row may fail.
In particular the predicted laws here are unconditional on its success. -/
structure UntiltedSample (Q : Body d) (s : RowPlan P D F B C n) (m : ℕ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  E : Set Ω
  event : MeasurableSet E
  Y : Fin m → Ω → Q.K
  meas : ∀ i, Measurable (Y i)
  sum_zero : ∀ᵐ w ∂μ, w ∉ E → ∀ j, ∑ i, Q.coords j (Y i w) = 0
  q : Fin 4 → ℝ
  g : Fin 4 → ℝ
  union_bound : μ.real E ≤ ∑ i, q i
  records : ∀ i, ∃ a ≤ 0.35 * n / s.radius^2, Record s.costs a (q i) (g i)
  κ : Fin m → ProbabilityTheory.Kernel Ω Q.K
  markov : ∀ i, IsMarkovKernel (κ i)
  marginal : ∀ i, κ i ∘ₘ μ = μ.map (Y i)
  b : Fin m → Ω → ℝ
  bi : ∀ i, Integrable (b i) μ
  cost : (∑ i, ∫ w, b i w ∂μ) ≤ (∑ i, g i)+8
  law : ∀ i, ∀ᵐ w ∂μ, ∀ S, MeasurableSet S →
    (κ i w).real S ≤ (1+b i w)*Q.uniform.real S

def UntiltedEstimates (K : Body d) (P : ℝ) (D : ℕ) (F B C : ℝ) : Prop :=
  ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ s : RowPlan P D F B C n,
    ∀ m : ℕ, 0.995*(n:ℝ) ≤ m → m ≤ n →
    ∀ Q : Body d, Q.K ⊆ K.K → Nonempty (Q.UntiltedSample s m)

theorem predictive_upper {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → X}
    {κ : ProbabilityTheory.Kernel Ω X} [IsMarkovKernel κ]
    {b : Ω → ℝ} {ν : Measure X} (hm : Measurable Y) (hk : κ ∘ₘ μ = μ.map Y)
    (hb : Integrable b μ) (hl : ∀ᵐ w ∂μ, ∀ S, MeasurableSet S →
    (κ w).real S ≤ (1+b w)*ν.real S) {S : Set X} (hs : MeasurableSet S) :
    μ.real (Y ⁻¹' S) ≤ (1+∫ w, b w ∂μ)*ν.real S := by
  have := ConvexMix.probability_map (μ := μ) hm.aemeasurable
  have hi := (integrable_const (μ := μ.map Y) (1:ℝ)).indicator hs
  obtain ⟨h1,h2⟩ := tower_of_kernel hm hk hi
  have he := integral_mono_ae h1 (((integrable_const (1:ℝ)).add hb).mul_const (ν.real S))
    (by
      filter_upwards [hl] with w hw
      simpa only [integral_indicator_const _ hs,smul_eq_mul,mul_one,Pi.add_apply] using hw S hs)
  simp only [Pi.add_apply] at he
  rw [← h2, ← integral_map hm.aemeasurable hi.aestronglyMeasurable,
    integral_indicator_const _ hs,smul_eq_mul,mul_one,Measure.real_def,Measure.map_apply hm hs,
    integral_mul_const,integral_add (integrable_const _) hb,integral_const,
    probReal_univ,one_smul] at he
  exact he

private theorem success_budget {a m p : ℝ} (hm : 0 < m) (hp : 0 < 1-p)
    (h : (1+a/m)/(1-p) < 1.08) : (1-p)⁻¹*(m+a) ≤ m*1.08 := by
  rw [← div_eq_inv_mul, div_le_iff₀ hp]
  rw [div_lt_iff₀ hp, ← lt_sub_iff_add_lt', div_lt_iff₀ hm] at h
  linarith

/-- The law of the zero-sum row on the original sample space, conditioned
on success. The subtype also discards any null exceptional configurations. -/
theorem UntiltedSample.partners {s : RowPlan P D F B C n}
    (A : Q.UntiltedSample s m) (hD : 0 < D) (hn : D ≤ n) (hB : 0 < B) (hC : 0 ≤ C)
    (cap : PartnerCap D B C) (hm : 0.995*(n:ℝ) ≤ m) :
    ∃ q : Measure (Row Q.coords m), IsProbabilityMeasure q ∧
    ∀ S, MeasurableSet S → ∑ i, q.real (ev i ⁻¹' S) ≤ (m:ℝ)*1.08*Q.uniform.real S := by
  let mΩ := A.mΩ
  have := A.prob
  obtain ⟨hp,hh⟩ := s.partners hD hn hB hC cap hm A.union_bound A.records
  have hm' : 0 < (m:ℝ) := by
    have hn' : 0 < n := hD.trans_le hn
    exact lt_of_lt_of_le (by positivity) hm
  have hbound := success_budget hm' hp hh
  let Y : A.Ω → Fin m → Q.K := fun w i => A.Y i w
  have my : Measurable Y := Measurable.of_eval A.meas
  let S := A.Eᶜ ∩ Y ⁻¹' success Q.coords m
  have hs : MeasurableSet S := A.event.compl.inter ((success_measurable Q.reg).preimage my)
  have hmass : A.μ.real S = 1 - A.μ.real A.E := by
    have he : S =ᵐ[A.μ] A.Eᶜ := by
      filter_upwards [A.sum_zero] with w hw
      exact propext ⟨fun h => h.1, fun h => ⟨h,hw h⟩⟩
    rw [← probReal_univ (μ := A.μ), ← measureReal_compl A.event, Measure.real_def,
      measure_congr he]
    rfl
  let R : S → Row Q.coords m := fun w => ⟨Y w,w.property.2⟩
  have mr : Measurable R := (my.comp measurable_subtype_coe).subtype_mk
  let p := 1 - A.μ.real A.E
  let L := (A.μ.comap (Subtype.val : S → A.Ω)).map R
  let q := ENNReal.ofReal p⁻¹ • L
  have qval (T) (ht : MeasurableSet T) :
      q.real T = p⁻¹ * A.μ.real (Subtype.val '' (R ⁻¹' T)) := by
    simp only [q,L,Measure.real_def,Measure.smul_apply,smul_eq_mul,Measure.map_apply mr ht,
      (MeasurableEmbedding.subtype_coe hs).comap_apply,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ p⁻¹ from inv_nonneg.mpr hp.le)]
  refine ⟨q, ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩, ?_⟩
  · change q.real univ = 1
    rw [qval _ MeasurableSet.univ,preimage_univ,image_univ,Subtype.range_coe,hmass]
    exact inv_mul_cancel₀ hp.ne'
  intro T ht
  have hslot (i : Fin m) : q.real (ev i ⁻¹' T) ≤
      p⁻¹ * ((1+∫ w, A.b i w ∂A.μ)*Q.uniform.real T) := by
    have := A.markov i
    rw [qval _ ((mev i) ht)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
    apply le_trans _ (predictive_upper (A.meas i) (A.marginal i) (A.bi i) (A.law i) ht)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro _ ⟨w,hw,rfl⟩
    exact hw
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hslot i).trans
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_one,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right A.cost _) (inv_nonneg.mpr hp.le)) hbound

theorem cutPartners_of_samples (hD : 0 < D) (hd : D ≤ d) (hB : 0 < B) (hC : 0 ≤ C)
    (cap : PartnerCap D B C)
    (plans : ∀ n ≥ D, Nonempty (RowPlan P D F B C n))
    (rows : K.UntiltedEstimates P D F B C) : K.CutPartners := by
  intro n hn hn' m hm hm' Q hQ
  obtain ⟨s⟩ := plans n (by omega)
  obtain ⟨A⟩ := rows n hn hn' s m hm hm' Q hQ
  exact A.partners hD (by omega) hB hC cap hm

end ConvexMix.Body
