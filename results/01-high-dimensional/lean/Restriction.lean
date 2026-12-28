import Estimates

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

def success (c : Fin d → X → ℝ) (n : ℕ) : Set (Fin n → X) :=
  {v | ∀ j, ∑ i, c j (v i) = 0}

theorem success_measurable (hc : Regular c) : MeasurableSet (success c n) := by
  unfold success
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    (Finset.measurable_fun_sum (f := fun (i : Fin n) (v : Fin n → X) => c j (v i)) Finset.univ
      (fun i _ => (hc j).1.comp (measurable_pi_apply i))) measurable_const

def avg (L : Measure (Fin n → X)) : Measure X :=
  ENNReal.ofReal (1/(n:ℝ)) • ∑ i : Fin n, L.map (fun v => v i)

instance avg_finite (L : Measure (Fin n → X)) [IsFiniteMeasure L] :
    IsFiniteMeasure (avg L) := by
  constructor
  unfold avg
  rw [Measure.smul_apply, smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))

theorem avg_real (L : Measure (Fin n → X)) [IsFiniteMeasure L] (s : Set X) (hs : MeasurableSet s) :
    (avg L).real s = (∑ i : Fin n, L.real ((fun v => v i) ⁻¹' s)) / n := by
  unfold avg
  rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [Measure.map_apply (measurable_pi_apply (X := fun _ : Fin n => X) _) hs, Measure.real_def]
  ring

theorem avg_mass (L : Measure (Fin n → X)) [IsFiniteMeasure L] (hn : 0 < n) :
    (avg L).real univ = L.real univ := by
  rw [avg_real L univ MeasurableSet.univ]
  simp only [preimage_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Quantitative form of the input on the full configuration space.
Only the probability of failure and the unconditioned marginal are constrained. -/
def Raw (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b δ : ℝ) : Prop :=
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
    ∃ L : Measure (Fin n → X), IsProbabilityMeasure L ∧
      ((n:ℝ)-1)^2 * L.real (success c n)ᶜ ≤ δ^2 ∧ Close μ δ (avg L) t

theorem restrict_raw {μ : Measure X} {a b δ : ℝ} (hn : 0 < n) (hc : Regular c)
    (h : Raw c n μ a b δ) : Candidate c n μ a b δ := by
  intro t ht hct bt
  obtain ⟨L, hL, hp, he⟩ := h t ht hct bt
  let f : Row c n → Fin n → X := Subtype.val
  let P := L.comap f
  let F := L.restrict (success c n)ᶜ
  have hs := success_measurable (n := n) hc
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hs
  have hr : range f = success c n := Subtype.range_coe
  have hP : IsFiniteMeasure P := by
    constructor
    rw [show P = L.comap f by rfl, hf.comap_apply]
    exact measure_lt_top _ _
  have split : P.map f + F = L := by
    unfold P F
    rw [hf.map_comap, hr, Measure.restrict_add_restrict_compl hs]
  have add (s : Set X) (hms : MeasurableSet s) :
      (avg L).real s = marg P s + (avg F).real s := by
    rw [avg_real _ s hms, avg_real _ s hms, marg, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← split, Measure.real_def, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply hf.measurable ((measurable_pi_apply i) hms)]
    rfl
  have pr : IsProbabilityMeasure (avg L) := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    change (avg L).real univ = 1
    rw [avg_mass L hn, Measure.real_def, measure_univ, ENNReal.toReal_one]
  refine ⟨P, avg L, avg F, hP, pr, ?_, ?_, ?_, he, fun s hs' => by linarith [add s hs']⟩
  · refine Measure.le_iff.mpr (fun s hs' => ?_)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (avg F).real s ≤ (avg L).real s
    rw [add s hs']
    exact le_add_of_nonneg_left (div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg)
      (by positivity))
  · have hh := add univ MeasurableSet.univ
    have hh' : marg P univ = P.real univ := by
      simp only [marg, preimage_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hh', show (avg L).real univ = 1 by simp [Measure.real_def]] at hh
    linarith
  · rw [avg_mass F hn]
    simpa only [F, Measure.real_def, Measure.restrict_apply_univ] using hp

theorem high_from_raw {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (family : ∀ d, Set (Model d)) (u : ℕ → ℝ) (hlim : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, 0 < u d ∧ ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      Raw K.c k K.μ a b (u d) ∧ Partners K.c k K.μ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K ∈ family d, ∀ ν : Measure K.X,
      IsProbabilityMeasure ν → Centered K.c ν → Band K.μ a b ν →
      ∀ n ≥ d+1, Mix K.c n ν := by
  apply high_from_estimates ha hab hC family u hlim
  filter_upwards [h] with d hd
  refine ⟨hd.1, fun K hK k hk hk' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hd.2 K hK k hk hk'
  exact ⟨restrict_raw (by omega) K.reg h₁, h₂⟩
end ConvexMix
