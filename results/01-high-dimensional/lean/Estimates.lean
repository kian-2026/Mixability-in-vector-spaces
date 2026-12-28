import Repair

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

variable {μ β : Measure X} {δ B C r a b : ℝ} {H : X → ℝ}

/-- A fixed-scale Young inequality suffices instead of extracting a square root
of the failed mass. This also covers zero failed mass without division by p. -/
theorem depth_cost [IsFiniteMeasure β] (hδ : 0 < δ) (hB : 0 ≤ B)
    (hdom : β ≤ ENNReal.ofReal B • μ) (hH : Integrable H μ)
    (hsq : Integrable (fun x => H x ^ 2) μ) (hC : (∫ x, H x ^ 2 ∂μ) ≤ C)
    (hp : r^2 * β.real univ ≤ δ^2) :
    2*r*(∫ x, H x ∂β) ≤ δ * (B*C+1) := by
  have hHβ := (hH.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
  have hsqB := hsq.smul_measure (ENNReal.ofReal_ne_top (r := B))
  have hsqβ := hsqB.mono_measure hdom
  have hh := integral_mono_measure hdom
    (Filter.Eventually.of_forall (fun x => sq_nonneg (H x))) hsqB
  rw [integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul] at hh
  have h1 := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hC hB)) (sq_nonneg δ)
  have h2 := integral_mono (hHβ.const_mul (δ*(2*r)))
    ((hsqβ.const_mul (δ^2)).add (integrable_const (r^2)))
    (fun x => show δ*(2*r)*H x ≤ δ^2*H x^2+r^2 by nlinarith [sq_nonneg (δ*H x-r)])
  simp only [Pi.add_apply] at h2
  rw [integral_const_mul, integral_add (hsqβ.const_mul (δ^2)) (integrable_const (r^2)),
    integral_const_mul, integral_const, smul_eq_mul] at h2
  apply (mul_le_mul_iff_right₀ hδ).mp
  linarith

/-- The candidate proposition after restricting to the success event.
σ is the full average marginal, β is its discarded part. -/
def Candidate (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b δ : ℝ) : Prop :=
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
  ∃ (P : Measure (Row c n)) (σ β : Measure X),
    IsFiniteMeasure P ∧ IsProbabilityMeasure σ ∧ β ≤ σ ∧
    P.real univ = 1 - β.real univ ∧ ((n:ℝ)-1)^2 * β.real univ ≤ δ^2 ∧
    Close μ δ σ t ∧ ∀ s, MeasurableSet s → marg P s = σ.real s - β.real s

/-- The inverse-depth moment and the replacement lemma for failed marginals.
H only needs to be defined almost everywhere under the reference law. -/
def Partners (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (C : ℝ) : Prop :=
  ∃ H : X → ℝ, Integrable H μ ∧ Integrable (fun x => H x ^ 2) μ ∧
    (∫ x, H x ^ 2 ∂μ) ≤ C ∧
    ∀ β : Measure X, IsFiniteMeasure β → β ≪ μ → Integrable H β →
      ∃ (R : Measure (Row c n)) (γ : Measure X),
        IsFiniteMeasure R ∧ R.real univ = n * β.real univ ∧
        ∀ s, MeasurableSet s → marg R s = β.real s + γ.real s ∧
          γ.real s ≤ 2*((n:ℝ)-1)*(∫ x, H x ∂β)*μ.real s

theorem build_repair [IsProbabilityMeasure μ] (hn : 2 ≤ n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hb : 0 ≤ b)
    (h : Candidate c n μ a b δ) (h' : Partners c n μ C) :
    RepairData c n μ a b (δ*(2 + (2*b+1)*C + 2*b)) := by
  intro t ht hct bt
  obtain ⟨P, σ, β, hP, hs, hd, h1, h2, h3, h4⟩ := h t ht hct bt
  obtain ⟨H, hH, hsq, hC, mates⟩ := h'
  have hf := isFiniteMeasure_of_le σ hd
  have dom : β ≤ ENNReal.ofReal (2*b+1) • μ := by
    apply hd.trans
    refine Measure.le_iff.mpr (fun s hmeas => ?_)
    rw [Measure.smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    change σ.real s ≤ (2*b+1)*μ.real s
    linarith [(abs_le.mp (h3 s hmeas)).2, (bt s hmeas).2,
      mul_le_mul_of_nonneg_right hδ' (measureReal_nonneg (μ := μ) (s := s))]
  have ac : β ≪ μ := by
    intro s hz
    have hh := dom s
    simpa [Measure.smul_apply, hz] using hh
  obtain ⟨R, γ, hR, hr, hm⟩ := mates β hf ac
    ((hH.smul_measure ENNReal.ofReal_ne_top).mono_measure dom)
  refine ⟨P,R,σ,β,γ,β.real univ,δ,2*((n:ℝ)-1)*(∫ x, H x ∂β),
    hP, hR, measureReal_nonneg, h1, hr, h3, fun s hs' => ⟨h4 s hs', hm s hs'⟩, ?_⟩
  have hd' := depth_cost hδ (by positivity) dom hH hsq hC h2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hle : ((n:ℝ)-1)*β.real univ ≤ δ := by
    have h5 := mul_le_mul_of_nonneg_right
      (show (n:ℝ)-1 ≤ ((n:ℝ)-1)^2 by nlinarith) (measureReal_nonneg (μ := β) (s := univ))
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ 2*b by positivity)]

theorem high_from_estimates (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (family : ∀ d, Set (Model d)) (u : ℕ → ℝ) (hlim : Tendsto u atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, 0 < u d ∧ ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      Candidate K.c k K.μ a b (u d) ∧ Partners K.c k K.μ C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K ∈ family d, ∀ ν : Measure K.X,
      IsProbabilityMeasure ν → Centered K.c ν → Band K.μ a b ν →
      ∀ n ≥ d+1, Mix K.c n ν := by
  have hb := ha.trans_le hab
  apply sufficiently_high ha hab family (fun d => u d * (2+(2*b+1)*C+2*b))
  · simpa using hlim.mul_const (2+(2*b+1)*C+2*b)
  · filter_upwards [h, hlim.eventually_le_const zero_lt_one, eventually_ge_atTop 1]
      with d hv hu hd
    obtain ⟨hp, hs⟩ := hv
    refine ⟨by positivity, fun K hK k hk hk' => ?_⟩
    obtain ⟨h₁,h₂⟩ := hs K hK k hk hk'
    exact build_repair (by omega) hp hu hb.le h₁ h₂

end ConvexMix
