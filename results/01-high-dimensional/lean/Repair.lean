import Port435
import Iteration

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

def marg (L : Measure (Row c n)) (s : Set X) : ℝ :=
  (∑ i : Fin n, L.real (ev i ⁻¹' s)) / n

theorem marg_add (P R : Measure (Row c n)) [IsFiniteMeasure P] [IsFiniteMeasure R] (s : Set X) :
    marg (P+R) s = marg P s + marg R s := by
  simp only [marg, Measure.real_def, Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Finset.sum_add_distrib, add_div]

/-- Normalize a finite positive row measure and rotate by a uniform random offset. -/
theorem rotate (L : Measure (Row c n)) [IsFiniteMeasure L] (hn : 0 < n)
    {w : ℝ} (hw : 0 < w) (hl : L.real univ = w) :
    ∃ q : Measure X, IsProbabilityMeasure q ∧ Mix c n q ∧
      ∀ s, MeasurableSet s → q.real s = marg L s / w := by
  have : NeZero n := ⟨hn.ne'⟩
  let rot : Fin n → Row c n → Row c n := fun k z =>
    ⟨fun i => z.val (i+k), fun j =>
      (Equiv.sum_comp (Equiv.addRight k) (fun i => c j (z.val i))).trans (z.property j)⟩
  have hm (k : Fin n) : Measurable (rot k) :=
    (Measurable.of_eval (fun i => mev (i+k))).subtype_mk
  let A := ∑ k, L.map (rot k)
  let B := ENNReal.ofReal (1 / ((n:ℝ)*w)) • A
  have he (i : Fin n) (s : Set X) (hs : MeasurableSet s) :
      B.real (ev i ⁻¹' s) = marg L s / w := by
    have e (k : Fin n) : L.map (rot k) (ev i ⁻¹' s) = L (ev (i+k) ⁻¹' s) :=
      Measure.map_apply (hm k) ((mev i) hs)
    unfold B A
    rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), Measure.finsetSum_apply]
    simp only [e]
    rw [ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)]
    have hp := Equiv.sum_comp (Equiv.addLeft i) (fun k => L.real (ev k ⁻¹' s))
    change ∑ k : Fin n, L.real (ev (i+k) ⁻¹' s) = _ at hp
    simp only [Measure.real_def] at hp
    rw [hp]
    simp only [marg, Measure.real_def, div_eq_mul_inv, mul_inv_rev]
    ring
  let j : Fin n := ⟨0, hn⟩
  have hB : IsProbabilityMeasure B := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h := he j univ MeasurableSet.univ
    simp only [preimage_univ, marg, hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    change B.real univ = 1
    rw [h]
    field_simp
  refine ⟨B.map (ev j), ConvexMix.probability_map (mev j).aemeasurable, ⟨B, hB, ?_⟩, ?_⟩
  · intro i
    ext s hs
    rw [Measure.map_apply (mev i) hs, Measure.map_apply (mev j) hs]
    have h := congrArg ENNReal.ofReal ((he i s hs).trans (he j s hs).symm)
    simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  · intro s hs
    rw [Measure.real_def, Measure.map_apply (mev j) hs]
    exact he j s hs


/-- Interface to the geometric estimates. None of these fields asserts an exact
coupling of the target. P is the successful sublaw, R the repair sublaw.
The common error budget is for the enlarged density band. -/
def RepairData (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b E : ℝ) : Prop :=
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
  ∃ (P R : Measure (Row c n)) (σ β γ : Measure X) (p η G : ℝ),
    IsFiniteMeasure P ∧ IsFiniteMeasure R ∧
    0 ≤ p ∧ P.real univ = 1-p ∧ R.real univ = n*p ∧
    Close μ η σ t ∧
    (∀ s, MeasurableSet s →
      marg P s = σ.real s - β.real s ∧ marg R s = β.real s + γ.real s ∧
      γ.real s ≤ G * μ.real s) ∧
    η + G + ((n:ℝ)-1)*p*(2*b) ≤ E

theorem price_bound {u t x y z w η G B E : ℝ}
    (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ B*u)
    (hw : 0 ≤ w) (he : 0 ≤ E) (hx : |x-t| ≤ η*u)
    (hy : 0 ≤ y) (hy' : y ≤ G*u) (hh : η + G + w*B ≤ E)
    (hz : z = (x+y)/(1+w)) : |z-t| ≤ E*u := by
  have hp : 0 < 1+w := by linarith
  have h1 := abs_le.mp hx
  have h2 := mul_le_mul_of_nonneg_right hh hu
  have h3 := mul_le_mul_of_nonneg_left ht' hw
  have h4 := mul_nonneg hw ht
  have h5 := mul_nonneg (mul_nonneg he hu) hw
  have heq : z*(1+w) = x+y := (eq_div_iff hp.ne').mp hz
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> linarith

theorem repair_approx {μ : Measure X} {a b E : ℝ} (hn : 0 < n) (he : 0 ≤ E)
    (h : RepairData c n μ a b E) : Approx c n μ a b E := by
  intro t ht hct bt
  obtain ⟨P, R, σ, β, γ, p, η, G, hP, hR, hp, h1, h2, h3, h4, h5⟩ := h t ht hct bt
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ ((n:ℝ)-1)*p := mul_nonneg (sub_nonneg.mpr hn') hp
  have mass : (P+R).real univ = 1+((n:ℝ)-1)*p := by
    rw [Measure.real_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change P.real univ + R.real univ = _
    rw [h1,h2]
    ring
  obtain ⟨q, hq, hm, hq'⟩ := rotate (P+R) hn (by linarith : 0 < 1+((n:ℝ)-1)*p) mass
  refine ⟨q, hq, hm, ?_⟩
  intro s hs
  obtain ⟨hs1, hs2, hs3⟩ := h4 s hs
  apply price_bound measureReal_nonneg measureReal_nonneg (bt s hs).2 hw he (h3 s hs)
    measureReal_nonneg hs3 h5
  rw [hq' s hs, marg_add, hs1, hs2]
  ring

theorem exact_of_repair {μ ν : Measure X} [IsProbabilityMeasure ν] {a b E : ℝ}
    (hc : Regular c) (hv : Centered c ν) (hb : Band μ a b ν) (hab : a ≤ b)
    (he : 0 ≤ E) (he' : 4*E ≤ a)
    (h : ∀ k, d + 1 ≤ k → k ≤ 2*d + 1 → RepairData c k μ a b E)
    (hn : d + 1 ≤ n) : Mix c n ν := by
  apply all_lengths _ hn
  intro k hk hk'
  exact exact_of_approx hc (by omega) hv hb hab he he'
    (repair_approx (by omega) he (h k hk hk'))

/-- A family can include all centered convex bodies in the given dimension.
Uniformity is in the error, not in the choice of the repaired measures. -/
structure Model (d : ℕ) where
  X : Type
  measurable : MeasurableSpace X
  c : Fin d → X → ℝ
  μ : @Measure X measurable
  prob : @IsProbabilityMeasure X measurable μ
  reg : @Regular X measurable d c
  ctr : @Centered X measurable d c μ

attribute [instance] Model.measurable Model.prob

theorem sufficiently_high {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (family : ∀ d, Set (Model d)) (E : ℕ → ℝ) (hlim : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, 0 ≤ E d ∧ ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      RepairData K.c k K.μ a b (E d)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K ∈ family d, ∀ ν : Measure K.X,
      IsProbabilityMeasure ν → Centered K.c ν → Band K.μ a b ν →
      ∀ n ≥ d+1, Mix K.c n ν := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (h.and (hlim.eventually_le_const
    (show 0 < a/4 by linarith)))
  refine ⟨D, ?_⟩
  intro d hd K hK ν hv hc hb n hn
  obtain ⟨⟨he, hh⟩, he'⟩ := hD d hd
  exact exact_of_repair K.reg hc hb hab he (by linarith) (hh K hK) hn
end ConvexMix
