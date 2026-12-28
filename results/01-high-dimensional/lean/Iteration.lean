import Rows

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

theorem reflect {r q : Measure X} [IsProbabilityMeasure r] [IsProbabilityMeasure q]
    (hc : Regular c) (hr : Centered c r) (hq : Centered c q)
    (hle : ∀ s, MeasurableSet s → q.real s ≤ 2 * r.real s) :
    ∃ t : Measure X, IsProbabilityMeasure t ∧ Centered c t ∧
    ∀ s, MeasurableSet s → t.real s = 2 * r.real s - q.real s := by
  have hd : q ≤ r + r := by
    refine Measure.le_iff.mpr (fun s hs => ?_)
    apply (ENNReal.toReal_le_toReal (measure_ne_top q s) (measure_ne_top (r+r) s)).mp
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top r s) (measure_ne_top r s)]
    simpa only [Measure.real_def, two_mul] using hle s hs
  let t := r + r - q
  have ht : t + q = r + r := Measure.sub_add_cancel_of_le hd
  have : IsFiniteMeasure t := isFiniteMeasure_of_le (r+r) Measure.sub_le
  have ha (s : Set X) : t.real s = 2 * r.real s - q.real s := by
    have h := congrArg (fun m : Measure X => (m s).toReal) ht
    simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    unfold Measure.real
    linarith
  have hp : IsProbabilityMeasure t := by
    constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    have h := ha univ
    norm_num [Measure.real_def] at h
    exact h
  refine ⟨t, hp, ?_, fun s _ => ha s⟩
  intro j
  have hi := (hc j).2
  have he := congrArg (fun m => ∫ x, c j x ∂m) ht
  change ∫ x, c j x ∂(t+q) = ∫ x, c j x ∂(r+r) at he
  rw [integral_add_measure (hi t hp) (hi q inferInstance),
      integral_add_measure (hi r inferInstance) (hi r inferInstance), hr j, hq j] at he
  simpa using he

/-- Two-sided density bounds, expressed on all measurable events. -/
def Band (μ : Measure X) (a b : ℝ) (ν : Measure X) : Prop :=
  ∀ s, MeasurableSet s → a * μ.real s ≤ ν.real s ∧ ν.real s ≤ b * μ.real s

def Close (μ : Measure X) (ε : ℝ) (r ν : Measure X) : Prop :=
  ∀ s, MeasurableSet s → |r.real s - ν.real s| ≤ ε * μ.real s

def Approx (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b ε : ℝ) : Prop :=
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
    ∃ q : Measure X, IsProbabilityMeasure q ∧ Mix c n q ∧ Close μ ε q t

variable {μ ν : Measure X} {a b ε : ℝ}

def Good (c : Fin d → X → ℝ) (μ ν : Measure X) (ε : ℝ) (r : Measure X) : Prop :=
  IsProbabilityMeasure r ∧ Centered c r ∧ Close μ ε r ν

theorem advance [IsProbabilityMeasure ν] (hc : Regular c) (hn : 0 < n)
    (hv : Centered c ν) (hb : Band μ a b ν) (hab : a ≤ b) (he : 4*ε ≤ a)
    (h : Approx c n μ a b ε) {r : Measure X} (hr : Good c μ ν ε r) :
    ∃ r' : Measure X, Good c μ ν ε r' ∧ ∃ q : Measure X, Mix c n q ∧
      ∀ s, MeasurableSet s → r'.real s = 2*r.real s - q.real s := by
  obtain ⟨hp, hcr, hclose⟩ := hr
  have est (s) (hs : MeasurableSet s) :
      0 ≤ 2*r.real s - ν.real s ∧ a/2 * μ.real s ≤ 2*r.real s - ν.real s ∧
      2*r.real s - ν.real s ≤ 2*b * μ.real s := by
    have hx := abs_le.mp (hclose s hs)
    have hy := hb s hs
    have hw := mul_le_mul_of_nonneg_right he (measureReal_nonneg (μ := μ) (s := s))
    have hz := mul_le_mul_of_nonneg_right hab (measureReal_nonneg (μ := μ) (s := s))
    constructor
    · linarith
    · constructor <;> linarith
  obtain ⟨t, ht, hct, et⟩ := reflect hc hcr hv
    (fun s hs => sub_nonneg.mp (est s hs).1)
  have bt : Band μ (a/2) (2*b) t := by
    intro s hs
    rw [et s hs]
    exact (est s hs).2
  obtain ⟨q, hq, hm, eq⟩ := h t ht hct bt
  have hh (s) (hs : MeasurableSet s) : q.real s ≤ 2*r.real s := by
    have hx := abs_le.mp (eq s hs)
    have hw := mul_le_mul_of_nonneg_right he (measureReal_nonneg (μ := μ) (s := s))
    linarith [(hb s hs).1, et s hs, measureReal_nonneg (μ := ν) (s := s)]
  obtain ⟨u, hu, hcu, eu⟩ := reflect hc hcr (hm.centered hn hc) hh
  refine ⟨u, ⟨hu, hcu, ?_⟩, q, hm, eu⟩
  intro s hs
  rw [show u.real s - ν.real s = -(q.real s - t.real s) by linarith [et s hs, eu s hs], abs_neg]
  exact eq s hs


/-- Exact telescoping for the event masses, including control of the remainder. -/
theorem telescope (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hy : ∀ j, 0 ≤ y j) (hr : ∀ j, x (j+1) = 2*x j - y j) :
    HasSum (fun j => (1/2 : ℝ)^(j+1) * y j) (x 0) := by
  have hsum (k : ℕ) : ∑ j ∈ Finset.range k, (1/2 : ℝ)^(j+1) * y j =
      x 0 - (1/2 : ℝ)^k * x k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hr k, pow_succ]
      ring
  have hlim : Tendsto (fun k => (1/2 : ℝ)^k * x k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    · exact fun k => mul_nonneg (by positivity) (hx k).1
    · exact fun k => mul_le_of_le_one_right (by positivity) (hx k).2
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (by positivity) (hy i)) _).mpr
  simp only [hsum]
  simpa using (tendsto_const_nhds (x := x 0)).sub hlim

theorem seriesMix (r : ℕ → Measure X) (pr : ∀ j, IsProbabilityMeasure (r j))
    (hn : 0 < n) (h : ∀ j, ∃ q : Measure X, Mix c n q ∧
      ∀ s, MeasurableSet s → (r (j+1)).real s = 2*(r j).real s - q.real s) :
    Mix c n (r 0) := by
  classical
  choose q hq he using h
  unfold Mix at hq
  choose L hp hm using hq
  let A := Measure.sum (fun j => ENNReal.ofReal ((1/2 : ℝ)^(j+1)) • L j)
  have hevent (i : Fin n) (s : Set X) (hs : MeasurableSet s) :
      A (ev i ⁻¹' s) = r 0 s := by
    have e (j : ℕ) : L j (ev i ⁻¹' s) = q j s := by
      rw [← Measure.map_apply (mev i) hs, hm]
    have eq (j : ℕ) : (L j).real (ev i ⁻¹' s) = (q j).real s :=
      congrArg ENNReal.toReal (e j)
    have S := telescope (fun j => (r j).real s) (fun j => (L j).real (ev i ⁻¹' s))
      (fun j => ⟨measureReal_nonneg, measureReal_le_one⟩) (fun _ => measureReal_nonneg)
      (fun j => by rw [eq, he j s hs])
    unfold A
    rw [Measure.sum_apply _ ((mev i) hs)]
    have T := congrArg ENNReal.ofReal S.tsum_eq
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (by positivity) measureReal_nonneg) S.summable] at T
    simp only [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^(_+1)) ,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at T
    simpa only [Measure.smul_apply, smul_eq_mul] using T
  refine ⟨A, ⟨?_⟩, ?_⟩
  · simpa using hevent ⟨0, hn⟩ univ MeasurableSet.univ
  · intro i
    ext s hs
    rw [Measure.map_apply (mev i) hs, hevent i s hs]

theorem exact_of_approx [IsProbabilityMeasure ν] (hc : Regular c) (hn : 0 < n)
    (hv : Centered c ν) (hb : Band μ a b ν) (hab : a ≤ b) (he0 : 0 ≤ ε)
    (he : 4*ε ≤ a) (h : Approx c n μ a b ε) : Mix c n ν := by
  classical
  let R := {r : Measure X // Good c μ ν ε r}
  let start : R := ⟨ν, inferInstance, hv, fun s _ => by
    rw [sub_self, abs_zero]
    exact mul_nonneg he0 measureReal_nonneg⟩
  have step (r : R) : ∃ r' : R, ∃ q : Measure X, Mix c n q ∧
      ∀ s, MeasurableSet s → r'.val.real s = 2*r.val.real s - q.real s := by
    obtain ⟨u, hu, hstep⟩ := advance hc hn hv hb hab he h r.property
    exact ⟨⟨u, hu⟩, hstep⟩
  choose F hF using step
  let U : ℕ → R := Nat.rec start (fun _ z => F z)
  exact seriesMix (c := c) (fun j => (U j).val) (fun j => (U j).property.1)
    hn (fun j => hF (U j))
end ConvexMix
