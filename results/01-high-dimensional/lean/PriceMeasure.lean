import External

/-!
# Perturbing a law by a continuous functional on its reference L¹

We apply the norming functional directly to indicators. This realizes the
tilted law without choosing a representative of the L∞ dual element.
Countable additivity follows from convergence in L¹, and the formula on
all integrable functions then follows by density.
-/
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
variable {a b c : ℝ}

/-- Domination as measures follows from the event formulation of the band. -/
theorem upper [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Band μ a b ν) (hb : 0 ≤ b) :
    ν ≤ ENNReal.ofReal b • μ := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_toReal (measure_ne_top ν s)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  exact (h s hs).2

theorem ac (hd : ν ≤ ENNReal.ofReal b • μ) : ν ≪ μ :=
  (Measure.absolutelyContinuous_of_le hd).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

/-- Integration against a dominated law as a continuous map on reference L¹. -/
def expectation (hd : ν ≤ ENNReal.ofReal b • μ) (hb : 0 ≤ b) :
    (X →₁[μ] ℝ) →L[ℝ] ℝ := by
  have hi (g : X →₁[μ] ℝ) : Integrable g ν :=
    ((L1.integrable_coeFn g).smul_measure ENNReal.ofReal_ne_top).mono_measure hd
  let L : (X →₁[μ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, g x ∂ν
      map_add' := fun g f => by
        change ∫ x, (g+f) x ∂ν = (∫ x, g x ∂ν) + ∫ x, f x ∂ν
        rw [integral_congr_ae ((ac hd).ae_le (Lp.coeFn_add g f))]
        exact integral_add (hi g) (hi f)
      map_smul' := fun r g => by
        change ∫ x, (r • g) x ∂ν = r • ∫ x, g x ∂ν
        rw [integral_congr_ae ((ac hd).ae_le (Lp.coeFn_smul r g))]
        exact integral_smul r g }
  refine L.mkContinuous b fun g => (norm_integral_le_integral_norm (μ := ν) g).trans ?_
  have hi' := (L1.integrable_coeFn g).norm.smul_measure
    (ENNReal.ofReal_ne_top (r := b))
  refine (integral_mono_measure hd (Eventually.of_forall fun x => norm_nonneg (g x)) hi').trans ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hb, smul_eq_mul, L1.norm_eq_integral_norm]

theorem expectation_eval (hd : ν ≤ ENNReal.ofReal b • μ) (hb : 0 ≤ b)
    {g : X → ℝ} (hg : Integrable g μ) :
    expectation hd hb (hg.toL1 g) = ∫ x, g x ∂ν :=
  integral_congr_ae ((ac hd).ae_le hg.coeFn_toL1)

section Finite
variable [IsFiniteMeasure μ]

def ind (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) : X →₁[μ] ℝ :=
  indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)

theorem norm_ind {s : Set X} (hs : MeasurableSet s) : ‖ind μ hs‖ = μ.real s := by
  simp [ind, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]

theorem expectation_ind (hd : ν ≤ ENNReal.ofReal b • μ) (hb : 0 ≤ b)
    {s : Set X} (hs : MeasurableSet s) : expectation hd hb (ind μ hs) = ν.real s := by
  change ∫ x, ind μ hs x ∂ν = ν.real s
  unfold ind
  rw [integral_congr_ae ((ac hd).ae_le indicatorConstLp_coeFn), integral_indicator_const _ hs]
  simp

/-- Partial unions of disjoint indicators converge to the total indicator in L¹. -/
theorem ind_tendsto {s : ℕ → Set X} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, ind μ (hs i))
      atTop (𝓝 (ind μ (MeasurableSet.iUnion hs))) := by
  let U := fun n => ⋃ i ∈ Finset.range n, s i
  have hU (n) : MeasurableSet (U n) :=
    MeasurableSet.biUnion (Finset.range n).countable_toSet fun i _ => hs i
  have hmono : Monotone U := by
    intro m n h x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, Finset.range_mono h hi, hx⟩
  have sub (n) : U n ⊆ ⋃ i, s i := by
    exact iUnion₂_subset fun i _ => subset_iUnion s i
  have step (n) : ∑ i ∈ Finset.range n, ind μ (hs i) = ind μ (hU n) := by
    induction n with
    | zero => simp [ind,U]
    | succ n ih =>
      have hd' : Disjoint (s n) (U n) := by
        simp only [U, disjoint_iUnion_right]
        exact fun i hi => hd (Finset.mem_range.mp hi).ne'
      rw [Finset.sum_range_succ, ih, add_comm]
      have hu : U (n+1) = s n ∪ U n := by
        unfold U
        rw [Finset.range_add_one, Finset.set_biUnion_insert]
      unfold ind
      rw [← indicatorConstLp_disjoint_union _ _ _ _ hd']
      congr 1
      exact hu.symm
  simp_rw [step]
  apply tendsto_indicatorConstLp_set ENNReal.one_ne_top
  let V := fun n => (⋃ i, s i) \ U n
  have hv : Antitone V := fun _ _ h => sdiff_subset_sdiff Subset.rfl (hmono h)
  have he : (⋂ n, V n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have h := mem_iInter.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h 0).1
    exact (h (i+1)).2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hi⟩)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => ((MeasurableSet.iUnion hs).diff (hU n)).nullMeasurableSet)
    hv ⟨0,measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  simpa only [Set.symmDiff_def,sdiff_eq_empty.mpr (sub _),empty_union, Function.comp_def] using ht

/-- A positive perturbation bounded on indicators gives an actual finite measure. -/
theorem measure_of_positive (T : (X →₁[μ] ℝ) →L[ℝ] ℝ)
    (hp : ∀ s, ∀ hs : MeasurableSet s, 0 ≤ T (ind μ hs)) :
    ∃ ρ : Measure X, IsFiniteMeasure ρ ∧
      ∀ s, ∀ hs : MeasurableSet s, ρ.real s = T (ind μ hs) := by
  let v := fun s (hs : MeasurableSet s) => ENNReal.ofReal (T (ind μ hs))
  have h0 : v ∅ MeasurableSet.empty = 0 := by simp [v,ind]
  have hsum : ∀ ⦃s : ℕ → Set X⦄ (hs : ∀ i, MeasurableSet (s i)),
      Pairwise (Function.onFun Disjoint s) →
      v (⋃ i, s i) (MeasurableSet.iUnion hs) = ∑' i, v (s i) (hs i) := by
    intro s hs hd
    have h := (hasSum_iff_tendsto_nat_of_nonneg
      (fun i => hp (s i) (hs i)) (T (ind μ (MeasurableSet.iUnion hs)))).mpr (by
        simpa only [Function.comp_def, map_sum] using
          (T.continuous.tendsto _).comp (ind_tendsto (μ := μ) hs hd))
    dsimp only [v]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hp _ (hs i)) h.summable, h.tsum_eq]
  refine ⟨Measure.ofMeasurable v h0 hsum,⟨?_⟩,?_⟩
  · rw [Measure.ofMeasurable_apply univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  · intro s hs
    rw [Measure.real_def, Measure.ofMeasurable_apply s hs]
    exact ENNReal.toReal_ofReal (hp _ hs)

/-- Equality on indicators extends to the whole reference L¹. -/
theorem expectation_eq (T : (X →₁[μ] ℝ) →L[ℝ] ℝ)
    (hd : ν ≤ ENNReal.ofReal b • μ) (hb : 0 ≤ b)
    (he : ∀ s, ∀ hs : MeasurableSet s, ν.real s = T (ind μ hs)) :
    expectation hd hb = T := by
  apply ContinuousLinearMap.ext
  intro g
  refine Lp.induction ENNReal.one_ne_top (fun z => expectation hd hb z = T z) ?_ ?_ ?_ g
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have hi : indicatorConstLp 1 hs hμs.ne c = c • ind μ hs := by
      apply Lp.ext
      unfold ind
      refine indicatorConstLp_coeFn.trans ((?_ : _ =ᵐ[μ] (c • ⇑(indicatorConstLp 1 hs hμs.ne (1:ℝ))) ).trans (Lp.coeFn_smul _ _).symm)
      filter_upwards [indicatorConstLp_coeFn (p := (1:ℝ≥0∞)) (hs := hs) (hμs := hμs.ne) (c := (1:ℝ))] with x hx
      by_cases hxs : x ∈ s <;> simp [hx,hxs]
    rw [hi,map_smul,map_smul,expectation_ind hd hb,he s hs]
  · intro _ _ _ _ _ hf hg
    rw [map_add,map_add,hf,hg]
  · exact isClosed_eq (expectation hd hb).continuous T.continuous


end Finite

/-- Scalar normalization. The separate bounds on the total mass
are needed to obtain the two dimension-independent denominators. -/
theorem normalize {ρ : Measure X} [IsFiniteMeasure ρ]
    (hρ : Band μ (a-c) (b+c) ρ) (hc : 0 < c) (hca : c < a)
    (ha : a ≤ 1) (hb : 1 ≤ b)
    (hz : 1-c ≤ ρ.real univ ∧ ρ.real univ ≤ 1+c) :
    ∃ σ : Measure X, IsProbabilityMeasure σ ∧ Band μ ((a-c)/(1+c)) ((b+c)/(1-c)) σ ∧
      ∀ g : X → ℝ, (∫ x, g x ∂σ) * ρ.real univ = ∫ x, g x ∂ρ := by
  have h0 : 0 < ρ.real univ := by linarith [hz.1]
  let σ := ENNReal.ofReal (ρ.real univ)⁻¹ • ρ
  have he (s : Set X) : σ.real s = ρ.real s / ρ.real univ := by
    rw [Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul]
    rfl
  have hp : IsProbabilityMeasure σ := by
    constructor
    exact (ENNReal.toReal_eq_one_iff _).mp ((he _).trans (div_self h0.ne'))
  refine ⟨σ,hp,?_,?_⟩
  · intro s hs
    rw [he]
    have h := hρ s hs
    have hm : 0 ≤ μ.real s := measureReal_nonneg
    constructor
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ measureReal_nonneg h.1 h0 hz.2
    · rw [div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg (by linarith) hm) h.2 (by linarith) hz.1
  · intro g
    unfold σ
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    field_simp

/-- Realize the normalized perturbation by any dual element in the unit ball. -/
theorem tilt [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Band μ a b ν) (hc : 0 < c) (hca : c < a) (ha : a ≤ 1) (hb : 1 ≤ b)
    (L : (X →₁[μ] ℝ) →L[ℝ] ℝ) (hl : ∀ g, ‖L g‖ ≤ ‖g‖) :
    ∃ σ : Measure X, IsProbabilityMeasure σ ∧ Band μ ((a-c)/(1+c)) ((b+c)/(1-c)) σ ∧
      ∃ Z : ℝ, 0 < Z ∧ ∀ g : X → ℝ, ∀ hg : Integrable g μ,
        (∫ x, g x ∂σ) * Z = (∫ x, g x ∂ν) - c * L (hg.toL1 g) := by
  have hb0 : 0 ≤ b := by linarith
  have hd := upper h hb0
  let T := expectation hd hb0 - c • L
  have bound (s) (hs : MeasurableSet s) :
      ν.real s - c * μ.real s ≤ T (ind μ hs) ∧ T (ind μ hs) ≤ ν.real s + c * μ.real s := by
    have hl' := hl (ind μ hs)
    rw [Real.norm_eq_abs, norm_ind] at hl'
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hl').1 hc.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hl').2 hc.le
    change _ ≤ expectation hd hb0 (ind μ hs) - c * L (ind μ hs) ∧
      expectation hd hb0 (ind μ hs) - c * L (ind μ hs) ≤ _
    rw [expectation_ind hd hb0]
    constructor <;> linarith
  have hpos (s) (hs : MeasurableSet s) : 0 ≤ T (ind μ hs) := by
    have hl' := mul_le_mul_of_nonneg_right hca.le (measureReal_nonneg (μ := μ) (s := s))
    linarith [(bound s hs).1,(h s hs).1]
  obtain ⟨ρ,hf,he⟩ := measure_of_positive T hpos
  have hρ : Band μ (a-c) (b+c) ρ := by
    intro s hs
    rw [he s hs]
    obtain ⟨h1,h2⟩ := h s hs
    obtain ⟨h3,h4⟩ := bound s hs
    constructor <;> linarith
  have hz : 1-c ≤ ρ.real univ ∧ ρ.real univ ≤ 1+c := by
    rw [he univ MeasurableSet.univ]
    simpa using bound univ MeasurableSet.univ
  obtain ⟨σ,hp,hbσ,hgσ⟩ := normalize hρ hc hca ha hb hz
  refine ⟨σ,hp,hbσ,ρ.real univ,by linarith [hz.1],?_⟩
  intro g hg
  have hbc : 0 ≤ b+c := by positivity
  have eq := expectation_eq T (upper hρ hbc) hbc he
  rw [hgσ, ← expectation_eval (upper hρ hbc) hbc hg, eq]
  change expectation hd hb0 (hg.toL1 g) - c * L (hg.toL1 g) = _
  rw [expectation_eval hd hb0 hg]

end ConvexMix.Price
