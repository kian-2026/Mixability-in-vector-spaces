import External
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Outer boundary growth implies the functional Cheeger inequality
On compactly supported absolutely continuous samples the proof uses
a local maximum, the layer cake formula, Fatou and differentiation.
All constants agree with the one-sided Minkowski boundary convention.
-/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Shift
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {d : ℕ}
local notation "H" => EuclideanSpace ℝ (Fin d)
variable {Y : X → EuclideanSpace ℝ (Fin d)} {ψ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Outer Minkowski content of a set, measured after applying Y. -/
def outerGrowth (μ : Measure X) (Y : X → H) (A : Set H) : ℝ≥0∞ :=
  liminf (fun r : ℝ => (μ (Y ⁻¹' cthickening r A) - μ (Y ⁻¹' A)) /
    ENNReal.ofReal r) (𝓝[>] (0:ℝ))

/-- Only compact sets of mass at most one half are needed. -/
def CompactGrowth (μ : Measure X) (Y : X → H) (ψ : ℝ) : Prop :=
  ∀ A : Set H, IsCompact A → μ.real (Y ⁻¹' A) ≤ 1/2 →
    μ (Y ⁻¹' A) ≤ ENNReal.ofReal ψ * outerGrowth μ Y A

private def envelope (f : H → ℝ) (r : ℝ) (z : H) : ℝ :=
  sSup ((fun v => f (z+v)) '' closedBall 0 r)

private theorem env_cont (hf : Continuous f) (r : ℝ) : Continuous (envelope f r) :=
  (isCompact_closedBall (0 : H) r).continuous_sSup
    (f := fun z v => f (z+v)) (hf.comp (continuous_fst.add continuous_snd))

private theorem env_max (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) (z : H) :
    ∃ w, dist w z ≤ r ∧ envelope f r z = f w := by
  obtain ⟨v,hv,h⟩ := (isCompact_closedBall (0 : H) r).exists_sSup_image_eq
    ⟨0,mem_closedBall_self hr⟩ (hf.comp (continuous_const.add continuous_id')).continuousOn
      (f := fun v => f (z+v))
  exact ⟨z+v, by simpa [mem_closedBall,dist_eq_norm] using hv,h⟩

private theorem env_le (hf : Continuous f) {r : ℝ} {z w : H} (hw : dist w z ≤ r) :
    f w ≤ envelope f r z := by
  refine le_csSup ((isCompact_closedBall (0 : H) r).image
    (hf.comp (continuous_const.add continuous_id'))).bddAbove ⟨w-z,?_,by simp⟩
  simpa [mem_closedBall,dist_eq_norm] using hw

private theorem env_slope {z : H} (hz : DifferentiableAt ℝ f z) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), envelope f r z - f z ≤ (‖fderiv ℝ f z‖ + ε) * r := by
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp (hz.hasFDerivAt.isLittleO.def he)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hr hra
  obtain ⟨w,hw,hw'⟩ := env_max hf (le_of_lt (show 0 < r from hr)) z
  rw [hw']
  have h1 : |f w - f z - fderiv ℝ f z (w-z)| ≤ ε * ‖w-z‖ :=
    by simpa [Real.norm_eq_abs] using hh (show w ∈ ball z a from hw.trans_lt hra)
  have h2 := (fderiv ℝ f z).le_opNorm (w-z)
  rw [Real.norm_eq_abs] at h2
  have h3 := mul_le_mul_of_nonneg_left (show ‖w-z‖ ≤ r by rwa [← dist_eq_norm])
    (show 0 ≤ ‖fderiv ℝ f z‖+ε by positivity)
  linarith [(le_abs_self _).trans h1, (le_abs_self _).trans h2]

private def rate (f : H → ℝ) (r : ℝ) (z : H) : ℝ :=
  (max (envelope f r z) 0 - max (f z) 0) / r

private def active (f : H → ℝ) (z : H) : ℝ :=
  if 0 ≤ f z then ‖fderiv ℝ f z‖ else 0

private theorem active_nonneg (f : H → ℝ) (z : H) : 0 ≤ active f z := by
  unfold active
  split <;> simp

private theorem active_le (f : H → ℝ) (z : H) : active f z ≤ ‖fderiv ℝ f z‖ := by
  unfold active
  split <;> simp

private theorem active_meas (hf : Continuous f) : Measurable (active f) :=
  Measurable.ite (isClosed_le continuous_const hf).measurableSet
    (measurable_fderiv ℝ f).norm measurable_const

private theorem rate_cont (hf : Continuous f) (r : ℝ) : Continuous (rate f r) :=
  (((env_cont hf r).max continuous_const).sub
    (hf.max continuous_const)).div_const _

private theorem rate_bound (hf : Continuous f) {r : ℝ} (hr : 0 < r) (z : H) :
    rate f r z ≤ (envelope f r z - f z)/r := by
  apply div_le_div_of_nonneg_right _ hr.le
  have he := env_le hf (show dist z z ≤ r from by simpa using hr.le)
  rcases le_total (envelope f r z) 0 with h|h
  · rw [max_eq_right h,max_eq_right (he.trans h)]
    linarith
  rw [max_eq_left h]
  exact sub_le_sub_left (le_max_left _ _) _

private theorem rate_limit (hf : Continuous f) {z : H} (hz : DifferentiableAt ℝ f z) :
    Tendsto (fun r => max (rate f r z) (active f z)) (𝓝[>] 0) (𝓝 (active f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hs : 0 ≤ f z
  · filter_upwards [self_mem_nhdsWithin,env_slope hz hf (half_pos hε)] with r hr hh
    have hu := (rate_bound hf hr z).trans ((div_le_iff₀ hr).mpr hh)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _)),sub_lt_iff_lt_add]
    rw [active,ite_eq_left hs]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp ((hf.tendsto z).eventually
    (eventually_lt_nhds (lt_of_not_ge hs)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hr hra
  obtain ⟨w,hw,hw'⟩ := env_max hf (le_of_lt (show 0 < r from hr)) z
  have hwz : f w < 0 := hh (show w ∈ ball z a from hw.trans_lt hra)
  simpa [rate,hw',max_eq_right hwz.le,max_eq_right (lt_of_not_ge hs).le,active,hs] using hε

omit [MeasurableSpace X] [BorelSpace X] in
private theorem uniform_bound (hf : LocallyLipschitz f) (hy : Continuous Y) :
    ∃ M : ℝ, (∀ x, ‖fderiv ℝ f (Y x)‖ ≤ M) ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ x, max (rate f r (Y x)) (active f (Y x)) ≤ M := by
  let S := cthickening 1 (range Y)
  have hs : IsCompact S := (isCompact_range hy).cthickening
  obtain ⟨M,hM⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  have hn (x : X) : S ∈ 𝓝 (Y x) := mem_nhdsSet_iff_forall.mp
    (cthickening_mem_nhdsSet _ zero_lt_one) _ (mem_range_self x)
  have hd (x : X) := norm_fderiv_le_of_lipschitzOn ℝ (hn x) hM
  refine ⟨M,hd,fun r hr h1 x => max_le ?_ ((active_le f _).trans (hd x))⟩
  apply (rate_bound hf.continuous hr _).trans
  obtain ⟨w,hw,he⟩ := env_max hf.continuous hr.le (Y x)
  have hw' := mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x) (hw.trans h1)
  have hl := hM.dist_le_mul w hw' (Y x) (mem_of_mem_nhds (hn x))
  rw [he,div_le_iff₀ hr]
  rw [Real.dist_eq] at hl
  exact ((le_abs_self _).trans hl).trans (mul_le_mul_of_nonneg_left hw (by positivity))

private theorem rate_integral_limit (hf : LocallyLipschitz f) (hy : Continuous Y)
    (hac : μ.map Y ≪ volume) :
    Tendsto (fun r => ∫ x, max (rate f r (Y x)) (active f (Y x)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, active f (Y x) ∂μ)) := by
  obtain ⟨M,_,hM⟩ := uniform_bound hf hy
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards with r
    exact (((rate_cont hf.continuous r).measurable.max
      (active_meas hf.continuous)).comp hy.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with r hr hr'
    filter_upwards with x
    rw [Real.norm_of_nonneg ((active_nonneg f (Y x)).trans (le_max_right _ _))]
    exact hM r hr hr'.le x
  · filter_upwards [diff_on_sample hy hac hf] with x hx
    exact rate_limit hf.continuous hx

private def tail (μ : Measure X) (u : X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {x | t ≤ u x}

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
private theorem tail_meas (u : X → ℝ) : Measurable (tail μ u) :=
  Antitone.measurable (fun _ _ h => measure_mono (fun _ h' => h.trans h'))

private theorem cake {u : X → ℝ} (hu : Continuous u) :
    ∫⁻ t in Ioi (0:ℝ), tail μ u t = ENNReal.ofReal (∫ x, max (u x) 0 ∂μ) := by
  have hi : Integrable (fun x => max (u x) 0) μ :=
    (hu.max continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[μ] (fun x => max (u x) 0) :=
    Eventually.of_forall fun _ => le_max_right _ _
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, lintegral_eq_lintegral_meas_le μ hn hi.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [tail,not_le.mpr (show 0 < t from ht)]

private theorem rate_cake (hf : Continuous f) (hy : Continuous Y) {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0:ℝ),
      (tail μ (envelope f r ∘ Y) t - tail μ (f ∘ Y) t) / ENNReal.ofReal r) =
      ENNReal.ofReal (∫ x, rate f r (Y x) ∂μ) := by
  have he : Continuous (envelope f r ∘ Y) := (env_cont hf r).comp hy
  have hg : Continuous (f ∘ Y) := hf.comp hy
  have hl : tail μ (f ∘ Y) ≤ tail μ (envelope f r ∘ Y) := by
    intro t
    apply measure_mono
    intro x hx
    exact (show t ≤ f (Y x) from hx).trans
      (env_le hf (by simpa using hr.le : dist (Y x) (Y x) ≤ r))
  simp_rw [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul (f := fun t => tail μ (envelope f r ∘ Y) t - tail μ (f ∘ Y) t) _ ((tail_meas _).sub (tail_meas _)),
    lintegral_sub (tail_meas _) (by rw [cake hg]; finiteness) (Eventually.of_forall hl),
    cake he,cake hg]
  unfold rate
  rw [integral_div,integral_sub (f := fun x => max (envelope f r (Y x)) 0) (g := fun x => max (f (Y x)) 0)
      ((show Continuous (fun x => max (envelope f r (Y x)) 0) from he.max continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((show Continuous (fun x => max (f (Y x)) 0) from hg.max continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ENNReal.ofReal_div_of_pos hr, ENNReal.ofReal_sub _ (show 0 ≤ ∫ x, max (f (Y x)) 0 ∂μ from integral_nonneg fun _ => le_max_right _ _),
    ENNReal.div_eq_inv_mul]
  rfl

private theorem growth_tail (h : CompactGrowth μ Y ψ) (hf : Continuous f) (hy : Continuous Y)
    (hm : 1/2 ≤ μ.real {x | f (Y x) ≤ 0}) {t : ℝ} (ht : 0 < t) :
    tail μ (f ∘ Y) t ≤ ENNReal.ofReal ψ * liminf (fun r : ℝ =>
      (tail μ (envelope f r ∘ Y) t - tail μ (f ∘ Y) t) / ENNReal.ofReal r) (𝓝[>] 0) := by
  let A := Y '' {x | t ≤ f (Y x)}
  have ha : IsCompact A := (isClosed_le continuous_const (hf.comp hy)).isCompact.image hy
  have eq : Y ⁻¹' A = {x | t ≤ f (Y x)} := by
    ext x
    constructor
    · rintro ⟨y,hy',hyx⟩
      change t ≤ f (Y x)
      rw [← hyx]
      exact hy'
    · exact fun hx => ⟨x,hx,rfl⟩
  have hm' : μ.real (Y ⁻¹' A) ≤ 1/2 := by
    have hle : 1/2 ≤ μ.real (Y ⁻¹' A)ᶜ := by
      apply hm.trans
      refine measureReal_mono ?_
      rw [eq]
      exact fun _ hx hy' => ht.not_ge ((show t ≤ _ from hy').trans hx)
    rw [measureReal_compl (ha.isClosed.measurableSet.preimage hy.measurable),probReal_univ] at hle
    linarith
  have hg := h A ha hm'
  unfold outerGrowth at hg
  rw [eq] at hg
  apply hg.trans
  apply mul_le_mul_right
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  apply ENNReal.div_le_div_right
  apply tsub_le_tsub_right
  apply measure_mono
  intro x hx
  change Y x ∈ cthickening r A at hx
  rcases A.eq_empty_or_nonempty with he|hne
  · simp [he] at hx
  have hd : infDist (Y x) A ≤ r :=
    (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) (le_of_lt hr)).mp
      (mem_cthickening_iff.mp hx)
  obtain ⟨w,⟨z,hz,rfl⟩,hw⟩ := ha.exists_infDist_eq_dist hne (Y x)
  rw [hw,dist_comm] at hd
  exact (show t ≤ f (Y z) from hz).trans (env_le hf hd)


private theorem rate_mean_bound (hf : LocallyLipschitz f) (hy : Continuous Y)
    (hac : μ.map Y ≪ volume) :
    liminf (fun r => ENNReal.ofReal (∫ x, rate f r (Y x) ∂μ)) (𝓝[>] (0:ℝ)) ≤
      ENNReal.ofReal (∫ x, active f (Y x) ∂μ) := by
  refine le_trans ?_ (ENNReal.tendsto_ofReal (rate_integral_limit hf hy hac)).liminf_eq.le
  refine liminf_le_liminf ?_
  obtain ⟨M,_,hM⟩ := uniform_bound hf hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hr'
  apply ENNReal.ofReal_le_ofReal
  refine integral_mono
    ((rate_cont hf.continuous r).comp hy |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_ (fun x => le_max_left _ _)
  refine (integrable_const M).mono'
    ((((rate_cont hf.continuous r).measurable.max
      (active_meas hf.continuous)).comp hy.measurable).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg ((active_nonneg f (Y x)).trans (le_max_right _ _))]
  exact hM r hr hr'.le x

private theorem one_sided (h : CompactGrowth μ Y ψ) (hψ : 0 ≤ ψ)
    (hf : LocallyLipschitz f) (hy : Continuous Y) (hac : μ.map Y ≪ volume)
    (hm : 1/2 ≤ μ.real {x | f (Y x) ≤ 0}) :
    (∫ x, max (f (Y x)) 0 ∂μ) ≤ ψ * ∫ x, active f (Y x) ∂μ := by
  let Δ := fun (r t : ℝ) =>
    (tail μ (envelope f r ∘ Y) t - tail μ (f ∘ Y) t) / ENNReal.ofReal r
  have hmbl (r : ℝ) : Measurable (Δ r) :=
    ((tail_meas _).sub (tail_meas _)).div_const _
  have hb : (∫⁻ t in Ioi (0:ℝ), tail μ (f ∘ Y) t) ≤
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ψ * liminf (fun r => Δ r t) (𝓝[>] 0) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact growth_tail h hf.continuous hy hm ht
  rw [cake (hf.continuous.comp hy),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hb
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hψ
    (integral_nonneg fun x => active_nonneg f (Y x)))).mp ?_
  rw [ENNReal.ofReal_mul hψ]
  apply hb.trans
  apply mul_le_mul_right
  apply (lintegral_liminf_le (u := 𝓝[>] (0:ℝ)) hmbl).trans
  refine le_trans ?_ (rate_mean_bound hf hy hac)
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rate_cake (μ := μ) hf.continuous hy hr).le


private theorem active_int (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : LocallyLipschitz f) (hy : Continuous Y) :
    Integrable (fun x => active f (Y x)) μ := by
  obtain ⟨M,hM,_⟩ := uniform_bound hf hy
  refine (integrable_const M).mono' ((active_meas hf.continuous).comp
    hy.measurable).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (active_nonneg f (Y x))]
  exact (active_le f _).trans (hM x)

/-- Move both cuts a positive distance off the median, so the active sets are
disjoint even if the level at the median carries positive mass. -/
theorem CompactGrowth.functional (h : CompactGrowth μ Y ψ) (hψ : 0 ≤ ψ)
    (hy : Continuous Y) (hac : μ.map Y ≪ volume) : CheegerFull μ Y ψ := by
  intro f hf
  obtain ⟨m,hl,hu⟩ := median (μ := μ) (hf.continuous.comp hy)
  refine ⟨m,le_of_forall_pos_lt_add ?_⟩
  intro ε hε
  let u := fun z => f z - (m + ε/2)
  let v := fun z => (m - ε/2) - f z
  have h₁ : LocallyLipschitz u := hf.sub (LipschitzWith.const (m+ε/2)).locallyLipschitz
  have h₂ : LocallyLipschitz v := (LipschitzWith.const (m-ε/2)).locallyLipschitz.sub hf
  have hu' : 1/2 ≤ μ.real {x | u (Y x) ≤ 0} := hl.trans (measureReal_mono (by
    intro x hx
    change f (Y x) ≤ m at hx
    change f (Y x) - (m+ε/2) ≤ 0
    linarith))
  have hv' : 1/2 ≤ μ.real {x | v (Y x) ≤ 0} := hu.trans (measureReal_mono (by
    intro x hx
    change m ≤ f (Y x) at hx
    change m-ε/2-f (Y x) ≤ 0
    linarith))
  have hcost := add_le_add (one_sided h hψ h₁ hy hac hu') (one_sided h hψ h₂ hy hac hv')
  rw [← mul_add,← integral_add (active_int μ h₁ hy) (active_int μ h₂ hy)] at hcost
  have hsum : ∀ x, active u (Y x) + active v (Y x) ≤ ‖fderiv ℝ f (Y x)‖ := by
    intro x
    dsimp only [active,u,v]
    rw [fderiv_sub_const,fderiv_const_sub,norm_neg]
    split_ifs <;> first | linarith | simp
  obtain ⟨M,hM,_⟩ := uniform_bound hf hy
  have hi : Integrable (fun x => ‖fderiv ℝ f (Y x)‖) μ := by
    refine (integrable_const M).mono'
      (((measurable_fderiv ℝ f).norm.comp hy.measurable).aestronglyMeasurable) ?_
    filter_upwards with x
    simpa using hM x
  have hd := hcost.trans (mul_le_mul_of_nonneg_left
    (integral_mono ((active_int μ h₁ hy).add (active_int μ h₂ hy)) hi hsum) hψ)
  have ip (w : H → ℝ) (hw : LocallyLipschitz w) :
      Integrable (fun x => max (w (Y x)) 0) μ :=
    ((hw.continuous.comp hy).max continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : (∫ x, |f (Y x) - m| ∂μ) ≤
      ∫ x, max (u (Y x)) 0 + max (v (Y x)) 0 + ε/2 ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (((ip u h₁).add (ip v h₂)).add (integrable_const _)) ?_
    filter_upwards with x
    dsimp only [u,v]
    rw [abs_le]
    constructor <;> linarith [le_max_left (f (Y x)-(m+ε/2)) 0,
      le_max_left (m-ε/2-f (Y x)) 0,le_max_right (f (Y x)-(m+ε/2)) 0,
      le_max_right (m-ε/2-f (Y x)) 0]
  rw [integral_add (f := fun x => max (u (Y x)) 0 + max (v (Y x)) 0) (g := fun _ => ε/2) ((ip u h₁).add (ip v h₂) : Integrable (fun x => max (u (Y x)) 0 + max (v (Y x)) 0) μ) (integrable_const _),
    integral_add (ip u h₁) (ip v h₂),integral_const,probReal_univ,one_smul] at hc
  exact hc.trans_lt (add_lt_add_of_le_of_lt hd (half_lt_self hε))
end ConvexMix.Shift
