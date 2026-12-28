import Radial
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology

/-! From ray geometry on the interior to the small-depth estimate. -/
open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Geometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : ℕ} {u : ℝ} {coords : X → Vec d} {τ : X → ℝ} {t : X → ℝ}

/-- Integrate the beta density over its support up to u. -/
theorem beta_Iic (hd : 1 ≤ d) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    betaLaw d (Iic u) = ENNReal.ofReal (u^d) := by
  have cap : Iic u ∩ Icc (0:ℝ) 1 = Icc 0 u := by
    ext i
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu'⟩⟩
  have integ : IntegrableOn (fun x : ℝ => (d:ℝ)*x^(d-1)) (Icc (0:ℝ) u) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) u)] (fun x : ℝ => (d:ℝ)*x^(d-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)
  rw [betaLaw,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, cap,
    ← ofReal_integral_eq_lintegral_ofReal integ hnn,
    integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu,integral_pow,
    Nat.sub_add_cancel hd,Nat.cast_sub hd,Nat.cast_one,sub_add_cancel,
    zero_pow (Nat.ne_of_gt hd),sub_zero]
  congr 1
  have hpos : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp

/-- CDF form of the radial law, as supplied by volume scaling. -/
theorem law_of_cdf (hd : 1 ≤ d) (mt : Measurable t)
    (range : ∀ᵐ i ∂μ, t i ∈ Icc (0:ℝ) 1)
    (cdf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → μ.real {i | t i ≤ u} = u^d) :
    μ.map t = betaLaw d := by
  have ht : ∀ᵐ y ∂μ.map t, y ∈ Icc (0:ℝ) 1 :=
    (ae_map_iff mt.aemeasurable measurableSet_Icc).mpr range
  have hb : ∀ᵐ y ∂betaLaw d, y ∈ Icc (0:ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hmain (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      μ.map t (Iic u) = betaLaw d (Iic u) := by
    rw [Measure.map_apply mt measurableSet_Iic, beta_Iic hd hu hu',← cdf u hu hu']
    exact (ofReal_measureReal (measure_ne_top _ _)).symm
  apply Measure.ext_of_Iic
  intro s
  rcases lt_or_ge s 0 with hneg | hnonneg
  · have hz := beta_Iic hd (u := 0) le_rfl zero_le_one
    rw [zero_pow (Nat.ne_of_gt hd),ENNReal.ofReal_zero] at hz
    have htz := (hmain 0 le_rfl zero_le_one).trans hz
    exact (measure_mono_null (Iic_subset_Iic.mpr hneg.le) htz).trans
      (measure_mono_null (Iic_subset_Iic.mpr hneg.le) hz).symm
  rcases le_or_gt s 1 with hs | hs
  · exact hmain s hnonneg hs
  have shift (ν : Measure ℝ) (h : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) :
      ν (Iic s) = ν (Iic 1) := by
    apply measure_congr
    filter_upwards [h] with y hy
    exact propext (iff_of_true (hy.2.trans hs.le) hy.2)
  exact (shift _ ht).trans ((hmain 1 zero_le_one le_rfl).trans (shift _ hb).symm)


/-- The input supplied by homothetic volume scaling about an interior point.
Only pointwise existence at each anchor is needed. -/
def InteriorRays (μ : Measure X) (coords : X → Vec d) (K : Set (Vec d)) : Prop :=
  ∀ p ∈ interior K, ∃ (t : X → ℝ) (Y : X → Vec d),
    Measurable t ∧ Measurable Y ∧ (∀ᵐ i ∂μ, t i ∈ Icc (0:ℝ) 1) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → μ.real {i | t i ≤ u} = u^d) ∧
    IndepFun t Y μ ∧ (∀ᵐ i ∂μ, Y i ∈ K) ∧
    (∀ᵐ i ∂μ, coords i = (1-t i) • p + t i • Y i)

def Iso (μ : Measure X) (coords : X → Vec d) : Prop :=
  ∀ v : Vec d, ‖v‖ = 1 →
    (∫ i, ⟪coords i,v⟫ ∂μ) = 0 ∧ (∫ i, ⟪coords i,v⟫^2 ∂μ) = 1

def VolumeLaw (μ : Measure X) (coords : X → Vec d) (K : Set (Vec d)) : Prop :=
  ∀ C : Set (Vec d), MeasurableSet C →
    μ.real (coords ⁻¹' C) = volume.real (K ∩ C) / volume.real K

variable {K : Set (Vec d)} {R : ℝ}

theorem VolumeLaw.interior_ae (hx : VolumeLaw μ coords K) (hc : Convex ℝ K) :
    ∀ᵐ i ∂μ, coords i ∈ interior K := by
  have hnull : volume (K ∩ (interior K)ᶜ) = 0 :=
    measure_mono_null (t := frontier K) (fun _ h => ⟨subset_closure h.1,h.2⟩) (hc.addHaar_frontier volume)
  rw [ae_iff]
  change μ (coords ⁻¹' (interior K)ᶜ) = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  rw [hx _ isOpen_interior.measurableSet.compl,Measure.real_def,hnull,
    ENNReal.toReal_zero,zero_div]

theorem VolumeLaw.nonzero_ae (hx : VolumeLaw μ coords K) (hd : 1 ≤ d) :
    ∀ᵐ i ∂μ, coords i ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hnull : volume (K ∩ {0}) = 0 :=
    measure_mono_null inter_subset_right (measure_singleton _)
  rw [ae_iff]
  simp only [not_not]
  change μ (coords ⁻¹' {0}) = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  rw [hx _ (measurableSet_singleton _),Measure.real_def,hnull,
    ENNReal.toReal_zero,zero_div]

/-- A crude bound supplied by compactness suffices for integrability. The
sharp bound on the anchor follows from positivity of the endpoint variance,
and continuity extends it to the whole closed body. -/
theorem outer_ball (hd : 1 ≤ d) (mx : Measurable coords) (iso : Iso μ coords)
    (hc : Convex ℝ K) (hk : IsCompact K) (hne : (interior K).Nonempty)
    (hx : VolumeLaw μ coords K) (radial : InteriorRays μ coords K)
    (hR : 0 ≤ R) (hr : R^2 = (d:ℝ)*(d+2)) :
    ∀ p ∈ K, ‖p‖ ≤ R := by
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  let L := max C 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ p ∈ K, ‖p‖ ≤ L := fun p hp => (hC p hp).trans (le_max_left _ _)
  have bx : ∀ᵐ i ∂μ, ‖coords i‖ ≤ L := (hx.interior_ae hc).mono
    fun i hi => hbound _ (interior_subset hi)
  have hsub : interior K ⊆ {p | ‖p‖ ≤ R} := by
    intro p hp
    change ‖p‖ ≤ R
    by_cases hz : p = 0
    · simpa [hz] using hR
    let v : Vec d := ‖p‖⁻¹ • p
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    obtain ⟨t,Y,mt,my,ht,cdf,ind,hY,he⟩ := radial p hp
    have seg : Segment μ coords L 1 p t Y :=
      ⟨hbound p (interior_subset hp),hz,mt,my,ht,law_of_cdf hd mt ht cdf,ind,
        hY.mono (fun i hi => hbound _ hi),he,⟨v,hv,measureReal_le_one⟩⟩
    have pol := seg.polar hd hL mx bx iso
    have pr := pol.projections v hv
    have eq : ⟪‖p‖⁻¹ • p,v⟫ = 1 := by
      change ⟪v,v⟫ = 1
      rw [real_inner_self_eq_norm_sq,hv,one_pow]
    rw [eq,mul_one,div_mul_cancel₀ _ hL.ne'] at pr
    have cov := pr.covariance (by exact_mod_cast hd) hr
    have hn : 0 ≤ ∫ i, endpointCenter p Y v i ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    nlinarith only [cov,hR,mul_nonneg (sq_nonneg (d:ℝ)) hn]
  have hcl := closure_minimal hsub (isClosed_le continuous_norm continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hne, hk.isClosed.closure_eq] at hcl
  exact fun p hp => hcl hp


/-- A small-depth bound in whitened coordinates. In particular there is
no external assumption on the containing radius, angular clustering, or
size of a union of caps. The depth function is used via one minimizing
direction at almost every anchor, with no measurable selector. -/
theorem rare_of_interior (hd : 9000 ≤ d) (mx : Measurable coords)
    (iso : Iso μ coords) (K : Set (Vec d)) (hc : Convex ℝ K) (hk : IsCompact K)
    (hin : ball (0 : Vec d) 1 ⊆ K)
    (hx : VolumeLaw μ coords K) (radial : InteriorRays μ coords K)
    (cap : ∀ᵐ j ∂μ, ∃ v : Vec d, ‖v‖ = 1 ∧
      μ.real {i | 0 ≤ ⟪coords i,v⟫ + ⟪coords j,v⟫/(d:ℝ)} ≤ τ j) :
    ∀ s : ℝ, 0 ≤ s → (d:ℝ) * s ≤ 1 →
    μ.real {i | τ i ≤ s^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * s)^d := by
  have hd' : 1 ≤ d := by omega
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd'
  let R := Real.sqrt ((d:ℝ)*(d+2))
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hr : R^2 = (d:ℝ)*(d+2) := Real.sq_sqrt (by positivity)
  have hne : (interior K).Nonempty :=
    ⟨0,interior_maximal hin isOpen_ball (mem_ball_self zero_lt_one)⟩
  have hb := outer_ball hd' mx iso hc hk hne hx radial hR.le hr
  have bx : ∀ᵐ i ∂μ, ‖coords i‖ ≤ R :=
    (hx.interior_ae hc).mono fun _ hi => hb _ (interior_subset hi)
  apply rare_of_segments hd hR hr mx bx iso K hin hk.measure_lt_top.ne hx
  filter_upwards [hx.interior_ae hc,hx.nonzero_ae hd',bx,cap] with j hj hz hbj hcap
  obtain ⟨t,Y,mt,my,ht,cdf,ind,hY,he⟩ := radial _ hj
  exact ⟨t,Y,hbj,hz,mt,my,ht,law_of_cdf hd' mt ht cdf,ind,
    hY.mono (fun i hi => hb _ hi),he,hcap⟩

#print axioms law_of_cdf
#print axioms outer_ball
#print axioms rare_of_interior
end ConvexMix.Geometry
