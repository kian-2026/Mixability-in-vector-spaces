import SimplexFull
import DensityLaw

/-!
# A small positive change of simplex density at the critical count

Every barycentric coordinate can serve as the tilt. The pointwise error
of the density is bounded by ε, the support stays full and the new mean
changes by exactly ε times the original variance in the chosen coordinate.
Consequently no constant-sum coupling exists at d+1.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body.SimplexFrame

variable {d : ℕ} {K : Body d} (S : SimplexFrame K)
local notation "I" => Fin (d+1)
variable (i : Fin (d+1)) {ε : ℝ}

def fluctuation (i : I) (x : K.K) := S.coord i x.val - 1 / (d+1 : ℝ)

def tilted (i : I) (ε : ℝ) :=
  K.uniform.withDensity (fun x => ENNReal.ofReal (1 + ε * S.fluctuation i x))

theorem fluctuation_cont : Continuous (S.fluctuation i) :=
  ((S.cont i).comp continuous_subtype_val).sub continuous_const

theorem fluctuation_mean (ν : Measure K.K) [IsProbabilityMeasure ν] :
    (∫ x, S.fluctuation i x ∂ν) =
      S.coord i (K.lawMean ν) - 1 / (d+1 : ℝ) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hi : Integrable (fun x : K.K => S.coord i x.val) ν :=
    ((S.cont i).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold fluctuation
  rw [integral_sub hi (integrable_const _),S.mean_coord,integral_const,probReal_univ,one_smul]

theorem fluctuation_zero : (∫ x, S.fluctuation i x ∂K.uniform) = 0 := by
  rw [S.fluctuation_mean,K.lawMean_uniform,S.centroid_coord,sub_self]

theorem density_deviation (hε : 0 ≤ ε) (x : K.K) :
    |ε * S.fluctuation i x| ≤ ε := by
  have h : |S.fluctuation i x| ≤ 1 := by
    have hn : 0 ≤ 1 / (d+1 : ℝ) := by positivity
    have hu : 1 / (d+1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
    unfold fluctuation
    exact abs_le.mpr ⟨by linarith [S.nonneg i x.property],by linarith [S.le_one i x.property]⟩
  rw [abs_mul,abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε h

theorem tilted_band (hε : 0 ≤ ε) (he : ε ≤ 1) :
    IsProbabilityMeasure (S.tilted i ε) ∧
    Band K.uniform (1-ε) (1+ε) (S.tilted i ε) := by
  apply DensityPath.law_band (g := fun x => ε * S.fluctuation i x)
    (measurable_const.mul (S.fluctuation_cont i).measurable) _ he (S.density_deviation i hε)
  rw [integral_const_mul,S.fluctuation_zero,mul_zero]

theorem tilted_full (hε : 0 ≤ ε) (he : ε < 1) :
    (S.tilted i ε).support = univ :=
  K.full_of_domination (sub_pos.mpr he)
    (fun s hs => ((S.tilted_band i hε he.le).2 s hs).1)

theorem variance_coord :
    ProbabilityTheory.variance (fun x : K.K => S.coord i x.val) K.uniform =
      ∫ x, S.fluctuation i x ^ 2 ∂K.uniform := by
  rw [ProbabilityTheory.variance_eq_integral (X := fun x : K.K => S.coord i x.val)
    ((S.cont i).comp continuous_subtype_val).aemeasurable]
  simp only [S.mean_coord,K.lawMean_uniform,S.centroid_coord,fluctuation]

theorem variance_pos (hd : 0 < d) :
    0 < ProbabilityTheory.variance (fun x : K.K => S.coord i x.val) K.uniform := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (fun x => S.fluctuation i x ^ 2) := (S.fluctuation_cont i).pow 2
  have hi := hc.integrable_of_hasCompactSupport (μ := K.uniform)
    (HasCompactSupport.of_compactSpace _)
  rw [S.variance_coord,integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi]
  let x : K.K := ⟨S.v i,S.mem_vertex i⟩
  have hx : x ∈ K.uniform.support := by rw [K.uniform_full]; trivial
  apply (Measure.mem_support_iff_forall _).mp hx
  apply (isOpen_ne_fun hc continuous_const).mem_nhds
  have hb : 1 / (d+1 : ℝ) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [show (0:ℝ) < d by positivity])
  change (S.coord i (S.v i) - 1 / (d+1 : ℝ)) ^ 2 ≠ 0
  rw [S.vertex,ite_eq_left rfl]
  exact pow_ne_zero _ (sub_pos.mpr hb).ne'

/-- The change in the selected barycentric coordinate of the mean. -/
theorem tilted_mean (hε : 0 ≤ ε) (he : ε ≤ 1) :
    S.coord i (K.lawMean (S.tilted i ε)) - S.coord i K.centroid =
      ε * ProbabilityTheory.variance (fun x : K.K => S.coord i x.val) K.uniform := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : IsProbabilityMeasure (S.tilted i ε) := (S.tilted_band i hε he).1
  have hc := S.fluctuation_cont i
  have hi := hc.integrable_of_hasCompactSupport (μ := K.uniform)
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => S.fluctuation i x ^ 2) K.uniform :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn (x : K.K) : 0 ≤ 1 + ε * S.fluctuation i x := by
    linarith [(abs_le.mp (S.density_deviation i hε x)).1]
  rw [S.centroid_coord,← S.fluctuation_mean,S.variance_coord]
  unfold tilted
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq (x : K.K) :
      (ENNReal.ofReal (1 + ε * S.fluctuation i x)).toReal • S.fluctuation i x =
        S.fluctuation i x + ε * S.fluctuation i x ^ 2 := by
    rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul]
    ring
  simp_rw [heq]
  rw [integral_add hi (hj.const_mul ε),S.fluctuation_zero,zero_add,integral_const_mul]

theorem tilted_not_mix (hd : 0 < d) (hε : 0 < ε) (he : ε < 1) (m : Fin d → ℝ) :
    ¬ K.MixAt (d+1) (S.tilted i ε) m := by
  intro h
  have : IsProbabilityMeasure (S.tilted i ε) := (S.tilted_band i hε.le he.le).1
  have hm := (h.mean_eq (Nat.succ_pos _)).symm.trans (S.critical_mean (S.tilted_full i hε.le he) h)
  have ht := S.tilted_mean i hε.le he.le
  rw [hm,sub_self] at ht
  exact (mul_pos hε (S.variance_pos i hd)).ne ht

include S in
/-- Even uniformly small, continuous perturbations with full support need
not have a critical mix. Here the bound is pointwise on the whole simplex. -/
theorem arbitrarily_close (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : K.K → ℝ, Continuous f ∧ (∀ x, 0 < f x ∧ |f x - 1| < δ) ∧
      ∃ ν : Measure K.K, ν = K.uniform.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        IsProbabilityMeasure ν ∧ ν.support = univ ∧ K.lawMean ν ≠ K.centroid ∧
        ∀ m : Fin d → ℝ, ¬ K.MixAt (d+1) ν m := by
  let a := min (δ/2) (1/2)
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hc : a < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨fun x => 1+a*S.fluctuation 0 x,
    continuous_const.add (continuous_const.mul (S.fluctuation_cont 0)),?_,
    S.tilted 0 a,rfl,(S.tilted_band 0 ha.le hb.le).1,S.tilted_full 0 ha.le hb,?_,
    S.tilted_not_mix 0 hd ha hb⟩
  · intro x
    have h := S.density_deviation 0 ha.le x
    rw [add_sub_cancel_left]
    exact ⟨by linarith [(abs_le.mp h).1],h.trans_lt hc⟩
  · intro h
    have ht := S.tilted_mean 0 ha.le hb.le
    rw [h,sub_self] at ht
    exact (mul_pos ha (S.variance_pos 0 hd)).ne ht

end ConvexMix.Body.SimplexFrame
