import StrongStein
import SteinLimitDefs
import KLS.DampedWhiteningWeakLimit
import KLSDensity

/-!
# Stein approximation of compact isotropic volume laws

Quadratic damping and covariance whitening produce regular isotropic
probability measures. Compactly supported test convergence upgrades to
weak convergence by squeezing each bounded continuous test between two
functions that differ from constants only on a compact set.
-/

open MeasureTheory Set Filter KLS
open scoped RealInnerProductSpace Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem compact_test_weak {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E}
    (hc : IsCompact (μ : Measure E).support)
    (h : ∀ f : E → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ x, f x ∂(ν k : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    Tendsto ν atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  obtain ⟨r,hr,hs⟩ := hc.isBounded.exists_pos_norm_le
  let b : ContDiffBump (0:E) := ⟨r,r+1,hr,by linarith⟩
  let g (c : ℝ) (x : E) := b x * (f x - c)
  have hg (c : ℝ) : Continuous (g c) := b.continuous.mul (f.continuous.sub continuous_const)
  have hgc (c : ℝ) : HasCompactSupport (g c) :=
    b.hasCompactSupport.mul_right (f' := fun x => f x - c)
  have hgi (c : ℝ) (P : ProbabilityMeasure E) :
      Integrable (g c) (P : Measure E) := (hg c).integrable_of_hasCompactSupport (hgc c)
  have he (c : ℝ) (P : ProbabilityMeasure E) :
      (∫ x, c + g c x ∂(P : Measure E)) = c + ∫ x, g c x ∂(P : Measure E) := by
    rw [integral_add (integrable_const _) (hgi c P),integral_const,probReal_univ,one_smul]
  have ht (c : ℝ) :
      Tendsto (fun k => ∫ x, c + g c x ∂(ν k : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
    have ha : ∀ᵐ x ∂(μ : Measure E), x ∈ (μ : Measure E).support :=
      ae_iff.mpr Measure.measure_compl_support
    have heq : (∫ x, f x ∂(μ : Measure E)) =
        ∫ x, c + g c x ∂(μ : Measure E) := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      have hb := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hs x hx))
      simp [g,hb]
    rw [heq]
    simp_rw [he]
    exact (h _ (hg c) (hgc c)).const_add c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (-‖f‖)) (ht ‖f‖) ?_ ?_
  · intro k
    refine integral_mono ((integrable_const _).add (hgi _ (ν k))) (f.integrable _) ?_
    intro x
    have hl := (abs_le.mp (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).1
    have hh := mul_le_of_le_one_left (sub_nonneg.mpr hl) (b.le_one (x := x))
    change -‖f‖ + b x * (f x - -‖f‖) ≤ f x
    linarith
  · intro k
    refine integral_mono (f.integrable _) ((integrable_const _).add (hgi _ (ν k))) ?_
    intro x
    have hl := (abs_le.mp (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).2
    have hh := mul_le_of_le_one_left (sub_nonneg.mpr hl) (b.le_one (x := x))
    change f x ≤ ‖f‖ + b x * (f x - ‖f‖)
    linarith

/-- The weak limit consists of actual isotropic probabilities with
symmetric L² Stein matrices, one for each member of the sequence. -/
theorem positive_stein_approx {μ : Measure E} (ha : KLS.admissibleMeasure μ)
    (h : KLS.HasSmoothBoundedConvexDensity μ) :
    ∃ ν : ℕ → ProbabilityMeasure E,
      Tendsto ν atTop (𝓝 (⟨μ,ha.isProb⟩ : ProbabilityMeasure E)) ∧
      ∀ i, admissibleMeasure (ν i : Measure E) ∧ PositiveStein (ν i : Measure E) := by
  let A := fun k => whitenedMeasure (quadraticDamping μ (cutoffScale k))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.eventually_strongDensity_whitened_quadraticDamping h)
  have hreg (i : ℕ) : admissibleMeasure (A (i+N)) ∧
      HasSmoothBoundedStronglyConvexDensity (A (i+N)) := hN (i+N) (by omega)
  let ν : ℕ → ProbabilityMeasure E := fun i => ⟨A (i+N),(hreg i).1.isProb⟩
  refine ⟨ν,compact_test_weak h.isCompact_support ?_,?_⟩
  · intro f hf hcf
    exact (ha.tendsto_integral_whitened_quadraticDamping_compact
      (fun k => (cutoffScale_pos k).le) cutoffScale_tendsto_zero hf hcf).comp
        (tendsto_add_atTop_nat N)
  · exact fun i => ⟨(hreg i).1,strong_stein_positive (hreg i).1 (hreg i).2⟩

theorem stein_approx {μ : Measure E} (ha : KLS.admissibleMeasure μ)
    (h : KLS.HasSmoothBoundedConvexDensity μ) : SteinLimit μ := by
  obtain ⟨ν,ht,hν⟩ := positive_stein_approx ha h
  refine ⟨ha.isProb,ν,ht,?_⟩
  intro i
  have hi := (hν i).1.isotropic
  refine ⟨?_,hi.memLp_id,(hν i).2.input⟩
  intro v hv
  exact ⟨hi.integral_inner v,(hi.integral_inner_sq v).trans (by rw [hv,one_pow])⟩

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

/-- The constant potential on the open interior gives exactly the
whitened uniform probability, since the boundary is Haar-null. -/
theorem white_smooth_density :
    HasSmoothBoundedConvexDensity (K.uniform.map (K.white L)) := by
  let S := K.imageBody L
  let c := Real.log (volume.real S)
  have hc : IsCompact S := K.imageBody_compact L
  have hx : Convex ℝ S := K.imageBody_convex L
  have hv : 0 < volume.real S := K.imageBody_pos L
  have ha : interior S =ᵐ[volume] S :=
    interior_ae_eq_of_null_frontier (hx.addHaar_frontier volume)
  have hn : (interior S).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [measure_congr ha]
    intro hz
    rw [Measure.real_def,hz,ENNReal.toReal_zero] at hv
    exact lt_irrefl _ hv
  refine ⟨interior S,fun _ => c,isOpen_interior,hx.interior,
    hc.isBounded.subset interior_subset,hn,contDiff_const,convexOn_const c (convex_univ),?_⟩
  have he : potentialMeasure (fun _ : E => c) =
      ENNReal.ofReal ((volume.real S)⁻¹) • (volume : Measure E) := by
    rw [potentialMeasure,withDensity_const,Real.exp_neg,Real.exp_log hv]
  rw [he,Measure.restrict_smul,Measure.restrict_congr_set ha]
  have hm : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  ext A hA
  rw [Measure.map_apply hm hA,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA]
  have hfin : volume (A ∩ S) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt hc.measure_lt_top).ne
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← Measure.real_def,
    K.white_volume L A hA,inter_comm,div_eq_mul_inv,mul_comm]
  rfl

theorem stein_limit (hi : Geometry.Iso K.uniform (K.white L)) :
    SteinLimit (K.uniform.map (K.white L)) :=
  stein_approx (K.kls_admissible L hi) (K.white_smooth_density L)

end Body
end ConvexMix
