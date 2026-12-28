import Bisection
import CapInput
import PairMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MeanInequalities
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-- Uniform constants for moments under a dominated marginal. -/
def tailFactor (b p : ℝ) := p * (b * 4 * ((1 / (1/8:ℝ)) ^ p * Real.Gamma p))

theorem tailFactor_pos {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    0 < tailFactor b p := by
  have hg := Real.Gamma_pos_of_pos hp
  unfold tailFactor
  positivity

theorem moment_of_tail {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f)
    {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    (h : ∀ t : ℝ, 0 ≤ t → ν.real {x | t < |f x|} ≤ b * (4 * Real.exp (-(1/8*t)))) :
    (∫ x, |f x| ^ p ∂ν) ≤ tailFactor b p := by
  let g := fun t : ℝ => t ^ (p-1) * Real.exp (-(1/8*t))
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht
    change 0 ≤ t ^ (p-1) * Real.exp (-(1/8*t))
    positivity
  have hv : (∫ t in Ioi (0:ℝ), g t) = (1 / (1/8:ℝ)) ^ p * Real.Gamma p :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by norm_num)
  have hi : Integrable g (volume.restrict (Ioi (0:ℝ))) := by
    by_contra hh
    rw [integral_undef hh] at hv
    have := Real.Gamma_pos_of_pos hp
    exact (show (0:ℝ) < (1 / (1/8:ℝ)) ^ p * Real.Gamma p by positivity).ne hv
  have hnn : 0 ≤ᵐ[ν] (fun x => |f x|) := Eventually.of_forall (fun _ => abs_nonneg _)
  have hm : Measurable (fun x => |f x|) := by fun_prop
  have hp0 := hp.le
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _) (by fun_prop),
    lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn hm.aemeasurable hp]
  have hh : (∫⁻ t in Ioi (0:ℝ), ν {x | t < |f x|} * ENNReal.ofReal (t^(p-1))) ≤
      ENNReal.ofReal (b*4) * ENNReal.ofReal (∫ t in Ioi (0:ℝ), g t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hpos,← lintegral_const_mul' _
      _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' := le_of_lt (show 0 < t from ht)
    have hl := ENNReal.ofReal_le_ofReal (h t ht')
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hl
    refine (mul_le_mul_left hl _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold g
    exact le_of_eq (by ring)
  have ht := mul_le_mul_right hh (ENNReal.ofReal p)
  rw [hv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp.le] at ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans
    (le_of_eq (ENNReal.toReal_ofReal (tailFactor_pos hb hp).le))

namespace Body
open ConvexMix.Group
variable {d : ℕ} (K : Body d) {a b : ℝ}
local notation "V" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

theorem centered_chart {ν : Measure K.K} [IsProbabilityMeasure ν] (hc : Centered K.coords ν) :
    (∫ x, K.white L x ∂ν) = 0 := by
  have h : (∫ x : K.K, x.val - K.centroid ∂ν) = 0 := by
    ext j
    rw [eval_integral (f := fun x : K.K => x.val - K.centroid) (fun i => (K.reg i).2 ν inferInstance)]
    exact hc j
  unfold white
  rw [L.integral_comp_comm, h, map_zero]

theorem chart_bounded (ν : Measure K.K) : BoundedSample ν (K.white L) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hf : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable,C,Eventually.of_forall fun x => hC x (mem_univ _)⟩

/-- The upper density bound transfers the scalar tail to each coordinate.
No covariance or tail assumption on the new law is needed. -/
theorem dom_coord {ν : Measure K.K} [IsProbabilityMeasure ν] (hb : 0 < b)
    (hν : Band K.uniform a b ν) (iso : Geometry.Iso K.uniform (K.white L))
    (j : Fin d) (q : ℕ) (hq : 0 < q) :
    (∫ x, |K.white L x j|^q ∂ν) ≤ tailFactor b q := by
  let v : E := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := by simp [v]
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hx : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hf : Continuous (fun i => ⟪K.white L i,v⟫) := hx.inner continuous_const
  have hi := (hf.pow 2).integrable_of_hasCompactSupport (μ := K.uniform)
    (HasCompactSupport.of_compactSpace _)
  have hlc := K.log_caps L (BM.all_volumes d)
  have hn : Tail.LC K.uniform (fun i => -⟪K.white L i,v⟫) := by
    simpa only [inner_neg_right] using hlc (-v)
  have hj : Continuous (fun x => K.white L x j) := by fun_prop
  have h := moment_of_tail (ν := ν) hj.measurable hb (show (0:ℝ) < q by positivity)
  simp only [Real.rpow_natCast] at h
  apply h
  intro t ht
  apply (hν _ (measurableSet_lt measurable_const hj.abs.measurable)).2.trans
  apply mul_le_mul_of_nonneg_left _ hb.le
  have ht' := Tail.tails_two hf.measurable hi (iso v hv).2 (hlc v) hn ht
  simpa [v,EuclideanSpace.inner_single_right] using ht'

theorem dom_moment {ν : Measure K.K} [IsProbabilityMeasure ν] (hb : 0 < b)
    (hν : Band K.uniform a b ν) (iso : Geometry.Iso K.uniform (K.white L))
    (q : ℕ) (hq : 1 ≤ q) :
    mom ν (K.white L) (2*q) ≤ tailFactor b (↑(2*q : ℕ)) * (d:ℝ)^q := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hx : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  let U := fun j (x : K.K) => |K.white L x j|^(2*q)
  have hi (j : Fin d) (_ : j ∈ Finset.univ) : Integrable (U j) ν := by
    have hu : Continuous (U j) := by unfold U; fun_prop
    exact hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hj (x : K.K) : ‖K.white L x‖^(2*q) ≤ (d:ℝ)^(q-1) * ∑ j, U j x := by
    have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin d))
      (f := fun j => ‖K.white L x j‖ ^ 2) hk (fun _ _ => sq_nonneg _)
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub hq] at hh
    rw [← EuclideanSpace.norm_sq_eq (K.white L x)] at hh
    simp only [Real.rpow_natCast,Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs,← pow_mul] at hh
    exact hh
  unfold mom
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => by dsimp; positivity)
    ((integrable_finsetSum _ hi).const_mul ((d:ℝ)^(q-1))) (Eventually.of_forall hj)).trans
  rw [integral_const_mul,integral_finsetSum _ hi]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => K.dom_coord L hb hν iso j (2*q) (by omega))) (by positivity :
      (0:ℝ) ≤ (d:ℝ)^(q-1))).trans
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ← pow_succ,Nat.sub_add_cancel hq,mul_comm]

/-- A single unpaired observation is an admissible leaf. -/
theorem single_leaf {ν : Measure K.K} [IsProbabilityMeasure ν] (hb : 0 < b)
    (hν : Band K.uniform a b ν) (hc : Centered K.coords ν) (iso : Geometry.Iso K.uniform (K.white L))
    {C : ℝ} (h2 : tailFactor b 2 ≤ C) (h64 : tailFactor b 64 ≤ C) :
    LocalPair ν (K.white L) d C := by
  refine Or.inl ⟨K.chart_bounded L ν, K.centered_chart L hc, ?_, ?_⟩
  · have h := K.dom_moment L hb hν iso 1 (by decide)
    norm_num only [Nat.reduceMul, Nat.cast_ofNat,pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · have h := K.dom_moment L hb hν iso 32 (by decide)
    norm_num only [Nat.reduceMul, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right h64 (by positivity))
end Body
end ConvexMix
