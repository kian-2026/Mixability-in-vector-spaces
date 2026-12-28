import ScheduleRecord
import UniformVolume
import TheoremOne
import WhiteMAD
import Untilted
import PriceEndpoint
import ScheduleGaussian
import RadiusLaplace
import TheoremTwo
import MainAsymptotic
import LevelKernel
import GaussianPair
import Poincare
import BatchMove
import TransportPair
import Assembly
import Complete
import External
import Bodies
import Rates
import Restriction
import Explicit
import Estimates

open MeasureTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix
variable {X : Type*} [MeasurableSpace X] {d n : ℕ} {c : Fin d → X → ℝ}

/-- An affine coordinate with full upper endpoint. The hypotheses on the
coordinate are met by a barycentric coordinate of a simplex and a law charging
every cap. The support calculation needs no independence. -/
theorem sharp {ν : Measure X} (hn : 0 < n) (h : Mix c n ν)
    (ell : X → ℝ) (hm : Measurable ell) (h0 : ∀ x, 0 ≤ ell x)
    (hcap : ∀ r : ℝ, r < 1 → 0 < ν {x | r < ell x})
    (j : Fin d) (hc : ∀ x, c j x = ell x - 1 / ((d:ℝ)+1)) : d+1 ≤ n := by
  obtain ⟨L, hL, he⟩ := h
  by_contra hbad
  let i : Fin n := ⟨0,hn⟩
  let r : ℝ := n/((d:ℝ)+1)
  have hr : r < 1 := by
    apply (div_lt_one (by positivity : 0 < (d:ℝ)+1)).mpr
    exact_mod_cast Nat.lt_of_not_ge hbad
  have z : ev (c := c) i ⁻¹' {x | r < ell x} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro v hv
    change r < ell (v.val i) at hv
    have e := v.property j
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_eq_zero, ← mul_div_assoc, mul_one] at e
    have hle := Finset.single_le_sum (f := fun k => ell (v.val k))
      (fun k _ => h0 _) (Finset.mem_univ i)
    exact (not_lt.mpr (hle.trans_eq e)) hv
  have hpos := hcap r hr
  rw [← he i, Measure.map_apply (mev i) (measurableSet_lt measurable_const hm), z, measure_empty] at hpos
  exact lt_irrefl _ hpos

theorem uniform_high
    (family : ∀ d, Set (Model d)) (E : ℕ → ℝ) (hlim : Tendsto E atTop (𝓝 0))
    (h : ∀ᶠ d in atTop, 0 ≤ E d ∧ ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      RepairData K.c k K.μ 1 1 (E d)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K ∈ family d, ∀ n ≥ d+1, Mix K.c n K.μ := by
  obtain ⟨D, hD⟩ := sufficiently_high (by norm_num : (0:ℝ) < 1) le_rfl family E hlim h
  exact ⟨D, fun d hd K hK => hD d hd K hK K.μ K.prob K.ctr (fun s _ => by simp)⟩

#print axioms Mix.append
#print axioms Mix.centered
#print axioms all_lengths
#print axioms exact_of_approx
#print axioms rotate
#print axioms exact_of_repair
#print axioms sufficiently_high
#print axioms uniform_high
#print axioms depth_cost
#print axioms build_repair
#print axioms high_from_estimates
#print axioms restrict_raw
#print axioms high_from_raw
#print axioms rate_zero
#print axioms high_from_blocks
#print axioms sharp
#print axioms radius_contraction
#print axioms segments
#print axioms explicit9000
#print axioms explicit14000
end ConvexMix

namespace ConvexMix.Body
theorem uniform9000 {d n : ℕ} (K : Body d) (hd : 9000 ≤ d)
    (hs : 9000 ≤ d → PriceStep K.coords K.uniform 14 9000 0.27 1.8127 673.9)
    (hn : d+1 ≤ n) : K.Balanced n K.uniform :=
  K.realize (explicit9000 K.coords K.uniform hd hs hn)

theorem uniform14000 {d n : ℕ} (K : Body d) (hd : 14000 ≤ d)
    (hs : 14000 ≤ d → PriceStep K.coords K.uniform 25 14000 0.24 1.8654 992.7)
    (hn : d+1 ≤ n) : K.Balanced n K.uniform :=
  K.realize (explicit14000 K.coords K.uniform hd hs hn)

#print axioms prob
#print axioms realize
#print axioms prescribed
#print axioms wang_of_inputs
#print axioms uniform9000
#print axioms uniform14000
end ConvexMix.Body
