import Rates
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Convex.Basic

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix
structure Body (d : ℕ) where
  K : Set (Fin d → ℝ)
  compact : IsCompact K
  convex : Convex ℝ K
  pos : 0 < volume K

namespace Body
variable {d : ℕ} (B : Body d)

/-- Normalized product Lebesgue measure on the body itself. -/
def uniform : Measure B.K :=
  (volume B.K)⁻¹ • volume.comap (Subtype.val : B.K → (Fin d → ℝ))

instance prob : IsProbabilityMeasure B.uniform := by
  constructor
  unfold uniform
  rw [Measure.smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe B.compact.measurableSet).comap_apply,
    image_univ, Subtype.range_coe]
  exact ENNReal.inv_mul_cancel B.pos.ne' B.compact.measure_lt_top.ne

def centroid (j : Fin d) : ℝ := ∫ x : B.K, x.val j ∂B.uniform

def coords (j : Fin d) (x : B.K) : ℝ := x.val j - B.centroid j

theorem integ (j : Fin d) (P : Measure B.K) [IsProbabilityMeasure P] :
    Integrable (fun x : B.K => x.val j) P := by
  have : CompactSpace B.K := isCompact_iff_compactSpace.mp B.compact
  exact ((continuous_apply j).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem reg : Regular B.coords := by
  intro j
  constructor
  · exact ((measurable_pi_apply j).comp measurable_subtype_coe).sub measurable_const
  · intro P hP
    exact (B.integ j P).sub (integrable_const _)

theorem center : Centered B.coords B.uniform := by
  intro j
  unfold coords
  rw [integral_sub (B.integ j B.uniform) (integrable_const _), integral_const]
  simp [centroid, Measure.real_def]

def model : Model d := ⟨B.K, inferInstance, B.coords, B.uniform, B.prob, B.reg, B.center⟩

/-- Explicit random vectors on one probability space. -/
def Balanced (n : ℕ) (ν : Measure B.K) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (L : Measure Ω) (Y : Fin n → Ω → B.K),
    IsProbabilityMeasure L ∧ (∀ i, Measurable (Y i) ∧ L.map (Y i) = ν) ∧
      ∀ ω, (∑ i, (Y i ω).val) = (n : ℝ) • B.centroid

theorem realize {n : ℕ} {ν : Measure B.K} (h : Mix B.coords n ν) :
    B.Balanced n ν := by
  obtain ⟨L,hL,hY⟩ := h
  refine ⟨Row B.coords n, inferInstance, L, ev, hL, fun i => ⟨mev i,hY i⟩, ?_⟩
  intro ω
  funext j
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hj := ω.property j
  simpa only [coords, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_eq_zero, ev] using hj

/-- These are the still-external estimates, with common constants over all shapes. -/
def Inputs (a b A C : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ K : Body d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
    BlockEstimate K.coords k K.uniform a b A ∧ Partners K.coords k K.uniform C

theorem prescribed {a b A C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hA : 0 < A) (hC : 0 ≤ C) (h : Inputs a b A C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν := by
  let family : ∀ d, Set (Model d) := fun d => range (model (d := d))
  have aux : ∀ᶠ d in atTop, ∀ K ∈ family d, ∀ k, d+1 ≤ k → k ≤ 2*d+1 →
      BlockEstimate K.c k K.μ a b A ∧ Partners K.c k K.μ C := by
    filter_upwards [h] with d hd
    rintro _ ⟨K,rfl⟩
    exact hd K
  obtain ⟨D,hD⟩ := high_from_blocks ha hab hA hC family aux
  refine ⟨D, ?_⟩
  intro d hd K ν hν hc hb n hn
  exact K.realize (hD d hd K.model ⟨K,rfl⟩ ν hν hc hb n hn)

theorem wang_of_inputs {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (h : Inputs 1 1 A C) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform := by
  obtain ⟨D,hD⟩ := prescribed (by norm_num : (0:ℝ) < 1) le_rfl hA hC h
  exact ⟨D, fun d hd K => hD d hd K K.uniform K.prob K.center (fun s _ => by simp)⟩
end Body
end ConvexMix
