import PriceConsequences

/-!
# Corollary 1 on equivalence classes in L¹

Changing a representative requires shrinking the common conull set of
allowed points. This operation makes no assumption about absolute
continuity of the joint configuration law.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d n : ℕ} {u : Fin d → X → ℝ} {f g : X → ℝ}

theorem Feasible.congr_ae (h : Feasible μ u n f) (he : f =ᵐ[μ] g) :
    Feasible μ u n g := by
  obtain ⟨G,hG,hf⟩ := h
  refine ⟨G ∩ {x | f x = g x},hG.and he,?_⟩
  intro r hr hz
  exact (hf r (fun i => (hr i).1) hz).trans_eq
    (Finset.sum_congr rfl (fun i _ => (hr i).2))

theorem distance_congr_ae (he : f =ᵐ[μ] g) :
    distance μ u f = distance μ u g := by
  refine iInf_congr fun v => integral_congr_ae ?_
  filter_upwards [he] with x hx
  rw [hx]

/-- Existence of a feasible representative of a given L¹ price. -/
def AdmissibleClass (μ : Measure X) (u : Fin d → X → ℝ) (n : ℕ) (F : X →₁[μ] ℝ) : Prop :=
  ∃ f : X → ℝ, f =ᵐ[μ] F ∧ Feasible μ u n f

theorem admissible_iff (F : X →₁[μ] ℝ) (he : f =ᵐ[μ] F) :
    AdmissibleClass μ u n F ↔ Feasible μ u n f := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact h.congr_ae (hg.trans he.symm)
  · exact fun h => ⟨f,he,h⟩

end ConvexMix.Price

namespace ConvexMix.Body
open Price

/-- All representatives of an admissible class obey the same inequality
and equality criterion. In particular the ν-integral is well-defined. -/
theorem corollary1_L1 {a b c : ℝ} (hc : 0 < c) (hca : c < a)
    (ha : a ≤ 1) (hb : 1 ≤ b) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, ∀ F : K.K →₁[K.uniform] ℝ, AdmissibleClass K.uniform K.coords n F →
      ∀ f : K.K → ℝ, f =ᵐ[K.uniform] F →
        Integrable f ν ∧ (∫ x, f x ∂ν) = (∫ x, F x ∂ν) ∧
        distance K.uniform K.coords f = distance K.uniform K.coords F ∧
        c * distance K.uniform K.coords f ≤ (∫ x, f x ∂ν) ∧
        ((∫ x, f x ∂ν) = 0 ↔ ∃ v : Fin d → ℝ, f =ᵐ[K.uniform] linear K.coords v) := by
  obtain ⟨D,hD⟩ := corollary1_verified hc hca ha hb
  refine ⟨D,?_⟩
  intro d hd K ν hp hν hband n hn F hF f he
  have hf := (L1.integrable_coeFn F).congr he.symm
  have hle := upper hband (zero_le_one.trans hb)
  exact ⟨(hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hle,
    integral_congr_ae ((ac hle).ae_le he),distance_congr_ae he,
    hD d hd K ν hp hν hband n hn f hf ((admissible_iff F he).mp hF)⟩

end ConvexMix.Body
