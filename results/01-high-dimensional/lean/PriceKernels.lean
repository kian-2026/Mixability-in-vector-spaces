import Port435
import PriceSlots
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# From predictive kernels to the price slots

A history kernel can be composed with the history map to obtain a
kernel on the original probability space. Its marginal identity suffices
for the tower identity used in the price calculation. This does not assert
any independence across the four histories.
-/
open MeasureTheory Filter Set ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → X} {κ : ProbabilityTheory.Kernel Ω X}

omit [IsProbabilityMeasure μ] in
/-- Both integrability and the integral identity are automatic when the
history kernel has the actual marginal of the site. -/
theorem tower_of_kernel (hm : Measurable Y) (hk : κ ∘ₘ μ = μ.map Y)
    {g : X → ℝ} (hi : Integrable g (μ.map Y)) :
    Integrable (fun w => ∫ x, g x ∂κ w) μ ∧
      (∫ w, g (Y w) ∂μ) = ∫ w, ∫ x, g x ∂κ w ∂μ := by
  have h : Integrable g ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by
    rw [ProbabilityTheory.Kernel.comp_apply,ProbabilityTheory.Kernel.const_apply]
    rwa [hk]
  have he := ProbabilityTheory.Kernel.integral_comp h
  rw [ProbabilityTheory.Kernel.comp_apply,ProbabilityTheory.Kernel.const_apply,hk,
    integral_map hm.aemeasurable hi.aestronglyMeasurable] at he
  exact ⟨h.integral_comp, he⟩

theorem dominated_kernel (hk : κ ∘ₘ μ = μ.map Y) {ν : Measure X}
    (h : ∀ᵐ w ∂μ, κ w ≤ ν) : μ.map Y ≤ ν := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [← hk,Measure.bind_apply hs κ.measurable.aemeasurable]
  apply (lintegral_mono_ae (g := fun _ => ν s) ?_).trans
  · simp
  · filter_upwards [h] with w hw
    exact hw s

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {K : Body d} {f : K.K → ℝ} {u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Fin n → Ω → K.K} {t : ℕ} {G : ℝ}

theorem slots_of_kernels (hf : Continuous f) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {σ : Measure K.K} (ht : K.TiltedPrice f u σ)
    (J : Finset (Fin n)) (hj : J.card = 4*t)
    (κ : Fin n → ProbabilityTheory.Kernel Ω K.K) (hκ : ∀ i, IsMarkovKernel (κ i))
    (hy : ∀ i, Measurable (Y i)) (hk : ∀ i, κ i ∘ₘ μ = μ.map (Y i))
    (b : Fin n → Ω → ℝ) (hb : ∀ i, Integrable (b i) μ)
    (hcost : (∑ i, ∫ w, b i w ∂μ) ≤ G)
    (hlaw : ∀ i, ∀ᵐ w ∂μ,
      (i ∈ J → b i w = 0 ∧ κ i w = σ) ∧
      (i ∉ J → 0 ≤ b i w ∧ b i w ≤ 1 ∧ Band K.uniform (1-b i w) (1+b i w) (κ i w))) :
    let z := fun i w => ∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂κ i w
    (∀ i, μ.map (Y i) ≤ ENNReal.ofReal 2 • K.uniform) ∧
      ∃ S : K.PriceSlots f u μ Y (fun w => ∑ i, z i w) t G,
        S.J = J ∧ S.z = z ∧ S.b = b ∧ S.a = (fun i w => ∫ x, f x ∂κ i w) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hprob (i) := ConvexMix.probability_map (μ := μ) (hy i).aemeasurable
  have hi (i) := tower_of_kernel (hy i) (hk i)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hclip : Continuous (fun x => min (max (-f x) 0) (2.52*Real.sqrt d)) :=
    (hf.neg.max continuous_const).min continuous_const
  have hz (i) := tower_of_kernel (hy i) (hk i)
    (hclip.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  constructor
  · intro i
    apply dominated_kernel (hk i)
    filter_upwards [hlaw i] with w hw
    have hd : Band K.uniform 0 2 (κ i w) := by
      intro s hs
      constructor
      · simp [measureReal_nonneg]
      · have hm : 0 ≤ K.uniform.real s := measureReal_nonneg
        by_cases h : i ∈ J
        · rw [(hw.1 h).2]
          apply (ht.2.2.1 s hs).2.trans
          exact mul_le_mul_of_nonneg_right (by nlinarith) hm
        · obtain ⟨_,hle,hband⟩ := hw.2 h
          apply (hband s hs).2.trans
          exact mul_le_mul_of_nonneg_right (by linarith) hm
    exact upper hd (by norm_num)
  · have hloc : ∀ i, ∀ᵐ w ∂μ, ∃ ρ : Measure K.K, IsProbabilityMeasure ρ ∧
        (∫ x, f x ∂κ i w) = (∫ x, f x ∂ρ) ∧
        (∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂κ i w) =
          (∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂ρ) ∧
        (i ∈ J → b i w = 0 ∧ K.TiltedPrice f u ρ) ∧
        (i ∉ J → 0 ≤ b i w ∧ b i w ≤ 1 ∧ Band K.uniform (1-b i w) (1+b i w) ρ) := by
      intro i
      filter_upwards [hlaw i] with w hw
      refine ⟨κ i w,inferInstance,rfl,rfl,fun hj' => ⟨(hw.1 hj').1,?_⟩,hw.2⟩
      rw [(hw.1 hj').2]
      exact ht
    exact ⟨⟨J,hj,_,b,_,fun i => (hi i).1,hb,fun i => (hz i).1,
      Eventually.of_forall fun _ => rfl,fun i => (hi i).2,hcost,hloc⟩,rfl,rfl,rfl,rfl⟩

end ConvexMix.Body
