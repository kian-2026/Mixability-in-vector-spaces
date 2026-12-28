import ShiftLaw
import RecoverContrast
import TiltSelect

/-! Prescribed mean displacement by a measurable kernel of the target
and a fresh observation, with the original norm and transport bounds. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.DensityPath
variable {d : ℕ} {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P α κ z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem displacement (hY : Continuous Y) (h0 : (∫ x, Y x ∂μ) = 0)
    (ha : 0 ≤ α) {w : E} (hw : α*‖w‖ ≤ 1) {π : Measure (X × X)}
    (ht : TiltFeasible μ Y α κ (stepCost P κ z) w π) :
    IsProbabilityMeasure π ∧ π.fst = μ ∧
    (∫ p, Y p.2 - Y p.1 ∂π) = w ∧
    (∫ p, ‖Y p.1 - Y p.2‖^2 ∂π) ≤ (4*P*κ^2/(1+Real.sqrt (1-z))^2)*‖w‖^2 ∧
    ∃ g : X → ℝ, Measurable g ∧ (∫ x, g x ∂μ) = 0 ∧
      (∀ᵐ x ∂μ, |g x| ≤ α*‖w‖) ∧ (∫ x, g x ^ 2 ∂μ) ≤ (κ*‖w‖)^2 ∧
      π.snd = μ.withDensity (fun x => ENNReal.ofReal (1 + g x)) := by
  obtain ⟨hπ,hf,hb,hc,hm,hcost⟩ := ht
  have : IsProbabilityMeasure π.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hπ
  refine ⟨hπ,hf,?_,hcost,recover_contrast (mul_nonneg ha (norm_nonneg _)) hw hb hc⟩
  have hi (f : X × X → E) (hc : Continuous f) : Integrable f π :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hi (fun p => Y p.2) (hY.comp continuous_snd))
    (hi (fun p => Y p.1) (hY.comp continuous_fst)),
    ← integral_map measurable_snd.aemeasurable hY.aestronglyMeasurable,
    ← integral_map measurable_fst.aemeasurable hY.aestronglyMeasurable]
  change (∫ x, Y x ∂π.snd) - (∫ x, Y x ∂π.fst) = _
  rw [hm,hf,h0,sub_zero]

end ConvexMix.DensityPath

namespace ConvexMix.Body
open DensityPath
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {P α κ z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Lemma 6, second assertion. The kernel takes the pair (target, input).
Its law satisfies all of (15) for each target, including boundary targets. -/
theorem lemma6_shift (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hpair : α = 1.482 ∧ κ = 1.482 ∨ α = 6.3 ∧ κ = 1.04)
    (hz1 : z ≤ 1) :
    ∃ R : Kernel ({w : E // α*‖w‖ ≤ z} × K.K) K.K, IsMarkovKernel R ∧
      ∀ w, let π := K.uniform.compProd (R.comap (Prod.mk w) measurable_prodMk_left)
           IsProbabilityMeasure π ∧ π.fst = K.uniform ∧
           (∫ p, K.white L p.2 - K.white L p.1 ∂π) = w.val ∧
           (∫ p, ‖K.white L p.1 - K.white L p.2‖^2 ∂π) ≤
              (4*P*κ^2/(1+Real.sqrt (1-z))^2)*‖w.val‖^2 ∧
           ∃ g : K.K → ℝ, Measurable g ∧ (∫ x, g x ∂K.uniform) = 0 ∧
             (∀ᵐ x ∂K.uniform, |g x| ≤ α*‖w.val‖) ∧
             (∫ x, g x ^ 2 ∂K.uniform) ≤ (κ*‖w.val‖)^2 ∧
             π.snd = K.uniform.withDensity (fun x => ENNReal.ofReal (1 + g x)) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : Nonempty K.K := nonempty_of_isProbabilityMeasure K.uniform
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have ha : 0 ≤ α := by rcases hpair with h|h <;> linarith [h.1]
  obtain ⟨π,hm,hπ⟩ := measurable_tilt hc ha hz1 (K.white_step L hd hi hp hP hpair hz1)
  let Q : Kernel {w : E // α*‖w‖ ≤ z} (K.K × K.K) := ⟨π,hm⟩
  have : IsMarkovKernel Q := ⟨fun w => (hπ w).1⟩
  refine ⟨Q.condKernel, inferInstance, ?_⟩
  intro w
  have heq : K.uniform.compProd (Q.condKernel.comap (Prod.mk w) measurable_prodMk_left) = Q w := by
    have hfirst : Q.fst w = K.uniform := (hπ w).2.1
    have hdis : (Q.fst.compProd Q.condKernel) w = Q w := by rw [Kernel.disintegrate]
    apply Eq.trans _ hdis
    ext S hs
    rw [Measure.compProd_apply hs, Kernel.compProd_apply hs, hfirst]
    rfl
  rw [heq]
  exact displacement hc (K.white_center_vector L) ha (w.property.trans hz1) (hπ w)

end ConvexMix.Body
