import RowTranscript
import PriceExponential

open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule.Forecast

/-!
# Predictable laws of the samples in a transcript

The joint law of a history view and its next output gives the required
conditional expectation for every bounded measurable real test.
-/

variable {X H J : Type} [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace J]
    {μ : Measure X} {Q : Measure H} {Q' : Measure J}
    (F : Forecast μ Q) {f : X → ℝ} {M : ℝ}

def κ : ProbabilityTheory.Kernel H X := F.predict.comap F.view F.read

instance κ_markov : IsMarkovKernel F.κ := by unfold κ; infer_instance

theorem κ_apply (h : H) : F.κ h = F.predict (F.view h) := rfl

theorem κ_band (h : H) : Band μ (1-F.bill h) (1+F.bill h) (F.κ h) := F.band (F.view h)

theorem bill_bounds (h : H) : 0 ≤ F.bill h ∧ F.bill h ≤ 1 := F.bounds (F.view h)

theorem pull_κ {π : J → H} (hπ : MeasurePreserving π Q' Q) (j : J) :
    (F.pull hπ).κ j = F.κ (π j) := rfl

theorem pull_cost {π : J → H} (hπ : MeasurePreserving π Q' Q) (j : J) :
    (F.pull hπ).bill j = F.bill (π j) := rfl

theorem predictable_test (hf : Measurable f) :
    Measurable[F.past] (fun h => ∫ x, f x ∂F.κ h) :=
  (hf.stronglyMeasurable.integral_kernel (κ := F.predict)).measurable.comp F.observed

theorem predictable_mean (M : ℝ) (hf : Measurable f) :
    Measurable[F.past] (fun h => ∫ x, Price.truncated M (f x) ∂F.κ h) :=
  F.predictable_test (Price.trunc_meas hf)

variable [IsProbabilityMeasure Q]

theorem marginal : F.κ ∘ₘ Q = Q.map F.output := by
  have he := congrArg Measure.snd F.law
  rw [Measure.snd_map_prodMk F.read F.meas,Measure.snd_compProd,
    Measure.bind_map F.read.aemeasurable F.predict.measurable.aemeasurable] at he
  exact he.symm

theorem test_mean (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M) :
    (fun h => ∫ x, f x ∂F.κ h) =ᵐ[Q] Q[fun h => f (F.output h) | F.past] := by
  have hi : Integrable (fun h => f (F.output h)) Q :=
    Integrable.of_bound (hf.comp F.meas).aestronglyMeasurable M (Eventually.of_forall fun h => hb _)
  have hj : Integrable (fun h => ∫ x, f x ∂F.κ h) Q := by
    apply Integrable.of_bound ((F.predictable_test hf).mono F.sub le_rfl).aestronglyMeasurable M
    filter_upwards with h
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := F.κ h) (f := f) (Eventually.of_forall hb)
  apply ae_eq_condExp_of_forall_setIntegral_eq F.sub hi
    (fun _ _ _ => hj.integrableOn) _ (F.predictable_test hf).aestronglyMeasurable
  intro S hS _
  obtain ⟨U,hU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hm : Measurable (fun a => ∫ x, f x ∂F.predict a) :=
    (hf.stronglyMeasurable.integral_kernel (κ := F.predict)).measurable
  have hc : Integrable (fun p : F.A × X => f p.2) ((Q.map F.view).compProd F.predict) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable M
      (Eventually.of_forall fun p => hb p.2)
  have he := Measure.setIntegral_compProd hU MeasurableSet.univ hc.integrableOn
  simp only [Measure.restrict_univ] at he
  rw [← F.law,setIntegral_map (f := fun p : F.A × X => f p.2) (hU.prod MeasurableSet.univ)
    (hf.comp measurable_snd).aestronglyMeasurable (F.read.prodMk F.meas).aemeasurable,
    Set.mk_preimage_prod,Set.preimage_univ,Set.inter_univ,
    setIntegral_map hU hm.aestronglyMeasurable F.read.aemeasurable] at he
  exact he.symm

theorem mean (hM : 0 < M) (hf : Measurable f) :
    (fun h => ∫ x, Price.truncated M (f x) ∂F.κ h) =ᵐ[Q]
      Q[fun h => Price.truncated M (f (F.output h)) | F.past] := by
  apply F.test_mean (Price.trunc_meas hf) (M := M)
  intro x
  rw [Real.norm_of_nonneg (Price.trunc_bounds hM _).1]
  exact (Price.trunc_bounds hM _).2

end ConvexMix.Schedule.Forecast

