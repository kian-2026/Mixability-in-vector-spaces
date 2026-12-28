import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Compatibility of measurable pushforwards with mathlib 4.35. -/
open MeasureTheory

theorem ConvexMix.probability_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
