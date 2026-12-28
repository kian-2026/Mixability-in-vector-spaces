import KantorovichCompact
import External

/-!
# Attainment of the quadratic transport bound on an embedded compact space

Pull dual test functions back along the two projections of any admissible
Euclidean coupling. Their integral difference is bounded by its cost,
hence by the infimum of costs. Compact duality on the original space
produces a coupling at the stated bound without a strict error term.
-/

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.DensityPath

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A finite upper bound on Euclidean transport cost is attained as an
upper bound for an actual coupling of the two original laws. -/
theorem attain {X : Type} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompactSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : X → E} (hY : Continuous Y) (inj : Function.Injective Y) {A : ℝ}
    (h : transportSq (μ.map Y) (ν.map Y) ≤ (↑A : EReal)) :
    ∃ π : Measure (X × X), IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν ∧
      (∫ z, ‖Y z.1 - Y z.2‖^2 ∂π) ≤ A := by
  obtain ⟨x₀, _⟩ := (Eventually.of_forall (f := ae μ) fun _ => trivial).exists
  let : Nonempty X := ⟨x₀⟩
  let e := (hY.isClosedEmbedding inj).measurableEmbedding
  let R := e.invFun
  have hR : Measurable R := e.measurable_invFun
  have hRY : Function.LeftInverse R Y := e.leftInverse_invFun
  let c := fun (_ : ℕ) (z : X × X) => ‖Y z.1 - Y z.2‖^2
  have hc : ∀ n, Continuous (c n) := fun _ =>
    ((hY.comp continuous_fst).sub (hY.comp continuous_snd)).norm.pow 2
  have dual : ∀ f g : X → ℝ, Continuous f → Continuous g →
      (∀ x y, ∃ n, f y - g x ≤ c n (x,y)) →
      (∫ y, f y ∂ν) - (∫ x, g x ∂μ) ≤ A := by
    intro f g hf hg hp
    refine EReal.coe_le_coe_iff.mp (le_trans ?_ h)
    unfold transportSq
    refine le_iInf fun π => le_iInf fun ⟨_, h₁, h₂, hi⟩ => ?_
    have pull (p : E × E → E) (hh : Measurable p) (ρ : Measure X)
        (hm : π.map p = ρ.map Y) :
        π.map (R ∘ p) = ρ ∧ ∀ᵐ z ∂π, Y (R (p z)) = p z := by
      constructor
      · rw [← Measure.map_map hR hh, hm, Measure.map_map hR hY.measurable, hRY.id,
          Measure.map_id]
      · have hr : ∀ᵐ t ∂π.map p, Y (R t) = t := by
          rw [hm, e.ae_map_iff]
          exact Eventually.of_forall fun x => congrArg Y (hRY x)
        exact ae_of_ae_map hh.aemeasurable hr
    obtain ⟨hfst, hfstae⟩ := pull Prod.fst measurable_fst μ h₁
    obtain ⟨hsnd, hsndae⟩ := pull Prod.snd measurable_snd ν h₂
    have ig : Integrable (fun z => g (R z.1)) π := by
      have ig' : Integrable g (π.map (R ∘ Prod.fst)) := by
        rw [hfst]
        exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact ig'.comp_measurable (hR.comp measurable_fst)
    have iF : Integrable (fun z => f (R z.2)) π := by
      have iF' : Integrable f (π.map (R ∘ Prod.snd)) := by
        rw [hsnd]
        exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact iF'.comp_measurable (hR.comp measurable_snd)
    apply EReal.coe_le_coe_iff.mpr
    rw [← hfst, ← hsnd, integral_map (hR.comp measurable_snd).aemeasurable
      hf.aestronglyMeasurable, integral_map (hR.comp measurable_fst).aemeasurable
      hg.aestronglyMeasurable]
    simp only [Function.comp_apply]
    rw [← integral_sub iF ig]
    apply integral_mono_ae (iF.sub ig) hi
    filter_upwards [hfstae, hsndae] with z hx hy
    obtain ⟨n, bound⟩ := hp (R z.1) (R z.2)
    simpa only [c, hx, hy, Pi.sub_apply] using bound
  obtain ⟨π, hπ, h₁, h₂, hA⟩ := Kantorovich.compact_dual X μ ν inferInstance
    inferInstance A c hc (fun _ _ => sq_nonneg _) dual
  exact ⟨π, hπ, h₁, h₂, hA 0⟩

end ConvexMix.DensityPath
