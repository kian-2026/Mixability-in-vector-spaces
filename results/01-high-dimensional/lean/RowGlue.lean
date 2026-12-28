import RowInputs

/-! Lift four locally corrected row laws with the same inputs to one
space. The outputs add to zero whenever the four local repairs succeed. -/
open MeasureTheory ProbabilityTheory Set Filter
open ConvexMix.Group
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

variable {d n m : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem near_halves (m : ℕ) : |((m/2:ℕ):ℝ)-(m-m/2:ℕ)| ≤ 1 := by
  have h₁ : (((m/2:ℕ):ℝ)) ≤ (m-m/2:ℕ)+ (1:ℝ) := by
    exact_mod_cast (show m/2 ≤ m-m/2+1 by omega)
  have h₂ : ((m-m/2:ℕ):ℝ) ≤ (m/2:ℕ)+(1:ℝ) := by
    exact_mod_cast (show m-m/2 ≤ m/2+1 by omega)
  rw [abs_le]
  constructor <;> linarith

theorem seed_exists (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] E)
    (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (h : SteinInput (K.uniform.map (K.white L))) (hm : 8000 ≤ m) :
    Nonempty (Seed K.uniform (K.white L) (sizes m)) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hy : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  obtain ⟨P,hp,h1,h2,hv⟩ := K.lemma5_rows L hd hi h
    (l := m/2/2) (k := m/2-m/2/2) (by omega) (by omega) (near_halves (m/2))
  obtain ⟨R,hr,h3,h4,hw⟩ := K.lemma5_rows L hd hi h
    (l := (m-m/2)/2) (k := m-m/2-(m-m/2)/2) (by omega) (by omega) (near_halves (m-m/2))
  exact seed_of_rows hy h1 h2 h3 h4 hv hw

variable {μ : Measure X} {Y : X → EuclideanSpace ℝ (Fin d)} {len : Fin 4 → ℕ}
    {H : Fin 4 → Type} [∀ i, MeasurableSpace (H i)] [∀ i, StandardBorelSpace (H i)]

/-- Glue by disintegration, preserving every local history law. The
opposite sums need not be independent across the four histories. -/
theorem Seed.glue (S : Seed μ Y len)
    (ρ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (g : ∀ i, H i → E × (Fin (len i) → X))
    (hg : ∀ i, MeasurePreserving (g i) (ρ i) ((S.ξ i).prod (Measure.pi fun _ => μ))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ∀ i, Ω → H i),
      IsProbabilityMeasure P ∧ (∀ i, MeasurePreserving (Z i) P (ρ i)) ∧
      ∀ᵐ w ∂P, (∑ i, (rowSum Y (g i (Z i w)).2 - (1/2:ℝ) • (g i (Z i w)).1)) = 0 := by
  obtain ⟨Ω,mΩ,P,r,Z,hP,_,hZ,he⟩ := Shared.join ρ S.read g
    (fun i => (S.preserves i).measurable) (fun i => (hg i).measurable)
    (fun i => (S.preserves i).map_eq.trans (hg i).map_eq.symm)
  refine ⟨Ω,mΩ,P,Z,hP,hZ,?_⟩
  filter_upwards [he] with w hw
  simp_rw [← hw]
  exact S.cancel _

theorem Seed.simultaneous (S : Seed μ Y len)
    (ρ : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (g : ∀ i, H i → E × (Fin (len i) → X))
    (hg : ∀ i, MeasurePreserving (g i) (ρ i) ((S.ξ i).prod (Measure.pi fun _ => μ)))
    (B : ∀ i, Set (H i)) (hb : ∀ i, MeasurableSet (B i))
    (out : ∀ i, H i → Fin (len i) → X)
    (ho : ∀ i, ∀ᵐ h ∂ρ i, h ∉ B i →
      rowSum Y (out i h) = rowSum Y (g i h).2 - (1/2:ℝ) • (g i h).1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ∀ i, Ω → H i)
      (A : Set Ω), IsProbabilityMeasure P ∧ (∀ i, MeasurePreserving (Z i) P (ρ i)) ∧
      MeasurableSet A ∧ P.real A ≤ (∑ i, (ρ i).real (B i)) ∧
      ∀ᵐ w ∂P, w ∉ A → (∑ i, rowSum Y (out i (Z i w))) = 0 := by
  obtain ⟨Ω,mΩ,P,Z,hP,hZ,he⟩ := S.glue ρ g hg
  let bad (i) := Z i ⁻¹' B i
  refine ⟨Ω,mΩ,P,Z,⋃ i, bad i,hP,hZ,
    MeasurableSet.iUnion (fun i => (hZ i).measurable (hb i)),?_,?_⟩
  · have hp (i) : P.real (bad i) = (ρ i).real (B i) := by
      unfold Measure.real bad
      rw [← (hZ i).map_eq,Measure.map_apply (hZ i).measurable (hb i)]
    simp_rw [← hp]
    exact measureReal_iUnion_fintype_le bad
  · have ho' := ae_all_iff.mpr (fun i => (hZ i).quasiMeasurePreserving.ae (ho i))
    filter_upwards [he,ho'] with w hw hw' h
    refine (Finset.sum_congr rfl ?_).trans hw
    exact fun i _ => hw' i (fun k => h (mem_iUnion.mpr ⟨i,k⟩))

end ConvexMix.Schedule
