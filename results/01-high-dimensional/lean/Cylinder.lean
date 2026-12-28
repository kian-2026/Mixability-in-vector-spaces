import UniformVolume
import Poincare
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set Filter
open scoped ENNReal unitInterval
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

/-!
# Lifting a marginal to a unit cylinder and projecting a mix

We put the interval coordinate first.  Every projection and every lifting
is defined on points of the bodies themselves, including their boundaries.
-/

variable {d e n : ℕ}

def cylinderSplit (d : ℕ) : (Fin (d+1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0

theorem cylinderSplit_apply (x : Fin (d+1) → ℝ) :
    cylinderSplit d x = (x 0, fun j => x j.succ) := by
  change (x 0, fun j => x (Fin.succAbove 0 j)) = _
  rw [Fin.succAbove_zero]

theorem cylinderSplit_volume (d : ℕ) :
    MeasurePreserving (cylinderSplit d) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0

def cylinderSet (K : Body d) : Set (Fin (d+1) → ℝ) :=
  {x | x 0 ∈ I ∧ (fun i => x i.succ) ∈ K.K}

theorem cylinderSet_preimage (K : Body d) :
    K.cylinderSet = cylinderSplit d ⁻¹' (I ×ˢ K.K) := by
  ext x
  rw [Set.mem_preimage, cylinderSplit_apply]
  rfl

theorem cylinderSet_volume (K : Body d) : volume K.cylinderSet = volume K.K := by
  rw [K.cylinderSet_preimage, (cylinderSplit_volume d).measure_preimage
    (measurableSet_Icc.prod K.compact.measurableSet).nullMeasurableSet, Measure.prod_prod]
  simp [Real.volume_Icc]

theorem cylinderSet_compact (K : Body d) : IsCompact K.cylinderSet := by
  let f : ℝ × (Fin d → ℝ) → Fin (d+1) → ℝ :=
    fun p => Fin.cons (α := fun _ => ℝ) p.1 p.2
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp [f] <;> fun_prop
  have he : K.cylinderSet = f '' (I ×ˢ K.K) := by
    ext x
    constructor
    · intro h
      exact ⟨(x 0, fun i => x i.succ), h, Fin.cons_self_tail x⟩
    · rintro ⟨⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
      simp only [cylinderSet, mem_ofPred_eq, f, Fin.cons_zero, Fin.cons_succ]
      exact ⟨ht,hy⟩
  rw [he]
  exact (isCompact_Icc.prod K.compact).image hf

/-- The cylinder [0,1] × K, as a body in dimension d+1. -/
def cylinder (K : Body d) : Body (d+1) where
  K := K.cylinderSet
  compact := K.cylinderSet_compact
  convex := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_Icc (0:ℝ) 1 hx.1 hy.1 ha hb hab,
      K.convex hx.2 hy.2 ha hb hab⟩
  pos := K.cylinderSet_volume.symm ▸ K.pos

def layerLaw : Measure I := (volume : Measure ℝ).comap (Subtype.val : I → ℝ)

instance layerLaw_probability : IsProbabilityMeasure layerLaw := by
  constructor
  rw [layerLaw, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

theorem layerLaw_map : layerLaw.map Subtype.val = volume.restrict I := by
  rw [layerLaw, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
    Subtype.range_coe]

def baseProjection (K : Body d) : K.cylinder.K → K.K :=
  fun x => ⟨fun i => x.val i.succ, x.property.2⟩

def addLayer (K : Body d) : I × K.K → K.cylinder.K := fun p =>
  ⟨Fin.cons (α := fun _ => ℝ) p.1.val p.2.val, by
    change _ ∈ I ∧ _ ∈ K.K
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨p.1.property, p.2.property⟩⟩

theorem measurable_baseProjection (K : Body d) : Measurable K.baseProjection := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval (fun i => (measurable_pi_apply i.succ).comp measurable_subtype_coe)

theorem measurable_addLayer (K : Body d) : Measurable K.addLayer := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa [Function.comp_def] using (measurable_subtype_coe.comp measurable_fst :
      Measurable (fun p : I × K.K => p.1.val))
  | succ j =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)

theorem baseProjection_addLayer (K : Body d) (p : I × K.K) :
    K.baseProjection (K.addLayer p) = p.2 := by
  apply Subtype.ext
  funext i
  simp [baseProjection, addLayer]

theorem baseProjection_onto (K : Body d) : Function.Surjective K.baseProjection :=
  fun x => ⟨K.addLayer (0,x), K.baseProjection_addLayer (0,x)⟩

def cylinderLaw (K : Body d) (ν : Measure K.K) : Measure K.cylinder.K :=
  (layerLaw.prod ν).map K.addLayer

instance cylinderLaw_probability (K : Body d) (ν : Measure K.K) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (K.cylinderLaw ν) :=
  ⟨by rw [cylinderLaw, Measure.map_apply K.measurable_addLayer MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem projection_law (K : Body d) (ν : Measure K.K) [SFinite ν] :
    (K.cylinderLaw ν).map K.baseProjection = ν := by
  rw [cylinderLaw, Measure.map_map K.measurable_baseProjection K.measurable_addLayer,
    show K.baseProjection ∘ K.addLayer = Prod.snd from funext K.baseProjection_addLayer]
  exact measurePreserving_snd.map_eq

theorem cylinderLaw_uniform (K : Body d) :
    K.cylinderLaw K.uniform = K.cylinder.uniform := by
  apply (MeasurableEmbedding.subtype_coe K.cylinder.compact.measurableSet).map_injective
  apply (cylinderSplit d).measurableEmbedding.map_injective
  have hcomp :
      (cylinderSplit d) ∘ (Subtype.val ∘ K.addLayer) =
        Prod.map (Subtype.val : I → ℝ) (Subtype.val : K.K → Fin d → ℝ) := by
    funext p
    simp [Function.comp_def, cylinderSplit_apply, addLayer, Prod.map]
  rw [cylinderLaw, Measure.map_map measurable_subtype_coe K.measurable_addLayer,
    Measure.map_map (cylinderSplit d).measurable
      (measurable_subtype_coe.comp K.measurable_addLayer),
    hcomp, ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
    layerLaw_map, K.uniform_map_val, Measure.prod_smul_right, Measure.prod_restrict,
    K.cylinder.uniform_map_val, Measure.map_smul _ (cylinderSplit d).measurable.aemeasurable,
    show K.cylinder.K = K.cylinderSet from rfl, K.cylinderSet_volume,
    K.cylinderSet_preimage, ← MeasurableEquiv.restrict_map,
    (cylinderSplit_volume d).map_eq]

theorem projection_uniform (K : Body d) :
    K.cylinder.uniform.map K.baseProjection = K.uniform := by
  rw [← K.cylinderLaw_uniform, K.projection_law]

theorem cylinderLaw_band (K : Body d) {ν : Measure K.K} [IsProbabilityMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Band K.uniform a b ν) :
    Band K.cylinder.uniform a b (K.cylinderLaw ν) := by
  obtain ⟨hl, hu⟩ := h.measures ha hb
  have h₁ : ENNReal.ofReal a • K.cylinder.uniform ≤ K.cylinderLaw ν := by
    rw [← K.cylinderLaw_uniform, cylinderLaw, cylinderLaw,
      ← Measure.map_smul _ K.measurable_addLayer.aemeasurable, ← Measure.prod_smul_right]
    exact Measure.map_mono (Measure.prod_mono le_rfl hl) K.measurable_addLayer
  have h₂ : K.cylinderLaw ν ≤ ENNReal.ofReal b • K.cylinder.uniform := by
    rw [← K.cylinderLaw_uniform, cylinderLaw, cylinderLaw,
      ← Measure.map_smul _ K.measurable_addLayer.aemeasurable, ← Measure.prod_smul_right]
    exact Measure.map_mono (Measure.prod_mono le_rfl hu) K.measurable_addLayer
  intro S _
  have hS : (ENNReal.ofReal b • K.cylinder.uniform) S ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hp := And.intro (ENNReal.toReal_mono (measure_ne_top _ _) (h₁ S))
    (ENNReal.toReal_mono hS (h₂ S))
  simpa only [Measure.real_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using hp

/-- All old coordinates of the centroid are unchanged by forming the cylinder. -/
theorem cylinder_centroid_succ (K : Body d) (j : Fin d) :
    K.cylinder.centroid j.succ = K.centroid j := by
  unfold centroid
  have hm : Measurable (fun x : K.K => x.val j) := (measurable_pi_apply j).comp measurable_subtype_coe
  rw [← K.projection_uniform, integral_map K.measurable_baseProjection.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem cylinderLaw_centered (K : Body d) {ν : Measure K.K} [IsProbabilityMeasure ν]
    (h : Centered K.coords ν) : Centered K.cylinder.coords (K.cylinderLaw ν) := by
  intro j
  cases j using Fin.cases with
  | zero =>
    have aux (P : Measure K.K) [IsProbabilityMeasure P] :
        (∫ x, K.cylinder.coords 0 x ∂K.cylinderLaw P) =
          ∫ t : I, t.val - K.cylinder.centroid 0 ∂layerLaw := by
      rw [cylinderLaw, integral_map K.measurable_addLayer.aemeasurable
        (K.cylinder.reg 0).1.aestronglyMeasurable]
      simp only [coords, addLayer, Fin.cons_zero]
      simpa only [probReal_univ, one_smul] using
        (integral_fun_fst (ν := P) (μ := layerLaw)
          (fun t : I => t.val - K.cylinder.centroid 0))
    rw [aux ν, ← aux K.uniform, K.cylinderLaw_uniform]
    exact K.cylinder.center 0
  | succ i =>
    have he : K.cylinder.coords i.succ = K.coords i ∘ K.baseProjection := by
      funext x
      simp [coords, K.cylinder_centroid_succ, baseProjection]
    simp only [he, Function.comp_apply]
    rw [← integral_map K.measurable_baseProjection.aemeasurable
      (K.reg i).1.aestronglyMeasurable, K.projection_law]
    exact h i

/-- Project a simultaneous coupling. No exceptions in the sum identity are introduced. -/
theorem project_balanced (K : Body d) {ν : Measure K.K} [IsProbabilityMeasure ν]
    (h : K.cylinder.Balanced n (K.cylinderLaw ν)) : K.Balanced n ν := by
  obtain ⟨Ω,mΩ,P,Y,hP,hY,hS⟩ := h
  refine ⟨Ω,mΩ,P,fun i => K.baseProjection ∘ Y i,hP,?_,?_⟩
  · intro i
    refine ⟨K.measurable_baseProjection.comp (hY i).1,?_⟩
    rw [← Measure.map_map K.measurable_baseProjection (hY i).1, (hY i).2, K.projection_law]
  · intro ω
    funext j
    simpa only [Function.comp_apply, baseProjection, Finset.sum_apply, Pi.smul_apply,
      K.cylinder_centroid_succ] using congrFun (hS ω) j.succ

theorem project_uniform_balanced (K : Body d)
    (h : K.cylinder.Balanced n K.cylinder.uniform) : K.Balanced n K.uniform :=
  K.project_balanced (by rw [K.cylinderLaw_uniform]; exact h)

/-- A universal count in dimension e remains universal in any smaller dimension. -/
theorem project_count (hde : d ≤ e)
    (h : ∀ Q : Body e, Q.Balanced n Q.uniform) :
    ∀ K : Body d, K.Balanced n K.uniform := by
  induction e with
  | zero =>
    have hd : d = 0 := by omega
    subst d
    exact h
  | succ e ih =>
    by_cases he : d = e+1
    · subst d
      exact h
    exact ih (by omega) (fun K => K.project_uniform_balanced (h K.cylinder))

/-- The same projection for every prescribed law in a common density band. -/
theorem project_count_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hde : d ≤ e)
    (h : ∀ Q : Body e, ∀ ν : Measure Q.K, IsProbabilityMeasure ν →
      Centered Q.coords ν → Band Q.uniform a b ν → Q.Balanced n ν) :
    ∀ K : Body d, ∀ ν : Measure K.K, IsProbabilityMeasure ν →
      Centered K.coords ν → Band K.uniform a b ν → K.Balanced n ν := by
  induction e with
  | zero =>
    have hd : d = 0 := by omega
    subst d
    exact h
  | succ e ih =>
    by_cases he : d = e+1
    · subst d
      exact h
    apply ih (by omega)
    intro K ν hν hc hband
    exact K.project_balanced (h K.cylinder (K.cylinderLaw ν) inferInstance
      (K.cylinderLaw_centered hc) (K.cylinderLaw_band ha hb hband))

/-- The critical count in dimension n−1 suffices for every d ≤ n−1. -/
theorem lower_dimensional_counts {D : ℕ}
    (h : ∀ e ≥ D, ∀ Q : Body e, Q.Balanced (e+1) Q.uniform)
    (hn : max (d+1) (D+1) ≤ n) : ∀ K : Body d, K.Balanced n K.uniform := by
  apply project_count (e := n-1) (by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using h (n-1) (by omega)

theorem lower_dimensional_counts_band {a b : ℝ} {D : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ e ≥ D, ∀ Q : Body e, ∀ ν : Measure Q.K, IsProbabilityMeasure ν →
      Centered Q.coords ν → Band Q.uniform a b ν → Q.Balanced (e+1) ν)
    (hn : max (d+1) (D+1) ≤ n) :
    ∀ K : Body d, ∀ ν : Measure K.K, IsProbabilityMeasure ν →
      Centered K.coords ν → Band K.uniform a b ν → K.Balanced n ν := by
  apply project_count_band (e := n-1) ha hb (by omega)
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using h (n-1) (by omega)

/-- Wang's endpoint formulation, restricted to positive dimensions. -/
theorem wang_critical_iff :
    (∀ d ≥ 1, ∀ K : Body d, K.Balanced (d+1) K.uniform) ↔
    (∀ d ≥ 1, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform) := by
  constructor
  · intro h d hd K n hn
    exact lower_dimensional_counts h (by omega : max (d+1) (1+1) ≤ n) K
  · exact fun h d hd K => h d hd K (d+1) le_rfl

end ConvexMix.Body

