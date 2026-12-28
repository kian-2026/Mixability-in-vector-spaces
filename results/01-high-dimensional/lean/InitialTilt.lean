import DensityLaw
import SteinProduct

/-!
# Initial independent tilted positions in Proposition 2

The law of the opposite group sum is independent of all initial pairs in
this row. No centring of that sum is needed. The variance identity also
covers a row with no tilted position.
-/
open MeasureTheory Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule
variable {d n t : ℕ} {X : Type} [MeasurableSpace X]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem iid_displacement {π : Measure X} [IsProbabilityMeasure π] {D : X → E}
    (hm : Measurable D) (hl : MemLp D 2 π) (hz : (∫ z, D z ∂π) = 0) (t : ℕ) :
    let P := Measure.pi (fun _ : Fin t => π)
    let U := fun w : Fin t → X => ∑ i, D (w i)
    MemLp U 2 P ∧ (∫ w, U w ∂P) = 0 ∧
      (∫ w, ‖U w‖^2 ∂P) = t * ∫ z, ‖D z‖^2 ∂π := by
  intro P U
  have he (i : Fin t) := measurePreserving_eval (fun _ : Fin t => π) i
  have hi (i : Fin t) : MemLp (fun w => D (w i)) 2 P := hl.comp_measurePreserving (he i)
  refine ⟨memLp_finsetSum _ (fun i _ => hi i),?_,?_⟩
  · unfold U
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    exact (integral_map (he i).measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [(he i).map_eq,hz])
  · have hp : IsProbabilityMeasure (π.map D) := probability_map hm.aemeasurable
    have hv : MemLp id 2 (π.map D) :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable hm.aemeasurable).mpr hl
    have h0 : (∫ x, id x ∂π.map D) = 0 :=
      (integral_map hm.aemeasurable continuous_id.aestronglyMeasurable).trans hz
    have hq : (∫ x, ‖id x‖^2 ∂π.map D) = ∫ z, ‖D z‖^2 ∂π :=
      integral_map hm.aemeasurable (continuous_id.norm.pow 2).aestronglyMeasurable
    have hsum : (∫ x, ‖∑ i, id (x i)‖^2 ∂Stein.iid (π.map D) t) =
        t * ∫ z, ‖D z‖^2 ∂π := by
      cases t with
      | zero => simp
      | succ n => rw [Stein.total_variance hv h0 n,hq]
    let F := fun w : Fin t → X => fun i => D (w i)
    have hF : MeasurePreserving F P (Stein.iid (π.map D) t) :=
      ⟨Measurable.of_eval (fun i => hm.comp (measurable_pi_apply i)),
        Measure.pi_map_pi (f := fun _ => D) (fun _ => hm.aemeasurable)⟩
    have hf : Continuous (fun w : Fin t → E => ‖∑ i, id (w i)‖^2) := by fun_prop
    rw [← hF.map_eq, integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable] at hsum
    exact hsum

/-- The negative half of the opposite sum minus the actual initial changes. -/
def initialResidual (Y : X → E) (p : E × (Fin t → X × X)) : E :=
  (-1/2 : ℝ) • p.1 - ∑ i, (Y (p.2 i).2 - Y (p.2 i).1)

variable {π : Measure (X × X)} [IsProbabilityMeasure π]
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ξ]
    {Y : X → EuclideanSpace ℝ (Fin d)} {P Q F : ℝ}

/-- The exact second moment, on the full product of the opposite sum
and the independently coupled input-output pairs. -/
theorem initial_identity (hY : Measurable Y)
    (hl : MemLp (fun z => Y z.2 - Y z.1) 2 π)
    (hz : (∫ z, Y z.2 - Y z.1 ∂π) = 0) (hS : MemLp id 2 ξ) (t : ℕ) :
    MemLp (initialResidual Y) 2 (ξ.prod (Measure.pi fun _ : Fin t => π)) ∧
      (∫ p, ‖initialResidual Y p‖^2 ∂ξ.prod (Measure.pi fun _ : Fin t => π)) =
        (∫ s, ‖s‖^2 ∂ξ)/4 + t * ∫ z, ‖Y z.2 - Y z.1‖^2 ∂π := by
  let D (z : X × X) := Y z.2 - Y z.1
  let U (w : Fin t → X × X) := ∑ i, D (w i)
  let ρ := Measure.pi (fun _ : Fin t => π)
  have hm : Measurable D := (hY.comp measurable_snd).sub (hY.comp measurable_fst)
  obtain ⟨hu,h0,hq⟩ := iid_displacement hm hl hz t
  have hv : MemLp (initialResidual Y) 2 (ξ.prod ρ) :=
    ((hS.comp_fst ρ).const_smul (-1/2 : ℝ)).sub (hu.comp_snd ξ)
  refine ⟨hv,?_⟩
  have hi : Integrable U ρ := hu.integrable (by norm_num)
  have hj : Integrable (fun w => ‖U w‖^2) ρ := hu.norm.integrable_sq
  have inner (s : E) :
      (∫ w, ‖(-1/2 : ℝ) • s - U w‖^2 ∂ρ) = ‖s‖^2/4 + t * ∫ z, ‖D z‖^2 ∂π := by
    let v := (-1/2 : ℝ) • s
    have hk := (hi.const_inner (𝕜 := ℝ) v).const_mul 2
    simp_rw [norm_sub_sq_real]
    rw [integral_add (f := fun w => ‖v‖^2 - 2 * ⟪v,U w⟫)
          ((integrable_const _).sub hk) hj, integral_sub (integrable_const _) hk,
        integral_const_mul, integral_inner hi, h0, inner_zero_right, mul_zero, sub_zero,
        hq, integral_const, probReal_univ, one_smul]
    unfold v
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [integral_prod _ hv.norm.integrable_sq]
  change (∫ s, ∫ w, ‖(-1/2 : ℝ) • s - U w‖^2 ∂ρ ∂ξ) = _
  simp_rw [inner]
  rw [integral_add (f := fun s : E => ‖s‖^2/4) (hS.norm.integrable_sq.div_const 4)
    (integrable_const _),integral_div,integral_const,probReal_univ,one_smul]

/-- Proposition 2, initial error. The slot count need only obey the upper
bound, which includes both the price and the untilted partner case. -/
theorem initial_bound [MetricSpace X] [BorelSpace X] [CompactSpace X]
    (hY : Continuous Y) (hz : (∫ z, Y z.2 - Y z.1 ∂π) = 0)
    (hc : (∫ z, ‖Y z.2 - Y z.1‖^2 ∂π) ≤ P*Q) (hS : MemLp id 2 ξ)
    (ho : (∫ s, ‖s‖^2 ∂ξ)/4 ≤ 0.35*d) (hdn : d ≤ n) (ht : (t : ℝ) ≤ F*n/4) :
    MemLp (initialResidual Y) 2 (ξ.prod (Measure.pi fun _ : Fin t => π)) ∧
      (∫ p, ‖initialResidual Y p‖^2 ∂ξ.prod (Measure.pi fun _ : Fin t => π)) ≤
        variance P Q F * n := by
  have hm : MemLp (fun z => Y z.2 - Y z.1) 2 π :=
    ((hY.comp continuous_snd).sub (hY.comp continuous_fst)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨hi,he⟩ := initial_identity hY.measurable hm hz hS t
  refine ⟨hi, he.trans_le ?_⟩
  have hp : 0 ≤ P * Q := (integral_nonneg fun _ => sq_nonneg _).trans hc
  unfold variance
  linarith only [ho, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right ht hp, Nat.cast_le (α := ℝ) |>.mpr hdn]

end ConvexMix.Schedule

namespace ConvexMix.Body
variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "V" => (Fin d → ℝ)

theorem white_centered_law {σ : Measure K.K} [IsProbabilityMeasure σ]
    (hc : Centered K.coords σ) : (∫ x, K.white L x ∂σ) = 0 := by
  let r : K.K → V := fun x => x.val - K.centroid
  have hi : ∀ j, Integrable (fun x => r x j) σ := fun j => (K.reg j).2 _ inferInstance
  have he : (∫ x, r x ∂σ) = 0 := by
    ext j
    rw [eval_integral hi]
    exact hc j
  change (∫ x, L.toContinuousLinearMap (r x) ∂σ) = 0
  rw [L.toContinuousLinearMap.integral_comp_comm (integrable_pi_iff.mpr hi), he, map_zero]

/-- The actual single-position coupling used at tilted positions. -/
theorem initial_tilt {u P : ℝ} {f : K.K → ℝ} {σ : Measure K.K}
    (hd : 2 ≤ d) (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (ht : K.TiltedPrice f u σ) :
    ∃ π : Measure (K.K × K.K), IsProbabilityMeasure π ∧ π.fst = K.uniform ∧ π.snd = σ ∧
      (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0 ∧
      (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P * tilt u := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have : IsProbabilityMeasure σ := ht.1
  have hy : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hj : Function.Injective (K.white L) := by
    intro x y h
    exact Subtype.ext (sub_left_inj.mp (L.injective h))
  obtain ⟨π,hπ,h₁,h₂,hq⟩ :=
    DensityPath.price_coupling hd hy hj hp hP hu hu1 ht.2.2.1
  refine ⟨π,hπ,h₁,h₂,?_,?_⟩
  · have hi : Integrable (fun z => K.white L z.2) π :=
      (hy.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi' : Integrable (fun z => K.white L z.1) π :=
      (hy.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi hi', ← integral_map measurable_snd.aemeasurable hy.aestronglyMeasurable,
      ← integral_map measurable_fst.aemeasurable hy.aestronglyMeasurable]
    change (∫ z, K.white L z ∂π.snd) - (∫ z, K.white L z ∂π.fst) = 0
    rw [h₂,h₁,K.white_centered_law L ht.2.1,K.white_centered_law L K.center,sub_zero]
  · simpa only [norm_sub_rev] using hq

end ConvexMix.Body
