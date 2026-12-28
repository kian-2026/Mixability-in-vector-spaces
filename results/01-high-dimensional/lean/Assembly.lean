import MainAsymptotic
import CheegerGap
import InitialGroup
import MergeStep

/-!
The two analysis estimates and the finite assembly step are
separate arguments. No approximation, restoration or depth bound is an
assumption of the final application.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Group
variable {a b C H : ℝ}

/-- External isoperimetry in the test-function formulation, together with
the normalized Gaussian approximation for compactly supported densities. -/
def AnalysisInput (H : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, CFP d ∧ ∀ (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)), Geometry.Iso K.uniform (K.white L) →
    ∃ ψ : ℝ, 0 < ψ ∧ 4*ψ^2 ≤ H*Real.log (2*(d:ℝ)) ∧ Shift.CheegerFull K.uniform (K.white L) ψ

/-- Finite construction proved in Complete.lean. The input comprises actual initial
experiments and a simultaneous two-sided merge operation. A proof must
combine these experiments, retain all previous histories, label the
used and unused slots and exhibit both terminal resampling laws. -/
def JointAssembly : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (t : Measure K.K),
    IsProbabilityMeasure t → Metric.ball 0 1 ⊆ K.imageBody L →
    ∀ n, d ≤ n → n ≤ 2*d+1 → ∀ (S : Sized d n) (C : ℝ), 3 ≤ C →
    (∀ j, K.InitialGroup L t C S j) → K.MergeStep L t (d/16384) C →
    ∀ l, Nonempty (Fin n ≃ Slot (d/16384) l) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ Nonempty (K.Layout t P (d/16384) l C)

def jointBudget (a b H : ℝ) : ℝ :=
  max (max 3 (2*b)) (max (pairBudget (a/2) (2*b) H)
    (max shiftError (shiftSize (a/2) H)))

theorem sampling_from_parts (ha : 0 < a) (hb : 1 ≤ b) (hH : 0 ≤ H)
    (hx : AnalysisInput H) (hj : JointAssembly) :
    Sampling a b (jointBudget a b H) := by
  let C := jointBudget a b H
  have ha' : 0 < a/2 := by linarith
  have hb' : 0 < 2*b := by linarith
  have hC : max 3 (2*b) ≤ C := le_max_left _ _
  have hp : pairBudget (a/2) (2*b) H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hs : max shiftError (shiftSize (a/2) H) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hx, hj, eventual_reserve ha', eventually_ge_atTop 32768] with d hd hjoin hr hdim
  intro K n hl hu
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hm,_,hm'⟩ := reserve hdim
  obtain ⟨L,iso⟩ := K.exists_white
  obtain ⟨ψ,hψ,hfour,hch⟩ := hd.2 K L iso
  have hcont : Continuous (K.white L) := L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hcomp : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hlog : ψ^2 ≤ H*Real.log (2*(d:ℝ)) := by nlinarith [sq_nonneg ψ]
  have hac := K.white_ac L (ν := K.uniform) (a := 1) (b := 1) (fun s _ => by simp)
  have hgap : Poincare K.uniform (K.white L) (H * Real.log (2*(d:ℝ))) := by
    intro f hf
    obtain ⟨z,hz⟩ := hch.poincare hcont hac hψ.le f hf
    exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right hfour
      (integral_nonneg (fun _ => sq_nonneg _)))⟩
  have hunit := K.white_ball L iso (K.log_caps L (BM.all_volumes d))
  obtain ⟨S⟩ := sized hdim hl hu
  obtain ⟨l,he⟩ := slots_exist hdim hl
  refine ⟨(le_max_right _ _).trans hC, ?_⟩
  intro t ht hc ht'
  have hcol := K.make_columns L iso ht' hc hd1 ha' hb' hH hgap hd.1 hp
  have hsg := K.single_leaf L hb' ht' hc iso
    ((le_max_left _ _).trans ((le_max_left _ _).trans hp))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hp))
  have hk := K.supply_kernels L hd1 hm hm' ha' hψ hlog hr
    ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs)
    iso (hch.one.localized hcont hψ.le) ht'
  obtain ⟨Ω,mΩ,P,hP,hD⟩ := hjoin K L t ht hunit n hl hu S C
    ((le_max_left _ _).trans hC) (K.make_initial L hcol hsg S) (K.mergeStep L hm hk) l he
  exact ⟨Ω,mΩ,P,d/16384,l,hP,hD,he⟩

theorem prescribed_from_parts (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) (hH : 0 ≤ H)
    (hx : AnalysisInput H) (hj : JointAssembly) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ ν : Measure K.K,
      IsProbabilityMeasure ν → Centered K.coords ν → Band K.uniform a b ν →
      ∀ n ≥ d+1, K.Balanced n ν := by
  have hC : 3 ≤ jointBudget a b H := (le_max_left _ _).trans (le_max_left _ _)
  exact prescribed_asymptotic ha ha' hb (by linarith : 0 < jointBudget a b H)
    (sampling_from_parts ha hb hH hx hj)

theorem wang_from_parts (hH : 0 ≤ H) (hx : AnalysisInput H) (hj : JointAssembly) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ K : Body d, ∀ n ≥ d+1, K.Balanced n K.uniform := by
  have hC : 3 ≤ jointBudget 1 1 H := (le_max_left _ _).trans (le_max_left _ _)
  exact wang_asymptotic (by linarith : 0 < jointBudget 1 1 H)
    (sampling_from_parts one_pos le_rfl hH hx hj)
end ConvexMix.Body
