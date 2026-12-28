import Port435
import GaussianPair
import Poincare
import PointMoments
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Passing from the normalized transport estimate to actual short rows.
All distributional hypotheses of the transport input are checked below. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix
open ConvexMix.Group
variable {d h : ℕ} {a b H C : ℝ}
local notation "E" => (EuclideanSpace ℝ (Fin d))

def normalizedSum (x : Fin h → E) : E := (Real.sqrt h)⁻¹ • ∑ i, x i

/-- External transport statement, weakened by dropping the negative
term in d (C - 1) / h. It refers only to a normalized i.i.d. sum and the
standard Gaussian, with no output involving blocks or convex bodies. -/
def CFP (d : ℕ) : Prop :=
  ∀ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ →
    μ ≪ volume → (∃ S, IsCompact S ∧ μ Sᶜ = 0) → Geometry.Iso μ id → ∀ C : ℝ, 0 ≤ C → Poincare μ id C →
    ∀ h : ℕ, 1 ≤ h →
    ∃ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure π ∧
      π.fst = (Measure.pi (fun _ : Fin h => μ)).map normalizedSum ∧
      π.snd = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      Integrable (fun z => ‖z.1-z.2‖^2) π ∧
      (∫ z, ‖z.1-z.2‖^2 ∂π) ≤ (d:ℝ)*C/h

/-- A single bound sufficient for the point moments and the rescaled
two-column coupling cost. -/
def pairBudget (a b H : ℝ) : ℝ :=
  max (max (tailFactor b 2) (tailFactor b 64)) (b*(b/a^2*H))

namespace Transport
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {F : X → EuclideanSpace ℝ (Fin d)}

theorem push_iso (hm : Measurable F) (hi : Geometry.Iso ν F) :
    Geometry.Iso (ν.map F) id := by
  intro v hv
  simp only [id_eq]
  rw [integral_map hm.aemeasurable (by fun_prop),integral_map hm.aemeasurable (by fun_prop)]
  exact hi v hv

/-- Return from the standardized sum to the original block coordinates. -/
def back (A : E ≃L[ℝ] E) (h : ℕ) (x : E) : E := Real.sqrt h • A.symm x

theorem back_meas (A : E ≃L[ℝ] E) : Measurable (back A h) :=
  by unfold back; fun_prop

theorem back_neg (A : E ≃L[ℝ] E) :
    ((stdGaussian E).map (back A h)).map Neg.neg = (stdGaussian E).map (back A h) := by
  have he : Neg.neg ∘ (back A h) = (back A h) ∘ Neg.neg := by
    funext x
    simp [back]
  have hg : (stdGaussian E).map Neg.neg = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [Measure.map_map measurable_neg (back_meas A),he,
    ← Measure.map_map (back_meas A) measurable_neg,hg]

omit [MeasurableSpace X] in
theorem back_sum (A : E ≃L[ℝ] E) (hh : 1 ≤ h) (x : Fin h → X) :
    back A h (normalizedSum (fun i => A (F (x i)))) = rowSum F x := by
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  rw [back,normalizedSum,map_smul,smul_inv_smul₀ (Real.sqrt_pos.mpr hpos).ne',map_sum]
  simp [rowSum]

theorem back_bound (A : E ≃L[ℝ] E) (hb : ‖A.symm.toContinuousLinearMap‖^2 ≤ b)
    (x y : E) : ‖back A h x - back A h y‖^2 ≤ (h:ℝ) * b * ‖x-y‖^2 := by
  rw [back,back,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (A.symm.toContinuousLinearMap.le_opNorm (x-y)) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem undo [IsProbabilityMeasure ν] (A : E ≃L[ℝ] E) (hm : Measurable F)
    (hh : 1 ≤ h) (hb : ‖A.symm.toContinuousLinearMap‖^2 ≤ b)
    (π : Measure (E × E)) [IsProbabilityMeasure π]
    (hx : π.fst = (Measure.pi (fun _ : Fin h => ν.map (A ∘ F))).map normalizedSum)
    (hy : π.snd = stdGaussian E)
    (hi : Integrable (fun z => ‖z.1-z.2‖^2) π)
    (hc : (∫ z, ‖z.1-z.2‖^2 ∂π) ≤ (d:ℝ)*C/h) :
    ∃ Q : Measure (E × E), IsProbabilityMeasure Q ∧
      Q.fst = (Measure.pi (fun _ : Fin h => ν)).map (rowSum F) ∧
      Q.snd.map Neg.neg = Q.snd ∧ Integrable (fun z => ‖z.1-z.2‖^2) Q ∧
      (∫ z, ‖z.1-z.2‖^2 ∂Q) ≤ b*((d:ℝ)*C) := by
  let T := Prod.map (back A h) (back A h)
  have mt : Measurable T := (back_meas A).prodMap (back_meas A)
  have mx : (π.map T).fst = π.fst.map (back A h) := by
    rw [Measure.fst,Measure.fst,Measure.map_map measurable_fst mt,
      Measure.map_map (back_meas A) measurable_fst]
    rfl
  have my : (π.map T).snd = π.snd.map (back A h) := by
    rw [Measure.snd,Measure.snd,Measure.map_map measurable_snd mt,
      Measure.map_map (back_meas A) measurable_snd]
    rfl
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hh
  have hb' : 0 ≤ b := (sq_nonneg _).trans hb
  have hdist : Measurable (fun z : E × E => ‖z.1-z.2‖^2) := by fun_prop
  have bound (z : E × E) : ‖(T z).1-(T z).2‖^2 ≤ (h:ℝ)*b*‖z.1-z.2‖^2 :=
    back_bound A hb _ _
  have hint : Integrable (fun z => ‖(T z).1-(T z).2‖^2) π := by
    refine (hi.const_mul ((h:ℝ)*b)).mono' (hdist.comp mt).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact bound z
  refine ⟨π.map T,ConvexMix.probability_map mt.aemeasurable,?_,?_,?_,?_⟩
  · have hf : Measurable (A ∘ F) := A.continuous.measurable.comp hm
    have hm' : Measurable (normalizedSum (h := h) (d := d)) := by
      unfold normalizedSum
      fun_prop
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin h => ν) (f := fun _ => A ∘ F)
      (fun _ => hf.aemeasurable)
    have hg : Measurable (fun x : Fin h → X => fun i => (A ∘ F) (x i)) :=
      Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i))
    rw [mx,hx,← hmap,Measure.map_map hm' hg,
      Measure.map_map (back_meas A) (hm'.comp hg)]
    exact congrArg (fun f => (Measure.pi (fun _ : Fin h => ν)).map f)
      (funext (back_sum A hh))
  · rw [my,hy,back_neg]
  · exact (integrable_map_measure hdist.aestronglyMeasurable mt.aemeasurable).mpr hint
  · rw [integral_map mt.aemeasurable hdist.aestronglyMeasurable]
    apply (integral_mono hint (hi.const_mul ((h:ℝ)*b)) bound).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ h*b)).trans_eq
      (by field_simp)

end Transport

namespace Body
variable (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {ν : Measure K.K} [IsProbabilityMeasure ν]

/-- Upper domination suffices to provide a density in any linear chart. -/
theorem white_ac (hν : Band K.uniform a b ν) :
    ν.map (K.white L) ≪ volume := by
  have hm : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  apply Measure.AbsolutelyContinuous.mk
  intro S hs hz
  have hv : volume.real (K.imageBody L ∩ S) = 0 := by
    rw [Measure.real_def,measure_mono_null inter_subset_right hz,ENNReal.toReal_zero]
  have h := (hν _ (hm hs)).2
  rw [K.white_volume L S hs,hv,zero_div,mul_zero] at h
  rw [Measure.map_apply hm hs,← measureReal_eq_zero_iff]
  exact le_antisymm h measureReal_nonneg

/-- From a Poincaré bound for the reference volume law and the normalized
transport theorem, construct both entire product rows for the prescribed law.
All constants are independent of the particular body and block length. -/
theorem product_pair (iso : Geometry.Iso K.uniform (K.white L))
    (hν : Band K.uniform a b ν) (hc : Centered K.coords ν)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hl : (h:ℝ) ≤ 2*(d:ℝ)^(1/2:ℝ))
    (ha : 0 < a) (hb : 0 < b) (hH : 0 ≤ H)
    (hp : Poincare K.uniform (K.white L) (H * Real.log (2*(d:ℝ))))
    (hcfp : CFP d) (hC : pairBudget a b H ≤ C) :
    ∃ P : Measure (E × (Fin h → K.K) × (Fin h → K.K)), IsProbabilityMeasure P ∧
      P.map (fun z => z.2.1) = Measure.pi (fun _ : Fin h => ν) ∧
      P.map (fun z => z.2.2) = Measure.pi (fun _ : Fin h => ν) ∧
      LocalPair P (fun z => rowSum (K.white L) z.2.1 + rowSum (K.white L) z.2.2) d C := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (2*(d:ℝ)) := Real.log_nonneg (by linarith)
  have hF : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hz := K.centered_chart L hc
  obtain ⟨A,hA,hP,_,hA'⟩ := hp.rewhiten hF iso hz (mul_nonneg hH hlog) ha hb.le hν
  have hmeas := A.continuous.measurable.comp hF.measurable
  have hac : ν.map (A ∘ K.white L) ≪ volume := K.white_ac (L.trans A) hν
  have hcompact : ∃ S, IsCompact S ∧ (ν.map (A ∘ K.white L)) Sᶜ = 0 := by
    refine ⟨K.imageBody (L.trans A),K.imageBody_compact (L.trans A),?_⟩
    rw [Measure.map_apply hmeas (K.imageBody_compact (L.trans A)).measurableSet.compl]
    have he : (A ∘ K.white L) ⁻¹' (K.imageBody (L.trans A))ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun x hx => hx ⟨x.val,x.property,rfl⟩
    rw [he,measure_empty]
  obtain ⟨π,hπ,hx,hy,hi,hcost⟩ := hcfp _ (ConvexMix.probability_map hmeas.aemeasurable)
    hac hcompact (Transport.push_iso hmeas hA) _ (by positivity) (hP.map hmeas) h hh
  obtain ⟨Q,hQ,hx',hy',hi',hcost'⟩ := Transport.undo A hF.measurable hh hA' π hx hy hi hcost
  obtain ⟨⟨h₂,h₆₄⟩,hbound⟩ := (show (tailFactor b 2 ≤ C ∧ tailFactor b 64 ≤ C) ∧
    b*(b/a^2*H) ≤ C by simpa only [pairBudget,max_le_iff] using hC)
  have h2 : mom ν (K.white L) 2 ≤ C*d := by
    have h := K.dom_moment L hb hν iso 1 (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat,pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have h64 : mom ν (K.white L) 64 ≤ C*(d:ℝ)^32 := by
    have h := K.dom_moment L hb hν iso 32 (by decide)
    norm_num only [Nat.reduceMul,Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right h₆₄ (by positivity))
  have hq : (∫ z, ‖z.1-z.2‖^2 ∂Q) ≤ C*d*Real.log (2*d) := by
    apply hcost'.trans
    have hx := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg d)) hlog
    exact (show b*((d:ℝ)*(b/a^2*(H*Real.log (2*d)))) =
      b*(b/a^2*H)*d*Real.log (2*d) by ring).le.trans hx
  obtain ⟨P,hprob,h1,h2,_,_,hloc⟩ := gaussian_pair (K.chart_bounded L ν) hz hl h2 h64
    Q hx' hy' hi' hq
  exact ⟨P,hprob,h1,h2,hloc⟩

end Body
end ConvexMix
