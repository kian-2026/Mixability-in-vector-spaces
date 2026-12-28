import StepCorrection
import PairMoments

/-!
# Two independent terminal translations

The same map is used twice. It applies the full requested displacement
when the radius and membership tests both pass. A success sets the residual
to zero, so the following proposal remains unchanged. All bounds are
pointwise in the incoming residual and apply after conditioning on the past.
-/

open MeasureTheory Set Metric
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))

open scoped Classical in
def finish (b : ℝ) (v : E) (x : K.K) : K.K :=
  ⟨if ‖v‖ ≤ b ∧ x.val + L.symm v ∈ K.K then x.val + L.symm v else x.val,
    by split
       · exact ‹_ ∧ _›.2
       · exact x.property⟩

def remainder (b : ℝ) (v : E) (x : K.K) : E :=
  v - (K.white L (K.finish L b v x) - K.white L x)

theorem finish_measurable (b : ℝ) :
    Measurable (fun p : E × K.K => K.finish L b p.1 p.2) := by
  have hm : Measurable (fun p : E × K.K => p.2.val) := measurable_subtype_coe.comp measurable_snd
  have ht := hm.add (L.symm.continuous.measurable.comp measurable_fst)
  exact (Measurable.ite
    ((measurableSet_le measurable_fst.norm measurable_const).inter
      (K.compact.measurableSet.preimage ht)) ht hm).subtype_mk

theorem remainder_measurable (b : ℝ) :
    Measurable (fun p : E × K.K => K.remainder L b p.1 p.2) := by
  have h : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  exact measurable_fst.sub ((h.comp (K.finish_measurable L b)).sub (h.comp measurable_snd))

theorem finish_either (b : ℝ) (v : E) (x : K.K) :
    K.finish L b v x = x ∨ (K.finish L b v x).val = x.val + L.symm v := by
  by_cases h : ‖v‖ ≤ b ∧ x.val + L.symm v ∈ K.K
  · exact Or.inr (by simp [finish,h])
  · exact Or.inl (Subtype.ext (by simp [finish,h]))

theorem finish_hold {b : ℝ} {v : E} (hv : b < ‖v‖) (x : K.K) :
    K.finish L b v x = x :=
  Subtype.ext (by simp [finish,not_le.mpr hv])

@[simp] theorem finish_zero (b : ℝ) (x : K.K) : K.finish L b 0 x = x :=
  Subtype.ext (by simp [finish])

@[simp] theorem remainder_zero (b : ℝ) (x : K.K) : K.remainder L b 0 x = 0 := by
  simp [remainder]

theorem remainder_accept {b : ℝ} {v : E} {x : K.K}
    (hv : ‖v‖ ≤ b) (hx : x.val + L.symm v ∈ K.K) :
    K.remainder L b v x = 0 := by
  have he : (K.finish L b v x).val = x.val + L.symm v := by simp [finish,hv,hx]
  rw [remainder,white,white,he,← map_sub,sub_sub_sub_cancel_right,add_sub_cancel_left,
    L.apply_symm_apply,sub_self]

theorem remainder_reject {b : ℝ} {v : E} {x : K.K}
    (hx : x.val + L.symm v ∉ K.K) : K.remainder L b v x = v := by
  have he : K.finish L b v x = x := Subtype.ext (by simp [finish,hx])
  simp [remainder,he]

private theorem band_of_translation
    {f : K.K → K.K} (hf : Measurable f) {a : Fin d → ℝ}
    (he : ∀ x, f x = x ∨ (f x).val = x.val + a) :
    Band K.uniform 0 2 (K.uniform.map f) := by
  intro S hs
  refine ⟨by rw [zero_mul]; exact measureReal_nonneg,?_⟩
  rw [Measure.real_def,Measure.map_apply hf hs]
  have h := K.translated_dominated (P := K.uniform) (Y := id) (Z := f) (a := a)
    zero_le_one (fun s _ => by simp) (Filter.Eventually.of_forall he) hs
  simpa only [mul_one,Measure.real_def] using h

private theorem measurable_section {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (f : X → Y → Z)
    (hf : Measurable (fun p : X × Y => f p.1 p.2)) (x : X) : Measurable (f x) :=
  hf.comp (measurable_prodMk_left (x := x))

theorem finish_measurable_left (b : ℝ) (v : E) : Measurable (K.finish L b v) :=
  measurable_section (K.finish L b) (K.finish_measurable L b) v

/-- The conditional law of either terminal output, given the entire
history before its own input is drawn. -/
theorem finish_band (b : ℝ) (v : E) :
    Band K.uniform 0 2 (K.uniform.map (K.finish L b v)) :=
  K.band_of_translation (K.finish_measurable_left L b v) (K.finish_either L b v)

/-- The contraction of ratio `1 - ‖v‖` is safe for the translation.
Bernoulli's inequality bounds the loss in its relative volume. -/
theorem single_rejection (hunit : ball (0:E) 1 ⊆ (fun x => L (x - K.centroid)) '' K.K)
    {v : E} (hv : ‖v‖ ≤ 1) :
    K.uniform.real {x : K.K | x.val + L.symm v ∉ K.K} ≤ (d:ℝ) * ‖v‖ := by
  by_cases hz : v = 0
  · subst v
    simp
  have h := one_add_mul_le_pow (show -2 ≤ -‖v‖ by linarith) d
  rw [← sub_eq_add_neg] at h
  calc
    _ ≤ K.uniform.real (K.safe ‖v‖)ᶜ := by
      refine measureReal_mono ?_
      intro x hx hs
      exact hx (K.safe_translated L hunit (norm_pos_iff.mpr hz) hv le_rfl hs)
    _ ≤ _ := by
      rw [probReal_compl_eq_one_sub (K.safe_measurable _),
        K.safe_mass L hunit (norm_nonneg v) hv]
      linarith

theorem terminal_failure_measurable (b : ℝ) (v : E) :
    MeasurableSet {p : K.K × K.K | K.remainder L b (K.remainder L b v p.1) p.2 ≠ 0} := by
  have hm : Measurable (fun p : K.K × K.K => (v,p.1)) :=
    measurable_const.prodMk measurable_fst
  have hn := K.remainder_measurable L b
  exact (measurableSet_singleton (0 : E)).compl.preimage
    (hn.comp ((hn.comp hm).prodMk measurable_snd))

/-- Within the specified radius, missing both proposals costs at most
`d ^ 2 * ‖v‖ ^ 2` by independence. -/
theorem terminal_failure_sq (hunit : ball (0:E) 1 ⊆ (fun x => L (x - K.centroid)) '' K.K)
    {v : E} {b : ℝ} (hv : ‖v‖ ≤ b) (hv' : ‖v‖ ≤ 1) :
    (K.uniform.prod K.uniform).real
      {p : K.K × K.K | K.remainder L b (K.remainder L b v p.1) p.2 ≠ 0} ≤
        (d:ℝ)^2 * ‖v‖^2 := by
  let S := {x : K.K | x.val + L.symm v ∉ K.K}
  have hS : K.uniform.real S ≤ (d:ℝ) * ‖v‖ := K.single_rejection L hunit hv'
  calc
    _ ≤ (K.uniform.prod K.uniform).real (S ×ˢ S) := by
      refine measureReal_mono ?_
      intro p hp
      have hx : p.1.val + L.symm v ∉ K.K := by
        intro ha
        exact hp (by rw [K.remainder_accept L hv ha, K.remainder_zero])
      refine ⟨hx,fun hy => hp ?_⟩
      rw [K.remainder_reject L hx,K.remainder_accept L hv hy]
    _ = (K.uniform.real S)^2 := by
      rw [Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul,sq]
      rfl
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ measureReal_nonneg hS 2

theorem terminal_failure (hunit : ball (0:E) 1 ⊆ (fun x => L (x - K.centroid)) '' K.K)
    {b : ℝ} (hb : 0 < b) (hdb : (d:ℝ)*b ≤ 1) (v : E) :
    (K.uniform.prod K.uniform).real
      {p : K.K × K.K | K.remainder L b (K.remainder L b v p.1) p.2 ≠ 0} ≤
        Schedule.charge b v := by
  rcases le_or_gt ‖v‖ b with hv | hv
  · rw [Schedule.charge_in hb hv]
    have hv' : ‖v‖ ≤ 1 := by
      rcases d.eq_zero_or_pos with h | h
      · subst d
        rw [Subsingleton.elim v 0,norm_zero]
        exact zero_le_one
      · have hd : (1:ℝ) ≤ d := by exact_mod_cast h
        exact hv.trans ((le_mul_of_one_le_left hb.le hd).trans hdb)
    refine (K.terminal_failure_sq L hunit hv hv').trans ?_
    rw [le_div_iff₀ (by positivity : 0 < b^2),mul_right_comm,← mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) hdb)
  · rw [Schedule.charge_out hb hv]
    exact measureReal_le_one

end ConvexMix.Body

namespace ConvexMix.Schedule

/-- Integrate a pointwise estimate for an event involving an independent
fresh draw over the law of the earlier history. -/
theorem probReal_prod_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set (Ω × X)} (hS : MeasurableSet S) {g : Ω → ℝ} (hg : Integrable g P)
    (h : ∀ ω, μ.real (Prod.mk ω ⁻¹' S) ≤ g ω) :
    (P.prod μ).real S ≤ ∫ ω, g ω ∂P := by
  have hi : Integrable (S.indicator 1 : Ω × X → ℝ) (P.prod μ) :=
    (integrable_const (1:ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod _ hi]
  apply integral_mono hi.integral_prod_left hg
  intro ω
  have he : (fun x : X => S.indicator (1 : Ω × X → ℝ) (ω,x)) =
      (Prod.mk ω ⁻¹' S).indicator 1 := by
    ext x
    by_cases hx : (ω,x) ∈ S <;> simp [indicator,hx]
  simp only [he,integral_indicator_one (hS.preimage (measurable_prodMk_left (x := ω)))]
  exact h ω

end ConvexMix.Schedule

namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → EuclideanSpace ℝ (Fin d)}

private theorem twice_measurable {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    [Zero U] [MeasurableSingletonClass U] (f : U → X → U)
    (hf : Measurable (fun p : U × X => f p.1 p.2))
    {w : Ω → U} (hw : Measurable w) :
    MeasurableSet {p : Ω × X × X | f (f (w p.1) p.2.1) p.2.2 ≠ 0} := by
  have hm : Measurable (fun p : Ω × X × X => (w p.1,p.2.1)) :=
    (hw.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact (measurableSet_singleton (0 : U)).compl.preimage
    (hf.comp ((hf.comp hm).prodMk (measurable_snd.comp measurable_snd)))

theorem terminal_failure_random_measurable (b : ℝ) (hv : Measurable v) :
    MeasurableSet {p : Ω × K.K × K.K |
      K.remainder L b (K.remainder L b (v p.1) p.2.1) p.2.2 ≠ 0} :=
  twice_measurable (K.remainder L b) (K.remainder_measurable L b) hv

/-- A random residual from the previous steps, followed by two fresh
independent terminal draws. -/
theorem terminal_failure_random
    (hunit : ball (0:E) 1 ⊆ (fun x => L (x - K.centroid)) '' K.K)
    {b : ℝ} (hb : 0 < b) (hdb : (d:ℝ)*b ≤ 1) (hv : Measurable v) :
    (P.prod (K.uniform.prod K.uniform)).real {p : Ω × K.K × K.K |
      K.remainder L b (K.remainder L b (v p.1) p.2.1) p.2.2 ≠ 0} ≤
        ∫ ω, Schedule.charge b (v ω) ∂P := by
  have hi : Integrable (fun ω => Schedule.charge b (v ω)) P := by
    refine (integrable_const (1:ℝ)).mono'
      (((Schedule.charge_continuous b).measurable.comp hv).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (Schedule.charge_nonneg _ _)]
    exact Schedule.charge_le _ _
  exact Schedule.probReal_prod_le (K.terminal_failure_random_measurable L b hv) hi
    (fun ω => K.terminal_failure L hunit hb hdb (v ω))

end ConvexMix.Body
