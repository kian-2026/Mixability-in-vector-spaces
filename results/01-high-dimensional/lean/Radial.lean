import Geometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Radial moment identities for the exceptional-set argument

We work with scalar projections of actual random variables. D is the
dimension, t is the independent radial variable and q D t is the centered
radial coefficient. All integrals below are real Bochner integrals.
-/
open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Geometry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g t W Z : X → ℝ} {D R c ρ τ a b : ℝ} {d : ℕ}

/-- A measurable bounded variable, with explicit bound. -/
structure Bound (μ : Measure X) (f : X → ℝ) (r : ℝ) : Prop where
  meas : Measurable f
  le : ∀ᵐ i ∂μ, |f i| ≤ r

theorem Bound.integral (h : Bound μ f a) : Integrable f μ :=
  Integrable.of_bound h.meas.aestronglyMeasurable a (by simpa only [Real.norm_eq_abs] using h.le)

omit [IsProbabilityMeasure μ] in
theorem Bound.pow (h : Bound μ f a) (n : ℕ) : Bound μ (fun i => f i ^ n) (a^n) := by
  refine ⟨h.meas.pow_const n,?_⟩
  filter_upwards [h.le] with i hi
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hi n

omit [IsProbabilityMeasure μ] in
theorem Bound.mul (h : Bound μ f a) (k : Bound μ g b) :
    Bound μ (fun i => f i * g i) (a*b) := by
  refine ⟨h.meas.mul k.meas,?_⟩
  filter_upwards [h.le,k.le] with i hi ki
  rw [abs_mul]
  exact mul_le_mul hi ki (abs_nonneg _) ((abs_nonneg _).trans hi)

/-- The centered coefficient of the ray's base point. -/
def q (D u : ℝ) : ℝ := 1 - (D+1)/D*u

structure BetaRay (μ : Measure X) (D : ℝ) (t : X → ℝ) : Prop where
  meas : Measurable t
  range : ∀ᵐ i ∂μ, t i ∈ Icc (0:ℝ) 1
  first : (∫ i, t i ∂μ) = D/(D+1)
  second : (∫ i, t i ^ 2 ∂μ) = D/(D+2)
  third : (∫ i, t i ^ 3 ∂μ) = D/(D+3)

omit [IsProbabilityMeasure μ] in
theorem BetaRay.bdd (h : BetaRay μ D t) : Bound μ t 1 := by
  refine ⟨h.meas,?_⟩
  filter_upwards [h.range] with i hi
  rw [abs_of_nonneg hi.1]
  exact hi.2

omit [IsProbabilityMeasure μ] in
theorem BetaRay.qbdd (h : BetaRay μ D t) (hd : 1 ≤ D) :
    Bound μ (fun i => q D (t i)) 1 := by
  refine ⟨by have hm := h.meas; unfold q; fun_prop,?_⟩
  filter_upwards [h.range] with i hi
  have dp : 0 < D := by linarith
  have h1 : (D+1)/D ≤ 2 := (div_le_iff₀ dp).mpr (by linarith)
  have h2 := mul_le_mul h1 hi.2 hi.1 (by norm_num : (0:ℝ) ≤ 2)
  have h3 := mul_nonneg (show 0 ≤ (D+1)/D by positivity) hi.1
  unfold q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem BetaRay.moments (h : BetaRay μ D t) (hd : 1 ≤ D) :
    (∫ i, q D (t i) ∂μ) = 0 ∧
    (∫ i, q D (t i)^2 ∂μ) = 1/(D*(D+2)) ∧
    (∫ i, q D (t i)^3 ∂μ) = 2*(D-1)/(D^2*(D+2)*(D+3)) ∧
    (∫ i, q D (t i)*t i^2 ∂μ) = -2/((D+2)*(D+3)) := by
  have dp : 0 < D := by linarith
  let k := (D+1)/D
  have t1 := h.bdd.integral
  have t2 := (h.bdd.pow 2).integral
  have t3 := (h.bdd.pow 3).integral
  have one : (∫ _i : X, (1:ℝ) ∂μ) = 1 := by simp [integral_const,probReal_univ]
  refine ⟨?_,?_,?_,?_⟩
  · unfold q
    rw [integral_sub (integrable_const _) (t1.const_mul _), one,
      integral_const_mul, h.first]
    field_simp
    ring
  · have e : ∀ u, q D u ^ 2 = 1 - (2*k)*u + k^2*u^2 := by
      intro u
      unfold q k
      ring
    simp only [e]
    rw [integral_add ((integrable_const _).sub' (t1.const_mul _)) (t2.const_mul _),
      integral_sub (integrable_const _) (t1.const_mul _), one, integral_const_mul,
      integral_const_mul, h.first, h.second]
    unfold k
    field_simp
    ring
  · have e : ∀ u, q D u ^ 3 = (1 - (3*k)*u) - (k^3*u^3 - (3*k^2)*u^2) := by
      intro u
      unfold q k
      ring
    simp only [e]
    rw [integral_sub ((integrable_const _).sub' (t1.const_mul _))
      ((t3.const_mul _).sub' (t2.const_mul _)), integral_sub (integrable_const _) (t1.const_mul _),
      integral_sub (t3.const_mul _) (t2.const_mul _), one, integral_const_mul, integral_const_mul,
      integral_const_mul, h.first, h.second, h.third]
    unfold k
    field_simp
    ring
  · have e : ∀ u, q D u * u^2 = u^2 - k*u^3 := by intro u; unfold q k; ring
    simp only [e]
    rw [integral_sub t2 (t3.const_mul _), integral_const_mul, h.second, h.third]
    unfold k
    field_simp
    ring


def betaLaw (d : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (0:ℝ) 1)).withDensity
    (fun u => ENNReal.ofReal ((d:ℝ)*u^(d-1)))

omit [IsProbabilityMeasure μ] in
/-- The beta density gives every nonnegative integer moment by integration. -/
theorem beta_moment (hd : 1 ≤ d) (ht : Measurable t)
    (hlaw : μ.map t = betaLaw d) (j : ℕ) :
    (∫ i, t i ^ j ∂μ) = (d:ℝ)/(d+j) := by
  rw [← integral_map (f := fun u : ℝ => u^j) ht.aemeasurable
    ((measurable_id.pow_const j).aestronglyMeasurable), hlaw, betaLaw,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ u in Icc (0:ℝ) 1, (d:ℝ) * u^(d-1+j) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hu0 : 0 ≤ u := hu.1
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, pow_add, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,
        Nat.cast_add,Nat.cast_sub hd,Nat.cast_one]
      ring

omit [IsProbabilityMeasure μ] in
theorem BetaRay.of_law (hd : 1 ≤ d) (ht : Measurable t)
    (hr : ∀ᵐ i ∂μ, t i ∈ Icc (0:ℝ) 1) (hlaw : μ.map t = betaLaw d) :
    BetaRay μ d t := by
  refine ⟨ht,hr,?_,?_,?_⟩
  · simpa using beta_moment hd ht hlaw 1
  · simpa using beta_moment hd ht hlaw 2
  · simpa using beta_moment hd ht hlaw 3

/-- In one direction, c is the projection of the anchor x. The projected
sample Z has the isotropic first two moments. We assume no moments of W. -/
structure Projection (μ : Measure X) (D R c : ℝ) (t W Z : X → ℝ) : Prop where
  beta : BetaRay μ D t
  wb : Bound μ W (2*R)
  zb : Bound μ Z R
  ind : IndepFun t W μ
  expand : ∀ᵐ i ∂μ, Z i = c*q D (t i) + t i * W i
  centered : (∫ i, Z i ∂μ) = 0
  iso : (∫ i, Z i ^ 2 ∂μ) = 1

omit [IsProbabilityMeasure μ] in
theorem Projection.factor (h : Projection μ D R c t W Z)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ i, f (t i)*g (W i) ∂μ) = (∫ i, f (t i) ∂μ) * (∫ i, g (W i) ∂μ) :=
  h.ind.integral_fun_comp_mul_comp h.beta.meas.aemeasurable h.wb.meas.aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable

theorem Projection.mean (h : Projection μ D R c t W Z) (hd : 1 ≤ D) :
    (∫ i, W i ∂μ) = 0 := by
  have dp : 0 < D := by linarith
  have hz := h.centered
  rw [integral_congr_ae h.expand, integral_add ((h.beta.qbdd hd).integral.const_mul c)
    (h.beta.bdd.mul h.wb).integral, integral_const_mul,
    (h.beta.moments hd).1, mul_zero, zero_add] at hz
  have hf := h.ind.integral_fun_mul_eq_mul_integral h.beta.meas.aestronglyMeasurable
    h.wb.meas.aestronglyMeasurable
  rw [hf, h.beta.first] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)


omit [IsProbabilityMeasure μ] in
private theorem iadd (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun i => f i + g i) μ := hf.add hg

theorem Projection.covariance (h : Projection μ D R c t W Z) (hd : 1 ≤ D)
    {r : ℝ} (hr : r^2 = D*(D+2)) :
    D^2 * (∫ i, W i ^ 2 ∂μ) = r^2 - c^2 := by
  have dp : 0 < D := by linarith
  have qb := h.beta.qbdd hd
  have tb := h.beta.bdd
  have cross : (∫ i, (q D (t i)*t i)*W i ∂μ) = 0 := by
    rw [h.factor (fun u => q D u*u) (fun u => u) (by unfold q; fun_prop) measurable_id,
      h.mean hd, mul_zero]
  have expand : (fun i => Z i ^ 2) =ᵐ[μ] (fun i =>
      c^2 * q D (t i)^2 + (2*c * ((q D (t i)*t i)*W i) + t i^2*W i^2)) := by
    filter_upwards [h.expand] with i hi
    rw [hi]
    ring
  have h1 := ((qb.mul tb).mul h.wb).integral.const_mul (2*c)
  have h2 := ((tb.pow 2).mul (h.wb.pow 2)).integral
  have he := h.iso
  rw [integral_congr_ae expand, integral_add ((qb.pow 2).integral.const_mul _) (iadd h1 h2),
    integral_add h1 h2, integral_const_mul, integral_const_mul, cross,
    h.factor (fun u => u^2) (fun u => u^2) (by fun_prop) (by fun_prop),
    h.beta.second, (h.beta.moments hd).2.1] at he
  field_simp at he
  linarith only [he,hr]

theorem Projection.cubics (h : Projection μ D R c t W Z) (hd : 1 ≤ D) :
    (∫ i, q D (t i)^2 * Z i ∂μ) = c * (2*(D-1)/(D^2*(D+2)*(D+3))) ∧
    (∫ i, q D (t i) * Z i^2 ∂μ) = c^2 * (2*(D-1)/(D^2*(D+2)*(D+3))) +
      (-2/((D+2)*(D+3))) * (∫ i, W i^2 ∂μ) := by
  have qb := h.beta.qbdd hd
  have tb := h.beta.bdd
  have cross : (∫ i, (q D (t i)^2*t i)*W i ∂μ) = 0 := by
    rw [h.factor (fun u => q D u^2*u) (fun u => u) (by unfold q; fun_prop) measurable_id,
      h.mean hd, mul_zero]
  have h1 := (((qb.pow 2).mul tb).mul h.wb).integral
  have h2 := ((qb.mul (tb.pow 2)).mul (h.wb.pow 2)).integral
  obtain ⟨_,_,hq,hqt⟩ := h.beta.moments hd
  constructor
  · have expand : (fun i => q D (t i)^2 * Z i) =ᵐ[μ] (fun i =>
        c*q D (t i)^3 + (q D (t i)^2*t i)*W i) := by
      filter_upwards [h.expand] with i hi
      rw [hi]
      ring
    rw [integral_congr_ae expand, integral_add ((qb.pow 3).integral.const_mul _) h1,
      integral_const_mul, cross, hq, add_zero]
  · have expand : (fun i => q D (t i) * Z i^2) =ᵐ[μ] (fun i =>
        c^2*q D (t i)^3 + (2*c*((q D (t i)^2*t i)*W i) + (q D (t i)*t i^2)*W i^2)) := by
      filter_upwards [h.expand] with i hi
      rw [hi]
      ring
    rw [integral_congr_ae expand, integral_add ((qb.pow 3).integral.const_mul _)
      (iadd (h1.const_mul (2*c)) h2), integral_add (h1.const_mul _) h2,
      integral_const_mul, integral_const_mul, cross, mul_zero, zero_add, hq,
      h.factor (fun u => q D u*u^2) (fun u => u^2) (by unfold q; fun_prop) (by fun_prop),hqt]

/-- Cauchy--Schwarz in the exact form needed for the projection errors. -/
theorem Bound.first_le (h : Bound μ f a) :
    (∫ i, |f i| ∂μ) ≤ Real.sqrt (∫ i, f i ^ 2 ∂μ) := by
  let m := ∫ i, |f i| ∂μ
  have hpos : 0 ≤ (∫ i, f i^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have hi := h.integral.abs.const_mul (2*m)
  have hii := (h.pow 2).integral
  have hle := integral_mono hi (hii.add (integrable_const (m^2)))
    (fun i => show 2*m*|f i| ≤ f i^2 + m^2 by nlinarith [sq_abs (f i),sq_nonneg (m-|f i|)])
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul,integral_add hii (integrable_const _), integral_const,
    probReal_univ,one_smul] at hle
  exact (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _) hpos).mpr (by unfold m at hle; linarith)

/-- A cap supplying the positive-part estimate also bounds the variance. -/
theorem Projection.cap (h : Projection μ D R c t W Z) (hd : 1 ≤ D) (hR : 0 ≤ R)
    (hc : (∫ i, max (W i) 0 ∂μ) ≤ 2*R*τ) :
    (∫ i, W i ^ 2 ∂μ) ≤ 8*R^2*τ := by
  have ha : Bound μ (fun i => max (W i) 0) (2*R) := by
    refine ⟨h.wb.meas.max measurable_const,?_⟩
    filter_upwards [h.wb.le] with i hi
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hi) (by positivity)
  have hle := integral_mono_ae (h.wb.pow 2).integral
    ((ha.integral.const_mul (4*R)).sub' (h.wb.integral.const_mul (2*R))) (by
      filter_upwards [h.wb.le] with i hi
      change W i^2 ≤ 4*R*max (W i) 0 - 2*R*W i
      rcases le_total (W i) 0 with hneg | hpos
      · rw [max_eq_right hneg]
        nlinarith [(abs_le.mp hi).1]
      · rw [max_eq_left hpos]
        nlinarith [(abs_le.mp hi).2])
  rw [integral_sub (ha.integral.const_mul _) (h.wb.integral.const_mul _),
    integral_const_mul, integral_const_mul, h.mean hd] at hle
  linarith only [hle, mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*R by positivity)]


/-- The moment is shared by all anchors. Its symmetry is an identity of
integrands, independent of the selected polar representations. -/
def cubic (μ : Measure X) (z : Vec d → X → ℝ) (u v w : Vec d) :=
  ∫ i, z u i * z v i * z w i ∂μ

omit [IsProbabilityMeasure μ] in
theorem cubic_symm (μ : Measure X) (z : Vec d → X → ℝ) (u v : Vec d) :
    cubic μ z u v v = cubic μ z v v u := by
  unfold cubic
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun i => by ring

/-- Replacing one copy of a projection by its radial part. -/
theorem Projection.replace (h : Projection μ D R c t W Z)
    (hd : 1 ≤ D) (hc : |c| ≤ R) (hf : Bound μ f R) (hg : Bound μ g R) :
    |(∫ i, Z i * f i * g i ∂μ) - (∫ i, (c * q D (t i)) * f i * g i ∂μ)| ≤
      R^2 * Real.sqrt (∫ i, W i^2 ∂μ) := by
  have p : Bound μ (fun i => c * q D (t i)) R := by
    refine ⟨measurable_const.mul (h.beta.qbdd hd).meas,?_⟩
    filter_upwards [(h.beta.qbdd hd).le] with i hi
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hc hi (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hR := (abs_nonneg _).trans hc
  have i1 := ((h.zb.mul hf).mul hg).integral
  have i2 := ((p.mul hf).mul hg).integral
  rw [← integral_sub i1 i2]
  refine abs_integral_le_integral_abs.trans ?_
  have hh := integral_mono_ae (i1.sub' i2).abs (h.wb.integral.abs.const_mul (R^2)) (by
    filter_upwards [h.expand,h.beta.bdd.le,hf.le,hg.le] with i hi hti hfi hgi
    change |Z i * f i * g i - (c * q D (t i)) * f i * g i| ≤ R^2 * |W i|
    rw [hi, show (c*q D (t i)+t i*W i)*f i*g i - c*q D (t i)*f i*g i =
      (f i*g i*t i)*W i by ring, abs_mul,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have aux := mul_le_mul (mul_le_mul hfi hgi (abs_nonneg _) hR) hti
      (abs_nonneg _) (mul_nonneg hR hR)
    simpa only [mul_one,sq] using aux)
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.wb.first_le (sq_nonneg _))

private theorem scalar_mixed {z m : ℝ} (hd : 1 ≤ D) (hr : R^2 = D*(D+2))
    (hc : D^2 * m = R^2 - (ρ * R * z)^2) :
    ρ*R * ((ρ*R*z)^2 * (2*(D-1)/(D^2*(D+2)*(D+3))) +
      (-2/((D+2)*(D+3))) * m) =
      ρ^3*A D R*z^2 + ρ*B D R*(1-ρ^2*z^2) := by
  have dp : 0 < D := by linarith
  have mform : m = (D+2)/D * (1-ρ^2*z^2) := by
    apply (mul_left_cancel₀ (show D^2 ≠ 0 by positivity))
    rw [hc, mul_pow, mul_pow, hr]
    field_simp
  rw [mform, mul_pow, mul_pow, hr]
  unfold A B
  field_simp

private theorem scalar_repeat {z : ℝ} (hd : 1 ≤ D) (hr : R^2 = D*(D+2)) :
    (ρ*R)^2 * ((ρ*R*z) * (2*(D-1)/(D^2*(D+2)*(D+3)))) =
      ρ^3 * A D R * z := by
  have dp : 0 < D := by linarith
  unfold A
  rw [mul_pow, hr]
  field_simp

/-- A polar representation at a single anchor. Its common samples z(v)
are the projections of the volume samples. Each W(v) is the projection of
the centered ray endpoint. The cap assumption concerns only one direction. -/
structure Polar (μ : Measure X) (D R τ : ℝ) (x e : Vec d) (ρ : ℝ)
    (z : Vec d → X → ℝ) (t : X → ℝ) (W : Vec d → X → ℝ) : Prop where
  unit : ‖e‖ = 1
  anchor : x = (ρ*R) • e
  pos : 0 ≤ ρ
  projections : ∀ v : Vec d, ‖v‖ = 1 →
    Projection μ D R (ρ*R*⟪e,v⟫) t (W v) (z v)
  small : ∃ v : Vec d, ‖v‖ = 1 ∧ (∫ i, max (W v i) 0 ∂μ) ≤ 2*R*τ


variable {x e : Vec d} {z w : Vec d → X → ℝ}

/-- Derivation of Ray, with its two third-moment inequalities, from
independent radial variables and isotropic first and second moments. -/
theorem Polar.ray (h : Polar μ D R τ x e ρ z t w)
    (hd : 1 ≤ D) (hR : 0 ≤ R) (hr : R^2 = D*(D+2)) :
    Ray D R τ x e ρ (Real.sqrt (∫ i, w e i ^ 2 ∂μ)) (cubic μ z) := by
  have dp : 0 < D := by linarith
  have he := h.projections e h.unit
  rw [real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one] at he
  have hpos : 0 ≤ (∫ i, w e i^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have hcov := he.covariance hd hr
  have hc : |ρ*R| ≤ R := by
    rw [abs_of_nonneg (mul_nonneg h.pos hR)]
    nlinarith only [hcov,hR,mul_nonneg (sq_nonneg D) hpos]
  refine ⟨h.unit,h.anchor,h.pos,Real.sqrt_nonneg _,?_,?_,?_,?_⟩
  · rw [Real.sq_sqrt hpos, hcov]
    ring
  · obtain ⟨v,hv,hsmall⟩ := h.small
    have pv := h.projections v hv
    have hv2 := pv.covariance hd hr
    have hle : |ρ*R*⟪e,v⟫| ≤ |ρ*R| := by
      have aux := abs_real_inner_le_norm e v
      rw [h.unit,hv,one_mul] at aux
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) aux
    have hl := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs,sq_abs] at hl
    rw [Real.sq_sqrt hpos]
    apply le_trans _ (pv.cap hd hR hsmall)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos dp)).mp
    linarith only [hv2,hcov,hl]
  · intro v hv
    have pv := h.projections v hv
    have swap := he.replace hd hc pv.zb pv.zb
    have eval : (∫ i, ρ*R*q D (t i) * z v i * z v i ∂μ) =
        ρ^3 * A D R * ⟪e,v⟫^2 + ρ * B D R * (1-ρ^2*⟪e,v⟫^2) := by
      simp_rw [show ∀ i, ρ*R*q D (t i) * z v i * z v i =
        ρ*R*(q D (t i)*z v i^2) from fun _ => by ring]
      rw [integral_const_mul, (pv.cubics hd).2]
      exact scalar_mixed hd hr (pv.covariance hd hr)
    rw [eval] at swap
    exact swap
  · intro v hv
    let F : X → ℝ := fun i => ρ*R*q D (t i)
    have hF : Bound μ F R := by
      refine ⟨measurable_const.mul (he.beta.qbdd hd).meas,?_⟩
      filter_upwards [(he.beta.qbdd hd).le] with i hi
      unfold F
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul hc hi (abs_nonneg _) hR
    have pv := h.projections v hv
    have first := he.replace hd hc he.zb pv.zb
    have second := he.replace hd hc hF pv.zb
    have eq : (∫ i, z e i * F i * z v i ∂μ) = (∫ i, F i * z e i * z v i ∂μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun i => by ring)
    have eval : (∫ i, ρ*R*q D (t i) * F i * z v i ∂μ) = ρ^3 * A D R * ⟪e,v⟫ := by
      simp_rw [show ∀ i, ρ*R*q D (t i) * F i * z v i =
        (ρ*R)^2*(q D (t i)^2*z v i) from fun _ => by unfold F; ring]
      rw [integral_const_mul, (pv.cubics hd).1]
      exact scalar_repeat hd hr
    rw [eval,eq] at second
    unfold cubic
    apply (abs_sub_le _ (∫ i, F i * z e i * z v i ∂μ) _).trans
    unfold F at *
    linarith only [first,second]

/-- Raw polar data for the rare-set bound. The projected sample may be
defined by z v i = ⟪v, x i⟫. The one-anchor inputs hold almost everywhere. -/
structure PolarData (μ : Measure X) (d : ℕ) (τ : X → ℝ) where
  x : X → Vec d
  e : X → Vec d
  ρ : X → ℝ
  R : ℝ
  z : Vec d → X → ℝ
  t : X → X → ℝ
  w : X → Vec d → X → ℝ
  radius : 0 ≤ R
  radius_sq : R^2 = (d:ℝ)*(d+2)
  balls : ∀ r : ℝ, 0 ≤ r → ∀ y, μ.real {i | dist (x i) y ≤ r} ≤ r^d
  polar : ∀ᵐ i ∂μ, Polar μ d R (τ i) (x i) (e i) (ρ i) z (t i) (w i)

def PolarData.toRayData {τ : X → ℝ} (a : PolarData μ d τ) (hd : 1 ≤ d) :
    RayData μ d τ where
  x := a.x
  e := a.e
  ρ := a.ρ
  σ := fun i => Real.sqrt (∫ j, a.w i (a.e i) j ^ 2 ∂μ)
  R := a.R
  T := cubic μ a.z
  symm := cubic_symm μ a.z
  radius := a.radius
  radius_sq := a.radius_sq
  balls := a.balls
  rays := a.polar.mono fun _ hi => hi.ray (by exact_mod_cast hd) a.radius a.radius_sq

theorem rare_of_polar {τ : X → ℝ} (hd : 9000 ≤ d) (data : PolarData μ d τ) :
    ∀ s : ℝ, 0 ≤ s → (d:ℝ) * s ≤ 1 →
    μ.real {i | τ i ≤ s^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * s)^d :=
  rare hd (data.toRayData (by omega))


/-- The exact radial tail on a closed subinterval. -/
theorem beta_tail (hd : 1 ≤ d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (betaLaw d).real (Icc s 1) = 1 - s ^ d := by
  rw [← integral_indicator_one measurableSet_Icc, betaLaw,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ u in Icc (0:ℝ) 1, (Icc s 1).indicator (fun v => (d:ℝ)*v^(d-1)) u := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hu0 : 0 ≤ u := hu.1
      rw [ENNReal.toReal_ofReal (by positivity)]
      by_cases h : u ∈ Icc s 1 <;> simp [h]
    _ = _ := by
      rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc hs le_rfl), integral_const_mul,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs',integral_pow,
        Nat.sub_add_cancel hd, one_pow, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
      have hpos : 0 < (d:ℝ) := by exact_mod_cast hd
      field_simp

/-- Independent radial sampling gives the signed halfspace estimate by
integrating the conditional success probability over the endpoint. -/
theorem independent_cap (hd : 1 ≤ d) (hR : 0 < R) (ht : Measurable t)
    (hlaw : μ.map t = betaLaw d) (hw : Bound μ W (2*R)) (hi : IndepFun t W μ) :
    (∫ i, max (W i) 0 ∂μ) ≤
      (2*R)*μ.real {i | 0 < W i ∧ 1-W i/(2*R) ≤ t i} := by
  let A : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 - p.2/(2*R) ≤ p.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (by fun_prop) measurable_fst)
  let F : ℝ × ℝ → ℝ := A.indicator 1
  have hF : Integrable F ((μ.map t).prod (μ.map W)) :=
    (integrable_const (1:ℝ)).indicator hA
  have hbound : ∀ᵐ y ∂μ.map W, |y| ≤ 2*R :=
    (ae_map_iff hw.meas.aemeasurable (measurableSet_le (by fun_prop)
      measurable_const)).mpr hw.le
  have hint : Integrable (fun y : ℝ => max y 0) (μ.map W) := by
    apply Integrable.of_bound (by fun_prop) (2*R)
    filter_upwards [hbound] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans hy) (by positivity)
  have he : μ.real {i | 0 < W i ∧ 1-W i/(2*R) ≤ t i} =
      ∫ y, ∫ u, F (u,y) ∂μ.map t ∂μ.map W := by
    rw [← integral_prod_symm F hF, show F = A.indicator 1 by rfl, integral_indicator_one hA,
      ← hi.map_prod_eq_prod_map_map ht.aemeasurable hw.meas.aemeasurable,
      Measure.real_def, Measure.real_def, Measure.map_apply (ht.prodMk hw.meas) hA]
    rfl
  rw [he, ← integral_const_mul, ← integral_map hw.meas.aemeasurable hint.aestronglyMeasurable]
  apply integral_mono_ae hint (hF.integral_prod_right.const_mul _)
  filter_upwards [hbound] with y hy
  by_cases hp : 0 < y
  · let s := 1 - y/(2*R)
    have h2 : 0 < 2*R := by positivity
    have h0 : 0 ≤ s := sub_nonneg.mpr ((div_le_one h2).mpr ((le_abs_self y).trans hy))
    have h1 : s ≤ 1 := sub_le_self _ (by positivity)
    have g : (μ.map t).real (Icc s 1) ≤ (∫ u, F (u,y) ∂μ.map t) := by
      have eq : (fun u => F (u,y)) = (Ici s).indicator (1 : ℝ → ℝ) := by
        funext u
        simp [F,A,Set.indicator,hp,s]
      rw [eq,integral_indicator_one measurableSet_Ici]
      exact measureReal_mono Icc_subset_Ici_self (measure_ne_top _ _)
    rw [hlaw,beta_tail hd h0 h1, ← hlaw] at g
    have htail := pow_le_of_le_one h0 h1 (Nat.ne_of_gt hd)
    rw [max_eq_left hp.le]
    rw [mul_comm (2*R)]
    apply (div_le_iff₀ h2).mp
    unfold s at g htail
    linarith only [g,htail]
  · rw [max_eq_right (not_lt.mp hp)]
    apply mul_nonneg (by positivity)
    apply integral_nonneg
    intro u
    simp only [F,Set.indicator,Pi.one_apply,Pi.zero_apply]
    split <;> norm_num


/-- Inputs before taking any moments. Y is the boundary endpoint from a,
t the fraction of the segment occupied by the random volume sample x. -/
structure Segment (μ : Measure X) (x : X → Vec d) (R τ : ℝ)
    (a : Vec d) (t : X → ℝ) (Y : X → Vec d) : Prop where
  base : ‖a‖ ≤ R
  nonzero : a ≠ 0
  mt : Measurable t
  my : Measurable Y
  range : ∀ᵐ i ∂μ, t i ∈ Icc (0:ℝ) 1
  law : μ.map t = betaLaw d
  independent : IndepFun t Y μ
  endpoint : ∀ᵐ i ∂μ, ‖Y i‖ ≤ R
  line : ∀ᵐ i ∂μ, x i = (1-t i) • a + t i • Y i
  cap : ∃ v : Vec d, ‖v‖ = 1 ∧ μ.real {i | 0 ≤ ⟪x i,v⟫ + ⟪a,v⟫/(d:ℝ)} ≤ τ

private theorem one_projection {v u : Vec d} (hv : ‖v‖ = 1) (hu : ‖u‖ ≤ R) :
    |⟪u,v⟫| ≤ R := by
  have h := abs_real_inner_le_norm u v
  rw [hv,mul_one] at h
  exact h.trans hu

variable {coords Y : X → Vec d} {p : Vec d}

def endpointCenter (p : Vec d) (Y : X → Vec d) (v : Vec d) (i : X) :=
  ⟪Y i,v⟫ + ⟪p,v⟫/(d:ℝ)

omit [IsProbabilityMeasure μ] in
theorem Segment.bound (h : Segment μ coords R τ p t Y) (hd : 1 ≤ d)
    (v : Vec d) (hv : ‖v‖ = 1) : Bound μ (endpointCenter p Y v) (2*R) := by
  have mp : Measurable (fun y : Vec d => ⟪y,v⟫) := (by fun_prop : Continuous _).measurable
  refine ⟨(mp.comp h.my).add measurable_const,?_⟩
  filter_upwards [h.endpoint] with i hi
  unfold endpointCenter
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
  linarith only [one_projection hv hi, one_projection hv h.base,
    div_le_self (abs_nonneg ⟪p,v⟫) (by exact_mod_cast hd : (1:ℝ) ≤ d)]

omit [IsProbabilityMeasure μ] in
theorem Segment.ind (h : Segment μ coords R τ p t Y) (v : Vec d) :
    IndepFun t (endpointCenter p Y v) μ := by
  have hm : Measurable (fun y : Vec d => ⟪y,v⟫ + ⟪p,v⟫/(d:ℝ)) :=
    (by fun_prop : Continuous _).measurable
  exact h.independent.comp measurable_id hm

theorem Segment.positive (h : Segment μ coords R τ p t Y) (hd : 1 ≤ d) (hR : 0 < R) :
    ∃ v : Vec d, ‖v‖ = 1 ∧
      (∫ i, max (endpointCenter p Y v i) 0 ∂μ) ≤ 2*R*τ := by
  obtain ⟨v,hv,hcap⟩ := h.cap
  refine ⟨v,hv,(independent_cap hd hR h.mt h.law (h.bound hd v hv) (h.ind v)).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ hcap
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.endpoint,h.line,h.range] with i hy hl ht
  intro hi
  change 0 < endpointCenter p Y v i ∧ 1-endpointCenter p Y v i/(2*R) ≤ t i at hi
  have hb : (1-t i)*(2*R) ≤ endpointCenter p Y v i :=
    (le_div_iff₀ (by positivity : 0 < 2*R)).mp (by linarith only [hi.2])
  have sub := sub_le_sub (abs_le.mp (one_projection hv hy)).2
    (abs_le.mp (one_projection hv h.base)).1
  rw [hl,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  unfold endpointCenter at hb
  linarith only [hb,mul_le_mul_of_nonneg_left sub (sub_nonneg.mpr ht.2)]

theorem Segment.polar (h : Segment μ coords R τ p t Y)
    (hd : 1 ≤ d) (hR : 0 < R) (mx : Measurable coords)
    (bx : ∀ᵐ i ∂μ, ‖coords i‖ ≤ R)
    (iso : ∀ v : Vec d, ‖v‖ = 1 →
      (∫ i, ⟪coords i,v⟫ ∂μ) = 0 ∧ (∫ i, ⟪coords i,v⟫^2 ∂μ) = 1) :
    Polar μ d R τ p (‖p‖⁻¹ • p) (‖p‖/R) (fun v i => ⟪coords i,v⟫) t
      (endpointCenter p Y) := by
  have dn : (0:ℝ) < d := by exact_mod_cast hd
  have pn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr h.nonzero
  refine ⟨?_,?_,by positivity,?_,h.positive hd hR⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ pn]
  · rw [div_mul_cancel₀ _ hR.ne', smul_smul, mul_inv_cancel₀ pn,one_smul]
  intro v hv
  have mp : Measurable (fun y : Vec d => ⟪y,v⟫) := (by fun_prop : Continuous _).measurable
  refine ⟨BetaRay.of_law hd h.mt h.range h.law,h.bound hd v hv,
    ⟨mp.comp mx,bx.mono fun _ hh => one_projection hv hh⟩,
    h.ind v,?_,(iso v hv).1,(iso v hv).2⟩
  filter_upwards [h.line] with i hi
  rw [hi,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  unfold q endpointCenter
  field_simp
  ring


/-- Rare-depth conclusion for a normalized volume law with an independent
polar decomposition. The ray choice can depend on the anchor arbitrarily,
as no joint measurability in the anchor is assumed. -/
theorem rare_of_segments {τ : X → ℝ}
    (hd : 9000 ≤ d) (hR : 0 < R) (hr : R^2 = (d:ℝ)*(d+2))
    (mx : Measurable coords) (bx : ∀ᵐ i ∂μ, ‖coords i‖ ≤ R)
    (iso : ∀ v : Vec d, ‖v‖ = 1 →
      (∫ i, ⟪coords i,v⟫ ∂μ) = 0 ∧ (∫ i, ⟪coords i,v⟫^2 ∂μ) = 1)
    (K : Set (Vec d)) (hin : ball (0 : Vec d) 1 ⊆ K) (hfin : volume K ≠ ∞)
    (hx : ∀ C : Set (Vec d), MeasurableSet C →
      μ.real (coords ⁻¹' C) = volume.real (K ∩ C) / volume.real K)
    (rays : ∀ᵐ i ∂μ, ∃ (t : X → ℝ) (Y : X → Vec d),
      Segment μ coords R (τ i) (coords i) t Y) :
    ∀ s : ℝ, 0 ≤ s → (d:ℝ) * s ≤ 1 →
    μ.real {i | τ i ≤ s^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * s)^d := by
  classical
  let P (i : X) (t : X → ℝ) (Y : X → Vec d) := Segment μ coords R (τ i) (coords i) t Y
  have all : ∀ i, ∃ t Y, (∃ u V, P i u V) → P i t Y := by
    intro i
    by_cases h : ∃ u V, P i u V
    · obtain ⟨u,V,h⟩ := h
      exact ⟨u,V,fun _ => h⟩
    · exact ⟨0,0,fun hh => (h hh).elim⟩
  choose t Y h using all
  apply rare_of_polar hd
  exact {
    x := coords
    e := fun i => ‖coords i‖⁻¹ • coords i
    ρ := fun i => ‖coords i‖/R
    R := R
    z := fun v i => ⟪coords i,v⟫
    t := t
    w := fun i => endpointCenter (coords i) (Y i)
    radius := hR.le
    radius_sq := hr
    balls := volume_ball μ coords K hin hfin hx
    polar := rays.mono fun i hi =>
      (show Segment μ coords R (τ i) (coords i) (t i) (Y i) from h i hi).polar
        (by omega) hR mx bx iso
  }

#print axioms beta_moment
#print axioms BetaRay.moments
#print axioms Projection.covariance
#print axioms Projection.cubics
#print axioms independent_cap
#print axioms Polar.ray
#print axioms Segment.polar
#print axioms rare_of_segments
end ConvexMix.Geometry
