import Port435
import Rates
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Filter Topology Set
set_option autoImplicit false
noncomputable section
namespace ConvexMix

/-! Quantitative estimates for the paired groups of Section 3.

The input is local: unconditioned moments of the initial groups and individual
cross-corrections, a conditional experiment for each terminal group, and
one-position marginal estimates. No success probability is assumed.
-/

variable {d n : ℕ} {C : ℝ}

theorem eventually_group_log :
    ∀ᶠ d : ℕ in atTop, Real.log (2 * (d:ℝ)) ^ (32:ℕ) ≤ (d:ℝ)^2 := by
  have ht : Tendsto (fun d : ℕ => 2 * (d : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hl := ht.eventually
    (isLittleO_log_rpow_rpow_atTop (↑(32:ℕ)) (show (0:ℝ) < 1 by norm_num)).eventuallyLE
  filter_upwards [hl, eventually_ge_atTop 2] with d h hd
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (d:ℝ))] at h
  exact (le_abs_self _).trans (h.trans (by nlinarith))

/-- Includes 512 initial tests, 1020 cross-corrections, two final groups
and the normalized cost of the 16 possible terminal positions. -/
def blockConstant (C : ℝ) : ℝ := 512*(2*C) + 1020*(2^64*C) + 2*C^8 + 17*C

theorem blockConstant_pos (hC : 0 < C) : 0 < blockConstant C := by
  unfold blockConstant
  positivity

namespace Group

def radius (D : ℝ) (i : ℕ) : ℝ := D ^ ((7 - 3*(i:ℝ)) / 8)

theorem first_power {D : ℝ} (h : 0 < D) : radius D 0 ^ 64 = D ^ 56 := by
  unfold radius
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_natCast D 56]
  congr 1
  norm_num

theorem next_power {D : ℝ} (h : 0 < D) (i : ℕ) :
    radius D i ^ 64 = radius D (i+1) ^ 64 * D ^ 24 := by
  unfold radius
  rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le,
    ← Real.rpow_natCast D 24, ← Real.rpow_add h]
  congr 1
  push_cast
  ring

theorem last_power {D : ℝ} (h : 0 < D) :
    (C * D * radius D 8)^8 = C^8 / D^9 := by
  rw [mul_assoc, mul_pow]
  unfold radius
  have he : D * D ^ ((7-3*(↑(8:ℕ):ℝ))/8) = D ^ (-(9/8:ℝ)) := by
    calc
      _ = D ^ (1:ℝ) * D ^ ((7-3*(↑(8:ℕ):ℝ))/8) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add h]; congr 1; norm_num
  rw [he, ← Real.rpow_mul_natCast h.le, show -(9/8:ℝ) * ↑(8:ℕ) = -↑(9:ℕ) by norm_num,
    Real.rpow_neg h.le, Real.rpow_natCast, div_eq_mul_inv]

theorem first_budget {D : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hl : Real.log (2*D)^32 ≤ D^2) :
    C * (D^48 * (Real.log (2*D)^32 + D^(1/2:ℝ))) ≤
    radius D 0 ^ 64 * (2*C/D^6) := by
  have hd : 0 < D := by linarith
  have hh : D^(1/2:ℝ) ≤ D^2 := by
    rw [← Real.rpow_natCast D 2]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  calc
    _ ≤ C * (D^48 * (D^2 + D^2)) := by gcongr
    _ = _ := by rw [first_power hd]; field_simp; ring

theorem step_budget {D : ℝ} (hD : 0 < D) (hC : 0 ≤ C)
    (hl : Real.log (2*D)^32 ≤ D^2) (i : ℕ) :
    C * (Real.log (2*D)^32 * radius D i ^ 64 / D^32) ≤
    (radius D (i+1)/2)^64 * (2^64*C/D^6) := by
  calc
    _ ≤ C * (D^2 * radius D i ^ 64 / D^32) := by gcongr
    _ = _ := by rw [next_power hD i]; field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]

/-- Markov at order 64, with no positivity or measurability requirement
on a chosen version of the vector beyond integrability of the moment. -/
theorem markov64 {Y : Ω → E} {r p : ℝ} (hr : 0 < r)
    (hi : Integrable (fun w => ‖Y w‖^64) P)
    (he : (∫ w, ‖Y w‖^64 ∂P) ≤ r^64 * p) :
    P.real {w | r < ‖Y w‖} ≤ p := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (f := fun w => ‖Y w‖^64) (Eventually.of_forall fun w => pow_nonneg (norm_nonneg (Y w)) 64) hi (r^64)
  apply (mul_le_mul_iff_right₀ (pow_pos hr 64)).mp
  apply le_trans _ (hm.trans he)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  exact pow_le_pow_left₀ hr.le (LT.lt.le hw) 64


/-- When the target is fixed, the eight potential rejection events are
independent. They need not be independent after averaging over targets.
Only the disintegration identity on the intersection is needed here. -/
def Fresh (P : Measure Ω) (J : Fin 8 → Set Ω) (p : ℝ) : Prop :=
  ∃ Q : Ω → Measure Ω,
    Integrable (fun w => (Q w).real (⋂ i, J i)) P ∧
    P.real (⋂ i, J i) = ∫ w, (Q w).real (⋂ i, J i) ∂P ∧
    ∀ᵐ w ∂P, iIndepSet J (Q w) ∧ ∀ i, (Q w).real (J i) ≤ p

theorem Fresh.eight {J : Fin 8 → Set Ω} {p : ℝ} (h : Fresh P J p) :
    P.real (⋂ i, J i) ≤ p^8 := by
  obtain ⟨Q,hi,he,hq⟩ := h
  rw [he]
  calc
    _ ≤ ∫ _ : Ω, p^8 ∂P := by
      refine integral_mono_ae hi (integrable_const _) ?_
      filter_upwards [hq] with w hw
      have hh : Q w (⋂ i, J i) = ∏ i, Q w (J i) := by
        simpa using hw.1.meas_biInter Finset.univ
      simp only [Measure.real_def, hh, ENNReal.toReal_prod]
      calc
        _ ≤ ∏ _i : Fin 8, p :=
          Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun i _ => hw.2 i)
        _ = _ := by simp
    _ = _ := by simp

theorem Fresh.terminal {J : Fin 8 → Set Ω} {D : ℝ}
    (hD : 1 ≤ D) (h : Fresh P J (C * D * radius D 8)) :
    P.real (⋂ i, J i) ≤ C^8/D^6 := by
  have hd : 0 < D := by linarith
  have ht := h.eight
  rw [last_power hd] at ht
  exact ht.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hD (by omega)))

omit [IsProbabilityMeasure P] in
/-- A finite union bound with no independence requirement. -/
theorem union_bound {ι : Type*} [Fintype ι] (F : ι → Set Ω) {p : ℝ}
    (h : ∀ i, P.real (F i) ≤ p) :
    P.real (⋃ i, F i) ≤ (Fintype.card ι : ℝ) * p := by
  refine (measureReal_iUnion_fintype_le F).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- Radius truncation, including the sign of the requested displacement. -/
def aim (r : ℝ) (x : E) : E := if ‖x‖ ≤ r then -x else 0

theorem merge {x y u v : E} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hu : ‖u - aim r y‖ ≤ s / 2) (hv : ‖v - aim r x‖ ≤ s / 2) :
    ‖x + y + u + v‖ ≤ s := by
  simp only [aim, ite_eq_left hx, ite_eq_left hy, sub_neg_eq_add] at hu hv
  have h : x + y + u + v = u + y + (v + x) := by ac_rfl
  rw [h]
  exact (norm_add_le _ _).trans (by linarith)


def width (i : ℕ) := 2^(9-i)

def checks (i : ℕ) : ℕ := 1024 - 2 * width i

theorem width_step (i : ℕ) (hi : i < 8) : width i = 2 * width (i+1) := by
  unfold width
  rw [show 9 - i = 9 - (i+1) + 1 by omega, pow_succ, mul_comm]

theorem checks_step (i : ℕ) (hi : i < 8) :
    checks (i+1) = checks i + 2 * width (i+1) := by
  have hw : width i ≤ 512 := by
    unfold width
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 9-i ≤ 9 by omega)).trans
      (by decide)
  unfold checks
  have he := width_step i hi
  omega

/-- Unnormalized moment of a single random vector. -/
def Moment (P : Measure Ω) (Y : Ω → E) (M : ℝ) : Prop :=
  Integrable (fun w => ‖Y w‖^64) P ∧ (∫ w, ‖Y w‖^64 ∂P) ≤ M

/-- Local data of the eight binary rounds. At level i the sums are
S i j, 0 ≤ j < 2^(9-i). The two U's are actual displacements. Their
targets are computed from the opposite unmodified sum at this level. -/
structure Tree (P : Measure Ω) (E : Type*) [NormedAddCommGroup E] (D C : ℝ) where
  S : ℕ → ℕ → Ω → E
  U : ℕ → ℕ → Bool → Ω → E
  init64 : ∀ j < width 0,
    Moment P (S 0 j) (C * (D^48 * (Real.log (2*D)^32 + D^(1/2:ℝ))))
  cross64 : ∀ i < 8, ∀ j < width (i+1), ∀ b : Bool,
    Moment P (fun w => U i j b w - aim (radius D i)
      (S i (if b then 2*j else 2*j+1) w))
      (C * (Real.log (2*D)^32 * radius D i ^ 64 / D^32))
  update : ∀ i < 8, ∀ j < width (i+1), ∀ w,
    S (i+1) j w = S i (2*j) w + S i (2*j+1) w + U i j false w + U i j true w
  missed : Bool → Fin 8 → Set Ω
  trials : ∀ b, Fresh P (missed b) (C * D * radius D 8)
  finalMove : Bool → Ω → E
  final_eq : ∀ b w, w ∉ (⋂ i, missed b i) →
    finalMove b w = aim (radius D 8) (S 8 (if b then 0 else 1) w)

variable {D : ℝ}

def Tree.excess (T : Tree P E D C) (i : ℕ) : Set Ω :=
  ⋃ j : Fin (width i), {w | radius D i < ‖T.S i j.val w‖}

def Tree.deviation (T : Tree P E D C) (i j : ℕ) (b : Bool) : Set Ω :=
  {w | radius D (i+1) / 2 <
    ‖T.U i j b w - aim (radius D i) (T.S i (if b then 2*j else 2*j+1) w)‖}

omit [IsProbabilityMeasure P] in
theorem Tree.within (T : Tree P E D C) {i j : ℕ} {w : Ω}
    (h : w ∉ T.excess i) (hj : j < width i) :
    ‖T.S i j w‖ ≤ radius D i := by
  apply le_of_not_gt
  exact fun hw => h (mem_iUnion.mpr ⟨⟨j, hj⟩, hw⟩)

omit [IsProbabilityMeasure P] in
theorem Tree.propagate (T : Tree P E D C) (i : ℕ) (hi : i < 8) :
    T.excess (i+1) ⊆ T.excess i ∪
      ⋃ j : Fin (width (i+1)), ⋃ b : Bool, T.deviation i j.val b := by
  intro w hw
  by_contra hn
  have h0 : w ∉ T.excess i := fun h => hn (Or.inl h)
  have h1 (j : Fin (width (i+1))) (b : Bool) : w ∉ T.deviation i j.val b :=
    fun h => hn (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨b,h⟩⟩))
  obtain ⟨j,hj⟩ := mem_iUnion.mp hw
  have hw' := width_step i hi
  have ha := T.within h0 (show 2*j.val < width i by omega)
  have hb := T.within h0 (show 2*j.val+1 < width i by omega)
  change radius D (i+1) < ‖T.S (i+1) j.val w‖ at hj
  rw [T.update i hi _ j.isLt] at hj
  exact (not_le_of_gt hj) (merge ha hb
    (le_of_not_gt (h1 j false)) (le_of_not_gt (h1 j true)))

theorem Tree.excess_bound (T : Tree P E D C) (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hl : Real.log (2*D)^32 ≤ D^2) (i : ℕ) (hi : i ≤ 8) :
    P.real (T.excess i) ≤ 512 * (2*C / D^6) + (checks i : ℝ) * (2^64*C/D^6) := by
  have hd : 0 < D := by linarith
  have hp (l : ℕ) : 0 < radius D l := Real.rpow_pos_of_pos hd _
  induction i with
  | zero =>
    have hh (j : Fin (width 0)) :
        P.real {w | radius D 0 < ‖T.S 0 j.val w‖} ≤ 2*C/D^6 :=
      markov64 (hp 0) (T.init64 j.val j.isLt).1
        ((T.init64 j.val j.isLt).2.trans (first_budget hD hC hl))
    simpa [Tree.excess,checks,width] using union_bound
      (fun j : Fin (width 0) => {w | radius D 0 < ‖T.S 0 j.val w‖}) hh
  | succ i ih =>
    have hi' : i < 8 := hi
    have hdv (j : Fin (width (i+1))) (b : Bool) :
        P.real (T.deviation i j.val b) ≤ 2^64*C/D^6 :=
      markov64 (half_pos (hp (i+1))) (T.cross64 i hi' j.val j.isLt b).1
        ((T.cross64 i hi' j.val j.isLt b).2.trans (step_budget hd hC hl i))
    have hu (j : Fin (width (i+1))) :
        P.real (⋃ b : Bool, T.deviation i j.val b) ≤ 2 * (2^64*C/D^6) := by
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using
        union_bound (fun b : Bool => T.deviation i j.val b) (hdv j)
    have ht := union_bound
      (fun j : Fin (width (i+1)) => ⋃ b : Bool, T.deviation i j.val b) hu
    rw [Fintype.card_fin] at ht
    refine (measureReal_mono (T.propagate i hi') (measure_ne_top _ _)).trans ?_
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (ih hi'.le) ht).trans ?_
    rw [checks_step i hi']
    push_cast
    exact le_of_eq (by ring)


/-- Sum of all points after both terminal groups have made their moves. -/
def Tree.total (T : Tree P E D C) (w : Ω) :=
  T.S 8 0 w + T.S 8 1 w + T.finalMove false w + T.finalMove true w

omit [IsProbabilityMeasure P] in
theorem Tree.total_eq_zero (T : Tree P E D C) {w : Ω} (h : w ∉ T.excess 8)
    (hm : ∀ b, w ∉ (⋂ i, T.missed b i)) : T.total w = 0 := by
  have h0 := T.within h (show 0 < width 8 by decide)
  have h1 := T.within h (show 1 < width 8 by decide)
  unfold Tree.total
  rw [T.final_eq false w (hm false), T.final_eq true w (hm true)]
  simp only [Bool.false_eq_true, ↓reduceIte, aim, h0, h1]
  rw [add_assoc (T.S 8 0 w) (T.S 8 1 w) _, add_neg_cancel, add_zero, add_neg_cancel]

/-- The tree may have dependent sibling moves, and dependence between
the terminal rejection experiments is allowed as well. -/
theorem Tree.failure (T : Tree P E D C) (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hl : Real.log (2*D)^32 ≤ D^2) :
    P.real {w | T.total w ≠ 0} ≤ blockConstant C / D^6 := by
  have ht : {w | T.total w ≠ 0} ⊆ T.excess 8 ∪ ⋃ b : Bool, ⋂ i, T.missed b i := by
    intro w hw
    by_contra hn
    exact hw (T.total_eq_zero (fun h => hn (Or.inl h))
      (fun b h => hn (Or.inr (mem_iUnion.mpr ⟨b,h⟩))))
  have h1 := T.excess_bound hD hC hl 8 le_rfl
  rw [show checks 8 = 1020 by decide, Nat.cast_ofNat] at h1
  have h2 := union_bound (fun b : Bool => ⋂ i, T.missed b i)
    (fun b => (T.trials b).terminal hD)
  rw [Fintype.card_bool, Nat.cast_ofNat] at h2
  refine (measureReal_mono ht (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hd : 0 < D := by linarith
  unfold blockConstant
  field_simp
  linarith

variable {X : Type*} [MeasurableSpace X] {μ t : Measure X} {c : Fin d → X → ℝ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The pathwise accounting identity ties the Euclidean residual to
the centered output sum through an invertible whitening map, even on failures. -/
def Accounts (c : Fin d → X → ℝ) (Y : Ω → Fin n → X) (T : Tree P (Space d) d C) :=
  ∃ L : (Fin d → ℝ) ≃L[ℝ] Space d,
    ∀ w, L (fun j => ∑ i, c j (Y w i)) = T.total w

theorem failure_of_accounts {Y : Ω → Fin n → X} (hY : Measurable Y)
    {T : Tree P (Space d) d C} (h : Accounts c Y T) (hc : Regular c)
    (hd : 1 ≤ d) (hC : 0 ≤ C) (hl : Real.log (2*(d:ℝ))^32 ≤ (d:ℝ)^2) :
    (P.map Y).real (success c n)ᶜ ≤ blockConstant C / (d:ℝ)^6 := by
  rw [Measure.real_def, Measure.map_apply hY (success_measurable hc).compl]
  have sub : Y ⁻¹' (success c n)ᶜ ⊆ {w | T.total w ≠ 0} := by
    intro w hw hz
    obtain ⟨L,hL⟩ := h
    have hzero : (fun j => ∑ i, c j (Y w i)) = 0 := by
      apply L.injective
      rw [hL w,hz,map_zero]
    exact hw (fun j => congrFun hzero j)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (measureReal_mono sub (measure_ne_top _ _)).trans (T.failure hd' hC hl)


/-- The ordinary positions need small *local* density errors. A terminal
position only needs a uniform upper bound, since it need not be shifted by
a kernel continuous in the prescribed law. -/
def PositionBounds (P : Measure Ω) (Y : Ω → Fin n → X) (μ t : Measure X) (D C : ℝ) : Prop :=
  ∃ B : Finset (Fin n), B.card ≤ 16 ∧
    (∀ i ∉ B, ∀ s, MeasurableSet s →
      |P.real {w | Y w i ∈ s} - t.real s| ≤ C * D^(-(1/8:ℝ)) * μ.real s) ∧
    (∀ i ∈ B, ∀ s, MeasurableSet s → P.real {w | Y w i ∈ s} ≤ C * μ.real s)

omit [IsProbabilityMeasure P] in
theorem average_error (e : Fin n → ℝ) (B : Finset (Fin n))
    (hb : B.card ≤ 16) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : ∀ i ∉ B, |e i| ≤ u) (ht : ∀ i ∈ B, |e i| ≤ v) :
    |∑ i, e i| ≤ (n:ℝ)*u + 16*v := by
  have ha (i : Fin n) : |e i| ≤ u + (if i ∈ B then v else 0) := by
    by_cases hi : i ∈ B
    · rw [ite_eq_left hi]
      exact (ht i hi).trans (le_add_of_nonneg_left hu)
    · rw [ite_eq_right hi, add_zero]
      exact he i hi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hv)

theorem marginal_budget (hC : 0 ≤ C) (hd : 1 ≤ d) (hn : d ≤ n) :
    (n:ℝ) * (C * (d:ℝ)^(-(1/8:ℝ))) + 16*C ≤
    (n:ℝ) * (blockConstant C * (d:ℝ)^(-(1/8:ℝ))) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (d:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (d:ℝ) := by linarith
  have hpow : (d:ℝ)^(1/8:ℝ) ≤ (n:ℝ) := by
    apply le_trans _ hn'
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd' (show (1/8:ℝ) ≤ 1 by norm_num)
  have haux : 1 ≤ (n:ℝ) * (d:ℝ)^(-(1/8:ℝ)) := by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos h0 _)).mpr hpow
  have hB : 17*C ≤ blockConstant C := by
    unfold blockConstant
    exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (n:ℝ) * (17*C * (d:ℝ)^(-(1/8:ℝ))) := by
      linarith [mul_le_mul_of_nonneg_right haux hC]
    _ ≤ _ := by gcongr

theorem average_of_positions {Y : Ω → Fin n → X} (hY : Measurable Y)
    (hp : PositionBounds P Y μ t d C) (hd : 1 ≤ d) (hn : d ≤ n) (hC : 0 ≤ C)
    (ht : ∀ s, MeasurableSet s → t.real s ≤ C * μ.real s) :
    Close μ (blockConstant C * (d:ℝ)^(-(1/8:ℝ))) (avg (P.map Y)) t := by
  obtain ⟨B,hB,hordinary,hterminal⟩ := hp
  have : IsProbabilityMeasure (P.map Y) := ConvexMix.probability_map hY.aemeasurable
  intro s hs
  let p := fun i : Fin n => P.real {w | Y w i ∈ s}
  let e := fun i : Fin n => p i - t.real s
  have htr (i : Fin n) (hi : i ∈ B) : |e i| ≤ C * μ.real s := by
    have h1 : 0 ≤ p i := measureReal_nonneg
    have h2 : p i ≤ C*μ.real s := hterminal i hi s hs
    have h3 : 0 ≤ t.real s := measureReal_nonneg
    change |p i - t.real s| ≤ C * μ.real s
    exact abs_le.mpr ⟨by linarith [ht s hs], by linarith⟩
  have hs' := average_error e B hB
    (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg d) _)) measureReal_nonneg)
    (mul_nonneg hC measureReal_nonneg) (fun i hi => hordinary i hi s hs) htr
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmap (i : Fin n) : (P.map Y).real ((fun v => v i) ⁻¹' s) = p i := by
    rw [Measure.real_def, Measure.map_apply hY ((measurable_pi_apply i) hs)]
    rfl
  have ha : (avg (P.map Y)).real s - t.real s = (∑ i, e i) / n := by
    rw [avg_real _ _ hs]
    simp only [hmap,e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [ha,abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  refine hs'.trans ?_
  have hq := mul_le_mul_of_nonneg_right (marginal_budget hC hd hn)
    (measureReal_nonneg (μ := μ) (s := s))
  linarith


end Group

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : Fin d → X → ℝ}
  {a b : ℝ}

/-- The local sampling input for an arbitrary prescribed centered law.
The constant includes the density upper bound. The output coordinates
and the 512 original group sums are functions on a common probability space. -/
def GroupedSampler (c : Fin d → X → ℝ) (n : ℕ) (μ : Measure X) (a b C : ℝ) : Prop :=
  2*b ≤ C ∧
  ∀ t : Measure X, IsProbabilityMeasure t → Centered c t → Band μ (a/2) (2*b) t →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → Fin n → X)
      (T : Group.Tree P (Group.Space d) d C), IsProbabilityMeasure P ∧ Measurable Y ∧
        Group.Accounts c Y T ∧ Group.PositionBounds P Y μ t d C

/-- From single-group and single-position bounds to the exact candidate
estimate used in Rates. This does not require independence across
different corrections or between tests at different levels. -/
theorem blockEstimate_of_grouped (hC : 0 < C) (hd : 2 ≤ d) (hn : d ≤ n)
    (hlog : Real.log (2 * (d:ℝ)) ^ (32:ℕ) ≤ (d:ℝ)^2)
    (hc : Regular c) (hs : GroupedSampler c n μ a b C) :
    BlockEstimate c n μ a b (blockConstant C) := by
  intro t ht hct bt
  obtain ⟨hB,hs'⟩ := hs
  obtain ⟨Ω,mΩ,P,Y,T,hP,hY,hacc,hpos⟩ := hs' t ht hct bt
  have hd' : 1 ≤ d := by omega
  refine ⟨P.map Y, ConvexMix.probability_map hY.aemeasurable,
    Group.failure_of_accounts hY hacc hc hd' hC.le hlog,
    Group.average_of_positions hY hpos hd' hn hC.le ?_⟩
  intro s hms
  exact (bt s hms).2.trans (mul_le_mul_of_nonneg_right hB measureReal_nonneg)

/-- The same constant works uniformly over all bodies, dimensions
past the logarithmic cutoff, and lengths at least d. -/
theorem eventually_blockEstimate_of_grouped (hC : 0 < C) :
    ∀ᶠ d : ℕ in atTop, ∀ K : Model d, ∀ k, d ≤ k →
      GroupedSampler K.c k K.μ a b C →
      BlockEstimate K.c k K.μ a b (blockConstant C) := by
  filter_upwards [eventually_ge_atTop 2, eventually_group_log] with d hd hl K k hk hs
  exact blockEstimate_of_grouped hC hd hk hl K.reg hs

end ConvexMix
