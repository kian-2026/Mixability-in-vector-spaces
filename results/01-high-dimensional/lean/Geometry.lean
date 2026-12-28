import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Reflected anchors and rare sets (Section 2)

All geometry in this file uses the Euclidean norm.  The ambient sample space
can instead be an arbitrary measured space, via the coordinate map x.  Small
depth is tested at t^4 so no real fourth-power convention is needed.
-/

open MeasureTheory Metric Set Module
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Geometry

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {X : Type*} {d : ℕ}

/-- Pairs of selected directions have disjoint open half-balls.
This is the unit-sphere variant of the Haar-volume packing argument. -/
theorem pack (S : Finset X) (e : X → Vec d) (he : ∀ i ∈ S, ‖e i‖ = 1)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (e i) (e j)) :
    S.card ≤ 3 ^ d := by
  let m : Measure (Vec d) := volume
  have half : (0:ℝ) < 1 / 2 := by norm_num
  have big : (0:ℝ) < 3 / 2 := by norm_num
  have dis : (↑S : Set X).PairwiseDisjoint (fun i => ball (e i) (1 / 2)) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    linarith [sep i hi j hj hij]
  have sub : (⋃ i ∈ S, ball (e i) (1 / 2)) ⊆ ball (0 : Vec d) (3 / 2) := by
    refine iUnion₂_subset (fun i hi => ball_subset_ball' ?_)
    rw [dist_zero_right, he i hi]
    norm_num
  have mpos : 0 < m.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos m 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have scale : ∀ (y : Vec d) (r : ℝ), 0 < r →
      m.real (ball y r) = r ^ d * m.real (ball 0 1) := by
    intro y r hr
    rw [Measure.real_def, m.addHaar_ball_of_pos y hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  have h := measureReal_mono (μ := m) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne), scale 0 _ big] at h
  simp only [scale _ _ half, Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (S.card : ℝ) ≤ 3 ^ d := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (1/2)^d * m.real (ball 0 1) by positivity)).mp
    rw [← mul_assoc (3 ^ d : ℝ), ← mul_pow, show (3:ℝ) * (1 / 2) = 3 / 2 by norm_num]
    exact h
  exact_mod_cast hcard

/-- A maximal family can be chosen even when the directions come from a
nonclosed subset. Its indices are actual anchors, avoiding a choice of lifts. -/
theorem direction_cover (U : Set X) (e : X → Vec d) (he : ∀ i ∈ U, ‖e i‖ = 1) :
    ∃ S : Finset X, (∀ j ∈ S, j ∈ U) ∧ S.card ≤ 3 ^ d ∧
      ∀ i ∈ U, ∃ j ∈ S, dist (e i) (e j) ≤ 1 := by
  classical
  let Valid (S : Finset X) := (∀ i ∈ S, i ∈ U) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (e i) (e j)
  let P (k : ℕ) := ∃ S : Finset X, Valid S ∧ S.card = k
  have bound (S : Finset X) (h : Valid S) : S.card ≤ 3 ^ d :=
    pack S e (fun i hi => he i (h.1 i hi)) h.2
  have init : P 0 := ⟨∅, by simp [Valid]⟩
  obtain ⟨S,hS,hcard⟩ := Nat.findGreatest_spec (Nat.zero_le (3 ^ d)) init
  refine ⟨S,hS.1,bound S hS,?_⟩
  intro i hi
  by_contra! hh
  have hn : i ∉ S := fun h => by have bad := hh i h; rw [dist_self] at bad; linarith
  have valid : Valid (insert i S) := by
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hS.1 _ hj
    intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with rfl | hjS <;>
      rcases Finset.mem_insert.mp hk with rfl | hkS
    · exact (hne rfl).elim
    · exact (hh k hkS).le
    · rw [dist_comm]
      exact (hh j hjS).le
    · exact hS.2 _ hjS _ hkS hne
  have bigger := Nat.le_findGreatest (P := P) (bound _ valid) ⟨_,valid,rfl⟩
  rw [Finset.card_insert_of_notMem hn, hcard] at bigger
  exact Nat.not_succ_le_self _ bigger

/-- A finite-measure version of the covering step. No measurability of U
or of the direction map is needed. -/
theorem cluster_mass [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (U : Set X) (x e : X → Vec d) (he : ∀ i ∈ U, ‖e i‖ = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ y, μ.real {i | dist (x i) y ≤ r} ≤ r ^ d)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, dist (e i) (e j) ≤ 1 → dist (x i) (x j) ≤ r) :
    μ.real U ≤ (3 * r) ^ d := by
  obtain ⟨S,hS,hcard,hcov⟩ := direction_cover U e he
  let A (j : X) := {i | dist (x i) (x j) ≤ r}
  have sub : U ⊆ ⋃ j ∈ S, A j := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := hcov i hi
    exact mem_iUnion₂.mpr ⟨j,hj,hpair i hi j (hS j hj) hij⟩
  calc
    μ.real U ≤ μ.real (⋃ j ∈ S, A j) := measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ S, μ.real (A j) := measureReal_biUnion_finset_le S A
    _ ≤ ∑ _j ∈ S, r ^ d := Finset.sum_le_sum (fun j _ => hball (x j))
    _ = (S.card : ℝ) * r ^ d := by simp
    _ ≤ (3:ℝ)^d * r^d := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (3 * r) ^ d := (mul_pow _ _ _).symm


/-- The normalization input for cluster_mass follows from containing a unit
ball. The coordinate map allows the source space to be a subtype of the body. -/
theorem volume_ball [MeasurableSpace X] (μ : Measure X) (x : X → Vec d)
    (K : Set (Vec d)) (hin : ball (0 : Vec d) 1 ⊆ K) (hfin : volume K ≠ ∞)
    (hx : ∀ C : Set (Vec d), MeasurableSet C →
      μ.real (x ⁻¹' C) = volume.real (K ∩ C) / volume.real K)
    (r : ℝ) (hr : 0 ≤ r) (y : Vec d) :
    μ.real {i | dist (x i) y ≤ r} ≤ r ^ d := by
  change μ.real (x ⁻¹' closedBall y r) ≤ _
  have hb : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hk := measureReal_mono hin hfin
  rw [hx _ measurableSet_closedBall]
  apply (div_le_iff₀ (hb.trans_le hk)).mpr
  calc
    volume.real (K ∩ closedBall y r) ≤ volume.real (closedBall y r) :=
      measureReal_mono inter_subset_right (isCompact_closedBall y r).measure_lt_top.ne
    _ = r ^ d * volume.real (ball (0 : Vec d) 1) := by
      rw [volume.addHaar_real_closedBall y hr, finrank_euclideanSpace_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (pow_nonneg hr _)

/-- The two coefficients in the projected third moment. -/
def A (D R : ℝ) := 2 * (D - 1) * R / (D * (D + 3))
def B (D R : ℝ) := -(2 * R) / (D * (D + 3))

theorem coeff_bounds {D R : ℝ} (hD : 9000 ≤ D) (hR : 0 ≤ R) (hR2 : R^2 = D*(D+2)) :
    D ≤ R ∧ R ≤ 11/10 * D ∧ 1 ≤ A D R ∧ A D R ≤ 2 ∧ -1 ≤ B D R ∧ B D R ≤ 0 := by
  have low : D ≤ R := by nlinarith
  have high : R ≤ D + 1 := by nlinarith
  have pos : 0 < D*(D+3) := by nlinarith
  refine ⟨low,by linarith,?_,?_,?_,?_⟩
  · apply (le_div_iff₀ pos).mpr
    nlinarith [mul_nonneg (show 0 ≤ D-1 by linarith) (sub_nonneg.mpr low)]
  · apply (div_le_iff₀ pos).mpr
    nlinarith [mul_nonneg (show 0 ≤ D-1 by linarith) (sub_nonneg.mpr high)]
  · apply (le_div_iff₀ pos).mpr
    nlinarith
  · apply (div_le_iff₀ pos).mpr
    linarith

/-- The cap-variance bound and radial covariance force the anchor
near the outer sphere. Only D ≥ 9000 and Dt ≤ 1 are needed here. -/
theorem radial_bounds {D R t ρ σ : ℝ} (hD : 9000 ≤ D) (hR : 0 ≤ R)
    (hR2 : R^2 = D*(D+2))
    (hr : 0 ≤ ρ) (hc : R^2*(1-ρ^2) = D^2 * σ^2)
    (hσ : σ^2 ≤ 8 * R^2 * t^4) :
    ρ ≤ 1 ∧ 1-ρ ≤ 8*D^2*t^4 ∧ σ ≤ 4*D*t^2 := by
  have hdp : 0 < D := by linarith
  have hrp : 0 < R := by nlinarith
  have low : 0 ≤ 1 - ρ^2 := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hrp)
    rw [hc]
    positivity
  have h1 : ρ ≤ 1 := by nlinarith
  have hsmall : 1-ρ^2 ≤ 8*D^2*t^4 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hrp)).mp
    rw [hc]
    convert mul_le_mul_of_nonneg_left hσ (sq_nonneg D) using 1
    ring
  refine ⟨h1, by nlinarith, ?_⟩
  have hrs : 8 * R^2 ≤ 16*D^2 := by nlinarith
  have aux := hσ.trans (mul_le_mul_of_nonneg_right hrs (show 0 ≤ t^4 by positivity))
  nlinarith only [aux, show 0 ≤ 4*D*t^2 by positivity]


/-- Replacing ρ by one costs at most 10(1-ρ), uniformly in the probe. -/
private theorem cubic_error {ρ a b z : ℝ} (hr : 0 ≤ ρ) (hr1 : ρ ≤ 1)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hb : -1 ≤ b) (hb' : b ≤ 0)
    (hz : |z| ≤ 1) :
    |(a * z^2 + b*(1-z^2)) - (ρ^3*a*z^2 + ρ*b*(1-ρ^2*z^2))| ≤ 10*(1-ρ) ∧
    |a*z - ρ^3*a*z| ≤ 10*(1-ρ) := by
  have hh : |1-ρ^3| ≤ 3*(1-ρ) := by
    rw [abs_of_nonneg (show 0 ≤ 1-ρ^3 by nlinarith [pow_le_one₀ hr hr1 (n := 3)])]
    nlinarith [mul_nonneg (sq_nonneg (ρ-1)) (show 0 ≤ ρ+2 by linarith)]
  have h1 : 0 ≤ 1-ρ := by linarith
  have z2 : |z^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hz
  constructor
  · rw [show (a*z^2+b*(1-z^2))-(ρ^3*a*z^2+ρ*b*(1-ρ^2*z^2)) =
        (1-ρ^3)*((a-b)*z^2)+(1-ρ)*b by ring]
    refine (abs_add_le _ _).trans ?_
    have hp : |(a-b)*z^2| ≤ 3 := by
      rw [abs_mul]
      have h := mul_le_mul (show |a-b| ≤ 3 from abs_le.mpr ⟨by linarith,by linarith⟩)
        z2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
      linarith
    have hq : |b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul, abs_mul (1-ρ), abs_of_nonneg h1]
    linarith only [mul_le_mul hh hp (abs_nonneg _) (by linarith : 0 ≤ 3*(1-ρ)),
      mul_le_mul_of_nonneg_left hq h1]
  · have hap : |a*z| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
      linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ a by linarith)]
    rw [show a*z-ρ^3*a*z = (1-ρ^3)*(a*z) by ring, abs_mul]
    linarith [mul_le_mul hh hap (abs_nonneg _) (by linarith : 0 ≤ 3*(1-ρ))]

private theorem budget {D R t ρ σ : ℝ} (hD : 9000 ≤ D) (hR2 : R^2 = D*(D+2))
    (ht : 0 ≤ t) (ht' : D*t ≤ 1)
    (hr : 1-ρ ≤ 8*D^2*t^4) (hs : σ ≤ 4*D*t^2) :
    2*R^2*σ + 10*(1-ρ) ≤ 16*D^3*t^2 := by
  have hp : 0 ≤ D := by linarith
  have h1 : t ≤ 1 := by nlinarith
  have h2 := pow_le_one₀ ht h1 (n := 2)
  have h3 : 8 * R^2 ≤ 12 * D^2 := by nlinarith
  have a := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*R^2 by positivity)
  have b := mul_le_mul_of_nonneg_right h3 (show 0 ≤ D*t^2 by positivity)
  have c := mul_le_mul_of_nonneg_right h2 (show 0 ≤ D^2*t^2 by positivity)
  have f := mul_le_mul_of_nonneg_right hD (show 0 ≤ D^2*t^2 by positivity)
  linarith only [a,b,c,f,hr,show 0 ≤ D^2*t^2 by positivity]

/-- Inputs from the ray disintegration at one anchor. The first two
identities encode x = ρ R e and its radial covariance. The estimates are
for unrounded moments, before passing to a common radius on the sphere. -/
structure Ray (D R τ : ℝ) (x e : Vec d) (ρ σ : ℝ)
    (T : Vec d → Vec d → Vec d → ℝ) : Prop where
  unit : ‖e‖ = 1
  anchor : x = (ρ*R) • e
  pos : 0 ≤ ρ
  sd : 0 ≤ σ
  covariance : R^2*(1-ρ^2) = D^2*σ^2
  cap : σ^2 ≤ 8*R^2*τ
  mixed : ∀ v : Vec d, ‖v‖ = 1 →
    |T e v v - (ρ^3*A D R*⟪e,v⟫^2 + ρ*B D R*(1-ρ^2*⟪e,v⟫^2))| ≤ R^2*σ
  repeated : ∀ v : Vec d, ‖v‖ = 1 →
    |T e e v - ρ^3*A D R*⟪e,v⟫| ≤ 2*R^2*σ

variable {D R t τ ρ σ : ℝ} {x e : Vec d} {T : Vec d → Vec d → Vec d → ℝ}

theorem Ray.approx (h : Ray D R τ x e ρ σ T)
    (hD : 9000 ≤ D) (hR : 0 ≤ R) (hR2 : R^2 = D*(D+2))
    (ht : 0 ≤ t) (ht' : D*t ≤ 1) (htau : τ ≤ t^4)
    (v : Vec d) (hv : ‖v‖ = 1) :
    |T e v v - (A D R*⟪e,v⟫^2 + B D R*(1-⟪e,v⟫^2))| ≤ 16*D^3*t^2 ∧
    |T e e v - A D R*⟪e,v⟫| ≤ 16*D^3*t^2 := by
  obtain ⟨_,_,ha,ha',hb,hb'⟩ := coeff_bounds hD hR hR2
  obtain ⟨hr1,hsmall,hs⟩ := radial_bounds hD hR hR2 h.pos h.covariance
    (h.cap.trans (mul_le_mul_of_nonneg_left htau (by positivity)))
  have hh := budget hD hR2 ht ht' hsmall hs
  have hz := abs_real_inner_le_norm e v
  rw [h.unit,hv,one_mul] at hz
  obtain ⟨h1,h2⟩ := cubic_error h.pos hr1 ha ha' hb hb' hz
  constructor
  · apply (abs_sub_le _ (ρ^3*A D R*⟪e,v⟫^2 + ρ*B D R*(1-ρ^2*⟪e,v⟫^2)) _).trans
    rw [abs_sub_comm] at h1
    linarith only [h.mixed v hv, h1, hh, mul_nonneg (sq_nonneg R) h.sd]
  · apply (abs_sub_le _ (ρ^3*A D R*⟪e,v⟫) _).trans
    rw [abs_sub_comm] at h2
    linarith only [h.repeated v hv, h2, hh]


/-- Scalar angular comparison. A single symmetric third moment is used
twice, once at each anchor. -/
theorem angular {a b z m ε : ℝ} (ha : 1 ≤ a) (hb : b ≤ 0)
    (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (h1 : |m - (a*z^2+b*(1-z^2))| ≤ ε)
    (h2 : |m - a*z| ≤ ε) :
    2 - 2*z ≤ 8*ε := by
  have hf : 1/2 ≤ (a-b)*z-b := by
    nlinarith [mul_nonneg (show 0 ≤ a-b-1 by linarith) (show 0 ≤ z by linarith)]
  have hp := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hz')
  have he : (1-z)*((a-b)*z-b) = (m - (a*z^2+b*(1-z^2))) - (m - a*z) := by ring
  rw [he] at hp
  linarith only [hp,(abs_le.mp h1).2,(abs_le.mp h2).1]

variable {τ' ρ' σ' : ℝ} {y v : Vec d}

theorem Ray.direction (h : Ray D R τ x e ρ σ T) (h' : Ray D R τ' y v ρ' σ' T)
    (symm : ∀ p q, T p q q = T q q p)
    (hD : 9000 ≤ D) (hR : 0 ≤ R) (hR2 : R^2 = D*(D+2))
    (ht : 0 ≤ t) (ht' : D*t ≤ 1) (htau : τ ≤ t^4) (htau' : τ' ≤ t^4)
    (hev : dist e v ≤ 1) :
    dist e v ≤ 12 * D * Real.sqrt D * t := by
  have hp : 0 ≤ D := by linarith
  have hz : ‖e-v‖^2 = 2 - 2*⟪e,v⟫ := by
    rw [norm_sub_sq_real, h.unit, h'.unit]
    ring
  rw [dist_eq_norm] at hev ⊢
  have hz1 : 1/2 ≤ ⟪e,v⟫ := by nlinarith [norm_nonneg (e-v)]
  have hz2 : ⟪e,v⟫ ≤ 1 := by linarith [sq_nonneg ‖e-v‖]
  have h1 := (h.approx hD hR hR2 ht ht' htau v h'.unit).1
  have h2 := (h'.approx hD hR hR2 ht ht' htau' e h.unit).2
  rw [← symm e v, real_inner_comm e v] at h2
  obtain ⟨_,_,ha,_,_,hb⟩ := coeff_bounds hD hR hR2
  have ang := angular ha hb hz1 hz2 h1 h2
  have sq : (12*D*Real.sqrt D*t)^2 = 144*D^3*t^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hp]
    ring
  have hs : 0 ≤ 12*D*Real.sqrt D*t := by positivity
  nlinarith only [ang,sq,hs,hz,show 0 ≤ D^3*t^2 by positivity]

/-- From a separation bound on unit directions to a separation bound on
anchors at their actual radii. -/
theorem Ray.cluster (h : Ray D R τ x e ρ σ T) (h' : Ray D R τ' y v ρ' σ' T)
    (symm : ∀ p q, T p q q = T q q p)
    (hD : 9000 ≤ D) (hR : 0 ≤ R) (hR2 : R^2 = D*(D+2))
    (ht : 0 ≤ t) (ht' : D*t ≤ 1) (htau : τ ≤ t^4) (htau' : τ' ≤ t^4)
    (hev : dist e v ≤ 1) :
    dist x y ≤ 20 * D^2 * Real.sqrt D * t := by
  have hp : 0 ≤ D := by linarith
  have ht1 : t ≤ 1 := by nlinarith
  have hroot : 2 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) hp).mpr (by linarith)
  have hd := h.direction h' symm hD hR hR2 ht ht' htau htau' hev
  have hR' := (coeff_bounds hD hR hR2).2.1
  obtain ⟨hρ,hδ,_⟩ := radial_bounds hD hR hR2 h.pos h.covariance
    (h.cap.trans (mul_le_mul_of_nonneg_left htau (by positivity)))
  obtain ⟨hρ',hδ',_⟩ := radial_bounds hD hR hR2 h'.pos h'.covariance
    (h'.cap.trans (mul_le_mul_of_nonneg_left htau' (by positivity)))
  have hdiff : |ρ-ρ'| ≤ 8 * D^2 * t^4 :=
    abs_sub_le_iff.mpr ⟨by linarith only [hρ,hδ'],by linarith only [hρ',hδ]⟩
  have hdt : D*t^3 ≤ 1 := by
    calc
      _ = D*t * t^2 := by ring
      _ ≤ 1*1 := mul_le_mul ht' (pow_le_one₀ ht ht1) (sq_nonneg t) zero_le_one
      _ = _ := one_mul _
  have hsmall : |ρ-ρ'| ≤ 4 * D * Real.sqrt D * t := by
    have hl : 8*(D*t^3) ≤ 4*Real.sqrt D := by linarith
    linarith only [hdiff,mul_le_mul_of_nonneg_left hl (show 0 ≤ D*t by positivity)]
  have hpart : dist (ρ • e) (ρ' • v) ≤ 16 * D * Real.sqrt D * t := by
    apply (dist_triangle _ (ρ • v) _).trans
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg h.pos, dist_eq_norm (ρ • v),
      ← sub_smul, norm_smul, Real.norm_eq_abs, h'.unit]
    linarith only [hd,hsmall,mul_le_mul_of_nonneg_right hρ (dist_nonneg (x := e) (y := v))]
  rw [h.anchor,h'.anchor,mul_comm ρ R,mul_comm ρ' R,mul_smul,mul_smul,
    dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hR]
  have hprod := mul_le_mul hR' hpart dist_nonneg (by positivity)
  linarith only [hprod,show 0 ≤ D^2*Real.sqrt D*t by positivity]

/-- The geometric inputs in one dimension. They concern individual rays
only: no comparison of different anchors or exceptional-set mass is assumed. -/
structure RayData [MeasurableSpace X] (μ : Measure X) (d : ℕ) (τ : X → ℝ) where
  x : X → Vec d
  e : X → Vec d
  ρ : X → ℝ
  σ : X → ℝ
  R : ℝ
  T : Vec d → Vec d → Vec d → ℝ
  symm : ∀ p q, T p q q = T q q p
  radius : 0 ≤ R
  radius_sq : R^2 = (d:ℝ)*(d+2)
  balls : ∀ r : ℝ, 0 ≤ r → ∀ y, μ.real {i | dist (x i) y ≤ r} ≤ r^d
  rays : ∀ᵐ i ∂μ, Ray d R (τ i) (x i) (e i) (ρ i) (σ i) T

/-- Section 2, equation (3), conditional on the one-anchor moment data.
The null set in RayData.rays may include the entire boundary. -/
theorem rare [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {τ : X → ℝ}
    (hd : 9000 ≤ d) (data : RayData μ d τ) :
    ∀ t : ℝ, 0 ≤ t → (d:ℝ) * t ≤ 1 →
    μ.real {i | τ i ≤ t^4} ≤ (60 * (d:ℝ)^2 * Real.sqrt (d:ℝ) * t)^d := by
  intro t ht ht'
  let U := {i | τ i ≤ t^4 ∧ Ray d data.R (τ i) (data.x i) (data.e i) (data.ρ i) (data.σ i) data.T}
  have hEq : {i | τ i ≤ t^4} =ᵐ[μ] U := by
    filter_upwards [data.rays] with i hi
    exact propext (and_iff_left hi).symm
  have realD : 9000 ≤ (d:ℝ) := by exact_mod_cast hd
  let r : ℝ := 20 * (d:ℝ)^2 * Real.sqrt d * t
  have hr : 0 ≤ r := by unfold r; positivity
  have eq : 60 * (d:ℝ)^2 * Real.sqrt d * t = 3*r := by unfold r; ring
  rw [measureReal_congr hEq, eq]
  apply cluster_mass μ U data.x data.e (fun i hi => hi.2.unit) hr (data.balls r hr)
  exact fun _ hi _ hj => hi.2.cluster hj.2 data.symm realD data.radius data.radius_sq
    ht ht' hi.1 hj.1


#print axioms pack
#print axioms cluster_mass
#print axioms volume_ball
#print axioms Ray.cluster
#print axioms rare
end ConvexMix.Geometry
