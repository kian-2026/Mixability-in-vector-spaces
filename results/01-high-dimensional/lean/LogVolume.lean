import Survival
import Restoration
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Four-point log concavity of cap volumes

We work in the original product coordinates. The cap direction may be zero,
and passing from strict tails to compact caps costs no mass when it is nonzero.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => (EuclideanSpace ℝ (Fin d))

/-- Multiplicative Brunn--Minkowski formulated without any regularity
assumption on the Minkowski sum. Both input volumes may vanish. -/
def LogVolume (d : ℕ) : Prop :=
  ∀ A B C : Set (Fin d → ℝ), IsCompact A → IsCompact B → IsCompact C →
    Convex ℝ A → Convex ℝ B → Convex ℝ C →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    (∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) →
      volume.real A ^ a * volume.real B ^ b ≤ volume.real C

private def upper (w : Plane d) (c s : ℝ) :=
  K.K ∩ {z | s ≤ w (z - K.centroid) + c}

private theorem upper_compact (w : Plane d) (c s : ℝ) :
    IsCompact (K.upper w c s) :=
  K.compact.inter_right (isClosed_le continuous_const
    ((w.continuous.comp (continuous_id.sub continuous_const)).add continuous_const))

private theorem upper_mix (w : Plane d) (c : ℝ) {u v a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y : V} (hx : x ∈ K.upper w c u) (hy : y ∈ K.upper w c v) :
    a • x + b • y ∈ K.upper w c (a*u + b*v) := by
  refine ⟨K.convex hx.1 hy.1 ha hb hab, ?_⟩
  change a*u+b*v ≤ w (a • x + b • y - K.centroid) + c
  have hh : a • x + b • y - K.centroid = a • (x-K.centroid) + b • (y-K.centroid) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hh, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hu : u ≤ w (x-K.centroid) + c := hx.2
  have hv : v ≤ w (y-K.centroid) + c := hy.2
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
    congrArg (fun t => t*c) hab]

private theorem upper_convex (w : Plane d) (c s : ℝ) :
    Convex ℝ (K.upper w c s) := by
  intro x hx y hy a b ha hb hab
  have h := K.upper_mix w c ha hb hab hx hy
  rwa [← add_mul, hab, one_mul] at h

private theorem upper_volume (w : Plane d) (hw : w ≠ 0) (c s : ℝ) :
    Tail.surv K.uniform (fun i => w (i.val-K.centroid)+c) s =
      volume.real (K.upper w c s) / volume.real K.K := by
  rw [Tail.surv, uniform_real]
  have hz : ∀ᵐ z ∂volume, w (z-K.centroid) ≠ s-c := by
    rw [ae_iff]
    simpa only [not_not] using plane_null K.centroid hw (s-c)
  congr 1
  unfold Measure.real
  congr 1
  apply measure_congr
  filter_upwards [hz] with z hz
  apply propext
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.property, (show s < w (i.val-K.centroid) + c from hi).le⟩
  · intro hz'
    exact ⟨⟨z,hz'.1⟩, show s < w (z-K.centroid)+c by
      exact lt_of_le_of_ne hz'.2 (by intro h; apply hz; linarith),rfl⟩

private theorem upper_log (h : LogVolume d) (w : Plane d) (c : ℝ)
    {u v a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    volume.real (K.upper w c u) ^ a * volume.real (K.upper w c v) ^ b ≤
      volume.real (K.upper w c (a*u+b*v)) :=
  h _ _ _ (K.upper_compact w c _) (K.upper_compact w c _) (K.upper_compact w c _)
    (K.upper_convex w c _) (K.upper_convex w c _) (K.upper_convex w c _)
    a b ha hb hab (fun _ hx _ hy => K.upper_mix w c ha.le hb.le hab hx hy)

private theorem four_point (h : LogVolume d) (w : Plane d) (c : ℝ)
    {u v h' : ℝ} (hu : u < v) (hh : 0 < h') :
    volume.real (K.upper w c u) * volume.real (K.upper w c (v+h')) ≤
      volume.real (K.upper w c (u+h')) * volume.real (K.upper w c v) := by
  have hlen : 0 < v+h'-u := by linarith
  let a := (v-u)/(v+h'-u)
  let b := h'/(v+h'-u)
  have ha : 0 < a := div_pos (sub_pos.mpr hu) hlen
  have hb : 0 < b := div_pos hh hlen
  have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
  have he : a*u + b*(v+h') = u+h' := by dsimp [a,b]; field_simp; ring
  have he' : b*u + a*(v+h') = v := by dsimp [a,b]; field_simp; ring
  have h₁ := K.upper_log h w c (u := u) (v := v+h') ha hb hab
  have h₂ := K.upper_log h w c (u := u) (v := v+h') hb ha ((add_comm _ _).trans hab)
  rw [he] at h₁
  rw [he'] at h₂
  let X := volume.real (K.upper w c u)
  let Y := volume.real (K.upper w c (v+h'))
  have hx : 0 ≤ X := measureReal_nonneg
  have hy : 0 ≤ Y := measureReal_nonneg
  rcases hx.eq_or_lt with e | xp
  · change X * Y ≤ _
    rw [← e,zero_mul]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  rcases hy.eq_or_lt with e | yp
  · change X * Y ≤ _
    rw [← e,mul_zero]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  calc
    X * Y = X ^ a * Y ^ b * (X ^ b * Y ^ a) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add xp, ← Real.rpow_add yp,
        add_comm b a, hab, Real.rpow_one, Real.rpow_one]
    _ ≤ _ := mul_le_mul h₁ h₂ (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _))
      measureReal_nonneg

/-- All affine projections, including constant ones, satisfy the exact
four-point condition used by the one-dimensional tail estimates. -/
theorem log_affine (h : LogVolume d) (w : Plane d) (c : ℝ) :
    Tail.LC K.uniform (fun i => w (i.val-K.centroid)+c) := by
  intro u v t hu ht
  rcases hu.eq_or_lt with rfl | hu
  · rw [mul_comm]
  rcases ht.eq_or_lt with e | ht
  · simp [← e]
  by_cases hw : w = 0
  · subst w
    by_cases hc : v+t < c
    · have h₁ : u < c := by linarith
      have h₂ : u+t < c := by linarith
      have h₃ : v < c := by linarith
      simp [Tail.surv, hc, h₁, h₂, h₃]
    · have hzero : Tail.surv K.uniform (fun i => (0 : Plane d) (i.val-K.centroid)+c)
          (v+t) = 0 := by simp [Tail.surv, hc]
      rw [hzero, mul_zero]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
  simp_rw [K.upper_volume w hw c]
  rw [div_mul_div_comm, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (K.four_point h w c hu ht)
    (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- Survival functions in any centered linear coordinates. -/
theorem log_caps (L : V ≃L[ℝ] E) (h : LogVolume d) (v : E) :
    Tail.LC K.uniform (fun i => ⟪K.white L i,v⟫) := by
  let w := ((InnerProductSpace.toDual ℝ E) v).comp L.toContinuousLinearMap
  have he (i : K.K) : ⟪K.white L i,v⟫ = w (i.val-K.centroid)+0 := by
    rw [real_inner_comm, add_zero]
    rfl
  simp_rw [he]
  exact K.log_affine h w 0

end ConvexMix.Body
