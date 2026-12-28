import Survival
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.Thickening

/-! The rectangular case of multiplicative Brunn--Minkowski and its
compatibility with small-box approximation in the supremum metric. -/
open MeasureTheory Metric Set
open scoped Pointwise
set_option autoImplicit false
noncomputable section
namespace ConvexMix.BM

variable {d : ℕ}
local notation "V" => (Fin d → ℝ)

/-- Every point of the mixed box has a representation using the two boxes. -/
private theorem box_mem {l u s t z : V} {a b : ℝ}
    (h1 : 0 < a) (h2 : 0 < b) (hl : l ≤ u) (hr : s ≤ t)
    (hz : z ∈ Icc (a • l + b • s) (a • u + b • t)) :
    ∃ x ∈ Icc l u, ∃ y ∈ Icc s t, a • x + b • y = z := by
  have h (i : Fin d) : ∃ p ∈ Icc (a*l i) (a*u i), ∃ q ∈ Icc (b*s i) (b*t i),
      p + q = z i := by
    apply Set.mem_add.mp
    rw [Set.Icc_add_Icc (mul_le_mul_of_nonneg_left (hl i) h1.le)
        (mul_le_mul_of_nonneg_left (hr i) h2.le)]
    exact ⟨hz.1 i,hz.2 i⟩
  choose p hp q hq he using h
  refine ⟨fun i => p i / a,⟨?_,?_⟩,fun i => q i / b,⟨?_,?_⟩,?_⟩
  · intro i
    exact (le_div_iff₀ h1).mpr ((mul_comm _ _).le.trans (hp i).1)
  · intro i
    exact (div_le_iff₀ h1).mpr ((hp i).2.trans (mul_comm _ _).le)
  · intro i
    exact (le_div_iff₀ h2).mpr ((mul_comm _ _).le.trans (hq i).1)
  · intro i
    exact (div_le_iff₀ h2).mpr ((hq i).2.trans (mul_comm _ _).le)
  · funext i
    change a * (p i / a) + b * (q i / b) = z i
    rw [mul_div_cancel₀ _ h1.ne',mul_div_cancel₀ _ h2.ne',he]

/-- Weighted arithmetic-geometric mean in each coordinate, multiplied
over all coordinates. The box volumes can be zero. -/
theorem box_bound {A B C : Set V} {l u s t : V}
    (_hA : IsCompact A) (_hB : IsCompact B) (hC : IsCompact C)
    (hne : A.Nonempty) (hnf : B.Nonempty) (ha : A ⊆ Icc l u) (hb : B ⊆ Icc s t)
    {a b : ℝ} (h1 : 0 < a) (h2 : 0 < b) (hs : a+b=1)
    (mix : ∀ x ∈ Icc l u, ∀ y ∈ Icc s t, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C := by
  have hl := nonempty_Icc.mp (hne.mono ha)
  have hr := nonempty_Icc.mp (hnf.mono hb)
  have hm : a • l + b • s ≤ a • u + b • t := fun i =>
    add_le_add (mul_le_mul_of_nonneg_left (hl i) h1.le) (mul_le_mul_of_nonneg_left (hr i) h2.le)
  have sub : Icc (a • l + b • s) (a • u + b • t) ⊆ C := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := box_mem h1 h2 hl hr hz
    exact mix x hx y hy
  have hp (i : Fin d) : 0 ≤ u i - l i := sub_nonneg.mpr (hl i)
  have hq (i : Fin d) : 0 ≤ t i - s i := sub_nonneg.mpr (hr i)
  calc
    _ ≤ volume.real (Icc l u) ^ a * volume.real (Icc s t) ^ b := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow measureReal_nonneg
          (measureReal_mono ha isCompact_Icc.measure_lt_top.ne) h1.le
      · exact Real.rpow_le_rpow measureReal_nonneg
          (measureReal_mono hb isCompact_Icc.measure_lt_top.ne) h2.le
      · exact Real.rpow_nonneg measureReal_nonneg _
      · exact Real.rpow_nonneg measureReal_nonneg _
    _ ≤ volume.real (Icc (a • l + b • s) (a • u + b • t)) := by
      simp only [Measure.real_def,Real.volume_Icc_pi_toReal hl,Real.volume_Icc_pi_toReal hr,
        Real.volume_Icc_pi_toReal hm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Real.finsetProd_rpow _ _ (fun i _ => hp i),
        ← Real.finsetProd_rpow _ _ (fun i _ => hq i),← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)) ?_
      intro i _
      exact (Real.geom_mean_le_arith_mean2_weighted h1.le h2.le (hp i) (hq i) hs).trans_eq
        (by ring)
    _ ≤ _ := measureReal_mono sub hC.measure_lt_top.ne

/-- Enlarge the target once, before partitioning. Each point in either
box is within ε of an actual point in its corresponding set. -/
theorem small_mix {A B C : Set V} {l u s t : V}
    (hne : A.Nonempty) (hnf : B.Nonempty) (ha : A ⊆ Icc l u) (hb : B ⊆ Icc s t)
    {a b ε : ℝ} (h1 : 0 < a) (h2 : 0 < b) (hs : a+b=1) (he : 0 < ε)
    (hsmall : ∀ i, u i - l i ≤ ε) (hsmall' : ∀ i, t i - s i ≤ ε)
    (mix : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    ∀ x ∈ Icc l u, ∀ y ∈ Icc s t, a • x + b • y ∈ cthickening ε C := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨q,hq⟩ := hnf
  intro x hx y hy
  apply mem_cthickening_of_dist_le _ _ _ _ (mix p hp q hq)
  apply (dist_pi_le_iff he.le).mpr
  intro i
  have hp' : -ε ≤ x i - p i ∧ x i - p i ≤ ε := by
    constructor <;> linarith [hx.1 i,hx.2 i,(ha hp).1 i,(ha hp).2 i,hsmall i]
  have hq' : -ε ≤ y i - q i ∧ y i - q i ≤ ε := by
    constructor <;> linarith [hy.1 i,hy.2 i,(hb hq).1 i,(hb hq).2 i,hsmall' i]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.dist_eq,abs_le]
  have hsum : a*ε + b*ε = ε := by rw [← add_mul,hs,one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hp'.1 h1.le, mul_le_mul_of_nonneg_left hq'.1 h2.le]
  · linarith [mul_le_mul_of_nonneg_left hp'.2 h1.le, mul_le_mul_of_nonneg_left hq'.2 h2.le]

end ConvexMix.BM
