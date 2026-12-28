import Attain
import CutGeneral
import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Joint cap continuity and halfspace depth

Normalise nonzero functionals on the compact unit sphere of the dual.
This choice of norm does not affect the halfspaces. Closed sublevel
sets of depth are compact-factor projections. The segment bound holds
for every pair of points, including points outside the body.
-/
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
variable {d : ℕ} (K : Body d)
local notation "V" => (Fin d → ℝ)
local notation "S" => (Metric.sphere (0 : Plane d) 1)

/-- Simultaneous continuity in the base point and nonzero normal. -/
theorem cap_joint_continuousAt (p : V × Plane d) (hp : p.2 ≠ 0) :
    ContinuousAt (fun q : V × Plane d => K.uniform.real (K.cap q.1 q.2)) p := by
  let f := fun q : V × Plane d => (K.cap q.1 q.2).indicator (1 : K.K → ℝ)
  have he : (fun q : V × Plane d => K.uniform.real (K.cap q.1 q.2)) =
      fun q => ∫ z, f q z ∂K.uniform := funext fun q =>
    (integral_indicator_one (K.cap_meas q.1 q.2)).symm
  rw [he]
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · exact Eventually.of_forall fun q =>
      ((integrable_const (1:ℝ)).indicator (K.cap_meas q.1 q.2)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => Eventually.of_forall fun z => by
      by_cases h : z ∈ K.cap q.1 q.2 <;> simp [f,h]
  · exact integrable_const _
  filter_upwards [K.plane_ae p.1 hp] with z hz
  have hv : Continuous (fun q : V × Plane d => q.2 (z.val-q.1)) :=
    continuous_snd.clm_apply (continuous_const.sub continuous_fst)
  rcases lt_or_gt_of_ne hz with hn|hs
  · have hh : ∀ᶠ q in 𝓝 p, f q z = 1 :=
      ((hv.tendsto p).eventually (gt_mem_nhds hn)).mono fun q h =>
        indicator_of_mem (show z ∈ K.cap q.1 q.2 from (show q.2 (z.val-q.1) < 0 from h).le) _
    exact (continuousAt_const (y := (1:ℝ))).congr (EventuallyEq.symm hh)
  · have hh : ∀ᶠ q in 𝓝 p, f q z = 0 :=
      ((hv.tendsto p).eventually (lt_mem_nhds hs)).mono fun q h =>
        indicator_of_notMem (show z ∉ K.cap q.1 q.2 from
          not_le.mpr (show 0 < q.2 (z.val-q.1) from h)) _
    exact (continuousAt_const (y := (0:ℝ))).congr (EventuallyEq.symm hh)

/-- The infimum defining depth equals the cap probability of a unit normal. -/
theorem depth_attained_unit (hd : 0 < d) (y : V) :
    ∃ w ∈ S, K.uniform.real (K.cap y w) = K.depth y := by
  obtain ⟨w, hw, hmin⟩ := K.attain hd y
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · simp [norm_smul,(norm_pos_iff.mpr hw).ne']
  · have he : K.cap y (‖w‖⁻¹ • w) = K.cap y w := by
      ext z
      change ‖w‖⁻¹ * w (z.val-y) ≤ 0 ↔ w (z.val-y) ≤ 0
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hw),mul_zero]
    rw [he]
    exact le_antisymm hmin (K.depth_le y w)

/-- The depth sublevels are closed by projection along a compact sphere. -/
theorem depth_sublevel_closed (hd : 0 < d) (a : ℝ) :
    IsClosed {y | K.depth y ≤ a} := by
  let : ProperSpace (Plane d) := FiniteDimensional.proper_real _
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Plane d) 1)
  let f := fun p : V × S => K.uniform.real (K.cap p.1 p.2.val)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : p.2.val ≠ 0 := by
      intro h
      have hs := p.2.property
      simp [h] at hs
    have hh : Continuous (fun q : V × S => (q.1, q.2.val)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact ContinuousAt.comp' (f := fun q : V × S => (q.1, q.2.val)) (x := p)
      (g := fun q : V × Plane d => K.uniform.real (K.cap q.1 q.2))
      (K.cap_joint_continuousAt (p.1,p.2.val) hp) hh.continuousAt
  have he : {y | K.depth y ≤ a} = Prod.fst '' {p | f p ≤ a} := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, he⟩ := K.depth_attained_unit hd y
      exact ⟨(y,⟨w,hw⟩),he.le.trans hy,rfl⟩
    · rintro ⟨⟨z,w⟩, hz, rfl⟩
      exact (K.depth_le z w.val).trans hz
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hf continuous_const)

/-- Halfspace depth is continuous on the entire ambient space. -/
theorem depth_continuous (hd : 0 < d) : Continuous K.depth := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ho : IsOpen {z | a < K.depth z} := by
      simpa only [compl_ofPred,not_le] using (K.depth_sublevel_closed hd a).isOpen_compl
    exact ho.mem_nhds ha
  · intro a ha
    exact (K.depth_open a).mem_nhds ha

/-- On every segment depth is bounded below by its smaller endpoint value. -/
theorem depth_quasiconcave : QuasiconcaveOn ℝ univ K.depth := by
  refine quasiconcaveOn_iff_min_le.mpr ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  apply le_ciInf
  intro w
  let v := a • x + b • y
  have h : min (w x) (w y) ≤ w v := by
    unfold v
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      _ = (a + b) * min (w x) (w y) := by rw [hab, one_mul]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have aux (u : V) (hu : w u ≤ w v) : K.depth u ≤ K.uniform.real (K.cap v w) := by
    apply (K.depth_le u w).trans
    refine measureReal_mono ?_
    intro z hz
    change w (z.val-u) ≤ 0 at hz
    change w (z.val-v) ≤ 0
    rw [map_sub,sub_nonpos] at hz ⊢
    exact hz.trans hu
  rcases min_le_iff.mp h with hx|hy
  · exact (min_le_left _ _).trans (aux x hx)
  · exact (min_le_right _ _).trans (aux y hy)

/-- Depth is strictly positive at every interior point. -/
theorem depth_pos_of_interior (hd : 0 < d) {y : V} (hy : y ∈ interior K.K) :
    0 < K.depth y := by
  obtain ⟨w, _, he⟩ := K.depth_attained_unit hd y
  rw [← he, K.uniform_real]
  apply div_pos _ K.volume_pos
  have hs : Subtype.val '' K.cap y w = K.K ∩ {z | w (z-y) ≤ 0} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,h,rfl⟩
  rw [hs]
  exact ENNReal.toReal_pos (K.cap_volume_pos_of_interior hy w).ne'
    (measure_ne_top_of_subset inter_subset_left K.compact.measure_ne_top)

/-- In positive dimension, positive depth characterises interior points. -/
theorem depth_pos_iff_interior (hd : 0 < d) (y : V) :
    0 < K.depth y ↔ y ∈ interior K.K := by
  refine ⟨?_, K.depth_pos_of_interior hd⟩
  have ho : IsOpen {z | 0 < K.depth z} := isOpen_lt continuous_const (K.depth_continuous hd)
  intro hy
  refine interior_maximal ?_ ho hy
  intro z hz
  by_contra hn
  obtain ⟨w,c,hw,hw'⟩ := geometric_hahn_banach_point_closed K.convex K.compact.isClosed hn
  have he : K.cap z w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u hu
    change w (u.val-z) ≤ 0 at hu
    rw [map_sub,sub_nonpos] at hu
    exact (hw.trans (hw' u.val u.property)).not_ge hu
  have hp := lt_of_lt_of_le (show 0 < K.depth z from hz) (K.depth_le z w)
  simp [he] at hp

open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The manuscript's Euclidean minimum, valid in any linear coordinates. -/
theorem depth_euclidean_min (hd : 0 < d) (y : V) (L : V ≃L[ℝ] E) :
    IsLeast ((fun u : E => K.uniform.real {z | 0 ≤ ⟪u,L (z.val-y)⟫}) ''
      Metric.sphere (0 : E) 1) (K.depth y) := by
  constructor
  · obtain ⟨w,hw,hmin⟩ := K.attain hd y
    let u := (InnerProductSpace.toDual ℝ E).symm (-(w.comp L.symm.toContinuousLinearMap))
    have he (x : V) : ⟪u,L x⟫ = -w x := by
      simp [u,InnerProductSpace.toDual_symm_apply]
    have hn : u ≠ 0 := by
      intro h
      apply hw
      ext x
      simpa [h] using (he x).symm
    refine ⟨‖u‖⁻¹ • u, by simp [norm_smul,(norm_pos_iff.mpr hn).ne'], ?_⟩
    have heq : {z : K.K | 0 ≤ ⟪‖u‖⁻¹ • u,L (z.val-y)⟫} = K.cap y w := by
      ext z
      change 0 ≤ ⟪‖u‖⁻¹ • u,L (z.val-y)⟫ ↔ w (z.val-y) ≤ 0
      rw [real_inner_smul_left, he, le_inv_mul_iff₀ (norm_pos_iff.mpr hn),
        mul_zero, neg_nonneg]
    exact (congrArg K.uniform.real heq).trans (le_antisymm hmin (K.depth_le y w))
  · rintro _ ⟨u, _, rfl⟩
    let w := -(((InnerProductSpace.toDual ℝ E) u).comp L.toContinuousLinearMap)
    apply (K.depth_le y w).trans
    refine measureReal_mono ?_
    intro z hz
    change -⟪u,L (z.val-y)⟫ ≤ 0 at hz
    exact neg_nonpos.mp hz

end ConvexMix.Body
