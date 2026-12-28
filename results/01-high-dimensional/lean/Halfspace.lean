import CutLift
import Minimize
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace Body
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)
local notation "D" => ((Fin d → ℝ) →L[ℝ] ℝ)

def cap (K : Body d) (y : V) (w : D) : Set K.K := {z | w (z.val-y) ≤ 0}

def depth (K : Body d) (y : V) : ℝ := ⨅ w : D, K.uniform.real (K.cap y w)

theorem cap_lower (K : Body d) (y : V) :
    BddBelow (range (fun w : D => K.uniform.real (K.cap y w))) :=
  ⟨0, by rintro _ ⟨w,rfl⟩; exact measureReal_nonneg⟩

theorem depth_le (K : Body d) (y : V) (w : D) :
    K.depth y ≤ K.uniform.real (K.cap y w) := ciInf_le (cap_lower K y) w

/-- The depth at an arbitrary point is upper semicontinuous. Compactness
of K and outer regularity suffice, even without a density assumption. -/
theorem depth_open (K : Body d) (a : ℝ) : IsOpen {y | K.depth y < a} := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨w,hw⟩ := (ciInf_lt_iff (K.cap_lower y)).mp hy
  have hh : K.uniform (K.cap y w) < ENNReal.ofReal a :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hw
  rw [(K.cap y w).measure_eq_iInf_isOpen K.uniform] at hh
  simp only [iInf_lt_iff] at hh
  obtain ⟨U,hs,hu,hu'⟩ := hh
  let D₀ := {p : V × K.K | p.2 ∉ U ∧ w (p.2.val-p.1) ≤ 0}
  have hcl : IsClosed D₀ := by
    apply IsClosed.inter (hu.isClosed_compl.preimage continuous_snd)
    exact isClosed_le (w.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)) continuous_const
  refine ⟨(Prod.fst '' D₀)ᶜ,?_,(isClosedMap_fst_of_compactSpace _ hcl).isOpen_compl,?_⟩
  · intro v hv
    have hsub : K.cap v w ⊆ U := by
      intro z hz
      by_contra hn
      exact hv ⟨(v,z),⟨hn,hz⟩,rfl⟩
    exact lt_of_le_of_lt ((K.depth_le v w).trans (measureReal_mono hsub))
      ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu')
  · rintro ⟨⟨_,z⟩,⟨hz,hz'⟩,rfl⟩
    exact hz (hs hz')

theorem measurable_depth (K : Body d) : Measurable K.depth :=
  measurable_of_Iio fun a => (K.depth_open a).measurableSet

theorem cut_input (K : Body d) {y : V} (hy : 0 < K.depth y) (w : D) :
    volume.real K.K ≤ (K.depth y)⁻¹ * volume.real (K.K ∩ {z | w (z-y) ≤ 0}) := by
  have he : Subtype.val '' K.cap y w = K.K ∩ {z | w (z-y) ≤ 0} := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · rintro ⟨h,h'⟩
      exact ⟨⟨z,h⟩,h',rfl⟩
  have h := K.depth_le y w
  rw [uniform_real,he,le_div_iff₀ K.volume_pos] at h
  exact (le_inv_mul_iff₀ hy).mpr h

theorem minimizing_cut (K : Body d) {y : V} (hy : 0 < K.depth y) :
    ∃ v : D, ∀ w : D, K.cost y 1 v ≤ K.cost y 1 w := by
  apply min_cost
  intro w
  have h := K.volume_pos.trans_le (K.cut_input hy w)
  by_contra hn
  have hh := nonpos_iff_eq_zero.mp (not_lt.mp hn)
  rw [Measure.real_def,hh,ENNReal.toReal_zero,mul_zero] at h
  exact (lt_irrefl _ h)

theorem null_kink (y : V) (w : D) : ∀ᵐ z ∂volume, w (z-y) ≠ 1 := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [ae_iff]
    simpa using plane_null y hw 1

/-- The point at which the remaining m partners must be centered. -/
def reflected (K : Body d) (m : ℕ) (x : K.K) : V :=
  K.centroid - (m:ℝ)⁻¹ • (x.val-K.centroid)

theorem reflected_continuous (K : Body d) (m : ℕ) : Continuous (K.reflected m) :=
  by unfold reflected; fun_prop

theorem reflected_eq (K : Body d) {m : ℕ} (hm : 0 < m) (x : K.K) (j : Fin d) :
    K.coords j x + (m:ℝ)*(K.reflected m x j - K.centroid j) = 0 := by
  simp only [coords, reflected, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem depth_segment (K : Body d) {m : ℕ} (hd : 0 < d) (hm : d ≤ m) (x : K.K) :
    min (K.depth K.centroid) (K.depth (K.reflected d x)) ≤ K.depth (K.reflected m x) := by
  apply le_ciInf
  intro w
  by_cases h : 0 ≤ w (x.val-K.centroid)
  · apply (min_le_right _ _).trans
    apply (K.depth_le _ w).trans
    refine measureReal_mono ?_
    intro z hz
    change w (z.val-K.reflected d x) ≤ 0 at hz
    change w (z.val-K.reflected m x) ≤ 0
    have hi : (m:ℝ)⁻¹ ≤ (d:ℝ)⁻¹ := (inv_le_inv₀ (Nat.cast_pos.mpr (show 0 < m by omega)) (by positivity)).mpr (by exact_mod_cast hm)
    rw [reflected,sub_sub_eq_add_sub,map_sub,map_add,map_smul,smul_eq_mul] at hz ⊢
    linarith [mul_le_mul_of_nonneg_right hi h]
  · apply (min_le_left _ _).trans
    apply (K.depth_le _ w).trans
    refine measureReal_mono ?_
    intro z hz
    change w (z.val-K.centroid) ≤ 0 at hz
    change w (z.val-K.reflected m x) ≤ 0
    rw [reflected,sub_sub_eq_add_sub,map_sub,map_add,map_smul,smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m))
      (le_of_not_ge h),map_sub w z.val K.centroid]
end Body
end ConvexMix
