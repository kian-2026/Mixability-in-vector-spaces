import SteinRotation

/-!
# From the Hamilton–Jacobi dual formula to a dynamic upper bound

A bounded test potential is evaluated along the product interpolation.
The derivative of its expectation is computed locally in open time.
Bounded convergence gives continuity at both endpoints.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

structure Potential (d : ℕ) where
  φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  dx : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ
  cont : ContinuousOn (Function.uncurry φ) (Icc (0:ℝ) 1 ×ˢ univ)
  dt_cont : ∀ t ∈ Ioo (0:ℝ) 1, Continuous (dt t)
  testφ : ∀ t ∈ Ioo (0:ℝ) 1, BoundedTest (φ t)
  test : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, BoundedTest (dx t i)
  bounded : ∃ B : ℝ, 0 ≤ B ∧ (∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖φ t x‖ ≤ B) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, ‖dt t x‖ ≤ B ∧ ∀ i, ‖dx t i x‖ ≤ B
  subsolution : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, dt t x + (∑ i, (dx t i x)^2)/4 ≤ 0
  along : ∀ t ∈ Ioo (0:ℝ) 1, ∀ (u : ℝ → EuclideanSpace ℝ (Fin d)) w,
    HasDerivAt u w t → HasDerivAt (fun s => φ s (u s))
      (dt t (u t) + ∑ i, ⟪w,axis i⟫ * dx t i (u t)) t

def SmoothDual : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ ν : Measure (EuclideanSpace ℝ (Fin d)),
    IsProbabilityMeasure μ → IsProbabilityMeasure ν → MemLp id 2 μ → MemLp id 2 ν →
    ∀ A : ℝ, (∀ F : Potential d, (∫ x, F.φ 1 x ∂ν) - (∫ x, F.φ 0 x ∂μ) ≤ A) →
      transportSq μ ν ≤ (↑A : EReal)

variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def pathTest (F : Potential d) (t : ℝ) (p : E × E) := F.φ t (path t p)

def pathDerivative (F : Potential d) (t : ℝ) (p : E × E) :=
  F.dt t (path t p) + ∑ i, ⟪tangent t p,axis i⟫ * F.dx t i (path t p)

theorem pathTest_cont (F : Potential d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (pathTest F t) := by
  have h : Continuous (path (d := d) t) := by unfold path; fun_prop
  exact F.cont.comp_continuous (continuous_const.prodMk h) (fun _ => ⟨ht,mem_univ _⟩)

theorem pathTest_mean_cont (F : Potential d) :
    ContinuousOn (fun t => ∫ p, pathTest F t p ∂μ.prod ν) (Icc (0:ℝ) 1) := by
  obtain ⟨B,_,hB,_⟩ := F.bounded
  apply continuousOn_of_dominated (bound := fun _ => B)
    (fun t ht => (pathTest_cont F ht).aestronglyMeasurable)
    (fun t ht => Eventually.of_forall fun p => hB t ht (path t p))
    (integrable_const _)
  filter_upwards with p
  have h : Continuous (fun t => (t,path t p)) := by unfold path scale; fun_prop
  exact F.cont.comp h.continuousOn (fun t ht => ⟨ht,mem_univ _⟩)

theorem pathDerivative_cont (F : Potential d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Continuous (pathDerivative F t) := by
  have h : Continuous (path (d := d) t) := by unfold path; fun_prop
  have h' : Continuous (tangent (d := d) t) := by unfold tangent; fun_prop
  apply ((F.dt_cont t ht).comp h).add
  exact continuous_finsetSum _ fun i _ => (h'.inner continuous_const).mul
    ((F.test t ht i).1.continuous.comp h)

theorem pathDerivative_norm (F : Potential d) {t : ℝ}
    {B M : ℝ} (hb : ∀ x, ‖F.dt t x‖ ≤ B ∧ ∀ i, ‖F.dx t i x‖ ≤ B)
    (hM : ‖t / scale t‖ ≤ M) (p : E × E) :
    ‖pathDerivative F t p‖ ≤ B + ∑ _i : Fin d, (‖p.2‖ + M * ‖p.1‖) * B := by
  have htan : ‖tangent t p‖ ≤ ‖p.2‖ + M * ‖p.1‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  apply (norm_add_le _ _).trans
  apply add_le_add (hb _).1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,Real.norm_eq_abs (⟪_,_⟫)]
  have hu : ‖axis i‖ = 1 := by simp [axis]
  have hh := abs_real_inner_le_norm (tangent t p) (axis i)
  rw [hu,mul_one] at hh
  exact mul_le_mul (hh.trans htan) ((hb _).2 i) (norm_nonneg _)
    ((norm_nonneg _).trans htan)

theorem pathTest_deriv (hm : MemLp id 2 μ) (hn : MemLp id 2 ν)
    (F : Potential d) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ p, pathTest F s p ∂μ.prod ν)
      (∫ p, pathDerivative F t p ∂μ.prod ν) t := by
  obtain ⟨B,_,hφ,hb⟩ := F.bounded
  let M := ‖t / scale t‖ + 1
  have hc : ContinuousAt (fun r => ‖r / scale r‖) t :=
    (continuousAt_id.div (show ContinuousAt scale t by unfold scale; fun_prop)
      (scale_pos ht).ne').norm
  have hloc : ∀ᶠ r in 𝓝 t, ‖r / scale r‖ < M :=
    hc.eventually_lt continuousAt_const (lt_add_one _)
  let S := Ioo (0:ℝ) 1 ∩ {r | ‖r / scale r‖ < M}
  have hS : S ∈ 𝓝 t := inter_mem (isOpen_Ioo.mem_nhds ht) hloc
  have hi : Integrable (fun p : E × E => B + ∑ _i : Fin d, (‖p.2‖ + M * ‖p.1‖) * B)
      (μ.prod ν) := by
    have h1 : Integrable (fun p => ‖p.1‖) (μ.prod ν) :=
      ((hm.integrable (by norm_num)).norm.comp_fst ν)
    have h2 : Integrable (fun p => ‖p.2‖) (μ.prod ν) :=
      ((hn.integrable (by norm_num)).norm.comp_snd μ)
    exact (integrable_const _).add (integrable_finsetSum _ fun _ _ =>
      (h2.add (h1.const_mul M)).mul_const B)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := pathTest F) (F' := pathDerivative F) hS ?_ ?_
    (pathDerivative_cont F ht).aestronglyMeasurable ?_ hi ?_).2
  · filter_upwards [hS] with r hr
    exact (pathTest_cont F (Ioo_subset_Icc_self hr.1)).aestronglyMeasurable
  · exact Integrable.of_bound (pathTest_cont F (Ioo_subset_Icc_self ht)).aestronglyMeasurable B
      (Eventually.of_forall fun p => hφ t (Ioo_subset_Icc_self ht) (path t p))
  · filter_upwards with p
    exact fun r hr => pathDerivative_norm F (hb r hr.1) (le_of_lt hr.2) p
  · filter_upwards with p
    exact fun r hr => F.along r hr.1 (fun s => path s p) _ (tangent_spec hr.1 p)

theorem pathDerivative_estimate (hm : MemLp id 2 μ) (hn : MemLp id 2 ν)
    (F : Potential d) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1)
    (v : Fin d → E × E → ℝ) (hv : ∀ i, MemLp (v i) 2 (μ.prod ν))
    (hmatch : ∀ i,
      (∫ p, ⟪tangent t p,axis i⟫ * F.dx t i (path t p) ∂μ.prod ν) =
        ∫ p, v i p * F.dx t i (path t p) ∂μ.prod ν) :
    (∫ p, pathDerivative F t p ∂μ.prod ν) ≤ ∑ i, ∫ p, (v i p)^2 ∂μ.prod ν := by
  obtain ⟨B,_,_,hb⟩ := F.bounded
  have hpath : Continuous (path (d := d) t) := by unfold path; fun_prop
  have htime : Integrable (fun p => F.dt t (path t p)) (μ.prod ν) :=
    Integrable.of_bound ((F.dt_cont t ht).comp hpath).aestronglyMeasurable B
      (Eventually.of_forall fun p => (hb t ht _).1)
  have hs : Integrable (tangent t) (μ.prod ν) :=
    ((hn.integrable (by norm_num)).comp_snd μ).sub
      (((hm.integrable (by norm_num)).comp_fst ν).smul (t / scale t))
  have hmul (i : Fin d) (g : E × E → ℝ) (hg : Integrable g (μ.prod ν)) :
      Integrable (fun p => g p * F.dx t i (path t p)) (μ.prod ν) :=
    hg.mul_bdd ((F.test t ht i).1.continuous.comp hpath).aestronglyMeasurable
      (Eventually.of_forall fun p => (hb t ht _).2 i)
  have hleft (i : Fin d) := hmul i _ (hs.inner_const (𝕜 := ℝ) (axis i))
  have hright (i : Fin d) := hmul i _ ((hv i).integrable (by norm_num))
  have hsq (i : Fin d) := (memLp_two_iff_integrable_sq (hv i).aestronglyMeasurable).mp (hv i)
  unfold pathDerivative
  rw [integral_add htime (integrable_finsetSum _ fun i _ => hleft i),
    integral_finsetSum _ (fun i _ => hleft i)]
  simp_rw [hmatch]
  rw [← integral_finsetSum _ (fun i _ => hright i),
    ← integral_add htime (integrable_finsetSum _ fun i _ => hright i),
    ← integral_finsetSum _ (fun i _ => hsq i)]
  apply integral_mono (htime.add (integrable_finsetSum _ fun i _ => hright i))
    (integrable_finsetSum _ fun i _ => hsq i)
  intro p
  have hy : (∑ i, v i p * F.dx t i (path t p)) ≤
      ∑ i, ((v i p)^2 + (F.dx t i (path t p))^2/4) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (v i p - F.dx t i (path t p)/2)]
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hy
  simp only [Pi.add_apply]
  linarith [F.subsolution t ht (path t p)]

theorem dynamic_of_dual (hs : SmoothDual) : DynamicBound := by
  intro d hd μ ν hμ hν hm hn v hv hmatch
  rw [intervalIntegral.integral_const,sub_zero,one_smul]
  apply hs d hd μ ν hμ hν hm hn
  intro F
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (pathTest_mean_cont (μ := μ) (ν := ν) F) (pathTest_deriv hm hn F)
  have h0 (p) : pathTest F 0 p = F.φ 0 p.1 := by rw [pathTest,(endpoints p).1]
  have h1 (p) : pathTest F 1 p = F.φ 1 p.2 := by rw [pathTest,(endpoints p).2]
  simp only [h0,h1,integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,sub_zero,
    div_one] at he
  rw [← he]
  exact pathDerivative_estimate hm hn F t ht v hv (fun i => hmatch i _ (F.test t ht i) t ht)

theorem gaussian_from_dual (hs : SmoothDual) : GaussianEstimate :=
  gaussian_from_action (dynamic_of_dual hs)

end ConvexMix.Stein
