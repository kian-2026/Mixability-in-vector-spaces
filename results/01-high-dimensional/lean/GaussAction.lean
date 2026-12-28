import GaussDiff
import SpeedWitness

/-! From a weak velocity on any probability space to the sharp length
estimate. No time-measurable choice of velocity is needed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein
open Schedule.Gaussian

variable {d : ℕ} {l : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem moving_action (hl : 2000 ≤ l) (hm : MemLp id 2 μ) (hn : MemLp id 2 ν)
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {p : Ω → E × E} (hρ : MeasurePreserving p ρ (μ.prod ν))
    (F : Potential d) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : SpeedWitness ρ p l s) :
    (∫ q, movingD F l s q ∂μ.prod ν) ≤ (d:ℝ)/l * lengthG l ^ 2 * clockRate l s := by
  obtain ⟨v,hv,hmatch,hcost⟩ := ha
  have ht := clock_inside hl hs
  obtain ⟨B,_,_,hb⟩ := F.bounded
  have hpath : Measurable (fun x => path s (p x)) := by
    exact (show Continuous (path (d := d) s) by unfold path; fun_prop).measurable.comp hρ.measurable
  have htime : Integrable (fun x => F.dt (clock l s) (path s (p x))) ρ :=
    Integrable.of_bound ((F.dt_cont _ ht).measurable.comp hpath).aestronglyMeasurable B
      (Eventually.of_forall fun x => (hb _ ht _).1)
  have htan : Integrable (tangent s) (μ.prod ν) :=
    ((hn.integrable (by norm_num)).comp_snd μ).sub
      (((hm.integrable (by norm_num)).comp_fst ν).smul (s / scale s))
  have hmul (i : Fin d) (g : Ω → ℝ) (hg : Integrable g ρ) :
      Integrable (fun x => g x * F.dx (clock l s) i (path s (p x))) ρ :=
    hg.mul_bdd (((F.test _ ht i).1.continuous.measurable.comp hpath).aestronglyMeasurable)
      (Eventually.of_forall fun _ => (hb _ ht _).2 i)
  have hleft (i : Fin d) := hmul i (fun x => ⟪tangent s (p x),axis i⟫)
    ((show Integrable (tangent s ∘ p) ρ from (integrable_map_measure (by rw [hρ.map_eq]; exact htan.aestronglyMeasurable) hρ.measurable.aemeasurable).mp (by rw [hρ.map_eq]; exact htan)).inner_const (𝕜 := ℝ) (axis i))
  have hright (i : Fin d) := hmul i _ ((hv i).integrable (by norm_num))
  have hsq (i : Fin d) := (hv i).integrable_sq
  have heq (i : Fin d) := hmatch i _ (F.test _ ht i)
  have hr := clock_pos hl s
  apply (mul_le_mul_iff_right₀ hr).mp
  have hrate : clockRate l s * (d/l * lengthG l ^ 2 * clockRate l s) =
      (d:ℝ)/l * (speed l s)^2 := by
    have hh := lengthG_pos hl
    unfold clockRate
    field_simp
  rw [hrate]
  apply le_trans _ hcost
  rw [← hρ.map_eq,integral_map hρ.measurable.aemeasurable
    (movingD_cont hl F hs).aestronglyMeasurable]
  unfold movingD
  rw [integral_add (htime.const_mul _) (integrable_finsetSum _ fun i _ => hleft i),
    integral_finsetSum _ (fun i _ => hleft i)]
  simp_rw [heq]
  rw [← integral_finsetSum _ (fun i _ => hright i),
    ← integral_add (htime.const_mul _) (integrable_finsetSum _ fun i _ => hright i),
    ← integral_const_mul,← integral_finsetSum _ (fun i _ => hsq i)]
  apply integral_mono (((htime.const_mul _).add (integrable_finsetSum _ fun i _ => hright i)).const_mul _)
    (integrable_finsetSum _ fun i _ => hsq i)
  intro x
  let a := clockRate l s
  let b := fun i => F.dx (clock l s) i (path s (p x))
  have hy : (∑ i, a*(v i x * b i)) ≤ ∑ i, ((v i x)^2 + a^2*(b i)^2/4) := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (v i x - a*b i/2)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.sum_div, ← Finset.mul_sum] at hy
  change a*(a*F.dt (clock l s) (path s (p x)) + ∑ i, v i x * b i) ≤ ∑ i, (v i x)^2
  have hsub : F.dt (clock l s) (path s (p x)) + (∑ i, b i^2)/4 ≤ 0 := F.subsolution _ ht _
  linarith only [hy,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hsub]

/-- A single-time existence statement, even with different witness spaces
at each time, suffices for the transport estimate. -/
def SpeedBound (μ ν : Measure E) (l : ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω)
    (p : Ω → E × E), IsProbabilityMeasure ρ ∧ MeasurePreserving p ρ (μ.prod ν) ∧
    SpeedWitness ρ p l s

theorem moving_transport (hd : 2 ≤ d) (hl : 2000 ≤ l)
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) (hv : SpeedBound μ ν l) :
    transportSq μ ν ≤ (↑((d:ℝ)/l * lengthG l ^ 2 : ℝ) : EReal) := by
  apply Kantorovich.static_dual.smooth d hd μ ν inferInstance inferInstance hm hn
  intro F
  let C := (d:ℝ)/l * lengthG l ^ 2
  let M (t : ℝ) := (∫ p, moving F l t p ∂μ.prod ν) - C*clock l t
  let D (t : ℝ) := (∫ p, movingD F l t p ∂μ.prod ν) - C*clockRate l t
  have hc : ContinuousOn M (Icc (0:ℝ) 1) := (moving_mean_cont hl F).sub
    (continuous_const.mul (clock_cont hl)).continuousOn
  have hd' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt M (D t) t :=
    (moving_mean_deriv hl hm hn F t ht).sub ((clock_deriv hl t).hasDerivAt.const_mul C)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope M D zero_lt_one hc hd'
  obtain ⟨Ω,m,ρ,p,hρ,hp,hw⟩ := hv t ht
  have hle : D t ≤ 0 := sub_nonpos.mpr (moving_action hl hm hn hp F ht hw)
  have h0 (p) : moving F l 0 p = F.φ 0 p.1 := by rw [moving,clock_zero,(endpoints p).1]
  have h1 (p) : moving F l 1 p = F.φ 1 p.2 := by rw [moving,clock_one hl,(endpoints p).2]
  simp only [M,h0,h1,integral_fun_fst,integral_fun_snd,probReal_univ,one_smul,clock_zero,
    clock_one hl,mul_one,mul_zero,sub_zero,div_one] at he
  change _ ≤ C
  linarith only [he,hle]

theorem speed_transport59 (hd : 2 ≤ d) (hl : 2000 ≤ l)
    (hm : MemLp id 2 μ) (hn : MemLp id 2 ν) (hv : SpeedBound μ ν l) :
    transportSq μ ν < (↑(0.59^2*(d:ℝ)/l : ℝ) : EReal) := by
  apply lt_of_le_of_lt (moving_transport hd hl hm hn hv)
  apply EReal.coe_lt_coe_iff.mpr
  have h : lengthG l ^ 2 < 0.59 ^ 2 :=
    pow_lt_pow_left₀ (length_bound59 hl) (lengthG_pos hl).le (by norm_num)
  have hp : 0 < (d:ℝ)/l := div_pos (by exact_mod_cast (show 0 < d by omega)) (by linarith)
  exact (mul_lt_mul_of_pos_left h hp).trans_eq (by ring)
end ConvexMix.Stein
