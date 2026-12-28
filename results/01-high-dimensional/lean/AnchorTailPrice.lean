import AnchorTail

/-!
Lemma 7. We can reuse the dyadic second-moment estimate from Depth on
the extreme caps. On that exceptional set H ≤ H²/d¹⁴. The resulting
integrated penalty is at most 8.64/d¹³. This avoids a new layer decomposition.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.AnchorTail

variable {d m n : ℕ} {P : ℝ} {X : Type*} [MeasurableSpace X]

def Concentrated (μ : Measure X) (r : X → ℝ) (d : ℕ) (P : ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v →
    μ.real {x | Real.sqrt d + v < r x} ≤ 30*Real.exp (-(1.8*v/Real.sqrt P))

def Bound (d : ℕ) (r g H : ℝ) : Prop :=
  (r ≤ 1.5*Real.sqrt d → g ≤ 2.52*Real.sqrt d) ∧
  (r ≤ 2*Real.sqrt d → g ≤ 4*Real.sqrt d) ∧
  (r ≤ 2*(d:ℝ)/3 → g ≤ 2.16*d) ∧
  (2*(d:ℝ)/3 < r → g ≤ 1.08*d*H)

/-- All geometry entering the exceptional-depth term is proved for every
body in these dimensions, without any analytic input on the radius. -/
theorem high_penalty (K : Body d) (hd : 9000 ≤ d) (hm : d ≤ m) :
    ∃ G : K.K → ℝ, Integrable G K.uniform ∧
      (∫ x, G x ∂K.uniform) ≤ 0.000000001 ∧
      ∀ x, 0 ≤ G x ∧ 1.08*d*(K.atRay m x)⁻¹ ≤ 1.08*(d:ℝ)^15 + G x := by
  have hd' : (9000:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  let H (x : K.K) := (K.atRay m x)⁻¹
  obtain ⟨hrare,L,hcap,_⟩ := K.ray_input hd (BM.all_volumes d)
  have h0 : (1/128:ℝ)^2 ≤ K.depth K.centroid :=
    Body.bulk hcap (by simp)
  have hs : ∀ᵐ x ∂K.uniform, H x ≤ max (((1/128:ℝ)^2)⁻¹) (K.atRay d x)⁻¹ := by
    filter_upwards [(K.depth_unconditional hd hm).1,
      (K.depth_unconditional hd le_rfl).1] with x hi hp
    have he : min ((1/128:ℝ)^2) (K.atRay d x) ≤ K.atRay m x :=
      (min_le_min_right _ h0).trans (K.depth_segment (by omega) hm x)
    rcases min_le_iff.mp he with h|h
    · exact le_max_of_le_left ((inv_le_inv₀ hi (by positivity)).mpr h)
    · exact le_max_of_le_right ((inv_le_inv₀ hi hp).mpr h)
  have hh : Measurable H :=
    (K.measurable_depth.comp (K.reflected_continuous m).measurable).inv
  obtain ⟨S,hS,hinc,hint,hcost⟩ := depth_high_part hd hh hs hrare
  let Z := S.indicator (fun x => H x ^ 2)
  let c := 1.08/(d:ℝ)^13
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨fun x => c * Z x,(hint.integrable_indicator hS).const_mul c,?_,?_⟩
  · rw [integral_const_mul]
    unfold Z
    rw [integral_indicator hS]
    apply (mul_le_mul_of_nonneg_left hcost hc).trans
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) hd' 13]
  · intro x
    have hn : 0 ≤ c * Z x := mul_nonneg hc (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
    refine ⟨hn,?_⟩
    change 1.08*d*H x ≤ 1.08*(d:ℝ)^15 + c * Z x
    by_cases ht : H x ≤ (d:ℝ)^14
    · linarith [mul_le_mul_of_nonneg_left ht hd₀.le]
    have hv : ((1/128:ℝ)^2)⁻¹ < H x := by
      linarith [pow_le_pow_left₀ (by norm_num) hd' 14]
    have he : Z x = H x^2 := Set.indicator_of_mem (hinc x hv (le_of_not_ge ht)) _
    rw [he]
    have hx : 0 < H x := lt_trans (by positivity) hv
    have ht' := mul_le_mul_of_nonneg_right (le_of_not_ge ht) hx.le
    apply le_add_of_nonneg_of_le (by positivity)
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [ht']

theorem tails {r : X → ℝ} {μ : Measure X} (h : Range d P) (ht : Concentrated μ r d P) :
    μ.real {x | 1.5*Real.sqrt d < r x} ≤ 30*Real.exp (-exponent d P) ∧
    μ.real {x | 2*Real.sqrt d < r x} ≤ 30*Real.exp (-exponent d P)^2 ∧
    μ.real {x | 2*(d:ℝ)/3 < r x} ≤ 30*Real.exp (-((d:ℝ)/5)) := by
  have hd : (9000:ℝ) ≤ d := by exact_mod_cast h.dim
  have hr := Real.sqrt_nonneg (d:ℝ)
  have hv : Real.sqrt d ≤ (d:ℝ)/90 := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hp : 0 < Real.sqrt P := Real.sqrt_pos.mpr h.consts.1
  have hp' : Real.sqrt P ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [h.consts.2]⟩
  have he : exponent d P = 0.9*Real.sqrt d/Real.sqrt P := by
    rw [exponent,Real.sqrt_div (by positivity),mul_div_assoc]
  rw [he]
  refine ⟨?_,?_,?_⟩
  · convert ht (Real.sqrt d/2) (by positivity) using 3 <;> ring_nf
  · rw [sq,← Real.exp_add]
    convert ht (Real.sqrt d) hr using 3 <;> ring_nf
  · have he' := ht (2*d/3-Real.sqrt d) (by linarith)
    rw [add_sub_cancel] at he'
    refine he'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_le_neg_iff,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) d)]

/- Integrate the four anchor bounds. Only the radial concentration and
the pointwise partner argument are external to this implication. -/
set_option maxHeartbeats 800000 in
theorem truncated_strict (K : Body d) (h : Range d P) (hn : d+1 ≤ n)
    {f r : K.K → ℝ} (hm : Measurable r) (hc : Continuous f)
    (ht : Concentrated K.uniform r d P)
    (hb : ∀ᵐ x ∂K.uniform, Bound d (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹)) :
    (∫ x, max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ∂K.uniform) < 1/20000 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨G,hG,hcG,hg⟩ := high_penalty (m := n-1) K h.dim (by omega)
  let I := {x | 1.5*Real.sqrt d < r x}
  let J := {x | 2*Real.sqrt d < r x}
  let L := {x | 2*(d:ℝ)/3 < r x}
  let A := I.indicator (fun _ => 4*Real.sqrt d)
  let B := J.indicator (fun _ => 2.16*(d:ℝ))
  let C := L.indicator (fun _ => 1.08*(d:ℝ)^15)
  have hI : MeasurableSet I := measurableSet_lt measurable_const hm
  have hJ : MeasurableSet J := measurableSet_lt measurable_const hm
  have hL : MeasurableSet L := measurableSet_lt measurable_const hm
  have hA : Integrable A K.uniform := (integrable_const _).indicator hI
  have hB : Integrable B K.uniform := (integrable_const _).indicator hJ
  have hC : Integrable C K.uniform := (integrable_const _).indicator hL
  let g (x : K.K) := max (max (-f x) 0 - 2.52 * Real.sqrt d) 0
  have hi : Integrable g K.uniform := (show Continuous g by unfold g; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hdom : g ≤ᵐ[K.uniform] A+B+C+G := by
    filter_upwards [hb] with x hx
    have h0 := (hg x).1
    have h1 : 0 ≤ A x := Set.indicator_nonneg (fun _ _ => by positivity) _
    have h2 : 0 ≤ B x := Set.indicator_nonneg (fun _ _ => by positivity) _
    have h3 : 0 ≤ C x := Set.indicator_nonneg (fun _ _ => by positivity) _
    change max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ≤ A x + B x + C x + G x
    refine max_le ?_ (by linarith)
    have hr := Real.sqrt_nonneg (d:ℝ)
    by_cases ha : 1.5*Real.sqrt d < r x
    · have hx₁ : A x = 4*Real.sqrt d := Set.indicator_of_mem (show x ∈ I from ha) _
      by_cases hb' : 2*Real.sqrt d < r x
      · have hx₂ : B x = 2.16*(d:ℝ) := Set.indicator_of_mem (show x ∈ J from hb') _
        by_cases hll : 2*(d:ℝ)/3 < r x
        · have hx₃ : C x = 1.08*(d:ℝ)^15 := Set.indicator_of_mem (show x ∈ L from hll) _
          linarith [hx.2.2.2 hll,(hg x).2]
        · linarith [hx.2.2.1 (le_of_not_gt hll)]
      · linarith [hx.2.1 (le_of_not_gt hb')]
    · linarith [hx.1 (le_of_not_gt ha)]
  have bound := integral_mono_ae hi (((hA.add hB).add hC).add hG) hdom
  rw [integral_add' ((hA.add hB).add hC) hG,integral_add' (hA.add hB) hC,
    integral_add' hA hB] at bound
  apply lt_of_le_of_lt bound
  obtain ⟨h₁,h₂,h₃⟩ := tails h ht
  have hb₁ : (∫ x, A x ∂K.uniform) ≤ 120*small d P := by
    unfold A small
    rw [integral_indicator_const _ hI,smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 4*Real.sqrt d by positivity)).trans_eq
    ring
  have hb₂ : (∫ x, B x ∂K.uniform) ≤ 64.8*(small d P)^2 := by
    unfold B small
    rw [integral_indicator_const _ hJ,smul_eq_mul,mul_pow,Real.sq_sqrt (by positivity)]
    apply (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2.16*(d:ℝ) by positivity)).trans_eq
    ring
  have hb₃ : (∫ x, C x ∂K.uniform) ≤ 32.4*deep d := by
    unfold C deep
    rw [integral_indicator_const _ hL,smul_eq_mul]
    apply (mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 1.08*(d:ℝ)^15 by positivity)).trans_eq
    ring
  have hs := small_le h
  have hs₂ := pow_le_pow_left₀ (by unfold small; positivity) hs 2
  linarith only [hb₁,hb₂,hb₃,hs,hs₂,deep_le h.dim,hcG]

theorem truncated (K : Body d) (h : Range d P) (hn : d+1 ≤ n)
    {f r : K.K → ℝ} (hm : Measurable r) (hc : Continuous f)
    (ht : Concentrated K.uniform r d P)
    (hb : ∀ᵐ x ∂K.uniform, Bound d (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹)) :
    (∫ x, max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ∂K.uniform) ≤ 1/20000 :=
  (truncated_strict K h hn hm hc ht hb).le

end ConvexMix.AnchorTail
