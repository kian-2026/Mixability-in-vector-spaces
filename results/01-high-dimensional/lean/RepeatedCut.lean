import Port435
import RepeatedPartner
import CutLift

/-!
Construct the repeated-anchor laws using a partner sample centered at the
centroid of a positive-volume subbody. The one-anchor case uses the existing
depth and cut theorems directly. Short targets need the stronger volume
guarantee of one half.
-/
open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

variable {d n k : ℕ} {K Q : Body d} {x : K.K} {r : K.K → ℝ}

/-- The no-tilt conclusion of Proposition 2 on subbodies. The bound is on
the sum of marginals, so no random permutation of positions is needed. -/
def CutPartners (K : Body d) : Prop :=
  ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ m : ℕ, 0.995*(n:ℝ) ≤ m → m ≤ n →
  ∀ Q : Body d, Q.K ⊆ K.K → ∃ q : Measure (Row Q.coords m), IsProbabilityMeasure q ∧
    ∀ s, MeasurableSet s → ∑ i, q.real (ev i ⁻¹' s) ≤ (m:ℝ)*1.08*Q.uniform.real s

/-- Existence of a half-volume cut at each short target used for repetitions.
The radius r is usually the norm of the whitened coordinate. -/
def HalfCuts (K : Body d) (r : K.K → ℝ) : Prop :=
  ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ᵐ x ∂K.uniform,
    ∀ k : ℕ, 1 ≤ k → k < n → 0.995*(n:ℝ) ≤ (n:ℝ)-k →
      (k:ℝ)*r x ≤ (2/3)*((n:ℝ)-k) →
      ∃ Q : Body d, Q.K ⊆ K.K ∧ volume.real K.K ≤ 2*volume.real Q.K ∧
        ∀ j, (k:ℝ)*K.coords j x + ((n-k:ℕ):ℝ)*(Q.centroid j-K.centroid j) = 0

theorem CutPartners.lift (partners : K.CutPartners) (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1)
    (hm : 0.995*(n:ℝ) ≤ ((n-k:ℕ):ℝ)) (iQ : Q.K ⊆ K.K)
    {b : ℝ} (hb : 0 ≤ b) (hv : volume.real K.K ≤ b*volume.real Q.K)
    (hc : ∀ j, (k:ℝ)*K.coords j x + ((n-k:ℕ):ℝ)*(Q.centroid j-K.centroid j) = 0) :
    K.PartnerLaw n k x (1.08*b) := by
  obtain ⟨q,hq,hdom⟩ := partners n hn hn' (n-k) hm (Nat.sub_le _ _) Q iQ
  let T : Row Q.coords (n-k) → Fin (n-k) → K.K := fun y i => embed iQ (ev i y)
  have hT : Measurable T := Measurable.of_eval (fun i => (embed_measurable iQ).comp (mev i))
  refine ⟨q.map T,ConvexMix.probability_map hT.aemeasurable,?_,?_⟩
  · have hmeas : MeasurableSet {y : Fin (n-k) → K.K |
        ∀ j, (k:ℝ)*K.coords j x + ∑ i, K.coords j (y i) = 0} := by
      rw [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_eq_fun (measurable_const.add (Finset.measurable_fun_sum _
        (fun i _ => (K.reg j).1.comp (measurable_pi_apply i)))) measurable_const
    rw [ae_map_iff hT.aemeasurable hmeas]
    filter_upwards with y
    intro j
    have he (i : Fin (n-k)) : K.coords j (T y i) =
        Q.coords j (y.val i) + (Q.centroid j-K.centroid j) := by
      simp only [T,coords,embed,ev]
      ring
    simp only [he,Finset.sum_add_distrib,y.property j,zero_add,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact hc j
  · apply Measure.le_iff.mpr
    intro s hs
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) _).mp
    · rw [Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
        Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      have he (i : Fin (n-k)) :
          (((q.map T).map (fun z => z i)) s).toReal = q.real (ev i ⁻¹' (embed iQ ⁻¹' s)) := by
        rw [Measure.map_apply (measurable_pi_apply i) hs,
          Measure.map_apply hT ((measurable_pi_apply i) hs)]
        rfl
      simp_rw [he]
      apply (hdom _ ((embed_measurable iQ) hs)).trans
      apply (mul_le_mul_of_nonneg_left (embed_dom iQ hv s) (by positivity)).trans_eq
      rw [Measure.real_def]
      ring
    · rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem repeated_of_cuts (hd : 9000 ≤ d) (half : K.HalfCuts r)
    (partners : K.CutPartners) : K.RepeatedPartners r := by
  intro n hn hn'
  filter_upwards [half n hn hn',(K.depth_unconditional (m := n-1) hd (by omega)).1]
    with z hz hp
  constructor
  · intro k hk hkn hm hr
    obtain ⟨Q,iQ,hv,hc⟩ := hz k hk hkn hm hr
    exact partners.lift hn hn' (by rwa [Nat.cast_sub hkn.le]) iQ (by norm_num) hv hc
  · obtain ⟨Q,iQ,hc,hv⟩ := K.positive_depth_cut (y := K.reflected (n-1) z) hp
    have hm : 0.995*(n:ℝ) ≤ ((n-1:ℕ):ℝ) := by
      have hn₀ : (9000:ℝ) ≤ n := by exact_mod_cast (show 9000 ≤ n by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      linarith
    apply partners.lift hn hn' hm iQ (inv_pos.mpr hp).le hv
    simp only [hc,Nat.cast_one,one_mul]
    exact K.reflected_eq (by omega) z

end ConvexMix.Body
