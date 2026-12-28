import PriceTilt
import AnchorTailRepeat

/-!
Repeated anchors and dominated average partner laws in Lemma 7.
The partner distributions can be chosen separately at each anchor. No
measurable choice in x or independence of the remaining slots is required.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body

variable {d n k : ℕ} {K : Body d} {x : K.K} {C : ℝ} {r f : K.K → ℝ}

/-- With k copies of x, the remaining n-k positions have the required
sum and an average marginal at most C times the original volume law.
The domination is stated after multiplication by the number of partners. -/
def PartnerLaw (K : Body d) (n k : ℕ) (x : K.K) (C : ℝ) : Prop :=
  ∃ q : Measure (Fin (n-k) → K.K), IsProbabilityMeasure q ∧
    (∀ᵐ y ∂q, ∀ j, (k:ℝ)*K.coords j x + ∑ i, K.coords j (y i) = 0) ∧
    (∑ i, q.map (fun y => y i)) ≤ ENNReal.ofReal (((n-k:ℕ):ℝ)*C) • K.uniform

/-- Two geometric hypotheses, both independent of any choice of price.
For targets at radius at most 2/3 use a half-volume cut. For one anchor
use the reflected depth, without a radius restriction. -/
def RepeatedPartners (K : Body d) (r : K.K → ℝ) : Prop :=
  ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ᵐ x ∂K.uniform,
    (∀ k : ℕ, 1 ≤ k → k < n → 0.995*(n:ℝ) ≤ (n:ℝ)-k →
      (k:ℝ)*r x ≤ (2/3)*((n:ℝ)-k) → K.PartnerLaw n k x (1.08*2)) ∧
    K.PartnerLaw n 1 x (1.08*(K.atRay (n-1) x)⁻¹)

/-- Positive-part normalization uses only centering and the L¹ norm. -/
theorem NormalizedPrice.positive_half (hf : K.NormalizedPrice n f) :
    (∫ z, max (f z) 0 ∂K.uniform) = 1/2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hi : Integrable f K.uniform :=
    hf.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa only [Pi.neg_apply,neg_neg] using
    Price.negative_half hi.neg (by simp only [Pi.neg_apply,integral_neg,hf.2.1,neg_zero])
      (by simpa using hf.2.2.1)

/-- Insert the k equal positions and apply the pointwise price condition. -/
theorem repeated_price (hk : k ≤ n) (hf : K.NormalizedPrice n f)
    (y : Fin (n-k) → K.K)
    (hy : ∀ j, (k:ℝ)*K.coords j x + ∑ i, K.coords j (y i) = 0) :
    (k:ℝ)*max (-f x) 0 ≤ ∑ i, max (f (y i)) 0 := by
  let e := finCongr (show k+(n-k) = n by omega)
  let z := fun i : Fin n => Fin.append (fun _ : Fin k => x) y (e.symm i)
  have he (g : K.K → ℝ) : ∑ i, g (z i) = (k:ℝ)*g x + ∑ i, g (y i) := by
    rw [← e.sum_comp,Fin.sum_univ_add]
    simp [z,Fin.append_left,Fin.append_right]
  have hz : ∀ j, ∑ i, K.coords j (z i) = 0 := fun j => (he (K.coords j)).trans (hy j)
  have hp : 0 < ∑ i, f (z i) := hf.2.2.2.2 ⟨z,hz⟩
  rw [he f] at hp
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero]
  refine max_le ?_ (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hm : ∑ i, f (y i) ≤ ∑ i, max (f (y i)) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
  linarith

theorem PartnerLaw.price (h : K.PartnerLaw n k x C) (hk : k ≤ n) (hC : 0 ≤ C)
    (hf : K.NormalizedPrice n f) :
    (k:ℝ)*max (-f x) 0 ≤ ((n:ℝ)-k)*C/2 := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  obtain ⟨q,hq,hs,hd⟩ := h
  let g (z : K.K) := max (f z) 0
  have hg : Continuous g := hf.1.max continuous_const
  have hi : Integrable g K.uniform :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (i : Fin (n-k)) : Integrable (fun z : Fin (n-k) → K.K => g (z i)) q :=
    (hg.comp (continuous_apply i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' (i : Fin (n-k)) : Integrable g (q.map (fun z => z i)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := integral_mono_measure hd
    (f := g) (Eventually.of_forall (fun z => le_max_right (f z) 0))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_finsetSum_measure (fun i _ => hi' i),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,Nat.cast_sub hk] at hu
  have hh : (∫ z, g z ∂K.uniform) = 1/2 := hf.positive_half
  rw [hh] at hu
  have hsum : Integrable (fun z => ∑ i, g (z i)) q :=
    integrable_finsetSum _ (fun i _ => hm i)
  have hl := integral_mono_ae (integrable_const ((k:ℝ)*max (-f x) 0)) hsum
    (hs.mono fun z hz => repeated_price hk hf z hz)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hm i)] at hl
  have he : ∑ i, (∫ z, g (z i) ∂q) = ∑ i : Fin (n-k), ∫ z, g z ∂q.map (fun y => y i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
  rw [he] at hl
  linarith only [hl,hu]

theorem RepeatedPartners.repeat_bound (h : K.RepeatedPartners r)
    (hd : 9000 ≤ d) (n : ℕ) (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1)
    (f : K.K → ℝ) (hf : K.NormalizedPrice n f) :
    ∀ᵐ x ∂K.uniform, AnchorTail.Repeat n (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹) := by
  filter_upwards [h n hn hn',(K.depth_unconditional (m := n-1) hd (by omega)).1]
    with z hz hp
  constructor
  · intro k hk hkn hm hr
    have he := (hz.1 k hk hkn hm hr).price hkn.le (by norm_num) hf
    linarith only [he]
  · have he := hz.2.price (by omega) (by positivity) hf
    rw [Nat.cast_one,one_mul] at he
    linarith only [he]

theorem RepeatedPartners.bounds (h : K.RepeatedPartners r)
    (hd : 9000 ≤ d) (n : ℕ) (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1)
    (f : K.K → ℝ) (hf : K.NormalizedPrice n f) :
    ∀ᵐ x ∂K.uniform, AnchorTail.Bound d (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹) := by
  filter_upwards [h.repeat_bound hd n hn hn' f hf,
    (K.depth_unconditional (m := n-1) hd (by omega)).1] with z hz hp
  exact hz.bound hd hn hn' (inv_pos.mpr hp).le

end ConvexMix.Body
