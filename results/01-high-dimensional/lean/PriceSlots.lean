import PriceTilt

/-!
# Local price estimates for predictable slots

The price comparison is made at each history, before integrating over
the common failure event. Histories used by different slots need not be
nested. The ordinary slot is charged just once even on failure.
-/
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Price
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ}

/-- Reverse event domination for the negative part. -/
theorem lower (h : Band μ a b ν) (ha : 0 ≤ a) : ENNReal.ofReal a • μ ≤ ν := by
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [Measure.smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ s)) (measure_ne_top ν s)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  exact (h s hs).1

theorem part_bounds (h : Band μ (1-b) (1+b) ν) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {g : X → ℝ} (hi : Integrable g μ) (hg : ∀ x, 0 ≤ g x)
    (he : (∫ x, g x ∂μ) = 1/2) :
    (1-b)/2 ≤ (∫ x, g x ∂ν) ∧ (∫ x, g x ∂ν) ≤ (1+b)/2 := by
  have hlo : 0 ≤ 1-b := by linarith
  have hhi : 0 ≤ 1+b := by linarith
  have hi' := hi.smul_measure (ENNReal.ofReal_ne_top (r := 1+b))
  have hn := integral_mono_measure (lower h hlo) (Eventually.of_forall hg)
    (hi'.mono_measure (upper h hhi))
  have hp := integral_mono_measure (upper h hhi) (Eventually.of_forall hg) hi'
  rw [integral_smul_measure,ENNReal.toReal_ofReal hlo,smul_eq_mul,he] at hn
  rw [integral_smul_measure,ENNReal.toReal_ofReal hhi,smul_eq_mul,he] at hp
  constructor <;> linarith

/-- An ordinary slot contributes at most b off the failure event and
at most b+1.49/2 on that event, even if one uses its full negative part. -/
theorem ordinary_slot (h : Band μ (1-b) (1+b) ν) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : (∫ x, f x ∂μ) = 0)
    (hf1 : (∫ x, |f x| ∂μ) = 1) :
    (∫ x, f x ∂ν) ≤ b ∧
    (∫ x, f x ∂ν) + 1.49 * (∫ x, max (-f x) 0 ∂ν) ≤ b+1.49/2 := by
  let m := fun x => max (-f x) 0
  have hmi : Integrable m μ := hf.neg.sup (integrable_const _)
  have hme : (∫ x, m x ∂μ) = 1/2 := negative_half hf hf0 hf1
  have hpe : (∫ x, f x + m x ∂μ) = 1/2 := by
    rw [integral_add hf hmi, hf0,hme,zero_add]
  have hm := part_bounds h hb hb' hmi (fun _ => le_max_right _ _) hme
  have hp := part_bounds h hb hb' (g := fun x => f x + m x) (hf.add hmi)
    (fun x => by unfold m; linarith [le_max_left (-f x) 0]) hpe
  have hd := upper h (by linarith)
  rw [integral_add ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hd)
    ((hmi.smul_measure ENNReal.ofReal_ne_top).mono_measure hd)] at hp
  change _ ∧ (∫ x, f x ∂ν) + 1.49 * (∫ x, m x ∂ν) ≤ _
  constructor <;> linarith [hp.2,hm.1,hm.2]

end ConvexMix.Price

namespace ConvexMix.Body
open ConvexMix.Price
variable {d n : ℕ} {K : Body d} {f : K.K → ℝ} {u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Data from each predictable output law. Only the tower identity for
the price, the identity for the clipped negative mean and the slotwise
density bounds are needed. A tilted slot has no correction fee. -/
structure PriceSlots (K : Body d) (f : K.K → ℝ) (u : ℝ) (μ : Measure Ω)
    (Y : Fin n → Ω → K.K) (m : Ω → ℝ) (t : ℕ) (G : ℝ) where
  J : Finset (Fin n)
  count : J.card = 4*t
  a : Fin n → Ω → ℝ
  b : Fin n → Ω → ℝ
  z : Fin n → Ω → ℝ
  ai : ∀ i, Integrable (a i) μ
  bi : ∀ i, Integrable (b i) μ
  zi : ∀ i, Integrable (z i) μ
  total : ∀ᵐ w ∂μ, m w = ∑ i, z i w
  tower : ∀ i, (∫ w, f (Y i w) ∂μ) = ∫ w, a i w ∂μ
  fees : (∑ i, ∫ w, b i w ∂μ) ≤ G
  law : ∀ i, ∀ᵐ w ∂μ, ∃ ρ : Measure K.K, IsProbabilityMeasure ρ ∧
    a i w = (∫ x, f x ∂ρ) ∧
    z i w = (∫ x, min (max (-f x) 0) (2.52*Real.sqrt d) ∂ρ) ∧
    (i ∈ J → b i w = 0 ∧ K.TiltedPrice f u ρ) ∧
    (i ∉ J → 0 ≤ b i w ∧ b i w ≤ 1 ∧ Band K.uniform (1-b i w) (1+b i w) ρ)

variable {Y : Fin n → Ω → K.K} {m : Ω → ℝ} {t : ℕ} {G : ℝ} {E : Set Ω}

theorem PriceSlots.one (S : K.PriceSlots f u μ Y m t G)
    (hf : K.NormalizedPrice n f) (hE : MeasurableSet E) (i : Fin n) :
    (∫ w, f (Y i w) ∂μ) + 1.49 * (∫ w in E, S.z i w ∂μ) ≤
    (∫ w, S.b i w ∂μ) + μ.real E * (1.49/2) +
      (if i ∈ S.J then -1/2 + μ.real E * (1.49*u^2/2) else 0) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hi : Integrable f K.uniform :=
    hf.1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let x : ℝ := if i ∈ S.J then -1/2 else 0
  let y : ℝ := if i ∈ S.J then 1.49*(1+u^2)/2 else 1.49/2
  have hle : (fun w => S.a i w + E.indicator (fun z => 1.49 * S.z i z) w) ≤ᵐ[μ]
      (fun w => S.b i w + x + E.indicator (fun _ => y) w) := by
    filter_upwards [S.law i] with w hw
    obtain ⟨ρ,hρ,ha,hz',hj,hj'⟩ := hw
    have hmi : Integrable (fun x => max (-f x) 0) ρ :=
      (hf.1.neg.max continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hz : S.z i w ≤ ∫ x, max (-f x) 0 ∂ρ := by
      rw [hz']
      exact integral_mono (hmi.inf (integrable_const _)) hmi (fun _ => min_le_left _ _)
    by_cases hj₀ : i ∈ S.J
    · obtain ⟨hb,_,_,_,hp,hn⟩ := hj hj₀
      by_cases hw₀ : w ∈ E
      · simp only [Set.indicator_of_mem hw₀,x,y,ite_eq_left hj₀,hb,ha,hp]
        linarith
      · simp only [Set.indicator_of_notMem hw₀,x,ite_eq_left hj₀,hb,ha,hp,zero_add,le_refl]
    · obtain ⟨h0,h1,hb⟩ := hj' hj₀
      have hh := ordinary_slot hb h0 h1 hi hf.2.1 hf.2.2.1
      by_cases hw₀ : w ∈ E
      · simp only [Set.indicator_of_mem hw₀,x,y,ite_eq_right hj₀,ha,add_zero]
        linarith [hh.2]
      · simp only [Set.indicator_of_notMem hw₀,x,ite_eq_right hj₀,ha,add_zero]
        exact hh.1
  have hzi := ((S.zi i).const_mul (1.49:ℝ)).indicator hE
  have hci := (integrable_const (μ := μ) y).indicator hE
  have hbi : Integrable (fun w => S.b i w + x) μ := (S.bi i).add (integrable_const _)
  have hb := integral_mono_ae (f := fun w => S.a i w + E.indicator (fun z => 1.49 * S.z i z) w)
    (g := fun w => S.b i w + x + E.indicator (fun _ => y) w)
    ((S.ai i).add hzi) (hbi.add hci) hle
  rw [integral_add (S.ai i) hzi, integral_indicator hE, integral_const_mul, integral_add hbi hci,
    integral_add (S.bi i) (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hE,smul_eq_mul] at hb
  rw [S.tower i]
  by_cases h : i ∈ S.J
  · simp only [x,y,ite_eq_left h] at hb ⊢
    linarith
  · simpa only [x,y,ite_eq_right h,add_zero] using hb

theorem PriceSlots.sum (S : K.PriceSlots f u μ Y m t G) (hf : K.NormalizedPrice n f)
    (hE : MeasurableSet E) (hi : ∀ i, Integrable (fun w => f (Y i w)) μ) :
    (∫ w, ∑ i, f (Y i w) ∂μ) + (1.49 * ∫ w in E, m w ∂μ) ≤
      -2*(t:ℝ) + G + μ.real E*1.49*(n+4*(t:ℝ)*u^2)/2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => S.one hf hE i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_mem Finset.univ S.J (fun _ => -1/2 + μ.real E * (1.49*u^2/2)),
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,nsmul_eq_mul,S.count] at he
  rw [integral_finsetSum Finset.univ (f := fun i w => f (Y i w)) (fun i _ => hi i),
    integral_congr_ae (ae_restrict_of_ae S.total),
    integral_finsetSum Finset.univ (f := S.z) (fun i _ => (S.zi i).integrableOn),Finset.mul_sum]
  push_cast at he
  linarith only [he,S.fees]

end ConvexMix.Body
