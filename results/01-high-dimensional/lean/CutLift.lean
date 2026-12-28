import Port435
import Partners
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix

namespace Body
variable {d m : ℕ} {K Q : Body d}

def embed (h : Q.K ⊆ K.K) (x : Q.K) : K.K := ⟨x.val,h x.property⟩

theorem embed_measurable (h : Q.K ⊆ K.K) : Measurable (embed h) :=
  measurable_subtype_coe.subtype_mk

theorem volume_pos (K : Body d) : 0 < volume.real K.K :=
  ENNReal.toReal_pos K.pos.ne' K.compact.measure_lt_top.ne

theorem uniform_real (K : Body d) (s : Set K.K) :
    K.uniform.real s = volume.real (Subtype.val '' s) / volume.real K.K := by
  simp only [uniform, Measure.real_def, Measure.smul_apply,smul_eq_mul,
    (MeasurableEmbedding.subtype_coe K.compact.measurableSet).comap_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

theorem embed_dom (h : Q.K ⊆ K.K) {b : ℝ}
    (hv : volume.real K.K ≤ b*volume.real Q.K) (s : Set K.K) :
    Q.uniform.real (embed h ⁻¹' s) ≤ b*K.uniform.real s := by
  rw [uniform_real,uniform_real]
  have hi : Subtype.val '' (embed h ⁻¹' s) ⊆ Subtype.val '' s := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨embed h v,hv,rfl⟩
  have ht : volume (Subtype.val '' s) ≠ ⊤ := (lt_of_le_of_lt
    (measure_mono (show Subtype.val '' s ⊆ K.K from
      image_subset_iff.mpr fun x _ => x.property)) K.compact.measure_lt_top).ne
  apply (div_le_div_of_nonneg_right (measureReal_mono hi ht) Q.volume_pos.le).trans
  rw [← mul_div_assoc, div_le_div_iff₀ Q.volume_pos K.volume_pos]
  linarith [mul_le_mul_of_nonneg_left hv
    (measureReal_nonneg (μ := volume) (s := Subtype.val '' s))]

theorem rowsCompact (K : Body d) (k : ℕ) : CompactSpace (Row K.coords k) := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have h : IsClosed (success K.coords k) := by
    unfold success
    rw [ofPred_forall]
    refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply j).comp (continuous_subtype_val.comp
      (continuous_apply (A := fun _ : Fin k => K.K) i))).sub continuous_const
  exact isCompact_iff_compactSpace.mp h.isCompact

theorem lift_cut {x : K.K} {b : ℝ} (h : Q.K ⊆ K.K)
    (hv : volume.real K.K ≤ b*volume.real Q.K)
    (hy : ∀ j, K.coords j x + (m:ℝ)*(Q.centroid j - K.centroid j) = 0)
    {q : Measure Q.K} (hm : Mix Q.coords m q)
    (hd : ∀ s, MeasurableSet s → q.real s ≤ 2*Q.uniform.real s) :
    AnchorAt K.coords m K.uniform x b := by
  obtain ⟨L,hL,he⟩ := hm
  let f : Row Q.coords m → Row K.coords (m+1) := fun v =>
    ⟨Fin.cons x (fun i => embed h (ev i v)), fun j => by
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      have hj : ∀ i : Fin m, K.coords j (embed h (ev i v)) =
          Q.coords j (v.val i) + (Q.centroid j - K.centroid j) := by
        intro i
        simp only [coords, embed, ev]; ring
      simp only [Fin.cons_succ, hj, Finset.sum_add_distrib, v.property j,
        zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hy j⟩
  have hf : Measurable f := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ i =>
      simp only [Fin.cons_succ]
      exact (embed_measurable h).comp (mev i)
  refine ⟨⟨L.map f,ConvexMix.probability_map hf.aemeasurable⟩,?_,?_⟩
  · intro U hu
    change (L.map f).real _ ≤ _
    rw [Measure.real_def, Measure.map_apply hf ((mev 0) hu.measurableSet)]
    have ha : f ⁻¹' (ev 0 ⁻¹' U) = (fun _ : Row Q.coords m => x) ⁻¹' U := by
      ext y
      simp only [mem_preimage, ev,f,Fin.cons_zero]
    rw [ha]
    by_cases hx : x ∈ U <;> simp [Set.indicator,hx]
  · intro i U hu
    change (L.map f).real _ ≤ _
    have hs := (embed_measurable h) hu.measurableSet
    have ha : f ⁻¹' (ev i.succ ⁻¹' U) = ev i ⁻¹' (embed h ⁻¹' U) := by
      ext y
      simp only [mem_preimage,ev,f,Fin.cons_succ]
    rw [Measure.real_def, Measure.map_apply hf ((mev _) hu.measurableSet),
        ha, ← Measure.map_apply (mev i) hs, he]
    linarith [hd _ hs, embed_dom h hv U, Measure.real_def q (embed h ⁻¹' U)]

theorem anchor_of_blocks {x : K.K} {a b A h : ℝ}
    (hm : 2 ≤ m) (ha : a ≤ 1) (hb : 1 ≤ b) (hA : 0 < A)
    (hd : 0 < d) (hm₁ : d ≤ m) (hm₂ : m ≤ 2*d+1) (hs : rate A d ≤ 1/4)
    (hi : Q.K ⊆ K.K) (hv : volume.real K.K ≤ h*volume.real Q.K)
    (hy : ∀ j, K.coords j x + (m:ℝ)*(Q.centroid j - K.centroid j) = 0)
    (hc : BlockEstimate Q.coords m Q.uniform a b A) :
    AnchorAt K.coords m K.uniform x h := by
  have hp : 0 < rate A d := by unfold rate; positivity
  have cand := restrict_raw (by omega) Q.reg (raw_from_blocks hA hd (by omega) hm₂ hc)
  obtain ⟨q,_,hq,hq'⟩ := common_on_success hm hp hs ha hb Q.center cand
  exact lift_cut hi hv hy hq hq'
end Body
end ConvexMix
