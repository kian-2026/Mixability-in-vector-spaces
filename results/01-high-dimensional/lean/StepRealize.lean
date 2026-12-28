import StepCorrection
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule

/-!
# From a schedule certificate to a measurable correction

The third parameter pair admissible in the schedule follows by loosening
both bounds for the median construction. Every legal step gives a kernel
which also acts on failed histories without altering their fresh inputs.
-/

private theorem smaller {a k : ℝ} (hk : Kernel a k) :
    ∃ α κ : ℝ, (α = 1.482 ∧ κ = 1.482 ∨ α = 6.3 ∧ κ = 1.04) ∧
       0 ≤ α ∧ α ≤ a ∧ 0 ≤ κ ∧ κ ≤ k := by
  rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨1.482,1.482,by norm_num⟩
  · exact ⟨6.3,1.04,by norm_num⟩
  · exact ⟨1.482,1.482,by norm_num⟩


section Shift

variable {d : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {P b r c a k s z : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The active-branch estimates include both density norms, not only
the resulting marginal band. -/
theorem step_shift (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hb : 0 < b) (hk : Kernel a k) (hs : 0 ≤ s) (haz : a*s ≤ z) (hz : z ≤ 1) :
    ∃ R : ProbabilityTheory.Kernel (E × K.K) K.K, IsMarkovKernel R ∧
      (∀ v : E, b < ‖v‖ → ∀ x, R (v,x) = Measure.dirac x) ∧
      ∀ v : E, ‖v‖ ≤ b →
        (∫ p, K.white L p.2-K.white L p.1 ∂joint K.uniform R v) = (s/b) • v ∧
        (∫ p, ‖K.white L p.2-K.white L p.1‖^2 ∂joint K.uniform R v) ≤
          coef P k z * ‖(s/b) • v‖^2 ∧
        ∃ g : K.K → ℝ, Measurable g ∧ (∫ x, g x ∂K.uniform) = 0 ∧
          (∀ᵐ x ∂K.uniform, |g x| ≤ fee b (a*s) v) ∧
          (∫ x, g x ^ 2 ∂K.uniform) ≤ (k*‖(s/b) • v‖)^2 ∧
          (joint K.uniform R v).snd =
            K.uniform.withDensity (fun x => ENNReal.ofReal (1+g x)) := by
  classical
  obtain ⟨α,κ,hpair,hα,ha,hκ,hk'⟩ := smaller hk
  obtain ⟨T,hT,hdisp⟩ := K.lemma6_shift L hd hi hp hP hpair hz
  let w := fun v : E => if ‖v‖ ≤ b then (s/b) • v else 0
  have hw : Measurable w :=
    Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
      (show Measurable (fun v : E => (s/b) • v) by fun_prop) measurable_const
  have hαs : α*s ≤ z := (mul_le_mul_of_nonneg_right ha hs).trans haz
  have hadm (v : E) : α*‖w v‖ ≤ z := by
    apply le_trans _ hαs
    apply mul_le_mul_of_nonneg_left _ hα
    unfold w
    split
    · rename_i hv
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hb.le),div_mul_eq_mul_div]
      exact (div_le_iff₀ hb).mpr (mul_le_mul_of_nonneg_left hv hs)
    · rwa [norm_zero]
  let W := fun v => (⟨w v,hadm v⟩ : {u : E // α*‖u‖ ≤ z})
  have hW : Measurable W := hw.subtype_mk
  let S := {p : E × K.K | ‖p.1‖ ≤ b}
  have hS : MeasurableSet S := measurableSet_le measurable_fst.norm measurable_const
  let U := T.comap (fun p : E × K.K => (W p.1,p.2)) ((hW.comp measurable_fst).prodMk measurable_snd)
  let R := ProbabilityTheory.Kernel.piecewise hS U
    (ProbabilityTheory.Kernel.deterministic Prod.snd measurable_snd)
  have hR : IsMarkovKernel R := by unfold R U; infer_instance
  refine ⟨R,hR,?_,?_⟩
  · intro v hv x
    have hx : (v,x) ∉ S := not_le.mpr hv
    unfold R
    rw [ProbabilityTheory.Kernel.piecewise_apply,ite_eq_right hx,
      ProbabilityTheory.Kernel.deterministic_apply]
  intro v hv
  have he : R.comap (Prod.mk v) measurable_prodMk_left =
      T.comap (Prod.mk (W v)) measurable_prodMk_left := by
    apply ProbabilityTheory.Kernel.ext
    intro x
    have hx : (v,x) ∈ S := hv
    unfold R
    rw [ProbabilityTheory.Kernel.comap_apply,ProbabilityTheory.Kernel.piecewise_apply,
      ite_eq_left hx]
    rfl
  rw [joint_law,he]
  obtain ⟨_,_,hm,ht,g,hg,hg0,hginf,hg₂,hgν⟩ := hdisp (W v)
  have hwv : (W v).val = (s/b) • v := ite_eq_left hv
  rw [hwv] at hm ht hginf hg₂
  refine ⟨hm,?_,g,hg,hg0,?_,?_,hgν⟩
  · have hnorm (p : K.K × K.K) :
        ‖K.white L p.1-K.white L p.2‖ = ‖K.white L p.2-K.white L p.1‖ := norm_sub_rev _ _
    simp_rw [hnorm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ hk' _) (by positivity)) (sq_nonneg _))
      (sq_nonneg _))
  · filter_upwards [hginf] with x hx
    apply hx.trans
    rw [fee,ite_eq_left hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs hb.le)]
    exact (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ s/b * ‖v‖)).trans_eq
      (by ring)
  · exact hg₂.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk' (norm_nonneg _)) _)

/-- Each certified scalar step is realised by a kernel on the full
residual space. Both branches use the original input marginal. -/
theorem Step.correction (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P) (st : Step P r b c) :
    Nonempty (Correction K.uniform (K.white L) r b c) := by
  have hfee := st.coefficient
  obtain ⟨hr,hrb,a,k,s,z,hk,hs,haz,hz,rfl,hrad⟩ := st
  have hb := hr.trans_le hrb
  obtain ⟨R,hR,hold,hgood⟩ := step_shift K L hd hi hp hP hb hk hs haz hz
  let _ : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  let Δ := fun p : K.K × K.K => K.white L p.2-K.white L p.1
  have hY : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hΔ : Continuous Δ := (hY.comp continuous_snd).sub (hY.comp continuous_fst)
  have hInt (v : E) {T : Type} [NormedAddCommGroup T] {f : K.K × K.K → T}
      (hc : Continuous f) : Integrable f (joint K.uniform R v) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcontract (v : E) (hv : ‖v‖ ≤ b) :
      (∫ p, ‖v-Δ p‖^2/r^2 ∂joint K.uniform R v) ≤ ‖v‖^2/b^2 :=
    active hr hb hrad (hInt v hΔ) (hInt v (hΔ.norm.pow 2)) (hgood v hv).1 (hgood v hv).2.1
  refine ⟨⟨R,hR,hold,?_,?_,hcontract⟩⟩
  · intro v
    by_cases hv : ‖v‖ ≤ b
    · obtain ⟨g,_,_,hg,_,he⟩ := (hgood v hv).2.2
      have hf := fee_bounds hb hfee.1 v
      exact band_of_increment hf.1 (hf.2.1.trans hfee.2) hg he
    · have e : (K.uniform.map (fun x => (x,x))).snd = K.uniform :=
        (Measure.snd_map_prodMk (μ := K.uniform) measurable_id measurable_id).trans Measure.map_id
      rw [joint_id (hold v (not_le.mp hv)),e,fee,ite_eq_right hv]
      intro S _
      simp
  · intro v
    have hvΔ : Continuous (fun p => v-Δ p) := continuous_const.sub hΔ
    have hi' := hInt v ((charge_continuous r).comp hvΔ)
    by_cases hv : ‖v‖ ≤ b
    · rw [charge_in hb hv]
      refine le_trans ?_ (hcontract v hv)
      exact integral_mono hi' (hInt v ((hvΔ.norm.pow 2).div_const _))
        (fun _ => min_le_right _ _)
    · rw [charge_out hb (not_le.mp hv)]
      have hm := integral_mono hi' (integrable_const (1:ℝ))
        (fun _ => charge_le r _)
      rw [integral_const,probReal_univ,one_smul] at hm
      exact hm

end Shift
end ConvexMix.Schedule

