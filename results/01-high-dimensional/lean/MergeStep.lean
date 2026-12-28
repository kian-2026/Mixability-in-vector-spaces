import LevelKernel
import BatchMove

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Group

/-- The two input histories, each extended by an array of independent
unit-interval seeds. Neither side's target uses any of these new seeds. -/
abbrev MergeSpace (A H : Type) (m : ℕ) :=
  (A × (Fin m → I)) × (H × (Fin m → I))

variable {A H : Type} [MeasurableSpace A] [MeasurableSpace H]
    {η : Measure A} {P : Measure H} {m : ℕ}

abbrev mergeLaw (η : Measure A) (P : Measure H) (m : ℕ) : Measure (MergeSpace A H m) :=
  (η.prod (seeds m)).prod (P.prod (seeds m))

theorem merge_preserves [IsProbabilityMeasure η] [IsProbabilityMeasure P] :
    MeasurePreserving (fun z : MergeSpace A H m => (z.1.1,z.2.1))
      (mergeLaw η P m) (η.prod P) :=
  measurePreserving_fst.prod measurePreserving_fst

theorem scaled_target {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ‖(m:ℝ)⁻¹ • aim r x‖ ≤ r / m := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < (m:ℝ)⁻¹),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (aim_cap hr x) (by positivity)

end ConvexMix.Group

namespace ConvexMix.Body

open ConvexMix.Group

variable {d m : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {t : Measure K.K} {C : ℝ}

/-- A complete merge operation for any two independent histories.
The sums S and T are unscaled and may use the reserved points.
Each side receives exactly the clipped negative sum of the other side
as its requested total shift. -/
def MergeStep (t : Measure K.K) (m : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, i < 8 → ∃ δ r : ℝ, δ ≤ C*(d:ℝ)^(-(1/8:ℝ)) ∧
    (2*r)^2 ≤ C*Real.log (2*d) * radius d i ^ 2 / (d:ℝ)^2 ∧
    ∀ (A H : Type) [MeasurableSpace A] [MeasurableSpace H]
      [StandardBorelSpace A] [StandardBorelSpace H]
      (η : Measure A) (P : Measure H) [IsProbabilityMeasure η] [IsProbabilityMeasure P]
      (Y : Fin m → A → K.K) (Z : Fin m → H → K.K) (S : A → E) (T : H → E),
      (∀ j, Measurable (Y j)) → iIndepFun Y η → (∀ j, η.map (Y j) = t) →
      (∀ j, Measurable (Z j)) → iIndepFun Z P → (∀ j, P.map (Z j) = t) →
      Measurable S → Measurable T →
      MeasurePreserving (fun w : MergeSpace A H m => (w.1.1,w.2.1))
        (mergeLaw η P m) (η.prod P) ∧
      ∃ (U V : Fin m → MergeSpace A H m → K.K × K.K)
        (Q R : Kernel (MergeSpace A H m) (MergeSpace A H m)),
        IsMarkovKernel Q ∧ IsMarkovKernel R ∧
        (∀ w, Q w = fixedSecond (η.prod (seeds m)) w) ∧
        (∀ w, R w = fixedFirst (P.prod (seeds m)) w) ∧
        (∀ j w, (U j w).1 = Y j w.1.1) ∧ (∀ j w, (V j w).1 = Z j w.2.1) ∧
        Cross (mergeLaw η P m) K.uniform t (K.white L) δ r U
          (fun w => aim (radius d i) (T w.2.1)) Q ∧
        Cross (mergeLaw η P m) K.uniform t (K.white L) δ r V
          (fun w => aim (radius d i) (S w.1.1)) R

theorem mergeStep [IsProbabilityMeasure t] (hm : 0 < m) (hk : K.Kernels L t m C) :
    K.MergeStep L t m C := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  intro i hi
  obtain ⟨δ,r,hδ,hr,W,hW,hL⟩ := hk i hi
  refine ⟨δ,r,hδ,hr,?_⟩
  intro A H mA mH sA sH η P hη hP Y Z S T hy iy ty hz iz tz hs ht
  have hrad : 0 ≤ radius d i := Real.rpow_nonneg (by positivity) _
  obtain ⟨U,V,hu,hv,hc,hd⟩ := bilateral_cross hy iy ty hz iz tz
    (aim_bounded η hs hrad).1 (fun x => scaled_target hm hrad (S x))
    (aim_bounded P ht hrad).1 (fun x => scaled_target hm hrad (T x)) W hL
  obtain ⟨Q,hQ,hq⟩ := fixedSecond_markov (H := H × (Fin m → I)) (η.prod (seeds m))
  obtain ⟨R,hR,hr'⟩ := fixedFirst_markov (A := A × (Fin m → I)) (P.prod (seeds m))
  refine ⟨merge_preserves,U,V,Q,R,hQ,hR,hq,hr',hu,hv,?_,?_⟩
  · rw [funext hq]
    exact hc
  · rw [funext hr']
    exact hd

end ConvexMix.Body
