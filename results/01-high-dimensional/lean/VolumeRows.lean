import CompactApprox
import SteinLimit
import ExplicitFinal
import AmbientBalanced

/-! Gaussian coupling, prescribed tilts and the repeated-anchor tail
bound on volume laws. The limiting body requires no Stein assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Group ConvexMix.Schedule ConvexMix.AnchorTail
variable {d D l k n m : ℕ} {P Q F B C : ℝ} (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem volume_transport (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L)) :
    RowTransport (K.uniform.map (K.white L)) :=
  SteinLimit.row_transport K L hd (K.stein_limit L hi)

theorem volume_transports (hd : 2 ≤ d) : WhiteTransport d := by
  intro Q
  obtain ⟨A,hi⟩ := Q.exists_white
  exact ⟨A,hi,Q.volume_transport A hd hi⟩

theorem lemma5_volume (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hl : 2000 ≤ l) :
    ∃ Q : Measure (E × (Fin l → K.K)), IsProbabilityMeasure Q ∧
      Q.fst = stdGaussian E ∧ Q.snd = Measure.pi (fun _ : Fin l => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.2 - Real.sqrt l • z.1‖^2 ∂Q) ≤ 0.59^2*d :=
  K.gaussian_of_transport L (K.volume_transport L hd hi) hl

theorem lemma5_pair (hd : 2 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1) :
    ∃ P : Measure ((Fin l → K.K) × (Fin k → K.K)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => K.uniform) ∧
      P.snd = Measure.pi (fun _ : Fin k => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.1 + rowSum (K.white L) z.2‖^2 ∂P)/4 ≤ 0.35*d :=
  K.couple_white_rows L hi hl hk hdiff (K.volume_transport L hd hi)

attribute [local instance] Glued.mΩ Glued.prob

/-- Proposition 2 in the general tilted case. The input may be any
coupling with the specified first and second displacement moments.
The output records the predictive law of each position and its row. -/
theorem proposition2 (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hn : d+1 ≤ n) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B)
    (hF : 0 ≤ F) (hF' : 1-F ≤ 0.995) (s : RowPlan P D F B C n)
    {σ : Measure K.K} [IsProbabilityMeasure σ] {π : Measure (K.K × K.K)}
    [IsProbabilityMeasure π] (hμ : π.fst = K.uniform) (hσ : π.snd = σ)
    (hz : (∫ z, K.white L z.2 - K.white L z.1 ∂π) = 0)
    (hc : (∫ z, ‖K.white L z.2 - K.white L z.1‖^2 ∂π) ≤ P*Q)
    (hQ : 0 ≤ Q) :
    ∃ G : Glued K σ n ⌊F*n/4⌋₊ s.costs (variance P Q F*n/s.radius^2),
      G.Q.real G.A ≤ 4*variance P Q F*D/B^2 ∧
      (∑ i, ∫ w, (G.slot i).F.bill w ∂G.Q) ≤ 4*C*Real.sqrt (variance P Q F*n)+8 := by
  obtain ⟨V⟩ := seed_of_transport K L (by omega) hi (K.volume_transport L (by omega) hi)
    (m := n) (by omega)
  have ht := Nat.floor_le (show 0 ≤ F*n/4 by positivity)
  have hl i := s.space (l := sizes n i) (j := ⌊F*n/4⌋₊) (by omega) hF'
    (Or.inl ⟨sizes_floor n i,ht⟩)
  obtain ⟨G⟩ := K.glue_rows L V (fun i => K.build_completed L (by omega) hi hp hP s
    (by omega) (V.finite i) (V.second i) hμ hσ hz hc ht (hl i).2)
  have hv : 0 ≤ variance P Q F := by unfold variance; positivity
  obtain ⟨he,hg⟩ := s.four hD (by omega) hB hv (fun i => ⟨_,le_rfl,G.records i⟩)
  exact ⟨G,G.union_bound.trans he,G.cost.trans hg⟩

theorem proposition2_partners (hd : 9000 ≤ d) (hi : Geometry.Iso K.uniform (K.white L))
    (hp : 0 ≤ P) (hP : Poincare K.uniform (K.white L) P)
    (hn : d+1 ≤ n) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B) (hC : 0 ≤ C)
    (hF' : 1-F ≤ 0.995) (s : RowPlan P D F B C n) (cap : PartnerCap D B C)
    (hm : 0.995*(n:ℝ) ≤ m) :
    ∃ q : Measure (Row K.coords m), IsProbabilityMeasure q ∧
    ∀ S, MeasurableSet S → ∑ i, q.real (ev i ⁻¹' S) ≤ (m:ℝ)*1.08*K.uniform.real S := by
  have hn' : (9000:ℝ) ≤ n := by exact_mod_cast (show 9000 ≤ n by omega)
  have hm' : (8000:ℝ) ≤ m := by linarith
  obtain ⟨V⟩ := seed_of_transport K L (by omega) hi (K.volume_transport L (by omega) hi)
    (m := m) (by exact_mod_cast hm')
  obtain ⟨A⟩ := K.untilted_from_seed L hd hi hp hP hF' hn s hm V
  exact A.partners hD (by omega) hB hC cap hm

/-- The only remaining input to the numerical results is the Poincaré
constant on isotropic volume laws in this dimension. -/
def VolumeGap (d : ℕ) (P : ℝ) : Prop :=
  ∀ Q : Body d, ∃ L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
    Geometry.Iso Q.uniform (Q.white L) ∧ Poincare Q.uniform (Q.white L) P

theorem VolumeGap.transport (hd : 2 ≤ d) (h : VolumeGap d P) : TransportInput d P := by
  intro Q
  obtain ⟨A,hi,hp⟩ := h Q
  exact ⟨A,hi,hp,Q.volume_transport A hd hi⟩

theorem VolumeGap.anchors (h : VolumeGap d P) (hd : 9000 ≤ d)
    (hP : 0 < P) (hD : 0 < D) (hDd : D ≤ d) (hB : 0 < B) (hC : 0 ≤ C)
    (hF' : 1-F ≤ 0.995) (cap : PartnerCap D B C)
    (plans : ∀ n ≥ D, Nonempty (RowPlan P D F B C n)) : K.AnchorEstimates P := by
  obtain ⟨A,hi,hp⟩ := h K
  have hu : K.UntiltedEstimates P D F B C :=
    K.untilted_rows_transport hd hP.le (fun Q _ => h.transport (by omega) Q) hF'
  have hc := cutPartners_of_samples hD hDd hB hC cap plans hu
  have ha := repeated_of_cuts hd (K.white_half_cuts A hi) hc
  exact K.anchors_of_partners A hd hP hi hp ha

theorem lemma7_gap (hr : Range d P) (h : VolumeGap d P)
    (hn : d+1 ≤ n) (hn' : n ≤ 2*d+1)
    {f : K.K → ℝ} (hf : K.NormalizedPrice n f) :
    (∫ x, max (max (-f x) 0 - 2.52 * Real.sqrt d) 0 ∂K.uniform) < 1/20000 := by
  have ha : K.AnchorEstimates P := by
    rcases hr with ⟨hd,rfl⟩|⟨hd,rfl⟩
    · exact h.anchors K hd (by norm_num) (by norm_num) hd (by norm_num) (by norm_num)
        (by norm_num) partner9000 plan9000
    · exact h.anchors K (by omega) (by norm_num) (by norm_num) hd (by norm_num) (by norm_num)
        (by norm_num) partner14000 plan14000
  obtain ⟨r,hm,ht,hb⟩ := ha
  exact truncated_strict K hr hn hm hf.1 ht (hb n hn hn' f hf)

theorem sharp9000_gap (hd : 9000 ≤ d) (h : VolumeGap d 14) (hn : 0 < n) :
    (∀ Q : Body d, Q.Wang n) ↔ d+1 ≤ n :=
  wang_sharp_of_sufficiency hn (fun hc Q => Q.transport9000 hd (h.transport (by omega)) hc)

theorem sharp14000_gap (hd : 14000 ≤ d) (h : VolumeGap d 25) (hn : 0 < n) :
    (∀ Q : Body d, Q.Wang n) ↔ d+1 ≤ n :=
  wang_sharp_of_sufficiency hn (fun hc Q => Q.transport14000 hd (h.transport (by omega)) hc)

end ConvexMix.Body
