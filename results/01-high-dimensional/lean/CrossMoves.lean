import PairMoments
import Shift

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Group

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {P : Measure Ω} {μ t : Measure X} {Q : Ω → Measure Ω}
  {F : X → E} {v : Ω → E} {m : ℕ} {δ r : ℝ} {Z : Fin m → Ω → X × X}

/-- The properties of one pair supplied by Shift.whitened_shift. -/
def OneMove (μ t : Measure X) (F : X → E) (δ r : ℝ) (a : E)
    (M : Measure (X × X)) : Prop :=
  M.map Prod.fst = t ∧ Close μ δ (M.map Prod.snd) t ∧
  (∀ᵐ z ∂M, ‖F z.2 - F z.1‖ ≤ r) ∧ (∫ z, F z.2 - F z.1 ∂M) = a

/-- The pairs consist of the original and the updated point. They are
independent conditional on the opposite side. -/
structure Cross (P : Measure Ω) (μ t : Measure X) (F : X → E) (δ r : ℝ)
    (Z : Fin m → Ω → X × X) (v : Ω → E) (Q : Ω → Measure Ω) : Prop where
  meas : ∀ i, Measurable (Z i)
  dis : Disintegrates P Q
  cond : ∀ᵐ w ∂P, iIndepFun Z (Q w) ∧ (∀ᵐ u ∂Q w, v u = v w) ∧
    ∀ i, OneMove μ t F δ r ((m:ℝ)⁻¹ • v w) ((Q w).map (Z i))

def displacement (F : X → E) (Z : Fin m → Ω → X × X) (w : Ω) : E :=
  ∑ i, (F (Z i w).2 - F (Z i w).1)

omit [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] in
theorem Cross.marginal [IsProbabilityMeasure P] (h : Cross P μ t F δ r Z v Q)
    (i : Fin m) {s : Set X} (hs : MeasurableSet s) :
    |P.real {w | (Z i w).2 ∈ s} - t.real s| ≤ δ * μ.real s := by
  obtain ⟨hi,he⟩ := h.dis.event (hs.preimage (h.meas i).snd)
  have hc : ∀ᵐ w ∂P, |(Q w).real ((Prod.snd ∘ (Z i)) ⁻¹' s) - t.real s|
      ≤ δ * μ.real s := by
    filter_upwards [h.cond] with w hw
    have hh := (hw.2.2 i).2.1 s hs
    rwa [Measure.map_map measurable_snd (h.meas i),Measure.real_def,
      Measure.map_apply (measurable_snd.comp (h.meas i)) hs] at hh
  have ha := norm_integral_le_of_norm_le_const (μ := P)
    (f := fun w => (Q w).real ((fun u => (Z i u).2) ⁻¹' s) - t.real s) hc
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    mul_one,Real.norm_eq_abs,← he] at ha
  exact ha

omit [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem aim_bounded {S : Ω → E} (P : Measure Ω) (hS : Measurable S)
    (h : 0 ≤ r) : BoundedSample P (fun w => aim r (S w)) := by
  refine ⟨Measurable.ite (measurableSet_le hS.norm measurable_const) hS.neg measurable_const,
    r,Eventually.of_forall ?_⟩
  intro w
  dsimp only
  unfold aim
  split
  · rename_i hw
    simpa using hw
  · simpa using h

omit [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] in
theorem aim_cap (h : 0 ≤ r) (x : E) : ‖aim r x‖ ≤ r := by
  unfold aim
  split
  · rename_i hw
    simpa using hw
  · simpa using h

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem bounded_diff {X Y : Ω → E} (hX : BoundedSample P X) (hY : BoundedSample P Y) :
    BoundedSample P (fun w => X w - Y w) := by
  obtain ⟨hx,M,hm⟩ := hX
  obtain ⟨hy,N,hn⟩ := hY
  refine ⟨hx.sub hy,M+N,?_⟩
  filter_upwards [hm,hn] with w h1 h2
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)


/-- At fixed target the centered displacements are functions of
independent pairs. Their uniform norm is at most twice the shift bound.
The mean bound here follows from the integral of the displacement. -/
theorem Cross.fresh (h : Cross P μ t F δ r Z v Q) (hF : Measurable F)
    (hB : ∃ R : ℝ, ∀ x, ‖F x‖ ≤ R) (hv : BoundedSample P v)
    {D K : ℝ} {i : ℕ} (hm : 0 < m) (hm' : (m:ℝ) ≤ D)
    (hr : (2*r)^2 ≤ K*Real.log (2*D) * radius D i ^ 2 / D^2) :
    FreshMoves P (fun w => displacement F Z w - v w) D K i := by
  let f := fun z : X × X => F z.2 - F z.1
  let c := fun w => (m:ℝ)⁻¹ • v w
  let W := fun j u => f (Z j u) - c u
  have hf : Measurable f := (hF.comp measurable_snd).sub (hF.comp measurable_fst)
  have hc : Measurable c := measurable_const.smul hv.1
  have hw (j : Fin m) : Measurable (W j) := (hf.comp (h.meas j)).sub hc
  have ha : (fun w => displacement F Z w - v w) = ∑ j, W j := by
    ext w
    rw [Finset.sum_apply]
    simp only [W,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,c,← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ (show (m:ℝ) ≠ 0 by positivity)]
    rfl
  refine ⟨m,W,Q,ha,hm',bounded_diff ?_ hv,h.dis,?_⟩
  · obtain ⟨R,hR⟩ := hB
    have hu (j : Fin m) : BoundedSample P (fun w => f (Z j w)) := by
      refine ⟨hf.comp (h.meas j),R+R,Eventually.of_forall ?_⟩
      exact fun _ => (norm_sub_le _ _).trans (add_le_add (hR _) (hR _))
    have he : displacement F Z = ∑ j, fun w => f (Z j w) := by
      ext w
      rw [Finset.sum_apply]
      rfl
    rw [he]
    exact BoundedSample.sum hu _
  filter_upwards [h.cond] with w hw'
  obtain ⟨hi,hfix,h1⟩ := hw'
  have hp := hi.isProbabilityMeasure
  have hmean (j : Fin m) : (∫ u, f (Z j u) ∂Q w) = c w := by
    rw [← integral_map (h.meas j).aemeasurable hf.aestronglyMeasurable]
    exact (h1 j).2.2.2
  have hnear (j : Fin m) : ∀ᵐ u ∂Q w, ‖f (Z j u)‖ ≤ r :=
    ae_of_ae_map (h.meas j).aemeasurable (h1 j).2.2.1
  have hfixed (j : Fin m) : W j =ᵐ[Q w] (fun z => f z - c w) ∘ (Z j) := by
    filter_upwards [hfix] with u hu
    simp only [W,c,hu,Function.comp_apply]
  have hnorm (j : Fin m) : ∀ᵐ u ∂Q w, ‖W j u‖ ≤ 2*r := by
    have hb := norm_integral_le_of_norm_le_const (hnear j)
    rw [hmean j,probReal_univ,mul_one] at hb
    filter_upwards [hfixed j,hnear j] with u hu hnu
    rw [hu,Function.comp_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hnu hb)
  refine ⟨hp,fun j => ⟨hw j,2*r,hnorm j⟩, (iIndepFun_congr hfixed).mpr
    (hi.comp (fun _ z => f z - c w) (fun _ => hf.sub measurable_const)),?_,?_⟩
  · intro j
    have hint : Integrable (fun u => f (Z j u)) (Q w) :=
      Integrable.of_bound (hf.comp (h.meas j)).aestronglyMeasurable r (hnear j)
    rw [integral_congr_ae (hfixed j)]
    simp only [Function.comp_apply,integral_sub hint (integrable_const (c w)),
      integral_const,probReal_univ,one_smul,hmean j,sub_self]
  · intro j
    filter_upwards [hnorm j] with u hu
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hr


section Kernel

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure t]
    [FiniteDimensional ℝ E] {a b ψ ρ R : ℝ}

omit [SecondCountableTopology E] [CompleteSpace E] in
/-- The single-pair property used above is precisely the conclusion of
the geometric shift construction. -/
theorem oneMove_kernel (hf : Continuous F) (hi : Function.Injective F)
    (hz : (∫ x, F x ∂μ) = 0) (ha : 0 < a) (hψ : 0 < ψ) (hρ : 0 < ρ)
    (hR : 0 < R) (hsmall : 8*R ≤ a*ρ^3)
    (he : Shift.ImageExpansion μ F ψ (8*ψ*R/(a*ρ^3))) (hb : Band μ a b t)
    (hcap : ∀ u : E →L[ℝ] ℝ, ρ^2 ≤ μ.real {x | u (F x) ≤ -ρ * ‖u‖}) :
    ∃ K : Kernel ((closedBall (0:E) R) × X) X, IsMarkovKernel K ∧
      ∀ w, OneMove μ t F (4*R/ρ^3) (8*ψ*R/(a*ρ^3)) w.val
        (t.compProd (K.comap (Prod.mk w) measurable_prodMk_left)) :=
  Shift.whitened_shift hf hi hz ha hψ hρ hR hsmall he hb hcap

end Kernel

/-- One designated correction per side and per node of a merge level. -/
abbrev Branch := Σ i : Fin 8, Fin (width (i.val+1)) × Bool

/-- The positions are partitioned into 16 terminal candidates, m places
per branch, and l untouched places. -/
abbrev Slot (m l : ℕ) := (Bool × Fin 8) ⊕ ((Branch × Fin m) ⊕ Fin l)

def atBranch {Y : Type*} (f : ℕ → ℕ → Bool → Y) (p : Branch) :=
  f p.1.val p.2.1.val p.2.2

section Telescope

variable {A : Type*} [AddCommGroup A]

theorem sum_twice (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), f j =
      ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,add_assoc]

theorem telescope (S : ℕ → ℕ → A) (U : ℕ → ℕ → Bool → A)
    (hu : ∀ i < 8, ∀ j < width (i+1),
      S (i+1) j = S i (2*j) + S i (2*j+1) + U i j false + U i j true) :
    (∑ p, atBranch U p) = S 8 0 + S 8 1 - ∑ j ∈ Finset.range (width 0), S 0 j := by
  let T := fun i => ∑ j ∈ Finset.range (width i), S i j
  have hi (i : Fin 8) : (∑ x : Fin (width (i.val+1)) × Bool,
      atBranch U ⟨i,x⟩) = T (i.val+1) - T i.val := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,atBranch]
    rw [Fin.sum_univ_eq_sum_range (fun j => U i.val j true + U i.val j false)]
    unfold T
    rw [width_step i.val i.isLt,sum_twice,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hu i.val i.isLt j (Finset.mem_range.mp hj)]
    abel
  rw [Fintype.sum_sigma,Finset.sum_congr rfl (fun i _ => hi i),
    Fin.sum_univ_eq_sum_range (fun i => T (i+1)-T i),Finset.sum_range_sub]
  have h8 : T 8 = S 8 0 + S 8 1 := by
    unfold T
    rw [show width 8 = 2 by decide]
    simp [Finset.sum_range_succ]
  rw [h8]

end Telescope

end ConvexMix.Group


namespace ConvexMix.Body

open ConvexMix.Group
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m l n : ℕ} {K : ℝ} {B : Body d} {t : Measure B.K}

local notation "V" => (Fin d → ℝ)
local notation "E" => Group.Space d

def chart (B : Body d) (L : V ≃L[ℝ] E) (x : B.K) := L (x.val - B.centroid)

def before (Y : Bool → Fin 8 → Ω → B.K)
    (Z : ℕ → ℕ → Bool → Fin m → Ω → B.K × B.K) (A : Fin l → Ω → B.K) :
    Slot m l → Ω → B.K
  | .inl (b,j) => Y b j
  | .inr (.inl (p,j)) => fun w => (atBranch Z p j w).1
  | .inr (.inr j) => A j

def request (S : ℕ → ℕ → Ω → E) (i j : ℕ) (b : Bool) (w : Ω) :=
  aim (radius d i) (S i (if b then 2*j else 2*j+1) w)

def lastRequest (S : ℕ → ℕ → Ω → E) (b : Bool) (w : Ω) :=
  aim (radius d 8) (S 8 (if b then 0 else 1) w)

/-- Local data for one sample space. No conclusion about the output
law, the total failure probability, or the moments of group sums is
assumed. The initial identity concerns the unmodified points only. -/
structure Layout (B : Body d) (t : Measure B.K) (P : Measure Ω)
    (m l : ℕ) (K : ℝ) where
  L : V ≃L[ℝ] E
  unit : ball (0:E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K
  S : ℕ → ℕ → Ω → E
  sMeas : ∀ i j, Measurable (S i j)
  Y : Bool → Fin 8 → Ω → B.K
  Z : ℕ → ℕ → Bool → Fin m → Ω → B.K × B.K
  A : Fin l → Ω → B.K
  aMeas : ∀ j, Measurable (A j)
  untouched : ∀ j, P.map (A j) = t
  initial : ∀ j < width 0, ∃ (u : ℕ) (W : Fin u → Ω → E),
    S 0 j = ∑ k, W k ∧ (∀ k, LocalPair P (W k) d K) ∧
      iIndepFun W P ∧ (u:ℝ) ≤ K*(d:ℝ)^(1/2:ℝ)
  initialSum : ∀ w, (∑ p, B.chart L (before Y Z A p w)) =
    ∑ j ∈ Finset.range (width 0), S 0 j w
  mpos : 0 < m
  msize : m ≤ d
  cross : ∀ i < 8, ∀ j < width (i+1), ∀ b, ∃ δ r Q,
    Group.Cross P B.uniform t (B.chart L) δ r (Z i j b) (request S i j b) Q ∧
    δ ≤ K*(d:ℝ)^(-(1/8:ℝ)) ∧
    (2*r)^2 ≤ K*Real.log (2*d) * radius d i ^ 2 / (d:ℝ)^2
  update : ∀ i < 8, ∀ j < width (i+1), ∀ w,
    S (i+1) j w = S i (2*j) w + S i (2*j+1) w +
      displacement (B.chart L) (Z i j false) w + displacement (B.chart L) (Z i j true) w
  yMeas : ∀ b j, Measurable (Y b j)
  last : ∀ b, ∃ Q : Ω → Measure Ω, Disintegrates P Q ∧
    ∀ᵐ w ∂P, iIndepFun (Y b) (Q w) ∧
      (∀ᵐ u ∂Q w, lastRequest S b u = lastRequest S b w) ∧
      ∀ j, (Q w).map (Y b j) = t

namespace Layout

variable (D : Layout B t P m l K)

def after : Slot m l → Ω → B.K
  | .inl (b,j) => B.terminalValue D.L (D.Y b) (lastRequest D.S b) j
  | .inr (.inl (p,j)) => fun w => (atBranch D.Z p j w).2
  | .inr (.inr j) => D.A j

theorem last_meas (b : Bool) : Measurable (lastRequest D.S b) :=
  (aim_bounded P (D.sMeas 8 (if b then 0 else 1))
    (show 0 ≤ radius d 8 from Real.rpow_nonneg (by positivity) _)).1

theorem output_meas (p : Slot m l) : Measurable (D.after p) := by
  rcases p with ⟨b,j⟩ | (⟨⟨i,j,b⟩,k⟩ | k)
  · exact B.terminalValue_measurable D.L (D.yMeas b) (D.last_meas b) j
  · obtain ⟨_,_,_,h,_⟩ := D.cross i.val i.isLt j.val j.isLt b
    exact (h.meas k).snd
  · exact D.aMeas k

def finalMove (b : Bool) (w : Ω) :=
  ∑ j, D.L ((D.after (.inl (b,j)) w).val - (D.Y b j w).val)

theorem terminal (bt : ∀ s, MeasurableSet s →
    t.real s ≤ K * B.uniform.real s) (b : Bool) :
    ∃ Q : Ω → Measure Ω, Disintegrates P Q ∧
      ∀ᵐ w ∂P, iIndepFun (D.Y b) (Q w) ∧
        (∀ᵐ u ∂Q w, lastRequest D.S b u = lastRequest D.S b w) ∧
        ∀ j s, MeasurableSet s → (Q w).real (D.Y b j ⁻¹' s) ≤ K * B.uniform.real s := by
  obtain ⟨Q,hQ,hc⟩ := D.last b
  refine ⟨Q,hQ,?_⟩
  filter_upwards [hc] with w hw
  refine ⟨hw.1,hw.2.1,?_⟩
  intro j s hs
  have h := bt s hs
  rwa [← hw.2.2 j,Measure.real_def,Measure.map_apply (D.yMeas b j) hs] at h


def tree [IsProbabilityMeasure P] (hK : 0 < K) (hd : 1 ≤ d)
    (bt : ∀ s, MeasurableSet s → t.real s ≤ K * B.uniform.real s) :
    FreshTree P d (pairFactor K) where
  S := D.S
  U := fun i j b => displacement (B.chart D.L) (D.Z i j b)
  initial := by
    intro j hj
    obtain ⟨u,W,he,hW,hi,hl⟩ := D.initial j hj
    rw [he]
    exact initialBlocks_of_localPairs (by exact_mod_cast hd) hK hW hi hl
  cross := by
    intro i hi j hj b
    obtain ⟨δ,r,Q,h,_,hr⟩ := D.cross i hi j hj b
    have hf : Continuous (B.chart D.L) := by unfold chart; fun_prop
    have hb : ∃ R : ℝ, ∀ x : B.K, ‖B.chart D.L x‖ ≤ R := by
      have : CompactSpace B.K := isCompact_iff_compactSpace.mp B.compact
      obtain ⟨R,hR⟩ := (isCompact_range hf).isBounded.exists_norm_le
      exact ⟨R,fun x => hR _ (mem_range_self x)⟩
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hl : 0 < Real.log (2*d) := Real.log_pos (by linarith)
    have hk : K ≤ pairFactor K := by linarith [le_pairFactor hK]
    exact h.fresh hf.measurable hb (aim_bounded P (D.sMeas _ _)
      (Real.rpow_nonneg (by positivity) _)) D.mpos (by exact_mod_cast D.msize)
      (hr.trans (by gcongr))
  update := D.update
  missed := fun b => B.rejected D.L (D.Y b) (lastRequest D.S b)
  trials := by
    intro b
    obtain ⟨Q,hQ,hc⟩ := D.terminal bt b
    refine B.terminal_trials D.L D.unit hd (D.yMeas b) (D.last_meas b)
      (fun w => aim_cap (Real.rpow_nonneg (by positivity) _) _) hQ ?_
    filter_upwards [hc] with w hw
    refine ⟨hw.1,hw.2.1,?_⟩
    intro j s hs
    exact (hw.2.2 j s hs).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_pairFactor hK]) measureReal_nonneg)
  finalMove := D.finalMove
  final_eq := fun b w => B.terminalValue_sum D.L (D.Y b) (lastRequest D.S b) w

private theorem accounting_identity {A I : Type} [AddCommGroup A] [Fintype I] {x y : I → A}
    {z a b q : A} (h : (∑ p, (x p - y p)) = (b+a)+(q+0))
      (h' : q = z-∑ p, y p) : (∑ p, x p) = z+a+b := by
  rw [Finset.sum_sub_distrib,h'] at h
  rw [eq_add_of_sub_eq h]
  abel

set_option maxRecDepth 2500 in
theorem accounting (w : Ω) : (∑ p, B.chart D.L (D.after p w)) =
    D.S 8 0 w + D.S 8 1 w + D.finalMove false w + D.finalMove true w := by
  let U := fun i j b => displacement (B.chart D.L) (D.Z i j b) w
  have htel := Group.telescope (fun i j => D.S i j w) U
    (fun i hi j hj => D.update i hi j hj w)
  have hsum :
      (∑ p, (B.chart D.L (D.after p w) - B.chart D.L (before D.Y D.Z D.A p w))) =
      (D.finalMove true w + D.finalMove false w) + ((∑ p, atBranch U p) + 0) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Fintype.sum_prod_type,Fintype.sum_bool]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [after,before,finalMove,chart,← map_sub,sub_sub_sub_cancel_right]
    · simp only [after,before,sub_self,Finset.sum_const_zero,U,atBranch,displacement]
  have ht := htel.trans (congrArg (fun z => D.S 8 0 w + D.S 8 1 w - z)
    (D.initialSum w).symm)
  exact accounting_identity (x := fun p => B.chart D.L (D.after p w))
    (y := fun p => B.chart D.L (before D.Y D.Z D.A p w)) hsum ht


def output (e : Fin n ≃ Slot m l) (w : Ω) (i : Fin n) := D.after (e i) w

theorem positions [IsProbabilityMeasure P] (hK : 0 < K)
    (bt : ∀ s, MeasurableSet s → t.real s ≤ K * B.uniform.real s)
    (e : Fin n ≃ Slot m l) : PositionBounds P (D.output e) B.uniform t d (pairFactor K) := by
  let g : Bool × Fin 8 → Fin n := fun x => e.symm (.inl x)
  let R := Finset.univ.image g
  have hsize : R.card ≤ 16 := Finset.card_image_le.trans
    (by simp [Fintype.card_prod])
  have hk : K ≤ pairFactor K := by linarith [le_pairFactor hK]
  refine ⟨R,hsize,?_,?_⟩
  · intro k hk' s hs
    unfold output
    rcases he : e k with ⟨b,j⟩ | (⟨⟨i,j,b⟩,a⟩ | a)
    · exfalso
      exact hk' (Finset.mem_image.mpr ⟨(b,j),Finset.mem_univ _,by
        dsimp only [g]
        rw [← he,e.symm_apply_apply]⟩)
    · obtain ⟨δ,r,Q,h,hδ,_⟩ := D.cross i.val i.isLt j.val j.isLt b
      have hB := h.marginal a hs
      exact hB.trans (mul_le_mul_of_nonneg_right
        (hδ.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by positivity) _)))
        measureReal_nonneg)
    · have h : P.real {w | D.A a w ∈ s} = t.real s := by
        have heq := congrArg (fun M : Measure B.K => M.real s) (D.untouched a)
        rwa [Measure.real_def,Measure.map_apply (D.aMeas a) hs] at heq
      simp only [after,h,sub_self,abs_zero]
      have : 0 ≤ pairFactor K := hK.le.trans hk
      exact mul_nonneg (mul_nonneg this (Real.rpow_nonneg (by positivity) _)) measureReal_nonneg
  · intro k hk' s hs
    obtain ⟨⟨b,j⟩,_,rfl⟩ := Finset.mem_image.mp hk'
    unfold output g
    rw [e.apply_symm_apply]
    obtain ⟨Q,hQ,hc⟩ := D.terminal bt b
    exact (B.terminalValue_dominated D.L hK.le (D.yMeas b) (D.last_meas b)
      hQ hc j hs).trans (mul_le_mul_of_nonneg_right
        (by linarith [le_pairFactor hK]) measureReal_nonneg)

theorem output_accounting [IsProbabilityMeasure P] (hK : 0 < K) (hd : 1 ≤ d)
    (bt : ∀ s, MeasurableSet s → t.real s ≤ K * B.uniform.real s)
    (e : Fin n ≃ Slot m l) (w : Ω) :
    D.L (fun j => ∑ i, B.coords j (D.output e w i)) = (D.tree hK hd bt).total w := by
  have hs : (fun j => ∑ i, B.coords j (D.output e w i)) =
      ∑ i, ((D.output e w i).val - B.centroid) := by
    ext j
    rw [Finset.sum_apply]
    rfl
  rw [hs,map_sum]
  exact (e.sum_comp (fun p => B.chart D.L (D.after p w))).trans (D.accounting w)

end Layout

/-- A sampler specified by local conditional laws, single-point inputs,
and the partition of the unmodified sample positions. -/
def LocalSampler (B : Body d) (n : ℕ) (a b K : ℝ) : Prop :=
  2*b ≤ K ∧
  ∀ t : Measure B.K, IsProbabilityMeasure t → Centered B.coords t →
    Band B.uniform (a/2) (2*b) t →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (m l : ℕ),
      IsProbabilityMeasure P ∧ Nonempty (B.Layout t P m l K) ∧
      Nonempty (Fin n ≃ Slot m l)

theorem fresh_of_local {a b : ℝ} (hd : 1 ≤ d) (hK : 0 < K)
    (h : B.LocalSampler n a b K) :
    FreshSampler B.coords n B.uniform a b (pairFactor K) := by
  refine ⟨h.1.trans (by linarith [le_pairFactor hK]),?_⟩
  intro t ht hct hb
  obtain ⟨Ω,mΩ,P,m,l,hP,⟨D⟩,⟨e⟩⟩ := h.2 t ht hct hb
  have bt (s : Set B.K) (hs : MeasurableSet s) : t.real s ≤ K * B.uniform.real s :=
    (hb s hs).2.trans (mul_le_mul_of_nonneg_right h.1 measureReal_nonneg)
  exact ⟨Ω,mΩ,P,D.output e,D.tree hK hd bt,hP,
    Measurable.of_eval (fun i => D.output_meas (e i)),
    ⟨D.L,D.output_accounting hK hd bt e⟩,D.positions hK bt e⟩

theorem blockEstimate_of_local {a b : ℝ} (hd : 2 ≤ d) (hn : d ≤ n) (hK : 0 < K)
    (hlog : Real.log (2*(d:ℝ))^32 ≤ (d:ℝ)^2) (h : B.LocalSampler n a b K) :
    BlockEstimate B.coords n B.uniform a b (blockConstant (groupFactor (pairFactor K))) :=
  blockEstimate_of_fresh (by linarith [le_pairFactor hK]) hd hn hlog B.reg
    (fresh_of_local (by omega) hK h)

end ConvexMix.Body
