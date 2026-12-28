import Moments
import CutLift
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric Set Filter Topology Module ProbabilityTheory
open scoped Pointwise
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body

variable {d : ℕ} (B : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A centered contraction in the original coordinates. -/
def contracted (r : ℝ) : Set V :=
  (fun x : V => (1-r) • x + r • B.centroid) '' B.K

def safe (r : ℝ) : Set B.K :=
  (Subtype.val : B.K → V) ⁻¹' B.contracted r

theorem safe_measurable (r : ℝ) : MeasurableSet (B.safe r) := by
  have h : IsCompact (B.contracted r) :=
    B.compact.image (by fun_prop)
  exact h.measurableSet.preimage measurable_subtype_coe

theorem contracted_volume {r : ℝ} (h : r ≤ 1) :
    volume.real (B.contracted r) = (1-r)^d * volume.real B.K := by
  have he : B.contracted r =
      (fun x : V => x + -(r • B.centroid)) ⁻¹' ((1-r) • B.K) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx, by simp⟩
    · rintro ⟨x,hx,hxy⟩
      change (1-r) • x = y + -(r • B.centroid) at hxy
      exact ⟨x,hx,by dsimp only; rw [hxy]; simp⟩
  rw [he,Measure.real_def,measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg _ (sub_nonneg.mpr h), Module.finrank_pi,Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr h) d)]
  rfl

/-- An open unit ball in whitened coordinates suffices, including for
translations exactly on the boundary of the allowed radius. -/
theorem unit_direction (L : V ≃L[ℝ] E)
    (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K)
    {v : E} (hv : ‖v‖ ≤ 1) :
    B.centroid + L.symm v ∈ B.K := by
  have hcl : closedBall (0:E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K := by
    rw [← closure_ball _ one_ne_zero]
    exact closure_minimal hunit (B.compact.image (by fun_prop)).isClosed
  obtain ⟨x,hx,he⟩ := hcl (show v ∈ closedBall (0:E) 1 by
    rw [mem_closedBall,dist_zero_right]; exact hv)
  rw [← he,L.symm_apply_apply,add_sub_cancel]
  exact hx

theorem centroid_from_unit (L : V ≃L[ℝ] E)
    (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K) :
    B.centroid ∈ B.K := by
  simpa using B.unit_direction L hunit (v := 0) (by simp)

theorem safe_mass (L : V ≃L[ℝ] E)
    (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : B.uniform.real (B.safe r) = (1-r)^d := by
  have hs : B.contracted r ⊆ range (Subtype.val : B.K → V) := by
    rw [Subtype.range_coe]
    rintro _ ⟨x,hx,rfl⟩
    exact B.convex hx (B.centroid_from_unit L hunit) (sub_nonneg.mpr hr') hr (by ring)
  rw [uniform_real,safe,image_preimage_eq_of_subset hs,B.contracted_volume hr',
    mul_div_cancel_right₀ _ B.volume_pos.ne']

theorem safe_translated (L : V ≃L[ℝ] E)
    (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {v : E} (hv : ‖v‖ ≤ r)
    {x : B.K} (hx : x ∈ B.safe r) : x.val + L.symm v ∈ B.K := by
  obtain ⟨z,hz,hzx⟩ := hx
  have hv' : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact hv
  have hg := B.convex hz (B.unit_direction L hunit hv') (sub_nonneg.mpr hr') hr.le
    (by ring)
  rw [← hzx]
  rwa [smul_add,map_smul,smul_inv_smul₀ hr.ne', ← add_assoc] at hg

/-- The actual rejected point in the final two groups. The probability P
may itself be a conditional law with the opposite group's target fixed. -/
theorem terminal_safe_region {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L : V ≃L[ℝ] E) (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K)
    (hd : 1 ≤ d) {K : ℝ} (Y : Ω → B.K) (hm : Measurable Y)
    (hY : ∀ s, MeasurableSet s → P.real (Y ⁻¹' s) ≤ K * B.uniform.real s)
    {v : Ω → E} (hv : ∀ w, ‖v w‖ ≤ Group.radius d 8) :
    Group.SafeRegion P {w | (Y w).val + L.symm (v w) ∉ B.K} d K := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < Group.radius d 8 := Real.rpow_pos_of_pos (by linarith : 0 < (d:ℝ)) _
  have hr' : Group.radius d 8 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  exact ⟨B.K,inferInstance,B.uniform,B.safe (Group.radius d 8),Y,B.prob,
    B.safe_measurable _,hm,
    fun w hw h => hw (B.safe_translated L hunit hr hr' (hv w) h),
    (B.safe_mass L hunit hr.le hr').ge,hY _ (B.safe_measurable _).compl⟩

end ConvexMix.Body


namespace ConvexMix.Group

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y W G : Ω → E} {D K : ℝ}

omit [CompleteSpace E] [InnerProductSpace ℝ E] [SecondCountableTopology E] in
theorem pair_power (k : ℕ) (hw : BoundedSample P W)
    (he : ∀ w, W w = X w + Y w)
    (hx : Integrable (fun w => ‖X w‖^k) P)
    (hy : Integrable (fun w => ‖Y w‖^k) P) :
    mom P W k ≤ 2^(k-1) * (mom P X k + mom P Y k) := by
  have hb := integral_mono (hw.pow_int k) ((hx.add hy).const_mul (2^(k-1)))
    (fun w => show ‖W w‖^k ≤ 2^(k-1) * (‖X w‖^k + ‖Y w‖^k) from by
      rw [he]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) k).trans
        (add_pow_le (norm_nonneg _) (norm_nonneg _) k))
  rwa [integral_const_mul,integral_add' hx hy] at hb

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
/-- Opposite coupling to a common reference vector. The reference need
not be bounded, and the two blocks need not be independent. -/
theorem paired_second (hx : BoundedSample P X) (hy : BoundedSample P Y)
    (h1 : Integrable (fun w => ‖(X-G) w‖^2) P)
    (h2 : Integrable (fun w => ‖(Y+G) w‖^2) P)
    {M : ℝ} (hxg : mom P (X-G) 2 ≤ M) (hyg : mom P (Y+G) 2 ≤ M) :
    mom P (X+Y) 2 ≤ 4*M := by
  have hp := pair_power (X := X-G) (Y := Y+G) 2 (hx.add hy)
    (fun w => by simp only [Pi.add_apply,Pi.sub_apply]; abel) h1 h2
  norm_num only [Nat.reduceSub,pow_one] at hp
  linarith only [hp,hxg,hyg]

/-- A single row within one short block. These points are independent
in their own row. -/
def ShortRow (P : Measure Ω) (X : Ω → E) (D K : ℝ) : Prop :=
  ∃ (h : ℕ) (V : Fin h → Ω → E),
    X = ∑ i, V i ∧ (∀ i, BoundedSample P (V i)) ∧
    iIndepFun V P ∧ (∀ i, (∫ w, V i w ∂P) = 0) ∧
    (h:ℝ) ≤ 2*D^(1/2:ℝ) ∧
    (∀ i, mom P (V i) 2 ≤ K*D) ∧ ∀ i, mom P (V i) 64 ≤ K*D^32

def rowFactor (K : ℝ) :=
  (4*incrementConstant*(2*K))^32 + 4*incrementConstant*K

theorem rowFactor_pos (hK : 0 < K) : 0 < rowFactor K := by
  have := incrementConstant_pos
  unfold rowFactor
  positivity

theorem ShortRow.bound (hD : 1 ≤ D) (hK : 0 < K)
    (h : ShortRow P X D K) :
    BoundedSample P X ∧ (∫ w, X w ∂P) = 0 ∧ mom P X 64 ≤ rowFactor K * D^48 := by
  obtain ⟨l,V,rfl,hV,hi,hz,hl,h₂,h₆₄⟩ := h
  have hd : 0 < D := by linarith
  have hs : (Finset.univ.card (α := Fin l) : ℝ) ≤ 2*D^(1/2:ℝ) := by simpa using hl
  refine ⟨BoundedSample.sum hV _,?_,?_⟩
  · have hint (i : Fin l) (_ : i ∈ Finset.univ) : Integrable (V i) P := by
      simpa using (hV i).scaled_int 0
    simp only [Finset.sum_apply,integral_finsetSum _ hint,hz,Finset.sum_const_zero]
  have hs' : (Finset.univ.card (α := Fin l) : ℝ) ≤ 2*D^16 := by
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast D 16]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  have hv := sum_cap Finset.univ hs (by positivity) (fun j _ => h₂ j)
  have hm := sum_cap Finset.univ hs' (by positivity) (fun j _ => h₆₄ j)
  have hr : (D^(1/2:ℝ))^32 = D^16 := by
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_natCast D 16]
    congr 1
    norm_num
  refine (rosenthal64 hV hi hz Finset.univ (by positivity) hv hm).2.trans (le_of_eq ?_)
  unfold rowFactor
  simp only [mul_pow, hr]
  ring


/-- A summand is either the odd leftover point or a pair of opposite
short blocks. Only the two mean square approximation costs are prescribed. -/
def LocalPair (P : Measure Ω) (W : Ω → E) (D K : ℝ) : Prop :=
  (BoundedSample P W ∧ (∫ w, W w ∂P) = 0 ∧
    mom P W 2 ≤ K*D ∧ mom P W 64 ≤ K*D^32) ∨
  ∃ X Y G : Ω → E, W = X + Y ∧ ShortRow P X D K ∧ ShortRow P Y D K ∧
    Integrable (fun w => ‖(X-G) w‖^2) P ∧ Integrable (fun w => ‖(Y+G) w‖^2) P ∧
    mom P (X-G) 2 ≤ K*D*Real.log (2*D) ∧ mom P (Y+G) 2 ≤ K*D*Real.log (2*D)

def pairFactor (K : ℝ) := 4*K + 2^64*rowFactor K

theorem le_pairFactor (hK : 0 < K) : 4*K ≤ pairFactor K := by
  have := rowFactor_pos hK
  exact le_add_of_nonneg_right (by positivity)

theorem LocalPair.estimate (hD : 1 ≤ D) (hK : 0 < K) (h : LocalPair P W D K) :
    BoundedSample P W ∧ (∫ w, W w ∂P) = 0 ∧
      mom P W 2 ≤ pairFactor K*D*Real.log (2*D) ∧
      mom P W 64 ≤ pairFactor K*D^48 := by
  have hd : 0 < D := by linarith
  have hL : (1/2:ℝ) ≤ Real.log (2*D) := by
    have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h₁
    linarith [Real.log_le_log (show (0:ℝ) < 2 by norm_num) (show 2 ≤ 2*D by linarith)]
  have hp := le_pairFactor hK
  rcases h with ⟨hb,hz,h₂,h₆₄⟩ | ⟨X,Y,G,rfl,hX,hY,hi,hj,hxg,hyg⟩
  · refine ⟨hb,hz,h₂.trans ?_,h₆₄.trans ?_⟩
    · have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*K*D by positivity)
      exact (show K*D ≤ 4*K*D*Real.log (2*D) by linarith [mul_pos hK hd]).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hd.le) (by linarith))
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ hD (by decide))
        (by positivity) (by linarith)
  · obtain ⟨bx,zx,mx⟩ := hX.bound hD hK
    obtain ⟨by',zy,my⟩ := hY.bound hD hK
    refine ⟨bx.add by',?_,?_,?_⟩
    · have ix : Integrable X P := by simpa using bx.scaled_int 0
      have iy : Integrable Y P := by simpa using by'.scaled_int 0
      rw [integral_add' ix iy,zx,zy,add_zero]
    · refine (paired_second bx by' hi hj hxg hyg).trans ?_
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hd.le) (by linarith)
    · refine (pair_power 64 (bx.add by') (fun _ => rfl) (bx.pow_int 64)
        (by'.pow_int 64)).trans ?_
      have hsum := mul_le_mul_of_nonneg_left (add_le_add mx my)
        (show (0:ℝ) ≤ 2^(64-1:ℕ) by positivity)
      unfold pairFactor
      refine hsum.trans ?_
      rw [add_mul]
      exact (show (2:ℝ)^(64-1:ℕ)*(rowFactor K*D^48+rowFactor K*D^48) =
        2^64*rowFactor K*D^48 by norm_num; ring).le.trans
        (le_add_of_nonneg_left (by positivity))

/-- The hypotheses for an initial group can be supplied from individual
point moments and the approximation cost for each short row. -/
theorem initialBlocks_of_localPairs (hD : 1 ≤ D) (hK : 0 < K)
    {l : ℕ} {V : Fin l → Ω → E} (hV : ∀ i, LocalPair P (V i) D K)
    (hi : iIndepFun V P) (hl : (l:ℝ) ≤ K*D^(1/2:ℝ)) :
    InitialBlocks P (∑ i, V i) D (pairFactor K) := by
  have hh (i : Fin l) := (hV i).estimate hD hK
  have hk : K ≤ pairFactor K := by linarith [le_pairFactor hK]
  exact ⟨l,V,rfl,fun i => (hh i).1,hi,fun i => (hh i).2.1,
    hl.trans (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by linarith) _)),
    fun i => (hh i).2.2.1,fun i => (hh i).2.2.2⟩

end ConvexMix.Group


namespace ConvexMix.Group

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → Measure Ω}

theorem Disintegrates.event (hQ : Disintegrates P Q) {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fun w => (Q w).real s) P ∧ P.real s = ∫ w, (Q w).real s ∂P := by
  have h : Integrable (1 : Ω → ℝ) P := integrable_const 1
  simpa only [integral_indicator_one hs] using hQ _ (h.indicator hs)

end ConvexMix.Group

namespace ConvexMix.Body

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (B : Body d)
local notation "V" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Failure of each of the eight candidates for one terminal group. -/
def rejected (L : V ≃L[ℝ] E) (Y : Fin 8 → Ω → B.K) (v : Ω → E)
    (i : Fin 8) : Set Ω :=
  {w | (Y i w).val + L.symm (v w) ∉ B.K}

theorem rejected_measurable (L : V ≃L[ℝ] E) {Y : Fin 8 → Ω → B.K}
    {v : Ω → E} (hm : ∀ i, Measurable (Y i)) (hv : Measurable v) (i : Fin 8) :
    MeasurableSet (B.rejected L Y v i) :=
  B.compact.measurableSet.compl.preimage
    ((measurable_subtype_coe.comp (hm i)).add (L.symm.continuous.measurable.comp hv))

/-- Independence of rejections follows from independent proposals under
a law fixing the target almost surely. There is no assertion of
unconditional independence. -/
theorem rejected_indep (L : V ≃L[ℝ] E) {Y : Fin 8 → Ω → B.K}
    {v : Ω → E} (hm : ∀ i, Measurable (Y i)) (hv : Measurable v)
    (hi : iIndepFun Y P) {a : E} (ha : ∀ᵐ w ∂P, v w = a) :
    iIndepSet (B.rejected L Y v) P := by
  let R := {x : B.K | x.val + L.symm a ∉ B.K}
  have hR : MeasurableSet R :=
    B.compact.measurableSet.compl.preimage (measurable_subtype_coe.add measurable_const)
  rw [iIndepSet_iff_meas_biInter (B.rejected_measurable L hm hv)]
  intro s
  have hs : (⋂ i ∈ s, B.rejected L Y v i) =ᵐ[P] ⋂ i ∈ s, Y i ⁻¹' R := by
    filter_upwards [ha] with w hw
    apply propext
    change w ∈ (⋂ i ∈ s, B.rejected L Y v i) ↔ w ∈ (⋂ i ∈ s, Y i ⁻¹' R)
    simp [rejected,R,hw]
  rw [measure_congr hs,hi.measure_inter_preimage_eq_mul s (fun _ _ => hR)]
  refine Finset.prod_congr rfl ?_
  intro i _
  apply measure_congr
  filter_upwards [ha] with w hw
  change ((Y i w).val + L.symm a ∉ B.K) = ((Y i w).val + L.symm (v w) ∉ B.K)
  rw [hw]

theorem terminal_trials [IsProbabilityMeasure P] (L : V ≃L[ℝ] E)
    (hunit : ball (0 : E) 1 ⊆ (fun x => L (x - B.centroid)) '' B.K)
    (hd : 1 ≤ d) {K : ℝ} {Y : Fin 8 → Ω → B.K} {v : Ω → E}
    (hm : ∀ i, Measurable (Y i)) (hv : Measurable v)
    (hr : ∀ w, ‖v w‖ ≤ Group.radius d 8)
    {Q : Ω → Measure Ω} (hQ : Group.Disintegrates P Q)
    (hc : ∀ᵐ w ∂P, iIndepFun Y (Q w) ∧ (∀ᵐ u ∂Q w, v u = v w) ∧
      ∀ i s, MeasurableSet s → (Q w).real (Y i ⁻¹' s) ≤ K * B.uniform.real s) :
    Group.TerminalTrials P (B.rejected L Y v) d K := by
  obtain ⟨hi,he⟩ := hQ.event (MeasurableSet.iInter (B.rejected_measurable L hm hv))
  refine ⟨Q,hi,he,?_⟩
  filter_upwards [hc] with w hw
  exact ⟨B.rejected_indep L hm hv hw.1 hw.2.1, fun i =>
    B.terminal_safe_region (Q w) L hunit hd (Y i) (hm i) (hw.2.2 i) hr⟩


/-- A fixed target can be applied on an arbitrary selection event.
Absolute continuity of the updated point loses at most a factor two. -/
theorem translated_dominated [IsProbabilityMeasure P] {Y Z : Ω → B.K}
    {K : ℝ} (hK : 0 ≤ K) {a : V}
    (hY : ∀ s, MeasurableSet s → P.real (Y ⁻¹' s) ≤ K * B.uniform.real s)
    (hm : ∀ᵐ w ∂P, Z w = Y w ∨ (Z w).val = (Y w).val + a)
    {s : Set B.K} (hs : MeasurableSet s) :
    P.real (Z ⁻¹' s) ≤ (2*K)*B.uniform.real s := by
  let S := (Subtype.val : B.K → V) '' s
  let R := (fun x : V => x + a) ⁻¹' S
  let T := (Subtype.val : B.K → V) ⁻¹' R
  have hS : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe B.compact.measurableSet).measurableSet_image.mpr hs
  have hT : MeasurableSet T :=
    (hS.preimage (measurable_id.add measurable_const)).preimage measurable_subtype_coe
  have ht : volume R ≠ ⊤ := by
    dsimp only [R]
    rw [measure_preimage_add_right]
    exact (lt_of_le_of_lt (measure_mono (show S ⊆ B.K from
      image_subset_iff.mpr fun x _ => x.property)) B.compact.measure_lt_top).ne
  have hu : B.uniform.real T ≤ B.uniform.real s := by
    rw [uniform_real,uniform_real]
    apply div_le_div_of_nonneg_right _ B.volume_pos.le
    have hh : Subtype.val '' T ⊆ R := image_preimage_subset _ _
    refine (measureReal_mono hh ht).trans ?_
    dsimp only [R,S]
    rw [Measure.real_def,Measure.real_def,measure_preimage_add_right]
  have hsub : ∀ᵐ w ∂P, w ∈ Z ⁻¹' s → w ∈ (Y ⁻¹' s ∪ Y ⁻¹' T) := by
    filter_upwards [hm] with w hw
    intro hz
    rcases hw with hh | hh
    · exact Or.inl (show Y w ∈ s from hh ▸ hz)
    · exact Or.inr (show (Y w).val + a ∈ S from ⟨Z w,hz,hh⟩)
  calc
    _ ≤ P.real (Y ⁻¹' s ∪ Y ⁻¹' T) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ P.real (Y ⁻¹' s) + P.real (Y ⁻¹' T) := measureReal_union_le _ _
    _ ≤ K*B.uniform.real s + K*B.uniform.real s :=
      add_le_add (hY s hs) ((hY T hT).trans (mul_le_mul_of_nonneg_left hu hK))
    _ = _ := by ring

theorem terminal_dominated [IsProbabilityMeasure P] {Y Z : Ω → B.K} {v : Ω → V}
    {K : ℝ} (hK : 0 ≤ K) (hz : Measurable Z)
    (hm : ∀ w, Z w = Y w ∨ (Z w).val = (Y w).val + v w)
    {Q : Ω → Measure Ω} (hQ : Group.Disintegrates P Q)
    (hc : ∀ᵐ w ∂P, IsProbabilityMeasure (Q w) ∧ (∀ᵐ u ∂Q w, v u = v w) ∧
      ∀ s, MeasurableSet s → (Q w).real (Y ⁻¹' s) ≤ K * B.uniform.real s)
    {s : Set B.K} (hs : MeasurableSet s) :
    P.real (Z ⁻¹' s) ≤ (2*K)*B.uniform.real s := by
  obtain ⟨hi,he⟩ := hQ.event (hs.preimage hz)
  rw [he]
  calc
    _ ≤ ∫ _ : Ω, (2*K)*B.uniform.real s ∂P := by
      refine integral_mono_ae hi (integrable_const _) ?_
      filter_upwards [hc] with w hw
      have := hw.1
      refine B.translated_dominated hK (a := v w) hw.2.2 ?_ hs
      filter_upwards [hw.2.1] with u hu
      rw [← hu]
      exact hm u
    _ = _ := by simp


/-- The first admissible proposal. -/
def selected (J : Fin 8 → Set Ω) (i : Fin 8) : Set Ω :=
  (J i)ᶜ ∩ ⋂ j, ⋂ _ : j < i, J j

theorem selected_measurable {J : Fin 8 → Set Ω} (hJ : ∀ i, MeasurableSet (J i))
    (i : Fin 8) : MeasurableSet (selected J i) :=
  (hJ i).compl.inter (MeasurableSet.iInter (fun j =>
    MeasurableSet.iInter (fun _ => hJ j)))

omit [MeasurableSpace Ω] in
theorem unique_selected {J : Fin 8 → Set Ω} {w : Ω} (hw : w ∉ ⋂ i, J i) :
    ∃! i, w ∈ selected J i := by
  classical
  let s := Finset.univ.filter (fun j => w ∉ J j)
  have hmem (i : Fin 8) : i ∈ s ↔ w ∉ J i := by simp [s]
  have hs : s.Nonempty := by
    by_contra h
    exact hw (mem_iInter.mpr fun i => by_contra fun hn => h ⟨i,(hmem i).mpr hn⟩)
  let i := s.min' hs
  have hi : w ∉ J i := (hmem i).mp (s.min'_mem hs)
  have hle (j : Fin 8) (hj : w ∉ J j) : i ≤ j := s.min'_le _ ((hmem j).mpr hj)
  refine ⟨i,⟨hi,mem_iInter₂.mpr ?_⟩,?_⟩
  · intro j hj
    exact by_contra fun hn => (not_le.mpr hj) (hle j hn)
  intro j hj
  exact le_antisymm (le_of_not_gt fun h => hi (mem_iInter₂.mp hj.2 i h)) (hle j hj.1)

open scoped Classical in
/-- The actual measurable shifted proposal. In a complete miss all
positions retain their original values. -/
def terminalValue (L : V ≃L[ℝ] E) (Y : Fin 8 → Ω → B.K) (v : Ω → E)
    (i : Fin 8) (w : Ω) : B.K :=
  ⟨if w ∈ selected (B.rejected L Y v) i then (Y i w).val + L.symm (v w)
    else (Y i w).val, by
      split
      · rename_i h
        exact Classical.byContradiction h.1
      · exact (Y i w).property⟩

theorem terminalValue_measurable (L : V ≃L[ℝ] E) {Y : Fin 8 → Ω → B.K}
    {v : Ω → E} (hm : ∀ i, Measurable (Y i)) (hv : Measurable v) (i : Fin 8) :
    Measurable (B.terminalValue L Y v i) := by
  classical
  exact (Measurable.ite (selected_measurable (B.rejected_measurable L hm hv) i)
    ((hm i).subtype_coe.add (L.symm.continuous.measurable.comp hv))
    (hm i).subtype_coe).subtype_mk

omit [MeasurableSpace Ω] in
theorem terminalValue_either (L : V ≃L[ℝ] E) (Y : Fin 8 → Ω → B.K) (v : Ω → E)
    (i : Fin 8) (w : Ω) :
    B.terminalValue L Y v i w = Y i w ∨
    (B.terminalValue L Y v i w).val = (Y i w).val + L.symm (v w) := by
  by_cases h : w ∈ selected (B.rejected L Y v) i
  · exact Or.inr (by simp [terminalValue,h])
  · exact Or.inl (Subtype.ext (by simp [terminalValue,h]))

omit [MeasurableSpace Ω] in
theorem terminalValue_sum (L : V ≃L[ℝ] E) (Y : Fin 8 → Ω → B.K) (v : Ω → E)
    (w : Ω) (hw : w ∉ ⋂ i, B.rejected L Y v i) :
    (∑ i, L ((B.terminalValue L Y v i w).val - (Y i w).val)) = v w := by
  obtain ⟨i,hi,huni⟩ := unique_selected hw
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [terminalValue,hi]
  intro j _ hne
  have hj : w ∉ selected (B.rejected L Y v) j := fun h => hne (huni _ h)
  simp [terminalValue,hj]

/-- A joint conditional law for all eight original points supplies the
marginal bound for each actual terminal output. -/
theorem terminalValue_dominated [IsProbabilityMeasure P] (L : V ≃L[ℝ] E)
    {K : ℝ} (hK : 0 ≤ K) {Y : Fin 8 → Ω → B.K} {v : Ω → E}
    (hm : ∀ i, Measurable (Y i)) (hv : Measurable v)
    {Q : Ω → Measure Ω} (hQ : Group.Disintegrates P Q)
    (hc : ∀ᵐ w ∂P, iIndepFun Y (Q w) ∧ (∀ᵐ u ∂Q w, v u = v w) ∧
      ∀ i s, MeasurableSet s → (Q w).real (Y i ⁻¹' s) ≤ K * B.uniform.real s)
    (i : Fin 8) {s : Set B.K} (hs : MeasurableSet s) :
    P.real (B.terminalValue L Y v i ⁻¹' s) ≤ (2*K)*B.uniform.real s := by
  refine B.terminal_dominated hK (B.terminalValue_measurable L hm hv i)
    (B.terminalValue_either L Y v i) hQ ?_ hs
  filter_upwards [hc] with w hw
  refine ⟨hw.1.isProbabilityMeasure,?_,hw.2.2 i⟩
  filter_upwards [hw.2.1] with u hu
  exact congrArg L.symm hu

end ConvexMix.Body
