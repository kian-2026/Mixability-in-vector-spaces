import SteinKernel

/-!
# Independent products of Stein kernels

Separate one input by a measure-preserving coordinate splitting. This
gives the normalized integration by parts formula. The same splitting
kills all off-diagonal terms of the error norm.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Stein

variable {d h n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)

def iid (μ : Measure E) (h : ℕ) := Measure.pi (fun _ : Fin h => μ)

instance iid_prob : IsProbabilityMeasure (iid μ h) := by unfold iid; infer_instance

theorem iid_compact (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0) (h : ℕ) :
    ∃ S, IsCompact S ∧ iid μ h Sᶜ = 0 := by
  obtain ⟨S,hS,hs⟩ := hs
  refine ⟨Set.univ.pi (fun _ => S),isCompact_univ_pi (fun _ => hS),?_⟩
  apply ae_iff.mp
  simp only [Set.mem_univ_pi]
  apply ae_all_iff.mpr
  intro i
  exact (measurePreserving_eval (fun _ : Fin h => μ) i).quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂μ, x ∈ S from ae_iff.mpr hs)

theorem integrate_slot (i : Fin (n+1)) {g : (Fin (n+1) → E) → ℝ}
    (hg : Integrable g (iid μ (n+1))) :
    (∫ x, g x ∂iid μ (n+1)) =
      ∫ y, ∫ z, g (i.insertNth (α := fun _ => E) z y) ∂μ ∂iid μ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) i
  have He : MeasurePreserving e.symm (μ.prod (iid μ n)) (iid μ (n+1)) :=
    MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove (fun _ => μ) i)
  rw [← He.integral_comp' g]
  exact integral_prod_symm (g ∘ e.symm) (He.integrable_comp_of_integrable hg)

theorem inner_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun x => ⟪f x,g x⟫) P := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem mem_slot {f : E → E} (hf : MemLp f 2 μ) (i : Fin h) :
    MemLp (fun x : Fin h → E => f (x i)) 2 (iid μ h) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ => μ) i)

theorem total_variance {f : E → E} (hf : MemLp f 2 μ)
    (hm : (∫ x, f x ∂μ) = 0) (n : ℕ) :
    (∫ x, ‖∑ i, f (x i)‖^2 ∂iid μ (n+1)) =
      ((n+1:ℕ):ℝ) * ∫ x, ‖f x‖^2 ∂μ := by
  have hin (i j : Fin (n+1)) :
      Integrable (fun x => ⟪f (x i),f (x j)⟫) (iid μ (n+1)) :=
    inner_int (mem_slot hf i) (mem_slot hf j)
  have hor (i j : Fin (n+1)) (hij : j ≠ i) :
      (∫ x, ⟪f (x i),f (x j)⟫ ∂iid μ (n+1)) = 0 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    rw [integrate_slot i (hin i _)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    simp_rw [real_inner_comm (f (y k)),integral_inner (hf.integrable (by norm_num)),hm,
      inner_zero_right]
    rfl
  have hdiag (i : Fin (n+1)) :
      (∫ x, ⟪f (x i),f (x i)⟫ ∂iid μ (n+1)) = ∫ x, ‖f x‖^2 ∂μ := by
    rw [integrate_slot i (hin i i)]
    simp only [Fin.insertNth_apply_same,real_inner_self_eq_norm_sq,integral_const,
      probReal_univ,one_smul]
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hin i j)]
  have eq (t : ℝ) : ((n+1:ℕ):ℝ) * t = ∑ _ : Fin (n+1), t := by simp
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hin i j)]
  rw [Finset.sum_eq_single i (fun j _ hij => hor i j hij) (by simp),hdiag]
  simp only [real_inner_self_eq_norm_sq]

def average (T : E → E) (x : Fin h → E) : E := (h:ℝ)⁻¹ • ∑ i, T (x i)

theorem average_mem {T : E → E} (ht : MemLp T 2 μ) (h : ℕ) :
    MemLp (average (h := h) T) 2 (iid μ h) :=
  (memLp_finsetSum Finset.univ (fun i _ => mem_slot ht i)).const_smul (h:ℝ)⁻¹

theorem variance {v : E} {T : E → E} (ht : MemLp T 2 μ)
    (hm : (∫ x, T x-v ∂μ) = 0) (hh : 1 ≤ h) :
    (∫ x, ‖average T x-v‖^2 ∂iid μ h) = (∫ x, ‖T x-v‖^2 ∂μ)/h := by
  have hpos : (h:ℝ) ≠ 0 := by positivity
  have eq (x : Fin h → E) :
      ‖average T x-v‖^2 = ((h:ℝ)⁻¹)^2 * ‖∑ i, (T (x i)-v)‖^2 := by
    have eq' : average T x-v = (h:ℝ)⁻¹ • ∑ i, (T (x i)-v) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ,smul_sub,inv_smul_smul₀ hpos,average]
    rw [eq',norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp_rw [eq,integral_const_mul]
  have H : (∫ x, ‖∑ i, (T (x i)-v)‖^2 ∂iid μ h) =
      (h:ℝ) * ∫ x, ‖T x-v‖^2 ∂μ := by
    cases h with
    | zero => omega
    | succ n => exact total_variance (f := fun z => T z-v) (ht.sub (memLp_const v)) hm n
  rw [H]
  field_simp

theorem slot_chain {f : E → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) (z x u : E) :
    ⟪grad (f ∘ (fun y => s • (y+z))) x,u⟫ = s * ⟪grad f (s • (x+z)),u⟫ := by
  let A : E → E := fun y => s • (y+z)
  have ha : HasFDerivAt A (s • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const z).const_smul s
  have hc := ((hf.differentiable one_ne_zero (A x)).hasFDerivAt.comp x ha).fderiv
  rw [grad_apply,grad_apply]
  change fderiv ℝ (f ∘ A) x u = _
  rw [hc,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem sum_cont : Continuous (normalizedSum (d := d) (h := h)) := by
  unfold normalizedSum
  fun_prop

theorem eval_lhs (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    (v : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin h) :
    Integrable (fun x => ⟪x i,v⟫ * f (normalizedSum x)) (iid μ h) :=
  cint (iid_compact hs h)
    (((continuous_apply i).inner continuous_const).mul (hf.continuous.comp sum_cont))

theorem eval_rhs (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {T : E → E} (ht : MemLp T 2 μ) {f : E → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin h) :
    Integrable (fun x => ⟪grad f (normalizedSum x),T (x i)⟫) (iid μ h) :=
  inner_int (cmem (iid_compact hs h) ((grad_cont hf).comp sum_cont)) (mem_slot ht i)

theorem slot_identity (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {v : E} {T : E → E} (ht : MemLp T 2 μ) (he : Identity μ id v T)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) :
    (∫ x, ⟪x i,v⟫ * f (normalizedSum x) ∂iid μ (n+1)) =
      (Real.sqrt (n+1:ℕ))⁻¹ * ∫ x, ⟪grad f (normalizedSum x),T (x i)⟫ ∂iid μ (n+1) := by
  rw [integrate_slot i (eval_lhs hs v hf i),integrate_slot i (eval_rhs hs ht hf i),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let s := (Real.sqrt (n+1:ℕ))⁻¹
  let z := ∑ j, y j
  let A : E → E := fun u => s • (u+z)
  have ha : ContDiff ℝ 1 A := (contDiff_id.add contDiff_const).const_smul _
  have h1 (u : E) :
      normalizedSum (i.insertNth (α := fun _ => E) u y) = A u := by
    unfold normalizedSum
    rw [Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    rfl
  simp only [Fin.insertNth_apply_same,h1]
  rw [← integral_const_mul]
  refine (he (f ∘ A) (hf.comp ha)).trans ?_
  apply integral_congr_ae
  filter_upwards with u
  exact slot_chain hf s z u (T u)

theorem average_identity (hs : ∃ S, IsCompact S ∧ μ Sᶜ = 0)
    {v : E} {T : E → E} (ht : MemLp T 2 μ) (he : Identity μ id v T)
    (hh : 1 ≤ h) : Identity (iid μ h) normalizedSum v (average T) := by
  intro f hf
  have H (i : Fin h) :
      (∫ x, ⟪x i,v⟫ * f (normalizedSum x) ∂iid μ h) =
        (Real.sqrt h)⁻¹ * ∫ x, ⟪grad f (normalizedSum x),T (x i)⟫ ∂iid μ h := by
    cases h with
    | zero => omega
    | succ n => exact slot_identity hs ht he hf i
  have hl (x : Fin h → E) : ⟪normalizedSum x,v⟫ * f (normalizedSum x) =
      (Real.sqrt h)⁻¹ * ∑ i, ⟪x i,v⟫ * f (normalizedSum x) := by
    rw [← Finset.sum_mul,← sum_inner,← mul_assoc,← real_inner_smul_left]
    rfl
  have hr (x : Fin h → E) : ⟪grad f (normalizedSum x),average T x⟫ =
      (h:ℝ)⁻¹ * ∑ i, ⟪grad f (normalizedSum x),T (x i)⟫ := by
    rw [average,real_inner_smul_right,inner_sum]
  simp_rw [hl,hr,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => eval_lhs hs v hf i),
    integral_finsetSum _ (fun i _ => eval_rhs hs ht hf i)]
  simp_rw [H]
  rw [← Finset.mul_sum, ← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt (by positivity)]

end ConvexMix.Stein
