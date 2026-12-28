import History
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group
variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [AddCommMonoid E]
    {P : Measure Ω} {t : Measure X} {k r s : ℕ}
    {U : Fin k → Ω → X} {R : Fin r → Ω → X}

/-- Take a prefix and suffix of the first column. Both remain product rows. -/
theorem split_iid (h : r ≤ k) (hu : ∀ i, Measurable (U i) ∧ P.map (U i) = t)
    (hi : iIndepFun U P) (F : X → E) :
    ∃ (V : Fin r → Ω → X) (A : Fin (k-r) → Ω → X),
      (∀ i, Measurable (V i) ∧ P.map (V i) = t) ∧ iIndepFun V P ∧
      (∀ i, Measurable (A i) ∧ P.map (A i) = t) ∧ iIndepFun A P ∧
      ∀ w, ∑ i, F (U i w) = (∑ i, F (V i w)) + ∑ i, F (A i w) := by
  let e : Fin (r + (k-r)) ≃ Fin k := finCongr (Nat.add_sub_of_le h)
  let V := fun i : Fin r => U (e (Fin.castAdd (k-r) i))
  let A := fun i : Fin (k-r) => U (e (Fin.natAdd r i))
  refine ⟨V,A,fun _ => hu _, hi.precomp
    (e.injective.comp (Fin.castAdd_injective _ _)),fun _ => hu _,
    hi.precomp (e.injective.comp (Fin.natAdd_injective _ _)),?_⟩
  intro w
  rw [← e.sum_comp (fun i => F (U i w)),Fin.sum_univ_add]

theorem append_law (hu : ∀ i, Measurable (U i) ∧ P.map (U i) = t)
    (hr : ∀ i, Measurable (R i) ∧ P.map (R i) = t) :
    ∀ i, Measurable (Fin.append U R i) ∧ P.map (Fin.append U R i) = t := by
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hu i
  | right i => rw [Fin.append_right]; exact hr i

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem append_sum (F : X → E) (w : Ω) :
    ∑ i, F (Fin.append U R i w) = (∑ i, F (U i w)) + ∑ i, F (R i w) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

/-- Reserve the first 8m+8 positions of the first column. All other
positions retain their original marginal, and every point is counted once. -/
theorem assign_slots {m : ℕ} {V : Fin k → Ω → X}
    (hs : s = 2*k+r) (hr : 8*m+8 ≤ k)
    (hu : ∀ i, Measurable (U i) ∧ P.map (U i) = t) (hi : iIndepFun U P)
    (hv : ∀ i, Measurable (V i) ∧ P.map (V i) = t)
    (hx : ∀ i, Measurable (R i) ∧ P.map (R i) = t) (F : X → E) :
    ∃ D : (Fin 8 × Fin m) ⊕ Fin 8 ⊕ Fin (s-(8*m+8)) → Ω → X,
      (∀ i, Measurable (D i) ∧ P.map (D i) = t) ∧
      (∀ i, iIndepFun (fun j => D (.inl (i,j))) P) ∧
      iIndepFun (fun i => D (.inr (.inl i))) P ∧
      ∀ w, ∑ i, F (D i w) =
        (∑ i, F (U i w)) + (∑ i, F (V i w)) + ∑ i, F (R i w) := by
  obtain ⟨B,A,hb,hib,ha,_,he⟩ := split_iid hr hu hi F
  let e : (Fin 8 × Fin m) ⊕ Fin 8 ≃ Fin (8*m+8) := Fintype.equivOfCardEq (by simp)
  let g : Fin (s-(8*m+8)) ≃ Fin (k-(8*m+8)+k+r) := finCongr (by omega)
  let Z := Fin.append (Fin.append A V) R
  let D : (Fin 8 × Fin m) ⊕ Fin 8 ⊕ Fin (s-(8*m+8)) → Ω → X :=
    Sum.elim (fun i => B (e (.inl i)))
      (Sum.elim (fun i => B (e (.inr i))) (fun i => Z (g i)))
  refine ⟨D,?_,?_,?_,?_⟩
  · rintro (i | i | i)
    · exact hb _
    · exact hb _
    · exact append_law (append_law ha hv) hx (g i)
  · intro i
    have hin : Function.Injective (fun j : Fin m => e (.inl (i,j))) := by
      intro p q h
      exact (Prod.mk.inj (Sum.inl.inj (e.injective h))).2
    exact hib.precomp hin
  · exact hib.precomp (e.injective.comp Sum.inr_injective)
  · intro w
    have he₁ := e.sum_comp (fun i => F (B i w))
    rw [Fintype.sum_sum_type] at he₁
    have he₂ := g.sum_comp (fun i => F (Z i w))
    unfold Z at he₂
    rw [append_sum,append_sum] at he₂
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change (∑ i, F (B (e (.inl i)) w)) +
      ((∑ i, F (B (e (.inr i)) w)) + ∑ i, F (Z (g i) w)) = _
    rw [← add_assoc,he₁,he₂,he]
    abel

end ConvexMix.Group

namespace ConvexMix.Body
open ConvexMix.Group
variable {d n : ℕ} (K : Body d)
local notation "E" => (EuclideanSpace ℝ (Fin d))
variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
  {t : Measure K.K} {C : ℝ}

/-- A history at height zero. Reserve all eight batches and the eight
terminal candidates before any coupling at higher levels is performed. -/
theorem make_base (S : Sized d n) (hC : 3 ≤ C) (j : Fin 512)
    (h : K.InitialGroup L t C S j) :
    ∃ N, Nonempty (K.Base L t (d/16384) C S j N) := by
  obtain ⟨Ω,mΩ,P,U,V,R,hΩ,hP,hu,hi,hv,_,hr,u,W,hw,hloc,hind,hcount⟩ := h
  obtain ⟨D,hd,hb,hy,heq⟩ := assign_slots rfl (S.reserve j) hu hi hv hr (K.white L)
  let score : Ω → E := fun w => ∑ i, K.white L (D i w)
  have hf : Measurable (K.white L) :=
    L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)
  have hm : Measurable score :=
    Finset.univ.measurable_fun_sum (fun i _ => hf.comp (hd i).1)
  let N : K.History t (d/16384) := {
    Ω := Ω, meas := mΩ, borel := hΩ, P := P, prob := hP, score := score, hm := hm,
    U := fun i k => D (.inl (i,k)), Y := fun k => D (.inr (.inl k)),
    uLaw := fun _ _ => hd _, uInd := hb, yLaw := fun _ => hd _, yInd := hy }
  have hs : score = ∑ k, W k := by
    funext w
    rw [Finset.sum_apply]
    exact (heq w).trans (hw w)
  have hbound : (u : ℝ) ≤ C*(d:ℝ)^(1/2:ℝ) :=
    hcount.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  exact ⟨N,⟨⟨D,hd,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,u,W,hs,hloc,hind,hbound⟩⟩⟩

end ConvexMix.Body
