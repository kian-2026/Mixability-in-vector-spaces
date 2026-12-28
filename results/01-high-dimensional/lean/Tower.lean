import History

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Body

open ConvexMix.Group

variable {d n m : ℕ} (K : Body d)
    (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {t : Measure K.K} {C : ℝ}

private theorem preserve_law {A H X : Type} [MeasurableSpace A]
    [MeasurableSpace H] [MeasurableSpace X] {P : Measure H} {η : Measure A}
    {s : Measure X} {p : H → A} {Y : A → X} (hp : MeasurePreserving p P η)
    (hy : Measurable Y ∧ η.map Y = s) :
    Measurable (Y ∘ p) ∧ P.map (Y ∘ p) = s := by
  refine ⟨hy.1.comp hp.measurable,?_⟩
  rw [← Measure.map_map hy.1 hp.measurable,hp.map_eq,hy.2]

private theorem displacement_meas {Ω : Type} [MeasurableSpace Ω]
    {Z : Fin m → Ω → K.K × K.K} (hZ : ∀ j, Measurable (Z j)) :
    Measurable (displacement (K.white L) Z) := by
  have hf : Continuous (K.white L) := L.continuous.comp
    (continuous_subtype_val.sub continuous_const)
  exact Finset.measurable_fun_sum _ (fun i _ =>
    (hf.measurable.comp (hZ i).snd).sub (hf.measurable.comp (hZ i).fst))

/-- Both children remain available through law-preserving projections.
The original reserves of the leftmost leaf remain recorded, even for
earlier levels whose changes have already gone into the score. -/
theorem make_edge (hmerge : K.MergeStep L t m C) (i : Fin 8)
    (A B : K.History t m) :
    ∃ N, Nonempty (K.Edge L t m C i A B N) := by
  obtain ⟨δ,r,hδ,hr,h⟩ := hmerge i.val i.isLt
  obtain ⟨hp,U,V,Q,R,hQ,hR,_,_,hu,hv,hc,hd⟩ :=
    h A.Ω B.Ω A.P B.P (A.U i) (B.U i) A.score B.score
      (fun j => (A.uLaw i j).1) (A.uInd i) (fun j => (A.uLaw i j).2)
      (fun j => (B.uLaw i j).1) (B.uInd i) (fun j => (B.uLaw i j).2) A.hm B.hm
  let l := fun w : MergeSpace A.Ω B.Ω m => w.1.1
  let k := fun w : MergeSpace A.Ω B.Ω m => w.2.1
  have pl := (measurePreserving_fst (μ := A.P) (ν := B.P)).comp hp
  have pr := (measurePreserving_snd (μ := A.P) (ν := B.P)).comp hp
  let N : K.History t m := {
    Ω := MergeSpace A.Ω B.Ω m
    P := mergeLaw A.P B.P m
    score := fun w => A.score (l w) + B.score (k w) +
      displacement (K.white L) U w + displacement (K.white L) V w
    hm := (((A.hm.comp pl.measurable).add (B.hm.comp pr.measurable)).add
      (K.displacement_meas L hc.meas)).add (K.displacement_meas L hd.meas)
    U := fun a j => A.U a j ∘ l
    Y := fun j => A.Y j ∘ l
    uLaw := fun a j => preserve_law pl (A.uLaw a j)
    uInd := fun a => pull_indep pl (fun j => (A.uLaw a j).1) (A.uInd a)
    yLaw := fun j => preserve_law pl (A.yLaw j)
    yInd := pull_indep pl (fun j => (A.yLaw j).1) A.yInd }
  refine ⟨N,⟨⟨l,k,pl,pr,fun _ _ _ => rfl,fun _ _ => rfl,
    (fun b => if b then V else U),hu,hv,?_,fun _ => rfl⟩⟩⟩
  intro b
  cases b with
  | false => exact ⟨δ,r,Q,hQ,hc,hδ,hr⟩
  | true => exact ⟨δ,r,R,hR,hd,hδ,hr⟩

/-- A total array is convenient because the layout uses natural-number
indices. Only levels zero through eight and the active widths matter.
Outside them the bottom array is periodic, and higher levels keep the left child. -/
theorem make_tower (S : Sized d n)
    (hbase : ∀ j, ∃ N, Nonempty (K.Base L t m C S j N))
    (hmerge : K.MergeStep L t m C) : Nonempty (K.Tower L t m C S) := by
  classical
  choose bottom hbottom using hbase
  let node := fun (i : ℕ) (A B : K.History t m) =>
    if hi : i < 8 then (K.make_edge L hmerge ⟨i,hi⟩ A B).choose else A
  let T := Nat.rec (motive := fun _ => ℕ → K.History t m)
    (fun j => bottom ⟨j%512,Nat.mod_lt _ (by decide)⟩)
    (fun i prev j => node i (prev (2*j)) (prev (2*j+1)))
  refine ⟨⟨T,?_,?_⟩⟩
  · intro j
    apply Classical.choice
    change Nonempty (K.Base L t m C S j (bottom ⟨j.val%512,Nat.mod_lt _ (by decide)⟩))
    have hj : (⟨j.val%512,Nat.mod_lt _ (by decide)⟩ : Fin 512) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [hj]
    exact hbottom j
  · intro i j
    apply Classical.choice
    change Nonempty (K.Edge L t m C i _ _
      (node i.val (T i.val (2*j)) (T i.val (2*j+1))))
    dsimp only [node]
    rw [dite_eq_left i.isLt]
    exact (K.make_edge L hmerge i _ _).choose_spec

end ConvexMix.Body
