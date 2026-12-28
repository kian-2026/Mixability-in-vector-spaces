import Port435
import CrossMoves
import LeafProduct
import Mathlib.Probability.Kernel.Representation

open MeasureTheory ProbabilityTheory Set Filter Topology Metric unitInterval
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Group

variable {A H X Y : Type*} [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] {m : ℕ}
    {η : Measure A} {P : Measure H} [IsProbabilityMeasure η] [IsProbabilityMeasure P]
    {t : Measure X} [IsProbabilityMeasure t]

def seeds (m : ℕ) : Measure (Fin m → I) :=
  Measure.pi fun _ => volume

instance seeds_prob (m : ℕ) : IsProbabilityMeasure (seeds m) := by
  unfold seeds
  infer_instance

omit [IsProbabilityMeasure η] in
theorem real_prod_measure {s : Set (A × H)} (hs : MeasurableSet s) :
    (η.prod P).real s = ∫ x, P.real (Prod.mk x ⁻¹' s) ∂η := by
  rw [Measure.real_def,Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Eventually.of_forall (fun _ => measure_lt_top _ _))).symm

theorem seed_coord (i : Fin m) : MeasurePreserving (fun u : Fin m → I => u i)
    (seeds m) volume :=
  measurePreserving_eval (fun _ : Fin m => (volume : Measure I)) i

omit [IsProbabilityMeasure t] in
theorem seeded_coord {R : Fin m → H → X} (hR : ∀ i, Measurable (R i))
    (i : Fin m) (ht : P.map (R i) = t) :
    MeasurePreserving (fun z : H × (Fin m → I) => (R i z.1,z.2 i))
      (P.prod (seeds m)) (t.prod volume) :=
  (show MeasurePreserving (R i) P t from ⟨hR i,ht⟩).prod (seed_coord i)

/-- Attaching independent uniforms to designated iid points preserves
independence of the pairs. Other coordinates of H may be arbitrarily
dependent on the designated points. -/
theorem seeded_indep {R : Fin m → H → X} (hR : ∀ i, Measurable (R i))
    (hi : iIndepFun R P) :
    iIndepFun (fun i (z : H × (Fin m → I)) => (R i z.1,z.2 i)) (P.prod (seeds m)) := by
  let Z := fun i (z : H × (Fin m → I)) => (R i z.1,z.2 i)
  have hz (i : Fin m) : Measurable (Z i) :=
    ((hR i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hz i).aemeasurable)]
  symm
  apply Measure.pi_eq
  intro s hs
  let C := (fun z i => Z i z) ⁻¹' univ.pi s
  let J := fun i (x : X) => Prod.mk x ⁻¹' s i
  let f := fun i (x : X) => (volume : Measure I).real (J i x)
  have hC : MeasurableSet C :=
    (MeasurableSet.univ_pi hs).preimage (Measurable.of_eval hz)
  have hf (i : Fin m) : Measurable (f i) :=
    (measurable_measure_prodMk_left (ν := volume) (hs i)).ennreal_toReal
  have hprod (x : H) : (seeds m).real (Prod.mk x ⁻¹' C) = ∏ i, f i (R i x) := by
    have he : Prod.mk x ⁻¹' C = univ.pi (fun i => J i (R i x)) := by
      ext u
      simp [C,Z,J,Set.mem_pi]
    rw [he,seeds,Measure.real_def,Measure.pi_pi,ENNReal.toReal_prod]
    rfl
  rw [Measure.map_apply (Measurable.of_eval hz) (MeasurableSet.univ_pi hs)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (fun _ _ => measure_ne_top _ _))).mp
  rw [ENNReal.toReal_prod]
  change (P.prod (seeds m)).real C = _
  rw [real_prod_measure hC]
  simp_rw [hprod]
  rw [hi.integral_fun_prod_comp (fun i => (hR i).aemeasurable)
    (fun i => (hf i).aestronglyMeasurable)]
  refine Finset.prod_congr rfl ?_
  intro i _
  have he : (P.prod (seeds m)).map (Z i) = (P.map (R i)).prod (volume : Measure I) :=
    (seeded_coord (P := P) hR i rfl).map_eq
  rw [he,← integral_map (hR i).aemeasurable (hf i).aestronglyMeasurable]
  exact (real_prod_measure (η := P.map (R i)) (P := volume) (hs i)).symm

/-- Fix the opposite side and redraw this entire side, including the
independent seeds. -/
def fixedFirst (P : Measure H) (z : A × H) : Measure (A × H) :=
  P.map (Prod.mk z.1)

theorem fixedFirst_dis [MeasurableSingletonClass A] :
    Disintegrates (η.prod P) (fixedFirst P) := by
  intro f hf
  have hi := hf.integral_prod_left
  have hp : MeasurePreserving Prod.fst (η.prod P) η := measurePreserving_fst
  have he : ∀ z : A × H, (∫ u, f u ∂fixedFirst P z) = ∫ u, f (z.1,u) ∂P :=
    fun z => (measurableEmbedding_prodMk_left z.1).integral_map _
  simp_rw [he]
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  rw [integral_prod f hf]
  have heq := integral_map (μ := η.prod P) measurable_fst.aemeasurable
    (f := fun a => ∫ u, f (a,u) ∂P) (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rwa [hp.map_eq] at heq


omit [MeasurableSpace Y] [IsProbabilityMeasure P] in
theorem fixedFirst_const [MeasurableSingletonClass A] (v : A → Y) (z : A × H) :
    ∀ᵐ u ∂fixedFirst P z, v u.1 = v z.1 := by
  filter_upwards [ae_map_mem_range (μ := P) (f := Prod.mk z.1)
    (measurableEmbedding_prodMk_left z.1).measurableSet_range measurable_prodMk_left.aemeasurable] with u hu
  obtain ⟨x,rfl⟩ := hu
  rfl

theorem indep_map {g : H → A} (hg : Measurable g) {Z : Fin m → A → X}
    (hz : ∀ j, Measurable (Z j)) (h : iIndepFun (fun j => Z j ∘ g) P) :
    iIndepFun Z (P.map g) := by
  have := ConvexMix.probability_map hg.aemeasurable (μ := P)
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hz i).aemeasurable),
    Measure.map_map (Measurable.of_eval hz) hg]
  simp_rw [Measure.map_map (hz _) hg]
  exact h.map_fun_eq_pi_map (fun i => ((hz i).comp hg).aemeasurable)

variable {W : Type*} [MeasurableSpace W] {κ : Kernel (W × X) X}
  [IsMarkovKernel κ] {f : W × X → I → X}

/-- A single draw keeps the old point in the first coordinate. -/
def draw (f : W × X → I → X) (a : W) (z : X × I) : X × X :=
  (z.1,f (a,z.1) z.2)

theorem draw_meas (hf : Measurable (Function.uncurry f)) (a : W) :
    Measurable (draw f a) :=
  measurable_fst.prodMk (hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

theorem draw_law (hf : Measurable (Function.uncurry f))
    (hk : ∀ a, volume.map (f a) = κ a) (a : W) :
    (t.prod (volume : Measure I)).map (draw f a) =
      t.compProd (κ.comap (Prod.mk a) measurable_prodMk_left) := by
  ext s hs
  rw [Measure.map_apply (draw_meas hf a) hs,
    Measure.prod_apply (hs.preimage (draw_meas hf a)),Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [Kernel.comap_apply,← hk]
  have hm : Measurable (f (a,x)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hm (hs.preimage measurable_prodMk_left)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {F : X → E} {δ r : ℝ} {μ : Measure X}

def rollout (R : Fin m → H → X × I) (v : A → W) (f : W × X → I → X)
    (j : Fin m) (z : A × H) := draw f (v z.1) (R j z.2)

theorem rollout_meas {R : Fin m → H → X × I} (hR : ∀ i, Measurable (R i))
    {v : A → W} (hv : Measurable v) (hf : Measurable (Function.uncurry f))
    (j : Fin m) : Measurable (rollout R v f j) := by
  have h : Measurable (fun z : A × H => R j z.2) := (hR j).comp measurable_snd
  exact h.fst.prodMk (hf.comp (((hv.comp measurable_fst).prodMk h.fst).prodMk h.snd))

omit [BorelSpace E] [MeasurableSpace E] in
/-- This statement permits arbitrary other data on both sides.
The designated points and the fresh seeds need only be iid in their own
marginal. The target may be any measurable function of the other side. -/
theorem rollout_cross [MeasurableSingletonClass A]
    {R : Fin m → H → X × I} (hR : ∀ i, Measurable (R i))
    (hi : iIndepFun R P) (ht : ∀ i, P.map (R i) = t.prod (volume : Measure I))
    {v : A → E} {a : A → W} (ha : Measurable a)
    (hf : Measurable (Function.uncurry f)) (hk : ∀ z, volume.map (f z) = κ z)
    (hl : ∀ x, OneMove μ t F δ r ((m:ℝ)⁻¹ • v x)
      (t.compProd (κ.comap (Prod.mk (a x)) measurable_prodMk_left))) :
    Cross (η.prod P) μ t F δ r (rollout R a f) (fun w => v w.1) (fixedFirst P) := by
  have hz := rollout_meas hR ha hf
  refine ⟨hz,fixedFirst_dis,Eventually.of_forall ?_⟩
  intro w
  refine ⟨indep_map measurable_prodMk_left hz ?_,fixedFirst_const v w,?_⟩
  · exact hi.comp (fun _ => draw f (a w.1)) (fun _ => draw_meas hf _)
  · intro j
    have hmap : (fixedFirst P w).map (rollout R a f j) =
        t.compProd (κ.comap (Prod.mk (a w.1)) measurable_prodMk_left) := by
      rw [fixedFirst,Measure.map_map (hz j) measurable_prodMk_left]
      change P.map (draw f (a w.1) ∘ R j) = _
      rw [← Measure.map_map (draw_meas hf _) (hR j),ht]
      exact draw_law hf hk _
    rw [hmap]
    exact hl w.1


variable [StandardBorelSpace X] [MeasurableSingletonClass A] {R : ℝ}

omit [MeasurableSingletonClass A] in
/-- The product sample space, with one independent uniform seed per
designated point. Projection leaves the entire old joint law unchanged. -/
theorem forget_seeds :
    MeasurePreserving (fun z : A × (H × (Fin m → I)) => (z.1,z.2.1))
      (η.prod (P.prod (seeds m))) (η.prod P) :=
  (MeasurePreserving.id η).prod measurePreserving_fst

/-- Given a geometric shift kernel, apply one independent draw to each
old point, keeping all other coordinates of the two old groups. -/
theorem batch_cross
    {Y : Fin m → H → X} (hm : ∀ j, Measurable (Y j))
    (hi : iIndepFun Y P) (ht : ∀ j, P.map (Y j) = t)
    {v : A → E} (hv : Measurable v) (hcap : ∀ x, ‖(m:ℝ)⁻¹ • v x‖ ≤ R)
    (K : Kernel ((closedBall (0:E) R) × X) X) [IsMarkovKernel K]
    (hK : ∀ w, OneMove μ t F δ r w.val
      (t.compProd (K.comap (Prod.mk w) measurable_prodMk_left))) :
    ∃ Z : Fin m → A × (H × (Fin m → I)) → X × X,
      (∀ i z, (Z i z).1 = Y i z.2.1) ∧
      Cross (η.prod (P.prod (seeds m))) μ t F δ r Z (fun w => v w.1)
        (fixedFirst (P.prod (seeds m))) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure t
  obtain ⟨f,hf,hk⟩ := K.exists_measurable_map_eq_unitInterval
  let a := fun x => (⟨(m:ℝ)⁻¹ • v x,show (m:ℝ)⁻¹ • v x ∈ closedBall (0:E) R by
    rw [mem_closedBall,dist_zero_right]
    exact hcap x⟩ : closedBall (0:E) R)
  have ha : Measurable a := (measurable_const.smul hv).subtype_mk
  let Z₀ := fun i (z : H × (Fin m → I)) => (Y i z.1,z.2 i)
  have hz (i : Fin m) : MeasurePreserving (Z₀ i) (P.prod (seeds m)) (t.prod volume) :=
    seeded_coord hm i (ht i)
  exact ⟨rollout Z₀ a f,fun _ _ => rfl,
    rollout_cross (fun i => (hz i).measurable) (seeded_indep hm hi)
      (fun i => (hz i).map_eq) ha hf hk (fun x => hK (a x))⟩

/-- Specialization with no kernel supplied. The old and new coordinates
are in the original metric space, and all displacement bounds use F. -/
theorem batch_from_expansion [MetricSpace X] [BorelSpace X] [CompactSpace X]
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    {a b ψ ρ : ℝ} (hf : Continuous F) (hin : Function.Injective F)
    (hz : (∫ x, F x ∂μ) = 0) (ha : 0 < a) (hψ : 0 < ψ) (hρ : 0 < ρ)
    (hR : 0 < R) (hsmall : 8*R ≤ a*ρ^3)
    (he : Shift.ImageExpansion μ F ψ (8*ψ*R/(a*ρ^3))) (hb : Band μ a b t)
    (hproj : ∀ u : E →L[ℝ] ℝ, ρ^2 ≤ μ.real {x | u (F x) ≤ -ρ * ‖u‖})
    {Y : Fin m → H → X} (hm : ∀ j, Measurable (Y j))
    (hi : iIndepFun Y P) (ht : ∀ j, P.map (Y j) = t)
    {v : A → E} (hv : Measurable v) (hcap : ∀ x, ‖(m:ℝ)⁻¹ • v x‖ ≤ R) :
    ∃ Z : Fin m → A × (H × (Fin m → I)) → X × X,
      (∀ i z, (Z i z).1 = Y i z.2.1) ∧
      Cross (η.prod (P.prod (seeds m))) μ t F (4*R/ρ^3) (8*ψ*R/(a*ρ^3)) Z
        (fun w => v w.1) (fixedFirst (P.prod (seeds m))) := by
  obtain ⟨K,hK,hL⟩ := oneMove_kernel hf hin hz ha hψ hρ hR hsmall he hb hproj
  exact batch_cross hm hi ht hv hcap K hL


section Swap

variable [MeasurableSingletonClass H]

def fixedSecond (η : Measure A) (z : A × H) : Measure (A × H) :=
  η.map (fun x => (x,z.2))

omit [MeasurableSingletonClass A] in
theorem fixedSecond_dis :
    Disintegrates (η.prod P) (fixedSecond η) := by
  intro f hf
  have hi := hf.integral_prod_right
  have hp : MeasurePreserving Prod.snd (η.prod P) P := measurePreserving_snd
  have he : ∀ z : A × H, (∫ u, f u ∂fixedSecond η z) = ∫ u, f (u,z.2) ∂η :=
    fun z => (measurableEmbedding_prod_mk_right z.2).integral_map _
  simp_rw [he]
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  rw [integral_prod_symm f hf]
  have heq := integral_map (μ := η.prod P) measurable_snd.aemeasurable
    (f := fun a => ∫ u, f (u,a) ∂η) (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rwa [hp.map_eq] at heq

omit [MeasurableSingletonClass A] [StandardBorelSpace X] [BorelSpace E]
    [MeasurableSpace E] [IsProbabilityMeasure t] in
theorem Cross.swap {Z : Fin m → H × A → X × X} {v : H → E}
    (h : Cross (P.prod η) μ t F δ r Z (fun z => v z.1) (fixedFirst η)) :
    Cross (η.prod P) μ t F δ r (fun j z => Z j z.swap)
      (fun z => v z.2) (fixedSecond η) := by
  have hm (j : Fin m) : Measurable (fun z : A × H => Z j z.swap) :=
    (h.meas j).comp measurable_swap
  refine ⟨hm,fixedSecond_dis,?_⟩
  have hc := h.cond
  rw [← Measure.prod_swap] at hc
  filter_upwards [ae_of_ae_map measurable_swap.aemeasurable hc] with w hw
  have he : fixedSecond η w = (fixedFirst η w.swap).map Prod.swap := by
    rw [fixedFirst,Measure.map_map measurable_swap measurable_prodMk_left]
    rfl
  rw [he]
  have := hw.1.isProbabilityMeasure
  refine ⟨indep_map measurable_swap hm hw.1,?_,?_⟩
  · have hh := ae_map_mem_range (μ := η) (f := fun x => (x,w.2))
      (measurableEmbedding_prod_mk_right w.2).measurableSet_range measurable_prodMk_right.aemeasurable
    rw [← he]
    filter_upwards [hh] with u hu
    obtain ⟨x,rfl⟩ := hu
    rfl
  · intro j
    rw [Measure.map_map (hm j) measurable_swap]
    exact hw.2.2 j

/-- Simultaneous cross-corrections on independent pre-merge groups.
Each target is computed before either update. The two resulting arrays
may be dependent, and both are defined on the very same sample space. -/
theorem bilateral_cross
    {Y : Fin m → A → X} (hy : ∀ j, Measurable (Y j))
    (iy : iIndepFun Y η) (ty : ∀ j, η.map (Y j) = t)
    {Z : Fin m → H → X} (hz : ∀ j, Measurable (Z j))
    (iz : iIndepFun Z P) (tz : ∀ j, P.map (Z j) = t)
    {v : A → E} (hv : Measurable v) (hcap : ∀ x, ‖(m:ℝ)⁻¹ • v x‖ ≤ R)
    {u : H → E} (hu : Measurable u) (hcap' : ∀ x, ‖(m:ℝ)⁻¹ • u x‖ ≤ R)
    (K : Kernel ((closedBall (0:E) R) × X) X) [IsMarkovKernel K]
    (hK : ∀ w, OneMove μ t F δ r w.val
      (t.compProd (K.comap (Prod.mk w) measurable_prodMk_left))) :
    ∃ L T : Fin m → (A × (Fin m → I)) × (H × (Fin m → I)) → X × X,
      (∀ j w, (L j w).1 = Y j w.1.1) ∧ (∀ j w, (T j w).1 = Z j w.2.1) ∧
      Cross ((η.prod (seeds m)).prod (P.prod (seeds m))) μ t F δ r L
        (fun w => u w.2.1) (fixedSecond (η.prod (seeds m))) ∧
      Cross ((η.prod (seeds m)).prod (P.prod (seeds m))) μ t F δ r T
        (fun w => v w.1.1) (fixedFirst (P.prod (seeds m))) := by
  obtain ⟨L,hL,cL⟩ := batch_cross (η := P.prod (seeds m)) hy iy ty
    (hu.comp measurable_fst) (fun x => hcap' x.1) K hK
  obtain ⟨T,hT,cT⟩ := batch_cross (η := η.prod (seeds m)) hz iz tz
    (hv.comp measurable_fst) (fun x => hcap x.1) K hK
  exact ⟨fun j w => L j w.swap,T,fun j w => hL j w.swap,hT,Cross.swap cL,cT⟩

end Swap


end ConvexMix.Group

namespace ConvexMix.Group

open scoped ProbabilityTheory

variable {A H : Type*} [MeasurableSpace A] [MeasurableSpace H]
    {η : Measure A} {P : Measure H} [IsProbabilityMeasure η] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure η] in
/-- A Markov kernel preserving a probability measure integrates back
to that measure on all integrable tests. -/
theorem dis_of_stationary {K : Kernel A A} (h : K ∘ₘ η = η) :
    Disintegrates η K := by
  intro f hf
  have he : (K ∘ₖ Kernel.const Unit η) () = η := by
    rw [Kernel.comp_apply,Kernel.const_apply,h]
  have hi : Integrable f ((K ∘ₖ Kernel.const Unit η) ()) := he.symm ▸ hf
  have h₁ := hi.integral_comp
  have h₂ := Kernel.integral_comp hi
  rw [he] at h₂
  exact ⟨h₁,h₂⟩

theorem stationary_of_dis {K : Kernel A A} [IsMarkovKernel K]
    (h : Disintegrates η K) : K ∘ₘ η = η := by
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.bind_apply hs K.aemeasurable,← integral_toReal
    (K.measurable_coe hs).aemeasurable (Eventually.of_forall (fun _ => measure_lt_top _ _))]
  exact (h.event hs).2.symm

theorem fixedFirst_markov (P : Measure H) [IsProbabilityMeasure P] :
    ∃ K : Kernel (A × H) (A × H), IsMarkovKernel K ∧ ∀ w, K w = fixedFirst P w := by
  refine ⟨(Kernel.deterministic Prod.fst measurable_fst).prod
    (Kernel.const (A × H) P),inferInstance,?_⟩
  intro w
  rw [Kernel.prod_apply,Kernel.deterministic_apply,Kernel.const_apply,Measure.dirac_prod]
  rfl

theorem fixedSecond_markov (η : Measure A) [IsProbabilityMeasure η] :
    ∃ K : Kernel (A × H) (A × H), IsMarkovKernel K ∧ ∀ w, K w = fixedSecond η w := by
  refine ⟨(Kernel.const (A × H) η).prod
    (Kernel.deterministic Prod.snd measurable_snd),inferInstance,?_⟩
  intro w
  rw [Kernel.prod_apply,Kernel.deterministic_apply,Kernel.const_apply,Measure.prod_dirac]
  rfl

omit [IsProbabilityMeasure η] [IsProbabilityMeasure P] in
theorem comp_comap {Z : Type*} [MeasurableSpace Z] {π : H → A}
    (hp : MeasurePreserving π P η) (K : Kernel A Z) :
    K.comap π hp.measurable ∘ₘ P = K ∘ₘ η := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have he := lintegral_map (μ := P) (K.measurable_coe hs) hp.measurable
  rw [hp.map_eq] at he
  exact he.symm

variable [StandardBorelSpace A] [StandardBorelSpace H]

/-- Lift a conditional resampling kernel along a law-preserving
projection. The first step resamples the old variables, and the
posterior samples the remaining variables consistently with them. -/
theorem lift_resampling {π : H → A} (hp : MeasurePreserving π P η)
    {K : Kernel A A} [IsMarkovKernel K] (h : Disintegrates η K) :
    ∃ J : Kernel H H, IsMarkovKernel J ∧ Disintegrates P J ∧
      ∀ᵐ w ∂P, (J w).map π = K (π w) := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure η
  have : Nonempty H := nonempty_of_isProbabilityMeasure P
  let L := condDistrib id π P
  have hl : L ∘ₘ η = P := by
    have he := condDistrib_comp_map hp.measurable.aemeasurable aemeasurable_id (μ := P)
    rwa [hp.map_eq,Measure.map_id] at he
  have hs : K ∘ₘ η = η := stationary_of_dis h
  have hm : L.map π =ᵐ[η] Kernel.id := by
    have ht := condDistrib_comp (μ := P) hp.measurable.aemeasurable
      aemeasurable_id hp.measurable
    have hu := condDistrib_self (μ := P) hp.measurable.aemeasurable
    rw [hp.map_eq] at ht hu
    exact ht.symm.trans hu
  have hc : ∀ᵐ a ∂η, ∀ᵐ b ∂K a, (L.map π) b = Kernel.id b := by
    apply Measure.ae_ae_of_ae_comp
    rw [hs]
    exact hm
  refine ⟨(L ∘ₖ K).comap π hp.measurable,inferInstance,dis_of_stationary ?_,?_⟩
  · rw [comp_comap hp,← Measure.comp_assoc,hs,hl]
  rw [← hp.map_eq] at hc
  filter_upwards [ae_of_ae_map hp.measurable.aemeasurable hc] with w hw
  rw [Kernel.comap_apply,Kernel.comp_apply,Measure.map_comp _ L hp.measurable,
    Measure.comp_congr hw,Measure.id_comp]


variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    {π : H → A}

omit [StandardBorelSpace A] [StandardBorelSpace H] [IsProbabilityMeasure η] in
theorem pull_indep (hp : MeasurePreserving π P η)
    {Y : Fin m → A → X} (hy : ∀ i, Measurable (Y i)) (hi : iIndepFun Y η) :
    iIndepFun (fun i => Y i ∘ π) P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hy i).comp hp.measurable).aemeasurable)]
  have hu (i : Fin m) : P.map (Y i ∘ π) = η.map (Y i) := by
    rw [← Measure.map_map (hy i) hp.measurable,hp.map_eq]
  simp_rw [hu]
  have he := hi.map_fun_eq_pi_map (fun i => (hy i).aemeasurable)
  rw [← he,← hp.map_eq,Measure.map_map (Measurable.of_eval hy) hp.measurable]
  rfl

/-- Earlier corrections survive an arbitrary later enlargement of the
sample space that preserves the old joint law. -/
theorem Cross.pull {K : Kernel A A} [IsMarkovKernel K]
    {Y : Fin m → A → X × X} {v : A → E} {F : X → E} {δ r : ℝ}
    {μ t : Measure X} (h : Cross η μ t F δ r Y v K) (hp : MeasurePreserving π P η) :
    ∃ J : Kernel H H, IsMarkovKernel J ∧
      Cross P μ t F δ r (fun i => Y i ∘ π) (v ∘ π) J := by
  obtain ⟨J,hJ,hd,he⟩ := lift_resampling hp h.dis
  have hc := h.cond
  rw [← hp.map_eq] at hc
  refine ⟨J,hJ,fun i => (h.meas i).comp hp.measurable,hd,?_⟩
  filter_upwards [he,ae_of_ae_map hp.measurable.aemeasurable hc] with w hw hq
  have hj : MeasurePreserving π (J w) (K (π w)) := ⟨hp.measurable,hw⟩
  refine ⟨pull_indep hj h.meas hq.1,?_,?_⟩
  · have hv := hq.2.1
    rw [← hw] at hv
    exact ae_of_ae_map hp.measurable.aemeasurable hv
  · intro i
    rw [← Measure.map_map (h.meas i) hp.measurable,hw]
    exact hq.2.2 i

/-- Version for explicitly given conditional laws represented by a
Markov kernel, including fixedFirst and fixedSecond. -/
theorem Cross.pull_of_kernel {Q : A → Measure A}
    {Y : Fin m → A → X × X} {v : A → E} {F : X → E} {δ r : ℝ}
    {μ t : Measure X} (h : Cross η μ t F δ r Y v Q) (hp : MeasurePreserving π P η)
    (hk : ∃ K : Kernel A A, IsMarkovKernel K ∧ ∀ w, K w = Q w) :
    ∃ J : Kernel H H, IsMarkovKernel J ∧
      Cross P μ t F δ r (fun i => Y i ∘ π) (v ∘ π) J := by
  obtain ⟨K,hK,hk⟩ := hk
  rw [← funext hk] at h
  exact h.pull hp


section Terminal

variable {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    {β : Measure B} [IsProbabilityMeasure β] {t : Measure X}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Extraction of untouched terminal candidates. The ambient sample
may already contain extra randomizations and all prior moves. -/
theorem last_from_projection {p : H → A × B} (hp : MeasurePreserving p P (η.prod β))
    {Y : Fin 8 → B → X} (hy : ∀ i, Measurable (Y i)) (hi : iIndepFun Y β)
    (ht : ∀ i, β.map (Y i) = t) (v : A → E) :
    ∃ J : Kernel H H, IsMarkovKernel J ∧ Disintegrates P J ∧
      ∀ᵐ w ∂P, iIndepFun (fun i u => Y i (p u).2) (J w) ∧
        (∀ᵐ u ∂J w, v (p u).1 = v (p w).1) ∧
        ∀ j, (J w).map (fun u => Y j (p u).2) = t := by
  obtain ⟨K,hK,hk⟩ := fixedFirst_markov (A := A) β
  have hd : Disintegrates (η.prod β) K := by
    rw [funext hk]
    exact fixedFirst_dis
  obtain ⟨J,hJ,hdis,hp'⟩ := lift_resampling hp hd
  refine ⟨J,hJ,hdis,?_⟩
  filter_upwards [hp'] with w hw
  rw [hk] at hw
  have hm : MeasurePreserving (fun u => (p u).2) (J w) β := by
    refine ⟨hp.measurable.snd,?_⟩
    change (J w).map (Prod.snd ∘ p) = β
    rw [← Measure.map_map measurable_snd hp.measurable,hw,fixedFirst,
      Measure.map_map measurable_snd measurable_prodMk_left]
    exact Measure.map_id
  refine ⟨pull_indep hm hy hi,?_,?_⟩
  · have hv := fixedFirst_const (P := β) v (p w)
    rw [← hw] at hv
    exact ae_of_ae_map hp.measurable.aemeasurable hv
  · intro j
    have h := Measure.map_map (hy j) hm.measurable (μ := J w)
    rw [hm.map_eq,ht] at h
    exact h.symm

end Terminal
end ConvexMix.Group
