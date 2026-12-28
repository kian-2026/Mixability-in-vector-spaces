import RowTranscript
import TerminalStep

/-!
# Attaching the last two proposals to a row history

The first proposal sees the preceding history. The second also sees
the first proposal, so the decision to leave the second input untouched
after an earlier success is predictable. These two slots each cost one.
-/

open MeasureTheory Set Filter ProbabilityTheory Metric
open scoped ProbabilityTheory ENNReal
set_option autoImplicit false
noncomputable section

namespace ConvexMix.Schedule

namespace Forecast
variable {H X : Type} [MeasurableSpace H] [MeasurableSpace X]
    (Q : Measure H) [IsProbabilityMeasure Q] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : H × X → X) (hf : Measurable f)

private def predictFresh : ProbabilityTheory.Kernel H X :=
  (ProbabilityTheory.Kernel.id ×ₖ ProbabilityTheory.Kernel.const H μ).map f

private theorem predictFresh_apply (h : H) (hm : Measurable f) :
    predictFresh μ f h = μ.map (f ∘ Prod.mk h) := by
  rw [predictFresh,ProbabilityTheory.Kernel.map_apply _ hm,ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.id_apply,ProbabilityTheory.Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]

private theorem predictFresh_markov (hm : Measurable f) :
    IsMarkovKernel (predictFresh μ f) :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _ hm

private theorem predictFresh_law (hm : Measurable f) :
    (Q.prod μ).map (fun p => (p.1,f p)) =
      ((Q.prod μ).map Prod.fst).compProd (predictFresh μ f) := by
  have := predictFresh_markov μ f hm
  rw [measurePreserving_fst.map_eq]
  ext S hS
  rw [Measure.map_apply (measurable_fst.prodMk hm) hS,
    Measure.prod_apply (hS.preimage (measurable_fst.prodMk hm)),Measure.compProd_apply hS]
  refine lintegral_congr fun h => ?_
  rw [predictFresh_apply μ f h hm,Measure.map_apply (hm.comp measurable_prodMk_left)
    (hS.preimage measurable_prodMk_left)]
  rfl

/-- A deterministic operation on the history and one independent
input, with the full unit budget for its change of density. -/
def fresh (hb : ∀ h, Band μ 0 2 (μ.map (f ∘ Prod.mk h))) : Forecast μ (Q.prod μ) where
  A := H
  mA := inferInstance
  view := Prod.fst
  read := measurable_fst
  output := f
  meas := hf
  predict := predictFresh μ f
  markov := predictFresh_markov μ f hf
  cost := fun _ => 1
  measurable_cost := measurable_const
  bounds := fun _ => ⟨zero_le_one,le_rfl⟩
  band := by
    intro h
    rw [predictFresh_apply μ f h hf,sub_self,one_add_one_eq_two]
    exact hb h
  law := predictFresh_law Q μ f hf

def useFresh {V : Type} [MeasurableSpace V] (g : V → X → X)
    (hg : Measurable (fun p : V × X => g p.1 p.2))
    (hb : ∀ v, Band μ 0 2 (μ.map (g v))) {w : H → V} (hw : Measurable w) :
    Forecast μ (Q.prod μ) :=
  fresh Q μ (fun p => g (w p.1) p.2)
    (hg.comp ((hw.comp measurable_fst).prodMk measurable_snd)) (fun h => hb (w h))

end Forecast

namespace Transcript
variable {d : ℕ} {K : Body d} {L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {v : Ω → EuclideanSpace ℝ (Fin d)}
    {xs : List ℝ} {t u : ℝ}
    (T : Transcript K.uniform (K.white L) ρ v xs t u)
local notation "E" => EuclideanSpace ℝ (Fin d)

abbrev finalQ := T.Q.prod (K.uniform.prod K.uniform)

def inherited (i : Fin xs.length) : Forecast K.uniform T.finalQ :=
  (T.slot i).pull measurePreserving_fst

theorem residual_m (hv : Measurable v) : Measurable T.residual :=
  T.residual_measurable
    (L.continuous.measurable.comp (measurable_subtype_coe.sub measurable_const)) hv

private def terminalSlot {H : Type} [MeasurableSpace H]
    (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] E) (t : ℝ) (Q : Measure H)
    [IsProbabilityMeasure Q] {w : H → E} (hw : Measurable w) :
    Forecast K.uniform (Q.prod K.uniform) :=
  Forecast.useFresh Q K.uniform (K.finish L t) (K.finish_measurable L t)
    (K.finish_band L t) hw

private theorem firstProj :
    MeasurePreserving (fun p : T.H × K.K × K.K => (p.1,p.2.1))
      T.finalQ (T.Q.prod K.uniform) :=
  (MeasurePreserving.id T.Q).prod measurePreserving_fst

private theorem secondProj :
    MeasurePreserving (fun p : T.H × K.K × K.K => ((p.1,p.2.1),p.2.2))
      T.finalQ ((T.Q.prod K.uniform).prod K.uniform) :=
  MeasurePreserving.symm _ (measurePreserving_prodAssoc _ _ _)

def penultimate (hv : Measurable v) : Forecast K.uniform T.finalQ :=
  (terminalSlot K L t T.Q (T.residual_m hv)).pull T.firstProj

def remaining (p : T.H × K.K) : E := K.remainder L t (T.residual p.1) p.2

theorem remaining_m (hv : Measurable v) : Measurable T.remaining :=
  (K.remainder_measurable L t).comp
    (((T.residual_m hv).comp measurable_fst).prodMk measurable_snd)

def last (hv : Measurable v) : Forecast K.uniform T.finalQ :=
  (terminalSlot K L t (T.Q.prod K.uniform) (T.remaining_m hv)).pull T.secondProj

def miss : Set (T.H × K.K × K.K) :=
  {p | K.remainder L t (K.remainder L t (T.residual p.1) p.2.1) p.2.2 ≠ 0}

theorem miss_measurable (hv : Measurable v) : MeasurableSet T.miss :=
  K.terminal_failure_random_measurable L t (T.residual_m hv)

theorem finalRecord (hv : Measurable v)
    (hunit : ball (0:E) 1 ⊆ (fun x => L (x - K.centroid)) '' K.K)
    (ht : 0 < t) (hdt : (d:ℝ)*t ≤ 1) :
    Record xs u (T.finalQ.real T.miss)
      (∑ i, ∫ p, (T.inherited i).bill p ∂T.finalQ) := by
  have he (i : Fin xs.length) : (∫ p, (T.inherited i).bill p ∂T.finalQ) =
      ∫ h, (T.slot i).bill h ∂T.Q := (T.slot i).pull_bill measurePreserving_fst
  simp_rw [he]
  exact T.record.lower (K.terminal_failure_random L hunit ht hdt (T.residual_m hv))


variable (hv : Measurable v)

theorem inherited_output (i : Fin xs.length) (p : T.H × K.K × K.K) :
    (T.inherited i).output p = T.output i p.1 := rfl

theorem penultimate_output (p : T.H × K.K × K.K) :
    (T.penultimate hv).output p = K.finish L t (T.residual p.1) p.2.1 := rfl

theorem last_output (p : T.H × K.K × K.K) :
    (T.last hv).output p = K.finish L t (K.remainder L t (T.residual p.1) p.2.1) p.2.2 := rfl

@[simp] theorem penultimate_bill (p : T.H × K.K × K.K) :
    (T.penultimate hv).bill p = 1 := rfl

@[simp] theorem last_bill (p : T.H × K.K × K.K) :
    (T.last hv).bill p = 1 := rfl

theorem inherited_past (i : Fin xs.length) :
    (T.inherited i).past = MeasurableSpace.comap Prod.fst (T.slot i).past :=
  (T.slot i).pull_past measurePreserving_fst

theorem penultimate_past :
    (T.penultimate hv).past = MeasurableSpace.comap Prod.fst T.mH := rfl

theorem last_past :
    (T.last hv).past = MeasurableSpace.comap
      (fun p : T.H × K.K × K.K => (p.1,p.2.1)) inferInstance := rfl

theorem inherited_le_penultimate (i : Fin xs.length) :
    (T.inherited i).past ≤ (T.penultimate hv).past := by
  rw [T.inherited_past,T.penultimate_past]
  exact MeasurableSpace.comap_mono (T.slot i).sub

theorem penultimate_le_last : (T.penultimate hv).past ≤ (T.last hv).past := by
  have h : Measurable[(T.last hv).past]
      (fun p : T.H × K.K × K.K => (p.1,p.2.1)) := (T.last hv).observed
  exact (measurable_fst.comp h).comap_le

theorem last_seen_input :
    Measurable[(T.last hv).past] (fun p : T.H × K.K × K.K => p.2.1) := by
  have h : Measurable[(T.last hv).past]
      (fun p : T.H × K.K × K.K => (p.1,p.2.1)) := (T.last hv).observed
  exact measurable_snd.comp h

theorem last_seen_output : Measurable[(T.last hv).past] (T.penultimate hv).output := by
  have h : Measurable[(T.last hv).past]
      (fun p : T.H × K.K × K.K => (p.1,p.2.1)) := (T.last hv).observed
  exact (terminalSlot K L t T.Q (T.residual_m hv)).meas.comp h

theorem final_sum (p : T.H × K.K × K.K) (hs : p ∉ T.miss) :
    (∑ i, (K.white L ((T.inherited i).output p) - K.white L (T.input i p.1))) +
      (K.white L ((T.penultimate hv).output p) - K.white L p.2.1) +
      (K.white L ((T.last hv).output p) - K.white L p.2.2) = v (T.start p.1) := by
  have h : K.remainder L t (K.remainder L t (T.residual p.1) p.2.1) p.2.2 = 0 :=
    not_ne_iff.mp hs
  simp only [T.inherited_output,T.penultimate_output,T.last_output]
  rw [Body.remainder,sub_eq_zero] at h
  rw [← h,Body.remainder,residual]
  abel

end Transcript
end ConvexMix.Schedule
