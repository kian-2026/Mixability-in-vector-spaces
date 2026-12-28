import ScheduleGaussian
import KLSBridge
import SteinFlow

/-!
# Coupling rows of unequal lengths through a common Gaussian

The hypothesis is the one-row Gaussian approximation for the standardized
sum. The disintegrations, product marginals, second moments and combined
cost are proved here. No independence of the two row errors is assumed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Schedule.Gaussian
open ConvexMix.Group

variable {d l k m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "γ" => stdGaussian E

/-- The first assertion of the row lemma, divided by the row length.
The coupling only concerns the normalized sum and a standard Gaussian. -/
def RowApprox (ν : Measure E) (m : ℕ) : Prop :=
  ∃ π : Measure (E × E), IsProbabilityMeasure π ∧
    π.fst = (Stein.iid ν m).map normalizedSum ∧ π.snd = γ ∧
    (∫ z, ‖z.1 - z.2‖^2 ∂π) ≤ 0.59^2*d/m

/-- Strict slack allows direct use of the infimum defining transport cost. -/
theorem rowApprox_of_transport {ν : Measure E}
    (h : transportSq ((Stein.iid ν m).map normalizedSum) γ <
        (↑(0.59^2*d/m : ℝ) : EReal)) : RowApprox ν m := by
  unfold transportSq at h
  obtain ⟨π, hπ⟩ := iInf_lt_iff.mp h
  obtain ⟨⟨hp, h₁, h₂, _⟩, he⟩ := iInf_lt_iff.mp hπ
  exact ⟨π, hp, h₁, h₂, (EReal.coe_lt_coe_iff.mp he).le⟩

/-- Real-valued L² norm dictionary on the common coupling space. -/
private theorem norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → E}
    (h : MemLp R 2 P) : ‖h.toLp R‖^2 = ∫ w, ‖R w‖^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem two_rows_l2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y G : Ω → E}
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1)
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hg : MemLp G 2 P)
    (hG : (∫ w, ‖G w‖^2 ∂P) = d)
    (hX : (∫ w, ‖X w‖^2 ∂P) = (l:ℝ)*d) (hY : (∫ w, ‖Y w‖^2 ∂P) = (k:ℝ)*d)
    (eX : (∫ w, ‖X w - Real.sqrt l • G w‖^2 ∂P) ≤ 0.59^2*d)
    (eY : (∫ w, ‖Y w + Real.sqrt k • G w‖^2 ∂P) ≤ 0.59^2*d) :
    (∫ w, ‖X w + Y w‖^2 ∂P)/4 ≤ 0.35*d := by
  have h := two_rows (hx.toLp _) (hy.toLp _) (hg.toLp _)
    (l := l) (k := k) (d := d) (by exact_mod_cast hl) (by exact_mod_cast hk) hdiff
    ((norm_sq hg).trans hG) ((norm_sq hx).trans hX) ((norm_sq hy).trans hY)
    (by rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub, norm_sq]; exact eX)
    (by rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add, norm_sq]; exact eY)
  rw [← MemLp.toLp_add, norm_sq] at h
  exact h

private theorem trace_square {ν : Measure E} (hm : MemLp (fun z => z) 2 ν)
    (h : ∀ u : E, (∫ x, ⟪u,x⟫^2 ∂ν) = ‖u‖^2) :
    (∫ x, ‖x‖^2 ∂ν) = d := by
  have he (x : E) : ‖x‖^2 = ∑ i, ⟪Stein.axis i,x⟫^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Stein.axis, EuclideanSpace.inner_single_left]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (hm.const_inner (𝕜 := ℝ) (Stein.axis i)).integrable_sq)]
  simp [h, Stein.axis]

theorem gaussian_second_moment : (∫ x, ‖x‖^2 ∂γ) = d :=
  trace_square Stein.gauss_mem Stein.gauss_sq

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem int_law {P : Measure X} {Q : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hf : Measurable f) (he : P.map f = Q) (hg : Measurable g) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  rw [← he, integral_map hf.aemeasurable hg.aestronglyMeasurable]

/-- Glue possibly different row spaces over opposite values of one Gaussian. -/
theorem opposite_rows [StandardBorelSpace X] [StandardBorelSpace Y]
    (Q : Measure (E × X)) (R : Measure (E × Y)) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (hQ : Q.fst = γ) (hR : R.fst = γ) :
    ∃ P : Measure (E × X × Y), IsProbabilityMeasure P ∧
      P.map (fun z => (z.1, z.2.1)) = Q ∧ P.map (fun z => (-z.1, z.2.2)) = R := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure Q.snd
  have : Nonempty Y := nonempty_of_isProbabilityMeasure R.snd
  let neg : E × Y → E × Y := fun p => (-p.1,p.2)
  have hn : Measurable neg := measurable_fst.neg.prodMk measurable_snd
  let S := R.map neg
  have : IsProbabilityMeasure S := ConvexMix.probability_map hn.aemeasurable
  have hS : S.fst = γ := by
    have he : S.fst = R.fst.map Neg.neg := by
      unfold S
      rw [Measure.fst, Measure.map_map measurable_fst hn, Measure.fst,
        Measure.map_map measurable_neg measurable_fst]
      rfl
    rw [he, hR]
    exact stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hi : S.map neg = R := by
    unfold S
    rw [Measure.map_map hn hn, show neg ∘ neg = id from by ext <;> simp [neg], Measure.map_id]
  let P := (stdGaussian E).compProd (Q.condKernel.prod S.condKernel)
  have ha : P.map (fun z => (z.1,z.2.1)) = Q := by
    change P.map (Prod.map id Prod.fst) = Q
    unfold P
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod,
      ← hQ, Measure.disintegrate]
  have hb : P.map (fun z => (z.1,z.2.2)) = S := by
    change P.map (Prod.map id Prod.snd) = S
    unfold P
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod,
      ← hS, Measure.disintegrate]
  refine ⟨P, inferInstance, ha, ?_⟩
  rw [← hb, Measure.map_map hn (by fun_prop)] at hi
  exact hi


variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → EuclideanSpace ℝ (Fin d)}

private theorem row_map (hf : Measurable F) (m : ℕ) :
    MeasurePreserving (fun x : Fin m → X => fun i => F (x i))
      (Measure.pi (fun _ : Fin m => μ)) (Stein.iid (μ.map F) m) :=
  ⟨Measurable.of_eval (fun i => hf.comp (measurable_pi_apply i)),
    Measure.pi_map_pi (f := fun _ => F) (fun _ => hf.aemeasurable)⟩

/-- A product row retains its full law after disintegrating the sum coupling.
The Gaussian factor stays standard, and the cost is rescaled by m. -/
theorem lift_row (hf : Measurable F) (hm : 1 ≤ m) (ha : RowApprox (μ.map F) m) :
    ∃ Q : Measure (E × (Fin m → X)), IsProbabilityMeasure Q ∧
      Q.fst = γ ∧ Q.snd = Measure.pi (fun _ : Fin m => μ) ∧
      (∫ z, ‖rowSum F z.2 - Real.sqrt m • z.1‖^2 ∂Q) ≤ 0.59^2*d := by
  obtain ⟨π, hp, h₁, h₂, he⟩ := ha
  have ht := row_map (μ := μ) hf m
  let s := fun x : Fin m → X => normalizedSum (fun i => F (x i))
  have hs : Measurable s := Stein.sum_cont.measurable.comp ht.measurable
  have hx : π.fst = (Measure.pi (fun _ : Fin m => μ)).map s := by
    rw [h₁, ← ht.map_eq, Measure.map_map Stein.sum_cont.measurable ht.measurable]
    rfl
  obtain ⟨Q, hQ, hμ, hg, hπ⟩ := lift_statistic _ hs π hx
  refine ⟨Q, hQ, hg.trans h₂, hμ, ?_⟩
  have heq := int_law (g := fun p : E × E => ‖p.1-p.2‖^2)
    ((hs.comp measurable_snd).prodMk measurable_fst) hπ (by fun_prop)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hscale (z : E × (Fin m → X)) :
      ‖rowSum F z.2 - Real.sqrt m • z.1‖^2 = (m:ℝ)*‖s z.2 - z.1‖^2 := by
    have hrow : Real.sqrt m • s z.2 = rowSum F z.2 := by
      unfold s normalizedSum rowSum
      rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hm').ne']
    rw [← hrow, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm'.le]
  simp_rw [hscale, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (heq.le.trans he) hm'.le).trans
  rw [mul_div_cancel₀ _ hm'.ne']

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- The norm squared of a full independent sum, with its original sample space. -/
theorem row_second_moment (hf : Continuous F) (hi : Geometry.Iso μ F)
    (hz : (∫ x, F x ∂μ) = 0) (hm : 1 ≤ m) :
    (∫ x, ‖rowSum F x‖^2 ∂Measure.pi (fun _ : Fin m => μ)) = (m:ℝ)*d := by
  have ht := row_map (μ := μ) hf.measurable m
  have hν : IsProbabilityMeasure (μ.map F) := ConvexMix.probability_map hf.aemeasurable
  have hv : MemLp (fun x => x) 2 (μ.map F) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hf.aemeasurable).mpr
      (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hνz : (∫ x, x ∂μ.map F) = 0 := by
    rw [integral_map (f := fun x => x) hf.aemeasurable continuous_id.aestronglyMeasurable]
    exact hz
  have hq : (∫ x, ‖x‖^2 ∂μ.map F) = d := by
    apply trace_square hv
    intro u
    simp_rw [real_inner_comm _ u]
    exact (Transport.push_iso hf.measurable hi).all_sq u
  have hsum : (∫ x, ‖∑ i, x i‖^2 ∂Stein.iid (μ.map F) m) = (m:ℝ)*d := by
    cases m with
    | zero => omega
    | succ n => rw [Stein.total_variance hv hνz n, hq]
  exact (int_law (g := fun x : Fin m → E => ‖∑ i, x i‖^2)
    ht.measurable ht.map_eq (by fun_prop)).trans hsum


/-- Transfer an oriented coupling to the common probability space, including
the L² hypotheses needed by the row identity. -/
private theorem pull_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (E × (Fin m → X))} {G : Ω → E} {R : Ω → Fin m → X}
    (hf : Continuous F) (hi : Geometry.Iso μ F) (hz : (∫ x, F x ∂μ) = 0) (hm : 1 ≤ m)
    (hg : Measurable G) (hr : Measurable R) (he : P.map (fun z => (G z,R z)) = Q)
    (hq₁ : Q.fst = γ) (hq₂ : Q.snd = Measure.pi (fun _ : Fin m => μ))
    (hc : (∫ z, ‖rowSum F z.2 - Real.sqrt m • z.1‖^2 ∂Q) ≤ 0.59^2*d) :
    P.map G = γ ∧ P.map R = Measure.pi (fun _ : Fin m => μ) ∧
      MemLp (fun z => rowSum F (R z)) 2 P ∧
      (∫ z, ‖rowSum F (R z)‖^2 ∂P) = (m:ℝ)*d ∧
      (∫ z, ‖rowSum F (R z) - Real.sqrt m • G z‖^2 ∂P) ≤ 0.59^2*d := by
  have h₁ : P.map G = γ := by
    rw [← he, Measure.fst, Measure.map_map measurable_fst (hg.prodMk hr)] at hq₁
    exact hq₁
  have h₂ : P.map R = Measure.pi (fun _ : Fin m => μ) := by
    rw [← he, Measure.snd, Measure.map_map measurable_snd (hg.prodMk hr)] at hq₂
    exact hq₂
  have hsum : Continuous (rowSum (h := m) F) := by unfold rowSum; fun_prop
  have hmem : MemLp (rowSum F) 2 (Measure.pi (fun _ : Fin m => μ)) :=
    hsum.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨h₁, h₂, hmem.comp_measurePreserving (show MeasurePreserving R P _ from ⟨hr,h₂⟩),
    ?_, ?_⟩
  · exact (int_law (g := fun x => ‖rowSum F x‖^2) hr h₂
      (hsum.norm.pow 2).measurable).trans (row_second_moment hf hi hz hm)
  · exact (int_law (g := fun p : E × (Fin m → X) => ‖rowSum F p.2 - Real.sqrt m • p.1‖^2)
      (hg.prodMk hr) he (by fun_prop)).le.trans hc

/-- Coupling theorem on the original row spaces, including unequal lengths.
Each marginal law is the genuine product of its prescribed length. -/
theorem coupled_rows [StandardBorelSpace X] (hf : Continuous F)
    (hi : Geometry.Iso μ F) (hz : (∫ x, F x ∂μ) = 0)
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1)
    (hal : RowApprox (μ.map F) l) (hak : RowApprox (μ.map F) k) :
    ∃ P : Measure ((Fin l → X) × (Fin k → X)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => μ) ∧ P.snd = Measure.pi (fun _ : Fin k => μ) ∧
      (∫ z, ‖rowSum F z.1 + rowSum F z.2‖^2 ∂P)/4 ≤ 0.35*d := by
  obtain ⟨Q, hQ, hQ₁, hQ₂, eQ⟩ := lift_row hf.measurable (by omega : 1 ≤ l) hal
  obtain ⟨R, hR, hR₁, hR₂, eR⟩ := lift_row hf.measurable (by omega : 1 ≤ k) hak
  obtain ⟨P, hP, hP₁, hP₂⟩ := opposite_rows Q R hQ₁ hR₁
  obtain ⟨hG, hX, mx, hx, ex⟩ := pull_row (P := P) (G := Prod.fst) (R := fun z => z.2.1)
    hf hi hz (by omega : 1 ≤ l) measurable_fst (by fun_prop) hP₁ hQ₁ hQ₂ eQ
  obtain ⟨_, hY, my, hy, ey⟩ := pull_row (P := P) (G := fun z => -z.1) (R := fun z => z.2.2)
    hf hi hz (by omega : 1 ≤ k) measurable_fst.neg (by fun_prop) hP₂ hR₁ hR₂ eR
  have mg : MemLp Prod.fst 2 P :=
    Stein.gauss_mem.comp_measurePreserving (show MeasurePreserving Prod.fst P _ from
      ⟨measurable_fst, hG⟩)
  have hg := (int_law (g := fun z : E => ‖z‖^2) measurable_fst hG (by fun_prop)).trans
    gaussian_second_moment
  simp only [smul_neg, sub_neg_eq_add] at ey
  have hc := two_rows_l2 hl hk hdiff mx my mg hg hx hy ex ey
  refine ⟨P.map Prod.snd, ConvexMix.probability_map measurable_snd.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst measurable_snd]
    exact hX
  · rw [Measure.snd, Measure.map_map measurable_snd measurable_snd]
    exact hY
  · have hm : Measurable (fun p : (Fin l → X) × (Fin k → X) =>
        ‖rowSum F p.1 + rowSum F p.2‖^2) :=
      (((rowSum_measurable hf.measurable).comp measurable_fst).add
        ((rowSum_measurable hf.measurable).comp measurable_snd)).norm.pow_const 2
    rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
    exact hc

end ConvexMix.Schedule.Gaussian

namespace ConvexMix.Body

open ConvexMix.Group ConvexMix.Schedule.Gaussian
variable {d l k : ℕ} (K : Body d) (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The second assertion of the two-row lemma from a strict bound on the
transport cost of one normalized sum. The output has no Gaussian coordinate. -/
theorem couple_white_rows (hi : Geometry.Iso K.uniform (K.white L))
    (hl : 2000 ≤ l) (hk : 2000 ≤ k) (hdiff : |(l:ℝ)-k| ≤ 1)
    (h : ∀ m : ℕ, 2000 ≤ m →
      transportSq ((Stein.iid (K.uniform.map (K.white L)) m).map normalizedSum)
        (stdGaussian E) < (↑(0.59^2*d/m : ℝ) : EReal)) :
    ∃ P : Measure ((Fin l → K.K) × (Fin k → K.K)), IsProbabilityMeasure P ∧
      P.fst = Measure.pi (fun _ : Fin l => K.uniform) ∧
      P.snd = Measure.pi (fun _ : Fin k => K.uniform) ∧
      (∫ z, ‖rowSum (K.white L) z.1 + rowSum (K.white L) z.2‖^2 ∂P)/4 ≤ 0.35*d := by
  have : CompactSpace K.K := isCompact_iff_compactSpace.mp K.compact
  have hc : Continuous (K.white L) :=
    L.continuous.comp (continuous_subtype_val.sub continuous_const)
  have hz : (∫ x, K.white L x ∂K.uniform) = 0 := by
    have he := (K.kls_admissible L hi).isotropic.2.1
    rwa [integral_map (f := fun x => x) hc.aemeasurable
      continuous_id.aestronglyMeasurable] at he
  exact coupled_rows hc hi hz hl hk hdiff
    (rowApprox_of_transport (h l hl)) (rowApprox_of_transport (h k hk))

end ConvexMix.Body
