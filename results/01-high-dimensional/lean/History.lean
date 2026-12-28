import MergeStep
import InitialGroup
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Group
abbrev Positions {d n : ℕ} (S : Sized d n) (m : ℕ) (j : Fin 512) :=
  (Fin 8 × Fin m) ⊕ Fin 8 ⊕ Fin (2*S.col j + S.extra j - (8*m+8))
abbrev Original {d n : ℕ} (S : Sized d n) (m : ℕ) := Σ j, Positions S m j
end ConvexMix.Group

namespace ConvexMix.Body
open ConvexMix.Group
variable {d n : ℕ} (K : Body d)
local notation "E" => EuclideanSpace ℝ (Fin d)

structure History (t : Measure K.K) (m : ℕ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  [borel : StandardBorelSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  score : Ω → E
  hm : Measurable score
  U : Fin 8 → Fin m → Ω → K.K
  Y : Fin 8 → Ω → K.K
  uLaw : ∀ i k, Measurable (U i k) ∧ P.map (U i k) = t
  uInd : ∀ i, iIndepFun (U i) P
  yLaw : ∀ k, Measurable (Y k) ∧ P.map (Y k) = t
  yInd : iIndepFun Y P

attribute [instance] History.meas History.borel History.prob

variable (L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (t : Measure K.K) (m : ℕ) (C : ℝ)

structure Base (S : Sized d n) (j : Fin 512) (N : K.History t m) where
  x : Positions S m j → N.Ω → K.K
  law : ∀ k, Measurable (x k) ∧ N.P.map (x k) = t
  batch : ∀ i k, x (.inl (i,k)) = N.U i k
  cand : ∀ k, x (.inr (.inl k)) = N.Y k
  total : ∀ w, (∑ k, K.white L (x k w)) = N.score w
  init : ∃ (u : ℕ) (W : Fin u → N.Ω → E),
    N.score = ∑ k, W k ∧ (∀ k, LocalPair N.P (W k) d C) ∧
    iIndepFun W N.P ∧ (u:ℝ) ≤ C*(d:ℝ)^(1/2:ℝ)

structure Edge (i : Fin 8) (A B N : K.History t m) where
  left : N.Ω → A.Ω
  right : N.Ω → B.Ω
  pl : MeasurePreserving left N.P A.P
  pr : MeasurePreserving right N.P B.P
  Uleft : ∀ h k w, N.U h k w = A.U h k (left w)
  Yleft : ∀ k w, N.Y k w = A.Y k (left w)
  Z : Bool → Fin m → N.Ω → K.K × K.K
  zleft : ∀ k w, (Z false k w).1 = A.U i k (left w)
  zright : ∀ k w, (Z true k w).1 = B.U i k (right w)
  cross : ∀ b : Bool, ∃ (δ r : ℝ) (Q : Kernel N.Ω N.Ω), IsMarkovKernel Q ∧
    Cross N.P K.uniform t (K.white L) δ r (Z b)
      (fun w => aim (radius d i.val) (if b then A.score (left w) else B.score (right w))) Q ∧
    δ ≤ C*(d:ℝ)^(-(1/8:ℝ)) ∧
    (2*r)^2 ≤ C*Real.log (2*d) * radius d i.val ^ 2 / (d:ℝ)^2
  update : ∀ w, N.score w = A.score (left w) + B.score (right w) +
    displacement (K.white L) (Z false) w + displacement (K.white L) (Z true) w

structure Tower (S : Sized d n) where
  N : ℕ → ℕ → K.History t m
  base : ∀ j : Fin 512, K.Base L t m C S j (N 0 j.val)
  edge : ∀ i : Fin 8, ∀ j : ℕ, K.Edge L t m C i (N i.val (2*j)) (N i.val (2*j+1)) (N (i.val+1) j)
end ConvexMix.Body
