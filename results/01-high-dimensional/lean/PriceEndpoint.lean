import PriceRows
import AnchorTailPrice

/-!
# The explicit theorem with the remaining candidate and anchor estimates exposed

These are conditional endpoints. Neither assumes price separation, choice
of a tilted law, the cutoff integral, an event entropy bound, a feasible
schedule, a final scalar budget or the existence of a balanced coupling.
-/
open MeasureTheory Filter
set_option autoImplicit false
noncomputable section
namespace ConvexMix.Body
open ConvexMix.Schedule ConvexMix.AnchorTail
variable {n d D : ℕ} {P F B C : ℝ} {K : Body d}

/-- Two local geometric inputs for the tail lemma. The radius function
may depend on the body, and the pointwise bounds are only required a.e. -/
def AnchorEstimates (K : Body d) (P : ℝ) : Prop :=
  ∃ r : K.K → ℝ, Measurable r ∧ Concentrated K.uniform r d P ∧
    ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ f, K.NormalizedPrice n f →
      ∀ᵐ x ∂K.uniform, Bound d (r x) (max (-f x) 0) ((K.atRay (n-1) x)⁻¹)

/-- Stochastic input for the main rows. The plan is supplied by the
deterministic construction. The price and tilted law are supplied by
separation and duality. The sample must use a common event for all rows. -/
def FourRowEstimates (K : Body d) (P : ℝ) (D : ℕ) (F B C : ℝ) : Prop :=
  ∀ n : ℕ, d+1 ≤ n → n ≤ 2*d+1 → ∀ s : RowPlan P D F B C n,
    ∀ f, K.NormalizedPrice n f → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    ∀ σ, K.TiltedPrice f u σ → Nonempty (K.FourRowSample s f u)

/-- The scalar PriceStep now follows from the geometric and stochastic
inputs. In particular, this proves the implication separately for every
choice of the segment endpoints and failure envelope. -/
theorem price_step_of_samples (hr : Range d P) (hD : 0 < D) (hd : D ≤ d)
    (hF : 0 ≤ F) (hB : 0 < B) (hC : 0 ≤ C)
    (plans : ∀ n ≥ D, Nonempty (RowPlan P D F B C n))
    (anchors : K.AnchorEstimates P) (rows : K.FourRowEstimates P D F B C) :
    PriceStep K.coords K.uniform P D F C B := by
  intro n hn hn' h
  obtain ⟨f,hf⟩ := normalized_separator (by omega : 0 < n) h
  obtain ⟨u,hu,hu',σ,hσ⟩ := tilted_price hf
  obtain ⟨s⟩ := plans n (by omega)
  obtain ⟨A⟩ := rows n hn hn' s f hf u hu hu' σ hσ
  obtain ⟨r,hm,ht,hb⟩ := anchors
  have he := truncated K hr hn hm hf.1 ht (hb n hn hn' f hf)
  refine ⟨u,hu,hu',?_⟩
  intro b Q p L hub _ hQ _ hp₀ hp hp' hL
  exact sample_budget hD hd hn hr.consts.1.le hF hB hC hf hu hu' A he b Q p L hub hQ hp₀ hp hp' hL

/-- Explicit endpoint for the P = 14 schedule. -/
theorem balanced9000_of_samples (K : Body d) (hd : 9000 ≤ d)
    (anchors : K.AnchorEstimates 14)
    (rows : K.FourRowEstimates 14 9000 0.27 673.9 1.8127) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  have step := price_step_of_samples (Or.inl ⟨hd,rfl⟩ : Range d 14)
    (by norm_num : 0 < (9000:ℕ)) hd (by norm_num) (by norm_num) (by norm_num)
    plan9000 anchors rows
  exact K.realize (explicit9000 K.coords K.uniform hd (fun _ => step) hn)

/-- Explicit endpoint for the P = 25 schedule. -/
theorem balanced14000_of_samples (K : Body d) (hd : 14000 ≤ d)
    (anchors : K.AnchorEstimates 25)
    (rows : K.FourRowEstimates 25 14000 0.24 992.7 1.8654) (hn : d+1 ≤ n) :
    K.Balanced n K.uniform := by
  have step := price_step_of_samples (Or.inr ⟨hd,rfl⟩ : Range d 25)
    (by norm_num : 0 < (14000:ℕ)) hd (by norm_num) (by norm_num) (by norm_num)
    plan14000 anchors rows
  exact K.realize (explicit14000 K.coords K.uniform hd (fun _ => step) hn)

end ConvexMix.Body
