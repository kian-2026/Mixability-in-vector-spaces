import Survival
open MeasureTheory Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace ConvexMix.BM
variable {d : ℕ}
local notation "V" => (Fin d → ℝ)

/-- Twice the total mesh length, rounded down in each coordinate. -/
def rank (ε : ℝ) (l u : V) := ∑ i, ⌊2*(u i-l i)/ε⌋₊

theorem rank_le {l u m v : V} {ε : ℝ} (he : 0 < ε) (h : l ≤ m) (h' : v ≤ u) :
    rank ε m v ≤ rank ε l u :=
  Finset.sum_le_sum fun i _ => Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [h i,h' i]) he.le)

theorem rank_lt {l u m v : V} {ε : ℝ} (he : 0 < ε) (h : l ≤ m) (h' : v ≤ u)
    (i : Fin d) (hpos : m i ≤ v i) (hl : v i - m i + ε / 2 ≤ u i - l i) :
    rank ε m v < rank ε l u := by
  refine Finset.sum_lt_sum (fun j _ => Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [h j,h' j]) he.le)) ⟨i,Finset.mem_univ _,?_⟩
  rw [Nat.floor_lt (div_nonneg (by linarith) he.le)]
  have hx : 2*(v i-m i)/ε+1 ≤ 2*(u i-l i)/ε := by
    rw [div_add_one he.ne']
    exact div_le_div_of_nonneg_right (by linarith) he.le
  linarith [Nat.lt_floor_add_one (2*(u i-l i)/ε)]

/-- The weights split linearly if both bodies are cut in the same mass ratio. -/
theorem scale_prod {a b p x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p)
    (hs : a+b=1) : (p*x)^a * (p*y)^b = p*(x^a*y^b) := by
  rw [Real.mul_rpow hp hx, Real.mul_rpow hp hy,mul_mul_mul_comm,
    ← Real.rpow_add' hp (by rw [hs]; norm_num),hs,Real.rpow_one]
end ConvexMix.BM
