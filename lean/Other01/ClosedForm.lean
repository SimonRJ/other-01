import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Other01.Chain

/-!
# Proposition 5.3: the closed form of `D(m, n)`

For `m ≥ n ≥ 1`, `12 D(m, n) = n (3m² + n² - 4)` when `m + n` is even and
`12 D(m, n) = n (3m² + n² - 1)` when `m + n` is odd.
-/

open Finset

namespace Miura

/-- `∑_{i < m} |i - p|`. -/
def colAbs (m p : ℕ) : ℕ := ∑ i ∈ range m, ((i : ℤ) - p).natAbs

/-- `p(p+1) + (m-1-p)(m-p)`, twice the column sum for `p ≤ m`. -/
def colT (m p : ℕ) : ℤ := (p : ℤ) * (p + 1) + ((m : ℤ) - 1 - p) * (m - p)

lemma two_mul_colAbs_low (p : ℕ) : ∀ m, m ≤ p → 2 * (colAbs m p : ℤ) = m * (2 * p - m + 1) := by
  intro m
  induction m with
  | zero => intro _; simp [colAbs]
  | succ m ih =>
    intro h
    have e : colAbs (m + 1) p = colAbs m p + ((m : ℤ) - p).natAbs := by
      simp [colAbs, sum_range_succ]
    rw [e, Nat.cast_add, mul_add, ih (by omega)]
    have : (((m : ℤ) - p).natAbs : ℤ) = p - m := by omega
    rw [this]; push_cast; ring

lemma two_mul_colAbs (p : ℕ) : ∀ m, p ≤ m → 2 * (colAbs m p : ℤ) = colT m p := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rw [two_mul_colAbs_low p p le_rfl, colT]; ring
  | succ m hpm ih =>
    have e : colAbs (m + 1) p = colAbs m p + ((m : ℤ) - p).natAbs := by
      simp [colAbs, sum_range_succ]
    rw [e, Nat.cast_add, mul_add, ih]
    have : (((m : ℤ) - p).natAbs : ℤ) = m - p := by omega
    rw [this, colT, colT]; push_cast; ring

lemma poly_sum (x M : ℤ) (n : ℕ) :
    3 * ∑ r ∈ range n, ((x + r) * (x + r + 1) + (M - 1 - x - r) * (M - x - r)) =
      3 * M ^ 2 * n - 3 * M * n ^ 2 - 6 * M * n * x + 2 * n ^ 3 + 6 * n ^ 2 * x +
        6 * n * x ^ 2 - 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- The median `d*` of the antidiagonal values attains the dispersion. -/
lemma Dmn_eq_spread {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) :
    Dmn m n = spread (antidiag m n) (dstar m n) := by
  have hm : 1 ≤ m := by omega
  have hr : ∀ v, (0 : ℤ) ≤ antidiag m n v ∧ antidiag m n v ≤ 0 + ((m + n - 2 : ℕ) : ℤ) := by
    intro v; unfold antidiag; have := v.1.isLt; have := v.2.isLt
    constructor <;> omega
  have hds := dstar_le m n hnm hn
  rw [Dmn, disp_eq_levelSum _ 0 (m + n - 2) hr,
    spread_eq_sum _ 0 (m + n - 2) hr _ (by omega) (by unfold dstar; omega), levelSum]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [subCount_antidiag]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [hcard]
  have hsym := Bb_symm m n hm hn (t + 1) (by omega)
  have hle := Bb_le m n (t + 1)
  by_cases h : (0 : ℤ) + t < dstar m n
  · rw [if_pos h]
    have : Bb m n (t + 1) ≤ Bb m n (m + n - 1 - (t + 1)) :=
      Bb_mono m n (by unfold dstar at h; omega)
    unfold wt; omega
  · rw [if_neg h]
    have : Bb m n (m + n - 1 - (t + 1)) ≤ Bb m n (t + 1) :=
      Bb_mono m n (by unfold dstar at h; omega)
    unfold wt; omega

lemma spread_eq_colAbs {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) :
    spread (antidiag m n) (dstar m n) = ∑ j ∈ range n, colAbs m (dstar m n - j) := by
  have hds := dstar_le m n hnm hn
  have hds' := le_dstar m n hnm hn
  unfold spread antidiag
  rw [Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range (fun j => colAbs m (dstar m n - j))]
  apply sum_congr rfl
  intro j _
  have hj := j.isLt
  unfold colAbs
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((i : ℤ) - ((dstar m n - j.val : ℕ) : ℤ)).natAbs) m]
  apply sum_congr rfl
  intro i _
  dsimp only
  congr 1; omega

lemma two_mul_spread {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) :
    2 * (spread (antidiag m n) (dstar m n) : ℤ) =
      ∑ r ∈ range n, colT m (dstar m n - (n - 1) + r) := by
  have hds := dstar_le m n hnm hn
  have hds' := le_dstar m n hnm hn
  rw [spread_eq_colAbs hnm hn, Nat.cast_sum, mul_sum]
  rw [sum_congr rfl (fun j hj => two_mul_colAbs (dstar m n - j) m (by omega))]
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro r hr; rw [mem_range] at hr
  congr 1; omega

/-- Proposition 5.3 (closed form for `D`), for `m ≥ n ≥ 1`. -/
theorem Dmn_closed_form {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) :
    12 * (Dmn m n : ℤ) =
      n * (3 * m ^ 2 + n ^ 2 - 4 + 3 * (if (m + n) % 2 = 1 then 1 else 0)) := by
  have h2 := two_mul_spread hnm hn
  have hp := poly_sum ((dstar m n - (n - 1) : ℕ) : ℤ) m n
  have hc : ∑ r ∈ range n, colT m (dstar m n - (n - 1) + r) =
      ∑ r ∈ range n, ((((dstar m n - (n - 1) : ℕ) : ℤ) + r) *
          (((dstar m n - (n - 1) : ℕ) : ℤ) + r + 1) +
        ((m : ℤ) - 1 - ((dstar m n - (n - 1) : ℕ) : ℤ) - r) *
          ((m : ℤ) - ((dstar m n - (n - 1) : ℕ) : ℤ) - r)) := by
    apply sum_congr rfl; intro r _; unfold colT; push_cast; ring
  rw [← hc, ← h2] at hp
  rw [Dmn_eq_spread hnm hn]
  have hds := dstar_le m n hnm hn
  have hds' := le_dstar m n hnm hn
  split_ifs with hpar
  · -- `m + n` odd: `m = n + 2a + 1`, `x = a + 1`
    obtain ⟨a, ha⟩ : ∃ a, m = n + 2 * a + 1 := ⟨(m - n - 1) / 2, by omega⟩
    have hx : ((dstar m n - (n - 1) : ℕ) : ℤ) = a + 1 := by unfold dstar; omega
    rw [hx] at hp
    have ham : (m : ℤ) = n + 2 * a + 1 := by exact_mod_cast ha
    rw [ham] at hp ⊢
    linear_combination 2 * hp
  · obtain ⟨a, ha⟩ : ∃ a, m = n + 2 * a := ⟨(m - n) / 2, by omega⟩
    have hx : ((dstar m n - (n - 1) : ℕ) : ℤ) = a := by unfold dstar; omega
    rw [hx] at hp
    have ham : (m : ℤ) = n + 2 * a := by exact_mod_cast ha
    rw [ham] at hp ⊢
    linear_combination 2 * hp

end Miura
