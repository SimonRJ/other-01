import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Other01.Ranks

/-!
# Lemma 3.2 (area versus small shadow) and Proposition 3.3 in numerical form

An order ideal of the `m × n` grid is described by nonincreasing column heights
`m ≥ b₀ ≥ b₁ ≥ ⋯ ≥ b_{n-1} ≥ 0`.  The size of its closed neighbourhood is
`∑_j max (ã(b_j), b_{j-1})`, where `ã(x) = min(x+1, m)` for `x > 0` and `ã(0) = 0`
(this is the shadow formula, Lemma 3.1, in closed-neighbourhood form).  We prove that this is at
least `s + |J(s)|`, where `s = ∑ b_j`.
-/

open Finset

namespace Miura

/-- `ã(x)`: the closed neighbourhood of an initial segment of length `x` in a path of length `m`. -/
def atil (m x : ℕ) : ℕ := if x = 0 then 0 else min (x + 1) m

/-- The height of the previous column (`0` before the first column). -/
def prevH (b : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else b (j - 1)

lemma le_atil {m x : ℕ} (hx : x ≤ m) : x ≤ atil m x := by unfold atil; split_ifs <;> omega

lemma telescope {b : ℕ → ℕ} (hb : ∀ j j', j ≤ j' → b j' ≤ b j) (j : ℕ) :
    ∀ k, j ≤ k → ∑ t ∈ Ico (j + 1) (k + 1), (b (t - 1) - b t) = b j - b k := by
  intro k hk
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h; simp
    · rw [sum_Ico_succ_top (by omega), ih (by omega)]
      have := hb k (k + 1) (by omega)
      have := hb j k (by omega)
      simp only [Nat.add_sub_cancel]
      omega

lemma sum_reflect_small (q n : ℕ) (hq : q ≤ n) :
    (∑ j ∈ range n, (q - 1 - j)) * 2 = q * (q - 1) := by
  rw [← sum_range_add_sum_Ico _ hq]
  have h0 : ∑ j ∈ Ico q n, (q - 1 - j) = 0 := by
    apply sum_eq_zero; intro j hj; rw [mem_Ico] at hj; omega
  rw [h0, add_zero]
  have := sum_range_reflect (fun j => j) q
  simp only at this
  rw [this, sum_range_id_mul_two]

lemma sum_reflect_large (q n : ℕ) (hq : q ≤ n) :
    (∑ j ∈ range n, (q - j)) * 2 = (q + 1) * q := by
  rw [← sum_range_add_sum_Ico _ hq]
  have h0 : ∑ j ∈ Ico q n, (q - j) = 0 := by
    apply sum_eq_zero; intro j hj; rw [mem_Ico] at hj; omega
  rw [h0, add_zero]
  have e : ∑ j ∈ range q, (q - j) = ∑ j ∈ range q, (q - 1 - j) + q := by
    rw [sum_congr rfl (fun j hj => show q - j = (q - 1 - j) + 1 by rw [mem_range] at hj; omega),
      sum_add_distrib]
    simp
  have := sum_reflect_small q q le_rfl
  rw [e, add_mul, this]
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp
  · obtain ⟨q1, rfl⟩ : ∃ q1, q = q1 + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring

section
variable {m n : ℕ}

/-- The excess `max(ã(b_j), b_{j-1}) - b_j` of column `j`: the number of shadow cells in that
column. -/
def exc (m : ℕ) (b : ℕ → ℕ) (j : ℕ) : ℕ := max (atil m (b j)) (prevH b j) - b j

lemma exc_pos {b : ℕ → ℕ} {t : ℕ} (h0 : 0 < b t) (h1 : b t < m) : 1 ≤ exc m b t := by
  unfold exc atil; split_ifs <;> omega

lemma exc_drop {b : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) : b (t - 1) - b t ≤ exc m b t := by
  unfold exc prevH; rw [if_neg (by omega)]; omega

lemma Gdown_eq {b : ℕ → ℕ} (hbm : ∀ j, b j ≤ m) :
    ∑ j ∈ range n, max (atil m (b j)) (prevH b j) =
      ∑ j ∈ range n, b j + ∑ j ∈ range n, exc m b j := by
  rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
  unfold exc; have := le_atil (hbm j); omega

/-- Lemma 3.2 (1): if the first column is not full and the shadow is smaller than `n`, then
`|A| ≤ q(q-1)/2`. -/
lemma area_small {b : ℕ → ℕ} (hb : ∀ j j', j ≤ j' → b j' ≤ b j) (hn : 1 ≤ n) (hb0 : b 0 < m)
    (hq : ∑ j ∈ range n, exc m b j < n) :
    (∑ j ∈ range n, b j) * 2 ≤ (∑ j ∈ range n, exc m b j) * (∑ j ∈ range n, exc m b j - 1) := by
  set q := ∑ j ∈ range n, exc m b j with hqdef
  have hlast : b (n - 1) = 0 := by
    by_contra hc
    have : ∑ t ∈ range n, 1 ≤ q := by
      apply sum_le_sum; intro t ht; rw [mem_range] at ht
      have := hb t (n - 1) (by omega); have := hb 0 t (by omega)
      exact exc_pos (by omega) (by omega)
    simp at this; omega
  have key : ∀ j < n, b j ≤ q - 1 - j := by
    intro j hj
    by_cases hbj : b j = 0
    · omega
    have hsplit := sum_range_add_sum_Ico (exc m b) (show j + 1 ≤ n by omega)
    have hA : j + 1 ≤ ∑ t ∈ range (j + 1), exc m b t := by
      have : ∑ t ∈ range (j + 1), 1 ≤ ∑ t ∈ range (j + 1), exc m b t := by
        apply sum_le_sum; intro t ht; rw [mem_range] at ht
        have := hb t j (by omega); have := hb 0 t (by omega)
        exact exc_pos (by omega) (by omega)
      simpa using this
    have hB : b j ≤ ∑ t ∈ Ico (j + 1) n, exc m b t := by
      have ht := telescope hb j (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at ht
      have : ∑ t ∈ Ico (j + 1) n, (b (t - 1) - b t) ≤ ∑ t ∈ Ico (j + 1) n, exc m b t := by
        apply sum_le_sum; intro t ht'; rw [mem_Ico] at ht'; exact exc_drop (by omega)
      omega
    omega
  have hle : ∑ j ∈ range n, b j ≤ ∑ j ∈ range n, (q - 1 - j) := by
    apply sum_le_sum; intro j hj; rw [mem_range] at hj; exact key j hj
  have := sum_reflect_small q n (by omega)
  omega

/-- Lemma 3.2 (2): if the first column is full and the shadow is smaller than `n`, then
`mn - |A| ≤ q(q+1)/2`. -/
lemma area_large {b : ℕ → ℕ} (hb : ∀ j j', j ≤ j' → b j' ≤ b j) (hbm : ∀ j, b j ≤ m)
    (hn : 1 ≤ n) (hnm : n ≤ m) (hb0 : b 0 = m) (hq : ∑ j ∈ range n, exc m b j < n) :
    (m * n - ∑ j ∈ range n, b j) * 2 ≤
      (∑ j ∈ range n, exc m b j + 1) * (∑ j ∈ range n, exc m b j) := by
  set q := ∑ j ∈ range n, exc m b j with hqdef
  have hdrop : ∀ k < n, b 0 - b k ≤ ∑ t ∈ Ico 1 (k + 1), exc m b t := by
    intro k hk
    have ht := telescope hb 0 k (by omega)
    simp only [zero_add] at ht
    have : ∑ t ∈ Ico 1 (k + 1), (b (t - 1) - b t) ≤ ∑ t ∈ Ico 1 (k + 1), exc m b t := by
      apply sum_le_sum; intro t ht'; rw [mem_Ico] at ht'; exact exc_drop (by omega)
    omega
  have hfront : ∀ k < n, ∑ t ∈ Ico 1 (k + 1), exc m b t ≤ ∑ t ∈ range (k + 1), exc m b t := by
    intro k hk
    rw [← sum_range_add_sum_Ico (exc m b) (show 1 ≤ k + 1 by omega)]; omega
  have hlast : 0 < b (n - 1) := by
    by_contra hc
    have h1 := hdrop (n - 1) (by omega)
    have h2 := hfront (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at h1 h2
    omega
  have key : ∀ k < n, m - b k ≤ q - (n - 1 - k) := by
    intro k hk
    by_cases hbk : b k = m
    · omega
    have hsplit := sum_range_add_sum_Ico (exc m b) (show k + 1 ≤ n by omega)
    have hA := (hdrop k hk).trans (hfront k hk)
    have hB : n - (k + 1) ≤ ∑ t ∈ Ico (k + 1) n, exc m b t := by
      have : ∑ t ∈ Ico (k + 1) n, 1 ≤ ∑ t ∈ Ico (k + 1) n, exc m b t := by
        apply sum_le_sum; intro t ht; rw [mem_Ico] at ht
        have := hb t (n - 1) (by omega); have := hb k t (by omega); have := hbm k
        exact exc_pos (by omega) (by omega)
      simpa using this
    omega
  have hle : ∑ k ∈ range n, (m - b k) ≤ ∑ k ∈ range n, (q - (n - 1 - k)) := by
    apply sum_le_sum; intro k hk; rw [mem_range] at hk; exact key k hk
  have hrefl : ∑ k ∈ range n, (q - (n - 1 - k)) = ∑ j ∈ range n, (q - j) := by
    have := sum_range_reflect (fun j => q - j) n
    simpa using this
  have htot : ∑ k ∈ range n, (m - b k) + ∑ k ∈ range n, b k = m * n := by
    rw [← sum_add_distrib, sum_congr rfl (fun k _ => show m - b k + b k = m by
      have := hbm k; omega)]
    simp [mul_comm]
  have := sum_reflect_large q n (by omega)
  omega

/-- Proposition 3.3 for order ideals, in numerical form. -/
theorem shadow_bound (hnm : n ≤ m) (hn : 1 ≤ n) {b : ℕ → ℕ}
    (hb : ∀ j j', j ≤ j' → b j' ≤ b j) (hbm : ∀ j, b j ≤ m)
    (hs0 : 0 < ∑ j ∈ range n, b j) (hsN : ∑ j ∈ range n, b j < m * n) :
    ∑ j ∈ range n, b j + Jsz m n (∑ j ∈ range n, b j) ≤
      ∑ j ∈ range n, max (atil m (b j)) (prevH b j) := by
  rw [Gdown_eq hbm]
  apply Nat.add_le_add_left
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ j ∈ range n, exc m b j := ⟨_, rfl⟩
  rw [← hq]
  by_cases hqn : n ≤ q
  · exact (Jsz_le_n m n hnm hn hsN).trans hqn
  push_neg at hqn
  by_cases hb0 : b 0 < m
  · have := area_small hb hn hb0 (by rw [← hq]; exact hqn)
    rw [← hq] at this
    have h2 : 2 * (∑ j ∈ range n, b j) ≤ q * (q - 1) := by omega
    exact Jsz_le_of_small m n hnm hn hqn hs0 h2
  · have hb0' : b 0 = m := by have := hbm 0; omega
    have := area_large hb hbm hn hnm hb0' (by rw [← hq]; exact hqn)
    rw [← hq] at this
    have h2 : 2 * (m * n - ∑ j ∈ range n, b j) ≤ (q + 1) * q := by omega
    exact Jsz_le_of_large m n hnm hn hqn hsN h2

end

end Miura
