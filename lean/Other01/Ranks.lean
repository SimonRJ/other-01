import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Other01.Dispersion

/-!
# Ranks of the grid and the simplicial initial segments

Zero-based cells `(i, j)` of the `m × n` grid have rank `i + j`.  We record the rank sizes
`L d`, the cumulative counts `Bb d = #{rank < d}` (the paper's `B_{d-1}`), the rank-symmetry
`Bb (m+n-1-d) = mn - Bb d`, and the shadow size `Jsz s` of the simplicial initial segment of
size `s` (the paper's `|J(s)|`, Lemma 2.1 and equation (5)), together with the numerical facts
(6) used in the isoperimetric step.
-/

open Finset

namespace Miura

/-- The rank `i + j` of a cell. -/
def rk {m n : ℕ} (u : Fin m × Fin n) : ℕ := u.1.val + u.2.val

section Ranks
variable (m n : ℕ)

/-- Number of cells of rank `d`. -/
def L (d : ℕ) : ℕ := (univ.filter fun u : Fin m × Fin n => rk u = d).card

/-- Number of cells of rank `< d` (the paper's `B_{d-1}`). -/
def Bb (d : ℕ) : ℕ := (univ.filter fun u : Fin m × Fin n => rk u < d).card

lemma Bb_zero : Bb m n 0 = 0 := by simp [Bb]

lemma Bb_succ (d : ℕ) : Bb m n (d + 1) = Bb m n d + L m n d := by
  unfold Bb L
  rw [← card_union_of_disjoint]
  · congr 1; ext u; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · rw [disjoint_filter]; intro u _ h1 h2; omega

lemma Bb_mono : Monotone (Bb m n) := by
  apply monotone_nat_of_le_succ
  intro d; rw [Bb_succ]; omega

lemma card_cells : Fintype.card (Fin m × Fin n) = m * n := by simp

lemma Bb_le (d : ℕ) : Bb m n d ≤ m * n := by
  unfold Bb
  exact (card_filter_le _ _).trans (by rw [card_univ, card_cells])

lemma rk_le (u : Fin m × Fin n) : rk u ≤ m + n - 2 := by
  have := u.1.isLt; have := u.2.isLt; unfold rk; omega

lemma Bb_top (d : ℕ) (hd : m + n - 1 ≤ d) : Bb m n d = m * n := by
  unfold Bb
  rw [filter_true_of_mem, card_univ, card_cells]
  intro u _
  have := u.1.isLt; have := u.2.isLt; unfold rk; omega

lemma L_eq (hm : 1 ≤ m) (hn : 1 ≤ n) (d : ℕ) (hd : d ≤ m + n - 2) :
    L m n d = min d (m - 1) + 1 - (d - (n - 1)) := by
  unfold L
  rw [← Nat.card_Icc]
  apply card_bij (fun u _ => u.1.val)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    have := u.1.isLt; have := u.2.isLt
    simp only [mem_Icc]; unfold rk at hu; omega
  · intro a ha b hb hab
    simp only [mem_filter, mem_univ, true_and] at ha hb
    unfold rk at ha hb
    exact Prod.ext (Fin.ext hab) (Fin.ext (by omega))
  · intro b hb
    simp only [mem_Icc] at hb
    refine ⟨(⟨b, by omega⟩, ⟨d - b, by omega⟩), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]; unfold rk; simp; omega

lemma L_zero_of_gt (d : ℕ) (hd : m + n - 2 < d) : L m n d = 0 := by
  unfold L
  rw [card_eq_zero, filter_eq_empty_iff]
  intro u _ h
  have := rk_le m n u; omega

lemma le_of_L_pos {d : ℕ} (h : 0 < L m n d) : d ≤ m + n - 2 := by
  by_contra hc; rw [L_zero_of_gt m n d (by omega)] at h; omega

/-- Rank symmetry: the involution `(i, j) ↦ (m-1-i, n-1-j)` reverses ranks. -/
lemma Bb_symm (hm : 1 ≤ m) (hn : 1 ≤ n) (d : ℕ) (hd : d ≤ m + n - 1) :
    Bb m n (m + n - 1 - d) = m * n - Bb m n d := by
  have h1 : Bb m n (m + n - 1 - d) = (univ.filter fun u : Fin m × Fin n => d ≤ rk u).card := by
    unfold Bb
    apply card_bij (fun u _ => (Fin.rev u.1, Fin.rev u.2))
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      unfold rk at hu ⊢; simp only [Fin.val_rev]
      have := u.1.isLt; have := u.2.isLt; omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.rev_injective hab.1) (Fin.rev_injective hab.2)
    · intro b hb
      refine ⟨(Fin.rev b.1, Fin.rev b.2), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      unfold rk at hb ⊢; simp only [Fin.val_rev]
      have := b.1.isLt; have := b.2.isLt; omega
  have h2 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin m × Fin n)))
    (fun u => rk u < d)
  rw [card_univ, card_cells] at h2
  simp only [not_lt] at h2
  rw [h1]; unfold Bb; omega

open Classical in
/-- The rank `d` of position `s` in the simplicial order: `Bb d ≤ s < Bb (d+1)`. -/
noncomputable def rankOf (s : ℕ) : ℕ :=
  if h : ∃ d, s < Bb m n (d + 1) then Nat.find h else 0

lemma rankOf_eq {s d : ℕ} (h1 : Bb m n d ≤ s) (h2 : s < Bb m n (d + 1)) : rankOf m n s = d := by
  have h : ∃ d, s < Bb m n (d + 1) := ⟨d, h2⟩
  rw [rankOf, dif_pos h]
  apply le_antisymm (Nat.find_min' h h2)
  by_contra hc
  push_neg at hc
  have := Nat.find_spec h
  have := Bb_mono m n (show Nat.find h + 1 ≤ d by omega)
  omega

lemma rankOf_spec (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℕ} (hs : s < m * n) :
    Bb m n (rankOf m n s) ≤ s ∧ s < Bb m n (rankOf m n s + 1) ∧ rankOf m n s ≤ m + n - 2 := by
  have h : ∃ d, s < Bb m n (d + 1) :=
    ⟨m + n - 2, by rw [Bb_top m n _ (by omega)]; exact hs⟩
  have e : rankOf m n s = Nat.find h := by rw [rankOf, dif_pos h]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0, Bb_zero]; omega
    · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
      rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
      omega
  · rw [e]; exact Nat.find_spec h
  · rw [e]; exact Nat.find_min' h (by rw [Bb_top m n _ (by omega)]; exact hs)

/-- Size of the outer shadow `J(s)` of the simplicial initial segment of size `s`
(equation (5) of the paper). -/
noncomputable def Jsz (s : ℕ) : ℕ :=
  L m n (rankOf m n s) +
    (if 0 < s - Bb m n (rankOf m n s) ∧ rankOf m n s + 1 < n then 1 else 0)

lemma Bb_small (hnm : n ≤ m) (hn : 1 ≤ n) (d : ℕ) (hd : d ≤ n) : 2 * Bb m n d = d * (d + 1) := by
  induction d with
  | zero => simp [Bb_zero]
  | succ d ih =>
    rw [Bb_succ, mul_add, ih (by omega), L_eq m n (by omega) hn d (by omega)]
    rw [show min d (m - 1) = d by omega, show d - (n - 1) = 0 by omega]
    ring_nf; omega

lemma L_le_n (hm : 1 ≤ m) (hn : 1 ≤ n) (d : ℕ) : L m n d ≤ n := by
  by_cases hd : d ≤ m + n - 2
  · rw [L_eq m n hm hn d hd]; omega
  · rw [L_zero_of_gt m n d (by omega)]; omega

/-- Equation (6), part 3: `|J(s)| ≤ n`. -/
lemma Jsz_le_n (hnm : n ≤ m) (hn : 1 ≤ n) {s : ℕ} (hs : s < m * n) : Jsz m n s ≤ n := by
  have hm : 1 ≤ m := by omega
  obtain ⟨-, -, hR⟩ := rankOf_spec m n hm hn hs
  unfold Jsz
  rw [L_eq m n hm hn _ hR]
  split_ifs <;> omega

/-- Equation (6), first implication. -/
lemma Jsz_le_of_small (hnm : n ≤ m) (hn : 1 ≤ n) {s q : ℕ} (hq : q < n) (hs0 : 0 < s)
    (hs : 2 * s ≤ q * (q - 1)) : Jsz m n s ≤ q := by
  have hm : 1 ≤ m := by omega
  have hq2 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with h | h
    · have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> simp at hs <;> omega
    · exact h
  have hsN : s < m * n := by
    have : q * (q - 1) < 2 * (m * n) := by
      have : q * (q - 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      have : n * n ≤ m * n := Nat.mul_le_mul_right n hnm
      omega
    omega
  obtain ⟨h1, h2, hR⟩ := rankOf_spec m n hm hn hsN
  unfold Jsz
  set d := rankOf m n s
  have hBq0 := Bb_small m n hnm hn (q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at hBq0
  have hBq : 2 * Bb m n (q - 1) = q * (q - 1) := by rw [hBq0]; ring
  by_cases hdq : d + 2 ≤ q
  · rw [L_eq m n hm hn d hR]; split_ifs <;> omega
  · -- `d ≥ q - 1`, hence `s = Bb d` and `d = q - 1`
    have hge : Bb m n (q - 1) ≤ Bb m n d := Bb_mono m n (by omega)
    have hdeq : d = q - 1 := by
      by_contra hne
      have : Bb m n q ≤ Bb m n d := Bb_mono m n (by omega)
      have hBs := Bb_succ m n (q - 1)
      rw [show q - 1 + 1 = q by omega] at hBs
      have hL := L_eq m n hm hn (q - 1) (by omega)
      have : 0 < L m n (q - 1) := by rw [hL]; omega
      omega
    have hsB : s = Bb m n d := by omega
    rw [if_neg (by omega), hdeq, L_eq m n hm hn (q - 1) (by omega)]
    omega

/-- Equation (6), second implication. -/
lemma Jsz_le_of_large (hnm : n ≤ m) (hn : 1 ≤ n) {s q : ℕ} (hq : q < n) (hsN : s < m * n)
    (hs : 2 * (m * n - s) ≤ (q + 1) * q) : Jsz m n s ≤ q := by
  have hm : 1 ≤ m := by omega
  obtain ⟨h1, h2, hR⟩ := rankOf_spec m n hm hn hsN
  unfold Jsz
  set d := rankOf m n s
  have hBq := Bb_small m n hnm hn q (by omega)
  have hsym := Bb_symm m n hm hn q (by omega)
  have hBle := Bb_le m n q
  have hd : m + n - 1 - q ≤ d := by
    by_contra hc
    have := Bb_mono m n (show d + 1 ≤ m + n - 1 - q by omega)
    have : Bb m n (m + n - 1 - q) ≤ s := by
      rw [hsym]
      have : (q + 1) * q = q * (q + 1) := by ring
      omega
    omega
  rw [if_neg (by omega), L_eq m n hm hn d hR]
  omega

end Ranks

end Miura
