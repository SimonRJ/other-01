import Other01.Main

/-!
# Theorem 1.1: the slowest-chain conjecture

`ν(s)` is the least closed-neighbourhood size of an order ideal of size `s`.  A `ν`-chain is a
strictly increasing sequence `1 ≤ c₀ < c₁ < ⋯ < c_{t-1} ≤ mn - 1` with `c_{j+1} ≥ ν(c_j)`.
We prove `∑ w(c_j) ≤ D(m, n)` for every `ν`-chain (for `m ≥ n ≥ 1`), and that the antidiagonal
chain attains equality.
-/

open Finset

namespace Miura

variable {m n : ℕ}

/-- Order ideals (down-sets) of the grid. -/
def IsOrderIdeal (A : Finset (Fin m × Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v : Fin m × Fin n, v.1 ≤ u.1 → v.2 ≤ u.2 → v ∈ A

variable (m n) in
/-- `ν(s) = min { |N[A]| : A an order ideal, |A| = s }`. -/
noncomputable def nu (s : ℕ) : ℕ :=
  sInf {k | ∃ A : Finset (Fin m × Fin n), IsOrderIdeal A ∧ A.card = s ∧
    (cnbhd (grid m n) A).card = k}

/-- Order ideals of every size `s ≤ mn` exist (fill columns from the left). -/
lemma exists_ideal (s : ℕ) (hs : s ≤ m * n) :
    ∃ A : Finset (Fin m × Fin n), IsOrderIdeal A ∧ A.card = s := by
  set b : ℕ → ℕ := fun j => min m (s - j * m) with hb
  have hbm : ∀ j, b j ≤ m := fun j => min_le_left _ _
  have hb0 : ∀ j, n ≤ j → b j = 0 := by
    intro j hj
    have : n * m ≤ j * m := Nat.mul_le_mul_right m hj
    simp only [hb]; rw [mul_comm m n] at hs; omega
  refine ⟨cmp b, ?_, ?_⟩
  · intro u hu v h1 h2
    rw [mem_cmp] at hu ⊢
    have : v.2.val * m ≤ u.2.val * m := Nat.mul_le_mul_right m h2
    have : b u.2.val ≤ b v.2.val := by simp only [hb]; omega
    have := Fin.le_def.1 h1
    omega
  · rw [card_cmp hbm hb0]
    have key : ∀ k, ∑ j ∈ range k, b j = min s (k * m) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, ih, add_mul, one_mul]; simp only [hb]; omega
    rw [key, mul_comm n m]; omega

lemma nu_ge (hnm : n ≤ m) (hn : 1 ≤ n) {s : ℕ} (h0 : 0 < s) (hs : s < m * n) :
    s + Jsz m n s ≤ nu m n s := by
  obtain ⟨A, hA, hAc⟩ := exists_ideal (m := m) (n := n) s hs.le
  have hne : {k | ∃ A : Finset (Fin m × Fin n), IsOrderIdeal A ∧ A.card = s ∧
      (cnbhd (grid m n) A).card = k}.Nonempty := ⟨_, A, hA, hAc, rfl⟩
  obtain ⟨B, -, hBc, hBk⟩ := Nat.sInf_mem hne
  rw [nu, ← hBk]
  have := iso hnm hn B (by omega) (by omega)
  rw [hBc] at this; exact this

/-- **Theorem 1.1 (slowest-chain conjecture).** For `m ≥ n ≥ 1` and `N = mn`, every `ν`-chain
`1 ≤ c₀ < c₁ < ⋯ < c_{t-1} ≤ N - 1` satisfies `∑_j w_N(c_j) ≤ D(m, n)`. -/
theorem slowest_chain (hnm : n ≤ m) (hn : 1 ≤ n) (t : ℕ) (c : ℕ → ℕ)
    (hrange : ∀ j < t, 1 ≤ c j ∧ c j < m * n)
    (hinc : ∀ j, j + 1 < t → c j < c (j + 1))
    (hchain : ∀ j, j + 1 < t → nu m n (c j) ≤ c (j + 1)) :
    ∑ j ∈ range t, wt (m * n) (c j) ≤ Dmn m n := by
  rw [Dmn_eq_Lam hnm hn]
  set d : ℕ → ℕ := fun j => if j < t then c j else m * n with hd
  have hdmono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro j
    simp only [hd]
    by_cases h1 : j + 1 < t
    · rw [if_pos h1, if_pos (by omega)]; exact (hinc j h1).le
    · rw [if_neg h1]
      split_ifs with h2
      · exact (hrange j h2).2.le
      · exact le_rfl
  have hterm : ∀ j ∈ range t, wt (m * n) (c j) ≤ Lam m n (d (j + 1)) - Lam m n (d j) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨hc1, hcN⟩ := hrange j hj
    have hdj : d j = c j := by simp [hd, hj]
    have hstep := step_price m n hnm hn (show 0 < c j by omega) hcN
    have hnext : c j + Jsz m n (c j) ≤ d (j + 1) := by
      by_cases h1 : j + 1 < t
      · have : d (j + 1) = c (j + 1) := by simp [hd, h1]
        rw [this]; exact (nu_ge hnm hn (by omega) hcN).trans (hchain j h1)
      · have : d (j + 1) = m * n := by simp [hd, h1]
        rw [this]; exact hstep.1
    have := Lam_mono m n hnext
    rw [hdj]; omega
  calc ∑ j ∈ range t, wt (m * n) (c j)
      ≤ ∑ j ∈ range t, (Lam m n (d (j + 1)) - Lam m n (d j)) := sum_le_sum hterm
    _ = Lam m n (d t) - Lam m n (d 0) := sum_range_tsub ((Lam_mono m n).comp hdmono) t
    _ ≤ Lam m n (m * n) := by
      have : d t = m * n := by simp [hd]
      rw [this]; omega

/-- **Theorem 1.1, sharpness.** The antidiagonal chain `c_j = #{rank ≤ j}`, `j < m + n - 2`,
is a `ν`-chain with score exactly `D(m, n)`. -/
theorem slowest_chain_sharp (hnm : n ≤ m) (hn : 2 ≤ n) :
    let c : ℕ → ℕ := fun j => Bb m n (j + 1)
    (∀ j < m + n - 2, 1 ≤ c j ∧ c j < m * n) ∧
    (∀ j, j + 1 < m + n - 2 → c j < c (j + 1)) ∧
    (∀ j, j + 1 < m + n - 2 → nu m n (c j) ≤ c (j + 1)) ∧
    ∑ j ∈ range (m + n - 2), wt (m * n) (c j) = Dmn m n := by
  intro c
  have hm : 1 ≤ m := by omega
  have hLpos : ∀ d, d ≤ m + n - 2 → 1 ≤ L m n d := by
    intro d hd; rw [L_eq m n hm (by omega) d hd]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := Bb_succ m n 0
    rw [Bb_zero, zero_add] at h1
    have h2 := Bb_mono m n (show 1 ≤ j + 1 by omega)
    have h3 := Bb_succ m n (j + 1)
    have h4 := Bb_le m n (j + 1 + 1)
    have h5 := hLpos 0 (by omega)
    have h6 := hLpos (j + 1) (by omega)
    simp only [c]; omega
  · intro j hj
    have h3 := Bb_succ m n (j + 1)
    have h6 := hLpos (j + 1) (by omega)
    simp only [c]; omega
  · intro j hj
    -- the rank ideal `{rank ≤ j}` has closed neighbourhood inside `{rank ≤ j + 1}`
    set I : Finset (Fin m × Fin n) := univ.filter fun u => rk u < j + 1
    have hI : IsOrderIdeal I := by
      intro u hu v h1 h2
      simp only [I, mem_filter, mem_univ, true_and, rk] at hu ⊢
      have := Fin.le_def.1 h1; have := Fin.le_def.1 h2; omega
    have hsub : cnbhd (grid m n) I ⊆ univ.filter fun u => rk u < j + 1 + 1 := by
      intro v hv
      simp only [cnbhd, I, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with hv | ⟨u, hu, hadj⟩
      · omega
      · rw [grid_adj] at hadj; unfold rk at hu ⊢
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Fin.val h2; omega
        · have := congrArg Fin.val h2; omega
    have hle : nu m n (c j) ≤ (cnbhd (grid m n) I).card :=
      Nat.sInf_le ⟨I, hI, rfl, rfl⟩
    exact hle.trans (card_le_card hsub)
  · rw [Dmn, disp_eq_levelSum (antidiag m n) 0 (m + n - 2), levelSum]
    · have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
      rw [hcard]; simp_rw [subCount_antidiag]; rfl
    · intro v; unfold antidiag; have := v.1.isLt; have := v.2.isLt
      constructor <;> omega

end Miura
