import Mathlib.Algebra.Group.Action.Defs
import Other01.Ranks

/-!
# The dual cell-weight certificate (Section 4 of the paper)

The cell weight is `λ(i, j) = i` on ranks `≤ d*` and `m - i` on ranks `> d*`, where
`d* = ⌊(m+n-1)/2⌋`.  We list the cells in Gupta's simplicial order (by rank, then by row) and let
`Lam s` be the total weight of the first `s` cells.  Lemma 4.1 (rank price) gives
`Lam (mn) = ∑_d w(Bb d)`, and Proposition 4.2 (step price) gives
`Lam s + w(s) ≤ Lam (s + |J(s)|)`.
-/

open Finset

namespace Miura

section Weights
variable (m n : ℕ)

/-- The central rank `d* = ⌊(m+n-1)/2⌋`. -/
def dstar : ℕ := (m + n - 1) / 2

/-- The lowest row occurring in rank `d`. -/
def lo (d : ℕ) : ℕ := d - (n - 1)

/-- The weight of the cell in row `i` of rank `d`. -/
def lam (d i : ℕ) : ℕ := if d ≤ dstar m n then i else m - i

/-- The weight of the cell in position `t` of the simplicial order. -/
noncomputable def mu (t : ℕ) : ℕ :=
  if t < m * n then
    lam m n (rankOf m n t) (lo n (rankOf m n t) + (t - Bb m n (rankOf m n t)))
  else 0

/-- Total weight of the first `s` cells in the simplicial order. -/
noncomputable def Lam (s : ℕ) : ℕ := ∑ t ∈ range s, mu m n t

/-- Weight of the first `k` cells of rank `d`. -/
def P (d k : ℕ) : ℕ := ∑ x ∈ range k, lam m n d (lo n d + x)

lemma Lam_mono : Monotone (Lam m n) := fun _ _ h => sum_le_sum_of_subset (range_subset.2 h)

lemma sum_succ_terms {f g : ℕ → ℕ} {k : ℕ} (h : ∀ x < k, f x = g x + 1) :
    ∑ x ∈ range k, f x = ∑ x ∈ range k, g x + k := by
  rw [sum_congr rfl (fun x hx => h x (mem_range.1 hx)), sum_add_distrib]; simp

lemma mu_at (hm : 1 ≤ m) (hn : 1 ≤ n) {d k : ℕ} (hk : k < L m n d) :
    mu m n (Bb m n d + k) = lam m n d (lo n d + k) := by
  have hR := le_of_L_pos m n (show 0 < L m n d by omega)
  have hB := Bb_succ m n d
  have hle := Bb_le m n (d + 1)
  have hr : rankOf m n (Bb m n d + k) = d := rankOf_eq m n (by omega) (by omega)
  unfold mu
  rw [if_pos (by omega), hr]
  simp

lemma Lam_add (hm : 1 ≤ m) (hn : 1 ≤ n) {d k : ℕ} (hk : k ≤ L m n d) :
    Lam m n (Bb m n d + k) = Lam m n (Bb m n d) + P m n d k := by
  unfold Lam P
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [mem_range] at hx
  exact mu_at m n hm hn (by omega)

lemma Lam_Bb (hm : 1 ≤ m) (hn : 1 ≤ n) (d : ℕ) :
    Lam m n (Bb m n d) = ∑ r ∈ range d, P m n r (L m n r) := by
  induction d with
  | zero => simp [Lam, Bb_zero]
  | succ d ih => rw [Bb_succ, Lam_add m n hm hn le_rfl, ih, sum_range_succ]

lemma dstar_le (hnm : n ≤ m) (hn : 1 ≤ n) : dstar m n ≤ m - 1 := by unfold dstar; omega
lemma le_dstar (hnm : n ≤ m) (hn : 1 ≤ n) : n - 1 ≤ dstar m n := by unfold dstar; omega

/-- Lemma 4.1, lower ranks: the row-weights of rank `d ≤ m - 1` sum to `Bb d`. -/
lemma W_low (hnm : n ≤ m) (hn : 1 ≤ n) (d : ℕ) (hd : d ≤ m - 1) :
    ∑ x ∈ range (L m n d), (lo n d + x) = Bb m n d := by
  have hm : 1 ≤ m := by omega
  induction d with
  | zero => rw [L_eq m n hm hn 0 (by omega)]; simp [lo, Bb_zero]
  | succ d ih =>
    rw [Bb_succ, ← ih (by omega), L_eq m n hm hn (d + 1) (by omega),
      L_eq m n hm hn d (by omega)]
    by_cases h : d + 1 ≤ n - 1
    · rw [show min (d + 1) (m - 1) + 1 - (d + 1 - (n - 1)) =
          (min d (m - 1) + 1 - (d - (n - 1))) + 1 by omega, sum_range_succ]
      simp only [lo, show d + 1 - (n - 1) = 0 by omega, show d - (n - 1) = 0 by omega]
      omega
    · rw [show min (d + 1) (m - 1) + 1 - (d + 1 - (n - 1)) =
          min d (m - 1) + 1 - (d - (n - 1)) by omega]
      rw [sum_succ_terms (f := fun x => lo n (d + 1) + x) (g := fun x => lo n d + x)
        (fun x _ => by simp only [lo]; omega)]

/-- Lemma 4.1, upper ranks: the complementary row-weights of rank `d ≥ n - 1` sum to
`mn - Bb d`. -/
lemma W_high (hnm : n ≤ m) (hn : 1 ≤ n) (e : ℕ) :
    ∀ d, d + e = m + n - 2 → n - 1 ≤ d →
      ∑ x ∈ range (L m n d), (m - (lo n d + x)) = m * n - Bb m n d := by
  have hm : 1 ≤ m := by omega
  induction e with
  | zero =>
    intro d hd _
    have h1 : L m n d = 1 := by rw [L_eq m n hm hn d (by omega)]; omega
    have hB := Bb_succ m n d
    rw [h1, Bb_top m n (d + 1) (by omega)] at hB
    rw [h1]; simp [lo]; omega
  | succ e ih =>
    intro d hd hd1
    have hih := ih (d + 1) (by omega) (by omega)
    have hB := Bb_succ m n d
    have hBle := Bb_le m n (d + 1)
    rw [hB] at hih hBle
    have hLd := L_eq m n hm hn d (by omega)
    have hLd1 := L_eq m n hm hn (d + 1) (by omega)
    have hlo : lo n (d + 1) = lo n d + 1 := by simp only [lo]; omega
    rw [hlo] at hih
    by_cases h : d + 1 ≤ m - 1
    · have e1 : L m n (d + 1) = L m n d := by rw [hLd, hLd1]; omega
      rw [e1] at hih
      rw [sum_succ_terms (f := fun x => m - (lo n d + x)) (g := fun x => m - (lo n d + 1 + x))
        (fun x hx => by simp only [lo]; rw [hLd] at hx; omega)]
      rw [hih]
      omega
    · have e1 : L m n d = L m n (d + 1) + 1 := by rw [hLd, hLd1]; omega
      rw [e1, sum_range_succ']
      have : ∑ x ∈ range (L m n (d + 1)), (m - (lo n d + (x + 1))) =
          ∑ x ∈ range (L m n (d + 1)), (m - (lo n d + 1 + x)) := by
        apply sum_congr rfl; intro x _; congr 1; ring
      rw [this, hih]
      simp only [lo] at *
      omega

lemma P_low {d k : ℕ} (hd : d ≤ dstar m n) : P m n d k = ∑ x ∈ range k, (lo n d + x) := by
  unfold P lam; simp [hd]

lemma P_high {d k : ℕ} (hd : dstar m n < d) :
    P m n d k = ∑ x ∈ range k, (m - (lo n d + x)) := by
  unfold P lam; simp [show ¬ d ≤ dstar m n by omega]

/-- Lemma 4.1 (rank price), summed: `Lam (mn) = ∑_{d < m+n-1} w(Bb d)`. -/
theorem Lam_top (hnm : n ≤ m) (hn : 1 ≤ n) :
    Lam m n (m * n) = ∑ r ∈ range (m + n - 1), wt (m * n) (Bb m n r) := by
  have hm : 1 ≤ m := by omega
  rw [← Bb_top m n (m + n - 1) le_rfl, Lam_Bb m n hm hn]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  have hsym := Bb_symm m n hm hn r (by omega)
  have hle := Bb_le m n r
  rw [Bb_top m n (m + n - 1) le_rfl]
  by_cases hd : r ≤ dstar m n
  · rw [P_low m n hd, W_low m n hnm hn r ((hd.trans (dstar_le m n hnm hn)))]
    have : Bb m n r ≤ Bb m n (m + n - 1 - r) := Bb_mono m n (by unfold dstar at hd; omega)
    unfold wt; omega
  · push_neg at hd
    rw [P_high m n hd, W_high m n hnm hn (m + n - 2 - r) r (by omega)
      (by have := le_dstar m n hnm hn; omega)]
    have : Bb m n (m + n - 1 - r) ≤ Bb m n r := Bb_mono m n (by unfold dstar at hd; omega)
    unfold wt; omega

set_option maxHeartbeats 1000000 in
/-- Proposition 4.2 (step price). -/
theorem step_price (hnm : n ≤ m) (hn : 1 ≤ n) {s : ℕ} (h0 : 0 < s) (hs : s < m * n) :
    s + Jsz m n s ≤ m * n ∧ Lam m n s + wt (m * n) s ≤ Lam m n (s + Jsz m n s) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨h1, h2, hR⟩ := rankOf_spec m n hm hn hs
  unfold Jsz
  set d := rankOf m n s with hd
  set k := s - Bb m n d with hk
  have hBs := Bb_succ m n d
  have hLd := L_eq m n hm hn d hR
  have hd1 : 1 ≤ d := by
    by_contra hc
    have h0d : d = 0 := by omega
    rw [h0d, Bb_zero, L_eq m n hm hn 0 (by omega)] at hBs
    rw [h0d] at h2; rw [hBs] at h2; omega
  have hkL : k < L m n d := by omega
  set k' := (if 0 < k ∧ d + 1 < n then 1 else 0) + k with hk'
  have hF : s + (L m n d + (if 0 < k ∧ d + 1 < n then 1 else 0)) = Bb m n (d + 1) + k' := by
    rw [hk', hBs]; omega
  have hk'L : k' ≤ L m n (d + 1) := by
    by_cases hdR : d + 1 ≤ m + n - 2
    · rw [L_eq m n hm hn (d + 1) hdR, hk']; split_ifs <;> omega
    · have : L m n d = 1 := by rw [hLd]; omega
      rw [hk']; split_ifs <;> omega
  rw [hF]
  have hBs1 := Bb_succ m n (d + 1)
  have hBle := Bb_le m n (d + 1 + 1)
  refine ⟨by omega, ?_⟩
  have eLs : Lam m n s = Lam m n (Bb m n d) + P m n d k := by
    rw [← Lam_add m n hm hn (le_of_lt hkL)]; congr 1; omega
  have eLF : Lam m n (Bb m n (d + 1) + k') =
      Lam m n (Bb m n d) + P m n d (L m n d) + P m n (d + 1) k' := by
    rw [Lam_add m n hm hn hk'L, hBs, Lam_add m n hm hn le_rfl]
  rw [eLs, eLF]
  have hsk : s = Bb m n d + k := by omega
  have hwl : wt (m * n) s ≤ s := min_le_left _ _
  have hwr : wt (m * n) s ≤ m * n - s := min_le_right _ _
  have hds := dstar_le m n hnm hn
  have hds' := le_dstar m n hnm hn
  rcases lt_trichotomy d (dstar m n) with hlt | heq | hgt
  · -- ranks `d` and `d + 1` both carry the lower weight
    rw [P_low m n (le_of_lt hlt), P_low m n (show d ≤ dstar m n by omega),
      P_low m n (show d + 1 ≤ dstar m n by omega), W_low m n hnm hn d (by omega)]
    by_cases hsm : d + 1 < n
    · have l0 : lo n d = 0 := by simp only [lo]; omega
      have l1 : lo n (d + 1) = 0 := by simp only [lo]; omega
      rw [l0, l1]
      by_cases hk0 : k = 0
      · have : k' = 0 := by rw [hk']; simp [hk0]
        rw [this, hk0]; simp; omega
      · have : k' = k + 1 := by rw [hk']; rw [if_pos ⟨by omega, hsm⟩]; omega
        rw [this, sum_range_succ]; omega
    · have : k' = k := by rw [hk']; rw [if_neg (by omega)]; omega
      rw [this, show lo n (d + 1) = lo n d + 1 by simp only [lo]; omega, sum_succ_terms (f := fun x => lo n d + 1 + x) (g := fun x => lo n d + x)
        (fun x _ => by beta_reduce; omega)]
      omega
  · -- the central rank `d = d*`
    have hk'k : k' = k := by rw [hk']; rw [if_neg (by omega)]; omega
    have hLn : L m n d = n := by rw [hLd]; omega
    have hlo1 : lo n (d + 1) = lo n d + 1 := by simp only [lo]; omega
    have hℓ : lo n d = d - (n - 1) := rfl
    rw [hk'k, P_low m n (le_of_eq heq) (k := k), P_low m n (le_of_eq heq) (k := L m n d),
      W_low m n hnm hn d (by omega), P_high m n (show dstar m n < d + 1 by omega), hlo1]
    have hC := Bb_symm m n hm hn d (by omega)
    have hBle0 := Bb_le m n d
    have hwr' : wt (m * n) s + s ≤ m * n := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0]; simp; omega
    have e1 : (∑ x ∈ range k, (lo n d + x)) * 2 + k = 2 * k * lo n d + k * k := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul, sum_range_id_mul_two]
      have h3 : k * (k - 1) + k = k * k := by
        rw [Nat.mul_sub_one]; have := Nat.le_mul_self k; omega
      linarith
    have e2 : (∑ x ∈ range k, (lo n d + x)) + (∑ x ∈ range k, (m - (lo n d + 1 + x))) + k =
        k * m := by
      rw [← sum_add_distrib]
      have : ∀ x ∈ range k, lo n d + x + (m - (lo n d + 1 + x)) = m - 1 := by
        intro x hx; rw [mem_range] at hx; rw [hℓ]; omega
      rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]
      obtain ⟨m1, rfl⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    obtain ⟨j, hj⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
    by_cases hpar : (m + n) % 2 = 0
    · -- `m + n` even: `2 Bb d + n = mn` and `m = 2 lo + n`
      have hd2 : 2 * d = m + n - 2 := by rw [heq]; unfold dstar; omega
      rw [show m + n - 1 - d = d + 1 by omega, hBs, hLn] at hC
      have hm2 : m = 2 * lo n d + n := by rw [hℓ]; omega
      have e2' : (∑ x ∈ range k, (lo n d + x)) + (∑ x ∈ range k, (m - (lo n d + 1 + x))) + k =
          2 * k * lo n d + k * k + k * j := by rw [e2, hm2, hj]; ring
      have hkj : j ≤ k * j := Nat.le_mul_of_pos_left j hk0
      have hjn : 1 ≤ j := by omega
      have hN : 2 * Bb m n d + n = m * n := by omega
      linarith
    · -- `m + n` odd: `2 Bb d = mn` and `m + 1 = 2 lo + n`
      have hd2 : 2 * d = m + n - 1 := by rw [heq]; unfold dstar; omega
      rw [show m + n - 1 - d = d by omega] at hC
      have hm2 : m + 1 = 2 * lo n d + n := by rw [hℓ]; omega
      have e2' : (∑ x ∈ range k, (lo n d + x)) + (∑ x ∈ range k, (m - (lo n d + 1 + x))) +
          2 * k = 2 * k * lo n d + k * k + k * j := by
        rw [show 2 * k = k + k by ring, ← add_assoc, e2, ← mul_add_one, hm2, hj]; ring
      have hN : 2 * Bb m n d = m * n := by omega
      have hkj : 0 ≤ k * j := Nat.zero_le _
      linarith
  · -- ranks `d` and `d + 1` both carry the upper weight
    have : k' = k := by rw [hk']; rw [if_neg (by omega)]; omega
    rw [this, P_high m n hgt (k := k), P_high m n hgt (k := L m n d),
      P_high m n (show dstar m n < d + 1 by omega),
      W_high m n hnm hn (m + n - 2 - d) d (by omega) (by omega),
      show lo n (d + 1) = lo n d + 1 by simp only [lo]; omega]
    rw [sum_succ_terms (f := fun x => m - (lo n d + x)) (g := fun x => m - (lo n d + 1 + x))
      (fun x hx => by beta_reduce; simp only [lo]; rw [hLd] at hkL; omega)]
    omega

end Weights

end Miura
