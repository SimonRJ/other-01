import Other01.Compression
import Other01.Weights

/-!
# The slowest chain (Section 5): `disp φ ≤ D(m, n)` for every integer `1`-Lipschitz `φ`

The sublevel sets of a `1`-Lipschitz function form a chain `c_ℓ` with
`c_{ℓ+1} ≥ |N[{φ ≤ ℓ}]| ≥ c_ℓ + |J(c_ℓ)|` (isoperimetry).  The step price then shows that each
level contributes at most the increase of the prefix weight `Lam`, and the total weight is the
dispersion of the antidiagonal function.
-/

open Finset

namespace Miura

/-- The antidiagonal function `a(i, j) = i + j` (zero-based). -/
def antidiag (m n : ℕ) : Fin m × Fin n → ℤ := fun u => (u.1.val : ℤ) + u.2.val

/-- The paper's `D(m, n) = min_K ∑_{i,j} |(i + j) - K|`. -/
noncomputable def Dmn (m n : ℕ) : ℕ := disp (antidiag m n)

/-- `1`-Lipschitz functions on the grid. -/
def IsLipschitz {m n : ℕ} (φ : Fin m × Fin n → ℤ) : Prop :=
  ∀ u v, (grid m n).Adj u v → |φ u - φ v| ≤ 1

lemma subCount_antidiag (m n : ℕ) (t : ℕ) :
    subCount (antidiag m n) (0 + t) = Bb m n (t + 1) := by
  unfold subCount Bb antidiag rk
  congr 1; ext u; simp only [mem_filter, mem_univ, true_and]; omega

/-- The antidiagonal dispersion is the total weight `Lam (mn)`. -/
theorem Dmn_eq_Lam {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) : Dmn m n = Lam m n (m * n) := by
  have hm : 1 ≤ m := by omega
  rw [Lam_top m n hnm hn, Dmn, disp_eq_levelSum (antidiag m n) 0 (m + n - 2)]
  · rw [levelSum]
    simp_rw [subCount_antidiag]
    rw [show m + n - 1 = (m + n - 2) + 1 by omega, sum_range_succ' _ (m + n - 2), Bb_zero]
    simp [wt]
  · intro v; unfold antidiag; have := v.1.isLt; have := v.2.isLt
    constructor <;> omega

/-- Corollary 5.1 for `n ≤ m`. -/
theorem disp_le_Dmn_of_le {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) (φ : Fin m × Fin n → ℤ)
    (hφ : IsLipschitz φ) : disp φ ≤ Dmn m n := by
  have hm : 1 ≤ m := by omega
  rw [Dmn_eq_Lam hnm hn]
  haveI : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  set lo := univ.inf' univ_nonempty φ
  set hi := univ.sup' univ_nonempty φ
  have hlo : ∀ v, lo ≤ φ v := fun v => inf'_le _ (mem_univ v)
  have hhi : ∀ v, φ v ≤ hi := fun v => le_sup' _ (mem_univ v)
  set H := (hi - lo).toNat
  have hr : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H := by
    intro v; have := hlo v; have := hhi v; constructor <;> omega
  rw [disp_eq_levelSum φ lo H hr, levelSum]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [hcard]
  set c : ℕ → ℕ := fun t => subCount φ (lo + t) with hc
  have hcmono : Monotone c := fun a b h => subCount_mono φ (by simp; omega)
  have hcle : ∀ t, c t ≤ m * n := fun t => hcard ▸ subCount_le φ _
  have hterm : ∀ t, wt (m * n) (c t) ≤ Lam m n (c (t + 1)) - Lam m n (c t) := by
    intro t
    by_cases h0 : c t = 0
    · rw [h0]; simp [wt]
    by_cases hN : c t = m * n
    · rw [hN]; simp [wt]
    have hpos : 0 < c t := Nat.pos_of_ne_zero h0
    have hlt : c t < m * n := lt_of_le_of_ne (hcle t) hN
    set S := univ.filter fun v => φ v ≤ lo + t
    have hS : S.card = c t := rfl
    have hsub : cnbhd (grid m n) S ⊆ univ.filter fun v => φ v ≤ lo + (t + 1 : ℕ) := by
      intro v hv
      simp only [cnbhd, mem_filter, mem_univ, true_and, S] at hv ⊢
      rcases hv with hv | ⟨u, hu, hadj⟩
      · push_cast; omega
      · have := hφ u v hadj; rw [abs_le] at this; push_cast; omega
    have h1 : (cnbhd (grid m n) S).card ≤ c (t + 1) := card_le_card hsub
    have h2 := iso hnm hn S (by rw [hS]; exact hpos) (by rw [hS]; exact hlt)
    rw [hS] at h2
    have h3 := (step_price m n hnm hn hpos hlt).2
    have h4 := Lam_mono m n (show c t + Jsz m n (c t) ≤ c (t + 1) by omega)
    omega
  calc ∑ t ∈ range H, wt (m * n) (subCount φ (lo + t))
      = ∑ t ∈ range H, wt (m * n) (c t) := rfl
    _ ≤ ∑ t ∈ range H, (Lam m n (c (t + 1)) - Lam m n (c t)) := sum_le_sum (fun t _ => hterm t)
    _ = Lam m n (c H) - Lam m n (c 0) := sum_range_tsub ((Lam_mono m n).comp hcmono) H
    _ ≤ Lam m n (m * n) := by
      have := Lam_mono m n (hcle H); omega

lemma spread_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (φ : β → ℤ) (K : ℤ) :
    spread (φ ∘ e) K = spread φ K := by
  unfold spread; exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma disp_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (φ : β → ℤ) :
    disp (φ ∘ e) = disp φ := by
  unfold disp; congr 1; ext x; simp [spread_comp_equiv]

lemma Dmn_comm (m n : ℕ) : Dmn n m = Dmn m n := by
  unfold Dmn
  rw [← disp_comp_equiv (Equiv.prodComm (Fin n) (Fin m)) (antidiag m n)]
  congr 1; funext u; simp [antidiag, add_comm]

/-- Corollary 5.1: every integer `1`-Lipschitz function on the grid has `disp φ ≤ D(m, n)`. -/
theorem disp_le_Dmn {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (φ : Fin m × Fin n → ℤ)
    (hφ : IsLipschitz φ) : disp φ ≤ Dmn m n := by
  rcases le_total n m with h | h
  · exact disp_le_Dmn_of_le h hn φ hφ
  · rw [← Dmn_comm, ← disp_comp_equiv (Equiv.prodComm (Fin n) (Fin m)) φ]
    apply disp_le_Dmn_of_le h hm
    intro u v huv
    exact hφ _ _ (grid_adj_swap.2 huv)

end Miura
