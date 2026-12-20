import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Other01.ClosedForm

/-!
# Main results

* `Miura.edist_flipGraph` (Gupta's distance formula, in `FlipGraph.lean`).
* `Miura.disp_le_Dmn` (Corollary 5.1, in `Chain.lean`).
* `Miura.diam_flipGraph_eq_Dmn` (Theorem 5.2): `diam OFG(M_{m,n}) = D(m, n)`.
* `Miura.Dmn_closed_form` (Proposition 5.3, in `ClosedForm.lean`).
* `Miura.diam_flipGraph` (Theorem 1.2): the exact diameter formula.
-/

open Finset SimpleGraph

namespace Miura

variable {m n : ℕ} [NeZero m] [NeZero n]

lemma antidiag_step {u v : Fin m × Fin n} (h : (grid m n).Adj u v) :
    |((u.1.val : ℤ) + u.2.val) - ((v.1.val : ℤ) + v.2.val)| = 1 := by
  rw [abs_eq_one_iff]
  rw [grid_adj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val h2; omega
  · have := congrArg Fin.val h2; omega

/-- The corner gradient `h(i, j) = i + j`. -/
def gradUp : HeightFn m n where
  toFun u := (u.1.val : ℤ) + u.2.val
  isHeight := fun _ _ h => antidiag_step h
  corner := by simp

/-- The opposite corner gradient `h(i, j) = -(i + j)`. -/
def gradDown : HeightFn m n where
  toFun u := -((u.1.val : ℤ) + u.2.val)
  isHeight := by
    intro u v h
    have := antidiag_step h
    rw [show -((u.1.val : ℤ) + u.2.val) - -((v.1.val : ℤ) + v.2.val) =
      -(((u.1.val : ℤ) + u.2.val) - ((v.1.val : ℤ) + v.2.val)) by ring, abs_neg]
    exact this
  corner := by simp

lemma diffHalf_grad : diffHalf (gradUp (m := m) (n := n)) gradDown = antidiag m n := by
  funext u; simp only [diffHalf, gradUp, gradDown, antidiag]; omega

lemma edist_le_Dmn (hm : 2 ≤ m) (hn : 1 ≤ n) (f g : HeightFn m n) :
    (flipGraph m n).edist f g ≤ Dmn m n := by
  rw [edist_flipGraph hm]
  exact_mod_cast disp_le_Dmn (by omega) hn _ (diffHalf_lipschitz f g)

lemma ediam_flipGraph (hm : 2 ≤ m) (hn : 1 ≤ n) : (flipGraph m n).ediam = Dmn m n := by
  apply le_antisymm
  · exact ediam_le_of_edist_le (fun f g => edist_le_Dmn hm hn f g)
  · have : (flipGraph m n).edist gradUp gradDown = Dmn m n := by
      rw [edist_flipGraph hm, diffHalf_grad, Dmn]
    rw [← this]; exact edist_le_ediam

/-- **Theorem 5.2.** The diameter of the Miura-ori flip graph is `D(m, n)`.
(Stated for `m ≥ 2`; the paper assumes `m, n ≥ 2`.) -/
theorem diam_flipGraph_eq_Dmn (hm : 2 ≤ m) (hn : 1 ≤ n) : (flipGraph m n).diam = Dmn m n := by
  rw [diam, ediam_flipGraph hm hn]; rfl

/-- The flip graph is connected. -/
theorem flipGraph_connected (hm : 2 ≤ m) (hn : 1 ≤ n) : (flipGraph m n).Connected := by
  haveI : Nonempty (HeightFn m n) := ⟨gradUp⟩
  apply connected_of_ediam_ne_top
  rw [ediam_flipGraph hm hn]; exact ENat.coe_ne_top _

/-- **Theorem 1.2 (exact rectangular diameter).** For all `m, n ≥ 2`, with `r = min(m, n)`,
`s = max(m, n)` and `ε = 1` if `m + n` is odd and `0` otherwise,
`diam OFG(M_{m,n}) = (r / 12) (3 s² + r² - 4 + 3 ε)`. -/
theorem diam_flipGraph (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((flipGraph m n).diam : ℚ) =
      ((min m n : ℕ) : ℚ) / 12 *
        (3 * ((max m n : ℕ) : ℚ) ^ 2 + ((min m n : ℕ) : ℚ) ^ 2 - 4 +
          3 * (if Odd (m + n) then 1 else 0)) := by
  rw [diam_flipGraph_eq_Dmn hm (by omega)]
  have hodd : Odd (m + n) ↔ (m + n) % 2 = 1 := Nat.odd_iff
  rcases le_total n m with h | h
  · rw [min_eq_right h, max_eq_left h]
    have hc := Dmn_closed_form h (by omega)
    have hq : (12 : ℚ) * (Dmn m n : ℚ) =
        n * (3 * m ^ 2 + n ^ 2 - 4 + 3 * (if (m + n) % 2 = 1 then 1 else 0)) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hc
      push_cast at this
      split_ifs at this ⊢ <;> linarith
    simp only [hodd]
    split_ifs at hq ⊢ <;> linarith
  · rw [min_eq_left h, max_eq_right h, ← Dmn_comm]
    have hc := Dmn_closed_form h (by omega)
    have hq : (12 : ℚ) * (Dmn n m : ℚ) =
        m * (3 * n ^ 2 + m ^ 2 - 4 + 3 * (if (n + m) % 2 = 1 then 1 else 0)) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hc
      push_cast at this
      split_ifs at this ⊢ <;> linarith
    simp only [hodd, show n + m = m + n from add_comm n m] at hq ⊢
    split_ifs at hq ⊢ <;> linarith

end Miura
