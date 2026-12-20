import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic.Linarith

/-!
# Median dispersion and the level-crossing identity

For a function `φ : V → ℤ` on a finite set, `spread φ K = ∑ v, |φ v - K|` and the
median dispersion is `disp φ = min_K spread φ K`.  We prove the level-crossing identity
(equation (1) of the paper): `disp φ = ∑_ℓ min (c_ℓ, N - c_ℓ)`, where `c_ℓ` is the number of
points with `φ ≤ ℓ`.
-/

open Finset

namespace Miura

variable {V : Type*} [Fintype V]

/-- `spread φ K = ∑ v, |φ v - K|`. -/
def spread (φ : V → ℤ) (K : ℤ) : ℕ := ∑ v, (φ v - K).natAbs

/-- Median dispersion `disp φ = min_{K ∈ ℤ} ∑ v, |φ v - K|`. -/
noncomputable def disp (φ : V → ℤ) : ℕ := sInf (Set.range (spread φ))

lemma disp_le (φ : V → ℤ) (K : ℤ) : disp φ ≤ spread φ K := Nat.sInf_le ⟨K, rfl⟩

lemma exists_spread_eq_disp (φ : V → ℤ) : ∃ K, spread φ K = disp φ :=
  Nat.sInf_mem (Set.range_nonempty _)

lemma le_disp {φ : V → ℤ} {c : ℕ} (h : ∀ K, c ≤ spread φ K) : c ≤ disp φ := by
  obtain ⟨K, hK⟩ := exists_spread_eq_disp φ
  rw [← hK]; exact h K

/-- Number of points at or below level `ℓ`. -/
def subCount (φ : V → ℤ) (ℓ : ℤ) : ℕ := (univ.filter fun v => φ v ≤ ℓ).card

/-- The weight `w_N(s) = min(s, N - s)`. -/
def wt (N s : ℕ) : ℕ := min s (N - s)

lemma subCount_le (φ : V → ℤ) (ℓ : ℤ) : subCount φ ℓ ≤ Fintype.card V := by
  unfold subCount; exact (card_filter_le _ _).trans (le_of_eq card_univ)

lemma subCount_mono (φ : V → ℤ) {ℓ ℓ' : ℤ} (h : ℓ ≤ ℓ') : subCount φ ℓ ≤ subCount φ ℓ' := by
  unfold subCount
  apply card_le_card
  intro v; simp only [mem_filter, mem_univ, true_and]; intro hv; exact hv.trans h

lemma subCount_top (φ : V → ℤ) (ℓ : ℤ) (h : ∀ v, φ v ≤ ℓ) : subCount φ ℓ = Fintype.card V := by
  unfold subCount
  rw [filter_true_of_mem (fun v _ => h v), card_univ]

/-- The level sum `∑_{t < H} w_N(c_{lo + t})`. -/
def levelSum (φ : V → ℤ) (lo : ℤ) (H : ℕ) : ℕ :=
  ∑ t ∈ range H, wt (Fintype.card V) (subCount φ (lo + t))

lemma natAbs_eq_count (x K lo : ℤ) (H : ℕ) (hx0 : lo ≤ x) (hx1 : x ≤ lo + H) (hK0 : lo ≤ K)
    (hK1 : K ≤ lo + H) :
    (x - K).natAbs = ((range H).filter (fun t : ℕ => lo + t < K ∧ x ≤ lo + t)).card +
      ((range H).filter (fun t : ℕ => K ≤ lo + t ∧ lo + t < x)).card := by
  have h1 : (range H).filter (fun t : ℕ => lo + t < K ∧ x ≤ lo + t) =
      Ico (x - lo).toNat (K - lo).toNat := by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
  have h2 : (range H).filter (fun t : ℕ => K ≤ lo + t ∧ lo + t < x) =
      Ico (K - lo).toNat (x - lo).toNat := by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [h1, h2, Nat.card_Ico, Nat.card_Ico]; omega

lemma spread_eq_sum (φ : V → ℤ) (lo : ℤ) (H : ℕ) (hφ : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H) (K : ℤ)
    (hK0 : lo ≤ K) (hK1 : K ≤ lo + H) :
    spread φ K = ∑ t ∈ range H, (if lo + t < K then subCount φ (lo + t)
      else Fintype.card V - subCount φ (lo + t)) := by
  classical
  unfold spread
  have key : ∀ v, (φ v - K).natAbs = ∑ t ∈ range H, (if lo + t < K then
      (if φ v ≤ lo + t then 1 else 0) else (if lo + t < φ v then 1 else 0)) := by
    intro v
    rw [natAbs_eq_count (φ v) K lo H (hφ v).1 (hφ v).2 hK0 hK1, card_filter, card_filter,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    split_ifs <;> omega
  rw [sum_congr rfl (fun v _ => key v), sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases h : lo + (t : ℤ) < K
  · simp only [h, if_true]
    rw [sum_boole]; simp [subCount]
  · simp only [h, if_false]
    rw [sum_boole]
    have := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset V))
      (fun v => φ v ≤ lo + t)
    simp only [card_univ, not_le] at this
    simp only [subCount, Nat.cast_id]
    omega

lemma levelSum_le_spread (φ : V → ℤ) (lo : ℤ) (H : ℕ) (hφ : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H)
    (K : ℤ) (hK0 : lo ≤ K) (hK1 : K ≤ lo + H) : levelSum φ lo H ≤ spread φ K := by
  rw [spread_eq_sum φ lo H hφ K hK0 hK1, levelSum]
  apply sum_le_sum
  intro t _
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma spread_clamp_low (φ : V → ℤ) (lo : ℤ) (hφ : ∀ v, lo ≤ φ v) (K : ℤ) (hK : K < lo) :
    spread φ lo ≤ spread φ K := by
  unfold spread
  apply sum_le_sum; intro v _
  have := hφ v; omega

lemma spread_clamp_high (φ : V → ℤ) (hi : ℤ) (hφ : ∀ v, φ v ≤ hi) (K : ℤ) (hK : hi < K) :
    spread φ hi ≤ spread φ K := by
  unfold spread
  apply sum_le_sum; intro v _
  have := hφ v; omega

lemma levelSum_le_disp (φ : V → ℤ) (lo : ℤ) (H : ℕ) (hφ : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H) :
    levelSum φ lo H ≤ disp φ := by
  apply le_disp
  intro K
  by_cases h0 : K < lo
  · exact (levelSum_le_spread φ lo H hφ lo le_rfl (by omega)).trans
      (spread_clamp_low φ lo (fun v => (hφ v).1) K h0)
  by_cases h1 : lo + H < K
  · exact (levelSum_le_spread φ lo H hφ (lo + H) (by omega) le_rfl).trans
      (spread_clamp_high φ (lo + H) (fun v => (hφ v).2) K h1)
  exact levelSum_le_spread φ lo H hφ K (by omega) (by omega)

lemma exists_spread_eq_levelSum (φ : V → ℤ) (lo : ℤ) (H : ℕ)
    (hφ : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H) : ∃ K, spread φ K = levelSum φ lo H := by
  classical
  set N := Fintype.card V
  have hex : ∃ t, t ≤ H ∧ N ≤ 2 * subCount φ (lo + t) := by
    refine ⟨H, le_rfl, ?_⟩
    rw [subCount_top φ _ (fun v => (hφ v).2)]; omega
  let t0 := Nat.find hex
  have ht0 : t0 ≤ H ∧ N ≤ 2 * subCount φ (lo + t0) := Nat.find_spec hex
  refine ⟨lo + t0, ?_⟩
  rw [spread_eq_sum φ lo H hφ (lo + t0) (by omega) (by have := ht0.1; omega), levelSum]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  have hle := subCount_le φ (lo + t)
  by_cases h : lo + (t : ℤ) < lo + t0
  · simp only [h, if_true, wt]
    have hlt : t < t0 := by omega
    have := Nat.find_min hex hlt
    have : ¬ (N ≤ 2 * subCount φ (lo + t)) := fun h' => this ⟨by omega, h'⟩
    omega
  · simp only [h, if_false, wt]
    have hmono := subCount_mono φ (show lo + (t0 : ℤ) ≤ lo + t by omega)
    have := ht0.2
    omega

theorem disp_eq_levelSum (φ : V → ℤ) (lo : ℤ) (H : ℕ) (hφ : ∀ v, lo ≤ φ v ∧ φ v ≤ lo + H) :
    disp φ = levelSum φ lo H := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := exists_spread_eq_levelSum φ lo H hφ
    rw [← hK]; exact disp_le φ K
  · exact levelSum_le_disp φ lo H hφ

end Miura
