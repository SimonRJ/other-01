import Mathlib.Algebra.BigOperators.Fin
import Other01.FlipGraph
import Other01.ShadowBound

/-!
# Vertex isoperimetry in the grid by compression

For an arbitrary set `A` of cells we compress every column downwards and then every row to the
left.  Neither step increases the closed neighbourhood, and the result is an order ideal whose
column heights `b` are nonincreasing.  Combined with `shadow_bound` this gives
`|N[A]| ≥ |A| + |J(|A|)|` for every set `A` (Proposition 3.3, extended from order ideals to
arbitrary sets; this is the standard compression argument and replaces the paper's appeal to
Gupta's monotone reduction).
-/

open Finset SimpleGraph

namespace Miura

open Classical

/-- The closed neighbourhood `N[A]` of a set of vertices. -/
noncomputable def cnbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) : Finset V :=
  univ.filter fun v => v ∈ A ∨ ∃ u ∈ A, G.Adj u v

lemma subset_cnbhd {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) : A ⊆ cnbhd G A := by
  intro v hv; simp [cnbhd, hv]

lemma downclosed_range (S : Finset ℕ) (h : ∀ x ∈ S, ∀ y ≤ x, y ∈ S) (y : ℕ) :
    y ∈ S ↔ y < S.card := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hEq : S = range (S.max' hS + 1) := by
      ext z; simp only [mem_range]
      constructor
      · intro hz; have := S.le_max' z hz; omega
      · intro hz; exact h _ (S.max'_mem hS) z (by omega)
    rw [hEq, card_range, mem_range]

lemma downclosed_fin {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (hP : ∀ i i' : Fin m, i'.val ≤ i.val → P i → P i')
    (i : Fin m) : P i ↔ i.val < (univ.filter P).card := by
  have hcard : ((univ.filter P).image Fin.val).card = (univ.filter P).card :=
    card_image_of_injective _ Fin.val_injective
  have hdc : ∀ x ∈ (univ.filter P).image Fin.val, ∀ y ≤ x, y ∈ (univ.filter P).image Fin.val := by
    intro x hx y hy
    simp only [mem_image, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨⟨y, by omega⟩, hP a _ (by simpa using hy) ha, rfl⟩
  rw [← hcard, ← downclosed_range _ hdc]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨i, h, rfl⟩
  · rintro ⟨a, ha, hai⟩; rwa [← Fin.ext hai]

lemma card_filter_fin_lt (m c : ℕ) : (univ.filter fun i : Fin m => i.val < c).card = min c m := by
  rw [← card_range (min c m)]
  apply card_bij (fun i _ => i.val)
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; simp only [mem_range]
    have := i.isLt; omega
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb; simp only [mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, rfl⟩

section Columns
variable {m n : ℕ}

/-- Column `j` of a set of cells. -/
noncomputable def col (A : Finset (Fin m × Fin n)) (j : Fin n) : Finset (Fin m) :=
  univ.filter fun i => (i, j) ∈ A

/-- Column heights (column sizes), extended by `0` beyond the last column. -/
noncomputable def ht (A : Finset (Fin m × Fin n)) (j : ℕ) : ℕ :=
  if h : j < n then (col A ⟨j, h⟩).card else 0

lemma ht_le (A : Finset (Fin m × Fin n)) (j : ℕ) : ht A j ≤ m := by
  unfold ht; split_ifs
  · exact (card_le_univ _).trans (by simp)
  · omega

lemma ht_zero (A : Finset (Fin m × Fin n)) (j : ℕ) (h : n ≤ j) : ht A j = 0 := by
  unfold ht; rw [dif_neg (by omega)]

lemma card_eq_sum_ht (A : Finset (Fin m × Fin n)) : A.card = ∑ j ∈ range n, ht A j := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ht A j)]
  apply sum_congr rfl; intro j _
  rw [ht, dif_pos j.isLt]
  apply card_bij (fun u _ => u.1)
  · intro u hu
    simp only [mem_filter] at hu
    simp only [col, mem_filter, mem_univ, true_and, Fin.eta]
    rw [← hu.2]; exact hu.1
  · intro a ha b hb hab
    simp only [mem_filter] at ha hb
    exact Prod.ext hab (ha.2.trans hb.2.symm)
  · intro i hi
    simp only [col, mem_filter, mem_univ, true_and, Fin.eta] at hi
    exact ⟨(i, j), by simp [hi], rfl⟩

/-- The column functional `∑_j max (ã(b_j), b_{j-1}, b_{j+1})`. -/
def Gs (m n : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range n, max (atil m (b j)) (max (prevH b j) (b (j + 1)))

lemma atil_le_card (S : Finset (Fin m)) :
    atil m S.card ≤ (univ.filter fun i : Fin m => i ∈ S ∨ ∃ i' ∈ S, (pathGraph m).Adj i' i).card := by
  set T := univ.filter fun i : Fin m => i ∈ S ∨ ∃ i' ∈ S, (pathGraph m).Adj i' i
  have hST : S ⊆ T := by intro i hi; simp [T, hi]
  have hle1 : atil m S.card ≤ S.card + 1 := by unfold atil; split_ifs <;> omega
  have hlem : atil m S.card ≤ m := by unfold atil; split_ifs <;> omega
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, atil]
  by_cases hTS : T = S
  · -- `S` is closed under neighbours, hence everything
    have hclosed : ∀ i, i ∈ T → i ∈ S := fun i hi => hTS ▸ hi
    have step : ∀ k (h : k + 1 < m), (⟨k, by omega⟩ : Fin m) ∈ S ↔ (⟨k + 1, h⟩ : Fin m) ∈ S := by
      intro k h
      constructor
      · intro hk; apply hclosed; simp only [T, mem_filter, mem_univ, true_and]
        right; exact ⟨_, hk, by rw [pathGraph_adj]; left; rfl⟩
      · intro hk; apply hclosed; simp only [T, mem_filter, mem_univ, true_and]
        right; exact ⟨_, hk, by rw [pathGraph_adj]; right; rfl⟩
    have hm : 0 < m := by obtain ⟨x, _⟩ := hS; exact Fin.pos x
    have all : ∀ k (h : k < m), (⟨k, h⟩ : Fin m) ∈ S ↔ (⟨0, hm⟩ : Fin m) ∈ S := by
      intro k
      induction k with
      | zero => intro h; rfl
      | succ k ih => intro h; rw [← step k h]; exact ih (by omega)
    obtain ⟨x, hx⟩ := hS
    have h0 : (⟨0, hm⟩ : Fin m) ∈ S := (all x.val x.isLt).1 (by simpa using hx)
    have huniv : T = univ := by
      rw [hTS, eq_univ_iff_forall]; intro i; exact (all i.val i.isLt).2 h0
    rw [huniv, card_univ, Fintype.card_fin]; exact hlem
  · have hlt : S.card < T.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, Ne.symm hTS⟩)
    omega

/-- Lower bound for each column of the closed neighbourhood. -/
lemma ht_cnbhd_ge (A : Finset (Fin m × Fin n)) (j : ℕ) (hj : j < n) :
    max (atil m (ht A j)) (max (prevH (ht A) j) (ht A (j + 1))) ≤ ht (cnbhd (grid m n) A) j := by
  have hR : ht (cnbhd (grid m n) A) j = (col (cnbhd (grid m n) A) ⟨j, hj⟩).card := by
    rw [ht, dif_pos hj]
  rw [hR]
  apply max_le
  · rw [ht, dif_pos hj]
    refine (atil_le_card _).trans (card_le_card ?_)
    intro i hi
    simp only [mem_filter, mem_univ, true_and, col] at hi ⊢
    simp only [cnbhd, mem_filter, mem_univ, true_and]
    rcases hi with hi | ⟨i', hi', hadj⟩
    · left; exact hi
    · right; refine ⟨(i', ⟨j, hj⟩), hi', ?_⟩
      rw [pathGraph_adj] at hadj; rw [grid_adj]; left; exact ⟨hadj, rfl⟩
  apply max_le
  · unfold prevH
    split_ifs with h0
    · omega
    · rw [ht, dif_pos (by omega)]
      apply card_le_card_of_injOn (fun i => i)
      · intro i hi
        simp only [col, mem_filter, mem_univ, true_and, cnbhd, coe_filter, Set.mem_setOf_eq] at hi ⊢
        right; refine ⟨(i, ⟨j - 1, by omega⟩), hi, ?_⟩
        rw [grid_adj]; right; refine ⟨Or.inl (by simp; omega), rfl⟩
      · intro a _ b _ h; exact h
  · by_cases h1 : j + 1 < n
    · rw [ht, dif_pos h1]
      apply card_le_card_of_injOn (fun i => i)
      · intro i hi
        simp only [col, mem_filter, mem_univ, true_and, cnbhd, coe_filter, Set.mem_setOf_eq] at hi ⊢
        right; refine ⟨(i, ⟨j + 1, h1⟩), hi, ?_⟩
        rw [grid_adj]; right; refine ⟨Or.inr (by simp), rfl⟩
      · intro a _ b _ h; exact h
    · rw [ht_zero A (j + 1) (by omega)]; omega

lemma Gs_le_card (A : Finset (Fin m × Fin n)) : Gs m n (ht A) ≤ (cnbhd (grid m n) A).card := by
  rw [card_eq_sum_ht (cnbhd (grid m n) A), Gs]
  apply sum_le_sum; intro j hj; rw [mem_range] at hj
  exact ht_cnbhd_ge A j hj

/-- The column-compressed set with heights `b`. -/
noncomputable def cmp (b : ℕ → ℕ) : Finset (Fin m × Fin n) := univ.filter fun u => u.1.val < b u.2.val

lemma mem_cmp {b : ℕ → ℕ} {u : Fin m × Fin n} : u ∈ cmp b ↔ u.1.val < b u.2.val := by simp [cmp]

lemma ht_cmp {b : ℕ → ℕ} (hbm : ∀ j, b j ≤ m) (hb0 : ∀ j, n ≤ j → b j = 0) (j : ℕ) :
    ht (cmp (m := m) (n := n) b) j = b j := by
  unfold ht
  split_ifs with h
  · have : col (cmp (m := m) (n := n) b) ⟨j, h⟩ = univ.filter fun i : Fin m => i.val < b j := by
      ext i; simp [col, cmp]
    rw [this, card_filter_fin_lt]; have := hbm j; omega
  · rw [hb0 j (by omega)]

lemma card_cmp {b : ℕ → ℕ} (hbm : ∀ j, b j ≤ m) (hb0 : ∀ j, n ≤ j → b j = 0) :
    (cmp (m := m) (n := n) b).card = ∑ j ∈ range n, b j := by
  rw [card_eq_sum_ht]; apply sum_congr rfl; intro j _; exact ht_cmp hbm hb0 j

lemma col_cnbhd_cmp {b : ℕ → ℕ} (hbm : ∀ j, b j ≤ m) (hb0 : ∀ j, n ≤ j → b j = 0) (j : Fin n) :
    col (cnbhd (grid m n) (cmp b)) j =
      univ.filter fun i : Fin m => i.val < max (atil m (b j)) (max (prevH b j) (b (j + 1))) := by
  ext i
  simp only [col, cnbhd, mem_filter, mem_univ, true_and, mem_cmp]
  have him := i.isLt
  have hjn := j.isLt
  constructor
  · rintro (h | ⟨u, hu, hadj⟩)
    · simp only [lt_max_iff]; left; unfold atil; split_ifs <;> omega
    · rw [grid_adj] at hadj
      simp only [lt_max_iff]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only at h1 h2
      · rw [h2] at hu; left; unfold atil; split_ifs <;> omega
      · rw [h2] at hu
        rcases h1 with h1 | h1
        · right; left; unfold prevH; rw [if_neg (by omega)]
          rw [show (j : ℕ) - 1 = u.2.val by omega]; exact hu
        · right; right; rw [show (j : ℕ) + 1 = u.2.val by omega]; exact hu
  · intro h
    simp only [lt_max_iff] at h
    rcases h with h | h | h
    · unfold atil at h
      split_ifs at h with hb
      · omega
      · by_cases hi : i.val < b j
        · left; exact hi
        · right
          refine ⟨(⟨i.val - 1, by omega⟩, j), by simp; omega, ?_⟩
          rw [grid_adj]; left; refine ⟨Or.inl (by simp; omega), rfl⟩
    · unfold prevH at h
      split_ifs at h with hj0
      · omega
      · right
        refine ⟨(i, ⟨j.val - 1, by omega⟩), by simpa using h, ?_⟩
        rw [grid_adj]; right; refine ⟨Or.inl (by simp; omega), rfl⟩
    · by_cases hj1 : j.val + 1 < n
      · right
        refine ⟨(i, ⟨j.val + 1, hj1⟩), by simpa using h, ?_⟩
        rw [grid_adj]; right; refine ⟨Or.inr (by simp), rfl⟩
      · rw [hb0 _ (by omega)] at h; omega

lemma card_cnbhd_cmp {b : ℕ → ℕ} (hbm : ∀ j, b j ≤ m) (hb0 : ∀ j, n ≤ j → b j = 0) :
    (cnbhd (grid m n) (cmp b)).card = Gs m n b := by
  rw [card_eq_sum_ht, Gs]
  apply sum_congr rfl; intro j hj; rw [mem_range] at hj
  rw [ht, dif_pos hj, col_cnbhd_cmp hbm hb0, card_filter_fin_lt]
  have := hbm j; have := hbm (j + 1)
  have : atil m (b j) ≤ m := by unfold atil; split_ifs <;> omega
  have : prevH b j ≤ m := by unfold prevH; split_ifs <;> simp [hbm]
  simp only
  omega

end Columns

section Transpose
variable {m n : ℕ}

/-- Transposition of a set of cells. -/
noncomputable def tr (A : Finset (Fin m × Fin n)) : Finset (Fin n × Fin m) :=
  A.map ⟨Prod.swap, Prod.swap_injective⟩

lemma mem_tr {A : Finset (Fin m × Fin n)} {v : Fin n × Fin m} : v ∈ tr A ↔ v.swap ∈ A := by
  simp only [tr, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨v.swap, h, by simp⟩

lemma card_tr (A : Finset (Fin m × Fin n)) : (tr A).card = A.card := card_map _

lemma grid_adj_swap {u v : Fin n × Fin m} : (grid m n).Adj u.swap v.swap ↔ (grid n m).Adj u v := by
  simp only [grid, boxProd_adj, Prod.fst_swap, Prod.snd_swap]; tauto

lemma cnbhd_tr (A : Finset (Fin m × Fin n)) : cnbhd (grid n m) (tr A) = tr (cnbhd (grid m n) A) := by
  ext v
  simp only [cnbhd, mem_filter, mem_univ, true_and, mem_tr]
  constructor
  · rintro (h | ⟨u, hu, hadj⟩)
    · left; exact h
    · right; exact ⟨u.swap, hu, grid_adj_swap.2 hadj⟩
  · rintro (h | ⟨w, hw, hadj⟩)
    · left; exact h
    · right; refine ⟨w.swap, by simpa using hw, ?_⟩
      rw [← grid_adj_swap]; simpa using hadj

lemma card_cnbhd_tr (A : Finset (Fin m × Fin n)) :
    (cnbhd (grid n m) (tr A)).card = (cnbhd (grid m n) A).card := by
  rw [cnbhd_tr, card_tr]

end Transpose

/-- Double compression: every set has an order ideal of the same size, with nonincreasing column
heights `b`, whose closed neighbourhood is no larger. -/
theorem compress {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    ∃ b : ℕ → ℕ, (∀ j, b j ≤ m) ∧ (∀ j j', j ≤ j' → b j' ≤ b j) ∧
      ∑ j ∈ range n, b j = A.card ∧
      ∑ j ∈ range n, max (atil m (b j)) (prevH b j) ≤ (cnbhd (grid m n) A).card := by
  set a := ht A with ha
  have ham : ∀ j, a j ≤ m := ht_le A
  have ha0 : ∀ j, n ≤ j → a j = 0 := ht_zero A
  set C1 : Finset (Fin m × Fin n) := cmp a
  have hC1 : (cnbhd (grid m n) C1).card ≤ (cnbhd (grid m n) A).card := by
    rw [card_cnbhd_cmp ham ha0]; exact Gs_le_card A
  have hC1c : C1.card = A.card := by rw [card_cmp ham ha0, card_eq_sum_ht]
  set T := tr C1
  set r := ht T with hr
  have hrm : ∀ i, r i ≤ n := ht_le T
  have hr0 : ∀ i, m ≤ i → r i = 0 := ht_zero T
  -- `r i = #{j : i < a j}` is nonincreasing in `i`
  have hrcol : ∀ i (hi : i < m), col T ⟨i, hi⟩ = univ.filter fun j : Fin n => i < a j.val := by
    intro i hi; ext j
    simp [col, T, mem_tr, C1, mem_cmp]
  have hranti : ∀ i i', i ≤ i' → r i' ≤ r i := by
    intro i i' hii'
    by_cases hi' : i' < m
    · rw [hr, ht, ht, dif_pos hi', dif_pos (by omega), hrcol, hrcol]
      apply card_le_card; intro j; simp only [mem_filter, mem_univ, true_and]; omega
    · rw [hr0 i' (by omega)]; omega
  set C2 : Finset (Fin n × Fin m) := cmp r
  have hC2 : (cnbhd (grid n m) C2).card ≤ (cnbhd (grid m n) C1).card := by
    rw [card_cnbhd_cmp hrm hr0, ← card_cnbhd_tr C1]; exact Gs_le_card T
  have hC2c : C2.card = C1.card := by
    rw [card_cmp hrm hr0, ← card_eq_sum_ht T, card_tr]
  set E := tr C2
  set b := ht E with hb
  have hbm : ∀ j, b j ≤ m := ht_le E
  have hb0 : ∀ j, n ≤ j → b j = 0 := ht_zero E
  -- `E` is the compressed set with heights `b`
  have hEmem : ∀ (i : Fin m) (j : Fin n), (i, j) ∈ E ↔ j.val < r i.val := by
    intro i j; simp [E, mem_tr, C2, mem_cmp]
  have hbcol : ∀ (j : Fin n), b j.val = (univ.filter fun i : Fin m => j.val < r i.val).card := by
    intro j; rw [hb, ht, dif_pos j.isLt]; congr 1; ext i; simp [col, hEmem]
  have hEcmp : E = cmp b := by
    ext ⟨i, j⟩
    rw [hEmem, mem_cmp, hbcol j]
    dsimp only
    exact downclosed_fin (fun i : Fin m => j.val < r i.val)
      (fun i i' h hi => lt_of_lt_of_le hi (hranti _ _ h)) i
  have hbanti : ∀ j j', j ≤ j' → b j' ≤ b j := by
    intro j j' hjj'
    by_cases hj' : j' < n
    · rw [hbcol ⟨j', hj'⟩, hbcol ⟨j, by omega⟩]
      apply card_le_card; intro i; simp only [mem_filter, mem_univ, true_and]; omega
    · rw [hb0 j' (by omega)]; omega
  refine ⟨b, hbm, hbanti, ?_, ?_⟩
  · rw [← card_cmp hbm hb0, ← hEcmp, card_tr, hC2c, hC1c]
  · have hG : (cnbhd (grid m n) E).card = Gs m n b := by rw [hEcmp, card_cnbhd_cmp hbm hb0]
    have hGd : Gs m n b = ∑ j ∈ range n, max (atil m (b j)) (prevH b j) := by
      unfold Gs; apply sum_congr rfl; intro j _
      have h1 := hbanti j (j + 1) (by omega)
      have h2 := le_atil (hbm j)
      omega
    have hE : (cnbhd (grid m n) E).card = (cnbhd (grid n m) C2).card := by
      rw [← card_cnbhd_tr C2]
    omega

/-- Vertex isoperimetry in the grid: `|N[A]| ≥ |A| + |J(|A|)|` for `0 < |A| < mn`. -/
theorem iso {m n : ℕ} (hnm : n ≤ m) (hn : 1 ≤ n) (A : Finset (Fin m × Fin n))
    (h0 : 0 < A.card) (hN : A.card < m * n) :
    A.card + Jsz m n A.card ≤ (cnbhd (grid m n) A).card := by
  obtain ⟨b, hbm, hbanti, hsum, hle⟩ := compress A
  rw [← hsum] at h0 hN ⊢
  exact (shadow_bound hnm hn hbanti hbm h0 hN).trans hle

end Miura
