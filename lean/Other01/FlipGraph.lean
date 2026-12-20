import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Other01.Dispersion

/-!
# The Miura-ori flip graph in the height-function model

Following Gupta, the faces of the `m × n` Miura-ori form the `m × n` grid graph
`pathGraph m □ pathGraph n`, and a vertex of the origami flip graph is a *height function*:
an integer labelling of the faces that changes by exactly one across every edge, normalised by
value `0` at the corner face `0`.  A flip changes the label of one face that is a strict
local minimum (raise it by `2`) or a strict local maximum (lower it by `2`); the result is then
renormalised so that the corner is `0` again.

The main result of this file is Gupta's distance formula: the flip distance between `f` and `g`
is the median dispersion of the integer function `(f - g) / 2`.
-/

open Finset SimpleGraph

namespace Miura

/-- The `m × n` grid graph of faces. -/
abbrev grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) := pathGraph m □ pathGraph n

variable {m n : ℕ}

lemma grid_adj {u v : Fin m × Fin n} :
    (grid m n).Adj u v ↔ ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
      ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1) := by
  simp [boxProd_adj, pathGraph_adj]

/-- A height function changes by exactly one across every edge of the grid. -/
def IsHeightFn (h : Fin m × Fin n → ℤ) : Prop :=
  ∀ u v, (grid m n).Adj u v → |h u - h v| = 1

/-- Vertices of the Miura-ori flip graph: height functions with value `0` at the corner. -/
@[ext] structure HeightFn (m n : ℕ) [NeZero m] [NeZero n] where
  /-- the labelling of the faces -/
  toFun : Fin m × Fin n → ℤ
  isHeight : IsHeightFn toFun
  corner : toFun 0 = 0

/-- `v` is a strict local minimum of `h`. -/
def IsStrictLocalMin (h : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u, (grid m n).Adj v u → h v < h u

/-- `v` is a strict local maximum of `h`. -/
def IsStrictLocalMax (h : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u, (grid m n).Adj v u → h u < h v

section
variable [NeZero m] [NeZero n]

/-- Renormalise a labelling so that the corner has label `0`. -/
def renorm (g : Fin m × Fin n → ℤ) : Fin m × Fin n → ℤ := fun u => g u - g 0

/-- `g` is obtained from `f` by flipping one face: raising a strict local minimum by `2` or
lowering a strict local maximum by `2`, followed by renormalisation. -/
def IsFlip (f g : HeightFn m n) : Prop :=
  ∃ v, (IsStrictLocalMin f.toFun v ∧
      g.toFun = renorm (Function.update f.toFun v (f.toFun v + 2))) ∨
    (IsStrictLocalMax f.toFun v ∧
      g.toFun = renorm (Function.update f.toFun v (f.toFun v - 2)))

variable (m n) in
/-- The Miura-ori flip graph `OFG(M_{m,n})` in Gupta's height-function model. -/
def flipGraph : SimpleGraph (HeightFn m n) := SimpleGraph.fromRel IsFlip

lemma abs_eq_one_iff (x : ℤ) : |x| = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h; rcases abs_choice x with h' | h' <;> omega
  · rintro (h | h) <;> simp [h]

lemma IsHeightFn.step {h : Fin m × Fin n → ℤ} (hh : IsHeightFn h) {u v : Fin m × Fin n}
    (huv : (grid m n).Adj u v) : h u - h v = 1 ∨ h u - h v = -1 :=
  (abs_eq_one_iff _).1 (hh u v huv)

/-- Parity of a height function: `h (i, j) ≡ h 0 + i + j (mod 2)`. -/
lemma IsHeightFn.parity {h : Fin m × Fin n → ℤ} (hh : IsHeightFn h) (i : Fin m) (j : Fin n) :
    (h (i, j) - h 0 - i.val - j.val) % 2 = 0 := by
  have hcol : ∀ k (hk : k < m), (h (⟨k, hk⟩, 0) - h 0 - k) % 2 = 0 := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have hadj : (grid m n).Adj (⟨k, by omega⟩, 0) (⟨k + 1, hk⟩, 0) := by
        rw [grid_adj]; left; simp
      rcases hh.step hadj with e | e <;> push_cast <;> omega
  have hrow : ∀ l (hl : l < n), (h (i, ⟨l, hl⟩) - h 0 - i.val - l) % 2 = 0 := by
    intro l
    induction l with
    | zero => intro hl; have := hcol i.val i.isLt; simpa using this
    | succ l ih =>
      intro hl
      have := ih (by omega)
      have hadj : (grid m n).Adj (i, ⟨l, by omega⟩) (i, ⟨l + 1, hl⟩) := by
        rw [grid_adj]; right; simp
      rcases hh.step hadj with e | e <;> push_cast <;> omega
  exact hrow j.val j.isLt

/-- Two vertices differ by an even constant shift off one face. -/
def Near (f g : HeightFn m n) : Prop :=
  ∃ K : ℤ, ∃ v, (∀ u, u ≠ v → g.toFun u = f.toFun u + 2 * K) ∧
    (g.toFun v = f.toFun v + 2 * K + 2 ∨ g.toFun v = f.toFun v + 2 * K - 2)

lemma near_of_isFlip {f g : HeightFn m n} (h : IsFlip f g) : Near f g := by
  obtain ⟨v, ⟨-, hg⟩ | ⟨-, hg⟩⟩ := h
  · by_cases hv : v = 0
    · subst hv
      refine ⟨-1, 0, fun u hu => ?_, Or.inl ?_⟩
      · rw [hg]; simp only [renorm, Function.update_self, Function.update_of_ne hu, f.corner]; ring
      · rw [hg]; simp only [renorm, Function.update_self, f.corner]; ring
    · refine ⟨0, v, fun u hu => ?_, Or.inl ?_⟩
      · rw [hg]; simp [renorm, Function.update_of_ne hu, Function.update_of_ne (Ne.symm hv),
          f.corner]
      · rw [hg]; simp [renorm, Function.update_of_ne (Ne.symm hv), f.corner]
  · by_cases hv : v = 0
    · subst hv
      refine ⟨1, 0, fun u hu => ?_, Or.inr ?_⟩
      · rw [hg]; simp only [renorm, Function.update_self, Function.update_of_ne hu, f.corner]; ring
      · rw [hg]; simp only [renorm, Function.update_self, f.corner]; ring
    · refine ⟨0, v, fun u hu => ?_, Or.inr ?_⟩
      · rw [hg]; simp [renorm, Function.update_of_ne hu, Function.update_of_ne (Ne.symm hv),
          f.corner]
      · rw [hg]; simp [renorm, Function.update_of_ne (Ne.symm hv), f.corner]

lemma Near.symm {f g : HeightFn m n} (h : Near f g) : Near g f := by
  obtain ⟨K, v, hu, hv⟩ := h
  refine ⟨-K, v, fun u hne => ?_, ?_⟩
  · have := hu u hne; omega
  · omega

lemma near_of_adj {f g : HeightFn m n} (h : (flipGraph m n).Adj f g) : Near f g := by
  rw [flipGraph, fromRel_adj] at h
  rcases h.2 with h' | h'
  · exact near_of_isFlip h'
  · exact (near_of_isFlip h').symm

/-- `(f - g) / 2`, an integer function since `f` and `g` have the same parity. -/
def diffHalf (f g : HeightFn m n) : Fin m × Fin n → ℤ := fun u => (f.toFun u - g.toFun u) / 2

lemma two_mul_diffHalf (f g : HeightFn m n) (u : Fin m × Fin n) :
    2 * diffHalf f g u = f.toFun u - g.toFun u := by
  rcases u with ⟨i, j⟩
  have h1 := f.isHeight.parity i j
  have h2 := g.isHeight.parity i j
  rw [f.corner] at h1; rw [g.corner] at h2
  have : (2 : ℤ) ∣ f.toFun (i, j) - g.toFun (i, j) := by
    apply Int.dvd_of_emod_eq_zero; omega
  exact Int.mul_ediv_cancel' this

lemma diffHalf_lipschitz (f g : HeightFn m n) (u v : Fin m × Fin n) (h : (grid m n).Adj u v) :
    |diffHalf f g u - diffHalf f g v| ≤ 1 := by
  have h1 := two_mul_diffHalf f g u
  have h2 := two_mul_diffHalf f g v
  rcases f.isHeight.step h with e | e <;> rcases g.isHeight.step h with e' | e' <;>
    rw [abs_le] <;> constructor <;> omega

lemma diffHalf_self (f : HeightFn m n) : diffHalf f f = fun _ => 0 := by
  funext u; simp [diffHalf]

lemma diffHalf_swap (f g : HeightFn m n) (u : Fin m × Fin n) :
    diffHalf g f u = - diffHalf f g u := by
  have h1 := two_mul_diffHalf f g u
  have h2 := two_mul_diffHalf g f u
  omega

lemma spread_diffHalf_swap (f g : HeightFn m n) (K : ℤ) :
    spread (diffHalf g f) (-K) = spread (diffHalf f g) K := by
  unfold spread
  apply sum_congr rfl; intro u _
  rw [diffHalf_swap]
  rw [show -diffHalf f g u - -K = -(diffHalf f g u - K) by ring, Int.natAbs_neg]

lemma disp_le_succ_of_adj {f f' g : HeightFn m n} (h : (flipGraph m n).Adj f f') :
    disp (diffHalf f g) ≤ disp (diffHalf f' g) + 1 := by
  obtain ⟨K0, v, hoff, hv⟩ := near_of_adj h
  have e1 : ∀ u, u ≠ v → diffHalf f' g u = diffHalf f g u + K0 := by
    intro u hu
    have a := two_mul_diffHalf f g u
    have b := two_mul_diffHalf f' g u
    have c := hoff u hu
    omega
  have e2 : diffHalf f' g v = diffHalf f g v + K0 + 1 ∨
      diffHalf f' g v = diffHalf f g v + K0 - 1 := by
    have a := two_mul_diffHalf f g v
    have b := two_mul_diffHalf f' g v
    omega
  obtain ⟨K', hK'⟩ := exists_spread_eq_disp (diffHalf f' g)
  calc disp (diffHalf f g) ≤ spread (diffHalf f g) (K' - K0) := disp_le _ _
    _ ≤ spread (diffHalf f' g) K' + 1 := ?_
    _ = disp (diffHalf f' g) + 1 := by rw [hK']
  unfold spread
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v)]
  have hs : ∑ u ∈ univ.erase v, (diffHalf f g u - (K' - K0)).natAbs =
      ∑ u ∈ univ.erase v, (diffHalf f' g u - K').natAbs := by
    apply sum_congr rfl
    intro u hu
    rw [e1 u (ne_of_mem_erase hu)]
    congr 1; ring
  rw [hs]
  rcases e2 with e | e <;> rw [e] <;> omega

lemma disp_le_length {f g : HeightFn m n} (p : (flipGraph m n).Walk f g) :
    disp (diffHalf f g) ≤ p.length := by
  induction p with
  | nil =>
    rw [diffHalf_self]
    have := disp_le (fun _ : Fin m × Fin n => (0 : ℤ)) 0
    simp [spread] at this
    simp [this]
  | cons h p ih =>
    rw [Walk.length_cons]
    exact (disp_le_succ_of_adj h).trans (by omega)

/-- One descent step: if `(f - g) / 2` exceeds `K` somewhere, a flip of `f` lowers the spread
by exactly one. -/
lemma descend (hm : 2 ≤ m) (f g : HeightFn m n) (K : ℤ) (hpos : ∃ u, K < diffHalf f g u) :
    ∃ f1 : HeightFn m n, ∃ K1 : ℤ, (flipGraph m n).Adj f f1 ∧
      spread (diffHalf f1 g) K1 + 1 = spread (diffHalf f g) K := by
  classical
  set φ := diffHalf f g with hφ
  obtain ⟨v0, -, hv0⟩ := exists_max_image (univ : Finset (Fin m × Fin n)) φ univ_nonempty
  set M := φ v0
  have hne : (univ.filter fun u => φ u = M).Nonempty := ⟨v0, by simp [M]⟩
  obtain ⟨v, hvmem, hvmax⟩ := exists_max_image (univ.filter fun u => φ u = M) f.toFun hne
  simp only [mem_filter, mem_univ, true_and] at hvmem hvmax
  have hKM : K < M := by
    obtain ⟨u, hu⟩ := hpos
    exact lt_of_lt_of_le hu (hv0 u (mem_univ u))
  -- `v` is a strict local maximum of `f`, with all neighbours one lower
  have hnb : ∀ u, (grid m n).Adj v u → f.toFun u = f.toFun v - 1 := by
    intro u hu
    have a := two_mul_diffHalf f g u
    have b := two_mul_diffHalf f g v
    have c := hv0 u (mem_univ u)
    have d := hvmax u
    rcases f.isHeight.step hu with e | e <;> rcases g.isHeight.step hu with e' | e'
    · omega
    · omega
    · have : φ u = M := by simp only [φ] at *; omega
      have := d this; omega
    · simp only [φ] at *; omega
  have hmax : IsStrictLocalMax f.toFun v := by
    intro u hu; rw [hnb u hu]; omega
  set g1 := Function.update f.toFun v (f.toFun v - 2) with hg1
  have hg1h : IsHeightFn g1 := by
    intro a b hab
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := (grid m n).ne_of_adj hab |>.symm
      rw [hg1, Function.update_self, Function.update_of_ne hb, hnb b hab]
      norm_num
    · by_cases hb : b = v
      · subst hb
        rw [hg1, Function.update_self, Function.update_of_ne ha,
          hnb a ((grid m n).symm hab)]
        norm_num
      · rw [hg1, Function.update_of_ne ha, Function.update_of_ne hb]
        exact f.isHeight a b hab
  let f1 : HeightFn m n :=
    { toFun := renorm g1
      isHeight := by
        intro a b hab
        simp only [renorm]
        rw [show g1 a - g1 0 - (g1 b - g1 0) = g1 a - g1 b by ring]
        exact hg1h a b hab
      corner := by simp [renorm] }
  -- the shift `δ`: `f1 = f - 2δ` off `v`
  set δ : ℤ := if v = 0 then -1 else 0 with hδ
  have hoff : ∀ u, u ≠ v → f1.toFun u = f.toFun u - 2 * δ := by
    intro u hu
    show renorm g1 u = _
    simp only [renorm, hg1, Function.update_of_ne hu]
    by_cases hv : v = 0
    · subst hv; simp [hδ, f.corner]
    · rw [Function.update_of_ne (Ne.symm hv)]; simp [hδ, hv, f.corner]
  have hon : f1.toFun v = f.toFun v - 2 - 2 * δ := by
    show renorm g1 v = _
    simp only [renorm, hg1, Function.update_self]
    by_cases hv : v = 0
    · subst hv; simp [hδ, f.corner]
    · rw [Function.update_of_ne (Ne.symm hv)]; simp [hδ, hv, f.corner]
  have hadj : (flipGraph m n).Adj f f1 := by
    rw [flipGraph, fromRel_adj]
    refine ⟨?_, Or.inl ⟨v, Or.inr ⟨hmax, rfl⟩⟩⟩
    intro heq
    by_cases hv : v = 0
    · have hu : ((⟨1, by omega⟩ : Fin m), (0 : Fin n)) ≠ v := by
        intro h'; have := congrArg (fun p => p.1.val) (h'.trans hv); simp at this
      have := hoff _ hu
      rw [← heq] at this
      simp only [hδ, if_pos hv] at this; omega
    · have := hon
      rw [← heq] at this
      simp only [hδ, if_neg hv] at this; omega
  refine ⟨f1, K - δ, hadj, ?_⟩
  have e1 : ∀ u, u ≠ v → diffHalf f1 g u = φ u - δ := by
    intro u hu
    have a := two_mul_diffHalf f g u
    have b := two_mul_diffHalf f1 g u
    have c := hoff u hu
    simp only [φ] at *; omega
  have e2 : diffHalf f1 g v = φ v - 1 - δ := by
    have a := two_mul_diffHalf f g v
    have b := two_mul_diffHalf f1 g v
    simp only [φ] at *; omega
  have hvM : φ v = M := hvmem
  unfold spread
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v)]
  have hs : ∑ u ∈ univ.erase v, (diffHalf f1 g u - (K - δ)).natAbs =
      ∑ u ∈ univ.erase v, (φ u - K).natAbs := by
    apply sum_congr rfl
    intro u hu
    rw [e1 u (ne_of_mem_erase hu)]
    congr 1; ring
  rw [hs, e2]
  omega

lemma exists_walk_le (hm : 2 ≤ m) :
    ∀ (S : ℕ) (f g : HeightFn m n) (K : ℤ), spread (diffHalf f g) K ≤ S →
      ∃ p : (flipGraph m n).Walk f g, p.length ≤ S := by
  intro S
  induction S with
  | zero =>
    intro f g K hS
    have hall : ∀ u, diffHalf f g u = K := by
      intro u
      have : (diffHalf f g u - K).natAbs = 0 := by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hS) u (mem_univ u)
        exact this
      omega
    have hK : K = 0 := by
      have a := two_mul_diffHalf f g 0
      rw [hall, f.corner, g.corner] at a; omega
    have hfg : f = g := by
      ext u
      have a := two_mul_diffHalf f g u
      rw [hall, hK] at a; omega
    subst hfg
    exact ⟨Walk.nil, le_refl _⟩
  | succ S ih =>
    intro f g K hS
    by_cases hle : spread (diffHalf f g) K ≤ S
    · obtain ⟨p, hp⟩ := ih f g K hle
      exact ⟨p, by omega⟩
    have hpos : 0 < spread (diffHalf f g) K := by omega
    have hex : ∃ u, diffHalf f g u ≠ K := by
      by_contra hc
      push_neg at hc
      have : spread (diffHalf f g) K = 0 := by
        unfold spread; apply sum_eq_zero; intro u _; rw [hc u]; simp
      omega
    by_cases hup : ∃ u, K < diffHalf f g u
    · obtain ⟨f1, K1, hadj, hsp⟩ := descend hm f g K hup
      obtain ⟨p, hp⟩ := ih f1 g K1 (by omega)
      exact ⟨Walk.cons hadj p, by rw [Walk.length_cons]; omega⟩
    · push_neg at hup
      have hup' : ∃ u, -K < diffHalf g f u := by
        obtain ⟨u, hu⟩ := hex
        refine ⟨u, ?_⟩
        rw [diffHalf_swap]; have := hup u; omega
      obtain ⟨g1, K1, hadj, hsp⟩ := descend hm g f (-K) hup'
      rw [spread_diffHalf_swap] at hsp
      have h1 : spread (diffHalf f g1) (-K1) ≤ S := by
        have := spread_diffHalf_swap g1 f K1
        rw [show -K1 = -K1 from rfl]
        have e := spread_diffHalf_swap f g1 (-K1)
        rw [neg_neg] at e
        omega
      obtain ⟨p, hp⟩ := ih f g1 (-K1) h1
      exact ⟨p.concat hadj.symm, by rw [Walk.length_concat]; omega⟩

/-- **Gupta's distance formula.** The flip distance is the median dispersion of `(f - g) / 2`. -/
theorem edist_flipGraph (hm : 2 ≤ m) (f g : HeightFn m n) :
    (flipGraph m n).edist f g = disp (diffHalf f g) := by
  obtain ⟨K, hK⟩ := exists_spread_eq_disp (diffHalf f g)
  obtain ⟨p, hp⟩ := exists_walk_le hm _ f g K le_rfl
  have hr : (flipGraph m n).Reachable f g := ⟨p⟩
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
  rw [← hq]
  apply le_antisymm
  · rw [hq]
    calc (flipGraph m n).edist f g ≤ p.length := edist_le p
      _ ≤ disp (diffHalf f g) := by rw [← hK]; exact_mod_cast hp
  · exact_mod_cast disp_le_length q

end

end Miura
