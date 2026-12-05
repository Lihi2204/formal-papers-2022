module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.Patterns
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Fibonacci Permutations, Block Decompositions, and Simion--Schmidt Enumeration (`arXiv:2203.11416`)

Fibonacci numbers under the paper's shifted convention $F_0 = F_1 = 1$, length-cast and one-line
list helpers for `Equiv.Perm (Fin n)`, value-separated block-splitting equivalences, the
Goyt--Mathisen first-block and last-block decompositions of Fibonacci permutations
`Av_n(231, 312, 321)`, and the Simion--Schmidt enumeration `|Av_n(231, 312, 321)| = F_n`, proved
under standard Lean axioms.

## Main declarations

- **Shifted Fibonacci sequence & sum identities**: `fibSeq`, `fibSeq_def`, `fibSeq_zero`,
  `fibSeq_one`, `fibSeq_add_two`, `fibSeq_pos`, `fibSeq_mono`, `sum_fibSeq_range`,
  `sum_fibSeq_Icc`, `sum_fibSeq_Icc_one`.
- **Length-cast & one-line helpers**: `castPerm`, `castPerm_def`, `castPerm_rfl`,
  `castPerm_castPerm`, `castPerm_apply`, `val_castPerm`, `invCount_castPerm`,
  `containsPattern_castPerm_iff`, `avoidsPattern_castPerm_iff`, `castPerm_mem_avoidsSetFinset_iff`,
  `castPerm_mem_avFib_iff`, `castPerm_mem_avA1_iff`, `castPerm_mem_avA2_iff`,
  `castPerm_mem_avB1_iff`, `castPerm_mem_avB2_iff`, `permOfList`, `val_permOfList`.
- **Block splitting & Goyt--Mathisen decompositions**: `splitPermLeft`, `splitPermRight`,
  `val_splitPermLeft`, `val_splitPermRight`, `permDirectSum_splitPerm`, `splitPermLeft_mem_avFib`,
  `splitPermRight_mem_avFib`, `revPerm_fin_two_mem_avFib`, `avFibFirstBlockEquiv`,
  `avFibLastBlockEquiv`, and their inversion-count identities.
- **Simion--Schmidt enumeration**: `card_avFib`.

## Source correspondence

Corresponds to Sections 1 and 2 of `main.tex`:
- Section 1 (Introduction): `fibSeq` ($F_0 = F_1 = 1$) and `card_avFib` (Simion--Schmidt).
- Section 2 (Enumeration): `sum_fibSeq_Icc` and `sum_fibSeq_Icc_one` (`\label{Fibonacci Identity}`),
  and the Goyt--Mathisen block decompositions `avFibFirstBlockEquiv` and `avFibLastBlockEquiv`.

## Notes

Under the convention $F_0 = F_1 = 1$, summing from $k = 0$ gives
$\sum_{k=0}^n F_k = F_{n+2} - 1$ (`sum_fibSeq_Icc`, as used in the proof of Theorem 2.4), whereas
summing from $k = 1$ omits $F_0 = 1$ and gives $\sum_{k=1}^n F_k = F_{n+2} - 2$
(`sum_fibSeq_Icc_one`).
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm Finset

/-! ### 1. Shifted Fibonacci sequence and Equation (1) -/

section FibonacciConvention

/-- The paper's Fibonacci sequence `F_n = Nat.fib (n + 1)` with `F_0 = F_1 = 1`. -/
def fibSeq (n : ℕ) : ℕ := Nat.fib (n + 1)

/-- Definitional unfolding of `fibSeq`. -/
theorem fibSeq_def (n : ℕ) : fibSeq n = Nat.fib (n + 1) := by rfl

@[simp] theorem fibSeq_zero : fibSeq 0 = 1 := by rfl
@[simp] theorem fibSeq_one : fibSeq 1 = 1 := by rfl

@[simp] theorem fibSeq_add_two (n : ℕ) :
    fibSeq (n + 2) = fibSeq n + fibSeq (n + 1) := by
  simpa only [fibSeq_def] using Nat.fib_add_two (n := n + 1)

/-- Every term of `fibSeq` is strictly positive. -/
theorem fibSeq_pos (n : ℕ) : 0 < fibSeq n :=
  Nat.fib_pos.mpr (Nat.succ_pos n)

/-- `fibSeq` is monotone increasing on `ℕ`. -/
theorem fibSeq_mono : Monotone fibSeq :=
  fun _ _ h ↦ Nat.fib_mono (Nat.succ_le_succ h)

/-- Sum of `fibSeq` over `Finset.range n`: `∑ k ∈ Finset.range n, F_k = F_{n+1} - 1`. -/
theorem sum_fibSeq_range (n : ℕ) :
    ∑ k ∈ Finset.range n, fibSeq k = fibSeq (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, fibSeq_add_two]
    have hpos : 1 ≤ fibSeq (k + 1) := fibSeq_pos (k + 1)
    omega

/-- Sum of `fibSeq` over `Finset.Icc 0 n`: `∑ k ∈ Finset.Icc 0 n, F_k = F_{n+2} - 1`. -/
theorem sum_fibSeq_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, fibSeq k = fibSeq (n + 2) - 1 := by
  have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by ext k; simp
  rw [hIcc, sum_fibSeq_range]

/-- Sum of `fibSeq` over `Finset.Icc 1 n`: `∑ k ∈ Finset.Icc 1 n, F_k = F_{n+2} - 2`. -/
theorem sum_fibSeq_Icc_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, fibSeq k = fibSeq (n + 2) - 2 := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h := sum_fibSeq_Icc n
  rw [hsplit, Finset.sum_insert (by simp), fibSeq_zero] at h
  omega

end FibonacciConvention

/-! ### 2. Length-cast helper `castPerm` and one-line helper `permOfList` -/

section CastPerm

/-- Transport `ω : Perm (Fin m)` along an equality `h : m = n` to `Perm (Fin n)`. -/
def castPerm {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) : Perm (Fin n) :=
  Equiv.permCongr (finCongr h) ω

/-- Definitional unfolding of `castPerm`. -/
theorem castPerm_def {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω = Equiv.permCongr (finCongr h) ω := by rfl

@[simp] theorem castPerm_rfl {n : ℕ} (ω : Perm (Fin n)) :
    castPerm rfl ω = ω := by
  ext i; simp [castPerm]

@[simp] theorem castPerm_castPerm {m n k : ℕ} (h₁ : m = n) (h₂ : n = k)
    (ω : Perm (Fin m)) :
    castPerm h₂ (castPerm h₁ ω) = castPerm (h₁.trans h₂) ω := by
  subst h₁; subst h₂; simp

@[simp] theorem castPerm_apply {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) (i : Fin n) :
    castPerm h ω i = (ω (i.cast h.symm)).cast h := by rfl

theorem val_castPerm {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) (i : Fin n) :
    (castPerm h ω i).val = (ω (i.cast h.symm)).val := by rfl

theorem castPerm_injective {m n : ℕ} (h : m = n) :
    Function.Injective (castPerm h) := by
  subst h; intro a b hab; simpa using hab

@[simp] theorem castPerm_eq_iff {m n : ℕ} (h : m = n) {ω₁ ω₂ : Perm (Fin m)} :
    castPerm h ω₁ = castPerm h ω₂ ↔ ω₁ = ω₂ :=
  (castPerm_injective h).eq_iff

@[simp] theorem invCount_castPerm {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    invCount (castPerm h ω) = invCount ω := by
  subst h; simp

/-- Pattern containment is invariant under `castPerm`. -/
theorem containsPattern_castPerm_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m))
    (π : PatternPerm) :
    (castPerm h ω).ContainsPattern π ↔ ω.ContainsPattern π := by
  subst h; simp

/-- Pattern avoidance is invariant under `castPerm`. -/
theorem avoidsPattern_castPerm_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m))
    (π : PatternPerm) :
    (castPerm h ω).AvoidsPattern π ↔ ω.AvoidsPattern π := by
  rw [avoidsPattern_iff, avoidsPattern_iff, containsPattern_castPerm_iff]

/-- Membership in `avoidsSetFinset` is invariant under `castPerm`. -/
theorem castPerm_mem_avoidsSetFinset_iff {m n : ℕ} (h : m = n)
    (S : Finset PatternPerm) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avoidsSetFinset n S ↔ ω ∈ avoidsSetFinset m S := by
  simp only [mem_avoidsSetFinset, avoidsSet_iff, avoidsPattern_castPerm_iff]

@[simp] theorem castPerm_mem_avFib_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avFib n ↔ ω ∈ avFib m := by
  simp only [mem_avFib_iff, avoidsPattern_castPerm_iff]

@[simp] theorem castPerm_mem_avA1_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avA1 n ↔ ω ∈ avA1 m := by
  simp only [mem_avA1_iff, avoidsPattern_castPerm_iff]

@[simp] theorem castPerm_mem_avA2_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avA2 n ↔ ω ∈ avA2 m := by
  simp only [mem_avA2_iff, avoidsPattern_castPerm_iff]

@[simp] theorem castPerm_mem_avB1_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avB1 n ↔ ω ∈ avB1 m := by
  simp only [mem_avB1_iff, avoidsPattern_castPerm_iff]

@[simp] theorem castPerm_mem_avB2_iff {m n : ℕ} (h : m = n) (ω : Perm (Fin m)) :
    castPerm h ω ∈ avB2 n ↔ ω ∈ avB2 m := by
  simp only [mem_avB2_iff, avoidsPattern_castPerm_iff]

/-- Construct a permutation in `Perm (Fin l.length)` from a 1-indexed one-line list `l`. -/
def permOfList (l : List ℕ) (hne : l ≠ []) (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length)
    (hnodup : l.Nodup) : Perm (Fin l.length) :=
  castPerm (PatternPerm.size_ofList l hne hmem hnodup) (PatternPerm.ofList l hne hmem hnodup).perm

/-- Entry value of `permOfList l` at index `i : Fin l.length`. -/
@[simp] theorem val_permOfList (l : List ℕ) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hnodup : l.Nodup) (i : Fin l.length) :
    (permOfList l hne hmem hnodup i).val = l[i.val] - 1 := by
  rw [permOfList, val_castPerm]
  exact PatternPerm.val_perm_ofList l hne hmem hnodup i

end CastPerm

/-! ### 3. Block splitting and Goyt--Mathisen decompositions of `avFib` -/

section BlockDecompositions

/-- Left block `Perm (Fin m)` extracted from `σ : Perm (Fin (m + k))` when `σ` maps the first `m`
indices into `[0, m)` and the last `k` indices into `[m, m + k)`. -/
def splitPermLeft (m k : ℕ) (σ : Perm (Fin (m + k)))
    (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) : Perm (Fin m) :=
  have hLs : ∀ i : Fin m, (σ.symm (Fin.castAdd k i)).val < m := fun i ↦ by
    by_contra hlt; have hm := Nat.not_lt.mp hlt
    let x := σ.symm (Fin.castAdd k i)
    have hx : x = Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩ := Fin.ext (by simp; omega)
    have h1 := hR ⟨x.val - m, by have := x.isLt; omega⟩
    rw [← hx, σ.apply_symm_apply, Fin.val_castAdd] at h1; omega
  { toFun := fun i ↦ ⟨(σ (Fin.castAdd k i)).val, hL i⟩
    invFun := fun i ↦ ⟨(σ.symm (Fin.castAdd k i)).val, hLs i⟩
    left_inv := fun i ↦ Fin.ext <| by
      have heq : Fin.castAdd k ⟨(σ (Fin.castAdd k i)).val, hL i⟩ = σ (Fin.castAdd k i) :=
        Fin.ext rfl
      dsimp only; rw [heq, Equiv.symm_apply_apply, Fin.val_castAdd]
    right_inv := fun i ↦ Fin.ext <| by
      have heq : Fin.castAdd k ⟨(σ.symm (Fin.castAdd k i)).val, hLs i⟩ =
          σ.symm (Fin.castAdd k i) := Fin.ext rfl
      dsimp only; rw [heq, Equiv.apply_symm_apply, Fin.val_castAdd] }

/-- Right block `Perm (Fin k)` extracted from `σ : Perm (Fin (m + k))` when `σ` maps the first `m`
indices into `[0, m)` and the last `k` indices into `[m, m + k)`. -/
def splitPermRight (m k : ℕ) (σ : Perm (Fin (m + k)))
    (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) : Perm (Fin k) :=
  have hRs : ∀ j : Fin k, m ≤ (σ.symm (Fin.natAdd m j)).val := fun j ↦ by
    by_contra hlt; have hm := Nat.not_le.mp hlt
    let x := σ.symm (Fin.natAdd m j)
    have hx : x = Fin.castAdd k ⟨x.val, hm⟩ := Fin.ext rfl
    have h1 := hL ⟨x.val, hm⟩
    rw [← hx, σ.apply_symm_apply, Fin.val_natAdd] at h1; omega
  { toFun := fun j ↦ ⟨(σ (Fin.natAdd m j)).val - m, by
      have := (σ (Fin.natAdd m j)).isLt; have := j.isLt; omega⟩
    invFun := fun j ↦ ⟨(σ.symm (Fin.natAdd m j)).val - m, by
      have := (σ.symm (Fin.natAdd m j)).isLt; have := j.isLt; omega⟩
    left_inv := fun j ↦ Fin.ext <| by
      have hj := hR j; have := j.isLt
      have heq : Fin.natAdd m ⟨(σ (Fin.natAdd m j)).val - m,
          by have := (σ (Fin.natAdd m j)).isLt; omega⟩ = σ (Fin.natAdd m j) :=
        Fin.ext (by simp; omega)
      dsimp only; rw [heq, Equiv.symm_apply_apply, Fin.val_natAdd, Nat.add_sub_cancel_left]
    right_inv := fun j ↦ Fin.ext <| by
      have hj := hRs j; have := j.isLt
      have heq : Fin.natAdd m ⟨(σ.symm (Fin.natAdd m j)).val - m,
          by have := (σ.symm (Fin.natAdd m j)).isLt; omega⟩ = σ.symm (Fin.natAdd m j) :=
        Fin.ext (by simp; omega)
      dsimp only; rw [heq, Equiv.apply_symm_apply, Fin.val_natAdd, Nat.add_sub_cancel_left] }

@[simp] theorem val_splitPermLeft (m k : ℕ) (σ : Perm (Fin (m + k)))
    (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) (i : Fin m) :
    (splitPermLeft m k σ hL hR i).val = (σ (Fin.castAdd k i)).val := by rfl

@[simp] theorem val_splitPermRight (m k : ℕ) (σ : Perm (Fin (m + k)))
    (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) (j : Fin k) :
    (splitPermRight m k σ hL hR j).val = (σ (Fin.natAdd m j)).val - m := by rfl

/-- Reassembling `splitPermLeft` and `splitPermRight` via `permDirectSum` recovers `σ`. -/
theorem permDirectSum_splitPerm (m k : ℕ) (σ : Perm (Fin (m + k)))
    (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) :
    permDirectSum (splitPermLeft m k σ hL hR) (splitPermRight m k σ hL hR) = σ := by
  ext x; by_cases hx : x.val < m
  · have hx' : x = Fin.castAdd k ⟨x.val, hx⟩ := Fin.ext rfl
    conv_lhs => rw [hx', permDirectSum_castAdd]
    rw [Fin.val_castAdd, val_splitPermLeft, ← hx']
  · have hxm := Nat.not_lt.mp hx
    have hx' : x = Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩ := Fin.ext (by simp; omega)
    conv_lhs => rw [hx', permDirectSum_natAdd]
    rw [Fin.val_natAdd, val_splitPermRight]
    have hge := hR ⟨x.val - m, by have := x.isLt; omega⟩
    rw [← hx'] at hge ⊢; omega

/-- If `σ ∈ avFib (m + k)` splits across `m + k`, its left block belongs to `avFib m`. -/
theorem splitPermLeft_mem_avFib (m k : ℕ) {σ : Perm (Fin (m + k))}
    (hσ : σ ∈ avFib (m + k)) (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) :
    splitPermLeft m k σ hL hR ∈ avFib m := by
  have h := hσ; rw [← permDirectSum_splitPerm m k σ hL hR, permDirectSum_mem_avFib_iff] at h
  exact h.1

/-- If `σ ∈ avFib (m + k)` splits across `m + k`, its right block belongs to `avFib k`. -/
theorem splitPermRight_mem_avFib (m k : ℕ) {σ : Perm (Fin (m + k))}
    (hσ : σ ∈ avFib (m + k)) (hL : ∀ i : Fin m, (σ (Fin.castAdd k i)).val < m)
    (hR : ∀ j : Fin k, m ≤ (σ (Fin.natAdd m j)).val) :
    splitPermRight m k σ hL hR ∈ avFib k := by
  have h := hσ; rw [← permDirectSum_splitPerm m k σ hL hR, permDirectSum_mem_avFib_iff] at h
  exact h.2

/-- The transposition `21` (`Fin.revPerm : Perm (Fin 2)`) is a Fibonacci permutation. -/
@[simp] theorem revPerm_fin_two_mem_avFib : (Fin.revPerm : Perm (Fin 2)) ∈ avFib 2 :=
  mem_avFib_iff.mpr ⟨by decide, by decide, by decide⟩

private lemma avFib_apply_zero_lt_two {n : ℕ} {ω : Perm (Fin (n + 2))}
    (hω : ω ∈ avFib (n + 2)) : (ω 0).val < 2 := by
  by_contra hge; have h0 := Nat.not_lt.mp hge
  rcases mem_avFib_iff.mp hω with ⟨_, h312, h321⟩
  let j : Fin (n + 2) := ω.symm 0; let k : Fin (n + 2) := ω.symm ⟨1, by omega⟩
  have hj : ω j = 0 := ω.apply_symm_apply 0
  have hk : ω k = ⟨1, by omega⟩ := ω.apply_symm_apply _
  have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr fun h ↦ by
    rw [h] at hj; have hv : (ω 0).val = 0 := congrArg Fin.val hj; omega
  have hk0 : 0 < k := Fin.pos_iff_ne_zero.mpr fun h ↦ by
    rw [h] at hk; have hv := congrArg Fin.val hk; change (ω 0).val = 1 at hv; omega
  have hjk : j ≠ k := fun h ↦ by
    have hv := congrArg Fin.val (hj.symm.trans ((congrArg ω h).trans hk))
    change 0 = 1 at hv; omega
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · refine (avoidsPattern_perm312_iff ω).mp h312 0 j k hj0 hlt ⟨?_, ?_⟩
    · rw [Fin.lt_def, hj, hk]; change 0 < 1; omega
    · rw [Fin.lt_def, hk]; change 1 < (ω 0).val; omega
  · refine (avoidsPattern_perm321_iff ω).mp h321 0 k j hk0 hgt ⟨?_, ?_⟩
    · rw [Fin.lt_def, hj, hk]; change 0 < 1; omega
    · rw [Fin.lt_def, hk]; change 1 < (ω 0).val; omega

private lemma avFib_apply_one_eq_zero {n : ℕ} {ω : Perm (Fin (n + 2))}
    (hω : ω ∈ avFib (n + 2)) (h0 : ω 0 ≠ 0) :
    (ω 0).val = 1 ∧ (ω ⟨1, by omega⟩).val = 0 := by
  have hlt2 := avFib_apply_zero_lt_two hω
  have hv0 : (ω 0).val = 1 := by have : (ω 0).val ≠ 0 := fun h ↦ h0 (Fin.ext h); omega
  refine ⟨hv0, ?_⟩
  let j : Fin (n + 2) := ω.symm 0; have hj : ω j = 0 := ω.apply_symm_apply 0
  have hj0 : j.val ≠ 0 := fun h ↦ by
    have := congrArg Fin.val hj; rw [show j = 0 from Fin.ext h] at this; simp at this; omega
  by_cases hj1 : j.val = 1
  · rw [show (⟨1, by omega⟩ : Fin (n + 2)) = j from Fin.ext hj1.symm, hj]; rfl
  · exfalso
    have hv10 : (ω ⟨1, by omega⟩).val ≠ 0 := fun h ↦
      hj1 (congrArg Fin.val (ω.injective (hj.trans (Fin.ext h.symm))))
    have hv11 : (ω ⟨1, by omega⟩).val ≠ 1 := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hv0.symm))); simp at this
    refine (avoidsPattern_perm231_iff ω).mp (mem_avFib_iff.mp hω).1 0 ⟨1, by omega⟩ j
      (Fin.lt_def.mpr (by change 0 < 1; omega))
      (Fin.lt_def.mpr (by change 1 < j.val; omega)) ⟨?_, ?_⟩
    · rw [Fin.lt_def, hj]; change 0 < (ω 0).val; omega
    · rw [Fin.lt_def]; omega

private lemma avFib_apply_last_ge {n : ℕ} {ω : Perm (Fin (n + 2))}
    (hω : ω ∈ avFib (n + 2)) : n ≤ (ω (Fin.last (n + 1))).val := by
  by_contra hlt; have hln := Nat.not_le.mp hlt
  rcases mem_avFib_iff.mp hω with ⟨h231, _, h321⟩
  let i : Fin (n + 2) := ω.symm ⟨n, by omega⟩; let j : Fin (n + 2) := ω.symm ⟨n + 1, by omega⟩
  have hi : ω i = ⟨n, by omega⟩ := ω.apply_symm_apply _
  have hj : ω j = ⟨n + 1, by omega⟩ := ω.apply_symm_apply _
  have hil : i < Fin.last (n + 1) := lt_of_le_of_ne (Fin.le_last i) fun h ↦ by
    have := congrArg Fin.val hi; rw [h] at this; simp at this; omega
  have hjl : j < Fin.last (n + 1) := lt_of_le_of_ne (Fin.le_last j) fun h ↦ by
    have := congrArg Fin.val hj; rw [h] at this; simp at this; omega
  have hij : i ≠ j := fun h ↦ by
    have := congrArg Fin.val (hi.symm.trans ((congrArg ω h).trans hj)); simp at this
  rcases lt_or_gt_of_ne hij with hlt' | hgt'
  · refine (avoidsPattern_perm231_iff ω).mp h231 i j (Fin.last (n + 1)) hlt' hjl ⟨?_, ?_⟩
    · rw [Fin.lt_def, hi]; change (ω (Fin.last (n + 1))).val < n; omega
    · rw [Fin.lt_def, hi, hj]; change n < n + 1; omega
  · refine (avoidsPattern_perm321_iff ω).mp h321 j i (Fin.last (n + 1)) hgt' hil ⟨?_, ?_⟩
    · rw [Fin.lt_def, hi]; change (ω (Fin.last (n + 1))).val < n; omega
    · rw [Fin.lt_def, hi, hj]; change n < n + 1; omega

private lemma avFib_apply_penult_eq_last {n : ℕ} {ω : Perm (Fin (n + 2))}
    (hω : ω ∈ avFib (n + 2)) (hlast : (ω (Fin.last (n + 1))).val = n) :
    (ω ⟨n, by omega⟩).val = n + 1 := by
  let i : Fin (n + 2) := ω.symm (Fin.last (n + 1))
  have hi : ω i = Fin.last (n + 1) := ω.apply_symm_apply _
  have hin : i.val ≠ n + 1 := fun h ↦ by
    have := congrArg Fin.val hi; rw [show i = Fin.last (n + 1) from Fin.ext h] at this
    simp at this; omega
  by_cases hin' : i.val = n
  · rw [show (⟨n, by omega⟩ : Fin (n + 2)) = i from Fin.ext hin'.symm, hi, Fin.val_last]
  · exfalso
    have hv1 : (ω ⟨n, by omega⟩).val ≠ n := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hlast.symm))); simp at this
    have hv2 : (ω ⟨n, by omega⟩).val ≠ n + 1 := fun h ↦ by
      have heq : ω i = ω ⟨n, by omega⟩ := Fin.ext (by rw [hi, Fin.val_last, h])
      exact hin' (congrArg Fin.val (ω.injective heq))
    have hvlt : (ω ⟨n, by omega⟩).val < n := by have := (ω ⟨n, by omega⟩).isLt; omega
    refine (avoidsPattern_perm312_iff ω).mp (mem_avFib_iff.mp hω).2.1
      i ⟨n, by omega⟩ (Fin.last (n + 1))
      (Fin.lt_def.mpr (by have := i.isLt; change i.val < n; omega))
      (Fin.lt_def.mpr (by change n < n + 1; omega)) ⟨?_, ?_⟩
    · rw [Fin.lt_def, hlast]; omega
    · rw [Fin.lt_def, hi, hlast, Fin.val_last]; omega

private lemma first_zero_bounds {n : ℕ} {ω : Perm (Fin (n + 2))} (h0 : ω 0 = 0) :
    (∀ i : Fin 1, (castPerm (Nat.add_comm 1 (n + 1)).symm ω (Fin.castAdd (n + 1) i)).val < 1) ∧
    (∀ j : Fin (n + 1),
      1 ≤ (castPerm (Nat.add_comm 1 (n + 1)).symm ω (Fin.natAdd 1 j)).val) := by
  refine ⟨fun i ↦ by fin_cases i; change (ω 0).val < 1; simp [h0], fun j ↦ ?_⟩
  change 1 ≤ (ω ⟨1 + j.val, by have := j.isLt; omega⟩).val
  have hne : (ω ⟨1 + j.val, by have := j.isLt; omega⟩).val ≠ 0 := fun h ↦ by
    have heq : ω ⟨1 + j.val, by have := j.isLt; omega⟩ = ω 0 := Fin.ext (by simp [h, h0])
    have := congrArg Fin.val (ω.injective heq); simp at this
  omega

private lemma first_two_bounds {n : ℕ} {ω : Perm (Fin (n + 2))} (hω : ω ∈ avFib (n + 2))
    (h0 : ω 0 ≠ 0) :
    (∀ i : Fin 2, (castPerm (Nat.add_comm 2 n).symm ω (Fin.castAdd n i)).val < 2) ∧
    (∀ j : Fin n, 2 ≤ (castPerm (Nat.add_comm 2 n).symm ω (Fin.natAdd 2 j)).val) := by
  have hv := avFib_apply_one_eq_zero hω h0
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · change (ω 0).val < 2; omega
    · change (ω ⟨1, by omega⟩).val < 2; omega
  · change 2 ≤ (ω ⟨2 + j.val, by have := j.isLt; omega⟩).val
    have h1 : (ω ⟨2 + j.val, by have := j.isLt; omega⟩).val ≠ 1 := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hv.1.symm))); simp at this
    have h2 : (ω ⟨2 + j.val, by have := j.isLt; omega⟩).val ≠ 0 := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hv.2.symm))); simp at this; omega
    omega

/-- Goyt--Mathisen first-block decomposition `avFib (n + 2) ≃ avFib (n + 1) ⊕ avFib n`,
splitting on `ω 0 = 0` vs `ω 0 = 1 ∧ ω 1 = 0`. -/
def avFibFirstBlockEquiv (n : ℕ) : avFib (n + 2) ≃ avFib (n + 1) ⊕ avFib n where
  toFun ω :=
    if h0 : ω.1 0 = 0 then
      let σ := castPerm (Nat.add_comm 1 (n + 1)).symm ω.1
      let hb := first_zero_bounds h0
      Sum.inl ⟨splitPermRight 1 (n + 1) σ hb.1 hb.2,
        splitPermRight_mem_avFib 1 (n + 1) ((castPerm_mem_avFib_iff _ _).mpr ω.2) hb.1 hb.2⟩
    else
      let σ := castPerm (Nat.add_comm 2 n).symm ω.1
      let hb := first_two_bounds ω.2 h0
      Sum.inr ⟨splitPermRight 2 n σ hb.1 hb.2,
        splitPermRight_mem_avFib 2 n ((castPerm_mem_avFib_iff _ _).mpr ω.2) hb.1 hb.2⟩
  invFun := Sum.elim
    (fun τ ↦ ⟨castPerm (Nat.add_comm 1 (n + 1)) (permDirectSum (1 : Perm (Fin 1)) τ.1),
      (castPerm_mem_avFib_iff _ _).mpr
        ((permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib 1, τ.2⟩)⟩)
    (fun τ ↦ ⟨castPerm (Nat.add_comm 2 n) (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1),
      (castPerm_mem_avFib_iff _ _).mpr
        ((permDirectSum_mem_avFib_iff _ _).mpr ⟨revPerm_fin_two_mem_avFib, τ.2⟩)⟩)
  left_inv ω := by
    dsimp only; split_ifs with h0
    · refine Subtype.ext ?_; dsimp only [Sum.elim_inl]
      set σ := castPerm (Nat.add_comm 1 (n + 1)).symm ω.1
      have h1 : splitPermLeft 1 (n + 1) σ (first_zero_bounds h0).1 (first_zero_bounds h0).2 = 1 :=
        Subsingleton.elim _ _
      rw [← h1, permDirectSum_splitPerm]; simp [σ]
    · refine Subtype.ext ?_; dsimp only [Sum.elim_inr]
      set σ := castPerm (Nat.add_comm 2 n).symm ω.1
      have hv := avFib_apply_one_eq_zero ω.2 h0
      have h2 : splitPermLeft 2 n σ (first_two_bounds ω.2 h0).1 (first_two_bounds ω.2 h0).2 =
          (Fin.revPerm : Perm (Fin 2)) := by
        ext i; fin_cases i
        · exact hv.1
        · exact hv.2
      rw [← h2, permDirectSum_splitPerm]; simp [σ]
  right_inv x := by
    rcases x with τ | τ
    · have h0 : castPerm (Nat.add_comm 1 (n + 1))
          (permDirectSum (1 : Perm (Fin 1)) τ.1) 0 = 0 := by
        ext; rw [val_castPerm]
        change (permDirectSum (1 : Perm (Fin 1)) τ.1 (Fin.castAdd (n + 1) 0)).val = 0
        rw [permDirectSum_castAdd]; rfl
      dsimp only [Sum.elim_inl]; split_ifs with h
      · refine congrArg Sum.inl (Subtype.ext <| Equiv.ext fun j ↦ Fin.ext ?_)
        simp only [val_splitPermRight, castPerm_castPerm, castPerm_rfl]
        change (permDirectSum (1 : Perm (Fin 1)) τ.1 (Fin.natAdd 1 j)).val - 1 = (τ.1 j).val
        rw [permDirectSum_natAdd, Fin.val_natAdd]; omega
      · exact absurd h0 h
    · have h0 : castPerm (Nat.add_comm 2 n)
          (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1) 0 ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; rw [val_castPerm] at hv
        change (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1 (Fin.castAdd n 0)).val = 0 at hv
        rw [permDirectSum_castAdd] at hv; simp at hv
      dsimp only [Sum.elim_inr]; split_ifs with h
      · exact absurd h h0
      · refine congrArg Sum.inr (Subtype.ext <| Equiv.ext fun j ↦ Fin.ext ?_)
        simp only [val_splitPermRight, castPerm_castPerm, castPerm_rfl]
        change (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1 (Fin.natAdd 2 j)).val - 2 =
          (τ.1 j).val
        rw [permDirectSum_natAdd, Fin.val_natAdd]; omega

@[simp] theorem avFibFirstBlockEquiv_symm_apply_inl (n : ℕ) (τ : avFib (n + 1)) :
    ((avFibFirstBlockEquiv n).symm (Sum.inl τ) : Perm (Fin (n + 2))) =
      castPerm (Nat.add_comm 1 (n + 1)) (permDirectSum (1 : Perm (Fin 1)) τ.1) := by rfl

@[simp] theorem avFibFirstBlockEquiv_symm_apply_inr (n : ℕ) (τ : avFib n) :
    ((avFibFirstBlockEquiv n).symm (Sum.inr τ) : Perm (Fin (n + 2))) =
      castPerm (Nat.add_comm 2 n) (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1) := by rfl

theorem invCount_avFibFirstBlockEquiv_symm_inl (n : ℕ) (τ : avFib (n + 1)) :
    invCount ((avFibFirstBlockEquiv n).symm (Sum.inl τ) : Perm (Fin (n + 2))) = invCount τ.1 := by
  rw [avFibFirstBlockEquiv_symm_apply_inl, invCount_castPerm, invCount_permDirectSum,
    invCount_fin_one, zero_add]

theorem invCount_avFibFirstBlockEquiv_symm_inr (n : ℕ) (τ : avFib n) :
    invCount ((avFibFirstBlockEquiv n).symm (Sum.inr τ) : Perm (Fin (n + 2))) =
      invCount τ.1 + 1 := by
  rw [avFibFirstBlockEquiv_symm_apply_inr, invCount_castPerm, invCount_permDirectSum,
    invCount_revPerm, Nat.choose_self, add_comm]

@[simp] theorem invCount_elim_avFibFirstBlockEquiv (n : ℕ) (ω : avFib (n + 2)) :
    (avFibFirstBlockEquiv n ω).elim (fun τ ↦ invCount τ.1) (fun τ ↦ invCount τ.1 + 1) =
      invCount ω.1 := by
  rcases h : avFibFirstBlockEquiv n ω with τ | τ
  · have h' := congrArg (avFibFirstBlockEquiv n).symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', Sum.elim_inl, invCount_avFibFirstBlockEquiv_symm_inl]
  · have h' := congrArg (avFibFirstBlockEquiv n).symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', Sum.elim_inr, invCount_avFibFirstBlockEquiv_symm_inr]

theorem invCount_avFibFirstBlockEquiv_inl {n : ℕ} {ω : avFib (n + 2)} {τ : avFib (n + 1)}
    (h : avFibFirstBlockEquiv n ω = Sum.inl τ) : invCount ω.1 = invCount τ.1 := by
  have h' := invCount_elim_avFibFirstBlockEquiv n ω; rw [h, Sum.elim_inl] at h'; exact h'.symm

theorem invCount_avFibFirstBlockEquiv_inr {n : ℕ} {ω : avFib (n + 2)} {τ : avFib n}
    (h : avFibFirstBlockEquiv n ω = Sum.inr τ) : invCount ω.1 = invCount τ.1 + 1 := by
  have h' := invCount_elim_avFibFirstBlockEquiv n ω; rw [h, Sum.elim_inr] at h'; exact h'.symm

private lemma last_one_bounds {n : ℕ} {ω : Perm (Fin (n + 2))}
    (hlast : ω (Fin.last (n + 1)) = Fin.last (n + 1)) :
    (∀ i : Fin (n + 1), (ω (Fin.castAdd 1 i)).val < n + 1) ∧
    (∀ j : Fin 1, n + 1 ≤ (ω (Fin.natAdd (n + 1) j)).val) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hne : (ω (Fin.castAdd 1 i)).val ≠ n + 1 := fun h ↦ by
      have heq : ω (Fin.castAdd 1 i) = ω (Fin.last (n + 1)) :=
        Fin.ext (by rw [h, hlast, Fin.val_last])
      have := congrArg Fin.val (ω.injective heq); simp at this; omega
    have := (ω (Fin.castAdd 1 i)).isLt; omega
  · fin_cases j; change n + 1 ≤ (ω (Fin.last (n + 1))).val; rw [hlast, Fin.val_last]

private lemma last_two_bounds {n : ℕ} {ω : Perm (Fin (n + 2))} (hω : ω ∈ avFib (n + 2))
    (hlast : ω (Fin.last (n + 1)) ≠ Fin.last (n + 1)) :
    (ω (Fin.last (n + 1))).val = n ∧ (ω ⟨n, by omega⟩).val = n + 1 ∧
    (∀ i : Fin n, (ω (Fin.castAdd 2 i)).val < n) ∧
    (∀ j : Fin 2, n ≤ (ω (Fin.natAdd n j)).val) := by
  have hge := avFib_apply_last_ge hω
  have hval : (ω (Fin.last (n + 1))).val = n := by
    have hne : (ω (Fin.last (n + 1))).val ≠ n + 1 := fun h ↦ hlast (Fin.ext h)
    have := (ω (Fin.last (n + 1))).isLt; omega
  have hpen := avFib_apply_penult_eq_last hω hval
  refine ⟨hval, hpen, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 : (ω (Fin.castAdd 2 i)).val ≠ n := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hval.symm)))
      simp at this; omega
    have h2 : (ω (Fin.castAdd 2 i)).val ≠ n + 1 := fun h ↦ by
      have := congrArg Fin.val (ω.injective (Fin.ext (h.trans hpen.symm)))
      simp at this; omega
    have := (ω (Fin.castAdd 2 i)).isLt; omega
  · fin_cases j
    · change n ≤ (ω ⟨n, by omega⟩).val; omega
    · change n ≤ (ω (Fin.last (n + 1))).val; omega

/-- Goyt--Mathisen last-block decomposition `avFib (n + 2) ≃ avFib (n + 1) ⊕ avFib n`,
splitting on `ω (n + 1) = n + 1` vs `ω (n + 1) = n ∧ ω n = n + 1`. -/
def avFibLastBlockEquiv (n : ℕ) : avFib (n + 2) ≃ avFib (n + 1) ⊕ avFib n where
  toFun ω :=
    if hlast : ω.1 (Fin.last (n + 1)) = Fin.last (n + 1) then
      let hb := last_one_bounds hlast
      Sum.inl ⟨splitPermLeft (n + 1) 1 ω.1 hb.1 hb.2,
        splitPermLeft_mem_avFib (n + 1) 1 ω.2 hb.1 hb.2⟩
    else
      let hb := last_two_bounds ω.2 hlast
      Sum.inr ⟨splitPermLeft n 2 ω.1 hb.2.2.1 hb.2.2.2,
        splitPermLeft_mem_avFib n 2 ω.2 hb.2.2.1 hb.2.2.2⟩
  invFun := Sum.elim
    (fun τ ↦ ⟨permDirectSum (m := n + 1) (k := 1) τ.1 1,
      (permDirectSum_mem_avFib_iff _ _).mpr ⟨τ.2, one_mem_avFib 1⟩⟩)
    (fun τ ↦ ⟨permDirectSum (m := n) (k := 2) τ.1 Fin.revPerm,
      (permDirectSum_mem_avFib_iff _ _).mpr ⟨τ.2, revPerm_fin_two_mem_avFib⟩⟩)
  left_inv ω := by
    dsimp only; split_ifs with hlast
    · refine Subtype.ext ?_; dsimp only [Sum.elim_inl]
      have h1 : splitPermRight (n + 1) 1 ω.1
          (last_one_bounds hlast).1 (last_one_bounds hlast).2 = 1 := Subsingleton.elim _ _
      rw [← h1, permDirectSum_splitPerm]
    · refine Subtype.ext ?_; dsimp only [Sum.elim_inr]
      have hb := last_two_bounds ω.2 hlast
      have h2 : splitPermRight n 2 ω.1 hb.2.2.1 hb.2.2.2 = (Fin.revPerm : Perm (Fin 2)) := by
        ext j; fin_cases j
        · change (ω.1 ⟨n, by omega⟩).val - n = 1; omega
        · change (ω.1 (Fin.last (n + 1))).val - n = 0; omega
      rw [← h2, permDirectSum_splitPerm]
  right_inv x := by
    rcases x with τ | τ
    · have hlast : permDirectSum (m := n + 1) (k := 1) τ.1 1 (Fin.last (n + 1)) =
          Fin.last (n + 1) := by
        have hl : Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) := Fin.ext (by simp)
        rw [hl, permDirectSum_natAdd]; rfl
      dsimp only [Sum.elim_inl]; split_ifs with h
      · refine congrArg Sum.inl (Subtype.ext <| Equiv.ext fun i ↦ Fin.ext ?_)
        simp only [val_splitPermLeft, permDirectSum_castAdd, Fin.val_castAdd]
      · exact absurd hlast h
    · have hlast : permDirectSum (m := n) (k := 2) τ.1 Fin.revPerm (Fin.last (n + 1)) ≠
          Fin.last (n + 1) := by
        intro h; have hl : Fin.last (n + 1) = Fin.natAdd n (1 : Fin 2) := Fin.ext (by simp)
        rw [hl, permDirectSum_natAdd] at h; have hv := congrArg Fin.val h; simp at hv
      dsimp only [Sum.elim_inr]; split_ifs with h
      · exact absurd h hlast
      · refine congrArg Sum.inr (Subtype.ext <| Equiv.ext fun i ↦ Fin.ext ?_)
        simp only [val_splitPermLeft, permDirectSum_castAdd, Fin.val_castAdd]

@[simp] theorem avFibLastBlockEquiv_symm_apply_inl (n : ℕ) (τ : avFib (n + 1)) :
    ((avFibLastBlockEquiv n).symm (Sum.inl τ) : Perm (Fin (n + 2))) =
      permDirectSum τ.1 (1 : Perm (Fin 1)) := by rfl

@[simp] theorem avFibLastBlockEquiv_symm_apply_inr (n : ℕ) (τ : avFib n) :
    ((avFibLastBlockEquiv n).symm (Sum.inr τ) : Perm (Fin (n + 2))) =
      permDirectSum τ.1 (Fin.revPerm : Perm (Fin 2)) := by rfl

theorem invCount_avFibLastBlockEquiv_symm_inl (n : ℕ) (τ : avFib (n + 1)) :
    invCount ((avFibLastBlockEquiv n).symm (Sum.inl τ) : Perm (Fin (n + 2))) = invCount τ.1 := by
  rw [avFibLastBlockEquiv_symm_apply_inl, invCount_permDirectSum_one_right]

theorem invCount_avFibLastBlockEquiv_symm_inr (n : ℕ) (τ : avFib n) :
    invCount ((avFibLastBlockEquiv n).symm (Sum.inr τ) : Perm (Fin (n + 2))) =
      invCount τ.1 + 1 := by
  rw [avFibLastBlockEquiv_symm_apply_inr, invCount_permDirectSum, invCount_revPerm,
    Nat.choose_self, add_comm]

@[simp] theorem invCount_elim_avFibLastBlockEquiv (n : ℕ) (ω : avFib (n + 2)) :
    (avFibLastBlockEquiv n ω).elim (fun τ ↦ invCount τ.1) (fun τ ↦ invCount τ.1 + 1) =
      invCount ω.1 := by
  rcases h : avFibLastBlockEquiv n ω with τ | τ
  · have h' := congrArg (avFibLastBlockEquiv n).symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', Sum.elim_inl, invCount_avFibLastBlockEquiv_symm_inl]
  · have h' := congrArg (avFibLastBlockEquiv n).symm h
    rw [Equiv.symm_apply_apply] at h'
    rw [h', Sum.elim_inr, invCount_avFibLastBlockEquiv_symm_inr]

theorem invCount_avFibLastBlockEquiv_inl {n : ℕ} {ω : avFib (n + 2)} {τ : avFib (n + 1)}
    (h : avFibLastBlockEquiv n ω = Sum.inl τ) : invCount ω.1 = invCount τ.1 := by
  have h' := invCount_elim_avFibLastBlockEquiv n ω; rw [h, Sum.elim_inl] at h'; exact h'.symm

theorem invCount_avFibLastBlockEquiv_inr {n : ℕ} {ω : avFib (n + 2)} {τ : avFib n}
    (h : avFibLastBlockEquiv n ω = Sum.inr τ) : invCount ω.1 = invCount τ.1 + 1 := by
  have h' := invCount_elim_avFibLastBlockEquiv n ω; rw [h, Sum.elim_inr] at h'; exact h'.symm

end BlockDecompositions

/-! ### 4. Simion--Schmidt enumeration -/

section SimionSchmidt

/-- For `n = 1`, `avFib 1 = {1}`. -/
@[simp] theorem avFib_one : avFib 1 = {1} := by
  ext ω; simp only [Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim ω 1, fun h ↦ h ▸ one_mem_avFib 1⟩

/-- Simion--Schmidt (1985) enumeration: `|Av_n(231, 312, 321)| = F_n`. -/
theorem card_avFib (n : ℕ) : (avFib n).card = fibSeq n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih₀ ih₁ =>
    have hc := Fintype.card_congr (avFibFirstBlockEquiv k)
    rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, ih₀, ih₁] at hc
    rw [fibSeq_add_two]; omega

end SimionSchmidt

end Papers.arxiv_2203_11416
