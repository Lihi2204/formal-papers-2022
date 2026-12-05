module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.StandardForm

import Mathlib.Data.Nat.Log

/-!
# $p$-Bases, $p$-Dimension, and Freeness of Standard-Form Codes over $\mathbb{Z}_{p^s}$

This file formalizes $p$-linear combinations, $p$-bases, $p$-dimension, the $p$-basis matrix
associated with a standard-form generator matrix, and the cardinality and freeness
characterizations of standard-form linear codes over `ZMod (p ^ s)` from Section 2 of
Manish K Gupta, *On Modular Gray Map* (`arXiv:2210.16165v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16165.pLinearSpan`, `Papers.arxiv_2210_16165.PLinearIndependent`,
  `Papers.arxiv_2210_16165.IsPBasis`: $p$-linear combinations, $p$-linear independence, and
  $p$-bases in additive commutative monoids and groups.
* `Papers.arxiv_2210_16165.zero_mem_pLinearSpan`, `Papers.arxiv_2210_16165.IsPBasis.zero_mem`:
  membership of `0` in any $p$-linear span and in any subset admitting a $p$-basis.
* `Papers.arxiv_2210_16165.IsPBasis.length_unique`, `Papers.arxiv_2210_16165.pDimension`,
  `Papers.arxiv_2210_16165.IsPBasis.pDimension_eq`: uniqueness of $p$-basis length and the
  $p$-dimension of a subset.
* `Papers.arxiv_2210_16165.pBasisMatrix`, `Papers.arxiv_2210_16165.pBasisMatrix_isPBasis`:
  the $p$-basis matrix associated with a standard-form matrix and proof that its rows form a
  $p$-basis of the generated code.
* `Papers.arxiv_2210_16165.card_ringGeneratedBy_standardForm`,
  `Papers.arxiv_2210_16165.pDimension_ringGeneratedBy_standardForm`: cardinality and
  $p$-dimension of a standard-form code.
* `Papers.arxiv_2210_16165.isFree_ringGeneratedBy_standardForm_iff`: characterization of free
  standard-form codes over `ZMod (p ^ s)`.
* `Papers.arxiv_2210_16165.pBasisMatrix_two_nsmul_last_ne_zero_counterexample`: concrete `p = 3`
  example where the last row of `pBasisMatrix` satisfies `3 • v = 0` rather than `2 • v = 0`.

## Source correspondence

* `mgray.tex` (`arXiv:2210.16165v1`):
  * Lines 250–253: cardinality `|C| = p ^ k` and freeness criterion (`k_i = 0` for `1 ≤ i < s`)
    for standard-form linear codes over `ZMod (p ^ s)`.
  * Lines 269–303 and : $p$-linear combinations, $p$-bases, $p$-dimension, and the
    $p$-basis matrix `\mathcal{B}` `(2)`.

## Formalization Notes

In `mgray.tex` line 275 (`arXiv:2210.16165v1`), the terminal scalar relation in the definition of
a $p$-basis is printed as $2 \mathbf{v}_k = 0$, carried over from the binary/quaternary case
$p = 2$. Over $\mathbb{Z}_{p^s}$ for a general prime $p$, the relation satisfied by the rows of
`\mathcal{B}` `(2)` is $p \mathbf{v}_k = 0$ (formalized in `IsPBasis` and `isPBasis_iff`);
`pBasisMatrix_two_nsmul_last_ne_zero_counterexample` demonstrates for $p = 3$, $s = 2$, and block
sizes `![1, 0, 0]` over $\mathbb{Z}_9$ that $3 \cdot \mathbf{v}_k = 0$ holds whereas
$2 \cdot \mathbf{v}_k \neq 0$.
-/

public section

namespace Papers.arxiv_2210_16165

open Matrix

/-! ### $p$-linear combinations, $p$-bases, and $p$-dimension -/

section PBasis

/-- Set of `p`-linear combinations `∑ i, (l i).val • v i` with coefficients `l i : ZMod p`. -/
def pLinearSpan (p : ℕ) {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Fin k → M) : Set M :=
  {x | ∃ l : Fin k → ZMod p, x = ∑ i, (l i).val • v i}

/-- `p`-linear independence of a tuple `v : Fin k → M`: the only `p`-linear combination equal
to `0` has all coefficients `0` in `ZMod p`. -/
def PLinearIndependent (p : ℕ) {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Fin k → M) : Prop :=
  ∀ l : Fin k → ZMod p, (∑ i, (l i).val • v i) = 0 → l = 0

/-- A tuple `v : Fin k → M` is a `p`-basis of `C : Set M` if `p • v i` lies in the `p`-linear
span of the subsequent vectors `v (i + 1), ..., v (k - 1)` for every `i`, `pLinearSpan p v = C`,
and `v` is `p`-linearly independent. -/
def IsPBasis (p : ℕ) {M : Type*} [AddCommMonoid M] (C : Set M) {k : ℕ} (v : Fin k → M) : Prop :=
  (∀ i : Fin k, p • v i ∈
    pLinearSpan p (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) ∧
  pLinearSpan p v = C ∧ PLinearIndependent p v

/-- Membership in `pLinearSpan p v` unfolds to existence of `ZMod p` coefficients. -/
theorem mem_pLinearSpan_iff (p : ℕ) {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Fin k → M)
    {x : M} : x ∈ pLinearSpan p v ↔ ∃ l : Fin k → ZMod p, x = ∑ i, (l i).val • v i := Iff.rfl

/-- Unfolds `PLinearIndependent p v` to triviality of zero `p`-linear combinations. -/
theorem pLinearIndependent_iff (p : ℕ) {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Fin k → M) :
    PLinearIndependent p v ↔ ∀ l : Fin k → ZMod p, (∑ i, (l i).val • v i) = 0 → l = 0 := Iff.rfl

/-- Unfolds `IsPBasis p C v` to its three defining conditions. -/
theorem isPBasis_def (p : ℕ) {M : Type*} [AddCommMonoid M] (C : Set M) {k : ℕ} (v : Fin k → M) :
    IsPBasis p C v ↔
      (∀ i : Fin k, p • v i ∈
        pLinearSpan p (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) ∧
      pLinearSpan p v = C ∧ PLinearIndependent p v := Iff.rfl

/-- Equivalent characterization of `IsPBasis p C v` separating the strict suffix `p`-linear span
condition for `i < k - 1` from the terminal condition `p • v ⟨k - 1, _⟩ = 0` when `0 < k`. -/
theorem isPBasis_iff (p : ℕ) {M : Type*} [AddCommMonoid M] (C : Set M) {k : ℕ} (v : Fin k → M) :
    IsPBasis p C v ↔
      (∀ i : Fin k, i.val < k - 1 → p • v i ∈ pLinearSpan p
        (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) ∧
      (∀ hk : 0 < k, p • v ⟨k - 1, Nat.sub_lt hk one_pos⟩ = 0) ∧
      pLinearSpan p v = C ∧ PLinearIndependent p v := by
  rw [isPBasis_def]; constructor
  · rintro ⟨hstep, hspan, hli⟩
    refine ⟨fun i _ ↦ hstep i, fun hk ↦ ?_, hspan, hli⟩
    obtain ⟨l, hl⟩ := (mem_pLinearSpan_iff _ _).mp (hstep ⟨k - 1, Nat.sub_lt hk one_pos⟩)
    have hempty : IsEmpty (Fin (k - ((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).val + 1))) :=
      ⟨fun j ↦ by have hj := j.isLt; dsimp only at hj; omega⟩
    simpa using hl
  · rintro ⟨hstep, hlast, hspan, hli⟩
    refine ⟨fun i ↦ ?_, hspan, hli⟩
    by_cases hi : i.val < k - 1
    · exact hstep i hi
    · have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hieq : i = ⟨k - 1, Nat.sub_lt hk one_pos⟩ := Fin.ext (by simp only; omega)
      rw [hieq, hlast hk, mem_pLinearSpan_iff]
      have hempty : IsEmpty (Fin (k - ((⟨k - 1, Nat.sub_lt hk one_pos⟩ : Fin k).val + 1))) :=
        ⟨fun j ↦ by have hj := j.isLt; dsimp only at hj; omega⟩
      exact ⟨0, by simp⟩

/-- Characterization of a nonempty `p`-basis (`0 < k`) with explicit terminal relation
`p • v ⟨k - 1, _⟩ = 0`. -/
theorem isPBasis_iff_of_pos (p : ℕ) {M : Type*} [AddCommMonoid M] (C : Set M) {k : ℕ}
    (hk : 0 < k) (v : Fin k → M) :
    IsPBasis p C v ↔
      (∀ i : Fin k, i.val < k - 1 → p • v i ∈ pLinearSpan p
        (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) ∧
      p • v ⟨k - 1, Nat.sub_lt hk one_pos⟩ = 0 ∧
      pLinearSpan p v = C ∧ PLinearIndependent p v := by
  rw [isPBasis_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2 hk, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun _ ↦ h2, h3, h4⟩⟩

/-- Zero belongs to the `p`-linear span of any tuple of vectors. -/
theorem zero_mem_pLinearSpan (p : ℕ) {M : Type*} [AddCommMonoid M] {k : ℕ} (v : Fin k → M) :
    0 ∈ pLinearSpan p v := ⟨0, by simp [ZMod.val_zero]⟩

private lemma pLinearSpan_tail_step {p : ℕ} {M : Type*} [AddCommMonoid M] {k : ℕ}
    {v : Fin (k + 1) → M}
    (hstep : ∀ i : Fin (k + 1), p • v i ∈
      pLinearSpan p (fun j : Fin ((k + 1) - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) :
    ∀ i : Fin k, p • v i.succ ∈ pLinearSpan p
      (fun j : Fin (k - (i.val + 1)) ↦ v (Fin.succ ⟨i.val + 1 + j.val, by omega⟩)) := by
  intro i; obtain ⟨l, hl⟩ := (mem_pLinearSpan_iff _ _).mp (hstep i.succ)
  have hlen : (k + 1) - (i.succ.val + 1) = k - (i.val + 1) := by simp [Fin.val_succ]
  refine ⟨l ∘ (finCongr hlen).symm, ?_⟩; rw [hl]
  refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp only [Finset.mem_univ]) (fun j _ ↦ ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1; exact congrArg v (Fin.ext (by
    have hj : ((finCongr hlen) j).val = j.val := rfl
    simp only [Fin.val_succ, hj]; omega))

private lemma pLinearSpan_head_mem {p : ℕ} {M : Type*} [AddCommMonoid M] {k : ℕ}
    {v : Fin (k + 1) → M}
    (hstep : ∀ i : Fin (k + 1), p • v i ∈
      pLinearSpan p (fun j : Fin ((k + 1) - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) :
    p • v 0 ∈ pLinearSpan p (v ∘ Fin.succ) := by
  obtain ⟨l, hl⟩ := (mem_pLinearSpan_iff _ _).mp (hstep 0)
  have hlen : (k + 1) - ((0 : Fin (k + 1)).val + 1) = k := by simp
  refine ⟨l ∘ (finCongr hlen).symm, ?_⟩; rw [hl]
  refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp only [Finset.mem_univ]) (fun j _ ↦ ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1; exact congrArg v (Fin.ext (by
    have hj : ((finCongr hlen) j).val = j.val := rfl
    change 0 + 1 + j.val = ((finCongr hlen) j).val + 1; rw [hj]; omega))

private lemma pLinearSpan_add_mem_aux (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] :
    ∀ {k : ℕ} {v : Fin k → M},
      (∀ i : Fin k, p • v i ∈
        pLinearSpan p (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) →
      ∀ {x y : M}, x ∈ pLinearSpan p v → y ∈ pLinearSpan p v → x + y ∈ pLinearSpan p v
  | 0, v, _, _, _, hx, hy => by
    obtain ⟨_, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy; simpa using zero_mem_pLinearSpan p v
  | k + 1, v, hstep, _, _, hx, hy => by
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
    have hstep' := pLinearSpan_tail_step hstep
    have hadd' {u w : M} := pLinearSpan_add_mem_aux p hstep' (x := u) (y := w)
    have hnsmul' : ∀ (n : ℕ) {u : M}, u ∈ pLinearSpan p (v ∘ Fin.succ) →
        n • u ∈ pLinearSpan p (v ∘ Fin.succ) := fun n u hu ↦ by
      induction n with
      | zero => simpa using zero_mem_pLinearSpan p (v ∘ Fin.succ)
      | succ n ih => rw [succ_nsmul]; exact hadd' ih hu
    let s := (a 0).val + (b 0).val; let r := s % p; let q := s / p
    have hr : r < p := Nat.mod_lt s (Fact.out (p := Nat.Prime p)).pos
    have hs : s = r + q * p := by rw [mul_comm]; exact (Nat.mod_add_div s p).symm
    let x' := ∑ j : Fin k, (a j.succ).val • (v ∘ Fin.succ) j
    let y' := ∑ j : Fin k, (b j.succ).val • (v ∘ Fin.succ) j
    have htail : q • (p • v 0) + (x' + y') ∈ pLinearSpan p (v ∘ Fin.succ) :=
      hadd' (hnsmul' q (pLinearSpan_head_mem hstep))
        (hadd' ⟨a ∘ Fin.succ, rfl⟩ ⟨b ∘ Fin.succ, rfl⟩)
    obtain ⟨c, hc⟩ := htail; refine ⟨Fin.cons (r : ZMod p) c, ?_⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ZMod.val_natCast_of_lt hr]
    have hsplit : (a 0).val • v 0 + (b 0).val • v 0 = r • v 0 + q • (p • v 0) := by
      rw [← add_nsmul]; change s • v 0 = r • v 0 + q • (p • v 0)
      rw [hs, add_nsmul, mul_comm q p, mul_nsmul]
    calc ((a 0).val • v 0 + x') + ((b 0).val • v 0 + y')
        = ((a 0).val • v 0 + (b 0).val • v 0) + (x' + y') := by abel
      _ = r • v 0 + (q • (p • v 0) + (x' + y')) := by rw [hsplit]; abel
      _ = r • v 0 + ∑ j : Fin k, (c j).val • v j.succ := by rw [hc]; rfl

private lemma pLinearSpan_neg_mem_aux (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] :
    ∀ {k : ℕ} {v : Fin k → M},
      (∀ i : Fin k, p • v i ∈
        pLinearSpan p (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) →
      ∀ {x : M}, x ∈ pLinearSpan p v → -x ∈ pLinearSpan p v
  | 0, v, _, _, hx => by obtain ⟨_, rfl⟩ := hx; simpa using zero_mem_pLinearSpan p v
  | k + 1, v, hstep, _, hx => by
    obtain ⟨a, rfl⟩ := hx; have hstep' := pLinearSpan_tail_step hstep
    have hadd' {u w : M} := pLinearSpan_add_mem_aux p hstep' (x := u) (y := w)
    have hneg' {u : M} := pLinearSpan_neg_mem_aux p hstep' (x := u)
    let x' := ∑ j : Fin k, (a j.succ).val • (v ∘ Fin.succ) j
    have hneg_x' : -x' ∈ pLinearSpan p (v ∘ Fin.succ) := hneg' ⟨a ∘ Fin.succ, rfl⟩
    by_cases ha0 : (a 0).val = 0
    · obtain ⟨c, hc⟩ := hneg_x'; refine ⟨Fin.cons 0 c, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ZMod.val_zero, zero_smul, zero_add]
      rw [ha0, zero_smul, zero_add]; change -x' = _; rw [hc]; rfl
    · have hp : 0 < p := (Fact.out (p := Nat.Prime p)).pos
      have halt : (a 0).val < p := ZMod.val_lt (a 0)
      let r := p - (a 0).val; have hr : r < p := by omega
      have hneg_head : -((a 0).val • v 0) = r • v 0 + (-(p • v 0)) := by
        have hsum : r • v 0 + (a 0).val • v 0 = p • v 0 := by
          rw [← add_nsmul, Nat.sub_add_cancel halt.le]
        rw [← hsum]; abel
      obtain ⟨c, hc⟩ := hadd' (hneg' (pLinearSpan_head_mem hstep)) hneg_x'
      refine ⟨Fin.cons (r : ZMod p) c, ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ZMod.val_natCast_of_lt hr]
      calc -((a 0).val • v 0 + x') = -((a 0).val • v 0) + (-x') := by abel
        _ = r • v 0 + (-(p • v 0) + (-x')) := by rw [hneg_head]; abel
        _ = r • v 0 + ∑ j : Fin k, (c j).val • v j.succ := by rw [hc]

private lemma pLinearEval_injective_aux (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] :
    ∀ {k : ℕ} {v : Fin k → M},
      (∀ i : Fin k, p • v i ∈
        pLinearSpan p (fun j : Fin (k - (i.val + 1)) ↦ v ⟨i.val + 1 + j.val, by omega⟩)) →
      PLinearIndependent p v → Function.Injective (fun l : Fin k → ZMod p ↦ ∑ i, (l i).val • v i)
  | 0, _, _, _, l₁, l₂, _ => Subsingleton.elim l₁ l₂
  | k + 1, v, hstep, hli, l₁, l₂, heq => by
    have hstep' := pLinearSpan_tail_step hstep
    have hli' : PLinearIndependent p (v ∘ Fin.succ) := fun l' hl' ↦ by
      have h0 : (∑ i : Fin (k + 1), (Fin.cons (α := fun _ ↦ ZMod p) 0 l' i).val • v i) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ZMod.val_zero, zero_smul, zero_add]; exact hl'
      ext j; simpa using congrFun (hli (Fin.cons 0 l') h0) j.succ
    have hsum_eq : (l₁ 0).val • v 0 + ∑ j : Fin k, (l₁ j.succ).val • (v ∘ Fin.succ) j =
        (l₂ 0).val • v 0 + ∑ j : Fin k, (l₂ j.succ).val • (v ∘ Fin.succ) j := by
      simpa [Fin.sum_univ_succ] using heq
    have hcontra : ∀ (a b : Fin (k + 1) → ZMod p), (a 0).val < (b 0).val →
        (a 0).val • v 0 + ∑ j : Fin k, (a j.succ).val • (v ∘ Fin.succ) j =
          (b 0).val • v 0 + ∑ j : Fin k, (b j.succ).val • (v ∘ Fin.succ) j → False := by
      intro a b hlt hab
      let d := (b 0).val - (a 0).val; have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
      have hd_lt : d < p := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt (b 0))
      let wa := ∑ j : Fin k, (a j.succ).val • (v ∘ Fin.succ) j
      let wb := ∑ j : Fin k, (b j.succ).val • (v ∘ Fin.succ) j
      obtain ⟨l', hl'⟩ := show wb - wa ∈ pLinearSpan p (v ∘ Fin.succ) by
        rw [sub_eq_add_neg]; exact pLinearSpan_add_mem_aux p hstep' ⟨b ∘ Fin.succ, rfl⟩
          (pLinearSpan_neg_mem_aux p hstep' ⟨a ∘ Fin.succ, rfl⟩)
      have hcomb : d • v 0 + (wb - wa) = 0 := by
        have h1 : (a 0).val • v 0 + wa = (a 0).val • v 0 + (d • v 0 + wb) := by
          rw [hab, ← Nat.add_sub_cancel' hlt.le, add_nsmul]; abel
        have h2 : wa = d • v 0 + wb := add_left_cancel h1; rw [← sub_eq_zero] at h2
        calc d • v 0 + (wb - wa) = -(wa - (d • v 0 + wb)) := by abel
          _ = 0 := by rw [h2, neg_zero]
      have hl0 : (∑ i : Fin (k + 1),
          (Fin.cons (α := fun _ ↦ ZMod p) (d : ZMod p) l' i).val • v i) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ZMod.val_natCast_of_lt hd_lt]
        change d • v 0 + ∑ j : Fin k, (l' j).val • (v ∘ Fin.succ) j = 0; rw [← hl']; exact hcomb
      have hd0 : (d : ZMod p) = 0 := by
        simpa using congrFun (hli (Fin.cons (d : ZMod p) l') hl0) 0
      have hd_val : d = 0 := by rw [← ZMod.val_natCast_of_lt hd_lt, hd0, ZMod.val_zero]
      omega
    rcases lt_trichotomy (l₁ 0).val (l₂ 0).val with hlt | heq0 | hgt
    · exact False.elim (hcontra l₁ l₂ hlt hsum_eq)
    · have hl0 : l₁ 0 = l₂ 0 := ZMod.val_injective p heq0
      have htail := pLinearEval_injective_aux p hstep' hli' (add_left_cancel (hl0 ▸ hsum_eq))
      ext i; exact Fin.cases hl0 (fun j ↦ congrFun htail j) i
    · exact False.elim (hcontra l₂ l₁ hgt hsum_eq.symm)

/-- The `p`-linear span of a `p`-basis of `C` equals `C`. -/
theorem IsPBasis.pLinearSpan_eq {p : ℕ} {M : Type*} [AddCommMonoid M] {C : Set M} {k : ℕ}
    {v : Fin k → M} (h : IsPBasis p C v) : pLinearSpan p v = C := h.2.1

/-- Every `p`-basis is `p`-linearly independent. -/
theorem IsPBasis.pLinearIndependent {p : ℕ} {M : Type*} [AddCommMonoid M] {C : Set M} {k : ℕ}
    {v : Fin k → M} (h : IsPBasis p C v) : PLinearIndependent p v := h.2.2

/-- Any subset `C` admitting a `p`-basis contains `0`. -/
theorem IsPBasis.zero_mem {p : ℕ} {M : Type*} [AddCommMonoid M] {C : Set M} {k : ℕ}
    {v : Fin k → M} (h : IsPBasis p C v) : 0 ∈ C :=
  h.pLinearSpan_eq ▸ zero_mem_pLinearSpan p v

/-- The `p`-linear span of a `p`-basis in an additive commutative group is closed under addition
when `p` is prime. -/
theorem IsPBasis.add_mem {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] {C : Set M}
    {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) {x y : M}
    (hx : x ∈ pLinearSpan p v) (hy : y ∈ pLinearSpan p v) : x + y ∈ pLinearSpan p v :=
  pLinearSpan_add_mem_aux p h.1 hx hy

/-- The `p`-linear span of a `p`-basis in an additive commutative group is closed under negation
when `p` is prime. -/
theorem IsPBasis.neg_mem {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] {C : Set M}
    {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) {x : M} (hx : x ∈ pLinearSpan p v) :
    -x ∈ pLinearSpan p v := pLinearSpan_neg_mem_aux p h.1 hx

/-- The `p`-linear span of a `p`-basis in an additive commutative group is closed under
subtraction when `p` is prime. -/
theorem IsPBasis.sub_mem {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] {C : Set M}
    {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) {x y : M}
    (hx : x ∈ pLinearSpan p v) (hy : y ∈ pLinearSpan p v) : x - y ∈ pLinearSpan p v := by
  rw [sub_eq_add_neg]; exact h.add_mem hx (h.neg_mem hy)

/-- Evaluation of `p`-linear combinations defines a bijection `(Fin k → ZMod p) → C` for any
`p`-basis `v : Fin k → M` of `C` in an additive commutative group. -/
theorem IsPBasis.eval_bijective {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] {C : Set M}
    {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) :
    Function.Bijective (fun l : Fin k → ZMod p ↦
      (⟨∑ i, (l i).val • v i, by rw [← h.pLinearSpan_eq]; exact ⟨l, rfl⟩⟩ : C)) := by
  refine ⟨fun _ _ heq ↦ pLinearEval_injective_aux p h.1 h.2.2 (congrArg Subtype.val heq), ?_⟩
  rintro ⟨x, hx⟩; rw [← h.pLinearSpan_eq, mem_pLinearSpan_iff] at hx
  obtain ⟨l, hl⟩ := hx; exact ⟨l, Subtype.ext hl.symm⟩

/-- A subset `C` of an additive commutative group admitting a `p`-basis of length `k` for a prime
`p` has cardinality `p ^ k`. -/
theorem IsPBasis.natCard_eq {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] {C : Set M}
    {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) : Nat.card C = p ^ k := by
  have heq := Nat.card_congr (Equiv.ofBijective _ h.eval_bijective)
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at heq
  exact heq.symm

/-- Any two `p`-bases of the same subset `C` of an additive commutative group for a prime `p` have
the same length. -/
theorem IsPBasis.length_unique {p : ℕ} [hp : Fact p.Prime] {M : Type*} [AddCommGroup M]
    {C : Set M} {k₁ k₂ : ℕ} {v₁ : Fin k₁ → M} {v₂ : Fin k₂ → M}
    (h₁ : IsPBasis p C v₁) (h₂ : IsPBasis p C v₂) : k₁ = k₂ :=
  Nat.pow_right_injective hp.out.two_le (h₁.natCard_eq.symm.trans h₂.natCard_eq)

/-- The `p`-dimension of a subset `C`, defined as `Nat.log p (Nat.card C)`. When `C` admits a
`p`-basis over an additive commutative group for a prime `p`, this equals the unique length of
every `p`-basis of `C`. -/
noncomputable def pDimension (p : ℕ) {M : Type*} (C : Set M) : ℕ := Nat.log p (Nat.card C)

/-- Unfolds `pDimension p C` to `Nat.log p (Nat.card C)`. -/
theorem pDimension_def (p : ℕ) {M : Type*} (C : Set M) :
    pDimension p C = Nat.log p (Nat.card C) := (rfl)

/-- If `v : Fin k → M` is a `p`-basis of `C` in an additive commutative group for a prime `p`,
then the `p`-dimension of `C` equals `k`. -/
theorem IsPBasis.pDimension_eq {p : ℕ} [hp : Fact p.Prime] {M : Type*} [AddCommGroup M]
    {C : Set M} {k : ℕ} {v : Fin k → M} (h : IsPBasis p C v) : pDimension p C = k := by
  rw [pDimension_def, h.natCard_eq, Nat.log_pow hp.out.one_lt]

/-! ### The $p$-basis matrix of a standard-form code -/

/-- Row index type `(i : Fin s) × Fin (s - i.val) × Fin (k i.castSucc)` for the `p`-basis matrix
associated with a standard-form generator matrix. -/
abbrev PBasisRow (s : ℕ) (k : Fin (s + 1) → ℕ) :=
  (i : Fin s) × Fin (s - i.val) × Fin (k i.castSucc)

/-- The `p`-basis matrix associated with `standardFormMatrix p s k A`, obtained by multiplying
each row `(i, r)` of `standardFormMatrix p s k A` by `(p : ZMod (p ^ s)) ^ m` for
`0 ≤ m < s - i`. -/
def pBasisMatrix (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Matrix (PBasisRow s k) (StandardCol s k) (ZMod (p ^ s)) :=
  Matrix.of fun ⟨i, m, r⟩ col ↦ (p : ZMod (p ^ s)) ^ m.val * standardFormMatrix p s k A ⟨i, r⟩ col

/-- Entry formula for `pBasisMatrix p s k A`. -/
@[simp]
theorem pBasisMatrix_apply (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (i : Fin s) (m : Fin (s - i.val)) (r : Fin (k i.castSucc)) (col : StandardCol s k) :
    pBasisMatrix p s k A ⟨i, m, r⟩ col =
      (p : ZMod (p ^ s)) ^ m.val * standardFormMatrix p s k A ⟨i, r⟩ col := (rfl)

/-- Row `(i, m, r)` of `pBasisMatrix p s k A` equals `(p : ZMod (p ^ s)) ^ m.val` times row
`(i, r)` of `standardFormMatrix p s k A`. -/
@[simp]
theorem pBasisMatrix_row (p s : ℕ) (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (i : Fin s) (m : Fin (s - i.val)) (r : Fin (k i.castSucc)) :
    (pBasisMatrix p s k A).row ⟨i, m, r⟩ =
      (p : ZMod (p ^ s)) ^ m.val • (standardFormMatrix p s k A).row ⟨i, r⟩ := by
  ext col; rfl

/-- Canonical equivalence `PBasisRow s k ≃ Fin (standardFormPExponent s k)` ordering row indices
`(i, m, r)` by block `i`, power `m`, and row `r`. -/
def pBasisRowEquivFin (s : ℕ) (k : Fin (s + 1) → ℕ) :
    PBasisRow s k ≃ Fin (standardFormPExponent s k) :=
  (Equiv.sigmaCongrRight fun _ ↦ finProdFinEquiv).trans finSigmaFinEquiv

/-- Explicit natural-number index assigned to `idx : PBasisRow s k` by `pBasisRowEquivFin s k`. -/
theorem pBasisRowEquivFin_apply_val (s : ℕ) (k : Fin (s + 1) → ℕ) (idx : PBasisRow s k) :
    (pBasisRowEquivFin s k idx : ℕ) =
      (∑ j : Fin idx.1.val, (s - j.val) * k (Fin.castLE idx.1.isLt.le j).castSucc) +
        (idx.2.2.val + k idx.1.castSucc * idx.2.1.val) := by
  rcases idx with ⟨i, m, r⟩
  have h1 : (pBasisRowEquivFin s k ⟨i, m, r⟩ : ℕ) =
      (finSigmaFinEquiv (⟨i, finProdFinEquiv (m, r)⟩ :
        (i : Fin s) × Fin ((s - i.val) * k i.castSucc)) : ℕ) := rfl
  rw [h1, finSigmaFinEquiv_apply]; rfl

/-- Increasing the power index `m` within the same block `i` and row `r` strictly increases the
`pBasisRowEquivFin` position. -/
theorem pBasisRowEquivFin_lt_of_lt_m {s : ℕ} {k : Fin (s + 1) → ℕ}
    {i : Fin s} {m₁ m₂ : Fin (s - i.val)} (hm : m₁.val < m₂.val) (r : Fin (k i.castSucc)) :
    pBasisRowEquivFin s k ⟨i, m₁, r⟩ < pBasisRowEquivFin s k ⟨i, m₂, r⟩ := by
  rw [Fin.lt_def, pBasisRowEquivFin_apply_val, pBasisRowEquivFin_apply_val]
  exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hm r.pos) _) _

private lemma standardFormMatrix_vecMul_eq_zero_dvd {p s : ℕ} [Fact p.Prime] {k : Fin (s + 1) → ℕ}
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (a : StandardRow s k → ZMod (p ^ s)) (ha : a ᵥ* standardFormMatrix p s k A = 0) :
    ∀ (i : Fin s) (r : Fin (k i.castSucc)), p ^ (s - i.val) ∣ (a ⟨i, r⟩).val := by
  have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  have hstrong : ∀ n : ℕ, ∀ (i : Fin s), i.val = n →
      ∀ r : Fin (k i.castSucc), p ^ (s - i.val) ∣ (a ⟨i, r⟩).val := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi r; have hcol := congrFun ha ⟨i.castSucc, r⟩
      rw [Pi.zero_apply, vecMul_eq_sum, Finset.sum_apply, Fintype.sum_sigma] at hcol
      simp only [Pi.smul_apply, smul_eq_mul] at hcol
      have hterm : ∀ j : Fin s, (∑ c : Fin (k j.castSucc),
            a ⟨j, c⟩ * standardFormMatrix p s k A ⟨j, c⟩ ⟨i.castSucc, r⟩) =
            if j = i then a ⟨i, r⟩ * (p : ZMod (p ^ s)) ^ i.val else 0 := by
        intro j
        rcases lt_trichotomy j.val i.val with hj | hj | hj
        · split_ifs with hji
          · subst hji; simp at hj
          · refine Finset.sum_eq_zero fun c _ ↦ ?_
            obtain ⟨t, ht⟩ := ih j.val (hi ▸ hj) j rfl c
            obtain ⟨z, hz⟩ := standardFormMatrix_apply_eq_pow_mul A j c ⟨i.castSucc, r⟩
            rw [hz, ← ZMod.natCast_zmod_val (a ⟨j, c⟩), ht, Nat.cast_mul, Nat.cast_pow]
            have hpow : (p : ZMod (p ^ s)) ^ (s - j.val) * (p : ZMod (p ^ s)) ^ j.val =
                (p : ZMod (p ^ s)) ^ s := by rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
            calc ((p : ZMod (p ^ s)) ^ (s - j.val) * (t : ZMod (p ^ s))) *
                  ((p : ZMod (p ^ s)) ^ j.val * z)
                = ((p : ZMod (p ^ s)) ^ (s - j.val) * (p : ZMod (p ^ s)) ^ j.val) *
                    ((t : ZMod (p ^ s)) * z) := by ring
              _ = 0 := by rw [hpow, pow_char_zmod_pow_eq_zero, zero_mul]
        · have hjeq : j = i := Fin.ext hj; subst hjeq; simp only [↓reduceIte]
          rw [Finset.sum_eq_single r]
          · simp
          · intro c _ hc; rw [standardFormMatrix_apply_castSucc]; simp [hc]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · split_ifs with hji
          · subst hji; simp at hj
          · refine Finset.sum_eq_zero fun c _ ↦ ?_
            rw [standardFormMatrix_apply_of_gt p s k A
              (by rw [Fin.val_castSucc]; exact hj), mul_zero]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
      have hdvd_s : p ^ s ∣ (a ⟨i, r⟩).val * p ^ i.val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast
        simpa [ZMod.natCast_zmod_val] using hcol
      have hdvd_s' : p ^ (s - i.val) * p ^ i.val ∣ (a ⟨i, r⟩).val * p ^ i.val := by
        rwa [← pow_add, Nat.sub_add_cancel i.isLt.le]
      exact (Nat.mul_dvd_mul_iff_right (pow_pos hp_pos i.val)).mp hdvd_s'
  exact fun i r ↦ hstrong i.val i rfl r

private lemma standardFormMatrix_vecMul_nat_eq_zero {p s : ℕ} [Fact p.Prime]
    {k : Fin (s + 1) → ℕ}
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    (b : (i : Fin s) → Fin (k i.castSucc) → ℕ)
    (hb : ∀ i r, b i r < p ^ (s - i.val))
    (h0 : (fun ⟨i, r⟩ ↦ (b i r : ZMod (p ^ s))) ᵥ* standardFormMatrix p s k A = 0) :
    ∀ i r, b i r = 0 := fun i r ↦ by
  have hdvd := standardFormMatrix_vecMul_eq_zero_dvd A _ h0 i r
  have hlt : b i r < p ^ s := lt_of_lt_of_le (hb i r)
    (Nat.pow_le_pow_right (Fact.out (p := Nat.Prime p)).pos (Nat.sub_le s i.val))
  rw [ZMod.val_natCast_of_lt hlt] at hdvd; exact Nat.eq_zero_of_dvd_of_lt hdvd (hb i r)

private lemma mem_ringGeneratedBy_standardForm_exists_nat {p s : ℕ} [Fact p.Prime]
    {k : Fin (s + 1) → ℕ}
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s)))
    {x : StandardCol s k → ZMod (p ^ s)}
    (hx : x ∈ ringGeneratedBy (standardFormMatrix p s k A)) :
    ∃ b : (i : Fin s) → Fin (k i.castSucc) → ℕ,
      (∀ i r, b i r < p ^ (s - i.val)) ∧
      (fun ⟨i, r⟩ ↦ (b i r : ZMod (p ^ s))) ᵥ* standardFormMatrix p s k A = x := by
  obtain ⟨a, ha⟩ := mem_ringGeneratedBy_iff.mp hx
  have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  refine ⟨fun i r ↦ (a ⟨i, r⟩).val % p ^ (s - i.val),
    fun i r ↦ Nat.mod_lt _ (pow_pos hp_pos _), ?_⟩
  rw [← ha]; ext col; simp only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun ⟨i, r⟩ _ ↦ ?_
  obtain ⟨z, hz⟩ := standardFormMatrix_apply_eq_pow_mul A i r col
  change ((a ⟨i, r⟩).val % p ^ (s - i.val) : ZMod (p ^ s)) *
      standardFormMatrix p s k A ⟨i, r⟩ col =
    a ⟨i, r⟩ * standardFormMatrix p s k A ⟨i, r⟩ col
  rw [hz, ← mul_assoc, ← mul_assoc]; congr 1
  have hps_eq : p ^ s = p ^ (s - i.val) * p ^ i.val := by
    rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
  have hdiv1 : ((a ⟨i, r⟩).val % p ^ (s - i.val)) * p ^ i.val +
      (p ^ (s - i.val) * p ^ i.val) * ((a ⟨i, r⟩).val / p ^ (s - i.val)) =
        (a ⟨i, r⟩).val * p ^ i.val := by
    calc ((a ⟨i, r⟩).val % p ^ (s - i.val)) * p ^ i.val +
          (p ^ (s - i.val) * p ^ i.val) * ((a ⟨i, r⟩).val / p ^ (s - i.val))
        = ((a ⟨i, r⟩).val % p ^ (s - i.val) +
            p ^ (s - i.val) * ((a ⟨i, r⟩).val / p ^ (s - i.val))) * p ^ i.val := by ring
      _ = (a ⟨i, r⟩).val * p ^ i.val := by rw [Nat.mod_add_div]
  rw [← hps_eq] at hdiv1
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ s))) hdiv1
  push_cast at hcast
  rwa [pow_char_zmod_pow_eq_zero, zero_mul, add_zero, ZMod.natCast_zmod_val] at hcast

private lemma nat_base_p_expansion {p : ℕ} (hp : 0 < p) :
    ∀ t b : ℕ, b < p ^ t → b = ∑ m : Fin t, ((b / p ^ m.val) % p) * p ^ m.val
  | 0, b, hb => by have hb0 : b = 0 := Nat.lt_one_iff.mp (by simpa using hb); simp [hb0]
  | t + 1, b, hb => by
    have hlt : b / p < p ^ t := by rw [Nat.div_lt_iff_lt_mul hp]; simpa [pow_succ] using hb
    have ih := nat_base_p_expansion hp t (b / p) hlt
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hsum : ∑ m : Fin t, ((b / p ^ (m.val + 1)) % p) * p ^ (m.val + 1) =
        p * ∑ m : Fin t, (((b / p) / p ^ m.val) % p) * p ^ m.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; ring
    rw [hsum, ← ih, Nat.mod_add_div]

/-- The rows of `pBasisMatrix p s k A` ordered by `pBasisRowEquivFin s k` form a `p`-basis of
`ringGeneratedBy (standardFormMatrix p s k A)`. -/
theorem pBasisMatrix_isPBasis (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    IsPBasis p (ringGeneratedBy (standardFormMatrix p s k A) : Set _)
      ((pBasisMatrix p s k A).row ∘ (pBasisRowEquivFin s k).symm) := by
  let e := pBasisRowEquivFin s k; let B := pBasisMatrix p s k A
  let G := standardFormMatrix p s k A; let v := B.row ∘ e.symm
  have hp : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  have : Fact (1 < p) := ⟨(Fact.out (p := Nat.Prime p)).one_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro idx; rcases he_eq : e.symm idx with ⟨i, m, r⟩
    have hidx : idx = e ⟨i, m, r⟩ := (Equiv.symm_apply_eq e).mp he_eq
    have hv_eq : p • v idx = (p : ZMod (p ^ s)) • B.row ⟨i, m, r⟩ := by
      simp [v, he_eq, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ s)) p]
    rw [hv_eq, mem_pLinearSpan_iff]
    by_cases hm : m.val + 1 < s - i.val
    · let m' : Fin (s - i.val) := ⟨m.val + 1, hm⟩; let idx' := e ⟨i, m', r⟩
      have hlt : idx < idx' := hidx ▸ pBasisRowEquivFin_lt_of_lt_m (by simp [m']) r
      let j : Fin (standardFormPExponent s k - (idx.val + 1)) :=
        ⟨idx'.val - (idx.val + 1), by omega⟩
      have hj_eq : (⟨idx.val + 1 + j.val, by omega⟩ : Fin (standardFormPExponent s k)) = idx' :=
        Fin.ext (by simp [j]; omega)
      refine ⟨Pi.single j 1, ?_⟩
      rw [Fintype.sum_eq_single j (fun j' hj' ↦ by simp [Pi.single_eq_of_ne hj', ZMod.val_zero]),
        Pi.single_eq_same, ZMod.val_one, one_smul, hj_eq]
      simp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]
      ext col; simp [B, m', pow_succ]; ring
    · have hm_eq : m.val + 1 = s - i.val := by omega
      refine ⟨0, ?_⟩
      simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero]
      ext col; obtain ⟨z, hz⟩ := standardFormMatrix_apply_eq_pow_mul A i r col
      simp only [Pi.smul_apply, smul_eq_mul, B, pBasisMatrix_row, Matrix.row_apply, Pi.zero_apply]
      change (p : ZMod (p ^ s)) * ((p : ZMod (p ^ s)) ^ m.val * G ⟨i, r⟩ col) = 0
      dsimp only [G]; rw [hz]
      calc (p : ZMod (p ^ s)) * ((p : ZMod (p ^ s)) ^ m.val * ((p : ZMod (p ^ s)) ^ i.val * z))
          = (p : ZMod (p ^ s)) ^ (i.val + (m.val + 1)) * z := by rw [pow_add, pow_succ]; ring
        _ = (p : ZMod (p ^ s)) ^ s * z := by congr 2; omega
        _ = 0 := by rw [pow_char_zmod_pow_eq_zero, zero_mul]
  · ext x; rw [mem_pLinearSpan_iff, SetLike.mem_coe]; constructor
    · rintro ⟨l, rfl⟩; refine Submodule.sum_mem _ fun idx _ ↦ ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ s))]; refine Submodule.smul_mem _ _ ?_
      simp only [Function.comp_apply]; rw [pBasisMatrix_row]
      exact Submodule.smul_mem _ _ (row_mem_ringGeneratedBy G _)
    · intro hx; obtain ⟨b, hb_lt, hb_eq⟩ := mem_ringGeneratedBy_standardForm_exists_nat A hx
      let l' : PBasisRow s k → ZMod p := fun ⟨i, m, r⟩ ↦ (((b i r / p ^ m.val) % p : ℕ) : ZMod p)
      refine ⟨l' ∘ e.symm, ?_⟩
      have he_sum : (∑ idx, ((l' ∘ e.symm) idx).val • v idx) =
          ∑ u : PBasisRow s k, (l' u).val • B.row u :=
        e.symm.sum_comp (fun u ↦ (l' u).val • B.row u)
      rw [he_sum, ← hb_eq]; ext col
      simp only [Finset.sum_apply, Pi.smul_apply, B, Matrix.row_apply, vecMul_eq_sum, smul_eq_mul]
      simp only [nsmul_eq_mul]; rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [pBasisMatrix_apply, ← mul_assoc, ← Finset.sum_mul]; congr 1
      have hcast : (b i r : ZMod (p ^ s)) = ∑ m : Fin (s - i.val),
          ((b i r / p ^ m.val % p : ℕ) : ZMod (p ^ s)) * (p : ZMod (p ^ s)) ^ m.val := by
        have h := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ s)))
          (nat_base_p_expansion hp (s - i.val) (b i r) (hb_lt i r))
        push_cast at h; exact h
      rw [hcast]; refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [l']
  · intro l hl
    let b : (i : Fin s) → Fin (k i.castSucc) → ℕ := fun i r ↦
      ∑ m : Fin (s - i.val), (l (e ⟨i, m, r⟩)).val * p ^ m.val
    have hb_lt (i : Fin s) (r : Fin (k i.castSucc)) : b i r < p ^ (s - i.val) := by
      have hsum_le : b i r ≤ ∑ m : Fin (s - i.val), (p - 1) * p ^ m.val :=
        Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (ZMod.val_lt _))
      have hgeom : ∀ t : ℕ, ∑ m : Fin t, (p - 1) * p ^ m.val + 1 = p ^ t := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          have h1 : (p - 1) * p ^ t = p ^ (t + 1) - p ^ t := by
            rw [Nat.sub_mul, one_mul, ← pow_succ']
          have hle : p ^ t ≤ p ^ (t + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ t); omega
      have hg := hgeom (s - i.val); omega
    have hb_vec : (fun ⟨i, r⟩ ↦ (b i r : ZMod (p ^ s))) ᵥ* G = 0 := by
      rw [← hl, ← e.sum_comp]; ext col
      simp only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply]
      simp only [smul_eq_mul, nsmul_eq_mul]; rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [b, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [Function.comp_apply]
      rw [Equiv.symm_apply_apply, pBasisMatrix_row, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      ring
    have hb0 := standardFormMatrix_vecMul_nat_eq_zero A b hb_lt hb_vec
    ext idx; rcases he_eq : e.symm idx with ⟨i, m, r⟩
    have hidx : idx = e ⟨i, m, r⟩ := (Equiv.symm_apply_eq e).mp he_eq
    have hsum0 := hb0 i r; dsimp only [b] at hsum0; rw [Finset.sum_eq_zero_iff] at hsum0
    have hval0 : (l idx).val = 0 := hidx ▸
      (mul_eq_zero.mp (hsum0 m (Finset.mem_univ m))).resolve_right (pow_ne_zero m.val hp.ne')
    simpa [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ ↦ (n : ZMod p)) hval0

/-- Cardinality of the linear code generated by `standardFormMatrix p s k A`, equal to
`p ^ standardFormPExponent s k`. -/
theorem card_ringGeneratedBy_standardForm (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Nat.card (ringGeneratedBy (standardFormMatrix p s k A)) = p ^ standardFormPExponent s k := by
  simpa using (pBasisMatrix_isPBasis p s k A).natCard_eq

/-- The `p`-dimension of the linear code generated by `standardFormMatrix p s k A` equals
`standardFormPExponent s k`. -/
theorem pDimension_ringGeneratedBy_standardForm (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    pDimension p
      (ringGeneratedBy (standardFormMatrix p s k A) : Set (StandardCol s k → ZMod (p ^ s))) =
      standardFormPExponent s k :=
  (pBasisMatrix_isPBasis p s k A).pDimension_eq

/-- A standard-form code over `ZMod (p ^ s)` is free as a `ZMod (p ^ s)`-module if and only if
all non-unit row blocks `1 ≤ i.val` have block size `k i.castSucc = 0`. -/
theorem isFree_ringGeneratedBy_standardForm_iff (p s : ℕ) [Fact p.Prime] (k : Fin (s + 1) → ℕ)
    (A : ∀ i : Fin s, ∀ j : Fin (s + 1), i.val < j.val →
      Matrix (Fin (k i.castSucc)) (Fin (k j)) (ZMod (p ^ s))) :
    Module.Free (ZMod (p ^ s)) (ringGeneratedBy (standardFormMatrix p s k A)) ↔
      ∀ i : Fin s, 1 ≤ i.val → k i.castSucc = 0 := by
  let G := standardFormMatrix p s k A; let C := ringGeneratedBy G; constructor
  · intro hfree i₀ hi₀; by_contra hk₀
    have hs : 1 ≤ s := Nat.le_trans hi₀ i₀.isLt.le
    let r₀ : Fin (k i₀.castSucc) := ⟨0, Nat.pos_of_ne_zero hk₀⟩
    let v : C := ⟨G.row ⟨i₀, r₀⟩, row_mem_ringGeneratedBy G _⟩
    have hv_kill : (p : ZMod (p ^ s)) ^ (s - 1) • v = 0 := by
      ext col; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
        Pi.zero_apply, v, Matrix.row_apply]
      obtain ⟨z, hz⟩ := standardFormMatrix_apply_eq_pow_mul A i₀ r₀ col
      change (p : ZMod (p ^ s)) ^ (s - 1) * standardFormMatrix p s k A ⟨i₀, r₀⟩ col = 0; rw [hz]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : s ≤ s - 1 + i₀.val)
      have hpow : (p : ZMod (p ^ s)) ^ (s - 1) * (p : ZMod (p ^ s)) ^ i₀.val = 0 := by
        rw [← pow_add, ht, add_comm t s, pow_add, pow_char_zmod_pow_eq_zero, zero_mul]
      rw [← mul_assoc, hpow, zero_mul]
    let b := Module.Free.chooseBasis (ZMod (p ^ s)) C; let f := b.repr v
    have hf_kill (idx : Module.Free.ChooseBasisIndex (ZMod (p ^ s)) C) :
        (p : ZMod (p ^ s)) ^ (s - 1) * f idx = 0 := by
      simpa [f, map_smul, smul_eq_mul] using congrArg (fun u ↦ b.repr u idx) hv_kill
    let g := f.mapRange (fun c ↦ ((c.val / p : ℕ) : ZMod (p ^ s))) (by simp)
    have hpg : (p : ZMod (p ^ s)) • g = f := by
      ext idx; simp only [Finsupp.smul_apply, smul_eq_mul, g, Finsupp.mapRange_apply]
      have hdvd_s : p ^ s ∣ p ^ (s - 1) * (f idx).val := by
        refine (ZMod.natCast_eq_zero_iff (p ^ (s - 1) * (f idx).val) (p ^ s)).mp ?_
        push_cast; simpa [ZMod.natCast_zmod_val] using hf_kill idx
      have hdvd_s' : p ^ (s - 1) * p ∣ p ^ (s - 1) * (f idx).val := by
        rwa [← pow_succ, Nat.sub_add_cancel hs]
      have hp_dvd : p ∣ (f idx).val :=
        (Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out (p := Nat.Prime p)).pos _)).mp hdvd_s'
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod (p ^ s))) (Nat.mul_div_cancel' hp_dvd)
      push_cast at hcast; rwa [ZMod.natCast_zmod_val] at hcast
    let w : C := b.repr.symm g
    have hw_eq : (p : ZMod (p ^ s)) • w = v := by
      rw [show w = b.repr.symm g from rfl, ← map_smul, hpg, b.repr.symm_apply_apply]
    obtain ⟨a, ha⟩ := mem_ringGeneratedBy_iff.mp w.2
    let c : StandardRow s k → ZMod (p ^ s) :=
      (fun u ↦ (p : ZMod (p ^ s)) * a u) - Pi.single ⟨i₀, r₀⟩ 1
    have hc_vec : c ᵥ* G = 0 := by
      have h1 : (fun u ↦ (p : ZMod (p ^ s)) * a u) ᵥ* G = (p : ZMod (p ^ s)) • w.1 := by
        rw [← ha]; ext col; simp [vecMul_eq_sum, mul_assoc, Finset.mul_sum]
      have h2 : (Pi.single (⟨i₀, r₀⟩ : StandardRow s k) (1 : ZMod (p ^ s))) ᵥ* G = v.1 := by
        ext col
        simp only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        simp [v]
      have hsub : c ᵥ* G = ((fun u ↦ (p : ZMod (p ^ s)) * a u) ᵥ* G) -
          ((Pi.single (⟨i₀, r₀⟩ : StandardRow s k) (1 : ZMod (p ^ s))) ᵥ* G) := by
        ext col; simp [c, vecMul_eq_sum, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, h1, h2]; have hval := congrArg Subtype.val hw_eq
      simp only [SetLike.val_smul] at hval; rw [hval, sub_self]
    have hp_dvd : p ∣ (c ⟨i₀, r₀⟩).val := dvd_trans (dvd_pow_self p (by omega : s - i₀.val ≠ 0))
      (standardFormMatrix_vecMul_eq_zero_dvd A c hc_vec i₀ r₀)
    let π : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) (ZMod p)
    have hπ0 : π (c ⟨i₀, r₀⟩) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff] at hp_dvd
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]; exact hp_dvd
    have hπ1 : π (c ⟨i₀, r₀⟩) = -1 := by simp [c, map_sub, map_mul, map_natCast]
    exact one_ne_zero (neg_eq_zero.mp (hπ1.symm.trans hπ0))
  · intro hk0; cases s with
    | zero =>
      have hbot : C = ⊥ := by rw [eq_bot_iff, ringGeneratedBy_le_iff]; intro ⟨i, _⟩; exact i.elim0
      have hsub : Subsingleton C := by rw [hbot]; infer_instance
      exact Module.Free.of_basis (Module.Basis.mk
        (linearIndependent_empty_type : LinearIndependent (ZMod (p ^ 0)) (Fin.elim0 : Fin 0 → C))
        fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    | succ s' =>
      let row₀ : Fin (k (0 : Fin (s' + 1)).castSucc) → C :=
        fun r ↦ ⟨G.row ⟨0, r⟩, row_mem_ringGeneratedBy G _⟩
      have hG (r c : Fin (k (0 : Fin (s' + 1)).castSucc)) :
          G ⟨0, r⟩ ⟨0, Fin.cast (congrArg k Fin.castSucc_zero) c⟩ = if r = c then 1 else 0 := by
        dsimp only [G]; have h := standardFormMatrix_apply_castSucc p (s' + 1) k A 0 r c
        have hcol : (⟨(0 : Fin (s' + 1)).castSucc, c⟩ : StandardCol (s' + 1) k) =
            ⟨0, Fin.cast (congrArg k Fin.castSucc_zero) c⟩ :=
          Sigma.ext Fin.castSucc_zero (by
            rw [Fin.heq_ext_iff (congrArg k Fin.castSucc_zero)]
            exact (Fin.val_cast (congrArg k Fin.castSucc_zero) c).symm)
        rw [hcol] at h; simpa [Fin.val_zero, pow_zero] using h
      have hli : LinearIndependent (ZMod (p ^ (s' + 1))) row₀ := by
        rw [Fintype.linearIndependent_iff]; intro a ha c
        have hcol := congrFun (congrArg Subtype.val ha)
          ⟨0, Fin.cast (congrArg k Fin.castSucc_zero) c⟩
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, row₀, Matrix.row_apply] at hcol
        rw [Finset.sum_eq_single c] at hcol
        · rw [hG c c] at hcol; simp only [↓reduceIte, mul_one] at hcol; exact hcol
        · intro r _ hr; rw [hG r c]; split_ifs with hrc
          · exact absurd hrc hr
          · exact mul_zero _
        · intro hc; exact absurd (Finset.mem_univ c) hc
      have hspan : ⊤ ≤ Submodule.span (ZMod (p ^ (s' + 1))) (Set.range row₀) := by
        rintro ⟨x, hx⟩ _; obtain ⟨a, ha⟩ := mem_ringGeneratedBy_iff.mp hx
        have hsum : (⟨x, hx⟩ : C) =
            ∑ r : Fin (k (0 : Fin (s' + 1)).castSucc), a ⟨0, r⟩ • row₀ r := by
          ext col; change x col = _; rw [← ha]
          simp only [vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Submodule.coe_sum, SetLike.val_smul, row₀, Matrix.row_apply]
          rw [Fintype.sum_sigma, Finset.sum_eq_single 0]
          · intro i _ hi
            have hki : k i.castSucc = 0 := hk0 i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))
            exact Finset.sum_eq_zero fun r _ ↦
              absurd (lt_of_lt_of_eq r.isLt hki) (Nat.not_lt_zero _)
          · intro hmem; exact absurd (Finset.mem_univ 0) hmem
        rw [hsum]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      exact Module.Free.of_basis (Module.Basis.mk hli hspan)

/-- For `p = 3`, `s = 2`, and block sizes `![1, 0, 0]` over `ZMod (3 ^ 2)`, the ordered rows of
`pBasisMatrix` form a `3`-basis of length `2` whose last basis vector satisfies `3 • v = 0`
whereas `2 • v ≠ 0`. -/
theorem pBasisMatrix_two_nsmul_last_ne_zero_counterexample :
    IsPBasis 3
      (ringGeneratedBy (standardFormMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)) :
        Set (StandardCol 2 ![1, 0, 0] → ZMod (3 ^ 2)))
      ((pBasisMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)).row ∘
        (pBasisRowEquivFin 2 ![1, 0, 0]).symm) ∧
    (3 : ℕ) • ((pBasisMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)).row ∘
      (pBasisRowEquivFin 2 ![1, 0, 0]).symm)
      ⟨standardFormPExponent 2 ![1, 0, 0] - 1, by decide⟩ = 0 ∧
    (2 : ℕ) • ((pBasisMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)).row ∘
      (pBasisRowEquivFin 2 ![1, 0, 0]).symm)
      ⟨standardFormPExponent 2 ![1, 0, 0] - 1, by decide⟩ ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbasis := pBasisMatrix_isPBasis 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)
  refine ⟨hbasis, ((isPBasis_iff_of_pos 3 _ (by decide) _).mp hbasis).2.1, fun h2 ↦ ?_⟩
  have hcol := congrFun h2 ⟨(0 : Fin 2).castSucc, ⟨0, by decide⟩⟩
  have hsymm : (pBasisRowEquivFin 2 ![1, 0, 0]).symm
      ⟨standardFormPExponent 2 ![1, 0, 0] - 1, by decide⟩ =
      ⟨0, ⟨1, by decide⟩, ⟨0, by decide⟩⟩ := (pBasisRowEquivFin 2 ![1, 0, 0]).injective
    (by rw [Equiv.apply_symm_apply]; ext; rw [pBasisRowEquivFin_apply_val]; decide)
  have hrow : ((pBasisMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)).row ∘
      (pBasisRowEquivFin 2 ![1, 0, 0]).symm) ⟨standardFormPExponent 2 ![1, 0, 0] - 1, by decide⟩ =
      (3 : ZMod (3 ^ 2)) •
        (standardFormMatrix 3 2 ![1, 0, 0] (fun _ _ _ ↦ 0)).row ⟨0, ⟨0, by decide⟩⟩ := by
    rw [Function.comp_apply, hsymm, pBasisMatrix_row]; simp only [pow_one, Nat.cast_ofNat]
  rw [Pi.smul_apply, Pi.zero_apply, hrow, Pi.smul_apply, Matrix.row_apply,
    standardFormMatrix_apply_castSucc] at hcol
  exact absurd hcol (by decide)

end PBasis

end Papers.arxiv_2210_16165
