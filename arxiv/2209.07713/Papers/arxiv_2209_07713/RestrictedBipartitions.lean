module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2209_07713.Defs
public import Papers.arxiv_2209_07713.HypergeometricLemmas
public import Papers.arxiv_2209_07713.BerkovichUncu

/-!
# Restricted $2$-Multipartitions, Staircase Decompositions, and Triple-Sum Identities

This module formalizes Sections 3.1.2 and 3.1.3 of Chern--Li--Stanton--Xue--Yee
(`arXiv:2209.07713`) under standard Lean axioms, building on `BerkovichUncu`:
1. Staircase decompositions $\pi \mapsto (\delta(\pi), \sigma(\pi))$ of strict partitions and the
   benchmark on $\pi = (9, 7, 6, 3)$ (`staircaseDiagram`, `strictReducedDiagram`,
   `strictOfLenEquivBounded`, `nineSevenSixThree_staircase_and_residue`).
2. Bivariate and fixed-residue generating series for $\Lambda^{2,2}$ and $\Lambda^{1,2}$,
   triple-sum and double-sum identities, and a counterexample to the literal printed
   $\omega$-signs in the $[x^\omega] G_1$ exponents (`residueGenFun`, `bivariateGenFun`,
   `g1omega_literal_exponent_false`).

## Main declarations

- `staircaseDiagram`, `strictReducedDiagram`, `strictOfLenEquivBounded`,
  `nineSevenSixThree_staircase_and_residue`, `residueGenFun`, `bivariateGenFun`,
  `summable_norm_residueGenFun_uncurry`, `bivariateGenFun_eq_tsum_size`,
  `bivariateGenFun_two_two_decomp`, `bivariateGenFun_two_two_sum`,
  `residueGenFun_two_two_eq_g2omega`, `bivariateGenFun_one_two_decomp`,
  `bivariateGenFun_one_two_sum`, `residueGenFun_one_two_eq_g1omega`,
  `g1omega_literal_exponent_false`.

## Source correspondence

- `main.tex` Section 3.1.2 (`lines 604–726`: `\label{fig1}`,
  `\eqref{eq:Lambda^{2,2}-gf-0}`, `\label{th:Lambda^{2,2}-sum}`, `\eqref{g2omega}`) and
  Section 3.1.3 (`lines 727–762`: `\eqref{eq:Lambda^{1,2}-gf-0}`,
  `\label{th:Lambda^{1,2}-sum}`, `\eqref{g1omega}`).

## Formalization Notes

- In `\eqref{g1omega}` (`main.tex:758–761`), the printed $q$-exponents carry $+\omega$ and $-\omega$
  instead of $-\omega$ and $+\omega$ (cf. `\eqref{eq:G1-omega-rs}` at `main.tex:914–915`). Verified
  false as printed at $\omega = -1, q = 1/4$ in `g1omega_literal_exponent_false` and proved in
  repaired form in `residueGenFun_one_two_eq_g1omega`.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_sq_sub_nonneg (k : ℤ) : 0 ≤ 2 * k ^ 2 - k := by
  rcases le_or_gt k 0 with hk | hk
  · nlinarith
  · have : 1 ≤ k := by omega
    nlinarith

/-! ### 1. Staircase Decomposition of Strict Partitions -/

private lemma antitone_staircase (n : ℕ) : Antitone (fun i : Fin n ↦ n - i.1) :=
  fun _ _ h ↦ Nat.sub_le_sub_left h n

/-- The staircase Young diagram $\delta_n = (n, n - 1, \dots, 1)$ of length $n$. -/
def staircaseDiagram (n : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (antitone_staircase n)

@[simp, grind =]
theorem rowLen_staircaseDiagram (n i : ℕ) : (staircaseDiagram n).rowLen i = n - i :=
  if hi : i < n then YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  else (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)).trans (by omega)

@[simp, grind =]
theorem diagLength_staircaseDiagram (n : ℕ) : diagLength (staircaseDiagram n) = n :=
  diagLength_ofRowLensFin_of_pos _ _ fun i ↦ Nat.sub_pos_of_lt i.2

@[simp, grind =]
theorem card_staircaseDiagram (n : ℕ) : (staircaseDiagram n).card = n * (n + 1) / 2 := by
  induction n with
  | zero => simp [card_eq_sum_rowLen]
  | succ m ih =>
    rw [card_eq_sum_rowLen, diagLength_staircaseDiagram, Finset.sum_range_succ' _ m,
      rowLen_staircaseDiagram, Nat.sub_zero, show (∑ k ∈ Finset.range m,
        (staircaseDiagram (m + 1)).rowLen (k + 1)) = (staircaseDiagram m).card by
        rw [card_eq_sum_rowLen, diagLength_staircaseDiagram]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [rowLen_staircaseDiagram, rowLen_staircaseDiagram]; omega, ih]
    have := two_mul_tri_nat m; have := two_mul_tri_nat (m + 1); nlinarith

private lemma strict_sub_staircase_antitone {π : YoungDiagram} (hπ : IsStrictDiagram π) :
    Antitone (fun i : Fin (diagLength π) ↦ π.rowLen i.1 - (diagLength π - i.1)) := by
  intro a b hab; obtain ⟨d, hd⟩ : ∃ d, b.1 - a.1 = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero => have : a = b := Fin.ext (by have : a.1 ≤ b.1 := hab; omega); subst this; exact le_rfl
  | succ d ih =>
    have ha1 : a.1 + 1 < diagLength π := by have := b.2; omega
    have hstep := isStrictDiagram_iff.mp hπ a.1 (Nat.lt_of_succ_lt ha1)
    have hih := ih (a := ⟨a.1 + 1, ha1⟩) (Fin.le_def.mpr (by dsimp; omega)) (by dsimp; omega)
    dsimp only at hih ⊢; omega

private lemma strict_rowLen_ge_staircase {π : YoungDiagram} (hπ : IsStrictDiagram π) :
    ∀ i < diagLength π, diagLength π - i ≤ π.rowLen i := by
  intro i hi; obtain ⟨d, hd⟩ : ∃ d, diagLength π - 1 - i = d := ⟨_, rfl⟩
  induction d generalizing i with
  | zero => have := lt_diagLength_iff_rowLen_pos.mp hi; omega
  | succ d ih =>
    have := ih (i + 1) (by omega) (by omega)
    have := isStrictDiagram_iff.mp hπ i hi; omega

/-- Reduced partition $\sigma(\pi) = (\pi_1 - \ell(\pi), \dots, \pi_{\ell(\pi)} - 1)^{\mathsf{t}}$
associated to a strict Young diagram $\pi$ (returning $\bot$ if $\pi$ is not strict). -/
def strictReducedDiagram (π : YoungDiagram) : YoungDiagram :=
  if h : IsStrictDiagram π then
    (YoungDiagram.ofRowLensFin _ (strict_sub_staircase_antitone h)).transpose
  else ⊥

/-- Row lengths of $\sigma(\pi)^{\mathsf{t}}$ for any strict diagram $\pi$. -/
theorem rowLen_transpose_strictReducedDiagram {π : YoungDiagram} (hπ : IsStrictDiagram π)
    (i : ℕ) :
    (strictReducedDiagram π).transpose.rowLen i = π.rowLen i - (diagLength π - i) := by
  unfold strictReducedDiagram
  rw [dite_eq_left_of_eq_true (eq_true hπ), YoungDiagram.transpose_transpose]
  by_cases hi : i < diagLength π
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
      rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)]; omega

/-- Row-wise staircase decomposition $\pi_i = \delta(\pi)_i + (\sigma(\pi)^{\mathsf{t}})_i$. -/
theorem rowLen_eq_staircase_add_strictReducedDiagram_transpose {π : YoungDiagram}
    (hπ : IsStrictDiagram π) (i : ℕ) : π.rowLen i =
      (staircaseDiagram (diagLength π)).rowLen i + (strictReducedDiagram π).transpose.rowLen i := by
  rw [rowLen_staircaseDiagram, rowLen_transpose_strictReducedDiagram hπ]
  by_cases hi : i < diagLength π
  · have := strict_rowLen_ge_staircase hπ i hi; omega
  · rw [rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hi)]; omega

private lemma antitone_addStaircase (n : ℕ) (σ : YoungDiagram) :
    Antitone (fun i : Fin n ↦ (n - i.1) + σ.transpose.rowLen i.1) :=
  fun a b hab ↦ Nat.add_le_add (Nat.sub_le_sub_left hab n) (σ.transpose.rowLen_anti a.1 b.1 hab)

private def addStaircase (n : ℕ) (σ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin _ (antitone_addStaircase n σ)

private lemma rowLen_addStaircase (n : ℕ) (σ : YoungDiagram) (i : ℕ) :
    (addStaircase n σ).rowLen i = if i < n then (n - i) + σ.transpose.rowLen i else 0 := by
  split_ifs with hi
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

private lemma diagLength_addStaircase (n : ℕ) (σ : YoungDiagram) :
    diagLength (addStaircase n σ) = n :=
  diagLength_ofRowLensFin_of_pos _ _ fun i ↦ by have := i.2; omega

private lemma isStrictDiagram_addStaircase (n : ℕ) (σ : YoungDiagram) :
    IsStrictDiagram (addStaircase n σ) := by
  rw [isStrictDiagram_iff, diagLength_addStaircase]; intro i _
  rw [rowLen_addStaircase, rowLen_addStaircase]
  split_ifs <;> · have := σ.transpose.rowLen_anti i (i + 1) (Nat.le_succ i); omega

/-- Explicit bijection $\pi \mapsto \sigma(\pi)$ between strict Young diagrams of length $n$ and
ordinary Young diagrams with parts at most $n$. -/
def strictOfLenEquivBounded (n : ℕ) :
    {π : YoungDiagram // IsStrictDiagram π ∧ diagLength π = n} ≃
      {σ : YoungDiagram // σ.rowLen 0 ≤ n} where
  toFun x := ⟨strictReducedDiagram x.1, by
    rw [← diagLength_transpose, ← not_lt, lt_diagLength_iff_rowLen_pos,
      rowLen_transpose_strictReducedDiagram x.2.1, x.2.2,
      rowLen_eq_zero_iff.mpr (by rw [x.2.2])]
    omega⟩
  invFun y :=
    ⟨addStaircase n y.1, isStrictDiagram_addStaircase n y.1, diagLength_addStaircase n y.1⟩
  left_inv x := Subtype.ext <| YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rw [rowLen_addStaircase, rowLen_eq_staircase_add_strictReducedDiagram_transpose x.2.1 i,
      x.2.2, rowLen_staircaseDiagram]; split_ifs with hi
    · rfl
    · rw [rowLen_transpose_strictReducedDiagram x.2.1, x.2.2,
        rowLen_eq_zero_iff.mpr (by rw [x.2.2]; exact Nat.not_lt.mp hi)]; omega
  right_inv y := Subtype.ext <| by
    suffices (strictReducedDiagram (addStaircase n y.1)).transpose = y.1.transpose by
      simpa using congrArg YoungDiagram.transpose this
    apply YoungDiagram.rowLen_injective; funext i
    rw [rowLen_transpose_strictReducedDiagram (isStrictDiagram_addStaircase n y.1),
      diagLength_addStaircase, rowLen_addStaircase]; split_ifs with hi
    · omega
    · exact (Nat.zero_sub _).trans
        (rowLen_eq_zero_iff.mpr (by rw [diagLength_transpose]; exact y.2.trans (by omega))).symm

@[simp, grind =]
theorem strictOfLenEquivBounded_apply (n : ℕ)
    (x : {π : YoungDiagram // IsStrictDiagram π ∧ diagLength π = n}) :
    (strictOfLenEquivBounded n x).1 = strictReducedDiagram x.1 := by
  rfl

/-- Under `strictOfLenEquivBounded n`, $|\pi| = n(n+1)/2 + |\sigma(\pi)|$. -/
theorem card_eq_tri_add_card_strictReducedDiagram (n : ℕ)
    (x : {π : YoungDiagram // IsStrictDiagram π ∧ diagLength π = n}) :
    x.1.card = n * (n + 1) / 2 + (strictOfLenEquivBounded n x).1.card := by
  have h1 := x.1.card_eq_sum_range_rowLen (N := n) (by rw [← diagLength_def, x.2.2])
  have h2 : (strictReducedDiagram x.1).card =
      ∑ i ∈ Finset.range n, (strictReducedDiagram x.1).transpose.rowLen i := by
    rw [← (strictReducedDiagram x.1).card_transpose]
    exact (strictReducedDiagram x.1).transpose.card_eq_sum_range_rowLen
      (by rw [YoungDiagram.colLen_transpose]; exact (strictOfLenEquivBounded n x).2)
  have h3 := (staircaseDiagram n).card_eq_sum_range_rowLen
    (by rw [← diagLength_def, diagLength_staircaseDiagram])
  rw [h1, strictOfLenEquivBounded_apply, h2, ← card_staircaseDiagram n, h3,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [x.2.2] using rowLen_eq_staircase_add_strictReducedDiagram_transpose x.2.1 i

private lemma staircase_top_row_sum :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, if (j : ℤ) % 2 = 0 then (1 : ℤ) else -1) = ((m % 2 : ℕ) : ℤ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, staircase_top_row_sum m]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hmod : (m : ℤ) % 2 = 0 := by omega
      simp [hmod]; omega
    · have hmod : (m : ℤ) % 2 ≠ 0 := by omega
      simp [hmod]; omega

private lemma singleTwoResidue_zero_staircaseDiagram (n : ℕ) :
    singleTwoResidue 0 (staircaseDiagram n) = (-1 : ℤ) ^ (n + 1) * Int.ceilHalf (n : ℤ) := by
  induction n with
  | zero => rw [diagLength_eq_zero_iff.mp (diagLength_staircaseDiagram 0)]; simp
  | succ m ih =>
    have hstep : singleTwoResidue 0 (staircaseDiagram (m + 1)) =
        (((m + 1) % 2 : ℕ) : ℤ) - singleTwoResidue 0 (staircaseDiagram m) := by
      rw [singleTwoResidue_eq_sum_rows, diagLength_staircaseDiagram, Finset.sum_range_succ',
        rowLen_staircaseDiagram, Nat.sub_zero, singleTwoResidue_eq_sum_rows,
        diagLength_staircaseDiagram]
      have h0 : (∑ j ∈ Finset.range (m + 1),
            if ((j : ℤ) - (0 : ℕ) + 0) % 2 = 0 then (1 : ℤ) else -1) =
          (((m + 1) % 2 : ℕ) : ℤ) := by
        simpa using staircase_top_row_sum (m + 1)
      have hrest : (∑ k ∈ Finset.range m,
            ∑ j ∈ Finset.range ((staircaseDiagram (m + 1)).rowLen (k + 1)),
              if ((j : ℤ) - ((k + 1 : ℕ) : ℤ) + 0) % 2 = 0 then (1 : ℤ) else -1) =
          -∑ k ∈ Finset.range m, ∑ j ∈ Finset.range ((staircaseDiagram m).rowLen k),
            if ((j : ℤ) - (k : ℤ) + 0) % 2 = 0 then (1 : ℤ) else -1 := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [rowLen_staircaseDiagram, rowLen_staircaseDiagram,
          show m + 1 - (k + 1) = m - k by omega, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
      rw [h0, hrest, add_comm, sub_eq_add_neg]
    rw [hstep, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [show (2 * k + 1) % 2 = 1 by omega, show Int.ceilHalf ((2 * k : ℕ) : ℤ) = k by
        simpa [Nat.cast_mul] using Int.ceilHalf_two_mul (k : ℤ),
        show Int.ceilHalf ((2 * k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by
        simpa [Nat.cast_add, Nat.cast_mul] using Int.ceilHalf_two_mul_add_one (k : ℤ),
        Odd.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k + 1, by omega⟩]; ring
    · rw [show (2 * k + 1 + 1) % 2 = 0 by omega,
        show Int.ceilHalf ((2 * k + 1 : ℕ) : ℤ) = k + 1 by
          simpa [Nat.cast_add, Nat.cast_mul] using Int.ceilHalf_two_mul_add_one (k : ℤ),
        show Int.ceilHalf ((2 * k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by
          simpa [show ((2 * k + 1 + 1 : ℕ) : ℤ) = 2 * ((k : ℤ) + 1) by push_cast; ring] using
            Int.ceilHalf_two_mul ((k : ℤ) + 1),
        Even.neg_one_pow ⟨k + 1, by omega⟩, Odd.neg_one_pow ⟨k + 1, by omega⟩]; ring

/-- Under `strictOfLenEquivBounded n`,
$\omega_0(\pi) = (-1)^{n+1} (\lceil n / 2 \rceil - |\sigma(\pi)|_{\mathrm{a}})$. -/
theorem singleTwoResidue_zero_eq_staircase_sub_altSum (n : ℕ)
    (x : {π : YoungDiagram // IsStrictDiagram π ∧ diagLength π = n}) : singleTwoResidue 0 x.1 =
      (-1 : ℤ) ^ (n + 1) * (Int.ceilHalf (n : ℤ) - altSum (strictOfLenEquivBounded n x).1) := by
  set σ := (strictOfLenEquivBounded n x).1; rw [singleTwoResidue_eq_sum_rows, x.2.2]
  have hsplit : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (x.1.rowLen i),
      if ((j : ℤ) - i + 0) % 2 = 0 then (1 : ℤ) else -1) =
      singleTwoResidue 0 (staircaseDiagram n) +
      ∑ i ∈ Finset.range n, ∑ c ∈ Finset.range (σ.transpose.rowLen i), (-1 : ℤ) ^ (n + c) := by
    rw [singleTwoResidue_eq_sum_rows, diagLength_staircaseDiagram, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hrow := rowLen_eq_staircase_add_strictReducedDiagram_transpose x.2.1 i
    rw [x.2.2] at hrow; rw [hrow, rowLen_staircaseDiagram, Finset.sum_range_add]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases Nat.even_or_odd (n + c) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [(Even.neg_one_pow ⟨k, hk⟩)]; split_ifs <;> omega
    · rw [(Odd.neg_one_pow ⟨k, hk⟩)]; split_ifs <;> omega
  have hred :
      (∑ i ∈ Finset.range n, ∑ c ∈ Finset.range (σ.transpose.rowLen i), (-1 : ℤ) ^ (n + c)) =
      (-1 : ℤ) ^ n * altSum σ := by
    have hlenT : diagLength σ.transpose ≤ n :=
      diagLength_transpose σ ▸ (strictOfLenEquivBounded n x).2
    have htrunc :
        (∑ i ∈ Finset.range n, ∑ c ∈ Finset.range (σ.transpose.rowLen i), (-1 : ℤ) ^ (n + c)) =
        ∑ i ∈ Finset.range (diagLength σ.transpose),
          ∑ c ∈ Finset.range (σ.transpose.rowLen i), (-1 : ℤ) ^ (n + c) :=
      (Finset.sum_subset (Finset.range_mono hlenT) fun i _ hi ↦ by
        rw [rowLen_eq_zero_iff.mpr (Nat.not_lt.mp (Finset.mem_range.not.mp hi))]; simp).symm
    rw [htrunc, ← sum_cells_eq_sum_diagLength σ.transpose (fun p ↦ (-1 : ℤ) ^ (n + p.2)),
      show (∑ p ∈ σ.transpose.cells, (-1 : ℤ) ^ (n + p.2)) =
        ∑ q ∈ σ.cells, (-1 : ℤ) ^ (n + q.1) from Finset.sum_nbij' Prod.swap Prod.swap
          (fun p hp ↦ by rw [YoungDiagram.mem_cells] at hp ⊢; exact σ.mem_transpose.mp hp)
          (fun q hq ↦ by
            rw [YoungDiagram.mem_cells] at hq ⊢; exact σ.mem_transpose.mpr (by simpa using hq))
          (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ rfl),
      sum_cells_eq_sum_diagLength σ (fun q ↦ (-1 : ℤ) ^ (n + q.1)), altSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_add]; ring
  rw [hsplit, singleTwoResidue_zero_staircaseDiagram, hred, pow_succ (-1 : ℤ) n]; ring

/-- Benchmark verification on $\pi = (9, 7, 6, 3)$: $\delta(\pi) = (4, 3, 2, 1)$,
$\sigma(\pi) = (4, 4, 3, 3, 1)$, $C_0(\pi) = 12$, $C_1(\pi) = 13$, and $\omega_0(\pi) = -1$. -/
theorem nineSevenSixThree_staircase_and_residue :
    let π := YoungDiagram.ofRowLensFin ![9, 7, 6, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let δ := YoungDiagram.ofRowLensFin ![4, 3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let σ := YoungDiagram.ofRowLensFin ![4, 4, 3, 3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    staircaseDiagram (diagLength π) = δ ∧ strictReducedDiagram π = σ ∧
      singleResidueCount 2 0 0 π = 12 ∧ singleResidueCount 2 0 1 π = 13 ∧
      singleTwoResidue 0 π = -1 := by
  intro π δ σ
  have hlen : diagLength π = 4 := diagLength_ofRowLensFin_of_pos ![9, 7, 6, 3] _ (by decide)
  have hrow : ∀ i : Fin 4, π.rowLen i = ![9, 7, 6, 3] i := YoungDiagram.rowLen_ofRowLensFin _ _
  have hσrow : ∀ i : Fin 5, σ.rowLen i = ![4, 4, 3, 3, 1] i := YoungDiagram.rowLen_ofRowLensFin _ _
  have hstrict : IsStrictDiagram π := isStrictDiagram_ofRowLensFin _ _ (by decide) (by decide)
  have hδ : staircaseDiagram (diagLength π) = δ := by
    rw [hlen]; apply YoungDiagram.rowLen_injective; funext i; rw [rowLen_staircaseDiagram]
    by_cases hi : i < 4
    · rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      exact (by decide : ∀ k : Fin 4, 4 - k.1 = ![4, 3, 2, 1] k) ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]; omega
  have hσ : strictReducedDiagram π = σ := by
    dsimp only [σ]; rw [← (strictReducedDiagram π).transpose_transpose,
      ← fiveFourFourTwo_transpose_and_mod_three_residues.1]
    congr 1; apply YoungDiagram.rowLen_injective; funext i
    rw [rowLen_transpose_strictReducedDiagram hstrict, hlen]
    by_cases hi : i < 4
    · rw [hrow ⟨i, hi⟩, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩]
      exact (by decide : ∀ k : Fin 4, ![9, 7, 6, 3] k - (4 - k.1) = ![5, 4, 4, 2] k) ⟨i, hi⟩
    · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]; omega
  have hcard : π.card = 25 := by rw [YoungDiagram.card_ofRowLensFin]; decide
  have hx := singleTwoResidue_zero_eq_staircase_sub_altSum 4 ⟨π, hstrict, hlen⟩
  rw [strictOfLenEquivBounded_apply, hσ, altSum_def,
    diagLength_ofRowLensFin_of_pos ![4, 4, 3, 3, 1] _ (by decide)] at hx
  have halt : (∑ i ∈ Finset.range 5, (-1 : ℤ) ^ i * (σ.rowLen i : ℤ)) = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]; simp only [hσrow]; decide
  rw [halt] at hx; norm_num [Int.ceilHalf_def] at hx
  have hsum := singleResidueCount_zero_add_one 0 π; have hdef := singleTwoResidue_def 0 π
  rw [hcard] at hsum; rw [hx] at hdef; exact ⟨hδ, hσ, by omega, by omega, hx⟩

/-! ### 2. Bivariate and Fixed-Residue Generating Functions -/

/-- Fixed-residue generating series $\sum_{n=0}^\infty |\Lambda_\omega^{a,m}(n)| q^n$. -/
noncomputable def residueGenFun {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a m : ℕ) (ω : ℤ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, ((lambdaResidueSet a m ω n).card : 𝕜) * q ^ n

/-- Definitional expansion of `residueGenFun`. -/
theorem residueGenFun_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a m : ℕ) (ω : ℤ) (q : 𝕜) :
    residueGenFun a m ω q = ∑' n : ℕ, ((lambdaResidueSet a m ω n).card : 𝕜) * q ^ n := by
  rfl

/-- Bivariate generating series $\sum_{\omega \in \mathbb{Z}} \sum_{n=0}^\infty
|\Lambda_\omega^{a,m}(n)| x^\omega q^n$. -/
noncomputable def bivariateGenFun {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a m : ℕ) (x q : 𝕜) : 𝕜 :=
  ∑' ω : ℤ, residueGenFun a m ω q * x ^ ω

/-- Definitional expansion of `bivariateGenFun`. -/
theorem bivariateGenFun_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a m : ℕ) (x q : 𝕜) :
    bivariateGenFun a m x q = ∑' ω : ℤ, residueGenFun a m ω q * x ^ ω := by
  rfl

private lemma strict_tri_le_card {π : YoungDiagram} (hπ : IsStrictDiagram π) :
    diagLength π * (diagLength π + 1) / 2 ≤ π.card := by
  rw [← card_staircaseDiagram (diagLength π), card_eq_sum_rowLen, card_eq_sum_rowLen,
    diagLength_staircaseDiagram]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [rowLen_staircaseDiagram]; exact strict_rowLen_ge_staircase hπ i (Finset.mem_range.mp hi)

private lemma strict_rowLen_le_of_image_sub {π₁ π₂ : YoungDiagram} (h₁ : IsStrictDiagram π₁)
    (hsub : ((Finset.range (diagLength π₁)).image fun r ↦ π₁.rowLen r - 1) ⊆
      (Finset.range (diagLength π₂)).image fun r ↦ π₂.rowLen r - 1)
    {i : ℕ} (heq : ∀ m < i, π₁.rowLen m = π₂.rowLen m) : π₁.rowLen i ≤ π₂.rowLen i := by
  by_contra! hlt; have hi : i < diagLength π₁ := lt_diagLength_iff_rowLen_pos.mpr (by omega)
  obtain ⟨j, hj, hj_eq⟩ :=
    Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  have hjpos := lt_diagLength_iff_rowLen_pos.mp (Finset.mem_range.mp hj)
  rcases lt_or_ge j i with hji | hij
  · have := heq j hji; have := isStrictDiagram_iff.mp h₁ j (lt_trans hji hi)
    have := π₁.rowLen_anti (j + 1) i hji; omega
  · have := π₂.rowLen_anti i j hij; omega

private lemma summable_sum_lambdaSet_pow (a m : ℕ) {M : ℝ} (hM : 1 ≤ M) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ ∑ pi ∈ lambdaSet a m n, M ^ (∑ s : Fin m, diagLength (pi s)) * q ^ n := by
  have hM0 : 0 ≤ M := by linarith
  refine summable_of_sum_range_le (c := Real.exp (M * (1 - q)⁻¹) ^ m)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun K ↦ ?_
  set DK := (Finset.range K).biUnion fun k ↦ (youngDiagramsOfCard k).filter IsStrictDiagram
  set S : YoungDiagram → Finset ℕ :=
    fun μ ↦ (Finset.range (diagLength μ)).image fun i ↦ μ.rowLen i - 1
  have hDK : ∀ μ ∈ DK, μ.card < K ∧ IsStrictDiagram μ := fun μ hμ ↦ by
    obtain ⟨k, hk, hf⟩ := Finset.mem_biUnion.mp hμ
    exact ⟨(mem_youngDiagramsOfCard.mp (Finset.mem_filter.mp hf).1).trans_lt
      (Finset.mem_range.mp hk), (Finset.mem_filter.mp hf).2⟩
  have hmaps : ∀ μ ∈ DK, S μ ∈ (Finset.range K).powerset := fun μ hμ ↦
    Finset.mem_powerset.mpr <| Finset.image_subset_iff.mpr fun i hi ↦ by
      have hpos := lt_diagLength_iff_rowLen_pos.mp (Finset.mem_range.mp hi)
      have hle := Finset.single_le_sum (f := μ.rowLen) (fun _ _ ↦ Nat.zero_le _) hi
      rw [← card_eq_sum_rowLen] at hle; have := (hDK μ hμ).1; exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn S DK := fun μ₁ h₁ μ₂ h₂ hS ↦ YoungDiagram.rowLen_injective <| funext <| by
    intro i; induction i using Nat.strong_induction_on with | ind i ih =>
    exact le_antisymm (strict_rowLen_le_of_image_sub (hDK μ₁ h₁).2 (le_of_eq hS) ih)
      (strict_rowLen_le_of_image_sub (hDK μ₂ h₂).2 (ge_of_eq hS) fun r hr ↦ (ih r hr).symm)
  have hprodS :
      ∀ μ ∈ DK, (∏ j ∈ S μ, (M * q ^ (j + 1))) = M ^ diagLength μ * q ^ μ.card := fun μ hμ ↦ by
    have hs := (hDK μ hμ).2
    have hinj_r : Set.InjOn (fun i ↦ μ.rowLen i - 1) (Finset.range (diagLength μ)) := by
      intro x hx y hy (hxy : μ.rowLen x - 1 = μ.rowLen y - 1)
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := isStrictDiagram_iff.mp hs x hx; have := μ.rowLen_anti (x + 1) y hlt
        have := lt_diagLength_iff_rowLen_pos.mp hy; omega
      · have := isStrictDiagram_iff.mp hs y hy; have := μ.rowLen_anti (y + 1) x hgt
        have := lt_diagLength_iff_rowLen_pos.mp hx; omega
    rw [Finset.prod_image hinj_r, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, card_eq_sum_rowLen]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ by
      have := lt_diagLength_iff_rowLen_pos.mp (Finset.mem_range.mp hi); omega
  have hDK_le : (∑ μ ∈ DK, M ^ diagLength μ * q ^ μ.card) ≤ Real.exp (M * (1 - q)⁻¹) := by
    calc (∑ μ ∈ DK, M ^ diagLength μ * q ^ μ.card)
        = ∑ T ∈ DK.image S, ∏ j ∈ T, (M * q ^ (j + 1)) := by
          rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun μ hμ ↦ (hprodS μ hμ).symm
      _ ≤ ∑ T ∈ (Finset.range K).powerset, ∏ j ∈ T, (M * q ^ (j + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
      _ = ∏ j ∈ Finset.range K, (1 + M * q ^ (j + 1)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ j ∈ Finset.range K, Real.exp (M * q ^ (j + 1)) := by
          gcongr with j; linarith [Real.add_one_le_exp (M * q ^ (j + 1))]
      _ = Real.exp (M * ∑ j ∈ Finset.range K, q ^ (j + 1)) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (M * (1 - q)⁻¹) := Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by
          have hgeom := geom_sum_eq (ne_of_lt hq1) (K + 1)
          have hle : (∑ j ∈ Finset.range K, q ^ (j + 1)) ≤ ∑ j ∈ Finset.range (K + 1), q ^ j := by
            rw [Finset.sum_range_succ' _ K]; linarith
          have hqK : 0 ≤ q ^ (K + 1) := by positivity
          have hdiv : (q ^ (K + 1) - 1) / (q - 1) ≤ (1 - q)⁻¹ := by
            rw [show (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) by
              field_simp [sub_ne_zero.mpr (ne_of_lt hq1), sub_ne_zero.mpr (ne_of_gt hq1)]
              ring, ← one_div]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          linarith) hM0
  have hdisjL : Set.PairwiseDisjoint (↑(Finset.range K)) (lambdaSet a m) := fun n₁ _ n₂ _ hne ↦
    Finset.disjoint_left.mpr fun pi h₁ h₂ ↦
      hne ((mem_lambdaSet.mp h₁).1.symm.trans (mem_lambdaSet.mp h₂).1)
  have hsub : (Finset.range K).biUnion (lambdaSet a m) ⊆ Fintype.piFinset fun _ : Fin m ↦ DK := by
    intro pi hpi; obtain ⟨n, hn, hpi_n⟩ := Finset.mem_biUnion.mp hpi
    obtain ⟨hc, hs⟩ := mem_lambdaSet.mp hpi_n
    refine Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_biUnion.mpr ⟨(pi s).card, ?_,
      Finset.mem_filter.mpr ⟨mem_youngDiagramsOfCard.mpr rfl,
        (isStrictMultiRestricted_iff.mp hs).1 s⟩⟩
    have hle := Finset.single_le_sum (f := fun j : Fin m ↦ (pi j).card) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ s); rw [← MultiPartition.size_def, hc] at hle
    exact Finset.mem_range.mpr (lt_of_le_of_lt hle (Finset.mem_range.mp hn))
  calc (∑ n ∈ Finset.range K, ∑ pi ∈ lambdaSet a m n, M ^ (∑ s : Fin m, diagLength (pi s)) * q ^ n)
      = ∑ pi ∈ (Finset.range K).biUnion (lambdaSet a m),
          ∏ s : Fin m, (M ^ diagLength (pi s) * q ^ (pi s).card) := by
        rw [Finset.sum_biUnion hdisjL]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl
          fun pi hpi ↦ by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum, ← MultiPartition.size_def, (mem_lambdaSet.mp hpi).1]
    _ ≤ ∑ pi ∈ Fintype.piFinset (fun _ : Fin m ↦ DK),
          ∏ s : Fin m, (M ^ diagLength (pi s) * q ^ (pi s).card) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    _ = (∑ μ ∈ DK, M ^ diagLength μ * q ^ μ.card) ^ m := by
        rw [← Finset.prod_univ_sum (t := fun _ : Fin m ↦ DK)
          (f := fun _ μ ↦ M ^ diagLength μ * q ^ μ.card)]
        simp
    _ ≤ Real.exp (M * (1 - q)⁻¹) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hDK_le m

private lemma one_le_max_norm_inv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x : 𝕜} (hx : x ≠ 0) :
    1 ≤ max ‖x‖ ‖x‖⁻¹ := by
  rcases le_or_gt 1 ‖x‖ with h1 | h1; · exact h1.trans (le_max_left _ _)
  · exact ((one_le_inv₀ (norm_pos_iff.mpr hx)).mpr h1.le).trans (le_max_right _ _)

private lemma norm_zpow_le_max_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x : 𝕜} (hx : x ≠ 0)
    (ω : ℤ) {L : ℕ} (hL : |ω| ≤ L) : ‖x ^ ω‖ ≤ (max ‖x‖ ‖x‖⁻¹) ^ L := by
  have hM1 : 1 ≤ max ‖x‖ ‖x‖⁻¹ := one_le_max_norm_inv hx
  rcases le_or_gt 0 ω with hω | hω
  · lift ω to ℕ using hω
    have hωL : ω ≤ L := Int.ofNat_le.mp (abs_of_nonneg (Int.natCast_nonneg ω) ▸ hL)
    rw [zpow_natCast, norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) ω).trans
      (pow_le_pow_right₀ hM1 hωL)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, ω = -(k : ℤ) := ⟨(-ω).toNat, by omega⟩
    have hkL : k ≤ L := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg k)] at hL; exact Int.ofNat_le.mp hL
    rw [zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ hM1 hkL)

/-- Joint absolute summability of $|\Lambda_\omega^{a,m}(n)| q^n x^\omega$ over
$\mathbb{Z} \times \mathbb{N}$ when $x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem summable_norm_residueGenFun_uncurry {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (a m : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun p : ℤ × ℕ ↦ ‖((lambdaResidueSet a m p.1 p.2).card : 𝕜) * q ^ p.2 * x ^ p.1‖ := by
  set M : ℝ := max ‖x‖ ‖x‖⁻¹; have hM : 1 ≤ M := one_le_max_norm_inv hx
  suffices Summable fun p : ℕ × ℤ ↦
      ‖((lambdaResidueSet a m p.2 p.1).card : 𝕜) * q ^ p.1 * x ^ p.2‖ from
    this.prod_symm
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hfin : ∀ (n : ℕ) (ω : ℤ), ω ∉ Finset.Icc (-(n : ℤ)) n →
      ‖((lambdaResidueSet a m ω n).card : 𝕜) * q ^ n * x ^ ω‖ = 0 := fun n ω hω ↦ by
    rw [lambdaResidueSet_eq_empty_of_notMem_Icc hω]; simp
  refine ⟨fun n ↦ summable_of_ne_finset_zero (hfin n),
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_sum_lambdaSet_pow a m hM (norm_nonneg q) hq)⟩
  have hmaps : ∀ pi ∈ lambdaSet a m n, twoResidue (arikiShift a m) pi ∈ Finset.Icc (-(n : ℤ)) n :=
    fun pi hpi ↦ by simpa [(mem_lambdaSet.mp hpi).1] using twoResidue_mem_Icc (arikiShift a m) pi
  rw [tsum_eq_sum (hfin n), ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun ω _ ↦ ?_; rw [← lambdaResidueSet_def]
  have hnat : ‖((lambdaResidueSet a m ω n).card : 𝕜)‖ ≤ (lambdaResidueSet a m ω n).card :=
    (Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one])
  calc ‖((lambdaResidueSet a m ω n).card : 𝕜) * q ^ n * x ^ ω‖
      ≤ ((lambdaResidueSet a m ω n).card : ℝ) * (‖q‖ ^ n * ‖x ^ ω‖) := by
        rw [norm_mul, norm_mul, norm_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right hnat (by positivity)
    _ = ∑ _pi ∈ lambdaResidueSet a m ω n, ‖x ^ ω‖ * ‖q‖ ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ pi ∈ lambdaResidueSet a m ω n, M ^ (∑ s : Fin m, diagLength (pi s)) * ‖q‖ ^ n :=
        Finset.sum_le_sum fun pi hpi ↦ by
          rw [← (mem_lambdaResidueSet.mp hpi).2]
          refine mul_le_mul_of_nonneg_right (norm_zpow_le_max_pow hx _ ?_) (by positivity)
          rw [twoResidue_eq_sum_singleTwoResidue, Nat.cast_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ abs_singleTwoResidue_le_diagLength _ _)

/-- Fubini swap expressing `bivariateGenFun a m x q` as a power series in $q$ when
$x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem bivariateGenFun_eq_tsum_size {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a m : ℕ) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) : bivariateGenFun a m x q =
      ∑' n : ℕ, (∑ pi ∈ lambdaSet a m n, x ^ twoResidue (arikiShift a m) pi) * q ^ n := by
  set F : ℤ → ℕ → 𝕜 := fun ω n ↦ ((lambdaResidueSet a m ω n).card : 𝕜) * q ^ n * x ^ ω
  have hsum : Summable (Function.uncurry F) :=
    (summable_norm_residueGenFun_uncurry a m hx hq).of_norm
  rw [bivariateGenFun_def]
  simp_rw [show ∀ ω : ℤ, residueGenFun a m ω q * x ^ ω = ∑' n : ℕ, F ω n from
    fun ω ↦ by rw [residueGenFun_def, ← tsum_mul_right]]
  rw [← hsum.tsum_comm]; refine tsum_congr fun n ↦ ?_
  have hmaps : ∀ pi ∈ lambdaSet a m n, twoResidue (arikiShift a m) pi ∈ Finset.Icc (-(n : ℤ)) n :=
    fun pi hpi ↦ by simpa [(mem_lambdaSet.mp hpi).1] using twoResidue_mem_Icc (arikiShift a m) pi
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n) fun ω hω ↦ by
    dsimp only [F]; rw [lambdaResidueSet_eq_empty_of_notMem_Icc hω]; simp,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  dsimp only [F]; rw [← lambdaResidueSet_def, Finset.sum_congr rfl fun pi hpi ↦ by
    rw [(mem_lambdaResidueSet.mp hpi).2], Finset.sum_const, nsmul_eq_mul]; ring

private lemma summable_diagramsBounded_filter {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (M : ℕ) (P : YoungDiagram → Prop) [DecidablePred P] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ (((diagramsBounded M r).filter P).card : 𝕜) * q ^ r :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
    rw [norm_mul, norm_pow]
    have hnat : ‖(((diagramsBounded M r).filter P).card : 𝕜)‖ ≤
        ((diagramsBounded M r).filter P).card :=
      (Nat.norm_cast_le _).trans_eq (by rw [norm_one, mul_one])
    have hle : (((diagramsBounded M r).filter P).card : ℝ) ≤ (r + 1 : ℕ) ^ M := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_diagramsBounded_le M r)
    exact mul_le_mul_of_nonneg_right (hnat.trans hle) (pow_nonneg (norm_nonneg q) r))
    (summable_pow_add_one_mul_geom M (norm_nonneg q) hq)

private lemma tsum_diagramsBounded_altSum_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (M : ℕ) (j : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' r : ℕ, (((diagramsBounded M r).filter fun σ ↦ altSum σ = j).card : 𝕜) * q ^ r) =
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M)⁻¹ * q ^ j.toNat * qBinomInt (q ^ 2) M j := by
  by_cases hj0 : j < 0
  · rw [qBinomInt_of_neg_right _ hj0, mul_zero]; convert tsum_zero with r
    suffices ((diagramsBounded M r).filter fun σ ↦ altSum σ = j) = ∅ by simp [this]
    rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ; have := altSum_nonneg σ
    have := (Finset.mem_filter.mp hσ).2; omega
  · by_cases hjM : (M : ℤ) < j
    · rw [qBinomInt_of_lt _ hjM, mul_zero]; convert tsum_zero with r
      suffices ((diagramsBounded M r).filter fun σ ↦ altSum σ = j) = ∅ by simp [this]
      rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hσ
      have := altSum_le_rowLen_zero σ; have := (mem_diagramsBounded.mp h1).2; omega
    · push Not at hj0 hjM; lift j to ℕ using hj0; have hj_le : j ≤ M := Int.ofNat_le.mp hjM
      set c : ℕ → 𝕜 := fun i ↦
        ∑' r : ℕ, (((diagramsBounded M r).filter fun σ ↦ altSum σ = (i : ℤ)).card : 𝕜) * q ^ r
      set d : ℕ → 𝕜 := fun i ↦
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M)⁻¹ * q ^ i * QAnalogue.qBinom (q ^ 2) M i
      have heval : ∀ y : 𝕜, y ≠ 0 →
          (∑ i ∈ Finset.range (M + 1), c i * y ^ i) = ∑ i ∈ Finset.range (M + 1), d i * y ^ i := by
        intro y hy
        have hLHS : (∑ i ∈ Finset.range (M + 1), c i * y ^ i) = altGenFun M y q := by
          simp only [c, ← tsum_mul_right]
          rw [← Summable.tsum_finsetSum
            fun i _ ↦ (summable_diagramsBounded_filter M _ hq).mul_right (y ^ i), altGenFun_def]
          refine tsum_congr fun r ↦ ?_
          have hmaps : ∀ σ ∈ diagramsBounded M r, (altSum σ).toNat ∈ Finset.range (M + 1) :=
            fun σ hσ ↦ Finset.mem_range.mpr <| by
              have := altSum_le_rowLen_zero σ; have := (mem_diagramsBounded.mp hσ).2; omega
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfilt : ((diagramsBounded M r).filter fun σ ↦ (altSum σ).toNat = i) =
              (diagramsBounded M r).filter fun σ ↦ altSum σ = (i : ℤ) :=
            Finset.filter_congr fun σ _ ↦ by have := altSum_nonneg σ; omega
          rw [hfilt, Finset.sum_congr rfl fun σ hσ ↦
              by rw [(Finset.mem_filter.mp hσ).2, zpow_natCast],
            Finset.sum_const, nsmul_eq_mul]; ring
        rw [hLHS, altGenFun_eval_sum_qBinom M hy hq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [d]; ring
      obtain ⟨x₀, hx₀⟩ := NormedField.exists_one_lt_norm 𝕜
      have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (by linarith)
      set P : Polynomial 𝕜 :=
        ∑ i ∈ Finset.range (M + 1), Polynomial.C (c i - d i) * Polynomial.X ^ i
      have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
        (f := fun s : Fin (M + 2) ↦ x₀ ^ (s.1 + 1))
        (fun a b hab ↦ Fin.ext <| Nat.succ_injective <|
          (pow_right_strictMono₀ hx₀).injective (by simpa [norm_pow] using congrArg norm hab))
        (fun s ↦ by
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
          exact heval _ (pow_ne_zero _ hx₀_ne))
        ((Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_lt (by simp))
      have hcoeff : P.coeff j = 0 := by rw [hP0, Polynomial.coeff_zero]
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
        Nat.lt_succ_of_le hj_le, ↓reduceIte, sub_eq_zero] at hcoeff
      simpa [c, d, qBinomInt_natCast] using hcoeff

private lemma mem_lambdaSet_two {a m : ℕ} (ha : a = 1 ∨ a = 2) {pi : MultiPartition 2} :
    pi ∈ lambdaSet a 2 m ↔ (pi 0).card + (pi 1).card = m ∧ IsStrictDiagram (pi 0) ∧
      IsStrictDiagram (pi 1) ∧ (pi 0).rowLen 0 ≤ diagLength (pi 1) + (2 - a) := by
  rw [mem_lambdaSet, MultiPartition.size_def, Fin.sum_univ_two, isStrictMultiRestricted_iff,
    Fin.forall_fin_two, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h; have h0 := h 0 (by decide)
    rw [show (⟨(0 : Fin 2).1 + 1, (by decide)⟩ : Fin 2) = 1 from rfl, arikiShift_apply,
      arikiShift_apply] at h0
    rcases ha with rfl | rfl <;> norm_num at h0 ⊢ <;> omega
  · intro h i hi; fin_cases i
    · dsimp only at hi ⊢
      rw [show (⟨0 + 1, hi⟩ : Fin 2) = 1 from rfl, arikiShift_apply, arikiShift_apply]
      rcases ha with rfl | rfl <;> norm_num at h ⊢ <;> omega
    · exact absurd hi (by decide)

private lemma card_addStaircase (n : ℕ) {σ : YoungDiagram} (hσ : σ.rowLen 0 ≤ n) :
    (addStaircase n σ).card = n * (n + 1) / 2 + σ.card := by
  have h :=
    card_eq_tri_add_card_strictReducedDiagram n ((strictOfLenEquivBounded n).symm ⟨σ, hσ⟩)
  rw [show ((strictOfLenEquivBounded n).symm ⟨σ, hσ⟩).1 = addStaircase n σ from rfl,
    (strictOfLenEquivBounded n).apply_symm_apply] at h; exact h

private lemma twoResidue_pair_addStaircase {a : ℕ} (ha : a = 1 ∨ a = 2) (n : ℕ)
    {σ : YoungDiagram} (hσ : σ.rowLen 0 ≤ n) (ν : YoungDiagram) :
    twoResidue (arikiShift a 2) ![ν, addStaircase n σ] =
      (-1 : ℤ) ^ (n + a - 1) * (Int.ceilHalf (n : ℤ) - altSum σ) + singleTwoResidue 0 ν := by
  have h1 :=
    singleTwoResidue_zero_eq_staircase_sub_altSum n ((strictOfLenEquivBounded n).symm ⟨σ, hσ⟩)
  rw [show ((strictOfLenEquivBounded n).symm ⟨σ, hσ⟩).1 = addStaircase n σ from rfl,
    (strictOfLenEquivBounded n).apply_symm_apply] at h1; dsimp only at h1
  rw [twoResidue_eq_sum_singleTwoResidue, Fin.sum_univ_two, arikiShift_apply, arikiShift_apply]
  rcases ha with rfl | rfl
  · norm_num [singleTwoResidue_one, h1]; rw [pow_succ (-1 : ℤ) n]; ring
  · norm_num [h1]; ring

private lemma tri_two_mul (n : ℕ) : 2 * n * (2 * n + 1) / 2 = n * (2 * n + 1) := by
  rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)

private lemma tri_two_mul_succ (n : ℕ) :
    (2 * n + 1) * (2 * n + 1 + 1) / 2 = (n + 1) * (2 * n + 1) := by
  rw [show (2 * n + 1) * (2 * n + 1 + 1) = 2 * ((n + 1) * (2 * n + 1)) by ring]
  exact Nat.mul_div_cancel_left _ (by decide)

private lemma zpow_neg_one_pow {K : Type*} [DivisionMonoid K] (x : K) (j : ℕ) :
    (x ^ (-1 : ℤ)) ^ j = x ^ (-(j : ℤ)) := by
  rw [zpow_neg_one, inv_pow, zpow_neg, zpow_natCast]

private lemma norm_zpow_twoResidue_le {𝕜 : Type*} [NontriviallyNormedField 𝕜] {x : 𝕜} (hx : x ≠ 0)
    (a : ℕ) (pi : MultiPartition 2) :
    ‖x ^ twoResidue (arikiShift a 2) pi‖ ≤
      (max ‖x‖ ‖x‖⁻¹) ^ (diagLength (pi 0) + diagLength (pi 1)) :=
  norm_zpow_le_max_pow hx _ <| by
    rw [twoResidue_eq_sum_singleTwoResidue, Fin.sum_univ_two, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_singleTwoResidue_le_diagLength _ _)
      (abs_singleTwoResidue_le_diagLength _ _))

private lemma tsum_lambdaSet_two_weight {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a : ℕ} (ha : a = 1 ∨ a = 2) (W : MultiPartition 2 → 𝕜) {M : ℝ} (hM : 1 ≤ M)
    (hW : ∀ pi, ‖W pi‖ ≤ M ^ (diagLength (pi 0) + diagLength (pi 1))) {q : 𝕜} (hq : ‖q‖ < 1) :
    let term : ℕ → 𝕜 := fun n ↦ ∑' r : ℕ, ∑ σ ∈ diagramsBounded n r,
      ∑ ν ∈ allStrictDiagramsBounded (n + (2 - a)),
        W ![ν, addStaircase n σ] * q ^ (n * (n + 1) / 2 + r + ν.card)
    Summable term ∧ (∑' m : ℕ, (∑ pi ∈ lambdaSet a 2 m, W pi) * q ^ m) = ∑' n : ℕ, term n := by
  intro term
  set φ : MultiPartition 2 → ℕ × ℕ :=
    fun pi ↦ (diagLength (pi 1), (strictReducedDiagram (pi 1)).card)
  set G : ℕ → ℕ × ℕ → 𝕜 :=
    fun m p ↦ (∑ pi ∈ (lambdaSet a 2 m).filter (fun pi ↦ φ pi = p), W pi) * q ^ m
  have hmaps_m : ∀ m : ℕ, ∀ pi ∈ lambdaSet a 2 m,
      φ pi ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) := fun m pi hpi ↦ by
    obtain ⟨hm, _, hs1, _⟩ := (mem_lambdaSet_two ha).mp hpi
    have htri := strict_tri_le_card hs1; have h2 := two_mul_tri_nat (diagLength (pi 1))
    have hc1 := card_eq_tri_add_card_strictReducedDiagram (diagLength (pi 1)) ⟨pi 1, hs1, rfl⟩
    rw [strictOfLenEquivBounded_apply] at hc1
    have hL : diagLength (pi 1) ≤ (pi 1).card := by
      rcases eq_or_ne (diagLength (pi 1)) 0 with h0 | h0; · omega
      · nlinarith [Nat.pos_of_ne_zero h0]
    dsimp only [φ] at hc1 ⊢; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  have hG0 : ∀ (m : ℕ) (p : ℕ × ℕ),
      p ∉ Finset.range (m + 1) ×ˢ Finset.range (m + 1) → G m p = 0 := fun m p hp ↦ by
    suffices (lambdaSet a 2 m).filter (fun pi ↦ φ pi = p) = ∅ by simp [G, this]
    exact Finset.filter_eq_empty_iff.mpr fun pi hpi heq ↦ hp (heq ▸ hmaps_m m pi hpi)
  have hnorm : Summable fun x : ℕ × (ℕ × ℕ) ↦ ‖G x.1 x.2‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun m ↦ summable_of_ne_finset_zero
      (s := Finset.range (m + 1) ×ˢ Finset.range (m + 1)) fun p hp ↦ by simp [hG0 m p hp],
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (summable_sum_lambdaSet_pow a 2 hM (norm_nonneg q) hq)⟩
    rw [tsum_eq_sum fun p hp ↦ by simp [hG0 m p hp],
      ← Finset.sum_fiberwise_of_maps_to (hmaps_m m)]
    refine Finset.sum_le_sum fun p _ ↦ ?_; dsimp only [G]; rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun pi _ ↦ ?_)) (pow_nonneg (norm_nonneg q) m)).trans_eq
      (Finset.sum_mul _ _ _)
    simpa [Fin.sum_univ_two] using hW pi
  have hinner : ∀ (n r : ℕ), (∑' m : ℕ, G m (n, r)) = ∑ σ ∈ diagramsBounded n r,
      ∑ ν ∈ allStrictDiagramsBounded (n + (2 - a)),
        W ![ν, addStaircase n σ] * q ^ (n * (n + 1) / 2 + r + ν.card) := fun n r ↦ by
    set B := n * (n + 1) / 2 + r + (n + 2) * (n + 2 + 1) / 2 + 1
    have hm0 : ∀ m ∉ Finset.range B, G m (n, r) = 0 := fun m hm ↦ by
      suffices (lambdaSet a 2 m).filter (fun pi ↦ φ pi = (n, r)) = ∅ by simp [G, this]
      rw [Finset.filter_eq_empty_iff]; rintro pi hpi hφ
      obtain ⟨hm_eq, hs0, hs1, hrow0⟩ := (mem_lambdaSet_two ha).mp hpi
      obtain ⟨hn, hr⟩ := Prod.mk.inj hφ
      have hc0 := strict_card_le_tri (pi 0) hs0
        (hrow0.trans (by omega : diagLength (pi 1) + (2 - a) ≤ n + 2))
      have hc1 := card_eq_tri_add_card_strictReducedDiagram n ⟨pi 1, hs1, hn⟩
      rw [strictOfLenEquivBounded_apply, hr] at hc1; dsimp only [B] at hc1 hm
      exact hm (Finset.mem_range.mpr (by omega))
    have hqm : ∀ m ∈ Finset.range B, G m (n, r) =
        ∑ pi ∈ (lambdaSet a 2 m).filter (fun pi ↦ φ pi = (n, r)),
          W pi * q ^ ((pi 0).card + (pi 1).card) := fun m _ ↦ by
      dsimp only [G]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun pi hpi ↦ ?_
      rw [((mem_lambdaSet_two ha).mp (Finset.mem_filter.mp hpi).1).1]
    rw [tsum_eq_sum hm0, Finset.sum_congr rfl hqm, ← Finset.sum_biUnion
      (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun pi h₁ h₂ ↦ hne <|
        ((mem_lambdaSet.mp (Finset.mem_filter.mp h₁).1).1.symm.trans
          (mem_lambdaSet.mp (Finset.mem_filter.mp h₂).1).1)), ← Finset.sum_product']
    refine Finset.sum_nbij' (fun pi ↦ (strictReducedDiagram (pi 1), pi 0))
      (fun p ↦ ![p.2, addStaircase n p.1]) ?_ ?_ ?_ ?_ ?_
    · intro pi hpi; obtain ⟨m, _, hpi_f⟩ := Finset.mem_biUnion.mp hpi
      obtain ⟨hpi_l, hφ⟩ := Finset.mem_filter.mp hpi_f
      obtain ⟨_, hs0, hs1, hrow0⟩ := (mem_lambdaSet_two ha).mp hpi_l
      obtain ⟨hn, hr⟩ := Prod.mk.inj hφ
      exact Finset.mem_product.mpr ⟨mem_diagramsBounded.mpr ⟨hr,
        (strictOfLenEquivBounded n ⟨pi 1, hs1, hn⟩).2⟩,
        mem_allStrictDiagramsBounded.mpr ⟨hs0, hn ▸ hrow0⟩⟩
    · rintro ⟨σ, ν⟩ hp; obtain ⟨hσ, hν⟩ := Finset.mem_product.mp hp; dsimp only at hσ hν
      obtain ⟨hσc, hσr⟩ := mem_diagramsBounded.mp hσ
      obtain ⟨hνs, hνr⟩ := mem_allStrictDiagramsBounded.mp hν
      have hcard1 := card_addStaircase n hσr; rw [hσc] at hcard1
      have hνc := strict_card_le_tri ν hνs (hνr.trans (by omega : n + (2 - a) ≤ n + 2))
      refine Finset.mem_biUnion.mpr ⟨ν.card + (addStaircase n σ).card,
        Finset.mem_range.mpr (by dsimp only [B]; omega), Finset.mem_filter.mpr
          ⟨(mem_lambdaSet_two ha).mpr ⟨rfl, hνs, isStrictDiagram_addStaircase n σ,
            by simpa [diagLength_addStaircase] using hνr⟩,
          Prod.ext (diagLength_addStaircase n σ) ?_⟩⟩
      exact (congrArg (fun d : {τ : YoungDiagram // τ.rowLen 0 ≤ n} ↦ d.1.card)
        ((strictOfLenEquivBounded n).apply_symm_apply ⟨σ, hσr⟩)).trans hσc
    · intro pi hpi; obtain ⟨m, _, hpi_f⟩ := Finset.mem_biUnion.mp hpi
      obtain ⟨hpi_l, hφ⟩ := Finset.mem_filter.mp hpi_f
      obtain ⟨_, _, hs1, _⟩ := (mem_lambdaSet_two ha).mp hpi_l
      obtain ⟨hn, _⟩ := Prod.mk.inj hφ; funext s; fin_cases s
      · rfl
      · exact congrArg Subtype.val ((strictOfLenEquivBounded n).symm_apply_apply ⟨pi 1, hs1, hn⟩)
    · rintro ⟨σ, ν⟩ hp; obtain ⟨hσ, _⟩ := Finset.mem_product.mp hp
      exact Prod.ext (congrArg Subtype.val
        ((strictOfLenEquivBounded n).apply_symm_apply ⟨σ, (mem_diagramsBounded.mp hσ).2⟩)) rfl
    · intro pi hpi; obtain ⟨m, _, hpi_f⟩ := Finset.mem_biUnion.mp hpi
      obtain ⟨hpi_l, hφ⟩ := Finset.mem_filter.mp hpi_f
      obtain ⟨_, _, hs1, _⟩ := (mem_lambdaSet_two ha).mp hpi_l
      obtain ⟨hn, hr⟩ := Prod.mk.inj hφ
      have hpi_eq : ![pi 0, addStaircase n (strictReducedDiagram (pi 1))] = pi := by
        funext s; fin_cases s
        · rfl
        · exact congrArg Subtype.val ((strictOfLenEquivBounded n).symm_apply_apply ⟨pi 1, hs1, hn⟩)
      have hc1 := card_eq_tri_add_card_strictReducedDiagram n ⟨pi 1, hs1, hn⟩
      rw [strictOfLenEquivBounded_apply, hr] at hc1; dsimp only at hc1 ⊢
      rw [hpi_eq, hc1, add_comm]
  obtain ⟨hp_m, hp_sum⟩ := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hnorm.prod_symm
  have hp_abs : Summable fun p : ℕ × ℕ ↦ ‖∑' m : ℕ, G m p‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ norm_tsum_le_tsum_norm (hp_m p))
      hp_sum
  obtain ⟨hr_abs, hn_sum⟩ := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hp_abs
  refine ⟨Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    dsimp only [term]; simp_rw [← hinner]; exact norm_tsum_le_tsum_norm (hr_abs n)) hn_sum, ?_⟩
  simp_rw [show ∀ m : ℕ, (∑ pi ∈ lambdaSet a 2 m, W pi) * q ^ m = ∑' p : ℕ × ℕ, G m p from
    fun m ↦ by rw [tsum_eq_sum (hG0 m), ← Finset.sum_mul,
      ← Finset.sum_fiberwise_of_maps_to (hmaps_m m)]]
  rw [← hnorm.of_norm.tsum_comm, hp_abs.of_norm.tsum_prod]
  exact tsum_congr fun n ↦ tsum_congr fun r ↦ hinner n r

/-- Staircase decomposition of `bivariateGenFun 2 2 x q` for $x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem bivariateGenFun_two_two_decomp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q =
      ∑' n : ℕ, ∑' r : ℕ, ∑ σ ∈ diagramsBounded n r, ∑ ν ∈ allStrictDiagramsBounded n,
        x ^ ((-1 : ℤ) ^ (n + 1) * (Int.ceilHalf (n : ℤ) - altSum σ) + singleTwoResidue 0 ν) *
          q ^ (n * (n + 1) / 2 + r + ν.card) := by
  rw [bivariateGenFun_eq_tsum_size 2 2 hx hq, (tsum_lambdaSet_two_weight (Or.inr rfl)
    (fun pi ↦ x ^ twoResidue (arikiShift 2 2) pi) (one_le_max_norm_inv hx)
    (norm_zpow_twoResidue_le hx 2) hq).2]
  refine tsum_congr fun n ↦ tsum_congr fun r ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Nat.sub_self, add_zero]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [twoResidue_pair_addStaircase (Or.inr rfl) n (mem_diagramsBounded.mp hσ).2 ν,
    show n + 2 - 1 = n + 1 by omega]

private lemma berkovichGenFun_eq_sum_Icc_half {K : Type*} [Field K] (N : ℕ) {v : ℕ} (hv : v ≤ 1)
    (x q : K) :
    berkovichGenFun (2 * N + v) x q = ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + v),
      x ^ k * q ^ (2 * k ^ 2 - k).toNat * qBinomInt (q ^ 2) (2 * (N : ℤ) + v) ((N : ℤ) + k) := by
  rw [berkovichGenFun_def, ← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) ((N : ℤ) + v))
    (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦ by
      rw [berkovich_poly_eval N hv k q, Finset.mem_Icc, not_and_or] at *; rcases hk with hk | hk
      · rw [qBinomInt_of_neg_right _ (by omega)]; simp
      · rw [qBinomInt_of_lt _ (by omega)]; simp]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [berkovich_poly_eval N hv k q]; ring

private lemma inner_bivariate_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a : ℕ} (ha : a = 1 ∨ a = 2) (L Nb : ℕ) {vb : ℕ} (hvb : vb ≤ 1)
    (hL : L + (2 - a) = 2 * Nb + vb) (sgn c : ℤ) (hsgn : (-1 : ℤ) ^ (L + a - 1) = sgn)
    (hc : Int.ceilHalf (L : ℤ) = c) {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    (∑' r : ℕ, ∑ σ ∈ diagramsBounded L r, ∑ ν ∈ allStrictDiagramsBounded (L + (2 - a)),
        x ^ twoResidue (arikiShift a 2) ![ν, addStaircase L σ] *
          q ^ (L * (L + 1) / 2 + r + ν.card)) =
      x ^ (sgn * c) * q ^ (L * (L + 1) / 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) L *
        (∑ j ∈ Finset.range (L + 1), (x ^ (-sgn)) ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) L j) *
        (∑ k ∈ Finset.Icc (-(Nb : ℤ)) ((Nb : ℤ) + vb),
          x ^ k * q ^ (2 * k ^ 2 - k).toNat *
            qBinomInt (q ^ 2) (2 * (Nb : ℤ) + vb) ((Nb : ℤ) + k)) := by
  have hy : x ^ (-sgn) ≠ 0 := zpow_ne_zero _ hx
  have hrew : ∀ r : ℕ, (∑ σ ∈ diagramsBounded L r,
      ∑ ν ∈ allStrictDiagramsBounded (L + (2 - a)),
        x ^ twoResidue (arikiShift a 2) ![ν, addStaircase L σ] *
          q ^ (L * (L + 1) / 2 + r + ν.card)) =
      (x ^ (sgn * c) * q ^ (L * (L + 1) / 2)) *
        (∑ σ ∈ diagramsBounded L r, (x ^ (-sgn)) ^ (altSum σ) * q ^ r) *
        berkovichGenFun (2 * Nb + vb) x q := fun r ↦ by
    rw [hL, berkovichGenFun_eq_sum_allStrictDiagramsBounded]
    have hrow : ∀ σ ∈ diagramsBounded L r,
        (∑ ν ∈ allStrictDiagramsBounded (2 * Nb + vb),
          x ^ twoResidue (arikiShift a 2) ![ν, addStaircase L σ] *
            q ^ (L * (L + 1) / 2 + r + ν.card)) =
        ((x ^ (sgn * c) * q ^ (L * (L + 1) / 2)) * ((x ^ (-sgn)) ^ (altSum σ) * q ^ r)) *
          ∑ ν ∈ allStrictDiagramsBounded (2 * Nb + vb),
            x ^ singleTwoResidue 0 ν * q ^ ν.card := fun σ hσ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [twoResidue_pair_addStaircase ha L (mem_diagramsBounded.mp hσ).2 ν, hsgn, hc, ← zpow_mul,
        show sgn * (c - altSum σ) + singleTwoResidue 0 ν =
          sgn * c + (-sgn) * altSum σ + singleTwoResidue 0 ν by ring,
        zpow_add₀ hx, zpow_add₀ hx, pow_add, pow_add]; ring
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hrew, tsum_mul_right, tsum_mul_left, ← altGenFun_def, altGenFun_eval_sum_qBinom L hy hq,
    berkovichGenFun_eq_sum_Icc_half Nb hvb x q, div_eq_mul_inv]; ring

/-- Closed-form triple-sum identity for `bivariateGenFun 2 2 x q` when $x \ne 0$ and
$\lVert q \rVert < 1$. -/
theorem bivariateGenFun_two_two_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 2 2 x q =
      (∑' n : ℕ, x ^ (-(n : ℤ)) * q ^ (n * (2 * n + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
          (∑ j ∈ Finset.range (2 * n + 1), x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) (2 * n) j) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) n, x ^ k * q ^ (2 * k ^ 2 - k).toNat *
            qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k))) +
        ∑' n : ℕ, x ^ ((n : ℤ) + 1) * q ^ ((n + 1) * (2 * n + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
          (∑ j ∈ Finset.range (2 * n + 2),
            x ^ (-(j : ℤ)) * q ^ j * QAnalogue.qBinom (q ^ 2) (2 * n + 1) j) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), x ^ k * q ^ (2 * k ^ 2 - k).toNat *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) := by
  obtain ⟨hterm, htsum⟩ := tsum_lambdaSet_two_weight (Or.inr rfl)
    (fun pi ↦ x ^ twoResidue (arikiShift 2 2) pi) (one_le_max_norm_inv hx)
    (norm_zpow_twoResidue_le hx 2) hq
  rw [bivariateGenFun_eq_tsum_size 2 2 hx hq, htsum, ← tsum_even_add_odd
    (hterm.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0)))
    (hterm.comp_injective fun a b h ↦ by omega)]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [inner_bivariate_eval (Or.inr rfl) (2 * n) n (Nat.zero_le 1) (by omega) (-1) (n : ℤ)
      (by rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]; exact Odd.neg_one_pow ⟨n, rfl⟩)
      (by simpa [Nat.cast_mul] using Int.ceilHalf_two_mul (n : ℤ)) hx hq,
      tri_two_mul, neg_one_mul, Nat.cast_zero, add_zero,
      show 2 * (n : ℤ) + (0 : ℤ) = 2 * (n : ℤ) by ring]
    simp_rw [neg_neg, zpow_one]
  · refine tsum_congr fun n ↦ ?_
    rw [inner_bivariate_eval (Or.inr rfl) (2 * n + 1) n le_rfl (by omega) 1 ((n : ℤ) + 1)
      (by rw [show 2 * n + 1 + 2 - 1 = 2 * (n + 1) by omega]
          exact Even.neg_one_pow (even_two_mul (n + 1)))
      (by simpa [Nat.cast_add, Nat.cast_mul] using Int.ceilHalf_two_mul_add_one (n : ℤ)) hx hq,
      tri_two_mul_succ, one_mul, Nat.cast_one]
    simp_rw [zpow_neg_one_pow]

private lemma inner_residue_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {a : ℕ} (ha : a = 1 ∨ a = 2) (L Nb : ℕ) {vb : ℕ} (hvb : vb ≤ 1)
    (hL : L + (2 - a) = 2 * Nb + vb) (sgn c : ℤ) (hsgn : (-1 : ℤ) ^ (L + a - 1) = sgn)
    (hc : Int.ceilHalf (L : ℤ) = c) (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' r : ℕ, ∑ σ ∈ diagramsBounded L r, ∑ ν ∈ allStrictDiagramsBounded (L + (2 - a)),
        (if twoResidue (arikiShift a 2) ![ν, addStaircase L σ] = ω then (1 : 𝕜) else 0) *
          q ^ (L * (L + 1) / 2 + r + ν.card)) =
      ∑' k : ℤ, q ^ (L * (L + 1) / 2 + (c + sgn * (k - ω)).toNat + (2 * k ^ 2 - k).toNat) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) L * qBinomInt (q ^ 2) L (c + sgn * (k - ω)) *
        qBinomInt (q ^ 2) (2 * (Nb : ℤ) + vb) ((Nb : ℤ) + k) := by
  have hsgn_or : sgn = 1 ∨ sgn = -1 := by
    rcases Nat.even_or_odd (L + a - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact Or.inl (hsgn.symm.trans (Even.neg_one_pow ⟨m, hm⟩))
    · exact Or.inr (hsgn.symm.trans (Odd.neg_one_pow ⟨m, hm⟩))
  have hcomm : ∀ r : ℕ, (∑ σ ∈ diagramsBounded L r, ∑ ν ∈ allStrictDiagramsBounded (L + (2 - a)),
      (if twoResidue (arikiShift a 2) ![ν, addStaircase L σ] = ω then (1 : 𝕜) else 0) *
        q ^ (L * (L + 1) / 2 + r + ν.card)) =
      ∑ ν ∈ allStrictDiagramsBounded (2 * Nb + vb), q ^ (L * (L + 1) / 2 + ν.card) *
        ((((diagramsBounded L r).filter fun σ ↦
          altSum σ = c + sgn * (singleTwoResidue 0 ν - ω)).card : 𝕜) * q ^ r) := fun r ↦ by
    rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hσ_congr : ∀ σ ∈ diagramsBounded L r,
        (if twoResidue (arikiShift a 2) ![ν, addStaircase L σ] = ω then (1 : 𝕜) else 0) *
          q ^ (L * (L + 1) / 2 + r + ν.card) =
        if altSum σ = c + sgn * (singleTwoResidue 0 ν - ω) then
          q ^ (L * (L + 1) / 2 + ν.card) * q ^ r else 0 := fun σ hσ ↦ by
      rw [twoResidue_pair_addStaircase ha L (mem_diagramsBounded.mp hσ).2 ν, hsgn, hc]
      have heqv : sgn * (c - altSum σ) + singleTwoResidue 0 ν = ω ↔
          altSum σ = c + sgn * (singleTwoResidue 0 ν - ω) := by
        rcases hsgn_or with rfl | rfl <;> omega
      by_cases h1 : sgn * (c - altSum σ) + singleTwoResidue 0 ν = ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (heqv.mp h1)), one_mul, ← pow_add]; congr 1; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false (mt heqv.mpr h1)), zero_mul]
    rw [Finset.sum_congr rfl hσ_congr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  simp_rw [hcomm]
  rw [Summable.tsum_finsetSum fun ν _ ↦ (summable_diagramsBounded_filter L _ hq).mul_left _]
  simp_rw [tsum_mul_left, tsum_diagramsBounded_altSum_eq L _ hq]
  set I := Finset.Icc (-(2 * (Nb : ℤ) + vb)) (2 * (Nb : ℤ) + vb)
  have hmaps : ∀ ν ∈ allStrictDiagramsBounded (2 * Nb + vb), singleTwoResidue 0 ν ∈ I :=
    fun ν hν ↦ by
      obtain ⟨hs, hr⟩ := mem_allStrictDiagramsBounded.mp hν
      have habs := abs_le.mp (abs_singleTwoResidue_le_diagLength 0 ν)
      have hL' := (strict_diagLength_le_rowLen_zero ν hs).trans hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, tsum_eq_sum (s := I) fun k hk ↦ by
    rw [Finset.mem_Icc, not_and_or] at hk; rcases hk with hk | hk
    · rw [qBinomInt_of_neg_right _ (by omega : (Nb : ℤ) + k < 0)]; simp
    · rw [qBinomInt_of_lt _ (by omega : 2 * (Nb : ℤ) + vb < (Nb : ℤ) + k)]; simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull : (∑ ν ∈ (allStrictDiagramsBounded (2 * Nb + vb)).filter
        (fun ν ↦ singleTwoResidue 0 ν = k),
      q ^ (L * (L + 1) / 2 + ν.card) * ((TauCeti.qPochhammer (q ^ 2) (q ^ 2) L)⁻¹ *
        q ^ (c + sgn * (singleTwoResidue 0 ν - ω)).toNat *
        qBinomInt (q ^ 2) L (c + sgn * (singleTwoResidue 0 ν - ω)))) =
      q ^ (L * (L + 1) / 2) * ((TauCeti.qPochhammer (q ^ 2) (q ^ 2) L)⁻¹ *
        q ^ (c + sgn * (k - ω)).toNat * qBinomInt (q ^ 2) L (c + sgn * (k - ω))) *
      berkovichPoly (2 * Nb + vb) k q := by
    rw [berkovichPoly_eq_sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [(Finset.mem_filter.mp hν).2, pow_add]; ring
  rw [hpull, berkovich_poly_eval Nb hvb k q, div_eq_mul_inv, pow_add, pow_add]; ring

private lemma residue_two_two_odd_term {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' r : ℕ, ∑ σ ∈ diagramsBounded (2 * n + 1) r,
        ∑ ν ∈ allStrictDiagramsBounded (2 * n + 1 + (2 - 2)),
          (if twoResidue (arikiShift 2 2) ![ν, addStaircase (2 * n + 1) σ] = ω then
              (1 : 𝕜) else 0) *
            q ^ ((2 * n + 1) * (2 * n + 1 + 1) / 2 + r + ν.card)) =
      ∑' k : ℤ, q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) - k + ω) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k) := by
  rw [inner_residue_eval (Or.inr rfl) (2 * n + 1) n (vb := 1) le_rfl (by omega) 1 ((n : ℤ) + 1)
    (by rw [show 2 * n + 1 + 2 - 1 = 2 * (n + 1) by omega]
        exact Even.neg_one_pow (even_two_mul (n + 1)))
    (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact Int.ceilHalf_two_mul_add_one _) ω hq]
  refine tsum_congr fun k ↦ ?_
  have hj : (n : ℤ) + 1 + (1 : ℤ) * (k - ω) = (n : ℤ) + 1 + k - ω := by ring
  rw [tri_two_mul_succ, hj, show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; ring,
    Nat.cast_one, ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ) + 1) ((n : ℤ) + 1 + k - ω),
    show 2 * (n : ℤ) + 1 - ((n : ℤ) + 1 + k - ω) = (n : ℤ) - k + ω by ring]
  by_cases hnn : 0 ≤ (n : ℤ) + 1 + k - ω
  · have hk0 := two_mul_sq_sub_nonneg k
    have hZ : (((n + 1) * (2 * n + 1) : ℕ) : ℤ) + ((n : ℤ) + 1 + k - ω) + (2 * k ^ 2 - k) =
        2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω := by push_cast; ring
    have hexp : (n + 1) * (2 * n + 1) + ((n : ℤ) + 1 + k - ω).toNat + Int.toNat (2 * k ^ 2 - k) =
        Int.toNat (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω) := by omega
    rw [hexp]
  · rw [qBinomInt_of_lt _ (by omega : 2 * (n : ℤ) + 1 < (n : ℤ) - k + ω)]
    simp only [mul_zero, zero_mul]

/-- Closed-form double-sum identity for `residueGenFun 2 2 ω q` when $\lVert q \rVert < 1$. -/
theorem residueGenFun_two_two_eq_g2omega {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 2 2 ω q =
      (∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2 - k) + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
            qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) - k + ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k)) +
        ∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2) - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) - k + ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k) := by
  set W : MultiPartition 2 → 𝕜 := fun pi ↦ if twoResidue (arikiShift 2 2) pi = ω then 1 else 0
  obtain ⟨hterm, htsum⟩ := tsum_lambdaSet_two_weight (Or.inr rfl) W le_rfl
    (fun pi ↦ by dsimp [W]; split_ifs <;> simp) hq
  have hLHS : residueGenFun 2 2 ω q = ∑' m : ℕ, (∑ pi ∈ lambdaSet 2 2 m, W pi) * q ^ m := by
    rw [residueGenFun_def]; exact tsum_congr fun m ↦ by simp [W, lambdaResidueSet_def]
  rw [hLHS, htsum, ← tsum_even_add_odd
    (hterm.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0)))
    (hterm.comp_injective fun a b h ↦ by omega)]
  dsimp only [W]; congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [inner_residue_eval (Or.inr rfl) (2 * n) n (vb := 0) (Nat.zero_le 1) (by omega) (-1) (n : ℤ)
      (by rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]; exact Odd.neg_one_pow ⟨n, rfl⟩)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact Int.ceilHalf_two_mul (n : ℤ)) ω hq]
    refine tsum_congr fun k ↦ ?_
    have hj : (n : ℤ) + (-1 : ℤ) * (k - ω) = (n : ℤ) - k + ω := by ring
    rw [tri_two_mul, hj, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring,
      Nat.cast_zero, add_zero]
    by_cases hnn : 0 ≤ (n : ℤ) - k + ω
    · have hk0 := two_mul_sq_sub_nonneg k
      have hZ : ((n * (2 * n + 1) : ℕ) : ℤ) + ((n : ℤ) - k + ω) + (2 * k ^ 2 - k) =
          2 * ((n : ℤ) ^ 2 + n + k ^ 2 - k) + ω := by push_cast; ring
      have hexp : n * (2 * n + 1) + ((n : ℤ) - k + ω).toNat + Int.toNat (2 * k ^ 2 - k) =
          Int.toNat (2 * ((n : ℤ) ^ 2 + n + k ^ 2 - k) + ω) := by omega
      rw [hexp]
    · rw [qBinomInt_of_neg_right _ (not_le.mp hnn)]; simp only [mul_zero, zero_mul]
  · exact tsum_congr (residue_two_two_odd_term ω hq)

/-- Staircase decomposition of `bivariateGenFun 1 2 x q` for $x \ne 0$ and $\lVert q \rVert < 1$. -/
theorem bivariateGenFun_one_two_decomp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q =
      ∑' n : ℕ, ∑' r : ℕ, ∑ σ ∈ diagramsBounded n r, ∑ ν ∈ allStrictDiagramsBounded (n + 1),
        x ^ ((-1 : ℤ) ^ n * (Int.ceilHalf (n : ℤ) - altSum σ) + singleTwoResidue 0 ν) *
          q ^ (n * (n + 1) / 2 + r + ν.card) := by
  rw [bivariateGenFun_eq_tsum_size 1 2 hx hq, (tsum_lambdaSet_two_weight (Or.inl rfl)
    (fun pi ↦ x ^ twoResidue (arikiShift 1 2) pi) (one_le_max_norm_inv hx)
    (norm_zpow_twoResidue_le hx 1) hq).2]
  refine tsum_congr fun n ↦ tsum_congr fun r ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [twoResidue_pair_addStaircase (Or.inl rfl) n (mem_diagramsBounded.mp hσ).2 ν,
      Nat.add_sub_cancel]

/-- Closed-form triple-sum identity for `bivariateGenFun 1 2 x q` when $x \ne 0$ and
$\lVert q \rVert < 1$. -/
theorem bivariateGenFun_one_two_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {x q : 𝕜} (hx : x ≠ 0) (hq : ‖q‖ < 1) :
    bivariateGenFun 1 2 x q =
      (∑' n : ℕ, x ^ (n : ℤ) * q ^ (n * (2 * n + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
          (∑ j ∈ Finset.range (2 * n + 1),
            x ^ (-(j : ℤ)) * q ^ j * QAnalogue.qBinom (q ^ 2) (2 * n) j) *
          (∑ k ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), x ^ k * q ^ (2 * k ^ 2 - k).toNat *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k))) +
        ∑' n : ℕ, x ^ (-((n : ℤ) + 1)) * q ^ ((n + 1) * (2 * n + 1)) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
          (∑ j ∈ Finset.range (2 * n + 2),
            x ^ j * q ^ j * QAnalogue.qBinom (q ^ 2) (2 * n + 1) j) *
          (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), x ^ k * q ^ (2 * k ^ 2 - k).toNat *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k)) := by
  obtain ⟨hterm, htsum⟩ := tsum_lambdaSet_two_weight (Or.inl rfl)
    (fun pi ↦ x ^ twoResidue (arikiShift 1 2) pi) (one_le_max_norm_inv hx)
    (norm_zpow_twoResidue_le hx 1) hq
  rw [bivariateGenFun_eq_tsum_size 1 2 hx hq, htsum, ← tsum_even_add_odd
    (hterm.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0)))
    (hterm.comp_injective fun a b h ↦ by omega)]
  congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [inner_bivariate_eval (Or.inl rfl) (2 * n) n le_rfl (by omega) 1 (n : ℤ)
      (by rw [Nat.add_sub_cancel]; exact Even.neg_one_pow (even_two_mul n))
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact Int.ceilHalf_two_mul (n : ℤ)) hx hq,
      tri_two_mul, one_mul, Nat.cast_one]
    simp_rw [zpow_neg_one_pow]
  · refine tsum_congr fun n ↦ ?_
    rw [inner_bivariate_eval (Or.inl rfl) (2 * n + 1) (n + 1) (Nat.zero_le 1) (by omega)
      (-1) ((n : ℤ) + 1)
      (by rw [Nat.add_sub_cancel]; exact Odd.neg_one_pow ⟨n, rfl⟩)
      (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          exact Int.ceilHalf_two_mul_add_one (n : ℤ)) hx hq,
      tri_two_mul_succ, neg_one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      show 2 * n + 1 + 1 = 2 * n + 2 by ring,
      show 2 * ((n : ℤ) + 1) + 0 = 2 * (n : ℤ) + 2 by ring,
      show Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1) = Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) by
        congr 1; ring]
    simp_rw [neg_neg, zpow_one]

private lemma residue_one_two_odd_term {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' r : ℕ, ∑ σ ∈ diagramsBounded (2 * n + 1) r,
        ∑ ν ∈ allStrictDiagramsBounded (2 * n + 1 + (2 - 1)),
          (if twoResidue (arikiShift 1 2) ![ν, addStaircase (2 * n + 1) σ] = ω then
              (1 : 𝕜) else 0) *
            q ^ ((2 * n + 1) * (2 * n + 1 + 1) / 2 + r + ν.card)) =
      ∑' k : ℤ, q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) + ω).toNat /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k - ω) *
          qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k) := by
  rw [inner_residue_eval (Or.inl rfl) (2 * n + 1) (n + 1) (vb := 0) (Nat.zero_le 1) (by omega)
    (-1) ((n : ℤ) + 1) (by rw [Nat.add_sub_cancel]; exact Odd.neg_one_pow ⟨n, rfl⟩)
    (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact Int.ceilHalf_two_mul_add_one _) ω hq]
  refine tsum_congr fun k ↦ ?_
  have hj : (n : ℤ) + 1 + (-1 : ℤ) * (k - ω) = (n : ℤ) + 1 - k + ω := by ring
  rw [tri_two_mul_succ, hj, show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; ring,
    Nat.cast_zero, add_zero, show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
    ← qBinomInt_sub (q ^ 2) (by omega : 0 ≤ 2 * (n : ℤ) + 1) ((n : ℤ) + 1 - k + ω),
    show 2 * (n : ℤ) + 1 - ((n : ℤ) + 1 - k + ω) = (n : ℤ) + k - ω by ring]
  by_cases hnn : 0 ≤ (n : ℤ) + 1 - k + ω
  · have hk0 := two_mul_sq_sub_nonneg k
    have hZ : (((n + 1) * (2 * n + 1) : ℕ) : ℤ) + ((n : ℤ) + 1 - k + ω) + (2 * k ^ 2 - k) =
        2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) + ω := by push_cast; ring
    have hexp : (n + 1) * (2 * n + 1) + ((n : ℤ) + 1 - k + ω).toNat + Int.toNat (2 * k ^ 2 - k) =
        Int.toNat (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) + ω) := by omega
    rw [hexp]
  · rw [qBinomInt_of_lt _ (by omega : 2 * (n : ℤ) + 1 < (n : ℤ) + k - ω)]
    simp only [mul_zero, zero_mul]

/-- Repaired closed-form double-sum identity for `residueGenFun 1 2 ω q` when $\lVert q \rVert < 1$,
with $-\omega$ in the first $q$-exponent and $+\omega$ in the second $q$-exponent. -/
theorem residueGenFun_one_two_eq_g1omega {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (ω : ℤ) {q : 𝕜} (hq : ‖q‖ < 1) :
    residueGenFun 1 2 ω q =
      (∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2) - ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
            qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k - ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) +
        ∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) + ω).toNat /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k - ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k) := by
  set W : MultiPartition 2 → 𝕜 := fun pi ↦ if twoResidue (arikiShift 1 2) pi = ω then 1 else 0
  obtain ⟨hterm, htsum⟩ := tsum_lambdaSet_two_weight (Or.inl rfl) W le_rfl
    (fun pi ↦ by dsimp [W]; split_ifs <;> simp) hq
  have hLHS : residueGenFun 1 2 ω q = ∑' m : ℕ, (∑ pi ∈ lambdaSet 1 2 m, W pi) * q ^ m := by
    rw [residueGenFun_def]; exact tsum_congr fun m ↦ by simp [W, lambdaResidueSet_def]
  rw [hLHS, htsum, ← tsum_even_add_odd
    (hterm.comp_injective (mul_right_injective₀ (by decide : 2 ≠ 0)))
    (hterm.comp_injective fun a b h ↦ by omega)]
  dsimp only [W]; congr 1
  · refine tsum_congr fun n ↦ ?_
    rw [inner_residue_eval (Or.inl rfl) (2 * n) n (vb := 1) le_rfl (by omega) 1 (n : ℤ)
      (by rw [Nat.add_sub_cancel]; exact Even.neg_one_pow (even_two_mul n))
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact Int.ceilHalf_two_mul (n : ℤ)) ω hq]
    refine tsum_congr fun k ↦ ?_
    have hj : (n : ℤ) + (1 : ℤ) * (k - ω) = (n : ℤ) + k - ω := by ring
    rw [tri_two_mul, hj, show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring, Nat.cast_one]
    by_cases hnn : 0 ≤ (n : ℤ) + k - ω
    · have hk0 := two_mul_sq_sub_nonneg k
      have hZ : ((n * (2 * n + 1) : ℕ) : ℤ) + ((n : ℤ) + k - ω) + (2 * k ^ 2 - k) =
          2 * ((n : ℤ) ^ 2 + n + k ^ 2) - ω := by push_cast; ring
      have hexp : n * (2 * n + 1) + ((n : ℤ) + k - ω).toNat + Int.toNat (2 * k ^ 2 - k) =
          Int.toNat (2 * ((n : ℤ) ^ 2 + n + k ^ 2) - ω) := by omega
      rw [hexp]
    · rw [qBinomInt_of_neg_right _ (not_le.mp hnn)]; simp only [mul_zero, zero_mul]
  · exact tsum_congr (residue_one_two_odd_term ω hq)

private lemma qPochhammer_sixteenth_bounds (r : ℕ) :
    (14 / 15 : ℝ) ≤ TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) r ∧
      TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) r ≤ 1 := by
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, (1 / 16 : ℝ) ^ (i + 1)) ≤ 1 / 15 := fun k ↦ by
    have hg := geom_sum_eq (show (1 / 16 : ℝ) ≠ 1 by norm_num) k
    have hpos : 0 ≤ (1 / 16 : ℝ) ^ k := by positivity
    have hsum : (∑ i ∈ Finset.range k, (1 / 16 : ℝ) ^ (i + 1)) =
        (1 / 16 : ℝ) * ∑ i ∈ Finset.range k, (1 / 16 : ℝ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
    rw [hsum, hg, show (1 / 16 : ℝ) * (((1 / 16 : ℝ) ^ k - 1) / (1 / 16 - 1)) =
      (1 - (1 / 16 : ℝ) ^ k) / 15 by ring]; linarith
  suffices 1 - (∑ i ∈ Finset.range r, (1 / 16 : ℝ) ^ (i + 1)) ≤
      TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) r ∧
      TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) r ≤ 1 from ⟨by linarith [hgeom r], this.2⟩
  induction r with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, Finset.sum_range_succ, ← pow_succ']
    have hpow0 : 0 ≤ (1 / 16 : ℝ) ^ (m + 1) := by positivity
    have hpow1 : (1 / 16 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hS0 : 0 ≤ ∑ i ∈ Finset.range m, (1 / 16 : ℝ) ^ (i + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hP0 : 0 ≤ TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) m := by linarith [hgeom m]
    constructor <;> nlinarith

private lemma qBinomInt_sixteenth_bounds {M : ℤ} (hM : 0 ≤ M) (m : ℤ) :
    0 ≤ qBinomInt (1 / 16 : ℝ) M m ∧ qBinomInt (1 / 16 : ℝ) M m ≤ (15 / 14 : ℝ) ^ 2 := by
  lift M to ℕ using hM
  by_cases hm0 : m < 0
  · rw [qBinomInt_of_neg_right _ hm0]; exact ⟨le_rfl, by norm_num⟩
  · by_cases hmM : (M : ℤ) < m
    · rw [qBinomInt_of_lt _ hmM]; exact ⟨le_rfl, by norm_num⟩
    · push Not at hm0 hmM; lift m to ℕ using hm0; have hm_le : m ≤ M := Int.ofNat_le.mp hmM
      rw [qBinomInt_natCast, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one
        (by norm_num : ‖(1 / 16 : ℝ)‖ < 1) hm_le]
      obtain ⟨h1, h2⟩ := qPochhammer_sixteenth_bounds M
      obtain ⟨h3, _⟩ := qPochhammer_sixteenth_bounds m
      obtain ⟨h5, _⟩ := qPochhammer_sixteenth_bounds (M - m)
      exact ⟨div_nonneg (by linarith) (by positivity), (div_le_div₀ (by linarith) h2 (by positivity)
        (mul_le_mul h3 h5 (by linarith) (by linarith))).trans (by norm_num)⟩

/-- Concrete counterexample on $\mathbb{R}$ at $\omega = -1$ and $q = 1 / 4$ showing that the
literal printed $q$-exponents $+\omega$ (first sum) and $-\omega$ (second sum) in `\eqref{g1omega}`
disagree with `residueGenFun 1 2 (-1) (1 / 4 : ℝ)`. -/
theorem g1omega_literal_exponent_false :
    let ω : ℤ := -1
    let q : ℝ := 1 / 4
    residueGenFun 1 2 ω q ≠
      (∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2) + ω) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
            qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k - ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) +
        ∑' n : ℕ, ∑' k : ℤ,
          q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) - ω) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k - ω) *
            qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k) := by
  intro ω q hEq
  have hLHS : (1 / 4 : ℝ) ≤ residueGenFun 1 2 ω q := by
    have hsum : Summable fun m : ℕ ↦ ((lambdaResidueSet 1 2 ω m).card : ℝ) * q ^ m := by
      have h1 := (summable_norm_residueGenFun_uncurry 1 2 (x := (1 : ℝ)) one_ne_zero
        (by dsimp [q]; norm_num : ‖q‖ < 1)).of_norm
      have hinj : Function.Injective (Prod.mk ω : ℕ → ℤ × ℕ) := fun _ _ h ↦ congrArg Prod.snd h
      exact (h1.comp_injective hinj).congr fun m ↦ by simp
    have hmem : (![⊥, staircaseDiagram 1] : MultiPartition 2) ∈ lambdaResidueSet 1 2 ω 1 := by
      rw [mem_lambdaResidueSet, mem_lambdaSet_two (Or.inl rfl)]
      refine ⟨⟨by simp [card_eq_sum_rowLen], isStrictDiagram_bot, isStrictDiagram_ofRowLensFin _ _
        (by decide) (by decide), by simp [YoungDiagram.rowLen_bot]⟩, ?_⟩
      rw [twoResidue_eq_sum_singleTwoResidue, Fin.sum_univ_two, arikiShift_apply, arikiShift_apply]
      norm_num [singleTwoResidue_one, singleTwoResidue_zero_staircaseDiagram, Int.ceilHalf_def, ω]
    have hcard : (1 : ℝ) ≤ (lambdaResidueSet 1 2 ω 1).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    calc (1 / 4 : ℝ) ≤ ((lambdaResidueSet 1 2 ω 1).card : ℝ) * q ^ 1 := by dsimp [q]; linarith
      _ ≤ residueGenFun 1 2 ω q :=
          (residueGenFun_def 1 2 ω q).symm ▸ hsum.le_tsum 1 fun m _ ↦ by dsimp [q]; positivity
  have hterm_le : ∀ (r : ℕ) {M₁ M₂ : ℤ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂) (m₁ m₂ e : ℤ) (E : ℕ),
      (E : ℤ) ≤ e → 0 ≤ q ^ e / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
          qBinomInt (q ^ 2) M₁ m₁ * qBinomInt (q ^ 2) M₂ m₂ ∧
        q ^ e / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
          qBinomInt (q ^ 2) M₁ m₁ * qBinomInt (q ^ 2) M₂ m₂ ≤ 2 * (1 / 4 : ℝ) ^ E := by
    intro r M₁ M₂ hM₁ hM₂ m₁ m₂ e E hE
    rw [show q ^ 2 = (1 / 16 : ℝ) by dsimp [q]; norm_num]
    obtain ⟨hp1, _⟩ := qPochhammer_sixteenth_bounds r
    obtain ⟨hb10, hb1⟩ := qBinomInt_sixteenth_bounds hM₁ m₁
    obtain ⟨hb20, hb2⟩ := qBinomInt_sixteenth_bounds hM₂ m₂
    have hqe0 : 0 ≤ q ^ e := by dsimp [q]; positivity
    have hqe : q ^ e ≤ (1 / 4 : ℝ) ^ E := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right_of_le_one₀ (by dsimp [q]; norm_num) (by dsimp [q]; norm_num) hE
    have hd : q ^ e / TauCeti.qPochhammer (1 / 16 : ℝ) (1 / 16) r ≤ (1 / 4 : ℝ) ^ E / (14 / 15) :=
      div_le_div₀ (by positivity) hqe (by norm_num) hp1
    have h1 := mul_le_mul (mul_le_mul hd hb1 hb10 (by positivity)) hb2 hb20 (by positivity)
    exact ⟨by positivity, h1.trans (by
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ E := by positivity
      ring_nf; linarith)⟩
  have hIcc_bound : ∀ (m r : ℕ) {M₁ M₂ : ℤ} (_ : 0 ≤ M₁) (_ : 0 ≤ M₂) (a b : ℤ)
      (_ : b = a + 2 * (m : ℤ) + 1) (m₁ m₂ e : ℤ → ℤ),
      (∀ k ∈ Finset.Icc a b, ((4 * m + 3 : ℕ) : ℤ) ≤ e k) →
      0 ≤ (∑ k ∈ Finset.Icc a b, q ^ (e k) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
            qBinomInt (q ^ 2) M₁ (m₁ k) * qBinomInt (q ^ 2) M₂ (m₂ k)) ∧
        (∑ k ∈ Finset.Icc a b, q ^ (e k) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
            qBinomInt (q ^ 2) M₁ (m₁ k) * qBinomInt (q ^ 2) M₂ (m₂ k)) ≤
          (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ m := by
    intro m r M₁ M₂ hM₁ hM₂ a b hb m₁ m₂ e he; subst hb
    refine ⟨Finset.sum_nonneg fun k hk ↦ (hterm_le r hM₁ hM₂ _ _ _ _ (he k hk)).1,
      (Finset.sum_le_sum fun k hk ↦ (hterm_le r hM₁ hM₂ _ _ _ _ (he k hk)).2).trans ?_⟩
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((a + 2 * (m : ℤ) + 1 + 1 - a).toNat : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
      rw [show ((a + 2 * (m : ℤ) + 1 + 1 - a).toNat : ℕ) = 2 * (m + 1) by omega]
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := m))
    calc (((a + 2 * (m : ℤ) + 1 + 1 - a).toNat : ℕ) : ℝ) * (2 * (1 / 4 : ℝ) ^ (4 * m + 3))
        ≤ (2 * (2 : ℝ) ^ m) * (2 * (1 / 4 : ℝ) ^ (4 * m + 3)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / 16 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ) ^ 4) ^ m := by rw [pow_add, pow_mul, mul_pow]; ring
      _ = (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ m := by norm_num
  have hS1_each : ∀ n : ℕ, 0 ≤ (∑' k : ℤ, q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2) + ω) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
        qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k - ω) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) ∧
      (∑' k : ℤ, q ^ (2 * ((n : ℤ) ^ 2 + n + k ^ 2) + ω) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n) *
        qBinomInt (q ^ 2) (2 * (n : ℤ)) ((n : ℤ) + k - ω) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k)) ≤
        if n = 0 then 0 else (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ (n - 1) := by
    intro n; rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)) fun k hk ↦ by
      dsimp only [ω] at *; rw [Finset.mem_Icc, not_and_or] at hk; rcases hk with hk | hk
      · rw [qBinomInt_of_neg_right _ (by omega : (n : ℤ) + k < 0)]; simp
      · rw [qBinomInt_of_lt _ (by omega : 2 * (n : ℤ) < (n : ℤ) + k - -1)]; simp]
    rcases n with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hIcc_bound m (2 * (m + 1)) (by positivity) (by positivity) _ _ (by push_cast; ring)
        _ _ _ fun k _ ↦ by dsimp [ω]; nlinarith [sq_nonneg k]
  have hS2_each : ∀ n : ℕ, 0 ≤ (∑' k : ℤ, q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) - ω) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k - ω) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k)) ∧
      (∑' k : ℤ, q ^ (2 * (((n : ℤ) + 1) ^ 2 + k ^ 2 - k) - ω) /
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (2 * n + 1) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 1) ((n : ℤ) + k - ω) *
        qBinomInt (q ^ 2) (2 * (n : ℤ) + 2) ((n : ℤ) + 1 + k)) ≤
        (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ n := by
    intro n; rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ) - 1) n) fun k hk ↦ by
      dsimp only [ω] at *; rw [Finset.mem_Icc, not_and_or] at hk; rcases hk with hk | hk
      · rw [qBinomInt_of_neg_right _ (by omega : (n : ℤ) + 1 + k < 0)]; simp
      · rw [qBinomInt_of_lt _ (by omega : 2 * (n : ℤ) + 1 < (n : ℤ) + k - -1)]; simp]
    exact hIcc_bound n (2 * n + 1) (by positivity) (by positivity) _ _ (by ring) _ _ _ fun k _ ↦ by
      have hk2 : 0 ≤ k ^ 2 - k := by
        rcases le_or_gt k 0 with h | h; · nlinarith
        have : 1 ≤ k := by omega
        nlinarith
      dsimp [ω]; nlinarith
  have hg : Summable fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg_val : (∑' n : ℕ, (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ n) = 8 / 127 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hg1 :
      Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]; simpa using hg
  have hg1_val :
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else (1 / 16 : ℝ) * (1 / 128 : ℝ) ^ (n - 1)) = 8 / 127 := by
    rw [← hg1.sum_add_tsum_nat_add 1]; simpa using hg_val
  have hS1_sum := Summable.of_nonneg_of_le (fun n ↦ (hS1_each n).1) (fun n ↦ (hS1_each n).2) hg1
  have hS2_sum := Summable.of_nonneg_of_le (fun n ↦ (hS2_each n).1) (fun n ↦ (hS2_each n).2) hg
  have hS1_le : _ ≤ (8 / 127 : ℝ) :=
    (hS1_sum.tsum_le_tsum (fun n ↦ (hS1_each n).2) hg1).trans_eq hg1_val
  have hS2_le : _ ≤ (8 / 127 : ℝ) :=
    (hS2_sum.tsum_le_tsum (fun n ↦ (hS2_each n).2) hg).trans_eq hg_val
  linarith

end Papers.arxiv_2209_07713
