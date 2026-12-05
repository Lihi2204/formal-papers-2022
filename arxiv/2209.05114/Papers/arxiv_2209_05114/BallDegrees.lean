module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QRook
public import PaperLib.Combinatorics.Enumerative.HaglundRank
public import PaperLib.InformationTheory.Coding.FerrersRank

/-!
# Haglund Degree Duality, Ball Polynomial Degrees, and Non-Vanishing of $q$-Rook Polynomials

This module formalizes the extended trailing degree of $q$-rook polynomials, the boundary
counterexamples and sharp repairs for Haglund rank and ball polynomial degree identities, the
matrix-rank and rook non-emptiness characterizations of $\kappa(\mathcal{F}, r) \ge 1$, and
projective-line divisibility of Ferrers rank balls from Gruica and Ravagnani's paper on the rook
theory of the Etzion–Silberstein conjecture (`arXiv:2209.05114`):

1. **Extended trailing degree and the $5 \times 5$ rook benchmark (`trailingDegBot`,
   `natTrailingDegree_qRookPoly_exampleFiveBoard_three`, `exampleFiveBoard_three_qRook_summary`)**:
   `WithBot ℕ`-valued trailing degree sending `0 ↦ ⊥` (`-∞`) and verification on
   `exampleFiveBoard = [1, 3, 3, 4, 5]` at `r = 3`.
2. **Degree–trailing-degree duality, strict trailing-degree monotonicity, and ball degrees
   (`board113`, `not_natDegree_haglundRankPoly_add_eq_board113`,
   `degree_haglundRankPoly_add_trailingDegBot_qRookPoly`, `natTrailingDegree_qRookPoly_lt_pred`,
   `natTrailingDegree_qRookPoly_lt_of_lt`, `not_natDegree_haglundBallPoly_add_eq_board113`,
   `degree_haglundBallPoly_eq_degree_haglundRankPoly`,
   `natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly`, `leadingCoeff_haglundBallPoly_eq`,
   `leadingCoeff_haglundBallPoly_pos_of_ne_zero`,
   `natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly`)**: counterexamples to the
   unguarded degree identities on the proper $3 \times 3$ diagram `[1, 1, 3]` at `r = 3`, strict
   decrease of `natTrailingDegree (qRookPoly B ·)` when `qRookPoly B r ≠ 0`, and sharp repaired
   rank/ball degree and leading-coefficient identities.
3. **Characterization of $\kappa(\mathcal{F}, r) \ge 1$
   (`one_le_etzionSilbersteinBound_iff_nonempty_nonAttackingRooks`,
   `exists_rank_ge_iff_one_le_etzionSilbersteinBound`,
   `qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound`,
   `one_le_etzionSilbersteinBound_iff_qRookPoly_ne_zero`,
   `qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound`)**: equivalence for `1 ≤ r` between
   `1 ≤ B.etzionSilbersteinBound r`, non-emptiness of `nonAttackingRooks B r`, non-vanishing of
   `qRookPoly B r`, and existence of a supported matrix of rank `≥ r`.
4. **Ferrers rank balls and divisibility by $q - 1$ (`ferrersBall`,
   `eval_haglundBallPoly_eq_card_ferrersBall`, `card_lines_in_ferrersBall_mul_sub_one`,
   `sub_one_dvd_eval_haglundBallPoly_sub_one`)**: projective-line partition of nonzero matrices in
   `ferrersBall F B r` yielding `(|F| - 1) ∣ B_{|F|}(\mathcal{F}, r) - 1`.

## Main declarations

- `Papers.«arxiv-2209.05114».trailingDegBot`
- `Papers.«arxiv-2209.05114».isProper_exampleFiveBoard`
- `Papers.«arxiv-2209.05114».card_cells_exampleFiveBoard`
- `Papers.«arxiv-2209.05114».natTrailingDegree_qRookPoly_exampleFiveBoard_three`
- `Papers.«arxiv-2209.05114».exampleFiveBoard_three_qRook_summary`
- `Papers.«arxiv-2209.05114».board113`
- `Papers.«arxiv-2209.05114».not_natDegree_haglundRankPoly_add_eq_board113`
- `Papers.«arxiv-2209.05114».degree_haglundRankPoly_add_trailingDegBot_qRookPoly`
- `Papers.«arxiv-2209.05114».natTrailingDegree_qRookPoly_lt_of_lt`
- `Papers.«arxiv-2209.05114».natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly`
- `Papers.«arxiv-2209.05114».natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly`
- `Papers.«arxiv-2209.05114».not_natDegree_haglundBallPoly_add_eq_board113`
- `Papers.«arxiv-2209.05114».one_le_etzionSilbersteinBound_iff_qRookPoly_ne_zero`
- `Papers.«arxiv-2209.05114».ferrersBall`
- `Papers.«arxiv-2209.05114».sub_one_dvd_eval_haglundBallPoly_sub_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.05114`):

- Trailing degree (`main.tex:645–654`) & Example (`main.tex:659–697`, `\label{F-F13335}`):
  `trailingDegBot`, `natTrailingDegree_qRookPoly_exampleFiveBoard_three`,
  `exampleFiveBoard_three_qRook_summary`.
- `\label{degHag}` (`main.tex:711–716`): `board113`,
  `not_natDegree_haglundRankPoly_add_eq_board113`,
  `degree_haglundRankPoly_add_trailingDegBot_qRookPoly`,
  `degree_haglundRankPoly_add_trailingDegBot_eq_iff`.
- `\label{prop:exist_r}` (`main.tex:726–735`):
  `one_le_etzionSilbersteinBound_iff_nonempty_nonAttackingRooks`,
  `exists_rank_ge_iff_one_le_etzionSilbersteinBound`,
  `qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound`,
  `one_le_etzionSilbersteinBound_iff_qRookPoly_ne_zero`,
  `qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound`.
- `\label{def:ball}` (`main.tex:1161–1172`) & `\label{degrees}` (`main.tex:1177–1188`):
  `ferrersBall`, `eval_haglundBallPoly_eq_card_ferrersBall`,
  `not_natDegree_haglundBallPoly_add_eq_board113`, `natTrailingDegree_qRookPoly_lt_pred`,
  `natTrailingDegree_qRookPoly_lt_of_lt`, `degree_haglundBallPoly_eq_degree_haglundRankPoly`,
  `natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly`, `leadingCoeff_haglundBallPoly_eq`,
  `leadingCoeff_haglundBallPoly_pos_of_ne_zero`,
  `natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly`,
  `card_lines_in_ferrersBall_mul_sub_one`, `sub_one_dvd_eval_haglundBallPoly_sub_one`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric
open scoped Matrix Polynomial

/-! ### Extended trailing degree, the $5 \times 5$ rook benchmark, and `[1, 1, 3]` boundary -/

/-- The `WithBot ℕ`-valued **trailing degree** of `p : ℤ[X]`, sending `0 ↦ ⊥` (`-∞`) and nonzero
polynomials to `(p.natTrailingDegree : WithBot ℕ)`. -/
noncomputable def trailingDegBot (p : ℤ[X]) : WithBot ℕ :=
  if p = 0 then ⊥ else (p.natTrailingDegree : WithBot ℕ)

/-- Definitional unfolding of `trailingDegBot`. -/
theorem trailingDegBot_def (p : ℤ[X]) :
    trailingDegBot p = if p = 0 then ⊥ else (p.natTrailingDegree : WithBot ℕ) := by rfl

@[simp, grind =]
theorem trailingDegBot_zero : trailingDegBot 0 = ⊥ := by simp [trailingDegBot_def]

/-- On any nonzero polynomial `p : ℤ[X]`, `trailingDegBot p` coerces `p.natTrailingDegree`. -/
theorem trailingDegBot_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    trailingDegBot p = (p.natTrailingDegree : WithBot ℕ) := by simp [trailingDegBot_def, hp]

@[simp, grind =]
theorem trailingDegBot_eq_bot_iff {p : ℤ[X]} : trailingDegBot p = ⊥ ↔ p = 0 := by
  rw [trailingDegBot_def]; split_ifs with hp <;> simp [hp]

/-- Properness of the $5 \times 5$ Ferrers diagram `exampleFiveBoard = [1, 3, 3, 4, 5]`. -/
theorem isProper_exampleFiveBoard : exampleFiveBoard.IsProper := by decide

/-- Scoped properness instance for `exampleFiveBoard = [1, 3, 3, 4, 5]`. -/
scoped instance instIsProperExampleFiveBoard : exampleFiveBoard.IsProper :=
  isProper_exampleFiveBoard

/-- The $5 \times 5$ Ferrers diagram `exampleFiveBoard = [1, 3, 3, 4, 5]` has `16` cells. -/
theorem card_cells_exampleFiveBoard : exampleFiveBoard.cells.card = 16 := by decide

/-- The third $q$-rook polynomial of `exampleFiveBoard = [1, 3, 3, 4, 5]` is nonzero. -/
theorem qRookPoly_exampleFiveBoard_three_ne_zero : qRookPoly exampleFiveBoard 3 ≠ 0 := by
  intro h0
  have hc3 : (qRookPoly exampleFiveBoard 3).coeff 3 = 6 := by
    rw [qRookPoly_example_five_three]; simp
  rw [h0, Polynomial.coeff_zero] at hc3; omega

/-- On `exampleFiveBoard = [1, 3, 3, 4, 5]`, `qRookPoly exampleFiveBoard 3` has trailing degree
`3`. -/
theorem natTrailingDegree_qRookPoly_exampleFiveBoard_three :
    (qRookPoly exampleFiveBoard 3).natTrailingDegree = 3 := by
  have hc3 : (qRookPoly exampleFiveBoard 3).coeff 3 ≠ 0 := by
    rw [qRookPoly_example_five_three]; simp
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc3)
  refine Polynomial.le_natTrailingDegree qRookPoly_exampleFiveBoard_three_ne_zero fun m hm ↦ ?_
  rcases m with _ | _ | _ | m
  · rw [qRookPoly_example_five_three]; simp
  · rw [qRookPoly_example_five_three]; simp
  · rw [qRookPoly_example_five_three]; simp
  · omega

/-- In `WithBot ℕ`, `trailingDegBot (qRookPoly exampleFiveBoard 3) = 3`. -/
theorem trailingDegBot_qRookPoly_exampleFiveBoard_three :
    trailingDegBot (qRookPoly exampleFiveBoard 3) = (3 : WithBot ℕ) := by
  rw [trailingDegBot_of_ne_zero qRookPoly_exampleFiveBoard_three_ne_zero,
    natTrailingDegree_qRookPoly_exampleFiveBoard_three]; rfl

/-- Combined verification on `exampleFiveBoard = [1, 3, 3, 4, 5]` at `r = 3`: the 0-indexed
placement `{(1, 3), (2, 1), (3, 4)}` belongs to `nonAttackingRooks exampleFiveBoard 3` with
`rookInv = 5`, while `qRookPoly exampleFiveBoard 3` has trailing degree `3`. -/
theorem exampleFiveBoard_three_qRook_summary :
    ({(1, 3), (2, 1), (3, 4)} : Finset (Fin 5 × Fin 5)) ∈ nonAttackingRooks exampleFiveBoard 3 ∧
      rookInv exampleFiveBoard {(1, 3), (2, 1), (3, 4)} = 5 ∧
      (qRookPoly exampleFiveBoard 3).natTrailingDegree = 3 ∧
      trailingDegBot (qRookPoly exampleFiveBoard 3) = (3 : WithBot ℕ) :=
  ⟨rookInv_example_five_three.1, rookInv_example_five_three.2,
    natTrailingDegree_qRookPoly_exampleFiveBoard_three,
    trailingDegBot_qRookPoly_exampleFiveBoard_three⟩

/-- `haglundRankPoly B r` is nonzero if and only if `qRookPoly B r` is nonzero. -/
theorem haglundRankPoly_ne_zero_iff_qRookPoly_ne_zero {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    haglundRankPoly B r ≠ 0 ↔ qRookPoly B r ≠ 0 := by
  rw [ne_eq, haglundRankPoly_eq_zero_iff, ← Finset.not_nonempty_iff_eq_empty, not_not,
    qRookPoly_ne_zero_iff]

/-- **Repaired Haglund Degree–Trailing-Degree Duality (`WithBot ℕ` form)**: whenever
`qRookPoly B r ≠ 0`, `(haglundRankPoly B r).degree + trailingDegBot (qRookPoly B r) = |B|`. -/
theorem degree_haglundRankPoly_add_trailingDegBot_qRookPoly {n m : ℕ} (B : FerrersBoard n m)
    (r : ℕ) (h : qRookPoly B r ≠ 0) :
    (haglundRankPoly B r).degree + trailingDegBot (qRookPoly B r) = (B.cells.card : WithBot ℕ) := by
  have hh := (haglundRankPoly_ne_zero_iff_qRookPoly_ne_zero B r).mpr h
  rw [Polynomial.degree_eq_natDegree hh, trailingDegBot_of_ne_zero h]
  exact_mod_cast natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly B r h

/-- Sharpness characterization of `WithBot ℕ` degree–trailing-degree duality:
`(haglundRankPoly B r).degree + trailingDegBot (qRookPoly B r) = |B|` holds iff
`qRookPoly B r ≠ 0`. -/
theorem degree_haglundRankPoly_add_trailingDegBot_eq_iff {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (haglundRankPoly B r).degree + trailingDegBot (qRookPoly B r) = (B.cells.card : WithBot ℕ) ↔
      qRookPoly B r ≠ 0 := by
  refine ⟨fun heq h0 ↦ ?_, degree_haglundRankPoly_add_trailingDegBot_qRookPoly B r⟩
  have hh0 : haglundRankPoly B r = 0 := by
    by_contra hh; exact ((haglundRankPoly_ne_zero_iff_qRookPoly_ne_zero B r).mp hh) h0
  rw [hh0, h0, Polynomial.degree_zero, trailingDegBot_zero] at heq
  exact WithBot.bot_ne_coe heq

/-- The proper $3 \times 3$ Ferrers diagram `[1, 1, 3]` witnessing failure of the unguarded rank
and ball polynomial degree identities at `r = 3`. -/
def board113 : FerrersBoard 3 3 := FerrersBoard.ofColHeights ![1, 1, 3] (by decide) (by decide)

/-- Definitional unfolding of `board113`. -/
theorem board113_def : board113 = FerrersBoard.ofColHeights ![1, 1, 3] (by decide) (by decide) := by
  rfl

/-- `board113 = [1, 1, 3]` is a proper $3 \times 3$ Ferrers diagram. -/
instance instIsProperBoard113 : board113.IsProper := by decide

/-- `board113 = [1, 1, 3]` contains `5` cells. -/
theorem card_cells_board113 : board113.cells.card = 5 := by decide

/-- `board113 = [1, 1, 3]` admits no non-attacking $3$-rook placements, since columns `0` and `1`
both contain only row `0`. -/
theorem nonAttackingRooks_board113_three : nonAttackingRooks board113 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC
  have hsnd : C.image Prod.snd = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hna.card_image_snd, hcard])
  obtain ⟨p₀, hp₀, hp₀c⟩ := Finset.mem_image.mp (hsnd ▸ Finset.mem_univ (0 : Fin 3))
  obtain ⟨p₁, hp₁, hp₁c⟩ := Finset.mem_image.mp (hsnd ▸ Finset.mem_univ (1 : Fin 3))
  have hc0 : board113.colHeight 0 = 1 := by simp [board113_def]
  have hc1 : board113.colHeight 1 = 1 := by simp [board113_def]
  have hr0 : p₀.1 = 0 := by
    have hlt := FerrersBoard.mem_iff_lt_colHeight.mp (FerrersBoard.mem_cells.mp (hsub hp₀))
    rw [hp₀c, hc0] at hlt; exact Fin.ext (by omega)
  have hr1 : p₁.1 = 0 := by
    have hlt := FerrersBoard.mem_iff_lt_colHeight.mp (FerrersBoard.mem_cells.mp (hsub hp₁))
    rw [hp₁c, hc1] at hlt; exact Fin.ext (by omega)
  have hne : p₀ ≠ p₁ := fun heq ↦ by
    have hcol : (0 : Fin 3) = 1 := hp₀c.symm.trans ((congrArg Prod.snd heq).trans hp₁c)
    exact absurd (congrArg Fin.val hcol) (by decide)
  exact (hna p₀ hp₀ p₁ hp₁ hne).1 (hr0.trans hr1.symm)

/-- On `board113 = [1, 1, 3]`, `qRookPoly board113 3 = 0`. -/
theorem qRookPoly_board113_three : qRookPoly board113 3 = 0 :=
  qRookPoly_eq_zero_of_eq_empty nonAttackingRooks_board113_three

/-- On `board113 = [1, 1, 3]`, `haglundRankPoly board113 3 = 0`. -/
theorem haglundRankPoly_board113_three : haglundRankPoly board113 3 = 0 :=
  haglundRankPoly_eq_zero_of_eq_empty nonAttackingRooks_board113_three

/-- Boundary counterexample to unguarded Haglund degree duality: on `board113 = [1, 1, 3]` at
`r = 3` (`1 ≤ 3 ≤ min 3 3`), both the `WithBot ℕ` and `ℕ`-valued degree–trailing-degree sums fail
against `board113.cells.card = 5`. -/
theorem not_natDegree_haglundRankPoly_add_eq_board113 :
    board113.IsProper ∧ 1 ≤ 3 ∧ 3 ≤ min 3 3 ∧
      (haglundRankPoly board113 3).degree + trailingDegBot (qRookPoly board113 3) ≠
        (board113.cells.card : WithBot ℕ) ∧
      (haglundRankPoly board113 3).natDegree + (qRookPoly board113 3).natTrailingDegree ≠
        board113.cells.card := by
  refine ⟨inferInstance, by decide, by decide, ?_, ?_⟩
  · rw [haglundRankPoly_board113_three, qRookPoly_board113_three, card_cells_board113,
      Polynomial.degree_zero, trailingDegBot_zero]
    exact WithBot.bot_ne_coe
  · rw [haglundRankPoly_board113_three, qRookPoly_board113_three, card_cells_board113,
      Polynomial.natDegree_zero, Polynomial.natTrailingDegree_zero]
    decide

/-! ### Strict trailing-degree monotonicity and Haglund ball polynomial degrees -/

private theorem coeff_geom_sum_nonneg (d k : ℕ) :
    0 ≤ (∑ i ∈ Finset.range d, (Polynomial.X : ℤ[X]) ^ i).coeff k := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

private theorem geom_sum_ne_zero_and_natTrailingDegree {d : ℕ} (hd : 1 ≤ d) :
    (∑ i ∈ Finset.range d, (Polynomial.X : ℤ[X]) ^ i) ≠ 0 ∧
      (∑ i ∈ Finset.range d, (Polynomial.X : ℤ[X]) ^ i).natTrailingDegree = 0 := by
  have hc0 : (∑ i ∈ Finset.range d, (Polynomial.X : ℤ[X]) ^ i).coeff 0 = 1 := by
    rcases d with _ | d'
    · omega
    rw [Finset.sum_range_succ', Polynomial.coeff_add, pow_zero, AddMonoidAlgebra.coeff_one_zero,
      Polynomial.finsetSum_coeff]
    have hrest : ∑ x ∈ Finset.range d', ((Polynomial.X : ℤ[X]) ^ (x + 1)).coeff 0 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [Polynomial.coeff_X_pow]; simp
    rw [hrest, zero_add]
  have hne : (∑ i ∈ Finset.range d, (Polynomial.X : ℤ[X]) ^ i) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hc0; omega
  refine ⟨hne, Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero ?_)⟩
  rw [hc0]; exact one_ne_zero

private theorem coeff_mul_nonneg {P Q : ℤ[X]} (hP : ∀ k, 0 ≤ P.coeff k)
    (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) : 0 ≤ (P * Q).coeff k := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hP x.1) (hQ x.2)

private theorem natTrailingDegree_add_le_right_of_nonneg {P Q : ℤ[X]}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) (hQ0 : Q ≠ 0) :
    P + Q ≠ 0 ∧ (P + Q).natTrailingDegree ≤ Q.natTrailingDegree := by
  set t := Q.natTrailingDegree
  have hQt_pos : 0 < Q.coeff t :=
    lt_of_le_of_ne (hQ t) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ0).symm
  have hPQt_pos : 0 < (P + Q).coeff t := by
    rw [Polynomial.coeff_add]; exact add_pos_of_nonneg_of_pos (hP t) hQt_pos
  exact ⟨fun h0 ↦ by rw [h0, Polynomial.coeff_zero] at hPQt_pos; exact lt_irrefl 0 hPQt_pos,
    Polynomial.natTrailingDegree_le_of_ne_zero hPQt_pos.ne'⟩

/-- **Strict Trailing-Degree Decrease of `qRookPoly` (Step Form)**: for any Ferrers board `B`,
integer `1 ≤ r`, and `qRookPoly B r ≠ 0`, `qRookPoly B (r - 1)` is nonzero and
`(qRookPoly B r).natTrailingDegree < (qRookPoly B (r - 1)).natTrailingDegree`. -/
theorem natTrailingDegree_qRookPoly_lt_pred {n m r : ℕ} (B : FerrersBoard n m) (hr : 1 ≤ r)
    (h : qRookPoly B r ≠ 0) :
    qRookPoly B (r - 1) ≠ 0 ∧
      (qRookPoly B r).natTrailingDegree < (qRookPoly B (r - 1)).natTrailingDegree := by
  rcases r with _ | r'
  · omega
  clear hr
  simp only [Nat.add_sub_cancel]
  induction m generalizing r' with
  | zero => exact False.elim (h (qRookPoly_col_zero_succ B r'))
  | succ m ih =>
    set c := B.colHeight (Fin.last m)
    set B' := B.dropLastCol
    have hc_ge : r' + 1 ≤ c := by
      by_contra hlt
      exact h (qRookPoly_eq_zero_of_eq_empty
        (nonAttackingRooks_eq_empty_of_last_colHeight_lt (Nat.lt_of_not_ge hlt)))
    have hB'r : qRookPoly B' r' ≠ 0 := by
      by_contra hB'r0
      have hB'r1 : qRookPoly B' (r' + 1) = 0 := by
        by_contra hne1; exact (ih B' r' hne1).1 hB'r0
      have hsum := qRookPoly_succ_col B r'
      rw [hB'r0, hB'r1, mul_zero, mul_zero, add_zero] at hsum; exact h hsum
    obtain ⟨hS_ne, hS_td⟩ := geom_sum_ne_zero_and_natTrailingDegree (d := c - r') (by omega)
    set S := ∑ k ∈ Finset.range (c - r'), (Polynomial.X : ℤ[X]) ^ k
    have hQ_ne : S * qRookPoly B' r' ≠ 0 := mul_ne_zero hS_ne hB'r
    have hQ_td : (S * qRookPoly B' r').natTrailingDegree = (qRookPoly B' r').natTrailingDegree := by
      rw [Polynomial.natTrailingDegree_mul hS_ne hB'r, hS_td, zero_add]
    have hX_nonneg : ∀ a k : ℕ, 0 ≤ ((Polynomial.X : ℤ[X]) ^ a).coeff k := fun a k ↦ by
      rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
    have hP_nonneg :=
      coeff_mul_nonneg (hX_nonneg (c - (r' + 1))) (coeff_qRookPoly_nonneg B' (r' + 1))
    have hQ_nonneg :=
      coeff_mul_nonneg (coeff_geom_sum_nonneg (c - r')) (coeff_qRookPoly_nonneg B' r')
    have hle_B' : (qRookPoly B (r' + 1)).natTrailingDegree ≤
        (qRookPoly B' r').natTrailingDegree := by
      rw [qRookPoly_succ_col]
      exact (natTrailingDegree_add_le_right_of_nonneg hP_nonneg hQ_nonneg hQ_ne).2.trans_eq hQ_td
    rcases r' with _ | r₀
    · refine ⟨by rw [qRookPoly_zero]; exact pow_ne_zero _ Polynomial.X_ne_zero, ?_⟩
      have htd0 : (qRookPoly B 0).natTrailingDegree = B.cells.card := by
        rw [qRookPoly_zero, ← one_mul ((Polynomial.X : ℤ[X]) ^ B.cells.card),
          Polynomial.natTrailingDegree_mul_X_pow one_ne_zero, Polynomial.natTrailingDegree_one,
          zero_add]
      have htdB'0 : (qRookPoly B' 0).natTrailingDegree = B'.cells.card := by
        rw [qRookPoly_zero, ← one_mul ((Polynomial.X : ℤ[X]) ^ B'.cells.card),
          Polynomial.natTrailingDegree_mul_X_pow one_ne_zero, Polynomial.natTrailingDegree_one,
          zero_add]
      have hcards : B'.cells.card + c = B.cells.card := B.card_cells_dropLastCol_add
      omega
    · obtain ⟨hB'r₀, hlt_ih⟩ := ih B' r₀ hB'r
      obtain ⟨hS₀_ne, hS₀_td⟩ := geom_sum_ne_zero_and_natTrailingDegree (d := c - r₀) (by omega)
      set S₀ := ∑ k ∈ Finset.range (c - r₀), (Polynomial.X : ℤ[X]) ^ k
      have hQ₀_ne : S₀ * qRookPoly B' r₀ ≠ 0 := mul_ne_zero hS₀_ne hB'r₀
      have hP₀_nn :=
        coeff_mul_nonneg (hX_nonneg (c - (r₀ + 1))) (coeff_qRookPoly_nonneg B' (r₀ + 1))
      have hQ₀_nn :=
        coeff_mul_nonneg (coeff_geom_sum_nonneg (c - r₀)) (coeff_qRookPoly_nonneg B' r₀)
      have hBr_ne : qRookPoly B (r₀ + 1) ≠ 0 := by
        rw [qRookPoly_succ_col]
        exact (natTrailingDegree_add_le_right_of_nonneg hP₀_nn hQ₀_nn hQ₀_ne).1
      refine ⟨hBr_ne, lt_of_le_of_lt hle_B' ?_⟩
      rw [Nat.lt_iff_add_one_le]
      refine Polynomial.le_natTrailingDegree hBr_ne fun k hk ↦ ?_
      rw [qRookPoly_succ_col, Polynomial.coeff_add]
      have h1 : ((Polynomial.X : ℤ[X]) ^ (c - (r₀ + 1)) * qRookPoly B' (r₀ + 1)).coeff k = 0 := by
        have htd1 : ((Polynomial.X : ℤ[X]) ^ (c - (r₀ + 1)) *
            qRookPoly B' (r₀ + 1)).natTrailingDegree =
            (c - (r₀ + 1)) + (qRookPoly B' (r₀ + 1)).natTrailingDegree := by
          rw [mul_comm, Polynomial.natTrailingDegree_mul_X_pow hB'r, add_comm]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      have h2 : (S₀ * qRookPoly B' r₀).coeff k = 0 := by
        have htd2 : (S₀ * qRookPoly B' r₀).natTrailingDegree =
            (qRookPoly B' r₀).natTrailingDegree := by
          rw [Polynomial.natTrailingDegree_mul hS₀_ne hB'r₀, hS₀_td, zero_add]
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      rw [h1, h2, add_zero]

/-- **Strict Antitonicity of `natTrailingDegree (qRookPoly B ·)`**: whenever `i < r` and
`qRookPoly B r ≠ 0`, `qRookPoly B i` is nonzero and
`(qRookPoly B r).natTrailingDegree < (qRookPoly B i).natTrailingDegree`. -/
theorem natTrailingDegree_qRookPoly_lt_of_lt {n m i r : ℕ} (B : FerrersBoard n m)
    (hir : i < r) (h : qRookPoly B r ≠ 0) :
    qRookPoly B i ≠ 0 ∧
      (qRookPoly B r).natTrailingDegree < (qRookPoly B i).natTrailingDegree := by
  induction r with
  | zero => omega
  | succ r ih =>
    obtain ⟨hr_ne, hlt_step⟩ := natTrailingDegree_qRookPoly_lt_pred B (by omega) h
    simp only [Nat.add_sub_cancel] at hr_ne hlt_step
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hir) with rfl | hir'
    · exact ⟨hr_ne, hlt_step⟩
    · obtain ⟨hi_ne, hlt_ih⟩ := ih hir' hr_ne
      exact ⟨hi_ne, hlt_step.trans hlt_ih⟩

/-- **Strict Monotonicity of `natDegree (haglundRankPoly B ·)`**: whenever `i < r` and
`qRookPoly B r ≠ 0`, `(haglundRankPoly B i).natDegree < (haglundRankPoly B r).natDegree`. -/
theorem natDegree_haglundRankPoly_lt_of_lt {n m i r : ℕ} (B : FerrersBoard n m)
    (hir : i < r) (h : qRookPoly B r ≠ 0) :
    (haglundRankPoly B i).natDegree < (haglundRankPoly B r).natDegree := by
  obtain ⟨hi_ne, htd_lt⟩ := natTrailingDegree_qRookPoly_lt_of_lt B hir h
  have hdu_r := natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly B r h
  have hdu_i := natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly B i hi_ne
  omega

private theorem degree_sum_haglundRankPoly_lt {n m r : ℕ} (B : FerrersBoard n m)
    (h : qRookPoly B r ≠ 0) :
    (∑ i ∈ Finset.range r, haglundRankPoly B i).degree < (haglundRankPoly B r).degree := by
  have hr_ne := (haglundRankPoly_ne_zero_iff_qRookPoly_ne_zero B r).mpr h
  have hdeg_r := Polynomial.degree_eq_natDegree hr_ne
  refine lt_of_le_of_lt (Polynomial.degree_sum_le (Finset.range r) (haglundRankPoly B)) ?_
  rw [Finset.sup_lt_iff (by rw [hdeg_r]; exact WithBot.bot_lt_coe _)]
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨hi_ne, _⟩ := natTrailingDegree_qRookPoly_lt_of_lt B hi h
  have hhi_ne := (haglundRankPoly_ne_zero_iff_qRookPoly_ne_zero B i).mpr hi_ne
  rw [Polynomial.degree_eq_natDegree hhi_ne, hdeg_r]
  exact_mod_cast natDegree_haglundRankPoly_lt_of_lt B hi h

/-- **Repaired Ball–Rank Polynomial Degree Equality (`WithBot ℕ` form)**: whenever
`qRookPoly B r ≠ 0`, `(haglundBallPoly B r).degree = (haglundRankPoly B r).degree`. -/
theorem degree_haglundBallPoly_eq_degree_haglundRankPoly {n m : ℕ} (B : FerrersBoard n m) (r : ℕ)
    (h : qRookPoly B r ≠ 0) :
    (haglundBallPoly B r).degree = (haglundRankPoly B r).degree := by
  rw [haglundBallPoly_def, Finset.sum_range_succ]
  exact Polynomial.degree_add_eq_right_of_degree_lt (degree_sum_haglundRankPoly_lt B h)

/-- **Repaired Ball–Rank Polynomial `natDegree` Equality**: whenever `qRookPoly B r ≠ 0`,
`(haglundBallPoly B r).natDegree = (haglundRankPoly B r).natDegree`. -/
theorem natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly {n m : ℕ} (B : FerrersBoard n m)
    (r : ℕ) (h : qRookPoly B r ≠ 0) :
    (haglundBallPoly B r).natDegree = (haglundRankPoly B r).natDegree :=
  Polynomial.natDegree_eq_of_degree_eq (degree_haglundBallPoly_eq_degree_haglundRankPoly B r h)

/-- **Repaired Ball–Rank Polynomial Leading Coefficient Equality**: whenever `qRookPoly B r ≠ 0`,
`(haglundBallPoly B r).leadingCoeff = (haglundRankPoly B r).leadingCoeff`. -/
theorem leadingCoeff_haglundBallPoly_eq {n m : ℕ} (B : FerrersBoard n m) (r : ℕ)
    (h : qRookPoly B r ≠ 0) :
    (haglundBallPoly B r).leadingCoeff = (haglundRankPoly B r).leadingCoeff := by
  rw [haglundBallPoly_def, Finset.sum_range_succ]
  exact Polynomial.leadingCoeff_add_of_degree_lt (degree_sum_haglundRankPoly_lt B h)

/-- Whenever `qRookPoly B r ≠ 0`, `haglundBallPoly B r` has strictly positive leading
coefficient. -/
theorem leadingCoeff_haglundBallPoly_pos_of_ne_zero {n m : ℕ} (B : FerrersBoard n m) (r : ℕ)
    (h : qRookPoly B r ≠ 0) : 0 < (haglundBallPoly B r).leadingCoeff := by
  rw [leadingCoeff_haglundBallPoly_eq B r h]; exact leadingCoeff_haglundRankPoly_pos B r h

/-- **Repaired Trailing-Degree Formula from Ball Polynomial Degree**: whenever
`qRookPoly B r ≠ 0`, `(qRookPoly B r).natTrailingDegree = |B| - (haglundBallPoly B r).natDegree`. -/
theorem natTrailingDegree_qRookPoly_eq_card_sub_natDegree_haglundBallPoly {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) (h : qRookPoly B r ≠ 0) :
    (qRookPoly B r).natTrailingDegree = B.cells.card - (haglundBallPoly B r).natDegree := by
  rw [natDegree_haglundBallPoly_eq_natDegree_haglundRankPoly B r h]
  have hdu := natDegree_haglundRankPoly_add_natTrailingDegree_qRookPoly B r h; omega

/-- On `board113 = [1, 1, 3]` at `r = 3`, `haglundBallPoly board113 3 = X ^ 5`. -/
theorem haglundBallPoly_board113_three : haglundBallPoly board113 3 = Polynomial.X ^ 5 := by
  let B1 : FerrersBoard 3 1 := FerrersBoard.ofColHeights ![1] (by decide) (by decide)
  let B2 : FerrersBoard 3 2 := FerrersBoard.ofColHeights ![1, 1] (by decide) (by decide)
  have hdrop2 : B2.dropLastCol = B1 := FerrersBoard.ext_colHeight fun j ↦ by
    fin_cases j; simp [B1, B2]
  have hdrop3 : board113.dropLastCol = B2 := FerrersBoard.ext_colHeight fun j ↦ by
    fin_cases j <;> simp [board113_def, B2]
  have hc1 : B1.colHeight (Fin.last 0) = 1 := by simp [B1]
  have hc2 : B2.colHeight (Fin.last 1) = 1 := by simp [B2]
  have hc3 : board113.colHeight (Fin.last 2) = 3 := by simp [board113_def]
  have hB1_1 : haglundRankPoly B1 1 = Polynomial.X - 1 := by
    rw [haglundRankPoly_succ_col_of_le B1 (by omega), hc1]; simp
  have hB2_1 : haglundRankPoly B2 1 = Polynomial.X ^ 2 - 1 := by
    rw [haglundRankPoly_succ_col_of_le B2 (by omega), hc2, hdrop2, hB1_1, haglundRankPoly_zero]
    ring
  have hB2_2 : haglundRankPoly B2 2 = 0 := by
    have hemp : nonAttackingRooks B1 2 = ∅ :=
      nonAttackingRooks_eq_empty_of_lt (Or.inr (Or.inr (by omega)))
    rw [haglundRankPoly_succ_col_of_le B2 (by omega), hc2, hdrop2, hB1_1,
      haglundRankPoly_eq_zero_of_eq_empty hemp]; ring
  have h3_1 : haglundRankPoly board113 1 = 2 * Polynomial.X ^ 3 - Polynomial.X - 1 := by
    rw [haglundRankPoly_succ_col_of_le board113 (by omega), hc3, hdrop3, hB2_1,
      haglundRankPoly_zero]; ring
  have h3_2 :
      haglundRankPoly board113 2 = Polynomial.X ^ 5 - 2 * Polynomial.X ^ 3 + Polynomial.X := by
    rw [haglundRankPoly_succ_col_of_le board113 (by omega), hc3, hdrop3, hB2_2, hB2_1]; ring
  rw [haglundBallPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, haglundRankPoly_zero,
    h3_1, h3_2, haglundRankPoly_board113_three]
  ring

/-- Boundary counterexample to unguarded ball–rank degree equality: on the proper $3 \times 3$
Ferrers diagram `board113 = [1, 1, 3]` at `r = 3` (`1 ≤ 3 ≤ min 3 3`),
`haglundRankPoly board113 3 = 0` whereas `haglundBallPoly board113 3 = X ^ 5` (evaluating at `2`
to `32`), so neither their `WithBot ℕ` degrees (`⊥` vs `5`), their `natDegree`s (`0` vs `5`), nor
`(haglundBallPoly board113 3).degree + trailingDegBot (qRookPoly board113 3)` match. -/
theorem not_natDegree_haglundBallPoly_add_eq_board113 :
    board113.IsProper ∧ 1 ≤ 3 ∧ 3 ≤ min 3 3 ∧
      (haglundBallPoly board113 3).eval 2 = 32 ∧
      (haglundRankPoly board113 3).degree ≠ (haglundBallPoly board113 3).degree ∧
      (haglundRankPoly board113 3).natDegree ≠ (haglundBallPoly board113 3).natDegree ∧
      (haglundBallPoly board113 3).degree + trailingDegBot (qRookPoly board113 3) ≠
        (board113.cells.card : WithBot ℕ) := by
  refine ⟨inferInstance, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [haglundBallPoly_board113_three]; norm_num
  · rw [haglundRankPoly_board113_three, haglundBallPoly_board113_three, Polynomial.degree_zero,
      Polynomial.degree_X_pow]
    exact WithBot.bot_ne_coe
  · rw [haglundRankPoly_board113_three, haglundBallPoly_board113_three, Polynomial.natDegree_zero,
      Polynomial.natDegree_X_pow]
    decide
  · rw [haglundBallPoly_board113_three, qRookPoly_board113_three, card_cells_board113,
      Polynomial.degree_X_pow, trailingDegBot_zero]
    exact WithBot.bot_ne_coe

/-! ### Characterization of $\kappa(\mathcal{F}, r) \ge 1$ and supported matrix rank -/

private def rookMatrix (F : Type*) [Zero F] [One F] {n m : ℕ}
    (C : Finset (Fin n × Fin m)) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ if (i, j) ∈ C then 1 else 0

private theorem exists_supportedMatrix_rank_ge_of_nonempty (F : Type*) [Field F] {n m r : ℕ}
    {B : FerrersBoard n m} (hne : (nonAttackingRooks B r).Nonempty) :
    ∃ M ∈ B.supportedMatrices F, r ≤ M.rank := by
  classical
  obtain ⟨C, hC⟩ := hne
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp hC
  let M : Matrix (Fin n) (Fin m) F := rookMatrix F C
  have hM_supp : M ∈ B.supportedMatrices F := by
    rw [FerrersBoard.mem_supportedMatrices]; intro i j hij
    have hnotC : (i, j) ∉ C := fun hmem ↦ hij (FerrersBoard.mem_cells.mp (hsub hmem))
    simp [M, rookMatrix, hnotC]
  refine ⟨M, hM_supp, ?_⟩
  let v : C → (Fin n → F) := fun p ↦ M.col p.1.2
  have hv_apply : ∀ p q : C, v p q.1.1 = if p = q then 1 else 0 := fun p q ↦ by
    simp only [v, M, rookMatrix, Matrix.col_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; simp [p.2]
    · simp only [hpq, ↓reduceIte, ite_eq_right_iff]; intro hmem
      have hne_cell : (q.1.1, p.1.2) ≠ q.1 := fun heq ↦
        (hna p.1 p.2 q.1 q.2 (fun h1 ↦ hpq (Subtype.ext h1))).2 (Prod.mk.inj heq).2
      exact False.elim ((hna (q.1.1, p.1.2) hmem q.1 q.2 hne_cell).1 rfl)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]; intro g hg q
    have hval := congrFun hg q.1.1
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hv_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hval
  have hspan_le : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range M.col) :=
    Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.subset_span ⟨p.1.2, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  calc r = Fintype.card C := hcard.symm.trans (Fintype.card_coe C).symm
    _ = Module.finrank F (Submodule.span F (Set.range v)) := (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := Submodule.finrank_mono hspan_le

private theorem matrix_rank_smul_eq {F : Type*} [Field F] {n m : ℕ} {c : F} (hc : c ≠ 0)
    (M : Matrix (Fin n) (Fin m) F) : (c • M).rank = M.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span F (Set.range (c • M).col) = Submodule.span F (Set.range M.col) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hcol : M.col j = c⁻¹ • (c • M).col j := by ext i; simp [inv_mul_cancel_left₀ hc]
      rw [hcol]; exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan]

private theorem one_le_etzionSilbersteinBound_of_exists_rank_ge {F : Type*} [Field F] {n m r : ℕ}
    {B : FerrersBoard n m} (hr : 1 ≤ r) (hex : ∃ M ∈ B.supportedMatrices F, r ≤ M.rank) :
    1 ≤ B.etzionSilbersteinBound r := by
  obtain ⟨M, hM_supp, hMr⟩ := hex
  have hM_ne : M ≠ 0 := by rintro rfl; rw [Matrix.rank_zero] at hMr; omega
  have hC : IsFerrersRankSpace F B r (F ∙ M) := by
    rw [isFerrersRankSpace_iff]
    refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hM_supp), fun N hN hN0 ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN
    rw [matrix_rank_smul_eq (fun hc ↦ hN0 (by simp [hc]))]; exact hMr
  calc 1 = Module.finrank F (F ∙ M) := (finrank_span_singleton hM_ne).symm
    _ ≤ B.etzionSilbersteinBound r := finrank_le_etzionSilbersteinBound hr hC

/-- **Rook Non-Emptiness Characterization of $\kappa(B, r) \ge 1$**: for every Ferrers board `B`
and integer `1 ≤ r`, `1 ≤ B.etzionSilbersteinBound r ↔ (nonAttackingRooks B r).Nonempty`. -/
theorem one_le_etzionSilbersteinBound_iff_nonempty_nonAttackingRooks {n m r : ℕ}
    (B : FerrersBoard n m) (hr : 1 ≤ r) :
    1 ≤ B.etzionSilbersteinBound r ↔ (nonAttackingRooks B r).Nonempty := by
  constructor
  · intro hpos
    have hmin := B.le_min_of_etzionSilbersteinBound_pos hr hpos
    have hrn : r ≤ n := hmin.trans (min_le_left n m)
    have hrm : r ≤ m := hmin.trans (min_le_right n m)
    let f : Fin r → Fin n × Fin m :=
      fun k ↦ (⟨k.1, lt_of_lt_of_le k.2 hrn⟩, ⟨m - r + k.1, by omega⟩)
    have hf_mem : ∀ k : Fin r, f k ∈ B := fun k ↦ by
      by_contra hnot
      dsimp only [f] at hnot; rw [FerrersBoard.mem_iff_lt_colHeight] at hnot
      have hkappa0 : B.kappaAt r k.1 = 0 := by
        rw [FerrersBoard.kappaAt_def]
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have ht_lt : t.1 + r < m + 1 + k.1 := (Finset.mem_filter.mp ht).2
        have ht_le : t ≤ (⟨m - r + k.1, by omega⟩ : Fin m) :=
          Fin.le_def.mpr (by dsimp only; omega)
        have hch : B.colHeight t ≤ k.1 := (B.colHeight_mono ht_le).trans (Nat.le_of_not_lt hnot)
        omega
      have hle := B.etzionSilbersteinBound_le_kappaAt k.2; omega
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.ext (congrArg (fun p : Fin n × Fin m ↦ p.1.1) heq)
    refine ⟨Finset.univ.image f, mem_nonAttackingRooks.mpr ⟨?_, ?_, ?_⟩⟩
    · intro p hp; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact FerrersBoard.mem_cells.mpr (hf_mem k)
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    · intro p hp q hq hpq
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hq
      have hne : k₁.1 ≠ k₂.1 := fun hv ↦ hpq (congrArg f (Fin.ext hv))
      refine ⟨fun h1 ↦ hne (by simpa [f] using congrArg Fin.val h1), fun h2 ↦ ?_⟩
      have hv : m - r + k₁.1 = m - r + k₂.1 := by simpa [f] using congrArg Fin.val h2
      omega
  · intro hne
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact one_le_etzionSilbersteinBound_of_exists_rank_ge hr
      (exists_supportedMatrix_rank_ge_of_nonempty (ZMod 2) hne)

/-- **Supported Matrix Rank Characterization of $\kappa(B, r) \ge 1$**: over any field `F`, for
every Ferrers board `B` and integer `1 ≤ r`, `(∃ M ∈ B.supportedMatrices F, r ≤ M.rank) ↔
1 ≤ B.etzionSilbersteinBound r`. -/
theorem exists_rank_ge_iff_one_le_etzionSilbersteinBound (F : Type*) [Field F] {n m r : ℕ}
    (B : FerrersBoard n m) (hr : 1 ≤ r) :
    (∃ M ∈ B.supportedMatrices F, r ≤ M.rank) ↔ 1 ≤ B.etzionSilbersteinBound r :=
  ⟨one_le_etzionSilbersteinBound_of_exists_rank_ge hr, fun hpos ↦
    exists_supportedMatrix_rank_ge_of_nonempty F
      ((one_le_etzionSilbersteinBound_iff_nonempty_nonAttackingRooks B hr).mp hpos)⟩

/-- For `1 ≤ r`, `qRookPoly B r ≠ 0 ↔ 1 ≤ B.etzionSilbersteinBound r`. -/
theorem qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound {n m r : ℕ} (B : FerrersBoard n m)
    (hr : 1 ≤ r) : qRookPoly B r ≠ 0 ↔ 1 ≤ B.etzionSilbersteinBound r :=
  (qRookPoly_ne_zero_iff B r).trans
    (one_le_etzionSilbersteinBound_iff_nonempty_nonAttackingRooks B hr).symm

/-- For `1 ≤ r`, `1 ≤ B.etzionSilbersteinBound r ↔ qRookPoly B r ≠ 0`. -/
theorem one_le_etzionSilbersteinBound_iff_qRookPoly_ne_zero {n m r : ℕ} (B : FerrersBoard n m)
    (hr : 1 ≤ r) : 1 ≤ B.etzionSilbersteinBound r ↔ qRookPoly B r ≠ 0 :=
  (qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound B hr).symm

/-- Whenever `1 ≤ d` and `1 ≤ B.etzionSilbersteinBound d`, `qRookPoly B (d - 1) ≠ 0`. -/
theorem qRookPoly_pred_ne_zero_of_one_le_etzionSilbersteinBound {n m d : ℕ} (B : FerrersBoard n m)
    (hd : 1 ≤ d) (hpos : 1 ≤ B.etzionSilbersteinBound d) : qRookPoly B (d - 1) ≠ 0 :=
  (natTrailingDegree_qRookPoly_lt_pred B hd
    ((qRookPoly_ne_zero_iff_one_le_etzionSilbersteinBound B hd).mpr hpos)).1

/-! ### Ferrers rank balls and divisibility of $B_q(\mathcal{F}, r) - 1$ by $q - 1$ -/

/-- The **ball of radius `r`** inside `B.supportedMatrices F`: Ferrers-supported matrices with
`M.1.cRank.toNat ≤ r` (which equals `M.1.rank ≤ r` over commutative semirings and fields). -/
def ferrersBall (F : Type*) [Semiring F] {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    Set (B.supportedMatrices F) := { M | M.1.cRank.toNat ≤ r }

/-- Definitional unfolding of `ferrersBall`. -/
theorem ferrersBall_def (F : Type*) [Semiring F] {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    ferrersBall F B r = { M : B.supportedMatrices F | M.1.cRank.toNat ≤ r } := by rfl

/-- Membership characterization of `ferrersBall` over any semiring. -/
theorem mem_ferrersBall {F : Type*} [Semiring F] {n m r : ℕ} {B : FerrersBoard n m}
    {M : B.supportedMatrices F} : M ∈ ferrersBall F B r ↔ M.1.cRank.toNat ≤ r := by rfl

@[simp, grind =]
theorem mem_ferrersBall_iff_rank_le {F : Type*} [CommSemiring F] {n m r : ℕ}
    {B : FerrersBoard n m} {M : B.supportedMatrices F} :
    M ∈ ferrersBall F B r ↔ M.1.rank ≤ r := by rw [mem_ferrersBall, Matrix.cRank_toNat_eq_rank]

/-- Over any field `F`, `0 ∈ ferrersBall F B r` for every `r : ℕ`. -/
theorem zero_mem_ferrersBall (F : Type*) [Field F] {n m : ℕ} (B : FerrersBoard n m) (r : ℕ) :
    (0 : B.supportedMatrices F) ∈ ferrersBall F B r := by
  rw [mem_ferrersBall_iff_rank_le, ZeroMemClass.coe_zero, Matrix.rank_zero]; exact Nat.zero_le r

/-- Over any field `F`, `ferrersBall F B r` is closed under scalar multiplication. -/
theorem smul_mem_ferrersBall {F : Type*} [Field F] {n m r : ℕ} {B : FerrersBoard n m}
    (c : F) {M : B.supportedMatrices F} (hM : M ∈ ferrersBall F B r) :
    c • M ∈ ferrersBall F B r := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact zero_mem_ferrersBall F B r
  · rw [mem_ferrersBall_iff_rank_le] at hM ⊢; change (c • M.1).rank ≤ r
    rwa [matrix_rank_smul_eq hc]

/-- Over any finite field `F`, `(haglundBallPoly B r).eval |F| = Nat.card (ferrersBall F B r)`. -/
theorem eval_haglundBallPoly_eq_card_ferrersBall (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    (haglundBallPoly B r).eval (Fintype.card F : ℤ) = (Nat.card (ferrersBall F B r) : ℤ) := by
  rw [eval_haglundBallPoly_eq_card_rank_le F B r]; congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun M ↦ mem_ferrersBall_iff_rank_le.symm)

/-- Counting 1-dimensional subspaces of `B.supportedMatrices F` contained in `ferrersBall F B r`:
each line contributes `|F| - 1` nonzero matrices in `ferrersBall F B r`. -/
theorem card_lines_in_ferrersBall_mul_sub_one (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    (Nat.card { L : Submodule F (B.supportedMatrices F) //
        Module.finrank F L = 1 ∧ (L : Set (B.supportedMatrices F)) ⊆ ferrersBall F B r } : ℤ) *
      ((Fintype.card F : ℤ) - 1) =
      (haglundBallPoly B r).eval (Fintype.card F : ℤ) - 1 := by
  classical
  have : Fintype (B.supportedMatrices F) := Fintype.ofFinite (B.supportedMatrices F)
  have : Fintype (Submodule F (B.supportedMatrices F)) :=
    Fintype.ofFinite (Submodule F (B.supportedMatrices F))
  let Snz : Finset (B.supportedMatrices F) :=
    Finset.univ.filter fun M : B.supportedMatrices F ↦ M ≠ 0 ∧ M ∈ ferrersBall F B r
  let Lset : Finset (Submodule F (B.supportedMatrices F)) :=
    Finset.univ.filter fun L : Submodule F (B.supportedMatrices F) ↦
      Module.finrank F L = 1 ∧ (L : Set (B.supportedMatrices F)) ⊆ ferrersBall F B r
  have hball_eq :
      (Finset.univ.filter fun M : B.supportedMatrices F ↦ M.1.rank ≤ r) = insert 0 Snz := by
    ext M; dsimp only [Snz]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_ferrersBall_iff_rank_le]
    by_cases hM0 : M = 0
    · subst hM0; simp
    · simp [hM0]
  have h0_notMem : (0 : B.supportedMatrices F) ∉ Snz := by simp [Snz]
  have hball_card : (haglundBallPoly B r).eval (Fintype.card F : ℤ) - 1 = (Snz.card : ℤ) := by
    rw [eval_haglundBallPoly_eq_card_rank_le F B r, Nat.card_eq_fintype_card,
      Fintype.card_subtype, hball_eq, Finset.card_insert_of_notMem h0_notMem]
    push_cast; ring
  have hmaps : ∀ M ∈ Snz, (F ∙ M : Submodule F (B.supportedMatrices F)) ∈ Lset := fun M hM ↦ by
    rcases (Finset.mem_filter.mp hM).2 with ⟨hM0, hMr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, finrank_span_singleton hM0, fun N hN ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hN; exact smul_mem_ferrersBall c hMr
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ L ∈ Lset,
      (Snz.filter fun M : B.supportedMatrices F ↦ (F ∙ M) = L).card = Fintype.card F - 1 := by
    intro L hL
    rcases (Finset.mem_filter.mp hL).2 with ⟨hdim, hsub⟩
    have heq_fib : (Snz.filter fun M : B.supportedMatrices F ↦ (F ∙ M) = L) =
        Finset.univ.filter (fun M : B.supportedMatrices F ↦ M ∈ L ∧ M ≠ 0) := by
      ext M; dsimp only [Snz]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨⟨hM0, _⟩, hspan⟩ ↦ ⟨hspan ▸ Submodule.mem_span_singleton_self M, hM0⟩, ?_⟩
      rintro ⟨hML, hM0⟩
      exact ⟨⟨hM0, hsub hML⟩, Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hML))
        ((finrank_span_singleton hM0).trans hdim.symm)⟩
    have hins :
        insert (0 : B.supportedMatrices F)
            (Finset.univ.filter fun M : B.supportedMatrices F ↦ M ∈ L ∧ M ≠ 0) =
          Finset.univ.filter (· ∈ L) := by
      ext M; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hM0 : M = 0
      · subst hM0; simp [L.zero_mem]
      · simp [hM0]
    have hL_card : (Finset.univ.filter fun M : B.supportedMatrices F ↦ M ∈ L).card =
        Fintype.card F := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := L), hdim, pow_one]
    have h0_not : (0 : B.supportedMatrices F) ∉
        Finset.univ.filter (fun M : B.supportedMatrices F ↦ M ∈ L ∧ M ≠ 0) := by simp
    have hcard_ins := Finset.card_insert_of_notMem h0_not
    rw [hins, hL_card] at hcard_ins; rw [heq_fib]; omega
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hpart
  have hL_nat : Nat.card { L : Submodule F (B.supportedMatrices F) //
      Module.finrank F L = 1 ∧
        (L : Set (B.supportedMatrices F)) ⊆ ferrersBall F B r } = Lset.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hball_card, hL_nat]
  calc (Lset.card : ℤ) * ((Fintype.card F : ℤ) - 1)
      = ((Lset.card * (Fintype.card F - 1) : ℕ) : ℤ) := by push_cast [hq_ge]; rfl
    _ = (Snz.card : ℤ) := by rw [hpart]

/-- Over any finite field `F`, `(|F| - 1)` divides `(haglundBallPoly B r).eval |F| - 1` in `ℤ`. -/
theorem sub_one_dvd_eval_haglundBallPoly_sub_one (F : Type*) [Field F] [Fintype F] {n m : ℕ}
    (B : FerrersBoard n m) (r : ℕ) :
    ((Fintype.card F : ℤ) - 1) ∣ (haglundBallPoly B r).eval (Fintype.card F : ℤ) - 1 :=
  ⟨Nat.card { L : Submodule F (B.supportedMatrices F) //
      Module.finrank F L = 1 ∧ (L : Set (B.supportedMatrices F)) ⊆ ferrersBall F B r },
    by rw [mul_comm, card_lines_in_ferrersBall_mul_sub_one]⟩

end Papers.arxiv_2209_05114
