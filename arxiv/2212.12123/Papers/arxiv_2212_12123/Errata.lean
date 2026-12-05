module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Sivakanth Gopi, "A construction
   of Maximally Recoverable LRCs for small number of local groups", arXiv:2212.12123 (v1),
   https://arxiv.org/abs/2212.12123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.LocallyRepairableCode.MaximalRecoverability
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Init

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Exponent Discrepancy at $m = 0$ (`arXiv:2212.12123v1`)

In `MAIN.tex` (`arXiv:2212.12123v1`), the main existential bound
(`\label{thm-mrsk}`, lines 283–285) asserts unconditionally that an explicit
$(n, r, h, a, g)$-MR-LRC exists over a field of size $O(n)^{h + (g - 1)a - \lceil h / g \rceil}$.
In Section 2 (line 408), the proof sets $t = a + \lceil h / g \rceil$ and
$m = h + g a - t = h + (g - 1)a - \lceil h / g \rceil$, and constructs a parity-check matrix over
$\mathbb{F}_{q^m}$ of size $q^m$.

Whenever $m = 0$ — which holds for all single-group codes ($g = 1$ with arbitrary $a, h \ge 0$) as
well as whenever $a = 0$ and $h \in \{0, 1\}$ with any $g \ge 1$ — we have $O(n)^0 = 1$ and
$q^0 = 1$. Since every field satisfies $0 \ne 1$ and therefore has cardinality at least $2$, no
finite field of cardinality $q^0 = 1$ or $\le (C \cdot n)^0 = 1$ exists for any $C \in \mathbb{R}$,
even on valid parameter tuples $(n, r, h, a, g)$ where genuine $(n, r, h, a, g)$-MR-LRCs exist over
larger finite fields (such as $(3, 3, 1, 1, 1)$ over $\mathbb{F}_3$ and $(4, 2, 1, 0, 2)$ over
$\mathbb{F}_2$).

## Main declarations

* `Papers.arxiv_2212_12123.exponent_eq_zero_of_group_eq_one`,
  `Papers.arxiv_2212_12123.exponent_eq_zero_of_local_eq_zero`: vanishing of the field-size
  exponent $h + (g - 1)a - \lceil h / g \rceil$ whenever $g = 1$, or whenever $a = 0$ and $h \le 1$
  with $1 \le g$.
* `Papers.arxiv_2212_12123.not_exists_field_card_le_pow_zero`,
  `Papers.arxiv_2212_12123.not_exists_field_card_eq_pow_zero`: nonexistence of any finite field
  of cardinality $\le (C \cdot n)^0 = 1$ or $= q^0 = 1$.
* `Papers.arxiv_2212_12123.singleGroupLocalZMod3`,
  `Papers.arxiv_2212_12123.singleGroupGlobalZMod3`,
  `Papers.arxiv_2212_12123.isBlockMRLRC_singleGroupZMod3`,
  `Papers.arxiv_2212_12123.isMRLRC_lrcCode_singleGroupZMod3`,
  `Papers.arxiv_2212_12123.exists_isMRLRC_fin3_zmod3`,
  `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_single_group`: explicit non-vacuous
  $(3, 3, 1, 1, 1)$-MR-LRC over $\mathbb{F}_3$ and refutation of the $O(n)^0$ field-size bound at
  $(n, r, h, a, g) = (3, 3, 1, 1, 1)$.
* `Papers.arxiv_2212_12123.zeroLocalLocalZMod2`,
  `Papers.arxiv_2212_12123.zeroLocalGlobalZMod2`,
  `Papers.arxiv_2212_12123.isBlockMRLRC_zeroLocalZMod2`,
  `Papers.arxiv_2212_12123.isMRLRC_lrcCode_zeroLocalZMod2`,
  `Papers.arxiv_2212_12123.exists_isMRLRC_fin4_zmod2`,
  `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_zero_local`: explicit non-vacuous
  $(4, 2, 1, 0, 2)$-MR-LRC over $\mathbb{F}_2$ and refutation of the $O(n)^0$ field-size bound at
  $(n, r, h, a, g) = (4, 2, 1, 0, 2)$.

## Source correspondence

* `MAIN.tex` (`arXiv:2212.12123v1`):
  * `\label{thm-mrsk}` (lines 283–285):
    `Papers.arxiv_2212_12123.not_exists_field_card_le_pow_zero`,
    `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_single_group`,
    `Papers.arxiv_2212_12123.erratum_thm_mrsk_counterexample_zero_local`.
  * Section 2 field-size identity $q^m = q^{h + (g - 1)a - \lceil h / g \rceil}$ (line 408):
    `Papers.arxiv_2212_12123.exponent_eq_zero_of_group_eq_one`,
    `Papers.arxiv_2212_12123.exponent_eq_zero_of_local_eq_zero`,
    `Papers.arxiv_2212_12123.not_exists_field_card_eq_pow_zero`.

## Formalization Notes

* In `MAIN.tex` (`arXiv:2212.12123v1`), `\label{thm-mrsk}` (lines
  283–285) and the field-extension step $\mathbb{F}_{q^m}$ in Section 2 (line 408) omit the
  condition $m = h + (g - 1)a - \lceil h / g \rceil \ge 1$ (equivalently, taking extension degree
  $\max(1, m)$ over $\mathbb{F}_q$ so the field size is $q^{\max(1, m)} = O(n)^{\max(1, m)}$).
  When $m = 0$, $q^0 = 1$ and $O(n)^0 = 1$, whereas every finite field has cardinality at least $2$.
-/

public section

namespace Papers.arxiv_2212_12123

/-! ### 1. Vanishing of the field-size exponent and impossibility of size-one fields -/

section ExponentZero

/-- For a single local group (`g = 1`), the field-size exponent
$h + (g - 1)a - \lceil h / g \rceil$ vanishes for all `h a : ℕ`. -/
theorem exponent_eq_zero_of_group_eq_one (h a : ℕ) :
    h + (1 - 1) * a - ⌈(h : ℚ) / (1 : ℚ)⌉₊ = 0 := by
  simp

/-- When `1 ≤ g`, `a = 0`, and `h ≤ 1`, the field-size exponent
$h + (g - 1)a - \lceil h / g \rceil$ vanishes. -/
theorem exponent_eq_zero_of_local_eq_zero {g h : ℕ} (hg : 1 ≤ g) (hh : h ≤ 1) :
    h + (g - 1) * 0 - ⌈(h : ℚ) / (g : ℚ)⌉₊ = 0 := by
  rw [TauCeti.ceil_rat_div_eq h hg]
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have hlt : 0 + g - 1 < g := by omega
    rw [Nat.div_eq_of_lt hlt]
    omega
  · have hh1 : h = 1 := by omega
    subst hh1
    have hnum : 1 + g - 1 = g := by omega
    rw [hnum, Nat.div_self (by omega)]
    omega

/-- No finite field can have cardinality at most `(C * n) ^ m` when the exponent
`m = h + (g - 1) * a - ⌈h / g⌉₊` equals `0`, since `(C * n) ^ 0 = 1` whereas every field has
cardinality strictly greater than `1`. -/
theorem not_exists_field_card_le_pow_zero {ι : Type*} (g r a h : ℕ) (n : ℕ)
    (hm : h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊ = 0) (C : ℝ) :
    ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (code : TauCeti.LinearCode F ι),
      TauCeti.LinearCode.IsMRLRC code g r a h ∧
        (Fintype.card F : ℝ) ≤ (C * (n : ℝ)) ^ (h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊) := by
  rintro ⟨F, instField, instFintype, _, _, hcard⟩
  let _ : Field F := instField
  let _ : Fintype F := instFintype
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have h2 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr h1
  rw [hm, pow_zero] at hcard
  linarith

/-- No finite field has cardinality `q ^ 0 = 1`. -/
theorem not_exists_field_card_eq_pow_zero (q : ℕ) :
    ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ^ 0 := by
  rintro ⟨F, instField, instFintype, hcard⟩
  let _ : Field F := instField
  let _ : Fintype F := instFintype
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  rw [pow_zero] at hcard
  omega

end ExponentZero

/-! ### 2. Non-vacuous single-group counterexample at `(n, r, h, a, g) = (3, 3, 1, 1, 1)` -/

section SingleGroupCounterexample

/-- Local parity-check matrix `[1, 1, 1]` for a single-group length-`3` MR-LRC over `ZMod 3`. -/
def singleGroupLocalZMod3 : Fin 1 → Matrix (Fin 1) (Fin 3) (ZMod 3) :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- Global parity-check matrix `[0, 1, 2]` for a single-group length-`3` MR-LRC over `ZMod 3`. -/
def singleGroupGlobalZMod3 : Fin 1 → Matrix (Fin 1) (Fin 3) (ZMod 3) :=
  fun _ ↦ Matrix.of fun _ j ↦ (j.val : ZMod 3)

/-- The `ZMod 3` pair `(singleGroupLocalZMod3, singleGroupGlobalZMod3)` forms a genuine
block-structured MR-LRC with parameters `(g, r, a, h) = (1, 3, 1, 1)`. -/
theorem isBlockMRLRC_singleGroupZMod3 :
    CodingTheory.IsBlockMRLRC singleGroupLocalZMod3 singleGroupGlobalZMod3 := by
  refine ⟨fun i S hS ↦ ?_, fun E hE c hc hc0 ↦ ?_⟩
  · rw [TauCeti.LinearCode.isCorrectableErasure_checkedBy_iff_linearIndepOn_col]
    obtain ⟨j₀, rfl⟩ := Set.ncard_eq_one.mp hS
    rw [linearIndepOn_singleton_iff]
    intro h0
    have h1 := congrFun h0 0
    simp [singleGroupLocalZMod3] at h1
  · have hmem := CodingTheory.mem_lrcCode_iff.mp hc
    have heq_loc : c (0, 0) + c (0, 1) + c (0, 2) = 0 := by
      have h0 := congrFun (hmem.1 0) 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, singleGroupLocalZMod3,
        Matrix.of_apply, one_mul, Pi.zero_apply] at h0
      linear_combination h0
    have heq_glob : c (0, 1) + 2 * c (0, 2) = 0 := by
      have h0 := congrFun hmem.2 0
      simp only [Finset.sum_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, singleGroupGlobalZMod3, Matrix.of_apply,
        Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add,
        Fin.val_two, Nat.cast_ofNat, Pi.zero_apply] at h0
      exact h0
    have h3 : (3 : ZMod 3) = 0 := rfl
    have hc12 : c (0, 1) = c (0, 2) := by
      calc c (0, 1) = (c (0, 1) + 2 * c (0, 2)) - 2 * c (0, 2) := by ring
        _ = 0 - 2 * c (0, 2) := by rw [heq_glob]
        _ = c (0, 2) - 3 * c (0, 2) := by ring
        _ = c (0, 2) := by rw [h3]; ring
    have hc02 : c (0, 0) = c (0, 2) := by
      calc c (0, 0) = (c (0, 0) + c (0, 1) + c (0, 2)) - c (0, 1) - c (0, 2) := by ring
        _ = 0 - c (0, 2) - c (0, 2) := by rw [heq_loc, hc12]
        _ = c (0, 2) - 3 * c (0, 2) := by ring
        _ = c (0, 2) := by rw [h3]; ring
    have hne_univ : E ≠ Set.univ := by
      intro huniv
      have hcard := hE.1
      simp only [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin] at hcard
      omega
    obtain ⟨q, hq⟩ : ∃ q : Fin 1 × Fin 3, q ∉ E := by
      by_contra hall
      push Not at hall
      exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    have hval : c (0, 2) = 0 := by
      rcases q with ⟨i, j⟩
      fin_cases i
      fin_cases j
      · simpa [hc02] using hc0 (0, 0) hq
      · simpa [hc12] using hc0 (0, 1) hq
      · exact hc0 (0, 2) hq
    funext ⟨i, j⟩
    fin_cases i
    fin_cases j <;> simp [hc02, hc12, hval]

/-- Non-vacuity witness: `CodingTheory.lrcCode singleGroupLocalZMod3 singleGroupGlobalZMod3` is an
MR-LRC with parameters `(g, r, a, h) = (1, 3, 1, 1)` over `ZMod 3`. -/
theorem isMRLRC_lrcCode_singleGroupZMod3 :
    TauCeti.LinearCode.IsMRLRC
      (CodingTheory.lrcCode singleGroupLocalZMod3 singleGroupGlobalZMod3) 1 3 1 1 :=
  isBlockMRLRC_singleGroupZMod3.isMRLRC

/-- Existential non-vacuity witness on `Fin 3` for `(g, r, a, h) = (1, 3, 1, 1)` over `ZMod 3`. -/
theorem exists_isMRLRC_fin3_zmod3 :
    ∃ code : TauCeti.LinearCode (ZMod 3) (Fin 3), TauCeti.LinearCode.IsMRLRC code 1 3 1 1 :=
  ⟨TauCeti.reindex (CodingTheory.lrcCode singleGroupLocalZMod3 singleGroupGlobalZMod3)
      (finProdFinEquiv (m := 1) (n := 3)).symm,
    isMRLRC_lrcCode_singleGroupZMod3.reindex _⟩

/-- Counterexample at valid parameters `(n, r, h, a, g) = (3, 3, 1, 1, 1)`: for every constant
`C : ℝ`, no finite field `F` of cardinality at most `(C * 3) ^ (1 + (1 - 1) * 1 - ⌈1 / 1⌉₊)`
supports a `(1, 3, 1, 1)`-MR-LRC. -/
theorem erratum_thm_mrsk_counterexample_single_group (C : ℝ) :
    ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (code : TauCeti.LinearCode F (Fin 3)),
      TauCeti.LinearCode.IsMRLRC code 1 3 1 1 ∧
        (Fintype.card F : ℝ) ≤ (C * (3 : ℝ)) ^ (1 + (1 - 1) * 1 - ⌈(1 : ℚ) / (1 : ℚ)⌉₊) := by
  simpa using not_exists_field_card_le_pow_zero (ι := Fin 3) 1 3 1 1 3
    (exponent_eq_zero_of_group_eq_one 1 1) C

end SingleGroupCounterexample

/-! ### 3. Non-vacuous zero-local-parity counterexample at `(n, r, h, a, g) = (4, 2, 1, 0, 2)` -/

section ZeroLocalCounterexample

/-- Empty local parity-check matrices (`0 × 2`) for a `2`-group length-`4` MR-LRC with `a = 0`
over `ZMod 2`. -/
def zeroLocalLocalZMod2 : Fin 2 → Matrix (Fin 0) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun l _ ↦ Fin.elim0 l

/-- Global parity-check matrices `[1, 1]` for a `2`-group length-`4` MR-LRC with `a = 0` and
`h = 1` over `ZMod 2`. -/
def zeroLocalGlobalZMod2 : Fin 2 → Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- The `ZMod 2` pair `(zeroLocalLocalZMod2, zeroLocalGlobalZMod2)` forms a genuine
block-structured MR-LRC with parameters `(g, r, a, h) = (2, 2, 0, 1)`. -/
theorem isBlockMRLRC_zeroLocalZMod2 :
    CodingTheory.IsBlockMRLRC zeroLocalLocalZMod2 zeroLocalGlobalZMod2 := by
  refine ⟨fun i S hS ↦ ?_, fun E hE c hc hc0 ↦ ?_⟩
  · rw [Set.ncard_eq_zero] at hS
    subst hS
    intro c _ hc0
    funext j
    exact hc0 j (Set.notMem_empty j)
  · obtain ⟨q₀, rfl⟩ := Set.ncard_eq_one.mp hE.1
    have hglob := congrFun (CodingTheory.mem_lrcCode_iff.mp hc).2 0
    have hsum : c (0, 0) + c (0, 1) + (c (1, 0) + c (1, 1)) = 0 := by
      simpa [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        zeroLocalGlobalZMod2] using hglob
    have hcq₀ : c q₀ = 0 := by
      rcases q₀ with ⟨i₀, j₀⟩
      fin_cases i₀ <;> fin_cases j₀
      · have h1 : c (0, 1) = 0 := hc0 (0, 1) (by decide)
        have h2 : c (1, 0) = 0 := hc0 (1, 0) (by decide)
        have h3 : c (1, 1) = 0 := hc0 (1, 1) (by decide)
        simpa [h1, h2, h3] using hsum
      · have h1 : c (0, 0) = 0 := hc0 (0, 0) (by decide)
        have h2 : c (1, 0) = 0 := hc0 (1, 0) (by decide)
        have h3 : c (1, 1) = 0 := hc0 (1, 1) (by decide)
        simpa [h1, h2, h3] using hsum
      · have h1 : c (0, 0) = 0 := hc0 (0, 0) (by decide)
        have h2 : c (0, 1) = 0 := hc0 (0, 1) (by decide)
        have h3 : c (1, 1) = 0 := hc0 (1, 1) (by decide)
        simpa [h1, h2, h3] using hsum
      · have h1 : c (0, 0) = 0 := hc0 (0, 0) (by decide)
        have h2 : c (0, 1) = 0 := hc0 (0, 1) (by decide)
        have h3 : c (1, 0) = 0 := hc0 (1, 0) (by decide)
        simpa [h1, h2, h3] using hsum
    funext p
    by_cases hp : p = q₀
    · rw [hp, hcq₀]
      rfl
    · exact hc0 p (by simpa using hp)

/-- Non-vacuity witness: `CodingTheory.lrcCode zeroLocalLocalZMod2 zeroLocalGlobalZMod2` is an
MR-LRC with parameters `(g, r, a, h) = (2, 2, 0, 1)` over `ZMod 2`. -/
theorem isMRLRC_lrcCode_zeroLocalZMod2 :
    TauCeti.LinearCode.IsMRLRC
      (CodingTheory.lrcCode zeroLocalLocalZMod2 zeroLocalGlobalZMod2) 2 2 0 1 :=
  isBlockMRLRC_zeroLocalZMod2.isMRLRC

/-- Existential non-vacuity witness on `Fin 4` for `(g, r, a, h) = (2, 2, 0, 1)` over `ZMod 2`. -/
theorem exists_isMRLRC_fin4_zmod2 :
    ∃ code : TauCeti.LinearCode (ZMod 2) (Fin 4), TauCeti.LinearCode.IsMRLRC code 2 2 0 1 :=
  ⟨TauCeti.reindex (CodingTheory.lrcCode zeroLocalLocalZMod2 zeroLocalGlobalZMod2)
      (finProdFinEquiv (m := 2) (n := 2)).symm,
    isMRLRC_lrcCode_zeroLocalZMod2.reindex _⟩

/-- Counterexample at valid parameters `(n, r, h, a, g) = (4, 2, 1, 0, 2)`: for every constant
`C : ℝ`, no finite field `F` of cardinality at most `(C * 4) ^ (1 + (2 - 1) * 0 - ⌈1 / 2⌉₊)`
supports a `(2, 2, 0, 1)`-MR-LRC. -/
theorem erratum_thm_mrsk_counterexample_zero_local (C : ℝ) :
    ¬ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (code : TauCeti.LinearCode F (Fin 4)),
      TauCeti.LinearCode.IsMRLRC code 2 2 0 1 ∧
        (Fintype.card F : ℝ) ≤ (C * (4 : ℝ)) ^ (1 + (2 - 1) * 0 - ⌈(1 : ℚ) / (2 : ℚ)⌉₊) := by
  simpa using not_exists_field_card_le_pow_zero (ι := Fin 4) 2 2 0 1 4
    (exponent_eq_zero_of_local_eq_zero (by omega) le_rfl) C

end ZeroLocalCounterexample

end Papers.arxiv_2212_12123
