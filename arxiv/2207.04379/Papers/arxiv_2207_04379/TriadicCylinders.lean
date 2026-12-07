module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Papers.arxiv_2207_04379.PadicPrelims

import Mathlib.NumberTheory.Padics.Hensel
import Papers.arxiv_2207_04379.OperatorEquations
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Triadic Unit Cylinders and Integral Cubic Classification ($p = 3$)

This module formalizes the triadic cylinder sets $\mathbb{Z}_3^*[i_0, \dots, i_k]$ and
$\Delta_{ij}, \Delta_1, \Delta_2, \Delta$ from §2.3 (`arXiv:2207.04379v1`, lines 328–334) and
establishes the $3$-adic norm, valuation, digit, cylinder, and integral cubic root-counting
infrastructure needed for the classification of fixed points and $2$-periodic points of the
$3$-adic Hard-Core operator over $\mathbb{Q}_3$ under standard Lean axioms:

1. **Triadic unit cylinders and $\Delta$-sets** (§2.3):
   `triadicUnitCylinder`, `triadicDelta11`–`triadicDelta23`, `triadicDelta1`, `triadicDelta2`,
   `triadicDelta`, and the witness `neg_one_mem_triadicDelta11_fst` showing
   $(-1, b^*) \in \Delta_{11}$ for $b^* = 79 \in \mathbb{Z}_3^*[1, 2, 2, 2]$.
2. **Reusable $3$-adic norm, valuation, digit, and cylinder API**:
   `norm_three_val`, `valuation_three`, `norm_three_eq_zpow_iff`, `norm_three_lt_zpow_iff`,
   `norm_three_le_zpow_iff`, `zpow_lt_norm_three_iff`, `norm_eq_twentySeven_iff`,
   `norm_sq_lt_twentySeven_iff`, `twentySeven_lt_norm_iff`, `valuation_eq_zero_of_norm_eq_one`,
   `three_dvd_sub_natCast_iff_digit_zero_eq`, `mem_triadicUnitCylinder_one_iff`,
   `mem_triadicUnitCylinder_two_iff`, `mem_triadicUnitCylinder_three_iff`,
   `mem_triadicUnitCylinder_four_iff`, `padicInt_mod_three_cases`, `not_three_dvd_one`,
   `not_three_dvd_two`, and `finite_sq_set`.
3. **Reduced integral cubic $w^2(w + 1) = r$ over $\mathbb{Z}_3$**:
   `triadicCubicIntegralSolvable`, `triadicCubicIntegralCard`,
   `triadicCubicIntegralCard_ne_zero_iff`, and `natCard_sq_mul_add_one_eq`.

## Main declarations

- `Papers.arxiv_2207_04379.triadicUnitCylinder`,
  `Papers.arxiv_2207_04379.triadicDelta11`–`Papers.arxiv_2207_04379.triadicDelta23`,
  `Papers.arxiv_2207_04379.triadicDelta1`, `Papers.arxiv_2207_04379.triadicDelta2`,
  `Papers.arxiv_2207_04379.triadicDelta`,
  `Papers.arxiv_2207_04379.natCast_digit_three`,
  `Papers.arxiv_2207_04379.neg_one_mem_triadicDelta11_fst`.
- `Papers.arxiv_2207_04379.triadicCubicIntegralSolvable`,
  `Papers.arxiv_2207_04379.triadicCubicIntegralCard`,
  `Papers.arxiv_2207_04379.triadicCubicIntegralCard_ne_zero_iff`,
  `Papers.arxiv_2207_04379.natCard_sq_mul_add_one_eq`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`):
  - §2.3 (lines 328–334): `triadicUnitCylinder`, `triadicDelta11`–`triadicDelta23`,
    `triadicDelta1`, `triadicDelta2`, `triadicDelta`.
  - §3.1, Lemma 3 (line 379): `neg_one_mem_triadicDelta11_fst`.

## Source formalization notes

- **Lemma 3 (line 379 of `arXiv:2207.04379v1`)**:
  In the proof of Lemma 3, the shell $|\theta + 2/27|_3 = 27$ is dismissed on the ground that
  $(a^*, b^*) \notin \Delta$ for $a^* = -1 = 2 + 2 \cdot 3 + 2 \cdot 3^2 + \cdots$. In fact,
  taking $b^* = 79 \in \mathbb{Z}_3^*[1, 2, 2, 2]$ gives $(-1, b^*) \in \Delta_{11} \subseteq
  \Delta$ (`neg_one_mem_triadicDelta11_fst`).
-/

public section

namespace Papers.arxiv_2207_04379

open scoped ZeroAtInfty

/-! ### Triadic unit cylinders $\mathbb{Z}_3^*[i_0, \dots, i_k]$ and $\Delta$-sets -/

section TriadicCylinders

/-- The triadic unit cylinder $\mathbb{Z}_3^*[i_0, \dots, i_k] \subseteq \mathbb{Z}_3^\times$
consisting of $3$-adic units whose first $k + 1$ canonical base-$3$ digits match `digits` modulo
$3$. -/
def triadicUnitCylinder (digits : List ℕ) : Set ℤ_[3] :=
  {u : ℤ_[3] | IsUnit u ∧ ∀ k : Fin digits.length, u.digit k.1 = digits[k] % 3}

/-- Definitional unfolding of `triadicUnitCylinder`. -/
theorem triadicUnitCylinder_def (digits : List ℕ) :
    triadicUnitCylinder digits =
      {u : ℤ_[3] | IsUnit u ∧ ∀ k : Fin digits.length, u.digit k.1 = digits[k] % 3} := by rfl

@[grind =]
theorem mem_triadicUnitCylinder_iff {digits : List ℕ} {u : ℤ_[3]} :
    u ∈ triadicUnitCylinder digits ↔
      IsUnit u ∧ ∀ k : Fin digits.length, u.digit k.1 = digits[k] % 3 := by rfl

/-- The triadic cylinder union $\Delta_{11} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, i, j \mid 1, 2,
i, j]$. -/
def triadicDelta11 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, i, j] ×ˢ triadicUnitCylinder [1, 2, i, j]

/-- Definitional unfolding of `triadicDelta11`. -/
theorem triadicDelta11_def :
    triadicDelta11 = ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, i, j] ×ˢ triadicUnitCylinder [1, 2, i, j] := by rfl

/-- The triadic cylinder union $\Delta_{12} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, 1, j \mid 1, 2,
1, j+1]$. -/
def triadicDelta12 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ _i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, 1, j] ×ˢ triadicUnitCylinder [1, 2, 1, j + 1]

/-- Definitional unfolding of `triadicDelta12`. -/
theorem triadicDelta12_def :
    triadicDelta12 = ⋃ _i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, 1, j] ×ˢ triadicUnitCylinder [1, 2, 1, j + 1] := by rfl

/-- The triadic cylinder union $\Delta_{13} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, i+1, j+1 \mid 1,
2, i+1, j]$. -/
def triadicDelta13 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, i + 1, j + 1] ×ˢ triadicUnitCylinder [1, 2, i + 1, j]

/-- Definitional unfolding of `triadicDelta13`. -/
theorem triadicDelta13_def :
    triadicDelta13 = ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, i + 1, j + 1] ×ˢ triadicUnitCylinder [1, 2, i + 1, j] := by rfl

/-- The triadic cylinder union $\Delta_{21} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, i+j, i \mid 1,
0, 2-(i+j), j]$ (with digit entries reduced modulo $3$). -/
def triadicDelta21 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, i + j, i] ×ˢ triadicUnitCylinder [1, 0, 2 + 2 * (i + j), j]

/-- Definitional unfolding of `triadicDelta21`. -/
theorem triadicDelta21_def :
    triadicDelta21 = ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, i + j, i] ×ˢ
        triadicUnitCylinder [1, 0, 2 + 2 * (i + j), j] := by rfl

/-- The triadic cylinder union $\Delta_{22} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, 0, 2-j \mid 2,
0, 2, j]$ (with digit entries reduced modulo $3$). -/
def triadicDelta22 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ _i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, 0, 2 + 2 * j] ×ˢ triadicUnitCylinder [2, 0, 2, j]

/-- Definitional unfolding of `triadicDelta22`. -/
theorem triadicDelta22_def :
    triadicDelta22 = ⋃ _i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, 0, 2 + 2 * j] ×ˢ triadicUnitCylinder [2, 0, 2, j] := by rfl

/-- The triadic cylinder union $\Delta_{23} = \bigcup_{i,j=0}^2 \mathbb{Z}_3^*[2, 3+i, j \mid 2,
0, i-1, 1-(i+j)]$ (with digit entries reduced modulo $3$). -/
def triadicDelta23 : Set (ℤ_[3] × ℤ_[3]) :=
  ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
    triadicUnitCylinder [2, 3 + i, j] ×ˢ triadicUnitCylinder [2, 0, i + 2, 1 + 2 * (i + j)]

/-- Definitional unfolding of `triadicDelta23`. -/
theorem triadicDelta23_def :
    triadicDelta23 = ⋃ i ∈ Finset.range 3, ⋃ j ∈ Finset.range 3,
      triadicUnitCylinder [2, 3 + i, j] ×ˢ
        triadicUnitCylinder [2, 0, i + 2, 1 + 2 * (i + j)] := by
  rfl

/-- The triadic cylinder union $\Delta_1 = \Delta_{11} \cup \Delta_{12} \cup \Delta_{13}$. -/
def triadicDelta1 : Set (ℤ_[3] × ℤ_[3]) :=
  triadicDelta11 ∪ triadicDelta12 ∪ triadicDelta13

/-- Definitional unfolding of `triadicDelta1`. -/
theorem triadicDelta1_def :
    triadicDelta1 = triadicDelta11 ∪ triadicDelta12 ∪ triadicDelta13 := by rfl

@[simp, grind =]
theorem mem_triadicDelta1_iff {x : ℤ_[3] × ℤ_[3]} :
    x ∈ triadicDelta1 ↔ x ∈ triadicDelta11 ∨ x ∈ triadicDelta12 ∨ x ∈ triadicDelta13 := by
  simp [triadicDelta1_def, or_assoc]

/-- The triadic cylinder union $\Delta_2 = \Delta_{21} \cup \Delta_{22} \cup \Delta_{23}$. -/
def triadicDelta2 : Set (ℤ_[3] × ℤ_[3]) :=
  triadicDelta21 ∪ triadicDelta22 ∪ triadicDelta23

/-- Definitional unfolding of `triadicDelta2`. -/
theorem triadicDelta2_def :
    triadicDelta2 = triadicDelta21 ∪ triadicDelta22 ∪ triadicDelta23 := by rfl

@[simp, grind =]
theorem mem_triadicDelta2_iff {x : ℤ_[3] × ℤ_[3]} :
    x ∈ triadicDelta2 ↔ x ∈ triadicDelta21 ∨ x ∈ triadicDelta22 ∨ x ∈ triadicDelta23 := by
  simp [triadicDelta2_def, or_assoc]

/-- The full triadic cylinder union $\Delta = \Delta_1 \cup \Delta_2 \subseteq \mathbb{Z}_3^\times
\times \mathbb{Z}_3^\times$. -/
def triadicDelta : Set (ℤ_[3] × ℤ_[3]) :=
  triadicDelta1 ∪ triadicDelta2

/-- Definitional unfolding of `triadicDelta`. -/
theorem triadicDelta_def : triadicDelta = triadicDelta1 ∪ triadicDelta2 := by rfl

@[simp, grind =]
theorem mem_triadicDelta_iff {x : ℤ_[3] × ℤ_[3]} :
    x ∈ triadicDelta ↔ x ∈ triadicDelta1 ∨ x ∈ triadicDelta2 := by rfl

/-- The $k$-th base-$3$ digit of a natural number viewed in $\mathbb{Z}_3$. -/
theorem natCast_digit_three (n k : ℕ) :
    ((n : ℤ_[3])).digit k = (n % 3 ^ (k + 1)) / 3 ^ k := by
  rw [PadicInt.digit_eq_appr_div, PadicInt.appr_natCast]

/-- Witness showing that taking $b^* = 79 = 1 + 2 \cdot 3 + 2 \cdot 3^2 + 2 \cdot 3^3 \in
\mathbb{Z}_3^*[1, 2, 2, 2]$ gives $(-1, b^*) \in \Delta_{11} \subseteq \Delta$ (with
$i = j = 2$). -/
theorem neg_one_mem_triadicDelta11_fst :
    ∃ bstar : ℤ_[3], ((-1 : ℤ_[3]), bstar) ∈ triadicDelta11 := by
  refine ⟨(79 : ℕ), ?_⟩
  rw [triadicDelta11_def, Set.mem_iUnion]
  refine ⟨2, Set.mem_iUnion.mpr ⟨by decide, Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr
    ⟨by decide, ?_⟩⟩⟩⟩
  refine ⟨⟨isUnit_one.neg, fun k ↦ ?_⟩,
    ⟨PadicInt.isUnit_natCast_of_coprime (by decide), fun k ↦ ?_⟩⟩
  · fin_cases k <;> rw [PadicInt.neg_one_digit] <;> decide
  · fin_cases k <;> rw [natCast_digit_three] <;> decide

end TriadicCylinders

/-! ### Reusable $3$-adic norm, valuation, digit, and cylinder API -/

section TriadicHelpers

private lemma padicInt_three_coe : ((3 : ℤ_[3]) : ℚ_[3]) = 3 := rfl

/-- The $3$-adic norm of $3 \in \mathbb{Q}_3$ is $1/3$. -/
theorem norm_three_val : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]
  norm_num

/-- The $3$-adic valuation of $3 \in \mathbb{Q}_3$ is $1$. -/
theorem valuation_three : ((3 : ℚ_[3])).valuation = 1 := by
  rw [show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.valuation_p]

/-- For nonzero $x \in \mathbb{Q}_3$, $|x|_3 = 3^k$ if and only if $v_3(x) = -k$. -/
theorem norm_three_eq_zpow_iff {x : ℚ_[3]} (hx : x ≠ 0) {k : ℤ} :
    ‖x‖ = (3 : ℝ) ^ k ↔ x.valuation = -k := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    zpow_right_inj₀ (by norm_num) (by norm_num)]
  omega

/-- For nonzero $x \in \mathbb{Q}_3$, $|x|_3 < 3^k$ if and only if $-k < v_3(x)$. -/
theorem norm_three_lt_zpow_iff {x : ℚ_[3]} (hx : x ≠ 0) {k : ℤ} :
    ‖x‖ < (3 : ℝ) ^ k ↔ -k < x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    zpow_lt_zpow_iff_right₀ (by norm_num)]
  omega

/-- For nonzero $x \in \mathbb{Q}_3$, $|x|_3 \le 3^k$ if and only if $-k \le v_3(x)$. -/
theorem norm_three_le_zpow_iff {x : ℚ_[3]} (hx : x ≠ 0) {k : ℤ} :
    ‖x‖ ≤ (3 : ℝ) ^ k ↔ -k ≤ x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    zpow_le_zpow_iff_right₀ (by norm_num)]
  omega

/-- For nonzero $x \in \mathbb{Q}_3$, $3^k < |x|_3$ if and only if $v_3(x) < -k$. -/
theorem zpow_lt_norm_three_iff {x : ℚ_[3]} (hx : x ≠ 0) {k : ℤ} :
    (3 : ℝ) ^ k < ‖x‖ ↔ x.valuation < -k := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    zpow_lt_zpow_iff_right₀ (by norm_num)]
  omega

/-- $|b|_3 = 27$ if and only if $b \neq 0$ and $v_3(b) = -3$. -/
theorem norm_eq_twentySeven_iff {b : ℚ_[3]} :
    ‖b‖ = 27 ↔ b ≠ 0 ∧ b.valuation = -3 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℤ) by norm_num, norm_three_eq_zpow_iff hb]
  exact ⟨fun h ↦ ⟨hb, h⟩, fun h ↦ h.2⟩

/-- $|b|_3^2 < 27$ if and only if $b = 0$ or $-1 \le v_3(b)$. -/
theorem norm_sq_lt_twentySeven_iff {b : ℚ_[3]} :
    ‖b‖ ^ 2 < 27 ↔ b = 0 ∨ -1 ≤ b.valuation := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hsq : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  rw [← norm_pow, show (27 : ℝ) = (3 : ℝ) ^ (3 : ℤ) by norm_num,
    norm_three_lt_zpow_iff hsq, Padic.valuation_pow]
  simp only [hb, false_or]
  omega

/-- $27 < |b|_3$ if and only if $b \neq 0$ and $v_3(b) \le -4$. -/
theorem twentySeven_lt_norm_iff {b : ℚ_[3]} :
    27 < ‖b‖ ↔ b ≠ 0 ∧ b.valuation ≤ -4 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℤ) by norm_num, zpow_lt_norm_three_iff hb]
  exact ⟨fun h ↦ ⟨hb, by omega⟩, fun h ↦ by have := h.2; omega⟩

/-- A nonzero $x \in \mathbb{Q}_3$ with $|x|_3 = 1$ has $v_3(x) = 0$. -/
theorem valuation_eq_zero_of_norm_eq_one {x : ℚ_[3]} (hx : x ≠ 0) (hn : ‖x‖ = 1) :
    x.valuation = 0 := by
  have h := (norm_three_eq_zpow_iff hx (k := 0)).mp (by simpa using hn)
  simpa using h

/-- For $d < 3$ and $z \in \mathbb{Z}_3$, $3 \mid z - d$ if and only if the $0$-th digit of $z$
equals $d$. -/
theorem three_dvd_sub_natCast_iff_digit_zero_eq {z : ℤ_[3]} {d : ℕ} (hd : d < 3) :
    (3 : ℤ_[3]) ∣ z - (d : ℤ_[3]) ↔ z.digit 0 = d := by
  have h0 : (3 : ℤ_[3]) ∣ z - ((z.digit 0 : ℕ) : ℤ_[3]) := by
    simpa [PadicInt.digit_zero] using PadicInt.dvd_sub_appr z 1
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h0⟩
  have hmod : ((z.digit 0 : ℕ) : ZMod 3) = ((d : ℕ) : ZMod 3) := by
    have hdvd : ((3 : ℕ) : ℤ_[3]) ∣ ((z.digit 0 : ℕ) : ℤ_[3]) - (d : ℤ_[3]) := by
      rw [show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
      simpa [sub_sub_sub_cancel_left] using h.sub h0
    have hz := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
    rwa [map_sub, map_natCast, map_natCast, sub_eq_zero] at hz
  have hval := congrArg ZMod.val hmod
  rwa [ZMod.val_natCast_of_lt (z.digit_lt 0), ZMod.val_natCast_of_lt hd] at hval

/-- Membership of a $3$-adic unit $u$ in the $1$-digit cylinder $\mathbb{Z}_3^*[d_0]$ expressed
as divisibility by $3$. -/
theorem mem_triadicUnitCylinder_one_iff {u : ℤ_[3]} (hu : IsUnit u)
    {d₀ : ℕ} (hd₀ : d₀ < 3) :
    u ∈ triadicUnitCylinder [d₀] ↔ (3 : ℤ_[3]) ∣ u - (d₀ : ℤ_[3]) := by
  have h3 : (3 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 1 := by norm_num
  rw [h3, ← PadicInt.toZModPow_eq_iff_dvd_sub 1, ← (ZMod.val_injective (3 ^ 1)).eq_iff,
    PadicInt.val_toZModPow_eq_appr, PadicInt.val_toZModPow_eq_appr,
    PadicInt.appr_natCast, pow_one, Nat.mod_eq_of_lt hd₀, ← PadicInt.digit_zero]
  simp only [mem_triadicUnitCylinder_iff, hu, true_and, List.length_cons, List.length_nil]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h ⟨0, by decide⟩
    simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀] at h0
    exact h0.symm
  · fin_cases k
    simp only [Fin.zero_eta, Fin.isValue, Fin.getElem_fin, Fin.val_eq_zero,
      List.getElem_cons_zero, Nat.mod_eq_of_lt hd₀]
    exact h.symm

/-- Membership of a $3$-adic unit $u$ in the $2$-digit cylinder $\mathbb{Z}_3^*[d_0, d_1]$
expressed as divisibility by $9$. -/
theorem mem_triadicUnitCylinder_two_iff {u : ℤ_[3]} (hu : IsUnit u)
    {d₀ d₁ : ℕ} (hd₀ : d₀ < 3) (hd₁ : d₁ < 3) :
    u ∈ triadicUnitCylinder [d₀, d₁] ↔
      (9 : ℤ_[3]) ∣ u - ((d₀ + 3 * d₁ : ℕ) : ℤ_[3]) := by
  have h9 : (9 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 2 := by norm_num
  have hlt : d₀ + 3 * d₁ < 3 ^ 2 := by omega
  rw [h9, ← PadicInt.toZModPow_eq_iff_dvd_sub 2, ← (ZMod.val_injective (3 ^ 2)).eq_iff,
    PadicInt.val_toZModPow_eq_appr, PadicInt.val_toZModPow_eq_appr,
    PadicInt.appr_natCast, Nat.mod_eq_of_lt hlt,
    PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_one]
  have hd0 := u.digit_lt 0
  have hd1 := u.digit_lt 1
  simp only [mem_triadicUnitCylinder_iff, hu, true_and, List.length_cons, List.length_nil]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁] at h0 h1
    omega
  · fin_cases k <;>
      simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁] <;>
      omega

/-- Membership of a $3$-adic unit $u$ in the $3$-digit cylinder $\mathbb{Z}_3^*[d_0, d_1, d_2]$
expressed as divisibility by $27$. -/
theorem mem_triadicUnitCylinder_three_iff {u : ℤ_[3]} (hu : IsUnit u)
    {d₀ d₁ d₂ : ℕ} (hd₀ : d₀ < 3) (hd₁ : d₁ < 3) (hd₂ : d₂ < 3) :
    u ∈ triadicUnitCylinder [d₀, d₁, d₂] ↔
      (27 : ℤ_[3]) ∣ u - ((d₀ + 3 * d₁ + 9 * d₂ : ℕ) : ℤ_[3]) := by
  have h27 : (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 := by norm_num
  have hlt : d₀ + 3 * d₁ + 9 * d₂ < 3 ^ 3 := by omega
  rw [h27, ← PadicInt.toZModPow_eq_iff_dvd_sub 3, ← (ZMod.val_injective (3 ^ 3)).eq_iff,
    PadicInt.val_toZModPow_eq_appr, PadicInt.val_toZModPow_eq_appr,
    PadicInt.appr_natCast, Nat.mod_eq_of_lt hlt,
    PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hd0 := u.digit_lt 0
  have hd1 := u.digit_lt 1
  have hd2 := u.digit_lt 2
  simp only [mem_triadicUnitCylinder_iff, hu, true_and, List.length_cons, List.length_nil]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁,
      Nat.mod_eq_of_lt hd₂] at h0 h1 h2
    omega
  · fin_cases k <;>
      simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁,
        Nat.mod_eq_of_lt hd₂] <;>
      omega

/-- Membership of a $3$-adic unit $u$ in the $4$-digit cylinder
$\mathbb{Z}_3^*[d_0, d_1, d_2, d_3]$ expressed as divisibility by $81$. -/
theorem mem_triadicUnitCylinder_four_iff {u : ℤ_[3]} (hu : IsUnit u)
    {d₀ d₁ d₂ d₃ : ℕ} (hd₀ : d₀ < 3) (hd₁ : d₁ < 3) (hd₂ : d₂ < 3) (hd₃ : d₃ < 3) :
    u ∈ triadicUnitCylinder [d₀, d₁, d₂, d₃] ↔
      (81 : ℤ_[3]) ∣ u - ((d₀ + 3 * d₁ + 9 * d₂ + 27 * d₃ : ℕ) : ℤ_[3]) := by
  have h81 : (81 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 4 := by norm_num
  have hlt : d₀ + 3 * d₁ + 9 * d₂ + 27 * d₃ < 3 ^ 4 := by omega
  rw [h81, ← PadicInt.toZModPow_eq_iff_dvd_sub 4, ← (ZMod.val_injective (3 ^ 4)).eq_iff,
    PadicInt.val_toZModPow_eq_appr, PadicInt.val_toZModPow_eq_appr,
    PadicInt.appr_natCast, Nat.mod_eq_of_lt hlt,
    PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hd0 := u.digit_lt 0
  have hd1 := u.digit_lt 1
  have hd2 := u.digit_lt 2
  have hd3 := u.digit_lt 3
  simp only [mem_triadicUnitCylinder_iff, hu, true_and, List.length_cons, List.length_nil]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    have h3 := h ⟨3, by decide⟩
    simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁,
      Nat.mod_eq_of_lt hd₂, Nat.mod_eq_of_lt hd₃] at h0 h1 h2 h3
    omega
  · fin_cases k <;>
      simp [-PadicInt.digit_zero, Nat.mod_eq_of_lt hd₀, Nat.mod_eq_of_lt hd₁,
        Nat.mod_eq_of_lt hd₂, Nat.mod_eq_of_lt hd₃] <;>
      omega

/-- Residue trichotomy modulo $3$ in $\mathbb{Z}_3$: every $z \in \mathbb{Z}_3$ satisfies
$3 \mid z$, $3 \mid z - 1$, or $3 \mid z - 2$. -/
theorem padicInt_mod_three_cases (z : ℤ_[3]) :
    (3 : ℤ_[3]) ∣ z ∨ (3 : ℤ_[3]) ∣ z - 1 ∨ (3 : ℤ_[3]) ∣ z - 2 := by
  have hd := z.digit_lt 0
  rcases (by omega : z.digit 0 = 0 ∨ z.digit 0 = 1 ∨ z.digit 0 = 2) with h | h | h
  · left
    simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 0 < 3)).mpr h
  · right
    left
    simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 1 < 3)).mpr h
  · right
    right
    simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 2 < 3)).mpr h

/-- $3$ does not divide $1$ in $\mathbb{Z}_3$. -/
theorem not_three_dvd_one : ¬ ((3 : ℤ_[3]) ∣ (1 : ℤ_[3])) := fun h ↦
  PadicInt.irreducible_p.not_isUnit (isUnit_of_dvd_one h)

/-- $3$ does not divide $2$ in $\mathbb{Z}_3$. -/
theorem not_three_dvd_two : ¬ ((3 : ℤ_[3]) ∣ (2 : ℤ_[3])) := fun ⟨k, hk⟩ ↦
  not_three_dvd_one ⟨1 - k, by linear_combination -hk⟩

/-- For every $a \in \mathbb{Q}_p$, the quadratic solution set
$\{x \in \mathbb{Q}_p \mid x^2 = a\}$ is finite. -/
theorem finite_sq_set {p : ℕ} [Fact p.Prime] (a : ℚ_[p]) :
    {x : ℚ_[p] | x ^ 2 = a}.Finite := by
  by_cases hex : ∃ x₀ : ℚ_[p], x₀ ^ 2 = a
  · obtain ⟨x₀, rfl⟩ := hex
    have hset : {x : ℚ_[p] | x ^ 2 = x₀ ^ 2} = {x₀, -x₀} := by
      ext x
      simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset]
    exact (Set.finite_singleton (-x₀)).insert x₀
  · have hset : {x : ℚ_[p] | x ^ 2 = a} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hex ⟨x, hx⟩
    rw [hset]
    exact Set.finite_empty

end TriadicHelpers

/-! ### Reduced integral cubic $w^2(w + 1) = r$ over $\mathbb{Z}_3$ -/

section IntegralCubic

/-- Solvability predicate for the reduced integral cubic $w^2(w + 1) = r$ on $r \in \mathbb{Z}_3$:
a root exists in $\mathbb{Z}_3$ if and only if $r \not\equiv 1 \pmod 3$. -/
def triadicCubicIntegralSolvable (r : ℚ_[3]) : Prop :=
  ¬ (r ≠ 0 ∧ r.valuation = 0 ∧ canonicalDigit r 0 = 1)

/-- Definitional unfolding of `triadicCubicIntegralSolvable`. -/
theorem triadicCubicIntegralSolvable_def (r : ℚ_[3]) :
    triadicCubicIntegralSolvable r ↔
      ¬ (r ≠ 0 ∧ r.valuation = 0 ∧ canonicalDigit r 0 = 1) := by rfl

@[simp, grind =]
theorem triadicCubicIntegralSolvable_iff {r : ℚ_[3]} :
    triadicCubicIntegralSolvable r ↔
      ¬ (r ≠ 0 ∧ r.valuation = 0 ∧ canonicalDigit r 0 = 1) := by rfl

/-- Exact root count in $\mathbb{Z}_3$ of $w^2(w + 1) = r$ for $r \in \mathbb{Z}_3$: $2$ at
$r = 0$, $0$ when $r \equiv 1 \pmod 3$, $1$ when $r \equiv 2 \pmod 3$, $3$ when $3 \mid r$ with
$r \neq 0$, $2 \mid v_3(r)$, and $r_0 = 1$, and $1$ otherwise. -/
noncomputable def triadicCubicIntegralCard (r : ℚ_[3]) : ℕ :=
  @ite ℕ (r = 0) (Classical.propDecidable _) 2
    (@ite ℕ (r.valuation = 0) (Classical.propDecidable _)
      (@ite ℕ (canonicalDigit r 0 = 1) (Classical.propDecidable _) 0 1)
      (@ite ℕ (Even r.valuation ∧ canonicalDigit r 0 = 1)
        (Classical.propDecidable _) 3 1))

/-- Definitional unfolding of `triadicCubicIntegralCard`. -/
theorem triadicCubicIntegralCard_def (r : ℚ_[3]) :
    triadicCubicIntegralCard r =
      @ite ℕ (r = 0) (Classical.propDecidable _) 2
        (@ite ℕ (r.valuation = 0) (Classical.propDecidable _)
          (@ite ℕ (canonicalDigit r 0 = 1) (Classical.propDecidable _) 0 1)
          (@ite ℕ (Even r.valuation ∧ canonicalDigit r 0 = 1)
            (Classical.propDecidable _) 3 1)) := by
  rfl

/-- `triadicCubicIntegralCard r` is nonzero if and only if `triadicCubicIntegralSolvable r`
holds. -/
theorem triadicCubicIntegralCard_ne_zero_iff (r : ℚ_[3]) :
    triadicCubicIntegralCard r ≠ 0 ↔ triadicCubicIntegralSolvable r := by
  classical
  rw [triadicCubicIntegralCard_def, triadicCubicIntegralSolvable_iff]
  split_ifs with h0 hv hd <;> simp_all

private lemma sq_mul_add_one_sub_one_not_dvd_three (w : ℤ_[3]) :
    ¬ ((3 : ℤ_[3]) ∣ w ^ 2 * (w + 1) - 1) := by
  rcases padicInt_mod_three_cases w with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · intro ⟨m, hm⟩
    have hw : w = 3 * k := sub_zero w ▸ hk
    rw [hw] at hm
    exact not_three_dvd_one ⟨9 * k ^ 3 + 3 * k ^ 2 - m, by linear_combination -hm⟩
  · intro ⟨m, hm⟩
    have hw : w = 1 + 3 * k := eq_add_of_sub_eq' hk
    rw [hw] at hm
    exact not_three_dvd_one ⟨-(9 * k ^ 3 + 12 * k ^ 2 + 5 * k - m), by linear_combination hm⟩
  · intro ⟨m, hm⟩
    have hw : w = 2 + 3 * k := eq_add_of_sub_eq' hk
    rw [hw] at hm
    exact not_three_dvd_one
      ⟨9 * k ^ 3 + 21 * k ^ 2 + 16 * k + 4 - m, by linear_combination -hm⟩

private lemma sq_mul_add_one_sub_two_dvd_three_imp (w : ℤ_[3])
    (h : (3 : ℤ_[3]) ∣ w ^ 2 * (w + 1) - 2) :
    (3 : ℤ_[3]) ∣ w - 1 := by
  rcases padicInt_mod_three_cases w with ⟨k, hk⟩ | h1 | ⟨k, hk⟩
  · exfalso
    obtain ⟨m, hm⟩ := h
    have hw : w = 3 * k := sub_zero w ▸ hk
    rw [hw] at hm
    exact not_three_dvd_two ⟨9 * k ^ 3 + 3 * k ^ 2 - m, by linear_combination -hm⟩
  · exact h1
  · exfalso
    obtain ⟨m, hm⟩ := h
    have hw : w = 2 + 3 * k := eq_add_of_sub_eq' hk
    rw [hw] at hm
    exact not_three_dvd_one
      ⟨-(9 * k ^ 3 + 21 * k ^ 2 + 16 * k + 3 - m), by linear_combination hm⟩

private lemma natCard_sq_mul_add_one_eq_of_eq_zero :
    Nat.card {w : ℤ_[3] | w ^ 2 * (w + 1) = 0} = 2 := by
  classical
  have hset : {w : ℤ_[3] | w ^ 2 * (w + 1) = 0} =
      (({0, -1} : Finset ℤ_[3]) : Set ℤ_[3]) := by
    ext w
    simp [mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair (by norm_num)]

private lemma natCard_sq_mul_add_one_eq_of_val_zero_digit_one {r : ℤ_[3]}
    (hd : r.digit 0 = 1) :
    Nat.card {w : ℤ_[3] | w ^ 2 * (w + 1) = r} = 0 := by
  have hdvd : (3 : ℤ_[3]) ∣ r - 1 := by
    simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 1 < 3)).mpr hd
  have hemp : IsEmpty {w : ℤ_[3] | w ^ 2 * (w + 1) = r} :=
    ⟨fun ⟨w, hw⟩ ↦ sq_mul_add_one_sub_one_not_dvd_three w (hw ▸ hdvd)⟩
  exact Nat.card_of_isEmpty

private lemma natCard_sq_mul_add_one_eq_of_val_zero_digit_two {r : ℤ_[3]}
    (hd : r.digit 0 = 2) :
    Nat.card {w : ℤ_[3] | w ^ 2 * (w + 1) = r} = 1 := by
  classical
  have hdvd : (3 : ℤ_[3]) ∣ r - 2 := by
    simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (by decide : 2 < 3)).mpr hd
  set P : Polynomial ℤ_[3] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C r
  have hPeval (z : ℤ_[3]) : P.aeval z = z ^ 2 * (z + 1) - r := by
    simp only [P, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hPderiv : P.derivative.aeval (1 : ℤ_[3]) = 5 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, Polynomial.derivative_C]
    simp only [Nat.cast_ofNat, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
  have h5 : ‖(5 : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hP1 : ‖P.aeval (1 : ℤ_[3])‖ < ‖P.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [hPderiv, h5, one_pow, hPeval, PadicInt.norm_lt_one_iff_dvd,
      show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨-k, by linear_combination -hk⟩
  obtain ⟨w₁, hw₁_root, -, -, hw₁_uniq⟩ := hensels_lemma hP1
  have hset : {w : ℤ_[3] | w ^ 2 * (w + 1) = r} = {w₁} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ hw₁_uniq w (by rw [hPeval, hw, sub_self]) ?_, fun h ↦ ?_⟩
    · rw [hPderiv, h5, PadicInt.norm_lt_one_iff_dvd, show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
      refine sq_mul_add_one_sub_two_dvd_three_imp w ?_
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by linear_combination hw + hk⟩
    · rw [h, ← sub_eq_zero, ← hPeval, hw₁_root]
  rw [hset, Nat.card_unique]

private lemma natCard_sq_mul_add_one_eq_of_three_dvd {r : ℤ_[3]} (hr0 : r ≠ 0)
    (hdvd : (3 : ℤ_[3]) ∣ r) :
    Nat.card {w : ℤ_[3] | w ^ 2 * (w + 1) = r} =
      @ite ℕ (Even (r : ℚ_[3]).valuation ∧ canonicalDigit (r : ℚ_[3]) 0 = 1)
        (Classical.propDecidable _) 3 1 := by
  classical
  set P : Polynomial ℤ_[3] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C r
  have hPeval (z : ℤ_[3]) : P.aeval z = z ^ 2 * (z + 1) - r := by
    simp only [P, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hPderiv : P.derivative.aeval (2 : ℤ_[3]) = 16 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X_pow, Polynomial.derivative_C]
    simp only [Nat.cast_ofNat, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
  have h16 : ‖(16 : ℤ_[3])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hP2 : ‖P.aeval (2 : ℤ_[3])‖ < ‖P.derivative.aeval (2 : ℤ_[3])‖ ^ 2 := by
    rw [hPderiv, h16, one_pow, hPeval, PadicInt.norm_lt_one_iff_dvd,
      show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨4 - k, by linear_combination -hk⟩
  obtain ⟨w₁, hw₁_root, hw₁_near, -, -⟩ := hensels_lemma hP2
  have hw₁_eq : w₁ ^ 2 * (w₁ + 1) = r := sub_eq_zero.mp (by rwa [hPeval] at hw₁_root)
  have hw₁_mod : (3 : ℤ_[3]) ∣ w₁ - 2 := by
    rw [hPderiv, h16, PadicInt.norm_lt_one_iff_dvd,
      show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num] at hw₁_near
    exact hw₁_near
  have hw₁_unit : IsUnit w₁ := by
    refine PadicInt.isUnit_iff.mpr ?_
    have h2u : ‖((2 : ℤ_[3]) : ℚ_[3])‖ = 1 := by
      rw [PadicInt.norm_coe]
      exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
    have hlt1 : ‖((w₁ - 2 : ℤ_[3]) : ℚ_[3])‖ < 1 := by
      rw [PadicInt.norm_coe, PadicInt.norm_lt_one_iff_dvd,
        show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num]
      exact hw₁_mod
    have hadd := norm_add_eq_max_of_ne (by linarith :
      ‖((2 : ℤ_[3]) : ℚ_[3])‖ ≠ ‖((w₁ - 2 : ℤ_[3]) : ℚ_[3])‖)
    rw [← PadicInt.coe_add, add_sub_cancel, PadicInt.norm_coe,
      max_eq_left (by linarith)] at hadd
    exact hadd.trans h2u
  have hw₁_ne_quad : w₁ ^ 2 + (w₁ + 1) * w₁ + w₁ * (w₁ + 1) ≠ 0 := by
    intro hq
    obtain ⟨k, hk⟩ := hw₁_mod
    have hw : w₁ = 2 + 3 * k := eq_add_of_sub_eq' hk
    rw [hw] at hq
    exact not_three_dvd_one ⟨-(9 * k ^ 2 + 14 * k + 5), by linear_combination hq⟩
  let Q : Set ℚ_[3] :=
    {x : ℚ_[3] | x ^ 2 + ((w₁ : ℚ_[3]) + 1) * x + (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1) = 0}
  have hequivQ : {w : ℤ_[3] | w ^ 2 * (w + 1) = r} ≃ Unit ⊕ Q :=
    { toFun := fun ⟨w, hw⟩ ↦
        if h : w = w₁ then Sum.inl ()
        else Sum.inr ⟨(w : ℚ_[3]), by
          have hfac : (w - w₁) * (w ^ 2 + (w₁ + 1) * w + w₁ * (w₁ + 1)) = 0 := by
            calc (w - w₁) * (w ^ 2 + (w₁ + 1) * w + w₁ * (w₁ + 1))
                = w ^ 2 * (w + 1) - w₁ ^ 2 * (w₁ + 1) := by ring
              _ = r - r := by rw [hw, hw₁_eq]
              _ = 0 := sub_self r
          have hq0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h)
          have hq_coe := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hq0
          rwa [PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul,
            PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_zero] at hq_coe⟩
      invFun := fun o ↦ match o with
        | Sum.inl () => ⟨w₁, hw₁_eq⟩
        | Sum.inr ⟨x, hx⟩ =>
          have hx_le : ‖x‖ ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have hle1 : ‖(w₁ : ℚ_[3]) + 1‖ ≤ 1 := by
              rw [← PadicInt.coe_one, ← PadicInt.coe_add, PadicInt.norm_coe]
              exact PadicInt.norm_le_one (w₁ + 1)
            have hle2 : ‖(w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1)‖ ≤ 1 := by
              rw [← PadicInt.coe_one, ← PadicInt.coe_add, ← PadicInt.coe_mul, PadicInt.norm_coe]
              exact PadicInt.norm_le_one (w₁ * (w₁ + 1))
            have h1 : ‖((w₁ : ℚ_[3]) + 1) * x‖ < ‖x ^ 2‖ := by
              rw [norm_mul, norm_pow, sq]
              calc ‖(w₁ : ℚ_[3]) + 1‖ * ‖x‖
                  ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
                _ = ‖x‖ := one_mul _
                _ < ‖x‖ * ‖x‖ := lt_mul_of_one_lt_left (by linarith) hgt
            have hx2 : 1 < ‖x ^ 2‖ := by
              rw [norm_pow]
              exact one_lt_pow₀ hgt two_ne_zero
            have h12 : ‖x ^ 2 + ((w₁ : ℚ_[3]) + 1) * x‖ = ‖x ^ 2‖ := by
              rw [norm_add_eq_max_of_ne h1.ne', max_eq_left h1.le]
            have hsum_ne : x ^ 2 + ((w₁ : ℚ_[3]) + 1) * x +
                (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1) ≠ 0 := by
              rw [← norm_ne_zero_iff, norm_add_eq_max_of_ne (by linarith), h12,
                max_eq_left (by linarith)]
              linarith
            exact hsum_ne hx
          ⟨Padic.lift x hx_le, by
            apply PadicInt.ext
            have hx' : x ^ 2 + ((w₁ : ℚ_[3]) + 1) * x +
                (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1) = 0 := hx
            have hw₁' : (w₁ : ℚ_[3]) ^ 2 * ((w₁ : ℚ_[3]) + 1) = (r : ℚ_[3]) := by
              have h := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hw₁_eq
              rwa [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add,
                PadicInt.coe_one] at h
            rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one,
              PadicInt.coe_lift]
            linear_combination (x - (w₁ : ℚ_[3])) * hx' + hw₁'⟩
      left_inv := fun ⟨w, _⟩ ↦ by
        dsimp only
        split_ifs with h
        · subst h
          rfl
        · exact Subtype.ext (PadicInt.coe_eta _)
      right_inv := fun o ↦ match o with
        | Sum.inl () => by
          dsimp only
          split_ifs with h
          · rfl
          · exact absurd rfl h
        | Sum.inr ⟨x, hx⟩ => by
          dsimp only
          split_ifs with heq
          · exfalso
            have hxeq : x = (w₁ : ℚ_[3]) :=
              (PadicInt.coe_lift _).symm.trans (congrArg ((↑) : ℤ_[3] → ℚ_[3]) heq)
            rw [hxeq] at hx
            apply hw₁_ne_quad
            apply PadicInt.ext
            rw [PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_mul,
              PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_zero]
            exact hx
          · exact congrArg Sum.inr (Subtype.ext rfl) }
  let Δ : ℚ_[3] := ((w₁ + 1) * (1 - 3 * w₁) : ℤ_[3])
  have hΔ_eq_coe : Δ = ((w₁ : ℚ_[3]) + 1) * (1 - 3 * (w₁ : ℚ_[3])) := by
    dsimp only [Δ]
    rw [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_sub,
      PadicInt.coe_one, PadicInt.coe_mul, padicInt_three_coe]
  have hequivSq : Q ≃ {s : ℚ_[3] | s ^ 2 = Δ} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨2 * x + ((w₁ : ℚ_[3]) + 1), by
        change (2 * x + ((w₁ : ℚ_[3]) + 1)) ^ 2 = Δ
        have hx' : x ^ 2 + ((w₁ : ℚ_[3]) + 1) * x +
            (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1) = 0 := hx
        rw [hΔ_eq_coe]
        linear_combination 4 * hx'⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨(s - ((w₁ : ℚ_[3]) + 1)) / 2, by
        change ((s - ((w₁ : ℚ_[3]) + 1)) / 2) ^ 2 +
            ((w₁ : ℚ_[3]) + 1) * ((s - ((w₁ : ℚ_[3]) + 1)) / 2) +
            (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1) = 0
        have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
        have h4 : (4 : ℚ_[3]) ≠ 0 := by norm_num
        apply mul_left_cancel₀ h4
        have hs' : s ^ 2 = Δ := hs
        rw [hΔ_eq_coe] at hs'
        calc 4 * (((s - ((w₁ : ℚ_[3]) + 1)) / 2) ^ 2 +
              ((w₁ : ℚ_[3]) + 1) * ((s - ((w₁ : ℚ_[3]) + 1)) / 2) +
              (w₁ : ℚ_[3]) * ((w₁ : ℚ_[3]) + 1))
            = s ^ 2 - ((w₁ : ℚ_[3]) + 1) * (1 - 3 * (w₁ : ℚ_[3])) := by field_simp; ring
          _ = 4 * 0 := by rw [hs', sub_self, mul_zero]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
        have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
        field_simp; ring)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by
        have h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
        field_simp; ring) }
  have h1m3 : IsUnit (1 - 3 * w₁) := by
    simpa [sub_eq_add_neg] using PadicInt.isUnit_one_add_of_dvd (p := 3) ⟨-w₁, by ring⟩
  have hΔ_eq : Δ * (w₁ : ℚ_[3]) ^ 2 = (r : ℚ_[3]) * ((1 - 3 * w₁ : ℤ_[3]) : ℚ_[3]) := by
    have hw₁' : (w₁ : ℚ_[3]) ^ 2 * ((w₁ : ℚ_[3]) + 1) = (r : ℚ_[3]) := by
      have h := congrArg ((↑) : ℤ_[3] → ℚ_[3]) hw₁_eq
      rwa [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one] at h
    rw [hΔ_eq_coe, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, padicInt_three_coe]
    linear_combination (1 - 3 * (w₁ : ℚ_[3])) * hw₁'
  have hr_q : (r : ℚ_[3]) ≠ 0 := PadicInt.coe_ne_zero.mpr hr0
  have hw₁_q : (w₁ : ℚ_[3]) ≠ 0 := PadicInt.coe_ne_zero.mpr hw₁_unit.ne_zero
  have h1m3_q : ((1 - 3 * w₁ : ℤ_[3]) : ℚ_[3]) ≠ 0 := PadicInt.coe_ne_zero.mpr h1m3.ne_zero
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦
    mul_ne_zero hr_q h1m3_q (by rw [h0, zero_mul] at hΔ_eq; exact hΔ_eq.symm)
  have hval_Δ : Δ.valuation = (r : ℚ_[3]).valuation := by
    have hv := congrArg Padic.valuation hΔ_eq
    rw [Padic.valuation_mul hΔ_ne (pow_ne_zero 2 hw₁_q), Padic.valuation_pow,
      Padic.valuation_mul hr_q h1m3_q,
      valuation_eq_zero_of_norm_eq_one hw₁_q (PadicInt.isUnit_iff.mp hw₁_unit),
      valuation_eq_zero_of_norm_eq_one h1m3_q (PadicInt.isUnit_iff.mp h1m3)] at hv
    omega
  have hup := congrArg unitPart hΔ_eq
  rw [unitPart_mul, unitPart_mul, sq, unitPart_mul, unitPart_coe_of_isUnit hw₁_unit,
    unitPart_coe_of_isUnit h1m3] at hup
  have hw1_mod3 : PadicInt.toZMod w₁ = 2 := by
    have h0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hw₁_mod
    rwa [map_sub, map_ofNat, sub_eq_zero] at h0
  have h1m3_mod3 : PadicInt.toZMod (1 - 3 * w₁) = 1 := by
    rw [map_sub, map_one, map_mul, map_ofNat, hw1_mod3]
    decide
  have hdig_Δ : canonicalDigit Δ 0 = canonicalDigit (r : ℚ_[3]) 0 := by
    have hmod : ((canonicalDigit Δ 0 : ℕ) : ZMod 3) =
        ((canonicalDigit (r : ℚ_[3]) 0 : ℕ) : ZMod 3) := by
      rw [natCast_canonicalDigit_zero, natCast_canonicalDigit_zero]
      have hm := congrArg PadicInt.toZMod hup
      rw [map_mul, map_mul, map_mul, hw1_mod3, h1m3_mod3] at hm
      have h41 : ((2 : ZMod 3) * 2) = 1 := by decide
      rw [h41, mul_one, mul_one] at hm
      exact hm
    have hval := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt (canonicalDigit_lt Δ 0),
      ZMod.val_natCast_of_lt (canonicalDigit_lt _ 0)] at hval
  have hsq_iff : (∃ s : ℚ_[3], s ^ 2 = Δ) ↔
      Even (r : ℚ_[3]).valuation ∧ canonicalDigit (r : ℚ_[3]) 0 = 1 := by
    rw [exists_sq_eq_iff hΔ_ne, hval_Δ, hdig_Δ]
    refine ⟨fun ⟨hev, h1, _⟩ ↦ ⟨hev, ?_⟩, fun ⟨hev, hd1⟩ ↦
      ⟨hev, fun _ ↦ by rw [hd1]; exact IsSquare.one, fun h32 ↦ absurd h32 (by decide)⟩⟩
    have hd_lt := canonicalDigit_lt (r : ℚ_[3]) 0
    have hd_ne := canonicalDigit_zero_ne_zero hr_q
    rcases (by omega : canonicalDigit (r : ℚ_[3]) 0 = 1 ∨
      canonicalDigit (r : ℚ_[3]) 0 = 2) with hd1 | hd2
    · exact hd1
    · exfalso
      obtain ⟨c, hc⟩ := h1 (by decide)
      rw [hd2] at hc
      fin_cases c <;> revert hc <;> decide
  have : Finite {s : ℚ_[3] | s ^ 2 = Δ} := (finite_sq_set Δ).to_subtype
  have : Finite Q := Finite.of_equiv _ hequivSq.symm
  rw [Nat.card_congr hequivQ, Nat.card_sum, Nat.card_unique, Nat.card_congr hequivSq,
    natCard_sq_eq hΔ_ne]
  by_cases h1 : ∃ s : ℚ_[3], s ^ 2 = Δ
  · have h2 := hsq_iff.mp h1
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h1 h,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h2 h]
  · have h2 : ¬ (Even (r : ℚ_[3]).valuation ∧ canonicalDigit (r : ℚ_[3]) 0 = 1) :=
      fun h ↦ h1 (hsq_iff.mpr h)
    rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h h1,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h h2]

/-- For every $r \in \mathbb{Z}_3$, the number of roots $w \in \mathbb{Z}_3$ of
$w^2(w + 1) = r$ equals `triadicCubicIntegralCard (r : ℚ_[3])`. -/
theorem natCard_sq_mul_add_one_eq (r : ℤ_[3]) :
    Nat.card {w : ℤ_[3] | w ^ 2 * (w + 1) = r} = triadicCubicIntegralCard (r : ℚ_[3]) := by
  classical
  rw [triadicCubicIntegralCard_def]
  set q : ℚ_[3] := (r : ℚ_[3])
  by_cases hr0 : r = 0
  · subst hr0
    have hq0 : q = 0 := PadicInt.coe_zero
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hq0 h]
    exact natCard_sq_mul_add_one_eq_of_eq_zero
  have hrq : q ≠ 0 := PadicInt.coe_ne_zero.mpr hr0
  rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hrq]
  by_cases hv0 : q.valuation = 0
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hv0 h]
    have hnorm : ‖r‖ = 1 := by
      rw [← PadicInt.norm_coe]
      exact (norm_three_eq_zpow_iff hrq (k := 0)).mpr (by simpa using hv0)
    have hru : IsUnit r := PadicInt.isUnit_iff.mpr hnorm
    have hdig_eq : canonicalDigit q 0 = r.digit 0 :=
      canonicalDigit_coe_of_isUnit hru 0
    by_cases hd1 : canonicalDigit q 0 = 1
    · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hd1 h]
      exact natCard_sq_mul_add_one_eq_of_val_zero_digit_one (hdig_eq ▸ hd1)
    · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hd1]
      have hd_lt := r.digit_lt 0
      have hd_ne : r.digit 0 ≠ 0 := fun h0 ↦ by
        have hdvd : (3 : ℤ_[3]) ∣ r := by
          simpa using (three_dvd_sub_natCast_iff_digit_zero_eq (z := r) (d := 0)
            (by decide : 0 < 3)).mpr h0
        exact PadicInt.not_isUnit_iff_dvd.mpr hdvd hru
      have hd2 : r.digit 0 = 2 := by
        rw [hdig_eq] at hd1
        omega
      exact natCard_sq_mul_add_one_eq_of_val_zero_digit_two hd2
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hv0]
    have hge : 0 ≤ q.valuation :=
      (norm_three_le_zpow_iff hrq (k := 0)).mp (by
        dsimp only [q]
        rw [PadicInt.norm_coe, zpow_zero]
        exact PadicInt.norm_le_one r)
    have hlt : ‖r‖ < 1 := by
      rw [← PadicInt.norm_coe]
      change ‖q‖ < 1
      simpa using (norm_three_lt_zpow_iff hrq (k := 0)).mpr (by omega)
    have hdvd : (3 : ℤ_[3]) ∣ r := by
      rw [PadicInt.norm_lt_one_iff_dvd, show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num] at hlt
      exact hlt
    exact natCard_sq_mul_add_one_eq_of_three_dvd hr0 hdvd

end IntegralCubic

end Papers.arxiv_2207_04379
