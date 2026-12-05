module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
   "On function SX of additive complements", arXiv:2210.09680 (2022-10-18),
   https://arxiv.org/abs/2210.09680. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_09680.TheoremFour
public import Papers.arxiv_2210_09680.TheoremOne
public import Papers.arxiv_2210_09680.TheoremTwo

/-!
# Open Research Problems and Joint Intended-Domain Verification

Formalization of the two open problems posed at the end of Section 1 of Fang–Sándor,
*On function $SX$ of additive complements* (`arXiv:2210.09680v1`,
`main.tex`, lines 310–316), together with the verified special case
of Problem 2 for perfect additive complements and an end-to-end instantiation of the subcritical
theorems on the concrete `δ = 1 / 50` witness.

## Main declarations

- `Papers.arxiv_2210_09680.problemOneProp`, `Papers.arxiv_2210_09680.problemOneProp_def`:
  Open Problem 1 asking whether for every `δ > 0` there exist additive complements `A, B ⊆ ℕ`
  with `limsup_{x → ∞} A(x) B(x) / x ≤ 1 + δ` and
  `0 < liminf_{x → ∞} log(min(A(x), B(x))) / log x`.
- `Papers.arxiv_2210_09680.problemTwoProp`, `Papers.arxiv_2210_09680.problemTwoProp_def`:
  Open Problem 2 asking whether every additive complement pair `(A, B)` satisfies
  `4.5 ^ (1 / 4) ≤ SX(A, B)`.
- `Papers.arxiv_2210_09680.problemTwoProp_of_isPerfectAdditiveComplement`:
  verification of the inequality in `problemTwoProp` for all perfect additive complements.
- `Papers.arxiv_2210_09680.subcritical_witness_joint_verification`:
  joint intended-domain sanity check applying Theorem 1, Corollary 1, Corollary 2, and Theorem 2
  to the concrete witness `A = {0, 1}`, `B = {n : ℕ | n % 2 = 0 ∨ n % 100 = 1}` (`δ = 1 / 50`).

## Source correspondence

- `main.tex` (`arXiv:2210.09680v1`):
  - Problem 1 (lines 310–312): `problemOneProp`, `problemOneProp_def`.
  - Problem 2 (lines 314–316): `problemTwoProp`, `problemTwoProp_def`,
    `problemTwoProp_of_isPerfectAdditiveComplement`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09680

section OpenProblems

/-- **Open Problem 1** (`main.tex`, lines 310–312): for every
`δ > 0`, do there exist additive complements `A, B ⊆ ℕ` with `limsup_{x → ∞} A(x) B(x) / x ≤ 1 + δ`
and `0 < liminf_{x → ∞} log(min(A(x), B(x))) / log x`? -/
def problemOneProp : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A B : Set ℕ, A.IsAdditiveComplement B ∧
    Filter.limsup (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
      Filter.atTop ≤ ((1 + δ : ℝ) : EReal) ∧
    (0 : EReal) < Filter.liminf
      (fun x : ℝ ↦
        ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
      Filter.atTop

/-- Definitional unfolding of `problemOneProp`. -/
theorem problemOneProp_def :
    problemOneProp =
      (∀ δ : ℝ, 0 < δ → ∃ A B : Set ℕ, A.IsAdditiveComplement B ∧
        Filter.limsup (fun x : ℝ ↦ (((A.realCount x * B.realCount x : ℝ) / x : ℝ) : EReal))
          Filter.atTop ≤ ((1 + δ : ℝ) : EReal) ∧
        (0 : EReal) < Filter.liminf
          (fun x : ℝ ↦
            ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
          Filter.atTop) := rfl

/-- **Open Problem 2** (`main.tex`, lines 314–316): does every
additive complement pair `(A, B)` satisfy `(4.5 : ℝ) ^ (1 / 4 : ℝ) ≤ sxValue A B`? -/
def problemTwoProp : Prop :=
  ∀ A B : Set ℕ, A.IsAdditiveComplement B →
    (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) ≤ sxValue A B

/-- Definitional unfolding of `problemTwoProp`. -/
theorem problemTwoProp_def :
    problemTwoProp =
      (∀ A B : Set ℕ, A.IsAdditiveComplement B →
        (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) ≤ sxValue A B) := rfl

/-- Verified special case of Problem 2 for all perfect additive complements `(A, B)`. -/
theorem problemTwoProp_of_isPerfectAdditiveComplement {A B : Set ℕ}
    (hAB : A.IsPerfectAdditiveComplement B) :
    (((4.5 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : EReal) ≤ sxValue A B :=
  fourthRoot_four_point_five_le_sxValue hAB

/-- Joint intended-domain verification applying Theorem 1, Corollary 1, Corollary 2, and Theorem 2
to the concrete additive complement `A = {0, 1}` and `B = {n : ℕ | n % 2 = 0 ∨ n % 100 = 1}`
at subcritical density excess `δ = 1 / 50 ∈ (0, constC0)`. -/
theorem subcritical_witness_joint_verification :
    let A : Set ℕ := {0, 1}
    let B : Set ℕ := {n : ℕ | n % 2 = 0 ∨ n % 100 = 1}
    A.IsAdditiveComplement B ∧
      Filter.limsup
        (fun x : ℝ ↦
          ((Real.log (min (A.realCount x) (B.realCount x) : ℝ) / Real.log x : ℝ) : EReal))
        Filter.atTop ≤ (fDelta (1 / 50) : EReal) ∧
      Filter.Tendsto (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun x : ℝ ↦ (max (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop Filter.atTop ∧
      ((Real.sqrt (1 + constC0) : ℝ) : EReal) ≤ sxValue A B := by
  obtain ⟨hAB, h0, hlt, _, hlim⟩ := isAdditiveComplement_witness_delta_one_fiftieth
  have hlim_lt :
      Filter.limsup
        (fun x : ℝ ↦ (((({0, 1} : Set ℕ).realCount x *
          ({n : ℕ | n % 2 = 0 ∨ n % 100 = 1} : Set ℕ).realCount x : ℝ) / x : ℝ) : EReal))
        Filter.atTop < ((1 + constC0 : ℝ) : EReal) := by
    rw [hlim]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact ⟨hAB,
    limsup_log_min_div_log_le_fDelta hAB h0.le hlt hlim,
    tendsto_min_div_sqrt_zero hAB hlim_lt,
    tendsto_max_div_sqrt_atTop hAB hlim_lt,
    sqrt_one_add_constC0_le_sxValue hAB⟩

end OpenProblems

end Papers.arxiv_2210_09680
