module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2208_10088.QuadricPencil

/-!
# Complete Table 4 Verification, Infinitude Proofs, and Section 7 Final Remarks

This module formalizes the complete $43$-row Table 4 of Tomita and Couto (`arXiv:2208.10088v1`,
lines 355–416), proves that every row is a primitive nonzero integer solution of
$n(x^4 + y^4) = z^4 + w^4$ within the search domain ($0 < n < 1000$, $0 < x, y, z, w < 50000$,
$n \equiv 1, 2, 8, 9 \pmod{16}$), proves that every row admits infinitely many primitive integer
solutions via quadric-pencil Nagell–Lutz elliptic-curve certificates (`QuadricPencil.lean`, while
`Richmond.lean` independently formalizes the Section 6 tangent-plane derivation and Richmond's
(1944) degree-$9$ transformation), and formalizes the Section 7 final remarks (lines 422–427).

## Main declarations

- `Papers.arxiv_2208_10088.table4Solutions`, `Papers.arxiv_2208_10088.table4Solutions_def`,
  `Papers.arxiv_2208_10088.table4Solutions_length`,
  `Papers.arxiv_2208_10088.table4Solutions_spec`:
  all $43$ rows of Table 4 and joint verification of primitivity, range bounds, and
  congruence classes modulo $16$.
- `Papers.arxiv_2208_10088.table4_n97_hasInfinitelyManySolutions`,
  `Papers.arxiv_2208_10088.table4_all_infinitelyManySolutions`:
  infinitude of primitive integer solutions for $n = 97$ and all $43$ rows of Table 4.
- `Papers.arxiv_2208_10088.section7_example_two_to_eight`,
  `Papers.arxiv_2208_10088.section7_not_form_m4_add_n4_div_two`:
  Section 7 scaling example linking $n = 2$ and $n = 8 = 2^3$, and proof that none of
  $34, 40, 50, 65, 73, 89$ is of the form $(m^4 + n^4) / 2$ over $\mathbb{Z}$.

## Source correspondence

* Section 6 (`main.tex`, lines 349–416):
  All $43$ rows of Table 4 (`table4Solutions`, `table4Solutions_spec`), infinitude for $n = 97$
  (`table4_n97_hasInfinitelyManySolutions`), and infinitude for all Table 4 entries
  (`table4_all_infinitelyManySolutions`).
* Section 7 (`main.tex`, lines 422–427):
  The $2^3 = 8$ scaling relation (`section7_example_two_to_eight`) and impossibility of
  $2n = a^4 + b^4$ for $n \in \{34, 40, 50, 65, 73, 89\}$
  (`section7_not_form_m4_add_n4_div_two`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Complete Table 4 entries and joint specification -/

/-- All $43$ solutions $(n, x, y, z, w)$ of $n(x^4 + y^4) = z^4 + w^4$ listed in the
search table. -/
@[expose] def table4Solutions : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [
    (2, 7, 20, 21, 19),
    (8, 19, 21, 40, 14),
    (17, 5, 6, 13, 8),
    (41, 1, 1, 3, 1),
    (82, 219, 320, 1011, 247),
    (97, 10, 37, 112, 71),
    (113, 1, 2, 6, 5),
    (136, 1, 1, 4, 2),
    (137, 29, 5, 99, 31),
    (146, 1, 2, 7, 3),
    (178, 1, 2, 7, 5),
    (193, 18, 43, 159, 80),
    (226, 1, 8, 31, 7),
    (241, 1, 2, 8, 1),
    (257, 4, 15, 52, 49),
    (313, 1, 1, 5, 1),
    (328, 7, 3, 30, 8),
    (337, 15, 34, 147, 26),
    (353, 1, 1, 5, 3),
    (386, 1, 2, 9, 1),
    (401, 1, 2, 9, 4),
    (433, 8, 13, 53, 50),
    (466, 2, 43, 181, 151),
    (482, 5, 6, 31, 7),
    (521, 9, 1, 43, 1),
    (562, 10, 11, 61, 7),
    (577, 175, 188, 929, 848),
    (578, 24, 37, 187, 85),
    (593, 1, 2, 10, 3),
    (626, 16, 29, 141, 97),
    (641, 16, 19, 97, 78),
    (673, 161, 26, 820, 139),
    (706, 17, 28, 149, 13),
    (712, 15, 13, 86, 36),
    (761, 7, 3, 37, 11),
    (776, 1, 1, 6, 4),
    (802, 1, 10, 53, 19),
    (857, 7, 5, 39, 23),
    (866, 1, 2, 11, 3),
    (881, 7, 31, 169, 9),
    (898, 1, 2, 11, 5),
    (953, 2041, 2021, 12975, 7999),
    (977, 3, 10, 56, 11)
  ]

/-- Unfolding lemma for `table4Solutions`. -/
theorem table4Solutions_def :
    table4Solutions =
      [
        (2, 7, 20, 21, 19),
        (8, 19, 21, 40, 14),
        (17, 5, 6, 13, 8),
        (41, 1, 1, 3, 1),
        (82, 219, 320, 1011, 247),
        (97, 10, 37, 112, 71),
        (113, 1, 2, 6, 5),
        (136, 1, 1, 4, 2),
        (137, 29, 5, 99, 31),
        (146, 1, 2, 7, 3),
        (178, 1, 2, 7, 5),
        (193, 18, 43, 159, 80),
        (226, 1, 8, 31, 7),
        (241, 1, 2, 8, 1),
        (257, 4, 15, 52, 49),
        (313, 1, 1, 5, 1),
        (328, 7, 3, 30, 8),
        (337, 15, 34, 147, 26),
        (353, 1, 1, 5, 3),
        (386, 1, 2, 9, 1),
        (401, 1, 2, 9, 4),
        (433, 8, 13, 53, 50),
        (466, 2, 43, 181, 151),
        (482, 5, 6, 31, 7),
        (521, 9, 1, 43, 1),
        (562, 10, 11, 61, 7),
        (577, 175, 188, 929, 848),
        (578, 24, 37, 187, 85),
        (593, 1, 2, 10, 3),
        (626, 16, 29, 141, 97),
        (641, 16, 19, 97, 78),
        (673, 161, 26, 820, 139),
        (706, 17, 28, 149, 13),
        (712, 15, 13, 86, 36),
        (761, 7, 3, 37, 11),
        (776, 1, 1, 6, 4),
        (802, 1, 10, 53, 19),
        (857, 7, 5, 39, 23),
        (866, 1, 2, 11, 3),
        (881, 7, 31, 169, 9),
        (898, 1, 2, 11, 5),
        (953, 2041, 2021, 12975, 7999),
        (977, 3, 10, 56, 11)
      ] :=
  rfl

/-- `table4Solutions` contains exactly $43$ rows. -/
theorem table4Solutions_length : table4Solutions.length = 43 := rfl

/-- Every row $(n, x, y, z, w)$ in `table4Solutions` is a primitive nonzero integer solution of
$n(x^4 + y^4) = z^4 + w^4$ satisfying $0 < n < 1000$, $0 < x, y, z, w < 50000$, and
$n \equiv 1, 2, 8, 9 \pmod{16}$. -/
theorem table4Solutions_spec :
    ∀ row ∈ table4Solutions,
      let (n, x, y, z, w) := row
      IsPrimitiveFourthPowerSol n x y z w ∧
        (0 < n ∧ n < 1000) ∧
        (0 < x ∧ x < 50000) ∧ (0 < y ∧ y < 50000) ∧
        (0 < z ∧ z < 50000) ∧ (0 < w ∧ w < 50000) ∧
        (n % 16 = 1 ∨ n % 16 = 2 ∨ n % 16 = 8 ∨ n % 16 = 9) := by
  intro ⟨n, x, y, z, w⟩ hmem
  simp only [table4Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
    norm_num

/-! ### Nagell–Lutz certificate helpers for Table 4 rows -/

private theorem table4_cert_two (n a b x₀ y₀ z₀ w₀ : ℤ) (d : ℕ)
    (a₁₀ a₂₀ a₃₀ a₄₀ : ℤ) (ℓ₂ x₂ y₂ : ℚ) (num : ℤ) (den : ℕ)
    (hn : a ^ 2 + b ^ 2 = n)
    (hsol : n * (x₀ ^ 4 + y₀ ^ 4) = z₀ ^ 4 + w₀ ^ 4)
    (hside :
      have P₂ : ℚ := (z₀ : ℚ) ^ 2 + (w₀ : ℚ) ^ 2 +
        ((a : ℚ) + b) * (x₀ : ℚ) ^ 2 + ((a : ℚ) - b) * (y₀ : ℚ) ^ 2
      have Q₂ : ℚ := (b : ℚ) * (x₀ : ℚ) ^ 2 + (w₀ : ℚ) ^ 2 + (a : ℚ) * (y₀ : ℚ) ^ 2
      have t : ℚ := -Q₂ / P₂
      have α : ℚ := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
      have β : ℚ := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
      have cA : ℚ := 2 * (a : ℚ) * t + ((a : ℚ) + b)
      have cB : ℚ := -2 * (b : ℚ) * t + ((a : ℚ) - b)
      have cC : ℚ := 2 * t + 1
      have qa : ℚ := α ^ 2 * (cA * (x₀ : ℚ) ^ 2 + cB * (y₀ : ℚ) ^ 2 + cC * (w₀ : ℚ) ^ 2)
      have qb : ℚ := 4 * α * (x₀ : ℚ) * (y₀ : ℚ) * (β * cA - α * cB)
      have qc : ℚ := 2 * (2 * β ^ 2 * cA * (y₀ : ℚ) ^ 2 - α * β * cA * (x₀ : ℚ) ^ 2 +
        2 * α ^ 2 * cB * (x₀ : ℚ) ^ 2 - α * β * cB * (y₀ : ℚ) ^ 2 +
        α * β * cC * (w₀ : ℚ) ^ 2)
      have qd : ℚ := 4 * β * (x₀ : ℚ) * (y₀ : ℚ) * (α * cB - β * cA)
      have qbase : ℚ := β * (z₀ : ℚ)
      have wa₁ : ℚ := qd / qbase
      have wa₂ : ℚ := qc - qd ^ 2 / (4 * qbase ^ 2)
      have wa₃ : ℚ := 2 * qbase * qb
      have wa₄ : ℚ := -4 * qbase ^ 2 * qa
      have wa₆ : ℚ := wa₂ * wa₄
      have wb₂ : ℚ := wa₁ ^ 2 + 4 * wa₂
      have wb₄ : ℚ := 2 * wa₄ + wa₁ * wa₃
      have wb₆ : ℚ := wa₃ ^ 2 + 4 * wa₆
      have wb₈ : ℚ := wa₁ ^ 2 * wa₆ + 4 * wa₂ * wa₆ - wa₁ * wa₃ * wa₄ + wa₂ * wa₃ ^ 2 - wa₄ ^ 2
      have x₁ : ℚ := -wa₂
      have y₁ : ℚ := wa₁ * wa₂ - wa₃
      have negY₁ : ℚ := -y₁ - wa₁ * x₁ - wa₃
      (x₀ : ℚ) ≠ 0 ∧ (y₀ : ℚ) ≠ 0 ∧ (z₀ : ℚ) ≠ 0 ∧ (w₀ : ℚ) ≠ 0 ∧
        P₂ ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < d ∧
        -wb₂ ^ 2 * wb₈ - 8 * wb₄ ^ 3 - 27 * wb₆ ^ 2 + 9 * wb₂ * wb₄ * wb₆ ≠ 0 ∧
        (a₁₀ : ℚ) = (d : ℚ) * wa₁ ∧
        (a₂₀ : ℚ) = (d : ℚ) ^ 2 * wa₂ ∧
        (a₃₀ : ℚ) = (d : ℚ) ^ 3 * wa₃ ∧
        (a₄₀ : ℚ) = (d : ℚ) ^ 4 * wa₄ ∧
        y₁ ≠ negY₁ ∧
        ℓ₂ * (y₁ - negY₁) =
          3 * x₁ ^ 2 + 2 * wa₂ * x₁ + wa₄ - wa₁ * y₁ ∧
        x₂ = ℓ₂ ^ 2 + wa₁ * ℓ₂ - wa₂ - x₁ - x₁ ∧
        y₂ = -(ℓ₂ + wa₁) * x₂ - (y₁ - ℓ₂ * x₁) - wa₃ ∧
        1 < den ∧ Nat.gcd num.natAbs den = 1 ∧
        4 * ((d : ℚ) ^ 2 * x₂) = (num : ℚ) / (den : ℚ)) :
    HasInfinitelyManySolutions n := by
  dsimp only at hside
  rw [← hn]
  refine hasInfinitelyManySolutions_of_seed_two a b (x₀ : ℚ) (y₀ : ℚ) (z₀ : ℚ) (w₀ : ℚ)
    d a₁₀ a₂₀ a₃₀ a₄₀ ℓ₂ x₂ y₂ num den ?_ hside
  rw [isRationalFourthPowerSumEq_iff]
  have hsol' : (a ^ 2 + b ^ 2) * (x₀ ^ 4 + y₀ ^ 4) = z₀ ^ 4 + w₀ ^ 4 := by rwa [hn]
  exact_mod_cast hsol'

private theorem table4_cert_three (n a b x₀ y₀ z₀ w₀ : ℤ) (d : ℕ)
    (a₁₀ a₂₀ a₃₀ a₄₀ : ℤ) (ℓ₂ x₂ y₂ ℓ₃ x₃ y₃ : ℚ) (num : ℤ) (den : ℕ)
    (hn : a ^ 2 + b ^ 2 = n)
    (hsol : n * (x₀ ^ 4 + y₀ ^ 4) = z₀ ^ 4 + w₀ ^ 4)
    (hside :
      have P₂ : ℚ := (z₀ : ℚ) ^ 2 + (w₀ : ℚ) ^ 2 +
        ((a : ℚ) + b) * (x₀ : ℚ) ^ 2 + ((a : ℚ) - b) * (y₀ : ℚ) ^ 2
      have Q₂ : ℚ := (b : ℚ) * (x₀ : ℚ) ^ 2 + (w₀ : ℚ) ^ 2 + (a : ℚ) * (y₀ : ℚ) ^ 2
      have t : ℚ := -Q₂ / P₂
      have α : ℚ := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
      have β : ℚ := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
      have cA : ℚ := 2 * (a : ℚ) * t + ((a : ℚ) + b)
      have cB : ℚ := -2 * (b : ℚ) * t + ((a : ℚ) - b)
      have cC : ℚ := 2 * t + 1
      have qa : ℚ := α ^ 2 * (cA * (x₀ : ℚ) ^ 2 + cB * (y₀ : ℚ) ^ 2 + cC * (w₀ : ℚ) ^ 2)
      have qb : ℚ := 4 * α * (x₀ : ℚ) * (y₀ : ℚ) * (β * cA - α * cB)
      have qc : ℚ := 2 * (2 * β ^ 2 * cA * (y₀ : ℚ) ^ 2 - α * β * cA * (x₀ : ℚ) ^ 2 +
        2 * α ^ 2 * cB * (x₀ : ℚ) ^ 2 - α * β * cB * (y₀ : ℚ) ^ 2 +
        α * β * cC * (w₀ : ℚ) ^ 2)
      have qd : ℚ := 4 * β * (x₀ : ℚ) * (y₀ : ℚ) * (α * cB - β * cA)
      have qbase : ℚ := β * (z₀ : ℚ)
      have wa₁ : ℚ := qd / qbase
      have wa₂ : ℚ := qc - qd ^ 2 / (4 * qbase ^ 2)
      have wa₃ : ℚ := 2 * qbase * qb
      have wa₄ : ℚ := -4 * qbase ^ 2 * qa
      have wa₆ : ℚ := wa₂ * wa₄
      have wb₂ : ℚ := wa₁ ^ 2 + 4 * wa₂
      have wb₄ : ℚ := 2 * wa₄ + wa₁ * wa₃
      have wb₆ : ℚ := wa₃ ^ 2 + 4 * wa₆
      have wb₈ : ℚ := wa₁ ^ 2 * wa₆ + 4 * wa₂ * wa₆ - wa₁ * wa₃ * wa₄ + wa₂ * wa₃ ^ 2 - wa₄ ^ 2
      have x₁ : ℚ := -wa₂
      have y₁ : ℚ := wa₁ * wa₂ - wa₃
      have negY₁ : ℚ := -y₁ - wa₁ * x₁ - wa₃
      (x₀ : ℚ) ≠ 0 ∧ (y₀ : ℚ) ≠ 0 ∧ (z₀ : ℚ) ≠ 0 ∧ (w₀ : ℚ) ≠ 0 ∧
        P₂ ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < d ∧
        -wb₂ ^ 2 * wb₈ - 8 * wb₄ ^ 3 - 27 * wb₆ ^ 2 + 9 * wb₂ * wb₄ * wb₆ ≠ 0 ∧
        (a₁₀ : ℚ) = (d : ℚ) * wa₁ ∧
        (a₂₀ : ℚ) = (d : ℚ) ^ 2 * wa₂ ∧
        (a₃₀ : ℚ) = (d : ℚ) ^ 3 * wa₃ ∧
        (a₄₀ : ℚ) = (d : ℚ) ^ 4 * wa₄ ∧
        y₁ ≠ negY₁ ∧
        ℓ₂ * (y₁ - negY₁) =
          3 * x₁ ^ 2 + 2 * wa₂ * x₁ + wa₄ - wa₁ * y₁ ∧
        x₂ = ℓ₂ ^ 2 + wa₁ * ℓ₂ - wa₂ - x₁ - x₁ ∧
        y₂ = -(ℓ₂ + wa₁) * x₂ - (y₁ - ℓ₂ * x₁) - wa₃ ∧
        x₂ ≠ x₁ ∧
        ℓ₃ * (x₂ - x₁) = y₂ - y₁ ∧
        x₃ = ℓ₃ ^ 2 + wa₁ * ℓ₃ - wa₂ - x₂ - x₁ ∧
        y₃ = -(ℓ₃ + wa₁) * x₃ - (y₂ - ℓ₃ * x₂) - wa₃ ∧
        1 < den ∧ Nat.gcd num.natAbs den = 1 ∧
        4 * ((d : ℚ) ^ 2 * x₃) = (num : ℚ) / (den : ℚ)) :
    HasInfinitelyManySolutions n := by
  dsimp only at hside
  rw [← hn]
  refine hasInfinitelyManySolutions_of_seed_three a b (x₀ : ℚ) (y₀ : ℚ) (z₀ : ℚ) (w₀ : ℚ)
    d a₁₀ a₂₀ a₃₀ a₄₀ ℓ₂ x₂ y₂ ℓ₃ x₃ y₃ num den ?_ hside
  rw [isRationalFourthPowerSumEq_iff]
  have hsol' : (a ^ 2 + b ^ 2) * (x₀ ^ 4 + y₀ ^ 4) = z₀ ^ 4 + w₀ ^ 4 := by rwa [hn]
  exact_mod_cast hsol'

/-! ### Infinitude certificates for every row of Table 4 -/

/-- Infinitude of primitive integer solutions for $n = 17$. -/
private theorem table4_n17_inf : HasInfinitelyManySolutions 17 :=
  table4_cert_two 17 1 4 5 6 13 8 325 (-34680) 84972936 (-2290025549760)
    (-4360361315113024) (454886 / 4875) (-10591513604 / 23765625)
    (556958407396744 / 115857421875) (-42366054416) 225 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 41$. -/
private theorem table4_n41_inf : HasInfinitelyManySolutions 41 :=
  table4_cert_three 41 4 5 1 1 3 1 243 (-6724) 5580920 (-36621862560) (-29663708673600)
    (5084 / 243) (-2756840 / 59049) (1543830400 / 4782969) (41164 / 5103)
    (-2902280120 / 26040609) (-44127083776000 / 132885227727) (-11609120480) 441
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 82$. -/
private theorem table4_n82_inf : HasInfinitelyManySolutions 82 :=
  table4_cert_two 82 1 9 219 320 1011 247 1823860850 (-28213073451520)
    89243306452955947486394566 (-2500014197370034096126890324611370071040)
    (-7852069788924755420816146506956381988029548771673604) (10889275710996633 / 906497648000)
    (-26668664296442328512022177673647599 / 1815219210697435975936000000)
    (3244240137590609729140059845363177141631567891299449 /
      77338121419777181135378724130816000000000) (-26668664296442328512022177673647599)
    136422400 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $97(x^4 + y^4) = z^4 + w^4$ from the
seed $(10, 37, 112, 71)$. -/
theorem table4_n97_hasInfinitelyManySolutions : HasInfinitelyManySolutions 97 :=
  table4_cert_two 97 4 9 10 37 112 71 41417600 (-47878731490) (-1302096046724999556129)
    47122524792528363330014815518720 (-968661038805087336880192878503915195203584)
    (35383344774541 / 15324512000) (446903563076398493899147281 / 234840668038144000000)
    (-4746505904578286549928642165544743273621 / 3598818635438554185728000000000)
    446903563076398493899147281 34225 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 113$. -/
private theorem table4_n113_inf : HasInfinitelyManySolutions 113 :=
  table4_cert_three 113 7 8 1 2 6 5 1944 (-217073) (-10988337412) 1214183696652576
    (-31286514114780447744) (293461 / 1944) (714285091 / 236196) (-700579880689 / 153055008)
    (-8209789 / 5832) (2270129654819 / 1062882) (10044126176953106875 / 3099363912)
    290576595816832 9 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 136$. -/
private theorem table4_n136_inf : HasInfinitelyManySolutions 136 :=
  table4_cert_three 136 6 10 1 1 4 2 8 (-578) 39015 (-20045040) (-1202702400) (901 / 16)
    (-73695 / 256) (21003075 / 4096) (9469 / 304) (-22927815 / 23104) (-13812285375 / 877952)
    (-91711260) 361 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 137$. -/
private theorem table4_n137_inf : HasInfinitelyManySolutions 137 :=
  table4_cert_two 137 4 11 29 5 99 31 8019 (-3257860) 5685634572296
    (-18173558748087277920) (-31118246992518811194129984) (-28945876 / 1162755)
    (134052064299807976 / 1351999190025) (42378319229864020469944192 / 524014606065839625)
    536208257199231904 21025 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 146$. -/
private theorem table4_n146_inf : HasInfinitelyManySolutions 146 :=
  table4_cert_three 146 5 11 1 2 7 3 175 (-19856) 13660790 (-254103784480)
    (-163771655128900) (37047 / 350) (-8817419 / 24500) (1125276529 / 1715000) (3648401 / 81550)
    (-902700043102 / 332520125) (-84557696968457856 / 542340323875) (-18054000862040) 54289
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 178$. -/
private theorem table4_n178_inf : HasInfinitelyManySolutions 178 :=
  table4_cert_three 178 3 13 1 2 7 5 7 (-1424) (-284778) 266683872 (-35073049284)
    (3511 / 14) (1188681 / 196) (-32864247 / 2744) (-29322673 / 17794)
    (241010338537098 / 79156609) (3962161785668383440000 / 704256350273) 964041354148392 1615441
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 193$. -/
private theorem table4_n193_inf : HasInfinitelyManySolutions 193 :=
  table4_cert_two 193 7 12 18 43 159 80 3392 (-8863332) (-4544050552222)
    35699646308940043704 (-16223098021461806020177284) (1268127371 / 437568)
    (82590909777483151 / 191465754624) (-869979826198826721262007 / 83779287319314432)
    330363639109932604 16641 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 226$. -/
private theorem table4_n226_inf : HasInfinitelyManySolutions 226 :=
  table4_cert_two 226 1 15 1 8 31 7 130975 (-29629504) (-248563635442650)
    7326720735803473891200 (-61146346619591856831301402500) (370913807 / 1047800)
    (1349961701184393 / 43915393600) (-3821614958192408279199 / 1840581976563200)
    33749042529609825 16 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 241$. -/
private theorem table4_n241_inf : HasInfinitelyManySolutions 241 :=
  table4_cert_three 241 4 15 1 2 8 1 50 (-8194) 7898895 (-64691957760) (-62331656601600)
    (12533 / 100) (-3343827 / 2000) (2293947819 / 40000) (878941 / 22700)
    (-81783486531 / 25764500) (-5384724181947 / 2924270750) (-1635669730620) 51529
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 257$. -/
private theorem table4_n257_inf : HasInfinitelyManySolutions 257 :=
  table4_cert_two 257 1 16 4 15 52 49 107653 (-289294620) (-102925441904162856)
    11554934751575464893296640 (-1595343769483022185370609316265984) (11747119966 / 1614795)
    (63860923967283454756 / 2607562892025)
    (-301513414481913423279978095896 / 4210679520227509875) 255443695869133819024 225
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 313$. -/
private theorem table4_n313_inf : HasInfinitelyManySolutions 313 :=
  table4_cert_three 313 12 13 1 1 5 1 3125 (-391876) 19165087656 (-7486381469580000)
    (-364961096642025000000) (58844 / 625) (-9567260664 / 9765625)
    (937285392730752 / 30517578125) (15723868 / 490625) (-484340186941416 / 240712890625)
    (-546857240058206558208 / 118099761962890625) (-1937360747765664) 24649
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 328$. -/
private theorem table4_n328_inf : HasInfinitelyManySolutions 328 :=
  table4_cert_two 328 2 18 7 3 30 8 253125 (-116822776) 2335452219816456
    (-270102310145784469080000) (-5345662714898603884292025000000) (107856158 / 354375)
    (-3971224809431204 / 348837890625) (2435021437869360145488904 / 618097137451171875)
    (-142964093139523344) 49 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 337$. -/
private theorem table4_n337_inf : HasInfinitelyManySolutions 337 :=
  table4_cert_two 337 9 16 15 34 147 26 35721 (-102892840) 1117428618726544
    (-114750804060490287150720) (-1243773116386587031718502699264) (255610156 / 112455)
    (-4655775888852275456 / 9219026601225) (6303564806238266229834577472 / 27991592183900449125)
    (-18623103555409101824) 7225 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 353$. -/
private theorem table4_n353_inf : HasInfinitelyManySolutions 353 :=
  table4_cert_three 353 8 17 1 1 5 3 3125 (-498436) 26674300976 (-10558633959080000)
    (-448741943260900000000) (80484 / 625) (-11964457744 / 9765625)
    (1412380307763712 / 30517578125) (61208788 / 678125) (-2310469890722096 / 459853515625)
    (-49506178452776025735168 / 311838165283203125) (-9241879562888384) 47089
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 386$. -/
private theorem table4_n386_inf : HasInfinitelyManySolutions 386 :=
  table4_cert_three 386 5 19 1 2 9 1 225 (-52496) 328478150 (-17238534112800)
    (-107832143721802500) (79967 / 450) (-27490463 / 8100) (8363702347 / 48600)
    (36960641 / 662850) (-28588216430774 / 4393701225) (-37602172264232576 / 11649459427965)
    (-2858821643077400) 2169729 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 401$. -/
private theorem table4_n401_inf : HasInfinitelyManySolutions 401 :=
  table4_cert_three 401 1 20 1 2 9 4 3969 (-1286408) 45493818920 (-54287208020531520)
    (-1780891859113536513600) (24862 / 81) (-37553465540 / 15752961)
    (180431296638200 / 20841167403) (212227646 / 1399923)
    (-2282542443532473320 / 96029435890521)
    (-484272857623808073801728000 / 134433815980165829883) (-9130169774129893280) 6095961
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 433$. -/
private theorem table4_n433_inf : HasInfinitelyManySolutions 433 :=
  table4_cert_two 433 12 17 8 13 53 50 8269325 (-22540677536) (-92251186359247046088)
    804664670681143951508538279168 (-1274371162550222497228675215047996103744)
    (733643577577 / 215002450) (45913690919594126568369 / 46226053506002500)
    (2427510287858393265952015728702279 / 9938714757621627206125000) 45913690919594126568369 169
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 466$. -/
private theorem table4_n466_inf : HasInfinitelyManySolutions 466 :=
  table4_cert_two 466 5 21 2 43 181 151 861741 (-1199234224) (-51593440682219893110)
    31426943340076517887175261280 (-686746187486036536262629925163464280900)
    (5682309779009 / 74109726) (10440339728838956567211715 / 1830750495931692)
    (-19179615212240955772908798734176188425 / 45225472542620602945464)
    31321019186516869701635145 1849 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 482$. -/
private theorem table4_n482_inf : HasInfinitelyManySolutions 482 :=
  table4_cert_two 482 11 19 5 6 31 7 992 (-983280) 115945686054 (-113417341977654240)
    (-13304682612039233036164) (22441663 / 29760) (-54013796185031 / 885657600)
    (355217237441514114353 / 26357170176000) (-54013796185031) 225
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 521$. -/
private theorem table4_n521_inf : HasInfinitelyManySolutions 521 :=
  table4_cert_two 521 11 20 9 1 43 1 688 (-159426) 3316238910 (-528694395179220)
    (-10997427641194780900) (530207 / 3096) (-64212429085 / 19170432)
    (3280632786952925 / 14837914368) (-513699432680) 81 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 562$. -/
private theorem table4_n562_inf : HasInfinitelyManySolutions 562 :=
  table4_cert_two 562 11 21 10 11 61 7 70272 (-148615280) 2746389456637866
    (-408013931125210774409760) (-7537425896674992086822522932164) (12282816529 / 7729920)
    (-5565556543554052253 / 19917221068800)
    (7467897636638316990719615879 / 51319508494712832000) (-16696669630662156759) 3025
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 577$. -/
private theorem table4_n577_inf : HasInfinitelyManySolutions 577 :=
  table4_cert_two 577 1 24 175 188 929 848 26533169 (-2044197677200)
    28730723349937471274016 (-24589035472618010273900912901542400)
    (-144689563350871264253480344631282619201291264) (16649526962693036 / 218235315025)
    (-786853253472817690926137362704 / 47626652724060990750625)
    (189713659467797749008733114846301775936289344 / 10393817560821724713776258090640625)
    (-3147413013891270763704549450816) 67650625 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 578$. -/
private theorem table4_n578_inf : HasInfinitelyManySolutions 578 :=
  table4_cert_two 578 7 23 24 37 187 85 275 (-2053056) 290971551642 (-550390385088077952)
    (-71868749108044382636164) (1581307921 / 244200) (-152925566734907999 / 59633640000)
    (18502570365803179261012943 / 14562534888000000) (-152925566734907999) 197136
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 593$. -/
private theorem table4_n593_inf : HasInfinitelyManySolutions 593 :=
  table4_cert_three 593 8 23 1 2 10 3 125 (-40324) 133000256 (-5277605120000)
    (-17129574400000000) (6756 / 25) (-88056064 / 15625) (294114792448 / 1953125)
    (853076 / 12625) (-1848344528384 / 159390625) (-1582807666169401344 / 2012306640625)
    (-7393378113536) 10201 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 626$. -/
private theorem table4_n626_inf : HasInfinitelyManySolutions 626 :=
  table4_cert_two 626 1 25 16 29 141 97 710781 (-6554029696) (-3293695919644729750)
    14908534561947229741269792000 (-5174317851075478460004003736830562500)
    (3435291611569 / 329802384) (645147397998189095382625 / 108769612492083456)
    (8406407215548817268315541022953125 / 11957492502215101638586368) 645147397998189095382625
    53824 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 641$. -/
private theorem table4_n641_inf : HasInfinitelyManySolutions 641 :=
  table4_cert_two 641 4 25 16 19 97 78 356464233 (-2386738700992) 83612929824631411762040
    (-108680889663377963643707397031938560) (-2073464572209744954793711399293113878509582400)
    (59093241213619 / 9030427236) (-246099979079080627482653455 / 733937544582215397264)
    (974019140384951062192457276144307817975 / 19883308776354606494014156446912)
    (-246099979079080627482653455) 1444 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 673$. -/
private theorem table4_n673_inf : HasInfinitelyManySolutions 673 :=
  table4_cert_two 673 12 23 161 26 820 139 12305125 (-88507281226) 2056533219970218970731
    (-181718087578807081622603818080000) (-4215395374917936150929783603091206400000000)
    (35224423321709 / 10301850650) (1803057228536671383157707081 / 2653203170372635562500)
    (7354714711619852908451307877092737529246687 / 136664514026426982058768703125000)
    1803057228536671383157707081 4380649 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 706$. -/
private theorem table4_n706_inf : HasInfinitelyManySolutions 706 :=
  table4_cert_two 706 9 25 17 28 149 13 86122 (-474511072) 27641227607778150
    (-13114548655234498863921600) (-763860400799442008714713825402500) (170414562047 / 40994072)
    (-3187110200023507622175 / 1680513939141184)
    (170557479882951294406678956050625 / 68891109418157315061248) (-3187110200023507622175)
    56644 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 712$. -/
private theorem table4_n712_inf : HasInfinitelyManySolutions 712 :=
  table4_cert_two 712 6 26 15 13 86 36 22747 (-80249520) 861365053836576
    (-65124755528810864739840) (-658578161220824384646373131264) (3861219204 / 1478555)
    (-1592683109027907984 / 2186124888025) (2773120823029818363303251136 / 3232305883813803875)
    (-6370732436111631936) 4225 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 761$. -/
private theorem table4_n761_inf : HasInfinitelyManySolutions 761 :=
  table4_cert_two 761 19 20 7 3 37 11 592 (-543354) 53772264750 (-28767903746830500)
    (-2803178134194828062500) (3642967 / 6216) (-3168633014125 / 77277312)
    (4479285037215578125 / 120088942848) (-25349064113000) 441 (by norm_num) (by norm_num)
    (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 776$. -/
private theorem table4_n776_inf : HasInfinitelyManySolutions 776 :=
  table4_cert_three 776 10 26 1 1 6 4 243 (-75272) 552872840 (-29830826525760)
    (-157059301658126400) (62662 / 243) (-237294980 / 59049) (1326478938200 / 4782969)
    (6444098 / 31347) (-17097533864840 / 982634409) (-25792100895981056000 / 30802640818923)
    (-68390135459360) 16641 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 802$. -/
private theorem table4_n802_inf : HasInfinitelyManySolutions 802 :=
  table4_cert_two 802 19 21 1 10 53 19 2449925 (-939077840) (-1307770120551409434)
    1188828025524602398401844320 (-1602635964886423884278709882482000004)
    (36797694023 / 24499250) (877734283154191477929 / 600213250562500)
    (-20471794902998014475249351046567 / 14704774478843328125000) 877734283154191477929 25
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 857$. -/
private theorem table4_n857_inf : HasInfinitelyManySolutions 857 :=
  table4_cert_two 857 4 29 7 5 39 23 90224199 (-155570987180) 4136071738820097211784
    (-518108693759839635880475143499040) (-11091353427058407156723593289267047453304384)
    (3765202168556 / 3157846965) (-1258032390155254509362264 / 9971997454359711225)
    (2132570797958057083562632486048121728 / 10496680632079180036714227375)
    (-5032129560621018037449056) 1225 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 866$. -/
private theorem table4_n866_inf : HasInfinitelyManySolutions 866 :=
  table4_cert_three 866 5 29 1 2 11 3 6358 (-2999824) 804865903430 (-2388032904480043040)
    (-633707814300173121444100) (4932303 / 12716) (-2045005331815 / 161696656)
    (73738363229405425 / 120949098688) (53885915153 / 549343916)
    (-905799225071509815715 / 37722342255776882)
    (-13739796546951223630351530000 / 8963035992854993936051) (-7246393800572078525720)
    1866326401 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 881$. -/
private theorem table4_n881_inf : HasInfinitelyManySolutions 881 :=
  table4_cert_two 881 16 25 7 31 169 9 56655729 (-162363567268) 3112406350198107854480
    (-505333268918371476217907863398080) (-9686761640055416041165009828988056043833600)
    (8971152319132 / 4098097731) (-77344710746213749658056240 / 151149645115446135249)
    (575833101835080098903756025506734604800 / 1858278053067195119749938060057)
    (-309378842984854998632224960) 47089 (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 898$. -/
private theorem table4_n898_inf : HasInfinitelyManySolutions 898 :=
  table4_cert_three 898 13 27 1 2 11 5 275 (-122128) 339717798 (-38225489754144)
    (-97966056570108804) (233567 / 550) (-1137726471 / 302500) (2363815922769 / 166375000)
    (156688513 / 669350) (-5085198227642022 / 112007355625)
    (-515282366141487794304 / 59977698790075) (-20340792910568088) 1481089
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 953$. -/
private theorem table4_n953_inf : HasInfinitelyManySolutions 953 :=
  table4_cert_two 953 13 28 2041 2021 12975 7999 3154762895775 (-2169527617584312778)
    504018328233165210524813483253327554
    (-848385497200964478750988126643905326690961795185937500)
    (-152917118475902626859155124926385257422741089020154042900659790039062500)
    (1449447844155892908471902 / 2602591686605872455)
    (-3757457542804320993239190761347258630612306078646 /
      169337087179749995617147492293193175625)
    (2733113437662389788596276185827531920587050892430027846737232529320637808 /
      734525492213452004806447764348023374210555638091941515625)
    (-15029830171217283972956763045389034522449224314584) 17014478269321
    (by norm_num) (by norm_num) (by norm_num)

/-- Infinitude of primitive integer solutions for $n = 977$. -/
private theorem table4_n977_inf : HasInfinitelyManySolutions 977 :=
  table4_cert_two 977 4 31 3 10 56 11 166334 (-295474110) 6256157217827151
    (-1843044859588244667371520) (-38907465921390215852156753281024) (7595711941 / 4990020)
    (-4004705380806001919 / 24900299600400)
    (2062391580052386498270090179 / 124252993011988008000) (-4004705380806001919) 225
    (by norm_num) (by norm_num) (by norm_num)

/-- Every row of `table4Solutions` corresponds to an equation $n(x^4 + y^4) = z^4 + w^4$ having
infinitely many primitive integer solutions. -/
theorem table4_all_infinitelyManySolutions :
    ∀ row ∈ table4Solutions, HasInfinitelyManySolutions row.1 := by
  intro ⟨n, x, y, z, w⟩ hmem
  simp only [table4Solutions, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact hasInfinitelyManySolutions_two
  · exact hasInfinitelyManySolutions_eight
  · exact table4_n17_inf
  · exact table4_n41_inf
  · exact table4_n82_inf
  · exact table4_n97_hasInfinitelyManySolutions
  · exact table4_n113_inf
  · exact table4_n136_inf
  · exact table4_n137_inf
  · exact table4_n146_inf
  · exact table4_n178_inf
  · exact table4_n193_inf
  · exact table4_n226_inf
  · exact table4_n241_inf
  · exact table4_n257_inf
  · exact table4_n313_inf
  · exact table4_n328_inf
  · exact table4_n337_inf
  · exact table4_n353_inf
  · exact table4_n386_inf
  · exact table4_n401_inf
  · exact table4_n433_inf
  · exact table4_n466_inf
  · exact table4_n482_inf
  · exact table4_n521_inf
  · exact table4_n562_inf
  · exact table4_n577_inf
  · exact table4_n578_inf
  · exact table4_n593_inf
  · exact table4_n626_inf
  · exact table4_n641_inf
  · exact table4_n673_inf
  · exact table4_n706_inf
  · exact table4_n712_inf
  · exact table4_n761_inf
  · exact table4_n776_inf
  · exact table4_n802_inf
  · exact table4_n857_inf
  · exact table4_n866_inf
  · exact table4_n881_inf
  · exact table4_n898_inf
  · exact table4_n953_inf
  · exact table4_n977_inf

/-! ### Section 7: Final remarks -/

/-- Scaling example connecting $2(7^4 + 20^4) = 19^4 + 21^4$ and
$8(19^4 + 21^4) = 14^4 + 40^4$ via multiplication by $2^3$. -/
theorem section7_example_two_to_eight :
    IsPrimitiveFourthPowerSol 2 7 20 21 19 ∧
      IsPrimitiveFourthPowerSol 8 19 21 40 14 ∧
      2 ^ 3 * (2 * (7 ^ 4 + 20 ^ 4)) = 14 ^ 4 + 40 ^ 4 := by
  simp only [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- None of $n \in \{34, 40, 50, 65, 73, 89\}$ is of the form $(m^4 + n^4) / 2$ for integers
$m, n$. -/
theorem section7_not_form_m4_add_n4_div_two :
    ∀ n ∈ ({34, 40, 50, 65, 73, 89} : Set ℤ), ¬ ∃ a b : ℤ, a ^ 4 + b ^ 4 = 2 * n := by
  intro n hn ⟨a, b, hab⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  have hn_le : 2 * n ≤ 178 := by
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have ha_ge : a ^ 4 ≥ 0 := by positivity
  have hb_ge : b ^ 4 ≥ 0 := by positivity
  have ha_lo : -3 ≤ a := by
    by_contra hlt
    have ha4 : 256 ≤ a ^ 4 := by
      have h1 : a ≤ -4 := by linarith
      have h2 : 16 ≤ a ^ 2 := by nlinarith
      nlinarith
    linarith
  have ha_hi : a ≤ 3 := by
    by_contra hlt
    have ha4 : 256 ≤ a ^ 4 := by
      have h1 : 4 ≤ a := by linarith
      have h2 : 16 ≤ a ^ 2 := by nlinarith
      nlinarith
    linarith
  have hb_lo : -3 ≤ b := by
    by_contra hlt
    have hb4 : 256 ≤ b ^ 4 := by
      have h1 : b ≤ -4 := by linarith
      have h2 : 16 ≤ b ^ 2 := by nlinarith
      nlinarith
    linarith
  have hb_hi : b ≤ 3 := by
    by_contra hlt
    have hb4 : 256 ≤ b ^ 4 := by
      have h1 : 4 ≤ b := by linarith
      have h2 : 16 ≤ b ^ 2 := by nlinarith
      nlinarith
    linarith
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    interval_cases a <;> interval_cases b <;> norm_num at hab

end Papers.arxiv_2208_10088
