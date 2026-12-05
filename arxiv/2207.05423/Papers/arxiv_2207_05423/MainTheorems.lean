module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.CountingComplexity.Tarui
public import PaperLib.Computability.CountingComplexity.Toda
public import Papers.arxiv_2207_05423.BinaryDivision
public import Papers.arxiv_2207_05423.CharUpperBounds
public import Papers.arxiv_2207_05423.PolyTimeReduction

import PaperLib.Computability.Complexity.Partition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Card

/-!
# Main Complexity-Theoretic Theorems for Symmetric Group Characters

This module proves all headline theorems, propositions, conjectures, and implications of
Ikenmeyer, Pak, and Panova (`arXiv:2207.05423`, IMRN 2023), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Proposition `pro:collapse` (`main.tex:436-444`) & Turing remark (`main.tex:450-453`)**:
  `collapse_of_ceqPHard_zero`, `collapse_of_universalCeqPHard_zero`,
  `collapse_ph_of_ceqPHard_turing`, plus `pro_collapse_positive_only_counterexample` documenting
  the sign typo `x > 0` (intended `x ≠ 0`) on `main.tex:438`.
- **Theorem `thm:CeqPhardnessofchar` (`main.tex:225-229`)**:
  `charZeroPermLang_isCeqPComplete_unary`, `charZeroPartitionLang_isCeqPComplete_unary`,
  `charZeroPartitionLang_isCeqPComplete_binary`.
- **Theorem `thm:PH-char` (`main.tex:236-240`)**:
  `charNonnegPermLang_isPPComplete_and_isPHHardTuring_unary`,
  `charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_unary`,
  `charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_binary` (each establishing
  `IsPPComplete`, `IsUniversalPPHard`, and `IsPHHardTuring`).
- **Theorem `thm:main` (`main.tex:196-205`)**:
  `charSqPermVal_inSharpP_implies_collapse_unary`,
  `charSqPartitionVal_inSharpP_implies_collapse_unary`,
  `charSqPartitionVal_inSharpP_implies_collapse_binary`, and the absolute-value variant
  `charAbsPermVal_inSharpP_implies_collapse_unary` (`main.tex:1150`).
- **Theorem `thm:strongGapPhard` (`main.tex:1068-1071`)**:
  `IsGapPHardTuring`, `IsGapPCompleteTuring`, `computeCharBinary_isGapPCompleteTuring`,
  `computeCharUnary_isGapPCompleteTuring`, `computeCharPermUnary_isGapPCompleteTuring`.
- **Conjecture `conj:strongGapPhard` (`main.tex:1075-1078`)**:
  `ConjectureStrongGapPHard`, `conjectureStrongGapPHard_def`, `conjectureStrongGapPHard_iff`.
- **Section 5.6 implications (`main.tex:1143-1155`) & joint non-vacuity**:
  `inP_charNonnegPerm_implies_inP_eq_inPH`,
  `inP_charNonnegPartition_binary_implies_inP_eq_inPH`, `charPerm_nontrivial_signs`.

## Source correspondence

- `\label{pro:collapse}` (`main.tex:436-444`): `collapse_of_ceqPHard_zero`,
  `collapse_of_universalCeqPHard_zero`, `pro_collapse_positive_only_counterexample`.
- Turing-reduction remark (`main.tex:450-453`): `collapse_ph_of_ceqPHard_turing`.
- `\label{thm:CeqPhardnessofchar}` (`main.tex:225-229`): `charZeroPermLang_isCeqPComplete_unary`,
  `charZeroPartitionLang_isCeqPComplete_unary`, `charZeroPartitionLang_isCeqPComplete_binary`.
- `\label{thm:PH-char}` (`main.tex:236-240`):
  `charNonnegPermLang_isPPComplete_and_isPHHardTuring_unary`,
  `charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_unary`,
  `charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_binary`.
- `\label{thm:main}` (`main.tex:196-205`): `charSqPermVal_inSharpP_implies_collapse_unary`,
  `charSqPartitionVal_inSharpP_implies_collapse_unary`,
  `charSqPartitionVal_inSharpP_implies_collapse_binary`.
- `\label{thm:strongGapPhard}` (`main.tex:1068-1071`): `computeCharBinary_isGapPCompleteTuring`,
  `computeCharUnary_isGapPCompleteTuring`, `computeCharPermUnary_isGapPCompleteTuring`.
- `\label{conj:strongGapPhard}` (`main.tex:1075-1078`): `ConjectureStrongGapPHard`.
- Unnumbered Proposition (`main.tex:1082-1085`): `setPartition_parsimoniousReducible_charUnary`
  (from `PolyTimeReduction.lean`) and `spechtCharValue_scaled_eq_orderedSetPartitionCount`
  (from `FrobeniusCharacter.lean`).

## Formalization notes

- On `main.tex:438`, Proposition `pro:collapse` states "$q(0) = 0$ and $q(x) > 0$ for all $x > 0$"
  instead of "$q(x) > 0$ for all $x \neq 0$"; `pro_collapse_positive_only_counterexample`
  exhibits the failure of `[f = 0] = [q(f) = 0]` under the literal positive-only hypothesis.
-/

public section

namespace Papers.arxiv_2207_05423

open Computability

/-! ### Section 1: Proposition `pro:collapse` and Turing-Reduction Collapse -/

section CollapseProposition

/-- **Proposition `pro:collapse` (universal cross-encoding form, `main.tex:436-444`)**:
If `f : α → ℤ` has universally `C_=P`-hard zero locus `{x | f x = 0}`, and `q : ℤ → ℕ` vanishes
only at `0` (`q 0 = 0` and `∀ z ≠ 0, 0 < q z`) with `q ∘ f ∈ #P`, then `coNP = C_=P` over every
finite-alphabet encoding and the polynomial hierarchy collapses to `Σ_2^p`. -/
theorem collapse_of_universalCeqPHard_zero {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℤ} {q : ℤ → ℕ}
    (hq0 : q 0 = 0) (hqne : ∀ z : ℤ, z ≠ 0 → 0 < q z)
    (hHard : IsUniversalCeqPHard ea {x | f x = 0})
    (hqf : InExactSharpP ea (fun x ↦ q (f x))) :
    (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
        InCoNP eb L ↔ InCeqP eb L) ∧
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
        InPH eb L ↔ InSigmaP eb 2 L) := by
  have hzero_coNP : InCoNP ea {x | f x = 0} := by
    refine inCoNP_iff_exists_inSharpP_zero.mpr ⟨fun x ↦ q (f x), hqf, fun x ↦ ?_⟩
    change f x = 0 ↔ q (f x) = 0
    refine ⟨fun h ↦ by rw [h, hq0], fun h ↦ ?_⟩
    by_contra hne
    exact Nat.ne_of_gt (hqne (f x) hne) h
  have hcoNP_eq_CeqP : ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
      InCoNP eb L ↔ InCeqP eb L := fun eb L ↦ by
    refine ⟨fun hL ↦ hL.inCeqP, fun hL ↦ ?_⟩
    exact hzero_coNP.of_manyOneReducible (isUniversalCeqPHard_iff.mp hHard eb L hL)
  refine ⟨hcoNP_eq_CeqP, fun eb L ↦ ?_⟩
  exact inPH_iff_inSigmaP_two_of_ceqP_sub_coNP
    (fun A hA ↦ (hcoNP_eq_CeqP (id : List Bool → List Bool) A).mpr hA)

/-- **Proposition `pro:collapse` (binary-string form, `main.tex:436-444`)**:
For `f : List Bool → ℤ` whose zero locus `{w | f w = 0}` is `C_=P`-hard under polynomial-time
many-one reductions, if `q : ℤ → ℕ` satisfies `q 0 = 0`, `∀ z ≠ 0, 0 < q z`, and `q ∘ f ∈ #P`,
then `coNP = C_=P` and `PH = Σ_2^p` (`= InSigma2P`) on binary languages. -/
theorem collapse_of_ceqPHard_zero {f : List Bool → ℤ} {q : ℤ → ℕ}
    (hq0 : q 0 = 0) (hqne : ∀ z : ℤ, z ≠ 0 → 0 < q z)
    (hHard : IsCeqPHard (id : List Bool → List Bool) {w | f w = 0})
    (hqf : InExactSharpP (id : List Bool → List Bool) (fun w ↦ q (f w))) :
    (∀ L : Set (List Bool),
        InCoNP (id : List Bool → List Bool) L ↔ InCeqP (id : List Bool → List Bool) L) ∧
      (∀ L : Set (List Bool),
        InPH (id : List Bool → List Bool) L ↔ InSigmaP (id : List Bool → List Bool) 2 L) ∧
      (∀ L : Set (List Bool),
        InPH (id : List Bool → List Bool) L ↔ InSigma2P (id : List Bool → List Bool) L) := by
  have hzero_coNP : InCoNP (id : List Bool → List Bool) {w | f w = 0} := by
    refine inCoNP_iff_exists_inSharpP_zero.mpr ⟨fun w ↦ q (f w), hqf, fun w ↦ ?_⟩
    change f w = 0 ↔ q (f w) = 0
    refine ⟨fun h ↦ by rw [h, hq0], fun h ↦ ?_⟩
    by_contra hne
    exact Nat.ne_of_gt (hqne (f w) hne) h
  have hcoNP_eq : ∀ L : Set (List Bool),
      InCoNP (id : List Bool → List Bool) L ↔ InCeqP (id : List Bool → List Bool) L := fun L ↦
    ⟨fun hL ↦ hL.inCeqP,
      fun hL ↦ hzero_coNP.of_manyOneReducible (isCeqPHard_iff.mp hHard L hL)⟩
  have hPH_eq : ∀ L : Set (List Bool),
      InPH (id : List Bool → List Bool) L ↔ InSigmaP (id : List Bool → List Bool) 2 L := fun L ↦
    inPH_iff_inSigmaP_two_of_ceqP_sub_coNP (fun A hA ↦ (hcoNP_eq A).mpr hA)
  exact ⟨hcoNP_eq, hPH_eq, fun L ↦ (hPH_eq L).trans inSigmaP_two_iff_inSigma2P⟩

/-- **Turing-reduction remark (`main.tex:450-453`)**:
Even if `{w | f w = 0}` is only `C_=P`-hard under polynomial-time Turing reductions, having
`q ∘ f ∈ #P` (for `q 0 = 0`, `∀ z ≠ 0, 0 < q z`) still collapses `PH` to `Σ_2^p` via
`PH ⊆ NP^{C_=P} ⊆ NP^{P^{[f=0]}} = NP^{[f=0]} ⊆ NP^{coNP} = Σ_2^p`. -/
theorem collapse_ph_of_ceqPHard_turing {f : List Bool → ℤ} {q : ℤ → ℕ}
    (hq0 : q 0 = 0) (hqne : ∀ z : ℤ, z ≠ 0 → 0 < q z)
    (hHardT : ∀ A : Set (List Bool), InCeqP (id : List Bool → List Bool) A →
      PolyTimeTuringReducible (id : List Bool → List Bool) (id : List Bool → List Bool)
        A {w | f w = 0})
    (hqf : InExactSharpP (id : List Bool → List Bool) (fun w ↦ q (f w))) :
    ∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
      InPH eb L ↔ InSigmaP eb 2 L := by
  have hzero_coNP : InCoNP (id : List Bool → List Bool) {w | f w = 0} := by
    refine inCoNP_iff_exists_inSharpP_zero.mpr ⟨fun w ↦ q (f w), hqf, fun w ↦ ?_⟩
    change f w = 0 ↔ q (f w) = 0
    refine ⟨fun h ↦ by rw [h, hq0], fun h ↦ ?_⟩
    by_contra hne
    exact Nat.ne_of_gt (hqne (f w) hne) h
  intro β βΓ eb L
  refine ⟨fun hL ↦ ?_, fun h2 ↦ inPH_iff.mpr ⟨2, h2⟩⟩
  rcases inNPOracleClass_iff.mp (inPH_inNPOracleClass_CeqP hL) with ⟨A, hA_ceq, hLA⟩
  have hA_p : InPOracle (id : List Bool → List Bool) (setOracle {w | f w = 0}) A := by
    have ht := polyTimeTuringReducible_iff.mp (hHardT A hA_ceq)
    rwa [langOracle_id] at ht
  exact inNPOracleClass_coNP_iff_inSigmaP_two.mp
    (inNPOracleClass_iff.mpr ⟨{w | f w = 0}, hzero_coNP, hLA.of_inPOracle_oracle hA_p⟩)

/-- **Counterexample to the literal positive-only hypothesis in `pro:collapse` (`main.tex:438`)**:
The function `q(z) = z.toNat` satisfies `q(0) = 0` and `q(z) > 0` for all `z > 0`, yet on the
constant function `f(w) = -1` we have `{w | f w = 0} = ∅` while `{w | q (f w) = 0} = Set.univ`,
so the equality `[f = 0] = [q(f) = 0]` in the proof of `pro:collapse` fails without `∀ z ≠ 0`. -/
theorem pro_collapse_positive_only_counterexample :
    let q : ℤ → ℕ := Int.toNat
    let f : List Bool → ℤ := fun _ ↦ -1
    q 0 = 0 ∧ (∀ z : ℤ, 0 < z → 0 < q z) ∧
      {w : List Bool | f w = 0} ≠ {w : List Bool | q (f w) = 0} := by
  intro q f
  refine ⟨rfl, fun z hz ↦ ?_, fun heq ↦ ?_⟩
  · dsimp only [q]; omega
  · have hmem : ([] : List Bool) ∈ {w : List Bool | q (f w) = 0} := rfl
    rw [← heq] at hmem
    exact absurd hmem (by decide)

end CollapseProposition

/-! ### Section 2: Theorem `thm:CeqPhardnessofchar` (`main.tex:225-229`) -/

section TheoremCeqP

/-- **Theorem `thm:CeqPhardnessofchar` (unary permutation input, `main.tex:225-229`)**:
The language `{(n, λ, π) | χ^λ(π) = 0}` is `C_=P`-complete under polynomial-time many-one
reductions (and universally `C_=P`-hard across all finite-alphabet encodings). -/
theorem charZeroPermLang_isCeqPComplete_unary :
    IsCeqPComplete encodeCharPermUnary charZeroPermLang ∧
      IsUniversalCeqPHard encodeCharPermUnary charZeroPermLang :=
  ⟨isCeqPComplete_iff.mpr
      ⟨charZeroPermLang_inCeqP_unary, charZeroPermLang_isCeqPHard_unary⟩,
    charZeroPermLang_isUniversalCeqPHard_unary⟩

/-- **Theorem `thm:CeqPhardnessofchar` (unary partition input)**:
The language `{(n, λ, μ) | χ^λ(μ) = 0}` in unary encoding is `C_=P`-complete under many-one
reductions. -/
theorem charZeroPartitionLang_isCeqPComplete_unary :
    IsCeqPComplete encodeCharPartitionUnary charZeroPartitionLang ∧
      IsUniversalCeqPHard encodeCharPartitionUnary charZeroPartitionLang :=
  ⟨isCeqPComplete_iff.mpr
      ⟨charZeroPartitionLang_inCeqP_unary, charZeroPartitionLang_isCeqPHard_unary⟩,
    charZeroPartitionLang_isUniversalCeqPHard_unary⟩

/-- **Theorem `thm:CeqPhardnessofchar` (binary partition input, Section 5.2)**:
The language `{(n, λ, μ) | χ^λ(μ) = 0}` in binary encoding is `C_=P`-complete under many-one
reductions. -/
theorem charZeroPartitionLang_isCeqPComplete_binary :
    IsCeqPComplete encodeCharPartitionBinary charZeroPartitionLang ∧
      IsUniversalCeqPHard encodeCharPartitionBinary charZeroPartitionLang :=
  ⟨isCeqPComplete_iff.mpr
      ⟨charZeroPartitionLang_inCeqP_binary, charZeroPartitionLang_isCeqPHard_binary⟩,
    charZeroPartitionLang_isUniversalCeqPHard_binary⟩

end TheoremCeqP

/-! ### Section 3: Theorem `thm:PH-char` (`main.tex:236-240`) -/

section TheoremPHChar

/-- **Theorem `thm:PH-char` (unary permutation input, `main.tex:236-240`)**:
The language `L = {(n, λ, π) | χ^λ(π) ≥ 0}` is `PP`-complete under many-one reductions
(and universally `PP`-hard across all finite-alphabet encodings), and consequently `PH`-hard
under polynomial-time Turing reductions (via Toda's theorem). -/
theorem charNonnegPermLang_isPPComplete_and_isPHHardTuring_unary :
    IsPPComplete encodeCharPermUnary charNonnegPermLang ∧
      IsUniversalPPHard encodeCharPermUnary charNonnegPermLang ∧
      IsPHHardTuring encodeCharPermUnary charNonnegPermLang :=
  ⟨isPPComplete_iff.mpr
      ⟨charNonnegPermLang_inPP_unary, charNonnegPermLang_isPPHard_unary⟩,
    charNonnegPermLang_isUniversalPPHard_unary,
    isUniversalPPHard_isPHHardTuring encodeCharPermUnary_injective
      charNonnegPermLang_isUniversalPPHard_unary⟩

/-- **Theorem `thm:PH-char` (unary partition input)**:
The language `{(n, λ, μ) | χ^λ(μ) ≥ 0}` in unary encoding is `PP`-complete under many-one
reductions, universally `PP`-hard across all finite-alphabet encodings, and `PH`-hard under
polynomial-time Turing reductions. -/
theorem charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_unary :
    IsPPComplete encodeCharPartitionUnary charNonnegPartitionLang ∧
      IsUniversalPPHard encodeCharPartitionUnary charNonnegPartitionLang ∧
      IsPHHardTuring encodeCharPartitionUnary charNonnegPartitionLang :=
  ⟨isPPComplete_iff.mpr
      ⟨charNonnegPartitionLang_inPP_unary, charNonnegPartitionLang_isPPHard_unary⟩,
    charNonnegPartitionLang_isUniversalPPHard_unary,
    isUniversalPPHard_isPHHardTuring encodeCharPartitionUnary_injective
      charNonnegPartitionLang_isUniversalPPHard_unary⟩

/-- **Theorem `thm:PH-char` (binary partition input, Section 5.2)**:
The language `{(n, λ, μ) | χ^λ(μ) ≥ 0}` in binary encoding is `PP`-complete under many-one
reductions, universally `PP`-hard across all finite-alphabet encodings, and `PH`-hard under
polynomial-time Turing reductions. -/
theorem charNonnegPartitionLang_isPPComplete_and_isPHHardTuring_binary :
    IsPPComplete encodeCharPartitionBinary charNonnegPartitionLang ∧
      IsUniversalPPHard encodeCharPartitionBinary charNonnegPartitionLang ∧
      IsPHHardTuring encodeCharPartitionBinary charNonnegPartitionLang :=
  ⟨isPPComplete_iff.mpr
      ⟨charNonnegPartitionLang_inPP_binary, charNonnegPartitionLang_isPPHard_binary⟩,
    charNonnegPartitionLang_isUniversalPPHard_binary,
    isUniversalPPHard_isPHHardTuring encodeCharPartitionBinary_injective
      charNonnegPartitionLang_isUniversalPPHard_binary⟩

end TheoremPHChar

/-! ### Section 4: Theorem `thm:main` (`main.tex:196-205`) -/

section TheoremMain

/-- **Theorem `thm:main` (unary permutation input, `main.tex:196-205`)**:
If the squared character function `χ² : (λ, π) ↦ (χ^λ(π))²` belongs to `#P` in unary encoding,
then `coNP = C_=P` and the polynomial hierarchy collapses to the second level (`PH = Σ_2^p`). -/
theorem charSqPermVal_inSharpP_implies_collapse_unary
    (h : InExactSharpP encodeCharPermUnary charSqPermVal) :
    (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
        InCoNP eb L ↔ InCeqP eb L) ∧
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
        InPH eb L ↔ InSigmaP eb 2 L) :=
  collapse_of_universalCeqPHard_zero
    (f := charPermVal) (q := fun z : ℤ ↦ z.natAbs ^ 2)
    (by simp) (fun z hz ↦ sq_pos_of_pos (Int.natAbs_pos.mpr hz))
    (charZeroPermLang_def ▸ charZeroPermLang_isUniversalCeqPHard_unary)
    (h.of_eq fun x ↦ charSqPermVal_def x)

/-- **Theorem `thm:main` (unary partition input)**:
If `(λ, μ) ↦ (χ^λ(μ))²` belongs to `#P` in unary partition encoding, then `coNP = C_=P` and
`PH = Σ_2^p`. -/
theorem charSqPartitionVal_inSharpP_implies_collapse_unary
    (h : InExactSharpP encodeCharPartitionUnary charSqPartitionVal) :
    (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
        InCoNP eb L ↔ InCeqP eb L) ∧
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
        InPH eb L ↔ InSigmaP eb 2 L) :=
  collapse_of_universalCeqPHard_zero
    (f := charPartitionVal) (q := fun z : ℤ ↦ z.natAbs ^ 2)
    (by simp) (fun z hz ↦ sq_pos_of_pos (Int.natAbs_pos.mpr hz))
    (charZeroPartitionLang_def ▸ charZeroPartitionLang_isUniversalCeqPHard_unary)
    (h.of_eq fun x ↦ charSqPartitionVal_def x)

/-- **Theorem `thm:main` (binary partition input, Section 5.2)**:
If `(λ, μ) ↦ (χ^λ(μ))²` belongs to `#P` in binary partition encoding, then `coNP = C_=P` and
`PH = Σ_2^p`. -/
theorem charSqPartitionVal_inSharpP_implies_collapse_binary
    (h : InExactSharpP encodeCharPartitionBinary charSqPartitionVal) :
    (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
        InCoNP eb L ↔ InCeqP eb L) ∧
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
        InPH eb L ↔ InSigmaP eb 2 L) :=
  collapse_of_universalCeqPHard_zero
    (f := charPartitionVal) (q := fun z : ℤ ↦ z.natAbs ^ 2)
    (by simp) (fun z hz ↦ sq_pos_of_pos (Int.natAbs_pos.mpr hz))
    (charZeroPartitionLang_def ▸ charZeroPartitionLang_isUniversalCeqPHard_binary)
    (h.of_eq fun x ↦ charSqPartitionVal_def x)

/-- **Absolute-value collapse (Section 5.6, `main.tex:1150`)**:
If `|χ^λ(π)|` belongs to `#P` in unary permutation encoding, then `coNP = C_=P` and `PH = Σ_2^p`. -/
theorem charAbsPermVal_inSharpP_implies_collapse_unary
    (h : InExactSharpP encodeCharPermUnary (fun x ↦ (charPermVal x).natAbs)) :
    (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L : Set β),
        InCoNP eb L ↔ InCeqP eb L) ∧
      (∀ {β βΓ : Type} (eb : β → List βΓ) (L : Set β),
        InPH eb L ↔ InSigmaP eb 2 L) :=
  collapse_of_universalCeqPHard_zero
    (f := charPermVal) (q := Int.natAbs)
    rfl (fun _ hz ↦ Int.natAbs_pos.mpr hz)
    (charZeroPermLang_def ▸ charZeroPermLang_isUniversalCeqPHard_unary) h

end TheoremMain

/-! ### Section 5: Theorem `thm:strongGapPhard` & Conjecture `conj:strongGapPhard` -/

section TheoremStrongGapP

/-- An integer-valued function `g : γ → ℤ` (with binary input encoding `ec : γ → List Bool`) is
`GapP`-hard under polynomial-time Turing reductions if every `GapP` function `f : α → ℤ` over any
finite-alphabet encoding reduces to `g` via `FuncPolyTimeTuringReducible` with binary integer
output encoding `encodeIntBinary`. -/
def IsGapPHardTuring {γ : Type} (ec : γ → List Bool) (g : γ → ℤ) : Prop :=
  ∀ {α αΓ : Type} (ea : α → List αΓ) (f : α → ℤ),
    InExactGapP ea f → FuncPolyTimeTuringReducible ea encodeIntBinary ec encodeIntBinary f g

/-- Unfolding lemma for `IsGapPHardTuring`. -/
theorem isGapPHardTuring_def {γ : Type} (ec : γ → List Bool) (g : γ → ℤ) :
    IsGapPHardTuring ec g =
      (∀ {α αΓ : Type} (ea : α → List αΓ) (f : α → ℤ),
        InExactGapP ea f →
          FuncPolyTimeTuringReducible ea encodeIntBinary ec encodeIntBinary f g) := by
  rfl

/-- Characterization of `IsGapPHardTuring`. -/
@[simp, grind =] theorem isGapPHardTuring_iff {γ : Type} {ec : γ → List Bool} {g : γ → ℤ} :
    IsGapPHardTuring ec g ↔
      ∀ {α αΓ : Type} (ea : α → List αΓ) (f : α → ℤ),
        InExactGapP ea f → FuncPolyTimeTuringReducible ea encodeIntBinary ec encodeIntBinary f g :=
  Iff.rfl

/-- An integer-valued function `g : γ → ℤ` (with binary input encoding `ec`) is `GapP`-complete
under polynomial-time Turing reductions if `g ∈ GapP` and `g` is `GapP`-hard under Turing
reductions. -/
def IsGapPCompleteTuring {γ : Type} (ec : γ → List Bool) (g : γ → ℤ) : Prop :=
  InExactGapP ec g ∧ IsGapPHardTuring ec g

/-- Unfolding lemma for `IsGapPCompleteTuring`. -/
theorem isGapPCompleteTuring_def {γ : Type} (ec : γ → List Bool) (g : γ → ℤ) :
    IsGapPCompleteTuring ec g = (InExactGapP ec g ∧ IsGapPHardTuring ec g) := by rfl

/-- Characterization of `IsGapPCompleteTuring`. -/
@[simp, grind =] theorem isGapPCompleteTuring_iff {γ : Type} {ec : γ → List Bool} {g : γ → ℤ} :
    IsGapPCompleteTuring ec g ↔ InExactGapP ec g ∧ IsGapPHardTuring ec g :=
  Iff.rfl

private lemma length_encodeBinaryNat_le_of_le_two_pow {n k : ℕ} (hn : n ≤ 2 ^ k) :
    (encodeBinaryNat n).length ≤ k + 1 := by
  calc (encodeBinaryNat n).length ≤ Nat.log 2 n + 1 := length_encodeBinaryNat_le n
    _ ≤ Nat.log 2 (2 ^ k) + 1 := Nat.add_le_add_right (Nat.log_mono_right hn) 1
    _ = k + 1 := by rw [Nat.log_pow (by decide : 1 < 2)]

private lemma exists_poly_bound_funcOracle_of_inGapP {γ : Type} {ec : γ → List Bool} {g : γ → ℤ}
    (hg : InExactGapP ec g) :
    ∃ B : Polynomial ℕ,
      ∀ w : List Bool, (funcOracle ec encodeIntBinary g w).length ≤ B.eval w.length := by
  classical
  obtain ⟨f₁, f₂, hf₁, hf₂, hg_eq⟩ := inExactGapP_iff.mp hg
  obtain ⟨q₁, _, _, hV₁⟩ := inSharpP_iff_fin.mp hf₁
  obtain ⟨q₂, _, _, hV₂⟩ := inSharpP_iff_fin.mp hf₂
  refine ⟨q₁ + q₂ + Polynomial.C 2, fun w ↦ ?_⟩
  by_cases hex : ∃ c : γ, ec c = w
  · rw [funcOracle_def, dite_eq_left hex, encodeIntBinary_def, List.length_cons]
    set c := hex.choose
    have hcw : (ec c).length = w.length := congrArg List.length hex.choose_spec
    have h1 : f₁ c ≤ 2 ^ (q₁.eval w.length) := by
      rw [hV₁ c, hcw]
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (q₁.eval w.length) → Bool)).card
            := Finset.card_le_univ _
        _ = 2 ^ (q₁.eval w.length) := by simp
    have h2 : f₂ c ≤ 2 ^ (q₂.eval w.length) := by
      rw [hV₂ c, hcw]
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (q₂.eval w.length) → Bool)).card
            := Finset.card_le_univ _
        _ = 2 ^ (q₂.eval w.length) := by simp
    have habs : (g c).natAbs ≤ 2 ^ ((q₁ + q₂).eval w.length) := by
      have hge1 : 2 ^ (q₁.eval w.length) ≤ 2 ^ ((q₁ + q₂).eval w.length) :=
        Nat.pow_le_pow_right (by decide) (by simp)
      have hge2 : 2 ^ (q₂.eval w.length) ≤ 2 ^ ((q₁ + q₂).eval w.length) :=
        Nat.pow_le_pow_right (by decide) (by simp)
      have hge := hg_eq c
      omega
    have hlen := length_encodeBinaryNat_le_of_le_two_pow habs
    simp only [Polynomial.eval_add, Polynomial.eval_C] at hlen ⊢
    omega
  · rw [funcOracle_eq_nil_of_not_mem_range ec encodeIntBinary g hex]; simp

private theorem isGapPHardTuring_of_charReduction {γ : Type} (ec : γ → List Bool) (g : γ → ℤ)
    (hinj : Function.Injective ec) (hg : InExactGapP ec g)
    (hcomp : ∃ φ : CharPartitionInput → γ,
      ComputableInPolyTime encodeCharPartitionUnary ec φ ∧
      ∀ x : CharPartitionInput, g (φ x) = charPartitionVal x) :
    IsGapPHardTuring ec g := by
  obtain ⟨φ, hφP, hφg⟩ := hcomp
  have hOB : ∃ B : Polynomial ℕ,
      ∀ w : List Bool, (funcOracle ec encodeIntBinary g w).length ≤ B.eval w.length :=
    exists_poly_bound_funcOracle_of_inGapP hg
  rw [isGapPHardTuring_iff]
  intro α αΓ ea f hf
  obtain ⟨r₁, r₂, hr₁P, hr₂P, _, hU, _, _, hval⟩ := exists_gapP_to_charPartition_reduction hf
  let O := funcOracle ec encodeIntBinary g
  rw [funcPolyTimeTuringReducible_iff]
  let qIn : _ → γ := fun x ↦ φ (joinCharPartitionInput (r₁ x) (r₂ x))
  have hqInP : ComputableInPolyTime ea ec qIn := hU.comp hφP
  have hqBits : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ ec (qIn x)) :=
    hqInP.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hQueryBits : FuncOracleComputableInPolyTime O ea (id : List Bool → List Bool)
      (fun x ↦ O (ec (qIn x))) :=
    (hqBits.toFuncOracle O).comp hOB (FuncOracleComputableInPolyTime.singleQuery O)
  have hQueryInt : FuncOracleComputableInPolyTime O ea encodeIntBinary (fun x ↦ g (qIn x)) := by
    have hOeq : ∀ x, O (ec (qIn x)) = encodeIntBinary (g (qIn x)) :=
      fun x ↦ funcOracle_apply_of_injective hinj encodeIntBinary g (qIn x)
    rcases funcOracleComputableInPolyTime_iff.mp hQueryBits with ⟨M⟩
    exact funcOracleComputableInPolyTime_iff.mpr
      ⟨{ M with outputsFun := fun x ↦ by simpa [hOeq x] using M.outputsFun x }⟩
  have hDeltaP : ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges)) :=
    (hr₁P.prodMk hr₂P).comp computableInPolyTime_deltaFactor_binary
  have hDiv : FuncOracleComputableInPolyTime O ea encodeIntBinary
      (fun x ↦ signedTruncDiv (g (qIn x))
        (deltaFactor (joinHypergraph (r₁ x).edges (r₂ x).edges))) :=
    (hQueryInt.prodMk hOB (hDeltaP.toFuncOracle O)).comp hOB
      (computableInPolyTime_signedTruncDiv_binary.toFuncOracle O)
  refine hDiv.of_eq fun x ↦ ?_
  dsimp only [qIn]
  rw [hφg, hval x, signedTruncDiv_mul_left (deltaFactor_pos _)]

/-- **Theorem `thm:strongGapPhard` (`main.tex:1068-1071`)**:
`ComputeCharBinary` (`charPartitionVal` under binary partition encoding `encodeCharPartitionBinary`)
is `GapP`-complete under polynomial-time Turing reductions. -/
theorem computeCharBinary_isGapPCompleteTuring :
    IsGapPCompleteTuring encodeCharPartitionBinary charPartitionVal :=
  isGapPCompleteTuring_iff.mpr
    ⟨charPartitionVal_inGapP_binary,
      isGapPHardTuring_of_charReduction encodeCharPartitionBinary charPartitionVal
        encodeCharPartitionBinary_injective charPartitionVal_inGapP_binary
        ⟨id, computableInPolyTime_partitionUnary_to_binary, fun _ ↦ rfl⟩⟩

/-- **Theorem `thm:strongGapPhard` (unary partition variant)**:
`ComputeCharUnary` (`charPartitionVal` under unary partition encoding `encodeCharPartitionUnary`)
is also `GapP`-complete under polynomial-time Turing reductions. -/
theorem computeCharUnary_isGapPCompleteTuring :
    IsGapPCompleteTuring encodeCharPartitionUnary charPartitionVal :=
  isGapPCompleteTuring_iff.mpr
    ⟨charPartitionVal_inGapP_unary,
      isGapPHardTuring_of_charReduction encodeCharPartitionUnary charPartitionVal
        encodeCharPartitionUnary_injective charPartitionVal_inGapP_unary
        ⟨id, computableInPolyTime_id encodeCharPartitionUnary, fun _ ↦ rfl⟩⟩

/-- **Theorem `thm:strongGapPhard` (unary permutation variant)**:
Evaluating `χ^λ(π)` under unary permutation encoding `encodeCharPermUnary` is `GapP`-complete
under polynomial-time Turing reductions. -/
theorem computeCharPermUnary_isGapPCompleteTuring :
    IsGapPCompleteTuring encodeCharPermUnary charPermVal :=
  isGapPCompleteTuring_iff.mpr
    ⟨charPermVal_inGapP_unary,
      isGapPHardTuring_of_charReduction encodeCharPermUnary charPermVal
        encodeCharPermUnary_injective charPermVal_inGapP_unary
        ⟨toPermInput, computableInPolyTime_toPermInput, charPermVal_toPermInput⟩⟩

/-- **Conjecture `conj:strongGapPhard` (`main.tex:1075-1078`)**:
`ComputeCharBinary` is `GapP`-complete under polynomial-time many-one (parsimonious) reductions:
every binary `GapP` function `f : List Bool → ℤ` equals `charPartitionVal ∘ r` for a
polynomial-time computable `r : List Bool → CharPartitionInput` in binary encoding. -/
def ConjectureStrongGapPHard : Prop :=
  ∀ f : List Bool → ℤ, InExactGapP (id : List Bool → List Bool) f →
    ∃ r : List Bool → CharPartitionInput,
      ComputableInPolyTime (id : List Bool → List Bool) encodeCharPartitionBinary r ∧
      ∀ x : List Bool, f x = charPartitionVal (r x)

/-- Unfolding lemma for `ConjectureStrongGapPHard`. -/
theorem conjectureStrongGapPHard_def :
    ConjectureStrongGapPHard =
      (∀ f : List Bool → ℤ, InExactGapP (id : List Bool → List Bool) f →
        ∃ r : List Bool → CharPartitionInput,
          ComputableInPolyTime (id : List Bool → List Bool) encodeCharPartitionBinary r ∧
          ∀ x : List Bool, f x = charPartitionVal (r x)) := by rfl

/-- Characterization of `ConjectureStrongGapPHard`. -/
@[simp, grind =] theorem conjectureStrongGapPHard_iff :
    ConjectureStrongGapPHard ↔
      ∀ f : List Bool → ℤ, InExactGapP (id : List Bool → List Bool) f →
        ∃ r : List Bool → CharPartitionInput,
          ComputableInPolyTime (id : List Bool → List Bool) encodeCharPartitionBinary r ∧
          ∀ x : List Bool, f x = charPartitionVal (r x) :=
  Iff.rfl

end TheoremStrongGapP

/-! ### Section 6: Section 5.6 Implications and Joint Non-Vacuity Witnesses -/

section ImplicationsAndWitnesses

private theorem inNP_inPP_bool {A : Set (List Bool)}
    (hA : InNP (id : List Bool → List Bool) A) :
    InPP (id : List Bool → List Bool) A := by
  obtain ⟨f, hf, hAf⟩ := inNP_iff_exists_inSharpP_pos.mp hA
  exact inPP_iff_exists_inGapP_pos.mpr ⟨fun w ↦ (f w : ℤ), hf.inGapP, fun w ↦ by
    rw [hAf w]; exact Int.natCast_pos.symm⟩

private theorem inP_eq_inPH_of_inP_of_isUniversalPPHard {β : Type} {eb : β → List Bool}
    {L₀ : Set β} (hP : InP eb L₀) (hHard : IsUniversalPPHard eb L₀) :
    (∀ A : Set (List Bool),
        InNP (id : List Bool → List Bool) A ↔ InP (id : List Bool → List Bool) A) ∧
      (∀ {α αΓ : Type} (ea : α → List αΓ) (A : Set α),
        InPH ea A ↔ InP ea A) := by
  have hNP_sub_P : ∀ {α αΓ : Type} {ea : α → List αΓ} {A : Set α}, InNP ea A → InP ea A := by
    intro α αΓ ea A hA
    obtain ⟨enc, B, henc, hB, hAB⟩ :=
      (inSigmaP_iff_inSigmaPAlt.mp (inSigmaP_one_iff_inNP.mpr hA)).exists_bool_pushforward
    have hBNP : InNP (id : List Bool → List Bool) B :=
      inSigmaP_one_iff_inNP.mp (inSigmaP_iff_inSigmaPAlt.mpr hB)
    have hBP : InP (id : List Bool → List Bool) B :=
      hP.of_manyOneReducible (isUniversalPPHard_iff.mp hHard _ B (inNP_inPP_bool hBNP))
    exact hBP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨enc, henc, hAB⟩)
  have hAlt_sub_P : ∀ (k : ℕ) {α αΓ : Type} {ea : α → List αΓ} {A : Set α},
      InSigmaPAlt ea k A → InP ea A := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hA; exact inSigmaPAlt_zero.mp hA
    | succ k ih =>
      intro α αΓ ea A hA
      obtain ⟨q, S, hSc, hAS⟩ := inSigmaPAlt_succ.mp hA
      have hSP : InP (encodeProdList ea id) S := by
        have hScP := ih hSc
        simpa using hScP.compl
      obtain ⟨d, hdS, hdP⟩ := inP_iff.mp hSP
      have hFinPair : Finite (αΓ ⊕ Bool) := by
        rcases computableInPolyTime_iff.mp hdP with ⟨M⟩
        let _ := M.tm.Γk₀Fin
        exact Finite.of_equiv _ M.inputAlphabet
      have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
      have hlen : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool
          (fun p : α × List Bool ↦ decide (p.2.length = q.eval (ea p.1).length)) :=
        (((computableInPolyTime_snd ea (id : List Bool → List Bool)).comp
            (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
          ((computableInPolyTime_fst ea (id : List Bool → List Bool)).comp
            (computableInPolyTime_evalPoly_unary ea q))).comp computableInPolyTime_eq_unary
      have hANP : InNP ea A := inNP_iff.mpr
        ⟨q, fun p ↦ decide (p.2.length = q.eval (ea p.1).length) && d p, hlen.and hdP,
          fun x ↦ (hAS x).trans (by
            refine ⟨fun ⟨w, hw, hS⟩ ↦ ⟨w, le_of_eq hw, ?_⟩, fun ⟨w, _, h⟩ ↦ ?_⟩
            · simp [hw, (hdS (x, w)).mp hS]
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact ⟨w, h.1, (hdS (x, w)).mpr h.2⟩)⟩
      exact hNP_sub_P hANP
  refine ⟨fun A ↦ ⟨hNP_sub_P, fun hA ↦
      inSigmaP_one_iff_inNP.mp (inSigmaP_mono (Nat.zero_le 1) (inSigmaP_zero.mpr hA))⟩,
    fun ea A ↦ ⟨fun hA ↦ ?_, fun hA ↦ inPH_iff.mpr ⟨0, inSigmaP_zero.mpr hA⟩⟩⟩
  obtain ⟨k, hk⟩ := inPH_iff.mp hA
  exact hAlt_sub_P k (inSigmaP_iff_inSigmaPAlt.mp hk)

/-- **Section 5.6 implication (1) (`main.tex:1143-1145`) (permutation encoding)**:
If character nonnegativity `{(n, λ, π) | χ^λ(π) ≥ 0}` can be decided in polynomial time, then
`P = NP` and the entire polynomial hierarchy collapses to `P`. -/
theorem inP_charNonnegPerm_implies_inP_eq_inPH
    (hP : InP encodeCharPermUnary charNonnegPermLang) :
    (∀ A : Set (List Bool),
        InNP (id : List Bool → List Bool) A ↔ InP (id : List Bool → List Bool) A) ∧
      (∀ {α αΓ : Type} (ea : α → List αΓ) (A : Set α),
        InPH ea A ↔ InP ea A) :=
  inP_eq_inPH_of_inP_of_isUniversalPPHard hP charNonnegPermLang_isUniversalPPHard_unary

/-- **Section 5.6 implication (1) (partition encoding, binary)**:
If `{(n, λ, μ) | χ^λ(μ) ≥ 0}` in binary partition encoding can be decided in polynomial time, then
`P = NP` and `PH = P`. -/
theorem inP_charNonnegPartition_binary_implies_inP_eq_inPH
    (hP : InP encodeCharPartitionBinary charNonnegPartitionLang) :
    (∀ A : Set (List Bool),
        InNP (id : List Bool → List Bool) A ↔ InP (id : List Bool → List Bool) A) ∧
      (∀ {α αΓ : Type} (ea : α → List αΓ) (A : Set α),
        InPH ea A ↔ InP ea A) :=
  inP_eq_inPH_of_inP_of_isUniversalPPHard hP charNonnegPartitionLang_isUniversalPPHard_binary

/-- **Joint intended-domain non-vacuity witness**: `CharPermInput` and `CharPartitionInput`
simultaneously exhibit strictly positive (`χ^{(2,1)}(1,1,1) = 2`), zero (`χ^{(2,1)}(2,1) = 0`),
and strictly negative (`concrete_joinCharPartitionInput_neg`) Specht character values, witnessing
that `charZeroPermLang`, `charNonnegPermLang`, `charZeroPartitionLang`, and
`charNonnegPartitionLang` are all genuinely nontrivial (neither empty nor universal). -/
theorem charPerm_nontrivial_signs :
    (∃ x : CharPermInput, 0 < charPermVal x ∧ x ∉ charZeroPermLang ∧ x ∈ charNonnegPermLang) ∧
      (∃ x : CharPermInput, charPermVal x = 0 ∧ x ∈ charZeroPermLang ∧ x ∈ charNonnegPermLang) ∧
      (∃ x : CharPermInput, charPermVal x < 0 ∧ x ∉ charZeroPermLang ∧ x ∉ charNonnegPermLang) := by
  let lam21 : Nat.Partition 3 := partitionOfPosList [2, 1] (by decide)
  let mu111 : Nat.Partition 3 := partitionOfPosList [1, 1, 1] (by decide)
  have hpos : charPartitionVal ⟨3, lam21, mu111⟩ = 2 := by
    rw [charPartitionVal_def]
    exact spechtCharValue_two_one_ones
  have hzero : charPartitionVal ⟨3, lam21, lam21⟩ = 0 := by
    rw [charPartitionVal_def,
      spechtCharValue_eq_sum_sign_orderedSetPartitionCount lam21 (ℓ := 2) (by decide) [2, 1]
        (by decide) rfl]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
    have hparts : partitionPartsList lam21 = [2, 1] :=
      partitionPartsList_partitionOfPosList_of_pairwise [2, 1] (by decide) (by decide)
    have hbin1 : shiftedBinSizes lam21 2 1 = [2, 1] := by
      rw [shiftedBinSizes_def, hparts]; decide
    have hbin2 : shiftedBinSizes lam21 2 (Equiv.swap 0 1) = [3, 0] := by
      rw [shiftedBinSizes_def, hparts]; decide
    rw [map_one, hsign, Units.val_one, Units.val_neg, Units.val_one, one_mul, neg_one_mul,
      hbin1, hbin2, orderedSetPartitionCount_eq_card_filter,
      orderedSetPartitionCount_eq_card_filter]
    decide
  let E₁ : Computability.ThreeDMHypergraph := ⟨1, {(0, 0, 0)}⟩
  let E₂ : Computability.ThreeDMHypergraph := ⟨2, {(0, 0, 0), (1, 1, 1), (0, 1, 1), (1, 0, 0)}⟩
  have hneg : charPartitionVal (joinCharPartitionInput E₁ E₂) < 0 :=
    concrete_joinCharPartitionInput_neg
  refine ⟨⟨toPermInput ⟨3, lam21, mu111⟩, ?_, ?_, ?_⟩,
    ⟨toPermInput ⟨3, lam21, lam21⟩, ?_, ?_, ?_⟩,
    ⟨toPermInput (joinCharPartitionInput E₁ E₂), ?_, ?_, ?_⟩⟩
  · rw [charPermVal_toPermInput, hpos]; decide
  · simp [charPermVal_toPermInput, hpos]
  · simp [charPermVal_toPermInput, hpos]
  · rw [charPermVal_toPermInput, hzero]
  · simp [charPermVal_toPermInput, hzero]
  · simp [charPermVal_toPermInput, hzero]
  · rw [charPermVal_toPermInput]; exact hneg
  · simp only [mem_charZeroPermLang_iff, charPermVal_toPermInput]; omega
  · simp only [mem_charNonnegPermLang_iff, charPermVal_toPermInput]; omega

end ImplicationsAndWitnesses

end Papers.arxiv_2207_05423
