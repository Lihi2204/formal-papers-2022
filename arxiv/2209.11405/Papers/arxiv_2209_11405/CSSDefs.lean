module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Cross, Zhiyang He, Anand Natarajan,
   Mario Szegedy, Guanyu Zhu, "Quantum Locally Testable Code with Constant Soundness",
   arXiv:2209.11405 (v3), https://arxiv.org/abs/2209.11405, DOI:
   https://doi.org/10.22331/q-2024-10-18-1501. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import PaperLib.InformationTheory.Coding.CSSCode
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Tactic.FinCases

/-!
# Classical LTCs, CSS Quantum Codes, Coset States, and Basic Operators

This module formalizes the foundational definitions and basic theorems of Section 2
(*Preliminaries*) of Andrew Cross, Zhiyang He, Anand Natarajan, Mario Szegedy, and Guanyu Zhu,
*Quantum Locally Testable Code with Constant Soundness* (`arXiv:2209.11405v3`), under standard
Lean axioms:

1. **Parity-check matrix locality and classical locally testable codes (Section 2,
   Definition 2.3)**: `rowWeight`, `colWeight`, `HasRowWeightLe`, `HasColWeightLe`, `HasLocalityLe`,
   `HasSoundness`, `hasSoundness_iff_div`, `IsClassicalLTC`, `IsLDPCClassicalLTC`, monotonicity
   lemmas, and positive/negative benchmark witnesses on `rep2ParityCheck = [1, 1]`.
2. **Calderbank–Shor–Steane (CSS) quantum codes, coset states, and Fact 2.2 (Section 2,
   Definition 2.1, Equation 1, Fact 2.2)**: `CSSCode`, component codes `cX`, `cZ` and stabilizer
   duals `cXDual`, `cZDual`, Euclidean dual identities, `cXDual ≤ cZ`, `cZDual ≤ cX`, `QubitSpace`,
   `pauliX`, `pauliZ`, normalized CSS coset states `cosetState` and their stabilization, logical
   dimension `logicalDim`, `cosetMinWeight`, CSS distances `distX`, `distZ`, `minDist`, the
   distance lower bounds `hammingMinDist_cX_le_distX`, `hammingMinDist_cZ_le_distZ`,
   `min_hammingMinDist_le_minDist`, the coset-state spanning characterization
   `CSSCode.codeSpace_eq_span_cosetState`, and the Hilbert-space dimension theorem
   `CSSCode.finrank_codeSpace`.
3. **Basic quantum operators and CSS check projectors**: `pauliWeight`, `stateNormSq`,
   `expectation`, `walshHadamard`, `CSSCode.projX`, `CSSCode.projZ`, and `CSSCode.codeSpace`.

## Main declarations
* `Papers.arxiv_2209_11405.rowWeight`, `Papers.arxiv_2209_11405.colWeight`,
  `Papers.arxiv_2209_11405.HasRowWeightLe`, `Papers.arxiv_2209_11405.HasColWeightLe`,
  `Papers.arxiv_2209_11405.HasLocalityLe`, `Papers.arxiv_2209_11405.HasSoundness`,
  `Papers.arxiv_2209_11405.hasSoundness_iff_div`,
  `Papers.arxiv_2209_11405.IsClassicalLTC`, `Papers.arxiv_2209_11405.IsLDPCClassicalLTC`.
* `Papers.arxiv_2209_11405.CSSCode`, `Papers.arxiv_2209_11405.CSSCode.cX`,
  `Papers.arxiv_2209_11405.CSSCode.cZ`, `Papers.arxiv_2209_11405.CSSCode.cXDual`,
  `Papers.arxiv_2209_11405.CSSCode.cZDual`, `Papers.arxiv_2209_11405.QubitSpace`,
  `Papers.arxiv_2209_11405.pauliX`, `Papers.arxiv_2209_11405.pauliZ`,
  `Papers.arxiv_2209_11405.cosetState`, `Papers.arxiv_2209_11405.CSSCode.logicalDim`,
  `Papers.arxiv_2209_11405.cosetMinWeight`, `Papers.arxiv_2209_11405.CSSCode.distX`,
  `Papers.arxiv_2209_11405.CSSCode.distZ`, `Papers.arxiv_2209_11405.CSSCode.minDist`,
  `Papers.arxiv_2209_11405.CSSCode.codeSpace`,
  `Papers.arxiv_2209_11405.CSSCode.codeSpace_eq_span_cosetState`,
  `Papers.arxiv_2209_11405.CSSCode.finrank_codeSpace`.

## Source correspondence
* `main.tex`:
  * Definition 2.1 & Equation (1) (lines 251–257): `CSSCode`, `pauliX`, `pauliZ`, `cosetState`,
    `pauliX_cosetState`, `pauliZ_cosetState`, `CSSCode.codeSpace`,
    `CSSCode.codeSpace_eq_span_cosetState`.
  * Fact 2.2 (lines 259–261): `CSSCode.logicalDim`, `CSSCode.finrank_codeSpace`,
    `CSSCode.finrank_cZ_quotient_cXDual`, `CSSCode.finrank_cX_quotient_cZDual`,
    `CSSCode.hammingMinDist_cX_le_distX`, `CSSCode.hammingMinDist_cZ_le_distZ`,
    `CSSCode.min_hammingMinDist_le_minDist`.
  * Definition 2.3 & Equation (2) (lines 265–271): `HasRowWeightLe`, `HasSoundness`,
    `hasSoundness_iff_div`, `IsClassicalLTC`, `IsLDPCClassicalLTC`.
-/

public section
noncomputable section
open Finset Function Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2209_11405

/-! ### Section 1: Parity-Check Matrix Locality and Classical Locally Testable Codes -/

section ClassicalLTC
variable {ρ ι : Type*}

/-- The Hamming weight of row `r` of a binary matrix `H`. -/
def rowWeight [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ρ) : ℕ := hammingNorm (H.row r)
/-- Definitional expansion of `rowWeight`. -/
theorem rowWeight_def [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ρ) :
    rowWeight H r = hammingNorm (H.row r) := by rfl

/-- The Hamming weight of column `i` of a binary matrix `H`. -/
def colWeight [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (i : ι) : ℕ := hammingNorm (H.col i)
/-- Definitional expansion of `colWeight`. -/
theorem colWeight_def [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (i : ι) :
    colWeight H i = hammingNorm (H.col i) := by rfl

/-- Every row of `H` has Hamming weight at most `w`. -/
def HasRowWeightLe [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) : Prop :=
  ∀ r : ρ, rowWeight H r ≤ w
/-- Definitional expansion of `HasRowWeightLe`. -/
theorem hasRowWeightLe_def [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) :
    HasRowWeightLe H w = (∀ r : ρ, rowWeight H r ≤ w) := by rfl
/-- Equivalence characterization of `HasRowWeightLe`. -/
@[simp, grind =] theorem hasRowWeightLe_iff [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {w : ℕ} :
    HasRowWeightLe H w ↔ ∀ r : ρ, rowWeight H r ≤ w := by rfl

/-- Every column of `H` has Hamming weight at most `w`. -/
def HasColWeightLe [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) : Prop :=
  ∀ i : ι, colWeight H i ≤ w
/-- Definitional expansion of `HasColWeightLe`. -/
theorem hasColWeightLe_def [Fintype ρ] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) :
    HasColWeightLe H w = (∀ i : ι, colWeight H i ≤ w) := by rfl
/-- Equivalence characterization of `HasColWeightLe`. -/
@[simp, grind =] theorem hasColWeightLe_iff [Fintype ρ] {H : Matrix ρ ι (ZMod 2)} {w : ℕ} :
    HasColWeightLe H w ↔ ∀ i : ι, colWeight H i ≤ w := by rfl

/-- A parity-check matrix `H` has locality (both row and column weights) bounded by `w`. -/
def HasLocalityLe [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) : Prop :=
  HasRowWeightLe H w ∧ HasColWeightLe H w
/-- Definitional expansion of `HasLocalityLe`. -/
theorem hasLocalityLe_def [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (w : ℕ) :
    HasLocalityLe H w = (HasRowWeightLe H w ∧ HasColWeightLe H w) := by rfl
/-- Equivalence characterization of `HasLocalityLe`. -/
@[simp, grind =] theorem hasLocalityLe_iff [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {w : ℕ} : HasLocalityLe H w ↔ HasRowWeightLe H w ∧ HasColWeightLe H w := by rfl

/-- Monotonicity of `HasRowWeightLe` in the weight bound. -/
theorem HasRowWeightLe.mono [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {w₁ w₂ : ℕ}
    (h : HasRowWeightLe H w₁) (hw : w₁ ≤ w₂) : HasRowWeightLe H w₂ := fun r ↦ (h r).trans hw
/-- Monotonicity of `HasColWeightLe` in the weight bound. -/
theorem HasColWeightLe.mono [Fintype ρ] {H : Matrix ρ ι (ZMod 2)} {w₁ w₂ : ℕ}
    (h : HasColWeightLe H w₁) (hw : w₁ ≤ w₂) : HasColWeightLe H w₂ := fun i ↦ (h i).trans hw
/-- Monotonicity of `HasLocalityLe` in the weight bound. -/
theorem HasLocalityLe.mono [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {w₁ w₂ : ℕ}
    (h : HasLocalityLe H w₁) (hw : w₁ ≤ w₂) : HasLocalityLe H w₂ := ⟨h.1.mono hw, h.2.mono hw⟩

/-- Classical local testability soundness `r` for a parity-check matrix `H : Matrix ρ ι (ZMod 2)`
in cleared-denominator form:
$r \cdot |\rho| \cdot d_{\mathrm{H}}(x, \ker H) \le |\iota| \cdot |Hx|$ for all
$x \in \mathbb{F}_2^\iota$. -/
def HasSoundness [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) : Prop :=
  ∀ x : ι → ZMod 2,
    r * (Fintype.card ρ : ℝ) * (TauCeti.hammingDistInf x (H.checkedBy : Set (ι → ZMod 2)) : ℝ) ≤
      (Fintype.card ι : ℝ) * (hammingNorm (H *ᵥ x) : ℝ)
/-- Definitional expansion of `HasSoundness`. -/
theorem hasSoundness_def [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) :
    HasSoundness H r = (∀ x : ι → ZMod 2,
      r * (Fintype.card ρ : ℝ) * (TauCeti.hammingDistInf x (H.checkedBy : Set (ι → ZMod 2)) : ℝ) ≤
        (Fintype.card ι : ℝ) * (hammingNorm (H *ᵥ x) : ℝ)) := by rfl
/-- Equivalence characterization of `HasSoundness`. -/
@[simp, grind =] theorem hasSoundness_iff [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} : HasSoundness H r ↔ ∀ x : ι → ZMod 2,
      r * (Fintype.card ρ : ℝ) * (TauCeti.hammingDistInf x (H.checkedBy : Set (ι → ZMod 2)) : ℝ) ≤
        (Fintype.card ι : ℝ) * (hammingNorm (H *ᵥ x) : ℝ) := by rfl

/-- **Normalized fraction form of classical soundness**: when `0 < Fintype.card ρ` and
`0 < Fintype.card ι`, `HasSoundness H r` is equivalent to
$\frac{r}{|\iota|} d_{\mathrm{H}}(x, \ker H) \le \frac{1}{|\rho|} |Hx|$ for all $x$. -/
theorem hasSoundness_iff_div [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {r : ℝ}
    (hρ : 0 < Fintype.card ρ) (hι : 0 < Fintype.card ι) :
    HasSoundness H r ↔ ∀ x : ι → ZMod 2,
      (r / (Fintype.card ι : ℝ)) *
          (TauCeti.hammingDistInf x (H.checkedBy : Set (ι → ZMod 2)) : ℝ) ≤
        (hammingNorm (H *ᵥ x) : ℝ) / (Fintype.card ρ : ℝ) := by
  have hρ' : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.mpr hρ
  have hι' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  rw [hasSoundness_iff]; refine forall_congr' fun x ↦ ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hι' hρ']; ring_nf

/-- Every parity-check matrix has soundness `0`. -/
theorem hasSoundness_zero [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) :
    HasSoundness H 0 := by rw [hasSoundness_iff]; intro x; simp only [zero_mul]; positivity

/-- Monotonicity of `HasSoundness`: if `H` has soundness `r₂` and `r₁ ≤ r₂`, then `H` has
soundness `r₁`. -/
theorem HasSoundness.mono [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)} {r₁ r₂ : ℝ}
    (h : HasSoundness H r₂) (hr : r₁ ≤ r₂) : HasSoundness H r₁ := fun x ↦
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (h x)

/-- A parity-check matrix `H` defines a classical locally testable code with soundness `r` and
check weight `w` if all rows of `H` have weight at most `w` and `H` has soundness `r`. -/
def IsClassicalLTC [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) (w : ℕ) : Prop :=
  HasRowWeightLe H w ∧ HasSoundness H r
/-- Definitional expansion of `IsClassicalLTC`. -/
theorem isClassicalLTC_def [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) (w : ℕ) :
    IsClassicalLTC H r w = (HasRowWeightLe H w ∧ HasSoundness H r) := by rfl
/-- Equivalence characterization of `IsClassicalLTC`. -/
@[simp, grind =] theorem isClassicalLTC_iff [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} {w : ℕ} : IsClassicalLTC H r w ↔ HasRowWeightLe H w ∧ HasSoundness H r := by rfl

/-- A parity-check matrix `H` defines an LDPC classical locally testable code with soundness `r`
and locality `w` if both row and column weights are at most `w` and `H` has soundness `r`. -/
def IsLDPCClassicalLTC [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) (w : ℕ) : Prop :=
  HasLocalityLe H w ∧ HasSoundness H r
/-- Definitional expansion of `IsLDPCClassicalLTC`. -/
theorem isLDPCClassicalLTC_def [Fintype ρ] [Fintype ι] (H : Matrix ρ ι (ZMod 2)) (r : ℝ) (w : ℕ) :
    IsLDPCClassicalLTC H r w = (HasLocalityLe H w ∧ HasSoundness H r) := by rfl
/-- Equivalence characterization of `IsLDPCClassicalLTC`. -/
@[simp, grind =] theorem isLDPCClassicalLTC_iff [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} {w : ℕ} : IsLDPCClassicalLTC H r w ↔ HasLocalityLe H w ∧ HasSoundness H r := by rfl

/-- Every LDPC classical locally testable code is a classical locally testable code. -/
theorem IsLDPCClassicalLTC.isClassicalLTC [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r : ℝ} {w : ℕ} (h : IsLDPCClassicalLTC H r w) : IsClassicalLTC H r w := ⟨h.1.1, h.2⟩
/-- Monotonicity of `IsClassicalLTC` in soundness and check weight. -/
theorem IsClassicalLTC.mono [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r₁ r₂ : ℝ} {w₁ w₂ : ℕ} (h : IsClassicalLTC H r₂ w₁) (hr : r₁ ≤ r₂) (hw : w₁ ≤ w₂) :
    IsClassicalLTC H r₁ w₂ := ⟨h.1.mono hw, h.2.mono hr⟩
/-- Monotonicity of `IsLDPCClassicalLTC` in soundness and locality bound. -/
theorem IsLDPCClassicalLTC.mono [Fintype ρ] [Fintype ι] {H : Matrix ρ ι (ZMod 2)}
    {r₁ r₂ : ℝ} {w₁ w₂ : ℕ} (h : IsLDPCClassicalLTC H r₂ w₁) (hr : r₁ ≤ r₂) (hw : w₁ ≤ w₂) :
    IsLDPCClassicalLTC H r₁ w₂ := ⟨h.1.mono hw, h.2.mono hr⟩

/-- The `1 × 2` parity-check matrix $H_0 = [1, 1]$ of the binary length-`2` repetition code
$\{00, 11\}$. -/
def rep2ParityCheck : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `rep2ParityCheck`. -/
@[simp] theorem rep2ParityCheck_apply (r : Fin 1) (i : Fin 2) : rep2ParityCheck r i = 1 := by rfl

/-- Orthogonality identity `rep2ParityCheck * rep2ParityCheckᵀ = 0`. -/
theorem rep2ParityCheck_mul_transpose : rep2ParityCheck * rep2ParityCheckᵀ = 0 := by decide

/-- Membership in `rep2ParityCheck.checkedBy` holds if and only if the two coordinates are equal. -/
theorem mem_checkedBy_rep2ParityCheck_iff (x : Fin 2 → ZMod 2) :
    x ∈ rep2ParityCheck.checkedBy ↔ x 0 = x 1 := by
  rw [Matrix.mem_checkedBy_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    simp only [rep2ParityCheck, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      one_mul, Pi.zero_apply] at h0
    exact CharTwo.add_eq_zero.mp h0
  · ext i; fin_cases i
    simp [rep2ParityCheck, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h,
      CharTwo.add_self_eq_zero]

/-- Explicit syndrome weight of `x : Fin 2 → ZMod 2` under `rep2ParityCheck`. -/
theorem hammingNorm_rep2ParityCheck_mulVec (x : Fin 2 → ZMod 2) :
    hammingNorm (rep2ParityCheck *ᵥ x) = if x 0 = x 1 then 0 else 1 := by
  simp only [rep2ParityCheck, hammingNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, one_mul]
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; fin_cases i; simp [h, CharTwo.add_self_eq_zero]
  · have hsub : (Finset.univ.filter fun i : Fin 1 ↦ ¬x 0 + x 1 = 0) = {0} := by
      ext i; fin_cases i; simp [CharTwo.add_eq_zero, h]
    rw [hsub, Finset.card_singleton]

/-- Explicit point-to-code distance from `x : Fin 2 → ZMod 2` to `rep2ParityCheck.checkedBy`. -/
theorem hammingDistInf_checkedBy_rep2ParityCheck (x : Fin 2 → ZMod 2) :
    TauCeti.hammingDistInf x (rep2ParityCheck.checkedBy : Set (Fin 2 → ZMod 2)) =
      if x 0 = x 1 then 0 else 1 := by
  split_ifs with h
  · exact TauCeti.hammingDistInf_eq_zero_of_mem ((mem_checkedBy_rep2ParityCheck_iff x).mpr h)
  · apply le_antisymm
    · let c : Fin 2 → ZMod 2 := fun _ ↦ x 1
      have hc : c ∈ rep2ParityCheck.checkedBy := (mem_checkedBy_rep2ParityCheck_iff c).mpr rfl
      refine (TauCeti.hammingDistInf_le hc).trans ?_
      have hsub : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ c i) = {0} := by
        ext i; fin_cases i <;> simp [c, h]
      change (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ c i).card ≤ 1
      rw [hsub, Finset.card_singleton]
    · obtain ⟨c, hc, hdist⟩ :=
        TauCeti.exists_mem_hammingDist_eq_hammingDistInf x ⟨0, rep2ParityCheck.checkedBy.zero_mem⟩
      rw [← hdist, Nat.succ_le_iff, hammingDist_pos]
      intro hxc; subst hxc; exact h ((mem_checkedBy_rep2ParityCheck_iff x).mp hc)

/-- **Positive benchmark witness**: `rep2ParityCheck` has classical soundness `2`. -/
theorem hasSoundness_rep2ParityCheck : HasSoundness rep2ParityCheck 2 := by
  rw [hasSoundness_iff]; intro x
  rw [hammingDistInf_checkedBy_rep2ParityCheck, hammingNorm_rep2ParityCheck_mulVec]
  split_ifs <;> norm_num

/-- **Positive benchmark witness**: `rep2ParityCheck` is an LDPC classical LTC with soundness `2`
and locality `2`. -/
theorem isLDPCClassicalLTC_rep2ParityCheck : IsLDPCClassicalLTC rep2ParityCheck 2 2 := by
  refine ⟨⟨fun r ↦ ?_, fun i ↦ ?_⟩, hasSoundness_rep2ParityCheck⟩
  · fin_cases r; decide
  · fin_cases i <;> decide

/-- **Negative benchmark witness**: `rep2ParityCheck` does not have classical soundness `3`. -/
theorem not_hasSoundness_rep2ParityCheck_three : ¬ HasSoundness rep2ParityCheck 3 := by
  rw [hasSoundness_iff]; intro h
  have h10 := h ![1, 0]
  rw [hammingDistInf_checkedBy_rep2ParityCheck, hammingNorm_rep2ParityCheck_mulVec] at h10
  norm_num at h10

end ClassicalLTC

/-! ### Section 2: CSS Quantum Codes, Qubit Hilbert Space, Coset States, and Fact 2.2 -/

section CSSCodes
variable {ρX ρZ ι : Type*}

/-- The `n`-qubit state space $(\mathbb{C}^2)^{\otimes \iota}$, represented as complex-valued
wavefunctions on computational basis bitstrings `ι → ZMod 2`. -/
abbrev QubitSpace (ι : Type*) : Type _ := (ι → ZMod 2) → ℂ

/-- The multi-qubit Pauli `X` operator $X^v$ acting on `QubitSpace ι` by bitflip translation
$(X^v \psi)(x) = \psi(x + v)$. -/
def pauliX (v : ι → ZMod 2) : QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ x := ψ (x + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `pauliX`. -/
@[simp, grind =] theorem pauliX_apply (v : ι → ZMod 2) (ψ : QubitSpace ι) (x : ι → ZMod 2) :
    pauliX v ψ x = ψ (x + v) := by rfl
/-- `pauliX 0` is the identity operator. -/
@[simp] theorem pauliX_zero : pauliX (0 : ι → ZMod 2) = LinearMap.id := by ext ψ x; simp
/-- Composition of `pauliX` operators satisfies $X^u X^v = X^{u + v}$. -/
theorem pauliX_add (u v : ι → ZMod 2) (ψ : QubitSpace ι) :
    pauliX u (pauliX v ψ) = pauliX (u + v) ψ := by ext x; simp [add_assoc, add_comm u v]
/-- In `ι → ZMod 2`, every vector satisfies `v + v = 0`. -/
theorem bitvec_add_self (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (v i)
/-- Every `pauliX v` is an involution: $X^v (X^v \psi) = \psi$. -/
@[simp] theorem pauliX_self (v : ι → ZMod 2) (ψ : QubitSpace ι) :
    pauliX v (pauliX v ψ) = ψ := by
  rw [pauliX_add, bitvec_add_self, pauliX_zero, LinearMap.id_apply]

/-- Character identity `(-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val` on
`ZMod 2`. -/
theorem neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have h : (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by revert a b; decide
  exact_mod_cast h

/-- The multi-qubit Pauli `Z` operator $Z^v$ acting on `QubitSpace ι` by phase multiplication
$(Z^v \psi)(x) = (-1)^{(v \cdot x).\mathrm{val}} \psi(x)$. -/
def pauliZ [Fintype ι] (v : ι → ZMod 2) : QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ x := (-1 : ℂ) ^ (v ⬝ᵥ x).val * ψ x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

/-- Pointwise evaluation of `pauliZ`. -/
@[simp, grind =] theorem pauliZ_apply [Fintype ι] (v : ι → ZMod 2) (ψ : QubitSpace ι)
    (x : ι → ZMod 2) : pauliZ v ψ x = (-1 : ℂ) ^ (v ⬝ᵥ x).val * ψ x := by rfl
/-- `pauliZ 0` is the identity operator. -/
@[simp] theorem pauliZ_zero [Fintype ι] : pauliZ (0 : ι → ZMod 2) = LinearMap.id := by
  ext ψ x; simp
/-- Composition of `pauliZ` operators satisfies $Z^u Z^v = Z^{u + v}$. -/
theorem pauliZ_add [Fintype ι] (u v : ι → ZMod 2) (ψ : QubitSpace ι) :
    pauliZ u (pauliZ v ψ) = pauliZ (u + v) ψ := by
  ext x; simp [add_dotProduct, neg_one_pow_val_add, mul_assoc]
/-- Every `pauliZ v` is an involution: $Z^v (Z^v \psi) = \psi$. -/
@[simp] theorem pauliZ_self [Fintype ι] (v : ι → ZMod 2) (ψ : QubitSpace ι) :
    pauliZ v (pauliZ v ψ) = ψ := by
  rw [pauliZ_add, bitvec_add_self, pauliZ_zero, LinearMap.id_apply]

/-- A Calderbank–Shor–Steane (CSS) quantum stabilizer code over $\mathbb{F}_2$, reusing the
canonical `InformationTheory.CSSCode` carrier from `PaperLib.InformationTheory.Coding.CSSCode`.
-/
abbrev CSSCode (ρX ρZ ι : Type*) [Fintype ρX] [Fintype ρZ] [Fintype ι] :=
  InformationTheory.CSSCode (ZMod 2) ρX ρZ ι

variable [Fintype ρX] [Fintype ρZ] [Fintype ι]

namespace CSSCode

/-- The classical `X`-code $C_X = \ker(H_X)$. -/
def cX (Q : CSSCode ρX ρZ ι) : TauCeti.LinearCode (ZMod 2) ι := Q.xCode
/-- Definitional expansion of `CSSCode.cX`. -/
theorem cX_def (Q : CSSCode ρX ρZ ι) : Q.cX = Q.hX.checkedBy := by rfl
/-- The classical `Z`-code $C_Z = \ker(H_Z)$. -/
def cZ (Q : CSSCode ρX ρZ ι) : TauCeti.LinearCode (ZMod 2) ι := Q.zCode
/-- Definitional expansion of `CSSCode.cZ`. -/
theorem cZ_def (Q : CSSCode ρX ρZ ι) : Q.cZ = Q.hZ.checkedBy := by rfl
/-- The `X`-stabilizer row space $C_X^\perp = \mathrm{rowSpan}(H_X)$. -/
def cXDual (Q : CSSCode ρX ρZ ι) : TauCeti.LinearCode (ZMod 2) ι := Q.xStabilizer
/-- Definitional expansion of `CSSCode.cXDual`. -/
theorem cXDual_def (Q : CSSCode ρX ρZ ι) : Q.cXDual = Q.hX.generatedBy := by rfl
/-- The `Z`-stabilizer row space $C_Z^\perp = \mathrm{rowSpan}(H_Z)$. -/
def cZDual (Q : CSSCode ρX ρZ ι) : TauCeti.LinearCode (ZMod 2) ι := Q.zStabilizer
/-- Definitional expansion of `CSSCode.cZDual`. -/
theorem cZDual_def (Q : CSSCode ρX ρZ ι) : Q.cZDual = Q.hZ.generatedBy := by rfl

/-- The transposed orthogonality identity `Q.hZ * Q.hXᵀ = 0`. -/
theorem comm_transpose (Q : CSSCode ρX ρZ ι) : Q.hZ * Q.hXᵀ = 0 :=
  InformationTheory.CSSCode.comm_transpose Q

/-- The dual code obtained by swapping the roles of $H_X$ and $H_Z$. -/
def dual (Q : CSSCode ρX ρZ ι) : CSSCode ρZ ρX ι := ⟨Q.hZ, Q.hX, Q.comm_transpose⟩

/-- The `X`-check matrix of `Q.dual` is `Q.hZ`. -/
@[simp] theorem dual_hX (Q : CSSCode ρX ρZ ι) : Q.dual.hX = Q.hZ := by rfl
/-- The `Z`-check matrix of `Q.dual` is `Q.hX`. -/
@[simp] theorem dual_hZ (Q : CSSCode ρX ρZ ι) : Q.dual.hZ = Q.hX := by rfl
/-- The `X`-code of `Q.dual` is `Q.cZ`. -/
@[simp] theorem dual_cX (Q : CSSCode ρX ρZ ι) : Q.dual.cX = Q.cZ := by rfl
/-- The `Z`-code of `Q.dual` is `Q.cX`. -/
@[simp] theorem dual_cZ (Q : CSSCode ρX ρZ ι) : Q.dual.cZ = Q.cX := by rfl
/-- Taking the dual twice returns the original CSS code. -/
@[simp] theorem dual_dual (Q : CSSCode ρX ρZ ι) : Q.dual.dual = Q := by rfl

/-- In any CSS code, $C_X^\perp \subseteq C_Z$. -/
theorem cXDual_le_cZ (Q : CSSCode ρX ρZ ι) : Q.cXDual ≤ Q.cZ :=
  InformationTheory.CSSCode.xStabilizer_le_zCode Q
/-- In any CSS code, $C_Z^\perp \subseteq C_X$. -/
theorem cZDual_le_cX (Q : CSSCode ρX ρZ ι) : Q.cZDual ≤ Q.cX :=
  InformationTheory.CSSCode.zStabilizer_le_xCode Q

/-- The checked code `Q.cX` is the Euclidean dual of `Q.cXDual`. -/
theorem cX_eq_euclideanDual_cXDual (Q : CSSCode ρX ρZ ι) : Q.cX = Q.cXDual.euclideanDual :=
  (InformationTheory.CSSCode.euclideanDual_xStabilizer Q).symm

/-- The checked code `Q.cZ` is the Euclidean dual of `Q.cZDual`. -/
theorem cZ_eq_euclideanDual_cZDual (Q : CSSCode ρX ρZ ι) : Q.cZ = Q.cZDual.euclideanDual :=
  (InformationTheory.CSSCode.euclideanDual_zStabilizer Q).symm

/-- The row space `Q.cXDual` equals the Euclidean dual $C_X^\perp$ of `Q.cX`. -/
theorem cXDual_eq_euclideanDual_cX (Q : CSSCode ρX ρZ ι) : Q.cXDual = Q.cX.euclideanDual :=
  (InformationTheory.CSSCode.euclideanDual_xCode Q).symm
/-- The row space `Q.cZDual` equals the Euclidean dual $C_Z^\perp$ of `Q.cZ`. -/
theorem cZDual_eq_euclideanDual_cZ (Q : CSSCode ρX ρZ ι) : Q.cZDual = Q.cZ.euclideanDual :=
  (InformationTheory.CSSCode.euclideanDual_zCode Q).symm

/-- In any CSS code, the sum of the ranks of $H_X$ and $H_Z$ is at most $|\iota|$. -/
theorem rank_hX_add_rank_hZ_le_card (Q : CSSCode ρX ρZ ι) :
    Q.hX.rank + Q.hZ.rank ≤ Fintype.card ι :=
  InformationTheory.CSSCode.rank_add_rank_le_card Q

/-- The logical qubit dimension $k = k_X + k_Z - n$ of a CSS code, reusing
`InformationTheory.CSSCode.logicalDim`. -/
abbrev logicalDim (Q : CSSCode ρX ρZ ι) : ℕ :=
  InformationTheory.CSSCode.logicalDim Q

/-- Dimension formula `Q.logicalDim = dim C_X + dim C_Z - |ι|`. -/
theorem logicalDim_def (Q : CSSCode ρX ρZ ι) :
    Q.logicalDim =
      Module.finrank (ZMod 2) Q.cX + Module.finrank (ZMod 2) Q.cZ - Fintype.card ι := by
  rw [logicalDim, InformationTheory.CSSCode.logicalDim_def]
  have h := Submodule.finrank_add_finrank_euclideanDual Q.cX
  rw [← Q.cXDual_eq_euclideanDual_cX] at h
  change Module.finrank (ZMod 2) Q.cZ - Module.finrank (ZMod 2) Q.cXDual = _
  omega

/-- Rank formula for `logicalDim`: $k = |\iota| - \mathrm{rank}(H_X) - \mathrm{rank}(H_Z)$. -/
theorem logicalDim_eq_card_sub_rank (Q : CSSCode ρX ρZ ι) :
    Q.logicalDim = Fintype.card ι - Q.hX.rank - Q.hZ.rank :=
  InformationTheory.CSSCode.logicalDim_eq_card_sub_rank Q

/-- The logical dimension equals $\dim C_Z - \dim C_X^\perp$. -/
theorem logicalDim_eq_finrank_cZ_sub_finrank_cXDual (Q : CSSCode ρX ρZ ι) :
    Q.logicalDim = Module.finrank (ZMod 2) Q.cZ - Module.finrank (ZMod 2) Q.cXDual :=
  InformationTheory.CSSCode.logicalDim_def Q

/-- The logical dimension equals $\dim C_X - \dim C_Z^\perp$. -/
theorem logicalDim_eq_finrank_cX_sub_finrank_cZDual (Q : CSSCode ρX ρZ ι) :
    Q.logicalDim = Module.finrank (ZMod 2) Q.cX - Module.finrank (ZMod 2) Q.cZDual :=
  InformationTheory.CSSCode.logicalDim_eq_zSide Q

/-- The quotient homology space $C_Z / C_X^\perp$ has dimension equal to `Q.logicalDim`. -/
theorem finrank_cZ_quotient_cXDual (Q : CSSCode ρX ρZ ι) :
    Module.finrank (ZMod 2) (Q.cZ ⧸ Q.cXDual.comap Q.cZ.subtype) = Q.logicalDim :=
  (InformationTheory.CSSCode.logicalDim_eq_finrank_quotient Q).symm

/-- The quotient cohomology space $C_X / C_Z^\perp$ has dimension equal to `Q.logicalDim`. -/
theorem finrank_cX_quotient_cZDual (Q : CSSCode ρX ρZ ι) :
    Module.finrank (ZMod 2) (Q.cX ⧸ Q.cZDual.comap Q.cX.subtype) = Q.logicalDim := by
  have hq := Submodule.finrank_quotient_add_finrank (Q.cZDual.comap Q.cX.subtype)
  have hcomap : Module.finrank (ZMod 2) (Q.cZDual.comap Q.cX.subtype) =
      Module.finrank (ZMod 2) Q.cZDual :=
    (Submodule.comapSubtypeEquivOfLe Q.cZDual_le_cX).finrank_eq
  rw [hcomap] at hq; rw [Q.logicalDim_eq_finrank_cX_sub_finrank_cZDual]; omega

/-- Strict inclusion $C_Z^\perp \subsetneq C_X$ holds if and only if `0 < Q.logicalDim`. -/
theorem cZDual_lt_cX_iff_logicalDim_pos (Q : CSSCode ρX ρZ ι) :
    Q.cZDual < Q.cX ↔ 0 < Q.logicalDim :=
  (InformationTheory.CSSCode.logicalDim_pos_iff_zStabilizer_lt_xCode Q).symm

/-- Strict inclusion $C_X^\perp \subsetneq C_Z$ holds if and only if `0 < Q.logicalDim`. -/
theorem cXDual_lt_cZ_iff_logicalDim_pos (Q : CSSCode ρX ρZ ι) :
    Q.cXDual < Q.cZ ↔ 0 < Q.logicalDim :=
  (InformationTheory.CSSCode.logicalDim_pos_iff_xStabilizer_lt_zCode Q).symm

end CSSCode

/-- The minimum Hamming weight $\min\{|c| : c \in C \setminus D\}$ of words in `C` outside `D`
(equal to `0` when $C \setminus D = \emptyset$). -/
def cosetMinWeight (C D : TauCeti.LinearCode (ZMod 2) ι) : ℕ :=
  sInf (hammingNorm '' ((C : Set (ι → ZMod 2)) \ (D : Set (ι → ZMod 2))))
/-- Definitional expansion of `cosetMinWeight`. -/
theorem cosetMinWeight_def (C D : TauCeti.LinearCode (ZMod 2) ι) :
    cosetMinWeight C D = sInf (hammingNorm '' ((C : Set (ι → ZMod 2)) \ (D : Set (ι → ZMod 2)))) :=
  by rfl

/-- Every word `c ∈ C` with `c ∉ D` has Hamming weight at least `cosetMinWeight C D`. -/
theorem cosetMinWeight_le {C D : TauCeti.LinearCode (ZMod 2) ι} {c : ι → ZMod 2}
    (hc : c ∈ C) (hd : c ∉ D) : cosetMinWeight C D ≤ hammingNorm c :=
  Nat.sInf_le ⟨c, ⟨hc, hd⟩, rfl⟩

/-- When `(C : Set (ι → ZMod 2)) \ (D : Set (ι → ZMod 2))` is nonempty, `cosetMinWeight C D` is
at least `(C : Set (ι → ZMod 2)).hammingMinDist`. -/
theorem hammingMinDist_le_cosetMinWeight {C D : TauCeti.LinearCode (ZMod 2) ι}
    (h : ((C : Set (ι → ZMod 2)) \ (D : Set (ι → ZMod 2))).Nonempty) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ cosetMinWeight C D := by
  obtain ⟨c, ⟨hcC, hcD⟩, hnorm⟩ := Nat.sInf_mem (h.image hammingNorm)
  have hc0 : c ≠ 0 := fun h0 ↦ hcD (h0 ▸ D.zero_mem)
  rw [cosetMinWeight_def, ← hnorm]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc0

namespace CSSCode

/-- The `X`-distance $d_X = \min\{|c| : c \in C_X \setminus C_Z^\perp\}$ of a CSS code. -/
def distX (Q : CSSCode ρX ρZ ι) : ℕ := cosetMinWeight Q.cX Q.cZDual
/-- Definitional expansion of `CSSCode.distX`. -/
theorem distX_def (Q : CSSCode ρX ρZ ι) : Q.distX = cosetMinWeight Q.cX Q.cZDual := by rfl
/-- The `Z`-distance $d_Z = \min\{|c| : c \in C_Z \setminus C_X^\perp\}$ of a CSS code. -/
def distZ (Q : CSSCode ρX ρZ ι) : ℕ := cosetMinWeight Q.cZ Q.cXDual
/-- Definitional expansion of `CSSCode.distZ`. -/
theorem distZ_def (Q : CSSCode ρX ρZ ι) : Q.distZ = cosetMinWeight Q.cZ Q.cXDual := by rfl
/-- The minimum distance $d = \min(d_X, d_Z)$ of a CSS code. -/
def minDist (Q : CSSCode ρX ρZ ι) : ℕ := min Q.distX Q.distZ
/-- Definitional expansion of `CSSCode.minDist`. -/
theorem minDist_def (Q : CSSCode ρX ρZ ι) : Q.minDist = min Q.distX Q.distZ := by rfl

/-- **Fact 2.2 ($X$-distance bound)**: when $C_Z^\perp \subsetneq C_X$, the classical minimum
distance of $C_X$ is at most $d_X$. -/
theorem hammingMinDist_cX_le_distX (Q : CSSCode ρX ρZ ι) (h : Q.cZDual < Q.cX) :
    (Q.cX : Set (ι → ZMod 2)).hammingMinDist ≤ Q.distX :=
  hammingMinDist_le_cosetMinWeight (Set.nonempty_of_ssubset h)

/-- **Fact 2.2 ($Z$-distance bound)**: when $C_X^\perp \subsetneq C_Z$, the classical minimum
distance of $C_Z$ is at most $d_Z$. -/
theorem hammingMinDist_cZ_le_distZ (Q : CSSCode ρX ρZ ι) (h : Q.cXDual < Q.cZ) :
    (Q.cZ : Set (ι → ZMod 2)).hammingMinDist ≤ Q.distZ :=
  hammingMinDist_le_cosetMinWeight (Set.nonempty_of_ssubset h)

/-- **Fact 2.2 (combined CSS minimum distance lower bound)**: when `0 < Q.logicalDim`,
$\min(d(C_X), d(C_Z)) \le \min(d_X, d_Z) = d$. -/
theorem min_hammingMinDist_le_minDist (Q : CSSCode ρX ρZ ι) (h : 0 < Q.logicalDim) :
    min (Q.cX : Set (ι → ZMod 2)).hammingMinDist (Q.cZ : Set (ι → ZMod 2)).hammingMinDist ≤
      Q.minDist :=
  min_le_min (Q.hammingMinDist_cX_le_distX (Q.cZDual_lt_cX_iff_logicalDim_pos.mpr h))
    (Q.hammingMinDist_cZ_le_distZ (Q.cXDual_lt_cZ_iff_logicalDim_pos.mpr h))

end CSSCode

/-- The normalized CSS coset state (Equation 1, line 255):
$|\gamma + C_X^\perp\rangle =
  \frac{1}{\sqrt{|C_X^\perp|}} \sum_{c \in C_X^\perp} |\gamma + c\rangle$. -/
def cosetState (Q : CSSCode ρX ρZ ι) (γ : ι → ZMod 2) : QubitSpace ι := fun x ↦ by
  classical exact if x - γ ∈ Q.cXDual then (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) else 0

/-- Pointwise evaluation of `cosetState`. -/
theorem cosetState_apply (Q : CSSCode ρX ρZ ι) [DecidablePred (· ∈ Q.cXDual)]
    (γ x : ι → ZMod 2) :
    cosetState Q γ x =
      if x - γ ∈ Q.cXDual then (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) else 0 := by
  unfold cosetState; congr

/-- Equivalent existential coset characterization of `cosetState`. -/
theorem cosetState_eq_ite_exists (Q : CSSCode ρX ρZ ι) (γ x : ι → ZMod 2) :
    cosetState Q γ x = by
      classical
      exact if ∃ c ∈ Q.cXDual, γ + c = x then (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) else 0 := by
  classical
  unfold cosetState; congr 1
  exact propext ⟨fun h ↦ ⟨x - γ, h, add_sub_cancel γ x⟩,
    fun ⟨c, hc, hEq⟩ ↦ by rwa [← hEq, add_sub_cancel_left]⟩

/-- For every `c ∈ Q.cXDual` and every `γ : ι → ZMod 2`, `pauliX c` stabilizes `cosetState Q γ`. -/
theorem pauliX_cosetState {Q : CSSCode ρX ρZ ι} {c : ι → ZMod 2} (hc : c ∈ Q.cXDual)
    (γ : ι → ZMod 2) : pauliX c (cosetState Q γ) = cosetState Q γ := by
  classical
  ext x; simp only [pauliX_apply, cosetState]
  have hmem : x + c - γ ∈ Q.cXDual ↔ x - γ ∈ Q.cXDual := by
    rw [add_sub_right_comm]
    exact ⟨fun h ↦ by simpa using Q.cXDual.sub_mem h hc, fun h ↦ Q.cXDual.add_mem h hc⟩
  simp [hmem]

/-- For every `γ ∈ Q.cZ` and every `c ∈ Q.cZDual`, `pauliZ c` stabilizes `cosetState Q γ`. -/
theorem pauliZ_cosetState {Q : CSSCode ρX ρZ ι} {γ c : ι → ZMod 2} (hγ : γ ∈ Q.cZ)
    (hc : c ∈ Q.cZDual) : pauliZ c (cosetState Q γ) = cosetState Q γ := by
  classical
  ext x; simp only [pauliZ_apply, cosetState]
  split_ifs with hx
  · have hx_cZ : x ∈ Q.cZ := by simpa using Q.cZ.add_mem (Q.cXDual_le_cZ hx) hγ
    have hdot : c ⬝ᵥ x = 0 := by
      rw [Q.cZ_eq_euclideanDual_cZDual, Submodule.mem_euclideanDual] at hx_cZ
      exact hx_cZ c hc
    simp [hdot]
  · simp

end CSSCodes

/-! ### Section 3: Basic Quantum Operators, Walsh–Hadamard Transform, and CSS Codespace -/

section BasicOperators
variable {ρX ρZ ι : Type*}

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a; decide
private lemma zmod2_val_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a.val = 1 := by
  revert a; decide

/-- The Pauli support weight $\#\{i \in \iota : u_i \ne 0 \vee v_i \ne 0\}$ of $X^u Z^v$. -/
def pauliWeight [Fintype ι] (u v : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ u i ≠ 0 ∨ v i ≠ 0).card

/-- Definitional expansion of `pauliWeight`. -/
theorem pauliWeight_def [Fintype ι] (u v : ι → ZMod 2) :
    pauliWeight u v = (Finset.univ.filter fun i : ι ↦ u i ≠ 0 ∨ v i ≠ 0).card := by rfl

/-- `pauliWeight u v = 0` if and only if `u = 0` and `v = 0`. -/
@[simp] theorem pauliWeight_eq_zero_iff [Fintype ι] {u v : ι → ZMod 2} :
    pauliWeight u v = 0 ↔ u = 0 ∧ v = 0 := by
  simp only [pauliWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    not_or, not_ne_iff, forall_true_left, funext_iff, Pi.zero_apply, forall_and]

/-- The squared $L^2$-norm $\sum_{x} \|\psi(x)\|^2$ of a quantum state `ψ : QubitSpace ι`. -/
def stateNormSq [Fintype ι] (ψ : QubitSpace ι) : ℝ := by
  classical exact ∑ x : ι → ZMod 2, ‖ψ x‖ ^ 2
/-- Sum expansion of `stateNormSq`. -/
theorem stateNormSq_eq [Fintype ι] [DecidableEq ι] (ψ : QubitSpace ι) :
    stateNormSq ψ = ∑ x : ι → ZMod 2, ‖ψ x‖ ^ 2 := by unfold stateNormSq; convert rfl

/-- The real quadratic expectation value $\mathrm{Re} \langle \psi, A \psi \rangle$ of an
operator `A` on `QubitSpace ι`. -/
def expectation [Fintype ι] (A : QubitSpace ι →ₗ[ℂ] QubitSpace ι) (ψ : QubitSpace ι) : ℝ := by
  classical exact ∑ x : ι → ZMod 2, (starRingEnd ℂ (ψ x) * A ψ x).re

/-- Sum expansion of `expectation`. -/
theorem expectation_eq [Fintype ι] [DecidableEq ι] (A : QubitSpace ι →ₗ[ℂ] QubitSpace ι)
    (ψ : QubitSpace ι) :
    expectation A ψ = ∑ x : ι → ZMod 2, (starRingEnd ℂ (ψ x) * A ψ x).re := by
  unfold expectation; convert rfl

/-- Helper identity for real diagonal multiplication inside `expectation`. -/
theorem re_conj_mul_ofReal_mul (c : ℝ) (z : ℂ) :
    (starRingEnd ℂ z * ((c : ℂ) * z)).re = c * ‖z‖ ^ 2 := by
  have h : starRingEnd ℂ z * ((c : ℂ) * z) = (c : ℂ) * (z * starRingEnd ℂ z) := by ring
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

/-- On `ZMod 2`, $\frac{1}{2}(1 - (-1)^{a.\mathrm{val}})$ is the indicator of $a \ne 0$. -/
theorem half_one_sub_neg_one_pow_val (a : ZMod 2) :
    (1 / 2 : ℂ) * (1 - (-1 : ℂ) ^ a.val) = ((if a ≠ 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, zmod2_val_eq_one_of_ne_zero ha]; norm_num

/-- The $n$-qubit Walsh–Hadamard transform $H^{\otimes \iota}$ on `QubitSpace ι`. -/
def walshHadamard [Fintype ι] : QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ u := by
    classical
    exact (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
      ∑ x : ι → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ x).val * ψ x
  map_add' _ _ := by classical ext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by classical ext u; simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise evaluation of `walshHadamard`. -/
theorem walshHadamard_apply [Fintype ι] [DecidableEq ι] (ψ : QubitSpace ι) (u : ι → ZMod 2) :
    walshHadamard ψ u =
      (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
        ∑ x : ι → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ x).val * ψ x := by
  unfold walshHadamard; dsimp; convert rfl

/-- The Walsh–Hadamard transform intertwines `pauliX v` with `pauliZ v`. -/
theorem walshHadamard_pauliX [Fintype ι] (v : ι → ZMod 2) (ψ : QubitSpace ι) :
    walshHadamard (pauliX v ψ) = pauliZ v (walshHadamard ψ) := by
  classical
  ext u
  simp only [walshHadamard, LinearMap.coe_mk, AddHom.coe_mk, pauliX_apply, pauliZ_apply,
    Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.addRight v) _).symm.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  have hy : y + v + v = y := by rw [add_assoc, bitvec_add_self, add_zero]
  dsimp [Equiv.addRight]
  simp [hy, dotProduct_add, dotProduct_comm u v, neg_one_pow_val_add, mul_assoc, mul_left_comm]

/-- The Walsh–Hadamard transform intertwines `pauliZ v` with `pauliX v`. -/
theorem walshHadamard_pauliZ [Fintype ι] (v : ι → ZMod 2) (ψ : QubitSpace ι) :
    walshHadamard (pauliZ v ψ) = pauliX v (walshHadamard ψ) := by
  classical
  ext u
  simp only [walshHadamard, LinearMap.coe_mk, AddHom.coe_mk, pauliZ_apply, pauliX_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [add_dotProduct, neg_one_pow_val_add, mul_assoc, mul_left_comm]

/-- Character orthogonality sum over `ι → ZMod 2`:
$\sum_u (-1)^{(u \cdot v).\mathrm{val}} = 2^{|\iota|}$ if $v = 0$, and $0$ otherwise. -/
theorem sum_neg_one_pow_dotProduct [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    (∑ u : ι → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ v).val) =
      if v = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with hv
  · subst hv; simp
  · obtain ⟨i, hi⟩ : ∃ i : ι, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    have hvi : v i = 1 := zmod2_eq_one_of_ne_zero hi
    let e : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
      { toFun := fun u ↦ u + Pi.single i 1
        invFun := fun u ↦ u + Pi.single i 1
        left_inv := fun u ↦ by dsimp; rw [add_assoc, bitvec_add_self, add_zero]
        right_inv := fun u ↦ by dsimp; rw [add_assoc, bitvec_add_self, add_zero] }
    have hsum := (Equiv.sum_comp e (fun u : ι → ZMod 2 ↦ (-1 : ℂ) ^ (u ⬝ᵥ v).val)).symm
    have hstep :
        (∑ u : ι → ZMod 2, (-1 : ℂ) ^ (e u ⬝ᵥ v).val) =
          -(∑ u : ι → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ v).val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (-1 : ℂ) ^ ((u + Pi.single i 1) ⬝ᵥ v).val = -((-1 : ℂ) ^ (u ⬝ᵥ v).val)
      have h1 : (-1 : ℂ) ^ (1 : ZMod 2).val = -1 := by rw [ZMod.val_one, pow_one]
      rw [add_dotProduct, single_dotProduct, one_mul, hvi, neg_one_pow_val_add, h1, mul_neg_one]
    exact CharZero.eq_neg_self_iff.mp (hsum.trans hstep)

/-- The Walsh–Hadamard transform is an involution:
$H^{\otimes \iota}(H^{\otimes \iota}\psi) = \psi$. -/
@[simp] theorem walshHadamard_walshHadamard [Fintype ι] (ψ : QubitSpace ι) :
    walshHadamard (walshHadamard ψ) = ψ := by
  classical
  ext y; simp only [walshHadamard, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x : ι → ZMod 2,
      (∑ u : ι → ZMod 2,
        (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
          ((-1 : ℂ) ^ (y ⬝ᵥ u).val *
            ((1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) * ((-1 : ℂ) ^ (u ⬝ᵥ x).val * ψ x)))) =
        if x = y then ψ y else 0 := fun x ↦ by
    have hpull :
        (∑ u : ι → ZMod 2,
          (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
            ((-1 : ℂ) ^ (y ⬝ᵥ u).val *
              ((1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) * ((-1 : ℂ) ^ (u ⬝ᵥ x).val * ψ x)))) =
          ((1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
            (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) * ψ x) *
            ∑ u : ι → ZMod 2, (-1 : ℂ) ^ (u ⬝ᵥ (x + y)).val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [dotProduct_add, dotProduct_comm y u, neg_one_pow_val_add]; ring
    have hxy : x + y = 0 ↔ x = y :=
      ⟨fun h ↦ funext fun i ↦ CharTwo.add_eq_zero.mp (congrFun h i),
        fun h ↦ by subst h; exact bitvec_add_self x⟩
    rw [hpull, sum_neg_one_pow_dotProduct]; simp only [hxy]
    split_ifs with h
    · subst h
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by positivity
      have hsqrt : (Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
          (Real.sqrt (2 ^ Fintype.card ι) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpow, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
      have hne : (2 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
      calc
        (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) *
            (1 / Real.sqrt (2 ^ Fintype.card ι) : ℂ) * ψ x * (2 : ℂ) ^ Fintype.card ι
          = ψ x * (((2 : ℂ) ^ Fintype.card ι) /
              ((Real.sqrt (2 ^ Fintype.card ι) : ℂ) * (Real.sqrt (2 ^ Fintype.card ι) : ℂ))) := by
            ring
        _ = ψ x := by rw [hsqrt, div_self hne, mul_one]
    · simp
  simp_rw [hterm]; simp

variable [Fintype ρX] [Fintype ρZ] [Fintype ι]

namespace CSSCode

/-- The `X`-check defect projector $\Pi_r^X = \frac{1}{2}(I - X^{(H_X)_r})$. -/
def projX (Q : CSSCode ρX ρZ ι) (r : ρX) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  (1 / 2 : ℂ) • (LinearMap.id - pauliX (Q.hX.row r))
/-- Definitional expansion of `CSSCode.projX`. -/
theorem projX_def (Q : CSSCode ρX ρZ ι) (r : ρX) :
    Q.projX r = (1 / 2 : ℂ) • (LinearMap.id - pauliX (Q.hX.row r)) := by rfl

/-- The `Z`-check defect projector $\Pi_s^Z = \frac{1}{2}(I - Z^{(H_Z)_s})$. -/
def projZ (Q : CSSCode ρX ρZ ι) (s : ρZ) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  (1 / 2 : ℂ) • (LinearMap.id - pauliZ (Q.hZ.row s))
/-- Definitional expansion of `CSSCode.projZ`. -/
theorem projZ_def (Q : CSSCode ρX ρZ ι) (s : ρZ) :
    Q.projZ s = (1 / 2 : ℂ) • (LinearMap.id - pauliZ (Q.hZ.row s)) := by rfl

/-- The Walsh–Hadamard transform conjugates `Q.projX r` into `Q.dual.projZ r`. -/
theorem walshHadamard_projX (Q : CSSCode ρX ρZ ι) (r : ρX) (ψ : QubitSpace ι) :
    walshHadamard (Q.projX r ψ) = Q.dual.projZ r (walshHadamard ψ) := by
  simp [projX, projZ, dual, walshHadamard_pauliX]

/-- Pointwise evaluation of `Q.projZ s ψ x` as a real 0/1 syndrome indicator times `ψ x`. -/
theorem projZ_apply (Q : CSSCode ρX ρZ ι) (s : ρZ) (ψ : QubitSpace ι) (x : ι → ZMod 2) :
    Q.projZ s ψ x = ((if (Q.hZ *ᵥ x) s ≠ 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * ψ x := by
  have h : Q.projZ s ψ x = ((1 / 2 : ℂ) * (1 - (-1 : ℂ) ^ (Q.hZ.row s ⬝ᵥ x).val)) * ψ x := by
    simp [projZ]; ring
  have hrow : Q.hZ.row s ⬝ᵥ x = (Q.hZ *ᵥ x) s := rfl
  rw [h, hrow, half_one_sub_neg_one_pow_val]

/-- The CSS quantum codespace $\mathcal{Q} \le (\mathbb{C}^2)^{\otimes \iota}$, defined as the
simultaneous `0`-syndrome subspace of all `X`- and `Z`-check projectors. -/
def codeSpace (Q : CSSCode ρX ρZ ι) : Submodule ℂ (QubitSpace ι) :=
  (⨅ r : ρX, LinearMap.ker (Q.projX r)) ⊓ (⨅ s : ρZ, LinearMap.ker (Q.projZ s))

/-- Membership characterization of `CSSCode.codeSpace`. -/
@[simp, grind =] theorem mem_codeSpace_iff {Q : CSSCode ρX ρZ ι} {ψ : QubitSpace ι} :
    ψ ∈ Q.codeSpace ↔ (∀ r : ρX, Q.projX r ψ = 0) ∧ (∀ s : ρZ, Q.projZ s ψ = 0) := by
  simp [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Every coset state `cosetState Q γ` with `γ ∈ Q.cZ` lies in `Q.codeSpace`. -/
theorem cosetState_mem_codeSpace {Q : CSSCode ρX ρZ ι} {γ : ι → ZMod 2} (hγ : γ ∈ Q.cZ) :
    cosetState Q γ ∈ Q.codeSpace :=
  mem_codeSpace_iff.mpr
    ⟨fun r ↦ by simp [projX, pauliX_cosetState (Matrix.row_mem_generatedBy Q.hX r) γ],
      fun s ↦ by simp [projZ, pauliZ_cosetState hγ (Matrix.row_mem_generatedBy Q.hZ s)]⟩

/-- Every codeword `ψ ∈ Q.codeSpace` is stabilized by `pauliX c` for all `c ∈ Q.cXDual`. -/
theorem pauliX_eq_self_of_mem_codeSpace {Q : CSSCode ρX ρZ ι} {ψ : QubitSpace ι}
    (hψ : ψ ∈ Q.codeSpace) {c : ι → ZMod 2} (hc : c ∈ Q.cXDual) :
    pauliX c ψ = ψ := by
  classical
  have hrow : ∀ r : ρX, pauliX (Q.hX.row r) ψ = ψ := fun r ↦ by
    have h0 : Q.projX r ψ = 0 := (mem_codeSpace_iff.mp hψ).1 r
    rw [projX_def, LinearMap.smul_apply, smul_eq_zero] at h0
    have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hsub : ψ - pauliX (Q.hX.row r) ψ = 0 := h0.resolve_left hhalf
    exact (sub_eq_zero.mp hsub).symm
  rw [cXDual_def, Matrix.mem_generatedBy_iff] at hc
  obtain ⟨a, rfl⟩ := hc
  have hsum : a ᵥ* Q.hX = ∑ r ∈ Finset.univ.filter (fun r : ρX ↦ a r ≠ 0), Q.hX.row r := by
    ext i
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases har : a r = 0
    · simp [har]
    · simp [zmod2_eq_one_of_ne_zero har]
  rw [hsum]
  induction (Finset.univ.filter (fun r : ρX ↦ a r ≠ 0)) using Finset.induction_on with
  | empty => simp
  | @insert r s hrs ih =>
    rw [Finset.sum_insert hrs, ← pauliX_add, ih, hrow r]

/-- Every codeword `ψ ∈ Q.codeSpace` vanishes at bitstrings outside `Q.cZ`. -/
theorem eq_zero_of_notMem_cZ_of_mem_codeSpace {Q : CSSCode ρX ρZ ι} {ψ : QubitSpace ι}
    (hψ : ψ ∈ Q.codeSpace) {x : ι → ZMod 2} (hx : x ∉ Q.cZ) : ψ x = 0 := by
  rw [cZ_def, Matrix.mem_checkedBy_iff] at hx
  obtain ⟨s, hs⟩ : ∃ s : ρZ, (Q.hZ *ᵥ x) s ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have h0 := congrFun ((mem_codeSpace_iff.mp hψ).2 s) x
  rw [Q.projZ_apply] at h0
  simpa [hs] using h0

/-- **Definition 2.1 (Equation 1, line 255)**: the CSS quantum codespace `Q.codeSpace` is
spanned over `ℂ` by the normalized coset states `cosetState Q γ` for `γ ∈ Q.cZ`. -/
theorem codeSpace_eq_span_cosetState (Q : CSSCode ρX ρZ ι) :
    Q.codeSpace = Submodule.span ℂ {φ | ∃ γ ∈ Q.cZ, φ = cosetState Q γ} := by
  classical
  apply le_antisymm
  · intro ψ hψ
    have hrecon :
        ψ = ∑ γ ∈ Finset.univ.filter (fun γ : ι → ZMod 2 ↦ γ ∈ Q.cZ),
          (ψ γ / (Real.sqrt (Nat.card Q.cXDual) : ℂ)) • cosetState Q γ := by
      ext x
      rw [Finset.sum_apply]
      by_cases hx : x ∈ Q.cZ
      · have hcard_pos : (0 : ℝ) < (Nat.card Q.cXDual : ℝ) := Nat.cast_pos.mpr Nat.card_pos
        have hsqrt_sq : (Real.sqrt (Nat.card Q.cXDual) : ℂ) *
            (Real.sqrt (Nat.card Q.cXDual) : ℂ) = (Nat.card Q.cXDual : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcard_pos.le, Complex.ofReal_natCast]
        have hterm : ∀ γ : ι → ZMod 2, γ ∈ Q.cZ →
            ((ψ γ / (Real.sqrt (Nat.card Q.cXDual) : ℂ)) • cosetState Q γ) x =
              if x - γ ∈ Q.cXDual then ψ x / (Nat.card Q.cXDual : ℂ) else 0 := fun γ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, cosetState]
          split_ifs with hsub
          · have hψ_eq : ψ γ = ψ x := by
              have hst := congrFun (Q.pauliX_eq_self_of_mem_codeSpace hψ hsub) γ
              simpa [pauliX_apply, add_sub_cancel] using hst.symm
            rw [hψ_eq]
            calc
              (ψ x / (Real.sqrt (Nat.card Q.cXDual) : ℂ)) *
                  (1 / (Real.sqrt (Nat.card Q.cXDual) : ℂ))
                = ψ x / ((Real.sqrt (Nat.card Q.cXDual) : ℂ) *
                    (Real.sqrt (Nat.card Q.cXDual) : ℂ)) := by ring
              _ = ψ x / (Nat.card Q.cXDual : ℂ) := by rw [hsqrt_sq]
          · simp
        rw [Finset.sum_congr rfl fun γ hγ ↦ hterm γ (Finset.mem_filter.mp hγ).2]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hfilt_card :
            ((Finset.univ.filter fun γ : ι → ZMod 2 ↦ γ ∈ Q.cZ).filter
              fun γ : ι → ZMod 2 ↦ x - γ ∈ Q.cXDual).card = Nat.card Q.cXDual := by
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
          refine Finset.card_bij
            (fun γ hγ ↦ (⟨x - γ, (Finset.mem_filter.mp hγ).2⟩ : Q.cXDual)) ?_ ?_ ?_
          · intro γ _; exact Finset.mem_univ _
          · intro γ₁ _ γ₂ _ hEq
            have hval : x - γ₁ = x - γ₂ := congrArg Subtype.val hEq
            exact sub_right_inj.mp hval
          · intro ⟨c, hc⟩ _
            refine ⟨x - c, ?_, by simp⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact Q.cZ.sub_mem hx (Q.cXDual_le_cZ hc)
            · simpa using hc
        rw [hfilt_card]
        have hcard_ne : (Nat.card Q.cXDual : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
        exact (mul_div_cancel₀ (ψ x) hcard_ne).symm
      · rw [Q.eq_zero_of_notMem_cZ_of_mem_codeSpace hψ hx]
        symm
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hγZ : γ ∈ Q.cZ := (Finset.mem_filter.mp hγ).2
        have hnot : x - γ ∉ Q.cXDual := fun hsub ↦
          hx (by simpa using Q.cZ.add_mem (Q.cXDual_le_cZ hsub) hγZ)
        simp [Pi.smul_apply, cosetState, hnot]
    rw [hrecon]
    refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨γ, (Finset.mem_filter.mp hγ).2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact Q.cosetState_mem_codeSpace hγ

/-- **Fact 2.2 (Hilbert-space dimension of the CSS codespace)**: the complex dimension of
`Q.codeSpace` is $2^k$, where $k = Q.\mathrm{logicalDim}$. -/
theorem finrank_codeSpace (Q : CSSCode ρX ρZ ι) :
    Module.finrank ℂ Q.codeSpace = 2 ^ Q.logicalDim := by
  classical
  let K : Submodule (ZMod 2) Q.cZ := Q.cXDual.comap Q.cZ.subtype
  let e : Q.codeSpace ≃ₗ[ℂ] ((Q.cZ ⧸ K) → ℂ) :=
    { toFun := fun ψ q ↦ ψ.1 (Quotient.out q).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨fun x ↦ if hx : x ∈ Q.cZ then f (Submodule.Quotient.mk ⟨x, hx⟩) else 0, by
          rw [mem_codeSpace_iff]
          refine ⟨fun r ↦ ?_, fun s ↦ ?_⟩
          · ext x
            simp only [projX_def, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
              Pi.smul_apply, Pi.sub_apply, pauliX_apply, Pi.zero_apply, smul_eq_zero]
            right; rw [sub_eq_zero]
            have hrX : Q.hX.row r ∈ Q.cXDual := Matrix.row_mem_generatedBy Q.hX r
            have hrZ : Q.hX.row r ∈ Q.cZ := Q.cXDual_le_cZ hrX
            by_cases hx : x ∈ Q.cZ
            · have hxr : x + Q.hX.row r ∈ Q.cZ := Q.cZ.add_mem hx hrZ
              simp only [hx, hxr, ↓reduceDIte]
              congr 1
              rw [Submodule.Quotient.eq]
              change x - (x + Q.hX.row r) ∈ Q.cXDual
              have heq : x - (x + Q.hX.row r) = -Q.hX.row r := by abel
              rw [heq]; exact Q.cXDual.neg_mem hrX
            · have hxr : x + Q.hX.row r ∉ Q.cZ := fun h ↦
                hx (by simpa using Q.cZ.sub_mem h hrZ)
              simp [hx, hxr]
          · ext x
            rw [Q.projZ_apply]
            by_cases hs : (Q.hZ *ᵥ x) s ≠ 0
            · have hx : x ∉ Q.cZ := fun h ↦
                hs (by rw [cZ_def, Matrix.mem_checkedBy_iff] at h; simp [h])
              simp [hx]
            · simp [hs]⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ by
        ext x
        dsimp
        by_cases hx : x ∈ Q.cZ
        · simp only [hx, ↓reduceDIte]
          have hq : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk
              (p := K) ⟨x, hx⟩)) : Q.cZ ⧸ K) = Submodule.Quotient.mk ⟨x, hx⟩ :=
            Quotient.out_eq _
          have hdiff : (Quotient.out (Submodule.Quotient.mk (p := K) ⟨x, hx⟩)).1 - x ∈ Q.cXDual :=
            (Submodule.Quotient.eq K).mp hq
          have hst := congrFun (Q.pauliX_eq_self_of_mem_codeSpace hψ hdiff) x
          simpa [pauliX_apply, add_sub_cancel] using hst
        · simp only [hx, ↓reduceDIte]
          exact (Q.eq_zero_of_notMem_cZ_of_mem_codeSpace hψ hx).symm
      right_inv := fun f ↦ by
        ext q
        dsimp
        simp only [(Quotient.out q).2, ↓reduceIte]
        exact congrArg f (Quotient.out_eq q) }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card (Q.cZ ⧸ K) =
    Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (Q.cZ ⧸ K) :=
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Q.cZ ⧸ K)
  rw [hcard, ZMod.card, Q.finrank_cZ_quotient_cXDual]

/-- Translation invariance of `hammingDistInf` along a codeword `c ∈ C`. -/
theorem hammingDistInf_add_of_mem {C : TauCeti.LinearCode (ZMod 2) ι} (x : ι → ZMod 2)
    {c : ι → ZMod 2} (hc : c ∈ C) :
    TauCeti.hammingDistInf (x + c) (C : Set (ι → ZMod 2)) =
      TauCeti.hammingDistInf x (C : Set (ι → ZMod 2)) := by
  have hadd : ∀ u v w : ι → ZMod 2, hammingDist (u + w) (v + w) = hammingDist u v :=
    fun u v w ↦ by simp [hammingDist]
  apply le_antisymm
  · obtain ⟨d, hd, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf x ⟨0, C.zero_mem⟩
    refine (TauCeti.hammingDistInf_le (C.add_mem hd hc)).trans ?_
    rw [hadd, hdist]
  · obtain ⟨d, hd, hdist⟩ :=
      TauCeti.exists_mem_hammingDist_eq_hammingDistInf (x + c) ⟨0, C.zero_mem⟩
    refine (TauCeti.hammingDistInf_le (C.add_mem hd hc)).trans ?_
    have hd_eq : d = d + c + c := by rw [add_assoc, bitvec_add_self, add_zero]
    rw [← hadd x (d + c) c, ← hd_eq, hdist]

/-- The squared norm `stateNormSq (cosetState Q x)` is strictly positive. -/
theorem stateNormSq_cosetState_pos (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    0 < stateNormSq (cosetState Q x) := by
  classical
  rw [stateNormSq_eq]
  refine Finset.sum_pos' (fun y _ ↦ sq_nonneg ‖cosetState Q x y‖) ⟨x, Finset.mem_univ x, ?_⟩
  have hcard : 0 < (Nat.card Q.cXDual : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hsqrt : 0 < Real.sqrt (Nat.card Q.cXDual) := Real.sqrt_pos.mpr hcard
  have hx : cosetState Q x x = (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) := by
    simp [cosetState, Q.cXDual.zero_mem]
  rw [hx]
  have hne : (1 / Real.sqrt (Nat.card Q.cXDual) : ℂ) ≠ 0 :=
    one_div_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt.ne')
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- The diagonal `Z`-sector distance operator $D_Z |x\rangle = d_{\mathrm{H}}(x, C_Z)|x\rangle$. -/
def distZOperator (Q : CSSCode ρX ρZ ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι where
  toFun ψ x := (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℂ) * ψ x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

/-- The Hadamard-conjugated `X`-sector distance operator
$D_X = H^{\otimes \iota} \mathrm{diag}(d_{\mathrm{H}}(u, C_X)) H^{\otimes \iota}$. -/
def distXOperator (Q : CSSCode ρX ρZ ι) : QubitSpace ι →ₗ[ℂ] QubitSpace ι :=
  walshHadamard.comp (Q.dual.distZOperator.comp walshHadamard)

/-- The `Z`-sector distance expectation $\sum_x d_{\mathrm{H}}(x, C_Z)\|\psi(x)\|^2$. -/
def distExpectationZ (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  expectation Q.distZOperator ψ

/-- Explicit sum formula for `distExpectationZ`. -/
theorem distExpectationZ_eq [DecidableEq ι] (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectationZ ψ =
      ∑ x : ι → ZMod 2,
        (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) * ‖ψ x‖ ^ 2 := by
  unfold distExpectationZ distZOperator; rw [expectation_eq]
  exact Finset.sum_congr rfl fun x _ ↦
    re_conj_mul_ofReal_mul (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) (ψ x)

/-- The `X`-sector distance expectation
$\sum_u d_{\mathrm{H}}(u, C_X)\|(H^{\otimes \iota}\psi)(u)\|^2$. -/
def distExpectationX (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  Q.dual.distExpectationZ (walshHadamard ψ)

/-- Definitional expansion of `CSSCode.distExpectationX`. -/
theorem distExpectationX_def (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectationX ψ = Q.dual.distExpectationZ (walshHadamard ψ) := by rfl

/-- Explicit sum formula for `distExpectationX`. -/
theorem distExpectationX_eq [DecidableEq ι] (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.distExpectationX ψ =
      ∑ u : ι → ZMod 2,
        (TauCeti.hammingDistInf u (Q.cX : Set (ι → ZMod 2)) : ℝ) * ‖walshHadamard ψ u‖ ^ 2 :=
  Q.dual.distExpectationZ_eq (walshHadamard ψ)

/-- The split CSS quantum distance expectation $\langle \psi, (D_X + D_Z) \psi \rangle$. -/
def cssDistExpectation (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  Q.distExpectationX ψ + Q.distExpectationZ ψ

/-- Definitional expansion of `CSSCode.cssDistExpectation`. -/
@[simp, grind =] theorem cssDistExpectation_def (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.cssDistExpectation ψ = Q.distExpectationX ψ + Q.distExpectationZ ψ := by rfl

/-- The total `Z`-check violation expectation
$\sum_{s \in \rho_Z} \langle \psi, \Pi_s^Z \psi \rangle$. -/
def checkExpectationZ (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  ∑ s : ρZ, expectation (Q.projZ s) ψ

/-- Explicit syndrome-weight sum formula for `checkExpectationZ`:
$\sum_{s \in \rho_Z} \langle \psi, \Pi_s^Z \psi \rangle = \sum_x |H_Z x| \|\psi(x)\|^2$. -/
theorem checkExpectationZ_eq [DecidableEq ι] (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.checkExpectationZ ψ =
      ∑ x : ι → ZMod 2, (hammingNorm (Q.hZ *ᵥ x) : ℝ) * ‖ψ x‖ ^ 2 := by
  unfold checkExpectationZ; simp_rw [expectation_eq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ s : ρZ,
      (starRingEnd ℂ (ψ x) * Q.projZ s ψ x).re =
        (if (Q.hZ *ᵥ x) s ≠ 0 then (1 : ℝ) else 0) * ‖ψ x‖ ^ 2 := fun s ↦ by
    rw [Q.projZ_apply, re_conj_mul_ofReal_mul]
  simp_rw [hterm, ← Finset.sum_mul]; congr 1; simp [hammingNorm, Finset.card_filter]

/-- The total `X`-check violation expectation in the Walsh–Hadamard basis. -/
def checkExpectationX (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  Q.dual.checkExpectationZ (walshHadamard ψ)

/-- Explicit syndrome-weight sum formula for `checkExpectationX`:
$\sum_u |H_X u| \|(H^{\otimes \iota}\psi)(u)\|^2$. -/
theorem checkExpectationX_eq [DecidableEq ι] (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.checkExpectationX ψ =
      ∑ u : ι → ZMod 2, (hammingNorm (Q.hX *ᵥ u) : ℝ) * ‖walshHadamard ψ u‖ ^ 2 :=
  Q.dual.checkExpectationZ_eq (walshHadamard ψ)

/-- The combined stabilizer check violation expectation. -/
def totalCheckExpectation (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) : ℝ :=
  Q.checkExpectationX ψ + Q.checkExpectationZ ψ

/-- Definitional expansion of `CSSCode.totalCheckExpectation`. -/
@[simp, grind =] theorem totalCheckExpectation_def (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.totalCheckExpectation ψ = Q.checkExpectationX ψ + Q.checkExpectationZ ψ := by rfl

/-- `totalCheckExpectation` is preserved under `walshHadamard` and dualizing `Q`. -/
theorem totalCheckExpectation_walshHadamard (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    Q.totalCheckExpectation (walshHadamard ψ) = Q.dual.totalCheckExpectation ψ := by
  unfold totalCheckExpectation checkExpectationX
  rw [walshHadamard_walshHadamard, add_comm]; rfl

/-- Classical soundness of `Q.hZ` bounds `Q.distExpectationZ ψ` by `Q.checkExpectationZ ψ`. -/
theorem distExpectationZ_le_checkExpectationZ {Q : CSSCode ρX ρZ ι} {rZ : ℝ}
    (hZ : Papers.arxiv_2209_11405.HasSoundness Q.hZ rZ) (ψ : QubitSpace ι) :
    rZ * (Fintype.card ρZ : ℝ) * Q.distExpectationZ ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationZ ψ := by
  classical
  rw [Q.distExpectationZ_eq, Q.checkExpectationZ_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hmul := mul_le_mul_of_nonneg_right (hZ x) (sq_nonneg ‖ψ x‖)
  rw [cZ_def]; linarith

/-- Classical soundness of `Q.hX` bounds `Q.distExpectationX ψ` by `Q.checkExpectationX ψ`. -/
theorem distExpectationX_le_checkExpectationX {Q : CSSCode ρX ρZ ι} {rX : ℝ}
    (hX : Papers.arxiv_2209_11405.HasSoundness Q.hX rX) (ψ : QubitSpace ι) :
    rX * (Fintype.card ρX : ℝ) * Q.distExpectationX ψ ≤
      (Fintype.card ι : ℝ) * Q.checkExpectationX ψ :=
  Q.dual.distExpectationZ_le_checkExpectationZ hX (walshHadamard ψ)

/-- Nonnegativity of `distExpectationZ`. -/
theorem distExpectationZ_nonneg (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    0 ≤ Q.distExpectationZ ψ := by
  classical rw [Q.distExpectationZ_eq]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `distExpectationX`. -/
theorem distExpectationX_nonneg (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    0 ≤ Q.distExpectationX ψ := Q.dual.distExpectationZ_nonneg (walshHadamard ψ)

/-- Nonnegativity of `checkExpectationZ`. -/
theorem checkExpectationZ_nonneg (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    0 ≤ Q.checkExpectationZ ψ := by
  classical rw [Q.checkExpectationZ_eq]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `totalCheckExpectation`. -/
theorem totalCheckExpectation_nonneg (Q : CSSCode ρX ρZ ι) (ψ : QubitSpace ι) :
    0 ≤ Q.totalCheckExpectation ψ :=
  add_nonneg (Q.dual.checkExpectationZ_nonneg (walshHadamard ψ)) (Q.checkExpectationZ_nonneg ψ)

/-- For any `x : ι → ZMod 2`, `walshHadamard (cosetState Q x)` vanishes outside `Q.cX`. -/
theorem walshHadamard_cosetState_eq_zero_of_notMem_cX (Q : CSSCode ρX ρZ ι)
    (x : ι → ZMod 2) {u : ι → ZMod 2} (hu : u ∉ Q.cX) :
    walshHadamard (cosetState Q x) u = 0 := by
  rw [cX_def, Matrix.mem_checkedBy_iff] at hu
  obtain ⟨r, hr⟩ : ∃ r : ρX, (Q.hX *ᵥ u) r ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
  have hstab := pauliX_cosetState (Matrix.row_mem_generatedBy Q.hX r) x
  have hwh := congrFun (congrArg walshHadamard hstab) u
  rw [walshHadamard_pauliX, pauliZ_apply] at hwh
  have hrow : Q.hX.row r ⬝ᵥ u = (Q.hX *ᵥ u) r := rfl
  rw [hrow, zmod2_val_eq_one_of_ne_zero hr, pow_one, neg_one_mul] at hwh
  exact CharZero.eq_neg_self_iff.mp hwh.symm

/-- For every `x : ι → ZMod 2`, `cosetState Q x` has zero `X`-check violation expectation. -/
@[simp] theorem checkExpectationX_cosetState (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    Q.checkExpectationX (cosetState Q x) = 0 := by
  classical
  rw [Q.checkExpectationX_eq]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ Q.cX
  · rw [cX_def, Matrix.mem_checkedBy_iff] at hu; simp [hu]
  · simp [Q.walshHadamard_cosetState_eq_zero_of_notMem_cX x hu]

/-- For every `x : ι → ZMod 2`, `cosetState Q x` has zero `X`-sector distance expectation. -/
@[simp] theorem distExpectationX_cosetState (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    Q.distExpectationX (cosetState Q x) = 0 := by
  classical
  rw [Q.distExpectationX_eq]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ Q.cX
  · simp [TauCeti.hammingDistInf_eq_zero_of_mem hu]
  · simp [Q.walshHadamard_cosetState_eq_zero_of_notMem_cX x hu]

/-- On `cosetState Q x`, the `Z`-check violation expectation equals
$|H_Z x| \cdot \|\mathrm{cosetState}\ Q\ x\|^2$. -/
theorem checkExpectationZ_cosetState (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    Q.checkExpectationZ (cosetState Q x) =
      (hammingNorm (Q.hZ *ᵥ x) : ℝ) * stateNormSq (cosetState Q x) := by
  classical
  rw [Q.checkExpectationZ_eq, stateNormSq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y - x ∈ Q.cXDual
  · have hyZ : y - x ∈ Q.cZ := Q.cXDual_le_cZ hy
    rw [cZ_def, Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, sub_eq_zero] at hyZ; rw [hyZ]
  · simp [cosetState, hy]

/-- On `cosetState Q x`, the `Z`-sector distance expectation equals
$d_{\mathrm{H}}(x, C_Z) \cdot \|\mathrm{cosetState}\ Q\ x\|^2$. -/
theorem distExpectationZ_cosetState (Q : CSSCode ρX ρZ ι) (x : ι → ZMod 2) :
    Q.distExpectationZ (cosetState Q x) =
      (TauCeti.hammingDistInf x (Q.cZ : Set (ι → ZMod 2)) : ℝ) * stateNormSq (cosetState Q x) := by
  classical
  rw [Q.distExpectationZ_eq, stateNormSq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y - x ∈ Q.cXDual
  · have hyZ : y - x ∈ Q.cZ := Q.cXDual_le_cZ hy
    have hy_eq : y = x + (y - x) := (add_sub_cancel x y).symm
    rw [hy_eq, hammingDistInf_add_of_mem x hyZ, ← hy_eq]
  · simp [cosetState, hy]

end CSSCode

end BasicOperators

section InnerProduct
variable {ι : Type*}

/-- The standard Hermitian inner product
$\langle \varphi, \psi \rangle = \sum_x \overline{\varphi(x)}\psi(x)$ on `QubitSpace ι`. -/
def innerProduct [Fintype ι] (φ ψ : QubitSpace ι) : ℂ := by
  classical exact ∑ x : ι → ZMod 2, starRingEnd ℂ (φ x) * ψ x

/-- Explicit sum formula for `innerProduct`. -/
theorem innerProduct_eq [Fintype ι] [DecidableEq ι] (φ ψ : QubitSpace ι) :
    innerProduct φ ψ = ∑ x : ι → ZMod 2, starRingEnd ℂ (φ x) * ψ x := by
  unfold innerProduct; convert rfl

/-- Real part of `innerProduct ψ (A ψ)` equals `expectation A ψ`. -/
theorem expectation_eq_re_innerProduct [Fintype ι] (A : QubitSpace ι →ₗ[ℂ] QubitSpace ι)
    (ψ : QubitSpace ι) : expectation A ψ = (innerProduct ψ (A ψ)).re := by
  classical rw [expectation_eq, innerProduct_eq, Complex.re_sum]

/-- `innerProduct ψ ψ` equals `(stateNormSq ψ : ℂ)`. -/
theorem innerProduct_self [Fintype ι] (ψ : QubitSpace ι) :
    innerProduct ψ ψ = (stateNormSq ψ : ℂ) := by
  classical
  rw [innerProduct_eq, stateNormSq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of `innerProduct ψ ψ` equals `stateNormSq ψ`. -/
theorem re_innerProduct_self [Fintype ι] (ψ : QubitSpace ι) :
    (innerProduct ψ ψ).re = stateNormSq ψ := by rw [innerProduct_self, Complex.ofReal_re]

/-- `innerProduct` is additive in the left argument. -/
theorem innerProduct_add_left [Fintype ι] (φ₁ φ₂ ψ : QubitSpace ι) :
    innerProduct (φ₁ + φ₂) ψ = innerProduct φ₁ ψ + innerProduct φ₂ ψ := by
  classical simp only [innerProduct_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `innerProduct` is subtractive in the left argument. -/
theorem innerProduct_sub_left [Fintype ι] (φ₁ φ₂ ψ : QubitSpace ι) :
    innerProduct (φ₁ - φ₂) ψ = innerProduct φ₁ ψ - innerProduct φ₂ ψ := by
  classical simp only [innerProduct_eq, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

/-- `innerProduct` distributes over finite sums in the left argument. -/
theorem innerProduct_sum_left [Fintype ι] {α : Type*} (s : Finset α)
    (f : α → QubitSpace ι) (ψ : QubitSpace ι) :
    innerProduct (∑ a ∈ s, f a) ψ = ∑ a ∈ s, innerProduct (f a) ψ := by
  classical
  rw [innerProduct_eq]; simp_rw [Finset.sum_apply, map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (innerProduct_eq _ _).symm

/-- `innerProduct` distributes over finite sums in the right argument. -/
theorem innerProduct_sum_right [Fintype ι] {α : Type*} (s : Finset α)
    (φ : QubitSpace ι) (f : α → QubitSpace ι) :
    innerProduct φ (∑ a ∈ s, f a) = ∑ a ∈ s, innerProduct φ (f a) := by
  classical
  rw [innerProduct_eq]; simp_rw [Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (innerProduct_eq _ _).symm

/-- `innerProduct φ φ = 0` implies `φ = 0`. -/
theorem eq_zero_of_innerProduct_self_eq_zero [Fintype ι] {φ : QubitSpace ι}
    (h : innerProduct φ φ = 0) : φ = 0 := by
  classical
  have hre : stateNormSq φ = 0 := by rw [← re_innerProduct_self, h, Complex.zero_re]
  rw [stateNormSq_eq, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg ‖φ x‖] at hre
  ext x; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hre x (Finset.mem_univ x)))

/-- The Walsh–Hadamard transform is self-adjoint with respect to `innerProduct`. -/
theorem innerProduct_walshHadamard_left [Fintype ι] (φ ψ : QubitSpace ι) :
    innerProduct (walshHadamard φ) ψ = innerProduct φ (walshHadamard ψ) := by
  classical
  rw [innerProduct_eq, innerProduct_eq]
  simp_rw [walshHadamard_apply]
  simp only [map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hc1 : starRingEnd ℂ (1 / (Real.sqrt (2 ^ Fintype.card ι) : ℂ)) =
      (1 / (Real.sqrt (2 ^ Fintype.card ι) : ℂ)) := by
    rw [map_div₀, map_one, Complex.conj_ofReal]
  have hc2 : starRingEnd ℂ ((-1 : ℂ) ^ (u ⬝ᵥ x).val) = (-1 : ℂ) ^ (x ⬝ᵥ u).val := by
    rw [map_pow, map_neg, map_one, dotProduct_comm]
  rw [hc1, hc2]; ring

/-- The Walsh–Hadamard transform preserves `innerProduct`. -/
theorem innerProduct_walshHadamard [Fintype ι] (φ ψ : QubitSpace ι) :
    innerProduct (walshHadamard φ) (walshHadamard ψ) = innerProduct φ ψ := by
  rw [innerProduct_walshHadamard_left, walshHadamard_walshHadamard]

/-- The Walsh–Hadamard transform preserves `stateNormSq`. -/
theorem stateNormSq_walshHadamard [Fintype ι] (ψ : QubitSpace ι) :
    stateNormSq (walshHadamard ψ) = stateNormSq ψ := by
  rw [← re_innerProduct_self, innerProduct_walshHadamard, re_innerProduct_self]

end InnerProduct

end Papers.arxiv_2209_11405
