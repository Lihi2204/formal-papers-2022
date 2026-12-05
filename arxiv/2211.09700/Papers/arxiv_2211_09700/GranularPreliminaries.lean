module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Granular Calculus, Fuzzy Polynomials, and Fuzzy Partition Preliminaries

Formalization of the preliminary theory for `arXiv:2211.09700v1` (*Granular $F$-transform and its
application* by Abha Tripathi, S. P. Tiwari, and J. Kavikumar), stated on canonical
`NumericalAnalysis.FuzzyNumber`, `NumericalAnalysis.FuzzyPartition`,
`NumericalAnalysis.UniformFuzzyPartition`, and `Polynomial ℝ` carriers under standard Lean axioms.

## Main declarations

- **Level-cut inversion, granular order, and coupled-RDM HMF arithmetic**:
  `hmf_levelCut_recovery`, `hmf_image_Icc_eq_levelCut`, `fuzzyNumber_eq_iff_hmf`,
  `fuzzyNumber_le_iff_hmf`, `hmf_sub_anticomm`, `hmf_sub_self_zero`, `hmf_div_self_one`,
  `hmf_add_mul_distrib`.
- **Granular differentiability and partial differentiability**:
  `hasDerivAt_hmf_and_deriv_eq_of_hasGrDerivAt`,
  `hasDerivWithinAt_hmf_and_derivWithin_eq_of_hasGrDerivWithinAt`,
  `exists_hasGrDerivAt_iff_uniform_hmf`, `HasGrPartialDerivAt`, `hmfPartialSlice`,
  `hmfPartialSlice_self`, `hasDerivAt_hmfPartialSlice_and_deriv_eq_of_hasGrPartialDerivAt`,
  `exists_hasGrPartialDerivAt_iff_uniform_hmf`, `hasGrPartialDerivAt_affine_nonneg`,
  `hasDerivAt_singleCoord_hmfComp`, `hasDerivAt_hmfComp_of_hasFDerivAt`.
- **Granular integration, fuzzy polynomial roots, and uniform partition integrals**:
  `grIntegral_hmf_of_grContinuousOn`, `isFuzzyRoot_iff_polynomial_isRoot`,
  `IsDecoupledFuzzyRoot.isFuzzyRoot`, `isDecoupledFuzzyRoot_ofReal_iff`,
  `isFuzzyRoot_ofReal_iff`, `noncrispQuadraticCoeffs`, `isFuzzyRoot_quadratic_noncrisp`,
  `uniformPartition_basis_subinterval_integrals`.
- **Statement-discrepancy counterexamples**:
  `erratum_rem2_1_iv_sub_sign`, `erratum_rem2_1_iii_hmf_product_not_closed`,
  `decoupledGrDist`, `erratum_def2_3_decoupled_metric`, `prop2_1Counterexample`,
  `erratum_prop2_1_converse`, `erratum_prop2_2_converse`.

## Source correspondence

From Section 2 of `abb.tex` (`arXiv:2211.09700v1`, lines 63–157):
- `\label{grhor}` (`abb.tex:64-68`) and `\label{grr1}` (`abb.tex:69-84`):
  `hmf_levelCut_recovery`, `hmf_image_Icc_eq_levelCut`, `fuzzyNumber_eq_iff_hmf`,
  `fuzzyNumber_le_iff_hmf`, `hmf_sub_anticomm`, `hmf_sub_self_zero`, `hmf_div_self_one`,
  `hmf_add_mul_distrib`, `erratum_rem2_1_iv_sub_sign`,
  `erratum_rem2_1_iii_hmf_product_not_closed`.
- `\label{grmetric}` (`abb.tex:88-91`) and `\label{grcont}` (`abb.tex:92-94`):
  `grDist_coupled_self_zero`, `grContinuousOn_iff_eps_delta`, `decoupledGrDist`,
  `erratum_def2_3_decoupled_metric`.
- `\label{grgrdif}` (`abb.tex:95-99`) and `\label{grgrdif1}` (`abb.tex:100-103`):
  `hasDerivAt_hmf_and_deriv_eq_of_hasGrDerivAt`,
  `hasDerivWithinAt_hmf_and_derivWithin_eq_of_hasGrDerivWithinAt`,
  `exists_hasGrDerivAt_iff_uniform_hmf`, `prop2_1Counterexample`, `erratum_prop2_1_converse`.
- `\label{grgrpdif}` (`abb.tex:104-109`):
  `HasGrPartialDerivAt`, `hmfPartialSlice`, `hmfPartialSlice_self`,
  `hasDerivAt_hmfPartialSlice_and_deriv_eq_of_hasGrPartialDerivAt`,
  `exists_hasGrPartialDerivAt_iff_uniform_hmf`, `hasGrPartialDerivAt_affine_nonneg`,
  `erratum_prop2_2_converse`, `hasDerivAt_singleCoord_hmfComp`,
  `hasDerivAt_hmfComp_of_hasFDerivAt`.
- `\label{grgrint}` (`abb.tex:110-115`): `grIntegral_hmf_of_grContinuousOn`.
- `\label{grgrpol}` (`abb.tex:116-118`), `\label{grroot}` (`abb.tex:120-122`), and `\label{grr2}`
  (`abb.tex:123-125`): `isFuzzyRoot_iff_polynomial_isRoot`, `IsDecoupledFuzzyRoot.isFuzzyRoot`,
  `isDecoupledFuzzyRoot_ofReal_iff`, `isFuzzyRoot_ofReal_iff`, `isFuzzyRoot_quadratic_noncrisp`.
- `\label{grFP}` (`abb.tex:127-135`), `\label{grlem}` (`abb.tex:143-148`), `\label{grft}`
  (`abb.tex:149-153`), and `\label{grift}` (`abb.tex:154-157`):
  `uniformPartition_basis_subinterval_integrals`.

## Formalization Notes

Five statement discrepancies in Section 2 of `arXiv:2211.09700v1` are analyzed with concrete
`FuzzyNumber` counterexamples and paired with their intended repaired formulations:
- Remark 2.1(iii) (`abb.tex:75-76`): single-variable nonlinear HMF products are not closed in
  `FuzzyNumber` (`erratum_rem2_1_iii_hmf_product_not_closed`); multivariable RDM arithmetic uses
  `hmfComp`.
- Remark 2.1(iv) (`abb.tex:78`): the printed sign identity `a₁ - a₂ = -(a₁ + a₂)` fails on
  positive triangular fuzzy numbers (`erratum_rem2_1_iv_sub_sign`); the repaired antisymmetry law
  is `a₁.hmf α μ - a₂.hmf α μ = -(a₂.hmf α μ - a₁.hmf α μ)` (`hmf_sub_anticomm`).
- Definition 2.3 (`abb.tex:88-91`): maximizing over independent RDM variables `μ₁, μ₂ ∈ [0, 1]`
  violates metric reflexivity and continuity of constant maps (`erratum_def2_3_decoupled_metric`);
  coupling `μ₁ = μ₂ = μ` yields `FuzzyNumber.grDist`.
- Propositions 2.1 and 2.2 (`abb.tex:100-109`): pointwise HMF differentiability and partial
  differentiability alone do not imply existence of `FuzzyNumber` granular derivatives
  (`erratum_prop2_1_converse`, `erratum_prop2_2_converse`); uniform HMF convergence toward a valid
  `FuzzyNumber` target characterizes granular (partial) differentiability
  (`exists_hasGrDerivAt_iff_uniform_hmf`, `exists_hasGrPartialDerivAt_iff_uniform_hmf`).
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis

/-! ### Level-cut inversion, granular order, and coupled-RDM HMF arithmetic -/

/-- Recovery of the lower and upper `α`-level endpoints of a fuzzy number from infima and suprema
of its horizontal membership function over `[α, 1] × [0, 1]`. -/
theorem hmf_levelCut_recovery (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sInf ((fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)) = a.lower α ∧
      sSup ((fun p : ℝ × ℝ ↦ a.hmf p.1 p.2) '' (Set.Icc α 1 ×ˢ Set.Icc 0 1)) = a.upper α :=
  ⟨a.sInf_hmf_eq_lower hα, a.sSup_hmf_eq_upper hα⟩

/-- At a fixed membership level `α ∈ [0, 1]`, the image of `[0, 1]` under `μ ↦ a.hmf α μ` equals
the closed `α`-level cut `[a.lower α, a.upper α]`. -/
theorem hmf_image_Icc_eq_levelCut (a : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fun μ : ℝ ↦ a.hmf α μ) '' Set.Icc (0 : ℝ) 1 = Set.Icc (a.lower α) (a.upper α) := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨μ, hμ, rfl⟩
    exact a.hmf_mem_Icc hα hμ
  · rcases eq_or_lt_of_le (a.lower_le_upper α hα) with hEq | hLt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      dsimp only
      rw [FuzzyNumber.hmf_zero_right]
      linarith [hx.1, hx.2]
    · have hden : 0 < a.upper α - a.lower α := sub_pos.mpr hLt
      refine ⟨(x - a.lower α) / (a.upper α - a.lower α), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le
      · rw [div_le_one hden]
        linarith [hx.2]
      · dsimp only
        rw [FuzzyNumber.hmf_def, mul_div_cancel₀ _ hden.ne', add_sub_cancel]

/-- Two fuzzy numbers are equal if and only if their horizontal membership functions coincide for
all `(α, μ) ∈ [0, 1]²`. -/
theorem fuzzyNumber_eq_iff_hmf (a₁ a₂ : FuzzyNumber) :
    a₁ = a₂ ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a₁.hmf α μ = a₂.hmf α μ :=
  FuzzyNumber.ext_hmf_iff a₁ a₂

/-- Granular partial order characterization: `a₁ ≤ a₂` holds if and only if
`a₁.hmf α μ ≤ a₂.hmf α μ` for all `(α, μ) ∈ [0, 1]²`. -/
theorem fuzzyNumber_le_iff_hmf (a₁ a₂ : FuzzyNumber) :
    a₁ ≤ a₂ ↔ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, a₁.hmf α μ ≤ a₂.hmf α μ :=
  FuzzyNumber.le_iff_hmf

/-- Antisymmetry of coupled-RDM horizontal membership subtraction:
`a₁.hmf α μ - a₂.hmf α μ = -(a₂.hmf α μ - a₁.hmf α μ)`. -/
theorem hmf_sub_anticomm (a₁ a₂ : FuzzyNumber) (α μ : ℝ) :
    a₁.hmf α μ - a₂.hmf α μ = -(a₂.hmf α μ - a₁.hmf α μ) := by
  ring

/-- Self-cancellation of coupled-RDM horizontal membership subtraction:
`a₁.hmf α μ - a₁.hmf α μ = 0`, overcoming the widening defect of standard interval subtraction. -/
theorem hmf_sub_self_zero (a₁ : FuzzyNumber) (α μ : ℝ) :
    a₁.hmf α μ - a₁.hmf α μ = 0 :=
  sub_self _

/-- Self-division identity in coupled-RDM horizontal membership arithmetic for a strictly positive
fuzzy number on `μ ∈ [0, 1]`: `a₁.hmf α μ / a₁.hmf α μ = 1`. -/
theorem hmf_div_self_one {a₁ : FuzzyNumber} (ha₁ : a₁.IsPositive) (α : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    a₁.hmf α μ / a₁.hmf α μ = 1 :=
  div_self (ha₁.hmf_pos α hμ).ne'

/-- Exact distributivity of coupled-RDM horizontal membership multiplication over addition:
`(a₁.hmf α μ + a₂.hmf α μ) * a₃.hmf α μ = a₁.hmf α μ * a₃.hmf α μ + a₂.hmf α μ * a₃.hmf α μ`. -/
theorem hmf_add_mul_distrib (a₁ a₂ a₃ : FuzzyNumber) (α μ : ℝ) :
    (a₁.hmf α μ + a₂.hmf α μ) * a₃.hmf α μ =
      a₁.hmf α μ * a₃.hmf α μ + a₂.hmf α μ * a₃.hmf α μ :=
  add_mul _ _ _

/-- Counterexample to the literal subtraction sign formula `a₁ - a₂ = -(a₁ + a₂)`: for the
strictly positive triangular fuzzy numbers `a₁ = a₂ = (1, 2, 3)`, both the coupled-RDM HMF
specialization at `(0, 0)` (`0 ≠ -2`) and Minkowski-scaled arithmetic (`-2 ≠ -6` at `(0, 0)`)
refute the printed sign. -/
theorem erratum_rem2_1_iv_sub_sign :
    let a₁ : FuzzyNumber := FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
    let a₂ : FuzzyNumber := FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
    a₁.IsPositive ∧ a₂.IsPositive ∧
      a₁.hmf 0 0 - a₂.hmf 0 0 ≠ -(a₁.hmf 0 0 + a₂.hmf 0 0) ∧
      a₁ + (-1 : ℝ) • a₂ ≠ (-1 : ℝ) • (a₁ + a₂) := by
  dsimp only
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpos : (FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)).IsPositive :=
    (FuzzyNumber.isPositive_triangular_iff _ _).mpr zero_lt_one
  refine ⟨hpos, hpos, ?_, ?_⟩
  · rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0]
    norm_num
  · intro h
    have h00 := congrArg (fun x : FuzzyNumber ↦ x.hmf 0 0) h
    simp only [FuzzyNumber.hmf_add, FuzzyNumber.hmf_smul_of_neg neg_one_lt_zero,
      FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at h00
    norm_num at h00

/-- Counterexample to closure of `FuzzyNumber` under single-RDM-variable HMF multiplication: for
the strictly positive triangular fuzzy number `a = (1, 2, 3)`, no `m : FuzzyNumber` satisfies
`m.hmf α μ = a.hmf α μ * a.hmf α μ` on `[0, 1]²` because `(a.hmf 0 μ)² = (1 + 2 μ)²` is nonlinear
in `μ` (`5 ≠ 4` at `μ = 1/2`). -/
theorem erratum_rem2_1_iii_hmf_product_not_closed :
    let a : FuzzyNumber := FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
    a.IsPositive ∧
      ¬ ∃ m : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        m.hmf α μ = a.hmf α μ * a.hmf α μ := by
  dsimp only
  refine ⟨(FuzzyNumber.isPositive_triangular_iff _ _).mpr zero_lt_one, ?_⟩
  rintro ⟨m, hm⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hm0 := hm 0 h0 0 h0
  have hm1 := hm 0 h0 1 h1
  have hmh := hm 0 h0 (1 / 2) hhalf
  rw [FuzzyNumber.hmf_zero_right, FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at hm0
  rw [FuzzyNumber.hmf_one_right, FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at hm1
  rw [FuzzyNumber.hmf_def, FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at hmh
  linarith

/-! ### Coupled granular metric vs. decoupled-RDM expression -/

/-- Reflexivity of the coupled-RDM granular metric `FuzzyNumber.grDist`. -/
theorem grDist_coupled_self_zero (a : FuzzyNumber) : a.grDist a = 0 :=
  FuzzyNumber.grDist_self a

/-- Epsilon-delta characterization of granular continuity on `[a₁, a₂]` with respect to the
coupled-RDM granular metric `FuzzyNumber.grDist`. -/
theorem grContinuousOn_iff_eps_delta (g : ℝ → FuzzyNumber) (a₁ a₂ : ℝ) :
    GrContinuousOn g (Set.Icc a₁ a₂) ↔
      ∀ u₀ ∈ Set.Icc a₁ a₂, ∀ ε > 0, ∃ δ > 0,
        ∀ u ∈ Set.Icc a₁ a₂, |u - u₀| < δ → (g u).grDist (g u₀) < ε :=
  grContinuousOn_iff g (Set.Icc a₁ a₂)

/-- Literal decoupled-RDM supremum `sup_{α ∈ [0, 1], μ₁, μ₂ ∈ [0, 1]} |a₁.hmf α μ₁ - a₂.hmf α μ₂|`
over independent RDM variables `μ₁, μ₂ ∈ [0, 1]`. -/
noncomputable def decoupledGrDist (a₁ a₂ : FuzzyNumber) : ℝ :=
  sSup ((fun q : ℝ × ℝ × ℝ ↦ |a₁.hmf q.1 q.2.1 - a₂.hmf q.1 q.2.2|) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)))

theorem decoupledGrDist_def (a₁ a₂ : FuzzyNumber) :
    decoupledGrDist a₁ a₂ =
      sSup ((fun q : ℝ × ℝ × ℝ ↦ |a₁.hmf q.1 q.2.1 - a₂.hmf q.1 q.2.2|) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))) := by rfl

/-- Counterexample showing that the decoupled-RDM supremum `decoupledGrDist` fails metric
reflexivity (`decoupledGrDist a a = 2 ≠ 0`) on `a = (0, 1, 2)` and prevents even the constant
fuzzy map `u ↦ a` on `[0, 1]` from satisfying epsilon-delta continuity at `ε = 1`. -/
theorem erratum_def2_3_decoupled_metric :
    let a : FuzzyNumber := FuzzyNumber.triangular 0 1 2 zero_le_one one_le_two
    decoupledGrDist a a = 2 ∧
      decoupledGrDist a a ≠ 0 ∧
      ¬ ∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, |u - 0| < δ → decoupledGrDist a a < 1 := by
  dsimp only
  set a : FuzzyNumber := FuzzyNumber.triangular 0 1 2 zero_le_one one_le_two
  have hval : decoupledGrDist a a = 2 := by
    rw [decoupledGrDist_def]
    set S : Set ℝ := (fun q : ℝ × ℝ × ℝ ↦ |a.hmf q.1 q.2.1 - a.hmf q.1 q.2.2|) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hmem : (2 : ℝ) ∈ S := by
      refine ⟨(0, 1, 0), ⟨h0, h1, h0⟩, ?_⟩
      dsimp only [a]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc zero_le_one one_le_two h0,
        FuzzyNumber.hmf_triangular_of_mem_Icc zero_le_one one_le_two h0]
      norm_num
    have hub : ∀ y ∈ S, y ≤ 2 := by
      rintro y ⟨⟨α, μ₁, μ₂⟩, ⟨hα, hμ₁, hμ₂⟩, rfl⟩
      dsimp only [a]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc zero_le_one one_le_two hα,
        FuzzyNumber.hmf_triangular_of_mem_Icc zero_le_one one_le_two hα, abs_le]
      constructor <;> nlinarith [hα.1, hα.2, hμ₁.1, hμ₁.2, hμ₂.1, hμ₂.2]
    exact le_antisymm (csSup_le ⟨2, hmem⟩ hub) (le_csSup ⟨2, hub⟩ hmem)
  refine ⟨hval, by linarith, ?_⟩
  rintro ⟨δ, hδ, hcont⟩
  have hlt := hcont 0 ⟨le_rfl, zero_le_one⟩ (by simpa using hδ)
  linarith

/-! ### Granular differentiability and partial differentiability -/

/-- Forward direction of horizontal membership differentiation: if `g` has granular derivative
`g'` at `u`, then for every `(α, μ) ∈ [0, 1]²`, `t ↦ (g t).hmf α μ` has classical derivative
`g'.hmf α μ` at `u`. -/
theorem hasDerivAt_hmf_and_deriv_eq_of_hasGrDerivAt {g : ℝ → FuzzyNumber} {g' : FuzzyNumber}
    {u α μ : ℝ} (hg : HasGrDerivAt g g' u)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (g t).hmf α μ) (g'.hmf α μ) u ∧
      deriv (fun t ↦ (g t).hmf α μ) u = g'.hmf α μ := by
  have hd := hasDerivAt_hmf_of_hasGrDerivAt hg hα hμ
  exact ⟨hd, hd.deriv⟩

/-- Within-interval horizontal membership differentiation on `[a₁, a₂]` (`a₁ < a₂`): if `g` has
granular derivative `g'` within `[a₁, a₂]` at `u ∈ [a₁, a₂]`, then `t ↦ (g t).hmf α μ` has
within-interval derivative `g'.hmf α μ` at `u` for every `(α, μ) ∈ [0, 1]²`. -/
theorem hasDerivWithinAt_hmf_and_derivWithin_eq_of_hasGrDerivWithinAt
    {g : ℝ → FuzzyNumber} {g' : FuzzyNumber} {a₁ a₂ u α μ : ℝ} (hab : a₁ < a₂)
    (hu : u ∈ Set.Icc a₁ a₂) (hg : HasGrDerivWithinAt g g' (Set.Icc a₁ a₂) u)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ (g t).hmf α μ) (g'.hmf α μ) (Set.Icc a₁ a₂) u ∧
      derivWithin (fun t ↦ (g t).hmf α μ) (Set.Icc a₁ a₂) u = g'.hmf α μ := by
  have hd := hasDerivWithinAt_hmf_of_hasGrDerivWithinAt hg hα hμ
  exact ⟨hd, hd.derivWithin (uniqueDiffOn_Icc hab u hu)⟩

/-- Exact characterization of granular differentiability at `u`: a fuzzy derivative `g'` exists
if and only if there is a valid `FuzzyNumber` whose HMF approximates the HMF difference quotients
of `g` uniformly over `(α, μ) ∈ [0, 1]²`. -/
theorem exists_hasGrDerivAt_iff_uniform_hmf (g : ℝ → FuzzyNumber) (u : ℝ) :
    (∃ g' : FuzzyNumber, HasGrDerivAt g g' u) ↔
      ∃ g' : FuzzyNumber, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ →
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          |((g (u + h)).hmf α μ - (g u).hmf α μ) / h - g'.hmf α μ| ≤ ε :=
  exists_congr fun g' ↦ hasGrDerivAt_iff g g' u

/-- Clamped triangular fuzzy function `u ↦ (0, 2 * clamp(u)², clamp(u))` on `[0, 1/2]`, whose
two-sided pointwise HMF derivative at the interior point `u = 3/8 ∈ (0, 1/2)` violates
upper-endpoint antitonicity (`3/2 > 1`). -/
noncomputable def prop2_1Counterexample (u : ℝ) : FuzzyNumber :=
  FuzzyNumber.triangular 0 (2 * (max 0 (min u (1 / 2))) ^ 2) (max 0 (min u (1 / 2)))
    (by positivity)
    (by nlinarith [le_max_left (0 : ℝ) (min u (1 / 2)),
      max_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (min_le_right u (1 / 2))])

/-- Counterexample to the literal converse of Proposition 2.1 (`abb.tex:100-103`) at the interior
point `u = 3/8 ∈ (0, 1/2)`: every HMF slice `t ↦ (prop2_1Counterexample t).hmf α μ` is two-sidedly
differentiable at `3/8` with derivative `(3/2) * α + (1 - α) * μ`, yet no `g' : FuzzyNumber` is a
granular derivative within `[0, 1/2]` or two-sidedly at `3/8`. -/
theorem erratum_prop2_1_converse :
    (3 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ (prop2_1Counterexample t).hmf α μ)
          ((3 / 2) * α + (1 - α) * μ) (3 / 8) ∧
        HasDerivWithinAt (fun t ↦ (prop2_1Counterexample t).hmf α μ)
          ((3 / 2) * α + (1 - α) * μ) (Set.Icc 0 (1 / 2)) (3 / 8)) ∧
      (¬ ∃ g' : FuzzyNumber,
        HasGrDerivWithinAt prop2_1Counterexample g' (Set.Icc 0 (1 / 2)) (3 / 8)) ∧
      (¬ ∃ g' : FuzzyNumber, HasGrDerivAt prop2_1Counterexample g' (3 / 8)) := by
  have hmem_ioo : (3 / 8 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  have hhd : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (prop2_1Counterexample t).hmf α μ)
        ((3 / 2) * α + (1 - α) * μ) (3 / 8) := by
    intro α hα μ _
    have hev : (fun t : ℝ ↦ (prop2_1Counterexample t).hmf α μ) =ᶠ[nhds (3 / 8)]
        fun t : ℝ ↦ 2 * t ^ 2 * α + t * (1 - α) * μ := by
      refine Filter.eventually_of_mem
        (Metric.ball_mem_nhds (3 / 8 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16)) fun t ht ↦ ?_
      have habs : |t - 3 / 8| < 1 / 16 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
      have ht0 : 0 ≤ t := by linarith [(abs_lt.mp habs).1]
      have ht1 : t ≤ 1 / 2 := by linarith [(abs_lt.mp habs).2]
      have hclamp : max 0 (min t (1 / 2)) = t := by rw [min_eq_left ht1, max_eq_right ht0]
      dsimp only [prop2_1Counterexample]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα, hclamp]
      ring
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * α + t * (1 - α) * μ)
        ((3 / 2) * α + (1 - α) * μ) (3 / 8) := by
      have hp1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * α) ((3 / 2) * α) (3 / 8) :=
        (((hasDerivAt_pow 2 (3 / 8 : ℝ)).const_mul (2 : ℝ)).mul_const α).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun t : ℝ ↦ t * (1 - α) * μ) ((1 - α) * μ) (3 / 8) := by
        simpa [mul_assoc] using (hasDerivAt_id (3 / 8 : ℝ)).mul_const ((1 - α) * μ)
      exact hp1.add hp2
    exact hpoly.congr_of_eventuallyEq hev
  have hnot_within : ¬ ∃ g' : FuzzyNumber,
      HasGrDerivWithinAt prop2_1Counterexample g' (Set.Icc 0 (1 / 2)) (3 / 8) := by
    rintro ⟨g', hg'⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hu_icc : (3 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hmem_ioo.1.le, hmem_ioo.2.le⟩
    have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (3 / 8) hu_icc
    have hd01_a := (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt hg' h0 h1).derivWithin huniq
    have hd01_b := (hhd 0 h0 1 h1).hasDerivWithinAt.derivWithin huniq
    have hd11_a := (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt hg' h1 h1).derivWithin huniq
    have hd11_b := (hhd 1 h1 1 h1).hasDerivWithinAt.derivWithin huniq
    rw [FuzzyNumber.hmf_one_right] at hd01_a hd11_a
    linarith [g'.upper_anti h0 h1 zero_le_one]
  refine ⟨hmem_ioo, fun α hα μ hμ ↦ ⟨hhd α hα μ hμ, (hhd α hα μ hμ).hasDerivWithinAt⟩,
    hnot_within, fun ⟨g', hg'⟩ ↦ hnot_within ⟨g', hg'.hasGrDerivWithinAt (Set.Icc 0 (1 / 2))⟩⟩

/-- Granular partial differentiability of a multivariable fuzzy mapping
`g : (Fin m → FuzzyNumber) → FuzzyNumber` at `q : Fin m → FuzzyNumber` along coordinate `i`
(`\label{grgrpdif}`, `abb.tex:104-109`): the coordinate perturbation
`h ↦ g (Function.update q i (q i + FuzzyNumber.ofReal h))` has granular derivative `dG` at `0`. -/
def HasGrPartialDerivAt {m : ℕ} (g : (Fin m → FuzzyNumber) → FuzzyNumber)
    (q : Fin m → FuzzyNumber) (i : Fin m) (dG : FuzzyNumber) : Prop :=
  HasGrDerivAt (fun h : ℝ ↦ g (Function.update q i (q i + FuzzyNumber.ofReal h))) dG 0

@[simp]
theorem hasGrPartialDerivAt_iff {m : ℕ} (g : (Fin m → FuzzyNumber) → FuzzyNumber)
    (q : Fin m → FuzzyNumber) (i : Fin m) (dG : FuzzyNumber) :
    HasGrPartialDerivAt g q i dG ↔
      HasGrDerivAt (fun h : ℝ ↦ g (Function.update q i (q i + FuzzyNumber.ofReal h))) dG 0 :=
  Iff.rfl

/-- Coordinate slice of a multivariable HMF kernel `G : (Fin m → ℝ) → ℝ` along its `i`-th
argument, holding all other coordinates fixed at `(p j u).hmf α (μ j)`. -/
def hmfPartialSlice {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) (i : Fin m) (z : ℝ) : ℝ :=
  G (Function.update (fun j ↦ (p j u).hmf α (μ j)) i z)

theorem hmfPartialSlice_def {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) (i : Fin m) :
    hmfPartialSlice G p u α μ i =
      fun z ↦ G (Function.update (fun j ↦ (p j u).hmf α (μ j)) i z) := by rfl

@[simp, grind =]
theorem hmfPartialSlice_apply {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) (i : Fin m) (z : ℝ) :
    hmfPartialSlice G p u α μ i z =
      G (Function.update (fun j ↦ (p j u).hmf α (μ j)) i z) := by rfl

/-- Evaluating `hmfPartialSlice` at `z = (p i u).hmf α (μ i)` recovers `hmfComp G p u α μ`. -/
theorem hmfPartialSlice_self {m : ℕ} (G : (Fin m → ℝ) → ℝ) (p : Fin m → ℝ → FuzzyNumber)
    (u α : ℝ) (μ : Fin m → ℝ) (i : Fin m) :
    hmfPartialSlice G p u α μ i ((p i u).hmf α (μ i)) = hmfComp G p u α μ := by
  rw [hmfPartialSlice_apply, hmfComp_apply, Function.update_eq_self]

/-- Forward direction of Proposition 2.2 (`\label{grgrpdif}`, `abb.tex:104-109`): if `g` admits
HMF representation `G` at `(α, ν) ∈ [0, 1]²` and has `i`-th granular partial derivative `dG` at
`fun j ↦ p j u`, then `hmfPartialSlice G p u α (fun _ ↦ ν) i` is classically differentiable at
`(p i u).hmf α ν` with derivative `dG.hmf α ν`. -/
theorem hasDerivAt_hmfPartialSlice_and_deriv_eq_of_hasGrPartialDerivAt {m : ℕ}
    {g : (Fin m → FuzzyNumber) → FuzzyNumber} {G : (Fin m → ℝ) → ℝ}
    {p : Fin m → ℝ → FuzzyNumber} {u α ν : ℝ} {i : Fin m} {dG : FuzzyNumber}
    (hker : ∀ q : Fin m → FuzzyNumber, (g q).hmf α ν = G (fun j ↦ (q j).hmf α ν))
    (hg : HasGrPartialDerivAt g (fun j ↦ p j u) i dG)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (hmfPartialSlice G p u α (fun _ ↦ ν) i) (dG.hmf α ν) ((p i u).hmf α ν) ∧
      deriv (hmfPartialSlice G p u α (fun _ ↦ ν) i) ((p i u).hmf α ν) = dG.hmf α ν := by
  set z₀ : ℝ := (p i u).hmf α ν
  have hd0 := hasDerivAt_hmf_of_hasGrDerivAt hg hα hν
  have hfn : (fun h : ℝ ↦
        (g (Function.update (fun j ↦ p j u) i (p i u + FuzzyNumber.ofReal h))).hmf α ν) =
      fun h : ℝ ↦ hmfPartialSlice G p u α (fun _ ↦ ν) i (z₀ + h) := by
    ext h
    rw [hker, hmfPartialSlice_apply]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      simp [z₀, FuzzyNumber.hmf_add, FuzzyNumber.hmf_ofReal]
    · simp [hj]
  rw [hfn] at hd0
  have hshift : HasDerivAt (fun z : ℝ ↦ z - z₀) 1 z₀ := (hasDerivAt_id z₀).sub_const z₀
  have hcomp := HasDerivAt.comp (h := fun z : ℝ ↦ z - z₀) z₀
    (by simpa only [sub_self] using hd0) hshift
  have hd : HasDerivAt (hmfPartialSlice G p u α (fun _ ↦ ν) i) (dG.hmf α ν) z₀ :=
    (hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def]; rw [add_sub_cancel])).congr_deriv (mul_one _)
  exact ⟨hd, hd.deriv⟩

/-- Repaired characterization of Proposition 2.2 (`\label{grgrpdif}`, `abb.tex:104-109`): `g` has
an `i`-th granular partial derivative at `q` if and only if there exists `dG : FuzzyNumber` whose
HMF approximates the `i`-th partial HMF difference quotients uniformly over `(α, μ) ∈ [0, 1]²`. -/
theorem exists_hasGrPartialDerivAt_iff_uniform_hmf {m : ℕ}
    (g : (Fin m → FuzzyNumber) → FuzzyNumber) (q : Fin m → FuzzyNumber) (i : Fin m) :
    (∃ dG : FuzzyNumber, HasGrPartialDerivAt g q i dG) ↔
      ∃ dG : FuzzyNumber, ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ →
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          |((g (Function.update q i (q i + FuzzyNumber.ofReal h))).hmf α μ -
            (g q).hmf α μ) / h - dG.hmf α μ| ≤ ε := by
  have hq0 : Function.update q i (q i + FuzzyNumber.ofReal 0) = q := by
    rw [FuzzyNumber.ofReal_zero, add_zero, Function.update_eq_self]
  refine exists_congr fun dG ↦ ?_
  rw [hasGrPartialDerivAt_iff, hasGrDerivAt_iff]
  simp only [zero_add, hq0]

/-- Non-degenerate multivariable fuzzy affine combination `q ↦ c₀ + ∑ j, w j • q j` (`0 ≤ w j`)
is granular partially differentiable in each coordinate `i` with partial derivative
`FuzzyNumber.ofReal (w i)`. -/
theorem hasGrPartialDerivAt_affine_nonneg {m : ℕ} (c₀ : FuzzyNumber) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (q : Fin m → FuzzyNumber) (i : Fin m) :
    HasGrPartialDerivAt (fun r : Fin m → FuzzyNumber ↦ c₀ + ∑ j : Fin m, w j • r j) q i
      (FuzzyNumber.ofReal (w i)) := by
  rw [hasGrPartialDerivAt_iff]
  have hq0 : Function.update q i (q i + FuzzyNumber.ofReal 0) = q := by
    rw [FuzzyNumber.ofReal_zero, add_zero, Function.update_eq_self]
  refine hasGrDerivAt_of_uniform_hmf_deriv fun ε hε ↦ ⟨1, zero_lt_one, fun h hh _ α _ μ _ ↦ ?_⟩
  rw [zero_add, hq0, FuzzyNumber.hmf_add, FuzzyNumber.hmf_add, FuzzyNumber.hmf_sum,
    FuzzyNumber.hmf_sum, FuzzyNumber.hmf_ofReal]
  have hdiff : (c₀.hmf α μ + ∑ x : Fin m,
        (w x • Function.update q i (q i + FuzzyNumber.ofReal h) x).hmf α μ) -
      (c₀.hmf α μ + ∑ x : Fin m, (w x • q x).hmf α μ) = w i * h := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ x : Fin m,
        (w x • Function.update q i (q i + FuzzyNumber.ofReal h) x).hmf α μ -
          (w x • q x).hmf α μ = if x = i then w i * h else 0 := fun x ↦ by
      rw [FuzzyNumber.hmf_smul_of_nonneg (hw x), FuzzyNumber.hmf_smul_of_nonneg (hw x)]
      by_cases hx : x = i
      · subst hx
        simp only [Function.update_self, ↓reduceIte, FuzzyNumber.hmf_add, FuzzyNumber.hmf_ofReal]
        ring
      · simp only [Function.update_of_ne hx, hx, ↓reduceIte, sub_self]
    simp [hterm]
  rw [hdiff, mul_div_cancel_right₀ (w i) hh, sub_self, abs_zero]
  exact hε.le

/-- Counterexample to the literal converse of Proposition 2.2 (`\label{grgrpdif}`,
`abb.tex:104-109`): for `m = 1`, `G(z) = -(z 0)²`, and positive non-crisp `p 0 u = (1, 2, 3)`,
every HMF partial slice is smooth, yet no `dG : FuzzyNumber` has HMF matching its partial
derivative (`-2 > -6` violates `dG.lower 0 ≤ dG.upper 0`). -/
theorem erratum_prop2_2_converse :
    let G : (Fin 1 → ℝ) → ℝ := fun z ↦ -(z 0) ^ 2
    let p : Fin 1 → ℝ → FuzzyNumber :=
      fun _ _ ↦ FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
    (p 0 0).IsPositive ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ : Fin 1 → ℝ, (∀ j, μ j ∈ Set.Icc (0 : ℝ) 1) →
        HasDerivAt (hmfPartialSlice G p 0 α μ 0) (-2 * (p 0 0).hmf α (μ 0))
          ((p 0 0).hmf α (μ 0))) ∧
      ¬ ∃ dG : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ : Fin 1 → ℝ,
        (∀ j, μ j ∈ Set.Icc (0 : ℝ) 1) →
        deriv (hmfPartialSlice G p 0 α μ 0) ((p 0 0).hmf α (μ 0)) = dG.hmf α (μ 0) := by
  intro G p
  have hslice : ∀ α (μ : Fin 1 → ℝ), hmfPartialSlice G p 0 α μ 0 = fun z : ℝ ↦ -z ^ 2 := by
    intro α μ; ext z; simp [G]
  have hderiv : ∀ α (μ : Fin 1 → ℝ), HasDerivAt (hmfPartialSlice G p 0 α μ 0)
      (-2 * (p 0 0).hmf α (μ 0)) ((p 0 0).hmf α (μ 0)) := fun α μ ↦ by
    rw [hslice]
    have hneg := (hasDerivAt_pow 2 ((p 0 0).hmf α (μ 0))).neg
    exact (hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  refine ⟨(FuzzyNumber.isPositive_triangular_iff _ _).mpr zero_lt_one,
    fun α _ μ _ ↦ hderiv α μ, ?_⟩
  rintro ⟨dG, hdG⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have heq0 := hdG 0 h0 (fun _ ↦ 0) (fun _ ↦ h0)
  have heq1 := hdG 0 h0 (fun _ ↦ 1) (fun _ ↦ h1)
  rw [(hderiv 0 (fun _ ↦ 0)).deriv, FuzzyNumber.hmf_zero_right dG,
    FuzzyNumber.hmf_zero_right (p 0 0)] at heq0
  rw [(hderiv 0 (fun _ ↦ 1)).deriv, FuzzyNumber.hmf_one_right dG,
    FuzzyNumber.hmf_one_right (p 0 0)] at heq1
  dsimp only [p] at heq0 heq1
  rw [FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0] at heq0
  rw [FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0] at heq1
  linarith [dG.lower_le_upper 0 h0]

/-- Single-coordinate granular chain rule: if `G` has `i`-th partial HMF derivative `dG` at
`fun j ↦ (p j u).hmf α (μ j)` and `p i` has granular derivative `g'` at `u`, then varying `p i`
along `t` while holding other coordinates at `u` has derivative `dG * g'.hmf α (μ i)`. -/
theorem hasDerivAt_singleCoord_hmfComp {m : ℕ} {G : (Fin m → ℝ) → ℝ}
    {p : Fin m → ℝ → FuzzyNumber} {u α : ℝ} {μ : Fin m → ℝ} {i : Fin m}
    {dG : ℝ} {g' : FuzzyNumber}
    (hG : HasDerivAt (hmfPartialSlice G p u α μ i) dG ((p i u).hmf α (μ i)))
    (hp : HasGrDerivAt (p i) g' u)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ i ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ G (Function.update (fun j ↦ (p j u).hmf α (μ j)) i ((p i t).hmf α (μ i))))
      (dG * g'.hmf α (μ i)) u := by
  simpa only [Function.comp_def, hmfPartialSlice_apply] using
    hG.comp u (hasDerivAt_hmf_of_hasGrDerivAt hp hα hμ)

/-- Multivariable HMF chain rule: if `G : (Fin m → ℝ) → ℝ` is Fréchet differentiable at
`fun j ↦ (p j u).hmf α (μ j)` and each coordinate `p j` has granular derivative `dp j` at `u`,
then `t ↦ hmfComp G p t α μ` is differentiable at `u` with derivative
`∑ j : Fin m, L (Pi.single j 1) * (dp j).hmf α (μ j)`. -/
theorem hasDerivAt_hmfComp_of_hasFDerivAt {m : ℕ} {G : (Fin m → ℝ) → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] ℝ} {p : Fin m → ℝ → FuzzyNumber} {dp : Fin m → FuzzyNumber}
    {u α : ℝ} {μ : Fin m → ℝ}
    (hG : HasFDerivAt G L (fun j ↦ (p j u).hmf α (μ j)))
    (hp : ∀ j : Fin m, HasGrDerivAt (p j) (dp j) u)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ j : Fin m, μ j ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ hmfComp G p t α μ)
      (∑ j : Fin m, L (Pi.single j 1) * (dp j).hmf α (μ j)) u := by
  classical
  have hcoord : HasDerivAt (fun t : ℝ ↦ fun j : Fin m ↦ (p j t).hmf α (μ j))
      (fun j : Fin m ↦ (dp j).hmf α (μ j)) u := by
    rw [hasDerivAt_pi]
    exact fun j ↦ hasDerivAt_hmf_of_hasGrDerivAt (hp j) hα (hμ j)
  have hcomp : HasDerivAt (fun t ↦ G (fun j ↦ (p j t).hmf α (μ j)))
      (L (fun j ↦ (dp j).hmf α (μ j))) u :=
    hG.comp_hasDerivAt u hcoord
  have hvec : (fun j : Fin m ↦ (dp j).hmf α (μ j)) =
      ∑ j : Fin m, (dp j).hmf α (μ j) • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hL : L (fun j ↦ (dp j).hmf α (μ j)) =
      ∑ j : Fin m, L (Pi.single j 1) * (dp j).hmf α (μ j) := by
    conv_lhs => rw [hvec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [L.map_smul, smul_eq_mul, mul_comm]
  simpa only [hmfComp_apply, hL] using hcomp

/-! ### Granular integration, fuzzy polynomial roots, and uniform partition integrals -/

/-- Every granular continuous fuzzy function on `[a₁, a₂]` (`a₁ ≤ a₂`) is granular integrable and
satisfies `(grIntegral g a₁ a₂).hmf α μ = ∫ u in a₁..a₂, (g u).hmf α μ` for all `α ∈ [0, 1]` and
`μ ∈ ℝ`. -/
theorem grIntegral_hmf_of_grContinuousOn {g : ℝ → FuzzyNumber} {a₁ a₂ : ℝ} (hab : a₁ ≤ a₂)
    (hg : GrContinuousOn g (Set.Icc a₁ a₂)) :
    GrIntegrableOn g a₁ a₂ ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ : ℝ,
        (grIntegral g a₁ a₂).hmf α μ = ∫ u in a₁..a₂, (g u).hmf α μ := by
  have hint : GrIntegrableOn g a₁ a₂ := hg.grIntegrableOn hab
  exact ⟨hint, fun _ hα μ ↦ grIntegral_hmf hab hint hα μ⟩

/-- Equivalence between `IsFuzzyRoot a p` and `p.hmf α μ` being a `Polynomial.IsRoot` of the HMF
specialized polynomial `grFuzzyPolyAt a α (fun _ ↦ μ)` for all `(α, μ) ∈ [0, 1]²`. -/
theorem isFuzzyRoot_iff_polynomial_isRoot {n : ℕ} (a : Fin (n + 1) → FuzzyNumber)
    (p : FuzzyNumber) :
    IsFuzzyRoot a p ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        Polynomial.IsRoot (grFuzzyPolyAt a α (fun _ ↦ μ)) (p.hmf α μ) := by
  simp only [isFuzzyRoot_iff, Polynomial.IsRoot.def, grFuzzyPolyEval_def]

/-- Every decoupled-RDM fuzzy root is a coupled-RDM fuzzy root. -/
theorem IsDecoupledFuzzyRoot.isFuzzyRoot {n : ℕ} {a : Fin (n + 1) → FuzzyNumber}
    {p : FuzzyNumber} (hp : IsDecoupledFuzzyRoot a p) :
    IsFuzzyRoot a p := by
  rw [isFuzzyRoot_iff]
  intro α hα μ hμ
  exact (isDecoupledFuzzyRoot_iff a p).mp hp α hα (fun _ ↦ μ) (fun _ ↦ hμ) μ hμ

/-- Crisp characterization of `IsDecoupledFuzzyRoot`: for crisp coefficients `ofReal (c k)` and a
crisp candidate `ofReal x₀`, decoupled fuzzy rootness is equivalent to `∑ c k * x₀^k = 0`. -/
theorem isDecoupledFuzzyRoot_ofReal_iff {n : ℕ} (c : Fin (n + 1) → ℝ) (x₀ : ℝ) :
    IsDecoupledFuzzyRoot (fun k ↦ FuzzyNumber.ofReal (c k)) (FuzzyNumber.ofReal x₀) ↔
      ∑ k : Fin (n + 1), c k * x₀ ^ (k : ℕ) = 0 := by
  rw [isDecoupledFuzzyRoot_iff]
  refine ⟨fun h ↦ ?_, fun h α _ μa _ μp _ ↦ ?_⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simpa [grFuzzyPolyEval_apply, FuzzyNumber.hmf_ofReal] using
      h 0 h0 (fun _ ↦ 0) (fun _ ↦ h0) 0 h0
  · simpa [grFuzzyPolyEval_apply, FuzzyNumber.hmf_ofReal] using h

/-- Crisp characterization of `IsFuzzyRoot`: for crisp coefficients `ofReal (c k)` and a crisp
candidate `ofReal x₀`, coupled fuzzy rootness is equivalent to `∑ c k * x₀^k = 0`. -/
theorem isFuzzyRoot_ofReal_iff {n : ℕ} (c : Fin (n + 1) → ℝ) (x₀ : ℝ) :
    IsFuzzyRoot (fun k ↦ FuzzyNumber.ofReal (c k)) (FuzzyNumber.ofReal x₀) ↔
      ∑ k : Fin (n + 1), c k * x₀ ^ (k : ℕ) = 0 := by
  rw [isFuzzyRoot_iff]
  refine ⟨fun h ↦ ?_, fun h α _ μ _ ↦ ?_⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    simpa [grFuzzyPolyEval_apply, FuzzyNumber.hmf_ofReal] using h 0 h0 0 h0
  · simpa [grFuzzyPolyEval_apply, FuzzyNumber.hmf_ofReal] using h

/-- Concrete non-crisp positive triangular coefficient tuple `((1, 2, 3), (2, 4, 6), (1, 2, 3))`
for the quadratic granular fuzzy polynomial `(1, 2, 3) p² + (2, 4, 6) p + (1, 2, 3)`. -/
def noncrispQuadraticCoeffs : Fin 3 → FuzzyNumber :=
  ![FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)]

/-- Intended-domain fuzzy polynomial root with genuinely non-crisp positive triangular
coefficients: every `noncrispQuadraticCoeffs k` is strictly positive and non-crisp, `ofReal (-1)`
is a coupled-RDM fuzzy root, and `ofReal (-1)` is not a decoupled-RDM fuzzy root. -/
theorem isFuzzyRoot_quadratic_noncrisp :
    (∀ k : Fin 3, (noncrispQuadraticCoeffs k).IsPositive) ∧
      (∀ k : Fin 3, (noncrispQuadraticCoeffs k).lower 0 < (noncrispQuadraticCoeffs k).upper 0) ∧
      IsFuzzyRoot noncrispQuadraticCoeffs (FuzzyNumber.ofReal (-1)) ∧
      ¬ IsDecoupledFuzzyRoot noncrispQuadraticCoeffs (FuzzyNumber.ofReal (-1)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [noncrispQuadraticCoeffs]
  · intro k
    fin_cases k <;>
      · dsimp [noncrispQuadraticCoeffs]
        rw [FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0,
          FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0]
        norm_num
  · rw [isFuzzyRoot_iff]
    intro α hα μ _
    rw [grFuzzyPolyEval_apply, Fin.sum_univ_three]
    dsimp [noncrispQuadraticCoeffs]
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα,
      FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα, FuzzyNumber.hmf_ofReal]
    ring
  · intro hdec
    have heval := (isDecoupledFuzzyRoot_iff _ _).mp hdec 0 h0 ![0, 1, 0]
      (fun k ↦ by fin_cases k <;> simp [h0, h1]) 0 h0
    rw [grFuzzyPolyEval_apply, Fin.sum_univ_three] at heval
    dsimp [noncrispQuadraticCoeffs] at heval
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0,
      FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0, FuzzyNumber.hmf_ofReal] at heval
    norm_num at heval

/-- Subinterval integral formulas for a uniform fuzzy partition on `[a₁, a₂]` with `3 ≤ m`:
the boundary basis integrals over `[u₀, u₁]` and `[u_{m-2}, u_{m-1}]` equal `P.step / 2`, while
each interior basis integral over `[u_{i-1}, u_{i+1}]` equals `P.step`. -/
theorem uniformPartition_basis_subinterval_integrals {a₁ a₂ : ℝ} {m : ℕ}
    (P : UniformFuzzyPartition a₁ a₂ m) (hm3 : 3 ≤ m) :
    (∫ u in (P.nodes ⟨0, by omega⟩)..(P.nodes ⟨1, by omega⟩), P.basis ⟨0, by omega⟩ u) =
        P.step / 2 ∧
      (∫ u in (P.nodes ⟨m - 2, by omega⟩)..(P.nodes ⟨m - 1, by omega⟩),
          P.basis ⟨m - 1, by omega⟩ u) = P.step / 2 ∧
      ∀ (i : Fin m), 0 < (i : ℕ) → ∀ (hi1 : (i : ℕ) + 1 < m),
        (∫ u in (P.nodes ⟨(i : ℕ) - 1, by omega⟩)..(P.nodes ⟨(i : ℕ) + 1, hi1⟩), P.basis i u) =
          P.step := by
  refine ⟨?_, ?_, fun i hi0 hi1 ↦ ?_⟩
  · rw [← P.toFuzzyPartition.intervalIntegral_basis_zero, P.integral_basis_zero hm3]
  · rw [← P.toFuzzyPartition.intervalIntegral_basis_last, P.integral_basis_last hm3]
  · have hleft : P.nodes ⟨(i : ℕ) - 1, by omega⟩ ∈ Set.Icc a₁ a₂ :=
      P.nodes_mem_Icc ⟨(i : ℕ) - 1, by omega⟩
    have hmid : P.nodes i ∈ Set.Icc a₁ a₂ := P.nodes_mem_Icc i
    have hright : P.nodes ⟨(i : ℕ) + 1, hi1⟩ ∈ Set.Icc a₁ a₂ :=
      P.nodes_mem_Icc ⟨(i : ℕ) + 1, hi1⟩
    have h1 : IntervalIntegrable (P.basis i) MeasureTheory.volume
        (P.nodes ⟨(i : ℕ) - 1, by omega⟩) (P.nodes i) :=
      P.intervalIntegrable_basis_sub i hleft.1
        ((P.nodes_le_iff _ _).mpr (by rw [Fin.le_def]; dsimp; omega)) hmid.2
    have h2 : IntervalIntegrable (P.basis i) MeasureTheory.volume
        (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi1⟩) :=
      P.intervalIntegrable_basis_sub i hmid.1
        ((P.nodes_le_iff _ _).mpr (by rw [Fin.le_def]; dsimp; omega)) hright.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← P.toFuzzyPartition.intervalIntegral_basis_interior i hi0 hi1,
      P.integral_basis_interior hm3 i hi0 hi1]

end Papers.arxiv_2211_09700
