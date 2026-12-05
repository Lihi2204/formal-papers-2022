module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Martin
   Kružík, "Global weight optimization of frame structures with polynomial programming",
   arXiv:2211.14066, https://arxiv.org/abs/2211.14066, DOI:
   https://doi.org/10.1007/s00158-023-03715-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Polynomial Matrix Inequalities and the Moment–Sum-of-Squares Hierarchy

This module formalizes Section 2 (`sec:po`) of Tyburec, Kočvara, and Kružík (`arXiv:2211.14066v1`)
under standard Lean axioms, presenting polynomial matrix inequality (PMI) optimization problems,
matrix sum-of-squares representations, the Archimedean compactness assumption, the truncated
moment–SOS semidefinite relaxation hierarchy, and the Henrion–Lasserre convergence theorem via
Putinar's Positivstellensatz:

1. **Polynomial matrix inequalities (`eq:polyproblem`, `eq:Gcon`)**: `PolyMatrix`,
   `evalPolyMatrix`, `pmiFeasibleSet`, `pmiOptVal`, and the scalar quadratic-form polynomial
   `pmiQuadForm`, together with the scalarized characterization
   `mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg`.
2. **Matrix sum-of-squares (`def:sos`)**: `IsMatrixSOS`, pointwise evaluation equivalence
   `isMatrixSOS_iff_forall_eval`, reduction to scalar sums of squares in dimension `m = 1`
   (`isMatrixSOS_iff_isSumSq_one`), pointwise positive semidefiniteness
   (`IsMatrixSOS.eval_posSemidef`), and trace-quadratic-form expansions.
3. **Archimedean assumption (`ass:archimedean`)**: `IsArchimedeanPMI`, matrix-inner-product
   equivalence `isArchimedeanPMI_iff_trace_transpose`, scalar and matrix quadratic modules
   `pmiQuadraticModule` and `pmiMatrixQuadraticModule`, basic closed locus identifications,
   Archimedeanness of `pmiMatrixQuadraticModule`, and compactness of `pmiFeasibleSet`
   (`IsArchimedeanPMI.isCompact_pmiFeasibleSet`).
4. **Truncated moment–SOS hierarchy (`eq:truncation`) and Theorem 1 (`th:convergence`)**:
   `polyMatrixHalfDegree`, `blockLocalizingMatrix`, `IsMomentRelaxationFeasible`,
   `momentRelaxationVal`, weak duality (`momentRelaxationVal_le_pmiOptVal`), monotonicity
   (`momentRelaxationVal_mono`), Cauchy–Schwarz and localizing moment inequalities, and
   monotone asymptotic convergence `tendsto_momentRelaxationVal` and
   `eventually_mono_and_tendsto_momentRelaxationVal`.

## Main declarations

* `Papers.arxiv_2211_14066.PolyMatrix`, `Papers.arxiv_2211_14066.evalPolyMatrix`,
  `Papers.arxiv_2211_14066.pmiFeasibleSet`, `Papers.arxiv_2211_14066.pmiOptVal`,
  `Papers.arxiv_2211_14066.pmiQuadForm`,
  `Papers.arxiv_2211_14066.mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg`.
* `Papers.arxiv_2211_14066.IsMatrixSOS`,
  `Papers.arxiv_2211_14066.isMatrixSOS_iff_forall_eval`,
  `Papers.arxiv_2211_14066.isMatrixSOS_iff_isSumSq_one`,
  `Papers.arxiv_2211_14066.IsMatrixSOS.eval_posSemidef`.
* `Papers.arxiv_2211_14066.IsArchimedeanPMI`,
  `Papers.arxiv_2211_14066.isArchimedeanPMI_iff_trace_transpose`,
  `Papers.arxiv_2211_14066.pmiQuadraticModule`,
  `Papers.arxiv_2211_14066.pmiMatrixQuadraticModule`,
  `Papers.arxiv_2211_14066.basicClosedSet_pmiQuadraticModule`,
  `Papers.arxiv_2211_14066.basicClosedSet_pmiMatrixQuadraticModule`,
  `Papers.arxiv_2211_14066.IsArchimedeanPMI.isArchimedeanMatrixQuadraticModule`,
  `Papers.arxiv_2211_14066.IsArchimedeanPMI.isCompact_pmiFeasibleSet`.
* `Papers.arxiv_2211_14066.polyMatrixHalfDegree`,
  `Papers.arxiv_2211_14066.blockLocalizingMatrix`,
  `Papers.arxiv_2211_14066.IsMomentRelaxationFeasible`,
  `Papers.arxiv_2211_14066.momentRelaxationVal`,
  `Papers.arxiv_2211_14066.isMomentRelaxationFeasible_eval`,
  `Papers.arxiv_2211_14066.momentRelaxationVal_mono`,
  `Papers.arxiv_2211_14066.momentRelaxationVal_le_pmiOptVal`,
  `Papers.arxiv_2211_14066.tendsto_momentRelaxationVal`,
  `Papers.arxiv_2211_14066.eventually_mono_and_tendsto_momentRelaxationVal`,
  `Papers.arxiv_2211_14066.moment_sq_le`,
  `Papers.arxiv_2211_14066.moment_nonneg_of_isBoundedDegreeSOS`,
  `Papers.arxiv_2211_14066.moment_localizing_nonneg`.

## Source correspondence

* Problem `eq:polyproblem` and PMI constraint `eq:Gcon`: `PolyMatrix`, `evalPolyMatrix`,
  `pmiFeasibleSet`, `pmiOptVal`, `pmiQuadForm`, and
  `mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg`.
* Definition `def:sos`: `IsMatrixSOS`, `isMatrixSOS_iff_forall_eval`,
  `isMatrixSOS_iff_isSumSq_one`, and `IsMatrixSOS.eval_posSemidef`.
* Assumption `ass:archimedean`: `IsArchimedeanPMI`, `isArchimedeanPMI_iff_trace_transpose`,
  `IsArchimedeanPMI.isArchimedeanMatrixQuadraticModule`, and
  `IsArchimedeanPMI.isCompact_pmiFeasibleSet`.
* Truncated relaxation `eq:truncation`: `polyMatrixHalfDegree`, `blockLocalizingMatrix`,
  `IsMomentRelaxationFeasible`, and `momentRelaxationVal`.
* Theorem `th:convergence` (Henrion–Lasserre 2006): `tendsto_momentRelaxationVal` and
  `eventually_mono_and_tendsto_momentRelaxationVal`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

namespace Papers.arxiv_2211_14066

/-! ### Polynomial matrix inequalities (`eq:polyproblem`, `eq:Gcon`) -/

section PolynomialMatrixInequality

/-- An `m × m` polynomial matrix in variables indexed by `σ` over `ℝ`. -/
abbrev PolyMatrix (σ : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) (MvPolynomial σ ℝ)

/-- Entrywise evaluation of a polynomial matrix `G` at a point `x : σ → ℝ`. -/
noncomputable def evalPolyMatrix {σ : Type*} {m : ℕ} (x : σ → ℝ) (G : PolyMatrix σ m) :
    Matrix (Fin m) (Fin m) ℝ :=
  G.map (MvPolynomial.eval x)

/-- Definitional formula for `evalPolyMatrix`. -/
theorem evalPolyMatrix_def {σ : Type*} {m : ℕ} (x : σ → ℝ) (G : PolyMatrix σ m) :
    evalPolyMatrix x G = G.map (MvPolynomial.eval x) := rfl

/-- Entrywise evaluation formula for `evalPolyMatrix`. -/
@[simp, grind =] theorem evalPolyMatrix_apply {σ : Type*} {m : ℕ} (x : σ → ℝ)
    (G : PolyMatrix σ m) (i j : Fin m) :
    evalPolyMatrix x G i j = MvPolynomial.eval x (G i j) := rfl

/-- Evaluating a symmetric polynomial matrix at `x` yields a symmetric real matrix. -/
theorem evalPolyMatrix_isSymm {σ : Type*} {m : ℕ} (x : σ → ℝ) {G : PolyMatrix σ m}
    (hG : G.IsSymm) : (evalPolyMatrix x G).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, evalPolyMatrix_apply]
  exact congrArg (MvPolynomial.eval x) (congrFun (congrFun hG i) j)

/-- Evaluating a symmetric polynomial matrix at `x` yields a real Hermitian matrix. -/
theorem evalPolyMatrix_isHermitian {σ : Type*} {m : ℕ} (x : σ → ℝ) {G : PolyMatrix σ m}
    (hG : G.IsSymm) : (evalPolyMatrix x G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (evalPolyMatrix_isSymm x hG)

private lemma map_eval_mul {σ : Type*} {m k n : ℕ} (x : σ → ℝ)
    (A : Matrix (Fin m) (Fin k) (MvPolynomial σ ℝ))
    (B : Matrix (Fin k) (Fin n) (MvPolynomial σ ℝ)) :
    (A * B).map (MvPolynomial.eval x) =
      A.map (MvPolynomial.eval x) * B.map (MvPolynomial.eval x) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_eval_transpose {σ : Type*} {m n : ℕ} (x : σ → ℝ)
    (A : Matrix (Fin m) (Fin n) (MvPolynomial σ ℝ)) :
    Aᵀ.map (MvPolynomial.eval x) = (A.map (MvPolynomial.eval x))ᵀ := by
  ext i j; rfl

/-- Evaluating the trace of a polynomial matrix commutes with `MvPolynomial.eval x`. -/
theorem eval_trace_polyMatrix {σ : Type*} {m : ℕ} (x : σ → ℝ) (G : PolyMatrix σ m) :
    MvPolynomial.eval x G.trace = (evalPolyMatrix x G).trace := by
  simp [Matrix.trace, map_sum]

/-- The polynomial matrix inequality feasible locus `{x : σ → ℝ | G(x) ⪰ 0}`. -/
def pmiFeasibleSet {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) : Set (σ → ℝ) :=
  {x | (evalPolyMatrix x G).PosSemidef}

/-- Definitional formula for `pmiFeasibleSet`. -/
theorem pmiFeasibleSet_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    pmiFeasibleSet G = {x | (evalPolyMatrix x G).PosSemidef} := rfl

/-- Membership characterization for `pmiFeasibleSet`. -/
@[simp, grind =] theorem mem_pmiFeasibleSet_iff {σ : Type*} {m : ℕ} {G : PolyMatrix σ m}
    {x : σ → ℝ} : x ∈ pmiFeasibleSet G ↔ (evalPolyMatrix x G).PosSemidef := Iff.rfl

/-- The infimal objective value `inf {f(x) | x ∈ pmiFeasibleSet G}` over the PMI feasible set. -/
noncomputable def pmiOptVal {σ : Type*} {m : ℕ} (f : MvPolynomial σ ℝ) (G : PolyMatrix σ m) : ℝ :=
  sInf ((fun x ↦ MvPolynomial.eval x f) '' pmiFeasibleSet G)

/-- Definitional formula for `pmiOptVal`. -/
theorem pmiOptVal_def {σ : Type*} {m : ℕ} (f : MvPolynomial σ ℝ) (G : PolyMatrix σ m) :
    pmiOptVal f G = sInf ((fun x ↦ MvPolynomial.eval x f) '' pmiFeasibleSet G) := rfl

/-- The scalar quadratic-form polynomial `x ↦ vᵀ G(x) v` associated to `G` and `v : Fin m → ℝ`. -/
noncomputable def pmiQuadForm {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) (v : Fin m → ℝ) :
    MvPolynomial σ ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, MvPolynomial.C (v i * v j) * G i j

/-- Definitional formula for `pmiQuadForm`. -/
theorem pmiQuadForm_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) (v : Fin m → ℝ) :
    pmiQuadForm G v = ∑ i : Fin m, ∑ j : Fin m, MvPolynomial.C (v i * v j) * G i j := rfl

/-- Evaluating `pmiQuadForm G v` at `x` yields the real quadratic form `vᵀ G(x) v`. -/
theorem eval_pmiQuadForm {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) (v : Fin m → ℝ) (x : σ → ℝ) :
    MvPolynomial.eval x (pmiQuadForm G v) = dotProduct v ((evalPolyMatrix x G).mulVec v) := by
  simp only [pmiQuadForm_def, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum,
    evalPolyMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For symmetric `G`, `x ∈ pmiFeasibleSet G` if and only if every scalar quadratic form
`pmiQuadForm G v` evaluates nonnegatively at `x`. -/
theorem mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg {σ : Type*} {m : ℕ}
    {G : PolyMatrix σ m} (hG : G.IsSymm) {x : σ → ℝ} :
    x ∈ pmiFeasibleSet G ↔ ∀ v : Fin m → ℝ, 0 ≤ MvPolynomial.eval x (pmiQuadForm G v) := by
  rw [mem_pmiFeasibleSet_iff]
  refine ⟨fun hPSD v ↦ ?_, fun hall ↦ ?_⟩
  · rw [eval_pmiQuadForm]; simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (evalPolyMatrix_isHermitian x hG)
      fun v ↦ ?_
    rw [star_trivial, ← eval_pmiQuadForm]; exact hall v

end PolynomialMatrixInequality

/-! ### Matrix sum-of-squares (`def:sos`) -/

section MatrixSOS

/-- A polynomial matrix `S : PolyMatrix σ m` is a *matrix sum of squares* if `S = H * Hᵀ` for some
`m × o` polynomial matrix `H`. -/
def IsMatrixSOS {σ : Type*} {m : ℕ} (S : PolyMatrix σ m) : Prop :=
  ∃ (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)), S = H * Hᵀ

/-- Definitional formula for `IsMatrixSOS`. -/
theorem isMatrixSOS_def {σ : Type*} {m : ℕ} (S : PolyMatrix σ m) :
    IsMatrixSOS S =
      (∃ (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)), S = H * Hᵀ) := rfl

/-- Characterization of `IsMatrixSOS`. -/
@[simp, grind =] theorem isMatrixSOS_iff {σ : Type*} {m : ℕ} {S : PolyMatrix σ m} :
    IsMatrixSOS S ↔ ∃ (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)), S = H * Hᵀ :=
  Iff.rfl

/-- Pointwise evaluation characterization of `IsMatrixSOS`: `S` is a matrix sum of squares if and
only if there exists an `m × o` polynomial matrix `H` such that `S(x) = H(x) H(x)ᵀ` for all
`x : σ → ℝ`. -/
theorem isMatrixSOS_iff_forall_eval {σ : Type*} {m : ℕ} (S : PolyMatrix σ m) :
    IsMatrixSOS S ↔
      ∃ (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)),
        ∀ x : σ → ℝ, evalPolyMatrix x S =
          H.map (MvPolynomial.eval x) * (H.map (MvPolynomial.eval x))ᵀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨o, H, rfl⟩
    exact ⟨o, H, fun x ↦ by rw [evalPolyMatrix_def, map_eval_mul, map_eval_transpose]⟩
  · rintro ⟨o, H, hall⟩
    refine ⟨o, H, ?_⟩
    refine Matrix.ext fun i j ↦ MvPolynomial.funext fun x ↦ ?_
    have h := congrFun (congrFun (hall x) i) j
    rwa [← map_eval_transpose, ← map_eval_mul, evalPolyMatrix_apply, Matrix.map_apply] at h

/-- Every matrix sum of squares is symmetric. -/
theorem IsMatrixSOS.isSymm {σ : Type*} {m : ℕ} {S : PolyMatrix σ m} (hS : IsMatrixSOS S) :
    S.IsSymm := by
  obtain ⟨_, H, rfl⟩ := hS; ext i j; simp [Matrix.mul_apply, mul_comm]

/-- For `1 × 1` polynomial matrices (`m = 1`), `IsMatrixSOS` reduces to scalar `IsSumSq`. -/
theorem isMatrixSOS_iff_isSumSq_one {σ : Type*} (S : PolyMatrix σ 1) :
    IsMatrixSOS S ↔ IsSumSq (S 0 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨o, H, rfl⟩
    have h00 : (H * Hᵀ) 0 0 = ∑ k : Fin o, H 0 k ^ 2 := by simp [Matrix.mul_apply, sq]
    rw [h00]; exact IsSumSq.sum_sq Finset.univ fun k ↦ H 0 k
  · intro hsq
    obtain ⟨_, o, h, -, heq⟩ :=
      Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hsq
    refine ⟨o, Matrix.of fun _ k ↦ h k, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, sq, heq]

/-- Every matrix sum of squares evaluates to a positive semidefinite real matrix at every `x`. -/
theorem IsMatrixSOS.eval_posSemidef {σ : Type*} {m : ℕ} {S : PolyMatrix σ m}
    (hS : IsMatrixSOS S) (x : σ → ℝ) : (evalPolyMatrix x S).PosSemidef := by
  obtain ⟨o, H, rfl⟩ := hS
  let Hx : Matrix (Fin m) (Fin o) ℝ := H.map (MvPolynomial.eval x)
  have hev : evalPolyMatrix x (H * Hᵀ) = Hx * Hxᵀ := by
    rw [evalPolyMatrix_def, map_eval_mul, map_eval_transpose]
  rw [hev]
  have hherm : (Hx * Hxᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.mul_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  rw [star_trivial]
  have hdot : dotProduct v ((Hx * Hxᵀ).mulVec v) = dotProduct (Hxᵀ.mulVec v) (Hxᵀ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  rw [hdot, dotProduct]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

/-- Trace expansion of `(H * Hᵀ * G).trace` for symmetric `G`. -/
theorem trace_mul_transpose_mul_eq_sum {σ : Type*} {m o : ℕ}
    (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)) {G : PolyMatrix σ m} (hG : G.IsSymm) :
    (H * Hᵀ * G).trace = ∑ k : Fin o, ∑ i : Fin m, ∑ j : Fin m, H i k * H j k * G i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← congrFun (congrFun hG i) j]; ring

/-- For a real matrix `V : Matrix (Fin m) (Fin o) ℝ`, the trace inner product with symmetric `G`
decomposes into the sum of scalar quadratic forms `pmiQuadForm G` over the columns of `V`. -/
theorem trace_mul_transpose_mul_C_eq_sum_pmiQuadForm {σ : Type*} {m o : ℕ}
    (V : Matrix (Fin m) (Fin o) ℝ) {G : PolyMatrix σ m} (hG : G.IsSymm) :
    ((V.map MvPolynomial.C) * (V.map MvPolynomial.C)ᵀ * G).trace =
      ∑ k : Fin o, pmiQuadForm G (fun i ↦ V i k) := by
  rw [trace_mul_transpose_mul_eq_sum _ hG]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pmiQuadForm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_mul]

end MatrixSOS

/-! ### Archimedean assumption (`ass:archimedean`) -/

section ArchimedeanPMI

/-- Archimedean algebraic compactness for a polynomial matrix `G`: there exist a sum-of-squares
polynomial `p₀` and a matrix sum of squares `R` such that the superlevel set
`{x | 0 ≤ eval x (p₀ + (R * G).trace)}` is compact. -/
def IsArchimedeanPMI {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) : Prop :=
  ∃ (p₀ : MvPolynomial σ ℝ) (R : PolyMatrix σ m),
    (∃ d₀, Optimization.SumOfSquares.IsBoundedDegreeSOS d₀ p₀) ∧
      IsMatrixSOS R ∧
      IsCompact {x : σ → ℝ | 0 ≤ MvPolynomial.eval x (p₀ + (R * G).trace)}

/-- Definitional formula for `IsArchimedeanPMI`. -/
theorem isArchimedeanPMI_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    IsArchimedeanPMI G =
      (∃ (p₀ : MvPolynomial σ ℝ) (R : PolyMatrix σ m),
        (∃ d₀, Optimization.SumOfSquares.IsBoundedDegreeSOS d₀ p₀) ∧
          IsMatrixSOS R ∧
          IsCompact {x : σ → ℝ | 0 ≤ MvPolynomial.eval x (p₀ + (R * G).trace)}) := rfl

/-- Characterization of `IsArchimedeanPMI`. -/
@[simp, grind =] theorem isArchimedeanPMI_iff {σ : Type*} {m : ℕ} {G : PolyMatrix σ m} :
    IsArchimedeanPMI G ↔
      ∃ (p₀ : MvPolynomial σ ℝ) (R : PolyMatrix σ m),
        (∃ d₀, Optimization.SumOfSquares.IsBoundedDegreeSOS d₀ p₀) ∧
          IsMatrixSOS R ∧
          IsCompact {x : σ → ℝ | 0 ≤ MvPolynomial.eval x (p₀ + (R * G).trace)} := Iff.rfl

private lemma trace_mul_transpose_eq_of_isSymm {σ : Type*} {m : ℕ} {R G : PolyMatrix σ m}
    (hR : R.IsSymm) : (R * Gᵀ).trace = (R * G).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : R i j = R j i := congrFun (congrFun hR j) i
  rw [hij]

/-- Equivalence of `IsArchimedeanPMI` with the `1 × 1` matrix sum-of-squares and Frobenius
trace inner product `Tr(R Gᵀ)` formulation. -/
theorem isArchimedeanPMI_iff_trace_transpose {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    IsArchimedeanPMI G ↔
      ∃ (p₀ : PolyMatrix σ 1) (R : PolyMatrix σ m),
        IsMatrixSOS p₀ ∧ IsMatrixSOS R ∧
          IsCompact {x : σ → ℝ | 0 ≤ MvPolynomial.eval x (p₀ 0 0 + (R * Gᵀ).trace)} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, R, ⟨d₀, hp₀⟩, hR, hcomp⟩
    let P₀ : PolyMatrix σ 1 := Matrix.of fun _ _ ↦ p₀
    have hP₀ : IsMatrixSOS P₀ := (isMatrixSOS_iff_isSumSq_one P₀).mpr hp₀.isSumSq
    refine ⟨P₀, R, hP₀, hR, ?_⟩
    rwa [trace_mul_transpose_eq_of_isSymm hR.isSymm]
  · rintro ⟨P₀, R, hP₀, hR, hcomp⟩
    have hp₀ := Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp
      ((isMatrixSOS_iff_isSumSq_one P₀).mp hP₀)
    refine ⟨P₀ 0 0, R, hp₀, hR, ?_⟩
    rwa [trace_mul_transpose_eq_of_isSymm hR.isSymm] at hcomp

/-- The scalar quadratic module generated by `{pmiQuadForm G v | v : Fin m → ℝ}`. -/
noncomputable def pmiQuadraticModule {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    AddSubmonoid (MvPolynomial σ ℝ) :=
  AddSubmonoid.quadraticModuleClosure (Set.range (pmiQuadForm G))

/-- Definitional formula for `pmiQuadraticModule`. -/
theorem pmiQuadraticModule_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    pmiQuadraticModule G = AddSubmonoid.quadraticModuleClosure (Set.range (pmiQuadForm G)) := rfl

/-- The basic closed semialgebraic locus of `pmiQuadraticModule G` coincides with
`pmiFeasibleSet G` whenever `G` is symmetric. -/
theorem basicClosedSet_pmiQuadraticModule {σ : Type*} {m : ℕ} {G : PolyMatrix σ m}
    (hG : G.IsSymm) :
    MvPolynomial.basicClosedSet (pmiQuadraticModule G : Set (MvPolynomial σ ℝ)) =
      pmiFeasibleSet G := by
  rw [pmiQuadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure]
  ext x
  rw [MvPolynomial.mem_basicClosedSet_iff,
    mem_pmiFeasibleSet_iff_forall_eval_pmiQuadForm_nonneg hG]
  exact ⟨fun hall v ↦ hall _ ⟨v, rfl⟩, by rintro hall _ ⟨v, rfl⟩; exact hall v⟩

/-- The matrix quadratic module `{s₀ + (H * Hᵀ * G).trace | IsSumSq s₀}` generated by `G`. -/
noncomputable def pmiMatrixQuadraticModule {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    AddSubmonoid (MvPolynomial σ ℝ) where
  carrier := {p | ∃ (s₀ : MvPolynomial σ ℝ) (o : ℕ)
    (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)), IsSumSq s₀ ∧ p = s₀ + (H * Hᵀ * G).trace}
  zero_mem' := ⟨0, 0, 0, .zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s₁, o₁, H₁, hs₁, rfl⟩ ⟨s₂, o₂, H₂, hs₂, rfl⟩
    let H : Matrix (Fin m) (Fin (o₁ + o₂)) (MvPolynomial σ ℝ) :=
      Matrix.of fun i k ↦ Fin.addCases (H₁ i) (H₂ i) k
    have htr : ((H₁ * H₁ᵀ * G).trace + (H₂ * H₂ᵀ * G).trace) = (H * Hᵀ * G).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_add, H, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
      simp only [add_mul, Finset.sum_add_distrib]
    exact ⟨s₁ + s₂, o₁ + o₂, H, hs₁.add hs₂, by rw [← htr]; ring⟩

/-- Definitional carrier formula for `pmiMatrixQuadraticModule`. -/
theorem pmiMatrixQuadraticModule_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    (pmiMatrixQuadraticModule G : Set (MvPolynomial σ ℝ)) =
      {p | ∃ (s₀ : MvPolynomial σ ℝ) (o : ℕ)
        (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)),
        IsSumSq s₀ ∧ p = s₀ + (H * Hᵀ * G).trace} := rfl

/-- Membership characterization for `pmiMatrixQuadraticModule`. -/
@[simp, grind =] theorem mem_pmiMatrixQuadraticModule_iff {σ : Type*} {m : ℕ}
    {G : PolyMatrix σ m} {p : MvPolynomial σ ℝ} :
    p ∈ pmiMatrixQuadraticModule G ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)),
        IsSumSq s₀ ∧ p = s₀ + (H * Hᵀ * G).trace := Iff.rfl

/-- `pmiMatrixQuadraticModule G` is a quadratic module on `MvPolynomial σ ℝ`. -/
theorem isQuadraticModule_pmiMatrixQuadraticModule {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    (pmiMatrixQuadraticModule G).IsQuadraticModule := by
  refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨⟨1, 0, 0, .one, by simp⟩, fun a _ hp ↦ ?_⟩
  obtain ⟨s₀, o, H, hs₀, rfl⟩ := mem_pmiMatrixQuadraticModule_iff.mp hp
  refine ⟨a ^ 2 * s₀, o, a • H, (IsSquare.sq a).isSumSq.mul hs₀, ?_⟩
  have htr : a ^ 2 * (H * Hᵀ * G).trace = ((a • H) * (a • H)ᵀ * G).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [mul_add, htr]

/-- Every element of `pmiQuadraticModule G` belongs to `pmiMatrixQuadraticModule G` when `G` is
symmetric. -/
theorem pmiQuadraticModule_le_pmiMatrixQuadraticModule {σ : Type*} {m : ℕ} {G : PolyMatrix σ m}
    (hG : G.IsSymm) : pmiQuadraticModule G ≤ pmiMatrixQuadraticModule G := by
  rw [pmiQuadraticModule_def,
    AddSubmonoid.quadraticModuleClosure_le_iff (isQuadraticModule_pmiMatrixQuadraticModule G)]
  rintro _ ⟨v, rfl⟩
  let V : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  refine ⟨0, 1, V.map MvPolynomial.C, .zero, ?_⟩
  rw [zero_add, trace_mul_transpose_mul_C_eq_sum_pmiQuadForm V hG]; simp [V]

/-- For symmetric `G`, `MvPolynomial.basicClosedSet (pmiMatrixQuadraticModule G)` equals
`pmiFeasibleSet G`. -/
theorem basicClosedSet_pmiMatrixQuadraticModule {σ : Type*} {m : ℕ} {G : PolyMatrix σ m}
    (hG : G.IsSymm) :
    MvPolynomial.basicClosedSet (pmiMatrixQuadraticModule G : Set (MvPolynomial σ ℝ)) =
      pmiFeasibleSet G := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← basicClosedSet_pmiQuadraticModule hG]
    exact MvPolynomial.basicClosedSet_anti (pmiQuadraticModule_le_pmiMatrixQuadraticModule hG)
  · intro x hx
    rw [MvPolynomial.mem_basicClosedSet_iff]
    intro p hp
    obtain ⟨s₀, o, H, hs₀, rfl⟩ := mem_pmiMatrixQuadraticModule_iff.mp hp
    rw [map_add, eval_trace_polyMatrix, evalPolyMatrix_def, map_eval_mul]
    have hs₀_nn : 0 ≤ MvPolynomial.eval x s₀ := MvPolynomial.isSumSq_eval_nonneg hs₀ x
    have hH_psd : ((H * Hᵀ).map (MvPolynomial.eval x)).PosSemidef :=
      IsMatrixSOS.eval_posSemidef ⟨o, H, rfl⟩ x
    have htr_nn : 0 ≤ ((H * Hᵀ).map (MvPolynomial.eval x) * G.map (MvPolynomial.eval x)).trace :=
      hH_psd.trace_mul_nonneg (mem_pmiFeasibleSet_iff.mp hx)
    linarith

private lemma preorderingClosure_singleton_le_of_isQuadraticModule {σ : Type*}
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule)
    {u : MvPolynomial σ ℝ} (hu : u ∈ M) :
    (Subsemiring.preorderingClosure {u}).toAddSubmonoid ≤ M := by
  let S₁ : Subsemiring (MvPolynomial σ ℝ) :=
    { carrier := {p | ∃ s₀ s₁ : MvPolynomial σ ℝ, IsSumSq s₀ ∧ IsSumSq s₁ ∧ p = s₀ + s₁ * u}
      zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
      add_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
        ⟨a₀ + b₀, a₁ + b₁, ha₀.add hb₀, ha₁.add hb₁, by rw [hp, hq]; ring⟩
      one_mem' := ⟨1, 0, .one, .zero, by simp⟩
      mul_mem' := fun {p q} ⟨a₀, a₁, ha₀, ha₁, hp⟩ ⟨b₀, b₁, hb₀, hb₁, hq⟩ ↦
        ⟨a₀ * b₀ + a₁ * b₁ * u ^ 2, a₀ * b₁ + a₁ * b₀,
          (ha₀.mul hb₀).add ((ha₁.mul hb₁).mul (IsSquare.sq u).isSumSq),
          (ha₀.mul hb₁).add (ha₁.mul hb₀), by rw [hp, hq]; ring⟩ }
  have hS₁ : Subsemiring.preorderingClosure {u} ≤ S₁ :=
    Subsemiring.preorderingClosure_le_iff.mpr
      ⟨fun s hs ↦ ⟨s, 0, Subsemiring.mem_sumSq.mp hs, .zero, by simp⟩,
        fun g hg ↦ ⟨0, 1, .zero, .one, by rw [Set.mem_singleton_iff.mp hg]; ring⟩⟩
  intro p hp
  obtain ⟨s₀, s₁, hs₀, hs₁, rfl⟩ := hS₁ hp
  exact M.add_mem (hM.mem_of_isSumSq hs₀) (hM.isSumSq_mul_mem hs₁ hu)

/-- Under `IsArchimedeanPMI G` on finitely many variables (`[Finite σ]`), the matrix quadratic
module `pmiMatrixQuadraticModule G` is Archimedean. -/
theorem IsArchimedeanPMI.isArchimedeanMatrixQuadraticModule {σ : Type*} [Finite σ] {m : ℕ}
    {G : PolyMatrix σ m} (harch : IsArchimedeanPMI G) :
    (pmiMatrixQuadraticModule G).IsArchimedeanQuadraticModule := by
  cases nonempty_fintype σ
  obtain ⟨p₀, R, ⟨d₀, hp₀⟩, ⟨o, H, rfl⟩, hcomp⟩ := isArchimedeanPMI_iff.mp harch
  let u : MvPolynomial σ ℝ := p₀ + (H * Hᵀ * G).trace
  have hu_mem : u ∈ pmiMatrixQuadraticModule G := ⟨p₀, o, H, hp₀.isSumSq, rfl⟩
  have hbasic : MvPolynomial.basicClosedSet ({u} : Set (MvPolynomial σ ℝ)) =
      {x : σ → ℝ | 0 ≤ MvPolynomial.eval x u} := by
    ext x; simp [MvPolynomial.mem_basicClosedSet_iff]
  have hpre_arch :
      (Subsemiring.preorderingClosure
        ({u} : Set (MvPolynomial σ ℝ))).toAddSubmonoid.IsArchimedeanQuadraticModule :=
    (MvPolynomial.isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure
      (Set.finite_singleton u)).mp (hbasic ▸ hcomp)
  obtain ⟨-, N, hN⟩ := AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mp hpre_arch
  have hqm := isQuadraticModule_pmiMatrixQuadraticModule G
  exact AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
    ⟨hqm, N, preorderingClosure_singleton_le_of_isQuadraticModule hqm hu_mem hN⟩

/-- Under `IsArchimedeanPMI G` and symmetry of `G`, the PMI feasible locus `pmiFeasibleSet G` is
compact. -/
theorem IsArchimedeanPMI.isCompact_pmiFeasibleSet {σ : Type*} {m : ℕ} {G : PolyMatrix σ m}
    (hG : G.IsSymm) (harch : IsArchimedeanPMI G) : IsCompact (pmiFeasibleSet G) := by
  obtain ⟨p₀, R, ⟨d₀, hp₀⟩, hR, hcomp⟩ := isArchimedeanPMI_iff.mp harch
  have hclosed : IsClosed (pmiFeasibleSet G) := by
    rw [← basicClosedSet_pmiQuadraticModule hG]; exact MvPolynomial.isClosed_basicClosedSet _
  refine IsCompact.of_isClosed_subset hcomp hclosed fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, map_add, eval_trace_polyMatrix, evalPolyMatrix_def, map_eval_mul]
  have htr : 0 ≤ (R.map (MvPolynomial.eval x) * G.map (MvPolynomial.eval x)).trace :=
    (hR.eval_posSemidef x).trace_mul_nonneg (mem_pmiFeasibleSet_iff.mp hx)
  linarith [hp₀.eval_nonneg x]

end ArchimedeanPMI

/-! ### Truncated moment–SOS hierarchy (`eq:truncation`) and convergence (`th:convergence`) -/

section MomentHierarchy

/-- The half-degree ceiling `⌈deg(G) / 2⌉` of a polynomial matrix `G`. -/
noncomputable def polyMatrixHalfDegree {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin m ↦ Optimization.SumOfSquares.polyHalfDegree (G p.1 p.2)

/-- Definitional formula for `polyMatrixHalfDegree`. -/
theorem polyMatrixHalfDegree_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) :
    polyMatrixHalfDegree G =
      Finset.univ.sup fun p : Fin m × Fin m ↦
        Optimization.SumOfSquares.polyHalfDegree (G p.1 p.2) := rfl

/-- Every entry `G i j` has half-degree at most `polyMatrixHalfDegree G`. -/
theorem polyHalfDegree_entry_le_polyMatrixHalfDegree {σ : Type*} {m : ℕ} (G : PolyMatrix σ m)
    (i j : Fin m) :
    Optimization.SumOfSquares.polyHalfDegree (G i j) ≤ polyMatrixHalfDegree G :=
  Finset.le_sup (f := fun p : Fin m × Fin m ↦ Optimization.SumOfSquares.polyHalfDegree (G p.1 p.2))
    (Finset.mem_univ (i, j))

/-- Every entry `G i j` has total degree at most `2 * polyMatrixHalfDegree G`. -/
theorem totalDegree_entry_le_two_mul_polyMatrixHalfDegree {σ : Type*} {m : ℕ}
    (G : PolyMatrix σ m) (i j : Fin m) :
    (G i j).totalDegree ≤ 2 * polyMatrixHalfDegree G :=
  (Optimization.SumOfSquares.totalDegree_le_two_mul_polyHalfDegree (G i j)).trans
    (Nat.mul_le_mul_left 2 (polyHalfDegree_entry_le_polyMatrixHalfDegree G i j))

/-- The order-`d` block localizing matrix `M_d(G L)`, indexed by pairs
`(i, α) : Fin m × BoundedDegreeIndex σ d` with entry `L (G i j * X^(α + β))`. -/
noncomputable def blockLocalizingMatrix {σ : Type*} {m : ℕ} (d : ℕ) (G : PolyMatrix σ m)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix (Fin m × Optimization.SumOfSquares.BoundedDegreeIndex σ d)
      (Fin m × Optimization.SumOfSquares.BoundedDegreeIndex σ d) ℝ :=
  Matrix.of fun p q ↦ L (G p.1 q.1 * monomial (p.2.1 + q.2.1) 1)

/-- Definitional formula for `blockLocalizingMatrix`. -/
theorem blockLocalizingMatrix_def {σ : Type*} {m : ℕ} (d : ℕ) (G : PolyMatrix σ m)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    blockLocalizingMatrix d G L =
      Matrix.of fun p q ↦ L (G p.1 q.1 * monomial (p.2.1 + q.2.1) 1) := rfl

/-- Entrywise formula for `blockLocalizingMatrix`. -/
@[simp, grind =] theorem blockLocalizingMatrix_apply {σ : Type*} {m : ℕ} (d : ℕ)
    (G : PolyMatrix σ m) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p q : Fin m × Optimization.SumOfSquares.BoundedDegreeIndex σ d) :
    blockLocalizingMatrix d G L p q = L (G p.1 q.1 * monomial (p.2.1 + q.2.1) 1) := rfl

/-- Whenever `G` is symmetric, `blockLocalizingMatrix d G L` is symmetric. -/
theorem blockLocalizingMatrix_isSymm {σ : Type*} {m : ℕ} (d : ℕ) {G : PolyMatrix σ m}
    (hG : G.IsSymm) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (blockLocalizingMatrix d G L).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, blockLocalizingMatrix_apply, add_comm q.2.1 p.2.1]
  exact congrArg L (congrArg (fun g ↦ g * monomial (p.2.1 + q.2.1) 1)
    (congrFun (congrFun hG p.1) q.1))

/-- Whenever `G` is symmetric, `blockLocalizingMatrix d G L` is Hermitian. -/
theorem blockLocalizingMatrix_isHermitian {σ : Type*} {m : ℕ} (d : ℕ) {G : PolyMatrix σ m}
    (hG : G.IsSymm) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (blockLocalizingMatrix d G L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (blockLocalizingMatrix_isSymm d hG L)

/-- Quadratic form identity for `blockLocalizingMatrix d G L`. -/
theorem dotProduct_blockLocalizingMatrix_mulVec {σ : Type*} [Fintype σ] {m d : ℕ}
    (G : PolyMatrix σ m) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (c : Fin m × Optimization.SumOfSquares.BoundedDegreeIndex σ d → ℝ) :
    dotProduct c ((blockLocalizingMatrix d G L).mulVec c) =
      L (∑ i : Fin m, ∑ j : Fin m,
        (∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          C (c (i, α)) * monomial α.1 1) *
        (∑ β : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          C (c (j, β)) * monomial β.1 1) * G i j) := by
  simp only [dotProduct, Matrix.mulVec, blockLocalizingMatrix_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hpoly (γ δ : Optimization.SumOfSquares.BoundedDegreeIndex σ d) :
      C (c (i, γ)) * monomial γ.1 (1 : ℝ) * (C (c (j, δ)) * monomial δ.1 1) * G i j =
      (c (i, γ) * c (j, δ)) • (G i j * monomial (γ.1 + δ.1) 1) := by
    rw [smul_eq_C_mul, map_mul,
      show monomial (γ.1 + δ.1) (1 : ℝ) = monomial γ.1 1 * monomial δ.1 1 by
        rw [monomial_mul_monomial, one_mul]]
    ring
  rw [hpoly β α, map_smul, smul_eq_mul]; ring

private lemma eq_sum_boundedDegreeIndex {σ : Type*} [Fintype σ] {d : ℕ} {h : MvPolynomial σ ℝ}
    (hh : h.totalDegree ≤ d) :
    h = ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
      C (h.coeff α.1) * monomial α.1 1 := by
  classical
  let emb : Optimization.SumOfSquares.BoundedDegreeIndex σ d ↪ σ →₀ ℕ :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : h.support ⊆ Finset.univ.map emb := fun s hs ↦
    Finset.mem_map.mpr ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hh⟩, Finset.mem_univ _, rfl⟩
  calc h = ∑ s ∈ h.support, monomial s (h.coeff s) := h.as_sum
    _ = ∑ s ∈ Finset.univ.map emb, monomial s (h.coeff s) :=
          Finset.sum_subset hsub fun s _ hs ↦ by
            rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          C (h.coeff α.1) * monomial α.1 1 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun α _ ↦ by rw [C_mul_monomial, mul_one]; rfl

private lemma totalDegree_sum_boundedDegreeIndex {σ : Type*} [Fintype σ] {d : ℕ}
    (c : Optimization.SumOfSquares.BoundedDegreeIndex σ d → ℝ) :
    (∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
      C (c α) * monomial α.1 (1 : ℝ)).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans <| Finset.sup_le fun α _ ↦
    (totalDegree_mul _ _).trans <| by
      rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le α.1 1).trans α.2

/-- **Block Localizing-Matrix Positivity Characterization**: for symmetric `G` and `[Finite σ]`,
`(blockLocalizingMatrix d G L).PosSemidef` holds if and only if `0 ≤ L ((H * Hᵀ * G).trace)` for
every polynomial matrix `H` of entrywise total degree at most `d`. -/
theorem posSemidef_blockLocalizingMatrix_iff {σ : Type*} [Finite σ] {m d : ℕ}
    {G : PolyMatrix σ m} (hG : G.IsSymm) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (blockLocalizingMatrix d G L).PosSemidef ↔
      ∀ (o : ℕ) (H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)),
        (∀ i k, (H i k).totalDegree ≤ d) → 0 ≤ L ((H * Hᵀ * G).trace) := by
  cases nonempty_fintype σ
  refine ⟨fun hPSD o H hH ↦ ?_, fun hall ↦ ?_⟩
  · rw [trace_mul_transpose_mul_eq_sum H hG, map_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    let c : Fin m × Optimization.SumOfSquares.BoundedDegreeIndex σ d → ℝ :=
      fun p ↦ (H p.1 k).coeff p.2.1
    have hdot : L (∑ i : Fin m, ∑ j : Fin m, H i k * H j k * G i j) =
        dotProduct c ((blockLocalizingMatrix d G L).mulVec c) := by
      rw [dotProduct_blockLocalizingMatrix_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← eq_sum_boundedDegreeIndex (hH i k), ← eq_sum_boundedDegreeIndex (hH j k)]
    rw [hdot]
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg c
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (blockLocalizingMatrix_isHermitian d hG L) fun c ↦ ?_
    rw [star_trivial, dotProduct_blockLocalizingMatrix_mulVec]
    let H : Matrix (Fin m) (Fin 1) (MvPolynomial σ ℝ) :=
      Matrix.of fun i _ ↦ ∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
        C (c (i, α)) * monomial α.1 1
    have hH : ∀ i k, (H i k).totalDegree ≤ d := fun i _ ↦
      totalDegree_sum_boundedDegreeIndex (fun α ↦ c (i, α))
    have htr : (H * Hᵀ * G).trace = ∑ i : Fin m, ∑ j : Fin m,
        (∑ α : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          C (c (i, α)) * monomial α.1 1) *
        (∑ β : Optimization.SumOfSquares.BoundedDegreeIndex σ d,
          C (c (j, β)) * monomial β.1 1) * G i j := by
      rw [trace_mul_transpose_mul_eq_sum H hG]; simp [H]
    exact htr ▸ hall 1 H hH

/-- Positive semidefiniteness of `blockLocalizingMatrix d G L` implies positive semidefiniteness
of every scalar localizing matrix `localizingMatrix d (pmiQuadForm G v) L`. -/
theorem posSemidef_localizingMatrix_pmiQuadForm_of_blockLocalizingMatrix {σ : Type*} [Finite σ]
    {m d : ℕ} {G : PolyMatrix σ m} (hG : G.IsSymm) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hPSD : (blockLocalizingMatrix d G L).PosSemidef) (v : Fin m → ℝ) :
    (Optimization.SumOfSquares.localizingMatrix d (pmiQuadForm G v) L).PosSemidef := by
  rw [Optimization.SumOfSquares.posSemidef_localizingMatrix_iff]
  intro p hp
  obtain ⟨o, h, hdeg, rfl⟩ := Optimization.SumOfSquares.isBoundedDegreeSOS_iff.mp hp
  let H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ) := Matrix.of fun i k ↦ C (v i) * h k
  have hH : ∀ i k, (H i k).totalDegree ≤ d := fun i k ↦
    (totalDegree_mul _ _).trans <| by rw [totalDegree_C, zero_add]; exact hdeg k
  have hmul : pmiQuadForm G v * ∑ k : Fin o, h k ^ 2 = (H * Hᵀ * G).trace := by
    rw [trace_mul_transpose_mul_eq_sum H hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pmiQuadForm_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [H, Matrix.of_apply, map_mul, sq]; ring
  exact hmul ▸ (posSemidef_blockLocalizingMatrix_iff hG).mp hPSD o H hH

/-- For any feasible point `x ∈ pmiFeasibleSet G`, the block localizing matrix of
`(MvPolynomial.aeval x).toLinearMap` is positive semidefinite. -/
theorem posSemidef_blockLocalizingMatrix_eval {σ : Type*} [Finite σ] {m : ℕ} (d : ℕ)
    {G : PolyMatrix σ m} (hG : G.IsSymm) {x : σ → ℝ} (hx : x ∈ pmiFeasibleSet G) :
    (blockLocalizingMatrix d G (MvPolynomial.aeval x).toLinearMap).PosSemidef := by
  rw [posSemidef_blockLocalizingMatrix_iff hG]
  intro o H _
  simp only [AlgHom.toLinearMap_apply, aeval_eq_eval]
  have hev : MvPolynomial.eval x ((H * Hᵀ * G).trace) =
      (evalPolyMatrix x (H * Hᵀ) * evalPolyMatrix x G).trace := by
    rw [eval_trace_polyMatrix, evalPolyMatrix_def, evalPolyMatrix_def, evalPolyMatrix_def,
      map_eval_mul]
  rw [hev]
  exact (IsMatrixSOS.eval_posSemidef ⟨o, H, rfl⟩ x).trace_mul_nonneg (mem_pmiFeasibleSet_iff.mp hx)

/-- Feasibility predicate for a linear functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` in the order-`r`
truncated moment–SOS semidefinite relaxation of a polynomial matrix inequality. -/
def IsMomentRelaxationFeasible {σ : Type*} {m : ℕ} (G : PolyMatrix σ m) (r : ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  polyMatrixHalfDegree G ≤ r ∧ L 1 = 1 ∧
    (Optimization.SumOfSquares.momentMatrix r L).PosSemidef ∧
    (blockLocalizingMatrix (r - polyMatrixHalfDegree G) G L).PosSemidef

/-- Definitional formula for `IsMomentRelaxationFeasible`. -/
theorem isMomentRelaxationFeasible_def {σ : Type*} {m : ℕ} (G : PolyMatrix σ m)
    (r : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsMomentRelaxationFeasible G r L =
      (polyMatrixHalfDegree G ≤ r ∧ L 1 = 1 ∧
        (Optimization.SumOfSquares.momentMatrix r L).PosSemidef ∧
        (blockLocalizingMatrix (r - polyMatrixHalfDegree G) G L).PosSemidef) := rfl

/-- Characterization of `IsMomentRelaxationFeasible`. -/
@[simp, grind =] theorem isMomentRelaxationFeasible_iff {σ : Type*} {m : ℕ}
    {G : PolyMatrix σ m} {r : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsMomentRelaxationFeasible G r L ↔
      polyMatrixHalfDegree G ≤ r ∧ L 1 = 1 ∧
        (Optimization.SumOfSquares.momentMatrix r L).PosSemidef ∧
        (blockLocalizingMatrix (r - polyMatrixHalfDegree G) G L).PosSemidef := Iff.rfl

/-- Every feasible moment relaxation functional yields positive semidefinite scalar localizing
matrices `localizingMatrix (r - polyMatrixHalfDegree G) (pmiQuadForm G v) L` for all `v`. -/
theorem IsMomentRelaxationFeasible.posSemidef_localizingMatrix {σ : Type*} [Finite σ] {m r : ℕ}
    {G : PolyMatrix σ m} (hG : G.IsSymm) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : IsMomentRelaxationFeasible G r L) (v : Fin m → ℝ) :
    (Optimization.SumOfSquares.localizingMatrix (r - polyMatrixHalfDegree G)
      (pmiQuadForm G v) L).PosSemidef :=
  posSemidef_localizingMatrix_pmiQuadForm_of_blockLocalizingMatrix hG hL.2.2.2 v

/-- Optimal objective value `inf {L f | IsMomentRelaxationFeasible G r L}` of the order-`r`
truncated moment relaxation. -/
noncomputable def momentRelaxationVal {σ : Type*} {m : ℕ} (f : MvPolynomial σ ℝ)
    (G : PolyMatrix σ m) (r : ℕ) : ℝ :=
  sInf ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L})

/-- Definitional formula for `momentRelaxationVal`. -/
theorem momentRelaxationVal_def {σ : Type*} {m : ℕ} (f : MvPolynomial σ ℝ)
    (G : PolyMatrix σ m) (r : ℕ) :
    momentRelaxationVal f G r =
      sInf ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L}) := rfl

/-! ### Moment positivity and Cauchy–Schwarz inequalities -/

/-- A PSD truncated moment matrix implies `0 ≤ L p` for every bounded-degree SOS polynomial `p`
of half-degree at most `r`. -/
theorem moment_nonneg_of_isBoundedDegreeSOS {σ : Type*} [Finite σ] {r : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (Optimization.SumOfSquares.momentMatrix r L).PosSemidef)
    {p : MvPolynomial σ ℝ} (hp : Optimization.SumOfSquares.IsBoundedDegreeSOS r p) : 0 ≤ L p :=
  (Optimization.SumOfSquares.posSemidef_momentMatrix_iff.mp hM) p hp

/-- **Cauchy–Schwarz / Jensen Moment Inequality**: for `L 1 = 1` and
`(momentMatrix r L).PosSemidef`, `(L p) ^ 2 ≤ L (p ^ 2)` whenever `p.totalDegree ≤ r`. -/
theorem moment_sq_le {σ : Type*} [Finite σ] {r : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (h1 : L 1 = 1) (hM : (Optimization.SumOfSquares.momentMatrix r L).PosSemidef)
    {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ r) : (L p) ^ 2 ≤ L (p ^ 2) := by
  let q : MvPolynomial σ ℝ := p - C (L p)
  have hq_deg : q.totalDegree ≤ r := by
    dsimp [q]; rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    rw [← map_neg, totalDegree_C]; exact Nat.zero_le r
  have hnonneg : 0 ≤ L (q ^ 2) :=
    moment_nonneg_of_isBoundedDegreeSOS hM (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hq_deg)
  have hexp : q ^ 2 = p ^ 2 - (2 * L p) • p + (L p ^ 2) • 1 := by
    dsimp [q]; rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_pow, map_ofNat]; ring
  rw [hexp, map_add, map_sub, map_smul, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one] at hnonneg
  linarith

/-- A PSD localizing matrix `localizingMatrix d g L` implies `0 ≤ L (g * p)` for every
bounded-degree SOS polynomial `p` of half-degree at most `d`. -/
theorem moment_localizing_nonneg {σ : Type*} [Finite σ] {d : ℕ} {g : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : (Optimization.SumOfSquares.localizingMatrix d g L).PosSemidef)
    {p : MvPolynomial σ ℝ} (hp : Optimization.SumOfSquares.IsBoundedDegreeSOS d p) :
    0 ≤ L (g * p) :=
  (Optimization.SumOfSquares.posSemidef_localizingMatrix_iff.mp hL) p hp

/-- In particular, a PSD localizing matrix `localizingMatrix d g L` implies `0 ≤ L g`. -/
theorem moment_localizing_self_nonneg {σ : Type*} [Finite σ] {d : ℕ} {g : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : (Optimization.SumOfSquares.localizingMatrix d g L).PosSemidef) : 0 ≤ L g := by
  simpa only [mul_one] using
    moment_localizing_nonneg hL (Optimization.SumOfSquares.isBoundedDegreeSOS_one d)

/-! ### Hierarchy monotonicity, weak duality, and Henrion–Lasserre convergence (`th:convergence`) -/

/-- Point evaluation `(MvPolynomial.aeval x).toLinearMap` at any `x ∈ pmiFeasibleSet G` is
feasible for every relaxation order `r ≥ polyMatrixHalfDegree G`. -/
theorem isMomentRelaxationFeasible_eval {σ : Type*} [Finite σ] {m r : ℕ} {G : PolyMatrix σ m}
    (hG : G.IsSymm) (hr : polyMatrixHalfDegree G ≤ r) {x : σ → ℝ} (hx : x ∈ pmiFeasibleSet G) :
    IsMomentRelaxationFeasible G r (MvPolynomial.aeval x).toLinearMap :=
  ⟨hr, by simp, Optimization.SumOfSquares.posSemidef_momentMatrix_eval r x,
    posSemidef_blockLocalizingMatrix_eval (r - polyMatrixHalfDegree G) hG hx⟩

private theorem isMomentRelaxationFeasible_of_le {σ : Type*} [Finite σ] {m r₁ r₂ : ℕ}
    {G : PolyMatrix σ m} (hG : G.IsSymm) (hr₁ : polyMatrixHalfDegree G ≤ r₁) (h12 : r₁ ≤ r₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : IsMomentRelaxationFeasible G r₂ L) :
    IsMomentRelaxationFeasible G r₁ L := by
  obtain ⟨-, h1, hM2, hB2⟩ := isMomentRelaxationFeasible_iff.mp hL
  refine ⟨hr₁, h1, ?_, ?_⟩
  · rw [Optimization.SumOfSquares.posSemidef_momentMatrix_iff] at hM2 ⊢
    exact fun p hp ↦ hM2 p (hp.mono h12)
  · rw [posSemidef_blockLocalizingMatrix_iff hG] at hB2 ⊢
    exact fun o H hH ↦ hB2 o H fun i k ↦ (hH i k).trans (by omega)

/-- Monotonicity of the truncated moment–SOS relaxation bounds `f^{(r₁)} ≤ f^{(r₂)}` whenever
`r₁ ≤ r₂`, the `r₂`-relaxation is feasible, and the `r₁`-relaxation objective is bounded below. -/
theorem momentRelaxationVal_mono {σ : Type*} [Finite σ] {m r₁ r₂ : ℕ} (f : MvPolynomial σ ℝ)
    {G : PolyMatrix σ m} (hG : G.IsSymm) (hr₁ : polyMatrixHalfDegree G ≤ r₁) (h12 : r₁ ≤ r₂)
    (hne₂ : {L | IsMomentRelaxationFeasible G r₂ L}.Nonempty)
    (hbdd₁ : BddBelow ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r₁ L})) :
    momentRelaxationVal f G r₁ ≤ momentRelaxationVal f G r₂ := by
  rw [momentRelaxationVal_def, momentRelaxationVal_def]
  exact csInf_le_csInf hbdd₁ (hne₂.image _)
    (Set.image_mono fun _ hL ↦ isMomentRelaxationFeasible_of_le hG hr₁ h12 hL)

/-- Weak duality: for `r ≥ polyMatrixHalfDegree G` and nonempty `pmiFeasibleSet G`, the order-`r`
moment relaxation lower-bounds the true PMI optimal value `pmiOptVal f G` whenever the relaxation
objective is bounded below. -/
theorem momentRelaxationVal_le_pmiOptVal {σ : Type*} [Finite σ] {m r : ℕ} (f : MvPolynomial σ ℝ)
    {G : PolyMatrix σ m} (hG : G.IsSymm) (hr : polyMatrixHalfDegree G ≤ r)
    (hne : (pmiFeasibleSet G).Nonempty)
    (hbdd : BddBelow ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L})) :
    momentRelaxationVal f G r ≤ pmiOptVal f G := by
  rw [momentRelaxationVal_def, pmiOptVal_def]
  refine csInf_le_csInf hbdd (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(MvPolynomial.aeval x).toLinearMap, isMomentRelaxationFeasible_eval hG hr hx, rfl⟩

private lemma bddBelow_and_le_momentRelaxationVal_of_rep {σ : Type*} [Finite σ] {m r : ℕ}
    {f s₀ : MvPolynomial σ ℝ} {G : PolyMatrix σ m} (hG : G.IsSymm) {M : ℝ} {o : ℕ}
    {H : Matrix (Fin m) (Fin o) (MvPolynomial σ ℝ)}
    (hrep : f - C M = s₀ + (H * Hᵀ * G).trace)
    (hs₀ : Optimization.SumOfSquares.IsBoundedDegreeSOS r s₀)
    (hH : ∀ i k, (H i k).totalDegree ≤ r - polyMatrixHalfDegree G)
    (hne : {L | IsMomentRelaxationFeasible G r L}.Nonempty) :
    BddBelow ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L}) ∧
      M ≤ momentRelaxationVal f G r := by
  have hlb : ∀ L ∈ {L | IsMomentRelaxationFeasible G r L}, M ≤ L f := fun L hL ↦ by
    have hs₀_nn : 0 ≤ L s₀ := moment_nonneg_of_isBoundedDegreeSOS hL.2.2.1 hs₀
    have hH_nn : 0 ≤ L ((H * Hᵀ * G).trace) :=
      (posSemidef_blockLocalizingMatrix_iff hG).mp hL.2.2.2 o H hH
    have heq : L f - M = L s₀ + L ((H * Hᵀ * G).trace) := by
      have hCM : (C M : MvPolynomial σ ℝ) = M • 1 := by simp [smul_eq_C_mul]
      have hsub : L (f - C M) = L f - M := by
        rw [map_sub, hCM, map_smul, hL.2.1, smul_eq_mul, mul_one]
      rw [← hsub, hrep, map_add]
    linarith
  exact ⟨⟨M, by rintro _ ⟨L, hL, rfl⟩; exact hlb L hL⟩,
    le_csInf (hne.image _) (by rintro _ ⟨L, hL, rfl⟩; exact hlb L hL)⟩

/-- Under symmetry of `G`, the Archimedean assumption `IsArchimedeanPMI G`, and feasibility
`(pmiFeasibleSet G).Nonempty`, the truncated moment–SOS relaxation values
`momentRelaxationVal f G r` converge to `pmiOptVal f G` as `r → ∞`. -/
theorem tendsto_momentRelaxationVal {σ : Type*} [Finite σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    {G : PolyMatrix σ m} (hG : G.IsSymm) (harch : IsArchimedeanPMI G)
    (hne : (pmiFeasibleSet G).Nonempty) :
    Filter.Tendsto (momentRelaxationVal f G) Filter.atTop (nhds (pmiOptVal f G)) := by
  cases nonempty_fintype σ
  rw [Metric.tendsto_atTop]; intro ε hε
  have hbddK : BddBelow ((fun x ↦ MvPolynomial.eval x f) '' pmiFeasibleSet G) :=
    ((harch.isCompact_pmiFeasibleSet hG).image (MvPolynomial.continuous_eval f)).bddBelow
  let M : ℝ := pmiOptVal f G - ε / 2
  have hpos_on_K : ∀ x ∈ MvPolynomial.basicClosedSet
      (pmiMatrixQuadraticModule G : Set (MvPolynomial σ ℝ)), 0 < MvPolynomial.eval x (f - C M) := by
    intro x hx; rw [basicClosedSet_pmiMatrixQuadraticModule hG] at hx
    have hle : pmiOptVal f G ≤ MvPolynomial.eval x f := csInf_le hbddK (Set.mem_image_of_mem _ hx)
    rw [map_sub, eval_C]; dsimp [M]; linarith
  obtain ⟨s₀, o, H, hs₀_sq, hrep⟩ := mem_pmiMatrixQuadraticModule_iff.mp
    (MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      harch.isArchimedeanMatrixQuadraticModule hpos_on_K)
  obtain ⟨d₀, hs₀⟩ := Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hs₀_sq
  let dH : ℕ := Finset.univ.sup fun p : Fin m × Fin o ↦ (H p.1 p.2).totalDegree
  refine ⟨max (polyMatrixHalfDegree G + dH) d₀, fun r hr ↦ ?_⟩
  have hr_G : polyMatrixHalfDegree G ≤ r := by omega
  have hH_deg : ∀ i k, (H i k).totalDegree ≤ r - polyMatrixHalfDegree G := fun i k ↦ by
    have hle_dH : (H i k).totalDegree ≤ dH :=
      Finset.le_sup (f := fun p : Fin m × Fin o ↦ (H p.1 p.2).totalDegree) (Finset.mem_univ (i, k))
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hne_r : {L | IsMomentRelaxationFeasible G r L}.Nonempty :=
    ⟨(MvPolynomial.aeval x₀).toLinearMap, isMomentRelaxationFeasible_eval hG hr_G hx₀⟩
  obtain ⟨hbdd_r, hM_le⟩ := bddBelow_and_le_momentRelaxationVal_of_rep hG hrep
    (hs₀.mono ((le_max_right _ _).trans hr)) hH_deg hne_r
  have hle_opt : momentRelaxationVal f G r ≤ pmiOptVal f G :=
    momentRelaxationVal_le_pmiOptVal f hG hr_G ⟨x₀, hx₀⟩ hbdd_r
  rw [Real.dist_eq, abs_lt]; dsimp [M] at hM_le; constructor <;> linarith

/-- Monotone convergence from below for the truncated moment–SOS hierarchy: under symmetry of `G`,
`IsArchimedeanPMI G`, and `(pmiFeasibleSet G).Nonempty`, there exists `R₀` above which every
relaxation objective is bounded below, `momentRelaxationVal f G` is nondecreasing, bounded above by
`pmiOptVal f G`, and converges to `pmiOptVal f G`. -/
theorem eventually_mono_and_tendsto_momentRelaxationVal {σ : Type*} [Finite σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) {G : PolyMatrix σ m} (hG : G.IsSymm) (harch : IsArchimedeanPMI G)
    (hne : (pmiFeasibleSet G).Nonempty) :
    ∃ R₀ : ℕ,
      (∀ r ≥ R₀, BddBelow ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L})) ∧
      (∀ r₁ r₂, R₀ ≤ r₁ → r₁ ≤ r₂ → momentRelaxationVal f G r₁ ≤ momentRelaxationVal f G r₂) ∧
      (∀ r ≥ R₀, momentRelaxationVal f G r ≤ pmiOptVal f G) ∧
      Filter.Tendsto (momentRelaxationVal f G) Filter.atTop (nhds (pmiOptVal f G)) := by
  cases nonempty_fintype σ
  have hbddK : BddBelow ((fun x ↦ MvPolynomial.eval x f) '' pmiFeasibleSet G) :=
    ((harch.isCompact_pmiFeasibleSet hG).image (MvPolynomial.continuous_eval f)).bddBelow
  let M : ℝ := pmiOptVal f G - 1
  have hpos_on_K : ∀ x ∈ MvPolynomial.basicClosedSet
      (pmiMatrixQuadraticModule G : Set (MvPolynomial σ ℝ)), 0 < MvPolynomial.eval x (f - C M) := by
    intro x hx; rw [basicClosedSet_pmiMatrixQuadraticModule hG] at hx
    have hle : pmiOptVal f G ≤ MvPolynomial.eval x f := csInf_le hbddK (Set.mem_image_of_mem _ hx)
    rw [map_sub, eval_C]; dsimp [M]; linarith
  obtain ⟨s₀, o, H, hs₀_sq, hrep⟩ := mem_pmiMatrixQuadraticModule_iff.mp
    (MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      harch.isArchimedeanMatrixQuadraticModule hpos_on_K)
  obtain ⟨d₀, hs₀⟩ := Optimization.SumOfSquares.isSumSq_iff_exists_isBoundedDegreeSOS.mp hs₀_sq
  let dH : ℕ := Finset.univ.sup fun p : Fin m × Fin o ↦ (H p.1 p.2).totalDegree
  let R₀ : ℕ := max (polyMatrixHalfDegree G + dH) d₀
  obtain ⟨x₀, hx₀⟩ := hne
  have hbdd_all : ∀ r ≥ R₀, BddBelow ((fun L ↦ L f) '' {L | IsMomentRelaxationFeasible G r L}) := by
    intro r hr
    have hr_G : polyMatrixHalfDegree G ≤ r := by dsimp [R₀] at hr; omega
    have hH_deg : ∀ i k, (H i k).totalDegree ≤ r - polyMatrixHalfDegree G := fun i k ↦ by
      have hle_dH : (H i k).totalDegree ≤ dH :=
        Finset.le_sup (f := fun p : Fin m × Fin o ↦ (H p.1 p.2).totalDegree)
          (Finset.mem_univ (i, k))
      dsimp [R₀] at hr; omega
    exact (bddBelow_and_le_momentRelaxationVal_of_rep hG hrep
      (hs₀.mono ((le_max_right _ _).trans hr)) hH_deg
      ⟨(MvPolynomial.aeval x₀).toLinearMap, isMomentRelaxationFeasible_eval hG hr_G hx₀⟩).1
  refine ⟨R₀, hbdd_all, fun r₁ r₂ hr₁ h12 ↦ ?_, fun r hr ↦ ?_,
    tendsto_momentRelaxationVal f hG harch ⟨x₀, hx₀⟩⟩
  · have hr₁_G : polyMatrixHalfDegree G ≤ r₁ := by dsimp [R₀] at hr₁; omega
    have hr₂_G : polyMatrixHalfDegree G ≤ r₂ := hr₁_G.trans h12
    exact momentRelaxationVal_mono f hG hr₁_G h12
      ⟨(MvPolynomial.aeval x₀).toLinearMap, isMomentRelaxationFeasible_eval hG hr₂_G hx₀⟩
      (hbdd_all r₁ hr₁)
  · have hr_G : polyMatrixHalfDegree G ≤ r := by dsimp [R₀] at hr; omega
    exact momentRelaxationVal_le_pmiOptVal f hG hr_G ⟨x₀, hx₀⟩ (hbdd_all r hr)

end MomentHierarchy

end Papers.arxiv_2211_14066
