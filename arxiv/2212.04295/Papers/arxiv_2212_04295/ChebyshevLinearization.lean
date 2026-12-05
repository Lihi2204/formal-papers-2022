module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siobhán Correnty, Elias Jarlebring, Daniel
   B. Szyld, "Preconditioned Chebyshev BiCG for parameterized linear systems", arXiv:2212.04295v3,
   https://arxiv.org/abs/2212.04295. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Companion Linearization for Parameterized Linear Systems

This module formalizes the Chebyshev polynomial basis on $[-a, a]$, parameterized matrix
sum-of-products, Chebyshev matrix polynomial interpolation, the $dn \times dn$ companion
linearization $(K, M)$ and right-hand side $\tilde{b}$, the solution and nonsingularity
equivalence theorem (Theorem 2.1), the right shift-and-invert preconditioned reformulation (along
with the left-preconditioned counterpart mentioned in Section 1), and the parameterized Helmholtz
and time-delay application models from Sections 1, 2, 3, 4, 6, and 7 of Correnty, Jarlebring, and
Szyld (*Preconditioned Chebyshev BiCG for parameterized linear systems*, `arXiv:2212.04295v3`).

## Main declarations

- `Papers.arxiv_2212_04295.chebyshevTau`, `Papers.arxiv_2212_04295.chebyshevTauPoly`,
  `Papers.arxiv_2212_04295.chebyshevNode`: rescaled Chebyshev polynomials $\tau_\ell$ on
  $[-a, a]$ via three-term recurrence, their polynomial representatives, and Chebyshev nodes.
- `Papers.arxiv_2212_04295.paramMatrix`, `Papers.arxiv_2212_04295.chebMatrixPoly`,
  `Papers.arxiv_2212_04295.IsChebyshevInterpolant`,
  `Papers.arxiv_2212_04295.helmholtzMatrix`, `Papers.arxiv_2212_04295.timeDelayMatrix`:
  parameterized sum-of-products matrices, Chebyshev matrix polynomials, nodal interpolation, and
  discretized Helmholtz and time-delay transfer matrices.
- `Papers.arxiv_2212_04295.companionKBlocks`, `Papers.arxiv_2212_04295.companionMBlocks`,
  `Papers.arxiv_2212_04295.companionK`, `Papers.arxiv_2212_04295.companionM`,
  `Papers.arxiv_2212_04295.companionPencil`, `Papers.arxiv_2212_04295.companionRhs`,
  `Papers.arxiv_2212_04295.companionSol`: $dn \times dn$ block companion linearization
  $(K, M)$, right-hand side $\tilde{b}$, and lifted solution vector $u(\mu)$.
- `Papers.arxiv_2212_04295.companionPencil_mulVec_companionSol`,
  `Papers.arxiv_2212_04295.companionPencil_mulVec_eq_companionRhs_iff`,
  `Papers.arxiv_2212_04295.existsUnique_companionPencil_mulVec_eq_companionRhs`,
  `Papers.arxiv_2212_04295.isUnit_companionPencil_iff_isUnit_chebMatrixPoly`: equivalence
  between $(K - \mu M) u(\mu) = \tilde{b}$ and $P(\mu) \tilde{x}(\mu) = b$ for $d \ge 2$
  (Theorem 2.1).
- `Papers.arxiv_2212_04295.rightPrecond_mul_eq`,
  `Papers.arxiv_2212_04295.rightPrecond_mulVec_iff`,
  `Papers.arxiv_2212_04295.existsUnique_rightPrecond_mulVec_eq_companionRhs`,
  `Papers.arxiv_2212_04295.leftPrecond_mul_eq`,
  `Papers.arxiv_2212_04295.leftPrecond_mulVec_iff`,
  `Papers.arxiv_2212_04295.existsUnique_leftPrecond_mulVec_eq`: shift-and-invert right and left
  preconditioned reformulations and unique-solution guarantees.
- `Papers.arxiv_2212_04295.exists_nondegenerate_chebyshev_linearization_witness`: non-degenerate
  grade-$3$, size-$2 \times 2$ real witness verifying joint satisfiability.

## Source correspondence

- `submission3_black.tex` (`arXiv:2212.04295v3`), Section 1:
  - Equation (1.2): `paramMatrix`.
  - Equation (1.3): `chebMatrixPoly`.
  - Equations (1.4)–(1.5): `companionPencil`, `companionRhs`,
    `companionPencil_mulVec_eq_companionRhs_iff`.
  - Left-preconditioning remark in Section 1: `leftPrecond_mul_eq`, `leftPrecond_mulVec_iff`,
    `leftPrecond_scaled_eq`, `existsUnique_leftPrecond_mulVec_eq`.
- Section 2:
  - Equation (2.1): `chebyshevTau`, `chebyshevTau_zero`, `chebyshevTau_one_eq_mul`,
    `chebyshevTau_succ_succ`, `chebyshevTau_succ`.
  - Equation (2.2): `chebyshevTauPoly`, `natDegree_chebyshevTauPoly`,
    `chebyshevNode`, `chebyshevTau_chebyshevNode`, `IsChebyshevInterpolant`.
  - Equations (2.3)–(2.5): `companionK`, `companionM`, `companionRhs`, `companionSol`.
  - Theorem 2.1 (Equation (2.6)): `companionPencil_mulVec_companionSol`,
    `eq_companionSol_of_firstRows`, `existsUnique_companionPencil_mulVec_eq_companionRhs`,
    `isUnit_companionPencil_iff_isUnit_chebMatrixPoly`.
- Section 3 (Equation (3.1)) and Section 4 (Equation (4.1)):
  `rightPrecond_mul_eq`, `rightPrecond_mulVec_iff`, `rightPrecond_scaled_eq`,
  `existsUnique_rightPrecond_mulVec_eq_companionRhs`.
- Section 6 (Equation (6.2)): `helmholtzMatrix`, `helmholtzMatrix_eq_paramMatrix`.
- Section 7 (Equation (7.1)): `timeDelayMatrix`, `timeDelayMatrix_eq_paramMatrix`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2212_04295

/-! ### Rescaled Chebyshev Polynomials on `[-a, a]` -/

section ChebyshevTau

variable {K : Type*} [Field K]

/-- The degree-`ℓ` Chebyshev polynomial of the first kind rescaled to `[-a, a]`, evaluated at `μ`,
given by $T_\ell(\mu / a)$. -/
noncomputable def chebyshevTau (a : K) (ℓ : ℕ) (μ : K) : K :=
  (Polynomial.Chebyshev.T K (ℓ : ℤ)).eval (μ / a)

/-- Definitional expansion of `chebyshevTau`. -/
theorem chebyshevTau_def (a : K) (ℓ : ℕ) (μ : K) :
    chebyshevTau a ℓ μ = (Polynomial.Chebyshev.T K (ℓ : ℤ)).eval (μ / a) := rfl

/-- Zero-th rescaled Chebyshev polynomial evaluates to `1`. -/
@[simp, grind =]
theorem chebyshevTau_zero (a μ : K) : chebyshevTau a 0 μ = 1 := by
  simp [chebyshevTau]

/-- First rescaled Chebyshev polynomial evaluates to `μ / a`. -/
@[simp, grind =]
theorem chebyshevTau_one (a μ : K) : chebyshevTau a 1 μ = μ / a := by
  simp [chebyshevTau]

/-- Multiplicative form `(1 / a) * μ` for the degree-`1` rescaled Chebyshev polynomial. -/
theorem chebyshevTau_one_eq_mul (a μ : K) : chebyshevTau a 1 μ = (1 / a) * μ := by
  rw [chebyshevTau_one, one_div_mul_eq_div]

/-- Three-term recurrence for `chebyshevTau` at step `ℓ + 2`. -/
theorem chebyshevTau_succ_succ (a : K) (ℓ : ℕ) (μ : K) :
    chebyshevTau a (ℓ + 2) μ =
      (2 / a) * μ * chebyshevTau a (ℓ + 1) μ - chebyshevTau a ℓ μ := by
  rw [chebyshevTau_def, chebyshevTau_def, chebyshevTau_def]
  have hcast2 : ((ℓ + 2 : ℕ) : ℤ) = (ℓ : ℤ) + 2 := by omega
  have hcast1 : ((ℓ + 1 : ℕ) : ℤ) = (ℓ : ℤ) + 1 := by omega
  rw [hcast2, Polynomial.Chebyshev.T_add_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    hcast1]
  ring

/-- Three-term recurrence for `chebyshevTau` at step `ℓ + 1` for `1 ≤ ℓ`. -/
theorem chebyshevTau_succ (a : K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (μ : K) :
    chebyshevTau a (ℓ + 1) μ =
      (2 / a) * μ * chebyshevTau a ℓ μ - chebyshevTau a (ℓ - 1) μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simpa [Nat.add_assoc] using chebyshevTau_succ_succ a m μ

/-- Explicit formula for the degree-`2` rescaled Chebyshev polynomial. -/
theorem chebyshevTau_two (a μ : K) : chebyshevTau a 2 μ = 2 * (μ / a) ^ 2 - 1 := by
  rw [chebyshevTau_succ_succ, chebyshevTau_one, chebyshevTau_zero]
  ring

/-- Parity symmetry $\tau_\ell(-\mu) = (-1)^\ell \tau_\ell(\mu)$. -/
theorem chebyshevTau_neg (a : K) (ℓ : ℕ) (μ : K) :
    chebyshevTau a ℓ (-μ) = (-1 : K) ^ ℓ * chebyshevTau a ℓ μ := by
  rw [chebyshevTau_def, chebyshevTau_def, neg_div, Polynomial.Chebyshev.T_eval_neg]
  simp

/-- At the right endpoint `μ = a` (with `a ≠ 0`), `chebyshevTau a ℓ a = 1`. -/
theorem chebyshevTau_self {a : K} (ha : a ≠ 0) (ℓ : ℕ) : chebyshevTau a ℓ a = 1 := by
  simp [chebyshevTau_def, div_self ha]

/-- At the left endpoint `μ = -a` (with `a ≠ 0`), `chebyshevTau a ℓ (-a) = (-1) ^ ℓ`. -/
theorem chebyshevTau_neg_self {a : K} (ha : a ≠ 0) (ℓ : ℕ) :
    chebyshevTau a ℓ (-a) = (-1 : K) ^ ℓ := by
  rw [chebyshevTau_neg, chebyshevTau_self ha, mul_one]

/-- Polynomial representative $T_\ell(X / a) \in K[X]$ of `chebyshevTau a ℓ`. -/
noncomputable def chebyshevTauPoly (a : K) (ℓ : ℕ) : K[X] :=
  (Polynomial.Chebyshev.T K (ℓ : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)

/-- Definitional expansion of `chebyshevTauPoly`. -/
theorem chebyshevTauPoly_def (a : K) (ℓ : ℕ) :
    chebyshevTauPoly a ℓ =
      (Polynomial.Chebyshev.T K (ℓ : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X) := rfl

/-- Evaluating `chebyshevTauPoly a ℓ` at `μ` recovers `chebyshevTau a ℓ μ`. -/
@[simp, grind =]
theorem eval_chebyshevTauPoly (a : K) (ℓ : ℕ) (μ : K) :
    (chebyshevTauPoly a ℓ).eval μ = chebyshevTau a ℓ μ := by
  rw [chebyshevTauPoly_def, chebyshevTau_def, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_comm, ← div_eq_mul_inv]

/-- Zero-th rescaled Chebyshev polynomial as an element of `K[X]`. -/
theorem chebyshevTauPoly_zero (a : K) : chebyshevTauPoly a 0 = 1 := by
  simp [chebyshevTauPoly_def]

/-- First rescaled Chebyshev polynomial as an element of `K[X]`. -/
theorem chebyshevTauPoly_one (a : K) :
    chebyshevTauPoly a 1 = Polynomial.C a⁻¹ * Polynomial.X := by
  simp [chebyshevTauPoly_def]

/-- Three-term recurrence for `chebyshevTauPoly` in `K[X]`. -/
theorem chebyshevTauPoly_succ_succ (a : K) (ℓ : ℕ) :
    chebyshevTauPoly a (ℓ + 2) =
      Polynomial.C (2 / a) * Polynomial.X * chebyshevTauPoly a (ℓ + 1) - chebyshevTauPoly a ℓ := by
  rw [chebyshevTauPoly_def, chebyshevTauPoly_def, chebyshevTauPoly_def]
  have hcast2 : ((ℓ + 2 : ℕ) : ℤ) = (ℓ : ℤ) + 2 := by omega
  have hcast1 : ((ℓ + 1 : ℕ) : ℤ) = (ℓ : ℤ) + 1 := by omega
  rw [hcast2, Polynomial.Chebyshev.T_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, hcast1]
  have h2 : (2 : K[X]) * (Polynomial.C a⁻¹ * Polynomial.X) =
      Polynomial.C (2 / a) * Polynomial.X := by
    rw [← Polynomial.C_ofNat, ← mul_assoc, ← Polynomial.C_mul, div_eq_mul_inv]
  exact congrArg (fun p ↦ p * (Polynomial.Chebyshev.T K ((ℓ : ℤ) + 1)).comp
    (Polynomial.C a⁻¹ * Polynomial.X) -
    (Polynomial.Chebyshev.T K (ℓ : ℤ)).comp (Polynomial.C a⁻¹ * Polynomial.X)) h2

/-- Degree of `chebyshevTauPoly a ℓ` is `ℓ` whenever `a ≠ 0` and `2 ≠ 0` in `K`. -/
theorem natDegree_chebyshevTauPoly [NeZero (2 : K)] {a : K} (ha : a ≠ 0) (ℓ : ℕ) :
    (chebyshevTauPoly a ℓ).natDegree = ℓ := by
  rw [chebyshevTauPoly_def, Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T,
    Int.natAbs_natCast, Polynomial.natDegree_C_mul_X _ (inv_ne_zero ha), mul_one]

/-- Nonzeroness of `chebyshevTauPoly a ℓ` whenever `a ≠ 0` and `2 ≠ 0` in `K`. -/
theorem chebyshevTauPoly_ne_zero [NeZero (2 : K)] {a : K} (ha : a ≠ 0) (ℓ : ℕ) :
    chebyshevTauPoly a ℓ ≠ 0 := by
  cases ℓ with
  | zero =>
    rw [chebyshevTauPoly_zero]
    exact one_ne_zero
  | succ m =>
    intro h0
    have hdeg := natDegree_chebyshevTauPoly (K := K) ha (m + 1)
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.succ_ne_zero m hdeg.symm

/-- Root characterization for `chebyshevTauPoly a ℓ`. -/
theorem isRoot_chebyshevTauPoly_iff (a : K) (ℓ : ℕ) (μ : K) :
    (chebyshevTauPoly a ℓ).IsRoot μ ↔ chebyshevTau a ℓ μ = 0 := by
  rw [Polynomial.IsRoot, eval_chebyshevTauPoly]

end ChebyshevTau

section ChebyshevNodes

/-- The `d` real Chebyshev nodes on `[-a, a]`:
$\mu_j^* = a \cos((2j + 1)\pi / (2d))$ for $j \in \mathrm{Fin}\, d$. -/
noncomputable def chebyshevNode (a : ℝ) (d : ℕ) (j : Fin d) : ℝ :=
  a * Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ)))

/-- Definitional expansion of `chebyshevNode`. -/
theorem chebyshevNode_def (a : ℝ) (d : ℕ) (j : Fin d) :
    chebyshevNode a d j = a * Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) := rfl

/-- Each Chebyshev node on `[-a, a]` (for `0 < a`, `1 ≤ d`) lies strictly inside `(-a, a)`. -/
theorem chebyshevNode_mem_Ioo {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    chebyshevNode a d j ∈ Set.Ioo (-a) a := by
  rw [chebyshevNode_def, Set.mem_Ioo]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ_pos : 0 < (2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) := by positivity
  have hj_le : (2 * (j.1 : ℝ) + 1) < 2 * (d : ℝ) := by
    have hj : (j.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast j.isLt
    linarith
  have hθ_lt : (2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) ∈ Set.Ioo (-1) 1 := by
    have hlt1 : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) < 1 := by
      have hne1 : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) ≠ 1 := by
        intro hcos1
        have hcos0 : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) = Real.cos 0 := by
          simpa [Real.cos_zero] using hcos1
        have hinj := Real.injOn_cos
          ⟨le_of_lt hθ_pos, hθ_lt.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ hcos0
        exact hθ_pos.ne' hinj
      exact lt_of_le_of_ne (Real.cos_le_one _) hne1
    have hgt : -1 < Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) := by
      have hne : Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) ≠ -1 := by
        intro hcos
        rw [← Real.cos_pi] at hcos
        have hinj := Real.injOn_cos
          ⟨le_of_lt hθ_pos, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos
        exact ne_of_lt hθ_lt hinj
      exact lt_of_le_of_ne (Real.neg_one_le_cos _) hne.symm
    exact ⟨hgt, hlt1⟩
  constructor <;> nlinarith [hcos.1, hcos.2]

/-- The `d` Chebyshev nodes on `[-a, a]` are pairwise distinct whenever `a ≠ 0`. -/
theorem chebyshevNode_injective {a : ℝ} (ha : a ≠ 0) (d : ℕ) :
    Function.Injective (chebyshevNode a d) := by
  intro i j hij
  simp only [chebyshevNode_def] at hij
  have hcos : Real.cos ((2 * (i.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) =
      Real.cos ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) :=
    mul_left_cancel₀ ha hij
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hmem (k : Fin d) :
      (2 * (k.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hk : (2 * (k.1 : ℝ) + 1) ≤ 2 * (d : ℝ) := by
      have hk1 : (k.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k.isLt
      linarith
    nlinarith [Real.pi_pos]
  have hθ := Real.injOn_cos (hmem i) (hmem j) hcos
  have hnum : (2 * (i.1 : ℝ) + 1) = (2 * (j.1 : ℝ) + 1) := by
    have hdiv : (2 * (i.1 : ℝ) + 1) * Real.pi = (2 * (j.1 : ℝ) + 1) * Real.pi :=
      (div_left_inj₀ (by positivity)).mp hθ
    exact mul_right_cancel₀ Real.pi_ne_zero hdiv
  exact Fin.ext (by exact_mod_cast show (i.1 : ℝ) = (j.1 : ℝ) by linarith)

/-- Every Chebyshev node `chebyshevNode a d j` is a root of `chebyshevTau a d` when `a ≠ 0`. -/
theorem chebyshevTau_chebyshevNode {a : ℝ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    chebyshevTau a d (chebyshevNode a d j) = 0 := by
  rw [chebyshevTau_def, chebyshevNode_def, mul_div_cancel_left₀ _ ha,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have harg : (d : ℝ) * ((2 * (j.1 : ℝ) + 1) * Real.pi / (2 * (d : ℝ))) =
      ((j.1 : ℝ) + 1 / 2) * Real.pi := by
    field_simp [hd0]
  rw [harg]
  have hj_pi : ((j.1 : ℝ) + 1 / 2) * Real.pi = (j.1 : ℝ) * Real.pi + Real.pi / 2 := by ring
  rw [hj_pi, Real.cos_add_pi_div_two, show (j.1 : ℝ) * Real.pi = ((j.1 : ℕ) : ℝ) * Real.pi from rfl,
    Real.sin_nat_mul_pi, neg_zero]

end ChebyshevNodes

/-! ### Parameterized Matrices, Chebyshev Matrix Polynomials, and Application Models -/

section ParamAndChebPoly

/-- Parameterized matrix sum-of-products $A(\mu) = \sum_{i=1}^{n_f} f_i(\mu) C_i$. -/
def paramMatrix {K : Type*} [CommRing K] {n nf : ℕ}
    (C : Fin nf → Matrix (Fin n) (Fin n) K) (f : Fin nf → K → K) (μ : K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ i : Fin nf, f i μ • C i

/-- Definitional expansion of `paramMatrix`. -/
theorem paramMatrix_def {K : Type*} [CommRing K] {n nf : ℕ}
    (C : Fin nf → Matrix (Fin n) (Fin n) K) (f : Fin nf → K → K) (μ : K) :
    paramMatrix C f μ = ∑ i : Fin nf, f i μ • C i := rfl

/-- Entrywise evaluation of `paramMatrix`. -/
@[simp, grind =]
theorem paramMatrix_apply {K : Type*} [CommRing K] {n nf : ℕ}
    (C : Fin nf → Matrix (Fin n) (Fin n) K) (f : Fin nf → K → K) (μ : K) (r s : Fin n) :
    paramMatrix C f μ r s = ∑ i : Fin nf, f i μ * C i r s := by
  simp [paramMatrix_def, Matrix.sum_apply]

/-- Matrix-vector action of `paramMatrix`. -/
theorem paramMatrix_mulVec {K : Type*} [CommRing K] {n nf : ℕ}
    (C : Fin nf → Matrix (Fin n) (Fin n) K) (f : Fin nf → K → K) (μ : K) (x : Fin n → K) :
    paramMatrix C f μ *ᵥ x = ∑ i : Fin nf, f i μ • (C i *ᵥ x) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, paramMatrix_apply, Finset.sum_mul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Grade-`d` Chebyshev matrix polynomial $P(\mu) = \sum_{\ell=0}^d \tau_\ell(\mu) P_\ell$. -/
noncomputable def chebMatrixPoly {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) : Matrix (Fin n) (Fin n) K :=
  ∑ ℓ : Fin (d + 1), chebyshevTau a ℓ.1 μ • P ℓ

/-- Definitional expansion of `chebMatrixPoly`. -/
theorem chebMatrixPoly_def {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    chebMatrixPoly a P μ = ∑ ℓ : Fin (d + 1), chebyshevTau a ℓ.1 μ • P ℓ := rfl

/-- Entrywise evaluation of `chebMatrixPoly`. -/
@[simp, grind =]
theorem chebMatrixPoly_apply {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (r s : Fin n) :
    chebMatrixPoly a P μ r s = ∑ ℓ : Fin (d + 1), chebyshevTau a ℓ.1 μ * P ℓ r s := by
  simp [chebMatrixPoly_def, Matrix.sum_apply]

/-- `chebMatrixPoly` expressed as a parameterized sum-of-products `paramMatrix`. -/
theorem chebMatrixPoly_eq_paramMatrix {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    chebMatrixPoly a P μ = paramMatrix P (fun ℓ t ↦ chebyshevTau a ℓ.1 t) μ := rfl

/-- Evaluation of the zero Chebyshev matrix polynomial. -/
@[simp]
theorem chebMatrixPoly_zero {K : Type*} [Field K] {d n : ℕ} (a μ : K) :
    chebMatrixPoly a (0 : Fin (d + 1) → Matrix (Fin n) (Fin n) K) μ = 0 := by
  simp [chebMatrixPoly_def]

/-- Additivity of `chebMatrixPoly` in the coefficient family. -/
@[simp]
theorem chebMatrixPoly_add {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P Q : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    chebMatrixPoly a (P + Q) μ = chebMatrixPoly a P μ + chebMatrixPoly a Q μ := by
  simp [chebMatrixPoly_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `chebMatrixPoly` in the coefficient family. -/
@[simp]
theorem chebMatrixPoly_smul {K : Type*} [Field K] {d n : ℕ} (a c : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    chebMatrixPoly a (c • P) μ = c • chebMatrixPoly a P μ := by
  ext r s
  simp only [chebMatrixPoly_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- Matrix-vector action of `chebMatrixPoly`. -/
theorem chebMatrixPoly_mulVec {K : Type*} [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (x : Fin n → K) :
    chebMatrixPoly a P μ *ᵥ x = ∑ ℓ : Fin (d + 1), chebyshevTau a ℓ.1 μ • (P ℓ *ᵥ x) := by
  rw [chebMatrixPoly_eq_paramMatrix, paramMatrix_mulVec]

/-- Interpolation condition on `[-a, a]`: `nodes` are `d` distinct roots of the degree-`d`
rescaled Chebyshev polynomial `chebyshevTau a d` at which `chebMatrixPoly a P` agrees with `A`. -/
def IsChebyshevInterpolant {K : Type*} [Field K] {d n : ℕ} (a : K)
    (A : K → Matrix (Fin n) (Fin n) K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (nodes : Fin d → K) : Prop :=
  (∀ j : Fin d, chebyshevTau a d (nodes j) = 0) ∧
    Function.Injective nodes ∧
    ∀ j : Fin d, chebMatrixPoly a P (nodes j) = A (nodes j)

/-- Definitional expansion of `IsChebyshevInterpolant`. -/
theorem isChebyshevInterpolant_def {K : Type*} [Field K] {d n : ℕ} (a : K)
    (A : K → Matrix (Fin n) (Fin n) K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (nodes : Fin d → K) :
    IsChebyshevInterpolant a A P nodes ↔
      (∀ j : Fin d, chebyshevTau a d (nodes j) = 0) ∧
        Function.Injective nodes ∧
        ∀ j : Fin d, chebMatrixPoly a P (nodes j) = A (nodes j) := Iff.rfl

/-- Characterization of `IsChebyshevInterpolant` as a `simp`-normal predicate. -/
@[simp, grind =]
theorem isChebyshevInterpolant_iff {K : Type*} [Field K] {d n : ℕ} (a : K)
    (A : K → Matrix (Fin n) (Fin n) K) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K)
    (nodes : Fin d → K) :
    IsChebyshevInterpolant a A P nodes ↔
      (∀ j : Fin d, chebyshevTau a d (nodes j) = 0) ∧
        Function.Injective nodes ∧
        ∀ j : Fin d, chebMatrixPoly a P (nodes j) = A (nodes j) := Iff.rfl

/-- Any nodal point of an `IsChebyshevInterpolant` is a root of `chebyshevTauPoly a d`. -/
theorem IsChebyshevInterpolant.isRoot {K : Type*} [Field K] {d n : ℕ} {a : K}
    {A : K → Matrix (Fin n) (Fin n) K} {P : Fin (d + 1) → Matrix (Fin n) (Fin n) K}
    {nodes : Fin d → K} (h : IsChebyshevInterpolant a A P nodes) (j : Fin d) :
    (chebyshevTauPoly a d).IsRoot (nodes j) :=
  (isRoot_chebyshevTauPoly_iff a d (nodes j)).mpr (h.1 j)

end ParamAndChebPoly

section ApplicationModels

/-- Discretized parameterized Helmholtz operator
$A(\mu) = A_0 + \sin^2(\mu) A_1 + \mu^2 A_2 + \cos^2(\mu) A_3$. -/
noncomputable def helmholtzMatrix {n : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A0 + (Real.sin μ) ^ 2 • A1 + μ ^ 2 • A2 + (Real.cos μ) ^ 2 • A3

/-- Definitional expansion of `helmholtzMatrix`. -/
theorem helmholtzMatrix_def {n : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    helmholtzMatrix A0 A1 A2 A3 μ =
      A0 + (Real.sin μ) ^ 2 • A1 + μ ^ 2 • A2 + (Real.cos μ) ^ 2 • A3 := rfl

/-- Entrywise evaluation of `helmholtzMatrix`. -/
@[simp, grind =]
theorem helmholtzMatrix_apply {n : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (r s : Fin n) :
    helmholtzMatrix A0 A1 A2 A3 μ r s =
      A0 r s + (Real.sin μ) ^ 2 * A1 r s + μ ^ 2 * A2 r s + (Real.cos μ) ^ 2 * A3 r s := by
  simp [helmholtzMatrix_def]

/-- `helmholtzMatrix` written in sum-of-products `paramMatrix` form. -/
theorem helmholtzMatrix_eq_paramMatrix {n : ℕ}
    (A0 A1 A2 A3 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    helmholtzMatrix A0 A1 A2 A3 μ =
      paramMatrix ![A0, A1, A2, A3]
        ![(fun _ ↦ (1 : ℝ)), (fun t ↦ (Real.sin t) ^ 2), (fun t ↦ t ^ 2),
          (fun t ↦ (Real.cos t) ^ 2)] μ := by
  rw [helmholtzMatrix_def, paramMatrix_def, Fin.sum_univ_four]
  simp [add_assoc]

/-- Time-delay transfer matrix $A(\mu) = -\mu I + A_0 + e^{-\mu} A_1$. -/
noncomputable def timeDelayMatrix {n : ℕ}
    (A0 A1 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (-μ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A0 + Real.exp (-μ) • A1

/-- Definitional expansion of `timeDelayMatrix`. -/
theorem timeDelayMatrix_def {n : ℕ}
    (A0 A1 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    timeDelayMatrix A0 A1 μ =
      (-μ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A0 + Real.exp (-μ) • A1 := rfl

/-- Entrywise evaluation of `timeDelayMatrix`. -/
@[simp, grind =]
theorem timeDelayMatrix_apply {n : ℕ}
    (A0 A1 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (r s : Fin n) :
    timeDelayMatrix A0 A1 μ r s =
      (-μ) * (1 : Matrix (Fin n) (Fin n) ℝ) r s + A0 r s + Real.exp (-μ) * A1 r s := by
  simp [timeDelayMatrix_def]

/-- `timeDelayMatrix` written in sum-of-products `paramMatrix` form. -/
theorem timeDelayMatrix_eq_paramMatrix {n : ℕ}
    (A0 A1 : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    timeDelayMatrix A0 A1 μ =
      paramMatrix ![(1 : Matrix (Fin n) (Fin n) ℝ), A0, A1]
        ![(fun t ↦ -t), (fun _ ↦ (1 : ℝ)), (fun t ↦ Real.exp (-t))] μ := by
  rw [timeDelayMatrix_def, paramMatrix_def, Fin.sum_univ_three]
  simp [add_assoc]

end ApplicationModels

/-! ### Companion Linearization `(K, M)`, Right-Hand Side, and Lifted Solution -/

section CompanionDefs

variable {K : Type*}

/-- Block `d × d` matrix representing the constant-in-`μ` part `K` of the Chebyshev companion
linearization for `P : Fin (d + 1) → Matrix (Fin n) (Fin n) K`. -/
def companionKBlocks [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) :=
  Matrix.of fun i j : Fin d ↦
    if i.1 + 1 < d then
      if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0
    else
      P j.castSucc - if j.1 + 2 = d then P (Fin.last d) else 0

/-- Definitional expansion of `companionKBlocks`. -/
theorem companionKBlocks_def [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    companionKBlocks P =
      Matrix.of fun i j : Fin d ↦
        if i.1 + 1 < d then
          if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0
        else
          P j.castSucc - if j.1 + 2 = d then P (Fin.last d) else 0 := rfl

/-- Block-entry evaluation of `companionKBlocks`. -/
@[simp, grind =]
theorem companionKBlocks_apply [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (i j : Fin d) :
    companionKBlocks P i j =
      if i.1 + 1 < d then
        if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0
      else
        P j.castSucc - if j.1 + 2 = d then P (Fin.last d) else 0 := rfl

/-- Block `d × d` diagonal matrix representing the `μ`-linear part `M` of the Chebyshev companion
linearization, absorbing the interval scaling `1 / a`. -/
def companionMBlocks [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d) (Fin d) (Matrix (Fin n) (Fin n) K) :=
  Matrix.diagonal fun i : Fin d ↦
    if i.1 = 0 then (1 / a) • (1 : Matrix (Fin n) (Fin n) K)
    else if i.1 + 1 < d then (2 / a) • (1 : Matrix (Fin n) (Fin n) K)
    else (-(2 / a)) • P (Fin.last d)

/-- Definitional expansion of `companionMBlocks`. -/
theorem companionMBlocks_def [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    companionMBlocks a P =
      Matrix.diagonal fun i : Fin d ↦
        if i.1 = 0 then (1 / a) • (1 : Matrix (Fin n) (Fin n) K)
        else if i.1 + 1 < d then (2 / a) • (1 : Matrix (Fin n) (Fin n) K)
        else (-(2 / a)) • P (Fin.last d) := rfl

/-- Block-entry evaluation of `companionMBlocks`. -/
@[simp, grind =]
theorem companionMBlocks_apply [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (i j : Fin d) :
    companionMBlocks a P i j =
      if i = j then
        (if i.1 = 0 then (1 / a) • (1 : Matrix (Fin n) (Fin n) K)
         else if i.1 + 1 < d then (2 / a) • (1 : Matrix (Fin n) (Fin n) K)
         else (-(2 / a)) • P (Fin.last d))
      else 0 := by
  simp only [companionMBlocks_def, Matrix.diagonal_apply]

/-- Flattened `dn × dn` constant matrix `K` of the Chebyshev companion linearization. -/
def companionK [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (companionKBlocks P)

/-- Definitional expansion of `companionK`. -/
theorem companionK_def [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    companionK P = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (companionKBlocks P) := rfl

/-- Entrywise evaluation of `companionK`. -/
@[simp, grind =]
theorem companionK_apply [CommRing K] {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (p q : Fin d × Fin n) :
    companionK P p q = companionKBlocks P p.1 q.1 p.2 q.2 := rfl

/-- Flattened `dn × dn` shift matrix `M` of the Chebyshev companion linearization. -/
def companionM [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (companionMBlocks a P)

/-- Definitional expansion of `companionM`. -/
theorem companionM_def [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) :
    companionM a P = Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K (companionMBlocks a P) := rfl

/-- Entrywise evaluation of `companionM`. -/
@[simp, grind =]
theorem companionM_apply [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (p q : Fin d × Fin n) :
    companionM a P p q = companionMBlocks a P p.1 q.1 p.2 q.2 := rfl

/-- The Chebyshev companion linear pencil $K - \mu M$. -/
def companionPencil [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) K :=
  companionK P - μ • companionM a P

/-- Definitional expansion of `companionPencil`. -/
theorem companionPencil_def [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    companionPencil a P μ = companionK P - μ • companionM a P := rfl

/-- Bridge from `companionPencil` to `MatrixPolynomial.pencilEval`. -/
theorem companionPencil_eq_pencilEval [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    companionPencil a P μ =
      MatrixPolynomial.pencilEval (-companionM a P) (companionK P) μ := by
  rw [companionPencil_def, MatrixPolynomial.pencilEval_def, smul_neg, sub_eq_neg_add]

/-- Block-composition form of `companionK P - μ • companionM a P`. -/
theorem companionPencil_eq_comp [Field K] {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    companionK P - μ • companionM a P =
      Matrix.comp (Fin d) (Fin d) (Fin n) (Fin n) K
        (companionKBlocks P - μ • companionMBlocks a P) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rfl

/-- Lifted right-hand side $\tilde{b} = [0, \dots, 0, b]^{\top} \in K^{dn}$. -/
def companionRhs [Zero K] {d n : ℕ} (b : Fin n → K) : Fin d × Fin n → K :=
  fun p ↦ if p.1.1 + 1 = d then b p.2 else 0

/-- Definitional expansion of `companionRhs`. -/
theorem companionRhs_def [Zero K] {d n : ℕ} (b : Fin n → K) :
    companionRhs (K := K) (d := d) b = fun p ↦ if p.1.1 + 1 = d then b p.2 else 0 := rfl

/-- Entrywise evaluation of `companionRhs`. -/
@[simp, grind =]
theorem companionRhs_apply [Zero K] {d n : ℕ} (b : Fin n → K) (p : Fin d × Fin n) :
    companionRhs b p = if p.1.1 + 1 = d then b p.2 else 0 := rfl

/-- Zero right-hand side lifts to zero. -/
@[simp]
theorem companionRhs_zero [Zero K] {d n : ℕ} :
    companionRhs (K := K) (d := d) (0 : Fin n → K) = 0 := by
  ext p
  simp

/-- Lifted companion solution vector $u(\mu)$ with $\ell$-th block $\tau_\ell(\mu) x$. -/
noncomputable def companionSol [Field K] {d n : ℕ} (a μ : K) (x : Fin n → K) :
    Fin d × Fin n → K :=
  fun p ↦ chebyshevTau a p.1.1 μ * x p.2

/-- Definitional expansion of `companionSol`. -/
theorem companionSol_def [Field K] {d n : ℕ} (a μ : K) (x : Fin n → K) :
    companionSol (d := d) a μ x = fun p ↦ chebyshevTau a p.1.1 μ * x p.2 := rfl

/-- Entrywise evaluation of `companionSol`. -/
@[simp, grind =]
theorem companionSol_apply [Field K] {d n : ℕ} (a μ : K) (x : Fin n → K) (p : Fin d × Fin n) :
    companionSol a μ x p = chebyshevTau a p.1.1 μ * x p.2 := rfl

/-- Lifted companion solution of the zero vector is zero. -/
@[simp]
theorem companionSol_zero_vec [Field K] {d n : ℕ} (a μ : K) :
    companionSol (d := d) a μ (0 : Fin n → K) = 0 := by
  ext p
  simp

end CompanionDefs

/-! ### Main Linearization Equivalence and Preconditioned Reformulations -/

section LinearizationTheorems

variable {K : Type*} [Field K]

private lemma sum_fin_eq_add_two {α : Type*} [AddCommMonoid α] {ι : Type*} [Fintype ι]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (f : ι → α)
    (hzero : ∀ k, k ≠ i₀ → k ≠ i₁ → f k = 0) :
    ∑ k : ι, f k = f i₀ + f i₁ := by
  classical
  have hsub : ({i₀, i₁} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hzero k hk.1 hk.2

private lemma sum_fin_eq_add_three {α : Type*} [AddCommMonoid α] {ι : Type*} [Fintype ι]
    (i₀ i₁ i₂ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (f : ι → α)
    (hzero : ∀ k, k ≠ i₀ → k ≠ i₁ → k ≠ i₂ → f k = 0) :
    ∑ k : ι, f k = f i₀ + f i₁ + f i₂ := by
  classical
  have hsub : ({i₀, i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, add_assoc]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hzero k hk.1 hk.2.1 hk.2.2

private lemma companionPencil_mulVec_block_sum {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K)
    (i : Fin d) (r : Fin n) :
    ((companionK P - μ • companionM a P) *ᵥ u) (i, r) =
      ∑ j : Fin d,
        ((companionKBlocks P i j - μ • companionMBlocks a P i j) *ᵥ fun s ↦ u (j, s)) r := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, companionK_apply,
    companionM_apply, smul_eq_mul, Fintype.sum_prod_type]

private lemma companionPencil_mulVec_row_zero {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K) (r : Fin n) :
    ((companionK P - μ • companionM a P) *ᵥ u) (⟨0, by omega⟩, r) =
      u (⟨1, by omega⟩, r) - (μ / a) * u (⟨0, by omega⟩, r) := by
  rw [companionPencil_mulVec_block_sum]
  let z0 : Fin d := ⟨0, by omega⟩
  let z1 : Fin d := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by
    have := congr_arg Fin.val h
    simp [z0, z1] at this
  have hlt0 : z0.1 + 1 < d := by dsimp [z0]; omega
  rw [sum_fin_eq_add_two z0 z1 h01 _ fun j hj0 hj1 ↦ ?_]
  · have hK0 : companionKBlocks P z0 z0 = 0 := by
      have hnot : ¬ (z0.1 + 1 = z0.1 ∨ z0.1 + 1 = z0.1) := by dsimp [z0]; omega
      rw [companionKBlocks_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hM0 : companionMBlocks a P z0 z0 = (1 / a) • (1 : Matrix (Fin n) (Fin n) K) := by
      simp [z0]
    have hK1 : companionKBlocks P z0 z1 = 1 := by
      have hcond : z1.1 + 1 = z0.1 ∨ z0.1 + 1 = z1.1 := Or.inr rfl
      rw [companionKBlocks_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
    have hM1 : companionMBlocks a P z0 z1 = 0 := by simp [h01]
    rw [hK0, hM0, hK1, hM1, zero_sub, smul_zero, sub_zero, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · have hj0v : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext (by simp [z0, h]))
    have hj1v : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext (by simp [z1, h]))
    have hK : companionKBlocks P z0 j = 0 := by
      have hnot : ¬ (j.1 + 1 = z0.1 ∨ z0.1 + 1 = j.1) := by dsimp [z0]; omega
      rw [companionKBlocks_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hM : companionMBlocks a P z0 j = 0 := by simp [hj0.symm]
    rw [hK, hM, smul_zero, sub_zero, Matrix.zero_mulVec, Pi.zero_apply]

private lemma companionPencil_mulVec_row_mid {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K)
    {i : Fin d} (hi0 : 0 < i.1) (hid : i.1 + 1 < d) (r : Fin n) :
    ((companionK P - μ • companionM a P) *ᵥ u) (i, r) =
      u (⟨i.1 - 1, by omega⟩, r) - ((2 / a) * μ) * u (i, r) + u (⟨i.1 + 1, by omega⟩, r) := by
  rw [companionPencil_mulVec_block_sum]
  let iPrev : Fin d := ⟨i.1 - 1, by omega⟩
  let iNext : Fin d := ⟨i.1 + 1, by omega⟩
  have hpi : iPrev ≠ i := fun h ↦ by
    have := congr_arg Fin.val h
    simp [iPrev] at this
    omega
  have hpn : iPrev ≠ iNext := fun h ↦ by
    have := congr_arg Fin.val h
    simp [iPrev, iNext] at this
  have hin : i ≠ iNext := fun h ↦ by
    have := congr_arg Fin.val h
    simp [iNext] at this
  rw [sum_fin_eq_add_three iPrev i iNext hpi hpn hin _ fun j hjp hji hjn ↦ ?_]
  · have hi_ne0 : i.1 ≠ 0 := by omega
    have hKp : companionKBlocks P i iPrev = 1 := by
      have hcond : iPrev.1 + 1 = i.1 ∨ i.1 + 1 = iPrev.1 := Or.inl (by simp [iPrev]; omega)
      simp [hid, hcond]
    have hMp : companionMBlocks a P i iPrev = 0 := by simp [hpi.symm]
    have hKi : companionKBlocks P i i = 0 := by simp [hid]
    have hMi : companionMBlocks a P i i = (2 / a) • (1 : Matrix (Fin n) (Fin n) K) := by
      simp [hi_ne0, hid]
    have hKn : companionKBlocks P i iNext = 1 := by
      have hcond : iNext.1 + 1 = i.1 ∨ i.1 + 1 = iNext.1 := Or.inr rfl
      simp [hid, hcond]
    have hMn : companionMBlocks a P i iNext = 0 := by simp [hin]
    rw [hKp, hMp, hKi, hMi, hKn, hMn, smul_zero, sub_zero, zero_sub, Matrix.one_mulVec,
      Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  · have hK : companionKBlocks P i j = 0 := by
      have hjv1 : j.1 + 1 ≠ i.1 := fun h ↦ hjp (Fin.ext (by simp [iPrev]; omega))
      have hjv2 : i.1 + 1 ≠ j.1 := fun h ↦ hjn (Fin.ext (by simp [iNext]; omega))
      simp [hid, hjv1, hjv2]
    have hM : companionMBlocks a P i j = 0 := by simp [hji.symm]
    rw [hK, hM, smul_zero, sub_zero, Matrix.zero_mulVec, Pi.zero_apply]

private lemma companionPencil_mulVec_row_last {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K) (r : Fin n) :
    ((companionK P - μ • companionM a P) *ᵥ u) (⟨d - 1, by omega⟩, r) =
      (∑ j : Fin d, (P j.castSucc *ᵥ fun s ↦ u (j, s)) r) -
        (P (Fin.last d) *ᵥ fun s ↦ u (⟨d - 2, by omega⟩, s)) r +
        ((2 / a) * μ) * (P (Fin.last d) *ᵥ fun s ↦ u (⟨d - 1, by omega⟩, s)) r := by
  rw [companionPencil_mulVec_block_sum]
  let iLast : Fin d := ⟨d - 1, by omega⟩
  let iPrev : Fin d := ⟨d - 2, by omega⟩
  have hnot : ¬ iLast.1 + 1 < d := by simp [iLast]; omega
  have hne0 : iLast.1 ≠ 0 := by simp [iLast]; omega
  have hM (j : Fin d) :
      ((μ • companionMBlocks a P iLast j) *ᵥ fun s ↦ u (j, s)) r =
        if j = iLast then
          -((2 / a) * μ) * (P (Fin.last d) *ᵥ fun s ↦ u (iLast, s)) r
        else 0 := by
    by_cases hj : j = iLast
    · subst hj
      have hMj : companionMBlocks a P iLast iLast = (-(2 / a)) • P (Fin.last d) := by
        simp [hne0, hnot]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hMj, smul_smul, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring
    · have hMj : companionMBlocks a P iLast j = 0 := by simp [Ne.symm hj]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj), hMj, smul_zero, Matrix.zero_mulVec,
        Pi.zero_apply]
  have hK (j : Fin d) :
      (companionKBlocks P iLast j *ᵥ fun s ↦ u (j, s)) r =
        (P j.castSucc *ᵥ fun s ↦ u (j, s)) r -
          if j = iPrev then (P (Fin.last d) *ᵥ fun s ↦ u (iPrev, s)) r else 0 := by
    have hKj : companionKBlocks P iLast j =
        P j.castSucc - if j.1 + 2 = d then P (Fin.last d) else 0 := by
      simp [hnot]
    rw [hKj, Matrix.sub_mulVec, Pi.sub_apply]
    by_cases hj : j = iPrev
    · subst hj
      have hj2 : iPrev.1 + 2 = d := by simp [iPrev]; omega
      simp [hj2]
    · have hj2 : j.1 + 2 ≠ d := fun h ↦ hj (Fin.ext (by simp [iPrev]; omega))
      simp [hj, hj2]
  simp only [Matrix.sub_mulVec, Pi.sub_apply]
  trans (∑ j : Fin d, (companionKBlocks P iLast j *ᵥ fun s ↦ u (j, s)) r) -
      ∑ j : Fin d, ((μ • companionMBlocks a P iLast j) *ᵥ fun s ↦ u (j, s)) r
  · rw [Finset.sum_sub_distrib]
  · simp_rw [hK, hM, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    ring

/-- Applying the companion pencil $K - \mu M$ to the lifted vector `companionSol a μ x` yields
`companionRhs (chebMatrixPoly a P μ *ᵥ x)` when `2 ≤ d`. -/
theorem companionPencil_mulVec_companionSol {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (x : Fin n → K) :
    (companionK P - μ • companionM a P) *ᵥ companionSol a μ x =
      companionRhs (chebMatrixPoly a P μ *ᵥ x) := by
  ext ⟨i, r⟩
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, companionPencil_mulVec_row_zero hd]
    have hid : ¬ ((0 : ℕ) + 1 = d) := by omega
    simp only [companionRhs_apply, hid, ↓reduceIte, companionSol_apply, chebyshevTau_one,
      chebyshevTau_zero]
    ring
  · by_cases hid : i.1 + 1 < d
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      rw [companionPencil_mulVec_row_mid a P μ (companionSol a μ x) hi_pos hid r]
      simp only [companionRhs_apply, show ¬ (i.1 + 1 = d) by omega, ↓reduceIte,
        companionSol_apply]
      have hrec := chebyshevTau_succ_succ a (i.1 - 1) μ
      have h1 : i.1 - 1 + 2 = i.1 + 1 := by omega
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h1, h2] at hrec
      rw [hrec]
      ring
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi_eq, companionPencil_mulVec_row_last hd]
      have hid_eq : (⟨d - 1, by omega⟩ : Fin d).1 + 1 = d := by simp; omega
      simp only [companionRhs_apply, hid_eq, ↓reduceIte]
      have hmul (Q : Matrix (Fin n) (Fin n) K) (k : Fin d) :
          (Q *ᵥ fun s ↦ companionSol (d := d) a μ x (k, s)) r =
            chebyshevTau a k.1 μ * (Q *ᵥ x) r := by
        simp only [Matrix.mulVec, dotProduct, companionSol_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      have hsum :
          ∑ j : Fin d, (P j.castSucc *ᵥ fun s ↦ companionSol a μ x (j, s)) r =
            ∑ j : Fin d, chebyshevTau a j.1 μ * (P j.castSucc *ᵥ x) r :=
        Finset.sum_congr rfl fun j _ ↦ hmul (P j.castSucc) j
      rw [hsum, hmul (P (Fin.last d)) ⟨d - 2, by omega⟩, hmul (P (Fin.last d)) ⟨d - 1, by omega⟩]
      have hrec := chebyshevTau_succ_succ a (d - 2) μ
      have h2 : d - 2 + 2 = d := by omega
      have h1 : d - 2 + 1 = d - 1 := by omega
      rw [h2, h1] at hrec
      have hcomb :
          -(chebyshevTau a (d - 2) μ * (P (Fin.last d) *ᵥ x) r) +
              (2 / a) * μ * (chebyshevTau a (d - 1) μ * (P (Fin.last d) *ᵥ x) r) =
            chebyshevTau a d μ * (P (Fin.last d) *ᵥ x) r := by
        rw [hrec]
        ring
      rw [sub_eq_add_neg, add_assoc, hcomb]
      have hpoly :
          (chebMatrixPoly a P μ *ᵥ x) r =
            ∑ ℓ : Fin (d + 1), chebyshevTau a ℓ.1 μ * (P ℓ *ᵥ x) r := by
        rw [chebMatrixPoly_mulVec]
        simp [Finset.sum_apply]
      rw [hpoly, Fin.sum_univ_castSucc]
      rfl

/-- Vanishing of the first `d - 1` block rows of `(K - μ M) u` forces every block of `u` to satisfy
$u_\ell(\mu) = \tau_\ell(\mu) u_0(\mu)$ when `2 ≤ d`. -/
theorem eq_companionSol_of_firstRows {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K)
    (hrows : ∀ (i : Fin d) (r : Fin n), i.1 + 1 < d →
      ((companionK P - μ • companionM a P) *ᵥ u) (i, r) = 0) :
    u = companionSol a μ (fun r ↦ u (⟨0, by omega⟩, r)) := by
  have hstep : ∀ (ℓ : ℕ) (hℓ : ℓ < d) (r : Fin n),
      u (⟨ℓ, hℓ⟩, r) = chebyshevTau a ℓ μ * u (⟨0, by omega⟩, r) := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ r
      rcases ℓ with _ | _ | m
      · simp
      · have h0 := hrows ⟨0, by omega⟩ r (by simp; omega)
        rw [companionPencil_mulVec_row_zero hd] at h0
        rw [chebyshevTau_one, sub_eq_zero.mp h0]
      · have hm1 : m + 1 < d := by omega
        have hm0 : m < d := by omega
        have hmid := hrows ⟨m + 1, hm1⟩ r (by simp; omega)
        rw [companionPencil_mulVec_row_mid a P μ u (by simp) (by simp; omega) r] at hmid
        have ih1 := ih (m + 1) (by omega) hm1 r
        have ih0 := ih m (by omega) hm0 r
        have hsub : (⟨(⟨m + 1, hm1⟩ : Fin d).1 - 1, by omega⟩ : Fin d) = ⟨m, hm0⟩ := by
          ext; simp
        have hsucc : (⟨(⟨m + 1, hm1⟩ : Fin d).1 + 1, by omega⟩ : Fin d) = ⟨m + 2, hℓ⟩ := by
          ext; simp
        rw [hsub, hsucc] at hmid
        have hu : u (⟨m + 2, hℓ⟩, r) =
            (2 / a) * μ * u (⟨m + 1, hm1⟩, r) - u (⟨m, hm0⟩, r) := by
          linear_combination hmid
        rw [hu, ih1, ih0, chebyshevTau_succ_succ]
        ring
  ext ⟨i, r⟩
  simpa using hstep i.1 i.isLt r

/-- Characterization of all solutions to `(K - μ M) *ᵥ u = companionRhs b` for `2 ≤ d`. -/
theorem companionPencil_mulVec_eq_companionRhs_iff {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (u : Fin d × Fin n → K)
    (b : Fin n → K) :
    (companionK P - μ • companionM a P) *ᵥ u = companionRhs b ↔
      ∃ x : Fin n → K, chebMatrixPoly a P μ *ᵥ x = b ∧ u = companionSol a μ x := by
  constructor
  · intro hu
    have hrows : ∀ (i : Fin d) (r : Fin n), i.1 + 1 < d →
        ((companionK P - μ • companionM a P) *ᵥ u) (i, r) = 0 := by
      intro i r hid
      have h := congr_fun hu (i, r)
      simpa [companionRhs_apply, show ¬ (i.1 + 1 = d) by omega] using h
    let x : Fin n → K := fun r ↦ u (⟨0, by omega⟩, r)
    have hsol : u = companionSol a μ x := eq_companionSol_of_firstRows hd a P μ u hrows
    refine ⟨x, ?_, hsol⟩
    have hlast := companionPencil_mulVec_companionSol hd a P μ x
    rw [← hsol, hu] at hlast
    ext r
    have hr := congr_fun hlast (⟨d - 1, by omega⟩, r)
    have hid_eq : (⟨d - 1, by omega⟩ : Fin d).1 + 1 = d := by simp; omega
    simpa [companionRhs_apply, hid_eq] using hr.symm
  · rintro ⟨x, hx, rfl⟩
    rw [companionPencil_mulVec_companionSol hd a P μ x, hx]

/-- Equivalence of unique solvability: if $P(\mu) \tilde{x} = b$ has a unique solution
$\tilde{x}$ (with `2 ≤ d`), then $(K - \mu M) u = \tilde{b}$ has a unique solution,
explicitly given by $u_\ell = \tau_\ell(\mu) \tilde{x}$. -/
theorem existsUnique_companionPencil_mulVec_eq_companionRhs {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (b : Fin n → K)
    (hx : ∃! x : Fin n → K, chebMatrixPoly a P μ *ᵥ x = b) :
    ∃! u : Fin d × Fin n → K,
      (companionK P - μ • companionM a P) *ᵥ u = companionRhs b ∧
        ∃ x : Fin n → K, chebMatrixPoly a P μ *ᵥ x = b ∧ u = companionSol a μ x := by
  obtain ⟨x₀, hx₀, hx_uniq⟩ := hx
  refine ⟨companionSol a μ x₀, ⟨?_, ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
  · exact (companionPencil_mulVec_eq_companionRhs_iff hd a P μ _ b).mpr ⟨x₀, hx₀, rfl⟩
  · rintro u ⟨hu, -⟩
    obtain ⟨x, hx_eq, rfl⟩ := (companionPencil_mulVec_eq_companionRhs_iff hd a P μ u b).mp hu
    rw [hx_uniq x hx_eq]

/-- Nonsingularity equivalence: for $d \ge 2$, the $dn \times dn$ companion pencil
$K - \mu M$ is invertible if and only if $P(\mu)$ is invertible. -/
theorem isUnit_companionPencil_iff_isUnit_chebMatrixPoly {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) :
    IsUnit (companionK P - μ • companionM a P) ↔ IsUnit (chebMatrixPoly a P μ) := by
  classical
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj x y hxy
    have hdiff : chebMatrixPoly a P μ *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hsol := companionPencil_mulVec_companionSol hd a P μ (x - y)
    rw [hdiff, companionRhs_zero, ← Matrix.mulVec_zero (companionK P - μ • companionM a P)] at hsol
    have hu0 := hinj hsol
    ext r
    have h0 := congr_fun hu0 (⟨0, by omega⟩, r)
    simp only [companionSol_apply, chebyshevTau_zero, one_mul, Pi.zero_apply] at h0
    exact sub_eq_zero.mp h0
  · intro hinj u v huv
    have hdiff : (companionK P - μ • companionM a P) *ᵥ (u - v) = companionRhs 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self, companionRhs_zero]
    obtain ⟨x, hx, hsol⟩ :=
      (companionPencil_mulVec_eq_companionRhs_iff hd a P μ (u - v) 0).mp hdiff
    have hx0 : x = 0 := hinj (by simpa [Matrix.mulVec_zero] using hx)
    rw [hx0, companionSol_zero_vec] at hsol
    exact sub_eq_zero.mp hsol

/-- Shifted right-preconditioned matrix identity
$(K - \mu M)(K - \sigma M)^{-1} = I + (-\mu + \sigma) M (K - \sigma M)^{-1}$. -/
theorem rightPrecond_mul_eq {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P)) :
    (companionK P - μ • companionM a P) * (companionK P - σ • companionM a P)⁻¹ =
      (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
        (-μ + σ) • (companionM a P * (companionK P - σ • companionM a P)⁻¹) := by
  classical
  have hsplit : companionK P - μ • companionM a P =
      (companionK P - σ • companionM a P) + (-μ + σ) • companionM a P := by
    rw [add_smul, neg_smul]
    abel
  have hdet : IsUnit (companionK P - σ • companionM a P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hσ
  rw [hsplit, Matrix.add_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul]

/-- Equivalence between the companion system $(K - \mu M) u = \tilde{b}$ and the shifted
right-preconditioned system $(I + (-\mu + \sigma) M (K - \sigma M)^{-1}) \tilde{u} = \tilde{b}$
under $\tilde{u} = (K - \sigma M) u$. -/
theorem rightPrecond_mulVec_iff {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K)
    (hσ : IsUnit (companionK P - σ • companionM a P))
    (u uTilde : Fin d × Fin n → K) (b : Fin n → K)
    (huTilde : uTilde = (companionK P - σ • companionM a P) *ᵥ u) :
    (companionK P - μ • companionM a P) *ᵥ u = companionRhs b ↔
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
          (-μ + σ) • (companionM a P * (companionK P - σ • companionM a P)⁻¹)) *ᵥ uTilde =
        companionRhs b := by
  classical
  have hdet : IsUnit (companionK P - σ • companionM a P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hσ
  rw [← rightPrecond_mul_eq a P μ σ hσ, huTilde, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Scaled shifted operator identity for `μ ≠ σ`:
$(-\mu + \sigma)\bigl(\frac{1}{-\mu + \sigma} I + M(K - \sigma M)^{-1}\bigr)
= (K - \mu M)(K - \sigma M)^{-1}$. -/
theorem rightPrecond_scaled_eq {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ σ : K} (hμσ : μ ≠ σ)
    (hσ : IsUnit (companionK P - σ • companionM a P)) :
    (-μ + σ) • ((1 / (-μ + σ)) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
        companionM a P * (companionK P - σ • companionM a P)⁻¹) =
      (companionK P - μ • companionM a P) * (companionK P - σ • companionM a P)⁻¹ := by
  have hne : -μ + σ ≠ 0 := fun h ↦ hμσ (by linear_combination -h)
  rw [smul_add, smul_smul, mul_one_div_cancel hne, one_smul, ← rightPrecond_mul_eq a P μ σ hσ]

/-- Unique solvability of the right-preconditioned shifted system when $P(\mu)$ and $K - \sigma M$
are nonsingular (with `2 ≤ d`), recovering
$u(\mu) = (K - \sigma M)^{-1} \tilde{u}(\mu) = \tau(\mu) \otimes x$. -/
theorem existsUnique_rightPrecond_mulVec_eq_companionRhs {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ σ : K) (b : Fin n → K)
    (hμ : IsUnit (chebMatrixPoly a P μ))
    (hσ : IsUnit (companionK P - σ • companionM a P)) :
    ∃! uTilde : Fin d × Fin n → K,
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) +
          (-μ + σ) • (companionM a P * (companionK P - σ • companionM a P)⁻¹)) *ᵥ uTilde =
        companionRhs b ∧
        ∃ x : Fin n → K, chebMatrixPoly a P μ *ᵥ x = b ∧
          (companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde = companionSol a μ x := by
  classical
  have hμ_det : IsUnit (chebMatrixPoly a P μ).det := (Matrix.isUnit_iff_isUnit_det _).mp hμ
  have hσ_det : IsUnit (companionK P - σ • companionM a P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hσ
  let x₀ : Fin n → K := (chebMatrixPoly a P μ)⁻¹ *ᵥ b
  have hx₀ : chebMatrixPoly a P μ *ᵥ x₀ = b := by
    dsimp [x₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hμ_det, Matrix.one_mulVec]
  let u₀ : Fin d × Fin n → K := companionSol a μ x₀
  let uTilde₀ : Fin d × Fin n → K := (companionK P - σ • companionM a P) *ᵥ u₀
  have hu₀_rec : (companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde₀ = u₀ := by
    dsimp [uTilde₀]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hσ_det, Matrix.one_mulVec]
  refine ⟨uTilde₀, ⟨?_, ⟨x₀, hx₀, hu₀_rec⟩⟩, ?_⟩
  · exact (rightPrecond_mulVec_iff a P μ σ hσ u₀ uTilde₀ b rfl).mp
      ((companionPencil_mulVec_eq_companionRhs_iff hd a P μ u₀ b).mpr ⟨x₀, hx₀, rfl⟩)
  · rintro uTilde ⟨huTilde, -⟩
    let u : Fin d × Fin n → K := (companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde
    have hu_eq : uTilde = (companionK P - σ • companionM a P) *ᵥ u := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hσ_det, Matrix.one_mulVec]
    have hcomp := (rightPrecond_mulVec_iff a P μ σ hσ u uTilde b hu_eq).mpr huTilde
    obtain ⟨x, hx, hsol⟩ :=
      (companionPencil_mulVec_eq_companionRhs_iff hd a P μ u b).mp hcomp
    have hx_eq : x = x₀ := by
      calc
        x = (chebMatrixPoly a P μ)⁻¹ *ᵥ (chebMatrixPoly a P μ *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hμ_det, Matrix.one_mulVec]
        _ = x₀ := by rw [hx]
    have hu_eq_u₀ : u = u₀ := by rw [hsol, hx_eq]
    rw [hu_eq, hu_eq_u₀]

/-- Left-preconditioned matrix identity $K^{-1} (K - \mu M) = I - \mu K^{-1} M$ when $K$ is
invertible. -/
theorem leftPrecond_mul_eq {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K)
    (hK : IsUnit (companionK P)) :
    (companionK P)⁻¹ * (companionK P - μ • companionM a P) =
      (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
        μ • ((companionK P)⁻¹ * companionM a P) := by
  classical
  have hdet : IsUnit (companionK P).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_smul]

/-- Equivalence between $(K - \mu M) u = \tilde{b}$ and the left-preconditioned system
$(I - \mu K^{-1} M) u = K^{-1} \tilde{b}$ when $K$ is invertible. -/
theorem leftPrecond_mulVec_iff {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K)
    (hK : IsUnit (companionK P)) (u : Fin d × Fin n → K) (b : Fin n → K) :
    (companionK P - μ • companionM a P) *ᵥ u = companionRhs b ↔
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
          μ • ((companionK P)⁻¹ * companionM a P)) *ᵥ u =
        (companionK P)⁻¹ *ᵥ companionRhs b := by
  classical
  have hdet : IsUnit (companionK P).det := (Matrix.isUnit_iff_isUnit_det _).mp hK
  rw [← leftPrecond_mul_eq a P μ hK, ← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [h]
  · intro h
    have hmul := congrArg (companionK P *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at hmul

/-- Scaled left-preconditioned identity for `μ ≠ 0`:
$\mu \bigl(\frac{1}{\mu} I - K^{-1} M\bigr) = I - \mu K^{-1} M$. -/
theorem leftPrecond_scaled_eq {d n : ℕ} (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) {μ : K} (hμ : μ ≠ 0) :
    μ • ((1 / μ) • (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
        (companionK P)⁻¹ * companionM a P) =
      (1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
        μ • ((companionK P)⁻¹ * companionM a P) := by
  rw [smul_sub, smul_smul, mul_one_div_cancel hμ, one_smul]

/-- Unique solvability of the left-preconditioned system when $P(\mu)$ and $P(0)$ (equivalently
$K$) are invertible, with `2 ≤ d`. -/
theorem existsUnique_leftPrecond_mulVec_eq {d n : ℕ} (hd : 2 ≤ d) (a : K)
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) K) (μ : K) (b : Fin n → K)
    (hμ : IsUnit (chebMatrixPoly a P μ)) (h0 : IsUnit (chebMatrixPoly a P 0)) :
    ∃! u : Fin d × Fin n → K,
      ((1 : Matrix (Fin d × Fin n) (Fin d × Fin n) K) -
          μ • ((companionK P)⁻¹ * companionM a P)) *ᵥ u =
        (companionK P)⁻¹ *ᵥ companionRhs b ∧
        ∃ x : Fin n → K, chebMatrixPoly a P μ *ᵥ x = b ∧ u = companionSol a μ x := by
  classical
  have hK : IsUnit (companionK P) := by
    have hK0 := (isUnit_companionPencil_iff_isUnit_chebMatrixPoly hd a P 0).mpr h0
    simpa using hK0
  have hμ_det : IsUnit (chebMatrixPoly a P μ).det := (Matrix.isUnit_iff_isUnit_det _).mp hμ
  let x₀ : Fin n → K := (chebMatrixPoly a P μ)⁻¹ *ᵥ b
  have hx₀ : chebMatrixPoly a P μ *ᵥ x₀ = b := by
    dsimp [x₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hμ_det, Matrix.one_mulVec]
  refine ⟨companionSol a μ x₀, ⟨?_, ⟨x₀, hx₀, rfl⟩⟩, ?_⟩
  · exact (leftPrecond_mulVec_iff a P μ hK _ b).mp
      ((companionPencil_mulVec_eq_companionRhs_iff hd a P μ _ b).mpr ⟨x₀, hx₀, rfl⟩)
  · rintro u ⟨hu, -⟩
    have hcomp := (leftPrecond_mulVec_iff a P μ hK u b).mpr hu
    obtain ⟨x, hx, rfl⟩ := (companionPencil_mulVec_eq_companionRhs_iff hd a P μ u b).mp hcomp
    have hx_eq : x = x₀ := by
      calc
        x = (chebMatrixPoly a P μ)⁻¹ *ᵥ (chebMatrixPoly a P μ *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hμ_det, Matrix.one_mulVec]
        _ = x₀ := by rw [hx]
    rw [hx_eq]

end LinearizationTheorems

/-! ### Concrete Non-Degenerate Witness (`d = 3`, `n = 2`, `ℝ`) -/

section NonDegenerateWitness

private def witnessP (ℓ : Fin 4) : Matrix (Fin 2) (Fin 2) ℝ :=
  if ℓ.1 = 0 then
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 4 else 1) else (if j = 0 then 0 else 4)
  else if ℓ.1 = 1 then Matrix.of fun i j ↦ if i = j then 0 else 2
  else if ℓ.1 = 2 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 2
  else Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1

private lemma chebyshevTau_witness_one (ℓ : ℕ) (hℓ : ℓ ≤ 3) :
    chebyshevTau (2 : ℝ) ℓ 1 =
      match ℓ with
      | 0 => 1
      | 1 => 1 / 2
      | 2 => -1 / 2
      | _ => -1 := by
  rcases ℓ with _ | _ | _ | _ | k
  · simp
  · simp
  · rw [chebyshevTau_two]; norm_num
  · rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num
  · omega

private lemma chebyshevTau_witness_half (ℓ : ℕ) (hℓ : ℓ ≤ 3) :
    chebyshevTau (2 : ℝ) ℓ (1 / 2) =
      match ℓ with
      | 0 => 1
      | 1 => 1 / 4
      | 2 => -7 / 8
      | _ => -11 / 16 := by
  rcases ℓ with _ | _ | _ | _ | k
  · simp
  · simp; norm_num
  · rw [chebyshevTau_two]; norm_num
  · rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num
  · omega

private lemma chebyshevTau_witness_zero (ℓ : ℕ) (hℓ : ℓ ≤ 3) :
    chebyshevTau (2 : ℝ) ℓ 0 =
      match ℓ with
      | 0 => 1
      | 1 => 0
      | 2 => -1
      | _ => 0 := by
  rcases ℓ with _ | _ | _ | _ | k
  · simp
  · simp
  · rw [chebyshevTau_two]; norm_num
  · rw [chebyshevTau_succ_succ, chebyshevTau_two, chebyshevTau_one]; norm_num
  · omega

private lemma chebMatrixPoly_witness_apply (μ : ℝ) (r s : Fin 2) :
    chebMatrixPoly 2 witnessP μ r s =
      chebyshevTau 2 0 μ * witnessP 0 r s + chebyshevTau 2 1 μ * witnessP 1 r s +
        chebyshevTau 2 2 μ * witnessP 2 r s + chebyshevTau 2 3 μ * witnessP 3 r s := by
  rw [chebMatrixPoly_apply, Fin.sum_univ_four]
  simp [add_assoc]

private lemma det_witnessP_one : (chebMatrixPoly 2 witnessP 1).det = 4 := by
  rw [Matrix.det_fin_two, chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebyshevTau_witness_one 0 (by omega), chebyshevTau_witness_one 1 (by omega),
    chebyshevTau_witness_one 2 (by omega), chebyshevTau_witness_one 3 (by omega)]
  simp [witnessP]
  norm_num

private lemma det_witnessP_half : (chebMatrixPoly 2 witnessP (1 / 2)).det = 885 / 256 := by
  rw [Matrix.det_fin_two, chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebyshevTau_witness_half 0 (by omega), chebyshevTau_witness_half 1 (by omega),
    chebyshevTau_witness_half 2 (by omega), chebyshevTau_witness_half 3 (by omega)]
  simp [witnessP]
  norm_num

private lemma det_witnessP_zero : (chebMatrixPoly 2 witnessP 0).det = 6 := by
  rw [Matrix.det_fin_two, chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebMatrixPoly_witness_apply, chebMatrixPoly_witness_apply,
    chebyshevTau_witness_zero 0 (by omega), chebyshevTau_witness_zero 1 (by omega),
    chebyshevTau_witness_zero 2 (by omega), chebyshevTau_witness_zero 3 (by omega)]
  simp [witnessP]
  norm_num

private lemma isUnit_witnessP_one : IsUnit (chebMatrixPoly 2 witnessP 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_witnessP_one]
  norm_num

private lemma isUnit_witnessP_half : IsUnit (chebMatrixPoly 2 witnessP (1 / 2)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_witnessP_half]
  norm_num

/-- Intended-domain non-vacuity witness on `Fin 3 × Fin 2` over `ℝ`: with `a = 2`, `μ = 1`,
`σ = 1/2`, and non-diagonal non-zero coefficients `P_0, P_1, P_2, P_3`, all standing hypotheses of
the Chebyshev companion linearization and preconditioned reformulations are simultaneously
satisfied, `P` is a genuine Chebyshev interpolant at the three Chebyshev nodes in `(-2, 2)`, and
both the unpreconditioned and shifted right-preconditioned systems possess unique solutions. -/
theorem exists_nondegenerate_chebyshev_linearization_witness :
    ∃ (a μ σ : ℝ) (P : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      0 < a ∧ μ ≠ σ ∧ μ ≠ 0 ∧ P (Fin.last 3) ≠ 0 ∧
        IsChebyshevInterpolant a (chebMatrixPoly a P) P (chebyshevNode a 3) ∧
        (∀ j : Fin 3, chebyshevNode a 3 j ∈ Set.Ioo (-a) a) ∧
        IsUnit (chebMatrixPoly a P μ) ∧
        IsUnit (chebMatrixPoly a P 0) ∧
        IsUnit (companionK P - σ • companionM a P) ∧
        IsUnit (companionK P - μ • companionM a P) ∧
        (∃! u : Fin 3 × Fin 2 → ℝ,
          (companionK P - μ • companionM a P) *ᵥ u = companionRhs b ∧
            ∃ x : Fin 2 → ℝ, chebMatrixPoly a P μ *ᵥ x = b ∧ u = companionSol a μ x) ∧
        (∃! uTilde : Fin 3 × Fin 2 → ℝ,
          ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) +
              (-μ + σ) • (companionM a P * (companionK P - σ • companionM a P)⁻¹)) *ᵥ uTilde =
            companionRhs b ∧
            ∃ x : Fin 2 → ℝ, chebMatrixPoly a P μ *ᵥ x = b ∧
              (companionK P - σ • companionM a P)⁻¹ *ᵥ uTilde = companionSol a μ x) := by
  refine ⟨2, 1, 1 / 2, witnessP, ![3, 2], by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [witnessP] at h00
  · refine ⟨fun j ↦ chebyshevTau_chebyshevNode (by norm_num) (by omega) j,
      chebyshevNode_injective (by norm_num) 3, fun _ ↦ rfl⟩
  · exact fun j ↦ chebyshevNode_mem_Ioo (by norm_num) (by omega) j
  · exact isUnit_witnessP_one
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_witnessP_zero]
    norm_num
  · rw [isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega)]
    exact isUnit_witnessP_half
  · rw [isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega)]
    exact isUnit_witnessP_one
  · have hμ_det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_witnessP_one
    have hx : ∃! x : Fin 2 → ℝ, chebMatrixPoly 2 witnessP 1 *ᵥ x = ![3, 2] := by
      refine ⟨(chebMatrixPoly 2 witnessP 1)⁻¹ *ᵥ ![3, 2], ?_, fun x hx ↦ ?_⟩
      · change chebMatrixPoly 2 witnessP 1 *ᵥ ((chebMatrixPoly 2 witnessP 1)⁻¹ *ᵥ ![3, 2]) =
          ![3, 2]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hμ_det, Matrix.one_mulVec]
      · dsimp only at hx
        rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hμ_det, Matrix.one_mulVec]
    exact existsUnique_companionPencil_mulVec_eq_companionRhs (by omega) 2 witnessP 1 ![3, 2] hx
  · have hσ_unit : IsUnit (companionK witnessP - (1 / 2 : ℝ) • companionM 2 witnessP) := by
      rw [isUnit_companionPencil_iff_isUnit_chebMatrixPoly (by omega)]
      exact isUnit_witnessP_half
    exact existsUnique_rightPrecond_mulVec_eq_companionRhs (by omega) 2 witnessP 1 (1 / 2) ![3, 2]
      isUnit_witnessP_one hσ_unit

end NonDegenerateWitness

end Papers.arxiv_2212_04295
