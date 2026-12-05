module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroLebesgue
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroRates
public import Papers.arxiv_2211_09914.Basic

import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroSharpness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Lagrange–Chebyshev Interpolation on `[0, 1/2]`

This module formalizes Section 4.1 (*The Lagrange-Chebychev interpolation*) of Mireles James,
Motta, and Naudot (*State dependent delay maps: numerical algorithms and dynamics of projections*,
`arXiv:2211.09914`):
1. The $q$-point Chebyshev nodes $u_k = \cos\bigl(\frac{2k+1}{2q}\pi\bigr)$ on $[-1, 1]$ and
   their rescaled counterparts $t_k = (u_k + 1)/4$ on $[0, 1/2]$, the pullback
   $\hat h(u) = h((u + 1)/4)$, the discrete Chebyshev cosine coefficients $c_j(h)$, the degree
   $\le q - 1$ polynomial $P_q(\hat h)(u) = \sum_{j=0}^{q-1} c_j T_j(u)$, and the continuous
   linear Lagrange–Chebyshev interpolation operator $\mathcal{L}_q(h)(t) = P_q(\hat h)(4t - 1)$
   on $C([0, 1/2], \mathbb{R})$, together with its exact algebraic equivalence with nodal
   interpolation `Polynomial.Chebyshev.affineChebyshevZeroProjector`.
2. The trigonometric quantity $\mu_q = \frac{1}{\pi} \sum_{j=0}^{q-1} \cot\frac{(j+1/2)\pi}{2q}$,
   its exact factor-$q/\pi$ relation to the endpoint Lebesgue value
   `Polynomial.Chebyshev.chebyshevZeroEndpoint q`, and logarithmic bounds and $q \to \infty$
   asymptotics.
3. The rescaled derivative identity $|\hat g|_1 = |g|_1 / 4$, the repaired uniform Lipschitz
   interpolation error estimates (Lemma 1), uniform convergence $\mathcal{L}_q(g) \to g$, the
   geometric convergence rate for analytic functions on Bernstein ellipses, and the repaired
   uniform threshold corollary (Corollary 1, under $K_0 > 0$).

## Main declarations

* `Papers.arxiv_2211_09914.chebyshevNodeUnit`, `Papers.arxiv_2211_09914.chebyshevHalfNode`,
  `Papers.arxiv_2211_09914.chebyshevPullback`, `Papers.arxiv_2211_09914.chebyshevCoeffHalf`,
  `Papers.arxiv_2211_09914.chebyshevUnitPoly`, `Papers.arxiv_2211_09914.chebyshevInterpPoly`,
  `Papers.arxiv_2211_09914.chebyshevInterpOp`,
  `Papers.arxiv_2211_09914.chebyshevInterpOp_apply_eq_cosExpansion`: discrete cosine expansion
  and nodal Lagrange–Chebyshev interpolation operator $\mathcal{L}_q$ on $[0, 1/2]$.
* `Papers.arxiv_2211_09914.muChebyshev`,
  `Papers.arxiv_2211_09914.muChebyshev_eq_mul_chebyshevZeroEndpoint`,
  `Papers.arxiv_2211_09914.tendsto_one_add_chebyshevZeroEndpoint_div_four_mul_atTop`:
  trigonometric cotangent sum $\mu_q$, comparison with the true endpoint Lebesgue constant, and
  asymptotic decay.
* `Papers.arxiv_2211_09914.derivSupNorm_chebyshevPullback`,
  `Papers.arxiv_2211_09914.lemma_1_chebyshev_interp_error_lebesgue`,
  `Papers.arxiv_2211_09914.lemma_1_chebyshev_interp_error_endpoint`,
  `Papers.arxiv_2211_09914.lemma_1_chebyshev_interp_error_log`,
  `Papers.arxiv_2211_09914.exists_mem_C0LSet_chebyshevInterpOp_gap`,
  `Papers.arxiv_2211_09914.corollary_1_uniform_bound`: repaired Lemma 1, sharpness of the
  Jackson constant, and repaired Corollary 1 under standard Lean axioms.

## Source correspondence

`vn_fm_jmj_arch.tex`:
* Section 4.1 (`\subsection{The Lagrange-Chebychev interpolation}`, lines 1087–1149):
  `chebyshevNodeUnit`, `chebyshevHalfNode`, `chebyshevPullback`, `eval_T_eq_cos_arccos`,
  `chebyshevCoeffHalf`, `polySubspaceHalf`, `chebyshevUnitPoly`, `chebyshevInterpPoly`,
  `chebyshevInterpOp`, `chebyshevInterpOp_apply_eq_cosExpansion`.
* Lemma 1 and Eqs. `\eqref{bdbis}`, `\eqref{mu}` (lines 1153–1294):
  `muChebyshev`, `muChebyshev_eq_mul_chebyshevZeroEndpoint`, `derivSupNorm_chebyshevPullback`,
  `lemma_1_chebyshev_interp_error_lebesgue`, `lemma_1_chebyshev_interp_error_endpoint`,
  `lemma_1_chebyshev_interp_error_C0LSet`, `lemma_1_chebyshev_interp_error_log`,
  `tendsto_chebyshevInterpOp_of_mem_C0LSet`, `norm_chebyshevInterpOp_sub_le_of_analytic`.
* Corollary 1 (`\label{1111}`, lines 1296–1316): `corollary_1_uniform_bound`,
  `exists_chebyshevInterpOp_error_le`.

## Formalization Notes

1. **Polynomial degree convention**: Line 1094 writes "degree less than $q - 1$" for
   $\mathbf{P}_q[t]$, whereas line 1111 defines $P_q(\hat h)(u) = \sum_{j=0}^{q-1} c_j T_j(u)$
   (and line 1850 writes "degree equal or less than $q - 1$"), which has degree $\le q - 1$.
2. **Prefactor and Jackson constant in Lemma 1**: Line 1181 writes a prefactor $\frac{1}{\pi}$ in
   $\mu_q = \frac{1}{\pi}\sum_{j=0}^{q-1}\cot\bigl(\frac{(j+1/2)\pi}{2q}\bigr)$ instead of the
   Mason–Handscomb prefactor $\frac{1}{q}$ (`Polynomial.Chebyshev.chebyshevZeroEndpoint q`), so
   the literal $\mu_q$ satisfies $\mu_q = \frac{q}{\pi}\Lambda_q(1)$ and
   $\frac{1 + \mu_q}{4q} \to +\infty$ as $q \to \infty$
   (`tendsto_one_add_muChebyshev_div_four_mul_atTop_atTop`). Moreover, line 1219 omits the
   Jackson constant $C_{\mathrm{J}} > 1$ in Jackson's theorem: even with the corrected endpoint
   Lebesgue value $\Lambda_q(1)$, the factor-$1$ bound fails for smooth functions
   (`exists_mem_C0LSet_chebyshevInterpOp_gap`). Restoring the Jackson factor yields the sharp
   $O(\log(q)/q) \cdot L$ bounds (`lemma_1_chebyshev_interp_error_lebesgue`,
   `lemma_1_chebyshev_interp_error_endpoint`, `lemma_1_chebyshev_interp_error_C0LSet`,
   `lemma_1_chebyshev_interp_error_log`).
3. **Positivity of $K_0$ in Corollary 1**: Corollary 1 omits the hypothesis
   $K_0 > 0$ (which fails when $F \equiv 0$, i.e., $K_0 = 0$, as witnessed for every $L > 0$ and
   $q \ge 1$ by `exists_mem_C0LSet_norm_chebyshevInterpOp_sub_pos`). Under $K_0 > 0$, Corollary 1
   holds for all $L > 0$ (`corollary_1_uniform_bound`).
-/

public section

open Filter Set Topology
open scoped Polynomial Real Pointwise

namespace Papers.arxiv_2211_09914

/-! ### Chebyshev nodes, pullback, discrete cosine expansion, and $\mathcal{L}_q$ on `[0, 1/2]` -/

/-- First-kind Chebyshev node $u_k = \cos\bigl(\frac{2k + 1}{2q}\pi\bigr)$ on $[-1, 1]$
($k \in \mathrm{Fin}\,q$). -/
noncomputable def chebyshevNodeUnit (q : ℕ) (k : Fin q) : ℝ :=
  Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (q : ℝ)))

/-- Unfolding of `chebyshevNodeUnit`. -/
theorem chebyshevNodeUnit_def (q : ℕ) (k : Fin q) :
    chebyshevNodeUnit q k = Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (q : ℝ))) := by
  rfl

/-- Pointwise evaluation of `chebyshevNodeUnit`. -/
@[simp, grind =]
theorem chebyshevNodeUnit_apply (q : ℕ) (k : Fin q) :
    chebyshevNodeUnit q k = Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (q : ℝ))) := by
  rfl

/-- Every Chebyshev node `chebyshevNodeUnit q k` lies in `[-1, 1]`. -/
theorem chebyshevNodeUnit_mem_Icc (q : ℕ) (k : Fin q) :
    chebyshevNodeUnit q k ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For `q = n + 1`, `chebyshevNodeUnit (n + 1)` coincides with
`Polynomial.Chebyshev.chebyshevZeroNode n`. -/
theorem chebyshevNodeUnit_succ_eq (n : ℕ) (k : Fin (n + 1)) :
    chebyshevNodeUnit (n + 1) k = Polynomial.Chebyshev.chebyshevZeroNode n k := by
  rw [chebyshevNodeUnit_def, Polynomial.Chebyshev.chebyshevZeroNode_def]
  push_cast
  rfl

/-- Rescaled Chebyshev node $t_k = (u_k + 1) / 4$ on $[0, 1/2]$ ($k \in \mathrm{Fin}\,q$). -/
noncomputable def chebyshevHalfNode (q : ℕ) (k : Fin q) : ℝ :=
  (chebyshevNodeUnit q k + 1) / 4

/-- Unfolding of `chebyshevHalfNode`. -/
theorem chebyshevHalfNode_def (q : ℕ) (k : Fin q) :
    chebyshevHalfNode q k = (chebyshevNodeUnit q k + 1) / 4 := by
  rfl

/-- Pointwise evaluation of `chebyshevHalfNode`. -/
@[simp, grind =]
theorem chebyshevHalfNode_apply (q : ℕ) (k : Fin q) :
    chebyshevHalfNode q k = (chebyshevNodeUnit q k + 1) / 4 := by
  rfl

/-- Every rescaled Chebyshev node `chebyshevHalfNode q k` lies in `[0, 1/2]`. -/
theorem chebyshevHalfNode_mem_Icc (q : ℕ) (k : Fin q) :
    chebyshevHalfNode q k ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hu := chebyshevNodeUnit_mem_Icc q k
  rw [chebyshevHalfNode_def]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- For `q = n + 1`, `chebyshevHalfNode (n + 1)` coincides with
`Polynomial.Chebyshev.affineChebyshevZeroNode 0 (1 / 2) n`. -/
theorem chebyshevHalfNode_succ_eq (n : ℕ) (k : Fin (n + 1)) :
    chebyshevHalfNode (n + 1) k =
      Polynomial.Chebyshev.affineChebyshevZeroNode 0 (1 / 2) n k := by
  rw [chebyshevHalfNode_def, chebyshevNodeUnit_succ_eq,
    Polynomial.Chebyshev.affineChebyshevZeroNode_def]
  ring

/-- The rescaled Chebyshev nodes `chebyshevHalfNode q` are pairwise distinct. -/
theorem injective_chebyshevHalfNode (q : ℕ) : Function.Injective (chebyshevHalfNode q) := by
  rcases q with _ | n
  · intro k; exact Fin.elim0 k
  · intro i j hij
    rw [chebyshevHalfNode_succ_eq, chebyshevHalfNode_succ_eq] at hij
    exact Polynomial.Chebyshev.injective_affineChebyshevZeroNode
      (by norm_num : (0 : ℝ) < 1 / 2) n hij

/-- Linear isometric pullback $\hat h(u) = h((u + 1) / 4)$ from $C([0, 1/2], \mathbb{R})$ to
$C([-1, 1], \mathbb{R})$. -/
noncomputable def chebyshevPullback :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) ≃ₗᵢ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num)

/-- Unfolding of `chebyshevPullback`. -/
theorem chebyshevPullback_def :
    chebyshevPullback = Polynomial.Chebyshev.affinePullbackEquiv 0 (1 / 2) (by norm_num) := by
  rfl

/-- Pointwise formula $\hat h(u) = h((u + 1) / 4)$ for `chebyshevPullback`. -/
@[simp, grind =]
theorem chebyshevPullback_apply (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (u : Set.Icc (-1 : ℝ) 1) :
    chebyshevPullback h u =
      h ⟨(u.1 + 1) / 4, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩ := by
  rw [chebyshevPullback_def, Polynomial.Chebyshev.affinePullbackEquiv_apply]
  congr 1
  ext
  ring

/-- Pointwise formula $(P)(4t - 1)$ for the inverse pullback `chebyshevPullback.symm`. -/
@[simp, grind =]
theorem chebyshevPullback_symm_apply (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    chebyshevPullback.symm f t =
      f ⟨4 * t.1 - 1, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by
  have hu : (4 * t.1 - 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h1 := chebyshevPullback_apply (chebyshevPullback.symm f) ⟨4 * t.1 - 1, hu⟩
  rw [chebyshevPullback.apply_symm_apply] at h1
  refine Eq.trans ?_ h1.symm
  congr 1
  ext
  ring

/-- Trigonometric characterization $T_j(u) = \cos(j \arccos u)$ on $[-1, 1]$. -/
theorem eval_T_eq_cos_arccos (j : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (Polynomial.Chebyshev.T ℝ j).eval u = Real.cos ((j : ℝ) * Real.arccos u) := by
  conv_lhs => rw [← Real.cos_arccos hu.1 hu.2]
  simp

/-- Discrete Chebyshev cosine coefficient $c_j(h)$ associated to $h \in C([0, 1/2], \mathbb{R})$
at the $q$ Chebyshev nodes (`0` when `q = 0`). -/
noncomputable def chebyshevCoeffHalf (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (j : ℕ) : ℝ :=
  if j = 0 then
    (1 / (q : ℝ)) *
      ∑ k : Fin q, chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩
  else
    (2 / (q : ℝ)) *
      ∑ k : Fin q,
        chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩ *
          (Polynomial.Chebyshev.T ℝ j).eval (chebyshevNodeUnit q k)

/-- Unfolding of `chebyshevCoeffHalf`. -/
theorem chebyshevCoeffHalf_def (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (j : ℕ) :
    chebyshevCoeffHalf q h j =
      if j = 0 then
        (1 / (q : ℝ)) *
          ∑ k : Fin q, chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩
      else
        (2 / (q : ℝ)) *
          ∑ k : Fin q,
            chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩ *
              (Polynomial.Chebyshev.T ℝ j).eval (chebyshevNodeUnit q k) := by
  rfl

/-- Zeroth discrete Chebyshev coefficient $c_0(h) = \frac{1}{q} \sum_{k=0}^{q-1} \hat h(u_k)$. -/
@[simp, grind =]
theorem chebyshevCoeffHalf_zero_index (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevCoeffHalf q h 0 =
      (1 / (q : ℝ)) *
        ∑ k : Fin q,
          chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩ := by
  simp [chebyshevCoeffHalf]

/-- Positive-index discrete Chebyshev coefficient
$c_{j+1}(h) = \frac{2}{q} \sum_{k=0}^{q-1} \hat h(u_k) T_{j+1}(u_k)$. -/
@[simp, grind =]
theorem chebyshevCoeffHalf_succ_index (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (j : ℕ) :
    chebyshevCoeffHalf q h (j + 1) =
      (2 / (q : ℝ)) *
        ∑ k : Fin q,
          chebyshevPullback h ⟨chebyshevNodeUnit q k, chebyshevNodeUnit_mem_Icc q k⟩ *
            (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval (chebyshevNodeUnit q k) := by
  simp [chebyshevCoeffHalf]

/-- At `q = 0`, all discrete Chebyshev coefficients vanish. -/
@[simp, grind =]
theorem chebyshevCoeffHalf_zero_nodes (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (j : ℕ) :
    chebyshevCoeffHalf 0 h j = 0 := by
  by_cases hj : j = 0 <;> simp [chebyshevCoeffHalf, hj]

/-- Compatibility of `chebyshevCoeffHalf (n + 1) h` with
`Polynomial.Chebyshev.chebyshevZeroContinuousCoeff n (chebyshevPullback h)`. -/
theorem chebyshevCoeffHalf_succ_eq (n : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (j : ℕ) :
    chebyshevCoeffHalf (n + 1) h j =
      Polynomial.Chebyshev.chebyshevZeroContinuousCoeff n (chebyshevPullback h) j := by
  rw [chebyshevCoeffHalf_def, Polynomial.Chebyshev.chebyshevZeroContinuousCoeff_def]
  split_ifs with hj
  · rw [one_div]
    push_cast
    refine congrArg (((n : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    congr 1
    ext
    exact chebyshevNodeUnit_succ_eq n k
  · push_cast
    refine congrArg ((2 / ((n : ℝ) + 1)) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    congr 1
    · congr 1
      ext
      exact chebyshevNodeUnit_succ_eq n k
    · rw [chebyshevNodeUnit_succ_eq]

/-- Discrete Chebyshev polynomial $P_q(\hat h)(u) = \sum_{j=0}^{q-1} c_j(h) T_j(u)$
on $[-1, 1]$. -/
noncomputable def chebyshevUnitPoly (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) : ℝ[X] :=
  ∑ j ∈ Finset.range q, Polynomial.C (chebyshevCoeffHalf q h j) * Polynomial.Chebyshev.T ℝ j

/-- Unfolding of `chebyshevUnitPoly`. -/
theorem chebyshevUnitPoly_def (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevUnitPoly q h =
      ∑ j ∈ Finset.range q,
        Polynomial.C (chebyshevCoeffHalf q h j) * Polynomial.Chebyshev.T ℝ j := by
  rfl

/-- At `q = 0`, `chebyshevUnitPoly 0 h = 0`. -/
@[simp, grind =]
theorem chebyshevUnitPoly_zero (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevUnitPoly 0 h = 0 := by
  simp [chebyshevUnitPoly]

/-- Compatibility of `chebyshevUnitPoly (n + 1) h` with
`Polynomial.Chebyshev.chebyshevZeroExpansion n (chebyshevPullback h)`. -/
theorem chebyshevUnitPoly_succ_eq (n : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevUnitPoly (n + 1) h =
      Polynomial.Chebyshev.chebyshevZeroExpansion n (chebyshevPullback h) := by
  rw [chebyshevUnitPoly_def, Polynomial.Chebyshev.chebyshevZeroExpansion_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chebyshevCoeffHalf_succ_eq]

/-- Rescaled Lagrange–Chebyshev interpolating polynomial
$P_q(\hat h)(4t - 1) \in \mathbb{R}[X]$ representing $\mathcal{L}_q(h)$ on $[0, 1/2]$. -/
noncomputable def chebyshevInterpPoly (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) : ℝ[X] :=
  (chebyshevUnitPoly q h).comp (4 * Polynomial.X - 1)

/-- Unfolding of `chebyshevInterpPoly`. -/
theorem chebyshevInterpPoly_def (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpPoly q h = (chebyshevUnitPoly q h).comp (4 * Polynomial.X - 1) := by
  rfl

/-- At `q = 0`, `chebyshevInterpPoly 0 h = 0`. -/
@[simp, grind =]
theorem chebyshevInterpPoly_zero (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpPoly 0 h = 0 := by
  simp [chebyshevInterpPoly]

/-- Pointwise evaluation
`(chebyshevInterpPoly q h).eval t = (chebyshevUnitPoly q h).eval (4 * t - 1)`. -/
@[simp, grind =]
theorem eval_chebyshevInterpPoly (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    (chebyshevInterpPoly q h).eval t = (chebyshevUnitPoly q h).eval (4 * t - 1) := by
  simp [chebyshevInterpPoly]

/-- Degree bound `(chebyshevUnitPoly q h).natDegree ≤ q - 1`. -/
theorem natDegree_chebyshevUnitPoly_le (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    (chebyshevUnitPoly q h).natDegree ≤ q - 1 := by
  rcases q with _ | n
  · simp
  · rw [chebyshevUnitPoly_succ_eq, Nat.add_sub_cancel]
    exact Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp
        (Polynomial.Chebyshev.chebyshevZeroExpansion_mem_degreeLE n (chebyshevPullback h)))

/-- Degree bound `(chebyshevInterpPoly q h).natDegree ≤ q - 1`. -/
theorem natDegree_chebyshevInterpPoly_le (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    (chebyshevInterpPoly q h).natDegree ≤ q - 1 := by
  rw [chebyshevInterpPoly_def]
  have hlin : (4 * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    have h4 : (4 : ℝ[X]) = Polynomial.C 4 := rfl
    rw [h4]
    exact (Polynomial.natDegree_C_mul_le 4 Polynomial.X).trans (by simp)
  exact Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul (natDegree_chebyshevUnitPoly_le q h) hlin).trans_eq (Nat.mul_one _))

/-- Membership `chebyshevInterpPoly q h ∈ Polynomial.degreeLE ℝ ((q - 1 : ℕ) : WithBot ℕ)`. -/
theorem chebyshevInterpPoly_mem_degreeLE (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpPoly q h ∈ Polynomial.degreeLE ℝ ((q - 1 : ℕ) : WithBot ℕ) :=
  Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr (natDegree_chebyshevInterpPoly_le q h)))

/-- The polynomial subspace $\mathbf{P}_q[t] \subseteq C([0, 1/2], \mathbb{R})$ of polynomial
functions of degree $\le q - 1$ (`{0}` when `q = 0`). -/
def polySubspaceHalf (q : ℕ) : Set C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  { f | ∃ p : ℝ[X], (q = 0 → p = 0) ∧ p.natDegree ≤ q - 1 ∧
      p.toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2)) = f }

/-- Membership characterization for `polySubspaceHalf`. -/
@[simp, grind =]
theorem mem_polySubspaceHalf_iff {q : ℕ} {f : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)} :
    f ∈ polySubspaceHalf q ↔
      ∃ p : ℝ[X], (q = 0 → p = 0) ∧ p.natDegree ≤ q - 1 ∧
        p.toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2)) = f :=
  Iff.rfl

/-- Continuous linear Lagrange–Chebyshev interpolation operator
$\mathcal{L}_q \colon C([0, 1/2], \mathbb{R}) \to_{L} C([0, 1/2], \mathbb{R})$
(`0` for `q = 0`, and `affineChebyshevZeroProjector 0 (1 / 2) _ (q - 1)` for `q ≥ 1`). -/
noncomputable def chebyshevInterpOp (q : ℕ) :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  if q = 0 then 0
  else Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1)

/-- Unfolding of `chebyshevInterpOp`. -/
theorem chebyshevInterpOp_def (q : ℕ) :
    chebyshevInterpOp q =
      if q = 0 then 0
      else Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) := by
  rfl

/-- At `q = 0`, `chebyshevInterpOp 0 = 0`. -/
@[simp, grind =]
theorem chebyshevInterpOp_zero : chebyshevInterpOp 0 = 0 := by
  simp [chebyshevInterpOp]

/-- At `q = n + 1`, `chebyshevInterpOp (n + 1)` equals
`Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) _ n`. -/
@[simp, grind =]
theorem chebyshevInterpOp_succ (n : ℕ) :
    chebyshevInterpOp (n + 1) =
      Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) n := by
  simp [chebyshevInterpOp]

/-- For `q ≥ 1`, `chebyshevInterpOp q` equals
`Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) _ (q - 1)`. -/
theorem chebyshevInterpOp_of_pos {q : ℕ} (hq : 1 ≤ q) :
    chebyshevInterpOp q =
      Polynomial.Chebyshev.affineChebyshevZeroProjector 0 (1 / 2) (by norm_num) (q - 1) := by
  have hne : q ≠ 0 := Nat.pos_iff_ne_zero.mp hq
  simp [chebyshevInterpOp, hne]

/-- **Algebraic equivalence of $\mathcal{L}_q$ with the discrete Chebyshev polynomial**:
`chebyshevInterpOp q h = (chebyshevInterpPoly q h).toContinuousMapOn (Set.Icc 0 (1 / 2))`. -/
theorem chebyshevInterpOp_eq_toContinuousMapOn (q : ℕ)
    (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpOp q h =
      (chebyshevInterpPoly q h).toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2)) := by
  rcases q with _ | n
  · ext t
    simp
  · ext t
    have hpull := Polynomial.Chebyshev.affineChebyshevZeroProjector_pullback
      0 (1 / 2) (by norm_num) n h
    rw [← chebyshevPullback_def] at hpull
    have hexp := Polynomial.Chebyshev.chebyshevZeroExpansion_toContinuousMapOn_eq
      n (chebyshevPullback h)
    rw [← chebyshevUnitPoly_succ_eq] at hexp
    have hu : (4 * t.1 - 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hev := congr_arg (fun F : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ F ⟨4 * t.1 - 1, hu⟩)
      (hpull.trans hexp.symm)
    simp only [chebyshevPullback_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply] at hev
    rw [chebyshevInterpOp_succ, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, eval_chebyshevInterpPoly, ← hev]
    congr 1
    ext
    ring

/-- Pointwise polynomial evaluation
`chebyshevInterpOp q h t = (chebyshevInterpPoly q h).eval t.1`. -/
theorem chebyshevInterpOp_apply_eq_eval (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    chebyshevInterpOp q h t = (chebyshevInterpPoly q h).eval t.1 := by
  rw [chebyshevInterpOp_eq_toContinuousMapOn]
  rfl

/-- Pointwise rescaled identity `chebyshevInterpOp q h t = P_q(ĥ)(4t - 1)`. -/
theorem chebyshevInterpOp_apply_eq_unitPoly (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    chebyshevInterpOp q h t = (chebyshevUnitPoly q h).eval (4 * t.1 - 1) := by
  rw [chebyshevInterpOp_apply_eq_eval, eval_chebyshevInterpPoly]

/-- **Discrete cosine expansion formula for $\mathcal{L}_q$**:
$\mathcal{L}_q(h)(t) = \sum_{j=0}^{q-1} c_j(h) T_j(4t - 1)$ for all $t \in [0, 1/2]$. -/
theorem chebyshevInterpOp_apply_eq_cosExpansion (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    chebyshevInterpOp q h t =
      ∑ j ∈ Finset.range q,
        chebyshevCoeffHalf q h j * (Polynomial.Chebyshev.T ℝ j).eval (4 * t.1 - 1) := by
  rw [chebyshevInterpOp_apply_eq_unitPoly, chebyshevUnitPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Image membership $\mathcal{L}_q(h) \in \mathbf{P}_q[t]$. -/
theorem chebyshevInterpOp_mem_polySubspaceHalf (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpOp q h ∈ polySubspaceHalf q := by
  refine ⟨chebyshevInterpPoly q h, ?_, natDegree_chebyshevInterpPoly_le q h,
    (chebyshevInterpOp_eq_toContinuousMapOn q h).symm⟩
  rintro rfl
  exact chebyshevInterpPoly_zero h

/-- Nodal interpolation property $\mathcal{L}_q(h)(t_k) = h(t_k)$ at every rescaled Chebyshev
node $t_k = (u_k + 1) / 4$. -/
theorem chebyshevInterpOp_eval_node (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (k : Fin q) :
    chebyshevInterpOp q h ⟨chebyshevHalfNode q k, chebyshevHalfNode_mem_Icc q k⟩ =
      h ⟨chebyshevHalfNode q k, chebyshevHalfNode_mem_Icc q k⟩ := by
  rcases q with _ | n
  · exact Fin.elim0 k
  · rw [chebyshevInterpOp_succ, Polynomial.Chebyshev.affineChebyshevZeroProjector_def]
    have hpt : (⟨chebyshevHalfNode (n + 1) k, chebyshevHalfNode_mem_Icc (n + 1) k⟩ :
        Set.Icc (0 : ℝ) (1 / 2)) =
      ⟨Polynomial.Chebyshev.affineChebyshevZeroNode 0 (1 / 2) n k,
        Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc (by norm_num) n k⟩ := by
      ext
      exact chebyshevHalfNode_succ_eq n k
    rw [hpt]
    exact Lagrange.nodalProjector_apply_node
      (Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc (by norm_num) n)
      (Polynomial.Chebyshev.injective_affineChebyshevZeroNode (by norm_num) n) h k

/-- Polynomial reproduction: $\mathcal{L}_q$ fixes every polynomial of degree $\le q - 1$ when
$q \ge 1$. -/
theorem chebyshevInterpOp_toContinuousMapOn_eq_self {q : ℕ} (hq : 1 ≤ q) {p : ℝ[X]}
    (hp : p.natDegree ≤ q - 1) :
    chebyshevInterpOp q (p.toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2))) =
      p.toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2)) := by
  rw [chebyshevInterpOp_of_pos hq, Polynomial.Chebyshev.affineChebyshevZeroProjector_def]
  refine Lagrange.nodalProjector_toContinuousMapOn
    (Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc (by norm_num) (q - 1))
    (Polynomial.Chebyshev.injective_affineChebyshevZeroNode (by norm_num) (q - 1)) ?_
  exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hp))

/-- Idempotence $\mathcal{L}_q(\mathcal{L}_q(h)) = \mathcal{L}_q(h)$ for all
$q \in \mathbb{N}$. -/
@[simp, grind =]
theorem chebyshevInterpOp_idem (q : ℕ) (h : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    chebyshevInterpOp q (chebyshevInterpOp q h) = chebyshevInterpOp q h := by
  rcases q with _ | n
  · simp
  · rw [chebyshevInterpOp_eq_toContinuousMapOn (n + 1) h]
    exact chebyshevInterpOp_toContinuousMapOn_eq_self (Nat.succ_pos n)
      (natDegree_chebyshevInterpPoly_le (n + 1) h)

/-- Reproduction of constant functions by $\mathcal{L}_q$ for $q \ge 1$. -/
@[simp, grind =]
theorem chebyshevInterpOp_const {q : ℕ} (hq : 1 ≤ q) (c : ℝ) :
    chebyshevInterpOp q (ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) c) =
      ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) c := by
  have hc : ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) c =
      (Polynomial.C c).toContinuousMapOn (Set.Icc (0 : ℝ) (1 / 2)) := by
    ext t
    simp
  rw [hc]
  exact chebyshevInterpOp_toContinuousMapOn_eq_self hq (by simp)

/-- Operator norm identity `‖chebyshevInterpOp q‖ = Λ_{q-1}^{\mathrm{Cheb}}` for `q ≥ 1`. -/
theorem norm_chebyshevInterpOp_eq_lebesgueConstant {q : ℕ} (hq : 1 ≤ q) :
    ‖chebyshevInterpOp q‖ =
      Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (q - 1)) := by
  rw [chebyshevInterpOp_of_pos hq, Polynomial.Chebyshev.affineChebyshevZeroProjector_def,
    Lagrange.norm_nodalProjector_eq_lebesgueConstant
      (Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc (by norm_num) (q - 1))
      (Polynomial.Chebyshev.injective_affineChebyshevZeroNode (by norm_num) (q - 1)),
    Polynomial.Chebyshev.lebesgueConstant_affineChebyshevZeroNode (by norm_num) (q - 1)]

/-! ### The trigonometric quantity $\mu_q$ and endpoint asymptotics -/

/-- Trigonometric cotangent sum
$\mu_q = \frac{1}{\pi} \sum_{j=0}^{q-1} \cot\bigl(\frac{(j + 1/2)\pi}{2q}\bigr)$
from Eq. `\eqref{mu}` (`0` when `q = 0`). Because the literal `1 / π` prefactor differs from the
Mason--Handscomb `1 / q` prefactor in `Polynomial.Chebyshev.chebyshevZeroEndpoint q`,
`(1 + muChebyshev q) / (4 * q) → +∞` as `q → ∞`. -/
noncomputable def muChebyshev (q : ℕ) : ℝ :=
  (1 / Real.pi) * ∑ j : Fin q, (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹

/-- Unfolding of `muChebyshev`. -/
theorem muChebyshev_def (q : ℕ) :
    muChebyshev q =
      (1 / Real.pi) *
        ∑ j : Fin q, (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹ := by
  rfl

/-- At `q = 0`, `muChebyshev 0 = 0`. -/
@[simp, grind =]
theorem muChebyshev_zero : muChebyshev 0 = 0 := by
  simp [muChebyshev]

/-- At `q = 1`, `muChebyshev 1 = 1 / Real.pi`. -/
@[simp, grind =]
theorem muChebyshev_one : muChebyshev 1 = 1 / Real.pi := by
  rw [muChebyshev_def, Fin.sum_univ_one]
  have hpi : (((0 : Fin 1) : ℝ) + 1 / 2) * Real.pi / (2 * ((1 : ℕ) : ℝ)) = Real.pi / 4 := by
    simp
    ring
  rw [hpi, Real.tan_pi_div_four, inv_one, mul_one]

private lemma chebyshevZeroEndpoint_nonneg (q : ℕ) :
    0 ≤ Polynomial.Chebyshev.chebyshevZeroEndpoint q := by
  rcases q with _ | n
  · simp
  · rw [Polynomial.Chebyshev.chebyshevZeroEndpoint_def]
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun j _ ↦ ?_)
    set α : ℝ := ((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * ((n + 1 : ℕ) : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_lt : α < Real.pi / 2 := by
      dsimp only [α]
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hj : (j : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      push_cast
      nlinarith [Real.pi_pos]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_lt.le⟩)
      (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])).le

/-- Exact relation $\mu_q = \frac{q}{\pi} \Lambda_q(1)$ between the paper's `muChebyshev q` and
the true endpoint Lebesgue constant `Polynomial.Chebyshev.chebyshevZeroEndpoint q`. -/
theorem muChebyshev_eq_mul_chebyshevZeroEndpoint (q : ℕ) :
    muChebyshev q = ((q : ℝ) / Real.pi) * Polynomial.Chebyshev.chebyshevZeroEndpoint q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [muChebyshev_def, Polynomial.Chebyshev.chebyshevZeroEndpoint_eq_sum_cot]
    have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hsum :
        ∑ j : Fin q, (Real.tan (((j : ℝ) + 1 / 2) * Real.pi / (2 * (q : ℝ))))⁻¹ =
          ∑ j : Fin q,
            (Real.tan (((2 * (j : ℕ) + 1 : ℝ) * Real.pi) / (4 * (q : ℝ))))⁻¹ := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      ring
    rw [hsum]
    field_simp [hq_pos, Real.pi_ne_zero]

private lemma tendsto_one_add_log_div_atTop :
    Tendsto (fun q : ℕ ↦ (1 + Real.log (q : ℝ)) / (q : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x + Real.log x / x) atTop (𝓝 0) := by
    have hsum := h1.add h2
    rwa [zero_add] at hsum
  refine (h3.comp tendsto_natCast_atTop_atTop).congr fun q ↦ ?_
  dsimp [Function.comp_apply]
  rw [add_div]

/-- Asymptotic decay $\frac{1 + \Lambda_q(1)}{4q} \to 0$ as $q \to \infty$ for the true
endpoint Lebesgue constant `Polynomial.Chebyshev.chebyshevZeroEndpoint q`. -/
theorem tendsto_one_add_chebyshevZeroEndpoint_div_four_mul_atTop :
    Tendsto (fun q : ℕ ↦ (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)))
      atTop (𝓝 0) := by
  have h_upper :
      Tendsto (fun q : ℕ ↦ ((8 / Real.pi + 2) / 4) * ((1 + Real.log (q : ℝ)) / (q : ℝ)))
        atTop (𝓝 0) := by
    simpa using tendsto_one_add_log_div_atTop.const_mul ((8 / Real.pi + 2) / 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    exact div_nonneg (by linarith [chebyshevZeroEndpoint_nonneg q]) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hbd := Polynomial.Chebyshev.chebyshevZeroEndpoint_le_two_div_pi_log_add hq
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hnum : 1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q ≤
        (8 / Real.pi + 2) * (1 + Real.log (q : ℝ)) := by
      have h1 : (2 / Real.pi) * Real.log (q : ℝ) ≤ (2 / Real.pi) * (1 + Real.log (q : ℝ)) := by
        nlinarith [div_pos two_pos hpi_pos]
      have h2 : 6 / Real.pi + 2 ≤ (6 / Real.pi + 2) * (1 + Real.log (q : ℝ)) := by
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 6) hpi_pos]
      calc 1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q
          ≤ (2 / Real.pi) * Real.log (q : ℝ) + (6 / Real.pi + 2) := by linarith
        _ ≤ (2 / Real.pi) * (1 + Real.log (q : ℝ)) +
              (6 / Real.pi + 2) * (1 + Real.log (q : ℝ)) := add_le_add h1 h2
        _ = (8 / Real.pi + 2) * (1 + Real.log (q : ℝ)) := by ring
    calc (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ))
        ≤ ((8 / Real.pi + 2) * (1 + Real.log (q : ℝ))) / (4 * (q : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((8 / Real.pi + 2) / 4) * ((1 + Real.log (q : ℝ)) / (q : ℝ)) := by ring

/-- Divergence $\frac{1 + \mu_q}{4q} \to +\infty$ as $q \to \infty$ for the literal `1 / π`
cotangent sum `muChebyshev q` (Source Erratum 2). -/
theorem tendsto_one_add_muChebyshev_div_four_mul_atTop_atTop :
    Tendsto (fun q : ℕ ↦ (1 + muChebyshev q) / (4 * (q : ℝ))) atTop atTop := by
  have hlog : Tendsto (fun q : ℕ ↦
      (4 * Real.pi)⁻¹ * ((2 / Real.pi) * Real.log (q : ℝ) - Real.pi / 4)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < 2 / Real.pi) |>.atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity : 0 < (4 * Real.pi)⁻¹)
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlow := Polynomial.Chebyshev.two_div_pi_log_sub_le_chebyshevZeroEndpoint hq
  have hmu : muChebyshev q / (4 * (q : ℝ)) =
      (4 * Real.pi)⁻¹ * Polynomial.Chebyshev.chebyshevZeroEndpoint q := by
    rw [muChebyshev_eq_mul_chebyshevZeroEndpoint]
    field_simp [hq_pos.ne', Real.pi_ne_zero]
  have h1 : (4 * Real.pi)⁻¹ * ((2 / Real.pi) * Real.log (q : ℝ) - Real.pi / 4) ≤
      muChebyshev q / (4 * (q : ℝ)) := by
    rw [hmu]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have h2 : muChebyshev q / (4 * (q : ℝ)) ≤ (1 + muChebyshev q) / (4 * (q : ℝ)) := by
    gcongr
    linarith
  exact h1.trans h2

/-! ### Rescaled derivative identity, repaired Lemma 1, analytic rate, and Corollary 1 -/

/-- **Rescaled derivative norm identity** (Eq. `\eqref{bdbis}`):
$|\hat g|_1 = |g|_1 / 4$ for every $g \in C([0, 1/2], \mathbb{R})$. -/
theorem derivSupNorm_chebyshevPullback (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    derivSupNorm (-1) 1 (by norm_num) (chebyshevPullback g) =
      derivSupNorm 0 (1 / 2) (by norm_num) g / 4 := by
  let φ : ℝ → ℝ := fun t ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) t)
  let ψ : ℝ → ℝ := fun s ↦ chebyshevPullback g (Set.projIcc (-1) 1 (by norm_num) s)
  have hderiv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, deriv ψ u = deriv φ ((u + 1) / 4) / 4 := by
    intro u hu
    have hev : ψ =ᶠ[𝓝 u] fun s ↦ φ ((s + 1) / 4) := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun s hs ↦ ?_
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have htIcc : (s + 1) / 4 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      dsimp only [ψ, φ]
      rw [Set.projIcc_of_mem (by norm_num) hsIcc, chebyshevPullback_apply,
        Set.projIcc_of_mem (by norm_num) htIcc]
    rw [hev.deriv_eq]
    by_cases hdiff : DifferentiableAt ℝ φ ((u + 1) / 4)
    · have haff : HasDerivAt (fun s : ℝ ↦ (s + 1) / 4) (1 / 4) u :=
        (((hasDerivAt_id u).add_const 1).div_const 4).congr_deriv (by ring)
      have hcomp := hdiff.hasDerivAt.comp u haff
      change deriv (φ ∘ fun s : ℝ ↦ (s + 1) / 4) u = deriv φ ((u + 1) / 4) / 4
      rw [hcomp.deriv]
      ring
    · have hndiff : ¬ DifferentiableAt ℝ (fun s ↦ φ ((s + 1) / 4)) u := by
        intro hcomp
        have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ 4 * t - 1) ((u + 1) / 4) :=
          (differentiableAt_id.const_mul 4).sub_const 1
        have hpt : (fun t : ℝ ↦ 4 * t - 1) ((u + 1) / 4) = u := by ring
        have hcomp2 := (hpt ▸ hcomp).comp ((u + 1) / 4) hlin
        have hfn : (fun s ↦ φ ((s + 1) / 4)) ∘ (fun t : ℝ ↦ 4 * t - 1) = φ := by
          ext t
          dsimp
          congr 1
          ring
        rw [hfn] at hcomp2
        exact hdiff hcomp2
      rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
        zero_div]
  have hset :
      (Set.range fun u : Set.Ioo (-1 : ℝ) 1 ↦ |deriv ψ u.1|) =
        (1 / 4 : ℝ) • Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦ |deriv φ t.1| := by
    ext y
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, Subtype.exists, Set.mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨|deriv φ ((u + 1) / 4)|,
        ⟨(u + 1) / 4, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩, ?_⟩
      rw [hderiv u hu, abs_div, show |(4 : ℝ)| = 4 by norm_num]
      ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨4 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have heq : ((4 * t - 1) + 1) / 4 = t := by ring
      rw [hderiv (4 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩, heq, abs_div,
        show |(4 : ℝ)| = 4 by norm_num]
      ring
  rw [derivSupNorm_def, derivSupNorm_def]
  change sSup (Set.range fun u : Set.Ioo (-1 : ℝ) 1 ↦ |deriv ψ u.1|) =
    sSup (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦ |deriv φ t.1|) / 4
  rw [hset, Real.sSup_smul_of_nonneg (by norm_num), smul_eq_mul]
  ring

private lemma mem_C0LSet_derivSupNorm_of_bddAbove {g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    (hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t)
    (hbdd : BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      |deriv (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|)) :
    g ∈ C0LSet 0 (1 / 2) (by norm_num) (derivSupNorm 0 (1 / 2) (by norm_num) g) :=
  mem_C0LSet_iff.mpr fun t ht ↦ ⟨hdiff t ht, le_derivSupNorm (by norm_num) hbdd ht⟩

private lemma norm_chebyshevInterpOp_sub_eq_pullback {q : ℕ} (hq : 1 ≤ q)
    (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    ‖chebyshevInterpOp q g - g‖ =
      ‖chebyshevPullback g -
        Polynomial.Chebyshev.chebyshevZeroProjector (q - 1) (chebyshevPullback g)‖ := by
  rw [norm_sub_rev, chebyshevInterpOp_of_pos hq, ← chebyshevPullback.norm_map, map_sub,
    chebyshevPullback_def,
    Polynomial.Chebyshev.affineChebyshevZeroProjector_pullback 0 (1 / 2) (by norm_num) (q - 1) g]

/-- **Repaired Lemma 1 (Lebesgue-constant form)**: for any $q \ge 1$ and any
$g \in C([0, 1/2], \mathbb{R})$ differentiable on $(0, 1/2)$ with bounded derivative $|g|_1$,
$\|\mathcal{L}_q(g) - g\|_\infty \le (1 + \Lambda_{q-1}^{\mathrm{Cheb}})
\frac{(2 + \sqrt{2})\pi |g|_1}{2q}$. -/
theorem lemma_1_chebyshev_interp_error_lebesgue {q : ℕ} (hq : 1 ≤ q)
    (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t)
    (hbdd : BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
      |deriv (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|)) :
    ‖chebyshevInterpOp q g - g‖ ≤
      (1 + Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (q - 1))) *
        ((2 + Real.sqrt 2) * Real.pi * derivSupNorm 0 (1 / 2) (by norm_num) g /
          (2 * (q : ℝ))) := by
  have hg_mem := mem_C0LSet_derivSupNorm_of_bddAbove hdiff hbdd
  have hg_nonneg : 0 ≤ derivSupNorm 0 (1 / 2) (by norm_num) g :=
    derivSupNorm_nonneg (by norm_num) g
  have hlip : ∀ u v : Set.Icc (-1 : ℝ) 1,
      |chebyshevPullback g u - chebyshevPullback g v| ≤
        (derivSupNorm 0 (1 / 2) (by norm_num) g / 4) * |u.1 - v.1| := by
    intro u v
    rw [chebyshevPullback_apply, chebyshevPullback_apply]
    refine (lipschitz_of_mem_C0LSet hg_mem _ _).trans_eq ?_
    have hdiff_uv : (u.1 + 1) / 4 - (v.1 + 1) / 4 = (u.1 - v.1) / 4 := by ring
    rw [hdiff_uv, abs_div, show |(4 : ℝ)| = 4 by norm_num]
    ring
  have hbd := Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le_of_lipschitz (q - 1)
    (div_nonneg hg_nonneg (by norm_num)) (chebyshevPullback g) hlip
  rw [norm_chebyshevInterpOp_sub_eq_pullback hq g]
  have hq_cast : (((q - 1 : ℕ) : ℝ) + 1) = (q : ℝ) := by
    have : q - 1 + 1 = q := Nat.sub_add_cancel hq
    exact_mod_cast this
  rw [hq_cast] at hbd
  refine hbd.trans_eq ?_
  ring

/-- **Repaired Lemma 1 (endpoint-Lebesgue form)**: there exists a universal Jackson-type constant
$C > 0$ such that for all $q \ge 1$ and every $g \in C([0, 1/2], \mathbb{R})$ differentiable on
$(0, 1/2)$ with bounded derivative $|g|_1$,
$\|\mathcal{L}_q(g) - g\|_\infty \le C \frac{1 + \Lambda_q(1)}{4q} |g|_1$. -/
theorem lemma_1_chebyshev_interp_error_endpoint :
    ∃ C > 0, ∀ (q : ℕ), 1 ≤ q → ∀ (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        DifferentiableAt ℝ (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t) →
      BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
        |deriv (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) →
      ‖chebyshevInterpOp q g - g‖ ≤
        C * (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) *
          derivSupNorm 0 (1 / 2) (by norm_num) g := by
  obtain ⟨C₁, hC₁, hLeb⟩ := Polynomial.Chebyshev.exists_lebesgueConstant_chebyshevZeroNode_le
  refine ⟨2 * (1 + C₁) * (1 + Real.pi / 2) * (2 + Real.sqrt 2) * Real.pi, by positivity, ?_⟩
  intro q hq g hdiff hbdd
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hend_nn : 0 ≤ Polynomial.Chebyshev.chebyshevZeroEndpoint q :=
    chebyshevZeroEndpoint_nonneg q
  have hlow := Polynomial.Chebyshev.two_div_pi_log_sub_le_chebyshevZeroEndpoint hq
  have hlog_le : Real.log (q : ℝ) ≤
      (Real.pi / 2) * (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) := by
    have h2pi : (2 / Real.pi) * Real.log (q : ℝ) ≤
        1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q := by linarith [Real.pi_lt_four]
    have hmul := mul_le_mul_of_nonneg_left h2pi (by positivity : 0 ≤ Real.pi / 2)
    refine le_trans ?_ hmul
    field_simp [Real.pi_ne_zero]
    linarith
  have h1_log : 1 + Real.log (q : ℝ) ≤
      (1 + Real.pi / 2) * (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) := by nlinarith
  have hq_cast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hq
  have hLeb_q := hLeb (q - 1)
  rw [hq_cast] at hLeb_q
  have h1_Leb : 1 + Lagrange.lebesgueConstant (-1) 1
      (Polynomial.Chebyshev.chebyshevZeroNode (q - 1)) ≤
      (1 + C₁) * (1 + Real.pi / 2) * (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) := by
    have h1 : 1 + Lagrange.lebesgueConstant (-1) 1
        (Polynomial.Chebyshev.chebyshevZeroNode (q - 1)) ≤
        (1 + C₁) * (1 + Real.log (q : ℝ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1_log (by positivity : 0 ≤ 1 + C₁)]
  have hdg_nn : 0 ≤ derivSupNorm 0 (1 / 2) (by norm_num) g := derivSupNorm_nonneg (by norm_num) g
  refine (lemma_1_chebyshev_interp_error_lebesgue hq g hdiff hbdd).trans ?_
  calc (1 + Lagrange.lebesgueConstant (-1) 1 (Polynomial.Chebyshev.chebyshevZeroNode (q - 1))) *
        ((2 + Real.sqrt 2) * Real.pi * derivSupNorm 0 (1 / 2) (by norm_num) g / (2 * (q : ℝ)))
      ≤ ((1 + C₁) * (1 + Real.pi / 2) * (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q)) *
          ((2 + Real.sqrt 2) * Real.pi * derivSupNorm 0 (1 / 2) (by norm_num) g /
            (2 * (q : ℝ))) := by gcongr
    _ = (2 * (1 + C₁) * (1 + Real.pi / 2) * (2 + Real.sqrt 2) * Real.pi) *
          (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) *
          derivSupNorm 0 (1 / 2) (by norm_num) g := by
        field_simp [hq_pos.ne']
        ring

/-- **Repaired Lemma 1 ($\mathbf{C}^{0,L}$-uniform logarithmic form)**: there exists $C > 0$
such that for all $q \ge 1$, $L \ge 0$, and $g \in \mathbf{C}^{0,L}([0, 1/2])$,
$\|\mathcal{L}_q(g) - g\|_\infty \le C L \frac{1 + \log q}{q}$. -/
theorem lemma_1_chebyshev_interp_error_C0LSet :
    ∃ C > 0, ∀ (q : ℕ), 1 ≤ q → ∀ (L : ℝ), 0 ≤ L →
      ∀ (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)), g ∈ C0LSet 0 (1 / 2) (by norm_num) L →
      ‖chebyshevInterpOp q g - g‖ ≤ C * L * (1 + Real.log (q : ℝ)) / (q : ℝ) := by
  obtain ⟨C, hC, hbd⟩ :=
    Polynomial.Chebyshev.norm_sub_affineChebyshevZeroProjector_le_of_lipschitz
  refine ⟨C / 4, by positivity, fun q hq L hL g hg ↦ ?_⟩
  rw [norm_sub_rev, chebyshevInterpOp_of_pos hq]
  have hsub := hbd (by norm_num : (0 : ℝ) < 1 / 2) (q - 1) L hL g (lipschitz_of_mem_C0LSet hg)
  rw [show ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) by exact_mod_cast Nat.sub_add_cancel hq] at hsub
  refine hsub.trans_eq ?_
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  field_simp [hq_ne]
  ring

/-- **Repaired Lemma 1 (logarithmic $|g|_1$ form)**: there exists $C > 0$ such that for all
$q \ge 1$ and every $g \in C([0, 1/2], \mathbb{R})$ differentiable on $(0, 1/2)$ with bounded
derivative $|g|_1$,
$\|\mathcal{L}_q(g) - g\|_\infty \le C |g|_1 \frac{1 + \log q}{q}$. -/
theorem lemma_1_chebyshev_interp_error_log :
    ∃ C > 0, ∀ (q : ℕ), 1 ≤ q → ∀ (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        DifferentiableAt ℝ (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t) →
      BddAbove (Set.range fun t : Set.Ioo (0 : ℝ) (1 / 2) ↦
        |deriv (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) t.1|) →
      ‖chebyshevInterpOp q g - g‖ ≤
        C * derivSupNorm 0 (1 / 2) (by norm_num) g * (1 + Real.log (q : ℝ)) / (q : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := lemma_1_chebyshev_interp_error_C0LSet
  refine ⟨C, hC, fun q hq g hdiff hbdd ↦ hbd q hq (derivSupNorm 0 (1 / 2) (by norm_num) g)
    (derivSupNorm_nonneg (by norm_num) g) g (mem_C0LSet_derivSupNorm_of_bddAbove hdiff hbdd)⟩

/-- **Sharpness gap for Jackson-constant-free Lemma 1**: even with the corrected endpoint
Lebesgue constant $\Lambda_q(1)$, there exist $q \ge 2$ and $g \in \mathbf{C}^{0,1}([0, 1/2])$
such that $\|\mathcal{L}_q(g) - g\|_\infty > \frac{1 + \Lambda_q(1)}{4q}$. -/
theorem exists_mem_C0LSet_chebyshevInterpOp_gap :
    ∃ (q : ℕ) (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)),
      2 ≤ q ∧ g ∈ C0LSet 0 (1 / 2) (by norm_num) 1 ∧
        (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) <
          ‖chebyshevInterpOp q g - g‖ := by
  obtain ⟨q, f, hf, hq2, hf_deriv, hgap⟩ :=
    Polynomial.Chebyshev.exists_smooth_chebyshevZeroProjector_gap
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.1, hf.continuous.comp continuous_subtype_val⟩
  let g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) := (1 / 4 : ℝ) • chebyshevPullback.symm fc
  refine ⟨q, g, hq2, ?_, ?_⟩
  · rw [mem_C0LSet_iff]
    intro t ht
    let φ : ℝ → ℝ := fun s ↦ (1 / 4 : ℝ) * f (4 * s - 1)
    have hev : (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) =ᶠ[𝓝 t] φ := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_
      dsimp only [g, φ]
      rw [Set.projIcc_of_mem (by norm_num) ⟨hs.1.le, hs.2.le⟩, ContinuousMap.smul_apply,
        chebyshevPullback_symm_apply]
      rfl
    have haff : HasDerivAt (fun s : ℝ ↦ 4 * s - 1) 4 t :=
      (((hasDerivAt_id t).const_mul 4).sub_const 1).congr_deriv (by ring)
    have hgd := (((hf.differentiable (by simp)) (4 * t - 1)).hasDerivAt.comp t haff).const_mul
      (1 / 4 : ℝ) |>.congr_of_eventuallyEq hev
    refine ⟨hgd.differentiableAt, ?_⟩
    rw [hgd.deriv, show (1 / 4 : ℝ) * (deriv f (4 * t - 1) * 4) = deriv f (4 * t - 1) by ring]
    exact hf_deriv (4 * t - 1)
  · have hpull : chebyshevPullback g = (1 / 4 : ℝ) • fc := by
      dsimp only [g]
      rw [map_smul, chebyshevPullback.apply_symm_apply]
    rw [norm_chebyshevInterpOp_sub_eq_pullback (by omega : 1 ≤ q) g, hpull, map_smul,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      show (1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (4 * (q : ℝ)) =
        (1 / 4 : ℝ) * ((1 + Polynomial.Chebyshev.chebyshevZeroEndpoint q) / (q : ℝ)) by ring]
    exact mul_lt_mul_of_pos_left hgap (by norm_num : (0 : ℝ) < 1 / 4)

/-- **Uniform convergence on $\mathbf{C}^{0,L}([0, 1/2])$** (Section 4.1, line 1258):
for every $L \ge 0$ and $g \in \mathbf{C}^{0,L}([0, 1/2])$, $\mathcal{L}_q(g) \to g$ uniformly as
$q \to \infty$. -/
theorem tendsto_chebyshevInterpOp_of_mem_C0LSet {L : ℝ} (hL : 0 ≤ L)
    {g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)} (hg : g ∈ C0LSet 0 (1 / 2) (by norm_num) L) :
    Tendsto (fun q ↦ ‖chebyshevInterpOp q g - g‖) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := lemma_1_chebyshev_interp_error_C0LSet
  have hlim :
      Tendsto (fun q : ℕ ↦ (C * L) * ((1 + Real.log (q : ℝ)) / (q : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_add_log_div_atTop.const_mul (C * L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun q ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  exact (hbd q hq L hL g hg).trans_eq (by ring)

/-- **Geometric convergence for analytic functions on Bernstein ellipses** (Section 4.1,
lines 1277–1282): if the pullback $\hat g$ extends to a bounded holomorphic function $G$ on
`Complex.bernsteinEllipse ρ` ($\rho > 1$), then there exist $\tilde{M} > 0$ and $\tilde{r} > 1$
such that $\|\mathcal{L}_q(g) - g\|_\infty \le \tilde{M} / \tilde{r}^q$ for all $q \ge 1$. -/
theorem norm_chebyshevInterpOp_sub_le_of_analytic {ρ B : ℝ} (hρ : 1 < ρ)
    (g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Complex.bernsteinEllipse ρ))
    (hG_ext : ∀ u : Set.Icc (-1 : ℝ) 1, G (u.1 : ℂ) = (chebyshevPullback g u : ℂ))
    (hG_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖G w‖ ≤ B) :
    ∃ M > 0, ∃ r > 1, ∀ q : ℕ, 1 ≤ q →
      ‖chebyshevInterpOp q g - g‖ ≤ M / r ^ q := by
  have hρ0 : 0 < ρ := by linarith
  refine ⟨4 * max B 1 * ρ / (ρ - 1), by positivity, ρ, hρ, fun q hq ↦ ?_⟩
  rw [norm_chebyshevInterpOp_sub_eq_pullback hq g]
  have hbd := Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le hρ (chebyshevPullback g)
    hG_diff hG_ext hG_bound (q - 1)
  have hq_exp : ρ ^ (-((q - 1 : ℕ) : ℤ)) = ρ / ρ ^ q := by
    rw [show (-((q - 1 : ℕ) : ℤ)) = 1 - (q : ℤ) by omega,
      zpow_sub₀ hρ0.ne', zpow_one, zpow_natCast]
  rw [hq_exp] at hbd
  refine hbd.trans ?_
  calc 4 * B * (ρ / ρ ^ q) / (ρ - 1)
      ≤ 4 * max B 1 * (ρ / ρ ^ q) / (ρ - 1) := by gcongr; exact le_max_left B 1
    _ = (4 * max B 1 * ρ / (ρ - 1)) / ρ ^ q := by ring

/-- **Uniform approximation threshold on $\mathbf{C}^{0,L}([0, 1/2])$**: for any $L \ge 0$ and
any tolerance $\nu > 0$, there exists $q_0 > 1$ such that for all $q \ge q_0$ and every
$g \in \mathbf{C}^{0,L}([0, 1/2])$, $\|\mathcal{L}_q(g) - g\|_\infty \le \nu$. -/
theorem exists_chebyshevInterpOp_error_le {L ν : ℝ} (hL : 0 ≤ L) (hν : 0 < ν) :
    ∃ q₀ : ℕ, 1 < q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      ∀ g ∈ C0LSet 0 (1 / 2) (by norm_num) L, ‖chebyshevInterpOp q g - g‖ ≤ ν := by
  obtain ⟨C, _, hbd⟩ := lemma_1_chebyshev_interp_error_C0LSet
  have hlim :
      Tendsto (fun q : ℕ ↦ (C * L) * ((1 + Real.log (q : ℝ)) / (q : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_add_log_div_atTop.const_mul (C * L)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hν))
  refine ⟨max N 2, by omega, fun q hq g hg ↦ ?_⟩
  exact (hbd q (by omega) L hL g hg).trans ((by ring :
    C * L * (1 + Real.log (q : ℝ)) / (q : ℝ) =
      (C * L) * ((1 + Real.log (q : ℝ)) / (q : ℝ))) ▸ hN q ((le_max_left N 2).trans hq))

/-- **Repaired Corollary 1**: for any $L > 0$ and $K_0 > 0$, there exists
$q_0 > 1$ such that for all $q \ge q_0$ and all $g \in \mathbf{C}^{0,L}([0, 1/2])$,
$\|\mathcal{L}_q(g) - g\|_\infty \le K_0$. -/
theorem corollary_1_uniform_bound {L K₀ : ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) :
    ∃ q₀ : ℕ, 1 < q₀ ∧ ∀ q : ℕ, q₀ ≤ q →
      ∀ g ∈ C0LSet 0 (1 / 2) (by norm_num) L, ‖chebyshevInterpOp q g - g‖ ≤ K₀ :=
  exists_chebyshevInterpOp_error_le hL.le hK₀

/-- **Counterexample to unguarded Corollary 1 at $K_0 = 0$** (Source Erratum 3): for every
$L > 0$ and every $q \ge 1$, there exists $g \in \mathbf{C}^{0,L}([0, 1/2])$ with
$\|\mathcal{L}_q(g) - g\|_\infty > 0$. -/
theorem exists_mem_C0LSet_norm_chebyshevInterpOp_sub_pos {L : ℝ} (hL : 0 < L)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ g ∈ C0LSet 0 (1 / 2) (by norm_num) L, 0 < ‖chebyshevInterpOp q g - g‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  let p : ℝ[X] := Polynomial.Chebyshev.T ℝ (n + 1)
  let D : ℝ := supAbsOn 1 (fun u ↦ 4 * p.derivative.eval u) + 1
  have hD_pos : 0 < D := by
    have := supAbsOn_nonneg zero_le_one (fun u ↦ 4 * p.derivative.eval u)
    dsimp only [D]; linarith
  let c : ℝ := L / D
  have hc_pos : 0 < c := div_pos hL hD_pos
  let g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
    ⟨fun t ↦ c * p.eval (4 * t.1 - 1),
      continuous_const.mul (p.continuous.comp ((continuous_const.mul continuous_subtype_val).sub
        continuous_const))⟩
  refine ⟨g, ?_, ?_⟩
  · rw [mem_C0LSet_iff]
    intro t ht
    have haff : HasDerivAt (fun s : ℝ ↦ 4 * s - 1) 4 t :=
      (((hasDerivAt_id t).const_mul 4).sub_const 1).congr_deriv (by ring)
    have hφ := ((p.hasDerivAt (4 * t - 1)).comp t haff).const_mul c
    have hev : (fun s ↦ g (Set.projIcc 0 (1 / 2) (by norm_num) s)) =ᶠ[𝓝 t]
        fun s ↦ c * ((fun x : ℝ ↦ p.eval x) ∘ fun s : ℝ ↦ 4 * s - 1) s := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_
      dsimp only [g, Function.comp_apply]
      rw [Set.projIcc_of_mem (by norm_num) ⟨hs.1.le, hs.2.le⟩]; rfl
    have hgd := hφ.congr_of_eventuallyEq hev
    refine ⟨hgd.differentiableAt, ?_⟩
    rw [hgd.deriv]
    have hcont : Continuous (fun u : ℝ ↦ 4 * p.derivative.eval u) :=
      continuous_const.mul p.derivative.continuous
    have hu : |4 * t - 1| ≤ 1 := _root_.abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsup : |4 * p.derivative.eval (4 * t - 1)| ≤ D :=
      (abs_le_supAbsOn hcont hu).trans (by dsimp only [D]; linarith)
    calc |c * (p.derivative.eval (4 * t - 1) * 4)|
        = c * |4 * p.derivative.eval (4 * t - 1)| := by
            rw [abs_mul, abs_of_pos hc_pos, mul_comm (p.derivative.eval (4 * t - 1)) 4]
      _ ≤ (L / D) * D := mul_le_mul_of_nonneg_left hsup hc_pos.le
      _ = L := div_mul_cancel₀ L hD_pos.ne'
  · have hzero : ∀ k : Fin (n + 1),
        chebyshevPullback g
          ⟨chebyshevNodeUnit (n + 1) k, chebyshevNodeUnit_mem_Icc (n + 1) k⟩ = 0 := fun k ↦ by
      rw [chebyshevPullback_apply]
      change c * p.eval (4 * ((chebyshevNodeUnit (n + 1) k + 1) / 4) - 1) = 0
      rw [show 4 * ((chebyshevNodeUnit (n + 1) k + 1) / 4) - 1 = chebyshevNodeUnit (n + 1) k
        by ring, chebyshevNodeUnit_succ_eq]
      simp [p, Polynomial.Chebyshev.eval_T_chebyshevZeroNode]
    have hcoeff : ∀ j : ℕ, chebyshevCoeffHalf (n + 1) g j = 0 := fun j ↦ by
      rw [chebyshevCoeffHalf_def]
      split_ifs <;> simp only [hzero, Finset.sum_const_zero, mul_zero, zero_mul]
    have hpoly : chebyshevInterpPoly (n + 1) g = 0 := by
      rw [chebyshevInterpPoly_def, chebyshevUnitPoly_def]; simp [hcoeff]
    have hop : chebyshevInterpOp (n + 1) g = 0 := by
      rw [chebyshevInterpOp_eq_toContinuousMapOn, hpoly]; ext t; simp
    rw [hop, zero_sub, norm_neg]
    have ht1 : g ⟨1 / 2, by norm_num⟩ = c := by
      have hT : p.eval (Real.cos 0) = 1 := by dsimp only [p]; simp
      dsimp only [g]
      change c * p.eval (4 * (1 / 2 : ℝ) - 1) = c
      rw [show (4 * (1 / 2 : ℝ) - 1) = Real.cos 0 by norm_num, hT, mul_one]
    have hnorm := ContinuousMap.norm_coe_le_norm g ⟨1 / 2, by norm_num⟩
    rw [Real.norm_eq_abs, ht1, abs_of_pos hc_pos] at hnorm
    exact lt_of_lt_of_le hc_pos hnorm

end Papers.arxiv_2211_09914

end
