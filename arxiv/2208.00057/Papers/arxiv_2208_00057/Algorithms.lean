module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, Zichao (Wendy) Di,
   Sven Leyffer, Cosmin G. Petra, "Compact representations of structured BFGS matrices",
   arXiv:2208.00057 (v1), https://arxiv.org/abs/2208.00057, DOI:
   https://doi.org/10.1007/s10589-021-00297-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2208_00057.CompactMinus
public import Papers.arxiv_2208_00057.CompactPlus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured BFGS Initializations, Search Directions, Line Search, and Algorithmic Properties

This module formalizes under standard Lean axioms the algorithmic components of compact
structured Broyden–Fletcher–Goldfarb–Shanno (S-BFGS-M and S-BFGS-P) optimization: constant
known-Hessian coincidence of the compact representations, structured Barzilai–Borwein scaling
initializations and limited-memory equivalence properties, primal and compact inverse search
directions, strong Wolfe line-search existence with positive structured curvature, diagonal shift
and damping regularizations, and sharp positive-definiteness conditions for varying known Hessians.

## Main declarations

* **Constant known-Hessian compact coincidence**:
  `Papers.arxiv_2208_00057.csbfgspMatrix_eq_csbfgsmMatrix_of_mul`,
  `Papers.arxiv_2208_00057.csbfgspSeq_eq_csbfgsmSeq_of_const`, and
  `Papers.arxiv_2208_00057.csbfgspMatrix_lmColSeq_eq_csbfgsmMatrix_of_const`.
* **Structured Barzilai–Borwein initializations and limited-memory initializations**:
  `Papers.arxiv_2208_00057.sigmaInit1`, `Papers.arxiv_2208_00057.sigmaInit2`,
  `Papers.arxiv_2208_00057.sigmaInit3`, `Papers.arxiv_2208_00057.sigmaInit4`, strict positivity
  (`sigmaInit1_pos`, `sigmaInit2_pos`, `sigmaInit3_pos`, `sigmaInit4_pos`), Cauchy–Schwarz
  dominance (`sigmaInit3_le_sigmaInit1`, `sigmaInit4_le_sigmaInit2`), isotropic scalar recovery
  (`sigmaInit1_smul`, `sigmaInit2_smul`, `sigmaInit3_smul`, `sigmaInit4_smul`), exact
  limited-memory S-BFGS-P recovery for `k ≤ m` (`lsbfgsp_lm_eq_sbfgspSeq_of_le`), and concrete
  non-equivalence of default identity-initialized L-S-BFGS-M with full-memory S-BFGS-M for `1 < m`
  (`exists_lsbfgsm_default_init_ne_sbfgsmSeq`).
* **Search directions and sign analysis**:
  `Papers.arxiv_2208_00057.sbfgsSearchDir`, `Papers.arxiv_2208_00057.lsbfgsmSearchDir`, linear
  solve and strict-descent guarantees (`mulVec_sbfgsSearchDir`, `dotProduct_sbfgsSearchDir_lt_zero`,
  `lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_mulVec`, `lsbfgsmSearchDir_eq_sbfgsSearchDir`,
  `dotProduct_lsbfgsmSearchDir_lt_zero`), single-solve general-`H₀` transpose identities
  (`transpose_fromCols_mul_mulVec_of_isSymm`, `neg_icsbfgsmMatrix_mulVec_of_isSymm`), and the
  concrete structured-quadratic strict-ascent counterexample `erratum1_alg1_plus_sign_ascent`.
* **Strong Wolfe line search, regularization, and varying-Hessian positive definiteness**:
  `Papers.arxiv_2208_00057.dotProductCLM`, `Papers.arxiv_2208_00057.mulVecCLM`,
  `Papers.arxiv_2208_00057.satisfiesStrongWolfe_line_iff`,
  `Papers.arxiv_2208_00057.exists_strongWolfe_and_pos_curv_of_loewner_mono`,
  `Papers.arxiv_2208_00057.exists_smooth_stronglyConvex_no_strongWolfe_pos_curv`,
  `Papers.arxiv_2208_00057.exists_strongWolfe_and_pos_curv_of_const_hessian`,
  `Papers.arxiv_2208_00057.exists_pow_ten_shift_posDef`,
  `Papers.arxiv_2208_00057.pcaDampingShift`, `Papers.arxiv_2208_00057.dampingShift_curv_ge`,
  the smooth strongly convex counterexample `erratum2_varying_posDef_K_not_posDef`, and the sharp
  repaired positive-definiteness theorems `posDef_sbfgspFullSeq_of_loewner_mono`,
  `posDef_add_csbfgspSeq_of_loewner_mono`, and `posDef_sbfgspFullSeq_of_const_posDef`.

## Source correspondence

Anchored to `main_coap.tex` (`arXiv:2208.00057v1`):
* Section 3.1 (Eqs. (13)–(14), lines 870–917) and Section 4.1.2 (lines 1545–1548):
  `sigmaInit1`–`sigmaInit4`, positivity and Cauchy–Schwarz ordering,
  `lsbfgsp_lm_eq_sbfgspSeq_of_le`, and `exists_lsbfgsm_default_init_ne_sbfgsmSeq`.
* Section 3.2 (Eqs. (15)–(16), lines 940–976) and Algorithm 1 (Line 3, lines 1022–1133):
  `sbfgsSearchDir`, `lsbfgsmSearchDir`, `transpose_fromCols_mul_mulVec_of_isSymm`,
  `neg_icsbfgsmMatrix_mulVec_of_isSymm`, and `erratum1_alg1_plus_sign_ascent`.
* Section 3.3 (Eq. (17), Algorithm 2, lines 977–1249) and Section 4.2 (line 1604):
  `satisfiesStrongWolfe_line_iff`, `exists_strongWolfe_and_pos_curv_of_loewner_mono`,
  `exists_smooth_stronglyConvex_no_strongWolfe_pos_curv`,
  `exists_strongWolfe_and_pos_curv_of_const_hessian`, `exists_pow_ten_shift_posDef`,
  `pcaDampingShift`, `dampingShift_curv_ge`, `erratum2_varying_posDef_K_not_posDef`,
  `posDef_sbfgspFullSeq_of_loewner_mono`, and `posDef_sbfgspFullSeq_of_const_posDef`.
* Section 3.4.2 (line 1331):
  `csbfgspMatrix_eq_csbfgsmMatrix_of_mul`, `csbfgspSeq_eq_csbfgsmSeq_of_const`, and
  `csbfgspMatrix_lmColSeq_eq_csbfgsmMatrix_of_const`.

## Formalization notes

Three discrepancies in `arXiv:2208.00057v1` fall within the scope of this module:
1. **Algorithm 1, Line 3 (line 1031) and post-algorithm note (line 1128)**:
   Eq. (16) (line 956) correctly subtracts the low-rank term to form
   $p_k^{\mathrm{M}} = -H_k^{\mathrm{M}} g_k = -H_0 g_k - \Theta_k M_k (\Theta_k^T g_k)$, whereas
   Algorithm 1 Line 3 writes $+ \Theta_k M_k (\Theta_k^T g_k)$ in place of
   $- \Theta_k M_k (\Theta_k^T g_k)$ (and line 1128 writes $H_0 (U_k^T g_k)$ where the second block
   of $\Theta_k^T g_k$ for symmetric $H_0$ is $(H_0 U_k)^T g_k = U_k^T (H_0 g_k)$). Theorem
   `erratum1_alg1_plus_sign_ascent` exhibits a strongly convex structured quadratic on `Fin 2 → ℝ`
   where after one strong Wolfe step with positive curvature and `sigmaInit1` scaling, the literal
   `+` expression disagrees with `sbfgsSearchDir` and yields a strict ascent direction
   `0 < g ⬝ᵥ pPlus`; `neg_icsbfgsmMatrix_mulVec_of_isSymm` and
   `transpose_fromCols_mul_mulVec_of_isSymm` establish the repaired formulas.
2. **Section 3.3, lines 996–1001 and Algorithm 1, Line 4 (lines 1043–1049)**:
   The text asserts (citing Petra et al. 2019, Proposition 17) that the line search always admits a
   step length $\alpha > 0$ satisfying both the strong Wolfe conditions Eq. (17) and
   $s^T u_t > 0$ for $u_t = \nabla^2 \widehat{k}(x + \alpha_t p) s +
   (\nabla \widehat{u}(x + \alpha_t p) - \nabla \widehat{u}(x))$. When $K(x) = \nabla^2
   \widehat{k}(x)$ decreases sufficiently rapidly along the search ray,
   $\int_0^\alpha p^T K(x + t p) p\,dt$ exceeds $\alpha p^T K(x + \alpha p) p$ and forces
   $s^T u(\alpha) < 0$ at every strong Wolfe step. Theorem
   `exists_smooth_stronglyConvex_no_strongWolfe_pos_curv` constructs, for any $0 < c_1 < 1$ and
   $c_1 \le c_2 < 1$, a $C^\infty$ globally 1-strongly convex structured objective on `Fin 1 → ℝ`
   with $K(y) \succ 0$ everywhere and steepest descent direction $p = -\nabla f(x)$ for which
   strong Wolfe steps exist yet every strong Wolfe step gives $s^T u < 0$. Theorems
   `exists_strongWolfe_and_pos_curv_of_loewner_mono` and
   `exists_strongWolfe_and_pos_curv_of_const_hessian` establish the sharp repaired guarantee under
   directional Loewner monotonicity (and in particular constant $K$).
3. **Section 3.3, lines 1007–1009**:
   The prose states that if $K_k \succ 0$ for all $k \ge 0$, then $s_k^T u_k > 0$ for $k \ge 0$
   ensures positive definiteness of $K_k + A_k^{\mathrm{P}}$. When $K_k$ varies across iterations
   and decreases in the Loewner order ($K_{k+1} \not\succeq K_k$), the intermediate matrix
   $\widehat{B}_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_{k+1} = B_k^{\mathrm{P}} + (K_{k+1} - K_k)$
   can become indefinite even when every $K_k \succ 0$, $B_k^{\mathrm{P}} \succ 0$, and
   $s_k^T u_k > 0$. Theorem `erratum2_varying_posDef_K_not_posDef` constructs a $C^\infty$ globally
   strongly convex structured objective $f = \widehat{k} + \widehat{u}$ on `Fin 2 → ℝ` with
   $K(x) \succ 0$ everywhere and $A_0 = I \succ 0$ for which two exact S-BFGS-P steps satisfying
   strong Wolfe ($c_1 = 10^{-4}$, $c_2 = 0.9$) and $s_k^T u_k > 0$ produce
   $\det(K_2 + A_2^{\mathrm{P}}) = -70 < 0$. Theorems `posDef_sbfgspFullSeq_of_loewner_mono` and
   `posDef_sbfgspFullSeq_of_const_posDef` establish positive definiteness under
   Loewner-nondecreasing (in particular, constant) known Hessians.
-/

public section

open Matrix

namespace Papers.arxiv_2208_00057

/-! ### Section 1: Constant Known-Hessian Compact Coincidence -/

section ConstantHessianCoincidence

variable {ι : Type*} [Fintype ι]

/-- **General-window constant-Hessian compact coincidence**: when `V = K₀ * S` for a symmetric
known Hessian `K₀`, the compact S-BFGS-P approximation `csbfgspMatrix A₀ S U (K₀ * S)` coincides
identically with the compact S-BFGS-M approximation `csbfgsmMatrix (A₀ + K₀) K₀ S U`. -/
theorem csbfgspMatrix_eq_csbfgsmMatrix_of_mul {m : ℕ} (A₀ : Matrix ι ι ℝ)
    {K₀ : Matrix ι ι ℝ} (hK₀ : K₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) :
    csbfgspMatrix A₀ S U (K₀ * S) = csbfgsmMatrix (A₀ + K₀) K₀ S U := by
  rw [csbfgspMatrix_eq_sub_factors, csbfgspFactors_mul_eq, csbfgspMiddle_mul_eq A₀ hK₀,
    csbfgsmMatrix_eq_cbfgsMatrix_sub, cbfgsMatrix_eq_sub_mul_transpose, cbfgsFactors_def,
    cbfgsMiddle_def]
  abel

/-- **Full-history constant-Hessian compact coincidence**: when `K₀` is symmetric and `K i = K₀` for
every `i`, `csbfgspSeq A₀ K s u k` equals `csbfgsmSeq A₀ K s u k` at every iteration `k`. -/
theorem csbfgspSeq_eq_csbfgsmSeq_of_const (A₀ : Matrix ι ι ℝ)
    {K : ℕ → Matrix ι ι ℝ} {K₀ : Matrix ι ι ℝ} (hK₀ : K₀.IsSymm) (hK : ∀ i, K i = K₀)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    csbfgspSeq A₀ K s u k = csbfgsmSeq A₀ K s u k := by
  rw [csbfgspSeq_def, colMatrix_sbfgspHessColSeq_of_const (fun i _ ↦ hK (i + 1)) s,
    csbfgspMatrix_eq_csbfgsmMatrix_of_mul A₀ hK₀, csbfgsmSeq_def, hK 0, hK k]

private lemma lmColSeq_sbfgspHessColSeq_of_const (m : ℕ)
    {K : ℕ → Matrix ι ι ℝ} {K₀ : Matrix ι ι ℝ} (hK : ∀ i, K i = K₀)
    (s : ℕ → ι → ℝ) (k : ℕ) :
    lmColSeq m (sbfgspHessColSeq K s) k = K₀ * lmColSeq m s k := by
  ext a j
  rw [lmColSeq_apply, sbfgspHessColSeq_apply, hK]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, lmColSeq_apply]

/-- **Limited-memory constant-Hessian compact coincidence**: when `K₀` is symmetric and `K i = K₀`
for all `i`, the limited-memory compact S-BFGS-P matrix over window `m` coincides identically with
the limited-memory compact S-BFGS-M matrix initialized at `A₀ + K₀`. -/
theorem csbfgspMatrix_lmColSeq_eq_csbfgsmMatrix_of_const (m : ℕ) (A₀ : Matrix ι ι ℝ)
    {K : ℕ → Matrix ι ι ℝ} {K₀ : Matrix ι ι ℝ} (hK₀ : K₀.IsSymm) (hK : ∀ i, K i = K₀)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    csbfgspMatrix A₀ (lmColSeq m s k) (lmColSeq m u k)
        (lmColSeq m (sbfgspHessColSeq K s) k) =
      csbfgsmMatrix (A₀ + K₀) K₀ (lmColSeq m s k) (lmColSeq m u k) := by
  rw [lmColSeq_sbfgspHessColSeq_of_const m hK s k, csbfgspMatrix_eq_csbfgsmMatrix_of_mul A₀ hK₀]

end ConstantHessianCoincidence

/-! ### Section 2: Structured Barzilai–Borwein Initializations -/

section Initializations

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma left_ne_zero_of_dotProduct_pos {s v : ι → ℝ} (h : 0 < s ⬝ᵥ v) : s ≠ 0 := by
  rintro rfl
  simp at h

private lemma right_ne_zero_of_dotProduct_pos {s v : ι → ℝ} (h : 0 < s ⬝ᵥ v) : v ≠ 0 := by
  rintro rfl
  simp at h

private lemma dotProduct_sq_le_mul (s v : ι → ℝ) :
    (s ⬝ᵥ v) ^ 2 ≤ (s ⬝ᵥ s) * (v ⬝ᵥ v) := by
  by_cases hs : s = 0
  · simp [hs]
  · have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
    let w : ι → ℝ := (s ⬝ᵥ s) • v - (s ⬝ᵥ v) • s
    have hw : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
    have hexp : w ⬝ᵥ w = (s ⬝ᵥ s) * ((s ⬝ᵥ s) * (v ⬝ᵥ v) - (s ⬝ᵥ v) ^ 2) := by
      dsimp only [w]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v s]
      ring
    rw [hexp] at hw
    have hsub : 0 ≤ (s ⬝ᵥ s) * (v ⬝ᵥ v) - (s ⬝ᵥ v) ^ 2 :=
      nonneg_of_mul_nonneg_right hw hss
    linarith

/-- First structured Barzilai–Borwein scaling initialization `(u ⬝ᵥ u) / (s ⬝ᵥ u)` using the full
structured secant vector `u`. -/
@[expose] noncomputable def sigmaInit1 (s u : ι → ℝ) : ℝ :=
  (u ⬝ᵥ u) / (s ⬝ᵥ u)

/-- Definitional unfolding of `sigmaInit1`. -/
theorem sigmaInit1_def (s u : ι → ℝ) :
    sigmaInit1 s u = (u ⬝ᵥ u) / (s ⬝ᵥ u) := rfl

/-- Second structured Barzilai–Borwein scaling initialization `(uHat ⬝ᵥ uHat) / (s ⬝ᵥ uHat)` using
only the unknown-gradient difference vector `uHat`. -/
@[expose] noncomputable def sigmaInit2 (s uHat : ι → ℝ) : ℝ :=
  (uHat ⬝ᵥ uHat) / (s ⬝ᵥ uHat)

/-- Definitional unfolding of `sigmaInit2`. -/
theorem sigmaInit2_def (s uHat : ι → ℝ) :
    sigmaInit2 s uHat = (uHat ⬝ᵥ uHat) / (s ⬝ᵥ uHat) := rfl

/-- Third structured Barzilai–Borwein scaling initialization `(s ⬝ᵥ u) / (s ⬝ᵥ s)` using the full
structured secant vector `u`. -/
@[expose] noncomputable def sigmaInit3 (s u : ι → ℝ) : ℝ :=
  (s ⬝ᵥ u) / (s ⬝ᵥ s)

/-- Definitional unfolding of `sigmaInit3`. -/
theorem sigmaInit3_def (s u : ι → ℝ) :
    sigmaInit3 s u = (s ⬝ᵥ u) / (s ⬝ᵥ s) := rfl

/-- Fourth structured Barzilai–Borwein scaling initialization `(s ⬝ᵥ uHat) / (s ⬝ᵥ s)` using only
the unknown-gradient difference vector `uHat`. -/
@[expose] noncomputable def sigmaInit4 (s uHat : ι → ℝ) : ℝ :=
  (s ⬝ᵥ uHat) / (s ⬝ᵥ s)

/-- Definitional unfolding of `sigmaInit4`. -/
theorem sigmaInit4_def (s uHat : ι → ℝ) :
    sigmaInit4 s uHat = (s ⬝ᵥ uHat) / (s ⬝ᵥ s) := rfl

/-- Strict positivity of `sigmaInit1 s u` whenever `0 < s ⬝ᵥ u`. -/
theorem sigmaInit1_pos {s u : ι → ℝ} (hsu : 0 < s ⬝ᵥ u) : 0 < sigmaInit1 s u :=
  div_pos (dotProduct_self_pos_of_ne_zero (right_ne_zero_of_dotProduct_pos hsu)) hsu

/-- Strict positivity of `sigmaInit2 s uHat` whenever `0 < s ⬝ᵥ uHat`. -/
theorem sigmaInit2_pos {s uHat : ι → ℝ} (hsuHat : 0 < s ⬝ᵥ uHat) : 0 < sigmaInit2 s uHat :=
  sigmaInit1_pos hsuHat

/-- Strict positivity of `sigmaInit3 s u` whenever `0 < s ⬝ᵥ u`. -/
theorem sigmaInit3_pos {s u : ι → ℝ} (hsu : 0 < s ⬝ᵥ u) : 0 < sigmaInit3 s u :=
  div_pos hsu (dotProduct_self_pos_of_ne_zero (left_ne_zero_of_dotProduct_pos hsu))

/-- Strict positivity of `sigmaInit4 s uHat` whenever `0 < s ⬝ᵥ uHat`. -/
theorem sigmaInit4_pos {s uHat : ι → ℝ} (hsuHat : 0 < s ⬝ᵥ uHat) : 0 < sigmaInit4 s uHat :=
  sigmaInit3_pos hsuHat

/-- **Cauchy–Schwarz dominance for structured BB initializations (`u` variant)**: whenever
`0 < s ⬝ᵥ u`, `sigmaInit3 s u ≤ sigmaInit1 s u`. -/
theorem sigmaInit3_le_sigmaInit1 {s u : ι → ℝ} (hsu : 0 < s ⬝ᵥ u) :
    sigmaInit3 s u ≤ sigmaInit1 s u := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero (left_ne_zero_of_dotProduct_pos hsu)
  rw [sigmaInit3_def, sigmaInit1_def, div_le_div_iff₀ hss hsu]
  nlinarith [dotProduct_sq_le_mul s u]

/-- **Cauchy–Schwarz dominance for structured BB initializations (`uHat` variant)**: whenever
`0 < s ⬝ᵥ uHat`, `sigmaInit4 s uHat ≤ sigmaInit2 s uHat`. -/
theorem sigmaInit4_le_sigmaInit2 {s uHat : ι → ℝ} (hsuHat : 0 < s ⬝ᵥ uHat) :
    sigmaInit4 s uHat ≤ sigmaInit2 s uHat :=
  sigmaInit3_le_sigmaInit1 hsuHat

/-- Isotropic recovery for `sigmaInit1`: on a nonzero multiple `u = c • s` of `s ≠ 0`,
`sigmaInit1 s (c • s) = c`. -/
theorem sigmaInit1_smul {c : ℝ} (hc : c ≠ 0) {s : ι → ℝ} (hs : s ≠ 0) :
    sigmaInit1 s (c • s) = c := by
  have hss : (s ⬝ᵥ s) ≠ 0 := (dotProduct_self_pos_of_ne_zero hs).ne'
  simp only [sigmaInit1_def, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [hc, hss]

/-- Isotropic recovery for `sigmaInit2`: on a nonzero multiple `uHat = c • s` of `s ≠ 0`,
`sigmaInit2 s (c • s) = c`. -/
theorem sigmaInit2_smul {c : ℝ} (hc : c ≠ 0) {s : ι → ℝ} (hs : s ≠ 0) :
    sigmaInit2 s (c • s) = c :=
  sigmaInit1_smul hc hs

/-- Isotropic recovery for `sigmaInit3`: for any `c : ℝ` and `s ≠ 0`,
`sigmaInit3 s (c • s) = c`. -/
theorem sigmaInit3_smul (c : ℝ) {s : ι → ℝ} (hs : s ≠ 0) :
    sigmaInit3 s (c • s) = c := by
  have hss : (s ⬝ᵥ s) ≠ 0 := (dotProduct_self_pos_of_ne_zero hs).ne'
  rw [sigmaInit3_def, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ c hss]

/-- Isotropic recovery for `sigmaInit4`: for any `c : ℝ` and `s ≠ 0`,
`sigmaInit4 s (c • s) = c`. -/
theorem sigmaInit4_smul (c : ℝ) {s : ι → ℝ} (hs : s ≠ 0) :
    sigmaInit4 s (c • s) = c :=
  sigmaInit3_smul c hs

/-- When `KNext` is positive semidefinite and `s ≠ 0`, including second-derivative known-Hessian
information `sbfgsSecantVec KNext s uHat` makes `sigmaInit3` at least `sigmaInit4 s uHat`. -/
theorem sigmaInit4_le_sigmaInit3_sbfgsSecantVec {KNext : Matrix ι ι ℝ}
    (hK : KNext.PosSemidef) {s : ι → ℝ} (hs : s ≠ 0) (uHat : ι → ℝ) :
    sigmaInit4 s uHat ≤ sigmaInit3 s (sbfgsSecantVec KNext s uHat) := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hquad : 0 ≤ s ⬝ᵥ (KNext *ᵥ s) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg s
  rw [sigmaInit4_def, sigmaInit3_def, sbfgsSecantVec_def, dotProduct_add]
  exact div_le_div_of_nonneg_right (by linarith) hss.le

/-- **Limited-memory S-BFGS-P equivalence for `k ≤ m`**: with constant scalar identity
initialization `A₀ = σ • 1` (`[DecidableEq ι]`), symmetric known Hessians `K (i + 1)` (`i < k`), and
nonvanishing curvature denominators, the limited-memory compact S-BFGS-P matrix coincides with the
full-memory recursive S-BFGS-P matrix `sbfgspSeq (σ • 1) K s u k` whenever `k ≤ m`. -/
theorem lsbfgsp_lm_eq_sbfgspSeq_of_le [DecidableEq ι] {m k : ℕ} (hk : k ≤ m) (σ : ℝ)
    {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ}
    (hK : ∀ i < k, (K (i + 1)).IsSymm)
    (hs : ∀ i < k, s i ⬝ᵥ (sbfgspHatSeq (σ • (1 : Matrix ι ι ℝ)) K s u i *ᵥ s i) ≠ 0)
    (hsu : ∀ i < k, s i ⬝ᵥ u i ≠ 0) :
    csbfgspMatrix (σ • (1 : Matrix ι ι ℝ)) (lmColSeq m s k) (lmColSeq m u k)
        (lmColSeq m (sbfgspHessColSeq K s) k) =
      sbfgspSeq (σ • (1 : Matrix ι ι ℝ)) K s u k := by
  have hA₀ : (σ • (1 : Matrix ι ι ℝ)).IsSymm := Matrix.isSymm_one.smul σ
  rw [csbfgspMatrix_lmColSeq_eq_csbfgspSeq_of_le hk, thrm_comp_csbfgsp hA₀ hK hs hsu]

private lemma cbfgsMatrix_cast {m₁ m₂ : ℕ} (hm : m₁ = m₂) (B₀ : Matrix ι ι ℝ)
    (S Y : Matrix ι (Fin m₂) ℝ) :
    cbfgsMatrix B₀ (S.submatrix id (Fin.cast hm)) (Y.submatrix id (Fin.cast hm)) =
      cbfgsMatrix B₀ S Y := by
  subst hm
  rfl

private lemma cbfgsMatrix_lmColSeq_eq_cbfgsSeq_of_le {m k : ℕ} (hk : k ≤ m)
    (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) :
    cbfgsMatrix B₀ (lmColSeq m s k) (lmColSeq m y k) = cbfgsSeq B₀ s y k := by
  rw [lmColSeq_eq_colMatrix_of_le hk s, lmColSeq_eq_colMatrix_of_le hk y, cbfgsSeq_def]
  exact cbfgsMatrix_cast (Nat.min_eq_left hk) B₀ _ _

/-- **Non-equivalence of default identity-initialized L-S-BFGS-M with full-memory S-BFGS-M**:
for every memory parameter `m` with `1 < m`, there exist `σ > 0`, a positive definite known-Hessian
sequence `K` (`K 0 ≠ 0`), and step-secant sequences `(s, u)` with `0 < s 0 ⬝ᵥ u 0` such that at
`k = 1 < m`, setting `B₀^M = σ • 1` (omitting `K 0`) produces a full Hessian strictly distinct from
the full-memory S-BFGS-M Hessian `K 1 + sbfgsmSeq (σ • 1) K s u 1`. -/
theorem exists_lsbfgsm_default_init_ne_sbfgsmSeq (m : ℕ) (hm : 1 < m) :
    ∃ (σ : ℝ) (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (s u : ℕ → Fin 2 → ℝ),
      0 < σ ∧
      K 0 ≠ 0 ∧
      (∀ i, (K i).PosDef) ∧
      0 < s 0 ⬝ᵥ u 0 ∧
      K 1 + csbfgsmMatrix (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (K 1)
          (lmColSeq m s 1) (lmColSeq m u 1) ≠
        K 1 + sbfgsmSeq (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) K s u 1 := by
  let σ : ℝ := 1
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let s : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![2, 0]
  have hσ : 0 < σ := one_pos
  have hK0_ne : K 0 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [K] at h00
  have hK_pd : ∀ i, (K i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hcurv0 : 0 < s 0 ⬝ᵥ u 0 := by
    norm_num [s, u, dotProduct, Fin.sum_univ_two]
  refine ⟨σ, K, s, u, hσ, hK0_ne, hK_pd, hcurv0, ?_⟩
  have hcurv : ∀ i < 1, 0 < s i ⬝ᵥ u i := fun i hi ↦ by
    interval_cases i
    exact hcurv0
  have hB₀_def : (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  have hlhs :
      K 1 + csbfgsmMatrix (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (K 1)
          (lmColSeq m s 1) (lmColSeq m u 1) =
        bfgsStep (1 : Matrix (Fin 2) (Fin 2) ℝ) (s 0) (u 0) := by
    rw [csbfgsmMatrix_add_eq_cbfgsMatrix, cbfgsMatrix_lmColSeq_eq_cbfgsSeq_of_le hm.le,
      ← bfgsSeq_eq_cbfgsSeq hB₀_def hcurv, bfgsSeq_succ, bfgsSeq_zero]
    simp [σ]
  have hrhs :
      K 1 + sbfgsmSeq (σ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) K s u 1 =
        bfgsStep ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (s 0) (u 0) := by
    rw [add_comm, ← sbfgsmFullSeq_def, sbfgsmFullSeq_eq_bfgsSeq, bfgsSeq_succ, bfgsSeq_zero]
    have hsum : σ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + K 0 = (2 : ℝ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [σ, K]
    rw [hsum]
  rw [hlhs, hrhs]
  intro heq
  have h11 := congr_fun (congr_fun heq 1) 1
  norm_num [bfgsStep_apply, s, u, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h11

end Initializations

/-! ### Section 3: Search Directions, Compact Inverse Evaluation, and Sign Analysis -/

section SearchDirections

/-- Primal structured quasi-Newton search direction `-(K + A)⁻¹ *ᵥ g` solving
`(K + A) *ᵥ p = -g`. -/
@[expose] noncomputable def sbfgsSearchDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K A : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ :=
  -((K + A)⁻¹ *ᵥ g)

/-- Definitional unfolding of `sbfgsSearchDir`. -/
theorem sbfgsSearchDir_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K A : Matrix ι ι ℝ) (g : ι → ℝ) :
    sbfgsSearchDir K A g = -((K + A)⁻¹ *ᵥ g) := rfl

/-- Componentwise evaluation of `sbfgsSearchDir`. -/
@[simp, grind =]
theorem sbfgsSearchDir_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K A : Matrix ι ι ℝ) (g : ι → ℝ) (i : ι) :
    sbfgsSearchDir K A g i = -((K + A)⁻¹ *ᵥ g) i := rfl

/-- Linear-system identity `(K + A) *ᵥ sbfgsSearchDir K A g = -g` when `K + A` is invertible. -/
theorem mulVec_sbfgsSearchDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K A : Matrix ι ι ℝ} (hKA : IsUnit (K + A)) (g : ι → ℝ) :
    (K + A) *ᵥ sbfgsSearchDir K A g = -g := by
  rw [sbfgsSearchDir_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (K + A) ((Matrix.isUnit_iff_isUnit_det _).mp hKA), Matrix.one_mulVec]

/-- Uniqueness characterization of the linear system `(K + A) *ᵥ p = -g` when `K + A` is a unit. -/
theorem mulVec_eq_neg_iff_eq_sbfgsSearchDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K A : Matrix ι ι ℝ} (hKA : IsUnit (K + A)) (p g : ι → ℝ) :
    (K + A) *ᵥ p = -g ↔ p = sbfgsSearchDir K A g := by
  constructor
  · intro hp
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hKA
    calc p = ((K + A)⁻¹ * (K + A)) *ᵥ p := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (K + A)⁻¹ *ᵥ ((K + A) *ᵥ p) := (Matrix.mulVec_mulVec p _ _).symm
      _ = sbfgsSearchDir K A g := by rw [hp, Matrix.mulVec_neg, sbfgsSearchDir_def]
  · rintro rfl
    exact mulVec_sbfgsSearchDir hKA g

/-- Strict descent `g ⬝ᵥ sbfgsSearchDir K A g < 0` whenever `K + A` is positive definite and
`g ≠ 0`. -/
theorem dotProduct_sbfgsSearchDir_lt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K A : Matrix ι ι ℝ} {g : ι → ℝ} (hKA : (K + A).PosDef) (hg : g ≠ 0) :
    g ⬝ᵥ sbfgsSearchDir K A g < 0 := by
  rw [sbfgsSearchDir_def, dotProduct_neg]
  have hpos : 0 < g ⬝ᵥ ((K + A)⁻¹ *ᵥ g) := by
    simpa only [star_trivial] using hKA.inv.dotProduct_mulVec_pos hg
  linarith

/-- Matrix-free compact L-S-BFGS-M search direction under identity-scaled initialization
`B₀^M = σ • 1`:
`-(σ⁻¹ • g) - [S, U] [TUᵀ (DU + σ⁻¹ Uᵀ U) TU, -σ⁻¹ TUᵀ ; -σ⁻¹ TU, 0] [Sᵀ g ; Uᵀ g]`, where
`TU = (upperTriPart (Sᵀ * U))⁻¹` and `DU = diagPart (Sᵀ * U)`. -/
@[expose] noncomputable def lsbfgsmSearchDir {ι : Type*} [Fintype ι] {m : ℕ}
    (σ : ℝ) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) : ι → ℝ :=
  let TU := (upperTriPart (Sᵀ * U))⁻¹
  let DU := diagPart (Sᵀ * U)
  (-(σ⁻¹ • g)) -
    Matrix.fromCols S U *ᵥ
      (Matrix.fromBlocks
        (TUᵀ * (DU + σ⁻¹ • (Uᵀ * U)) * TU) (-(σ⁻¹ • TUᵀ))
        (-(σ⁻¹ • TU)) 0 *ᵥ
        Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ g))

/-- Definitional unfolding of `lsbfgsmSearchDir`. -/
theorem lsbfgsmSearchDir_def {ι : Type*} [Fintype ι] {m : ℕ}
    (σ : ℝ) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    lsbfgsmSearchDir σ S U g =
      let TU := (upperTriPart (Sᵀ * U))⁻¹
      let DU := diagPart (Sᵀ * U)
      (-(σ⁻¹ • g)) -
        Matrix.fromCols S U *ᵥ
          (Matrix.fromBlocks
            (TUᵀ * (DU + σ⁻¹ • (Uᵀ * U)) * TU) (-(σ⁻¹ • TUᵀ))
            (-(σ⁻¹ • TU)) 0 *ᵥ
            Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ g)) := rfl

private lemma inv_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : σ ≠ 0) :
    (σ • (1 : Matrix ι ι ℝ))⁻¹ = σ⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ, one_smul, Matrix.one_mul]

/-- Algebraic identity equating `lsbfgsmSearchDir σ S U g` to
`-(icsbfgsmMatrix (σ⁻¹ • 1) S U *ᵥ g)`. -/
theorem lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_smul_one_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (σ : ℝ) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    lsbfgsmSearchDir σ S U g =
      -(icsbfgsmMatrix (σ⁻¹ • (1 : Matrix ι ι ℝ)) S U *ᵥ g) := by
  set H₀ : Matrix ι ι ℝ := σ⁻¹ • 1
  have hHU : H₀ * U = σ⁻¹ • U := by simp [H₀]
  have hUHT : Uᵀ * H₀ᵀ = σ⁻¹ • Uᵀ := by simp [H₀]
  have hUHU : Uᵀ * H₀ * U = σ⁻¹ • (Uᵀ * U) := by simp [H₀]
  have hH₀g : H₀ *ᵥ g = σ⁻¹ • g := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [icsbfgsmMatrix_def, Matrix.add_mulVec, hH₀g, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hHU, hUHT, Matrix.fromRows_mulVec, Matrix.smul_mulVec, icsbfgsmMiddle_def]
  dsimp only
  rw [hUHU, lsbfgsmSearchDir_def]
  dsimp only
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec,
    Matrix.fromCols_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, Matrix.mulVec_zero,
    add_zero, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
    Matrix.mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- When `σ ≠ 0`, `lsbfgsmSearchDir σ S U g` equals `-(icsbfgsmMatrix (σ • 1)⁻¹ S U *ᵥ g)`. -/
theorem lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {σ : ℝ} (hσ : σ ≠ 0) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    lsbfgsmSearchDir σ S U g =
      -(icsbfgsmMatrix (σ • (1 : Matrix ι ι ℝ))⁻¹ S U *ᵥ g) := by
  rw [inv_smul_one_eq hσ, lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_smul_one_mulVec]

/-- Under `0 < σ` and positive diagonal curvatures `0 < (Sᵀ * U) j j`, `lsbfgsmSearchDir σ S U g`
coincides with the primal search direction `sbfgsSearchDir Kk (csbfgsmMatrix (σ • 1) Kk S U) g`. -/
theorem lsbfgsmSearchDir_eq_sbfgsSearchDir
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {σ : ℝ} (hσ : 0 < σ) (Kk : Matrix ι ι ℝ) {S U : Matrix ι (Fin m) ℝ}
    (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) (g : ι → ℝ) :
    lsbfgsmSearchDir σ S U g =
      sbfgsSearchDir Kk (csbfgsmMatrix (σ • (1 : Matrix ι ι ℝ)) Kk S U) g := by
  have hB₀ : (σ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hσ
  rw [sbfgsSearchDir_def, (inv_add_csbfgsmMatrix_eq_icsbfgsmMatrix (Kk := Kk) hB₀ hcurv).1,
    lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_mulVec hσ.ne']

/-- Strict descent `g ⬝ᵥ lsbfgsmSearchDir σ S U g < 0` whenever `0 < σ`, all diagonal curvature
entries `(Sᵀ * U) j j` are positive, and `g ≠ 0`. -/
theorem dotProduct_lsbfgsmSearchDir_lt_zero
    {ι : Type*} [Fintype ι] {m : ℕ}
    {σ : ℝ} (hσ : 0 < σ) {S U : Matrix ι (Fin m) ℝ}
    (hcurv : ∀ j : Fin m, 0 < (Sᵀ * U) j j) {g : ι → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ lsbfgsmSearchDir σ S U g < 0 := by
  classical
  rw [lsbfgsmSearchDir_eq_neg_icsbfgsmMatrix_smul_one_mulVec]
  exact dotProduct_neg_icsbfgsmMatrix_mulVec_lt_zero
    (Matrix.PosDef.one.smul (inv_pos.mpr hσ)) hcurv hg

/-- Single-solve transpose identity for general symmetric `H₀`: for `Θ = [S, H₀ U]`,
`Θᵀ *ᵥ g = Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ (H₀ *ᵥ g))`, requiring only one linear solve `H₀ *ᵥ g`. -/
theorem transpose_fromCols_mul_mulVec_of_isSymm {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    (Matrix.fromCols S (H₀ * U))ᵀ *ᵥ g = Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ (H₀ *ᵥ g)) := by
  rw [Matrix.transpose_fromCols, Matrix.transpose_mul, hH₀.eq, Matrix.fromRows_mulVec,
    Matrix.mulVec_mulVec]

/-- General-`H₀` compact inverse S-BFGS-M search-direction formula with the correct minus sign:
`-(icsbfgsmMatrix H₀ S U *ᵥ g) = -(H₀ *ᵥ g) - Θ *ᵥ (icsbfgsmMiddle H₀ S U *ᵥ (Θᵀ *ᵥ g))` where
`Θ = Matrix.fromCols S (H₀ * U)`. -/
theorem neg_icsbfgsmMatrix_mulVec {ι : Type*} [Fintype ι] {m : ℕ}
    (H₀ : Matrix ι ι ℝ) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    -(icsbfgsmMatrix H₀ S U *ᵥ g) =
      -(H₀ *ᵥ g) -
        Matrix.fromCols S (H₀ * U) *ᵥ
          (icsbfgsmMiddle H₀ S U *ᵥ ((Matrix.fromCols S (H₀ * U))ᵀ *ᵥ g)) := by
  rw [icsbfgsmMatrix_eq_add_mul_transpose, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  abel

/-- Repaired single-solve general-`H₀` search-direction identity for symmetric `H₀`:
`-(icsbfgsmMatrix H₀ S U *ᵥ g) =
-(H₀ *ᵥ g) - [S, H₀ U] *ᵥ (icsbfgsmMiddle H₀ S U *ᵥ Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ (H₀ *ᵥ g)))`. -/
theorem neg_icsbfgsmMatrix_mulVec_of_isSymm {ι : Type*} [Fintype ι] {m : ℕ}
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm) (S U : Matrix ι (Fin m) ℝ) (g : ι → ℝ) :
    -(icsbfgsmMatrix H₀ S U *ᵥ g) =
      -(H₀ *ᵥ g) -
        Matrix.fromCols S (H₀ * U) *ᵥ
          (icsbfgsmMiddle H₀ S U *ᵥ Sum.elim (Sᵀ *ᵥ g) (Uᵀ *ᵥ (H₀ *ᵥ g))) := by
  rw [neg_icsbfgsmMatrix_mulVec, transpose_fromCols_mul_mulVec_of_isSymm hH₀]

end SearchDirections

/-! ### Section 4: Fréchet Gradient/Hessian Helpers and Erratum 1 Counterexample -/

section CalculusBridgeAndErratum1

/-- Continuous linear functional `v ↦ w ⬝ᵥ v` on `ι → ℝ` representing a Euclidean gradient vector
`w : ι → ℝ` in `HasFDerivAt`. -/
@[expose] noncomputable def dotProductCLM {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, w i • ContinuousLinearMap.proj i

/-- Definitional unfolding of `dotProductCLM`. -/
theorem dotProductCLM_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    dotProductCLM w = ∑ i : ι, w i • ContinuousLinearMap.proj i := rfl

/-- Evaluating `dotProductCLM w` on `v` computes `w ⬝ᵥ v`. -/
@[simp, grind =]
theorem dotProductCLM_apply {ι : Type*} [Fintype ι] (w v : ι → ℝ) :
    dotProductCLM w v = w ⬝ᵥ v := by
  simp [dotProductCLM_def, dotProduct]

/-- Continuous linear endomorphism `v ↦ M *ᵥ v` on `ι → ℝ` representing a Hessian matrix
`M : Matrix ι ι ℝ` in `HasFDerivAt`. -/
@[expose] noncomputable def mulVecCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductCLM (M i)

/-- Definitional unfolding of `mulVecCLM`. -/
theorem mulVecCLM_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    mulVecCLM M = ContinuousLinearMap.pi fun i ↦ dotProductCLM (M i) := rfl

/-- Evaluating `mulVecCLM M` on `v` computes `M *ᵥ v`. -/
@[simp, grind =]
theorem mulVecCLM_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    mulVecCLM M v = M *ᵥ v := by
  ext i
  simp [mulVecCLM_def, Matrix.mulVec]

private lemma hasDerivAt_ray {ι : Type*} [Finite ι] (x p : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ x + τ • p) p t := by
  cases nonempty_fintype ι
  simpa using ((hasDerivAt_id t).smul_const p).const_add x

private lemma hasDerivAt_line_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {g : ι → ℝ} {x p : ι → ℝ} {t : ℝ}
    (hf : HasFDerivAt f (dotProductCLM g) (x + t • p)) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • p)) (p ⬝ᵥ g) t := by
  have hcomp : HasDerivAt (fun τ : ℝ ↦ f (x + τ • p)) (dotProductCLM g p) t :=
    hf.comp_hasDerivAt t (hasDerivAt_ray x p t)
  rwa [dotProductCLM_apply, dotProduct_comm] at hcomp

/-- **Directional-gradient characterization of the strong Wolfe conditions**: when `f` has Fréchet
gradients `gradF x` at `x` and `gradF (x + α • p)` at `x + α • p`, the scalar strong Wolfe
predicate `Optimization.SatisfiesStrongWolfe (fun t ↦ f (x + t • p)) c₁ c₂ α` is equivalent to
`0 < α`, Armijo sufficient decrease `f (x + α • p) ≤ f x + c₁ * α * (p ⬝ᵥ gradF x)`, and strong
directional-gradient curvature `|p ⬝ᵥ gradF (x + α • p)| ≤ c₂ * |p ⬝ᵥ gradF x|`. -/
theorem satisfiesStrongWolfe_line_iff {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {gradF : (ι → ℝ) → ι → ℝ} {x p : ι → ℝ} {c₁ c₂ α : ℝ}
    (hfx : HasFDerivAt f (dotProductCLM (gradF x)) x)
    (hfα : HasFDerivAt f (dotProductCLM (gradF (x + α • p))) (x + α • p)) :
    Optimization.SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α ↔
      0 < α ∧
        f (x + α • p) ≤ f x + c₁ * α * (p ⬝ᵥ gradF x) ∧
        |p ⬝ᵥ gradF (x + α • p)| ≤ c₂ * |p ⬝ᵥ gradF x| := by
  have hx0 : HasFDerivAt f (dotProductCLM (gradF x)) (x + (0 : ℝ) • p) := by
    simpa only [zero_smul, add_zero] using hfx
  have hd0 := hasDerivAt_line_of_hasFDerivAt hx0
  have hdα := hasDerivAt_line_of_hasFDerivAt hfα
  simpa only [zero_smul, add_zero] using Optimization.satisfiesStrongWolfe_iff_of_hasDerivAt hd0 hdα

private lemma hasFDerivAt_coord_pow {ι : Type*} [Finite ι] (i : ι) (n : ℕ) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ (y i) ^ n)
      (((n : ℝ) * (x i) ^ (n - 1)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) x := by
  cases nonempty_fintype ι
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt (x := x)
  exact (hp.pow n).congr_fderiv (by
    ext v
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul])

private lemma hasFDerivAt_fin2_quad (a b : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ a * (y 0) ^ 2 + b * (y 1) ^ 2)
      (dotProductCLM ![2 * a * x 0, 2 * b * x 1]) x := by
  have h0 := (hasFDerivAt_coord_pow (0 : Fin 2) 2 x).const_mul a
  have h1 := (hasFDerivAt_coord_pow (1 : Fin 2) 2 x).const_mul b
  refine (h0.fun_add h1).congr_fderiv ?_
  ext v
  simp only [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  norm_num
  ring

/-- **Counterexample to the literal `+` sign in the compact inverse search-direction step**:
on `Fin 2 → ℝ` with memory `m = 1`, consider the strongly convex structured quadratic
`f x = kHat x + uHat x` with `kHat x = (1/2) * ((x 0)^2 + (x 1)^2)` (`K = 1`) and
`uHat x = 2 * (x 1)^2`. Starting from `x₀ = ![-5, -1]` along `p₀ = -∇f(x₀) = ![5, 5]`, the step
`α₀ = 1 / 5` satisfies the strong Wolfe conditions with `(c₁, c₂) = (1 / 10000, 9 / 10)`, reaches
`x₁ = ![-4, 0]` with `g = ∇f(x₁) = ![-4, 0] ≠ 0`, and produces `S = [s₀]`, `U = [u₀]` with
`0 < (Sᵀ * U) 0 0` and positive Barzilai–Borwein scaling `σ = sigmaInit1 s₀ u₀ > 0`
(`H₀ = σ⁻¹ • 1`, `H₀.PosDef`). Yet the `+`-sign vector
`pPlus = -(H₀ *ᵥ g) + Θ *ᵥ (icsbfgsmMiddle H₀ S U *ᵥ (Θᵀ *ᵥ g))` satisfies both
`pPlus ≠ sbfgsSearchDir K₁ (csbfgsmMatrix (σ • 1) K₁ S U) g` and `0 < g ⬝ᵥ pPlus` (strict ascent).
-/
theorem erratum1_alg1_plus_sign_ascent :
    ∃ (f kHat uHat : (Fin 2 → ℝ) → ℝ)
      (gradF gradK gradU : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (K₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ p₀ x₁ : Fin 2 → ℝ) (α₀ σ : ℝ)
      (S U : Matrix (Fin 2) (Fin 1) ℝ),
      ContDiff ℝ (⊤ : ℕ∞) kHat ∧
      ContDiff ℝ (⊤ : ℕ∞) uHat ∧
      (∀ x, f x = kHat x + uHat x) ∧
      (∀ x, HasFDerivAt kHat (dotProductCLM (gradK x)) x) ∧
      (∀ x, HasFDerivAt uHat (dotProductCLM (gradU x)) x) ∧
      (∀ x, HasFDerivAt f (dotProductCLM (gradF x)) x) ∧
      (∀ x, HasFDerivAt gradK (mulVecCLM K₁) x) ∧
      K₁.PosDef ∧
      p₀ = -gradF x₀ ∧
      x₁ = x₀ + α₀ • p₀ ∧
      Optimization.SatisfiesStrongWolfe (fun t ↦ f (x₀ + t • p₀)) (1 / 10000) (9 / 10) α₀ ∧
      (∀ i, S i 0 = (x₁ - x₀) i) ∧
      (∀ i, U i 0 = sbfgsSecantVec K₁ (x₁ - x₀) (gradU x₁ - gradU x₀) i) ∧
      0 < (Sᵀ * U) 0 0 ∧
      σ = sigmaInit1 (x₁ - x₀) (sbfgsSecantVec K₁ (x₁ - x₀) (gradU x₁ - gradU x₀)) ∧
      0 < σ ∧
      (σ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      gradF x₁ ≠ 0 ∧
      (let H₀ : Matrix (Fin 2) (Fin 2) ℝ := σ⁻¹ • 1
       let g := gradF x₁
       let Θ := Matrix.fromCols S (H₀ * U)
       let pPlus := -(H₀ *ᵥ g) + Θ *ᵥ (icsbfgsmMiddle H₀ S U *ᵥ (Θᵀ *ᵥ g))
       pPlus ≠ sbfgsSearchDir K₁ (csbfgsmMatrix (σ • 1) K₁ S U) g ∧
         0 < g ⬝ᵥ pPlus) := by
  let kHat : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2
  let uHat : (Fin 2 → ℝ) → ℝ := fun x ↦ 2 * (x 1) ^ 2
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0) ^ 2 + (5 / 2) * (x 1) ^ 2
  let gradF : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0, 5 * x 1]
  let gradK : (Fin 2 → ℝ) → Fin 2 → ℝ := id
  let gradU : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![0, 4 * x 1]
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x₀ : Fin 2 → ℝ := ![-5, -1]
  let p₀ : Fin 2 → ℝ := ![5, 5]
  let α₀ : ℝ := 1 / 5
  let x₁ : Fin 2 → ℝ := ![-4, 0]
  let s₀ : Fin 2 → ℝ := x₁ - x₀
  let u₀ : Fin 2 → ℝ := sbfgsSecantVec K₁ s₀ (gradU x₁ - gradU x₀)
  let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ s₀ i
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ u₀ i
  let σ : ℝ := sigmaInit1 s₀ u₀
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let pr1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hk_smooth : ContDiff ℝ (⊤ : ℕ∞) kHat :=
    (ContDiff.mul contDiff_const (pr0.contDiff.pow 2)).add
      (ContDiff.mul contDiff_const (pr1.contDiff.pow 2))
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) uHat := ContDiff.mul contDiff_const (pr1.contDiff.pow 2)
  have hf_sum : ∀ x, f x = kHat x + uHat x := fun x ↦ by dsimp only [f, kHat, uHat]; ring
  have hk_deriv : ∀ x, HasFDerivAt kHat (dotProductCLM (gradK x)) x := fun x ↦ by
    refine (hasFDerivAt_fin2_quad (1 / 2) (1 / 2) x).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradK]
  have hu_deriv : ∀ x, HasFDerivAt uHat (dotProductCLM (gradU x)) x := fun x ↦ by
    refine ((hasFDerivAt_coord_pow (1 : Fin 2) 2 x).const_mul 2).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradU, smul_apply]; ring
  have hf_deriv : ∀ x, HasFDerivAt f (dotProductCLM (gradF x)) x := fun x ↦ by
    refine (hasFDerivAt_fin2_quad (1 / 2) (5 / 2) x).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradF]
  have hK_deriv : ∀ x, HasFDerivAt gradK (mulVecCLM K₁) x := fun x ↦
    (hasFDerivAt_id x).congr_fderiv (by ext v i; fin_cases i <;> simp [K₁])
  have hp₀_eq : p₀ = -gradF x₀ := by ext i; fin_cases i <;> norm_num [p₀, gradF, x₀]
  have hx₁ : x₁ = x₀ + α₀ • p₀ := by ext i; fin_cases i <;> norm_num [x₁, x₀, α₀, p₀]
  have hsw : Optimization.SatisfiesStrongWolfe (fun t ↦ f (x₀ + t • p₀))
      (1 / 10000) (9 / 10) α₀ := by
    rw [satisfiesStrongWolfe_line_iff (hf_deriv x₀) (hx₁ ▸ hf_deriv x₁), ← hx₁]
    norm_num [f, gradF, x₀, x₁, p₀, α₀, dotProduct, Fin.sum_univ_two]
  have hs₀_eq : s₀ = ![1, 1] := by ext i; fin_cases i <;> norm_num [s₀, x₁, x₀]
  have hu₀_eq : u₀ = ![1, 5] := by
    ext i; fin_cases i <;>
      norm_num [u₀, sbfgsSecantVec_apply, K₁, hs₀_eq, gradU, x₁, x₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hcurv : ∀ j : Fin 1, 0 < (Sᵀ * U) j j := fun j ↦ by
    fin_cases j
    norm_num [S, U, hs₀_eq, hu₀_eq, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [Function.swap, vecHead]; norm_num
  have hσ_eq : σ = 13 / 3 := by
    norm_num [σ, sigmaInit1_def, hs₀_eq, hu₀_eq, dotProduct, Fin.sum_univ_two]
  have hσ_pos : 0 < σ := by rw [hσ_eq]; norm_num
  have hH₀_pd : (σ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hσ_pos)
  have hg_eq : gradF x₁ = ![-4, 0] := by ext i; fin_cases i <;> norm_num [gradF, x₁]
  have hg_ne : gradF x₁ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; norm_num [hg_eq] at h0
  refine ⟨f, kHat, uHat, gradF, gradK, gradU, K₁, x₀, p₀, x₁, α₀, σ, S, U,
    hk_smooth, hu_smooth, hf_sum, hk_deriv, hu_deriv, hf_deriv, hK_deriv, Matrix.PosDef.one,
    hp₀_eq, hx₁, hsw, fun _ ↦ rfl, fun _ ↦ rfl, hcurv 0, rfl, hσ_pos, hH₀_pd, hg_ne, ?_⟩
  dsimp only
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := σ⁻¹ • 1
  set g : Fin 2 → ℝ := gradF x₁
  set Θ := Matrix.fromCols S (H₀ * U)
  set pPlus := -(H₀ *ᵥ g) + Θ *ᵥ (icsbfgsmMiddle H₀ S U *ᵥ (Θᵀ *ᵥ g))
  have hTU : (upperTriPart (Sᵀ * U))⁻¹ = (Matrix.of fun _ _ ↦ (1 / 6 : ℝ)) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    norm_num [upperTriPart_apply, S, U, hs₀_eq, hu₀_eq, Matrix.mul_apply, Fin.sum_univ_two]
    dsimp only [Function.swap, vecHead]
    norm_num
  have hascent : 0 < g ⬝ᵥ pPlus := by
    have hval : g ⬝ᵥ pPlus = 16 / 39 := by
      dsimp only [pPlus, Θ, H₀]
      rw [icsbfgsmMiddle_def]
      dsimp only
      rw [hTU, hσ_eq, hg_eq]
      norm_num [diagPart_apply, S, U, hs₀_eq, hu₀_eq, Matrix.fromCols_mulVec,
        Matrix.fromBlocks_mulVec, Matrix.transpose_fromCols, Matrix.fromRows_mulVec,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fintype.sum_unique]
      dsimp only [Function.swap, vecHead]
      norm_num
    rw [hval]
    norm_num
  have hp_ne : pPlus ≠ sbfgsSearchDir K₁ (csbfgsmMatrix (σ • 1) K₁ S U) g := by
    intro heq
    have hdesc : g ⬝ᵥ sbfgsSearchDir K₁ (csbfgsmMatrix (σ • 1) K₁ S U) g < 0 := by
      rw [← lsbfgsmSearchDir_eq_sbfgsSearchDir hσ_pos K₁ hcurv g]
      exact dotProduct_lsbfgsmSearchDir_lt_zero hσ_pos hcurv hg_ne
    rw [← heq] at hdesc
    linarith
  exact ⟨hp_ne, hascent⟩

end CalculusBridgeAndErratum1

/-! ### Section 5: Strong Wolfe + Structured Curvature and Regularization -/

section WolfeCurvatureAndRegularization

/-- Under Loewner-nondecreasing known Hessians `K` along the forward ray `x + t • p`
(`0 ≤ t ≤ α`), any strong Wolfe step `α` with `c₂ < 1` along a descent direction
`p ⬝ᵥ (gradK x + gradU x) < 0` automatically satisfies strict structured curvature
`0 < (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x)`. -/
theorem pos_curv_of_strongWolfe_of_loewner_mono {ι : Type*} [Fintype ι]
    {kHat uHat : (ι → ℝ) → ℝ} {gradK gradU : (ι → ℝ) → ι → ℝ}
    {K : (ι → ℝ) → Matrix ι ι ℝ} {x p : ι → ℝ} {c₁ c₂ α : ℝ}
    (hk : ∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y)
    (hu : ∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y)
    (hK : ∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y)
    (hdesc : p ⬝ᵥ (gradK x + gradU x) < 0)
    (hc₂ : c₂ < 1)
    (hmono : ∀ (β : ℝ), 0 < β → ∀ t ∈ Set.Icc 0 β,
      p ⬝ᵥ (K (x + t • p) *ᵥ p) ≤ p ⬝ᵥ (K (x + β • p) *ᵥ p))
    (hsw : Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ kHat (x + t • p) + uHat (x + t • p)) c₁ c₂ α) :
    0 < (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) := by
  have hd_f : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ kHat (x + τ • p) + uHat (x + τ • p))
      (p ⬝ᵥ (gradK (x + t • p) + gradU (x + t • p))) t := fun t ↦ by
    have hsum := (hasDerivAt_line_of_hasFDerivAt (hk (x + t • p))).fun_add
      (hasDerivAt_line_of_hasFDerivAt (hu (x + t • p)))
    rwa [← dotProduct_add] at hsum
  have hsw_iff := (Optimization.satisfiesStrongWolfe_iff_of_hasDerivAt (hd_f 0) (hd_f α)).mp hsw
  simp only [zero_smul, add_zero] at hsw_iff
  rcases hsw_iff with ⟨hα_pos, _, habs⟩
  have hlow : -(c₂ * |p ⬝ᵥ (gradK x + gradU x)|) ≤
      p ⬝ᵥ (gradK (x + α • p) + gradU (x + α • p)) := (abs_le.mp habs).1
  rw [abs_of_neg hdesc] at hlow
  have hdiff_gradF :
      0 < p ⬝ᵥ (gradK (x + α • p) + gradU (x + α • p)) - p ⬝ᵥ (gradK x + gradU x) := by
    nlinarith
  let ψ : ℝ → ℝ := fun t ↦ ∑ i : ι, p i * gradK (x + t • p) i
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (p ⬝ᵥ (K (x + t • p) *ᵥ p)) t := fun t ↦ by
    have hcoord : ∀ i : ι,
        HasFDerivAt (fun z ↦ gradK z i) (dotProductCLM (K (x + t • p) i)) (x + t • p) := by
      have hpi := hK (x + t • p)
      rwa [mulVecCLM_def, hasFDerivAt_pi] at hpi
    have hsum : HasDerivAt ψ (∑ i : ι, p i * (p ⬝ᵥ K (x + t • p) i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_line_of_hasFDerivAt (hcoord i)).const_mul (p i)
    have hval : (∑ i : ι, p i * (p ⬝ᵥ K (x + t • p) i)) = p ⬝ᵥ (K (x + t • p) *ᵥ p) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm]; rfl
    rwa [hval] at hsum
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 α) :=
    fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (Set.Ioo 0 α) :=
    fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope ψ hα_pos hψ_cont hψ_diff
  rw [(hψ_deriv ξ).deriv] at hξ_eq
  have hψ_diff_val : ψ α - ψ 0 = α * (p ⬝ᵥ (K (x + ξ • p) *ᵥ p)) := by
    have hne : α - 0 ≠ 0 := sub_ne_zero.mpr hα_pos.ne'
    have hmul := (eq_div_iff hne).mp hξ_eq
    linarith
  have hK_mono : p ⬝ᵥ (K (x + ξ • p) *ᵥ p) ≤ p ⬝ᵥ (K (x + α • p) *ᵥ p) :=
    hmono α hα_pos ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  have hgradK_le :
      p ⬝ᵥ gradK (x + α • p) - p ⬝ᵥ gradK x ≤ α * (p ⬝ᵥ (K (x + α • p) *ᵥ p)) := by
    have hψ_eq : ∀ t : ℝ, ψ t = p ⬝ᵥ gradK (x + t • p) := fun _ ↦ rfl
    rw [hψ_eq α, hψ_eq 0, zero_smul, add_zero] at hψ_diff_val
    have hle := mul_le_mul_of_nonneg_left hK_mono hα_pos.le
    linarith
  have hcurv_expand :
      (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) =
        α * (α * (p ⬝ᵥ (K (x + α • p) *ᵥ p)) +
          (p ⬝ᵥ gradU (x + α • p) - p ⬝ᵥ gradU x)) := by
    rw [sbfgsSecantVec_def, Matrix.mulVec_smul, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hinner_pos :
      0 < α * (p ⬝ᵥ (K (x + α • p) *ᵥ p)) + (p ⬝ᵥ gradU (x + α • p) - p ⬝ᵥ gradU x) := by
    simp only [dotProduct_add] at hdiff_gradF
    linarith
  rw [hcurv_expand]
  exact mul_pos hα_pos hinner_pos

/-- **Existence of a strong Wolfe step with positive structured curvature**: for a structured
objective `f = kHat + uHat` bounded below along the ray `x + t • p` (`t ≥ 0`) with descent
direction `p ⬝ᵥ (gradK x + gradU x) < 0`, `0 < c₁ < 1`, `c₁ ≤ c₂ < 1`, and Loewner-nondecreasing
`K` along the ray, there exists `α > 0` satisfying both `Optimization.SatisfiesStrongWolfe` and
`0 < (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x)`. -/
theorem exists_strongWolfe_and_pos_curv_of_loewner_mono {ι : Type*} [Fintype ι]
    {kHat uHat : (ι → ℝ) → ℝ} {gradK gradU : (ι → ℝ) → ι → ℝ}
    {K : (ι → ℝ) → Matrix ι ι ℝ} {x p : ι → ℝ} {c₁ c₂ : ℝ}
    (hk : ∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y)
    (hu : ∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y)
    (hK : ∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y)
    (hbdd : BddBelow ((fun t : ℝ ↦ kHat (x + t • p) + uHat (x + t • p)) '' Set.Ici 0))
    (hdesc : p ⬝ᵥ (gradK x + gradU x) < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (hc₂_lt : c₂ < 1)
    (hmono : ∀ (α : ℝ), 0 < α → ∀ t ∈ Set.Icc 0 α,
      p ⬝ᵥ (K (x + t • p) *ᵥ p) ≤ p ⬝ᵥ (K (x + α • p) *ᵥ p)) :
    ∃ α > 0,
      Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ kHat (x + t • p) + uHat (x + t • p)) c₁ c₂ α ∧
      0 < (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun τ : ℝ ↦ kHat (x + τ • p) + uHat (x + τ • p))
        (p ⬝ᵥ (gradK (x + t • p) + gradU (x + t • p))) t := fun t _ ↦ by
    have hfk := hasDerivAt_line_of_hasFDerivAt (hk (x + t • p))
    have hfu := hasDerivAt_line_of_hasFDerivAt (hu (x + t • p))
    have hsum := hfk.fun_add hfu
    rwa [← dotProduct_add] at hsum
  have hd0 : p ⬝ᵥ (gradK (x + (0 : ℝ) • p) + gradU (x + (0 : ℝ) • p)) < 0 := by
    simpa only [zero_smul, add_zero] using hdesc
  obtain ⟨α, hα_pos, hsw⟩ :=
    Optimization.exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow
      hd hbdd hd0 hc₁ hc₁_lt hc₁₂
  exact ⟨α, hα_pos, hsw,
    pos_curv_of_strongWolfe_of_loewner_mono hk hu hK hdesc hc₂_lt hmono hsw⟩

/-- When `gradK` has constant Fréchet derivative `mulVecCLM K₀`, the structured secant vector
`sbfgsSecantVec K₀ (y - x) (gradU y - gradU x)` equals the full gradient difference
`(gradK y + gradU y) - (gradK x + gradU x)`. -/
theorem sbfgsSecantVec_eq_grad_diff_of_const_hessian {ι : Type*} [Fintype ι]
    {gradK gradU : (ι → ℝ) → ι → ℝ} {K₀ : Matrix ι ι ℝ}
    (hK : ∀ z, HasFDerivAt gradK (mulVecCLM K₀) z) (x y : ι → ℝ) :
    sbfgsSecantVec K₀ (y - x) (gradU y - gradU x) =
      (gradK y + gradU y) - (gradK x + gradU x) := by
  have hgradK_diff : K₀ *ᵥ (y - x) = gradK y - gradK x := by
    ext i
    let ψ : ℝ → ℝ := fun t ↦ gradK (x + t • (y - x)) i
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((K₀ *ᵥ (y - x)) i) t := fun t ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ gradK (x + τ • (y - x))) (K₀ *ᵥ (y - x)) t := by
        have hc : HasDerivAt (fun τ : ℝ ↦ gradK (x + τ • (y - x)))
            (mulVecCLM K₀ (y - x)) t :=
          (hK (x + t • (y - x))).comp_hasDerivAt t (hasDerivAt_ray x (y - x) t)
        rwa [mulVecCLM_apply] at hc
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t h1
    obtain ⟨ξ, _, hξ_eq⟩ := exists_deriv_eq_slope ψ zero_lt_one
      (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt)
    rw [(hψ_deriv ξ).deriv] at hξ_eq
    simp only [ψ, one_smul, zero_smul, add_zero, sub_zero, div_one, add_sub_cancel] at hξ_eq
    simpa [Pi.sub_apply] using hξ_eq
  rw [sbfgsSecantVec_def, hgradK_diff]
  abel

/-- **Constant-Hessian strong Wolfe + positive structured curvature corollary**: when `gradK` has
constant Hessian `K₀`, the structured secant vector along `α • p` equals the full gradient
difference `(gradK (x + α • p) + gradU (x + α • p)) - (gradK x + gradU x)` and there exists `α > 0`
satisfying both strong Wolfe and strict structured curvature. -/
theorem exists_strongWolfe_and_pos_curv_of_const_hessian {ι : Type*} [Fintype ι]
    {kHat uHat : (ι → ℝ) → ℝ} {gradK gradU : (ι → ℝ) → ι → ℝ}
    {K₀ : Matrix ι ι ℝ} {x p : ι → ℝ} {c₁ c₂ : ℝ}
    (hk : ∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y)
    (hu : ∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y)
    (hK : ∀ y, HasFDerivAt gradK (mulVecCLM K₀) y)
    (hbdd : BddBelow ((fun t : ℝ ↦ kHat (x + t • p) + uHat (x + t • p)) '' Set.Ici 0))
    (hdesc : p ⬝ᵥ (gradK x + gradU x) < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (hc₂_lt : c₂ < 1) :
    ∃ α > 0,
      sbfgsSecantVec K₀ (α • p) (gradU (x + α • p) - gradU x) =
        (gradK (x + α • p) + gradU (x + α • p)) - (gradK x + gradU x) ∧
      Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ kHat (x + t • p) + uHat (x + t • p)) c₁ c₂ α ∧
      0 < (α • p) ⬝ᵥ sbfgsSecantVec K₀ (α • p) (gradU (x + α • p) - gradU x) := by
  obtain ⟨α, hα_pos, hsw, hcurv⟩ :=
    exists_strongWolfe_and_pos_curv_of_loewner_mono
      (K := fun _ ↦ K₀) hk hu hK hbdd hdesc hc₁ hc₁_lt hc₁₂ hc₂_lt
      (fun _ _ _ _ ↦ le_rfl)
  have hsec := sbfgsSecantVec_eq_grad_diff_of_const_hessian (gradU := gradU) hK x (x + α • p)
  rw [add_sub_cancel_left] at hsec
  exact ⟨α, hα_pos, hsec, hsw, hcurv⟩

/-- **Counterexample showing necessity of Loewner monotonicity for strong Wolfe + positive
structured curvature**: for every `0 < c₁ < 1` and `c₁ ≤ c₂ < 1`, there exist $C^\infty$ functions
`kHat, uHat : (Fin 1 → ℝ) → ℝ` whose sum `f = kHat + uHat` is globally 1-strongly convex
(constant positive-definite Hessian `hessianF = 1`, hence bounded below along every ray) and whose
known Hessian `K y = ∇² kHat y` is strictly positive definite at every `y`, together with `x` and
steepest descent direction `p = -gradF x` (`p ⬝ᵥ gradF x < 0`), such that a strong Wolfe step
exists yet **every** strong Wolfe step `α` yields strictly negative structured curvature:
`(α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) < 0`. -/
theorem exists_smooth_stronglyConvex_no_strongWolfe_pos_curv
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) (hc₂_lt : c₂ < 1) :
    ∃ (f kHat uHat : (Fin 1 → ℝ) → ℝ)
      (gradF gradK gradU : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (hessianF : Matrix (Fin 1) (Fin 1) ℝ)
      (K : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ)
      (x p : Fin 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) kHat ∧
      ContDiff ℝ (⊤ : ℕ∞) uHat ∧
      (∀ y, f y = kHat y + uHat y) ∧
      (∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y) ∧
      (∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y) ∧
      (∀ y, HasFDerivAt f (dotProductCLM (gradF y)) y) ∧
      (∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y) ∧
      (∀ y, HasFDerivAt gradF (mulVecCLM hessianF) y) ∧
      hessianF.PosDef ∧
      (∀ y, (K y).PosDef) ∧
      BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0) ∧
      p = -gradF x ∧
      p ⬝ᵥ gradF x < 0 ∧
      (∃ α > 0, Optimization.SatisfiesStrongWolfe (fun t ↦ f (x + t • p)) c₁ c₂ α) ∧
      ∀ α : ℝ,
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x + t • p)) c₁ c₂ α →
          (α • p) ⬝ᵥ
            sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) < 0 := by
  let M : ℝ := (1 - c₂)⁻¹
  have h1c₂ : 0 < 1 - c₂ := sub_pos.mpr hc₂_lt
  have hM_pos : 0 < M := inv_pos.mpr h1c₂
  have hM_mul : M * (1 - c₂) = 1 := inv_mul_cancel₀ h1c₂.ne'
  let kHat : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2) * (y 0) ^ 2 + (M / 12) * (y 0 - 3) ^ 4
  let uHat : (Fin 1 → ℝ) → ℝ := fun y ↦ -(y 0) - (M / 12) * (y 0 - 3) ^ 4
  let f : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2) * (y 0) ^ 2 - y 0
  let gradK : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y ↦ ![y 0 + (M / 3) * (y 0 - 3) ^ 3]
  let gradU : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y ↦ ![-1 - (M / 3) * (y 0 - 3) ^ 3]
  let gradF : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y ↦ ![y 0 - 1]
  let hessianF : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun y ↦ Matrix.diagonal ![1 + M * (y 0 - 3) ^ 2]
  let x : Fin 1 → ℝ := 0
  let p : Fin 1 → ℝ := ![1]
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ ↦ y 0) := pr0.contDiff
  have hc0_sub : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ ↦ y 0 - 3) := hc0.sub contDiff_const
  have hk_smooth : ContDiff ℝ (⊤ : ℕ∞) kHat :=
    (ContDiff.mul contDiff_const (hc0.pow 2)).add (ContDiff.mul contDiff_const (hc0_sub.pow 4))
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) uHat :=
    hc0.neg.sub (ContDiff.mul contDiff_const (hc0_sub.pow 4))
  have hf_sum : ∀ y, f y = kHat y + uHat y := fun y ↦ by dsimp only [f, kHat, uHat]; ring
  have hsub_pow : ∀ (n : ℕ) (y : Fin 1 → ℝ),
      HasFDerivAt (fun z : Fin 1 → ℝ ↦ (z 0 - 3) ^ n)
        (((n : ℝ) * (y 0 - 3) ^ (n - 1)) • pr0) y := fun n y ↦ by
    have hs : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0 - (3 : ℝ)) (pr0 - 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.fun_sub
        (hasFDerivAt_const (3 : ℝ) y)
    exact (hs.pow n).congr_fderiv (by ext v; simp [nsmul_eq_mul])
  have hk_deriv : ∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y := fun y ↦ by
    refine (((hasFDerivAt_coord_pow (0 : Fin 1) 2 y).const_mul (1 / 2 : ℝ)).fun_add
      ((hsub_pow 4 y).const_mul (M / 12))).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, gradK, pr0, add_apply, smul_apply]; ring
  have hu_deriv : ∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y := fun y ↦ by
    refine ((pr0.hasFDerivAt (x := y)).neg.fun_sub
      ((hsub_pow 4 y).const_mul (M / 12))).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, gradU, pr0, sub_apply, smul_apply]; ring
  have hf_deriv : ∀ y, HasFDerivAt f (dotProductCLM (gradF y)) y := fun y ↦ by
    refine (((hasFDerivAt_coord_pow (0 : Fin 1) 2 y).const_mul (1 / 2 : ℝ)).fun_sub
      (pr0.hasFDerivAt (x := y))).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, gradF, pr0, sub_apply, smul_apply]; ring
  have hK_deriv : ∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y := fun y ↦ by
    rw [mulVecCLM_def, hasFDerivAt_pi]; intro i; fin_cases i
    refine ((pr0.hasFDerivAt (x := y)).fun_add ((hsub_pow 3 y).const_mul (M / 3))).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, K, pr0, Matrix.diagonal_apply, add_apply,
      smul_apply]; ring
  have hF_hess : ∀ y, HasFDerivAt gradF (mulVecCLM hessianF) y := fun y ↦ by
    rw [mulVecCLM_def, hasFDerivAt_pi]; intro i; fin_cases i
    refine ((pr0.hasFDerivAt (x := y)).fun_sub (hasFDerivAt_const (1 : ℝ) y)).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, hessianF, pr0, sub_apply]
  have hK_pd : ∀ y, (K y).PosDef := fun y ↦ by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i
    simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; positivity
  have hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0) := by
    refine ⟨-1, ?_⟩; rintro _ ⟨t, _, rfl⟩; dsimp only [f, x, p]
    simp only [zero_add, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one]
    nlinarith [sq_nonneg (t - 1)]
  have hp_eq : p = -gradF x := by ext i; fin_cases i; norm_num [p, gradF, x]
  have hdesc : p ⬝ᵥ gradF x < 0 := by norm_num [p, gradF, x, dotProduct]
  have hex_sw :
      ∃ α > 0, Optimization.SatisfiesStrongWolfe (fun t ↦ f (x + t • p)) c₁ c₂ α := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun τ : ℝ ↦ f (x + τ • p)) (p ⬝ᵥ gradF (x + t • p)) t := fun t _ ↦
      hasDerivAt_line_of_hasFDerivAt (hf_deriv (x + t • p))
    exact Optimization.exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow
      hd hbdd (by simpa only [zero_smul, add_zero] using hdesc) hc₁ hc₁_lt hc₁₂
  refine ⟨f, kHat, uHat, gradF, gradK, gradU, hessianF, K, x, p,
    hk_smooth, hu_smooth, hf_sum, hk_deriv, hu_deriv, hf_deriv, hK_deriv, hF_hess,
    Matrix.PosDef.one, hK_pd, hbdd, hp_eq, hdesc, hex_sw, ?_⟩
  intro α hsw
  rw [satisfiesStrongWolfe_line_iff (hf_deriv x) (hf_deriv (x + α • p))] at hsw
  rcases hsw with ⟨hα_pos, _, habs⟩
  have hgx : p ⬝ᵥ gradF x = -1 := by norm_num [p, gradF, x, dotProduct]
  have hgα : p ⬝ᵥ gradF (x + α • p) = α - 1 := by norm_num [p, gradF, x, dotProduct]
  rw [hgx, hgα, abs_neg, abs_one, mul_one] at habs
  rcases abs_le.mp habs with ⟨hlow, hupp⟩
  have hcurv_eq :
      (α • p) ⬝ᵥ sbfgsSecantVec (K (x + α • p)) (α • p) (gradU (x + α • p) - gradU x) =
        α ^ 2 * (1 + M * α * (2 / 3 * α - 3)) := by
    norm_num [sbfgsSecantVec_def, K, gradU, x, p, Matrix.mulVec, dotProduct]
    ring
  rw [hcurv_eq]
  have hMα_ge : 1 ≤ M * α := by
    rw [← hM_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
  have hprod_le : M * α * (2 / 3 * α - 3) ≤ 1 * (2 / 3 * α - 3) :=
    mul_le_mul_of_nonpos_right hMα_ge (by linarith)
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hα_pos) (by linarith)

private lemma nat_cast_lt_ten_pow (n : ℕ) : (n : ℝ) < (10 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

/-- **Existence of a `10 ^ j` positive-definite identity regularization**: for every symmetric
matrix `B : Matrix ι ι ℝ`, there exists `j : ℕ` such that `B + (10 : ℝ) ^ j • 1` is positive
definite. -/
theorem exists_pow_ten_shift_posDef {ι : Type*} [Finite ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    ∃ j : ℕ, (B + (10 : ℝ) ^ j • (1 : Matrix ι ι ℝ)).PosDef := by
  cases nonempty_fintype ι
  let M : ℝ := ∑ a : ι, ∑ b : ι, |B a b|
  obtain ⟨j, hj_le⟩ := exists_nat_ge M
  have hj : M < (10 : ℝ) ^ j := hj_le.trans_lt (nat_cast_lt_ten_pow j)
  refine ⟨j, ?_⟩
  have hHerm : (B + (10 : ℝ) ^ j • (1 : Matrix ι ι ℝ)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact hB.add (Matrix.isSymm_one.smul _)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hxx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx
  have hcoord_sq : ∀ a : ι, x a * x a ≤ x ⬝ᵥ x := fun a ↦
    Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ a)
  have hentry : ∀ a b : ι, -(|B a b| * (x ⬝ᵥ x)) ≤ x a * (B a b * x b) := fun a b ↦ by
    have hab : -(x ⬝ᵥ x) ≤ x a * x b := by
      nlinarith [sq_nonneg (x a + x b), hcoord_sq a, hcoord_sq b]
    have hab' : x a * x b ≤ x ⬝ᵥ x := by
      nlinarith [sq_nonneg (x a - x b), hcoord_sq a, hcoord_sq b]
    have habs_le : |B a b * (x a * x b)| ≤ |B a b| * (x ⬝ᵥ x) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hab, hab'⟩) (abs_nonneg _)
    have hlow := (abs_le.mp habs_le).1
    linarith
  have hB_lower : -(M * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x) := by
    have hsum_eq :
        x ⬝ᵥ (B *ᵥ x) = ∑ a : ι, ∑ b : ι, x a * (B a b * x b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hM_eq : -(M * (x ⬝ᵥ x)) = ∑ a : ι, ∑ b : ι, -(|B a b| * (x ⬝ᵥ x)) := by
      dsimp only [M]
      simp only [Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hsum_eq, hM_eq]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b
  nlinarith

/-- Petra–Chiang–Anitescu scalar damping shift `max 0 ((ε - (u + v) ⬝ᵥ s) / (s ⬝ᵥ s))`. -/
@[expose] noncomputable def pcaDampingShift {ι : Type*} [Fintype ι] (ε : ℝ) (s u v : ι → ℝ) : ℝ :=
  max 0 ((ε - (u + v) ⬝ᵥ s) / (s ⬝ᵥ s))

/-- Definitional unfolding of `pcaDampingShift`. -/
theorem pcaDampingShift_def {ι : Type*} [Fintype ι] (ε : ℝ) (s u v : ι → ℝ) :
    pcaDampingShift ε s u v = max 0 ((ε - (u + v) ⬝ᵥ s) / (s ⬝ᵥ s)) := rfl

/-- `pcaDampingShift ε s u v` is always nonnegative, and shifting `u + v` by
`pcaDampingShift ε s u v • s` enforces `ε ≤ (u + v + δ • s) ⬝ᵥ s` for every `s ≠ 0`. -/
theorem dampingShift_curv_ge {ι : Type*} [Fintype ι] (ε : ℝ) {s : ι → ℝ} (hs : s ≠ 0)
    (u v : ι → ℝ) :
    0 ≤ pcaDampingShift ε s u v ∧
      ε ≤ (u + v + pcaDampingShift ε s u v • s) ⬝ᵥ s := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  refine ⟨le_max_left _ _, ?_⟩
  have hge : (ε - (u + v) ⬝ᵥ s) / (s ⬝ᵥ s) ≤ pcaDampingShift ε s u v := le_max_right _ _
  have hmul : ε - (u + v) ⬝ᵥ s ≤ pcaDampingShift ε s u v * (s ⬝ᵥ s) :=
    (div_le_iff₀ hss).mp hge
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

end WolfeCurvatureAndRegularization

/-! ### Section 6: Erratum 2 Counterexample and Sharp Repaired Positive-Definiteness Theorems -/

section Erratum2AndRepairedPosDef

/-- **Counterexample to S-BFGS-P positive definiteness under time-varying `K_k ≻ 0`**:
there exists a $C^\infty$ globally strongly convex structured objective `f = kHat + uHat` on
`Fin 2 → ℝ` (`f x = 4 * (x 0)^2 + (x 1)^2`, `kHat x = 4 * (x 0)^2 + (1/4) * (x 0)^4 + (x 1)^2`,
`uHat x = -(1/4) * (x 0)^4`) whose known Hessian `K x = diag(8 + 3 * (x 0)^2, 2)` is strictly
positive definite at every `x : Fin 2 → ℝ`, such that starting from `A₀ = 1` (`A₀.PosDef`) and
taking two exact S-BFGS-P steps (`k = 0, 1`) satisfying strong Wolfe (`c₁ = 10⁻⁴`, `c₂ = 0.9`),
`0 < s 0 ⬝ᵥ u 0`, `0 < s 1 ⬝ᵥ u 1`, and positive definiteness at `k = 0` and `k = 1` (so no
regularization shift is triggered prior to `k = 2`), the resulting Hessian at `k = 2` has
`(K (x 2) + sbfgspSeq A₀ (fun i ↦ K (x i)) s u 2).det = -70 < 0` and fails positive definiteness
in both recursive (`sbfgspSeq`) and compact (`csbfgspSeq`) forms. -/
theorem erratum2_varying_posDef_K_not_posDef :
    ∃ (f kHat uHat : (Fin 2 → ℝ) → ℝ)
      (gradF gradK gradU : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (hessianF : Matrix (Fin 2) (Fin 2) ℝ)
      (K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (x p s u : ℕ → Fin 2 → ℝ) (α : ℕ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) kHat ∧
      ContDiff ℝ (⊤ : ℕ∞) uHat ∧
      (∀ y, f y = kHat y + uHat y) ∧
      (∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y) ∧
      (∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y) ∧
      (∀ y, HasFDerivAt f (dotProductCLM (gradF y)) y) ∧
      (∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y) ∧
      (∀ y, HasFDerivAt gradF (mulVecCLM hessianF) y) ∧
      hessianF.PosDef ∧
      (∀ y, (K y).PosDef) ∧
      A₀.PosDef ∧
      (∀ k < 2,
        let Kseq := fun i ↦ K (x i)
        (Kseq k + sbfgspSeq A₀ Kseq s u k).PosDef ∧
        (Kseq k + sbfgspSeq A₀ Kseq s u k) *ᵥ p k = -gradF (x k) ∧
        Optimization.SatisfiesStrongWolfe (fun t ↦ f (x k + t • p k)) (1 / 10000) (9 / 10) (α k) ∧
        x (k + 1) = x k + α k • p k ∧
        s k = x (k + 1) - x k ∧
        u k = sbfgsSecantVec (K (x (k + 1))) (s k) (gradU (x (k + 1)) - gradU (x k)) ∧
        0 < s k ⬝ᵥ u k) ∧
      (K (x 2) + sbfgspSeq A₀ (fun i ↦ K (x i)) s u 2).det < 0 ∧
      ¬ (K (x 2) + sbfgspSeq A₀ (fun i ↦ K (x i)) s u 2).PosDef ∧
      ¬ (K (x 2) + csbfgspSeq A₀ (fun i ↦ K (x i)) s u 2).PosDef := by
  let kHat : (Fin 2 → ℝ) → ℝ := fun y ↦ 4 * (y 0) ^ 2 + (1 / 4) * (y 0) ^ 4 + (y 1) ^ 2
  let uHat : (Fin 2 → ℝ) → ℝ := fun y ↦ -(1 / 4) * (y 0) ^ 4
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ 4 * (y 0) ^ 2 + (y 1) ^ 2
  let gradK : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![8 * y 0 + (y 0) ^ 3, 2 * y 1]
  let gradU : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![-(y 0) ^ 3, 0]
  let gradF : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![8 * y 0, 2 * y 1]
  let hessianF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![8, 2]
  let K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y ↦ Matrix.diagonal ![8 + 3 * (y 0) ^ 2, 2]
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x : ℕ → Fin 2 → ℝ
    | 0 => ![3, 2]
    | 1 => ![1, -2]
    | _ => ![0, -5 / 2]
  let p : ℕ → Fin 2 → ℝ
    | 0 => ![-2 / 3, -4 / 3]
    | _ => ![-16 / 9, -8 / 9]
  let α : ℕ → ℝ
    | 0 => 3
    | _ => 9 / 16
  let s : ℕ → Fin 2 → ℝ
    | 0 => ![-2, -4]
    | _ => ![-1, -1 / 2]
  let u : ℕ → Fin 2 → ℝ
    | 0 => ![4, -8]
    | _ => ![-7, -1]
  let pr0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let pr1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ ↦ y 0) := pr0.contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ ↦ y 1) := pr1.contDiff
  have hk_smooth : ContDiff ℝ (⊤ : ℕ∞) kHat :=
    ContDiff.add
      (ContDiff.add (ContDiff.mul contDiff_const (hc0.pow 2))
        (ContDiff.mul contDiff_const (hc0.pow 4)))
      (hc1.pow 2)
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) uHat := ContDiff.mul contDiff_const (hc0.pow 4)
  have hf_sum : ∀ y, f y = kHat y + uHat y := fun y ↦ by dsimp only [f, kHat, uHat]; ring
  have hf_deriv : ∀ y, HasFDerivAt f (dotProductCLM (gradF y)) y := fun y ↦ by
    refine (((hasFDerivAt_coord_pow (0 : Fin 2) 2 y).const_mul 4).fun_add
      (hasFDerivAt_coord_pow (1 : Fin 2) 2 y)).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradF, add_apply,
      smul_apply]; ring
  have hu_deriv : ∀ y, HasFDerivAt uHat (dotProductCLM (gradU y)) y := fun y ↦ by
    refine ((hasFDerivAt_coord_pow (0 : Fin 2) 4 y).const_mul (-(1 / 4 : ℝ))).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradU, smul_apply]; ring
  have hk_deriv : ∀ y, HasFDerivAt kHat (dotProductCLM (gradK y)) y := fun y ↦ by
    refine ((((hasFDerivAt_coord_pow (0 : Fin 2) 2 y).const_mul 4).fun_add
      ((hasFDerivAt_coord_pow (0 : Fin 2) 4 y).const_mul (1 / 4 : ℝ))).fun_add
      (hasFDerivAt_coord_pow (1 : Fin 2) 2 y)).congr_fderiv ?_
    ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, gradK, add_apply,
      smul_apply]; ring
  have hK_deriv : ∀ y, HasFDerivAt gradK (mulVecCLM (K y)) y := fun y ↦ by
    rw [mulVecCLM_def, hasFDerivAt_pi]; intro i; fin_cases i
    · refine (((pr0.hasFDerivAt (x := y)).const_mul 8).fun_add
        (hasFDerivAt_coord_pow (0 : Fin 2) 3 y)).congr_fderiv ?_
      ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, K, pr0,
        Matrix.diagonal_apply, add_apply, smul_apply]; ring
    · refine ((pr1.hasFDerivAt (x := y)).const_mul 2).congr_fderiv ?_
      ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, K, pr1,
        Matrix.diagonal_apply, smul_apply]
  have hF_hess : ∀ y, HasFDerivAt gradF (mulVecCLM hessianF) y := fun y ↦ by
    rw [mulVecCLM_def, hasFDerivAt_pi]; intro i; fin_cases i
    · refine ((pr0.hasFDerivAt (x := y)).const_mul 8).congr_fderiv ?_
      ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, hessianF, pr0,
        Matrix.diagonal_apply, smul_apply]
    · refine ((pr1.hasFDerivAt (x := y)).const_mul 2).congr_fderiv ?_
      ext v; norm_num [dotProductCLM_apply, dotProduct, Fin.sum_univ_two, hessianF, pr1,
        Matrix.diagonal_apply, smul_apply]
  have hhessF_pd : hessianF.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hK_pd : ∀ y, (K y).PosDef := fun y ↦ by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; positivity
    · norm_num
  set Kseq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ K (x i)
  have hB0_pd : (Kseq 0 + sbfgspSeq A₀ Kseq s u 0).PosDef :=
    (hK_pd (x 0)).add Matrix.PosDef.one
  have hHat0_pd : (sbfgspHatSeq A₀ Kseq s u 0).PosDef := by
    rw [sbfgspHatSeq_def, sbfgspSeq_zero]
    exact Matrix.PosDef.one.add (hK_pd (x 1))
  have hsu0 : 0 < s 0 ⬝ᵥ u 0 := by norm_num [s, u, dotProduct, Fin.sum_univ_two]
  have hsu1 : 0 < s 1 ⬝ᵥ u 1 := by norm_num [s, u, dotProduct, Fin.sum_univ_two]
  have hB1_pd : (Kseq 1 + sbfgspSeq A₀ Kseq s u 1).PosDef := by
    rw [add_comm, ← sbfgspFullSeq_def]
    exact posDef_sbfgspFullSeq_succ hHat0_pd hsu0
  have hA1_eq : sbfgspSeq A₀ Kseq s u 1 =
      Matrix.of ![![-13 / 3, -13 / 3], ![-13 / 3, 13 / 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sbfgspSeq_succ, sbfgspSeq_zero, sbfgspStep_apply, A₀, Kseq, K, x, s, u,
        Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hA2_eq : sbfgspSeq A₀ Kseq s u 2 =
      Matrix.of ![![-19 / 5, 28 / 5], ![28 / 5, -56 / 5]] := by
    rw [sbfgspSeq_succ, hA1_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sbfgspStep_apply, Kseq, K, x, s, u, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  have hB2_eq : Kseq 2 + sbfgspSeq A₀ Kseq s u 2 =
      Matrix.of ![![21 / 5, 28 / 5], ![28 / 5, -46 / 5]] := by
    rw [hA2_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Kseq, K, x]
  have hdet_B2 : (Kseq 2 + sbfgspSeq A₀ Kseq s u 2).det < 0 := by
    rw [hB2_eq, Matrix.det_fin_two]
    norm_num
  have hnot_pd_B2 : ¬ (Kseq 2 + sbfgspSeq A₀ Kseq s u 2).PosDef := fun hpd ↦
    not_lt_of_ge hpd.det_pos.le hdet_B2
  have hcomp_eq : sbfgspSeq A₀ Kseq s u 2 = csbfgspSeq A₀ Kseq s u 2 := by
    refine thrm_comp_csbfgsp Matrix.isSymm_one
      (fun i _ ↦ (hK_pd (x (i + 1))).isHermitian.isSymm) ?_ ?_
    · intro i hi
      interval_cases i
      · norm_num [sbfgspHatSeq_def, sbfgspSeq_zero, A₀, Kseq, K, x, s, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
      · rw [sbfgspHatSeq_def, hA1_eq]
        norm_num [Kseq, K, x, s, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro i hi
      interval_cases i
      · exact hsu0.ne'
      · exact hsu1.ne'
  refine ⟨f, kHat, uHat, gradF, gradK, gradU, hessianF, K, A₀, x, p, s, u, α,
    hk_smooth, hu_smooth, hf_sum, hk_deriv, hu_deriv, hf_deriv, hK_deriv, hF_hess,
    hhessF_pd, hK_pd, Matrix.PosDef.one, ?_, hdet_B2, hnot_pd_B2, hcomp_eq ▸ hnot_pd_B2⟩
  intro k hk
  dsimp only
  interval_cases k
  · have hx01 : x 1 = x 0 + α 0 • p 0 := by ext i; fin_cases i <;> norm_num [x, α, p]
    refine ⟨hB0_pd, ?_, ?_, hx01, ?_, ?_, hsu0⟩
    · ext i; fin_cases i <;>
        norm_num [sbfgspSeq_zero, A₀, Kseq, K, x, p, gradF, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · rw [satisfiesStrongWolfe_line_iff (hf_deriv (x 0)) (hx01 ▸ hf_deriv (x 1)), ← hx01]
      norm_num [f, gradF, x, p, α, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> norm_num [s, x]
    · ext i; fin_cases i <;>
        norm_num [u, s, x, K, gradU, sbfgsSecantVec_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
  · have hx12 : x 2 = x 1 + α 1 • p 1 := by ext i; fin_cases i <;> norm_num [x, α, p]
    refine ⟨hB1_pd, ?_, ?_, hx12, ?_, ?_, hsu1⟩
    · rw [hA1_eq]
      ext i; fin_cases i <;>
        norm_num [Kseq, K, x, p, gradF, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [satisfiesStrongWolfe_line_iff (hf_deriv (x 1)) (hx12 ▸ hf_deriv (x 2)), ← hx12]
      norm_num [f, gradF, x, p, α, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;> norm_num [s, x]
    · ext i; fin_cases i <;>
        norm_num [u, s, x, K, gradU, sbfgsSecantVec_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]

private lemma posDef_add_posSemidef_mat {ι : Type*} [Finite ι]
    {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    (P + Q).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hP.isHermitian.add hQ.isHermitian) fun x hx ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hp : 0 < x ⬝ᵥ (P *ᵥ x) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx
  have hq : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  linarith

private lemma posDef_sbfgspHatSeq_of_loewner_mono {ι : Type*} [Fintype ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (K 0 + A₀).PosDef)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i)
    (hmono : ∀ i ≤ k, (K (i + 1) - K i).PosSemidef) :
    (sbfgspHatSeq A₀ K s u k).PosDef := by
  have hfull : ∀ j ≤ k, (K j + sbfgspSeq A₀ K s u j).PosDef := by
    intro j hj
    induction j with
    | zero => simpa using hB₀
    | succ j ih =>
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      have hprev := ih hj_lt.le
      have hHat : (sbfgspHatSeq A₀ K s u j).PosDef := by
        have heq : sbfgspHatSeq A₀ K s u j =
            (K j + sbfgspSeq A₀ K s u j) + (K (j + 1) - K j) := by
          rw [sbfgspHatSeq_def]
          abel
        rw [heq]
        exact posDef_add_posSemidef_mat hprev (hmono j hj_lt.le)
      rw [add_comm, ← sbfgspFullSeq_def]
      exact posDef_sbfgspFullSeq_succ hHat (hcurv j hj_lt)
  have heq : sbfgspHatSeq A₀ K s u k = (K k + sbfgspSeq A₀ K s u k) + (K (k + 1) - K k) := by
    rw [sbfgspHatSeq_def]
    abel
  rw [heq]
  exact posDef_add_posSemidef_mat (hfull k le_rfl) (hmono k le_rfl)

/-- **Sharp repaired S-BFGS-P positive-definiteness theorem (Loewner-monotonicity form)**:
if `K 0 + A₀` is positive definite, `0 < s i ⬝ᵥ u i` for all `i < k`, and the known Hessians are
Loewner-nondecreasing (`(K (i + 1) - K i).PosSemidef` for all `i < k`), then the full S-BFGS-P
Hessian `K k + sbfgspSeq A₀ K s u k` is strictly positive definite. -/
theorem posDef_sbfgspFullSeq_of_loewner_mono {ι : Type*} [Fintype ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (K 0 + A₀).PosDef)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i)
    (hmono : ∀ i < k, (K (i + 1) - K i).PosSemidef) :
    (K k + sbfgspSeq A₀ K s u k).PosDef := by
  rcases k with _ | k
  · simpa using hB₀
  · have hHat := posDef_sbfgspHatSeq_of_loewner_mono hB₀
      (fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hmono i (Nat.lt_succ_of_le hi))
    rw [add_comm, ← sbfgspFullSeq_def]
    exact posDef_sbfgspFullSeq_succ hHat (hcurv k (Nat.lt_succ_self k))

/-- **Sharp repaired compact S-BFGS-P positive-definiteness theorem**: when `A₀` is symmetric,
`K 0 + A₀` is positive definite, `0 < s i ⬝ᵥ u i` for all `i < k`, and
`(K (i + 1) - K i).PosSemidef` for all `i < k`, the recursive and compact S-BFGS-P approximations
coincide and `K k + csbfgspSeq A₀ K s u k` is strictly positive definite. -/
theorem posDef_add_csbfgspSeq_of_loewner_mono {ι : Type*} [Fintype ι]
    {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hA₀ : A₀.IsSymm) (hB₀ : (K 0 + A₀).PosDef)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i)
    (hmono : ∀ i < k, (K (i + 1) - K i).PosSemidef) :
    sbfgspSeq A₀ K s u k = csbfgspSeq A₀ K s u k ∧
      (K k + csbfgspSeq A₀ K s u k).PosDef := by
  have hHat : ∀ i < k, (sbfgspHatSeq A₀ K s u i).PosDef := fun i hi ↦
    posDef_sbfgspHatSeq_of_loewner_mono hB₀
      (fun j hj ↦ hcurv j (hj.trans hi))
      (fun j hj ↦ hmono j (Nat.lt_of_le_of_lt hj hi))
  have heq := thrm_comp_csbfgsp_of_posDef hA₀ hHat hcurv
  exact ⟨heq, heq ▸ posDef_sbfgspFullSeq_of_loewner_mono hB₀ hcurv hmono⟩

/-- **Constant known-Hessian positive-definiteness specialization**: when `K i = K₀` for a constant
symmetric matrix `K₀` with `(K₀ + A₀).PosDef` and `0 < s i ⬝ᵥ u i` (`i < k`), both
`K k + sbfgspSeq A₀ K s u k` and `K k + csbfgspSeq A₀ K s u k` are strictly positive definite. -/
theorem posDef_sbfgspFullSeq_of_const {ι : Type*} [Fintype ι]
    {A₀ K₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hK₀ : K₀.IsSymm) (hK : ∀ i, K i = K₀)
    (hB₀ : (K₀ + A₀).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (K k + sbfgspSeq A₀ K s u k).PosDef ∧
      (K k + csbfgspSeq A₀ K s u k).PosDef := by
  have hA₀ : A₀.IsSymm := by
    have hsum : (K₀ + A₀).IsSymm := hB₀.isHermitian.isSymm
    have heq : A₀ = (K₀ + A₀) - K₀ := by abel
    rw [heq]
    exact hsum.sub hK₀
  have hB₀' : (K 0 + A₀).PosDef := by rwa [hK 0]
  have hmono : ∀ i < k, (K (i + 1) - K i).PosSemidef := fun i _ ↦ by
    rw [hK (i + 1), hK i, sub_self]
    exact Matrix.PosSemidef.zero
  exact ⟨posDef_sbfgspFullSeq_of_loewner_mono hB₀' hcurv hmono,
    (posDef_add_csbfgspSeq_of_loewner_mono hA₀ hB₀' hcurv hmono).2⟩

/-- **Constant positive-definite known-Hessian specialization**: when `A₀` is positive definite,
`K₀` is positive definite with `∀ i, K i = K₀`, and `0 < s i ⬝ᵥ u i` (`i < k`), both
`K k + sbfgspSeq A₀ K s u k` and `K k + csbfgspSeq A₀ K s u k` are strictly positive definite. -/
theorem posDef_sbfgspFullSeq_of_const_posDef {ι : Type*} [Fintype ι]
    {A₀ K₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ} {k : ℕ}
    (hA₀ : A₀.PosDef) (hK₀ : K₀.PosDef) (hK : ∀ i, K i = K₀)
    (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (K k + sbfgspSeq A₀ K s u k).PosDef ∧
      (K k + csbfgspSeq A₀ K s u k).PosDef :=
  posDef_sbfgspFullSeq_of_const hK₀.isHermitian.isSymm hK (hK₀.add hA₀) hcurv

end Erratum2AndRepairedPosDef

end Papers.arxiv_2208_00057
