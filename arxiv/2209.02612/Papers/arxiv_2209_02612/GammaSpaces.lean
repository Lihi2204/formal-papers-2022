module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "On the
   improvements of Hardy and Copson inequalities", arXiv:2209.02612,
   https://arxiv.org/abs/2209.02612, DOI: https://doi.org/10.1007/s13398-023-01426-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.GammaSpace
public import PaperLib.Analysis.SequenceSpace.GammaDual
public import Papers.arxiv_2209_02612.CopsonImprovement

import Mathlib.Analysis.PSeries

/-!
# Sequence Spaces $\Gamma_p$, $\beta$-Duality, and Separability

This module formalizes Section 4 of Bikram Das and Atanu Manna,
*On the improvements of Hardy and Copson inequalities* (`arXiv:2209.02612`,
`main.tex`, lines 570–688), on top of
`PaperLib.Analysis.SequenceSpace.GammaSpace`,
`PaperLib.Analysis.SequenceSpace.GammaDual`, and
`Papers.arxiv_2209_02612.CopsonImprovement`:

* **Section 4 preliminaries**: the Fischer–Keller–Pogorzelski improved discrete $L^p$ Hardy
  inequality `(\ref{IHGP})` (`fkp_hardy_strict_ineq`, `fkp_hardy_summable_ineq`), the Copson
  sequence space `CopsonSpace` with weights `copsonGamma n = copsonWeight (3 / 2) (n + 1)`
  (`q_n = n + 1`, `p = 2`), its summability and non-absolute type, and triangle-matrix
  verification for the generalized Cesàro matrix $C^N$ and weighted mean matrices.
* **Banach BK-space structure and absolute-type characterization (Proposition 4.1)**: completeness
  and BK-space structure of `GammaSpace`, explicit norm formula, non-absolute type of
  `CesaroSpace`, `FKPSpace`, and `CopsonSpace`, the exact ratio-matrix characterization of
  absolute type, and the `twoPowGamma` counterexample showing that unconditioned non-absolute
  type fails for arbitrary positive weights.
* **Isometric isomorphism with $\ell^p$ (Proposition 4.2)**: `GammaSpace 𝕜 p γ q hγ hq ≃ₗᵢ[𝕜]
  lp (fun _ : ℕ ↦ 𝕜) p` via the triangular matrix `G` and its exact inverse `G⁻¹`.
* **Hilbert space characterization (Proposition 4.3)**: Hilbert structure and parallelogram
  identity at `p = 2`, and failure of any norm-compatible `InnerProductSpace` structure when
  `1 ≤ p < ∞` and `p ≠ 2`.
* **Inclusion relations (Proposition 4.4)**: strict inclusion `ℓ^p ⊊ W_p ⊆ X_p` (`1 < p < ∞`)
  and `ℓ_∞ ⊊ Γ_p` whenever `{Q_n γ_n^{1/p}} ∈ ℓ^p` (`0 < p < ∞`).
* **$\beta$-duality (Theorem 4.5)**: exact Abel-summation identity with `1 / q_k` weights, the
  repaired $\beta$-dual characterization for `1 < p < ∞`, and a counterexample to the literal
  unweighted statement.
* **Schauder basis and separability (Theorem 4.6)**: unit-norm basis `(u_n)`, conditional
  `HasSum` and partial-sum convergence, explicit coordinates of `u_n`, and separability of
  `GammaSpace 𝕜 p γ q hγ hq` for `1 ≤ p < ∞`.
* **Concrete witness (`gammaSpace_witness_cesaro`)**: verification on `CesaroSpace ℝ 2`.

## Main declarations

* `Papers.arxiv_2209_02612.fkp_hardy_strict_ineq`,
  `Papers.arxiv_2209_02612.fkp_hardy_summable_ineq`,
  `Papers.arxiv_2209_02612.copsonGamma`, `Papers.arxiv_2209_02612.copsonGamma_def`,
  `Papers.arxiv_2209_02612.copsonGamma_pos`,
  `Papers.arxiv_2209_02612.CopsonSpace`, `Papers.arxiv_2209_02612.summable_copsonGamma`,
  `Papers.arxiv_2209_02612.tsum_copsonGamma_le_one`,
  `Papers.arxiv_2209_02612.not_abs_copsonSpace`,
  `Papers.arxiv_2209_02612.cesaroShift_isTriangleMatrix`,
  `Papers.arxiv_2209_02612.weightedMean_isTriangleMatrix`.
* `Papers.arxiv_2209_02612.gammaSpace_complete`, `Papers.arxiv_2209_02612.gammaSpace_isBKSpace`,
  `Papers.arxiv_2209_02612.gammaSpace_norm_formula`,
  `Papers.arxiv_2209_02612.cesaroSpace_non_absolute`,
  `Papers.arxiv_2209_02612.fkpSpace_non_absolute`,
  `Papers.arxiv_2209_02612.copsonSpace_non_absolute`,
  `Papers.arxiv_2209_02612.gammaSpace_isAbsolute_iff_ratio`,
  `Papers.arxiv_2209_02612.twoPow_gammaSpace_absolute`.
* `Papers.arxiv_2209_02612.norm_gammaSpaceEquivLp`,
  `Papers.arxiv_2209_02612.gammaSpace_matrixTransform_inv`,
  `Papers.arxiv_2209_02612.gammaSpace_linear_isometry_lp`.
* `Papers.arxiv_2209_02612.gammaSpace_two_hilbert`,
  `Papers.arxiv_2209_02612.gammaSpace_ne_two_not_hilbert`.
* `Papers.arxiv_2209_02612.prop_4_4_a_inclusions`,
  `Papers.arxiv_2209_02612.prop_4_4_b_linfty_ssubset`.
* `Papers.arxiv_2209_02612.gammaSpace_abel_summation`,
  `Papers.arxiv_2209_02612.gammaSpace_betaDual_iff`,
  `Papers.arxiv_2209_02612.betaDual_unrepaired_counterexample`.
* `Papers.arxiv_2209_02612.gammaSpace_basis_norm_one`,
  `Papers.arxiv_2209_02612.gammaSpace_basis_seq`,
  `Papers.arxiv_2209_02612.gammaSpace_basis_hasSum`,
  `Papers.arxiv_2209_02612.gammaSpace_basis_tendsto`,
  `Papers.arxiv_2209_02612.gammaSpace_separable_space`.
* `Papers.arxiv_2209_02612.gammaSpace_witness_cesaro`.

## Source correspondence

* `main.tex`, Section 4 (`arXiv:2209.02612`, lines 570–688):
  - `(\ref{IHGP})` (ll. 571–574): `fkp_hardy_strict_ineq`, `fkp_hardy_summable_ineq`.
  - Copson space and matrices `C^N`, weighted mean (ll. 575–585, 608): `copsonGamma`,
    `CopsonSpace`, `summable_copsonGamma`, `tsum_copsonGamma_le_one`, `not_abs_copsonSpace`,
    `cesaroShift_isTriangleMatrix`, `weightedMean_isTriangleMatrix`.
  - Proposition 4.1 (ll. 587–599): `gammaSpace_complete`, `gammaSpace_isBKSpace`,
    `gammaSpace_norm_formula`, `cesaroSpace_non_absolute`, `fkpSpace_non_absolute`,
    `copsonSpace_non_absolute`, `gammaSpace_isAbsolute_iff_ratio`,
    `twoPow_gammaSpace_absolute`.
  - Proposition 4.2 (ll. 600–626): `norm_gammaSpaceEquivLp`, `gammaSpace_matrixTransform_inv`,
    `gammaSpace_linear_isometry_lp`.
  - Proposition 4.3 (ll. 628–633): `gammaSpace_two_hilbert`, `gammaSpace_ne_two_not_hilbert`.
  - Proposition 4.4 (ll. 635–643): `prop_4_4_a_inclusions`, `prop_4_4_b_linfty_ssubset`.
  - Theorem 4.5 and `(\ref{DUALI})` (ll. 645–666): `gammaSpace_abel_summation`,
    `gammaSpace_betaDual_iff`, `betaDual_unrepaired_counterexample`.
  - Theorem 4.6 (ll. 667–688): `gammaSpace_basis_norm_one`, `gammaSpace_basis_seq`,
    `gammaSpace_basis_hasSum`, `gammaSpace_basis_tendsto`, `gammaSpace_separable_space`.

## Formalization Notes

* **Proposition 4.1 (`main.tex`, ll. 586–599)**: the statement claims unconditionally that
  $\Gamma_p$ is of non-absolute type for arbitrary positive sequences $\{\gamma_n\}$ and
  $\{q_n\}$ (and line 586 writes "$|x| \notin \Gamma_p$ whenever $x \in \Gamma_p$", whereas
  $0 \in \Gamma_p$ satisfies $|0| \in \Gamma_p$). Even under the existential reading
  ($\exists x \in \Gamma_p,\, |x| \notin \Gamma_p$), the unconditioned claim does not hold in
  general: for $\gamma_n = 2^{-(n+1)}$ (`twoPowGamma`) and any $q_n > 0$, every $x \in \Gamma_p$
  also has $|x| \in \Gamma_p$ (`twoPow_gammaSpace_absolute`). Absolute type is characterized
  precisely by `(gammaRatioMatrix 𝕜 p.toReal γ) ∈ (ℓ^p, ℓ^p)` (`gammaSpace_isAbsolute_iff_ratio`),
  while non-absolute type holds for $X_p$, $W_p$, and `CopsonSpace` (`cesaroSpace_non_absolute`,
  `fkpSpace_non_absolute`, `copsonSpace_non_absolute`).
* **Proposition 4.3 (`main.tex`, l. 629)**: the text reads "is not a Hilbert space except when
  $p \neq 2$", a phrasing slip for "except when $p = 2$" (matching the proof in ll. 631–633).
* **Proposition 4.4(b) proof (`main.tex`, l. 642)**: the strict-inclusion example sets
  $q = \{\gamma_1^{-1/p}, \gamma_1^{-1/p}/2, 0, \dots\}$, which violates the standing positivity
  condition $q_n > 0$, and omits the factor $M^p$ in $\sum Q_n^p \gamma_n$. The strict inclusion
  $\ell_\infty \subsetneq \Gamma_p$ itself holds unconditionally for all positive $\gamma, q$
  satisfying $\{Q_n \gamma_n^{1/p}\} \in \ell_p$ (`prop_4_4_b_linfty_ssubset`).
* **Theorem 4.5 and `(\ref{DUALI})` (`main.tex`, ll. 645–666)**: the Abel-summation identity and
  the $\beta$-dual condition omit the $1 / q_k$ divisors on $b_k$ (`b_k / q_k - b_{k+1} / q_{k+1}`
  and `b_n / q_n`), causing the unadjusted condition to fail when $\{q_n\}$ is non-constant
  (`betaDual_unrepaired_counterexample`); line 663 also writes $\lim_{k\to\infty} h_{nk}$ in
  place of column convergence $\lim_{n\to\infty} h_{nk}$. Repairing with `b_k / q_k` restores
  `gammaSpace_abel_summation` and `gammaSpace_betaDual_iff`.
* **Theorem 4.6(ii) proof (`main.tex`, ll. 682–685)**: the dense set $S$ uses $\mu_k \in \mathbb{Q}$
  (requiring $\mathbb{Q}[i]$ over $\mathbb{C}$), the $(n+1)$-th entry of $x - \mu$ writes $a_k$
  in place of $\mu_k$, and the norm expansion writes $\sum_{k=1}^n \gamma_k q_k |a_k - \mu_k|^p$
  instead of $\sum_{k=1}^n \gamma_k |\sum_{i=1}^k q_i (a_i - \mu_i)|^p$. The statement of
  Theorem 4.6 holds in full generality over $\mathbb{R}$ and $\mathbb{C}$ for `1 ≤ p < ∞`.
-/

public section

open Filter Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2209_02612

open SequenceSpace

/-! ### Section 4 Preliminaries: Improved Hardy `(\ref{IHGP})`, Copson space, and matrices -/

section SectionFourPrelims

/-- **Improved discrete $L^p$ Hardy inequality on finitely supported sequences**: for `p > 1`
and any nonzero `A : ℕ →₀ 𝕜` with `A 0 = 0`, Landau's sharp Hardy lower bound is strictly smaller
than the Fischer–Keller–Pogorzelski potential sum, which is at most the discrete `p`-gradient
energy. -/
theorem fkp_hardy_strict_ineq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ →₀ 𝕜} (hA0 : A 0 = 0) (hA_ne : A ≠ 0) :
    ((p - 1) / p) ^ p * ∑' n : ℕ, ‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p <
        ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ∧
      ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p :=
  discrete_fkp_hardy_lt hp hA0 hA_ne

/-- **Infinite-series improved discrete $L^p$ Hardy inequality**: for `p > 1` and any `A : ℕ → 𝕜`
with `A 0 = 0` and finite discrete `p`-gradient energy, the FKP potential series lies between
Landau's lower bound and the discrete `p`-gradient energy, strictly exceeding Landau's bound
whenever some `A n ≠ 0` (`n ≥ 1`). -/
theorem fkp_hardy_summable_ineq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {A : ℕ → 𝕜} (hA0 : A 0 = 0) (hsum : Summable fun n : ℕ ↦ ‖A (n + 1) - A n‖ ^ p) :
    ((p - 1) / p) ^ p * ∑' n : ℕ, ‖A (n + 1)‖ ^ p / ((n + 1 : ℕ) : ℝ) ^ p ≤
        ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ∧
      ∑' n : ℕ, fkpHardyWeight p (n + 1) * ‖A (n + 1)‖ ^ p ≤
        ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ p ∧
      (∀ n ≥ 1, A n ≠ 0 →
        ((p - 1) / p) ^ p * ∑' k : ℕ, ‖A (k + 1)‖ ^ p / ((k + 1 : ℕ) : ℝ) ^ p <
          ∑' k : ℕ, fkpHardyWeight p (k + 1) * ‖A (k + 1)‖ ^ p) :=
  discrete_fkp_hardy_of_summable hp hA0 hsum

/-- Copson weight sequence `γ_n = copsonWeight (3 / 2) (n + 1)` (1-based `V_n` at `c = 3 / 2`).
-/
noncomputable def copsonGamma (n : ℕ) : ℝ :=
  copsonWeight (3 / 2) (n + 1)

/-- Definitional unfolding of `copsonGamma`. -/
theorem copsonGamma_def (n : ℕ) : copsonGamma n = copsonWeight (3 / 2) (n + 1) := (rfl)

/-- Every weight `copsonGamma n` is strictly positive. -/
theorem copsonGamma_pos (n : ℕ) : 0 < copsonGamma n := by
  rw [copsonGamma_def]
  have hgt := (copson_weight_gt_three_halves (n := n + 1) (by omega)).1.trans
    (copson_weight_gt_three_halves (n := n + 1) (by omega)).2
  have hSn : 0 < triangularSum (n + 1) := triangularSum_pos (by omega)
  have hpos : 0 < (1 / 16 : ℝ) * (((n + 1 : ℕ) : ℝ) /
      (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) := by positivity
  exact hpos.trans hgt

/-- The Copson sequence space associated with the improved Copson inequality (`p = 2`,
`γ_n = copsonWeight (3 / 2) (n + 1)`, `q_n = n + 1`). -/
abbrev CopsonSpace (𝕜 : Type*) [RCLike 𝕜] : Type _ :=
  GammaSpace 𝕜 2 copsonGamma (fun n ↦ ((n + 1 : ℕ) : ℝ)) copsonGamma_pos
    (fun n ↦ Nat.cast_pos.2 (Nat.succ_pos n))

/-- The improved Copson weights `copsonGamma` are summable. -/
theorem summable_copsonGamma : Summable copsonGamma :=
  copson_improved_witness_unit.2.2.2.1.congr fun n ↦ (copsonGamma_def n).symm

/-- Total sum bound `∑' n, copsonGamma n ≤ 1`. -/
theorem tsum_copsonGamma_le_one : ∑' n : ℕ, copsonGamma n ≤ 1 := by
  simpa only [copsonGamma_def] using copson_improved_witness_unit.2.2.2.2

/-- The Copson sequence space (`p = 2`, `γ_n = V_{n+1}`, `q_n = n + 1`) is of non-absolute type:
there exists `a ∈ CopsonSpace` with `|a| ∉ CopsonSpace`. -/
theorem not_abs_copsonSpace (𝕜 : Type*) [RCLike 𝕜] :
    ∃ a : ℕ → 𝕜, MemGammaSeq 𝕜 2 copsonGamma (fun n ↦ ((n + 1 : ℕ) : ℝ)) a ∧
      ¬ MemGammaSeq 𝕜 2 copsonGamma (fun n ↦ ((n + 1 : ℕ) : ℝ)) (fun k ↦ (‖a k‖ : 𝕜)) := by
  refine not_isAbsolute_of_summable_of_rpow_inv_le 𝕜 (p := 2) (by norm_num) copsonGamma_pos
    (fun n ↦ Nat.cast_pos.2 (Nat.succ_pos n)) summable_copsonGamma (c := 1 / 16) (by norm_num)
    fun n ↦ ?_
  rw [copsonGamma_def]
  have hgt := (copson_weight_gt_three_halves (n := n + 1) (by omega)).1.trans
    (copson_weight_gt_three_halves (n := n + 1) (by omega)).2
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
  have hSn_pos : 0 < triangularSum (n + 1) := triangularSum_pos (by omega)
  have hSn_le : triangularSum (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [triangularSum_def]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have hsqrt_le : Real.sqrt (triangularSum (n + 1)) ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left hn_pos.le]
    exact hSn_le
  have hden_le : triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)) ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 := by
    calc triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1))
        ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul hSn_le hsqrt_le (Real.sqrt_nonneg _) (pow_nonneg hn_pos.le 2)
      _ = ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
  have hfrac_le : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) / (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1))) := by
    rw [Real.rpow_two, div_le_div_iff₀ (pow_pos hn_pos 2)
      (mul_pos hSn_pos (Real.sqrt_pos.2 hSn_pos))]
    calc 1 * (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))
        = triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)) := one_mul _
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := hden_le
      _ = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
  calc (1 / 16 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)
      = (1 / 16 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := by ring
    _ ≤ (1 / 16 : ℝ) * (((n + 1 : ℕ) : ℝ) /
          (triangularSum (n + 1) * Real.sqrt (triangularSum (n + 1)))) :=
        mul_le_mul_of_nonneg_left hfrac_le (by norm_num)
    _ ≤ copsonWeight (3 / 2) (n + 1) := hgt.le

/-- The generalized Cesàro matrix `C^N` realized by `gammaMatrix` with `q_k = 1` and
`γ_n = (n + N + 1)^{-p.toReal}` is a triangle matrix. -/
theorem cesaroShift_isTriangleMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (N : ℕ) :
    IsTriangleMatrix
      (gammaMatrix 𝕜 p.toReal (fun n ↦ ((n + N + 1 : ℕ) : ℝ) ^ (-p.toReal)) (fun _ ↦ 1)) :=
  isTriangleMatrix_gammaMatrix 𝕜 p.toReal
    (fun n ↦ Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.succ_pos (n + N))) _)
    (fun _ ↦ zero_lt_one)

/-- The weighted mean matrix realized by `gammaMatrix` with positive weights `q` and
`γ_n = (∑ k ≤ n, q k)^{-p.toReal}` is a triangle matrix. -/
theorem weightedMean_isTriangleMatrix (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) {q : ℕ → ℝ}
    (hq : ∀ n, 0 < q n) :
    IsTriangleMatrix
      (gammaMatrix 𝕜 p.toReal (fun n ↦ (∑ k ∈ Finset.range (n + 1), q k) ^ (-p.toReal)) q) :=
  isTriangleMatrix_gammaMatrix 𝕜 p.toReal
    (fun n ↦ Real.rpow_pos_of_pos
      (Finset.sum_pos (fun k _ ↦ hq k) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩) _)
    hq

end SectionFourPrelims

/-! ### Proposition 4.1: Banach BK-Space Structure and Non-Absolute Type -/

section Proposition41

/-- **Completeness of `GammaSpace`**: for `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`), scalars `[RCLike 𝕜]`,
and strictly positive weights `γ, q : ℕ → ℝ`, `GammaSpace 𝕜 p γ q hγ hq` is a `CompleteSpace`. -/
theorem gammaSpace_complete (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    CompleteSpace (GammaSpace 𝕜 p γ q hγ hq) :=
  inferInstance

/-- **BK-space structure on `GammaSpace`**: for `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`), scalars
`[RCLike 𝕜]`, and strictly positive weights `γ, q : ℕ → ℝ`, the embedding
`gammaSpaceToSeqLM 𝕜 p γ q hγ hq` makes `GammaSpace 𝕜 p γ q hγ hq` a Banach BK-space. -/
theorem gammaSpace_isBKSpace (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    IsBKSpace (gammaSpaceToSeqLM 𝕜 p γ q hγ hq) :=
  isBKSpace_gammaSpace 𝕜 p γ q hγ hq

/-- **Norm formula on `GammaSpace`**: for `1 ≤ p < ∞`,
`‖x‖ = (∑' n, γ n * ‖∑ k ≤ n, q k * x_k‖ ^ p.toReal) ^ (1 / p.toReal)`. -/
theorem gammaSpace_norm_formula {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {γ q : ℕ → ℝ} {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n}
    (x : GammaSpace 𝕜 p γ q hγ hq) :
    ‖x‖ = (∑' n : ℕ, γ n * ‖∑ k ∈ Finset.range (n + 1), (q k : 𝕜) *
        gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k‖ ^ p.toReal) ^ (1 / p.toReal) :=
  norm_gammaSpace_eq_tsum_rpow hp x

/-- **Non-absolute type of the Cesàro sequence space `CesaroSpace 𝕜 p`**: for finite `p`
(`p ≠ ∞`) with `1 < p.toReal`, there exists `x : CesaroSpace 𝕜 p` whose coordinatewise norm
sequence `k ↦ (‖x_k‖ : 𝕜)` does not lie in the sequence image of `CesaroSpace 𝕜 p`. -/
theorem cesaroSpace_non_absolute (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) :
    ∃ x : CesaroSpace 𝕜 p,
      (fun k ↦ (‖gammaSpaceToSeqLM 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1)
        (cesaroGamma_pos p.toReal) (fun _ ↦ zero_lt_one) x k‖ : 𝕜)) ∉
        Set.range (gammaSpaceToSeqLM 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1)
          (cesaroGamma_pos p.toReal) (fun _ ↦ zero_lt_one)) := by
  have hp0 : p ≠ 0 := by intro h0; subst h0; exact absurd hp1 (by norm_num)
  obtain ⟨a, ha_mem, ha_nabs⟩ := not_abs_cesaroSpace 𝕜 hp1
  have ha_rng : a ∈ Set.range (gammaSpaceToSeqLM 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1)
      (cesaroGamma_pos p.toReal) (fun _ ↦ zero_lt_one)) := by
    rw [range_gammaSpaceToSeqLM hp0 hp]
    exact ha_mem
  obtain ⟨x, hx⟩ := ha_rng
  refine ⟨x, ?_⟩
  rw [hx, range_gammaSpaceToSeqLM hp0 hp]
  exact ha_nabs

/-- **Non-absolute type of the FKP sequence space `FKPSpace 𝕜 p hp1`**: for finite `p`
(`p ≠ ∞`) with `1 < p.toReal`, there exists `x : FKPSpace 𝕜 p hp1` whose coordinatewise norm
sequence `k ↦ (‖x_k‖ : 𝕜)` does not lie in the sequence image of `FKPSpace 𝕜 p hp1`. -/
theorem fkpSpace_non_absolute (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) :
    ∃ x : FKPSpace 𝕜 p hp1,
      (fun k ↦ (‖gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1)
        (fkpGamma_pos hp1) (fun _ ↦ zero_lt_one) x k‖ : 𝕜)) ∉
        Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1)
          (fkpGamma_pos hp1) (fun _ ↦ zero_lt_one)) := by
  have hp0 : p ≠ 0 := by intro h0; subst h0; exact absurd hp1 (by norm_num)
  obtain ⟨a, ha_mem, ha_nabs⟩ := not_abs_fkpSpace 𝕜 hp1
  have ha_rng : a ∈ Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1)
      (fkpGamma_pos hp1) (fun _ ↦ zero_lt_one)) := by
    rw [range_gammaSpaceToSeqLM hp0 hp]
    exact ha_mem
  obtain ⟨x, hx⟩ := ha_rng
  refine ⟨x, ?_⟩
  rw [hx, range_gammaSpaceToSeqLM hp0 hp]
  exact ha_nabs

/-- **Non-absolute type of the Copson sequence space `CopsonSpace 𝕜`**: there exists
`x : CopsonSpace 𝕜` whose coordinatewise norm sequence `k ↦ (‖x_k‖ : 𝕜)` does not lie in the
sequence image of `CopsonSpace 𝕜`. -/
theorem copsonSpace_non_absolute (𝕜 : Type*) [RCLike 𝕜] :
    ∃ x : CopsonSpace 𝕜,
      (fun k ↦ (‖gammaSpaceToSeqLM 𝕜 2 copsonGamma (fun n ↦ ((n + 1 : ℕ) : ℝ))
        copsonGamma_pos (fun n ↦ Nat.cast_pos.2 (Nat.succ_pos n)) x k‖ : 𝕜)) ∉
        Set.range (gammaSpaceToSeqLM 𝕜 2 copsonGamma (fun n ↦ ((n + 1 : ℕ) : ℝ))
          copsonGamma_pos (fun n ↦ Nat.cast_pos.2 (Nat.succ_pos n))) := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨a, ha_mem, ha_nabs⟩ := not_abs_copsonSpace 𝕜
  have ha_rng : a ∈ Set.range (gammaSpaceToSeqLM 𝕜 2 copsonGamma
      (fun n ↦ ((n + 1 : ℕ) : ℝ)) copsonGamma_pos
      (fun n ↦ Nat.cast_pos.2 (Nat.succ_pos n))) := by
    rw [range_gammaSpaceToSeqLM hp0 hp, Set.mem_ofPred_eq, ENNReal.toReal_ofNat]
    exact ha_mem
  obtain ⟨x, hx⟩ := ha_rng
  refine ⟨x, ?_⟩
  rw [hx, range_gammaSpaceToSeqLM hp0 hp, Set.mem_ofPred_eq, ENNReal.toReal_ofNat]
  exact ha_nabs

/-- **Characterization of absolute type for `GammaSpace`**: for `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`,
`p ≠ ∞`) and positive weights `γ, q : ℕ → ℝ`, membership `MemGammaSeq 𝕜 p.toReal γ q` is closed
under taking coordinatewise norms `k ↦ (‖a k‖ : 𝕜)` if and only if the ratio matrix
`gammaRatioMatrix 𝕜 p.toReal γ` maps `Set.range (lpToSeqLM 𝕜 p)` into itself. -/
theorem gammaSpace_isAbsolute_iff_ratio (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    (∀ a : ℕ → 𝕜, MemGammaSeq 𝕜 p.toReal γ q a →
        MemGammaSeq 𝕜 p.toReal γ q (fun k ↦ (‖a k‖ : 𝕜))) ↔
      MemMatrixClass (gammaRatioMatrix 𝕜 p.toReal γ)
        (Set.range (lpToSeqLM 𝕜 p)) (Set.range (lpToSeqLM 𝕜 p)) :=
  isAbsolute_gammaSpace_iff 𝕜 hp hγ hq

/-- **Absolute type of `GammaSpace` for geometric weights `twoPowGamma`**: for `1 ≤ p < ∞`
(`[Fact (1 ≤ p)]`, `p ≠ ∞`), `γ_n = twoPowGamma n = (1 / 2) ^ (n + 1)`, and any positive weight
sequence `q : ℕ → ℝ`, every `x : GammaSpace 𝕜 p twoPowGamma q twoPowGamma_pos hq` has its
coordinatewise norm sequence `k ↦ (‖x_k‖ : 𝕜)` in the space as well. -/
theorem twoPow_gammaSpace_absolute (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n)
    (x : GammaSpace 𝕜 p twoPowGamma q twoPowGamma_pos hq) :
    (fun k ↦ (‖gammaSpaceToSeqLM 𝕜 p twoPowGamma q twoPowGamma_pos hq x k‖ : 𝕜)) ∈
      Set.range (gammaSpaceToSeqLM 𝕜 p twoPowGamma q twoPowGamma_pos hq) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [range_gammaSpaceToSeqLM hp0 hp twoPowGamma q twoPowGamma_pos hq, Set.mem_ofPred_eq]
  refine isAbsolute_gammaSpace_twoPow 𝕜 hp hq _ ?_
  have hx : gammaSpaceToSeqLM 𝕜 p twoPowGamma q twoPowGamma_pos hq x ∈
      Set.range (gammaSpaceToSeqLM 𝕜 p twoPowGamma q twoPowGamma_pos hq) := ⟨x, rfl⟩
  rwa [range_gammaSpaceToSeqLM hp0 hp twoPowGamma q twoPowGamma_pos hq, Set.mem_ofPred_eq] at hx

end Proposition41

/-! ### Proposition 4.2: Matrix Representation and Isometric Isomorphism with $\ell^p$ -/

section Proposition42

/-- `gammaSpaceEquivLp` preserves norms (`‖G x‖_p = ‖x‖_{Γ_p}`). -/
theorem norm_gammaSpaceEquivLp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ q : ℕ → ℝ} {hγ : ∀ n, 0 < γ n} {hq : ∀ n, 0 < q n}
    (x : GammaSpace 𝕜 p γ q hγ hq) :
    ‖gammaSpaceEquivLp 𝕜 p γ q hγ hq x‖ = ‖x‖ :=
  (gammaSpaceEquivLp 𝕜 p γ q hγ hq).norm_map x

/-- Explicit two-sided matrix inverse identities `triMatrixInv G = G⁻¹`, `G (G⁻¹ y) = y`, and
`G⁻¹ (G a) = a` for `G = gammaMatrix 𝕜 p γ q` and `G⁻¹ = gammaInvMatrix 𝕜 p γ q`. -/
theorem gammaSpace_matrixTransform_inv (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    triMatrixInv (gammaMatrix 𝕜 p γ q) = gammaInvMatrix 𝕜 p γ q ∧
      (∀ y : ℕ → 𝕜,
        matrixTransform (gammaMatrix 𝕜 p γ q) (matrixTransform (gammaInvMatrix 𝕜 p γ q) y) = y) ∧
      (∀ a : ℕ → 𝕜,
        matrixTransform (gammaInvMatrix 𝕜 p γ q) (matrixTransform (gammaMatrix 𝕜 p γ q) a) =
          a) := by
  have hinv := triMatrixInv_gammaMatrix 𝕜 p hγ hq
  refine ⟨hinv, matrixTransform_gammaMatrix_gammaInvMatrix 𝕜 p hγ hq, fun a ↦ ?_⟩
  rw [← hinv]
  exact (isTriangleMatrix_gammaMatrix 𝕜 p hγ hq).matrixTransform_triMatrixInv_left a

/-- **Linear isometric isomorphism with `ℓ^p`**: for `1 ≤ p ≤ ∞` (`[Fact (1 ≤ p)]`) and positive
weights `γ, q : ℕ → ℝ`, there exists a linear isometric equivalence
`T : GammaSpace 𝕜 p γ q hγ hq ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p` acting on sequences by
`gammaMatrix 𝕜 p.toReal γ q` with inverse acting by `gammaInvMatrix 𝕜 p.toReal γ q`. -/
theorem gammaSpace_linear_isometry_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    ∃ T : GammaSpace 𝕜 p γ q hγ hq ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      (∀ x, lpToSeqLM 𝕜 p (T x) =
        matrixTransform (gammaMatrix 𝕜 p.toReal γ q) (gammaSpaceToSeqLM 𝕜 p γ q hγ hq x)) ∧
      (∀ y, gammaSpaceToSeqLM 𝕜 p γ q hγ hq (T.symm y) =
        matrixTransform (gammaInvMatrix 𝕜 p.toReal γ q) (lpToSeqLM 𝕜 p y)) ∧
      (∀ x, ‖T x‖ = ‖x‖) := by
  refine ⟨gammaSpaceEquivLp 𝕜 p γ q hγ hq, fun x ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [gammaSpaceEquivLp_apply, matrixTransform_gammaSpaceToSeqLM]
  · rw [gammaSpaceEquivLp_symm_apply, gammaSpaceToSeqLM_apply]
  · exact norm_gammaSpaceEquivLp x

end Proposition42

/-! ### Proposition 4.3: Hilbert Structure at `p = 2` and Non-Hilbertness for `p ≠ 2` -/

section Proposition43

/-- **Hilbert-space structure at `p = 2`**: for positive weights `γ, q : ℕ → ℝ`,
`GammaSpace 𝕜 2 γ q hγ hq` admits a norm-compatible `InnerProductSpace 𝕜` structure, is
complete, and satisfies the parallelogram identity. -/
theorem gammaSpace_two_hilbert (𝕜 : Type*) [RCLike 𝕜] (γ q : ℕ → ℝ)
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    Nonempty (InnerProductSpace 𝕜 (GammaSpace 𝕜 2 γ q hγ hq)) ∧
      CompleteSpace (GammaSpace 𝕜 2 γ q hγ hq) ∧
      ∀ x y : GammaSpace 𝕜 2 γ q hγ hq,
        ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  ⟨⟨inferInstance⟩, inferInstance, parallelogram_gammaSpace_two⟩

/-- **Non-Hilbertness for `p ≠ 2`**: for `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`, `p ≠ ∞`) with `p ≠ 2`
and positive weights `γ, q : ℕ → ℝ`, `GammaSpace 𝕜 p γ q hγ hq` admits no norm-compatible
`InnerProductSpace 𝕜` structure. -/
theorem gammaSpace_ne_two_not_hilbert (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (hp2 : p ≠ 2) {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    IsEmpty (InnerProductSpace 𝕜 (GammaSpace 𝕜 p γ q hγ hq)) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨x, y, hne⟩ := exists_parallelogram_ne_gammaSpace (𝕜 := 𝕜) hp hp2 hγ hq
  exact hne (@parallelogram_law_with_norm 𝕜 (GammaSpace 𝕜 p γ q hγ hq) _ _ h x y)

end Proposition43

/-! ### Proposition 4.4: Inclusions `ℓ^p ⊊ W_p ⊆ X_p` and `ℓ_∞ ⊊ Γ_p` -/

section Proposition44

/-- **Sequence-space inclusions `ℓ^p ⊊ W_p ⊆ X_p`**: for `1 < p < ∞` (`p ≠ ∞` and
`1 < p.toReal`), the sequence image of `lp (fun _ : ℕ ↦ 𝕜) p` is strictly contained in that of
`FKPSpace 𝕜 p hp1` (`fkpGamma p.toReal`, `q = 1`), which is contained in that of
`CesaroSpace 𝕜 p` (`cesaroGamma p.toReal`, `q = 1`). -/
theorem prop_4_4_a_inclusions (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) :
    Set.range (lpToSeqLM 𝕜 p) ⊂
        Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1) (fkpGamma_pos hp1)
          (fun _ ↦ zero_lt_one)) ∧
      Set.range (gammaSpaceToSeqLM 𝕜 p (fkpGamma p.toReal) (fun _ ↦ 1) (fkpGamma_pos hp1)
          (fun _ ↦ zero_lt_one)) ⊆
        Set.range (gammaSpaceToSeqLM 𝕜 p (cesaroGamma p.toReal) (fun _ ↦ 1)
          (cesaroGamma_pos p.toReal) (fun _ ↦ zero_lt_one)) := by
  have h1p : 1 ≤ p := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hp, ENNReal.toReal_one]
    exact hp1.le
  exact @range_lp_ssubset_fkp_subset_cesaro 𝕜 _ p ⟨h1p⟩ hp hp1

/-- **Strict inclusion `ℓ_∞ ⊊ Γ_p`**: for finite positive `p` (`p ≠ 0`, `p ≠ ∞`) and positive
weights `γ, q : ℕ → ℝ` satisfying `Summable (fun n ↦ ‖(∑ k ≤ n, q k) * (γ n)^(1/p)‖^p)`, the
bounded sequence space `{a : ℕ → 𝕜 | MemLInftySeq a}` is strictly contained in
`Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq)`. -/
theorem prop_4_4_b_linfty_ssubset (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (hQ : Summable fun n : ℕ ↦
      ‖(∑ k ∈ Finset.range (n + 1), q k) * (γ n) ^ (1 / p.toReal)‖ ^ p.toReal) :
    {a : ℕ → 𝕜 | MemLInftySeq a} ⊂ Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hQ' : Summable fun n : ℕ ↦ γ n * (∑ k ∈ Finset.range (n + 1), q k) ^ p.toReal := by
    refine hQ.congr fun n ↦ ?_
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), q k :=
      Finset.sum_nonneg fun k _ ↦ (hq k).le
    have hrpow_pos : 0 < (γ n) ^ (1 / p.toReal) := Real.rpow_pos_of_pos (hγ n) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsum_nn hrpow_pos.le),
      Real.mul_rpow hsum_nn hrpow_pos.le, ← Real.rpow_mul (hγ n).le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, mul_comm]
  rw [range_gammaSpaceToSeqLM hp0 hp γ q hγ hq]
  refine ⟨fun a ha ↦ memGammaSeq_of_memLInftySeq hp_pos hγ hq hQ' ha, fun hsub ↦ ?_⟩
  obtain ⟨a, haG, haInf⟩ := exists_memGammaSeq_not_memLInftySeq (𝕜 := 𝕜) hp_pos hγ hq hQ'
  exact haInf (hsub haG)

end Proposition44

/-! ### Theorem 4.5: $\beta$-Dual of $\Gamma_p$ -/

section Theorem45

/-- **Weighted Abel-summation identity**: for any `p : ℝ`, positive weights `γ, q : ℕ → ℝ`,
sequences `b, a : ℕ → 𝕜`, and `n : ℕ`, the partial sum `∑ k ≤ n, b k * a k` equals
`∑ k ≤ n, gammaBetaMatrix 𝕜 p γ q b n k * matrixTransform (gammaMatrix 𝕜 p γ q) a k`. -/
theorem gammaSpace_abel_summation {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) {γ q : ℕ → ℝ}
    (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b a : ℕ → 𝕜) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), b k * a k =
      ∑ k ∈ Finset.range (n + 1),
        gammaBetaMatrix 𝕜 p γ q b n k * matrixTransform (gammaMatrix 𝕜 p γ q) a k :=
  sum_gammaBetaMatrix_abel p hγ hq b a n

/-- **$\beta$-dual characterization of `GammaSpace`**: for finite Hölder-conjugate exponents
`p, r : ℝ≥0∞` (`1 < p < ∞`, `1 < r < ∞`, `[p.HolderConjugate r]`, `p ≠ ∞`, `r ≠ ∞`) and
positive weights `γ, q : ℕ → ℝ`, a sequence `b : ℕ → 𝕜` lies in
`betaDual (Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq))` if and only if
`n ↦ ∑ k < n, (γ_k^{-1/p} ‖b_k / q_k - b_{k+1} / q_{k+1}‖)^r + (γ_n^{-1/p} ‖b_n / q_n‖)^r`
is bounded above (`BddAbove`). -/
theorem gammaSpace_betaDual_iff {𝕜 : Type*} [RCLike 𝕜] {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [p.HolderConjugate r] (hp : p ≠ ∞) (hr : r ≠ ∞)
    {γ q : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (b : ℕ → 𝕜) :
    b ∈ betaDual (Set.range (gammaSpaceToSeqLM 𝕜 p γ q hγ hq)) ↔
      BddAbove (Set.range fun n : ℕ ↦
        (∑ k ∈ Finset.range n,
            ((γ k) ^ (-(1 / p.toReal)) *
              ‖b k / (q k : 𝕜) - b (k + 1) / (q (k + 1) : 𝕜)‖) ^ r.toReal) +
          ((γ n) ^ (-(1 / p.toReal)) * ‖b n / (q n : 𝕜)‖) ^ r.toReal) :=
  mem_betaDual_gammaSpace_iff hp hr hγ hq b

/-- **Necessity of the `1 / q_k` weights in the $\beta$-dual condition**: for `p = 2`,
`γ_n = 1`, `q_n = 1 / (n + 1)`, and `b = constOneSeq`, the unweighted row $\ell^2$ partial sums
without `1 / q_k` divisors are bounded above (`BddAbove`), yet `constOneSeq` does not belong to
`betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq))`. -/
theorem betaDual_unrepaired_counterexample :
    let γ : ℕ → ℝ := fun _ ↦ 1
    let q : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let hγ : ∀ n, 0 < γ n := fun _ ↦ zero_lt_one
    let hq : ∀ n, 0 < q n := fun n ↦ one_div_pos.2 (by positivity)
    BddAbove (Set.range fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
          ((γ k) ^ (-(1 / (2 : ℝ))) * ‖(constOneSeq : ℕ → ℝ) k - constOneSeq (k + 1)‖) ^
            (2 : ℝ)) +
        ((γ n) ^ (-(1 / (2 : ℝ))) * ‖(constOneSeq : ℕ → ℝ) n‖) ^ (2 : ℝ)) ∧
      (constOneSeq : ℕ → ℝ) ∉ betaDual (Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq)) := by
  intro γ q hγ hq
  refine ⟨⟨1, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp [γ, constOneSeq_apply]
  · intro hb
    rw [gammaSpace_betaDual_iff (p := 2) (r := 2) (by norm_num) (by norm_num) hγ hq] at hb
    obtain ⟨M, hM⟩ := hb
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := hM ⟨n, rfl⟩
    dsimp only at hle
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hle
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
        ((γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
          ‖(constOneSeq : ℕ → ℝ) k / q k - constOneSeq (k + 1) / q (k + 1)‖) ^
          (2 : ℝ≥0∞).toReal :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _)) _
    have hlast : ((γ n) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
        ‖(constOneSeq : ℕ → ℝ) n / q n‖) ^ (2 : ℝ≥0∞).toReal = ((n : ℝ) + 1) ^ 2 := by
      simp only [γ, q, constOneSeq_apply, ENNReal.toReal_ofNat, Real.one_rpow, one_mul,
        div_div_eq_mul_div, div_one, Real.norm_eq_abs, Real.rpow_two]
      rw [abs_of_pos (by positivity)]
    have hsq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    rw [hlast] at hle
    linarith

end Theorem45

/-! ### Theorem 4.6: Schauder Basis `(u_n)` and Separability -/

section Theorem46

/-- Every canonical Schauder basis vector `u_n = gammaSpaceBasis hp γ q hγ hq n` has norm `1`. -/
theorem gammaSpace_basis_norm_one {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (n : ℕ) :
    ‖gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq n‖ = 1 :=
  norm_gammaSpaceBasis hp γ q hγ hq n

/-- Sequence entries of the canonical Schauder basis vector `u_n`:
`u_n(n) = γ_n^{-1/p} / q_n`, `u_n(n + 1) = -γ_n^{-1/p} / q_{n+1}`, and `0` elsewhere. -/
theorem gammaSpace_basis_seq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) (n k : ℕ) :
    gammaSpaceToSeqLM 𝕜 p γ q hγ hq (gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq n) k =
      if k = n then (((γ n) ^ (-(1 / p.toReal)) / q n : ℝ) : 𝕜)
      else if k = n + 1 then (-(((γ n) ^ (-(1 / p.toReal)) / q (n + 1) : ℝ) : 𝕜))
      else 0 :=
  gammaSpaceToSeqLM_gammaSpaceBasis hp γ q hγ hq n k

/-- **Schauder basis expansion under conditional summation**: for `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`,
`p ≠ ∞`) and positive weights `γ, q : ℕ → ℝ`, every `x : GammaSpace 𝕜 p γ q hγ hq` satisfies
`HasSum` with respect to `SummationFilter.conditional ℕ` for the basis series
`i ↦ (γ_i^{1/p} ∑_{k ≤ i} q_k x_k) • gammaSpaceBasis hp γ q hγ hq i`. -/
theorem gammaSpace_basis_hasSum {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (x : GammaSpace 𝕜 p γ q hγ hq) :
    HasSum (fun i : ℕ ↦
        ((((γ i) ^ (1 / p.toReal) : ℝ) : 𝕜) *
          ∑ k ∈ Finset.range (i + 1), (q k : 𝕜) * gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k) •
        gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq i)
      x (SummationFilter.conditional ℕ) := by
  have hexp := (gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq).expansion x
  simp_rw [← gammaSpaceBasis_coord hp γ q hγ hq _ x]
  exact hexp

/-- **Partial-sum convergence of the Schauder basis expansion**: for `1 ≤ p < ∞`
(`[Fact (1 ≤ p)]`, `p ≠ ∞`) and positive weights `γ, q : ℕ → ℝ`, the finite partial sums
`∑ i < n, (γ_i^{1/p} ∑_{k ≤ i} q_k x_k) • gammaSpaceBasis hp γ q hγ hq i` converge in
`GammaSpace 𝕜 p γ q hγ hq` to `x` as `n → ∞`. -/
theorem gammaSpace_basis_tendsto {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n)
    (x : GammaSpace 𝕜 p γ q hγ hq) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        ((((γ i) ^ (1 / p.toReal) : ℝ) : 𝕜) *
          ∑ k ∈ Finset.range (i + 1), (q k : 𝕜) * gammaSpaceToSeqLM 𝕜 p γ q hγ hq x k) •
        gammaSpaceBasis (𝕜 := 𝕜) hp γ q hγ hq i)
      atTop (𝓝 x) := by
  have h := gammaSpace_basis_hasSum hp γ q hγ hq x
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at h
  exact h

/-- **Separability of `GammaSpace`**: for `1 ≤ p < ∞` (`[Fact (1 ≤ p)]`, `p ≠ ∞`) and positive
weights `γ, q : ℕ → ℝ`, `GammaSpace 𝕜 p γ q hγ hq` is a `TopologicalSpace.SeparableSpace`. -/
theorem gammaSpace_separable_space (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (γ q : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hq : ∀ n, 0 < q n) :
    TopologicalSpace.SeparableSpace (GammaSpace 𝕜 p γ q hγ hq) :=
  gammaSpace_separable hp γ q hγ hq

end Theorem46

/-! ### Concrete Intended-Domain Witness on `CesaroSpace ℝ 2` -/

section Witness

/-- Concrete intended-domain witness on the Cesàro Hilbert space `CesaroSpace ℝ 2`:
verifying Hilbert structure, separability, basis vector `u₀` norm and coordinates `(1, -1, 0, ...)`,
non-membership of `constOneSeq`, membership of the alternating sequence `n ↦ (-1)^n`, membership
of `b n = 1 / (n + 1)` in `(CesaroSpace ℝ 2)^β` via `gammaSpace_betaDual_iff`, and non-membership
of `constOneSeq` in `(CesaroSpace ℝ 2)^β`. -/
theorem gammaSpace_witness_cesaro :
    let γ : ℕ → ℝ := cesaroGamma 2
    let q : ℕ → ℝ := fun _ ↦ 1
    let hγ : ∀ n, 0 < γ n := cesaroGamma_pos 2
    let hq : ∀ n, 0 < q n := fun _ ↦ zero_lt_one
    let u₀ : CesaroSpace ℝ 2 := gammaSpaceBasis (𝕜 := ℝ) (by norm_num) γ q hγ hq 0
    let seq := gammaSpaceToSeqLM ℝ 2 γ q hγ hq
    Nonempty (InnerProductSpace ℝ (CesaroSpace ℝ 2)) ∧
      CompleteSpace (CesaroSpace ℝ 2) ∧
      TopologicalSpace.SeparableSpace (CesaroSpace ℝ 2) ∧
      ‖u₀‖ = 1 ∧
      seq u₀ 0 = 1 ∧
      seq u₀ 1 = -1 ∧
      (∀ k ≥ 2, seq u₀ k = 0) ∧
      (constOneSeq : ℕ → ℝ) ∉ Set.range seq ∧
      (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∈ Set.range seq ∧
      (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∈ betaDual (Set.range seq) ∧
      (constOneSeq : ℕ → ℝ) ∉ betaDual (Set.range seq) := by
  intro γ q hγ hq u₀ seq
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hhilb := gammaSpace_two_hilbert ℝ γ q hγ hq
  have hsep : TopologicalSpace.SeparableSpace (CesaroSpace ℝ 2) :=
    gammaSpace_separable_space ℝ hp γ q hγ hq
  have hu₀_norm : ‖u₀‖ = 1 := gammaSpace_basis_norm_one hp γ q hγ hq 0
  have hγ0 : γ 0 = 1 := by simp [γ, cesaroGamma_def]
  have hu₀_0 : seq u₀ 0 = 1 := by
    rw [show seq u₀ 0 = gammaSpaceToSeqLM ℝ 2 γ q hγ hq
      (gammaSpaceBasis (𝕜 := ℝ) hp γ q hγ hq 0) 0 from rfl,
      gammaSpace_basis_seq, ite_eq_left rfl, hγ0]
    simp [q]
  have hu₀_1 : seq u₀ 1 = -1 := by
    rw [show seq u₀ 1 = gammaSpaceToSeqLM ℝ 2 γ q hγ hq
      (gammaSpaceBasis (𝕜 := ℝ) hp γ q hγ hq 0) 1 from rfl,
      gammaSpace_basis_seq, ite_eq_right (by decide), ite_eq_left rfl, hγ0]
    simp [q]
  have hu₀_ge2 : ∀ k ≥ 2, seq u₀ k = 0 := fun k hk ↦ by
    rw [show seq u₀ k = gammaSpaceToSeqLM ℝ 2 γ q hγ hq
      (gammaSpaceBasis (𝕜 := ℝ) hp γ q hγ hq 0) k from rfl,
      gammaSpace_basis_seq, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hconst_nmem : (constOneSeq : ℕ → ℝ) ∉ Set.range seq := by
    rw [show Set.range seq = Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq) from rfl,
      range_gammaSpaceToSeqLM hp0 hp γ q hγ hq, Set.mem_ofPred_eq, memGammaSeq_def]
    intro hsum
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum
    have hterm : (fun n : ℕ ↦ γ n * ‖∑ k ∈ Finset.range (n + 1),
        q k * (constOneSeq : ℕ → ℝ) k‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ (1 : ℝ) := by
      ext n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [γ, q, cesaroGamma_def, constOneSeq_apply, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      push_cast
      field_simp [hpos.ne']
    rw [hterm] at hsum
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
  have halt_mem : (fun n : ℕ ↦ (-1 : ℝ) ^ n) ∈ Set.range seq := by
    rw [show Set.range seq = Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq) from rfl,
      range_gammaSpaceToSeqLM hp0 hp γ q hγ hq, Set.mem_ofPred_eq]
    have hp1 : 1 < (2 : ℝ≥0∞).toReal := by norm_num
    refine memGammaSeq_cesaro_of_fkp ℝ hp1 ?_
    rw [memGammaSeq_def]
    have hsum_alt : ∀ n : ℕ, ‖∑ k ∈ Finset.range (n + 1),
        ((1 : ℝ) : ℝ) * (-1 : ℝ) ^ k‖ ≤ 1 := fun n ↦ by
      have hval : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k = if Even n then 1 else 0 := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : Even m <;> simp [hm, Nat.even_add_one]
      have hcongr : ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : ℝ) * (-1 : ℝ) ^ k =
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hcongr, hval]
      split_ifs <;> norm_num
    have hdom : ∀ n : ℕ, fkpGamma (2 : ℝ≥0∞).toReal n *
        ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : ℝ) * (-1 : ℝ) ^ k‖ ^ (2 : ℝ≥0∞).toReal ≤
        fkpGamma (2 : ℝ≥0∞).toReal n := fun n ↦ by
      have hle1 : ‖∑ k ∈ Finset.range (n + 1), ((1 : ℝ) : ℝ) * (-1 : ℝ) ^ k‖ ^
          (2 : ℝ≥0∞).toReal ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (hsum_alt n) (by norm_num)
      simpa using mul_le_mul_of_nonneg_left hle1 (fkpGamma_pos hp1 n).le
    have hsum_fkp : Summable (fkpGamma (2 : ℝ≥0∞).toReal) :=
      (summable_fkpHardyWeight hp1).congr fun n ↦ (fkpGamma_def _ n).symm
    exact hsum_fkp.of_nonneg_of_le
      (fun n ↦ mul_nonneg (fkpGamma_pos hp1 n).le (Real.rpow_nonneg (norm_nonneg _) _)) hdom
  have hb_mem : (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∈ betaDual (Set.range seq) := by
    rw [show Set.range seq = Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq) from rfl,
      gammaSpace_betaDual_iff (p := 2) (r := 2) hp hp hγ hq]
    have hp_sum : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      have h := (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
        Nat.succ_injective
      refine h.congr fun k ↦ ?_
      simp [Nat.cast_add, Nat.cast_one]
    refine ⟨(∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) + 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hγ_rpow : ∀ k : ℕ, (γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) = (k : ℝ) + 1 := fun k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      dsimp only [γ]
      rw [cesaroGamma_def, ENNReal.toReal_ofNat,
        show ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ 2 by norm_cast,
        ← Real.rpow_neg_one, ← Real.rpow_two,
        ← Real.rpow_mul hk.le, ← Real.rpow_mul hk.le]
      norm_num
    have hterm_diff : ∀ k : ℕ,
        ((γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
          ‖(1 / ((k : ℝ) + 1)) / q k -
            (1 / (((k + 1 : ℕ) : ℝ) + 1)) / q (k + 1)‖) ^ (2 : ℝ≥0∞).toReal =
          1 / ((k : ℝ) + 2) ^ 2 := fun k ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [hγ_rpow k, ENNReal.toReal_ofNat, Real.rpow_two]
      simp only [q, div_one, Nat.cast_add, Nat.cast_one]
      have hid : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp [hk1.ne', hk2.ne']; ring
      rw [hid, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (mul_pos hk1 hk2))]
      have hmul : ((k : ℝ) + 1) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
          1 / ((k : ℝ) + 2) := by
        field_simp [hk1.ne', hk2.ne']
      rw [hmul, div_pow, one_pow]
    have hlast : ((γ n) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
        ‖(1 / ((n : ℝ) + 1)) / q n‖) ^ (2 : ℝ≥0∞).toReal = 1 := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hγ_rpow n, ENNReal.toReal_ofNat, Real.rpow_two]
      simp only [q, div_one, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn1),
        mul_one_div_cancel hn1.ne', one_pow]
    have hsum_le : ∑ k ∈ Finset.range n,
        ((γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
          ‖(1 / ((k : ℝ) + 1)) / q k -
            (1 / (((k + 1 : ℕ) : ℝ) + 1)) / q (k + 1)‖) ^ (2 : ℝ≥0∞).toReal ≤
        ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := by
      calc ∑ k ∈ Finset.range n,
            ((γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
              ‖(1 / ((k : ℝ) + 1)) / q k -
                (1 / (((k + 1 : ℕ) : ℝ) + 1)) / q (k + 1)‖) ^ (2 : ℝ≥0∞).toReal
          = ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 2) ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ hterm_diff k
        _ ≤ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            exact one_div_le_one_div_of_le (pow_pos hk1 2) (by nlinarith)
        _ ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 :=
            hp_sum.sum_le_tsum (Finset.range n) fun k _ ↦ by positivity
    rw [hlast]
    linarith
  have hconst_nbeta : (constOneSeq : ℕ → ℝ) ∉ betaDual (Set.range seq) := by
    rw [show Set.range seq = Set.range (gammaSpaceToSeqLM ℝ 2 γ q hγ hq) from rfl,
      gammaSpace_betaDual_iff (p := 2) (r := 2) hp hp hγ hq]
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have hle := hM ⟨n, rfl⟩
    dsimp only at hle
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hle
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n,
        ((γ k) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
          ‖(constOneSeq : ℕ → ℝ) k / q k -
            constOneSeq (k + 1) / q (k + 1)‖) ^ (2 : ℝ≥0∞).toReal :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (hγ k).le _) (norm_nonneg _)) _
    have hlast : ((γ n) ^ (-(1 / (2 : ℝ≥0∞).toReal)) *
        ‖(constOneSeq : ℕ → ℝ) n / q n‖) ^ (2 : ℝ≥0∞).toReal = ((n : ℝ) + 1) ^ 2 := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hγ_rpow : (γ n) ^ (-(1 / (2 : ℝ≥0∞).toReal)) = (n : ℝ) + 1 := by
        dsimp only [γ]
        rw [cesaroGamma_def, ENNReal.toReal_ofNat,
          show ((n : ℝ) + 1) ^ (2 : ℝ) = ((n : ℝ) + 1) ^ 2 by norm_cast,
          ← Real.rpow_neg_one, ← Real.rpow_two,
          ← Real.rpow_mul hn1.le, ← Real.rpow_mul hn1.le]
        norm_num
      rw [hγ_rpow, ENNReal.toReal_ofNat, Real.rpow_two]
      simp [q, constOneSeq_apply]
    have hsq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    rw [hlast] at hle
    linarith
  exact ⟨hhilb.1, hhilb.2.1, hsep, hu₀_norm, hu₀_0, hu₀_1, hu₀_ge2, hconst_nmem, halt_mem,
    hb_mem, hconst_nbeta⟩

end Witness

end Papers.arxiv_2209_02612
