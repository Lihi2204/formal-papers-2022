module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Derȩgowska, Matthew Fickus, Simon
   Foucart, Barbara Lewandowska, "On the value of the fifth maximal projection constant",
   arXiv:2206.01596v2, https://arxiv.org/abs/2206.01596v2, DOI:
   https://doi.org/10.1016/j.jfa.2022.109634. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.HyperbolicPaired
public import Papers.arxiv_2206_01596.ETFUpperBound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Mutually Unbiased Equiangular Tight Frame Lower Bound for Projection Constants

This module formalizes the lower bound `muetfLowerBound` ($\gamma_{m, k, l}$) for the maximal real
relative projection constant `NormedSpace.maxRelProjConst m (k + l)` ($\lambda(m, k + l)$) obtained
from a pair of mutually unbiased real unit-norm equiangular tight frames $(v_1, \dots, v_k)$ and
$(w_1, \dots, w_l)$ in $\mathbb{R}^m$ with $m > 1$, together with the cross-coherence rigidity
$c = 1 / \sqrt{m}$, the angle-parametrized block test pair $(t_\theta, U_\theta)$, and the
Chalmers–Lewicki spectral optimality identities and maximizing inequalities satisfied by
$(t_\theta, U_\theta)$ at the optimal angle $\theta$.

## Main declarations

- `Papers.«arxiv-2206.01596».muetf_cross_coherence_eq_inv_sqrt`: cross-coherence rigidity
  $c = 1 / \sqrt{m}$ for mutually unbiased real unit-norm equiangular tight frames in $\mathbb{R}^m$
  ($1 \le m$).
- `Papers.«arxiv-2206.01596».muetfLowerBound`,
  `Papers.«arxiv-2206.01596».muetfOptimalCosTwoTheta`, and
  `Papers.«arxiv-2206.01596».muetfOptimalAngle`: the lower bound
  $\gamma_{m, k, l} = (m - \delta_{m, k} \delta_{m, l}) /
  (2 \sqrt{m} - \delta_{m, k} - \delta_{m, l})$,
  the optimal cosine $\cos(2\theta)$, and the optimal angle $\theta \in (0, \pi / 2)$, with
  defining formulas, denominator positivity (`muetfLowerBound_denom_pos`), symmetry
  (`muetfLowerBound_comm`), square evaluation (`muetfLowerBound_self`), degeneracy at $m = 1$
  (`muetfLowerBound_denom_eq_zero_of_one`), and the trigonometric identities
  `cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt` and
  `cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound`.
- `Papers.«arxiv-2206.01596».muetfTestVec` and `Papers.«arxiv-2206.01596».muetfTestMatrix`: the
  block weight vector $t_\theta \in \mathbb{R}^{k + l}$ and block row-orthonormal matrix
  $U_\theta \in \mathbb{R}^{m \times (k + l)}$, with block evaluation lemmas, unit norm
  (`sum_sq_muetfTestVec`), row-orthonormality (`muetfTestMatrix_mul_transpose`), exact
  Chalmers–Lewicki objective evaluation (`chalmersLewickiObjective_muetfTest` and
  `chalmersLewickiObjective_muetfTest_optimal`), and Gram-diagonal identity (`muetfTest_diag_eq`).
- `Papers.«arxiv-2206.01596».muetfLowerBound_le_maxRelProjConst`: the main MUETF lower bound
  $\gamma_{m, k, l} \le \lambda(m, k + l)$ for $m > 1$.
- `Papers.«arxiv-2206.01596».muetfTest_abs_gram_mulVec`,
  `Papers.«arxiv-2206.01596».muetfTest_sign_eigen`, and
  `Papers.«arxiv-2206.01596».muetfTest_diagonal_eigen_diag_eq`: the two spectral optimality
  identities $|U_\theta^\top U_\theta| t_\theta = \gamma_{m, k, l} t_\theta$ and
  $T_\theta \mathrm{sgn}(U_\theta^\top U_\theta) T_\theta U_\theta^\top =
  (\gamma_{m, k, l} / m) U_\theta^\top$ (holding uniformly for all $1 < m \le k, l$, including the
  square cases $k = m$ and $l = m$), together with their combined diagonal consequence.
- `Papers.«arxiv-2206.01596».muetfTest_abs_gram_le`,
  `Papers.«arxiv-2206.01596».muetfTest_sign_quad_le`, and
  `Papers.«arxiv-2206.01596».muetfTest_sign_trace_le`: the full maximizing spectral inequalities
  $s^\top |U_\theta^\top U_\theta| s \le \gamma_{m, k, l}$ for unit $s \in \mathbb{R}^{k + l}$,
  $x^\top T_\theta \mathrm{sgn}(U_\theta^\top U_\theta) T_\theta x \le
  (\gamma_{m, k, l} / m) \|U_\theta x\|_2^2$ for all $x \in \mathbb{R}^{k + l}$, and the Ky Fan
  top-$m$ trace bound $\mathrm{tr}(U' T_\theta \mathrm{sgn}(U_\theta^\top U_\theta) T_\theta
  U'^\top) \le \gamma_{m, k, l}$ for all row-orthonormal $U' \in \mathbb{R}^{m \times (k + l)}$.
- `Papers.«arxiv-2206.01596».exists_unit_muetf_one_one_one_and_denom_zero`,
  `Papers.«arxiv-2206.01596».muetfLowerBound_two_two_two_eq`, and
  `Papers.«arxiv-2206.01596».muetfLowerBound_two_two_two_le`:
  concrete degeneracy witness at $(m, k, l) = (1, 1, 1)$ and Hadamard MUETF witness at
  $(m, k, l) = (2, 2, 2)$ giving $(1 + \sqrt{2}) / 2 \le \lambda(2, 4)$.

## Source correspondence

From `main.tex`:

- `\label{beta}`: `muetf_cross_coherence_eq_inv_sqrt`.
- `\label{amazing}`: `muetfLowerBound`, `muetfLowerBound_le_maxRelProjConst`.
- `\eqref{DeftU}`, `\eqref{UTU}`: `muetfTestVec`, `muetfTestMatrix`, `sum_sq_muetfTestVec`,
  `muetfTestMatrix_mul_transpose`, `chalmersLewickiObjective_muetfTest`,
  `chalmersLewickiObjective_muetfTest_optimal`.
- `\eqref{TrigEq}`: `cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt`,
  `cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound`.
- `\eqref{SP1}`, `\eqref{SP2}`, `\eqref{NecCond1}`, `\eqref{NecCond2}`:
  `muetfTest_abs_gram_mulVec`, `muetfTest_sign_eigen`, `muetfTest_diagonal_eigen_diag_eq`,
  `muetfTest_diag_eq`, `muetfTest_abs_gram_le`, `muetfTest_sign_quad_le`,
  `muetfTest_sign_trace_le`.

## Formalization notes

In `main.tex`:

1. Both `\label{amazing}` (line 361) and the subsequent spectral proposition (line 444) omit the
   ambient-dimension hypothesis $m > 1$ in their statements, even though the proof (line 438)
   invokes `\label{RemGam}` ($\delta_{m, n} < \sqrt{m}$ for $n \ge m > 1$). At $m = 1$, unit-norm
   mutually unbiased ETFs exist (witnessed by `exists_unit_muetf_one_one_one_and_denom_zero`), yet
   the denominator $2 \sqrt{1} - \delta_{1, k} - \delta_{1, l} = 0$ vanishes in both
   $\gamma_{1, k, l}$ and $\cos(2\theta)$. Here `hm : 1 < m` is included explicitly.
2. The proof of `\eqref{SP2}` (lines 545–596) divides by $\phi_{m, k}$ and $\phi_{m, l}$, which
   vanish in the square cases $k = m$ or $l = m$. The identity `\eqref{SP2}` itself remains valid
   for $k = m$ or $l = m$ without division by $\phi_{m, k}$ or $\phi_{m, l}$, and
   `muetfTest_sign_eigen` is proved uniformly for all $1 < m \le k, l$.
3. Minor typographical slips in the source prose: `\label{beta}` (line 326) prints $\mathbb{R}^n$
   for $\mathbb{R}^m$; line 383 prints $(m / k) W W^\top$ for $(m / l) W W^\top$; line 396 prints
   "$U$ and $V$" for "$V$ and $W$"; and line 550 prints "$W^\top V$ and $W^\top V$" for
   "$V^\top W$ and $W^\top V$".
-/

public section

namespace Papers.arxiv_2206_01596

open NormedSpace
open scoped InnerProductSpace Matrix

/-! ### Cross-coherence rigidity for mutually unbiased real unit-norm ETFs -/

section CrossCoherence

/-- **Cross-coherence rigidity for mutually unbiased real unit-norm ETFs.** If
`V : Matrix (Fin m) (Fin k) ℝ` and `W : Matrix (Fin m) (Fin l) ℝ` are unit-norm equiangular tight
frames in `ℝ^m` (`1 ≤ m`) that are mutually unbiased with cross-coherence `c`, then
`c = 1 / Real.sqrt m`. -/
theorem muetf_cross_coherence_eq_inv_sqrt {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) :
    c = 1 / Real.sqrt m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin l) :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by simpa using (by omega : 0 < m)) hW.card_le_card)
  simpa only [Fintype.card_fin] using hμ.coherence_eq_inv_sqrt_of_unit hV hW.isEquiangular

end CrossCoherence

/-! ### The MUETF lower bound `γ_{m, k, l}` and optimal angle `θ` -/

section MUETFParameters

/-- The **mutually unbiased ETF lower bound**
`γ_{m, k, l} = (m - δ_{m, k} * δ_{m, l}) / (2 * √m - δ_{m, k} - δ_{m, l})`. -/
noncomputable def muetfLowerBound (m k l : ℕ) : ℝ :=
  ((m : ℝ) - etfProjectionBound m k * etfProjectionBound m l) /
    (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l)

/-- Defining formula for `muetfLowerBound`. -/
theorem muetfLowerBound_def (m k l : ℕ) :
    muetfLowerBound m k l =
      ((m : ℝ) - etfProjectionBound m k * etfProjectionBound m l) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) := (rfl)

/-- Symmetry of `muetfLowerBound` in `(k, l)`. -/
theorem muetfLowerBound_comm (m k l : ℕ) : muetfLowerBound m k l = muetfLowerBound m l k := by
  rw [muetfLowerBound_def, muetfLowerBound_def]; ring

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, the denominator
`2 * √m - δ_{m, k} - δ_{m, l}` of `muetfLowerBound m k l` is strictly positive. -/
theorem muetfLowerBound_denom_pos {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    0 < 2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l := by
  linarith [etfProjectionBound_lt_sqrt hm hmk, etfProjectionBound_lt_sqrt hm hml]

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, `muetfLowerBound m k l` is strictly positive. -/
theorem muetfLowerBound_pos {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    0 < muetfLowerBound m k l := by
  rw [muetfLowerBound_def]
  have hprod : etfProjectionBound m k * etfProjectionBound m l < Real.sqrt m * Real.sqrt m :=
    mul_lt_mul'' (etfProjectionBound_lt_sqrt hm hmk) (etfProjectionBound_lt_sqrt hm hml)
      etfProjectionBound_nonneg etfProjectionBound_nonneg
  rw [Real.mul_self_sqrt (Nat.cast_nonneg m)] at hprod
  exact div_pos (sub_pos.mpr hprod) (muetfLowerBound_denom_pos hm hmk hml)

/-- Degeneracy at `m = 1`: for all `1 ≤ k` and `1 ≤ l`, the denominator
`2 * √1 - δ_{1, k} - δ_{1, l}` vanishes identically. -/
theorem muetfLowerBound_denom_eq_zero_of_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    2 * Real.sqrt 1 - etfProjectionBound 1 k - etfProjectionBound 1 l = 0 := by
  rw [Real.sqrt_one, etfProjectionBound_one hk, etfProjectionBound_one hl]; ring

/-- On the diagonal `k = l = m` with `1 < m`, `muetfLowerBound m m m = (1 + √m) / 2`. -/
theorem muetfLowerBound_self {m : ℕ} (hm : 1 < m) :
    muetfLowerBound m m m = (1 + Real.sqrt m) / 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsm_gt : (1 : ℝ) < Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hm)
  have hden_ne : 2 * Real.sqrt m - 1 - 1 ≠ 0 := by linarith
  rw [muetfLowerBound_def, etfProjectionBound_self hm.le]
  field_simp [hden_ne]; nlinarith [Real.sq_sqrt hm_pos.le]

/-- The optimal double-angle cosine
`cos(2 θ) = (δ_{m, k} - δ_{m, l}) / (2 * √m - δ_{m, k} - δ_{m, l})`. -/
noncomputable def muetfOptimalCosTwoTheta (m k l : ℕ) : ℝ :=
  (etfProjectionBound m k - etfProjectionBound m l) /
    (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l)

/-- Defining formula for `muetfOptimalCosTwoTheta`. -/
theorem muetfOptimalCosTwoTheta_def (m k l : ℕ) :
    muetfOptimalCosTwoTheta m k l =
      (etfProjectionBound m k - etfProjectionBound m l) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) := (rfl)

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, `muetfOptimalCosTwoTheta m k l` lies strictly in
`(-1, 1)`. -/
theorem muetfOptimalCosTwoTheta_mem_Ioo {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    muetfOptimalCosTwoTheta m k l ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hden := muetfLowerBound_denom_pos hm hmk hml
  have hlt1 := etfProjectionBound_lt_sqrt hm hmk
  have hlt2 := etfProjectionBound_lt_sqrt hm hml
  rw [muetfOptimalCosTwoTheta_def]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_iff₀ hden).mpr (by linarith)⟩

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, `muetfOptimalCosTwoTheta m k l` lies in `[-1, 1]`. -/
theorem muetfOptimalCosTwoTheta_mem_Icc {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    muetfOptimalCosTwoTheta m k l ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (muetfOptimalCosTwoTheta_mem_Ioo hm hmk hml)

/-- The optimal balancing angle `θ = arccos(muetfOptimalCosTwoTheta m k l) / 2`. -/
noncomputable def muetfOptimalAngle (m k l : ℕ) : ℝ :=
  Real.arccos (muetfOptimalCosTwoTheta m k l) / 2

/-- Defining formula for `muetfOptimalAngle`. -/
theorem muetfOptimalAngle_def (m k l : ℕ) :
    muetfOptimalAngle m k l = Real.arccos (muetfOptimalCosTwoTheta m k l) / 2 := (rfl)

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, `muetfOptimalAngle m k l` lies strictly in `(0, π / 2)`. -/
theorem muetfOptimalAngle_mem_Ioo {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    muetfOptimalAngle m k l ∈ Set.Ioo 0 (Real.pi / 2) := by
  obtain ⟨hgt, hlt⟩ := muetfOptimalCosTwoTheta_mem_Ioo hm hmk hml
  rw [muetfOptimalAngle_def]
  exact ⟨div_pos (Real.arccos_pos.mpr hlt) two_pos,
    div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr hgt) two_pos⟩

/-- For `1 < m`, `m ≤ k`, and `m ≤ l`, `muetfOptimalAngle m k l` lies in `[0, π / 2]`. -/
theorem muetfOptimalAngle_mem_Icc {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    muetfOptimalAngle m k l ∈ Set.Icc 0 (Real.pi / 2) :=
  Set.Ioo_subset_Icc_self (muetfOptimalAngle_mem_Ioo hm hmk hml)

/-- Double-angle cosine of `muetfOptimalAngle m k l`. -/
theorem cos_two_mul_muetfOptimalAngle {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    Real.cos (2 * muetfOptimalAngle m k l) = muetfOptimalCosTwoTheta m k l := by
  obtain ⟨hle1, hle2⟩ := muetfOptimalCosTwoTheta_mem_Icc hm hmk hml
  rw [muetfOptimalAngle_def, mul_div_cancel₀ _ two_ne_zero, Real.cos_arccos hle1 hle2]

/-- Squared cosine formula for any angle `θ` satisfying
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem cos_sq_of_cos_two_mul_eq {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    Real.cos θ ^ 2 =
      (Real.sqrt m - etfProjectionBound m l) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) := by
  have hden := (muetfLowerBound_denom_pos hm hmk hml).ne'
  have hhalf : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by linarith [Real.cos_two_mul θ]
  rw [hhalf, hθ, muetfOptimalCosTwoTheta_def]; field_simp [hden]; ring

/-- Squared sine formula for any angle `θ` satisfying
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem sin_sq_of_cos_two_mul_eq {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    Real.sin θ ^ 2 =
      (Real.sqrt m - etfProjectionBound m k) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) := by
  have hden := (muetfLowerBound_denom_pos hm hmk hml).ne'
  have hhalf : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  rw [hhalf, hθ, muetfOptimalCosTwoTheta_def]; field_simp [hden]; ring

/-- Squared cosine at `muetfOptimalAngle m k l`. -/
theorem cos_sq_muetfOptimalAngle {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    Real.cos (muetfOptimalAngle m k l) ^ 2 =
      (Real.sqrt m - etfProjectionBound m l) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) :=
  cos_sq_of_cos_two_mul_eq hm hmk hml (cos_two_mul_muetfOptimalAngle hm hmk hml)

/-- Squared sine at `muetfOptimalAngle m k l`. -/
theorem sin_sq_muetfOptimalAngle {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    Real.sin (muetfOptimalAngle m k l) ^ 2 =
      (Real.sqrt m - etfProjectionBound m k) /
        (2 * Real.sqrt m - etfProjectionBound m k - etfProjectionBound m l) :=
  sin_sq_of_cos_two_mul_eq hm hmk hml (cos_two_mul_muetfOptimalAngle hm hmk hml)

/-- Strict positivity of `Real.cos θ` for any `θ ∈ [0, π / 2]` with
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem cos_pos_of_cos_two_mul_eq {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    0 < Real.cos θ := by
  have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2⟩
  have hsq : 0 < Real.cos θ ^ 2 := cos_sq_of_cos_two_mul_eq hm hmk hml hθ ▸
    div_pos (sub_pos.mpr (etfProjectionBound_lt_sqrt hm hml)) (muetfLowerBound_denom_pos hm hmk hml)
  exact hnn.lt_of_ne' fun h0 ↦ by simp [h0] at hsq

/-- Strict positivity of `Real.sin θ` for any `θ ∈ [0, π / 2]` with
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem sin_pos_of_cos_two_mul_eq {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    0 < Real.sin θ := by
  have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 (by linarith [hθ_mem.2, Real.pi_pos])
  have hsq : 0 < Real.sin θ ^ 2 := sin_sq_of_cos_two_mul_eq hm hmk hml hθ ▸
    div_pos (sub_pos.mpr (etfProjectionBound_lt_sqrt hm hmk)) (muetfLowerBound_denom_pos hm hmk hml)
  exact hnn.lt_of_ne' fun h0 ↦ by simp [h0] at hsq

/-- Nonnegativity of `Real.cos (muetfOptimalAngle m k l)`. -/
theorem cos_muetfOptimalAngle_nonneg {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    0 ≤ Real.cos (muetfOptimalAngle m k l) :=
  (cos_pos_of_cos_two_mul_eq hm hmk hml (muetfOptimalAngle_mem_Icc hm hmk hml)
    (cos_two_mul_muetfOptimalAngle hm hmk hml)).le

/-- Nonnegativity of `Real.sin (muetfOptimalAngle m k l)`. -/
theorem sin_muetfOptimalAngle_nonneg {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l) :
    0 ≤ Real.sin (muetfOptimalAngle m k l) :=
  (sin_pos_of_cos_two_mul_eq hm hmk hml (muetfOptimalAngle_mem_Icc hm hmk hml)
    (cos_two_mul_muetfOptimalAngle hm hmk hml)).le

/-- First balancing trigonometric identity: whenever
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`,
`cos² θ * δ_{m, k} + sin² θ * √m = γ_{m, k, l}`. -/
theorem cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt {m k l : ℕ}
    (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    Real.cos θ ^ 2 * etfProjectionBound m k + Real.sin θ ^ 2 * Real.sqrt m =
      muetfLowerBound m k l := by
  have hden := (muetfLowerBound_denom_pos hm hmk hml).ne'
  rw [cos_sq_of_cos_two_mul_eq hm hmk hml hθ, sin_sq_of_cos_two_mul_eq hm hmk hml hθ,
    muetfLowerBound_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1; nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Second balancing trigonometric identity: whenever
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`,
`cos² θ * √m + sin² θ * δ_{m, l} = γ_{m, k, l}`. -/
theorem cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound {m k l : ℕ}
    (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    Real.cos θ ^ 2 * Real.sqrt m + Real.sin θ ^ 2 * etfProjectionBound m l =
      muetfLowerBound m k l := by
  have hden := (muetfLowerBound_denom_pos hm hmk hml).ne'
  rw [cos_sq_of_cos_two_mul_eq hm hmk hml hθ, sin_sq_of_cos_two_mul_eq hm hmk hml hθ,
    muetfLowerBound_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1; nlinarith [Real.sq_sqrt (Nat.cast_nonneg m)]

end MUETFParameters

/-! ### Private ETF Gram-matrix and sign-matrix helpers -/

section PrivateHelpers

private lemma unit_etf_mul_transpose {m k : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) :
    V * Vᵀ = ((k : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have htr := hV.card_mul_bound_eq_card_mul_sq_norm
  simp only [Fintype.card_fin, mul_one] at htr
  have hA : A₁ = (k : ℝ) / m := eq_div_of_mul_eq hm_pos.ne' (by linarith)
  simpa only [hA, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
    using hV.isTightFrameMatrix.2

private lemma unit_etf_gram_diag {m k : ℕ}
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) (i : Fin k) :
    (Vᵀ * V) i i = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.inner_frameCol_eq_conjTranspose_mul, real_inner_self_eq_norm_sq,
    hV.isEquiangular.norm_frameCol_sq i]

private lemma unit_etf_gram_offDiag_abs {m k : ℕ}
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) :
    |(Vᵀ * V) i₁ i₂| = a₁ := by
  rw [← Real.norm_eq_abs, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.inner_frameCol_eq_conjTranspose_mul]
  exact hV.isEquiangular.norm_inner_frameCol_of_ne hne

private lemma unit_etf_card_le {m k : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) :
    m ≤ k := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa only [Fintype.card_fin] using hV.card_le_card

private lemma unit_etf_coherence_eq_welch {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) :
    a₁ = Real.sqrt (((k : ℝ) - m) / ((m : ℝ) * ((k : ℝ) - 1))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsq : a₁ ^ 2 = ((k : ℝ) - m) / ((m : ℝ) * ((k : ℝ) - 1)) := by
    simpa only [Fintype.card_fin, one_pow, one_mul] using
      hV.coherence_sq_eq (by simpa only [Fintype.card_fin] using (by omega : 1 < k))
  rw [← hsq, Real.sqrt_sq hV.isEquiangular.coherence_nonneg]

private lemma unit_etf_gram_offDiag_zero_of_eq {m : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin m) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    (Vᵀ * V) i₁ i₂ = 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm2 : 1 < m := by
    by_contra hle
    exact hne (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.mpr (by omega)) i₁ i₂)
  have ha0 : a₁ = 0 :=
    (hV.card_eq_card_iff_coherence_eq_zero (by simpa only [Fintype.card_fin] using hm2)).mp rfl
  exact abs_eq_zero.mp ((unit_etf_gram_offDiag_abs hV hne).trans ha0)

/-- Row sum of the entrywise absolute Gram matrix of a real unit-norm ETF, holding uniformly for
both square (`k = m`) and overcomplete (`m < k`) frames. -/
private lemma unit_etf_sum_abs_gram_row {m k : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) (i₁ : Fin k) :
    ∑ i₂ : Fin k, |(Vᵀ * V) i₁ i₂| = ((k : ℝ) / m) * etfProjectionBound m k := by
  have hmk := unit_etf_card_le hm hV
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmk)
  rcases hmk.eq_or_lt with rfl | hlt
  · rw [etfProjectionBound_self hm, div_self hm_pos.ne', mul_one, Finset.sum_eq_single i₁]
    · rw [unit_etf_gram_diag hV i₁, abs_one]
    · intro i₂ _ hne; rw [unit_etf_gram_offDiag_zero_of_eq hm hV hne.symm, abs_zero]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      unit_etf_gram_diag hV i₁, abs_one,
      Finset.sum_congr rfl fun i₂ hi₂ ↦
        unit_etf_gram_offDiag_abs hV (Finset.ne_of_mem_erase hi₂).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      unit_etf_coherence_eq_welch hm hlt hV, etfProjectionBound_eq_of_welch hm hlt]
    field_simp [hm_pos.ne', hk_pos.ne']

private lemma sign_mul_of_pos {c x : ℝ} (hc : 0 < c) : Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos hc hx)]

private lemma sign_eq_div_abs_of_pos {x a : ℝ} (ha : 0 < a) (hx : |x| = a) :
    Real.sign x = x / a := by
  rcases lt_trichotomy x 0 with hx' | rfl | hx'
  · rw [abs_of_neg hx'] at hx; rw [Real.sign_of_neg hx', ← hx, div_neg, div_self hx'.ne]
  · simp at hx; linarith
  · rw [abs_of_pos hx'] at hx; rw [Real.sign_of_pos hx', ← hx, div_self hx'.ne']

/-- Action of the sign Gram matrix `sgn(Vᵀ V)` on `Vᵀ` for a real unit-norm ETF, holding uniformly
for both square (`k = m`) and overcomplete (`m < k`) frames. -/
private lemma unit_etf_sign_gram_mul_transpose {m k : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) :
    (Matrix.of fun i₁ i₂ : Fin k ↦ Real.sign ((Vᵀ * V) i₁ i₂)) * Vᵀ =
      (((k : ℝ) / m) * etfProjectionBound m k) • Vᵀ := by
  have hmk := unit_etf_card_le hm hV
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmk)
  rcases hmk.eq_or_lt with rfl | hlt
  · have hS : (Matrix.of fun i₁ i₂ : Fin m ↦ Real.sign ((Vᵀ * V) i₁ i₂)) = 1 := by
      ext i₁ i₂; simp only [Matrix.of_apply, Matrix.one_apply]
      by_cases h : i₁ = i₂
      · subst h; simp [unit_etf_gram_diag hV i₁]
      · simp [h, unit_etf_gram_offDiag_zero_of_eq hm hV h]
    rw [hS, Matrix.one_mul, etfProjectionBound_self hm, div_self hm_pos.ne', mul_one, one_smul]
  · have ha_eq := unit_etf_coherence_eq_welch hm hlt hV
    have hkm_pos : (0 : ℝ) < (k : ℝ) - m := by linarith [show (m : ℝ) < k by exact_mod_cast hlt]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      linarith [show (1 : ℝ) < k by exact_mod_cast lt_of_le_of_lt hm hlt]
    have ha_pos : 0 < a₁ := ha_eq ▸ Real.sqrt_pos.mpr (by positivity)
    have hS : (Matrix.of fun i₁ i₂ : Fin k ↦ Real.sign ((Vᵀ * V) i₁ i₂)) =
        (1 - 1 / a₁) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 / a₁) • (Vᵀ * V) := by
      ext i₁ i₂; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases h : i₁ = i₂
      · subst h; simp only [↓reduceIte, unit_etf_gram_diag hV i₁, Real.sign_one]; ring
      · simp only [h, ↓reduceIte, mul_zero, zero_add, one_div, inv_mul_eq_div]
        exact sign_eq_div_abs_of_pos ha_pos (unit_etf_gram_offDiag_abs hV h)
    have hcoeff : (1 - 1 / a₁) + (1 / a₁) * ((k : ℝ) / m) =
        ((k : ℝ) / m) * etfProjectionBound m k := by
      rw [etfProjectionBound_eq_of_welch_inv hm hlt, ← ha_eq]
      field_simp [hm_pos.ne', hk_pos.ne', ha_pos.ne']; ring
    rw [hS, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      unit_etf_mul_transpose hm hV, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← add_smul, hcoeff]

private lemma muetf_cross_gram_abs {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) (i : Fin k) (j : Fin l) :
    |(Vᵀ * W) i j| = 1 / Real.sqrt m := by
  have hc := muetf_cross_coherence_eq_inv_sqrt hm hV hW hμ
  have hnorm := (Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply.mp hμ).2 i j
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Real.norm_eq_abs, hc] using hnorm

private lemma muetf_cross_sign_eq {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) (i : Fin k) (j : Fin l) :
    Real.sign ((Vᵀ * W) i j) = Real.sqrt m * (Vᵀ * W) i j := by
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have h := sign_eq_div_abs_of_pos (one_div_pos.mpr hsm_pos)
    (muetf_cross_gram_abs hm hV hW hμ i j)
  rw [h, div_div_eq_mul_div, div_one, mul_comm]

end PrivateHelpers

/-! ### Block test vector `t_θ` and block matrix `U_θ` -/

section TestPair

/-- The **MUETF block test vector** `t_θ ∈ ℝ^{k + l}` whose first `k` entries equal
`cos θ / √k` and whose last `l` entries equal `sin θ / √l`. -/
noncomputable def muetfTestVec (k l : ℕ) (θ : ℝ) : Fin (k + l) → ℝ :=
  Fin.addCases (fun _ ↦ Real.cos θ / Real.sqrt k) (fun _ ↦ Real.sin θ / Real.sqrt l)

/-- Defining formula for `muetfTestVec`. -/
theorem muetfTestVec_def (k l : ℕ) (θ : ℝ) :
    muetfTestVec k l θ =
      Fin.addCases (fun _ ↦ Real.cos θ / Real.sqrt k) (fun _ ↦ Real.sin θ / Real.sqrt l) :=
  (rfl)

/-- Evaluation of `muetfTestVec` on the first block `Fin.castAdd l i`. -/
@[simp, grind =]
theorem muetfTestVec_castAdd (k l : ℕ) (θ : ℝ) (i : Fin k) :
    muetfTestVec k l θ (Fin.castAdd l i) = Real.cos θ / Real.sqrt k := by
  rw [muetfTestVec_def]; exact Fin.addCases_left i

/-- Evaluation of `muetfTestVec` on the second block `Fin.natAdd k j`. -/
@[simp, grind =]
theorem muetfTestVec_natAdd (k l : ℕ) (θ : ℝ) (j : Fin l) :
    muetfTestVec k l θ (Fin.natAdd k j) = Real.sin θ / Real.sqrt l := by
  rw [muetfTestVec_def]; exact Fin.addCases_right j

/-- Entrywise nonnegativity of `muetfTestVec k l θ` for `θ ∈ [0, π / 2]`. -/
theorem muetfTestVec_nonneg {k l : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (p : Fin (k + l)) :
    0 ≤ muetfTestVec k l θ p := by
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
  · rw [muetfTestVec_castAdd]; exact div_nonneg hcos (Real.sqrt_nonneg _)
  · rw [muetfTestVec_natAdd]; exact div_nonneg hsin (Real.sqrt_nonneg _)

/-- Unit Euclidean norm of `muetfTestVec k l θ` whenever `1 ≤ k` and `1 ≤ l`. -/
theorem sum_sq_muetfTestVec {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (θ : ℝ) :
    ∑ p : Fin (k + l), (muetfTestVec k l θ p) ^ 2 = 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [Fin.sum_univ_add]
  simp only [muetfTestVec_castAdd, muetfTestVec_natAdd, div_pow,
    Real.sq_sqrt hk_pos.le, Real.sq_sqrt hl_pos.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hk_pos.ne', mul_div_cancel₀ _ hl_pos.ne', Real.cos_sq_add_sin_sq]

/-- The **MUETF block test matrix** `U_θ ∈ ℝ^{m × (k + l)}` concatenating
`cos θ * √(m / k) • V` and `sin θ * √(m / l) • W`. -/
noncomputable def muetfTestMatrix {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ) :
    Matrix (Fin m) (Fin (k + l)) ℝ :=
  Matrix.of fun r ↦
    Fin.addCases (fun i ↦ Real.cos θ * Real.sqrt ((m : ℝ) / k) * V r i)
      (fun j ↦ Real.sin θ * Real.sqrt ((m : ℝ) / l) * W r j)

/-- Defining formula for `muetfTestMatrix`. -/
theorem muetfTestMatrix_def {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ) :
    muetfTestMatrix V W θ =
      Matrix.of fun r ↦
        Fin.addCases (fun i ↦ Real.cos θ * Real.sqrt ((m : ℝ) / k) * V r i)
          (fun j ↦ Real.sin θ * Real.sqrt ((m : ℝ) / l) * W r j) :=
  (rfl)

/-- Evaluation of `muetfTestMatrix` on the first column block `Fin.castAdd l i`. -/
@[simp, grind =]
theorem muetfTestMatrix_castAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (r : Fin m) (i : Fin k) :
    muetfTestMatrix V W θ r (Fin.castAdd l i) =
      Real.cos θ * Real.sqrt ((m : ℝ) / k) * V r i := by
  rw [muetfTestMatrix_def, Matrix.of_apply, Fin.addCases_left]

/-- Evaluation of `muetfTestMatrix` on the second column block `Fin.natAdd k j`. -/
@[simp, grind =]
theorem muetfTestMatrix_natAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (r : Fin m) (j : Fin l) :
    muetfTestMatrix V W θ r (Fin.natAdd k j) =
      Real.sin θ * Real.sqrt ((m : ℝ) / l) * W r j := by
  rw [muetfTestMatrix_def, Matrix.of_apply, Fin.addCases_right]

/-- Row-orthonormality `U_θ * U_θᵀ = 1` for real unit-norm ETFs `V` and `W` (`1 ≤ m`). -/
theorem muetfTestMatrix_mul_transpose {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂) (θ : ℝ) :
    muetfTestMatrix V W θ * (muetfTestMatrix V W θ)ᵀ = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hV))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hW))
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have h1 : ∑ i : Fin k, muetfTestMatrix V W θ r (Fin.castAdd l i) *
      (muetfTestMatrix V W θ)ᵀ (Fin.castAdd l i) s =
      Real.cos θ ^ 2 * ((m : ℝ) / k) * (V * Vᵀ) r s := by
    simp only [Matrix.transpose_apply, muetfTestMatrix_castAdd, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : Real.sqrt ((m : ℝ) / k) * Real.sqrt ((m : ℝ) / k) = (m : ℝ) / k :=
      Real.mul_self_sqrt (by positivity)
    calc Real.cos θ * Real.sqrt ((m : ℝ) / k) * V r i *
          (Real.cos θ * Real.sqrt ((m : ℝ) / k) * V s i)
        = Real.cos θ ^ 2 * (Real.sqrt ((m : ℝ) / k) * Real.sqrt ((m : ℝ) / k)) *
            (V r i * V s i) := by ring
      _ = Real.cos θ ^ 2 * ((m : ℝ) / k) * (V r i * V s i) := by rw [hsq]
  have h2 : ∑ j : Fin l, muetfTestMatrix V W θ r (Fin.natAdd k j) *
      (muetfTestMatrix V W θ)ᵀ (Fin.natAdd k j) s =
      Real.sin θ ^ 2 * ((m : ℝ) / l) * (W * Wᵀ) r s := by
    simp only [Matrix.transpose_apply, muetfTestMatrix_natAdd, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : Real.sqrt ((m : ℝ) / l) * Real.sqrt ((m : ℝ) / l) = (m : ℝ) / l :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sin θ * Real.sqrt ((m : ℝ) / l) * W r j *
          (Real.sin θ * Real.sqrt ((m : ℝ) / l) * W s j)
        = Real.sin θ ^ 2 * (Real.sqrt ((m : ℝ) / l) * Real.sqrt ((m : ℝ) / l)) *
            (W r j * W s j) := by ring
      _ = Real.sin θ ^ 2 * ((m : ℝ) / l) * (W r j * W s j) := by rw [hsq]
  rw [h1, h2, unit_etf_mul_transpose hm hV, unit_etf_mul_transpose hm hW]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hm_pos.ne', hk_pos.ne', hl_pos.ne']; rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma muetfTestMatrix_gram_castAdd_castAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (i₁ i₂ : Fin k) :
    ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.castAdd l i₁) (Fin.castAdd l i₂) =
      Real.cos θ ^ 2 * ((m : ℝ) / k) * (Vᵀ * V) i₁ i₂ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, muetfTestMatrix_castAdd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : Real.sqrt ((m : ℝ) / k) * Real.sqrt ((m : ℝ) / k) = (m : ℝ) / k :=
    Real.mul_self_sqrt (by positivity)
  linear_combination (Real.cos θ ^ 2 * (V r i₁ * V r i₂)) * hsq

private lemma muetfTestMatrix_gram_natAdd_natAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (j₁ j₂ : Fin l) :
    ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.natAdd k j₁) (Fin.natAdd k j₂) =
      Real.sin θ ^ 2 * ((m : ℝ) / l) * (Wᵀ * W) j₁ j₂ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, muetfTestMatrix_natAdd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : Real.sqrt ((m : ℝ) / l) * Real.sqrt ((m : ℝ) / l) = (m : ℝ) / l :=
    Real.mul_self_sqrt (by positivity)
  linear_combination (Real.sin θ ^ 2 * (W r j₁ * W r j₂)) * hsq

private lemma muetfTestMatrix_gram_castAdd_natAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (i : Fin k) (j : Fin l) :
    ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.castAdd l i) (Fin.natAdd k j) =
      Real.cos θ * Real.sin θ * ((m : ℝ) / (Real.sqrt k * Real.sqrt l)) * (Vᵀ * W) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, muetfTestMatrix_castAdd,
    muetfTestMatrix_natAdd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsqrt : Real.sqrt ((m : ℝ) / k) * Real.sqrt ((m : ℝ) / l) =
      (m : ℝ) / (Real.sqrt k * Real.sqrt l) := by
    rw [Real.sqrt_div (Nat.cast_nonneg m), Real.sqrt_div (Nat.cast_nonneg m), div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg m)]
  linear_combination (Real.cos θ * Real.sin θ * (V r i * W r j)) * hsqrt

private lemma muetfTestMatrix_gram_natAdd_castAdd {m k l : ℕ}
    (V : Matrix (Fin m) (Fin k) ℝ) (W : Matrix (Fin m) (Fin l) ℝ) (θ : ℝ)
    (j : Fin l) (i : Fin k) :
    ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.natAdd k j) (Fin.castAdd l i) =
      Real.cos θ * Real.sin θ * ((m : ℝ) / (Real.sqrt k * Real.sqrt l)) * (Wᵀ * V) j i := by
  have hsym : ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.natAdd k j)
      (Fin.castAdd l i) =
      ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.castAdd l i) (Fin.natAdd k j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hsymVW : (Vᵀ * W) i j = (Wᵀ * V) j i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [hsym, muetfTestMatrix_gram_castAdd_natAdd, hsymVW]

/-- Diagonal entries of the Gram matrix `U_θᵀ * U_θ` equal `m * (t_θ p) ^ 2` for every `θ : ℝ`. -/
theorem muetfTest_diag_eq {m k l : ℕ}
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (θ : ℝ) (p : Fin (k + l)) :
    ((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p p =
      (m : ℝ) * (muetfTestVec k l θ p) ^ 2 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
  · rw [muetfTestMatrix_gram_castAdd_castAdd, unit_etf_gram_diag hV i, mul_one,
      muetfTestVec_castAdd, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  · rw [muetfTestMatrix_gram_natAdd_natAdd, unit_etf_gram_diag hW j, mul_one,
      muetfTestVec_natAdd, div_pow, Real.sq_sqrt (Nat.cast_nonneg l)]
    ring

/-- Action of the entrywise absolute Gram matrix `|U_θᵀ U_θ|` on `t_θ` for arbitrary
`θ ∈ [0, π / 2]`. -/
private lemma muetfTest_abs_gram_mulVec_general {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    (∀ i : Fin k,
      ((Matrix.of fun p q ↦ |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q|) *ᵥ
          muetfTestVec k l θ) (Fin.castAdd l i) =
        (Real.cos θ ^ 2 * etfProjectionBound m k + Real.sin θ ^ 2 * Real.sqrt m) *
          muetfTestVec k l θ (Fin.castAdd l i)) ∧
    (∀ j : Fin l,
      ((Matrix.of fun p q ↦ |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q|) *ᵥ
          muetfTestVec k l θ) (Fin.natAdd k j) =
        (Real.cos θ ^ 2 * Real.sqrt m + Real.sin θ ^ 2 * etfProjectionBound m l) *
          muetfTestVec k l θ (Fin.natAdd k j)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hV))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hW))
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsl_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  constructor
  · intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have h1 : ∑ i₂ : Fin k,
        |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.castAdd l i) (Fin.castAdd l i₂)| *
          muetfTestVec k l θ (Fin.castAdd l i₂) =
        Real.cos θ ^ 2 * etfProjectionBound m k * (Real.cos θ / Real.sqrt k) := by
      trans ∑ i₂ : Fin k,
          (Real.cos θ ^ 2 * ((m : ℝ) / k) * (Real.cos θ / Real.sqrt k)) * |(Vᵀ * V) i i₂|
      · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [muetfTestMatrix_gram_castAdd_castAdd, muetfTestVec_castAdd, abs_mul,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hm_pos.le hk_pos.le))]; ring
      · rw [← Finset.mul_sum, unit_etf_sum_abs_gram_row hm hV i]
        field_simp [hm_pos.ne', hk_pos.ne', hsk_pos.ne']
    have h2 : ∑ j : Fin l,
        |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.castAdd l i) (Fin.natAdd k j)| *
          muetfTestVec k l θ (Fin.natAdd k j) =
        Real.sin θ ^ 2 * Real.sqrt m * (Real.cos θ / Real.sqrt k) := by
      trans ∑ _j : Fin l, Real.cos θ * Real.sin θ * ((m : ℝ) / (Real.sqrt k * Real.sqrt l)) *
          (1 / Real.sqrt m) * (Real.sin θ / Real.sqrt l)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [muetfTestMatrix_gram_castAdd_natAdd, muetfTestVec_natAdd, abs_mul,
          abs_of_nonneg (mul_nonneg (mul_nonneg hcos hsin) (by positivity)),
          muetf_cross_gram_abs hm hV hW hμ i j]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hsm_pos.ne', hsk_pos.ne', hsl_pos.ne']; rw [Real.sq_sqrt hm_pos.le,
          Real.sq_sqrt hl_pos.le]; ring
    rw [h1, h2, muetfTestVec_castAdd]; ring
  · intro j; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]; rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin k,
        |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.natAdd k j) (Fin.castAdd l i)| *
          muetfTestVec k l θ (Fin.castAdd l i) =
        Real.cos θ ^ 2 * Real.sqrt m * (Real.sin θ / Real.sqrt l) := by
      trans ∑ _i : Fin k, Real.cos θ * Real.sin θ * ((m : ℝ) / (Real.sqrt k * Real.sqrt l)) *
          (1 / Real.sqrt m) * (Real.cos θ / Real.sqrt k)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [muetfTestMatrix_gram_natAdd_castAdd, muetfTestVec_castAdd, abs_mul,
          abs_of_nonneg (mul_nonneg (mul_nonneg hcos hsin) (by positivity)),
          muetf_cross_gram_abs hm hW hV hμ.symm j i]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hsm_pos.ne', hsk_pos.ne', hsl_pos.ne']
        rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hk_pos.le]; ring
    have h2 : ∑ j₂ : Fin l,
        |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) (Fin.natAdd k j) (Fin.natAdd k j₂)| *
          muetfTestVec k l θ (Fin.natAdd k j₂) =
        Real.sin θ ^ 2 * etfProjectionBound m l * (Real.sin θ / Real.sqrt l) := by
      trans ∑ j₂ : Fin l,
          (Real.sin θ ^ 2 * ((m : ℝ) / l) * (Real.sin θ / Real.sqrt l)) * |(Wᵀ * W) j j₂|
      · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [muetfTestMatrix_gram_natAdd_natAdd, muetfTestVec_natAdd, abs_mul,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hm_pos.le hl_pos.le))]; ring
      · rw [← Finset.mul_sum, unit_etf_sum_abs_gram_row hm hW j]
        field_simp [hm_pos.ne', hl_pos.ne', hsl_pos.ne']
    rw [h1, h2, muetfTestVec_natAdd]; ring

/-- Exact Chalmers–Lewicki objective value of the MUETF block test pair `(t_θ, U_θ)` for any
`θ ∈ [0, π / 2]`, holding uniformly for all `1 ≤ m ≤ k, l`. -/
theorem chalmersLewickiObjective_muetfTest {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
    chalmersLewickiObjective (muetfTestVec k l θ) (muetfTestMatrix V W θ) =
      Real.cos θ ^ 4 * etfProjectionBound m k + Real.sin θ ^ 4 * etfProjectionBound m l +
        2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 * Real.sqrt m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hV))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hW))
  obtain ⟨hblock1, hblock2⟩ := muetfTest_abs_gram_mulVec_general hm hV hW hμ hθ
  rw [chalmersLewickiObjective_eq_dotProduct, dotProduct, Fin.sum_univ_add]
  simp_rw [hblock1, hblock2, muetfTestVec_castAdd, muetfTestVec_natAdd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hl_pos).ne']
  rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hl_pos.le]; ring

/-- At the optimal angle `θ = muetfOptimalAngle m k l` (with `1 < m`), the Chalmers–Lewicki
objective of `(t_θ, U_θ)` equals `muetfLowerBound m k l`. -/
theorem chalmersLewickiObjective_muetfTest_optimal {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) :
    chalmersLewickiObjective (muetfTestVec k l (muetfOptimalAngle m k l))
        (muetfTestMatrix V W (muetfOptimalAngle m k l)) =
      muetfLowerBound m k l := by
  have hmk := unit_etf_card_le hm.le hV
  have hml := unit_etf_card_le hm.le hW
  let θ := muetfOptimalAngle m k l
  have hcos2 := cos_two_mul_muetfOptimalAngle hm hmk hml
  have ht1 := cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt hm hmk hml hcos2
  have ht2 := cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound hm hmk hml hcos2
  rw [chalmersLewickiObjective_muetfTest hm.le hV hW hμ (muetfOptimalAngle_mem_Icc hm hmk hml)]
  linear_combination Real.cos θ ^ 2 * ht1 + Real.sin θ ^ 2 * ht2 +
    muetfLowerBound m k l * Real.cos_sq_add_sin_sq θ

end TestPair

/-! ### Main MUETF lower bound for maximal relative projection constants -/

section MainLowerBound

/-- **Mutually unbiased ETF lower bound for maximal relative projection constants.** If
`V : Matrix (Fin m) (Fin k) ℝ` and `W : Matrix (Fin m) (Fin l) ℝ` are mutually unbiased real
unit-norm equiangular tight frames in `ℝ^m` with `1 < m`, then
`muetfLowerBound m k l ≤ NormedSpace.maxRelProjConst m (k + l)`. -/
theorem muetfLowerBound_le_maxRelProjConst {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) :
    muetfLowerBound m k l ≤ NormedSpace.maxRelProjConst m (k + l) := by
  have hk : 1 ≤ k := le_trans hm.le (unit_etf_card_le hm.le hV)
  have hl : 1 ≤ l := le_trans hm.le (unit_etf_card_le hm.le hW)
  rw [← chalmersLewickiObjective_muetfTest_optimal hm hV hW hμ]
  exact chalmersLewickiObjective_le_maxRelProjConst
    (sum_sq_muetfTestVec hk hl (muetfOptimalAngle m k l))
    (muetfTestMatrix_mul_transpose hm.le hV hW (muetfOptimalAngle m k l))

end MainLowerBound

/-! ### Spectral optimality properties of the MUETF test pair `(t_θ, U_θ)` -/

section SpectralProperties

/-- **First spectral optimality identity (`|U_θᵀ U_θ| t_θ = γ_{m, k, l} t_θ`).** For `1 < m`,
mutually unbiased real unit-norm ETFs `V` and `W`, and any angle `θ ∈ [0, π / 2]` satisfying
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`, `muetfTestVec k l θ` is an eigenvector of the
entrywise absolute Gram matrix of `muetfTestMatrix V W θ` with eigenvalue
`muetfLowerBound m k l`. -/
theorem muetfTest_abs_gram_mulVec {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    (Matrix.of fun p q ↦ |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q|) *ᵥ
        muetfTestVec k l θ =
      muetfLowerBound m k l • muetfTestVec k l θ := by
  have hmk := unit_etf_card_le hm.le hV
  have hml := unit_etf_card_le hm.le hW
  obtain ⟨hblock1, hblock2⟩ := muetfTest_abs_gram_mulVec_general hm.le hV hW hμ hθ_mem
  have ht1 := cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt hm hmk hml hθ
  have ht2 := cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound hm hmk hml hθ
  ext p
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
  · rw [hblock1 i, ht1, Pi.smul_apply, smul_eq_mul]
  · rw [hblock2 j, ht2, Pi.smul_apply, smul_eq_mul]

private lemma etf_diag_sign_row {m k : ℕ} (hm : 1 ≤ m) {V : Matrix (Fin m) (Fin k) ℝ}
    {A₁ a₁ α : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁) (hα : 0 < α) (i : Fin k) (r : Fin m) :
    (∑ i₂ : Fin k, (α / Real.sqrt k) *
      Real.sign ((α ^ 2 * ((m : ℝ) / k)) * (Vᵀ * V) i i₂) *
      (α / Real.sqrt k) * (α * Real.sqrt ((m : ℝ) / k) * V r i₂)) =
    (α ^ 2 * etfProjectionBound m k / m) * (α * Real.sqrt ((m : ℝ) / k) * V r i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hV))
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  trans ∑ i₂ : Fin k, (α ^ 2 / k * (α * Real.sqrt ((m : ℝ) / k))) *
      (Real.sign ((Vᵀ * V) i i₂) * Vᵀ i₂ r)
  · refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [sign_mul_of_pos (mul_pos (sq_pos_of_pos hα) (div_pos hm_pos hk_pos)),
      Matrix.transpose_apply]
    field_simp [hsk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]; ring
  · rw [← Finset.mul_sum]
    have hact : (∑ i₂ : Fin k, Real.sign ((Vᵀ * V) i i₂) * Vᵀ i₂ r) =
        (((k : ℝ) / m) * etfProjectionBound m k) * Vᵀ i r := by
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun (unit_etf_sign_gram_mul_transpose hm hV) i) r
    rw [hact, Matrix.transpose_apply]; field_simp [hm_pos.ne', hk_pos.ne']

private lemma muetf_cross_sign_row {m k l : ℕ} (hm : 1 ≤ m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c α β : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c) (hα : 0 < α) (hβ : 0 < β) (i : Fin k) (r : Fin m) :
    (∑ j₂ : Fin l, (α / Real.sqrt k) *
      Real.sign ((α * β * ((m : ℝ) / (Real.sqrt k * Real.sqrt l))) * (Vᵀ * W) i j₂) *
      (β / Real.sqrt l) * (β * Real.sqrt ((m : ℝ) / l) * W r j₂)) =
    (β ^ 2 * Real.sqrt m / m) * (α * Real.sqrt ((m : ℝ) / k) * V r i) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hV))
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (lt_of_lt_of_le hm (unit_etf_card_le hm hW))
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsl_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  trans ∑ j₂ : Fin l, (α * β ^ 2 * Real.sqrt m * Real.sqrt ((m : ℝ) / l) /
      (Real.sqrt k * Real.sqrt l)) * ((Vᵀ * W) i j₂ * Wᵀ j₂ r)
  · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [sign_mul_of_pos (mul_pos (mul_pos hα hβ) (by positivity)),
      muetf_cross_sign_eq hm hV hW hμ i j₂, Matrix.transpose_apply]; ring
  · rw [← Finset.mul_sum]
    have hact : (∑ j₂ : Fin l, (Vᵀ * W) i j₂ * Wᵀ j₂ r) = ((l : ℝ) / m) * V r i := by
      have hmat : (Vᵀ * W) * Wᵀ = ((l : ℝ) / m) • Vᵀ := by
        rw [Matrix.mul_assoc, unit_etf_mul_transpose hm hW, Matrix.mul_smul, Matrix.mul_one]
      simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
        using congrFun (congrFun hmat i) r
    rw [hact, Real.sqrt_div hm_pos.le, Real.sqrt_div hm_pos.le]
    field_simp [hm_pos.ne', hsm_pos.ne', hsk_pos.ne', hsl_pos.ne']; rw [Real.sq_sqrt hl_pos.le]

/-- **Second spectral optimality identity
(`T_θ sgn(U_θᵀ U_θ) T_θ U_θᵀ = (γ_{m, k, l} / m) • U_θᵀ`).** Holds uniformly for all
`1 < m`, all mutually unbiased real unit-norm ETFs `V` and `W` (including the square cases
`k = m` and `l = m`), and any `θ ∈ [0, π / 2]` with
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem muetfTest_sign_eigen {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) :
    (Matrix.diagonal (muetfTestVec k l θ) *
        (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q)) *
        Matrix.diagonal (muetfTestVec k l θ)) * (muetfTestMatrix V W θ)ᵀ =
      (muetfLowerBound m k l / m) • (muetfTestMatrix V W θ)ᵀ := by
  have hmk := unit_etf_card_le hm.le hV
  have hml := unit_etf_card_le hm.le hW
  have hcos_pos := cos_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  have hsin_pos := sin_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  have ht1 := cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt hm hmk hml hθ
  have ht2 := cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound hm hmk hml hθ
  ext p r
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_add]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
  · simp only [muetfTestMatrix_gram_castAdd_castAdd, muetfTestMatrix_gram_castAdd_natAdd,
      muetfTestVec_castAdd, muetfTestVec_natAdd, Matrix.transpose_apply, muetfTestMatrix_castAdd,
      muetfTestMatrix_natAdd]
    rw [etf_diag_sign_row hm.le hV hcos_pos i r,
      muetf_cross_sign_row hm.le hV hW hμ hcos_pos hsin_pos i r,
      ← add_mul, ← add_div, ht1]
  · simp only [muetfTestMatrix_gram_natAdd_castAdd, muetfTestMatrix_gram_natAdd_natAdd,
      muetfTestVec_castAdd, muetfTestVec_natAdd, Matrix.transpose_apply, muetfTestMatrix_castAdd,
      muetfTestMatrix_natAdd, mul_comm (Real.cos θ) (Real.sin θ),
      mul_comm (Real.sqrt k) (Real.sqrt l)]
    rw [muetf_cross_sign_row hm.le hW hV hμ.symm hsin_pos hcos_pos j r,
      etf_diag_sign_row hm.le hW hsin_pos j r, ← add_mul, ← add_div, ht2]

/-- Combined diagonal consequence of the two spectral optimality identities for `(t_θ, U_θ)` via
`chalmersLewicki_maximizer_diag_eq`. -/
theorem muetfTest_diagonal_eigen_diag_eq {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) (p : Fin (k + l)) :
    ((muetfTestMatrix V W θ)ᵀ *
        Matrix.diagonal (fun _ : Fin m ↦ muetfLowerBound m k l / m) *
        muetfTestMatrix V W θ) p p =
      muetfLowerBound m k l * (muetfTestVec k l θ p) ^ 2 := by
  have habs := muetfTest_abs_gram_mulVec hm hV hW hμ hθ_mem hθ
  have heig : (Matrix.diagonal (muetfTestVec k l θ) *
      (Matrix.of fun i j ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) i j)) *
      Matrix.diagonal (muetfTestVec k l θ)) * (muetfTestMatrix V W θ)ᵀ =
      (muetfTestMatrix V W θ)ᵀ * Matrix.diagonal (fun _ : Fin m ↦ muetfLowerBound m k l / m) := by
    rw [muetfTest_sign_eigen hm hV hW hμ hθ_mem hθ]
    ext i r
    simp [Matrix.mul_diagonal, mul_comm]
  exact chalmersLewicki_maximizer_diag_eq habs heig p

private lemma muetfTestVec_pos_of_cos_two_mul_eq {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k)
    (hml : m ≤ l) {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l) (p : Fin (k + l)) :
    0 < muetfTestVec k l θ p := by
  have hcos := cos_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  have hsin := sin_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
  · rw [muetfTestVec_castAdd]
    exact div_pos hcos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hm.le hmk)))
  · rw [muetfTestVec_natAdd]
    exact div_pos hsin (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hm.le hml)))

/-- **Leading-eigenvector optimality (`sᵀ |U_θᵀ U_θ| s ≤ γ_{m, k, l}` for unit `s`).** For `1 < m`,
mutually unbiased real unit-norm ETFs `V` and `W`, and any `θ ∈ [0, π / 2]` satisfying
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`, the entrywise absolute Gram matrix
`|U_θᵀ U_θ|` achieves its maximum Rayleigh quotient `muetfLowerBound m k l` at `t_θ`. -/
theorem muetfTest_abs_gram_le {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l)
    (s : Fin (k + l) → ℝ) (hs : ∑ p : Fin (k + l), (s p) ^ 2 = 1) :
    dotProduct s
        ((Matrix.of fun p q ↦ |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q|) *ᵥ s) ≤
      muetfLowerBound m k l := by
  let t := muetfTestVec k l θ
  let M : Matrix (Fin (k + l)) (Fin (k + l)) ℝ :=
    Matrix.of fun p q ↦ |((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q|
  have ht_pos : ∀ p, 0 < t p := muetfTestVec_pos_of_cos_two_mul_eq hm
    (unit_etf_card_le hm.le hV) (unit_etf_card_le hm.le hW) hθ_mem hθ
  have hM_symm : ∀ p q, M p q = M q p := fun p q ↦ by
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hMeig := muetfTest_abs_gram_mulVec hm hV hW hμ hθ_mem hθ
  have hterm : ∀ p q, M p q * (2 * (s p * s q)) ≤
      M p q * ((s p ^ 2 / t p) * t q + (s q ^ 2 / t q) * t p) := fun p q ↦ by
    have hsq_nn : 0 ≤ (t p * t q) * (|s p| / t p - |s q| / t q) ^ 2 :=
      mul_nonneg (mul_pos (ht_pos p) (ht_pos q)).le (sq_nonneg _)
    have hsq_eq : (t p * t q) * (|s p| / t p - |s q| / t q) ^ 2 =
        (s p ^ 2 / t p) * t q + (s q ^ 2 / t q) * t p - 2 * (|s p| * |s q|) := by
      field_simp [(ht_pos p).ne', (ht_pos q).ne']
      calc (t q * |s p| - t p * |s q|) ^ 2
          = t q ^ 2 * |s p| ^ 2 + t p ^ 2 * |s q| ^ 2 - 2 * (t p * t q * |s p| * |s q|) := by ring
        _ = t q ^ 2 * s p ^ 2 + t p ^ 2 * s q ^ 2 - t p * t q * |s p| * |s q| * 2 := by
            rw [sq_abs, sq_abs]; ring
    have habs_le : s p * s q ≤ |s p| * |s q| := abs_mul (s p) (s q) ▸ le_abs_self _
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h1 : 2 * dotProduct s (M *ᵥ s) =
      ∑ p : Fin (k + l), ∑ q : Fin (k + l), M p q * (2 * (s p * s q)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hsum_le : 2 * dotProduct s (M *ᵥ s) ≤ ∑ p : Fin (k + l), ∑ q : Fin (k + l),
      M p q * ((s p ^ 2 / t p) * t q + (s q ^ 2 / t q) * t p) :=
    h1 ▸ Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm p q
  have h3 : (∑ p : Fin (k + l), ∑ q : Fin (k + l),
        M p q * ((s p ^ 2 / t p) * t q + (s q ^ 2 / t q) * t p)) = 2 * muetfLowerBound m k l := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q ↦ M p q * ((s q ^ 2 / t q) * t p))]
    simp_rw [hM_symm, ← two_mul]; congr 1
    have hrow : ∀ p : Fin (k + l), (∑ q : Fin (k + l), M p q * ((s p ^ 2 / t p) * t q)) =
        muetfLowerBound m k l * (s p) ^ 2 := fun p ↦ by
      have hr : (∑ q : Fin (k + l), M p q * ((s p ^ 2 / t p) * t q)) =
          (s p ^ 2 / t p) * (M *ᵥ t) p := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hr, congrFun hMeig p, Pi.smul_apply, smul_eq_mul]
      change (s p ^ 2 / t p) * (muetfLowerBound m k l * t p) = muetfLowerBound m k l * (s p) ^ 2
      field_simp [(ht_pos p).ne']
    simp only [hrow, ← Finset.mul_sum, hs, mul_one]
  linarith

private lemma dotProduct_mulVec_mulVec {r c₁ c₂ : ℕ}
    (B₁ : Matrix (Fin r) (Fin c₁) ℝ) (B₂ : Matrix (Fin r) (Fin c₂) ℝ)
    (v₁ : Fin c₁ → ℝ) (v₂ : Fin c₂ → ℝ) :
    dotProduct (B₁ *ᵥ v₁) (B₂ *ᵥ v₂) = dotProduct v₁ ((B₁ᵀ * B₂) *ᵥ v₂) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma dotProduct_sub_self {n : ℕ} (u v : Fin n → ℝ) :
    dotProduct (u - v) (u - v) = dotProduct u u - 2 * dotProduct u v + dotProduct v v := by
  simp only [dotProduct, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_comm (v _)]; ring

private lemma unit_etf_sign_quad_le {m k : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁)
    (x₁ : Fin k → ℝ) :
    dotProduct x₁ ((Matrix.of fun i₁ i₂ ↦ Real.sign ((Vᵀ * V) i₁ i₂)) *ᵥ x₁) ≤
      etfProjectionBound m k * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by
  have hmk := unit_etf_card_le hm.le hV
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm.le hmk)
  rcases hmk.eq_or_lt with rfl | hlt
  · have hS : (Matrix.of fun i₁ i₂ : Fin m ↦ Real.sign ((Vᵀ * V) i₁ i₂)) = 1 := by
      ext i₁ i₂; simp only [Matrix.of_apply, Matrix.one_apply]
      by_cases h : i₁ = i₂
      · subst h; simp [unit_etf_gram_diag hV i₁]
      · simp [h, unit_etf_gram_offDiag_zero_of_eq hm.le hV h]
    have hVV1 : V * Vᵀ = 1 := by rw [unit_etf_mul_transpose hm.le hV, div_self hm_pos.ne', one_smul]
    rw [hS, Matrix.one_mulVec, etfProjectionBound_self hm.le, one_mul,
      dotProduct_mulVec_mulVec V V x₁ x₁, mul_eq_one_comm.mp hVV1, Matrix.one_mulVec]
  · have ha_eq := unit_etf_coherence_eq_welch hm.le hlt hV
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (1 : ℝ) < m by exact_mod_cast hm]
    have hkm_pos : (0 : ℝ) < (k : ℝ) - m := by linarith [show (m : ℝ) < k by exact_mod_cast hlt]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      linarith [show (1 : ℝ) < k by exact_mod_cast lt_of_lt_of_le hm hlt.le]
    have ha_pos : 0 < a₁ :=
      ha_eq ▸ Real.sqrt_pos.mpr (div_pos hkm_pos (mul_pos hm_pos hk1_pos))
    have ha_lt_one : a₁ < 1 := by
      rw [ha_eq]; refine (Real.sqrt_lt_sqrt (div_nonneg hkm_pos.le
        (mul_pos hm_pos hk1_pos).le) ?_).trans_eq Real.sqrt_one
      rw [div_lt_one (mul_pos hm_pos hk1_pos)]; nlinarith
    have hS : (Matrix.of fun i₁ i₂ : Fin k ↦ Real.sign ((Vᵀ * V) i₁ i₂)) =
        (1 - 1 / a₁) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 / a₁) • (Vᵀ * V) := by
      ext i₁ i₂; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      by_cases h : i₁ = i₂
      · subst h; simp only [↓reduceIte, unit_etf_gram_diag hV i₁, Real.sign_one]; ring
      · simp only [h, ↓reduceIte, mul_zero, zero_add, one_div, inv_mul_eq_div]
        exact sign_eq_div_abs_of_pos ha_pos (unit_etf_gram_offDiag_abs hV h)
    have hquad : dotProduct x₁ ((Matrix.of fun i₁ i₂ ↦ Real.sign ((Vᵀ * V) i₁ i₂)) *ᵥ x₁) =
        (1 - 1 / a₁) * dotProduct x₁ x₁ + (1 / a₁) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_mulVec_mulVec V V x₁ x₁]
    have hproj : ((m : ℝ) / k) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) ≤ dotProduct x₁ x₁ := by
      let c : ℝ := (m : ℝ) / k
      let z : Fin k → ℝ := Vᵀ *ᵥ (V *ᵥ x₁)
      have hz1 : dotProduct x₁ z = dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by
        dsimp [z]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have hz2 : dotProduct z z = ((k : ℝ) / m) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by
        dsimp [z]; rw [dotProduct_mulVec_mulVec Vᵀ Vᵀ (V *ᵥ x₁) (V *ᵥ x₁),
          Matrix.transpose_transpose, unit_etf_mul_transpose hm.le hV, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hnn : 0 ≤ dotProduct (x₁ - c • z) (x₁ - c • z) :=
        Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      simp only [dotProduct_sub_self, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hz1, hz2] at hnn
      have hcancel : c ^ 2 * (((k : ℝ) / m) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁)) =
          c * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by dsimp [c]; field_simp [hm_pos.ne', hk_pos.ne']
      linarith
    have hbound : (1 - 1 / a₁) * ((m : ℝ) / k) + 1 / a₁ = etfProjectionBound m k := by
      rw [etfProjectionBound_eq_of_welch_inv hm.le hlt, ← ha_eq]
      field_simp [hm_pos.ne', hk_pos.ne', ha_pos.ne']; ring
    have hcoeff_neg : 1 - 1 / a₁ ≤ 0 := by linarith [(one_lt_div ha_pos).mpr ha_lt_one]
    calc dotProduct x₁ ((Matrix.of fun i₁ i₂ ↦ Real.sign ((Vᵀ * V) i₁ i₂)) *ᵥ x₁)
        ≤ (1 - 1 / a₁) * (((m : ℝ) / k) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁)) +
            (1 / a₁) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) :=
          hquad ▸ add_le_add_left (mul_le_mul_of_nonpos_left hproj hcoeff_neg) _
      _ = etfProjectionBound m k * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by rw [← hbound]; ring

private lemma etf_scaled_sign_quad_le {m k : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {A₁ a₁ α : ℝ} (hV : Matrix.IsETF V A₁ 1 a₁)
    (hα : 0 < α) (x₁ : Fin k → ℝ) :
    (∑ i₁ : Fin k, ∑ i₂ : Fin k,
        x₁ i₁ * ((α / Real.sqrt k) * Real.sign ((α ^ 2 * ((m : ℝ) / k)) * (Vᵀ * V) i₁ i₂) *
          (α / Real.sqrt k)) * x₁ i₂) ≤
      (α ^ 2 / m) * etfProjectionBound m k *
        dotProduct (Real.sqrt ((m : ℝ) / k) • (V *ᵥ x₁))
          (Real.sqrt ((m : ℝ) / k) • (V *ᵥ x₁)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hm.le (unit_etf_card_le hm.le hV))
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have heq : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
        x₁ i₁ * ((α / Real.sqrt k) * Real.sign ((α ^ 2 * ((m : ℝ) / k)) * (Vᵀ * V) i₁ i₂) *
          (α / Real.sqrt k)) * x₁ i₂) =
      (α ^ 2 / k) * dotProduct x₁ ((Matrix.of fun i₁ i₂ ↦ Real.sign ((Vᵀ * V) i₁ i₂)) *ᵥ x₁) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [sign_mul_of_pos (mul_pos (sq_pos_of_pos hα) (div_pos hm_pos hk_pos))]
    field_simp [hsk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]; ring
  have hu : dotProduct (Real.sqrt ((m : ℝ) / k) • (V *ᵥ x₁))
      (Real.sqrt ((m : ℝ) / k) • (V *ᵥ x₁)) = ((m : ℝ) / k) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁) := by
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (div_nonneg hm_pos.le hk_pos.le)]
  rw [heq, hu]
  calc (α ^ 2 / k) * dotProduct x₁ ((Matrix.of fun i₁ i₂ ↦ Real.sign ((Vᵀ * V) i₁ i₂)) *ᵥ x₁)
      ≤ (α ^ 2 / k) * (etfProjectionBound m k * dotProduct (V *ᵥ x₁) (V *ᵥ x₁)) :=
        mul_le_mul_of_nonneg_left (unit_etf_sign_quad_le hm hV x₁)
          (div_nonneg (sq_nonneg _) hk_pos.le)
    _ = (α ^ 2 / m) * etfProjectionBound m k *
          (((m : ℝ) / k) * dotProduct (V *ᵥ x₁) (V *ᵥ x₁)) := by field_simp [hm_pos.ne', hk_pos.ne']

private lemma muetfTest_sign_quad_upper_block {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l)
    (x : Fin (k + l) → ℝ) :
    let u₁ : Fin m → ℝ := Real.sqrt ((m : ℝ) / k) • (V *ᵥ fun i ↦ x (Fin.castAdd l i))
    let u₂ : Fin m → ℝ := Real.sqrt ((m : ℝ) / l) • (W *ᵥ fun j ↦ x (Fin.natAdd k j))
    dotProduct x
        ((Matrix.diagonal (muetfTestVec k l θ) *
          (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ *
            muetfTestMatrix V W θ) p q)) *
          Matrix.diagonal (muetfTestVec k l θ)) *ᵥ x) ≤
      (Real.cos θ ^ 2 / m) * etfProjectionBound m k * dotProduct u₁ u₁ +
        2 * (Real.cos θ * Real.sin θ / Real.sqrt m) * dotProduct u₁ u₂ +
        (Real.sin θ ^ 2 / m) * etfProjectionBound m l * dotProduct u₂ u₂ := by
  intro u₁ u₂
  have hmk := unit_etf_card_le hm.le hV
  have hml := unit_etf_card_le hm.le hW
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hm.le hmk))
  have hsl_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hm.le hml))
  have hcos_pos := cos_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  have hsin_pos := sin_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  let x₁ : Fin k → ℝ := fun i ↦ x (Fin.castAdd l i)
  let x₂ : Fin l → ℝ := fun j ↦ x (Fin.natAdd k j)
  let A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ :=
    Matrix.diagonal (muetfTestVec k l θ) *
      (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q)) *
      Matrix.diagonal (muetfTestVec k l θ)
  have hA_quad : dotProduct x (A *ᵥ x) =
      (∑ i₁ : Fin k, ∑ i₂ : Fin k, x₁ i₁ * A (Fin.castAdd l i₁) (Fin.castAdd l i₂) * x₁ i₂) +
      (∑ i : Fin k, ∑ j : Fin l, x₁ i * A (Fin.castAdd l i) (Fin.natAdd k j) * x₂ j) +
      (∑ j : Fin l, ∑ i : Fin k, x₂ j * A (Fin.natAdd k j) (Fin.castAdd l i) * x₁ i) +
      (∑ j₁ : Fin l, ∑ j₂ : Fin l, x₂ j₁ * A (Fin.natAdd k j₁) (Fin.natAdd k j₂) * x₂ j₂) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Fin.sum_univ_add]; simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]; dsimp [x₁, x₂]; ring
  have hb11 : (∑ i₁ : Fin k, ∑ i₂ : Fin k,
        x₁ i₁ * A (Fin.castAdd l i₁) (Fin.castAdd l i₂) * x₁ i₂) ≤
      (Real.cos θ ^ 2 / m) * etfProjectionBound m k * dotProduct u₁ u₁ := by
    simp_rw [show ∀ i₁ i₂, A (Fin.castAdd l i₁) (Fin.castAdd l i₂) = (Real.cos θ / Real.sqrt k) *
        Real.sign ((Real.cos θ ^ 2 * ((m : ℝ) / k)) * (Vᵀ * V) i₁ i₂) * (Real.cos θ / Real.sqrt k)
      from fun i₁ i₂ ↦ by dsimp [A]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
        muetfTestMatrix_gram_castAdd_castAdd, muetfTestVec_castAdd, muetfTestVec_castAdd]]
    exact etf_scaled_sign_quad_le hm hV hcos_pos x₁
  have hb22 : (∑ j₁ : Fin l, ∑ j₂ : Fin l,
        x₂ j₁ * A (Fin.natAdd k j₁) (Fin.natAdd k j₂) * x₂ j₂) ≤
      (Real.sin θ ^ 2 / m) * etfProjectionBound m l * dotProduct u₂ u₂ := by
    simp_rw [show ∀ j₁ j₂, A (Fin.natAdd k j₁) (Fin.natAdd k j₂) = (Real.sin θ / Real.sqrt l) *
        Real.sign ((Real.sin θ ^ 2 * ((m : ℝ) / l)) * (Wᵀ * W) j₁ j₂) * (Real.sin θ / Real.sqrt l)
      from fun j₁ j₂ ↦ by dsimp [A]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
        muetfTestMatrix_gram_natAdd_natAdd, muetfTestVec_natAdd, muetfTestVec_natAdd]]
    exact etf_scaled_sign_quad_le hm hW hsin_pos x₂
  have hb12 : (∑ i : Fin k, ∑ j : Fin l,
        x₁ i * A (Fin.castAdd l i) (Fin.natAdd k j) * x₂ j) =
      (Real.cos θ * Real.sin θ / Real.sqrt m) * dotProduct u₁ u₂ := by
    have heq : (∑ i : Fin k, ∑ j : Fin l,
          x₁ i * A (Fin.castAdd l i) (Fin.natAdd k j) * x₂ j) =
        (Real.cos θ * Real.sin θ * Real.sqrt m / (Real.sqrt k * Real.sqrt l)) *
          dotProduct (V *ᵥ x₁) (W *ᵥ x₂) := by
      rw [dotProduct_mulVec_mulVec V W x₁ x₂]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [A]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
        muetfTestMatrix_gram_castAdd_natAdd, muetfTestVec_castAdd, muetfTestVec_natAdd,
        sign_mul_of_pos (mul_pos (mul_pos hcos_pos hsin_pos)
          (div_pos hm_pos (mul_pos hsk_pos hsl_pos))),
        muetf_cross_sign_eq hm.le hV hW hμ i j]; ring
    have hu12 : dotProduct u₁ u₂ =
        ((m : ℝ) / (Real.sqrt k * Real.sqrt l)) * dotProduct (V *ᵥ x₁) (W *ᵥ x₂) := by
      dsimp [u₁, u₂, x₁, x₂]; simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul,
        ← mul_assoc, Real.sqrt_div hm_pos.le, div_mul_div_comm,
        Real.mul_self_sqrt hm_pos.le, mul_comm (Real.sqrt l)]
    rw [heq, hu12]; field_simp [hsm_pos.ne', hsk_pos.ne',
      hsl_pos.ne']; rw [Real.sq_sqrt hm_pos.le]; ring
  have hb21 : (∑ j : Fin l, ∑ i : Fin k,
        x₂ j * A (Fin.natAdd k j) (Fin.castAdd l i) * x₁ i) =
      (Real.cos θ * Real.sin θ / Real.sqrt m) * dotProduct u₁ u₂ := by
    rw [← hb12, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hVW : (Wᵀ * V) j i = (Vᵀ * W) i j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    dsimp [A]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply,
      muetfTestMatrix_gram_natAdd_castAdd, muetfTestMatrix_gram_castAdd_natAdd, hVW]; ring
  change dotProduct x (A *ᵥ x) ≤ _; rw [hA_quad]; linarith

private lemma muetfTest_sign_quad_rem_le {m k l : ℕ} (hm : 1 < m) (hmk : m ≤ k) (hml : m ≤ l)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l)
    (u₁ u₂ : Fin m → ℝ) :
    (Real.cos θ ^ 2 / m) * etfProjectionBound m k * dotProduct u₁ u₁ +
        2 * (Real.cos θ * Real.sin θ / Real.sqrt m) * dotProduct u₁ u₂ +
        (Real.sin θ ^ 2 / m) * etfProjectionBound m l * dotProduct u₂ u₂ ≤
      (muetfLowerBound m k l / m) *
        dotProduct (Real.cos θ • u₁ + Real.sin θ • u₂) (Real.cos θ • u₁ + Real.sin θ • u₂) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hcos_pos := cos_pos_of_cos_two_mul_eq hm hmk hml hθ_mem hθ
  have ht1 := cos_sq_mul_etfProjectionBound_add_sin_sq_mul_sqrt hm hmk hml hθ
  have ht2 := cos_sq_mul_sqrt_add_sin_sq_mul_etfProjectionBound hm hmk hml hθ
  have hsq_tr := Real.cos_sq_add_sin_sq θ
  have hsq_m : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hsm_gt : muetfLowerBound m k l < Real.sqrt m := by
    have h1 := etfProjectionBound_lt_sqrt hm hmk; nlinarith [sq_pos_of_pos hcos_pos]
  have hc1 : (muetfLowerBound m k l / m) * Real.cos θ ^ 2 -
      (Real.cos θ ^ 2 / m) * etfProjectionBound m k =
      ((Real.sqrt m - muetfLowerBound m k l) / m) * Real.sin θ ^ 2 := by
    field_simp [hm_pos.ne']; nlinarith
  have hc2 : (muetfLowerBound m k l / m) * Real.sin θ ^ 2 -
      (Real.sin θ ^ 2 / m) * etfProjectionBound m l =
      ((Real.sqrt m - muetfLowerBound m k l) / m) * Real.cos θ ^ 2 := by
    field_simp [hm_pos.ne']; nlinarith
  have hc12 : (muetfLowerBound m k l / m) * (2 * Real.cos θ * Real.sin θ) -
      2 * (Real.cos θ * Real.sin θ / Real.sqrt m) =
      ((Real.sqrt m - muetfLowerBound m k l) / m) * (-2 * Real.sin θ * Real.cos θ) := by
    have hm_sq : Real.sin θ * (m : ℝ) = Real.sin θ * Real.sqrt m ^ 2 :=
      congrArg (Real.sin θ * ·) hsq_m.symm
    field_simp [hm_pos.ne', hsm_pos.ne']; linarith
  have hrem_nn : 0 ≤ ((Real.sqrt m - muetfLowerBound m k l) / m) *
      ∑ r : Fin m, (Real.sin θ * u₁ r - Real.cos θ * u₂ r) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hsm_gt.le) hm_pos.le)
      (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
  have hsum_expand : (∑ r : Fin m, (Real.sin θ * u₁ r - Real.cos θ * u₂ r) ^ 2) =
      Real.sin θ ^ 2 * dotProduct u₁ u₁ + (-2 * Real.sin θ * Real.cos θ) * dotProduct u₁ u₂ +
        Real.cos θ ^ 2 * dotProduct u₂ u₂ := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [dotProduct_add, add_dotProduct, add_dotProduct]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm u₂ u₁]
  have hd1 := congrArg (· * dotProduct u₁ u₁) hc1
  have hd2 := congrArg (· * dotProduct u₂ u₂) hc2
  have hd12 := congrArg (· * dotProduct u₁ u₂) hc12
  rw [hsum_expand] at hrem_nn; linarith

/-- **Top-`m` quadratic-form upper bound
(`xᵀ T_θ sgn(U_θᵀ U_θ) T_θ x ≤ (γ_{m, k, l} / m) ‖U_θ x‖₂²`).** Holds uniformly for all `1 < m`,
all mutually unbiased real unit-norm ETFs `V` and `W` (including `k = m` and `l = m`), and any
`θ ∈ [0, π / 2]` satisfying `Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`. -/
theorem muetfTest_sign_quad_le {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l)
    (x : Fin (k + l) → ℝ) :
    dotProduct x
        ((Matrix.diagonal (muetfTestVec k l θ) *
          (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ *
            muetfTestMatrix V W θ) p q)) *
          Matrix.diagonal (muetfTestVec k l θ)) *ᵥ x) ≤
      (muetfLowerBound m k l / m) *
        dotProduct (muetfTestMatrix V W θ *ᵥ x) (muetfTestMatrix V W θ *ᵥ x) := by
  have hu_eq : muetfTestMatrix V W θ *ᵥ x =
      Real.cos θ • (Real.sqrt ((m : ℝ) / k) • (V *ᵥ fun i ↦ x (Fin.castAdd l i))) +
        Real.sin θ • (Real.sqrt ((m : ℝ) / l) • (W *ᵥ fun j ↦ x (Fin.natAdd k j))) := by
    ext r; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add]; simp only [muetfTestMatrix_castAdd, muetfTestMatrix_natAdd,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hu_eq]
  exact (muetfTest_sign_quad_upper_block hm hV hW hμ hθ_mem hθ x).trans
    (muetfTest_sign_quad_rem_le hm (unit_etf_card_le hm.le hV) (unit_etf_card_le hm.le hW)
      hθ_mem hθ _ _)

/-- **Ky Fan top-`m` trace optimality (`tr(U' T_θ sgn(U_θᵀ U_θ) T_θ U'ᵀ) ≤ γ_{m, k, l}`).** For
`1 < m`, mutually unbiased real unit-norm ETFs `V` and `W`, and any `θ ∈ [0, π / 2]` satisfying
`Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l`, every row-orthonormal `U' ∈ ℝ^{m × (k + l)}`
satisfies `tr(U' T_θ sgn(U_θᵀ U_θ) T_θ U'ᵀ) ≤ muetfLowerBound m k l`. -/
theorem muetfTest_sign_trace_le {m k l : ℕ} (hm : 1 < m)
    {V : Matrix (Fin m) (Fin k) ℝ} {W : Matrix (Fin m) (Fin l) ℝ}
    {A₁ a₁ A₂ a₂ c : ℝ}
    (hV : Matrix.IsETF V A₁ 1 a₁) (hW : Matrix.IsETF W A₂ 1 a₂)
    (hμ : Matrix.IsMutuallyUnbiased V W c)
    {θ : ℝ} (hθ_mem : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hθ : Real.cos (2 * θ) = muetfOptimalCosTwoTheta m k l)
    (U' : Matrix (Fin m) (Fin (k + l)) ℝ) (hU' : U' * U'ᵀ = 1) :
    (U' * (Matrix.diagonal (muetfTestVec k l θ) *
      (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ *
        muetfTestMatrix V W θ) p q)) *
      Matrix.diagonal (muetfTestVec k l θ)) * U'ᵀ).trace ≤
      muetfLowerBound m k l := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hγ_nn : 0 ≤ muetfLowerBound m k l / m :=
    div_nonneg (muetfLowerBound_pos hm (unit_etf_card_le hm.le hV)
      (unit_etf_card_le hm.le hW)).le hm_pos.le
  let A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ :=
    Matrix.diagonal (muetfTestVec k l θ) *
      (Matrix.of fun p q ↦ Real.sign (((muetfTestMatrix V W θ)ᵀ * muetfTestMatrix V W θ) p q)) *
      Matrix.diagonal (muetfTestVec k l θ)
  let U := muetfTestMatrix V W θ
  have hUU := muetfTestMatrix_mul_transpose hm.le hV hW θ
  have hU_contr : ∀ y : Fin (k + l) → ℝ, dotProduct (U *ᵥ y) (U *ᵥ y) ≤ dotProduct y y := by
    intro y; let w := Uᵀ *ᵥ (U *ᵥ y)
    have hw1 : dotProduct y w = dotProduct (U *ᵥ y) (U *ᵥ y) := by
      dsimp [w]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hw2 : dotProduct w w = dotProduct (U *ᵥ y) (U *ᵥ y) := by
      dsimp [w]; rw [dotProduct_mulVec_mulVec Uᵀ Uᵀ (U *ᵥ y) (U *ᵥ y),
        Matrix.transpose_transpose, hUU, Matrix.one_mulVec]
    have hnn : 0 ≤ dotProduct (y - w) (y - w) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [dotProduct_sub_self, hw1, hw2] at hnn; linarith
  have htr_row : ∀ r : Fin m, (U' * A * U'ᵀ) r r ≤ muetfLowerBound m k l / m := fun r ↦ by
    have hdiag : (U' * A * U'ᵀ) r r = dotProduct (U' r) (A *ᵥ (U' r)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hrow_norm : dotProduct (U' r) (U' r) = 1 := by
      simpa only [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        ↓reduceIte] using congrFun (congrFun hU' r) r
    calc (U' * A * U'ᵀ) r r = dotProduct (U' r) (A *ᵥ (U' r)) := hdiag
      _ ≤ (muetfLowerBound m k l / m) * dotProduct (U *ᵥ (U' r)) (U *ᵥ (U' r)) :=
          muetfTest_sign_quad_le hm hV hW hμ hθ_mem hθ (U' r)
      _ ≤ (muetfLowerBound m k l / m) * dotProduct (U' r) (U' r) :=
          mul_le_mul_of_nonneg_left (hU_contr (U' r)) hγ_nn
      _ = muetfLowerBound m k l / m := by rw [hrow_norm, mul_one]
  calc (U' * A * U'ᵀ).trace = ∑ r : Fin m, (U' * A * U'ᵀ) r r := rfl
    _ ≤ ∑ _r : Fin m, (muetfLowerBound m k l / m) := Finset.sum_le_sum fun r _ ↦ htr_row r
    _ = muetfLowerBound m k l := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hm_pos.ne'

end SpectralProperties

/-! ### Concrete degeneracy and Hadamard MUETF witnesses -/

section Witnesses

/-- **Sharpness / degeneracy witness at `(m, k, l) = (1, 1, 1)`.** Real unit-norm mutually unbiased
ETFs exist at `m = 1, k = 1, l = 1` (both equal to the `1 × 1` identity matrix), while the
denominator `2 * √1 - δ_{1, 1} - δ_{1, 1}` of `muetfLowerBound 1 1 1` vanishes, confirming that
the hypothesis `1 < m` is essential. -/
theorem exists_unit_muetf_one_one_one_and_denom_zero :
    ∃ (V W : Matrix (Fin 1) (Fin 1) ℝ),
      Matrix.IsETF V 1 1 0 ∧ Matrix.IsETF W 1 1 0 ∧ Matrix.IsMutuallyUnbiased V W 1 ∧
        2 * Real.sqrt 1 - etfProjectionBound 1 1 - etfProjectionBound 1 1 = 0 := by
  have h1 : Matrix.IsETF (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 := by
    refine ⟨⟨zero_lt_one, by simp⟩, ⟨zero_lt_one, le_rfl, ?_, ?_⟩⟩
    · intro j; fin_cases j; simp [EuclideanSpace.norm_sq_eq]
    · intro j k hjk; exact (hjk (Subsingleton.elim j k)).elim
  have hμ : Matrix.IsMutuallyUnbiased (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    rw [Matrix.isMutuallyUnbiased_iff_norm_conjTranspose_mul_apply]
    refine ⟨zero_le_one, fun j₁ j₂ ↦ ?_⟩
    fin_cases j₁; fin_cases j₂; simp
  exact ⟨1, 1, h1, h1, hμ, muetfLowerBound_denom_eq_zero_of_one le_rfl le_rfl⟩

/-- Exact evaluation of `muetfLowerBound 2 2 2 = (1 + √2) / 2`. -/
theorem muetfLowerBound_two_two_two_eq :
    muetfLowerBound 2 2 2 = (1 + Real.sqrt 2) / 2 := by
  simpa only [Nat.cast_ofNat] using muetfLowerBound_self (m := 2) (by omega)

/-- **Concrete nontrivial Hadamard MUETF witness at `(m, k, l) = (2, 2, 2)`.** Pairing the standard
basis of `ℝ^2` with the normalized `2 × 2` Hadamard basis yields
`(1 + √2) / 2 ≤ NormedSpace.maxRelProjConst 2 4`. -/
theorem muetfLowerBound_two_two_two_le :
    (1 + Real.sqrt 2) / 2 ≤ NormedSpace.maxRelProjConst 2 4 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / Real.sqrt 2) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
  have hV : Matrix.IsETF V 1 1 0 := by
    refine ⟨⟨zero_lt_one, by simp [V]⟩, ⟨zero_lt_one, le_rfl, ?_, ?_⟩⟩
    · intro j; fin_cases j <;> simp [V, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    · intro j k hjk; fin_cases j <;> fin_cases k <;> simp_all [V, PiLp.inner_apply,
      Fin.sum_univ_two]
  have hW : Matrix.IsETF W 1 1 0 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    refine ⟨⟨zero_lt_one, ?_⟩, ⟨zero_lt_one, le_rfl, ?_, ?_⟩⟩
    · ext i k; fin_cases i <;> fin_cases k <;>
        simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply] <;>
        dsimp <;> field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] <;>
        nlinarith [hsq2]
    · intro j; fin_cases j <;>
        simp only [W, EuclideanSpace.norm_sq_eq, Matrix.frameCol_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] <;>
        dsimp <;> field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] <;>
        nlinarith [hsq2]
    · intro j k hjk; fin_cases j <;> fin_cases k <;>
        first | exact (hjk rfl).elim | simp [W, PiLp.inner_apply, Fin.sum_univ_two]
  rw [← muetfLowerBound_two_two_two_eq]
  exact muetfLowerBound_le_maxRelProjConst (by omega) hV hW
    Matrix.isMutuallyUnbiased_one_hadamard_fin_two

end Witnesses

end Papers.arxiv_2206_01596
