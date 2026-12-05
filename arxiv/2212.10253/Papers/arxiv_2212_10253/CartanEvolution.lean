module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Material surfaces in stochastic flows: integrals of motion and intermittency",
   arXiv:2212.10253 (v1), https://arxiv.org/abs/2212.10253, DOI:
   https://doi.org/10.1103/PhysRevE.107.L023101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Lagrangian Flow Evolution, Cartan $k$-Forms, and Iwasawa Diagonal Dynamics

Formalizes Sections II and III (and the diagonal Iwasawa dynamics of Section IV) of Il'yn,
Kopyev, Sirota, and Zybin (`arXiv:2212.10253v1`).

## Main declarations

- `Papers.arxiv_2212_10253.cartanVector`:
  Lagrangian tangent vector $\mathbf{l}_i = \mathbf{Q}\mathbf{e}_i$ in $\mathbb{R}^d$.
- `Papers.arxiv_2212_10253.cartanForm`:
  Cartan $k$-form $S^{(k)}_{1\dots k} = \mathbf{l}_1 \wedge \dots \wedge \mathbf{l}_k$ in
  $\bigwedge^k(\mathbb{R}^d)$.
- `Papers.arxiv_2212_10253.cartanGram`, `Papers.arxiv_2212_10253.cartanFormNorm`:
  the $k \times k$ Gram matrix of the first $k$ Lagrangian tangent vectors and its Euclidean
  $k$-area norm $s_k = \|\mathbf{l}_1 \wedge \dots \wedge \mathbf{l}_k\|$.
- `Papers.arxiv_2212_10253.IsLagrangianFlow`,
  `Papers.arxiv_2212_10253.IsLagrangianFlow.det_eq_one_of_trace_eq_zero`:
  the linear evolution equation $\dot{\mathbf{Q}} = \mathbf{A}(t)\mathbf{Q}$,
  $\mathbf{Q}(0) = \mathbf{I}$, and Liouville's volume preservation $\det \mathbf{Q}(t) = 1$
  for incompressible flows.
- `Papers.arxiv_2212_10253.cartanFormNorm_eq_prod_iwasawaDiag`,
  `Papers.arxiv_2212_10253.iwasawaDiag_zero_eq_cartanFormNorm`,
  `Papers.arxiv_2212_10253.iwasawaDiag_succ_eq_div_cartanFormNorm`,
  `Papers.arxiv_2212_10253.prod_iwasawaDiag_zpow_eq_cartanFormNorm`,
  `Papers.arxiv_2212_10253.prod_iwasawaDiag_zpow_eq_cartanFormNorm_incompressible`:
  factorization $s_k = \prod_{i=1}^k D_i$ under the Iwasawa decomposition
  $\mathbf{Q} = \mathbf{R}\mathbf{D}\mathbf{Z}$, inverse recovery of $D_i$ from $s_k$, and
  the exact monomial conversion formula between $\prod_{i=1}^d D_i^{m_i}$ and
  $\prod_{k=1}^{d-1} s_k^{m_k - m_{k+1}} s_d^{m_d}$.
- `Papers.arxiv_2212_10253.hasDerivAt_iwasawaDiag_eq_diag_conj`,
  `Papers.arxiv_2212_10253.iwasawaDiag_eq_exp_integral`:
  evolution equation $\dot{D}_i / D_i = (\mathbf{R}^T \mathbf{A} \mathbf{R})_{ii}$ and its
  exponential integral representation $D_i(t) = \exp\bigl(\int_0^t \xi_i(s)\,ds\bigr)$.

## Source correspondence

- `PRE2022-ArXiV.tex` (`arXiv:2212.10253v1`), Sections II–V:
  - Eqs. (1)–(3) (lines 133–164): `IsLagrangianFlow`, `cartanVector`,
    `IsLagrangianFlow.hasDerivAt_cartanVector`.
  - Eqs. (4)–(5) (lines 180–194): `cartanForm`, `cartanGram`, `cartanFormNorm`,
    `cartanFormNorm_full_eq_one_of_det_eq_one`, `IsLagrangianFlow.det_eq_one_of_trace_eq_zero`.
  - Eq. (9) (lines 267–293): `cartanFormNorm_eq_prod_iwasawaDiag`,
    `iwasawaDiag_zero_eq_cartanFormNorm`, `iwasawaDiag_succ_eq_div_cartanFormNorm`.
  - Eq. (10) and line 307 (lines 298–309): `hasDerivAt_iwasawaDiag_eq_diag_conj`,
    `iwasawaDiag_eq_exp_integral`.
  - Section V, line 390 (lines 388–391): `prod_iwasawaDiag_zpow_eq_cartanFormNorm`,
    `prod_iwasawaDiag_zpow_eq_cartanFormNorm_incompressible`.
-/

@[expose] public section

namespace Papers.arxiv_2212_10253

open scoped BigOperators Matrix Matrix.Norms.Operator

/-! ### Lagrangian Tangent Frame and Cartan $k$-Forms -/

/-- The `i`-th Lagrangian tangent vector $\mathbf{l}_i = \mathbf{Q}\mathbf{e}_i$ in
$\mathbb{R}^d$ (the `i`-th column of the deformation matrix $\mathbf{Q}$). -/
noncomputable def cartanVector {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ Q j i)

lemma cartanVector_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    cartanVector Q i = WithLp.toLp 2 (fun j : Fin d ↦ Q j i) := rfl

@[simp]
lemma cartanVector_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    cartanVector Q i j = Q j i := rfl

/-- The Cartan $k$-form $S^{(k)}_{1\dots k} = \mathbf{l}_1 \wedge \dots \wedge \mathbf{l}_k$
in the $k$-th exterior power $\bigwedge^k(\mathbb{R}^d)$ for `k ≤ d`. -/
noncomputable def cartanForm {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    ⋀[ℝ]^k (EuclideanSpace ℝ (Fin d)) :=
  exteriorPower.ιMulti ℝ k (fun j : Fin k ↦ cartanVector Q (Fin.castLE hk j))

lemma cartanForm_def {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    cartanForm Q hk =
      exteriorPower.ιMulti ℝ k (fun j : Fin k ↦ cartanVector Q (Fin.castLE hk j)) := rfl

/-- The $k \times k$ Gram matrix $(\langle \mathbf{l}_i, \mathbf{l}_j \rangle)_{1 \le i,j \le k}$
of the first $k$ Lagrangian tangent vectors. -/
noncomputable def cartanGram {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.gram ℝ (fun j : Fin k ↦ cartanVector Q (Fin.castLE hk j))

lemma cartanGram_def {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    cartanGram Q hk = Matrix.gram ℝ (fun j : Fin k ↦ cartanVector Q (Fin.castLE hk j)) := rfl

@[simp]
lemma cartanGram_apply {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) (i j : Fin k) :
    cartanGram Q hk i j = ∑ r : Fin d, Q r (Fin.castLE hk j) * Q r (Fin.castLE hk i) := by
  simp [cartanGram, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- The Euclidean $k$-area norm $s_k = \|\mathbf{l}_1 \wedge \dots \wedge \mathbf{l}_k\|$,
defined via the square root of the $k \times k$ Gram determinant. -/
noncomputable def cartanFormNorm {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) : ℝ :=
  Real.sqrt (cartanGram Q hk).det

lemma cartanFormNorm_def {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    cartanFormNorm Q hk = Real.sqrt (cartanGram Q hk).det := rfl

/-- The Cartan $k$-form norm $s_k$ is always nonnegative. -/
theorem cartanFormNorm_nonneg {d k : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (hk : k ≤ d) :
    0 ≤ cartanFormNorm Q hk :=
  Real.sqrt_nonneg _

/-- At the identity deformation $\mathbf{Q} = \mathbf{I}$, every Cartan $k$-form norm equals
`1`. -/
@[simp]
theorem cartanFormNorm_one (d k : ℕ) (hk : k ≤ d) :
    cartanFormNorm (1 : Matrix (Fin d) (Fin d) ℝ) hk = 1 := by
  have h1 : Matrix.IsIwasawaDecomposition (1 : Matrix (Fin d) (Fin d) ℝ) 1 (fun _ ↦ 1) 1 :=
    Matrix.IsIwasawaDecomposition.one d
  have hdet : (cartanGram (1 : Matrix (Fin d) (Fin d) ℝ) hk).det = 1 := by
    simpa [cartanGram, cartanVector] using h1.gram_leading_det hk
  simp [cartanFormNorm, hdet]

/-- In full dimension $k = d$, the top Cartan form norm $s_d$ equals $|\det \mathbf{Q}|$. -/
theorem cartanFormNorm_full_eq_abs_det {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    cartanFormNorm Q (le_refl d) = |Q.det| := by
  have hgram : cartanGram Q (le_refl d) = Qᵀ * Q := by
    ext i j
    simp [cartanGram_apply, Matrix.mul_apply, mul_comm]
  rw [cartanFormNorm, hgram, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- For a volume-preserving deformation ($\det \mathbf{Q} = 1$), the top Cartan form norm
satisfies $s_d = 1$. -/
theorem cartanFormNorm_full_eq_one_of_det_eq_one {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.det = 1) : cartanFormNorm Q (le_refl d) = 1 := by
  rw [cartanFormNorm_full_eq_abs_det, hQ, abs_one]

/-! ### Lagrangian Flow Evolution and Liouville Volume Preservation -/

/-- A linear Lagrangian deformation flow $\mathbf{Q} : \mathbb{R} \to M_d(\mathbb{R})$ driven
by a velocity gradient tensor $\mathbf{A}(t)$, solving
$\dot{\mathbf{Q}}(t) = \mathbf{A}(t)\mathbf{Q}(t)$ with initial condition
$\mathbf{Q}(0) = \mathbf{I}$. -/
def IsLagrangianFlow {d : ℕ} (A Q : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Q 0 = 1 ∧ ∀ t : ℝ, HasDerivAt Q (A t * Q t) t

/-- Each Lagrangian tangent vector $\mathbf{l}_i(t) = \mathbf{Q}(t)\mathbf{e}_i$ solves the
linear vector equation $\dot{\mathbf{l}}_i(t) = \mathbf{A}(t)\mathbf{l}_i(t)$. -/
theorem IsLagrangianFlow.hasDerivAt_cartanVector {d : ℕ} {A Q : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hflow : IsLagrangianFlow A Q) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ cartanVector (Q s) i)
      (WithLp.toLp 2 (A t *ᵥ fun j ↦ Q t j i)) t := by
  let colLin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun M ↦ cartanVector M i
      map_add' := fun M N ↦ by ext j; rfl
      map_smul' := fun c M ↦ by ext j; rfl }
  have hcomp : colLin (A t * Q t) = WithLp.toLp 2 (A t *ᵥ fun j ↦ Q t j i) := by
    ext j
    simp [colLin, cartanVector, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hd : HasDerivAt (fun s ↦ colLin.toContinuousLinearMap (Q s))
      (colLin.toContinuousLinearMap (A t * Q t)) t :=
    (ContinuousLinearMap.hasFDerivAt colLin.toContinuousLinearMap).comp_hasDerivAt t (hflow.2 t)
  simpa [colLin, hcomp] using hd

/-- Liouville's theorem for incompressible Lagrangian flows: if $\mathbf{A}(t)$ is continuous
and traceless ($\mathrm{tr}\,\mathbf{A}(t) = 0$) for all $t$, then $\det \mathbf{Q}(t) = 1$
for all $t \in \mathbb{R}$. -/
theorem IsLagrangianFlow.det_eq_one_of_trace_eq_zero {d : ℕ} {A Q : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hflow : IsLagrangianFlow A Q) (hA_cont : Continuous A)
    (htrace : ∀ t : ℝ, (A t).trace = 0) (t : ℝ) :
    (Q t).det = 1 := by
  have hwithin : ∀ s ∈ (Set.univ : Set ℝ), HasDerivWithinAt Q (A s * Q s) Set.univ s :=
    fun s _ ↦ HasDerivAt.hasDerivWithinAt (f := Q) (hflow.2 s)
  have hdet := Matrix.det_eq_exp_integral_trace_mul Set.ordConnected_univ hA_cont.continuousOn
    hwithin (Set.mem_univ 0) (Set.mem_univ t)
  simp only [htrace, intervalIntegral.integral_zero, Real.exp_zero, one_mul, hflow.1,
    Matrix.det_one] at hdet
  exact hdet

/-! ### Iwasawa Decomposition, Cartan Norm Factorization, and Monomial Identities -/

/-- Under the Iwasawa decomposition $\mathbf{Q} = \mathbf{R}\mathbf{D}\mathbf{Z}$, the Cartan
$k$-form norm $s_k$ factors as the product of the first $k$ positive diagonal entries
$D_1 \cdots D_k$. -/
theorem cartanFormNorm_eq_prod_iwasawaDiag {d k : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hk : k ≤ d) :
    cartanFormNorm Q hk = ∏ i : Fin k, D (Fin.castLE hk i) := by
  rw [cartanFormNorm]
  have hgram : (cartanGram Q hk).det = (∏ i : Fin k, D (Fin.castLE hk i)) ^ 2 := by
    rw [← Finset.prod_pow]
    simpa [cartanGram, cartanVector] using hIwa.gram_leading_det hk
  rw [hgram, Real.sqrt_sq]
  exact Finset.prod_nonneg fun i _ ↦ (hIwa.diag_pos _).le

/-- Every Cartan $k$-form norm $s_k$ ($k \le d$) is strictly positive when $\mathbf{Q}$ admits
an Iwasawa decomposition. -/
theorem cartanFormNorm_pos_of_isIwasawa {d k : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hk : k ≤ d) :
    0 < cartanFormNorm Q hk := by
  rw [cartanFormNorm_eq_prod_iwasawaDiag hIwa hk]
  exact Finset.prod_pos fun i _ ↦ hIwa.diag_pos _

/-- In the incompressible case $\det \mathbf{Q} = 1$, the top Cartan norm $s_d = \prod_{i=1}^d D_i$
equals `1`. -/
theorem prod_iwasawaDiag_eq_one_of_incompressible {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hQ : Q.det = 1) :
    ∏ i : Fin d, D i = 1 :=
  hIwa.prod_diag_eq_one_of_det_eq_one hQ

/-- The first Iwasawa diagonal entry $D_1$ coincides with the line-element norm $s_1$. -/
theorem iwasawaDiag_zero_eq_cartanFormNorm {d : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hd : 1 ≤ d) :
    D ⟨0, hd⟩ = cartanFormNorm Q hd := by
  rw [cartanFormNorm_eq_prod_iwasawaDiag hIwa hd, Fin.prod_univ_one]
  rfl

/-- Each subsequent Iwasawa diagonal entry $D_{k+1}$ is recovered as the ratio
$s_{k+1} / s_k$ of consecutive Cartan form norms. -/
theorem iwasawaDiag_succ_eq_div_cartanFormNorm {d k : ℕ} {Q R : Matrix (Fin d) (Fin d) ℝ}
    {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hk : k + 2 ≤ d) :
    D ⟨k + 1, hk⟩ =
      cartanFormNorm Q hk / cartanFormNorm Q (Nat.le_of_succ_le hk) := by
  have hk1 : k + 1 ≤ d := Nat.le_of_succ_le hk
  rw [cartanFormNorm_eq_prod_iwasawaDiag hIwa hk, cartanFormNorm_eq_prod_iwasawaDiag hIwa hk1]
  have hsplit : ∏ i : Fin (k + 2), D (Fin.castLE hk i) =
      (∏ i : Fin (k + 1), D (Fin.castLE hk1 i)) * D ⟨k + 1, hk⟩ := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hsplit, mul_div_cancel_left₀]
  exact (Finset.prod_pos fun i _ ↦ hIwa.diag_pos _).ne'

/-- Exact integer-exponent conversion between Iwasawa diagonal monomials and Cartan form norms:
$$\prod_{i=1}^d D_i^{m_i} = \left(\prod_{k=1}^{d-1} s_k^{m_k - m_{k+1}}\right) s_d^{m_d}.$$ -/
theorem prod_iwasawaDiag_zpow_eq_cartanFormNorm {d : ℕ} [NeZero d]
    {Q R : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (m : Fin d → ℤ) :
    (∏ i : Fin d, D i ^ (m i)) =
      (∏ k : Fin (d - 1),
        cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^
          (m ⟨k.val, by omega⟩ - m ⟨k.val + 1, by omega⟩)) *
      cartanFormNorm Q (le_refl d) ^ (m ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩) := by
  have hd_pos : 0 < d := NeZero.pos d
  have h_aux : ∀ r : ℕ, (hr : r < d) →
      (∏ k : Fin r,
        cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^
          (m ⟨k.val, by omega⟩ - m ⟨k.val + 1, by omega⟩)) *
      cartanFormNorm Q (by omega : r + 1 ≤ d) ^ (m ⟨r, hr⟩) =
      ∏ i : Fin (r + 1),
        D (Fin.castLE (by omega : r + 1 ≤ d) i) ^ (m (Fin.castLE (by omega) i)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp [cartanFormNorm_eq_prod_iwasawaDiag hIwa (by omega : 1 ≤ d)]
      rfl
    | succ r ih =>
      intro hr
      rw [Fin.prod_univ_castSucc (n := r), mul_assoc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have hterm :
          cartanFormNorm Q (by omega : r + 1 ≤ d) ^
            (m ⟨r, by omega⟩ - m ⟨r + 1, hr⟩) *
          cartanFormNorm Q (by omega : r + 2 ≤ d) ^ (m ⟨r + 1, hr⟩) =
          cartanFormNorm Q (by omega : r + 1 ≤ d) ^ (m ⟨r, by omega⟩) *
            D ⟨r + 1, hr⟩ ^ (m ⟨r + 1, hr⟩) := by
        have hs1 : cartanFormNorm Q (by omega : r + 2 ≤ d) =
            cartanFormNorm Q (by omega : r + 1 ≤ d) * D ⟨r + 1, hr⟩ := by
          rw [cartanFormNorm_eq_prod_iwasawaDiag hIwa (by omega : r + 2 ≤ d),
            cartanFormNorm_eq_prod_iwasawaDiag hIwa (by omega : r + 1 ≤ d),
            Fin.prod_univ_castSucc]
          rfl
        have hpos1 : 0 < cartanFormNorm Q (by omega : r + 1 ≤ d) :=
          cartanFormNorm_pos_of_isIwasawa hIwa (by omega)
        rw [hs1, mul_zpow, zpow_sub₀ hpos1.ne', div_mul_eq_mul_div, mul_div_assoc,
          mul_div_cancel_left₀ _ (zpow_ne_zero _ hpos1.ne')]
      rw [hterm, ← mul_assoc, ih (by omega), Fin.prod_univ_castSucc (n := r + 1)]
      rfl
  have hfinal := h_aux (d - 1) (Nat.sub_lt hd_pos zero_lt_one)
  have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have hnorm_top : cartanFormNorm Q (by omega : d - 1 + 1 ≤ d) = cartanFormNorm Q (le_refl d) := by
    rw [cartanFormNorm_eq_prod_iwasawaDiag hIwa (by omega : d - 1 + 1 ≤ d),
      cartanFormNorm_eq_prod_iwasawaDiag hIwa (le_refl d)]
    refine Fintype.prod_equiv (finCongr hd_eq) _ _ fun i ↦ ?_
    rfl
  have hrew : (∏ i : Fin (d - 1 + 1),
      D (Fin.castLE (by omega : d - 1 + 1 ≤ d) i) ^ (m (Fin.castLE (by omega) i))) =
      ∏ i : Fin d, D i ^ (m i) := by
    refine Fintype.prod_equiv (finCongr hd_eq) _ _ fun i ↦ ?_
    rfl
  rw [hnorm_top, hrew] at hfinal
  exact hfinal.symm

/-- For an incompressible deformation ($\det \mathbf{Q} = 1$), the top Cartan factor drops out
($s_d = 1$) and the monomial identity reduces to
$$\prod_{i=1}^d D_i^{m_i} = \prod_{k=1}^{d-1} s_k^{m_k - m_{k+1}}.$$ -/
theorem prod_iwasawaDiag_zpow_eq_cartanFormNorm_incompressible {d : ℕ} [NeZero d]
    {Q R : Matrix (Fin d) (Fin d) ℝ} {D : Fin d → ℝ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R D Z) (hQ : Q.det = 1) (m : Fin d → ℤ) :
    (∏ i : Fin d, D i ^ (m i)) =
      ∏ k : Fin (d - 1),
        cartanFormNorm Q (by omega : k.val + 1 ≤ d) ^
          (m ⟨k.val, by omega⟩ - m ⟨k.val + 1, by omega⟩) := by
  rw [prod_iwasawaDiag_zpow_eq_cartanFormNorm hIwa m,
    cartanFormNorm_full_eq_one_of_det_eq_one hQ, one_zpow, mul_one]

/-! ### Iwasawa Diagonal ODE and Exponential Integral Solution -/

/-- Along a differentiable Iwasawa trajectory
$\mathbf{Q}(t) = \mathbf{R}(t)\mathbf{D}(t)\mathbf{Z}(t)$ solving
$\dot{\mathbf{Q}}(t) = \mathbf{A}(t)\mathbf{Q}(t)$, each diagonal factor $D_i(t)$ satisfies
$\dot{D}_i(t) = \xi_i(t) D_i(t)$ where
$\xi_i(t) = (\mathbf{R}(t)^T \mathbf{A}(t) \mathbf{R}(t))_{ii}$. -/
theorem hasDerivAt_iwasawaDiag_eq_diag_conj {d : ℕ}
    {Q R : ℝ → Matrix (Fin d) (Fin d) ℝ} {D : ℝ → Fin d → ℝ}
    {Z : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {R' Z' : Matrix (Fin d) (Fin d) ℝ} {D' : Fin d → ℝ} {t : ℝ}
    (hIwa : ∀ s : ℝ, Matrix.IsIwasawaDecomposition (Q s) (R s) (D s) (Z s))
    (hQ : HasDerivAt Q (A t * Q t) t)
    (hR : HasDerivAt R R' t)
    (hD : ∀ i : Fin d, HasDerivAt (fun s ↦ D s i) (D' i) t)
    (hZ : HasDerivAt Z Z' t)
    (hZ'_upper : Z'.IsUpperTriangular)
    (hZ'_diag : ∀ i : Fin d, Z' i i = 0) (i : Fin d) :
    HasDerivAt (fun s ↦ D s i) (((R t)ᵀ * A t * R t) i i * D t i) t := by
  have heq := Matrix.IsIwasawaDecomposition.hasDerivAt_diag hIwa hQ hR hD hZ hZ'_upper hZ'_diag i
  simpa [heq] using hD i

/-- Integrating $\dot{D}_i(s) = \xi_i(s) D_i(s)$ from $D_i(0) = 1$ yields the exponential
representation $D_i(t) = \exp\bigl(\int_0^t \xi_i(s)\,ds\bigr)$. -/
theorem iwasawaDiag_eq_exp_integral {d : ℕ}
    {R : ℝ → Matrix (Fin d) (Fin d) ℝ} {D : ℝ → Fin d → ℝ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    (hD0 : D 0 i = 1)
    (hξ_cont : Continuous (fun s ↦ ((R s)ᵀ * A s * R s) i i))
    (hD_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ D s i) (((R t)ᵀ * A t * R t) i i * D t i) t)
    (t : ℝ) :
    D t i = Real.exp (∫ s in (0 : ℝ)..t, ((R s)ᵀ * A s * R s) i i) := by
  have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_univ
    hξ_cont.continuousOn (fun u _ ↦ by
      rw [smul_eq_mul]
      exact (hD_deriv u).hasDerivWithinAt)
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa [smul_eq_mul, hD0] using h

end Papers.arxiv_2212_10253
