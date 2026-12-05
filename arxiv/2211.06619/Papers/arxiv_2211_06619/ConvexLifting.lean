module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Optimization.Conic.HermitianSpectralProjection

/-!
# Convex Programming and Semidefinite Lifting for Subspace Convolutional Phase Retrieval

Formalization of Section 3.5 (Convex programming) of Chang, Yang, and Marchesini, *Fast Iterative
Algorithms for Blind Phase Retrieval: A survey* (`arXiv:2211.06619v1`), covering:

1. **Subspace convolutional PR lifting**: Fourier-transformed subspace matrices `dftSubspaceMatrix`,
   row vectors `bRow`, rank-one Hermitian operators `rankOneMeas`, and exact lifted identities
   `convPR_lift_eq` and `convPR_template_eq_lift`.
2. **Hyperbolic constraint set and convex SDP relaxation**: `hyperbolicSet`,
   `hyperbolicSetOneSided`, `convex_hyperbolicSet`, `hyperbolicSetOneSided_eq_of_pos`,
   `not_convex_hyperbolicSetOneSided_zero`, `not_convex_hyperbolicSetOneSided_of_exists_eq_zero`,
   `sdpFeasibleSet`, `sdpSplitFeasibleSet`, `sdpSplitFeasibleSet_iff_sdpFeasibleSet`,
   `convex_sdpFeasibleSet`, `rankOne_mem_sdpFeasibleSet`, and `sdpObj_nonneg`.
3. **ADMM augmented Lagrangian and linear $H$- / $M$-subproblems**: `sdpAugLag`,
   `sdpAugLag_H_eq`, `sdpAugLag_HPrime_eq`, `sdpSystemOp`, `sdpSystemEquiv`, `sdpVecMatrix`
   (`sdpVecMatrix_posDef`, `sdpVecMatrix_mulVec_eq_sdpSystemOp`,
   `sdpVecMatrix_inv_mulVec_eq_sdpHSubproblemSol`), exact quadratic-excess optimality and
   uniqueness for the repaired $H$- and $M$-subproblem minimizers (`sdpHSubproblemObj_sub_eq`,
   `isMinOn_sdpHSubproblemSol`, `eq_sdpHSubproblemSol_of_isMinOn`, `isMinOn_sdpMSubproblemSol`,
   `eq_sdpMSubproblemSol_of_isMinOn`), and `erratum_sdp_H_subproblem_sign_counterexample` refuting
   the literal sign in the paper's $H$-subproblem formula under all standing hypotheses
   ($\beta_1, \beta_2 > 0$).
4. **PSD-projection $H'$- and $M'$-subproblems, separable $(v_1, v_2)$-subproblem, and dual
   Hermitianity**: completion-of-the-square reduction, global optimality and uniqueness via
   `Matrix.HermFrobenius.posPart` and unitary eigendecomposition (`isMinOn_sdpHPrimeSubproblem`,
   `sdpHPrimeSubproblemSol_eq_unitary_mul_diagonal`, `isMinOn_sdpMPrimeSubproblem`,
   `sdpMPrimeSubproblemSol_eq_unitary_mul_diagonal`,
   `erratum_sdp_MPrime_subproblem_counterexample`), coordinatewise separability of the
   $(v_1, v_2)$-subproblem (`sdpVSubproblem_separable`), inductive Hermitian preservation of ADMM
   dual updates (`isHermitian_admmDualSeq`), and concrete intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2211_06619.dftSubspaceMatrix`, `Papers.arxiv_2211_06619.bRow`,
  `Papers.arxiv_2211_06619.rankOneMeas`, `Papers.arxiv_2211_06619.convPR_lift_eq`,
  `Papers.arxiv_2211_06619.convPR_template_eq_lift`.
- `Papers.arxiv_2211_06619.hyperbolicSet`, `Papers.arxiv_2211_06619.hyperbolicSetOneSided`,
  `Papers.arxiv_2211_06619.convex_hyperbolicSet`,
  `Papers.arxiv_2211_06619.hyperbolicSetOneSided_eq_of_pos`,
  `Papers.arxiv_2211_06619.not_convex_hyperbolicSetOneSided_zero`,
  `Papers.arxiv_2211_06619.not_convex_hyperbolicSetOneSided_of_exists_eq_zero`,
  `Papers.arxiv_2211_06619.sdpFeasibleSet`, `Papers.arxiv_2211_06619.sdpSplitFeasibleSet`,
  `Papers.arxiv_2211_06619.sdpSplitFeasibleSet_iff_sdpFeasibleSet`,
  `Papers.arxiv_2211_06619.convex_sdpFeasibleSet`,
  `Papers.arxiv_2211_06619.rankOne_mem_sdpFeasibleSet`, `Papers.arxiv_2211_06619.sdpObj`,
  `Papers.arxiv_2211_06619.sdpObj_nonneg`.
- `Papers.arxiv_2211_06619.sdpAugLag`, `Papers.arxiv_2211_06619.sdpAugLag_H_eq`,
  `Papers.arxiv_2211_06619.sdpAugLag_HPrime_eq`, `Papers.arxiv_2211_06619.hermOne`,
  `Papers.arxiv_2211_06619.sdpSystemOp`, `Papers.arxiv_2211_06619.sdpSystemOp_selfAdjoint`,
  `Papers.arxiv_2211_06619.sdpSystemOp_posDef`, `Papers.arxiv_2211_06619.sdpSystemEquiv`,
  `Papers.arxiv_2211_06619.matVec`, `Papers.arxiv_2211_06619.sdpVecMatrix`,
  `Papers.arxiv_2211_06619.sdpVecMatrix_posDef`,
  `Papers.arxiv_2211_06619.sdpVecMatrix_mulVec_eq_sdpSystemOp`,
  `Papers.arxiv_2211_06619.sdpVecMatrix_inv_mulVec_eq_sdpHSubproblemSol`.
- `Papers.arxiv_2211_06619.sdpHSubproblemObj`, `Papers.arxiv_2211_06619.sdpHSubproblemRHS`,
  `Papers.arxiv_2211_06619.sdpHSubproblemSol`,
  `Papers.arxiv_2211_06619.sdpHSubproblemObj_sub_eq`,
  `Papers.arxiv_2211_06619.isMinOn_sdpHSubproblemSol`,
  `Papers.arxiv_2211_06619.eq_sdpHSubproblemSol_of_isMinOn`,
  `Papers.arxiv_2211_06619.sdpHSubproblemRHSPaper`,
  `Papers.arxiv_2211_06619.sdpHSubproblemSolPaper`,
  `Papers.arxiv_2211_06619.erratum_sdp_H_subproblem_sign_counterexample`,
  `Papers.arxiv_2211_06619.sdpMSubproblemObj`, `Papers.arxiv_2211_06619.sdpMSubproblemRHS`,
  `Papers.arxiv_2211_06619.sdpMSubproblemSol`,
  `Papers.arxiv_2211_06619.isMinOn_sdpMSubproblemSol`,
  `Papers.arxiv_2211_06619.eq_sdpMSubproblemSol_of_isMinOn`.
- `Papers.arxiv_2211_06619.augLag_HPrime_term_eq`,
  `Papers.arxiv_2211_06619.isMinOn_sdpHPrimeSubproblem`,
  `Papers.arxiv_2211_06619.sdpHPrimeSubproblemSol_eq_unitary_mul_diagonal`,
  `Papers.arxiv_2211_06619.isMinOn_sdpMPrimeSubproblem`,
  `Papers.arxiv_2211_06619.sdpMPrimeSubproblemSol_eq_unitary_mul_diagonal`,
  `Papers.arxiv_2211_06619.erratum_sdp_MPrime_subproblem_counterexample`,
  `Papers.arxiv_2211_06619.sdpVSubproblemTerm`,
  `Papers.arxiv_2211_06619.sdpVSubproblem_separable`,
  `Papers.arxiv_2211_06619.admmDualUpdate`, `Papers.arxiv_2211_06619.isHermitian_admmDualSeq`,
  `Papers.arxiv_2211_06619.subspaceConvPRWitness_lift_and_feasible`,
  `Papers.arxiv_2211_06619.pauliY_sdpHPrimeSubproblem_witness`.

## Source correspondence

`main_arxiv.tex` (arXiv:2211.06619v1), Section 3.5:
- `\label{eq:convex_template}`, `\label{eq:liftMatrix}`: `dftSubspaceMatrix`, `bRow`, `rankOneMeas`,
  `convPR_lift_eq`, `convPR_template_eq_lift`, `convPR_template_factor_discrepancy`.
- `\label{model:convex}` and $\mathscr{C}$: `hyperbolicSet`, `hyperbolicSetOneSided`,
  `convex_hyperbolicSet`, `hyperbolicSetOneSided_eq_of_pos`,
  `not_convex_hyperbolicSetOneSided_zero`, `not_convex_hyperbolicSetOneSided_of_exists_eq_zero`,
  `sdpFeasibleSet`, `sdpSplitFeasibleSet`, `sdpSplitFeasibleSet_iff_sdpFeasibleSet`,
  `convex_sdpFeasibleSet`, `rankOne_mem_sdpFeasibleSet`, `sdpObj`, `sdpObj_nonneg`.
- Augmented Lagrangian and $H$- / $M$-subproblems: `sdpAugLag`, `sdpAugLag_H_eq`,
  `sdpAugLag_HPrime_eq`, `sdpSystemOp`, `sdpSystemEquiv`, `sdpVecMatrix`, `sdpVecMatrix_posDef`,
  `sdpVecMatrix_mulVec_eq_sdpSystemOp`, `sdpVecMatrix_inv_mulVec_eq_sdpHSubproblemSol`,
  `sdpHSubproblemObj`, `sdpHSubproblemSol`, `isMinOn_sdpHSubproblemSol`,
  `eq_sdpHSubproblemSol_of_isMinOn`, `erratum_sdp_H_subproblem_sign_counterexample`,
  `sdpMSubproblemObj`, `sdpMSubproblemSol`, `isMinOn_sdpMSubproblemSol`,
  `eq_sdpMSubproblemSol_of_isMinOn`.
- `\label{sub:H}`, $(v_1, v_2)$-separability, and dual updates:
  `augLag_HPrime_term_eq`, `isMinOn_sdpHPrimeSubproblem`,
  `sdpHPrimeSubproblemSol_eq_unitary_mul_diagonal`, `isMinOn_sdpMPrimeSubproblem`,
  `sdpMPrimeSubproblemSol_eq_unitary_mul_diagonal`,
  `erratum_sdp_MPrime_subproblem_counterexample`, `sdpVSubproblemTerm`,
  `sdpVSubproblem_separable`, `admmDualUpdate`, `isHermitian_admmDualSeq`.

## Formalization Notes

Four discrepancies in Section 3.5 of `main_arxiv.tex`:
1. **`eq:convex_template` factor**: writes $n^{-1/2}$ instead of $n^{-1}$
   (`convPR_template_factor_discrepancy`).
2. **Hyperbolic set $\mathscr{C}$**: omits $v_2(l) \ge 0$, redundant when $\bar f(l) > 0$
   (`hyperbolicSetOneSided_eq_of_pos`) but non-convex whenever $\bar f(l_0) = 0$
   (`not_convex_hyperbolicSetOneSided_zero`, `not_convex_hyperbolicSetOneSided_of_exists_eq_zero`).
3. **$H$- / $M$-subproblem sign**: writes $+\beta_2(\bm H' - \Lambda_3) - I$ instead of
   $+\beta_2(\bm H' + \Lambda_3) - I$; refuted for $\beta_1 = \beta_2 = 1 > 0$ in
   `erratum_sdp_H_subproblem_sign_counterexample` and repaired in `isMinOn_sdpHSubproblemSol` and
   `isMinOn_sdpMSubproblemSol`.
4. **`sub:M` multiplier index**: writes $\bm M - \Lambda_3$ instead of $\bm M - \Lambda_4$;
   refuted in `erratum_sdp_MPrime_subproblem_counterexample` and repaired in
   `isMinOn_sdpMPrimeSubproblem`.
-/

public section

namespace Papers.arxiv_2211_06619

open scoped BigOperators ComplexConjugate ComplexOrder Matrix ZMod

/-! ### Subspace Convolutional PR Lifting -/

section SubspaceDefs
variable {n : ℕ} [NeZero n] {k : Type*}

/-- Fourier-transformed subspace matrix $\hat{\mathbf B} := \sqrt{n}\,\mathcal F \mathbf B$
obtained by applying $\sqrt{n}$ times `ZMod.unitaryDFT n` columnwise to `B`. -/
noncomputable def dftSubspaceMatrix (B : Matrix (ZMod n) k ℂ) : Matrix (ZMod n) k ℂ :=
  fun l j ↦ (Real.sqrt n : ℂ) * ZMod.unitaryDFT n (WithLp.toLp 2 (fun t ↦ B t j)) l

lemma dftSubspaceMatrix_def (B : Matrix (ZMod n) k ℂ) :
    dftSubspaceMatrix B =
      fun l j ↦ (Real.sqrt n : ℂ) * ZMod.unitaryDFT n (WithLp.toLp 2 (fun t ↦ B t j)) l := by rfl

@[simp, grind =] lemma dftSubspaceMatrix_apply (B : Matrix (ZMod n) k ℂ) (l : ZMod n) (j : k) :
    dftSubspaceMatrix B l j =
      (Real.sqrt n : ℂ) * ZMod.unitaryDFT n (WithLp.toLp 2 (fun t ↦ B t j)) l := by rfl

/-- Each entry `(l, j)` of `dftSubspaceMatrix B` equals the unnormalized cyclic DFT of column `j`
of `B` at frequency `l`. -/
theorem dftSubspaceMatrix_eq_dft (B : Matrix (ZMod n) k ℂ) (l : ZMod n) (j : k) :
    dftSubspaceMatrix B l j = 𝓕 (fun t ↦ B t j) l := by
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [dftSubspaceMatrix_apply, ZMod.unitaryDFT_apply, WithLp.ofLp_toLp,
    mul_inv_cancel_left₀ hsqrt]

/-- Row vector $\mathbf b_l \in \mathbb C^k$ whose conjugate transpose $\mathbf b_l^*$ is row `l` of
`dftSubspaceMatrix B`. -/
noncomputable def bRow (B : Matrix (ZMod n) k ℂ) (l : ZMod n) : EuclideanSpace ℂ k :=
  WithLp.toLp 2 fun j ↦ star (dftSubspaceMatrix B l j)

lemma bRow_def (B : Matrix (ZMod n) k ℂ) (l : ZMod n) :
    bRow B l = WithLp.toLp 2 fun j ↦ star (dftSubspaceMatrix B l j) := by rfl

@[simp, grind =] lemma bRow_apply (B : Matrix (ZMod n) k ℂ) (l : ZMod n) (j : k) :
    (bRow B l).ofLp j = star (dftSubspaceMatrix B l j) := by rfl

/-- Rank-one Hermitian measurement operator $\mathbf v \mathbf v^* \in \mathbb H^k$. -/
def rankOneMeas (v : EuclideanSpace ℂ k) : Matrix.HermFrobenius k :=
  Matrix.HermFrobenius.outerSelf v

lemma rankOneMeas_def (v : EuclideanSpace ℂ k) :
    rankOneMeas v = Matrix.HermFrobenius.outerSelf v := by rfl

end SubspaceDefs

section SubspaceLifting
variable {n : ℕ} [NeZero n] {k k₁ k₂ : Type*} [Fintype k] [Fintype k₁] [Fintype k₂]

/-- Multiplying `dftSubspaceMatrix B` by `h` computes the unnormalized cyclic DFT of `B *ᵥ h`. -/
theorem dftSubspaceMatrix_mulVec_eq_dft (B : Matrix (ZMod n) k ℂ) (h : k → ℂ) (l : ZMod n) :
    (dftSubspaceMatrix B *ᵥ h) l = 𝓕 (B *ᵥ h) l := by
  rw [Matrix.mulVec, dotProduct, ZMod.dft_apply]
  have hcol : ∀ j : k, dftSubspaceMatrix B l j * h j =
      ∑ t : ZMod n, ZMod.stdAddChar (-(t * l)) * (B t j * h j) := fun j ↦ by
    rw [dftSubspaceMatrix_eq_dft, ZMod.dft_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [smul_eq_mul]; ring
  simp_rw [hcol]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ by simp only [Matrix.mulVec, dotProduct, smul_eq_mul,
    Finset.mul_sum]

/-- Pairing `star (bRow B l).ofLp` with `h` recovers row `l` of `dftSubspaceMatrix B *ᵥ h`. -/
theorem star_bRow_dotProduct (B : Matrix (ZMod n) k ℂ) (l : ZMod n) (h : k → ℂ) :
    star (bRow B l).ofLp ⬝ᵥ h = (dftSubspaceMatrix B *ᵥ h) l := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, bRow_apply, star_star]

/-- Every rank-one measurement matrix `rankOneMeas v` lies in `ProperCone.hermPsdCone k`. -/
theorem rankOneMeas_mem_hermPsdCone (v : EuclideanSpace ℂ k) :
    rankOneMeas v ∈ ProperCone.hermPsdCone k :=
  Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v

/-- Real Frobenius inner product of two rank-one Hermitian outer products equals the squared modulus
of the complex pairing `star v.ofLp ⬝ᵥ h.ofLp`. -/
theorem inner_rankOneMeas_outerSelf (v h : EuclideanSpace ℂ k) :
    inner ℝ (rankOneMeas v) (Matrix.HermFrobenius.outerSelf h) =
      ‖star v.ofLp ⬝ᵥ h.ofLp‖ ^ 2 := by
  rw [rankOneMeas_def, Matrix.HermFrobenius.inner_outerSelf_eq,
    Matrix.HermFrobenius.toMatrix_outerSelf]
  have hquad : star h.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp (star v.ofLp) *ᵥ h.ofLp) =
      star (star v.ofLp ⬝ᵥ h.ofLp) * (star v.ofLp ⬝ᵥ h.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
      star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Frequency-`l` lifted linear measurement `inner ℝ (rankOneMeas (bRow B l)) (outerSelf h)` equals
`‖(dftSubspaceMatrix B *ᵥ h.ofLp) l‖ ^ 2`. -/
theorem inner_rankOneMeas_bRow_outerSelf (B : Matrix (ZMod n) k ℂ) (l : ZMod n)
    (h : EuclideanSpace ℂ k) :
    inner ℝ (rankOneMeas (bRow B l)) (Matrix.HermFrobenius.outerSelf h) =
      ‖(dftSubspaceMatrix B *ᵥ h.ofLp) l‖ ^ 2 := by
  rw [inner_rankOneMeas_outerSelf, star_bRow_dotProduct]

/-- **Subspace convolutional PR lifting identity (`eq:liftMatrix`)**: for `κ = B *ᵥ h` and
`u = C *ᵥ m`, the squared unitary DFT magnitude of the cyclic convolution `κ * u` at frequency `l`
equals `(1 / n) * ⟨b_l b_l^*, h h^*⟩ * ⟨c_l c_l^*, m m^*⟩`. -/
theorem convPR_lift_eq (B : Matrix (ZMod n) k₁ ℂ) (C : Matrix (ZMod n) k₂ ℂ)
    (h : EuclideanSpace ℂ k₁) (m : EuclideanSpace ℂ k₂) (l : ZMod n) :
    ‖ZMod.unitaryDFT n (WithLp.toLp 2 (ZMod.cyclicConv (B *ᵥ h.ofLp) (C *ᵥ m.ofLp))) l‖ ^ 2 =
      (1 / (n : ℝ)) *
        (inner ℝ (rankOneMeas (bRow B l)) (Matrix.HermFrobenius.outerSelf h) *
          inner ℝ (rankOneMeas (bRow C l)) (Matrix.HermFrobenius.outerSelf m)) := by
  rw [ZMod.unitaryDFT_apply, WithLp.ofLp_toLp, ZMod.dft_cyclicConv_apply,
    ← dftSubspaceMatrix_mulVec_eq_dft, ← dftSubspaceMatrix_mulVec_eq_dft,
    inner_rankOneMeas_bRow_outerSelf, inner_rankOneMeas_bRow_outerSelf,
    norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg n), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]

/-- **Repaired subspace convolutional PR template (`eq:convex_template`)**: the squared unitary DFT
magnitude of `cyclicConv (B *ᵥ h) (C *ᵥ m)` at frequency `l` equals
`(1 / n) * ‖(Bhat *ᵥ h) l * (Chat *ᵥ m) l‖ ^ 2` (with factor `1 / n`, matching `eq:liftMatrix`). -/
theorem convPR_template_eq_lift (B : Matrix (ZMod n) k₁ ℂ) (C : Matrix (ZMod n) k₂ ℂ)
    (h : EuclideanSpace ℂ k₁) (m : EuclideanSpace ℂ k₂) (l : ZMod n) :
    ‖ZMod.unitaryDFT n (WithLp.toLp 2 (ZMod.cyclicConv (B *ᵥ h.ofLp) (C *ᵥ m.ofLp))) l‖ ^ 2 =
      (1 / (n : ℝ)) *
        ‖(dftSubspaceMatrix B *ᵥ h.ofLp) l * (dftSubspaceMatrix C *ᵥ m.ofLp) l‖ ^ 2 := by
  rw [convPR_lift_eq, inner_rankOneMeas_bRow_outerSelf, inner_rankOneMeas_bRow_outerSelf,
    norm_mul, mul_pow]

/-- **Normalization discrepancy in `eq:convex_template`**: for every `n ≥ 2`, the factor
`1 / Real.sqrt n` printed in `eq:convex_template` strictly exceeds the true factor `1 / n` appearing
in `eq:liftMatrix`. -/
theorem convPR_template_factor_discrepancy {N : ℕ} (hN : 2 ≤ N) :
    (1 / (N : ℝ)) < 1 / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlt : Real.sqrt N < N := by
    have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    nlinarith [Real.sq_sqrt hNpos.le]
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hNpos) hlt

end SubspaceLifting

/-! ### Hyperbolic Constraint Set and Convex SDP Relaxation (`model:convex`) -/

section HyperbolicSets
variable {ι : Type*}

/-- Repaired hyperbolic constraint set
$\mathscr C_+(\bar f) := \{(v_1, v_2) : \forall l,\, v_1(l) \ge 0,\ v_2(l) \ge 0,\ v_1(l) v_2(l) \ge
\bar f(l)\}$. -/
def hyperbolicSet (fBar : ι → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ l, 0 ≤ p.1 l ∧ 0 ≤ p.2 l ∧ fBar l ≤ p.1 l * p.2 l}

lemma hyperbolicSet_def (fBar : ι → ℝ) :
    hyperbolicSet fBar = {p | ∀ l, 0 ≤ p.1 l ∧ 0 ≤ p.2 l ∧ fBar l ≤ p.1 l * p.2 l} := by rfl

@[simp, grind =] lemma mem_hyperbolicSet_iff {fBar : ι → ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ hyperbolicSet fBar ↔ ∀ l, 0 ≤ p.1 l ∧ 0 ≤ p.2 l ∧ fBar l ≤ p.1 l * p.2 l := by rfl

/-- Paper's literal one-sided hyperbolic constraint set
$\mathscr C(\bar f) := \{(v_1, v_2) : \forall l,\, v_1(l) \ge 0,\ v_1(l) v_2(l) \ge \bar f(l)\}$. -/
def hyperbolicSetOneSided (fBar : ι → ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | ∀ l, 0 ≤ p.1 l ∧ fBar l ≤ p.1 l * p.2 l}

lemma hyperbolicSetOneSided_def (fBar : ι → ℝ) :
    hyperbolicSetOneSided fBar = {p | ∀ l, 0 ≤ p.1 l ∧ fBar l ≤ p.1 l * p.2 l} := by rfl

@[simp, grind =] lemma mem_hyperbolicSetOneSided_iff {fBar : ι → ℝ} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ hyperbolicSetOneSided fBar ↔ ∀ l, 0 ≤ p.1 l ∧ fBar l ≤ p.1 l * p.2 l := by rfl

/-- **Convexity of the hyperbolic constraint set**: whenever `∀ l, 0 ≤ fBar l`,
`hyperbolicSet fBar` is convex in `(ι → ℝ) × (ι → ℝ)`. -/
theorem convex_hyperbolicSet {fBar : ι → ℝ} (hf : ∀ l, 0 ≤ fBar l) :
    Convex ℝ (hyperbolicSet fBar) := by
  intro p hp q hq a b ha hb hab l
  obtain ⟨hp1, hp2, hpm⟩ := hp l; obtain ⟨hq1, hq2, hqm⟩ := hq l
  refine ⟨add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq1),
    add_nonneg (mul_nonneg ha hp2) (mul_nonneg hb hq2), ?_⟩
  change fBar l ≤ (a * p.1 l + b * q.1 l) * (a * p.2 l + b * q.2 l)
  have hcross : 2 * fBar l ≤ p.1 l * q.2 l + q.1 l * p.2 l := by
    have hsq : 0 ≤ (Real.sqrt (p.1 l * q.2 l) - Real.sqrt (q.1 l * p.2 l)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (mul_nonneg hp1 hq2), Real.sq_sqrt (mul_nonneg hq1 hp2)] at hsq
    have hprod : fBar l ≤ Real.sqrt (p.1 l * q.2 l) * Real.sqrt (q.1 l * p.2 l) := by
      rw [← Real.sqrt_mul (mul_nonneg hp1 hq2),
        show p.1 l * q.2 l * (q.1 l * p.2 l) = (p.1 l * p.2 l) * (q.1 l * q.2 l) by ring,
        ← Real.sqrt_mul_self (hf l)]
      exact Real.sqrt_le_sqrt (mul_le_mul hpm hqm (hf l) (mul_nonneg hp1 hp2))
    linarith
  have h1 : a ^ 2 * fBar l ≤ a ^ 2 * (p.1 l * p.2 l) := mul_le_mul_of_nonneg_left hpm (sq_nonneg a)
  have h2 : b ^ 2 * fBar l ≤ b ^ 2 * (q.1 l * q.2 l) := mul_le_mul_of_nonneg_left hqm (sq_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
  have hsum : (a + b) ^ 2 * fBar l = a ^ 2 * fBar l + b ^ 2 * fBar l + 2 * a * b * fBar l := by
    ring
  rw [hab, one_pow, one_mul] at hsum
  nlinarith

/-- When all measurements are strictly positive (`∀ l, 0 < fBar l`), the one-sided constraint
set `hyperbolicSetOneSided fBar` coincides with `hyperbolicSet fBar`. -/
theorem hyperbolicSetOneSided_eq_of_pos {fBar : ι → ℝ} (hf : ∀ l, 0 < fBar l) :
    hyperbolicSetOneSided fBar = hyperbolicSet fBar := by
  ext p; simp only [mem_hyperbolicSetOneSided_iff, mem_hyperbolicSet_iff]
  refine forall_congr' fun l ↦ ⟨fun ⟨hp1, hpm⟩ ↦ ⟨hp1, ?_, hpm⟩, fun ⟨hp1, _, hpm⟩ ↦ ⟨hp1, hpm⟩⟩
  have hpos : 0 < p.1 l * p.2 l := (hf l).trans_le hpm
  by_contra hneg; push Not at hneg
  linarith [mul_nonpos_of_nonneg_of_nonpos hp1 hneg.le]

/-- Consequently, `hyperbolicSetOneSided fBar` is convex whenever `∀ l, 0 < fBar l`. -/
theorem convex_hyperbolicSetOneSided_of_pos {fBar : ι → ℝ} (hf : ∀ l, 0 < fBar l) :
    Convex ℝ (hyperbolicSetOneSided fBar) := by
  rw [hyperbolicSetOneSided_eq_of_pos hf]
  exact convex_hyperbolicSet fun l ↦ (hf l).le

/-- **Boundary non-convexity of the one-sided set $\mathscr C$**: whenever `fBar` is nonnegative
and vanishes at any single frequency `l₀`, `hyperbolicSetOneSided fBar` is not convex. -/
theorem not_convex_hyperbolicSetOneSided_of_exists_eq_zero {fBar : ι → ℝ} (hf : ∀ l, 0 ≤ fBar l)
    (hzero : ∃ l₀, fBar l₀ = 0) :
    ¬ Convex ℝ (hyperbolicSetOneSided fBar) := by
  classical
  rcases hzero with ⟨l₀, hl₀⟩
  intro hconv
  let p : (ι → ℝ) × (ι → ℝ) :=
    (fun l ↦ if l = l₀ then 0 else fBar l, fun l ↦ if l = l₀ then -1 else 1)
  let q : (ι → ℝ) × (ι → ℝ) :=
    (fun l ↦ if l = l₀ then 1 else fBar l, fun l ↦ if l = l₀ then 0 else 1)
  have hp : p ∈ hyperbolicSetOneSided fBar := fun l ↦ by
    by_cases hl : l = l₀
    · subst hl; simp [p, hl₀]
    · simp [p, hl, hf l]
  have hq : q ∈ hyperbolicSetOneSided fBar := fun l ↦ by
    by_cases hl : l = l₀
    · subst hl; simp [q, hl₀]
    · simp [q, hl, hf l]
  have hmid := (hconv hp hq (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) l₀).2
  have hval : ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q).1 l₀ *
      ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q).2 l₀ = -(1 / 4 : ℝ) := by
    simp only [p, q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ↓reduceIte]; norm_num
  linarith

/-- **Boundary non-convexity at identically zero data**: when `ι` is nonempty,
`hyperbolicSetOneSided 0` is not convex. -/
theorem not_convex_hyperbolicSetOneSided_zero [Nonempty ι] :
    ¬ Convex ℝ (hyperbolicSetOneSided (0 : ι → ℝ)) :=
  not_convex_hyperbolicSetOneSided_of_exists_eq_zero (fun _ ↦ le_rfl) ⟨Classical.arbitrary ι, rfl⟩

end HyperbolicSets

section ConvexRelaxation
variable {ι k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]

/-- Feasible set of the lifted convex SDP relaxation (`model:convex`): pairs `(H, M)` in
`ProperCone.hermPsdCone k₁ × ProperCone.hermPsdCone k₂` satisfying `fBar l ≤ ⟨B_l, H⟩ ⟨C_l, M⟩`. -/
def sdpFeasibleSet (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (fBar : ι → ℝ) : Set (Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₂) :=
  {p | p.1 ∈ ProperCone.hermPsdCone k₁ ∧ p.2 ∈ ProperCone.hermPsdCone k₂ ∧
    ∀ l, fBar l ≤ inner ℝ (B_meas l) p.1 * inner ℝ (C_meas l) p.2}

lemma sdpFeasibleSet_def (B_meas : ι → Matrix.HermFrobenius k₁)
    (C_meas : ι → Matrix.HermFrobenius k₂) (fBar : ι → ℝ) :
    sdpFeasibleSet B_meas C_meas fBar =
      {p | p.1 ∈ ProperCone.hermPsdCone k₁ ∧ p.2 ∈ ProperCone.hermPsdCone k₂ ∧
        ∀ l, fBar l ≤ inner ℝ (B_meas l) p.1 * inner ℝ (C_meas l) p.2} := by rfl

@[simp, grind =] lemma mem_sdpFeasibleSet_iff {B_meas : ι → Matrix.HermFrobenius k₁}
    {C_meas : ι → Matrix.HermFrobenius k₂} {fBar : ι → ℝ}
    {p : Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₂} :
    p ∈ sdpFeasibleSet B_meas C_meas fBar ↔
      p.1 ∈ ProperCone.hermPsdCone k₁ ∧ p.2 ∈ ProperCone.hermPsdCone k₂ ∧
        ∀ l, fBar l ≤ inner ℝ (B_meas l) p.1 * inner ℝ (C_meas l) p.2 := by rfl

/-- **Convexity of the lifted SDP feasible set (`model:convex`)**: whenever all measurement
matrices `B_meas l`, `C_meas l` are positive semidefinite and `∀ l, 0 ≤ fBar l`,
`sdpFeasibleSet B_meas C_meas fBar` is convex. -/
theorem convex_sdpFeasibleSet {B_meas : ι → Matrix.HermFrobenius k₁}
    {C_meas : ι → Matrix.HermFrobenius k₂} {fBar : ι → ℝ}
    (hB : ∀ l, B_meas l ∈ ProperCone.hermPsdCone k₁)
    (hC : ∀ l, C_meas l ∈ ProperCone.hermPsdCone k₂) (hf : ∀ l, 0 ≤ fBar l) :
    Convex ℝ (sdpFeasibleSet B_meas C_meas fBar) := by
  intro p hp q hq a b ha hb hab
  refine ⟨(ProperCone.hermPsdCone k₁).convex hp.1 hq.1 ha hb hab,
    (ProperCone.hermPsdCone k₂).convex hp.2.1 hq.2.1 ha hb hab, fun l ↦ ?_⟩
  let vp : (ι → ℝ) × (ι → ℝ) := (fun j ↦ inner ℝ (B_meas j) p.1, fun j ↦ inner ℝ (C_meas j) p.2)
  let vq : (ι → ℝ) × (ι → ℝ) := (fun j ↦ inner ℝ (B_meas j) q.1, fun j ↦ inner ℝ (C_meas j) q.2)
  have hvp : vp ∈ hyperbolicSet fBar := fun j ↦
    ⟨ProperCone.inner_nonneg_of_mem_hermPsdCone (hB j) hp.1,
      ProperCone.inner_nonneg_of_mem_hermPsdCone (hC j) hp.2.1, hp.2.2 j⟩
  have hvq : vq ∈ hyperbolicSet fBar := fun j ↦
    ⟨ProperCone.inner_nonneg_of_mem_hermPsdCone (hB j) hq.1,
      ProperCone.inner_nonneg_of_mem_hermPsdCone (hC j) hq.2.1, hq.2.2 j⟩
  have hcomb := (convex_hyperbolicSet hf hvp hvq ha hb hab l).2.2
  simpa only [vp, vq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right] using hcomb

/-- **Feasibility of the rank-one lifted ground truth**: `(h h^*, m m^*)` belongs to
`sdpFeasibleSet` for the scaled convolutional PR data `fBar l = n * fCov l`. -/
theorem rankOne_mem_sdpFeasibleSet {n : ℕ} [NeZero n] (B : Matrix (ZMod n) k₁ ℂ)
    (C : Matrix (ZMod n) k₂ ℂ) (h : EuclideanSpace ℂ k₁) (m : EuclideanSpace ℂ k₂) :
    (Matrix.HermFrobenius.outerSelf h, Matrix.HermFrobenius.outerSelf m) ∈
      sdpFeasibleSet (fun l ↦ rankOneMeas (bRow B l)) (fun l ↦ rankOneMeas (bRow C l))
        (fun l ↦ (n : ℝ) *
          ‖ZMod.unitaryDFT n (WithLp.toLp 2
            (ZMod.cyclicConv (B *ᵥ h.ofLp) (C *ᵥ m.ofLp))) l‖ ^ 2) := by
  refine ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf h,
    Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf m, fun l ↦ ?_⟩
  dsimp only
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [convPR_lift_eq, ← mul_assoc, mul_one_div_cancel hn, one_mul]

/-- Trace objective `Tr(H) + Tr(M)` of the lifted convex SDP relaxation (`model:convex`). -/
noncomputable def sdpObj (p : Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₂) : ℝ :=
  (p.1.toMatrix.trace).re + (p.2.toMatrix.trace).re

lemma sdpObj_def (p : Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₂) :
    sdpObj p = (p.1.toMatrix.trace).re + (p.2.toMatrix.trace).re := by rfl

/-- Nonnegativity of `Papers.arxiv_2211_06619.sdpObj` on `hermPsdCone k₁ × hermPsdCone k₂`. -/
theorem sdpObj_nonneg {p : Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₂}
    (h1 : p.1 ∈ ProperCone.hermPsdCone k₁) (h2 : p.2 ∈ ProperCone.hermPsdCone k₂) :
    0 ≤ sdpObj p := by
  rw [sdpObj_def]
  exact add_nonneg (RCLike.nonneg_iff.mp h1.trace_nonneg).1
    (RCLike.nonneg_iff.mp h2.trace_nonneg).1

private lemma re_trace_outerSelf {k : Type*} [Fintype k] (v : EuclideanSpace ℂ k) :
    ((Matrix.HermFrobenius.outerSelf v).toMatrix.trace).re = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.trace, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- On rank-one outer products `(h h^*, m m^*)`, `sdpObj` equals `‖h‖ ^ 2 + ‖m‖ ^ 2`. -/
theorem sdpObj_outerSelf (h : EuclideanSpace ℂ k₁) (m : EuclideanSpace ℂ k₂) :
    sdpObj (Matrix.HermFrobenius.outerSelf h, Matrix.HermFrobenius.outerSelf m) =
      ‖h‖ ^ 2 + ‖m‖ ^ 2 := by
  rw [sdpObj_def, re_trace_outerSelf h, re_trace_outerSelf m]

/-- Variable-split feasible set for the ADMM reformulation (lines 846–847 of `main_arxiv.tex`):
6-tuples `(H, H', M, M', v₁, v₂)` satisfying `v₁ l = ⟨B_l, H⟩`, `v₂ l = ⟨C_l, M⟩`, `H' = H`,
`M = M'`, `H' ≽ 0`, `M' ≽ 0`, and `(v₁, v₂) ∈ hyperbolicSet fBar`. -/
def sdpSplitFeasibleSet (B_meas : ι → Matrix.HermFrobenius k₁)
    (C_meas : ι → Matrix.HermFrobenius k₂) (fBar : ι → ℝ) :
    Set (Matrix.HermFrobenius k₁ × Matrix.HermFrobenius k₁ ×
      Matrix.HermFrobenius k₂ × Matrix.HermFrobenius k₂ × (ι → ℝ) × (ι → ℝ)) :=
  {x | (∀ l, x.2.2.2.2.1 l = inner ℝ (B_meas l) x.1) ∧
    (∀ l, x.2.2.2.2.2 l = inner ℝ (C_meas l) x.2.2.1) ∧
    x.2.1 = x.1 ∧ x.2.2.1 = x.2.2.2.1 ∧
    x.2.1 ∈ ProperCone.hermPsdCone k₁ ∧
    x.2.2.2.1 ∈ ProperCone.hermPsdCone k₂ ∧
    (x.2.2.2.2.1, x.2.2.2.2.2) ∈ hyperbolicSet fBar}

lemma sdpSplitFeasibleSet_def (B_meas : ι → Matrix.HermFrobenius k₁)
    (C_meas : ι → Matrix.HermFrobenius k₂) (fBar : ι → ℝ) :
    sdpSplitFeasibleSet B_meas C_meas fBar =
      {x | (∀ l, x.2.2.2.2.1 l = inner ℝ (B_meas l) x.1) ∧
        (∀ l, x.2.2.2.2.2 l = inner ℝ (C_meas l) x.2.2.1) ∧
        x.2.1 = x.1 ∧ x.2.2.1 = x.2.2.2.1 ∧
        x.2.1 ∈ ProperCone.hermPsdCone k₁ ∧
        x.2.2.2.1 ∈ ProperCone.hermPsdCone k₂ ∧
        (x.2.2.2.2.1, x.2.2.2.2.2) ∈ hyperbolicSet fBar} := by rfl

@[simp, grind =] lemma mem_sdpSplitFeasibleSet_iff
    {B_meas : ι → Matrix.HermFrobenius k₁} {C_meas : ι → Matrix.HermFrobenius k₂}
    {fBar : ι → ℝ} {H H' : Matrix.HermFrobenius k₁} {M M' : Matrix.HermFrobenius k₂}
    {v₁ v₂ : ι → ℝ} :
    (H, H', M, M', v₁, v₂) ∈ sdpSplitFeasibleSet B_meas C_meas fBar ↔
      (∀ l, v₁ l = inner ℝ (B_meas l) H) ∧
      (∀ l, v₂ l = inner ℝ (C_meas l) M) ∧
      H' = H ∧ M = M' ∧
      H' ∈ ProperCone.hermPsdCone k₁ ∧
      M' ∈ ProperCone.hermPsdCone k₂ ∧
      (v₁, v₂) ∈ hyperbolicSet fBar := by rfl

/-- **Exact equivalence between the split ADMM feasible set and `sdpFeasibleSet`** (lines 843–848
of `main_arxiv.tex`): whenever `B_meas l` and `C_meas l` are positive semidefinite, `(H, M)`
belongs to `sdpFeasibleSet B_meas C_meas fBar` if and only if it extends to a tuple
`(H, H', M, M', v₁, v₂) ∈ sdpSplitFeasibleSet B_meas C_meas fBar`. -/
theorem sdpSplitFeasibleSet_iff_sdpFeasibleSet
    {B_meas : ι → Matrix.HermFrobenius k₁} {C_meas : ι → Matrix.HermFrobenius k₂}
    {fBar : ι → ℝ}
    (hB : ∀ l, B_meas l ∈ ProperCone.hermPsdCone k₁)
    (hC : ∀ l, C_meas l ∈ ProperCone.hermPsdCone k₂)
    (H : Matrix.HermFrobenius k₁) (M : Matrix.HermFrobenius k₂) :
    (∃ H' M' v₁ v₂, (H, H', M, M', v₁, v₂) ∈ sdpSplitFeasibleSet B_meas C_meas fBar) ↔
      (H, M) ∈ sdpFeasibleSet B_meas C_meas fBar := by
  constructor
  · rintro ⟨H', M', v₁, v₂, hv₁, hv₂, hH', hM', hH'psd, hM'psd, hhyp⟩
    dsimp only at hv₁ hv₂ hH' hM' hH'psd hM'psd hhyp
    refine ⟨hH' ▸ hH'psd, by rw [hM']; exact hM'psd, fun l ↦ ?_⟩
    have hmul : fBar l ≤ v₁ l * v₂ l := (hhyp l).2.2
    rw [hv₁ l, hv₂ l] at hmul
    exact hmul
  · rintro ⟨hH, hM, hmul⟩
    refine ⟨H, M, fun l ↦ inner ℝ (B_meas l) H, fun l ↦ inner ℝ (C_meas l) M,
      fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, hH, hM, fun l ↦ ?_⟩
    exact ⟨ProperCone.inner_nonneg_of_mem_hermPsdCone (hB l) hH,
      ProperCone.inner_nonneg_of_mem_hermPsdCone (hC l) hM, hmul l⟩

end ConvexRelaxation

/-! ### Augmented Lagrangian Linear Operator, Vectorized Matrix, and $H$-Subproblem -/

section HermOneAndVecDefs
/-- The identity matrix bundled as an element of `Matrix.HermFrobenius k`. -/
def hermOne (k : Type*) [DecidableEq k] : Matrix.HermFrobenius k :=
  Matrix.HermFrobenius.ofIsHermitian (1 : Matrix k k ℂ) Matrix.isHermitian_one

@[simp, grind =] lemma toMatrix_hermOne {k : Type*} [DecidableEq k] :
    (hermOne k).toMatrix = (1 : Matrix k k ℂ) := by rfl

/-- Vectorization map `Matrix k k ℂ → (k × k → ℂ)` sending `X` to `(i, j) ↦ X i j`. -/
def matVec {k : Type*} (X : Matrix k k ℂ) : k × k → ℂ := fun p ↦ X p.1 p.2

lemma matVec_def {k : Type*} (X : Matrix k k ℂ) : matVec X = fun p ↦ X p.1 p.2 := by rfl

@[simp, grind =] lemma matVec_apply {k : Type*} (X : Matrix k k ℂ) (p : k × k) :
    matVec X p = X p.1 p.2 := by rfl

/-- Vectorized system matrix
$\mathbf T := \beta_1 \sum_l \mathrm{vec}(A_l)\mathrm{vec}(A_l)^* + \beta_2 \mathbf I$
on `k × k`. -/
noncomputable def sdpVecMatrix {ι k : Type*} [Fintype ι] [DecidableEq k] (A : ι → Matrix k k ℂ)
    (β₁ β₂ : ℝ) : Matrix (k × k) (k × k) ℂ :=
  β₁ • (∑ l : ι, Matrix.vecMulVec (matVec (A l)) (star (matVec (A l)))) +
    β₂ • (1 : Matrix (k × k) (k × k) ℂ)

lemma sdpVecMatrix_def {ι k : Type*} [Fintype ι] [DecidableEq k] (A : ι → Matrix k k ℂ)
    (β₁ β₂ : ℝ) :
    sdpVecMatrix A β₁ β₂ =
      β₁ • (∑ l : ι, Matrix.vecMulVec (matVec (A l)) (star (matVec (A l)))) +
        β₂ • (1 : Matrix (k × k) (k × k) ℂ) := by rfl

/-- Positive definiteness of the vectorized system matrix `sdpVecMatrix A β₁ β₂` for `0 ≤ β₁` and
`0 < β₂` (implying invertibility of $\mathbf T_1$ and $\mathbf T_2$). -/
theorem sdpVecMatrix_posDef {ι k : Type*} [Fintype ι] [Finite k] [DecidableEq k]
    (A : ι → Matrix k k ℂ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    (sdpVecMatrix A β₁ β₂).PosDef := by
  have hsum : (∑ l : ι, Matrix.vecMulVec (matVec (A l)) (star (matVec (A l)))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun l _ ↦ Matrix.posSemidef_vecMulVec_self_star (matVec (A l))
  have hterm2 : (β₂ • (1 : Matrix (k × k) (k × k) ℂ)).PosDef := by
    have h1 := Matrix.PosDef.one (n := k × k) (R := ℂ) |>.smul (Complex.zero_lt_real.mpr hβ₂)
    rwa [show (β₂ : ℂ) • (1 : Matrix (k × k) (k × k) ℂ) =
      β₂ • (1 : Matrix (k × k) (k × k) ℂ) by ext; simp [Complex.real_smul]] at h1
  rw [sdpVecMatrix_def]
  exact Matrix.PosDef.posSemidef_add (hsum.smul hβ₁) hterm2

end HermOneAndVecDefs

section AugmentedLagrangian
variable {ι k : Type*} [Fintype ι] [Fintype k]

/-- Real Frobenius inner product with `hermOne k` equals the real part of the trace. -/
@[simp] theorem inner_hermOne_left [DecidableEq k] (H : Matrix.HermFrobenius k) :
    inner ℝ (hermOne k) H = (H.toMatrix.trace).re := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermOne, Matrix.one_mul]

/-- The linear operator $H \mapsto \beta_1 \sum_l \langle A_l, H \rangle A_l + \beta_2 H$
governing the ADMM $H$- and $M$-subproblems. -/
noncomputable def sdpSystemOp (A : ι → Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    Matrix.HermFrobenius k →ₗ[ℝ] Matrix.HermFrobenius k where
  toFun H := β₁ • (∑ l : ι, inner ℝ (A l) H • A l) + β₂ • H
  map_add' X Y := by simp only [inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]; abel
  map_smul' r X := by
    simp only [inner_smul_right, mul_smul, ← Finset.smul_sum, RingHom.id_apply, smul_add]
    rw [smul_comm β₁ r, smul_comm β₂ r]

lemma sdpSystemOp_def (A : ι → Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    ⇑(sdpSystemOp A β₁ β₂) = fun H ↦ β₁ • (∑ l : ι, inner ℝ (A l) H • A l) + β₂ • H := by rfl

@[simp, grind =] lemma sdpSystemOp_apply (A : ι → Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (H : Matrix.HermFrobenius k) :
    sdpSystemOp A β₁ β₂ H = β₁ • (∑ l : ι, inner ℝ (A l) H • A l) + β₂ • H := by rfl

/-- Symmetry (self-adjointness) of `Papers.arxiv_2211_06619.sdpSystemOp` with respect to the
real Frobenius inner product. -/
theorem sdpSystemOp_selfAdjoint (A : ι → Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (X Y : Matrix.HermFrobenius k) :
    inner ℝ X (sdpSystemOp A β₁ β₂ Y) = inner ℝ (sdpSystemOp A β₁ β₂ X) Y := by
  simp only [sdpSystemOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, RCLike.conj_to_real]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (A l) X, mul_comm]

/-- Exact quadratic form of `Papers.arxiv_2211_06619.sdpSystemOp`. -/
theorem sdpSystemOp_inner_self_eq (A : ι → Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (H : Matrix.HermFrobenius k) :
    inner ℝ H (sdpSystemOp A β₁ β₂ H) =
      β₁ * (∑ l : ι, (inner ℝ (A l) H) ^ 2) + β₂ * ‖H‖ ^ 2 := by
  simp only [sdpSystemOp_apply, inner_add_right, inner_smul_right, inner_sum,
    real_inner_self_eq_norm_sq]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm H (A l), sq]

/-- Coercive positive definiteness of `Papers.arxiv_2211_06619.sdpSystemOp`: for `0 ≤ β₁` and
`0 < β₂`, `β₂ * ‖H‖ ^ 2 ≤ inner ℝ H (sdpSystemOp A β₁ β₂ H)` (strictly positive for `H ≠ 0`). -/
theorem sdpSystemOp_posDef (A : ι → Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (H : Matrix.HermFrobenius k) :
    β₂ * ‖H‖ ^ 2 ≤ inner ℝ H (sdpSystemOp A β₁ β₂ H) ∧
      (H ≠ 0 → 0 < inner ℝ H (sdpSystemOp A β₁ β₂ H)) := by
  rw [sdpSystemOp_inner_self_eq]
  have hsum : 0 ≤ β₁ * ∑ l : ι, (inner ℝ (A l) H) ^ 2 :=
    mul_nonneg hβ₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨by linarith, fun hH ↦ by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hH)]⟩

/-- Injectivity of `Papers.arxiv_2211_06619.sdpSystemOp` for `0 ≤ β₁` and `0 < β₂`. -/
theorem sdpSystemOp_injective (A : ι → Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : Function.Injective (sdpSystemOp A β₁ β₂) := by
  rw [injective_iff_map_eq_zero]; intro H hH; by_contra hne
  have hpos := (sdpSystemOp_posDef A hβ₁ hβ₂ H).2 hne
  rw [hH, inner_zero_right] at hpos; exact lt_irrefl 0 hpos

/-- Bijectivity of `Papers.arxiv_2211_06619.sdpSystemOp` for `0 ≤ β₁` and `0 < β₂`. -/
theorem sdpSystemOp_bijective (A : ι → Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : Function.Bijective (sdpSystemOp A β₁ β₂) :=
  ⟨sdpSystemOp_injective A hβ₁ hβ₂,
    LinearMap.injective_iff_surjective.mp (sdpSystemOp_injective A hβ₁ hβ₂)⟩

/-- Linear equivalence induced by `Papers.arxiv_2211_06619.sdpSystemOp` for `0 ≤ β₁` and
`0 < β₂`. -/
noncomputable def sdpSystemEquiv (A : ι → Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    Matrix.HermFrobenius k ≃ₗ[ℝ] Matrix.HermFrobenius k :=
  LinearEquiv.ofBijective (sdpSystemOp A β₁ β₂) (sdpSystemOp_bijective A hβ₁ hβ₂)

@[simp, grind =] lemma sdpSystemEquiv_apply (A : ι → Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (H : Matrix.HermFrobenius k) :
    sdpSystemEquiv A hβ₁ hβ₂ H = sdpSystemOp A β₁ β₂ H := by rfl

private lemma herm_trace_mul_eq_ofReal_inner (X Y : Matrix.HermFrobenius k) :
    (X.toMatrix * Y.toMatrix).trace = (inner ℝ X Y : ℂ) := by
  have him : ((X.toMatrix * Y.toMatrix).trace).im = 0 := by
    have hconj : star (X.toMatrix * Y.toMatrix).trace = (X.toMatrix * Y.toMatrix).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, X.conjTranspose_toMatrix,
        Y.conjTranspose_toMatrix, Matrix.trace_mul_comm]
    exact (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr hconj
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
  exact Complex.ext rfl (by simp [him])

/-- Exact matrix-vectorization correspondence: `sdpVecMatrix` applied to `matVec H.toMatrix` equals
`matVec (sdpSystemOp A β₁ β₂ H).toMatrix`. -/
theorem sdpVecMatrix_mulVec_eq_sdpSystemOp [DecidableEq k] (A : ι → Matrix.HermFrobenius k)
    (β₁ β₂ : ℝ) (H : Matrix.HermFrobenius k) :
    sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂ *ᵥ matVec H.toMatrix =
      matVec (sdpSystemOp A β₁ β₂ H).toMatrix := by
  ext ⟨i, j⟩
  rw [sdpVecMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Finset.sum_apply]
  have hrhs : matVec (sdpSystemOp A β₁ β₂ H).toMatrix (i, j) =
      β₁ • (∑ l : ι, inner ℝ (A l) H • (A l).toMatrix i j) + β₂ • H.toMatrix i j := by
    simp only [matVec_apply, sdpSystemOp_apply, map_add, map_smul, map_sum, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply]
  rw [hrhs, matVec_apply]; congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner_eq : ∑ r : k, ∑ c : k, star ((A l).toMatrix r c) * H.toMatrix r c =
      (inner ℝ (A l) H : ℂ) := by
    rw [← herm_trace_mul_eq_ofReal_inner]
    symm
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hcr : (A l).toMatrix c r = star ((A l).toMatrix r c) := by
      simpa only [Matrix.conjTranspose_apply] using
        congrFun (congrFun (A l).conjTranspose_toMatrix.symm c) r
    rw [hcr]
  simp only [Matrix.vecMulVec_apply, matVec_apply, Pi.star_apply, Complex.real_smul]
  calc ∑ r : k, ∑ c : k, (A l).toMatrix i j * star ((A l).toMatrix r c) * H.toMatrix r c
    _ = (A l).toMatrix i j * ∑ r : k, ∑ c : k, star ((A l).toMatrix r c) * H.toMatrix r c := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = (inner ℝ (A l) H : ℂ) * (A l).toMatrix i j := by rw [hinner_eq, mul_comm]

/-- Objective function of the ADMM $H$-subproblem (lines 867–870 of `main_arxiv.tex`). -/
noncomputable def sdpHSubproblemObj (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (H : Matrix.HermFrobenius k) : ℝ :=
  (H.toMatrix.trace).re +
    β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) H) +
      (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) H) ^ 2) +
    β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2

lemma sdpHSubproblemObj_def (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (H : Matrix.HermFrobenius k) :
    sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ H =
      (H.toMatrix.trace).re +
        β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) H) +
          (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) H) ^ 2) +
        β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 := by rfl

/-- Objective function of the ADMM $M$-subproblem (lines 856, 858, 860 of `main_arxiv.tex`). -/
noncomputable def sdpMSubproblemObj (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (M : Matrix.HermFrobenius k) : ℝ :=
  sdpHSubproblemObj C v₂ Λ₂ M' Λ₄ β₁ β₂ M

lemma sdpMSubproblemObj_def (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ)
    (M : Matrix.HermFrobenius k) :
    sdpMSubproblemObj C v₂ Λ₂ M' Λ₄ β₁ β₂ M =
      (M.toMatrix.trace).re +
        β₁ * ∑ l : ι, (Λ₂ l * (v₂ l - inner ℝ (C l) M) +
          (1 / 2 : ℝ) * (v₂ l - inner ℝ (C l) M) ^ 2) +
        β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2 := by rfl

/-- Full 6-variable ADMM augmented Lagrangian
$\mathcal L_c(H, H', M, M', v_1, v_2; \{\Lambda_k\}_{k=1}^4)$ (lines 855–861 of `main_arxiv.tex`),
evaluated in `ℝ` on the constraint domain `H' ∈ hermPsdCone k₁`, `M' ∈ hermPsdCone k₂`,
`(v₁, v₂) ∈ hyperbolicSet fBar`. -/
noncomputable def sdpAugLag {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ)
    (H H' : Matrix.HermFrobenius k₁) (M M' : Matrix.HermFrobenius k₂)
    (v₁ v₂ : ι → ℝ) : ℝ :=
  (H.toMatrix.trace).re + (M.toMatrix.trace).re +
    β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (B_meas l) H) +
      (1 / 2 : ℝ) * (v₁ l - inner ℝ (B_meas l) H) ^ 2) +
    β₁ * ∑ l : ι, (Λ₂ l * (v₂ l - inner ℝ (C_meas l) M) +
      (1 / 2 : ℝ) * (v₂ l - inner ℝ (C_meas l) M) ^ 2) +
    β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 +
    β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2

lemma sdpAugLag_def {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ)
    (H H' : Matrix.HermFrobenius k₁) (M M' : Matrix.HermFrobenius k₂)
    (v₁ v₂ : ι → ℝ) :
    sdpAugLag B_meas C_meas Λ₁ Λ₂ Λ₃ Λ₄ β₁ β₂ H H' M M' v₁ v₂ =
      (H.toMatrix.trace).re + (M.toMatrix.trace).re +
        β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (B_meas l) H) +
          (1 / 2 : ℝ) * (v₁ l - inner ℝ (B_meas l) H) ^ 2) +
        β₁ * ∑ l : ι, (Λ₂ l * (v₂ l - inner ℝ (C_meas l) M) +
          (1 / 2 : ℝ) * (v₂ l - inner ℝ (C_meas l) M) ^ 2) +
        β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 +
        β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2 := by rfl

/-- On `sdpSplitFeasibleSet B_meas C_meas fBar`, every linear constraint residual vanishes and
`sdpAugLag` coincides with the primal trace objective `sdpObj (H, M)`. -/
theorem sdpAugLag_eq_sdpObj_of_mem_sdpSplitFeasibleSet {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    {B_meas : ι → Matrix.HermFrobenius k₁} {C_meas : ι → Matrix.HermFrobenius k₂}
    {fBar : ι → ℝ} {H H' : Matrix.HermFrobenius k₁} {M M' : Matrix.HermFrobenius k₂}
    {v₁ v₂ : ι → ℝ}
    (hmem : (H, H', M, M', v₁, v₂) ∈ sdpSplitFeasibleSet B_meas C_meas fBar)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ) :
    sdpAugLag B_meas C_meas Λ₁ Λ₂ Λ₃ Λ₄ β₁ β₂ H H' M M' v₁ v₂ = sdpObj (H, M) := by
  rcases hmem with ⟨hv₁, hv₂, hH', hM', -, -, -⟩
  dsimp only at hv₁ hv₂ hH' hM'
  rw [sdpAugLag_def, sdpObj_def]
  simp only [hv₁, hv₂, hH', hM', sub_self, mul_zero, sq, add_zero, Finset.sum_const_zero,
    inner_zero_right, norm_zero]

/-- **Isolation of the `H`-subproblem objective in `sdpAugLag`**: separating the `H`-dependent
terms of `sdpAugLag` yields `sdpHSubproblemObj` plus a constant independent of `H`. -/
theorem sdpAugLag_H_eq {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂]
    (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ)
    (H H' : Matrix.HermFrobenius k₁) (M M' : Matrix.HermFrobenius k₂)
    (v₁ v₂ : ι → ℝ) :
    sdpAugLag B_meas C_meas Λ₁ Λ₂ Λ₃ Λ₄ β₁ β₂ H H' M M' v₁ v₂ =
      sdpHSubproblemObj B_meas v₁ Λ₁ H' Λ₃ β₁ β₂ H +
        ((M.toMatrix.trace).re +
          β₁ * ∑ l : ι, (Λ₂ l * (v₂ l - inner ℝ (C_meas l) M) +
            (1 / 2 : ℝ) * (v₂ l - inner ℝ (C_meas l) M) ^ 2) +
          β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2) := by
  rw [sdpAugLag_def, sdpHSubproblemObj_def]; ring

end AugmentedLagrangian

section HSubproblemRHS
variable {ι k : Type*} [Fintype ι] [DecidableEq k]

/-- Repaired right-hand side $\beta_1 \sum_l (v_1(l) + \Lambda_1(l)) A_l + \beta_2(H' + \Lambda_3)
- I$ of the first-order optimality system for `sdpHSubproblemObj`. -/
noncomputable def sdpHSubproblemRHS (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    Matrix.HermFrobenius k :=
  β₁ • (∑ l : ι, (v₁ l + Λ₁ l) • A l) + β₂ • (H' + Λ₃) - hermOne k

lemma sdpHSubproblemRHS_def (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂ =
      β₁ • (∑ l : ι, (v₁ l + Λ₁ l) • A l) + β₂ • (H' + Λ₃) - hermOne k := by rfl

/-- Repaired right-hand side $\beta_1 \sum_l (v_2(l) + \Lambda_2(l)) C_l + \beta_2(M' + \Lambda_4)
- I$ of the first-order optimality system for `sdpMSubproblemObj` (repaired from line 883). -/
noncomputable def sdpMSubproblemRHS (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    Matrix.HermFrobenius k :=
  sdpHSubproblemRHS C v₂ Λ₂ M' Λ₄ β₁ β₂

lemma sdpMSubproblemRHS_def (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    sdpMSubproblemRHS C v₂ Λ₂ M' Λ₄ β₁ β₂ =
      β₁ • (∑ l : ι, (v₂ l + Λ₂ l) • C l) + β₂ • (M' + Λ₄) - hermOne k := by rfl

/-- Paper's literal right-hand side $\beta_1 \sum_l (v_1(l) + \Lambda_1(l)) A_l +
\beta_2(H' - \Lambda_3) - I$ (line 875 of `main_arxiv.tex`), carrying the negated sign on `Λ₃`. -/
noncomputable def sdpHSubproblemRHSPaper (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    Matrix.HermFrobenius k :=
  β₁ • (∑ l : ι, (v₁ l + Λ₁ l) • A l) + β₂ • (H' - Λ₃) - hermOne k

lemma sdpHSubproblemRHSPaper_def (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) (β₁ β₂ : ℝ) :
    sdpHSubproblemRHSPaper A v₁ Λ₁ H' Λ₃ β₁ β₂ =
      β₁ • (∑ l : ι, (v₁ l + Λ₁ l) • A l) + β₂ • (H' - Λ₃) - hermOne k := by rfl

end HSubproblemRHS

section HSubproblemOptimality
variable {ι k : Type*} [Fintype ι] [Fintype k] [DecidableEq k]

/-- Exact closed-form unique minimizer of `sdpHSubproblemObj` for `0 ≤ β₁` and `0 < β₂`. -/
noncomputable def sdpHSubproblemSol (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : Matrix.HermFrobenius k :=
  (sdpSystemEquiv A hβ₁ hβ₂).symm (sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂)

lemma sdpHSubproblemSol_def (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ =
      (sdpSystemEquiv A hβ₁ hβ₂).symm (sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂) := by rfl

/-- `sdpHSubproblemSol` satisfies the repaired linear optimality equation. -/
theorem sdpSystemOp_sdpHSubproblemSol (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    sdpSystemOp A β₁ β₂ (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) =
      sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂ :=
  (sdpSystemEquiv A hβ₁ hβ₂).apply_symm_apply _

/-- **Matrix-inversion equivalence for the $H$-subproblem (line 875 of `main_arxiv.tex`)**:
multiplying `matVec (sdpHSubproblemRHS ...).toMatrix` on the left by the inverse of
`sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂` recovers `matVec (sdpHSubproblemSol ...).toMatrix`. -/
theorem sdpVecMatrix_inv_mulVec_eq_sdpHSubproblemSol (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    (sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂)⁻¹ *ᵥ
        matVec (sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂).toMatrix =
      matVec (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂).toMatrix := by
  have hdet : IsUnit (sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sdpVecMatrix_posDef _ hβ₁ hβ₂).isUnit
  calc (sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂)⁻¹ *ᵥ
          matVec (sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂).toMatrix
    _ = (sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂)⁻¹ *ᵥ
          (sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂ *ᵥ
            matVec (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂).toMatrix) := by
          rw [sdpVecMatrix_mulVec_eq_sdpSystemOp, sdpSystemOp_sdpHSubproblemSol]
    _ = ((sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂)⁻¹ *
          sdpVecMatrix (fun l ↦ (A l).toMatrix) β₁ β₂) *ᵥ
          matVec (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂).toMatrix := by
          rw [Matrix.mulVec_mulVec]
    _ = matVec (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂).toMatrix := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Exact quadratic-excess identity for the ADMM $H$-subproblem**: for every
`H : Matrix.HermFrobenius k`, letting `Hstar := sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂`,
`J(H) - J(Hstar) = (1 / 2) * inner ℝ (H - Hstar) (sdpSystemOp A β₁ β₂ (H - Hstar))`. -/
theorem sdpHSubproblemObj_sub_eq (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (H : Matrix.HermFrobenius k) :
    sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ H -
        sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) =
      (1 / 2 : ℝ) * inner ℝ (H - sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂)
        (sdpSystemOp A β₁ β₂ (H - sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂)) := by
  set Hstar := sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂; set D := H - Hstar
  have hH : H = Hstar + D := by simp [D]
  have htr : (H.toMatrix.trace).re - (Hstar.toMatrix.trace).re = inner ℝ (hermOne k) D := by
    rw [← inner_hermOne_left H, ← inner_hermOne_left Hstar, ← inner_sub_right]
  have hsum_diff :
      β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) H) + (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) H) ^ 2) -
        β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) Hstar) +
          (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) Hstar) ^ 2) =
      β₁ * (∑ l : ι, (inner ℝ (A l) Hstar - (v₁ l + Λ₁ l)) * inner ℝ (A l) D) +
        (1 / 2 : ℝ) * (β₁ * ∑ l : ι, (inner ℝ (A l) D) ^ 2) := by
    have hpt : ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) H) +
          (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) H) ^ 2) -
        ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) Hstar) +
          (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) Hstar) ^ 2) =
      (∑ l : ι, (inner ℝ (A l) Hstar - (v₁ l + Λ₁ l)) * inner ℝ (A l) D) +
        (1 / 2 : ℝ) * ∑ l : ι, (inner ℝ (A l) D) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [show inner ℝ (A l) H = inner ℝ (A l) Hstar + inner ℝ (A l) D by
          rw [hH, inner_add_right]]; ring
    rw [← mul_sub, hpt]; ring
  have hquad_diff :
      (β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2) -
        (β₂ * inner ℝ Λ₃ (H' - Hstar) + (β₂ / 2) * ‖H' - Hstar‖ ^ 2) =
      β₂ * inner ℝ (Hstar - (H' + Λ₃)) D + (β₂ / 2) * ‖D‖ ^ 2 := by
    have hin : inner ℝ (Hstar - (H' + Λ₃)) D =
        inner ℝ Hstar D - inner ℝ H' D - inner ℝ Λ₃ D := by
      rw [inner_sub_left, inner_add_left]; ring
    rw [show H' - H = (H' - Hstar) - D by simp [D], inner_sub_right, norm_sub_sq_real,
      inner_sub_left, hin]; ring
  have hlin_zero :
      inner ℝ (hermOne k) D +
        β₁ * ∑ l : ι, (inner ℝ (A l) Hstar - (v₁ l + Λ₁ l)) * inner ℝ (A l) D +
        β₂ * inner ℝ (Hstar - (H' + Λ₃)) D = 0 := by
    have h0 : inner ℝ (sdpSystemOp A β₁ β₂ Hstar - sdpHSubproblemRHS A v₁ Λ₁ H' Λ₃ β₁ β₂) D = 0 :=
      by rw [sdpSystemOp_sdpHSubproblemSol, sub_self, inner_zero_left]
    simp only [sdpSystemOp_apply, sdpHSubproblemRHS_def, inner_sub_left, inner_add_left,
      inner_smul_left, sum_inner, RCLike.conj_to_real] at h0 ⊢
    rw [← show ∑ l : ι, inner ℝ (A l) Hstar * inner ℝ (A l) D -
        ∑ l : ι, (v₁ l + Λ₁ l) * inner ℝ (A l) D =
      ∑ l : ι, (inner ℝ (A l) Hstar - (v₁ l + Λ₁ l)) * inner ℝ (A l) D by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    linarith
  rw [sdpSystemOp_inner_self_eq, sdpHSubproblemObj_def, sdpHSubproblemObj_def]
  change (H.toMatrix.trace).re +
      β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) H) + (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) H) ^ 2) +
      β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 -
    ((Hstar.toMatrix.trace).re +
      β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (A l) Hstar) +
        (1 / 2 : ℝ) * (v₁ l - inner ℝ (A l) Hstar) ^ 2) +
      β₂ * inner ℝ Λ₃ (H' - Hstar) + (β₂ / 2) * ‖H' - Hstar‖ ^ 2) =
    (1 / 2 : ℝ) * (β₁ * (∑ l : ι, (inner ℝ (A l) D) ^ 2) + β₂ * ‖D‖ ^ 2)
  linarith

/-- **Global optimality of `sdpHSubproblemSol`**: for `0 ≤ β₁` and `0 < β₂`, `sdpHSubproblemSol`
minimizes `sdpHSubproblemObj` over all of `Matrix.HermFrobenius k`. -/
theorem isMinOn_sdpHSubproblemSol (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    IsMinOn (sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂) Set.univ
      (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) := by
  intro H _
  change sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) ≤
    sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ H
  have hdiff := sdpHSubproblemObj_sub_eq A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ H
  have hpd := (sdpSystemOp_posDef A hβ₁ hβ₂ (H - sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂)).1
  linarith [mul_nonneg hβ₂.le (sq_nonneg ‖H - sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂‖)]

/-- **Uniqueness of the $H$-subproblem minimizer**: any global minimizer of `sdpHSubproblemObj`
for `0 ≤ β₁` and `0 < β₂` equals `sdpHSubproblemSol`. -/
theorem eq_sdpHSubproblemSol_of_isMinOn {A : ι → Matrix.HermFrobenius k}
    {v₁ Λ₁ : ι → ℝ} {H' Λ₃ : Matrix.HermFrobenius k} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) {H : Matrix.HermFrobenius k}
    (hmin : IsMinOn (sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂) Set.univ H) :
    H = sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ := by
  have hle : sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ H ≤
      sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ β₁ β₂ (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) :=
    hmin (Set.mem_univ _)
  have hdiff := sdpHSubproblemObj_sub_eq A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ H
  by_contra hne
  linarith [(sdpSystemOp_posDef A hβ₁ hβ₂ (H - sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂)).2
    (sub_ne_zero.mpr hne)]

/-- Exact closed-form unique minimizer of `sdpMSubproblemObj` for `0 ≤ β₁` and `0 < β₂`. -/
noncomputable def sdpMSubproblemSol (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : Matrix.HermFrobenius k :=
  sdpHSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂

lemma sdpMSubproblemSol_def (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    sdpMSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂ =
      (sdpSystemEquiv C hβ₁ hβ₂).symm (sdpMSubproblemRHS C v₂ Λ₂ M' Λ₄ β₁ β₂) := by rfl

/-- **Global optimality of `sdpMSubproblemSol`**: for `0 ≤ β₁` and `0 < β₂`, `sdpMSubproblemSol`
minimizes `sdpMSubproblemObj` over all of `Matrix.HermFrobenius k`. -/
theorem isMinOn_sdpMSubproblemSol (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    IsMinOn (sdpMSubproblemObj C v₂ Λ₂ M' Λ₄ β₁ β₂) Set.univ
      (sdpMSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂) :=
  isMinOn_sdpHSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂

/-- **Uniqueness of the $M$-subproblem minimizer**: any global minimizer of `sdpMSubproblemObj`
for `0 ≤ β₁` and `0 < β₂` equals `sdpMSubproblemSol`. -/
theorem eq_sdpMSubproblemSol_of_isMinOn {C : ι → Matrix.HermFrobenius k}
    {v₂ Λ₂ : ι → ℝ} {M' Λ₄ : Matrix.HermFrobenius k} {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) {M : Matrix.HermFrobenius k}
    (hmin : IsMinOn (sdpMSubproblemObj C v₂ Λ₂ M' Λ₄ β₁ β₂) Set.univ M) :
    M = sdpMSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂ :=
  eq_sdpHSubproblemSol_of_isMinOn hβ₁ hβ₂ hmin

/-- **Matrix-inversion equivalence for the $M$-subproblem (line 883 of `main_arxiv.tex`)**:
multiplying `matVec (sdpMSubproblemRHS ...).toMatrix` on the left by the inverse of
`sdpVecMatrix (fun l ↦ (C l).toMatrix) β₁ β₂` recovers `matVec (sdpMSubproblemSol ...).toMatrix`. -/
theorem sdpVecMatrix_inv_mulVec_eq_sdpMSubproblemSol (C : ι → Matrix.HermFrobenius k)
    (v₂ Λ₂ : ι → ℝ) (M' Λ₄ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    (sdpVecMatrix (fun l ↦ (C l).toMatrix) β₁ β₂)⁻¹ *ᵥ
        matVec (sdpMSubproblemRHS C v₂ Λ₂ M' Λ₄ β₁ β₂).toMatrix =
      matVec (sdpMSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂).toMatrix :=
  sdpVecMatrix_inv_mulVec_eq_sdpHSubproblemSol C v₂ Λ₂ M' Λ₄ hβ₁ hβ₂

/-- Solution produced by the paper's literal linear system (line 875 of `main_arxiv.tex`). -/
noncomputable def sdpHSubproblemSolPaper (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) : Matrix.HermFrobenius k :=
  (sdpSystemEquiv A hβ₁ hβ₂).symm (sdpHSubproblemRHSPaper A v₁ Λ₁ H' Λ₃ β₁ β₂)

lemma sdpHSubproblemSolPaper_def (A : ι → Matrix.HermFrobenius k)
    (v₁ Λ₁ : ι → ℝ) (H' Λ₃ : Matrix.HermFrobenius k) {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ =
      (sdpSystemEquiv A hβ₁ hβ₂).symm (sdpHSubproblemRHSPaper A v₁ Λ₁ H' Λ₃ β₁ β₂) := by rfl

/-- **Erratum counterexample for the $H$-subproblem dual-multiplier sign**: with strictly positive
parameters `β₁ = 1 > 0`, `β₂ = 1 > 0`, nonzero rank-one measurement `A 0 = e₀ e₀^* = I₁` on
`Fin 1`, `v₁ = 0`, `Λ₁ = 0`, `H' = 0`, and Hermitian `Λ₃ = I₁`, the paper's literal formula gives
`H_paper = -I₁` with objective `1 > 0 = J(0)`, so it fails to minimize `sdpHSubproblemObj`. -/
theorem erratum_sdp_H_subproblem_sign_counterexample :
    let e₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    let A : Fin 1 → Matrix.HermFrobenius (Fin 1) := fun _ ↦ rankOneMeas e₀
    let v₁ : Fin 1 → ℝ := 0; let Λ₁ : Fin 1 → ℝ := 0
    let H' : Matrix.HermFrobenius (Fin 1) := 0; let Λ₃ : Matrix.HermFrobenius (Fin 1) := hermOne _
    let hβ₁ : (0 : ℝ) ≤ 1 := zero_le_one; let hβ₂ : (0 : ℝ) < 1 := zero_lt_one
    sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ = 0 ∧
      sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ = -hermOne (Fin 1) ∧
      sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) <
        sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) ∧
      ¬ IsMinOn (sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1) Set.univ
        (sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) := by
  intro e₀ A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂
  have hA0 : A 0 = hermOne (Fin 1) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, e₀, rankOneMeas_def, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply]
  have hnorm1 : ‖hermOne (Fin 1)‖ ^ 2 = 1 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq]; simp
  have hinner1 : inner ℝ (hermOne (Fin 1)) (hermOne (Fin 1)) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm1]
  have hsol_true : sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ = 0 := by
    rw [sdpHSubproblemSol_def]; apply (sdpSystemEquiv A hβ₁ hβ₂).injective
    rw [LinearEquiv.apply_symm_apply, map_zero, sdpHSubproblemRHS_def]; simp [v₁, Λ₁, H', Λ₃]
  have hsol_paper : sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂ = -hermOne (Fin 1) := by
    rw [sdpHSubproblemSolPaper_def]; apply (sdpSystemEquiv A hβ₁ hβ₂).injective
    rw [LinearEquiv.apply_symm_apply, sdpSystemEquiv_apply, sdpSystemOp_apply,
      sdpHSubproblemRHSPaper_def]
    simp only [v₁, Λ₁, H', Λ₃, Pi.zero_apply, add_zero, zero_smul, Finset.sum_const_zero,
      smul_zero, zero_add, zero_sub, one_smul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hA0, inner_neg_right, hinner1, neg_smul]; abel
  have hobj_true :
      sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) = 0 := by
    rw [hsol_true, sdpHSubproblemObj_def]; simp [v₁, Λ₁, H', Λ₃]
  have hobj_paper :
      sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) = 1 := by
    rw [hsol_paper, sdpHSubproblemObj_def]
    simp only [v₁, Λ₁, H', Λ₃, Pi.zero_apply, zero_mul, zero_add, zero_sub, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hA0, inner_neg_right,
      hinner1, neg_neg, one_pow, map_neg, Matrix.trace_neg, Complex.neg_re, toMatrix_hermOne,
      Matrix.trace_one, Fintype.card_unique, Nat.cast_one, Complex.one_re, hnorm1]; norm_num
  refine ⟨hsol_true, hsol_paper, by linarith, fun hmin ↦ ?_⟩
  have hle : sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSolPaper A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) ≤
      sdpHSubproblemObj A v₁ Λ₁ H' Λ₃ 1 1 (sdpHSubproblemSol A v₁ Λ₁ H' Λ₃ hβ₁ hβ₂) :=
    hmin (Set.mem_univ _)
  linarith

end HSubproblemOptimality

/-! ### PSD-Projection $H'$- and $M'$-Subproblems (`sub:H`, `sub:M`) and ADMM Dual Updates -/

section PSDSubproblems
variable {k : Type*} [Fintype k]

/-- Completion-of-the-square identity reducing the augmented Lagrangian terms in `H'` to the
scaled squared Frobenius distance `(β₂ / 2) * ‖H' - (H - Λ₃)‖ ^ 2 - (β₂ / 2) * ‖Λ₃‖ ^ 2`. -/
theorem augLag_HPrime_term_eq (H Λ₃ H' : Matrix.HermFrobenius k) (β₂ : ℝ) :
    β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 =
      (β₂ / 2) * ‖H' - (H - Λ₃)‖ ^ 2 - (β₂ / 2) * ‖Λ₃‖ ^ 2 := by
  rw [show H' - (H - Λ₃) = (H' - H) + Λ₃ by abel, norm_add_sq_real, real_inner_comm (H' - H) Λ₃]
  ring

/-- **Isolation of the `H'`-subproblem objective in `sdpAugLag`** (line 894 of `main_arxiv.tex`):
separating the `H'`-dependent terms of `sdpAugLag` yields `(β₂ / 2) * ‖H' - (H - Λ₃)‖ ^ 2` plus
a constant independent of `H'`. -/
theorem sdpAugLag_HPrime_eq {ι k₁ k₂ : Type*} [Fintype ι] [Fintype k₁] [Fintype k₂]
    (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ)
    (H H' : Matrix.HermFrobenius k₁) (M M' : Matrix.HermFrobenius k₂)
    (v₁ v₂ : ι → ℝ) :
    sdpAugLag B_meas C_meas Λ₁ Λ₂ Λ₃ Λ₄ β₁ β₂ H H' M M' v₁ v₂ =
      (β₂ / 2) * ‖H' - (H - Λ₃)‖ ^ 2 +
        ((H.toMatrix.trace).re + (M.toMatrix.trace).re +
          β₁ * ∑ l : ι, (Λ₁ l * (v₁ l - inner ℝ (B_meas l) H) +
            (1 / 2 : ℝ) * (v₁ l - inner ℝ (B_meas l) H) ^ 2) +
          β₁ * ∑ l : ι, (Λ₂ l * (v₂ l - inner ℝ (C_meas l) M) +
            (1 / 2 : ℝ) * (v₂ l - inner ℝ (C_meas l) M) ^ 2) -
          (β₂ / 2) * ‖Λ₃‖ ^ 2 +
          β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2) := by
  rw [sdpAugLag_def]
  linarith [augLag_HPrime_term_eq H Λ₃ H' β₂]

/-- **Optimality and uniqueness for the $H'$-subproblem (`sub:H`)**: `(H - Λ₃).posPart` is the
unique global minimizer of `H' ↦ (1 / 2) * ‖H' - (H - Λ₃)‖ ^ 2` over `ProperCone.hermPsdCone k`. -/
theorem isMinOn_sdpHPrimeSubproblem (H Λ₃ : Matrix.HermFrobenius k) :
    (ProperCone.hermPsdCone k).proj (H - Λ₃) = (H - Λ₃).posPart ∧
      IsMinOn (fun H' ↦ (1 / 2 : ℝ) * ‖H' - (H - Λ₃)‖ ^ 2)
        (ProperCone.hermPsdCone k : Set (Matrix.HermFrobenius k)) (H - Λ₃).posPart ∧
      ∀ H' ∈ ProperCone.hermPsdCone k,
        (1 / 2 : ℝ) * ‖H' - (H - Λ₃)‖ ^ 2 = (1 / 2 : ℝ) * ‖(H - Λ₃).posPart - (H - Λ₃)‖ ^ 2 →
          H' = (H - Λ₃).posPart :=
  ⟨ProperCone.hermPsdCone_proj_eq_posPart (H - Λ₃),
    ProperCone.isMinOn_half_norm_sq_posPart (H - Λ₃),
    fun _ hH' heq ↦ (ProperCone.half_norm_sq_sub_eq_iff_eq_posPart hH').mp heq⟩

/-- **Unitary eigendecomposition formula for the $H'$-subproblem (`sub:H`)**: whenever
`(H - Λ₃).toMatrix = U * diagonal (d · : ℂ) * Uᴴ`, the unique minimizer satisfies
`((H - Λ₃).posPart).toMatrix = U * diagonal (max (d ·) 0 : ℂ) * Uᴴ`. -/
theorem sdpHPrimeSubproblemSol_eq_unitary_mul_diagonal [DecidableEq k]
    (H Λ₃ : Matrix.HermFrobenius k) (U : Matrix.unitaryGroup k ℂ) (d : k → ℝ)
    (hspec : (H - Λ₃).toMatrix =
      (U : Matrix k k ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix k k ℂ)ᴴ) :
    (H - Λ₃).posPart.toMatrix =
      (U : Matrix k k ℂ) * Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) *
        (U : Matrix k k ℂ)ᴴ :=
  (H - Λ₃).posPart_toMatrix_eq_unitary_mul_diagonal U d hspec

/-- **Optimality and uniqueness for the repaired $M'$-subproblem (`sub:M`)**: `(M - Λ₄).posPart`
is the unique global minimizer of `M' ↦ (1 / 2) * ‖M' - (M - Λ₄)‖ ^ 2` over
`ProperCone.hermPsdCone k` (repaired from the paper's `Λ₃` copy-paste typo in lines 913/917). -/
theorem isMinOn_sdpMPrimeSubproblem (M Λ₄ : Matrix.HermFrobenius k) :
    (ProperCone.hermPsdCone k).proj (M - Λ₄) = (M - Λ₄).posPart ∧
      IsMinOn (fun M' ↦ (1 / 2 : ℝ) * ‖M' - (M - Λ₄)‖ ^ 2)
        (ProperCone.hermPsdCone k : Set (Matrix.HermFrobenius k)) (M - Λ₄).posPart ∧
      ∀ M' ∈ ProperCone.hermPsdCone k,
        (1 / 2 : ℝ) * ‖M' - (M - Λ₄)‖ ^ 2 = (1 / 2 : ℝ) * ‖(M - Λ₄).posPart - (M - Λ₄)‖ ^ 2 →
          M' = (M - Λ₄).posPart :=
  isMinOn_sdpHPrimeSubproblem M Λ₄

/-- **Unitary eigendecomposition formula for the repaired $M'$-subproblem (`sub:M`)**: whenever
`(M - Λ₄).toMatrix = U * diagonal (d · : ℂ) * Uᴴ`, the unique minimizer satisfies
`((M - Λ₄).posPart).toMatrix = U * diagonal (max (d ·) 0 : ℂ) * Uᴴ`. -/
theorem sdpMPrimeSubproblemSol_eq_unitary_mul_diagonal [DecidableEq k]
    (M Λ₄ : Matrix.HermFrobenius k) (U : Matrix.unitaryGroup k ℂ) (d : k → ℝ)
    (hspec : (M - Λ₄).toMatrix =
      (U : Matrix k k ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix k k ℂ)ᴴ) :
    (M - Λ₄).posPart.toMatrix =
      (U : Matrix k k ℂ) * Matrix.diagonal (fun i ↦ ((max (d i) 0 : ℝ) : ℂ)) *
        (U : Matrix k k ℂ)ᴴ :=
  sdpHPrimeSubproblemSol_eq_unitary_mul_diagonal M Λ₄ U d hspec

/-- **Erratum counterexample for the `\label{sub:M}` multiplier index (lines 913 & 917)**:
taking Hermitian matrices `M = I₁`, `Λ₃ = 0`, and `Λ₄ = 2 I₁` on `Fin 1`, the literal formula
`(M - Λ₃).posPart = I₁` gives objective `2 > 1/2` at `0 ∈ hermPsdCone (Fin 1)`, failing to
minimize the $M'$-subproblem `(1/2) * ‖M' - (M - Λ₄)‖ ^ 2`. -/
theorem erratum_sdp_MPrime_subproblem_counterexample :
    let M : Matrix.HermFrobenius (Fin 1) := hermOne (Fin 1)
    let Λ₃ : Matrix.HermFrobenius (Fin 1) := 0
    let Λ₄ : Matrix.HermFrobenius (Fin 1) := (2 : ℝ) • hermOne (Fin 1)
    (M - Λ₃).posPart = hermOne (Fin 1) ∧
      (1 / 2 : ℝ) * ‖(0 : Matrix.HermFrobenius (Fin 1)) - (M - Λ₄)‖ ^ 2 <
        (1 / 2 : ℝ) * ‖(M - Λ₃).posPart - (M - Λ₄)‖ ^ 2 ∧
      ¬ IsMinOn (fun M' ↦ (1 / 2 : ℝ) * ‖M' - (M - Λ₄)‖ ^ 2)
        (ProperCone.hermPsdCone (Fin 1) : Set (Matrix.HermFrobenius (Fin 1)))
        (M - Λ₃).posPart ∧
      (M - Λ₃).posPart ≠ (M - Λ₄).posPart := by
  intro M Λ₃ Λ₄
  have h1_psd : hermOne (Fin 1) ∈ ProperCone.hermPsdCone (Fin 1) := by
    rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermOne]
    exact Matrix.PosSemidef.one
  have hsub3 : M - Λ₃ = hermOne (Fin 1) := sub_zero _
  have hpos3 : (M - Λ₃).posPart = hermOne (Fin 1) := by
    rw [hsub3]
    exact Matrix.HermFrobenius.posPart_of_mem_hermPsdCone h1_psd
  have hsub4 : M - Λ₄ = -hermOne (Fin 1) := by
    dsimp only [M, Λ₄]; module
  have hnorm1 : ‖hermOne (Fin 1)‖ ^ 2 = 1 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq]; simp
  have hobj0 : (1 / 2 : ℝ) * ‖(0 : Matrix.HermFrobenius (Fin 1)) - (M - Λ₄)‖ ^ 2 = 1 / 2 := by
    rw [hsub4, zero_sub, neg_neg, hnorm1]; norm_num
  have hobj3 : (1 / 2 : ℝ) * ‖(M - Λ₃).posPart - (M - Λ₄)‖ ^ 2 = 2 := by
    rw [hpos3, hsub4, sub_neg_eq_add, ← two_smul ℝ (hermOne (Fin 1)), norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, hnorm1]; norm_num
  have hlt : (1 / 2 : ℝ) * ‖(0 : Matrix.HermFrobenius (Fin 1)) - (M - Λ₄)‖ ^ 2 <
      (1 / 2 : ℝ) * ‖(M - Λ₃).posPart - (M - Λ₄)‖ ^ 2 := by linarith
  have hnotmin : ¬ IsMinOn (fun M' ↦ (1 / 2 : ℝ) * ‖M' - (M - Λ₄)‖ ^ 2)
      (ProperCone.hermPsdCone (Fin 1) : Set (Matrix.HermFrobenius (Fin 1)))
      (M - Λ₃).posPart := by
    intro hmin
    have h0le := hmin (ProperCone.hermPsdCone (Fin 1)).zero_mem
    change (1 / 2 : ℝ) * ‖(M - Λ₃).posPart - (M - Λ₄)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖(0 : Matrix.HermFrobenius (Fin 1)) - (M - Λ₄)‖ ^ 2 at h0le
    linarith
  have hne : (M - Λ₃).posPart ≠ (M - Λ₄).posPart := by
    intro heq
    apply hnotmin
    rw [heq]
    exact (isMinOn_sdpMPrimeSubproblem M Λ₄).2.1
  exact ⟨hpos3, hlt, hnotmin, hne⟩

end PSDSubproblems

section VSubproblem
variable {ι k₁ k₂ : Type*} [Fintype ι] [Fintype k₁] [Fintype k₂]

/-- Coordinatewise 2-variable scalar objective at frequency `l` for the ADMM
`(v₁, v₂)`-subproblem (lines 921–922 of `main_arxiv.tex`). -/
noncomputable def sdpVSubproblemTerm (bVal cVal l₁ l₂ β₁ x y : ℝ) : ℝ :=
  β₁ * ((l₁ * (x - bVal) + (1 / 2 : ℝ) * (x - bVal) ^ 2) +
    (l₂ * (y - cVal) + (1 / 2 : ℝ) * (y - cVal) ^ 2))

lemma sdpVSubproblemTerm_def (bVal cVal l₁ l₂ β₁ x y : ℝ) :
    sdpVSubproblemTerm bVal cVal l₁ l₂ β₁ x y =
      β₁ * ((l₁ * (x - bVal) + (1 / 2 : ℝ) * (x - bVal) ^ 2) +
        (l₂ * (y - cVal) + (1 / 2 : ℝ) * (y - cVal) ^ 2)) := by rfl

/-- **Coordinatewise separability of the `(v₁, v₂)`-subproblem** (lines 921–922 of
`main_arxiv.tex`): `sdpAugLag` decomposes as a sum over `l : ι` of independent 2-variable scalar
objectives `sdpVSubproblemTerm` depending only on `(v₁ l, v₂ l)`, plus a constant independent of
`(v₁, v₂)`, while the constraint `(v₁, v₂) ∈ hyperbolicSet fBar` decouples across `l : ι`. -/
theorem sdpVSubproblem_separable
    (B_meas : ι → Matrix.HermFrobenius k₁) (C_meas : ι → Matrix.HermFrobenius k₂)
    (Λ₁ Λ₂ : ι → ℝ) (Λ₃ : Matrix.HermFrobenius k₁) (Λ₄ : Matrix.HermFrobenius k₂)
    (β₁ β₂ : ℝ)
    (H H' : Matrix.HermFrobenius k₁) (M M' : Matrix.HermFrobenius k₂)
    (v₁ v₂ : ι → ℝ) :
    sdpAugLag B_meas C_meas Λ₁ Λ₂ Λ₃ Λ₄ β₁ β₂ H H' M M' v₁ v₂ =
      (∑ l : ι, sdpVSubproblemTerm (inner ℝ (B_meas l) H) (inner ℝ (C_meas l) M)
        (Λ₁ l) (Λ₂ l) β₁ (v₁ l) (v₂ l)) +
        ((H.toMatrix.trace).re + (M.toMatrix.trace).re +
          β₂ * inner ℝ Λ₃ (H' - H) + (β₂ / 2) * ‖H' - H‖ ^ 2 +
          β₂ * inner ℝ Λ₄ (M' - M) + (β₂ / 2) * ‖M' - M‖ ^ 2) := by
  rw [sdpAugLag_def]
  simp only [sdpVSubproblemTerm_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring

end VSubproblem

section DualUpdates
variable {k : Type*}

/-- Matrix-level ADMM dual multiplier update $\Lambda \leftarrow \Lambda + X' - X$
(lines 930–931 of `main_arxiv.tex`). -/
def admmDualUpdate (Λ X' X : Matrix k k ℂ) : Matrix k k ℂ := Λ + X' - X

lemma admmDualUpdate_def (Λ X' X : Matrix k k ℂ) :
    admmDualUpdate Λ X' X = Λ + X' - X := by rfl

/-- Single-step Hermitian preservation of `Papers.arxiv_2211_06619.admmDualUpdate`. -/
theorem isHermitian_admmDualUpdate {Λ X' X : Matrix k k ℂ}
    (hΛ : Λ.IsHermitian) (hX' : X'.IsHermitian) (hX : X.IsHermitian) :
    (admmDualUpdate Λ X' X).IsHermitian :=
  (hΛ.add hX').sub hX

/-- **Inductive Hermitian preservation of ADMM dual multipliers** (line 896 of `main_arxiv.tex`):
if `Λ 0` is Hermitian and every iterate satisfies `Λ (t + 1) = admmDualUpdate (Λ t) (X' t) (X t)`
with Hermitian `X' t, X t`, then `Λ t` is Hermitian for all `t : ℕ`. -/
theorem isHermitian_admmDualSeq {Λ X' X : ℕ → Matrix k k ℂ}
    (h0 : (Λ 0).IsHermitian)
    (hstep : ∀ t, Λ (t + 1) = admmDualUpdate (Λ t) (X' t) (X t))
    (hX' : ∀ t, (X' t).IsHermitian) (hX : ∀ t, (X t).IsHermitian) :
    ∀ t, (Λ t).IsHermitian := by
  intro t; induction t with
  | zero => exact h0
  | succ t ih => rw [hstep t]; exact isHermitian_admmDualUpdate ih (hX' t) (hX t)

end DualUpdates

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses
/-- **Concrete strictly complex subspace convolutional PR lifting witness** on `n = 2`,
`k₁ = Fin 1`, `k₂ = Fin 1` (`B = [1, i]ᵀ`, `C = [1, 1]ᵀ`, `h = [1]`, `m = [1]`): verifies
`fCov(0) = 4`, `fCov(1) = 0`, strict disagreement with the `1 / √2` factor in `eq:convex_template`,
and feasibility of `(h h^*, m m^*)` in `sdpFeasibleSet` with objective `2`. -/
theorem subspaceConvPRWitness_lift_and_feasible :
    let B : Matrix (ZMod 2) (Fin 1) ℂ := Matrix.of fun t _ ↦ if t = 0 then (1 : ℂ) else Complex.I
    let C : Matrix (ZMod 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
    let h : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    let m : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    let fCov : ZMod 2 → ℝ := fun l ↦
      ‖ZMod.unitaryDFT 2 (WithLp.toLp 2 (ZMod.cyclicConv (B *ᵥ h.ofLp) (C *ᵥ m.ofLp))) l‖ ^ 2
    fCov 0 = 4 ∧ fCov 1 = 0 ∧
      fCov 0 ≠ (1 / Real.sqrt 2) *
        ‖(dftSubspaceMatrix B *ᵥ h.ofLp) 0 * (dftSubspaceMatrix C *ᵥ m.ofLp) 0‖ ^ 2 ∧
      (Matrix.HermFrobenius.outerSelf h, Matrix.HermFrobenius.outerSelf m) ∈
        sdpFeasibleSet (fun l ↦ rankOneMeas (bRow B l)) (fun l ↦ rankOneMeas (bRow C l))
          (fun l ↦ (2 : ℝ) * fCov l) ∧
      sdpObj (Matrix.HermFrobenius.outerSelf h, Matrix.HermFrobenius.outerSelf m) = 2 := by
  intro B C h m fCov
  have hhalf : ZMod.stdAddChar (1 : ZMod 2) = -1 :=
    ZMod.stdAddChar_half_period (L := 2) (h := 1) rfl
  have h2sum (g : ZMod 2 → ℂ) : ∑ j : ZMod 2, g j = g 0 + g 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hB0 : (dftSubspaceMatrix B *ᵥ h.ofLp) 0 = 1 + Complex.I := by
    rw [dftSubspaceMatrix_mulVec_eq_dft, ZMod.dft_apply, h2sum]
    simp [B, h, Matrix.mulVec, dotProduct]
  have hC0 : (dftSubspaceMatrix C *ᵥ m.ofLp) 0 = 2 := by
    rw [dftSubspaceMatrix_mulVec_eq_dft, ZMod.dft_apply, h2sum]
    have hm0 : m.ofLp 0 = 1 := by simp [m]
    simp only [C, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.of_apply, hm0, mul_one, mul_zero, neg_zero,
      AddChar.map_zero_eq_one, one_smul]; norm_num
  have hC1 : (dftSubspaceMatrix C *ᵥ m.ofLp) 1 = 0 := by
    rw [dftSubspaceMatrix_mulVec_eq_dft, ZMod.dft_apply, h2sum]
    simp [show -(1 : ZMod 2) = 1 by decide, hhalf, C, m, Matrix.mulVec, dotProduct]
  have hnorm_prod0 :
      ‖(dftSubspaceMatrix B *ᵥ h.ofLp) 0 * (dftSubspaceMatrix C *ᵥ m.ofLp) 0‖ ^ 2 = 8 := by
    rw [hB0, hC0, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; norm_num
  have hfCov0 : fCov 0 = 4 := by
    dsimp only [fCov]; rw [convPR_template_eq_lift, hnorm_prod0]; norm_num
  have hfCov1 : fCov 1 = 0 := by
    dsimp only [fCov]; rw [convPR_template_eq_lift, hC1, mul_zero, norm_zero]; norm_num
  have hdisc : fCov 0 ≠ (1 / Real.sqrt 2) *
      ‖(dftSubspaceMatrix B *ᵥ h.ofLp) 0 * (dftSubspaceMatrix C *ᵥ m.ofLp) 0‖ ^ 2 := by
    rw [hfCov0, hnorm_prod0]; intro heq
    linarith [convPR_template_factor_discrepancy (N := 2) le_rfl]
  have hobj : sdpObj (Matrix.HermFrobenius.outerSelf h, Matrix.HermFrobenius.outerSelf m) = 2 := by
    rw [sdpObj_outerSelf, EuclideanSpace.norm_sq_eq]
    have hh0 : h.ofLp 0 = 1 := by simp [h]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hh0, norm_one,
      one_pow]; norm_num
  exact ⟨hfCov0, hfCov1, hdisc, by simpa [fCov] using rankOne_mem_sdpFeasibleSet B C h m, hobj⟩

/-- **Concrete strictly complex `Fin 2` witness for the $H'$-subproblem (`sub:H`)**: when
`H - Λ₃` equals the Pauli-$Y$ matrix `ProperCone.pauliYHerm`, the unique global minimizer over
`ProperCone.hermPsdCone (Fin 2)` has exact entries `1 / 2, -I / 2; I / 2, 1 / 2` and optimal
objective value `1 / 2`. -/
theorem pauliY_sdpHPrimeSubproblem_witness :
    let H : Matrix.HermFrobenius (Fin 2) := ProperCone.pauliYHerm
    let Λ₃ : Matrix.HermFrobenius (Fin 2) := 0
    IsMinOn (fun H' ↦ (1 / 2 : ℝ) * ‖H' - (H - Λ₃)‖ ^ 2)
      (ProperCone.hermPsdCone (Fin 2) : Set (Matrix.HermFrobenius (Fin 2)))
      (H - Λ₃).posPart ∧
    (H - Λ₃).posPart.toMatrix =
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (1 / 2 : ℂ)
        | 0, 1 => -Complex.I / 2
        | 1, 0 => Complex.I / 2
        | 1, 1 => (1 / 2 : ℂ)) ∧
    (1 / 2 : ℝ) * ‖(H - Λ₃).posPart - (H - Λ₃)‖ ^ 2 = 1 / 2 := by
  intro H Λ₃; have hsub : H - Λ₃ = ProperCone.pauliYHerm := sub_zero _
  refine ⟨(isMinOn_sdpHPrimeSubproblem H Λ₃).2.1,
    by rw [hsub]; exact ProperCone.toMatrix_posPart_pauliYHerm, ?_⟩
  rw [hsub, norm_sub_rev, ← ProperCone.hermPsdCone_proj_eq_posPart,
    ProperCone.norm_sub_hermPsdCone_proj_pauliYHerm]; norm_num

end Witnesses

end Papers.arxiv_2211_06619

