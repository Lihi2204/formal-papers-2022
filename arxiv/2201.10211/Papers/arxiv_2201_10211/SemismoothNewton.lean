module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2201_10211.ProximalMultiplier

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling

/-!
# Semismooth Newton Reformulation, Clarke Subdifferentials, and Line-Search Globalization

This module formalizes under standard Lean axioms the semismooth Newton (`SSN`) inner-loop
reformulation for the primal-dual proximal method of multipliers (`PD-PMM`) subproblem:
the rescaled $\ell_1$ proximal identity, the nonsmooth natural map
$\widehat{F}_{\beta_k, \rho_k, \zeta_k}(x, y)$ and its root equivalence with the subproblem
optimality multifunction, exact coordinatewise Clarke subdifferentials of extended box projections
and scalar soft-thresholding (together with the singleton-box counterexample), the Clarke SSN
matrix bundle $\mathscr{M}_{k_j}$ and Bouligand/Clarke membership of the active-set diagonal
choices, the smooth, composite, and squared-norm primal-dual merit functions, and the inexact
Krylov–Armijo `SSN` algorithm with strict merit decrease and intended-domain witnesses.

## Main declarations

- **Rescaled proximal map & natural map**: `proximalOp_zeta_l1RegEReal_eq_softThreshold`,
  `ssnAuxPoint`, `ssnNaturalMap`, `ssnNaturalMap_eq_proximalOp`, `ssnNaturalMap_eq_zero_iff`,
  `ssnNaturalMap_eq_zero_iff_isMinOn`, `existsUnique_ssnNaturalMap_eq_zero`.
- **Coordinatewise Clarke subdifferentials & singleton-box counterexample**:
  `clarkeSubdiff_extendedScalarBoxProj_of_lt`, `clarkeSubdiff_extendedScalarBoxProj_eq`,
  `erratum_clarkeSubdiff_proj_singleton_box`, `scalarSoftThreshold`,
  `scalarSoftThreshold_eq_sub_extendedScalarBoxProj`, `clarkeSubdiff_scalarSoftThreshold`.
- **Clarke SSN matrix bundle & active-set diagonal selections**: `ssnClarkeMatrix`,
  `ssnClarkeMatrixSet`, `diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj`,
  `hessian_choice_mem_clarkeJacobian_pmmResidual`, `diag_prox_mem_clarkeJacobian_softThreshold`,
  `ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet`, `nonempty_ssnClarkeMatrixSet`.
- **Primal-dual merit functions & Algorithm `SSN`**: `ssnSmoothMerit`,
  `hasGradientAt_ssnSmoothMerit`, `ssnCompMerit`,
  `isMinOn_ssnCompMerit_iff_zero_mem_pmmSubproblemMap`, `ssnNormMerit`, `ssnNormMerit_eq_zero_iff`,
  `pairToSumVec`, `ssn_saddle_form_eq_iff`, `IsSSNStep`, `IsSSNStep.ssnNormMerit_lt`,
  `isSSNStep_self_of_zero_mem_pmmSubproblemMap`, `IsSSNTrajectory`,
  `IsSSNTrajectory.ssnNormMerit_antitone`, `exists_stationary_isSSNTrajectory`,
  `exists_nontrivial_isSSNStep_witness`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
- Section 3 (`(3.1)`–`(3.3)`): `proximalOp_zeta_l1RegEReal_eq_softThreshold`,
  `ssnAuxPoint`, `ssnNaturalMap`, `ssnNaturalMap_eq_zero_iff`, `ssnClarkeMatrix`,
  `ssnClarkeMatrixSet`.
- Section 3 (coordinatewise Clarke subdifferentials):
  `clarkeSubdiff_extendedScalarBoxProj_of_lt`, `clarkeSubdiff_extendedScalarBoxProj_eq`,
  `erratum_clarkeSubdiff_proj_singleton_box`, `scalarSoftThreshold`,
  `clarkeSubdiff_scalarSoftThreshold`.
- Section 3 (`(3.4)` & Algorithm `SSN`): `ssnSmoothMerit`, `ssnCompMerit`,
  `isMinOn_ssnCompMerit_iff_zero_mem_pmmSubproblemMap`, `ssnNormMerit`, `pairToSumVec`,
  `IsSSNStep`, `IsSSNStep.ssnNormMerit_lt`, `IsSSNTrajectory` (see `README.md` for the Krylov
  tolerance disclosure).
- Section 3.1 (`(3.5)`–`(3.7)`):
  `diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj`,
  `hessian_choice_mem_clarkeJacobian_pmmResidual`, `diag_prox_mem_clarkeJacobian_softThreshold`,
  `ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet`, `nonempty_ssnClarkeMatrixSet`,
  `ssn_saddle_form_eq_iff`.
-/

@[expose] public section

open BoxProjection Filter Matrix Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2201_10211

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SqMat " n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "Mat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ
local notation "boxProj" => extendedEuclideanBoxProj

/-! ### Rescaled $\ell_1$ Proximal Formula, Natural Map `(3.1)`, and Optimality Equivalence -/

section NaturalMapAndOptimality

variable {n m : ℕ}

/-- Scalar-multiplied proximal formula
$\mathbf{prox}_{\zeta g}(w) = \mathrm{softThreshold}(D, \zeta, w)$ for positive semidefinite
diagonal `D` and `0 < ζ`, matching the unit-step proximal operator of $\zeta g$. -/
theorem proximalOp_zeta_l1RegEReal_eq_softThreshold {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {ζ : ℝ} (hζ : 0 < ζ) (w : Euc n) :
    proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1 w = softThreshold D ζ w := by
  rw [proximalOp_coe_mul (l1RegEReal D) hζ zero_lt_one w, one_mul,
    proximalOp_l1RegEReal_eq_softThreshold hD_psd hD_diag hζ w]

/-- Auxiliary forward-gradient point $\widehat{u}_{k_j} = x - \zeta r_{\beta, \rho}(x, y)$
appearing inside the proximal operator of the SSN natural map. -/
noncomputable def ssnAuxPoint (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : Euc n :=
  x - ζ • pmmResidual c Q l u A ρ β xk zk x y

theorem ssnAuxPoint_def (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnAuxPoint c Q l u A ρ β ζ xk zk x y = x - ζ • pmmResidual c Q l u A ρ β xk zk x y := rfl
@[simp, grind =] theorem ssnAuxPoint_apply (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : Fin n) :
    ssnAuxPoint c Q l u A ρ β ζ xk zk x y i =
      x i - ζ * pmmResidual c Q l u A ρ β xk zk x y i := rfl

/-- Nonsmooth primal-dual natural map $\widehat{F}_{\beta_k, \rho_k, \zeta_k}(x, y)$ reformulating
the `PD-PMM` subproblem optimality conditions as a system of $(n + m)$ equations. -/
noncomputable def ssnNaturalMap (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    PrimalDualPair n m :=
  mkPair (x - softThreshold D ζ (ssnAuxPoint c Q l u A ρ β ζ xk zk x y))
    (ζ • (A.toEuclideanLin x + β⁻¹ • (y - yk) - b))

theorem ssnNaturalMap_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y =
      mkPair (x - softThreshold D ζ (ssnAuxPoint c Q l u A ρ β ζ xk zk x y))
        (ζ • (A.toEuclideanLin x + β⁻¹ • (y - yk) - b)) := rfl
@[simp, grind =] theorem pairX_ssnNaturalMap (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    pairX (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) =
      x - softThreshold D ζ (ssnAuxPoint c Q l u A ρ β ζ xk zk x y) := rfl
@[simp, grind =] theorem pairY_ssnNaturalMap (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    pairY (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) =
      ζ • (A.toEuclideanLin x + β⁻¹ • (y - yk) - b) := rfl

/-- Representation of `ssnNaturalMap` directly in terms of
`proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1` when `D` is positive semidefinite and
diagonal and `0 < ζ`. -/
theorem ssnNaturalMap_eq_proximalOp (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y =
      mkPair (x - proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1
          (x - ζ • pmmResidual c Q l u A ρ β xk zk x y))
        (ζ • (A.toEuclideanLin x + β⁻¹ • (y - yk) - b)) := by
  rw [ssnNaturalMap_def, ssnAuxPoint_def,
    proximalOp_zeta_l1RegEReal_eq_softThreshold hD_psd hD_diag hζ]

/-- **Natural map root equivalence**: for positive semidefinite diagonal `D` and `0 < ζ`,
$\widehat{F}_{\beta, \rho, \zeta}(x, y) = 0$ holds if and only if
$(0, 0) \in F_{\beta, \rho}(x, y)$. -/
theorem ssnNaturalMap_eq_zero_iff (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y = 0 ↔
      (0 : PrimalDualPair n m) ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair x y) := by
  rw [ssnNaturalMap_def, ← mkPair_zero, mkPair_inj, mem_pmmSubproblemMap_iff]
  simp only [pairX_mkPair, pairY_mkPair, zero_sub]
  refine and_congr ?_ (by rw [smul_eq_zero_iff_right hζ.ne', eq_comm])
  rw [sub_eq_zero, eq_softThreshold_iff_mem_subdifferential hD_psd hD_diag hζ, ssnAuxPoint_def,
    show x - ζ • pmmResidual c Q l u A ρ β xk zk x y - x =
      -(ζ • pmmResidual c Q l u A ρ β xk zk x y) by abel,
    smul_neg, smul_smul, one_div_mul_cancel hζ.ne', one_smul]

/-- Equivalence between $\widehat{F}_{\beta, \rho, \zeta}(x, y) = 0$ and global optimality of `x`
for `pmmSubproblemObj` paired with $y = y_k - \beta(A x - b)$. -/
theorem ssnNaturalMap_eq_zero_iff_isMinOn (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    {D : SqMat n} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {ρ β ζ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (hζ : 0 < ζ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y = 0 ↔
      IsMinOn (pmmSubproblemObj c Q D l u A b ρ β xk yk zk) Set.univ x ∧
        y = yk - β • (A.toEuclideanLin x - b) :=
  (ssnNaturalMap_eq_zero_iff c Q hD_psd hD_diag l u A b ρ β hζ xk yk zk x y).trans
    (zero_mem_pmmSubproblemMap_iff c hQ D hBox A b hβ hρ xk yk zk x y)

/-- Unique solvability of the nonsmooth equation $\widehat{F}_{\beta, \rho, \zeta}(x, y) = 0$ for
`Q.PosSemidef`, `D.PosSemidef`, `D.IsDiag`, `IsExtendedBox l u`, `0 < β`, `0 < ρ`, and `0 < ζ`. -/
theorem existsUnique_ssnNaturalMap_eq_zero (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    {D : SqMat n} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {ρ β ζ : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (hζ : 0 < ζ) (xk : Euc n) (yk : Euc m) (zk : Euc n) :
    ∃! p : PrimalDualPair n m,
      ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk (pairX p) (pairY p) = 0 := by
  obtain ⟨pStar, hpStar, huniq⟩ :=
    existsUnique_zero_mem_pmmSubproblemMap c hQ D hBox A b hβ hρ xk yk zk
  refine ⟨pStar, ?_, fun p hp ↦ huniq p ?_⟩
  · dsimp only; rwa [ssnNaturalMap_eq_zero_iff c Q hD_psd hD_diag l u A b ρ β hζ, mkPair_eta]
  · rw [← mkPair_eta p]
    exact (ssnNaturalMap_eq_zero_iff c Q hD_psd hD_diag l u A b ρ β hζ
      xk yk zk (pairX p) (pairY p)).mp hp

end NaturalMapAndOptimality

/-! ### Coordinatewise Clarke Subdifferentials of Box Projection and Soft-Thresholding -/

section CoordinatewiseClarkeSubdifferentials

private lemma posSemidef_diagonal_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine ⟨by ext i j; by_cases h : i = j; · { subst h; simp }; · simp [h, Ne.symm h], fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Matrix.diagonal d i j * xj) =
      x.sum fun i xi ↦ d i * (xi * xi) := by
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hx0; simp [hx0]
  rw [hsum]; exact Finsupp.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (mul_self_nonneg (x i))

private lemma posSemidef_one {n : ℕ} : (1 : SqMat n).PosSemidef := by
  rw [← Matrix.diagonal_one]; exact posSemidef_diagonal_of_nonneg fun _ ↦ zero_le_one

private lemma posSemidef_zero {n : ℕ} : (0 : SqMat n).PosSemidef := by
  rw [← Matrix.diagonal_zero]; exact posSemidef_diagonal_of_nonneg fun _ ↦ le_rfl

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma inv_nat_add_one_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity

private lemma tendsto_min_inv_nat_add_one {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ min (δ / 2) ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have hcont : Continuous (fun b : ℝ ↦ min (δ / 2) b) := continuous_const.min continuous_id
  simpa [min_eq_right (half_pos hδ).le, Function.comp_def] using
    (hcont.tendsto 0).comp tendsto_inv_nat_add_one

private lemma convexHull_zero_id_clm :
    convexHull ℝ ({0, ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) =
      (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1 := by
  let φ : ℝ →ₗ[ℝ] (ℝ →L[ℝ] ℝ) := LinearMap.smulRight LinearMap.id (ContinuousLinearMap.id ℝ ℝ)
  change convexHull ℝ _ = φ '' Set.Icc 0 1
  rw [show ({0, ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) = φ '' {0, 1} by ext; simp [φ],
    ← φ.image_convexHull, convexHull_pair, segment_eq_Icc zero_le_one]

private lemma bouligandJacobian_piecewise_kink {f : ℝ → ℝ} {w δ d₁ d₂ : ℝ} (hδ : 0 < δ)
    (hnd : ¬ DifferentiableAt ℝ f w)
    (h₁ : ∀ t ∈ Set.Ioo (w - δ) w, HasDerivAt f d₁ t)
    (h₂ : ∀ t ∈ Set.Ioo w (w + δ), HasDerivAt f d₂ t) :
    bouligandJacobian f w =
      {d₁ • ContinuousLinearMap.id ℝ ℝ, d₂ • ContinuousLinearMap.id ℝ ℝ} := by
  have hfderiv {t d : ℝ} (hd : HasDerivAt f d t) :
      fderiv ℝ f t = d • ContinuousLinearMap.id ℝ ℝ := by
    ext; simpa [fderiv_apply_one_eq_deriv] using hd.deriv
  ext M; simp only [mem_bouligandJacobian_iff, mem_insert_iff, mem_singleton_iff]; constructor
  · rintro ⟨u, hux, hud, huf⟩
    refine (isClosed_singleton.union isClosed_singleton).mem_of_tendsto huf ?_
    filter_upwards [hux.eventually
      (Ioo_mem_nhds (a := w - δ) (b := w + δ) (by linarith) (by linarith))] with k hk
    rcases lt_or_gt_of_ne (fun heq : u k = w ↦ hnd (heq ▸ hud k)) with hlt | hgt
    · left; exact hfderiv (h₁ (u k) ⟨hk.1, hlt⟩)
    · right; exact hfderiv (h₂ (u k) ⟨hgt, hk.2⟩)
  · let step (k : ℕ) : ℝ := min (δ / 2) ((k : ℝ) + 1)⁻¹
    have hstep_mem (k : ℕ) : 0 < step k ∧ step k < δ :=
      ⟨lt_min (half_pos hδ) (inv_nat_add_one_pos k), (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    rintro (rfl | rfl)
    · have hm (k : ℕ) : w - step k ∈ Set.Ioo (w - δ) w :=
        ⟨by linarith [(hstep_mem k).2], by linarith [(hstep_mem k).1]⟩
      exact ⟨fun k ↦ w - step k,
        by simpa [step] using tendsto_const_nhds.sub (tendsto_min_inv_nat_add_one hδ),
        fun k ↦ (h₁ _ (hm k)).differentiableAt,
        tendsto_const_nhds.congr fun k ↦ (hfderiv (h₁ _ (hm k))).symm⟩
    · have hm (k : ℕ) : w + step k ∈ Set.Ioo w (w + δ) :=
        ⟨by linarith [(hstep_mem k).1], by linarith [(hstep_mem k).2]⟩
      exact ⟨fun k ↦ w + step k,
        by simpa [step] using tendsto_const_nhds.add (tendsto_min_inv_nat_add_one hδ),
        fun k ↦ (h₂ _ (hm k)).differentiableAt,
        tendsto_const_nhds.congr fun k ↦ (hfderiv (h₂ _ (hm k))).symm⟩

private lemma clarkeJacobian_extendedScalarBoxProj_eq (a b : EReal) (w : ℝ) :
    clarkeJacobian (extendedScalarBoxProj a b) w = clarkeSubdiff (extendedScalarBoxProj a b) w :=
  clarkeJacobian_eq_clarkeSubdiff ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [Real.norm_eq_abs] using abs_extendedScalarBoxProj_sub_le a b y z⟩

private lemma eventuallyEq_id_extendedScalarBoxProj_of_interior {a b : EReal} {w : ℝ}
    (hw : a < (w : EReal) ∧ (w : EReal) < b) :
    extendedScalarBoxProj a b =ᶠ[𝓝 w] id := by
  filter_upwards [((isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)).mem_nhds hw] with t ht
  exact extendedScalarBoxProj_eq_self ⟨ht.1.le, ht.2.le⟩

private lemma exists_eventuallyEq_const_extendedScalarBoxProj_of_notMem {a b : EReal}
    (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥) {w : ℝ} (hw : w ∉ extendedScalarInterval a b) :
    ∃ c : ℝ, extendedScalarBoxProj a b =ᶠ[𝓝 w] fun _ ↦ c := by
  rw [mem_extendedScalarInterval_iff, not_and_or, not_le, not_le] at hw
  rcases hw with hlt_a | hgt_b
  · cases a with
    | top => exact (ha rfl).elim
    | bot => exact (not_lt_bot hlt_a).elim
    | coe r =>
      refine ⟨r, ?_⟩
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds
        (EReal.coe_lt_coe_iff.mp hlt_a)] with t htr
      have htr' : t < r := htr
      cases b with
      | bot => exact (hb rfl).elim
      | top => exact max_eq_right htr'.le
      | coe s =>
        rw [extendedScalarBoxProj_coe_coe,
          min_eq_left (htr'.le.trans (EReal.coe_le_coe_iff.mp hab)), max_eq_right htr'.le]
  · cases b with
    | bot => exact (hb rfl).elim
    | top => exact (not_top_lt hgt_b).elim
    | coe s =>
      refine ⟨s, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds
        (EReal.coe_lt_coe_iff.mp hgt_b)] with t hst
      have hst' : s < t := hst
      cases a with
      | top => exact (ha rfl).elim
      | bot => exact min_eq_right hst'.le
      | coe r =>
        rw [extendedScalarBoxProj_coe_coe, min_eq_right hst'.le,
          max_eq_left (EReal.coe_le_coe_iff.mp hab)]

private lemma hasDerivAt_extendedScalarBoxProj_of_interior {a b : EReal} {t : ℝ}
    (ht : a < (t : EReal) ∧ (t : EReal) < b) :
    HasDerivAt (extendedScalarBoxProj a b) 1 t :=
  (hasDerivAt_id t).congr_of_eventuallyEq (eventuallyEq_id_extendedScalarBoxProj_of_interior ht)

private lemma hasDerivAt_extendedScalarBoxProj_of_notMem {a b : EReal}
    (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥) {t : ℝ} (ht : t ∉ extendedScalarInterval a b) :
    HasDerivAt (extendedScalarBoxProj a b) 0 t := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_extendedScalarBoxProj_of_notMem hab ha hb ht
  exact (hasDerivAt_const t c).congr_of_eventuallyEq hc

/-- At any strictly interior scalar point `a < w < b`, the Clarke subdifferential of
`extendedScalarBoxProj a b` is `{id}` (`{1}`). -/
theorem clarkeSubdiff_extendedScalarBoxProj_of_interior {a b : EReal} {w : ℝ}
    (hw : a < (w : EReal) ∧ (w : EReal) < b) :
    clarkeSubdiff (extendedScalarBoxProj a b) w = {ContinuousLinearMap.id ℝ ℝ} := by
  rw [← clarkeJacobian_extendedScalarBoxProj_eq, clarkeJacobian_def,
    bouligandJacobian_congr (eventuallyEq_id_extendedScalarBoxProj_of_interior hw),
    (hasStrictFDerivAt_id w).bouligandJacobian_eq_singleton, convexHull_singleton]

/-- Outside `[a, b]` (with `a ≤ b`, `a ≠ ⊤`, `b ≠ ⊥`), the Clarke subdifferential of
`extendedScalarBoxProj a b` is `{0}`. -/
theorem clarkeSubdiff_extendedScalarBoxProj_of_notMem {a b : EReal}
    (hab : a ≤ b) (ha : a ≠ ⊤) (hb : b ≠ ⊥) {w : ℝ} (hw : w ∉ extendedScalarInterval a b) :
    clarkeSubdiff (extendedScalarBoxProj a b) w = {0} := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_extendedScalarBoxProj_of_notMem hab ha hb hw
  rw [← clarkeJacobian_extendedScalarBoxProj_eq, clarkeJacobian_def,
    bouligandJacobian_congr hc, (hasStrictFDerivAt_const c w).bouligandJacobian_eq_singleton,
    convexHull_singleton]

/-- At a finite endpoint `w = a` or `w = b` of a non-singleton interval `a < b`, the Clarke
subdifferential of `extendedScalarBoxProj a b` is `[0, 1] • id`. -/
theorem clarkeSubdiff_extendedScalarBoxProj_of_endpoint {a b : EReal} (hab : a < b) {w : ℝ}
    (hw : (w : EReal) = a ∨ (w : EReal) = b) :
    clarkeSubdiff (extendedScalarBoxProj a b) w =
      (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1 := by
  have ha : a ≠ ⊤ := fun h ↦ not_top_lt (h ▸ hab)
  have hb : b ≠ ⊥ := fun h ↦ not_lt_bot (h ▸ hab)
  rw [← clarkeJacobian_extendedScalarBoxProj_eq, clarkeJacobian_def, ← convexHull_zero_id_clm]
  congr 1; rcases hw with hwa | hwb
  · have hwb_lt : (w : EReal) < b := by rwa [hwa]
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ((w + δ : ℝ) : EReal) ≤ b := by
      cases b with
      | bot => exact (hb rfl).elim
      | top => exact ⟨1, one_pos, le_top⟩
      | coe s =>
        exact ⟨s - w, sub_pos.mpr (EReal.coe_lt_coe_iff.mp hwb_lt),
          EReal.coe_le_coe_iff.mpr (by linarith)⟩
    simpa using bouligandJacobian_piecewise_kink hδ
      (not_differentiableAt_extendedScalarBoxProj_left hwa.symm hwb_lt)
      (fun t ht ↦ hasDerivAt_extendedScalarBoxProj_of_notMem hab.le ha hb fun hm ↦
        not_lt_of_ge (EReal.coe_le_coe_iff.mp (hwa ▸ hm.1)) ht.2)
      (fun t ht ↦ hasDerivAt_extendedScalarBoxProj_of_interior
        ⟨hwa ▸ EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hδb⟩)
  · have haw_lt : a < (w : EReal) := by rwa [hwb]
    obtain ⟨δ, hδ, haδ⟩ : ∃ δ > 0, a ≤ ((w - δ : ℝ) : EReal) := by
      cases a with
      | top => exact (ha rfl).elim
      | bot => exact ⟨1, one_pos, bot_le⟩
      | coe r =>
        exact ⟨w - r, sub_pos.mpr (EReal.coe_lt_coe_iff.mp haw_lt),
          EReal.coe_le_coe_iff.mpr (by linarith)⟩
    simpa [Set.pair_comm] using bouligandJacobian_piecewise_kink hδ
      (not_differentiableAt_extendedScalarBoxProj_right hwb.symm haw_lt)
      (fun t ht ↦ hasDerivAt_extendedScalarBoxProj_of_interior
        ⟨haδ.trans_lt (EReal.coe_lt_coe_iff.mpr ht.1), hwb ▸ EReal.coe_lt_coe_iff.mpr ht.2⟩)
      (fun t ht ↦ hasDerivAt_extendedScalarBoxProj_of_notMem hab.le ha hb fun hm ↦
        not_lt_of_ge (EReal.coe_le_coe_iff.mp (hwb ▸ hm.2)) ht.1)

/-- **Repaired Clarke subdifferential of scalar box projection (`a < b`)**:
for any extended-real bounds `a < b` and scalar `w : ℝ`, `{id}` on `a < w < b`, `{0}` outside
`extendedScalarInterval a b`, and `[0, 1] • id` at active finite endpoints `w ∈ {a, b}`. -/
theorem clarkeSubdiff_extendedScalarBoxProj_of_lt {a b : EReal} (hab : a < b) (w : ℝ) :
    ((a < (w : EReal) ∧ (w : EReal) < b) →
      clarkeSubdiff (extendedScalarBoxProj a b) w = {ContinuousLinearMap.id ℝ ℝ}) ∧
    (w ∉ extendedScalarInterval a b →
      clarkeSubdiff (extendedScalarBoxProj a b) w = {0}) ∧
    ((w ∈ extendedScalarInterval a b ∧ ((w : EReal) = a ∨ (w : EReal) = b)) →
      clarkeSubdiff (extendedScalarBoxProj a b) w =
        (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1) :=
  ⟨clarkeSubdiff_extendedScalarBoxProj_of_interior,
    clarkeSubdiff_extendedScalarBoxProj_of_notMem hab.le
      (fun h ↦ not_top_lt (h ▸ hab)) (fun h ↦ not_lt_bot (h ▸ hab)),
    fun ⟨_, hend⟩ ↦ clarkeSubdiff_extendedScalarBoxProj_of_endpoint hab hend⟩

/-- **Singleton-box Clarke subdifferential**: when `a = b = (r : EReal)`,
`clarkeSubdiff (extendedScalarBoxProj r r) w = {0}`, which strictly differs from `[0, 1] • id`. -/
theorem clarkeSubdiff_extendedScalarBoxProj_eq (r w : ℝ) :
    clarkeSubdiff (extendedScalarBoxProj (r : EReal) (r : EReal)) w = {0} ∧
      clarkeSubdiff (extendedScalarBoxProj (r : EReal) (r : EReal)) w ≠
        (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1 := by
  have hconst : extendedScalarBoxProj (r : EReal) (r : EReal) = fun _ ↦ r := by
    ext t; simp [extendedScalarBoxProj_coe_coe]
  have heq : clarkeSubdiff (extendedScalarBoxProj (r : EReal) (r : EReal)) w = {0} := by
    rw [← clarkeJacobian_extendedScalarBoxProj_eq, clarkeJacobian_def, hconst,
      (hasStrictFDerivAt_const r w).bouligandJacobian_eq_singleton, convexHull_singleton]
  refine ⟨heq, fun hbad ↦ ?_⟩
  have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
      (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1 :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
  rw [← hbad, heq, mem_singleton_iff] at hid_mem
  have h10 := DFunLike.congr_fun hid_mem (1 : ℝ); simp at h10

/-- Genuine feasible 1D QP counterexample (`n = 1`, `m = 1`, `Q = 1`, `D = 0`, `A = 1`, `b = 0`,
`c = 0`, `l = 0`, `u = 0`) satisfying all standing paper assumptions (`Q.PosSemidef`,
`D.PosSemidef`, `D.IsDiag`, `IsExtendedBox l u`, `IsPrimalFeasible`, `IsDualFeasible`): at `w = 0`
we have `w 0 = l 0 = u 0`, yet `clarkeSubdiff (extendedScalarBoxProj (l 0) (u 0)) (w 0) = {0}`
rather than `[0, 1] • id`. -/
theorem erratum_clarkeSubdiff_proj_singleton_box :
    let c : Euc 1 := 0; let Q : SqMat 1 := 1; let D : SqMat 1 := 0
    let l : Fin 1 → EReal := fun _ ↦ (0 : ℝ); let u : Fin 1 → EReal := fun _ ↦ (0 : ℝ)
    let A : Mat[1, 1] := 1; let b : Euc 1 := 0; let w : Euc 1 := 0
    Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ IsExtendedBox l u ∧
      IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧
      ((w 0 : EReal) = l 0 ∧ (w 0 : EReal) = u 0) ∧
      clarkeSubdiff (extendedScalarBoxProj (l 0) (u 0)) (w 0) = {0} ∧
      clarkeSubdiff (extendedScalarBoxProj (l 0) (u 0)) (w 0) ≠
        (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1 := by
  intro c Q D l u A b w
  have hQ : Q.PosSemidef := posSemidef_one
  have hD_psd : D.PosSemidef := posSemidef_zero
  have hBox : IsExtendedBox l u := fun _ ↦ ⟨le_rfl, EReal.coe_ne_top 0, EReal.coe_ne_bot 0⟩
  have hPrimal : IsPrimalFeasible l u A b := ⟨0, fun _ ↦ by simp [l, u], by simp [b]⟩
  have hDual : IsDualFeasible c Q D l u A b := by
    refine ⟨0, 0, 0,
      (bot_lt_dualObjective_iff c Q hD_psd Matrix.isDiag_zero hBox A b 0 0 0).mpr ⟨?_, ?_⟩⟩
    · refine lt_of_le_of_lt (TauCeti.fenchelConjugate_le _ fun x ↦ ?_) (EReal.coe_lt_top 0)
      by_cases hx : x ∈ extendedBox l u <;> simp [hx]
    · intro i; simp [c, Q, D, A]
  obtain ⟨heq0, hne0⟩ := clarkeSubdiff_extendedScalarBoxProj_eq 0 0
  exact ⟨hQ, hD_psd, Matrix.isDiag_zero, hBox, hPrimal, hDual, ⟨by simp [w, l], by simp [w, u]⟩,
    heq0, hne0⟩

/-- Scalar soft-thresholding $\mathrm{soft}_\tau(w) = \max\{|w| - \tau, 0\}\,\mathrm{sign}(w)$. -/
noncomputable def scalarSoftThreshold (τ w : ℝ) : ℝ := max (|w| - τ) 0 * Real.sign w
theorem scalarSoftThreshold_def (τ w : ℝ) :
    scalarSoftThreshold τ w = max (|w| - τ) 0 * Real.sign w := rfl

/-- Coordinatewise bridge `softThreshold D ζ w i = scalarSoftThreshold (ζ * D i i) (w i)`. -/
theorem softThreshold_apply_eq_scalarSoftThreshold {n : ℕ} (D : SqMat n) (ζ : ℝ) (w : Euc n)
    (i : Fin n) : softThreshold D ζ w i = scalarSoftThreshold (ζ * D i i) (w i) := rfl

/-- Moreau identity for scalar soft-thresholding when `0 ≤ τ`:
`scalarSoftThreshold τ w = w - extendedScalarBoxProj (-τ) τ w`. -/
theorem scalarSoftThreshold_eq_sub_extendedScalarBoxProj {τ : ℝ} (hτ : 0 ≤ τ) (w : ℝ) :
    scalarSoftThreshold τ w = w - extendedScalarBoxProj ((-τ : ℝ) : EReal) (τ : EReal) w := by
  rw [scalarSoftThreshold_def, extendedScalarBoxProj_coe_coe]
  rcases lt_trichotomy w (-τ) with hlt | rfl | hgt
  · have hw_neg : w < 0 := by linarith
    rw [abs_of_neg hw_neg, Real.sign_of_neg hw_neg, max_eq_left (by linarith),
      min_eq_left (by linarith), max_eq_right hlt.le]; ring
  · have hle : |-τ| - τ ≤ 0 := by rw [abs_neg, abs_of_nonneg hτ, sub_self]
    rw [max_eq_right hle, zero_mul, min_eq_left (by linarith), max_eq_right le_rfl, sub_self]
  · rcases le_or_gt w τ with hle | hgt'
    · rw [max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hgt.le, hle⟩)), zero_mul, min_eq_left hle,
        max_eq_left hgt.le, sub_self]
    · have hw_pos : 0 < w := by linarith
      rw [abs_of_pos hw_pos, Real.sign_of_pos hw_pos, max_eq_left (by linarith),
        min_eq_right hgt'.le, max_eq_left (by linarith)]; ring

/-- At threshold `τ = 0`, `scalarSoftThreshold 0` is the identity map on `ℝ`. -/
@[simp, grind =] theorem scalarSoftThreshold_zero (w : ℝ) : scalarSoftThreshold 0 w = w := by
  rw [scalarSoftThreshold_def, sub_zero, max_eq_left (abs_nonneg w)]
  rcases lt_trichotomy w 0 with hn | rfl | hp
  · rw [abs_of_neg hn, Real.sign_of_neg hn]; ring
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp, mul_one]

/-- Global `1`-Lipschitz non-expansiveness of `scalarSoftThreshold τ` for `0 ≤ τ`. -/
theorem abs_scalarSoftThreshold_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (w₁ w₂ : ℝ) :
    |scalarSoftThreshold τ w₁ - scalarSoftThreshold τ w₂| ≤ |w₁ - w₂| := by
  rw [scalarSoftThreshold_eq_sub_extendedScalarBoxProj hτ w₁,
    scalarSoftThreshold_eq_sub_extendedScalarBoxProj hτ w₂,
    extendedScalarBoxProj_coe_coe, extendedScalarBoxProj_coe_coe]
  have hclamp (x y : ℝ) :
      (x - max (min x τ) (-τ)) * (max (min y τ) (-τ) - max (min x τ) (-τ)) ≤ 0 := by
    have hpy_lo : -τ ≤ max (min y τ) (-τ) := le_max_right _ _
    have hpy_hi : max (min y τ) (-τ) ≤ τ := max_le (min_le_right _ _) (by linarith)
    rcases le_total x (-τ) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_right h1]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · rcases le_total x τ with h2 | h2
      · rw [min_eq_left h2, max_eq_left h1, sub_self, zero_mul]
      · rw [min_eq_right h2, max_eq_left (by linarith)]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  refine le_of_sq_le_sq ?_ (abs_nonneg _)
  rw [sq_abs, sq_abs]
  nlinarith [hclamp w₁ w₂, hclamp w₂ w₁, sq_nonneg (max (min w₁ τ) (-τ) - max (min w₂ τ) (-τ))]

private lemma clarkeJacobian_scalarSoftThreshold_eq {τ : ℝ} (hτ : 0 ≤ τ) (w : ℝ) :
    clarkeJacobian (scalarSoftThreshold τ) w = clarkeSubdiff (scalarSoftThreshold τ) w :=
  clarkeJacobian_eq_clarkeSubdiff ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [Real.norm_eq_abs] using abs_scalarSoftThreshold_sub_le hτ y z⟩

private lemma hasDerivAt_scalarSoftThreshold_of_gt {τ : ℝ} (hτ : 0 ≤ τ) {t : ℝ} (ht : τ < |t|) :
    HasDerivAt (scalarSoftThreshold τ) 1 t := by
  have hnot : t ∉ extendedScalarInterval ((-τ : ℝ) : EReal) (τ : EReal) := by
    rw [extendedScalarInterval_coe_coe_eq_Icc, Set.mem_Icc, ← abs_le]; exact not_le_of_gt ht
  have hd := hasDerivAt_extendedScalarBoxProj_of_notMem
    (EReal.coe_le_coe_iff.mpr (by linarith)) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hnot
  simpa using ((hasDerivAt_id t).sub hd).congr_of_eventuallyEq
    (.of_forall fun s ↦ scalarSoftThreshold_eq_sub_extendedScalarBoxProj hτ s)

private lemma hasDerivAt_scalarSoftThreshold_of_lt {t τ : ℝ} (ht : |t| < τ) :
    HasDerivAt (scalarSoftThreshold τ) 0 t := by
  refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
  have hs' : |s| < τ := hs
  rw [scalarSoftThreshold_def, max_eq_right (sub_nonpos.mpr hs'.le), zero_mul]

private lemma not_differentiableAt_scalarSoftThreshold_of_eq {τ : ℝ} (hτ : 0 < τ) {w : ℝ}
    (hw : |w| = τ) : ¬ DifferentiableAt ℝ (scalarSoftThreshold τ) w := by
  intro hdiff
  have hproj_diff : DifferentiableAt ℝ
      (extendedScalarBoxProj ((-τ : ℝ) : EReal) (τ : EReal)) w := by
    have heq : extendedScalarBoxProj ((-τ : ℝ) : EReal) (τ : EReal) =
        fun s ↦ s - scalarSoftThreshold τ s := by
      ext s; linarith [scalarSoftThreshold_eq_sub_extendedScalarBoxProj hτ.le s]
    rw [heq]; exact differentiableAt_id.sub hdiff
  rcases (abs_eq hτ.le).mp hw with rfl | rfl
  · exact not_differentiableAt_extendedScalarBoxProj_right rfl
      (EReal.coe_lt_coe_iff.mpr (by linarith)) hproj_diff
  · exact not_differentiableAt_extendedScalarBoxProj_left rfl
      (EReal.coe_lt_coe_iff.mpr (by linarith)) hproj_diff

/-- **Exact Clarke subdifferential of scalar soft-thresholding** (`0 < ζ`, `0 ≤ d`):
`{id}` when `ζ * d < |w|` or `d = 0`, `{0}` when `|w| < ζ * d`, and `[0, 1] • id` when
`|w| = ζ * d` and `0 < d`. -/
theorem clarkeSubdiff_scalarSoftThreshold {ζ d : ℝ} (hζ : 0 < ζ) (hd : 0 ≤ d) (w : ℝ) :
    ((ζ * d < |w| ∨ d = 0) →
      clarkeSubdiff (scalarSoftThreshold (ζ * d)) w = {ContinuousLinearMap.id ℝ ℝ}) ∧
    (|w| < ζ * d →
      clarkeSubdiff (scalarSoftThreshold (ζ * d)) w = {0}) ∧
    ((|w| = ζ * d ∧ 0 < d) →
      clarkeSubdiff (scalarSoftThreshold (ζ * d)) w =
        (fun s : ℝ ↦ s • ContinuousLinearMap.id ℝ ℝ) '' Set.Icc 0 1) := by
  have hτ_nn : 0 ≤ ζ * d := mul_nonneg hζ.le hd
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun ⟨heq, hd_pos⟩ ↦ ?_⟩
  · rw [← clarkeJacobian_scalarSoftThreshold_eq hτ_nn, clarkeJacobian_def]
    rcases h1 with hgt | rfl
    · have hnot : w ∉ extendedScalarInterval ((-(ζ * d) : ℝ) : EReal) ((ζ * d : ℝ) : EReal) := by
        rw [extendedScalarInterval_coe_coe_eq_Icc, Set.mem_Icc, ← abs_le]; exact not_le_of_gt hgt
      obtain ⟨c, hc⟩ := exists_eventuallyEq_const_extendedScalarBoxProj_of_notMem
        (EReal.coe_le_coe_iff.mpr (by linarith)) (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hnot
      have hev : scalarSoftThreshold (ζ * d) =ᶠ[𝓝 w] fun s ↦ s - c := by
        filter_upwards [hc] with s hs
        rw [scalarSoftThreshold_eq_sub_extendedScalarBoxProj hτ_nn s, hs]
      have hst : HasStrictFDerivAt (fun s : ℝ ↦ s - c) (ContinuousLinearMap.id ℝ ℝ) w :=
        (hasStrictFDerivAt_id w).sub_const c
      rw [bouligandJacobian_congr hev, hst.bouligandJacobian_eq_singleton, convexHull_singleton]
    · simp only [mul_zero]
      rw [show scalarSoftThreshold 0 = (id : ℝ → ℝ) from funext scalarSoftThreshold_zero,
        (hasStrictFDerivAt_id w).bouligandJacobian_eq_singleton, convexHull_singleton]
  · have hev : scalarSoftThreshold (ζ * d) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h2] with s hs
      have hs' : |s| < ζ * d := hs
      rw [scalarSoftThreshold_def, max_eq_right (sub_nonpos.mpr hs'.le), zero_mul]
    rw [← clarkeJacobian_scalarSoftThreshold_eq hτ_nn, clarkeJacobian_def,
      bouligandJacobian_congr hev,
      (hasStrictFDerivAt_const (0 : ℝ) w).bouligandJacobian_eq_singleton, convexHull_singleton]
  · set τ := ζ * d
    have hτ : 0 < τ := mul_pos hζ hd_pos
    rw [← clarkeJacobian_scalarSoftThreshold_eq hτ.le, clarkeJacobian_def, ← convexHull_zero_id_clm]
    congr 1; rcases (abs_eq hτ.le).mp heq with hw_pos | hw_neg
    · simpa using bouligandJacobian_piecewise_kink hτ
        (not_differentiableAt_scalarSoftThreshold_of_eq hτ heq)
        (fun t ht ↦ hasDerivAt_scalarSoftThreshold_of_lt
          (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        (fun t ht ↦ hasDerivAt_scalarSoftThreshold_of_gt hτ.le (by linarith [ht.1, le_abs_self t]))
    · simpa [Set.pair_comm] using bouligandJacobian_piecewise_kink hτ
        (not_differentiableAt_scalarSoftThreshold_of_eq hτ heq)
        (fun t ht ↦ hasDerivAt_scalarSoftThreshold_of_gt hτ.le (by linarith [ht.2, neg_le_abs t]))
        (fun t ht ↦ hasDerivAt_scalarSoftThreshold_of_lt
          (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))

end CoordinatewiseClarkeSubdifferentials

/-! ### Clarke SSN Matrix Bundle $\mathscr{M}_{k_j}$ `(3.3)` and Active-Set Diagonal Choices -/

section ClarkeMatrixBundle

variable {n m : ℕ}

/-- Block $(n + m) \times (n + m)$ SSN system matrix
$M = \begin{bsmallmatrix} (I - \widehat{B}) + \zeta \widehat{B} H & -\zeta \widehat{B} A^\top \\
\zeta A & \zeta \beta^{-1} I_m \end{bsmallmatrix}$. -/
noncomputable def ssnClarkeMatrix (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((1 - BHat) + ζ • (BHat * H)) (-ζ • (BHat * Aᵀ)) (ζ • A) ((ζ * β⁻¹) • 1)

theorem ssnClarkeMatrix_def (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n) :
    ssnClarkeMatrix ζ β A BHat H =
      Matrix.fromBlocks ((1 - BHat) + ζ • (BHat * H)) (-ζ • (BHat * Aᵀ))
        (ζ • A) ((ζ * β⁻¹) • 1) := rfl

@[simp, grind =] theorem ssnClarkeMatrix_inl_inl (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n)
    (i j : Fin n) :
    ssnClarkeMatrix ζ β A BHat H (Sum.inl i) (Sum.inl j) = ((1 - BHat) + ζ • (BHat * H)) i j := rfl
@[simp, grind =] theorem ssnClarkeMatrix_inl_inr (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n)
    (i : Fin n) (j : Fin m) :
    ssnClarkeMatrix ζ β A BHat H (Sum.inl i) (Sum.inr j) = (-ζ • (BHat * Aᵀ)) i j := rfl
@[simp, grind =] theorem ssnClarkeMatrix_inr_inl (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n)
    (i : Fin m) (j : Fin n) :
    ssnClarkeMatrix ζ β A BHat H (Sum.inr i) (Sum.inl j) = (ζ • A) i j := rfl
@[simp, grind =] theorem ssnClarkeMatrix_inr_inr (ζ β : ℝ) (A : Mat[m, n]) (BHat H : SqMat n)
    (i j : Fin m) :
    ssnClarkeMatrix ζ β A BHat H (Sum.inr i) (Sum.inr j) = ((ζ * β⁻¹) • (1 : SqMat m)) i j := rfl

/-- Bundle $\mathscr{M}_{k_j}$ of Clarke SSN matrices assembled from
$H \in \partial_x^C r_{\beta, \rho}(x, y)$ and
$\widehat{B} \in \partial_u^C \mathrm{softThreshold}(D, \zeta)(\widehat{u})$. -/
def ssnClarkeMatrixSet (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : Set (Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :=
  {M | ∃ H ∈ euclideanCLMToMatrix n n ''
        clarkeJacobian (fun z ↦ pmmResidual c Q l u A ρ β xk zk z y) x,
      ∃ BHat ∈ euclideanCLMToMatrix n n ''
        clarkeJacobian (softThreshold D ζ) (ssnAuxPoint c Q l u A ρ β ζ xk zk x y),
      M = ssnClarkeMatrix ζ β A BHat H}

theorem ssnClarkeMatrixSet_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y =
      {M | ∃ H ∈ euclideanCLMToMatrix n n ''
            clarkeJacobian (fun z ↦ pmmResidual c Q l u A ρ β xk zk z y) x,
          ∃ BHat ∈ euclideanCLMToMatrix n n ''
            clarkeJacobian (softThreshold D ζ) (ssnAuxPoint c Q l u A ρ β ζ xk zk x y),
          M = ssnClarkeMatrix ζ β A BHat H} := rfl

@[simp, grind =] theorem mem_ssnClarkeMatrixSet_iff {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m}
    {M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ} :
    M ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y ↔
      ∃ H ∈ euclideanCLMToMatrix n n ''
          clarkeJacobian (fun z ↦ pmmResidual c Q l u A ρ β xk zk z y) x,
        ∃ BHat ∈ euclideanCLMToMatrix n n ''
          clarkeJacobian (softThreshold D ζ) (ssnAuxPoint c Q l u A ρ β ζ xk zk x y),
        M = ssnClarkeMatrix ζ β A BHat H := Iff.rfl

private lemma euc_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Euc n) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]

private lemma euc_eq_sum_single (w : Euc n) :
    w = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; rw [euc_sum_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij; simp [EuclideanSpace.single, hij.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma mem_bouligandJacobian_coordwise (φ : Fin n → ℝ → ℝ) (v : Euc n) (d : Fin n → ℝ)
    (h : ∀ i : Fin n, ∃ u_i : ℕ → ℝ, Tendsto u_i atTop (𝓝 (v i)) ∧
      ∀ k, HasDerivAt (φ i) (d i) (u_i k)) :
    Matrix.diagonal d ∈ euclideanCLMToMatrix n n ''
      bouligandJacobian (fun w : Euc n ↦ WithLp.toLp 2 (fun i ↦ φ i (w i))) v := by
  classical
  choose u_i hu_lim hu_deriv using h
  let vSeq (k : ℕ) : Euc n := WithLp.toLp 2 (fun i ↦ u_i i k)
  have hv_lim : Tendsto vSeq atTop (𝓝 v) := by
    have hsum (s : Finset (Fin n)) :
        Tendsto (fun k ↦ ∑ i ∈ s, (u_i i k) • EuclideanSpace.single i (1 : ℝ)) atTop
          (𝓝 (∑ i ∈ s, v i • EuclideanSpace.single i (1 : ℝ))) :=
      Finset.induction_on s (by simp) fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]; exact ((hu_lim a).smul_const _).add ih
    rw [show vSeq = fun k ↦ ∑ i : Fin n, (u_i i k) • EuclideanSpace.single i (1 : ℝ) from
      funext fun k ↦ euc_eq_sum_single (vSeq k), euc_eq_sum_single v]
    exact hsum Finset.univ
  let L_i (i : Fin n) : Euc n →L[ℝ] Euc n :=
    ((d i) • (EuclideanSpace.proj (𝕜 := ℝ) i)).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hL_eq : (∑ i : Fin n, L_i i) = (euclideanCLMToMatrix n n).symm (Matrix.diagonal d) := by
    have hclm (s : Finset (Fin n)) (f : Fin n → Euc n →L[ℝ] Euc n) (w : Euc n) :
        (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
      Finset.induction_on s (by simp) fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]
    apply (euclideanCLMToMatrix n n).injective; rw [LinearEquiv.apply_symm_apply]; ext r c
    rw [euclideanCLMToMatrix_apply, hclm, euc_sum_apply, Finset.sum_eq_single c]
    · by_cases hrc : r = c <;> simp [L_i, hrc, EuclideanSpace.single]
    · intro i _ hic; simp [L_i, EuclideanSpace.single, hic]
    · intro hc_mem; exact (hc_mem (Finset.mem_univ c)).elim
  have hfd (k : ℕ) : HasFDerivAt (fun w : Euc n ↦ WithLp.toLp 2 (fun i ↦ φ i (w i)))
      ((euclideanCLMToMatrix n n).symm (Matrix.diagonal d)) (vSeq k) := by
    have hsum_fd (s : Finset (Fin n)) : HasFDerivAt (fun w : Euc n ↦
        ∑ i ∈ s, φ i (EuclideanSpace.proj (𝕜 := ℝ) i w) • EuclideanSpace.single i (1 : ℝ))
        (∑ i ∈ s, L_i i) (vSeq k) :=
      Finset.induction_on s (by simpa using hasFDerivAt_const (0 : Euc n) (vSeq k))
        fun a s ha ih ↦ by
          have hcomp := ((hu_deriv a k).comp_hasFDerivAt (vSeq k)
            (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt).smul_const
            (EuclideanSpace.single a (1 : ℝ))
          simp_rw [Finset.sum_insert ha]
          exact (hcomp.add ih).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    exact hL_eq ▸ (hsum_fd Finset.univ).congr_of_eventuallyEq (.of_forall fun w ↦
      euc_eq_sum_single (WithLp.toLp 2 (fun i ↦ φ i (w i))))
  exact ⟨_, ⟨vSeq, hv_lim, fun k ↦ (hfd k).differentiableAt,
    tendsto_const_nhds.congr fun k ↦ (hfd k).fderiv.symm⟩, LinearEquiv.apply_symm_apply _ _⟩

/-- **Bouligand membership of the active-set box-projection diagonal `(3.5)`**: for every extended
box `IsExtendedBox l u` (including coordinates with `l i = u i`) and every `v : Euc n`, the
diagonal indicator matrix of `{i | l i < v i < u i}` belongs to the Bouligand Jacobian of
`extendedEuclideanBoxProj l u` at `v`. -/
theorem diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (v : Euc n) :
    Matrix.diagonal (fun i : Fin n ↦
        if l i < (v i : EReal) ∧ (v i : EReal) < u i then (1 : ℝ) else 0) ∈
      euclideanCLMToMatrix n n '' bouligandJacobian (boxProj l u) v := by
  classical
  refine mem_bouligandJacobian_coordwise (fun i ↦ extendedScalarBoxProj (l i) (u i)) v _ fun i ↦ ?_
  obtain ⟨hlu_le, hl_top, hu_bot⟩ := hBox i
  by_cases hint : l i < (v i : EReal) ∧ (v i : EReal) < u i
  · simp only [hint]
    exact ⟨fun _ ↦ v i, tendsto_const_nhds,
      fun _ ↦ hasDerivAt_extendedScalarBoxProj_of_interior hint⟩
  · simp only [hint, ↓reduceIte]
    by_cases heq_lu : l i = u i
    · cases hli : l i with
      | top => exact (hl_top hli).elim
      | bot => exact (hu_bot (heq_lu ▸ hli)).elim
      | coe r =>
        have hui : u i = (r : EReal) := heq_lu.symm.trans hli
        rw [hui, show extendedScalarBoxProj (r : EReal) (r : EReal) = fun _ ↦ r by
          ext t; simp [extendedScalarBoxProj_coe_coe]]
        exact ⟨fun _ ↦ v i, tendsto_const_nhds, fun _ ↦ hasDerivAt_const _ r⟩
    · by_cases hv_le_l : (v i : EReal) ≤ l i
      · exact ⟨fun k ↦ v i - ((k : ℝ) + 1)⁻¹,
          by simpa using tendsto_const_nhds.sub tendsto_inv_nat_add_one, fun k ↦
          hasDerivAt_extendedScalarBoxProj_of_notMem hlu_le hl_top hu_bot fun ⟨hle, _⟩ ↦
            not_lt_of_ge (hv_le_l.trans hle)
              (EReal.coe_lt_coe_iff.mpr (by linarith [inv_nat_add_one_pos k]))⟩
      · have hv_ge_u : u i ≤ (v i : EReal) :=
          not_lt.mp fun hlt_u ↦ hint ⟨not_le.mp hv_le_l, hlt_u⟩
        exact ⟨fun k ↦ v i + ((k : ℝ) + 1)⁻¹,
          by simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one, fun k ↦
          hasDerivAt_extendedScalarBoxProj_of_notMem hlu_le hl_top hu_bot fun ⟨_, hle⟩ ↦
            not_lt_of_ge (hle.trans hv_ge_u)
              (EReal.coe_lt_coe_iff.mpr (by linarith [inv_nat_add_one_pos k]))⟩

/-- Clarke Jacobian corollary of `diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj`. -/
theorem diag_box_mem_clarkeJacobian_extendedEuclideanBoxProj {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (v : Euc n) :
    Matrix.diagonal (fun i : Fin n ↦
        if l i < (v i : EReal) ∧ (v i : EReal) < u i then (1 : ℝ) else 0) ∈
      euclideanCLMToMatrix n n '' clarkeJacobian (boxProj l u) v := by
  obtain ⟨L, hL, hLM⟩ := diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj hBox v
  exact ⟨L, bouligandJacobian_subset_clarkeJacobian _ v hL, hLM⟩

/-- **Clarke membership of the explicit primal Hessian selection `H`**: for any
`IsExtendedBox l u`, `Q + (β + ρ⁻¹) • 1 - β • diag(1_{(l_i, u_i)}(β⁻¹ z_k + x))` belongs to
the Clarke Jacobian of `z ↦ pmmResidual c Q l u A ρ β xk zk z y` at `x`. -/
theorem hessian_choice_mem_clarkeJacobian_pmmResidual (c : Euc n) (Q : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (ρ β : ℝ)
    (xk zk x : Euc n) (y : Euc m) :
    (Q + (β + ρ⁻¹) • (1 : SqMat n) - β • Matrix.diagonal (fun i : Fin n ↦
        if l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i
        then (1 : ℝ) else 0)) ∈
      euclideanCLMToMatrix n n ''
        clarkeJacobian (fun z ↦ pmmResidual c Q l u A ρ β xk zk z y) x := by
  classical
  set v := β⁻¹ • zk + x
  obtain ⟨L_B, ⟨vSeq, hv_lim, hv_diff, hv_fderiv⟩, hLB_mat⟩ :=
    diag_box_mem_bouligandJacobian_extendedEuclideanBoxProj hBox v
  let zSeq (k : ℕ) : Euc n := x + (vSeq k - v)
  have hz_lim : Tendsto zSeq atTop (𝓝 x) := by
    have h0 : Tendsto (fun k ↦ vSeq k - v) atTop (𝓝 0) := by simpa using hv_lim.sub_const v
    simpa [zSeq] using tendsto_const_nhds.add h0
  let Qclm : Euc n →L[ℝ] Euc n := Q.toEuclideanLin.toContinuousLinearMap
  let idCLM : Euc n →L[ℝ] Euc n := ContinuousLinearMap.id ℝ (Euc n)
  let L_smooth : Euc n →L[ℝ] Euc n := Qclm + (β + ρ⁻¹) • idCLM
  have hsmooth_fd (w : Euc n) :
      HasFDerivAt (fun z : Euc n ↦ c + Q.toEuclideanLin z - Aᵀ.toEuclideanLin y +
          (zk + β • z) + ρ⁻¹ • (z - xk)) L_smooth w := by
    have hlin : (fun z : Euc n ↦ c + Q.toEuclideanLin z - Aᵀ.toEuclideanLin y +
        (zk + β • z) + ρ⁻¹ • (z - xk)) =
        fun z : Euc n ↦ (c - Aᵀ.toEuclideanLin y + zk - ρ⁻¹ • xk) + L_smooth z := by
      ext z i
      change c i + (Q.toEuclideanLin z) i - (Aᵀ.toEuclideanLin y) i + (zk i + β * z i) +
          ρ⁻¹ * (z i - xk i) =
        (c i - (Aᵀ.toEuclideanLin y) i + zk i - ρ⁻¹ * xk i) +
          ((Q.toEuclideanLin z) i + (β + ρ⁻¹) * z i)
      ring
    rw [hlin]
    simpa using L_smooth.hasFDerivAt.const_add (c - Aᵀ.toEuclideanLin y + zk - ρ⁻¹ • xk)
  have hsub_fd (k : ℕ) :
      HasFDerivAt (fun z : Euc n ↦ pmmResidual c Q l u A ρ β xk zk z y)
        (L_smooth - β • fderiv ℝ (boxProj l u) (vSeq k)) (zSeq k) := by
    have htrans : HasFDerivAt (fun z : Euc n ↦ β⁻¹ • zk + z) idCLM (zSeq k) := by
      simpa using (hasFDerivAt_id (zSeq k)).const_add (β⁻¹ • zk)
    have hp : HasFDerivAt (boxProj l u) (fderiv ℝ (boxProj l u) (vSeq k))
        (β⁻¹ • zk + zSeq k) := by
      rw [show β⁻¹ • zk + zSeq k = vSeq k by dsimp [zSeq, v]; abel]
      exact (hv_diff k).hasFDerivAt
    have hcomp := (hp.comp (zSeq k) htrans).const_smul β
    rw [ContinuousLinearMap.comp_id] at hcomp
    refine ((hsmooth_fd (zSeq k)).sub hcomp).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    ext i; dsimp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply]
    rw [pmmResidual_def]; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hQ_mat : euclideanCLMToMatrix n n Qclm = Q := by
    ext i j; rw [euclideanCLMToMatrix_apply]
    simp [Qclm, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hid_mat : euclideanCLMToMatrix n n idCLM = 1 := by
    ext i j; rw [euclideanCLMToMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp [idCLM, EuclideanSpace.single]
    · simp [idCLM, hij, EuclideanSpace.single]
  refine ⟨L_smooth - β • L_B, bouligandJacobian_subset_clarkeJacobian _ x
    ⟨zSeq, hz_lim, fun k ↦ (hsub_fd k).differentiableAt,
      (tendsto_const_nhds.sub (hv_fderiv.const_smul β)).congr fun k ↦ (hsub_fd k).fderiv.symm⟩,
    ?_⟩
  simp only [L_smooth, map_sub, map_add, map_smul, hQ_mat, hid_mat, hLB_mat]

/-- **Bouligand membership of the active-set soft-thresholding diagonal `(3.6)`**: for positive
semidefinite `D`, `0 < ζ`, and any `uHat : Euc n`, the diagonal indicator matrix of
`{i | ζ * D i i < |uHat i| ∨ D i i = 0}` belongs to the Bouligand Jacobian of `softThreshold D ζ`
at `uHat`. -/
theorem diag_prox_mem_bouligandJacobian_softThreshold {D : SqMat n} (hD_psd : D.PosSemidef)
    {ζ : ℝ} (hζ : 0 < ζ) (uHat : Euc n) :
    Matrix.diagonal (fun i : Fin n ↦
        if ζ * D i i < |uHat i| ∨ D i i = 0 then (1 : ℝ) else 0) ∈
      euclideanCLMToMatrix n n '' bouligandJacobian (softThreshold D ζ) uHat := by
  classical
  refine mem_bouligandJacobian_coordwise (fun i ↦ scalarSoftThreshold (ζ * D i i)) uHat _
    fun i ↦ ?_
  have hDi : 0 ≤ D i i := hD_psd.diag_nonneg
  by_cases hact : ζ * D i i < |uHat i| ∨ D i i = 0
  · simp only [hact, ↓reduceIte]
    refine ⟨fun _ ↦ uHat i, tendsto_const_nhds, fun _ ↦ ?_⟩
    rcases hact with hgt | hzero
    · exact hasDerivAt_scalarSoftThreshold_of_gt (mul_nonneg hζ.le hDi) hgt
    · rw [hzero, mul_zero,
        show scalarSoftThreshold 0 = (id : ℝ → ℝ) from funext scalarSoftThreshold_zero]
      exact hasDerivAt_id (uHat i)
  · simp only [hact, ↓reduceIte]
    push Not at hact; obtain ⟨hle, hne0⟩ := hact
    have hτ : 0 < ζ * D i i := mul_pos hζ (lt_of_le_of_ne hDi (Ne.symm hne0))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ⟨fun _ ↦ uHat i, tendsto_const_nhds, fun _ ↦ hasDerivAt_scalarSoftThreshold_of_lt hlt⟩
    · let step (k : ℕ) : ℝ := min (ζ * D i i / 2) ((k : ℝ) + 1)⁻¹
      have hst_lim : Tendsto (fun k ↦ uHat i - Real.sign (uHat i) * step k) atTop (𝓝 (uHat i)) := by
        have h0 := (tendsto_min_inv_nat_add_one hτ).const_mul (Real.sign (uHat i))
        simpa [step] using (tendsto_const_nhds (x := uHat i)).sub h0
      refine ⟨fun k ↦ uHat i - Real.sign (uHat i) * step k, hst_lim, fun k ↦ ?_⟩
      have hst_pos : 0 < step k := lt_min (half_pos hτ) (inv_nat_add_one_pos k)
      have hst_lt : step k < ζ * D i i := (min_le_left _ _).trans_lt (half_lt_self hτ)
      dsimp only; refine hasDerivAt_scalarSoftThreshold_of_lt ?_
      rcases (abs_eq hτ.le).mp heq with hp | hn
      · rw [hp, Real.sign_of_pos hτ, one_mul, abs_of_pos (by linarith)]; linarith
      · rw [hn, Real.sign_of_neg (by linarith), neg_one_mul, sub_neg_eq_add,
          abs_of_neg (by linarith)]; linarith

/-- **Clarke membership of the active-set soft-thresholding diagonal `(3.6)`**. -/
theorem diag_prox_mem_clarkeJacobian_softThreshold {D : SqMat n} (hD_psd : D.PosSemidef)
    {ζ : ℝ} (hζ : 0 < ζ) (uHat : Euc n) :
    Matrix.diagonal (fun i : Fin n ↦
        if ζ * D i i < |uHat i| ∨ D i i = 0 then (1 : ℝ) else 0) ∈
      euclideanCLMToMatrix n n '' clarkeJacobian (softThreshold D ζ) uHat := by
  obtain ⟨L, hL, hLM⟩ := diag_prox_mem_bouligandJacobian_softThreshold hD_psd hζ uHat
  exact ⟨L, bouligandJacobian_subset_clarkeJacobian _ uHat hL, hLM⟩

/-- Clarke membership of `(3.6)` directly in the Clarke Jacobian of
`proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1` when `D` is positive semidefinite and
diagonal and `0 < ζ`. -/
theorem diag_prox_mem_clarkeJacobian_proximalOp {D : SqMat n} (hD_psd : D.PosSemidef)
    (hD_diag : D.IsDiag) {ζ : ℝ} (hζ : 0 < ζ) (uHat : Euc n) :
    Matrix.diagonal (fun i : Fin n ↦
        if ζ * D i i < |uHat i| ∨ D i i = 0 then (1 : ℝ) else 0) ∈
      euclideanCLMToMatrix n n ''
        clarkeJacobian (proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1) uHat := by
  rw [show proximalOp (fun z ↦ (ζ : EReal) * l1RegEReal D z) 1 = softThreshold D ζ from
    funext (proximalOp_zeta_l1RegEReal_eq_softThreshold hD_psd hD_diag hζ)]
  exact diag_prox_mem_clarkeJacobian_softThreshold hD_psd hζ uHat

/-- **Membership of the explicit active-set SSN matrix `(3.5)`–`(3.7)` in `ssnClarkeMatrixSet`**
for all `IsExtendedBox l u`, `D.PosSemidef`, and `0 < ζ`. -/
theorem ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (xk zk x : Euc n) (y : Euc m) :
    let uHat := ssnAuxPoint c Q l u A ρ β ζ xk zk x y
    let B := Matrix.diagonal (fun i : Fin n ↦
      if l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i
      then (1 : ℝ) else 0)
    let BHat := Matrix.diagonal (fun i : Fin n ↦
      if ζ * D i i < |uHat i| ∨ D i i = 0 then (1 : ℝ) else 0)
    let H := Q + (β + ρ⁻¹) • (1 : SqMat n) - β • B
    ssnClarkeMatrix ζ β A BHat H ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y := by
  intro uHat B BHat H
  exact ⟨H, hessian_choice_mem_clarkeJacobian_pmmResidual c Q hBox A ρ β xk zk x y,
    BHat, diag_prox_mem_clarkeJacobian_softThreshold hD_psd hζ uHat, rfl⟩

/-- **Nonemptiness of the Clarke SSN matrix bundle $\mathscr{M}_{k_j}$** at every primal-dual
pair `(x, y)` whenever `IsExtendedBox l u`, `D.PosSemidef`, and `0 < ζ`. -/
theorem nonempty_ssnClarkeMatrixSet (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (xk zk x : Euc n) (y : Euc m) :
    (ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y).Nonempty :=
  ⟨_, ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet c Q hD_psd hBox A ρ β hζ xk zk x y⟩

end ClarkeMatrixBundle

/-! ### Primal-Dual Merit Functions, Packing Isometry, and Algorithm `SSN` -/

section MeritFunctionsAndSSNAlgorithm

variable {n m : ℕ}

/-- Smooth primal-dual augmented Lagrangian merit function
$\hat{\phi}(x, y) = \phi(x) + \frac{\beta}{2}\|A x + \beta^{-1}(y - y_k) - b\|^2$. -/
noncomputable def ssnSmoothMerit (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ℝ :=
  pmmSmoothObj c Q D l u A b ρ β xk yk zk x +
    (β / 2) * ‖A.toEuclideanLin x + β⁻¹ • (y - yk) - b‖ ^ 2
theorem ssnSmoothMerit_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnSmoothMerit c Q D l u A b ρ β xk yk zk x y =
      pmmSmoothObj c Q D l u A b ρ β xk yk zk x +
        (β / 2) * ‖A.toEuclideanLin x + β⁻¹ • (y - yk) - b‖ ^ 2 := rfl

/-- Exact Fréchet gradient `HasGradientAt` of the smooth primal-dual merit function
$\hat{\phi}(x, y)$ on `PrimalDualPair n m` for `Q.PosSemidef`, `IsExtendedBox l u`, `0 < β`,
and `0 < ρ`. -/
theorem hasGradientAt_ssnSmoothMerit (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {ρ β : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    let v := A.toEuclideanLin x + β⁻¹ • (y - yk) - b
    HasGradientAt (fun p : PrimalDualPair n m ↦
        ssnSmoothMerit c Q D l u A b ρ β xk yk zk (pairX p) (pairY p))
      (mkPair (pmmSmoothGrad c Q l u A b ρ β xk yk zk x + β • Aᵀ.toEuclideanLin v) v)
      (mkPair x y) := by
  intro v
  let fstL : PrimalDualPair n m →L[ℝ] Euc n := (ContinuousLinearMap.fst ℝ (Euc n) (Euc m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc n) (Euc m)).toContinuousLinearMap
  let sndL : PrimalDualPair n m →L[ℝ] Euc m := (ContinuousLinearMap.snd ℝ (Euc n) (Euc m)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc n) (Euc m)).toContinuousLinearMap
  let L_pen : PrimalDualPair n m →L[ℝ] Euc m :=
    A.toEuclideanLin.toContinuousLinearMap.comp fstL + β⁻¹ • sndL
  have h1 := ((hasGradientAt_pmmSmoothObj c hQ D hBox A b hβ hρ xk yk zk x).hasFDerivAt.comp
    (mkPair x y) fstL.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  have hq : HasFDerivAt (fun u : Euc m ↦ (β / 2) * ‖u‖ ^ 2) (β • innerSL ℝ v) v := by
    have hg := hasGradientAt_quadSmoothObj posSemidef_one 0 v
    have hgrad : (0 : Euc m) + (1 : SqMat m).toEuclideanLin v = v := by ext j; simp
    rw [hgrad, hasGradientAt_iff_hasFDerivAt] at hg
    refine (hg.const_smul β).congr_of_eventuallyEq (.of_forall fun u ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]; rw [quadSmoothObj_def, inner_zero_left, zero_add]
    have hu : (1 : SqMat m).toEuclideanLin u = u := by ext j; simp
    rw [hu, real_inner_self_eq_norm_sq]; ring
  have hpen_aff : HasFDerivAt (fun p : PrimalDualPair n m ↦
      A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b) L_pen (mkPair x y) := by
    have heq : (fun p : PrimalDualPair n m ↦
        A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b) =
        fun p ↦ (-(β⁻¹ • yk) - b) + L_pen p := by
      ext p j
      change (A.toEuclideanLin (pairX p)) j + β⁻¹ * (pairY p j - yk j) - b j =
        -(β⁻¹ * yk j) - b j + ((A.toEuclideanLin (pairX p)) j + β⁻¹ * pairY p j)
      ring
    rw [heq]; simpa using L_pen.hasFDerivAt.const_add (-(β⁻¹ • yk) - b)
  have h2 := (hq.comp (mkPair x y) hpen_aff).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [hasGradientAt_iff_hasFDerivAt]; refine (h1.add h2).congr_fderiv ?_; ext p
  change ⟪pmmSmoothGrad c Q l u A b ρ β xk yk zk x, pairX p⟫_ℝ +
      β * ⟪v, A.toEuclideanLin (pairX p) + β⁻¹ • pairY p⟫_ℝ =
    ⟪mkPair (pmmSmoothGrad c Q l u A b ρ β xk yk zk x + β • Aᵀ.toEuclideanLin v) v, p⟫_ℝ
  have htr : ⟪v, A.toEuclideanLin (pairX p)⟫_ℝ = ⟪Aᵀ.toEuclideanLin v, pairX p⟫_ℝ := by
    rw [real_inner_comm (A.toEuclideanLin (pairX p)) v, inner_toEuclideanLin_transpose,
      real_inner_comm (Aᵀ.toEuclideanLin v) (pairX p)]
  rw [inner_primalDualPair, pairX_mkPair, pairY_mkPair, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, htr]
  linear_combination (norm := ring) ⟪v, pairY p⟫_ℝ * mul_inv_cancel₀ hβ.ne'

/-- Composite primal-dual merit function $\hat{\psi}(x, y) = \hat{\phi}(x, y) + g(x)$. -/
noncomputable def ssnCompMerit (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ℝ := ssnSmoothMerit c Q D l u A b ρ β xk yk zk x y + l1Reg D x
theorem ssnCompMerit_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnCompMerit c Q D l u A b ρ β xk yk zk x y =
      ssnSmoothMerit c Q D l u A b ρ β xk yk zk x y + l1Reg D x := rfl

/-- Decomposition $\hat{\psi}(x, y) = \psi(x) + \frac{\beta}{2}\|A x + \beta^{-1}(y - y_k) - b\|^2$
linking `ssnCompMerit` to the primal subproblem objective `pmmSubproblemObj`. -/
theorem ssnCompMerit_eq_pmmSubproblemObj_add (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnCompMerit c Q D l u A b ρ β xk yk zk x y =
      pmmSubproblemObj c Q D l u A b ρ β xk yk zk x +
        (β / 2) * ‖A.toEuclideanLin x + β⁻¹ • (y - yk) - b‖ ^ 2 := by
  rw [ssnCompMerit_def, ssnSmoothMerit_def, pmmSubproblemObj_def]; ring

/-- **Variational equivalence for $\hat{\psi}(x, y)$**: for `Q.PosSemidef`, `IsExtendedBox l u`,
`0 < β`, and `0 < ρ`, `(xStar, yStar)` globally minimizes `ssnCompMerit` on `PrimalDualPair n m`
if and only if `(0, 0) ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair xStar yStar)`. -/
theorem isMinOn_ssnCompMerit_iff_zero_mem_pmmSubproblemMap (c : Euc n) {Q : SqMat n}
    (hQ : Q.PosSemidef) (D : SqMat n) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (b : Euc m) {ρ β : ℝ} (hβ : 0 < β) (hρ : 0 < ρ)
    (xk : Euc n) (yk : Euc m) (zk xStar : Euc n) (yStar : Euc m) :
    IsMinOn (fun p : PrimalDualPair n m ↦
        ssnCompMerit c Q D l u A b ρ β xk yk zk (pairX p) (pairY p))
      Set.univ (mkPair xStar yStar) ↔
      (0 : PrimalDualPair n m) ∈
        pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair xStar yStar) := by
  rw [zero_mem_pmmSubproblemMap_iff c hQ D hBox A b hβ hρ xk yk zk xStar yStar,
    isMinOn_univ_iff, isMinOn_univ_iff]
  have hcancel (x : Euc n) :
      A.toEuclideanLin x + β⁻¹ • (yk - β • (A.toEuclideanLin x - b) - yk) - b = 0 := by
    rw [show yk - β • (A.toEuclideanLin x - b) - yk = -(β • (A.toEuclideanLin x - b)) by abel,
      smul_neg, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  constructor
  · intro hmin
    have hy_opt := hmin (mkPair xStar (yk - β • (A.toEuclideanLin xStar - b)))
    simp only [pairX_mkPair, pairY_mkPair, ssnCompMerit_eq_pmmSubproblemObj_add,
      hcancel xStar, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hy_opt
    have hv_zero : A.toEuclideanLin xStar + β⁻¹ • (yStar - yk) - b = 0 :=
      norm_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith) (by positivity : 0 < β / 2)) (sq_nonneg _)
    have hy_eq : yStar = yk - β • (A.toEuclideanLin xStar - b) := by
      have h2 := congrArg (β • ·) (show β⁻¹ • (yStar - yk) = -(A.toEuclideanLin xStar - b) by
        rw [← zero_add (-(A.toEuclideanLin xStar - b)), ← hv_zero]; abel)
      rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, smul_neg] at h2
      rw [← sub_add_cancel yStar yk, h2]; abel
    refine ⟨fun x ↦ ?_, hy_eq⟩
    simpa only [pairX_mkPair, pairY_mkPair, ssnCompMerit_eq_pmmSubproblemObj_add, hv_zero,
      hcancel x, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] using
      hmin (mkPair x (yk - β • (A.toEuclideanLin x - b)))
  · rintro ⟨hmin_x, rfl⟩ p
    simp only [pairX_mkPair, pairY_mkPair, ssnCompMerit_eq_pmmSubproblemObj_add,
      hcancel xStar, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    linarith [hmin_x (pairX p),
      show (0 : ℝ) ≤ (β / 2) * ‖A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b‖ ^ 2 by
        positivity]

/-- Squared-norm SSN globalization merit function
$\Theta(x, y) = \|\widehat{F}_{\beta_k, \rho_k, \zeta_k}(x, y)\|^2$. -/
noncomputable def ssnNormMerit (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ℝ := ‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ 2
theorem ssnNormMerit_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y =
      ‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ 2 := rfl

/-- Nonnegativity of `ssnNormMerit`. -/
theorem ssnNormMerit_nonneg (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    0 ≤ ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y := sq_nonneg _

/-- Primal-plus-dual squared-norm expansion of `ssnNormMerit`. -/
theorem ssnNormMerit_eq_add_sq (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y =
      ‖x - softThreshold D ζ (ssnAuxPoint c Q l u A ρ β ζ xk zk x y)‖ ^ 2 +
        ‖ζ • (A.toEuclideanLin x + β⁻¹ • (y - yk) - b)‖ ^ 2 := by
  rw [ssnNormMerit_def, ssnNaturalMap_def, norm_mkPair_sq]

/-- Unconditional root characterization `ssnNormMerit ... = 0 ↔ ssnNaturalMap ... = 0`. -/
theorem ssnNormMerit_eq_zero_iff_ssnNaturalMap_eq_zero (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y = 0 ↔
      ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y = 0 := by
  rw [ssnNormMerit_def, sq_eq_zero_iff, norm_eq_zero]

/-- **Norm-merit root equivalence**: for positive semidefinite diagonal `D` and `0 < ζ`,
$\Theta(x, y) = 0$ holds if and only if $(0, 0) \in F_{\beta, \rho}(x, y)$. -/
theorem ssnNormMerit_eq_zero_iff (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y = 0 ↔
      (0 : PrimalDualPair n m) ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair x y) :=
  (ssnNormMerit_eq_zero_iff_ssnNaturalMap_eq_zero c Q D l u A b ρ β ζ xk yk zk x y).trans
    (ssnNaturalMap_eq_zero_iff c Q hD_psd hD_diag l u A b ρ β hζ xk yk zk x y)

/-- Canonical linear isometric equivalence packing `PrimalDualPair n m` into
`EuclideanSpace ℝ (Fin n ⊕ Fin m)`. -/
noncomputable def pairToSumVec : PrimalDualPair n m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) where
  toFun p := WithLp.toLp 2 (Sum.elim (pairX p).ofLp (pairY p).ofLp)
  invFun v := mkPair (WithLp.toLp 2 (v.ofLp ∘ Sum.inl)) (WithLp.toLp 2 (v.ofLp ∘ Sum.inr))
  map_add' _ _ := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  left_inv _ := PrimalDualPair.ext rfl rfl
  right_inv _ := WithLp.ofLp_injective 2 <| funext fun s ↦ by cases s <;> rfl
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, norm_sq_primalDualPair,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; rfl

theorem pairToSumVec_def (p : PrimalDualPair n m) :
    pairToSumVec p = WithLp.toLp 2 (Sum.elim (pairX p).ofLp (pairY p).ofLp) := rfl
@[simp, grind =] theorem pairToSumVec_inl (p : PrimalDualPair n m) (i : Fin n) :
    pairToSumVec p (Sum.inl i) = pairX p i := rfl
@[simp, grind =] theorem pairToSumVec_inr (p : PrimalDualPair n m) (j : Fin m) :
    pairToSumVec p (Sum.inr j) = pairY p j := rfl
@[simp, grind =] theorem pairX_pairToSumVec_symm (v : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (i : Fin n) : pairX (pairToSumVec.symm v) i = v (Sum.inl i) := rfl
@[simp, grind =] theorem pairY_pairToSumVec_symm (v : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (j : Fin m) : pairY (pairToSumVec.symm v) j = v (Sum.inr j) := rfl
theorem ofLp_pairToSumVec_mkPair (x : Euc n) (y : Euc m) :
    (pairToSumVec (mkPair x y)).ofLp = Sum.elim x.ofLp y.ofLp := rfl

/-- Equivalence between the primal-dual SSN linear system
$M \begin{bsmallmatrix} d_x \\ d_y \end{bsmallmatrix} = -\widehat{F}_{\beta, \rho, \zeta}(x, y)$
and the negated-top-row saddle-point system `(3.7)` with block
$-G = -((I - \widehat{B}) + \zeta \widehat{B} H)$. -/
theorem ssn_saddle_form_eq_iff (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n)
    (y : Euc m) (BHat H : SqMat n) (dx : Euc n) (dy : Euc m) :
    let G := (1 - BHat) + ζ • (BHat * H)
    let uHat := ssnAuxPoint c Q l u A ρ β ζ xk zk x y
    (ssnClarkeMatrix ζ β A BHat H).toEuclideanLin (pairToSumVec (mkPair dx dy)) =
        -pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y) ↔
      (Matrix.fromBlocks (-G) (ζ • (BHat * Aᵀ)) (ζ • A) ((ζ * β⁻¹) • 1)).toEuclideanLin
          (pairToSumVec (mkPair dx dy)) =
        pairToSumVec (mkPair (x - softThreshold D ζ uHat)
          (ζ • (b - A.toEuclideanLin x - β⁻¹ • (y - yk)))) := by
  intro G uHat
  rw [← (WithLp.ofLp_injective 2).eq_iff, ← (WithLp.ofLp_injective 2).eq_iff, funext_iff,
    funext_iff, Sum.forall, Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [← neg_inj]
    simp only [PiLp.neg_apply, neg_neg, pairToSumVec_inl, pairX_ssnNaturalMap, pairX_mkPair,
      ssnClarkeMatrix_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
      ofLp_pairToSumVec_mkPair, Sum.elim_comp_inl, Sum.elim_comp_inr]
    change -((G *ᵥ dx.ofLp + (-ζ • (BHat * Aᵀ)) *ᵥ dy.ofLp) i) =
      (x - softThreshold D ζ uHat) i ↔
      (((-G) *ᵥ dx.ofLp + (ζ • (BHat * Aᵀ)) *ᵥ dy.ofLp) i) = (x - softThreshold D ζ uHat) i
    rw [Matrix.neg_mulVec, neg_smul, Matrix.neg_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply]
    constructor <;> intro h <;> linear_combination h
  · simp only [PiLp.neg_apply, pairToSumVec_inr, pairY_ssnNaturalMap, pairY_mkPair,
      ssnClarkeMatrix_def, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
      ofLp_pairToSumVec_mkPair, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr,
      PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    constructor <;> intro h <;> linear_combination h

/-- Single inexact Krylov–Armijo semismooth Newton step `(x, y) ↦ (xNext, yNext)` of Algorithm
`SSN`: selects $M \in \mathscr{M}_{k_j}$, computes `(dx, dy)` within the Krylov residual tolerance
$\min\{\eta_1, \|\widehat{F}\|^{1 + \eta_2}\}$, finds the smallest backtracking integer
`mArmijo : ℕ` satisfying the Armijo sufficient decrease inequality on `ssnNormMerit`, and sets
`xNext = x + (δ ^ mArmijo) • dx`, `yNext = y + (δ ^ mArmijo) • dy`. -/
def IsSSNStep (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β ζ η₁ η₂ μ δ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (xNext : Euc n) (yNext : Euc m) : Prop :=
  η₁ ∈ Set.Ioo 0 1 ∧ η₂ ∈ Set.Ioc 0 1 ∧ μ ∈ Set.Ioo 0 (1 / 2) ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < ζ ∧
    ∃ M ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y, ∃ (dx : Euc n) (dy : Euc m) (mArmijo : ℕ),
      ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
          pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ ≤
        min η₁ (‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ (1 + η₂)) ∧
      ssnNormMerit c Q D l u A b ρ β ζ xk yk zk (x + (δ ^ mArmijo) • dx) (y + (δ ^ mArmijo) • dy) ≤
        (1 - 2 * μ * δ ^ mArmijo) * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y ∧
      (∀ m' < mArmijo, ¬ (ssnNormMerit c Q D l u A b ρ β ζ xk yk zk
          (x + (δ ^ m') • dx) (y + (δ ^ m') • dy) ≤
        (1 - 2 * μ * δ ^ m') * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y)) ∧
      xNext = x + (δ ^ mArmijo) • dx ∧ yNext = y + (δ ^ mArmijo) • dy

theorem isSSNStep_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ η₁ η₂ μ δ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (xNext : Euc n) (yNext : Euc m) :
    IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk x y xNext yNext =
      (η₁ ∈ Set.Ioo 0 1 ∧ η₂ ∈ Set.Ioc 0 1 ∧ μ ∈ Set.Ioo 0 (1 / 2) ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < ζ ∧
        ∃ M ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y,
        ∃ (dx : Euc n) (dy : Euc m) (mArmijo : ℕ),
          ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
              pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ ≤
            min η₁ (‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ (1 + η₂)) ∧
          ssnNormMerit c Q D l u A b ρ β ζ xk yk zk
              (x + (δ ^ mArmijo) • dx) (y + (δ ^ mArmijo) • dy) ≤
            (1 - 2 * μ * δ ^ mArmijo) * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y ∧
          (∀ m' < mArmijo, ¬ (ssnNormMerit c Q D l u A b ρ β ζ xk yk zk
              (x + (δ ^ m') • dx) (y + (δ ^ m') • dy) ≤
            (1 - 2 * μ * δ ^ m') * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y)) ∧
          xNext = x + (δ ^ mArmijo) • dx ∧ yNext = y + (δ ^ mArmijo) • dy) := rfl
@[simp, grind =] theorem isSSNStep_iff {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ} {xk : Euc n} {yk : Euc m} {zk x : Euc n}
    {y : Euc m} {xNext : Euc n} {yNext : Euc m} :
    IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk x y xNext yNext ↔
      η₁ ∈ Set.Ioo 0 1 ∧ η₂ ∈ Set.Ioc 0 1 ∧ μ ∈ Set.Ioo 0 (1 / 2) ∧ δ ∈ Set.Ioo 0 1 ∧ 0 < ζ ∧
        ∃ M ∈ ssnClarkeMatrixSet c Q D l u A ρ β ζ xk zk x y,
        ∃ (dx : Euc n) (dy : Euc m) (mArmijo : ℕ),
          ‖M.toEuclideanLin (pairToSumVec (mkPair dx dy)) +
              pairToSumVec (ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y)‖ ≤
            min η₁ (‖ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y‖ ^ (1 + η₂)) ∧
          ssnNormMerit c Q D l u A b ρ β ζ xk yk zk
              (x + (δ ^ mArmijo) • dx) (y + (δ ^ mArmijo) • dy) ≤
            (1 - 2 * μ * δ ^ mArmijo) * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y ∧
          (∀ m' < mArmijo, ¬ (ssnNormMerit c Q D l u A b ρ β ζ xk yk zk
              (x + (δ ^ m') • dx) (y + (δ ^ m') • dy) ≤
            (1 - 2 * μ * δ ^ m') * ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y)) ∧
          xNext = x + (δ ^ mArmijo) • dx ∧ yNext = y + (δ ^ mArmijo) • dy := Iff.rfl

/-- **Strict merit decrease**: every `IsSSNStep` from a non-root point
`ssnNaturalMap ... x y ≠ 0` strictly decreases the merit function `ssnNormMerit`. -/
theorem IsSSNStep.ssnNormMerit_lt {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ} {xk : Euc n} {yk : Euc m} {zk x : Euc n}
    {y : Euc m} {xNext : Euc n} {yNext : Euc m}
    (hStep : IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk x y xNext yNext)
    (hne : ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y ≠ 0) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk xNext yNext <
      ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y := by
  obtain ⟨_, _, hμ, hδ, _, _, _, dx, dy, mArmijo, _, harm, _, rfl, rfl⟩ := hStep
  have hΘ_pos : 0 < ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y :=
    sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact harm.trans_lt (mul_lt_of_lt_one_left hΘ_pos
    (by linarith [mul_pos (mul_pos two_pos hμ.1) (pow_pos hδ.1 mArmijo)]))

/-- Unconditional merit non-increase `ssnNormMerit ... xNext yNext ≤ ssnNormMerit ... x y` along
any `IsSSNStep`. -/
theorem IsSSNStep.ssnNormMerit_le {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ} {xk : Euc n} {yk : Euc m} {zk x : Euc n}
    {y : Euc m} {xNext : Euc n} {yNext : Euc m}
    (hStep : IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk x y xNext yNext) :
    ssnNormMerit c Q D l u A b ρ β ζ xk yk zk xNext yNext ≤
      ssnNormMerit c Q D l u A b ρ β ζ xk yk zk x y := by
  by_cases hne : ssnNaturalMap c Q D l u A b ρ β ζ xk yk zk x y = 0
  · obtain ⟨_, _, _, _, _, _, _, dx, dy, mArmijo, _, harm, _, rfl, rfl⟩ := hStep
    have h0 := (ssnNormMerit_eq_zero_iff_ssnNaturalMap_eq_zero c Q D l u A b ρ β ζ xk yk zk
      x y).mpr hne
    rw [h0] at harm ⊢; linarith
  · exact (hStep.ssnNormMerit_lt hne).le

/-- **Stationary fixed-point witness**: at any exact subproblem solution
`(0, 0) ∈ pmmSubproblemMap ... (mkPair xStar yStar)`, `(xStar, yStar)` is a fixed point of
`IsSSNStep` with zero direction `(dx, dy) = (0, 0)` and unit step `mArmijo = 0`. -/
theorem isSSNStep_self_of_zero_mem_pmmSubproblemMap (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) {ζ η₁ η₂ μ δ : ℝ}
    (hη₁ : η₁ ∈ Set.Ioo 0 1) (hη₂ : η₂ ∈ Set.Ioc 0 1) (hμ : μ ∈ Set.Ioo 0 (1 / 2))
    (hδ : δ ∈ Set.Ioo 0 1) (hζ : 0 < ζ) (xk : Euc n) (yk : Euc m) (zk xStar : Euc n) (yStar : Euc m)
    (hSol : (0 : PrimalDualPair n m) ∈
      pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair xStar yStar)) :
    IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk xStar yStar xStar yStar := by
  obtain ⟨M, hM⟩ := nonempty_ssnClarkeMatrixSet c Q hD_psd hBox A ρ β hζ xk zk xStar yStar
  have hF0 := (ssnNaturalMap_eq_zero_iff c Q hD_psd hD_diag l u A b ρ β hζ xk yk zk
    xStar yStar).mpr hSol
  have hΘ0 := (ssnNormMerit_eq_zero_iff_ssnNaturalMap_eq_zero c Q D l u A b ρ β ζ xk yk zk
    xStar yStar).mpr hF0
  refine ⟨hη₁, hη₂, hμ, hδ, hζ, M, hM, 0, 0, 0, ?_, by simp [hΘ0],
    fun m' hm' ↦ absurd hm' (Nat.not_lt_zero m'), by simp, by simp⟩
  rw [hF0, mkPair_zero, map_zero, map_zero, add_zero, norm_zero, norm_zero,
    Real.zero_rpow (by linarith [hη₂.1] : 1 + η₂ ≠ 0), min_eq_right hη₁.1.le]

/-- Trajectory predicate for Algorithm `SSN` initialized at `(xk, yk)`. -/
def IsSSNTrajectory (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β ζ η₁ η₂ μ δ : ℝ) (xk : Euc n) (yk : Euc m) (zk : Euc n) (xSeq : ℕ → Euc n)
    (ySeq : ℕ → Euc m) : Prop :=
  xSeq 0 = xk ∧ ySeq 0 = yk ∧ ∀ j : ℕ, IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk
    (xSeq j) (ySeq j) (xSeq (j + 1)) (ySeq (j + 1))

theorem isSSNTrajectory_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ η₁ η₂ μ δ : ℝ) (xk : Euc n) (yk : Euc m) (zk : Euc n) (xSeq : ℕ → Euc n)
    (ySeq : ℕ → Euc m) :
    IsSSNTrajectory c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk xSeq ySeq =
      (xSeq 0 = xk ∧ ySeq 0 = yk ∧ ∀ j : ℕ, IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk
        (xSeq j) (ySeq j) (xSeq (j + 1)) (ySeq (j + 1))) := rfl
@[simp, grind =] theorem isSSNTrajectory_iff {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ} {xk : Euc n} {yk : Euc m} {zk : Euc n}
    {xSeq : ℕ → Euc n} {ySeq : ℕ → Euc m} :
    IsSSNTrajectory c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk xSeq ySeq ↔
      xSeq 0 = xk ∧ ySeq 0 = yk ∧ ∀ j : ℕ, IsSSNStep c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk
        (xSeq j) (ySeq j) (xSeq (j + 1)) (ySeq (j + 1)) := Iff.rfl

/-- Monotone non-increase of `ssnNormMerit` along any `IsSSNTrajectory`. -/
theorem IsSSNTrajectory.ssnNormMerit_antitone {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ}
    {xk : Euc n} {yk : Euc m} {zk : Euc n} {xSeq : ℕ → Euc n} {ySeq : ℕ → Euc m}
    (hTraj : IsSSNTrajectory c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk xSeq ySeq) :
    Antitone (fun j : ℕ ↦ ssnNormMerit c Q D l u A b ρ β ζ xk yk zk (xSeq j) (ySeq j)) :=
  antitone_nat_of_succ_le fun j ↦ (hTraj.2.2 j).ssnNormMerit_le

/-- Convergence of the nonnegative monotone merit sequence along any `IsSSNTrajectory`. -/
theorem IsSSNTrajectory.exists_tendsto_ssnNormMerit {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {b : Euc m} {ρ β ζ η₁ η₂ μ δ : ℝ}
    {xk : Euc n} {yk : Euc m} {zk : Euc n} {xSeq : ℕ → Euc n} {ySeq : ℕ → Euc m}
    (hTraj : IsSSNTrajectory c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk xSeq ySeq) :
    ∃ L ≥ 0, Tendsto
      (fun j : ℕ ↦ ssnNormMerit c Q D l u A b ρ β ζ xk yk zk (xSeq j) (ySeq j)) atTop (𝓝 L) := by
  have hb : BddBelow (Set.range fun j : ℕ ↦
      ssnNormMerit c Q D l u A b ρ β ζ xk yk zk (xSeq j) (ySeq j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact ssnNormMerit_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  have hlim := tendsto_atTop_ciInf hTraj.ssnNormMerit_antitone hb
  exact ⟨_, ge_of_tendsto hlim (.of_forall fun _ ↦
    ssnNormMerit_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _), hlim⟩

/-- Existence of a stationary `IsSSNTrajectory` satisfying the stopping criterion
`Metric.infDist 0 (pmmSubproblemMap ...) ≤ ε` for every `ε ≥ 0` whenever `(xk, yk, zk)` is a KKT
zero of `kktOperator c Q D l u A b`. -/
theorem exists_stationary_isSSNTrajectory (c : Euc n) (Q : SqMat n)
    {D : SqMat n} (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) (ρ : ℝ) {β ζ η₁ η₂ μ δ : ℝ}
    (hβ : 0 < β) (hη₁ : η₁ ∈ Set.Ioo 0 1) (hη₂ : η₂ ∈ Set.Ioc 0 1)
    (hμ : μ ∈ Set.Ioo 0 (1 / 2)) (hδ : δ ∈ Set.Ioo 0 1) (hζ : 0 < ζ)
    {xk : Euc n} {yk : Euc m} {zk : Euc n}
    (hKKT : mkTriple xk yk zk ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b)) :
    IsSSNTrajectory c Q D l u A b ρ β ζ η₁ η₂ μ δ xk yk zk (fun _ ↦ xk) (fun _ ↦ yk) ∧
      ∀ {ε : ℝ}, 0 ≤ ε → Metric.infDist (0 : PrimalDualPair n m)
        (pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair xk yk)) ≤ ε := by
  obtain ⟨hopt_grad, hAx, hbox_sub⟩ := mem_zeroSet_kktOperator_iff.mp hKKT
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hopt_grad hAx hbox_sub
  rw [mem_subdifferential_charIndicator_iff] at hbox_sub
  have hproj_eq : boxProj l u (β⁻¹ • zk + xk) = xk := by
    rw [extendedEuclideanBoxProj_eq_hilbertProjection hBox (β⁻¹ • zk + xk), eq_comm,
      GameTheory.eq_hilbertProjection_iff (nonempty_extendedBox_iff.mpr hBox)
        (isComplete_extendedBox l u) (convex_extendedBox l u)]
    refine ⟨hbox_sub.1, fun k hk ↦ ?_⟩
    rw [add_sub_cancel_right, real_inner_smul_left, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβ.le) (by
      rw [inner_sub_left]
      linarith [show ⟪k, zk⟫_ℝ ≤ ⟪xk, zk⟫_ℝ by simpa [innerₗ_apply_apply] using hbox_sub.2 k hk])
  have hSol : (0 : PrimalDualPair n m) ∈
      pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair xk yk) := by
    rw [mem_pmmSubproblemMap_iff]
    simp only [pairX_mkPair, pairY_mkPair, pairX_zero, pairY_zero, zero_sub, sub_self, smul_zero,
      add_zero]
    refine ⟨?_, by rw [hAx, sub_self]⟩
    rwa [show pmmResidual c Q l u A ρ β xk zk xk yk =
        Q.toEuclideanLin xk + c - Aᵀ.toEuclideanLin yk + zk by
      rw [pmmResidual_def, sub_self, smul_zero, add_zero, hproj_eq]; abel]
  have hStep := isSSNStep_self_of_zero_mem_pmmSubproblemMap c Q hD_psd hD_diag hBox A b ρ β
    hη₁ hη₂ hμ hδ hζ xk yk zk xk yk hSol
  exact ⟨⟨rfl, rfl, fun _ ↦ hStep⟩, fun {_} hε ↦ (Metric.infDist_zero_of_mem hSol).le.trans hε⟩

/-- **Concrete 2D non-stationary intended-domain SSN witness**: on `n = 2`, `m = 1` with mixed
extended box `[-2, 2] × [0, ∞)` and separable $\ell_1$ regularizer `D = diag(1, 0)`, all standing
QP assumptions hold, and from `x = (0, 2)`, `y = 0` (`ssnNormMerit = 20`) one exact `IsSSNStep`
reaches the exact subproblem solution `(0, 0)` (`ssnNormMerit = 0`). -/
theorem exists_nontrivial_isSSNStep_witness :
    let c : Euc 2 := 0; let Q : SqMat 2 := 1; let D : SqMat 2 := Matrix.diagonal ![1, 0]
    let l : Fin 2 → EReal := ![(-2 : EReal), (0 : EReal)]
    let u : Fin 2 → EReal := ![(2 : EReal), ⊤]
    let A : Mat[1, 2] := Matrix.of ![![1, 1]]; let b : Euc 1 := 0
    let x : Euc 2 := !₂[0, 2]; let y : Euc 1 := 0
    Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ IsExtendedBox l u ∧
      IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧
      ssnNaturalMap c Q D l u A b 1 1 1 0 0 0 x y ≠ 0 ∧
      ssnNormMerit c Q D l u A b 1 1 1 0 0 0 x y = 20 ∧
      IsSSNStep c Q D l u A b 1 1 1 (1 / 2) 1 (1 / 4) (1 / 2) 0 0 0 x y 0 0 ∧
      ssnNormMerit c Q D l u A b 1 1 1 0 0 0 0 0 = 0 := by
  intro c Q D l u A b x y
  have hQ : Q.PosSemidef := posSemidef_one
  have hD_psd : D.PosSemidef := posSemidef_diagonal_of_nonneg fun i ↦ by fin_cases i <;> norm_num
  have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
  have hBox : IsExtendedBox l u := fun i ↦ by
    fin_cases i
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top (-2), EReal.coe_ne_bot 2⟩
    · exact ⟨le_top, EReal.coe_ne_top 0, top_ne_bot⟩
  have h0_mem : (0 : Euc 2) ∈ extendedBox l u := fun i ↦ by fin_cases i <;> simp [l, u]
  have hPrimal : IsPrimalFeasible l u A b := ⟨0, h0_mem, by simp [b]⟩
  have hDual : IsDualFeasible c Q D l u A b := by
    refine ⟨0, 0, 0, (bot_lt_dualObjective_iff c Q hD_psd hD_diag hBox A b 0 0 0).mpr ⟨?_, ?_⟩⟩
    · refine lt_of_le_of_lt (TauCeti.fenchelConjugate_le _ fun z ↦ ?_) (EReal.coe_lt_top 0)
      by_cases hz : z ∈ extendedBox l u <;> simp [hz]
    · intro i; fin_cases i <;> simp [c, Q, D, A]
  have hx_mem : x ∈ extendedBox l u := fun i ↦ by fin_cases i <;> simp [l, u, x]
  have hres_x : pmmResidual c Q l u A 1 1 0 0 x y = !₂[0, 4] := by
    rw [pmmResidual_def]
    simp only [smul_zero, zero_add, one_smul, sub_zero, inv_one, c,
      extendedEuclideanBoxProj_eq_self hx_mem]
    ext i; fin_cases i <;> simp [Q, y, x, Matrix.toLpLin_apply]; norm_num
  have huHat_x : ssnAuxPoint c Q l u A 1 1 1 0 0 x y = !₂[0, -2] := by
    rw [ssnAuxPoint_def, hres_x]; ext i; fin_cases i <;> simp [x]; norm_num
  have hsoft_x : softThreshold D 1 (ssnAuxPoint c Q l u A 1 1 1 0 0 x y) = !₂[0, -2] := by
    rw [huHat_x]; ext i; fin_cases i
    · simp [D]
    · simp [D, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]
  have hAx : A.toEuclideanLin x = !₂[2] := by ext j; fin_cases j; simp [A, x, Matrix.toLpLin_apply]
  have hF_x : ssnNaturalMap c Q D l u A b 1 1 1 0 0 0 x y = mkPair !₂[0, 4] !₂[2] := by
    rw [ssnNaturalMap_def, hsoft_x, hAx]; congr 1
    · ext i; fin_cases i <;> simp [x]; norm_num
    · ext j; fin_cases j; simp [y, b]
  have hΘ_x : ssnNormMerit c Q D l u A b 1 1 1 0 0 0 x y = 20 := by
    rw [ssnNormMerit_def, hF_x, norm_mkPair_sq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num
  have hF_ne : ssnNaturalMap c Q D l u A b 1 1 1 0 0 0 x y ≠ 0 := by
    intro h0; rw [ssnNormMerit_def, h0, norm_zero, zero_pow two_ne_zero] at hΘ_x; norm_num at hΘ_x
  have hSol0 : (0 : PrimalDualPair 2 1) ∈
      pmmSubproblemMap c Q D l u A b 1 1 0 0 0 (mkPair 0 0) := by
    rw [mem_pmmSubproblemMap_iff]
    simp only [pairX_mkPair, pairY_mkPair, pairX_zero, pairY_zero, zero_sub]
    rw [show pmmResidual c Q l u A 1 1 0 0 0 0 = 0 by
      rw [pmmResidual_def]; simp [smul_zero, add_zero, extendedEuclideanBoxProj_eq_self h0_mem, c,
        Q], neg_zero]
    refine ⟨(mem_subdifferential_l1RegEReal_iff hD_psd hD_diag).mpr fun i ↦ ?_, by simp [b]⟩
    fin_cases i <;> simp [D]
  have hΘ_0 : ssnNormMerit c Q D l u A b 1 1 1 0 0 0 0 0 = 0 :=
    (ssnNormMerit_eq_zero_iff c Q hD_psd hD_diag l u A b 1 1 zero_lt_one 0 0 0 0 0).mpr hSol0
  have hmem_M := ssnClarkeMatrix_choice_mem_ssnClarkeMatrixSet c Q hD_psd hBox A 1 1 zero_lt_one
    0 0 x y
  dsimp only at hmem_M
  set uHat := ssnAuxPoint c Q l u A 1 1 1 0 0 x y
  set B := Matrix.diagonal (fun i : Fin 2 ↦
    if l i < (((1 : ℝ)⁻¹ • (0 : Euc 2) + x) i : EReal) ∧
      (((1 : ℝ)⁻¹ • (0 : Euc 2) + x) i : EReal) < u i then (1 : ℝ) else 0)
  set BHat := Matrix.diagonal (fun i : Fin 2 ↦
    if 1 * D i i < |uHat i| ∨ D i i = 0 then (1 : ℝ) else 0)
  set H := Q + (1 + (1 : ℝ)⁻¹) • (1 : SqMat 2) - (1 : ℝ) • B
  have hB_eq : B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B, l, u, x]
  have hH_eq : H = (2 : ℝ) • (1 : SqMat 2) := by
    dsimp only [H]; rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num
  have hBHat_eq : BHat = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [BHat, D, uHat, huHat_x]
  let dx : Euc 2 := !₂[0, -2]; let dy : Euc 1 := 0
  have hexact : (ssnClarkeMatrix 1 1 A BHat H).toEuclideanLin (pairToSumVec (mkPair dx dy)) +
      pairToSumVec (ssnNaturalMap c Q D l u A b 1 1 1 0 0 0 x y) = 0 := by
    rw [hF_x, ssnClarkeMatrix_def, hH_eq, hBHat_eq]; ext s; cases s with
    | inl i =>
      fin_cases i <;>
        simp [Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, ofLp_pairToSumVec_mkPair,
          dx, dy, A, Matrix.mulVec, dotProduct]; norm_num
    | inr j =>
      fin_cases j
      simp [Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, ofLp_pairToSumVec_mkPair, dx, dy, A]
  have hStep : IsSSNStep c Q D l u A b 1 1 1 (1 / 2) 1 (1 / 4) (1 / 2) 0 0 0 x y 0 0 := by
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, zero_lt_one,
      ssnClarkeMatrix 1 1 A BHat H, hmem_M, dx, dy, 0, ?_, ?_,
      fun m' hm' ↦ absurd hm' (Nat.not_lt_zero m'),
      by ext i; fin_cases i <;> simp [x, dx], by simp [y, dy]⟩
    · rw [hexact, norm_zero]; exact le_min (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hx_add : x + ((1 / 2 : ℝ) ^ 0) • dx = 0 := by ext i; fin_cases i <;> simp [x, dx]
      have hy_add : y + ((1 / 2 : ℝ) ^ 0) • dy = 0 := by simp [y, dy]
      rw [hx_add, hy_add, hΘ_0, hΘ_x]; norm_num
  exact ⟨hQ, hD_psd, hD_diag, hBox, hPrimal, hDual, hF_ne, hΘ_x, hStep, hΘ_0⟩

end MeritFunctionsAndSSNAlgorithm

end Papers.arxiv_2201_10211
