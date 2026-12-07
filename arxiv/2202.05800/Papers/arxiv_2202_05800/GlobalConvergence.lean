module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05800.ConvexDefs

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# SHED Algorithm for Convex Federated Optimization and Global Convergence

Formalization of the SHED renewal and incremental eigenvector-sharing schedules, convex-regime
local and global spectral Hessian approximations, Armijo backtracking sufficient decrease, global
gradient and iterate convergence to the unique minimizer, and a two-agent heterogeneous quadratic
counterexample clarifying the averaged smoothness constant (`arXiv:2202.05800v2`).

## Main declarations

* **Renewal and incremental sharing schedules**: `lastRenewal`, `shedEEPCount`.
* **Convex-regime spectral Hessian approximations**: `cvxTailRho`, `cvxLocalApprox`,
  `cvxGlobalApprox`, `cvxRhoBar`, `cvxMinEigBar`, `cvxRhoBar_le_avgSmooth`.
* **SHED trajectory and step-size dynamics**: `shedTrajectory`, `shedHessianApprox`, `shedRhoBar`,
  `shedMinEigBar`, `shedStepSize`, `shedRhoBar_le_avgSmooth`, `shedHessianApprox_le_avgSmooth`.
* **Sufficient decrease and global convergence**: `armijoDescent_of_loewner_bounds`,
  `shed_sufficient_decrease_of_smoothBound`, `shed_sufficient_decrease`,
  `fedCost_shedTrajectory_antitone`, `shed_gradient_tendsto_zero`, `shed_tendsto_minimizer`.
* **Heterogeneous smoothness counterexample**: `heteroQuadCost`,
  `heteroQuadCost_isFedSmoothStronglyConvex`, `fedCost_heteroQuadCost`,
  `fedCost_heteroQuadCost_isLocalSmoothStronglyConvex`, `shed_smoothness_counterexample`.

## Source correspondence

Corresponds to `JMLR/section_5.tex` and `JMLR/Appendix_A.tex`
(`arXiv:2202.05800v2`):
* Algorithm 2 and Eqs. (26)–(30) (`section_5.tex:2–59`):
  `lastRenewal`, `shedEEPCount`, `cvxTailRho`, `cvxLocalApprox`, `cvxGlobalApprox`,
  `shedTrajectory`.
* Lemma 11 and Eqs. (39)–(40) (`Appendix_A.tex:3–15`):
  `armijoDescent_of_loewner_bounds`, `shed_sufficient_decrease_of_smoothBound`,
  `shed_sufficient_decrease`.
* Theorem 8 (`section_5.tex:62–70`, `Appendix_A.tex:16`):
  `shed_gradient_tendsto_zero`, `shed_tendsto_minimizer`.

## Formalization Notes

* **`JMLR/section_5.tex:60` and Lemma 11 (`Appendix_A.tex:3–15`) smoothness constant**:
  `section_5.tex:60` states that $\hat{\mathbf{H}}_t \leq K \mathbf{I}$ where $K$ is the
  smoothness constant of the global objective $f$, and Lemma 11 gives the sufficient
  decrease $\gamma_t = \alpha \beta (\bar{\rho}_t / K^2) \omega^2$ in terms of $K$. When agents
  have heterogeneous local Hessians, $\hat{\mathbf{H}}_t \leq K \mathbf{I}$ can fail for the
  minimal global smoothness constant $K$ of $f$, and the decrease bound at that $K$ can also
  fail; using the average local smoothness constant $\bar{K} = \frac{1}{M}\sum_{i=1}^M K_i$
  (`avgSmooth K`) validates both $\hat{\mathbf{H}}_t \leq \bar{K} \mathbf{I}$ and
  Lemma 11 unconditionally. See `shed_smoothness_counterexample`.
* **`Appendix_A.tex:16` non-convergence step**: the proof derives from
  $\|\mathbf{g}_t\| \not\to 0$ that $\|\mathbf{g}_t\| > \epsilon$ holds for all $t$, whereas only
  infinitely many $t$ satisfy $\|\mathbf{g}_t\| \geq \epsilon$. Combining monotonicity
  $f(\boldsymbol{\theta}^{t+1}) \leq f(\boldsymbol{\theta}^t)$ at every step with the uniform
  lower bound $\bar{\rho}_t \geq \bar{\kappa} > 0$ resolves this step and yields full
  convergence.
-/

public section

namespace Papers.arxiv_2202_05800

open Filter InnerProductSpace Matrix Optimization
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

section SHEDConvex

private lemma dotProduct_self_ofLp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma dotProduct_smul_one_mulVec {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp) = c * ‖v‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp]

/-- Most recent Hessian renewal iteration `k_t ≤ t` in renewal set `I` (defaulting to `0` at
`t = 0`). -/
@[expose]
noncomputable def lastRenewal (I : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => by classical exact if t + 1 ∈ I then t + 1 else lastRenewal I t

/-- At iteration `0`, `lastRenewal I 0 = 0`. -/
@[simp]
theorem lastRenewal_zero (I : Set ℕ) : lastRenewal I 0 = 0 := rfl

/-- When `t + 1 ∈ I`, `lastRenewal I (t + 1) = t + 1`. -/
theorem lastRenewal_succ_of_mem {I : Set ℕ} {t : ℕ} (ht : t + 1 ∈ I) :
    lastRenewal I (t + 1) = t + 1 := by classical simp [lastRenewal, ht]

/-- When `t + 1 ∉ I`, `lastRenewal I (t + 1) = lastRenewal I t`. -/
theorem lastRenewal_succ_of_not_mem {I : Set ℕ} {t : ℕ} (ht : t + 1 ∉ I) :
    lastRenewal I (t + 1) = lastRenewal I t := by classical simp [lastRenewal, ht]

/-- Renewal index never exceeds the current iteration: `lastRenewal I t ≤ t`. -/
theorem lastRenewal_le (I : Set ℕ) : ∀ t : ℕ, lastRenewal I t ≤ t
  | 0 => le_rfl
  | t + 1 => by
      classical by_cases ht : t + 1 ∈ I
      · simp [lastRenewal, ht]
      · simp only [lastRenewal, ht, ↓reduceIte]; exact (lastRenewal_le I t).trans (Nat.le_succ t)

/-- Whenever `0 ∈ I`, every `lastRenewal I t` belongs to `I`. -/
theorem lastRenewal_mem {I : Set ℕ} (hI : 0 ∈ I) : ∀ t : ℕ, lastRenewal I t ∈ I
  | 0 => hI
  | t + 1 => by
      classical by_cases ht : t + 1 ∈ I
      · simp [lastRenewal, ht]
      · simp [lastRenewal, ht, lastRenewal_mem hI t]

/-- Dichotomy for consecutive renewal indices. -/
theorem lastRenewal_succ_cases (I : Set ℕ) (t : ℕ) :
    lastRenewal I (t + 1) = lastRenewal I t ∨ lastRenewal I (t + 1) = t + 1 := by
  classical by_cases ht : t + 1 ∈ I
  · exact Or.inr (lastRenewal_succ_of_mem ht)
  · exact Or.inl (lastRenewal_succ_of_not_mem ht)

/-- Monotonicity of `lastRenewal I`. -/
theorem lastRenewal_monotone (I : Set ℕ) : Monotone (lastRenewal I) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rcases lastRenewal_succ_cases I t with h | h
  · rw [h]
  · rw [h]; exact (lastRenewal_le I t).trans (Nat.le_succ t)

/-- Cumulative number of eigenvector–eigenvalue pairs shared by each agent since the most recent
renewal (`q_t^{(i)}`). -/
@[expose]
noncomputable def shedEEPCount {M : ℕ} (I : Set ℕ) (d : ℕ → Fin M → ℕ) : ℕ → Fin M → ℕ
  | 0 => d 0
  | t + 1 => fun i ↦ by
      classical exact (if t + 1 ∈ I then 0 else shedEEPCount I d t i) + d (t + 1) i

/-- Initial EEP count at `t = 0`. -/
@[simp]
theorem shedEEPCount_zero {M : ℕ} (I : Set ℕ) (d : ℕ → Fin M → ℕ) :
    shedEEPCount I d 0 = d 0 := rfl

/-- At a renewal iteration `t + 1 ∈ I`, `shedEEPCount` resets before adding `d (t + 1) i`. -/
theorem shedEEPCount_succ_of_mem {M : ℕ} {I : Set ℕ} (d : ℕ → Fin M → ℕ) {t : ℕ}
    (ht : t + 1 ∈ I) (i : Fin M) : shedEEPCount I d (t + 1) i = d (t + 1) i := by
  classical simp [shedEEPCount, ht]

/-- Between renewals (`t + 1 ∉ I`), `shedEEPCount` accumulates incrementally. -/
theorem shedEEPCount_succ_of_not_mem {M : ℕ} {I : Set ℕ} (d : ℕ → Fin M → ℕ) {t : ℕ}
    (ht : t + 1 ∉ I) (i : Fin M) :
    shedEEPCount I d (t + 1) i = shedEEPCount I d t i + d (t + 1) i := by
  classical simp [shedEEPCount, ht]

/-- Convex-regime tail approximation parameter $\hat{\rho} = \lambda_{\min(q, n-1)}(H)$
(`0`-indexed). -/
@[expose]
noncomputable def cvxTailRho {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : ℝ :=
  hH.isHermitian.eigenvalues₀
    ⟨min q (n - 1), by
      simpa using (min_le_right q (n - 1)).trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩

/-- Definitional expansion of `cvxTailRho`. -/
theorem cvxTailRho_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    cvxTailRho H hH q =
      hH.isHermitian.eigenvalues₀
        ⟨min q (n - 1), by
          simpa using (min_le_right q (n - 1)).trans_lt
            (Nat.sub_lt (NeZero.pos n) Nat.one_pos)⟩ := rfl

/-- `cvxTailRho` is strictly positive whenever `H` is positive definite. -/
theorem cvxTailRho_pos {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : 0 < cvxTailRho H hH q := by
  rw [cvxTailRho_def, ← hH.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues_pos _

/-- Smallest eigenvalue $\lambda_{n-1}(H)$ is at most `cvxTailRho H hH q`. -/
theorem min_eigenvalue_le_cvxTailRho {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    hH.isHermitian.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤
      cvxTailRho H hH q :=
  hH.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; exact min_le_right q (n - 1))

/-- `cvxTailRho H hH q` is at most the largest eigenvalue $\lambda_0(H)$. -/
theorem cvxTailRho_le_max_eigenvalue {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    cvxTailRho H hH q ≤ hH.isHermitian.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩ :=
  hH.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)

/-- Every retained head eigenvalue (`k < q`) dominates `cvxTailRho H hH q`. -/
theorem cvxTailRho_le_eigenvalues₀_of_lt {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) (k : Fin (Fintype.card (Fin n))) (hk : (k : ℕ) < q) :
    cvxTailRho H hH q ≤ hH.isHermitian.eigenvalues₀ k :=
  hH.isHermitian.eigenvalues₀_antitone
    (by rw [Fin.le_def]; exact le_min hk.le (Nat.le_pred_of_lt (by simpa using k.isLt)))

/-- `cvxTailRho H hH q` dominates every discarded tail eigenvalue (`q ≤ k`). -/
theorem eigenvalues₀_le_cvxTailRho_of_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) (k : Fin (Fintype.card (Fin n))) (hk : q ≤ (k : ℕ)) :
    hH.isHermitian.eigenvalues₀ k ≤ cvxTailRho H hH q := by
  refine hH.isHermitian.eigenvalues₀_antitone ?_
  rw [Fin.le_def]
  have hqn : q ≤ n - 1 := hk.trans (Nat.le_pred_of_lt (by simpa using k.isLt))
  simpa [min_eq_left hqn] using hk

private lemma eigenvalues₀_zero_le_of_le_smul {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) {K : ℝ} (hHK : H ≤ K • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    hH.isHermitian.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩ ≤ K := by
  let k₀ : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using NeZero.pos n⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v₀ := hH.isHermitian.eigenvectorBasis (e k₀)
  have hv₀ : ‖v₀‖ = 1 := hH.isHermitian.eigenvectorBasis.norm_eq_one (e k₀)
  have hmul : H *ᵥ v₀.ofLp = hH.isHermitian.eigenvalues₀ k₀ • v₀.ofLp := by
    have hm := hH.isHermitian.mulVec_eigenvectorBasis (e k₀)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hHK v₀.ofLp
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, dotProduct_smul_one_mulVec, hv₀,
    one_pow, mul_one, mul_one] at hquad
  exact hquad

private lemma smul_le_eigenvalues₀_last_of_smul_le {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) {κ : ℝ}
    (hκH : κ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H) :
    κ ≤ hH.isHermitian.eigenvalues₀
      ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let kn : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let vn := hH.isHermitian.eigenvectorBasis (e kn)
  have hvn : ‖vn‖ = 1 := hH.isHermitian.eigenvectorBasis.norm_eq_one (e kn)
  have hmul : H *ᵥ vn.ofLp = hH.isHermitian.eigenvalues₀ kn • vn.ofLp := by
    have hm := hH.isHermitian.mulVec_eigenvectorBasis (e kn)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hm
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hκH vn.ofLp
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_self_ofLp, dotProduct_smul_one_mulVec, hvn,
    one_pow, mul_one, mul_one] at hquad
  exact hquad

/-- Convex-regime local top-`q` Hessian approximation using tail parameter `cvxTailRho H hH q`. -/
@[expose]
noncomputable def cvxLocalApprox {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  spectralTruncApprox H hH (cvxTailRho H hH q) q

/-- Definitional expansion of `cvxLocalApprox`. -/
theorem cvxLocalApprox_def {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    cvxLocalApprox H hH q = spectralTruncApprox H hH (cvxTailRho H hH q) q := rfl

/-- `cvxLocalApprox H hH q` is positive definite for all `q : ℕ`. -/
theorem cvxLocalApprox_posDef {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : (cvxLocalApprox H hH q).PosDef :=
  spectralTruncApprox_posDef H hH (cvxTailRho_pos H hH q) q

/-- `cvxLocalApprox H hH q` is symmetric for all `q : ℕ`. -/
theorem cvxLocalApprox_isSymm {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : (cvxLocalApprox H hH q).IsSymm :=
  spectralTruncApprox_isSymm H hH (cvxTailRho H hH q) q

/-- `cvxLocalApprox H hH q` is Hermitian for all `q : ℕ`. -/
theorem cvxLocalApprox_isHermitian {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : (cvxLocalApprox H hH q).IsHermitian :=
  spectralTruncApprox_isHermitian H hH (cvxTailRho H hH q) q

/-- Lower Loewner bound `cvxTailRho H hH q • 1 ≤ cvxLocalApprox H hH q`. -/
theorem smul_le_cvxLocalApprox {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    cvxTailRho H hH q • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ cvxLocalApprox H hH q :=
  smul_le_spectralTruncApprox_of_head H hH (cvxTailRho H hH q) q
    (cvxTailRho_le_eigenvalues₀_of_lt H hH q)

/-- Loewner majorization `H ≤ cvxLocalApprox H hH q` for all `q : ℕ`. -/
theorem le_cvxLocalApprox {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) : H ≤ cvxLocalApprox H hH q :=
  le_spectralTruncApprox H hH (cvxTailRho H hH q) q (eigenvalues₀_le_cvxTailRho_of_le H hH q)

/-- Smoothness upper Loewner bound `cvxLocalApprox H hH q ≤ K₀ • 1` whenever `H ≤ K₀ • 1`. -/
theorem cvxLocalApprox_le_smul {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) {K₀ : ℝ} (hHK : H ≤ K₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    cvxLocalApprox H hH q ≤ K₀ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 := spectralTruncApprox_le_smul H hH (cvxTailRho H hH q) q
    (cvxTailRho_le_max_eigenvalue H hH q)
  refine h1.trans ?_; rw [Matrix.le_iff, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (eigenvalues₀_zero_le_of_le_smul hH hHK))

/-- Operator-norm error bound `‖cvxLocalApprox H hH q - H‖ ≤ cvxTailRho H hH q - λ_{n-1}(H)`
for all `q : ℕ`. -/
theorem l2_opNorm_cvxLocalApprox_sub_le {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (q : ℕ) :
    ‖cvxLocalApprox H hH q - H‖ ≤ cvxTailRho H hH q -
      hH.isHermitian.eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  by_cases hq : q < n
  · have hkn := min_eigenvalue_le_cvxTailRho H hH q
    have hqn : q ≤ n - 1 := Nat.le_pred_of_lt hq
    have heq : hH.isHermitian.eigenvalues₀ ⟨q, by simpa using hq⟩ = cvxTailRho H hH q := by
      rw [cvxTailRho_def]; congr 1; ext; exact (min_eq_left hqn).symm
    exact (l2_opNorm_spectralTruncApprox_sub H hH (cvxTailRho H hH q) hq (by linarith)).le
  · push Not at hq
    rw [cvxLocalApprox_def, l2_opNorm_spectralTruncApprox_sub_of_le H hH _ hq]
    exact sub_nonneg.mpr (min_eigenvalue_le_cvxTailRho H hH q)

/-- Global aggregated Hessian approximation $\hat{H} = \frac{1}{M}\sum_{i=1}^M \hat{H}^{(i)}$ in
the convex regime. -/
@[expose]
noncomputable def cvxGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef)
    (q : Fin M → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fedAvgMatrix (fun i ↦ cvxLocalApprox (H i) (hH i) (q i))

/-- Definitional expansion of `cvxGlobalApprox`. -/
theorem cvxGlobalApprox_def {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    cvxGlobalApprox H hH q = fedAvgMatrix (fun i ↦ cvxLocalApprox (H i) (hH i) (q i)) := rfl

/-- Average tail approximation parameter
$\bar{\rho} = \frac{1}{M}\sum_{i=1}^M \hat{\rho}^{(i)}$. -/
@[expose]
noncomputable def cvxRhoBar {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, cvxTailRho (H i) (hH i) (q i)

/-- Definitional expansion of `cvxRhoBar`. -/
theorem cvxRhoBar_def {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    cvxRhoBar H hH q = (M : ℝ)⁻¹ * ∑ i : Fin M, cvxTailRho (H i) (hH i) (q i) := rfl

/-- Average smallest local eigenvalue $\bar{\lambda}_n = \frac{1}{M} \sum_{i=1}^M \lambda_n^{(i)}$
(`0`-indexed at `n - 1`). -/
@[expose]
noncomputable def cvxMinEigBar {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M,
    (hH i).isHermitian.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional expansion of `cvxMinEigBar`. -/
theorem cvxMinEigBar_def {M n : ℕ} [NeZero n] (H : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ i, (H i).PosDef) :
    cvxMinEigBar H hH = (M : ℝ)⁻¹ * ∑ i : Fin M,
      (hH i).isHermitian.eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
  rfl

/-- Strict positivity of `cvxRhoBar` when `[NeZero M]` and `[NeZero n]`. -/
theorem cvxRhoBar_pos {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    0 < cvxRhoBar H hH q :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))
    (Finset.sum_pos (fun i _ ↦ cvxTailRho_pos (H i) (hH i) (q i)) Finset.univ_nonempty)

/-- Positive definiteness of `cvxGlobalApprox H hH q` when `[NeZero M]` and `[NeZero n]`. -/
theorem cvxGlobalApprox_posDef {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    (cvxGlobalApprox H hH q).PosDef :=
  fedAvgMatrix_posDef fun i ↦ cvxLocalApprox_posDef (H i) (hH i) (q i)

/-- Symmetry of `cvxGlobalApprox H hH q`. -/
theorem cvxGlobalApprox_isSymm {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    (cvxGlobalApprox H hH q).IsSymm := by
  rw [cvxGlobalApprox_def, fedAvgMatrix_def]
  exact (Finset.sum_induction _ (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B.IsSymm)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero
    fun i _ ↦ cvxLocalApprox_isSymm (H i) (hH i) (q i)).smul _

/-- Loewner lower bound `cvxRhoBar H hH q • 1 ≤ cvxGlobalApprox H hH q`. -/
theorem smul_le_cvxGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    cvxRhoBar H hH q • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ cvxGlobalApprox H hH q :=
  smul_le_fedAvgMatrix fun i ↦ smul_le_cvxLocalApprox (H i) (hH i) (q i)

/-- Ordering `cvxMinEigBar H hH ≤ cvxRhoBar H hH q`. -/
theorem cvxMinEigBar_le_cvxRhoBar {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    cvxMinEigBar H hH ≤ cvxRhoBar H hH q :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ min_eigenvalue_le_cvxTailRho (H i) (hH i) (q i))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Strong-convexity lower bound `avgKappa κ ≤ cvxMinEigBar H hH`. -/
theorem avgKappa_le_cvxMinEigBar {M n : ℕ} [NeZero n]
    {H : Fin M → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i, (H i).PosDef) {κ : Fin M → ℝ}
    (hκ : ∀ i, κ i • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H i) :
    avgKappa κ ≤ cvxMinEigBar H hH :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ smul_le_eigenvalues₀_last_of_smul_le (hH i) (hκ i))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Strong-convexity lower bound `avgKappa κ ≤ cvxRhoBar H hH q`. -/
theorem avgKappa_le_cvxRhoBar {M n : ℕ} [NeZero n]
    {H : Fin M → Matrix (Fin n) (Fin n) ℝ} (hH : ∀ i, (H i).PosDef) {κ : Fin M → ℝ}
    (hκ : ∀ i, κ i • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H i) (q : Fin M → ℕ) :
    avgKappa κ ≤ cvxRhoBar H hH q :=
  (avgKappa_le_cvxMinEigBar hH hκ).trans (cvxMinEigBar_le_cvxRhoBar H hH q)

/-- Averaged smoothness upper bound `cvxRhoBar H hH q ≤ avgSmooth K` whenever
`∀ i, H i ≤ K i • 1`. -/
theorem cvxRhoBar_le_avgSmooth {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    {K : Fin M → ℝ} (hHK : ∀ i, H i ≤ K i • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    cvxRhoBar H hH q ≤ avgSmooth K :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ (cvxTailRho_le_max_eigenvalue (H i) (hH i) (q i)).trans
      (eigenvalues₀_zero_le_of_le_smul (hH i) (hHK i)))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Global Loewner majorization `fedAvgMatrix H ≤ cvxGlobalApprox H hH q`. -/
theorem fedAvgMatrix_le_cvxGlobalApprox {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    fedAvgMatrix H ≤ cvxGlobalApprox H hH q := by
  rw [cvxGlobalApprox_def, fedAvgMatrix_def, fedAvgMatrix_def, Matrix.le_iff, ← smul_sub,
    ← Finset.sum_sub_distrib]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg M))
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun i _ ↦ Matrix.le_iff.mp (le_cvxLocalApprox (H i) (hH i) (q i))

/-- Uniform smoothness upper bound `cvxGlobalApprox H hH q ≤ K₀ • 1` whenever
`∀ i, H i ≤ K₀ • 1`. -/
theorem cvxGlobalApprox_le_smul {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    {K₀ : ℝ} (hHK : ∀ i, H i ≤ K₀ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    cvxGlobalApprox H hH q ≤ K₀ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  fedAvgMatrix_le_smul fun i ↦ cvxLocalApprox_le_smul (H i) (hH i) (q i) (hHK i)

/-- Averaged smoothness upper bound `cvxGlobalApprox H hH q ≤ avgSmooth K • 1` whenever
`∀ i, H i ≤ K i • 1`. -/
theorem cvxGlobalApprox_le_smul_avgSmooth {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ)
    {K : Fin M → ℝ} (hHK : ∀ i, H i ≤ K i • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    cvxGlobalApprox H hH q ≤ avgSmooth K • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  fedAvgMatrix_le_smul_sum fun i ↦ cvxLocalApprox_le_smul (H i) (hH i) (q i) (hHK i)

/-- Inverse operator-norm bound `‖(cvxGlobalApprox H hH q)⁻¹‖ ≤ (cvxRhoBar H hH q)⁻¹`. -/
theorem l2_opNorm_cvxGlobalApprox_inv_le {M n : ℕ} [NeZero M] [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    ‖(cvxGlobalApprox H hH q)⁻¹‖ ≤ (cvxRhoBar H hH q)⁻¹ :=
  l2_opNorm_fedAvgMatrix_inv_le (cvxRhoBar_pos H hH q)
    fun i ↦ smul_le_cvxLocalApprox (H i) (hH i) (q i)

/-- Approximation error bound
`‖cvxGlobalApprox H hH q - fedAvgMatrix H‖ ≤ cvxRhoBar H hH q - cvxMinEigBar H hH`. -/
theorem l2_opNorm_cvxGlobalApprox_sub_le {M n : ℕ} [NeZero n]
    (H : Fin M → Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i, (H i).PosDef) (q : Fin M → ℕ) :
    ‖cvxGlobalApprox H hH q - fedAvgMatrix H‖ ≤ cvxRhoBar H hH q - cvxMinEigBar H hH := by
  rw [cvxGlobalApprox_def, cvxRhoBar_def, cvxMinEigBar_def]
  calc _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖cvxLocalApprox (H i) (hH i) (q i) - H i‖ :=
        l2_opNorm_fedAvgMatrix_sub_le _ _
    _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, (cvxTailRho (H i) (hH i) (q i) -
          (hH i).isHermitian.eigenvalues₀
            ⟨n - 1, by simpa using Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ l2_opNorm_cvxLocalApprox_sub_le (H i) (hH i) (q i))
          (inv_nonneg.mpr (Nat.cast_nonneg M))
    _ = _ := by rw [Finset.sum_sub_distrib, mul_sub]

/-- SHED iterate sequence `θ_t` for general strongly convex smooth federated optimization. -/
noncomputable def shedTrajectory {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Nat.lt_wfRel.wf.fix fun t prev ↦
    match t with
    | 0 => θ₀
    | t + 1 =>
        let θt := prev t (Nat.lt_succ_self t)
        let θk := prev (lastRenewal I t) (Nat.lt_succ_of_le (lastRenewal_le I t))
        let Hhat := cvxGlobalApprox (fun i ↦ hessianMat (f i) θk)
          (fun i ↦ (hf i).posDef_hessianMat θk) (shedEEPCount I d t)
        let gt := gradient (fedCost f) θt
        let pt := WithLp.toLp 2 (Hhat⁻¹ *ᵥ gt.ofLp)
        let ηt := armijoBacktrackingStep (fedCost f) θt pt gt α β
        ntUpdate (fedCost f) Hhat ηt θt

/-- Global Hessian approximation $\hat{\mathbf{H}}_t$ at iteration `t` of SHED. -/
@[expose]
noncomputable def shedHessianApprox {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  cvxGlobalApprox (fun i ↦ hessianMat (f i) θk) (fun i ↦ (hf i).posDef_hessianMat θk)
    (shedEEPCount I d t)

/-- Average tail parameter $\bar{\rho}_t$ at iteration `t` of SHED. -/
@[expose]
noncomputable def shedRhoBar {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  cvxRhoBar (fun i ↦ hessianMat (f i) θk) (fun i ↦ (hf i).posDef_hessianMat θk)
    (shedEEPCount I d t)

/-- Average smallest local eigenvalue $\bar{\lambda}_{n, t}$ of the outdated Hessians at
iteration `t` of SHED. -/
@[expose]
noncomputable def shedMinEigBar {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  let θk := shedTrajectory hf I d α β θ₀ (lastRenewal I t)
  cvxMinEigBar (fun i ↦ hessianMat (f i) θk) (fun i ↦ (hf i).posDef_hessianMat θk)

/-- Accepted Armijo backtracking step size $\eta_t$ at iteration `t` of SHED. -/
@[expose]
noncomputable def shedStepSize {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  let θt := shedTrajectory hf I d α β θ₀ t
  let Hhat := shedHessianApprox hf I d α β θ₀ t
  let gt := gradient (fedCost f) θt
  armijoBacktrackingStep (fedCost f) θt (WithLp.toLp 2 (Hhat⁻¹ *ᵥ gt.ofLp)) gt α β

/-- Definitional expansion of `shedHessianApprox`. -/
theorem shedHessianApprox_def {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedHessianApprox hf I d α β θ₀ t = cvxGlobalApprox
      (fun i ↦ hessianMat (f i) (shedTrajectory hf I d α β θ₀ (lastRenewal I t)))
      (fun i ↦ (hf i).posDef_hessianMat (shedTrajectory hf I d α β θ₀ (lastRenewal I t)))
      (shedEEPCount I d t) := rfl

/-- Definitional expansion of `shedRhoBar`. -/
theorem shedRhoBar_def {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedRhoBar hf I d α β θ₀ t = cvxRhoBar
      (fun i ↦ hessianMat (f i) (shedTrajectory hf I d α β θ₀ (lastRenewal I t)))
      (fun i ↦ (hf i).posDef_hessianMat (shedTrajectory hf I d α β θ₀ (lastRenewal I t)))
      (shedEEPCount I d t) := rfl

/-- Definitional expansion of `shedMinEigBar`. -/
theorem shedMinEigBar_def {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedMinEigBar hf I d α β θ₀ t = cvxMinEigBar
      (fun i ↦ hessianMat (f i) (shedTrajectory hf I d α β θ₀ (lastRenewal I t)))
      (fun i ↦ (hf i).posDef_hessianMat (shedTrajectory hf I d α β θ₀ (lastRenewal I t))) := rfl

/-- Definitional expansion of `shedStepSize`. -/
theorem shedStepSize_def {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedStepSize hf I d α β θ₀ t = armijoBacktrackingStep (fedCost f)
      (shedTrajectory hf I d α β θ₀ t) (WithLp.toLp 2 ((shedHessianApprox hf I d α β θ₀ t)⁻¹ *ᵥ
        (gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)).ofLp))
      (gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)) α β := rfl

/-- Initial iterate `shedTrajectory hf I d α β θ₀ 0 = θ₀`. -/
@[simp]
theorem shedTrajectory_zero {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    shedTrajectory hf I d α β θ₀ 0 = θ₀ := by rw [shedTrajectory, WellFounded.fix_eq]

/-- One-step update equation for `shedTrajectory`:
`θ (t + 1) = ntUpdate (fedCost f) (shedHessianApprox ... t) (shedStepSize ... t) (θ t)`. -/
theorem shedTrajectory_succ {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedTrajectory hf I d α β θ₀ (t + 1) = ntUpdate (fedCost f)
      (shedHessianApprox hf I d α β θ₀ t) (shedStepSize hf I d α β θ₀ t)
      (shedTrajectory hf I d α β θ₀ t) := by
  rw [shedTrajectory, WellFounded.fix_eq]; rfl

/-- `shedHessianApprox` is positive definite at every iteration `t`. -/
theorem shedHessianApprox_posDef {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (shedHessianApprox hf I d α β θ₀ t).PosDef := cvxGlobalApprox_posDef _ _ _

/-- `shedRhoBar` is strictly positive at every iteration `t`. -/
theorem shedRhoBar_pos {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 < shedRhoBar hf I d α β θ₀ t := cvxRhoBar_pos _ _ _

/-- Uniform strong-convexity lower bound `avgKappa κ ≤ shedRhoBar ... t`. -/
theorem avgKappa_le_shedRhoBar {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    avgKappa κ ≤ shedRhoBar hf I d α β θ₀ t :=
  avgKappa_le_cvxRhoBar _ (fun i ↦ (hf i).hessian_lower _) _

/-- Uniform averaged smoothness upper bound `shedRhoBar ... t ≤ avgSmooth K`. -/
theorem shedRhoBar_le_avgSmooth {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedRhoBar hf I d α β θ₀ t ≤ avgSmooth K :=
  cvxRhoBar_le_avgSmooth _ _ _ fun i ↦ (hf i).hessian_upper _

/-- Uniform averaged smoothness upper bound `shedHessianApprox ... t ≤ avgSmooth K • 1`. -/
theorem shedHessianApprox_le_avgSmooth {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedHessianApprox hf I d α β θ₀ t ≤ avgSmooth K • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  cvxGlobalApprox_le_smul_avgSmooth _ _ _ fun i ↦ (hf i).hessian_upper _

/-- Positivity of `shedStepSize` whenever `0 < β`. -/
theorem shedStepSize_pos {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hβ : 0 < β) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    0 < shedStepSize hf I d α β θ₀ t := armijoBacktrackingStep_pos hβ

/-- `shedStepSize ≤ 1` whenever `0 ≤ β ≤ 1`. -/
theorem shedStepSize_le_one {M n : ℕ} [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    shedStepSize hf I d α β θ₀ t ≤ 1 := armijoBacktrackingStep_le_one hβ₀ hβ₁

/-- General sufficient decrease of Armijo backtracking under preconditioned Loewner bounds
`ρbar • 1 ≤ Hhat ≤ K_glob • 1` and global `K_glob`-smoothness. -/
theorem armijoDescent_of_loewner_bounds {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {μ K_glob L₀ ρbar : ℝ}
    (hg : IsLocalSmoothStronglyConvex g μ K_glob L₀)
    {Hhat : Matrix (Fin n) (Fin n) ℝ} (hH_pos : Hhat.PosDef) (hρ_pos : 0 < ρbar)
    (hH_lo : ρbar • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat)
    (hH_hi : Hhat ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    {θ : EuclideanSpace ℝ (Fin n)} {α β ω : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hω₀ : 0 < ω) (hωg : ω < ‖gradient g θ‖) :
    let grad := gradient g θ
    let p := WithLp.toLp 2 (Hhat⁻¹ *ᵥ grad.ofLp)
    let η := armijoBacktrackingStep g θ p grad α β
    0 < η ∧ g (θ - η • p) ≤ g θ - α * β * (ρbar / K_glob ^ 2) * ω ^ 2 := by
  intro grad p η
  have hK_pos : 0 < K_glob := hg.K_pos
  have hinv_lo : K_glob⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Hhat⁻¹ := by
    have hinv := hH_pos.inv_le_inv hH_hi
    let _ : Invertible K_glob := invertibleOfNonzero hK_pos.ne'
    rwa [Matrix.inv_smul _ K_glob (by simp), inv_one, invOf_eq_inv] at hinv
  let σSq : ℝ := ⟪p, grad⟫_ℝ
  have hσ_eq_H : σSq = p.ofLp ⬝ᵥ (Hhat *ᵥ p.ofLp) := by
    have hdet : IsUnit Hhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hH_pos.isUnit
    have hHp : Hhat *ᵥ p.ofLp = grad.ofLp := by
      dsimp [p]; rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec]
    dsimp [σSq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hHp, dotProduct_comm]
  have hσ_eq_inv : σSq = grad.ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ grad.ofLp) := by
    dsimp [σSq, p]
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]
  have hσ_lower : K_glob⁻¹ * ‖grad‖ ^ 2 ≤ σSq := by
    rw [hσ_eq_inv]
    simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner hinv_lo grad.ofLp
  have hσ_nonneg : 0 ≤ σSq := le_trans (by positivity) hσ_lower
  have hp_div : ‖p‖ ^ 2 ≤ σSq / ρbar := (le_div_iff₀' hρ_pos).mpr (by
    rw [hσ_eq_H]; simpa only [dotProduct_smul_one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner hH_lo p.ofLp)
  have hforall : ∀ t : ℝ, 0 < t → t ≤ ρbar / K_glob → armijoCond g θ p grad α t :=
      fun t ht₀ ht_le ↦ by
    have hquad := hg.quadratic_upper_bound θ (θ - t • p)
    have hsub : (θ - t • p) - θ = -(t • p) := by abel
    have hinner : ⟪grad, -(t • p)⟫_ℝ = -(t * σSq) := by
      rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    have hnorm_sub : ‖-(t • p)‖ ^ 2 = t ^ 2 * ‖p‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht₀.le, mul_pow]
    rw [hsub, hinner, hnorm_sub] at hquad
    have hstep1 : g (θ - t • p) ≤ g θ - t * σSq + (K_glob / 2) * t ^ 2 * (σSq / ρbar) := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_div (sq_nonneg t))
        (by positivity : 0 ≤ K_glob / 2)
      linarith
    have hdiv_le : (K_glob / (2 * ρbar)) * t ≤ 1 / 2 := by
      have htK : t * K_glob ≤ ρbar := (le_div_iff₀ hK_pos).mp ht_le
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hcoeff : (K_glob / 2) * t ^ 2 * (σSq / ρbar) ≤ (1 / 2) * t * σSq :=
      calc (K_glob / 2) * t ^ 2 * (σSq / ρbar)
          = ((K_glob / (2 * ρbar)) * t) * (t * σSq) := by ring
        _ ≤ (1 / 2) * (t * σSq) :=
          mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg ht₀.le hσ_nonneg)
        _ = (1 / 2) * t * σSq := by ring
    have hhalf : α * t * σSq ≤ (1 / 2) * t * σSq :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα₁.le ht₀.le) hσ_nonneg
    rw [armijoCond_iff]; change g (θ - t • p) ≤ g θ - α * t * σSq; linarith
  have hex : ∃ k : ℕ, armijoCond g θ p grad α (β ^ k) :=
    exists_pow_armijoCond_of_posDef hH_pos (hg.contDiff.differentiable (by norm_num) θ)
      (hα₁.trans (by norm_num)) hβ₀ hβ₁
  have hη_pos : 0 < η := armijoBacktrackingStep_pos hβ₀
  have hη_arm : armijoCond g θ p grad α η := armijoCond_armijoBacktrackingStep hex
  have hη_min : min 1 (β * (ρbar / K_glob)) ≤ η :=
    min_le_armijoBacktrackingStep_of_forall hβ₀ hβ₁ hforall
  have hρ_le_K : ρbar ≤ K_glob := by
    let e₀ : Fin n → ℝ := Pi.single 0 1
    simpa [e₀] using Matrix.dotProduct_mulVec_le_of_loewner (hH_lo.trans hH_hi) e₀
  have hmin_eq : min 1 (β * (ρbar / K_glob)) = β * (ρbar / K_glob) :=
    min_eq_right ((mul_le_mul_of_nonneg_left ((div_le_one hK_pos).mpr hρ_le_K) hβ₀.le).trans
      (by linarith))
  rw [hmin_eq] at hη_min
  have hω_sq : ω ^ 2 ≤ ‖grad‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hω₀, abs_of_nonneg (norm_nonneg _)]; exact hωg.le)
  have hdecr : α * β * (ρbar / K_glob ^ 2) * ω ^ 2 ≤ α * η * σSq := by
    have h1 : K_glob⁻¹ * ω ^ 2 ≤ σSq :=
      (mul_le_mul_of_nonneg_left hω_sq (inv_nonneg.mpr hK_pos.le)).trans hσ_lower
    have h2 : (β * (ρbar / K_glob)) * (K_glob⁻¹ * ω ^ 2) ≤ η * σSq :=
      mul_le_mul hη_min h1 (by positivity) hη_pos.le
    have h3 : α * ((β * (ρbar / K_glob)) * (K_glob⁻¹ * ω ^ 2)) ≤ α * (η * σSq) :=
      mul_le_mul_of_nonneg_left h2 hα₀.le
    have heq1 : α * β * (ρbar / K_glob ^ 2) * ω ^ 2 =
        α * ((β * (ρbar / K_glob)) * (K_glob⁻¹ * ω ^ 2)) := by field_simp [hK_pos.ne']
    linarith
  rw [armijoCond_iff] at hη_arm; refine ⟨hη_pos, ?_⟩
  change g (θ - η • p) ≤ g θ - α * η * σSq at hη_arm; linarith

/-- Sufficient cost decrease at step `t` of SHED for any global smoothness constant `K_glob`
upper-bounding both `hessianMat (fedCost f)` and `shedHessianApprox ... t`. -/
theorem shed_sufficient_decrease_of_smoothBound {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β ω K_glob : ℝ} (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hK_glob : ∀ θ, hessianMat (fedCost f) θ ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hH_glob : shedHessianApprox hf I d α β θ₀ t ≤ K_glob • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hω₀ : 0 < ω) (hωg : ω < ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖) :
    0 < shedStepSize hf I d α β θ₀ t ∧
      fedCost f (shedTrajectory hf I d α β θ₀ (t + 1)) ≤
        fedCost f (shedTrajectory hf I d α β θ₀ t) -
          α * β * (shedRhoBar hf I d α β θ₀ t / K_glob ^ 2) * ω ^ 2 := by
  have hf_fed := hf.isLocalSmoothStronglyConvex
  have hg_K : IsLocalSmoothStronglyConvex (fedCost f) (avgKappa κ) K_glob (avgLip L) :=
    { hf_fed with hessian_upper := hK_glob }
  rw [shedTrajectory_succ, ntUpdate_def]
  exact armijoDescent_of_loewner_bounds hg_K (shedHessianApprox_posDef hf I d α β θ₀ t)
    (shedRhoBar_pos hf I d α β θ₀ t) (smul_le_cvxGlobalApprox _ _ _) hH_glob
    hα₀ hα₁ hβ₀ hβ₁ hω₀ hωg

/-- Sufficient cost decrease at step `t` of SHED using the averaged local smoothness constant
`avgSmooth K`. -/
theorem shed_sufficient_decrease {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β ω : ℝ} (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hω₀ : 0 < ω) (hωg : ω < ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖) :
    0 < shedStepSize hf I d α β θ₀ t ∧
      fedCost f (shedTrajectory hf I d α β θ₀ (t + 1)) ≤
        fedCost f (shedTrajectory hf I d α β θ₀ t) -
          α * β * (shedRhoBar hf I d α β θ₀ t / avgSmooth K ^ 2) * ω ^ 2 :=
  shed_sufficient_decrease_of_smoothBound hf I d θ₀ t
    hf.isLocalSmoothStronglyConvex.hessian_upper (shedHessianApprox_le_avgSmooth hf I d α β θ₀ t)
    hα₀ hα₁ hβ₀ hβ₁ hω₀ hωg

/-- Monotonicity of `fedCost f` along the SHED trajectory for `0 ≤ α < 1` and `0 < β < 1`. -/
theorem fedCost_shedTrajectory_antitone {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun t ↦ fedCost f (shedTrajectory hf I d α β θ₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  let θt := shedTrajectory hf I d α β θ₀ t
  let Hhat := shedHessianApprox hf I d α β θ₀ t
  let gt := gradient (fedCost f) θt
  let pt := WithLp.toLp 2 (Hhat⁻¹ *ᵥ gt.ofLp)
  let ηt := shedStepSize hf I d α β θ₀ t
  have hH_pos := shedHessianApprox_posDef hf I d α β θ₀ t
  have harm : armijoCond (fedCost f) θt pt gt α ηt :=
    armijoCond_armijoBacktrackingStep (exists_pow_armijoCond_of_posDef hH_pos
      (hf.isLocalSmoothStronglyConvex.contDiff.differentiable (by norm_num) θt) hα₁ hβ₀ hβ₁)
  have hηt_nonneg : 0 ≤ ηt := (shedStepSize_pos hf I d hβ₀ θ₀ t).le
  rw [armijoCond_iff] at harm
  have hpg : 0 ≤ ⟪pt, gt⟫_ℝ := by
    dsimp [pt]; rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial]
    simpa only [star_trivial] using hH_pos.inv.posSemidef.dotProduct_mulVec_nonneg gt.ofLp
  rw [shedTrajectory_succ, ntUpdate_def]
  change fedCost f (θt - ηt • pt) ≤ fedCost f θt
  linarith [mul_nonneg (mul_nonneg hα₀ hηt_nonneg) hpg]

/-- Global gradient convergence `‖gradient (fedCost f) (shedTrajectory ... t)‖ → 0` for
arbitrary initial point `θ₀`, renewal set `I`, and increment schedule `d`. -/
theorem shed_gradient_tendsto_zero {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t ↦ ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hsubseq : ∀ T : ℕ, ∃ t ≥ T, ε ≤ ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ :=
    fun T ↦ let ⟨t, ht, hd⟩ := hnot T; ⟨t, ht, by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hd⟩
  let ω := ε / 2
  let δ := α * β * (avgKappa κ / avgSmooth K ^ 2) * ω ^ 2
  have hK_pos := avgSmooth_pos hf
  have hκ_pos := avgKappa_pos hf
  have hω_pos : 0 < ω := half_pos hε
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hstep_decr : ∀ t : ℕ, ε ≤ ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ →
      fedCost f (shedTrajectory hf I d α β θ₀ (t + 1)) ≤
        fedCost f (shedTrajectory hf I d α β θ₀ t) - δ := fun t ht ↦ by
    have hω_lt : ω < ‖gradient (fedCost f) (shedTrajectory hf I d α β θ₀ t)‖ := by
      dsimp [ω]; linarith
    have hdecr := (shed_sufficient_decrease hf I d θ₀ t hα₀ hα₁ hβ₀ hβ₁ hω_pos hω_lt).2
    have hρ_lo := avgKappa_le_shedRhoBar hf I d α β θ₀ t
    have hδ_le : δ ≤ α * β * (shedRhoBar hf I d α β θ₀ t / avgSmooth K ^ 2) * ω ^ 2 := by
      dsimp only [δ]; gcongr
    linarith
  have hanti := fedCost_shedTrajectory_antitone hf I d hα₀.le (hα₁.trans (by norm_num)) hβ₀ hβ₁ θ₀
  have hchain : ∀ m : ℕ, ∃ t : ℕ,
      fedCost f (shedTrajectory hf I d α β θ₀ (t + 1)) ≤
        fedCost f θ₀ - ((m + 1 : ℕ) : ℝ) * δ := by
    intro m; induction m with
    | zero =>
      obtain ⟨t₀, _, ht₀⟩ := hsubseq 0
      have h0 : fedCost f (shedTrajectory hf I d α β θ₀ t₀) ≤ fedCost f θ₀ := by
        simpa only [shedTrajectory_zero] using hanti (Nat.zero_le t₀)
      exact ⟨t₀, by simpa using (hstep_decr t₀ ht₀).trans (sub_le_sub_right h0 δ)⟩
    | succ m ih =>
      obtain ⟨t_m, htm⟩ := ih; obtain ⟨t_next, hge, ht_next⟩ := hsubseq (t_m + 1)
      have h1 := hstep_decr t_next ht_next
      have h0 := hanti hge
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) * δ = ((m + 1 : ℕ) : ℝ) * δ + δ := by push_cast; ring
      exact ⟨t_next, by linarith⟩
  let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
  obtain ⟨N, hN⟩ := exists_nat_gt ((fedCost f θ₀ - fedCost f θStar) / δ)
  obtain ⟨tN, htN⟩ := hchain N
  have hmin := isMinOn_minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    (shedTrajectory hf I d α β θ₀ (tN + 1))
  have hN_lt : fedCost f θ₀ - fedCost f θStar < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  have hN_le : (N : ℝ) * δ ≤ ((N + 1 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hδ_pos.le
  linarith

/-- Global convergence of SHED: for any initial point `θ₀`, any renewal set `I`, any increment
schedule `d`, and any Armijo parameters `α ∈ (0, 1/2)`, `β ∈ (0, 1)`, the SHED iterates converge
to the unique global minimizer of `fedCost f`. -/
theorem shed_tendsto_minimizer {M n : ℕ} [NeZero M] [NeZero n]
    {f : Fin M → EuclideanSpace ℝ (Fin n) → ℝ} {κ K L : Fin M → ℝ}
    (hf : IsFedSmoothStronglyConvex f κ K L) (I : Set ℕ) (d : ℕ → Fin M → ℕ)
    {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (θ₀ : EuclideanSpace ℝ (Fin n)) :
    let θStar := minimizerOfStrongConvex (fedCost f) hf.isLocalSmoothStronglyConvex
    Tendsto (fun t ↦ ‖shedTrajectory hf I d α β θ₀ t - θStar‖) atTop (𝓝 0) ∧
      Tendsto (shedTrajectory hf I d α β θ₀) atTop (𝓝 θStar) :=
  tendsto_sub_minimizerOfStrongConvex_of_tendsto_gradient hf.isLocalSmoothStronglyConvex
    (shed_gradient_tendsto_zero hf I d hα₀ hα₁ hβ₀ hβ₁ θ₀)

/-! ### Minimal Global Smoothness Counterexample (`M = 2`, `n = 2`) -/

/-- Heterogeneous two-agent quadratic family on `ℝ²`:
$f^{(0)}(\theta) = 5 \theta_0^2 + \theta_1^2$, $f^{(1)}(\theta) = \theta_0^2 + 5 \theta_1^2$,
whose average $f(\theta) = 3 \|\theta\|_2^2$ has minimal global smoothness constant `K = 6` while
the averaged local smoothness constant is `(10 + 10) / 2 = 10`. -/
def heteroQuadCost : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, θ => 5 * θ 0 ^ 2 + θ 1 ^ 2
  | 1, θ => θ 0 ^ 2 + 5 * θ 1 ^ 2

private lemma coord0_eq_inner :
    (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) =
      ⇑(innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
  funext fun θ ↦ by simp [EuclideanSpace.inner_single_left]

private lemma coord1_eq_inner :
    (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) =
      ⇑(innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
  funext fun θ ↦ by simp [EuclideanSpace.inner_single_left]

private lemma quad2D_contDiff (a b : ℝ) :
    ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ a * θ 0 ^ 2 + b * θ 1 ^ 2) := by
  have h0 : ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0 := by
    rw [coord0_eq_inner]; exact (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).contDiff
  have h1 : ContDiff ℝ 2 fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1 := by
    rw [coord1_eq_inner]; exact (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).contDiff
  exact (contDiff_const.mul (h0.pow 2)).add (contDiff_const.mul (h1.pow 2))

private lemma hasGradientAt_quad2D (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 ^ 2 + b * w 1 ^ 2)
      ((2 * a * θ 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * b * θ 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) θ := by
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) θ := by
    rw [coord0_eq_inner]; exact (innerSL ℝ _).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) θ := by
    rw [coord1_eq_inner]; exact (innerSL ℝ _).hasFDerivAt
  have hsq0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 ^ 2)
      ((2 * a * θ 0) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) θ := by
    refine ((hp0.pow 2).const_mul a).congr_fderiv ?_
    ext v; simp; ring
  have hsq1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ b * w 1 ^ 2)
      ((2 * b * θ 1) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) θ := by
    refine ((hp1.pow 2).const_mul b).congr_fderiv ?_
    ext v; simp; ring
  rw [hasGradientAt_iff_hasFDerivAt]; refine (hsq0.add hsq1).congr_fderiv ?_
  ext v; simp [toDual_apply_apply]

private lemma hessianMat_quad2D (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    hessianMat (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 ^ 2 + b * w 1 ^ 2) θ =
      Matrix.diagonal ![2 * a, 2 * b] := by
  have hgrad_fun : gradient (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 ^ 2 + b * w 1 ^ 2) =
      fun w ↦ (2 * a * w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * b * w 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun w ↦ (hasGradientAt_quad2D a b w).gradient
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) θ := by
    rw [coord0_eq_inner]; exact (innerSL ℝ _).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) θ := by
    rw [coord1_eq_inner]; exact (innerSL ℝ _).hasFDerivAt
  have hfderiv : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        (2 * a * w 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (2 * b * w 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      (((2 * a : ℝ) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((2 * b : ℝ) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) θ := by
    refine (((hp0.const_mul (2 * a)).smul_const _).add
      ((hp1.const_mul (2 * b)).smul_const _)).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply]
  have hop : TauCeti.hessianOperator
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * w 0 ^ 2 + b * w 1 ^ 2) θ =
      ((2 * a : ℝ) • innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((2 * b : ℝ) • innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    rw [← TauCeti.fderiv_gradient, hgrad_fun]; exact hfderiv.fderiv
  ext i j; rw [hessianMat_apply, ← TauCeti.inner_hessianOperator_left, hop]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_right]

private lemma isLocalSmoothStronglyConvex_quad2D {a b : ℝ}
    (hab : min (2 * a) (2 * b) = 2) (hab_max : max (2 * a) (2 * b) = 10) :
    IsLocalSmoothStronglyConvex
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ a * θ 0 ^ 2 + b * θ 1 ^ 2) 2 10 0 := by
  refine ⟨quad2D_contDiff a b, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro θ; rw [hessianMat_quad2D, Matrix.le_iff]
    rw [show Matrix.diagonal ![2 * a, 2 * b] - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![2 * a - 2, 2 * b - 2] by ext i j; fin_cases i <;> fin_cases j <;> simp,
      Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hab ▸ min_le_left (2 * a) (2 * b),
      hab ▸ min_le_right (2 * a) (2 * b)]
  · intro θ; rw [hessianMat_quad2D, Matrix.le_iff]
    rw [show (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![2 * a, 2 * b] =
        Matrix.diagonal ![10 - 2 * a, 10 - 2 * b] by
          ext i j; fin_cases i <;> fin_cases j <;> simp,
      Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hab_max ▸ le_max_left (2 * a) (2 * b),
      hab_max ▸ le_max_right (2 * a) (2 * b)]
  · intro θ θ'; rw [hessianMat_quad2D, hessianMat_quad2D, sub_self, norm_zero, zero_mul]

/-- The two-agent family `heteroQuadCost` satisfies `IsFedSmoothStronglyConvex` with uniform
local constants `κ = ![2, 2]`, `K = ![10, 10]`, `L = ![0, 0]`. -/
theorem heteroQuadCost_isFedSmoothStronglyConvex :
    IsFedSmoothStronglyConvex heteroQuadCost ![2, 2] ![10, 10] ![0, 0] := by
  intro i; fin_cases i
  · have heq : heteroQuadCost 0 = fun θ ↦ 5 * θ 0 ^ 2 + 1 * θ 1 ^ 2 :=
      funext fun θ ↦ by simp [heteroQuadCost]
    simpa [heq] using
      isLocalSmoothStronglyConvex_quad2D (a := 5) (b := 1) (by norm_num) (by norm_num)
  · have heq : heteroQuadCost 1 = fun θ ↦ 1 * θ 0 ^ 2 + 5 * θ 1 ^ 2 :=
      funext fun θ ↦ by simp [heteroQuadCost]
    simpa [heq] using
      isLocalSmoothStronglyConvex_quad2D (a := 1) (b := 5) (by norm_num) (by norm_num)

/-- Global cost formula `fedCost heteroQuadCost θ = 3 * ‖θ‖ ^ 2`. -/
theorem fedCost_heteroQuadCost (θ : EuclideanSpace ℝ (Fin 2)) :
    fedCost heteroQuadCost θ = 3 * ‖θ‖ ^ 2 := by
  rw [fedCost_def, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  dsimp [heteroQuadCost]; ring

/-- The global cost `fedCost heteroQuadCost` has exact Hessian `6 • 1` everywhere and thus
satisfies `IsLocalSmoothStronglyConvex` with minimal global smoothness constant `K = 6`. -/
theorem fedCost_heteroQuadCost_isLocalSmoothStronglyConvex :
    IsLocalSmoothStronglyConvex (fedCost heteroQuadCost) 6 6 0 := by
  have hfun : fedCost heteroQuadCost = fun θ ↦ 3 * θ 0 ^ 2 + 3 * θ 1 ^ 2 := by
    ext θ; rw [fedCost_heteroQuadCost, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hdiag6 :
      Matrix.diagonal ![(2 : ℝ) * 3, 2 * 3] = (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hfun]; refine ⟨quad2D_contDiff 3 3, by norm_num, le_rfl, ?_, ?_, ?_⟩
  · intro θ; rw [hessianMat_quad2D, hdiag6]
  · intro θ; rw [hessianMat_quad2D, hdiag6]
  · intro θ θ'; rw [hessianMat_quad2D, hessianMat_quad2D, sub_self, norm_zero, zero_mul]

/-- Genuine two-agent counterexample demonstrating why the SHED sufficient-decrease bound
requires the averaged local smoothness constant `avgSmooth K = 10` rather than the minimal global
smoothness constant `K = 6`: for `heteroQuadCost` with `θ₀ = (1, 0)`, `I = {0}`, `d _ _ = 0`,
`α = 49/100`, `β = 99/100`, `ω = 599/100`, `fedCost` is globally `6`-smooth yet
`shedHessianApprox ... 0 = 10 • 1 ≰ 6 • 1` and the step-`0` cost exceeds
`fedCost θ₀ - α * β * (shedRhoBar ... 0 / 6 ^ 2) * ω ^ 2`. -/
theorem shed_smoothness_counterexample :
    let hf := heteroQuadCost_isFedSmoothStronglyConvex
    let I : Set ℕ := {0}
    let d : ℕ → Fin 2 → ℕ := fun _ _ ↦ 0
    let α : ℝ := 49 / 100
    let β : ℝ := 99 / 100
    let ω : ℝ := 599 / 100
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < α ∧ α < 1 / 2 ∧ 0 < β ∧ β < 1 ∧ 0 < ω ∧ ω < ‖gradient (fedCost heteroQuadCost) θ₀‖ ∧
      shedRhoBar hf I d α β θ₀ 0 = 10 ∧
      ¬ (shedHessianApprox hf I d α β θ₀ 0 ≤ (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      fedCost heteroQuadCost (shedTrajectory hf I d α β θ₀ 1) >
        fedCost heteroQuadCost θ₀ - α * β * (shedRhoBar hf I d α β θ₀ 0 / 6 ^ 2) * ω ^ 2 := by
  intro hf I d α β ω θ₀
  have hfun : fedCost heteroQuadCost = fun θ ↦ 3 * θ 0 ^ 2 + 3 * θ 1 ^ 2 := by
    ext θ; rw [fedCost_heteroQuadCost, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  have hgrad0 : gradient (fedCost heteroQuadCost) θ₀ = WithLp.toLp 2 ![6, 0] := by
    rw [hfun, (hasGradientAt_quad2D 3 3 θ₀).gradient]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [θ₀]; norm_num
  have hgrad0_norm : ‖gradient (fedCost heteroQuadCost) θ₀‖ = 6 := by
    rw [hgrad0, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num
  have hH0 : hessianMat (heteroQuadCost 0) θ₀ = Matrix.diagonal ![10, 2] := by
    have heq : heteroQuadCost 0 = fun w : EuclideanSpace ℝ (Fin 2) ↦ 5 * w 0 ^ 2 + 1 * w 1 ^ 2 :=
      funext fun w ↦ by simp [heteroQuadCost]
    rw [heq, hessianMat_quad2D]; norm_num
  have hH1 : hessianMat (heteroQuadCost 1) θ₀ = Matrix.diagonal ![2, 10] := by
    have heq : heteroQuadCost 1 = fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 * w 0 ^ 2 + 5 * w 1 ^ 2 :=
      funext fun w ↦ by simp [heteroQuadCost]
    rw [heq, hessianMat_quad2D]; norm_num
  have hrho0 : cvxTailRho (hessianMat (heteroQuadCost 0) θ₀)
      ((hf 0).posDef_hessianMat θ₀) 0 = 10 := by
    have hpos := (hf 0).posDef_hessianMat θ₀
    change hpos.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 10
    rw [← hpos.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, hH0, Matrix.l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![10, 2] : Fin 2 → ℝ) 0)
  have hrho1 : cvxTailRho (hessianMat (heteroQuadCost 1) θ₀)
      ((hf 1).posDef_hessianMat θ₀) 0 = 10 := by
    have hpos := (hf 1).posDef_hessianMat θ₀
    change hpos.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 10
    rw [← hpos.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, hH1, Matrix.l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![2, 10] : Fin 2 → ℝ) 1)
  have hshedRho : shedRhoBar hf I d α β θ₀ 0 = 10 := by
    rw [shedRhoBar_def, cvxRhoBar_def, lastRenewal_zero, shedTrajectory_zero, shedEEPCount_zero,
      Fin.sum_univ_two]
    dsimp [d]; rw [hrho0, hrho1]; norm_num
  have hshedH :
      shedHessianApprox hf I d α β θ₀ 0 = (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [shedHessianApprox_def, cvxGlobalApprox_def, lastRenewal_zero, shedTrajectory_zero,
      shedEEPCount_zero]
    have hloc : ∀ i : Fin 2, cvxLocalApprox (hessianMat (heteroQuadCost i) θ₀)
        ((hf i).posDef_hessianMat θ₀) (d 0 i) = (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro i; fin_cases i
      · rw [cvxLocalApprox_def]; dsimp [d]; rw [hrho0, spectralTruncApprox_zero]
      · rw [cvxLocalApprox_def]; dsimp [d]; rw [hrho1, spectralTruncApprox_zero]
    simp_rw [hloc]; exact fedAvgMatrix_const _
  have hnot_le : ¬ (shedHessianApprox hf I d α β θ₀ 0 ≤
      (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hshedH]; intro hle
    have h0 := Matrix.dotProduct_mulVec_le_of_loewner hle (Pi.single 0 1)
    norm_num at h0
  have hinv10 : ((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      ((10 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    let _ : Invertible (10 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ (10 : ℝ) (by simp), inv_one, invOf_eq_inv]
  have hstep0 : shedStepSize hf I d α β θ₀ 0 = 1 := by
    rw [shedStepSize_def, shedTrajectory_zero, hshedH, hgrad0]
    let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      (((10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ
        (WithLp.toLp 2 (![6, 0] : Fin 2 → ℝ)).ofLp)
    have hp0 : p0 = WithLp.toLp 2 ![3 / 5, 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [p0, hinv10, Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
    have harm1 : armijoCond (fedCost heteroQuadCost) θ₀ p0 (WithLp.toLp 2 ![6, 0]) α 1 := by
      rw [armijoCond_iff, hp0, one_smul]
      have hsub : θ₀ - WithLp.toLp 2 ![3 / 5, 0] = WithLp.toLp 2 ![2 / 5, 0] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [θ₀]; norm_num
      have hinner : ⟪(WithLp.toLp 2 ![3 / 5, 0] : EuclideanSpace ℝ (Fin 2)),
          WithLp.toLp 2 ![6, 0]⟫_ℝ = 18 / 5 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        norm_num
      rw [hsub, hinner, hfun]; simp [θ₀, α]; norm_num
    exact (armijoBacktrackingStep_eq_one_iff (by norm_num : 0 < β) (by norm_num : β < 1)
      ⟨0, by simpa using harm1⟩).mpr harm1
  have hθ1 : shedTrajectory hf I d α β θ₀ 1 = WithLp.toLp 2 ![2 / 5, 0] := by
    rw [shedTrajectory_succ, ntUpdate_def, shedTrajectory_zero, hshedH, hstep0, hgrad0, one_smul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [θ₀, hinv10, Matrix.smul_mulVec, Matrix.one_mulVec]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hgrad0_norm]; norm_num, hshedRho, hnot_le, ?_⟩
  rw [hθ1, hshedRho, hfun]; simp [θ₀, α, β, ω]; norm_num

end SHEDConvex

end Papers.arxiv_2202_05800
