module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.AmiceBounds
public import Papers.arxiv_2211_08334.Defs
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Topology

import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Convergence, Growth Order, and Evaluation of the Logarithm Matrix

This module establishes the Fréchet convergence, $o(p^h)$ growth order, and root-of-unity
evaluation properties of Florian Sprung's logarithm matrix
$\mathcal{Log}_{a_p}(1+T) = \lim_{n \to \infty} \mathcal{Log}_{a_p}^{(n)}(1+T)$ over a complete
ultrametric normed field $K$ extending $\mathbb{Q}_p$:
- Cauchy convergence of the finite-stage logarithm matrices $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ in
  the Fréchet algebra of power series converging on the open unit disc, yielding
  `logMatrixOnOpenDisc` and `logMatrix`;
- the growth bound $O(\|\lambda_j\|^{-h}) = o(p^h)$ at the Amice radii $r_h$;
- evaluation at $p^k$-th roots of unity: $\mathcal{Log}_{a_p}(\zeta) =
  \mathcal{Log}_{a_p}^{(k)}(\zeta)$ for every $\zeta$ with $\zeta^{p^k} = 1$.

## Main declarations

- `Papers.«arxiv-2211.08334».logMatrixApproxOnOpenDisc`,
  `Papers.«arxiv-2211.08334».logMatrixOnOpenDisc`, and `Papers.«arxiv-2211.08334».logMatrix`:
  finite-stage and limiting logarithm matrices on the open unit disc.
- `Papers.«arxiv-2211.08334».tendsto_logMatrixApproxOnOpenDisc_supersingular` and
  `Papers.«arxiv-2211.08334».tendsto_logMatrixApproxOnOpenDisc_ordinary_col0`: convergence of
  $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ to $\mathcal{Log}_{a_p}(1 + T)$.
- `Papers.«arxiv-2211.08334».norm_restrict_logMatrixOnOpenDisc_col0_le` and
  `Papers.«arxiv-2211.08334».tendsto_gaussNorm_logMatrix_div_prime_pow_col0`: $O(\|\alpha\|^{-h})$
  and $o(p^h)$ growth bounds.
- `Papers.«arxiv-2211.08334».evalAt_logMatrix_col0_of_pow_eq_one` and
  `Papers.«arxiv-2211.08334».evalAt_logMatrix_of_pow_eq_one`: evaluation at $p^k$-th roots of unity.

## Source correspondence

- Section 2 (`arXiv:2211.08334`, p. 2, `\label{logarithmmatrix}`, Def. and Lemma
  `\label{evaluation}`): definition of $\mathcal{Log}_{a_p}(1+T)$, convergence in the
  supersingular and ordinary regimes, and evaluation at $p^k$-th roots of unity.
- Section 4 (`arXiv:2211.08334`, p. 3, proof of Main Theorem): $o(\log_p(1+T))$ growth order of
  the entries of $\mathcal{Log}_{a_p}(1+T)$ (cited as Sprung [ant, Proposition 4.20]).

## Formalization notes

- In Section 2 (`arXiv:2211.08334`, p. 2, Lemme 2.1), the printed hypotheses
  write $|a_p| > 0$ (supersingular) and $|a_p| = 0$ (ordinary), conflating the $p$-adic valuation
  $v_p(a_p)$ with the $p$-adic absolute value $|a_p|$. The convergence and evaluation theorems here
  use the mathematically required conditions $\|a_p\| < 1$ (i.e., $v_p(a_p) > 0$) and $\|a_p\| = 1$
  (i.e., $v_p(a_p) = 0$).
-/

public section

open Filter Polynomial Matrix
open scoped Topology

namespace Papers.arxiv_2211_08334

attribute [local instance] TauCeti.PowerSeries.OnOpenDisc.radius_pos

private local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Finite-stage matrix bounds, Cauchy convergence, and `logMatrix` -/

section Convergence

section DefsOnOpenDisc

variable {K : Type*} [NormedField K]

/-- The $n$-th finite-stage logarithm polynomial matrix $\mathcal{Log}_{a_p}^{(n)}(1 + T)$
viewed as a $2 \times 2$ matrix of power series converging on the open unit disc. -/
noncomputable def logMatrixApproxOnOpenDisc (a_p ε α β : K) (p n : ℕ) :
    Matrix (Fin 2) (Fin 2) (PowerSeries.OnOpenDisc.subring K 1) :=
  (logMatrixApproxOneAdd a_p ε α β p n).map PowerSeries.OnOpenDisc.polynomialHom

/-- Unfolding lemma for `logMatrixApproxOnOpenDisc`. -/
theorem logMatrixApproxOnOpenDisc_def (a_p ε α β : K) (p n : ℕ) :
    logMatrixApproxOnOpenDisc a_p ε α β p n =
      (logMatrixApproxOneAdd a_p ε α β p n).map PowerSeries.OnOpenDisc.polynomialHom := by
  rfl

@[simp]
theorem logMatrixApproxOnOpenDisc_apply (a_p ε α β : K) (p n : ℕ) (i j : Fin 2) :
    logMatrixApproxOnOpenDisc a_p ε α β p n i j =
      PowerSeries.OnOpenDisc.polynomialHom (logMatrixApproxOneAdd a_p ε α β p n i j) := by
  rfl

end DefsOnOpenDisc

section LogMatrixDef

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The logarithm matrix $\mathcal{Log}_{a_p}(1 + T) = \lim_{n \to \infty}
\mathcal{Log}_{a_p}^{(n)}(1 + T)$ valued in the algebra of power series converging on the open
unit disc. -/
noncomputable def logMatrixOnOpenDisc (a_p ε α β : K) (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (PowerSeries.OnOpenDisc.subring K 1) :=
  Matrix.of fun i j ↦
    Filter.limUnder Filter.atTop fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j

/-- Unfolding lemma for `logMatrixOnOpenDisc`. -/
theorem logMatrixOnOpenDisc_def (a_p ε α β : K) (p : ℕ) :
    logMatrixOnOpenDisc a_p ε α β p =
      Matrix.of fun i j ↦
        Filter.limUnder Filter.atTop fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j := by
  rfl

/-- Entrywise formula for `logMatrixOnOpenDisc`. -/
theorem logMatrixOnOpenDisc_apply (a_p ε α β : K) (p : ℕ) (i j : Fin 2) :
    logMatrixOnOpenDisc a_p ε α β p i j =
      Filter.limUnder Filter.atTop fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j := by
  rfl

/-- The logarithm matrix $\mathcal{Log}_{a_p}(1 + T)$ viewed as a $2 \times 2$ matrix of formal
power series over $K$. -/
noncomputable def logMatrix (a_p ε α β : K) (p : ℕ) : Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  (logMatrixOnOpenDisc a_p ε α β p).map Subtype.val

/-- Unfolding lemma for `logMatrix`. -/
theorem logMatrix_def (a_p ε α β : K) (p : ℕ) :
    logMatrix a_p ε α β p = (logMatrixOnOpenDisc a_p ε α β p).map Subtype.val := by
  rfl

@[simp]
theorem logMatrix_apply (a_p ε α β : K) (p : ℕ) (i j : Fin 2) :
    logMatrix a_p ε α β p i j = (logMatrixOnOpenDisc a_p ε α β p i j : PowerSeries K) := by
  rfl

/-- Every entry of `logMatrix` converges on the open unit disc. -/
theorem onOpenDisc_logMatrix (a_p ε α β : K) (p : ℕ) (i j : Fin 2) :
    (logMatrix a_p ε α β p i j).OnOpenDisc 1 :=
  PowerSeries.OnOpenDisc.mem_subring.mp (logMatrixOnOpenDisc a_p ε α β p i j).2

end LogMatrixDef

section MatrixNormBounds

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

/-- Exact columnwise Gauss-norm difference bound at the Amice radius $r_h$ between consecutive
finite-stage logarithm matrices $\mathcal{Log}_{a_p}^{(h+m+1)}(1 + T)$ and
$\mathcal{Log}_{a_p}^{(h+m)}(1 + T)$. -/
theorem norm_restrict_logMatrixApproxOnOpenDisc_succ_sub_le {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hidx m : ℕ) (i j : Fin 2) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
        (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m + 1) i j -
          logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j)‖ ≤
      (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 *
        ‖![α, β] j‖⁻¹ ^ (rootMatrixShift p + hidx + m + 1) := by
  set n := hidx + m
  set r := amiceRadiusIoo p hidx
  have hεp : ε * (p : K) ≠ 0 := mul_prime_ne_zero (p := p) hε
  let φ := evalOneAddRestrictHom (K := K) r
  have hlhs : TauCeti.PowerSeries.OnOpenDisc.restrict r
      (logMatrixApproxOnOpenDisc a_p ε α β p (n + 1) i j -
        logMatrixApproxOnOpenDisc a_p ε α β p n i j) =
      (φ.mapMatrix (logMatrixApprox a_p ε α β p (n + 1) - logMatrixApprox a_p ε α β p n)) i j := by
    simp only [φ, map_sub, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.map_apply,
      logMatrixApproxOnOpenDisc_apply, logMatrixApproxOneAdd_apply, evalOneAddRestrictHom_apply]
  rw [hlhs, logMatrixApprox_succ_sub a_p ε α β p n hεp, map_mul, map_mul, Matrix.mul_assoc]
  set P := φ.mapMatrix ((List.range n).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod
  set D := φ.mapMatrix
    (cyclotomicStepMatrix a_p ε p (n + 1) - (frobeniusStepMatrix a_p ε p).map Polynomial.C)
  set R := φ.mapMatrix ((rootMatrix a_p ε α β p (n + 1)).map Polynomial.C)
  have hD00 : D 0 0 = 0 := by simp [D, RingHom.mapMatrix_apply]
  have hD01 : D 0 1 = 0 := by simp [D, RingHom.mapMatrix_apply]
  have hD11 : D 1 1 = 0 := by simp [D, RingHom.mapMatrix_apply]
  have hD10 : D 1 0 = -(algebraMap K _ ε *
      TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom
          ((Polynomial.cyclotomic (p ^ (n + 1)) K).comp (Polynomial.X + 1) -
            Polynomial.C (p : K)))) := by
    have hpoly : -(Polynomial.C ε * Polynomial.cyclotomic (p ^ (n + 1)) K) -
        Polynomial.C (-(ε * (p : K))) =
        -(Polynomial.C ε * (Polynomial.cyclotomic (p ^ (n + 1)) K - Polynomial.C (p : K))) := by
      rw [map_neg, map_mul, map_natCast]
      ring
    change evalOneAddRestrictHom r (cyclotomicStepMatrix a_p ε p (n + 1) 1 0 -
        Polynomial.C (frobeniusStepMatrix a_p ε p 1 0)) = _
    rw [cyclotomicStepMatrix_apply_one_zero, frobeniusStepMatrix_apply_one_zero, hpoly,
      map_neg, map_mul, evalOneAddRestrictHom_C, evalOneAddRestrictHom_apply,
      Polynomial.sub_comp, Polynomial.C_comp]
  have hDR0 : (D * R) 0 j = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hD00, hD01]
  have hDR1 : (D * R) 1 j = D 1 0 * R 0 j := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hD11]
  have hPDR : (P * (D * R)) i j = P i 1 * (D 1 0 * R 0 j) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, hDR0, hDR1, mul_zero, zero_add]
  rw [hPDR]
  have hPi1 : ‖P i 1‖ ≤ 1 := by
    simpa only [P, φ, RingHom.mapMatrix_apply, Matrix.map_apply, evalOneAddRestrictHom_apply] using
      norm_restrict_prefixProd_le_one (p := p) ha hε.le r n i 1
  have hR0j : ‖R 0 j‖ = ‖![α, β] j‖⁻¹ ^ (rootMatrixShift p + hidx + m + 1) := by
    change ‖evalOneAddRestrictHom r (Polynomial.C (rootMatrix a_p ε α β p (n + 1) 0 j))‖ = _
    rw [evalOneAddRestrictHom_C, norm_algebraMap_isRestricted, rootMatrix_entry_zero h hε,
      norm_neg, norm_pow, norm_inv]
    congr 1
    omega
  have hD10_le : ‖D 1 0‖ ≤ (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 := by
    rw [hD10, norm_neg]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_algebraMap_isRestricted, hε, one_mul]
    exact norm_restrict_cyclotomic_comp_one_add_sub_p_le hidx m
  calc ‖P i 1 * (D 1 0 * R 0 j)‖
      ≤ ‖P i 1‖ * ‖D 1 0 * R 0 j‖ := norm_mul_le _ _
    _ ≤ 1 * (‖D 1 0‖ * ‖R 0 j‖) :=
        mul_le_mul hPi1 (norm_mul_le _ _) (norm_nonneg _) zero_le_one
    _ = ‖D 1 0‖ * ‖R 0 j‖ := one_mul _
    _ ≤ (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 *
          ‖![α, β] j‖⁻¹ ^ (rootMatrixShift p + hidx + m + 1) := by
        rw [hR0j]
        exact mul_le_mul_of_nonneg_right hD10_le (by positivity)

/-- Columnwise Cauchy convergence of `logMatrixApproxOnOpenDisc` in `OnOpenDisc.subring K 1`
whenever the corresponding Hecke root $\lambda_j \in \{\alpha, \beta\}$ satisfies
$p^{-1} < \|\lambda_j\|$. -/
theorem cauchySeq_logMatrixApproxOnOpenDisc_col {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (i j : Fin 2) (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    CauchySeq fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlam_pos : 0 < ‖![α, β] j‖ := (inv_pos.mpr hp_pos).trans hlam
  set q := (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hmul : (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹ < ‖![α, β] j‖ * ‖![α, β] j‖⁻¹ :=
      mul_lt_mul_of_pos_right hlam (inv_pos.mpr hlam_pos)
    simpa [q, mul_inv_cancel₀ hlam_pos.ne'] using hmul
  rw [CauchySeq, ← TauCeti.PowerSeries.OnOpenDisc.isUniformInducing_restrictFamily.cauchy_map_iff,
    Filter.map_map, cauchy_pi_iff']
  intro r
  rw [Filter.map_map]
  simp only [Function.comp_def, Function.eval,
    TauCeti.PowerSeries.OnOpenDisc.restrictFamily_apply]
  obtain ⟨hidx, hr⟩ : ∃ hidx : ℕ, (r : ℝ) ≤ TauCeti.amiceRadius p hidx := by
    have hev := (TauCeti.tendsto_amiceRadius (p := p)).eventually (Ioi_mem_nhds r.2.2)
    obtain ⟨hidx, hhidx⟩ := hev.exists
    exact ⟨hidx, hhidx.le⟩
  refine Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_
  set C := TauCeti.amiceRadius p 0 * ‖![α, β] j‖⁻¹ ^ (rootMatrixShift p + hidx + 1)
  have hC : 0 ≤ C := mul_nonneg (TauCeti.amiceRadius_pos (p := p) 0).le (by positivity)
  have htend : Tendsto (fun m : ℕ ↦ C * q ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨hidx + M, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine (norm_restrict_le_of_le (r := r) (s := amiceRadiusIoo p hidx)
    ((coe_amiceRadiusIoo p hidx).symm ▸ hr) _).trans_lt ?_
  have hstep : ∀ k : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M + (k + 1)) i j -
            logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M + k) i j)‖ ≤ C * q ^ M := by
    intro k
    have heq1 : hidx + M + (k + 1) = hidx + (M + k) + 1 := by omega
    have heq2 : hidx + M + k = hidx + (M + k) := by omega
    rw [heq1, heq2]
    refine (norm_restrict_logMatrixApproxOnOpenDisc_succ_sub_le h ha hε hidx (M + k) i j).trans ?_
    have hpow :
        (p : ℝ)⁻¹ ^ (M + k) * TauCeti.amiceRadius p 0 *
            ‖![α, β] j‖⁻¹ ^ (rootMatrixShift p + hidx + (M + k) + 1) =
          C * q ^ (M + k) := by
      have hexp : rootMatrixShift p + hidx + (M + k) + 1 =
          (rootMatrixShift p + hidx + 1) + (M + k) := by omega
      rw [hexp, pow_add, mul_pow]
      ring
    rw [hpow, pow_add, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hC (by positivity)) (pow_le_one₀ hq0 hq1.le)
  have hfrom : ∀ n, hidx + M ≤ n →
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixApproxOnOpenDisc a_p ε α β p n i j -
            logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M) i j)‖ ≤ C * q ^ M := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [map_sub] using norm_sub_le_of_ultrametric_steps
      (f := fun k ↦ TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
        (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M + k) i j))
      (mul_nonneg hC (by positivity)) (fun k ↦ by simpa [map_sub] using hstep k) d
  have hsplit : logMatrixApproxOnOpenDisc a_p ε α β p n₁ i j -
      logMatrixApproxOnOpenDisc a_p ε α β p n₂ i j =
      (logMatrixApproxOnOpenDisc a_p ε α β p n₁ i j -
        logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M) i j) -
      (logMatrixApproxOnOpenDisc a_p ε α β p n₂ i j -
        logMatrixApproxOnOpenDisc a_p ε α β p (hidx + M) i j) := by
    abel
  rw [hsplit, map_sub]
  exact ((norm_sub_le_max _ _).trans
    (max_le (hfrom n₁ hn₁) (hfrom n₂ hn₂))).trans_lt (hM M (le_refl M))

variable [CompleteSpace K]

private theorem tendsto_logMatrixApproxOnOpenDisc_col {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (i j : Fin 2) (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    Tendsto (fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j) atTop
      (𝓝 (logMatrixOnOpenDisc a_p ε α β p i j)) :=
  tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (cauchySeq_logMatrixApproxOnOpenDisc_col h ha hε i j hlam))

/-- Convergence of the first column of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ in
`OnOpenDisc.subring K 1` whenever $p^{-1} < \|\alpha\|$. -/
theorem tendsto_logMatrixApproxOnOpenDisc_col0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    Tendsto (fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i 0) atTop
      (𝓝 (logMatrixOnOpenDisc a_p ε α β p i 0)) :=
  tendsto_logMatrixApproxOnOpenDisc_col h ha hε i 0 hα

/-- Convergence of the second column of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ in
`OnOpenDisc.subring K 1` whenever $p^{-1} < \|\beta\|$. -/
theorem tendsto_logMatrixApproxOnOpenDisc_col1 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hβ : (p : ℝ)⁻¹ < ‖β‖) (i : Fin 2) :
    Tendsto (fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i 1) atTop
      (𝓝 (logMatrixOnOpenDisc a_p ε α β p i 1)) :=
  tendsto_logMatrixApproxOnOpenDisc_col h ha hε i 1 hβ

/-- **Supersingular convergence.** When $\|a_p\| < 1$ and $\|\varepsilon\| = 1$, all four entries
of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ converge in `OnOpenDisc.subring K 1` to
`logMatrixOnOpenDisc`. -/
theorem tendsto_logMatrixApproxOnOpenDisc_supersingular {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) (i j : Fin 2) :
    Tendsto (fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i j) atTop
      (𝓝 (logMatrixOnOpenDisc a_p ε α β p i j)) := by
  obtain ⟨_, _, hα, hβ⟩ := norm_roots_of_supersingular h hε ha
  fin_cases j
  · exact tendsto_logMatrixApproxOnOpenDisc_col0 h ha.le hε hα i
  · exact tendsto_logMatrixApproxOnOpenDisc_col1 h ha.le hε hβ i

/-- **Ordinary first-column convergence.** When $\|a_p\| = 1$, $\|\varepsilon\| = 1$, and
$\|\beta\| \le \|\alpha\|$, both entries of the first column of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$
converge in `OnOpenDisc.subring K 1` to `logMatrixOnOpenDisc`. -/
theorem tendsto_logMatrixApproxOnOpenDisc_ordinary_col0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1) (hβα : ‖β‖ ≤ ‖α‖)
    (i : Fin 2) :
    Tendsto (fun n ↦ logMatrixApproxOnOpenDisc a_p ε α β p n i 0) atTop
      (𝓝 (logMatrixOnOpenDisc a_p ε α β p i 0)) := by
  obtain ⟨hα, _⟩ := norm_roots_of_ordinary h hε ha hβα
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact tendsto_logMatrixApproxOnOpenDisc_col0 h ha.le hε
    (hα.symm ▸ inv_lt_one_of_one_lt₀ hp1) i

/-- Coefficientwise convergence of the first column of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ to
`logMatrix`. -/
theorem tendsto_coeff_logMatrixApproxOneAdd_col0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) (m : ℕ) :
    Tendsto (fun n ↦ (logMatrixApproxOneAdd a_p ε α β p n i 0).coeff m) atTop
      (𝓝 ((logMatrix a_p ε α β p i 0).coeff m)) := by
  have hcont :=
    (TauCeti.PowerSeries.OnOpenDisc.uniformContinuous_coeff (R := K) (R₀ := 1) m).continuous
  simpa only [Function.comp_def, logMatrixApproxOnOpenDisc_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coeff_coe, logMatrix_apply] using
    (hcont.tendsto _).comp (tendsto_logMatrixApproxOnOpenDisc_col0 h ha hε hα i)

/-- Coefficientwise convergence of the second column of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$ to
`logMatrix`. -/
theorem tendsto_coeff_logMatrixApproxOneAdd_col1 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hβ : (p : ℝ)⁻¹ < ‖β‖) (i : Fin 2) (m : ℕ) :
    Tendsto (fun n ↦ (logMatrixApproxOneAdd a_p ε α β p n i 1).coeff m) atTop
      (𝓝 ((logMatrix a_p ε α β p i 1).coeff m)) := by
  have hcont :=
    (TauCeti.PowerSeries.OnOpenDisc.uniformContinuous_coeff (R := K) (R₀ := 1) m).continuous
  simpa only [Function.comp_def, logMatrixApproxOnOpenDisc_apply,
    PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coeff_coe, logMatrix_apply] using
    (hcont.tendsto _).comp (tendsto_logMatrixApproxOnOpenDisc_col1 h ha hε hβ i)

end MatrixNormBounds

end Convergence

/-! ### Growth order $O(\|\lambda_j\|^{-h}) = o(p^h)$ at Amice radii -/

section GrowthOrder

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K]

private theorem norm_restrict_logMatrixOnOpenDisc_col_le {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (i j : Fin 2) (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ hidx : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixOnOpenDisc a_p ε α β p i j)‖ ≤
        C * ‖![α, β] j‖⁻¹ ^ hidx := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlam_pos : 0 < ‖![α, β] j‖ := (inv_pos.mpr hp_pos).trans hlam
  set c := rootMatrixShift p
  set q := (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have hmul : (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹ < ‖![α, β] j‖ * ‖![α, β] j‖⁻¹ :=
      mul_lt_mul_of_pos_right hlam (inv_pos.mpr hlam_pos)
    exact (by simpa [q, mul_inv_cancel₀ hlam_pos.ne'] using hmul : q < 1).le
  set C₁ := max 1 ‖![β, α] j‖ * ‖![α, β] j‖⁻¹ ^ c
  set C₂ := TauCeti.amiceRadius p 0 * ‖![α, β] j‖⁻¹ ^ (c + 1)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := mul_nonneg (TauCeti.amiceRadius_pos (p := p) 0).le (by positivity)
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun hidx ↦ ?_⟩
  set r := amiceRadiusIoo p hidx
  have hinit : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
      (logMatrixApproxOnOpenDisc a_p ε α β p hidx i j)‖ ≤ C₁ * ‖![α, β] j‖⁻¹ ^ hidx := by
    let φ := evalOneAddRestrictHom (K := K) r
    have heq : TauCeti.PowerSeries.OnOpenDisc.restrict r
        (logMatrixApproxOnOpenDisc a_p ε α β p hidx i j) =
        (φ.mapMatrix (logMatrixApprox a_p ε α β p hidx)) i j := by
      simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply,
        logMatrixApproxOnOpenDisc_apply, logMatrixApproxOneAdd_apply, evalOneAddRestrictHom_apply]
    rw [heq, logMatrixApprox_def, map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hP0 : ‖φ.mapMatrix
        ((List.range hidx).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod i 0‖ ≤ 1 := by
      simpa only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, evalOneAddRestrictHom_apply] using
        norm_restrict_prefixProd_le_one (p := p) ha hε.le r hidx i 0
    have hP1 : ‖φ.mapMatrix
        ((List.range hidx).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod i 1‖ ≤ 1 := by
      simpa only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, evalOneAddRestrictHom_apply] using
        norm_restrict_prefixProd_le_one (p := p) ha hε.le r hidx i 1
    have hR0 : ‖φ.mapMatrix ((rootMatrix a_p ε α β p hidx).map Polynomial.C) 0 j‖ =
        ‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx := by
      change ‖evalOneAddRestrictHom r (Polynomial.C (rootMatrix a_p ε α β p hidx 0 j))‖ = _
      rw [evalOneAddRestrictHom_C, norm_algebraMap_isRestricted, rootMatrix_entry_zero h hε,
        norm_neg, norm_pow, norm_inv, pow_add]
    have hR1 : ‖φ.mapMatrix ((rootMatrix a_p ε α β p hidx).map Polynomial.C) 1 j‖ =
        ‖![β, α] j‖ * ‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx := by
      change ‖evalOneAddRestrictHom r (Polynomial.C (rootMatrix a_p ε α β p hidx 1 j))‖ = _
      rw [evalOneAddRestrictHom_C, norm_algebraMap_isRestricted, rootMatrix_entry_one h hε,
        norm_mul, norm_pow, norm_inv, pow_add, ← mul_assoc]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      rw [hR0]
      calc ‖φ.mapMatrix ((List.range hidx).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod
              i 0‖ * (‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx)
          ≤ 1 * (‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx) :=
            mul_le_mul_of_nonneg_right hP0 (by positivity)
        _ ≤ C₁ * ‖![α, β] j‖⁻¹ ^ hidx := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_mul_of_one_le_left (by positivity) (le_max_left 1 _)
    · refine (norm_mul_le _ _).trans ?_
      rw [hR1]
      calc ‖φ.mapMatrix ((List.range hidx).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod
              i 1‖ * (‖![β, α] j‖ * ‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx)
          ≤ 1 * (‖![β, α] j‖ * ‖![α, β] j‖⁻¹ ^ c * ‖![α, β] j‖⁻¹ ^ hidx) :=
            mul_le_mul_of_nonneg_right hP1 (by positivity)
        _ ≤ C₁ * ‖![α, β] j‖⁻¹ ^ hidx := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
  have hstep : ∀ k : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + (k + 1)) i j -
            logMatrixApproxOnOpenDisc a_p ε α β p (hidx + k) i j)‖ ≤
        C₂ * ‖![α, β] j‖⁻¹ ^ hidx := by
    intro k
    rw [← Nat.add_assoc]
    refine (norm_restrict_logMatrixApproxOnOpenDisc_succ_sub_le h ha hε hidx k i j).trans ?_
    have hpow : (p : ℝ)⁻¹ ^ k * TauCeti.amiceRadius p 0 *
        ‖![α, β] j‖⁻¹ ^ (c + hidx + k + 1) =
        (C₂ * ‖![α, β] j‖⁻¹ ^ hidx) * q ^ k := by
      have hexp : c + hidx + k + 1 = (c + 1) + hidx + k := by omega
      rw [hexp, pow_add, pow_add, mul_pow]
      ring
    rw [hpow]
    exact mul_le_of_le_one_right (mul_nonneg hC₂ (by positivity)) (pow_le_one₀ hq0 hq1)
  have hall : ∀ m : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j)‖ ≤
        max C₁ C₂ * ‖![α, β] j‖⁻¹ ^ hidx := by
    intro m
    have hdiff : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
        (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j) -
        TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p hidx i j)‖ ≤ C₂ * ‖![α, β] j‖⁻¹ ^ hidx := by
      simpa using norm_sub_le_of_ultrametric_steps
        (f := fun k ↦ TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + k) i j))
        (mul_nonneg hC₂ (by positivity)) (fun k ↦ by simpa [map_sub] using hstep k) m
    have hsplit : TauCeti.PowerSeries.OnOpenDisc.restrict r
        (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j) =
        (TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j) -
          TauCeti.PowerSeries.OnOpenDisc.restrict r
            (logMatrixApproxOnOpenDisc a_p ε α β p hidx i j)) +
        TauCeti.PowerSeries.OnOpenDisc.restrict r
          (logMatrixApproxOnOpenDisc a_p ε α β p hidx i j) := by
      abel
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
    · exact hinit.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  have htend : Tendsto
      (fun m ↦ ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
        (logMatrixApproxOnOpenDisc a_p ε α β p (hidx + m) i j)‖)
      atTop
      (𝓝 ‖TauCeti.PowerSeries.OnOpenDisc.restrict r (logMatrixOnOpenDisc a_p ε α β p i j)‖) := by
    have h1 :=
      ((TauCeti.PowerSeries.OnOpenDisc.uniformContinuous_restrict r).continuous.tendsto _).comp
        ((tendsto_logMatrixApproxOnOpenDisc_col h ha hε i j hlam).comp (tendsto_add_atTop_nat hidx))
    simpa only [Function.comp_def, Nat.add_comm] using h1.norm
  exact le_of_tendsto htend (.of_forall hall)

/-- $O(\|\alpha\|^{-h})$ Gauss-norm growth bound for the first column of `logMatrixOnOpenDisc`
at the Amice radii $r_h$. -/
theorem norm_restrict_logMatrixOnOpenDisc_col0_le {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ hidx : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixOnOpenDisc a_p ε α β p i 0)‖ ≤
        C * ‖α‖⁻¹ ^ hidx :=
  norm_restrict_logMatrixOnOpenDisc_col_le h ha hε i 0 hα

/-- $O(\|\beta\|^{-h})$ Gauss-norm growth bound for the second column of `logMatrixOnOpenDisc`
at the Amice radii $r_h$. -/
theorem norm_restrict_logMatrixOnOpenDisc_col1_le {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hβ : (p : ℝ)⁻¹ < ‖β‖) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ hidx : ℕ,
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixOnOpenDisc a_p ε α β p i 1)‖ ≤
        C * ‖β‖⁻¹ ^ hidx :=
  norm_restrict_logMatrixOnOpenDisc_col_le h ha hε i 1 hβ

private theorem tendsto_gaussNorm_logMatrix_div_prime_pow_col {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (i j : Fin 2) (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    Tendsto
      (fun hidx : ℕ ↦
        (logMatrix a_p ε α β p i j).gaussNorm norm (TauCeti.amiceRadius p hidx) /
          (p : ℝ) ^ hidx)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := norm_restrict_logMatrixOnOpenDisc_col_le h ha hε i j hlam
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hlam_pos : 0 < ‖![α, β] j‖ := (inv_pos.mpr hp_pos).trans hlam
  set q := (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hmul : (p : ℝ)⁻¹ * ‖![α, β] j‖⁻¹ < ‖![α, β] j‖ * ‖![α, β] j‖⁻¹ :=
      mul_lt_mul_of_pos_right hlam (inv_pos.mpr hlam_pos)
    simpa [q, mul_inv_cancel₀ hlam_pos.ne'] using hmul
  refine squeeze_zero
    (fun hidx ↦ div_nonneg (PowerSeries.gaussNorm_nonneg norm _ _ norm_nonneg) (by positivity))
    (fun hidx ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C)
  have hgn : (logMatrix a_p ε α β p i j).gaussNorm norm (TauCeti.amiceRadius p hidx) =
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
        (logMatrixOnOpenDisc a_p ε α β p i j)‖ := by
    rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.OnOpenDisc.coe_restrict,
      coe_amiceRadiusIoo, logMatrix_apply]
  rw [hgn]
  calc ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p hidx)
          (logMatrixOnOpenDisc a_p ε α β p i j)‖ / (p : ℝ) ^ hidx
      ≤ (C * ‖![α, β] j‖⁻¹ ^ hidx) / (p : ℝ) ^ hidx :=
        div_le_div_of_nonneg_right (hbound hidx) (by positivity)
    _ = C * q ^ hidx := by
        rw [div_eq_mul_inv, ← inv_pow, mul_assoc, mul_pow, mul_comm ((p : ℝ)⁻¹ ^ hidx)]

/-- $o(p^h)$ Gauss-norm growth bound for the first column of `logMatrix` at the Amice radii
$r_h$. -/
theorem tendsto_gaussNorm_logMatrix_div_prime_pow_col0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) (i : Fin 2) :
    Tendsto
      (fun hidx : ℕ ↦
        (logMatrix a_p ε α β p i 0).gaussNorm norm (TauCeti.amiceRadius p hidx) /
          (p : ℝ) ^ hidx)
      atTop (𝓝 0) :=
  tendsto_gaussNorm_logMatrix_div_prime_pow_col h ha hε i 0 hα

/-- $o(p^h)$ Gauss-norm growth bound for the second column of `logMatrix` at the Amice radii
$r_h$. -/
theorem tendsto_gaussNorm_logMatrix_div_prime_pow_col1 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hβ : (p : ℝ)⁻¹ < ‖β‖) (i : Fin 2) :
    Tendsto
      (fun hidx : ℕ ↦
        (logMatrix a_p ε α β p i 1).gaussNorm norm (TauCeti.amiceRadius p hidx) /
          (p : ℝ) ^ hidx)
      atTop (𝓝 0) :=
  tendsto_gaussNorm_logMatrix_div_prime_pow_col h ha hε i 1 hβ

/-- $o(p^h)$ Gauss-norm growth bound for all entries of `logMatrix` in the supersingular
case $\|a_p\| < 1$. -/
theorem tendsto_gaussNorm_logMatrix_div_prime_pow_supersingular {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) (i j : Fin 2) :
    Tendsto
      (fun hidx : ℕ ↦
        (logMatrix a_p ε α β p i j).gaussNorm norm (TauCeti.amiceRadius p hidx) /
          (p : ℝ) ^ hidx)
      atTop (𝓝 0) := by
  obtain ⟨_, _, hα, hβ⟩ := norm_roots_of_supersingular h hε ha
  fin_cases j
  · exact tendsto_gaussNorm_logMatrix_div_prime_pow_col0 h ha.le hε hα i
  · exact tendsto_gaussNorm_logMatrix_div_prime_pow_col1 h ha.le hε hβ i

/-- $o(p^h)$ Gauss-norm growth bound for the first column of `logMatrix` in the ordinary
case $\|a_p\| = 1$. -/
theorem tendsto_gaussNorm_logMatrix_div_prime_pow_ordinary_col0 {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1) (hβα : ‖β‖ ≤ ‖α‖)
    (i : Fin 2) :
    Tendsto
      (fun hidx : ℕ ↦
        (logMatrix a_p ε α β p i 0).gaussNorm norm (TauCeti.amiceRadius p hidx) /
          (p : ℝ) ^ hidx)
      atTop (𝓝 0) := by
  obtain ⟨hα, _⟩ := norm_roots_of_ordinary h hε ha hβα
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact tendsto_gaussNorm_logMatrix_div_prime_pow_col0 h ha.le hε
    (hα.symm ▸ inv_lt_one_of_one_lt₀ hp1) i

end GrowthOrder

/-! ### Evaluation at $p^k$-th roots of unity -/

section Evaluation

variable {p : ℕ} [hp : Fact p.Prime]

/-- Stabilization of `logMatrixApprox` evaluated via `Polynomial.eval₂ (algebraMap K A) ζ` at any
$p^k$-th root of unity $\zeta$ in a commutative $K$-algebra $A$. -/
theorem eval₂_logMatrixApprox_of_pow_eq_one {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (a_p ε α β : K) {ζ : A} {k n : ℕ} (hζ : ζ ^ (p ^ k) = 1) (hkn : k ≤ n)
    (hεp : ε * (p : K) ≠ 0) :
    (logMatrixApprox a_p ε α β p n).map (Polynomial.eval₂ (algebraMap K A) ζ) =
      (logMatrixApprox a_p ε α β p k).map (Polynomial.eval₂ (algebraMap K A) ζ) := by
  let φ : K[X] →+* A := Polynomial.eval₂RingHom (algebraMap K A) ζ
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hstep : φ.mapMatrix (cyclotomicStepMatrix a_p ε p (m + 1)) =
        (frobeniusStepMatrix a_p ε p).map (algebraMap K A) := by
      have hcyc : Polynomial.eval₂ (algebraMap K A) ζ (Polynomial.cyclotomic (p ^ (m + 1)) K) =
          (p : A) := by
        rw [← Polynomial.eval_map, Polynomial.map_cyclotomic]
        exact eval_cyclotomic_prime_pow_of_pow_eq_one hζ (Nat.lt_succ_of_le hkm)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [φ, RingHom.mapMatrix_apply, hcyc]
    have hroot : ∀ r : ℕ, φ.mapMatrix ((rootMatrix a_p ε α β p r).map Polynomial.C) =
        (rootMatrix a_p ε α β p r).map (algebraMap K A) := by
      intro r
      ext i j
      simp [φ, RingHom.mapMatrix_apply]
    have hcomp : (frobeniusStepMatrix a_p ε p).map (algebraMap K A) *
        (rootMatrix a_p ε α β p (m + 1)).map (algebraMap K A) =
        (rootMatrix a_p ε α β p m).map (algebraMap K A) := by
      have h := congrArg (Matrix.map · (algebraMap K A))
        (frobeniusStepMatrix_mul_rootMatrix_succ (a_p := a_p) α β m hεp)
      simpa only [← RingHom.mapMatrix_apply, map_mul] using h
    change φ.mapMatrix (logMatrixApprox a_p ε α β p (m + 1)) =
      (logMatrixApprox a_p ε α β p k).map (Polynomial.eval₂ (algebraMap K A) ζ)
    rw [logMatrixApprox_succ, map_mul, map_mul, hstep, hroot (m + 1), Matrix.mul_assoc, hcomp,
      ← hroot m, ← map_mul, ← logMatrixApprox_def]
    exact ih

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K]

private theorem evalAt_logMatrix_col_of_pow_eq_one {A : Type*} [NormedField A] [CompleteSpace A]
    [NormedAlgebra K A] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) (i j : Fin 2)
    (hlam : (p : ℝ)⁻¹ < ‖![α, β] j‖) :
    (logMatrix a_p ε α β p i j).evalAt (ζ - 1) =
      (logMatrixApprox a_p ε α β p k i j).eval₂ (algebraMap K A) ζ := by
  have : IsUltrametricDist A := IsUltrametricDist.of_normedAlgebra K
  have hnatA : ∀ m : ℕ, ‖(m : A)‖ ≤ 1 := fun m ↦ by
    rw [← map_natCast (algebraMap K A), norm_algebraMap']
    exact norm_natCast_le_one_of_padic (p := p) m
  have hpA : ‖(p : A)‖ ≤ (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap K A), norm_algebraMap',
      TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]
  have hζ1 : ‖ζ - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime_pow_eq_one_aux hnatA hpA hζ
  have hcont := TauCeti.PowerSeries.OnOpenDisc.continuous_evalAtHom (R := K) (A := A) (R₀ := 1) hζ1
  have htend : Tendsto
      (fun n ↦ (logMatrixApproxOnOpenDisc a_p ε α β p n i j : PowerSeries K).evalAt (ζ - 1))
      atTop (𝓝 ((logMatrix a_p ε α β p i j).evalAt (ζ - 1))) := by
    simpa only [Function.comp_def, PowerSeries.OnOpenDisc.evalAtHom_apply, logMatrix_apply] using
      (hcont.tendsto _).comp (tendsto_logMatrixApproxOnOpenDisc_col h ha hε i j hlam)
  have hεp : ε * (p : K) ≠ 0 := mul_prime_ne_zero (p := p) hε
  have hev : ∀ᶠ n in atTop,
      (logMatrixApproxOnOpenDisc a_p ε α β p n i j : PowerSeries K).evalAt (ζ - 1) =
        (logMatrixApprox a_p ε α β p k i j).eval₂ (algebraMap K A) ζ := by
    filter_upwards [eventually_ge_atTop k] with n hkn
    rw [logMatrixApproxOnOpenDisc_apply, PowerSeries.OnOpenDisc.coe_polynomialHom,
      logMatrixApproxOneAdd_apply, PowerSeries.evalAt_coe, Polynomial.aeval_def,
      Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one,
      sub_add_cancel]
    have hmat := eval₂_logMatrixApprox_of_pow_eq_one a_p ε α β hζ hkn hεp
    simpa only [Matrix.map_apply] using congrFun (congrFun hmat i) j
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Evaluation of the first column of `logMatrix` at $\zeta - 1$ for any $p^k$-th root of unity
$\zeta$ in a complete normed field extension $A / K$, when $p^{-1} < \|\alpha\|$. -/
theorem evalAt_logMatrix_col0_of_pow_eq_one {A : Type*} [NormedField A] [CompleteSpace A]
    [NormedAlgebra K A] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) (i : Fin 2) :
    (logMatrix a_p ε α β p i 0).evalAt (ζ - 1) =
      (logMatrixApprox a_p ε α β p k i 0).eval₂ (algebraMap K A) ζ :=
  evalAt_logMatrix_col_of_pow_eq_one h ha hε hζ i 0 hα

/-- Evaluation of the second column of `logMatrix` at $\zeta - 1$ for any $p^k$-th root of unity
$\zeta$ in a complete normed field extension $A / K$, when $p^{-1} < \|\beta\|$. -/
theorem evalAt_logMatrix_col1_of_pow_eq_one {A : Type*} [NormedField A] [CompleteSpace A]
    [NormedAlgebra K A] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hβ : (p : ℝ)⁻¹ < ‖β‖) {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) (i : Fin 2) :
    (logMatrix a_p ε α β p i 1).evalAt (ζ - 1) =
      (logMatrixApprox a_p ε α β p k i 1).eval₂ (algebraMap K A) ζ :=
  evalAt_logMatrix_col_of_pow_eq_one h ha hε hζ i 1 hβ

/-- Evaluation of the first column of `logMatrix` at $\zeta - 1$ for a $p^k$-th root of unity
$\zeta \in K$, when $p^{-1} < \|\alpha\|$. -/
theorem evalAt_logMatrix_col0_of_pow_eq_one_self {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ = 1)
    (hα : (p : ℝ)⁻¹ < ‖α‖) {k : ℕ} {ζ : K} (hζ : ζ ^ (p ^ k) = 1) (i : Fin 2) :
    (logMatrix a_p ε α β p i 0).evalAt (ζ - 1) =
      (logMatrixApprox a_p ε α β p k i 0).eval ζ := by
  simpa [Polynomial.eval₂_id] using
    evalAt_logMatrix_col0_of_pow_eq_one (A := K) h ha hε hα hζ i

/-- **Evaluation of the full logarithm matrix (supersingular case).** When $\|a_p\| < 1$ and
$\|\varepsilon\| = 1$, evaluating $\mathcal{Log}_{a_p}(1 + T)$ at $T = \zeta - 1$ for any
$p^k$-th root of unity $\zeta$ in a complete normed field extension $A / K$ yields
$\mathcal{Log}_{a_p}^{(k)}(\zeta)$. -/
theorem evalAt_logMatrix_of_pow_eq_one {A : Type*} [NormedField A] [CompleteSpace A]
    [NormedAlgebra K A] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) :
    (logMatrix a_p ε α β p).map (fun F ↦ F.evalAt (ζ - 1)) =
      (logMatrixApprox a_p ε α β p k).map (Polynomial.eval₂ (algebraMap K A) ζ) := by
  obtain ⟨_, _, hα, hβ⟩ := norm_roots_of_supersingular h hε ha
  ext i j
  fin_cases j
  · exact evalAt_logMatrix_col0_of_pow_eq_one h ha.le hε hα hζ i
  · exact evalAt_logMatrix_col1_of_pow_eq_one h ha.le hε hβ hζ i

/-- Evaluation of the full logarithm matrix at a $p^k$-th root of unity $\zeta \in K$ in the
supersingular case $\|a_p\| < 1$. -/
theorem evalAt_logMatrix_of_pow_eq_one_self {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1)
    {k : ℕ} {ζ : K} (hζ : ζ ^ (p ^ k) = 1) :
    (logMatrix a_p ε α β p).map (fun F ↦ F.evalAt (ζ - 1)) =
      (logMatrixApprox a_p ε α β p k).map (Polynomial.eval ζ) := by
  rw [evalAt_logMatrix_of_pow_eq_one (A := K) h hε ha hζ]
  ext i j
  simp [Polynomial.eval₂_id]

end Evaluation

end Papers.arxiv_2211_08334

end
