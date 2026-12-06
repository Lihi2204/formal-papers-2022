module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04413.ConcreteWitnesses

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Compiling Counterexamples for Source Discrepancies

Genuine-carrier counterexamples in `arXiv:2207.04413v1`
(`AlgorithmNmasZeroFinal.tex`) satisfying all standing and local
assumptions of the paper:

1. **Erratum 1 (`Algorithm 2`, Step 3 relative box $B_\delta$)**: on the
   $(2+1)$ equilateral witness `(m2Eq, q0Pair, q0L4)`, `q0Pair 0 1 = 0`, so
   `relBoxNeighborhood δ q0Pair q0L4` collapses to $y_1 = 0$ for every $\delta$, excluding both
   `(qEq mNext, qNextEq mNext)` and any rotational-slice analytic continuation branch for
   $m_3 > 0$, whereas `absBoxNeighborhood` holds.
2. **Erratum 2 (Section 4 radial RMS `\Delta R_m`)**: the literal sum over $1 \le i < j \le n$
   contains $n(n - 1)/2 \ne n(n + 1)/2 = \mathcal{N}$ pairs; `rmsRadialErrorWrong` strictly
   underestimates `rmsRadialError` between the normalized positive-mass CCs `appendConfig q0Pair 0`
   and `appendConfig (qEq (1/2)) (qNextEq (1/2))`, and vanishes between distinct restricted
   equilibria sharing `q0Pair`.
3. **Erratum 3 (symmetry inheritance without restricted-point invariance, Sections 4.1(1), 4.2(1),
   5(1))**: `q0Pair` is both $x$-axis symmetric and origin-symmetric, yet the analytic continuation
   branches from `(q0Pair, q0L4)` ($\sigma_y = 1$) and `(q0Pair, q0AnisoL4)` ($\sigma_y = 3/10$)
   lack both symmetries modulo any permutation $\sigma \in S_3$ near $m_3 = 0$.
4. **Erratum 4 (`Proposition 4` proof steps)**:
   - Holding $\lambda = U_n(m, q)$ fixed gives the equilateral family `(triConfig (√(1+t)) t, ...)`
     with inertia $I_S = 1 + 4t \ne 1$ for $t > 0$.
   - Eq. `(3.16)` carries a prefactor $m_{n+1}$ and vanishes identically at
     $m_{n+1} = 0$, even at non-equilibrium points where `extLast ≠ 0`.
   - Eqs. `(3.18)–(3.19)` omit primary mass weights $m_i$ and
     $\partial\lambda/\partial q$, failing even on `(m2Eq, q0Pair)`.
5. **Section 2 implicit domain `2 ≤ n`**: for `n = 1`, `U₁ = 0` and `I_S = 0`, so
   `IsBalancedConfig` allows `lam = -1` (refuting `lam_pos` and `lam_eq_div_matInertia`),
   `normalizeConfig` has `I_S(0) = 0 ≠ 1` (refuting
   `isNormalizedBalancedConfig_normalizeConfig_iff`), and `relEqVec = 0` with `I_S(0) = 1` does
   not force `barycenter = 0` (refuting `isNormalizedBalancedConfig_iff_relEqVec`).

## Main declarations

- `erratum1_relBoxNeighborhood_eq_fails`, `erratum1_relBoxNeighborhood_fails`,
  `erratum1_absBoxNeighborhood_holds`.
- `erratum2_card_ne_n_succ`, `eulerCollinear3_isNormalizedBalancedConfig`,
  `erratum2_positive_mass_cc_underestimate`, `erratum2_zero_wrong_positive_true`.
- `erratum3_central_symmetry_broken`, `erratum3_eq_branch_symmetry_broken`,
  `erratum3_aniso_symmetry_broken`.
- `fixedLamRelEqVec`, `erratum4_fixed_lam_not_normalized`, `weightedInertia`, `scriptF`,
  `erratum4_eq_1_2_degenerate_at_zero`, `gradScriptF`, `erratum4_weighted_grad_primary_differs`,
  `erratum4_weighted_hessian_primary_differs`.
- `n1_isBalancedConfig_neg_one`, `n1_normalizeConfig_not_normalized`,
  `n1_relEqVec_eq_zero_not_normalized`.

## Source correspondence

Corresponding statements and formulas in
`AlgorithmNmasZeroFinal.tex`:
- Step 3 (`B_\delta`) and Property 3 of `Algorithm 2`: `Erratum1`.
- Section 4 (`\Delta R_m`, `\mathcal{N} = n(n+1)/2`): `Erratum2`.
- Sections 4.1(1), 4.2(1), 5(1): `Erratum3`.
- Proof of `Proposition 4` (compiled Proposition 6), Eq. (3.16), Eqs. (3.18)–(3.19):
  `Erratum4`.
- Section 2 (lines 259–281, 354–390, implicit $2 \le n$): `Section2OneBody`.

## Formalization Notes

This module contains the Lean-verified counterexamples documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_04413

open Filter
open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

private lemma q0Pair_0 : q0Pair 0 = !₂[-1, 0] := by
  rw [q0Pair_def]
  rfl

private lemma q0Pair_1 : q0Pair 1 = !₂[1, 0] := by
  rw [q0Pair_def]
  rfl

/-! ### Erratum 1: relative coordinate box in Step 3 of Algorithm 2 -/

section Erratum1

private lemma q0Pair_zero_one_eq_zero : q0Pair 0 1 = 0 := by
  rw [q0Pair_def]
  rfl

private lemma qEq_zero_one {t : ℝ} :
    qEq t 0 1 = -√3 * t * rEq t / (1 + t) := by
  rw [qEq_def, triConfig_def]
  rfl

/-- Along the exact `(2+1)` equilateral branch, the `y`-coordinate of primary body `0` is
strictly negative for every `t > 0`. -/
lemma erratum1_eq_y_neg {t : ℝ} (ht : 0 < t) : qEq t 0 1 < 0 := by
  rw [qEq_zero_one]
  have hr : 0 < rEq t := rEq_pos (by linarith)
  have hsq : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : 0 < √3 * t * rEq t := mul_pos (mul_pos hsq ht) hr
  have hden : 0 < 1 + t := by linarith
  rw [show -√3 * t * rEq t / (1 + t) = -((√3 * t * rEq t) / (1 + t)) by ring]
  exact neg_neg_of_pos (div_pos hnum hden)

/-- Counterexample for relative box $B_\delta$: because `q0Pair 0 1 = 0`, no relative box
`relBoxNeighborhood δ q0Pair q0L4` contains `(qEq t, qNextEq t)` for any `δ : ℝ` and `t > 0`. -/
theorem erratum1_relBoxNeighborhood_eq_fails (δ : ℝ) {t : ℝ} (ht : 0 < t) :
    (qEq t, qNextEq t) ∉ relBoxNeighborhood δ q0Pair q0L4 := by
  intro hmem
  rw [mem_relBoxNeighborhood_iff] at hmem
  have hy := (hmem.1 0).2
  rw [q0Pair_zero_one_eq_zero, abs_zero, mul_zero, sub_zero] at hy
  have hy0 : qEq t 0 1 = 0 := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
  exact (erratum1_eq_y_neg ht).ne hy0

/-- For every rotational-slice analytic continuation branch `(q, qNext)` of `(m2Eq, q0Pair, q0L4)`
and every `δ : ℝ`, `(q mNext, qNext mNext)` lies outside `relBoxNeighborhood δ q0Pair q0L4` for
all sufficiently small `mNext > 0`. -/
theorem erratum1_relBoxNeighborhood_fails {q : ℝ → PlanarConfig 2} {qNext : ℝ → PlanarVec}
    (hq_an : AnalyticAt ℝ q 0) (hqNext_an : AnalyticAt ℝ qNext 0)
    (hq0 : q 0 = q0Pair) (hqNext0 : qNext 0 = q0L4)
    (hslice : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      q mNext - q0Pair ∈ rotSliceSubmodule m2Eq q0Pair)
    (hbal : ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq mNext)
        (appendConfig (q mNext) (qNext mNext))) (δ : ℝ) :
    ∀ᶠ mNext in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (q mNext, qNext mNext) ∉ relBoxNeighborhood δ q0Pair q0L4 := by
  have heq := witness1_equilateral_branch.2.2.2.2.2 hq_an hqNext_an hq0 hqNext0 hslice hbal
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with mNext hm hpos
  rw [hm.1, hm.2]
  exact erratum1_relBoxNeighborhood_eq_fails δ hpos

/-- Contrast: the repaired absolute box `absBoxNeighborhood δ q0Pair q0L4` does contain the
equilateral branch near `mNext = 0` for every `δ > 0`. -/
theorem erratum1_absBoxNeighborhood_holds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ mNext in nhds (0 : ℝ), (qEq mNext, qNextEq mNext) ∈ absBoxNeighborhood δ q0Pair q0L4 :=
  alg1_mem_absBoxNeighborhood_eventually witness1_equilateral_branch.1.continuousAt
    witness1_equilateral_branch.2.1.continuousAt witness1_equilateral_branch.2.2.1
    witness1_equilateral_branch.2.2.2.1 hδ

end Erratum1

/-! ### Erratum 2: summation range in the radial RMS error `\Delta R_m` -/

section Erratum2

/-- For every `1 ≤ n`, the primary-only index set $1 \le i < j \le n$ has strictly fewer than
$\mathcal{N} = n(n+1)/2$ pairs. -/
theorem erratum2_card_ne_n_succ {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card ≠ n * (n + 1) / 2 := by
  rw [card_filter_lt_eq]
  have hmul : n * (n + 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (n - 1), by rw [hr]; ring⟩
    · have hm1 : n - 1 = 2 * r := by omega
      exact ⟨n * r, by rw [hm1]; ring⟩
  rcases heven with ⟨a, ha⟩
  rw [hmul, ha]
  omega

private lemma append_q0Pair_zero_at_0 : appendConfig q0Pair 0 0 = !₂[-1, 0] := by
  change appendConfig q0Pair 0 (Fin.castSucc 0) = !₂[-1, 0]
  rw [appendConfig_castSucc, q0Pair_0]

private lemma append_q0Pair_zero_at_1 : appendConfig q0Pair 0 1 = !₂[1, 0] := by
  change appendConfig q0Pair 0 (Fin.castSucc 1) = !₂[1, 0]
  rw [appendConfig_castSucc, q0Pair_1]

private lemma append_q0Pair_zero_at_2 : appendConfig q0Pair 0 2 = 0 := by
  change appendConfig q0Pair 0 (Fin.last 2) = 0
  exact appendConfig_last q0Pair 0

private lemma q0Pair_sub_zero_norm (j : Fin 2) : ‖q0Pair j - 0‖ = 1 := by
  revert j
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [sub_zero, q0Pair_0, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]
    norm_num
  · rw [sub_zero, q0Pair_1, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]
    norm_num

private lemma append_q0Pair_zero_potential (t : ℝ) :
    Dynamics.newtonianPotential (appendMass m2Eq t) (appendConfig q0Pair 0) = 1 / 8 + t := by
  rw [newtonianPotential_append, appendPotential_def, q0Pair_newtonianPotential, Fin.sum_univ_two]
  have h0 : ‖(0 : PlanarVec) - q0Pair 0‖ = 1 := by
    rw [norm_sub_rev]; exact q0Pair_sub_zero_norm 0
  have h1 : ‖(0 : PlanarVec) - q0Pair 1‖ = 1 := by
    rw [norm_sub_rev]; exact q0Pair_sub_zero_norm 1
  rw [h0, h1, m2Eq_def]
  ring

/-- The Euler collinear configuration `[(-1, 0), (1, 0), (0, 0)]` is an exact normalized central
configuration for masses `(1/2, 1/2, t)` for every `t > 0`. -/
theorem eulerCollinear3_isNormalizedBalancedConfig {t : ℝ} (ht : 0 < t) :
    IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t) (appendConfig q0Pair 0) := by
  have hS : (diagMat2 (1 : ℝ) 1).PosDef :=
    (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
  have hcf : Dynamics.IsCollisionFree (appendConfig q0Pair 0) :=
    isCollisionFree_appendConfig_iff.mpr ⟨q0Pair_isCollisionFree, q0Pair_sep_zero⟩
  have hU : 0 < Dynamics.newtonianPotential (appendMass m2Eq t) (appendConfig q0Pair 0) := by
    rw [append_q0Pair_zero_potential]; linarith
  have hrel : ∀ k : Fin 3, relEqVec (diagMat2 1 1) (appendMass m2Eq t)
      (appendConfig q0Pair 0) k = 0 := fun k ↦ by
    cases k using Fin.lastCases with
    | last =>
        rw [relEqVec_append_last, extLast_def, map_zero, smul_zero, add_zero]
        simpa [restrictedGrad_def] using q0Pair_origin_restrictedGrad 1
    | cast i =>
        rw [relEqVec_append_castSucc, extPrimary_def, ← newtonianPotential_append,
          append_q0Pair_zero_potential]
        have h01 : ‖q0Pair 1 - q0Pair 0‖ = 2 := by
          rw [q0Pair_0, q0Pair_1]; exact planarVec_sub_norm (by norm_num) (by norm_num)
        have h10 : ‖q0Pair 0 - q0Pair 1‖ = 2 := by rw [norm_sub_rev, h01]
        have hsep0 : ‖(0 : PlanarVec) - q0Pair 0‖ = 1 := by
          rw [norm_sub_rev]; exact q0Pair_sub_zero_norm 0
        have hsep1 : ‖(0 : PlanarVec) - q0Pair 1‖ = 1 := by
          rw [norm_sub_rev]; exact q0Pair_sub_zero_norm 1
        dsimp only
        revert i
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
          refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_zero,
              PiLp.zero_apply]
            rw [he0, Finset.sum_singleton, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsep0,
              h01, m2Eq_def, q0Pair_0, q0Pair_1]
            norm_num; ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_one,
              PiLp.zero_apply]
            rw [he0, Finset.sum_singleton, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
              q0Pair_0, q0Pair_1]
            norm_num
        · have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
          refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_zero,
              PiLp.zero_apply]
            rw [he1, Finset.sum_singleton, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsep1,
              h10, m2Eq_def, q0Pair_0, q0Pair_1]
            norm_num
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMat2_toEuclideanLin_one,
              PiLp.zero_apply]
            rw [he1, Finset.sum_singleton, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
              q0Pair_0, q0Pair_1]
            norm_num
  exact isNormalizedBalancedConfig_append_of_relEq_eq_zero hS m2Eq t hcf hU hrel

private lemma filter_lt_fin2 :
    Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide

private lemma filter_lt_fin3 :
    Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} := by decide

/-- Counterexample for primary-only radial RMS $\Delta R_m$ on equal-mass normalized 3-body CCs:
between the normalized collinear Euler CC `appendConfig q0Pair 0` and the normalized Lagrange CC
`appendConfig (qEq (1/2)) (qNextEq (1/2))` (both with masses `(1/2, 1/2, 1/2)`),
`rmsRadialErrorWrong` is strictly positive yet strictly smaller than `rmsRadialError`. -/
theorem erratum2_positive_mass_cc_underestimate :
    let m' := appendMass m2Eq (1 / 2 : ℝ)
    let Q₁ := appendConfig q0Pair 0
    let Q₂ := appendConfig (qEq (1 / 2)) (qNextEq (1 / 2))
    IsNormalizedBalancedConfig (diagMat2 1 1) m' Q₁ ∧
    IsNormalizedBalancedConfig (diagMat2 1 1) m' Q₂ ∧
    0 < rmsRadialErrorWrong Q₁ Q₂ ∧
    rmsRadialErrorWrong Q₁ Q₂ < rmsRadialError Q₁ Q₂ := by
  intro m' Q₁ Q₂
  have hcc1 : IsNormalizedBalancedConfig (diagMat2 1 1) m' Q₁ :=
    eulerCollinear3_isNormalizedBalancedConfig (by norm_num)
  have hcc2 : IsNormalizedBalancedConfig (diagMat2 1 1) m' Q₂ :=
    (witness1_equilateral_branch.2.2.2.2.1 (1 / 2) (by norm_num)).2
  have hd_col01 : ‖Q₁ 0 - Q₁ 1‖ = 2 := by
    change ‖appendConfig q0Pair 0 0 - appendConfig q0Pair 0 1‖ = 2
    rw [append_q0Pair_zero_at_0, append_q0Pair_zero_at_1]
    exact planarVec_sub_norm (by norm_num) (by norm_num)
  have hd_col02 : ‖Q₁ 0 - Q₁ 2‖ = 1 := by
    change ‖appendConfig q0Pair 0 0 - appendConfig q0Pair 0 2‖ = 1
    rw [append_q0Pair_zero_at_0, append_q0Pair_zero_at_2, sub_zero]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
  have hd_col12 : ‖Q₁ 1 - Q₁ 2‖ = 1 := by
    change ‖appendConfig q0Pair 0 1 - appendConfig q0Pair 0 2‖ = 1
    rw [append_q0Pair_zero_at_1, append_q0Pair_zero_at_2, sub_zero]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
  have hr_half : 2 * rEq (1 / 2) = √2 := by
    rw [rEq_def]
    have hval : (1 + (1 / 2 : ℝ)) / (1 + 4 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hval, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2pos.ne']; linarith [h2]
  have hd_eq01 : ‖Q₂ 0 - Q₂ 1‖ = √2 := by
    simpa only [Q₂, qEq_def, qNextEq_def, hr_half] using
      tri_append_dist (rEq_pos (by norm_num : (-1 / 4 : ℝ) < 1 / 2)) (by norm_num) 0 1 (by decide)
  have hd_eq02 : ‖Q₂ 0 - Q₂ 2‖ = √2 := by
    simpa only [Q₂, qEq_def, qNextEq_def, hr_half] using
      tri_append_dist (rEq_pos (by norm_num : (-1 / 4 : ℝ) < 1 / 2)) (by norm_num) 0 2 (by decide)
  have hd_eq12 : ‖Q₂ 1 - Q₂ 2‖ = √2 := by
    simpa only [Q₂, qEq_def, qNextEq_def, hr_half] using
      tri_append_dist (rEq_pos (by norm_num : (-1 / 4 : ℝ) < 1 / 2)) (by norm_num) 1 2 (by decide)
  have hw : rmsRadialErrorWrong Q₁ Q₂ = Real.sqrt ((1 / 3 : ℝ) * (2 - √2) ^ 2) := by
    rw [rmsRadialErrorWrong_def, filter_lt_fin2, Finset.sum_singleton]
    change Real.sqrt ((((2 * (2 + 1) / 2 : ℕ) : ℝ)⁻¹) *
      (‖Q₁ 0 - Q₁ 1‖ - ‖Q₂ 0 - Q₂ 1‖) ^ 2) = _
    rw [hd_col01, hd_eq01]
    norm_num
  have ht : rmsRadialError Q₁ Q₂ =
      Real.sqrt ((1 / 3 : ℝ) * ((2 - √2) ^ 2 + 2 * (1 - √2) ^ 2)) := by
    rw [rmsRadialError_def, filter_lt_fin3]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hd_col01, hd_col02, hd_col12, hd_eq01, hd_eq02, hd_eq12]
    norm_num; ring_nf
  have h2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_gt1 : 1 < √2 := by nlinarith [h2_sq, Real.sqrt_nonneg 2]
  have h2_lt2 : √2 < 2 := by nlinarith [h2_sq, Real.sqrt_nonneg 2]
  have hpos_wrong : 0 < rmsRadialErrorWrong Q₁ Q₂ := by
    rw [hw]; exact Real.sqrt_pos.mpr (by positivity)
  have hlt : rmsRadialErrorWrong Q₁ Q₂ < rmsRadialError Q₁ Q₂ := by
    rw [hw, ht, Real.sqrt_lt_sqrt_iff (by positivity)]
    have hdiff : (0 : ℝ) < (1 - √2) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith
  exact ⟨hcc1, hcc2, hpos_wrong, hlt⟩

/-- Between distinct restricted-branch configurations sharing the same primary `q0Pair`
(`appendConfig q0Pair 0` vs `appendConfig q0Pair q0L4`), `rmsRadialErrorWrong` vanishes while
`rmsRadialError` is strictly positive. -/
theorem erratum2_zero_wrong_positive_true :
    rmsRadialErrorWrong (appendConfig q0Pair 0) (appendConfig q0Pair q0L4) = 0 ∧
    0 < rmsRadialError (appendConfig q0Pair 0) (appendConfig q0Pair q0L4) := by
  refine ⟨?_, ?_⟩
  · rw [rmsRadialErrorWrong_def, filter_lt_fin2, Finset.sum_singleton]
    simp only [appendConfig_castSucc, sub_self, zero_pow two_ne_zero, mul_zero, Real.sqrt_zero]
  · rw [rmsRadialError_def, Real.sqrt_pos]
    refine mul_pos (by norm_num) ?_
    rw [filter_lt_fin3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    have h02_left : ‖appendConfig q0Pair 0 0 - appendConfig q0Pair 0 2‖ = 1 := by
      rw [append_q0Pair_zero_at_0, append_q0Pair_zero_at_2, sub_zero]
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, planarVec_norm_sq]; norm_num
    have h02_right : ‖appendConfig q0Pair q0L4 0 - appendConfig q0Pair q0L4 2‖ = 2 := by
      change ‖appendConfig q0Pair q0L4 (Fin.castSucc 0) - appendConfig q0Pair q0L4 (Fin.last 2)‖ = 2
      rw [appendConfig_castSucc, appendConfig_last]; exact q0Pair_sub_q0L4_norm 0
    have hterm02 : 0 < (‖appendConfig q0Pair 0 0 - appendConfig q0Pair 0 2‖ -
        ‖appendConfig q0Pair q0L4 0 - appendConfig q0Pair q0L4 2‖) ^ 2 := by
      rw [h02_left, h02_right]; norm_num
    linarith [sq_nonneg (‖appendConfig q0Pair 0 0 - appendConfig q0Pair 0 1‖ -
        ‖appendConfig q0Pair q0L4 0 - appendConfig q0Pair q0L4 1‖),
      sq_nonneg (‖appendConfig q0Pair 0 1 - appendConfig q0Pair 0 2‖ -
        ‖appendConfig q0Pair q0L4 1 - appendConfig q0Pair q0L4 2‖)]

end Erratum2

/-! ### Erratum 3: symmetry inheritance requires invariance of `q_{0,n+1}` -/

section Erratum3

private lemma q0Pair_reflectXConfig : reflectXConfig q0Pair = q0Pair := by
  ext i c
  fin_cases i <;> fin_cases c <;> simp [reflectXConfig_apply, q0Pair_def]

private lemma q0Pair_rotPiConfig :
    rotPiConfig q0Pair = permuteConfig (Equiv.swap (0 : Fin 2) 1) q0Pair := by
  ext i c
  fin_cases i <;> fin_cases c <;>
    simp [rotPiConfig_apply, permuteConfig_apply, q0Pair_def]

private lemma eq_zero_sum_y_of_reflectXConfig_permute {m : ℕ} {Q : PlanarConfig m}
    (σ : Equiv.Perm (Fin m)) (h : reflectXConfig Q = permuteConfig σ Q) :
    ∑ k : Fin m, Q k 1 = 0 := by
  have hsum : ∑ k : Fin m, reflectXConfig Q k 1 = ∑ k : Fin m, permuteConfig σ Q k 1 := by
    rw [h]
  have hL : ∑ k : Fin m, reflectXConfig Q k 1 = -(∑ k : Fin m, Q k 1) := by
    simp only [reflectXConfig_apply, reflectXVec_apply_one, Finset.sum_neg_distrib]
  have hR : ∑ k : Fin m, permuteConfig σ Q k 1 = ∑ k : Fin m, Q k 1 := by
    simp only [permuteConfig_apply]
    exact Equiv.sum_comp σ (fun k ↦ Q k 1)
  rw [hL, hR] at hsum
  linarith

private lemma eq_zero_sum_y_of_rotPiConfig_permute {m : ℕ} {Q : PlanarConfig m}
    (σ : Equiv.Perm (Fin m)) (h : rotPiConfig Q = permuteConfig σ Q) :
    ∑ k : Fin m, Q k 1 = 0 := by
  have hsum : ∑ k : Fin m, rotPiConfig Q k 1 = ∑ k : Fin m, permuteConfig σ Q k 1 := by
    rw [h]
  have hL : ∑ k : Fin m, rotPiConfig Q k 1 = -(∑ k : Fin m, Q k 1) := by
    simp only [rotPiConfig_apply, PiLp.neg_apply, Finset.sum_neg_distrib]
  have hR : ∑ k : Fin m, permuteConfig σ Q k 1 = ∑ k : Fin m, Q k 1 := by
    simp only [permuteConfig_apply]
    exact Equiv.sum_comp σ (fun k ↦ Q k 1)
  rw [hL, hR] at hsum
  linarith

private lemma sum_y_pos_eventually_of_pair {q : ℝ → PlanarConfig 2} {qNext : ℝ → PlanarVec}
    (hq_cont : ContinuousAt q 0) (hqN_cont : ContinuousAt qNext 0)
    (hq0 : q 0 = q0Pair) {q₀Next : PlanarVec} (hqN0 : qNext 0 = q₀Next) (hy : 0 < q₀Next 1) :
    ∀ᶠ mNext in nhds (0 : ℝ), ∀ σ : Equiv.Perm (Fin 3),
      reflectXConfig (appendConfig (q mNext) (qNext mNext)) ≠
        permuteConfig σ (appendConfig (q mNext) (qNext mNext)) ∧
      rotPiConfig (appendConfig (q mNext) (qNext mNext)) ≠
        permuteConfig σ (appendConfig (q mNext) (qNext mNext)) := by
  have hsum_cont : ContinuousAt
      (fun mNext ↦ ∑ k : Fin 3, appendConfig (q mNext) (qNext mNext) k 1) 0 := by
    have heq : (fun mNext ↦ ∑ k : Fin 3, appendConfig (q mNext) (qNext mNext) k 1) =
        fun mNext ↦ q mNext 0 1 + q mNext 1 1 + qNext mNext 1 := by
      funext mNext
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue]
      rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl,
        show (1 : Fin 3) = Fin.castSucc 1 from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl,
        appendConfig_castSucc, appendConfig_castSucc, appendConfig_last]
    rw [heq]
    have h0 : ContinuousAt (fun mNext ↦ q mNext 0 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.comp
        ((continuous_apply (0 : Fin 2)).continuousAt.comp hq_cont)
    have h1 : ContinuousAt (fun mNext ↦ q mNext 1 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.comp
        ((continuous_apply (1 : Fin 2)).continuousAt.comp hq_cont)
    have h2 : ContinuousAt (fun mNext ↦ qNext mNext 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.comp hqN_cont
    exact (h0.add h1).add h2
  have hsum0 : (∑ k : Fin 3, appendConfig (q 0) (qNext 0) k 1) = q₀Next 1 := by
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue]
    rw [show (0 : Fin 3) = Fin.castSucc 0 from rfl,
      show (1 : Fin 3) = Fin.castSucc 1 from rfl,
      show (2 : Fin 3) = Fin.last 2 from rfl,
      appendConfig_castSucc, appendConfig_castSucc, appendConfig_last,
      hq0, hqN0, q0Pair_0, q0Pair_1]
    norm_num
  have hpos := hsum_cont.eventually (isOpen_Ioi.mem_nhds (by simpa [hsum0] using hy))
  filter_upwards [hpos] with mNext hm σ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hm.ne' (eq_zero_sum_y_of_reflectXConfig_permute σ h)
  · exact hm.ne' (eq_zero_sum_y_of_rotPiConfig_permute σ h)

/-- Counterexample (isotropic central configurations): `q0Pair` is both $x$-axis symmetric and
origin-symmetric, yet the analytic continuation branch from `witness1_primary_nondegenerate` and
`witness1_restricted_nondegenerate` (`q0L4 = (0, √3)`) satisfies neither symmetry modulo any
permutation $\sigma \in S_3$ near `mNext = 0`. -/
theorem erratum3_central_symmetry_broken :
    reflectXConfig q0Pair = q0Pair ∧
    rotPiConfig q0Pair = permuteConfig (Equiv.swap (0 : Fin 2) 1) q0Pair ∧
    ∃ (q : ℝ → PlanarConfig 2) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q0Pair ∧ qNext 0 = q0L4 ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ), ∀ σ : Equiv.Perm (Fin 3),
        reflectXConfig (appendConfig (q mNext) (qNext mNext)) ≠
          permuteConfig σ (appendConfig (q mNext) (qNext mNext)) ∧
        rotPiConfig (appendConfig (q mNext) (qNext mNext)) ≠
          permuteConfig σ (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal⟩ := prop4_analyticContinuation zero_lt_one
    zero_lt_one m2Eq_pos witness1_primary_nondegenerate witness1_restricted_nondegenerate
  have hL4y : 0 < q0L4 1 := by
    rw [q0L4_def]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact ⟨q0Pair_reflectXConfig, q0Pair_rotPiConfig, q, qNext, hqa, hqNa, hq0, hqN0, hbal,
    sum_y_pos_eventually_of_pair hqa.continuousAt hqNa.continuousAt hq0 hqN0 hL4y⟩

/-- Explicit equilateral-branch version of `erratum3_central_symmetry_broken` on `(qEq, qNextEq)`.
-/
theorem erratum3_eq_branch_symmetry_broken :
    ∀ᶠ mNext in nhds (0 : ℝ), ∀ σ : Equiv.Perm (Fin 3),
      reflectXConfig (appendConfig (qEq mNext) (qNextEq mNext)) ≠
        permuteConfig σ (appendConfig (qEq mNext) (qNextEq mNext)) ∧
      rotPiConfig (appendConfig (qEq mNext) (qNextEq mNext)) ≠
        permuteConfig σ (appendConfig (qEq mNext) (qNextEq mNext)) := by
  have hL4y : 0 < q0L4 1 := by
    rw [q0L4_def]
    exact Real.sqrt_pos.mpr (by norm_num)
  exact sum_y_pos_eventually_of_pair witness1_equilateral_branch.1.continuousAt
    witness1_equilateral_branch.2.1.continuousAt witness1_equilateral_branch.2.2.1
    witness1_equilateral_branch.2.2.2.1 hL4y

/-- Counterexample (anisotropic balanced configurations `diag(1, 3/10)`): `q0Pair` is both
$x$-axis symmetric and origin-symmetric, yet the analytic continuation branch from
`witness2_primary_nondegenerate` and `witness2_anisoL4_restricted_nondegenerate` fails both
symmetries modulo every permutation $\sigma \in S_3$ near `mNext = 0`. -/
theorem erratum3_aniso_symmetry_broken :
    reflectXConfig q0Pair = q0Pair ∧
    rotPiConfig q0Pair = permuteConfig (Equiv.swap (0 : Fin 2) 1) q0Pair ∧
    ∃ (q : ℝ → PlanarConfig 2) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q0Pair ∧ qNext 0 = q0AnisoL4 ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 1 (3 / 10)) (appendMass m2Eq mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ mNext in nhds (0 : ℝ), ∀ σ : Equiv.Perm (Fin 3),
        reflectXConfig (appendConfig (q mNext) (qNext mNext)) ≠
          permuteConfig σ (appendConfig (q mNext) (qNext mNext)) ∧
        rotPiConfig (appendConfig (q mNext) (qNext mNext)) ≠
          permuteConfig σ (appendConfig (q mNext) (qNext mNext))) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal⟩ := prop4_analyticContinuation zero_lt_one
    (by norm_num) m2Eq_pos witness2_primary_nondegenerate
    witness2_anisoL4_restricted_nondegenerate
  have hAy : 0 < q0AnisoL4 1 := by
    rw [q0AnisoL4_def]
    have h1 : (1 : ℝ) < (80 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
      simpa using Real.rpow_lt_rpow zero_le_one (by norm_num : (1 : ℝ) < 80 / 3) (by norm_num)
    exact Real.sqrt_pos.mpr (by nlinarith)
  exact ⟨q0Pair_reflectXConfig, q0Pair_rotPiConfig, q, qNext, hqa, hqNa, hq0, hqN0, hbal,
    sum_y_pos_eventually_of_pair hqa.continuousAt hqNa.continuousAt hq0 hqN0 hAy⟩

end Erratum3

/-! ### Erratum 4: fixed-`\lambda`, degenerate zero-mass scaling, and mass weights -/

section Erratum4

/-- Literal `(n+1)`-body relative equilibrium residual using the $n$-body multiplier
$\lambda = U_{n+1}(m, 0, q, q_{n+1}) = U_n(m, q)$ instead of
$U_{n+1}(m, m_{n+1}, q, q_{n+1})$. -/
noncomputable def fixedLamRelEqVec {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext : ℝ) (q : PlanarConfig n) (qNext : PlanarVec) (k : Fin (n + 1)) : PlanarVec :=
  (∑ j ∈ Finset.univ.erase k,
    (appendMass m mNext j / ‖appendConfig q qNext j - appendConfig q qNext k‖ ^ 3) •
      (appendConfig q qNext j - appendConfig q qNext k)) +
    Dynamics.newtonianPotential m q • S.toEuclideanLin (appendConfig q qNext k)

/-- Counterexample (fixed $\lambda = U_n(m, q)$): the equilateral family with
$r_{\mathrm{fixed}}(t) = \sqrt{1 + t}$ solves `fixedLamRelEqVec = 0` for all $t > 0$ and
converges to `(q0Pair, q0L4)`, yet fails the normalization $I_S = 1$ (and hence is neither a
normalized central configuration nor a zero of `relEqVec`) for every $t > 0$. -/
theorem erratum4_fixed_lam_not_normalized :
    let rFixed : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t)
    let qFixed : ℝ → PlanarConfig 2 := fun t ↦ triConfig (rFixed t) t
    let qNextFixed : ℝ → PlanarVec := fun t ↦ triNext (rFixed t) t
    Tendsto qFixed (nhdsWithin 0 (Set.Ioi 0)) (nhds q0Pair) ∧
    Tendsto qNextFixed (nhdsWithin 0 (Set.Ioi 0)) (nhds q0L4) ∧
    ∀ t : ℝ, 0 < t →
      Dynamics.IsCollisionFree (appendConfig (qFixed t) (qNextFixed t)) ∧
      (∀ k : Fin 3, fixedLamRelEqVec (diagMat2 1 1) m2Eq t (qFixed t) (qNextFixed t) k = 0) ∧
      matInertiaOrigin (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qFixed t) (qNextFixed t)) = 1 + 4 * t ∧
      ¬ IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qFixed t) (qNextFixed t)) ∧
      (∃ k : Fin 3, relEqVec (diagMat2 1 1) (appendMass m2Eq t)
        (appendConfig (qFixed t) (qNextFixed t)) k ≠ 0) := by
  intro rFixed qFixed qNextFixed
  have hr_cont : ContinuousAt rFixed 0 :=
    (Real.continuous_sqrt.continuousAt).comp (continuousAt_const.add continuousAt_id)
  have hr0 : rFixed 0 = 1 := by simp [rFixed]
  have h1t_cont : ContinuousAt (fun t : ℝ ↦ (1 + t)⁻¹) 0 :=
    (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
  have hlin_cont : ∀ (f g : ℝ → ℝ) (a b : ℝ), ContinuousAt f 0 → ContinuousAt g 0 →
      f 0 = a → g 0 = b → Tendsto (fun t ↦ (!₂[f t, g t] : PlanarVec)) (nhds 0) (nhds !₂[a, b]) :=
    fun f g a b hf hg hfa hgb ↦ by
      have heq : (fun t ↦ (!₂[f t, g t] : PlanarVec)) =
          fun t ↦ f t • !₂[1, 0] + g t • !₂[0, 1] := by
        funext t; ext c; fin_cases c <;> simp
      rw [heq, show (!₂[a, b] : PlanarVec) = a • !₂[1, 0] + b • !₂[0, 1] by
        ext c; fin_cases c <;> simp]
      have hf' : Tendsto f (nhds 0) (nhds a) := hfa ▸ hf.tendsto
      have hg' : Tendsto g (nhds 0) (nhds b) := hgb ▸ hg.tendsto
      exact (hf'.smul_const _).add (hg'.smul_const _)
  have hqtend : Tendsto qFixed (nhdsWithin 0 (Set.Ioi 0)) (nhds q0Pair) := by
    have hcont0 : ContinuousAt (fun t ↦ -√3 * t * rFixed t / (1 + t)) 0 := by
      simp_rw [div_eq_mul_inv]
      exact ((continuousAt_const.mul continuousAt_id).mul hr_cont).mul h1t_cont
    have ht0 : Tendsto (fun t ↦ qFixed t 0) (nhds 0) (nhds (q0Pair 0)) := by
      have hsub := hlin_cont (fun t ↦ -rFixed t) (fun t ↦ -√3 * t * rFixed t / (1 + t)) (-1) 0
        hr_cont.neg hcont0 (by simp [hr0]) (by simp)
      have heq : (fun t ↦ qFixed t 0) =
          fun t ↦ (!₂[-rFixed t, -√3 * t * rFixed t / (1 + t)] : PlanarVec) :=
        funext fun t ↦ by simp [qFixed, triConfig_def]
      rw [heq, q0Pair_0]; exact hsub
    have ht1 : Tendsto (fun t ↦ qFixed t 1) (nhds 0) (nhds (q0Pair 1)) := by
      have hsub := hlin_cont rFixed (fun t ↦ -√3 * t * rFixed t / (1 + t)) 1 0
        hr_cont hcont0 hr0 (by simp)
      have heq : (fun t ↦ qFixed t 1) =
          fun t ↦ (!₂[rFixed t, -√3 * t * rFixed t / (1 + t)] : PlanarVec) :=
        funext fun t ↦ by simp [qFixed, triConfig_def]
      rw [heq, q0Pair_1]; exact hsub
    have hpi : Tendsto qFixed (nhds 0) (nhds q0Pair) := tendsto_pi_nhds.mpr fun i ↦ by
      fin_cases i
      · exact ht0
      · exact ht1
    exact hpi.mono_left nhdsWithin_le_nhds
  have hqNtend : Tendsto qNextFixed (nhdsWithin 0 (Set.Ioi 0)) (nhds q0L4) := by
    have hcontN : ContinuousAt (fun t ↦ √3 * rFixed t / (1 + t)) 0 := by
      simp_rw [div_eq_mul_inv]
      exact (continuousAt_const.mul hr_cont).mul h1t_cont
    have hsub := hlin_cont (fun _ ↦ 0) (fun t ↦ √3 * rFixed t / (1 + t)) 0 √3
      continuousAt_const hcontN rfl (by simp [hr0])
    have hN : Tendsto qNextFixed (nhds 0) (nhds q0L4) := by
      simpa only [qNextFixed, triNext_def, q0L4_def] using hsub
    exact hN.mono_left nhdsWithin_le_nhds
  refine ⟨hqtend, hqNtend, fun t ht ↦ ?_⟩
  have h1t : (1 + t : ℝ) ≠ 0 := by linarith
  have hrpos : 0 < rFixed t := Real.sqrt_pos.mpr (by linarith)
  have hcf : Dynamics.IsCollisionFree (appendConfig (qFixed t) (qNextFixed t)) :=
    tri_append_isCollisionFree hrpos h1t
  have hr2 : rFixed t ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hU : Dynamics.newtonianPotential m2Eq (qFixed t) = (1 + t) / (8 * rFixed t ^ 3) := by
    rw [tri_primary_newtonianPotential hrpos h1t]
    calc 1 / (8 * rFixed t) = rFixed t ^ 2 / (8 * rFixed t ^ 3) := by field_simp [hrpos.ne']
      _ = (1 + t) / (8 * rFixed t ^ 3) := by rw [hr2]
  have hfixed : ∀ k : Fin 3,
      fixedLamRelEqVec (diagMat2 1 1) m2Eq t (qFixed t) (qNextFixed t) k = 0 := fun k ↦ by
    rw [fixedLamRelEqVec, hU, tri_append_force_eq hrpos h1t ((1 + t) / (8 * rFixed t ^ 3)) k,
      sub_self, zero_smul]
  have hI : matInertiaOrigin (diagMat2 1 1) (appendMass m2Eq t)
      (appendConfig (qFixed t) (qNextFixed t)) = 1 + 4 * t := by
    rw [tri_append_matInertiaOrigin (rFixed t) t h1t, hr2]
    field_simp [h1t]
  have hnot_bal : ¬ IsNormalizedBalancedConfig (diagMat2 1 1) (appendMass m2Eq t)
      (appendConfig (qFixed t) (qNextFixed t)) := fun hb ↦ by
    have h1 := hb.matInertiaOrigin_eq_one
    linarith
  have hnot_rel : ∃ k : Fin 3, relEqVec (diagMat2 1 1) (appendMass m2Eq t)
      (appendConfig (qFixed t) (qNextFixed t)) k ≠ 0 := by
    by_contra h
    push Not at h
    have hS : (diagMat2 (1 : ℝ) 1).PosDef :=
      (diagMat2_posDef_iff 1 1).mpr ⟨zero_lt_one, zero_lt_one⟩
    have hUpos : 0 < Dynamics.newtonianPotential (appendMass m2Eq t)
        (appendConfig (qFixed t) (qNextFixed t)) :=
      Dynamics.newtonianPotential_pos (appendMass_pos_iff.mpr ⟨m2Eq_pos, ht⟩) (by decide) hcf
    exact hnot_bal (isNormalizedBalancedConfig_append_of_relEq_eq_zero hS m2Eq t hcf hUpos h)
  exact ⟨hcf, hfixed, hI, hnot_bal, hnot_rel⟩

/-- Weighted inertia $I_{n+1}(m, m_{n+1}, q, q_{n+1}) = \sum_{i=1}^n m_i \|q_i\|^2 + m_{n+1}
\|q_{n+1}\|^2$ for $(n+1)$ bodies. -/
noncomputable def weightedInertia {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : ℝ :=
  (∑ i : Fin n, m i * ‖q i‖ ^ 2) + mNext * ‖qNext‖ ^ 2

/-- Scalar variational potential $\mathfrak{f} = U_{n+1} + (\lambda / 2) I_{n+1}$. -/
noncomputable def scriptF {n : ℕ} (m : Fin n → ℝ) (mNext lam : ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : ℝ :=
  appendPotential m mNext q qNext + (lam / 2) * weightedInertia m mNext q qNext

/-- Counterexample (zero-mass degeneracy of the $(n+1)$-th derivative of `scriptF`): at
`m_{n+1} = 0`, `scriptF` is constant in `q_{n+1}`, so its derivative and Hessian vanish
identically even at non-equilibrium restricted positions where `extLast ≠ 0`. -/
theorem erratum4_eq_1_2_degenerate_at_zero :
    let qTest : PlanarVec := !₂[1 / 2, 0]
    let lam : ℝ := Dynamics.newtonianPotential m2Eq q0Pair
    (∀ j : Fin 2, q0Pair j ≠ qTest) ∧
    fderiv ℝ (fun z ↦ scriptF m2Eq 0 lam q0Pair z) qTest = 0 ∧
    fderiv ℝ (fderiv ℝ (fun z ↦ scriptF m2Eq 0 lam q0Pair z)) qTest = 0 ∧
    extLast (diagMat2 1 1) m2Eq (0, (q0Pair, qTest)) ≠ 0 := by
  intro qTest lam
  have hconst : (fun z : PlanarVec ↦ scriptF m2Eq 0 lam q0Pair z) =
      fun _ ↦ Dynamics.newtonianPotential m2Eq q0Pair +
        (lam / 2) * ∑ i : Fin 2, m2Eq i * ‖q0Pair i‖ ^ 2 := by
    funext z
    simp [scriptF, appendPotential_zero_mass, weightedInertia]
  have hsep : ∀ j : Fin 2, q0Pair j ≠ qTest := fun j h ↦ by
    fin_cases j
    · have h0 := congr_arg (· (0 : Fin 2)) h; norm_num [q0Pair_0, qTest] at h0
    · have h0 := congr_arg (· (0 : Fin 2)) h; norm_num [q0Pair_1, qTest] at h0
  have hfd1 : fderiv ℝ (fun z ↦ scriptF m2Eq 0 lam q0Pair z) qTest = 0 := by
    rw [hconst]; exact fderiv_const_apply _
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z ↦ scriptF m2Eq 0 lam q0Pair z)) qTest = 0 := by
    have hfun : fderiv ℝ (fun z ↦ scriptF m2Eq 0 lam q0Pair z) = fun _ ↦ 0 := by
      funext z; rw [hconst]; exact fderiv_const_apply _
    rw [hfun]; exact fderiv_const_apply _
  have hlast_ne : extLast (diagMat2 1 1) m2Eq (0, (q0Pair, qTest)) ≠ 0 := fun h ↦ by
    rw [extLast_zero_mass] at h
    have h0 := congr_arg (· (0 : Fin 2)) h
    have hn0 : ‖q0Pair 0 - qTest‖ = 3 / 2 := by
      rw [q0Pair_0]; exact planarVec_sub_norm (by norm_num) (by norm_num)
    have hn1 : ‖q0Pair 1 - qTest‖ = 1 / 2 := by
      rw [q0Pair_1]; exact planarVec_sub_norm (by norm_num) (by norm_num)
    simp only [restrictedGrad_def, PiLp.add_apply, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul, q0Pair_newtonianPotential, diagMat2_toEuclideanLin_zero, one_mul,
      PiLp.zero_apply] at h0
    have h0' : (m2Eq 0 / ‖q0Pair 0 - qTest‖ ^ 3) * (q0Pair 0 0 - qTest 0) +
        (m2Eq 1 / ‖q0Pair 1 - qTest‖ ^ 3) * (q0Pair 1 0 - qTest 0) + (1 / 8) * qTest 0 = 0 := by
      simpa only [PiLp.sub_apply] using h0
    rw [hn0, hn1, m2Eq_def, q0Pair_0, q0Pair_1] at h0'
    simp only [Matrix.cons_val_zero, qTest] at h0'
    norm_num at h0'
  exact ⟨hsep, hfd1, hfd2, hlast_ne⟩

/-- Exact Euclidean gradient of `q ↦ scriptF m 0 lam q qNext`, carrying explicit `m i` mass
factors in contrast to `extPrimary 1 m (0, (q, qNext))`. -/
noncomputable def gradScriptF {n : ℕ} (m : Fin n → ℝ) (lam : ℝ) (q : PlanarConfig n) :
    PlanarConfig n :=
  fun i ↦ m i • (Dynamics.newtonianGrad m q i + lam • q i)

private lemma weightedInertia_zero_eq {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n)
    (qNext : PlanarVec) :
    weightedInertia m 0 q qNext = matInertiaOrigin (1 : Matrix (Fin 2) (Fin 2) ℝ) m q := by
  simp only [weightedInertia, zero_mul, add_zero, matInertiaOrigin_def, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]

/-- Exact Fréchet derivative identity for `q ↦ scriptF m 0 lam q qNext` at any collision-free
configuration, showing $\nabla_q \mathfrak{f}(0, q) = M f(0, q)$ (at $\lambda = U_n(m, q)$). -/
theorem hasFDerivAt_scriptF_zero {n : ℕ} (m : Fin n → ℝ) (lam : ℝ)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) (qNext : PlanarVec) :
    HasFDerivAt (fun x ↦ scriptF m 0 lam x qNext)
      (Dynamics.massInnerSL m (Dynamics.newtonianGrad m q + lam • q)) q := by
  have heq : (fun x ↦ scriptF m 0 lam x qNext) =
      fun x ↦ Dynamics.newtonianPotential m x +
        lam * ((1 / 2 : ℝ) * matInertiaOrigin (1 : Matrix (Fin 2) (Fin 2) ℝ) m x) := by
    funext x
    rw [scriptF, appendPotential_zero_mass, weightedInertia_zero_eq]
    ring
  rw [heq]
  have h1 := Dynamics.hasFDerivAt_newtonianPotential m hq
  have h2 := (hasFDerivAt_half_matInertiaOrigin Matrix.isSymm_one m q).const_mul lam
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, Dynamics.massInnerSL_apply, smul_eq_mul,
    Dynamics.massInner_def, Pi.add_apply, Pi.smul_apply, matMulConfig_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_add_left, real_inner_smul_left, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Primary gradient discrepancy: differentiating `scriptF m 0 lam x qNext` yields
`gradScriptF m lam q`, which differs from `extPrimary (diagMat2 1 1) m (0, (q, qNext))` by the
mass weights `m i` (and fixed `lam`) at `qPert := 2 • q0Pair`. -/
theorem erratum4_weighted_grad_primary_differs :
    let qPert : PlanarConfig 2 := (2 : ℝ) • q0Pair
    let lam : ℝ := Dynamics.newtonianPotential m2Eq q0Pair
    HasFDerivAt (fun x ↦ scriptF m2Eq 0 lam x q0L4)
      (∑ i : Fin 2, (innerSL ℝ (gradScriptF m2Eq lam qPert i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlanarVec) i)) qPert ∧
    gradScriptF m2Eq lam qPert ≠ extPrimary (diagMat2 1 1) m2Eq (0, (qPert, q0L4)) := by
  intro qPert lam
  have hcf : Dynamics.IsCollisionFree qPert :=
    (Dynamics.isCollisionFree_smul_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr q0Pair_isCollisionFree
  refine ⟨(hasFDerivAt_scriptF_zero m2Eq lam hcf q0L4).congr_fderiv ?_, fun heq ↦ ?_⟩
  · ext v
    simp only [Dynamics.massInnerSL_apply, Dynamics.massInner_def, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.proj_apply, gradScriptF, real_inner_smul_left,
      Pi.add_apply, Pi.smul_apply]
  · have h0 := congr_arg (fun f : PlanarConfig 2 ↦ f 0 0) heq
    have h20 : ‖qPert 1 - qPert 0‖ = 4 := by
      have hsub : qPert 1 - qPert 0 = !₂[4, 0] := by
        ext c; fin_cases c <;> simp [qPert, q0Pair_def]; norm_num
      rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), planarVec_norm_sq]
      norm_num
    have hU : Dynamics.newtonianPotential m2Eq qPert = 1 / 16 := by
      have h10 : ‖qPert 0 - qPert 1‖ = 4 := by rw [norm_sub_rev, h20]
      rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      simp_rw [Fin.sum_univ_two]
      simp [m2Eq_def, h10]; norm_num
    have hgrad0 : Dynamics.newtonianGrad m2Eq qPert 0 = !₂[1 / 32, 0] := by
      have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [Dynamics.newtonianGrad_apply, he0, Finset.sum_singleton, norm_sub_rev, h20]
      ext c; fin_cases c <;> simp [m2Eq_def, qPert, q0Pair_def]; norm_num
    have hl : lam = 1 / 8 := q0Pair_newtonianPotential
    rw [gradScriptF, extPrimary_zero_mass, relEqMap_apply, relEqVec_eq_newtonianGrad_add, hU, hl,
      hgrad0] at h0
    simp [m2Eq_def, qPert, q0Pair_def] at h0
    norm_num at h0

/-- Second-derivative discrepancy at the non-degenerate equal-mass central configuration
`(m2Eq, q0Pair)` (`m_i = 1/2 ≠ 1`): along `constConfig !₂[1, 0]`, `fderiv ℝ (gradScriptF m2Eq
lam) q0Pair` yields `1/16` while `fderiv ℝ (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4)))
q0Pair` yields `1/8`. -/
theorem erratum4_weighted_hessian_primary_differs :
    let lam : ℝ := Dynamics.newtonianPotential m2Eq q0Pair
    let v : PlanarConfig 2 := constConfig !₂[1, 0]
    fderiv ℝ (gradScriptF m2Eq lam) q0Pair v 0 0 = 1 / 16 ∧
    fderiv ℝ (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4))) q0Pair v 0 0 = 1 / 8 ∧
    fderiv ℝ (gradScriptF m2Eq lam) q0Pair ≠
      fderiv ℝ (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4))) q0Pair := by
  intro lam v
  have hgrad_fun : gradScriptF m2Eq lam =
      fun x ↦ fun i ↦ m2Eq i • (Dynamics.newtonianGrad m2Eq x i + lam • x i) := rfl
  have hd_grad : HasFDerivAt (gradScriptF m2Eq lam)
      (ContinuousLinearMap.pi fun i ↦ m2Eq i •
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlanarVec) i).comp
          (newtonianGradFDeriv m2Eq q0Pair)) +
          lam • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlanarVec) i))
      q0Pair := by
    rw [hgrad_fun, hasFDerivAt_pi]
    intro i
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlanarVec) i).hasFDerivAt
      (x := Dynamics.newtonianGrad m2Eq q0Pair) |>.comp q0Pair
      (hasFDerivAt_newtonianGrad m2Eq q0Pair_isCollisionFree))
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ PlanarVec) i).hasFDerivAt
      (x := q0Pair) |>.const_smul lam)
    exact (h1.add h2).const_smul (m2Eq i)
  have hLval : fderiv ℝ (gradScriptF m2Eq lam) q0Pair v 0 0 = 1 / 16 := by
    rw [hd_grad.fderiv]
    simp only [ContinuousLinearMap.pi_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    have hconst : newtonianGradFDeriv m2Eq q0Pair v = 0 := by
      rw [show v = fun _ ↦ !₂[1, 0] from constConfig_def !₂[1, 0]]
      exact newtonianGradFDeriv_const m2Eq q0Pair _
    have hl : lam = 1 / 8 := q0Pair_newtonianPotential
    rw [hconst, hl]
    simp [m2Eq_def, v, constConfig_apply]
    norm_num
  have hd_ext : HasFDerivAt (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4)))
      (relEqMapFDeriv (diagMat2 1 1) m2Eq q0Pair) q0Pair := by
    have heq : (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4))) =
        relEqMap (diagMat2 1 1) m2Eq := by
      funext x; exact extPrimary_zero_mass _ _ _ _
    rw [heq]
    exact hasFDerivAt_relEqMap (diagMat2 1 1) m2Eq q0Pair_isCollisionFree
  have hmgrad : Dynamics.massInner m2Eq (Dynamics.newtonianGrad m2Eq q0Pair) v = 0 := by
    rw [Dynamics.massInner_comm, Dynamics.massInner_def]
    simp_rw [v, constConfig_apply, ← real_inner_smul_right, ← inner_sum,
      Dynamics.sum_smul_newtonianGrad, inner_zero_right]
  have hRval : fderiv ℝ (fun x ↦ extPrimary (diagMat2 1 1) m2Eq (0, (x, q0L4))) q0Pair v 0 0 =
      1 / 8 := by
    rw [hd_ext.fderiv, relEqMapFDeriv_apply, bcHessianLin_constConfig, hmgrad, zero_smul, add_zero,
      q0Pair_newtonianPotential]
    simp [constConfig_apply]
  refine ⟨hLval, hRval, fun heq ↦ ?_⟩
  have h0 := congr_arg (fun f ↦ f v 0 0) heq
  rw [hLval, hRval] at h0
  norm_num at h0

end Erratum4

/-! ### Section 2 implicit domain `2 ≤ n` -/

section Section2OneBody

/-- For `n = 1`, `IsBalancedConfig` holds with negative multiplier `λ = -1` (since `U₁ = 0` and
`I_S = 0`), showing that `2 ≤ n` is necessary for `lam_pos` and `lam_eq_div_matInertia`. -/
theorem n1_isBalancedConfig_neg_one :
    let m₁ : Fin 1 → ℝ := fun _ ↦ 1
    let q₁ : PlanarConfig 1 := fun _ ↦ !₂[1, 0]
    let S := diagMat2 1 1
    (∀ i, 0 < m₁ i) ∧ IsBalancedConfig S m₁ q₁ ∧
    (∀ i, newtonianPartialGrad m₁ q₁ i +
      (m₁ i * (-1 : ℝ)) • S.toEuclideanLin (q₁ i - Dynamics.barycenter m₁ q₁) = 0) ∧
    (-1 : ℝ) ≠ Dynamics.newtonianPotential m₁ q₁ / Dynamics.matInertia S m₁ q₁ := by
  intro m₁ q₁ S
  have hm : ∀ i, 0 < m₁ i := fun _ ↦ zero_lt_one
  have hcf : Dynamics.IsCollisionFree q₁ :=
    Dynamics.isCollisionFree_iff.mpr fun a b hab ↦ absurd (Subsingleton.elim a b) hab
  have hbc : Dynamics.barycenter m₁ q₁ = q₁ 0 := by
    simp [Dynamics.barycenter_def, Dynamics.totalMass_def, m₁]
  have hgrad : ∀ i : Fin 1, newtonianPartialGrad m₁ q₁ i = 0 := fun i ↦ by
    rcases Fin.fin_one_eq_zero i with rfl
    simp [newtonianPartialGrad_eq_sum]
  have heq : ∀ (lam : ℝ) (i : Fin 1), newtonianPartialGrad m₁ q₁ i +
      (m₁ i * lam) • S.toEuclideanLin (q₁ i - Dynamics.barycenter m₁ q₁) = 0 := fun lam i ↦ by
    rcases Fin.fin_one_eq_zero i with rfl
    rw [hgrad 0, hbc, sub_self, map_zero, smul_zero, add_zero]
  have hU : Dynamics.newtonianPotential m₁ q₁ = 0 := by
    rw [Dynamics.newtonianPotential_def, Finset.sum_eq_zero]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact absurd (Subsingleton.elim p.1 p.2) hp.ne
  refine ⟨hm, isBalancedConfig_iff.mpr ⟨hcf, -1, by norm_num, heq (-1)⟩, heq (-1), ?_⟩
  rw [hU, zero_div]
  norm_num

/-- For `n = 1`, `IsBalancedConfig S m₁ q₁` holds while `normalizeConfig S m₁ q₁` is not
normalized (`I_S = 0 ≠ 1`), showing `2 ≤ n` is necessary in
`isNormalizedBalancedConfig_normalizeConfig_iff`. -/
theorem n1_normalizeConfig_not_normalized :
    let m₁ : Fin 1 → ℝ := fun _ ↦ 1
    let q₁ : PlanarConfig 1 := fun _ ↦ !₂[1, 0]
    let S := diagMat2 1 1
    (∀ i, 0 < m₁ i) ∧ IsBalancedConfig S m₁ q₁ ∧
    ¬ IsNormalizedBalancedConfig S m₁ (normalizeConfig S m₁ q₁) := by
  intro m₁ q₁ S
  have h1 := n1_isBalancedConfig_neg_one
  refine ⟨h1.1, h1.2.1, fun hnorm ↦ ?_⟩
  have hbc : Dynamics.barycenter m₁ q₁ = q₁ 0 := by
    simp [Dynamics.barycenter_def, Dynamics.totalMass_def, m₁]
  have hzero : normalizeConfig S m₁ q₁ = 0 := by
    ext i k
    rcases Fin.fin_one_eq_zero i with rfl
    simp [normalizeConfig_def, hbc]
  have hI := hnorm.matInertiaOrigin_eq_one
  rw [hzero, matInertiaOrigin_eq_dynamics, Dynamics.matInertiaOrigin_zero] at hI
  exact zero_ne_one hI

/-- For `n = 1`, `q₁ := ![!₂[1, 0]]` is collision-free with `matInertiaOrigin = 1` and
`relEqVec = 0`, yet `barycenter ≠ 0` so it is not normalized balanced, showing `2 ≤ n` is
necessary in `isNormalizedBalancedConfig_iff_relEqVec`. -/
theorem n1_relEqVec_eq_zero_not_normalized :
    let m₁ : Fin 1 → ℝ := fun _ ↦ 1
    let q₁ : PlanarConfig 1 := fun _ ↦ !₂[1, 0]
    let S := diagMat2 1 1
    (∀ i, 0 < m₁ i) ∧ Dynamics.IsCollisionFree q₁ ∧ matInertiaOrigin S m₁ q₁ = 1 ∧
    (∀ i, relEqVec S m₁ q₁ i = 0) ∧ ¬ IsNormalizedBalancedConfig S m₁ q₁ := by
  intro m₁ q₁ S
  have hm : ∀ i, 0 < m₁ i := fun _ ↦ zero_lt_one
  have hcf : Dynamics.IsCollisionFree q₁ :=
    Dynamics.isCollisionFree_iff.mpr fun a b hab ↦ absurd (Subsingleton.elim a b) hab
  have hI : matInertiaOrigin S m₁ q₁ = 1 := by
    rw [matInertiaOrigin_diagMat2]; simp [m₁, q₁]
  have hU : Dynamics.newtonianPotential m₁ q₁ = 0 := by
    rw [Dynamics.newtonianPotential_def, Finset.sum_eq_zero]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact absurd (Subsingleton.elim p.1 p.2) hp.ne
  have hrel : ∀ i : Fin 1, relEqVec S m₁ q₁ i = 0 := fun i ↦ by
    rcases Fin.fin_one_eq_zero i with rfl
    rw [relEqVec_def, hU, zero_smul, add_zero, Finset.sum_eq_zero]
    intro j hj
    exact absurd (Subsingleton.elim j 0) (Finset.mem_erase.mp hj).1
  refine ⟨hm, hcf, hI, hrel, fun hnorm ↦ ?_⟩
  have hbc : Dynamics.barycenter m₁ q₁ = !₂[1, 0] := by
    simp [Dynamics.barycenter_def, Dynamics.totalMass_def, m₁, q₁]
  have hb0 := hnorm.barycenter_eq_zero
  rw [hbc] at hb0
  have h0 : (!₂[1, 0] : PlanarVec) 0 = (0 : PlanarVec) 0 := congr_arg (fun v : PlanarVec ↦ v 0) hb0
  norm_num at h0

end Section2OneBody

end Papers.arxiv_2207_04413
