module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v1), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2211_07085.BlockConstruction

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Degree Block LDPC Ensemble and Pearson Correlation (`arXiv:2211.07085v1`)

The two-degree block-correlated LDPC ensemble family, closed-form joint, marginal, and conditional
edge-endpoint degree probabilities, closed-form Pearson degree-degree correlation $\rho = \mp q$,
and the concrete 24-stub finite realization for Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree Correlated Low-density Parity-check Codes
Over a Binary Erasure Channel* (`arXiv:2211.07085v1`), formalized under standard Lean axioms.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v1`):
- Example 1, and `\label{eq:cor1111}`:
  `twoDegreeBipartiteEnsemble`, `twoDegreeBlockEnsemble`, `twoDegreeBivariateEnsemble`,
  `condCheckGivenVar_twoDegree_swap`, `condVarGivenCheck_twoDegree_swap`,
  `pearsonCorr_twoDegree_swap`, `pearsonCorr_twoDegree_refl`.
- Figure 1 (`\label{fig:qual}`, `bi-graph.png`): `fig1BlockPartition`, `fig1TannerGraph`,
  `fig1TannerGraph_properties`.
-/

public section
namespace Papers.arxiv_2211_07085
open scoped BigOperators ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.ConfigurationModel

/-! ### 1. Two-Degree Block Ensemble and Conditional Probabilities -/

/-- Node-degree bipartite LDPC ensemble with variable degrees `{2 * d, d}` in ratio `1/3 : 2/3`
(`n = 3 * G * m₀`) and check degrees `{2 * G * d, G * d}` in ratio `1/3 : 2/3` (`m = 3 * m₀`). -/
noncomputable def twoDegreeBipartiteEnsemble (d G m₀ : ℕ)
    (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) : BipartiteLDPCEnsemble where
  varDegs := {2 * d, d}
  checkDegs := {2 * G * d, G * d}
  varDegDist := fun x ↦ if x = 2 * d then 1 / 3 else if x = d then 2 / 3 else 0
  checkDegDist := fun y ↦ if y = 2 * G * d then 1 / 3 else if y = G * d then 2 / 3 else 0
  numVarNodes := 3 * G * m₀
  numCheckNodes := 3 * m₀
  varDegs_pos := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
  checkDegs_pos := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> positivity
  varDegDist_nonneg := fun _ ↦ by split_ifs <;> norm_num
  checkDegDist_nonneg := fun _ ↦ by split_ifs <;> norm_num
  varDegDist_support := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]
  checkDegDist_support := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  sum_varDegDist := by
    have hne : 2 * d ≠ d := by omega
    rw [Finset.sum_pair hne]; simp [hne.symm]; norm_num
  sum_checkDegDist := by
    have hne : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
    rw [Finset.sum_pair hne]; simp [hne.symm]; norm_num
  numVarNodes_pos := Nat.mul_pos (Nat.mul_pos (by decide) hG) hm₀
  numCheckNodes_pos := Nat.mul_pos (by decide) hm₀
  stubBalance := by
    have hneX : 2 * d ≠ d := by omega
    have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
    rw [Finset.sum_pair hneX, Finset.sum_pair hneY]
    simp only [↓reduceIte, ite_eq_right_iff.mpr fun h : d = 2 * d ↦ absurd h.symm hneX,
      ite_eq_right_iff.mpr fun h : G * d = 2 * G * d ↦ absurd h.symm hneY]; push_cast; ring

/-- Average variable degree $\mathbf{E}[X] = 4 d / 3$ of `twoDegreeBipartiteEnsemble`. -/
@[simp, grind =] theorem avgVarDeg_twoDegreeBipartiteEnsemble (d G m₀ : ℕ)
    (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) :
    (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).avgVarDeg = 4 * (d : ℝ) / 3 := by
  have hne : 2 * d ≠ d := by omega
  rw [BipartiteLDPCEnsemble.avgVarDeg_def]
  change ∑ x ∈ ({2 * d, d} : Finset ℕ),
    (x : ℝ) * (if x = 2 * d then 1 / 3 else if x = d then 2 / 3 else 0) = _
  rw [Finset.sum_pair hne]
  simp only [↓reduceIte, ite_eq_right_iff.mpr fun h : d = 2 * d ↦ absurd h.symm hne]
  push_cast; ring
/-- Average check degree $\mathbf{E}[Y] = 4 G d / 3$ of `twoDegreeBipartiteEnsemble`. -/
@[simp, grind =] theorem avgCheckDeg_twoDegreeBipartiteEnsemble (d G m₀ : ℕ)
    (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) :
    (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).avgCheckDeg = 4 * (G : ℝ) * (d : ℝ) / 3 := by
  have hne : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  rw [BipartiteLDPCEnsemble.avgCheckDeg_def]
  change ∑ y ∈ ({2 * G * d, G * d} : Finset ℕ),
    (y : ℝ) * (if y = 2 * G * d then 1 / 3 else if y = G * d then 2 / 3 else 0) = _
  rw [Finset.sum_pair hne]
  simp only [↓reduceIte, ite_eq_right_iff.mpr fun h : G * d = 2 * G * d ↦ absurd h.symm hne]
  push_cast; ring
/-- Normalized load $G$ of `twoDegreeBipartiteEnsemble`. -/
@[simp, grind =] theorem normalizedLoad_twoDegreeBipartiteEnsemble (d G m₀ : ℕ)
    (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) :
    (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).normalizedLoad = (G : ℝ) := by
  rw [BipartiteLDPCEnsemble.normalizedLoad_def]
  change ((3 * G * m₀ : ℕ) : ℝ) / ((3 * m₀ : ℕ) : ℝ) = (G : ℝ)
  push_cast; field_simp [Nat.cast_ne_zero.mpr hm₀.ne']

private lemma varEdgeDegDist_twoDegree (d G m₀ : ℕ) (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) :
    (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).varEdgeDegDist (2 * d) = 1 / 2 ∧
      (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).varEdgeDegDist d = 1 / 2 := by
  have hne : d ≠ 2 * d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_⟩ <;>
    rw [BipartiteLDPCEnsemble.varEdgeDegDist_apply, avgVarDeg_twoDegreeBipartiteEnsemble]
  · change ((2 * d : ℕ) : ℝ) * (if 2 * d = 2 * d then 1 / 3 else if 2 * d = d then 2 / 3 else 0) /
      (4 * (d : ℝ) / 3) = 1 / 2; simp only [↓reduceIte]; push_cast; field_simp [hd_ne]; ring
  · change (d : ℝ) * (if d = 2 * d then 1 / 3 else if d = d then 2 / 3 else 0) /
      (4 * (d : ℝ) / 3) = 1 / 2
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ↓reduceIte]; field_simp [hd_ne]; ring

private lemma checkEdgeDegDist_twoDegree (d G m₀ : ℕ) (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀) :
    (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).checkEdgeDegDist (2 * G * d) = 1 / 2 ∧
      (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).checkEdgeDegDist (G * d) = 1 / 2 := by
  have hne : G * d ≠ 2 * G * d := by linarith [Nat.mul_pos hG hd]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  refine ⟨?_, ?_⟩ <;>
    rw [BipartiteLDPCEnsemble.checkEdgeDegDist_apply, avgCheckDeg_twoDegreeBipartiteEnsemble]
  · change ((2 * G * d : ℕ) : ℝ) *
      (if 2 * G * d = 2 * G * d then 1 / 3 else if 2 * G * d = G * d then 2 / 3 else 0) /
      (4 * (G : ℝ) * (d : ℝ) / 3) = 1 / 2
    simp only [↓reduceIte]; push_cast; field_simp [hd_ne, hG_ne]; ring
  · change ((G * d : ℕ) : ℝ) *
      (if G * d = 2 * G * d then 1 / 3 else if G * d = G * d then 2 / 3 else 0) /
      (4 * (G : ℝ) * (d : ℝ) / 3) = 1 / 2
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ↓reduceIte]
    push_cast; field_simp [hd_ne, hG_ne]; ring

/-- Two-block LDPC ensemble with block `0` = `{2 * d}` / `{2 * G * d}` and block `1` = `{d}` /
`{G * d}`, correlation parameter `q ∈ [0, 1]`, and block permutation `π : Equiv.Perm (Fin 2)`. -/
noncomputable def twoDegreeBlockEnsemble (d G m₀ : ℕ) (hd : 0 < d) (hG : 0 < G) (hm₀ : 0 < m₀)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (π : Equiv.Perm (Fin 2)) : BlockLDPCEnsemble where
  base := twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀
  numBlocks := 2
  corrParam := q
  perm := π
  varBlock := fun i ↦ if i = 0 then {2 * d} else {d}
  checkBlock := fun j ↦ if j = 0 then {2 * G * d} else {G * d}
  numBlocks_pos := by decide
  corrParam_nonneg := hq0
  corrParam_le_one := hq1
  pairwiseDisjoint_varBlock := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun] <;> omega
  pairwiseDisjoint_checkBlock := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun] <;> omega
  biUnion_varBlock := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
    change (x ∈ ({2 * d} : Finset ℕ) ∨ x ∈ ({d} : Finset ℕ)) ↔ x ∈ ({2 * d, d} : Finset ℕ); simp
  biUnion_checkBlock := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
    change (y ∈ ({2 * G * d} : Finset ℕ) ∨ y ∈ ({G * d} : Finset ℕ)) ↔
      y ∈ ({2 * G * d, G * d} : Finset ℕ); simp
  sum_varBlock := fun i ↦ by
    obtain ⟨h1, h2⟩ := varEdgeDegDist_twoDegree d G m₀ hd hG hm₀
    fin_cases i
    · change ∑ x ∈ ({2 * d} : Finset ℕ), _ = 1 / (2 : ℝ); rw [Finset.sum_singleton, h1]
    · change ∑ x ∈ ({d} : Finset ℕ), _ = 1 / (2 : ℝ); rw [Finset.sum_singleton, h2]
  sum_checkBlock := fun j ↦ by
    obtain ⟨h1, h2⟩ := checkEdgeDegDist_twoDegree d G m₀ hd hG hm₀
    fin_cases j
    · change ∑ y ∈ ({2 * G * d} : Finset ℕ), _ = 1 / (2 : ℝ); rw [Finset.sum_singleton, h1]
    · change ∑ y ∈ ({G * d} : Finset ℕ), _ = 1 / (2 : ℝ); rw [Finset.sum_singleton, h2]

/-- Blocklength-independent bivariate edge ensemble induced by `twoDegreeBlockEnsemble`. -/
noncomputable def twoDegreeBivariateEnsemble (d G : ℕ) (hd : 0 < d) (hG : 0 < G)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (π : Equiv.Perm (Fin 2)) : BivariateEdgeEnsemble :=
  (twoDegreeBlockEnsemble d G 1 hd hG zero_lt_one q hq0 hq1 π).toBivariateEdgeEnsemble
/-- Definitional unfolding of `twoDegreeBivariateEnsemble`. -/
lemma twoDegreeBivariateEnsemble_def (d G : ℕ) (hd : 0 < d) (hG : 0 < G)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (π : Equiv.Perm (Fin 2)) :
    twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 π =
      (twoDegreeBlockEnsemble d G 1 hd hG zero_lt_one q hq0 hq1 π).toBivariateEdgeEnsemble := by
  rfl

/-! ### 2. Closed-Form Marginals, Conditionals, and Pearson Correlation -/

private lemma support_toPMF_finite (B : BivariateEdgeEnsemble) : B.toPMF.support.Finite := by
  refine (B.varDegs ×ˢ B.checkDegs).finite_toSet.subset fun p hp ↦ ?_
  rw [PMF.mem_support_iff, B.toPMF_apply] at hp; by_contra hnot
  rw [Finset.mem_coe, Finset.mem_product, not_and_or] at hnot
  simp [B.jointProb_support p.1 p.2 hnot] at hp

private lemma integrable_edgeMeasure (B : BivariateEdgeEnsemble) (f : ℕ × ℕ → ℝ) :
    Integrable f B.edgeMeasure := by
  rw [B.edgeMeasure_def, ← B.toPMF.restrict_toMeasure_support]
  exact IntegrableOn.of_finite (support_toPMF_finite B)

private lemma memLp_edgeMeasure (B : BivariateEdgeEnsemble) (f : ℕ × ℕ → ℝ) :
    MemLp f 2 B.edgeMeasure :=
  (memLp_two_iff_integrable_sq AEStronglyMeasurable.of_discrete).mpr
    (integrable_edgeMeasure B fun p ↦ f p ^ 2)

private lemma integral_edgeMeasure (B : BivariateEdgeEnsemble) (f : ℕ × ℕ → ℝ) :
    ∫ p, f p ∂B.edgeMeasure =
      ∑ x ∈ B.varDegs, ∑ y ∈ B.checkDegs, B.jointProb x y * f (x, y) := by
  have hf : Integrable f B.toPMF.toMeasure := B.edgeMeasure_def ▸ integrable_edgeMeasure B f
  rw [B.edgeMeasure_def, B.toPMF.integral_eq_tsum f hf,
    tsum_eq_sum (s := B.varDegs ×ˢ B.checkDegs)]
  · rw [Finset.sum_product]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [B.toPMF_apply, ENNReal.toReal_ofReal (B.jointProb_nonneg x y), smul_eq_mul]
  · intro p hp; rw [Finset.mem_product, not_and_or] at hp
    simp [B.toPMF_apply, B.jointProb_support p.1 p.2 hp]

/-- Real-valued random variable $X_e(x, y) = x$ returning the variable-endpoint degree. -/
def varEndDegRV : ℕ × ℕ → ℝ := fun p ↦ (p.1 : ℝ)
/-- Evaluation of `varEndDegRV` at `(x, y)`. -/
@[simp, grind =] theorem varEndDegRV_apply (p : ℕ × ℕ) : varEndDegRV p = (p.1 : ℝ) := by rfl
/-- Real-valued random variable $Y_e(x, y) = y$ returning the check-endpoint degree. -/
def checkEndDegRV : ℕ × ℕ → ℝ := fun p ↦ (p.2 : ℝ)
/-- Evaluation of `checkEndDegRV` at `(x, y)`. -/
@[simp, grind =] theorem checkEndDegRV_apply (p : ℕ × ℕ) : checkEndDegRV p = (p.2 : ℝ) := by rfl

section TwoDegreeAPI
variable (d G : ℕ) (hd : 0 < d) (hG : 0 < G) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
local notation "B₂" => twoDegreeBivariateEnsemble d G hd hG q hq0 hq1
local notation "E₀" => twoDegreeBipartiteEnsemble d G 1 hd hG zero_lt_one

/-- Variable-degree support `{2 * d, d}` of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem varDegs_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).varDegs = {2 * d, d} := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.varDegs_toBivariateEdgeEnsemble]; rfl
/-- Check-degree support `{2 * G * d, G * d}` of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem checkDegs_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).checkDegs = {2 * G * d, G * d} := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.checkDegs_toBivariateEdgeEnsemble]; rfl
/-- Scale invariance of `(twoDegreeBlockEnsemble d G m₀ ...).toBivariateEdgeEnsemble`. -/
@[simp, grind =] theorem toBivariateEdgeEnsemble_twoDegreeBlockEnsemble (m₀ : ℕ) (hm₀ : 0 < m₀)
    (π : Equiv.Perm (Fin 2)) :
    (twoDegreeBlockEnsemble d G m₀ hd hG hm₀ q hq0 hq1 π).toBivariateEdgeEnsemble = B₂ π := by
  refine BivariateEdgeEnsemble.ext
    (by rw [BlockLDPCEnsemble.varDegs_toBivariateEdgeEnsemble,
          varDegs_twoDegreeBivariateEnsemble]; rfl)
    (by rw [BlockLDPCEnsemble.checkDegs_toBivariateEdgeEnsemble,
          checkDegs_twoDegreeBivariateEnsemble]; rfl)
    (funext fun x ↦ funext fun y ↦ ?_)
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.jointProb_toBivariateEdgeEnsemble,
    BlockLDPCEnsemble.jointProb_toBivariateEdgeEnsemble, BlockLDPCEnsemble.jointProb_def,
    BlockLDPCEnsemble.jointProb_def]
  have hbf : (twoDegreeBlockEnsemble d G m₀ hd hG hm₀ q hq0 hq1 π).blockFactor x y =
      (twoDegreeBlockEnsemble d G 1 hd hG zero_lt_one q hq0 hq1 π).blockFactor x y := by
    rw [BlockLDPCEnsemble.blockFactor_apply, BlockLDPCEnsemble.blockFactor_apply]; rfl
  have hv : (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).varEdgeDegDist x =
      (E₀).varEdgeDegDist x := by
    rw [BipartiteLDPCEnsemble.varEdgeDegDist_apply, BipartiteLDPCEnsemble.varEdgeDegDist_apply,
      avgVarDeg_twoDegreeBipartiteEnsemble, avgVarDeg_twoDegreeBipartiteEnsemble]; rfl
  have hc : (twoDegreeBipartiteEnsemble d G m₀ hd hG hm₀).checkEdgeDegDist y =
      (E₀).checkEdgeDegDist y := by
    rw [BipartiteLDPCEnsemble.checkEdgeDegDist_apply,
      BipartiteLDPCEnsemble.checkEdgeDegDist_apply, avgCheckDeg_twoDegreeBipartiteEnsemble,
      avgCheckDeg_twoDegreeBipartiteEnsemble]; rfl
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hbf hv) hc
/-- Average variable degree $\mathbf{E}[X] = 4 d / 3$ of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem avgVarDeg_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).avgVarDeg = 4 * (d : ℝ) / 3 := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.avgVarDeg_toBivariateEdgeEnsemble]
  exact avgVarDeg_twoDegreeBipartiteEnsemble d G 1 hd hG zero_lt_one
/-- Average check degree $\mathbf{E}[Y] = 4 G d / 3$ of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem avgCheckDeg_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).avgCheckDeg = 4 * (G : ℝ) * (d : ℝ) / 3 := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.avgCheckDeg_toBivariateEdgeEnsemble]
  exact avgCheckDeg_twoDegreeBipartiteEnsemble d G 1 hd hG zero_lt_one
/-- Normalized load $G$ of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem normalizedLoad_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).normalizedLoad = (G : ℝ) := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.normalizedLoad_toBivariateEdgeEnsemble]
  exact normalizedLoad_twoDegreeBipartiteEnsemble d G 1 hd hG zero_lt_one
/-- Edge marginals $= 1 / 2$ on `{2 * d, d}` and `{2 * G * d, G * d}` of
`twoDegreeBivariateEnsemble`. -/
theorem edgeMarginals_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).varEdgeMarginal (2 * d) = 1 / 2 ∧ (B₂ π).varEdgeMarginal d = 1 / 2 ∧
      (B₂ π).checkEdgeMarginal (2 * G * d) = 1 / 2 ∧ (B₂ π).checkEdgeMarginal (G * d) = 1 / 2 := by
  rw [twoDegreeBivariateEnsemble_def]
  simp_rw [BlockLDPCEnsemble.varEdgeMarginal_toBivariateEdgeEnsemble,
    BlockLDPCEnsemble.checkEdgeMarginal_toBivariateEdgeEnsemble]
  exact ⟨(varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1,
    (varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2⟩
/-- Induced variable-node degree distribution of `twoDegreeBivariateEnsemble`. -/
theorem varNodeDist_twoDegree_eq (π : Equiv.Perm (Fin 2)) (x : ℕ) : (B₂ π).varNodeDist x =
    if x = 2 * d then 1 / 3 else if x = d then 2 / 3 else 0 := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.varNodeDist_toBivariateEdgeEnsemble]; rfl
/-- Induced check-node degree distribution of `twoDegreeBivariateEnsemble`. -/
theorem checkNodeDist_twoDegree_eq (π : Equiv.Perm (Fin 2)) (y : ℕ) : (B₂ π).checkNodeDist y =
    if y = 2 * G * d then 1 / 3 else if y = G * d then 2 / 3 else 0 := by
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.checkNodeDist_toBivariateEdgeEnsemble]; rfl
/-- Minimum variable degree $d_{v,\min} = d$ of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem minVarDeg_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).minVarDeg = d := by
  refine le_antisymm ((B₂ π).minVarDeg_le (by simp)) ?_
  rw [BivariateEdgeEnsemble.le_minVarDeg_iff, varDegs_twoDegreeBivariateEnsemble]
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega
/-- Maximum check degree $d_{c,\max} = 2 G d$ of `twoDegreeBivariateEnsemble`. -/
@[simp, grind =] theorem maxCheckDeg_twoDegreeBivariateEnsemble (π : Equiv.Perm (Fin 2)) :
    (B₂ π).maxCheckDeg = 2 * G * d := by
  refine le_antisymm ?_ ((B₂ π).le_maxCheckDeg (by simp))
  rw [BivariateEdgeEnsemble.maxCheckDeg_le_iff, checkDegs_twoDegreeBivariateEnsemble]
  intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact le_rfl
  · rw [mul_assoc]; exact Nat.le_mul_of_pos_left (G * d) (by decide)

private lemma jointProb_twoDegree_of_block (π : Equiv.Perm (Fin 2)) (i : Fin 2) {x y : ℕ}
    (hx : x ∈ (if i = 0 then ({2 * d} : Finset ℕ) else {d})) : (B₂ π).jointProb x y =
      (if y ∈ (if π i = 0 then ({2 * G * d} : Finset ℕ) else {G * d}) then 1 + q else 1 - q) *
      (E₀).varEdgeDegDist x * (E₀).checkEdgeDegDist y := by
  let E := twoDegreeBlockEnsemble d G 1 hd hG zero_lt_one q hq0 hq1 π
  rw [twoDegreeBivariateEnsemble_def, BlockLDPCEnsemble.jointProb_toBivariateEdgeEnsemble]
  by_cases hy : y ∈ (if π i = 0 then ({2 * G * d} : Finset ℕ) else {G * d})
  · rw [E.jointProb_of_mem hx hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    dsimp [E, twoDegreeBlockEnsemble]; ring
  · rw [E.jointProb_of_not_mem hx hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy]; rfl

/-- Joint probability $\Pr(X_e = 2d, Y_e = 2Gd) = (1 - q) / 4$ under `π = Equiv.swap 0 1`. -/
@[simp, grind =] theorem jointProb_twoDegree_swap_two_mul_two_mul :
    (B₂ (Equiv.swap 0 1)).jointProb (2 * d) (2 * G * d) = (1 - q) / 4 := by
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 0 (by simp),
    (by decide : (Equiv.swap (0 : Fin 2) 1) 0 = 1),
    (varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1]; simp [hneY]; ring
/-- Joint probability $\Pr(X_e = 2d, Y_e = Gd) = (1 + q) / 4$ under `π = Equiv.swap 0 1`. -/
@[simp, grind =] theorem jointProb_twoDegree_swap_two_mul_self :
    (B₂ (Equiv.swap 0 1)).jointProb (2 * d) (G * d) = (1 + q) / 4 := by
  rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 0 (by simp),
    (by decide : (Equiv.swap (0 : Fin 2) 1) 0 = 1),
    (varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2]; simp; ring
/-- Joint probability $\Pr(X_e = d, Y_e = 2Gd) = (1 + q) / 4$ under `π = Equiv.swap 0 1`. -/
@[simp, grind =] theorem jointProb_twoDegree_swap_self_two_mul :
    (B₂ (Equiv.swap 0 1)).jointProb d (2 * G * d) = (1 + q) / 4 := by
  rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 1 (by simp),
    (by decide : (Equiv.swap (0 : Fin 2) 1) 1 = 0),
    (varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).1]; simp; ring
/-- Joint probability $\Pr(X_e = d, Y_e = Gd) = (1 - q) / 4$ under `π = Equiv.swap 0 1`. -/
@[simp, grind =] theorem jointProb_twoDegree_swap_self_self :
    (B₂ (Equiv.swap 0 1)).jointProb d (G * d) = (1 - q) / 4 := by
  have hneY : G * d ≠ 2 * G * d := by linarith [Nat.mul_pos hG hd]
  rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 1 (by simp),
    (by decide : (Equiv.swap (0 : Fin 2) 1) 1 = 0),
    (varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2,
    (checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one).2]; simp [hneY]; ring

/-- Pointwise evaluation of `(twoDegreeBivariateEnsemble ... (Equiv.swap 0 1)).jointProb x y`. -/
theorem jointProb_twoDegree_swap_eq (x y : ℕ) : (B₂ (Equiv.swap 0 1)).jointProb x y =
    if x = 2 * d ∧ y = 2 * G * d then (1 - q) / 4
    else if x = 2 * d ∧ y = G * d then (1 + q) / 4
    else if x = d ∧ y = 2 * G * d then (1 + q) / 4
    else if x = d ∧ y = G * d then (1 - q) / 4 else 0 := by
  have hneX : d ≠ 2 * d := by omega
  have hneY : G * d ≠ 2 * G * d := by linarith [Nat.mul_pos hG hd]
  by_cases hx2 : x = 2 * d
  · by_cases hy2 : y = 2 * G * d
    · simp only [hx2, hy2, and_self, ↓reduceIte, jointProb_twoDegree_swap_two_mul_two_mul]
    · by_cases hy1 : y = G * d
      · simp only [hx2, hy1, hneY, and_false, and_self, ↓reduceIte,
          jointProb_twoDegree_swap_two_mul_self]
      · rw [(B₂ (Equiv.swap 0 1)).jointProb_support _ _ (Or.inr (by simp [hy2, hy1]))]
        simp only [hy2, hy1, and_false, ↓reduceIte]
  · by_cases hx1 : x = d
    · by_cases hy2 : y = 2 * G * d
      · simp only [hx1, hy2, hneX, false_and, and_self, ↓reduceIte,
          jointProb_twoDegree_swap_self_two_mul]
      · by_cases hy1 : y = G * d
        · simp only [hx1, hy1, hneX, hneY, false_and, and_false, and_self, ↓reduceIte,
            jointProb_twoDegree_swap_self_self]
        · rw [(B₂ (Equiv.swap 0 1)).jointProb_support _ _ (Or.inr (by simp [hy2, hy1]))]
          simp only [hy2, hy1, and_false, ↓reduceIte]
    · rw [(B₂ (Equiv.swap 0 1)).jointProb_support _ _ (Or.inl (by simp [hx2, hx1]))]
      simp only [hx2, hx1, false_and, ↓reduceIte]

/-- Conditional check-given-variable edge degree probabilities under `π = Equiv.swap 0 1`. -/
theorem condCheckGivenVar_twoDegree_swap :
    (B₂ (Equiv.swap 0 1)).condCheckGivenVar (2 * d) (2 * G * d) = (1 - q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condCheckGivenVar d (2 * G * d) = (1 + q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condCheckGivenVar (2 * d) (G * d) = (1 + q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condCheckGivenVar d (G * d) = (1 - q) / 2 := by
  obtain ⟨hv1, hv2, _, _⟩ :=
    edgeMarginals_twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 (Equiv.swap 0 1)
  simp only [BivariateEdgeEnsemble.condCheckGivenVar_apply,
    jointProb_twoDegree_swap_two_mul_two_mul, jointProb_twoDegree_swap_self_two_mul,
    jointProb_twoDegree_swap_two_mul_self, jointProb_twoDegree_swap_self_self, hv1, hv2]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Conditional variable-given-check edge degree probabilities under `π = Equiv.swap 0 1`. -/
theorem condVarGivenCheck_twoDegree_swap :
    (B₂ (Equiv.swap 0 1)).condVarGivenCheck (2 * d) (2 * G * d) = (1 - q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condVarGivenCheck d (2 * G * d) = (1 + q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condVarGivenCheck (2 * d) (G * d) = (1 + q) / 2 ∧
      (B₂ (Equiv.swap 0 1)).condVarGivenCheck d (G * d) = (1 - q) / 2 := by
  obtain ⟨_, _, hc1, hc2⟩ :=
    edgeMarginals_twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 (Equiv.swap 0 1)
  simp only [BivariateEdgeEnsemble.condVarGivenCheck_apply,
    jointProb_twoDegree_swap_two_mul_two_mul, jointProb_twoDegree_swap_self_two_mul,
    jointProb_twoDegree_swap_two_mul_self, jointProb_twoDegree_swap_self_self, hc1, hc2]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma jointProb_twoDegree_refl_on_support :
    (B₂ (Equiv.refl (Fin 2))).jointProb (2 * d) (2 * G * d) = (1 + q) / 4 ∧
      (B₂ (Equiv.refl (Fin 2))).jointProb (2 * d) (G * d) = (1 - q) / 4 ∧
      (B₂ (Equiv.refl (Fin 2))).jointProb d (2 * G * d) = (1 - q) / 4 ∧
      (B₂ (Equiv.refl (Fin 2))).jointProb d (G * d) = (1 + q) / 4 := by
  obtain ⟨hv1, hv2⟩ := varEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one
  obtain ⟨hc1, hc2⟩ := checkEdgeDegDist_twoDegree d G 1 hd hG zero_lt_one
  have hneY : G * d ≠ 2 * G * d := by linarith [Nat.mul_pos hG hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 0 (by simp), hv1, hc1]; simp; ring
  · rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 0 (by simp), hv1, hc2]; simp [hneY]; ring
  · rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 1 (by simp), hv2, hc1]
    simp [hneY.symm]; ring
  · rw [jointProb_twoDegree_of_block d G hd hG q hq0 hq1 _ 1 (by simp), hv2, hc2]; simp; ring

/-- Variance $\mathrm{Var}(X_e) = d^2 / 4$ under `(twoDegreeBivariateEnsemble ...).edgeMeasure`. -/
theorem variance_varEndDegRV_twoDegree (π : Equiv.Perm (Fin 2)) :
    Var[varEndDegRV; (B₂ π).edgeMeasure] = (d : ℝ) ^ 2 / 4 := by
  obtain ⟨hv1, hv2, _, _⟩ := edgeMarginals_twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 π
  have hneX : 2 * d ≠ d := by omega
  rw [variance_eq_sub (memLp_edgeMeasure (B₂ π) varEndDegRV)]
  change (∫ p, (varEndDegRV p) ^ 2 ∂(B₂ π).edgeMeasure) -
    (∫ p, varEndDegRV p ∂(B₂ π).edgeMeasure) ^ 2 = _
  rw [integral_edgeMeasure, integral_edgeMeasure]
  simp_rw [varEndDegRV_apply, ← Finset.sum_mul, ← (B₂ π).varEdgeMarginal_apply]
  rw [varDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneX, Finset.sum_pair hneX, hv1, hv2]
  push_cast; ring

/-- Variance $\mathrm{Var}(Y_e) = (Gd)^2 / 4$ under `(twoDegreeBivariateEnsemble ...).edgeMeasure`.
-/
theorem variance_checkEndDegRV_twoDegree (π : Equiv.Perm (Fin 2)) :
    Var[checkEndDegRV; (B₂ π).edgeMeasure] = ((G : ℝ) * (d : ℝ)) ^ 2 / 4 := by
  obtain ⟨_, _, hc1, hc2⟩ := edgeMarginals_twoDegreeBivariateEnsemble d G hd hG q hq0 hq1 π
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  rw [variance_eq_sub (memLp_edgeMeasure (B₂ π) checkEndDegRV)]
  change (∫ p, (checkEndDegRV p) ^ 2 ∂(B₂ π).edgeMeasure) -
    (∫ p, checkEndDegRV p ∂(B₂ π).edgeMeasure) ^ 2 = _
  rw [integral_edgeMeasure, integral_edgeMeasure]; simp_rw [checkEndDegRV_apply]
  rw [Finset.sum_comm (s := (B₂ π).varDegs), Finset.sum_comm (s := (B₂ π).varDegs)]
  simp_rw [← Finset.sum_mul, ← (B₂ π).checkEdgeMarginal_apply]
  rw [checkDegs_twoDegreeBivariateEnsemble, Finset.sum_pair hneY, Finset.sum_pair hneY, hc1, hc2]
  push_cast; ring

private lemma covariance_twoDegree_aux (π : Equiv.Perm (Fin 2)) :
    cov[varEndDegRV, checkEndDegRV; (B₂ π).edgeMeasure] =
      let P := (B₂ π).jointProb
      (P (2 * d) (2 * G * d) * 4 + P (2 * d) (G * d) * 2 + P d (2 * G * d) * 2 + P d (G * d) -
        (P (2 * d) (2 * G * d) * 2 + P (2 * d) (G * d) * 2 + P d (2 * G * d) + P d (G * d)) *
        (P (2 * d) (2 * G * d) * 2 + P (2 * d) (G * d) + P d (2 * G * d) * 2 + P d (G * d))) *
      (G : ℝ) * (d : ℝ) ^ 2 := by
  have hneX : 2 * d ≠ d := by omega
  have hneY : 2 * G * d ≠ G * d := by linarith [Nat.mul_pos hG hd]
  rw [covariance_eq_sub (memLp_edgeMeasure (B₂ π) varEndDegRV)
    (memLp_edgeMeasure (B₂ π) checkEndDegRV)]
  change (∫ p, varEndDegRV p * checkEndDegRV p ∂(B₂ π).edgeMeasure) -
    (∫ p, varEndDegRV p ∂(B₂ π).edgeMeasure) * (∫ p, checkEndDegRV p ∂(B₂ π).edgeMeasure) = _
  rw [integral_edgeMeasure, integral_edgeMeasure, integral_edgeMeasure]
  simp_rw [varEndDegRV_apply, checkEndDegRV_apply]
  rw [varDegs_twoDegreeBivariateEnsemble, checkDegs_twoDegreeBivariateEnsemble]
  simp only [Finset.sum_pair hneX, Finset.sum_pair hneY]; push_cast; ring

private lemma sqrt_variance_mul_twoDegree (π : Equiv.Perm (Fin 2)) :
    √Var[varEndDegRV; (B₂ π).edgeMeasure] * √Var[checkEndDegRV; (B₂ π).edgeMeasure] =
      (G : ℝ) * (d : ℝ) ^ 2 / 4 := by
  rw [variance_varEndDegRV_twoDegree, variance_checkEndDegRV_twoDegree,
    show (d : ℝ) ^ 2 / 4 = ((d : ℝ) / 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    show ((G : ℝ) * (d : ℝ)) ^ 2 / 4 = ((G : ℝ) * (d : ℝ) / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]; ring

/-- Covariance $\mathrm{cov}(X_e, Y_e) = -q G d^2 / 4$ under `π = Equiv.swap 0 1`. -/
theorem covariance_twoDegree_swap : cov[varEndDegRV, checkEndDegRV;
    (B₂ (Equiv.swap 0 1)).edgeMeasure] = -q * (G : ℝ) * (d : ℝ) ^ 2 / 4 := by
  rw [covariance_twoDegree_aux]; simp only [jointProb_twoDegree_swap_two_mul_two_mul,
    jointProb_twoDegree_swap_two_mul_self, jointProb_twoDegree_swap_self_two_mul,
    jointProb_twoDegree_swap_self_self]; ring
/-- Closed-form Pearson correlation $\rho(X_e, Y_e) = -q$ under `π = Equiv.swap 0 1`. -/
theorem pearsonCorr_twoDegree_swap : pearsonCorr varEndDegRV checkEndDegRV
    (B₂ (Equiv.swap 0 1)).edgeMeasure = -q := by
  rw [pearsonCorr_def, covariance_twoDegree_swap, sqrt_variance_mul_twoDegree]
  field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hG.ne']
/-- Covariance $\mathrm{cov}(X_e, Y_e) = q G d^2 / 4$ under `π = Equiv.refl (Fin 2)`. -/
theorem covariance_twoDegree_refl : cov[varEndDegRV, checkEndDegRV;
    (B₂ (Equiv.refl (Fin 2))).edgeMeasure] = q * (G : ℝ) * (d : ℝ) ^ 2 / 4 := by
  obtain ⟨h11, h12, h21, h22⟩ := jointProb_twoDegree_refl_on_support d G hd hG q hq0 hq1
  rw [covariance_twoDegree_aux]; dsimp only; rw [h11, h12, h21, h22]; ring
/-- Closed-form Pearson correlation $\rho(X_e, Y_e) = q$ under `π = Equiv.refl (Fin 2)`. -/
theorem pearsonCorr_twoDegree_refl : pearsonCorr varEndDegRV checkEndDegRV
    (B₂ (Equiv.refl (Fin 2))).edgeMeasure = q := by
  rw [pearsonCorr_def, covariance_twoDegree_refl, sqrt_variance_mul_twoDegree]
  field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hG.ne']

end TwoDegreeAPI

/-! ### 3. Concrete 24-Stub Finite Realization -/

private def fig1VarDeg : Fin 6 → ℕ := fun v ↦ if v.val < 2 then 6 else 3
private def fig1CheckDeg : Fin 3 → ℕ := fun c ↦ if c.val = 0 then 12 else 6

private def fig1VarBlockEquiv : Stub fig1VarDeg ≃ Fin 2 × Fin 12 where
  toFun := fun ⟨v, s⟩ ↦
    if hv : v.val < 2 then (0, ⟨3 * v.val + s.val % 3 + 6 * (s.val / 3), by
      have hslt := s.isLt; simp only [fig1VarDeg, hv, ↓reduceIte] at hslt; omega⟩)
    else (1, ⟨3 * (v.val - 2) + s.val, by
      have hslt := s.isLt; simp only [fig1VarDeg, hv, ↓reduceIte] at hslt; omega⟩)
  invFun := fun ⟨b, k⟩ ↦
    if b.val = 0 then ⟨⟨(k.val % 6) / 3, by omega⟩,
      ⟨3 * (k.val / 6) + k.val % 3, by dsimp [fig1VarDeg]; split_ifs <;> omega⟩⟩
    else ⟨⟨2 + k.val / 3, by omega⟩, ⟨k.val % 3, by dsimp [fig1VarDeg]; split_ifs <;> omega⟩⟩
  left_inv := fun ⟨v, s⟩ ↦ by fin_cases v <;> fin_cases s <;> rfl
  right_inv := fun ⟨b, k⟩ ↦ by fin_cases b <;> fin_cases k <;> rfl

private def fig1CheckBlockEquiv : Stub fig1CheckDeg ≃ Fin 2 × Fin 12 where
  toFun := fun ⟨c, s⟩ ↦
    if hc : c.val = 0 then (0, ⟨s.val, by
      have hslt := s.isLt; simp only [fig1CheckDeg, hc, ↓reduceIte] at hslt; omega⟩)
    else (1, ⟨3 * (c.val - 1) + s.val % 3 + 6 * (s.val / 3), by
      have hslt := s.isLt; simp only [fig1CheckDeg, hc, ↓reduceIte] at hslt; omega⟩)
  invFun := fun ⟨b, k⟩ ↦
    if b.val = 0 then ⟨0, ⟨k.val, by dsimp [fig1CheckDeg]; omega⟩⟩
    else ⟨⟨1 + (k.val % 6) / 3, by omega⟩,
      ⟨3 * (k.val / 6) + k.val % 3, by dsimp [fig1CheckDeg]; split_ifs <;> omega⟩⟩
  left_inv := fun ⟨c, s⟩ ↦ by fin_cases c <;> fin_cases s <;> rfl
  right_inv := fun ⟨b, k⟩ ↦ by fin_cases b <;> fin_cases k <;> rfl

/-- Concrete 24-stub `BlockStubPartition` at `d = 3, G = 2, n = 6, m = 3, m₁ = 6, m₂ = 6`
(`q = 1 / 2`, two blocks of 12 stubs each). -/
def fig1BlockPartition : BlockStubPartition 6 3 2 6 6 where
  varDeg := fig1VarDeg
  checkDeg := fig1CheckDeg
  varBlockEquiv := fig1VarBlockEquiv
  checkBlockEquiv := fig1CheckBlockEquiv
  varBlockDegs := fun i ↦ if i = 0 then {6} else {3}
  checkBlockDegs := fun j ↦ if j = 0 then {12} else {6}
  varDeg_mem_block := fun ⟨v, s⟩ ↦ by fin_cases v <;> fin_cases s <;> decide
  checkDeg_mem_block := fun ⟨c, s⟩ ↦ by fin_cases c <;> fin_cases s <;> decide
  pairwiseDisjoint_varBlockDegs := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
  pairwiseDisjoint_checkBlockDegs := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]

/-- Concrete `(6, 3)` finite `TannerBipartiteGraph` realizing `fig1BlockPartition` under
`Equiv.swap 0 1` with 6 type-1 stubs and 6 type-2 stubs per block. -/
def fig1TannerGraph : TannerBipartiteGraph 6 3 :=
  fig1BlockPartition.toTannerGraph (Equiv.swap 0 1) (1, 1, 1, 1)

/-- Stub-balance, correlation parameter, and `ldpcCode` non-degeneracy of `fig1BlockPartition`
and `fig1TannerGraph`. -/
theorem fig1TannerGraph_properties :
    ∑ v : Fin 6, fig1TannerGraph.varDeg v = ∑ c : Fin 3, fig1TannerGraph.checkDeg c ∧
      ∑ v : Fin 6, fig1TannerGraph.varDeg v = 24 ∧
      fig1BlockPartition.corrParam = 1 / 2 ∧
      fig1TannerGraph.parityCheckMatrix ≠ 0 ∧
      3 ≤ Module.finrank (ZMod 2) fig1TannerGraph.ldpcCode ∧
      ∃ x ∈ fig1TannerGraph.ldpcCode, x ≠ 0 := by
  refine ⟨fig1TannerGraph.stubBalance, ?_, ?_, ?_, fig1TannerGraph.sub_le_finrank_ldpcCode, ?_⟩
  · rw [show fig1TannerGraph.varDeg = fig1VarDeg from
      BlockStubPartition.varDeg_toTannerGraph fig1BlockPartition _ _]; decide
  · rw [BlockStubPartition.corrParam_def]; norm_num
  · have h00 : fig1TannerGraph.parityCheckMatrix 0 0 = 1 := by
      change (fig1BlockPartition.toTannerGraph (Equiv.swap 0 1) (1, 1, 1, 1)).parityCheckMatrix 0 0
        = 1
      rw [BlockStubPartition.parityCheckMatrix_toTannerGraph_one]; decide
    intro h0; rw [h0] at h00; exact zero_ne_one h00
  · obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2)).mp
      (lt_of_lt_of_le (by decide : 0 < 3) fig1TannerGraph.sub_le_finrank_ldpcCode)
    exact ⟨v.1, v.2, fun hv0 ↦ hv (Subtype.ext hv0)⟩

end Papers.arxiv_2211_07085
end
