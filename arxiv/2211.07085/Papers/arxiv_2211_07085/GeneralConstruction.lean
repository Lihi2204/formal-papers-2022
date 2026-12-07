module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Correlated LDPC Construction and Two-Degree Family (`arXiv:2211.07085v2`)

Independent-product round-trip identities, bivariate stub-conservation chains, finite
multi-edge-type Tanner-graph realizations, and the parametric two-degree bivariate LDPC family for
Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree
Correlated Low-density Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v2`),
formalized under standard Lean axioms.

## Main declarations

- **Independent product API** (`BivariateEdgeEnsemble`): `independentProduct_varEdgeMarginal`,
  `independentProduct_checkEdgeMarginal`, `independentProduct_condCheckGivenVar`,
  `independentProduct_condVarGivenCheck`, `independentProduct_avgVarDeg`,
  `independentProduct_avgCheckDeg`, `independentProduct_normalizedLoad`,
  `independentProduct_varNodeDist`, `independentProduct_checkNodeDist`.
- **Stub-conservation chain and multi-edge-type realization** (`BivariateEdgeEnsemble`):
  `div_eq_normalizedLoad_iff_stubBalance`, `stubCount_varNodeDist_eq_varEdgeMarginal`,
  `stubCount_varEdgeMarginal_eq_jointProb`, `stubCount_jointProb_eq_checkEdgeMarginal`,
  `stubCount_checkEdgeMarginal_eq_checkNodeDist`, `stubConservation_of_normalizedLoad`,
  `generalVarStubs_eq`, `generalCheckStubs_eq`, `generalTannerGraph`,
  `edgeDegProb_generalTannerGraph`, `avg_edgeDegProb_generalTannerGraph`.
- **Two-degree general construction**: `twoDegree_paramRange_iff`, `twoDegreeGeneralEnsemble`,
  `twoDegreeGeneralEnsemble_jointProb_eq`, `twoDegreeGeneralEnsemble_avgVarDeg`,
  `twoDegreeGeneralEnsemble_avgCheckDeg`, `twoDegreeGeneralEnsemble_normalizedLoad`,
  `twoDegreeGeneralEnsemble_condCheckGivenVar`, `twoDegreeGeneralEnsemble_condVarGivenCheck`,
  `twoDegreeGeneralEnsemble_condCheckGivenVar_blockParam`, `twoDegreeSampleTannerGraph`,
  `twoDegreeSampleTannerGraph_edgeDegProb`, `twoDegreeSampleTannerGraph_exists_nonzero_codeword`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`):
- Sections II & II-A:
  `BivariateEdgeEnsemble.independentProduct` round-trip API.
- Section II-B (`\label{sec:general}`, `\label{eq:genc1111}`–`\label{eq:genc7777}`):
  stub-conservation chain, integer class stub conservation, and `generalTannerGraph`.
- Appendix A (`\label{sec:apptwodegreesb}`, `\label{eq:twodb1111}`–`\label{eq:twodb6666}`),
  Example 1, and Figure 3 (`\label{fig:stubgen}`, `stubs_gen.png`):
  `twoDegreeGeneralEnsemble`, two-block specialization, and `twoDegreeSampleTannerGraph`.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators
open Finset

namespace BivariateEdgeEnsemble

/-! ### 1. Independent Product Ensemble Round-Trip API -/

/-- The variable-end edge marginal of `independentProduct E` recovers `E.varEdgeDegDist`. -/
theorem independentProduct_varEdgeMarginal (E : BipartiteLDPCEnsemble) (x : ℕ) :
    (independentProduct E).varEdgeMarginal x = E.varEdgeDegDist x := by
  rw [varEdgeMarginal_apply, independentProduct_checkDegs]
  simp_rw [independentProduct_jointProb, ← Finset.mul_sum, E.sum_checkEdgeDegDist, mul_one]

/-- The check-end edge marginal of `independentProduct E` recovers `E.checkEdgeDegDist`. -/
theorem independentProduct_checkEdgeMarginal (E : BipartiteLDPCEnsemble) (y : ℕ) :
    (independentProduct E).checkEdgeMarginal y = E.checkEdgeDegDist y := by
  rw [checkEdgeMarginal_apply, independentProduct_varDegs]
  simp_rw [independentProduct_jointProb, ← Finset.sum_mul, E.sum_varEdgeDegDist, one_mul]

/-- Conditional check-end distribution under `independentProduct E` (`0 < E.varEdgeDegDist x`). -/
theorem independentProduct_condCheckGivenVar (E : BipartiteLDPCEnsemble) {x : ℕ}
    (hx : 0 < E.varEdgeDegDist x) (y : ℕ) :
    (independentProduct E).condCheckGivenVar x y = E.checkEdgeDegDist y := by
  rw [condCheckGivenVar_apply, independentProduct_jointProb, independentProduct_varEdgeMarginal,
    mul_div_cancel_left₀ _ hx.ne']

/-- Conditional variable-end degree distribution under `independentProduct E`
(`0 < E.checkEdgeDegDist y`). -/
theorem independentProduct_condVarGivenCheck (E : BipartiteLDPCEnsemble) (x : ℕ) {y : ℕ}
    (hy : 0 < E.checkEdgeDegDist y) :
    (independentProduct E).condVarGivenCheck x y = E.varEdgeDegDist x := by
  rw [condVarGivenCheck_apply, independentProduct_jointProb, independentProduct_checkEdgeMarginal,
    mul_div_cancel_right₀ _ hy.ne']

/-- Inverse average variable-node degree of `independentProduct E`. -/
@[simp, grind =] theorem independentProduct_invAvgVarDeg (E : BipartiteLDPCEnsemble) :
    (independentProduct E).invAvgVarDeg = 1 / E.avgVarDeg := by
  rw [invAvgVarDeg_def, independentProduct_varDegs]
  have hterm : ∀ x ∈ E.varDegs,
      (independentProduct E).varEdgeMarginal x / (x : ℝ) = E.varDegDist x / E.avgVarDeg := by
    intro x hx; rw [independentProduct_varEdgeMarginal, E.varEdgeDegDist_apply]
    field_simp [(Nat.cast_pos.mpr (E.varDegs_pos x hx)).ne', E.avgVarDeg_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, E.sum_varDegDist]

/-- Induced average variable-node degree of `independentProduct E` equals `E.avgVarDeg`. -/
@[simp, grind =] theorem independentProduct_avgVarDeg (E : BipartiteLDPCEnsemble) :
    (independentProduct E).avgVarDeg = E.avgVarDeg := by
  rw [avgVarDeg_def, independentProduct_invAvgVarDeg, one_div_one_div]

/-- Inverse average check-node degree of `independentProduct E`. -/
@[simp, grind =] theorem independentProduct_invAvgCheckDeg (E : BipartiteLDPCEnsemble) :
    (independentProduct E).invAvgCheckDeg = 1 / E.avgCheckDeg := by
  rw [invAvgCheckDeg_def, independentProduct_checkDegs]
  have hterm : ∀ y ∈ E.checkDegs,
      (independentProduct E).checkEdgeMarginal y / (y : ℝ) = E.checkDegDist y / E.avgCheckDeg := by
    intro y hy; rw [independentProduct_checkEdgeMarginal, E.checkEdgeDegDist_apply]
    field_simp [(Nat.cast_pos.mpr (E.checkDegs_pos y hy)).ne', E.avgCheckDeg_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, E.sum_checkDegDist]

/-- Induced average check-node degree of `independentProduct E` equals `E.avgCheckDeg`. -/
@[simp, grind =] theorem independentProduct_avgCheckDeg (E : BipartiteLDPCEnsemble) :
    (independentProduct E).avgCheckDeg = E.avgCheckDeg := by
  rw [avgCheckDeg_def, independentProduct_invAvgCheckDeg, one_div_one_div]

/-- Induced normalized load of `independentProduct E` equals `E.normalizedLoad`. -/
@[simp, grind =] theorem independentProduct_normalizedLoad (E : BipartiteLDPCEnsemble) :
    (independentProduct E).normalizedLoad = E.normalizedLoad := by
  rw [normalizedLoad_def, independentProduct_avgCheckDeg, independentProduct_avgVarDeg,
    ← E.normalizedLoad_eq_div_avgDeg]

/-- Induced variable-node degree distribution of `independentProduct E` recovers `E.varDegDist`. -/
@[simp, grind =] theorem independentProduct_varNodeDist (E : BipartiteLDPCEnsemble) (x : ℕ) :
    (independentProduct E).varNodeDist x = E.varDegDist x := by
  by_cases hx : x ∈ E.varDegs
  · rw [(independentProduct E).varNodeDist_of_mem (by rwa [independentProduct_varDegs]),
      independentProduct_varEdgeMarginal, independentProduct_invAvgVarDeg, E.varEdgeDegDist_apply]
    field_simp [(Nat.cast_pos.mpr (E.varDegs_pos x hx)).ne', E.avgVarDeg_pos.ne']
  · rw [(independentProduct E).varNodeDist_eq_zero_of_not_mem (by rwa [independentProduct_varDegs]),
      E.varDegDist_support x hx]

/-- Induced check-node degree distribution of `independentProduct E` recovers `E.checkDegDist`. -/
@[simp, grind =] theorem independentProduct_checkNodeDist (E : BipartiteLDPCEnsemble) (y : ℕ) :
    (independentProduct E).checkNodeDist y = E.checkDegDist y := by
  by_cases hy : y ∈ E.checkDegs
  · rw [(independentProduct E).checkNodeDist_of_mem (by rwa [independentProduct_checkDegs]),
      independentProduct_checkEdgeMarginal, independentProduct_invAvgCheckDeg,
      E.checkEdgeDegDist_apply]
    field_simp [(Nat.cast_pos.mpr (E.checkDegs_pos y hy)).ne', E.avgCheckDeg_pos.ne']
  · rw [(independentProduct E).checkNodeDist_eq_zero_of_not_mem
      (by rwa [independentProduct_checkDegs]), E.checkDegDist_support y hy]

/-! ### 2. Stub-Conservation Chain for General Bivariate Edge Ensembles -/

/-- Product form $x\, p_X(x) = \mathbf{E}[X]\, p_{X_e}(x)$ for $x \in B.\mathrm{varDegs}$. -/
theorem mul_varNodeDist_eq (B : BivariateEdgeEnsemble) {x : ℕ} (hx : x ∈ B.varDegs) :
    (x : ℝ) * B.varNodeDist x = B.avgVarDeg * B.varEdgeMarginal x := by
  have h := (div_eq_iff B.avgVarDeg_pos.ne').mp (B.mul_varNodeDist_div_avgVarDeg hx); linarith

/-- Product form $y\, p_Y(y) = \mathbf{E}[Y]\, p_{Y_e}(y)$ for $y \in B.\mathrm{checkDegs}$. -/
theorem mul_checkNodeDist_eq (B : BivariateEdgeEnsemble) {y : ℕ} (hy : y ∈ B.checkDegs) :
    (y : ℝ) * B.checkNodeDist y = B.avgCheckDeg * B.checkEdgeMarginal y := by
  have h := (div_eq_iff B.avgCheckDeg_pos.ne').mp (B.mul_checkNodeDist_div_avgCheckDeg hy); linarith

/-- Equivalence between $n / m = G$ and $n \mathbf{E}[X] = m \mathbf{E}[Y]$ for $m > 0$. -/
theorem div_eq_normalizedLoad_iff_stubBalance (B : BivariateEdgeEnsemble) {n m : ℕ} (hm : 0 < m) :
    (n : ℝ) / (m : ℝ) = B.normalizedLoad ↔ (n : ℝ) * B.avgVarDeg = (m : ℝ) * B.avgCheckDeg := by
  rw [normalizedLoad_def, div_eq_div_iff (Nat.cast_ne_zero.mpr hm.ne') B.avgVarDeg_pos.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- First identity in the bivariate stub-conservation chain:
$n x p_X(x) \Pr(Y_e = y \mid X_e = x) = n \mathbf{E}[X] p_{X_e}(x) \Pr(Y_e = y \mid X_e = x)$. -/
theorem stubCount_varNodeDist_eq_varEdgeMarginal (B : BivariateEdgeEnsemble) (n : ℕ)
    {x : ℕ} (hx : x ∈ B.varDegs) (y : ℕ) :
    (n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
      (n : ℝ) * B.avgVarDeg * B.varEdgeMarginal x * B.condCheckGivenVar x y := by
  rw [mul_assoc (n : ℝ) (x : ℝ), B.mul_varNodeDist_eq hx]; ring

/-- Second identity in the bivariate stub-conservation chain:
$n \mathbf{E}[X] p_{X_e}(x) \Pr(Y_e = y \mid X_e = x) = n \mathbf{E}[X] \Pr(X_e = x, Y_e = y)$. -/
theorem stubCount_varEdgeMarginal_eq_jointProb (B : BivariateEdgeEnsemble) (n x : ℕ)
    {y : ℕ} (hy : y ∈ B.checkDegs) :
    (n : ℝ) * B.avgVarDeg * B.varEdgeMarginal x * B.condCheckGivenVar x y =
      (n : ℝ) * B.avgVarDeg * B.jointProb x y := by
  rw [mul_assoc ((n : ℝ) * B.avgVarDeg), B.varEdgeMarginal_mul_condCheckGivenVar x hy]

/-- Variable-side edge count identity:
$n x p_X(x) \Pr(Y_e = y \mid X_e = x) = n \mathbf{E}[X] \Pr(X_e = x, Y_e = y)$. -/
theorem stubCount_varNodeDist_eq_jointProb (B : BivariateEdgeEnsemble) (n : ℕ)
    {x y : ℕ} (hx : x ∈ B.varDegs) (hy : y ∈ B.checkDegs) :
    (n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
      (n : ℝ) * B.avgVarDeg * B.jointProb x y :=
  (B.stubCount_varNodeDist_eq_varEdgeMarginal n hx y).trans
    (B.stubCount_varEdgeMarginal_eq_jointProb n x hy)

/-- Third identity in the stub-conservation chain under $n \mathbf{E}[X] = m \mathbf{E}[Y]$:
$n \mathbf{E}[X] \Pr(X_e = x, Y_e = y) = m \mathbf{E}[Y] p_{Y_e}(y) \Pr(X_e = x \mid Y_e = y)$. -/
theorem stubCount_jointProb_eq_checkEdgeMarginal (B : BivariateEdgeEnsemble) {n m : ℕ}
    (hbal : (n : ℝ) * B.avgVarDeg = (m : ℝ) * B.avgCheckDeg) {x : ℕ} (hx : x ∈ B.varDegs) (y : ℕ) :
    (n : ℝ) * B.avgVarDeg * B.jointProb x y =
      (m : ℝ) * B.avgCheckDeg * B.checkEdgeMarginal y * B.condVarGivenCheck x y := by
  rw [hbal, mul_assoc ((m : ℝ) * B.avgCheckDeg), B.checkEdgeMarginal_mul_condVarGivenCheck hx y]

/-- Fourth identity in the bivariate stub-conservation chain:
$m \mathbf{E}[Y] p_{Y_e}(y) \Pr(X_e = x \mid Y_e = y) = m y p_Y(y) \Pr(X_e = x \mid Y_e = y)$. -/
theorem stubCount_checkEdgeMarginal_eq_checkNodeDist (B : BivariateEdgeEnsemble) (m x : ℕ)
    {y : ℕ} (hy : y ∈ B.checkDegs) :
    (m : ℝ) * B.avgCheckDeg * B.checkEdgeMarginal y * B.condVarGivenCheck x y =
      (m : ℝ) * (y : ℝ) * B.checkNodeDist y * B.condVarGivenCheck x y := by
  rw [mul_assoc (m : ℝ) B.avgCheckDeg, ← B.mul_checkNodeDist_eq hy]; ring

/-- Combined endpoint stub-conservation identity under $n \mathbf{E}[X] = m \mathbf{E}[Y]$. -/
theorem stubConservation_eq (B : BivariateEdgeEnsemble) {n m : ℕ}
    (hbal : (n : ℝ) * B.avgVarDeg = (m : ℝ) * B.avgCheckDeg)
    {x y : ℕ} (hx : x ∈ B.varDegs) (hy : y ∈ B.checkDegs) :
    (n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
      (m : ℝ) * (y : ℝ) * B.checkNodeDist y * B.condVarGivenCheck x y :=
  (B.stubCount_varNodeDist_eq_jointProb n hx hy).trans <|
    (B.stubCount_jointProb_eq_checkEdgeMarginal hbal hx y).trans
      (B.stubCount_checkEdgeMarginal_eq_checkNodeDist m x hy)

/-- Full four-step stub-conservation chain and endpoint equality under $n / m = G$ ($m > 0$). -/
theorem stubConservation_of_normalizedLoad (B : BivariateEdgeEnsemble) {n m : ℕ}
    (hm : 0 < m) (hload : (n : ℝ) / (m : ℝ) = B.normalizedLoad)
    {x y : ℕ} (hx : x ∈ B.varDegs) (hy : y ∈ B.checkDegs) :
    ((n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
        (n : ℝ) * B.avgVarDeg * B.varEdgeMarginal x * B.condCheckGivenVar x y) ∧
      ((n : ℝ) * B.avgVarDeg * B.varEdgeMarginal x * B.condCheckGivenVar x y =
        (n : ℝ) * B.avgVarDeg * B.jointProb x y) ∧
      ((n : ℝ) * B.avgVarDeg * B.jointProb x y =
        (m : ℝ) * B.avgCheckDeg * B.checkEdgeMarginal y * B.condVarGivenCheck x y) ∧
      ((m : ℝ) * B.avgCheckDeg * B.checkEdgeMarginal y * B.condVarGivenCheck x y =
        (m : ℝ) * (y : ℝ) * B.checkNodeDist y * B.condVarGivenCheck x y) ∧
      ((n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
        (m : ℝ) * (y : ℝ) * B.checkNodeDist y * B.condVarGivenCheck x y) := by
  have hbal := (B.div_eq_normalizedLoad_iff_stubBalance hm).mp hload
  exact ⟨B.stubCount_varNodeDist_eq_varEdgeMarginal n hx y,
    B.stubCount_varEdgeMarginal_eq_jointProb n x hy,
    B.stubCount_jointProb_eq_checkEdgeMarginal hbal hx y,
    B.stubCount_checkEdgeMarginal_eq_checkNodeDist m x hy, B.stubConservation_eq hbal hx hy⟩

/-! ### 3. Finite Multi-Edge-Type Tanner Graph Realization -/

private lemma sum_varStub_condCheckGivenVar (B : BivariateEdgeEnsemble) (n : ℕ)
    {x : ℕ} (hx : x ∈ B.varDegs) :
    ∑ y ∈ B.checkDegs, (n : ℝ) * (x : ℝ) * B.varNodeDist x * B.condCheckGivenVar x y =
      (n : ℝ) * (x : ℝ) * B.varNodeDist x := by
  rw [← Finset.mul_sum]
  rcases eq_or_lt_of_le (B.varEdgeMarginal_nonneg x) with h0 | hpos
  · rw [B.varNodeDist_of_mem hx, ← h0]; simp
  · rw [B.sum_condCheckGivenVar hpos, mul_one]

private lemma sum_checkStub_condVarGivenCheck (B : BivariateEdgeEnsemble) (m : ℕ)
    {y : ℕ} (hy : y ∈ B.checkDegs) :
    ∑ x ∈ B.varDegs, (m : ℝ) * (y : ℝ) * B.checkNodeDist y * B.condVarGivenCheck x y =
      (m : ℝ) * (y : ℝ) * B.checkNodeDist y := by
  rw [← Finset.mul_sum]
  rcases eq_or_lt_of_le (B.checkEdgeMarginal_nonneg y) with h0 | hpos
  · rw [B.checkNodeDist_of_mem hy, ← h0]; simp
  · rw [B.sum_condVarGivenCheck hpos, mul_one]

/-- Integer variable-class stub conservation derived from the bivariate stub-conservation chain. -/
theorem generalVarStubs_eq (B : BivariateEdgeEnsemble) {kv kc : ℕ}
    (varClassDeg : Fin kv ↪ ℕ) (checkClassDeg : Fin kc ↪ ℕ)
    (hVarRange : Finset.univ.map varClassDeg = B.varDegs)
    (hCheckRange : Finset.univ.map checkClassDeg = B.checkDegs)
    (varClassCount : Fin kv → ℕ) (edgeCounts : Fin kv → Fin kc → ℕ)
    (hVarCount : ∀ a, (varClassCount a : ℝ) =
      ((∑ a', varClassCount a' : ℕ) : ℝ) * B.varNodeDist (varClassDeg a))
    (hEdgeCount : ∀ a b, (edgeCounts a b : ℝ) = ((∑ a', varClassCount a' : ℕ) : ℝ) *
      B.avgVarDeg * B.jointProb (varClassDeg a) (checkClassDeg b)) :
    ∀ a : Fin kv, ∑ b : Fin kc, edgeCounts a b = varClassCount a * varClassDeg a := fun a ↦ by
  have ha : varClassDeg a ∈ B.varDegs := hVarRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a)
  exact_mod_cast (show (∑ b : Fin kc, (edgeCounts a b : ℝ)) =
      (varClassCount a : ℝ) * varClassDeg a by
    have hterm : ∀ b : Fin kc, (edgeCounts a b : ℝ) = ((∑ a', varClassCount a' : ℕ) : ℝ) *
        (varClassDeg a : ℝ) * B.varNodeDist (varClassDeg a) *
        B.condCheckGivenVar (varClassDeg a) (checkClassDeg b) := fun b ↦ by
      rw [hEdgeCount a b, ← B.stubCount_varNodeDist_eq_jointProb _ ha
        (hCheckRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ b))]
    simp_rw [hterm]
    rw [← Finset.sum_map Finset.univ checkClassDeg (fun y ↦ ((∑ a', varClassCount a' : ℕ) : ℝ) *
      (varClassDeg a : ℝ) * B.varNodeDist (varClassDeg a) * B.condCheckGivenVar (varClassDeg a) y),
      hCheckRange, B.sum_varStub_condCheckGivenVar _ ha, hVarCount a]; ring)

/-- Integer check-class stub conservation derived from the bivariate stub-conservation chain. -/
theorem generalCheckStubs_eq (B : BivariateEdgeEnsemble) {kv kc : ℕ}
    (varClassDeg : Fin kv ↪ ℕ) (checkClassDeg : Fin kc ↪ ℕ)
    (hVarRange : Finset.univ.map varClassDeg = B.varDegs)
    (hCheckRange : Finset.univ.map checkClassDeg = B.checkDegs)
    (varClassCount : Fin kv → ℕ) (checkClassCount : Fin kc → ℕ) (edgeCounts : Fin kv → Fin kc → ℕ)
    (hCheckCount : ∀ b, (checkClassCount b : ℝ) =
      ((∑ b', checkClassCount b' : ℕ) : ℝ) * B.checkNodeDist (checkClassDeg b))
    (hEdgeCount : ∀ a b, (edgeCounts a b : ℝ) = ((∑ a', varClassCount a' : ℕ) : ℝ) *
      B.avgVarDeg * B.jointProb (varClassDeg a) (checkClassDeg b))
    (hbal : ((∑ a, varClassCount a : ℕ) : ℝ) * B.avgVarDeg =
      ((∑ b, checkClassCount b : ℕ) : ℝ) * B.avgCheckDeg) :
    ∀ b : Fin kc, ∑ a : Fin kv, edgeCounts a b = checkClassCount b * checkClassDeg b := fun b ↦ by
  have hb : checkClassDeg b ∈ B.checkDegs :=
    hCheckRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ b)
  exact_mod_cast (show (∑ a : Fin kv, (edgeCounts a b : ℝ)) =
      (checkClassCount b : ℝ) * checkClassDeg b by
    have hterm : ∀ a : Fin kv, (edgeCounts a b : ℝ) = ((∑ b', checkClassCount b' : ℕ) : ℝ) *
        (checkClassDeg b : ℝ) * B.checkNodeDist (checkClassDeg b) *
        B.condVarGivenCheck (varClassDeg a) (checkClassDeg b) := fun a ↦ by
      rw [hEdgeCount a b, B.stubCount_jointProb_eq_checkEdgeMarginal hbal
        (hVarRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a)),
        B.stubCount_checkEdgeMarginal_eq_checkNodeDist _ _ hb]
    simp_rw [hterm]
    rw [← Finset.sum_map Finset.univ varClassDeg (fun x ↦ ((∑ b', checkClassCount b' : ℕ) : ℝ) *
      (checkClassDeg b : ℝ) * B.checkNodeDist (checkClassDeg b) *
      B.condVarGivenCheck x (checkClassDeg b)),
      hVarRange, B.sum_checkStub_condVarGivenCheck _ hb, hCheckCount b]; ring)

section GeneralRealization

variable (B : BivariateEdgeEnsemble) {kv kc : ℕ}
  (varClassDeg : Fin kv ↪ ℕ) (checkClassDeg : Fin kc ↪ ℕ)
  (hVarRange : Finset.univ.map varClassDeg = B.varDegs)
  (hCheckRange : Finset.univ.map checkClassDeg = B.checkDegs)
  (varClassCount : Fin kv → ℕ) (checkClassCount : Fin kc → ℕ) (edgeCounts : Fin kv → Fin kc → ℕ)
  (hVarCount : ∀ a, (varClassCount a : ℝ) =
    ((∑ a', varClassCount a' : ℕ) : ℝ) * B.varNodeDist (varClassDeg a))
  (hCheckCount : ∀ b, (checkClassCount b : ℝ) =
    ((∑ b', checkClassCount b' : ℕ) : ℝ) * B.checkNodeDist (checkClassDeg b))
  (hEdgeCount : ∀ a b, (edgeCounts a b : ℝ) = ((∑ a', varClassCount a' : ℕ) : ℝ) *
    B.avgVarDeg * B.jointProb (varClassDeg a) (checkClassDeg b))
  (hbal : ((∑ a, varClassCount a : ℕ) : ℝ) * B.avgVarDeg =
    ((∑ b, checkClassCount b : ℕ) : ℝ) * B.avgCheckDeg)

/-- Finite multi-edge-type `TannerBipartiteGraph` realizing a `BivariateEdgeEnsemble`. -/
noncomputable def generalTannerGraph (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b))) :
    TannerBipartiteGraph (∑ a, varClassCount a) (∑ b, checkClassCount b) :=
  TannerBipartiteGraph.ofEdgeCountMatrix varClassDeg varClassCount checkClassDeg checkClassCount
    edgeCounts (B.generalVarStubs_eq varClassDeg checkClassDeg hVarRange hCheckRange
      varClassCount edgeCounts hVarCount hEdgeCount)
    (B.generalCheckStubs_eq varClassDeg checkClassDeg hVarRange hCheckRange
      varClassCount checkClassCount edgeCounts hCheckCount hEdgeCount hbal) typePerm

local notation "TG" => (B.generalTannerGraph varClassDeg checkClassDeg hVarRange hCheckRange
  varClassCount checkClassCount edgeCounts hVarCount hCheckCount hEdgeCount hbal)

/-- Definitional unfolding of `BivariateEdgeEnsemble.generalTannerGraph`. -/
lemma generalTannerGraph_def (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b))) :
    (TG) typePerm = TannerBipartiteGraph.ofEdgeCountMatrix varClassDeg varClassCount checkClassDeg
      checkClassCount edgeCounts (B.generalVarStubs_eq varClassDeg checkClassDeg hVarRange
        hCheckRange varClassCount edgeCounts hVarCount hEdgeCount)
      (B.generalCheckStubs_eq varClassDeg checkClassDeg hVarRange hCheckRange
        varClassCount checkClassCount edgeCounts hCheckCount hEdgeCount hbal) typePerm := by rfl

/-- Exact edge-endpoint degree multiplicity on `generalTannerGraph` for any `typePerm`. -/
theorem edgeDegCount_generalTannerGraph (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b)))
    (x y : ℕ) :
    (((TG) typePerm).edgeDegCount x y : ℝ) =
      ((∑ a, varClassCount a : ℕ) : ℝ) * B.avgVarDeg * B.jointProb x y := by
  classical
  rw [generalTannerGraph_def, TannerBipartiteGraph.edgeDegCount_ofEdgeCountMatrix]; push_cast
  by_cases hxy : x ∈ B.varDegs ∧ y ∈ B.checkDegs
  · rcases hxy with ⟨hx, hy⟩
    rw [← hVarRange, Finset.mem_map] at hx; obtain ⟨a₀, _, rfl⟩ := hx
    rw [← hCheckRange, Finset.mem_map] at hy; obtain ⟨b₀, _, rfl⟩ := hy
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single b₀]
      · simp [hEdgeCount a₀ b₀]
      · exact fun b _ hb ↦ by simp [hb]
      · exact fun hb₀ ↦ absurd (Finset.mem_univ b₀) hb₀
    · exact fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · exact fun ha₀ ↦ absurd (Finset.mem_univ a₀) ha₀
  · rw [not_and_or] at hxy; rw [B.jointProb_support x y hxy, mul_zero]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hab
    · exact False.elim <| hxy.elim
        (fun hx ↦ hx (hab.1 ▸ hVarRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a)))
        (fun hy ↦ hy (hab.2 ▸ hCheckRange ▸ Finset.mem_map_of_mem _ (Finset.mem_univ b)))
    · rfl

/-- Exact recovery of `B.jointProb x y` on `generalTannerGraph` for every matching `typePerm`. -/
theorem edgeDegProb_generalTannerGraph (hn : 0 < ∑ a, varClassCount a)
    (typePerm : ∀ a b, Equiv.Perm (Fin (edgeCounts a b))) (x y : ℕ) :
    (((TG) typePerm).edgeDegCount x y : ℝ) /
      (((∑ a, varClassCount a : ℕ) : ℝ) * B.avgVarDeg) = B.jointProb x y := by
  rw [B.edgeDegCount_generalTannerGraph varClassDeg checkClassDeg hVarRange hCheckRange
    varClassCount checkClassCount edgeCounts hVarCount hCheckCount hEdgeCount hbal typePerm x y,
    mul_div_cancel_left₀ _ (mul_pos (Nat.cast_pos.mpr hn) B.avgVarDeg_pos).ne']

/-- Uniform configuration-model ensemble average of the empirical edge-degree fraction over all
per-edge-type stub permutations `typePerm` equals `B.jointProb x y`. -/
theorem avg_edgeDegProb_generalTannerGraph (hn : 0 < ∑ a, varClassCount a) (x y : ℕ) :
    (∑ typePerm : (∀ a b, Equiv.Perm (Fin (edgeCounts a b))),
      (((TG) typePerm).edgeDegCount x y : ℝ) / (((∑ a, varClassCount a : ℕ) : ℝ) * B.avgVarDeg)) /
      (Fintype.card (∀ a b, Equiv.Perm (Fin (edgeCounts a b))) : ℝ) = B.jointProb x y := by
  classical
  simp_rw [B.edgeDegProb_generalTannerGraph varClassDeg checkClassDeg hVarRange hCheckRange
    varClassCount checkClassCount edgeCounts hVarCount hCheckCount hEdgeCount hbal hn _ x y]
  have hne : Nonempty (∀ a b, Equiv.Perm (Fin (edgeCounts a b))) := ⟨fun _ _ ↦ Equiv.refl _⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end GeneralRealization

end BivariateEdgeEnsemble

/-! ### 4. Parametric Two-Degree General Construction -/

/-- Equivalence of $0 \le p_2 \le 1 / 2 \wedge 0 \le p_1 \le 1 - 2 p_2$ with the minimal bounds. -/
theorem twoDegree_paramRange_iff (p₁ p₂ : ℝ) :
    (0 ≤ p₂ ∧ p₂ ≤ 1 / 2 ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 - 2 * p₂) ↔ (0 ≤ p₂ ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 - 2 * p₂) :=
  ⟨fun ⟨hp₂0, _, hp₁0, hp₁1⟩ ↦ ⟨hp₂0, hp₁0, hp₁1⟩,
    fun ⟨hp₂0, hp₁0, hp₁1⟩ ↦ ⟨hp₂0, by linarith, hp₁0, hp₁1⟩⟩

private lemma mul_ne_mul_of_pos_of_ne {d₁ d₂ G : ℕ} (hG : 0 < G) (hne : d₁ ≠ d₂) :
    G * d₁ ≠ G * d₂ := fun h ↦ hne (Nat.mul_left_cancel hG h)

section TwoDegree

variable (d₁ d₂ G : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) (hG : 0 < G)
  (p₁ p₂ : ℝ) (hp₂0 : 0 ≤ p₂) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1 - 2 * p₂)

/-- Parametric two-degree `BivariateEdgeEnsemble` on `{d₁, d₂}` and `{G * d₁, G * d₂}` with
joint probabilities `p₁`, `p₂`, `p₂`, and `1 - p₁ - 2 * p₂`. -/
noncomputable def twoDegreeGeneralEnsemble : BivariateEdgeEnsemble where
  varDegs := {d₁, d₂}
  checkDegs := {G * d₁, G * d₂}
  jointProb := fun x y ↦
    if x = d₁ ∧ y = G * d₁ then p₁ else if x = d₁ ∧ y = G * d₂ then p₂
    else if x = d₂ ∧ y = G * d₁ then p₂ else if x = d₂ ∧ y = G * d₂ then 1 - p₁ - 2 * p₂ else 0
  varDegs_pos := fun x hx ↦ (Finset.mem_insert.mp hx).elim (· ▸ hd₁)
    (fun h ↦ Finset.mem_singleton.mp h ▸ hd₂)
  checkDegs_pos := fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ Nat.mul_pos hG hd₁)
    (fun h ↦ Finset.mem_singleton.mp h ▸ Nat.mul_pos hG hd₂)
  jointProb_nonneg := fun _ _ ↦ by split_ifs <;> linarith
  jointProb_support := fun x y hxy ↦ by
    rcases hxy with hx | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; simp [hy.1, hy.2]
  sum_jointProb := by
    have hGne := mul_ne_mul_of_pos_of_ne hG hne
    rw [Finset.sum_pair hne, Finset.sum_pair hGne, Finset.sum_pair hGne]
    simp only [and_self, ↓reduceIte, hGne.symm, and_false, hne.symm, false_and]; ring

local notation "E₂" => (twoDegreeGeneralEnsemble d₁ d₂ G hd₁ hd₂ hne hG p₁ p₂ hp₂0 hp₁0 hp₁1)

/-- Variable-degree support `{d₁, d₂}` of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_varDegs : (E₂).varDegs = {d₁, d₂} := by rfl

/-- Check-degree support `{G * d₁, G * d₂}` of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_checkDegs :
    (E₂).checkDegs = {G * d₁, G * d₂} := by rfl

/-- Pointwise formula for `jointProb` of `twoDegreeGeneralEnsemble` at arbitrary `(x, y)`. -/
theorem twoDegreeGeneralEnsemble_jointProb_eq (x y : ℕ) :
    (E₂).jointProb x y =
      if x = d₁ ∧ y = G * d₁ then p₁ else if x = d₁ ∧ y = G * d₂ then p₂
      else if x = d₂ ∧ y = G * d₁ then p₂ else if x = d₂ ∧ y = G * d₂ then 1 - p₁ - 2 * p₂
      else 0 := by rfl

/-- Evaluation of `jointProb` of `twoDegreeGeneralEnsemble` at `(d₁, G * d₁)`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_jointProb_left_left :
    (E₂).jointProb d₁ (G * d₁) = p₁ := by simp [twoDegreeGeneralEnsemble_jointProb_eq]

/-- Evaluation of `jointProb` of `twoDegreeGeneralEnsemble` at `(d₁, G * d₂)`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_jointProb_left_right :
    (E₂).jointProb d₁ (G * d₂) = p₂ := by
  simp [twoDegreeGeneralEnsemble_jointProb_eq, (mul_ne_mul_of_pos_of_ne hG hne).symm]

/-- Evaluation of `jointProb` of `twoDegreeGeneralEnsemble` at `(d₂, G * d₁)`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_jointProb_right_left :
    (E₂).jointProb d₂ (G * d₁) = p₂ := by simp [twoDegreeGeneralEnsemble_jointProb_eq, hne.symm]

/-- Evaluation of `jointProb` of `twoDegreeGeneralEnsemble` at `(d₂, G * d₂)`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_jointProb_right_right :
    (E₂).jointProb d₂ (G * d₂) = 1 - p₁ - 2 * p₂ := by
  simp [twoDegreeGeneralEnsemble_jointProb_eq, hne.symm, (mul_ne_mul_of_pos_of_ne hG hne).symm]

/-- Variable-end marginal of `twoDegreeGeneralEnsemble` at `d₁` equals `p₁ + p₂`. -/
theorem twoDegreeGeneralEnsemble_varEdgeMarginal_left : (E₂).varEdgeMarginal d₁ = p₁ + p₂ := by
  rw [BivariateEdgeEnsemble.varEdgeMarginal_apply, twoDegreeGeneralEnsemble_checkDegs,
    Finset.sum_pair (mul_ne_mul_of_pos_of_ne hG hne), twoDegreeGeneralEnsemble_jointProb_left_left,
    twoDegreeGeneralEnsemble_jointProb_left_right]

/-- Variable-end marginal of `twoDegreeGeneralEnsemble` at `d₂` equals `1 - p₁ - p₂`. -/
theorem twoDegreeGeneralEnsemble_varEdgeMarginal_right : (E₂).varEdgeMarginal d₂ = 1 - p₁ - p₂ := by
  rw [BivariateEdgeEnsemble.varEdgeMarginal_apply, twoDegreeGeneralEnsemble_checkDegs,
    Finset.sum_pair (mul_ne_mul_of_pos_of_ne hG hne), twoDegreeGeneralEnsemble_jointProb_right_left,
    twoDegreeGeneralEnsemble_jointProb_right_right]; ring

/-- Check-end marginal of `twoDegreeGeneralEnsemble` at `G * d₁` equals `p₁ + p₂`. -/
theorem twoDegreeGeneralEnsemble_checkEdgeMarginal_left :
    (E₂).checkEdgeMarginal (G * d₁) = p₁ + p₂ := by
  rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply, twoDegreeGeneralEnsemble_varDegs,
    Finset.sum_pair hne, twoDegreeGeneralEnsemble_jointProb_left_left,
    twoDegreeGeneralEnsemble_jointProb_right_left]

/-- Check-end marginal of `twoDegreeGeneralEnsemble` at `G * d₂` equals `1 - p₁ - p₂`. -/
theorem twoDegreeGeneralEnsemble_checkEdgeMarginal_right :
    (E₂).checkEdgeMarginal (G * d₂) = 1 - p₁ - p₂ := by
  rw [BivariateEdgeEnsemble.checkEdgeMarginal_apply, twoDegreeGeneralEnsemble_varDegs,
    Finset.sum_pair hne, twoDegreeGeneralEnsemble_jointProb_left_right,
    twoDegreeGeneralEnsemble_jointProb_right_right]; ring

/-- Inverse average variable-node degree of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_invAvgVarDeg :
    (E₂).invAvgVarDeg = (p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ) := by
  rw [BivariateEdgeEnsemble.invAvgVarDeg_def, twoDegreeGeneralEnsemble_varDegs, Finset.sum_pair hne,
    twoDegreeGeneralEnsemble_varEdgeMarginal_left, twoDegreeGeneralEnsemble_varEdgeMarginal_right]

/-- Average variable-node degree of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_avgVarDeg :
    (E₂).avgVarDeg = 1 / ((p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ)) := by
  rw [BivariateEdgeEnsemble.avgVarDeg_def, twoDegreeGeneralEnsemble_invAvgVarDeg]

/-- Inverse average check-node degree of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_invAvgCheckDeg :
    (E₂).invAvgCheckDeg =
      (p₁ + p₂) / ((G * d₁ : ℕ) : ℝ) + (1 - p₁ - p₂) / ((G * d₂ : ℕ) : ℝ) := by
  rw [BivariateEdgeEnsemble.invAvgCheckDeg_def, twoDegreeGeneralEnsemble_checkDegs,
    Finset.sum_pair (mul_ne_mul_of_pos_of_ne hG hne),
    twoDegreeGeneralEnsemble_checkEdgeMarginal_left,
    twoDegreeGeneralEnsemble_checkEdgeMarginal_right]

/-- Average check-node degree of `twoDegreeGeneralEnsemble`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_avgCheckDeg :
    (E₂).avgCheckDeg =
      1 / ((p₁ + p₂) / ((G * d₁ : ℕ) : ℝ) + (1 - p₁ - p₂) / ((G * d₂ : ℕ) : ℝ)) := by
  rw [BivariateEdgeEnsemble.avgCheckDeg_def, twoDegreeGeneralEnsemble_invAvgCheckDeg]

private lemma twoDegreeGeneralEnsemble_invAvgCheckDeg_eq_div :
    (E₂).invAvgCheckDeg = (E₂).invAvgVarDeg / (G : ℝ) := by
  rw [twoDegreeGeneralEnsemble_invAvgCheckDeg, twoDegreeGeneralEnsemble_invAvgVarDeg]
  push_cast; ring

/-- Scaling relation $\mathbf{E}[Y] = G\, \mathbf{E}[X]$ for `twoDegreeGeneralEnsemble`. -/
theorem twoDegreeGeneralEnsemble_avgCheckDeg_eq_mul :
    (E₂).avgCheckDeg = (G : ℝ) * (E₂).avgVarDeg := by
  rw [BivariateEdgeEnsemble.avgCheckDeg_def, BivariateEdgeEnsemble.avgVarDeg_def,
    twoDegreeGeneralEnsemble_invAvgCheckDeg_eq_div]
  field_simp [(Nat.cast_pos.mpr hG).ne', (E₂).invAvgVarDeg_pos.ne']

/-- Induced normalized load of `twoDegreeGeneralEnsemble` equals `G`. -/
@[simp, grind =] theorem twoDegreeGeneralEnsemble_normalizedLoad :
    (E₂).normalizedLoad = (G : ℝ) := by
  rw [BivariateEdgeEnsemble.normalizedLoad_def, twoDegreeGeneralEnsemble_avgCheckDeg_eq_mul,
    mul_div_cancel_right₀ _ (E₂).avgVarDeg_pos.ne']

/-- Induced variable-node degree probability of `twoDegreeGeneralEnsemble` at `d₁`. -/
theorem twoDegreeGeneralEnsemble_varNodeDist_left :
    (E₂).varNodeDist d₁ =
      ((p₁ + p₂) / (d₁ : ℝ)) / ((p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ)) := by
  rw [(E₂).varNodeDist_of_mem (by simp), twoDegreeGeneralEnsemble_varEdgeMarginal_left,
    twoDegreeGeneralEnsemble_invAvgVarDeg]

/-- Induced variable-node degree probability of `twoDegreeGeneralEnsemble` at `d₂`. -/
theorem twoDegreeGeneralEnsemble_varNodeDist_right :
    (E₂).varNodeDist d₂ =
      ((1 - p₁ - p₂) / (d₂ : ℝ)) / ((p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ)) := by
  rw [(E₂).varNodeDist_of_mem (by simp), twoDegreeGeneralEnsemble_varEdgeMarginal_right,
    twoDegreeGeneralEnsemble_invAvgVarDeg]

/-- Induced check-node degree probability of `twoDegreeGeneralEnsemble` at `G * d₁` equals
`varNodeDist d₁` and admits the same closed form. -/
theorem twoDegreeGeneralEnsemble_checkNodeDist_left :
    (E₂).checkNodeDist (G * d₁) = (E₂).varNodeDist d₁ ∧
      (E₂).checkNodeDist (G * d₁) =
        ((p₁ + p₂) / (d₁ : ℝ)) / ((p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ)) := by
  have heq : (E₂).checkNodeDist (G * d₁) = (E₂).varNodeDist d₁ := by
    rw [(E₂).checkNodeDist_of_mem (by simp), (E₂).varNodeDist_of_mem (by simp),
      twoDegreeGeneralEnsemble_checkEdgeMarginal_left,
      twoDegreeGeneralEnsemble_varEdgeMarginal_left, twoDegreeGeneralEnsemble_invAvgCheckDeg_eq_div,
      Nat.cast_mul, mul_comm (G : ℝ), div_mul_eq_div_div,
      div_div_div_cancel_right₀ (Nat.cast_pos.mpr hG).ne']
  exact ⟨heq, heq.trans (twoDegreeGeneralEnsemble_varNodeDist_left _ _ _ _ _ _ _ _ _ _ _ _)⟩

/-- Induced check-node degree probability of `twoDegreeGeneralEnsemble` at `G * d₂` equals
`varNodeDist d₂` and admits the same closed form. -/
theorem twoDegreeGeneralEnsemble_checkNodeDist_right :
    (E₂).checkNodeDist (G * d₂) = (E₂).varNodeDist d₂ ∧
      (E₂).checkNodeDist (G * d₂) =
        ((1 - p₁ - p₂) / (d₂ : ℝ)) / ((p₁ + p₂) / (d₁ : ℝ) + (1 - p₁ - p₂) / (d₂ : ℝ)) := by
  have heq : (E₂).checkNodeDist (G * d₂) = (E₂).varNodeDist d₂ := by
    rw [(E₂).checkNodeDist_of_mem (by simp), (E₂).varNodeDist_of_mem (by simp),
      twoDegreeGeneralEnsemble_checkEdgeMarginal_right,
      twoDegreeGeneralEnsemble_varEdgeMarginal_right,
      twoDegreeGeneralEnsemble_invAvgCheckDeg_eq_div, Nat.cast_mul, mul_comm (G : ℝ),
      div_mul_eq_div_div, div_div_div_cancel_right₀ (Nat.cast_pos.mpr hG).ne']
  exact ⟨heq, heq.trans (twoDegreeGeneralEnsemble_varNodeDist_right _ _ _ _ _ _ _ _ _ _ _ _)⟩

/-- Closed-form conditional probabilities $\Pr(Y_e \mid X_e)$ and row normalizations for
`twoDegreeGeneralEnsemble` when both variable-end marginals are positive (`0 < p₁ + p₂ < 1`). -/
theorem twoDegreeGeneralEnsemble_condCheckGivenVar
    (hsum_pos : 0 < p₁ + p₂) (hsum_lt : p₁ + p₂ < 1) :
    (E₂).condCheckGivenVar d₂ (G * d₂) = (1 - p₁ - 2 * p₂) / (1 - p₁ - p₂) ∧
      (E₂).condCheckGivenVar d₁ (G * d₂) = p₂ / (p₁ + p₂) ∧
      (E₂).condCheckGivenVar d₂ (G * d₁) = p₂ / (1 - p₁ - p₂) ∧
      (E₂).condCheckGivenVar d₁ (G * d₁) = p₁ / (p₁ + p₂) ∧
      ∑ y ∈ (E₂).checkDegs, (E₂).condCheckGivenVar d₁ y = 1 ∧
      ∑ y ∈ (E₂).checkDegs, (E₂).condCheckGivenVar d₂ y = 1 :=
  ⟨by rw [BivariateEdgeEnsemble.condCheckGivenVar_apply,
        twoDegreeGeneralEnsemble_varEdgeMarginal_right]; simp,
    by rw [BivariateEdgeEnsemble.condCheckGivenVar_apply,
        twoDegreeGeneralEnsemble_varEdgeMarginal_left]; simp,
    by rw [BivariateEdgeEnsemble.condCheckGivenVar_apply,
        twoDegreeGeneralEnsemble_varEdgeMarginal_right]; simp,
    by rw [BivariateEdgeEnsemble.condCheckGivenVar_apply,
        twoDegreeGeneralEnsemble_varEdgeMarginal_left]; simp,
    (E₂).sum_condCheckGivenVar (by rwa [twoDegreeGeneralEnsemble_varEdgeMarginal_left]),
    (E₂).sum_condCheckGivenVar (by rw [twoDegreeGeneralEnsemble_varEdgeMarginal_right]; linarith)⟩

/-- Closed-form conditional probabilities $\Pr(X_e \mid Y_e)$ and column normalizations for
`twoDegreeGeneralEnsemble` when both check-end marginals are positive (`0 < p₁ + p₂ < 1`). -/
theorem twoDegreeGeneralEnsemble_condVarGivenCheck
    (hsum_pos : 0 < p₁ + p₂) (hsum_lt : p₁ + p₂ < 1) :
    (E₂).condVarGivenCheck d₂ (G * d₂) = (1 - p₁ - 2 * p₂) / (1 - p₁ - p₂) ∧
      (E₂).condVarGivenCheck d₂ (G * d₁) = p₂ / (p₁ + p₂) ∧
      (E₂).condVarGivenCheck d₁ (G * d₂) = p₂ / (1 - p₁ - p₂) ∧
      (E₂).condVarGivenCheck d₁ (G * d₁) = p₁ / (p₁ + p₂) ∧
      ∑ x ∈ (E₂).varDegs, (E₂).condVarGivenCheck x (G * d₁) = 1 ∧
      ∑ x ∈ (E₂).varDegs, (E₂).condVarGivenCheck x (G * d₂) = 1 :=
  ⟨by rw [BivariateEdgeEnsemble.condVarGivenCheck_apply,
        twoDegreeGeneralEnsemble_checkEdgeMarginal_right]; simp,
    by rw [BivariateEdgeEnsemble.condVarGivenCheck_apply,
        twoDegreeGeneralEnsemble_checkEdgeMarginal_left]; simp,
    by rw [BivariateEdgeEnsemble.condVarGivenCheck_apply,
        twoDegreeGeneralEnsemble_checkEdgeMarginal_right]; simp,
    by rw [BivariateEdgeEnsemble.condVarGivenCheck_apply,
        twoDegreeGeneralEnsemble_checkEdgeMarginal_left]; simp,
    (E₂).sum_condVarGivenCheck (by rwa [twoDegreeGeneralEnsemble_checkEdgeMarginal_left]),
    (E₂).sum_condVarGivenCheck (by rw [twoDegreeGeneralEnsemble_checkEdgeMarginal_right]; linarith)⟩

end TwoDegree

/-! ### 5. Specialization to the Two-Block Degree-Correlated Conditional Probabilities -/

/-- Parameter admissibility for $p_1 = (1 - q) / 4$, $p_2 = (1 + q) / 4$ when $q \in [0, 1]$. -/
theorem twoDegreeBlockParam_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ (1 + q) / 4 ∧ (1 + q) / 4 ≤ 1 / 2 ∧ 0 ≤ (1 - q) / 4 ∧
      (1 - q) / 4 ≤ 1 - 2 * ((1 + q) / 4) ∧
      0 < (1 - q) / 4 + (1 + q) / 4 ∧ (1 - q) / 4 + (1 + q) / 4 < 1 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Specializing `twoDegreeGeneralEnsemble` to $d_1 = 2 d$, $d_2 = d$, $p_1 = (1 - q) / 4$, and
$p_2 = (1 + q) / 4$ recovers the anti-diagonal two-block conditional probabilities. -/
theorem twoDegreeGeneralEnsemble_condCheckGivenVar_blockParam (d G : ℕ)
    (hd : 0 < d) (hG : 0 < G) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let hb := twoDegreeBlockParam_bounds hq0 hq1
    let B := twoDegreeGeneralEnsemble (2 * d) d G (by omega) hd (by omega) hG
      ((1 - q) / 4) ((1 + q) / 4) hb.1 hb.2.2.1 hb.2.2.2.1
    B.condCheckGivenVar (2 * d) (2 * G * d) = (1 - q) / 2 ∧
      B.condCheckGivenVar d (2 * G * d) = (1 + q) / 2 ∧
      B.condCheckGivenVar (2 * d) (G * d) = (1 + q) / 2 ∧
      B.condCheckGivenVar d (G * d) = (1 - q) / 2 := by
  dsimp only; have hb := twoDegreeBlockParam_bounds hq0 hq1
  obtain ⟨hrr, hlr, hrl, hll, -, -⟩ := twoDegreeGeneralEnsemble_condCheckGivenVar
    (2 * d) d G (by omega) hd (by omega) hG ((1 - q) / 4) ((1 + q) / 4)
    hb.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  rw [show 2 * G * d = G * (2 * d) by ring]
  exact ⟨by rw [hll]; ring, by rw [hrl]; ring, by rw [hlr]; ring, by rw [hrr]; ring⟩

/-! ### 6. Concrete Four-Edge-Type Finite Tanner Graph Realization -/

/-- Concrete two-degree general ensemble on `{4, 3}` and `{8, 6}` with $p_1 = p_2 = 1 / 6$. -/
noncomputable def twoDegreeSampleEnsemble : BivariateEdgeEnsemble :=
  twoDegreeGeneralEnsemble 4 3 2 (by decide) (by decide) (by decide) (by decide)
    (1 / 6) (1 / 6) (by norm_num) (by norm_num) (by norm_num)

/-- Variable-class degree enumeration `0 ↦ 4`, `1 ↦ 3` for `twoDegreeSampleEnsemble`. -/
def twoDegreeSampleVarDeg : Fin 2 ↪ ℕ :=
  ⟨fun a ↦ if a = 0 then 4 else 3, fun a₁ a₂ h ↦ by fin_cases a₁ <;> fin_cases a₂ <;> simp_all⟩

/-- Check-class degree enumeration `0 ↦ 8`, `1 ↦ 6` for `twoDegreeSampleEnsemble`. -/
def twoDegreeSampleCheckDeg : Fin 2 ↪ ℕ :=
  ⟨fun b ↦ if b = 0 then 8 else 6, fun b₁ b₂ h ↦ by fin_cases b₁ <;> fin_cases b₂ <;> simp_all⟩

/-- Variable-node class counts `6` (of degree `4`) and `16` (of degree `3`), totaling `n = 22`. -/
def twoDegreeSampleVarCount : Fin 2 → ℕ := fun a ↦ if a = 0 then 6 else 16

/-- Check-node class counts `3` (of degree `8`) and `8` (of degree `6`), totaling `m = 11`. -/
def twoDegreeSampleCheckCount : Fin 2 → ℕ := fun b ↦ if b = 0 then 3 else 8

/-- Four-edge-type counts (`12` each of `(4, 8)`, `(4, 6)`, `(3, 8)` and `36` of `(3, 6)`). -/
def twoDegreeSampleEdgeCounts : Fin 2 → Fin 2 → ℕ := fun a b ↦ if a = 1 ∧ b = 1 then 36 else 12

@[simp] private lemma twoDegreeSampleVarDeg_apply (a : Fin 2) :
    twoDegreeSampleVarDeg a = if a = 0 then 4 else 3 := rfl

@[simp] private lemma twoDegreeSampleCheckDeg_apply (b : Fin 2) :
    twoDegreeSampleCheckDeg b = if b = 0 then 8 else 6 := rfl

private lemma twoDegreeSampleVarDeg_range :
    Finset.univ.map twoDegreeSampleVarDeg = twoDegreeSampleEnsemble.varDegs := by
  ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, twoDegreeSampleEnsemble,
    twoDegreeGeneralEnsemble_varDegs, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨a, rfl⟩; fin_cases a <;> decide,
    by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

private lemma twoDegreeSampleCheckDeg_range :
    Finset.univ.map twoDegreeSampleCheckDeg = twoDegreeSampleEnsemble.checkDegs := by
  ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, twoDegreeSampleEnsemble,
    twoDegreeGeneralEnsemble_checkDegs, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨b, rfl⟩; fin_cases b <;> decide,
    by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

private lemma twoDegreeSample_avgVarDeg : twoDegreeSampleEnsemble.avgVarDeg = 36 / 11 := by
  rw [twoDegreeSampleEnsemble, twoDegreeGeneralEnsemble_avgVarDeg]; norm_num

private lemma twoDegreeSample_avgCheckDeg : twoDegreeSampleEnsemble.avgCheckDeg = 72 / 11 := by
  rw [twoDegreeSampleEnsemble, twoDegreeGeneralEnsemble_avgCheckDeg]; norm_num

private lemma twoDegreeSample_varCount_eq : ∀ a : Fin 2, (twoDegreeSampleVarCount a : ℝ) =
    ((∑ a', twoDegreeSampleVarCount a' : ℕ) : ℝ) *
      twoDegreeSampleEnsemble.varNodeDist (twoDegreeSampleVarDeg a) := by
  rw [show (∑ a' : Fin 2, twoDegreeSampleVarCount a') = 22 by decide]; intro a; fin_cases a
  · change ((6 : ℕ) : ℝ) = ((22 : ℕ) : ℝ) * twoDegreeSampleEnsemble.varNodeDist 4
    rw [twoDegreeSampleEnsemble, twoDegreeGeneralEnsemble_varNodeDist_left]; norm_num
  · change ((16 : ℕ) : ℝ) = ((22 : ℕ) : ℝ) * twoDegreeSampleEnsemble.varNodeDist 3
    rw [twoDegreeSampleEnsemble, twoDegreeGeneralEnsemble_varNodeDist_right]; norm_num

private lemma twoDegreeSample_checkCount_eq : ∀ b : Fin 2, (twoDegreeSampleCheckCount b : ℝ) =
    ((∑ b', twoDegreeSampleCheckCount b' : ℕ) : ℝ) *
      twoDegreeSampleEnsemble.checkNodeDist (twoDegreeSampleCheckDeg b) := by
  rw [show (∑ b' : Fin 2, twoDegreeSampleCheckCount b') = 11 by decide]; intro b; fin_cases b
  · change ((3 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) * twoDegreeSampleEnsemble.checkNodeDist (2 * 4)
    rw [twoDegreeSampleEnsemble,
      (twoDegreeGeneralEnsemble_checkNodeDist_left _ _ _ _ _ _ _ _ _ _ _ _).2]; norm_num
  · change ((8 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) * twoDegreeSampleEnsemble.checkNodeDist (2 * 3)
    rw [twoDegreeSampleEnsemble,
      (twoDegreeGeneralEnsemble_checkNodeDist_right _ _ _ _ _ _ _ _ _ _ _ _).2]; norm_num

private lemma twoDegreeSample_edgeCount_eq : ∀ a b : Fin 2, (twoDegreeSampleEdgeCounts a b : ℝ) =
    ((∑ a', twoDegreeSampleVarCount a' : ℕ) : ℝ) * twoDegreeSampleEnsemble.avgVarDeg *
      twoDegreeSampleEnsemble.jointProb (twoDegreeSampleVarDeg a) (twoDegreeSampleCheckDeg b) := by
  rw [show (∑ a' : Fin 2, twoDegreeSampleVarCount a') = 22 by decide, twoDegreeSample_avgVarDeg]
  intro a b; rw [twoDegreeSampleEnsemble, twoDegreeGeneralEnsemble_jointProb_eq]
  fin_cases a <;> fin_cases b <;> simp [twoDegreeSampleEdgeCounts] <;> norm_num

private lemma twoDegreeSample_stubBalance :
    ((∑ a, twoDegreeSampleVarCount a : ℕ) : ℝ) * twoDegreeSampleEnsemble.avgVarDeg =
      ((∑ b, twoDegreeSampleCheckCount b : ℕ) : ℝ) * twoDegreeSampleEnsemble.avgCheckDeg := by
  rw [show (∑ a : Fin 2, twoDegreeSampleVarCount a) = 22 by decide,
    show (∑ b : Fin 2, twoDegreeSampleCheckCount b) = 11 by decide,
    twoDegreeSample_avgVarDeg, twoDegreeSample_avgCheckDeg]; norm_num

/-- Concrete `(22, 11)` four-edge-type finite Tanner graph realizing `twoDegreeSampleEnsemble`
with 6 degree-`4` and 16 degree-`3` variable nodes, 3 degree-`8` and 8 degree-`6` check nodes. -/
noncomputable def twoDegreeSampleTannerGraph
    (typePerm : ∀ a b, Equiv.Perm (Fin (twoDegreeSampleEdgeCounts a b))) :
    TannerBipartiteGraph (∑ a, twoDegreeSampleVarCount a) (∑ b, twoDegreeSampleCheckCount b) :=
  twoDegreeSampleEnsemble.generalTannerGraph twoDegreeSampleVarDeg twoDegreeSampleCheckDeg
    twoDegreeSampleVarDeg_range twoDegreeSampleCheckDeg_range twoDegreeSampleVarCount
    twoDegreeSampleCheckCount twoDegreeSampleEdgeCounts twoDegreeSample_varCount_eq
    twoDegreeSample_checkCount_eq twoDegreeSample_edgeCount_eq twoDegreeSample_stubBalance typePerm

/-- For every `typePerm`, the empirical edge-type distribution on `twoDegreeSampleTannerGraph`
over its `72` edges equals `twoDegreeSampleEnsemble.jointProb`. -/
theorem twoDegreeSampleTannerGraph_edgeDegProb
    (typePerm : ∀ a b, Equiv.Perm (Fin (twoDegreeSampleEdgeCounts a b))) (x y : ℕ) :
    ((twoDegreeSampleTannerGraph typePerm).edgeDegCount x y : ℝ) / 72 =
      twoDegreeSampleEnsemble.jointProb x y := by
  rw [show (72 : ℝ) = ((∑ a, twoDegreeSampleVarCount a : ℕ) : ℝ) *
      twoDegreeSampleEnsemble.avgVarDeg by
    rw [show (∑ a : Fin 2, twoDegreeSampleVarCount a) = 22 by decide, twoDegreeSample_avgVarDeg]
    norm_num, twoDegreeSampleTannerGraph]
  exact twoDegreeSampleEnsemble.edgeDegProb_generalTannerGraph
    twoDegreeSampleVarDeg twoDegreeSampleCheckDeg twoDegreeSampleVarDeg_range
    twoDegreeSampleCheckDeg_range twoDegreeSampleVarCount twoDegreeSampleCheckCount
    twoDegreeSampleEdgeCounts twoDegreeSample_varCount_eq twoDegreeSample_checkCount_eq
    twoDegreeSample_edgeCount_eq twoDegreeSample_stubBalance (by decide) typePerm x y

/-- Every finite four-edge-type realization `twoDegreeSampleTannerGraph typePerm` defines a
binary LDPC code of dimension at least `11` over `ZMod 2` containing a non-zero codeword. -/
theorem twoDegreeSampleTannerGraph_exists_nonzero_codeword
    (typePerm : ∀ a b, Equiv.Perm (Fin (twoDegreeSampleEdgeCounts a b))) :
    11 ≤ Module.finrank (ZMod 2) (twoDegreeSampleTannerGraph typePerm).ldpcCode ∧
      ∃ x ∈ (twoDegreeSampleTannerGraph typePerm).ldpcCode, x ≠ 0 := by
  have hdim : 11 ≤ Module.finrank (ZMod 2) (twoDegreeSampleTannerGraph typePerm).ldpcCode :=
    (show 11 = (∑ a, twoDegreeSampleVarCount a) - (∑ b, twoDegreeSampleCheckCount b) by decide) ▸
      (twoDegreeSampleTannerGraph typePerm).sub_le_finrank_ldpcCode
  obtain ⟨⟨x, hx⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (lt_of_lt_of_le (by decide : 0 < 11) hdim)
  exact ⟨hdim, x, hx, fun h0 ↦ hne (Subtype.ext h0)⟩

end Papers.arxiv_2211_07085

end
