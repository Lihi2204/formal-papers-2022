module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.EqualizingStrategies
import Papers.arxiv_2204_02277.GeometricPreliminaries
import Papers.arxiv_2204_02277.MinimaxTheorem
import Papers.arxiv_2204_02277.SecurityLevels
import Papers.arxiv_2204_02277.StrategyDomination
import Papers.arxiv_2204_02277.StrategyPolytope

/-!
# Solution Method for Complex Matrix Games and Example 8.1 (`arXiv:2204.02277v1`)

This module formalizes Section 8 of Nick Dimou, *An Introduction to Complex Game Theory*
(`arXiv:2204.02277v1`), under standard Lean axioms:

- **Step 3**: equivalence of unconstrained linear systems,
  with argument bounds and equalizing systems, plus submatrix lifts.
- **Step 4**: inclusion of $(\tilde{P}), (\tilde{D})$ in $(P^*), (D^*)$, duality chain
  $\tilde{\eta} \le \eta = \theta \le \tilde{\theta}$, equivalence with the 4-block complex LCP
  $(M, q, \gamma)$, and Nash equilibrium extraction.
- **Example 8.1 & erratum counterexamples**: $\underline{h} = \frac{7-\sqrt{3}}{4} < 3 =
  \overline{h}$, weak domination of column $3$ by column $1$, exact reduced $2 \times 2$ solution
  with value $\frac{12}{5}$, and counterexamples showing the unguarded $2 \times 3$ lift fails
  both the elimination condition and the Nash condition ($v_A < \frac{12}{5}$).

## Main declarations

- **Step 3**:
  `Papers.arxiv_2204_02277.solvesComplexSystemI_star_iff_solvesUnconstrainedSystemI`,
  `Papers.arxiv_2204_02277.solvesComplexSystemII_iff_solvesUnconstrainedSystemII`,
  `Papers.arxiv_2204_02277.isComplexNashEquilibrium_star_of_solvesUnconstrainedSystems`,
  `Papers.arxiv_2204_02277.isComplexNashEquilibrium_insertNth_col_of_solvesUnconstrainedSystems`,
  `Papers.arxiv_2204_02277.isComplexNashEquilibrium_insertNth_row_of_solvesUnconstrainedSystems`
- **Step 4**: `Papers.arxiv_2204_02277.IsRelaxedPrimalFeasible.to_isPrimalConicFeasible`,
  `Papers.arxiv_2204_02277.IsRelaxedDualFeasible.to_isDualConicFeasible`,
  `Papers.arxiv_2204_02277.relaxed_duality_chain_of_pureLowerValue_pos`,
  `Papers.arxiv_2204_02277.isComplexLCPSolution_step4_iff`,
  `Papers.arxiv_2204_02277.isPrimalConicOptimal_and_isDualConicOptimal_of_step4LCP`,
  `Papers.arxiv_2204_02277.isComplexNashEquilibrium_of_step4LCP`
- **Example 8.1**: `Papers.arxiv_2204_02277.example81Matrix`,
  `Papers.arxiv_2204_02277.pureLowerValue_example81Matrix`,
  `Papers.arxiv_2204_02277.pureUpperValue_example81Matrix`,
  `Papers.arxiv_2204_02277.colWeaklyDominatedByCol_example81Matrix`,
  `Papers.arxiv_2204_02277.isComplexNashEquilibrium_example81Submatrix`,
  `Papers.arxiv_2204_02277.not_isComplexNashEquilibrium_example81Matrix`,
  `Papers.arxiv_2204_02277.gameValue_example81Matrix_lt`

## Source correspondence

- `main.tex` lines 1120–1141: Step 3 systems
  (–).
- `main.tex` lines 1142–1209: Step 4 relaxed conic problems
  $(\tilde{P}), (\tilde{D})$ and 4-block complex LCP.
- `main.tex` lines 1216–1260: Example 8.1.

## Formalization Notes

In `main.tex` lines 1255–1259 (Example 8.1), the paper claims that $(\overline{z^0}, w^0)$ from
the reduced $2 \times 2$ submatrix $A'$ yields a complex Nash equilibrium of the full $2 \times 3$
game $G_{\mathcal{C}}(A)$ with value $v_A = \frac{12}{5}$. In fact the elimination condition fails
on column $3$ ($\mathrm{Im}((z^0)^T A e^3) = 0 \neq \frac{4}{5} = \mathrm{Im}((z^0)^T A e^1)$),
player $II$ can deviate to $\eta_{1,3} \in S^3_{5\pi/12}$ for payoff
$\frac{29 - 4\sqrt{3}}{10} < \frac{12}{5}$, and $v_A < \frac{12}{5}$
(`im_dotProduct_example81Matrix_col2_ne_col0`, `not_isComplexNashEquilibrium_example81Matrix`,
`gameValue_example81Matrix_lt`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Step 3: Unconstrained linear systems and argument check (`main.tex` lines 1120–1141) -/

/-- Solving the unconstrained player $I$ system together with $|\arg(z_i)| \le \alpha$ is
equivalent to solving the equalizing system for $\overline{z}$. -/
theorem solvesComplexSystemI_star_iff_solvesUnconstrainedSystemI {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (α : ℝ) (z₀ : Fin m → ℂ) (η : ℂ) :
    SolvesUnconstrainedSystemI A z₀ η ∧ (∀ i, |(z₀ i).arg| ≤ α) ↔
      SolvesComplexSystemI A α (star z₀) η := by
  simp [solvesComplexSystemI_iff, solvesUnconstrainedSystemI_iff, and_assoc]

/-- Solving the unconstrained player $II$ system together with $|\arg(w_j)| \le \beta$ is
equivalent to solving the equalizing system for $w$. -/
theorem solvesComplexSystemII_iff_solvesUnconstrainedSystemII {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (β : ℝ) (w₀ : Fin n → ℂ) (θ : ℂ) :
    SolvesUnconstrainedSystemII A w₀ θ ∧ (∀ j, |(w₀ j).arg| ≤ β) ↔
      SolvesComplexSystemII A β w₀ θ := by
  simp [solvesComplexSystemII_iff, solvesUnconstrainedSystemII_iff, and_assoc]

private lemma neZero_of_sum_eq_one_complex {m : ℕ} {v : Fin m → ℂ} (hv : ∑ i, v i = 1) :
    NeZero m := by
  refine ⟨fun hm ↦ ?_⟩; subst hm; simp at hv

/-- Solutions $z_0, w_0$ of the unconstrained systems satisfying the argument bounds yield
equalizing strategies $(\overline{z_0}, w_0)$ forming a complex Nash equilibrium with value
$\mathrm{Re}(\theta) = \mathrm{Re}(\eta) = v_A$. -/
theorem isComplexNashEquilibrium_star_of_solvesUnconstrainedSystems {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {z₀ : Fin m → ℂ} {η : ℂ} {w₀ : Fin n → ℂ} {θ : ℂ}
    (hz₀ : SolvesUnconstrainedSystemI A z₀ η) (hz₀_arg : ∀ i, |(z₀ i).arg| ≤ α)
    (hw₀ : SolvesUnconstrainedSystemII A w₀ θ) (hw₀_arg : ∀ j, |(w₀ j).arg| ≤ β) :
    IsComplexNashEquilibrium A α β (star z₀) w₀ ∧
      IsEqualizingStrategyI A α β (star z₀) η.re ∧
      IsEqualizingStrategyII A α β w₀ θ.re ∧
      θ.re = η.re ∧ η.re = gameValue A α β := by
  have hm : NeZero m := neZero_of_sum_eq_one_complex (solvesUnconstrainedSystemI_iff.mp hz₀).2
  have hn : NeZero n := neZero_of_sum_eq_one_complex (solvesUnconstrainedSystemII_iff.mp hw₀).2
  have hz_sys :=
    (solvesComplexSystemI_star_iff_solvesUnconstrainedSystemI A α z₀ η).mp ⟨hz₀, hz₀_arg⟩
  have hw_sys :=
    (solvesComplexSystemII_iff_solvesUnconstrainedSystemII A β w₀ θ).mp ⟨hw₀, hw₀_arg⟩
  obtain ⟨hnash, hηθ, hθval⟩ :=
    re_eq_gameValue_of_solvesComplexSystems hα₀ hα₁ hβ₀ hβ₁ hz_sys hw_sys
  refine ⟨hnash, (isEqualizingStrategyI_iff_solvesComplexSystemI A hβ₀ hβ₁ (star z₀) η.re).mpr
      ⟨η, rfl, hz_sys⟩,
    (isEqualizingStrategyII_iff_solvesComplexSystemII A hα₀ hα₁ w₀ θ.re).mpr ⟨θ, rfl, hw_sys⟩,
    hηθ.symm, hηθ.trans hθval⟩

/-- Lifting an unconstrained-system equilibrium from a column-eliminated submatrix when
column $j_0$ is weakly dominated by column $j_1$ and satisfies the elimination condition. -/
theorem isComplexNashEquilibrium_insertNth_col_of_solvesUnconstrainedSystems {m n : ℕ}
    {A : Matrix (Fin m) (Fin (n + 1)) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {j₀ j₁ : Fin (n + 1)}
    (hdom : ColWeaklyDominatedByCol A α j₀ j₁) {z₀ : Fin m → ℂ} {η : ℂ} {w₀ : Fin n → ℂ} {θ : ℂ}
    (hz₀ : SolvesUnconstrainedSystemI (eliminateCol A j₀) z₀ η) (hz₀_arg : ∀ i, |(z₀ i).arg| ≤ α)
    (hw₀ : SolvesUnconstrainedSystemII (eliminateCol A j₀) w₀ θ) (hw₀_arg : ∀ j, |(w₀ j).arg| ≤ β)
    (helim : (star (star z₀) ⬝ᵥ (A *ᵥ Pi.single j₀ 1)).im =
      (star (star z₀) ⬝ᵥ (A *ᵥ Pi.single j₁ 1)).im) :
    IsComplexNashEquilibrium A α β (star z₀) (j₀.insertNth 0 w₀) ∧
      θ.re = η.re ∧ η.re = gameValue A α β := by
  obtain ⟨heq_sub, _, _, hθη, hηval⟩ :=
    isComplexNashEquilibrium_star_of_solvesUnconstrainedSystems hα₀ hα₁ hβ₀ hβ₁ hz₀ hz₀_arg hw₀
      hw₀_arg
  obtain ⟨hnash, hval⟩ := isComplexNashEquilibrium_insertNth_of_colWeaklyDominatedByCol
    hα₀ hα₁ hβ₀ hβ₁ hdom heq_sub helim
  exact ⟨hnash, hθη, hηval.trans hval⟩

/-- Lifting an unconstrained-system equilibrium from a row-eliminated submatrix when row $i_0$ is
weakly dominated by row $i_1$ and satisfies the imaginary-part elimination condition. -/
theorem isComplexNashEquilibrium_insertNth_row_of_solvesUnconstrainedSystems {m n : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {i₀ i₁ : Fin (m + 1)}
    (hdom : RowWeaklyDominatedByRow A β i₀ i₁) {z₀ : Fin m → ℂ} {η : ℂ} {w₀ : Fin n → ℂ} {θ : ℂ}
    (hz₀ : SolvesUnconstrainedSystemI (eliminateRow A i₀) z₀ η) (hz₀_arg : ∀ i, |(z₀ i).arg| ≤ α)
    (hw₀ : SolvesUnconstrainedSystemII (eliminateRow A i₀) w₀ θ) (hw₀_arg : ∀ j, |(w₀ j).arg| ≤ β)
    (helim : (star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im =
      (star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ (A *ᵥ w₀)).im) :
    IsComplexNashEquilibrium A α β (i₀.insertNth 0 (star z₀)) w₀ ∧
      θ.re = η.re ∧ η.re = gameValue A α β := by
  obtain ⟨heq_sub, _, _, hθη, hηval⟩ :=
    isComplexNashEquilibrium_star_of_solvesUnconstrainedSystems hα₀ hα₁ hβ₀ hβ₁ hz₀ hz₀_arg hw₀
      hw₀_arg
  obtain ⟨hnash, hval⟩ := isComplexNashEquilibrium_insertNth_of_rowWeaklyDominatedByRow
    hα₀ hα₁ hβ₀ hβ₁ hdom heq_sub helim
  exact ⟨hnash, hθη, hηval.trans hval⟩

/-! ### Step 4: Relaxed conic programs and 4-block complex LCP (`main.tex` lines 1142–1209) -/

/-- The homogenized strategy cone $\hat{\mathcal{S}}$ lies inside the sector cone
$\tilde{\mathcal{S}}$. -/
theorem strategyCone_subset_sectorCone (m : ℕ) (α : ℝ) : strategyCone m α ⊆ sectorCone m α :=
  fun _ hz ↦ mem_sectorCone_iff.mpr (mem_strategyCone_iff.mp hz).1

/-- Cone duality reverses the inclusion $\hat{\mathcal{S}} \subseteq \tilde{\mathcal{S}}$. -/
theorem dualCone_sectorCone_subset_dualCone_strategyCone (m : ℕ) (α : ℝ) :
    dualCone (sectorCone m α) ⊆ dualCone (strategyCone m α) :=
  fun _ hw ↦ mem_dualCone_iff.mpr fun z hz ↦
    (mem_dualCone_iff.mp hw) z (strategyCone_subset_sectorCone m α hz)

/-- Every feasible solution of $(\tilde{P})$ is feasible for $(P^*)$. -/
theorem IsRelaxedPrimalFeasible.to_isPrimalConicFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {z' : Fin m → ℂ}
    (hz' : IsRelaxedPrimalFeasible A α β z') : IsPrimalConicFeasible A α β z' := by
  obtain ⟨hcone, hdual⟩ := isRelaxedPrimalFeasible_iff.mp hz'
  exact isPrimalConicFeasible_iff.mpr
    ⟨hcone, dualCone_sectorCone_subset_dualCone_strategyCone n β hdual⟩

/-- Every feasible solution of $(\tilde{D})$ is feasible for $(D^*)$. -/
theorem IsRelaxedDualFeasible.to_isDualConicFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {w' : Fin n → ℂ}
    (hw' : IsRelaxedDualFeasible A α β w') : IsDualConicFeasible A α β w' := by
  obtain ⟨hcone, hdual⟩ := isRelaxedDualFeasible_iff.mp hw'
  exact isDualConicFeasible_iff.mpr
    ⟨hcone, dualCone_sectorCone_subset_dualCone_strategyCone m α hdual⟩

/-- Conic weak duality for $(P^*)$ and $(D^*)$: $\mathrm{Re}(e^* w') \le \mathrm{Re}(e^* z')$. -/
theorem realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} {z' : Fin m → ℂ} {w' : Fin n → ℂ}
    (hz' : IsPrimalConicFeasible A α β z') (hw' : IsDualConicFeasible A α β w') :
    realInner (onesVec n) w' ≤ realInner (onesVec m) z' := by
  obtain ⟨hz'_cone, hz'_dual⟩ := isPrimalConicFeasible_iff.mp hz'
  obtain ⟨hw'_cone, hw'_dual⟩ := isDualConicFeasible_iff.mp hw'
  have h1 := mem_dualCone_iff.mp hz'_dual w' hw'_cone
  have h2 := mem_dualCone_iff.mp hw'_dual z' hz'_cone
  rw [realInner_sub_right, realInner_comm w' (Aᴴ *ᵥ z'),
    ← complexPayoff_eq_realInner_conjTranspose, realInner_comm w' (onesVec n)] at h1
  rw [realInner_add_right, realInner_neg_right, ← complexPayoff_eq_realInner,
    realInner_comm z' (onesVec m)] at h2
  linarith

/-- Weak duality for relaxed conic feasible pairs relative to optima of $(P^*), (D^*)$. -/
theorem realInner_le_of_relaxedFeasible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ}
    {z' zStar : Fin m → ℂ} {w' wStar : Fin n → ℂ}
    (hz' : IsRelaxedPrimalFeasible A α β z') (hw' : IsRelaxedDualFeasible A α β w')
    (hzStar : IsPrimalConicOptimal A α β zStar) (hwStar : IsDualConicOptimal A α β wStar) :
    realInner (onesVec n) w' ≤ realInner (onesVec n) wStar ∧
      realInner (onesVec m) zStar ≤ realInner (onesVec m) z' ∧
      realInner (onesVec n) w' ≤ realInner (onesVec m) z' :=
  ⟨(isDualConicOptimal_iff.mp hwStar).2 w' hw'.to_isDualConicFeasible,
    (isPrimalConicOptimal_iff.mp hzStar).2 z' hz'.to_isPrimalConicFeasible,
    realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible
      hz'.to_isPrimalConicFeasible hw'.to_isDualConicFeasible⟩

/-- Full duality chain $\tilde{\eta} \le \eta = \theta \le \tilde{\theta}$ linking optima of
$(\tilde{D}), (D^*), (P^*), (\tilde{P})$ when $\underline{h} > 0$. -/
theorem relaxed_duality_chain_of_pureLowerValue_pos {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < pureLowerValue A α β)
    {z' zStar : Fin m → ℂ} {w' wStar : Fin n → ℂ}
    (hz' : IsRelaxedPrimalOptimal A α β z') (hw' : IsRelaxedDualOptimal A α β w')
    (hzStar : IsPrimalConicOptimal A α β zStar) (hwStar : IsDualConicOptimal A α β wStar) :
    realInner (onesVec n) w' ≤ realInner (onesVec n) wStar ∧
      realInner (onesVec n) wStar = realInner (onesVec m) zStar ∧
      realInner (onesVec m) zStar ≤ realInner (onesVec m) z' := by
  have hv_pos : 0 < mixedLowerValue A α β := hpos.trans_le
    (pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue A
      hα₀ hα₁ hβ₀ hβ₁).1
  have heq := mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  have hzStar_val := realInner_onesVec_eq_inv_mixedLowerValue_of_isPrimalConicOptimal A
    hα₀ hα₁ hβ₀ hβ₁ hv_pos hzStar
  have hwStar_val :=
    realInner_onesVec_eq_inv_mixedUpperValue_of_isDualConicOptimal A hα₀ hα₁ hβ₀ hβ₁
      (heq ▸ hv_pos) hwStar
  have hrel := realInner_le_of_relaxedFeasible (isRelaxedPrimalOptimal_iff.mp hz').1
    (isRelaxedDualOptimal_iff.mp hw').1 hzStar hwStar
  exact ⟨hrel.1, by rw [hwStar_val, hzStar_val, heq], hrel.2.1⟩

private lemma forall_fin_four {m n : ℕ} {P : Fin ((m + n) + (n + m)) → Prop}
    (h1 : ∀ i : Fin m, P (Fin.castAdd (n + m) (Fin.castAdd n i)))
    (h2 : ∀ j : Fin n, P (Fin.castAdd (n + m) (Fin.natAdd m j)))
    (h3 : ∀ j : Fin n, P (Fin.natAdd (m + n) (Fin.castAdd m j)))
    (h4 : ∀ i : Fin m, P (Fin.natAdd (m + n) (Fin.natAdd n i)))
    (k : Fin ((m + n) + (n + m))) : P k :=
  Fin.addCases (motive := P)
    (fun kL ↦ Fin.addCases (motive := fun x ↦ P (Fin.castAdd (n + m) x)) h1 h2 kL)
    (fun kR ↦ Fin.addCases (motive := fun x ↦ P (Fin.natAdd (m + n) x)) h3 h4 kR) k

private lemma step4LCPSol_block1 {m n : ℕ} (z' : Fin m → ℂ) (w' : Fin n → ℂ) (i : Fin m) :
    step4LCPSol z' w' (Fin.castAdd (n + m) (Fin.castAdd n i)) = z' i := by simp [step4LCPSol_def]
private lemma step4LCPSol_block2 {m n : ℕ} (z' : Fin m → ℂ) (w' : Fin n → ℂ) (j : Fin n) :
    step4LCPSol z' w' (Fin.castAdd (n + m) (Fin.natAdd m j)) = w' j := by simp [step4LCPSol_def]
private lemma step4LCPSol_block3 {m n : ℕ} (z' : Fin m → ℂ) (w' : Fin n → ℂ) (k : Fin (n + m)) :
    step4LCPSol z' w' (Fin.natAdd (m + n) k) = 0 := by simp [step4LCPSol_def]
private lemma step4LCPArg_block1 (m n : ℕ) (α β : ℝ) (i : Fin m) :
    step4LCPArg m n α β (Fin.castAdd (n + m) (Fin.castAdd n i)) = α := by simp [step4LCPArg_def]
private lemma step4LCPArg_block2 (m n : ℕ) (α β : ℝ) (j : Fin n) :
    step4LCPArg m n α β (Fin.castAdd (n + m) (Fin.natAdd m j)) = β := by simp [step4LCPArg_def]
private lemma step4LCPArg_block3 (m n : ℕ) (α β : ℝ) (k : Fin (n + m)) :
    step4LCPArg m n α β (Fin.natAdd (m + n) k) = Real.pi / 2 := by simp [step4LCPArg_def]

private lemma step4_mulVec_block1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z' : Fin m → ℂ)
    (w' : Fin n → ℂ) (i : Fin m) :
    (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.castAdd (n + m) (Fin.castAdd n i)) = (-(A *ᵥ w') + onesVec m) i := by
  simp only [Pi.add_apply, step4LCPVec_def, Fin.addCases_left, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, step4LCPSol_def, Fin.addCases_right, mul_zero, Finset.sum_const_zero,
    step4LCPMatrix_def, zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply,
    add_comm]

private lemma step4_mulVec_block2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z' : Fin m → ℂ)
    (w' : Fin n → ℂ) (j : Fin n) :
    (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.castAdd (n + m) (Fin.natAdd m j)) = (Aᴴ *ᵥ z' - onesVec n) j := by
  simp only [Pi.add_apply, step4LCPVec_def, Fin.addCases_left, Fin.addCases_right, Matrix.mulVec,
    dotProduct, Fin.sum_univ_add, step4LCPSol_def, mul_zero, Finset.sum_const_zero, add_zero,
    step4LCPMatrix_def, zero_mul, Pi.neg_apply, Pi.sub_apply, sub_eq_neg_add]

private lemma step4_mulVec_block3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z' : Fin m → ℂ)
    (w' : Fin n → ℂ) (j : Fin n) :
    (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.natAdd (m + n) (Fin.castAdd m j)) = ∑ i : Fin m, z' i := by
  simp only [Pi.add_apply, step4LCPVec_def, Fin.addCases_right, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, step4LCPSol_def, Fin.addCases_left, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, step4LCPMatrix_def, zero_mul, Matrix.conjTranspose_apply,
    onesMatrix_apply, star_one, one_mul]

private lemma step4_mulVec_block4 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z' : Fin m → ℂ)
    (w' : Fin n → ℂ) (i : Fin m) :
    (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.natAdd (m + n) (Fin.natAdd n i)) = ∑ j : Fin n, w' j := by
  simp only [Pi.add_apply, step4LCPVec_def, Fin.addCases_right, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, step4LCPSol_def, Fin.addCases_left, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, step4LCPMatrix_def, zero_mul, onesMatrix_apply, one_mul]

private lemma step4_realInner_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (z' : Fin m → ℂ)
    (w' : Fin n → ℂ) :
    realInner (step4LCPSol z' w') (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w') =
      realInner (onesVec m) z' - realInner (onesVec n) w' := by
  rw [realInner_apply, Fin.sum_univ_add, Fin.sum_univ_add]
  have hR : ∑ k : Fin (n + m), (conj (step4LCPSol z' w' (Fin.natAdd (m + n) k)) *
      (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.natAdd (m + n) k)).re = 0 := by
    simp [step4LCPSol_def]
  have h1 : ∑ i : Fin m, (conj (step4LCPSol z' w' (Fin.castAdd (n + m) (Fin.castAdd n i))) *
      (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.castAdd (n + m) (Fin.castAdd n i))).re = realInner z' (-(A *ᵥ w') + onesVec m) := by
    rw [realInner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [step4LCPSol_block1, step4_mulVec_block1]
  have h2 : ∑ j : Fin n, (conj (step4LCPSol z' w' (Fin.castAdd (n + m) (Fin.natAdd m j))) *
      (step4LCPVec m n + step4LCPMatrix A *ᵥ step4LCPSol z' w')
        (Fin.castAdd (n + m) (Fin.natAdd m j))).re = realInner w' (Aᴴ *ᵥ z' - onesVec n) := by
    rw [realInner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [step4LCPSol_block2, step4_mulVec_block2]
  rw [hR, add_zero, h1, h2, realInner_add_right, realInner_neg_right, realInner_sub_right,
    ← complexPayoff_eq_realInner, realInner_comm w' (Aᴴ *ᵥ z'),
    ← complexPayoff_eq_realInner_conjTranspose, realInner_comm z' (onesVec m),
    realInner_comm w' (onesVec n)]
  ring

/-- Exact equivalence between the 4-block complex LCP and joint feasibility of $(\tilde{P})$,
$(\tilde{D})$ with equal objectives $\mathrm{Re}(e^* z') = \mathrm{Re}(e^* w')$. -/
theorem isComplexLCPSolution_step4_iff {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (z' : Fin m → ℂ) (w' : Fin n → ℂ) :
    IsComplexLCPSolution (step4LCPMatrix A) (step4LCPVec m n) (step4LCPArg m n α β)
        (step4LCPSol z' w') ↔
      IsRelaxedPrimalFeasible A α β z' ∧ IsRelaxedDualFeasible A α β w' ∧
        realInner (onesVec m) z' = realInner (onesVec n) w' := by
  rw [isComplexLCPSolution_iff, step4_realInner_eq, sub_eq_zero, isRelaxedPrimalFeasible_iff,
    isRelaxedDualFeasible_iff, mem_strategyCone_iff, mem_strategyCone_iff,
    mem_dualCone_sectorCone_iff hβ₀.le hβ₁.le, mem_dualCone_sectorCone_iff hα₀.le hα₁.le]
  constructor
  · rintro ⟨hx, hMx, hcomp⟩
    have hz_arg : ∀ i : Fin m, |(z' i).arg| ≤ α := fun i ↦ by
      simpa only [step4LCPSol_block1, step4LCPArg_block1] using
        hx (Fin.castAdd (n + m) (Fin.castAdd n i))
    have hw_arg : ∀ j : Fin n, |(w' j).arg| ≤ β := fun j ↦ by
      simpa only [step4LCPSol_block2, step4LCPArg_block2] using
        hx (Fin.castAdd (n + m) (Fin.natAdd m j))
    have h1 : ∀ i : Fin m, |((-(A *ᵥ w') + onesVec m) i).arg| ≤ Real.pi / 2 - α := fun i ↦ by
      simpa only [step4_mulVec_block1, step4LCPArg_block1] using
        hMx (Fin.castAdd (n + m) (Fin.castAdd n i))
    have h2 : ∀ j : Fin n, |((Aᴴ *ᵥ z' - onesVec n) j).arg| ≤ Real.pi / 2 - β := fun j ↦ by
      simpa only [step4_mulVec_block2, step4LCPArg_block2] using
        hMx (Fin.castAdd (n + m) (Fin.natAdd m j))
    have h3 : ∑ i : Fin m, (z' i).im = 0 := by
      have h := hMx (Fin.natAdd (m + n) (Fin.castAdd m (0 : Fin n)))
      rw [step4_mulVec_block3, step4LCPArg_block3, sub_self, abs_arg_le_zero_iff] at h
      simpa [Complex.im_sum] using h.2
    have h4 : ∑ j : Fin n, (w' j).im = 0 := by
      have h := hMx (Fin.natAdd (m + n) (Fin.natAdd n (0 : Fin m)))
      rw [step4_mulVec_block4, step4LCPArg_block3, sub_self, abs_arg_le_zero_iff] at h
      simpa [Complex.im_sum] using h.2
    exact ⟨⟨⟨hz_arg, h3⟩, h2⟩, ⟨⟨hw_arg, h4⟩, h1⟩, hcomp⟩
  · rintro ⟨⟨⟨hz_arg, hz_im⟩, hz_dual⟩, ⟨⟨hw_arg, hw_im⟩, hw_dual⟩, hcomp⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, hcomp⟩
    · apply forall_fin_four _ _ _ _ k
      · intro i; rw [step4LCPSol_block1, step4LCPArg_block1]; exact hz_arg i
      · intro j; rw [step4LCPSol_block2, step4LCPArg_block2]; exact hw_arg j
      · intro _; rw [step4LCPSol_block3, step4LCPArg_block3]
        simp only [Complex.arg_zero, abs_zero]; positivity
      · intro _; rw [step4LCPSol_block3, step4LCPArg_block3]
        simp only [Complex.arg_zero, abs_zero]; positivity
    · apply forall_fin_four _ _ _ _ k
      · intro i; rw [step4_mulVec_block1, step4LCPArg_block1]; exact hw_dual i
      · intro j; rw [step4_mulVec_block2, step4LCPArg_block2]; exact hz_dual j
      · intro _
        rw [step4_mulVec_block3, step4LCPArg_block3, sub_self, abs_arg_le_zero_iff]
        exact ⟨by simpa [Complex.re_sum] using
          Finset.sum_nonneg fun i _ ↦ re_nonneg_of_abs_arg_le hα₁ (hz_arg i),
          by simpa [Complex.im_sum] using hz_im⟩
      · intro _
        rw [step4_mulVec_block4, step4LCPArg_block3, sub_self, abs_arg_le_zero_iff]
        exact ⟨by simpa [Complex.re_sum] using
          Finset.sum_nonneg fun j _ ↦ re_nonneg_of_abs_arg_le hβ₁ (hw_arg j),
          by simpa [Complex.im_sum] using hw_im⟩

/-- Equivalence of the 4-block complex LCP with joint optimality in $(\tilde{P}), (\tilde{D})$
and zero duality gap. -/
theorem isComplexLCPSolution_step4_iff_optimal {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (z' : Fin m → ℂ) (w' : Fin n → ℂ) :
    IsComplexLCPSolution (step4LCPMatrix A) (step4LCPVec m n) (step4LCPArg m n α β)
        (step4LCPSol z' w') ↔
      IsRelaxedPrimalOptimal A α β z' ∧ IsRelaxedDualOptimal A α β w' ∧
        realInner (onesVec m) z' = realInner (onesVec n) w' := by
  rw [isComplexLCPSolution_step4_iff A hα₀ hα₁ hβ₀ hβ₁, isRelaxedPrimalOptimal_iff,
    isRelaxedDualOptimal_iff]
  refine ⟨fun ⟨hz, hw, hcomp⟩ ↦ ⟨⟨hz, fun z'' hz'' ↦ hcomp ▸
      realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible
        hz''.to_isPrimalConicFeasible hw.to_isDualConicFeasible⟩,
    ⟨hw, fun w'' hw'' ↦ hcomp ▸
      realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible
        hz.to_isPrimalConicFeasible hw''.to_isDualConicFeasible⟩, hcomp⟩,
    fun ⟨hz, hw, hcomp⟩ ↦ ⟨hz.1, hw.1, hcomp⟩⟩

/-- Any solution of the 4-block complex LCP yields optimal solutions of $(P^*), (D^*)$ with common
objective value $v_A^{-1}$ whenever $\underline{h} > 0$. -/
theorem isPrimalConicOptimal_and_isDualConicOptimal_of_step4LCP {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < pureLowerValue A α β)
    {z' : Fin m → ℂ} {w' : Fin n → ℂ}
    (hlcp : IsComplexLCPSolution (step4LCPMatrix A) (step4LCPVec m n) (step4LCPArg m n α β)
      (step4LCPSol z' w')) :
    IsPrimalConicOptimal A α β z' ∧ IsDualConicOptimal A α β w' ∧
      realInner (onesVec m) z' = (gameValue A α β)⁻¹ ∧
      realInner (onesVec n) w' = (gameValue A α β)⁻¹ := by
  obtain ⟨hz_rel, hw_rel, hcomp⟩ :=
    (isComplexLCPSolution_step4_iff A hα₀ hα₁ hβ₀ hβ₁ z' w').mp hlcp
  have hz_opt : IsPrimalConicOptimal A α β z' :=
    isPrimalConicOptimal_iff.mpr ⟨hz_rel.to_isPrimalConicFeasible, fun z'' hz'' ↦
      hcomp ▸ realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible
        hz'' hw_rel.to_isDualConicFeasible⟩
  have hw_opt : IsDualConicOptimal A α β w' :=
    isDualConicOptimal_iff.mpr ⟨hw_rel.to_isDualConicFeasible, fun w'' hw'' ↦
      hcomp ▸ realInner_le_of_isPrimalConicFeasible_of_isDualConicFeasible
        hz_rel.to_isPrimalConicFeasible hw''⟩
  have hv_pos : 0 < mixedLowerValue A α β := hpos.trans_le
    (pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue A
      hα₀ hα₁ hβ₀ hβ₁).1
  have hz_val := realInner_onesVec_eq_inv_mixedLowerValue_of_isPrimalConicOptimal A
    hα₀ hα₁ hβ₀ hβ₁ hv_pos hz_opt
  rw [← gameValue_def] at hz_val
  exact ⟨hz_opt, hw_opt, hz_val, hcomp.symm.trans hz_val⟩

/-- Normalizing a 4-block complex LCP solution produces a mixed complex Nash equilibrium of
$G_{\mathcal{C}}(A)$ whenever $\underline{h} > 0$. -/
theorem isComplexNashEquilibrium_of_step4LCP {m n : ℕ} [NeZero m] [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℂ} {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < pureLowerValue A α β)
    {z' : Fin m → ℂ} {w' : Fin n → ℂ}
    (hlcp : IsComplexLCPSolution (step4LCPMatrix A) (step4LCPVec m n) (step4LCPArg m n α β)
      (step4LCPSol z' w')) :
    IsComplexNashEquilibrium A α β
      ((realInner (onesVec m) z')⁻¹ • z') ((realInner (onesVec n) w')⁻¹ • w') := by
  obtain ⟨hz_opt, hw_opt, hz_val, hw_val⟩ :=
    isPrimalConicOptimal_and_isDualConicOptimal_of_step4LCP hα₀ hα₁ hβ₀ hβ₁ hpos hlcp
  have hv_pos : 0 < gameValue A α β := by
    rw [gameValue_def]
    exact hpos.trans_le
      (pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue A
        hα₀ hα₁ hβ₀ hβ₁).1
  have hz_ne : z' ≠ 0 := by
    rintro rfl; rw [realInner_zero_right] at hz_val; exact (inv_pos.mpr hv_pos).ne hz_val
  have hw_ne : w' ≠ 0 := by
    rintro rfl; rw [realInner_zero_right] at hw_val; exact (inv_pos.mpr hv_pos).ne hw_val
  obtain ⟨hz_cone, hz_pay⟩ :=
    (isPrimalConicFeasible_iff_forall_mixedStrategySet A hβ₀.le hβ₁ z').mp
      (isPrimalConicOptimal_iff.mp hz_opt).1
  obtain ⟨hw_cone, hw_pay⟩ :=
    (isDualConicFeasible_iff_forall_mixedStrategySet A hα₀.le hα₁ w').mp
      (isDualConicOptimal_iff.mp hw_opt).1
  have heq := mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  rw [isComplexNashEquilibrium_iff_isOptimalStrategy hα₀ hα₁ hβ₀ hβ₁ heq,
    isOptimalStrategyI_iff, isOptimalStrategyII_iff]
  refine ⟨⟨inv_realInner_smul_mem_mixedStrategySet hα₀.le hα₁ hz_cone hz_ne, fun w hw ↦ ?_⟩,
    ⟨inv_realInner_smul_mem_mixedStrategySet hβ₀.le hβ₁ hw_cone hw_ne, fun z hz ↦ ?_⟩⟩
  · rw [hz_val, inv_inv, complexPayoff_eq_realInner, realInner_smul_left,
      ← complexPayoff_eq_realInner, ← gameValue_def]
    nlinarith [hz_pay w hw, hv_pos]
  · rw [hw_val, inv_inv, complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
      ← complexPayoff_eq_realInner_conjTranspose, ← heq, ← gameValue_def]
    nlinarith [hw_pay z hz, hv_pos]

/-! ### Example 8.1 and submatrix-elimination erratum (`main.tex` lines 1216–1260) -/

/-- Payoff matrix $A \in \mathbb{C}^{2 \times 3}$ of the worked $2 \times 3$ complex game. -/
def example81Matrix : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of ![![2, 1 + Complex.I, 5 + 2 * Complex.I], ![3 + Complex.I, 3, 4 - Complex.I]]

theorem example81Matrix_def :
    example81Matrix = Matrix.of
      ![![2, 1 + Complex.I, 5 + 2 * Complex.I], ![3 + Complex.I, 3, 4 - Complex.I]] := by rfl

@[simp]
theorem example81Matrix_apply (i : Fin 2) (j : Fin 3) :
    example81Matrix i j =
      ![![2, 1 + Complex.I, 5 + 2 * Complex.I], ![3 + Complex.I, 3, 4 - Complex.I]] i j := by
  rfl

/-- Reduced $2 \times 2$ submatrix $A'$ obtained by eliminating the third column of
`example81Matrix`. -/
def example81Submatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, 1 + Complex.I], ![3 + Complex.I, 3]]

theorem example81Submatrix_def :
    example81Submatrix = Matrix.of ![![2, 1 + Complex.I], ![3 + Complex.I, 3]] := by rfl

@[simp]
theorem example81Submatrix_apply (i j : Fin 2) :
    example81Submatrix i j = ![![2, 1 + Complex.I], ![3 + Complex.I, 3]] i j := by rfl

/-- Eliminating column $2$ (the third column) from `example81Matrix` yields
`example81Submatrix`. -/
theorem eliminateCol_example81Matrix :
    eliminateCol example81Matrix 2 = example81Submatrix := by
  ext i j; simp only [eliminateCol_apply]; fin_cases i <;> fin_cases j <;> rfl

/-- Player $I$'s unconstrained system solution $z^0$ for `example81Submatrix`. -/
noncomputable def example81Z0 : Fin 2 → ℂ :=
  ![2 / 5 - Complex.I / 5, 3 / 5 + Complex.I / 5]

theorem example81Z0_def :
    example81Z0 = ![2 / 5 - Complex.I / 5, 3 / 5 + Complex.I / 5] := by rfl

@[simp]
theorem example81Z0_apply (i : Fin 2) :
    example81Z0 i = ![2 / 5 - Complex.I / 5, 3 / 5 + Complex.I / 5] i := by rfl

/-- Player $II$'s unconstrained system solution $w^0$ for `example81Submatrix`. -/
noncomputable def example81W0 : Fin 2 → ℂ :=
  ![4 / 5 + (3 / 5 : ℂ) * Complex.I, 1 / 5 - (3 / 5 : ℂ) * Complex.I]

theorem example81W0_def :
    example81W0 = ![4 / 5 + (3 / 5 : ℂ) * Complex.I, 1 / 5 - (3 / 5 : ℂ) * Complex.I] := by rfl

@[simp]
theorem example81W0_apply (j : Fin 2) :
    example81W0 j =
      ![4 / 5 + (3 / 5 : ℂ) * Complex.I, 1 / 5 - (3 / 5 : ℂ) * Complex.I] j := by rfl

private lemma tan_five_pi_div_twelve : Real.tan (5 * Real.pi / 12) = 2 + Real.sqrt 3 := by
  have hsplit : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcos_ne : Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2) ≠ 0 := by
    nlinarith
  have halg : 1 + Real.sqrt 3 = (2 + Real.sqrt 3) * (Real.sqrt 3 - 1) := by nlinarith [hsq3]
  rw [hsplit, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
    Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six,
    div_eq_iff hcos_ne]
  calc Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 2 / 2 * (1 / 2)
      = Real.sqrt 2 / 4 * (1 + Real.sqrt 3) := by ring
    _ = Real.sqrt 2 / 4 * ((2 + Real.sqrt 3) * (Real.sqrt 3 - 1)) := by rw [halg]
    _ = (2 + Real.sqrt 3) *
          (Real.sqrt 2 / 2 * (Real.sqrt 3 / 2) - Real.sqrt 2 / 2 * (1 / 2)) := by ring

private lemma argParam_pi_div_four : argParam (Real.pi / 4) = 1 / 2 := by
  rw [argParam_def, Real.tan_pi_div_four]

private lemma argParam_five_pi_div_twelve :
    argParam (5 * Real.pi / 12) = (2 + Real.sqrt 3) / 2 := by
  rw [argParam_def, tan_five_pi_div_twelve]

private lemma sqrt_three_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 7 / 4 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma example81_angle_bounds :
    (0 : ℝ) < Real.pi / 4 ∧ Real.pi / 4 < Real.pi / 2 ∧
      (0 : ℝ) < 5 * Real.pi / 12 ∧ 5 * Real.pi / 12 < Real.pi / 2 :=
  ⟨by positivity, by linarith [Real.pi_pos], by positivity, by linarith [Real.pi_pos]⟩

private lemma pureStrategyVec_fin2_0 (α : ℝ) :
    pureStrategyVec (m := 2) α 0 = Pi.single 0 (1 : ℂ) := pureStrategyVec_fin2_zero α
private lemma pureStrategyVec_fin2_1 (α : ℝ) :
    pureStrategyVec (m := 2) α 1 = Pi.single 1 (1 : ℂ) := pureStrategyVec_fin2_one α
private lemma pureStrategyVec_fin2_2 (α : ℝ) :
    pureStrategyVec (m := 2) α 2 = purePairStrategy α 0 1 := pureStrategyVec_fin2_two α
private lemma pureStrategyVec_fin2_3 (α : ℝ) :
    pureStrategyVec (m := 2) α 3 = purePairStrategy α 1 0 := pureStrategyVec_fin2_three α

private lemma example81_payoff_single_col (i : Fin (2 ^ 2)) (j : Fin 3) :
    complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i) (Pi.single j 1) =
      ![![2, 1, 5], ![3, 3, 4], ![2, 5 / 2, 6], ![3, 3 / 2, 3]] ⟨i.1, i.2⟩ j := by
  fin_cases i <;> fin_cases j <;>
    simp [complexPayoff_def, pureStrategyVec_fin2_0, pureStrategyVec_fin2_1,
      pureStrategyVec_fin2_2, pureStrategyVec_fin2_3, purePairStrategy_apply,
      argParam_pi_div_four, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

private lemma example81_payoff_purePair (i : Fin (2 ^ 2)) (p q : Fin 3) :
    complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i)
        (purePairStrategy (5 * Real.pi / 12) p q) =
      (![![2, 1, 5], ![3, 3, 4], ![2, 5 / 2, 6], ![3, 3 / 2, 3]] ⟨i.1, i.2⟩ p +
        ![![2, 1, 5], ![3, 3, 4], ![2, 5 / 2, 6], ![3, 3 / 2, 3]] ⟨i.1, i.2⟩ q) / 2 +
      ((2 + Real.sqrt 3) / 2) *
        (![![0, 1, 2], ![1, 0, -1], ![1, 3 / 2, 0], ![0, -1 / 2, 1]] ⟨i.1, i.2⟩ q -
          ![![0, 1, 2], ![1, 0, -1], ![1, 3 / 2, 0], ![0, -1 / 2, 1]] ⟨i.1, i.2⟩ p) := by
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp [complexPayoff_def, pureStrategyVec_fin2_0, pureStrategyVec_fin2_1,
      pureStrategyVec_fin2_2, pureStrategyVec_fin2_3, purePairStrategy_apply,
      argParam_pi_div_four, argParam_five_pi_div_twelve, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- The pure lower security level of `example81Matrix` at $\alpha = \frac{\pi}{4}$,
$\beta = \frac{5\pi}{12}$ equals $\frac{7 - \sqrt{3}}{4}$. -/
theorem pureLowerValue_example81Matrix :
    pureLowerValue example81Matrix (Real.pi / 4) (5 * Real.pi / 12) = (7 - Real.sqrt 3) / 4 := by
  have ⟨hs1, hs2⟩ := sqrt_three_bounds
  rw [pureLowerValue_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hstep : ∀ p q : Fin 3,
        complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i)
          (purePairStrategy (5 * Real.pi / 12) p q) ≤ (7 - Real.sqrt 3) / 4 →
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (3 ^ 2) ↦
          complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i)
            (pureStrategyVec (5 * Real.pi / 12) j)) ≤ (7 - Real.sqrt 3) / 4 := fun p q hpq ↦ by
      obtain ⟨j, hj⟩ := exists_pureStrategyVec_eq_purePairStrategy (5 * Real.pi / 12) p q
      exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (hj ▸ hpq)
    fin_cases i <;> first
      | exact hstep 1 0 (by rw [example81_payoff_purePair]; norm_num; linarith)
      | exact hstep 0 2 (by rw [example81_payoff_purePair]; norm_num; linarith)
      | exact hstep 0 1 (by rw [example81_payoff_purePair]; norm_num; linarith)
  · refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin (2 ^ 2) ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin (3 ^ 2) ↦
        complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i)
          (pureStrategyVec (5 * Real.pi / 12) j)) (Finset.mem_univ 2))
    refine Finset.le_inf' _ _ fun j _ ↦ ?_
    obtain ⟨p, q, hpq⟩ := pureStrategyVec_eq_purePairStrategy (5 * Real.pi / 12) j
    rw [hpq, example81_payoff_purePair]
    fin_cases p <;> fin_cases q <;> norm_num <;> linarith

/-- The pure upper security level of `example81Matrix` at $\alpha = \frac{\pi}{4}$,
$\beta = \frac{5\pi}{12}$ equals $3$. -/
theorem pureUpperValue_example81Matrix :
    pureUpperValue example81Matrix (Real.pi / 4) (5 * Real.pi / 12) = 3 := by
  have ⟨hs1, hs2⟩ := sqrt_three_bounds
  rw [pureUpperValue_def]
  apply le_antisymm
  · obtain ⟨j₀, hj₀⟩ :=
      exists_pureStrategyVec_eq_purePairStrategy (5 * Real.pi / 12) (0 : Fin 3) 0
    refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans (Finset.sup'_le _ _ fun i _ ↦ ?_)
    rw [hj₀, example81_payoff_purePair]; fin_cases i <;> norm_num
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    obtain ⟨p, q, hpq⟩ := pureStrategyVec_eq_purePairStrategy (5 * Real.pi / 12) j
    have hstep : ∀ i : Fin (2 ^ 2),
        (3 : ℝ) ≤ complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i)
          (purePairStrategy (5 * Real.pi / 12) p q) →
        (3 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i' : Fin (2 ^ 2) ↦
          complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i')
            (pureStrategyVec (5 * Real.pi / 12) j) := fun i hi ↦
      hi.trans (hpq ▸ Finset.le_sup' (f := fun i' : Fin (2 ^ 2) ↦
        complexPayoff example81Matrix (pureStrategyVec (Real.pi / 4) i')
          (pureStrategyVec (5 * Real.pi / 12) j)) (Finset.mem_univ i))
    fin_cases p <;> fin_cases q <;> first
      | (apply hstep 0; rw [example81_payoff_purePair]; norm_num; linarith)
      | (apply hstep 1; rw [example81_payoff_purePair]; norm_num; linarith)
      | (apply hstep 1; rw [example81_payoff_purePair]; norm_num)

/-- Strict pure security-level gap $\underline{h} < \overline{h}$ for `example81Matrix`. -/
theorem pureLowerValue_lt_pureUpperValue_example81Matrix :
    pureLowerValue example81Matrix (Real.pi / 4) (5 * Real.pi / 12) <
      pureUpperValue example81Matrix (Real.pi / 4) (5 * Real.pi / 12) := by
  rw [pureLowerValue_example81Matrix, pureUpperValue_example81Matrix]
  have ⟨hs1, _⟩ := sqrt_three_bounds; linarith

/-- Column $2$ (the third column) of `example81Matrix` is weakly dominated by column $0$
(the first column) against all four pure strategies of player $I$. -/
theorem colWeaklyDominatedByCol_example81Matrix :
    ColWeaklyDominatedByCol example81Matrix (Real.pi / 4) 2 0 := by
  rw [colWeaklyDominatedByCol_iff]
  refine ⟨fun i ↦ ?_, ⟨0, ?_⟩⟩
  · rw [example81_payoff_single_col, example81_payoff_single_col]; fin_cases i <;> norm_num
  · rw [example81_payoff_single_col, example81_payoff_single_col]; norm_num

/-- `example81Z0` and `example81W0` solve the unconstrained linear systems for
`example81Submatrix` with common constant $\frac{12}{5} + \frac{4}{5} i$ and satisfy the argument
bounds for $\alpha = \frac{\pi}{4}$ and $\beta = \frac{5\pi}{12}$. -/
theorem solvesUnconstrainedSystems_example81Submatrix :
    SolvesUnconstrainedSystemI example81Submatrix example81Z0 (12 / 5 + (4 / 5 : ℂ) * Complex.I) ∧
      (∀ i, |(example81Z0 i).arg| ≤ Real.pi / 4) ∧
      SolvesUnconstrainedSystemII example81Submatrix example81W0
        (12 / 5 + (4 / 5 : ℂ) * Complex.I) ∧
      (∀ j, |(example81W0 j).arg| ≤ 5 * Real.pi / 12) := by
  have ⟨hα₀, hα₁, hβ₀, hβ₁⟩ := example81_angle_bounds
  have ⟨hs1, _⟩ := sqrt_three_bounds
  rw [solvesUnconstrainedSystemI_iff, solvesUnconstrainedSystemII_iff]
  refine ⟨⟨fun j ↦ ?_, ?_⟩, fun i ↦ ?_, ⟨fun i ↦ ?_, ?_⟩, fun j ↦ ?_⟩
  · fin_cases j <;> simp [Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  · simp [Fin.sum_univ_two, Complex.ext_iff]; norm_num
  · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁, Real.tan_pi_div_four]
    fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  · simp [Fin.sum_univ_two, Complex.ext_iff]; norm_num
  · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hβ₀ hβ₁, tan_five_pi_div_twelve]
    fin_cases j <;> simp <;> norm_num <;> linarith

/-- $(\overline{z^0}, w^0)$ is a complex Nash equilibrium of the reduced $2 \times 2$ game on
`example81Submatrix`, whose value is $\frac{12}{5}$. -/
theorem isComplexNashEquilibrium_example81Submatrix :
    IsComplexNashEquilibrium example81Submatrix (Real.pi / 4) (5 * Real.pi / 12)
        (star example81Z0) example81W0 ∧
      gameValue example81Submatrix (Real.pi / 4) (5 * Real.pi / 12) = 12 / 5 := by
  have ⟨hα₀, hα₁, hβ₀, hβ₁⟩ := example81_angle_bounds
  obtain ⟨hz, hz_arg, hw, hw_arg⟩ := solvesUnconstrainedSystems_example81Submatrix
  obtain ⟨hnash, _, _, _, hval⟩ := isComplexNashEquilibrium_star_of_solvesUnconstrainedSystems
    hα₀ hα₁ hβ₀ hβ₁ hz hz_arg hw hw_arg
  refine ⟨hnash, hval.symm.trans (by norm_num)⟩

/-- Counterexample: the imaginary-part elimination condition fails on column $2$ of
`example81Matrix` ($\mathrm{Im}((z^0)^T A e^3) = 0 \neq \frac{4}{5} =
\mathrm{Im}((z^0)^T A e^1)$). -/
theorem im_dotProduct_example81Matrix_col2_ne_col0 :
    (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 2 1)).im = 0 ∧
      (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 0 1)).im = 4 / 5 ∧
      (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 2 1)).im ≠
        (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 0 1)).im := by
  have h2 : (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 2 1)).im = 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have h0 : (star (star example81Z0) ⬝ᵥ (example81Matrix *ᵥ Pi.single 0 1)).im = 4 / 5 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  exact ⟨h2, h0, by rw [h2, h0]; norm_num⟩

/-- Counterexample: $(\overline{z^0}, (w^0, 0))$ is not a complex Nash equilibrium of the full
$2 \times 3$ game `example81Matrix` since player $II$ deviates to $\eta_{1,3} \in S^3_{5\pi/12}$
for payoff $\frac{29 - 4\sqrt{3}}{10} < \frac{12}{5}$. -/
theorem not_isComplexNashEquilibrium_example81Matrix :
    ¬ IsComplexNashEquilibrium example81Matrix (Real.pi / 4) (5 * Real.pi / 12)
        (star example81Z0) (Fin.snoc example81W0 0) := by
  have ⟨_, _, hβ₀, hβ₁⟩ := example81_angle_bounds
  have ⟨hs1, _⟩ := sqrt_three_bounds
  intro hne
  obtain ⟨hz_mem, _, hsaddle⟩ := isComplexNashEquilibrium_iff.mp hne
  have hdev := (hsaddle (star example81Z0) hz_mem
    (purePairStrategy (5 * Real.pi / 12) 0 2)
    (purePairStrategy_mem_mixedStrategySet hβ₀ hβ₁ 0 2)).2
  have hcur :
      complexPayoff example81Matrix (star example81Z0) (Fin.snoc example81W0 0) = 12 / 5 := by
    simp [complexPayoff_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
      Fin.snoc]
    norm_num
  have hnew : complexPayoff example81Matrix (star example81Z0)
      (purePairStrategy (5 * Real.pi / 12) 0 2) = (29 - 4 * Real.sqrt 3) / 10 := by
    simp [complexPayoff_def, purePairStrategy_apply, argParam_five_pi_div_twelve,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  rw [hcur, hnew] at hdev; linarith

/-- Strict value counterexample: the true game value of the full $2 \times 3$ game
`example81Matrix` at $\alpha = \frac{\pi}{4}$, $\beta = \frac{5\pi}{12}$ is strictly smaller than
the reduced-submatrix value $\frac{12}{5}$. -/
theorem gameValue_example81Matrix_lt :
    gameValue example81Matrix (Real.pi / 4) (5 * Real.pi / 12) < 12 / 5 := by
  have ⟨hα₀, hα₁, hβ₀, hβ₁⟩ := example81_angle_bounds
  have ⟨hs1, _⟩ := sqrt_three_bounds
  let wStar : Fin 3 → ℂ :=
    ![(77 / 100 : ℂ) + (1177 / 2000 : ℂ) * Complex.I,
      (9 / 40 : ℂ) - (114 / 200 : ℂ) * Complex.I,
      (1 / 200 : ℂ) - (37 / 2000 : ℂ) * Complex.I]
  have hwStar : wStar ∈ mixedStrategySet 3 (5 * Real.pi / 12) := by
    rw [mem_mixedStrategySet_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [abs_arg_le_iff_abs_im_le_re_mul_tan hβ₀ hβ₁, tan_five_pi_div_twelve]
      fin_cases j <;> simp [wStar] <;> norm_num <;> linarith
    · simp [wStar, Fin.sum_univ_three]; ring
  rw [gameValue_eq_mixedUpperValue example81Matrix hα₀ hα₁ hβ₀ hβ₁]
  refine (mixedUpperValue_le_sup'_pureStrategyVec
    example81Matrix hα₀ hα₁ hβ₀ hβ₁ hwStar).trans_lt ?_
  rw [Finset.sup'_lt_iff]
  intro i _
  fin_cases i <;>
    simp [wStar, complexPayoff_def, pureStrategyVec_fin2_0, pureStrategyVec_fin2_1,
      pureStrategyVec_fin2_2, pureStrategyVec_fin2_3, purePairStrategy_apply,
      argParam_pi_div_four, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    norm_num

end Papers.arxiv_2204_02277
