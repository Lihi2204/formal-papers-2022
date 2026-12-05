module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Vito Fragnelli, Stefano
   Moretti, "Lexicographic Ranking based on Minimal Winning Coalitions", arXiv:2207.07302 (v2),
   https://arxiv.org/abs/2207.07302. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07302.Duality
public import Papers.arxiv_2207_07302.Uniqueness

import Mathlib.Tactic.FinCases

/-!
# Dual Axiomatic Characterization and Non-Self-Duality

This module formalizes the dual axiomatic characterization and non-self-duality results from the
second half of Section 5 (`\label{sec:dual}`, `main.tex`,
lines 742–815) of Michele Aleandri, Vito Fragnelli, and Stefano Moretti, *Lexicographic Ranking
based on Minimal Winning Coalitions* (`arXiv:2207.07302v2`), using only standard Lean axioms:

- **Dual ranking solution involution**: `dualRankingSolution` (`R ↦ (fun v ↦ R v.dual)`) with
  `dualRankingSolution_dual`.
- **Property DDM (`\label{DPD}`, lines 744–753)**: `SatisfiesDDM`, together with its equivalence
  to `SatisfiesDesirableMonotonicity` (`satisfiesDDM_iff_satisfiesDesirableMonotonicity`) and to
  `SatisfiesDesirableMonotonicity (dualRankingSolution R)`
  (`satisfiesDDM_iff_dualRankingSolution`).
- **Property DAMWC (`\label{DAMWC}`, lines 755–763)**: `IsDAMWCPair`, `SatisfiesDAMWC`, the
  literal single-direction formula `SatisfiesDAMWCLiteral`, and the refutation
  `not_satisfiesDAMWC_of_satisfiesDAMWCLiteral` showing that `SatisfiesDAMWCLiteral` does not
  imply `SatisfiesDAMWC`.
- **Property ILMWCD (`\label{IHCD}`, lines 766–775)**: `IsILMWCDExtension` and `SatisfiesILMWCD`
  (with the dual threshold $h$ over $\mathcal{W}^{v^*}_{\min}$), plus the literal `\mwcv`
  formula `IsILMWCDLiteralExtension` / `SatisfiesILMWCDLiteral` and a 3-player refutation
  `not_satisfiesILMWCDLiteral_criticalitySolution` on `ilmwcdCounterBaseGame` and
  `ilmwcdCounterExtGame`.
- **Theorem (`\label{dual2}`, lines 777–782) and Corollary (`\label{dual4}`, lines 788–790)**:
  `lrmDualSolution`, `eq_lrmDualSolution_of_axioms`, `eq_lrmDualSolution_iff`,
  `eq_criticalitySolution_of_axioms`, and `eq_criticalitySolution_iff`.
- **Example 12 (`\label{ex:Freixas}`, lines 796–813) and PGI remark (line 814)**:
  `example12Game`, `minBlockingCoalitions_example12Game`, `theta_example12Game`,
  `theta_dual_example12Game`, `lrmRanking_example12Game`, `lrmRanking_example12Game_dual`,
  `not_selfDual_example12Game`, and `pgi_not_satisfiesDM_remark`.

## Source correspondence

- `\label{DPD}` (`main.tex`, lines 744–753): `SatisfiesDDM`,
  `satisfiesDDM_iff_satisfiesDesirableMonotonicity`, `satisfiesDDM_iff_dualRankingSolution`.
- `\label{DAMWC}` (`main.tex`, lines 755–763): `IsDAMWCPair`, `SatisfiesDAMWC`,
  `SatisfiesDAMWCLiteral`, `satisfiesDAMWC_iff_dualRankingSolution`,
  `not_satisfiesDAMWC_of_satisfiesDAMWCLiteral`.
- `\label{IHCD}` (`main.tex`, lines 766–775): `IsILMWCDExtension`, `SatisfiesILMWCD`,
  `satisfiesILMWCD_iff_dualRankingSolution`, `IsILMWCDLiteralExtension`,
  `SatisfiesILMWCDLiteral`, `not_satisfiesILMWCDLiteral_criticalitySolution`.
- `\label{dual2}` (`main.tex`, lines 777–782): `lrmDualSolution`,
  `eq_lrmDualSolution_of_axioms`, `eq_lrmDualSolution_iff`.
- `\label{dual4}` (`main.tex`, lines 788–790): `eq_criticalitySolution_of_axioms`,
  `eq_criticalitySolution_iff`.
- `\label{ex:Freixas}` (`main.tex`, lines 796–813): `example12Game`,
  `minBlockingCoalitions_example12Game`, `theta_example12Game`, `theta_dual_example12Game`,
  `lrmRanking_example12Game`, `lrmRanking_example12Game_dual`, `not_selfDual_example12Game`.
- PGI remark (`main.tex`, line 814): `pgi_not_satisfiesDM_remark`.

## Formalization Notes

1. In Property DAMWC (`\label{DAMWC}`, `main.tex`, line 762), the displayed equivalence reads
   $i \, R^v \, j \iff i \, R^{v_\pi} \, j$ (`SatisfiesDAMWCLiteral`), parallel to `\label{AMWC}`
   on line 438, whereas the characterization proof via Theorem 1 requires preserving the full
   relative ranking between $i$ and $j$ (`SatisfiesDAMWC`). On `Fin 4`, `SatisfiesDAMWCLiteral`
   does not imply `SatisfiesDAMWC` (`not_satisfiesDAMWC_of_satisfiesDAMWCLiteral`).
2. In Property ILMWCD (`\label{IHCD}`, `main.tex`, line 767), the displayed formula for $h$ writes
   $\mathcal{W}^v_{\min}$ (`\mwcv`) before the immediately following prose specifies "the set
   $\mathcal{W}^{v^*}_{\min}$" and the proof of Theorem `\label{dual2}` puts "$v^*$ in the role of
   $v$" (line 781). Using the literal $\mathcal{W}^v_{\min}$ bound (`SatisfiesILMWCDLiteral`)
   fails even for `criticalitySolution` on a 3-player game
   (`not_satisfiesILMWCDLiteral_criticalitySolution`).
3. Line 778 prints "for all $v \in \mwcv$" where $v \in \mathcal{SG}^N$ is
   intended.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Dual ranking solution involution -/

section DualSolution

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The dual ranking solution associated to a ranking solution `R`, defined on every simple game
`v` by `(dualRankingSolution R) v = R v.dual`
(`main.tex`, line 778). -/
def dualRankingSolution (R : RankingSolution N) : RankingSolution N :=
  fun v ↦ R v.dual

/-- Definitional expansion of `dualRankingSolution`. -/
theorem dualRankingSolution_def (R : RankingSolution N) :
    dualRankingSolution R = fun v ↦ R v.dual := by
  rfl

/-- Evaluation of `dualRankingSolution R` on a simple game `v`. -/
@[simp, grind =]
theorem dualRankingSolution_apply (R : RankingSolution N) (v : SimpleGame N) :
    dualRankingSolution R v = R v.dual := by
  rfl

/-- Applying `dualRankingSolution` twice recovers `R`, since `v.dual.dual = v`. -/
@[simp]
theorem dualRankingSolution_dual (R : RankingSolution N) :
    dualRankingSolution (dualRankingSolution R) = R := by
  funext v
  rw [dualRankingSolution_apply, dualRankingSolution_apply,
    GameTheory.Coalition.SimpleGame.dual_dual]

end DualSolution

/-! ### 2. Dual axioms: DDM, DAMWC, ILMWCD -/

section DualAxioms

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Property DDM (`\label{DPD}`, Dual Desirable Monotonicity,
`main.tex`, lines 744–753): a ranking solution $R$ satisfies DDM
if $i \sim^{v^*} j \implies i \, I^v \, j$ and $i \succ^{v^*} j \implies i \, P^v \, j$ for every
simple game $v \in \mathcal{SG}^N$ and all $i, j \in N$. -/
def SatisfiesDDM (R : RankingSolution N) : Prop :=
  ∀ (v : SimpleGame N) (i j : N),
    (v.dual.EquallyDesirable i j → (R v).Indiff i j) ∧
    (v.dual.StrictlyDesirable i j → (R v).Strict i j)

/-- Definitional expansion of `SatisfiesDDM`. -/
theorem satisfiesDDM_def (R : RankingSolution N) :
    SatisfiesDDM R =
      (∀ (v : SimpleGame N) (i j : N),
        (v.dual.EquallyDesirable i j → (R v).Indiff i j) ∧
        (v.dual.StrictlyDesirable i j → (R v).Strict i j)) := by
  rfl

/-- Logical characterization of `SatisfiesDDM`. -/
@[simp, grind =]
theorem satisfiesDDM_iff {R : RankingSolution N} :
    SatisfiesDDM R ↔
      ∀ (v : SimpleGame N) (i j : N),
        (v.dual.EquallyDesirable i j → (R v).Indiff i j) ∧
        (v.dual.StrictlyDesirable i j → (R v).Strict i j) := by
  rw [satisfiesDDM_def]

/-- Equivalence of Properties DM and DDM, following Proposition 4
(`\label{desdual}`, `main.tex`, line 783). -/
theorem satisfiesDDM_iff_satisfiesDesirableMonotonicity (R : RankingSolution N) :
    SatisfiesDDM R ↔ SatisfiesDesirableMonotonicity R := by
  simp only [satisfiesDDM_iff, satisfiesDesirableMonotonicity_iff,
    GameTheory.Coalition.SimpleGame.equallyDesirable_dual_iff,
    GameTheory.Coalition.SimpleGame.strictlyDesirable_dual_iff]

/-- A ranking solution `R` satisfies Property DDM if and only if `dualRankingSolution R` satisfies
Property DM. -/
theorem satisfiesDDM_iff_dualRankingSolution (R : RankingSolution N) :
    SatisfiesDDM R ↔ SatisfiesDesirableMonotonicity (dualRankingSolution R) := by
  rw [satisfiesDDM_iff, satisfiesDesirableMonotonicity_iff]
  refine ⟨fun h v i j ↦ ?_, fun h v i j ↦ ?_⟩
  · have hv := h v.dual i j
    rw [GameTheory.Coalition.SimpleGame.dual_dual] at hv
    rw [dualRankingSolution_apply]
    exact hv
  · have hv := h v.dual i j
    rw [dualRankingSolution_apply, GameTheory.Coalition.SimpleGame.dual_dual] at hv
    exact hv

/-- Hypothesis of Property DAMWC (`\label{DAMWC}`, `main.tex`,
lines 755–760): $\pi$ is a cardinality-preserving bijection on $2^{N \setminus \{i, j\}}$ such
that $(v^*, v_\pi^*, i, j, \pi)$ is an AMWC pair. -/
def IsDAMWCPair (v v_π : SimpleGame N) (i j : N)
    (π : Equiv.Perm (SubcoalitionWithout N i j)) : Prop :=
  IsAMWCPair v.dual v_π.dual i j π

/-- Definitional expansion of `IsDAMWCPair`. -/
theorem isDAMWCPair_def (v v_π : SimpleGame N) (i j : N)
    (π : Equiv.Perm (SubcoalitionWithout N i j)) :
    IsDAMWCPair v v_π i j π = IsAMWCPair v.dual v_π.dual i j π := by
  rfl

/-- Logical characterization of `IsDAMWCPair`. -/
@[simp, grind =]
theorem isDAMWCPair_iff {v v_π : SimpleGame N} {i j : N}
    {π : Equiv.Perm (SubcoalitionWithout N i j)} :
    IsDAMWCPair v v_π i j π ↔ IsAMWCPair v.dual v_π.dual i j π := by
  rw [isDAMWCPair_def]

/-- Property DAMWC (`\label{DAMWC}`, Dual Anonymity of Minimal Winning Coalitions,
`main.tex`, lines 755–763): a ranking solution $R$ satisfies
DAMWC if whenever $(v, v_\pi, i, j, \pi)$ is a DAMWC pair, the relative ranking between $i$ and
$j$ is preserved between $v$ and $v_\pi$ ($i \, R^v \, j \iff i \, R^{v_\pi} \, j$ and
$j \, R^v \, i \iff j \, R^{v_\pi} \, i$). -/
def SatisfiesDAMWC (R : RankingSolution N) : Prop :=
  ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
    IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i)

/-- Definitional expansion of `SatisfiesDAMWC`. -/
theorem satisfiesDAMWC_def (R : RankingSolution N) :
    SatisfiesDAMWC R =
      (∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i)) := by
  rfl

/-- Logical characterization of `SatisfiesDAMWC`. -/
@[simp, grind =]
theorem satisfiesDAMWC_iff {R : RankingSolution N} :
    SatisfiesDAMWC R ↔
      ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i) := by
  rw [satisfiesDAMWC_def]

/-- Under Property DAMWC, the symmetric part (`Indiff`) is preserved between $v$ and $v_\pi$. -/
theorem SatisfiesDAMWC.indiff_iff {R : RankingSolution N} (hR : SatisfiesDAMWC R)
    {v v_π : SimpleGame N} {i j : N} {π : Equiv.Perm (SubcoalitionWithout N i j)}
    (hπ : IsDAMWCPair v v_π i j π) :
    (R v).Indiff i j ↔ (R v_π).Indiff i j := by
  have h := (satisfiesDAMWC_iff.mp hR) v v_π i j π hπ
  simp only [GameTheory.WeakOrderPref.indiff_iff, h.1, h.2]

/-- Under Property DAMWC, the asymmetric part (`Strict`) is preserved between $v$ and $v_\pi$. -/
theorem SatisfiesDAMWC.strict_iff {R : RankingSolution N} (hR : SatisfiesDAMWC R)
    {v v_π : SimpleGame N} {i j : N} {π : Equiv.Perm (SubcoalitionWithout N i j)}
    (hπ : IsDAMWCPair v v_π i j π) :
    (R v).Strict i j ↔ (R v_π).Strict i j := by
  have h := (satisfiesDAMWC_iff.mp hR) v v_π i j π hπ
  simp only [GameTheory.WeakOrderPref.strict_iff, h.1, h.2]

/-- The single-direction condition $i \, R^v \, j \iff i \, R^{v_\pi} \, j$ printed literally on
`main.tex` line 762. -/
def SatisfiesDAMWCLiteral (R : RankingSolution N) : Prop :=
  ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
    IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j)

/-- `SatisfiesDAMWC` implies `SatisfiesDAMWCLiteral`. -/
theorem SatisfiesDAMWC.satisfiesDAMWCLiteral {R : RankingSolution N} (hR : SatisfiesDAMWC R) :
    SatisfiesDAMWCLiteral R :=
  fun v v_π i j π hπ ↦ ((satisfiesDAMWC_iff.mp hR) v v_π i j π hπ).1

/-- Definitional expansion of `SatisfiesDAMWCLiteral`. -/
theorem satisfiesDAMWCLiteral_def (R : RankingSolution N) :
    SatisfiesDAMWCLiteral R =
      (∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j)) := by
  rfl

/-- Logical characterization of `SatisfiesDAMWCLiteral`. -/
@[simp, grind =]
theorem satisfiesDAMWCLiteral_iff {R : RankingSolution N} :
    SatisfiesDAMWCLiteral R ↔
      ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsDAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) := by
  rw [satisfiesDAMWCLiteral_def]

/-- A ranking solution `R` satisfies Property DAMWC if and only if `dualRankingSolution R`
satisfies Property AMWC. -/
theorem satisfiesDAMWC_iff_dualRankingSolution (R : RankingSolution N) :
    SatisfiesDAMWC R ↔ SatisfiesAMWC (dualRankingSolution R) := by
  rw [satisfiesDAMWC_iff, satisfiesAMWC_iff]
  refine ⟨fun h v v_π i j π hπ ↦ ?_, fun h v v_π i j π hπ ↦ ?_⟩
  · have hv := h v.dual v_π.dual i j π
      (by rw [isDAMWCPair_iff, GameTheory.Coalition.SimpleGame.dual_dual,
        GameTheory.Coalition.SimpleGame.dual_dual]; exact hπ)
    simpa only [dualRankingSolution_apply] using hv
  · have hv := h v.dual v_π.dual i j π (isDAMWCPair_iff.mp hπ)
    simpa only [dualRankingSolution_apply, GameTheory.Coalition.SimpleGame.dual_dual] using hv

/-- A ranking solution `R` satisfies `SatisfiesDAMWCLiteral` if and only if
`dualRankingSolution R` satisfies `SatisfiesAMWCLiteral`. -/
theorem satisfiesDAMWCLiteral_iff_dualRankingSolution (R : RankingSolution N) :
    SatisfiesDAMWCLiteral R ↔ SatisfiesAMWCLiteral (dualRankingSolution R) := by
  rw [satisfiesDAMWCLiteral_iff, satisfiesAMWCLiteral_iff]
  refine ⟨fun h v v_π i j π hπ ↦ ?_, fun h v v_π i j π hπ ↦ ?_⟩
  · have hv := h v.dual v_π.dual i j π
      (by rw [isDAMWCPair_iff, GameTheory.Coalition.SimpleGame.dual_dual,
        GameTheory.Coalition.SimpleGame.dual_dual]; exact hπ)
    simpa only [dualRankingSolution_apply] using hv
  · have hv := h v.dual v_π.dual i j π (isDAMWCPair_iff.mp hπ)
    simpa only [dualRankingSolution_apply, GameTheory.Coalition.SimpleGame.dual_dual] using hv

/-- Dual counterexample showing that the literal single-direction formula `SatisfiesDAMWCLiteral`
on `main.tex` line 762 is strictly weaker than `SatisfiesDAMWC`
(obtained by dualizing `not_satisfiesAMWC_of_satisfiesAMWCLiteral` via
`dualRankingSolution`). -/
theorem not_satisfiesDAMWC_of_satisfiesDAMWCLiteral :
    ∃ (R : RankingSolution (Fin 4)) (v v_π : SimpleGame (Fin 4))
      (π : Equiv.Perm (SubcoalitionWithout (Fin 4) 0 1)),
      IsDAMWCPair v v_π 0 1 π ∧
      SatisfiesDAMWCLiteral R ∧
      (R v).Indiff 0 1 ∧
      (R v_π).Strict 0 1 ∧
      ¬ SatisfiesDAMWC R := by
  obtain ⟨R₀, v₀, v₀_π, π, hpair, hLit, hIndiff, hStrict, hNotAMWC⟩ :=
    not_satisfiesAMWC_of_satisfiesAMWCLiteral
  refine ⟨dualRankingSolution R₀, v₀.dual, v₀_π.dual, π, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDAMWCPair_iff, GameTheory.Coalition.SimpleGame.dual_dual,
      GameTheory.Coalition.SimpleGame.dual_dual]
    exact hpair
  · rwa [satisfiesDAMWCLiteral_iff_dualRankingSolution, dualRankingSolution_dual]
  · simpa only [dualRankingSolution_apply, GameTheory.Coalition.SimpleGame.dual_dual] using hIndiff
  · simpa only [dualRankingSolution_apply, GameTheory.Coalition.SimpleGame.dual_dual] using hStrict
  · rwa [satisfiesDAMWC_iff_dualRankingSolution, dualRankingSolution_dual]

/-- Hypothesis of Property ILMWCD (`\label{IHCD}`, `main.tex`,
lines 766–775): $v'$ is obtained from $v$ by adjoining to $\mathcal{W}^{v^*}_{\min}$ a family
$\mathcal{S}_h$ of minimal winning coalitions in $v'^*$ of cardinality strictly greater than
$h = \max\{|S| : S \in \mathcal{W}^{v^*}_{\min} \text{ and } S \cap \{i, j\} \neq \varnothing\}$
(matching the prose "in the set $\mathcal{W}^{v^*}_{\min}$" on line 767 and the proof of Theorem
`\label{dual2}` "with $v^*$ in the role of $v$" on line 781). -/
def IsILMWCDExtension (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)) : Prop :=
  IsILMWCExtension v.dual v'.dual i j 𝒮_h

/-- Definitional expansion of `IsILMWCDExtension`. -/
theorem isILMWCDExtension_def (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)) :
    IsILMWCDExtension v v' i j 𝒮_h = IsILMWCExtension v.dual v'.dual i j 𝒮_h := by
  rfl

/-- Logical characterization of `IsILMWCDExtension`. -/
@[simp, grind =]
theorem isILMWCDExtension_iff {v v' : SimpleGame N} {i j : N} {𝒮_h : Finset (Finset N)} :
    IsILMWCDExtension v v' i j 𝒮_h ↔ IsILMWCExtension v.dual v'.dual i j 𝒮_h := by
  rw [isILMWCDExtension_def]

/-- Property ILMWCD (`\label{IHCD}`, Independence of Larger Minimal Winning Coalitions in the
Dual, `main.tex`, lines 766–775): a ranking solution $R$ satisfies
ILMWCD if whenever $(v, v', i, j, \mathcal{S}_h)$ is an ILMWCD extension,
$i \, P^v \, j \implies i \, P^{v'} \, j$. -/
def SatisfiesILMWCD (R : RankingSolution N) : Prop :=
  ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
    IsILMWCDExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j

/-- Definitional expansion of `SatisfiesILMWCD`. -/
theorem satisfiesILMWCD_def (R : RankingSolution N) :
    SatisfiesILMWCD R =
      (∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCDExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j) := by
  rfl

/-- Logical characterization of `SatisfiesILMWCD`. -/
@[simp, grind =]
theorem satisfiesILMWCD_iff {R : RankingSolution N} :
    SatisfiesILMWCD R ↔
      ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCDExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j := by
  rw [satisfiesILMWCD_def]

/-- A ranking solution `R` satisfies Property ILMWCD if and only if `dualRankingSolution R`
satisfies Property ILMWC. -/
theorem satisfiesILMWCD_iff_dualRankingSolution (R : RankingSolution N) :
    SatisfiesILMWCD R ↔ SatisfiesILMWC (dualRankingSolution R) := by
  rw [satisfiesILMWCD_iff, satisfiesILMWC_iff]
  refine ⟨fun h v v' i j 𝒮_h hext hP ↦ ?_, fun h v v' i j 𝒮_h hext hP ↦ ?_⟩
  · have hv := h v.dual v'.dual i j 𝒮_h
      (by rw [isILMWCDExtension_iff, GameTheory.Coalition.SimpleGame.dual_dual,
        GameTheory.Coalition.SimpleGame.dual_dual]; exact hext)
    simpa only [dualRankingSolution_apply] using hv hP
  · have hv := h v.dual v'.dual i j 𝒮_h (isILMWCDExtension_iff.mp hext)
    rw [dualRankingSolution_apply, dualRankingSolution_apply,
      GameTheory.Coalition.SimpleGame.dual_dual, GameTheory.Coalition.SimpleGame.dual_dual] at hv
    exact hv hP

/-- The literal extension condition from the displayed formula on
`main.tex` line 767, which puts
$\mathcal{W}^v_{\min}$ rather than $\mathcal{W}^{v^*}_{\min}$ into $h$ while forming
$\mathcal{W}^{v'^*}_{\min} = \mathcal{W}^{v^*}_{\min} \cup \mathcal{S}_h$. -/
def IsILMWCDLiteralExtension (v v' : SimpleGame N) (i j : N)
    (𝒮_h : Finset (Finset N)) : Prop :=
  (∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
  v'.dual.minWinningCoalitions = v.dual.minWinningCoalitions ∪ 𝒮_h

/-- Definitional expansion of `IsILMWCDLiteralExtension`. -/
theorem isILMWCDLiteralExtension_def (v v' : SimpleGame N) (i j : N)
    (𝒮_h : Finset (Finset N)) :
    IsILMWCDLiteralExtension v v' i j 𝒮_h =
      ((∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
      v'.dual.minWinningCoalitions = v.dual.minWinningCoalitions ∪ 𝒮_h) := by
  rfl

/-- Logical characterization of `IsILMWCDLiteralExtension`. -/
@[simp, grind =]
theorem isILMWCDLiteralExtension_iff {v v' : SimpleGame N} {i j : N}
    {𝒮_h : Finset (Finset N)} :
    IsILMWCDLiteralExtension v v' i j 𝒮_h ↔
      (∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
      v'.dual.minWinningCoalitions = v.dual.minWinningCoalitions ∪ 𝒮_h := by
  rw [isILMWCDLiteralExtension_def]

/-- Literal Property ILMWCD condition obtained from the `\mwcv` typo on
`main.tex` line 767. -/
def SatisfiesILMWCDLiteral (R : RankingSolution N) : Prop :=
  ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
    IsILMWCDLiteralExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j

/-- Definitional expansion of `SatisfiesILMWCDLiteral`. -/
theorem satisfiesILMWCDLiteral_def (R : RankingSolution N) :
    SatisfiesILMWCDLiteral R =
      (∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCDLiteralExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j) := by
  rfl

/-- Logical characterization of `SatisfiesILMWCDLiteral`. -/
@[simp, grind =]
theorem satisfiesILMWCDLiteral_iff {R : RankingSolution N} :
    SatisfiesILMWCDLiteral R ↔
      ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCDLiteralExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j := by
  rw [satisfiesILMWCDLiteral_def]

end DualAxioms

/-! ### 3. Literal `\mwcv` typo counterexample for Property ILMWCD (`Fin 3`) -/

section ILMWCDLiteralCounterexample

/-- Minimal winning coalitions `{{0}, {2}}` for the 3-player base game `ilmwcdCounterBaseGame`
refuting the literal `\mwcv` formulation of Property ILMWCD (`main.tex`, line 767). -/
@[expose]
def ilmwcdCounterBaseMinCoalitions : Finset (Finset (Fin 3)) :=
  {{0}, {2}}

/-- Base 3-player simple game $v$ with $\mathcal{W}^v_{\min} = \{\{0\}, \{2\}\}$
(hence $\mathcal{W}^{v^*}_{\min} = \{\{0, 2\}\}$). -/
def ilmwcdCounterBaseGame : SimpleGame (Fin 3) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ilmwcdCounterBaseMinCoalitions
    (by decide) (by decide)

/-- Definitional expansion of `ilmwcdCounterBaseGame`. -/
theorem ilmwcdCounterBaseGame_def :
    ilmwcdCounterBaseGame =
      GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ilmwcdCounterBaseMinCoalitions
        (by decide) (by decide) := by
  rfl

/-- Winning coalition membership in `ilmwcdCounterBaseGame`. -/
@[simp]
theorem mem_ilmwcdCounterBaseGame_winning_iff {S : Finset (Fin 3)} :
    S ∈ ilmwcdCounterBaseGame.winning ↔ ∃ W ∈ ilmwcdCounterBaseMinCoalitions, W ⊆ S := by
  rw [ilmwcdCounterBaseGame_def, GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- The minimal winning coalitions of `ilmwcdCounterBaseGame` are `{{0}, {2}}`. -/
@[simp]
theorem minWinningCoalitions_ilmwcdCounterBaseGame :
    ilmwcdCounterBaseGame.minWinningCoalitions = ilmwcdCounterBaseMinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    (by decide) (by decide) (by
      change ∀ A ∈ ilmwcdCounterBaseMinCoalitions,
        ∀ B ∈ ilmwcdCounterBaseMinCoalitions, A ≠ B → ¬ A ⊆ B
      decide)

/-- The minimal winning coalitions of `ilmwcdCounterBaseGame.dual` are `{{0, 2}}`. -/
theorem minWinningCoalitions_ilmwcdCounterBaseGame_dual :
    ilmwcdCounterBaseGame.dual.minWinningCoalitions = {{0, 2}} := by
  ext B
  rw [GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
    GameTheory.Coalition.SimpleGame.mem_minBlockingCoalitions]
  simp only [GameTheory.Coalition.SimpleGame.isBlocking_iff,
    mem_ilmwcdCounterBaseGame_winning_iff]
  revert B
  decide

/-- Dual minimal winning coalitions `{{0, 2}, {1, 2}}` for the 3-player extended game
`ilmwcdCounterExtGame`. -/
@[expose]
def ilmwcdCounterExtDualMinCoalitions : Finset (Finset (Fin 3)) :=
  {{0, 2}, {1, 2}}

/-- Extended 3-player simple game $v'$ whose dual minimal winning coalitions are
$\mathcal{W}^{v'^*}_{\min} = \{\{0, 2\}, \{1, 2\}\}$. -/
def ilmwcdCounterExtGame : SimpleGame (Fin 3) :=
  (GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ilmwcdCounterExtDualMinCoalitions
    (by decide) (by decide)).dual

/-- Definitional expansion of `ilmwcdCounterExtGame`. -/
theorem ilmwcdCounterExtGame_def :
    ilmwcdCounterExtGame =
      (GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ilmwcdCounterExtDualMinCoalitions
        (by decide) (by decide)).dual := by
  rfl

/-- The minimal winning coalitions of `ilmwcdCounterExtGame.dual` are `{{0, 2}, {1, 2}}`. -/
theorem minWinningCoalitions_ilmwcdCounterExtGame_dual :
    ilmwcdCounterExtGame.dual.minWinningCoalitions = ilmwcdCounterExtDualMinCoalitions := by
  rw [ilmwcdCounterExtGame_def, GameTheory.Coalition.SimpleGame.dual_dual]
  exact GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    (by decide) (by decide) (by
      change ∀ A ∈ ilmwcdCounterExtDualMinCoalitions,
        ∀ B ∈ ilmwcdCounterExtDualMinCoalitions, A ≠ B → ¬ A ⊆ B
      decide)

/-- `(ilmwcdCounterBaseGame, ilmwcdCounterExtGame, 0, 1, {{1, 2}})` is a valid
`IsILMWCDLiteralExtension`, since `ilmwcdCounterBaseGame.maxCoalitionSizePair 0 1 = 1 < 2`. -/
theorem isILMWCDLiteralExtension_counter :
    IsILMWCDLiteralExtension ilmwcdCounterBaseGame ilmwcdCounterExtGame 0 1 {{1, 2}} := by
  rw [isILMWCDLiteralExtension_iff]
  refine ⟨?_, ?_⟩
  · simp only [SimpleGame.maxCoalitionSizePair_def, minWinningCoalitions_ilmwcdCounterBaseGame]
    decide
  · rw [minWinningCoalitions_ilmwcdCounterExtGame_dual,
      minWinningCoalitions_ilmwcdCounterBaseGame_dual]
    decide

/-- Under `criticalitySolution`, player `0` strictly beats player `1` in
`ilmwcdCounterBaseGame`. -/
theorem criticalityAsymm_ilmwcdCounterBaseGame :
    (criticalitySolution ilmwcdCounterBaseGame).Strict 0 1 := by
  rw [← criticalityAsymm_def, criticalityAsymm_iff, lexGt_iff]
  refine ⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩
  · have ht0 : t.val = 0 := by change t.val < 1 at ht; omega
    simp only [SimpleGame.thetaStar_apply, SimpleGame.blockingSizeCount_eq_card_filter,
      ← GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
      minWinningCoalitions_ilmwcdCounterBaseGame_dual, ht0]
    decide
  · simp only [SimpleGame.thetaStar_apply, SimpleGame.blockingSizeCount_eq_card_filter,
      ← GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
      minWinningCoalitions_ilmwcdCounterBaseGame_dual]
    decide

/-- Under `criticalitySolution`, players `0` and `1` are indifferent in
`ilmwcdCounterExtGame`. -/
theorem criticalitySymm_ilmwcdCounterExtGame :
    (criticalitySolution ilmwcdCounterExtGame).Indiff 0 1 := by
  rw [← criticalitySymm_def, criticalitySymm_iff]
  ext m
  simp only [SimpleGame.thetaStar_apply, SimpleGame.blockingSizeCount_eq_card_filter,
    ← GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
    minWinningCoalitions_ilmwcdCounterExtGame_dual, ilmwcdCounterExtDualMinCoalitions]
  revert m
  decide

/-- Refutation of the literal `\mwcv` formulation of Property ILMWCD
(`main.tex`, line 767): `criticalitySolution` on `Fin 3` violates
`SatisfiesILMWCDLiteral`. -/
theorem not_satisfiesILMWCDLiteral_criticalitySolution :
    ¬ SatisfiesILMWCDLiteral (criticalitySolution (N := Fin 3)) := by
  intro hLit
  have hStrict : (criticalitySolution ilmwcdCounterExtGame).Strict 0 1 :=
    (satisfiesILMWCDLiteral_iff.mp hLit) ilmwcdCounterBaseGame ilmwcdCounterExtGame 0 1 {{1, 2}}
      isILMWCDLiteralExtension_counter criticalityAsymm_ilmwcdCounterBaseGame
  have hIndiff := criticalitySymm_ilmwcdCounterExtGame
  rw [GameTheory.WeakOrderPref.strict_iff] at hStrict
  rw [GameTheory.WeakOrderPref.indiff_iff] at hIndiff
  exact hStrict.2 hIndiff.2

end ILMWCDLiteralCounterexample

/-! ### 4. Theorem and Corollary -/

section DualCharacterizationTheorems

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The dual LRM solution $R_{\boldsymbol{l}'}$ defined by
$R_{\boldsymbol{l}'}^v = R_{\boldsymbol{l}}^{v^*}$ (`main.tex`,
line 778). -/
noncomputable def lrmDualSolution : RankingSolution N :=
  fun v ↦ lrmSolution v.dual

/-- Definitional expansion of `lrmDualSolution`. -/
theorem lrmDualSolution_def :
    (lrmDualSolution : RankingSolution N) = fun v ↦ lrmSolution v.dual := by
  rfl

/-- Evaluation of `lrmDualSolution` on a simple game `v`. -/
@[simp, grind =]
theorem lrmDualSolution_apply (v : SimpleGame N) :
    lrmDualSolution v = lrmSolution v.dual := by
  rfl

/-- `lrmDualSolution` equals `dualRankingSolution lrmSolution`. -/
theorem lrmDualSolution_eq_dualRankingSolution :
    (lrmDualSolution : RankingSolution N) = dualRankingSolution lrmSolution := by
  rfl

/-- Coincidence $R_{\boldsymbol{l}'} = R_{\boldsymbol{c}}$ (`main.tex`, line 783, via
Proposition 3 `\label{prop:coinc}`). -/
theorem lrmDualSolution_eq_criticalitySolution :
    (lrmDualSolution : RankingSolution N) = criticalitySolution := by
  funext v
  exact (criticalitySolution_eq_lrmSolution_dual v).symm

/-- `lrmDualSolution` satisfies Property DDM. -/
theorem satisfiesDDM_lrmDualSolution : SatisfiesDDM (lrmDualSolution (N := N)) := by
  rw [lrmDualSolution_eq_dualRankingSolution, satisfiesDDM_iff_dualRankingSolution,
    dualRankingSolution_dual]
  exact satisfiesDesirableMonotonicity_lrmSolution

/-- `lrmDualSolution` satisfies Property DAMWC. -/
theorem satisfiesDAMWC_lrmDualSolution : SatisfiesDAMWC (lrmDualSolution (N := N)) := by
  rw [lrmDualSolution_eq_dualRankingSolution, satisfiesDAMWC_iff_dualRankingSolution,
    dualRankingSolution_dual]
  exact satisfiesAMWC_lrmSolution

/-- `lrmDualSolution` satisfies Property ILMWCD. -/
theorem satisfiesILMWCD_lrmDualSolution : SatisfiesILMWCD (lrmDualSolution (N := N)) := by
  rw [lrmDualSolution_eq_dualRankingSolution, satisfiesILMWCD_iff_dualRankingSolution,
    dualRankingSolution_dual]
  exact satisfiesILMWC_lrmSolution

/-- Theorem (`\label{dual2}`, uniqueness direction, `main.tex`,
lines 777–782): any ranking solution `R` satisfying Properties DDM, DAMWC, and ILMWCD equals
`lrmDualSolution`. -/
theorem eq_lrmDualSolution_of_axioms {R : RankingSolution N}
    (hDDM : SatisfiesDDM R) (hDAMWC : SatisfiesDAMWC R) (hILMWCD : SatisfiesILMWCD R) :
    R = lrmDualSolution := by
  have h := eq_lrmSolution_of_axioms
    ((satisfiesDDM_iff_dualRankingSolution R).mp hDDM)
    ((satisfiesDAMWC_iff_dualRankingSolution R).mp hDAMWC)
    ((satisfiesILMWCD_iff_dualRankingSolution R).mp hILMWCD)
  rw [← dualRankingSolution_dual R, h, ← lrmDualSolution_eq_dualRankingSolution]

/-- Theorem (`\label{dual2}`, `main.tex`, lines 777–782):
The dual LRM solution $R_{\boldsymbol{l}'}$ ($R_{\boldsymbol{l}'}^v = R_{\boldsymbol{l}}^{v^*}$)
is the unique ranking solution that fulfils Properties DDM, DAMWC, and ILMWCD. -/
theorem eq_lrmDualSolution_iff (R : RankingSolution N) :
    (SatisfiesDDM R ∧ SatisfiesDAMWC R ∧ SatisfiesILMWCD R) ↔ R = lrmDualSolution :=
  ⟨fun ⟨hDDM, hDAMWC, hILMWCD⟩ ↦ eq_lrmDualSolution_of_axioms hDDM hDAMWC hILMWCD,
   fun h ↦ h ▸ ⟨satisfiesDDM_lrmDualSolution,
     satisfiesDAMWC_lrmDualSolution, satisfiesILMWCD_lrmDualSolution⟩⟩

/-- Corollary (`\label{dual4}`, uniqueness direction, `main.tex`,
lines 788–790): any ranking solution `R` satisfying Properties DM, DAMWC, and ILMWCD equals
`criticalitySolution`. -/
theorem eq_criticalitySolution_of_axioms {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hDAMWC : SatisfiesDAMWC R)
    (hILMWCD : SatisfiesILMWCD R) :
    R = criticalitySolution := by
  rw [← lrmDualSolution_eq_criticalitySolution]
  exact eq_lrmDualSolution_of_axioms
    ((satisfiesDDM_iff_satisfiesDesirableMonotonicity R).mpr hDM) hDAMWC hILMWCD

/-- Corollary (`\label{dual4}`, `main.tex`, lines 788–790):
The criticality-based solution $R_{\boldsymbol{c}}$ is the unique ranking solution that fulfils
Properties DM, DAMWC, and ILMWCD. -/
theorem eq_criticalitySolution_iff (R : RankingSolution N) :
    (SatisfiesDesirableMonotonicity R ∧ SatisfiesDAMWC R ∧ SatisfiesILMWCD R) ↔
      R = criticalitySolution := by
  rw [← lrmDualSolution_eq_criticalitySolution, ← eq_lrmDualSolution_iff,
    satisfiesDDM_iff_satisfiesDesirableMonotonicity]

end DualCharacterizationTheorems

/-! ### 5. Example 12 and PGI remark (`main.tex`, line 814) -/

section Example12AndPGIRemark

/-- Minimal winning coalitions of Example 12 (`\label{ex:Freixas}`,
`main.tex`, lines 796–800) on $N = \{1, 2, 3, 4, 5\}$ (indexed by
`Fin 5` as `0..4`):
$\mathcal{W}^v_{\min} = \{\{1, 2, 3\}, \{1, 2, 4\}, \{1, 2, 5\}, \{1, 3, 4\}, \{3, 4, 5\}\}$. -/
@[expose]
def example12MinCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {2, 3, 4}}

/-- Definitional expansion of `example12MinCoalitions`. -/
theorem example12MinCoalitions_def :
    example12MinCoalitions = {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {2, 3, 4}} := rfl

/-- The simple game $(N, v)$ of Example 12 (`\label{ex:Freixas}`,
`main.tex`, lines 796–813). -/
def example12Game : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example12MinCoalitions
    (by decide) (by decide)

/-- Definitional expansion of `example12Game`. -/
theorem example12Game_def :
    example12Game = GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example12MinCoalitions
      (by decide) (by decide) := by
  rfl

/-- Winning coalition membership in `example12Game`. -/
@[simp]
theorem mem_example12Game_winning_iff {S : Finset (Fin 5)} :
    S ∈ example12Game.winning ↔ ∃ W ∈ example12MinCoalitions, W ⊆ S := by
  rw [example12Game_def, GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff]

/-- The minimal winning coalitions of `example12Game` are `example12MinCoalitions`. -/
@[simp]
theorem minWinningCoalitions_example12Game :
    example12Game.minWinningCoalitions = example12MinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    (by decide) (by decide) (by
      change ∀ A ∈ example12MinCoalitions, ∀ B ∈ example12MinCoalitions, A ≠ B → ¬ A ⊆ B
      decide)

/-- Minimal blocking coalitions of Example 12 (`\label{ex:Freixas}`,
`main.tex`, line 802):
$\mathcal{B}^v_{\min} = \{\{1, 3\}, \{1, 4\}, \{1, 5\}, \{2, 3\}, \{2, 4\}, \{3, 4, 5\}\}$. -/
theorem minBlockingCoalitions_example12Game :
    example12Game.minBlockingCoalitions =
      {{0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 3, 4}} := by
  ext B
  rw [GameTheory.Coalition.SimpleGame.mem_minBlockingCoalitions]
  simp only [GameTheory.Coalition.SimpleGame.isBlocking_iff, mem_example12Game_winning_iff]
  revert B
  decide

/-- The minimal winning coalition size profiles $\theta_v(i)$ for `example12Game`
(`main.tex`, lines 799–806). -/
theorem theta_example12Game (m : Fin 5) :
    example12Game.sizeCount 0 (m.val + 1) = (![0, 0, 4, 0, 0] : Fin 5 → ℕ) m ∧
    example12Game.sizeCount 1 (m.val + 1) = (![0, 0, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example12Game.sizeCount 2 (m.val + 1) = (![0, 0, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example12Game.sizeCount 3 (m.val + 1) = (![0, 0, 3, 0, 0] : Fin 5 → ℕ) m ∧
    example12Game.sizeCount 4 (m.val + 1) = (![0, 0, 2, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.sizeCount_eq_card_filter, minWinningCoalitions_example12Game]
  revert m
  decide

/-- The minimal winning coalition size profiles $\theta_{v^*}(i)$ for `example12Game.dual`
(`main.tex`, lines 802–810). -/
theorem theta_dual_example12Game (m : Fin 5) :
    SimpleGame.sizeCount example12Game.dual 0 (m.val + 1) = (![0, 3, 0, 0, 0] : Fin 5 → ℕ) m ∧
    SimpleGame.sizeCount example12Game.dual 1 (m.val + 1) = (![0, 2, 0, 0, 0] : Fin 5 → ℕ) m ∧
    SimpleGame.sizeCount example12Game.dual 2 (m.val + 1) = (![0, 2, 1, 0, 0] : Fin 5 → ℕ) m ∧
    SimpleGame.sizeCount example12Game.dual 3 (m.val + 1) = (![0, 2, 1, 0, 0] : Fin 5 → ℕ) m ∧
    SimpleGame.sizeCount example12Game.dual 4 (m.val + 1) = (![0, 1, 1, 0, 0] : Fin 5 → ℕ) m := by
  simp only [SimpleGame.sizeCount_eq_card_filter,
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual,
    minBlockingCoalitions_example12Game]
  revert m
  decide

/-- The LRM ranking on `example12Game` (`\label{ex:Freixas}`,
`main.tex`, lines 804–807):
$1 \, P_{\boldsymbol{l}}^v \, 2 \, I_{\boldsymbol{l}}^v \, 3 \, I_{\boldsymbol{l}}^v \, 4 \,
P_{\boldsymbol{l}}^v \, 5$. -/
theorem lrmRanking_example12Game :
    lrmAsymm example12Game 0 1 ∧
    lrmSymm example12Game 1 2 ∧
    lrmSymm example12Game 2 3 ∧
    lrmAsymm example12Game 3 4 := by
  simp only [lrmAsymm_iff, lrmSymm_iff, lexGt_iff, SimpleGame.theta_apply]
  have hm (t : Fin (Fintype.card (Fin 5))) : t.val < 5 :=
    Nat.lt_of_lt_of_eq t.isLt (Fintype.card_fin 5)
  refine ⟨⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩, ?_, ?_, ⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩⟩
  · rw [(theta_example12Game ⟨t.val, hm t⟩).1, (theta_example12Game ⟨t.val, hm t⟩).2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(theta_example12Game ⟨2, by omega⟩).1, (theta_example12Game ⟨2, by omega⟩).2.1]
    decide
  · ext t
    simp only [SimpleGame.theta_apply]
    rw [(theta_example12Game ⟨t.val, hm t⟩).2.1, (theta_example12Game ⟨t.val, hm t⟩).2.2.1]
  · ext t
    simp only [SimpleGame.theta_apply]
    rw [(theta_example12Game ⟨t.val, hm t⟩).2.2.1, (theta_example12Game ⟨t.val, hm t⟩).2.2.2.1]
  · rw [(theta_example12Game ⟨t.val, hm t⟩).2.2.2.1,
      (theta_example12Game ⟨t.val, hm t⟩).2.2.2.2]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(theta_example12Game ⟨2, by omega⟩).2.2.2.1,
      (theta_example12Game ⟨2, by omega⟩).2.2.2.2]
    decide

/-- The LRM ranking on `example12Game.dual` (`\label{ex:Freixas}`,
`main.tex`, lines 808–811):
$1 \, P_{\boldsymbol{l}}^{v^*} \, 3 \, I_{\boldsymbol{l}}^{v^*} \, 4 \, P_{\boldsymbol{l}}^{v^*}
\, 2 \, P_{\boldsymbol{l}}^{v^*} \, 5$. -/
theorem lrmRanking_example12Game_dual :
    lrmAsymm example12Game.dual 0 2 ∧
    lrmSymm example12Game.dual 2 3 ∧
    lrmAsymm example12Game.dual 3 1 ∧
    lrmAsymm example12Game.dual 1 4 := by
  simp only [lrmAsymm_iff, lrmSymm_iff, lexGt_iff, SimpleGame.theta_apply]
  have hm (t : Fin (Fintype.card (Fin 5))) : t.val < 5 :=
    Nat.lt_of_lt_of_eq t.isLt (Fintype.card_fin 5)
  refine ⟨⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩, ?_, ⟨⟨2, by simp⟩, fun t ht ↦ ?_, ?_⟩,
    ⟨⟨1, by simp⟩, fun t ht ↦ ?_, ?_⟩⟩
  · rw [(theta_dual_example12Game ⟨t.val, hm t⟩).1,
      (theta_dual_example12Game ⟨t.val, hm t⟩).2.2.1]
    have h : t.val = 0 := by change t.val < 1 at ht; omega
    simp [h]
  · rw [(theta_dual_example12Game ⟨1, by omega⟩).1,
      (theta_dual_example12Game ⟨1, by omega⟩).2.2.1]
    decide
  · ext t
    simp only [SimpleGame.theta_apply]
    rw [(theta_dual_example12Game ⟨t.val, hm t⟩).2.2.1,
      (theta_dual_example12Game ⟨t.val, hm t⟩).2.2.2.1]
  · rw [(theta_dual_example12Game ⟨t.val, hm t⟩).2.2.2.1,
      (theta_dual_example12Game ⟨t.val, hm t⟩).2.1]
    rcases (by change t.val < 2 at ht; omega : t.val = 0 ∨ t.val = 1) with h | h <;> simp [h]
  · rw [(theta_dual_example12Game ⟨2, by omega⟩).2.2.2.1,
      (theta_dual_example12Game ⟨2, by omega⟩).2.1]
    decide
  · rw [(theta_dual_example12Game ⟨t.val, hm t⟩).2.1,
      (theta_dual_example12Game ⟨t.val, hm t⟩).2.2.2.2]
    have h : t.val = 0 := by change t.val < 1 at ht; omega
    simp [h]
  · rw [(theta_dual_example12Game ⟨1, by omega⟩).2.1,
      (theta_dual_example12Game ⟨1, by omega⟩).2.2.2.2]
    decide

/-- Non-self-duality conclusion of Example 12 (`\label{ex:Freixas}`,
`main.tex`, lines 812–813): when the desirability relation is not
total, neither the LRM solution nor the criticality-based ranking is self-dual. -/
theorem not_selfDual_example12Game :
    lrmSolution example12Game ≠ lrmSolution example12Game.dual ∧
    criticalitySolution example12Game ≠ criticalitySolution example12Game.dual ∧
    ¬ (∀ i j, example12Game.Desirable i j ∨ example12Game.Desirable j i) := by
  have hlrm : lrmSolution example12Game ≠ lrmSolution example12Game.dual := by
    intro heq
    have h12 : lrmSolution example12Game 1 2 := by
      have hI := lrmRanking_example12Game.2.1
      rw [lrmSymm_def, GameTheory.WeakOrderPref.indiff_iff] at hI
      exact hI.1
    have h23 : (lrmSolution example12Game.dual).Indiff 2 3 := by
      rw [← lrmSymm_def]
      exact lrmRanking_example12Game_dual.2.1
    have h31 : (lrmSolution example12Game.dual).Strict 3 1 := by
      rw [← lrmAsymm_def]
      exact lrmRanking_example12Game_dual.2.2.1
    have h21 : (lrmSolution example12Game.dual).Strict 2 1 := by
      rw [GameTheory.WeakOrderPref.indiff_iff] at h23
      rw [GameTheory.WeakOrderPref.strict_iff] at h31 ⊢
      exact ⟨(lrmSolution example12Game.dual).trans h23.1 h31.1,
        fun h12' ↦ h31.2 ((lrmSolution example12Game.dual).trans h12' h23.1)⟩
    rw [GameTheory.WeakOrderPref.strict_iff] at h21
    exact h21.2 (heq ▸ h12)
  have hcrit : criticalitySolution example12Game ≠ criticalitySolution example12Game.dual := by
    rw [criticalitySolution_eq_lrmSolution_dual, criticalitySolution_eq_lrmSolution_dual,
      GameTheory.Coalition.SimpleGame.dual_dual]
    exact hlrm.symm
  have hnot_tot : ¬ (∀ i j, example12Game.Desirable i j ∨ example12Game.Desirable j i) :=
    fun htot ↦ hlrm (lrmSolution_selfDual_of_total htot).symm
  exact ⟨hlrm, hcrit, hnot_tot⟩

/-- Section 5 concluding remark (`main.tex`, line 814): the
ranking induced by the Public Good Index does not satisfy Desirable Monotonicity,
witnessed by `example4Game` (`not_satisfiesDesirableMonotonicity_publicGoodIndex`). -/
theorem pgi_not_satisfiesDM_remark :
    ¬ SatisfiesDesirableMonotonicity
      (rankingOfPowerIndex (N := Fin 5) GameTheory.Coalition.SimpleGame.publicGoodIndex) :=
  not_satisfiesDesirableMonotonicity_publicGoodIndex

end Example12AndPGIRemark

end

end Papers.arxiv_2207_07302
