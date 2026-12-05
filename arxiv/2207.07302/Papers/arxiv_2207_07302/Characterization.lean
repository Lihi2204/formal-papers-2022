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

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2207_07302.Desirability

import Mathlib.Tactic.FinCases

/-!
# Axiomatic Characterization of the LRM Solution: Properties 2 and 3

This module formalizes Properties 2 and 3 from Section 4 (`\label{sec:ax}`, lines 425–476) and the
axiom-satisfaction part of Theorem 1 (`\label{2}`, line 508) of Michele Aleandri, Vito Fragnelli,
and Stefano Moretti, *Lexicographic Ranking based on Minimal Winning Coalitions*
(`arXiv:2207.07302v2`):

- **Property 2: Anonymity of Minimal Winning Coalitions (AMWC)** (`\label{AMWC}`, `SatisfiesAMWC`),
  stating that the relative ranking between two players $i$ and $j$ is invariant under any
  cardinality-preserving bijection $\pi$ on $2^{N \setminus \{i, j\}}$ transforming player $j$'s
  minimal winning coalitions while fixing player $i$'s minimal winning coalitions, together with
  the literal single-direction formula `SatisfiesAMWCLiteral` and Example 5 (`\label{ex:coalan}`,
  `example5Game`).
- **Property 3: Independence of Larger Minimal Winning Coalitions (ILMWC)** (`\label{IHC}`,
  `SatisfiesILMWC`), stating that adding new minimal winning coalitions of cardinality strictly
  larger than $h = \max\{|S| : S \in \mathcal{W}^v_{\min}, S \cap \{i, j\} \neq \varnothing\}$
  preserves strict ranking $i \, P^v \, j \implies i \, P^{v'} \, j$, together with Example 6
  (`\label{ex:ihc}`, `example6Game`).
- **Satisfaction by LRM** (`\label{2}`, line 508): proofs that `lrmSolution` satisfies Properties 2
  (AMWC) and 3 (ILMWC) (`satisfiesAMWC_lrmSolution`, `satisfiesAMWCLiteral_lrmSolution`,
  `satisfiesILMWC_lrmSolution`).

## Main declarations

- `Papers.arxiv_2207_07302.SubcoalitionWithout`: the carrier $2^{N \setminus \{i, j\}}$ of
  coalitions $S \subseteq N \setminus \{i, j\}$.
- `Papers.arxiv_2207_07302.IsAMWCPair`, `Papers.arxiv_2207_07302.SatisfiesAMWC`,
  `Papers.arxiv_2207_07302.SatisfiesAMWCLiteral`,
  `Papers.arxiv_2207_07302.not_satisfiesAMWC_of_satisfiesAMWCLiteral`: Property 2
  (`\label{AMWC}`, AMWC).
- `Papers.arxiv_2207_07302.SimpleGame.maxCoalitionSizePair`,
  `Papers.arxiv_2207_07302.IsILMWCExtension`, `Papers.arxiv_2207_07302.SatisfiesILMWC`: highest
  minimal winning coalition cardinality $h$ involving $i$ or $j$ and Property 3 (`\label{IHC}`,
  ILMWC).
- `Papers.arxiv_2207_07302.satisfiesAMWC_lrmSolution`,
  `Papers.arxiv_2207_07302.satisfiesAMWCLiteral_lrmSolution`,
  `Papers.arxiv_2207_07302.satisfiesILMWC_lrmSolution`: LRM satisfies Properties 2 and 3.
- `Papers.arxiv_2207_07302.example5Game`, `Papers.arxiv_2207_07302.example6Game`: Examples 5
  and 6.

## Source correspondence

- `\label{AMWC}` (`main.tex`, lines 431–439): `IsAMWCPair`,
  `SatisfiesAMWC`, `SatisfiesAMWCLiteral`, `not_satisfiesAMWC_of_satisfiesAMWCLiteral`.
- `\label{ex:coalan}` (`main.tex`, lines 441–448): `example5Game`,
  `isAMWCPair_example4Game_example5Game`.
- `\label{IHC}` (`main.tex`, lines 453–463):
  `SimpleGame.maxCoalitionSizePair`, `IsILMWCExtension`, `SatisfiesILMWC`.
- `\label{ex:ihc}` (`main.tex`, lines 465–472): `example6Game`,
  `isILMWCExtension_example4Game_example6Game`.
- `\label{2}` (`main.tex`, line 508):
  `satisfiesAMWC_lrmSolution`, `satisfiesAMWCLiteral_lrmSolution`, `satisfiesILMWC_lrmSolution`.

## Formalization notes

In Property 2 (AMWC, `main.tex`, lines 431–439),
line 438 displays $i \, R^v \, j \iff i \, R^{v_\pi} \, j$, whereas the prose (`main.tex`, lines
209–210, 447) and proofs of Proposition 2 (lines 497–500) and Theorem 1 (line 554) apply AMWC as
preserving the full relative ranking between $i$ and $j$ (both $i \, R^v \, j \iff i \,
R^{v_\pi} \, j$ and $j \, R^v \, i \iff j \, R^{v_\pi} \, i$). The literal single-direction
condition `SatisfiesAMWCLiteral` does not imply `SatisfiesAMWC`
(`not_satisfiesAMWC_of_satisfiesAMWCLiteral`). See `README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

/-! ### 1. Properties 2 (AMWC) and 3 (ILMWC) -/

/-- The type $2^{N \setminus \{i, j\}}$ of coalitions $S \subseteq N \setminus \{i, j\}$ avoiding
players `i` and `j` (`main.tex`, line 432). -/
abbrev SubcoalitionWithout (N : Type*) (i j : N) : Type _ :=
  {S : Finset N // i ∉ S ∧ j ∉ S}

section Axioms

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Hypothesis of Property 2 (`\label{AMWC}`, `main.tex`,
lines 431–436): $\pi$ is a bijection on $2^{N \setminus \{i, j\}}$ with $|\pi(S)| = |S|$ such that
for all $S \in 2^{N \setminus \{i, j\}}$,
$S \cup \{i\} \in \mathcal{W}^v_{\min} \iff S \cup \{i\} \in \mathcal{W}^{v_\pi}_{\min}$ and
$S \cup \{j\} \in \mathcal{W}^v_{\min} \iff \pi(S) \cup \{j\} \in \mathcal{W}^{v_\pi}_{\min}$. -/
def IsAMWCPair (v v_π : SimpleGame N) (i j : N)
    (π : Equiv.Perm (SubcoalitionWithout N i j)) : Prop :=
  (∀ S : SubcoalitionWithout N i j, (π S).1.card = S.1.card) ∧
  (∀ S : SubcoalitionWithout N i j,
    S.1 ∪ {i} ∈ v.minWinningCoalitions ↔ S.1 ∪ {i} ∈ v_π.minWinningCoalitions) ∧
  (∀ S : SubcoalitionWithout N i j,
    S.1 ∪ {j} ∈ v.minWinningCoalitions ↔ (π S).1 ∪ {j} ∈ v_π.minWinningCoalitions)

/-- Definitional expansion of `IsAMWCPair`. -/
theorem isAMWCPair_def (v v_π : SimpleGame N) (i j : N)
    (π : Equiv.Perm (SubcoalitionWithout N i j)) :
    IsAMWCPair v v_π i j π =
      ((∀ S : SubcoalitionWithout N i j, (π S).1.card = S.1.card) ∧
      (∀ S : SubcoalitionWithout N i j,
        S.1 ∪ {i} ∈ v.minWinningCoalitions ↔ S.1 ∪ {i} ∈ v_π.minWinningCoalitions) ∧
      (∀ S : SubcoalitionWithout N i j,
        S.1 ∪ {j} ∈ v.minWinningCoalitions ↔ (π S).1 ∪ {j} ∈ v_π.minWinningCoalitions)) := by
  rfl

/-- Logical characterization of `IsAMWCPair`. -/
@[simp, grind =]
theorem isAMWCPair_iff {v v_π : SimpleGame N} {i j : N}
    {π : Equiv.Perm (SubcoalitionWithout N i j)} :
    IsAMWCPair v v_π i j π ↔
      (∀ S : SubcoalitionWithout N i j, (π S).1.card = S.1.card) ∧
      (∀ S : SubcoalitionWithout N i j,
        S.1 ∪ {i} ∈ v.minWinningCoalitions ↔ S.1 ∪ {i} ∈ v_π.minWinningCoalitions) ∧
      (∀ S : SubcoalitionWithout N i j,
        S.1 ∪ {j} ∈ v.minWinningCoalitions ↔ (π S).1 ∪ {j} ∈ v_π.minWinningCoalitions) := by
  rw [isAMWCPair_def]

/-- Property 2 (`\label{AMWC}`, Anonymity of Minimal Winning Coalitions (AMWC),
`main.tex`, lines 209–210, 431–439, 447, 498–499, 554): a ranking
solution $R$ satisfies AMWC if whenever $(v, v_\pi, i, j, \pi)$ is an AMWC pair, the relative
ranking between $i$ and $j$ is preserved between $v$ and $v_\pi$ ($i \, R^v \, j \iff i \,
R^{v_\pi} \, j$ and $j \, R^v \, i \iff j \, R^{v_\pi} \, i$). -/
def SatisfiesAMWC (R : RankingSolution N) : Prop :=
  ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
    IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i)

/-- Definitional expansion of `SatisfiesAMWC`. -/
theorem satisfiesAMWC_def (R : RankingSolution N) :
    SatisfiesAMWC R =
      (∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i)) := by
  rfl

/-- Logical characterization of `SatisfiesAMWC`. -/
@[simp, grind =]
theorem satisfiesAMWC_iff {R : RankingSolution N} :
    SatisfiesAMWC R ↔
      ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) ∧ (R v j i ↔ R v_π j i) := by
  rw [satisfiesAMWC_def]

/-- Under Property 2 (`SatisfiesAMWC`), the symmetric part (`Indiff`) is preserved between $v$ and
$v_\pi$: $i \, I^v \, j \iff i \, I^{v_\pi} \, j$ (equation `\label{DCAapp}` in
`main.tex`, lines 498–499). -/
theorem SatisfiesAMWC.indiff_iff {R : RankingSolution N} (hR : SatisfiesAMWC R)
    {v v_π : SimpleGame N} {i j : N} {π : Equiv.Perm (SubcoalitionWithout N i j)}
    (hπ : IsAMWCPair v v_π i j π) :
    (R v).Indiff i j ↔ (R v_π).Indiff i j := by
  have h := (satisfiesAMWC_iff.mp hR) v v_π i j π hπ
  simp only [GameTheory.WeakOrderPref.indiff_iff, h.1, h.2]

/-- Under Property 2 (`SatisfiesAMWC`), the asymmetric part (`Strict`) is preserved between $v$ and
$v_\pi$: $i \, P^v \, j \iff i \, P^{v_\pi} \, j$ (`main.tex`,
line 554). -/
theorem SatisfiesAMWC.strict_iff {R : RankingSolution N} (hR : SatisfiesAMWC R)
    {v v_π : SimpleGame N} {i j : N} {π : Equiv.Perm (SubcoalitionWithout N i j)}
    (hπ : IsAMWCPair v v_π i j π) :
    (R v).Strict i j ↔ (R v_π).Strict i j := by
  have h := (satisfiesAMWC_iff.mp hR) v v_π i j π hπ
  simp only [GameTheory.WeakOrderPref.strict_iff, h.1, h.2]

/-- The single-direction condition $i \, R^v \, j \iff i \, R^{v_\pi} \, j$ printed literally on
`main.tex` line 438. -/
def SatisfiesAMWCLiteral (R : RankingSolution N) : Prop :=
  ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
    IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j)

/-- `SatisfiesAMWC` implies `SatisfiesAMWCLiteral`. -/
theorem SatisfiesAMWC.satisfiesAMWCLiteral {R : RankingSolution N} (hR : SatisfiesAMWC R) :
    SatisfiesAMWCLiteral R :=
  fun v v_π i j π hπ ↦ ((satisfiesAMWC_iff.mp hR) v v_π i j π hπ).1

/-- Definitional expansion of `SatisfiesAMWCLiteral`. -/
theorem satisfiesAMWCLiteral_def (R : RankingSolution N) :
    SatisfiesAMWCLiteral R =
      (∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j)) := by
  rfl

/-- Logical characterization of `SatisfiesAMWCLiteral`. -/
@[simp, grind =]
theorem satisfiesAMWCLiteral_iff {R : RankingSolution N} :
    SatisfiesAMWCLiteral R ↔
      ∀ (v v_π : SimpleGame N) (i j : N) (π : Equiv.Perm (SubcoalitionWithout N i j)),
        IsAMWCPair v v_π i j π → (R v i j ↔ R v_π i j) := by
  rw [satisfiesAMWCLiteral_def]

/-- Counterexample showing that the literal single-direction formula `SatisfiesAMWCLiteral` on
`main.tex` line 438 is strictly weaker than `SatisfiesAMWC`
(which preserves the full relative ranking $I^v \leftrightarrow I^{v_\pi}$ and
$P^v \leftrightarrow P^{v_\pi}$ as used on lines 209–210, 447, 498–499, 554): there exists a
ranking solution `R` on `Fin 4` satisfying `SatisfiesAMWCLiteral R` and an AMWC pair
`(v, v_π, 0, 1, π)` such that `(R v).Indiff 0 1` holds while `(R v_π).Strict 0 1` holds
(so `¬ SatisfiesAMWC R`). -/
theorem not_satisfiesAMWC_of_satisfiesAMWCLiteral :
    ∃ (R : RankingSolution (Fin 4)) (v v_π : SimpleGame (Fin 4))
      (π : Equiv.Perm (SubcoalitionWithout (Fin 4) 0 1)),
      IsAMWCPair v v_π 0 1 π ∧
      SatisfiesAMWCLiteral R ∧
      (R v).Indiff 0 1 ∧
      (R v_π).Strict 0 1 ∧
      ¬ SatisfiesAMWC R := by
  classical
  let score : SimpleGame (Fin 4) → Fin 4 → ℕ := fun u x ↦
    if x = 0 then 2
    else if x = 1 then (if ({2, 1} : Finset (Fin 4)) ∈ u.minWinningCoalitions then 2 else 1)
    else 0
  let R : RankingSolution (Fin 4) := fun u ↦ totalPreorderOfOrder (score u)
  have hM1 : ({{0, 2}, {2, 1}} : Finset (Finset (Fin 4))).Nonempty := by decide
  have hE1 : (∅ : Finset (Fin 4)) ∉
      ({{0, 2}, {2, 1}} : Finset (Finset (Fin 4))) := by decide
  have hA1 : IsAntichain (· ⊆ ·)
      (({{0, 2}, {2, 1}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    change ∀ A ∈ ({{0, 2}, {2, 1}} : Finset (Finset (Fin 4))),
      ∀ B ∈ ({{0, 2}, {2, 1}} : Finset (Finset (Fin 4))), A ≠ B → ¬ A ⊆ B
    decide
  let v : SimpleGame (Fin 4) :=
    GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions {{0, 2}, {2, 1}} hM1 hE1
  have hv_mwc : v.minWinningCoalitions = {{0, 2}, {2, 1}} :=
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions hM1 hE1 hA1
  have hM2 : ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))).Nonempty := by decide
  have hE2 : (∅ : Finset (Fin 4)) ∉
      ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by decide
  have hA2 : IsAntichain (· ⊆ ·)
      (({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
    change ∀ A ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
      ∀ B ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), A ≠ B → ¬ A ⊆ B
    decide
  let v_π : SimpleGame (Fin 4) :=
    GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions {{0, 2}, {1, 3}} hM2 hE2
  have hvπ_mwc : v_π.minWinningCoalitions = {{0, 2}, {1, 3}} :=
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions hM2 hE2 hA2
  let s2 : SubcoalitionWithout (Fin 4) 0 1 := ⟨{2}, by decide, by decide⟩
  let s3 : SubcoalitionWithout (Fin 4) 0 1 := ⟨{3}, by decide, by decide⟩
  let π : Equiv.Perm (SubcoalitionWithout (Fin 4) 0 1) := Equiv.swap s2 s3
  have hpair : IsAMWCPair v v_π 0 1 π := by
    rw [isAMWCPair_iff]
    refine ⟨fun ⟨S, h0, h1⟩ ↦ ?_, fun ⟨S, h0, h1⟩ ↦ ?_, fun ⟨S, h0, h1⟩ ↦ ?_⟩
    · revert S h0 h1; decide
    · rw [hv_mwc, hvπ_mwc]
      revert S h0 h1; decide
    · rw [hv_mwc, hvπ_mwc]
      revert S h0 h1; decide
  have hLit : SatisfiesAMWCLiteral R := by
    rw [satisfiesAMWCLiteral_iff]
    intro w w_π a b σ hσ
    simp only [R, totalPreorderOfOrder_apply, score]
    fin_cases a <;> fin_cases b <;> dsimp
    all_goals try exact Iff.rfl
    · split_ifs <;> decide
    · have h21 : ({2, 1} : Finset (Fin 4)) ∈ w.minWinningCoalitions ↔
          ({2, 1} : Finset (Fin 4)) ∈ w_π.minWinningCoalitions :=
        (isAMWCPair_iff.mp hσ).2.1 ⟨{2}, by decide, by decide⟩
      simp [h21]
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
    · split_ifs <;> decide
  have hIndiff : (R v).Indiff 0 1 := by
    simp only [R, indiff_totalPreorderOfOrder, score]
    have h21 : ({2, 1} : Finset (Fin 4)) ∈ v.minWinningCoalitions := by
      rw [hv_mwc]; decide
    simp [h21]
  have hStrict : (R v_π).Strict 0 1 := by
    simp only [R, strict_totalPreorderOfOrder, score]
    have h21 : ({2, 1} : Finset (Fin 4)) ∉ v_π.minWinningCoalitions := by
      rw [hvπ_mwc]; decide
    simp [h21]
  have hNotAMWC : ¬ SatisfiesAMWC R := by
    intro hAMWC
    have hIndiffπ := (hAMWC.indiff_iff hpair).mp hIndiff
    rw [GameTheory.WeakOrderPref.indiff_iff] at hIndiffπ
    rw [GameTheory.WeakOrderPref.strict_iff] at hStrict
    exact hStrict.2 hIndiffπ.2
  exact ⟨R, v, v_π, π, hpair, hLit, hIndiff, hStrict, hNotAMWC⟩

/-- The highest cardinality $h = \max\{|S| : S \in \mathcal{W}^v_{\min} \text{ and } S \cap \{i, j\}
\neq \varnothing\}$ of minimal winning coalitions in $\mathcal{W}^v_{\min}$ containing either $i$ or
$j$ (`main.tex`, line 454). -/
noncomputable def SimpleGame.maxCoalitionSizePair (v : SimpleGame N) (i j : N) : ℕ :=
  (v.minWinningCoalitions.filter fun S ↦ i ∈ S ∨ j ∈ S).sup Finset.card

/-- Definitional expansion of `SimpleGame.maxCoalitionSizePair`. -/
theorem SimpleGame.maxCoalitionSizePair_def (v : SimpleGame N) (i j : N) :
    v.maxCoalitionSizePair i j =
      (v.minWinningCoalitions.filter fun S ↦ i ∈ S ∨ j ∈ S).sup Finset.card := by
  rfl

/-- Every minimal winning coalition $S \in \mathcal{W}^v_{\min}$ containing $i$ or $j$ has
$|S| \le v.\mathrm{maxCoalitionSizePair}\,i\,j$. -/
theorem SimpleGame.card_le_maxCoalitionSizePair {v : SimpleGame N} {i j : N} {S : Finset N}
    (hS : S ∈ v.minWinningCoalitions) (hij : i ∈ S ∨ j ∈ S) :
    S.card ≤ v.maxCoalitionSizePair i j :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨hS, hij⟩)

/-- For any $k > v.\mathrm{maxCoalitionSizePair}\,i\,j$, both `v.sizeCount i k = 0` and
`v.sizeCount j k = 0`. -/
theorem SimpleGame.sizeCount_eq_zero_of_gt_maxCoalitionSizePair (v : SimpleGame N) (i j : N)
    {k : ℕ} (hk : v.maxCoalitionSizePair i j < k) :
    v.sizeCount i k = 0 ∧ v.sizeCount j k = 0 := by
  refine ⟨?_, ?_⟩
  · rw [sizeCount_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    intro S hS ⟨hiS, hcard⟩
    have hle := v.card_le_maxCoalitionSizePair (j := j) hS (Or.inl hiS)
    omega
  · rw [sizeCount_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    intro S hS ⟨hjS, hcard⟩
    have hle := v.card_le_maxCoalitionSizePair (i := i) hS (Or.inr hjS)
    omega

/-- Hypothesis of Property 3 (`\label{IHC}`, `main.tex`,
lines 453–462): $v'$ is a simple game whose minimal winning coalitions are obtained as
$\mathcal{W}^{v'}_{\min} = \mathcal{W}^v_{\min} \cup \mathcal{S}_h$ where every
$S \in \mathcal{S}_h$ has $|S| > h = v.\mathrm{maxCoalitionSizePair}\,i\,j$. (Note that since
$\mathcal{W}^{v'}_{\min}$ is the set of minimal winning coalitions of $v'$, it is automatically an
antichain, so no $Q \in \mathcal{W}^v_{\min} \cup \mathcal{S}_h$ satisfies $Q \subset S_k$.) -/
def IsILMWCExtension (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)) : Prop :=
  (∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
  v'.minWinningCoalitions = v.minWinningCoalitions ∪ 𝒮_h

/-- Definitional expansion of `IsILMWCExtension`. -/
theorem isILMWCExtension_def (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)) :
    IsILMWCExtension v v' i j 𝒮_h =
      ((∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
      v'.minWinningCoalitions = v.minWinningCoalitions ∪ 𝒮_h) := by
  rfl

/-- Logical characterization of `IsILMWCExtension`. -/
@[simp, grind =]
theorem isILMWCExtension_iff {v v' : SimpleGame N} {i j : N} {𝒮_h : Finset (Finset N)} :
    IsILMWCExtension v v' i j 𝒮_h ↔
      (∀ S ∈ 𝒮_h, v.maxCoalitionSizePair i j < S.card) ∧
      v'.minWinningCoalitions = v.minWinningCoalitions ∪ 𝒮_h := by
  rw [isILMWCExtension_def]

/-- Property 3 (`\label{IHC}`, Independence of Larger Minimal Winning Coalitions (ILMWC),
`main.tex`, lines 453–463): a ranking solution $R$ satisfies ILMWC if
whenever $v'$ is obtained from $v$ by adding a family $\mathcal{S}_h$ of minimal winning coalitions
of cardinality strictly larger than $h = v.\mathrm{maxCoalitionSizePair}\,i\,j$,
$i \, P^v \, j \implies i \, P^{v'} \, j$. -/
def SatisfiesILMWC (R : RankingSolution N) : Prop :=
  ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
    IsILMWCExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j

/-- Definitional expansion of `SatisfiesILMWC`. -/
theorem satisfiesILMWC_def (R : RankingSolution N) :
    SatisfiesILMWC R =
      (∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j) := by
  rfl

/-- Logical characterization of `SatisfiesILMWC`. -/
@[simp, grind =]
theorem satisfiesILMWC_iff {R : RankingSolution N} :
    SatisfiesILMWC R ↔
      ∀ (v v' : SimpleGame N) (i j : N) (𝒮_h : Finset (Finset N)),
        IsILMWCExtension v v' i j 𝒮_h → (R v).Strict i j → (R v').Strict i j := by
  rw [satisfiesILMWC_def]

end Axioms

/-! ### 2. The LRM solution $R_{\boldsymbol{l}}$ satisfies Properties 2 (AMWC) and 3 (ILMWC) -/

section LRMAxioms

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Bijection between $i$-only (resp. $j$-only) minimal winning coalitions of size $k$ and
subcoalitions $S \in 2^{N \setminus \{i, j\}}$ of size $k - 1$ such that $S \cup \{i\} \in
\mathcal{W}^v_{\min}$ (resp. $S \cup \{j\} \in \mathcal{W}^v_{\min}$). -/
theorem SimpleGame.card_minWinningCoalitions_only_subcoalition (v : SimpleGame N) {i j : N}
    (hij : i ≠ j) (k : ℕ) :
    (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k).card =
      ((Finset.univ : Finset (SubcoalitionWithout N i j)).filter fun S ↦
        S.1.card + 1 = k ∧ S.1 ∪ {i} ∈ v.minWinningCoalitions).card ∧
    (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∉ W ∧ W.card = k).card =
      ((Finset.univ : Finset (SubcoalitionWithout N i j)).filter fun S ↦
        S.1.card + 1 = k ∧ S.1 ∪ {j} ∈ v.minWinningCoalitions).card := by
  refine ⟨?_, ?_⟩
  · rw [v.card_minWinningCoalitions_only_eq hij k]
    refine (card_bij (fun (S : SubcoalitionWithout N i j) _ ↦ S.1) ?_ ?_ ?_).symm
    · intro S hS
      have hS' := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, S.2.1, S.2.2, hS'.1, hS'.2⟩
    · intro S₁ _ S₂ _ hEq; exact Subtype.ext hEq
    · intro S hS
      rcases (mem_filter.mp hS).2 with ⟨hiS, hjS, hSc, hSi⟩
      exact ⟨⟨S, hiS, hjS⟩, mem_filter.mpr ⟨mem_univ _, hSc, hSi⟩, rfl⟩
  · rw [v.card_minWinningCoalitions_only_eq (Ne.symm hij) k]
    refine (card_bij (fun (S : SubcoalitionWithout N i j) _ ↦ S.1) ?_ ?_ ?_).symm
    · intro S hS
      have hS' := (mem_filter.mp hS).2
      exact mem_filter.mpr ⟨mem_univ _, S.2.2, S.2.1, hS'.1, hS'.2⟩
    · intro S₁ _ S₂ _ hEq; exact Subtype.ext hEq
    · intro S hS
      rcases (mem_filter.mp hS).2 with ⟨hjS, hiS, hSc, hSj⟩
      exact ⟨⟨S, hiS, hjS⟩, mem_filter.mpr ⟨mem_univ _, hSc, hSj⟩, rfl⟩

/-- Under an AMWC pair $(v, v_\pi, i, j, \pi)$ with $i \neq j$, for every coalition size
$k \in \mathbb{N}$:
1. the number of $i$-only minimal winning coalitions of size $k$ in $v$ equals that in $v_\pi$, and
2. the number of $j$-only minimal winning coalitions of size $k$ in $v$ equals that in $v_\pi$. -/
theorem IsAMWCPair.card_only_eq {v v_π : SimpleGame N} {i j : N} (hij : i ≠ j)
    {π : Equiv.Perm (SubcoalitionWithout N i j)} (hπ : IsAMWCPair v v_π i j π) (k : ℕ) :
    (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k).card =
      (v_π.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = k).card ∧
    (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∉ W ∧ W.card = k).card =
      (v_π.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∉ W ∧ W.card = k).card := by
  refine ⟨?_, ?_⟩
  · rw [(v.card_minWinningCoalitions_only_subcoalition hij k).1,
      (v_π.card_minWinningCoalitions_only_subcoalition hij k).1]
    refine congrArg Finset.card (filter_congr fun S _ ↦ ?_)
    rw [hπ.2.1 S]
  · rw [(v.card_minWinningCoalitions_only_subcoalition hij k).2,
      (v_π.card_minWinningCoalitions_only_subcoalition hij k).2]
    refine card_bij (fun S _ ↦ π S) ?_ ?_ ?_
    · intro S hS
      rcases (mem_filter.mp hS).2 with ⟨hSc, hSj⟩
      exact mem_filter.mpr ⟨mem_univ _, by rw [hπ.1 S, hSc], (hπ.2.2 S).mp hSj⟩
    · intro S₁ _ S₂ _ hEq
      exact π.injective hEq
    · intro T hT
      rcases (mem_filter.mp hT).2 with ⟨hTc, hTj⟩
      refine ⟨π.symm T, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, π.apply_symm_apply T⟩
      · have hc := hπ.1 (π.symm T)
        rw [π.apply_symm_apply] at hc
        omega
      · rw [hπ.2.2 (π.symm T), π.apply_symm_apply]
        exact hTj

/-- Under an AMWC pair $(v, v_\pi, i, j, \pi)$, for every index $m$, both
`v.theta i m = v.theta j m ↔ v_π.theta i m = v_π.theta j m` and
`v.theta j m < v.theta i m ↔ v_π.theta j m < v_π.theta i m`. -/
theorem IsAMWCPair.theta_cmp_iff {v v_π : SimpleGame N} {i j : N}
    {π : Equiv.Perm (SubcoalitionWithout N i j)} (hπ : IsAMWCPair v v_π i j π)
    (m : Fin (Fintype.card N)) :
    (v.theta i m = v.theta j m ↔ v_π.theta i m = v_π.theta j m) ∧
    (v.theta j m < v.theta i m ↔ v_π.theta j m < v_π.theta i m) ∧
    (v.theta i m < v.theta j m ↔ v_π.theta i m < v_π.theta j m) := by
  by_cases hij : i = j
  · subst hij; simp
  · obtain ⟨h_i_only, h_j_only⟩ := hπ.card_only_eq hij (m.val + 1)
    have hboth_v :
        (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = m.val + 1) =
        (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = m.val + 1) := by
      ext W; simp [and_left_comm]
    have hboth_vπ :
        (v_π.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = m.val + 1) =
        (v_π.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = m.val + 1) := by
      ext W; simp [and_left_comm]
    simp only [SimpleGame.theta_apply,
      v.sizeCount_eq_both_add_only i j (m.val + 1),
      v.sizeCount_eq_both_add_only j i (m.val + 1),
      v_π.sizeCount_eq_both_add_only i j (m.val + 1),
      v_π.sizeCount_eq_both_add_only j i (m.val + 1),
      hboth_v, hboth_vπ, h_i_only, h_j_only]
    omega

/-- The LRM solution $R_{\boldsymbol{l}}$ satisfies Property 2 (Anonymity of Minimal Winning
Coalitions, `main.tex`, line 508). -/
theorem satisfiesAMWC_lrmSolution : SatisfiesAMWC (lrmSolution (N := N)) := by
  rw [satisfiesAMWC_iff]
  intro v v_π i j π hπ
  have hcmp := hπ.theta_cmp_iff
  have heq : v.theta i = v.theta j ↔ v_π.theta i = v_π.theta j := by
    simp only [funext_iff, (hcmp _).1]
  have hgt_ij : lexGt (v.theta i) (v.theta j) ↔ lexGt (v_π.theta i) (v_π.theta j) := by
    simp only [lexGt_iff, (hcmp _).1, (hcmp _).2.1]
  have hgt_ji : lexGt (v.theta j) (v.theta i) ↔ lexGt (v_π.theta j) (v_π.theta i) := by
    simp only [lexGt_iff, eq_comm (a := v.theta j _), eq_comm (a := v_π.theta j _),
      (hcmp _).1, (hcmp _).2.2]
  simp only [lrmSolution_apply, lexGe_iff, ← lexGt_iff, heq, hgt_ij, hgt_ji,
    eq_comm (a := v.theta j), eq_comm (a := v_π.theta j)]
  tauto

/-- The LRM solution $R_{\boldsymbol{l}}$ satisfies the literal single-direction AMWC formula
`SatisfiesAMWCLiteral` (`main.tex`, lines 438, 508). -/
theorem satisfiesAMWCLiteral_lrmSolution : SatisfiesAMWCLiteral (lrmSolution (N := N)) :=
  satisfiesAMWC_lrmSolution.satisfiesAMWCLiteral

/-- Under an ILMWC extension $\mathcal{W}^{v'}_{\min} = \mathcal{W}^v_{\min} \cup \mathcal{S}_h$,
for every coalition size $k \le v.\mathrm{maxCoalitionSizePair}\,i\,j$ and every player $x \in N$,
$v'.\mathrm{sizeCount}\,x\,k = v.\mathrm{sizeCount}\,x\,k$. -/
theorem IsILMWCExtension.sizeCount_eq_of_le {v v' : SimpleGame N} {i j : N}
    {𝒮_h : Finset (Finset N)} (hext : IsILMWCExtension v v' i j 𝒮_h) (x : N) {k : ℕ}
    (hk : k ≤ v.maxCoalitionSizePair i j) :
    v'.sizeCount x k = v.sizeCount x k := by
  obtain ⟨hext_gt, hext_mwc⟩ := isILMWCExtension_iff.mp hext
  rw [SimpleGame.sizeCount_eq_card_filter, SimpleGame.sizeCount_eq_card_filter, hext_mwc]
  congr 1
  ext S
  simp only [mem_filter, mem_union]
  refine ⟨fun ⟨hS, hxS, hcard⟩ ↦ ⟨?_, hxS, hcard⟩,
    fun ⟨hS, hxS, hcard⟩ ↦ ⟨Or.inl hS, hxS, hcard⟩⟩
  rcases hS with hSv | hS𝒮
  · exact hSv
  · have hlt := hext_gt S hS𝒮
    omega

/-- The LRM solution $R_{\boldsymbol{l}}$ satisfies Property 3 (Independence of Larger Minimal
Winning Coalitions, `main.tex`, line 508). -/
theorem satisfiesILMWC_lrmSolution : SatisfiesILMWC (lrmSolution (N := N)) := by
  rw [satisfiesILMWC_iff]
  intro v v' i j 𝒮_h hext hP
  rw [← lrmAsymm_def, lrmAsymm_iff, lexGt_iff] at hP
  rw [← lrmAsymm_def, lrmAsymm_iff, lexGt_iff]
  obtain ⟨m, h_eq, h_lt⟩ := hP
  have hm_le : m.val + 1 ≤ v.maxCoalitionSizePair i j := by
    by_contra hgt
    rw [not_le] at hgt
    have h0 := (v.sizeCount_eq_zero_of_gt_maxCoalitionSizePair i j hgt).1
    simp only [SimpleGame.theta_apply, h0] at h_lt
    exact Nat.not_lt_zero _ h_lt
  refine ⟨m, fun t ht ↦ ?_, ?_⟩
  · have ht_le : t.val + 1 ≤ v.maxCoalitionSizePair i j := by
      have : t.val < m.val := ht
      omega
    rw [SimpleGame.theta_apply, SimpleGame.theta_apply,
      hext.sizeCount_eq_of_le i ht_le, hext.sizeCount_eq_of_le j ht_le,
      ← SimpleGame.theta_apply, ← SimpleGame.theta_apply]
    exact h_eq t ht
  · rw [SimpleGame.theta_apply, SimpleGame.theta_apply,
      hext.sizeCount_eq_of_le i hm_le, hext.sizeCount_eq_of_le j hm_le,
      ← SimpleGame.theta_apply, ← SimpleGame.theta_apply]
    exact h_lt

end LRMAxioms

/-! ### 3. Examples 5 and 6 -/

section Examples5And6

/-- Minimal winning coalitions of Example 5 (`\label{ex:coalan}`,
`main.tex`, lines 441–448) on $N = \{1, 2, 3, 4, 5\}$ (indexed
`0..4`):
$\mathcal{W}^{v_\pi}_{\min} = \{\{1, 2\}, \{1, 3, 4\}, \{1, 3, 5\}, \{2, 4, 5\}\}$. -/
@[expose]
def example5MinCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2, 3}, {0, 2, 4}, {1, 3, 4}}

/-- Definitional expansion of `example5MinCoalitions`. -/
theorem example5MinCoalitions_def :
    example5MinCoalitions = {{0, 1}, {0, 2, 3}, {0, 2, 4}, {1, 3, 4}} := rfl

/-- `example5MinCoalitions` is nonempty. -/
theorem example5MinCoalitions_nonempty : example5MinCoalitions.Nonempty := by decide

/-- The empty coalition is not in `example5MinCoalitions`. -/
theorem empty_notMem_example5MinCoalitions : ∅ ∉ example5MinCoalitions := by decide

/-- `example5MinCoalitions` is an inclusion antichain. -/
theorem isAntichain_example5MinCoalitions :
    IsAntichain (· ⊆ ·) (example5MinCoalitions : Set (Finset (Fin 5))) := by
  change ∀ A ∈ example5MinCoalitions, ∀ B ∈ example5MinCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The simple game $(N, v_\pi)$ of Example 5 (`\label{ex:coalan}`,
`main.tex`, lines 441–448). -/
def example5Game : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example5MinCoalitions
    example5MinCoalitions_nonempty empty_notMem_example5MinCoalitions

/-- Definitional expansion of `example5Game`. -/
theorem example5Game_def :
    example5Game = GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example5MinCoalitions
      example5MinCoalitions_nonempty empty_notMem_example5MinCoalitions := by
  rfl

/-- The minimal winning coalitions of `example5Game` are `example5MinCoalitions`. -/
@[simp]
theorem minWinningCoalitions_example5Game :
    example5Game.minWinningCoalitions = example5MinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example5MinCoalitions_nonempty empty_notMem_example5MinCoalitions
    isAntichain_example5MinCoalitions

/-- The coalition $\{1, 5\}$ (`{0, 4}`) in $2^{N \setminus \{3, 4\}}$
(`SubcoalitionWithout (Fin 5) 2 3`). -/
@[expose]
def subcoalition04 : SubcoalitionWithout (Fin 5) 2 3 :=
  ⟨{0, 4}, by decide, by decide⟩

/-- The coalition $\{2, 5\}$ (`{1, 4}`) in $2^{N \setminus \{3, 4\}}$
(`SubcoalitionWithout (Fin 5) 2 3`). -/
@[expose]
def subcoalition14 : SubcoalitionWithout (Fin 5) 2 3 :=
  ⟨{1, 4}, by decide, by decide⟩

/-- In Example 5 (`\label{ex:coalan}`, `main.tex`, lines 441–448),
the bijection $\pi$ on $2^{\{1, 2, 5\}}$ swapping $\{1, 5\}$ and $\{2, 5\}$ forms an AMWC pair
between `example4Game` ($v$) and `example5Game` ($v_\pi$) for players `3` and `4` (indices `2` and
`3`). -/
theorem isAMWCPair_example4Game_example5Game :
    IsAMWCPair example4Game example5Game 2 3 (Equiv.swap subcoalition04 subcoalition14) := by
  rw [isAMWCPair_iff]
  refine ⟨fun ⟨S, h2, h3⟩ ↦ ?_, fun ⟨S, h2, h3⟩ ↦ ?_, fun ⟨S, h2, h3⟩ ↦ ?_⟩
  · revert S h2 h3; decide
  · rw [minWinningCoalitions_example4Game, minWinningCoalitions_example5Game]
    revert S h2 h3; decide
  · rw [minWinningCoalitions_example4Game, minWinningCoalitions_example5Game]
    revert S h2 h3; decide

/-- Minimal winning coalitions of Example 6 (`\label{ex:ihc}`,
`main.tex`, lines 465–472) on $N = \{1, 2, 3, 4, 5\}$ (indexed
`0..4`):
$\mathcal{W}^{v'}_{\min} = \{\{1, 2\}, \{1, 3, 4\}, \{1, 3, 5\}, \{1, 4, 5\}, \{2, 3, 4, 5\}\}$. -/
@[expose]
def example6MinCoalitions : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3, 4}}

/-- Definitional expansion of `example6MinCoalitions`. -/
theorem example6MinCoalitions_def :
    example6MinCoalitions = {{0, 1}, {0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3, 4}} := rfl

/-- `example6MinCoalitions` is nonempty. -/
theorem example6MinCoalitions_nonempty : example6MinCoalitions.Nonempty := by decide

/-- The empty coalition is not in `example6MinCoalitions`. -/
theorem empty_notMem_example6MinCoalitions : ∅ ∉ example6MinCoalitions := by decide

/-- `example6MinCoalitions` is an inclusion antichain. -/
theorem isAntichain_example6MinCoalitions :
    IsAntichain (· ⊆ ·) (example6MinCoalitions : Set (Finset (Fin 5))) := by
  change ∀ A ∈ example6MinCoalitions, ∀ B ∈ example6MinCoalitions, A ≠ B → ¬ A ⊆ B
  decide

/-- The simple game $(N, v')$ of Example 6 (`\label{ex:ihc}`,
`main.tex`, lines 465–472). -/
def example6Game : SimpleGame (Fin 5) :=
  GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example6MinCoalitions
    example6MinCoalitions_nonempty empty_notMem_example6MinCoalitions

/-- Definitional expansion of `example6Game`. -/
theorem example6Game_def :
    example6Game = GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions example6MinCoalitions
      example6MinCoalitions_nonempty empty_notMem_example6MinCoalitions := by
  rfl

/-- The minimal winning coalitions of `example6Game` are `example6MinCoalitions`. -/
@[simp]
theorem minWinningCoalitions_example6Game :
    example6Game.minWinningCoalitions = example6MinCoalitions :=
  GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
    example6MinCoalitions_nonempty empty_notMem_example6MinCoalitions
    isAntichain_example6MinCoalitions

/-- In Example 6 (`\label{ex:ihc}`, `main.tex`, lines 465–472),
`example6Game` ($v'$) is obtained from `example4Game` ($v$) by adding $\mathcal{S}_h =
\{\{2, 3, 4, 5\}\}$ of size $4 > h = 3$ for players `1` and `2` (indices `0` and `1`), and any
ranking solution satisfying Property 3 (ILMWC) that ranks `1` strictly above `2` in `example4Game`
also ranks `1` strictly above `2` in `example6Game`. -/
theorem isILMWCExtension_example4Game_example6Game :
    IsILMWCExtension example4Game example6Game 0 1 {{1, 2, 3, 4}} ∧
    lrmAsymm example6Game 0 1 := by
  have hext : IsILMWCExtension example4Game example6Game 0 1 {{1, 2, 3, 4}} := by
    rw [isILMWCExtension_iff]
    refine ⟨?_, ?_⟩
    · simp only [SimpleGame.maxCoalitionSizePair_def, minWinningCoalitions_example4Game]
      decide
    · rw [minWinningCoalitions_example6Game, minWinningCoalitions_example4Game]
      decide
  have hP6 : (lrmSolution (N := Fin 5) example6Game).Strict 0 1 :=
    (satisfiesILMWC_iff.mp satisfiesILMWC_lrmSolution) example4Game example6Game 0 1
      {{1, 2, 3, 4}} hext (by rw [← lrmAsymm_def]; exact lrm_eq_desirable_example4Game.1)
  rw [lrmAsymm_def]
  exact ⟨hext, hP6⟩

end Examples5And6

end

end Papers.arxiv_2207_07302
