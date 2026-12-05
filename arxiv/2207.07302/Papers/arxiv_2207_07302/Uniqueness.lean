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

public import Papers.arxiv_2207_07302.Characterization

import Mathlib.Tactic.FinCases

/-!
# Uniqueness of the LRM Axiomatic Characterization

This module formalizes Proposition 2 (`\label{prop:DCAPR}`, lines 478–502) and the uniqueness
direction of Theorem 1 (`\label{2}`, lines 504–570) from Section 4 of Michele
Aleandri, Vito Fragnelli, and Stefano Moretti, *Lexicographic Ranking based on Minimal Winning
Coalitions* (`arXiv:2207.07302v2`):

- **Combinatorial & coalition-family helpers**: weight-preserving permutations mapping one finite
  family into another, partner subcoalitions `SimpleGame.partnerSubcoalitions`, and auxiliary
  pair-coalition families `pairCoalitionFamily` used to construct the intermediate simple games
  $v_\pi$ and $\hat{v}_\pi$.
- **Proposition 2 (`\label{prop:DCAPR}`, lines 478–502)**: any ranking solution $R$ satisfying
  Property 1 (Desirable Monotonicity) and Property 2 (AMWC) — in fact, even the literal
  single-direction AMWC formula `SatisfiesAMWCLiteral` — satisfies $\theta_v(i) = \theta_v(j)
  \implies i \, I^v \, j$ (`rel_of_theta_eq_of_literal`, `symmPart_of_theta_eq_of_literal`,
  `symmPart_of_theta_eq`).
- **Theorem 1 (`\label{2}`, lines 504–570)**: the LRM solution $R_{\boldsymbol{l}}$ is the unique
  ranking solution satisfying Properties 1 (DM), 2 (AMWC), and 3 (ILMWC)
  (`asymmPart_of_lrmAsymm`, `eq_lrmSolution_of_axioms`, `eq_lrmSolution_iff`).

## Main declarations

- `Papers.arxiv_2207_07302.SimpleGame.partnerSubcoalitions`,
  `Papers.arxiv_2207_07302.pairCoalitionFamily`: auxiliary coalition families for $v_\pi$ and
  $\hat{v}_\pi$.
- `Papers.arxiv_2207_07302.rel_of_theta_eq_of_literal`,
  `Papers.arxiv_2207_07302.symmPart_of_theta_eq_of_literal`,
  `Papers.arxiv_2207_07302.symmPart_of_theta_eq`: Proposition 2.
- `Papers.arxiv_2207_07302.asymmPart_of_lrmAsymm`,
  `Papers.arxiv_2207_07302.eq_lrmSolution_of_axioms`,
  `Papers.arxiv_2207_07302.eq_lrmSolution_iff`: Theorem 1.

## Source correspondence

- `\label{prop:DCAPR}` (`main.tex`, lines 478–502):
  `rel_of_theta_eq_of_literal`, `symmPart_of_theta_eq_of_literal`, `symmPart_of_theta_eq`.
- `\label{2}` (`main.tex`, lines 504–570):
  `asymmPart_of_lrmAsymm`, `eq_lrmSolution_of_axioms`, `eq_lrmSolution_iff`.
-/

namespace Papers.arxiv_2207_07302

open Finset

public section

section CharacterizationProofs

variable {N : Type*} [Fintype N] [DecidableEq N]

/-! ### 1. Combinatorial and coalition-family helpers -/

/-- Combinatorial lemma: given two finite sets $A, B \subseteq \alpha$ on a type $\alpha$ with
weight function $w : \alpha \to \mathbb{N}$ such that $|A \cap w^{-1}(s)| \le |B \cap w^{-1}(s)|$
for every weight $s \in \mathbb{N}$, there exists a weight-preserving permutation
$\pi : \mathrm{Equiv.Perm}\,\alpha$ ($\forall x, w(\pi(x)) = w(x)$) mapping $A$ into $B$
($\pi(A) \subseteq B$). -/
private theorem exists_perm_preserve_weight_image_subset {α : Type*} [DecidableEq α]
    (w : α → ℕ) (A B : Finset α)
    (hcard : ∀ s : ℕ, (A.filter fun x ↦ w x = s).card ≤ (B.filter fun x ↦ w x = s).card) :
    ∃ π : Equiv.Perm α, (∀ x, w (π x) = w x) ∧ A.image π ⊆ B := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl α, fun _ ↦ rfl, by simp⟩
  | @insert a A ha ih =>
    have hcard_A : ∀ s : ℕ, (A.filter fun x ↦ w x = s).card ≤ (B.filter fun x ↦ w x = s).card := by
      intro s
      exact (card_le_card (filter_subset_filter _ (subset_insert a A))).trans (hcard s)
    obtain ⟨π₀, hw₀, himg₀⟩ := ih hcard_A
    let s₀ : ℕ := w a
    have hlt_s₀ : ((A.filter fun x ↦ w x = s₀).image π₀).card <
        (B.filter fun x ↦ w x = s₀).card := by
      rw [card_image_of_injective _ π₀.injective]
      have hins : (insert a A).filter (fun x ↦ w x = s₀) =
          insert a (A.filter fun x ↦ w x = s₀) := by
        simp [filter_insert, s₀]
      have hcard_ins : ((insert a A).filter fun x ↦ w x = s₀).card =
          (A.filter fun x ↦ w x = s₀).card + 1 := by
        rw [hins, card_insert_of_notMem (fun h ↦ ha (mem_filter.mp h).1)]
      have hle := hcard s₀
      omega
    have hsub_s₀ : (A.filter fun x ↦ w x = s₀).image π₀ ⊆ B.filter fun x ↦ w x = s₀ := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨himg₀ (mem_image_of_mem π₀ hx'.1), (hw₀ x).trans hx'.2⟩
    have hssub_s₀ : (A.filter fun x ↦ w x = s₀).image π₀ ⊂ B.filter fun x ↦ w x = s₀ :=
      ssubset_of_subset_of_ne hsub_s₀ (fun hEq ↦ hlt_s₀.ne (congrArg Finset.card hEq))
    obtain ⟨b, hb_in, hb_not_in⟩ := exists_of_ssubset hssub_s₀
    have hb_B : b ∈ B := (mem_filter.mp hb_in).1
    have hwb : w b = s₀ := (mem_filter.mp hb_in).2
    have hb_not_img : b ∉ A.image π₀ := by
      intro hb_img
      obtain ⟨x, hxA, rfl⟩ := mem_image.mp hb_img
      exact hb_not_in (mem_image_of_mem π₀ (mem_filter.mpr ⟨hxA, (hw₀ x).symm.trans hwb⟩))
    let π : Equiv.Perm α := π₀.trans (Equiv.swap (π₀ a) b)
    refine ⟨π, fun x ↦ ?_, ?_⟩
    · change w (Equiv.swap (π₀ a) b (π₀ x)) = w x
      by_cases h1 : π₀ x = π₀ a
      · rw [h1, Equiv.swap_apply_left, hwb]
        have hx : x = a := π₀.injective h1
        rw [hx]
      · by_cases h2 : π₀ x = b
        · rw [h2, Equiv.swap_apply_right, hw₀]
          have hwx : w x = s₀ := by rw [← hw₀ x, h2, hwb]
          exact hwx.symm
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hw₀]
    · rw [image_insert, insert_subset_iff]
      refine ⟨?_, ?_⟩
      · change Equiv.swap (π₀ a) b (π₀ a) ∈ B
        rw [Equiv.swap_apply_left]
        exact hb_B
      · intro y hy
        obtain ⟨x, hxA, rfl⟩ := mem_image.mp hy
        change Equiv.swap (π₀ a) b (π₀ x) ∈ B
        have hne1 : π₀ x ≠ π₀ a := fun hEq ↦ ha (π₀.injective hEq ▸ hxA)
        have hne2 : π₀ x ≠ b := fun hEq ↦ hb_not_img (hEq ▸ mem_image_of_mem π₀ hxA)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact himg₀ (mem_image_of_mem π₀ hxA)

/-- The family of subcoalitions $\mathcal{A}_i(v) = \{S \in 2^{N \setminus \{i, j\}} :
S \cup \{i\} \in \mathcal{W}^v_{\min}\}$ partnering with player `i` in `v.minWinningCoalitions`. -/
noncomputable def SimpleGame.partnerSubcoalitions (v : SimpleGame N) (i j : N) :
    Finset (SubcoalitionWithout N i j) :=
  Finset.univ.filter fun S : SubcoalitionWithout N i j ↦ S.1 ∪ {i} ∈ v.minWinningCoalitions

/-- Definitional expansion of `SimpleGame.partnerSubcoalitions`. -/
theorem SimpleGame.partnerSubcoalitions_def (v : SimpleGame N) (i j : N) :
    v.partnerSubcoalitions i j =
      Finset.univ.filter
        (fun S : SubcoalitionWithout N i j ↦ S.1 ∪ {i} ∈ v.minWinningCoalitions) := by
  rfl

/-- Membership in `v.partnerSubcoalitions i j`. -/
@[simp]
theorem SimpleGame.mem_partnerSubcoalitions {v : SimpleGame N} {i j : N}
    {S : SubcoalitionWithout N i j} :
    S ∈ v.partnerSubcoalitions i j ↔ S.1 ∪ {i} ∈ v.minWinningCoalitions := by
  simp [partnerSubcoalitions_def]

/-- The cardinality of `{S ∈ v.partnerSubcoalitions i j : S.1.card = s}` equals the number of
$i$-only minimal winning coalitions of size $s + 1$ in `v`. -/
theorem SimpleGame.card_partnerSubcoalitions_filter_eq (v : SimpleGame N) {i j : N} (hij : i ≠ j)
    (s : ℕ) :
    ((v.partnerSubcoalitions i j).filter fun S ↦ S.1.card = s).card =
      (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∉ W ∧ W.card = s + 1).card := by
  rw [v.card_minWinningCoalitions_only_eq hij (s + 1)]
  refine card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_partnerSubcoalitions] at hS
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨S.2.1, S.2.2, by omega, hS.1⟩
  · intro S₁ _ S₂ _ hEq
    exact Subtype.ext hEq
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rcases hS with ⟨hiS, hjS, hSc, hSi⟩
    refine ⟨⟨S, hiS, hjS⟩, ?_, rfl⟩
    simp only [mem_filter, mem_partnerSubcoalitions]
    exact ⟨hSi, by omega⟩

/-- Auxiliary coalition family $\mathcal{M}(\mathcal{B}_i, \mathcal{B}_j) =
\{T \cup \{i\} : T \in \mathcal{B}_i\} \cup \{S \cup \{j\} : S \in \mathcal{B}_j\}$ used to
construct $v_\pi$ in Proposition 2 (`\label{prop:DCAPR}`, line 494) and $\hat{v}_\pi$ in Theorem 1
(`\label{2}`, line 537). -/
def pairCoalitionFamily (i j : N) (ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)) :
    Finset (Finset N) :=
  (ℬ_i.image fun T ↦ T.1 ∪ {i}) ∪ (ℬ_j.image fun S ↦ S.1 ∪ {j})

omit [Fintype N] in
/-- Definitional expansion of `pairCoalitionFamily`. -/
theorem pairCoalitionFamily_def (i j : N) (ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)) :
    pairCoalitionFamily i j ℬ_i ℬ_j =
      (ℬ_i.image fun T ↦ T.1 ∪ {i}) ∪ (ℬ_j.image fun S ↦ S.1 ∪ {j}) := by
  rfl

omit [Fintype N] in
/-- Membership of `S.1 ∪ {i}` in `pairCoalitionFamily i j ℬ_i ℬ_j` when `i ≠ j`. -/
theorem mem_pairCoalitionFamily_left {i j : N} (hij : i ≠ j)
    {ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)} (S : SubcoalitionWithout N i j) :
    S.1 ∪ {i} ∈ pairCoalitionFamily i j ℬ_i ℬ_j ↔ S ∈ ℬ_i := by
  simp only [pairCoalitionFamily_def, mem_union, mem_image]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨S, h, rfl⟩⟩
  rcases h with ⟨T, hT, hEq⟩ | ⟨T, _, hEq⟩
  · have hST : T.1 = S.1 := by
      ext x
      have hx := congrArg (x ∈ ·) hEq
      simp only [mem_union, mem_singleton] at hx
      by_cases hxi : x = i
      · subst hxi; simp [T.2.1, S.2.1]
      · simpa [hxi] using hx
    exact (Subtype.ext hST) ▸ hT
  · have hi_in : i ∈ T.1 ∪ {j} := hEq.symm ▸ mem_union_right S.1 (mem_singleton_self i)
    rcases mem_union.mp hi_in with hiT | hij'
    · exact False.elim (T.2.1 hiT)
    · exact False.elim (hij (mem_singleton.mp hij'))

omit [Fintype N] in
/-- Membership of `S.1 ∪ {j}` in `pairCoalitionFamily i j ℬ_i ℬ_j` when `i ≠ j`. -/
theorem mem_pairCoalitionFamily_right {i j : N} (hij : i ≠ j)
    {ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)} (S : SubcoalitionWithout N i j) :
    S.1 ∪ {j} ∈ pairCoalitionFamily i j ℬ_i ℬ_j ↔ S ∈ ℬ_j := by
  simp only [pairCoalitionFamily_def, mem_union, mem_image]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨S, h, rfl⟩⟩
  rcases h with ⟨T, _, hEq⟩ | ⟨T, hT, hEq⟩
  · have hj_in : j ∈ T.1 ∪ {i} := hEq.symm ▸ mem_union_right S.1 (mem_singleton_self j)
    rcases mem_union.mp hj_in with hjT | hji'
    · exact False.elim (T.2.2 hjT)
    · exact False.elim (hij (mem_singleton.mp hji').symm)
  · have hST : T.1 = S.1 := by
      ext x
      have hx := congrArg (x ∈ ·) hEq
      simp only [mem_union, mem_singleton] at hx
      by_cases hxj : x = j
      · subst hxj; simp [T.2.2, S.2.2]
      · simpa [hxj] using hx
    exact (Subtype.ext hST) ▸ hT

/-- If $\mathcal{B}_i \subseteq v.\mathrm{partnerSubcoalitions}\,i\,j$ and
$\mathcal{B}_j \subseteq \mathcal{B}_i$ with $i \neq j$, then `pairCoalitionFamily i j ℬ_i ℬ_j` is
an inclusion antichain. -/
theorem isAntichain_pairCoalitionFamily {v : SimpleGame N} {i j : N} (hij : i ≠ j)
    {ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)}
    (hℬ_i : ℬ_i ⊆ v.partnerSubcoalitions i j) (hℬ_j : ℬ_j ⊆ ℬ_i) :
    IsAntichain (· ⊆ ·) (pairCoalitionFamily i j ℬ_i ℬ_j : Set (Finset N)) := by
  intro A hA B hB hne hAB
  rw [mem_coe, pairCoalitionFamily_def, mem_union, mem_image, mem_image] at hA hB
  rcases hA with ⟨T₁, hT₁, rfl⟩ | ⟨S₁, hS₁, rfl⟩ <;>
    rcases hB with ⟨T₂, hT₂, rfl⟩ | ⟨S₂, hS₂, rfl⟩
  · exact v.isAntichain_minWinningCoalitions
      (SimpleGame.mem_partnerSubcoalitions.mp (hℬ_i hT₁))
      (SimpleGame.mem_partnerSubcoalitions.mp (hℬ_i hT₂)) hne hAB
  · have hi_in : i ∈ S₂.1 ∪ {j} := hAB (mem_union_right T₁.1 (mem_singleton_self i))
    rcases mem_union.mp hi_in with hiS₂ | hij'
    · exact S₂.2.1 hiS₂
    · exact hij (mem_singleton.mp hij')
  · have hj_in : j ∈ T₂.1 ∪ {i} := hAB (mem_union_right S₁.1 (mem_singleton_self j))
    rcases mem_union.mp hj_in with hjT₂ | hji'
    · exact T₂.2.2 hjT₂
    · exact hij (mem_singleton.mp hji').symm
  · have hsub : S₁.1 ∪ {i} ⊆ S₂.1 ∪ {i} := by
      intro x hx
      rcases mem_union.mp hx with hxS₁ | hxi
      · rcases mem_union.mp (hAB (mem_union_left _ hxS₁)) with hxS₂ | hxj
        · exact mem_union_left _ hxS₂
        · exact False.elim (S₁.2.2 (mem_singleton.mp hxj ▸ hxS₁))
      · exact mem_union_right _ hxi
    have hne' : S₁.1 ∪ {i} ≠ S₂.1 ∪ {i} := by
      intro hEq
      apply hne
      have hS_eq : S₁.1 = S₂.1 := by
        ext x
        have hx := congrArg (x ∈ ·) hEq
        simp only [mem_union, mem_singleton] at hx
        by_cases hxi : x = i
        · subst hxi; simp [S₁.2.1, S₂.2.1]
        · simpa [hxi] using hx
      rw [hS_eq]
    exact v.isAntichain_minWinningCoalitions
      (SimpleGame.mem_partnerSubcoalitions.mp (hℬ_i (hℬ_j hS₁)))
      (SimpleGame.mem_partnerSubcoalitions.mp (hℬ_i (hℬ_j hS₂))) hne' hsub

omit [Fintype N] in
/-- Nonemptiness and absence of `∅` for `pairCoalitionFamily i j ℬ_i ℬ_j` when `ℬ_i.Nonempty`. -/
theorem pairCoalitionFamily_nonempty_and_empty_notMem {i j : N}
    {ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)} (h_ne : ℬ_i.Nonempty) :
    (pairCoalitionFamily i j ℬ_i ℬ_j).Nonempty ∧ ∅ ∉ pairCoalitionFamily i j ℬ_i ℬ_j := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT⟩ := h_ne
    exact ⟨T.1 ∪ {i}, mem_union_left _ (mem_image_of_mem _ hT)⟩
  · simp only [pairCoalitionFamily_def, mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨fun T _ hEq ↦ ?_, fun S _ hEq ↦ ?_⟩
    · exact notMem_empty i (hEq ▸ mem_union_right T.1 (mem_singleton_self i))
    · exact notMem_empty j (hEq ▸ mem_union_right S.1 (mem_singleton_self j))

/-- In the simple game built from `pairCoalitionFamily i j ℬ_i ℬ_j` with
$\mathcal{B}_j \subseteq \mathcal{B}_i$ and $i \neq j$, player `i` is at least as desirable as
player `j` ($i \succeq j$). -/
theorem desirable_ofMinWinningCoalitions_pairCoalitionFamily {i j : N}
    (hij : i ≠ j) {ℬ_i ℬ_j : Finset (SubcoalitionWithout N i j)} (h_ne : ℬ_i.Nonempty)
    (hℬ_j : ℬ_j ⊆ ℬ_i) :
    (GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions (pairCoalitionFamily i j ℬ_i ℬ_j)
      (pairCoalitionFamily_nonempty_and_empty_notMem h_ne).1
      (pairCoalitionFamily_nonempty_and_empty_notMem h_ne).2).Desirable i j := by
  rw [GameTheory.Coalition.SimpleGame.desirable_iff]
  intro S hiS hjS hSj
  rw [GameTheory.Coalition.SimpleGame.mem_ofMinWinningCoalitions_iff] at hSj ⊢
  obtain ⟨W, hW, hWSj⟩ := hSj
  rw [pairCoalitionFamily_def, mem_union, mem_image, mem_image] at hW
  rcases hW with ⟨T, _, rfl⟩ | ⟨T, hT, rfl⟩
  · have hi_in : i ∈ S ∪ {j} := hWSj (mem_union_right T.1 (mem_singleton_self i))
    rcases mem_union.mp hi_in with hiS' | hij'
    · exact False.elim (hiS hiS')
    · exact False.elim (hij (mem_singleton.mp hij'))
  · have hTS : T.1 ⊆ S := fun x hx ↦ by
      rcases mem_union.mp (hWSj (mem_union_left _ hx)) with hxS | hxj
      · exact hxS
      · exact False.elim (T.2.2 (mem_singleton.mp hxj ▸ hx))
    refine ⟨T.1 ∪ {i}, ?_, union_subset_union_left hTS⟩
    rw [pairCoalitionFamily_def, mem_union]
    exact Or.inl (mem_image_of_mem _ (hℬ_j hT))

/-! ### 2. Proposition 2 -/

/-- Directional form of Proposition 2 (`\label{prop:DCAPR}`,
`main.tex`, lines 478–502): if a ranking solution $R$ satisfies
Property 1 (DM) and even the literal single-direction AMWC formula `SatisfiesAMWCLiteral`, then
$\theta_v(i) = \theta_v(j)$ implies $i \, R^v \, j$. -/
theorem rel_of_theta_eq_of_literal {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hAMWC : SatisfiesAMWCLiteral R)
    (v : SimpleGame N) {i j : N} (htheta : v.theta i = v.theta j) :
    R v i j := by
  by_cases hij : i = j
  · subst hij
    exact (R v).refl i
  · let 𝒜_i := v.partnerSubcoalitions i j
    by_cases h𝒜_ne : 𝒜_i.Nonempty
    · let 𝒜_j' : Finset (SubcoalitionWithout N i j) :=
        Finset.univ.filter fun S : SubcoalitionWithout N i j ↦ S.1 ∪ {j} ∈ v.minWinningCoalitions
      have hcard_eq : ∀ s : ℕ,
          (𝒜_j'.filter fun S ↦ S.1.card = s).card =
          (𝒜_i.filter fun S ↦ S.1.card = s).card := by
        intro s
        have hsize := (v.theta_eq_iff_forall_sizeCount i j).mp htheta (s + 1)
        rw [v.sizeCount_eq_both_add_only i j (s + 1),
          v.sizeCount_eq_both_add_only j i (s + 1)] at hsize
        have hboth :
            (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = s + 1) =
            (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = s + 1) := by
          ext W; simp [and_left_comm]
        rw [hboth, Nat.add_left_cancel_iff] at hsize
        rw [v.card_partnerSubcoalitions_filter_eq hij s, hsize,
          v.card_minWinningCoalitions_only_eq (Ne.symm hij) (s + 1)]
        refine card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
        · intro S hS
          simp only [𝒜_j', mem_filter, mem_univ, true_and] at hS ⊢
          exact ⟨S.2.2, S.2.1, by omega, hS.1⟩
        · intro S₁ _ S₂ _ hEq; exact Subtype.ext hEq
        · intro S hS
          simp only [mem_filter, mem_univ, true_and] at hS
          rcases hS with ⟨hjS, hiS, hSc, hSj⟩
          refine ⟨⟨S, hiS, hjS⟩, ?_, rfl⟩
          simp only [𝒜_j', mem_filter, mem_univ, true_and]
          exact ⟨hSj, by omega⟩
      obtain ⟨π, hwπ, himg_sub⟩ :=
        exists_perm_preserve_weight_image_subset (fun S : SubcoalitionWithout N i j ↦ S.1.card)
          𝒜_j' 𝒜_i (fun s ↦ (hcard_eq s).le)
      have hcard_tot : 𝒜_j'.card = 𝒜_i.card := by
        have h1 : 𝒜_j'.card = ∑ s ∈ Finset.range (Fintype.card N + 1),
            (𝒜_j'.filter fun S ↦ S.1.card = s).card := by
          rw [← card_biUnion]
          · congr 1; ext S; simp only [mem_biUnion, mem_range, mem_filter]
            exact ⟨fun hS ↦ ⟨S.1.card, Nat.lt_succ_of_le S.1.card_le_univ, hS, rfl⟩,
              fun ⟨_, _, hS, _⟩ ↦ hS⟩
          · intro s₁ _ s₂ _ hne
            simp only [Function.onFun, disjoint_filter]
            intro S _ h1 h2; omega
        have h2 : 𝒜_i.card = ∑ s ∈ Finset.range (Fintype.card N + 1),
            (𝒜_i.filter fun S ↦ S.1.card = s).card := by
          rw [← card_biUnion]
          · congr 1; ext S; simp only [mem_biUnion, mem_range, mem_filter]
            exact ⟨fun hS ↦ ⟨S.1.card, Nat.lt_succ_of_le S.1.card_le_univ, hS, rfl⟩,
              fun ⟨_, _, hS, _⟩ ↦ hS⟩
          · intro s₁ _ s₂ _ hne
            simp only [Function.onFun, disjoint_filter]
            intro S _ h1 h2; omega
        rw [h1, h2]
        exact sum_congr rfl fun s _ ↦ hcard_eq s
      have himg_eq : 𝒜_j'.image π = 𝒜_i :=
        eq_of_subset_of_card_le himg_sub
          (by rw [card_image_of_injective _ π.injective, hcard_tot])
      let ℳ_π := pairCoalitionFamily i j 𝒜_i 𝒜_i
      have hℳ_ne := pairCoalitionFamily_nonempty_and_empty_notMem (i := i) (j := j)
        (ℬ_j := 𝒜_i) h𝒜_ne
      have hℳ_anti := isAntichain_pairCoalitionFamily (v := v) (ℬ_i := 𝒜_i) (ℬ_j := 𝒜_i) hij
        Subset.rfl Subset.rfl
      let v_π : SimpleGame N :=
        GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ℳ_π hℳ_ne.1 hℳ_ne.2
      have hv_π_mwc : v_π.minWinningCoalitions = ℳ_π :=
        GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
          hℳ_ne.1 hℳ_ne.2 hℳ_anti
      have hEq_vπ : v_π.EquallyDesirable i j := by
        rw [GameTheory.Coalition.SimpleGame.equallyDesirable_iff_minWinningCoalitions]
        intro S hiS hjS
        let S_sub : SubcoalitionWithout N i j := ⟨S, hiS, hjS⟩
        rw [show S = S_sub.1 from rfl, hv_π_mwc, mem_pairCoalitionFamily_left hij,
          mem_pairCoalitionFamily_right hij]
      have hI_vπ : (R v_π).Indiff i j :=
        ((satisfiesDesirableMonotonicity_iff.mp hDM) v_π i j).1 hEq_vπ
      have hAMWC_pair : IsAMWCPair v v_π i j π := by
        rw [isAMWCPair_iff]
        refine ⟨hwπ, fun S ↦ ?_, fun S ↦ ?_⟩
        · rw [hv_π_mwc, mem_pairCoalitionFamily_left hij, SimpleGame.mem_partnerSubcoalitions]
        · rw [hv_π_mwc, mem_pairCoalitionFamily_right hij, ← himg_eq]
          simp [𝒜_j', π.injective.eq_iff]
      exact ((satisfiesAMWCLiteral_iff.mp hAMWC) v v_π i j π hAMWC_pair).mpr
        (GameTheory.WeakOrderPref.indiff_iff.mp hI_vπ).1
    · rw [not_nonempty_iff_eq_empty] at h𝒜_ne
      have hEq_v : v.EquallyDesirable i j := by
        rw [GameTheory.Coalition.SimpleGame.equallyDesirable_iff_minWinningCoalitions]
        intro S hiS hjS
        have hSi : S ∪ {i} ∉ v.minWinningCoalitions := by
          intro hSi
          have hmem : (⟨S, hiS, hjS⟩ : SubcoalitionWithout N i j) ∈ 𝒜_i :=
            SimpleGame.mem_partnerSubcoalitions.mpr hSi
          rw [h𝒜_ne] at hmem
          exact notMem_empty _ hmem
        have hSj : S ∪ {j} ∉ v.minWinningCoalitions := by
          intro hSj
          have hsize := (v.theta_eq_iff_forall_sizeCount i j).mp htheta (S.card + 1)
          rw [v.sizeCount_eq_both_add_only i j (S.card + 1),
            v.sizeCount_eq_both_add_only j i (S.card + 1)] at hsize
          have hboth :
              (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = S.card + 1) =
              (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = S.card + 1) := by
            ext W; simp [and_left_comm]
          rw [hboth, Nat.add_left_cancel_iff,
            ← v.card_partnerSubcoalitions_filter_eq hij S.card,
            show v.partnerSubcoalitions i j = 𝒜_i from rfl, h𝒜_ne, filter_empty,
            card_empty, eq_comm, card_eq_zero, filter_eq_empty_iff] at hsize
          have hcard_Sj : (S ∪ {j}).card = S.card + 1 := by
            rw [card_union_of_disjoint (disjoint_singleton_right.mpr hjS), card_singleton]
          have hj_in : j ∈ S ∪ {j} := mem_union_right S (mem_singleton_self j)
          have hi_not : i ∉ S ∪ {j} := by
            rw [mem_union, mem_singleton, not_or]
            exact ⟨hiS, hij⟩
          exact hsize hSj ⟨hj_in, hi_not, hcard_Sj⟩
        exact iff_of_false hSi hSj
      have hI_v : (R v).Indiff i j := ((satisfiesDesirableMonotonicity_iff.mp hDM) v i j).1 hEq_v
      exact (GameTheory.WeakOrderPref.indiff_iff.mp hI_v).1

/-- Proposition 2 (`\label{prop:DCAPR}`, `main.tex`, lines 478–502)
under the literal single-direction AMWC formula `SatisfiesAMWCLiteral`: if $R$ satisfies Property 1
(DM) and `SatisfiesAMWCLiteral`, then $\theta_v(i) = \theta_v(j)$ implies $i \, I^v \, j$ (by
applying `rel_of_theta_eq_of_literal` to both $(i, j)$ and $(j, i)$). -/
theorem symmPart_of_theta_eq_of_literal {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hAMWC : SatisfiesAMWCLiteral R)
    (v : SimpleGame N) {i j : N} (htheta : v.theta i = v.theta j) :
    (R v).Indiff i j :=
  GameTheory.WeakOrderPref.indiff_iff.mpr
    ⟨rel_of_theta_eq_of_literal hDM hAMWC v htheta,
     rel_of_theta_eq_of_literal hDM hAMWC v htheta.symm⟩

/-- Proposition 2 (`\label{prop:DCAPR}`, `main.tex`, lines 478–502):
Let $R$ be a ranking solution satisfying Property 1 (DM) and Property 2 (AMWC). Then for any simple
game $v \in \mathcal{SG}^N$ and any players $i, j \in N$ such that $\theta_v(i) = \theta_v(j)$, we
have $i \, I^v \, j$. -/
theorem symmPart_of_theta_eq {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hAMWC : SatisfiesAMWC R)
    (v : SimpleGame N) {i j : N} (htheta : v.theta i = v.theta j) :
    (R v).Indiff i j :=
  symmPart_of_theta_eq_of_literal hDM hAMWC.satisfiesAMWCLiteral v htheta

/-! ### 3. Theorem 1 -/

/-- Forward implication of Theorem 1 (`\label{2}`, `main.tex`,
lines 515–556): if $R$ satisfies Properties 1 (DM), 2 (AMWC), and 3 (ILMWC), then
$i \, P_{\boldsymbol{l}}^v \, j \implies i \, P^v \, j$. -/
theorem asymmPart_of_lrmAsymm {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hAMWC : SatisfiesAMWC R) (hILMWC : SatisfiesILMWC R)
    (v : SimpleGame N) {i j : N} (hP : lrmAsymm v i j) :
    (R v).Strict i j := by
  rw [lrmAsymm_iff, lexGt_iff] at hP
  obtain ⟨m₀, h_eq, h_lt⟩ := hP
  have hij : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ h_lt
  let k' : ℕ := m₀.val + 1
  -- Truncate `v` to minimal winning coalitions of size `≤ k'` (`main.tex`, line 518)
  let 𝒮_gt : Finset (Finset N) := v.minWinningCoalitions.filter fun S ↦ k' < S.card
  let ℳ' : Finset (Finset N) := v.minWinningCoalitions.filter fun S ↦ S.card ≤ k'
  have hℳ'_sub : ℳ' ⊆ v.minWinningCoalitions := filter_subset _ _
  have hi_k'_pos : 0 < v.sizeCount i k' := by
    have : v.theta j m₀ < v.theta i m₀ := h_lt
    rw [SimpleGame.theta_apply, SimpleGame.theta_apply] at this
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  have hℳ'_ne : ℳ'.Nonempty := by
    rw [SimpleGame.sizeCount_eq_card_filter, card_pos] at hi_k'_pos
    obtain ⟨W, hW⟩ := hi_k'_pos
    have hW' := mem_filter.mp hW
    exact ⟨W, mem_filter.mpr ⟨hW'.1, hW'.2.2.le⟩⟩
  have hℳ'_no_empty : ∅ ∉ ℳ' := fun h ↦
    (GameTheory.Coalition.SimpleGame.card_pos_of_mem_minWinningCoalitions (hℳ'_sub h)).ne'
      card_empty
  have hℳ'_anti : IsAntichain (· ⊆ ·) (ℳ' : Set (Finset N)) :=
    v.isAntichain_minWinningCoalitions.subset hℳ'_sub
  let v' : SimpleGame N :=
    GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ℳ' hℳ'_ne hℳ'_no_empty
  have hv'_mwc : v'.minWinningCoalitions = ℳ' :=
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
      hℳ'_ne hℳ'_no_empty hℳ'_anti
  -- Partner subcoalitions of `i` and `j` in `v'`
  let 𝒜_i : Finset (SubcoalitionWithout N i j) := v'.partnerSubcoalitions i j
  let 𝒜_j : Finset (SubcoalitionWithout N i j) :=
    Finset.univ.filter fun S : SubcoalitionWithout N i j ↦ S.1 ∪ {j} ∈ v'.minWinningCoalitions
  have hcard_le : ∀ s : ℕ,
      (𝒜_j.filter fun S ↦ S.1.card = s).card ≤ (𝒜_i.filter fun S ↦ S.1.card = s).card ∧
      (s + 1 = k' →
        (𝒜_j.filter fun S ↦ S.1.card = s).card < (𝒜_i.filter fun S ↦ S.1.card = s).card) := by
    intro s
    have h_aj : (𝒜_j.filter fun S ↦ S.1.card = s).card =
        (v'.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∉ W ∧ W.card = s + 1).card := by
      rw [v'.card_minWinningCoalitions_only_eq (Ne.symm hij) (s + 1)]
      refine card_bij (fun S _ ↦ S.1) ?_ ?_ ?_
      · intro S hS
        simp only [𝒜_j, mem_filter, mem_univ, true_and] at hS ⊢
        exact ⟨S.2.2, S.2.1, by omega, hS.1⟩
      · intro S₁ _ S₂ _ hEq; exact Subtype.ext hEq
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        rcases hS with ⟨hjS, hiS, hSc, hSj⟩
        refine ⟨⟨S, hiS, hjS⟩, ?_, rfl⟩
        simp only [𝒜_j, mem_filter, mem_univ, true_and]
        exact ⟨hSj, by omega⟩
    rw [v'.card_partnerSubcoalitions_filter_eq hij s, h_aj]
    by_cases hs : s + 1 ≤ k'
    · have hv'_eq_v : ∀ (a b : N),
          (v'.minWinningCoalitions.filter fun W ↦ a ∈ W ∧ b ∉ W ∧ W.card = s + 1) =
          (v.minWinningCoalitions.filter fun W ↦ a ∈ W ∧ b ∉ W ∧ W.card = s + 1) := by
        intro a b
        ext W
        simp only [hv'_mwc, ℳ', mem_filter]
        exact ⟨fun ⟨⟨hW, _⟩, h⟩ ↦ ⟨hW, h⟩, fun ⟨hW, ha, hb, hc⟩ ↦ ⟨⟨hW, hc ▸ hs⟩, ha, hb, hc⟩⟩
      rw [hv'_eq_v i j, hv'_eq_v j i]
      have hboth :
          (v.minWinningCoalitions.filter fun W ↦ j ∈ W ∧ i ∈ W ∧ W.card = s + 1) =
          (v.minWinningCoalitions.filter fun W ↦ i ∈ W ∧ j ∈ W ∧ W.card = s + 1) := by
        ext W; simp [and_left_comm]
      rcases lt_or_eq_of_le hs with hslt | hseq
      · have hm : s < m₀.val := by omega
        have heq_s := h_eq ⟨s, hm.trans m₀.isLt⟩ hm
        rw [SimpleGame.theta_apply, SimpleGame.theta_apply,
          v.sizeCount_eq_both_add_only i j (s + 1),
          v.sizeCount_eq_both_add_only j i (s + 1), hboth] at heq_s
        omega
      · have hlt_s := h_lt
        have hseq' : s + 1 = m₀.val + 1 := hseq
        rw [SimpleGame.theta_apply, SimpleGame.theta_apply, ← hseq',
          v.sizeCount_eq_both_add_only i j (s + 1),
          v.sizeCount_eq_both_add_only j i (s + 1), hboth] at hlt_s
        omega
    · have hempty : ∀ (a b : N),
          (v'.minWinningCoalitions.filter fun W ↦ a ∈ W ∧ b ∉ W ∧ W.card = s + 1) = ∅ := by
        intro a b
        rw [filter_eq_empty_iff]
        intro W hW ⟨_, _, hc⟩
        have hle := (mem_filter.mp (hv'_mwc ▸ hW)).2
        omega
      rw [hempty i j, hempty j i, card_empty]
      exact ⟨le_rfl, fun h ↦ False.elim (hs h.le)⟩
  obtain ⟨π, hwπ, himg_sub⟩ :=
    exists_perm_preserve_weight_image_subset (fun S : SubcoalitionWithout N i j ↦ S.1.card)
      𝒜_j 𝒜_i (fun s ↦ (hcard_le s).1)
  have hlt_m₀ : (𝒜_j.filter fun S ↦ S.1.card = m₀.val).card <
      (𝒜_i.filter fun S ↦ S.1.card = m₀.val).card := (hcard_le m₀.val).2 rfl
  have h𝒜_i_ne : 𝒜_i.Nonempty := by
    have hpos : 0 < (𝒜_i.filter fun S ↦ S.1.card = m₀.val).card :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_m₀
    exact (card_pos.mp hpos).mono (filter_subset _ _)
  let 𝒯_j : Finset (SubcoalitionWithout N i j) := 𝒜_j.image π
  have h𝒯_ssub : 𝒯_j ⊂ 𝒜_i := by
    refine ssubset_of_subset_of_ne himg_sub fun hEq ↦ hlt_m₀.ne ?_
    have h1 : ((𝒜_j.filter fun S ↦ S.1.card = m₀.val).image π) =
        𝒜_i.filter fun S ↦ S.1.card = m₀.val := by
      rw [← hEq]
      ext T
      simp only [𝒯_j, mem_image, mem_filter]
      refine ⟨fun ⟨S, ⟨hS, hSc⟩, hπS⟩ ↦ ⟨⟨S, hS, hπS⟩, by rw [← hπS, hwπ, hSc]⟩,
        fun ⟨⟨S, hS, hπS⟩, hTc⟩ ↦ ⟨S, ⟨hS, by rw [← hwπ S, hπS, hTc]⟩, hπS⟩⟩
    rw [← h1, card_image_of_injective _ π.injective]
  obtain ⟨T₀, hT₀_in, hT₀_not_in⟩ := exists_of_ssubset h𝒯_ssub
  -- Build `\hat{v}_π` (`main.tex`, lines 535–538)
  let ℳ_hat := pairCoalitionFamily i j 𝒜_i 𝒯_j
  have hℳ_hat_ne := pairCoalitionFamily_nonempty_and_empty_notMem (i := i) (j := j)
    (ℬ_j := 𝒯_j) h𝒜_i_ne
  have hℳ_hat_anti := isAntichain_pairCoalitionFamily (v := v') (ℬ_i := 𝒜_i) (ℬ_j := 𝒯_j) hij
    Subset.rfl himg_sub
  let v_hat : SimpleGame N :=
    GameTheory.Coalition.SimpleGame.ofMinWinningCoalitions ℳ_hat hℳ_hat_ne.1 hℳ_hat_ne.2
  have hv_hat_mwc : v_hat.minWinningCoalitions = ℳ_hat :=
    GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions
      hℳ_hat_ne.1 hℳ_hat_ne.2 hℳ_hat_anti
  have hStrict_v_hat : v_hat.StrictlyDesirable i j := by
    rw [GameTheory.Coalition.SimpleGame.strictlyDesirable_iff]
    refine ⟨desirable_ofMinWinningCoalitions_pairCoalitionFamily hij h𝒜_i_ne himg_sub,
      ⟨T₀.1, T₀.2.1, T₀.2.2, ?_, ?_⟩⟩
    · apply v_hat.winning_of_mem_minWinningCoalitions
      rw [hv_hat_mwc, mem_pairCoalitionFamily_left hij]
      exact hT₀_in
    · intro hwin
      obtain ⟨W, hW, hWT₀⟩ := v_hat.mem_winning_iff_exists_mem_minWinningCoalitions.mp hwin
      rw [hv_hat_mwc] at hW
      dsimp only [ℳ_hat] at hW
      rw [pairCoalitionFamily_def, mem_union, mem_image, mem_image] at hW
      rcases hW with ⟨U, _, rfl⟩ | ⟨U, hU, rfl⟩
      · have hi_in : i ∈ T₀.1 ∪ {j} := hWT₀ (mem_union_right U.1 (mem_singleton_self i))
        rcases mem_union.mp hi_in with hiT₀ | hij'
        · exact T₀.2.1 hiT₀
        · exact hij (mem_singleton.mp hij')
      · have hUi : U.1 ∪ {i} ⊆ T₀.1 ∪ {i} := by
          intro x hx
          rcases mem_union.mp hx with hxU | hxi
          · rcases mem_union.mp (hWT₀ (mem_union_left _ hxU)) with hxT₀ | hxj
            · exact mem_union_left _ hxT₀
            · exact False.elim (U.2.2 (mem_singleton.mp hxj ▸ hxU))
          · exact mem_union_right _ hxi
        have hUi_mem : U.1 ∪ {i} ∈ v'.minWinningCoalitions :=
          SimpleGame.mem_partnerSubcoalitions.mp (himg_sub hU)
        have hT₀i_mem : T₀.1 ∪ {i} ∈ v'.minWinningCoalitions :=
          SimpleGame.mem_partnerSubcoalitions.mp hT₀_in
        have hEq_Ui : U.1 ∪ {i} = T₀.1 ∪ {i} := by
          by_contra hne
          exact GameTheory.Coalition.SimpleGame.isAntichain_minWinningCoalitions v'
            hUi_mem hT₀i_mem hne hUi
        have hUT₀ : U = T₀ := by
          ext x
          have hx := congrArg (x ∈ ·) hEq_Ui
          simp only [mem_union, mem_singleton] at hx
          by_cases hxi : x = i
          · subst hxi; simp [U.2.1, T₀.2.1]
          · simpa [hxi] using hx
        exact hT₀_not_in (hUT₀ ▸ hU)
  have hP_v_hat : (R v_hat).Strict i j :=
    ((satisfiesDesirableMonotonicity_iff.mp hDM) v_hat i j).2 hStrict_v_hat
  have hAMWC_pair : IsAMWCPair v' v_hat i j π := by
    rw [isAMWCPair_iff]
    refine ⟨hwπ, fun S ↦ ?_, fun S ↦ ?_⟩
    · rw [hv_hat_mwc, mem_pairCoalitionFamily_left hij, SimpleGame.mem_partnerSubcoalitions]
    · rw [hv_hat_mwc, mem_pairCoalitionFamily_right hij]
      simp [𝒯_j, 𝒜_j]
  have hP_v' : (R v').Strict i j := (hAMWC.strict_iff hAMWC_pair).mpr hP_v_hat
  -- Apply Property 3 (ILMWC) from `v'` to `v` with `𝒮_h = 𝒮_gt` (`main.tex`, line 556)
  have hILMWC_ext : IsILMWCExtension v' v i j 𝒮_gt := by
    rw [isILMWCExtension_iff]
    refine ⟨fun S hS ↦ ?_, ?_⟩
    · have hS_gt : k' < S.card := (mem_filter.mp hS).2
      have hmax_le : v'.maxCoalitionSizePair i j ≤ k' := by
        simp only [SimpleGame.maxCoalitionSizePair_def, Finset.sup_le_iff, mem_filter, hv'_mwc, ℳ']
        intro W hW
        exact hW.1.2
      omega
    · ext W
      simp only [hv'_mwc, ℳ', 𝒮_gt, mem_union, mem_filter]
      exact ⟨fun hW ↦ (le_or_gt W.card k').imp (fun h ↦ ⟨hW, h⟩) (fun h ↦ ⟨hW, h⟩),
        fun h ↦ h.elim And.left And.left⟩
  exact (satisfiesILMWC_iff.mp hILMWC) v' v i j 𝒮_gt hILMWC_ext hP_v'

/-- Theorem 1 (`\label{2}`, uniqueness direction, `main.tex`,
lines 504–570): any ranking solution $R$ satisfying Properties 1 (DM), 2 (AMWC), and 3 (ILMWC)
equals the LRM solution $R_{\boldsymbol{l}}$. -/
theorem eq_lrmSolution_of_axioms {R : RankingSolution N}
    (hDM : SatisfiesDesirableMonotonicity R) (hAMWC : SatisfiesAMWC R)
    (hILMWC : SatisfiesILMWC R) :
    R = lrmSolution := by
  funext v
  have hP_iff : ∀ i j : N, (R v).Strict i j ↔ (lrmSolution v).Strict i j := by
    intro i j
    rw [← lrmAsymm_def]
    refine ⟨fun hP ↦ ?_, asymmPart_of_lrmAsymm hDM hAMWC hILMWC v⟩
    rcases (lrmSolution v).trichotomy i j with hlt | hEq | hgt
    · rw [← lrmAsymm_def] at hlt
      exact hlt
    · rw [← lrmSymm_def, lrmSymm_iff] at hEq
      have hI : (R v).Indiff i j := symmPart_of_theta_eq hDM hAMWC v hEq
      rw [GameTheory.WeakOrderPref.strict_iff] at hP
      rw [GameTheory.WeakOrderPref.indiff_iff] at hI
      exact False.elim (hP.2 hI.2)
    · rw [← lrmAsymm_def] at hgt
      have hP_ji : (R v).Strict j i := asymmPart_of_lrmAsymm hDM hAMWC hILMWC v hgt
      rw [GameTheory.WeakOrderPref.strict_iff] at hP hP_ji
      exact False.elim (hP_ji.2 hP.1)
  have hI_iff : ∀ i j : N, (R v).Indiff i j ↔ (lrmSolution v).Indiff i j := by
    intro i j
    rw [← lrmSymm_def]
    refine ⟨fun hI ↦ ?_, fun hEq ↦
      symmPart_of_theta_eq hDM hAMWC v ((lrmSymm_iff v i j).mp hEq)⟩
    rcases (lrmSolution v).trichotomy i j with hlt | hEq | hgt
    · have hP_ij : (R v).Strict i j := (hP_iff i j).mpr hlt
      rw [GameTheory.WeakOrderPref.strict_iff] at hP_ij
      rw [GameTheory.WeakOrderPref.indiff_iff] at hI
      exact False.elim (hP_ij.2 hI.2)
    · rw [← lrmSymm_def] at hEq
      exact hEq
    · have hP_ji : (R v).Strict j i := (hP_iff j i).mpr hgt
      rw [GameTheory.WeakOrderPref.strict_iff] at hP_ji
      rw [GameTheory.WeakOrderPref.indiff_iff] at hI
      exact False.elim (hP_ji.2 hI.1)
  exact totalPreorder_ext_strict_indiff hP_iff hI_iff

/-- Theorem 1 (`\label{2}`, `main.tex`, lines 504–570):
The LRM solution $R_{\boldsymbol{l}}$ is the unique ranking solution that fulfils Properties 1
(Desirable Monotonicity), 2 (Anonymity of Minimal Winning Coalitions),
and 3 (Independence of Larger Minimal Winning Coalitions). -/
theorem eq_lrmSolution_iff (R : RankingSolution N) :
    (SatisfiesDesirableMonotonicity R ∧ SatisfiesAMWC R ∧ SatisfiesILMWC R) ↔
      R = lrmSolution :=
  ⟨fun ⟨hDM, hAMWC, hILMWC⟩ ↦ eq_lrmSolution_of_axioms hDM hAMWC hILMWC,
   fun h ↦ h ▸ ⟨satisfiesDesirableMonotonicity_lrmSolution,
     satisfiesAMWC_lrmSolution, satisfiesILMWC_lrmSolution⟩⟩

end CharacterizationProofs

end

end Papers.arxiv_2207_07302
