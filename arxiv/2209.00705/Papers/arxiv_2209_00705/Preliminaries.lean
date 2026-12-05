module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu,
   "Finite groups with large Chermak-Delgado lattices", arXiv:2209.00705,
   https://arxiv.org/abs/2209.00705v1, DOI: https://doi.org/10.1017/S0004972722000806. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.Subgroup.Interval
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Preliminaries for Finite Groups with Large Chermak–Delgado Lattices

Foundational subgroup-counting, measure-image, cyclic/abelian evaluation, and external-pillar
specialization lemmas supporting the classification of finite groups $G$ satisfying
$\lvert \mathcal{CD}(G) \rvert = \lvert L(G) \rvert - k$ for $k = 1, 2$:

1. **`ℕ`-subtraction guard & isomorphism invariance**: guarding truncated subtraction in
   $\lvert \mathcal{CD}(G) \rvert = \lvert L(G) \rvert - k$ via
   $1 \le \lvert \mathcal{CD}(G) \rvert$, and invariance under group isomorphisms `G ≃* G'`.
2. **Complement counting & `|Im(m_G)|` bounds**: equating
   $\lvert \mathcal{CD}(G) \rvert = \lvert L(G) \rvert - k$ with the cardinality of the
   non-Chermak–Delgado complement, bounding $\lvert \mathrm{Im}(m_G) \rvert$, and analyzing
   $k = 1$ ($\lvert \mathrm{Im}(m_G) \rvert = 2$) and $k = 2$
   ($\lvert \mathrm{Im}(m_G) \rvert \in \{2, 3\}$ with uniqueness of the non-maximal measure value
   when $\lvert \mathrm{Im}(m_G) \rvert = 3$).
3. **Commutative, cyclic, and order-$3$-lattice $p$-group helpers**: characterization of
   $\mathcal{CD}(G)$ in finite abelian groups, exact counts for $C_p$ and $C_{p^2}$, and cyclic
   $p$-group recognition when $\lvert L(G) \rvert = 3$.
4. **Unique subgroup of order $p$ (nontriviality guard & sharp theorem)**: formal disproof of the
   unguarded finite $p$-group statement at $p = 2$, $P = C_1$, and the sharp equivalence under
   `[Nontrivial P]` with generalized quaternion indexing $Q_{2^n}$ ($n \ge 3$).
5. **Measure-image lower bound and `|Im(m_G)| = 2, 3` structural consequences**: Sylow-center
   measure-image lower bound and its specializations when $\lvert \mathrm{Im}(m_G) \rvert = 2$ or
   $\lvert \mathrm{Im}(m_G) \rvert = 3$.

## Main declarations

* `Papers.arxiv_2209_00705.natCard_eq_sub_iff_add`,
  `Papers.arxiv_2209_00705.natCard_chermakDelgado_congr`,
  `Papers.arxiv_2209_00705.natCard_eq_natCard_subgroup_sub_congr`.
* `Papers.arxiv_2209_00705.natCard_eq_sub_iff_natCard_not_isChermakDelgado`,
  `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_le_succ_not_isChermakDelgado`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_one_iff_existsUnique_not_isChermakDelgado`,
  `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_eq_two_of_sub_one`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_two_iff_exists_two_not_isChermakDelgado`,
  `Papers.arxiv_2209_00705.exists_two_not_isChermakDelgado_of_sub_two`,
  `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_eq_two_or_three_of_sub_two`,
  `Papers.arxiv_2209_00705.isChermakDelgado_of_ne_of_chermakDelgadoMeasure_eq_of_range_eq_three`.
* `Papers.arxiv_2209_00705.isChermakDelgado_iff_eq_top_of_isMulCommutative`,
  `Papers.arxiv_2209_00705.natCard_eq_one_of_isMulCommutative`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_one_of_multiplicative_zmod_prime`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_two_of_multiplicative_zmod_prime_sq`,
  `Papers.arxiv_2209_00705.nonempty_mulEquiv_multiplicative_zmod_prime_pow_of_isCyclic`,
  `nonempty_mulEquiv_multiplicative_zmod_prime_sq_of_card_subgroups_eq_three`.
* `Papers.arxiv_2209_00705.not_theoremA_unguarded` and
  `existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow`.
* `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_ge_sylow_center`,
  `Papers.arxiv_2209_00705.isPGroup_and_natCard_center_eq_of_range_chermakDelgadoMeasure_eq_two`,
  `Papers.arxiv_2209_00705.range_chermakDelgadoMeasure_eq_three_cases`.

## Source correspondence

* `main.tex` (`arXiv:2209.00705v1`):
  * Section 1 (`lines 54-72`): Chermak–Delgado measure, lattice, and non-triviality
    $\mathcal{CD}(G) \neq L(G)$.
  * Section 1 (`lines 92-99`, Theorem A) under `[Nontrivial P]`: `not_theoremA_unguarded` and
    `existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow`.
  * Section 1 (`lines 103-108`, Theorem B):
    `Papers.arxiv_2209_00705.natCard_range_chermakDelgadoMeasure_ge_sylow_center`.
  * Section 2 (`lines 147-188`): complement counting, measure-image bounds, abelian/cyclic
    evaluations, and $\lvert \mathrm{Im}(m_G) \rvert \in \{2, 3\}$ structural deductions.

## Formalization notes

* `main.tex` (`lines 92-94`, `arXiv:2209.00705v1`): Theorem A states
  the unique-order-$p$-subgroup equivalence for finite $p$-groups without explicitly writing the
  nontriviality hypothesis $\lvert P \rvert > 1$ (`[Nontrivial P]`). At $p = 2$ and
  $P = \mathrm{Multiplicative}(\mathbb{Z}/1\mathbb{Z})$, $P$ is cyclic (hence satisfies the
  right-hand side) yet has no subgroup of order $2$.
  `Papers.arxiv_2209_00705.not_theoremA_unguarded` records this counterexample to the unguarded
  statement and `existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow` gives the
  sharp equivalence under `[Nontrivial P]`.
-/

public section

namespace Papers.arxiv_2209_00705

/-! ### 1. `ℕ`-Subtraction Guard and Isomorphism Invariance -/

/-- Guarded `ℕ`-subtraction equivalence: because `ChermakDelgado G` is nonempty and finite,
$\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - k$ holds if and only if
$\lvert \mathcal{CD}(G) \rvert + k = \lvert \mathrm{Sub}(G) \rvert$. -/
theorem natCard_eq_sub_iff_add {G : Type*} [Group G] [Finite G] {k : ℕ} :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - k ↔
      Nat.card (ChermakDelgado G) + k = Nat.card (Subgroup G) := by
  have hpos : 0 < Nat.card (ChermakDelgado G) := Nat.card_pos
  omega

/-- Isomorphic finite groups have equal Chermak–Delgado lattice cardinalities. -/
theorem natCard_chermakDelgado_congr {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') :
    Nat.card (ChermakDelgado G) = Nat.card (ChermakDelgado G') := by
  let φ : ChermakDelgado G ≃ ChermakDelgado G' :=
    { toFun := fun H ↦ ⟨e.mapSubgroup H.toSubgroup, H.isChermakDelgado.map_equiv e⟩
      invFun := fun H ↦ ⟨e.symm.mapSubgroup H.toSubgroup, H.isChermakDelgado.map_equiv e.symm⟩
      left_inv := fun H ↦ ChermakDelgado.ext (e.mapSubgroup.left_inv H.toSubgroup)
      right_inv := fun H ↦ ChermakDelgado.ext (e.mapSubgroup.right_inv H.toSubgroup) }
  exact Nat.card_congr φ

/-- Isomorphic finite groups simultaneously satisfy
$\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - k$. -/
theorem natCard_eq_natCard_subgroup_sub_congr {G G' : Type*} [Group G] [Finite G]
    [Group G'] [Finite G'] (e : G ≃* G') {k : ℕ} :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - k ↔
      Nat.card (ChermakDelgado G') = Nat.card (Subgroup G') - k := by
  rw [natCard_chermakDelgado_congr e, Nat.card_congr e.mapSubgroup.toEquiv]

/-! ### 2. Non-Chermak–Delgado Complement Counting and Measure-Image Bounds -/

private lemma natCard_chermakDelgado_add_not_isChermakDelgado {G : Type*} [Group G] [Finite G] :
    Nat.card (ChermakDelgado G) + Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} =
      Nat.card (Subgroup G) := by
  classical
  have hfinSub : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let e : ChermakDelgado G ⊕ {H : Subgroup G // ¬ H.IsChermakDelgado} ≃ Subgroup G :=
    { toFun := Sum.elim ChermakDelgado.toSubgroup Subtype.val
      invFun := fun H ↦ if h : H.IsChermakDelgado then Sum.inl ⟨H, h⟩ else Sum.inr ⟨H, h⟩
      left_inv := by
        rintro (H | ⟨H, hH⟩)
        · dsimp only
          split_ifs with h
          · rfl
          · exact absurd H.isChermakDelgado h
        · dsimp only
          split_ifs with h
          · exact absurd h hH
          · rfl
      right_inv := fun H ↦ by dsimp only; split_ifs <;> rfl }
  rw [← Nat.card_sum, Nat.card_congr e]

private lemma nontrivial_of_two_le_natCard_subgroup {G : Type*} [Group G]
    (h : 2 ≤ Nat.card (Subgroup G)) : Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hsub : Subsingleton (Subgroup G) :=
    ⟨fun H K ↦ SetLike.ext fun x ↦ by
      have hx : x = 1 := Subsingleton.elim x 1
      simp [hx]⟩
  have h1 : Nat.card (Subgroup G) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨⊥⟩⟩
  omega

/-- For a finite group $G$ and $k \in \mathbb{N}$,
$\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - k$ if and only if $G$ has
exactly $k$ non-Chermak–Delgado subgroups. -/
theorem natCard_eq_sub_iff_natCard_not_isChermakDelgado {G : Type*} [Group G] [Finite G] {k : ℕ} :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - k ↔
      Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} = k := by
  have hsum := natCard_chermakDelgado_add_not_isChermakDelgado (G := G)
  rw [natCard_eq_sub_iff_add]
  omega

/-- Every subgroup outside $\mathcal{CD}(G)$ contributes at most one additional value beyond
$m^*(G)$, giving $\lvert \mathrm{Im}(m_G) \rvert \le
\lvert \{H \le G \mid H \notin \mathcal{CD}(G)\} \rvert + 1$. -/
theorem natCard_range_chermakDelgadoMeasure_le_succ_not_isChermakDelgado
    {G : Type*} [Group G] [Finite G] :
    Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) ≤
      Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} + 1 := by
  classical
  have hfinSub : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨M, hM⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  let f : Option {H : Subgroup G // ¬ H.IsChermakDelgado} →
      Set.range (Subgroup.chermakDelgadoMeasure (G := G))
    | none => ⟨Group.maxChermakDelgadoMeasure G, M, hM⟩
    | some H => ⟨H.1.chermakDelgadoMeasure, H.1, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨m, H, rfl⟩
    by_cases hH : H.IsChermakDelgado
    · exact ⟨none, Subtype.ext (Subgroup.isChermakDelgado_iff.mp hH).symm⟩
    · exact ⟨some ⟨H, hH⟩, rfl⟩
  have hle := Nat.card_le_card_of_surjective f hf
  rwa [Finite.card_option] at hle

/-- For a finite group $G$, $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 1$
if and only if $G$ has a unique non-Chermak–Delgado subgroup. -/
theorem natCard_eq_sub_one_iff_existsUnique_not_isChermakDelgado
    {G : Type*} [Group G] [Finite G] :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 1 ↔
      ∃! H₀ : Subgroup G, ¬ H₀.IsChermakDelgado := by
  rw [natCard_eq_sub_iff_natCard_not_isChermakDelgado, Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hsub, ⟨H⟩⟩ ↦ ⟨H.1, H.2, fun K hK ↦ ?_⟩, fun ⟨H₀, hH₀, huniq⟩ ↦ ⟨?_, ⟨⟨H₀, hH₀⟩⟩⟩⟩
  · exact congrArg Subtype.val (hsub.elim ⟨K, hK⟩ H)
  · exact ⟨fun A B ↦ Subtype.ext ((huniq A.1 A.2).trans (huniq B.1 B.2).symm)⟩

/-- If a finite group $G$ satisfies
$\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 1$, then its Chermak–Delgado
measure attains exactly $2$ distinct values. -/
theorem natCard_range_chermakDelgadoMeasure_eq_two_of_sub_one {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 1) :
    Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 2 := by
  have hadd := natCard_eq_sub_iff_add.mp hCD
  have hpos : 0 < Nat.card (ChermakDelgado G) := Nat.card_pos
  have hnt : Nontrivial G := nontrivial_of_two_le_natCard_subgroup (by omega)
  have h2 : 2 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    Group.two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial
  have hle := natCard_range_chermakDelgadoMeasure_le_succ_not_isChermakDelgado (G := G)
  have hnot1 : Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} = 1 :=
    natCard_eq_sub_iff_natCard_not_isChermakDelgado.mp hCD
  omega

/-- For a finite group $G$, $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$
if and only if there are two distinct subgroups $H_1 \neq H_2$ such that the non-Chermak–Delgado
subgroups of $G$ are precisely $H_1$ and $H_2$. -/
theorem natCard_eq_sub_two_iff_exists_two_not_isChermakDelgado
    {G : Type*} [Group G] [Finite G] :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2 ↔
      ∃ H₁ H₂ : Subgroup G, H₁ ≠ H₂ ∧
        ∀ H : Subgroup G, ¬ H.IsChermakDelgado ↔ H = H₁ ∨ H = H₂ := by
  classical
  have hfinSub : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let instFin : Fintype {H : Subgroup G // ¬ H.IsChermakDelgado} := Fintype.ofFinite _
  rw [natCard_eq_sub_iff_natCard_not_isChermakDelgado, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_two]
  constructor
  · rintro ⟨a, b, hab, huniv⟩
    refine ⟨a.1, b.1, fun heq ↦ hab (Subtype.ext heq), fun H ↦ ?_⟩
    constructor
    · intro hH
      have hmem : (⟨H, hH⟩ : {K : Subgroup G // ¬ K.IsChermakDelgado}) ∈
          ({a, b} : Finset _) := by
        rw [← huniv]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
    · rintro (rfl | rfl)
      · exact a.2
      · exact b.2
  · rintro ⟨H₁, H₂, hne, hiff⟩
    have h₁ : ¬ H₁.IsChermakDelgado := (hiff H₁).mpr (Or.inl rfl)
    have h₂ : ¬ H₂.IsChermakDelgado := (hiff H₂).mpr (Or.inr rfl)
    refine ⟨⟨H₁, h₁⟩, ⟨H₂, h₂⟩, fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
    ext ⟨H, hH⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    exact (hiff H).mp hH

/-- If $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$, then there exist
two distinct subgroups $H_1 \neq H_2$ whose set is precisely the complement of
$\mathcal{CD}(G)$. -/
theorem exists_two_not_isChermakDelgado_of_sub_two {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2) :
    ∃ H₁ H₂ : Subgroup G, H₁ ≠ H₂ ∧
      ∀ H : Subgroup G, ¬ H.IsChermakDelgado ↔ H = H₁ ∨ H = H₂ :=
  natCard_eq_sub_two_iff_exists_two_not_isChermakDelgado.mp hCD

/-- If a finite group $G$ satisfies
$\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$, then
$\lvert \mathrm{Im}(m_G) \rvert \in \{2, 3\}$. -/
theorem natCard_range_chermakDelgadoMeasure_eq_two_or_three_of_sub_two
    {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2) :
    Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 2 ∨
      Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3 := by
  have hadd := natCard_eq_sub_iff_add.mp hCD
  have hpos : 0 < Nat.card (ChermakDelgado G) := Nat.card_pos
  have hnt : Nontrivial G := nontrivial_of_two_le_natCard_subgroup (by omega)
  have h2 : 2 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    Group.two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial
  have hle := natCard_range_chermakDelgadoMeasure_le_succ_not_isChermakDelgado (G := G)
  have hnot2 : Nat.card {H : Subgroup G // ¬ H.IsChermakDelgado} = 2 :=
    natCard_eq_sub_iff_natCard_not_isChermakDelgado.mp hCD
  omega

/-- If $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$ and
$\lvert \mathrm{Im}(m_G) \rvert = 3$, then the two non-Chermak–Delgado subgroups have distinct
measures; consequently, any two distinct subgroups $H \neq K$ of equal Chermak–Delgado measure
both belong to $\mathcal{CD}(G)$. -/
theorem isChermakDelgado_of_ne_of_chermakDelgadoMeasure_eq_of_range_eq_three
    {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    (hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3)
    {H K : Subgroup G} (hne : H ≠ K)
    (heq : H.chermakDelgadoMeasure = K.chermakDelgadoMeasure) :
    H.IsChermakDelgado ∧ K.IsChermakDelgado := by
  by_cases hH : H.IsChermakDelgado
  · refine ⟨hH, ?_⟩
    rw [Subgroup.isChermakDelgado_iff, ← heq]
    exact Subgroup.isChermakDelgado_iff.mp hH
  · by_cases hK : K.IsChermakDelgado
    · refine ⟨?_, hK⟩
      rw [Subgroup.isChermakDelgado_iff, heq]
      exact Subgroup.isChermakDelgado_iff.mp hK
    · exfalso
      obtain ⟨H₁, H₂, _, hiff⟩ := exists_two_not_isChermakDelgado_of_sub_two hCD
      have hH_eq : H = H₁ ∨ H = H₂ := (hiff H).mp hH
      have hK_eq : K = H₁ ∨ K = H₂ := (hiff K).mp hK
      have hm12 : H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
        rcases hH_eq with rfl | rfl <;> rcases hK_eq with rfl | rfl
        · exact absurd rfl hne
        · exact heq
        · exact heq.symm
        · exact absurd rfl hne
      obtain ⟨M, hM⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
      let f : Bool → Set.range (Subgroup.chermakDelgadoMeasure (G := G))
        | true => ⟨Group.maxChermakDelgadoMeasure G, M, hM⟩
        | false => ⟨H₁.chermakDelgadoMeasure, H₁, rfl⟩
      have hf : Function.Surjective f := by
        rintro ⟨m, L, rfl⟩
        by_cases hL : L.IsChermakDelgado
        · exact ⟨true, Subtype.ext (Subgroup.isChermakDelgado_iff.mp hL).symm⟩
        · rcases (hiff L).mp hL with rfl | rfl
          · exact ⟨false, rfl⟩
          · exact ⟨false, Subtype.ext hm12⟩
      have hle := Nat.card_le_card_of_surjective f hf
      have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      omega

/-! ### 3. Commutative, Cyclic, and Order-$3$-Lattice $p$-Group Helpers -/

/-- In a finite abelian group $G$, a subgroup $H \le G$ is Chermak–Delgado if and only if
$H = \top$. -/
theorem isChermakDelgado_iff_eq_top_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] {H : Subgroup G} :
    H.IsChermakDelgado ↔ H = ⊤ := by
  rw [Subgroup.isChermakDelgado_iff, (Group.maxChermakDelgadoMeasure_eq_sq_iff G).mpr inferInstance,
    Subgroup.chermakDelgadoMeasure_eq_sq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Every finite abelian group $G$ has $\lvert \mathcal{CD}(G) \rvert = 1$. -/
theorem natCard_eq_one_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] :
    Nat.card (ChermakDelgado G) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun H K ↦ ?_⟩, inferInstance⟩
  have hH : H.toSubgroup = ⊤ :=
    isChermakDelgado_iff_eq_top_of_isMulCommutative.mp H.isChermakDelgado
  have hK : K.toSubgroup = ⊤ :=
    isChermakDelgado_iff_eq_top_of_isMulCommutative.mp K.isChermakDelgado
  exact ChermakDelgado.ext (hH.trans hK.symm)

/-- For every prime $p$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$
satisfies $\lvert \mathcal{CD}(C_p) \rvert = \lvert \mathrm{Sub}(C_p) \rvert - 1$. -/
theorem natCard_eq_sub_one_of_multiplicative_zmod_prime {p : ℕ} [NeZero p] (hp : p.Prime) :
    Nat.card (ChermakDelgado (Multiplicative (ZMod p))) =
      Nat.card (Subgroup (Multiplicative (ZMod p))) - 1 := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [natCard_eq_one_of_isMulCommutative,
    Subgroup.natCard_subgroup_eq_two_of_prime_card (hcard.symm ▸ hp)]

/-- For every prime $p$, the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/p^2\mathbb{Z})$
satisfies $\lvert \mathcal{CD}(C_{p^2}) \rvert = \lvert \mathrm{Sub}(C_{p^2}) \rvert - 2$. -/
theorem natCard_eq_sub_two_of_multiplicative_zmod_prime_sq {p : ℕ} [NeZero p] (hp : p.Prime) :
    Nat.card (ChermakDelgado (Multiplicative (ZMod (p ^ 2)))) =
      Nat.card (Subgroup (Multiplicative (ZMod (p ^ 2)))) - 2 := by
  have hcyc : IsCyclic (Multiplicative (ZMod (p ^ 2))) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card (Multiplicative (ZMod (p ^ 2))) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [natCard_eq_one_of_isMulCommutative, TauCeti.card_subgroups_eq_card_divisors, hcard,
    Nat.divisors_prime_pow hp 2, Finset.card_map, Finset.card_range]

/-- A finite cyclic $p$-group ($p$ prime) with $r + 1$ subgroups is isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/p^r\mathbb{Z})$. -/
theorem nonempty_mulEquiv_multiplicative_zmod_prime_pow_of_isCyclic
    {G : Type*} [Group G] [Finite G] (hcyc : IsCyclic G) {p r : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hsub : Nat.card (Subgroup G) = r + 1) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ r))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic G := hcyc
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hdiv : Nat.card (Subgroup G) = k + 1 := by
    rw [TauCeti.card_subgroups_eq_card_divisors, hk, Nat.divisors_prime_pow hp k,
      Finset.card_map, Finset.card_range]
  have hkr : k = r := by omega
  have hcard : Nat.card G = p ^ r := hkr ▸ hk
  exact ⟨(hcard ▸ zmodCyclicMulEquiv hcyc).symm⟩

/-- A finite abelian $p$-group ($p$ prime) having exactly $3$ subgroups is cyclic and isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/p^2\mathbb{Z})$. -/
theorem nonempty_mulEquiv_multiplicative_zmod_prime_sq_of_card_subgroups_eq_three
    {G : Type*} [Group G] [Finite G] (hcomm : IsMulCommutative G) {p : ℕ}
    (hp : p.Prime) (hP : IsPGroup p G) (hsub : Nat.card (Subgroup G) = 3) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial G := nontrivial_of_two_le_natCard_subgroup (by omega)
  have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := bot_ne_top
  obtain ⟨H, hH_bot, hH_top⟩ : ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤ := by
    by_contra hno
    push Not at hno
    let f : Bool → Subgroup G
      | true => ⊤
      | false => ⊥
    have hf : Function.Surjective f := fun K ↦ by
      by_cases hK : K = ⊥
      · exact ⟨false, hK.symm⟩
      · exact ⟨true, (hno K hK).symm⟩
    have hle := Nat.card_le_card_of_surjective f hf
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    omega
  have hall : ∀ K : Subgroup G, K = ⊥ ∨ K = H ∨ K = ⊤ := by
    let g : Fin 3 → Subgroup G
      | 0 => ⊥
      | 1 => H
      | 2 => ⊤
    have hginj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [g, hH_bot.symm, hbot_ne_top.symm]
    have hfinSub : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    let instFin : Fintype (Subgroup G) := Fintype.ofFinite _
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hginj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hsub]⟩
    intro K
    obtain ⟨i, hi⟩ := hgbij.2 K
    fin_cases i <;> simp_all [g]
  have hH_card : Nat.card H = p := by
    have hHp : IsPGroup p H := hP.to_subgroup H
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hHp
    have hk_ne : k ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hk
      exact hH_bot (Subgroup.card_eq_one.mp hk)
    have hpdvd : p ∣ Nat.card H := by
      rw [hk]
      exact dvd_pow_self p hk_ne
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p hpdvd
    let K := Subgroup.zpowers (x : G)
    have hK_card : Nat.card K = p := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      rw [hbot, Subgroup.card_bot] at hK_card
      exact hp.ne_one hK_card.symm
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hG_card : Nat.card G = p := by rw [← Subgroup.card_top, ← htop, hK_card]
      have h2 := Subgroup.natCard_subgroup_eq_two_of_prime_card (hG_card ▸ hp)
      omega
    rcases hall K with h | hKH | h
    · exact absurd h hK_ne_bot
    · rw [← hKH, hK_card]
    · exact absurd h hK_ne_top
  have huniq : ∃! L : Subgroup G, Nat.card L = p := by
    refine ⟨H, hH_card, fun L hL ↦ ?_⟩
    have hL_bot : L ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Subgroup.card_bot] at hL
      exact hp.ne_one hL.symm
    have hL_top : L ≠ ⊤ := fun htop ↦ by
      have hG_card : Nat.card G = p := by rw [← Subgroup.card_top, ← htop, hL]
      have h2 := Subgroup.natCard_subgroup_eq_two_of_prime_card (hG_card ▸ hp)
      omega
    rcases hall L with h | rfl | h
    · exact absurd h hL_bot
    · rfl
    · exact absurd h hL_top
  have hcyc : IsCyclic G := by
    rcases (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mp huniq with
      hcyc | ⟨_, k, hk, ⟨e⟩⟩
    · exact hcyc
    · exfalso
      have hcommQ : IsMulCommutative (QuaternionGroup (2 ^ k)) :=
        ⟨⟨fun x y ↦ e.symm.injective (by simp [hcomm.is_comm.comm])⟩⟩
      have h2k : 2 ^ k = 1 := QuaternionGroup.commutative_iff.mp hcommQ
      have h2le : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
  exact nonempty_mulEquiv_multiplicative_zmod_prime_pow_of_isCyclic hcyc hp hP hsub

/-! ### 4. Unique Subgroup of Order $p$: Disproof of Unguarded Statement and Sharp Repair -/

/-- Disproof of the unguarded unique-order-$p$-subgroup characterization without nontriviality:
at $p = 2$, the trivial group $\mathrm{Multiplicative}(\mathbb{Z}/1\mathbb{Z})$ is a cyclic
$2$-group yet has no subgroup of order $2$. -/
theorem not_theoremA_unguarded :
    ¬ (∀ (p : ℕ), p.Prime → ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      ((∃! H : Subgroup P, Nat.card H = p) ↔
        IsCyclic P ∨ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2))))) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 (Multiplicative (ZMod 1)) := by
    refine IsPGroup.of_card (n := 0) ?_
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_zero]
  have hcyc : IsCyclic (Multiplicative (ZMod 1)) := isAddCyclic_additive_iff.mp inferInstance
  have huniq := (h 2 Nat.prime_two (Multiplicative (ZMod 1)) hP).mpr (Or.inl hcyc)
  exact IsPGroup.not_existsUnique_subgroup_card_eq_prime_multiplicative_zmod_one huniq

/-- **Repaired characterization of finite $p$-groups with a unique subgroup of order $p$**:
a nontrivial finite $p$-group $P$ ($p$ prime) has a unique subgroup of order $p$ if and only if
$P$ is cyclic or isomorphic to a generalized quaternion $2$-group $Q_{2^n}$ ($n \ge 3$). -/
theorem existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow
    {p : ℕ} (hp : p.Prime) {P : Type*} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    (∃! H : Subgroup P, Nat.card H = p) ↔
      IsCyclic P ∨ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (P ≃* QuaternionGroup (2 ^ (n - 2))) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP]
  constructor
  · rintro (hcyc | ⟨_, k, hk, ⟨e⟩⟩)
    · exact Or.inl hcyc
    · exact Or.inr ⟨k + 2, by omega, by rw [Nat.add_sub_cancel]; exact ⟨e⟩⟩
  · rintro (hcyc | ⟨n, hn, ⟨e⟩⟩)
    · exact Or.inl hcyc
    · obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hP
      have hcardP : Nat.card P = 2 ^ n := by
        rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow,
          show n - 2 + 2 = n by omega]
      have h2dvd : 2 ∣ p ^ r := by
        rw [← hr, hcardP]
        exact dvd_pow_self 2 (by omega)
      have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow h2dvd)).symm
      exact Or.inr ⟨hp2, n - 2, by omega, ⟨e⟩⟩

/-! ### 5. Sylow-Center Measure-Image Bound and `|Im(m_G)| ∈ {2, 3}` Consequences -/

private lemma natCard_center_of_sylow_top {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hP : IsPGroup p G) (P : Sylow p G) :
    Nat.card (Subgroup.center G) = Nat.card (Subgroup.center P) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hPtop : (P : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [P.card_eq_multiplicity, hk, hp.factorization_pow, Finsupp.single_eq_same])
  let e : P ≃* G := (MulEquiv.subgroupCongr hPtop).trans Subgroup.topEquiv
  have hmap : (Subgroup.center P).map e.toMonoidHom = Subgroup.center G :=
    Subgroup.map_center_eq e
  exact (Nat.card_congr ((e.subgroupMap (Subgroup.center P)).trans
    (MulEquiv.subgroupCongr hmap)).toEquiv).symm

private lemma nontrivial_of_two_le_natCard_range {G : Type*} [Group G]
    (h : 2 ≤ Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G)))) :
    Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  let f : Unit → Set.range (Subgroup.chermakDelgadoMeasure (G := G)) :=
    fun _ ↦ ⟨(⊤ : Subgroup G).chermakDelgadoMeasure, ⊤, rfl⟩
  have hf : Function.Surjective f := fun ⟨m, H, hm⟩ ↦ by
    have hH : H = ⊤ := Subsingleton.elim H ⊤
    exact ⟨(), Subtype.ext ((congrArg Subgroup.chermakDelgadoMeasure hH).symm.trans hm)⟩
  have hle := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_unique (α := Unit)] at hle
  omega

private lemma exists_sylow_center_data {G : Type*} [Group G] [Finite G]
    (hnt : Nontrivial G) :
    ∃ (P : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → Sylow p G) (n : ℕ → ℕ),
      (∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Nat.card G),
        Nat.card (Subgroup.center (P p hp hdvd)) = p ^ n p) ∧
      (∀ p ∈ (Nat.card G).primeFactors, 1 ≤ n p) ∧
      (Nat.card G).primeFactors.Nonempty := by
  classical
  have hG_gt_one : 1 < Nat.card G := Finite.one_lt_card
  have hpf_ne : (Nat.card G).primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Nat.primeFactors_eq_empty]
    omega
  let P : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → Sylow p G := fun p hp _ ↦ by
    have : Fact p.Prime := ⟨hp⟩
    exact Classical.arbitrary (Sylow p G)
  let n : ℕ → ℕ := fun p ↦
    if h : p.Prime ∧ p ∣ Nat.card G then
      (Nat.card (Subgroup.center (P p h.1 h.2))).factorization p
    else 0
  refine ⟨P, n, ?_, ?_, hpf_ne⟩
  · intro p hp hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp
      ((P p hp hdvd).isPGroup.to_subgroup (Subgroup.center (P p hp hdvd)))
    have hnp : n p = k := by
      dsimp only [n]
      split_ifs with hcond
      · rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
      · exact absurd ⟨hp, hdvd⟩ hcond
    rw [hnp, hk]
  · intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd := Nat.dvd_of_mem_primeFactors hp_mem
    have h1 := Sylow.one_le_factorization_natCard_center hp hdvd (P p hp hdvd)
    dsimp only [n]
    split_ifs with hcond
    · exact h1
    · exact absurd ⟨hp, hdvd⟩ hcond

/-- **Sylow-center lower bound on $\lvert \mathrm{Im}(m_G) \rvert$**: if for each prime
$p \mid \lvert G \rvert$ a Sylow $p$-subgroup $P_p$ satisfies $\lvert Z(P_p) \rvert = p^{n_p}$,
then $1 + \sum_{p \mid \lvert G \rvert} n_p \le \lvert \mathrm{Im}(m_G) \rvert$, and every
Sylow $p$-subgroup $Q$ of $G$ satisfies $\lvert Z(Q) \rvert = p^{n_p}$. -/
theorem natCard_range_chermakDelgadoMeasure_ge_sylow_center
    {G : Type*} [Group G] [Finite G]
    (P : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → Sylow p G)
    (n : ℕ → ℕ)
    (hn : ∀ (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Nat.card G),
      Nat.card (Subgroup.center (P p hp hdvd)) = p ^ n p) :
    1 + ∑ p ∈ (Nat.card G).primeFactors, n p ≤
      Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∀ Q : Sylow p G,
        Nat.card (Subgroup.center Q) = p ^ n p := by
  refine ⟨Group.one_add_sum_sylow_center_le_natCard_range_chermakDelgadoMeasure G P n hn, ?_⟩
  intro p hp hdvd Q
  have : Fact p.Prime := ⟨hp⟩
  rw [Sylow.natCard_center_eq_of_sylow Q (P p hp hdvd), hn p hp hdvd]

/-- If a finite group $G$ attains exactly $2$ distinct Chermak–Delgado measure values, then $G$ is
a $p$-group for some prime $p$, with $\lvert Z(G) \rvert = p$, $m^*(G) = \lvert G \rvert \cdot p$,
and $\bot \notin \mathcal{CD}(G)$. -/
theorem isPGroup_and_natCard_center_eq_of_range_chermakDelgadoMeasure_eq_two
    {G : Type*} [Group G] [Finite G]
    (hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 2) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧ Nat.card (Subgroup.center G) = p ∧
      Group.maxChermakDelgadoMeasure G = Nat.card G * p ∧
      ¬ (⊥ : Subgroup G).IsChermakDelgado := by
  classical
  have hnt : Nontrivial G := nontrivial_of_two_le_natCard_range (by omega)
  obtain ⟨P, n, hn, hn_ge, hpf_ne⟩ := exists_sylow_center_data (G := G) hnt
  have hbound := (natCard_range_chermakDelgadoMeasure_ge_sylow_center P n hn).1
  rw [hrange] at hbound
  have hsum_le : ∑ p ∈ (Nat.card G).primeFactors, n p ≤ 1 := by omega
  have hcard_le : (Nat.card G).primeFactors.card ≤ 1 := by
    calc (Nat.card G).primeFactors.card
        = ∑ _p ∈ (Nat.card G).primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ (Nat.card G).primeFactors, n p := Finset.sum_le_sum hn_ge
      _ ≤ 1 := hsum_le
  have hcard_one : (Nat.card G).primeFactors.card = 1 :=
    le_antisymm hcard_le (Finset.card_pos.mpr hpf_ne)
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_one
  have hp_mem : p ∈ (Nat.card G).primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
  have hG_pow : Nat.card G = p ^ (Nat.card G).factorization p := by
    have hprod := Nat.prod_factorization_pow_eq_self (n := Nat.card G) Nat.card_pos.ne'
    change ∏ q ∈ (Nat.card G).factorization.support,
      q ^ (Nat.card G).factorization q = Nat.card G at hprod
    rw [Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have hP : IsPGroup p G := IsPGroup.of_card hG_pow
  have hnp_one : n p = 1 := by
    have h1 := hn_ge p hp_mem
    rw [hp_eq, Finset.sum_singleton] at hsum_le
    omega
  have hZ : Nat.card (Subgroup.center G) = p := by
    rw [natCard_center_of_sylow_top hp hP (P p hp hdvd), hn p hp hdvd, hnp_one, pow_one]
  have hm_bot : (⊥ : Subgroup G).chermakDelgadoMeasure = Nat.card G :=
    Subgroup.chermakDelgadoMeasure_bot
  have hm_top : (⊤ : Subgroup G).chermakDelgadoMeasure = Nat.card G * p := by
    rw [Subgroup.chermakDelgadoMeasure_top, hZ]
  have hlt : Nat.card G < Nat.card G * p :=
    lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
  have hrange_mem : ∀ H : Subgroup G,
      H.chermakDelgadoMeasure = Nat.card G ∨ H.chermakDelgadoMeasure = Nat.card G * p := by
    let g : Bool → Set.range (Subgroup.chermakDelgadoMeasure (G := G))
      | false => ⟨Nat.card G, ⊥, hm_bot⟩
      | true => ⟨Nat.card G * p, ⊤, hm_top⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have hval := congrArg Subtype.val hab
      cases a <;> cases b
      · rfl
      · exact absurd hval hlt.ne
      · exact absurd hval hlt.ne'
      · rfl
    let instFin : Fintype (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
      Fintype.ofFinite _
    have hgbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hginj, by rw [Fintype.card_bool, ← Nat.card_eq_fintype_card, hrange]⟩
    intro H
    obtain ⟨b, hb⟩ := hgbij.2 ⟨H.chermakDelgadoMeasure, H, rfl⟩
    cases b <;> [left; right] <;> exact (congrArg Subtype.val hb).symm
  have htop_cd : (⊤ : Subgroup G).IsChermakDelgado := by
    refine Subgroup.isChermakDelgado_iff_forall_le.mpr fun H ↦ ?_
    rw [hm_top]
    rcases hrange_mem H with h | h
    · exact h ▸ hlt.le
    · exact h.le
  have hmax : Group.maxChermakDelgadoMeasure G = Nat.card G * p := by
    rw [← Subgroup.isChermakDelgado_iff.mp htop_cd, hm_top]
  have hbot_not_cd : ¬ (⊥ : Subgroup G).IsChermakDelgado := by
    rw [Subgroup.isChermakDelgado_iff, hm_bot, hmax]
    exact hlt.ne
  exact ⟨p, hp, hP, hZ, hmax, hbot_not_cd⟩

/-- If a finite group $G$ attains exactly $3$ distinct Chermak–Delgado measure values, then either
$G$ is a $p$-group with $\lvert Z(G) \rvert \in \{p, p^2\}$, or $\lvert G \rvert = p^n q^m$
($n, m \ge 1$) for distinct primes $p \neq q$ whose Sylow $p$- and $q$-subgroups have centers of
orders $p$ and $q$ respectively. -/
theorem range_chermakDelgadoMeasure_eq_three_cases {G : Type*} [Group G] [Finite G]
    (hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3) :
    (∃ p : ℕ, p.Prime ∧ IsPGroup p G ∧
      (Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2)) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Nat.card G = p ^ n * q ^ m) ∧
        (∀ P : Sylow p G, Nat.card (Subgroup.center P) = p) ∧
        (∀ Q : Sylow q G, Nat.card (Subgroup.center Q) = q)) := by
  classical
  have hnt : Nontrivial G := nontrivial_of_two_le_natCard_range (by omega)
  obtain ⟨P, n, hn, hn_ge, hpf_ne⟩ := exists_sylow_center_data (G := G) hnt
  have hbound := natCard_range_chermakDelgadoMeasure_ge_sylow_center P n hn
  have hle3 := hbound.1
  rw [hrange] at hle3
  have hsum_le : ∑ p ∈ (Nat.card G).primeFactors, n p ≤ 2 := by omega
  have hcard_le : (Nat.card G).primeFactors.card ≤ 2 := by
    calc (Nat.card G).primeFactors.card
        = ∑ _p ∈ (Nat.card G).primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ (Nat.card G).primeFactors, n p := Finset.sum_le_sum hn_ge
      _ ≤ 2 := hsum_le
  have hcard_pos : 1 ≤ (Nat.card G).primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hcases : (Nat.card G).primeFactors.card = 1 ∨
      (Nat.card G).primeFactors.card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · left
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ (Nat.card G).primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hG_pow : Nat.card G = p ^ (Nat.card G).factorization p := by
      have hprod := Nat.prod_factorization_pow_eq_self (n := Nat.card G) Nat.card_pos.ne'
      change ∏ q ∈ (Nat.card G).factorization.support,
        q ^ (Nat.card G).factorization q = Nat.card G at hprod
      rw [Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
      exact hprod.symm
    have hP : IsPGroup p G := IsPGroup.of_card hG_pow
    have hnp_ge : 1 ≤ n p := hn_ge p hp_mem
    have hnp_le : n p ≤ 2 := by
      rw [hp_eq, Finset.sum_singleton] at hsum_le
      exact hsum_le
    have hZ : Nat.card (Subgroup.center G) = p ^ n p := by
      rw [natCard_center_of_sylow_top hp hP (P p hp hdvd), hn p hp hdvd]
    have hnp_cases : n p = 1 ∨ n p = 2 := by omega
    refine ⟨p, hp, hP, ?_⟩
    rcases hnp_cases with h1 | h2
    · left; rw [hZ, h1, pow_one]
    · right; rw [hZ, h2]
  · right
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard2
    have hp_mem : p ∈ (Nat.card G).primeFactors := by rw [hpq_eq]; simp
    have hq_mem : q ∈ (Nat.card G).primeFactors := by rw [hpq_eq]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_dvd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hp_mem
    have hq_dvd : q ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hq_mem
    have ha : 1 ≤ (Nat.card G).factorization p :=
      hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd
    have hb : 1 ≤ (Nat.card G).factorization q :=
      hq.factorization_pos_of_dvd Nat.card_pos.ne' hq_dvd
    have hG_card : Nat.card G =
        p ^ (Nat.card G).factorization p * q ^ (Nat.card G).factorization q := by
      have hprod := Nat.prod_factorization_pow_eq_self (n := Nat.card G) Nat.card_pos.ne'
      change ∏ r ∈ (Nat.card G).factorization.support,
        r ^ (Nat.card G).factorization r = Nat.card G at hprod
      rw [Nat.support_factorization, hpq_eq, Finset.prod_pair hpq] at hprod
      exact hprod.symm
    have hnp_ge : 1 ≤ n p := hn_ge p hp_mem
    have hnq_ge : 1 ≤ n q := hn_ge q hq_mem
    rw [hpq_eq, Finset.sum_pair hpq] at hsum_le
    have hnp_eq : n p = 1 := by omega
    have hnq_eq : n q = 1 := by omega
    refine ⟨p, q, hp, hq, hpq, ⟨(Nat.card G).factorization p, (Nat.card G).factorization q,
      ha, hb, hG_card⟩, fun Q ↦ ?_, fun Q ↦ ?_⟩
    · rw [hbound.2 p hp hp_dvd Q, hnp_eq, pow_one]
    · rw [hbound.2 q hq hq_dvd Q, hnq_eq, pow_one]

end Papers.arxiv_2209_00705

end
