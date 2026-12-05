module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, "Thresholds for the monochromatic clique transversal game", arXiv:2207.03203v1,
   https://arxiv.org/abs/2207.03203, DOI: https://doi.org/10.1016/j.exmath.2022.11.001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import Papers.arxiv_2207_03203.TriangleFree

/-!
# MCT Thresholds for Disjoint Unions and Caterpillars

Formalization of Section 3 of Csilla Bujtás, Pakanun Dokyeesun, and
Sandi Klavžar, *Thresholds for the monochromatic clique transversal game* (`arXiv:2207.03203v1`).

For any two finite graphs `G₁` and `G₂`, Alice's Alice-start monochromatic clique-transversal
threshold on their disjoint union `G₁ ⊕g G₂` satisfies
$$\max\{a_1(G_1), a_1(G_2)\} \le a_1(G_1 \mathbin{\dot{\cup}} G_2) \le a_1(G_1) + a_1(G_2).$$
Using the exact four-regime threshold formula for uniform caterpillars $T_{m, \ell}$ (`m ≥ 1`,
`ℓ ≥ 1`), its inhomogeneous spine-dominated generalization (`∀ i, m ≤ p i`), and the exact
disjoint-union identity $a_1(T_{k, k + i} \mathbin{\dot{\cup}} T_{\ell, k + i}) = k + i$
(`1 ≤ ℓ ≤ k`, `i ≤ ℓ`), every integer $p$ between $k = \max\{a_1(G_1), a_1(G_2)\}$ and
$k + \ell = a_1(G_1) + a_1(G_2)$ is realized by a disjoint union of two caterpillars.

## Main declarations

- **Disjoint-union bounds**:
  `Papers.arxiv_2207_03203.max_mctAliceThreshold_le_sum`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_sum_le_add`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_sum_bounds`.
- **Caterpillar thresholds ( and generalized Case 1 remark)**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_of_le`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_of_le`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_of_div_two_le`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_add_one`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_add_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph`.
- **Sharpness and realizations**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_sum_eq`,
  `Papers.arxiv_2207_03203.exists_isCaterpillar_disjointUnion_realization`.
- **Concrete non-vacuity and separation witnesses**:
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_two_five`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_four_regimes`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillar_one_two_sum_self`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillar_three_two_sum_two_two`,
  `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillar_two_three_sum_self`,
  `Papers.arxiv_2207_03203.exists_isCaterpillar_realization_witnesses`.

## Source correspondence

- `main.tex` (Section 3, ):
  - :
    `Papers.arxiv_2207_03203.max_mctAliceThreshold_le_sum`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_sum_le_add`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_sum_bounds`.
  - : `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_of_le`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_of_div_two_le`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_add_one`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_eq_add_two`,
    `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph`.
  - Remark (line 313): `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_of_le`.
  - :
    `Papers.arxiv_2207_03203.mctAliceThreshold_caterpillarGraph_sum_eq`.
  - :
    `Papers.arxiv_2207_03203.exists_isCaterpillar_disjointUnion_realization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03203

open SimpleGraph

/-! ### 1. Disjoint-Union Threshold Bounds -/

section DisjointUnionBounds

private noncomputable def leftSet {V₁ V₂ : Type*} (S : Finset (V₁ ⊕ V₂)) : Finset V₁ :=
  S.preimage Sum.inl Sum.inl_injective.injOn

private noncomputable def rightSet {V₁ V₂ : Type*} (S : Finset (V₁ ⊕ V₂)) : Finset V₂ :=
  S.preimage Sum.inr Sum.inr_injective.injOn

@[simp]
private lemma mem_leftSet {V₁ V₂ : Type*} {S : Finset (V₁ ⊕ V₂)} {x : V₁} :
    x ∈ leftSet S ↔ Sum.inl x ∈ S :=
  Finset.mem_preimage

@[simp]
private lemma mem_rightSet {V₁ V₂ : Type*} {S : Finset (V₁ ⊕ V₂)} {y : V₂} :
    y ∈ rightSet S ↔ Sum.inr y ∈ S :=
  Finset.mem_preimage

@[simp]
private lemma leftSet_empty {V₁ V₂ : Type*} : leftSet (∅ : Finset (V₁ ⊕ V₂)) = ∅ := by
  ext; simp

@[simp]
private lemma rightSet_empty {V₁ V₂ : Type*} : rightSet (∅ : Finset (V₁ ⊕ V₂)) = ∅ := by
  ext; simp

private lemma leftSet_union {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S T : Finset (V₁ ⊕ V₂)) : leftSet (S ∪ T) = leftSet S ∪ leftSet T := by
  ext; simp

private lemma rightSet_union {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (S T : Finset (V₁ ⊕ V₂)) : rightSet (S ∪ T) = rightSet S ∪ rightSet T := by
  ext; simp

private lemma leftSet_sdiff_univ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (M B : Finset (V₁ ⊕ V₂)) :
    leftSet (Finset.univ \ (M ∪ B)) = Finset.univ \ (leftSet M ∪ leftSet B) := by
  ext; simp

private lemma rightSet_sdiff_univ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (M B : Finset (V₁ ⊕ V₂)) :
    rightSet (Finset.univ \ (M ∪ B)) = Finset.univ \ (rightSet M ∪ rightSet B) := by
  ext; simp

private lemma disjoint_leftSet {V₁ V₂ : Type*} {M B : Finset (V₁ ⊕ V₂)} (h : Disjoint M B) :
    Disjoint (leftSet M) (leftSet B) :=
  Finset.disjoint_left.mpr fun _ hxM hxB ↦
    Finset.disjoint_left.mp h (mem_leftSet.mp hxM) (mem_leftSet.mp hxB)

private lemma disjoint_rightSet {V₁ V₂ : Type*} {M B : Finset (V₁ ⊕ V₂)} (h : Disjoint M B) :
    Disjoint (rightSet M) (rightSet B) :=
  Finset.disjoint_left.mpr fun _ hxM hxB ↦
    Finset.disjoint_left.mp h (mem_rightSet.mp hxM) (mem_rightSet.mp hxB)

private lemma exists_superset_card_eq_of_subset {X : Type*} {A U : Finset X} {k : ℕ}
    (hAU : A ⊆ U) (hAk : A.card ≤ k) (hkU : k ≤ U.card) :
    ∃ Q : Finset X, A ⊆ Q ∧ Q ⊆ U ∧ Q.card = k := by
  classical
  have hAdd := Finset.card_sdiff_add_card_eq_card hAU
  obtain ⟨R, hRU, hRCard⟩ := Finset.exists_subset_card_eq (by omega : k - A.card ≤ (U \ A).card)
  have hDisj : Disjoint A R :=
    Finset.disjoint_left.mpr fun _ hxA hxR ↦ (Finset.mem_sdiff.mp (hRU hxR)).2 hxA
  refine ⟨A ∪ R, Finset.subset_union_left,
    Finset.union_subset hAU (hRU.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hDisj, hRCard]
  omega

private lemma exists_breaker_reply_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {ℱ : Set (Finset X)} {turn : Bool} {M B : Finset X}
    (hWin : Combinatorics.TurnBreakerWinsFrom 1 k ℱ turn M B) :
    ∃ A ⊆ Finset.univ \ (M ∪ B),
      A.card ≤ k ∧ Combinatorics.TurnBreakerWinsFrom 1 k ℱ true M (B ∪ A) := by
  cases turn
  · by_cases hEmpty : Finset.univ \ (M ∪ B) = ∅
    · refine ⟨∅, Finset.empty_subset _, Nat.zero_le k, ?_⟩
      rw [Finset.union_empty]
      exact Combinatorics.TurnBreakerWinsFrom.terminal hEmpty
        ((Combinatorics.turnBreakerWinsFrom_terminal_iff hEmpty).mp hWin)
    · have hNe : (Finset.univ \ (M ∪ B)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨A, hSub, hCard, hNext⟩ :=
        (Combinatorics.turnBreakerWinsFrom_false_iff one_pos hk hNe).mp hWin
      exact ⟨A, hSub, hCard ▸ Nat.min_le_left _ _, hNext⟩
  · refine ⟨∅, Finset.empty_subset _, Nat.zero_le k, ?_⟩
    rwa [Finset.union_empty]

private lemma not_subset_of_breakerWinsFrom {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {ℱ : Set (Finset X)} {turn : Bool} {M B S : Finset X}
    (hWin : Combinatorics.TurnBreakerWinsFrom 1 k ℱ turn M B) (hS : S ∈ ℱ) : ¬ S ⊆ M := fun hSM ↦
  (Combinatorics.turnBreakerWinsFrom_iff_not_makerWinsFrom one_pos hk ℱ turn M B).mp hWin
    (Combinatorics.TurnMakerWinsFrom.of_mem one_pos hk hS hSM)

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Lower bound for disjoint unions: for any two finite graphs `G₁` and `G₂`,
$\max\{a_1(G_1), a_1(G_2)\} \le a_1(G_1 \mathbin{\dot{\cup}} G_2)$. -/
theorem max_mctAliceThreshold_le_sum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) ≤
      mctAliceThreshold (G₁ ⊕g G₂) 1 := by
  classical
  set a := mctAliceThreshold (G₁ ⊕g G₂) 1
  have ha : 1 ≤ a := one_le_mctAliceThreshold le_rfl (G₁ ⊕g G₂)
  have hWin : Combinatorics.TurnBreakerWins 1 a
      ((G₁ ⊕g G₂).cliqueHyperedgesFinset : Set (Finset (V₁ ⊕ V₂))) false := by
    rw [← Bool.not_true, ← mctAliceWins_iff_breakerWins]
    exact (mctAliceWins_iff_le_mctAliceThreshold ha le_rfl (G₁ ⊕g G₂)).mpr le_rfl
  have hL : mctAliceThreshold G₁ 1 ≤ a := by
    refine (mctAliceWins_iff_le_mctAliceThreshold ha le_rfl G₁).mp ?_
    rw [mctAliceWins_iff_breakerWins, Bool.not_true]
    refine hWin.anti_embedding one_pos ha Function.Embedding.inl fun S hS ↦ ?_
    rw [Finset.mem_coe, cliqueHyperedgesFinset_sum]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hS))
  have hR : mctAliceThreshold G₂ 1 ≤ a := by
    refine (mctAliceWins_iff_le_mctAliceThreshold ha le_rfl G₂).mp ?_
    rw [mctAliceWins_iff_breakerWins, Bool.not_true]
    refine hWin.anti_embedding one_pos ha Function.Embedding.inr fun S hS ↦ ?_
    rw [Finset.mem_coe, cliqueHyperedgesFinset_sum]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hS))
  exact max_le hL hR

/-- Subadditivity for disjoint unions: for any two finite graphs `G₁` and `G₂`,
$a_1(G_1 \mathbin{\dot{\cup}} G_2) \le a_1(G_1) + a_1(G_2)$. -/
theorem mctAliceThreshold_sum_le_add (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    mctAliceThreshold (G₁ ⊕g G₂) 1 ≤ mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 := by
  classical
  set k₁ := mctAliceThreshold G₁ 1
  set k₂ := mctAliceThreshold G₂ 1
  have hk₁ : 1 ≤ k₁ := one_le_mctAliceThreshold le_rfl G₁
  have hk₂ : 1 ≤ k₂ := one_le_mctAliceThreshold le_rfl G₂
  have hk₁_pos : 0 < k₁ := hk₁
  have hk₂_pos : 0 < k₂ := hk₂
  let ℱ₁ : Set (Finset V₁) := (G₁.cliqueHyperedgesFinset : Set (Finset V₁))
  let ℱ₂ : Set (Finset V₂) := (G₂.cliqueHyperedgesFinset : Set (Finset V₂))
  have hW₁ : Combinatorics.TurnBreakerWinsFrom 1 k₁ ℱ₁ false ∅ ∅ := by
    rw [← Combinatorics.turnBreakerWins_def, ← Bool.not_true, ← mctAliceWins_iff_breakerWins]
    exact (mctAliceWins_iff_le_mctAliceThreshold hk₁ le_rfl G₁).mpr le_rfl
  have hW₂ : Combinatorics.TurnBreakerWinsFrom 1 k₂ ℱ₂ false ∅ ∅ := by
    rw [← Combinatorics.turnBreakerWins_def, ← Bool.not_true, ← mctAliceWins_iff_breakerWins]
    exact (mctAliceWins_iff_le_mctAliceThreshold hk₂ le_rfl G₂).mpr le_rfl
  let Inv : Bool → Finset (V₁ ⊕ V₂) → Finset (V₁ ⊕ V₂) → Prop
    | true, M, B =>
      Combinatorics.TurnBreakerWinsFrom 1 k₁ ℱ₁ true (leftSet M) (leftSet B) ∧
        Combinatorics.TurnBreakerWinsFrom 1 k₂ ℱ₂ true (rightSet M) (rightSet B)
    | false, M, B =>
      (∃ t₁ : Bool, Combinatorics.TurnBreakerWinsFrom 1 k₁ ℱ₁ t₁ (leftSet M) (leftSet B)) ∧
        (∃ t₂ : Bool, Combinatorics.TurnBreakerWinsFrom 1 k₂ ℱ₂ t₂ (rightSet M) (rightSet B))
  refine (mctAliceWins_iff_le_mctAliceThreshold (by omega) le_rfl (G₁ ⊕g G₂)).mp ?_
  rw [mctAliceWins_iff_breakerWins, Bool.not_true]
  refine Combinatorics.turnBreakerWins_of_invariant one_pos (by omega) Inv
    ⟨⟨false, by simpa using hW₁⟩, ⟨false, by simpa using hW₂⟩⟩ ?_ ?_ ?_
  · intro turn M B hInv _ S hS hSM
    have hBoth : (∃ t₁, Combinatorics.TurnBreakerWinsFrom 1 k₁ ℱ₁ t₁ (leftSet M) (leftSet B)) ∧
        (∃ t₂, Combinatorics.TurnBreakerWinsFrom 1 k₂ ℱ₂ t₂ (rightSet M) (rightSet B)) := by
      cases turn
      · exact hInv
      · exact ⟨⟨true, hInv.1⟩, ⟨true, hInv.2⟩⟩
    obtain ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ := hBoth
    have hS' : S ∈ (G₁ ⊕g G₂).cliqueHyperedgesFinset := Finset.mem_coe.mp hS
    rw [cliqueHyperedgesFinset_sum, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hS'
    rcases hS' with ⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩
    · refine not_subset_of_breakerWinsFrom hk₁_pos h₁ (Finset.mem_coe.mpr hc) fun x hxc ↦ ?_
      exact mem_leftSet.mpr (hSM (Finset.mem_map.mpr ⟨x, hxc, rfl⟩))
    · refine not_subset_of_breakerWinsFrom hk₂_pos h₂ (Finset.mem_coe.mpr hd) fun y hyd ↦ ?_
      exact mem_rightSet.mpr (hSM (Finset.mem_map.mpr ⟨y, hyd, rfl⟩))
  · intro M B ⟨h₁, h₂⟩ _ hNe Q hQSub hQCard
    have hCard1 : Q.card = 1 := hQCard.trans (Nat.min_eq_left hNe.card_pos)
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hCard1
    have hz : z ∈ Finset.univ \ (M ∪ B) := Finset.singleton_subset_iff.mp hQSub
    rcases z with v | w
    · have hvU₁ : v ∈ Finset.univ \ (leftSet M ∪ leftSet B) := by
        rwa [← leftSet_sdiff_univ, mem_leftSet]
      have hNe₁ : (Finset.univ \ (leftSet M ∪ leftSet B)).Nonempty := ⟨v, hvU₁⟩
      have hNext₁ := (Combinatorics.turnBreakerWinsFrom_true_iff one_pos hk₁_pos hNe₁).mp h₁ {v}
        (Finset.singleton_subset_iff.mpr hvU₁)
        (by rw [Finset.card_singleton]; have := hNe₁.card_pos; omega)
      have hLeftEq : leftSet (M ∪ {.inl v}) = leftSet M ∪ {v} := by ext; simp
      have hRightEq : rightSet (M ∪ {.inl v}) = rightSet M := by ext; simp
      exact ⟨⟨false, hLeftEq ▸ hNext₁⟩, ⟨true, hRightEq ▸ h₂⟩⟩
    · have hwU₂ : w ∈ Finset.univ \ (rightSet M ∪ rightSet B) := by
        rwa [← rightSet_sdiff_univ, mem_rightSet]
      have hNe₂ : (Finset.univ \ (rightSet M ∪ rightSet B)).Nonempty := ⟨w, hwU₂⟩
      have hNext₂ := (Combinatorics.turnBreakerWinsFrom_true_iff one_pos hk₂_pos hNe₂).mp h₂ {w}
        (Finset.singleton_subset_iff.mpr hwU₂)
        (by rw [Finset.card_singleton]; have := hNe₂.card_pos; omega)
      have hLeftEq : leftSet (M ∪ {.inr w}) = leftSet M := by ext; simp
      have hRightEq : rightSet (M ∪ {.inr w}) = rightSet M ∪ {w} := by ext; simp
      exact ⟨⟨true, hLeftEq ▸ h₁⟩, ⟨false, hRightEq ▸ hNext₂⟩⟩
  · intro M B ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩ hDisj _
    obtain ⟨A₁, hA₁Sub, hA₁Card, hNext₁⟩ := exists_breaker_reply_le hk₁_pos h₁
    obtain ⟨A₂, hA₂Sub, hA₂Card, hNext₂⟩ := exists_breaker_reply_le hk₂_pos h₂
    let U := Finset.univ \ (M ∪ B)
    let A : Finset (V₁ ⊕ V₂) := A₁.disjSum A₂
    have hAU : A ⊆ U := by
      intro z hz
      rcases z with x | y
      · have hx : x ∈ Finset.univ \ (leftSet M ∪ leftSet B) :=
          hA₁Sub (Finset.inl_mem_disjSum.mp hz)
        rwa [← leftSet_sdiff_univ, mem_leftSet] at hx
      · have hy : y ∈ Finset.univ \ (rightSet M ∪ rightSet B) :=
          hA₂Sub (Finset.inr_mem_disjSum.mp hz)
        rwa [← rightSet_sdiff_univ, mem_rightSet] at hy
    have hACard : A.card ≤ min (k₁ + k₂) U.card := by
      refine le_min ?_ (Finset.card_le_card hAU)
      rw [Finset.card_disjSum]
      exact add_le_add hA₁Card hA₂Card
    obtain ⟨Q, hAQ, hQU, hQCard⟩ :=
      exists_superset_card_eq_of_subset hAU hACard (Nat.min_le_right (k₁ + k₂) U.card)
    refine ⟨Q, hQU, hQCard, ?_, ?_⟩
    · rw [leftSet_union]
      have hA₁Q : A₁ ⊆ leftSet Q := fun x hx ↦ mem_leftSet.mpr (hAQ (Finset.inl_mem_disjSum.mpr hx))
      have hQ₁U : leftSet Q ⊆ Finset.univ \ (leftSet M ∪ leftSet B) := by
        rw [← leftSet_sdiff_univ]
        exact fun x hx ↦ mem_leftSet.mpr (hQU (mem_leftSet.mp hx))
      have hDisjA₁ : Disjoint (leftSet M) (leftSet B ∪ A₁) :=
        Finset.disjoint_union_right.mpr ⟨disjoint_leftSet hDisj,
          Finset.disjoint_right.mpr fun _ hxA hxM ↦
            (Finset.mem_sdiff.mp (hA₁Sub hxA)).2 (Finset.mem_union_left _ hxM)⟩
      have hDisjQ₁ : Disjoint (leftSet M) (leftSet B ∪ leftSet Q) :=
        Finset.disjoint_union_right.mpr ⟨disjoint_leftSet hDisj,
          Finset.disjoint_right.mpr fun _ hxQ hxM ↦
            (Finset.mem_sdiff.mp (hQ₁U hxQ)).2 (Finset.mem_union_left _ hxM)⟩
      exact hNext₁.mono one_pos hk₁_pos le_rfl le_rfl hDisjA₁ hDisjQ₁ Finset.Subset.rfl
        (Finset.union_subset_union_right hA₁Q) Set.Subset.rfl
    · rw [rightSet_union]
      have hA₂Q : A₂ ⊆ rightSet Q :=
        fun y hy ↦ mem_rightSet.mpr (hAQ (Finset.inr_mem_disjSum.mpr hy))
      have hQ₂U : rightSet Q ⊆ Finset.univ \ (rightSet M ∪ rightSet B) := by
        rw [← rightSet_sdiff_univ]
        exact fun y hy ↦ mem_rightSet.mpr (hQU (mem_rightSet.mp hy))
      have hDisjA₂ : Disjoint (rightSet M) (rightSet B ∪ A₂) :=
        Finset.disjoint_union_right.mpr ⟨disjoint_rightSet hDisj,
          Finset.disjoint_right.mpr fun _ hyA hyM ↦
            (Finset.mem_sdiff.mp (hA₂Sub hyA)).2 (Finset.mem_union_left _ hyM)⟩
      have hDisjQ₂ : Disjoint (rightSet M) (rightSet B ∪ rightSet Q) :=
        Finset.disjoint_union_right.mpr ⟨disjoint_rightSet hDisj,
          Finset.disjoint_right.mpr fun _ hyQ hyM ↦
            (Finset.mem_sdiff.mp (hQ₂U hyQ)).2 (Finset.mem_union_left _ hyM)⟩
      exact hNext₂.mono one_pos hk₂_pos le_rfl le_rfl hDisjA₂ hDisjQ₂ Finset.Subset.rfl
        (Finset.union_subset_union_right hA₂Q) Set.Subset.rfl

/-- Sharp two-sided bounds on the Alice-start MCT threshold of a disjoint union of two finite
graphs:
$$\max\{a_1(G_1), a_1(G_2)\} \le a_1(G_1 \mathbin{\dot{\cup}} G_2) \le a_1(G_1) + a_1(G_2).$$ -/
theorem mctAliceThreshold_sum_bounds (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) ≤ mctAliceThreshold (G₁ ⊕g G₂) 1 ∧
      mctAliceThreshold (G₁ ⊕g G₂) 1 ≤ mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 :=
  ⟨max_mctAliceThreshold_le_sum G₁ G₂, mctAliceThreshold_sum_le_add G₁ G₂⟩

end DisjointUnionBounds

/-! ### 2. MCT Thresholds for Caterpillars -/

section CaterpillarThresholds

private lemma maxDegree_induce_compl_le_of_forall {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {k : ℕ}
    (h : ∀ v : V, v ∉ X → (G.neighborFinset v \ X).card ≤ k) :
    (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree ≤ k := by
  rw [← G.isKIndepSet_iff_induce_compl, isKIndepSet_iff]
  intro v hv
  have hvX : v ∉ X := Finset.mem_compl.mp (Finset.mem_coe.mp hv)
  have hEq : G.neighborSet v ∩ ((Xᶜ : Finset V) : Set V) =
      ((G.neighborFinset v \ X : Finset V) : Set V) := by
    ext w
    simp
  rw [hEq, Set.ncard_coe_finset]
  exact ⟨Set.toFinite _, h v hvX⟩

private lemma card_le_maxDegree_induce_compl_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X S : Finset V} {v : V} (hv : v ∉ X)
    (hS : ∀ w ∈ S, G.Adj v w ∧ w ∉ X) :
    S.card ≤ (G.induce ((Xᶜ : Finset V) : Set V)).maxDegree := by
  have hInd : G.IsKIndepSet ((G.induce ((Xᶜ : Finset V) : Set V)).maxDegree)
      ((Xᶜ : Finset V) : Set V) :=
    G.isKIndepSet_iff_induce_compl.mpr le_rfl
  have hv' : v ∈ ((Xᶜ : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hv)
  have hSub : (S : Set V) ⊆ G.neighborSet v ∩ ((Xᶜ : Finset V) : Set V) := fun w hw ↦ by
    obtain ⟨hadj, hwX⟩ := hS w (Finset.mem_coe.mp hw)
    exact ⟨hadj, Finset.mem_coe.mpr (Finset.mem_compl.mpr hwX)⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hSub (hInd.finite_neighborSet_inter hv')).trans
    (hInd.ncard_neighborSet_inter_le hv')

private lemma cliqueFree_three_caterpillarGraph {r : ℕ} (p : Fin r → ℕ) :
    (caterpillarGraph p).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h12 : (caterpillarGraph p).Adj u v := ht.isClique (by simp) (by simp) huv
  have h13 : (caterpillarGraph p).Adj u w := ht.isClique (by simp) (by simp) huw
  have h23 : (caterpillarGraph p).Adj v w := ht.isClique (by simp) (by simp) hvw
  rcases u with i₁ | x₁ <;> rcases v with i₂ | x₂ <;> rcases w with i₃ | x₃
  · simp only [caterpillarGraph_adj_inl_inl, pathGraph_adj] at h12 h13 h23
    have hne12 : i₁.val ≠ i₂.val := fun h ↦ huv (congrArg Sum.inl (Fin.ext h))
    have hne13 : i₁.val ≠ i₃.val := fun h ↦ huw (congrArg Sum.inl (Fin.ext h))
    have hne23 : i₂.val ≠ i₃.val := fun h ↦ hvw (congrArg Sum.inl (Fin.ext h))
    omega
  · exact huv (congrArg Sum.inl (h13.trans h23.symm))
  · exact huw (congrArg Sum.inl (h12.trans h23))
  · exact False.elim h23
  · exact hvw (congrArg Sum.inl (h12.symm.trans h13))
  · exact False.elim h13
  · exact False.elim h12
  · exact False.elim h12

private lemma not_isIsolated_caterpillarGraph {r : ℕ} {p : Fin r → ℕ}
    (hp : ∀ i : Fin r, 1 ≤ p i) :
    ∀ v : Fin r ⊕ (Σ i : Fin r, Fin (p i)), ¬ (caterpillarGraph p).IsIsolated v
  | .inl i, h => h (.inr ⟨i, ⟨0, hp i⟩⟩) rfl
  | .inr ⟨i, _⟩, h => h (.inl i) rfl

private def leafFinsetAt {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    Finset (Fin r ⊕ (Σ j : Fin r, Fin (p j))) :=
  Finset.univ.map ⟨fun k : Fin (p i) ↦ .inr ⟨i, k⟩,
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2⟩

@[simp]
private lemma card_leafFinsetAt {r : ℕ} (p : Fin r → ℕ) (i : Fin r) :
    (leafFinsetAt p i).card = p i := by
  simp [leafFinsetAt]

private lemma mem_leafFinsetAt_iff {r : ℕ} {p : Fin r → ℕ} {i : Fin r}
    {z : Fin r ⊕ (Σ j : Fin r, Fin (p j))} :
    z ∈ leafFinsetAt p i ↔ ∃ k : Fin (p i), z = .inr ⟨i, k⟩ := by
  simp only [leafFinsetAt, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private lemma maxDegree_caterpillarGraph_le {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    (caterpillarGraph (fun _ : Fin m ↦ ℓ)).maxDegree ≤ ℓ + 2 := by
  refine maxDegree_le_of_forall_degree_le _ (ℓ + 2) fun v ↦ ?_
  rcases v with i | ⟨i, k⟩
  · by_cases hm1 : m = 1
    · rw [degree_caterpillarGraph_inl_of_eq_one _ hm1 i]; omega
    · have hm2 : 2 ≤ m := by omega
      by_cases hend : i.val = 0 ∨ i.val + 1 = m
      · rw [degree_caterpillarGraph_inl_of_endpoint _ hm2 hend]; omega
      · rw [degree_caterpillarGraph_inl_of_interior _ (by omega) (by have := i.isLt; omega)]
  · rw [degree_caterpillarGraph_inr]; omega

private def evenSpineFinset (r : ℕ) (p : Fin r → ℕ) :
    Finset (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
  (Finset.univ : Finset (Fin (r / 2))).map
    ⟨fun j ↦ .inl ⟨2 * j.val + 1, by omega⟩, fun a b h ↦ by
      injection h with h'
      exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)⟩

@[simp]
private lemma card_evenSpineFinset (r : ℕ) (p : Fin r → ℕ) :
    (evenSpineFinset r p).card = r / 2 := by
  simp [evenSpineFinset]

private lemma inl_mem_evenSpineFinset_iff {r : ℕ} {p : Fin r → ℕ} {i : Fin r} :
    Sum.inl i ∈ evenSpineFinset r p ↔ i.val % 2 = 1 := by
  simp only [evenSpineFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have hval : 2 * j.val + 1 = i.val := congrArg Fin.val (Sum.inl.inj hj)
    omega
  · intro hmod
    have hi := i.isLt
    refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
    change Sum.inl ⟨2 * (i.val / 2) + 1, _⟩ = Sum.inl i
    exact congrArg Sum.inl (Fin.ext (by dsimp; omega))

private lemma neighborFinset_sdiff_evenSpineFinset_card_le {r d : ℕ} (hd : 1 ≤ d)
    {p : Fin r → ℕ} (hp : ∀ i : Fin r, p i ≤ d)
    {v : Fin r ⊕ (Σ i : Fin r, Fin (p i))} (hv : v ∉ evenSpineFinset r p) :
    ((caterpillarGraph p).neighborFinset v \ evenSpineFinset r p).card ≤ d := by
  rcases v with i | ⟨i, k⟩
  · have hmod : i.val % 2 = 0 := by
      have hnot := mt inl_mem_evenSpineFinset_iff.mpr hv
      omega
    have hSub : (caterpillarGraph p).neighborFinset (.inl i) \ evenSpineFinset r p ⊆
        leafFinsetAt p i := by
      intro z hz
      obtain ⟨hadj, hzNot⟩ := Finset.mem_sdiff.mp hz
      rw [mem_neighborFinset] at hadj
      rcases z with j | ⟨j, k⟩
      · rw [caterpillarGraph_adj_inl_inl, pathGraph_adj] at hadj
        exact absurd (inl_mem_evenSpineFinset_iff.mpr (by omega)) hzNot
      · obtain rfl : i = j := hadj
        exact mem_leafFinsetAt_iff.mpr ⟨k, rfl⟩
    exact (Finset.card_le_card hSub).trans ((card_leafFinsetAt p i).le.trans (hp i))
  · exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((card_neighborFinset_eq_degree _ _).trans (degree_caterpillarGraph_inr p i k) |>.le.trans hd)

private lemma exists_forall_ne_of_card_lt {α β : Type*} [Fintype β] (X : Finset α) (f : α → β)
    (h : X.card < Fintype.card β) : ∃ b : β, ∀ x ∈ X, f x ≠ b := by
  classical
  have hImgLt : (X.image f).card < (Finset.univ : Finset β).card := by
    rw [Finset.card_univ]; exact Finset.card_image_le.trans_lt h
  have hNe : (Finset.univ \ X.image f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega
  obtain ⟨b, hb⟩ := hNe
  exact ⟨b, fun x hx hEq ↦ (Finset.mem_sdiff.mp hb).2 (hEq ▸ Finset.mem_image_of_mem f hx)⟩

private lemma min_le_mctAliceThreshold_caterpillarGraph {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {p : Fin m → ℕ} (hp : ∀ i : Fin m, d ≤ p i) :
    min m d ≤ mctAliceThreshold (caterpillarGraph p) 1 := by
  have : Nonempty (Fin m ⊕ (Σ i : Fin m, Fin (p i))) := ⟨.inl ⟨0, hm⟩⟩
  have htf := cliqueFree_three_caterpillarGraph p
  have hiso := not_isIsolated_caterpillarGraph (fun i ↦ hd.trans (hp i))
  obtain ⟨X, hX⟩ := exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold htf hiso
  rw [← hX]
  by_cases hCard : min m d ≤ X.card
  · exact hCard.trans (le_max_right _ _)
  · have hlt : X.card < Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      exact lt_of_lt_of_le (Nat.lt_of_not_le hCard) (min_le_left m d)
    obtain ⟨i₀, hi₀Not⟩ := exists_forall_ne_of_card_lt X (Sum.elim id Sigma.fst) hlt
    have hinlNot : Sum.inl i₀ ∉ X := fun h ↦ hi₀Not _ h rfl
    have hDeg : p i₀ ≤
        ((caterpillarGraph p).induce ((Xᶜ : Finset _) : Set _)).maxDegree := by
      rw [← card_leafFinsetAt p i₀]
      refine card_le_maxDegree_induce_compl_of_subset hinlNot fun w hw ↦ ?_
      obtain ⟨k, rfl⟩ := mem_leafFinsetAt_iff.mp hw
      exact ⟨rfl, fun hwX ↦ hi₀Not _ hwX rfl⟩
    exact (min_le_right m d).trans ((hp i₀).trans (hDeg.trans (le_max_left _ _)))

/-- If `1 ≤ m` and every spine vertex of `caterpillarGraph p` (`p : Fin m → ℕ`) has at least `m`
attached leaves (`∀ i, m ≤ p i`), then $a_1(\mathrm{Cat}(p)) = m$. -/
theorem mctAliceThreshold_caterpillarGraph_of_le {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℕ}
    (hp : ∀ i : Fin m, m ≤ p i) :
    mctAliceThreshold (caterpillarGraph p) 1 = m := by
  have : Nonempty (Fin m ⊕ (Σ i : Fin m, Fin (p i))) := ⟨.inl ⟨0, hm⟩⟩
  have htf := cliqueFree_three_caterpillarGraph p
  have hiso := not_isIsolated_caterpillarGraph (fun i ↦ hm.trans (hp i))
  refine le_antisymm ?_ ?_
  · let X : Finset (Fin m ⊕ (Σ i : Fin m, Fin (p i))) :=
      Finset.univ.map Function.Embedding.inl
    have hXCard : X.card = m := by simp [X]
    have hDeg : ((caterpillarGraph p).induce ((Xᶜ : Finset _) : Set _)).maxDegree ≤ m := by
      refine maxDegree_induce_compl_le_of_forall fun v hv ↦ ?_
      rcases v with i | ⟨i, k⟩
      · exact absurd (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) hv
      · have hEmp : (caterpillarGraph p).neighborFinset (.inr ⟨i, k⟩) \ X = ∅ := by
          ext z
          simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and,
            Classical.not_not]
          intro hadj
          rcases z with j | y
          · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
          · exact False.elim hadj
        rw [hEmp, Finset.card_empty]
        exact Nat.zero_le m
    exact (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso X).trans
      (max_le hDeg hXCard.le)
  · simpa using min_le_mctAliceThreshold_caterpillarGraph hm hm hp

/-- Spine-dominated regime of the uniform caterpillar threshold (`m ≤ ℓ`): for `1 ≤ m` and
`m ≤ ℓ`, $a_1(T_{m, \ell}) = m$. -/
theorem mctAliceThreshold_caterpillarGraph_eq_of_le {m ℓ : ℕ} (hm : 1 ≤ m) (hml : m ≤ ℓ) :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin m ↦ ℓ)) 1 = m :=
  mctAliceThreshold_caterpillarGraph_of_le hm fun _ ↦ hml

/-- Half-spine regime of the uniform caterpillar threshold (`⌊m / 2⌋ ≤ ℓ < m`): for `1 ≤ m`,
`1 ≤ ℓ`, `m / 2 ≤ ℓ`, and `ℓ < m`, $a_1(T_{m, \ell}) = \ell$. -/
theorem mctAliceThreshold_caterpillarGraph_eq_of_div_two_le {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (h1 : m / 2 ≤ ℓ) (h2 : ℓ < m) :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin m ↦ ℓ)) 1 = ℓ := by
  have : Nonempty (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) := ⟨.inl ⟨0, hm⟩⟩
  have htf := cliqueFree_three_caterpillarGraph (fun _ : Fin m ↦ ℓ)
  have hiso := not_isIsolated_caterpillarGraph (p := fun _ : Fin m ↦ ℓ) fun _ ↦ hℓ
  refine le_antisymm ?_ ?_
  · let Y := evenSpineFinset m (fun _ : Fin m ↦ ℓ)
    have hDeg : ((caterpillarGraph (fun _ : Fin m ↦ ℓ)).induce
        ((Yᶜ : Finset _) : Set _)).maxDegree ≤ ℓ :=
      maxDegree_induce_compl_le_of_forall fun _ hv ↦
        neighborFinset_sdiff_evenSpineFinset_card_le hℓ (fun _ ↦ le_rfl) hv
    have hCard : Y.card ≤ ℓ := (card_evenSpineFinset m _).le.trans h1
    exact (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso Y).trans (max_le hDeg hCard)
  · have hMin := min_le_mctAliceThreshold_caterpillarGraph hm hℓ (p := fun _ : Fin m ↦ ℓ)
      fun _ ↦ le_rfl
    rwa [min_eq_right h2.le] at hMin

/-- Third-spine regime of the uniform caterpillar threshold (`⌊m / 3⌋ - 1 ≤ ℓ ≤ ⌊m / 2⌋ - 1`): for
`1 ≤ m`, `1 ≤ ℓ`, `m / 3 - 1 ≤ ℓ`, and `ℓ ≤ m / 2 - 1`, $a_1(T_{m, \ell}) = \ell + 1$. -/
theorem mctAliceThreshold_caterpillarGraph_eq_add_one {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (h1 : m / 3 - 1 ≤ ℓ) (h2 : ℓ ≤ m / 2 - 1) :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin m ↦ ℓ)) 1 = ℓ + 1 := by
  have : Nonempty (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) := ⟨.inl ⟨0, hm⟩⟩
  let G := caterpillarGraph (fun _ : Fin m ↦ ℓ)
  have htf := cliqueFree_three_caterpillarGraph (fun _ : Fin m ↦ ℓ)
  have hiso := not_isIsolated_caterpillarGraph (p := fun _ : Fin m ↦ ℓ) fun _ ↦ hℓ
  refine le_antisymm ?_ ?_
  · let Z : Finset (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) :=
      (Finset.univ : Finset (Fin (m / 3))).map
        ⟨fun j ↦ .inl ⟨3 * j.val + 2, by omega⟩, fun a b h ↦ by
          injection h with h'
          exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)⟩
    have hZMem : ∀ i : Fin m, Sum.inl i ∈ Z ↔ i.val % 3 = 2 := fun i ↦ by
      simp only [Z, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        have hval : 3 * j.val + 2 = i.val := congrArg Fin.val (Sum.inl.inj hj)
        omega
      · intro hmod
        have hi := i.isLt
        refine ⟨⟨i.val / 3, by omega⟩, ?_⟩
        change Sum.inl ⟨3 * (i.val / 3) + 2, _⟩ = Sum.inl i
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    have hZCard : Z.card ≤ ℓ + 1 := by
      have hc : Z.card = m / 3 := by simp [Z]
      omega
    have hDeg : (G.induce ((Zᶜ : Finset _) : Set _)).maxDegree ≤ ℓ + 1 := by
      refine maxDegree_induce_compl_le_of_forall fun v hv ↦ ?_
      rcases v with i | ⟨i, k⟩
      · have hnot2 : i.val % 3 ≠ 2 := mt (hZMem i).mpr hv
        have hex : ∃ j₀ : Fin m, ∀ j : Fin m, (pathGraph m).Adj i j → Sum.inl j ∉ Z → j = j₀ := by
          by_cases hmod0 : i.val % 3 = 0
          · by_cases hlt : i.val + 1 < m
            · refine ⟨⟨i.val + 1, hlt⟩, fun j hadj hjZ ↦ Fin.ext ?_⟩
              rw [pathGraph_adj] at hadj
              have hjnot2 : j.val % 3 ≠ 2 := mt (hZMem j).mpr hjZ
              dsimp; omega
            · refine ⟨i, fun j hadj hjZ ↦ ?_⟩
              rw [pathGraph_adj] at hadj
              have hiLt := i.isLt
              have hjLt := j.isLt
              exact absurd ((hZMem j).mpr (by omega)) hjZ
          · have hmod1 : i.val % 3 = 1 := by omega
            refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, fun j hadj hjZ ↦ Fin.ext ?_⟩
            rw [pathGraph_adj] at hadj
            have hjnot2 : j.val % 3 ≠ 2 := mt (hZMem j).mpr hjZ
            dsimp; omega
        obtain ⟨j₀, hj₀⟩ := hex
        have hSub : G.neighborFinset (.inl i) \ Z ⊆
            insert (.inl j₀) (leafFinsetAt (fun _ : Fin m ↦ ℓ) i) := by
          intro z hz
          obtain ⟨hadj, hzZ⟩ := Finset.mem_sdiff.mp hz
          rw [mem_neighborFinset] at hadj
          rcases z with j | ⟨j, k⟩
          · exact Finset.mem_insert.mpr (Or.inl (congrArg Sum.inl (hj₀ j hadj hzZ)))
          · obtain rfl : i = j := hadj
            exact Finset.mem_insert_of_mem (mem_leafFinsetAt_iff.mpr ⟨k, rfl⟩)
        refine (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans ?_)
        rw [card_leafFinsetAt]
      · exact (Finset.card_le_card Finset.sdiff_subset).trans
          ((card_neighborFinset_eq_degree _ _).trans
            (degree_caterpillarGraph_inr (fun _ : Fin m ↦ ℓ) i k) |>.le.trans (by omega))
    exact (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso Z).trans (max_le hDeg hZCard)
  · obtain ⟨X, hX⟩ := exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold htf hiso
    rw [← hX]
    by_cases hCard : ℓ + 1 ≤ X.card
    · exact hCard.trans (le_max_right _ _)
    · have hq : ℓ + 1 ≤ m / 2 := by omega
      let q := m / 2
      have hq_pos : 0 < q := by omega
      let proj : Fin m ⊕ (Σ _ : Fin m, Fin ℓ) → Fin q := fun z ↦
        ⟨min ((Sum.elim id Sigma.fst z).val / 2) (q - 1), by omega⟩
      obtain ⟨b, hbNot⟩ := exists_forall_ne_of_card_lt X proj (by rw [Fintype.card_fin]; omega)
      let i₀ : Fin m := ⟨2 * b.val, by have := b.isLt; omega⟩
      let i₁ : Fin m := ⟨2 * b.val + 1, by have := b.isLt; omega⟩
      have hproj₀ : proj (.inl i₀) = b := Fin.ext (by dsimp [proj, i₀]; have := b.isLt; omega)
      have hproj₁ : proj (.inl i₁) = b := Fin.ext (by dsimp [proj, i₁]; have := b.isLt; omega)
      have hu₀Not : (Sum.inl i₀ : Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) ∉ X := fun h ↦ hbNot _ h hproj₀
      have hu₁Not : (Sum.inl i₁ : Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) ∉ X := fun h ↦ hbNot _ h hproj₁
      let S : Finset (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) :=
        insert (.inl i₁) (leafFinsetAt (fun _ : Fin m ↦ ℓ) i₀)
      have hu₁NotLeaf : Sum.inl i₁ ∉ leafFinsetAt (fun _ : Fin m ↦ ℓ) i₀ := by
        rw [mem_leafFinsetAt_iff]; rintro ⟨_, hEq⟩; cases hEq
      have hSCard : S.card = ℓ + 1 := by
        rw [Finset.card_insert_of_notMem hu₁NotLeaf, card_leafFinsetAt]
      have hDeg : S.card ≤ (G.induce ((Xᶜ : Finset _) : Set _)).maxDegree := by
        refine card_le_maxDegree_induce_compl_of_subset hu₀Not fun w hw ↦ ?_
        rcases Finset.mem_insert.mp hw with rfl | hwLeaf
        · exact ⟨by simp [G, pathGraph_adj, i₀, i₁], hu₁Not⟩
        · obtain ⟨k, rfl⟩ := mem_leafFinsetAt_iff.mp hwLeaf
          have hprojk : proj (.inr ⟨i₀, k⟩) = b :=
            Fin.ext (by dsimp [proj, i₀]; have := b.isLt; omega)
          exact ⟨rfl, fun hwX ↦ hbNot _ hwX hprojk⟩
      exact (hSCard ▸ hDeg).trans (le_max_left _ _)

/-- Long-spine regime of the uniform caterpillar threshold (`ℓ ≤ ⌊m / 3⌋ - 2`): for `1 ≤ m`,
`1 ≤ ℓ`, and `ℓ ≤ m / 3 - 2`, $a_1(T_{m, \ell}) = \ell + 2$. -/
theorem mctAliceThreshold_caterpillarGraph_eq_add_two {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (h : ℓ ≤ m / 3 - 2) :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin m ↦ ℓ)) 1 = ℓ + 2 := by
  have : Nonempty (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) := ⟨.inl ⟨0, hm⟩⟩
  let G := caterpillarGraph (fun _ : Fin m ↦ ℓ)
  have htf := cliqueFree_three_caterpillarGraph (fun _ : Fin m ↦ ℓ)
  have hiso := not_isIsolated_caterpillarGraph (p := fun _ : Fin m ↦ ℓ) fun _ ↦ hℓ
  refine le_antisymm
    ((mctAliceThreshold_le_maxDegree_of_cliqueFree_three htf hiso).trans
      (maxDegree_caterpillarGraph_le hm hℓ)) ?_
  obtain ⟨X, hX⟩ := exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold htf hiso
  rw [← hX]
  by_cases hCard : ℓ + 2 ≤ X.card
  · exact hCard.trans (le_max_right _ _)
  · have hq : ℓ + 2 ≤ m / 3 := by omega
    let q := m / 3
    have hq_pos : 0 < q := by omega
    let proj : Fin m ⊕ (Σ _ : Fin m, Fin ℓ) → Fin q := fun z ↦
      ⟨min ((Sum.elim id Sigma.fst z).val / 3) (q - 1), by omega⟩
    obtain ⟨b, hbNot⟩ := exists_forall_ne_of_card_lt X proj (by rw [Fintype.card_fin]; omega)
    let i₀ : Fin m := ⟨3 * b.val, by have := b.isLt; omega⟩
    let i₁ : Fin m := ⟨3 * b.val + 1, by have := b.isLt; omega⟩
    let i₂ : Fin m := ⟨3 * b.val + 2, by have := b.isLt; omega⟩
    have hproj₀ : proj (.inl i₀) = b := Fin.ext (by dsimp [proj, i₀]; have := b.isLt; omega)
    have hproj₁ : proj (.inl i₁) = b := Fin.ext (by dsimp [proj, i₁]; have := b.isLt; omega)
    have hproj₂ : proj (.inl i₂) = b := Fin.ext (by dsimp [proj, i₂]; have := b.isLt; omega)
    have hu₀Not : (Sum.inl i₀ : Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) ∉ X := fun hx ↦ hbNot _ hx hproj₀
    have hu₁Not : (Sum.inl i₁ : Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) ∉ X := fun hx ↦ hbNot _ hx hproj₁
    have hu₂Not : (Sum.inl i₂ : Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) ∉ X := fun hx ↦ hbNot _ hx hproj₂
    let S : Finset (Fin m ⊕ (Σ _ : Fin m, Fin ℓ)) :=
      insert (.inl i₀) (insert (.inl i₂) (leafFinsetAt (fun _ : Fin m ↦ ℓ) i₁))
    have hu₂NotLeaf : Sum.inl i₂ ∉ leafFinsetAt (fun _ : Fin m ↦ ℓ) i₁ := by
      rw [mem_leafFinsetAt_iff]; rintro ⟨_, hEq⟩; cases hEq
    have hu₀NotIns : Sum.inl i₀ ∉ insert (.inl i₂) (leafFinsetAt (fun _ : Fin m ↦ ℓ) i₁) := by
      rw [Finset.mem_insert, mem_leafFinsetAt_iff]
      rintro (hEq | ⟨_, hEq⟩)
      · have hval := congrArg Fin.val (Sum.inl.inj hEq)
        dsimp [i₀, i₂] at hval; omega
      · cases hEq
    have hSCard : S.card = ℓ + 2 := by
      rw [Finset.card_insert_of_notMem hu₀NotIns, Finset.card_insert_of_notMem hu₂NotLeaf,
        card_leafFinsetAt]
    have hDeg : S.card ≤ (G.induce ((Xᶜ : Finset _) : Set _)).maxDegree := by
      refine card_le_maxDegree_induce_compl_of_subset hu₁Not fun w hw ↦ ?_
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact ⟨by simp [G, pathGraph_adj, i₀, i₁], hu₀Not⟩
      · rcases Finset.mem_insert.mp hw' with rfl | hwLeaf
        · exact ⟨by simp [G, pathGraph_adj, i₁, i₂], hu₂Not⟩
        · obtain ⟨k, rfl⟩ := mem_leafFinsetAt_iff.mp hwLeaf
          have hprojk : proj (.inr ⟨i₁, k⟩) = b :=
            Fin.ext (by dsimp [proj, i₁]; have := b.isLt; omega)
          exact ⟨rfl, fun hwX ↦ hbNot _ hwX hprojk⟩
    exact (hSCard ▸ hDeg).trans (le_max_left _ _)

/-- Exact Alice-start MCT threshold formula for uniform caterpillars $T_{m, \ell}$ (`1 ≤ m`,
`1 ≤ ℓ`):
$$a_1(T_{m, \ell}) = \begin{cases}
  m, & m \le \ell, \\
  \ell, & \lfloor m / 2 \rfloor \le \ell < m, \\
  \ell + 1, & \lfloor m / 3 \rfloor - 1 \le \ell \le \lfloor m / 2 \rfloor - 1, \\
  \ell + 2, & \ell \le \lfloor m / 3 \rfloor - 2.
\end{cases}$$ -/
theorem mctAliceThreshold_caterpillarGraph {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin m ↦ ℓ)) 1 =
      if m ≤ ℓ then m
      else if m / 2 ≤ ℓ then ℓ
      else if m / 3 ≤ ℓ + 1 then ℓ + 1
      else ℓ + 2 := by
  split_ifs with h1 h2 h3
  · exact mctAliceThreshold_caterpillarGraph_eq_of_le hm h1
  · exact mctAliceThreshold_caterpillarGraph_eq_of_div_two_le hm hℓ h2 (by omega)
  · exact mctAliceThreshold_caterpillarGraph_eq_add_one hm hℓ (by omega) (by omega)
  · exact mctAliceThreshold_caterpillarGraph_eq_add_two hm hℓ (by omega)

end CaterpillarThresholds

/-! ### 3. Disjoint-Union Realizations via Caterpillars -/

section DisjointUnionRealizations

private lemma cliqueFree_three_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.CliqueFree 3) (h₂ : G₂.CliqueFree 3) : (G₁ ⊕g G₂).CliqueFree 3 := by
  intro t ht
  classical
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h12 : (G₁ ⊕g G₂).Adj u v := ht.isClique (by simp) (by simp) huv
  have h13 : (G₁ ⊕g G₂).Adj u w := ht.isClique (by simp) (by simp) huw
  have h23 : (G₁ ⊕g G₂).Adj v w := ht.isClique (by simp) (by simp) hvw
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂ <;> rcases w with x₃ | y₃
  · have hcl : G₁.IsClique (({x₁, x₂, x₃} : Finset V₁) : Set V₁) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert, isClique_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
      refine ⟨fun a ha _ ↦ ha ▸ sum_adj_inl.mp h23, fun a ha _ ↦ ?_⟩
      rcases ha with rfl | rfl
      · exact sum_adj_inl.mp h12
      · exact sum_adj_inl.mp h13
    have hcard : ({x₁, x₂, x₃} : Finset V₁).card = 3 :=
      Finset.card_eq_three.mpr ⟨x₁, x₂, x₃, Sum.inl_injective.ne_iff.mp huv,
        Sum.inl_injective.ne_iff.mp huw, Sum.inl_injective.ne_iff.mp hvw, rfl⟩
    exact h₁ {x₁, x₂, x₃} ⟨hcl, hcard⟩
  · simp at h13
  · simp at h12
  · simp at h12
  · simp at h12
  · simp at h12
  · simp at h23
  · have hcl : G₂.IsClique (({y₁, y₂, y₃} : Finset V₂) : Set V₂) := by
      simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert, isClique_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
      refine ⟨fun b hb _ ↦ hb ▸ sum_adj_inr.mp h23, fun b hb _ ↦ ?_⟩
      rcases hb with rfl | rfl
      · exact sum_adj_inr.mp h12
      · exact sum_adj_inr.mp h13
    have hcard : ({y₁, y₂, y₃} : Finset V₂).card = 3 :=
      Finset.card_eq_three.mpr ⟨y₁, y₂, y₃, Sum.inr_injective.ne_iff.mp huv,
        Sum.inr_injective.ne_iff.mp huw, Sum.inr_injective.ne_iff.mp hvw, rfl⟩
    exact h₂ {y₁, y₂, y₃} ⟨hcl, hcard⟩

private lemma not_isIsolated_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : ∀ v : V₁, ¬ G₁.IsIsolated v) (h₂ : ∀ w : V₂, ¬ G₂.IsIsolated w) :
    ∀ z : V₁ ⊕ V₂, ¬ (G₁ ⊕g G₂).IsIsolated z
  | .inl v, h => h₁ v fun v' hv' ↦ h (.inl v') (sum_adj_inl.mpr hv')
  | .inr w, h => h₂ w fun w' hw' ↦ h (.inr w') (sum_adj_inr.mpr hw')

private lemma maxDegree_sum_induce_compl_disjSum_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    {X₁ : Finset V₁} {X₂ : Finset V₂} {d : ℕ}
    (h₁ : ∀ v : V₁, v ∉ X₁ → (G₁.neighborFinset v \ X₁).card ≤ d)
    (h₂ : ∀ w : V₂, w ∉ X₂ → (G₂.neighborFinset w \ X₂).card ≤ d) :
    ((G₁ ⊕g G₂).induce (((X₁.disjSum X₂)ᶜ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂))).maxDegree ≤ d := by
  rw [← (G₁ ⊕g G₂).isKIndepSet_iff_induce_compl, isKIndepSet_sum_iff]
  have hL : Sum.inl ⁻¹' (((X₁.disjSum X₂)ᶜ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) =
      ((X₁ᶜ : Finset V₁) : Set V₁) := by ext; simp
  have hR : Sum.inr ⁻¹' (((X₁.disjSum X₂)ᶜ : Finset (V₁ ⊕ V₂)) : Set (V₁ ⊕ V₂)) =
      ((X₂ᶜ : Finset V₂) : Set V₂) := by ext; simp
  rw [hL, hR, G₁.isKIndepSet_iff_induce_compl, G₂.isKIndepSet_iff_induce_compl]
  exact ⟨maxDegree_induce_compl_le_of_forall h₁, maxDegree_induce_compl_le_of_forall h₂⟩

/-- For `1 ≤ ℓ`, `ℓ ≤ k`, and `i ≤ ℓ`, the disjoint union of the uniform caterpillars
$T_{k, k + i}$ and $T_{\ell, k + i}$ satisfies
$$a_1(T_{k, k + i} \mathbin{\dot{\cup}} T_{\ell, k + i}) = k + i.$$ -/
theorem mctAliceThreshold_caterpillarGraph_sum_eq {k ℓ i : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hi : i ≤ ℓ) :
    mctAliceThreshold
      (caterpillarGraph (fun _ : Fin k ↦ k + i) ⊕g
        caterpillarGraph (fun _ : Fin ℓ ↦ k + i)) 1 = k + i := by
  classical
  let p₁ : Fin k → ℕ := fun _ ↦ k + i
  let p₂ : Fin ℓ → ℕ := fun _ ↦ k + i
  let T := caterpillarGraph p₁ ⊕g caterpillarGraph p₂
  have hk1 : 1 ≤ k := hℓ.trans hℓk
  have hd : 1 ≤ k + i := by omega
  have : Nonempty ((Fin k ⊕ (Σ j : Fin k, Fin (p₁ j))) ⊕ (Fin ℓ ⊕ (Σ j : Fin ℓ, Fin (p₂ j)))) :=
    ⟨.inl (.inl ⟨0, hk1⟩)⟩
  have htf : T.CliqueFree 3 :=
    cliqueFree_three_sum (cliqueFree_three_caterpillarGraph p₁)
      (cliqueFree_three_caterpillarGraph p₂)
  have hiso := not_isIsolated_sum (not_isIsolated_caterpillarGraph (p := p₁) fun _ ↦ hd)
    (not_isIsolated_caterpillarGraph (p := p₂) fun _ ↦ hd)
  refine le_antisymm ?_ ?_
  · let X := (evenSpineFinset k p₁).disjSum (evenSpineFinset ℓ p₂)
    have hXCard : X.card ≤ k + i := by
      have hc : X.card = k / 2 + ℓ / 2 := by simp [X]
      omega
    have hDeg : (T.induce ((Xᶜ : Finset _) : Set _)).maxDegree ≤ k + i :=
      maxDegree_sum_induce_compl_disjSum_le
        (fun _ hv ↦ neighborFinset_sdiff_evenSpineFinset_card_le hd (fun _ ↦ le_rfl) hv)
        (fun _ hw ↦ neighborFinset_sdiff_evenSpineFinset_card_le hd (fun _ ↦ le_rfl) hw)
    exact (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso X).trans (max_le hDeg hXCard)
  · obtain ⟨X, hX⟩ := exists_finset_max_maxDegree_induce_compl_eq_mctAliceThreshold htf hiso
    rw [← hX]
    by_cases hCard : k + i ≤ X.card
    · exact hCard.trans (le_max_right _ _)
    · let V₁ := Fin k ⊕ (Σ j : Fin k, Fin (p₁ j))
      let V₂ := Fin ℓ ⊕ (Σ j : Fin ℓ, Fin (p₂ j))
      let proj : V₁ ⊕ V₂ → Fin k ⊕ Fin ℓ :=
        Sum.map (Sum.elim id Sigma.fst) (Sum.elim id Sigma.fst)
      obtain ⟨z₀, hz₀Not⟩ := exists_forall_ne_of_card_lt X proj
        (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
      rcases z₀ with j₁ | j₂
      · have hinlNot : (Sum.inl (Sum.inl j₁) : V₁ ⊕ V₂) ∉ X := fun h ↦ hz₀Not _ h rfl
        let S : Finset (V₁ ⊕ V₂) := (leafFinsetAt p₁ j₁).map Function.Embedding.inl
        have hSCard : S.card = k + i := (Finset.card_map _).trans (card_leafFinsetAt p₁ j₁)
        have hDeg : S.card ≤ (T.induce ((Xᶜ : Finset _) : Set _)).maxDegree := by
          refine card_le_maxDegree_induce_compl_of_subset hinlNot fun w hw ↦ ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
          obtain ⟨r, rfl⟩ := mem_leafFinsetAt_iff.mp hu
          exact ⟨sum_adj_inl.mpr rfl, fun hwX ↦ hz₀Not _ hwX rfl⟩
        exact (hSCard ▸ hDeg).trans (le_max_left _ _)
      · have hinrNot : (Sum.inr (Sum.inl j₂) : V₁ ⊕ V₂) ∉ X := fun h ↦ hz₀Not _ h rfl
        let S : Finset (V₁ ⊕ V₂) := (leafFinsetAt p₂ j₂).map Function.Embedding.inr
        have hSCard : S.card = k + i := (Finset.card_map _).trans (card_leafFinsetAt p₂ j₂)
        have hDeg : S.card ≤ (T.induce ((Xᶜ : Finset _) : Set _)).maxDegree := by
          refine card_le_maxDegree_induce_compl_of_subset hinrNot fun w hw ↦ ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
          obtain ⟨r, rfl⟩ := mem_leafFinsetAt_iff.mp hu
          exact ⟨sum_adj_inr.mpr rfl, fun hwX ↦ hz₀Not _ hwX rfl⟩
        exact (hSCard ▸ hDeg).trans (le_max_left _ _)

/-- **Arbitrary intermediate realization by caterpillars**: for any integers `ℓ`, `k`, `p`
satisfying `1 ≤ ℓ ≤ k ≤ p ≤ ℓ + k`, there exist finite caterpillars `G₁` and `G₂` such that
$$\max\{a_1(G_1), a_1(G_2)\} = k, \quad a_1(G_1 \mathbin{\dot{\cup}} G_2) = p, \quad \text{and}
  \quad a_1(G_1) + a_1(G_2) = k + \ell.$$ -/
theorem exists_isCaterpillar_disjointUnion_realization {ℓ k p : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkp : k ≤ p) (hp : p ≤ ℓ + k) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.IsCaterpillar ∧ G₂.IsCaterpillar ∧
        max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) = k ∧
        mctAliceThreshold (G₁ ⊕g G₂) 1 = p ∧
        mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 = k + ℓ := by
  have hk1 : 1 ≤ k := hℓ.trans hℓk
  let i := p - k
  refine ⟨Fin k ⊕ (Σ _ : Fin k, Fin (k + i)), Fin ℓ ⊕ (Σ _ : Fin ℓ, Fin (k + i)),
    inferInstance, inferInstance,
    caterpillarGraph (fun _ : Fin k ↦ k + i), caterpillarGraph (fun _ : Fin ℓ ↦ k + i),
    isCaterpillar_caterpillarGraph _ hk1, isCaterpillar_caterpillarGraph _ hℓ, ?_, ?_, ?_⟩
  · rw [mctAliceThreshold_caterpillarGraph_eq_of_le hk1 (Nat.le_add_right k i),
      mctAliceThreshold_caterpillarGraph_eq_of_le hℓ (hℓk.trans (Nat.le_add_right k i)),
      max_eq_left hℓk]
  · exact (mctAliceThreshold_caterpillarGraph_sum_eq hℓ hℓk (by omega : i ≤ ℓ)).trans
      (Nat.add_sub_of_le hkp)
  · rw [mctAliceThreshold_caterpillarGraph_eq_of_le hk1 (Nat.le_add_right k i),
      mctAliceThreshold_caterpillarGraph_eq_of_le hℓ (hℓk.trans (Nat.le_add_right k i))]

end DisjointUnionRealizations

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Inhomogeneous spine-dominated caterpillar witness: on `caterpillarGraph ![2, 5]`, each of the
`2` spine vertices supports at least `2` leaves (`2` and `5` respectively), and
$a_1(\mathrm{Cat}(2, 5)) = 2$. -/
theorem mctAliceThreshold_caterpillarGraph_two_five :
    mctAliceThreshold (caterpillarGraph (![2, 5] : Fin 2 → ℕ)) 1 = 2 :=
  mctAliceThreshold_caterpillarGraph_of_le (by decide) fun i ↦ by fin_cases i <;> decide

/-- Concrete witnesses across all four regimes of the uniform caterpillar threshold formula:
$a_1(T_{2, 3}) = 2$, $a_1(T_{3, 2}) = 2$, $a_1(T_{4, 1}) = 2$, and $a_1(T_{9, 1}) = 3$. -/
theorem mctAliceThreshold_caterpillarGraph_four_regimes :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin 2 ↦ 3)) 1 = 2 ∧
      mctAliceThreshold (caterpillarGraph (fun _ : Fin 3 ↦ 2)) 1 = 2 ∧
      mctAliceThreshold (caterpillarGraph (fun _ : Fin 4 ↦ 1)) 1 = 2 ∧
      mctAliceThreshold (caterpillarGraph (fun _ : Fin 9 ↦ 1)) 1 = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mctAliceThreshold_caterpillarGraph (by decide) (by decide)]; decide
  · rw [mctAliceThreshold_caterpillarGraph (by decide) (by decide)]; decide
  · rw [mctAliceThreshold_caterpillarGraph (by decide) (by decide)]; decide
  · rw [mctAliceThreshold_caterpillarGraph (by decide) (by decide)]; decide

/-- Sharpness of the upper bound in `Papers.arxiv_2207_03203.mctAliceThreshold_sum_bounds`: for
$G_1 = G_2 = T_{1, 2}$, $a_1(G_1) = a_1(G_2) = 1$ while
$a_1(T_{1, 2} \mathbin{\dot{\cup}} T_{1, 2}) = 2 = a_1(G_1) + a_1(G_2)$, strictly exceeding
$\max\{a_1(G_1), a_1(G_2)\} = 1$. -/
theorem mctAliceThreshold_caterpillar_one_two_sum_self :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin 1 ↦ 2)) 1 = 1 ∧
      mctAliceThreshold
        (caterpillarGraph (fun _ : Fin 1 ↦ 2) ⊕g
          caterpillarGraph (fun _ : Fin 1 ↦ 2)) 1 = 2 :=
  ⟨mctAliceThreshold_caterpillarGraph_eq_of_le (by decide) (by decide),
    mctAliceThreshold_caterpillarGraph_sum_eq (k := 1) (ℓ := 1) (i := 1)
      (by decide) (by decide) (by decide)⟩

/-- Sharpness of the lower bound in `Papers.arxiv_2207_03203.mctAliceThreshold_sum_bounds` across
mixed regimes: for $G_1 = T_{3, 2}$ and $G_2 = T_{2, 2}$, $a_1(T_{3, 2}) = a_1(T_{2, 2}) = 2$ and
$a_1(T_{3, 2} \mathbin{\dot{\cup}} T_{2, 2}) = 2 = \max\{a_1(G_1), a_1(G_2)\} < 4 =
a_1(G_1) + a_1(G_2)$. -/
theorem mctAliceThreshold_caterpillar_three_two_sum_two_two :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin 3 ↦ 2)) 1 = 2 ∧
      mctAliceThreshold (caterpillarGraph (fun _ : Fin 2 ↦ 2)) 1 = 2 ∧
      mctAliceThreshold
        (caterpillarGraph (fun _ : Fin 3 ↦ 2) ⊕g
          caterpillarGraph (fun _ : Fin 2 ↦ 2)) 1 = 2 := by
  classical
  have h1 : mctAliceThreshold (caterpillarGraph (fun _ : Fin 3 ↦ 2)) 1 = 2 :=
    mctAliceThreshold_caterpillarGraph_eq_of_div_two_le (by decide) (by decide) (by decide)
      (by decide)
  have h2 : mctAliceThreshold (caterpillarGraph (fun _ : Fin 2 ↦ 2)) 1 = 2 :=
    mctAliceThreshold_caterpillarGraph_eq_of_le (by decide) (by decide)
  refine ⟨h1, h2, le_antisymm ?_ ?_⟩
  · let p₁ : Fin 3 → ℕ := fun _ ↦ 2
    let p₂ : Fin 2 → ℕ := fun _ ↦ 2
    let T := caterpillarGraph p₁ ⊕g caterpillarGraph p₂
    have : Nonempty ((Fin 3 ⊕ (Σ j : Fin 3, Fin (p₁ j))) ⊕
        (Fin 2 ⊕ (Σ j : Fin 2, Fin (p₂ j)))) := ⟨.inl (.inl 0)⟩
    have htf : T.CliqueFree 3 :=
      cliqueFree_three_sum (cliqueFree_three_caterpillarGraph p₁)
        (cliqueFree_three_caterpillarGraph p₂)
    have hiso := not_isIsolated_sum
      (not_isIsolated_caterpillarGraph (p := p₁) fun _ ↦ by decide)
      (not_isIsolated_caterpillarGraph (p := p₂) fun _ ↦ by decide)
    let X := (evenSpineFinset 3 p₁).disjSum (evenSpineFinset 2 p₂)
    have hXCard : X.card = 2 := by simp [X]
    have hDeg : (T.induce ((Xᶜ : Finset _) : Set _)).maxDegree ≤ 2 :=
      maxDegree_sum_induce_compl_disjSum_le
        (fun _ hv ↦ neighborFinset_sdiff_evenSpineFinset_card_le (by decide) (fun _ ↦ le_rfl) hv)
        (fun _ hw ↦ neighborFinset_sdiff_evenSpineFinset_card_le (by decide) (fun _ ↦ le_rfl) hw)
    exact (mctAliceThreshold_le_max_maxDegree_induce_compl htf hiso X).trans
      (max_le hDeg hXCard.le)
  · have hlb := max_mctAliceThreshold_le_sum
      (caterpillarGraph (fun _ : Fin 3 ↦ 2)) (caterpillarGraph (fun _ : Fin 2 ↦ 2))
    omega

/-- Strict interior attainment in `Papers.arxiv_2207_03203.mctAliceThreshold_sum_bounds`: for
$G_1 = G_2 = T_{2, 3}$, $\max\{a_1(G_1), a_1(G_2)\} = 2 < 3 =
a_1(T_{2, 3} \mathbin{\dot{\cup}} T_{2, 3}) < 4 = a_1(G_1) + a_1(G_2)$. -/
theorem mctAliceThreshold_caterpillar_two_three_sum_self :
    mctAliceThreshold (caterpillarGraph (fun _ : Fin 2 ↦ 3)) 1 = 2 ∧
      mctAliceThreshold
        (caterpillarGraph (fun _ : Fin 2 ↦ 3) ⊕g
          caterpillarGraph (fun _ : Fin 2 ↦ 3)) 1 = 3 :=
  ⟨mctAliceThreshold_caterpillarGraph_eq_of_le (by decide) (by decide),
    mctAliceThreshold_caterpillarGraph_sum_eq (k := 2) (ℓ := 2) (i := 1)
      (by decide) (by decide) (by decide)⟩

/-- Concrete instantiations of
`Papers.arxiv_2207_03203.exists_isCaterpillar_disjointUnion_realization` at the lower endpoint
`(ℓ, k, p) = (1, 2, 2)`, a strict interior value `(2, 2, 3)`, and the upper endpoint
`(2, 2, 4)`. -/
theorem exists_isCaterpillar_realization_witnesses :
    (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
        (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.IsCaterpillar ∧ G₂.IsCaterpillar ∧
          max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) = 2 ∧
          mctAliceThreshold (G₁ ⊕g G₂) 1 = 2 ∧
          mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 = 3) ∧
      (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
        (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.IsCaterpillar ∧ G₂.IsCaterpillar ∧
          max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) = 2 ∧
          mctAliceThreshold (G₁ ⊕g G₂) 1 = 3 ∧
          mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 = 4) ∧
      (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
        (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
        G₁.IsCaterpillar ∧ G₂.IsCaterpillar ∧
          max (mctAliceThreshold G₁ 1) (mctAliceThreshold G₂ 1) = 2 ∧
          mctAliceThreshold (G₁ ⊕g G₂) 1 = 4 ∧
          mctAliceThreshold G₁ 1 + mctAliceThreshold G₂ 1 = 4) :=
  ⟨exists_isCaterpillar_disjointUnion_realization (ℓ := 1) (k := 2) (p := 2)
      (by decide) (by decide) (by decide) (by decide),
    exists_isCaterpillar_disjointUnion_realization (ℓ := 2) (k := 2) (p := 3)
      (by decide) (by decide) (by decide) (by decide),
    exists_isCaterpillar_disjointUnion_realization (ℓ := 2) (k := 2) (p := 4)
      (by decide) (by decide) (by decide) (by decide)⟩

end Witnesses

end Papers.arxiv_2207_03203
