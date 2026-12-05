module

/- Source paper attribution (adapted work):
   Adapted from: William Cocke and Ryan McCulloch,
   "Central Products and the Chermak–Delgado Lattice", arXiv:2206.12758,
   https://arxiv.org/abs/2206.12758 (DOI: https://doi.org/10.1016/j.jpaa.2024.107769).
   Copyright (c) 2022–2024 William Cocke and Ryan McCulloch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight
public import PaperLib.GroupTheory.Subgroup.CentralProduct
public import Mathlib.Data.Rat.Cast.Order

/-!
# Chermak–Delgado Measure and Subgroups of Internal Central Products

Formalization of Sections 1 and 2 of William Cocke and Ryan McCulloch,
*Central Products and the Chermak–Delgado Lattice* (`arXiv:2206.12758`), establishing how the
Chermak–Delgado measure, maximum measure, extremal subgroups, and Chermak–Delgado lattice behave
under internal central products $G = A B$ ($[A, B] = 1$).

- **Conditional central-product factorization and measure comparison**: for an internal central
  product $G = AB$, the existence of a single Chermak–Delgado subgroup of the form $H \sqcup K$
  ($H \le A$, $K \le B$) already forces the measure formula
  $m^*(G) \cdot \lvert A \cap B \rvert^2 = m^*(A) \cdot m^*(B)$, the containment
  $\mathcal{CD}(A) \cdot \mathcal{CD}(B) \subseteq \mathcal{CD}(G)$, and membership of
  $H(A \cap B)$ in $\mathcal{CD}(A)$ and $K(A \cap B)$ in $\mathcal{CD}(B)$. Combined with
  monotonicity of the relative measure ratio $m_H(K)/m_G(K)$ for $K \le X \le H \le G$ and the
  join–meet lemma under $G = H C_G(X)$, this yields the full central-product theorem.
- **Main central-product theorem and maximum-measure formula**: for any finite internal central
  product $G = AB$, the top and bottom elements split as $M(G) = M(A) \sqcup M(B)$ and
  $L(G) = L(A) \sqcup L(B)$, every pair $X \in \mathcal{CD}(A)$, $Y \in \mathcal{CD}(B)$ gives
  $X \sqcup Y \in \mathcal{CD}(G)$, and
  $m^*(G) = m^*(A) m^*(B) / \lvert A \cap B \rvert^2$.
- **Direct products, uniqueness of factorizations, central-product projections, and applications**:
  internal direct products ($A \cap B = \bot$) and central-factor extensions ($B \le Z(G)$) achieve
  equality in the lattice inclusion; factorizations $H K$ with $A \cap B \le H \le A$ and
  $A \cap B \le K \le B$ are order-reflecting and unique; the projections $\pi_A(U)$ and $\pi_B(U)$
  are subgroups satisfying $A \cap B \le \pi_A(U) \le A$ and $U = \pi_A(U) \sqcup K$ whenever
  $A \cap B \le U$ and $K \le U \le A \sqcup K$; and $G \in \mathcal{CD}(G)$ iff
  $A \in \mathcal{CD}(A)$ and $B \in \mathcal{CD}(B)$.

## Main declarations

All declarations in this module live inside `namespace Papers.arxiv_2206_12758`:

- **Measure factorization and conditional splitting**:
  `IsCentralProduct.chermakDelgadoMeasure_sup_mul_sq`,
  `IsCentralProduct.chermakDelgado_of_exists_sup`,
  `IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado`.
- **Relative measure monotonicity and join–meet lemma**:
  `chermakDelgadoMeasure_subgroupOf_mul_le`,
  `chermakDelgadoMeasure_subgroupOf_mul_eq_iff`,
  `chermakDelgadoMeasure_subgroupOf_div_le`,
  `chermakDelgadoMeasure_subgroupOf_div_eq_iff`,
  `isChermakDelgado_sup_and_inf_of_mul_centralizer`.
- **Central-product Chermak–Delgado theorem and maximum measure**:
  `IsCentralProduct.chermakDelgadoMax_eq`,
  `IsCentralProduct.coe_chermakDelgadoMax_eq_mul`,
  `IsCentralProduct.chermakDelgadoMin_eq`,
  `IsCentralProduct.coe_chermakDelgadoMin_eq_mul`,
  `IsCentralProduct.isChermakDelgado_sup_map`,
  `IsCentralProduct.isChermakDelgado_sup_of_subgroupOf`,
  `IsCentralProduct.chermakDelgado_mul_subset`,
  `IsCentralProduct.maxChermakDelgadoMeasure_mul_sq`,
  `IsCentralProduct.card_inf_sq_dvd_maxChermakDelgadoMeasure_mul`,
  `IsCentralProduct.maxChermakDelgadoMeasure_eq_div`,
  `IsCentralProduct.maxChermakDelgadoMeasure_rat_eq`.
- **Direct products, factorization uniqueness, projections, and central extensions**:
  `IsCentralProduct.isChermakDelgado_iff_of_disjoint`,
  `le_and_le_of_mul_subset_of_inf_le`,
  `eq_and_eq_of_mul_eq_of_inf_le`,
  `IsCentralProduct.le_and_le_of_sup_le`,
  `IsCentralProduct.eq_and_eq_of_sup_eq`,
  `IsCentralProduct.sup_lt_sup_left`,
  `IsCentralProduct.sup_lt_sup_right`,
  `IsCentralProduct.lt_of_sup_lt_left`,
  `IsCentralProduct.lt_of_sup_lt_right`,
  `IsCentralProduct.sup_lt_sup_iff_left`,
  `IsCentralProduct.sup_lt_sup_iff_right`,
  `centralProductProjLeft`, `centralProductProjLeft_def`,
  `mem_centralProductProjLeft_iff`, `centralProductProjLeft_eq_inf_sup`,
  `inf_le_centralProductProjLeft`, `centralProductProjLeft_le`,
  `centralProductProjRight`, `centralProductProjRight_def`,
  `mem_centralProductProjRight_iff`, `centralProductProjRight_eq_left_symm`,
  `centralProductProjRight_eq_inf_sup`, `inf_le_centralProductProjRight`,
  `centralProductProjRight_le`,
  `IsCentralProduct.eq_centralProductProjLeft_sup`,
  `IsCentralProduct.coe_eq_centralProductProjLeft_mul`,
  `IsCentralProduct.eq_sup_centralProductProjRight`,
  `IsCentralProduct.coe_eq_mul_centralProductProjRight`,
  `isChermakDelgado_iff_of_mul_center_eq_univ`,
  `isChermakDelgado_iff_of_sup_center_eq_top`,
  `isChermakDelgado_iff_coe_mul_of_mul_center_eq_univ`,
  `IsCentralProduct.top_isChermakDelgado_iff`.

## Source correspondence

- `updates.tex`:
  - : `IsCentralProduct.chermakDelgadoMeasure_sup_mul_sq`,
    `IsCentralProduct.chermakDelgado_of_exists_sup`,
    `IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado`.
  -  (Isaacs, Lemma 1.43): already provided by
    `Subgroup.chermakDelgadoMeasure_mul_le` and `Subgroup.chermakDelgadoMeasure_mul_eq_iff`
    (reused directly without duplication).
  - : `chermakDelgadoMeasure_subgroupOf_mul_le`,
    `chermakDelgadoMeasure_subgroupOf_mul_eq_iff`,
    `chermakDelgadoMeasure_subgroupOf_div_le`,
    `chermakDelgadoMeasure_subgroupOf_div_eq_iff`.
  - : `isChermakDelgado_sup_and_inf_of_mul_centralizer`.
  - : `IsCentralProduct.chermakDelgadoMax_eq`,
    `IsCentralProduct.coe_chermakDelgadoMax_eq_mul`,
    `IsCentralProduct.chermakDelgadoMin_eq`,
    `IsCentralProduct.coe_chermakDelgadoMin_eq_mul`,
    `IsCentralProduct.isChermakDelgado_sup_map`,
    `IsCentralProduct.isChermakDelgado_sup_of_subgroupOf`,
    `IsCentralProduct.chermakDelgado_mul_subset`.
  - Unlabeled Corollary 1 (Section 1):
    `IsCentralProduct.maxChermakDelgadoMeasure_mul_sq`,
    `IsCentralProduct.card_inf_sq_dvd_maxChermakDelgadoMeasure_mul`,
    `IsCentralProduct.maxChermakDelgadoMeasure_eq_div`,
    `IsCentralProduct.maxChermakDelgadoMeasure_rat_eq`.
  - : `IsCentralProduct.isChermakDelgado_iff_of_disjoint`.
  - : `le_and_le_of_mul_subset_of_inf_le`,
    `eq_and_eq_of_mul_eq_of_inf_le`, `IsCentralProduct.le_and_le_of_sup_le`,
    `IsCentralProduct.eq_and_eq_of_sup_eq`, `IsCentralProduct.sup_lt_sup_left`,
    `IsCentralProduct.sup_lt_sup_right`, `IsCentralProduct.lt_of_sup_lt_left`,
    `IsCentralProduct.lt_of_sup_lt_right`,
    `IsCentralProduct.sup_lt_sup_iff_left`,
    `IsCentralProduct.sup_lt_sup_iff_right`.
  - : `centralProductProjLeft`,
    `centralProductProjLeft_def`, `mem_centralProductProjLeft_iff`,
    `centralProductProjLeft_eq_inf_sup`, `inf_le_centralProductProjLeft`,
    `centralProductProjLeft_le`, `centralProductProjRight`,
    `centralProductProjRight_def`, `mem_centralProductProjRight_iff`,
    `centralProductProjRight_eq_left_symm`,
    `centralProductProjRight_eq_inf_sup`, `inf_le_centralProductProjRight`,
    `centralProductProjRight_le`.
  - : `IsCentralProduct.eq_centralProductProjLeft_sup`,
    `IsCentralProduct.coe_eq_centralProductProjLeft_mul`,
    `IsCentralProduct.eq_sup_centralProductProjRight`,
    `IsCentralProduct.coe_eq_mul_centralProductProjRight`.
  - : `isChermakDelgado_iff_of_mul_center_eq_univ`,
    `isChermakDelgado_iff_of_sup_center_eq_top`,
    `isChermakDelgado_iff_coe_mul_of_mul_center_eq_univ`.
  - : `IsCentralProduct.top_isChermakDelgado_iff`.

## Formalization Notes

- Minor formalization note for : the proof text writes
  $x = h_2^{-1} h_1 = k_2 k_1^{-1} \in H_1 \cap K_1 \le A \cap B$, whereas $h_2^{-1} h_1 \in A$
  and $k_2 k_1^{-1} \in B$ give $x \in A \cap B$ directly without membership in $H_1 \cap K_1$.
  Furthermore, the inclusion conclusion $H_1 \le H_2 \wedge K_1 \le K_2$ holds in an arbitrary
  group without assuming $G = A B$ or $A \cap B \le H_1, K_1$ (and equality holds without assuming
  $G = A B$).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2206_12758

private lemma mul_eq_mul_of_le_of_le_nat {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (heq : a * b = c * d) : a = c ∧ b = d := by
  refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
  · exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hac hne) hb)
      (Nat.mul_le_mul_left c hbd)).ne heq
  · exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hbd hne) ha)
      (Nat.mul_le_mul_right d hac)).ne heq

private lemma map_subtype_le_self {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    X.map A.subtype ≤ A :=
  fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2

private lemma subgroupOf_map_subtype_eq {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    (X.map A.subtype).subgroupOf A = X := by
  ext ⟨a, ha⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨x, hxA, hxX, hxa⟩ ↦ by subst hxa; exact hxX, fun hx ↦ ⟨a, ha, hx, rfl⟩⟩

private lemma map_subtype_subgroupOf_eq {G : Type*} [Group G] {A H : Subgroup G} (hHA : H ≤ A) :
    (H.subgroupOf A).map A.subtype = H := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hyH, hyx⟩ ↦ hyx ▸ hyH, fun hx ↦ ⟨x, hHA hx, hx, rfl⟩⟩

private lemma map_subtype_top_eq {G : Type*} [Group G] (A : Subgroup G) :
    (⊤ : Subgroup A).map A.subtype = A := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, hyA, hyx⟩ ↦ hyx ▸ hyA, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma inf_le_map_of_isChermakDelgado_left {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : A.IsCentralProduct B) {X : Subgroup A} (hX : X.IsChermakDelgado) :
    A ⊓ B ≤ X.map A.subtype :=
  hAB.inf_le_map_center_left.trans
    (Subgroup.map_mono
      ((Group.center_le_chermakDelgadoMin A).trans (Group.chermakDelgadoMin_le hX)))

private lemma inf_le_map_of_isChermakDelgado_right {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : A.IsCentralProduct B) {Y : Subgroup B} (hY : Y.IsChermakDelgado) :
    A ⊓ B ≤ Y.map B.subtype :=
  inf_comm (a := A) (b := B) ▸ inf_le_map_of_isChermakDelgado_left hAB.symm hY

open Subgroup

/-! ### 1. Conditional Measure Factorization in Internal Central Products -/

section ConditionalFactorization

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- Unconditional Chermak–Delgado measure factorization for subgroups $A \sqcap B \le H \le A$ and
$A \sqcap B \le K \le B$ of an internal central product $G = AB$:
$m_G(H \sqcup K) \cdot \lvert A \sqcap B \rvert^2 = m_A(H) \cdot m_B(K)$. -/
theorem IsCentralProduct.chermakDelgadoMeasure_sup_mul_sq (hAB : A.IsCentralProduct B)
    {H K : Subgroup G} (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B) :
    (H ⊔ K).chermakDelgadoMeasure * (Nat.card ↥(A ⊓ B)) ^ 2 =
      (H.subgroupOf A).chermakDelgadoMeasure * (K.subgroupOf B).chermakDelgadoMeasure := by
  have hcard_sup := hAB.natCard_sup_mul_inf_of_le hinfH hHA hinfK hKB
  have hinfCA : A ⊓ B ≤ A ⊓ centralizer (H : Set G) :=
    le_inf inf_le_left (hAB.inf_le_center.trans (center_le_centralizer (H : Set G)))
  have hinfCB : A ⊓ B ≤ B ⊓ centralizer (K : Set G) :=
    le_inf inf_le_right (hAB.inf_le_center.trans (center_le_centralizer (K : Set G)))
  have hcard_cent := hAB.natCard_sup_mul_inf_of_le hinfCA inf_le_left hinfCB inf_le_left
  rw [← hAB.centralizer_sup_of_le hHA hKB] at hcard_cent
  calc (H ⊔ K).chermakDelgadoMeasure * (Nat.card ↥(A ⊓ B)) ^ 2
      = (Nat.card ↥(H ⊔ K) * Nat.card ↥(A ⊓ B)) *
          (Nat.card ↥(centralizer ((H ⊔ K : Subgroup G) : Set G)) * Nat.card ↥(A ⊓ B)) := by
          rw [chermakDelgadoMeasure_def, sq]; ring
    _ = (Nat.card H * Nat.card K) *
          (Nat.card ↥(A ⊓ centralizer (H : Set G)) * Nat.card ↥(B ⊓ centralizer (K : Set G))) := by
          rw [hcard_sup, hcard_cent]
    _ = (Nat.card H * Nat.card ↥(A ⊓ centralizer (H : Set G))) *
          (Nat.card K * Nat.card ↥(B ⊓ centralizer (K : Set G))) := by ring
    _ = (H.subgroupOf A).chermakDelgadoMeasure * (K.subgroupOf B).chermakDelgadoMeasure := by
          rw [chermakDelgadoMeasure_subgroupOf hHA, chermakDelgadoMeasure_subgroupOf hKB]

end ConditionalFactorization

section ConditionalFactorizationFinite

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G}

/-- In a finite internal central product $G = AB$, if there exist $H \le A$ and $K \le B$ with
$H \sqcup K \in \mathcal{CD}(G)$, then
$m^*(G) \cdot \lvert A \sqcap B \rvert^2 = m^*(A) \cdot m^*(B)$,
$\lvert A \sqcap B \rvert^2 \mid m^*(A) \cdot m^*(B)$,
$m^*(G) = (m^*(A) \cdot m^*(B)) / \lvert A \sqcap B \rvert^2$,
$X \sqcup Y \in \mathcal{CD}(G)$ for all $X \in \mathcal{CD}(A)$ and $Y \in \mathcal{CD}(B)$,
and $(H \sqcup (A \sqcap B)) \in \mathcal{CD}(A)$, $(K \sqcup (A \sqcap B)) \in \mathcal{CD}(B)$. -/
theorem IsCentralProduct.chermakDelgado_of_exists_sup (hAB : A.IsCentralProduct B)
    {H K : Subgroup G} (hHA : H ≤ A) (hKB : K ≤ B) (hHK : (H ⊔ K).IsChermakDelgado) :
    Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 =
        Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B ∧
      (Nat.card ↥(A ⊓ B)) ^ 2 ∣
        Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B ∧
      Group.maxChermakDelgadoMeasure G =
        (Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B) /
          (Nat.card ↥(A ⊓ B)) ^ 2 ∧
      (∀ (X : Subgroup A) (Y : Subgroup B), X.IsChermakDelgado → Y.IsChermakDelgado →
        (X.map A.subtype ⊔ Y.map B.subtype).IsChermakDelgado) ∧
      ((H ⊔ (A ⊓ B)).subgroupOf A).IsChermakDelgado ∧
      ((K ⊔ (A ⊓ B)).subgroupOf B).IsChermakDelgado := by
  let H' : Subgroup G := H ⊔ (A ⊓ B)
  let K' : Subgroup G := K ⊔ (A ⊓ B)
  have hinfHK : A ⊓ B ≤ H ⊔ K :=
    hAB.inf_le_center.trans ((Group.center_le_chermakDelgadoMin G).trans
      (Group.chermakDelgadoMin_le hHK))
  have hsup_eq : H' ⊔ K' = H ⊔ K := by
    apply le_antisymm
    · exact sup_le (sup_le le_sup_left hinfHK) (sup_le le_sup_right hinfHK)
    · exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have hH'A : H' ≤ A := sup_le hHA inf_le_left
  have hK'B : K' ≤ B := sup_le hKB inf_le_right
  have hm_HK : Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 =
      (H'.subgroupOf A).chermakDelgadoMeasure * (K'.subgroupOf B).chermakDelgadoMeasure := by
    rw [← isChermakDelgado_iff.mp hHK, ← hsup_eq]
    exact IsCentralProduct.chermakDelgadoMeasure_sup_mul_sq hAB le_sup_right hH'A le_sup_right hK'B
  have hsq_pos : 0 < (Nat.card ↥(A ⊓ B)) ^ 2 := pow_pos Nat.card_pos 2
  have hpair_mul (X : Subgroup A) (Y : Subgroup B) (hX : X.IsChermakDelgado)
      (hY : Y.IsChermakDelgado) :
      (X.map A.subtype ⊔ Y.map B.subtype).chermakDelgadoMeasure * (Nat.card ↥(A ⊓ B)) ^ 2 =
        Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B := by
    have h := IsCentralProduct.chermakDelgadoMeasure_sup_mul_sq hAB
      (inf_le_map_of_isChermakDelgado_left hAB hX) (map_subtype_le_self X)
      (inf_le_map_of_isChermakDelgado_right hAB hY) (map_subtype_le_self Y)
    rwa [subgroupOf_map_subtype_eq X, subgroupOf_map_subtype_eq Y,
      isChermakDelgado_iff.mp hX, isChermakDelgado_iff.mp hY] at h
  have hle_max : Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 ≤
      Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B :=
    hm_HK ▸ Nat.mul_le_mul (Group.chermakDelgadoMeasure_le_max _)
      (Group.chermakDelgadoMeasure_le_max _)
  have hge_max : Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B ≤
      Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 := by
    rw [← hpair_mul (Group.chermakDelgadoMax A) (Group.chermakDelgadoMax B)
      (Group.isChermakDelgado_chermakDelgadoMax A) (Group.isChermakDelgado_chermakDelgadoMax B)]
    exact Nat.mul_le_mul_right _ (Group.chermakDelgadoMeasure_le_max _)
  have hm_eq : Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 =
      Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B :=
    le_antisymm hle_max hge_max
  have hdvd : (Nat.card ↥(A ⊓ B)) ^ 2 ∣
      Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B :=
    ⟨Group.maxChermakDelgadoMeasure G, by rw [← hm_eq, mul_comm]⟩
  have hdiv : Group.maxChermakDelgadoMeasure G =
      (Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B) /
        (Nat.card ↥(A ⊓ B)) ^ 2 := by
    rw [← hm_eq, Nat.mul_div_cancel _ hsq_pos]
  have hXY_cd : ∀ (X : Subgroup A) (Y : Subgroup B), X.IsChermakDelgado → Y.IsChermakDelgado →
      (X.map A.subtype ⊔ Y.map B.subtype).IsChermakDelgado := fun X Y hX hY ↦ by
    rw [isChermakDelgado_iff]
    exact Nat.eq_of_mul_eq_mul_right hsq_pos ((hpair_mul X Y hX hY).trans hm_eq.symm)
  obtain ⟨hH'_cd, hK'_cd⟩ := mul_eq_mul_of_le_of_le_nat
    (H'.subgroupOf A).chermakDelgadoMeasure_pos (K'.subgroupOf B).chermakDelgadoMeasure_pos
    (Group.chermakDelgadoMeasure_le_max _) (Group.chermakDelgadoMeasure_le_max _)
    (hm_HK.symm.trans hm_eq)
  exact ⟨hm_eq, hdvd, hdiv, hXY_cd, hH'_cd, hK'_cd⟩

/-- In a finite internal central product $G = AB$, if $A \sqcap B \le H \le A$,
$A \sqcap B \le K \le B$, and $H \sqcup K \in \mathcal{CD}(G)$, then $H \in \mathcal{CD}(A)$ and
$K \in \mathcal{CD}(B)$. -/
theorem IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado
    (hAB : A.IsCentralProduct B) {H K : Subgroup G} (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A)
    (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B) (hHK : (H ⊔ K).IsChermakDelgado) :
    (H.subgroupOf A).IsChermakDelgado ∧ (K.subgroupOf B).IsChermakDelgado := by
  have h := (IsCentralProduct.chermakDelgado_of_exists_sup hAB hHA hKB hHK).2.2.2.2
  rwa [sup_eq_left.mpr hinfH, sup_eq_left.mpr hinfK] at h

end ConditionalFactorizationFinite

/-! ### 2. Relative Measure Monotonicity and Join–Meet Lemma -/

section RelativeMeasureComparison

variable {G : Type*} [Group G]

private lemma ncard_mul_centralizer_mul_measure_eq {K X H : Subgroup G}
    (hKX : K ≤ X) (hXH : X ≤ H) :
    ((H : Set G) * (centralizer (K : Set G) : Set G)).ncard *
        ((K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure) =
      ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
        ((X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure) := by
  have hKH : K ≤ H := hKX.trans hXH
  have hK := ncard_mul_mul_card_inf H (centralizer (K : Set G))
  have hX := ncard_mul_mul_card_inf H (centralizer (X : Set G))
  rw [chermakDelgadoMeasure_subgroupOf hKH, chermakDelgadoMeasure_subgroupOf hXH,
    chermakDelgadoMeasure_def K, chermakDelgadoMeasure_def X]
  calc ((H : Set G) * (centralizer (K : Set G) : Set G)).ncard *
          (Nat.card K * Nat.card ↥(H ⊓ centralizer (K : Set G)) *
            (Nat.card X * Nat.card ↥(centralizer (X : Set G))))
      = (((H : Set G) * (centralizer (K : Set G) : Set G)).ncard *
            Nat.card ↥(H ⊓ centralizer (K : Set G))) *
          (Nat.card K * Nat.card X * Nat.card ↥(centralizer (X : Set G))) := by ring
    _ = (Nat.card H * Nat.card ↥(centralizer (K : Set G))) *
          (Nat.card K * Nat.card X * Nat.card ↥(centralizer (X : Set G))) := by rw [hK]
    _ = (Nat.card H * Nat.card ↥(centralizer (X : Set G))) *
          (Nat.card K * Nat.card X * Nat.card ↥(centralizer (K : Set G))) := by ring
    _ = (((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
            Nat.card ↥(H ⊓ centralizer (X : Set G))) *
          (Nat.card K * Nat.card X * Nat.card ↥(centralizer (K : Set G))) := by rw [← hX]
    _ = ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
          (Nat.card X * Nat.card ↥(H ⊓ centralizer (X : Set G)) *
            (Nat.card K * Nat.card ↥(centralizer (K : Set G)))) := by ring

variable [Finite G]

private lemma ncard_mul_centralizer_pos (H X : Subgroup G) :
    0 < ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨1, 1, H.one_mem, 1, (centralizer (X : Set G)).one_mem, one_mul 1⟩

/-- Cross-multiplied monotonicity of relative Chermak–Delgado measure ratios: for finite $G$ and
$K \le X \le H \le G$, $m_H(K) \cdot m_G(X) \le m_H(X) \cdot m_G(K)$. -/
theorem chermakDelgadoMeasure_subgroupOf_mul_le {K X H : Subgroup G}
    (hKX : K ≤ X) (hXH : X ≤ H) :
    (K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure ≤
      (X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure := by
  have hsub : (H : Set G) * (centralizer (X : Set G) : Set G) ⊆
      (H : Set G) * (centralizer (K : Set G) : Set G) :=
    Set.mul_subset_mul_left (centralizer_le hKX)
  have hle_ncard : ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard ≤
      ((H : Set G) * (centralizer (K : Set G) : Set G)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hmul_le : ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
        ((K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure) ≤
      ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
        ((X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure) := by
    calc ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
            ((K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure)
        ≤ ((H : Set G) * (centralizer (K : Set G) : Set G)).ncard *
            ((K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure) :=
          Nat.mul_le_mul_right _ hle_ncard
      _ = ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard *
            ((X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure) :=
          ncard_mul_centralizer_mul_measure_eq hKX hXH
  exact Nat.le_of_mul_le_mul_left hmul_le (ncard_mul_centralizer_pos H X)

/-- Equality characterization for relative Chermak–Delgado measure monotonicity: for finite $G$ and
$K \le X \le H \le G$, $m_H(K) \cdot m_G(X) = m_H(X) \cdot m_G(K)$ if and only if
$C_G(K) \subseteq H C_G(X)$. -/
theorem chermakDelgadoMeasure_subgroupOf_mul_eq_iff {K X H : Subgroup G}
    (hKX : K ≤ X) (hXH : X ≤ H) :
    (K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure =
        (X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure ↔
      (centralizer (K : Set G) : Set G) ⊆ (H : Set G) * (centralizer (X : Set G) : Set G) := by
  have hsub : (H : Set G) * (centralizer (X : Set G) : Set G) ⊆
      (H : Set G) * (centralizer (K : Set G) : Set G) :=
    Set.mul_subset_mul_left (centralizer_le hKX)
  have hident := ncard_mul_centralizer_mul_measure_eq hKX hXH
  have hpos_lhs : 0 < (K.subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure :=
    Nat.mul_pos (chermakDelgadoMeasure_pos _) (chermakDelgadoMeasure_pos _)
  have hpos_ncard : 0 < ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard :=
    ncard_mul_centralizer_pos H X
  constructor
  · intro heq
    rw [heq] at hident
    have hpos_rhs : 0 < (X.subgroupOf H).chermakDelgadoMeasure * K.chermakDelgadoMeasure :=
      heq ▸ hpos_lhs
    have hncard_eq : ((H : Set G) * (centralizer (K : Set G) : Set G)).ncard =
        ((H : Set G) * (centralizer (X : Set G) : Set G)).ncard :=
      Nat.eq_of_mul_eq_mul_right hpos_rhs hident
    have hset_eq : (H : Set G) * (centralizer (X : Set G) : Set G) =
        (H : Set G) * (centralizer (K : Set G) : Set G) :=
      Set.eq_of_subset_of_ncard_le hsub hncard_eq.le (Set.toFinite _)
    intro c hc
    rw [hset_eq]
    exact ⟨1, H.one_mem, c, hc, one_mul c⟩
  · intro hCK
    have hset_eq : (H : Set G) * (centralizer (X : Set G) : Set G) =
        (H : Set G) * (centralizer (K : Set G) : Set G) := by
      refine Set.Subset.antisymm hsub ?_
      rintro _ ⟨h, hh, c, hc, rfl⟩
      obtain ⟨h', hh', c', hc', rfl⟩ := Set.mem_mul.mp (hCK hc)
      exact ⟨h * h', H.mul_mem hh hh', c', hc', mul_assoc h h' c'⟩
    rw [hset_eq] at hident
    exact Nat.eq_of_mul_eq_mul_left (hset_eq ▸ hpos_ncard) hident

/-- Rational ratio form of relative Chermak–Delgado measure monotonicity: for finite $G$ and
$K \le X \le H \le G$, $m_H(K) / m_G(K) \le m_H(X) / m_G(X)$ in $\mathbb{Q}$. -/
theorem chermakDelgadoMeasure_subgroupOf_div_le {K X H : Subgroup G}
    (hKX : K ≤ X) (hXH : X ≤ H) :
    ((K.subgroupOf H).chermakDelgadoMeasure : ℚ) / K.chermakDelgadoMeasure ≤
      ((X.subgroupOf H).chermakDelgadoMeasure : ℚ) / X.chermakDelgadoMeasure := by
  have hK_pos : (0 : ℚ) < K.chermakDelgadoMeasure := Nat.cast_pos.mpr (chermakDelgadoMeasure_pos K)
  have hX_pos : (0 : ℚ) < X.chermakDelgadoMeasure := Nat.cast_pos.mpr (chermakDelgadoMeasure_pos X)
  rw [div_le_div_iff₀ hK_pos hX_pos]
  exact_mod_cast chermakDelgadoMeasure_subgroupOf_mul_le hKX hXH

/-- Rational ratio equality criterion for relative Chermak–Delgado measure monotonicity: for finite
$G$ and $K \le X \le H \le G$, $m_H(K) / m_G(K) = m_H(X) / m_G(X)$ in $\mathbb{Q}$ if and only if
$C_G(K) \subseteq H C_G(X)$. -/
theorem chermakDelgadoMeasure_subgroupOf_div_eq_iff {K X H : Subgroup G}
    (hKX : K ≤ X) (hXH : X ≤ H) :
    ((K.subgroupOf H).chermakDelgadoMeasure : ℚ) / K.chermakDelgadoMeasure =
        ((X.subgroupOf H).chermakDelgadoMeasure : ℚ) / X.chermakDelgadoMeasure ↔
      (centralizer (K : Set G) : Set G) ⊆ (H : Set G) * (centralizer (X : Set G) : Set G) := by
  have hK_ne : (K.chermakDelgadoMeasure : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (chermakDelgadoMeasure_pos K).ne'
  have hX_ne : (X.chermakDelgadoMeasure : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (chermakDelgadoMeasure_pos X).ne'
  rw [div_eq_div_iff hK_ne hX_ne, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj]
  exact chermakDelgadoMeasure_subgroupOf_mul_eq_iff hKX hXH

/-- If $X \le H \le G$ in a finite group $G$ satisfies $H C_G(X) = G$ and $X \in \mathcal{CD}(H)$,
then for every $Y \in \mathcal{CD}(G)$, both $X \sqcup Y \in \mathcal{CD}(G)$ and
$X \sqcap Y \in \mathcal{CD}(H)$, with $X Y = X \sqcup Y$ and
$C_G(X) C_G(Y) = C_G(X \sqcap Y)$. -/
theorem isChermakDelgado_sup_and_inf_of_mul_centralizer {X H : Subgroup G} (hXH : X ≤ H)
    (hG : (H : Set G) * (centralizer (X : Set G) : Set G) = Set.univ)
    (hX : (X.subgroupOf H).IsChermakDelgado) {Y : Subgroup G} (hY : Y.IsChermakDelgado) :
    (X ⊔ Y).IsChermakDelgado ∧ ((X ⊓ Y).subgroupOf H).IsChermakDelgado ∧
      (X : Set G) * (Y : Set G) = ((X ⊔ Y : Subgroup G) : Set G) ∧
      (centralizer (X : Set G) : Set G) * (centralizer (Y : Set G) : Set G) =
        (centralizer ((X ⊓ Y : Subgroup G) : Set G) : Set G) := by
  have hratio : ((X ⊓ Y).subgroupOf H).chermakDelgadoMeasure * X.chermakDelgadoMeasure =
      (X.subgroupOf H).chermakDelgadoMeasure * (X ⊓ Y).chermakDelgadoMeasure :=
    (chermakDelgadoMeasure_subgroupOf_mul_eq_iff inf_le_left hXH).mpr
      (hG.symm ▸ Set.subset_univ _)
  have hsub_le : ((X ⊓ Y).subgroupOf H).chermakDelgadoMeasure ≤
      (X.subgroupOf H).chermakDelgadoMeasure := by
    rw [isChermakDelgado_iff.mp hX]
    exact Group.chermakDelgadoMeasure_le_max _
  have hinf_le_X : (X ⊓ Y).chermakDelgadoMeasure ≤ X.chermakDelgadoMeasure := by
    refine Nat.le_of_mul_le_mul_left ?_ (chermakDelgadoMeasure_pos (X.subgroupOf H))
    rw [← hratio]
    exact Nat.mul_le_mul_right _ hsub_le
  have hsuper := chermakDelgadoMeasure_mul_le X Y
  have hY_le_sup : Y.chermakDelgadoMeasure ≤ (X ⊔ Y).chermakDelgadoMeasure := by
    refine Nat.le_of_mul_le_mul_left ?_ (chermakDelgadoMeasure_pos X)
    calc X.chermakDelgadoMeasure * Y.chermakDelgadoMeasure
        ≤ (X ⊔ Y).chermakDelgadoMeasure * (X ⊓ Y).chermakDelgadoMeasure := hsuper
      _ ≤ (X ⊔ Y).chermakDelgadoMeasure * X.chermakDelgadoMeasure :=
          Nat.mul_le_mul_left _ hinf_le_X
      _ = X.chermakDelgadoMeasure * (X ⊔ Y).chermakDelgadoMeasure := mul_comm _ _
  have hsup_cd : (X ⊔ Y).IsChermakDelgado := by
    rw [isChermakDelgado_iff]
    exact le_antisymm (Group.chermakDelgadoMeasure_le_max _)
      ((isChermakDelgado_iff.mp hY) ▸ hY_le_sup)
  have hsup_eq_Y : (X ⊔ Y).chermakDelgadoMeasure = Y.chermakDelgadoMeasure :=
    (isChermakDelgado_iff.mp hsup_cd).trans (isChermakDelgado_iff.mp hY).symm
  have hX_le_inf : X.chermakDelgadoMeasure ≤ (X ⊓ Y).chermakDelgadoMeasure := by
    refine Nat.le_of_mul_le_mul_right ?_ (chermakDelgadoMeasure_pos Y)
    calc X.chermakDelgadoMeasure * Y.chermakDelgadoMeasure
        ≤ (X ⊔ Y).chermakDelgadoMeasure * (X ⊓ Y).chermakDelgadoMeasure := hsuper
      _ = (X ⊓ Y).chermakDelgadoMeasure * Y.chermakDelgadoMeasure := by rw [hsup_eq_Y, mul_comm]
  have hinf_eq_X : (X ⊓ Y).chermakDelgadoMeasure = X.chermakDelgadoMeasure :=
    le_antisymm hinf_le_X hX_le_inf
  have hsuper_eq : X.chermakDelgadoMeasure * Y.chermakDelgadoMeasure =
      (X ⊔ Y).chermakDelgadoMeasure * (X ⊓ Y).chermakDelgadoMeasure := by
    rw [hsup_eq_Y, hinf_eq_X, mul_comm]
  obtain ⟨hXY_mul, hC_mul⟩ := (chermakDelgadoMeasure_mul_eq_iff X Y).mp hsuper_eq
  have hinf_cd : ((X ⊓ Y).subgroupOf H).IsChermakDelgado := by
    rw [isChermakDelgado_iff, ← isChermakDelgado_iff.mp hX]
    rw [hinf_eq_X] at hratio
    exact Nat.eq_of_mul_eq_mul_right (chermakDelgadoMeasure_pos X) hratio
  exact ⟨hsup_cd, hinf_cd, hXY_mul, hC_mul⟩

end RelativeMeasureComparison

/-! ### 3. Main Central-Product Theorem and Maximum-Measure Formula -/

section CentralProductTheorem

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G}

private lemma le_centralizer_min_left (hAB : A.IsCentralProduct B) :
    Group.chermakDelgadoMax G ≤
      (Group.chermakDelgadoMax A).map A.subtype ⊔ B := by
  let BA : Subgroup G := (Group.chermakDelgadoMin A).map A.subtype
  have hBA_le : BA ≤ A := map_subtype_le_self _
  have hBA_sub : BA.subgroupOf A = Group.chermakDelgadoMin A := subgroupOf_map_subtype_eq _
  have hBA_cd : (BA.subgroupOf A).IsChermakDelgado :=
    hBA_sub.symm ▸ Group.isChermakDelgado_chermakDelgadoMin A
  have hAn := isChermakDelgado_sup_and_inf_of_mul_centralizer hBA_le
    (hAB.mul_centralizer_eq_univ_of_le_left hBA_le) hBA_cd
    (Group.isChermakDelgado_chermakDelgadoMin G)
  have hBA_le_BG : BA ≤ Group.chermakDelgadoMin G := by
    have hmin_le : Group.chermakDelgadoMin A ≤ (BA ⊓ Group.chermakDelgadoMin G).subgroupOf A :=
      Group.chermakDelgadoMin_le hAn.2.1
    intro x hx
    have hxA : x ∈ A := hBA_le hx
    have hx_sub : (⟨x, hxA⟩ : A) ∈ Group.chermakDelgadoMin A := by
      rw [← hBA_sub]; exact hx
    exact (hmin_le hx_sub).2
  have hinf_eq : BA ⊓ Group.chermakDelgadoMin G = BA := inf_eq_left.mpr hBA_le_BG
  have hcent_mul := hAn.2.2.2
  rw [hinf_eq, ← Group.chermakDelgadoMax_eq_centralizer_min G] at hcent_mul
  have hTG_le_cent : Group.chermakDelgadoMax G ≤ centralizer (BA : Set G) := by
    intro g hg
    have hmem : g ∈ (centralizer (BA : Set G) : Set G) * (Group.chermakDelgadoMax G : Set G) :=
      ⟨1, (centralizer (BA : Set G)).one_mem, g, hg, one_mul g⟩
    rwa [hcent_mul] at hmem
  have hcent_eq : centralizer (BA : Set G) = (Group.chermakDelgadoMax A).map A.subtype ⊔ B := by
    rw [hAB.centralizer_eq_sup_of_le_left hBA_le, ← map_centralizer_subgroupOf hBA_le, hBA_sub,
      ← Group.chermakDelgadoMax_eq_centralizer_min A]
  rwa [hcent_eq] at hTG_le_cent

/-- In a finite internal central product $G = AB$, the greatest Chermak–Delgado subgroup splits as
$M(G) = M(A) \sqcup M(B)$ (via subtype inclusions). -/
theorem IsCentralProduct.chermakDelgadoMax_eq (hAB : A.IsCentralProduct B) :
    Group.chermakDelgadoMax G =
      (Group.chermakDelgadoMax A).map A.subtype ⊔ (Group.chermakDelgadoMax B).map B.subtype := by
  let TA : Subgroup G := (Group.chermakDelgadoMax A).map A.subtype
  let TB : Subgroup G := (Group.chermakDelgadoMax B).map B.subtype
  have hTA_le : TA ≤ A := map_subtype_le_self _
  have hTB_le : TB ≤ B := map_subtype_le_self _
  have hTA_le_TG : TA ≤ Group.chermakDelgadoMax G := by
    have hTA_cd : (TA.subgroupOf A).IsChermakDelgado :=
      (subgroupOf_map_subtype_eq (Group.chermakDelgadoMax A)).symm ▸
        Group.isChermakDelgado_chermakDelgadoMax A
    have hsup_cd := (isChermakDelgado_sup_and_inf_of_mul_centralizer hTA_le
      (hAB.mul_centralizer_eq_univ_of_le_left hTA_le) hTA_cd
      (Group.isChermakDelgado_chermakDelgadoMax G)).1
    exact le_sup_left.trans (Group.le_chermakDelgadoMax hsup_cd)
  have hTB_le_TG : TB ≤ Group.chermakDelgadoMax G := by
    have hTB_cd : (TB.subgroupOf B).IsChermakDelgado :=
      (subgroupOf_map_subtype_eq (Group.chermakDelgadoMax B)).symm ▸
        Group.isChermakDelgado_chermakDelgadoMax B
    have hsup_cd := (isChermakDelgado_sup_and_inf_of_mul_centralizer hTB_le
      (hAB.mul_centralizer_eq_univ_of_le_right hTB_le) hTB_cd
      (Group.isChermakDelgado_chermakDelgadoMax G)).1
    exact le_sup_left.trans (Group.le_chermakDelgadoMax hsup_cd)
  refine le_antisymm ?_ (sup_le hTA_le_TG hTB_le_TG)
  have h1 : Group.chermakDelgadoMax G ≤ TA ⊔ B := le_centralizer_min_left hAB
  have h2 : Group.chermakDelgadoMax G ≤ A ⊔ TB := by
    rw [sup_comm]
    exact le_centralizer_min_left hAB.symm
  have hinf_TA : A ⊓ B ≤ TA :=
    inf_le_map_of_isChermakDelgado_left hAB (Group.isChermakDelgado_chermakDelgadoMax A)
  intro g hg
  have hg1 : g ∈ (TA : Set G) * (B : Set G) := by
    rw [hAB.coe_mul_eq_sup_of_le hTA_le le_rfl]
    exact h1 hg
  have hg2 : g ∈ (A : Set G) * (TB : Set G) := by
    rw [hAB.coe_mul_eq_sup_of_le le_rfl hTB_le]
    exact h2 hg
  obtain ⟨a₂, ha₂, b₂, hb₂, hEq₁⟩ := Set.mem_mul.mp hg1
  obtain ⟨a₁, ha₁, b₁, hb₁, hEq₂⟩ := Set.mem_mul.mp hg2
  have hmul : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
      _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [hEq₂, ← hEq₁]
      _ = b₂ * b₁⁻¹ := by group
  have hz_inf : a₂⁻¹ * a₁ ∈ A ⊓ B :=
    ⟨A.mul_mem (A.inv_mem (hTA_le ha₂)) ha₁, hmul ▸ B.mul_mem hb₂ (B.inv_mem (hTB_le hb₁))⟩
  have ha₁_TA : a₁ ∈ TA := by
    have hmul_eq : a₂ * (a₂⁻¹ * a₁) = a₁ := by group
    exact hmul_eq ▸ TA.mul_mem ha₂ (hinf_TA hz_inf)
  exact hEq₂ ▸ mul_mem_sup ha₁_TA hb₁

/-- Set-product form of `IsCentralProduct.chermakDelgadoMax_eq`. -/
theorem IsCentralProduct.coe_chermakDelgadoMax_eq_mul (hAB : A.IsCentralProduct B) :
    (Group.chermakDelgadoMax G : Set G) =
      ((Group.chermakDelgadoMax A).map A.subtype : Set G) *
        ((Group.chermakDelgadoMax B).map B.subtype : Set G) := by
  rw [IsCentralProduct.chermakDelgadoMax_eq hAB,
    hAB.coe_mul_eq_sup_of_le (map_subtype_le_self _) (map_subtype_le_self _)]

/-- In a finite internal central product $G = AB$, the least Chermak–Delgado subgroup splits as
$L(G) = L(A) \sqcup L(B)$ (via subtype inclusions). -/
theorem IsCentralProduct.chermakDelgadoMin_eq (hAB : A.IsCentralProduct B) :
    Group.chermakDelgadoMin G =
      (Group.chermakDelgadoMin A).map A.subtype ⊔ (Group.chermakDelgadoMin B).map B.subtype := by
  rw [Group.chermakDelgadoMin_eq_centralizer_max G, IsCentralProduct.chermakDelgadoMax_eq hAB,
    hAB.centralizer_sup_of_le (map_subtype_le_self _) (map_subtype_le_self _),
    ← map_centralizer_subgroupOf (map_subtype_le_self _),
    ← map_centralizer_subgroupOf (map_subtype_le_self _),
    subgroupOf_map_subtype_eq _, subgroupOf_map_subtype_eq _,
    ← Group.chermakDelgadoMin_eq_centralizer_max A,
    ← Group.chermakDelgadoMin_eq_centralizer_max B]

/-- Set-product form of `IsCentralProduct.chermakDelgadoMin_eq`. -/
theorem IsCentralProduct.coe_chermakDelgadoMin_eq_mul (hAB : A.IsCentralProduct B) :
    (Group.chermakDelgadoMin G : Set G) =
      ((Group.chermakDelgadoMin A).map A.subtype : Set G) *
        ((Group.chermakDelgadoMin B).map B.subtype : Set G) := by
  rw [IsCentralProduct.chermakDelgadoMin_eq hAB,
    hAB.coe_mul_eq_sup_of_le (map_subtype_le_self _) (map_subtype_le_self _)]

private lemma chermakDelgado_max_witness (hAB : A.IsCentralProduct B) :
    ((Group.chermakDelgadoMax A).map A.subtype ⊔
      (Group.chermakDelgadoMax B).map B.subtype).IsChermakDelgado :=
  IsCentralProduct.chermakDelgadoMax_eq hAB ▸ Group.isChermakDelgado_chermakDelgadoMax G

/-- In a finite internal central product $G = AB$, the join of any $X \in \mathcal{CD}(A)$ and
$Y \in \mathcal{CD}(B)$ (embedded via subtype maps) belongs to $\mathcal{CD}(G)$. -/
theorem IsCentralProduct.isChermakDelgado_sup_map (hAB : A.IsCentralProduct B)
    {X : Subgroup A} {Y : Subgroup B} (hX : X.IsChermakDelgado) (hY : Y.IsChermakDelgado) :
    (X.map A.subtype ⊔ Y.map B.subtype).IsChermakDelgado :=
  (IsCentralProduct.chermakDelgado_of_exists_sup hAB (map_subtype_le_self _)
    (map_subtype_le_self _) (chermakDelgado_max_witness hAB)).2.2.2.1 X Y hX hY

/-- Subgroup-of form of `IsCentralProduct.isChermakDelgado_sup_map`: if $H \le A$,
$K \le B$, $H \in \mathcal{CD}(A)$, and $K \in \mathcal{CD}(B)$, then
$H \sqcup K \in \mathcal{CD}(G)$. -/
theorem IsCentralProduct.isChermakDelgado_sup_of_subgroupOf (hAB : A.IsCentralProduct B)
    {H K : Subgroup G} (hHA : H ≤ A) (hKB : K ≤ B)
    (hH : (H.subgroupOf A).IsChermakDelgado) (hK : (K.subgroupOf B).IsChermakDelgado) :
    (H ⊔ K).IsChermakDelgado := by
  have h := IsCentralProduct.isChermakDelgado_sup_map hAB hH hK
  rwa [map_subtype_subgroupOf_eq hHA, map_subtype_subgroupOf_eq hKB] at h

/-- Set-level containment $\mathcal{CD}(A) \cdot \mathcal{CD}(B) \subseteq \mathcal{CD}(G)$ for a
finite internal central product $G = AB$. -/
theorem IsCentralProduct.chermakDelgado_mul_subset (hAB : A.IsCentralProduct B) :
    {U : Subgroup G | ∃ (X : Subgroup A) (Y : Subgroup B),
        X.IsChermakDelgado ∧ Y.IsChermakDelgado ∧
          (U : Set G) = (X.map A.subtype : Set G) * (Y.map B.subtype : Set G)} ⊆
      {U : Subgroup G | U.IsChermakDelgado} := by
  rintro U ⟨X, Y, hX, hY, hU⟩
  have hUeq : U = X.map A.subtype ⊔ Y.map B.subtype :=
    SetLike.coe_injective (hU.trans
      (hAB.coe_mul_eq_sup_of_le (map_subtype_le_self X) (map_subtype_le_self Y)))
  exact hUeq ▸ IsCentralProduct.isChermakDelgado_sup_map hAB hX hY

/-- Maximum Chermak–Delgado measure identity for a finite internal central product $G = AB$:
$m^*(G) \cdot \lvert A \sqcap B \rvert^2 = m^*(A) \cdot m^*(B)$. -/
theorem IsCentralProduct.maxChermakDelgadoMeasure_mul_sq (hAB : A.IsCentralProduct B) :
    Group.maxChermakDelgadoMeasure G * (Nat.card ↥(A ⊓ B)) ^ 2 =
      Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B :=
  (IsCentralProduct.chermakDelgado_of_exists_sup hAB (map_subtype_le_self _)
    (map_subtype_le_self _) (chermakDelgado_max_witness hAB)).1

/-- Divisibility $\lvert A \sqcap B \rvert^2 \mid m^*(A) \cdot m^*(B)$ for a finite internal
central product $G = AB$. -/
theorem IsCentralProduct.card_inf_sq_dvd_maxChermakDelgadoMeasure_mul
    (hAB : A.IsCentralProduct B) :
    (Nat.card ↥(A ⊓ B)) ^ 2 ∣
      Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B :=
  (IsCentralProduct.chermakDelgado_of_exists_sup hAB (map_subtype_le_self _)
    (map_subtype_le_self _) (chermakDelgado_max_witness hAB)).2.1

/-- Natural-number division form of the maximum Chermak–Delgado measure of a finite internal
central product $G = AB$: $m^*(G) = (m^*(A) \cdot m^*(B)) / \lvert A \sqcap B \rvert^2$. -/
theorem IsCentralProduct.maxChermakDelgadoMeasure_eq_div (hAB : A.IsCentralProduct B) :
    Group.maxChermakDelgadoMeasure G =
      (Group.maxChermakDelgadoMeasure A * Group.maxChermakDelgadoMeasure B) /
        (Nat.card ↥(A ⊓ B)) ^ 2 :=
  (IsCentralProduct.chermakDelgado_of_exists_sup hAB (map_subtype_le_self _)
    (map_subtype_le_self _) (chermakDelgado_max_witness hAB)).2.2.1

/-- Rational form of the maximum Chermak–Delgado measure of a finite internal central product
$G = AB$: $m^*(G) = (m^*(A) \cdot m^*(B)) / \lvert A \sqcap B \rvert^2$ in $\mathbb{Q}$. -/
theorem IsCentralProduct.maxChermakDelgadoMeasure_rat_eq (hAB : A.IsCentralProduct B) :
    (Group.maxChermakDelgadoMeasure G : ℚ) =
      ((Group.maxChermakDelgadoMeasure A : ℚ) * Group.maxChermakDelgadoMeasure B) /
        (Nat.card ↥(A ⊓ B) : ℚ) ^ 2 := by
  have hne : ((Nat.card ↥(A ⊓ B) : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.card_pos (α := ↥(A ⊓ B))).ne')
  rw [eq_div_iff hne]
  exact_mod_cast IsCentralProduct.maxChermakDelgadoMeasure_mul_sq hAB

end CentralProductTheorem

/-! ### 4. Direct Products, Factorization Uniqueness, Projections, and Applications -/

section DirectProductEquality

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G}

/-- In a finite internal direct product (internal central product with $A \sqcap B = \bot$),
a subgroup $U \le G$ belongs to $\mathcal{CD}(G)$ if and only if $U = X \sqcup Y$ for some
$X \in \mathcal{CD}(A)$ and $Y \in \mathcal{CD}(B)$. -/
theorem IsCentralProduct.isChermakDelgado_iff_of_disjoint (hAB : A.IsCentralProduct B)
    (hdisj : A ⊓ B = ⊥) (U : Subgroup G) :
    U.IsChermakDelgado ↔
      ∃ (X : Subgroup A) (Y : Subgroup B),
        X.IsChermakDelgado ∧ Y.IsChermakDelgado ∧ U = X.map A.subtype ⊔ Y.map B.subtype := by
  let e : A × B ≃* G := hAB.internalDirectProductMulEquiv hdisj
  rw [← isChermakDelgado_map_equiv_iff e.symm U, isChermakDelgado_prod_iff]
  refine exists₂_congr fun X Y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← hAB.map_prod_internalDirectProductMulEquiv hdisj X Y]
  constructor
  · intro h
    have h' := congrArg (Subgroup.map e.toMonoidHom) h
    rw [map_map] at h'
    have hcomp : e.toMonoidHom.comp (e.symm : G →* A × B) = MonoidHom.id G := by
      ext g; exact e.apply_symm_apply g
    rwa [hcomp, map_id] at h'
  · intro h
    rw [h, map_map]
    have hcomp : (e.symm : G →* A × B).comp e.toMonoidHom = MonoidHom.id (A × B) :=
      MonoidHom.ext fun p ↦ e.symm_apply_apply p
    rw [hcomp, map_id]

end DirectProductEquality

section ProductFactorization

variable {G : Type*} [Group G] {A B H₁ H₂ K₁ K₂ : Subgroup G}

/-- In an arbitrary group $G$, if $H_1 \le A$, $A \sqcap B \le H_2 \le A$, $K_1 \le B$,
$A \sqcap B \le K_2 \le B$, and $H_1 K_1 \subseteq H_2 K_2$, then $H_1 \le H_2$ and
$K_1 \le K_2$. -/
theorem le_and_le_of_mul_subset_of_inf_le (hH₁A : H₁ ≤ A) (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A)
    (hK₁B : K₁ ≤ B) (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B)
    (hsub : (H₁ : Set G) * (K₁ : Set G) ⊆ (H₂ : Set G) * (K₂ : Set G)) :
    H₁ ≤ H₂ ∧ K₁ ≤ K₂ := by
  constructor
  · intro h₁ hh₁
    obtain ⟨h₂, hh₂, k₂, hk₂, hEq⟩ :=
      Set.mem_mul.mp (hsub ⟨h₁, hh₁, 1, K₁.one_mem, mul_one h₁⟩)
    have hk₂_eq : k₂ = h₂⁻¹ * h₁ := by
      calc k₂ = h₂⁻¹ * (h₂ * k₂) := by group
        _ = h₂⁻¹ * h₁ := by rw [hEq]
    have hk₂_inf : k₂ ∈ A ⊓ B :=
      ⟨hk₂_eq ▸ A.mul_mem (A.inv_mem (hH₂A hh₂)) (hH₁A hh₁), hK₂B hk₂⟩
    exact hEq ▸ H₂.mul_mem hh₂ (hinfH₂ hk₂_inf)
  · intro k₁ hk₁
    obtain ⟨h₂, hh₂, k₂, hk₂, hEq⟩ :=
      Set.mem_mul.mp (hsub ⟨1, H₁.one_mem, k₁, hk₁, one_mul k₁⟩)
    have hh₂_eq : h₂ = k₁ * k₂⁻¹ := by
      calc h₂ = (h₂ * k₂) * k₂⁻¹ := by group
        _ = k₁ * k₂⁻¹ := by rw [hEq]
    have hh₂_inf : h₂ ∈ A ⊓ B :=
      ⟨hH₂A hh₂, hh₂_eq ▸ B.mul_mem (hK₁B hk₁) (B.inv_mem (hK₂B hk₂))⟩
    exact hEq ▸ K₂.mul_mem (hinfK₂ hh₂_inf) hk₂

/-- In an arbitrary group $G$, if $A \sqcap B \le H_1, H_2 \le A$, $A \sqcap B \le K_1, K_2 \le B$,
and $H_1 K_1 = H_2 K_2$, then $H_1 = H_2$ and $K_1 = K_2$. -/
theorem eq_and_eq_of_mul_eq_of_inf_le (hinfH₁ : A ⊓ B ≤ H₁) (hH₁A : H₁ ≤ A)
    (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A) (hinfK₁ : A ⊓ B ≤ K₁) (hK₁B : K₁ ≤ B)
    (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B)
    (heq : (H₁ : Set G) * (K₁ : Set G) = (H₂ : Set G) * (K₂ : Set G)) :
    H₁ = H₂ ∧ K₁ = K₂ := by
  obtain ⟨hH₁₂, hK₁₂⟩ :=
    le_and_le_of_mul_subset_of_inf_le hH₁A hinfH₂ hH₂A hK₁B hinfK₂ hK₂B heq.subset
  obtain ⟨hH₂₁, hK₂₁⟩ :=
    le_and_le_of_mul_subset_of_inf_le hH₂A hinfH₁ hH₁A hK₂B hinfK₁ hK₁B heq.symm.subset
  exact ⟨le_antisymm hH₁₂ hH₂₁, le_antisymm hK₁₂ hK₂₁⟩

/-- Join-order reflection in an internal central product $G = AB$: if $H_1 \le A$,
$A \sqcap B \le H_2 \le A$, $K_1 \le B$, $A \sqcap B \le K_2 \le B$, and
$H_1 \sqcup K_1 \le H_2 \sqcup K_2$, then $H_1 \le H_2$ and $K_1 \le K_2$. -/
theorem IsCentralProduct.le_and_le_of_sup_le (hAB : A.IsCentralProduct B)
    (hH₁A : H₁ ≤ A) (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A)
    (hK₁B : K₁ ≤ B) (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B)
    (hle : H₁ ⊔ K₁ ≤ H₂ ⊔ K₂) : H₁ ≤ H₂ ∧ K₁ ≤ K₂ := by
  have hsub : (H₁ : Set G) * (K₁ : Set G) ⊆ (H₂ : Set G) * (K₂ : Set G) := by
    rw [hAB.coe_mul_eq_sup_of_le hH₁A hK₁B, hAB.coe_mul_eq_sup_of_le hH₂A hK₂B]
    exact hle
  exact le_and_le_of_mul_subset_of_inf_le hH₁A hinfH₂ hH₂A hK₁B hinfK₂ hK₂B hsub

/-- Uniqueness of join factorizations in an internal central product $G = AB$: if
$A \sqcap B \le H_1, H_2 \le A$, $A \sqcap B \le K_1, K_2 \le B$, and
$H_1 \sqcup K_1 = H_2 \sqcup K_2$, then $H_1 = H_2$ and $K_1 = K_2$. -/
theorem IsCentralProduct.eq_and_eq_of_sup_eq (hAB : A.IsCentralProduct B)
    (hinfH₁ : A ⊓ B ≤ H₁) (hH₁A : H₁ ≤ A) (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A)
    (hinfK₁ : A ⊓ B ≤ K₁) (hK₁B : K₁ ≤ B) (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B)
    (heq : H₁ ⊔ K₁ = H₂ ⊔ K₂) : H₁ = H₂ ∧ K₁ = K₂ := by
  have hmul : (H₁ : Set G) * (K₁ : Set G) = (H₂ : Set G) * (K₂ : Set G) := by
    rw [hAB.coe_mul_eq_sup_of_le hH₁A hK₁B, hAB.coe_mul_eq_sup_of_le hH₂A hK₂B, heq]
  exact eq_and_eq_of_mul_eq_of_inf_le hinfH₁ hH₁A hinfH₂ hH₂A hinfK₁ hK₁B hinfK₂ hK₂B hmul

/-- Left strict-order monotonicity of joins in an internal central product $G = AB$: if
$A \sqcap B \le H_1 < H_2 \le A$ and $A \sqcap B \le K \le B$, then
$H_1 \sqcup K < H_2 \sqcup K$. -/
theorem IsCentralProduct.sup_lt_sup_left (hAB : A.IsCentralProduct B) {K : Subgroup G}
    (hinfH₁ : A ⊓ B ≤ H₁) (hH₂A : H₂ ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B)
    (hlt : H₁ < H₂) : H₁ ⊔ K < H₂ ⊔ K :=
  lt_of_le_of_ne (sup_le_sup_right hlt.le K) fun heq ↦
    hlt.not_ge
      (IsCentralProduct.le_and_le_of_sup_le hAB hH₂A hinfH₁ (hlt.le.trans hH₂A)
        hKB hinfK hKB heq.ge).1

/-- Right strict-order monotonicity of joins in an internal central product $G = AB$: if
$A \sqcap B \le H \le A$ and $A \sqcap B \le K_1 < K_2 \le B$, then
$H \sqcup K_1 < H \sqcup K_2$. -/
theorem IsCentralProduct.sup_lt_sup_right (hAB : A.IsCentralProduct B) {H : Subgroup G}
    (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK₁ : A ⊓ B ≤ K₁) (hK₂B : K₂ ≤ B)
    (hlt : K₁ < K₂) : H ⊔ K₁ < H ⊔ K₂ := by
  rw [sup_comm H K₁, sup_comm H K₂]
  exact IsCentralProduct.sup_lt_sup_left hAB.symm (inf_comm (a := A) (b := B) ▸ hinfK₁) hK₂B
    (inf_comm (a := A) (b := B) ▸ hinfH) hHA hlt

/-- Left strict-order reflection of joins in an internal central product $G = AB$: if
$H_1 \le A$, $A \sqcap B \le H_2 \le A$, $A \sqcap B \le K \le B$, and
$H_1 \sqcup K < H_2 \sqcup K$, then $H_1 < H_2$. -/
theorem IsCentralProduct.lt_of_sup_lt_left (hAB : A.IsCentralProduct B) {K : Subgroup G}
    (hH₁A : H₁ ≤ A) (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B)
    (hlt : H₁ ⊔ K < H₂ ⊔ K) : H₁ < H₂ :=
  lt_of_le_of_ne
    (IsCentralProduct.le_and_le_of_sup_le hAB hH₁A hinfH₂ hH₂A hKB hinfK hKB hlt.le).1
    fun heq ↦ hlt.ne (congrArg (· ⊔ K) heq)

/-- Right strict-order reflection of joins in an internal central product $G = AB$: if
$A \sqcap B \le H \le A$, $K_1 \le B$, $A \sqcap B \le K_2 \le B$, and
$H \sqcup K_1 < H \sqcup K_2$, then $K_1 < K_2$. -/
theorem IsCentralProduct.lt_of_sup_lt_right (hAB : A.IsCentralProduct B) {H : Subgroup G}
    (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hK₁B : K₁ ≤ B) (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B)
    (hlt : H ⊔ K₁ < H ⊔ K₂) : K₁ < K₂ := by
  rw [sup_comm H K₁, sup_comm H K₂] at hlt
  exact IsCentralProduct.lt_of_sup_lt_left hAB.symm hK₁B (inf_comm (a := A) (b := B) ▸ hinfK₂)
    hK₂B (inf_comm (a := A) (b := B) ▸ hinfH) hHA hlt

/-- Left strict-order equivalence for joins in an internal central product $G = AB$. -/
theorem IsCentralProduct.sup_lt_sup_iff_left (hAB : A.IsCentralProduct B) {K : Subgroup G}
    (hinfH₁ : A ⊓ B ≤ H₁) (hH₁A : H₁ ≤ A) (hinfH₂ : A ⊓ B ≤ H₂) (hH₂A : H₂ ≤ A)
    (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B) : H₁ ⊔ K < H₂ ⊔ K ↔ H₁ < H₂ :=
  ⟨IsCentralProduct.lt_of_sup_lt_left hAB hH₁A hinfH₂ hH₂A hinfK hKB,
    IsCentralProduct.sup_lt_sup_left hAB hinfH₁ hH₂A hinfK hKB⟩

/-- Right strict-order equivalence for joins in an internal central product $G = AB$. -/
theorem IsCentralProduct.sup_lt_sup_iff_right (hAB : A.IsCentralProduct B) {H : Subgroup G}
    (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK₁ : A ⊓ B ≤ K₁) (hK₁B : K₁ ≤ B)
    (hinfK₂ : A ⊓ B ≤ K₂) (hK₂B : K₂ ≤ B) : H ⊔ K₁ < H ⊔ K₂ ↔ K₁ < K₂ :=
  ⟨IsCentralProduct.lt_of_sup_lt_right hAB hinfH hHA hK₁B hinfK₂ hK₂B,
    IsCentralProduct.sup_lt_sup_right hAB hinfH hHA hinfK₁ hK₂B⟩

end ProductFactorization

section CentralProductProjections

variable {G : Type*} [Group G] {A B : Subgroup G}

private lemma centralProduct_mul_mul (hAB : A.IsCentralProduct B) {a₁ a₂ b₁ b₂ : G}
    (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) :
    (a₁ * a₂) * (b₁ * b₂) = (a₁ * b₁) * (a₂ * b₂) := by
  have hcomm : b₁ * a₂ = a₂ * b₁ := (hAB.commute ha₂ hb₁).symm.eq
  calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
    _ = a₁ * (b₁ * a₂) * b₂ := by rw [← hcomm]
    _ = (a₁ * b₁) * (a₂ * b₂) := by group

/-- The left projection subgroup $\pi_A(U) = \{ a \in A \mid \exists b \in B,\, a b \in U \}$ of a
subgroup $U \le G$ relative to an internal central product $G = AB$. -/
def centralProductProjLeft (hAB : A.IsCentralProduct B) (U : Subgroup G) : Subgroup G where
  carrier := {a : G | a ∈ A ∧ ∃ b ∈ B, a * b ∈ U}
  one_mem' := ⟨A.one_mem, 1, B.one_mem, by simp⟩
  mul_mem' := by
    rintro a₁ a₂ ⟨ha₁, b₁, hb₁, hab₁⟩ ⟨ha₂, b₂, hb₂, hab₂⟩
    exact ⟨A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂,
      (centralProduct_mul_mul hAB ha₂ hb₁).symm ▸ U.mul_mem hab₁ hab₂⟩
  inv_mem' := by
    rintro a ⟨ha, b, hb, hab⟩
    refine ⟨A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    rw [← (hAB.commute (A.inv_mem ha) (B.inv_mem hb)).symm.eq, ← mul_inv_rev]
    exact U.inv_mem hab

/-- Definitional carrier expansion of `centralProductProjLeft`. -/
theorem centralProductProjLeft_def (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    (centralProductProjLeft hAB U : Set G) = {a : G | a ∈ A ∧ ∃ b ∈ B, a * b ∈ U} := rfl

/-- Membership characterization for `centralProductProjLeft`. -/
@[simp, grind =]
theorem mem_centralProductProjLeft_iff (hAB : A.IsCentralProduct B) (U : Subgroup G) {a : G} :
    a ∈ centralProductProjLeft hAB U ↔ a ∈ A ∧ ∃ b ∈ B, a * b ∈ U := Iff.rfl

/-- Characterization of `centralProductProjLeft hAB U` as $A \sqcap (U \sqcup B)$. -/
theorem centralProductProjLeft_eq_inf_sup (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    centralProductProjLeft hAB U = A ⊓ (U ⊔ B) := by
  have : B.Normal := hAB.normal_right
  ext a
  rw [mem_centralProductProjLeft_iff, mem_inf]
  refine and_congr_right fun _ ↦ ?_
  have hnorm : U ≤ normalizer (B : Set G) := fun u _ ↦ normalizer_eq_top_iff.mpr this ▸ mem_top u
  have hmul : (U : Set G) * (B : Set G) = ((U ⊔ B : Subgroup G) : Set G) :=
    (coe_mul_of_left_le_normalizer_right U B hnorm).symm
  rw [← SetLike.mem_coe, ← hmul, Set.mem_mul]
  exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨a * b, hab, b⁻¹, B.inv_mem hb, by group⟩,
    fun ⟨u, hu, b, hb, hEq⟩ ↦ ⟨b⁻¹, B.inv_mem hb, by rw [← hEq]; simpa using hu⟩⟩

/-- The intersection $A \sqcap B$ is contained in `centralProductProjLeft hAB U`. -/
theorem inf_le_centralProductProjLeft (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    A ⊓ B ≤ centralProductProjLeft hAB U :=
  fun z ⟨hzA, hzB⟩ ↦ ⟨hzA, z⁻¹, B.inv_mem hzB, by simp⟩

/-- `centralProductProjLeft hAB U` is contained in the left factor $A$. -/
theorem centralProductProjLeft_le (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    centralProductProjLeft hAB U ≤ A :=
  fun _ ha ↦ ha.1

/-- The right projection subgroup $\pi_B(U) = \{ b \in B \mid \exists a \in A,\, a b \in U \}$ of a
subgroup $U \le G$ relative to an internal central product $G = AB$. -/
def centralProductProjRight (hAB : A.IsCentralProduct B) (U : Subgroup G) : Subgroup G where
  carrier := {b : G | b ∈ B ∧ ∃ a ∈ A, a * b ∈ U}
  one_mem' := ⟨B.one_mem, 1, A.one_mem, by simp⟩
  mul_mem' := by
    rintro b₁ b₂ ⟨hb₁, a₁, ha₁, hab₁⟩ ⟨hb₂, a₂, ha₂, hab₂⟩
    exact ⟨B.mul_mem hb₁ hb₂, a₁ * a₂, A.mul_mem ha₁ ha₂,
      (centralProduct_mul_mul hAB ha₂ hb₁).symm ▸ U.mul_mem hab₁ hab₂⟩
  inv_mem' := by
    rintro b ⟨hb, a, ha, hab⟩
    refine ⟨B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    rw [← (hAB.commute (A.inv_mem ha) (B.inv_mem hb)).symm.eq, ← mul_inv_rev]
    exact U.inv_mem hab

/-- Definitional carrier expansion of `centralProductProjRight`. -/
theorem centralProductProjRight_def (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    (centralProductProjRight hAB U : Set G) = {b : G | b ∈ B ∧ ∃ a ∈ A, a * b ∈ U} := rfl

/-- Membership characterization for `centralProductProjRight`. -/
@[simp, grind =]
theorem mem_centralProductProjRight_iff (hAB : A.IsCentralProduct B) (U : Subgroup G) {b : G} :
    b ∈ centralProductProjRight hAB U ↔ b ∈ B ∧ ∃ a ∈ A, a * b ∈ U := Iff.rfl

/-- Symmetry between the right and left central-product projections:
$\pi_B(U)$ for $G = AB$ coincides with $\pi_B(U)$ for the swapped central product $G = BA$. -/
theorem centralProductProjRight_eq_left_symm (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    centralProductProjRight hAB U = centralProductProjLeft hAB.symm U := by
  ext b
  rw [mem_centralProductProjRight_iff, mem_centralProductProjLeft_iff]
  refine and_congr_right fun hb ↦ exists_congr fun a ↦ and_congr_right fun ha ↦ ?_
  rw [(hAB.commute ha hb).eq]

/-- Characterization of `centralProductProjRight hAB U` as $B \sqcap (U \sqcup A)$. -/
theorem centralProductProjRight_eq_inf_sup (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    centralProductProjRight hAB U = B ⊓ (U ⊔ A) := by
  rw [centralProductProjRight_eq_left_symm, centralProductProjLeft_eq_inf_sup]

/-- The intersection $A \sqcap B$ is contained in `centralProductProjRight hAB U`. -/
theorem inf_le_centralProductProjRight (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    A ⊓ B ≤ centralProductProjRight hAB U := by
  rw [centralProductProjRight_eq_left_symm, inf_comm]
  exact inf_le_centralProductProjLeft hAB.symm U

/-- `centralProductProjRight hAB U` is contained in the right factor $B$. -/
theorem centralProductProjRight_le (hAB : A.IsCentralProduct B) (U : Subgroup G) :
    centralProductProjRight hAB U ≤ B :=
  fun _ hb ↦ hb.1

/-- In an internal central product $G = AB$, if $K \le B$, $A \sqcap B \le U$, and
$K \le U \le A \sqcup K$, then $U = \pi_A(U) \sqcup K$. -/
theorem IsCentralProduct.eq_centralProductProjLeft_sup (hAB : A.IsCentralProduct B)
    {K U : Subgroup G} (hKB : K ≤ B) (hinfU : A ⊓ B ≤ U) (hKU : K ≤ U) (hUAK : U ≤ A ⊔ K) :
    U = centralProductProjLeft hAB U ⊔ K := by
  have hpi_le_U : centralProductProjLeft hAB U ≤ U := by
    rintro a ⟨ha, b, hb, hab⟩
    have hab' : a * b ∈ (A : Set G) * (K : Set G) := by
      rw [hAB.coe_mul_eq_sup_of_le le_rfl hKB]
      exact hUAK hab
    obtain ⟨a', ha', k, hk, hEq⟩ := Set.mem_mul.mp hab'
    have hz_eq : a⁻¹ * a' = b * k⁻¹ := by
      calc a⁻¹ * a' = a⁻¹ * (a' * k) * k⁻¹ := by group
        _ = a⁻¹ * (a * b) * k⁻¹ := by rw [hEq]
        _ = b * k⁻¹ := by group
    have hz_inf : a⁻¹ * a' ∈ A ⊓ B :=
      ⟨A.mul_mem (A.inv_mem ha) ha', hz_eq ▸ B.mul_mem hb (B.inv_mem (hKB hk))⟩
    have ha'_U : a' ∈ U := by
      have ha'_eq : (a * b) * k⁻¹ = a' := by rw [← hEq]; group
      exact ha'_eq ▸ U.mul_mem hab (U.inv_mem (hKU hk))
    have ha_eq : a' * (a⁻¹ * a')⁻¹ = a := by group
    exact ha_eq ▸ U.mul_mem ha'_U (U.inv_mem (hinfU hz_inf))
  refine le_antisymm ?_ (sup_le hpi_le_U hKU)
  intro u hu
  have hu' : u ∈ (A : Set G) * (K : Set G) := by
    rw [hAB.coe_mul_eq_sup_of_le le_rfl hKB]
    exact hUAK hu
  obtain ⟨a, ha, k, hk, rfl⟩ := Set.mem_mul.mp hu'
  exact mul_mem_sup ⟨ha, k, hKB hk, hu⟩ hk

/-- Set-product form of `IsCentralProduct.eq_centralProductProjLeft_sup`. -/
theorem IsCentralProduct.coe_eq_centralProductProjLeft_mul (hAB : A.IsCentralProduct B)
    {K U : Subgroup G} (hKB : K ≤ B) (hinfU : A ⊓ B ≤ U) (hKU : K ≤ U) (hUAK : U ≤ A ⊔ K) :
    (U : Set G) = (centralProductProjLeft hAB U : Set G) * (K : Set G) := by
  rw [hAB.coe_mul_eq_sup_of_le (centralProductProjLeft_le hAB U) hKB,
    ← IsCentralProduct.eq_centralProductProjLeft_sup hAB hKB hinfU hKU hUAK]

/-- Symmetric right version of `IsCentralProduct.eq_centralProductProjLeft_sup`:
if $H \le A$, $A \sqcap B \le U$, and $H \le U \le H \sqcup B$, then
$U = H \sqcup \pi_B(U)$. -/
theorem IsCentralProduct.eq_sup_centralProductProjRight (hAB : A.IsCentralProduct B)
    {H U : Subgroup G} (hHA : H ≤ A) (hinfU : A ⊓ B ≤ U) (hHU : H ≤ U) (hUHB : U ≤ H ⊔ B) :
    U = H ⊔ centralProductProjRight hAB U := by
  rw [sup_comm, centralProductProjRight_eq_left_symm]
  exact IsCentralProduct.eq_centralProductProjLeft_sup hAB.symm hHA
    (inf_comm (a := A) (b := B) ▸ hinfU) hHU (sup_comm (a := H) (b := B) ▸ hUHB)

/-- Set-product form of `IsCentralProduct.eq_sup_centralProductProjRight`. -/
theorem IsCentralProduct.coe_eq_mul_centralProductProjRight (hAB : A.IsCentralProduct B)
    {H U : Subgroup G} (hHA : H ≤ A) (hinfU : A ⊓ B ≤ U) (hHU : H ≤ U) (hUHB : U ≤ H ⊔ B) :
    (U : Set G) = (H : Set G) * (centralProductProjRight hAB U : Set G) := by
  rw [hAB.coe_mul_eq_sup_of_le hHA (centralProductProjRight_le hAB U),
    ← IsCentralProduct.eq_sup_centralProductProjRight hAB hHA hinfU hHU hUHB]

end CentralProductProjections

section CentralExtensionAndTop

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G}

/-- If a finite group satisfies $A B = G$ with $B \le Z(G)$, then a subgroup $U \le G$ belongs to
$\mathcal{CD}(G)$ if and only if $U = X \sqcup B$ for some $X \in \mathcal{CD}(A)$. -/
theorem isChermakDelgado_iff_of_mul_center_eq_univ
    (hG : (A : Set G) * (B : Set G) = Set.univ) (hB : B ≤ center G) (U : Subgroup G) :
    U.IsChermakDelgado ↔
      ∃ X : Subgroup A, X.IsChermakDelgado ∧ U = X.map A.subtype ⊔ B := by
  have hAB : A.IsCentralProduct B := isCentralProduct_of_coe_mul_eq_univ_of_le_center_right hG hB
  have hB_comm : IsMulCommutative B :=
    ⟨⟨fun x y ↦ Subtype.ext (mem_center_iff.mp (hB x.2) y.1).symm⟩⟩
  have hB_top : (⊤ : Subgroup B).IsChermakDelgado :=
    isChermakDelgado_iff_eq_top_of_isMulCommutative.mpr rfl
  constructor
  · intro hU
    have hBU : B ≤ U :=
      hB.trans ((Group.center_le_chermakDelgadoMin G).trans (Group.chermakDelgadoMin_le hU))
    have hU_eq : U = centralProductProjLeft hAB U ⊔ B :=
      IsCentralProduct.eq_centralProductProjLeft_sup hAB le_rfl (inf_le_right.trans hBU) hBU
        (hAB.sup_eq_top ▸ le_top)
    have hpi_cd : ((centralProductProjLeft hAB U).subgroupOf A).IsChermakDelgado :=
      (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
        (inf_le_centralProductProjLeft hAB U) (centralProductProjLeft_le hAB U)
        inf_le_right le_rfl (hU_eq ▸ hU)).1
    refine ⟨(centralProductProjLeft hAB U).subgroupOf A, hpi_cd, ?_⟩
    rw [map_subtype_subgroupOf_eq (centralProductProjLeft_le hAB U)]
    exact hU_eq
  · rintro ⟨X, hX, rfl⟩
    have h := IsCentralProduct.isChermakDelgado_sup_map hAB hX hB_top
    rwa [map_subtype_top_eq B] at h

/-- Join-form variant of `isChermakDelgado_iff_of_mul_center_eq_univ`: if
$A \sqcup B = \top$ with $B \le Z(G)$, then $U \in \mathcal{CD}(G)$ iff $U = X \sqcup B$ for some
$X \in \mathcal{CD}(A)$. -/
theorem isChermakDelgado_iff_of_sup_center_eq_top (hsup : A ⊔ B = ⊤) (hB : B ≤ center G)
    (U : Subgroup G) :
    U.IsChermakDelgado ↔
      ∃ X : Subgroup A, X.IsChermakDelgado ∧ U = X.map A.subtype ⊔ B :=
  isChermakDelgado_iff_of_mul_center_eq_univ
    (isCentralProduct_of_le_center_right hsup hB).coe_mul_eq_univ hB U

/-- Set-product form of `isChermakDelgado_iff_of_mul_center_eq_univ`. -/
theorem isChermakDelgado_iff_coe_mul_of_mul_center_eq_univ
    (hG : (A : Set G) * (B : Set G) = Set.univ) (hB : B ≤ center G) (U : Subgroup G) :
    U.IsChermakDelgado ↔
      ∃ X : Subgroup A, X.IsChermakDelgado ∧
        (U : Set G) = (X.map A.subtype : Set G) * (B : Set G) := by
  have hAB : A.IsCentralProduct B := isCentralProduct_of_coe_mul_eq_univ_of_le_center_right hG hB
  rw [isChermakDelgado_iff_of_mul_center_eq_univ hG hB U]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [hAB.coe_mul_eq_sup_of_le (map_subtype_le_self X) le_rfl, SetLike.coe_set_eq]

/-- In a finite internal central product $G = AB$, $\top \in \mathcal{CD}(G)$ if and only if
$\top \in \mathcal{CD}(A)$ and $\top \in \mathcal{CD}(B)$. -/
theorem IsCentralProduct.top_isChermakDelgado_iff (hAB : A.IsCentralProduct B) :
    (⊤ : Subgroup G).IsChermakDelgado ↔
      (⊤ : Subgroup A).IsChermakDelgado ∧ (⊤ : Subgroup B).IsChermakDelgado := by
  constructor
  · intro hG
    have h := IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
      inf_le_left le_rfl inf_le_right le_rfl (hAB.sup_eq_top.symm ▸ hG)
    rwa [subgroupOf_self, subgroupOf_self] at h
  · rintro ⟨hA, hB⟩
    have h := IsCentralProduct.isChermakDelgado_sup_map hAB hA hB
    rwa [map_subtype_top_eq A, map_subtype_top_eq B, hAB.sup_eq_top] at h

end CentralExtensionAndTop

end Papers.arxiv_2206_12758
