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

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Papers.arxiv_2206_12758.CentralProductMeasure

import Mathlib.GroupTheory.PGroup

/-!
# Height, Depth, Atoms, Coatoms, and Low-Height Central-Product Criteria

Formalization of the height/depth additivity theorem, atom/coatom structural lemmas, low-height
criteria for proper central-product decompositions, and the height-4 sharpness example
$Q_8 * Q_8$ from William Cocke and Ryan McCulloch,
*Central Products and the Chermak–Delgado Lattice* (`arXiv:2206.12758`):

- **Height and depth additivity in central products**: for a finite internal central product
  $G = AB$ and any $H \sqcup K \in \mathcal{CD}(G)$ with $A \sqcap B \le H \le A$ and
  $A \sqcap B \le K \le B$, the height (resp. coheight/depth) of $H \sqcup K$ in $\mathcal{CD}(G)$
  equals the sum of the heights (resp. coheights) of $H$ in $\mathcal{CD}(A)$ and $K$ in
  $\mathcal{CD}(B)$. In particular,
  $\mathrm{height}(\mathcal{CD}(G)) = \mathrm{height}(\mathcal{CD}(A)) +
  \mathrm{height}(\mathcal{CD}(B))$.
- **Small Chermak–Delgado lattices and atoms/coatoms**: a finite group with
  $\mathcal{CD}(G) = \{Z(G), G\}$ admits no proper central product; when $G \in \mathcal{CD}(G)$
  and $\mathrm{height}(\mathcal{CD}(G)) > 1$, every nonabelian atom $A \in \mathcal{CD}(G)$ yields
  a proper central product $G = A C_G(A)$, hence every atom is abelian if $G$ admits no proper
  central product, and every coatom $C \in \mathcal{CD}(G)$ satisfies either $C_G(C) = Z(C)$ or
  $G = C C_G(C)$ is a proper central product.
- **Heights 2 and 3 characterization and height 4 sharpness witness**: when $G \in \mathcal{CD}(G)$
  and $\mathrm{height}(\mathcal{CD}(G)) \in \{2, 3\}$, $G$ admits no proper central product if and
  only if every atom in $\mathcal{CD}(G)$ is abelian. This characterization fails at height $4$:
  the central product $Q_8 * Q_8$ is an extraspecial $2$-group of order $32$ admitting a proper
  central product, with $Q_8 * Q_8 \in \mathcal{CD}(Q_8 * Q_8)$,
  $\mathrm{height}(\mathcal{CD}(Q_8 * Q_8)) = 4$, and every atom in $\mathcal{CD}(Q_8 * Q_8)$
  abelian of order $4$.

## Main declarations

All declarations in this module live inside `namespace Papers.arxiv_2206_12758`:

- **Height and coheight additivity**:
  `IsCentralProduct.height_sup_eq_add`,
  `IsCentralProduct.height_sup_map_eq_add`,
  `IsCentralProduct.height_top_eq_add`,
  `IsCentralProduct.coheight_sup_eq_add`,
  `IsCentralProduct.coheight_sup_map_eq_add`.
- **Small lattice, atoms, coatoms, and heights 2–3 criterion**:
  `not_exists_isProperCentralProduct_of_chermakDelgado_eq_pair`,
  `isProperCentralProduct_centralizer_of_nonabelian_atom`,
  `isMulCommutative_of_isAtom_of_not_exists_isProperCentralProduct`,
  `centralizer_eq_map_center_or_isProperCentralProduct_of_isCoatom`,
  `not_exists_isProperCentralProduct_iff_isAtom_comm_of_height_two_or_three`.
- **Sharpness witness at height 4**:
  `QuaternionCentralProduct`,
  `isExtraspecialPGroup_quaternionCentralProduct`,
  `exists_isProperCentralProduct_quaternionCentralProduct`,
  `isChermakDelgado_top_quaternionCentralProduct`,
  `height_top_quaternionCentralProduct`,
  `card_eq_four_and_isMulCommutative_of_isAtom_quaternionCentralProduct`.

## Source correspondence

- `updates.tex`:
  - : `IsCentralProduct.height_sup_eq_add`,
    `IsCentralProduct.height_sup_map_eq_add`,
    `IsCentralProduct.height_top_eq_add`,
    `IsCentralProduct.coheight_sup_eq_add`,
    `IsCentralProduct.coheight_sup_map_eq_add`.
  - :
    `not_exists_isProperCentralProduct_of_chermakDelgado_eq_pair`.
  - Unlabeled lemma (nonabelian atom yields proper central product):
    `isProperCentralProduct_centralizer_of_nonabelian_atom`.
  - :
    `isMulCommutative_of_isAtom_of_not_exists_isProperCentralProduct`.
  - Unlabeled lemma (coatom centralizer dichotomy):
    `centralizer_eq_map_center_or_isProperCentralProduct_of_isCoatom`.
  - :
    `not_exists_isProperCentralProduct_iff_isAtom_comm_of_height_two_or_three`.
  - Height-4 sharpness remark ($Q_8 * Q_8$):
    `QuaternionCentralProduct`,
    `isExtraspecialPGroup_quaternionCentralProduct`,
    `exists_isProperCentralProduct_quaternionCentralProduct`,
    `isChermakDelgado_top_quaternionCentralProduct`,
    `height_top_quaternionCentralProduct`,
    `card_eq_four_and_isMulCommutative_of_isAtom_quaternionCentralProduct`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Papers.arxiv_2206_12758

private lemma map_subtype_le_self {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    X.map A.subtype ≤ A :=
  fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2

private lemma subgroupOf_map_subtype_eq {G : Type*} [Group G] {A : Subgroup G} (X : Subgroup A) :
    (X.map A.subtype).subgroupOf A = X := by
  ext ⟨a, ha⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨x, _, hxX, hxa⟩ ↦ by subst hxa; exact hxX, fun hx ↦ ⟨a, ha, hx, rfl⟩⟩

private lemma map_subtype_subgroupOf_eq {G : Type*} [Group G] {A H : Subgroup G} (hHA : H ≤ A) :
    (H.subgroupOf A).map A.subtype = H := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨y, _, hyH, hyx⟩ ↦ hyx ▸ hyH, fun hx ↦ ⟨x, hHA hx, hx, rfl⟩⟩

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

private lemma subgroupOf_lt_subgroupOf_of_lt {G : Type*} [Group G] {A H₁ H₂ : Subgroup G}
    (hH₁A : H₁ ≤ A) (hH₂A : H₂ ≤ A) (hlt : H₁ < H₂) :
    H₁.subgroupOf A < H₂.subgroupOf A := by
  refine lt_of_le_of_ne (Subgroup.subgroupOf_mono A hlt.le) fun heq ↦ hlt.ne ?_
  rw [← map_subtype_subgroupOf_eq hH₁A, ← map_subtype_subgroupOf_eq hH₂A, heq]

private lemma map_subtype_lt_of_lt {G : Type*} [Group G] {A : Subgroup G} {X₁ X₂ : Subgroup A}
    (hlt : X₁ < X₂) : X₁.map A.subtype < X₂.map A.subtype := by
  refine lt_of_le_of_ne (Subgroup.map_mono hlt.le) fun heq ↦ hlt.ne ?_
  rw [← subgroupOf_map_subtype_eq X₁, ← subgroupOf_map_subtype_eq X₂, heq]

/-! ### 1. Height and Depth Additivity in Central Products -/

open Subgroup

section CentralProductHeight

variable {G : Type*} [Group G] [Finite G] {A B : Subgroup G}

private lemma height_sup_map_eq_add_aux (hAB : A.IsCentralProduct B) :
    ∀ n : ℕ, ∀ (X : ChermakDelgado A) (Y : ChermakDelgado B) (i j : ℕ),
      i + j = n → Order.height X = i → Order.height Y = j →
      Order.height (⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ :
          ChermakDelgado G) =
        (n : ℕ∞) := by
  intro n
  induction n with
  | zero =>
    intro X Y i j hij hX hY
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    have hXbot : X = ⊥ := isMin_iff_eq_bot.mp (Order.height_eq_zero.mp (by simpa using hX))
    have hYbot : Y = ⊥ := isMin_iff_eq_bot.mp (Order.height_eq_zero.mp (by simpa using hY))
    have hbot_eq : (⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ :
          ChermakDelgado G) =
        ⊥ := by
      apply ChermakDelgado.ext
      change X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype = Group.chermakDelgadoMin G
      rw [hXbot, hYbot, IsCentralProduct.chermakDelgadoMin_eq hAB]; rfl
    rw [hbot_eq, Order.height_bot, Nat.cast_zero]
  | succ m ih =>
    intro X Y i j hij hX hY
    have hcase : 0 < i ∨ 0 < j := by omega
    rcases hcase with hi | hj
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hX' : Order.height X = ((i' + 1 : ℕ) : ℕ∞) := hX
      obtain ⟨X₀, hX₀cov, hX₀ht⟩ := ChermakDelgado.exists_covBy_of_height_eq_succ hX'
      let Z₀ : ChermakDelgado G :=
        ⟨X₀.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
          IsCentralProduct.isChermakDelgado_sup_map hAB X₀.isChermakDelgado Y.isChermakDelgado⟩
      let Z : ChermakDelgado G :=
        ⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
          IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩
      have hZ₀ht : Order.height Z₀ = (m : ℕ∞) := ih X₀ Y i' j (by omega) hX₀ht hY
      have hcov : Z₀ ⋖ Z := by
        have hltZ : Z₀ < Z := ChermakDelgado.toSubgroup_lt.mp <|
          IsCentralProduct.sup_lt_sup_left hAB
            (inf_le_map_of_isChermakDelgado_left hAB X₀.isChermakDelgado)
            (map_subtype_le_self X.toSubgroup)
            (inf_le_map_of_isChermakDelgado_right hAB Y.isChermakDelgado)
            (map_subtype_le_self Y.toSubgroup)
            (map_subtype_lt_of_lt (ChermakDelgado.toSubgroup_lt.mpr hX₀cov.lt))
        refine ⟨hltZ, fun U hZ₀U hUZ ↦ ?_⟩
        have hKB : Y.toSubgroup.map B.subtype ≤ B := map_subtype_le_self Y.toSubgroup
        have hinfK : A ⊓ B ≤ Y.toSubgroup.map B.subtype :=
          inf_le_map_of_isChermakDelgado_right hAB Y.isChermakDelgado
        have hKU : Y.toSubgroup.map B.subtype ≤ U.toSubgroup :=
          le_sup_right.trans (ChermakDelgado.toSubgroup_le.mpr hZ₀U.le)
        have hUAK : U.toSubgroup ≤ A ⊔ Y.toSubgroup.map B.subtype :=
          (ChermakDelgado.toSubgroup_le.mpr hUZ.le).trans
            (sup_le_sup_right (map_subtype_le_self X.toSubgroup) _)
        have hU_eq : U.toSubgroup =
            centralProductProjLeft hAB U.toSubgroup ⊔ Y.toSubgroup.map B.subtype :=
          IsCentralProduct.eq_centralProductProjLeft_sup hAB hKB (hinfK.trans hKU) hKU hUAK
        have hpi_cd : ((centralProductProjLeft hAB U.toSubgroup).subgroupOf A).IsChermakDelgado :=
          (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
            (inf_le_centralProductProjLeft hAB U.toSubgroup)
            (centralProductProjLeft_le hAB U.toSubgroup)
            hinfK hKB (hU_eq ▸ U.isChermakDelgado)).1
        let P : ChermakDelgado A :=
          ⟨(centralProductProjLeft hAB U.toSubgroup).subgroupOf A, hpi_cd⟩
        have hZ₀_lt_U : X₀.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype <
            centralProductProjLeft hAB U.toSubgroup ⊔ Y.toSubgroup.map B.subtype :=
          hU_eq ▸ ChermakDelgado.toSubgroup_lt.mpr hZ₀U
        have hU_lt_Z : centralProductProjLeft hAB U.toSubgroup ⊔ Y.toSubgroup.map B.subtype <
            X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype :=
          hU_eq ▸ ChermakDelgado.toSubgroup_lt.mpr hUZ
        have hX₀_lt_pi : X₀.toSubgroup.map A.subtype < centralProductProjLeft hAB U.toSubgroup :=
          IsCentralProduct.lt_of_sup_lt_left hAB (map_subtype_le_self X₀.toSubgroup)
            (inf_le_centralProductProjLeft hAB U.toSubgroup)
            (centralProductProjLeft_le hAB U.toSubgroup) hinfK hKB hZ₀_lt_U
        have hpi_lt_X : centralProductProjLeft hAB U.toSubgroup < X.toSubgroup.map A.subtype :=
          IsCentralProduct.lt_of_sup_lt_left hAB (centralProductProjLeft_le hAB U.toSubgroup)
            (inf_le_map_of_isChermakDelgado_left hAB X.isChermakDelgado)
            (map_subtype_le_self X.toSubgroup) hinfK hKB hU_lt_Z
        have hX₀P : X₀ < P := ChermakDelgado.toSubgroup_lt.mp <| by
          rw [← subgroupOf_map_subtype_eq X₀.toSubgroup]
          exact subgroupOf_lt_subgroupOf_of_lt (map_subtype_le_self X₀.toSubgroup)
            (centralProductProjLeft_le hAB U.toSubgroup) hX₀_lt_pi
        have hPX : P < X := ChermakDelgado.toSubgroup_lt.mp <| by
          rw [← subgroupOf_map_subtype_eq X.toSubgroup]
          exact subgroupOf_lt_subgroupOf_of_lt (centralProductProjLeft_le hAB U.toSubgroup)
            (map_subtype_le_self X.toSubgroup) hpi_lt_X
        exact hX₀cov.2 hX₀P hPX
      rw [ChermakDelgado.height_eq_succ_of_covBy hcov, hZ₀ht, Nat.cast_succ]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hY' : Order.height Y = ((j' + 1 : ℕ) : ℕ∞) := hY
      obtain ⟨Y₀, hY₀cov, hY₀ht⟩ := ChermakDelgado.exists_covBy_of_height_eq_succ hY'
      let Z₀ : ChermakDelgado G :=
        ⟨X.toSubgroup.map A.subtype ⊔ Y₀.toSubgroup.map B.subtype,
          IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y₀.isChermakDelgado⟩
      let Z : ChermakDelgado G :=
        ⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
          IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩
      have hZ₀ht : Order.height Z₀ = (m : ℕ∞) := ih X Y₀ i j' (by omega) hX hY₀ht
      have hcov : Z₀ ⋖ Z := by
        have hltZ : Z₀ < Z := ChermakDelgado.toSubgroup_lt.mp <|
          IsCentralProduct.sup_lt_sup_right hAB
            (inf_le_map_of_isChermakDelgado_left hAB X.isChermakDelgado)
            (map_subtype_le_self X.toSubgroup)
            (inf_le_map_of_isChermakDelgado_right hAB Y₀.isChermakDelgado)
            (map_subtype_le_self Y.toSubgroup)
            (map_subtype_lt_of_lt (ChermakDelgado.toSubgroup_lt.mpr hY₀cov.lt))
        refine ⟨hltZ, fun U hZ₀U hUZ ↦ ?_⟩
        have hHA : X.toSubgroup.map A.subtype ≤ A := map_subtype_le_self X.toSubgroup
        have hinfH : A ⊓ B ≤ X.toSubgroup.map A.subtype :=
          inf_le_map_of_isChermakDelgado_left hAB X.isChermakDelgado
        have hHU : X.toSubgroup.map A.subtype ≤ U.toSubgroup :=
          le_sup_left.trans (ChermakDelgado.toSubgroup_le.mpr hZ₀U.le)
        have hUHB : U.toSubgroup ≤ X.toSubgroup.map A.subtype ⊔ B :=
          (ChermakDelgado.toSubgroup_le.mpr hUZ.le).trans
            (sup_le_sup_left (map_subtype_le_self Y.toSubgroup) _)
        have hU_eq : U.toSubgroup =
            X.toSubgroup.map A.subtype ⊔ centralProductProjRight hAB U.toSubgroup :=
          IsCentralProduct.eq_sup_centralProductProjRight hAB hHA (hinfH.trans hHU) hHU hUHB
        have hpi_cd :
            ((centralProductProjRight hAB U.toSubgroup).subgroupOf B).IsChermakDelgado :=
          (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB hinfH hHA
            (inf_le_centralProductProjRight hAB U.toSubgroup)
            (centralProductProjRight_le hAB U.toSubgroup)
            (hU_eq ▸ U.isChermakDelgado)).2
        let Q : ChermakDelgado B :=
          ⟨(centralProductProjRight hAB U.toSubgroup).subgroupOf B, hpi_cd⟩
        have hZ₀_lt_U : X.toSubgroup.map A.subtype ⊔ Y₀.toSubgroup.map B.subtype <
            X.toSubgroup.map A.subtype ⊔ centralProductProjRight hAB U.toSubgroup :=
          hU_eq ▸ ChermakDelgado.toSubgroup_lt.mpr hZ₀U
        have hU_lt_Z : X.toSubgroup.map A.subtype ⊔ centralProductProjRight hAB U.toSubgroup <
            X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype :=
          hU_eq ▸ ChermakDelgado.toSubgroup_lt.mpr hUZ
        have hY₀_lt_pi : Y₀.toSubgroup.map B.subtype < centralProductProjRight hAB U.toSubgroup :=
          IsCentralProduct.lt_of_sup_lt_right hAB hinfH hHA (map_subtype_le_self Y₀.toSubgroup)
            (inf_le_centralProductProjRight hAB U.toSubgroup)
            (centralProductProjRight_le hAB U.toSubgroup) hZ₀_lt_U
        have hpi_lt_Y : centralProductProjRight hAB U.toSubgroup < Y.toSubgroup.map B.subtype :=
          IsCentralProduct.lt_of_sup_lt_right hAB hinfH hHA
            (centralProductProjRight_le hAB U.toSubgroup)
            (inf_le_map_of_isChermakDelgado_right hAB Y.isChermakDelgado)
            (map_subtype_le_self Y.toSubgroup) hU_lt_Z
        have hY₀Q : Y₀ < Q := ChermakDelgado.toSubgroup_lt.mp <| by
          rw [← subgroupOf_map_subtype_eq Y₀.toSubgroup]
          exact subgroupOf_lt_subgroupOf_of_lt (map_subtype_le_self Y₀.toSubgroup)
            (centralProductProjRight_le hAB U.toSubgroup) hY₀_lt_pi
        have hQY : Q < Y := ChermakDelgado.toSubgroup_lt.mp <| by
          rw [← subgroupOf_map_subtype_eq Y.toSubgroup]
          exact subgroupOf_lt_subgroupOf_of_lt (centralProductProjRight_le hAB U.toSubgroup)
            (map_subtype_le_self Y.toSubgroup) hpi_lt_Y
        exact hY₀cov.2 hY₀Q hQY
      rw [ChermakDelgado.height_eq_succ_of_covBy hcov, hZ₀ht, Nat.cast_succ]

/-- In a finite internal central product $G = AB$, for any $X \in \mathcal{CD}(A)$ and
$Y \in \mathcal{CD}(B)$, the height of $X \sqcup Y \in \mathcal{CD}(G)$ equals the sum of the
heights of $X$ and $Y$. -/
theorem IsCentralProduct.height_sup_map_eq_add (hAB : A.IsCentralProduct B)
    (X : ChermakDelgado A) (Y : ChermakDelgado B) :
    Order.height (⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ :
          ChermakDelgado G) =
      Order.height X + Order.height Y := by
  obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.height_lt_top X).ne
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.height_lt_top Y).ne
  rw [← hi, ← hj, ← Nat.cast_add]
  exact height_sup_map_eq_add_aux hAB (i + j) X Y i j rfl hi.symm hj.symm

/-- In a finite internal central product $G = AB$, if $A \sqcap B \le H \le A$,
$A \sqcap B \le K \le B$, and $H \sqcup K \in \mathcal{CD}(G)$, then the height of $H \sqcup K$ in
$\mathcal{CD}(G)$ equals the sum of the heights of $H$ in $\mathcal{CD}(A)$ and $K$ in
$\mathcal{CD}(B)$. -/
theorem IsCentralProduct.height_sup_eq_add (hAB : A.IsCentralProduct B) {H K : Subgroup G}
    (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B)
    (hHK : (H ⊔ K).IsChermakDelgado) :
    Order.height (⟨H ⊔ K, hHK⟩ : ChermakDelgado G) =
      Order.height (⟨H.subgroupOf A,
        (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
          hinfH hHA hinfK hKB hHK).1⟩ : ChermakDelgado A) +
      Order.height (⟨K.subgroupOf B,
        (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
          hinfH hHA hinfK hKB hHK).2⟩ : ChermakDelgado B) := by
  let hsplit :=
    IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB hinfH hHA hinfK hKB hHK
  let X : ChermakDelgado A := ⟨H.subgroupOf A, hsplit.1⟩
  let Y : ChermakDelgado B := ⟨K.subgroupOf B, hsplit.2⟩
  have hEq : (⟨H ⊔ K, hHK⟩ : ChermakDelgado G) =
      ⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ := by
    apply ChermakDelgado.ext
    change H ⊔ K = (H.subgroupOf A).map A.subtype ⊔ (K.subgroupOf B).map B.subtype
    rw [map_subtype_subgroupOf_eq hHA, map_subtype_subgroupOf_eq hKB]
  rw [hEq]
  exact IsCentralProduct.height_sup_map_eq_add hAB X Y

/-- In a finite internal central product $G = AB$, the height of $\mathcal{CD}(G)$ equals the sum of
the heights of $\mathcal{CD}(A)$ and $\mathcal{CD}(B)$. -/
theorem IsCentralProduct.height_top_eq_add (hAB : A.IsCentralProduct B) :
    Order.height (⊤ : ChermakDelgado G) =
      Order.height (⊤ : ChermakDelgado A) + Order.height (⊤ : ChermakDelgado B) := by
  have htop_eq : (⊤ : ChermakDelgado G) =
      ⟨(⊤ : ChermakDelgado A).toSubgroup.map A.subtype ⊔
        (⊤ : ChermakDelgado B).toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB (⊤ : ChermakDelgado A).isChermakDelgado
          (⊤ : ChermakDelgado B).isChermakDelgado⟩ := by
    apply ChermakDelgado.ext
    change Group.chermakDelgadoMax G =
      (Group.chermakDelgadoMax A).map A.subtype ⊔ (Group.chermakDelgadoMax B).map B.subtype
    exact IsCentralProduct.chermakDelgadoMax_eq hAB
  rw [htop_eq]
  exact IsCentralProduct.height_sup_map_eq_add hAB ⊤ ⊤

/-- In a finite internal central product $G = AB$, for any $X \in \mathcal{CD}(A)$ and
$Y \in \mathcal{CD}(B)$, the coheight (depth) of $X \sqcup Y \in \mathcal{CD}(G)$ equals the sum of
the coheights of $X$ and $Y$. -/
theorem IsCentralProduct.coheight_sup_map_eq_add (hAB : A.IsCentralProduct B)
    (X : ChermakDelgado A) (Y : ChermakDelgado B) :
    Order.coheight (⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ :
          ChermakDelgado G) =
      Order.coheight X + Order.coheight Y := by
  let Z : ChermakDelgado G :=
    ⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
      IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩
  obtain ⟨hx, hhx⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.height_lt_top X).ne
  obtain ⟨hy, hhy⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.height_lt_top Y).ne
  obtain ⟨cx, hcx⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.coheight_lt_top X).ne
  obtain ⟨cy, hcy⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.coheight_lt_top Y).ne
  obtain ⟨cz, hcz⟩ := ENat.ne_top_iff_exists.mp (ChermakDelgado.coheight_lt_top Z).ne
  have hZht : Order.height Z = ((hx + hy : ℕ) : ℕ∞) := by
    rw [IsCentralProduct.height_sup_map_eq_add hAB X Y, ← hhx, ← hhy, Nat.cast_add]
  have htopA : Order.height (⊤ : ChermakDelgado A) = ((hx + cx : ℕ) : ℕ∞) := by
    rw [← ChermakDelgado.height_add_coheight X, ← hhx, ← hcx, Nat.cast_add]
  have htopB : Order.height (⊤ : ChermakDelgado B) = ((hy + cy : ℕ) : ℕ∞) := by
    rw [← ChermakDelgado.height_add_coheight Y, ← hhy, ← hcy, Nat.cast_add]
  have htopG₁ : Order.height (⊤ : ChermakDelgado G) = ((hx + hy + cz : ℕ) : ℕ∞) := by
    rw [← ChermakDelgado.height_add_coheight Z, hZht, ← hcz, ← Nat.cast_add]
  have htopG₂ : Order.height (⊤ : ChermakDelgado G) = ((hx + cx + (hy + cy) : ℕ) : ℕ∞) := by
    rw [IsCentralProduct.height_top_eq_add hAB, htopA, htopB, ← Nat.cast_add]
  have hnat : hx + hy + cz = hx + cx + (hy + cy) :=
    Nat.cast_injective (htopG₁.symm.trans htopG₂)
  change Order.coheight Z = Order.coheight X + Order.coheight Y
  rw [← hcz, ← hcx, ← hcy, ← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ℕ∞) (by omega)

/-- In a finite internal central product $G = AB$, if $A \sqcap B \le H \le A$,
$A \sqcap B \le K \le B$, and $H \sqcup K \in \mathcal{CD}(G)$, then the coheight (depth) of
$H \sqcup K$ in $\mathcal{CD}(G)$ equals the sum of the coheights of $H$ in $\mathcal{CD}(A)$ and
$K$ in $\mathcal{CD}(B)$. -/
theorem IsCentralProduct.coheight_sup_eq_add (hAB : A.IsCentralProduct B) {H K : Subgroup G}
    (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B)
    (hHK : (H ⊔ K).IsChermakDelgado) :
    Order.coheight (⟨H ⊔ K, hHK⟩ : ChermakDelgado G) =
      Order.coheight (⟨H.subgroupOf A,
        (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
          hinfH hHA hinfK hKB hHK).1⟩ : ChermakDelgado A) +
      Order.coheight (⟨K.subgroupOf B,
        (IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB
          hinfH hHA hinfK hKB hHK).2⟩ : ChermakDelgado B) := by
  let hsplit :=
    IsCentralProduct.subgroupOf_isChermakDelgado_of_sup_isChermakDelgado hAB hinfH hHA hinfK hKB hHK
  let X : ChermakDelgado A := ⟨H.subgroupOf A, hsplit.1⟩
  let Y : ChermakDelgado B := ⟨K.subgroupOf B, hsplit.2⟩
  have hEq : (⟨H ⊔ K, hHK⟩ : ChermakDelgado G) =
      ⟨X.toSubgroup.map A.subtype ⊔ Y.toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hAB X.isChermakDelgado Y.isChermakDelgado⟩ := by
    apply ChermakDelgado.ext
    change H ⊔ K = (H.subgroupOf A).map A.subtype ⊔ (K.subgroupOf B).map B.subtype
    rw [map_subtype_subgroupOf_eq hHA, map_subtype_subgroupOf_eq hKB]
  rw [hEq]
  exact IsCentralProduct.coheight_sup_map_eq_add hAB X Y

end CentralProductHeight

/-! ### 2. Small Chermak–Delgado Lattices, Atoms, and Coatoms -/

section SmallLattice

variable {G : Type*} [Group G] [Finite G]

/-- A finite group $G$ whose Chermak–Delgado lattice is $\{Z(G), \top\}$ admits no proper central
product decomposition. -/
theorem not_exists_isProperCentralProduct_of_chermakDelgado_eq_pair
    (hCD : ∀ H : Subgroup G, H.IsChermakDelgado ↔ H = Subgroup.center G ∨ H = ⊤) :
    ¬ ∃ A B : Subgroup G, A.IsProperCentralProduct B := by
  rintro ⟨A, B, hproper⟩
  have hG : (⊤ : Subgroup G).IsChermakDelgado := (hCD ⊤).mpr (Or.inr rfl)
  obtain ⟨hA, hB⟩ := (IsCentralProduct.top_isChermakDelgado_iff hproper.isCentralProduct).mp hG
  have hbot : (⊥ : ChermakDelgado G).toSubgroup = Subgroup.center G :=
    Group.chermakDelgadoMin_eq_center_of_top hG
  have htop : (⊤ : ChermakDelgado G).toSubgroup = ⊤ :=
    Group.chermakDelgadoMax_eq_top_iff.mpr hG
  by_cases hcomm : IsMulCommutative G
  · exact Subgroup.not_isProperCentralProduct_of_isMulCommutative hproper
  · have hlt : (⊥ : ChermakDelgado G) < ⊤ :=
      lt_of_le_of_ne bot_le fun heq ↦ hcomm <| Subgroup.center_eq_top_iff.mp <| by
        rw [← hbot, heq, htop]
    have hall : ∀ H : ChermakDelgado G, H = ⊥ ∨ H = ⊤ := fun H ↦ by
      rcases (hCD H.toSubgroup).mp H.isChermakDelgado with hZ | hT
      · exact Or.inl (ChermakDelgado.ext (hZ.trans hbot.symm))
      · exact Or.inr (ChermakDelgado.ext (hT.trans htop.symm))
    have hht1 : Order.height (⊤ : ChermakDelgado G) = 1 :=
      ChermakDelgado.height_top_eq_one_iff.mpr ⟨hlt, hall⟩
    have hsum := IsCentralProduct.height_top_eq_add hproper.isCentralProduct
    rw [hht1] at hsum
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
      (ChermakDelgado.height_lt_top (⊤ : ChermakDelgado A)).ne
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
      (ChermakDelgado.height_lt_top (⊤ : ChermakDelgado B)).ne
    rw [← ha, ← hb, ← Nat.cast_add] at hsum
    have hab : a + b = 1 := by exact_mod_cast hsum.symm
    have h0 : a = 0 ∨ b = 0 := by omega
    rcases h0 with rfl | rfl
    · exact hproper.not_isMulCommutative_left
        (ChermakDelgado.isMulCommutative_of_top_isChermakDelgado_of_height_zero hA
          (by simpa using ha.symm))
    · exact hproper.not_isMulCommutative_right
        (ChermakDelgado.isMulCommutative_of_top_isChermakDelgado_of_height_zero hB
          (by simpa using hb.symm))

end SmallLattice

section AtomsAndCoatoms

open ChermakDelgado

variable {G : Type*} [Group G] [Finite G]

/-- If $G \in \mathcal{CD}(G)$ and $\mathrm{height}(\mathcal{CD}(G)) > 1$, then any nonabelian
atom $A \in \mathcal{CD}(G)$ yields a proper central product $G = A C_G(A)$. -/
theorem isProperCentralProduct_centralizer_of_nonabelian_atom
    (hG : (⊤ : Subgroup G).IsChermakDelgado) (hht : 1 < Order.height (⊤ : ChermakDelgado G))
    {A : ChermakDelgado G} (hA : IsAtom A) (hnab : ¬ IsMulCommutative A) :
    A.toSubgroup.IsProperCentralProduct (Subgroup.centralizer (A.toSubgroup : Set G)) := by
  have hbot : (⊥ : ChermakDelgado G).toSubgroup = Subgroup.center G :=
    Group.chermakDelgadoMin_eq_center_of_top hG
  have htop : (⊤ : ChermakDelgado G).toSubgroup = ⊤ :=
    Group.chermakDelgadoMax_eq_top_iff.mpr hG
  have hCA_coatom : IsCoatom A.centralizer := isCoatom_centralizer_iff_isAtom A |>.mpr hA
  have hnotle : ¬ A ≤ A.centralizer := fun hle ↦
    hnab (Subgroup.le_centralizer_iff_isMulCommutative.mp (toSubgroup_le.mpr hle))
  have hCA_lt_sup : A.centralizer < A ⊔ A.centralizer :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hnotle (le_sup_left.trans heq.symm.le)
  have hsup_top : A ⊔ A.centralizer = ⊤ := hCA_coatom.2 (A ⊔ A.centralizer) hCA_lt_sup
  have hsup_sub : A.toSubgroup ⊔ Subgroup.centralizer (A.toSubgroup : Set G) = ⊤ := by
    simpa only [toSubgroup_sup, toSubgroup_centralizer, htop] using congrArg toSubgroup hsup_top
  have hcp : A.toSubgroup.IsCentralProduct (Subgroup.centralizer (A.toSubgroup : Set G)) :=
    Subgroup.isCentralProduct_iff_sup_eq_top_and_le_centralizer.mpr ⟨hsup_sub, le_rfl⟩
  have hZ_lt_A : Subgroup.center G < A.toSubgroup :=
    hbot ▸ toSubgroup_lt.mpr (bot_lt_iff_ne_bot.mpr hA.1)
  have hA_lt_top : A.toSubgroup < ⊤ := by
    rw [← htop]
    refine toSubgroup_lt.mpr (lt_top_iff_ne_top.mpr fun hAtop ↦ hht.ne' ?_)
    have h1 := (isAtom_iff_height_eq_one A).mp hA
    rwa [hAtop] at h1
  have hCA_lt_top : Subgroup.centralizer (A.toSubgroup : Set G) < ⊤ :=
    htop ▸ toSubgroup_lt.mpr (lt_top_iff_ne_top.mpr hCA_coatom.1)
  have hZ_lt_CA : Subgroup.center G < Subgroup.centralizer (A.toSubgroup : Set G) := by
    rw [← hbot, ← toSubgroup_centralizer A]
    refine toSubgroup_lt.mpr (bot_lt_iff_ne_bot.mpr fun hCA_bot ↦ hht.ne' ?_)
    have hco1 : Order.coheight (⊥ : ChermakDelgado G) = 1 :=
      hCA_bot ▸ (isCoatom_iff_coheight_eq_one A.centralizer).mp hCA_coatom
    rw [height_top_eq_coheight_bot, hco1]
  exact ⟨hcp, hZ_lt_A, hA_lt_top, hZ_lt_CA, hCA_lt_top⟩

/-- If $G \in \mathcal{CD}(G)$, $\mathrm{height}(\mathcal{CD}(G)) > 1$, and $G$ admits no proper
central product, then every atom $A \in \mathcal{CD}(G)$ is abelian. -/
theorem isMulCommutative_of_isAtom_of_not_exists_isProperCentralProduct
    (hG : (⊤ : Subgroup G).IsChermakDelgado) (hht : 1 < Order.height (⊤ : ChermakDelgado G))
    (hno : ¬ ∃ X Y : Subgroup G, X.IsProperCentralProduct Y) {A : ChermakDelgado G}
    (hA : IsAtom A) : IsMulCommutative A :=
  by_contra fun hnab ↦
    hno ⟨A.toSubgroup, Subgroup.centralizer (A.toSubgroup : Set G),
      isProperCentralProduct_centralizer_of_nonabelian_atom hG hht hA hnab⟩

/-- If $G \in \mathcal{CD}(G)$ and $\mathrm{height}(\mathcal{CD}(G)) > 1$, then for every coatom
$C \in \mathcal{CD}(G)$, either $C_G(C) = Z(C)$ (via subtype inclusion) or $C$ and $C_G(C)$ form a
proper central product of $G$. -/
theorem centralizer_eq_map_center_or_isProperCentralProduct_of_isCoatom
    (hG : (⊤ : Subgroup G).IsChermakDelgado) (hht : 1 < Order.height (⊤ : ChermakDelgado G))
    {C : ChermakDelgado G} (hC : IsCoatom C) :
    Subgroup.centralizer (C.toSubgroup : Set G) =
        (Subgroup.center C.toSubgroup).map C.toSubgroup.subtype ∨
      C.toSubgroup.IsProperCentralProduct (Subgroup.centralizer (C.toSubgroup : Set G)) := by
  have hA : IsAtom C.centralizer := (isAtom_centralizer_iff_isCoatom C).mpr hC
  by_cases hab : IsMulCommutative C.centralizer
  · left
    have hle : Subgroup.centralizer (C.toSubgroup : Set G) ≤ C.toSubgroup := by
      have hle' := Subgroup.le_centralizer_iff_isMulCommutative.mpr hab
      rwa [toSubgroup_centralizer, C.isChermakDelgado.centralizer_centralizer] at hle'
    rw [Subgroup.map_center_subgroupOf, inf_eq_right.mpr hle]
  · right
    have hproper := isProperCentralProduct_centralizer_of_nonabelian_atom hG hht hA hab
    rw [toSubgroup_centralizer, C.isChermakDelgado.centralizer_centralizer] at hproper
    exact hproper.symm

end AtomsAndCoatoms

/-! ### 3. Heights 2 and 3 Criterion for Proper Central Products -/

section HeightsTwoAndThree

variable {G : Type*} [Group G] [Finite G]

/-- If $G \in \mathcal{CD}(G)$ and $\mathrm{height}(\mathcal{CD}(G)) \in \{2, 3\}$, then $G$ admits
no proper central product if and only if every atom in $\mathcal{CD}(G)$ is abelian. -/
theorem not_exists_isProperCentralProduct_iff_isAtom_comm_of_height_two_or_three
    (hG : (⊤ : Subgroup G).IsChermakDelgado)
    (hht : Order.height (⊤ : ChermakDelgado G) = 2 ∨ Order.height (⊤ : ChermakDelgado G) = 3) :
    (¬ ∃ A B : Subgroup G, A.IsProperCentralProduct B) ↔
      ∀ A : ChermakDelgado G, IsAtom A → IsMulCommutative A := by
  have hgt1 : 1 < Order.height (⊤ : ChermakDelgado G) := by
    rcases hht with h2 | h3
    · rw [h2]; decide
    · rw [h3]; decide
  refine ⟨fun hno A hA ↦
    isMulCommutative_of_isAtom_of_not_exists_isProperCentralProduct hG hgt1 hno hA,
    fun hall ↦ ?_⟩
  rintro ⟨A, B, hproper⟩
  obtain ⟨hA_top, hB_top⟩ :=
    (IsCentralProduct.top_isChermakDelgado_iff hproper.isCentralProduct).mp hG
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
    (ChermakDelgado.height_lt_top (⊤ : ChermakDelgado A)).ne
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp
    (ChermakDelgado.height_lt_top (⊤ : ChermakDelgado B)).ne
  have ha_ne0 : a ≠ 0 := fun ha0 ↦
    hproper.not_isMulCommutative_left
      (ChermakDelgado.isMulCommutative_of_top_isChermakDelgado_of_height_zero hA_top
        (by rw [← ha, ha0, Nat.cast_zero]))
  have hb_ne0 : b ≠ 0 := fun hb0 ↦
    hproper.not_isMulCommutative_right
      (ChermakDelgado.isMulCommutative_of_top_isChermakDelgado_of_height_zero hB_top
        (by rw [← hb, hb0, Nat.cast_zero]))
  have hsum : a + b = 2 ∨ a + b = 3 := by
    have hadd := IsCentralProduct.height_top_eq_add hproper.isCentralProduct
    rw [← ha, ← hb, ← Nat.cast_add] at hadd
    rcases hht with h2 | h3
    · left; rw [h2] at hadd; exact_mod_cast hadd.symm
    · right; rw [h3] at hadd; exact_mod_cast hadd.symm
  have hone : a = 1 ∨ b = 1 := by omega
  rcases hone with rfl | rfl
  · let X : ChermakDelgado G :=
      ⟨(⊤ : ChermakDelgado A).toSubgroup.map A.subtype ⊔
        (⊥ : ChermakDelgado B).toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hproper.isCentralProduct
          (⊤ : ChermakDelgado A).isChermakDelgado (⊥ : ChermakDelgado B).isChermakDelgado⟩
    have hX_ht : Order.height X = 1 := by
      rw [IsCentralProduct.height_sup_map_eq_add hproper.isCentralProduct ⊤ ⊥, ← ha,
        Order.height_bot, Nat.cast_one, add_zero]
    have hX_comm : IsMulCommutative X :=
      hall X ((ChermakDelgado.isAtom_iff_height_eq_one X).mpr hX_ht)
    have hAle : A ≤ X.toSubgroup := by
      have hmap : (⊤ : ChermakDelgado A).toSubgroup.map A.subtype = A := by
        change (Group.chermakDelgadoMax A).map A.subtype = A
        rw [Group.chermakDelgadoMax_eq_top_iff.mpr hA_top]
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      exact hmap ▸ le_sup_left
    exact hproper.not_isMulCommutative_left
      ⟨⟨fun x y ↦ Subtype.ext <| by
        have h := congrArg Subtype.val
          (@mul_comm' X _ hX_comm ⟨x.1, hAle x.2⟩ ⟨y.1, hAle y.2⟩)
        exact h⟩⟩
  · let Y : ChermakDelgado G :=
      ⟨(⊥ : ChermakDelgado A).toSubgroup.map A.subtype ⊔
        (⊤ : ChermakDelgado B).toSubgroup.map B.subtype,
        IsCentralProduct.isChermakDelgado_sup_map hproper.isCentralProduct
          (⊥ : ChermakDelgado A).isChermakDelgado (⊤ : ChermakDelgado B).isChermakDelgado⟩
    have hY_ht : Order.height Y = 1 := by
      rw [IsCentralProduct.height_sup_map_eq_add hproper.isCentralProduct ⊥ ⊤, Order.height_bot,
        ← hb, Nat.cast_one, zero_add]
    have hY_comm : IsMulCommutative Y :=
      hall Y ((ChermakDelgado.isAtom_iff_height_eq_one Y).mpr hY_ht)
    have hBle : B ≤ Y.toSubgroup := by
      have hmap : (⊤ : ChermakDelgado B).toSubgroup.map B.subtype = B := by
        change (Group.chermakDelgadoMax B).map B.subtype = B
        rw [Group.chermakDelgadoMax_eq_top_iff.mpr hB_top]
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype,
          Subtype.exists]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      exact hmap ▸ le_sup_right
    exact hproper.not_isMulCommutative_right
      ⟨⟨fun x y ↦ Subtype.ext <| by
        have h := congrArg Subtype.val
          (@mul_comm' Y _ hY_comm ⟨x.1, hBle x.2⟩ ⟨y.1, hBle y.2⟩)
        exact h⟩⟩

end HeightsTwoAndThree

/-! ### 4. Sharpness Witness at Height 4: $Q_8 * Q_8$ -/

section HeightFourSharpness

/-- The central product $Q_8 * Q_8$ of two copies of the quaternion group `QuaternionGroup 2`
amalgamated along their order-$2$ centers. -/
abbrev QuaternionCentralProduct : Type :=
  Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)

/-- The central product $Q_8 * Q_8$ is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_quaternionCentralProduct :
    IsExtraspecialPGroup 2 QuaternionCentralProduct := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Group.CentralProduct.isExtraspecialPGroup
    isExtraspecialPGroup_two_quaternionGroup_two
    isExtraspecialPGroup_two_quaternionGroup_two (MulEquiv.refl _)

/-- The central product $Q_8 * Q_8$ admits a proper central product decomposition. -/
theorem exists_isProperCentralProduct_quaternionCentralProduct :
    ∃ A B : Subgroup QuaternionCentralProduct, A.IsProperCentralProduct B :=
  ⟨_, _, Group.CentralProduct.isProperCentralProduct_quaternionGroup_two⟩

private noncomputable def quaternionCentralProduct_inl_equiv :
    QuaternionGroup 2 ≃*
      ↥(Group.CentralProduct.inl (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)).range :=
  MulEquiv.ofBijective
    ((Group.CentralProduct.inl (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)).rangeRestrict)
    ⟨fun _ _ h ↦ Group.CentralProduct.inl_injective _ _ _ (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

private noncomputable def quaternionCentralProduct_inr_equiv :
    QuaternionGroup 2 ≃*
      ↥(Group.CentralProduct.inr (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)).range :=
  MulEquiv.ofBijective
    ((Group.CentralProduct.inr (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)).rangeRestrict)
    ⟨fun _ _ h ↦ Group.CentralProduct.inr_injective _ _ _ (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- The whole group $Q_8 * Q_8$ belongs to its own Chermak–Delgado lattice. -/
theorem isChermakDelgado_top_quaternionCentralProduct :
    (⊤ : Subgroup QuaternionCentralProduct).IsChermakDelgado := by
  have hcp := Group.CentralProduct.isCentralProduct_inl_inr
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)
  rw [IsCentralProduct.top_isChermakDelgado_iff hcp]
  have hq8 : (⊤ : Subgroup (QuaternionGroup 2)).IsChermakDelgado :=
    Subgroup.isChermakDelgado_quaternionGroup_two_iff.mpr le_top
  refine ⟨?_, ?_⟩
  · have h := hq8.map_equiv quaternionCentralProduct_inl_equiv
    rwa [Subgroup.map_top_of_surjective quaternionCentralProduct_inl_equiv.toMonoidHom
      quaternionCentralProduct_inl_equiv.surjective] at h
  · have h := hq8.map_equiv quaternionCentralProduct_inr_equiv
    rwa [Subgroup.map_top_of_surjective quaternionCentralProduct_inr_equiv.toMonoidHom
      quaternionCentralProduct_inr_equiv.surjective] at h

/-- The Chermak–Delgado lattice of $Q_8 * Q_8$ has height $4$. -/
theorem height_top_quaternionCentralProduct :
    Order.height (⊤ : ChermakDelgado QuaternionCentralProduct) = 4 := by
  have hcp := Group.CentralProduct.isCentralProduct_inl_inr
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)
  rw [IsCentralProduct.height_top_eq_add hcp,
    ← ChermakDelgado.height_top_congr quaternionCentralProduct_inl_equiv,
    ← ChermakDelgado.height_top_congr quaternionCentralProduct_inr_equiv,
    ChermakDelgado.height_top_quaternionGroup_two]
  norm_num

private lemma isChermakDelgado_of_card_four_extraspecial_two {E : Type*} [Group E] [Finite E]
    (hE : IsExtraspecialPGroup 2 E) (hE_top : (⊤ : Subgroup E).IsChermakDelgado)
    {K : Subgroup E} (hZK : Subgroup.center E ≤ K) (hKcard : Nat.card K = 4) :
    K.IsChermakDelgado := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, _, hcomm_eq_Z, hZcard⟩ := isExtraspecialPGroup_iff.mp hE
  have hnotle : ¬ K ≤ Subgroup.center E := fun hle ↦ by
    have hc := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    rw [hKcard, hZcard] at hc
    omega
  obtain ⟨x, hxK, hxZ⟩ : ∃ x ∈ K, x ∉ Subgroup.center E := by
    by_contra h; push Not at h; exact hnotle h
  have hK_eq : K = Subgroup.center E ⊔ Subgroup.zpowers x := by
    refine le_antisymm ?_ (sup_le hZK (Subgroup.zpowers_le.mpr hxK))
    have hsup_le : Subgroup.center E ⊔ Subgroup.zpowers x ≤ K :=
      sup_le hZK (Subgroup.zpowers_le.mpr hxK)
    have hZ_lt : Subgroup.center E < Subgroup.center E ⊔ Subgroup.zpowers x :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hxZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
    have hsup_dvd : Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) ∣ 4 := by
      rw [← hKcard]; exact Subgroup.card_dvd_of_le hsup_le
    have hgt2 : 2 < Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) := by
      have hne : Nat.card ↥(Subgroup.center E) ≠
          Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) := fun hc ↦
        hZ_lt.ne (Subgroup.eq_of_le_of_card_ge le_sup_left hc.ge)
      have hle : Nat.card ↥(Subgroup.center E) ≤
          Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) :=
        Nat.card_le_card_of_injective
          (Subgroup.inclusion (le_sup_left : Subgroup.center E ≤ _))
          (Subgroup.inclusion_injective _)
      omega
    have hsup_card : Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) = 4 := by
      have hle4 : Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) ≤ 4 :=
        Nat.le_of_dvd (by decide) hsup_dvd
      interval_cases h : Nat.card ↥(Subgroup.center E ⊔ Subgroup.zpowers x) <;> omega
    exact (Subgroup.eq_of_le_of_card_ge hsup_le (hKcard.trans hsup_card.symm).le).ge
  have hcent_eq : Subgroup.centralizer (K : Set E) = Subgroup.centralizer ({x} : Set E) := by
    have hZcent : Subgroup.centralizer ((Subgroup.center E : Subgroup E) : Set E) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
    rw [hK_eq, Subgroup.centralizer_sup, hZcent, top_inf_eq, Subgroup.zpowers_eq_closure x,
      Subgroup.centralizer_closure]
  let φ : E →* Subgroup.center E :=
    { toFun := fun g ↦ ⟨⁅x, g⁆, hcomm_eq_Z.le (_root_.commutator_def E ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g))⟩
      map_one' := Subtype.ext (commutatorElement_one_right x)
      map_mul' := fun a b ↦ Subtype.ext
        (commutatorElement_mul_right_of_commutator_le_center hcomm_eq_Z.le x a b) }
  have hker : φ.ker = Subgroup.centralizer (K : Set E) := by
    rw [hcent_eq]
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, φ, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff, OneMemClass.coe_one,
      commutatorElement_eq_one_iff_mul_comm]
  have hrange_ne_bot : φ.range ≠ ⊥ := fun hbot ↦ hxZ <| Subgroup.mem_center_iff.mpr fun g ↦ by
    have hmem : φ g ∈ φ.range := ⟨g, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val hmem)).symm
  have hrange_card : Nat.card φ.range = 2 := by
    have hdvd : Nat.card φ.range ∣ 2 := hZcard ▸ Subgroup.card_subgroup_dvd_card φ.range
    have hne1 : Nat.card φ.range ≠ 1 := fun h1 ↦ hrange_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
    have hpos : 0 < Nat.card φ.range := Nat.card_pos
    have hle2 : Nat.card φ.range ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcard_E : Nat.card E = 2 * Nat.card ↥(Subgroup.centralizer (K : Set E)) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange_card, hker] at h1
    exact h1
  rw [Subgroup.isChermakDelgado_iff,
    Group.maxChermakDelgadoMeasure_eq_card_mul_center_of_top hE_top,
    Subgroup.chermakDelgadoMeasure_def, hKcard, hZcard, hcard_E]
  ring

/-- Every atom in $\mathcal{CD}(Q_8 * Q_8)$ has order $4$ and is abelian. -/
theorem card_eq_four_and_isMulCommutative_of_isAtom_quaternionCentralProduct :
    ∀ H : ChermakDelgado QuaternionCentralProduct,
      IsAtom H → Nat.card H = 4 ∧ IsMulCommutative H := by
  intro H hH
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE := isExtraspecialPGroup_quaternionCentralProduct
  obtain ⟨hEp, hEΦ, hEcomm, hEZcard⟩ := isExtraspecialPGroup_iff.mp hE
  have hE_top := isChermakDelgado_top_quaternionCentralProduct
  have hbot : (⊥ : ChermakDelgado QuaternionCentralProduct).toSubgroup =
      Subgroup.center QuaternionCentralProduct :=
    Group.chermakDelgadoMin_eq_center_of_top hE_top
  have hZ_lt_H : Subgroup.center QuaternionCentralProduct < H.toSubgroup :=
    hbot ▸ ChermakDelgado.toSubgroup_lt.mpr (bot_lt_iff_ne_bot.mpr hH.1)
  obtain ⟨x, hxH, hxZ⟩ : ∃ x ∈ H.toSubgroup, x ∉ Subgroup.center QuaternionCentralProduct := by
    by_contra h
    push Not at h
    exact hZ_lt_H.not_ge h
  let K : Subgroup QuaternionCentralProduct :=
    Subgroup.center QuaternionCentralProduct ⊔ Subgroup.zpowers x
  have hZK : Subgroup.center QuaternionCentralProduct ≤ K := le_sup_left
  have hKH : K ≤ H.toSubgroup := sup_le hZ_lt_H.le (Subgroup.zpowers_le.mpr hxH)
  have hZ_lt_K : Subgroup.center QuaternionCentralProduct < K :=
    lt_of_le_of_ne hZK fun heq ↦ hxZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hx2 : x ^ 2 ∈ Subgroup.center QuaternionCentralProduct :=
    hEp.pow_prime_mem_center hEΦ hEcomm x
  have hKcard : Nat.card K = 4 := by
    have hZnorm : (Subgroup.center QuaternionCentralProduct).Normal := inferInstance
    have hnorm_le : Subgroup.zpowers x ≤
        Subgroup.normalizer
          (Subgroup.center QuaternionCentralProduct : Set QuaternionCentralProduct) :=
      fun g _ ↦ Subgroup.normalizer_eq_top_iff.mpr hZnorm ▸ Subgroup.mem_top g
    have hset_eq : (Subgroup.center QuaternionCentralProduct : Set QuaternionCentralProduct) *
        (Subgroup.zpowers x : Set QuaternionCentralProduct) = (K : Set QuaternionCentralProduct) :=
      (Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm_le).symm
    have hq_card : Nat.card (K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K) = 2 := by
      have hidx_gt1 : 1 < ((Subgroup.center QuaternionCentralProduct).subgroupOf K).index := by
        have hpos : 0 < ((Subgroup.center QuaternionCentralProduct).subgroupOf K).index :=
          Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hne1 : ((Subgroup.center QuaternionCentralProduct).subgroupOf K).index ≠ 1 := by
          intro h1
          have htop := Subgroup.index_eq_one.mp h1
          apply hZ_lt_K.ne
          refine le_antisymm hZK fun k hk ↦ ?_
          have hmem : (⟨k, hk⟩ : K) ∈ (Subgroup.center QuaternionCentralProduct).subgroupOf K :=
            htop ▸ Subgroup.mem_top _
          exact hmem
        omega
      have hle2 : Nat.card (K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K) ≤ 2 := by
        let xK : K := ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
        let f : Bool → (K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K) :=
          fun b ↦ if b then (xK : K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K)
            else 1
        have hsurj : Function.Surjective f := by
          intro q
          obtain ⟨⟨k, hk⟩, rfl⟩ := QuotientGroup.mk_surjective q
          have hk' : k ∈ (Subgroup.center QuaternionCentralProduct : Set QuaternionCentralProduct) *
              (Subgroup.zpowers x : Set QuaternionCentralProduct) := hset_eq.symm ▸ hk
          obtain ⟨z, hz, _, ⟨m, rfl⟩, rfl⟩ := Set.mem_mul.mp hk'
          have hxm : x ^ m ∈ Subgroup.center QuaternionCentralProduct ∨
              x ^ m * x⁻¹ ∈ Subgroup.center QuaternionCentralProduct := by
            have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
            have h2k : ∀ t : ℤ, (x ^ (2 : ℤ)) ^ t ∈ Subgroup.center QuaternionCentralProduct := by
              intro t
              exact zpow_mem (by simpa using hx2) t
            rcases hmod with h0 | h1
            · left
              have hm : m = 2 * (m / 2) := by omega
              rw [hm, zpow_mul]
              exact h2k (m / 2)
            · right
              let qm : ℤ := m / 2
              have hm : m = 2 * qm + 1 := by omega
              have heq : x ^ m * x⁻¹ = (x ^ (2 : ℤ)) ^ qm := by
                rw [hm, zpow_add, zpow_one, zpow_mul, mul_inv_cancel_right]
              rw [heq]
              exact h2k qm
          rcases hxm with h0 | h1
          · refine ⟨false, ?_⟩
            change (1 : K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K) =
              QuotientGroup.mk ⟨z * x ^ m, hk⟩
            symm
            rw [QuotientGroup.eq_one_iff]
            exact mul_mem hz h0
          · refine ⟨true, ?_⟩
            change QuotientGroup.mk xK = QuotientGroup.mk (⟨z * x ^ m, hk⟩ : K)
            rw [QuotientGroup.eq]
            change x⁻¹ * (z * x ^ m) ∈ Subgroup.center QuaternionCentralProduct
            have heq : x⁻¹ * (z * x ^ m) = z * (x ^ m * x⁻¹) := by
              have hzx := Subgroup.mem_center_iff.mp hz x⁻¹
              have hxm_inv : x⁻¹ * x ^ m = x ^ m * x⁻¹ := by
                rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
              calc x⁻¹ * (z * x ^ m) = (x⁻¹ * z) * x ^ m := (mul_assoc _ _ _).symm
                _ = (z * x⁻¹) * x ^ m := by rw [← hzx]
                _ = z * (x⁻¹ * x ^ m) := mul_assoc _ _ _
                _ = z * (x ^ m * x⁻¹) := by rw [hxm_inv]
            rw [heq]
            exact mul_mem hz h1
        calc Nat.card (K ⧸ (Subgroup.center QuaternionCentralProduct).subgroupOf K)
            ≤ Nat.card Bool := Nat.card_le_card_of_surjective f hsurj
          _ = 2 := by simp [Nat.card_eq_fintype_card]
      rw [Subgroup.index_eq_card] at hidx_gt1
      omega
    have hcard_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((Subgroup.center QuaternionCentralProduct).subgroupOf K)
    rw [hq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv, hEZcard] at hcard_mul
    exact hcard_mul
  have hK_cd : K.IsChermakDelgado :=
    isChermakDelgado_of_card_four_extraspecial_two hE hE_top hZK hKcard
  let Kcd : ChermakDelgado QuaternionCentralProduct := ⟨K, hK_cd⟩
  have hK_ne_bot : Kcd ≠ ⊥ := fun hKbot ↦ hZ_lt_K.ne <| by
    have h := congrArg ChermakDelgado.toSubgroup hKbot
    simpa [Kcd, hbot] using h.symm
  have hK_le_H : Kcd ≤ H := ChermakDelgado.toSubgroup_le.mp hKH
  have hK_eq_H : Kcd = H :=
    (lt_or_eq_of_le hK_le_H).resolve_left fun hlt ↦ hK_ne_bot (hH.2 Kcd hlt)
  have hHcard : Nat.card H = 4 := by
    rw [← hK_eq_H]; exact hKcard
  refine ⟨hHcard, ?_⟩
  have hH_prime_sq : Nat.card H = 2 ^ 2 := by rw [hHcard]; norm_num
  exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hH_prime_sq

end HeightFourSharpness

end Papers.arxiv_2206_12758
