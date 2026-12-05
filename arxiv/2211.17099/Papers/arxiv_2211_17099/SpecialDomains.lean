module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guojun Wu, Luoshan Xu, "Representations of
   Domains via CF-approximation Spaces", arXiv:2211.17099, https://arxiv.org/abs/2211.17099,
   DOI: https://doi.org/10.46298/entics.10420. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17099.CFApproxSpace

/-!
# Representations of Special Continuous and Algebraic Domains

This module formalizes Section 4 (*Representations of some special domains*) of Wu and Xu,
*Representations of Domains via CF-approximation Spaces* (`arXiv:2211.17099v2`), proved under
standard Lean axioms.

## Main declarations

- `basisInfApproxSet`, `hasBinaryInf_of_isDomainBasis`, `isContinuousSemilattice_of_isDomainBasis`,
  `hasBinarySup_of_isDomainBasis`, `isContinuousSupSemilattice_of_isDomainBasis`,
  `hasBotElem_of_isDomainBasis`, `hasTopElem_of_isDomainBasis`,
  `isContinuousLattice_of_isDomainBasis`, `isCusl_of_isDomainBasis`,
  `isBcPoset_of_isDirectedComplete_of_isCusl`, `isBcDomain_of_isDomainBasis`: basis-to-domain
  transfer theorems.
- `CFApproxSpace.isContinuousSemilattice_cfClosed`, `CFApproxSpace.isContinuousLattice_cfClosed`,
  `CFApproxSpace.isBcDomain_cfClosed`, `isContinuousSemilattice_iff_exists_cfApproxSpace`,
  `isContinuousSupSemilattice_iff_exists_cfApproxSpace`,
  `isContinuousDomain_and_hasBotElem_iff_exists_cfApproxSpace`,
  `isContinuousDomain_and_hasTopElem_iff_exists_cfApproxSpace`,
  `isContinuousLattice_iff_exists_cfApproxSpace`, `isBcDomain_iff_exists_cfApproxSpace`:
  representations of special continuous domains via CF-approximation spaces.
- `IsTopCFApproxSpace`, `TopCFApproxSpace`, `TopCFApproxSpace.toCFApproxSpace`,
  `TopCFApproxSpace.wayBelow_cfClosed_iff`, `TopCFApproxSpace.isCompactElement_cfClosed_iff`,
  `TopCFApproxSpace.compactElementsOrderIsoUpperApproxFamily`: topological CF-approximation spaces
  and compact elements of `CFClosed T.toCFApproxSpace`.
- `TopCFApproxSpace.isAlgebraicDomain_cfClosed`, `compactTopCFApproxSpace`,
  `algebraicDomainOrderIsoTopCFClosed`, `isAlgebraicDomain_iff_exists_topCFApproxSpace`,
  `isArithmeticSemilattice_of_hasBinaryInf_compactElements`,
  `TopCFApproxSpace.isArithmeticSemilattice_cfClosed`,
  `isArithmeticSemilattice_iff_exists_topCFApproxSpace`: representations of algebraic domains and
  arithmetic semilattices via topological CF-approximation spaces.
- `isBcDomain_cfClosed_example35CFApproxSpace`, `not_hasTopElem_cfClosed_example35CFApproxSpace`,
  `isArithmeticSemilattice_set_nat`: intended-domain non-vacuity and separation witnesses.

## Source correspondence

Cites `Wu-Xu-repDomain-final.tex`, Section 4 (lines 535–584):

- `\label{lm-bas-dom}` (Lemma 4.1, lines 537–548): `basisInfApproxSet`, `basisInfApproxSet_def`,
  `mem_basisInfApproxSet_iff`, `nonempty_basisInfApproxSet`, `directedOn_basisInfApproxSet`,
  `isGLB_of_isLUB_basisInfApproxSet`, `hasBinaryInf_of_isDomainBasis`,
  `isContinuousSemilattice_of_isDomainBasis`, `hasBinarySup_of_isDomainBasis`,
  `isContinuousSupSemilattice_of_isDomainBasis`, `hasBotElem_of_isDomainBasis`,
  `isContinuousDomain_and_hasBotElem_of_isDomainBasis`, `hasTopElem_of_isDomainBasis`,
  `isContinuousDomain_and_hasTopElem_of_isDomainBasis`,
  `isCompleteLatticePoset_of_isDirectedComplete_of_hasBinarySup_of_hasBotElem`,
  `isContinuousLattice_of_isDomainBasis`, `isCusl_of_isDomainBasis`,
  `isBcPoset_of_isDirectedComplete_of_isCusl`, `isBcDomain_of_isDomainBasis`.
- Unlabeled Theorem 4.2 (lines 550–555): `IsCompleteLatticePoset.hasBinarySup`,
  `IsCompleteLatticePoset.hasBotElem`, `CFApproxSpace.isContinuousSemilattice_cfClosed`,
  `CFApproxSpace.isContinuousSupSemilattice_cfClosed`, `CFApproxSpace.hasBotElem_cfClosed`,
  `CFApproxSpace.isContinuousDomain_and_hasBotElem_cfClosed`, `CFApproxSpace.hasTopElem_cfClosed`,
  `CFApproxSpace.isContinuousDomain_and_hasTopElem_cfClosed`,
  `CFApproxSpace.isContinuousLattice_cfClosed`, `CFApproxSpace.isBcDomain_cfClosed`,
  `hasBinaryInf_upperApproxFamily_domainCFApproxSpace`,
  `hasBinarySup_upperApproxFamily_domainCFApproxSpace`,
  `hasBotElem_upperApproxFamily_domainCFApproxSpace`,
  `hasTopElem_upperApproxFamily_domainCFApproxSpace`,
  `hasBinarySup_and_hasBotElem_upperApproxFamily_domainCFApproxSpace`,
  `isCusl_upperApproxFamily_domainCFApproxSpace`,
  `exists_orderIso_domainCFApproxSpace_of_hasBinaryInf`,
  `exists_orderIso_domainCFApproxSpace_of_hasBinarySup`,
  `exists_orderIso_domainCFApproxSpace_of_hasBotElem`,
  `exists_orderIso_domainCFApproxSpace_of_hasTopElem`,
  `exists_orderIso_domainCFApproxSpace_of_isCompleteLatticePoset`,
  `exists_orderIso_domainCFApproxSpace_of_isBcPoset`,
  `isContinuousSemilattice_iff_exists_cfApproxSpace`,
  `isContinuousSupSemilattice_iff_exists_cfApproxSpace`,
  `isContinuousDomain_and_hasBotElem_iff_exists_cfApproxSpace`,
  `isContinuousDomain_and_hasTopElem_iff_exists_cfApproxSpace`,
  `isContinuousLattice_iff_exists_cfApproxSpace`, `isBcDomain_iff_exists_cfApproxSpace`.
- `\label{dn-cf-tga}` (Definition 4.3, line 559) and Remark 4.4 (line 561): `IsTopCFApproxSpace`,
  `isTopCFApproxSpace_def`, `isTopCFApproxSpace_iff`, `TopCFApproxSpace`,
  `TopCFApproxSpace.isTopologicalGASpace`, `TopCFApproxSpace.isTopCFApproxSpace`,
  `IsTopCFApproxSpace.toTopCFApproxSpace`, `TopCFApproxSpace.subset_gaUpperApprox`,
  `IsTopCFApproxSpace.isCFApproxSpace`, `TopCFApproxSpace.toCFApproxSpace`,
  `TopCFApproxSpace.toCFApproxSpace_rel`, `TopCFApproxSpace.toCFApproxSpace_family`.
- `\label{pn-cfga-way}` (Proposition 4.5, lines 563–565): `TopCFApproxSpace.wayBelow_cfClosed_iff`,
  `TopCFApproxSpace.isCompactElement_cfClosed_iff`, `TopCFApproxSpace.compactElements_cfClosed_eq`,
  `TopCFApproxSpace.compactElementsOrderIsoUpperApproxFamily`,
  `TopCFApproxSpace.coe_compactElementsOrderIsoUpperApproxFamily_apply`.
- `\label{tm-tpf-agl}` (Theorem 4.6, lines 567–571):
  `TopCFApproxSpace.instIsAlgebraicPreorderCFClosed`, `TopCFApproxSpace.isAlgebraicDomain_cfClosed`,
  `compactTopCFApproxSpace`, `compactTopCFApproxSpace_rel`, `compactTopCFApproxSpace_family`,
  `gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest`,
  `upperApproxFamilySet_compactTopCFApproxSpace`, `compactElementsOrderIsoTopUpperApproxFamily`,
  `coe_compactElementsOrderIsoTopUpperApproxFamily_apply`, `compactLe_subset_iff`,
  `isCFClosed_compactTopCFApproxSpace_compactLe`, `cfClosedSets_compactTopCFApproxSpace`,
  `algebraicDomainOrderIsoTopCFClosed`, `coe_algebraicDomainOrderIsoTopCFClosed_apply`,
  `isAlgebraicDomain_of_orderIso_topCFClosed`, `isAlgebraicDomain_iff_exists_topCFApproxSpace`.
- `\label{lm-asl}` (Lemma 4.7, lines 573–575) and `\label{tm-CMF-CSL}` (Theorem 4.8,
  lines 577–583): `isArithmeticSemilattice_of_hasBinaryInf_compactElements`,
  `TopCFApproxSpace.isArithmeticSemilattice_cfClosed`,
  `hasBinaryInf_compactElements_of_isArithmeticSemilattice`,
  `hasBinaryInf_upperApproxFamily_compactTopCFApproxSpace`,
  `exists_orderIso_compactTopCFApproxSpace_of_isArithmeticSemilattice`,
  `isArithmeticSemilattice_iff_exists_topCFApproxSpace`.
- Non-vacuity and separation witnesses: `isCusl_upperApproxFamily_example35CFApproxSpace`,
  `isBcDomain_cfClosed_example35CFApproxSpace`, `not_hasTopElem_cfClosed_example35CFApproxSpace`,
  `isCompactElement_set_iff_finite`, `compactElements_set_eq_finite`,
  `isArithmeticSemilattice_set`, `isArithmeticSemilattice_set_nat`.
-/

@[expose] public section

universe u v

open Set

namespace Papers.arxiv_2211_17099

/-! ### Basis-to-Domain Transfer Properties -/

/-- Given `B : Set L` and `x y : L`, the approximating set
$\{a \wedge_B b \mid a \in B \cap \twoheaddownarrow x,\; b \in B \cap \twoheaddownarrow y\}$
of greatest lower bounds in `↥B` of pairs `a, b : ↥B` way below `x` and `y`. -/
def basisInfApproxSet {L : Type*} [Preorder L] (B : Set L) (x y : L) : Set L :=
  {w : L | ∃ a : ↥B, Order.WayBelow (a : L) x ∧ ∃ b : ↥B, Order.WayBelow (b : L) y ∧
    ∃ m : ↥B, IsGLB ({a, b} : Set ↥B) m ∧ w = (m : L)}
/-- Unfolding equation for `basisInfApproxSet`. -/
theorem basisInfApproxSet_def {L : Type*} [Preorder L] (B : Set L) (x y : L) :
    basisInfApproxSet B x y = {w : L | ∃ a : ↥B, Order.WayBelow (a : L) x ∧
      ∃ b : ↥B, Order.WayBelow (b : L) y ∧ ∃ m : ↥B, IsGLB ({a, b} : Set ↥B) m ∧ w = (m : L)} := rfl
/-- Membership in `basisInfApproxSet B x y`. -/
@[simp, grind =] theorem mem_basisInfApproxSet_iff {L : Type*} [Preorder L] {B : Set L}
    {x y w : L} : w ∈ basisInfApproxSet B x y ↔ ∃ a : ↥B, Order.WayBelow (a : L) x ∧
      ∃ b : ↥B, Order.WayBelow (b : L) y ∧ ∃ m : ↥B, IsGLB ({a, b} : Set ↥B) m ∧ w = (m : L) :=
  Iff.rfl

/-- If `B` is a domain basis of `L` and `↥B` has binary infima, `basisInfApproxSet B x y` is
nonempty. -/
theorem nonempty_basisInfApproxSet {L : Type*} [Preorder L] {B : Set L} (hB : IsDomainBasis B)
    (hInf : HasBinaryInf ↥B) (x y : L) : (basisInfApproxSet B x y).Nonempty := by
  obtain ⟨a, haB, hax⟩ := hB.nonempty_inter_wayBelowLower x
  obtain ⟨b, hbB, hby⟩ := hB.nonempty_inter_wayBelowLower y
  obtain ⟨m, hm⟩ := hasBinaryInf_iff.mp hInf ⟨a, haB⟩ ⟨b, hbB⟩
  exact ⟨(m : L), ⟨a, haB⟩, mem_wayBelowLower_iff.mp hax,
    ⟨b, hbB⟩, mem_wayBelowLower_iff.mp hby, m, hm, rfl⟩
/-- If `B` is a domain basis of `L` and `↥B` has binary infima, `basisInfApproxSet B x y` is
upward-directed. -/
theorem directedOn_basisInfApproxSet {L : Type*} [Preorder L] {B : Set L} (hB : IsDomainBasis B)
    (hInf : HasBinaryInf ↥B) (x y : L) : DirectedOn (· ≤ ·) (basisInfApproxSet B x y) := by
  rintro _ ⟨a₁, ha₁x, b₁, hb₁y, m₁, hm₁, rfl⟩ _ ⟨a₂, ha₂x, b₂, hb₂y, m₂, hm₂, rfl⟩
  obtain ⟨a₃, ⟨ha₃B, ha₃x⟩, ha₁₃, ha₂₃⟩ := hB.directedOn_inter_wayBelowLower x
    a₁.1 ⟨a₁.2, mem_wayBelowLower_iff.mpr ha₁x⟩ a₂.1 ⟨a₂.2, mem_wayBelowLower_iff.mpr ha₂x⟩
  obtain ⟨b₃, ⟨hb₃B, hb₃y⟩, hb₁₃, hb₂₃⟩ := hB.directedOn_inter_wayBelowLower y
    b₁.1 ⟨b₁.2, mem_wayBelowLower_iff.mpr hb₁y⟩ b₂.1 ⟨b₂.2, mem_wayBelowLower_iff.mpr hb₂y⟩
  obtain ⟨m₃, hm₃⟩ := hasBinaryInf_iff.mp hInf ⟨a₃, ha₃B⟩ ⟨b₃, hb₃B⟩
  have hle₁ : m₁ ≤ m₃ := hm₃.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
    (fun h ↦ h ▸ (hm₁.1 (mem_insert a₁ {b₁})).trans ha₁₃)
    (fun h ↦ mem_singleton_iff.mp h ▸ (hm₁.1 (mem_insert_of_mem a₁ (mem_singleton b₁))).trans hb₁₃)
  have hle₂ : m₂ ≤ m₃ := hm₃.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
    (fun h ↦ h ▸ (hm₂.1 (mem_insert a₂ {b₂})).trans ha₂₃)
    (fun h ↦ mem_singleton_iff.mp h ▸ (hm₂.1 (mem_insert_of_mem a₂ (mem_singleton b₂))).trans hb₂₃)
  exact ⟨(m₃ : L), ⟨⟨a₃, ha₃B⟩, mem_wayBelowLower_iff.mp ha₃x,
    ⟨b₃, hb₃B⟩, mem_wayBelowLower_iff.mp hb₃y, m₃, hm₃, rfl⟩, hle₁, hle₂⟩

/-- If `B` is a domain basis of `L`, `↥B` has binary infima, and `u : L` is a least upper bound of
`basisInfApproxSet B x y`, then `u` is a greatest lower bound of `{x, y}` in `L`. -/
theorem isGLB_of_isLUB_basisInfApproxSet {L : Type*} [Preorder L] {B : Set L}
    (hB : IsDomainBasis B) (hInf : HasBinaryInf ↥B) {x y u : L}
    (hu : IsLUB (basisInfApproxSet B x y) u) : IsGLB {x, y} u := by
  refine ⟨fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · rcases mem_insert_iff.mp hw with rfl | hwy
    · refine hu.2 ?_; rintro _ ⟨a, hax, b, _, m, hm, rfl⟩
      exact (Subtype.coe_le_coe.mpr (hm.1 (mem_insert a {b}))).trans (wayBelow_le hax)
    · rw [mem_singleton_iff.mp hwy]; refine hu.2 ?_; rintro _ ⟨a, _, b, hby, m, hm, rfl⟩
      exact (Subtype.coe_le_coe.mpr (hm.1 (mem_insert_of_mem a (mem_singleton b)))).trans
        (wayBelow_le hby)
  · refine (hB.isLUB_inter_wayBelowLower z).2 fun t ⟨htB, htz⟩ ↦ ?_
    have htx := wayBelow_of_le_of_wayBelow_of_le le_rfl (mem_wayBelowLower_iff.mp htz)
      (hz (mem_insert x {y}))
    have hty := wayBelow_of_le_of_wayBelow_of_le le_rfl (mem_wayBelowLower_iff.mp htz)
      (hz (mem_insert_of_mem x (mem_singleton y)))
    obtain ⟨t₁, ⟨ht₁B, ht₁x⟩, htt₁⟩ := htx x (hB.nonempty_inter_wayBelowLower x)
      (hB.directedOn_inter_wayBelowLower x) (hB.isLUB_inter_wayBelowLower x) le_rfl
    obtain ⟨t₂, ⟨ht₂B, ht₂y⟩, htt₂⟩ := hty y (hB.nonempty_inter_wayBelowLower y)
      (hB.directedOn_inter_wayBelowLower y) (hB.isLUB_inter_wayBelowLower y) le_rfl
    obtain ⟨m, hm⟩ := hasBinaryInf_iff.mp hInf ⟨t₁, ht₁B⟩ ⟨t₂, ht₂B⟩
    have htm : (⟨t, htB⟩ : ↥B) ≤ m := hm.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
      (fun h ↦ h ▸ htt₁) (fun h ↦ mem_singleton_iff.mp h ▸ htt₂)
    exact (Subtype.coe_le_coe.mpr htm).trans (hu.1 ⟨⟨t₁, ht₁B⟩, mem_wayBelowLower_iff.mp ht₁x,
      ⟨t₂, ht₂B⟩, mem_wayBelowLower_iff.mp ht₂y, m, hm, rfl⟩)

/-- If `B` is a domain basis of a directed-complete preorder `L` and `↥B` has binary infima, then
`L` has binary infima. -/
theorem hasBinaryInf_of_isDomainBasis {L : Type*} [Preorder L] [Order.IsDirectedComplete L]
    {B : Set L} (hB : IsDomainBasis B) (hInf : HasBinaryInf ↥B) : HasBinaryInf L :=
  hasBinaryInf_iff.mpr fun x y ↦
    let hne := nonempty_basisInfApproxSet hB hInf x y
    let hdir := directedOn_basisInfApproxSet hB hInf x y
    ⟨Order.directedSup (basisInfApproxSet B x y) hne hdir,
      isGLB_of_isLUB_basisInfApproxSet hB hInf (Order.isLUB_directedSup hne hdir)⟩
/-- If `B` is a domain basis of a dcpo `L` and `↥B` has binary infima, then `L` is a continuous
semilattice. -/
theorem isContinuousSemilattice_of_isDomainBasis {L : Type*} [PartialOrder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) (hInf : HasBinaryInf ↥B) :
    IsContinuousSemilattice L :=
  isContinuousSemilattice_iff.mpr ⟨isContinuousDomain_iff.mpr
    ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩,
    hasBinaryInf_of_isDomainBasis hB hInf⟩

private lemma exists_isLUB_pair_of_isDomainBasis {L : Type*} [Preorder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) {x y : L}
    (hjoin : ∀ a b : ↥B, Order.WayBelow (a : L) x → Order.WayBelow (b : L) y →
      ∃ j : ↥B, IsLUB ({a, b} : Set ↥B) j) : ∃ u : L, IsLUB {x, y} u := by
  let D : Set L := {w : L | ∃ a : ↥B, Order.WayBelow (a : L) x ∧
    ∃ b : ↥B, Order.WayBelow (b : L) y ∧ ∃ j : ↥B, IsLUB ({a, b} : Set ↥B) j ∧ w = (j : L)}
  have hne : D.Nonempty := by
    obtain ⟨a, haB, hax⟩ := hB.nonempty_inter_wayBelowLower x
    obtain ⟨b, hbB, hby⟩ := hB.nonempty_inter_wayBelowLower y
    obtain ⟨j, hj⟩ :=
      hjoin ⟨a, haB⟩ ⟨b, hbB⟩ (mem_wayBelowLower_iff.mp hax) (mem_wayBelowLower_iff.mp hby)
    exact ⟨(j : L), ⟨a, haB⟩, mem_wayBelowLower_iff.mp hax,
      ⟨b, hbB⟩, mem_wayBelowLower_iff.mp hby, j, hj, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨a₁, ha₁x, b₁, hb₁y, j₁, hj₁, rfl⟩ _ ⟨a₂, ha₂x, b₂, hb₂y, j₂, hj₂, rfl⟩
    obtain ⟨a₃, ⟨ha₃B, ha₃x⟩, ha₁₃, ha₂₃⟩ := hB.directedOn_inter_wayBelowLower x
      a₁.1 ⟨a₁.2, mem_wayBelowLower_iff.mpr ha₁x⟩ a₂.1 ⟨a₂.2, mem_wayBelowLower_iff.mpr ha₂x⟩
    obtain ⟨b₃, ⟨hb₃B, hb₃y⟩, hb₁₃, hb₂₃⟩ := hB.directedOn_inter_wayBelowLower y
      b₁.1 ⟨b₁.2, mem_wayBelowLower_iff.mpr hb₁y⟩ b₂.1 ⟨b₂.2, mem_wayBelowLower_iff.mpr hb₂y⟩
    obtain ⟨j₃, hj₃⟩ :=
      hjoin ⟨a₃, ha₃B⟩ ⟨b₃, hb₃B⟩ (mem_wayBelowLower_iff.mp ha₃x) (mem_wayBelowLower_iff.mp hb₃y)
    have hle₁ : j₁ ≤ j₃ := hj₁.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
      (fun h ↦ h ▸ (Subtype.mk_le_mk.mpr ha₁₃).trans (hj₃.1 (mem_insert _ _)))
      (fun h ↦ mem_singleton_iff.mp h ▸
        (Subtype.mk_le_mk.mpr hb₁₃).trans (hj₃.1 (mem_insert_of_mem _ (mem_singleton _))))
    have hle₂ : j₂ ≤ j₃ := hj₂.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
      (fun h ↦ h ▸ (Subtype.mk_le_mk.mpr ha₂₃).trans (hj₃.1 (mem_insert _ _)))
      (fun h ↦ mem_singleton_iff.mp h ▸
        (Subtype.mk_le_mk.mpr hb₂₃).trans (hj₃.1 (mem_insert_of_mem _ (mem_singleton _))))
    exact ⟨(j₃ : L), ⟨⟨a₃, ha₃B⟩, mem_wayBelowLower_iff.mp ha₃x,
      ⟨b₃, hb₃B⟩, mem_wayBelowLower_iff.mp hb₃y, j₃, hj₃, rfl⟩, hle₁, hle₂⟩
  let u : L := Order.directedSup D hne hdir
  have hu : IsLUB D u := Order.isLUB_directedSup hne hdir
  refine ⟨u, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · rcases mem_insert_iff.mp hw with rfl | hwy
    · obtain ⟨b, hbB, hby⟩ := hB.nonempty_inter_wayBelowLower y
      refine (hB.isLUB_inter_wayBelowLower w).2 fun a ⟨haB, haw⟩ ↦ ?_
      obtain ⟨j, hj⟩ :=
        hjoin ⟨a, haB⟩ ⟨b, hbB⟩ (mem_wayBelowLower_iff.mp haw) (mem_wayBelowLower_iff.mp hby)
      exact (Subtype.coe_le_coe.mpr (hj.1 (mem_insert _ _))).trans
        (hu.1 ⟨⟨a, haB⟩, mem_wayBelowLower_iff.mp haw,
          ⟨b, hbB⟩, mem_wayBelowLower_iff.mp hby, j, hj, rfl⟩)
    · rw [mem_singleton_iff.mp hwy]
      obtain ⟨a, haB, hax⟩ := hB.nonempty_inter_wayBelowLower x
      refine (hB.isLUB_inter_wayBelowLower y).2 fun b ⟨hbB, hby⟩ ↦ ?_
      obtain ⟨j, hj⟩ :=
        hjoin ⟨a, haB⟩ ⟨b, hbB⟩ (mem_wayBelowLower_iff.mp hax) (mem_wayBelowLower_iff.mp hby)
      exact (Subtype.coe_le_coe.mpr (hj.1 (mem_insert_of_mem _ (mem_singleton _)))).trans
        (hu.1 ⟨⟨a, haB⟩, mem_wayBelowLower_iff.mp hax,
          ⟨b, hbB⟩, mem_wayBelowLower_iff.mp hby, j, hj, rfl⟩)
  · refine hu.2 ?_; rintro _ ⟨a, hax, b, hby, j, hj, rfl⟩
    have haz := wayBelow_of_le_of_wayBelow_of_le le_rfl hax (hz (mem_insert x {y}))
    have hbz := wayBelow_of_le_of_wayBelow_of_le le_rfl hby
      (hz (mem_insert_of_mem x (mem_singleton y)))
    obtain ⟨t, ⟨htB, htz⟩, hat, hbt⟩ := hB.directedOn_inter_wayBelowLower z
      a.1 ⟨a.2, mem_wayBelowLower_iff.mpr haz⟩ b.1 ⟨b.2, mem_wayBelowLower_iff.mpr hbz⟩
    have hjt : j ≤ ⟨t, htB⟩ := hj.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
      (fun h ↦ h ▸ hat) (fun h ↦ mem_singleton_iff.mp h ▸ hbt)
    exact (Subtype.coe_le_coe.mpr hjt).trans (wayBelow_le (mem_wayBelowLower_iff.mp htz))

/-- If `B` is a domain basis of a directed-complete preorder `L` and `↥B` has binary suprema, then
`L` has binary suprema. -/
theorem hasBinarySup_of_isDomainBasis {L : Type*} [Preorder L] [Order.IsDirectedComplete L]
    {B : Set L} (hB : IsDomainBasis B) (hSup : HasBinarySup ↥B) : HasBinarySup L :=
  hasBinarySup_iff.mpr fun _ _ ↦
    exists_isLUB_pair_of_isDomainBasis hB fun a b _ _ ↦ hasBinarySup_iff.mp hSup a b
/-- If `B` is a domain basis of a dcpo `L` and `↥B` has binary suprema, then `L` is a continuous
sup-semilattice. -/
theorem isContinuousSupSemilattice_of_isDomainBasis {L : Type*} [PartialOrder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) (hSup : HasBinarySup ↥B) :
    IsContinuousSupSemilattice L :=
  isContinuousSupSemilattice_iff.mpr ⟨isContinuousDomain_iff.mpr
    ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩,
    hasBinarySup_of_isDomainBasis hB hSup⟩

/-- If `B` is a domain basis of a preorder `L` and `↥B` has a bottom element, then `L` has a bottom
element. -/
theorem hasBotElem_of_isDomainBasis {L : Type*} [Preorder L] {B : Set L} (hB : IsDomainBasis B)
    (hBot : HasBotElem ↥B) : HasBotElem L := by
  obtain ⟨b, hb⟩ := hasBotElem_iff.mp hBot
  refine hasBotElem_iff.mpr ⟨(b : L), fun x ↦ ?_⟩
  obtain ⟨d, hdB, hdx⟩ := hB.nonempty_inter_wayBelowLower x
  exact (Subtype.coe_le_coe.mpr (hb ⟨d, hdB⟩)).trans (wayBelow_le (mem_wayBelowLower_iff.mp hdx))
/-- If `B` is a domain basis of a dcpo `L` and `↥B` has a bottom element, then `L` is a continuous
domain with a bottom element. -/
theorem isContinuousDomain_and_hasBotElem_of_isDomainBasis {L : Type*} [PartialOrder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) (hBot : HasBotElem ↥B) :
    IsContinuousDomain L ∧ HasBotElem L :=
  ⟨isContinuousDomain_iff.mpr
    ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩,
  hasBotElem_of_isDomainBasis hB hBot⟩

/-- If `B` is a domain basis of a preorder `L` and `↥B` has a top element, then `L` has a top
element. -/
theorem hasTopElem_of_isDomainBasis {L : Type*} [Preorder L] {B : Set L} (hB : IsDomainBasis B)
    (hTop : HasTopElem ↥B) : HasTopElem L := by
  obtain ⟨t, ht⟩ := hasTopElem_iff.mp hTop
  exact hasTopElem_iff.mpr ⟨(t : L), fun x ↦
    (hB.isLUB_inter_wayBelowLower x).2 fun d ⟨hdB, _⟩ ↦ ht ⟨d, hdB⟩⟩
/-- If `B` is a domain basis of a dcpo `L` and `↥B` has a top element, then `L` is a continuous
domain with a top element. -/
theorem isContinuousDomain_and_hasTopElem_of_isDomainBasis {L : Type*} [PartialOrder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) (hTop : HasTopElem ↥B) :
    IsContinuousDomain L ∧ HasTopElem L :=
  ⟨isContinuousDomain_iff.mpr
    ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩,
  hasTopElem_of_isDomainBasis hB hTop⟩

private lemma isLUB_insert_of_isLUB {L : Type*} [Preorder L] {s : Set L} {x u₁ u : L}
    (hu₁ : IsLUB s u₁) (hu : IsLUB {x, u₁} u) : IsLUB (insert x s) u :=
  ⟨fun _ hy ↦ (mem_insert_iff.mp hy).elim (fun h ↦ h ▸ hu.1 (mem_insert x {u₁}))
      (fun h ↦ (hu₁.1 h).trans (hu.1 (mem_insert_of_mem x (mem_singleton u₁)))),
    fun _ hw ↦ hu.2 fun _ hy ↦ (mem_insert_iff.mp hy).elim (fun h ↦ h ▸ hw (mem_insert x s))
      (fun h ↦ mem_singleton_iff.mp h ▸ hu₁.2 fun _ hz ↦ hw (mem_insert_of_mem x hz))⟩

/-- Every directed-complete preorder with binary suprema and a bottom element has least upper
bounds for all subsets. -/
theorem isCompleteLatticePoset_of_isDirectedComplete_of_hasBinarySup_of_hasBotElem
    {L : Type*} [Preorder L] [Order.IsDirectedComplete L]
    (hSup : HasBinarySup L) (hBot : HasBotElem L) : IsCompleteLatticePoset L := by
  obtain ⟨b₀, hb₀⟩ := hasBotElem_iff.mp hBot
  have hfin : ∀ ⦃F : Set L⦄, F.Finite → ∃ u : L, IsLUB F u := fun {F} hF ↦ by
    refine Set.Finite.induction_on (motive := fun s _ ↦ ∃ u : L, IsLUB s u) F hF
      ⟨b₀, fun _ h ↦ False.elim h, fun w _ ↦ hb₀ w⟩ ?_
    rintro x s _ _ ⟨u₁, hu₁⟩; obtain ⟨u, hu⟩ := hasBinarySup_iff.mp hSup x u₁
    exact ⟨u, isLUB_insert_of_isLUB hu₁ hu⟩
  refine isCompleteLatticePoset_iff.mpr fun A ↦ ?_
  let D : Set L := {u : L | ∃ F : Set L, F.Finite ∧ F ⊆ A ∧ IsLUB F u}
  have hne : D.Nonempty :=
    ⟨b₀, ∅, finite_empty, empty_subset A, fun _ h ↦ False.elim h, fun w _ ↦ hb₀ w⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro u₁ ⟨F₁, hF₁fin, hF₁A, hu₁⟩ u₂ ⟨F₂, hF₂fin, hF₂A, hu₂⟩
    obtain ⟨u₃, hu₃⟩ := hfin (hF₁fin.union hF₂fin)
    exact ⟨u₃, ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, union_subset hF₁A hF₂A, hu₃⟩,
      hu₁.2 fun x hx ↦ hu₃.1 (subset_union_left hx),
      hu₂.2 fun x hx ↦ hu₃.1 (subset_union_right hx)⟩
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hne hdir
  exact ⟨u, fun a ha ↦ hu.1 ⟨{a}, finite_singleton a, singleton_subset_iff.mpr ha, isLUB_singleton⟩,
    fun w hw ↦ hu.2 fun _ ⟨_, _, hFA, hv⟩ ↦ hv.2 fun x hx ↦ hw (hFA hx)⟩
/-- If `B` is a domain basis of a dcpo `L` and `↥B` has binary suprema and a bottom element, then
`L` is a continuous lattice. -/
theorem isContinuousLattice_of_isDomainBasis {L : Type*} [PartialOrder L]
    [Order.IsDirectedComplete L] {B : Set L} (hB : IsDomainBasis B) (hSup : HasBinarySup ↥B)
    (hBot : HasBotElem ↥B) : IsContinuousLattice L :=
  isContinuousLattice_iff.mpr ⟨isContinuousDomain_iff.mpr
    ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩,
    isCompleteLatticePoset_of_isDirectedComplete_of_hasBinarySup_of_hasBotElem
      (hasBinarySup_of_isDomainBasis hB hSup) (hasBotElem_of_isDomainBasis hB hBot)⟩

/-- If `B` is a domain basis of a directed-complete preorder `L` and `↥B` is a cusl, then `L` is a
cusl. -/
theorem isCusl_of_isDomainBasis {L : Type*} [Preorder L] [Order.IsDirectedComplete L] {B : Set L}
    (hB : IsDomainBasis B) (hCusl : IsCusl ↥B) : IsCusl L := by
  have hpair : ∀ {x y z : L}, x ≤ z → y ≤ z → ∃ u : L, IsLUB {x, y} u := fun {x y z} hxz hyz ↦
    exists_isLUB_pair_of_isDomainBasis hB fun a b hax hby ↦ by
      have haz := wayBelow_of_le_of_wayBelow_of_le le_rfl hax hxz
      have hbz := wayBelow_of_le_of_wayBelow_of_le le_rfl hby hyz
      obtain ⟨c, ⟨hcB, _⟩, hac, hbc⟩ := hB.directedOn_inter_wayBelowLower z
        a.1 ⟨a.2, mem_wayBelowLower_iff.mpr haz⟩ b.1 ⟨b.2, mem_wayBelowLower_iff.mpr hbz⟩
      refine isCusl_iff.mp hCusl ((finite_singleton b).insert a) ⟨⟨c, hcB⟩, fun t ht ↦ ?_⟩
      exact (mem_insert_iff.mp ht).elim (fun h ↦ h ▸ hac) (fun h ↦ mem_singleton_iff.mp h ▸ hbc)
  rw [isCusl_iff]; intro A hAfin hAbdd
  refine Set.Finite.induction_on (motive := fun s _ ↦ BddAbove s → ∃ u : L, IsLUB s u) A hAfin
    (fun ⟨z, _⟩ ↦ ?_) (fun {x s} _ _ ih ⟨z, hz⟩ ↦ ?_) hAbdd
  · obtain ⟨c, hcB, _⟩ := hB.nonempty_inter_wayBelowLower z
    obtain ⟨b₀, hb₀⟩ := isCusl_iff.mp hCusl finite_empty ⟨⟨c, hcB⟩, fun _ h ↦ False.elim h⟩
    have hbotB : HasBotElem ↥B := hasBotElem_iff.mpr ⟨b₀, fun _ ↦ hb₀.2 fun _ h ↦ False.elim h⟩
    obtain ⟨b, hb⟩ := hasBotElem_iff.mp (hasBotElem_of_isDomainBasis hB hbotB)
    exact ⟨b, fun _ h ↦ False.elim h, fun w _ ↦ hb w⟩
  · obtain ⟨u₁, hu₁⟩ := ih ⟨z, fun y hy ↦ hz (mem_insert_of_mem x hy)⟩
    obtain ⟨u, hu⟩ := hpair (hz (mem_insert x s)) (hu₁.2 fun y hy ↦ hz (mem_insert_of_mem x hy))
    exact ⟨u, isLUB_insert_of_isLUB hu₁ hu⟩

/-- Every directed-complete preorder that is a cusl is a bounded-complete preorder. -/
theorem isBcPoset_of_isDirectedComplete_of_isCusl {L : Type*} [Preorder L]
    [Order.IsDirectedComplete L] (hCusl : IsCusl L) : IsBcPoset L := by
  rw [isBcPoset_iff]; intro C ⟨z, hz⟩
  let D : Set L := {u : L | ∃ F : Set L, F.Finite ∧ F ⊆ C ∧ IsLUB F u}
  obtain ⟨u₀, hu₀⟩ := isCusl_iff.mp hCusl finite_empty ⟨z, fun _ h ↦ False.elim h⟩
  have hne : D.Nonempty := ⟨u₀, ∅, finite_empty, empty_subset C, hu₀⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro u₁ ⟨F₁, hF₁fin, hF₁C, hu₁⟩ u₂ ⟨F₂, hF₂fin, hF₂C, hu₂⟩
    have hF₁₂C : F₁ ∪ F₂ ⊆ C := union_subset hF₁C hF₂C
    obtain ⟨u₃, hu₃⟩ :=
      isCusl_iff.mp hCusl (hF₁fin.union hF₂fin) ⟨z, fun x hx ↦ hz (hF₁₂C hx)⟩
    exact ⟨u₃, ⟨F₁ ∪ F₂, hF₁fin.union hF₂fin, hF₁₂C, hu₃⟩,
      hu₁.2 fun x hx ↦ hu₃.1 (subset_union_left hx),
      hu₂.2 fun x hx ↦ hu₃.1 (subset_union_right hx)⟩
  obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hne hdir
  exact ⟨u, fun c hc ↦ hu.1 ⟨{c}, finite_singleton c, singleton_subset_iff.mpr hc, isLUB_singleton⟩,
    fun w hw ↦ hu.2 fun _ ⟨_, _, hFC, hv⟩ ↦ hv.2 fun x hx ↦ hw (hFC hx)⟩
/-- If `B` is a domain basis of a dcpo `L` and `↥B` is a cusl, then `L` is a bc-domain. -/
theorem isBcDomain_of_isDomainBasis {L : Type*} [PartialOrder L] [Order.IsDirectedComplete L]
    {B : Set L} (hB : IsDomainBasis B) (hCusl : IsCusl ↥B) : IsBcDomain L :=
  isBcDomain_iff.mpr ⟨isBcPoset_of_isDirectedComplete_of_isCusl (isCusl_of_isDomainBasis hB hCusl),
    isContinuousDomain_iff.mpr
      ⟨inferInstance, isContinuousPreorder_iff_exists_isDomainBasis.mpr ⟨B, hB⟩⟩⟩

/-! ### Representations of Special Continuous Domains via CF-Approximation Spaces -/

/-- Every complete lattice poset has binary suprema. -/
theorem IsCompleteLatticePoset.hasBinarySup {L : Type*} [Preorder L]
    (h : IsCompleteLatticePoset L) : HasBinarySup L :=
  hasBinarySup_iff.mpr fun x y ↦ isCompleteLatticePoset_iff.mp h {x, y}
/-- Every complete lattice poset has a bottom element. -/
theorem IsCompleteLatticePoset.hasBotElem {L : Type*} [Preorder L]
    (h : IsCompleteLatticePoset L) : HasBotElem L := by
  obtain ⟨b, hb⟩ := isCompleteLatticePoset_iff.mp h ∅
  exact hasBotElem_iff.mpr ⟨b, fun _ ↦ hb.2 fun _ hx ↦ False.elim hx⟩

/-- Binary infima on `↥(upperApproxFamilySet S)` make `CFClosed S` a continuous semilattice. -/
theorem CFApproxSpace.isContinuousSemilattice_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasBinaryInf ↥(upperApproxFamilySet S)) : IsContinuousSemilattice (CFClosed S) :=
  isContinuousSemilattice_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasBinaryInf_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- Binary suprema on `↥(upperApproxFamilySet S)` make `CFClosed S` a continuous sup-semilattice. -/
theorem CFApproxSpace.isContinuousSupSemilattice_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasBinarySup ↥(upperApproxFamilySet S)) : IsContinuousSupSemilattice (CFClosed S) :=
  isContinuousSupSemilattice_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasBinarySup_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- If `↥(upperApproxFamilySet S)` has a bottom element, `CFClosed S` has a bottom element. -/
theorem CFApproxSpace.hasBotElem_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasBotElem ↥(upperApproxFamilySet S)) : HasBotElem (CFClosed S) :=
  hasBotElem_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasBotElem_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- A bottom element on `↥(upperApproxFamilySet S)` makes `CFClosed S` a continuous domain with
bottom element. -/
theorem CFApproxSpace.isContinuousDomain_and_hasBotElem_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasBotElem ↥(upperApproxFamilySet S)) :
    IsContinuousDomain (CFClosed S) ∧ HasBotElem (CFClosed S) :=
  isContinuousDomain_and_hasBotElem_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasBotElem_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- If `↥(upperApproxFamilySet S)` has a top element, `CFClosed S` has a top element. -/
theorem CFApproxSpace.hasTopElem_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasTopElem ↥(upperApproxFamilySet S)) : HasTopElem (CFClosed S) :=
  hasTopElem_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasTopElem_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- A top element on `↥(upperApproxFamilySet S)` makes `CFClosed S` a continuous domain with top
element. -/
theorem CFApproxSpace.isContinuousDomain_and_hasTopElem_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : HasTopElem ↥(upperApproxFamilySet S)) :
    IsContinuousDomain (CFClosed S) ∧ HasTopElem (CFClosed S) :=
  isContinuousDomain_and_hasTopElem_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasTopElem_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)
/-- Binary suprema and bottom on `↥(upperApproxFamilySet S)` make `CFClosed S` a continuous
lattice. -/
theorem CFApproxSpace.isContinuousLattice_cfClosed {U : Type u} (S : CFApproxSpace U)
    (hSup : HasBinarySup ↥(upperApproxFamilySet S))
    (hBot : HasBotElem ↥(upperApproxFamilySet S)) : IsContinuousLattice (CFClosed S) :=
  isContinuousLattice_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((hasBinarySup_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr hSup)
    ((hasBotElem_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr hBot)
/-- If `↥(upperApproxFamilySet S)` is a cusl, then `CFClosed S` is a bc-domain. -/
theorem CFApproxSpace.isBcDomain_cfClosed {U : Type u} (S : CFApproxSpace U)
    (h : IsCusl ↥(upperApproxFamilySet S)) : IsBcDomain (CFClosed S) :=
  isBcDomain_of_isDomainBasis (isDomainBasis_cfBasisSet S)
    ((isCusl_iff_of_orderIso (cfBasisSetOrderIsoUpperApproxFamily S)).mpr h)

/-- Binary infima on a continuous poset `L` transfer to `domainCFApproxSpace L`. -/
theorem hasBinaryInf_upperApproxFamily_domainCFApproxSpace {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (h : HasBinaryInf L) :
    HasBinaryInf ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  (hasBinaryInf_iff_of_orderIso (domainOrderIsoUpperApproxFamily L)).mp h
/-- Binary suprema on a continuous poset `L` transfer to `domainCFApproxSpace L`. -/
theorem hasBinarySup_upperApproxFamily_domainCFApproxSpace {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (h : HasBinarySup L) :
    HasBinarySup ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  (hasBinarySup_iff_of_orderIso (domainOrderIsoUpperApproxFamily L)).mp h
/-- A bottom element on a continuous poset `L` transfers to `domainCFApproxSpace L`. -/
theorem hasBotElem_upperApproxFamily_domainCFApproxSpace {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (h : HasBotElem L) :
    HasBotElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  (hasBotElem_iff_of_orderIso (domainOrderIsoUpperApproxFamily L)).mp h
/-- A top element on a continuous poset `L` transfers to `domainCFApproxSpace L`. -/
theorem hasTopElem_upperApproxFamily_domainCFApproxSpace {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (h : HasTopElem L) :
    HasTopElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  (hasTopElem_iff_of_orderIso (domainOrderIsoUpperApproxFamily L)).mp h
/-- Complete-lattice structure on a continuous poset `L` gives binary suprema and bottom on
`domainCFApproxSpace L`. -/
theorem hasBinarySup_and_hasBotElem_upperApproxFamily_domainCFApproxSpace {L : Type u}
    [PartialOrder L] [Order.IsContinuousPreorder L] (h : IsCompleteLatticePoset L) :
    HasBinarySup ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      HasBotElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  ⟨hasBinarySup_upperApproxFamily_domainCFApproxSpace h.hasBinarySup,
    hasBotElem_upperApproxFamily_domainCFApproxSpace h.hasBotElem⟩
/-- Bounded-completeness on a continuous poset `L` makes the upper-approximation family of
`domainCFApproxSpace L` a cusl. -/
theorem isCusl_upperApproxFamily_domainCFApproxSpace {L : Type u} [PartialOrder L]
    [Order.IsContinuousPreorder L] (h : IsBcPoset L) :
    IsCusl ↥(upperApproxFamilySet (domainCFApproxSpace L)) :=
  (isCusl_iff_of_orderIso (domainOrderIsoUpperApproxFamily L)).mp h.isCusl

/-- Canonical representation of a continuous semilattice `L` via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_hasBinaryInf {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hInf : HasBinaryInf L) :
    HasBinaryInf ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) :=
  ⟨hasBinaryInf_upperApproxFamily_domainCFApproxSpace hInf, ⟨domainOrderIsoCFClosed L⟩⟩
/-- Canonical representation of a continuous sup-semilattice `L` via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_hasBinarySup {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hSup : HasBinarySup L) :
    HasBinarySup ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) :=
  ⟨hasBinarySup_upperApproxFamily_domainCFApproxSpace hSup, ⟨domainOrderIsoCFClosed L⟩⟩
/-- Canonical representation of a continuous domain `L` with bottom via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_hasBotElem {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hBot : HasBotElem L) :
    HasBotElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) :=
  ⟨hasBotElem_upperApproxFamily_domainCFApproxSpace hBot, ⟨domainOrderIsoCFClosed L⟩⟩
/-- Canonical representation of a continuous domain `L` with top via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_hasTopElem {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hTop : HasTopElem L) :
    HasTopElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) :=
  ⟨hasTopElem_upperApproxFamily_domainCFApproxSpace hTop, ⟨domainOrderIsoCFClosed L⟩⟩
/-- Canonical representation of a continuous lattice `L` via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_isCompleteLatticePoset {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hCL : IsCompleteLatticePoset L) :
    HasBinarySup ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      HasBotElem ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) := by
  obtain ⟨hSup, hBot⟩ := hasBinarySup_and_hasBotElem_upperApproxFamily_domainCFApproxSpace hCL
  exact ⟨hSup, hBot, ⟨domainOrderIsoCFClosed L⟩⟩
/-- Canonical representation of a bc-domain `L` via `domainCFApproxSpace L`. -/
theorem exists_orderIso_domainCFApproxSpace_of_isBcPoset {L : Type u} [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsContinuousPreorder L] (hBc : IsBcPoset L) :
    IsCusl ↥(upperApproxFamilySet (domainCFApproxSpace L)) ∧
      Nonempty (L ≃o CFClosed (domainCFApproxSpace L)) :=
  ⟨isCusl_upperApproxFamily_domainCFApproxSpace hBc, ⟨domainOrderIsoCFClosed L⟩⟩

/-- *Representation theorem for continuous semilattices* via CF-approximation spaces. -/
theorem isContinuousSemilattice_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    IsContinuousSemilattice L ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      HasBinaryInf ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, S, hInf, ⟨e⟩⟩ ↦
    (isContinuousSemilattice_iff_of_orderIso e).mpr (S.isContinuousSemilattice_cfClosed hInf)⟩
  obtain ⟨hCD, hInf⟩ := isContinuousSemilattice_iff.mp h
  obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
  exact ⟨L, domainCFApproxSpace L, exists_orderIso_domainCFApproxSpace_of_hasBinaryInf hInf⟩
/-- *Representation theorem for continuous sup-semilattices* via CF-approximation spaces. -/
theorem isContinuousSupSemilattice_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    IsContinuousSupSemilattice L ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      HasBinarySup ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, S, hSup, ⟨e⟩⟩ ↦
    (isContinuousSupSemilattice_iff_of_orderIso e).mpr (S.isContinuousSupSemilattice_cfClosed hSup)⟩
  obtain ⟨hCD, hSup⟩ := isContinuousSupSemilattice_iff.mp h
  obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
  exact ⟨L, domainCFApproxSpace L, exists_orderIso_domainCFApproxSpace_of_hasBinarySup hSup⟩
/-- *Representation theorem for continuous domains with bottom element* via CF-approximation
spaces. -/
theorem isContinuousDomain_and_hasBotElem_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    (IsContinuousDomain L ∧ HasBotElem L) ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      HasBotElem ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun ⟨hCD, hBot⟩ ↦ ?_, fun ⟨_, S, hBot, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
    exact ⟨L, domainCFApproxSpace L, exists_orderIso_domainCFApproxSpace_of_hasBotElem hBot⟩
  · obtain ⟨hCD, hBotS⟩ := S.isContinuousDomain_and_hasBotElem_cfClosed hBot
    exact ⟨(isContinuousDomain_iff_of_orderIso e).mpr hCD, (hasBotElem_iff_of_orderIso e).mpr hBotS⟩
/-- *Representation theorem for continuous domains with top element* via CF-approximation spaces. -/
theorem isContinuousDomain_and_hasTopElem_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    (IsContinuousDomain L ∧ HasTopElem L) ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      HasTopElem ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun ⟨hCD, hTop⟩ ↦ ?_, fun ⟨_, S, hTop, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
    exact ⟨L, domainCFApproxSpace L, exists_orderIso_domainCFApproxSpace_of_hasTopElem hTop⟩
  · obtain ⟨hCD, hTopS⟩ := S.isContinuousDomain_and_hasTopElem_cfClosed hTop
    exact ⟨(isContinuousDomain_iff_of_orderIso e).mpr hCD, (hasTopElem_iff_of_orderIso e).mpr hTopS⟩
/-- *Representation theorem for continuous lattices* via CF-approximation spaces. -/
theorem isContinuousLattice_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    IsContinuousLattice L ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      HasBinarySup ↥(upperApproxFamilySet S) ∧
        HasBotElem ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, S, hSup, hBot, ⟨e⟩⟩ ↦
    (isContinuousLattice_iff_of_orderIso e).mpr (S.isContinuousLattice_cfClosed hSup hBot)⟩
  obtain ⟨hCD, hCL⟩ := isContinuousLattice_iff.mp h
  obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
  exact ⟨L, domainCFApproxSpace L,
    exists_orderIso_domainCFApproxSpace_of_isCompleteLatticePoset hCL⟩
/-- *Representation theorem for bc-domains* via CF-approximation spaces. -/
theorem isBcDomain_iff_exists_cfApproxSpace {L : Type u} [PartialOrder L] :
    IsBcDomain L ↔ ∃ (U : Type u) (S : CFApproxSpace U),
      IsCusl ↥(upperApproxFamilySet S) ∧ Nonempty (L ≃o CFClosed S) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, S, hCusl, ⟨e⟩⟩ ↦
    (isBcDomain_iff_of_orderIso e).mpr (S.isBcDomain_cfClosed hCusl)⟩
  obtain ⟨hBc, hCD⟩ := isBcDomain_iff.mp h
  obtain ⟨_, _⟩ := isContinuousDomain_iff.mp hCD
  exact ⟨L, domainCFApproxSpace L, exists_orderIso_domainCFApproxSpace_of_isBcPoset hBc⟩

/-! ### Topological CF-Approximation Spaces and Their Compact CF-Closed Sets -/

/-- Unbundled predicate asserting that `(U, R, ℱ)` is a *topological CF-approximation space*: `R` is
a preorder (`IsTopologicalGASpace R`) and every member of `ℱ` is finite. -/
def IsTopCFApproxSpace {U : Type*} (R : U → U → Prop) (ℱ : Set (Set U)) : Prop :=
  IsTopologicalGASpace R ∧ ∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite
/-- Unfolding equation for `IsTopCFApproxSpace`. -/
theorem isTopCFApproxSpace_def {U : Type*} (R : U → U → Prop) (ℱ : Set (Set U)) :
    IsTopCFApproxSpace R ℱ = (IsTopologicalGASpace R ∧ ∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite) := rfl
/-- Characterization of `IsTopCFApproxSpace`. -/
@[grind =] theorem isTopCFApproxSpace_iff {U : Type*} {R : U → U → Prop} {ℱ : Set (Set U)} :
    IsTopCFApproxSpace R ℱ ↔ IsTopologicalGASpace R ∧ ∀ ⦃F : Set U⦄, F ∈ ℱ → F.Finite := Iff.rfl

/-- Every topological CF-approximation space satisfies `IsCFApproxSpace`. -/
theorem IsTopCFApproxSpace.isCFApproxSpace {U : Type*} {R : U → U → Prop} {ℱ : Set (Set U)}
    (h : IsTopCFApproxSpace R ℱ) : IsCFApproxSpace R ℱ := by
  obtain ⟨hTop, hFin⟩ := isTopCFApproxSpace_iff.mp h
  obtain ⟨hRefl, hTrans⟩ := isTopologicalGASpace_iff.mp hTop
  exact isCFApproxSpace_iff.mpr ⟨hTrans, hFin, fun _ hF _ _ hKF ↦
    ⟨_, hF, hKF, reflexive_iff_subset_gaUpperApprox.mp hRefl _⟩⟩

/-- Bundled *topological CF-approximation space* on a universe `U`: a reflexive and transitive
binary relation `rel` on `U` paired with a family `family` of finite subsets of `U`. -/
@[ext]
structure TopCFApproxSpace (U : Type u) where
  /-- The underlying preorder relation $R$ on `U`. -/
  rel : U → U → Prop
  /-- The coordinating family $\mathcal{F}$ of finite subsets of `U`. -/
  family : Set (Set U)
  /-- Proof that `rel` is reflexive. -/
  refl_rel : Reflexive rel
  /-- Proof that `rel` is transitive. -/
  trans_rel : Transitive rel
  /-- Every set in `family` is finite. -/
  finite_mem : ∀ ⦃F : Set U⦄, F ∈ family → F.Finite

/-- Every `TopCFApproxSpace` has an underlying topological GA-space relation. -/
theorem TopCFApproxSpace.isTopologicalGASpace {U : Type u} (T : TopCFApproxSpace U) :
    IsTopologicalGASpace T.rel := isTopologicalGASpace_iff.mpr ⟨T.refl_rel, T.trans_rel⟩
/-- Every bundled `TopCFApproxSpace` satisfies `IsTopCFApproxSpace`. -/
theorem TopCFApproxSpace.isTopCFApproxSpace {U : Type u} (T : TopCFApproxSpace U) :
    IsTopCFApproxSpace T.rel T.family :=
  isTopCFApproxSpace_iff.mpr ⟨T.isTopologicalGASpace, T.finite_mem⟩
/-- Bundle an unbundled `IsTopCFApproxSpace` witness into a `TopCFApproxSpace`. -/
def IsTopCFApproxSpace.toTopCFApproxSpace {U : Type u} {R : U → U → Prop} {ℱ : Set (Set U)}
    (h : IsTopCFApproxSpace R ℱ) : TopCFApproxSpace U where
  rel := R
  family := ℱ
  refl_rel := by exact (isTopologicalGASpace_iff.mp (isTopCFApproxSpace_iff.mp h).1).1
  trans_rel := by exact (isTopologicalGASpace_iff.mp (isTopCFApproxSpace_iff.mp h).1).2
  finite_mem := by exact (isTopCFApproxSpace_iff.mp h).2
/-- Extensivity `X ⊆ gaUpperApprox T.rel X` in a topological CF-approximation space `T`. -/
theorem TopCFApproxSpace.subset_gaUpperApprox {U : Type u} (T : TopCFApproxSpace U) (X : Set U) :
    X ⊆ gaUpperApprox T.rel X := reflexive_iff_subset_gaUpperApprox.mp T.refl_rel X

/-- Forgetful coercion from a topological CF-approximation space to its underlying
CF-approximation space. -/
def TopCFApproxSpace.toCFApproxSpace {U : Type u} (T : TopCFApproxSpace U) : CFApproxSpace U where
  rel := T.rel
  family := T.family
  trans_rel := by exact T.trans_rel
  finite_mem := by exact T.finite_mem
  consistent_interp := by
    exact (isCFApproxSpace_iff.mp T.isTopCFApproxSpace.isCFApproxSpace).2.2
/-- The underlying relation of `T.toCFApproxSpace` is `T.rel`. -/
@[simp] theorem TopCFApproxSpace.toCFApproxSpace_rel {U : Type u} (T : TopCFApproxSpace U) :
    T.toCFApproxSpace.rel = T.rel := rfl
/-- The underlying family of `T.toCFApproxSpace` is `T.family`. -/
@[simp] theorem TopCFApproxSpace.toCFApproxSpace_family {U : Type u} (T : TopCFApproxSpace U) :
    T.toCFApproxSpace.family = T.family := rfl

/-- In a topological CF-approximation space `T`, `E₁` is way below `E₂` in
`CFClosed T.toCFApproxSpace` if and only if `(E₁ : Set U) ⊆ gaUpperApprox T.rel F` and
`gaUpperApprox T.rel F ⊆ (E₂ : Set U)` for some `F ∈ T.family`. -/
theorem TopCFApproxSpace.wayBelow_cfClosed_iff {U : Type u} {T : TopCFApproxSpace U}
    {E₁ E₂ : CFClosed T.toCFApproxSpace} :
    Order.WayBelow E₁ E₂ ↔
      ∃ F ∈ T.family, (E₁ : Set U) ⊆ gaUpperApprox T.rel F ∧
        gaUpperApprox T.rel F ⊆ (E₂ : Set U) := by
  rw [CFClosed.wayBelow_iff, T.toCFApproxSpace_family, T.toCFApproxSpace_rel]
  exact ⟨fun ⟨F, hF, hE₁F, hFE₂⟩ ↦ ⟨F, hF, hE₁F, E₂.gaUpperApprox_subset hFE₂⟩,
    fun ⟨F, hF, hE₁F, hFE₂⟩ ↦ ⟨F, hF, hE₁F, (T.subset_gaUpperApprox F).trans hFE₂⟩⟩
/-- In a topological CF-approximation space `T`, `E : CFClosed T.toCFApproxSpace` is compact if and
only if `(E : Set U) = gaUpperApprox T.rel F` for some `F ∈ T.family`. -/
theorem TopCFApproxSpace.isCompactElement_cfClosed_iff {U : Type u} {T : TopCFApproxSpace U}
    {E : CFClosed T.toCFApproxSpace} :
    IsCompactElement E ↔ ∃ F ∈ T.family, (E : Set U) = gaUpperApprox T.rel F := by
  rw [← Order.wayBelow_self_iff_isCompactElement, T.wayBelow_cfClosed_iff]
  exact ⟨fun ⟨F, hF, h₁, h₂⟩ ↦ ⟨F, hF, Subset.antisymm h₁ h₂⟩,
    fun ⟨F, hF, hEq⟩ ↦ ⟨F, hF, hEq.le, hEq.symm.le⟩⟩
/-- For any topological CF-approximation space `T`, the compact elements of
`CFClosed T.toCFApproxSpace` coincide with `cfBasisSet T.toCFApproxSpace`. -/
theorem TopCFApproxSpace.compactElements_cfClosed_eq {U : Type u} (T : TopCFApproxSpace U) :
    compactElements (CFClosed T.toCFApproxSpace) = cfBasisSet T.toCFApproxSpace := by
  ext E; rw [mem_compactElements_iff, T.isCompactElement_cfClosed_iff, mem_cfBasisSet_iff]
  refine ⟨fun ⟨F, hF, hEq⟩ ↦ ⟨F, hF, CFClosed.ext hEq⟩, fun ⟨F, hF, hEq⟩ ↦ ⟨F, hF, ?_⟩⟩
  rw [hEq, coe_upperApproxCFClosed, T.toCFApproxSpace_rel]

/-- Canonical order isomorphism between `↥(compactElements (CFClosed T.toCFApproxSpace))` and
`↥(upperApproxFamilySet T.toCFApproxSpace)` for a topological CF-approximation space `T`. -/
def TopCFApproxSpace.compactElementsOrderIsoUpperApproxFamily {U : Type u}
    (T : TopCFApproxSpace U) :
    ↥(compactElements (CFClosed T.toCFApproxSpace)) ≃o
      ↥(upperApproxFamilySet T.toCFApproxSpace) where
  toFun E := ⟨(E.1 : Set U), by
    obtain ⟨F, hF, hEq⟩ := T.isCompactElement_cfClosed_iff.mp (mem_compactElements_iff.mp E.2)
    exact mem_upperApproxFamilySet_iff.mpr ⟨F, hF, hEq.symm⟩⟩
  invFun X := ⟨⟨X.1, by
      obtain ⟨F, hF, hFX⟩ := mem_upperApproxFamilySet_iff.mp X.2
      exact hFX ▸ T.toCFApproxSpace.isCFClosed_gaUpperApprox hF⟩,
    by
      obtain ⟨F, hF, hFX⟩ := mem_upperApproxFamilySet_iff.mp X.2
      exact mem_compactElements_iff.mpr (T.isCompactElement_cfClosed_iff.mpr ⟨F, hF, hFX.symm⟩)⟩
  left_inv _ := by exact Subtype.ext (CFClosed.ext rfl)
  right_inv _ := by exact Subtype.ext rfl
  map_rel_iff' := Iff.rfl
/-- Underlying subset of `T.compactElementsOrderIsoUpperApproxFamily E`. -/
@[simp] theorem TopCFApproxSpace.coe_compactElementsOrderIsoUpperApproxFamily_apply {U : Type u}
    (T : TopCFApproxSpace U) (E : ↥(compactElements (CFClosed T.toCFApproxSpace))) :
    ((T.compactElementsOrderIsoUpperApproxFamily E :
      ↥(upperApproxFamilySet T.toCFApproxSpace)) : Set U) = (E.1 : Set U) := rfl

/-! ### Representation of Algebraic Domains via Topological CF-Approximation Spaces -/

/-- For any topological CF-approximation space `T`, `CFClosed T.toCFApproxSpace` is an algebraic
poset. -/
instance TopCFApproxSpace.instIsAlgebraicPreorderCFClosed {U : Type u} (T : TopCFApproxSpace U) :
    Order.IsAlgebraicPreorder (CFClosed T.toCFApproxSpace) := by
  rw [isAlgebraicPreorder_iff_isDomainBasis_compactElements, T.compactElements_cfClosed_eq]
  exact isDomainBasis_cfBasisSet T.toCFApproxSpace
/-- For any topological CF-approximation space `T`, `CFClosed T.toCFApproxSpace` is an algebraic
domain. -/
theorem TopCFApproxSpace.isAlgebraicDomain_cfClosed {U : Type u} (T : TopCFApproxSpace U) :
    IsAlgebraicDomain (CFClosed T.toCFApproxSpace) :=
  isAlgebraicDomain_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The canonical topological CF-approximation space `(K(L), ≤, ℱ_{K(L)})` on the subtype
`↥(compactElements L)` of compact elements of a poset `L`. -/
def compactTopCFApproxSpace (L : Type u) [PartialOrder L] :
    TopCFApproxSpace ↥(compactElements L) where
  rel := (· ≤ ·)
  family := toppedFiniteSubsets ↥(compactElements L)
  refl_rel := by exact reflexive_iff.mpr fun _ ↦ le_rfl
  trans_rel := by exact transitive_iff.mpr fun _ _ _ ↦ le_trans
  finite_mem := by exact fun _ hF ↦ (mem_toppedFiniteSubsets_iff.mp hF).1
/-- Underlying relation of `compactTopCFApproxSpace L`. -/
@[simp] theorem compactTopCFApproxSpace_rel (L : Type u) [PartialOrder L] :
    (compactTopCFApproxSpace L).rel =
      ((· ≤ ·) : ↥(compactElements L) → ↥(compactElements L) → Prop) := rfl
/-- Underlying family of `compactTopCFApproxSpace L`. -/
@[simp] theorem compactTopCFApproxSpace_family (L : Type u) [PartialOrder L] :
    (compactTopCFApproxSpace L).family = toppedFiniteSubsets ↥(compactElements L) := rfl

/-- If `c` is greatest in `F`, the upper approximation of `F` in `compactTopCFApproxSpace L` is
`Set.Iic c`. -/
theorem gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest {L : Type u} [PartialOrder L]
    {F : Set ↥(compactElements L)} {c : ↥(compactElements L)} (hc : IsGreatest F c) :
    gaUpperApprox (compactTopCFApproxSpace L).rel F = Set.Iic c := by
  ext k; rw [mem_gaUpperApprox_iff, compactTopCFApproxSpace_rel, Set.mem_Iic]
  exact ⟨fun ⟨y, hyF, hky⟩ ↦ hky.trans (hc.2 hyF), fun hkc ↦ ⟨c, hc.1, hkc⟩⟩
/-- For any poset `L`, the upper-approximation family of
`(compactTopCFApproxSpace L).toCFApproxSpace` equals `{Set.Iic c | c : ↥(compactElements L)}`. -/
theorem upperApproxFamilySet_compactTopCFApproxSpace (L : Type u) [PartialOrder L] :
    upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace =
      Set.range (Set.Iic : ↥(compactElements L) → Set ↥(compactElements L)) := by
  ext X; rw [mem_upperApproxFamilySet_iff, TopCFApproxSpace.toCFApproxSpace_rel,
    TopCFApproxSpace.toCFApproxSpace_family, compactTopCFApproxSpace_family, mem_range]
  exact ⟨fun ⟨_, hF, hX⟩ ↦ let ⟨_, c, hc⟩ := mem_toppedFiniteSubsets_iff.mp hF
      ⟨c, hX ▸ (gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc).symm⟩,
    fun ⟨c, hX⟩ ↦ ⟨{c}, singleton_mem_toppedFiniteSubsets c,
      hX ▸ gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest isGreatest_singleton⟩⟩

/-- Canonical order isomorphism `↥(compactElements L) ≃o` the upper-approximation family of
`(compactTopCFApproxSpace L).toCFApproxSpace` sending `c` to `Set.Iic c`. -/
noncomputable def compactElementsOrderIsoTopUpperApproxFamily (L : Type u) [PartialOrder L] :
    ↥(compactElements L) ≃o
      ↥(upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace) := by
  let f : ↥(compactElements L) →
      ↥(upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace) :=
    fun c ↦ ⟨Set.Iic c, upperApproxFamilySet_compactTopCFApproxSpace L ▸ mem_range_self c⟩
  refine { toEquiv := Equiv.ofBijective f ⟨fun _ _ hxy ↦ ?_, fun X ↦ ?_⟩
           map_rel_iff' := fun {_ _} ↦ Set.Iic_subset_Iic }
  · have hset : Set.Iic _ = Set.Iic _ := congrArg Subtype.val hxy
    exact le_antisymm (Set.Iic_subset_Iic.mp hset.le) (Set.Iic_subset_Iic.mp hset.symm.le)
  · obtain ⟨c, hc⟩ : X.1 ∈ Set.range (Set.Iic : ↥(compactElements L) → Set ↥(compactElements L)) :=
      upperApproxFamilySet_compactTopCFApproxSpace L ▸ X.2
    exact ⟨c, Subtype.ext hc⟩
/-- Underlying subset of `compactElementsOrderIsoTopUpperApproxFamily L c` is `Set.Iic c`. -/
@[simp] theorem coe_compactElementsOrderIsoTopUpperApproxFamily_apply (L : Type u) [PartialOrder L]
    (c : ↥(compactElements L)) : ((compactElementsOrderIsoTopUpperApproxFamily L c :
      ↥(upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace)) :
      Set ↥(compactElements L)) = Set.Iic c := rfl

/-- In any algebraic poset `L`, inclusion of compact lower sections reflects and preserves `≤`. -/
theorem compactLe_subset_iff {L : Type u} [PartialOrder L] [Order.IsAlgebraicPreorder L] {x y : L} :
    {k : ↥(compactElements L) | (k : L) ≤ x} ⊆ {k : ↥(compactElements L) | (k : L) ≤ y} ↔
      x ≤ y := by
  refine ⟨fun hsub ↦ ?_, fun hxy _ hkx ↦ hkx.trans hxy⟩
  refine ((Order.isAlgebraicPreorder_iff_compact_le.mp ‹_›).2.2 x).2 fun z ⟨hzc, hzx⟩ ↦ ?_
  have hzmem : (⟨z, mem_compactElements_iff.mpr hzc⟩ : ↥(compactElements L)) ∈
      {k : ↥(compactElements L) | (k : L) ≤ x} := hzx
  exact hsub hzmem
/-- In an algebraic poset `L`, `{k : ↥(compactElements L) | (k : L) ≤ x}` is CF-closed in
`(compactTopCFApproxSpace L).toCFApproxSpace`. -/
theorem isCFClosed_compactTopCFApproxSpace_compactLe {L : Type u} [PartialOrder L]
    [Order.IsAlgebraicPreorder L] (x : L) :
    IsCFClosed (compactTopCFApproxSpace L).toCFApproxSpace
      {k : ↥(compactElements L) | (k : L) ≤ x} := by
  obtain ⟨hne, hdir, _⟩ := Order.isAlgebraicPreorder_iff_compact_le.mp ‹_›
  rw [isCFClosed_iff]; intro K hK hKx
  obtain ⟨c₀, ⟨hc₀c, hc₀x⟩, hKc₀⟩ := exists_mem_of_finite_subset_directedOn (hne x) (hdir x)
    (hK.image Subtype.val) (by rintro _ ⟨k, hkK, rfl⟩; exact ⟨k.1, ⟨mem_compactElements_iff.mp k.2,
      hKx hkK⟩, le_rfl⟩)
  let c : ↥(compactElements L) := ⟨c₀, mem_compactElements_iff.mpr hc₀c⟩
  have hcF : ({c} : Set ↥(compactElements L)) ∈
      (compactTopCFApproxSpace L).toCFApproxSpace.family := singleton_mem_toppedFiniteSubsets c
  have hEq : gaUpperApprox (compactTopCFApproxSpace L).toCFApproxSpace.rel {c} = Set.Iic c :=
    gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest isGreatest_singleton
  refine ⟨{c}, hcF, ?_, ?_, singleton_subset_iff.mpr hc₀x⟩
  · rw [hEq]; exact fun k hkK ↦ hKc₀ k.1 ⟨k, hkK, rfl⟩
  · rw [hEq]; exact fun k hkc ↦ (Subtype.coe_le_coe.mpr hkc).trans hc₀x

/-- For an algebraic domain `L`, the CF-closed sets of `(compactTopCFApproxSpace L).toCFApproxSpace`
are precisely `{k : ↥(compactElements L) | (k : L) ≤ x}` for `x : L`. -/
theorem cfClosedSets_compactTopCFApproxSpace (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsAlgebraicPreorder L] :
    cfClosedSets (compactTopCFApproxSpace L).toCFApproxSpace =
      Set.range (fun x : L ↦ {k : ↥(compactElements L) | (k : L) ≤ x}) := by
  ext E; rw [mem_cfClosedSets_iff, mem_range]
  refine ⟨fun hE ↦ ?_, fun ⟨x, hE⟩ ↦ hE ▸ isCFClosed_compactTopCFApproxSpace_compactLe x⟩
  obtain ⟨I, ⟨i₀⟩, F, hFmem, hdir, hEeq⟩ := isCFClosed_iff_exists_directed_iUnion.mp hE
  rw [TopCFApproxSpace.toCFApproxSpace_rel] at hdir hEeq
  rw [TopCFApproxSpace.toCFApproxSpace_family, compactTopCFApproxSpace_family] at hFmem
  let D : Set L := {x : L | ∃ (i : I) (c : ↥(compactElements L)), IsGreatest (F i) c ∧ x = (c : L)}
  have hDne : D.Nonempty := let ⟨_, c₀, hc₀⟩ := mem_toppedFiniteSubsets_iff.mp (hFmem i₀)
    ⟨(c₀ : L), i₀, c₀, hc₀, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨i₁, c₁, hc₁, rfl⟩ _ ⟨i₂, c₂, hc₂, rfl⟩
    obtain ⟨i₃, h₁₃, h₂₃⟩ := hdir i₁ i₂
    obtain ⟨_, c₃, hc₃⟩ := mem_toppedFiniteSubsets_iff.mp (hFmem i₃); dsimp only at h₁₃ h₂₃
    rw [gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc₁,
      gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc₃, Set.Iic_subset_Iic] at h₁₃
    rw [gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc₂,
      gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc₃, Set.Iic_subset_Iic] at h₂₃
    exact ⟨(c₃ : L), ⟨i₃, c₃, hc₃, rfl⟩, h₁₃, h₂₃⟩
  let u : L := Order.directedSup D hDne hDdir
  have hlub : IsLUB D u := Order.isLUB_directedSup hDne hDdir
  refine ⟨u, Subset.antisymm (fun k hku ↦ ?_) (fun k hkE ↦ ?_)⟩
  · obtain ⟨_, ⟨i, c, hc, rfl⟩, hk_le⟩ := (mem_compactElements_iff.mp k.2) D u hDne hDdir hlub hku
    rw [hEeq, mem_iUnion]; refine ⟨i, ?_⟩
    rwa [gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc, Set.mem_Iic]
  · rw [hEeq, mem_iUnion] at hkE; obtain ⟨i, hki⟩ := hkE
    obtain ⟨_, c, hc⟩ := mem_toppedFiniteSubsets_iff.mp (hFmem i)
    rw [gaUpperApprox_compactTopCFApproxSpace_eq_Iic_of_isGreatest hc, Set.mem_Iic] at hki
    exact (Subtype.coe_le_coe.mpr hki).trans (hlub.1 ⟨i, c, hc, rfl⟩)

/-- Canonical order isomorphism $L \simeq_o \mathfrak{C}(K(L), R_{K(L)}, \mathcal{F}_{K(L)})$
sending each `x` of an algebraic domain `L` to `{k : ↥(compactElements L) | (k : L) ≤ x}`. -/
noncomputable def algebraicDomainOrderIsoTopCFClosed (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsAlgebraicPreorder L] :
    L ≃o CFClosed (compactTopCFApproxSpace L).toCFApproxSpace := by
  let f : L → CFClosed (compactTopCFApproxSpace L).toCFApproxSpace :=
    fun x ↦ ⟨{k : ↥(compactElements L) | (k : L) ≤ x},
      isCFClosed_compactTopCFApproxSpace_compactLe x⟩
  refine { toEquiv := Equiv.ofBijective f ⟨fun _ _ hxy ↦ ?_, fun E ↦ ?_⟩
           map_rel_iff' := fun {_ _} ↦ compactLe_subset_iff }
  · have hset : (f _ : Set ↥(compactElements L)) = (f _ : Set ↥(compactElements L)) :=
      congrArg SetLike.coe hxy
    exact le_antisymm (compactLe_subset_iff.mp hset.le) (compactLe_subset_iff.mp hset.symm.le)
  · obtain ⟨x, hx⟩ : (E : Set ↥(compactElements L)) ∈
        Set.range (fun x : L ↦ {k : ↥(compactElements L) | (k : L) ≤ x}) :=
      cfClosedSets_compactTopCFApproxSpace L ▸ mem_cfClosedSets_iff.mpr E.isCFClosed
    exact ⟨x, CFClosed.ext hx⟩
/-- Underlying carrier of `algebraicDomainOrderIsoTopCFClosed L x`. -/
@[simp] theorem coe_algebraicDomainOrderIsoTopCFClosed_apply (L : Type u) [PartialOrder L]
    [Order.IsDirectedComplete L] [Order.IsAlgebraicPreorder L] (x : L) :
    ((algebraicDomainOrderIsoTopCFClosed L x :
      CFClosed (compactTopCFApproxSpace L).toCFApproxSpace) : Set ↥(compactElements L)) =
      {k : ↥(compactElements L) | (k : L) ≤ x} := rfl
/-- Any poset `L` order-isomorphic to `CFClosed T.toCFApproxSpace` is an algebraic domain. -/
theorem isAlgebraicDomain_of_orderIso_topCFClosed {L : Type u} {U : Type v} [PartialOrder L]
    {T : TopCFApproxSpace U} (e : L ≃o CFClosed T.toCFApproxSpace) : IsAlgebraicDomain L :=
  (isAlgebraicDomain_iff_of_orderIso e).mpr T.isAlgebraicDomain_cfClosed
/-- *Representation theorem for algebraic domains* via topological CF-approximation spaces. -/
theorem isAlgebraicDomain_iff_exists_topCFApproxSpace {L : Type u} [PartialOrder L] :
    IsAlgebraicDomain L ↔
      ∃ (U : Type u) (T : TopCFApproxSpace U), Nonempty (L ≃o CFClosed T.toCFApproxSpace) := by
  refine ⟨fun hL ↦ ?_, fun ⟨_, _, ⟨e⟩⟩ ↦ isAlgebraicDomain_of_orderIso_topCFClosed e⟩
  obtain ⟨_, _⟩ := isAlgebraicDomain_iff.mp hL
  exact ⟨↥(compactElements L), compactTopCFApproxSpace L, ⟨algebraicDomainOrderIsoTopCFClosed L⟩⟩

/-! ### Representation of Arithmetic Semilattices via Topological CF-Approximation Spaces -/

/-- If `L` is an algebraic domain whose compact elements `↥(compactElements L)` have binary infima,
then `L` is an arithmetic semilattice. -/
theorem isArithmeticSemilattice_of_hasBinaryInf_compactElements {L : Type u} [PartialOrder L]
    (hAlg : IsAlgebraicDomain L) (hInf : HasBinaryInf ↥(compactElements L)) :
    IsArithmeticSemilattice L := by
  obtain ⟨_, hAlgPre⟩ := isAlgebraicDomain_iff.mp hAlg
  have hB : IsDomainBasis (compactElements L) :=
    isAlgebraicPreorder_iff_isDomainBasis_compactElements.mp hAlgPre
  refine isArithmeticSemilattice_iff.mpr ⟨hAlg, hasBinaryInf_of_isDomainBasis hB hInf, ?_⟩
  rw [isSubsemilattice_iff]; intro x y hx hy u hu
  obtain ⟨m₀, hm₀⟩ := hasBinaryInf_iff.mp hInf ⟨x, hx⟩ ⟨y, hy⟩
  have hwbx := Order.wayBelow_self_iff_isCompactElement.mpr (mem_compactElements_iff.mp hx)
  have hwby := Order.wayBelow_self_iff_isCompactElement.mpr (mem_compactElements_iff.mp hy)
  have hmax : IsGreatest (basisInfApproxSet (compactElements L) x y) (m₀ : L) := by
    refine ⟨⟨⟨x, hx⟩, hwbx, ⟨y, hy⟩, hwby, m₀, hm₀, rfl⟩, ?_⟩
    rintro _ ⟨a, hax, b, hby, m, hm, rfl⟩
    exact hm₀.2 fun c hc ↦ (mem_insert_iff.mp hc).elim
      (fun h ↦ h ▸ (hm.1 (mem_insert a {b})).trans (Subtype.mk_le_mk.mpr (wayBelow_le hax)))
      (fun h ↦ mem_singleton_iff.mp h ▸
        (hm.1 (mem_insert_of_mem a (mem_singleton b))).trans
          (Subtype.mk_le_mk.mpr (wayBelow_le hby)))
  exact hu.unique (isGLB_of_isLUB_basisInfApproxSet hB hInf hmax.isLUB) ▸ m₀.2
/-- Binary infima on `↥(upperApproxFamilySet T.toCFApproxSpace)` make `CFClosed T.toCFApproxSpace`
an arithmetic semilattice. -/
theorem TopCFApproxSpace.isArithmeticSemilattice_cfClosed {U : Type u} (T : TopCFApproxSpace U)
    (hInf : HasBinaryInf ↥(upperApproxFamilySet T.toCFApproxSpace)) :
    IsArithmeticSemilattice (CFClosed T.toCFApproxSpace) :=
  isArithmeticSemilattice_of_hasBinaryInf_compactElements T.isAlgebraicDomain_cfClosed
    ((hasBinaryInf_iff_of_orderIso T.compactElementsOrderIsoUpperApproxFamily).mpr hInf)

/-- In any arithmetic semilattice `L`, `↥(compactElements L)` has binary infima. -/
theorem hasBinaryInf_compactElements_of_isArithmeticSemilattice {L : Type u} [PartialOrder L]
    (hL : IsArithmeticSemilattice L) : HasBinaryInf ↥(compactElements L) := by
  obtain ⟨_, hInf, hSub⟩ := isArithmeticSemilattice_iff.mp hL
  refine hasBinaryInf_iff.mpr fun a b ↦ ?_
  obtain ⟨m, hm⟩ := hasBinaryInf_iff.mp hInf (a : L) (b : L)
  have hmK : m ∈ compactElements L := isSubsemilattice_iff.mp hSub a.2 b.2 hm
  refine ⟨⟨m, hmK⟩, fun c hc ↦ ?_, fun z hz ↦ ?_⟩
  · exact (mem_insert_iff.mp hc).elim (fun h ↦ h ▸ hm.1 (mem_insert (a : L) {(b : L)}))
      (fun h ↦ mem_singleton_iff.mp h ▸ hm.1 (mem_insert_of_mem (a : L) (mem_singleton (b : L))))
  · exact hm.2 fun w hw ↦ (mem_insert_iff.mp hw).elim
      (fun h ↦ h ▸ hz (mem_insert a {b}))
      (fun h ↦ mem_singleton_iff.mp h ▸ hz (mem_insert_of_mem a (mem_singleton b)))
/-- In an arithmetic semilattice `L`, the upper-approximation family of `compactTopCFApproxSpace L`
has binary infima. -/
theorem hasBinaryInf_upperApproxFamily_compactTopCFApproxSpace {L : Type u} [PartialOrder L]
    (hL : IsArithmeticSemilattice L) :
    HasBinaryInf ↥(upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace) :=
  (hasBinaryInf_iff_of_orderIso (compactElementsOrderIsoTopUpperApproxFamily L)).mp
    (hasBinaryInf_compactElements_of_isArithmeticSemilattice hL)
/-- Canonical representation of an arithmetic semilattice `L` via `compactTopCFApproxSpace L`. -/
theorem exists_orderIso_compactTopCFApproxSpace_of_isArithmeticSemilattice {L : Type u}
    [PartialOrder L] (hL : IsArithmeticSemilattice L) :
    HasBinaryInf ↥(upperApproxFamilySet (compactTopCFApproxSpace L).toCFApproxSpace) ∧
      Nonempty (L ≃o CFClosed (compactTopCFApproxSpace L).toCFApproxSpace) := by
  obtain ⟨hAlg, _, _⟩ := isArithmeticSemilattice_iff.mp hL
  obtain ⟨_, _⟩ := isAlgebraicDomain_iff.mp hAlg
  exact ⟨hasBinaryInf_upperApproxFamily_compactTopCFApproxSpace hL,
    ⟨algebraicDomainOrderIsoTopCFClosed L⟩⟩
/-- *Representation theorem for arithmetic semilattices* via topological CF-approximation spaces. -/
theorem isArithmeticSemilattice_iff_exists_topCFApproxSpace {L : Type u} [PartialOrder L] :
    IsArithmeticSemilattice L ↔ ∃ (U : Type u) (T : TopCFApproxSpace U),
      HasBinaryInf ↥(upperApproxFamilySet T.toCFApproxSpace) ∧
        Nonempty (L ≃o CFClosed T.toCFApproxSpace) :=
  ⟨fun hL ↦ ⟨↥(compactElements L), compactTopCFApproxSpace L,
      exists_orderIso_compactTopCFApproxSpace_of_isArithmeticSemilattice hL⟩,
    fun ⟨_, T, hInf, ⟨e⟩⟩ ↦
      (isArithmeticSemilattice_iff_of_orderIso e).mpr (T.isArithmeticSemilattice_cfClosed hInf)⟩

/-! ### Intended-Domain Non-Vacuity and Separation Witnesses -/

private lemma subsingleton_of_isCFClosed_example35 {E : Set ℕ}
    (hE : IsCFClosed example35CFApproxSpace E) : E.Subsingleton := by
  have hmem : E ∈ cfClosedSets example35CFApproxSpace := mem_cfClosedSets_iff.mpr hE
  rw [cfClosedSets_example35CFApproxSpace] at hmem
  rcases hmem with (rfl | hE1) | ⟨i, _, rfl⟩
  · exact subsingleton_empty
  · rw [mem_singleton_iff.mp hE1]; exact subsingleton_singleton
  · exact subsingleton_singleton

/-- The upper-approximation family of `example35CFApproxSpace` is a cusl. -/
theorem isCusl_upperApproxFamily_example35CFApproxSpace :
    IsCusl ↥(upperApproxFamilySet example35CFApproxSpace) := by
  have hemptyCF : IsCFClosed example35CFApproxSpace ∅ := by
    rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]; exact Or.inl (mem_insert _ _)
  have hemptyU : (∅ : Set ℕ) ∈ upperApproxFamilySet example35CFApproxSpace :=
    mem_upperApproxFamilySet_iff.mpr
      ⟨∅, isCFClosed_empty_iff_empty_mem.mp hemptyCF, gaUpperApprox_empty _⟩
  rw [isCusl_iff]; intro A _ ⟨Z, hZ⟩
  obtain ⟨FZ, hFZ, hFZeq⟩ := mem_upperApproxFamilySet_iff.mp Z.2
  have hZsub : Z.1.Subsingleton := subsingleton_of_isCFClosed_example35
    (hFZeq ▸ example35CFApproxSpace.isCFClosed_gaUpperApprox hFZ)
  let U₀ : Set ℕ := ⋃ X ∈ A, X.1
  have hU₀Z : U₀ ⊆ Z.1 := iUnion₂_subset fun X hX ↦ hZ hX
  rcases U₀.eq_empty_or_nonempty with hU₀empty | ⟨x, hx⟩
  · refine ⟨⟨∅, hemptyU⟩, fun X hX ↦ ?_, fun _ _ ↦ empty_subset _⟩
    exact subset_empty_iff.mpr (subset_empty_iff.mp (hU₀empty ▸ subset_biUnion_of_mem hX))
  · obtain ⟨X₀, hX₀A, hxX₀⟩ := mem_iUnion₂.mp hx
    refine ⟨X₀, fun X hXA y hyX ↦ ?_, fun W hW ↦ hW hX₀A⟩
    have hyx :=
      hZsub (hU₀Z (mem_iUnion₂.mpr ⟨X, hXA, hyX⟩)) (hU₀Z (mem_iUnion₂.mpr ⟨X₀, hX₀A, hxX₀⟩))
    exact hyx ▸ hxX₀
/-- `CFClosed example35CFApproxSpace` is a genuine bc-domain. -/
theorem isBcDomain_cfClosed_example35CFApproxSpace :
    IsBcDomain (CFClosed example35CFApproxSpace) :=
  example35CFApproxSpace.isBcDomain_cfClosed isCusl_upperApproxFamily_example35CFApproxSpace
/-- `CFClosed example35CFApproxSpace` has no top element, hence is a bc-domain that is not a
complete lattice. -/
theorem not_hasTopElem_cfClosed_example35CFApproxSpace :
    ¬ HasTopElem (CFClosed example35CFApproxSpace) := by
  rintro hTop; obtain ⟨T, hT⟩ := hasTopElem_iff.mp hTop
  have h1 : IsCFClosed example35CFApproxSpace {1} := by
    rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]
    exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
  have h5 : IsCFClosed example35CFApproxSpace {5} := by
    rw [← mem_cfClosedSets_iff, cfClosedSets_example35CFApproxSpace]; exact Or.inr ⟨5, le_rfl, rfl⟩
  have h1T : (1 : ℕ) ∈ (T : Set ℕ) := (hT ⟨{1}, h1⟩) (mem_singleton 1)
  have h5T : (5 : ℕ) ∈ (T : Set ℕ) := (hT ⟨{5}, h5⟩) (mem_singleton 5)
  have h15 : (1 : ℕ) = 5 := subsingleton_of_isCFClosed_example35 T.isCFClosed h1T h5T
  omega

/-- In the power-set lattice `Set α`, a subset `s` is compact if and only if `s` is finite. -/
theorem isCompactElement_set_iff_finite {α : Type u} {s : Set α} :
    IsCompactElement s ↔ s.Finite := by
  refine ⟨fun hs ↦ ?_, fun hs 𝒟 u hne hdir hu hsu ↦ ?_⟩
  · have hle : s ≤ ⨆ x : ↥s, ({x.1} : Set α) := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, mem_singleton y⟩
    obtain ⟨t, ht⟩ := hs.exists_finset_of_le_iSup (fun x : ↥s ↦ ({x.1} : Set α)) hle
    refine (t.finite_toSet.image Subtype.val).subset fun y hy ↦ ?_
    have hyt := ht hy; simp only [iSup_eq_iUnion, mem_iUnion, mem_singleton_iff] at hyt
    obtain ⟨x, hxt, rfl⟩ := hyt; exact ⟨x, hxt, rfl⟩
  · have hsub : s ⊆ ⋃₀ 𝒟 := by rwa [← sSup_eq_sUnion, hu.sSup_eq]
    exact exists_mem_of_finite_subset_sUnion_directedOn hne hdir hs hsub
/-- The set `compactElements (Set α)` consists precisely of all finite subsets of `α`. -/
theorem compactElements_set_eq_finite (α : Type u) :
    compactElements (Set α) = {s : Set α | s.Finite} := by
  ext s; rw [mem_compactElements_iff, isCompactElement_set_iff_finite, mem_ofPred_eq]
/-- For every type `α`, the power-set lattice `Set α` is an arithmetic semilattice. -/
theorem isArithmeticSemilattice_set (α : Type u) : IsArithmeticSemilattice (Set α) := by
  have hAlg : IsAlgebraicDomain (Set α) :=
    isAlgebraicDomain_iff.mpr ⟨inferInstance, Order.isAlgebraicPreorder_of_isCompactlyGenerated⟩
  refine isArithmeticSemilattice_of_hasBinaryInf_compactElements hAlg (hasBinaryInf_iff.mpr ?_)
  intro a b
  have ha : a.1.Finite := isCompactElement_set_iff_finite.mp (mem_compactElements_iff.mp a.2)
  have hm : a.1 ∩ b.1 ∈ compactElements (Set α) :=
    mem_compactElements_iff.mpr (isCompactElement_set_iff_finite.mpr (ha.inter_of_left b.1))
  refine ⟨⟨a.1 ∩ b.1, hm⟩, fun c hc ↦ ?_, fun z hz ↦ ?_⟩
  · exact (mem_insert_iff.mp hc).elim (fun h ↦ h ▸ inter_subset_left)
      (fun h ↦ mem_singleton_iff.mp h ▸ inter_subset_right)
  · exact subset_inter (hz (mem_insert a {b})) (hz (mem_insert_of_mem a (mem_singleton b)))
/-- The power-set lattice `Set ℕ` is a nontrivial arithmetic semilattice. -/
theorem isArithmeticSemilattice_set_nat : IsArithmeticSemilattice (Set ℕ) :=
  isArithmeticSemilattice_set ℕ

end Papers.arxiv_2211_17099
