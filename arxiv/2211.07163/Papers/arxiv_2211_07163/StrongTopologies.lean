module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglong Song, Jinbo Yang, "Strongly
   Continuous Domains", arXiv:2211.07163, https://arxiv.org/abs/2211.07163, DOI:
   https://doi.org/10.46298/entics.10312. Original paper copyright (c) 2022 Y. Song, J. Yang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompletelyDistributive
public import Papers.arxiv_2211_07163.StrongScott

/-!
# Strong Scott Interior, Prime Opens, Sobriety, and Complete-Distributivity Characterizations

This module formalizes the strong Scott topological results in Section 4 of Yinglong Song and
Jinbo Yang, *Strongly Continuous Domains* (`arXiv:2211.07163`):

1. **Strong Scott interior and $\Uparrow_s u$ basis theory**: equivalence between
   $y \in \mathrm{int}_{\sigma_s(L)} \uparrow x$ and $x \ll_s y$, open upper-set characterization,
   topological basis $\{\Uparrow_s u : u \in L\}$, and interior formulas.
2. **Prime and co-prime open sets**: join-primes (`SupPrime`) in $\sigma_s(L)$ coincide with
   strong-Scott open filters $\mathrm{SOFilt}(L)$, and meet-primes (`InfPrime`) on a strongly
   continuous domain are precisely the principal complements $L \setminus \downarrow a$.
3. **Sobriety and local compactness**: unique generic points of irreducible closed sets,
   quasi-sobriety, $T_0$ sobriety, compactness of principal upper cones $\uparrow y$, local
   compactness, and compactness when $L$ has a least element.
4. **Lattice-theoretic and complete-semilattice characterizations**: the six-way equivalence for
   strongly continuous preorders, its seven-way extension to complete semilattices via neighborhood
   infima, and the corresponding neighborhood-infimum characterization of hypercontinuous complete
   semilattices.

## Main declarations

- `Papers.arxiv_2211_07163.IsStrongScott.mem_interior_Ici_iff_strongWayBelow`,
  `Papers.arxiv_2211_07163.IsStrongScott.isOpen_iff_forall_exists_strongWayBelow`,
  `Papers.arxiv_2211_07163.IsStrongScott.isTopologicalBasis_strongWayBelowIoi`,
  `Papers.arxiv_2211_07163.IsStrongScott.interior_Ici_eq_strongWayBelowIoi`,
  `Papers.arxiv_2211_07163.IsStrongScott.interior_eq_biUnion_strongWayBelowIoi`.
- `Papers.arxiv_2211_07163.IsStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters`,
  `Papers.arxiv_2211_07163.IsStrongScott.infPrime_compl_Iic`,
  `Papers.arxiv_2211_07163.IsStrongScott.exists_eq_compl_Iic_of_infPrime`,
  `Papers.arxiv_2211_07163.WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters`,
  `Papers.arxiv_2211_07163.WithStrongScott.exists_eq_compl_Iic_of_infPrime`.
- `Papers.arxiv_2211_07163.IsStrongScott.existsUnique_isGenericPoint_of_isIrreducible_isClosed`,
  `Papers.arxiv_2211_07163.IsStrongScott.quasiSober`,
  `Papers.arxiv_2211_07163.IsStrongScott.quasiSober_and_t0Space`,
  `Papers.arxiv_2211_07163.IsStrongScott.locallyCompactSpace`,
  `Papers.arxiv_2211_07163.IsStrongScott.locallyCompact_quasiSober_and_t0Space`,
  `Papers.arxiv_2211_07163.IsStrongScott.compactSpace_of_orderBot`.
- `Papers.arxiv_2211_07163.isStronglyContinuous_tfae`,
  `Papers.arxiv_2211_07163.isStronglyContinuous_iff_isLUB_nonemptyInf`,
  `Papers.arxiv_2211_07163.isStronglyContinuous_tfae_of_isCompleteSemilattice`,
  `Papers.arxiv_2211_07163.isHypercontinuous_iff_isLUB_nonemptyInf`.

## Source correspondence

Formalized from Section 4 of `Strongly_continuous_domains.tex`
(`arXiv:2211.07163`):

- `\label{pro-4.2}` (lines 307--318) and `\label{pro-4.3}` (lines 321--334):
  `IsStrongScott.mem_interior_Ici_iff_strongWayBelow`,
  `IsStrongScott.isOpen_iff_forall_exists_strongWayBelow`,
  `IsStrongScott.isTopologicalBasis_strongWayBelowIoi`,
  `IsStrongScott.interior_Ici_eq_strongWayBelowIoi`,
  `IsStrongScott.interior_eq_biUnion_strongWayBelowIoi`.
- `\label{lem4.4}` (lines 338--345): `TopologicalSpace.isIrreducible_isClosed_tfae`
  (`PaperLib.Topology.Order.Hypercontinuous`).
- `\label{pro-4.6}` (lines 351--360):
  `IsStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters`,
  `IsStrongScott.infPrime_compl_Iic`, `IsStrongScott.exists_eq_compl_Iic_of_infPrime`,
  `WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters`,
  `WithStrongScott.infPrime_compl_Iic`, `WithStrongScott.exists_eq_compl_Iic_of_infPrime`.
- Corollaries on sobriety and local compactness (lines 362--376):
  `IsStrongScott.existsUnique_isGenericPoint_of_isIrreducible_isClosed`,
  `IsStrongScott.quasiSober`, `IsStrongScott.quasiSober_and_t0Space`,
  `IsStrongScott.isCompact_Ici`, `IsStrongScott.locallyCompactSpace`,
  `IsStrongScott.locallyCompact_quasiSober_and_t0Space`,
  `IsStrongScott.compactSpace_of_orderBot`.
- `\label{the4.9}` (lines 379--402) and Corollary on hypercontinuous complete semilattices
  (lines 404--409): `isStronglyContinuous_tfae`, `isStronglyContinuous_iff_isLUB_nonemptyInf`,
  `isStronglyContinuous_tfae_of_isCompleteSemilattice`, `isHypercontinuous_iff_isLUB_nonemptyInf`.

## Formalization Notes

- In `\label{pro-4.3}`(1), the English statement places $\exists u \in U$ before $\forall x \in U$,
  whereas the paper's proof establishes $\forall x \in U,\, \exists u \in U,\, x \in \Uparrow_s u$
  (`IsStrongScott.isOpen_iff_forall_exists_strongWayBelow`).
- In `\label{pro-4.6}`(1), co-primality uses strict join-primality `SupPrime` (excluding $\bot =
  \emptyset$, since filters are nonempty). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_07163

open Order Topology Set Filter TopologicalSpace
open PaperLib.Order
open scoped Topology

/-! ### 1. Strong Scott Interior and Basis Characterizations -/

namespace IsStrongScott

section StronglyContinuous

variable {L : Type*} [Preorder L] [IsStronglyContinuous L]
  [TopologicalSpace L] [IsStrongScott L]

private lemma isOpen_strongWayBelowIoi_aux (x : L) : IsOpen (strongWayBelowIoi x) := by
  rw [topology_eq L]
  exact IsStronglyContinuous.isOpen_strongWayBelowIoi x

/-- In a strongly continuous preorder equipped with the strong Scott topology, `y` lies in the
interior of `Set.Ici x` if and only if `StrongWayBelow x y`. -/
theorem mem_interior_Ici_iff_strongWayBelow {x y : L} :
    y ∈ interior (Ici x) ↔ StrongWayBelow x y :=
  ⟨strongWayBelow_of_mem_interior_Ici, fun hxy ↦ mem_interior.mpr
    ⟨strongWayBelowIoi x, strongWayBelowIoi_subset_Ici x, isOpen_strongWayBelowIoi_aux x,
      mem_strongWayBelowIoi_iff.mpr hxy⟩⟩

/-- In a strongly continuous preorder equipped with the strong Scott topology, an upper set `U` is
open if and only if every `x ∈ U` lies in `strongWayBelowIoi u` for some `u ∈ U`. -/
theorem isOpen_iff_forall_exists_strongWayBelow {U : Set L} (hU : IsUpperSet U) :
    IsOpen U ↔ ∀ x ∈ U, ∃ u ∈ U, x ∈ strongWayBelowIoi u := by
  constructor
  · intro hUopen x hxU
    have hU' : IsOpen[strongScott L] U := topology_eq L ▸ hUopen
    obtain ⟨u, huU, hxu⟩ :=
      (isStronglyContinuous_iff_exists_mem_interior_Ici.mp ‹_›) hU' hxU
    rw [← topology_eq L] at hxu
    exact ⟨u, huU, mem_strongWayBelowIoi_iff.mpr (mem_interior_Ici_iff_strongWayBelow.mp hxu)⟩
  · intro h
    refine isOpen_iff_forall_mem_open.mpr fun x hxU ↦ ?_
    obtain ⟨u, huU, hxu⟩ := h x hxU
    exact ⟨strongWayBelowIoi u,
      (strongWayBelowIoi_subset_Ici u).trans (hU.Ici_subset huU),
      isOpen_strongWayBelowIoi_aux u, hxu⟩

/-- In a strongly continuous preorder equipped with the strong Scott topology, the family of strong
way-below upper cones `Set.range strongWayBelowIoi` forms a topological basis. -/
theorem isTopologicalBasis_strongWayBelowIoi :
    IsTopologicalBasis (range (strongWayBelowIoi : L → Set L)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hxU hUopen ↦ ?_
  · rintro _ ⟨u, rfl⟩
    exact isOpen_strongWayBelowIoi_aux u
  · have hUup : IsUpperSet U := isUpperSet_of_isOpen hUopen
    obtain ⟨u, huU, hxu⟩ := (isOpen_iff_forall_exists_strongWayBelow hUup).mp hUopen x hxU
    exact ⟨strongWayBelowIoi u, ⟨u, rfl⟩, hxu,
      (strongWayBelowIoi_subset_Ici u).trans (hUup.Ici_subset huU)⟩

/-- In a strongly continuous preorder equipped with the strong Scott topology, the interior of
`Set.Ici x` equals `strongWayBelowIoi x`. -/
theorem interior_Ici_eq_strongWayBelowIoi (x : L) :
    interior (Ici x) = strongWayBelowIoi x :=
  ext fun _ ↦ mem_interior_Ici_iff_strongWayBelow.trans mem_strongWayBelowIoi_iff.symm

/-- In a strongly continuous preorder equipped with the strong Scott topology, the interior of any
subset `X` is the union of all `strongWayBelowIoi u` contained in `X`. -/
theorem interior_eq_biUnion_strongWayBelowIoi (X : Set L) :
    interior X = ⋃ u ∈ {u : L | strongWayBelowIoi u ⊆ X}, strongWayBelowIoi u := by
  refine Subset.antisymm (fun y hy ↦ ?_)
    (iUnion₂_subset fun u hu ↦ interior_maximal hu (isOpen_strongWayBelowIoi_aux u))
  obtain ⟨u, hu, hyu⟩ :=
    (isOpen_iff_forall_exists_strongWayBelow (isUpperSet_of_isOpen isOpen_interior)).mp
      isOpen_interior y hy
  have hsub : strongWayBelowIoi u ⊆ X :=
    (strongWayBelowIoi_subset_Ici u).trans
      (((isUpperSet_of_isOpen isOpen_interior).Ici_subset hu).trans interior_subset)
  exact mem_biUnion hsub hyu

end StronglyContinuous

/-! ### 2. Strong Scott Open Filters, Primes, Sobriety, and Local Compactness -/

private lemma dirSupClosed_of_isClosed_scott {L : Type*} [Preorder L] {A : Set L}
    (hA : IsClosed[scott L univ] A) : DirSupClosed A :=
  let _ : TopologicalSpace L := scott L univ
  have _ : IsScott L univ := ⟨rfl⟩
  IsScott.dirSupClosed_of_isClosed hA

section Primes

variable {L : Type*} [Preorder L] [TopologicalSpace L] [IsStrongScott L]

/-- A strong-Scott open set `U : TopologicalSpace.Opens L` is join-prime (`SupPrime U`) if and
only if `(U : Set L)` belongs to `strongScottOpenFilters L`. -/
theorem supPrime_opens_iff_mem_strongScottOpenFilters (U : Opens L) :
    SupPrime U ↔ (U : Set L) ∈ strongScottOpenFilters L := by
  rw [mem_strongScottOpenFilters_iff]
  constructor
  · intro hU
    have hne : (U : Set L).Nonempty :=
      (Opens.ne_bot_iff_nonempty U).mp (isMin_iff_eq_bot.not.mp hU.1)
    refine ⟨topology_eq L ▸ U.isOpen, hne, isUpperSet_of_isOpen U.isOpen, fun x hx y hy ↦ ?_⟩
    by_contra! hnot
    let V : Opens L := ⟨(Iic x)ᶜ, isClosed_Iic.isOpen_compl⟩
    let W : Opens L := ⟨(Iic y)ᶜ, isClosed_Iic.isOpen_compl⟩
    have hle : U ≤ V ⊔ W := fun z hz ↦ by
      by_contra hvw
      simp only [Opens.mem_sup, not_or] at hvw
      exact hnot z hz (not_not.mp hvw.1) (not_not.mp hvw.2)
    rcases hU.le_sup.mp hle with hUV | hUW
    · exact hUV hx le_rfl
    · exact hUW hy le_rfl
  · rintro ⟨_, hne, _, hdir⟩
    refine ⟨isMin_iff_eq_bot.not.mpr ((Opens.ne_bot_iff_nonempty U).mpr hne), fun V W hle ↦ ?_⟩
    by_contra! hnot
    obtain ⟨v, hvU, hvV⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨w, hwU, hwW⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    obtain ⟨u, huU, huv, huw⟩ := hdir v hvU w hwU
    rcases hle huU with huV | huW
    · exact hvV (isUpperSet_of_isOpen V.isOpen huv huV)
    · exact hwW (isUpperSet_of_isOpen W.isOpen huw huW)

/-- Every principal complement `(Set.Iic a)ᶜ` is meet-prime (`InfPrime`) in
`TopologicalSpace.Opens L` for the strong Scott topology. -/
theorem infPrime_compl_Iic (a : L) :
    InfPrime (⟨(Iic a)ᶜ, isClosed_Iic.isOpen_compl⟩ : Opens L) := by
  have hirr : IsIrreducible (Iic a) := by
    rw [← closure_singleton a]
    exact isIrreducible_singleton.closure
  exact ((isIrreducible_isClosed_tfae (isClosed_Iic (a := a))).out 1 3).mp hirr

/-- In a strongly continuous directed-complete preorder equipped with the strong Scott topology,
every meet-prime open set `U` (`InfPrime U`) is of the form `(Set.Iic a)ᶜ` for some `a : L`. -/
theorem exists_eq_compl_Iic_of_infPrime [IsDirectedComplete L] [IsStronglyContinuous L]
    {U : Opens L} (hU : InfPrime U) :
    ∃ a : L, (U : Set L) = (Iic a)ᶜ := by
  let A : Set L := (U : Set L)ᶜ
  have hAcl : IsClosed A := U.isOpen.isClosed_compl
  have hUeq : (⟨A, hAcl⟩ : Closeds L).compl = U := Opens.ext (compl_compl (U : Set L))
  have hAirr : IsIrreducible A := ((isIrreducible_isClosed_tfae hAcl).out 1 3).mpr (hUeq ▸ hU)
  have hchar := isStronglyContinuous_iff_strongWayBelow.mp ‹_›
  let Astar : Set L := {b : L | ∃ a ∈ A, StrongWayBelow b a}
  have hAstar_ne : Astar.Nonempty := by
    obtain ⟨a₀, ha₀A⟩ := hAirr.nonempty
    obtain ⟨b₀, hb₀⟩ := (hchar a₀).1
    exact ⟨b₀, a₀, ha₀A, mem_strongWayBelowIic_iff.mp hb₀⟩
  have hFlower : IsLowerSet A := isLowerSet_of_isClosed hAcl
  have hAstar_sub : Astar ⊆ A := fun _ ⟨_, haA, hba⟩ ↦ hFlower hba.le haA
  have hAstar_dir : DirectedOn (· ≤ ·) Astar := by
    rintro b₁ ⟨a₁, ha₁A, hb₁⟩ b₂ ⟨a₂, ha₂A, hb₂⟩
    obtain ⟨a, haA, hab₁, hab₂⟩ := hAirr.isPreirreducible
      (strongWayBelowIoi b₁) (strongWayBelowIoi b₂)
      (isOpen_strongWayBelowIoi_aux b₁) (isOpen_strongWayBelowIoi_aux b₂)
      ⟨a₁, ha₁A, mem_strongWayBelowIoi_iff.mpr hb₁⟩
      ⟨a₂, ha₂A, mem_strongWayBelowIoi_iff.mpr hb₂⟩
    obtain ⟨d, hda, hb₁d, hb₂d⟩ := (hchar a).2.1 b₁
      (mem_strongWayBelowIic_iff.mpr (mem_strongWayBelowIoi_iff.mp hab₁)) b₂
      (mem_strongWayBelowIic_iff.mpr (mem_strongWayBelowIoi_iff.mp hab₂))
    exact ⟨d, ⟨a, haA, mem_strongWayBelowIic_iff.mp hda⟩, hb₁d, hb₂d⟩
  let e : L := directedSup Astar hAstar_ne hAstar_dir
  have helub : IsLUB Astar e := isLUB_directedSup hAstar_ne hAstar_dir
  have heA : e ∈ A :=
    dirSupClosed_of_isClosed_scott (isClosed_scott_of_isClosed hAcl)
      hAstar_sub hAstar_ne hAstar_dir helub
  have hAeq : A = Iic e :=
    Subset.antisymm (fun x hxA ↦ (hchar x).2.2.1.2 fun _ hb ↦
      helub.1 ⟨x, hxA, mem_strongWayBelowIic_iff.mp hb⟩) (hFlower.Iic_subset heA)
  exact ⟨e, by rw [← hAeq, compl_compl]⟩

end Primes

section SobrietyAndCompactness

/-- Every strongly continuous directed-complete preorder equipped with the strong Scott topology is
quasi-sober. -/
theorem quasiSober (L : Type*) [Preorder L] [IsDirectedComplete L] [IsStronglyContinuous L]
    [TopologicalSpace L] [IsStrongScott L] : QuasiSober L := by
  refine ⟨fun {S} hSirr hScl ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_compl_Iic_of_infPrime
    (((isIrreducible_isClosed_tfae hScl).out 1 3).mp hSirr)
  refine ⟨a, ?_⟩
  rw [isGenericPoint_def, closure_singleton]
  exact compl_injective (by simpa using ha.symm)

/-- In a strongly continuous directed-complete poset equipped with the strong Scott topology, every
irreducible closed set `C` admits a unique generic point (`C = closure {x}`). -/
theorem existsUnique_isGenericPoint_of_isIrreducible_isClosed {L : Type*} [PartialOrder L]
    [IsDirectedComplete L] [IsStronglyContinuous L] [TopologicalSpace L] [IsStrongScott L]
    {C : Set L} (hCirr : IsIrreducible C) (hCcl : IsClosed C) :
    ∃! x : L, IsGenericPoint x C := by
  have _ : QuasiSober L := quasiSober L
  obtain ⟨x, hx⟩ := QuasiSober.sober hCirr hCcl
  exact ⟨x, hx, fun y hy ↦ hy.eq hx⟩

/-- Every strongly continuous directed-complete poset equipped with the strong Scott topology is
both quasi-sober and $T_0$ (i.e., sober). -/
theorem quasiSober_and_t0Space (L : Type*) [PartialOrder L] [IsDirectedComplete L]
    [IsStronglyContinuous L] [TopologicalSpace L] [IsStrongScott L] :
    QuasiSober L ∧ T0Space L :=
  ⟨quasiSober L, inferInstance⟩

/-- In any preorder equipped with the strong Scott topology, every principal upper set `Set.Ici y`
is compact. -/
theorem isCompact_Ici {L : Type*} [Preorder L] [TopologicalSpace L] [IsStrongScott L] (y : L) :
    IsCompact (Ici y) := by
  refine isCompact_of_finite_subcover fun U hUo hcov ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov le_rfl)
  exact ⟨{i}, fun _ hz ↦ mem_biUnion (Finset.mem_singleton_self i)
    (isUpperSet_of_isOpen (hUo i) hz hi)⟩

/-- Every strongly continuous preorder equipped with the strong Scott topology is locally
compact. -/
theorem locallyCompactSpace (L : Type*) [Preorder L] [IsStronglyContinuous L]
    [TopologicalSpace L] [IsStrongScott L] : LocallyCompactSpace L := by
  refine ⟨fun x n hn ↦ ?_⟩
  obtain ⟨U, hUn, hUopen, hxU⟩ := mem_nhds_iff.mp hn
  obtain ⟨y, hyU, hxy⟩ := (isStronglyContinuous_iff_exists_mem_interior_Ici.mp ‹_›)
    (topology_eq L ▸ hUopen) hxU
  rw [← topology_eq L] at hxy
  exact ⟨Ici y, mem_interior_iff_mem_nhds.mp hxy,
    ((isUpperSet_of_isOpen hUopen).Ici_subset hyU).trans hUn, isCompact_Ici y⟩

/-- Every strongly continuous directed-complete poset equipped with the strong Scott topology is a
locally compact sober space (`LocallyCompactSpace L ∧ QuasiSober L ∧ T0Space L`). -/
theorem locallyCompact_quasiSober_and_t0Space (L : Type*) [PartialOrder L] [IsDirectedComplete L]
    [IsStronglyContinuous L] [TopologicalSpace L] [IsStrongScott L] :
    LocallyCompactSpace L ∧ QuasiSober L ∧ T0Space L :=
  ⟨locallyCompactSpace L, quasiSober L, inferInstance⟩

/-- Any preorder with a bottom element equipped with the strong Scott topology is compact. -/
theorem compactSpace_of_orderBot (L : Type*) [Preorder L] [OrderBot L] [TopologicalSpace L]
    [IsStrongScott L] : CompactSpace L :=
  ⟨by simpa only [Ici_bot] using isCompact_Ici (⊥ : L)⟩

end SobrietyAndCompactness

end IsStrongScott

namespace WithStrongScott

/-- A strong-Scott open set `U : TopologicalSpace.Opens (WithStrongScott L)` is join-prime
(`SupPrime U`) if and only if its underlying set in `L` belongs to `strongScottOpenFilters L`. -/
theorem supPrime_opens_iff_mem_strongScottOpenFilters {L : Type*} [Preorder L]
    (U : Opens (WithStrongScott L)) :
    SupPrime U ↔ (toStrongScott ⁻¹' (U : Set (WithStrongScott L))) ∈ strongScottOpenFilters L := by
  rw [IsStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters U,
    mem_strongScottOpenFilters_iff, mem_strongScottOpenFilters_iff]
  rfl

/-- Every principal complement `(Set.Iic (toStrongScott a))ᶜ` is meet-prime (`InfPrime`) in
`TopologicalSpace.Opens (WithStrongScott L)`. -/
theorem infPrime_compl_Iic {L : Type*} [Preorder L] (a : L) :
    InfPrime
      (⟨(Iic (toStrongScott a))ᶜ, isClosed_Iic.isOpen_compl⟩ : Opens (WithStrongScott L)) :=
  IsStrongScott.infPrime_compl_Iic (toStrongScott a)

/-- In a strongly continuous directed-complete preorder `L`, every meet-prime open set `U` in
`WithStrongScott L` has underlying set `(Set.Iic a)ᶜ` in `L` for some `a : L`. -/
theorem exists_eq_compl_Iic_of_infPrime {L : Type*} [Preorder L] [IsDirectedComplete L]
    [IsStronglyContinuous L] {U : Opens (WithStrongScott L)} (hU : InfPrime U) :
    ∃ a : L, toStrongScott ⁻¹' (U : Set (WithStrongScott L)) = (Iic a)ᶜ := by
  obtain ⟨a, ha⟩ := IsStrongScott.exists_eq_compl_Iic_of_infPrime hU
  refine ⟨ofStrongScott a, ?_⟩
  rw [congrArg (toStrongScott ⁻¹' ·) ha]; rfl

/-- Every strongly continuous directed-complete preorder equipped with `WithStrongScott` is
quasi-sober. -/
instance instQuasiSober {L : Type*} [Preorder L] [IsDirectedComplete L] [IsStronglyContinuous L] :
    QuasiSober (WithStrongScott L) :=
  IsStrongScott.quasiSober (WithStrongScott L)

/-- Every strongly continuous preorder equipped with `WithStrongScott` is locally compact. -/
instance instLocallyCompactSpace {L : Type*} [Preorder L] [IsStronglyContinuous L] :
    LocallyCompactSpace (WithStrongScott L) :=
  IsStrongScott.locallyCompactSpace (WithStrongScott L)

/-- Any preorder with a bottom element equipped with `WithStrongScott` is compact. -/
instance instCompactSpaceOfOrderBot {L : Type*} [Preorder L] [OrderBot L] :
    CompactSpace (WithStrongScott L) :=
  IsStrongScott.compactSpace_of_orderBot (WithStrongScott L)

end WithStrongScott

/-! ### 3. Topological and Complete-Semilattice Characterizations -/

section TopologicalCharacterizations

/-- **Topological Characterization of Strongly Continuous Domains**: six equivalent topological
characterizations of strong continuity for a preorder `L`. -/
theorem isStronglyContinuous_tfae (L : Type*) [Preorder L] :
    List.TFAE
      [IsStronglyContinuous L,
       (∀ x : L, IsOpen[strongScott L] (strongWayBelowIoi x)) ∧
         ∀ U : Set L, IsOpen[strongScott L] U → U = ⋃ u ∈ U, strongWayBelowIoi u,
       IsTopologicalBasis (t := strongScott L) (strongScottOpenFilters L) ∧
         IsContinuousPreorder (Opens (WithStrongScott L)),
       HasEnoughSupPrimes (Opens (WithStrongScott L)) ∧
         IsContinuousPreorder (Opens (WithStrongScott L)),
       Nonempty {h : CompletelyDistribLattice (Opens (WithStrongScott L)) //
         h.toCompleteLattice = (inferInstance : CompleteLattice _)},
       IsContinuousPreorder (Opens (WithStrongScott L)) ∧
         IsContinuousPreorder (Opens (WithStrongScott L))ᵒᵈ] := by
  tfae_have 1 → 2 := fun h ↦ by
    have _ : IsStronglyContinuous L := h
    let t : TopologicalSpace L := strongScott L
    have hIS : @IsStrongScott L _ t := ⟨rfl⟩
    refine ⟨fun x ↦ IsStronglyContinuous.isOpen_strongWayBelowIoi x, fun U hU ↦ ?_⟩
    have hUup : IsUpperSet U := @IsStrongScott.isUpperSet_of_isOpen L _ t hIS U hU
    refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion₂_subset fun u huU ↦ ?_)
    · obtain ⟨u, huU, hxu⟩ :=
        (@IsStrongScott.isOpen_iff_forall_exists_strongWayBelow L _ _ t hIS U hUup).mp hU x hxU
      exact mem_biUnion huU hxu
    · exact (strongWayBelowIoi_subset_Ici u).trans (hUup.Ici_subset huU)
  tfae_have 2 → 1 := fun ⟨hopen, hcov⟩ ↦ by
    rw [isStronglyContinuous_iff_exists_mem_interior_Ici]
    intro U hU x hxU
    obtain ⟨u, huU, hxu⟩ := mem_iUnion₂.mp (hcov U hU ▸ hxU)
    exact ⟨u, huU, (@mem_interior L (strongScott L)).mpr
      ⟨strongWayBelowIoi u, strongWayBelowIoi_subset_Ici u, hopen u, hxu⟩⟩
  tfae_have 1 ↔ 5 := by
    rw [isStronglyContinuous_iff, isCSpace_iff_nonempty_completelyDistribLatticeOpens]
    exact ⟨fun ⟨cd, hcd⟩ ↦ ⟨⟨cd, hcd⟩⟩, fun ⟨⟨cd, hcd⟩⟩ ↦ ⟨cd, hcd⟩⟩
  tfae_have 3 ↔ 4 := by
    refine and_congr_left fun _ ↦ ⟨fun hB ↦ ?_, fun hsp ↦ ?_⟩
    · rw [hasEnoughSupPrimes_iff]
      intro U
      refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hP ↦ hP.2)
      have hx' : WithStrongScott.ofStrongScott x ∈
          WithStrongScott.toStrongScott ⁻¹' (U : Set (WithStrongScott L)) := hxU
      have hUopen : IsOpen[strongScott L]
          (WithStrongScott.toStrongScott ⁻¹' (U : Set (WithStrongScott L))) :=
        WithStrongScott.isOpen_def.mp U.isOpen
      obtain ⟨F, hFB, hxF, hFU⟩ := @IsTopologicalBasis.exists_subset_of_mem_open
        L (strongScott L) _ hB _ _ hx' hUopen
      have hFB' := mem_strongScottOpenFilters_iff.mp hFB
      let Fo : Opens (WithStrongScott L) := ⟨WithStrongScott.ofStrongScott ⁻¹' F, hFB'.1⟩
      have hFsp : SupPrime Fo :=
        (WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters Fo).mpr hFB
      exact Opens.mem_sSup.mpr ⟨Fo, ⟨hFsp, fun _ hzF ↦ hFU hzF⟩, hxF⟩
    · refine @isTopologicalBasis_of_isOpen_of_nhds L (strongScott L)
        (strongScottOpenFilters L) (fun _ hF ↦ (mem_strongScottOpenFilters_iff.mp hF).1)
        fun x U hxU hU ↦ ?_
      let Uo : Opens (WithStrongScott L) := ⟨WithStrongScott.ofStrongScott ⁻¹' U, hU⟩
      have hxUo : WithStrongScott.toStrongScott x ∈ sSup
          {P : Opens (WithStrongScott L) | SupPrime P ∧ P ≤ Uo} := by
        rw [← hasEnoughSupPrimes_iff.mp hsp Uo]
        exact hxU
      obtain ⟨P, ⟨hPsp, hPUo⟩, hxP⟩ := Opens.mem_sSup.mp hxUo
      have hPF := (WithStrongScott.supPrime_opens_iff_mem_strongScottOpenFilters P).mp hPsp
      exact ⟨_, hPF, hxP, fun _ hz ↦ hPUo hz⟩
  tfae_have 4 ↔ 5 := by
    have h14 := (completelyDistribLattice_tfae_of_frame (Opens (WithStrongScott L))).out 1 4
    exact ⟨fun h ↦ let ⟨cd, hcd⟩ := h14.mpr ⟨h.2, h.1⟩; ⟨⟨cd, hcd⟩⟩,
      fun ⟨⟨cd, hcd⟩⟩ ↦ let ⟨hc, hs⟩ := h14.mp ⟨cd, hcd⟩; ⟨hs, hc⟩⟩
  tfae_have 5 ↔ 6 := by
    have h13 := (completelyDistribLattice_tfae_of_frame (Opens (WithStrongScott L))).out 1 3
    exact ⟨fun ⟨⟨cd, hcd⟩⟩ ↦ h13.mp ⟨cd, hcd⟩,
      fun h ↦ let ⟨cd, hcd⟩ := h13.mpr h; ⟨⟨cd, hcd⟩⟩⟩
  tfae_finish

private lemma strongWayBelow_of_isOpen_strongScott_of_isGLB {L : Type*} [Preorder L]
    {U : Set L} (hU : IsOpen[strongScott L] U) {x m : L} (hxU : x ∈ U)
    (hm : IsGLB U m) : StrongWayBelow m x := by
  let t : TopologicalSpace L := strongScott L
  have hIS : @IsStrongScott L _ t := ⟨rfl⟩
  obtain ⟨V, hVopen, hxV, hVU⟩ :=
    (@IsStrongScott.isTopologicalBasis L _ t hIS).isOpen_iff.mp hU x hxU
  have hVopen' := isStronglyScottOpen_iff.mp hVopen
  rw [strongWayBelow_iff]
  intro D hDne hDdir a hsub
  obtain ⟨d, hdD, hdV⟩ := hVopen'.2 hDne hDdir a (hsub.trans (hVopen'.1.Ici_subset hxV))
  exact ⟨d, hdD, fun _ hy ↦ hm.1 (hVU (hdV hy))⟩

/-- **Complete-Semilattice Characterization of Strong Continuity**: a complete semilattice `L` is
strongly continuous if and only if every `strongWayBelowIoi x` is strong-Scott open and every
`x : L` is the least upper bound of the infima of its strong-Scott open neighborhoods. -/
theorem isStronglyContinuous_iff_isLUB_nonemptyInf {L : Type*} [Preorder L]
    [IsCompleteSemilattice L] :
    IsStronglyContinuous L ↔
      (∀ x : L, IsOpen[strongScott L] (strongWayBelowIoi x)) ∧
        ∀ x : L, IsLUB {m : L | ∃ U : Set L,
          IsOpen[strongScott L] U ∧ x ∈ U ∧ IsGLB U m} x := by
  constructor
  · intro hstrong
    obtain ⟨hB, _⟩ := ((isStronglyContinuous_tfae L).out 1 3).mp hstrong
    refine ⟨fun x ↦ @IsStronglyContinuous.isOpen_strongWayBelowIoi L _ hstrong x, fun x ↦ ?_⟩
    refine ⟨fun _ ⟨_, _, hxU, hm⟩ ↦ hm.1 hxU, fun y hy ↦ ?_⟩
    by_contra hxy
    let W : Opens (WithStrongScott L) :=
      ⟨(Iic (WithStrongScott.toStrongScott y))ᶜ, isClosed_Iic.isOpen_compl⟩
    have hxW : WithStrongScott.toStrongScott x ∈ W := hxy
    rw [(sSup_wayBelow_eq W).symm] at hxW
    obtain ⟨V, hVW, hxV⟩ := Opens.mem_sSup.mp hxW
    obtain ⟨U, hUF, hxU, hUV⟩ := @IsTopologicalBasis.exists_subset_of_mem_open L
      (strongScott L) _ hB _ _ hxV (WithStrongScott.isOpen_def.mp V.isOpen)
    have hUF' := mem_strongScottOpenFilters_iff.mp hUF
    let Uo : Opens (WithStrongScott L) := ⟨WithStrongScott.ofStrongScott ⁻¹' U, hUF'.1⟩
    have hUoW : WayBelow Uo W := hVW.mono (fun _ hz ↦ hUV hz) le_rfl
    obtain ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB (S := U) ⟨x, hxU⟩
    have hmy : m ≤ y := hy ⟨U, hUF'.1, hxU, hm⟩
    let D : Set (Opens (WithStrongScott L)) :=
      (fun u : L ↦ ⟨(Iic (WithStrongScott.toStrongScott u))ᶜ, isClosed_Iic.isOpen_compl⟩) '' U
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
      obtain ⟨u₃, hu₃, hu₁₃, hu₂₃⟩ := hUF'.2.2.2 u₁ hu₁ u₂ hu₂
      exact ⟨_, ⟨u₃, hu₃, rfl⟩,
        fun _ hz hzu₁ ↦ hz (hzu₁.trans hu₁₃), fun _ hz hzu₂ ↦ hz (hzu₂.trans hu₂₃)⟩
    have hWD : W ≤ sSup D := fun z hzW ↦ by
      have hnotlb : ¬ ∀ u ∈ U, WithStrongScott.ofStrongScott z ≤ u :=
        fun hlb ↦ hzW ((hm.2 hlb).trans hmy)
      push Not at hnotlb
      obtain ⟨u, huU, hzu⟩ := hnotlb
      exact Opens.mem_sSup.mpr ⟨_, ⟨u, huU, rfl⟩, hzu⟩
    have hDne : D.Nonempty := ⟨_, x, hxU, rfl⟩
    obtain ⟨_, ⟨u, huU, rfl⟩, hUoF⟩ := (wayBelow_iff_sSup.mp hUoW) hDne hDdir hWD
    exact hUoF huU le_rfl
  · rintro ⟨hopen, hlub⟩
    rw [isStronglyContinuous_iff_exists_mem_interior_Ici]
    intro W hW x hxW
    let M : Set L := {m : L | ∃ U : Set L, IsOpen[strongScott L] U ∧ x ∈ U ∧ IsGLB U m}
    have hMne : M.Nonempty :=
      let ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB (S := (univ : Set L)) ⟨x, mem_univ x⟩
      ⟨m, univ, @isOpen_univ L (strongScott L), mem_univ x, hm⟩
    have hMdir : DirectedOn (· ≤ ·) M := by
      rintro m₁ ⟨U₁, hU₁, hxU₁, hm₁⟩ m₂ ⟨U₂, hU₂, hxU₂, hm₂⟩
      obtain ⟨m₃, hm₃⟩ := IsCompleteSemilattice.exists_isGLB (S := U₁ ∩ U₂) ⟨x, hxU₁, hxU₂⟩
      exact ⟨m₃, ⟨U₁ ∩ U₂, @IsOpen.inter L (strongScott L) U₁ U₂ hU₁ hU₂,
        ⟨hxU₁, hxU₂⟩, hm₃⟩, hm₃.2 fun _ hy ↦ hm₁.1 hy.1, hm₃.2 fun _ hy ↦ hm₂.1 hy.2⟩
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hWinacc : DirSupInacc W := dirSupInaccOn_univ.mp
      ((@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS W hIS).mp
        (scott_le_strongScott L W hW)).2
    obtain ⟨m, ⟨U, hU, hxU, hm⟩, hmW⟩ := hWinacc hMne hMdir (hlub x) hxW
    exact ⟨m, hmW, (@mem_interior L (strongScott L)).mpr
      ⟨strongWayBelowIoi m, strongWayBelowIoi_subset_Ici m, hopen m,
        mem_strongWayBelowIoi_iff.mpr (strongWayBelow_of_isOpen_strongScott_of_isGLB hU hxU hm)⟩⟩

/-- **Seven-Way Characterization of Strongly Continuous Complete Semilattices**: extends
`isStronglyContinuous_tfae` with the infimum-of-neighborhoods characterization for complete
semilattices. -/
theorem isStronglyContinuous_tfae_of_isCompleteSemilattice (L : Type*) [Preorder L]
    [IsCompleteSemilattice L] :
    List.TFAE
      [IsStronglyContinuous L,
       (∀ x : L, IsOpen[strongScott L] (strongWayBelowIoi x)) ∧
         ∀ U : Set L, IsOpen[strongScott L] U → U = ⋃ u ∈ U, strongWayBelowIoi u,
       IsTopologicalBasis (t := strongScott L) (strongScottOpenFilters L) ∧
         IsContinuousPreorder (Opens (WithStrongScott L)),
       HasEnoughSupPrimes (Opens (WithStrongScott L)) ∧
         IsContinuousPreorder (Opens (WithStrongScott L)),
       Nonempty {h : CompletelyDistribLattice (Opens (WithStrongScott L)) //
         h.toCompleteLattice = (inferInstance : CompleteLattice _)},
       IsContinuousPreorder (Opens (WithStrongScott L)) ∧
         IsContinuousPreorder (Opens (WithStrongScott L))ᵒᵈ,
       (∀ x : L, IsOpen[strongScott L] (strongWayBelowIoi x)) ∧
         ∀ x : L, IsLUB {m : L | ∃ U : Set L,
           IsOpen[strongScott L] U ∧ x ∈ U ∧ IsGLB U m} x] := by
  have ht := isStronglyContinuous_tfae L
  tfae_have 1 ↔ 2 := ht.out 1 2; tfae_have 2 ↔ 3 := ht.out 2 3; tfae_have 3 ↔ 4 := ht.out 3 4
  tfae_have 4 ↔ 5 := ht.out 4 5; tfae_have 5 ↔ 6 := ht.out 5 6
  tfae_have 1 ↔ 7 := isStronglyContinuous_iff_isLUB_nonemptyInf
  tfae_finish

/-- **Complete-Semilattice Characterization of Hypercontinuity**: a complete semilattice `L` is
hypercontinuous if and only if every `x : L` is the least upper bound of the infima of its
upper-open neighborhoods. -/
theorem isHypercontinuous_iff_isLUB_nonemptyInf {L : Type*} [Preorder L]
    [IsCompleteSemilattice L] :
    IsHypercontinuous L ↔
      ∀ x : L, IsLUB {m : L | ∃ U : Set L, IsOpen[upper L] U ∧ x ∈ U ∧ IsGLB U m} x := by
  constructor
  · intro hhyp x
    refine ⟨fun _ ⟨_, _, hxU, hm⟩ ↦ hm.1 hxU, fun b hb ↦ ?_⟩
    refine (hhyp.isLUB_upperBelow x).2 fun y hy ↦ ?_
    obtain ⟨U, hU, hxU, hsub⟩ := upperBelow_iff.mp hy
    obtain ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB (S := U) ⟨x, hxU⟩
    exact (hm.2 fun _ hu ↦ hsub hu).trans (hb ⟨U, hU, hxU, hm⟩)
  · intro h
    have hmem_ub : ∀ {x m : L},
        m ∈ {m : L | ∃ U : Set L, IsOpen[upper L] U ∧ x ∈ U ∧ IsGLB U m} →
          UpperBelow m x := by
      rintro x m ⟨U, hU, hxU, hm⟩
      exact upperBelow_iff.mpr ⟨U, hU, hxU, fun _ hu ↦ hm.1 hu⟩
    refine ⟨fun x ↦ ?_, fun x y₁ hy₁ y₂ hy₂ ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB (S := (univ : Set L)) ⟨x, mem_univ x⟩
      exact ⟨m, hmem_ub ⟨univ, @isOpen_univ L (upper L), mem_univ x, hm⟩⟩
    · obtain ⟨U₁, hU₁, hxU₁, hsub₁⟩ := upperBelow_iff.mp hy₁
      obtain ⟨U₂, hU₂, hxU₂, hsub₂⟩ := upperBelow_iff.mp hy₂
      have hU : IsOpen[upper L] (U₁ ∩ U₂) := @IsOpen.inter L (upper L) U₁ U₂ hU₁ hU₂
      obtain ⟨m, hm⟩ := IsCompleteSemilattice.exists_isGLB (S := U₁ ∩ U₂) ⟨x, hxU₁, hxU₂⟩
      exact ⟨m, hmem_ub ⟨U₁ ∩ U₂, hU, ⟨hxU₁, hxU₂⟩, hm⟩,
        hm.2 fun _ hu ↦ hsub₁ hu.1, hm.2 fun _ hu ↦ hsub₂ hu.2⟩
    · exact ⟨fun _ hy ↦ hy.le, fun b hb ↦ (h x).2 fun _ hm ↦ hb (hmem_ub hm)⟩

end TopologicalCharacterizations

end Papers.arxiv_2211_07163
