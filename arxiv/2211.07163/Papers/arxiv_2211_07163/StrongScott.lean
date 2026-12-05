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

public import Papers.arxiv_2211_07163.Defs

/-!
# Strong Scott Topology Comparisons, Order Characterization, and Domain Comparisons

This module formalizes Section 2's topology comparisons, Proposition 4.1's basic separation and
saturation properties of the strong Scott topology, and Section 3's order-theoretic theory of
strongly continuous domains from Yinglong Song and Jinbo Yang, *Strongly Continuous Domains*
(`arXiv:2211.07163`):

1. **Topology comparisons and separation**: basic upper-open sets lie in $\sigma^s(L)$,
   $\upsilon(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$, collapse $\sigma_s(L) = \sigma(L)$ on
   directed-complete join-semilattices, singleton closures $\mathrm{cl}_{\sigma_s(L)}\{x\} =
   \downarrow x$, $T_0$ separation, and open-superset intersection for upper sets.
2. **Auxiliary-relation properties of $\ll_s$**: $\ll_s \subseteq \ll$ (with equality on
   directed-complete join-semilattices), monotonicity, binary least-upper-bound and join stability,
   and least-element approximation.
3. **Order-theoretic characterization and interpolation**: directed subsets of $\Downarrow_s x$,
   the characterization of `IsStronglyContinuous` via $\Downarrow_s x$ and $\Uparrow_s x$,
   directed-supremum lifting, and interpolation $x \ll_s y \implies \exists z,\, x \ll_s z \ll_s y$.
4. **Comparisons with hypercontinuous and continuous domains**: equivalences characterizing
   hypercontinuity via strong continuity ($\ll_s = \prec$ and $\upsilon(L) = \sigma_s(L)$) and
   strong continuity via continuity ($\ll_s = \ll$ with $\Uparrow_s x \in \sigma_s(L)$, and
   $\sigma_s(L) = \sigma(L)$).

## Main declarations

- `Papers.arxiv_2211_07163.isStronglyScottOpen_compl_Iic`,
  `Papers.arxiv_2211_07163.isStronglyScottOpen_compl_lowerClosure_of_finite`,
  `Papers.arxiv_2211_07163.strongScott_le_upper`,
  `Papers.arxiv_2211_07163.scott_le_strongScott`,
  `Papers.arxiv_2211_07163.strongScott_eq_scott_of_semilatticeSup`.
- `Papers.arxiv_2211_07163.IsStrongScott.closure_singleton`,
  `Papers.arxiv_2211_07163.IsStrongScott.instT0Space`,
  `Papers.arxiv_2211_07163.IsStrongScott.sInter_isOpen_superset_eq_of_isUpperSet`,
  `Papers.arxiv_2211_07163.isStronglyContinuous_iff_exists_mem_interior_Ici`.
- `Papers.arxiv_2211_07163.StrongWayBelow.wayBelow`,
  `Papers.arxiv_2211_07163.strongWayBelow_iff_wayBelow_of_semilatticeSup`,
  `Papers.arxiv_2211_07163.StrongWayBelow.mono`,
  `Papers.arxiv_2211_07163.StrongWayBelow.isLUB_left`,
  `Papers.arxiv_2211_07163.StrongWayBelow.sup_left`,
  `Papers.arxiv_2211_07163.bot_strongWayBelow`,
  `Papers.arxiv_2211_07163.isLUB_strongWayBelowIic_of_directed_subset`,
  `Papers.arxiv_2211_07163.strongWayBelow_of_strongWayBelow_Iic`.
- `Papers.arxiv_2211_07163.isStronglyContinuous_iff_strongWayBelow`,
  `Papers.arxiv_2211_07163.StrongWayBelow.exists_strongWayBelow_of_le_isLUB`,
  `Papers.arxiv_2211_07163.StrongWayBelow.exists_between`,
  `Papers.arxiv_2211_07163.isHypercontinuous_tfae_strongScott`,
  `Papers.arxiv_2211_07163.isStronglyContinuous_tfae_scott`.

## Source correspondence

Formalized from `Strongly_continuous_domains.tex`
(`arXiv:2211.07163`):

- Section 2, comparison of $\upsilon(L)$, $\sigma^s(L)$, $\sigma_s(L)$, and $\sigma(L)$
  (lines 130--132): `isStronglyScottOpen_compl_Iic`,
  `isStronglyScottOpen_compl_lowerClosure_of_finite`, `strongScott_le_upper`,
  `isOpen_scott_of_isStronglyScottOpen`, `scott_le_strongScott`.
- Section 3, Remark on auxiliary properties of $\ll_s$ (lines 156--164):
  `StrongWayBelow.wayBelow`, `strongWayBelow_iff_wayBelow_of_semilatticeSup`,
  `StrongWayBelow.mono`, `StrongWayBelow.isLUB_left`, `StrongWayBelow.sup_left`,
  `bot_strongWayBelow`, `StrongWayBelow.of_isBot`.
- Section 3, Proposition on directed subsets of $\Downarrow_s x$ (lines 167--173):
  `isLUB_strongWayBelowIic_of_directed_subset`, `strongWayBelow_of_strongWayBelow_Iic`.
- Section 3, `\label{The-3.5}` (lines 183--188): `isStronglyContinuous_iff_strongWayBelow`.
- Section 3, Proposition on directed-supremum lifting (lines 197--199):
  `StrongWayBelow.exists_strongWayBelow_of_le_isLUB`.
- Section 3, `\label{pro-3.7}` (lines 204--206): `StrongWayBelow.exists_between`.
- Section 3, `\label{the3.9}` (lines 224--230): `strongWayBelow_of_upperBelow`,
  `isStronglyContinuous_of_isHypercontinuous`, `isHypercontinuous_tfae_strongScott`.
- Section 3, `\label{the3.11}` (lines 260--266): `isStronglyContinuous_tfae_scott`.
- Section 4, `\label{pro-4.1}` (lines 299--305) and `\label{pro-4.2}` $(1) \Rightarrow (2)$
  (lines 307--313): `IsStrongScott.closure_singleton`, `IsStrongScott.instT0Space`,
  `WithStrongScott.instT0Space`, `IsStrongScott.sInter_isOpen_superset_eq_of_isUpperSet`,
  `IsStrongScott.strongWayBelow_of_mem_interior_Ici`.

## Formalization Notes

- Section 2 states $\upsilon(L) \subseteq \sigma^s(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$
  for an arbitrary poset $L$. Every basic upper-open set $(\downarrow F)^c$ (`F` finite) belongs to
  $\sigma^s(L)$ (`isStronglyScottOpen_compl_lowerClosure_of_finite`) and the topology inclusions
  $\upsilon(L) \subseteq \sigma_s(L) \subseteq \sigma(L)$ hold unconditionally
  (`strongScott_le_upper`, `scott_le_strongScott`), whereas $\emptyset \in \upsilon(L)$ need not
  belong to $\sigma^s(L)$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_07163

open Order Topology Set Filter TopologicalSpace
open scoped Topology

/-! ### 1. Topology Comparisons and Proposition 4.1 -/

private lemma exists_directed_tail_biInter_Ici_subset {L : Type*} [Preorder L] {D : Set L} {u : L}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (hDlub : IsLUB D u) :
    ∃ (d₀ : L) (D' : Set L), D' ⊆ D ∧ (∀ d ∈ D', d₀ ≤ d) ∧
      D'.Nonempty ∧ DirectedOn (· ≤ ·) D' ∧ (⋂ d ∈ D', Ici d) ∩ Ici d₀ ⊆ Ici u := by
  obtain ⟨d₀, hd₀⟩ := hDne
  refine ⟨d₀, {d ∈ D | d₀ ≤ d}, fun _ hd ↦ hd.1, fun _ hd ↦ hd.2, ⟨d₀, hd₀, le_rfl⟩, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂
    obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁.1 d₂ hd₂.1
    exact ⟨d₃, ⟨hd₃D, hd₁.2.trans hd₁₃⟩, hd₁₃, hd₂₃⟩
  · intro y hy
    refine hDlub.2 fun e he ↦ ?_
    obtain ⟨d, hdD, hed, hd₀d⟩ := hDdir e he d₀ hd₀
    exact hed.trans (mem_iInter₂.mp hy.1 d ⟨hdD, hd₀d⟩)

private lemma isLUB_image_sup_right {L : Type*} [SemilatticeSup L] {D : Set L} {u : L}
    (hDne : D.Nonempty) (hDlub : IsLUB D u) (a : L) :
    IsLUB ((· ⊔ a) '' D) (u ⊔ a) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact sup_le_sup_right (hDlub.1 hd) a
  · obtain ⟨d₀, hd₀⟩ := hDne
    have hub : u ≤ b := hDlub.2 fun d hd ↦ le_sup_left.trans (hb ⟨d, hd, rfl⟩)
    have hab : a ≤ b := le_sup_right.trans (hb ⟨d₀, hd₀, rfl⟩)
    exact sup_le hub hab

/-- Every subbasic upper-open set `(Set.Iic a)ᶜ` is strongly Scott open. -/
theorem isStronglyScottOpen_compl_Iic {L : Type*} [Preorder L] (a : L) :
    IsStronglyScottOpen (Iic a)ᶜ := by
  rw [isStronglyScottOpen_iff]
  refine ⟨(IsLowerSet.Iic a).compl, fun D hDne _ x hsub ↦ ?_⟩
  have hnotmem : a ∉ (⋂ d ∈ D, Ici d) ∩ Ici x := fun ha ↦ hsub ha le_rfl
  by_cases hxa : x ≤ a
  · have hnotall : ¬ ∀ d ∈ D, d ≤ a := fun hall ↦
      hnotmem ⟨mem_iInter₂.mpr hall, hxa⟩
    push Not at hnotall
    obtain ⟨d, hdD, hda⟩ := hnotall
    exact ⟨d, hdD, fun y ⟨hdy, _⟩ hya ↦ hda (hdy.trans hya)⟩
  · obtain ⟨d₀, hd₀D⟩ := hDne
    exact ⟨d₀, hd₀D, fun y ⟨_, hxy⟩ hya ↦ hxa (hxy.trans hya)⟩

/-- Every basic upper-open set `(lowerClosure F : Set L)ᶜ` for a finite set `F` is strongly Scott
open. -/
theorem isStronglyScottOpen_compl_lowerClosure_of_finite {L : Type*} [Preorder L] {F : Set L}
    (hF : F.Finite) : IsStronglyScottOpen ((lowerClosure F : Set L)ᶜ) := by
  refine Set.Finite.induction_on
    (motive := fun G _ ↦ IsStronglyScottOpen ((lowerClosure G : Set L)ᶜ)) F hF ?_ ?_
  · have hemp : ((lowerClosure (∅ : Set L) : Set L)ᶜ) = univ := by
      ext x
      simp
    rw [hemp]
    exact isStronglyScottOpen_univ
  · intro a G _ _ ih
    have heq : ((lowerClosure (insert a G) : Set L)ᶜ) =
        (Iic a)ᶜ ∩ ((lowerClosure G : Set L)ᶜ) := by
      ext x
      simp only [mem_compl_iff, mem_inter_iff, mem_Iic]
      constructor
      · intro h
        exact ⟨fun hxa ↦ h (mem_lowerClosure.mpr ⟨a, Or.inl rfl, hxa⟩),
          fun hxG ↦ by
            obtain ⟨b, hbG, hxb⟩ := mem_lowerClosure.mp hxG
            exact h (mem_lowerClosure.mpr ⟨b, Or.inr hbG, hxb⟩)⟩
      · rintro ⟨hxa, hxG⟩ hx
        obtain ⟨b, rfl | hbG, hxb⟩ := mem_lowerClosure.mp hx
        · exact hxa hxb
        · exact hxG (mem_lowerClosure.mpr ⟨b, hbG, hxb⟩)
    rw [heq]
    exact (isStronglyScottOpen_compl_Iic a).inter ih

/-- On any preorder `L`, the strong Scott topology is finer than the upper topology
(`strongScott L ≤ upper L`, i.e., every upper-open set is strong-Scott open). -/
theorem strongScott_le_upper (L : Type*) [Preorder L] : strongScott L ≤ upper L := by
  rw [upper, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨a, rfl⟩
  exact isOpen_strongScott_of_isStronglyScottOpen (isStronglyScottOpen_compl_Iic a)

/-- Every strongly Scott open set in a preorder `L` is Scott-open. -/
theorem isOpen_scott_of_isStronglyScottOpen {L : Type*} [Preorder L] {U : Set L}
    (hU : IsStronglyScottOpen U) : IsOpen[scott L univ] U := by
  rw [isStronglyScottOpen_iff] at hU
  let tS : TopologicalSpace L := scott L univ
  have hIS : @IsScott L univ _ tS := ⟨rfl⟩
  rw [@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS, dirSupInaccOn_univ]
  refine ⟨hU.1, fun D hDne hDdir u hDlub huU ↦ ?_⟩
  obtain ⟨d₀, D', hD'sub, hD'ge, hD'ne, hD'dir, htail⟩ :=
    exists_directed_tail_biInter_Ici_subset hDne hDdir hDlub
  obtain ⟨d, hdD', hdU⟩ := hU.2 hD'ne hD'dir d₀ (htail.trans (hU.1.Ici_subset huU))
  exact ⟨d, hD'sub hdD', hdU ⟨le_rfl, hD'ge d hdD'⟩⟩

/-- On any preorder `L`, the Scott topology is finer than the strong Scott topology
(`scott L Set.univ ≤ strongScott L`, i.e., every strong-Scott open set is Scott-open). -/
theorem scott_le_strongScott (L : Type*) [Preorder L] : scott L univ ≤ strongScott L := by
  rw [strongScott_def, le_generateFrom_iff_subset_isOpen]
  intro U hU
  exact isOpen_scott_of_isStronglyScottOpen hU

/-- In a directed-complete join-semilattice `L`, a subset is strongly Scott open if and only if it
is Scott-open. -/
theorem isStronglyScottOpen_iff_isOpen_scott_of_semilatticeSup {L : Type*} [SemilatticeSup L]
    [IsDirectedComplete L] {U : Set L} :
    IsStronglyScottOpen U ↔ IsOpen[scott L univ] U := by
  refine ⟨isOpen_scott_of_isStronglyScottOpen, fun hU ↦ ?_⟩
  rw [isStronglyScottOpen_iff]
  let tS : TopologicalSpace L := scott L univ
  have hIS : @IsScott L univ _ tS := ⟨rfl⟩
  have hUboth :=
    (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS).mp hU
  have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
  refine ⟨hUboth.1, fun D hDne hDdir a hsub ↦ ?_⟩
  let u : L := directedSup D hDne hDdir
  have hu : IsLUB D u := isLUB_directedSup hDne hDdir
  have hmem : u ⊔ a ∈ U := hsub ⟨mem_iInter₂.mpr fun d hd ↦ (hu.1 hd).trans le_sup_left,
    le_sup_right⟩
  have hdir' : DirectedOn (· ≤ ·) ((· ⊔ a) '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ sup_le_sup_right h a)
  obtain ⟨_, ⟨d, hdD, rfl⟩, hdaU⟩ :=
    hUinacc (hDne.image _) hdir' (isLUB_image_sup_right hDne hu a) hmem
  exact ⟨d, hdD, fun y ⟨hdy, hay⟩ ↦ hUboth.1 (sup_le hdy hay) hdaU⟩

/-- In a directed-complete join-semilattice `L`, the strong Scott topology coincides with the Scott
topology. -/
theorem strongScott_eq_scott_of_semilatticeSup (L : Type*) [SemilatticeSup L]
    [IsDirectedComplete L] : strongScott L = scott L univ := by
  refine le_antisymm ?_ (scott_le_strongScott L)
  intro U hU
  exact isOpen_strongScott_of_isStronglyScottOpen
    (isStronglyScottOpen_iff_isOpen_scott_of_semilatticeSup.mpr hU)

namespace IsStrongScott

section Preorder

variable {L : Type*} [Preorder L] [TopologicalSpace L] [IsStrongScott L]

/-- Every upper-open set is open in an `IsStrongScott L` space. -/
theorem isOpen_of_isOpen_upper {U : Set L} (hU : IsOpen[upper L] U) : IsOpen U := by
  rw [topology_eq L]
  exact strongScott_le_upper L U hU

/-- Every strong-Scott open set is Scott-open. -/
theorem isOpen_scott_of_isOpen {U : Set L} (hU : IsOpen U) : IsOpen[scott L univ] U := by
  rw [topology_eq L] at hU
  exact scott_le_strongScott L U hU

/-- Every strong-Scott closed set is Scott-closed. -/
theorem isClosed_scott_of_isClosed {F : Set L} (hF : IsClosed F) : IsClosed[scott L univ] F :=
  (@isOpen_compl_iff L F (scott L univ)).mp (isOpen_scott_of_isOpen hF.isOpen_compl)

/-- Principal lower sets `Set.Iic a` are closed in every `IsStrongScott L` space. -/
instance instClosedIicTopology : ClosedIicTopology L where
  isClosed_Iic a :=
    isOpen_compl_iff.mp (isOpen_of_isStronglyScottOpen (isStronglyScottOpen_compl_Iic a))

/-- In any preorder equipped with the strong Scott topology, the closure of a singleton `{x}` is
the principal lower set `Set.Iic x`. -/
@[simp]
theorem closure_singleton (x : L) : closure ({x} : Set L) = Iic x := by
  refine Subset.antisymm
    (closure_minimal (singleton_subset_iff.mpr le_rfl) isClosed_Iic) fun y hyx ↦ ?_
  rw [mem_closure_iff]
  intro U hU hyU
  exact ⟨x, isUpperSet_of_isOpen hU hyx hyU, rfl⟩

/-- Any upper set in a preorder equipped with the strong Scott topology equals the intersection of
its strong-Scott open supersets. -/
theorem sInter_isOpen_superset_eq_of_isUpperSet {A : Set L} (hA : IsUpperSet A) :
    ⋂₀ {U : Set L | IsOpen U ∧ A ⊆ U} = A := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_sInter fun _ hU ↦ hU.2)
  by_contra hyA
  have hopen : IsOpen (Iic y)ᶜ := isClosed_Iic.isOpen_compl
  have hsub : A ⊆ (Iic y)ᶜ := fun x hxA hxy ↦ hyA (hA hxy hxA)
  exact hy (Iic y)ᶜ ⟨hopen, hsub⟩ le_rfl

/-- In any preorder `L` equipped with the strong Scott topology, if `y ∈ interior (Set.Ici x)`
then `StrongWayBelow x y`. -/
theorem strongWayBelow_of_mem_interior_Ici {x y : L} (h : y ∈ interior (Ici x)) :
    StrongWayBelow x y := by
  obtain ⟨U, hUopen, hyU, hUsub⟩ :=
    (isTopologicalBasis (L := L)).isOpen_iff.mp isOpen_interior y h
  have hUopen' := isStronglyScottOpen_iff.mp hUopen
  rw [strongWayBelow_iff]
  intro D hDne hDdir a hsub
  obtain ⟨d, hdD, hdU⟩ := hUopen'.2 hDne hDdir a (hsub.trans (hUopen'.1.Ici_subset hyU))
  exact ⟨d, hdD, hdU.trans (hUsub.trans interior_subset)⟩

end Preorder

/-- The strong Scott topology on any partial order is $T_0$. -/
instance (priority := 90) instT0Space {L : Type*} [PartialOrder L] [TopologicalSpace L]
    [IsStrongScott L] : T0Space L :=
  (t0Space_iff_inseparable L).2 fun _ _ h ↦ Iic_injective <| by
    simpa only [inseparable_iff_closure_eq, closure_singleton] using h

end IsStrongScott

/-- `WithStrongScott L` is $T_0$ for every partial order `L`. -/
instance WithStrongScott.instT0Space {L : Type*} [PartialOrder L] :
    T0Space (WithStrongScott L) :=
  IsStrongScott.instT0Space

/-- Explicit interior characterization of `IsStronglyContinuous L` on a preorder `L`: every point
`x` in a strong-Scott open set `U` admits `u ∈ U` with `x` in the strong-Scott interior of
`Set.Ici u`. -/
theorem isStronglyContinuous_iff_exists_mem_interior_Ici {L : Type*} [Preorder L] :
    IsStronglyContinuous L ↔
      ∀ ⦃U : Set L⦄, IsOpen[strongScott L] U → ∀ ⦃x : L⦄, x ∈ U →
        ∃ u ∈ U, x ∈ @interior L (strongScott L) (Ici u) := by
  rw [isStronglyContinuous_iff,
    isCSpace_iff_exists_mem_interior_Ici (fun z ↦ IsStrongScott.closure_singleton z)]
  exact ⟨fun h U hU x hxU ↦ h hU hxU, fun h x U hU hxU ↦ h hU hxU⟩

/-! ### 2. Auxiliary Properties of Strong Way-Below -/

section StrongWayBelowProperties

variable {L : Type*} [Preorder L]

/-- In any preorder `L`, `StrongWayBelow x y` implies `Order.WayBelow x y`. -/
theorem StrongWayBelow.wayBelow {x y : L} (h : StrongWayBelow x y) : WayBelow x y := by
  rw [strongWayBelow_iff] at h
  intro D u hDne hDdir hDlub hyu
  obtain ⟨d₀, D', hD'sub, hD'ge, hD'ne, hD'dir, htail⟩ :=
    exists_directed_tail_biInter_Ici_subset hDne hDdir hDlub
  obtain ⟨d, hdD', hdx⟩ := h hD'ne hD'dir d₀ (htail.trans (Ici_subset_Ici.mpr hyu))
  exact ⟨d, hD'sub hdD', hdx ⟨le_rfl, hD'ge d hdD'⟩⟩

/-- In any preorder `L`, `StrongWayBelow x y` implies `x ≤ y`. -/
theorem StrongWayBelow.le {x y : L} (h : StrongWayBelow x y) : x ≤ y :=
  h.wayBelow.le_of_preorder

/-- `StrongWayBelow` is antitone in its first argument and monotone in its second argument. -/
theorem StrongWayBelow.mono {u x y z : L} (hux : u ≤ x) (hxy : StrongWayBelow x y) (hyz : y ≤ z) :
    StrongWayBelow u z := by
  rw [strongWayBelow_iff] at hxy ⊢
  intro D hDne hDdir a hsub
  obtain ⟨d, hdD, hdx⟩ := hxy hDne hDdir a (hsub.trans (Ici_subset_Ici.mpr hyz))
  exact ⟨d, hdD, hdx.trans (Ici_subset_Ici.mpr hux)⟩

/-- If `x` and `y` are both strongly way-below `z` and `w` is a least upper bound of `{x, y}`, then
`w` is strongly way-below `z`. -/
theorem StrongWayBelow.isLUB_left {x y z w : L} (hx : StrongWayBelow x z)
    (hy : StrongWayBelow y z) (hw : IsLUB {x, y} w) : StrongWayBelow w z := by
  rw [strongWayBelow_iff] at hx hy ⊢
  intro D hDne hDdir a hsub
  obtain ⟨d₁, hd₁D, hd₁x⟩ := hx hDne hDdir a hsub
  obtain ⟨d₂, hd₂D, hd₂y⟩ := hy hDne hDdir a hsub
  obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
  refine ⟨d, hdD, fun u ⟨hdu, hau⟩ ↦ hw.2 ?_⟩
  rintro t (rfl | rfl)
  · exact hd₁x ⟨hd₁d.trans hdu, hau⟩
  · exact hd₂y ⟨hd₂d.trans hdu, hau⟩

/-- Any least element `b` (`IsBot b`) in a preorder `L` is strongly way-below every element. -/
theorem StrongWayBelow.of_isBot {b : L} (hb : IsBot b) (x : L) : StrongWayBelow b x := by
  rw [strongWayBelow_iff]
  exact fun _ ⟨d, hd⟩ _ _ _ ↦ ⟨d, hd, fun y _ ↦ hb y⟩

/-- In a preorder with a bottom element, `⊥` is strongly way-below every element. -/
theorem bot_strongWayBelow [OrderBot L] (x : L) : StrongWayBelow (⊥ : L) x :=
  StrongWayBelow.of_isBot isBot_bot x

/-- For every `x : L`, `strongWayBelowIic x` is a lower set. -/
theorem isLowerSet_strongWayBelowIic (x : L) : IsLowerSet (strongWayBelowIic x) :=
  fun _ _ hab hbx ↦ (mem_strongWayBelowIic_iff.mp hbx).mono hab le_rfl |>
    mem_strongWayBelowIic_iff.mpr

/-- For every `x : L`, `strongWayBelowIoi x` is an upper set. -/
theorem isUpperSet_strongWayBelowIoi (x : L) : IsUpperSet (strongWayBelowIoi x) :=
  fun _ _ hab hxa ↦ (mem_strongWayBelowIoi_iff.mp hxa).mono le_rfl hab |>
    mem_strongWayBelowIoi_iff.mpr

/-- Every strong way-below lower cone `strongWayBelowIic x` is contained in `Set.Iic x`. -/
theorem strongWayBelowIic_subset_Iic (x : L) : strongWayBelowIic x ⊆ Iic x :=
  fun _ hyx ↦ (mem_strongWayBelowIic_iff.mp hyx).le

/-- Every strong way-below upper cone `strongWayBelowIoi x` is contained in `Set.Ici x`. -/
theorem strongWayBelowIoi_subset_Ici (x : L) : strongWayBelowIoi x ⊆ Ici x :=
  fun _ hxy ↦ (mem_strongWayBelowIoi_iff.mp hxy).le

/-- `strongWayBelowIic` is monotone. -/
theorem strongWayBelowIic_monotone : Monotone (strongWayBelowIic : L → Set L) :=
  fun _ _ h₁₂ _ hy₁ ↦ mem_strongWayBelowIic_iff.mpr
    ((mem_strongWayBelowIic_iff.mp hy₁).mono le_rfl h₁₂)

/-- `strongWayBelowIoi` is antitone. -/
theorem strongWayBelowIoi_antitone : Antitone (strongWayBelowIoi : L → Set L) :=
  fun _ _ h₁₂ _ h₂y ↦ mem_strongWayBelowIoi_iff.mpr
    ((mem_strongWayBelowIoi_iff.mp h₂y).mono h₁₂ le_rfl)

/-- If a preorder `L` admits a nonempty upward-directed subset `D ⊆ strongWayBelowIic x` with least
upper bound `x`, then `strongWayBelowIic x` is nonempty, upward-directed, and has least upper bound
`x`. -/
theorem isLUB_strongWayBelowIic_of_directed_subset {x : L} {D : Set L} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) (hDsub : D ⊆ strongWayBelowIic x) (hDlub : IsLUB D x) :
    (strongWayBelowIic x).Nonempty ∧ DirectedOn (· ≤ ·) (strongWayBelowIic x) ∧
      IsLUB (strongWayBelowIic x) x := by
  refine ⟨hDne.mono hDsub, ?_, strongWayBelowIic_subset_Iic x, fun b hb ↦ hDlub.2 fun d hd ↦
    hb (hDsub hd)⟩
  intro y₁ hy₁ y₂ hy₂
  have hy₁' := (mem_strongWayBelowIic_iff.mp hy₁).wayBelow
  have hy₂' := (mem_strongWayBelowIic_iff.mp hy₂).wayBelow
  obtain ⟨d₁, hd₁D, hy₁d₁⟩ := (wayBelow_iff.mp hy₁') x hDne hDdir hDlub le_rfl
  obtain ⟨d₂, hd₂D, hy₂d₂⟩ := (wayBelow_iff.mp hy₂') x hDne hDdir hDlub le_rfl
  obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁D d₂ hd₂D
  exact ⟨d₃, hDsub hd₃D, hy₁d₁.trans hd₁₃, hy₂d₂.trans hd₂₃⟩

/-- If a preorder `L` admits a nonempty upward-directed subset `D ⊆ strongWayBelowIic x` with least
upper bound `x`, then any `y : Set.Iic x` that is strongly way-below `x` inside `Set.Iic x` is also
strongly way-below `x` in `L`. -/
theorem strongWayBelow_of_strongWayBelow_Iic {x : L} {D : Set L} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) (hDsub : D ⊆ strongWayBelowIic x) (hDlub : IsLUB D x)
    {y : Iic x} (hy : StrongWayBelow y ⟨x, le_rfl⟩) : StrongWayBelow y.1 x := by
  let D' : Set (Iic x) := Subtype.val ⁻¹' D
  have hD'ne : D'.Nonempty := by
    obtain ⟨d, hd⟩ := hDne
    exact ⟨⟨d, hDlub.1 hd⟩, hd⟩
  have hD'dir : DirectedOn (· ≤ ·) D' := by
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir t₁.1 ht₁ t₂.1 ht₂
    exact ⟨⟨d₃, hDlub.1 hd₃D⟩, hd₃D, hd₁₃, hd₂₃⟩
  have hD'lub : IsLUB D' ⟨x, le_rfl⟩ :=
    ⟨fun t ht ↦ hDlub.1 ht, fun b hb ↦ hDlub.2 fun d hd ↦ hb (a := ⟨d, hDlub.1 hd⟩) hd⟩
  obtain ⟨t, htD', hyt⟩ := (wayBelow_iff.mp hy.wayBelow) ⟨x, le_rfl⟩ hD'ne hD'dir hD'lub le_rfl
  exact (mem_strongWayBelowIic_iff.mp (hDsub htD')).mono hyt le_rfl

end StrongWayBelowProperties

section SemilatticeSupStrongWayBelow

variable {L : Type*} [SemilatticeSup L]

/-- In a join-semilattice `L`, if `x` and `y` are strongly way-below `z`, then so is `x ⊔ y`. -/
theorem StrongWayBelow.sup_left {x y z : L} (hx : StrongWayBelow x z)
    (hy : StrongWayBelow y z) : StrongWayBelow (x ⊔ y) z :=
  hx.isLUB_left hy isLUB_pair

/-- In a directed-complete join-semilattice `L`, the strong way-below relation coincides with the
ordinary way-below relation. -/
theorem strongWayBelow_iff_wayBelow_of_semilatticeSup [IsDirectedComplete L] {x y : L} :
    StrongWayBelow x y ↔ WayBelow x y := by
  refine ⟨StrongWayBelow.wayBelow, fun hxy ↦ ?_⟩
  rw [strongWayBelow_iff]
  intro D hDne hDdir a hsub
  let u : L := directedSup D hDne hDdir
  have hu : IsLUB D u := isLUB_directedSup hDne hDdir
  have hyua : y ≤ u ⊔ a := hsub ⟨mem_iInter₂.mpr fun d hd ↦ (hu.1 hd).trans le_sup_left,
    le_sup_right⟩
  have hdir' : DirectedOn (· ≤ ·) ((· ⊔ a) '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ sup_le_sup_right h a)
  obtain ⟨_, ⟨d, hdD, rfl⟩, hxda⟩ :=
    (wayBelow_iff.mp hxy) (u ⊔ a) (hDne.image _) hdir'
      (isLUB_image_sup_right hDne hu a) hyua
  exact ⟨d, hdD, fun z ⟨hdz, haz⟩ ↦ hxda.trans (sup_le hdz haz)⟩

end SemilatticeSupStrongWayBelow

/-! ### 3. Order-Theoretic Characterization and Interpolation -/

section CharacterizationAndInterpolation

variable {L : Type*} [Preorder L]

/-- **Order-Theoretic Characterization of Strongly Continuous Preorders**: a preorder `L` is
strongly continuous if and only if for every `x : L`, `strongWayBelowIic x` is nonempty,
upward-directed, and has `x` as a least upper bound, and `strongWayBelowIoi x` is open in the
strong Scott topology. -/
theorem isStronglyContinuous_iff_strongWayBelow :
    IsStronglyContinuous L ↔
      ∀ x : L, (strongWayBelowIic x).Nonempty ∧
        DirectedOn (· ≤ ·) (strongWayBelowIic x) ∧
        IsLUB (strongWayBelowIic x) x ∧
        IsOpen[strongScott L] (strongWayBelowIoi x) := by
  rw [isStronglyContinuous_iff_exists_mem_interior_Ici]
  constructor
  · intro hC
    let H : L → Set L := fun a ↦ {x : L | a ∈ @interior L (strongScott L) (Ici x)}
    have hHne : ∀ a : L, (H a).Nonempty := fun a ↦ by
      obtain ⟨x, _, hxa⟩ := hC (@isOpen_univ L (strongScott L)) (mem_univ a)
      exact ⟨x, hxa⟩
    have hHdir : ∀ a : L, DirectedOn (· ≤ ·) (H a) := by
      intro a x₁ hx₁ x₂ hx₂
      let t : TopologicalSpace L := strongScott L
      have hopen : IsOpen[t] (@interior L t (Ici x₁) ∩ @interior L t (Ici x₂)) :=
        (@isOpen_interior L t (Ici x₁)).inter (@isOpen_interior L t (Ici x₂))
      obtain ⟨x₃, ⟨hx₃₁, hx₃₂⟩, hax₃⟩ := hC hopen ⟨hx₁, hx₂⟩
      exact ⟨x₃, hax₃, @interior_subset L t (Ici x₁) x₃ hx₃₁,
        @interior_subset L t (Ici x₂) x₃ hx₃₂⟩
    have hHlow : ∀ a : L, IsLowerSet (H a) := by
      intro a x y hyx hxa
      exact @interior_mono L (strongScott L) (Ici x) (Ici y) (Ici_subset_Ici.mpr hyx) a hxa
    have hHlub : ∀ a : L, IsLUB (H a) a := by
      intro a
      refine ⟨fun x hx ↦ @interior_subset L (strongScott L) (Ici x) a hx, fun b hb ↦ ?_⟩
      by_contra hnot
      have hopen : IsOpen[strongScott L] (Iic b)ᶜ :=
        isOpen_strongScott_of_isStronglyScottOpen (isStronglyScottOpen_compl_Iic b)
      obtain ⟨x, hxb, hax⟩ := hC hopen hnot
      exact hxb (hb hax)
    have hHeq : ∀ a : L, H a = strongWayBelowIic a := by
      intro a
      refine Subset.antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · let t : TopologicalSpace L := strongScott L
        have hIS : @IsStrongScott L _ t := ⟨rfl⟩
        exact mem_strongWayBelowIic_iff.mpr
          (@IsStrongScott.strongWayBelow_of_mem_interior_Ici L _ t hIS x a hx)
      · have hy' := (mem_strongWayBelowIic_iff.mp hy).wayBelow
        obtain ⟨d, hdH, hyd⟩ := (wayBelow_iff.mp hy') a (hHne a) (hHdir a) (hHlub a) le_rfl
        exact hHlow a hyd hdH
    intro x
    have hIoi : strongWayBelowIoi x = @interior L (strongScott L) (Ici x) := by
      ext a
      rw [mem_strongWayBelowIoi_iff, ← mem_strongWayBelowIic_iff, ← hHeq a]
      rfl
    refine ⟨(hHeq x) ▸ hHne x, (hHeq x) ▸ hHdir x, (hHeq x) ▸ hHlub x, ?_⟩
    rw [hIoi]
    exact @isOpen_interior L (strongScott L) (Ici x)
  · intro h U hU b hb
    have hUscott : IsOpen[scott L univ] U := scott_le_strongScott L U hU
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp
        ((@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS).mp hUscott).2
    obtain ⟨hne, hdir, hlub, _⟩ := h b
    obtain ⟨x, hxb, hxU⟩ := hUinacc hne hdir hlub hb
    refine ⟨x, hxU, (@mem_interior L (strongScott L)).mpr
      ⟨strongWayBelowIoi x, strongWayBelowIoi_subset_Ici x, (h x).2.2.2,
        mem_strongWayBelowIoi_iff.mpr (mem_strongWayBelowIic_iff.mp hxb)⟩⟩

/-- In a strongly continuous preorder `L`, every strong way-below upper cone `strongWayBelowIoi x`
is open in the strong Scott topology. -/
theorem IsStronglyContinuous.isOpen_strongWayBelowIoi [h : IsStronglyContinuous L] (x : L) :
    IsOpen[strongScott L] (strongWayBelowIoi x) :=
  (isStronglyContinuous_iff_strongWayBelow.mp h x).2.2.2

/-- Every strongly continuous preorder is a continuous preorder. -/
theorem IsStronglyContinuous.isContinuousPreorder [h : IsStronglyContinuous L] :
    IsContinuousPreorder L := by
  have hchar := isStronglyContinuous_iff_strongWayBelow.mp h
  refine ⟨fun x ↦ ?_, fun x u₁ hu₁ u₂ hu₂ ↦ ?_,
    fun x ↦ ⟨fun _ hy ↦ hy.le_of_preorder, fun b hb ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := (hchar x).1
    exact ⟨y, (mem_strongWayBelowIic_iff.mp hy).wayBelow⟩
  · obtain ⟨hne, hdir, hlub, _⟩ := hchar x
    obtain ⟨d₁, hd₁, hu₁d₁⟩ := (wayBelow_iff.mp hu₁) x hne hdir hlub le_rfl
    obtain ⟨d₂, hd₂, hu₂d₂⟩ := (wayBelow_iff.mp hu₂) x hne hdir hlub le_rfl
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨d, (mem_strongWayBelowIic_iff.mp hd).wayBelow, hu₁d₁.trans hd₁d, hu₂d₂.trans hd₂d⟩
  · exact (hchar x).2.2.1.2 fun y hy ↦ hb (mem_strongWayBelowIic_iff.mp hy).wayBelow

/-- In a strongly continuous preorder `L`, the strong way-below relation coincides with the ordinary
way-below relation. -/
theorem StrongWayBelow.iff_wayBelow_of_isStronglyContinuous [h : IsStronglyContinuous L]
    {x y : L} : StrongWayBelow x y ↔ WayBelow x y := by
  refine ⟨StrongWayBelow.wayBelow, fun hxy ↦ ?_⟩
  obtain ⟨hne, hdir, hlub, _⟩ := isStronglyContinuous_iff_strongWayBelow.mp h y
  obtain ⟨d, hdy, hxd⟩ := (wayBelow_iff.mp hxy) y hne hdir hlub le_rfl
  exact (mem_strongWayBelowIic_iff.mp hdy).mono hxd le_rfl

/-- In a strongly continuous preorder `L`, if `StrongWayBelow x z` and `z ≤ u` where `u` is a least
upper bound of a nonempty upward-directed set `D`, then `StrongWayBelow x d` for some `d ∈ D`. -/
theorem StrongWayBelow.exists_strongWayBelow_of_le_isLUB [h : IsStronglyContinuous L]
    {x z u : L} {D : Set L} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (hDlub : IsLUB D u)
    (hxz : StrongWayBelow x z) (hzu : z ≤ u) : ∃ d ∈ D, StrongWayBelow x d := by
  have hchar := isStronglyContinuous_iff_strongWayBelow.mp h
  let I : Set L := ⋃ d ∈ D, strongWayBelowIic d
  have hIne : I.Nonempty := by
    obtain ⟨d₀, hd₀D⟩ := hDne
    obtain ⟨w, hwd₀⟩ := (hchar d₀).1
    exact ⟨w, mem_biUnion hd₀D hwd₀⟩
  have hIdir : DirectedOn (· ≤ ·) I := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨d₁, hd₁D, hw₁d₁⟩ := mem_iUnion₂.mp hw₁
    obtain ⟨d₂, hd₂D, hw₂d₂⟩ := mem_iUnion₂.mp hw₂
    obtain ⟨d₃, hd₃D, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁D d₂ hd₂D
    have hw₁' := mem_strongWayBelowIic_iff.mpr
      ((mem_strongWayBelowIic_iff.mp hw₁d₁).mono le_rfl hd₁₃)
    have hw₂' := mem_strongWayBelowIic_iff.mpr
      ((mem_strongWayBelowIic_iff.mp hw₂d₂).mono le_rfl hd₂₃)
    obtain ⟨w₃, hw₃d₃, hw₁₃, hw₂₃⟩ := (hchar d₃).2.1 w₁ hw₁' w₂ hw₂'
    exact ⟨w₃, mem_biUnion hd₃D hw₃d₃, hw₁₃, hw₂₃⟩
  have hIlub : IsLUB I u := by
    refine ⟨fun w hw ↦ ?_, fun b hb ↦ hDlub.2 fun d hdD ↦ ?_⟩
    · obtain ⟨d, hdD, hwd⟩ := mem_iUnion₂.mp hw
      exact (mem_strongWayBelowIic_iff.mp hwd).le.trans (hDlub.1 hdD)
    · exact (hchar d).2.2.1.2 fun w hwd ↦ hb (mem_biUnion hdD hwd)
  obtain ⟨w, hwI, hxw⟩ := (wayBelow_iff.mp hxz.wayBelow) u hIne hIdir hIlub hzu
  obtain ⟨d, hdD, hwd⟩ := mem_iUnion₂.mp hwI
  exact ⟨d, hdD, (mem_strongWayBelowIic_iff.mp hwd).mono hxw le_rfl⟩

/-- **Interpolation Property for Strong Way-Below**: in a strongly continuous preorder `L`, if
`StrongWayBelow x y`, then there exists `z : L` with `StrongWayBelow x z` and
`StrongWayBelow z y`. -/
theorem StrongWayBelow.exists_between [h : IsStronglyContinuous L] {x y : L}
    (hxy : StrongWayBelow x y) : ∃ z : L, StrongWayBelow x z ∧ StrongWayBelow z y := by
  obtain ⟨hne, hdir, hlub, _⟩ := isStronglyContinuous_iff_strongWayBelow.mp h y
  obtain ⟨z, hzy, hxz⟩ := hxy.exists_strongWayBelow_of_le_isLUB hne hdir hlub le_rfl
  exact ⟨z, hxz, mem_strongWayBelowIic_iff.mp hzy⟩

end CharacterizationAndInterpolation

/-! ### 4. Comparisons with Hypercontinuous and Continuous Domains -/

section Comparisons

/-- In any preorder `L`, `Order.UpperBelow x y` implies `StrongWayBelow x y`. -/
theorem strongWayBelow_of_upperBelow {L : Type*} [Preorder L] {x y : L} (h : UpperBelow x y) :
    StrongWayBelow x y := by
  obtain ⟨U, hUopen, hyU, hUsub⟩ := upperBelow_iff.mp h
  let tU : TopologicalSpace L := upper L
  have hIU : @IsUpper L tU _ := ⟨rfl⟩
  obtain ⟨B, ⟨F, hFfin, rfl⟩, hyB, hBU⟩ :=
    (@IsUpper.isTopologicalBasis L _ tU hIU).isOpen_iff.mp hUopen y hyU
  have hBopen := isStronglyScottOpen_iff.mp (isStronglyScottOpen_compl_lowerClosure_of_finite hFfin)
  rw [strongWayBelow_iff]
  intro D hDne hDdir a hsub
  obtain ⟨d, hdD, hdB⟩ := hBopen.2 hDne hDdir a (hsub.trans (hBopen.1.Ici_subset hyB))
  exact ⟨d, hdD, hdB.trans (hBU.trans hUsub)⟩

/-- Every hypercontinuous preorder is strongly continuous. -/
theorem isStronglyContinuous_of_isHypercontinuous {L : Type*} [Preorder L]
    (h : IsHypercontinuous L) : IsStronglyContinuous L := by
  rw [isStronglyContinuous_iff_exists_mem_interior_Ici]
  intro U hU a ha
  have hUscott : IsOpen[scott L univ] U := scott_le_strongScott L U hU
  let tS : TopologicalSpace L := scott L univ
  have hIS : @IsScott L univ _ tS := ⟨rfl⟩
  have hUinacc : DirSupInacc U :=
    dirSupInaccOn_univ.mp
      ((@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS).mp hUscott).2
  obtain ⟨y, hya, hyU⟩ :=
    hUinacc (h.nonempty_upperBelow a) (h.directedOn_upperBelow a) (h.isLUB_upperBelow a) ha
  obtain ⟨V, hVopen, haV, hVsub⟩ := upperBelow_iff.mp hya
  exact ⟨y, hyU, (@mem_interior L (strongScott L)).mpr
    ⟨V, hVsub, strongScott_le_upper L V hVopen, haV⟩⟩

/-- **Characterization of Hypercontinuous Posets via Strong Continuity**: for any partial order
`L`, the following are equivalent:
1. `L` is hypercontinuous (`Order.IsHypercontinuous L`);
2. `L` is strongly continuous (`IsStronglyContinuous L`) and
   `StrongWayBelow x y ↔ Order.UpperBelow x y` for all `x, y : L`;
3. `L` is strongly continuous (`IsStronglyContinuous L`) and the upper topology coincides with the
   strong Scott topology (`Topology.upper L = strongScott L`). -/
theorem isHypercontinuous_tfae_strongScott (L : Type*) [PartialOrder L] :
    List.TFAE
      [IsHypercontinuous L,
       IsStronglyContinuous L ∧ (∀ x y : L, StrongWayBelow x y ↔ UpperBelow x y),
       IsStronglyContinuous L ∧ upper L = strongScott L] := by
  tfae_have 1 → 2 := fun hhyp ↦ by
    have hstrong : IsStronglyContinuous L := isStronglyContinuous_of_isHypercontinuous hhyp
    have hout : IsHypercontinuous L ↔
        IsContinuousPreorder L ∧ ∀ x y : L, WayBelow x y ↔ UpperBelow x y :=
      (isHypercontinuous_tfae L).out 1 2
    have hwb_eq : ∀ x y : L, WayBelow x y ↔ UpperBelow x y := (hout.mp hhyp).2
    refine ⟨hstrong, fun x y ↦
      ⟨fun hxy ↦ (hwb_eq x y).mp hxy.wayBelow, strongWayBelow_of_upperBelow⟩⟩
  tfae_have 2 → 3 := fun ⟨hstrong, heq⟩ ↦ by
    refine ⟨hstrong, le_antisymm ?_ (strongScott_le_upper L)⟩
    intro U hU
    have hUscott : IsOpen[scott L univ] U := scott_le_strongScott L U hU
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hUboth :=
      (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS).mp hUscott
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    rw [@isOpen_iff_forall_mem_open L (upper L)]
    intro x hxU
    obtain ⟨hne, hdir, hlub, _⟩ := isStronglyContinuous_iff_strongWayBelow.mp hstrong x
    obtain ⟨y, hyx, hyU⟩ := hUinacc hne hdir hlub hxU
    obtain ⟨V, hVopen, hxV, hVsub⟩ :=
      upperBelow_iff.mp ((heq y x).mp (mem_strongWayBelowIic_iff.mp hyx))
    exact ⟨V, hVsub.trans (hUboth.1.Ici_subset hyU), hVopen, hxV⟩
  tfae_have 3 → 1 := fun ⟨hstrong, htop⟩ ↦ by
    have hCstrong : IsCSpace (WithStrongScott L) := isStronglyContinuous_iff.mp hstrong
    let e : WithStrongScott L ≃ₜ WithUpper L :=
      { toEquiv := WithStrongScott.ofStrongScott.trans WithUpper.toUpper
        continuous_toFun := continuous_def.mpr fun U hU ↦ by
          change IsOpen[strongScott L] U
          rw [← htop]
          exact hU
        continuous_invFun := continuous_def.mpr fun U hU ↦ by
          change IsOpen[upper L] U
          rw [htop]
          exact hU }
    have _ : IsCSpace (WithStrongScott L) := hCstrong
    exact WithUpper.isCSpace_iff_isHypercontinuous.mp (IsCSpace.of_homeomorph e)
  tfae_finish

/-- **Characterization of Strongly Continuous Posets via Continuity**: for any partial order `L`,
the following are equivalent:
1. `L` is strongly continuous (`IsStronglyContinuous L`);
2. `L` is continuous (`Order.IsContinuousPreorder L`), `StrongWayBelow x y ↔ Order.WayBelow x y`
   for all `x, y : L`, and `strongWayBelowIoi x` is open in `strongScott L` for every `x : L`;
3. `L` is continuous (`Order.IsContinuousPreorder L`) and the strong Scott topology coincides with
   the Scott topology (`strongScott L = Topology.scott L Set.univ`). -/
theorem isStronglyContinuous_tfae_scott (L : Type*) [PartialOrder L] :
    List.TFAE
      [IsStronglyContinuous L,
       IsContinuousPreorder L ∧ (∀ x y : L, StrongWayBelow x y ↔ WayBelow x y) ∧
         (∀ x : L, IsOpen[strongScott L] (strongWayBelowIoi x)),
       IsContinuousPreorder L ∧ strongScott L = scott L univ] := by
  tfae_have 1 → 2 := fun hstrong ↦
    ⟨@IsStronglyContinuous.isContinuousPreorder L _ hstrong,
      fun _ _ ↦ @StrongWayBelow.iff_wayBelow_of_isStronglyContinuous L _ hstrong _ _,
      fun x ↦ @IsStronglyContinuous.isOpen_strongWayBelowIoi L _ hstrong x⟩
  tfae_have 2 → 3 := fun ⟨hcont, heq, hopen⟩ ↦ by
    refine ⟨hcont, le_antisymm ?_ (scott_le_strongScott L)⟩
    intro U hU
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hUboth :=
      (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L univ _ tS U hIS).mp hU
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    rw [@isOpen_iff_forall_mem_open L (strongScott L)]
    intro x hxU
    obtain ⟨y, hyx, hyU⟩ :=
      hUinacc (hcont.nonempty_wayBelow x) (hcont.directedOn_wayBelow x)
        (hcont.isLUB_wayBelow x) hxU
    exact ⟨strongWayBelowIoi y,
      (strongWayBelowIoi_subset_Ici y).trans (hUboth.1.Ici_subset hyU),
      hopen y, mem_strongWayBelowIoi_iff.mpr ((heq y x).mpr hyx)⟩
  tfae_have 3 → 1 := fun ⟨hcont, htop⟩ ↦ by
    have hCscott : IsCSpace (WithScott L) :=
      WithScott.isCSpace_iff_isContinuousPreorder.mpr hcont
    let e : WithScott L ≃ₜ WithStrongScott L :=
      { toEquiv := WithScott.ofScott.trans WithStrongScott.toStrongScott
        continuous_toFun := continuous_def.mpr fun U hU ↦ by
          change IsOpen[scott L univ] U
          rw [← htop]
          exact hU
        continuous_invFun := continuous_def.mpr fun U hU ↦ by
          change IsOpen[strongScott L] U
          rw [htop]
          exact hU }
    have _ : IsCSpace (WithScott L) := hCscott
    exact isStronglyContinuous_iff.mpr (IsCSpace.of_homeomorph e)
  tfae_finish

end Comparisons

end Papers.arxiv_2211_07163
