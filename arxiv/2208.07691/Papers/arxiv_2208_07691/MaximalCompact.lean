module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samer Al Ghour, Zanyar A. Ameen, "Soft
   Maximal Topologies", arXiv:2208.07691, https://arxiv.org/abs/2208.07691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SoftTopology.Compact
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2208_07691.Preliminaries

/-!
# Maximal Soft Compact Topologies

Formalization of Subsection 3.1 (`Maximal soft compact topologies`, `main.tex:210-306`) of
Samer Al Ghour and Zanyar A. Ameen, *Soft Maximal Topologies* (`arXiv:2208.07691v1`).

## Main declarations

- **Soft compactness, maximal soft compactness, and Example **:
  `isCompact_iff_open_cover`, `isMaximalCompact_iff`, `ex2Comprehension`,
  `ex2Comprehension_def`, `mem_ex2Comprehension_iff`, `not_closed_sup_ex2Comprehension`,
  `not_exists_softTopology_ex2Comprehension`, `generateFrom_ex2Comprehension_eq_alexandroff`,
  `generateFrom_ex2Comprehension_isMaximalCompact`.
- **Closed subsets and simple extensions**: `closed_in_compact_isCompact`, `sExtension`,
  `sExtension_def`,
  `sExtension_eq_simpleExtension`, `isOpen_sExtension_iff`, `sExtension_lt_of_not_isOpen`,
  `sExtension_isCompact_iff`.
- **Characterizations of maximal soft compactness**:
  `isMaximalCompact_iff_isCompactSet_iff_isClosed`,
  `isMaximalCompact_iff_closedSet_eq_compactSet`,
  `isMaximalCompact_iff_isContinuous_bijective_isHomeomorph`,
  `discrete_nat_unit_counterexample`, `maxCompact_tfae`.
- **Separation and stability criteria (, ,
  , `main.tex:300-302`)**: `isT1_of_isClosed_point`,
  `isT1_of_isMaximalCompact`, `isStableSoftSet_iff`, `isStableSoftSpace_iff`,
  `isClosed_of_isCompactSet_of_isStable_isT2`, `isMaximalCompact_of_isStable_isCompact_isT2`.

## Source correspondence

- Soft compactness and maximal soft compactness (, `main.tex:210-214`):
  `isCompact_iff_open_cover`, `isMaximalCompact_iff`.
- Maximal soft compact topology on `(ℕ+, Unit)` (, `main.tex:219-221`):
  `ex2Comprehension`, `not_closed_sup_ex2Comprehension`,
  `not_exists_softTopology_ex2Comprehension`, `generateFrom_ex2Comprehension_eq_alexandroff`,
  `generateFrom_ex2Comprehension_isMaximalCompact`.
- Soft closed subsets of soft compact spaces (,
  `main.tex:224-226`): `closed_in_compact_isCompact`.
- Simple s-extension and compactness preservation (, `main.tex:228-234`):
  `sExtension`, `isOpen_sExtension_iff`, `sExtension_isCompact_iff`.
- Coincidence of soft closed and soft compact sets (, `main.tex:236-238`):
  `isMaximalCompact_iff_isCompactSet_iff_isClosed`,
  `isMaximalCompact_iff_closedSet_eq_compactSet`.
- Continuous bijections from soft compact spaces (, `main.tex:245-247`):
  `isMaximalCompact_iff_isContinuous_bijective_isHomeomorph`,
  `discrete_nat_unit_counterexample`.
- Three-way characterization of maximal soft compactness (,
  `main.tex:255-262`): `maxCompact_tfae`.
- Closed singleton soft points and soft $T_1$ separation (, ,
  `main.tex:271-279`): `isT1_of_isClosed_point`, `isT1_of_isMaximalCompact`.
- Stable soft sets, stable soft spaces, and Hausdorff compactness criteria (,
  `main.tex:285-302`): `isStableSoftSet_iff`, `isStableSoftSpace_iff`,
  `isClosed_of_isCompactSet_of_isStable_isT2`, `isMaximalCompact_of_isStable_isCompact_isT2`.

## Formalization notes

- In  (`arXiv:2208.07691v1`, `main.tex:219-221`), the raw family
  `{Y_E : Y_E = {n(e)} for n ≠ 1 or 1(e) ∈ Y_E if Y_E^c is finite} ∪ {Φ̃}` over `ℕ+` is closed
  under binary intersections and contains `⊥` and `⊤`, hence forms a soft base rather than a
  soft topology (for instance, `{2(e)} ⊔ {3(e)}` is not in the family, proved in
  `not_closed_sup_ex2Comprehension`). Generating a soft topology from this family yields
  `SoftTopology.alexandroff ⟨1, ()⟩`, which is maximal soft compact
  (`generateFrom_ex2Comprehension_eq_alexandroff`,
  `generateFrom_ex2Comprehension_isMaximalCompact`).
- In  and  (`arXiv:2208.07691v1`,
  `main.tex:245-262`), the implication that `(Z, τ, E)` is maximal soft compact whenever every
  soft continuous bijection from a soft compact space onto `(Z, τ, E)` is a soft homeomorphism
  requires `(Z, τ, E)` to be soft compact (`hτ : τ.IsCompact`). Without `τ.IsCompact`, the
  discrete soft topology on `(ℕ, Unit)` admits no soft continuous bijection from any soft
  compact space at all and hence satisfies the bijection condition vacuously without being soft
  compact or maximal soft compact (`discrete_nat_unit_counterexample`).
-/

namespace Papers.arxiv_2208_07691

public section

open Set

universe u v

/-! ### Soft Compactness, Maximal Soft Compactness, and Example on `(ℕ+, Unit)` -/

section DefinitionsAndExample

variable {Z : Type u} {E : Type v}

/-- A soft topological space `(Z, τ, E)` is soft compact if and only if every `τ`-open cover of
`⊤` admits a finite subcover. -/
theorem isCompact_iff_open_cover (τ : SoftTopology Z E) :
    τ.IsCompact ↔
      ∀ S : Set (SoftSet Z E), (∀ U ∈ S, τ.IsOpen U) → ⊤ ≤ sSup S →
        ∃ F : Finset (SoftSet Z E), (F : Set (SoftSet Z E)) ⊆ S ∧
          ⊤ ≤ sSup (F : Set (SoftSet Z E)) :=
  Iff.rfl

/-- A soft topological space `(Z, τ, E)` is maximal soft compact if and only if `τ` is soft
compact and no strictly finer soft topology `τ < τ'` is soft compact. -/
theorem isMaximalCompact_iff (τ : SoftTopology Z E) :
    τ.IsMaximalCompact ↔ τ.IsCompact ∧ ∀ τ', τ < τ' → ¬ τ'.IsCompact :=
  SoftTopology.isMaximalCompact_iff

/-- The raw family of soft sets over `(ℕ+, Unit)` written in the example of Subsection 3.1:
`⊥`, singleton soft points `SoftSet.singlePoint n ()` with `n ≠ 1`, and soft sets containing
`⟨1, ()⟩` with finite complement. -/
@[expose]
def ex2Comprehension : Set (SoftSet ℕ+ Unit) :=
  {U | U = ⊥ ∨ (∃ n : ℕ+, n ≠ 1 ∧ U = SoftSet.singlePoint n ()) ∨
    (⟨1, ()⟩ ∈ U ∧ Uᶜ.toPointSet.Finite)}

/-- Definitional unfolding of `ex2Comprehension`. -/
theorem ex2Comprehension_def :
    ex2Comprehension =
      {U : SoftSet ℕ+ Unit | U = ⊥ ∨ (∃ n : ℕ+, n ≠ 1 ∧ U = SoftSet.singlePoint n ()) ∨
        (⟨1, ()⟩ ∈ U ∧ Uᶜ.toPointSet.Finite)} :=
  rfl

/-- Membership characterization for `ex2Comprehension`. -/
@[simp]
theorem mem_ex2Comprehension_iff (U : SoftSet ℕ+ Unit) :
    U ∈ ex2Comprehension ↔
      U = ⊥ ∨ (∃ n : ℕ+, n ≠ 1 ∧ U = SoftSet.singlePoint n ()) ∨
        (⟨1, ()⟩ ∈ U ∧ Uᶜ.toPointSet.Finite) :=
  Iff.rfl

/-- The raw family `ex2Comprehension` is not closed under binary joins: `SoftSet.singlePoint 2 ()`
and `SoftSet.singlePoint 3 ()` belong to `ex2Comprehension`, whereas their join does not. -/
theorem not_closed_sup_ex2Comprehension :
    ∃ U V : SoftSet ℕ+ Unit,
      U ∈ ex2Comprehension ∧ V ∈ ex2Comprehension ∧ U ⊔ V ∉ ex2Comprehension := by
  refine ⟨SoftSet.singlePoint 2 (), SoftSet.singlePoint 3 (), ?_, ?_, ?_⟩
  · exact (mem_ex2Comprehension_iff _).mpr (Or.inr (Or.inl ⟨2, by decide, rfl⟩))
  · exact (mem_ex2Comprehension_iff _).mpr (Or.inr (Or.inl ⟨3, by decide, rfl⟩))
  · rw [mem_ex2Comprehension_iff]
    rintro (hbot | ⟨n, -, hn⟩ | ⟨h1, -⟩)
    · have h2 : (⟨2, ()⟩ : SoftPoint ℕ+ Unit) ∈ (⊥ : SoftSet ℕ+ Unit) :=
        hbot ▸ SoftSet.mem_sup.mpr (Or.inl (SoftSet.mem_singlePoint_iff.mpr rfl))
      exact h2
    · have h2 : (⟨2, ()⟩ : SoftPoint ℕ+ Unit) ∈ SoftSet.singlePoint n () :=
        hn ▸ SoftSet.mem_sup.mpr (Or.inl (SoftSet.mem_singlePoint_iff.mpr rfl))
      have h3 : (⟨3, ()⟩ : SoftPoint ℕ+ Unit) ∈ SoftSet.singlePoint n () :=
        hn ▸ SoftSet.mem_sup.mpr (Or.inr (SoftSet.mem_singlePoint_iff.mpr rfl))
      have h2n : (2 : ℕ+) = n := (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp h2)).1
      have h3n : (3 : ℕ+) = n := (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp h3)).1
      exact absurd (h2n.trans h3n.symm) (by decide)
    · rcases SoftSet.mem_sup.mp h1 with h12 | h13
      · exact absurd (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp h12)).1 (by decide)
      · exact absurd (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp h13)).1 (by decide)

/-- Because `ex2Comprehension` is not closed under binary joins, no soft topology on `(ℕ+, Unit)`
has `ex2Comprehension` as its exact collection of open soft sets. -/
theorem not_exists_softTopology_ex2Comprehension :
    ¬ ∃ τ : SoftTopology ℕ+ Unit, τ.IsOpen = (· ∈ ex2Comprehension) := by
  rintro ⟨τ, hτ⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := not_closed_sup_ex2Comprehension
  have hUopen : τ.IsOpen U := by rw [hτ]; exact hU
  have hVopen : τ.IsOpen V := by rw [hτ]; exact hV
  have hUVmem : U ⊔ V ∈ ex2Comprehension := by
    change (fun x ↦ x ∈ ex2Comprehension) (U ⊔ V)
    rw [← hτ]
    exact τ.isOpen_sup hUopen hVopen
  exact hUV hUVmem

private lemma isOpen_generateFrom_ex2_of_notMem {U : SoftSet ℕ+ Unit}
    (hnot1 : (⟨1, ()⟩ : SoftPoint ℕ+ Unit) ∉ U) :
    (SoftTopology.generateFrom ex2Comprehension).IsOpen U := by
  let S : Set (SoftSet ℕ+ Unit) :=
    {V | ∃ n : ℕ+, n ≠ 1 ∧ ⟨n, ()⟩ ∈ U ∧ V = SoftSet.singlePoint n ()}
  have hUeq : U = sSup S := by
    refine SoftSet.ext_iff_mem.mpr fun p ↦ ?_
    rcases p with ⟨n, ⟨⟩⟩
    rw [SoftSet.mem_sSup]
    refine ⟨fun hnU ↦ ?_, ?_⟩
    · have hn1 : n ≠ 1 := fun h1 ↦ hnot1 (h1 ▸ hnU)
      exact ⟨SoftSet.singlePoint n (), ⟨n, hn1, hnU, rfl⟩, SoftSet.mem_singlePoint_iff.mpr rfl⟩
    · rintro ⟨V, ⟨m, -, hmU, rfl⟩, hmem⟩
      rcases SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp hmem) with ⟨rfl, -⟩
      exact hmU
  rw [hUeq]
  refine (SoftTopology.generateFrom ex2Comprehension).isOpen_sSup ?_
  rintro V ⟨n, hn, -, rfl⟩
  exact SoftTopology.isOpen_generateFrom_of_mem
    ((mem_ex2Comprehension_iff _).mpr (Or.inr (Or.inl ⟨n, hn, rfl⟩)))

/-- The soft topology on `(ℕ+, Unit)` generated by `ex2Comprehension` coincides with the
Alexandroff soft topology `SoftTopology.alexandroff ⟨1, ()⟩`. -/
theorem generateFrom_ex2Comprehension_eq_alexandroff :
    SoftTopology.generateFrom ex2Comprehension = SoftTopology.alexandroff ⟨1, ()⟩ := by
  refine le_antisymm ?_ ?_
  · rw [SoftTopology.generateFrom_le_iff]
    intro U hU
    rw [SoftTopology.isOpen_alexandroff_iff]
    rcases (mem_ex2Comprehension_iff U).mp hU with rfl | ⟨n, hn, rfl⟩ | ⟨_, hfin⟩
    · exact Or.inl (SoftSet.mem_bot.not.mpr id)
    · refine Or.inl fun hmem ↦ hn ?_
      exact (SoftPoint.ext_iff.mp (SoftSet.mem_singlePoint_iff.mp hmem)).1.symm
    · exact Or.inr hfin
  · intro U hU
    rcases (SoftTopology.isOpen_alexandroff_iff ⟨1, ()⟩ U).mp hU with hnot1 | hfin
    · exact isOpen_generateFrom_ex2_of_notMem hnot1
    · by_cases h1 : (⟨1, ()⟩ : SoftPoint ℕ+ Unit) ∈ U
      · exact SoftTopology.isOpen_generateFrom_of_mem
          ((mem_ex2Comprehension_iff U).mpr (Or.inr (Or.inr ⟨h1, hfin⟩)))
      · exact isOpen_generateFrom_ex2_of_notMem h1

/-- The soft topology on `(ℕ+, Unit)` generated by `ex2Comprehension` is maximal soft compact. -/
theorem generateFrom_ex2Comprehension_isMaximalCompact :
    (SoftTopology.generateFrom ex2Comprehension).IsMaximalCompact := by
  rw [generateFrom_ex2Comprehension_eq_alexandroff]
  exact SoftTopology.isMaximalCompact_alexandroff ⟨1, ()⟩

end DefinitionsAndExample

/-! ### Closed Subsets, s-Extensions, and Characterizations of Maximal Soft Compactness -/

section Characterizations

variable {Z : Type u} {E : Type v}

/-- Every soft closed subset of a soft compact space is soft compact. -/
theorem closed_in_compact_isCompact {τ : SoftTopology Z E} (hτ : τ.IsCompact)
    {Y : SoftSet Z E} (hY : τ.IsClosed Y) : τ.IsCompactSet Y :=
  hτ.isCompactSet_of_isClosed hY

/-- The simple s-extension `sExtension τ Y` of a soft topology `τ` by a soft set `Y`, defined as
the soft topology generated by `τ` together with `Y`. -/
@[expose]
def sExtension (τ : SoftTopology Z E) (Y : SoftSet Z E) : SoftTopology Z E :=
  τ.simpleExtension Y

/-- Definitional unfolding of `sExtension`. -/
theorem sExtension_def (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    sExtension τ Y = τ.simpleExtension Y :=
  rfl

/-- `sExtension τ Y` coincides with `SoftTopology.simpleExtension τ Y`. -/
@[simp]
theorem sExtension_eq_simpleExtension (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    sExtension τ Y = τ.simpleExtension Y :=
  rfl

/-- Characterization of open soft sets in the simple s-extension `sExtension τ Y`. -/
theorem isOpen_sExtension_iff (τ : SoftTopology Z E) (Y W : SoftSet Z E) :
    (sExtension τ Y).IsOpen W ↔ ∃ U V, τ.IsOpen U ∧ τ.IsOpen V ∧ W = U ⊔ (V ⊓ Y) :=
  SoftTopology.isOpen_simpleExtension_iff τ Y W

/-- If `Y` is not `τ`-open, then `sExtension τ Y` is strictly finer than `τ`. -/
theorem sExtension_lt_of_not_isOpen {τ : SoftTopology Z E} {Y : SoftSet Z E}
    (hY : ¬ τ.IsOpen Y) : τ < sExtension τ Y :=
  SoftTopology.simpleExtension_lt_of_not_isOpen hY

/-- For a soft compact space `(Z, τ, E)`, the simple s-extension `sExtension τ Y` is soft compact
if and only if `Yᶜ` is soft compact in `τ`. -/
theorem sExtension_isCompact_iff {τ : SoftTopology Z E} (hτ : τ.IsCompact) (Y : SoftSet Z E) :
    (sExtension τ Y).IsCompact ↔ τ.IsCompactSet Yᶜ :=
  SoftTopology.simpleExtension_isCompact_iff hτ Y

/-- A soft topological space `(Z, τ, E)` is maximal soft compact if and only if a soft set is
`τ`-compact precisely when it is `τ`-closed. -/
theorem isMaximalCompact_iff_isCompactSet_iff_isClosed (τ : SoftTopology Z E) :
    τ.IsMaximalCompact ↔ ∀ K : SoftSet Z E, τ.IsCompactSet K ↔ τ.IsClosed K :=
  SoftTopology.isMaximalCompact_iff_isCompactSet_iff_isClosed τ

/-- A soft topological space `(Z, τ, E)` is maximal soft compact if and only if the collection of
all soft `τ`-closed sets equals the collection of all soft `τ`-compact sets. -/
theorem isMaximalCompact_iff_closedSet_eq_compactSet (τ : SoftTopology Z E) :
    τ.IsMaximalCompact ↔
      {K : SoftSet Z E | τ.IsClosed K} = {K : SoftSet Z E | τ.IsCompactSet K} := by
  rw [isMaximalCompact_iff_isCompactSet_iff_isClosed, Set.ext_iff]
  exact ⟨fun h K ↦ (h K).symm, fun h K ↦ (h K).symm⟩

/-- A soft compact topological space `(Z, τ, E)` is maximal soft compact if and only if every
soft continuous bijection from a soft compact space onto `(Z, τ, E)` is a soft homeomorphism. -/
theorem isMaximalCompact_iff_isContinuous_bijective_isHomeomorph {Z : Type u} {E : Type v}
    {τ : SoftTopology Z E} (hτ : τ.IsCompact) :
    τ.IsMaximalCompact ↔
      ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
        ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective → f.IsHomeomorph σ τ :=
  SoftTopology.isMaximalCompact_iff_isContinuous_bijective_isHomeomorph hτ

/-- Sharpness counterexample when `τ.IsCompact` is omitted: over `(ℕ, Unit)`, the discrete soft
topology is not maximal soft compact, yet every soft continuous bijection from any soft compact
space onto it is vacuously a soft homeomorphism. -/
theorem discrete_nat_unit_counterexample :
    ¬ (SoftTopology.discrete : SoftTopology ℕ Unit).IsMaximalCompact ∧
      ∀ {Y : Type*} {E' : Type*} {σ : SoftTopology Y E'}, σ.IsCompact →
        ∀ (f : SoftMap Y E' ℕ Unit),
          f.IsContinuous σ SoftTopology.discrete → f.Bijective →
            f.IsHomeomorph σ SoftTopology.discrete := by
  refine ⟨SoftTopology.not_isMaximalCompact_discrete_nat_unit, ?_⟩
  intro Y E' σ hσ f hf hbij
  exact ⟨hf, SoftTopology.vacuous_continuous_bijective_discrete_nat_unit hσ f hf hbij, hbij⟩

/-- Three-way `List.TFAE` equivalence for a soft compact space `(Z, τ, E)`: maximal soft
compactness, coincidence of soft compact and soft closed sets, and homeomorphism of every soft
continuous bijection from a soft compact space onto `(Z, τ, E)`. -/
theorem maxCompact_tfae {Z : Type u} {E : Type v} {τ : SoftTopology Z E} (hτ : τ.IsCompact) :
    List.TFAE
      [τ.IsMaximalCompact,
        ∀ K : SoftSet Z E, τ.IsCompactSet K ↔ τ.IsClosed K,
        ∀ {Y : Type u} {E' : Type v} {σ : SoftTopology Y E'}, σ.IsCompact →
          ∀ (f : SoftMap Y E' Z E), f.IsContinuous σ τ → f.Bijective →
            f.IsHomeomorph σ τ] := by
  tfae_have 1 ↔ 2 := isMaximalCompact_iff_isCompactSet_iff_isClosed τ
  tfae_have 1 ↔ 3 := isMaximalCompact_iff_isContinuous_bijective_isHomeomorph hτ
  tfae_finish

end Characterizations

/-! ### Separation and Stability Criteria for Maximal Soft Compactness -/

section SeparationAndStability

variable {Z : Type u} {E : Type v}

/-- If every singleton soft point `SoftSet.singlePoint z e` is soft closed in `τ`, then `τ` is soft
$T_1$. -/
theorem isT1_of_isClosed_point {τ : SoftTopology Z E}
    (h : ∀ z e, τ.IsClosed (SoftSet.singlePoint z e)) : τ.IsT1 :=
  SoftTopology.isT1_of_isClosed_point h

/-- Every maximal soft compact topological space is soft $T_1$. -/
theorem isT1_of_isMaximalCompact {τ : SoftTopology Z E} (h : τ.IsMaximalCompact) : τ.IsT1 :=
  h.isT1

/-- A soft set `A : SoftSet Z E` is stable if and only if there exists a subset `Y : Set Z`
such that `A e = Y` for every parameter `e : E`. -/
theorem isStableSoftSet_iff (A : SoftSet Z E) :
    SoftSet.IsStable A ↔ ∃ Y : Set Z, ∀ e, A e = Y :=
  SoftSet.isStable_iff

/-- A soft topological space `(Z, τ, E)` is stable if and only if every `τ`-open soft set is
stable. -/
theorem isStableSoftSpace_iff (τ : SoftTopology Z E) :
    τ.IsStable ↔ ∀ ⦃U : SoftSet Z E⦄, τ.IsOpen U → SoftSet.IsStable U :=
  SoftTopology.isStable_iff

/-- In a stable soft $T_2$ topological space, every soft compact set is soft closed. -/
theorem isClosed_of_isCompactSet_of_isStable_isT2 {τ : SoftTopology Z E}
    (hs : τ.IsStable) (ht2 : τ.IsT2) {K : SoftSet Z E} (hK : τ.IsCompactSet K) :
    τ.IsClosed K :=
  hs.isClosed_of_isCompactSet_of_isT2 ht2 hK

/-- Every stable soft compact $T_2$ topological space is maximal soft compact. -/
theorem isMaximalCompact_of_isStable_isCompact_isT2 {τ : SoftTopology Z E}
    (hs : τ.IsStable) (hc : τ.IsCompact) (ht2 : τ.IsT2) : τ.IsMaximalCompact :=
  SoftTopology.isMaximalCompact_of_isStable_isCompact_isT2 hs hc ht2

end SeparationAndStability

end

end Papers.arxiv_2208_07691
