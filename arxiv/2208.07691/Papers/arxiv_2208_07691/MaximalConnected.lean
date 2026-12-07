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

public import Mathlib.Basic.Real.Basic
public import PaperLib.Topology.SoftTopology.Connected

/-!
# Maximal Soft Connected Topologies

Formalization of Subsection 3.2 (*Maximal soft connected topologies*, lines 310--387) of
Samer Al Ghour and Zanyar A. Ameen, *Soft Maximal Topologies* (`arXiv:2208.07691v2`), under
standard Lean axioms.

## Main declarations

- `softConnected_iff`, `maximalSoftConnected_iff`, `maximalSoftConnected_iff_le`,
  `softSubmaximal_iff`: characterizations of soft connectedness, maximal soft connectedness, and
  soft submaximality.
- `ex3Topology`, `ex3Topology_def`, `isOpen_ex3Topology_iff`, `isOpen_ex3Topology_iff_apply`,
  `ex3_isMaximalConnected`: particular point maximal soft connected space on `(ℝ, Bool)` at
  `⟨(0 : ℝ), false⟩`.
- `ex1Topology`, `ex1Topology_def`, `isOpen_ex1Topology_iff`, `isOpen_ex1Topology_iff_apply`,
  `ex1_isMaximalConnected`, `ex1_sliceTopology_false_eq`,
  `ex1_sliceTopology_false_isMaximalConnected`, `ex1_sliceTopology_true_eq_bot`,
  `ex1_sliceTopology_true_isOpen`, `ex1_sliceTopology_true_not_connected`,
  `ex1_sliceTopology_true_not_isMaximalConnected`: excluded point maximal soft connected space on
  `(ℝ, Bool)` at `⟨(0 : ℝ), false⟩` and comparison of its parameter-slice crisp topologies.
- `maxconnthm_valid`, `maxconnthm_converse_counterexample`: open/closed splitting of complementary
  soft connected subsets in a maximal soft connected space and a counterexample on `(Fin 3, Unit)`
  refuting the converse stated in the source.
- `maximalConnected_isT0`, `maximalConnected_subspace_of_isOpen`,
  `maximalConnected_subspace_of_isClosed`, `simpleExtension_isConnected_of_isDense`,
  `maximalConnected_isSubmaximal`, `maximalConnected_subspace`: soft $T_0$ separation, soft
  submaximality, connectedness under dense simple extensions, and hereditary maximal connectedness
  on soft connected subspaces.

## Source correspondence

- Soft connectedness (`main.tex:311--313`, citing Lin): `SoftTopology.IsConnected` and
  `Papers.arxiv_2208_07691.softConnected_iff`.
- Maximal soft connectedness (, `main.tex:314--316`):
  `SoftTopology.IsMaximalConnected`, `Papers.arxiv_2208_07691.maximalSoftConnected_iff`, and
  `Papers.arxiv_2208_07691.maximalSoftConnected_iff_le`.
- Particular point maximal soft connected example (, `main.tex:319--321`):
  `ex3Topology`, `isOpen_ex3Topology_iff`, `isOpen_ex3Topology_iff_apply`, and
  `ex3_isMaximalConnected`.
- Excluded point maximal soft connected example (, `main.tex:324--326`) and
  parameter-slice crisp topology remark (`main.tex:328--330`): `ex1Topology`,
  `isOpen_ex1Topology_iff`, `isOpen_ex1Topology_iff_apply`, `ex1_isMaximalConnected`,
  `ex1_sliceTopology_false_eq`, `ex1_sliceTopology_false_isMaximalConnected`,
  `ex1_sliceTopology_true_eq_bot`, `ex1_sliceTopology_true_isOpen`,
  `ex1_sliceTopology_true_not_connected`, and `ex1_sliceTopology_true_not_isMaximalConnected`.
- Connected complementary partition theorem (, `main.tex:332--337`):
  `maxconnthm_valid` and `maxconnthm_converse_counterexample`.
- Maximal soft connected spaces are soft $T_0$ (`main.tex:339--341`): `maximalConnected_isT0`.
- Hereditary maximal connectedness for soft open connected subsets (,
  `main.tex:346--348`): `maximalConnected_subspace_of_isOpen`.
- Hereditary maximal connectedness for soft closed connected subsets (,
  `main.tex:354--356`): `maximalConnected_subspace_of_isClosed`.
- Soft submaximality (`main.tex:362--364`, citing Ilango and Ravindran):
  `SoftTopology.IsSubmaximal` and `Papers.arxiv_2208_07691.softSubmaximal_iff`.
- Connectedness of simple extensions by soft dense sets (,
  `main.tex:367--369`): `simpleExtension_isConnected_of_isDense`.
- Maximal soft connected spaces are soft submaximal (,
  `main.tex:374--376`): `maximalConnected_isSubmaximal`.
- Hereditary maximal connectedness for arbitrary soft connected subsets
  (, `main.tex:381--383`): `maximalConnected_subspace`.

## Formalization notes

- In  (`main.tex:332--337` of `arXiv:2208.07691v2`), the theorem statement
  reverses the direction of the implication actually proved on lines 335--337: the proof assumes
  that the ambient soft topology is maximal soft connected and that both `(Y, E)` and `(Y^c, E)`
  are soft connected, and deduces that either `(Y, E)` or `(Y^c, E)` is soft open
  (`maxconnthm_valid`). The stated converse does not hold in general, as witnessed by
  `maxconnthm_converse_counterexample` on `(Fin 3, Unit)`.
-/

namespace Papers.arxiv_2208_07691

public section

open Set Topology PaperLib

/-! ### Definitions and concrete maximal soft connected examples -/

/-- A soft topology `τ` is soft connected if `(⊤ : SoftSet Z E) ≠ ⊥` and `⊤` cannot be written as
the join of two disjoint non-null `τ`-open soft sets. -/
theorem softConnected_iff {Z : Type*} {E : Type*} (τ : SoftTopology Z E) :
    τ.IsConnected ↔
      (⊤ : SoftSet Z E) ≠ ⊥ ∧
        ∀ U V, τ.IsOpen U → τ.IsOpen V → Disjoint U V → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥ :=
  SoftTopology.isConnected_iff

/-- A soft connected topology `τ` is maximal soft connected if no strictly finer soft topology
`τ < τ'` is soft connected. -/
theorem maximalSoftConnected_iff {Z : Type*} {E : Type*} (τ : SoftTopology Z E) :
    τ.IsMaximalConnected ↔ τ.IsConnected ∧ ∀ τ', τ < τ' → ¬ τ'.IsConnected :=
  SoftTopology.isMaximalConnected_iff

/-- A soft connected topology `τ` is maximal soft connected if and only if no distinct finer soft
topology `τ ≤ τ'` (`τ' ≠ τ`) is soft connected. -/
theorem maximalSoftConnected_iff_le {Z : Type*} {E : Type*} (τ : SoftTopology Z E) :
    τ.IsMaximalConnected ↔ τ.IsConnected ∧ ∀ τ', τ ≤ τ' → τ' ≠ τ → ¬ τ'.IsConnected := by
  rw [SoftTopology.isMaximalConnected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h τ' hle hne ↦ h τ' (lt_of_le_of_ne hle hne.symm), ?_⟩
  exact fun h τ' hlt ↦ h τ' hlt.le hlt.ne'

/-- The particular point soft topology on `(ℝ, Bool)` at the soft point `⟨(0 : ℝ), false⟩`, where
a soft set is open if and only if it is null or contains `⟨(0 : ℝ), false⟩`. -/
@[expose]
def ex3Topology : SoftTopology ℝ Bool :=
  SoftTopology.particularPoint ⟨(0 : ℝ), false⟩

/-- Definitional unfolding of `ex3Topology`. -/
theorem ex3Topology_def :
    ex3Topology = SoftTopology.particularPoint ⟨(0 : ℝ), false⟩ := rfl

/-- Characterization of soft open sets in `ex3Topology` in terms of soft point membership. -/
@[simp]
theorem isOpen_ex3Topology_iff {U : SoftSet ℝ Bool} :
    ex3Topology.IsOpen U ↔ U = ⊥ ∨ (⟨(0 : ℝ), false⟩ : SoftPoint ℝ Bool) ∈ U :=
  SoftTopology.isOpen_particularPoint_iff

/-- Characterization of soft open sets in `ex3Topology` in terms of the `false` slice. -/
theorem isOpen_ex3Topology_iff_apply {U : SoftSet ℝ Bool} :
    ex3Topology.IsOpen U ↔ U = ⊥ ∨ (0 : ℝ) ∈ U false :=
  isOpen_ex3Topology_iff

/-- The particular point soft topology `ex3Topology` on `(ℝ, Bool)` is maximal soft connected. -/
theorem ex3_isMaximalConnected : ex3Topology.IsMaximalConnected :=
  SoftTopology.isMaximalConnected_particularPoint ⟨(0 : ℝ), false⟩

/-- The excluded point soft topology on `(ℝ, Bool)` at the soft point `⟨(0 : ℝ), false⟩`, where
a soft set is open if and only if it omits `⟨(0 : ℝ), false⟩` or equals `⊤`. -/
@[expose]
def ex1Topology : SoftTopology ℝ Bool :=
  SoftTopology.excludedPoint ⟨(0 : ℝ), false⟩

/-- Definitional unfolding of `ex1Topology`. -/
theorem ex1Topology_def :
    ex1Topology = SoftTopology.excludedPoint ⟨(0 : ℝ), false⟩ := rfl

/-- Characterization of soft open sets in `ex1Topology` in terms of soft point membership. -/
@[simp]
theorem isOpen_ex1Topology_iff {U : SoftSet ℝ Bool} :
    ex1Topology.IsOpen U ↔ (⟨(0 : ℝ), false⟩ : SoftPoint ℝ Bool) ∉ U ∨ U = ⊤ :=
  SoftTopology.isOpen_excludedPoint_iff

/-- Characterization of soft open sets in `ex1Topology` in terms of the `false` slice. -/
theorem isOpen_ex1Topology_iff_apply {U : SoftSet ℝ Bool} :
    ex1Topology.IsOpen U ↔ (0 : ℝ) ∉ U false ∨ U = ⊤ :=
  isOpen_ex1Topology_iff

/-- The excluded point soft topology `ex1Topology` on `(ℝ, Bool)` is maximal soft connected. -/
theorem ex1_isMaximalConnected : ex1Topology.IsMaximalConnected :=
  SoftTopology.isMaximalConnected_excludedPoint ⟨(0 : ℝ), false⟩

/-- The parameter-slice crisp topology of `ex1Topology` at `false` is the crisp excluded point
topology on `ℝ` at `0`. -/
theorem ex1_sliceTopology_false_eq :
    ex1Topology.sliceTopology false = TopologicalSpace.excludedPoint ℝ (0 : ℝ) := by
  ext S
  rw [SoftTopology.isOpen_sliceTopology_iff, TopologicalSpace.isOpen_excludedPoint_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    rcases isOpen_ex1Topology_iff_apply.mp hU with h0 | rfl
    · exact Or.inl h0
    · exact Or.inr rfl
  · rintro (h0 | rfl)
    · refine ⟨⟨fun b ↦ if b then ∅ else S⟩, ?_, rfl⟩
      exact isOpen_ex1Topology_iff_apply.mpr (Or.inl h0)
    · exact ⟨⊤, ex1Topology.isOpen_top, rfl⟩

/-- The parameter-slice crisp topology of `ex1Topology` at `false` is maximal crisp connected on
`ℝ`. -/
theorem ex1_sliceTopology_false_isMaximalConnected :
    @TopologicalSpace.IsMaximalConnected ℝ (ex1Topology.sliceTopology false) := by
  rw [ex1_sliceTopology_false_eq]
  exact TopologicalSpace.isMaximalConnected_excludedPoint (0 : ℝ)

/-- Every subset of `ℝ` is open in the parameter-slice crisp topology of `ex1Topology` at
`true`. -/
theorem ex1_sliceTopology_true_isOpen (S : Set ℝ) :
    IsOpen[ex1Topology.sliceTopology true] S := by
  rw [SoftTopology.isOpen_sliceTopology_iff]
  refine ⟨⟨fun b ↦ if b then S else ∅⟩, ?_, rfl⟩
  exact isOpen_ex1Topology_iff_apply.mpr (Or.inl (Set.notMem_empty (0 : ℝ)))

/-- The parameter-slice crisp topology of `ex1Topology` at `true` is the discrete crisp topology
`⊥` on `ℝ`. -/
theorem ex1_sliceTopology_true_eq_bot :
    ex1Topology.sliceTopology true = ⊥ := by
  ext S
  exact ⟨fun _ ↦ trivial, fun _ ↦ ex1_sliceTopology_true_isOpen S⟩

/-- The parameter-slice crisp topology of `ex1Topology` at `true` is not crisp connected. -/
theorem ex1_sliceTopology_true_not_connected :
    ¬ @ConnectedSpace ℝ (ex1Topology.sliceTopology true) := by
  intro hc
  rw [@connectedSpace_iff_univ ℝ (ex1Topology.sliceTopology true)] at hc
  obtain ⟨x, -, hx1, hx2⟩ := hc.2 ({(0 : ℝ)} : Set ℝ) ({(0 : ℝ)}ᶜ : Set ℝ)
    (ex1_sliceTopology_true_isOpen _) (ex1_sliceTopology_true_isOpen _)
    (fun x _ ↦ by simp) ⟨(0 : ℝ), trivial, rfl⟩ ⟨(1 : ℝ), trivial, by norm_num⟩
  exact hx2 hx1

/-- The parameter-slice crisp topology of `ex1Topology` at `true` is not maximal crisp
connected. -/
theorem ex1_sliceTopology_true_not_isMaximalConnected :
    ¬ @TopologicalSpace.IsMaximalConnected ℝ (ex1Topology.sliceTopology true) :=
  fun hmc ↦ ex1_sliceTopology_true_not_connected
    ((@TopologicalSpace.isMaximalConnected_iff ℝ (ex1Topology.sliceTopology true)).mp hmc).1

/-! ### Structure, separation, submaximality, and subspaces of maximal soft connected spaces -/

/-- If `τ` is a maximal soft connected topology and both `Y` and `Yᶜ` are soft connected subsets,
then at least one of `Y` or `Yᶜ` is `τ`-open. -/
theorem maxconnthm_valid {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hY : τ.IsConnectedSet Y)
    (hYc : τ.IsConnectedSet Yᶜ) : τ.IsOpen Y ∨ τ.IsOpen Yᶜ :=
  h.isOpen_or_isOpen_compl_of_isConnectedSet hY hYc

/-- Counterexample on `(Fin 3, Unit)` showing that `τ` being soft connected, `Y` being soft open,
and both `Y` and `Yᶜ` being soft connected subsets do not imply that `τ` is maximal soft
connected. -/
theorem maxconnthm_converse_counterexample :
    ∃ (τ : SoftTopology (Fin 3) Unit) (Y : SoftSet (Fin 3) Unit),
      τ.IsConnected ∧ τ.IsConnectedSet Y ∧ τ.IsConnectedSet Yᶜ ∧ τ.IsOpen Y ∧
        ¬ τ.IsMaximalConnected := by
  let Y : SoftSet (Fin 3) Unit := SoftSet.const ({0, 1} : Set (Fin 3))
  let τ : SoftTopology (Fin 3) Unit := (⊥ : SoftTopology (Fin 3) Unit).simpleExtension Y
  obtain ⟨hYo, hYc1, hYc2, hnot⟩ := SoftTopology.not_isMaximalConnected_fin3_unit
  refine ⟨τ, Y, ?_, hYc1, hYc2, hYo, hnot⟩
  refine ⟨SoftSet.ne_bot_iff_exists_mem.mpr ⟨⟨0, ()⟩, trivial⟩, fun U V hU hV hdisj hcov ↦ ?_⟩
  have classify : ∀ W : SoftSet (Fin 3) Unit, τ.IsOpen W → W = ⊥ ∨ W = Y ∨ W = ⊤ := by
    intro W hW
    rcases (SoftTopology.isOpen_simpleExtension_iff _ _ _).mp hW with ⟨U₁, U₂, hU₁, hU₂, rfl⟩
    rcases SoftTopology.bot_isOpen_iff.mp hU₁ with rfl | rfl <;>
      rcases SoftTopology.bot_isOpen_iff.mp hU₂ with rfl | rfl <;>
      simp
  have h2cov : (⟨(2 : Fin 3), ()⟩ : SoftPoint (Fin 3) Unit) ∈ U ⊔ V := hcov ▸ trivial
  have h2notY : (⟨(2 : Fin 3), ()⟩ : SoftPoint (Fin 3) Unit) ∉ Y := by
    simp [Y]
  rcases SoftSet.mem_sup.mp h2cov with h2U | h2V
  · rcases classify U hU with rfl | rfl | rfl
    · exact False.elim h2U
    · exact False.elim (h2notY h2U)
    · exact Or.inr (by simpa [SoftSet.disjoint_iff_inf_eq_bot] using hdisj)
  · rcases classify V hV with rfl | rfl | rfl
    · exact False.elim h2V
    · exact False.elim (h2notY h2V)
    · exact Or.inl (by simpa [SoftSet.disjoint_iff_inf_eq_bot] using hdisj)

/-- Every maximal soft connected space is soft $T_0$. -/
theorem maximalConnected_isT0 {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) : τ.IsT0 :=
  h.isT0

/-- Every soft open, soft connected subset of a maximal soft connected space is maximal soft
connected as a soft subspace. -/
theorem maximalConnected_subspace_of_isOpen {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYo : τ.IsOpen Y) (hYc : τ.IsConnectedSet Y) :
    (τ.subspace Y).IsMaximalConnected :=
  h.subspace_of_isOpen hYo hYc

/-- Every soft closed, soft connected subset of a maximal soft connected space is maximal soft
connected as a soft subspace. -/
theorem maximalConnected_subspace_of_isClosed {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYcl : τ.IsClosed Y)
    (hYc : τ.IsConnectedSet Y) : (τ.subspace Y).IsMaximalConnected :=
  h.subspace_of_isClosed hYcl hYc

/-- A soft topological space is soft submaximal if and only if every soft dense set is soft
open. -/
theorem softSubmaximal_iff {Z : Type*} {E : Type*} (τ : SoftTopology Z E) :
    τ.IsSubmaximal ↔ ∀ ⦃D : SoftSet Z E⦄, τ.IsDense D → τ.IsOpen D :=
  SoftTopology.isSubmaximal_iff

/-- Extending a soft connected topology `τ` by a `τ`-dense soft set `D` yields a soft connected
topology. -/
theorem simpleExtension_isConnected_of_isDense {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (hc : τ.IsConnected) {D : SoftSet Z E} (hD : τ.IsDense D) :
    (τ.simpleExtension D).IsConnected :=
  SoftTopology.simpleExtension_isConnected_of_isDense hc hD

/-- Every maximal soft connected space is soft submaximal. -/
theorem maximalConnected_isSubmaximal {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) : τ.IsSubmaximal :=
  h.isSubmaximal

/-- Every soft connected subset of a maximal soft connected space is maximal soft connected as a
soft subspace. -/
theorem maximalConnected_subspace {Z : Type*} {E : Type*} {τ : SoftTopology Z E}
    (h : τ.IsMaximalConnected) {Y : SoftSet Z E} (hYc : τ.IsConnectedSet Y) :
    (τ.subspace Y).IsMaximalConnected :=
  h.subspace hYc

end

end Papers.arxiv_2208_07691
