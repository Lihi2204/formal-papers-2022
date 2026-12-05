module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2211_06133.Defs

/-!
# Discrete Grid Point Sets and Stencil Geometry for Local-Basis Difference Potentials

Formalization of discrete grid point sets, centered finite-difference stencils, and 2D cut-cell
neighborhoods from Qing Xia, *Local-basis Difference Potentials Method for elliptic PDEs in complex
geometry* (`arXiv:2211.06133v1`, `tex/schemes.tex`).

## Main declarations

- `Papers.arxiv_2211_06133.StencilGrid`, `Papers.arxiv_2211_06133.StencilGrid.mem_stencil_self`,
  `Papers.arxiv_2211_06133.StencilGrid.mem_stencil_comm`,
  `Papers.arxiv_2211_06133.mPlusOfSet`, `Papers.arxiv_2211_06133.mMinus`,
  `Papers.arxiv_2211_06133.nZero`, `Papers.arxiv_2211_06133.nPlus`,
  `Papers.arxiv_2211_06133.nMinus`, `Papers.arxiv_2211_06133.gamma`,
  `Papers.arxiv_2211_06133.gammaPlus`, `Papers.arxiv_2211_06133.gammaMinus`,
  `Papers.arxiv_2211_06133.gamma_subset_m0`,
  `Papers.arxiv_2211_06133.gamma_eq_gammaPlus_union_gammaMinus`,
  `Papers.arxiv_2211_06133.gammaPlus_disjoint_gammaMinus`,
  `Papers.arxiv_2211_06133.card_gamma_eq`,
  `Papers.arxiv_2211_06133.nPlus_sdiff_mPlus_eq_gammaMinus`,
  `Papers.arxiv_2211_06133.card_nPlus_sub_card_mPlus`,
  `Papers.arxiv_2211_06133.nMinus_inter_mPlus_eq_gammaPlus`,
  `Papers.arxiv_2211_06133.stencil_subset_mPlus_of_mem_mPlus_sdiff_gammaPlus`,
  `Papers.arxiv_2211_06133.disjoint_stencil_mPlus_of_mem_mMinus_sdiff_gammaMinus`.
- `Papers.arxiv_2211_06133.gridPoint1D`, `Papers.arxiv_2211_06133.stencil1D`,
  `Papers.arxiv_2211_06133.uniform1DGrid`, `Papers.arxiv_2211_06133.nZero_uniform1DGrid`,
  `Papers.arxiv_2211_06133.mPlusOfSet_uniform1DGrid_Icc`,
  `Papers.arxiv_2211_06133.mPlusOfSet_uniform1DGrid_Ioo`,
  `Papers.arxiv_2211_06133.card_gamma_uniform1DGrid_O2`,
  `Papers.arxiv_2211_06133.card_gamma_uniform1DGrid_O4`, `Papers.arxiv_2211_06133.stencil2D`,
  `Papers.arxiv_2211_06133.uniform2DGrid`, `Papers.arxiv_2211_06133.nZero_uniform2DGrid`,
  `Papers.arxiv_2211_06133.cellVertices`, `Papers.arxiv_2211_06133.cellBlockO4`,
  `Papers.arxiv_2211_06133.etaPoints`, `Papers.arxiv_2211_06133.omegaPoints`,
  `Papers.arxiv_2211_06133.zetaPoints`, `Papers.arxiv_2211_06133.zetaPlus`,
  `Papers.arxiv_2211_06133.zetaMinus`, `Papers.arxiv_2211_06133.card_zeta_eq`,
  `Papers.arxiv_2211_06133.gammaMinusLayer1`, `Papers.arxiv_2211_06133.gammaMinusLayer2`,
  `Papers.arxiv_2211_06133.gammaMinusLayer1_union_layer2`,
  `Papers.arxiv_2211_06133.gammaMinusLayer1_disjoint_layer2`.

## Source correspondence (`tex/schemes.tex`)

-  (line 24): `Papers.arxiv_2211_06133.stencil1D`,
  `Papers.arxiv_2211_06133.uniform1DGrid`.
-  (lines 28–37): `Papers.arxiv_2211_06133.mPlusOfSet`,
  `Papers.arxiv_2211_06133.mMinus`, `Papers.arxiv_2211_06133.nZero`,
  `Papers.arxiv_2211_06133.nPlus`, `Papers.arxiv_2211_06133.nMinus`,
  `Papers.arxiv_2211_06133.gamma`, `Papers.arxiv_2211_06133.gammaPlus`,
  `Papers.arxiv_2211_06133.gammaMinus`, and partition identities.
-  (line 494): `Papers.arxiv_2211_06133.stencil2D`,
  `Papers.arxiv_2211_06133.uniform2DGrid`.
-  (lines 625–634): `Papers.arxiv_2211_06133.cellVertices`,
  `Papers.arxiv_2211_06133.etaPoints`, `Papers.arxiv_2211_06133.omegaPoints`.
-  (lines 674–693): `Papers.arxiv_2211_06133.zetaPoints`,
  `Papers.arxiv_2211_06133.zetaPlus`, `Papers.arxiv_2211_06133.zetaMinus`,
  `Papers.arxiv_2211_06133.card_zeta_eq`,
  `Papers.arxiv_2211_06133.stencil_subset_mPlus_of_mem_omegaPoints`,
  `Papers.arxiv_2211_06133.disjoint_stencil_mPlus_of_mem_etaPoints`.
-  (lines 822–831): `Papers.arxiv_2211_06133.cellBlockO4`,
  `Papers.arxiv_2211_06133.etaPoints_eq_sdiff_gamma_inter_mMinus`,
  `Papers.arxiv_2211_06133.omegaPoints_eq_sdiff_gamma_inter_mPlus`.
- O4 boundary layers (line 849): `Papers.arxiv_2211_06133.gammaMinusLayer1`,
  `Papers.arxiv_2211_06133.gammaMinusLayer2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06133

/-! ### Discrete Point Sets -/

section PointSets
variable {G : Type*} [DecidableEq G]

/-- Interior grid point set `M⁺ = M⁰ ∩ Ω` obtained by filtering `grid.m0` by `Ω : Set G`. -/
noncomputable def mPlusOfSet (grid : StencilGrid G) (Ω : Set G) : Finset G :=
  @Finset.filter G (· ∈ Ω) (Classical.decPred (· ∈ Ω)) grid.m0
theorem mPlusOfSet_def (grid : StencilGrid G) (Ω : Set G) :
    mPlusOfSet grid Ω = @Finset.filter G (· ∈ Ω) (Classical.decPred (· ∈ Ω)) grid.m0 := rfl
@[simp, grind =]
theorem mem_mPlusOfSet {grid : StencilGrid G} {Ω : Set G} {x : G} :
    x ∈ mPlusOfSet grid Ω ↔ x ∈ grid.m0 ∧ x ∈ Ω := by simp [mPlusOfSet]
/-- The filtered interior point set `mPlusOfSet grid Ω` is a subset of `grid.m0`. -/
theorem mPlusOfSet_subset (grid : StencilGrid G) (Ω : Set G) : mPlusOfSet grid Ω ⊆ grid.m0 :=
  fun _ hx ↦ (mem_mPlusOfSet.mp hx).1
/-- Exterior auxiliary grid point set `M⁻ = M⁰ \ M⁺`. -/
def mMinus (grid : StencilGrid G) (mPlus : Finset G) : Finset G := grid.m0 \ mPlus
theorem mMinus_def (grid : StencilGrid G) (mPlus : Finset G) :
    mMinus grid mPlus = grid.m0 \ mPlus := rfl
@[simp, grind =]
theorem mem_mMinus {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ mMinus grid mPlus ↔ x ∈ grid.m0 ∧ x ∉ mPlus := Finset.mem_sdiff
/-- Total auxiliary stencil point set `N⁰ = ⋃_{x ∈ M⁰} N(x)`. -/
def nZero (grid : StencilGrid G) : Finset G := grid.m0.biUnion grid.stencil
theorem nZero_def (grid : StencilGrid G) : nZero grid = grid.m0.biUnion grid.stencil := rfl
@[simp, grind =]
theorem mem_nZero {grid : StencilGrid G} {x : G} :
    x ∈ nZero grid ↔ ∃ y ∈ grid.m0, x ∈ grid.stencil y := Finset.mem_biUnion
/-- Interior stencil point set `N⁺ = ⋃_{x ∈ M⁺} N(x)`. -/
def nPlus (grid : StencilGrid G) (mPlus : Finset G) : Finset G := mPlus.biUnion grid.stencil
theorem nPlus_def (grid : StencilGrid G) (mPlus : Finset G) :
    nPlus grid mPlus = mPlus.biUnion grid.stencil := rfl
@[simp, grind =]
theorem mem_nPlus {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ nPlus grid mPlus ↔ ∃ y ∈ mPlus, x ∈ grid.stencil y := Finset.mem_biUnion
/-- Exterior stencil point set `N⁻ = ⋃_{x ∈ M⁻} N(x)`. -/
def nMinus (grid : StencilGrid G) (mPlus : Finset G) : Finset G :=
  (mMinus grid mPlus).biUnion grid.stencil
theorem nMinus_def (grid : StencilGrid G) (mPlus : Finset G) :
    nMinus grid mPlus = (mMinus grid mPlus).biUnion grid.stencil := rfl
@[simp, grind =]
theorem mem_nMinus {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ nMinus grid mPlus ↔ ∃ y ∈ mMinus grid mPlus, x ∈ grid.stencil y := Finset.mem_biUnion
/-- Discrete grid boundary `γ = N⁺ ∩ N⁻`. -/
def gamma (grid : StencilGrid G) (mPlus : Finset G) : Finset G :=
  nPlus grid mPlus ∩ nMinus grid mPlus
theorem gamma_def (grid : StencilGrid G) (mPlus : Finset G) :
    gamma grid mPlus = nPlus grid mPlus ∩ nMinus grid mPlus := rfl
@[simp, grind =]
theorem mem_gamma {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ gamma grid mPlus ↔ x ∈ nPlus grid mPlus ∧ x ∈ nMinus grid mPlus := Finset.mem_inter
/-- Interior discrete grid boundary `γ⁺ = M⁺ ∩ γ`. -/
def gammaPlus (grid : StencilGrid G) (mPlus : Finset G) : Finset G := mPlus ∩ gamma grid mPlus
theorem gammaPlus_def (grid : StencilGrid G) (mPlus : Finset G) :
    gammaPlus grid mPlus = mPlus ∩ gamma grid mPlus := rfl
@[simp, grind =]
theorem mem_gammaPlus {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ gammaPlus grid mPlus ↔ x ∈ mPlus ∧ x ∈ gamma grid mPlus := Finset.mem_inter
/-- Exterior discrete grid boundary `γ⁻ = M⁻ ∩ γ`. -/
def gammaMinus (grid : StencilGrid G) (mPlus : Finset G) : Finset G :=
  mMinus grid mPlus ∩ gamma grid mPlus
theorem gammaMinus_def (grid : StencilGrid G) (mPlus : Finset G) :
    gammaMinus grid mPlus = mMinus grid mPlus ∩ gamma grid mPlus := rfl
@[simp, grind =]
theorem mem_gammaMinus {grid : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ gammaMinus grid mPlus ↔ x ∈ mMinus grid mPlus ∧ x ∈ gamma grid mPlus := Finset.mem_inter

theorem mMinus_subset_m0 (grid : StencilGrid G) (mPlus : Finset G) :
    mMinus grid mPlus ⊆ grid.m0 := Finset.sdiff_subset
theorem disjoint_mPlus_mMinus (grid : StencilGrid G) (mPlus : Finset G) :
    Disjoint mPlus (mMinus grid mPlus) := disjoint_sdiff_self_right
theorem mMinus_subset_nMinus (grid : StencilGrid G) (mPlus : Finset G) :
    mMinus grid mPlus ⊆ nMinus grid mPlus := fun _ hx ↦
  mem_nMinus.mpr ⟨_, hx, grid.mem_stencil_self (mMinus_subset_m0 grid mPlus hx)⟩
theorem nMinus_subset_nZero (grid : StencilGrid G) (mPlus : Finset G) :
    nMinus grid mPlus ⊆ nZero grid := fun _ hx ↦
  let ⟨y, hy, hxy⟩ := mem_nMinus.mp hx; mem_nZero.mpr ⟨y, mMinus_subset_m0 grid mPlus hy, hxy⟩
theorem gamma_subset_nPlus (grid : StencilGrid G) (mPlus : Finset G) :
    gamma grid mPlus ⊆ nPlus grid mPlus := Finset.inter_subset_left
theorem gamma_subset_nMinus (grid : StencilGrid G) (mPlus : Finset G) :
    gamma grid mPlus ⊆ nMinus grid mPlus := Finset.inter_subset_right
theorem gammaPlus_subset_mPlus (grid : StencilGrid G) (mPlus : Finset G) :
    gammaPlus grid mPlus ⊆ mPlus := Finset.inter_subset_left
theorem gammaPlus_subset_gamma (grid : StencilGrid G) (mPlus : Finset G) :
    gammaPlus grid mPlus ⊆ gamma grid mPlus := Finset.inter_subset_right
theorem gammaMinus_subset_mMinus (grid : StencilGrid G) (mPlus : Finset G) :
    gammaMinus grid mPlus ⊆ mMinus grid mPlus := Finset.inter_subset_left
theorem gammaMinus_subset_gamma (grid : StencilGrid G) (mPlus : Finset G) :
    gammaMinus grid mPlus ⊆ gamma grid mPlus := Finset.inter_subset_right
/-- The interior and exterior discrete grid boundaries `γ⁺` and `γ⁻` are disjoint. -/
theorem gammaPlus_disjoint_gammaMinus (grid : StencilGrid G) (mPlus : Finset G) :
    Disjoint (gammaPlus grid mPlus) (gammaMinus grid mPlus) :=
  (disjoint_mPlus_mMinus grid mPlus).mono
    (gammaPlus_subset_mPlus grid mPlus) (gammaMinus_subset_mMinus grid mPlus)
theorem mPlus_union_mMinus {grid : StencilGrid G} {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0) :
    mPlus ∪ mMinus grid mPlus = grid.m0 := Finset.union_sdiff_of_subset hmPlus
theorem card_mPlus_add_card_mMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) : mPlus.card + (mMinus grid mPlus).card = grid.m0.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_mPlus_mMinus grid mPlus), mPlus_union_mMinus hmPlus]
theorem mPlus_subset_nPlus {grid : StencilGrid G} {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0) :
    mPlus ⊆ nPlus grid mPlus := fun _ hx ↦ mem_nPlus.mpr ⟨_, hx, grid.mem_stencil_self (hmPlus hx)⟩
theorem nPlus_subset_nZero {grid : StencilGrid G} {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0) :
    nPlus grid mPlus ⊆ nZero grid := fun _ hx ↦
  let ⟨y, hy, hxy⟩ := mem_nPlus.mp hx; mem_nZero.mpr ⟨y, hmPlus hy, hxy⟩
theorem nPlus_union_nMinus {grid : StencilGrid G} {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0) :
    nPlus grid mPlus ∪ nMinus grid mPlus = nZero grid := by
  ext x; simp only [Finset.mem_union, mem_nPlus, mem_nMinus, mem_nZero]
  refine ⟨by rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩); exacts
      [⟨y, hmPlus hy, hxy⟩, ⟨y, mMinus_subset_m0 grid mPlus hy, hxy⟩],
    fun ⟨y, hy, hxy⟩ ↦ if hym : y ∈ mPlus then Or.inl ⟨y, hym, hxy⟩
      else Or.inr ⟨y, mem_mMinus.mpr ⟨hy, hym⟩, hxy⟩⟩
/-- Under the buffer inclusion `N⁺ ⊆ M⁰`, the discrete boundary `γ` lies inside `M⁰`. -/
theorem gamma_subset_m0 {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) : gamma grid mPlus ⊆ grid.m0 :=
  (gamma_subset_nPlus grid mPlus).trans hnPlus
/-- Under `N⁺ ⊆ M⁰`, `γ` partitions as `γ⁺ ∪ γ⁻`. -/
theorem gamma_eq_gammaPlus_union_gammaMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) :
    gamma grid mPlus = gammaPlus grid mPlus ∪ gammaMinus grid mPlus := by
  ext x; simp only [Finset.mem_union, mem_gammaPlus, mem_gammaMinus, mem_mMinus]
  refine ⟨fun hx ↦ if hxm : x ∈ mPlus then Or.inl ⟨hxm, hx⟩
    else Or.inr ⟨⟨gamma_subset_m0 hnPlus hx, hxm⟩, hx⟩, by rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx⟩
/-- Under `N⁺ ⊆ M⁰`, `|γ| = |γ⁺| + |γ⁻|`. -/
theorem card_gamma_eq {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) :
    (gamma grid mPlus).card = (gammaPlus grid mPlus).card + (gammaMinus grid mPlus).card := by
  rw [gamma_eq_gammaPlus_union_gammaMinus hnPlus,
    Finset.card_union_of_disjoint (gammaPlus_disjoint_gammaMinus grid mPlus)]
/-- Under `N⁺ ⊆ M⁰`, `N⁺ \ M⁺ = γ⁻`. -/
theorem nPlus_sdiff_mPlus_eq_gammaMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) : nPlus grid mPlus \ mPlus = gammaMinus grid mPlus := by
  ext x; simp only [Finset.mem_sdiff, mem_gammaMinus, mem_gamma, mem_mMinus]
  refine ⟨fun ⟨hxnp, hxm⟩ ↦ ⟨⟨hnPlus hxnp, hxm⟩, hxnp, mem_nMinus.mpr
    ⟨x, mem_mMinus.mpr ⟨hnPlus hxnp, hxm⟩, grid.mem_stencil_self (hnPlus hxnp)⟩⟩,
    fun ⟨⟨_, hxm⟩, hxnp, _⟩ ↦ ⟨hxnp, hxm⟩⟩
/-- Under `M⁺ ⊆ M⁰` and `N⁺ ⊆ M⁰`, `N⁺ = M⁺ ∪ γ⁻`. -/
theorem nPlus_eq_mPlus_union_gammaMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0) :
    nPlus grid mPlus = mPlus ∪ gammaMinus grid mPlus := by
  rw [← nPlus_sdiff_mPlus_eq_gammaMinus hnPlus,
    Finset.union_sdiff_of_subset (mPlus_subset_nPlus hmPlus)]
/-- Under `M⁺ ⊆ M⁰` and `N⁺ ⊆ M⁰`, `|N⁺| = |M⁺| + |γ⁻|`. -/
theorem card_nPlus_eq_card_mPlus_add_card_gammaMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0) :
    (nPlus grid mPlus).card = mPlus.card + (gammaMinus grid mPlus).card := by
  rw [nPlus_eq_mPlus_union_gammaMinus hmPlus hnPlus, Finset.card_union_of_disjoint
    ((disjoint_mPlus_mMinus grid mPlus).mono_right (gammaMinus_subset_mMinus grid mPlus))]
/-- Under `M⁺ ⊆ M⁰` and `N⁺ ⊆ M⁰`, `|N⁺| - |M⁺| = |γ⁻|`. -/
theorem card_nPlus_sub_card_mPlus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0) :
    (nPlus grid mPlus).card - mPlus.card = (gammaMinus grid mPlus).card := by
  rw [card_nPlus_eq_card_mPlus_add_card_gammaMinus hmPlus hnPlus, Nat.add_sub_cancel_left]
/-- Under `M⁺ ⊆ M⁰`, `N⁻ ∩ M⁺ = γ⁺`. -/
theorem nMinus_inter_mPlus_eq_gammaPlus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) : nMinus grid mPlus ∩ mPlus = gammaPlus grid mPlus := by
  ext x; simp only [Finset.mem_inter, mem_gammaPlus, mem_gamma]
  exact ⟨fun ⟨hxnm, hxm⟩ ↦ ⟨hxm, mPlus_subset_nPlus hmPlus hxm, hxnm⟩,
    fun ⟨hxm, _, hxnm⟩ ↦ ⟨hxnm, hxm⟩⟩
/-- Stencils of strictly interior points `x ∈ M⁺ \ γ⁺` stay inside `M⁺`. -/
theorem stencil_subset_mPlus_of_mem_mPlus_sdiff_gammaPlus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0)
    {x : G} (hx : x ∈ mPlus \ gammaPlus grid mPlus) : grid.stencil x ⊆ mPlus := by
  rcases Finset.mem_sdiff.mp hx with ⟨hxm, hxng⟩; intro y hy; by_contra hym
  have hym0 := hnPlus (mem_nPlus.mpr ⟨x, hxm, hy⟩)
  exact hxng (mem_gammaPlus.mpr ⟨hxm, mem_gamma.mpr ⟨mPlus_subset_nPlus hmPlus hxm,
    mem_nMinus.mpr ⟨y, mem_mMinus.mpr ⟨hym0, hym⟩,
      (grid.mem_stencil_comm (hmPlus hxm) hym0).mp hy⟩⟩⟩)
/-- Stencils of strictly exterior points `y ∈ M⁻ \ γ⁻` are disjoint from `M⁺`. -/
theorem disjoint_stencil_mPlus_of_mem_mMinus_sdiff_gammaMinus {grid : StencilGrid G}
    {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0)
    {y : G} (hy : y ∈ mMinus grid mPlus \ gammaMinus grid mPlus) :
    Disjoint (grid.stencil y) mPlus := by
  rcases Finset.mem_sdiff.mp hy with ⟨hymm, hyng⟩
  rw [Finset.disjoint_left]; intro x hyx hxm
  exact hyng (mem_gammaMinus.mpr ⟨hymm, mem_gamma.mpr ⟨mem_nPlus.mpr ⟨x, hxm,
    (grid.mem_stencil_comm (mMinus_subset_m0 grid mPlus hymm) (hmPlus hxm)).mp hyx⟩,
    mMinus_subset_nMinus grid mPlus hymm⟩⟩)
theorem stencil_inter_mPlus_eq_empty_of_mem_mMinus_sdiff_gammaMinus {grid : StencilGrid G}
    {mPlus : Finset G} (hmPlus : mPlus ⊆ grid.m0)
    {y : G} (hy : y ∈ mMinus grid mPlus \ gammaMinus grid mPlus) : grid.stencil y ∩ mPlus = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp
    (disjoint_stencil_mPlus_of_mem_mMinus_sdiff_gammaMinus hmPlus hy)

end PointSets

/-! ### Concrete 1D and 2D Centered Stencils and Grids -/

section Concrete1D
/-- Centered 1D finite-difference stencil `N_j^n = [j - n, j + n] ∩ ℤ`. -/
def stencil1D (n : ℕ) (j : ℤ) : Finset ℤ := Finset.Icc (j - n) (j + n)
theorem stencil1D_def (n : ℕ) (j : ℤ) : stencil1D n j = Finset.Icc (j - n) (j + n) := rfl
@[simp, grind =]
theorem mem_stencil1D {n : ℕ} {j k : ℤ} :
    k ∈ stencil1D n j ↔ j - n ≤ k ∧ k ≤ j + n := Finset.mem_Icc
theorem mem_stencil1D_self (n : ℕ) (j : ℤ) : j ∈ stencil1D n j := by
  simp only [mem_stencil1D]; omega
theorem mem_stencil1D_comm {n : ℕ} {j k : ℤ} : k ∈ stencil1D n j ↔ j ∈ stencil1D n k := by
  simp only [mem_stencil1D]; omega
theorem stencil1D_mono {m n : ℕ} (h : m ≤ n) (j : ℤ) : stencil1D m j ⊆ stencil1D n j := by
  intro k hk; simp only [mem_stencil1D] at hk ⊢; omega
/-- Cardinality of the centered 1D stencil `stencil1D n j` is `2 * n + 1`. -/
theorem card_stencil1D (n : ℕ) (j : ℤ) : (stencil1D n j).card = 2 * n + 1 := by
  rw [stencil1D_def, Int.card_Icc]; omega
private lemma biUnion_Icc_stencil1D {a b : ℤ} (hab : a ≤ b) (n : ℕ) :
    (Finset.Icc a b).biUnion (stencil1D n) = Finset.Icc (a - n) (b + n) := by
  ext k; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_stencil1D]
  refine ⟨fun ⟨j, ⟨_, _⟩, _, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ?_⟩
  by_cases hka : k ≤ a
  · exact ⟨a, ⟨le_rfl, hab⟩, by omega, by omega⟩
  · exact if hkb : k ≤ b then ⟨k, ⟨by omega, hkb⟩, by omega, by omega⟩
      else ⟨b, ⟨hab, le_rfl⟩, by omega, by omega⟩
/-- Uniform 1D auxiliary grid on `{1, ..., N}` with centered stencil radius `n`. -/
def uniform1DGrid (N n : ℕ) : StencilGrid ℤ where
  m0 := Finset.Icc 1 (N : ℤ)
  stencil := stencil1D n
  self_mem := fun j _ ↦ mem_stencil1D_self n j
  symm := fun _ _ _ _ h ↦ mem_stencil1D_comm.mp h
@[simp, grind =]
theorem uniform1DGrid_m0 (N n : ℕ) : (uniform1DGrid N n).m0 = Finset.Icc 1 (N : ℤ) := rfl
@[simp, grind =]
theorem uniform1DGrid_stencil (N n : ℕ) : (uniform1DGrid N n).stencil = stencil1D n := rfl
/-- Cardinality of `M⁰` for `uniform1DGrid N n`. -/
theorem card_m0_uniform1DGrid (N n : ℕ) : (uniform1DGrid N n).m0.card = N := by
  rw [uniform1DGrid_m0, Int.card_Icc]; omega
/-- For `1 ≤ N`, `N⁰` of `uniform1DGrid N n` is `Finset.Icc (1 - n) (N + n)`. -/
theorem nZero_uniform1DGrid {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    nZero (uniform1DGrid N n) = Finset.Icc (1 - (n : ℤ)) ((N : ℤ) + n) := by
  rw [nZero_def, uniform1DGrid_m0, uniform1DGrid_stencil]; exact biUnion_Icc_stencil1D (by omega) n
/-- Cardinality of `N⁰` for `uniform1DGrid N n` when `1 ≤ N`. -/
theorem card_nZero_uniform1DGrid {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (nZero (uniform1DGrid N n)).card = N + 2 * n := by
  rw [nZero_uniform1DGrid hN n, Int.card_Icc]; omega
/-- Physical coordinate `x_j = x₀ + j * h` on a uniform 1D mesh with spacing `h`. -/
def gridPoint1D (x₀ h : ℝ) (j : ℤ) : ℝ := x₀ + (j : ℝ) * h
theorem gridPoint1D_def (x₀ h : ℝ) (j : ℤ) : gridPoint1D x₀ h j = x₀ + (j : ℝ) * h := rfl
@[simp, grind =]
theorem gridPoint1D_le_iff {x₀ h : ℝ} (hh : 0 < h) {j k : ℤ} :
    gridPoint1D x₀ h j ≤ gridPoint1D x₀ h k ↔ j ≤ k := by
  simp [gridPoint1D, add_le_add_iff_left, mul_le_mul_iff_left₀ hh]
@[simp, grind =]
theorem gridPoint1D_lt_iff {x₀ h : ℝ} (hh : 0 < h) {j k : ℤ} :
    gridPoint1D x₀ h j < gridPoint1D x₀ h k ↔ j < k := by
  simp [gridPoint1D, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hh]

/-- Characterization of `M⁺` on `[a, b]` with `x_k < a ≤ x_{k+1}` and `x_{N-k} ≤ b < x_{N-k+1}`. -/
theorem mPlusOfSet_uniform1DGrid_Icc {N n : ℕ} {k : ℤ} (hk : 1 ≤ k) {x₀ h a b : ℝ} (hh : 0 < h)
    (hxa : gridPoint1D x₀ h k < a) (hax : a ≤ gridPoint1D x₀ h (k + 1))
    (hxb : gridPoint1D x₀ h ((N : ℤ) - k) ≤ b) (hbx : b < gridPoint1D x₀ h ((N : ℤ) - k + 1)) :
    mPlusOfSet (uniform1DGrid N n) (gridPoint1D x₀ h ⁻¹' Set.Icc a b) =
      Finset.Icc (k + 1) ((N : ℤ) - k) := by
  ext j; simp only [mem_mPlusOfSet, uniform1DGrid_m0, Finset.mem_Icc, Set.mem_preimage, Set.mem_Icc]
  refine ⟨fun ⟨⟨_, _⟩, haj, hjb⟩ ↦ ⟨Classical.byContradiction fun _ ↦
      (lt_of_le_of_lt (le_trans haj ((gridPoint1D_le_iff hh).mpr (by omega))) hxa).false,
    Classical.byContradiction fun _ ↦
      (lt_of_le_of_lt (le_trans ((gridPoint1D_le_iff hh).mpr (by omega)) hjb) hbx).false⟩,
    fun ⟨hj₁, hj₂⟩ ↦ ⟨⟨by omega, by omega⟩, le_trans hax ((gridPoint1D_le_iff hh).mpr hj₁),
      le_trans ((gridPoint1D_le_iff hh).mpr hj₂) hxb⟩⟩

/-- Characterization of `M⁺` on `(a, b)` with `x_k ≤ a < x_{k+1}` and `x_{N-k} < b ≤ x_{N-k+1}`. -/
theorem mPlusOfSet_uniform1DGrid_Ioo {N n : ℕ} {k : ℤ} (hk : 1 ≤ k) {x₀ h a b : ℝ} (hh : 0 < h)
    (hxa : gridPoint1D x₀ h k ≤ a) (hax : a < gridPoint1D x₀ h (k + 1))
    (hxb : gridPoint1D x₀ h ((N : ℤ) - k) < b) (hbx : b ≤ gridPoint1D x₀ h ((N : ℤ) - k + 1)) :
    mPlusOfSet (uniform1DGrid N n) (gridPoint1D x₀ h ⁻¹' Set.Ioo a b) =
      Finset.Icc (k + 1) ((N : ℤ) - k) := by
  ext j; simp only [mem_mPlusOfSet, uniform1DGrid_m0, Finset.mem_Icc, Set.mem_preimage, Set.mem_Ioo]
  refine ⟨fun ⟨⟨_, _⟩, haj, hjb⟩ ↦ ⟨Classical.byContradiction fun _ ↦
      (lt_of_lt_of_le haj (le_trans ((gridPoint1D_le_iff hh).mpr (by omega)) hxa)).false,
    Classical.byContradiction fun _ ↦
      (lt_of_le_of_lt (le_trans hbx ((gridPoint1D_le_iff hh).mpr (by omega))) hjb).false⟩,
    fun ⟨hj₁, hj₂⟩ ↦ ⟨⟨by omega, by omega⟩, lt_of_lt_of_le hax ((gridPoint1D_le_iff hh).mpr hj₁),
      lt_of_le_of_lt ((gridPoint1D_le_iff hh).mpr hj₂) hxb⟩⟩

private lemma disjoint_Icc_of_lt {a b c d : ℤ} (h : b < c) :
    Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
  rw [Finset.disjoint_left]; intro x h₁ h₂; simp only [Finset.mem_Icc] at h₁ h₂; omega
private lemma mMinus_uniform1DGrid_strip {N n : ℕ} {k : ℤ} (hkN : 2 * k + 1 ≤ (N : ℤ)) :
    mMinus (uniform1DGrid N n) (Finset.Icc (k + 1) ((N : ℤ) - k)) =
      Finset.Icc 1 k ∪ Finset.Icc ((N : ℤ) - k + 1) (N : ℤ) := by
  ext j; simp only [mem_mMinus, uniform1DGrid_m0, Finset.mem_union, Finset.mem_Icc]; omega
private lemma nMinus_uniform1DGrid_strip {N n : ℕ} {k : ℤ} (hk : 1 ≤ k)
    (hkN : 2 * k + 1 ≤ (N : ℤ)) :
    nMinus (uniform1DGrid N n) (Finset.Icc (k + 1) ((N : ℤ) - k)) =
      Finset.Icc (1 - (n : ℤ)) (k + n) ∪ Finset.Icc ((N : ℤ) - k + 1 - n) ((N : ℤ) + n) := by
  rw [nMinus_def, mMinus_uniform1DGrid_strip hkN, Finset.union_biUnion, uniform1DGrid_stencil,
    biUnion_Icc_stencil1D hk n, biUnion_Icc_stencil1D (by omega) n]
theorem nPlus_uniform1DGrid_strip {N n : ℕ} (hN : 2 * n + 1 ≤ N) :
    nPlus (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n)) =
      (uniform1DGrid N n).m0 := by
  rw [nPlus_def, uniform1DGrid_stencil, biUnion_Icc_stencil1D (by omega) n, uniform1DGrid_m0]
  congr 1 <;> omega
theorem gamma_uniform1DGrid_strip {N n : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N) :
    gamma (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n)) =
      Finset.Icc 1 (2 * (n : ℤ)) ∪ Finset.Icc ((N : ℤ) - 2 * n + 1) (N : ℤ) := by
  rw [gamma_def, nPlus_uniform1DGrid_strip (by omega),
    nMinus_uniform1DGrid_strip (k := n) (by omega) (by omega)]
  ext j; simp only [Finset.mem_inter, uniform1DGrid_m0, Finset.mem_union, Finset.mem_Icc]; omega
theorem gammaPlus_uniform1DGrid_strip {N n : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N) :
    gammaPlus (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n)) =
      Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) ∪ Finset.Icc ((N : ℤ) - 2 * n + 1) ((N : ℤ) - n) := by
  rw [gammaPlus_def, gamma_uniform1DGrid_strip hn hN]; ext j
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]; omega
theorem gammaMinus_uniform1DGrid_strip {N n : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N) :
    gammaMinus (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n)) =
      Finset.Icc 1 (n : ℤ) ∪ Finset.Icc ((N : ℤ) - n + 1) (N : ℤ) := by
  rw [gammaMinus_def, mMinus_uniform1DGrid_strip (k := n) (by omega),
    gamma_uniform1DGrid_strip hn hN]
  ext j; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]; omega
theorem card_gamma_uniform1DGrid_strip {N n : ℕ} (hn : 1 ≤ n) (hN : 4 * n ≤ N) :
    (gamma (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n))).card = 4 * n ∧
      (gammaPlus (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n))).card = 2 * n ∧
      (gammaMinus (uniform1DGrid N n) (Finset.Icc ((n : ℤ) + 1) ((N : ℤ) - n))).card = 2 * n := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [gamma_uniform1DGrid_strip hn hN,
    gammaPlus_uniform1DGrid_strip hn hN, gammaMinus_uniform1DGrid_strip hn hN] <;>
    rw [Finset.card_union_of_disjoint (disjoint_Icc_of_lt (by omega)), Int.card_Icc,
      Int.card_Icc] <;> omega

/-- In 1D O2 (`n = 1`) with `N ≥ 4` and `M⁺ = [2, N - 1]`: `|γ| = 4`, `|γ⁺| = 2`, `|γ⁻| = 2`. -/
theorem card_gamma_uniform1DGrid_O2 {N : ℕ} (hN : 4 ≤ N) :
    (gamma (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1))).card = 4 ∧
      (gammaPlus (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1))).card = 2 ∧
      (gammaMinus (uniform1DGrid N 1) (Finset.Icc 2 ((N : ℤ) - 1))).card = 2 := by
  simpa using card_gamma_uniform1DGrid_strip (N := N) (n := 1) le_rfl hN
/-- Real-interval O2 (`n = 1`) boundary-layer cardinality theorem on closed intervals `[a, b]`. -/
theorem card_gamma_uniform1DGrid_O2_Icc {N : ℕ} (hN : 4 ≤ N) {x₀ h a b : ℝ} (hh : 0 < h)
    (hx₁ : gridPoint1D x₀ h 1 < a) (hax₂ : a ≤ gridPoint1D x₀ h 2)
    (hxN₁ : gridPoint1D x₀ h ((N : ℤ) - 1) ≤ b) (hbxN : b < gridPoint1D x₀ h (N : ℤ)) :
    let mPlus := mPlusOfSet (uniform1DGrid N 1) (gridPoint1D x₀ h ⁻¹' Set.Icc a b)
    (gamma (uniform1DGrid N 1) mPlus).card = 4 ∧
      (gammaPlus (uniform1DGrid N 1) mPlus).card = 2 ∧
      (gammaMinus (uniform1DGrid N 1) mPlus).card = 2 := by
  dsimp only
  rw [mPlusOfSet_uniform1DGrid_Icc (k := 1) le_rfl hh hx₁ hax₂ hxN₁ (by simpa using hbxN)]
  exact card_gamma_uniform1DGrid_O2 hN
/-- Real-interval O2 (`n = 1`) boundary-layer cardinality theorem on open intervals `(a, b)`. -/
theorem card_gamma_uniform1DGrid_O2_Ioo {N : ℕ} (hN : 4 ≤ N) {x₀ h a b : ℝ} (hh : 0 < h)
    (hx₁ : gridPoint1D x₀ h 1 ≤ a) (hax₂ : a < gridPoint1D x₀ h 2)
    (hxN₁ : gridPoint1D x₀ h ((N : ℤ) - 1) < b) (hbxN : b ≤ gridPoint1D x₀ h (N : ℤ)) :
    let mPlus := mPlusOfSet (uniform1DGrid N 1) (gridPoint1D x₀ h ⁻¹' Set.Ioo a b)
    (gamma (uniform1DGrid N 1) mPlus).card = 4 ∧
      (gammaPlus (uniform1DGrid N 1) mPlus).card = 2 ∧
      (gammaMinus (uniform1DGrid N 1) mPlus).card = 2 := by
  dsimp only
  rw [mPlusOfSet_uniform1DGrid_Ioo (k := 1) le_rfl hh hx₁ hax₂ hxN₁ (by simpa using hbxN)]
  exact card_gamma_uniform1DGrid_O2 hN
/-- In 1D O4 (`n = 2`) with `N ≥ 8` and `M⁺ = [3, N - 2]`: `|γ| = 8`, `|γ⁺| = 4`, `|γ⁻| = 4`. -/
theorem card_gamma_uniform1DGrid_O4 {N : ℕ} (hN : 8 ≤ N) :
    (gamma (uniform1DGrid N 2) (Finset.Icc 3 ((N : ℤ) - 2))).card = 8 ∧
      (gammaPlus (uniform1DGrid N 2) (Finset.Icc 3 ((N : ℤ) - 2))).card = 4 ∧
      (gammaMinus (uniform1DGrid N 2) (Finset.Icc 3 ((N : ℤ) - 2))).card = 4 := by
  simpa using card_gamma_uniform1DGrid_strip (N := N) (n := 2) (by omega) hN
/-- Real-interval O4 (`n = 2`) boundary-layer cardinality theorem on closed intervals `[a, b]`. -/
theorem card_gamma_uniform1DGrid_O4_Icc {N : ℕ} (hN : 8 ≤ N) {x₀ h a b : ℝ} (hh : 0 < h)
    (hx₂ : gridPoint1D x₀ h 2 < a) (hax₃ : a ≤ gridPoint1D x₀ h 3)
    (hxN₂ : gridPoint1D x₀ h ((N : ℤ) - 2) ≤ b) (hbxN₁ : b < gridPoint1D x₀ h ((N : ℤ) - 1)) :
    let mPlus := mPlusOfSet (uniform1DGrid N 2) (gridPoint1D x₀ h ⁻¹' Set.Icc a b)
    (gamma (uniform1DGrid N 2) mPlus).card = 8 ∧
      (gammaPlus (uniform1DGrid N 2) mPlus).card = 4 ∧
      (gammaMinus (uniform1DGrid N 2) mPlus).card = 4 := by
  dsimp only; rw [show mPlusOfSet (uniform1DGrid N 2) (gridPoint1D x₀ h ⁻¹' Set.Icc a b) =
      Finset.Icc 3 ((N : ℤ) - 2) by
    simpa using mPlusOfSet_uniform1DGrid_Icc (N := N) (n := 2) (k := 2) (by omega) hh hx₂
      (by simpa using hax₃) hxN₂ (by convert hbxN₁ using 2; omega)]
  exact card_gamma_uniform1DGrid_O4 hN
/-- Real-interval O4 (`n = 2`) boundary-layer cardinality theorem on open intervals `(a, b)`. -/
theorem card_gamma_uniform1DGrid_O4_Ioo {N : ℕ} (hN : 8 ≤ N) {x₀ h a b : ℝ} (hh : 0 < h)
    (hx₂ : gridPoint1D x₀ h 2 ≤ a) (hax₃ : a < gridPoint1D x₀ h 3)
    (hxN₂ : gridPoint1D x₀ h ((N : ℤ) - 2) < b) (hbxN₁ : b ≤ gridPoint1D x₀ h ((N : ℤ) - 1)) :
    let mPlus := mPlusOfSet (uniform1DGrid N 2) (gridPoint1D x₀ h ⁻¹' Set.Ioo a b)
    (gamma (uniform1DGrid N 2) mPlus).card = 8 ∧
      (gammaPlus (uniform1DGrid N 2) mPlus).card = 4 ∧
      (gammaMinus (uniform1DGrid N 2) mPlus).card = 4 := by
  dsimp only; rw [show mPlusOfSet (uniform1DGrid N 2) (gridPoint1D x₀ h ⁻¹' Set.Ioo a b) =
      Finset.Icc 3 ((N : ℤ) - 2) by
    simpa using mPlusOfSet_uniform1DGrid_Ioo (N := N) (n := 2) (k := 2) (by omega) hh hx₂
      (by simpa using hax₃) hxN₂ (by convert hbxN₁ using 2; omega)]
  exact card_gamma_uniform1DGrid_O4 hN
end Concrete1D

section Concrete2D
/-- Centered 2D tensor-product stencil `N_{j,k}^n = [j - n, j + n] × [k - n, k + n]` on `ℤ × ℤ`. -/
def stencil2D (n : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) := stencil1D n p.1 ×ˢ stencil1D n p.2
theorem stencil2D_def (n : ℕ) (p : ℤ × ℤ) :
    stencil2D n p = stencil1D n p.1 ×ˢ stencil1D n p.2 := rfl
@[simp, grind =]
theorem mem_stencil2D {n : ℕ} {p q : ℤ × ℤ} :
    q ∈ stencil2D n p ↔ p.1 - n ≤ q.1 ∧ q.1 ≤ p.1 + n ∧ p.2 - n ≤ q.2 ∧ q.2 ≤ p.2 + n := by
  simp only [stencil2D_def, Finset.mem_product, mem_stencil1D, and_assoc]
theorem mem_stencil2D_self (n : ℕ) (p : ℤ × ℤ) : p ∈ stencil2D n p := by
  simp only [stencil2D_def, Finset.mem_product]
  exact ⟨mem_stencil1D_self n p.1, mem_stencil1D_self n p.2⟩
theorem mem_stencil2D_comm {n : ℕ} {p q : ℤ × ℤ} : q ∈ stencil2D n p ↔ p ∈ stencil2D n q := by
  simp only [stencil2D_def, Finset.mem_product, mem_stencil1D_comm]
theorem stencil2D_mono {m n : ℕ} (h : m ≤ n) (p : ℤ × ℤ) : stencil2D m p ⊆ stencil2D n p :=
  Finset.product_subset_product (stencil1D_mono h p.1) (stencil1D_mono h p.2)
/-- Cardinality of `stencil2D n p` is `(2 * n + 1) * (2 * n + 1)`. -/
theorem card_stencil2D (n : ℕ) (p : ℤ × ℤ) : (stencil2D n p).card = (2 * n + 1) * (2 * n + 1) := by
  rw [stencil2D_def, Finset.card_product, card_stencil1D, card_stencil1D]
private lemma card_prod_Icc_eq {a₁ b₁ a₂ b₂ : ℤ} {m₁ m₂ : ℕ}
    (h₁ : b₁ + 1 - a₁ = m₁) (h₂ : b₂ + 1 - a₂ = m₂) :
    (Finset.Icc a₁ b₁ ×ˢ Finset.Icc a₂ b₂).card = m₁ * m₂ := by
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, h₁, h₂]; simp
/-- Uniform 2D Cartesian auxiliary grid on `{1, ..., Nx} × {1, ..., Ny}` with stencil radius `n`. -/
def uniform2DGrid (Nx Ny n : ℕ) : StencilGrid (ℤ × ℤ) where
  m0 := Finset.Icc 1 (Nx : ℤ) ×ˢ Finset.Icc 1 (Ny : ℤ)
  stencil := stencil2D n
  self_mem := fun p _ ↦ mem_stencil2D_self n p
  symm := fun _ _ _ _ h ↦ mem_stencil2D_comm.mp h
@[simp, grind =]
theorem uniform2DGrid_m0 (Nx Ny n : ℕ) :
    (uniform2DGrid Nx Ny n).m0 = Finset.Icc 1 (Nx : ℤ) ×ˢ Finset.Icc 1 (Ny : ℤ) := rfl
@[simp, grind =]
theorem uniform2DGrid_stencil (Nx Ny n : ℕ) : (uniform2DGrid Nx Ny n).stencil = stencil2D n := rfl
/-- Cardinality of `M⁰` for `uniform2DGrid Nx Ny n` is `Nx * Ny`. -/
theorem card_m0_uniform2DGrid (Nx Ny n : ℕ) : (uniform2DGrid Nx Ny n).m0.card = Nx * Ny :=
  card_prod_Icc_eq (by omega) (by omega)
/-- For `1 ≤ Nx` and `1 ≤ Ny`, `N⁰` of `uniform2DGrid Nx Ny n` is
`[1 - n, Nx + n] × [1 - n, Ny + n]`. -/
theorem nZero_uniform2DGrid {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (n : ℕ) :
    nZero (uniform2DGrid Nx Ny n) =
      Finset.Icc (1 - (n : ℤ)) ((Nx : ℤ) + n) ×ˢ Finset.Icc (1 - (n : ℤ)) ((Ny : ℤ) + n) := by
  ext q; simp only [mem_nZero, uniform2DGrid_m0, uniform2DGrid_stencil, Finset.mem_product,
    Finset.mem_Icc, mem_stencil2D]
  refine ⟨fun ⟨p, ⟨_, _⟩, _⟩ ↦ by omega, fun ⟨hq₁, hq₂⟩ ↦ ?_⟩
  have hx : q.1 ∈ (Finset.Icc 1 (Nx : ℤ)).biUnion (stencil1D n) := by
    rw [biUnion_Icc_stencil1D (by omega) n, Finset.mem_Icc]; exact hq₁
  have hy : q.2 ∈ (Finset.Icc 1 (Ny : ℤ)).biUnion (stencil1D n) := by
    rw [biUnion_Icc_stencil1D (by omega) n, Finset.mem_Icc]; exact hq₂
  rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hqj⟩
  rcases Finset.mem_biUnion.mp hy with ⟨k, hk, hqk⟩
  rw [Finset.mem_Icc] at hj hk; rw [mem_stencil1D] at hqj hqk
  exact ⟨(j, k), ⟨hj, hk⟩, hqj.1, hqj.2, hqk.1, hqk.2⟩
/-- Cardinality of `N⁰` for `uniform2DGrid Nx Ny n` when `1 ≤ Nx` and `1 ≤ Ny`. -/
theorem card_nZero_uniform2DGrid {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (n : ℕ) :
    (nZero (uniform2DGrid Nx Ny n)).card = (Nx + 2 * n) * (Ny + 2 * n) := by
  rw [nZero_uniform2DGrid hNx hNy n]; exact card_prod_Icc_eq (by omega) (by omega)
end Concrete2D

/-! ### 2D Cut Cells, Augmented Sets `η, ω, ζ`, and O4 Boundary Layers -/

section CutCellsAndLayers

/-- The four vertices `V(C)` of the unit grid cell `[c.1, c.1 + 1] × [c.2, c.2 + 1]`. -/
def cellVertices (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc c.1 (c.1 + 1) ×ˢ Finset.Icc c.2 (c.2 + 1)
theorem cellVertices_def (c : ℤ × ℤ) :
    cellVertices c = Finset.Icc c.1 (c.1 + 1) ×ˢ Finset.Icc c.2 (c.2 + 1) := rfl
@[simp, grind =]
theorem mem_cellVertices {c p : ℤ × ℤ} :
    p ∈ cellVertices c ↔ c.1 ≤ p.1 ∧ p.1 ≤ c.1 + 1 ∧ c.2 ≤ p.2 ∧ p.2 ≤ c.2 + 1 := by
  simp only [cellVertices_def, Finset.mem_product, Finset.mem_Icc, and_assoc]
theorem card_cellVertices (c : ℤ × ℤ) : (cellVertices c).card = 4 :=
  card_prod_Icc_eq (m₁ := 2) (m₂ := 2) (by omega) (by omega)
/-- The `4 × 4` bicubic vertex block `[c.1 - 1, c.1 + 2] × [c.2 - 1, c.2 + 2]`. -/
def cellBlockO4 (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (c.1 - 1) (c.1 + 2) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 2)
theorem cellBlockO4_def (c : ℤ × ℤ) :
    cellBlockO4 c = Finset.Icc (c.1 - 1) (c.1 + 2) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 2) := rfl
@[simp, grind =]
theorem mem_cellBlockO4 {c p : ℤ × ℤ} :
    p ∈ cellBlockO4 c ↔ c.1 - 1 ≤ p.1 ∧ p.1 ≤ c.1 + 2 ∧ c.2 - 1 ≤ p.2 ∧ p.2 ≤ c.2 + 2 := by
  simp only [cellBlockO4_def, Finset.mem_product, Finset.mem_Icc, and_assoc]
theorem card_cellBlockO4 (c : ℤ × ℤ) : (cellBlockO4 c).card = 16 :=
  card_prod_Icc_eq (m₁ := 4) (m₂ := 4) (by omega) (by omega)
theorem cellVertices_subset_cellBlockO4 (c : ℤ × ℤ) : cellVertices c ⊆ cellBlockO4 c :=
  fun _ hp ↦ by simp only [mem_cellVertices, mem_cellBlockO4] at hp ⊢; omega
private lemma shift_block_coord {a z : ℤ} (h₁ : a - 1 ≤ z) (h₂ : z ≤ a + 2) :
    ∃ d : ℤ, (-1 ≤ d ∧ d ≤ 1) ∧ ∃ v : ℤ, (a ≤ v ∧ v ≤ a + 1) ∧ v + d = z :=
  if h : z ≤ a then ⟨z - a, ⟨by omega, by omega⟩, a, ⟨le_rfl, by omega⟩, by omega⟩
  else if h' : z ≤ a + 1 then ⟨0, ⟨by omega, by omega⟩, z, ⟨by omega, h'⟩, by omega⟩
  else ⟨1, ⟨by omega, by omega⟩, z - 1, ⟨by omega, by omega⟩, by omega⟩
/-- Equivalence between `cellBlockO4 c` and `{-1, 0, 1}²` translates of `cellVertices c`. -/
theorem cellBlockO4_eq_biUnion_cellVertices (c : ℤ × ℤ) :
    cellBlockO4 c = (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).biUnion
      (fun d ↦ (cellVertices c).image (fun v ↦ (v.1 + d.1, v.2 + d.2))) := by
  ext p; simp only [mem_cellBlockO4, Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_image, mem_cellVertices]
  refine ⟨fun ⟨hx₁, hx₂, hy₁, hy₂⟩ ↦ ?_, fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _, h⟩ ↦ by subst h; omega⟩
  rcases shift_block_coord hx₁ hx₂ with ⟨dx, hdx, vx, hvx, hvdx⟩
  rcases shift_block_coord hy₁ hy₂ with ⟨dy, hdy, vy, hvy, hvdy⟩
  exact ⟨(dx, dy), ⟨hdx, hdy⟩, (vx, vy), ⟨hvx.1, hvx.2, hvy.1, hvy.2⟩, Prod.ext hvdx hvdy⟩
variable {G : Type*} [DecidableEq G]
/-- Complementary exterior cut-cell point set `η = (M⁻ ∩ S) \ γ⁻`. -/
def etaPoints (grid : StencilGrid G) (mPlus S : Finset G) : Finset G :=
  (mMinus grid mPlus ∩ S) \ gammaMinus grid mPlus
theorem etaPoints_def (grid : StencilGrid G) (mPlus S : Finset G) :
    etaPoints grid mPlus S = (mMinus grid mPlus ∩ S) \ gammaMinus grid mPlus := rfl
@[simp, grind =]
theorem mem_etaPoints {grid : StencilGrid G} {mPlus S : Finset G} {x : G} :
    x ∈ etaPoints grid mPlus S ↔ x ∈ mMinus grid mPlus ∧ x ∈ S ∧ x ∉ gammaMinus grid mPlus := by
  simp only [etaPoints_def, Finset.mem_sdiff, Finset.mem_inter, and_assoc]
/-- Fourth-order expression `(S \ γ) ∩ M⁻` agrees with `etaPoints grid mPlus S`. -/
theorem etaPoints_eq_sdiff_gamma_inter_mMinus (grid : StencilGrid G) (mPlus S : Finset G) :
    etaPoints grid mPlus S = (S \ gamma grid mPlus) ∩ mMinus grid mPlus := by
  ext x; simp only [mem_etaPoints, Finset.mem_inter, Finset.mem_sdiff, mem_gammaMinus]; tauto
/-- Complementary interior cut-cell point set `ω = (M⁺ ∩ S) \ γ⁺`. -/
def omegaPoints (grid : StencilGrid G) (mPlus S : Finset G) : Finset G :=
  (mPlus ∩ S) \ gammaPlus grid mPlus
theorem omegaPoints_def (grid : StencilGrid G) (mPlus S : Finset G) :
    omegaPoints grid mPlus S = (mPlus ∩ S) \ gammaPlus grid mPlus := rfl
@[simp, grind =]
theorem mem_omegaPoints {grid : StencilGrid G} {mPlus S : Finset G} {x : G} :
    x ∈ omegaPoints grid mPlus S ↔ x ∈ mPlus ∧ x ∈ S ∧ x ∉ gammaPlus grid mPlus := by
  simp only [omegaPoints_def, Finset.mem_sdiff, Finset.mem_inter, and_assoc]
/-- Fourth-order expression `(S \ γ) ∩ M⁺` agrees with `omegaPoints grid mPlus S`. -/
theorem omegaPoints_eq_sdiff_gamma_inter_mPlus (grid : StencilGrid G) (mPlus S : Finset G) :
    omegaPoints grid mPlus S = (S \ gamma grid mPlus) ∩ mPlus := by
  ext x; simp only [mem_omegaPoints, Finset.mem_inter, Finset.mem_sdiff, mem_gammaPlus]; tauto
/-- Augmented discrete boundary `ζ = γ ∪ η ∪ ω`. -/
def zetaPoints (grid : StencilGrid G) (mPlus S : Finset G) : Finset G :=
  gamma grid mPlus ∪ etaPoints grid mPlus S ∪ omegaPoints grid mPlus S
theorem zetaPoints_def (grid : StencilGrid G) (mPlus S : Finset G) :
    zetaPoints grid mPlus S =
      gamma grid mPlus ∪ etaPoints grid mPlus S ∪ omegaPoints grid mPlus S := rfl
@[simp, grind =]
theorem mem_zetaPoints {grid : StencilGrid G} {mPlus S : Finset G} {x : G} :
    x ∈ zetaPoints grid mPlus S ↔
      x ∈ gamma grid mPlus ∨ x ∈ etaPoints grid mPlus S ∨ x ∈ omegaPoints grid mPlus S := by
  simp only [zetaPoints_def, Finset.mem_union, or_assoc]
/-- Interior part `ζ⁺ = M⁺ ∩ ζ` of the augmented discrete boundary. -/
def zetaPlus (grid : StencilGrid G) (mPlus S : Finset G) : Finset G :=
  mPlus ∩ zetaPoints grid mPlus S
theorem zetaPlus_def (grid : StencilGrid G) (mPlus S : Finset G) :
    zetaPlus grid mPlus S = mPlus ∩ zetaPoints grid mPlus S := rfl
@[simp, grind =]
theorem mem_zetaPlus {grid : StencilGrid G} {mPlus S : Finset G} {x : G} :
    x ∈ zetaPlus grid mPlus S ↔ x ∈ mPlus ∧ x ∈ zetaPoints grid mPlus S := Finset.mem_inter
/-- Exterior part `ζ⁻ = M⁻ ∩ ζ` of the augmented discrete boundary. -/
def zetaMinus (grid : StencilGrid G) (mPlus S : Finset G) : Finset G :=
  mMinus grid mPlus ∩ zetaPoints grid mPlus S
theorem zetaMinus_def (grid : StencilGrid G) (mPlus S : Finset G) :
    zetaMinus grid mPlus S = mMinus grid mPlus ∩ zetaPoints grid mPlus S := rfl
@[simp, grind =]
theorem mem_zetaMinus {grid : StencilGrid G} {mPlus S : Finset G} {x : G} :
    x ∈ zetaMinus grid mPlus S ↔ x ∈ mMinus grid mPlus ∧ x ∈ zetaPoints grid mPlus S :=
  Finset.mem_inter
theorem etaPoints_subset_mMinus_sdiff_gammaMinus (grid : StencilGrid G) (mPlus S : Finset G) :
    etaPoints grid mPlus S ⊆ mMinus grid mPlus \ gammaMinus grid mPlus := fun _ hx ↦
  let ⟨hxm, _, hxg⟩ := mem_etaPoints.mp hx; Finset.mem_sdiff.mpr ⟨hxm, hxg⟩
theorem omegaPoints_subset_mPlus_sdiff_gammaPlus (grid : StencilGrid G) (mPlus S : Finset G) :
    omegaPoints grid mPlus S ⊆ mPlus \ gammaPlus grid mPlus := fun _ hx ↦
  let ⟨hxm, _, hxg⟩ := mem_omegaPoints.mp hx; Finset.mem_sdiff.mpr ⟨hxm, hxg⟩
theorem etaPoints_disjoint_nPlus (grid : StencilGrid G) (mPlus S : Finset G) :
    Disjoint (etaPoints grid mPlus S) (nPlus grid mPlus) :=
  Finset.disjoint_left.mpr fun _ hx hxnp ↦ let ⟨hxm, _, hxg⟩ := mem_etaPoints.mp hx
    hxg (mem_gammaMinus.mpr ⟨hxm, mem_gamma.mpr ⟨hxnp, mMinus_subset_nMinus grid mPlus hxm⟩⟩)
theorem omegaPoints_disjoint_nMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) :
    Disjoint (omegaPoints grid mPlus S) (nMinus grid mPlus) :=
  Finset.disjoint_left.mpr fun _ hx hxnm ↦ let ⟨hxm, _, hxg⟩ := mem_omegaPoints.mp hx
    hxg (mem_gammaPlus.mpr ⟨hxm, mem_gamma.mpr ⟨mPlus_subset_nPlus hmPlus hxm, hxnm⟩⟩)
theorem etaPoints_disjoint_gamma (grid : StencilGrid G) (mPlus S : Finset G) :
    Disjoint (etaPoints grid mPlus S) (gamma grid mPlus) :=
  (etaPoints_disjoint_nPlus grid mPlus S).mono_right (gamma_subset_nPlus grid mPlus)
theorem omegaPoints_disjoint_gamma (grid : StencilGrid G) (mPlus S : Finset G) :
    Disjoint (omegaPoints grid mPlus S) (gamma grid mPlus) :=
  Finset.disjoint_left.mpr fun _ hx hxg ↦
    (mem_omegaPoints.mp hx).2.2 (mem_gammaPlus.mpr ⟨(mem_omegaPoints.mp hx).1, hxg⟩)
theorem etaPoints_disjoint_omegaPoints (grid : StencilGrid G) (mPlus S : Finset G) :
    Disjoint (etaPoints grid mPlus S) (omegaPoints grid mPlus S) :=
  (disjoint_mPlus_mMinus grid mPlus).symm.mono
    ((etaPoints_subset_mMinus_sdiff_gammaMinus grid mPlus S).trans Finset.sdiff_subset)
    ((omegaPoints_subset_mPlus_sdiff_gammaPlus grid mPlus S).trans Finset.sdiff_subset)
theorem zetaPlus_eq (grid : StencilGrid G) (mPlus S : Finset G) :
    zetaPlus grid mPlus S = gammaPlus grid mPlus ∪ omegaPoints grid mPlus S := by
  ext x; simp only [mem_zetaPlus, mem_zetaPoints, Finset.mem_union, mem_gammaPlus,
    mem_etaPoints, mem_omegaPoints, mem_mMinus]; tauto
theorem zetaMinus_eq (grid : StencilGrid G) (mPlus S : Finset G) :
    zetaMinus grid mPlus S = gammaMinus grid mPlus ∪ etaPoints grid mPlus S := by
  ext x; simp only [mem_zetaMinus, mem_zetaPoints, Finset.mem_union, mem_gammaMinus,
    mem_etaPoints, mem_omegaPoints, mem_mMinus]; tauto
theorem zetaPlus_disjoint_zetaMinus (grid : StencilGrid G) (mPlus S : Finset G) :
    Disjoint (zetaPlus grid mPlus S) (zetaMinus grid mPlus S) :=
  (disjoint_mPlus_mMinus grid mPlus).mono Finset.inter_subset_left Finset.inter_subset_left
theorem zetaPoints_eq_zetaPlus_union_zetaMinus {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) (S : Finset G) :
    zetaPoints grid mPlus S = zetaPlus grid mPlus S ∪ zetaMinus grid mPlus S := by
  rw [zetaPlus_eq, zetaMinus_eq]; ext x
  simp only [mem_zetaPoints, Finset.mem_union, mem_gammaPlus, mem_gammaMinus, mem_omegaPoints,
    mem_etaPoints, mem_mMinus]
  refine ⟨?_, by rintro ((⟨_, hxg⟩ | hxo) | (⟨_, hxg⟩ | hxe)) <;> tauto⟩
  rintro (hxg | hxe | hxo)
  · exact if hxm : x ∈ mPlus then Or.inl (Or.inl ⟨hxm, hxg⟩)
      else Or.inr (Or.inl ⟨⟨gamma_subset_m0 hnPlus hxg, hxm⟩, hxg⟩)
  · exact Or.inr (Or.inr hxe)
  · exact Or.inl (Or.inr hxo)
theorem card_zetaPlus_eq (grid : StencilGrid G) (mPlus S : Finset G) :
    (zetaPlus grid mPlus S).card = (gammaPlus grid mPlus).card + (omegaPoints grid mPlus S).card :=
  by rw [zetaPlus_eq, Finset.card_union_of_disjoint
    ((omegaPoints_disjoint_gamma grid mPlus S).symm.mono_left (gammaPlus_subset_gamma grid mPlus))]
theorem card_zetaMinus_eq (grid : StencilGrid G) (mPlus S : Finset G) :
    (zetaMinus grid mPlus S).card = (gammaMinus grid mPlus).card + (etaPoints grid mPlus S).card :=
  by rw [zetaMinus_eq, Finset.card_union_of_disjoint
    ((etaPoints_disjoint_gamma grid mPlus S).symm.mono_left (gammaMinus_subset_gamma grid mPlus))]
/-- Under `N⁺ ⊆ M⁰`, `|ζ| = |η| + |γ⁺| + |ω| + |γ⁻|`. -/
theorem card_zeta_eq {grid : StencilGrid G} {mPlus : Finset G}
    (hnPlus : nPlus grid mPlus ⊆ grid.m0) (S : Finset G) :
    (zetaPoints grid mPlus S).card = (etaPoints grid mPlus S).card + (gammaPlus grid mPlus).card +
      (omegaPoints grid mPlus S).card + (gammaMinus grid mPlus).card := by
  rw [zetaPoints_eq_zetaPlus_union_zetaMinus hnPlus S,
    Finset.card_union_of_disjoint (zetaPlus_disjoint_zetaMinus grid mPlus S),
    card_zetaPlus_eq, card_zetaMinus_eq]; omega
/-- Stencils centered at points of `ω` stay inside `M⁺`. -/
theorem stencil_subset_mPlus_of_mem_omegaPoints {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (hnPlus : nPlus grid mPlus ⊆ grid.m0) (S : Finset G)
    {x : G} (hx : x ∈ omegaPoints grid mPlus S) : grid.stencil x ⊆ mPlus :=
  stencil_subset_mPlus_of_mem_mPlus_sdiff_gammaPlus hmPlus hnPlus
    (omegaPoints_subset_mPlus_sdiff_gammaPlus grid mPlus S hx)
/-- Stencils centered at points of `η` are disjoint from `M⁺`. -/
theorem disjoint_stencil_mPlus_of_mem_etaPoints {grid : StencilGrid G} {mPlus : Finset G}
    (hmPlus : mPlus ⊆ grid.m0) (S : Finset G) {y : G} (hy : y ∈ etaPoints grid mPlus S) :
    Disjoint (grid.stencil y) mPlus :=
  disjoint_stencil_mPlus_of_mem_mMinus_sdiff_gammaMinus hmPlus
    (etaPoints_subset_mMinus_sdiff_gammaMinus grid mPlus S hy)
/-- First exterior boundary layer `γ⁻₁` in fourth-order schemes. -/
def gammaMinusLayer1 (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) : Finset G :=
  gammaMinus gridO4 mPlus ∩ gammaMinus gridO2 mPlus
theorem gammaMinusLayer1_def (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) :
    gammaMinusLayer1 gridO2 gridO4 mPlus = gammaMinus gridO4 mPlus ∩ gammaMinus gridO2 mPlus := rfl
@[simp, grind =]
theorem mem_gammaMinusLayer1 {gridO2 gridO4 : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ gammaMinusLayer1 gridO2 gridO4 mPlus ↔
      x ∈ gammaMinus gridO4 mPlus ∧ x ∈ gammaMinus gridO2 mPlus := Finset.mem_inter
/-- Second exterior boundary layer `γ⁻₂ = γ⁻ \ γ⁻₁` in fourth-order schemes. -/
def gammaMinusLayer2 (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) : Finset G :=
  gammaMinus gridO4 mPlus \ gammaMinusLayer1 gridO2 gridO4 mPlus
theorem gammaMinusLayer2_def (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) :
    gammaMinusLayer2 gridO2 gridO4 mPlus =
      gammaMinus gridO4 mPlus \ gammaMinusLayer1 gridO2 gridO4 mPlus := rfl
@[simp, grind =]
theorem mem_gammaMinusLayer2 {gridO2 gridO4 : StencilGrid G} {mPlus : Finset G} {x : G} :
    x ∈ gammaMinusLayer2 gridO2 gridO4 mPlus ↔
      x ∈ gammaMinus gridO4 mPlus ∧ x ∉ gammaMinusLayer1 gridO2 gridO4 mPlus := Finset.mem_sdiff
theorem gammaMinusLayer1_union_layer2 (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) :
    gammaMinusLayer1 gridO2 gridO4 mPlus ∪ gammaMinusLayer2 gridO2 gridO4 mPlus =
      gammaMinus gridO4 mPlus := Finset.union_sdiff_of_subset Finset.inter_subset_left
theorem gammaMinusLayer1_disjoint_layer2 (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) :
    Disjoint (gammaMinusLayer1 gridO2 gridO4 mPlus) (gammaMinusLayer2 gridO2 gridO4 mPlus) :=
  disjoint_sdiff_self_right
theorem card_gammaMinus_eq_layer1_add_layer2 (gridO2 gridO4 : StencilGrid G) (mPlus : Finset G) :
    (gammaMinus gridO4 mPlus).card =
      (gammaMinusLayer1 gridO2 gridO4 mPlus).card +
        (gammaMinusLayer2 gridO2 gridO4 mPlus).card := by
  rw [← Finset.card_union_of_disjoint (gammaMinusLayer1_disjoint_layer2 gridO2 gridO4 mPlus),
    gammaMinusLayer1_union_layer2]
theorem gammaMinus_mono_of_stencil_subset {grid₁ grid₂ : StencilGrid G}
    (hm0 : grid₁.m0 = grid₂.m0) (hst : ∀ x, grid₁.stencil x ⊆ grid₂.stencil x)
    (mPlus : Finset G) : gammaMinus grid₁ mPlus ⊆ gammaMinus grid₂ mPlus := fun _ hx ↦ by
  rcases mem_gammaMinus.mp hx with ⟨hxm, hxg⟩; rcases mem_gamma.mp hxg with ⟨hxnp, hxnm⟩
  rcases mem_nPlus.mp hxnp with ⟨y, hym, hxy⟩; rcases mem_nMinus.mp hxnm with ⟨z, hzm, hxz⟩
  exact mem_gammaMinus.mpr ⟨by simpa [mMinus_def, hm0] using hxm,
    mem_gamma.mpr ⟨mem_nPlus.mpr ⟨y, hym, hst y hxy⟩,
      mem_nMinus.mpr ⟨z, by simpa [mMinus_def, hm0] using hzm, hst z hxz⟩⟩⟩
theorem gammaMinusLayer1_eq_gammaMinus_of_stencil_subset {gridO2 gridO4 : StencilGrid G}
    (hm0 : gridO2.m0 = gridO4.m0) (hst : ∀ x, gridO2.stencil x ⊆ gridO4.stencil x)
    (mPlus : Finset G) : gammaMinusLayer1 gridO2 gridO4 mPlus = gammaMinus gridO2 mPlus :=
  Finset.inter_eq_right.mpr (gammaMinus_mono_of_stencil_subset hm0 hst mPlus)
theorem gammaMinusLayer1_uniform1DGrid (N : ℕ) (mPlus : Finset ℤ) :
    gammaMinusLayer1 (uniform1DGrid N 1) (uniform1DGrid N 2) mPlus =
      gammaMinus (uniform1DGrid N 1) mPlus :=
  gammaMinusLayer1_eq_gammaMinus_of_stencil_subset (by rw [uniform1DGrid_m0, uniform1DGrid_m0])
    (fun j ↦ stencil1D_mono (by omega) j) mPlus
theorem gammaMinusLayer1_uniform2DGrid (Nx Ny : ℕ) (mPlus : Finset (ℤ × ℤ)) :
    gammaMinusLayer1 (uniform2DGrid Nx Ny 1) (uniform2DGrid Nx Ny 2) mPlus =
      gammaMinus (uniform2DGrid Nx Ny 1) mPlus :=
  gammaMinusLayer1_eq_gammaMinus_of_stencil_subset (by rw [uniform2DGrid_m0, uniform2DGrid_m0])
    (fun p ↦ stencil2D_mono (by omega) p) mPlus
end CutCellsAndLayers
/-! ### Concrete Non-Degenerate Instantiation Witnesses -/
section Witnesses
private lemma box_nPlus_subset {N : ℕ} {a b : ℤ} (ha : 2 ≤ a) (hb : b + 1 ≤ N) :
    nPlus (uniform2DGrid N N 1) (Finset.Icc a b ×ˢ Finset.Icc a b) ⊆
      (uniform2DGrid N N 1).m0 := fun _ hq ↦ by
  rcases mem_nPlus.mp hq with ⟨p, hp, hqp⟩
  simp only [Finset.mem_product, Finset.mem_Icc, uniform2DGrid_stencil, mem_stencil2D,
    uniform2DGrid_m0] at hp hqp ⊢; omega
private lemma mem_box_gammaPlus {N : ℕ} {a b : ℤ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    (a, a) ∈ gammaPlus (uniform2DGrid N N 1) (Finset.Icc a b ×ˢ Finset.Icc a b) := by
  simp only [mem_gammaPlus, Finset.mem_product, Finset.mem_Icc, mem_gamma, mem_nPlus, mem_nMinus,
    mem_mMinus, uniform2DGrid_m0, uniform2DGrid_stencil, mem_stencil2D]
  exact ⟨by omega, ⟨(a, a), by omega, by omega⟩, ⟨(a - 1, a), by omega, by omega⟩⟩
private lemma mem_box_gammaMinus {N n : ℕ} {a b : ℤ} {p q : ℤ × ℤ}
    (hp : 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ ¬(a ≤ p.1 ∧ p.1 ≤ b ∧ a ≤ p.2 ∧ p.2 ≤ b))
    (hq : a ≤ q.1 ∧ q.1 ≤ b ∧ a ≤ q.2 ∧ q.2 ≤ b)
    (hpq : q.1 - n ≤ p.1 ∧ p.1 ≤ q.1 + n ∧ q.2 - n ≤ p.2 ∧ p.2 ≤ q.2 + n) :
    p ∈ gammaMinus (uniform2DGrid N N n) (Finset.Icc a b ×ˢ Finset.Icc a b) := by
  simp only [mem_gammaMinus, mem_mMinus, uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc,
    mem_gamma, mem_nPlus, mem_nMinus, uniform2DGrid_stencil, mem_stencil2D]
  exact ⟨⟨by omega, by omega⟩, ⟨q, by omega, by omega⟩, ⟨p, by omega, by omega⟩⟩
private lemma mem_box_omega {N : ℕ} {a b : ℤ} {p : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (hp : a + 1 ≤ p.1 ∧ p.1 ≤ b - 1 ∧ a + 1 ≤ p.2 ∧ p.2 ≤ b - 1) (hpS : p ∈ S) :
    p ∈ omegaPoints (uniform2DGrid N N 1) (Finset.Icc a b ×ˢ Finset.Icc a b) S := by
  simp only [mem_omegaPoints, Finset.mem_product, Finset.mem_Icc, mem_gammaPlus, mem_gamma,
    mem_nMinus, mem_mMinus, uniform2DGrid_m0, uniform2DGrid_stencil, mem_stencil2D]
  exact ⟨by omega, hpS, fun ⟨_, _, _, _, _, _⟩ ↦ by omega⟩
/-- Concrete 1D O2 witness on `uniform1DGrid 6 1` with `M⁺ = [2, 5]`. -/
theorem witness_uniform1DGrid_6_1 :
    let grid := uniform1DGrid 6 1; let mPlus := Finset.Icc (2 : ℤ) 5
    nPlus grid mPlus ⊆ grid.m0 ∧ (nZero grid).card = 8 ∧ (gamma grid mPlus).card = 4 ∧
      (gammaPlus grid mPlus).card = 2 ∧ (gammaMinus grid mPlus).card = 2 := by
  have hn := nPlus_uniform1DGrid_strip (N := 6) (n := 1) (by omega)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, Int.reduceAdd, Int.reduceSub] at hn
  exact ⟨by rw [hn], card_nZero_uniform1DGrid (N := 6) (by omega) 1,
    card_gamma_uniform1DGrid_O2 (N := 6) (by omega)⟩
/-- Concrete 1D O4 and boundary-layer witness on `uniform1DGrid 8 1` and `uniform1DGrid 8 2`. -/
theorem witness_uniform1DGrid_8_2 :
    let gridO2 := uniform1DGrid 8 1; let gridO4 := uniform1DGrid 8 2
    let mPlus := Finset.Icc (3 : ℤ) 6
    (gamma gridO4 mPlus).card = 8 ∧ (gammaPlus gridO4 mPlus).card = 4 ∧
      (gammaMinus gridO4 mPlus).card = 4 ∧ (gammaMinusLayer1 gridO2 gridO4 mPlus).card = 2 ∧
      (gammaMinusLayer2 gridO2 gridO4 mPlus).card = 2 := by
  have hcards := card_gamma_uniform1DGrid_O4 (N := 8) (by omega)
  have hl1 : gammaMinus (uniform1DGrid 8 1) (Finset.Icc 3 6) = {2, 7} := by
    ext j; simp only [mem_gammaMinus, mem_mMinus, uniform1DGrid_m0, Finset.mem_Icc, mem_gamma,
      mem_nPlus, mem_nMinus, uniform1DGrid_stencil, mem_stencil1D, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨⟨_, _⟩, ⟨⟨_, _, _⟩, _⟩⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨⟨by omega, by omega⟩, ⟨3, by omega, by omega⟩, ⟨2, by omega, by omega⟩⟩
    · exact ⟨⟨by omega, by omega⟩, ⟨6, by omega, by omega⟩, ⟨7, by omega, by omega⟩⟩
  have hl2 : gammaMinusLayer2 (uniform1DGrid 8 1) (uniform1DGrid 8 2) (Finset.Icc 3 6) =
      {1, 8} := by
    rw [gammaMinusLayer2_def, gammaMinusLayer1_uniform1DGrid, hl1,
      show gammaMinus (uniform1DGrid 8 2) (Finset.Icc 3 6) = Finset.Icc 1 2 ∪ Finset.Icc 7 8 by
        simpa using gammaMinus_uniform1DGrid_strip (N := 8) (n := 2) (by omega) (by omega)]
    ext j; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]; omega
  exact ⟨by simpa using hcards.1, by simpa using hcards.2.1, by simpa using hcards.2.2,
    by rw [gammaMinusLayer1_uniform1DGrid, hl1, Finset.card_pair (by omega)],
    by rw [hl2, Finset.card_pair (by omega)]⟩
/-- Concrete 2D O2 witness on `uniform2DGrid 6 6 1` with interior box `[2, 5] × [2, 5]`. -/
theorem witness_uniform2DGrid_6_6_1 :
    let grid := uniform2DGrid 6 6 1; let mPlus := Finset.Icc (2 : ℤ) 5 ×ˢ Finset.Icc (2 : ℤ) 5
    let S := cellVertices (2, 2)
    mPlus ⊆ grid.m0 ∧ nPlus grid mPlus ⊆ grid.m0 ∧ grid.m0.card = 36 ∧ (nZero grid).card = 64 ∧
      (3, 3) ∈ omegaPoints grid mPlus S ∧ (2, 2) ∈ gammaPlus grid mPlus ∧
      (1, 1) ∈ gammaMinus grid mPlus ∧ (zetaPoints grid mPlus S).card =
        (etaPoints grid mPlus S).card + (gammaPlus grid mPlus).card +
          (omegaPoints grid mPlus S).card + (gammaMinus grid mPlus).card := by
  have hm : Finset.Icc (2 : ℤ) 5 ×ˢ Finset.Icc (2 : ℤ) 5 ⊆ (uniform2DGrid 6 6 1).m0 := fun _ hp ↦ by
    simp only [uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hn := box_nPlus_subset (N := 6) (a := 2) (b := 5) le_rfl le_rfl
  exact ⟨hm, hn, card_m0_uniform2DGrid 6 6 1,
    card_nZero_uniform2DGrid (Nx := 6) (Ny := 6) (by omega) (by omega) 1,
    mem_box_omega (by omega) (by simp), mem_box_gammaPlus le_rfl (by omega) (by omega),
    mem_box_gammaMinus (p := (1, 1)) (q := (2, 2)) (by omega) (by omega) (by omega),
    card_zeta_eq hn _⟩
/-- Concrete 2D O2/O4 witness on `uniform2DGrid 8 8 1` and `uniform2DGrid 8 8 2` where
`η, γ⁺, ω, γ⁻, γ⁻₁, γ⁻₂` are simultaneously nonempty. -/
theorem witness_uniform2DGrid_8_8_layers :
    let gridO2 := uniform2DGrid 8 8 1; let gridO4 := uniform2DGrid 8 8 2
    let mPlus := Finset.Icc (3 : ℤ) 6 ×ˢ Finset.Icc (3 : ℤ) 6; let S := cellBlockO4 (2, 3)
    nPlus gridO2 mPlus ⊆ gridO2.m0 ∧ (1, 3) ∈ etaPoints gridO2 mPlus S ∧
      (4, 4) ∈ omegaPoints gridO2 mPlus S ∧ (3, 3) ∈ gammaPlus gridO2 mPlus ∧
      (2, 3) ∈ gammaMinus gridO2 mPlus ∧ (2, 3) ∈ gammaMinusLayer1 gridO2 gridO4 mPlus ∧
      (1, 3) ∈ gammaMinusLayer2 gridO2 gridO4 mPlus := by
  have hn := box_nPlus_subset (N := 8) (a := 3) (b := 6) (by omega) (by omega)
  refine ⟨hn, ?_, mem_box_omega (by omega) (by simp), mem_box_gammaPlus (by omega) (by omega)
    (by omega), mem_box_gammaMinus (p := (2, 3)) (q := (3, 3)) (by omega) (by omega) (by omega),
    by rw [gammaMinusLayer1_uniform2DGrid]; exact
      mem_box_gammaMinus (p := (2, 3)) (q := (3, 3)) (by omega) (by omega) (by omega), ?_⟩
  · simp only [mem_etaPoints, mem_mMinus, uniform2DGrid_m0, Finset.mem_product, Finset.mem_Icc,
      mem_cellBlockO4, mem_gammaMinus, mem_gamma, mem_nPlus, uniform2DGrid_stencil, mem_stencil2D]
    exact ⟨⟨by omega, by omega⟩, by omega, fun ⟨_, ⟨_, _, _, _⟩, _⟩ ↦ by omega⟩
  · simp only [mem_gammaMinusLayer2, gammaMinusLayer1_uniform2DGrid]
    refine ⟨mem_box_gammaMinus (p := (1, 3)) (q := (3, 3)) (by omega) (by omega) (by omega), ?_⟩
    simp only [mem_gammaMinus, mem_gamma, mem_nPlus, uniform2DGrid_stencil, mem_stencil2D,
      Finset.mem_product, Finset.mem_Icc]; rintro ⟨_, ⟨_, _, _, _⟩, _⟩; omega
end Witnesses

end Papers.arxiv_2211_06133
