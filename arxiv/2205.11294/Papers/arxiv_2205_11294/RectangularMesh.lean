module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Rectangular Meshes, Open-Block Partitions, and Oversampling Neighborhoods

Formalizes the coarse-grid open-block domain partition, axis-aligned Cartesian rectangular grids
$\mathcal{T}_h$ and $\mathcal{T}^H$, and $m$-layer oversampled coarse neighborhoods $K_{j,m}$ and
index sets $Z_j$ for coupled multi-continuum Richards equations (`arXiv:2205.11294v1`, Section 4.1
and Section 4.3) under standard Lean axioms.

## Main declarations

- Open-block partitions: `Papers.arxiv_2205_11294.OpenBlockPartition`,
  `Papers.arxiv_2205_11294.OpenBlockPartition.setIntegral_eq_sum_blocks`,
  `Papers.arxiv_2205_11294.restrictL_extendByZeroL_eq_zero_of_disjoint`.
- Cartesian rectangular grids & oversampling layers:
  `Papers.arxiv_2205_11294.CartesianBoxGrid`,
  `Papers.arxiv_2205_11294.uniformCartesianBoxGrid`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.CellIndex`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.cellBox`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.gridMeshSize`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.toOpenBlockPartition`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.oversampledIndices`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.oversampledBox`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.cellBox_le_oversampledBox_iff`,
  `Papers.arxiv_2205_11294.CartesianBoxGrid.setIntegral_oversampledBox_eq_sum`,
  `Papers.arxiv_2205_11294.eq_of_ae_eq_on_openBox_of_mem_coordPolySubmodule`.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 4.1 (, lines 809--825, Figure `\ref{fig:mesh}`): coarse-grid partition
    $\mathcal{T}^H$ of $\Omega$ into $N_c$ pairwise-disjoint open blocks $K_j$, subdomain
    restrictions $V(D)$, and zero-trace local spaces $\mathbf{V}_0(D)$.
  - Section 4.3 (, lines 1015--1048, Figure `\ref{fig:oversample}`): $m$-layer
    oversampled coarse regions $K_{j,m}$ and coarse-block index sets
    $Z_j = \{z : K_z \subset K_{j,m}\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Abstract Open-Block Partition of a Domain -/

section OpenBlockPartition

/-- Partition of an open Euclidean domain `Ω ⊆ ℝ^d` into `nc` nonempty pairwise-disjoint open
subdomains covering `Ω` up to Lebesgue measure zero. -/
@[ext]
structure OpenBlockPartition {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (nc : ℕ) where
  /-- Indexed family of open coarse blocks `K_j ⊆ Ω`. -/
  block : Fin nc → Opens (EuclideanSpace ℝ (Fin d))
  /-- Every open block is contained in `Ω`. -/
  block_le : ∀ j : Fin nc, block j ≤ Ω
  /-- Every open block is nonempty. -/
  block_nonempty : ∀ j : Fin nc, (block j : Set (EuclideanSpace ℝ (Fin d))).Nonempty
  /-- Distinct open blocks are disjoint. -/
  pairwise_disjoint : Pairwise fun j₁ j₂ : Fin nc ↦ Disjoint (block j₁) (block j₂)
  /-- The union of the open blocks covers `Ω` up to a Lebesgue null set. -/
  ae_cover :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ j : Fin nc, (block j : Set (EuclideanSpace ℝ (Fin d)))) = 0

private lemma disjoint_coe_iff_disjoint_opens {X : Type*} [TopologicalSpace X] {U V : Opens X} :
    Disjoint (U : Set X) (V : Set X) ↔ Disjoint U V := by
  simp only [disjoint_iff_inf_le]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h hx⟩

section PartitionAPI

variable {d nc : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Set-level inclusion `(P.block j : Set _) ⊆ Ω` for each block of `P`. -/
theorem OpenBlockPartition.block_subset (P : OpenBlockPartition Ω nc) (j : Fin nc) :
    (P.block j : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω :=
  SetLike.coe_subset_coe.mpr (P.block_le j)

/-- Set-level pairwise disjointness of the carrier sets `(P.block j : Set _)`. -/
theorem OpenBlockPartition.pairwise_disjoint_coe (P : OpenBlockPartition Ω nc) :
    Pairwise fun j₁ j₂ : Fin nc ↦
      Disjoint (P.block j₁ : Set (EuclideanSpace ℝ (Fin d)))
        (P.block j₂ : Set (EuclideanSpace ℝ (Fin d))) :=
  fun _ _ hne ↦ disjoint_coe_iff_disjoint_opens.mpr (P.pairwise_disjoint hne)

/-- The union of all blocks of `P` agrees almost everywhere with `Ω` under Lebesgue measure. -/
theorem OpenBlockPartition.iUnion_block_ae_eq (P : OpenBlockPartition Ω nc) :
    (⋃ j : Fin nc, (P.block j : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [MeasureTheory.ae_eq_set]
  exact ⟨measure_mono_null (fun x hx ↦ (hx.2 (iUnion_subset P.block_subset hx.1)).elim)
    (measure_empty (μ := volume)), P.ae_cover⟩

/-- Exact integral decomposition `∫ x in Ω, f x = ∑ j, ∫ x in P.block j, f x` for any
Lebesgue-integrable function `f` on `Ω`. -/
theorem OpenBlockPartition.setIntegral_eq_sum_blocks {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : OpenBlockPartition Ω nc) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : IntegrableOn f Ω volume) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∑ j : Fin nc, ∫ x in (P.block j : Set (EuclideanSpace ℝ (Fin d))), f x := by
  rw [setIntegral_congr_set P.iUnion_block_ae_eq.symm]
  exact integral_iUnion_fintype (fun j ↦ (P.block j).isOpen.measurableSet)
    P.pairwise_disjoint_coe (fun j ↦ hf.mono_set (P.block_subset j))

/-- An almost-everywhere property on `Ω` holds if and only if it holds almost everywhere on every
open block of `P`. -/
theorem OpenBlockPartition.ae_restrict_iff_forall_block (P : OpenBlockPartition Ω nc)
    {p : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), p x) ↔
      ∀ j : Fin nc, ∀ᵐ x ∂volume.restrict (P.block j : Set (EuclideanSpace ℝ (Fin d))), p x := by
  rw [← Measure.restrict_congr_set P.iUnion_block_ae_eq, ae_restrict_iUnion_iff]

end PartitionAPI

/-- Extending `u ∈ W^{1,2}_0(D)` by zero to `Ω` and restricting to a disjoint open set `U ⊆ Ω`
yields the zero Sobolev element in `W^{1,2}(U)`. -/
theorem restrictL_extendByZeroL_eq_zero_of_disjoint {d : ℕ}
    {D U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hD : D ≤ Ω) (hU : U ≤ Ω) (hdisj : Disjoint U D)
    (u : TauCeti.W1p0 volume D 2) :
    TauCeti.W1p.restrictL hU (TauCeti.W1p0.extendByZeroL hD u : TauCeti.W1p volume Ω 2) = 0 := by
  apply TauCeti.W1p.ext_value
  rw [← TauCeti.W1p.valueL_apply 0, map_zero]
  apply Lp.ext
  have hdisj_coe := disjoint_coe_iff_disjoint_opens.mpr hdisj
  have hext : (TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hD u : TauCeti.W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (D : Set (EuclideanSpace ℝ (Fin d))).indicator
        (TauCeti.W1p.value (u : TauCeti.W1p volume D 2) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ ℝ D.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hD) (TauCeti.W1p.value (u : TauCeti.W1p volume D 2))
  filter_upwards [TauCeti.W1p.value_restrictL_ae hU
      (TauCeti.W1p0.extendByZeroL hD u : TauCeti.W1p volume Ω 2),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU) hext,
    ae_restrict_mem U.isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (U : Set (EuclideanSpace ℝ (Fin d))))] with x h1 h2 hxU h0
  rw [h1, h2, h0, Pi.zero_apply, indicator_of_notMem (hdisj_coe.notMem_of_mem_left hxU)]

end OpenBlockPartition

/-! ### 2. Axis-Aligned Cartesian Box Grids and Oversampling Neighborhoods -/

section CartesianBoxGrid

/-- Axis-aligned rectangular mesh on `FiniteElement.openBox a b ⊆ ℝ^d` given by positive coordinate
subdivision counts `cells r` and strictly increasing 1D knot vectors from `a r` to `b r`. -/
@[ext]
structure CartesianBoxGrid (d : ℕ) (a b : Fin d → ℝ) where
  /-- Number of mesh intervals along each coordinate axis `r : Fin d`. -/
  cells : Fin d → ℕ
  /-- Positivity of the cell count in every coordinate direction. -/
  cells_pos : ∀ r : Fin d, 0 < cells r
  /-- Strictly increasing 1D knot sequence along coordinate `r`. -/
  knot : ∀ r : Fin d, Fin (cells r + 1) → ℝ
  /-- Left endpoint condition `knot r 0 = a r`. -/
  knot_zero : ∀ r : Fin d, knot r 0 = a r
  /-- Right endpoint condition `knot r (Fin.last (cells r)) = b r`. -/
  knot_last : ∀ r : Fin d, knot r (Fin.last (cells r)) = b r
  /-- Strict monotonicity of the knot sequence along each coordinate `r`. -/
  knot_strictMono : ∀ r : Fin d, StrictMono (knot r)

section GridAPI

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Existence of a `CartesianBoxGrid d a b` implies `a r < b r` in every coordinate `r`. -/
theorem CartesianBoxGrid.lt_bounds (G : CartesianBoxGrid d a b) (r : Fin d) : a r < b r := by
  rw [← G.knot_zero r, ← G.knot_last r]
  exact G.knot_strictMono r (Fin.lt_def.mpr (by simpa [Fin.val_last] using G.cells_pos r))

/-- Every knot value `G.knot r k` lies in `Set.Icc (a r) (b r)`. -/
theorem CartesianBoxGrid.knot_mem_Icc (G : CartesianBoxGrid d a b) (r : Fin d)
    (k : Fin (G.cells r + 1)) : G.knot r k ∈ Icc (a r) (b r) :=
  ⟨G.knot_zero r ▸ (G.knot_strictMono r).monotone (Fin.zero_le k),
   G.knot_last r ▸ (G.knot_strictMono r).monotone (Fin.le_last k)⟩

/-- Uniform Cartesian box grid on `FiniteElement.openBox a b` with `M r > 0` equal intervals of
step `(b r - a r) / M r` in each coordinate `r`. -/
@[expose]
def uniformCartesianBoxGrid (hab : ∀ r : Fin d, a r < b r) (M : Fin d → ℕ)
    (hM : ∀ r : Fin d, 0 < M r) : CartesianBoxGrid d a b where
  cells := M
  cells_pos := hM
  knot r k := a r + (k : ℝ) * ((b r - a r) / (M r : ℝ))
  knot_zero r := by simp
  knot_last r := by
    have hMr : (M r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM r).ne'
    simp only [Fin.val_last]; field_simp [hMr]; ring
  knot_strictMono r k₁ k₂ hk := by
    have hstep : 0 < (b r - a r) / (M r : ℝ) :=
      div_pos (sub_pos.mpr (hab r)) (Nat.cast_pos.mpr (hM r))
    have hcast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
    nlinarith

/-- Definitional unfolding of `uniformCartesianBoxGrid`. -/
theorem uniformCartesianBoxGrid_def (hab : ∀ r : Fin d, a r < b r) (M : Fin d → ℕ)
    (hM : ∀ r : Fin d, 0 < M r) :
    (uniformCartesianBoxGrid hab M hM).cells = M ∧
      ∀ (r : Fin d) (k : Fin (M r + 1)),
        (uniformCartesianBoxGrid hab M hM).knot r k =
          a r + (k : ℝ) * ((b r - a r) / (M r : ℝ)) := ⟨rfl, fun _ _ ↦ rfl⟩

@[simp, grind =]
theorem uniformCartesianBoxGrid_cells (hab : ∀ r : Fin d, a r < b r) (M : Fin d → ℕ)
    (hM : ∀ r : Fin d, 0 < M r) : (uniformCartesianBoxGrid hab M hM).cells = M := by rfl

@[simp, grind =]
theorem uniformCartesianBoxGrid_knot (hab : ∀ r : Fin d, a r < b r) (M : Fin d → ℕ)
    (hM : ∀ r : Fin d, 0 < M r) (r : Fin d) (k : Fin (M r + 1)) :
    (uniformCartesianBoxGrid hab M hM).knot r k =
      a r + (k : ℝ) * ((b r - a r) / (M r : ℝ)) := by rfl

/-- Multi-index type `∀ r : Fin d, Fin (G.cells r)` indexing the cells of `G`. -/
abbrev CartesianBoxGrid.CellIndex (G : CartesianBoxGrid d a b) : Type :=
  ∀ r : Fin d, Fin (G.cells r)

/-- Origin cell index `fun r ↦ ⟨0, G.cells_pos r⟩` witnessing nonemptiness of `G.CellIndex`. -/
def CartesianBoxGrid.originCell (G : CartesianBoxGrid d a b) : G.CellIndex :=
  fun r ↦ ⟨0, G.cells_pos r⟩

/-- Every `CartesianBoxGrid` has a nonempty `CellIndex` type. -/
instance CartesianBoxGrid.instNonemptyCellIndex (G : CartesianBoxGrid d a b) :
    Nonempty G.CellIndex := ⟨G.originCell⟩

/-- Total cell count `Fintype.card G.CellIndex = ∏ r, G.cells r`. -/
theorem CartesianBoxGrid.card_cellIndex (G : CartesianBoxGrid d a b) :
    Fintype.card G.CellIndex = ∏ r : Fin d, G.cells r := by simp [CellIndex]

/-- Open hyperrectangle `K_idx = ∏_r (knot r idx_r, knot r (idx_r + 1))` of cell `idx`. -/
def CartesianBoxGrid.cellBox (G : CartesianBoxGrid d a b) (idx : G.CellIndex) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox (fun r ↦ G.knot r (idx r).castSucc) (fun r ↦ G.knot r (idx r).succ)

/-- Definitional unfolding of `CartesianBoxGrid.cellBox`. -/
theorem CartesianBoxGrid.cellBox_def (G : CartesianBoxGrid d a b) (idx : G.CellIndex) :
    G.cellBox idx =
      FiniteElement.openBox (fun r ↦ G.knot r (idx r).castSucc)
        (fun r ↦ G.knot r (idx r).succ) := by rfl

/-- Coordinatewise knot characterization of membership in the open cell box `G.cellBox idx`. -/
@[grind =]
theorem CartesianBoxGrid.mem_cellBox_iff (G : CartesianBoxGrid d a b) {idx : G.CellIndex}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.cellBox idx ↔
      ∀ r : Fin d, G.knot r (idx r).castSucc < x r ∧ x r < G.knot r (idx r).succ := by
  rw [cellBox_def, FiniteElement.mem_openBox_iff]

/-- Maximal cell mesh size `h = max_{K ∈ G} boxMeshSize(K)` of a `CartesianBoxGrid`. -/
def CartesianBoxGrid.gridMeshSize (G : CartesianBoxGrid d a b) : ℝ :=
  Finset.univ.sup' ⟨G.originCell, Finset.mem_univ _⟩ fun K : G.CellIndex ↦
    FiniteElement.boxMeshSize (fun r ↦ G.knot r (K r).castSucc) (fun r ↦ G.knot r (K r).succ)

/-- Definitional unfolding of `CartesianBoxGrid.gridMeshSize`. -/
theorem CartesianBoxGrid.gridMeshSize_def (G : CartesianBoxGrid d a b) :
    G.gridMeshSize =
      Finset.univ.sup' ⟨G.originCell, Finset.mem_univ _⟩ fun K : G.CellIndex ↦
        FiniteElement.boxMeshSize (fun r ↦ G.knot r (K r).castSucc)
          (fun r ↦ G.knot r (K r).succ) := by rfl

/-- Every cell's `boxMeshSize` is bounded above by `G.gridMeshSize`. -/
theorem CartesianBoxGrid.boxMeshSize_cell_le_gridMeshSize (G : CartesianBoxGrid d a b)
    (K : G.CellIndex) :
    FiniteElement.boxMeshSize (fun r ↦ G.knot r (K r).castSucc)
      (fun r ↦ G.knot r (K r).succ) ≤ G.gridMeshSize :=
  Finset.le_sup' (fun J : G.CellIndex ↦
    FiniteElement.boxMeshSize (fun r ↦ G.knot r (J r).castSucc) (fun r ↦ G.knot r (J r).succ))
    (Finset.mem_univ K)

/-- Nonnegativity `0 ≤ G.gridMeshSize`. -/
theorem CartesianBoxGrid.gridMeshSize_nonneg (G : CartesianBoxGrid d a b) : 0 ≤ G.gridMeshSize :=
  (FiniteElement.boxMeshSize_nonneg fun r ↦
    (G.knot_strictMono r (G.originCell r).castSucc_lt_succ).le).trans
    (G.boxMeshSize_cell_le_gridMeshSize G.originCell)

/-- Strict positivity `0 < G.gridMeshSize` in positive spatial dimension `0 < d`. -/
theorem CartesianBoxGrid.gridMeshSize_pos (hd : 0 < d) (G : CartesianBoxGrid d a b) :
    0 < G.gridMeshSize :=
  (FiniteElement.boxMeshSize_pos hd fun r ↦
    G.knot_strictMono r (G.originCell r).castSucc_lt_succ).trans_le
    (G.boxMeshSize_cell_le_gridMeshSize G.originCell)

/-- On `uniformCartesianBoxGrid hab M hM`, `gridMeshSize` equals
`boxMeshSize 0 (fun r ↦ (b r - a r) / M r)`. -/
@[simp, grind =]
theorem gridMeshSize_uniformCartesianBoxGrid (hab : ∀ r : Fin d, a r < b r) (M : Fin d → ℕ)
    (hM : ∀ r : Fin d, 0 < M r) :
    (uniformCartesianBoxGrid hab M hM).gridMeshSize =
      FiniteElement.boxMeshSize 0 (fun r ↦ (b r - a r) / (M r : ℝ)) := by
  let G := uniformCartesianBoxGrid hab M hM
  have hcell : ∀ K : G.CellIndex,
      FiniteElement.boxMeshSize (fun r ↦ G.knot r (K r).castSucc) (fun r ↦ G.knot r (K r).succ) =
        FiniteElement.boxMeshSize 0 (fun r ↦ (b r - a r) / (M r : ℝ)) := fun K ↦ by
    rw [FiniteElement.boxMeshSize_def, FiniteElement.boxMeshSize_def]
    split_ifs with h
    · refine Finset.sup'_congr h rfl fun r _ ↦ ?_
      let kr : Fin (M r) := K r
      change (uniformCartesianBoxGrid hab M hM).knot r kr.succ -
          (uniformCartesianBoxGrid hab M hM).knot r kr.castSucc = (b r - a r) / (M r : ℝ) - 0
      rw [uniformCartesianBoxGrid_knot, uniformCartesianBoxGrid_knot]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    · rfl
  rw [CartesianBoxGrid.gridMeshSize_def]
  exact le_antisymm (Finset.sup'_le _ _ fun K _ ↦ (hcell K).le)
    ((hcell G.originCell).symm.le.trans (G.boxMeshSize_cell_le_gridMeshSize G.originCell))

/-- Every open cell box `G.cellBox idx` is contained in `FiniteElement.openBox a b`. -/
theorem CartesianBoxGrid.cellBox_le_openBox (G : CartesianBoxGrid d a b) (idx : G.CellIndex) :
    G.cellBox idx ≤ FiniteElement.openBox a b := by
  intro x hx
  rw [mem_cellBox_iff] at hx
  rw [FiniteElement.mem_openBox_iff]
  exact fun r ↦ ⟨(G.knot_mem_Icc r (idx r).castSucc).1.trans_lt (hx r).1,
    (hx r).2.trans_le (G.knot_mem_Icc r (idx r).succ).2⟩

/-- Every open cell box `G.cellBox idx` is nonempty. -/
theorem CartesianBoxGrid.cellBox_nonempty (G : CartesianBoxGrid d a b) (idx : G.CellIndex) :
    (G.cellBox idx : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  FiniteElement.nonempty_openBox fun r ↦ G.knot_strictMono r (idx r).castSucc_lt_succ

/-- Distinct cell indices yield disjoint open cell boxes. -/
theorem CartesianBoxGrid.pairwise_disjoint_cellBox (G : CartesianBoxGrid d a b) :
    Pairwise fun K₁ K₂ : G.CellIndex ↦ Disjoint (G.cellBox K₁) (G.cellBox K₂) := by
  intro K₁ K₂ hne
  rw [← disjoint_coe_iff_disjoint_opens, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  rw [SetLike.mem_coe, mem_cellBox_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · linarith [(G.knot_strictMono r).monotone (Fin.succ_le_castSucc_iff.mpr hlt),
      (hx₁ r).2, (hx₂ r).1]
  · linarith [(G.knot_strictMono r).monotone (Fin.succ_le_castSucc_iff.mpr hgt),
      (hx₂ r).2, (hx₁ r).1]

private lemma volume_coord_hyperplane_eq_zero (r : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x r = c} = 0 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x r = c} :=
    (isClosed_eq (EuclideanSpace.proj r).continuous continuous_const).measurableSet
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin d) | x r = c} =
      Set.univ.pi fun i : Fin d ↦ if i = r then ({c} : Set ℝ) else Set.univ := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h i ↦ by split_ifs with hi <;> simp [hi, h], fun h ↦ by simpa using h r⟩
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)

private lemma exists_fin_cell_of_not_knot :
    ∀ {n : ℕ} (_ : 0 < n) {y : Fin (n + 1) → ℝ} (_ : StrictMono y) {t : ℝ},
      y 0 < t → t < y (Fin.last n) → (∀ k : Fin (n + 1), t ≠ y k) →
        ∃ j : Fin n, y j.castSucc < t ∧ t < y j.succ
  | 0, hn, _, _, _, _, _, _ => absurd hn (lt_irrefl 0)
  | 1, _, _, _, _, h0, hlast, _ => ⟨0, h0, hlast⟩
  | m + 2, _, y, hy, t, h0, hlast, hne => by
    let mid : Fin (m + 3) := (Fin.last (m + 1)).castSucc
    rcases lt_or_gt_of_ne (hne mid) with hlt | hgt
    · obtain ⟨j, hj1, hj2⟩ := exists_fin_cell_of_not_knot (Nat.succ_pos m)
        (y := fun k : Fin (m + 2) ↦ y k.castSucc)
        (fun u v huv ↦ hy (Fin.castSucc_lt_castSucc_iff.mpr huv))
        h0 hlt (fun k ↦ hne k.castSucc)
      refine ⟨j.castSucc, hj1, ?_⟩
      have hsucc : j.succ.castSucc = j.castSucc.succ :=
        Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])
      rwa [← hsucc]
    · refine ⟨Fin.last (m + 1), hgt, ?_⟩
      have hsucc : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.ext (by simp [Fin.val_last])
      rwa [hsucc]

/-- The complement in `openBox a b` of the union of all open cells `G.cellBox K` has Lebesgue
measure zero. -/
theorem CartesianBoxGrid.volume_diff_iUnion_cellBox_eq_zero (G : CartesianBoxGrid d a b) :
    volume ((FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ K : G.CellIndex, (G.cellBox K : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  let H : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ r : Fin d, ⋃ k : Fin (G.cells r + 1), {x : EuclideanSpace ℝ (Fin d) | x r = G.knot r k}
  have hH_null : volume H = 0 :=
    measure_iUnion_null fun r ↦ measure_iUnion_null fun k ↦
      volume_coord_hyperplane_eq_zero r (G.knot r k)
  refine measure_mono_null ?_ hH_null
  intro x hx
  by_contra hxH
  have hxknot : ∀ (r : Fin d) (k : Fin (G.cells r + 1)), x r ≠ G.knot r k := fun r k heq ↦
    hxH (mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨k, heq⟩⟩)
  have hxbox := hx.1
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hxbox
  choose K hK using fun r : Fin d ↦
    exists_fin_cell_of_not_knot (G.cells_pos r) (G.knot_strictMono r)
      (G.knot_zero r ▸ (hxbox r).1) (G.knot_last r ▸ (hxbox r).2) (hxknot r)
  exact hx.2 (mem_iUnion.mpr ⟨K, SetLike.mem_coe.mpr (G.mem_cellBox_iff.mpr hK)⟩)

/-- Canonical conversion of a `CartesianBoxGrid` into an `OpenBlockPartition` of
`FiniteElement.openBox a b` via `Fintype.equivFin G.CellIndex`. -/
def CartesianBoxGrid.toOpenBlockPartition (G : CartesianBoxGrid d a b) :
    OpenBlockPartition (FiniteElement.openBox a b) (Fintype.card G.CellIndex) where
  block j := G.cellBox ((Fintype.equivFin G.CellIndex).symm j)
  block_le j := G.cellBox_le_openBox _
  block_nonempty j := G.cellBox_nonempty _
  pairwise_disjoint _ _ hne :=
    G.pairwise_disjoint_cellBox ((Fintype.equivFin G.CellIndex).symm.injective.ne hne)
  ae_cover := by
    have hiU : (⋃ j : Fin (Fintype.card G.CellIndex),
        (G.cellBox ((Fintype.equivFin G.CellIndex).symm j) : Set (EuclideanSpace ℝ (Fin d)))) =
        ⋃ K : G.CellIndex, (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩,
        fun ⟨K, hK⟩ ↦ ⟨Fintype.equivFin G.CellIndex K, by simpa using hK⟩⟩
    rw [hiU]
    exact G.volume_diff_iUnion_cellBox_eq_zero

@[simp, grind =]
theorem CartesianBoxGrid.toOpenBlockPartition_block (G : CartesianBoxGrid d a b)
    (j : Fin (Fintype.card G.CellIndex)) :
    G.toOpenBlockPartition.block j = G.cellBox ((Fintype.equivFin G.CellIndex).symm j) := by rfl

/-- Coarse-block index neighborhood `Z_j = {z | ∀ r, |(z r : ℤ) - (j r : ℤ)| ≤ m}` of `m`
oversampling layers around cell `j`. -/
def CartesianBoxGrid.oversampledIndices (G : CartesianBoxGrid d a b) (j : G.CellIndex) (m : ℕ) :
    Finset G.CellIndex :=
  Finset.univ.filter fun z : G.CellIndex ↦ ∀ r : Fin d, |(z r : ℤ) - (j r : ℤ)| ≤ (m : ℤ)

/-- Definitional unfolding of `CartesianBoxGrid.oversampledIndices`. -/
theorem CartesianBoxGrid.oversampledIndices_def (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (m : ℕ) :
    G.oversampledIndices j m =
      Finset.univ.filter fun z : G.CellIndex ↦
        ∀ r : Fin d, |(z r : ℤ) - (j r : ℤ)| ≤ (m : ℤ) := by rfl

/-- Membership in `G.oversampledIndices j m` holds if and only if every coordinate satisfies
`|(z r : ℤ) - (j r : ℤ)| ≤ m`. -/
@[grind =]
theorem CartesianBoxGrid.mem_oversampledIndices_iff (G : CartesianBoxGrid d a b)
    {j z : G.CellIndex} {m : ℕ} :
    z ∈ G.oversampledIndices j m ↔ ∀ r : Fin d, |(z r : ℤ) - (j r : ℤ)| ≤ (m : ℤ) := by
  simp [oversampledIndices_def]

/-- Reflexivity `j ∈ G.oversampledIndices j m` for every cell `j` and layer count `m`. -/
theorem CartesianBoxGrid.mem_oversampledIndices_self (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (m : ℕ) : j ∈ G.oversampledIndices j m := by simp [mem_oversampledIndices_iff]

/-- Symmetry `z ∈ G.oversampledIndices j m ↔ j ∈ G.oversampledIndices z m`. -/
theorem CartesianBoxGrid.mem_oversampledIndices_comm (G : CartesianBoxGrid d a b)
    (j z : G.CellIndex) (m : ℕ) :
    z ∈ G.oversampledIndices j m ↔ j ∈ G.oversampledIndices z m := by
  simp only [mem_oversampledIndices_iff, abs_sub_comm]

/-- Oversampled open coarse subdomain `K_{j,m}` extending cell `j` by `m` grid layers within
`FiniteElement.openBox a b`. -/
def CartesianBoxGrid.oversampledBox (G : CartesianBoxGrid d a b) (j : G.CellIndex) (m : ℕ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox
    (fun r ↦ G.knot r ⟨(j r : ℕ) - m, by omega⟩)
    (fun r ↦ G.knot r ⟨min (G.cells r) ((j r : ℕ) + 1 + m), by omega⟩)

/-- Definitional unfolding of `CartesianBoxGrid.oversampledBox`. -/
theorem CartesianBoxGrid.oversampledBox_def (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (m : ℕ) :
    G.oversampledBox j m =
      FiniteElement.openBox
        (fun r ↦ G.knot r ⟨(j r : ℕ) - m, by omega⟩)
        (fun r ↦ G.knot r ⟨min (G.cells r) ((j r : ℕ) + 1 + m), by omega⟩) := by rfl

/-- Coordinatewise knot characterization of membership in the oversampled open domain
`G.oversampledBox j m`. -/
@[grind =]
theorem CartesianBoxGrid.mem_oversampledBox_iff (G : CartesianBoxGrid d a b) {j : G.CellIndex}
    {m : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ G.oversampledBox j m ↔
      ∀ r : Fin d,
        G.knot r ⟨(j r : ℕ) - m, by omega⟩ < x r ∧
          x r < G.knot r ⟨min (G.cells r) ((j r : ℕ) + 1 + m), by omega⟩ := by
  rw [oversampledBox_def, FiniteElement.mem_openBox_iff]

/-- Every oversampled region `G.oversampledBox j m` is nonempty. -/
theorem CartesianBoxGrid.oversampledBox_nonempty (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (m : ℕ) : (G.oversampledBox j m : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  FiniteElement.nonempty_openBox fun r ↦
    G.knot_strictMono r (Fin.lt_def.mpr (by dsimp only; have := (j r).isLt; omega))

/-- Every oversampled region `G.oversampledBox j m` is contained in `FiniteElement.openBox a b`. -/
theorem CartesianBoxGrid.oversampledBox_le_openBox (G : CartesianBoxGrid d a b) (j : G.CellIndex)
    (m : ℕ) : G.oversampledBox j m ≤ FiniteElement.openBox a b := by
  intro x hx
  rw [mem_oversampledBox_iff] at hx
  rw [FiniteElement.mem_openBox_iff]
  exact fun r ↦ ⟨(G.knot_mem_Icc r _).1.trans_lt (hx r).1, (hx r).2.trans_le (G.knot_mem_Icc r _).2⟩

/-- Cells outside `G.oversampledIndices j m` are disjoint from `G.oversampledBox j m`. -/
theorem CartesianBoxGrid.disjoint_cellBox_oversampledBox_of_not_mem (G : CartesianBoxGrid d a b)
    {j z : G.CellIndex} {m : ℕ} (hz : z ∉ G.oversampledIndices j m) :
    Disjoint (G.cellBox z) (G.oversampledBox j m) := by
  rw [mem_oversampledIndices_iff] at hz
  push Not at hz
  obtain ⟨r, hr⟩ := hz
  rw [lt_abs] at hr
  rw [← disjoint_coe_iff_disjoint_opens, Set.disjoint_left]
  intro x hxz hxo
  rw [SetLike.mem_coe, mem_cellBox_iff] at hxz
  rw [SetLike.mem_coe, mem_oversampledBox_iff] at hxo
  have hzr : (z r : ℕ) < G.cells r := (z r).isLt
  rcases hr with hgt | hlt
  · have hright : min (G.cells r) ((j r : ℕ) + 1 + m) ≤ (z r : ℕ) := by omega
    have hle : G.knot r ⟨min (G.cells r) ((j r : ℕ) + 1 + m), by omega⟩ ≤
        G.knot r (z r).castSucc :=
      (G.knot_strictMono r).monotone (Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hright))
    linarith [(hxo r).2, (hxz r).1]
  · have hleft : (z r : ℕ) + 1 ≤ (j r : ℕ) - m := by omega
    have hle : G.knot r (z r).succ ≤ G.knot r ⟨(j r : ℕ) - m, by omega⟩ :=
      (G.knot_strictMono r).monotone (Fin.le_def.mpr (by simpa [Fin.val_succ] using hleft))
    linarith [(hxz r).2, (hxo r).1]

/-- Exact geometric characterization `K_z ⊆ K_{j,m} ↔ z ∈ Z_j`. -/
@[simp, grind =]
theorem CartesianBoxGrid.cellBox_le_oversampledBox_iff (G : CartesianBoxGrid d a b)
    (j z : G.CellIndex) (m : ℕ) :
    G.cellBox z ≤ G.oversampledBox j m ↔ z ∈ G.oversampledIndices j m := by
  constructor
  · intro hle
    by_contra hz
    obtain ⟨x, hx⟩ := G.cellBox_nonempty z
    exact (disjoint_coe_iff_disjoint_opens.mpr
      (G.disjoint_cellBox_oversampledBox_of_not_mem hz)).notMem_of_mem_left hx (hle hx)
  · intro hz x hx
    rw [mem_oversampledIndices_iff] at hz
    rw [mem_cellBox_iff] at hx
    rw [mem_oversampledBox_iff]
    intro r
    have hzr : (z r : ℕ) < G.cells r := (z r).isLt
    have habs := abs_le.mp (hz r)
    have hlo : G.knot r ⟨(j r : ℕ) - m, by omega⟩ ≤ G.knot r (z r).castSucc :=
      (G.knot_strictMono r).monotone (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
    have hhi : G.knot r (z r).succ ≤
        G.knot r ⟨min (G.cells r) ((j r : ℕ) + 1 + m), by omega⟩ :=
      (G.knot_strictMono r).monotone (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))
    exact ⟨hlo.trans_lt (hx r).1, (hx r).2.trans_le hhi⟩

/-- The cells indexed by `G.oversampledIndices j m` cover `G.oversampledBox j m` up to Lebesgue
measure zero. -/
theorem CartesianBoxGrid.volume_oversampledBox_diff_biUnion_cellBox_eq_zero
    (G : CartesianBoxGrid d a b) (j : G.CellIndex) (m : ℕ) :
    volume ((G.oversampledBox j m : Set (EuclideanSpace ℝ (Fin d))) \
      ⋃ z ∈ G.oversampledIndices j m, (G.cellBox z : Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine measure_mono_null ?_ G.volume_diff_iUnion_cellBox_eq_zero
  intro x hx
  refine ⟨G.oversampledBox_le_openBox j m hx.1, fun hmem ↦ ?_⟩
  obtain ⟨z, hxz⟩ := mem_iUnion.mp hmem
  by_cases hz : z ∈ G.oversampledIndices j m
  · exact hx.2 (mem_iUnion₂.mpr ⟨z, hz, hxz⟩)
  · exact (disjoint_coe_iff_disjoint_opens.mpr
      (G.disjoint_cellBox_oversampledBox_of_not_mem hz)).notMem_of_mem_left hxz hx.1

/-- Integral splitting over an oversampled coarse subdomain `K_{j,m}` into the sum over
`z ∈ Z_j`. -/
theorem CartesianBoxGrid.setIntegral_oversampledBox_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : CartesianBoxGrid d a b) (j : G.CellIndex) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f (G.oversampledBox j m) volume) :
    ∫ x in (G.oversampledBox j m : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∑ z ∈ G.oversampledIndices j m,
        ∫ x in (G.cellBox z : Set (EuclideanSpace ℝ (Fin d))), f x := by
  have hsub : (⋃ z ∈ G.oversampledIndices j m, (G.cellBox z : Set (EuclideanSpace ℝ (Fin d)))) ⊆
      (G.oversampledBox j m : Set (EuclideanSpace ℝ (Fin d))) :=
    iUnion₂_subset fun z hz ↦
      SetLike.coe_subset_coe.mpr ((G.cellBox_le_oversampledBox_iff j z m).mpr hz)
  have hae : (⋃ z ∈ G.oversampledIndices j m, (G.cellBox z : Set (EuclideanSpace ℝ (Fin d))))
      =ᵐ[volume] (G.oversampledBox j m : Set (EuclideanSpace ℝ (Fin d))) :=
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (fun x hx ↦ (hx.2 (hsub hx.1)).elim) (measure_empty (μ := volume)),
        G.volume_oversampledBox_diff_biUnion_cellBox_eq_zero j m⟩
  rw [setIntegral_congr_set hae.symm]
  exact integral_biUnion_finset (G.oversampledIndices j m)
    (fun z _ ↦ (G.cellBox z).isOpen.measurableSet)
    (fun z₁ _ z₂ _ hne ↦ disjoint_coe_iff_disjoint_opens.mpr (G.pairwise_disjoint_cellBox hne))
    (fun z hz ↦ hf.mono_set
      (SetLike.coe_subset_coe.mpr ((G.cellBox_le_oversampledBox_iff j z m).mpr hz)))

/-- Zero-extension from `G.oversampledBox j m` to `openBox a b` restricts to `0` on every cell
`z ∉ G.oversampledIndices j m`. -/
theorem CartesianBoxGrid.restrictL_cellBox_extendByZeroL_oversampledBox_eq_zero
    (G : CartesianBoxGrid d a b) {j z : G.CellIndex} {m : ℕ} (hz : z ∉ G.oversampledIndices j m)
    (u : TauCeti.W1p0 volume (G.oversampledBox j m) 2) :
    TauCeti.W1p.restrictL (G.cellBox_le_openBox z)
      (TauCeti.W1p0.extendByZeroL (G.oversampledBox_le_openBox j m) u :
        TauCeti.W1p volume (FiniteElement.openBox a b) 2) = 0 :=
  restrictL_extendByZeroL_eq_zero_of_disjoint (G.oversampledBox_le_openBox j m)
    (G.cellBox_le_openBox z) (G.disjoint_cellBox_oversampledBox_of_not_mem hz) u

/-- Zero-extension from `G.oversampledBox j m` to `openBox a b` restricts on every cell
`z ∈ G.oversampledIndices j m` to the direct local restriction from `G.oversampledBox j m`. -/
theorem CartesianBoxGrid.restrictL_cellBox_extendByZeroL_oversampledBox_of_mem
    (G : CartesianBoxGrid d a b) {j z : G.CellIndex} {m : ℕ} (hz : z ∈ G.oversampledIndices j m)
    (u : TauCeti.W1p0 volume (G.oversampledBox j m) 2) :
    TauCeti.W1p.restrictL (G.cellBox_le_openBox z)
      (TauCeti.W1p0.extendByZeroL (G.oversampledBox_le_openBox j m) u :
        TauCeti.W1p volume (FiniteElement.openBox a b) 2) =
      TauCeti.W1p.restrictL ((G.cellBox_le_oversampledBox_iff j z m).mpr hz)
        (u : TauCeti.W1p volume (G.oversampledBox j m) 2) := by
  have hle : G.cellBox z ≤ G.oversampledBox j m := (G.cellBox_le_oversampledBox_iff j z m).mpr hz
  exact (TauCeti.W1p.restrictL_restrictL (G.oversampledBox_le_openBox j m) hle _).symm.trans
    (congrArg (TauCeti.W1p.restrictL hle)
      (TauCeti.W1p0.restrictL_extendByZeroL (G.oversampledBox_le_openBox j m) u))

end GridAPI

end CartesianBoxGrid

/-! ### 3. Coordinate Polynomial Uniqueness on Open Hyperrectangles -/

/-- Two coordinate polynomials in `FiniteElement.coordPolySubmodule p` agreeing almost everywhere
on a nonempty hyperrectangle `openBox c₁ c₂` coincide everywhere on `ℝ^d`. -/
theorem eq_of_ae_eq_on_openBox_of_mem_coordPolySubmodule {d : ℕ} {c₁ c₂ : Fin d → ℝ}
    (hc : ∀ r : Fin d, c₁ r < c₂ r) {p : Fin d → ℕ} {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : q₁ ∈ FiniteElement.coordPolySubmodule p)
    (hq₂ : q₂ ∈ FiniteElement.coordPolySubmodule p)
    (hae : ∀ᵐ x ∂volume.restrict (FiniteElement.openBox c₁ c₂ : Set (EuclideanSpace ℝ (Fin d))),
      q₁ x = q₂ x) :
    q₁ = q₂ := by
  let Q₀ := FiniteElement.openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)
  let Q := FiniteElement.openBox c₁ c₂
  let qhat₁ : FiniteElement.coordPolySubmodule p :=
    ⟨fun x ↦ q₁ (FiniteElement.boxAffineMap c₁ c₂ x),
      FiniteElement.comp_boxAffineMap_mem_coordPolySubmodule c₁ c₂ hq₁⟩
  let qhat₂ : FiniteElement.coordPolySubmodule p :=
    ⟨fun x ↦ q₂ (FiniteElement.boxAffineMap c₁ c₂ x),
      FiniteElement.comp_boxAffineMap_mem_coordPolySubmodule c₁ c₂ hq₂⟩
  have hfun : (fun x ↦ FiniteElement.boxLinearEquiv hc x + WithLp.toLp 2 c₁) =
      FiniteElement.boxAffineMap c₁ c₂ :=
    funext fun x ↦ (FiniteElement.boxAffineMap_eq_boxLinearEquiv_add hc x).symm
  have hUV : (Q₀ : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ FiniteElement.boxLinearEquiv hc x + WithLp.toLp 2 c₁) ⁻¹'
        (Q : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hfun, FiniteElement.preimage_boxAffineMap_openBox hc]
  have hqmp := FiniteElement.qmp_affine_restrict (FiniteElement.boxLinearEquiv hc)
    (WithLp.toLp 2 c₁) hUV
  have hae₀ : (qhat₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d)))] qhat₂.1 :=
    (hqmp.ae hae).mono fun x hx ↦ by
      change q₁ (FiniteElement.boxAffineMap c₁ c₂ x) = q₂ (FiniteElement.boxAffineMap c₁ c₂ x)
      rw [← congrFun hfun x]; exact hx
  let b01 := FiniteElement.isBounded_openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)
  have hval : TauCeti.Wkp.value 0 (FiniteElement.polyToWkp Q₀ b01 0 qhat₁) =
      TauCeti.Wkp.value 0 (FiniteElement.polyToWkp Q₀ b01 0 qhat₂) :=
    Lp.ext ((FiniteElement.value_polyToWkp_ae Q₀ b01 0 qhat₁).trans
      (hae₀.trans (FiniteElement.value_polyToWkp_ae Q₀ b01 0 qhat₂).symm))
  have heq : qhat₁ = qhat₂ := FiniteElement.polyToWkp_value_injective_zero_one 0 p hval
  ext y
  have hy := congrFun (congrArg Subtype.val heq) (FiniteElement.boxAffineMapInv hc y)
  simpa only [qhat₁, qhat₂, FiniteElement.boxAffineMap_comp_boxAffineMapInv hc y] using hy

end Papers.arxiv_2205_11294
