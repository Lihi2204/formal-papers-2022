module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Computing Persistence
   Diagram Bundles", arXiv:2210.06424 (arXiv:2210.06424v2), https://arxiv.org/abs/2210.06424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.RUDecomposition
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundaryPairing
public import PaperLib.AlgebraicTopology.PersistentHomology.PairingBettiBridge
public import PaperLib.AlgebraicTopology.PersistentHomology.VineyardTransposition
public import Papers.arxiv_2210_06424.PiecewiseLinear
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Persistent Homology, Vineyards, and Piecewise-Linear Persistence Diagram Bundles

This module formalizes the foundational definitions and structural properties from Section 2 of
Abigail Hickok, *Computing Persistence Diagram Bundles* (`arXiv:2210.06424v2`), under standard
Lean axioms.

## Main declarations

* **Persistent homology and persistence diagrams** (`sec:PH`):
  `Papers.arxiv_2210_06424.SimplexIndexing`,
  `Papers.arxiv_2210_06424.IsCompatibleSimplexIndexing`,
  `Papers.arxiv_2210_06424.inducedSimplexIndexing`,
  `Papers.arxiv_2210_06424.birthDeathPairs`,
  `Papers.arxiv_2210_06424.unpairedBirthSimplices`,
  `Papers.arxiv_2210_06424.ExtendedPlane`,
  `Papers.arxiv_2210_06424.finiteDiagramMultiset`,
  `Papers.arxiv_2210_06424.essentialDiagramMultiset`,
  `Papers.arxiv_2210_06424.offDiagonalPersistenceDiagram`,
  `Papers.arxiv_2210_06424.persistenceDiagramSet`,
  `Papers.arxiv_2210_06424.templateDiagramMultiset`,
  `Papers.arxiv_2210_06424.templateDiagramSet`, and homological invariance across compatible
  simplex indexings (`offDiagonalPersistenceDiagram_eq_of_isCompatible`,
  `card_offDiagonal_eq_of_isCompatible`, `persistenceDiagramSet_eq_of_isCompatible`).
* **Vineyards** (`sec:vineyards`):
  `Papers.arxiv_2210_06424.OneParamFiltration`,
  `Papers.arxiv_2210_06424.inducedOneParamIndexing`,
  `Papers.arxiv_2210_06424.vineyardPointSet`,
  `Papers.arxiv_2210_06424.exists_eq_of_inducedOneParamIndexing_ne`,
  `Papers.arxiv_2210_06424.plEdgeInterp`, and
  `Papers.arxiv_2210_06424.plEdgeInterp_eq_iff`.
* **Persistence diagram bundles** (`sec:pd_bundle`):
  `Papers.arxiv_2210_06424.FiberedFiltration`,
  `Papers.arxiv_2210_06424.FiberedFiltration.totalSpace`,
  `Papers.arxiv_2210_06424.FiberedFiltration.TotalSpace`,
  `Papers.arxiv_2210_06424.FiberedFiltration.proj`,
  `Papers.arxiv_2210_06424.FiberedFiltration.continuous_proj`,
  `Papers.arxiv_2210_06424.ConstantFiberedFiltration`,
  `Papers.arxiv_2210_06424.pdBundleTotalSpace`,
  `Papers.arxiv_2210_06424.PDBundleTotalSpace`,
  `Papers.arxiv_2210_06424.pdBundleProj`,
  `Papers.arxiv_2210_06424.continuous_pdBundleProj`,
  `Papers.arxiv_2210_06424.PLFiberedFiltration`,
  `Papers.arxiv_2210_06424.PLFiberedFiltration.ofVertexValues`,
  `Papers.arxiv_2210_06424.inducedBundleIndexing`,
  `Papers.arxiv_2210_06424.bundlePairing`,
  `Papers.arxiv_2210_06424.bundleBirthDeathPairs`, and
  `Papers.arxiv_2210_06424.bundleUnpairedSimplices`.

## Source correspondence

* `arXiv:2210.06424v2`, `background.tex` L4–40: filtration functions, compatible and induced
  simplex indexings, $RU$-based birth--death simplex pairs, unpaired birth simplices, persistence
  diagrams in the extended plane, template evaluation, and independence of the compatible indexing.
* `arXiv:2210.06424v2`, `background.tex` L41–53: $1$-parameter
  filtrations, vineyards, transposition-time existence via the intermediate value theorem, and the
  piecewise-linear edge-interpolation crossing formula.
* `arXiv:2210.06424v2`, `background.tex` L55–94:
  fibered filtrations, persistence diagram bundle total spaces and continuous bundle projections,
  piecewise-linear fibered filtrations, vertexwise linear interpolation, and bundle simplex
  indexings and templates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_06424

open Set

/-! ### Section 2.1: Persistent homology and persistence diagrams -/

section PersistentHomology

variable {V : Type*}

/-- A simplex indexing of a finite abstract simplicial precomplex `K` is a bijection between its
faces and `Fin n`. -/
abbrev SimplexIndexing (K : PreAbstractSimplicialComplex V) (n : ℕ) :=
  K.faces ≃ Fin n

/-- A simplex indexing `idx` is compatible with a filtration function `f : Finset V → ℝ` if it
respects proper face inclusions and strict inequalities of filtration values. -/
def IsCompatibleSimplexIndexing (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    {n : ℕ} (idx : SimplexIndexing K n) : Prop :=
  K.IsFiltrationCompatibleIndexing f idx

theorem isCompatibleSimplexIndexing_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    {n : ℕ} (idx : SimplexIndexing K n) :
    IsCompatibleSimplexIndexing K f idx = K.IsFiltrationCompatibleIndexing f idx := by rfl

@[simp]
theorem isCompatibleSimplexIndexing_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {n : ℕ} {idx : SimplexIndexing K n} :
    IsCompatibleSimplexIndexing K f idx ↔
      K.IsFaceCompatibleIndexing idx ∧ ∀ ⦃τ σ : K.faces⦄, f τ.1 < f σ.1 → idx τ < idx σ :=
  K.isFiltrationCompatibleIndexing_iff

theorem IsCompatibleSimplexIndexing.isFaceCompatibleIndexing
    {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ} {n : ℕ}
    {idx : SimplexIndexing K n} (h : IsCompatibleSimplexIndexing K f idx) :
    K.IsFaceCompatibleIndexing idx :=
  PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.isFaceCompatibleIndexing h

theorem IsCompatibleSimplexIndexing.lt_of_ssubset {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {n : ℕ} {idx : SimplexIndexing K n}
    (h : IsCompatibleSimplexIndexing K f idx) {τ σ : K.faces} (hτσ : τ.1 ⊂ σ.1) :
    idx τ < idx σ :=
  h.isFaceCompatibleIndexing.lt_of_ssubset hτσ

theorem IsCompatibleSimplexIndexing.lt_of_val_lt {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {n : ℕ} {idx : SimplexIndexing K n}
    (h : IsCompatibleSimplexIndexing K f idx) {τ σ : K.faces} (hf : f τ.1 < f σ.1) :
    idx τ < idx σ :=
  PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.lt_of_weight_lt h hf

theorem IsCompatibleSimplexIndexing.le_of_lt {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {n : ℕ} {idx : SimplexIndexing K n}
    (h : IsCompatibleSimplexIndexing K f idx) {τ σ : K.faces} (hidx : idx τ < idx σ) :
    f τ.1 ≤ f σ.1 :=
  PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.le_of_lt h hidx

/-- The unique simplex indexing induced by a filtration function `f` and tie-breaking reference
indexing `idx₀`, ordering faces lexicographically by `(f σ, idx₀ σ)`. -/
noncomputable def inducedSimplexIndexing (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : SimplexIndexing K n) (f : Finset V → ℝ) : SimplexIndexing K n :=
  K.filtrationIndexing idx₀ f

theorem inducedSimplexIndexing_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : SimplexIndexing K n) (f : Finset V → ℝ) :
    inducedSimplexIndexing K idx₀ f = K.filtrationIndexing idx₀ f := by rfl

theorem inducedSimplexIndexing_lt_iff (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : SimplexIndexing K n) (f : Finset V → ℝ) {τ σ : K.faces} :
    inducedSimplexIndexing K idx₀ f τ < inducedSimplexIndexing K idx₀ f σ ↔
      f τ.1 < f σ.1 ∨ f τ.1 = f σ.1 ∧ idx₀ τ < idx₀ σ :=
  K.filtrationIndexing_lt_iff idx₀ f

theorem eq_inducedSimplexIndexing_of_lt_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx₀ idx : SimplexIndexing K n} {f : Finset V → ℝ}
    (h : ∀ τ σ : K.faces, idx τ < idx σ ↔ f τ.1 < f σ.1 ∨ f τ.1 = f σ.1 ∧ idx₀ τ < idx₀ σ) :
    idx = inducedSimplexIndexing K idx₀ f :=
  K.eq_filtrationIndexing_of_lt_iff h

theorem isCompatibleSimplexIndexing_inducedSimplexIndexing
    {K : PreAbstractSimplicialComplex V} {n : ℕ} {idx₀ : SimplexIndexing K n}
    {f : Finset V → ℝ} (h₀ : K.IsFaceCompatibleIndexing idx₀) (hf : K.IsFaceMonotone f) :
    IsCompatibleSimplexIndexing K f (inducedSimplexIndexing K idx₀ f) :=
  K.isFiltrationCompatibleIndexing_filtrationIndexing h₀ hf

/-- Every face-monotone filtration function on a finite complex admits a compatible simplex
indexing. -/
theorem exists_isCompatibleSimplexIndexing {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) :
    ∃ idx : SimplexIndexing K K.faces.ncard, IsCompatibleSimplexIndexing K f idx := by
  obtain ⟨idx₀, hidx₀⟩ := K.exists_isFaceCompatibleIndexing hK
  exact ⟨inducedSimplexIndexing K idx₀ f,
    isCompatibleSimplexIndexing_inducedSimplexIndexing hidx₀ hf⟩

/-- The finite set of `(birth, death)` simplex pairs `(σ_b, σ_d)` determined by the canonical
$RU$ persistence pairing of `K` under `idx`. -/
noncomputable def birthDeathPairs (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) : Finset (K.faces × K.faces) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ K.persistencePairing idx p.2 = some p.1).map
    (idx.symm.prodCongr idx.symm).toEmbedding

theorem birthDeathPairs_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) :
    birthDeathPairs K idx =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ K.persistencePairing idx p.2 = some p.1).map
        (idx.symm.prodCongr idx.symm).toEmbedding := by rfl

@[simp]
theorem mem_birthDeathPairs_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {p : K.faces × K.faces} :
    p ∈ birthDeathPairs K idx ↔ K.persistencePairing idx (idx p.2) = some (idx p.1) := by
  rw [birthDeathPairs_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨(idx p.1, idx p.2), by simp [h], by simp⟩⟩
  rintro ⟨⟨i, j⟩, hij, hp⟩
  have hpair : K.persistencePairing idx j = some i := (Finset.mem_filter.mp hij).2
  have h1 : idx.symm i = p.1 := congrArg Prod.fst hp
  have h2 : idx.symm j = p.2 := congrArg Prod.snd hp
  rw [← h1, ← h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hpair

/-- The finite set of unpaired birth simplices `σ_b`, which create essential homology classes that
never die. -/
noncomputable def unpairedBirthSimplices (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) : Finset K.faces :=
  (Finset.univ.filter fun i : Fin n ↦
    K.persistencePairing idx i = none ∧ ∀ j : Fin n, K.persistencePairing idx j ≠ some i).map
      idx.symm.toEmbedding

theorem unpairedBirthSimplices_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) :
    unpairedBirthSimplices K idx =
      (Finset.univ.filter fun i : Fin n ↦
        K.persistencePairing idx i = none ∧ ∀ j : Fin n, K.persistencePairing idx j ≠ some i).map
          idx.symm.toEmbedding := by rfl

@[simp]
theorem mem_unpairedBirthSimplices_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {σ : K.faces} :
    σ ∈ unpairedBirthSimplices K idx ↔
      K.persistencePairing idx (idx σ) = none ∧
        ∀ j : Fin n, K.persistencePairing idx j ≠ some (idx σ) := by
  rw [unpairedBirthSimplices_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨idx σ, by simp [h], by simp⟩⟩
  rintro ⟨i, hi, rfl⟩
  simpa using (Finset.mem_filter.mp hi).2

/-- Every `(birth, death)` simplex pair has consecutive simplex dimensions. -/
theorem card_snd_eq_card_fst_add_one_of_mem_birthDeathPairs
    {K : PreAbstractSimplicialComplex V} {n : ℕ} {idx : SimplexIndexing K n}
    {p : K.faces × K.faces} (hp : p ∈ birthDeathPairs K idx) :
    p.2.1.card = p.1.1.card + 1 := by
  have h := K.card_eq_card_add_one_of_persistencePairing_eq_some (mem_birthDeathPairs_iff.mp hp)
  simpa using h

/-- Under a face-compatible indexing, every birth simplex precedes its paired death simplex. -/
theorem idx_fst_lt_idx_snd_of_mem_birthDeathPairs {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} (hidx : K.IsFaceCompatibleIndexing idx)
    {p : K.faces × K.faces} (hp : p ∈ birthDeathPairs K idx) :
    idx p.1 < idx p.2 :=
  K.persistencePairing_lt hidx (mem_birthDeathPairs_iff.mp hp)

/-- Under a filtration-compatible indexing, the birth value never exceeds the death value. -/
theorem val_fst_le_val_snd_of_mem_birthDeathPairs {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {n : ℕ} {idx : SimplexIndexing K n}
    (hidx : IsCompatibleSimplexIndexing K f idx) {p : K.faces × K.faces}
    (hp : p ∈ birthDeathPairs K idx) :
    f p.1.1 ≤ f p.2.1 := by
  have h := K.weight_le_of_persistencePairing_eq_some hidx (mem_birthDeathPairs_iff.mp hp)
  simpa using h

/-- No paired birth simplex belongs to `unpairedBirthSimplices`. -/
theorem fst_notMem_unpairedBirthSimplices {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {p : K.faces × K.faces} (hp : p ∈ birthDeathPairs K idx) :
    p.1 ∉ unpairedBirthSimplices K idx := by
  intro hu
  exact (mem_unpairedBirthSimplices_iff.mp hu).2 (idx p.2) (mem_birthDeathPairs_iff.mp hp)

/-- No paired death simplex belongs to `unpairedBirthSimplices`. -/
theorem snd_notMem_unpairedBirthSimplices {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {p : K.faces × K.faces} (hp : p ∈ birthDeathPairs K idx) :
    p.2 ∉ unpairedBirthSimplices K idx := by
  intro hu
  have h1 := mem_birthDeathPairs_iff.mp hp
  have h2 := (mem_unpairedBirthSimplices_iff.mp hu).1
  rw [h2] at h1
  cases h1

/-- A paired birth simplex cannot simultaneously serve as a death simplex in any pair. -/
theorem not_mem_birthDeathPairs_of_fst_mem {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {σ₁ σ₂ σ₃ : K.faces}
    (h₁ : (σ₁, σ₂) ∈ birthDeathPairs K idx) : (σ₃, σ₁) ∉ birthDeathPairs K idx := by
  intro h₂
  have hnone := K.persistencePairing_eq_none_of_eq_some (mem_birthDeathPairs_iff.mp h₁)
  have hsome := mem_birthDeathPairs_iff.mp h₂
  rw [hnone] at hsome
  cases hsome

/-- The birth and death simplices of a pair are distinct. -/
theorem fst_ne_snd_of_mem_birthDeathPairs {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {p : K.faces × K.faces} (hp : p ∈ birthDeathPairs K idx) :
    p.1 ≠ p.2 := by
  rcases p with ⟨σ, τ⟩
  intro heq
  dsimp at heq
  subst heq
  exact not_mem_birthDeathPairs_of_fst_mem hp hp

/-- Each birth simplex is paired with at most one death simplex. -/
theorem eq_of_mem_birthDeathPairs_left {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {σ τ₁ τ₂ : K.faces}
    (h₁ : (σ, τ₁) ∈ birthDeathPairs K idx) (h₂ : (σ, τ₂) ∈ birthDeathPairs K idx) :
    τ₁ = τ₂ :=
  idx.injective (K.persistencePairing_injective_of_eq_some
    (mem_birthDeathPairs_iff.mp h₁) (mem_birthDeathPairs_iff.mp h₂))

/-- Each death simplex is paired with at most one birth simplex. -/
theorem eq_of_mem_birthDeathPairs_right {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {σ₁ σ₂ τ : K.faces}
    (h₁ : (σ₁, τ) ∈ birthDeathPairs K idx) (h₂ : (σ₂, τ) ∈ birthDeathPairs K idx) :
    σ₁ = σ₂ := by
  have h₁' : K.persistencePairing idx (idx τ) = some (idx σ₁) := mem_birthDeathPairs_iff.mp h₁
  have h₂' : K.persistencePairing idx (idx τ) = some (idx σ₂) := mem_birthDeathPairs_iff.mp h₂
  exact idx.injective (Option.some.inj (h₁'.symm.trans h₂'))

/-- The extended plane $\overline{\mathbb{R}}^2$ equipped with the canonical product topology
from the order topology on `EReal`. -/
abbrev ExtendedPlane := EReal × EReal

/-- Multiset of finite birth--death points `(f σ_b, f σ_d)` in degree `q`. -/
noncomputable def finiteDiagramMultiset (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) : Multiset ExtendedPlane :=
  ((birthDeathPairs K idx).filter fun p ↦ p.1.1.card = q + 1).val.map
    fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal))

theorem finiteDiagramMultiset_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    finiteDiagramMultiset K idx f q =
      ((birthDeathPairs K idx).filter fun p ↦ p.1.1.card = q + 1).val.map
        fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal)) := by rfl

/-- Multiset of essential persistence points `(f σ_b, ⊤)` in degree `q`. -/
noncomputable def essentialDiagramMultiset (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) : Multiset ExtendedPlane :=
  ((unpairedBirthSimplices K idx).filter fun σ ↦ σ.1.card = q + 1).val.map
    fun σ ↦ ((f σ.1 : EReal), (⊤ : EReal))

theorem essentialDiagramMultiset_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    essentialDiagramMultiset K idx f q =
      ((unpairedBirthSimplices K idx).filter fun σ ↦ σ.1.card = q + 1).val.map
        fun σ ↦ ((f σ.1 : EReal), (⊤ : EReal)) := by rfl

/-- Multiset of off-diagonal persistence points in degree `q`: strictly off-diagonal finite pairs
`(f σ_b, f σ_d)` with `f σ_b < f σ_d`, together with all essential pairs `(f σ_b, ⊤)`. -/
noncomputable def offDiagonalPersistenceDiagram (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) : Multiset ExtendedPlane :=
  ((birthDeathPairs K idx).filter fun p ↦ p.1.1.card = q + 1 ∧ f p.1.1 < f p.2.1).val.map
      (fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal))) +
    essentialDiagramMultiset K idx f q

theorem offDiagonalPersistenceDiagram_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    offDiagonalPersistenceDiagram K idx f q =
      ((birthDeathPairs K idx).filter fun p ↦ p.1.1.card = q + 1 ∧ f p.1.1 < f p.2.1).val.map
          (fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal))) +
        essentialDiagramMultiset K idx f q := by rfl

/-- The underlying set of the `q`th persistence diagram in the extended plane, consisting of all
finite and essential diagram points together with the diagonal `{(x, x) | x : EReal}`. -/
def persistenceDiagramSet (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) : Set ExtendedPlane :=
  {z : ExtendedPlane |
    z ∈ finiteDiagramMultiset K idx f q ∨ z ∈ essentialDiagramMultiset K idx f q ∨ z.1 = z.2}

theorem persistenceDiagramSet_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    persistenceDiagramSet K idx f q =
      {z : ExtendedPlane |
        z ∈ finiteDiagramMultiset K idx f q ∨
          z ∈ essentialDiagramMultiset K idx f q ∨ z.1 = z.2} := by rfl

@[simp]
theorem mem_persistenceDiagramSet_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : SimplexIndexing K n} {f : Finset V → ℝ} {q : ℕ} {z : ExtendedPlane} :
    z ∈ persistenceDiagramSet K idx f q ↔
      z ∈ finiteDiagramMultiset K idx f q ∨
        z ∈ essentialDiagramMultiset K idx f q ∨ z.1 = z.2 := by rfl

/-- Under a compatible indexing, membership in `persistenceDiagramSet` is equivalent to membership
in `offDiagonalPersistenceDiagram` or on the diagonal. -/
theorem mem_persistenceDiagramSet_iff_mem_offDiagonal {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {n : ℕ} {idx : SimplexIndexing K n}
    (hidx : IsCompatibleSimplexIndexing K f idx) {q : ℕ} {z : ExtendedPlane} :
    z ∈ persistenceDiagramSet K idx f q ↔
      z ∈ offDiagonalPersistenceDiagram K idx f q ∨ z.1 = z.2 := by
  simp only [mem_persistenceDiagramSet_iff, offDiagonalPersistenceDiagram_def,
    finiteDiagramMultiset_def, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter]
  constructor
  · rintro (⟨p, ⟨hp, hcard⟩, rfl⟩ | hess | hdiag)
    · rcases lt_or_eq_of_le (val_fst_le_val_snd_of_mem_birthDeathPairs hidx hp) with hlt | heq
      · exact Or.inl (Or.inl ⟨p, ⟨hp, hcard, hlt⟩, rfl⟩)
      · exact Or.inr (congrArg ((↑) : ℝ → EReal) heq)
    · exact Or.inl (Or.inr hess)
    · exact Or.inr hdiag
  · rintro ((⟨p, ⟨hp, hcard, _⟩, rfl⟩ | hess) | hdiag)
    · exact Or.inl ⟨p, ⟨hp, hcard⟩, rfl⟩
    · exact Or.inr (Or.inl hess)
    · exact Or.inr (Or.inr hdiag)

/-- Template evaluation of a list of `(birth, death)` simplex pairs and unpaired birth simplices
at a filtration function `f`, yielding a multiset of points in `ExtendedPlane`. -/
noncomputable def templateDiagramMultiset {K : PreAbstractSimplicialComplex V} (f : Finset V → ℝ)
    (pairs : Finset (K.faces × K.faces)) (unpaired : Finset K.faces) (q : ℕ) :
    Multiset ExtendedPlane :=
  ((pairs.filter fun p ↦ p.1.1.card = q + 1).val.map
      fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal))) +
    ((unpaired.filter fun σ ↦ σ.1.card = q + 1).val.map
      fun σ ↦ ((f σ.1 : EReal), (⊤ : EReal)))

theorem templateDiagramMultiset_def {K : PreAbstractSimplicialComplex V} (f : Finset V → ℝ)
    (pairs : Finset (K.faces × K.faces)) (unpaired : Finset K.faces) (q : ℕ) :
    templateDiagramMultiset f pairs unpaired q =
      ((pairs.filter fun p ↦ p.1.1.card = q + 1).val.map
          fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal))) +
        ((unpaired.filter fun σ ↦ σ.1.card = q + 1).val.map
          fun σ ↦ ((f σ.1 : EReal), (⊤ : EReal))) := by rfl

/-- Underlying set in `ExtendedPlane` obtained by evaluating a template `(pairs, unpaired)` at `f`
and adjoining the diagonal. -/
def templateDiagramSet {K : PreAbstractSimplicialComplex V} (f : Finset V → ℝ)
    (pairs : Finset (K.faces × K.faces)) (unpaired : Finset K.faces) (q : ℕ) :
    Set ExtendedPlane :=
  {z : ExtendedPlane | z ∈ templateDiagramMultiset f pairs unpaired q ∨ z.1 = z.2}

theorem templateDiagramSet_def {K : PreAbstractSimplicialComplex V} (f : Finset V → ℝ)
    (pairs : Finset (K.faces × K.faces)) (unpaired : Finset K.faces) (q : ℕ) :
    templateDiagramSet f pairs unpaired q =
      {z : ExtendedPlane | z ∈ templateDiagramMultiset f pairs unpaired q ∨ z.1 = z.2} := by rfl

@[simp]
theorem mem_templateDiagramSet_iff {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ}
    {pairs : Finset (K.faces × K.faces)} {unpaired : Finset K.faces} {q : ℕ}
    {z : ExtendedPlane} :
    z ∈ templateDiagramSet f pairs unpaired q ↔
      z ∈ templateDiagramMultiset f pairs unpaired q ∨ z.1 = z.2 := by rfl

/-- Evaluating the template `(birthDeathPairs K idx, unpairedBirthSimplices K idx)` yields the
sum of `finiteDiagramMultiset` and `essentialDiagramMultiset`. -/
theorem templateDiagramMultiset_eq (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    templateDiagramMultiset f (birthDeathPairs K idx) (unpairedBirthSimplices K idx) q =
      finiteDiagramMultiset K idx f q + essentialDiagramMultiset K idx f q := by
  rw [templateDiagramMultiset_def, finiteDiagramMultiset_def, essentialDiagramMultiset_def]

/-- Evaluating the template `(birthDeathPairs K idx, unpairedBirthSimplices K idx)` as a set
recovers `persistenceDiagramSet K idx f q`. -/
theorem templateDiagramSet_eq_persistenceDiagramSet (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) :
    templateDiagramSet f (birthDeathPairs K idx) (unpairedBirthSimplices K idx) q =
      persistenceDiagramSet K idx f q := by
  ext z
  simp [templateDiagramMultiset_eq, or_assoc]

/-! #### Homological invariance across compatible simplex indexings -/

private lemma count_map_finset_val {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (y : β) :
    Multiset.count y (s.val.map g) = (s.filter fun x ↦ g x = y).card := by
  rw [Multiset.count_map]
  change (Multiset.filter (fun x ↦ y = g x) s.val).card = _
  simp only [eq_comm (a := y), ← Finset.filter_val, Finset.card_def]

private lemma count_offDiagonal_finite {K : PreAbstractSimplicialComplex V} {n : ℕ}
    [DecidableEq ExtendedPlane] (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ)
    {a b : ℝ} (hab : a < b) :
    Multiset.count ((a : EReal), (b : EReal)) (offDiagonalPersistenceDiagram K idx f q) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        K.persistencePairing idx p.2 = some p.1 ∧
        (idx.symm p.1).1.card = q + 1 ∧
        f (idx.symm p.1).1 = a ∧ f (idx.symm p.2).1 = b).card := by
  rw [offDiagonalPersistenceDiagram_def, Multiset.count_add, essentialDiagramMultiset_def,
    count_map_finset_val, count_map_finset_val]
  have hess0 :
      ((unpairedBirthSimplices K idx).filter (fun σ ↦ σ.1.card = q + 1)).filter
        (fun σ ↦ ((f σ.1 : EReal), (⊤ : EReal)) = ((a : EReal), (b : EReal))) = ∅ := by
    ext σ
    simp
  rw [hess0, Finset.card_empty, add_zero]
  refine Finset.card_bij (fun p _ ↦ (idx p.1, idx p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_birthDeathPairs_iff, Prod.mk.injEq,
      EReal.coe_eq_coe_iff] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [hp.1.1, hp.1.2.1, hp.2.1, hp.2.2]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (idx.injective (congrArg Prod.fst h)) (idx.injective (congrArg Prod.snd h))
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpair, hcard, hfa, hfb⟩
    refine ⟨(idx.symm p.1, idx.symm p.2), ?_, by simp⟩
    simp [mem_birthDeathPairs_iff, hpair, hcard, hfa, hfb, hab]

private lemma count_offDiagonal_essential {K : PreAbstractSimplicialComplex V} {n : ℕ}
    [DecidableEq ExtendedPlane] (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ) (a : ℝ) :
    Multiset.count ((a : EReal), (⊤ : EReal)) (offDiagonalPersistenceDiagram K idx f q) =
      (Finset.univ.filter fun i : Fin n ↦
        (idx.symm i).1.card = q + 1 ∧
        K.persistencePairing idx i = none ∧
        f (idx.symm i).1 = a ∧
        ∀ j : Fin n, K.persistencePairing idx j ≠ some i).card := by
  rw [offDiagonalPersistenceDiagram_def, Multiset.count_add, essentialDiagramMultiset_def,
    count_map_finset_val, count_map_finset_val]
  have hfin0 :
      ((birthDeathPairs K idx).filter fun p ↦ p.1.1.card = q + 1 ∧ f p.1.1 < f p.2.1).filter
        (fun p ↦ ((f p.1.1 : EReal), (f p.2.1 : EReal)) = ((a : EReal), (⊤ : EReal))) = ∅ := by
    ext p
    simp [EReal.coe_ne_top]
  rw [hfin0, Finset.card_empty, zero_add]
  refine Finset.card_bij (fun σ _ ↦ idx σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, mem_unpairedBirthSimplices_iff, Prod.mk.injEq,
      EReal.coe_eq_coe_iff, and_true] at hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [hσ.1.1.1, hσ.1.1.2, hσ.1.2, hσ.2]
  · intro σ₁ _ σ₂ _ h
    exact idx.injective h
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hcard, hnone, hfa, hunp⟩
    refine ⟨idx.symm i, ?_, by simp⟩
    simp [mem_unpairedBirthSimplices_iff, hcard, hnone, hfa, hunp]

private lemma count_offDiagonal_eq_zero_of_not_canonical {K : PreAbstractSimplicialComplex V}
    {n : ℕ} [DecidableEq ExtendedPlane] (idx : SimplexIndexing K n) (f : Finset V → ℝ) (q : ℕ)
    {z : ExtendedPlane}
    (hz : (∀ a b : ℝ, a < b → z ≠ ((a : EReal), (b : EReal))) ∧
      ∀ a : ℝ, z ≠ ((a : EReal), (⊤ : EReal))) :
    Multiset.count z (offDiagonalPersistenceDiagram K idx f q) = 0 := by
  rw [Multiset.count_eq_zero, offDiagonalPersistenceDiagram_def, essentialDiagramMultiset_def,
    Multiset.mem_add]
  rintro (hfin | hess)
  · rcases Multiset.mem_map.mp hfin with ⟨p, hp, rfl⟩
    exact hz.1 (f p.1.1) (f p.2.1) (Finset.mem_filter.mp hp).2.2 rfl
  · rcases Multiset.mem_map.mp hess with ⟨σ, _, rfl⟩
    exact hz.2 (f σ.1) rfl

private lemma exists_critical_thresholds {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : SimplexIndexing K n) (f : Finset V → ℝ) :
    ∃ (m : ℕ) (r : Fin (m + 1) → ℝ),
      StrictMono r ∧ ∀ σ ∈ K, ∃ k : Fin m, f σ = r k.succ := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ f (idx.symm i).1)
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let r₀ : ℝ := if h : S.Nonempty then S.min' h - 1 else 0
  let r : Fin (S.card + 1) → ℝ := Fin.cases r₀ (fun k ↦ (eS k).1)
  refine ⟨S.card, r, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ k =>
        have hS : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (Fin.pos k).ne')
        have hmin : S.min' hS ≤ (eS k).1 := Finset.min'_le S _ (eS k).2
        change r₀ < (eS k).1
        simp only [r₀, hS, ↓reduceDIte]
        linarith
    | succ k₁ =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ k₂ =>
        change (eS k₁).1 < (eS k₂).1
        exact eS.strictMono (Fin.succ_lt_succ_iff.mp hij)
  · intro σ hσ
    have hmem : f σ ∈ S :=
      Finset.mem_image.mpr ⟨idx ⟨σ, hσ⟩, Finset.mem_univ _, by simp⟩
    refine ⟨eS.symm ⟨f σ, hmem⟩, ?_⟩
    change f σ = (eS (eS.symm ⟨f σ, hmem⟩)).1
    simp

/-- **Homological invariance of the off-diagonal persistence diagram.** For any two compatible
simplex indexings `idx₁, idx₂` of the same face-monotone filtration `f`, the multisets of
off-diagonal finite and essential persistence points coincide. -/
theorem offDiagonalPersistenceDiagram_eq_of_isCompatible
    {K : PreAbstractSimplicialComplex V} {f : Finset V → ℝ} (hf : K.IsFaceMonotone f)
    {n₁ n₂ : ℕ} {idx₁ : SimplexIndexing K n₁} {idx₂ : SimplexIndexing K n₂}
    (h₁ : IsCompatibleSimplexIndexing K f idx₁) (h₂ : IsCompatibleSimplexIndexing K f idx₂)
    (q : ℕ) :
    offDiagonalPersistenceDiagram K idx₁ f q = offDiagonalPersistenceDiagram K idx₂ f q := by
  classical
  obtain ⟨m, r, hr_mono, hr_cov⟩ := exists_critical_thresholds idx₁ f
  ext z
  rcases z with ⟨z₁, z₂⟩
  cases z₁ using EReal.rec with
  | bot =>
    rw [count_offDiagonal_eq_zero_of_not_canonical idx₁,
      count_offDiagonal_eq_zero_of_not_canonical idx₂] <;>
      exact ⟨fun _ _ _ h ↦ EReal.bot_ne_coe _ (congrArg Prod.fst h),
        fun _ h ↦ EReal.bot_ne_coe _ (congrArg Prod.fst h)⟩
  | top =>
    rw [count_offDiagonal_eq_zero_of_not_canonical idx₁,
      count_offDiagonal_eq_zero_of_not_canonical idx₂] <;>
      exact ⟨fun _ _ _ h ↦ EReal.top_ne_coe _ (congrArg Prod.fst h),
        fun _ h ↦ EReal.top_ne_coe _ (congrArg Prod.fst h)⟩
  | coe a =>
    cases z₂ using EReal.rec with
    | bot =>
      rw [count_offDiagonal_eq_zero_of_not_canonical idx₁,
        count_offDiagonal_eq_zero_of_not_canonical idx₂] <;>
        exact ⟨fun _ _ _ h ↦ EReal.bot_ne_coe _ (congrArg Prod.snd h),
          fun _ h ↦ (by simp : (⊥ : EReal) ≠ ⊤) (congrArg Prod.snd h)⟩
    | top =>
      rw [count_offDiagonal_essential idx₁, count_offDiagonal_essential idx₂]
      by_cases ha : ∃ u : Fin m, a = r u.succ
      · obtain ⟨u, rfl⟩ := ha
        rw [K.card_unpaired_critical_eq_persistentSimplicialBetti_sub hf h₁ hr_mono hr_cov q u,
          K.card_unpaired_critical_eq_persistentSimplicialBetti_sub hf h₂ hr_mono hr_cov q u]
      · have h0 : ∀ {n : ℕ} (idx : SimplexIndexing K n),
            (Finset.univ.filter fun i : Fin n ↦
              (idx.symm i).1.card = q + 1 ∧ K.persistencePairing idx i = none ∧
              f (idx.symm i).1 = a ∧ ∀ j : Fin n, K.persistencePairing idx j ≠ some i).card = 0 :=
          fun idx ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ by
            obtain ⟨k, hk⟩ := hr_cov (idx.symm i).1 (idx.symm i).2
            exact ha ⟨k, hi.2.2.1.symm.trans hk⟩)
        rw [h0 idx₁, h0 idx₂]
    | coe b =>
      by_cases hab : a < b
      · rw [count_offDiagonal_finite idx₁ f q hab, count_offDiagonal_finite idx₂ f q hab]
        by_cases hcov : (∃ u : Fin m, a = r u.succ) ∧ (∃ v : Fin m, b = r v.succ)
        · obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hcov
          have huv : u < v := Fin.succ_lt_succ_iff.mp (hr_mono.lt_iff_lt.mp hab)
          rw [K.card_paired_critical_eq_persistentSimplicialBetti_diff hf h₁ hr_mono hr_cov q huv,
            K.card_paired_critical_eq_persistentSimplicialBetti_diff hf h₂ hr_mono hr_cov q huv]
        · have h0 : ∀ {n : ℕ} (idx : SimplexIndexing K n),
              (Finset.univ.filter fun p : Fin n × Fin n ↦
                K.persistencePairing idx p.2 = some p.1 ∧ (idx.symm p.1).1.card = q + 1 ∧
                f (idx.symm p.1).1 = a ∧ f (idx.symm p.2).1 = b).card = 0 :=
            fun idx ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ by
              obtain ⟨k₁, hk₁⟩ := hr_cov (idx.symm p.1).1 (idx.symm p.1).2
              obtain ⟨k₂, hk₂⟩ := hr_cov (idx.symm p.2).1 (idx.symm p.2).2
              exact hcov ⟨⟨k₁, hp.2.2.1.symm.trans hk₁⟩, ⟨k₂, hp.2.2.2.symm.trans hk₂⟩⟩)
          rw [h0 idx₁, h0 idx₂]
      · rw [count_offDiagonal_eq_zero_of_not_canonical idx₁,
          count_offDiagonal_eq_zero_of_not_canonical idx₂] <;>
          exact ⟨fun a' b' hab' h ↦ by
            have ha' : a = a' := EReal.coe_eq_coe_iff.mp (congrArg Prod.fst h)
            have hb' : b = b' := EReal.coe_eq_coe_iff.mp (congrArg Prod.snd h)
            exact hab (ha' ▸ hb' ▸ hab'),
            fun _ h ↦ EReal.coe_ne_top _ (congrArg Prod.snd h)⟩

/-- The total number of off-diagonal persistence points is invariant across compatible simplex
indexings. -/
theorem card_offDiagonal_eq_of_isCompatible {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {n₁ n₂ : ℕ}
    {idx₁ : SimplexIndexing K n₁} {idx₂ : SimplexIndexing K n₂}
    (h₁ : IsCompatibleSimplexIndexing K f idx₁) (h₂ : IsCompatibleSimplexIndexing K f idx₂)
    (q : ℕ) :
    (offDiagonalPersistenceDiagram K idx₁ f q).card =
      (offDiagonalPersistenceDiagram K idx₂ f q).card :=
  congrArg Multiset.card (offDiagonalPersistenceDiagram_eq_of_isCompatible hf h₁ h₂ q)

/-- The persistence diagram set (including the diagonal) is invariant across compatible simplex
indexings. -/
theorem persistenceDiagramSet_eq_of_isCompatible {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {n₁ n₂ : ℕ}
    {idx₁ : SimplexIndexing K n₁} {idx₂ : SimplexIndexing K n₂}
    (h₁ : IsCompatibleSimplexIndexing K f idx₁) (h₂ : IsCompatibleSimplexIndexing K f idx₂)
    (q : ℕ) :
    persistenceDiagramSet K idx₁ f q = persistenceDiagramSet K idx₂ f q := by
  ext z
  rw [mem_persistenceDiagramSet_iff_mem_offDiagonal h₁,
    mem_persistenceDiagramSet_iff_mem_offDiagonal h₂,
    offDiagonalPersistenceDiagram_eq_of_isCompatible hf h₁ h₂ q]

end PersistentHomology

/-! ### Section 2.2: Vineyards and piecewise-linear edge interpolation -/

section Vineyards

variable {V : Type*}

/-- A $1$-parameter filtration function on a simplicial precomplex `K` over a real interval
`[t₀, t₁]`. -/
@[ext]
structure OneParamFiltration (K : PreAbstractSimplicialComplex V) (t₀ t₁ : ℝ) where
  /-- Filtration value assigned to each simplex `σ` at time `t`. -/
  val : Finset V → ℝ → ℝ
  /-- Face-monotonicity at every parameter `t ∈ [t₀, t₁]`. -/
  mono : ∀ t ∈ Set.Icc t₀ t₁, K.IsFaceMonotone (fun σ ↦ val σ t)

/-- Induced compatible simplex indexing at time `t` for a $1$-parameter filtration `F`. -/
noncomputable def inducedOneParamIndexing {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : OneParamFiltration K t₀ t₁) (t : ℝ) :
    SimplexIndexing K n :=
  inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ t)

theorem inducedOneParamIndexing_def {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : OneParamFiltration K t₀ t₁) :
    inducedOneParamIndexing idx₀ F =
      fun t ↦ inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ t) := by rfl

theorem inducedOneParamIndexing_apply {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : OneParamFiltration K t₀ t₁) (t : ℝ) :
    inducedOneParamIndexing idx₀ F t = inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ t) := by rfl

theorem isCompatibleSimplexIndexing_inducedOneParamIndexing {K : PreAbstractSimplicialComplex V}
    {t₀ t₁ : ℝ} {n : ℕ} {idx₀ : SimplexIndexing K n} (h₀ : K.IsFaceCompatibleIndexing idx₀)
    (F : OneParamFiltration K t₀ t₁) {t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    IsCompatibleSimplexIndexing K (fun σ ↦ F.val σ t) (inducedOneParamIndexing idx₀ F t) :=
  isCompatibleSimplexIndexing_inducedSimplexIndexing h₀ (F.mono t ht)

/-- The point set of a vineyard in $\overline{\mathbb{R}}^2 \times [t_0, t_1]$. -/
def vineyardPointSet {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : OneParamFiltration K t₀ t₁) (q : ℕ) :
    Set (ExtendedPlane × ℝ) :=
  {x | x.2 ∈ Set.Icc t₀ t₁ ∧
    x.1 ∈ persistenceDiagramSet K (inducedOneParamIndexing idx₀ F x.2)
      (fun σ ↦ F.val σ x.2) q}

theorem vineyardPointSet_def {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : OneParamFiltration K t₀ t₁) (q : ℕ) :
    vineyardPointSet idx₀ F q =
      {x | x.2 ∈ Set.Icc t₀ t₁ ∧
        x.1 ∈ persistenceDiagramSet K (inducedOneParamIndexing idx₀ F x.2)
          (fun σ ↦ F.val σ x.2) q} := by rfl

@[simp]
theorem mem_vineyardPointSet_iff {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ} {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : OneParamFiltration K t₀ t₁} {q : ℕ}
    {x : ExtendedPlane × ℝ} :
    x ∈ vineyardPointSet idx₀ F q ↔
      x.2 ∈ Set.Icc t₀ t₁ ∧
        x.1 ∈ persistenceDiagramSet K (inducedOneParamIndexing idx₀ F x.2)
          (fun σ ↦ F.val σ x.2) q := by rfl

private lemma equiv_fin_eq_of_lt_iff {α : Type*} {n : ℕ} {e₁ e₂ : α ≃ Fin n}
    (h : ∀ x y : α, e₁ x < e₁ y ↔ e₂ x < e₂ y) : e₁ = e₂ := by
  ext x
  have hcard : ∀ (e : α ≃ Fin n) (a : α),
      (Finset.univ.filter fun j : Fin n ↦ j < e a).card = (e a).1 := fun e a ↦ by
    have heq : Finset.univ.filter (fun j : Fin n ↦ j < e a) = Finset.Iio (e a) := by
      ext j; simp
    rw [heq, Fin.card_Iio]
  rw [← hcard e₁ x, ← hcard e₂ x]
  refine Finset.card_bij (fun j _ ↦ e₂ (e₁.symm j)) ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hjlt : e₁ (e₁.symm j) < e₁ x := by simpa using (Finset.mem_filter.mp hj).2
    exact (h (e₁.symm j) x).mp hjlt
  · intro j₁ _ j₂ _ heq
    exact e₁.symm.injective (e₂.injective heq)
  · intro j hj
    refine ⟨e₁ (e₂.symm j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have hjlt : e₂ (e₂.symm j) < e₂ x := by simpa using (Finset.mem_filter.mp hj).2
    exact (h (e₂.symm j) x).mpr hjlt

/-- If a continuous $1$-parameter filtration changes its induced simplex indexing between two
times `s, t ∈ [t₀, t₁]`, then there exist distinct simplices `σ, τ ∈ K` whose filtration values
coincide at some intermediate time `t_* ∈ Set.uIcc s t`. -/
theorem exists_eq_of_inducedOneParamIndexing_ne {K : PreAbstractSimplicialComplex V} {t₀ t₁ : ℝ}
    {n : ℕ} {idx₀ : SimplexIndexing K n} {F : OneParamFiltration K t₀ t₁}
    (hcont : ∀ σ ∈ K, ContinuousOn (F.val σ) (Set.Icc t₀ t₁)) {s t : ℝ}
    (hs : s ∈ Set.Icc t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hne : inducedOneParamIndexing idx₀ F s ≠ inducedOneParamIndexing idx₀ F t) :
    ∃ σ τ : K.faces, σ ≠ τ ∧ ∃ t' ∈ Set.uIcc s t, F.val σ.1 t' = F.val τ.1 t' := by
  have hflip : ∃ σ τ : K.faces,
      inducedOneParamIndexing idx₀ F s σ < inducedOneParamIndexing idx₀ F s τ ∧
        inducedOneParamIndexing idx₀ F t τ < inducedOneParamIndexing idx₀ F t σ := by
    by_contra hno
    apply hne
    refine equiv_fin_eq_of_lt_iff fun σ τ ↦ ?_
    constructor
    · intro hlt
      have hne_st : σ ≠ τ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
      rcases lt_or_gt_of_ne (fun h ↦ hne_st ((inducedOneParamIndexing idx₀ F t).injective h)) with
        h | h
      · exact h
      · exact absurd ⟨σ, τ, hlt, h⟩ hno
    · intro hlt
      have hne_st : σ ≠ τ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
      rcases lt_or_gt_of_ne (fun h ↦ hne_st ((inducedOneParamIndexing idx₀ F s).injective h)) with
        h | h
      · exact h
      · exact absurd ⟨τ, σ, h, hlt⟩ hno
  obtain ⟨σ, τ, hs_lt, ht_lt⟩ := hflip
  have hστ : σ ≠ τ := fun heq ↦ lt_irrefl _ (heq ▸ hs_lt)
  have hle_s : F.val σ.1 s ≤ F.val τ.1 s := by
    rcases (inducedSimplexIndexing_lt_iff K idx₀ _).mp hs_lt with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hle_t : F.val τ.1 t ≤ F.val σ.1 t := by
    rcases (inducedSimplexIndexing_lt_iff K idx₀ _).mp ht_lt with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  let g : ℝ → ℝ := fun u ↦ F.val σ.1 u - F.val τ.1 u
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    (hcont σ.1 σ.2).sub (hcont τ.1 τ.2)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g s) (g t) := ⟨sub_nonpos.mpr hle_s, sub_nonneg.mpr hle_t⟩
  rcases le_total s t with hst | hts
  · have hsub : Set.Icc s t ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc hs.1 ht.2
    obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hst (hg_cont.mono hsub) h0_mem
    exact ⟨σ, τ, hστ, t', Set.Icc_subset_uIcc ht', sub_eq_zero.mp hgt'⟩
  · have hsub : Set.Icc t s ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc ht.1 hs.2
    obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc' hts (hg_cont.mono hsub) h0_mem
    exact ⟨σ, τ, hστ, t', Set.Icc_subset_uIcc' ht', sub_eq_zero.mp hgt'⟩

/-- Linear interpolation on `[t₀, t₁]` between endpoint values `y₀` and `y₁` for piecewise-linear
vineyards. -/
noncomputable def plEdgeInterp (t₀ t₁ y₀ y₁ t : ℝ) : ℝ :=
  ((y₁ - y₀) / (t₁ - t₀)) * (t - t₀) + y₀

theorem plEdgeInterp_def (t₀ t₁ y₀ y₁ : ℝ) :
    plEdgeInterp t₀ t₁ y₀ y₁ = fun t ↦ ((y₁ - y₀) / (t₁ - t₀)) * (t - t₀) + y₀ := by rfl

theorem plEdgeInterp_apply (t₀ t₁ y₀ y₁ t : ℝ) :
    plEdgeInterp t₀ t₁ y₀ y₁ t = ((y₁ - y₀) / (t₁ - t₀)) * (t - t₀) + y₀ := by rfl

@[simp]
theorem plEdgeInterp_left (t₀ t₁ y₀ y₁ : ℝ) : plEdgeInterp t₀ t₁ y₀ y₁ t₀ = y₀ := by
  simp [plEdgeInterp_apply]

theorem plEdgeInterp_right {t₀ t₁ : ℝ} (h : t₀ ≠ t₁) (y₀ y₁ : ℝ) :
    plEdgeInterp t₀ t₁ y₀ y₁ t₁ = y₁ := by
  rw [plEdgeInterp_apply, div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem continuous_plEdgeInterp (t₀ t₁ y₀ y₁ : ℝ) : Continuous (plEdgeInterp t₀ t₁ y₀ y₁) := by
  rw [plEdgeInterp_def]
  fun_prop

/-- Under a strict sign change `(y₀ - z₀) * (y₁ - z₁) < 0` on `t₀ < t₁`, the explicit crossing
formula lies strictly in the open interval `(t₀, t₁)`. -/
theorem plEdgeInterp_crossing_mem_Ioo {t₀ t₁ y₀ y₁ z₀ z₁ : ℝ} (ht : t₀ < t₁)
    (hcross : (y₀ - z₀) * (y₁ - z₁) < 0) :
    t₀ + (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) * (t₁ - t₀) ∈ Set.Ioo t₀ t₁ := by
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hs : 0 < (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) ∧
      (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) < 1 := by
    rcases mul_neg_iff.mp hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hnum : z₀ - y₀ < 0 := by linarith
      have hden : (y₁ - y₀) - (z₁ - z₀) < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg hnum hden,
        (div_lt_one_of_neg hden).mpr (by linarith)⟩
    · have hnum : 0 < z₀ - y₀ := by linarith
      have hden : 0 < (y₁ - y₀) - (z₁ - z₀) := by linarith
      exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩
  refine ⟨by nlinarith, by nlinarith⟩

/-- Exact crossing-time characterization for two linearly interpolated vineyard curves on
`t₀ < t₁` undergoing a strict sign change. -/
theorem plEdgeInterp_eq_iff {t₀ t₁ y₀ y₁ z₀ z₁ t : ℝ} (ht : t₀ < t₁)
    (hcross : (y₀ - z₀) * (y₁ - z₁) < 0) :
    plEdgeInterp t₀ t₁ y₀ y₁ t = plEdgeInterp t₀ t₁ z₀ z₁ t ↔
      t = t₀ + (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) * (t₁ - t₀) := by
  have hdt : t₁ - t₀ ≠ 0 := (sub_pos.mpr ht).ne'
  have hden : (y₁ - y₀) - (z₁ - z₀) ≠ 0 := by
    rcases mul_neg_iff.mp hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  simp only [plEdgeInterp_apply]
  constructor
  · intro heq
    have hmul : ((y₁ - y₀) - (z₁ - z₀)) * (t - t₀) = (z₀ - y₀) * (t₁ - t₀) := by
      have h1 : (((y₁ - y₀) - (z₁ - z₀)) / (t₁ - t₀)) * (t - t₀) = z₀ - y₀ := by
        rw [sub_div, sub_mul]
        linarith
      calc
        ((y₁ - y₀) - (z₁ - z₀)) * (t - t₀)
            = (((y₁ - y₀) - (z₁ - z₀)) / (t₁ - t₀)) * (t - t₀) * (t₁ - t₀) := by
                field_simp [hdt]
        _ = (z₀ - y₀) * (t₁ - t₀) := by rw [h1]
    have hsub : t - t₀ = (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) * (t₁ - t₀) := by
      field_simp [hden]
      linarith
    linarith
  · intro heq
    subst heq
    field_simp [hdt, hden]
    ring

/-- Existence and uniqueness of the open-interval crossing time for two linearly interpolated
vineyard curves undergoing a strict sign change. -/
theorem existsUnique_plEdgeInterp_eq {t₀ t₁ y₀ y₁ z₀ z₁ : ℝ} (ht : t₀ < t₁)
    (hcross : (y₀ - z₀) * (y₁ - z₁) < 0) :
    ∃! t ∈ Set.Ioo t₀ t₁, plEdgeInterp t₀ t₁ y₀ y₁ t = plEdgeInterp t₀ t₁ z₀ z₁ t := by
  refine ⟨t₀ + (z₀ - y₀) / ((y₁ - y₀) - (z₁ - z₀)) * (t₁ - t₀),
    ⟨plEdgeInterp_crossing_mem_Ioo ht hcross, (plEdgeInterp_eq_iff ht hcross).mpr rfl⟩, ?_⟩
  rintro t ⟨_, heq⟩
  exact (plEdgeInterp_eq_iff ht hcross).mp heq

end Vineyards

/-! ### Section 2.3: Persistence diagram bundles and piecewise-linear fibered filtrations -/

section PDBundles

/-- A fibered filtration function parameterized by a topological base space `B`, assigning a
simplicial precomplex `complex p` and a face-monotone filtration `val p` to each point `p : B`. -/
structure FiberedFiltration (B : Type*) [TopologicalSpace B] (V : Type*) where
  /-- Simplicial complex over each base point `p : B`. -/
  complex : B → PreAbstractSimplicialComplex V
  /-- Real-valued filtration function over each base point `p : B`. -/
  val : B → Finset V → ℝ
  /-- Face-monotonicity of each fiber filtration. -/
  mono : ∀ p : B, (complex p).IsFaceMonotone (val p)

/-- A fibered filtration whose underlying simplicial complex is constant (`K^p ≡ K`) over the
topological base space `B`. -/
@[ext]
structure ConstantFiberedFiltration {V : Type*} (K : PreAbstractSimplicialComplex V)
    (B : Type*) [TopologicalSpace B] where
  /-- Filtration function `f_p : Finset V → ℝ` at each base point `p : B`. -/
  val : B → Finset V → ℝ
  /-- Face-monotonicity of `val p` on `K` for every `p : B`. -/
  mono : ∀ p : B, K.IsFaceMonotone (val p)

/-- View a `ConstantFiberedFiltration K B` as a general `FiberedFiltration B V` with constant
complex `K`. -/
def ConstantFiberedFiltration.toFiberedFiltration {V B : Type*} [TopologicalSpace B]
    {K : PreAbstractSimplicialComplex V} (F : ConstantFiberedFiltration K B) :
    FiberedFiltration B V where
  complex _ := K
  val := F.val
  mono := F.mono

/-- The `q`th total space $E = \{(p, z) \mid z \in \mathrm{PD}_q(f_p),\, p \in B\}$ of a general
(possibly fiber-varying) `FiberedFiltration B V` as a subset of `B × ExtendedPlane`. -/
def FiberedFiltration.totalSpace {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) : Set (B × ExtendedPlane) :=
  {x | ∃ (n : ℕ) (idx : SimplexIndexing (F.complex x.1) n),
    IsCompatibleSimplexIndexing (F.complex x.1) (F.val x.1) idx ∧
      x.2 ∈ persistenceDiagramSet (F.complex x.1) idx (F.val x.1) q}

theorem FiberedFiltration.totalSpace_def {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) :
    F.totalSpace q =
      {x | ∃ (n : ℕ) (idx : SimplexIndexing (F.complex x.1) n),
        IsCompatibleSimplexIndexing (F.complex x.1) (F.val x.1) idx ∧
          x.2 ∈ persistenceDiagramSet (F.complex x.1) idx (F.val x.1) q} := by rfl

/-- Under any compatible simplex indexing `idx` on the fiber `F.complex p`, `(p, z)` lies in
`F.totalSpace q` if and only if `z ∈ persistenceDiagramSet (F.complex p) idx (F.val p) q`. -/
theorem FiberedFiltration.mem_totalSpace_iff_of_isCompatible {B V : Type*} [TopologicalSpace B]
    {F : FiberedFiltration B V} {p : B} {n : ℕ} {idx : SimplexIndexing (F.complex p) n}
    (hidx : IsCompatibleSimplexIndexing (F.complex p) (F.val p) idx) {q : ℕ}
    {z : ExtendedPlane} :
    (p, z) ∈ F.totalSpace q ↔ z ∈ persistenceDiagramSet (F.complex p) idx (F.val p) q := by
  refine ⟨fun ⟨n', idx', hidx', hz⟩ ↦ ?_, fun hz ↦ ⟨n, idx, hidx, hz⟩⟩
  rwa [persistenceDiagramSet_eq_of_isCompatible (F.mono p) hidx hidx' q]

/-- Subspace-topologized `q`th total space of a general `FiberedFiltration B V`. -/
abbrev FiberedFiltration.TotalSpace {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) :=
  {x : B × ExtendedPlane // x ∈ F.totalSpace q}

/-- Bundle projection $\pi : E \to B$ of a general `FiberedFiltration B V`. -/
def FiberedFiltration.proj {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) : F.TotalSpace q → B :=
  fun x ↦ x.1.1

theorem FiberedFiltration.proj_def {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) : F.proj q = fun x ↦ x.1.1 := by rfl

@[simp]
theorem FiberedFiltration.proj_apply {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) (x : F.TotalSpace q) :
    F.proj q x = x.1.1 := by rfl

/-- Continuity of the bundle projection $\pi : E \to B$ for any `FiberedFiltration B V`. -/
theorem FiberedFiltration.continuous_proj {B V : Type*} [TopologicalSpace B]
    (F : FiberedFiltration B V) (q : ℕ) : Continuous (F.proj q) :=
  continuous_fst.comp continuous_subtype_val

/-- The total space of the `q`th persistence diagram bundle as a subset of `B × ExtendedPlane`. -/
def pdBundleTotalSpace {V B : Type*} [TopologicalSpace B] (K : PreAbstractSimplicialComplex V)
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : ConstantFiberedFiltration K B) (q : ℕ) :
    Set (B × ExtendedPlane) :=
  {x | x.2 ∈ persistenceDiagramSet K (inducedSimplexIndexing K idx₀ (F.val x.1)) (F.val x.1) q}

/-- For a constant-complex filtration and any face-compatible reference indexing `idx₀`,
`F.toFiberedFiltration.totalSpace q` coincides with `pdBundleTotalSpace K idx₀ F q`. -/
theorem ConstantFiberedFiltration.toFiberedFiltration_totalSpace_eq {V B : Type*}
    [TopologicalSpace B] {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx₀ : SimplexIndexing K n} (h₀ : K.IsFaceCompatibleIndexing idx₀)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :
    F.toFiberedFiltration.totalSpace q = pdBundleTotalSpace K idx₀ F q := by
  ext ⟨p, z⟩
  exact FiberedFiltration.mem_totalSpace_iff_of_isCompatible
    (F := F.toFiberedFiltration)
    (isCompatibleSimplexIndexing_inducedSimplexIndexing h₀ (F.mono p))

theorem pdBundleTotalSpace_def {V B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :
    pdBundleTotalSpace K idx₀ F q =
      {x | x.2 ∈ persistenceDiagramSet K (inducedSimplexIndexing K idx₀ (F.val x.1))
        (F.val x.1) q} := by rfl

@[simp]
theorem mem_pdBundleTotalSpace_iff {V B : Type*} [TopologicalSpace B]
    {K : PreAbstractSimplicialComplex V} {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : ConstantFiberedFiltration K B} {q : ℕ} {x : B × ExtendedPlane} :
    x ∈ pdBundleTotalSpace K idx₀ F q ↔
      x.2 ∈ persistenceDiagramSet K (inducedSimplexIndexing K idx₀ (F.val x.1))
        (F.val x.1) q := by rfl

/-- The persistence diagram bundle total space is independent of the choice of face-compatible
reference simplex indexing. -/
theorem pdBundleTotalSpace_eq_of_isFaceCompatible {V B : Type*} [TopologicalSpace B]
    {K : PreAbstractSimplicialComplex V} {n₁ n₂ : ℕ}
    {idx₁ : SimplexIndexing K n₁} {idx₂ : SimplexIndexing K n₂}
    (h₁ : K.IsFaceCompatibleIndexing idx₁) (h₂ : K.IsFaceCompatibleIndexing idx₂)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :
    pdBundleTotalSpace K idx₁ F q = pdBundleTotalSpace K idx₂ F q := by
  ext ⟨p, z⟩
  simp only [mem_pdBundleTotalSpace_iff]
  rw [persistenceDiagramSet_eq_of_isCompatible (F.mono p)
    (isCompatibleSimplexIndexing_inducedSimplexIndexing h₁ (F.mono p))
    (isCompatibleSimplexIndexing_inducedSimplexIndexing h₂ (F.mono p)) q]

/-- The `q`th persistence diagram bundle total space equipped with the canonical subspace topology
inherited from `B × ExtendedPlane`. -/
abbrev PDBundleTotalSpace {V B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :=
  {x : B × ExtendedPlane // x ∈ pdBundleTotalSpace K idx₀ F q}

/-- The bundle projection $\pi : E \to B$ of the `q`th persistence diagram bundle. -/
def pdBundleProj {V B : Type*} [TopologicalSpace B] (K : PreAbstractSimplicialComplex V)
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : ConstantFiberedFiltration K B) (q : ℕ) :
    PDBundleTotalSpace K idx₀ F q → B :=
  fun x ↦ x.1.1

theorem pdBundleProj_def {V B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :
    pdBundleProj K idx₀ F q = fun x ↦ x.1.1 := by rfl

@[simp]
theorem pdBundleProj_apply {V B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : ConstantFiberedFiltration K B) (q : ℕ) (x : PDBundleTotalSpace K idx₀ F q) :
    pdBundleProj K idx₀ F q x = x.1.1 := by rfl

/-- The persistence diagram bundle projection $\pi : E \to B$ is continuous. -/
theorem continuous_pdBundleProj {V B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : ConstantFiberedFiltration K B) (q : ℕ) :
    Continuous (pdBundleProj K idx₀ F q) :=
  continuous_fst.comp continuous_subtype_val

/-- A piecewise-linear fibered filtration on a constant simplicial complex `K` over the geometric
realization `B.Realization` of an abstract simplicial complex `B`. -/
@[ext]
structure PLFiberedFiltration {V W : Type*} (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) where
  /-- Filtration value `f(σ, p)` for each simplex `σ` and base point `p : B.Realization`. -/
  val : Finset V → B.Realization → ℝ
  /-- Face-monotonicity on `K` at every base point `p : B.Realization`. -/
  mono : ∀ p : B.Realization, K.IsFaceMonotone (fun σ ↦ val σ p)
  /-- Piecewise linearity of `p ↦ f(σ, p)` on `B.Realization` for every simplex `σ ∈ K`. -/
  piecewiseLinear : ∀ σ ∈ K, IsSimplicialPiecewiseLinear B (val σ)

/-- View a `PLFiberedFiltration K B` as a `ConstantFiberedFiltration K B.Realization`. -/
def PLFiberedFiltration.toConstantFiberedFiltration {V W : Type*}
    {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    (F : PLFiberedFiltration K B) : ConstantFiberedFiltration K B.Realization where
  val p σ := F.val σ p
  mono := F.mono

/-- Pointwise filtration value of `F.toConstantFiberedFiltration`. -/
theorem PLFiberedFiltration.toConstantFiberedFiltration_val {V W : Type*}
    {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    F.toConstantFiberedFiltration.val p = fun σ ↦ F.val σ p := by rfl

/-- Every simplex filtration function `p ↦ F.val σ p` in a `PLFiberedFiltration` is continuous on
`B.Realization`. -/
theorem PLFiberedFiltration.continuous_val {V W : Type*} {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} (F : PLFiberedFiltration K B) {σ : Finset V} (hσ : σ ∈ K) :
    Continuous (F.val σ) :=
  (F.piecewiseLinear σ hσ).continuous

/-- Barycentric linear interpolation of vertex-indexed filtration functions `vval : W → Finset V →
ℝ` yields a `PLFiberedFiltration K B`, preserving face-monotonicity everywhere on
`B.Realization`. -/
noncomputable def PLFiberedFiltration.ofVertexValues {V W : Type*}
    (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (vval : W → Finset V → ℝ) (hv : ∀ w : W, K.IsFaceMonotone (vval w)) :
    PLFiberedFiltration K B where
  val σ p := barycentricExtend B (fun w ↦ vval w σ) p
  mono p := by
    rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
    intro σ τ hσ hτne hτσ
    simp only [barycentricExtend_apply, Finsupp.sum]
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_
      (AbstractSimplicialComplex.Realization.nonneg B p w)
    exact (PreAbstractSimplicialComplex.isFaceMonotone_iff.mp (hv w)) hσ hτne hτσ
  piecewiseLinear σ _ := IsSimplicialPiecewiseLinear.of_barycentricExtend B _

@[simp]
theorem PLFiberedFiltration.ofVertexValues_val {V W : Type*}
    (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (vval : W → Finset V → ℝ) (hv : ∀ w : W, K.IsFaceMonotone (vval w))
    (σ : Finset V) (p : B.Realization) :
    (PLFiberedFiltration.ofVertexValues K B vval hv).val σ p =
      barycentricExtend B (fun w ↦ vval w σ) p := by rfl

theorem PLFiberedFiltration.ofVertexValues_val_vertex {V W : Type*}
    (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (vval : W → Finset V → ℝ) (hv : ∀ w : W, K.IsFaceMonotone (vval w))
    (σ : Finset V) (w : W) :
    (PLFiberedFiltration.ofVertexValues K B vval hv).val σ (B.vertex w) = vval w σ := by
  simp [PLFiberedFiltration.ofVertexValues_val]

/-- Induced simplex indexing $\mathrm{idx}_f(\cdot, p)$ at a base point `p : B.Realization` of a
piecewise-linear fibered filtration `F`. -/
noncomputable def inducedBundleIndexing {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) : SimplexIndexing K n :=
  inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ p)

theorem inducedBundleIndexing_def {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) :
    inducedBundleIndexing K idx₀ F =
      fun p ↦ inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ p) := by rfl

theorem inducedBundleIndexing_apply {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    inducedBundleIndexing K idx₀ F p =
      inducedSimplexIndexing K idx₀ (fun σ ↦ F.val σ p) := by rfl

theorem isCompatibleSimplexIndexing_inducedBundleIndexing {V W : Type*}
    {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W} {n : ℕ}
    {idx₀ : SimplexIndexing K n} (h₀ : K.IsFaceCompatibleIndexing idx₀)
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    IsCompatibleSimplexIndexing K (fun σ ↦ F.val σ p) (inducedBundleIndexing K idx₀ F p) :=
  isCompatibleSimplexIndexing_inducedSimplexIndexing h₀ (F.mono p)

/-- Canonical $RU$ persistence pairing over a base point `p : B.Realization`. -/
noncomputable def bundlePairing {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) : Fin n → Option (Fin n) :=
  K.persistencePairing (inducedBundleIndexing K idx₀ F p)

theorem bundlePairing_def {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) :
    bundlePairing K idx₀ F = fun p ↦ K.persistencePairing (inducedBundleIndexing K idx₀ F p) := by
  rfl

theorem bundlePairing_apply {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    bundlePairing K idx₀ F p = K.persistencePairing (inducedBundleIndexing K idx₀ F p) := by rfl

/-- The `(birth, death)` simplex pair template at a base point `p : B.Realization`. -/
noncomputable def bundleBirthDeathPairs {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) : Finset (K.faces × K.faces) :=
  birthDeathPairs K (inducedBundleIndexing K idx₀ F p)

theorem bundleBirthDeathPairs_def {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    bundleBirthDeathPairs K idx₀ F p = birthDeathPairs K (inducedBundleIndexing K idx₀ F p) := by
  rfl

/-- The unpaired birth simplex template at a base point `p : B.Realization`. -/
noncomputable def bundleUnpairedSimplices {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) : Finset K.faces :=
  unpairedBirthSimplices K (inducedBundleIndexing K idx₀ F p)

theorem bundleUnpairedSimplices_def {V W : Type*} (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) :
    bundleUnpairedSimplices K idx₀ F p =
      unpairedBirthSimplices K (inducedBundleIndexing K idx₀ F p) := by rfl

/-- Whenever two base points `p, p₀ : B.Realization` share the same induced simplex indexing, the
template `(bundleBirthDeathPairs, bundleUnpairedSimplices)` at `p₀` computes the persistence
diagram at `p`. -/
theorem templateDiagramSet_bundle_eq_persistenceDiagramSet {V W : Type*}
    (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) {p p₀ : B.Realization}
    (hidx : inducedBundleIndexing K idx₀ F p = inducedBundleIndexing K idx₀ F p₀) (q : ℕ) :
    templateDiagramSet (fun σ ↦ F.val σ p)
      (bundleBirthDeathPairs K idx₀ F p₀) (bundleUnpairedSimplices K idx₀ F p₀) q =
        persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p) (fun σ ↦ F.val σ p) q := by
  rw [bundleBirthDeathPairs_def, bundleUnpairedSimplices_def, ← hidx]
  exact templateDiagramSet_eq_persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p)
    (fun σ ↦ F.val σ p) q

end PDBundles

end Papers.arxiv_2210_06424
