module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Decardi-Nelson, Jinfeng Liu,
   "Computing control invariant sets of nonlinear systems: decomposition and distributed
   computing", arXiv:2205.05622 (v1), https://arxiv.org/abs/2205.05622. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05622.Decomposition

/-!
# Decentralized and Distributed CIS Computation and Set Reconstruction

Formalization of Section 4.1 (`arXiv:2205.05622v1`): overlapping two-subsystem decomposition for
nonlinear and 3-block linear cascade systems, decentralized computation (Algorithm 1), dynamic
missing-state range estimation and sequential distributed computation (Algorithm 2), refinement
between distributed and decentralized bundles, and full-system set reconstruction from overlapping
subsystem solutions.

## Main declarations

- `IsConsistentOverlappingDecomp`, `series3DLinearMap_consistentOverlappingDecomp`,
  `sub1SetValuedMap`, `sub2SetValuedMap`, `symbolicImageOfCellMap`
- `decentralizedG1`, `decentralizedR1`, `decentralizedMissingDomain`, `decentralizedG2`,
  `decentralizedR2`, `decentralizedStep`
- `dynamicMissingStateRange`, `dynamicMissingStateRange_mono`,
  `dynamicMissingStateRange_subset_decentralizedMissingDomain`
- `distributedG2`, `distributedR2`, `distributedStep`,
  `distributedG2_le_decentralizedG2`, `distributedR2_subset_decentralizedR2`,
  `distributedStep_R2_subset_decentralizedStep_R2`
- `reconstructedPairs`, `reconstructedPairs_mono`, `reconstructedCell`, `reconstructedSet`,
  `reconstructedSet_mono`, `fullReconstructedSet`, `fullReconstructedSet_mono`,
  `fiber_subset_fullReconstructedSet`, `largestControlInvariantSet_subset_fullReconstructedSet`,
  `largestControlInvariantSet_subset_distributedStep_reconstructedSet`,
  `distributedStep_reconstructedSet_subset_decentralizedStep_reconstructedSet`

## Source correspondence

In `main.tex` (`arXiv:2205.05622v1`):
- , :
  `IsConsistentOverlappingDecomp`, `series3DLinearMap_consistentOverlappingDecomp`.
-  (Algorithm 1): `decentralizedG1`, `decentralizedR1`,
  `decentralizedMissingDomain`, `decentralizedG2`, `decentralizedR2`, `decentralizedStep`.
-  (Algorithm 2) and :
  `dynamicMissingStateRange`, `distributedG2`, `distributedR2`, `distributedStep`,
  `distributedG2_le_decentralizedG2`, `distributedR2_subset_decentralizedR2`,
  `distributedStep_R2_subset_decentralizedStep_R2`.
- : `reconstructedPairs`, `reconstructedCell`,
  `reconstructedSet`, `fullReconstructedSet`, `fullReconstructedSet_mono`,
  `fiber_subset_fullReconstructedSet`, `largestControlInvariantSet_subset_fullReconstructedSet`,
  `largestControlInvariantSet_subset_distributedStep_reconstructedSet`,
  `distributedStep_reconstructedSet_subset_decentralizedStep_reconstructedSet`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05622

open scoped Matrix

section OverlappingSubsystems
variable {X₁ X₂ X₃ U V₁ V₂ : Type*}

/-- Compatibility condition between a 3-block system `f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃` and
two overlapping subsystem maps `f₁ : X₁ × X₂ → U → X₁ × X₂` and
`f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃` sharing the intermediate state `X₂`. -/
def IsConsistentOverlappingDecomp
    (f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃)
    (f₁ : X₁ × X₂ → U → X₁ × X₂)
    (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) : Prop :=
  ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (u : U),
    ((f (x₁, x₂, x₃) u).1, (f (x₁, x₂, x₃) u).2.1) = f₁ (x₁, x₂) u ∧
    ((f (x₁, x₂, x₃) u).2.1, (f (x₁, x₂, x₃) u).2.2) = f₂ (x₂, x₃) u x₁

@[simp] lemma isConsistentOverlappingDecomp_iff
    {f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃}
    {f₁ : X₁ × X₂ → U → X₁ × X₂}
    {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃} :
    IsConsistentOverlappingDecomp f f₁ f₂ ↔
      ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (u : U),
        ((f (x₁, x₂, x₃) u).1, (f (x₁, x₂, x₃) u).2.1) = f₁ (x₁, x₂) u ∧
        ((f (x₁, x₂, x₃) u).2.1, (f (x₁, x₂, x₃) u).2.2) = f₂ (x₂, x₃) u x₁ := .rfl

/-- Compatibility of the 3-block linear cascade system `series3DLinearMap` with its overlapping
two-subsystem decomposition over `U := Unit`. -/
theorem series3DLinearMap_consistentOverlappingDecomp {n₁ n₂ n₃ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ) (A₂₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (A₃₂ : Matrix (Fin n₃) (Fin n₂) ℝ) (A₃₃ : Matrix (Fin n₃) (Fin n₃) ℝ) :
    IsConsistentOverlappingDecomp
      (fun x (_ : Unit) ↦ series3DLinearMap A₁₁ A₂₁ A₂₂ A₃₂ A₃₃ x)
      (fun z₁ (_ : Unit) ↦ (A₁₁ *ᵥ z₁.1, A₂₁ *ᵥ z₁.1 + A₂₂ *ᵥ z₁.2))
      (fun z₂ (_ : Unit) x₁ ↦ (A₂₁ *ᵥ x₁ + A₂₂ *ᵥ z₂.1, A₃₂ *ᵥ z₂.1 + A₃₃ *ᵥ z₂.2)) :=
  fun _ _ _ _ ↦ ⟨rfl, rfl⟩

/-- Set-valued transition map for overlapping subsystem `S₁` on `X₁ × X₂`. -/
def sub1SetValuedMap (f₁ : X₁ × X₂ → U → X₁ × X₂) (𝕌 : Set U) :
    X₁ × X₂ → Set (X₁ × X₂) :=
  setValuedMap f₁ 𝕌

@[simp] lemma mem_sub1SetValuedMap_iff {f₁ : X₁ × X₂ → U → X₁ × X₂} {𝕌 : Set U}
    {z₁ w₁ : X₁ × X₂} :
    w₁ ∈ sub1SetValuedMap f₁ 𝕌 z₁ ↔ ∃ u ∈ 𝕌, f₁ z₁ u = w₁ := .rfl

/-- Set-valued transition map for overlapping subsystem `S₂` on `X₂ × X₃` when the missing
upstream state `x̃₁` ranges over `X₁_tilde : Set X₁`. -/
def sub2SetValuedMap (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (X₁_tilde : Set X₁) (z₂ : X₂ × X₃) : Set (X₂ × X₃) :=
  {w₂ | ∃ u ∈ 𝕌, ∃ x₁ ∈ X₁_tilde, f₂ z₂ u x₁ = w₂}

@[simp] lemma mem_sub2SetValuedMap_iff {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃} {𝕌 : Set U}
    {X₁_tilde : Set X₁} {z₂ w₂ : X₂ × X₃} :
    w₂ ∈ sub2SetValuedMap f₂ 𝕌 X₁_tilde z₂ ↔
      ∃ u ∈ 𝕌, ∃ x₁ ∈ X₁_tilde, f₂ z₂ u x₁ = w₂ := .rfl

/-- Monotonicity of `sub2SetValuedMap` in the missing-state domain `X₁_tilde`. -/
theorem sub2SetValuedMap_mono (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    {A B : Set X₁} (hAB : A ⊆ B) (z₂ : X₂ × X₃) :
    sub2SetValuedMap f₂ 𝕌 A z₂ ⊆ sub2SetValuedMap f₂ 𝕌 B z₂ := by
  rintro w₂ ⟨u, hu, x₁, hx₁, rfl⟩
  exact ⟨u, hu, x₁, hAB hx₁, rfl⟩

/-- Symbolic image digraph when each source cell `v : V` uses its own cell-dependent set-valued
transition map `F_cell v : Set X → Set X`. -/
def symbolicImageOfCellMap {X V : Type*} (F_cell : V → Set X → Set X) (cells : V → Set X) :
    Digraph V where
  Adj u v := (F_cell u (cells u) ∩ cells v).Nonempty

@[simp] lemma symbolicImageOfCellMap_adj {X V : Type*} {F_cell : V → Set X → Set X}
    {cells : V → Set X} {u v : V} :
    (symbolicImageOfCellMap F_cell cells).Adj u v ↔
      (F_cell u (cells u) ∩ cells v).Nonempty := .rfl

/-- Monotonicity of `symbolicImageOfCellMap` under cellwise set-image inclusion. -/
theorem symbolicImageOfCellMap_mono {X V : Type*} {F₁ F₂ : V → Set X → Set X}
    (hF : ∀ u B, F₁ u B ⊆ F₂ u B) (cells : V → Set X) :
    symbolicImageOfCellMap F₁ cells ≤ symbolicImageOfCellMap F₂ cells := by
  intro u v ⟨y, hyF, hyV⟩
  exact ⟨y, hF u (cells u) hyF, hyV⟩

end OverlappingSubsystems

section DecentralizedAndDistributed
variable {X₁ X₂ X₃ U V₁ V₂ : Type*}

/-- Symbolic image digraph `G₁` of overlapping subsystem `S₁` (Algorithm 1 & Algorithm 2). -/
def decentralizedG1 (f₁ : X₁ × X₂ → U → X₁ × X₂) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) : Digraph V₁ :=
  symbolicImage (sub1SetValuedMap f₁ 𝕌) cells₁

/-- Non-leaving cell set `R₁ = I⁺(G₁)` of overlapping subsystem `S₁`. -/
def decentralizedR1 (f₁ : X₁ × X₂ → U → X₁ × X₂) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) : Set V₁ :=
  nonLeavingCells (decentralizedG1 f₁ 𝕌 cells₁)

/-- Constant missing-state domain $\tilde{X}_1 = \mathrm{proj}_{X_1}(\mathbb{X})$ used in the
decentralized computation (Algorithm 1). -/
def decentralizedMissingDomain (𝕏 : Set (X₁ × X₂ × X₃)) : Set X₁ :=
  {x₁ | ∃ x₂ x₃, (x₁, x₂, x₃) ∈ 𝕏}

@[simp] lemma mem_decentralizedMissingDomain_iff {𝕏 : Set (X₁ × X₂ × X₃)} {x₁ : X₁} :
    x₁ ∈ decentralizedMissingDomain 𝕏 ↔ ∃ x₂ x₃, (x₁, x₂, x₃) ∈ 𝕏 := .rfl

/-- Decentralized symbolic image digraph `G₂` of subsystem `S₂` using the static constraint
projection `decentralizedMissingDomain 𝕏` (Algorithm 1). -/
def decentralizedG2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕏 : Set (X₁ × X₂ × X₃)) (𝕌 : Set U)
    (cells₂ : V₂ → Set (X₂ × X₃)) : Digraph V₂ :=
  symbolicImage (sub2SetValuedMap f₂ 𝕌 (decentralizedMissingDomain 𝕏)) cells₂

/-- Decentralized non-leaving cell set `R₂ = I⁺(G₂)` of subsystem `S₂` (Algorithm 1). -/
def decentralizedR2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕏 : Set (X₁ × X₂ × X₃)) (𝕌 : Set U)
    (cells₂ : V₂ → Set (X₂ × X₃)) : Set V₂ :=
  nonLeavingCells (decentralizedG2 f₂ 𝕏 𝕌 cells₂)

/-- Output bundle of **Algorithm 1**:
`(G₁, R₁, G₂, R₂)` computed independently without inter-subsystem communication. -/
def decentralizedStep (f₁ : X₁ × X₂ → U → X₁ × X₂) (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    (𝕏 : Set (X₁ × X₂ × X₃)) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) :
    Digraph V₁ × Set V₁ × Digraph V₂ × Set V₂ :=
  (decentralizedG1 f₁ 𝕌 cells₁, decentralizedR1 f₁ 𝕌 cells₁,
    decentralizedG2 f₂ 𝕏 𝕌 cells₂, decentralizedR2 f₂ 𝕏 𝕌 cells₂)

/-- **Dynamic missing-state range estimation** (,
Algorithm 2): for cell `v₂ : V₂` in subsystem `S₂`, merges all cells `v₁ ∈ R₁` in subsystem `S₁`
whose `X₂`-projection overlaps `Prod.fst '' cells₂ v₂` and projects them onto `X₁`. -/
def dynamicMissingStateRange (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (R₁ : Set V₁) (v₂ : V₂) : Set X₁ :=
  ⋃ (v₁ ∈ R₁) (_ : (((Prod.snd '' cells₁ v₁ : Set X₂) ∩ (Prod.fst '' cells₂ v₂))).Nonempty),
    Prod.fst '' cells₁ v₁

/-- Membership characterization for `dynamicMissingStateRange`. -/
@[simp] lemma mem_dynamicMissingStateRange_iff {cells₁ : V₁ → Set (X₁ × X₂)}
    {cells₂ : V₂ → Set (X₂ × X₃)} {R₁ : Set V₁} {v₂ : V₂} {x₁ : X₁} :
    x₁ ∈ dynamicMissingStateRange cells₁ cells₂ R₁ v₂ ↔
      ∃ v₁ ∈ R₁, (((Prod.snd '' cells₁ v₁ : Set X₂) ∩ (Prod.fst '' cells₂ v₂))).Nonempty ∧
        ∃ x₂, (x₁, x₂) ∈ cells₁ v₁ := by
  simp only [dynamicMissingStateRange, Set.mem_iUnion, Set.mem_image, Prod.exists,
    exists_and_right, exists_eq_right, exists_prop, and_assoc]

/-- Monotonicity of `dynamicMissingStateRange` in `R₁`. -/
theorem dynamicMissingStateRange_mono (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) {R₁ R₁' : Set V₁} (hR : R₁ ⊆ R₁') (v₂ : V₂) :
    dynamicMissingStateRange cells₁ cells₂ R₁ v₂ ⊆
      dynamicMissingStateRange cells₁ cells₂ R₁' v₂ := by
  intro x₁ hx
  obtain ⟨v₁, hv₁, hover, x₂, hx₁₂⟩ := mem_dynamicMissingStateRange_iff.mp hx
  exact mem_dynamicMissingStateRange_iff.mpr ⟨v₁, hR hv₁, hover, x₂, hx₁₂⟩

/-- Whenever every cell of `cells₁` lies in the `(X₁, X₂)`-projection of `𝕏`, the dynamically
estimated missing-state range is contained in `decentralizedMissingDomain 𝕏`. -/
theorem dynamicMissingStateRange_subset_decentralizedMissingDomain
    {𝕏 : Set (X₁ × X₂ × X₃)} {cells₁ : V₁ → Set (X₁ × X₂)}
    (hcov₁ : ∀ v₁, cells₁ v₁ ⊆ {z | ∃ x₃, (z.1, z.2, x₃) ∈ 𝕏})
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) (v₂ : V₂) :
    dynamicMissingStateRange cells₁ cells₂ R₁ v₂ ⊆ decentralizedMissingDomain 𝕏 := by
  intro x₁ hx
  obtain ⟨v₁, _, _, x₂, hx₁₂⟩ := mem_dynamicMissingStateRange_iff.mp hx
  obtain ⟨x₃, hx𝕏⟩ := hcov₁ v₁ hx₁₂
  exact ⟨x₂, x₃, hx𝕏⟩

/-- Distributed symbolic image digraph `G₂` of subsystem `S₂` (Algorithm 2), using the
cell-dependent dynamic missing-state range `dynamicMissingStateRange cells₁ cells₂ R₁ v₂`. -/
def distributedG2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) :
    Digraph V₂ :=
  symbolicImageOfCellMap
    (fun v₂ ↦ cellImage (sub2SetValuedMap f₂ 𝕌 (dynamicMissingStateRange cells₁ cells₂ R₁ v₂)))
    cells₂

/-- Adjacency characterization for `distributedG2`. -/
@[simp] theorem distributedG2_adj {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃} {𝕌 : Set U}
    {cells₁ : V₁ → Set (X₁ × X₂)} {cells₂ : V₂ → Set (X₂ × X₃)} {R₁ : Set V₁}
    {u₂ v₂ : V₂} :
    (distributedG2 f₂ 𝕌 cells₁ cells₂ R₁).Adj u₂ v₂ ↔
      ∃ z₂ ∈ cells₂ u₂, ∃ u ∈ 𝕌,
        ∃ x₁ ∈ dynamicMissingStateRange cells₁ cells₂ R₁ u₂,
          f₂ z₂ u x₁ ∈ cells₂ v₂ := by
  simp only [distributedG2, symbolicImageOfCellMap_adj, Set.Nonempty, Set.mem_inter_iff,
    mem_cellImage_iff, mem_sub2SetValuedMap_iff]
  constructor
  · rintro ⟨w₂, ⟨z₂, hz₂, u, hu, x₁, hx₁, rfl⟩, hw₂⟩
    exact ⟨z₂, hz₂, u, hu, x₁, hx₁, hw₂⟩
  · rintro ⟨z₂, hz₂, u, hu, x₁, hx₁, hw₂⟩
    exact ⟨f₂ z₂ u x₁, ⟨z₂, hz₂, u, hu, x₁, hx₁, rfl⟩, hw₂⟩

/-- Distributed non-leaving cell set `R₂ = I⁺(G₂)` of subsystem `S₂` (Algorithm 2). -/
def distributedR2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) :
    Set V₂ :=
  nonLeavingCells (distributedG2 f₂ 𝕌 cells₁ cells₂ R₁)

/-- Output bundle of **Algorithm 2**:
`(G₁, R₁, G₂, R₂)` computed sequentially with dynamic missing-state estimation. -/
def distributedStep (f₁ : X₁ × X₂ → U → X₁ × X₂) (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    (𝕌 : Set U) (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) :
    Digraph V₁ × Set V₁ × Digraph V₂ × Set V₂ :=
  let G₁ := decentralizedG1 f₁ 𝕌 cells₁
  let R₁ := nonLeavingCells G₁
  let G₂ := distributedG2 f₂ 𝕌 cells₁ cells₂ R₁
  let R₂ := nonLeavingCells G₂
  (G₁, R₁, G₂, R₂)

@[simp] lemma distributedStep_R1 (f₁ : X₁ × X₂ → U → X₁ × X₂)
    (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) :
    (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.1 = decentralizedR1 f₁ 𝕌 cells₁ := by
  simp only [distributedStep, decentralizedR1]

@[simp] lemma distributedStep_G2 (f₁ : X₁ × X₂ → U → X₁ × X₂)
    (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) :
    (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.1 =
      distributedG2 f₂ 𝕌 cells₁ cells₂ (decentralizedR1 f₁ 𝕌 cells₁) := by
  simp only [distributedStep, decentralizedR1]

@[simp] lemma distributedStep_R2 (f₁ : X₁ × X₂ → U → X₁ × X₂)
    (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃) (𝕌 : Set U)
    (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃)) :
    (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.2 =
      nonLeavingCells (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.1 := by
  simp only [distributedStep]

/-- **Distributed refinement over decentralized computation**: whenever `cells₁` lies inside the
`(X₁, X₂)`-projection of `𝕏`, the distributed digraph `distributedG2` is a spanning subdigraph
of `decentralizedG2`. -/
theorem distributedG2_le_decentralizedG2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    {𝕏 : Set (X₁ × X₂ × X₃)} (𝕌 : Set U) {cells₁ : V₁ → Set (X₁ × X₂)}
    (hcov₁ : ∀ v₁, cells₁ v₁ ⊆ {z | ∃ x₃, (z.1, z.2, x₃) ∈ 𝕏})
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) :
    distributedG2 f₂ 𝕌 cells₁ cells₂ R₁ ≤ decentralizedG2 f₂ 𝕏 𝕌 cells₂ := by
  intro u₂ v₂ huv
  rw [distributedG2_adj] at huv
  rw [decentralizedG2, symbolicImage_adj]
  obtain ⟨z₂, hz₂, u, hu, x₁, hx₁, hw₂⟩ := huv
  have hx₁_dec := dynamicMissingStateRange_subset_decentralizedMissingDomain hcov₁ cells₂ R₁ u₂ hx₁
  exact ⟨z₂, hz₂, f₂ z₂ u x₁, ⟨u, hu, x₁, hx₁_dec, rfl⟩, hw₂⟩

/-- Consequently, the distributed non-leaving cell set `distributedR2` refines
`decentralizedR2` (`R₂_dist ⊆ R₂_dec`). -/
theorem distributedR2_subset_decentralizedR2 (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    {𝕏 : Set (X₁ × X₂ × X₃)} (𝕌 : Set U) {cells₁ : V₁ → Set (X₁ × X₂)}
    (hcov₁ : ∀ v₁, cells₁ v₁ ⊆ {z | ∃ x₃, (z.1, z.2, x₃) ∈ 𝕏})
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) :
    distributedR2 f₂ 𝕌 cells₁ cells₂ R₁ ⊆ decentralizedR2 f₂ 𝕏 𝕌 cells₂ :=
  nonLeavingCells_mono (distributedG2_le_decentralizedG2 f₂ 𝕌 hcov₁ cells₂ R₁)

/-- Bundle-level refinement between `distributedStep` and `decentralizedStep`: the second
subsystem non-leaving cell set returned by `distributedStep` is contained in that returned by
`decentralizedStep`. -/
theorem distributedStep_R2_subset_decentralizedStep_R2
    (f₁ : X₁ × X₂ → U → X₁ × X₂) (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    {𝕏 : Set (X₁ × X₂ × X₃)} (𝕌 : Set U) {cells₁ : V₁ → Set (X₁ × X₂)}
    (hcov₁ : ∀ v₁, cells₁ v₁ ⊆ {z | ∃ x₃, (z.1, z.2, x₃) ∈ 𝕏})
    (cells₂ : V₂ → Set (X₂ × X₃)) :
    (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.2 ⊆
      (decentralizedStep f₁ f₂ 𝕏 𝕌 cells₁ cells₂).2.2.2 :=
  distributedR2_subset_decentralizedR2 f₂ 𝕌 hcov₁ cells₂ (decentralizedR1 f₁ 𝕌 cells₁)

end DecentralizedAndDistributed

section SetReconstruction
variable {X₁ X₂ X₃ U V₁ V₂ : Type*}

/-- Compatible cell pairs `(v₁, v₂) ∈ R₁ × R₂` whose `X₂`-projections overlap. -/
def reconstructedPairs (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (R₁ : Set V₁) (R₂ : Set V₂) : Set (V₁ × V₂) :=
  {p | p.1 ∈ R₁ ∧ p.2 ∈ R₂ ∧
    (((Prod.snd '' cells₁ p.1 : Set X₂) ∩ (Prod.fst '' cells₂ p.2))).Nonempty}

@[simp] lemma mem_reconstructedPairs_iff {cells₁ : V₁ → Set (X₁ × X₂)}
    {cells₂ : V₂ → Set (X₂ × X₃)} {R₁ : Set V₁} {R₂ : Set V₂} {p : V₁ × V₂} :
    p ∈ reconstructedPairs cells₁ cells₂ R₁ R₂ ↔
      p.1 ∈ R₁ ∧ p.2 ∈ R₂ ∧
        (((Prod.snd '' cells₁ p.1 : Set X₂) ∩ (Prod.fst '' cells₂ p.2))).Nonempty := .rfl

/-- Monotonicity of `reconstructedPairs` in `R₁` and `R₂`. -/
theorem reconstructedPairs_mono (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) {R₁ R₁' : Set V₁} {R₂ R₂' : Set V₂}
    (h₁ : R₁ ⊆ R₁') (h₂ : R₂ ⊆ R₂') :
    reconstructedPairs cells₁ cells₂ R₁ R₂ ⊆ reconstructedPairs cells₁ cells₂ R₁' R₂' :=
  fun _ ⟨hp₁, hp₂, hover⟩ ↦ ⟨h₁ hp₁, h₂ hp₂, hover⟩

/-- 3D reconstructed cell `(Prod.fst '' cells₁ p.1) ×ˢ cells₂ p.2` associated with a pair
`p = (v₁, v₂)`. -/
def reconstructedCell (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (p : V₁ × V₂) : Set (X₁ × X₂ × X₃) :=
  (Prod.fst '' cells₁ p.1) ×ˢ cells₂ p.2

@[simp] lemma mem_reconstructedCell_iff {cells₁ : V₁ → Set (X₁ × X₂)}
    {cells₂ : V₂ → Set (X₂ × X₃)} {p : V₁ × V₂} {x : X₁ × X₂ × X₃} :
    x ∈ reconstructedCell cells₁ cells₂ p ↔
      x.1 ∈ Prod.fst '' cells₁ p.1 ∧ (x.2.1, x.2.2) ∈ cells₂ p.2 := .rfl

/-- State-space union of `reconstructedCell` over a set `S : Set (V₁ × V₂)` of cell pairs. -/
def reconstructedSet (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (S : Set (V₁ × V₂)) : Set (X₁ × X₂ × X₃) :=
  ⋃ p ∈ S, reconstructedCell cells₁ cells₂ p

lemma reconstructedSet_eq_biUnion (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) (S : Set (V₁ × V₂)) :
    reconstructedSet cells₁ cells₂ S = ⋃ p ∈ S, reconstructedCell cells₁ cells₂ p := by
  unfold reconstructedSet
  rfl

@[simp] lemma mem_reconstructedSet_iff {cells₁ : V₁ → Set (X₁ × X₂)}
    {cells₂ : V₂ → Set (X₂ × X₃)} {S : Set (V₁ × V₂)} {x : X₁ × X₂ × X₃} :
    x ∈ reconstructedSet cells₁ cells₂ S ↔
      ∃ p ∈ S, x ∈ reconstructedCell cells₁ cells₂ p := by
  simp only [reconstructedSet, Set.mem_iUnion, exists_prop]

/-- Monotonicity of `reconstructedSet` in the index pair set `S`. -/
theorem reconstructedSet_mono (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) {S S' : Set (V₁ × V₂)} (hS : S ⊆ S') :
    reconstructedSet cells₁ cells₂ S ⊆ reconstructedSet cells₁ cells₂ S' :=
  Set.biUnion_subset_biUnion_left hS

/-- Full reconstructed set $R$ from subsystem non-leaving cell sets `R₁` and `R₂`. -/
def fullReconstructedSet (cells₁ : V₁ → Set (X₁ × X₂)) (cells₂ : V₂ → Set (X₂ × X₃))
    (R₁ : Set V₁) (R₂ : Set V₂) : Set (X₁ × X₂ × X₃) :=
  reconstructedSet cells₁ cells₂ (reconstructedPairs cells₁ cells₂ R₁ R₂)

lemma fullReconstructedSet_eq (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) (R₂ : Set V₂) :
    fullReconstructedSet cells₁ cells₂ R₁ R₂ =
      reconstructedSet cells₁ cells₂ (reconstructedPairs cells₁ cells₂ R₁ R₂) := by
  unfold fullReconstructedSet
  rfl

/-- Monotonicity of `fullReconstructedSet` in `R₁` and `R₂`. -/
theorem fullReconstructedSet_mono (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) {R₁ R₁' : Set V₁} {R₂ R₂' : Set V₂}
    (h₁ : R₁ ⊆ R₁') (h₂ : R₂ ⊆ R₂') :
    fullReconstructedSet cells₁ cells₂ R₁ R₂ ⊆
      fullReconstructedSet cells₁ cells₂ R₁' R₂' :=
  reconstructedSet_mono cells₁ cells₂ (reconstructedPairs_mono cells₁ cells₂ h₁ h₂)

/-- Every state `(x₁, x₂, x₃)` whose projections `(x₁, x₂)` and `(x₂, x₃)` are covered by
`R₁` and `R₂` automatically belongs to `fullReconstructedSet cells₁ cells₂ R₁ R₂`. -/
theorem fiber_subset_fullReconstructedSet (cells₁ : V₁ → Set (X₁ × X₂))
    (cells₂ : V₂ → Set (X₂ × X₃)) (R₁ : Set V₁) (R₂ : Set V₂) :
    {x : X₁ × X₂ × X₃ | (x.1, x.2.1) ∈ (⋃ v₁ ∈ R₁, cells₁ v₁) ∧
      (x.2.1, x.2.2) ∈ (⋃ v₂ ∈ R₂, cells₂ v₂)} ⊆
      fullReconstructedSet cells₁ cells₂ R₁ R₂ := by
  rintro ⟨x₁, x₂, x₃⟩ ⟨hx₁₂, hx₂₃⟩
  simp only [Set.mem_iUnion, exists_prop] at hx₁₂ hx₂₃
  obtain ⟨v₁, hv₁, hmem₁⟩ := hx₁₂
  obtain ⟨v₂, hv₂, hmem₂⟩ := hx₂₃
  refine mem_reconstructedSet_iff.mpr
    ⟨(v₁, v₂), mem_reconstructedPairs_iff.mpr ⟨hv₁, hv₂, ⟨x₂, ?_, ?_⟩⟩,
     mem_reconstructedCell_iff.mpr ⟨?_, hmem₂⟩⟩
  · exact ⟨(x₁, x₂), hmem₁, rfl⟩
  · exact ⟨(x₂, x₃), hmem₂, rfl⟩
  · exact ⟨(x₁, x₂), hmem₁, rfl⟩

/-- **Outer-approximation theorem for the distributed reconstruction**: under a consistent
overlapping decomposition whose cell coverings `cells₁` and `cells₂` cover the projections of
$R_X$, the largest control invariant set $R_X$ is contained in
`fullReconstructedSet cells₁ cells₂ R₁ R₂_dist`. -/
theorem largestControlInvariantSet_subset_fullReconstructedSet
    {f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃}
    {f₁ : X₁ × X₂ → U → X₁ × X₂}
    {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃}
    (hcons : IsConsistentOverlappingDecomp f f₁ f₂)
    {𝕏 : Set (X₁ × X₂ × X₃)} {𝕌 : Set U}
    {cells₁ : V₁ → Set (X₁ × X₂)} {cells₂ : V₂ → Set (X₂ × X₃)}
    (hcov₁ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₁, (x.1, x.2.1) ∈ cells₁ v₁)
    (hcov₂ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₂, (x.2.1, x.2.2) ∈ cells₂ v₂) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆
      fullReconstructedSet cells₁ cells₂
        (decentralizedR1 f₁ 𝕌 cells₁)
        (distributedR2 f₂ 𝕌 cells₁ cells₂ (decentralizedR1 f₁ 𝕌 cells₁)) := by
  intro x₀ hx₀
  obtain ⟨u, huU, htraj⟩ := exists_trajectory_mem_largestControlInvariantSet hx₀
  let xSeq : ℕ → X₁ × X₂ × X₃ := Dynamics.stateRollout (fun _ ↦ f) x₀ u
  classical
  let γ₁ : ℕ → V₁ := fun k ↦ Classical.choose (hcov₁ (xSeq k) (htraj k))
  let γ₂ : ℕ → V₂ := fun k ↦ Classical.choose (hcov₂ (xSeq k) (htraj k))
  have hγ₁_mem : ∀ k, ((xSeq k).1, (xSeq k).2.1) ∈ cells₁ (γ₁ k) := fun k ↦
    Classical.choose_spec (hcov₁ (xSeq k) (htraj k))
  have hγ₂_mem : ∀ k, ((xSeq k).2.1, (xSeq k).2.2) ∈ cells₂ (γ₂ k) := fun k ↦
    Classical.choose_spec (hcov₂ (xSeq k) (htraj k))
  have hpath₁ : ∀ k, (decentralizedG1 f₁ 𝕌 cells₁).Adj (γ₁ k) (γ₁ (k + 1)) := by
    intro k
    rw [decentralizedG1, sub1SetValuedMap, symbolicImage_setValuedMap_adj]
    refine ⟨((xSeq k).1, (xSeq k).2.1), hγ₁_mem k, u k, huU k, ?_⟩
    have hstep_eq := (hcons (xSeq k).1 (xSeq k).2.1 (xSeq k).2.2 (u k)).1
    have hnext := hγ₁_mem (k + 1)
    simpa [xSeq, Dynamics.stateRollout_succ, hstep_eq] using hnext
  have hmemR₁ : ∀ k, γ₁ k ∈ decentralizedR1 f₁ 𝕌 cells₁ := fun k ↦
    ⟨fun m ↦ γ₁ (k + m), rfl, fun m ↦ hpath₁ (k + m)⟩
  have hpath₂ : ∀ k,
      (distributedG2 f₂ 𝕌 cells₁ cells₂ (decentralizedR1 f₁ 𝕌 cells₁)).Adj (γ₂ k) (γ₂ (k + 1)) := by
    intro k
    rw [distributedG2_adj]
    refine ⟨((xSeq k).2.1, (xSeq k).2.2), hγ₂_mem k, u k, huU k, (xSeq k).1, ?_, ?_⟩
    · refine mem_dynamicMissingStateRange_iff.mpr
        ⟨γ₁ k, hmemR₁ k, ⟨(xSeq k).2.1, ?_, ?_⟩, (xSeq k).2.1, hγ₁_mem k⟩
      · exact ⟨_, hγ₁_mem k, rfl⟩
      · exact ⟨_, hγ₂_mem k, rfl⟩
    · have hstep_eq := (hcons (xSeq k).1 (xSeq k).2.1 (xSeq k).2.2 (u k)).2
      have hnext := hγ₂_mem (k + 1)
      simpa [xSeq, Dynamics.stateRollout_succ, hstep_eq] using hnext
  have hmemR₂ : γ₂ 0 ∈ distributedR2 f₂ 𝕌 cells₁ cells₂ (decentralizedR1 f₁ 𝕌 cells₁) :=
    ⟨γ₂, rfl, hpath₂⟩
  exact fiber_subset_fullReconstructedSet cells₁ cells₂ _ _
    ⟨Set.mem_iUnion.mpr ⟨γ₁ 0, Set.mem_iUnion.mpr ⟨hmemR₁ 0, hγ₁_mem 0⟩⟩,
     Set.mem_iUnion.mpr ⟨γ₂ 0, Set.mem_iUnion.mpr ⟨hmemR₂, hγ₂_mem 0⟩⟩⟩

/-- Outer-approximation soundness expressed directly in terms of the `distributedStep` output
bundle. -/
theorem largestControlInvariantSet_subset_distributedStep_reconstructedSet
    {f : X₁ × X₂ × X₃ → U → X₁ × X₂ × X₃}
    {f₁ : X₁ × X₂ → U → X₁ × X₂}
    {f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃}
    (hcons : IsConsistentOverlappingDecomp f f₁ f₂)
    {𝕏 : Set (X₁ × X₂ × X₃)} {𝕌 : Set U}
    {cells₁ : V₁ → Set (X₁ × X₂)} {cells₂ : V₂ → Set (X₂ × X₃)}
    (hcov₁ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₁, (x.1, x.2.1) ∈ cells₁ v₁)
    (hcov₂ : ∀ x ∈ largestControlInvariantSet f 𝕏 𝕌, ∃ v₂, (x.2.1, x.2.2) ∈ cells₂ v₂) :
    largestControlInvariantSet f 𝕏 𝕌 ⊆
      fullReconstructedSet cells₁ cells₂
        (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.1
        (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.2 :=
  largestControlInvariantSet_subset_fullReconstructedSet hcons hcov₁ hcov₂

/-- The reconstructed set produced by `distributedStep` is contained in that produced by
`decentralizedStep` whenever `cells₁` projects into `𝕏`. -/
theorem distributedStep_reconstructedSet_subset_decentralizedStep_reconstructedSet
    (f₁ : X₁ × X₂ → U → X₁ × X₂) (f₂ : X₂ × X₃ → U → X₁ → X₂ × X₃)
    {𝕏 : Set (X₁ × X₂ × X₃)} (𝕌 : Set U) {cells₁ : V₁ → Set (X₁ × X₂)}
    (hcov₁ : ∀ v₁, cells₁ v₁ ⊆ {z | ∃ x₃, (z.1, z.2, x₃) ∈ 𝕏})
    (cells₂ : V₂ → Set (X₂ × X₃)) :
    fullReconstructedSet cells₁ cells₂
      (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.1
      (distributedStep f₁ f₂ 𝕌 cells₁ cells₂).2.2.2 ⊆
    fullReconstructedSet cells₁ cells₂
      (decentralizedStep f₁ f₂ 𝕏 𝕌 cells₁ cells₂).2.1
      (decentralizedStep f₁ f₂ 𝕏 𝕌 cells₁ cells₂).2.2.2 :=
  fullReconstructedSet_mono cells₁ cells₂ Set.Subset.rfl
    (distributedStep_R2_subset_decentralizedStep_R2 f₁ f₂ 𝕌 hcov₁ cells₂)

end SetReconstruction

end Papers.arxiv_2205_05622
