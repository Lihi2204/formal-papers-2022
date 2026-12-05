module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.PathCompleteness

import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Bipartite Matrix Normal Forms in `Path` (Section 2.2)

This module constructs the vectorized commutative monoid `(pathMuN k, pathEtaN k)` on
$a^{\otimes k}$, the row and matrix bipartite normal forms `rowDiag` and `matrixDiag`, and proves
their algebraic laws (matrix multiplication, identity, block-diagonal tensoring, and canonical
reassociation) used to establish Proposition 2.4 (`PathEquivalence.lean`).

## Main definitions

* `Papers.arxiv_2204_12985.pathEtaN`, `Papers.arxiv_2204_12985.pathMuN`: vectorized monoid on
  `pathObj k`.
* `Papers.arxiv_2204_12985.rowDiag`: single-mode-to-$k$-mode normal-form diagram in `Path`.
* `Papers.arxiv_2204_12985.matrixDiag`: $m$-to-$k$ bipartite normal-form diagram in `Path`
  representing an arbitrary complex $m \times k$ matrix.
* `Papers.arxiv_2204_12985.pathObjAddIso`: canonical isomorphism
  $a^{\otimes m} \otimes a^{\otimes n} \cong a^{\otimes (m + n)}$ in `Path`.

## Main results

* `Papers.arxiv_2204_12985.matrixDiag_comp`: composition of bipartite normal forms corresponds to
  matrix multiplication.
* `Papers.arxiv_2204_12985.matrixDiag_one`: normal form of the identity matrix is `𝟙 (pathObj m)`.
* `Papers.arxiv_2204_12985.matrixDiag_blockDiag`: tensoring normal forms corresponds to
  `blockDiag`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

/-! ### Vectorized Commutative Monoid `(pathMuN, pathEtaN)` on `pathObj k` -/

/-- The $k$-fold zero/unit state $\eta^{\otimes k} : I \to a^{\otimes k}$ in `Path`. -/
@[expose] def pathEtaN : (k : ℕ) → (𝟙_ Path ⟶ pathObj k)
  | 0 => 𝟙 (𝟙_ Path)
  | k + 1 => (λ_ (𝟙_ Path)).inv ≫ (pathEtaN k ⊗ₘ pathEta)

/-- The $k$-fold componentwise merge $\mu^{\otimes k} : a^{\otimes k} \otimes a^{\otimes k} \to
a^{\otimes k}$ in `Path`. -/
@[expose] def pathMuN : (k : ℕ) → (pathObj k ⊗ pathObj k ⟶ pathObj k)
  | 0 => (λ_ (𝟙_ Path)).hom
  | k + 1 => tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)

private lemma tensorμ_symm_eq_tensorδ (X₁ X₂ Y₁ Y₂ : Path) :
    tensorμ X₁ Y₁ X₂ Y₂ = tensorδ X₁ X₂ Y₁ Y₂ := by
  simp only [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding]

private lemma symm_braiding_tensorμ (X Y : Path) :
    (β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ tensorμ X Y X Y =
      tensorμ X Y X Y ≫ ((β_ X X).hom ⊗ₘ (β_ Y Y).hom) := by
  have h1 := SymmetricCategory.tensorμ_braid_swap X Y
  have h2 := congrArg (tensorμ X Y X Y ≫ · ≫ tensorμ X Y X Y) h1
  simp only [Category.assoc] at h2
  have hinvol1 : tensorμ X Y X Y ≫ tensorμ X X Y Y = 𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
    rw [tensorμ_symm_eq_tensorδ X Y X Y, tensorμ_tensorδ]
  have hinvol2 : tensorμ X X Y Y ≫ tensorμ X Y X Y = 𝟙 ((X ⊗ X) ⊗ (Y ⊗ Y)) := by
    rw [tensorμ_symm_eq_tensorδ X Y X Y, tensorδ_tensorμ]
  rw [← Category.assoc (tensorμ X Y X Y) (tensorμ X X Y Y), hinvol1, Category.id_comp,
    hinvol2, Category.comp_id] at h2
  exact h2

private lemma pathMuN_comm (k : ℕ) :
    (β_ (pathObj k) (pathObj k)).hom ≫ pathMuN k = pathMuN k := by
  induction k with
  | zero =>
    dsimp only [pathMuN, pathObj_zero]
    rw [CategoryTheory.braiding_tensorUnit_left]
    monoidal
  | succ k ih =>
    dsimp only [pathMuN, pathObj_succ]
    rw [← Category.assoc, symm_braiding_tensorμ, Category.assoc, tensorHom_comp_tensorHom, ih,
      pathBraiding_mode_mode, pathMu_comm]

/-- Left unit law for `(pathMuN k, pathEtaN k)`. -/
theorem pathMuN_unit_left (k : ℕ) :
    (λ_ (pathObj k)).inv ≫ (pathEtaN k ▷ pathObj k) ≫ pathMuN k = 𝟙 (pathObj k) := by
  induction k with
  | zero =>
    dsimp only [pathMuN, pathEtaN, pathObj_zero]
    monoidal
  | succ k ih =>
    dsimp only [pathMuN, pathEtaN, pathObj_succ]
    have hlu : (λ_ (pathObj k ⊗ pathMode)).inv ≫
        ((λ_ (𝟙_ Path)).inv ▷ (pathObj k ⊗ pathMode)) ≫
        tensorμ (𝟙_ Path) (𝟙_ Path) (pathObj k) pathMode =
        (λ_ (pathObj k)).inv ⊗ₘ (λ_ pathMode).inv := by
      have h := tensor_left_unitality (pathObj k) pathMode
      have h' := congrArg (fun (f : 𝟙_ Path ⊗ (pathObj k ⊗ pathMode) ⟶ pathObj k ⊗ pathMode) ↦
        (λ_ (pathObj k ⊗ pathMode)).inv ≫ f ≫ ((λ_ (pathObj k)).inv ⊗ₘ (λ_ pathMode).inv)) h
      simpa only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, tensorHom_id,
        id_whiskerRight, Category.comp_id, Iso.inv_hom_id_assoc] using h'.symm
    calc (λ_ (pathObj k ⊗ pathMode)).inv ≫
          (((λ_ (𝟙_ Path)).inv ≫ (pathEtaN k ⊗ₘ pathEta)) ▷ (pathObj k ⊗ pathMode)) ≫
          tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)
        = ((λ_ (pathObj k ⊗ pathMode)).inv ≫ ((λ_ (𝟙_ Path)).inv ▷ (pathObj k ⊗ pathMode)) ≫
            tensorμ (𝟙_ Path) (𝟙_ Path) (pathObj k) pathMode) ≫
          ((pathEtaN k ▷ pathObj k) ⊗ₘ (pathEta ▷ pathMode)) ≫ (pathMuN k ⊗ₘ pathMu) := by
          simp only [comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc]
      _ = ((λ_ (pathObj k)).inv ⊗ₘ (λ_ pathMode).inv) ≫
          ((pathEtaN k ▷ pathObj k) ⊗ₘ (pathEta ▷ pathMode)) ≫ (pathMuN k ⊗ₘ pathMu) := by
          rw [hlu]
      _ = ((λ_ (pathObj k)).inv ≫ (pathEtaN k ▷ pathObj k) ≫ pathMuN k) ⊗ₘ
          ((λ_ pathMode).inv ≫ (pathEta ▷ pathMode) ≫ pathMu) := by
          simp only [tensorHom_comp_tensorHom]
      _ = 𝟙 (pathObj k ⊗ pathMode) := by
          rw [ih, pathMu_unit_left, id_tensorHom_id]

/-- Right unit law for `(pathMuN k, pathEtaN k)`. -/
theorem pathMuN_unit_right (k : ℕ) :
    (ρ_ (pathObj k)).inv ≫ (pathObj k ◁ pathEtaN k) ≫ pathMuN k = 𝟙 (pathObj k) := by
  calc (ρ_ (pathObj k)).inv ≫ (pathObj k ◁ pathEtaN k) ≫ pathMuN k
      = (ρ_ (pathObj k)).inv ≫ (pathObj k ◁ pathEtaN k) ≫
          (β_ (pathObj k) (pathObj k)).hom ≫ pathMuN k := by rw [pathMuN_comm]
    _ = (ρ_ (pathObj k)).inv ≫ (β_ (pathObj k) (𝟙_ Path)).hom ≫
          (pathEtaN k ▷ pathObj k) ≫ pathMuN k := by
          rw [← Category.assoc (pathObj k ◁ pathEtaN k), braiding_naturality_right, Category.assoc]
    _ = (λ_ (pathObj k)).inv ≫ (pathEtaN k ▷ pathObj k) ≫ pathMuN k := by
          rw [← Category.assoc (ρ_ _).inv, CategoryTheory.braiding_tensorUnit_right]
          simp
    _ = 𝟙 (pathObj k) := pathMuN_unit_left k

private lemma pathMuN_assoc (k : ℕ) :
    (pathMuN k ▷ pathObj k) ≫ pathMuN k =
      (α_ (pathObj k) (pathObj k) (pathObj k)).hom ≫ (pathObj k ◁ pathMuN k) ≫ pathMuN k := by
  induction k with
  | zero =>
    dsimp only [pathMuN, pathObj_zero]
    monoidal
  | succ k ih =>
    dsimp only [pathMuN, pathObj_succ]
    calc ((tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)) ▷
            (pathObj k ⊗ pathMode)) ≫
          tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)
        = (tensorμ (pathObj k) pathMode (pathObj k) pathMode ▷ (pathObj k ⊗ pathMode)) ≫
          tensorμ (pathObj k ⊗ pathObj k) (pathMode ⊗ pathMode) (pathObj k) pathMode ≫
          (((pathMuN k ▷ pathObj k) ≫ pathMuN k) ⊗ₘ ((pathMu ▷ pathMode) ≫ pathMu)) := by
          rw [comp_whiskerRight_assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom]
      _ = (tensorμ (pathObj k) pathMode (pathObj k) pathMode ▷ (pathObj k ⊗ pathMode)) ≫
          tensorμ (pathObj k ⊗ pathObj k) (pathMode ⊗ pathMode) (pathObj k) pathMode ≫
          ((α_ (pathObj k) (pathObj k) (pathObj k)).hom ⊗ₘ (α_ pathMode pathMode pathMode).hom) ≫
          (((pathObj k ◁ pathMuN k) ≫ pathMuN k) ⊗ₘ ((pathMode ◁ pathMu) ≫ pathMu)) := by
          rw [ih, pathMu_assoc, tensorHom_comp_tensorHom]
      _ = (α_ (pathObj k ⊗ pathMode) (pathObj k ⊗ pathMode) (pathObj k ⊗ pathMode)).hom ≫
          ((pathObj k ⊗ pathMode) ◁ tensorμ (pathObj k) pathMode (pathObj k) pathMode) ≫
          tensorμ (pathObj k) pathMode (pathObj k ⊗ pathObj k) (pathMode ⊗ pathMode) ≫
          (((pathObj k ◁ pathMuN k) ≫ pathMuN k) ⊗ₘ ((pathMode ◁ pathMu) ≫ pathMu)) := by
          rw [reassoc_of% (tensor_associativity (pathObj k) pathMode (pathObj k) pathMode
            (pathObj k) pathMode)]
      _ = (α_ (pathObj k ⊗ pathMode) (pathObj k ⊗ pathMode) (pathObj k ⊗ pathMode)).hom ≫
          ((pathObj k ⊗ pathMode) ◁ (tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫
            (pathMuN k ⊗ₘ pathMu))) ≫
          tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu) := by
          rw [whiskerLeft_comp_assoc, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]

private lemma pathMuN_interchange (k : ℕ) :
    (pathMuN k ⊗ₘ pathMuN k) ≫ pathMuN k =
      tensorμ (pathObj k) (pathObj k) (pathObj k) (pathObj k) ≫
        (pathMuN k ⊗ₘ pathMuN k) ≫ pathMuN k := by
  set X := pathObj k
  set m := pathMuN k
  have hL : (m ⊗ₘ m) ≫ m = (m ▷ (X ⊗ X)) ≫ (X ◁ m) ≫ m := by
    rw [tensorHom_def, Category.assoc]
  have ha : (X ◁ m) ≫ m = (α_ X X X).inv ≫ (m ▷ X) ≫ m := by
    have h := congrArg ((α_ (pathObj k) (pathObj k) (pathObj k)).inv ≫ ·) (pathMuN_assoc k)
    simp only [Iso.inv_hom_id_assoc] at h
    exact h.symm
  have h1 : (m ▷ (X ⊗ X)) ≫ (X ◁ m) ≫ m =
      (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ ((m ▷ X) ≫ m)) ≫ m := by
    calc (m ▷ (X ⊗ X)) ≫ (X ◁ m) ≫ m
        = (m ▷ (X ⊗ X)) ≫ (α_ X X X).inv ≫ (m ▷ X) ≫ m := by rw [ha]
      _ = (α_ (X ⊗ X) X X).inv ≫ ((m ▷ X) ▷ X) ≫ (m ▷ X) ≫ m := by
          rw [← associator_inv_naturality_left_assoc]
      _ = (α_ (X ⊗ X) X X).inv ≫ (((m ▷ X) ≫ m) ▷ X) ≫ m := by
          rw [← comp_whiskerRight_assoc]
      _ = (α_ (X ⊗ X) X X).inv ≫ (((α_ X X X).hom ≫ (X ◁ m) ≫ m) ▷ X) ≫ m := by
          rw [pathMuN_assoc k]
      _ = (α_ (X ⊗ X) X X).inv ≫ ((α_ X X X).hom ▷ X) ≫ ((X ◁ m) ▷ X) ≫ (m ▷ X) ≫ m := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = (α_ (X ⊗ X) X X).inv ≫ ((α_ X X X).hom ▷ X) ≫
          ((X ◁ m) ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ m) ≫ m := by
          rw [pathMuN_assoc k]
      _ = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ (m ▷ X)) ≫
          (X ◁ m) ≫ m := by
          have hp : (α_ (X ⊗ X) X X).inv ≫ ((α_ X X X).hom ▷ X) =
              (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (α_ X (X ⊗ X) X).inv := by monoidal
          have hmid : (α_ X (X ⊗ X) X).inv ≫ ((X ◁ m) ▷ X) ≫ (α_ X X X).hom =
              X ◁ (m ▷ X) := by
            rw [← associator_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id]
          rw [reassoc_of% hp, reassoc_of% hmid]
      _ = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ ((m ▷ X) ≫ m)) ≫ m := by
          simp only [whiskerLeft_comp, Category.assoc]
  calc (m ⊗ₘ m) ≫ m
      = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ ((m ▷ X) ≫ m)) ≫ m := hL.trans h1
    _ = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫
          (X ◁ ((((β_ X X).hom ▷ X) ≫ (m ▷ X)) ≫ m)) ≫ m := by
          rw [← comp_whiskerRight, pathMuN_comm k]
    _ = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ ((β_ X X).hom ▷ X)) ≫
          (X ◁ ((m ▷ X) ≫ m)) ≫ m := by
          simp only [whiskerLeft_comp, Category.assoc]
    _ = (α_ X X (X ⊗ X)).hom ≫ (X ◁ (α_ X X X).inv) ≫ (X ◁ ((β_ X X).hom ▷ X)) ≫
          (X ◁ (α_ X X X).hom) ≫ (α_ X X (X ⊗ X)).inv ≫ (m ⊗ₘ m) ≫ m := by
          rw [hL, h1]
          simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
    _ = tensorμ X X X X ≫ (m ⊗ₘ m) ≫ m := by
          simp only [tensorμ, Category.assoc]

private lemma pathDelta_epsilon_epsilon :
    pathDelta ≫ (pathEpsilon ⊗ₘ pathEpsilon) = pathEpsilon ≫ (λ_ (𝟙_ Path)).inv := by
  calc pathDelta ≫ (pathEpsilon ⊗ₘ pathEpsilon)
      = pathDelta ≫ (pathEpsilon ▷ pathMode) ≫ (𝟙_ Path ◁ pathEpsilon) := by
        rw [tensorHom_def]
    _ = pathDelta ≫ (pathEpsilon ▷ pathMode) ≫ (λ_ pathMode).hom ≫ pathEpsilon ≫
          (λ_ (𝟙_ Path)).inv := by
        have hn := leftUnitor_naturality pathEpsilon
        have h' : 𝟙_ Path ◁ pathEpsilon = (λ_ pathMode).hom ≫ pathEpsilon ≫ (λ_ (𝟙_ Path)).inv := by
          rw [← Category.assoc (λ_ pathMode).hom, ← hn, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        rw [h']
    _ = pathEpsilon ≫ (λ_ (𝟙_ Path)).inv := by
        rw [← Category.assoc (pathEpsilon ▷ pathMode), ← Category.assoc pathDelta,
          pathDelta_counit_left, Category.id_comp]

private lemma pathDelta_four :
    pathDelta ≫ (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode =
      pathDelta ≫ (pathDelta ⊗ₘ pathDelta) := by
  have h1 : pathDelta ≫ (pathDelta ⊗ₘ pathDelta) =
      pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
        (pathMode ◁ (pathMode ◁ pathDelta)) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv := by
    have ha : (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
        (pathMode ◁ (pathMode ◁ pathDelta)) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv =
        (pathDelta ▷ pathMode) ≫ ((pathMode ⊗ pathMode) ◁ pathDelta) := by
      rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [ha, ← tensorHom_def]
  have h2 : pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
      (pathMode ◁ (pathMode ◁ pathDelta)) =
      pathDelta ≫ (pathMode ◁ (pathDelta ≫ (pathMode ◁ pathDelta))) := by
    rw [← Category.assoc pathDelta, ← Category.assoc (pathDelta ≫ _), Category.assoc pathDelta,
      pathDelta_assoc, Category.assoc, ← whiskerLeft_comp]
  have h3 : pathDelta ≫ (pathMode ◁ pathDelta) ≫ (α_ pathMode pathMode pathMode).inv ≫
      (pathSigma ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom =
      pathDelta ≫ (pathMode ◁ pathDelta) := by
    calc pathDelta ≫ (pathMode ◁ pathDelta) ≫ (α_ pathMode pathMode pathMode).inv ≫
            (pathSigma ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom
        = (pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom) ≫
            (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
            (α_ pathMode pathMode pathMode).hom := by
          rw [← Category.assoc pathDelta, pathDelta_assoc]
      _ = pathDelta ≫ ((pathDelta ≫ pathSigma) ▷ pathMode) ≫
            (α_ pathMode pathMode pathMode).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
      _ = pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom := by
          rw [pathDelta_comm]
      _ = pathDelta ≫ (pathMode ◁ pathDelta) := pathDelta_assoc
  calc pathDelta ≫ (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode
      = (pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
          (pathMode ◁ (pathMode ◁ pathDelta)) ≫
          (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).hom ≫
        (pathMode ◁ (α_ pathMode pathMode pathMode).inv) ≫ (pathMode ◁ (pathSigma ▷ pathMode)) ≫
        (pathMode ◁ (α_ pathMode pathMode pathMode).hom) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv := by
        rw [← Category.assoc pathDelta, h1]
        simp only [tensorμ, pathBraiding_mode_mode, Category.assoc]
    _ = (pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
          (pathMode ◁ (pathMode ◁ pathDelta))) ≫
        (pathMode ◁ ((α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
          (α_ pathMode pathMode pathMode).hom)) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
    _ = pathDelta ≫ (pathMode ◁ (pathDelta ≫ (pathMode ◁ pathDelta) ≫
          (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
          (α_ pathMode pathMode pathMode).hom)) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv := by
        rw [h2]
        simp only [Category.assoc, ← whiskerLeft_comp_assoc]
    _ = pathDelta ≫ (pathMode ◁ (pathDelta ≫ (pathMode ◁ pathDelta))) ≫
        (α_ pathMode pathMode (pathMode ⊗ pathMode)).inv := by
        rw [h3]
    _ = pathDelta ≫ (pathDelta ⊗ₘ pathDelta) := by
        rw [← Category.assoc pathDelta, ← h2]
        simpa only [Category.assoc] using h1.symm

/-! ### Row Diagrams and Matrix Bipartite Normal Form -/

/-- Bipartite normal-form diagram in `Path` for a row vector $v : \mathrm{Fin}\, k \to \mathbb{C}$,
sending the single mode $a$ to $a^{\otimes k}$ with edge weight $v_j$ to output $j$. -/
@[expose] def rowDiag : (k : ℕ) → (Fin k → ℂ) → (pathMode ⟶ pathObj k)
  | 0, _ => pathEpsilon
  | k + 1, v =>
      pathDelta ≫ (rowDiag k (fun j ↦ v j.castSucc) ⊗ₘ pathScalar (v (Fin.last k)))

private lemma rowDiag_zero (k : ℕ) : rowDiag k 0 = pathEpsilon ≫ pathEtaN k := by
  induction k with
  | zero =>
    dsimp only [rowDiag, pathEtaN, pathObj_zero]
    exact (Category.comp_id pathEpsilon).symm
  | succ k ih =>
    dsimp only [rowDiag, pathEtaN, pathObj_succ]
    have h0 : (fun j : Fin k ↦ (0 : Fin (k + 1) → ℂ) j.castSucc) = 0 := rfl
    rw [h0, ih]
    change pathDelta ≫ ((pathEpsilon ≫ pathEtaN k) ⊗ₘ pathScalar 0) = _
    rw [pathScalar_zero, ← tensorHom_comp_tensorHom, ← Category.assoc,
      pathDelta_epsilon_epsilon, Category.assoc]

private lemma pathScalar_comp_rowDiag (r : ℂ) (k : ℕ) (v : Fin k → ℂ) :
    pathScalar r ≫ rowDiag k v = rowDiag k (r • v) := by
  induction k with
  | zero => exact pathScalar_epsilon r
  | succ k ih =>
    dsimp only [rowDiag, pathObj_succ]
    rw [← Category.assoc, pathScalar_delta r, Category.assoc, tensorHom_comp_tensorHom, ih,
      pathScalar_mul]
    rfl

private lemma rowDiag_add (k : ℕ) (v w : Fin k → ℂ) :
    pathDelta ≫ (rowDiag k v ⊗ₘ rowDiag k w) ≫ pathMuN k = rowDiag k (v + w) := by
  induction k with
  | zero =>
    dsimp only [rowDiag, pathMuN, pathObj_zero]
    rw [← Category.assoc, pathDelta_epsilon_epsilon, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  | succ k ih =>
    dsimp only [rowDiag, pathMuN, pathObj_succ]
    calc pathDelta ≫
          ((pathDelta ≫ (rowDiag k (fun j ↦ v j.castSucc) ⊗ₘ pathScalar (v (Fin.last k)))) ⊗ₘ
            (pathDelta ≫ (rowDiag k (fun j ↦ w j.castSucc) ⊗ₘ pathScalar (w (Fin.last k))))) ≫
          tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)
        = (pathDelta ≫ (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode) ≫
          ((rowDiag k (fun j ↦ v j.castSucc) ⊗ₘ rowDiag k (fun j ↦ w j.castSucc)) ⊗ₘ
            (pathScalar (v (Fin.last k)) ⊗ₘ pathScalar (w (Fin.last k)))) ≫
          (pathMuN k ⊗ₘ pathMu) := by
          rw [← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural_assoc]
          simp only [Category.assoc]
      _ = pathDelta ≫ (pathDelta ⊗ₘ pathDelta) ≫
          (((rowDiag k (fun j ↦ v j.castSucc) ⊗ₘ rowDiag k (fun j ↦ w j.castSucc)) ≫
              pathMuN k) ⊗ₘ
            ((pathScalar (v (Fin.last k)) ⊗ₘ pathScalar (w (Fin.last k))) ≫ pathMu)) := by
          rw [pathDelta_four]
          simp only [Category.assoc, tensorHom_comp_tensorHom]
      _ = pathDelta ≫
          ((pathDelta ≫ (rowDiag k (fun j ↦ v j.castSucc) ⊗ₘ
              rowDiag k (fun j ↦ w j.castSucc)) ≫ pathMuN k) ⊗ₘ
            (pathDelta ≫ (pathScalar (v (Fin.last k)) ⊗ₘ
              pathScalar (w (Fin.last k))) ≫ pathMu)) := by
          simp only [tensorHom_comp_tensorHom]
      _ = pathDelta ≫ (rowDiag k (fun j ↦ (v + w) j.castSucc) ⊗ₘ
            pathScalar ((v + w) (Fin.last k))) := by
          rw [ih, pathScalar_add]
          rfl

private lemma pathMu_comp_rowDiag (k : ℕ) (v : Fin k → ℂ) :
    pathMu ≫ rowDiag k v = (rowDiag k v ⊗ₘ rowDiag k v) ≫ pathMuN k := by
  induction k with
  | zero => exact pathMu_epsilon
  | succ k ih =>
    dsimp only [rowDiag, pathMuN, pathObj_succ]
    set v' := rowDiag k (fun j ↦ v j.castSucc)
    set s := pathScalar (v (Fin.last k))
    calc pathMu ≫ pathDelta ≫ (v' ⊗ₘ s)
        = (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
            ((pathMu ≫ v') ⊗ₘ (pathMu ≫ s)) := by
          rw [← Category.assoc, pathBialgebra]
          simp only [Category.assoc, tensorHom_comp_tensorHom]
      _ = (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
            (((v' ⊗ₘ v') ≫ pathMuN k) ⊗ₘ ((s ⊗ₘ s) ≫ pathMu)) := by
          rw [ih, pathScalar_mu]
      _ = (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
            ((v' ⊗ₘ v') ⊗ₘ (s ⊗ₘ s)) ≫ (pathMuN k ⊗ₘ pathMu) := by
          rw [← tensorHom_comp_tensorHom (v' ⊗ₘ v') (s ⊗ₘ s) (pathMuN k) pathMu]
      _ = ((pathDelta ≫ (v' ⊗ₘ s)) ⊗ₘ (pathDelta ≫ (v' ⊗ₘ s))) ≫
            tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu) := by
          rw [← tensorμ_natural_assoc, ← Category.assoc (pathDelta ⊗ₘ pathDelta),
            tensorHom_comp_tensorHom]

private lemma pathEta_comp_rowDiag (k : ℕ) (v : Fin k → ℂ) :
    pathEta ≫ rowDiag k v = pathEtaN k := by
  induction k with
  | zero => exact pathEta_epsilon
  | succ k ih =>
    dsimp only [rowDiag, pathEtaN, pathObj_succ]
    rw [← Category.assoc, pathEta_delta, Category.assoc, tensorHom_comp_tensorHom, ih,
      pathScalar_eta]

/-- Bipartite normal-form diagram in `Path` representing a complex $m \times k$ matrix $M$,
constructed by merging $m$ row diagrams via `pathMuN k`. -/
@[expose] def matrixDiag : (m k : ℕ) → Matrix (Fin m) (Fin k) ℂ → (pathObj m ⟶ pathObj k)
  | 0, k, _ => pathEtaN k
  | m + 1, k, M =>
      (matrixDiag m k (Matrix.of fun i j ↦ M i.castSucc j) ⊗ₘ
        rowDiag k (fun j ↦ M (Fin.last m) j)) ≫ pathMuN k

private lemma rowDiag_comp_matrixDiag (m k : ℕ) (v : Fin m → ℂ) (M : Matrix (Fin m) (Fin k) ℂ) :
    rowDiag m v ≫ matrixDiag m k M = rowDiag k (Matrix.vecMul v M) := by
  induction m with
  | zero =>
    dsimp only [rowDiag, matrixDiag, pathObj_zero]
    have h0 : Matrix.vecMul v M = 0 := by ext j; simp [Matrix.vecMul]
    rw [h0, rowDiag_zero]
  | succ m ih =>
    dsimp only [rowDiag, matrixDiag, pathObj_succ]
    set v' : Fin m → ℂ := fun i ↦ v i.castSucc
    set M' : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i j ↦ M i.castSucc j
    set r : Fin k → ℂ := fun j ↦ M (Fin.last m) j
    calc (pathDelta ≫ (rowDiag m v' ⊗ₘ pathScalar (v (Fin.last m)))) ≫
          ((matrixDiag m k M' ⊗ₘ rowDiag k r) ≫ pathMuN k)
        = pathDelta ≫
          ((rowDiag m v' ≫ matrixDiag m k M') ⊗ₘ (pathScalar (v (Fin.last m)) ≫ rowDiag k r)) ≫
          pathMuN k := by
          rw [Category.assoc, ← Category.assoc (rowDiag m v' ⊗ₘ _), tensorHom_comp_tensorHom]
      _ = pathDelta ≫
          (rowDiag k (Matrix.vecMul v' M') ⊗ₘ rowDiag k (v (Fin.last m) • r)) ≫ pathMuN k := by
          rw [ih, pathScalar_comp_rowDiag]
      _ = rowDiag k (Matrix.vecMul v' M' + v (Fin.last m) • r) := rowDiag_add k _ _
      _ = rowDiag k (Matrix.vecMul v M) := by
          congr 1
          ext j
          simp [v', M', r, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc]

private lemma pathEtaN_comp_pathMuN (k : ℕ) :
    (λ_ (𝟙_ Path)).hom ≫ pathEtaN k = (pathEtaN k ⊗ₘ pathEtaN k) ≫ pathMuN k := by
  calc (λ_ (𝟙_ Path)).hom ≫ pathEtaN k
      = (λ_ (𝟙_ Path)).hom ≫ pathEtaN k ≫
          ((λ_ (pathObj k)).inv ≫ (pathEtaN k ▷ pathObj k) ≫ pathMuN k) := by
        rw [pathMuN_unit_left, Category.comp_id]
    _ = (λ_ (𝟙_ Path)).hom ≫ (λ_ (𝟙_ Path)).inv ≫
          (𝟙_ Path ◁ pathEtaN k) ≫ (pathEtaN k ▷ pathObj k) ≫ pathMuN k := by
        have hn := leftUnitor_inv_naturality (pathEtaN k)
        rw [← Category.assoc (pathEtaN k), hn, Category.assoc]
    _ = (pathEtaN k ⊗ₘ pathEtaN k) ≫ pathMuN k := by
        rw [Iso.hom_inv_id_assoc, ← tensorHom_def'_assoc]

private lemma pathMuN_comp_matrixDiag (m k : ℕ) (M : Matrix (Fin m) (Fin k) ℂ) :
    pathMuN m ≫ matrixDiag m k M = (matrixDiag m k M ⊗ₘ matrixDiag m k M) ≫ pathMuN k := by
  induction m with
  | zero => exact pathEtaN_comp_pathMuN k
  | succ m ih =>
    dsimp only [pathMuN, matrixDiag, pathObj_succ]
    set M' : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i j ↦ M i.castSucc j
    set rv : Fin k → ℂ := fun j ↦ M (Fin.last m) j
    set A := matrixDiag m k M'
    set r := rowDiag k rv
    calc (tensorμ (pathObj m) pathMode (pathObj m) pathMode ≫ (pathMuN m ⊗ₘ pathMu)) ≫
          ((A ⊗ₘ r) ≫ pathMuN k)
        = tensorμ (pathObj m) pathMode (pathObj m) pathMode ≫
          (((A ⊗ₘ A) ≫ pathMuN k) ⊗ₘ ((r ⊗ₘ r) ≫ pathMuN k)) ≫ pathMuN k := by
          rw [Category.assoc, ← Category.assoc (pathMuN m ⊗ₘ pathMu), tensorHom_comp_tensorHom]
          have hA : pathMuN m ≫ A = (A ⊗ₘ A) ≫ pathMuN k := ih M'
          have hr : pathMu ≫ r = (r ⊗ₘ r) ≫ pathMuN k := pathMu_comp_rowDiag k rv
          rw [hA, hr]
      _ = tensorμ (pathObj m) pathMode (pathObj m) pathMode ≫
          ((A ⊗ₘ A) ⊗ₘ (r ⊗ₘ r)) ≫ (pathMuN k ⊗ₘ pathMuN k) ≫ pathMuN k := by
          rw [← tensorHom_comp_tensorHom (A ⊗ₘ A) (r ⊗ₘ r) (pathMuN k) (pathMuN k), Category.assoc]
      _ = ((A ⊗ₘ r) ⊗ₘ (A ⊗ₘ r)) ≫
          tensorμ (pathObj k) (pathObj k) (pathObj k) (pathObj k) ≫
          (pathMuN k ⊗ₘ pathMuN k) ≫ pathMuN k := by
          rw [← tensorμ_natural_assoc]
      _ = ((A ⊗ₘ r) ⊗ₘ (A ⊗ₘ r)) ≫ (pathMuN k ⊗ₘ pathMuN k) ≫ pathMuN k := by
          rw [← pathMuN_interchange k]
      _ = (((A ⊗ₘ r) ≫ pathMuN k) ⊗ₘ ((A ⊗ₘ r) ≫ pathMuN k)) ≫ pathMuN k := by
          rw [← Category.assoc ((A ⊗ₘ r) ⊗ₘ (A ⊗ₘ r)), tensorHom_comp_tensorHom]

private lemma pathEtaN_comp_matrixDiag (m k : ℕ) (M : Matrix (Fin m) (Fin k) ℂ) :
    pathEtaN m ≫ matrixDiag m k M = pathEtaN k := by
  induction m with
  | zero => exact Category.id_comp _
  | succ m ih =>
    dsimp only [pathEtaN, matrixDiag, pathObj_succ]
    rw [Category.assoc, ← Category.assoc (pathEtaN m ⊗ₘ pathEta), tensorHom_comp_tensorHom, ih,
      pathEta_comp_rowDiag, ← pathEtaN_comp_pathMuN k, Iso.inv_hom_id_assoc]

/-- Composition of bipartite matrix normal forms in `Path` corresponds strictly to matrix
multiplication (`main.tex:342-344`). -/
theorem matrixDiag_comp (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ) :
    matrixDiag m n A ≫ matrixDiag n k B = matrixDiag m k (A * B) := by
  induction m with
  | zero => exact pathEtaN_comp_matrixDiag n k B
  | succ m ih =>
    dsimp only [matrixDiag, pathObj_succ]
    rw [Category.assoc, pathMuN_comp_matrixDiag n k B, ← Category.assoc, tensorHom_comp_tensorHom,
      ih, rowDiag_comp_matrixDiag]
    have hM : (Matrix.of fun (i : Fin m) j ↦ A i.castSucc j) * B =
        Matrix.of fun (i : Fin m) j ↦ (A * B) i.castSucc j := by
      ext i j; simp [Matrix.mul_apply]
    have hr : Matrix.vecMul (fun j ↦ A (Fin.last m) j) B = fun j ↦ (A * B) (Fin.last m) j := by
      ext j; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [hM, hr]

/-! ### Canonical Reassociation Isomorphisms `pathObjAddIso` and `pathObjIso` -/

/-- Canonical reassociation isomorphism $a^{\otimes m} \otimes a^{\otimes n} \cong
a^{\otimes (m+n)}$ in `Path`. -/
@[expose] def pathObjAddIso (m : ℕ) : (n : ℕ) → (pathObj m ⊗ pathObj n ≅ pathObj (m + n))
  | 0 => ρ_ (pathObj m)
  | n + 1 =>
      (α_ (pathObj m) (pathObj n) pathMode).symm ≪≫ whiskerRightIso (pathObjAddIso m n) pathMode

private lemma eqToHom_pathObj_whiskerRight {x y : ℕ} (h : x = y) :
    eqToHom (congrArg pathObj h) ▷ pathMode =
      eqToHom (congrArg (fun k ↦ pathObj k ⊗ pathMode) h) := by
  subst h; simp

/-- Left-unit coherence for `pathObjAddIso 0 n`. -/
theorem pathObjAddIso_zero_left (n : ℕ) :
    (pathObjAddIso 0 n).hom =
      (λ_ (pathObj n)).hom ≫ eqToHom (congrArg pathObj (Nat.zero_add n).symm) := by
  induction n with
  | zero =>
    change (ρ_ (𝟙_ Path)).hom = (λ_ (𝟙_ Path)).hom ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  | succ n ih =>
    have h1 : (pathObjAddIso 0 (n + 1)).hom =
        (α_ (𝟙_ Path) (pathObj n) pathMode).inv ≫ ((pathObjAddIso 0 n).hom ▷ pathMode) := rfl
    have hcoh : (α_ (𝟙_ Path) (pathObj n) pathMode).inv ≫ ((λ_ (pathObj n)).hom ▷ pathMode) =
        (λ_ (pathObj n ⊗ pathMode)).hom := by monoidal
    rw [h1, ih]
    change (α_ (𝟙_ Path) (pathObj n) pathMode).inv ≫
        (((λ_ (pathObj n)).hom ≫ eqToHom (congrArg pathObj (Nat.zero_add n).symm)) ▷ pathMode) =
      (λ_ (pathObj n ⊗ pathMode)).hom ≫
        eqToHom (congrArg (fun k ↦ pathObj k ⊗ pathMode) (Nat.zero_add n).symm)
    rw [comp_whiskerRight, eqToHom_pathObj_whiskerRight (Nat.zero_add n).symm,
      ← Category.assoc, hcoh]

/-- Associativity coherence for `pathObjAddIso`. -/
theorem pathObjAddIso_assoc (a b c : ℕ) :
    (α_ (pathObj a) (pathObj b) (pathObj c)).hom ≫
        (pathObj a ◁ (pathObjAddIso b c).hom) ≫ (pathObjAddIso a (b + c)).hom =
      ((pathObjAddIso a b).hom ▷ pathObj c) ≫ (pathObjAddIso (a + b) c).hom ≫
        eqToHom (congrArg pathObj (Nat.add_assoc a b c)) := by
  induction c with
  | zero =>
    dsimp only [pathObjAddIso, pathObj_zero]
    change (α_ (pathObj a) (pathObj b) (𝟙_ Path)).hom ≫ (pathObj a ◁ (ρ_ (pathObj b)).hom) ≫
        (pathObjAddIso a b).hom =
      ((pathObjAddIso a b).hom ▷ 𝟙_ Path) ≫ (ρ_ (pathObj (a + b))).hom ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    rw [rightUnitor_naturality (pathObjAddIso a b).hom]
    have hcoh : (α_ (pathObj a) (pathObj b) (𝟙_ Path)).hom ≫ (pathObj a ◁ (ρ_ (pathObj b)).hom) =
        (ρ_ (pathObj a ⊗ pathObj b)).hom := by monoidal
    rw [← Category.assoc, hcoh]
  | succ c ih =>
    change (α_ (pathObj a) (pathObj b) (pathObj c ⊗ pathMode)).hom ≫
        (pathObj a ◁ ((α_ (pathObj b) (pathObj c) pathMode).inv ≫
          ((pathObjAddIso b c).hom ▷ pathMode))) ≫
        ((α_ (pathObj a) (pathObj (b + c)) pathMode).inv ≫
          ((pathObjAddIso a (b + c)).hom ▷ pathMode)) =
      ((pathObjAddIso a b).hom ▷ (pathObj c ⊗ pathMode)) ≫
        ((α_ (pathObj (a + b)) (pathObj c) pathMode).inv ≫
          ((pathObjAddIso (a + b) c).hom ▷ pathMode)) ≫
        eqToHom (congrArg pathObj (Nat.add_assoc a b (c + 1)))
    have h1 : (α_ (pathObj a) (pathObj b) (pathObj c ⊗ pathMode)).hom ≫
        (pathObj a ◁ ((α_ (pathObj b) (pathObj c) pathMode).inv ≫
          ((pathObjAddIso b c).hom ▷ pathMode))) ≫
        ((α_ (pathObj a) (pathObj (b + c)) pathMode).inv ≫
          ((pathObjAddIso a (b + c)).hom ▷ pathMode)) =
        (α_ (pathObj a ⊗ pathObj b) (pathObj c) pathMode).inv ≫
        ((((α_ (pathObj a) (pathObj b) (pathObj c)).hom ≫
          (pathObj a ◁ (pathObjAddIso b c).hom) ≫ (pathObjAddIso a (b + c)).hom)) ▷ pathMode) := by
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      have hc1 : (α_ (pathObj a) (pathObj b) (pathObj c ⊗ pathMode)).hom ≫
          (pathObj a ◁ (α_ (pathObj b) (pathObj c) pathMode).inv) =
          (α_ (pathObj a ⊗ pathObj b) (pathObj c) pathMode).inv ≫
          ((α_ (pathObj a) (pathObj b) (pathObj c)).hom ▷ pathMode) ≫
          (α_ (pathObj a) (pathObj b ⊗ pathObj c) pathMode).hom := by monoidal
      rw [reassoc_of% hc1, ← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc]
    rw [h1, ih]
    simp only [comp_whiskerRight, Category.assoc]
    rw [eqToHom_pathObj_whiskerRight (Nat.add_assoc a b c), ← associator_inv_naturality_left_assoc]
    rfl

private lemma pathEtaN_add (k₁ k₂ : ℕ) :
    (λ_ (𝟙_ Path)).inv ≫ (pathEtaN k₁ ⊗ₘ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom =
      pathEtaN (k₁ + k₂) := by
  induction k₂ with
  | zero =>
    dsimp only [pathEtaN, pathObjAddIso, pathObj_zero]
    rw [tensorHom_id, rightUnitor_naturality (pathEtaN k₁)]
    have hcoh : (λ_ (𝟙_ Path)).inv ≫ (ρ_ (𝟙_ Path)).hom = 𝟙 (𝟙_ Path) := by monoidal
    rw [← Category.assoc, hcoh, Category.id_comp]
    rfl
  | succ k₂ ih =>
    dsimp only [pathEtaN, pathObjAddIso, pathObj_succ]
    have hcoh : (λ_ (𝟙_ Path)).inv ≫ (𝟙 (𝟙_ Path) ⊗ₘ (λ_ (𝟙_ Path)).inv) ≫
        (α_ (𝟙_ Path) (𝟙_ Path) (𝟙_ Path)).inv =
        (λ_ (𝟙_ Path)).inv ≫ ((λ_ (𝟙_ Path)).inv ▷ 𝟙_ Path) := by monoidal
    calc (λ_ (𝟙_ Path)).inv ≫
          (pathEtaN k₁ ⊗ₘ ((λ_ (𝟙_ Path)).inv ≫ (pathEtaN k₂ ⊗ₘ pathEta))) ≫
          (α_ (pathObj k₁) (pathObj k₂) pathMode).inv ≫ ((pathObjAddIso k₁ k₂).hom ▷ pathMode)
        = (λ_ (𝟙_ Path)).inv ≫ (𝟙 (𝟙_ Path) ⊗ₘ (λ_ (𝟙_ Path)).inv) ≫
          (pathEtaN k₁ ⊗ₘ (pathEtaN k₂ ⊗ₘ pathEta)) ≫
          (α_ (pathObj k₁) (pathObj k₂) pathMode).inv ≫ ((pathObjAddIso k₁ k₂).hom ▷ pathMode) := by
          rw [← Category.assoc (𝟙 (𝟙_ Path) ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((λ_ (𝟙_ Path)).inv ≫ (𝟙 (𝟙_ Path) ⊗ₘ (λ_ (𝟙_ Path)).inv) ≫
            (α_ (𝟙_ Path) (𝟙_ Path) (𝟙_ Path)).inv) ≫
          (((pathEtaN k₁ ⊗ₘ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ pathEta) := by
          rw [associator_inv_naturality_assoc]
          simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (λ_ (𝟙_ Path)).inv ≫
          (((λ_ (𝟙_ Path)).inv ≫ (pathEtaN k₁ ⊗ₘ pathEtaN k₂) ≫
              (pathObjAddIso k₁ k₂).hom) ⊗ₘ pathEta) := by
          rw [hcoh]
          simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      _ = (λ_ (𝟙_ Path)).inv ≫ (pathEtaN (k₁ + k₂) ⊗ₘ pathEta) := by rw [ih]

/-- Compatibility of `pathMuN` with `pathObjAddIso`. -/
theorem pathMuN_add (k₁ k₂ : ℕ) :
    tensorμ (pathObj k₁) (pathObj k₂) (pathObj k₁) (pathObj k₂) ≫
        (pathMuN k₁ ⊗ₘ pathMuN k₂) ≫ (pathObjAddIso k₁ k₂).hom =
      ((pathObjAddIso k₁ k₂).hom ⊗ₘ (pathObjAddIso k₁ k₂).hom) ≫ pathMuN (k₁ + k₂) := by
  induction k₂ with
  | zero =>
    dsimp only [pathMuN, pathObjAddIso, pathObj_zero]
    have hrm := rightUnitor_monoidal (pathObj k₁) (pathObj k₁)
    have h1 : tensorμ (pathObj k₁) (𝟙_ Path) (pathObj k₁) (𝟙_ Path) ≫
        ((pathObj k₁ ⊗ pathObj k₁) ◁ (λ_ (𝟙_ Path)).hom) =
        ((ρ_ (pathObj k₁)).hom ⊗ₘ (ρ_ (pathObj k₁)).hom) ≫ (ρ_ (pathObj k₁ ⊗ pathObj k₁)).inv := by
      have h' := congrArg (fun (f : _ ⟶ pathObj k₁ ⊗ pathObj k₁) ↦
        f ≫ (ρ_ (pathObj k₁ ⊗ pathObj k₁)).inv) hrm
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'.symm
    calc tensorμ (pathObj k₁) (𝟙_ Path) (pathObj k₁) (𝟙_ Path) ≫
          (pathMuN k₁ ⊗ₘ (λ_ (𝟙_ Path)).hom) ≫ (ρ_ (pathObj k₁)).hom
        = (tensorμ (pathObj k₁) (𝟙_ Path) (pathObj k₁) (𝟙_ Path) ≫
            ((pathObj k₁ ⊗ pathObj k₁) ◁ (λ_ (𝟙_ Path)).hom)) ≫
            (pathMuN k₁ ▷ 𝟙_ Path) ≫ (ρ_ (pathObj k₁)).hom := by
          rw [tensorHom_def', Category.assoc, Category.assoc]
      _ = ((ρ_ (pathObj k₁)).hom ⊗ₘ (ρ_ (pathObj k₁)).hom) ≫
          (ρ_ (pathObj k₁ ⊗ pathObj k₁)).inv ≫ (pathMuN k₁ ▷ 𝟙_ Path) ≫ (ρ_ (pathObj k₁)).hom := by
          rw [h1, Category.assoc]
      _ = ((ρ_ (pathObj k₁)).hom ⊗ₘ (ρ_ (pathObj k₁)).hom) ≫ pathMuN k₁ := by
          rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  | succ k₂ ih =>
    dsimp only [pathMuN, pathObjAddIso, pathObj_succ]
    set A := pathObj k₁
    set B := pathObj k₂
    set M := pathMode
    set e := (pathObjAddIso k₁ k₂).hom
    calc tensorμ A (B ⊗ M) A (B ⊗ M) ≫
          (pathMuN k₁ ⊗ₘ (tensorμ B M B M ≫ (pathMuN k₂ ⊗ₘ pathMu))) ≫
          (α_ A B M).inv ≫ (e ▷ M)
        = tensorμ A (B ⊗ M) A (B ⊗ M) ≫ ((A ⊗ A) ◁ tensorμ B M B M) ≫
          (pathMuN k₁ ⊗ₘ (pathMuN k₂ ⊗ₘ pathMu)) ≫ (α_ A B M).inv ≫ (e ▷ M) := by
          rw [← Category.assoc ((A ⊗ A) ◁ tensorμ B M B M), ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp]
      _ = ((α_ A B M).inv ⊗ₘ (α_ A B M).inv) ≫ tensorμ (A ⊗ B) M (A ⊗ B) M ≫
          (tensorμ A B A B ▷ (M ⊗ M)) ≫ (α_ (A ⊗ A) (B ⊗ B) (M ⊗ M)).hom ≫
          (pathMuN k₁ ⊗ₘ (pathMuN k₂ ⊗ₘ pathMu)) ≫ (α_ A B M).inv ≫ (e ▷ M) := by
          have ham := associator_monoidal A B M A B M
          have h' : tensorμ A (B ⊗ M) A (B ⊗ M) ≫ ((A ⊗ A) ◁ tensorμ B M B M) =
              ((α_ A B M).inv ⊗ₘ (α_ A B M).inv) ≫ tensorμ (A ⊗ B) M (A ⊗ B) M ≫
                (tensorμ A B A B ▷ (M ⊗ M)) ≫ (α_ (A ⊗ A) (B ⊗ B) (M ⊗ M)).hom := by
            calc tensorμ A (B ⊗ M) A (B ⊗ M) ≫ ((A ⊗ A) ◁ tensorμ B M B M)
                = ((α_ A B M).inv ⊗ₘ (α_ A B M).inv) ≫ (((α_ A B M).hom ⊗ₘ (α_ A B M).hom) ≫
                    tensorμ A (B ⊗ M) A (B ⊗ M) ≫ ((A ⊗ A) ◁ tensorμ B M B M)) := by
                  rw [← Category.assoc ((α_ A B M).inv ⊗ₘ _), tensorHom_comp_tensorHom,
                    Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
              _ = _ := by rw [← ham]
          rw [reassoc_of% h']
      _ = ((α_ A B M).inv ⊗ₘ (α_ A B M).inv) ≫ tensorμ (A ⊗ B) M (A ⊗ B) M ≫
          ((tensorμ A B A B ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂) ≫ e) ⊗ₘ pathMu) := by
          rw [← associator_naturality_assoc, Iso.hom_inv_id_assoc]
          simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
          rw [show pathMu ≫ 𝟙 M = pathMu from Category.comp_id pathMu]
      _ = ((α_ A B M).inv ⊗ₘ (α_ A B M).inv) ≫ tensorμ (A ⊗ B) M (A ⊗ B) M ≫
          (((e ⊗ₘ e) ≫ pathMuN (k₁ + k₂)) ⊗ₘ pathMu) := by
          rw [ih]
      _ = (((α_ A B M).inv ≫ (e ▷ M)) ⊗ₘ ((α_ A B M).inv ≫ (e ▷ M))) ≫
          tensorμ (pathObj (k₁ + k₂)) M (pathObj (k₁ + k₂)) M ≫ (pathMuN (k₁ + k₂) ⊗ₘ pathMu) := by
          rw [← Category.id_comp pathMu,
            ← tensorHom_comp_tensorHom (e ⊗ₘ e) (𝟙 (M ⊗ M)) (pathMuN (k₁ + k₂)) pathMu,
            ← id_tensorHom_id M M, ← tensorμ_natural_assoc e (𝟙 M) e (𝟙 M),
            ← Category.assoc ((α_ A B M).inv ⊗ₘ _), tensorHom_comp_tensorHom, tensorHom_id,
            id_tensorHom_id, Category.id_comp]

private lemma rowDiag_append (k₁ k₂ : ℕ) (v₁ : Fin k₁ → ℂ) (v₂ : Fin k₂ → ℂ) :
    pathDelta ≫ (rowDiag k₁ v₁ ⊗ₘ rowDiag k₂ v₂) ≫ (pathObjAddIso k₁ k₂).hom =
      rowDiag (k₁ + k₂) (Fin.append v₁ v₂) := by
  induction k₂ with
  | zero =>
    dsimp only [rowDiag, pathObjAddIso, pathObj_zero]
    calc pathDelta ≫ (rowDiag k₁ v₁ ⊗ₘ pathEpsilon) ≫ (ρ_ (pathObj k₁)).hom
        = pathDelta ≫ (pathMode ◁ pathEpsilon) ≫ (rowDiag k₁ v₁ ▷ 𝟙_ Path) ≫
            (ρ_ (pathObj k₁)).hom := by
          rw [tensorHom_def', Category.assoc]
      _ = pathDelta ≫ (pathMode ◁ pathEpsilon) ≫ (ρ_ pathMode).hom ≫ rowDiag k₁ v₁ := by
          rw [rightUnitor_naturality]
      _ = rowDiag k₁ v₁ := by
          rw [← Category.assoc (pathMode ◁ pathEpsilon), ← Category.assoc pathDelta,
            pathDelta_counit_right, Category.id_comp]
      _ = rowDiag (k₁ + 0) (Fin.append v₁ v₂) := by
          congr 1; ext j
          simpa using (Fin.append_left v₁ v₂ j).symm
  | succ k₂ ih =>
    dsimp only [rowDiag, pathObjAddIso, pathObj_succ]
    calc pathDelta ≫
          (rowDiag k₁ v₁ ⊗ₘ
            (pathDelta ≫ (rowDiag k₂ (fun j ↦ v₂ j.castSucc) ⊗ₘ pathScalar (v₂ (Fin.last k₂))))) ≫
          (α_ (pathObj k₁) (pathObj k₂) pathMode).inv ≫ ((pathObjAddIso k₁ k₂).hom ▷ pathMode)
        = (pathDelta ≫ (pathMode ◁ pathDelta)) ≫
          (rowDiag k₁ v₁ ⊗ₘ (rowDiag k₂ (fun j ↦ v₂ j.castSucc) ⊗ₘ pathScalar (v₂ (Fin.last k₂)))) ≫
          (α_ (pathObj k₁) (pathObj k₂) pathMode).inv ≫ ((pathObjAddIso k₁ k₂).hom ▷ pathMode) := by
          rw [Category.assoc, ← Category.assoc (pathMode ◁ pathDelta), ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.id_comp]
      _ = pathDelta ≫ (pathDelta ▷ pathMode) ≫ (α_ pathMode pathMode pathMode).hom ≫
          (α_ pathMode pathMode pathMode).inv ≫
          ((rowDiag k₁ v₁ ⊗ₘ rowDiag k₂ (fun j ↦ v₂ j.castSucc)) ⊗ₘ pathScalar (v₂ (Fin.last k₂))) ≫
          ((pathObjAddIso k₁ k₂).hom ▷ pathMode) := by
          rw [← pathDelta_assoc, ← associator_inv_naturality_assoc]
          simp only [Category.assoc]
      _ = pathDelta ≫
          ((pathDelta ≫ (rowDiag k₁ v₁ ⊗ₘ rowDiag k₂ (fun j ↦ v₂ j.castSucc)) ≫
              (pathObjAddIso k₁ k₂).hom) ⊗ₘ pathScalar (v₂ (Fin.last k₂))) := by
          rw [Iso.hom_inv_id_assoc]
          simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
      _ = pathDelta ≫
          (rowDiag (k₁ + k₂) (Fin.append v₁ (fun j ↦ v₂ j.castSucc)) ⊗ₘ
            pathScalar (v₂ (Fin.last k₂))) := by rw [ih]
      _ = pathDelta ≫
          (rowDiag (k₁ + k₂) (fun j ↦ Fin.append v₁ v₂ j.castSucc) ⊗ₘ
            pathScalar (Fin.append v₁ v₂ (Fin.last (k₁ + k₂)))) := by
          congr 2
          · congr 1
            ext j
            refine Fin.addCases ?_ ?_ j
            · intro i
              have hc : (Fin.castAdd k₂ i).castSucc = Fin.castAdd (k₂ + 1) i := by ext; rfl
              rw [Fin.append_left, hc, Fin.append_left]
            · intro i
              have hc : (Fin.natAdd k₁ i).castSucc = Fin.natAdd k₁ i.castSucc := by ext; rfl
              rw [Fin.append_right, hc, Fin.append_right]
          · congr 1
            have hlast : Fin.last (k₁ + k₂) = Fin.natAdd k₁ (Fin.last k₂) := by
              ext; simp [Fin.last]
            rw [hlast, Fin.append_right]

private lemma rowDiag_append_zero_right (k₁ k₂ : ℕ) (v : Fin k₁ → ℂ) :
    rowDiag (k₁ + k₂) (Fin.append v (0 : Fin k₂ → ℂ)) =
      rowDiag k₁ v ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
  rw [← rowDiag_append, rowDiag_zero]
  have h1 : pathDelta ≫ (rowDiag k₁ v ⊗ₘ (pathEpsilon ≫ pathEtaN k₂)) =
      rowDiag k₁ v ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) := by
    calc pathDelta ≫ (rowDiag k₁ v ⊗ₘ (pathEpsilon ≫ pathEtaN k₂))
        = pathDelta ≫ (pathMode ◁ pathEpsilon) ≫ (rowDiag k₁ v ▷ 𝟙_ Path) ≫
            (pathObj k₁ ◁ pathEtaN k₂) := by
          rw [tensorHom_def', whiskerLeft_comp_assoc, ← whisker_exchange]
      _ = pathDelta ≫ (pathMode ◁ pathEpsilon) ≫ (ρ_ pathMode).hom ≫ rowDiag k₁ v ≫
            (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) := by
          have hn := rightUnitor_naturality (rowDiag k₁ v)
          have h' : rowDiag k₁ v ▷ 𝟙_ Path =
              (ρ_ pathMode).hom ≫ rowDiag k₁ v ≫ (ρ_ (pathObj k₁)).inv := by
            rw [← Category.assoc (ρ_ pathMode).hom, ← hn, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
          rw [h']
          simp only [Category.assoc]
      _ = rowDiag k₁ v ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) := by
          rw [← Category.assoc (pathMode ◁ pathEpsilon), ← Category.assoc pathDelta,
            pathDelta_counit_right, Category.id_comp]
  rw [← Category.assoc pathDelta, h1, Category.assoc, Category.assoc]

private lemma rowDiag_append_zero_left (k₁ k₂ : ℕ) (v : Fin k₂ → ℂ) :
    rowDiag (k₁ + k₂) (Fin.append (0 : Fin k₁ → ℂ) v) =
      rowDiag k₂ v ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
  rw [← rowDiag_append, rowDiag_zero]
  have h1 : pathDelta ≫ ((pathEpsilon ≫ pathEtaN k₁) ⊗ₘ rowDiag k₂ v) =
      rowDiag k₂ v ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) := by
    calc pathDelta ≫ ((pathEpsilon ≫ pathEtaN k₁) ⊗ₘ rowDiag k₂ v)
        = pathDelta ≫ (pathEpsilon ▷ pathMode) ≫ (𝟙_ Path ◁ rowDiag k₂ v) ≫
            (pathEtaN k₁ ▷ pathObj k₂) := by
          rw [tensorHom_def, comp_whiskerRight_assoc, whisker_exchange]
      _ = pathDelta ≫ (pathEpsilon ▷ pathMode) ≫ (λ_ pathMode).hom ≫ rowDiag k₂ v ≫
            (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) := by
          have hn := leftUnitor_naturality (rowDiag k₂ v)
          have h' : 𝟙_ Path ◁ rowDiag k₂ v =
              (λ_ pathMode).hom ≫ rowDiag k₂ v ≫ (λ_ (pathObj k₂)).inv := by
            rw [← Category.assoc (λ_ pathMode).hom, ← hn, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
          rw [h']
          simp only [Category.assoc]
      _ = rowDiag k₂ v ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) := by
          rw [← Category.assoc (pathEpsilon ▷ pathMode), ← Category.assoc pathDelta,
            pathDelta_counit_left, Category.id_comp]
  rw [← Category.assoc pathDelta, h1, Category.assoc, Category.assoc]

private lemma pathMuN_right_pad (k₁ k₂ : ℕ) :
    (((ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ
        ((ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom)) ≫
      pathMuN (k₁ + k₂) =
    pathMuN k₁ ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫
      (pathObjAddIso k₁ k₂).hom := by
  set X := pathObj k₁
  set Y := pathObj k₂
  calc (((ρ_ X).inv ≫ (X ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ
          ((ρ_ X).inv ≫ (X ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom)) ≫
        pathMuN (k₁ + k₂)
      = (((ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ pathEtaN k₂))) ≫
        ((pathObjAddIso k₁ k₂).hom ⊗ₘ (pathObjAddIso k₁ k₂).hom) ≫ pathMuN (k₁ + k₂) := by
        simp only [← tensorHom_comp_tensorHom, Category.assoc]
    _ = (((ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ pathEtaN k₂))) ≫
        tensorμ X Y X Y ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [← pathMuN_add k₁ k₂]
    _ = ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ X (𝟙_ Path) X (𝟙_ Path) ≫
        (pathMuN k₁ ⊗ₘ ((pathEtaN k₂ ⊗ₘ pathEtaN k₂) ≫ pathMuN k₂)) ≫
        (pathObjAddIso k₁ k₂).hom := by
        rw [← tensorHom_comp_tensorHom (ρ_ X).inv (ρ_ X).inv (X ◁ pathEtaN k₂) (X ◁ pathEtaN k₂),
          Category.assoc, ← id_tensorHom, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          id_tensorHom_id, Category.id_comp]
    _ = ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ X (𝟙_ Path) X (𝟙_ Path) ≫
        ((X ⊗ X) ◁ (λ_ (𝟙_ Path)).hom) ≫ (pathMuN k₁ ⊗ₘ pathEtaN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
        rw [← pathEtaN_comp_pathMuN k₂,
          ← Category.assoc ((X ⊗ X) ◁ (λ_ (𝟙_ Path)).hom), ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.id_comp]
    _ = (ρ_ (X ⊗ X)).inv ≫ (pathMuN k₁ ▷ 𝟙_ Path) ≫ (X ◁ pathEtaN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
        have hrm := rightUnitor_monoidal X X
        have h1 : ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ X (𝟙_ Path) X (𝟙_ Path) ≫
            ((X ⊗ X) ◁ (λ_ (𝟙_ Path)).hom) = (ρ_ (X ⊗ X)).inv := by
          calc ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ X (𝟙_ Path) X (𝟙_ Path) ≫
                ((X ⊗ X) ◁ (λ_ (𝟙_ Path)).hom)
              = ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ (tensorμ X (𝟙_ Path) X (𝟙_ Path) ≫
                  ((X ⊗ X) ◁ (λ_ (𝟙_ Path)).hom) ≫ (ρ_ (X ⊗ X)).hom) ≫ (ρ_ (X ⊗ X)).inv := by
                simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = ((ρ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((ρ_ X).hom ⊗ₘ (ρ_ X).hom) ≫ (ρ_ (X ⊗ X)).inv := by
                rw [← hrm]
            _ = (ρ_ (X ⊗ X)).inv := by
                rw [← Category.assoc ((ρ_ X).inv ⊗ₘ _), tensorHom_comp_tensorHom,
                  Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
        rw [← Category.assoc (tensorμ X (𝟙_ Path) X (𝟙_ Path)),
          ← Category.assoc ((ρ_ X).inv ⊗ₘ (ρ_ X).inv), h1, tensorHom_def, Category.assoc]
    _ = pathMuN k₁ ≫ (ρ_ X).inv ≫ (X ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [← rightUnitor_inv_naturality_assoc]

private lemma pathMuN_left_pad (k₁ k₂ : ℕ) :
    (((λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ
        ((λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫ (pathObjAddIso k₁ k₂).hom)) ≫
      pathMuN (k₁ + k₂) =
    pathMuN k₂ ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫
      (pathObjAddIso k₁ k₂).hom := by
  set X := pathObj k₁
  set Y := pathObj k₂
  calc (((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ
          ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y) ≫ (pathObjAddIso k₁ k₂).hom)) ≫
        pathMuN (k₁ + k₂)
      = (((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y)) ⊗ₘ ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
        ((pathObjAddIso k₁ k₂).hom ⊗ₘ (pathObjAddIso k₁ k₂).hom) ≫ pathMuN (k₁ + k₂) := by
        simp only [← tensorHom_comp_tensorHom, Category.assoc]
    _ = (((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y)) ⊗ₘ ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
        tensorμ X Y X Y ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [← pathMuN_add k₁ k₂]
    _ = ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ Path) Y (𝟙_ Path) Y ≫
        (((pathEtaN k₁ ⊗ₘ pathEtaN k₁) ≫ pathMuN k₁) ⊗ₘ pathMuN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
        rw [← tensorHom_comp_tensorHom (λ_ Y).inv (λ_ Y).inv (pathEtaN k₁ ▷ Y) (pathEtaN k₁ ▷ Y),
          Category.assoc, ← tensorHom_id, tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          id_tensorHom_id, Category.id_comp]
    _ = ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ Path) Y (𝟙_ Path) Y ≫
        ((λ_ (𝟙_ Path)).hom ▷ (Y ⊗ Y)) ≫ (pathEtaN k₁ ⊗ₘ pathMuN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
        rw [← pathEtaN_comp_pathMuN k₁,
          ← Category.assoc ((λ_ (𝟙_ Path)).hom ▷ (Y ⊗ Y)), ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.id_comp]
    _ = (λ_ (Y ⊗ Y)).inv ≫ (𝟙_ Path ◁ pathMuN k₂) ≫ (pathEtaN k₁ ▷ Y) ≫
        (pathObjAddIso k₁ k₂).hom := by
        have hlm := leftUnitor_monoidal Y Y
        have h1 : ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ Path) Y (𝟙_ Path) Y ≫
            ((λ_ (𝟙_ Path)).hom ▷ (Y ⊗ Y)) = (λ_ (Y ⊗ Y)).inv := by
          calc ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ (𝟙_ Path) Y (𝟙_ Path) Y ≫
                ((λ_ (𝟙_ Path)).hom ▷ (Y ⊗ Y))
              = ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ (tensorμ (𝟙_ Path) Y (𝟙_ Path) Y ≫
                  ((λ_ (𝟙_ Path)).hom ▷ (Y ⊗ Y)) ≫ (λ_ (Y ⊗ Y)).hom) ≫ (λ_ (Y ⊗ Y)).inv := by
                simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = ((λ_ Y).inv ⊗ₘ (λ_ Y).inv) ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) ≫ (λ_ (Y ⊗ Y)).inv := by
                rw [← hlm]
            _ = (λ_ (Y ⊗ Y)).inv := by
                rw [← Category.assoc ((λ_ Y).inv ⊗ₘ _), tensorHom_comp_tensorHom,
                  Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
        rw [← Category.assoc (tensorμ (𝟙_ Path) Y (𝟙_ Path) Y),
          ← Category.assoc ((λ_ Y).inv ⊗ₘ (λ_ Y).inv), h1, tensorHom_def', Category.assoc]
    _ = pathMuN k₂ ≫ (λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [← leftUnitor_inv_naturality_assoc]

/-- Right zero-column padding for `matrixDiag`. -/
theorem matrixDiag_zero_right (m k₁ k₂ : ℕ) (A : Matrix (Fin m) (Fin k₁) ℂ) :
    matrixDiag m (k₁ + k₂) (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ)) =
      matrixDiag m k₁ A ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
  induction m with
  | zero =>
    dsimp only [matrixDiag, pathObj_zero]
    calc pathEtaN (k₁ + k₂)
        = (λ_ (𝟙_ Path)).inv ≫ (pathEtaN k₁ ⊗ₘ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom :=
          (pathEtaN_add k₁ k₂).symm
      _ = (ρ_ (𝟙_ Path)).inv ≫ (pathEtaN k₁ ▷ 𝟙_ Path) ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫
          (pathObjAddIso k₁ k₂).hom := by
          rw [tensorHom_def, Category.assoc]
          have hlu : (λ_ (𝟙_ Path)).inv = (ρ_ (𝟙_ Path)).inv := by monoidal
          rw [hlu]
      _ = pathEtaN k₁ ≫ (ρ_ (pathObj k₁)).inv ≫ (pathObj k₁ ◁ pathEtaN k₂) ≫
          (pathObjAddIso k₁ k₂).hom := by
          rw [← rightUnitor_inv_naturality_assoc]
  | succ m ih =>
    dsimp only [matrixDiag, pathObj_succ]
    have hA : (Matrix.of fun (i : Fin m) (j : Fin (k₁ + k₂)) ↦
        (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ)) i.castSucc j) =
        Matrix.of fun i ↦ Fin.append ((Matrix.of fun i j ↦ A i.castSucc j) i)
          (0 : Fin k₂ → ℂ) := rfl
    have hr : (fun j : Fin (k₁ + k₂) ↦
        (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ)) (Fin.last m) j) =
        Fin.append (fun j ↦ A (Fin.last m) j) (0 : Fin k₂ → ℂ) := rfl
    rw [hA, hr, ih (Matrix.of fun i j ↦ A i.castSucc j),
      rowDiag_append_zero_right k₁ k₂ (fun j ↦ A (Fin.last m) j),
      ← tensorHom_comp_tensorHom, Category.assoc, pathMuN_right_pad k₁ k₂, ← Category.assoc]

/-- Left zero-column padding for `matrixDiag`. -/
theorem matrixDiag_zero_left (m k₁ k₂ : ℕ) (B : Matrix (Fin m) (Fin k₂) ℂ) :
    matrixDiag m (k₁ + k₂) (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i)) =
      matrixDiag m k₂ B ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫
        (pathObjAddIso k₁ k₂).hom := by
  induction m with
  | zero =>
    dsimp only [matrixDiag, pathObj_zero]
    calc pathEtaN (k₁ + k₂)
        = (λ_ (𝟙_ Path)).inv ≫ (pathEtaN k₁ ⊗ₘ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom :=
          (pathEtaN_add k₁ k₂).symm
      _ = (λ_ (𝟙_ Path)).inv ≫ (𝟙_ Path ◁ pathEtaN k₂) ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫
          (pathObjAddIso k₁ k₂).hom := by
          rw [tensorHom_def', Category.assoc]
      _ = pathEtaN k₂ ≫ (λ_ (pathObj k₂)).inv ≫ (pathEtaN k₁ ▷ pathObj k₂) ≫
          (pathObjAddIso k₁ k₂).hom := by
          rw [← leftUnitor_inv_naturality_assoc]
  | succ m ih =>
    dsimp only [matrixDiag, pathObj_succ]
    have hB : (Matrix.of fun (i : Fin m) (j : Fin (k₁ + k₂)) ↦
        (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i)) i.castSucc j) =
        Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ)
          ((Matrix.of fun i j ↦ B i.castSucc j) i) := rfl
    have hr : (fun j : Fin (k₁ + k₂) ↦
        (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i)) (Fin.last m) j) =
        Fin.append (0 : Fin k₁ → ℂ) (fun j ↦ B (Fin.last m) j) := rfl
    rw [hB, hr, ih (Matrix.of fun i j ↦ B i.castSucc j),
      rowDiag_append_zero_left k₁ k₂ (fun j ↦ B (Fin.last m) j),
      ← tensorHom_comp_tensorHom, Category.assoc, pathMuN_left_pad k₁ k₂, ← Category.assoc]

/-- Vertical row concatenation for `matrixDiag`. -/
theorem matrixDiag_vcat (m₁ m₂ k : ℕ)
    (A : Matrix (Fin m₁) (Fin k) ℂ) (B : Matrix (Fin m₂) (Fin k) ℂ) :
    (pathObjAddIso m₁ m₂).inv ≫ (matrixDiag m₁ k A ⊗ₘ matrixDiag m₂ k B) ≫ pathMuN k =
      matrixDiag (m₁ + m₂) k (Matrix.of (Fin.append A B)) := by
  induction m₂ with
  | zero =>
    dsimp only [pathObjAddIso, matrixDiag, pathObj_zero]
    calc (ρ_ (pathObj m₁)).inv ≫ (matrixDiag m₁ k A ⊗ₘ pathEtaN k) ≫ pathMuN k
        = (ρ_ (pathObj m₁)).inv ≫ (matrixDiag m₁ k A ▷ 𝟙_ Path) ≫ (pathObj k ◁ pathEtaN k) ≫
            pathMuN k := by rw [tensorHom_def, Category.assoc]
      _ = matrixDiag m₁ k A ≫ (ρ_ (pathObj k)).inv ≫ (pathObj k ◁ pathEtaN k) ≫ pathMuN k := by
            rw [← rightUnitor_inv_naturality_assoc]
      _ = matrixDiag m₁ k A := by rw [pathMuN_unit_right k, Category.comp_id]
      _ = matrixDiag (m₁ + 0) k (Matrix.of (Fin.append A B)) := by
            congr 1; ext i j
            have h := Fin.append_left A B i
            exact (congrFun h j).symm
  | succ m₂ ih =>
    have hinv : (pathObjAddIso m₁ (m₂ + 1)).inv =
        ((pathObjAddIso m₁ m₂).inv ▷ pathMode) ≫ (α_ (pathObj m₁) (pathObj m₂) pathMode).hom := rfl
    dsimp only [Nat.add_succ, matrixDiag, pathObj_succ]
    rw [hinv, Category.assoc]
    set X := matrixDiag m₁ k A
    set Y := matrixDiag m₂ k (Matrix.of fun i j ↦ B i.castSucc j)
    set r := rowDiag k (fun j ↦ B (Fin.last m₂) j)
    calc ((pathObjAddIso m₁ m₂).inv ▷ pathMode) ≫ (α_ (pathObj m₁) (pathObj m₂) pathMode).hom ≫
          (X ⊗ₘ ((Y ⊗ₘ r) ≫ pathMuN k)) ≫ pathMuN k
        = ((pathObjAddIso m₁ m₂).inv ▷ pathMode) ≫ (α_ (pathObj m₁) (pathObj m₂) pathMode).hom ≫
          (X ⊗ₘ (Y ⊗ₘ r)) ≫ (pathObj k ◁ pathMuN k) ≫ pathMuN k := by
          rw [← Category.assoc (X ⊗ₘ (Y ⊗ₘ r)), ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id]
      _ = ((pathObjAddIso m₁ m₂).inv ▷ pathMode) ≫ ((X ⊗ₘ Y) ⊗ₘ r) ≫
          (α_ (pathObj k) (pathObj k) (pathObj k)).hom ≫ (pathObj k ◁ pathMuN k) ≫ pathMuN k := by
          rw [← associator_naturality_assoc]
      _ = ((pathObjAddIso m₁ m₂).inv ▷ pathMode) ≫ ((X ⊗ₘ Y) ⊗ₘ r) ≫
          (pathMuN k ▷ pathObj k) ≫ pathMuN k := by
          rw [← pathMuN_assoc k]
      _ = (((pathObjAddIso m₁ m₂).inv ≫ (X ⊗ₘ Y) ≫ pathMuN k) ⊗ₘ r) ≫ pathMuN k := by
          rw [← tensorHom_id, ← tensorHom_id,
            ← Category.assoc ((pathObjAddIso m₁ m₂).inv ⊗ₘ 𝟙 pathMode),
            tensorHom_comp_tensorHom, Category.id_comp,
            ← Category.assoc _ (pathMuN k ⊗ₘ 𝟙 (pathObj k)),
            tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
      _ = (matrixDiag (m₁ + m₂) k (Matrix.of (Fin.append A (Matrix.of fun i j ↦ B i.castSucc j))) ⊗ₘ
            r) ≫ pathMuN k := by
          rw [ih]
      _ = (matrixDiag (m₁ + m₂) k (Matrix.of fun i j ↦ (Matrix.of (Fin.append A B)) i.castSucc j) ⊗ₘ
            rowDiag k (fun j ↦ (Matrix.of (Fin.append A B)) (Fin.last (m₁ + m₂)) j)) ≫
          pathMuN k := by
          congr 2
          · congr 1
            ext i j
            refine Fin.addCases ?_ ?_ i
            · intro i'
              have hc : (Fin.castAdd m₂ i').castSucc = Fin.castAdd (m₂ + 1) i' := by ext; rfl
              simp only [Matrix.of_apply, hc]
              exact (congrFun (Fin.append_left A (Matrix.of fun i j ↦ B i.castSucc j) i') j).trans
                (congrFun (Fin.append_left A B i') j).symm
            · intro i'
              have hc : (Fin.natAdd m₁ i').castSucc = Fin.natAdd m₁ i'.castSucc := by ext; rfl
              simp only [Matrix.of_apply, hc]
              exact (congrFun (Fin.append_right A (Matrix.of fun i j ↦ B i.castSucc j) i') j).trans
                (congrFun (Fin.append_right A B i'.castSucc) j).symm
          · dsimp only [r]
            congr 1
            ext j
            have hlast : Fin.last (m₁ + m₂) = Fin.natAdd m₁ (Fin.last m₂) := by
              ext; simp [Fin.last]
            simp only [Matrix.of_apply, hlast]
            exact (congrFun (Fin.append_right A B (Fin.last m₂)) j).symm

private lemma blockDiag_eq_vcat {m₁ k₁ m₂ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ) :
    blockDiag A B =
      Matrix.of (Fin.append (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ))
        (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i))) := by
  have hL : ∀ i' : Fin m₁,
      Fin.append (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ))
        (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i)) (Fin.castAdd m₂ i') =
      Fin.append (A i') (0 : Fin k₂ → ℂ) := fun i' ↦ Fin.append_left _ _ i'
  have hR : ∀ i' : Fin m₂,
      Fin.append (Matrix.of fun i ↦ Fin.append (A i) (0 : Fin k₂ → ℂ))
        (Matrix.of fun i ↦ Fin.append (0 : Fin k₁ → ℂ) (B i)) (Fin.natAdd m₁ i') =
      Fin.append (0 : Fin k₁ → ℂ) (B i') := fun i' ↦ Fin.append_right _ _ i'
  ext i j
  refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i <;>
    refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
  · simp [blockDiag_apply, hL, Fin.append_left]
  · simp [blockDiag_apply, hL, Fin.append_right]
  · simp [blockDiag_apply, hR, Fin.append_left]
  · simp [blockDiag_apply, hR, Fin.append_right]

/-- Tensor product of bipartite matrix normal forms in `Path` corresponds to `blockDiag`. -/
theorem matrixDiag_blockDiag (m₁ k₁ m₂ k₂ : ℕ)
    (A : Matrix (Fin m₁) (Fin k₁) ℂ) (B : Matrix (Fin m₂) (Fin k₂) ℂ) :
    (pathObjAddIso m₁ m₂).inv ≫ (matrixDiag m₁ k₁ A ⊗ₘ matrixDiag m₂ k₂ B) ≫
        (pathObjAddIso k₁ k₂).hom =
      matrixDiag (m₁ + m₂) (k₁ + k₂) (blockDiag A B) := by
  rw [blockDiag_eq_vcat, ← matrixDiag_vcat, matrixDiag_zero_right, matrixDiag_zero_left]
  set X := pathObj k₁
  set Y := pathObj k₂
  set f : pathObj m₁ ⟶ X := matrixDiag m₁ k₁ A
  set g : pathObj m₂ ⟶ Y := matrixDiag m₂ k₂ B
  have hmid : (((ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
      tensorμ X Y X Y ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂) = 𝟙 (X ⊗ Y) := by
    have h1 : (((ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
        tensorμ X Y X Y =
        ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ Path) (𝟙_ Path) Y ≫
          ((X ◁ pathEtaN k₁) ⊗ₘ (pathEtaN k₂ ▷ Y)) := by
      rw [← tensorHom_comp_tensorHom (ρ_ X).inv (λ_ Y).inv (X ◁ pathEtaN k₂) (pathEtaN k₁ ▷ Y),
        Category.assoc, ← id_tensorHom, ← tensorHom_id, tensorμ_natural]
      simp only [id_tensorHom, tensorHom_id]
    have h2 : ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ Path) (𝟙_ Path) Y =
        (ρ_ X).inv ⊗ₘ (λ_ Y).inv := by
      dsimp only [tensorμ]
      rw [CategoryTheory.braiding_tensorUnit_left]
      monoidal
    rw [← Category.assoc _ (tensorμ X Y X Y), h1, ← Category.assoc ((ρ_ X).inv ⊗ₘ _), h2,
      Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      pathMuN_unit_right k₁, pathMuN_unit_left k₂, id_tensorHom_id]
  calc (pathObjAddIso m₁ m₂).inv ≫ (f ⊗ₘ g) ≫ (pathObjAddIso k₁ k₂).hom
      = (pathObjAddIso m₁ m₂).inv ≫ (f ⊗ₘ g) ≫ 𝟙 (X ⊗ Y) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [Category.id_comp]
    _ = (pathObjAddIso m₁ m₂).inv ≫ (f ⊗ₘ g) ≫
          ((((ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ ((λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
            tensorμ X Y X Y ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂)) ≫ (pathObjAddIso k₁ k₂).hom := by
        rw [hmid]
    _ = (pathObjAddIso m₁ m₂).inv ≫
          ((f ≫ (ρ_ X).inv ≫ (X ◁ pathEtaN k₂)) ⊗ₘ (g ≫ (λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y))) ≫
          ((pathObjAddIso k₁ k₂).hom ⊗ₘ (pathObjAddIso k₁ k₂).hom) ≫ pathMuN (k₁ + k₂) := by
        simp only [Category.assoc]
        rw [show tensorμ X Y X Y ≫ (pathMuN k₁ ⊗ₘ pathMuN k₂) ≫ (pathObjAddIso k₁ k₂).hom =
            ((pathObjAddIso k₁ k₂).hom ⊗ₘ (pathObjAddIso k₁ k₂).hom) ≫ pathMuN (k₁ + k₂) from
              pathMuN_add k₁ k₂,
          ← Category.assoc (f ⊗ₘ g), tensorHom_comp_tensorHom]
    _ = (pathObjAddIso m₁ m₂).inv ≫
          ((f ≫ (ρ_ X).inv ≫ (X ◁ pathEtaN k₂) ≫ (pathObjAddIso k₁ k₂).hom) ⊗ₘ
            (g ≫ (λ_ Y).inv ≫ (pathEtaN k₁ ▷ Y) ≫ (pathObjAddIso k₁ k₂).hom)) ≫
          pathMuN (k₁ + k₂) := by
        rw [← Category.assoc _ ((pathObjAddIso k₁ k₂).hom ⊗ₘ _), tensorHom_comp_tensorHom]
        simp only [Category.assoc]

private lemma matrixDiag_one_mode :
    matrixDiag 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) = 𝟙 (pathObj 1) := by
  have hc : pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar 1) = (λ_ pathMode).inv := by
    rw [pathScalar_one, tensorHom_id]
    have h := congrArg (· ≫ (λ_ pathMode).inv) pathDelta_counit_left
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h
  let e : 𝟙_ Path ⟶ 𝟙_ Path ⊗ pathMode := pathEtaN 1
  let f : pathMode ⟶ 𝟙_ Path ⊗ pathMode :=
    rowDiag 1 (fun j ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) (Fin.last 0) j)
  let μ : (𝟙_ Path ⊗ pathMode) ⊗ (𝟙_ Path ⊗ pathMode) ⟶ 𝟙_ Path ⊗ pathMode := pathMuN 1
  have hrow : f = (λ_ pathMode).inv := by
    dsimp only [f, rowDiag]
    change pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar 1) = (λ_ pathMode).inv
    exact hc
  have htri : 𝟙_ Path ◁ (λ_ pathMode).inv = (λ_ (𝟙_ Path ⊗ pathMode)).inv := by monoidal
  have hunit : (λ_ (𝟙_ Path ⊗ pathMode)).inv ≫ (e ▷ (𝟙_ Path ⊗ pathMode)) ≫ μ =
      𝟙 (𝟙_ Path ⊗ pathMode) := pathMuN_unit_left 1
  change (e ⊗ₘ f) ≫ μ = 𝟙 (𝟙_ Path ⊗ pathMode)
  rw [hrow, tensorHom_def', Category.assoc, htri]
  exact hunit

/-- The bipartite normal form of the identity matrix is the identity morphism in `Path`. -/
theorem matrixDiag_one (m : ℕ) :
    matrixDiag m m (1 : Matrix (Fin m) (Fin m) ℂ) = 𝟙 (pathObj m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
        blockDiag (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i <;>
        refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
      · simp [blockDiag_apply, Matrix.one_apply, Fin.ext_iff]
      · have hne : Fin.castAdd 1 i' ≠ Fin.natAdd m j' := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [blockDiag_apply, hne]
      · have hne : Fin.natAdd m i' ≠ Fin.castAdd 1 j' := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [blockDiag_apply, hne]
      · fin_cases i'; fin_cases j'
        simp [blockDiag_apply]
    rw [h1, ← matrixDiag_blockDiag m m 1 1 1 1, ih, matrixDiag_one_mode]
    simp

/-- A value-preserving reindexing matrix normalizes to `eqToHom (congrArg pathObj h)`. -/
theorem matrixDiag_reindex_val {m n : ℕ} (h : m = n) (e : Fin m ≃ Fin n)
    (he : ∀ i : Fin m, (e i).val = i.val) :
    matrixDiag m n (reindexMatrix e) = eqToHom (congrArg pathObj h) := by
  subst h
  have heq : e = Equiv.refl (Fin m) := by
    ext i; exact he i
  subst heq
  have h1 : reindexMatrix (Equiv.refl (Fin m)) = (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [reindexMatrix_apply, Matrix.one_apply, hij]
  rw [h1, matrixDiag_one]
  simp


end Papers.arxiv_2204_12985
