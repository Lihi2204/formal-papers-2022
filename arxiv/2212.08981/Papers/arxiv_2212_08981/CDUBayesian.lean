module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2212_08981.CDUSyntax

/-!
# Bayesian Network and CDU Functor Correspondence

This module formalizes the syntactic evaluation of `SynCat D` in `FinStoch` and the categorical
causal modeling correspondence in Sridhar Mahadevan, *A Layered Architecture for Universal
Causality* (`arXiv:2212.08981v1`), Subsection *Example: Simplicial Objects over String Diagrams*,
connecting finite Bayesian networks on a directed graph `D` with symmetric monoidal
copy-discard-uniform (CDU) functors from `SynCat D` into `FinStoch` (following Jacobs, Kissinger,
and Zanasi).

## Main declarations

* `Papers.arxiv_2212_08981.listFoldObj`, `listTensorObj`, `cduFunctorOfMechanisms`: Canonical
  monoidal object assignments and universal CDU functor evaluation from local mechanism matrices
  `listTensorObj α (paList D v) ⟶ α v`.
* `Papers.arxiv_2212_08981.FiniteBayesianNetwork`, `CanonicalCDUFunctor`, `AnchoredCDUFunctor`,
  `bayesianNetworkEquivCDUFunctor`, `cptFamilyEquivAnchoredCDUFunctor`,
  `cduFunctorCoherenceIso`: Bijective correspondence between Bayesian networks on `D` and canonical
  CDU functors `SynCat D → FinStoch`, anchored CPT-family equivalence, and monoidal natural
  isomorphism coherence for arbitrary CDU functors `SynCat D → FinStoch`.
* `Papers.arxiv_2212_08981.cduMechanismHom`, `bayesianJointDist_eq_prod_cduMechanism`,
  `colliderXorBayesianNetwork`, `exists_nontrivial_cduBayesian_collider`: Product-of-mechanisms
  recovery of `ProbabilityTheory.bayesianJointDist` and concrete non-vacuity on the 3-node XOR
  collider DAG.

## Source correspondence

* `uci.tex`, lines 783–799 (`\label{ucla-string}`, equation on line
  784 for joint Bayesian network factorization and Theorem 1 on lines 794–799 for the 1-to-1
  correspondence between Bayesian networks on a DAG $G$ and CDU functors
  $F : \mathbf{Syn}_G \to \mathbf{Stoch}$).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory MonoidalCategory CopyDiscardCategory ComonObj
open scoped BigOperators Kronecker Matrix

universe u

section SyntacticEvaluation

/-- Right-nested tensor product `α v₁ ⊗ (α v₂ ⊗ ⋯ ⊗ I)` in `FinStoch` associated to a vertex list.
-/
@[expose] noncomputable def listFoldObj {V : Type u} (α : V → FinStoch.{u}) : List V → FinStoch.{u}
  | [] => 𝟙_ FinStoch.{u}
  | v :: L => α v ⊗ listFoldObj α L

private def tupleAppendEquiv {V : Type u} (α : V → FinStoch.{u}) : (L₁ L₂ : List V) →
    ((listFoldObj α L₁).carrier × (listFoldObj α L₂).carrier) ≃ (listFoldObj α (L₁ ++ L₂)).carrier
  | [], L₂ => Equiv.punitProd (listFoldObj α L₂).carrier
  | v :: L, L₂ =>
      (Equiv.prodAssoc (α v).carrier (listFoldObj α L).carrier (listFoldObj α L₂).carrier).trans
        (Equiv.prodCongr (Equiv.refl (α v).carrier) (tupleAppendEquiv α L L₂))

private noncomputable def μFoldIso {V : Type u} (α : V → FinStoch.{u}) (L₁ L₂ : List V) :
    listFoldObj α L₁ ⊗ listFoldObj α L₂ ≅ listFoldObj α (L₁ ++ L₂) :=
  FinStoch.equivIso (tupleAppendEquiv α L₁ L₂)
private abbrev foldCast {V : Type u} (α : V → FinStoch.{u}) {L₁ L₂ : List V} (h : L₁ = L₂) :
    (listFoldObj α L₁).carrier → (listFoldObj α L₂).carrier :=
  cast (congrArg FinStoch.carrier (congrArg (listFoldObj α) h))
private lemma foldCast_symm_eq {V : Type u} (α : V → FinStoch.{u}) {L₁ L₂ : List V} (h : L₁ = L₂)
    {x : (listFoldObj α L₁).carrier} {y : (listFoldObj α L₂).carrier}
    (heq : foldCast α h x = y) : x = foldCast α h.symm y := by cases h; exact heq
private lemma foldCast_cons {V : Type u} (α : V → FinStoch.{u}) (v : V) {M₁ M₂ : List V}
    (h : M₁ = M₂) (a : (α v).carrier) (w : (listFoldObj α M₁).carrier) :
    foldCast α (congrArg (v :: ·) h) (a, w) = (a, foldCast α h w) := by cases h; rfl
private lemma tupleAppendEquiv_assoc {V : Type u} (α : V → FinStoch.{u}) :
    ∀ (L₁ L₂ L₃ : List V) (x : (listFoldObj α L₁).carrier)
      (y : (listFoldObj α L₂).carrier) (z : (listFoldObj α L₃).carrier),
      foldCast α (List.append_assoc L₁ L₂ L₃)
        (tupleAppendEquiv α (L₁ ++ L₂) L₃ (tupleAppendEquiv α L₁ L₂ (x, y), z)) =
        tupleAppendEquiv α L₁ (L₂ ++ L₃) (x, tupleAppendEquiv α L₂ L₃ (y, z))
  | [], _, _, ⟨⟩, _, _ => rfl
  | v :: L, L₂, L₃, ⟨a, xs⟩, y, z => (foldCast_cons α v (List.append_assoc L L₂ L₃) a _).trans
      (congrArg (a, ·) (tupleAppendEquiv_assoc α L L₂ L₃ xs y z))
private lemma tupleAppendEquiv_nil_right {V : Type u} (α : V → FinStoch.{u}) :
    ∀ (L : List V) (x : (listFoldObj α L).carrier) (u : (𝟙_ FinStoch.{u}).carrier),
      foldCast α (List.append_nil L) (tupleAppendEquiv α L [] (x, u)) = x
  | [], ⟨⟩, ⟨⟩ => rfl
  | v :: L, ⟨a, xs⟩, u => (foldCast_cons α v (List.append_nil L) a _).trans
      (congrArg (a, ·) (tupleAppendEquiv_nil_right α L xs u))
private lemma detHom_copy {A B : FinStoch.{u}} (φ : A.carrier → B.carrier) :
    FinStoch.detHom φ ≫ Δ[B] = Δ[A] ≫ (FinStoch.detHom φ ⊗ₘ FinStoch.detHom φ) :=
  FinStoch.isDet_eq (FinStoch.isDet_comp (FinStoch.isDet_detHom φ) (FinStoch.isDet_detHom _))
    (FinStoch.isDet_comp (FinStoch.isDet_detHom _)
      (FinStoch.isDet_kronecker (FinStoch.isDet_detHom φ) (FinStoch.isDet_detHom φ))) fun _ ↦ rfl
private lemma equivIso_uniform {A B : FinStoch.{u}} (e : A.carrier ≃ B.carrier) :
    CDUCategory.uniform A ≫ (FinStoch.equivIso e).hom = CDUCategory.uniform B := by
  ext b u
  rw [show (CDUCategory.uniform A ≫ (FinStoch.equivIso e).hom).mat b u =
    (CDUCategory.uniform A).mat (e.symm b) u from
      FinStoch.detHom_mul_mat_equiv_apply (CDUCategory.uniform A) e b u,
    FinStoch.uniform_mat_apply, FinStoch.uniform_mat_apply, Fintype.card_congr e]
private lemma isDet_eqToHom_fold {V : Type u} (α : V → FinStoch.{u}) {L₁ L₂ : List V}
    (h : L₁ = L₂) : FinStoch.IsDet (eqToHom (congrArg (listFoldObj α) h)) (foldCast α h) := by
  cases h; exact FinStoch.isDet_detHom id
private lemma μFold_assoc {V : Type u} (α : V → FinStoch.{u}) (L₁ L₂ L₃ : List V) :
    ((μFoldIso α L₁ L₂).hom ▷ listFoldObj α L₃) ≫ (μFoldIso α (L₁ ++ L₂) L₃).hom ≫
      eqToHom (congrArg (listFoldObj α) (List.append_assoc L₁ L₂ L₃)) =
      (α_ (listFoldObj α L₁) (listFoldObj α L₂) (listFoldObj α L₃)).hom ≫
        (listFoldObj α L₁ ◁ (μFoldIso α L₂ L₃).hom) ≫ (μFoldIso α L₁ (L₂ ++ L₃)).hom :=
  FinStoch.isDet_eq
    (FinStoch.isDet_comp (FinStoch.isDet_kronecker (FinStoch.isDet_detHom _)
      (FinStoch.isDet_detHom id)) (FinStoch.isDet_comp (FinStoch.isDet_detHom _)
        (isDet_eqToHom_fold α (List.append_assoc L₁ L₂ L₃))))
    (FinStoch.isDet_comp (FinStoch.isDet_detHom _) (FinStoch.isDet_comp
      (FinStoch.isDet_kronecker (FinStoch.isDet_detHom id) (FinStoch.isDet_detHom _))
      (FinStoch.isDet_detHom _)))
    fun ⟨⟨x, y⟩, z⟩ ↦ tupleAppendEquiv_assoc α L₁ L₂ L₃ x y z
private lemma μFold_nil_right {V : Type u} (α : V → FinStoch.{u}) (L : List V) :
    (μFoldIso α L []).hom ≫ eqToHom (congrArg (listFoldObj α) (List.append_nil L)) =
      (ρ_ (listFoldObj α L)).hom :=
  FinStoch.isDet_eq (FinStoch.isDet_comp (FinStoch.isDet_detHom _)
    (isDet_eqToHom_fold α (List.append_nil L))) (FinStoch.isDet_detHom _)
    fun ⟨x, u⟩ ↦ tupleAppendEquiv_nil_right α L x u

section
variable {V : Type u} [Fintype V] [LinearOrder V] {D : Digraph V} (α : V → FinStoch.{u})
  (m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v)
private noncomputable def evalFold :
    ∀ {L₁ L₂ : List V}, SynExpr D L₁ L₂ → (listFoldObj α L₁ ⟶ listFoldObj α L₂)
  | _, _, .id L => 𝟙 (listFoldObj α L)
  | _, _, .comp f g => evalFold f ≫ evalFold g
  | _, _, .tensor f g => (μFoldIso α _ _).inv ≫ (evalFold f ⊗ₘ evalFold g) ≫ (μFoldIso α _ _).hom
  | _, _, .braid L₁ L₂ => (μFoldIso α L₁ L₂).inv ≫ (β_ _ _).hom ≫ (μFoldIso α L₂ L₁).hom
  | _, _, .copy L => Δ[listFoldObj α L] ≫ (μFoldIso α L L).hom
  | _, _, .discard L => ε[listFoldObj α L]
  | _, _, .uniform L => CDUCategory.uniform (listFoldObj α L)
  | _, _, .mechanism v => m v ≫ (ρ_ (α v)).inv
private lemma evalFold_eqHom {L₁ L₂ : List V} (h : L₁ = L₂) :
    evalFold α m (.eqHom D h) = eqToHom (congrArg (listFoldObj α) h) := by cases h; rfl
private lemma isDet_evalFold_id (L : List V) :
    FinStoch.IsDet (evalFold α m (.id L)) id := FinStoch.isDet_detHom id
private lemma isDet_evalFold_comp {α : V → FinStoch.{u}}
    {m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v} {L₁ L₂ L₃ : List V}
    {f : SynExpr D L₁ L₂} {g : SynExpr D L₂ L₃}
    {φ : (listFoldObj α L₁).carrier → (listFoldObj α L₂).carrier}
    {ψ : (listFoldObj α L₂).carrier → (listFoldObj α L₃).carrier}
    (hf : FinStoch.IsDet (evalFold α m f) φ) (hg : FinStoch.IsDet (evalFold α m g) ψ) :
    FinStoch.IsDet (evalFold α m (.comp f g)) (ψ ∘ φ) := FinStoch.isDet_comp hf hg
private lemma isDet_evalFold_eqHom {L₁ L₂ : List V} (h : L₁ = L₂) :
    FinStoch.IsDet (evalFold α m (.eqHom D h)) (foldCast α h) := by
  cases h; exact FinStoch.isDet_detHom id
private lemma isDet_evalFold_tensor {α : V → FinStoch.{u}}
    {m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v} {L₁ M₁ L₂ M₂ : List V}
    {f : SynExpr D L₁ M₁} {g : SynExpr D L₂ M₂}
    {φ : (listFoldObj α L₁).carrier → (listFoldObj α M₁).carrier}
    {ψ : (listFoldObj α L₂).carrier → (listFoldObj α M₂).carrier}
    (hf : FinStoch.IsDet (evalFold α m f) φ) (hg : FinStoch.IsDet (evalFold α m g) ψ) :
    FinStoch.IsDet (evalFold α m (.tensor f g))
      (fun p ↦
        tupleAppendEquiv α M₁ M₂ (Prod.map φ ψ ((tupleAppendEquiv α L₁ L₂).symm p))) :=
  FinStoch.isDet_comp (FinStoch.isDet_detHom _)
    (FinStoch.isDet_comp (FinStoch.isDet_kronecker hf hg) (FinStoch.isDet_detHom _))
private lemma isDet_evalFold_braid (L₁ L₂ : List V) : FinStoch.IsDet (evalFold α m (.braid L₁ L₂))
    (fun p ↦ tupleAppendEquiv α L₂ L₁ (Prod.swap ((tupleAppendEquiv α L₁ L₂).symm p))) :=
  FinStoch.isDet_comp (FinStoch.isDet_detHom _)
    (FinStoch.isDet_comp (FinStoch.isDet_detHom _) (FinStoch.isDet_detHom _))
private lemma isDet_evalFold_copy (L : List V) :
    FinStoch.IsDet (evalFold α m (.copy L)) (fun x ↦ tupleAppendEquiv α L L (x, x)) :=
  FinStoch.isDet_comp (FinStoch.isDet_detHom _) (FinStoch.isDet_detHom _)
end

private lemma evalFold_synRel {V : Type u} [Fintype V] [LinearOrder V] {D : Digraph V}
    (α : V → FinStoch.{u}) (m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v)
    {L₁ L₂ : List V} {f g : SynExpr D L₁ L₂} (h : SynRel D f g) :
    evalFold α m f = evalFold α m g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => dsimp [evalFold]; rw [ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => dsimp [evalFold]; rw [ih₁, ih₂]
  | id_comp _ => exact Category.id_comp _
  | comp_id _ => exact Category.comp_id _
  | assoc _ _ _ => exact Category.assoc _ _ _
  | tensor_id L₁ L₂ =>
      dsimp [evalFold]; rw [id_tensorHom_id, Category.id_comp, (μFoldIso α L₁ L₂).inv_hom_id]
  | tensor_comp _ _ _ _ =>
      dsimp [evalFold]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_comp_tensorHom_assoc]
  | @tensor_assoc L₁ M₁ L₂ M₂ L₃ M₃ f₁ f₂ f₃ =>
      dsimp only [evalFold]; rw [evalFold_eqHom, evalFold_eqHom,
        ← cancel_epi (((μFoldIso α L₁ L₂).hom ▷ listFoldObj α L₃) ≫ (μFoldIso α (L₁ ++ L₂) L₃).hom)]
      have hL : (((μFoldIso α L₁ L₂).hom ▷ listFoldObj α L₃) ≫ (μFoldIso α (L₁ ++ L₂) L₃).hom) ≫
          ((μFoldIso α (L₁ ++ L₂) L₃).inv ≫ (((μFoldIso α L₁ L₂).inv ≫
            (evalFold α m f₁ ⊗ₘ evalFold α m f₂) ≫ (μFoldIso α M₁ M₂).hom) ⊗ₘ evalFold α m f₃) ≫
            (μFoldIso α (M₁ ++ M₂) M₃).hom) ≫
          eqToHom (congrArg (listFoldObj α) (List.append_assoc M₁ M₂ M₃)) =
          ((evalFold α m f₁ ⊗ₘ evalFold α m f₂) ⊗ₘ evalFold α m f₃) ≫
            (((μFoldIso α M₁ M₂).hom ▷ listFoldObj α M₃) ≫ (μFoldIso α (M₁ ++ M₂) M₃).hom ≫
              eqToHom (congrArg (listFoldObj α) (List.append_assoc M₁ M₂ M₃))) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id]
        rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc, Category.id_comp,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
      have hR : (((μFoldIso α L₁ L₂).hom ▷ listFoldObj α L₃) ≫ (μFoldIso α (L₁ ++ L₂) L₃).hom) ≫
          eqToHom (congrArg (listFoldObj α) (List.append_assoc L₁ L₂ L₃)) ≫
          ((μFoldIso α L₁ (L₂ ++ L₃)).inv ≫ (evalFold α m f₁ ⊗ₘ ((μFoldIso α L₂ L₃).inv ≫
            (evalFold α m f₂ ⊗ₘ evalFold α m f₃) ≫ (μFoldIso α M₂ M₃).hom)) ≫
            (μFoldIso α M₁ (M₂ ++ M₃)).hom) =
          (α_ (listFoldObj α L₁) (listFoldObj α L₂) (listFoldObj α L₃)).hom ≫
            (evalFold α m f₁ ⊗ₘ (evalFold α m f₂ ⊗ₘ evalFold α m f₃)) ≫
            (listFoldObj α M₁ ◁ (μFoldIso α M₂ M₃).hom) ≫ (μFoldIso α M₁ (M₂ ++ M₃)).hom := by
        simp only [Category.assoc, reassoc_of% (μFold_assoc α L₁ L₂ L₃), Iso.hom_inv_id_assoc,
          ← id_tensorHom]
        rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.hom_inv_id_assoc,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
      rw [hL, μFold_assoc, associator_naturality_assoc, hR]
  | @tensor_nil_left L M f =>
      change (λ_ (listFoldObj α L)).inv ≫ (𝟙 (𝟙_ FinStoch.{u}) ⊗ₘ evalFold α m f) ≫
        (λ_ (listFoldObj α M)).hom = evalFold α m f
      rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  | @tensor_nil_right L M f =>
      change ((μFoldIso α L []).inv ≫ (evalFold α m f ⊗ₘ 𝟙 (𝟙_ FinStoch.{u})) ≫
        (μFoldIso α M []).hom) ≫ evalFold α m (.eqHom D (List.append_nil M)) =
        evalFold α m (.eqHom D (List.append_nil L)) ≫ evalFold α m f
      erw [evalFold_eqHom, evalFold_eqHom, Category.assoc, Category.assoc, μFold_nil_right,
        tensorHom_id, rightUnitor_naturality]
      have hinv : eqToHom (congrArg (listFoldObj α) (List.append_nil L)) =
          (μFoldIso α L []).inv ≫ (ρ_ (listFoldObj α L)).hom := by
        erw [Iso.eq_inv_comp, μFold_nil_right]
      erw [hinv, Category.assoc]; rfl
  | braid_symm _ _ =>
      dsimp [evalFold]
      simp [Category.assoc, Iso.hom_inv_id_assoc, SymmetricCategory.symmetry_assoc]
  | braid_natural _ _ =>
      dsimp [evalFold]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [BraidedCategory.braiding_naturality_assoc]
  | hexagon_fwd L₁ L₂ L₃ =>
      refine FinStoch.isDet_eq
        (isDet_evalFold_comp (isDet_evalFold_eqHom α m _)
          (isDet_evalFold_comp (isDet_evalFold_braid α m _ _) (isDet_evalFold_eqHom α m _)))
        (isDet_evalFold_comp (isDet_evalFold_tensor (isDet_evalFold_braid α m _ _)
          (isDet_evalFold_id α m _)) (isDet_evalFold_comp (isDet_evalFold_eqHom α m _)
          (isDet_evalFold_tensor (isDet_evalFold_id α m _) (isDet_evalFold_braid α m _ _))))
        fun p ↦ ?_
      obtain ⟨⟨xy, z⟩, rfl⟩ := (tupleAppendEquiv α (L₁ ++ L₂) L₃).surjective p
      obtain ⟨⟨x, y⟩, rfl⟩ := (tupleAppendEquiv α L₁ L₂).surjective xy
      dsimp only [Function.comp_def, Prod.map, Prod.swap, id]
      simp only [tupleAppendEquiv_assoc, Equiv.symm_apply_apply]
  | hexagon_rev L₁ L₂ L₃ =>
      refine FinStoch.isDet_eq
        (isDet_evalFold_comp (isDet_evalFold_eqHom α m _)
          (isDet_evalFold_comp (isDet_evalFold_braid α m _ _) (isDet_evalFold_eqHom α m _)))
        (isDet_evalFold_comp (isDet_evalFold_tensor (isDet_evalFold_id α m _)
          (isDet_evalFold_braid α m _ _)) (isDet_evalFold_comp (isDet_evalFold_eqHom α m _)
          (isDet_evalFold_tensor (isDet_evalFold_braid α m _ _) (isDet_evalFold_id α m _))))
        fun p ↦ ?_
      obtain ⟨⟨x, yz⟩, rfl⟩ := (tupleAppendEquiv α L₁ (L₂ ++ L₃)).surjective p
      obtain ⟨⟨y, z⟩, rfl⟩ := (tupleAppendEquiv α L₂ L₃).surjective yz
      dsimp only [Function.comp_def, Prod.map, Prod.swap, id]
      rw [← foldCast_symm_eq α (List.append_assoc L₁ L₂ L₃)
          (tupleAppendEquiv_assoc α L₁ L₂ L₃ x y z)]; simp only [Equiv.symm_apply_apply]
      rw [← foldCast_symm_eq α (List.append_assoc L₃ L₁ L₂)
          (tupleAppendEquiv_assoc α L₃ L₁ L₂ z x y),
        ← foldCast_symm_eq α (List.append_assoc L₁ L₃ L₂)
          (tupleAppendEquiv_assoc α L₁ L₃ L₂ x z y)]; simp only [Equiv.symm_apply_apply]
  | counit_comul L =>
      have hμ : (μFoldIso α [] L).hom = (λ_ (listFoldObj α L)).hom := rfl
      change (Δ[listFoldObj α L] ≫ (μFoldIso α L L).hom) ≫ (μFoldIso α L L).inv ≫
        (ε[listFoldObj α L] ⊗ₘ 𝟙 (listFoldObj α L)) ≫ (μFoldIso α [] L).hom = 𝟙 (listFoldObj α L)
      erw [Category.assoc, Iso.hom_inv_id_assoc, hμ, tensorHom_id, ComonObj.counit_comul_assoc,
        Iso.inv_hom_id]
  | comul_counit L =>
      refine FinStoch.isDet_eq (isDet_evalFold_comp (isDet_evalFold_copy α m L)
        (isDet_evalFold_tensor (isDet_evalFold_id α m L) (FinStoch.isDet_detHom _)))
        (isDet_evalFold_eqHom α m _) fun x ↦ ?_
      dsimp only [Function.comp_def, Prod.map, id]; rw [Equiv.symm_apply_apply]
      exact foldCast_symm_eq α (List.append_nil L) (tupleAppendEquiv_nil_right α L x _)
  | comul_assoc L =>
      dsimp only [evalFold]; rw [evalFold_eqHom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, id_tensorHom, tensorHom_id]
      rw [comp_whiskerRight_assoc, μFold_assoc, whiskerLeft_comp_assoc,
        ← ComonObj.comul_assoc_assoc]
  | comul_comm _ =>
      dsimp only [evalFold]
      rw [Category.assoc, Iso.hom_inv_id_assoc, IsCommComonObj.comul_comm_assoc]
  | copy_tensor L₁ L₂ =>
      rw [SynExpr.tensorMu_def]
      refine FinStoch.isDet_eq (isDet_evalFold_copy α m (L₁ ++ L₂))
        (isDet_evalFold_comp
          (isDet_evalFold_tensor (isDet_evalFold_copy α m L₁) (isDet_evalFold_copy α m L₂))
          (isDet_evalFold_comp (isDet_evalFold_eqHom α m _) (isDet_evalFold_comp
            (isDet_evalFold_tensor (isDet_evalFold_id α m _) (isDet_evalFold_eqHom α m _))
            (isDet_evalFold_comp (isDet_evalFold_tensor (isDet_evalFold_id α m _)
                (isDet_evalFold_tensor (isDet_evalFold_braid α m _ _) (isDet_evalFold_id α m _)))
              (isDet_evalFold_comp (isDet_evalFold_tensor (isDet_evalFold_id α m _)
                (isDet_evalFold_eqHom α m _)) (isDet_evalFold_eqHom α m _))))))
        fun p ↦ ?_
      obtain ⟨⟨x, y⟩, rfl⟩ := (tupleAppendEquiv α L₁ L₂).surjective p
      dsimp only [Function.comp_def, Prod.map, Prod.swap, id]
      simp only [Equiv.symm_apply_apply, tupleAppendEquiv_assoc]
      rw [← foldCast_symm_eq α (List.append_assoc L₁ L₂ L₂)
          (tupleAppendEquiv_assoc α L₁ L₂ L₂ x y y)]; simp only [Equiv.symm_apply_apply]
      exact foldCast_symm_eq α (List.append_assoc L₁ L₂ (L₁ ++ L₂))
        (tupleAppendEquiv_assoc α L₁ L₂ (L₁ ++ L₂) x y (tupleAppendEquiv α L₁ L₂ (x, y)))
  | discard_tensor _ _ =>
      exact (MarkovCategory.eq_discard _ _).trans (MarkovCategory.eq_discard _ _).symm
  | copy_unit =>
      change Δ[𝟙_ FinStoch.{u}] ≫ (λ_ (𝟙_ FinStoch.{u})).hom = 𝟙 (𝟙_ FinStoch.{u})
      rw [CopyDiscardCategory.copy_unit, Iso.inv_hom_id]
  | discard_unit => exact CopyDiscardCategory.discard_unit
  | uniform_unit => exact CDUCategory.uniform_unit
  | uniform_tensor L₁ L₂ =>
      change CDUCategory.uniform (listFoldObj α (L₁ ++ L₂)) = (μFoldIso α [] []).inv ≫
        (CDUCategory.uniform (listFoldObj α L₁) ⊗ₘ CDUCategory.uniform (listFoldObj α L₂)) ≫
        (FinStoch.equivIso (tupleAppendEquiv α L₁ L₂)).hom
      have hμi : (μFoldIso α [] []).inv = (λ_ (𝟙_ FinStoch.{u})).inv := rfl
      rw [hμi, ← equivIso_uniform (A := listFoldObj α L₁ ⊗ listFoldObj α L₂)
        (tupleAppendEquiv α L₁ L₂), CDUCategory.uniform_tensor, Category.assoc]; rfl
  | uniform_discard L => exact CDUCategory.uniform_discard (listFoldObj α L)

private noncomputable def evalFoldFunctor {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (α : V → FinStoch.{u}) (m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v) :
    SynCat D ⥤ FinStoch.{u} where
  obj X := listFoldObj α X.toList
  map := Quot.lift (evalFold α m) fun _ _ h ↦ evalFold_synRel α m h
  map_id _ := rfl
  map_comp := Quot.ind fun _ ↦ Quot.ind fun _ ↦ rfl
private lemma evalFoldFunctor_map_eqToHom {V : Type u} [Fintype V] [LinearOrder V] {D : Digraph V}
    (α : V → FinStoch.{u}) (m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v) {X Y : SynCat D}
    (h : X = Y) : (evalFoldFunctor D α m).map (eqToHom h) =
      eqToHom (congrArg (listFoldObj α ∘ SynCat.toList) h) := by cases h; rfl
private noncomputable def evalFoldCoreMonoidal {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (α : V → FinStoch.{u}) (m : ∀ v : V, listFoldObj α (paList D v) ⟶ α v) :
    (evalFoldFunctor D α m).CoreMonoidal where
  εIso := Iso.refl (𝟙_ FinStoch.{u})
  μIso X Y := μFoldIso α X.toList Y.toList
  μIso_hom_natural_left := Quot.ind fun f X' ↦ by
    change (evalFold α m f ⊗ₘ 𝟙 (listFoldObj α X'.toList)) ≫ (μFoldIso α _ X'.toList).hom =
      (μFoldIso α _ X'.toList).hom ≫ evalFold α m (.tensor f (.id X'.toList))
    dsimp only [evalFold]; rw [Iso.hom_inv_id_assoc]
  μIso_hom_natural_right := fun X' ↦ Quot.ind fun f ↦ by
    change (𝟙 (listFoldObj α X'.toList) ⊗ₘ evalFold α m f) ≫ (μFoldIso α X'.toList _).hom =
      (μFoldIso α X'.toList _).hom ≫ evalFold α m (.tensor (.id X'.toList) f)
    dsimp only [evalFold]; rw [Iso.hom_inv_id_assoc]
  associativity X Y Z := by
    change ((μFoldIso α X.toList Y.toList).hom ▷ listFoldObj α Z.toList) ≫
      (μFoldIso α (X.toList ++ Y.toList) Z.toList).hom ≫
      (evalFoldFunctor D α m).map
        (eqToHom (SynCat.ext (List.append_assoc X.toList Y.toList Z.toList))) = _
    rw [evalFoldFunctor_map_eqToHom]; exact μFold_assoc α X.toList Y.toList Z.toList
  left_unitality X := by
    have h1 : (λ_ X).hom = 𝟙 X := rfl
    erw [Iso.refl_hom, id_whiskerRight, Category.id_comp, h1, CategoryTheory.Functor.map_id,
      Category.comp_id]; rfl
  right_unitality X := by
    change (ρ_ (listFoldObj α X.toList)).hom = (listFoldObj α X.toList ◁ 𝟙 (𝟙_ FinStoch.{u})) ≫
      (μFoldIso α X.toList []).hom ≫
      (evalFoldFunctor D α m).map (eqToHom (SynCat.ext (List.append_nil X.toList)))
    rw [whiskerLeft_id, Category.id_comp, evalFoldFunctor_map_eqToHom]
    exact (μFold_nil_right α X.toList).symm

/-- Canonical binary-parenthesized tensor object in `FinStoch` associated to a vertex list:
`[] ↦ I`, `[v] ↦ α v`, and `v :: w :: L ↦ α v ⊗ listTensorObj α (w :: L)`. -/
@[expose] noncomputable def listTensorObj {V : Type u} (α : V → FinStoch.{u}) :
    List V → FinStoch.{u}
  | [] => 𝟙_ FinStoch.{u}
  | [v] => α v
  | v :: w :: L => α v ⊗ listTensorObj α (w :: L)

@[simp] lemma listTensorObj_nil {V : Type u} (α : V → FinStoch.{u}) :
    listTensorObj α [] = 𝟙_ FinStoch.{u} := by rfl
@[simp] lemma listTensorObj_singleton {V : Type u} (α : V → FinStoch.{u}) (v : V) :
    listTensorObj α [v] = α v := by rfl
@[simp] lemma listTensorObj_cons₂ {V : Type u} (α : V → FinStoch.{u}) (v w : V) (L : List V) :
    listTensorObj α (v :: w :: L) = α v ⊗ listTensorObj α (w :: L) := by rfl

private def listTensorEquivFold {V : Type u} (α : V → FinStoch.{u}) :
    (L : List V) → (listTensorObj α L).carrier ≃ (listFoldObj α L).carrier
  | [] => Equiv.refl _
  | [v] => (Equiv.prodPUnit (α v).carrier).symm
  | v :: w :: L => Equiv.prodCongr (Equiv.refl (α v).carrier) (listTensorEquivFold α (w :: L))
private noncomputable def listTensorIsoFold {V : Type u} (α : V → FinStoch.{u}) (L : List V) :
    listTensorObj α L ≅ listFoldObj α L := FinStoch.equivIso (listTensorEquivFold α L)

section
variable {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V) (α : V → FinStoch.{u})
  (g : ∀ v : V, listTensorObj α (paList D v) ⟶ α v)
private noncomputable abbrev foldMech (v : V) : listFoldObj α (paList D v) ⟶ α v :=
  (listTensorIsoFold α (paList D v)).inv ≫ g v
@[instance_reducible] private noncomputable def evalFoldMonoidalInst :
    (evalFoldFunctor D α (foldMech D α g)).Monoidal :=
  (evalFoldCoreMonoidal D α (foldMech D α g)).toMonoidal
private noncomputable def evalTensorFunctor : SynCat D ⥤ FinStoch.{u} where
  obj X := listTensorObj α X.toList
  map {X Y} f := (listTensorIsoFold α X.toList).hom ≫
    (evalFoldFunctor D α (foldMech D α g)).map f ≫ (listTensorIsoFold α Y.toList).inv
  map_id X := by
    change (listTensorIsoFold α X.toList).hom ≫ 𝟙 (listFoldObj α X.toList) ≫
      (listTensorIsoFold α X.toList).inv = 𝟙 (listTensorObj α X.toList)
    rw [Category.id_comp, Iso.hom_inv_id]
  map_comp f h := by
    erw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]; rfl
private noncomputable def evalFoldNatIsoTensor :
    evalFoldFunctor D α (foldMech D α g) ≅ evalTensorFunctor D α g :=
  NatIso.ofComponents (fun X ↦ (listTensorIsoFold α X.toList).symm)
    (fun _ ↦ by dsimp only [evalTensorFunctor, Iso.symm]; erw [Iso.inv_hom_id_assoc]; rfl)
attribute [local instance] evalFoldMonoidalInst in
@[instance_reducible] private noncomputable def evalTensorMonoidal :
    (evalTensorFunctor D α g).Monoidal := Functor.Monoidal.transport (evalFoldNatIsoTensor D α g)
attribute [local instance] evalFoldMonoidalInst in
private lemma evalTensorMonoidal_ε :
    @Functor.LaxMonoidal.ε _ _ _ _ _ _ (evalTensorFunctor D α g)
      (evalTensorMonoidal D α g).toLaxMonoidal = 𝟙 (𝟙_ FinStoch.{u}) :=
  (Functor.Monoidal.transport_ε (evalFoldNatIsoTensor D α g)).trans (Category.id_comp _)
attribute [local instance] evalFoldMonoidalInst in
private lemma evalTensorMonoidal_μ (X Y : SynCat D) :
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ (evalTensorFunctor D α g)
      (evalTensorMonoidal D α g).toLaxMonoidal X Y =
      ((listTensorIsoFold α X.toList).hom ⊗ₘ (listTensorIsoFold α Y.toList).hom) ≫
        (μFoldIso α X.toList Y.toList).hom ≫ (listTensorIsoFold α (X ⊗ Y).toList).inv :=
  (Functor.Monoidal.transport_μ (evalFoldNatIsoTensor D α g) X Y).trans rfl
attribute [local instance] evalTensorMonoidal in
@[instance_reducible] private noncomputable def evalTensorBraided :
    (evalTensorFunctor D α g).Braided where
  braided X Y := by
    rw [evalTensorMonoidal_μ D α g X Y, evalTensorMonoidal_μ D α g Y X]
    change (((listTensorIsoFold α X.toList).hom ⊗ₘ (listTensorIsoFold α Y.toList).hom) ≫
      (μFoldIso α X.toList Y.toList).hom ≫ (listTensorIsoFold α (X ⊗ Y).toList).inv) ≫
      (listTensorIsoFold α (X ⊗ Y).toList).hom ≫
      ((μFoldIso α X.toList Y.toList).inv ≫ (β_ _ _).hom ≫ (μFoldIso α Y.toList X.toList).hom) ≫
      (listTensorIsoFold α (Y ⊗ X).toList).inv = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      BraidedCategory.braiding_naturality_assoc]; rfl
attribute [local instance] evalTensorBraided in
private lemma evalTensorIsCDU : IsCDUFunctor (evalTensorFunctor D α g) where
  map_copy X := by
    erw [evalTensorMonoidal_μ D α g X X]
    change (listTensorIsoFold α X.toList).hom ≫
      (Δ[listFoldObj α X.toList] ≫ (μFoldIso α X.toList X.toList).hom) ≫
      (listTensorIsoFold α (X ⊗ X).toList).inv = _
    dsimp only [listTensorIsoFold]; rw [FinStoch.equivIso_hom, FinStoch.equivIso_inv]
    rw [← Category.assoc, ← Category.assoc, detHom_copy, Category.assoc, Category.assoc]; rfl
  map_discard _ := (MarkovCategory.eq_discard _ _).trans (MarkovCategory.eq_discard _ _).symm
  map_uniform X := by
    erw [evalTensorMonoidal_ε D α g, Category.id_comp]
    change (listTensorIsoFold α []).hom ≫ CDUCategory.uniform (listFoldObj α X.toList) ≫
      (listTensorIsoFold α X.toList).inv = CDUCategory.uniform (listTensorObj α X.toList)
    have h0 : (listTensorIsoFold α []).hom = 𝟙 (𝟙_ FinStoch.{u}) := rfl
    erw [h0, Category.id_comp]; exact equivIso_uniform (listTensorEquivFold α X.toList).symm

/-- Canonical `CDUFunctor` `SynCat D → FinStoch` induced by an assignment of finite nonempty state
spaces `α` and local mechanism matrices `g v : listTensorObj α (paList D v) ⟶ α v`. -/
noncomputable def cduFunctorOfMechanisms : CDUFunctor (SynCat D) FinStoch.{u} where
  toFunctor := evalTensorFunctor D α g
  braided := evalTensorBraided D α g
  isCDU := evalTensorIsCDU D α g

@[simp] lemma cduFunctorOfMechanisms_obj (X : SynCat D) :
    (cduFunctorOfMechanisms D α g).toFunctor.obj X = listTensorObj α X.toList := by rfl
lemma cduFunctorOfMechanisms_ε :
    Functor.LaxMonoidal.ε (cduFunctorOfMechanisms D α g).toFunctor =
      eqToHom (cduFunctorOfMechanisms_obj D α g (𝟙_ (SynCat D))).symm := evalTensorMonoidal_ε D α g
lemma cduFunctorOfMechanisms_μ_singleton_cons (v w : V) (L : List V) :
    Functor.LaxMonoidal.μ (cduFunctorOfMechanisms D α g).toFunctor ⟨[v]⟩ ⟨w :: L⟩ =
      eqToHom (by simp : (cduFunctorOfMechanisms D α g).toFunctor.obj ⟨v :: w :: L⟩ =
        (cduFunctorOfMechanisms D α g).toFunctor.obj ⟨[v]⟩ ⊗
          (cduFunctorOfMechanisms D α g).toFunctor.obj ⟨w :: L⟩).symm := by
  erw [evalTensorMonoidal_μ D α g ⟨[v]⟩ ⟨w :: L⟩]
  exact FinStoch.isDet_eq
    (FinStoch.isDet_comp
      (FinStoch.isDet_kronecker (FinStoch.isDet_detHom _) (FinStoch.isDet_detHom _))
      (FinStoch.isDet_comp (FinStoch.isDet_detHom _) (FinStoch.isDet_detHom _)))
    (FinStoch.isDet_detHom id)
    fun ⟨a, x⟩ ↦ congrArg (a, ·) ((listTensorEquivFold α (w :: L)).symm_apply_apply x)
@[simp] lemma cduFunctorOfMechanisms_map_mechanism (v : V) :
    (cduFunctorOfMechanisms D α g).toFunctor.map (mechanismHom D v) =
      eqToHom (cduFunctorOfMechanisms_obj D α g ⟨paList D v⟩) ≫ g v ≫
        eqToHom (cduFunctorOfMechanisms_obj D α g ⟨[v]⟩).symm := by
  change (listTensorIsoFold α (paList D v)).hom ≫
    (((listTensorIsoFold α (paList D v)).inv ≫ g v) ≫ (ρ_ (α v)).inv) ≫
    (listTensorIsoFold α [v]).inv = 𝟙 _ ≫ g v ≫ 𝟙 _
  have hρ : (listTensorIsoFold α [v]).inv = (ρ_ (α v)).hom := rfl
  erw [Category.id_comp, Category.comp_id,
    Category.assoc ((listTensorIsoFold α (paList D v)).inv ≫ g v),
    Category.assoc (listTensorIsoFold α (paList D v)).inv, Iso.hom_inv_id_assoc,
    hρ, Iso.inv_hom_id, Category.comp_id]
end
end SyntacticEvaluation

section BayesianNetworkCorrespondence

private def nodupListFoldEquiv {V : Type u} [DecidableEq V] (α : V → FinStoch.{u}) :
    (L : List V) → L.Nodup → (∀ w : { u // u ∈ L }, (α w.1).carrier) ≃ (listFoldObj α L).carrier
  | [], _ =>
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ w ↦ False.elim (List.not_mem_nil w.2)
      left_inv := fun _ ↦ funext fun w ↦ False.elim (List.not_mem_nil w.2)
      right_inv := fun ⟨⟩ ↦ rfl }
  | v :: xs, h =>
    have hnot : v ∉ xs := (List.nodup_cons.mp h).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h).2
    { toFun := fun f ↦ (f ⟨v, List.mem_cons_self⟩,
        nodupListFoldEquiv α xs hxs (fun w ↦ f ⟨w.1, List.mem_cons_of_mem v w.2⟩))
      invFun := fun p w ↦
        if hwv : w.1 = v then cast (congrArg (fun u ↦ (α u).carrier) hwv.symm) p.1 else
          (nodupListFoldEquiv α xs hxs).symm p.2 ⟨w.1, (List.mem_cons.mp w.2).resolve_left hwv⟩
      left_inv := fun f ↦ funext fun ⟨w, hw⟩ ↦ by
        dsimp only; split_ifs with hwv
        · subst hwv; rfl
        · exact congrArg (fun k ↦ k ⟨w, (List.mem_cons.mp hw).resolve_left hwv⟩)
            ((nodupListFoldEquiv α xs hxs).left_inv (fun u ↦ f ⟨u.1, List.mem_cons_of_mem v u.2⟩))
      right_inv := fun ⟨a, rest⟩ ↦ Prod.ext (by simp) <| by
        have hfun : (fun u : { u // u ∈ xs } ↦
            if huv : u.1 = v then cast (congrArg (fun z ↦ (α z).carrier) huv.symm) a else
              (nodupListFoldEquiv α xs hxs).symm rest
                ⟨u.1, (List.mem_cons.mp (List.mem_cons_of_mem v u.2)).resolve_left huv⟩) =
            (nodupListFoldEquiv α xs hxs).symm rest :=
          funext fun ⟨u, hu⟩ ↦ by simp [show u ≠ v from fun heq ↦ hnot (heq ▸ hu)]
        exact (congrArg (nodupListFoldEquiv α xs hxs) hfun).trans
          ((nodupListFoldEquiv α xs hxs).right_inv rest) }

/-- Canonical bijection between parent state assignments `∀ w : D.inNeighborSet v, α w` and
elements of the tensor object `(listTensorObj α (paList D v)).carrier`. -/
noncomputable def paTupleEquiv {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (α : V → FinStoch.{u}) (v : V) :
    (∀ w : D.inNeighborSet v, (α w.1).carrier) ≃ (listTensorObj α (paList D v)).carrier :=
  ({ toFun := fun f w ↦ f ⟨w.1, (mem_paList_iff D v w.1).mp w.2⟩
     invFun := fun f w ↦ f ⟨w.1, (mem_paList_iff D v w.1).mpr w.2⟩
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    (∀ w : D.inNeighborSet v, (α w.1).carrier) ≃
      (∀ w : { u // u ∈ paList D v }, (α w.1).carrier)).trans
    ((nodupListFoldEquiv α (paList D v) (nodup_paList D v)).trans
      (listTensorEquivFold α (paList D v)).symm)

/-- A finite Bayesian network over a directed graph `D : Digraph V`, bundling finite nonempty state
spaces at every vertex with conditional probability tables satisfying `IsCondProbTableFamily`. -/
structure FiniteBayesianNetwork {V : Type u} (D : Digraph V) : Type (u + 1) where
  /-- Finite nonempty state space assigned to each vertex `v : V`. -/
  stateSpace : V → FinStoch.{u}
  /-- Conditional probability table $P(X_v \mid \mathrm{Pa}(X_v))$ at each vertex `v : V`. -/
  cpt : ∀ v : V, (∀ w : D.inNeighborSet v, (stateSpace w.1).carrier) → (stateSpace v).carrier → ℝ
  /-- Row-wise normalization and nonnegativity of the conditional probability tables. -/
  isCPT : ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (stateSpace v).carrier) D cpt

/-- An object-canonical `CDUFunctor` `SynCat D → FinStoch` sending `[]` to `𝟙_ FinStoch` and
composite lists `v :: w :: L` to `F([v]) ⊗ F(w :: L)` with identity monoidal structure maps. -/
@[ext] structure CanonicalCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) : Type (u + 1) where
  /-- Underlying CDU symmetric monoidal functor `SynCat D → FinStoch`. -/
  toCDUFunctor : CDUFunctor (SynCat D) FinStoch.{u}
  /-- Canonical value on the empty vertex list `[]`. -/
  obj_nil : toCDUFunctor.toFunctor.obj ⟨[]⟩ = 𝟙_ FinStoch.{u}
  /-- Canonical binary tensor decomposition on lists of length at least `2`. -/
  obj_cons₂ (v w : V) (L : List V) : toCDUFunctor.toFunctor.obj ⟨v :: w :: L⟩ =
    toCDUFunctor.toFunctor.obj ⟨[v]⟩ ⊗ toCDUFunctor.toFunctor.obj ⟨w :: L⟩
  /-- Canonical monoidal unit isomorphism `ε`. -/
  ε_eq : Functor.LaxMonoidal.ε toCDUFunctor.toFunctor = eqToHom obj_nil.symm
  /-- Canonical monoidal tensorator `μ` on `[v]` and `w :: L`. -/
  μ_singleton_cons (v w : V) (L : List V) :
    Functor.LaxMonoidal.μ toCDUFunctor.toFunctor ⟨[v]⟩ ⟨w :: L⟩ = eqToHom (obj_cons₂ v w L).symm

/-- A `CanonicalCDUFunctor` whose singleton vertex objects agree with `α : V → FinStoch`. -/
@[ext] structure AnchoredCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (α : V → FinStoch.{u}) : Type (u + 1) where
  /-- Underlying object-canonical CDU functor. -/
  toCanonicalCDUFunctor : CanonicalCDUFunctor.{u} D
  /-- Agreement on singleton vertex objects `[v]`. -/
  obj_singleton (v : V) : toCanonicalCDUFunctor.toCDUFunctor.toFunctor.obj ⟨[v]⟩ = α v

private noncomputable def mechOfCPT {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (α : V → FinStoch.{u})
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, (α w.1).carrier) → (α v).carrier → ℝ)
    (hK : ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (α v).carrier) D K) (v : V) :
    listTensorObj α (paList D v) ⟶ α v where
  mat := Matrix.of fun a t ↦ K v ((paTupleEquiv D α v).symm t) a
  nonneg a t := hK.nonneg v ((paTupleEquiv D α v).symm t) a
  col_sum t := hK.sum_eq_one v ((paTupleEquiv D α v).symm t)
private noncomputable def cptOfMech {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (α : V → FinStoch.{u}) (g : ∀ v : V, listTensorObj α (paList D v) ⟶ α v) (v : V)
    (u : ∀ w : D.inNeighborSet v, (α w.1).carrier) (a : (α v).carrier) : ℝ :=
  (g v).mat a (paTupleEquiv D α v u)
private lemma isCPT_cptOfMech {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (α : V → FinStoch.{u}) (g : ∀ v : V, listTensorObj α (paList D v) ⟶ α v) :
    ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (α v).carrier) D
      (cptOfMech D α g) :=
  fun v u ↦ ⟨fun a ↦ (g v).nonneg a (paTupleEquiv D α v u), (g v).col_sum (paTupleEquiv D α v u)⟩

/-- Forward construction associating an object-canonical CDU functor `SynCat D → FinStoch` to a
finite Bayesian network on `D`. -/
noncomputable def cduFunctorOfBayesianNetwork {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (bn : FiniteBayesianNetwork.{u} D) : CanonicalCDUFunctor.{u} D where
  toCDUFunctor := cduFunctorOfMechanisms D bn.stateSpace
    (mechOfCPT D bn.stateSpace bn.cpt bn.isCPT)
  obj_nil := by simp
  obj_cons₂ _ _ _ := by simp
  ε_eq := cduFunctorOfMechanisms_ε D bn.stateSpace _
  μ_singleton_cons v w L := cduFunctorOfMechanisms_μ_singleton_cons D bn.stateSpace _ v w L

private noncomputable def foldIsoOfCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    {D : Digraph V} (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    (L : List V) → listFoldObj (fun v ↦ F.toFunctor.obj ⟨[v]⟩) L ≅ F.toFunctor.obj ⟨L⟩
  | [] => Functor.Monoidal.εIso F.toFunctor
  | v :: xs => whiskerLeftIso (F.toFunctor.obj ⟨[v]⟩) (foldIsoOfCDUFunctor F xs) ≪≫
      Functor.Monoidal.μIso F.toFunctor ⟨[v]⟩ ⟨xs⟩
private noncomputable def extractedMech {V : Type u} [Fintype V] [LinearOrder V]
    {D : Digraph V} (F : CDUFunctor (SynCat D) FinStoch.{u}) (v : V) :
    listTensorObj (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (paList D v) ⟶ F.toFunctor.obj ⟨[v]⟩ :=
  (listTensorIsoFold (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (paList D v)).hom ≫
    (foldIsoOfCDUFunctor F (paList D v)).hom ≫ F.toFunctor.map (mechanismHom D v)

/-- Inverse construction extracting a `FiniteBayesianNetwork` on `D` from any `CDUFunctor`
`SynCat D → FinStoch`. -/
noncomputable def bayesianNetworkOfCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (F : CDUFunctor (SynCat D) FinStoch.{u}) : FiniteBayesianNetwork.{u} D where
  stateSpace v := F.toFunctor.obj ⟨[v]⟩
  cpt := cptOfMech D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F)
  isCPT := isCPT_cptOfMech D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F)

private lemma μFold_cons {V : Type u} (α : V → FinStoch.{u}) (v : V) (xs L₂ : List V) :
    (μFoldIso α (v :: xs) L₂).hom =
      (α_ (α v) (listFoldObj α xs) (listFoldObj α L₂)).hom ≫
        (α v ◁ (μFoldIso α xs L₂).hom) :=
  FinStoch.isDet_eq (FinStoch.isDet_detHom _)
    (FinStoch.isDet_comp (FinStoch.isDet_detHom _)
      (FinStoch.isDet_kronecker (FinStoch.isDet_detHom id) (FinStoch.isDet_detHom _)))
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl
private lemma listTensorIsoFold_cons₂ {V : Type u} (α : V → FinStoch.{u}) (v w : V) (xs : List V) :
    (listTensorIsoFold α (v :: w :: xs)).hom = α v ◁ (listTensorIsoFold α (w :: xs)).hom :=
  FinStoch.isDet_eq (FinStoch.isDet_detHom _)
    (FinStoch.isDet_kronecker (FinStoch.isDet_detHom id) (FinStoch.isDet_detHom _))
    fun ⟨_, _⟩ ↦ rfl

section
variable {V : Type u} [Fintype V] [LinearOrder V] {D : Digraph V}
private lemma mechOfCPT_cptOfMech (α : V → FinStoch.{u})
    (g : ∀ v : V, listTensorObj α (paList D v) ⟶ α v) :
    mechOfCPT D α (cptOfMech D α g) (isCPT_cptOfMech D α g) = g := by
  funext v; ext a t; exact congrArg ((g v).mat a) ((paTupleEquiv D α v).apply_symm_apply t)
private lemma cptOfMech_mechOfCPT (α : V → FinStoch.{u})
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, (α w.1).carrier) → (α v).carrier → ℝ)
    (hK : ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (α v).carrier) D K) :
    cptOfMech D α (mechOfCPT D α K hK) = K := by
  funext v u a; exact congrArg (fun w ↦ K v w a) ((paTupleEquiv D α v).symm_apply_apply u)
private lemma foldIso_singleton (F : CDUFunctor (SynCat D) FinStoch.{u}) (v : V) :
    (foldIsoOfCDUFunctor F [v]).hom = (ρ_ (F.toFunctor.obj ⟨[v]⟩)).hom := by
  have hr := Functor.LaxMonoidal.right_unitality F.toFunctor (⟨[v]⟩ : SynCat D)
  have hid : (ρ_ (⟨[v]⟩ : SynCat D)).hom = 𝟙 (⟨[v]⟩ : SynCat D) := rfl
  erw [hid, CategoryTheory.Functor.map_id, Category.comp_id] at hr; exact hr.symm
private lemma μFold_comp_foldIso (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    ∀ (L₁ L₂ : List V), ((foldIsoOfCDUFunctor F L₁).hom ⊗ₘ (foldIsoOfCDUFunctor F L₂).hom) ≫
      Functor.LaxMonoidal.μ F.toFunctor ⟨L₁⟩ ⟨L₂⟩ =
      (μFoldIso (fun u ↦ F.toFunctor.obj ⟨[u]⟩) L₁ L₂).hom ≫
        (foldIsoOfCDUFunctor F (L₁ ++ L₂)).hom
  | [], L₂ => by
      have hl := Functor.LaxMonoidal.left_unitality F.toFunctor (⟨L₂⟩ : SynCat D)
      have hid : (λ_ (⟨L₂⟩ : SynCat D)).hom = 𝟙 (⟨L₂⟩ : SynCat D) := rfl
      erw [hid, CategoryTheory.Functor.map_id, Category.comp_id] at hl
      have ht : ((foldIsoOfCDUFunctor F []).hom ⊗ₘ (foldIsoOfCDUFunctor F L₂).hom) =
          (𝟙_ FinStoch.{u} ◁ (foldIsoOfCDUFunctor F L₂).hom) ≫
            (Functor.LaxMonoidal.ε F.toFunctor ▷ F.toFunctor.obj ⟨L₂⟩) := by
        change (Functor.LaxMonoidal.ε F.toFunctor ⊗ₘ (foldIsoOfCDUFunctor F L₂).hom) = _
        rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id]
      have hμ0 : (μFoldIso (fun u ↦ F.toFunctor.obj ⟨[u]⟩) [] L₂).hom =
          (λ_ (listFoldObj (fun u ↦ F.toFunctor.obj ⟨[u]⟩) L₂)).hom := rfl
      erw [ht, Category.assoc, ← hl, leftUnitor_naturality, hμ0]; rfl
  | v :: xs, L₂ => by
      let αF : V → FinStoch.{u} := fun u ↦ F.toFunctor.obj ⟨[u]⟩
      have hassoc := Functor.LaxMonoidal.associativity F.toFunctor (⟨[v]⟩ : SynCat D) ⟨xs⟩ ⟨L₂⟩
      have hid : (α_ (⟨[v]⟩ : SynCat D) ⟨xs⟩ ⟨L₂⟩).hom = 𝟙 (⟨v :: (xs ++ L₂)⟩ : SynCat D) := rfl
      erw [hid, CategoryTheory.Functor.map_id, Category.comp_id] at hassoc; rw [μFold_cons]
      change (((αF v ◁ (foldIsoOfCDUFunctor F xs).hom) ≫
          Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ ⟨xs⟩) ⊗ₘ (foldIsoOfCDUFunctor F L₂).hom) ≫
          Functor.LaxMonoidal.μ F.toFunctor (⟨[v]⟩ ⊗ ⟨xs⟩) ⟨L₂⟩ =
        ((α_ (αF v) (listFoldObj αF xs) (listFoldObj αF L₂)).hom ≫
          (αF v ◁ (μFoldIso αF xs L₂).hom)) ≫
          (αF v ◁ (foldIsoOfCDUFunctor F (xs ++ L₂)).hom) ≫
          Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ (⟨xs⟩ ⊗ ⟨L₂⟩)
      rw [Category.assoc, ← whiskerLeft_comp_assoc, ← μFold_comp_foldIso F xs L₂,
        whiskerLeft_comp_assoc, ← id_tensorHom (f := (foldIsoOfCDUFunctor F xs).hom ⊗ₘ _),
        ← associator_naturality_assoc, ← hassoc, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, id_tensorHom, Category.comp_id]
private lemma μ_copy (F : CDUFunctor (SynCat D) FinStoch.{u}) (X Y : SynCat D) :
    Functor.LaxMonoidal.μ F.toFunctor X Y ≫ Δ[F.toFunctor.obj (X ⊗ Y)] =
      ((Δ[F.toFunctor.obj X] ⊗ₘ Δ[F.toFunctor.obj Y]) ≫
        MonoidalCategory.tensorμ (F.toFunctor.obj X) (F.toFunctor.obj X)
          (F.toFunctor.obj Y) (F.toFunctor.obj Y)) ≫
        (Functor.LaxMonoidal.μ F.toFunctor X Y ⊗ₘ Functor.LaxMonoidal.μ F.toFunctor X Y) := by
  rw [← cancel_mono (Functor.Monoidal.μIso F.toFunctor (X ⊗ Y) (X ⊗ Y)).hom]
  change (Functor.LaxMonoidal.μ F.toFunctor X Y ≫ Δ[F.toFunctor.obj (X ⊗ Y)]) ≫
    Functor.LaxMonoidal.μ F.toFunctor (X ⊗ Y) (X ⊗ Y) =
    (((Δ[F.toFunctor.obj X] ⊗ₘ Δ[F.toFunctor.obj Y]) ≫ MonoidalCategory.tensorμ _ _ _ _) ≫
      (Functor.LaxMonoidal.μ F.toFunctor X Y ⊗ₘ Functor.LaxMonoidal.μ F.toFunctor X Y)) ≫
      Functor.LaxMonoidal.μ F.toFunctor (X ⊗ Y) (X ⊗ Y)
  rw [Category.assoc, ← IsCDUFunctor.map_copy, CopyDiscardCategory.copy_tensor,
    F.toFunctor.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc, IsCDUFunctor.map_copy,
    IsCDUFunctor.map_copy, ← tensorHom_comp_tensorHom_assoc,
    ← MonoidalCategory.tensorμ_comp_μ_tensorHom_μ_comp_μ, Category.assoc, Category.assoc]
private lemma foldIso_copy (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    ∀ L : List V, (foldIsoOfCDUFunctor F L).hom ≫ Δ[F.toFunctor.obj ⟨L⟩] =
      Δ[listFoldObj (fun u ↦ F.toFunctor.obj ⟨[u]⟩) L] ≫
        ((foldIsoOfCDUFunctor F L).hom ⊗ₘ (foldIsoOfCDUFunctor F L).hom)
  | [] => by
      rw [← cancel_mono (Functor.Monoidal.μIso F.toFunctor (𝟙_ _) (𝟙_ _)).hom]
      have hc : Δ[𝟙_ (SynCat D)] = 𝟙 (𝟙_ (SynCat D)) := CopyDiscardCategory.copy_unit
      have hμ0 : (μFoldIso (fun u ↦ F.toFunctor.obj ⟨[u]⟩) [] []).hom =
          (λ_ (𝟙_ FinStoch.{u})).hom := rfl
      erw [Category.assoc, ← IsCDUFunctor.map_copy (F := F.toFunctor) (𝟙_ (SynCat D)), hc,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, μFold_comp_foldIso F [] [],
        CopyDiscardCategory.copy_unit (C := FinStoch.{u}), hμ0, Iso.inv_hom_id_assoc]; rfl
  | v :: xs => by
      let αF : V → FinStoch.{u} := fun u ↦ F.toFunctor.obj ⟨[u]⟩
      have hΔ : Δ[listFoldObj αF (v :: xs)] = (Δ[αF v] ⊗ₘ Δ[listFoldObj αF xs]) ≫
          MonoidalCategory.tensorμ (αF v) (αF v) (listFoldObj αF xs) (listFoldObj αF xs) :=
        CopyDiscardCategory.copy_tensor (αF v) (listFoldObj αF xs)
      rw [hΔ]
      change ((αF v ◁ (foldIsoOfCDUFunctor F xs).hom) ≫
          Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ ⟨xs⟩) ≫ Δ[F.toFunctor.obj (⟨[v]⟩ ⊗ ⟨xs⟩)] =
        ((Δ[αF v] ⊗ₘ Δ[listFoldObj αF xs]) ≫
          MonoidalCategory.tensorμ (αF v) (αF v) (listFoldObj αF xs) (listFoldObj αF xs)) ≫
          (((αF v ◁ (foldIsoOfCDUFunctor F xs).hom) ≫
            Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ ⟨xs⟩) ⊗ₘ
          ((αF v ◁ (foldIsoOfCDUFunctor F xs).hom) ≫
            Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ ⟨xs⟩))
      rw [Category.assoc, μ_copy, ← id_tensorHom, ← Category.assoc (𝟙 (αF v) ⊗ₘ _),
        tensorHom_comp_tensorHom_assoc, Category.id_comp, foldIso_copy F xs]
      nth_rw 1 [← Category.comp_id Δ[αF v]]
      rw [← tensorHom_comp_tensorHom_assoc, ← id_tensorHom_id (αF v) (αF v),
        MonoidalCategory.tensorμ_natural, Category.assoc, Category.assoc,
        tensorHom_comp_tensorHom, id_tensorHom, ← Category.assoc]
private lemma foldIso_uniform (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    ∀ L : List V, CDUCategory.uniform (listFoldObj (fun u ↦ F.toFunctor.obj ⟨[u]⟩) L) ≫
      (foldIsoOfCDUFunctor F L).hom = CDUCategory.uniform (F.toFunctor.obj ⟨L⟩)
  | [] => by
      change CDUCategory.uniform (𝟙_ FinStoch.{u}) ≫ Functor.LaxMonoidal.ε F.toFunctor =
        CDUCategory.uniform (F.toFunctor.obj (𝟙_ (SynCat D)))
      erw [CDUCategory.uniform_unit, Category.id_comp, ← IsCDUFunctor.map_uniform,
        CDUCategory.uniform_unit, CategoryTheory.Functor.map_id, Category.comp_id]
  | v :: xs => by
      let αF : V → FinStoch.{u} := fun u ↦ F.toFunctor.obj ⟨[u]⟩
      have h0 := μFold_comp_foldIso F [] []
      have hμ0 : (μFoldIso αF [] []).hom = (λ_ (𝟙_ FinStoch.{u})).hom := rfl
      have hu : CDUCategory.uniform (⟨[v]⟩ : SynCat D) ⊗ₘ CDUCategory.uniform ⟨xs⟩ =
          CDUCategory.uniform ((⟨[v]⟩ : SynCat D) ⊗ ⟨xs⟩) := by
        rw [CDUCategory.uniform_tensor]; erw [Category.id_comp]
      change CDUCategory.uniform (αF v ⊗ listFoldObj αF xs) ≫
        ((αF v ◁ (foldIsoOfCDUFunctor F xs).hom) ≫ Functor.LaxMonoidal.μ F.toFunctor ⟨[v]⟩ ⟨xs⟩) =
        CDUCategory.uniform (F.toFunctor.obj (⟨[v]⟩ ⊗ ⟨xs⟩))
      rw [CDUCategory.uniform_tensor, Category.assoc, ← id_tensorHom,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id,
        foldIso_uniform F xs, ← IsCDUFunctor.map_uniform (F := F.toFunctor) (⟨[v]⟩ : SynCat D),
        ← IsCDUFunctor.map_uniform (F := F.toFunctor) (⟨xs⟩ : SynCat D),
        ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural]
      erw [reassoc_of% h0, hμ0, Iso.inv_hom_id_assoc]
      change Functor.LaxMonoidal.ε F.toFunctor ≫
        F.toFunctor.map (CDUCategory.uniform (⟨[v]⟩ : SynCat D) ⊗ₘ CDUCategory.uniform ⟨xs⟩) =
        CDUCategory.uniform (F.toFunctor.obj (⟨[v]⟩ ⊗ ⟨xs⟩))
      rw [hu, IsCDUFunctor.map_uniform]
private lemma evalFold_comp_foldIso (F : CDUFunctor (SynCat D) FinStoch.{u})
    {L₁ L₂ : List V} (e : SynExpr D L₁ L₂) :
    evalFold (fun u ↦ F.toFunctor.obj ⟨[u]⟩)
      (foldMech D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F)) e ≫
      (foldIsoOfCDUFunctor F L₂).hom =
      (foldIsoOfCDUFunctor F L₁).hom ≫ F.toFunctor.map (SynCat.mkHom e) := by
  induction e with
  | id L =>
      change 𝟙 _ ≫ (foldIsoOfCDUFunctor F L).hom =
        (foldIsoOfCDUFunctor F L).hom ≫ F.toFunctor.map (𝟙 (⟨L⟩ : SynCat D))
      erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  | comp f g ihf ihg =>
      change (evalFold _ _ f ≫ evalFold _ _ g) ≫ _ =
        _ ≫ F.toFunctor.map (SynCat.mkHom f ≫ SynCat.mkHom g)
      rw [Category.assoc, ihg, ← Category.assoc, ihf, Category.assoc, F.toFunctor.map_comp]
  | tensor f g ihf ihg =>
      change ((μFoldIso _ _ _).inv ≫ (evalFold _ _ f ⊗ₘ evalFold _ _ g) ≫
        (μFoldIso _ _ _).hom) ≫ _ = _ ≫ F.toFunctor.map (SynCat.mkHom f ⊗ₘ SynCat.mkHom g)
      rw [Category.assoc, Category.assoc, ← μFold_comp_foldIso, tensorHom_comp_tensorHom_assoc,
        ihf, ihg, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural,
        reassoc_of% (μFold_comp_foldIso F _ _), Category.assoc, Iso.inv_hom_id_assoc]
  | braid L₁ L₂ =>
      change ((μFoldIso _ L₁ L₂).inv ≫ (β_ _ _).hom ≫ (μFoldIso _ L₂ L₁).hom) ≫ _ =
        _ ≫ F.toFunctor.map (β_ (⟨L₁⟩ : SynCat D) ⟨L₂⟩).hom
      rw [Category.assoc, Category.assoc, ← μFold_comp_foldIso,
        ← BraidedCategory.braiding_naturality_assoc, ← Functor.LaxBraided.braided,
        reassoc_of% (μFold_comp_foldIso F L₁ L₂), Iso.inv_hom_id_assoc]
  | copy L =>
      change (Δ[_] ≫ (μFoldIso _ L L).hom) ≫ _ = _ ≫ F.toFunctor.map Δ[(⟨L⟩ : SynCat D)]
      rw [Category.assoc, ← μFold_comp_foldIso, ← Category.assoc, ← foldIso_copy,
        Category.assoc, ← IsCDUFunctor.map_copy]
  | discard L =>
      change ε[listFoldObj (fun u ↦ F.toFunctor.obj ⟨[u]⟩) L] ≫ Functor.LaxMonoidal.ε F.toFunctor =
        (foldIsoOfCDUFunctor F L).hom ≫ F.toFunctor.map ε[(⟨L⟩ : SynCat D)]
      rw [IsCDUFunctor.map_discard, ← Category.assoc,
        MarkovCategory.eq_discard _ ((foldIsoOfCDUFunctor F L).hom ≫ ε[F.toFunctor.obj ⟨L⟩])]
  | uniform L =>
      change CDUCategory.uniform _ ≫ (foldIsoOfCDUFunctor F L).hom =
        Functor.LaxMonoidal.ε F.toFunctor ≫ F.toFunctor.map (CDUCategory.uniform (⟨L⟩ : SynCat D))
      rw [foldIso_uniform, IsCDUFunctor.map_uniform]
  | mechanism v =>
      rw [foldIso_singleton]
      change (((listTensorIsoFold (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (paList D v)).inv ≫
        ((listTensorIsoFold (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (paList D v)).hom ≫
          (foldIsoOfCDUFunctor F (paList D v)).hom ≫ F.toFunctor.map (mechanismHom D v))) ≫
        (ρ_ (F.toFunctor.obj ⟨[v]⟩)).inv) ≫ (ρ_ (F.toFunctor.obj ⟨[v]⟩)).hom =
        (foldIsoOfCDUFunctor F (paList D v)).hom ≫ F.toFunctor.map (mechanismHom D v)
      rw [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
private noncomputable def tensorToCDUNatIso (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    (cduFunctorOfMechanisms D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F)).toFunctor ≅
      F.toFunctor :=
  NatIso.ofComponents
    (fun X ↦ listTensorIsoFold (fun u ↦ F.toFunctor.obj ⟨[u]⟩) X.toList ≪≫
      foldIsoOfCDUFunctor F X.toList)
    (Quot.ind fun e ↦ by
      change ((listTensorIsoFold _ _).hom ≫ evalFold _ _ e ≫ (listTensorIsoFold _ _).inv) ≫
        ((listTensorIsoFold _ _).hom ≫ (foldIsoOfCDUFunctor F _).hom) =
        ((listTensorIsoFold _ _).hom ≫ (foldIsoOfCDUFunctor F _).hom) ≫
          F.toFunctor.map (SynCat.mkHom e)
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, evalFold_comp_foldIso,
        ← Category.assoc])
private lemma tensorToCDUNatIso_isMonoidal (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    NatTrans.IsMonoidal (tensorToCDUNatIso F).hom where
  unit := by
    erw [evalTensorMonoidal_ε D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F)]
    change 𝟙 (𝟙_ FinStoch.{u}) ≫ (𝟙 (𝟙_ FinStoch.{u}) ≫ Functor.LaxMonoidal.ε F.toFunctor) =
      Functor.LaxMonoidal.ε F.toFunctor; simp
  tensor := fun ⟨L₁⟩ ⟨L₂⟩ ↦ by
    erw [evalTensorMonoidal_μ D (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F) ⟨L₁⟩ ⟨L₂⟩]
    change (((listTensorIsoFold _ L₁).hom ⊗ₘ (listTensorIsoFold _ L₂).hom) ≫
      (μFoldIso _ L₁ L₂).hom ≫ (listTensorIsoFold _ (L₁ ++ L₂)).inv) ≫
      ((listTensorIsoFold _ (L₁ ++ L₂)).hom ≫ (foldIsoOfCDUFunctor F (L₁ ++ L₂)).hom) =
      (((listTensorIsoFold _ L₁).hom ≫ (foldIsoOfCDUFunctor F L₁).hom) ⊗ₘ
        ((listTensorIsoFold _ L₂).hom ≫ (foldIsoOfCDUFunctor F L₂).hom)) ≫
        Functor.LaxMonoidal.μ F.toFunctor ⟨L₁⟩ ⟨L₂⟩
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← μFold_comp_foldIso F L₁ L₂,
      ← tensorHom_comp_tensorHom_assoc]
private noncomputable def laxBraidedEqIso {F₁ F₂ : CDUFunctor (SynCat D) FinStoch.{u}}
    (h : F₁ = F₂) : LaxBraidedFunctor.of F₁.toFunctor ≅ LaxBraidedFunctor.of F₂.toFunctor := by
  subst h; exact Iso.refl _
private lemma canonical_obj_eq (F : CanonicalCDUFunctor.{u} D) : ∀ L : List V,
    (cduFunctorOfMechanisms D (fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩)
      (extractedMech F.toCDUFunctor)).toFunctor.obj ⟨L⟩ =
      F.toCDUFunctor.toFunctor.obj ⟨L⟩
  | [] => F.obj_nil.symm
  | [_] => rfl
  | v :: w :: xs =>
      (congrArg (F.toCDUFunctor.toFunctor.obj ⟨[v]⟩ ⊗ ·) (canonical_obj_eq F (w :: xs))).trans
        (F.obj_cons₂ v w xs).symm
private lemma tensorToCDUNatIso_canonical (F : CanonicalCDUFunctor.{u} D) : ∀ L : List V,
    (tensorToCDUNatIso F.toCDUFunctor).hom.app ⟨L⟩ = eqToHom (canonical_obj_eq F L)
  | [] => by
      change (listTensorIsoFold _ []).hom ≫ Functor.LaxMonoidal.ε F.toCDUFunctor.toFunctor = _
      have h0 : (listTensorIsoFold (fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩) []).hom =
          𝟙 (𝟙_ FinStoch.{u}) := rfl
      erw [h0, Category.id_comp, F.ε_eq]; rfl
  | [v] => by
      change (listTensorIsoFold _ [v]).hom ≫ (foldIsoOfCDUFunctor F.toCDUFunctor [v]).hom = _
      have hr : (listTensorIsoFold (fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩) [v]).hom =
          (ρ_ (F.toCDUFunctor.toFunctor.obj ⟨[v]⟩)).inv := rfl
      erw [hr, foldIso_singleton, Iso.inv_hom_id]; rfl
  | v :: w :: xs => by
      let αF : V → FinStoch.{u} := fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩
      have ih := tensorToCDUNatIso_canonical F (w :: xs)
      change (listTensorIsoFold αF (v :: w :: xs)).hom ≫
        ((αF v ◁ (foldIsoOfCDUFunctor F.toCDUFunctor (w :: xs)).hom) ≫
          Functor.LaxMonoidal.μ F.toCDUFunctor.toFunctor ⟨[v]⟩ ⟨w :: xs⟩) = _
      erw [listTensorIsoFold_cons₂ αF v w xs]
      change (αF v ◁ (listTensorIsoFold αF (w :: xs)).hom) ≫
        ((αF v ◁ (foldIsoOfCDUFunctor F.toCDUFunctor (w :: xs)).hom) ≫
          Functor.LaxMonoidal.μ F.toCDUFunctor.toFunctor ⟨[v]⟩ ⟨w :: xs⟩) = _
      rw [← Category.assoc, ← whiskerLeft_comp]
      change (αF v ◁ (tensorToCDUNatIso F.toCDUFunctor).hom.app ⟨w :: xs⟩) ≫
        Functor.LaxMonoidal.μ F.toCDUFunctor.toFunctor ⟨[v]⟩ ⟨w :: xs⟩ = _
      erw [ih, whiskerLeft_eqToHom, F.μ_singleton_cons, eqToHom_trans]; rfl
private lemma cduFunctor_ext_of_monoidalIso {F₁ F₂ : CDUFunctor (SynCat D) FinStoch.{u}}
    (e : F₁.toFunctor ≅ F₂.toFunctor) (hm : NatTrans.IsMonoidal e.hom)
    (hobj : ∀ X : SynCat D, F₁.toFunctor.obj X = F₂.toFunctor.obj X)
    (happ : ∀ X : SynCat D, e.hom.app X = eqToHom (hobj X)) : F₁ = F₂ := by
  have hF : F₁.toFunctor = F₂.toFunctor := CategoryTheory.Functor.ext_of_iso e hobj happ
  rcases F₁ with @⟨G₁, b₁, c₁⟩; rcases F₂ with @⟨G₂, b₂, c₂⟩
  dsimp only at hF e hm hobj happ; subst hF
  have happ_id : ∀ X : SynCat D, e.hom.app X = 𝟙 (G₁.obj X) := fun X ↦ (happ X).trans (by simp)
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ G₁ b₁.toLaxMonoidal =
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ G₁ b₂.toLaxMonoidal := by
    have hu := hm.unit; rw [happ_id, Category.comp_id] at hu; exact hu
  have hμ : ∀ X Y : SynCat D, @Functor.LaxMonoidal.μ _ _ _ _ _ _ G₁ b₁.toLaxMonoidal X Y =
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ G₁ b₂.toLaxMonoidal X Y := fun X Y ↦ by
    have ht := hm.tensor X Y
    rw [happ_id, happ_id, happ_id, Category.comp_id, id_tensorHom_id, Category.id_comp] at ht
    exact ht
  have hη : @Functor.OplaxMonoidal.η _ _ _ _ _ _ G₁ b₁.toOplaxMonoidal =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ G₁ b₂.toOplaxMonoidal := by
    rw [← Category.id_comp (@Functor.OplaxMonoidal.η _ _ _ _ _ _ G₁ b₁.toOplaxMonoidal),
      ← @Functor.Monoidal.η_ε _ _ _ _ _ _ G₁ b₂.toMonoidal, Category.assoc, ← hε,
      @Functor.Monoidal.ε_η _ _ _ _ _ _ G₁ b₁.toMonoidal, Category.comp_id]
  have hδ : ∀ X Y : SynCat D, @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G₁ b₁.toOplaxMonoidal X Y =
      @Functor.OplaxMonoidal.δ _ _ _ _ _ _ G₁ b₂.toOplaxMonoidal X Y := fun X Y ↦ by
    rw [← Category.id_comp (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ G₁ b₁.toOplaxMonoidal X Y),
      ← @Functor.Monoidal.δ_μ _ _ _ _ _ _ G₁ b₂.toMonoidal X Y, Category.assoc, ← hμ X Y,
      @Functor.Monoidal.μ_δ _ _ _ _ _ _ G₁ b₁.toMonoidal X Y, Category.comp_id]
  cases CategoryTheory.Functor.Braided.ext hε (funext fun X ↦ funext (hμ X)) hη
    (funext fun X ↦ funext (hδ X))
  exact congrArg (@CDUFunctor.mk _ _ _ _ _ _ _ _ G₁ b₁) (Subsingleton.elim c₁ c₂)
end

/-- Every `CDUFunctor` `SynCat D → FinStoch` is braided-monoidally naturally isomorphic to the
canonical CDU functor induced by its extracted `FiniteBayesianNetwork`. -/
noncomputable def cduFunctorCoherenceIso {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (F : CDUFunctor (SynCat D) FinStoch.{u}) :
    LaxBraidedFunctor.of
      (cduFunctorOfBayesianNetwork D (bayesianNetworkOfCDUFunctor D F)).toCDUFunctor.toFunctor ≅
      LaxBraidedFunctor.of F.toFunctor :=
  laxBraidedEqIso (congrArg (cduFunctorOfMechanisms D (fun u ↦ F.toFunctor.obj ⟨[u]⟩))
    (mechOfCPT_cptOfMech (fun u ↦ F.toFunctor.obj ⟨[u]⟩) (extractedMech F))) ≪≫
    @LaxBraidedFunctor.isoMk _ _ _ _ _ _ _ _ _ _ (tensorToCDUNatIso F)
      (tensorToCDUNatIso_isMonoidal F)

/-- Bijective correspondence between finite Bayesian networks on `D` and object-canonical CDU
functors `SynCat D → FinStoch`. -/
noncomputable def bayesianNetworkEquivCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) : FiniteBayesianNetwork.{u} D ≃ CanonicalCDUFunctor.{u} D where
  toFun := cduFunctorOfBayesianNetwork D
  invFun F := bayesianNetworkOfCDUFunctor D F.toCDUFunctor
  left_inv bn := by
    let F := cduFunctorOfBayesianNetwork D bn
    have hmech : extractedMech F.toCDUFunctor = mechOfCPT D bn.stateSpace bn.cpt bn.isCPT := by
      funext v; have hpa := tensorToCDUNatIso_canonical F (paList D v)
      dsimp only [extractedMech]; rw [← Category.assoc]
      change (tensorToCDUNatIso F.toCDUFunctor).hom.app ⟨paList D v⟩ ≫
        F.toCDUFunctor.toFunctor.map (mechanismHom D v) = _
      erw [hpa, eqToHom_refl, Category.id_comp, cduFunctorOfMechanisms_map_mechanism,
        eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rcases bn with ⟨α, K, hK⟩
    dsimp only [bayesianNetworkOfCDUFunctor, cduFunctorOfBayesianNetwork, F] at hmech ⊢
    have hcpt : cptOfMech D α (extractedMech (cduFunctorOfMechanisms D α (mechOfCPT D α K hK))) =
        K := by rw [hmech]; exact cptOfMech_mechOfCPT α K hK
    congr 1
  right_inv F := by
    apply CanonicalCDUFunctor.ext
    have hm := mechOfCPT_cptOfMech (D := D) (fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩)
      (extractedMech F.toCDUFunctor)
    change cduFunctorOfMechanisms D (fun u ↦ F.toCDUFunctor.toFunctor.obj ⟨[u]⟩)
      (mechOfCPT D _ (cptOfMech D _ (extractedMech F.toCDUFunctor)) _) = F.toCDUFunctor
    rw [hm]; exact cduFunctor_ext_of_monoidalIso (tensorToCDUNatIso F.toCDUFunctor)
      (tensorToCDUNatIso_isMonoidal F.toCDUFunctor)
      (fun X ↦ canonical_obj_eq F X.toList) (fun X ↦ tensorToCDUNatIso_canonical F X.toList)

private def cptSubtypeOfBN {V : Type u} {D : Digraph V} {α : V → FinStoch.{u}}
    (bn : FiniteBayesianNetwork.{u} D) (h : bn.stateSpace = α) :
    { K : ∀ v : V, (∀ w : D.inNeighborSet v, (α w.1).carrier) → (α v).carrier → ℝ //
        ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (α v).carrier) D K } :=
  h ▸ ⟨bn.cpt, bn.isCPT⟩
private lemma bn_eq_of_cptSubtype {V : Type u} {D : Digraph V} {α : V → FinStoch.{u}}
    (bn : FiniteBayesianNetwork.{u} D) (h : bn.stateSpace = α) :
    (⟨α, (cptSubtypeOfBN bn h).1, (cptSubtypeOfBN bn h).2⟩ :
      FiniteBayesianNetwork.{u} D) = bn := by
  rcases bn with ⟨β, K, hK⟩; dsimp only at h; subst h; rfl

/-- Bijective correspondence between conditional probability table families on `D` for a fixed
vertex state-space assignment `α` and `α`-anchored CDU functors `SynCat D → FinStoch`. -/
noncomputable def cptFamilyEquivAnchoredCDUFunctor {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (α : V → FinStoch.{u}) :
    { K : ∀ v : V, (∀ w : D.inNeighborSet v, (α w.1).carrier) → (α v).carrier → ℝ //
        ProbabilityTheory.IsCondProbTableFamily (α := fun v ↦ (α v).carrier) D K } ≃
      AnchoredCDUFunctor.{u} D α where
  toFun K := ⟨bayesianNetworkEquivCDUFunctor D ⟨α, K.1, K.2⟩, fun _ ↦ rfl⟩
  invFun G := cptSubtypeOfBN ((bayesianNetworkEquivCDUFunctor D).symm G.toCanonicalCDUFunctor)
    (funext G.obj_singleton)
  left_inv K := by
    rcases K with ⟨K, hK⟩
    have hbn : (bayesianNetworkEquivCDUFunctor D).symm
        (bayesianNetworkEquivCDUFunctor D ⟨α, K, hK⟩) = ⟨α, K, hK⟩ :=
      (bayesianNetworkEquivCDUFunctor D).left_inv ⟨α, K, hK⟩
    have hst : ((bayesianNetworkEquivCDUFunctor D).symm
        (bayesianNetworkEquivCDUFunctor D ⟨α, K, hK⟩)).stateSpace = α := rfl
    change cptSubtypeOfBN _ hst = ⟨K, hK⟩; revert hst; rw [hbn]; intro hst'
    cases Subsingleton.elim hst' rfl; rfl
  right_inv G := AnchoredCDUFunctor.ext
    ((congrArg (bayesianNetworkEquivCDUFunctor D) (bn_eq_of_cptSubtype _ _)).trans
      ((bayesianNetworkEquivCDUFunctor D).right_inv G.toCanonicalCDUFunctor))

/-- Local stochastic mechanism morphism `listTensorObj bn.stateSpace (paList D v) ⟶ bn.stateSpace v`
obtained by evaluating `bayesianNetworkEquivCDUFunctor D bn` on `mechanismHom D v`. -/
noncomputable def cduMechanismHom {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (bn : FiniteBayesianNetwork.{u} D) (v : V) :
    listTensorObj bn.stateSpace (paList D v) ⟶ bn.stateSpace v :=
  let F := (bayesianNetworkEquivCDUFunctor D bn).toCDUFunctor.toFunctor
  eqToHom (rfl : listTensorObj bn.stateSpace (paList D v) = F.obj ⟨paList D v⟩) ≫
    F.map (mechanismHom D v) ≫ eqToHom (rfl : F.obj ⟨[v]⟩ = bn.stateSpace v)

@[simp] theorem cduMechanismHom_mat_apply {V : Type u} [Fintype V] [LinearOrder V] (D : Digraph V)
    (bn : FiniteBayesianNetwork.{u} D) (v : V)
    (u : ∀ w : D.inNeighborSet v, (bn.stateSpace w.1).carrier) (a : (bn.stateSpace v).carrier) :
    (cduMechanismHom D bn v).mat a (paTupleEquiv D bn.stateSpace v u) = bn.cpt v u a := by
  have hm : cduMechanismHom D bn v = mechOfCPT D bn.stateSpace bn.cpt bn.isCPT v := by
    change 𝟙 _ ≫ (cduFunctorOfMechanisms D bn.stateSpace
      (mechOfCPT D bn.stateSpace bn.cpt bn.isCPT)).toFunctor.map (mechanismHom D v) ≫ 𝟙 _ = _
    erw [Category.id_comp, Category.comp_id, cduFunctorOfMechanisms_map_mechanism,
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hm]
  change bn.cpt v ((paTupleEquiv D bn.stateSpace v).symm (paTupleEquiv D bn.stateSpace v u)) a = _
  rw [(paTupleEquiv D bn.stateSpace v).symm_apply_apply]

/-- Joint Bayesian network distribution recovered as the product over all nodes of the stochastic
matrices assigned to `mechanismHom D v` by `bayesianNetworkEquivCDUFunctor D bn`, together with
normalization when `D` is acyclic. -/
theorem bayesianJointDist_eq_prod_cduMechanism {V : Type u} [Fintype V] [LinearOrder V]
    (D : Digraph V) (bn : FiniteBayesianNetwork.{u} D) :
    (∀ x : ∀ v : V, (bn.stateSpace v).carrier,
      ProbabilityTheory.bayesianJointDist (α := fun v ↦ (bn.stateSpace v).carrier) D bn.cpt x =
        ∏ v : V, (cduMechanismHom D bn v).mat (x v)
          (paTupleEquiv D bn.stateSpace v (fun w ↦ x w.1))) ∧
    (D.IsAcyclic → ProbabilityTheory.IsProbDist
      (ProbabilityTheory.bayesianJointDist
        (α := fun v ↦ (bn.stateSpace v).carrier) D bn.cpt)) :=
  ⟨fun x ↦ (ProbabilityTheory.bayesianJointDist_apply D bn.cpt x).trans
    (Finset.prod_congr rfl fun v _ ↦ (cduMechanismHom_mat_apply D bn v _ (x v)).symm),
    fun hD ↦ ProbabilityTheory.isProbDist_bayesianJointDist hD bn.isCPT⟩

/-- Concrete 3-node XOR collider `FiniteBayesianNetwork` on `Digraph.colliderDigraph`. -/
@[expose] noncomputable def colliderXorBayesianNetwork :
    FiniteBayesianNetwork.{0} Digraph.colliderDigraph where
  stateSpace _ := FinStoch.of Bool
  cpt := ProbabilityTheory.colliderXorCPT
  isCPT := ProbabilityTheory.isCondProbTableFamily_colliderXorCPT

/-- Non-vacuity of the CDU-functor / Bayesian-network correspondence on the 3-node XOR collider DAG:
`Digraph.colliderDigraph` is nonempty and acyclic, `colliderXorBayesianNetwork` round-trips under
`bayesianNetworkEquivCDUFunctor`, its CDU mechanism matrices multiply to Bernstein's parity law
`ProbabilityTheory.noisyXorTripleDist 1`, and the induced child mechanism matrix is non-constant. -/
theorem exists_nontrivial_cduBayesian_collider :
    ∃ (D : Digraph (Fin 3)) (bn : FiniteBayesianNetwork.{0} D),
      D ≠ ⊥ ∧ D.IsAcyclic ∧
      (bayesianNetworkEquivCDUFunctor D).symm (bayesianNetworkEquivCDUFunctor D bn) = bn ∧
      ProbabilityTheory.IsProbDist
        (ProbabilityTheory.bayesianJointDist (α := fun v ↦ (bn.stateSpace v).carrier) D bn.cpt) ∧
      (∃ x₁ x₂ : ∀ v : Fin 3, (bn.stateSpace v).carrier,
        (∏ v : Fin 3, (cduMechanismHom D bn v).mat (x₁ v)
          (paTupleEquiv D bn.stateSpace v (fun w ↦ x₁ w.1))) ≠
        (∏ v : Fin 3, (cduMechanismHom D bn v).mat (x₂ v)
          (paTupleEquiv D bn.stateSpace v (fun w ↦ x₂ w.1)))) ∧
      ∃ (a₁ a₂ : (bn.stateSpace 2).carrier)
        (t : (listTensorObj bn.stateSpace (paList D 2)).carrier),
        (cduMechanismHom D bn 2).mat a₁ t ≠ (cduMechanismHom D bn 2).mat a₂ t := by
  let D := Digraph.colliderDigraph; let bn := colliderXorBayesianNetwork
  have hprod : ∀ x : Fin 3 → Bool,
      (∏ v : Fin 3, (cduMechanismHom D bn v).mat (x v)
        (paTupleEquiv D bn.stateSpace v (fun w ↦ x w.1))) =
        ProbabilityTheory.noisyXorTripleDist 1 x := fun x ↦
    ((bayesianJointDist_eq_prod_cduMechanism D bn).1 x).symm.trans
      (congrFun ProbabilityTheory.bayesianJointDist_colliderXorCPT_eq_noisyXorTripleDist x)
  let x₁ : Fin 3 → Bool := fun _ ↦ false; let x₂ : Fin 3 → Bool := ![false, false, true]
  have hx₁ : ProbabilityTheory.noisyXorTripleDist 1 x₁ = 1 / 4 := by
    rw [ProbabilityTheory.noisyXorTripleDist_apply, ProbabilityTheory.boolParitySign_apply]
    simp [x₁]; norm_num
  have hx₂ : ProbabilityTheory.noisyXorTripleDist 1 x₂ = 0 := by
    rw [ProbabilityTheory.noisyXorTripleDist_apply, ProbabilityTheory.boolParitySign_apply]
    simp [x₂]
  refine ⟨D, bn, fun h ↦ by have hadj : D.Adj 0 2 := ⟨.inl rfl, rfl⟩; rw [h] at hadj; exact hadj,
    Digraph.isAcyclic_colliderDigraph, (bayesianNetworkEquivCDUFunctor D).left_inv bn,
    (bayesianJointDist_eq_prod_cduMechanism D bn).2 Digraph.isAcyclic_colliderDigraph,
    ⟨x₁, x₂, by erw [hprod x₁, hprod x₂, hx₁, hx₂]; norm_num⟩,
    false, true, paTupleEquiv D bn.stateSpace 2 (fun _ ↦ false), ?_⟩
  rw [cduMechanismHom_mat_apply D bn 2 (fun _ ↦ false) false,
    cduMechanismHom_mat_apply D bn 2 (fun _ ↦ false) true]
  intro heq
  have hj₁ : ProbabilityTheory.bayesianJointDist (α := fun _ ↦ Bool) D bn.cpt x₁ = 1 / 4 :=
    (congrFun ProbabilityTheory.bayesianJointDist_colliderXorCPT_eq_noisyXorTripleDist x₁).trans hx₁
  have hj₂ : ProbabilityTheory.bayesianJointDist (α := fun _ ↦ Bool) D bn.cpt x₂ = 0 :=
    (congrFun ProbabilityTheory.bayesianJointDist_colliderXorCPT_eq_noisyXorTripleDist x₂).trans hx₂
  erw [ProbabilityTheory.bayesianJointDist_apply, Fin.prod_univ_three] at hj₁ hj₂
  have hpa0 : (fun w : D.inNeighborSet 0 ↦ x₂ w.1) = (fun w ↦ x₁ w.1) :=
    funext fun ⟨_, hw⟩ ↦ False.elim (by cases hw.2)
  have hpa1 : (fun w : D.inNeighborSet 1 ↦ x₂ w.1) = (fun w ↦ x₁ w.1) :=
    funext fun ⟨_, hw⟩ ↦ False.elim (by cases hw.2)
  have hpa2 : (fun w : D.inNeighborSet 2 ↦ x₂ w.1) = (fun _ ↦ false) := by
    funext ⟨w, hw⟩; rcases hw.1 with rfl | rfl <;> rfl
  simp only [x₁, x₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hpa0, hpa1, hpa2, ← heq] at hj₁ hj₂
  linarith

end BayesianNetworkCorrespondence

end Papers.arxiv_2212_08981
