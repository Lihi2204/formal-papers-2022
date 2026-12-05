module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.Defs

/-!
# Preliminaries: Classical Recalls, Hom-Quadratic Sets, and Set-Theoretic HYBE Basics

This module provides 1-to-1 recalls inside `namespace Papers.«arxiv-2212.00274»` of the Section 2
preliminary theorems from `PaperLib.Algebra.YangBaxter.LeftQuasigroup` (Lemma 2.1, Theorems
2.2--2.3, Lemma 2.4, Shcherbacov's image remarks (`isLeftQuasigroup_range`), Corollary 2.8,
Theorem 2.9, Lemmas 2.10--2.11, and Theorem 2.12), together with the API for Hom-quadratic sets,
morphisms, equivalences, Corollary 2.5, and basic properties of set-theoretic HYBE solutions.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter

/-! ### Section 1: 1-to-1 Recalls of Section 2 Classical Preliminaries -/

section ClassicalRecalls
open CategoryTheory
universe u
variable {X X' : Type*}

/-- Lemma 2.1(1) (`\label{sec2:mark1}`): a quadratic set $(X, r)$ is involutive iff
$\lambda_{\lambda_x(y)}(\rho_y(x)) = x$ and $\rho_{\rho_x(y)}(\lambda_y(x)) = x$ for all
$x, y \in X$. -/
theorem involutive_iff_ybeLeft_ybeRight (r : X × X → X × X) :
    Function.Involutive r ↔
      (∀ x y : X, ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x) ∧
      (∀ x y : X, ybeRight r (ybeRight r x y) (ybeLeft r y x) = x) :=
  YangBaxter.involutive_iff_ybeLeft_ybeRight r

/-- Lemma 2.1(2) (`\label{lndequiv}`): a left non-degenerate quadratic set $(X, r)$ is involutive
iff $\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$ for all $x, y \in X$. -/
theorem isLeftNondegenerate_involutive_iff_ybeRight {r : X × X → X × X}
    (hL : IsLeftNondegenerate r) :
    Function.Involutive r ↔ ∀ x y : X, ybeRight r y x = (hL.leftPerm (ybeLeft r x y)).symm x :=
  hL.involutive_iff_ybeRight

/-- Theorem 2.2 (`\label{YBEs}`, Etingof--Schedler--Soloviev): component-map characterization of
set-theoretic YBE solutions. -/
theorem isYBESolution_iff_ybeLeft_ybeRight (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X,
        ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) = ybeLeft r x (ybeLeft r y z)) ∧
      (∀ x y z : X,
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
          ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y)) ∧
      (∀ x y z : X,
        ybeRight r z (ybeRight r y x) =
          ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) :=
  YangBaxter.isYBESolution_iff_ybeLeft_ybeRight r

/-- Theorem 2.3 (`\label{LNDISYBE}`, Cedó--Jespers--Okniński): a left non-degenerate involutive
quadratic set is a YBE solution iff $\lambda_x \lambda_{\lambda_x^{-1}(y)} =
\lambda_y \lambda_{\lambda_y^{-1}(x)}$ for all $x, y \in X$. -/
theorem isLeftNondegenerate_isYBESolution_iff_of_involutive {r : X × X → X × X}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) :
    IsYBESolution r ↔
      ∀ x y : X, ybeLeft r x ∘ ybeLeft r ((hL.leftPerm x).symm y) =
        ybeLeft r y ∘ ybeLeft r ((hL.leftPerm y).symm x) :=
  hL.isYBESolution_iff_of_involutive hI

/-- Lemma 2.4(1)-(2) (`\label{lemmorph}`): a map $f : X \to X'$ is a morphism of quadratic sets
iff it intertwines both $\lambda_x$ and $\rho_x$. -/
theorem isSolHom_iff_ybeLeft_and_ybeRight (r : X × X → X × X) (r' : X' × X' → X' × X')
    (f : X → X') :
    IsSolHom r r' f ↔
      (∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f) ∧
      (∀ x : X, f ∘ ybeRight r x = ybeRight r' (f x) ∘ f) :=
  YangBaxter.isSolHom_iff_ybeLeft_and_ybeRight r r' f

/-- Lemma 2.4 (`\label{lemmorph}`): for left non-degenerate involutive quadratic sets, all four
morphism characterizations are equivalent. -/
theorem isSolHom_tfae {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (f : X → X') :
    [IsSolHom r r' f,
      (∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f) ∧
        (∀ x : X, f ∘ ybeRight r x = ybeRight r' (f x) ∘ f),
      ∀ x : X, f ∘ ybeLeft r x = ybeLeft r' (f x) ∘ f,
      ∀ x : X, f ∘ (hL.leftPerm x).symm = (hL'.leftPerm (f x)).symm ∘ f].TFAE :=
  hL.isSolHom_tfae hI hL' hI' f

/-- Section 2 remark (Shcherbacov): the image of an endomorphism of a left quasigroup is a left
quasigroup. -/
theorem isLeftQuasigroup_range {Q : Type*} [LeftQuasigroup Q] (α : Q →ₙ* Q) :
    IsLeftQuasigroup ↥(Set.range α) :=
  LeftQuasigroup.isLeftQuasigroup_range α

/-- Section 2 remark (Shcherbacov): a surjective magma homomorphism from a left quasigroup to a
groupoid need not have a left quasigroup codomain. -/
theorem exists_mulHom_surjective_not_isLeftQuasigroup :
    ∃ (Q M : Type) (instQ : LeftQuasigroup Q) (instM : Mul M) (f : @MulHom Q M instQ.toMul instM),
      Nontrivial Q ∧ Nontrivial M ∧ Function.Surjective f ∧ ¬ @IsLeftQuasigroup M instM :=
  _root_.exists_mulHom_surjective_not_isLeftQuasigroup

/-- Corollary 2.8 (`\label{LemlndiqLqg}`): categorical isomorphism $\mathsf{QS} \simeq \mathsf{QG}$
via mutually inverse functors $G$ and $S$. -/
noncomputable abbrev lndiQuadEquivLeftQuasigroup : LNDIQuadCat.{u} ≌ LeftQuasigroupCat.{u} :=
  YangBaxter.lndiQuadEquivLeftQuasigroup.{u}

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{QS}}$ (Corollary 2.8). -/
theorem lndiQuadToLeftQuasigroup_comp_leftQuasigroupToLNDIQuad :
    lndiQuadToLeftQuasigroup.{u} ⋙ leftQuasigroupToLNDIQuad.{u} = 𝟭 LNDIQuadCat.{u} :=
  YangBaxter.lndiQuadToLeftQuasigroup_comp_leftQuasigroupToLNDIQuad.{u}

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{QG}}$ (Corollary 2.8). -/
theorem leftQuasigroupToLNDIQuad_comp_lndiQuadToLeftQuasigroup :
    leftQuasigroupToLNDIQuad.{u} ⋙ lndiQuadToLeftQuasigroup.{u} = 𝟭 LeftQuasigroupCat.{u} :=
  YangBaxter.leftQuasigroupToLNDIQuad_comp_lndiQuadToLeftQuasigroup.{u}

/-- Theorem 2.9 (`\label{TemLndisC}`, Rump): categorical isomorphism
$\mathsf{S}_{\mathrm{ybe}} \simeq \mathsf{CS}$. -/
noncomputable abbrev lndiBraidEquivCycleSet : LNDIBraidCat.{u} ≌ CycleSetCat.{u} :=
  YangBaxter.lndiBraidEquivCycleSet.{u}

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{S}_{\mathrm{ybe}}}$
(Theorem 2.9). -/
theorem lndiBraidToCycleSet_comp_cycleSetToLNDIBraid :
    lndiBraidToCycleSet.{u} ⋙ cycleSetToLNDIBraid.{u} = 𝟭 LNDIBraidCat.{u} :=
  YangBaxter.lndiBraidToCycleSet_comp_cycleSetToLNDIBraid.{u}

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{CS}}$ (Theorem 2.9). -/
theorem cycleSetToLNDIBraid_comp_lndiBraidToCycleSet :
    cycleSetToLNDIBraid.{u} ⋙ lndiBraidToCycleSet.{u} = 𝟭 CycleSetCat.{u} :=
  YangBaxter.cycleSetToLNDIBraid_comp_lndiBraidToCycleSet.{u}

/-- Lemma 2.10 (`\label{lemPhi}`, Bonatto): $\Delta$-bijectivity is equivalent to the existence of
a dual operation $\circ$ satisfying $(x \cdot y) \circ (y \cdot x) = x$ and
$(x \circ y) \cdot (y \circ x) = x$. -/
theorem isDeltaBijective_iff_exists_dual (Q : Type*) [Mul Q] :
    IsDeltaBijective Q ↔
      ∃ circ : Q → Q → Q,
        (∀ x y : Q, circ (x * y) (y * x) = x) ∧ (∀ x y : Q, circ x y * circ y x = x) :=
  _root_.isDeltaBijective_iff_exists_dual Q

/-- Lemma 2.10 (uniqueness part): the dual operation $\circ$ on a $\Delta$-bijective groupoid is
unique. -/
theorem isDeltaBijective_existsUnique_dual (Q : Type*) [Mul Q] [IsDeltaBijective Q] :
    ∃! circ : Q → Q → Q,
      (∀ x y : Q, circ (x * y) (y * x) = x) ∧ (∀ x y : Q, circ x y * circ y x = x) :=
  IsDeltaBijective.existsUnique_dual Q

/-- Lemma 2.10 (explicit inverse of $\Delta$): for a $\Delta$-bijective groupoid, the inverse of
$\Delta(x, y) = (x \cdot y, y \cdot x)$ is $(x, y) \mapsto (x \circ y, y \circ x)$. -/
theorem magmaDiagEquiv_symm_apply (Q : Type*) [Mul Q] [IsDeltaBijective Q] (x y : Q) :
    (magmaDiagEquiv Q).symm (x, y) = (deltaDualOp Q x y, deltaDualOp Q y x) :=
  _root_.magmaDiagEquiv_symm_apply Q x y

/-- Lemma 2.11 (`\label{lem2div}`, Bonatto): in a $\Delta$-bijective groupoid, the squaring map
$x \mapsto x^2$ is bijective. -/
theorem isDeltaBijective_bijective_sq (Q : Type*) [Mul Q] [IsDeltaBijective Q] :
    Function.Bijective (fun x : Q ↦ x * x) :=
  IsDeltaBijective.bijective_sq

/-- Theorem 2.12 (Rump): categorical isomorphism
$\mathsf{ndiS}_{\mathrm{ybe}} \simeq \mathsf{ndCS}$. -/
noncomputable abbrev ndiBraidEquivNDCycleSet : NDIBraidCat.{u} ≌ NDCycleSetCat.{u} :=
  YangBaxter.ndiBraidEquivNDCycleSet.{u}

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{ndiS}_{\mathrm{ybe}}}$
(Theorem 2.12). -/
theorem ndiBraidToNDCycleSet_comp_ndCycleSetToNDIBraid :
    ndiBraidToNDCycleSet.{u} ⋙ ndCycleSetToNDIBraid.{u} = 𝟭 NDIBraidCat.{u} :=
  YangBaxter.ndiBraidToNDCycleSet_comp_ndCycleSetToNDIBraid.{u}

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{ndCS}}$ (Theorem 2.12). -/
theorem ndCycleSetToNDIBraid_comp_ndiBraidToNDCycleSet :
    ndCycleSetToNDIBraid.{u} ⋙ ndiBraidToNDCycleSet.{u} = 𝟭 NDCycleSetCat.{u} :=
  YangBaxter.ndCycleSetToNDIBraid_comp_ndiBraidToNDCycleSet.{u}

end ClassicalRecalls

/-! ### Section 2: Hom-Quadratic Sets, Morphisms, Equivalences, and Basic Set-HYBE API -/

section HomQuadraticAPI
variable {X X' X'' : Type*}

/-- Pointwise characterization of `IsHomQuadratic` on pairs in $X \times X$. -/
theorem isHomQuadratic_iff_forall (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic r α ↔ ∀ x y : X, r (α x, α y) = (α (r (x, y)).1, α (r (x, y)).2) :=
  ⟨fun h x y ↦ congr_fun h (x, y), fun h ↦ funext fun ⟨x, y⟩ ↦ h x y⟩

/-- A map $\alpha : X \to X$ makes $(X, r, \alpha)$ a Hom-quadratic set iff $\alpha$ is an
endomorphism of $(X, r)$. -/
theorem isHomQuadratic_iff_isSolHom (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic r α ↔ IsSolHom r r α := by
  rw [isHomQuadratic_iff_forall, isSolHom_iff]

/-- Every quadratic set $(X, r)$ forms a Hom-quadratic set with the identity map $\mathrm{id}_X$. -/
theorem isHomQuadratic_id (r : X × X → X × X) : IsHomQuadratic r id :=
  (isHomQuadratic_iff_forall r id).mpr fun _ _ ↦ rfl

/-- Endomorphisms of a quadratic set $(X, r)$ are closed under composition. -/
theorem IsHomQuadratic.comp {r : X × X → X × X} {α β : X → X}
    (hα : IsHomQuadratic r α) (hβ : IsHomQuadratic r β) : IsHomQuadratic r (α ∘ β) := by
  rw [isHomQuadratic_iff_isSolHom] at hα hβ ⊢
  exact isSolHom_comp hα hβ

/-- Iterates $\alpha^{[n]}$ of an endomorphism of $(X, r)$ remain endomorphisms of $(X, r)$. -/
theorem IsHomQuadratic.iterate {r : X × X → X × X} {α : X → X}
    (hα : IsHomQuadratic r α) (n : ℕ) : IsHomQuadratic r (α^[n]) := by
  induction n with
  | zero => exact isHomQuadratic_id r
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hα

/-- The identity map on $X$ is a morphism of Hom-quadratic sets on $(X, r, \alpha)$. -/
theorem isHomQuadraticHom_id (r : X × X → X × X) (α : X → X) :
    IsHomQuadraticHom r α r α id := ⟨isSolHom_id r, rfl⟩

/-- Morphisms of Hom-quadratic sets are closed under composition. -/
theorem IsHomQuadraticHom.comp {r : X × X → X × X} {α : X → X}
    {r' : X' × X' → X' × X'} {α' : X' → X'} {r'' : X'' × X'' → X'' × X''} {α'' : X'' → X''}
    {g : X' → X''} {f : X → X'}
    (hg : IsHomQuadraticHom r' α' r'' α'' g) (hf : IsHomQuadraticHom r α r' α' f) :
    IsHomQuadraticHom r α r'' α'' (g ∘ f) :=
  ⟨isSolHom_comp hg.1 hf.1, by
    rw [Function.comp_assoc, hf.2, ← Function.comp_assoc, hg.2, Function.comp_assoc]⟩

/-- Identifying quadratic sets with Hom-quadratic sets via $\alpha = \mathrm{id}$ makes
Hom-quadratic morphisms coincide with quadratic-set morphisms. -/
@[simp high] theorem isHomQuadraticHom_id_id_iff (r : X × X → X × X) (r' : X' × X' → X' × X')
    (f : X → X') : IsHomQuadraticHom r id r' id f ↔ IsSolHom r r' f := by
  simp only [isHomQuadraticHom_iff, Function.comp_id, Function.id_comp, and_true]

/-- Corollary 2.5 (`\label{corHQS}`): $(X, r, \alpha)$ is a Hom-quadratic set iff
$\alpha \circ \lambda_x = \lambda_{\alpha(x)} \circ \alpha$ and
$\alpha \circ \rho_x = \rho_{\alpha(x)} \circ \alpha$ for all $x \in X$. -/
theorem isHomQuadratic_iff_ybeLeft_ybeRight (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic r α ↔
      (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) ∧
      (∀ x : X, α ∘ ybeRight r x = ybeRight r (α x) ∘ α) := by
  rw [isHomQuadratic_iff_isSolHom, isSolHom_iff_ybeLeft_and_ybeRight]

namespace HomQuadraticEquiv
variable {r : X × X → X × X} {α : X → X} {r' : X' × X' → X' × X'} {α' : X' → X'}
  {r'' : X'' × X'' → X'' × X''} {α'' : X'' → X''}

/-- `EquivLike` instance for `HomQuadraticEquiv`. -/
instance instEquivLike : EquivLike (HomQuadraticEquiv r α r' α') X X' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk s₁ _ =>
      cases e₂ with | mk s₂ _ => congr; exact SolEquiv.ext (congr_fun h₁)

@[ext] lemma ext {e₁ e₂ : HomQuadraticEquiv r α r' α'} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toSolEquiv (e : HomQuadraticEquiv r α r' α') (x : X) :
    e.toSolEquiv x = e x := rfl

@[simp, grind =] lemma coe_toEquiv (e : HomQuadraticEquiv r α r' α') (x : X) :
    e.toEquiv x = e x := rfl

lemma map_pair (e : HomQuadraticEquiv r α r' α') (x y : X) :
    r' (e x, e y) = (e (r (x, y)).1, e (r (x, y)).2) := e.toSolEquiv.map_pair x y

lemma map_hom_apply (e : HomQuadraticEquiv r α r' α') (x : X) : e (α x) = α' (e x) := e.map_hom x

/-- Every `HomQuadraticEquiv` is a morphism of Hom-quadratic sets. -/
theorem isHomQuadraticHom (e : HomQuadraticEquiv r α r' α') : IsHomQuadraticHom r α r' α' e :=
  ⟨e.toSolEquiv.isSolHom, funext e.map_hom⟩

/-- Reflexivity of `HomQuadraticEquiv`. -/
@[expose] def refl (r : X × X → X × X) (α : X → X) : HomQuadraticEquiv r α r α :=
  ⟨SolEquiv.refl r, fun _ ↦ rfl⟩

@[simp, grind =] lemma refl_apply (r : X × X → X × X) (α : X → X) (x : X) : refl r α x = x := rfl

/-- Symmetry (inverse) of `HomQuadraticEquiv`. -/
@[expose] def symm (e : HomQuadraticEquiv r α r' α') : HomQuadraticEquiv r' α' r α where
  toSolEquiv := SolEquiv.symm e.toSolEquiv
  map_hom x' := e.toEquiv.injective <|
    (e.toSolEquiv.apply_symm_apply (α' x')).trans <|
      (congr_arg α' (e.toSolEquiv.apply_symm_apply x')).symm.trans (e.map_hom_apply _).symm

@[simp, grind =] lemma symm_toSolEquiv (e : HomQuadraticEquiv r α r' α') :
    (symm e).toSolEquiv = SolEquiv.symm e.toSolEquiv := rfl

@[simp, grind =] lemma apply_symm_apply (e : HomQuadraticEquiv r α r' α') (x' : X') :
    e (symm e x') = x' := e.toSolEquiv.apply_symm_apply x'

@[simp, grind =] lemma symm_apply_apply (e : HomQuadraticEquiv r α r' α') (x : X) :
    symm e (e x) = x := e.toSolEquiv.symm_apply_apply x

@[simp, grind =] lemma symm_symm (e : HomQuadraticEquiv r α r' α') : symm (symm e) = e :=
  ext fun _ ↦ rfl

/-- Transitivity (composition) of `HomQuadraticEquiv`. -/
@[expose] def trans (e₁ : HomQuadraticEquiv r α r' α') (e₂ : HomQuadraticEquiv r' α' r'' α'') :
    HomQuadraticEquiv r α r'' α'' where
  toSolEquiv := e₁.toSolEquiv.trans e₂.toSolEquiv
  map_hom x := by
    change e₂ (e₁ (α x)) = α'' (e₂ (e₁ x))
    rw [e₁.map_hom_apply, e₂.map_hom_apply]

@[simp, grind =] lemma trans_apply (e₁ : HomQuadraticEquiv r α r' α')
    (e₂ : HomQuadraticEquiv r' α' r'' α'') (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

private theorem isHomQuadratic_mp (e : HomQuadraticEquiv r α r' α') (h : IsHomQuadratic r α) :
    IsHomQuadratic r' α' := by
  rw [isHomQuadratic_iff_forall] at h ⊢
  intro x' y'
  rw [← e.apply_symm_apply x', ← e.apply_symm_apply y', ← e.map_hom_apply, ← e.map_hom_apply,
    e.map_pair, e.map_pair, h (symm e x') (symm e y'), e.map_hom_apply, e.map_hom_apply]

/-- Invariance of `IsHomQuadratic` across `HomQuadraticEquiv`. -/
theorem isHomQuadratic_iff (e : HomQuadraticEquiv r α r' α') :
    IsHomQuadratic r α ↔ IsHomQuadratic r' α' :=
  ⟨e.isHomQuadratic_mp, e.symm.isHomQuadratic_mp⟩

private lemma map_homMap12 (e : HomQuadraticEquiv r α r' α') (t : X × X × X) :
    homMap12 r' α' (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (homMap12 r α t) := by
  rcases t with ⟨x, y, z⟩; simp only [homMap12_apply, Prod.map_apply, e.map_pair, e.map_hom_apply]

private lemma map_homMap23 (e : HomQuadraticEquiv r α r' α') (t : X × X × X) :
    homMap23 α' r' (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (homMap23 α r t) := by
  rcases t with ⟨x, y, z⟩; simp only [homMap23_apply, Prod.map_apply, e.map_pair, e.map_hom_apply]

private theorem isHYBESolution_mp (e : HomQuadraticEquiv r α r' α') (h : IsHYBESolution r α) :
    IsHYBESolution r' α' := by
  refine ⟨e.isHomQuadratic_iff.mp h.1, funext fun ⟨x', y', z'⟩ ↦ ?_⟩
  have ht : (x', y', z') = Prod.map e (Prod.map e e) (symm e x', symm e y', symm e z') :=
    Prod.ext (e.apply_symm_apply x').symm
      (Prod.ext (e.apply_symm_apply y').symm (e.apply_symm_apply z').symm)
  simp only [Function.comp_apply, ht, e.map_homMap12, e.map_homMap23]
  exact congr_arg (Prod.map e (Prod.map e e)) (congr_fun h.2 (symm e x', symm e y', symm e z'))

/-- Invariance of `IsHYBESolution` across `HomQuadraticEquiv`. -/
theorem isHYBESolution_iff (e : HomQuadraticEquiv r α r' α') :
    IsHYBESolution r α ↔ IsHYBESolution r' α' :=
  ⟨e.isHYBESolution_mp, e.symm.isHYBESolution_mp⟩

end HomQuadraticEquiv

/-- Pointwise characterization of `IsHYBESolution` on pairs and triples. -/
theorem isHYBESolution_iff_forall (r : X × X → X × X) (α : X → X) :
    IsHYBESolution r α ↔
      (∀ x y : X, r (α x, α y) = (α (r (x, y)).1, α (r (x, y)).2)) ∧
      (∀ x y z : X, homMap23 α r (homMap12 r α (homMap23 α r (x, y, z))) =
        homMap12 r α (homMap23 α r (homMap12 r α (x, y, z)))) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨(isHomQuadratic_iff_forall r α).mp h1, fun x y z ↦ congr_fun h2 (x, y, z)⟩,
   fun ⟨h1, h2⟩ ↦ ⟨(isHomQuadratic_iff_forall r α).mpr h1, funext fun ⟨x, y, z⟩ ↦ h2 x y z⟩⟩

/-- A map $r : X \times X \to X \times X$ forms a set-theoretic HYBE solution with $\mathrm{id}_X$
iff $r$ is a set-theoretic solution of the Yang--Baxter equation (line 364). -/
@[simp high] theorem isHYBESolution_id_right_iff (r : X × X → X × X) :
    IsHYBESolution r id ↔ IsYBESolution r := by
  rw [isHYBESolution_iff, homMap12_id, homMap23_id, isYBESolution_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨isHomQuadratic_id r, h.symm⟩⟩

/-- For any map $\alpha : X \to X$, the coordinate twist map $\mathrm{swap}(x, y) = (y, x)$ forms a
set-theoretic HYBE solution $(X, \mathrm{swap}, \alpha)$. -/
theorem isHYBESolution_swap (α : X → X) : IsHYBESolution (Prod.swap : X × X → X × X) α :=
  (isHYBESolution_iff_forall Prod.swap α).mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Example 3.5 (first sentence): the identity map on $X \times X$ forms a set-theoretic HYBE
solution with $\alpha : X \to X$ iff $\alpha \circ \alpha = \alpha$. -/
theorem isHYBESolution_id_left_iff (α : X → X) :
    IsHYBESolution (id : X × X → X × X) α ↔ α ∘ α = α := by
  rw [isHYBESolution_iff_forall]
  refine ⟨fun ⟨_, h⟩ ↦ funext fun x ↦ congr_arg Prod.fst (h x x x), fun hα ↦ ⟨fun _ _ ↦ rfl, ?_⟩⟩
  have hpt : ∀ u : X, α (α u) = α u := congr_fun hα
  intro x y z
  simp only [homMap23_apply, homMap12_apply, id_eq, hpt]

end HomQuadraticAPI

end Papers.arxiv_2212_00274
