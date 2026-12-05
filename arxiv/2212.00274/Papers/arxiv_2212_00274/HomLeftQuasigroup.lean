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

public import Papers.arxiv_2212_00274.Preliminaries

/-!
# Left Hom-Quasigroups and the Categorical Isomorphism $\mathsf{HQS} \simeq \mathsf{HQG}$

This module formalizes left Hom-quasigroups, their morphisms and equivalences, the quadratic-set
bridge (Lemma 2.6), and the categorical isomorphism $\mathsf{HQS} \simeq \mathsf{HQG}$ (Theorem 2.7,
`\label{LemlnditP}`) between left non-degenerate involutive Hom-quadratic sets and left
Hom-quasigroups, together with the full subcategory inclusions $\mathsf{QS} \hookrightarrow
\mathsf{HQS}$ and $\mathsf{QG} \hookrightarrow \mathsf{HQG}$ and their compatibility diagrams,
strictly inside `namespace Papers.«arxiv-2212.00274»`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter
open scoped Papers.arxiv_2212_00274

/-! ### Section 1: Left Hom-Quasigroups, Morphisms, Equivalences, and Quadratic-Set Bridge -/

/-- `IsLNDIHYBESolution r α` holds iff `r` is left non-degenerate, involutive, and satisfies
`IsHYBESolution r α`. -/
theorem isLNDIHYBESolution_iff_isLeftNondegenerate {X : Type*} (r : X × X → X × X) (α : X → X) :
    IsLNDIHYBESolution r α ↔ IsLeftNondegenerate r ∧ Function.Involutive r ∧ IsHYBESolution r α :=
  (isLNDIHYBESolution_iff r α).trans (and_congr (isLeftNondegenerate_iff r).symm Iff.rfl)

namespace HomLeftQuasigroup

/-- Two `HomLeftQuasigroup` structures on `Q` coincide iff `*` and `hom` agree. -/
@[ext] theorem ext {Q : Type*} {q₁ q₂ : HomLeftQuasigroup Q}
    (hmul : ∀ x y : Q, @HMul.hMul Q Q Q (@instHMul Q q₁.toLeftQuasigroup.toMul) x y =
      @HMul.hMul Q Q Q (@instHMul Q q₂.toLeftQuasigroup.toMul) x y)
    (hhom : ∀ x : Q, @hom Q q₁ x = @hom Q q₂ x) : q₁ = q₂ := by
  cases q₁ with | @mk lq₁ h₁ _ =>
    cases q₂ with | @mk lq₂ h₂ _ =>
      have hlq : lq₁ = lq₂ := LeftQuasigroup.ext hmul; subst hlq
      have hh : h₁ = h₂ := funext hhom; subst hh; rfl

variable (Q : Type*) [HomLeftQuasigroup Q]

/-- The distinguished endomorphism `hom` packaged as a `MulHom`. -/
@[expose] def homMulHom : Q →ₙ* Q where
  toFun := hom
  map_mul' := hom_mul

lemma homMulHom_def : (homMulHom Q : Q → Q) = hom := rfl

@[simp, grind =] lemma homMulHom_apply (x : Q) : homMulHom Q x = hom x := rfl

variable {Q} in
/-- The endomorphism `hom` of a left Hom-quasigroup preserves left division. -/
@[simp, grind =] theorem hom_ldiv (x y : Q) :
    hom (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (hom x) (hom y) :=
  (homMulHom Q).map_ldiv x y

/-- View a left quasigroup `Q` as a left Hom-quasigroup `(Q, id)`. -/
@[expose, instance_reducible] def ofId (Q : Type*) [LeftQuasigroup Q] : HomLeftQuasigroup Q where
  hom := id
  hom_mul _ _ := rfl

@[simp, grind =] lemma ofId_hom (Q : Type*) [LeftQuasigroup Q] (x : Q) :
    @hom Q (ofId Q) x = x := rfl

end HomLeftQuasigroup

/-- The identity map satisfies `IsHomLeftQuasigroup`. -/
theorem isHomLeftQuasigroup_id (Q : Type*) [LeftQuasigroup Q] :
    IsHomLeftQuasigroup Q id := fun _ _ ↦ rfl

/-- The endomorphism of a `HomLeftQuasigroup` satisfies `IsHomLeftQuasigroup`. -/
theorem HomLeftQuasigroup.isHomLeftQuasigroup (Q : Type*) [HomLeftQuasigroup Q] :
    IsHomLeftQuasigroup Q HomLeftQuasigroup.hom := HomLeftQuasigroup.hom_mul

/-- `IsHomLeftQuasigroupMul op id` reduces to `IsLeftQuasigroupMul op`. -/
@[simp high] theorem isHomLeftQuasigroupMul_id_iff {X : Type*} (op : X → X → X) :
    IsHomLeftQuasigroupMul op id ↔ IsLeftQuasigroupMul op := by
  simp only [isHomLeftQuasigroupMul_iff, id_eq, implies_true, and_true]

/-- Every `HomLeftQuasigroup` satisfies `IsHomLeftQuasigroupMul`. -/
theorem HomLeftQuasigroup.isHomLeftQuasigroupMul (Q : Type*) [HomLeftQuasigroup Q] :
    IsHomLeftQuasigroupMul (fun x y : Q ↦ x * y) HomLeftQuasigroup.hom :=
  ⟨LeftQuasigroup.isLeftQuasigroup Q, HomLeftQuasigroup.hom_mul⟩

/-- Construct a `HomLeftQuasigroup` structure on `X` from `IsHomLeftQuasigroupMul op α`. -/
@[expose, instance_reducible] noncomputable def HomLeftQuasigroup.ofIsHomLeftQuasigroupMul
    {X : Type*} {op : X → X → X} {α : X → X} (h : IsHomLeftQuasigroupMul op α) :
    HomLeftQuasigroup X where
  mul := op
  ldiv x y := (Equiv.ofBijective (op x) (h.1 x)).symm y
  mul_ldiv_cancel x y := (Equiv.ofBijective (op x) (h.1 x)).apply_symm_apply y
  ldiv_mul_cancel x y := (Equiv.ofBijective (op x) (h.1 x)).symm_apply_apply y
  hom := α
  hom_mul := h.2

@[simp] lemma HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_mul {X : Type*}
    {op : X → X → X} {α : X → X} (h : IsHomLeftQuasigroupMul op α) (x y : X) :
    @HMul.hMul X X X (@instHMul X (ofIsHomLeftQuasigroupMul h).toLeftQuasigroup.toMul) x y =
      op x y := rfl

@[simp] lemma HomLeftQuasigroup.ofIsHomLeftQuasigroupMul_hom {X : Type*}
    {op : X → X → X} {α : X → X} (h : IsHomLeftQuasigroupMul op α) (x : X) :
    @HomLeftQuasigroup.hom X (ofIsHomLeftQuasigroupMul h) x = α x := rfl

namespace HomLeftQuasigroupHom

variable {A B C D : Type*} [HomLeftQuasigroup A] [HomLeftQuasigroup B]
  [HomLeftQuasigroup C] [HomLeftQuasigroup D]

/-- `FunLike` instance for `HomLeftQuasigroupHom`. -/
instance instFunLike : FunLike (HomLeftQuasigroupHom A B) A B where
  coe f := f.toMulHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `MulHomClass` instance for `HomLeftQuasigroupHom`. -/
instance instMulHomClass : MulHomClass (HomLeftQuasigroupHom A B) A B where
  map_mul f := f.map_mul'

@[ext] lemma ext {f g : HomLeftQuasigroupHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] lemma coe_toMulHom (f : HomLeftQuasigroupHom A B) (x : A) :
    f.toMulHom x = f x := rfl

@[simp, grind =] lemma mk_coe (f : A →ₙ* B)
    (hf : ∀ x : A, f (HomLeftQuasigroup.hom x) = HomLeftQuasigroup.hom (f x)) (x : A) :
    (⟨f, hf⟩ : HomLeftQuasigroupHom A B) x = f x := rfl

/-- Every morphism of left Hom-quasigroups intertwines `HomLeftQuasigroup.hom`. -/
@[simp, grind =] theorem map_hom (f : HomLeftQuasigroupHom A B) (x : A) :
    f (HomLeftQuasigroup.hom x) = HomLeftQuasigroup.hom (f x) := f.map_hom' x

/-- Every morphism of left Hom-quasigroups preserves left division. -/
@[simp, grind =] theorem map_ldiv (f : HomLeftQuasigroupHom A B) (x y : A) :
    f (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (f x) (f y) := f.toMulHom.map_ldiv x y

variable (A) in
/-- Identity morphism of a left Hom-quasigroup `A`. -/
@[expose] def id : HomLeftQuasigroupHom A A where
  toMulHom := MulHom.id A
  map_hom' _ := rfl

lemma id_def : (id A : A → A) = _root_.id := rfl

@[simp, grind =] lemma id_apply (x : A) : id A x = x := rfl

/-- Composition of morphisms of left Hom-quasigroups. -/
@[expose] def comp (g : HomLeftQuasigroupHom B C) (f : HomLeftQuasigroupHom A B) :
    HomLeftQuasigroupHom A C where
  toMulHom := g.toMulHom.comp f.toMulHom
  map_hom' x := by
    change g (f (HomLeftQuasigroup.hom x)) = HomLeftQuasigroup.hom (g (f x))
    rw [f.map_hom, g.map_hom]

lemma comp_def (g : HomLeftQuasigroupHom B C) (f : HomLeftQuasigroupHom A B) :
    (g.comp f : A → C) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : HomLeftQuasigroupHom B C) (f : HomLeftQuasigroupHom A B)
    (x : A) : (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : HomLeftQuasigroupHom A B) :
    f.comp (id A) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : HomLeftQuasigroupHom A B) :
    (id B).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition for morphisms of left Hom-quasigroups. -/
theorem comp_assoc (h : HomLeftQuasigroupHom C D) (g : HomLeftQuasigroupHom B C)
    (f : HomLeftQuasigroupHom A B) : h.comp (g.comp f) = (h.comp g).comp f := ext fun _ ↦ rfl

end HomLeftQuasigroupHom

namespace HomLeftQuasigroupEquiv

variable {A B C : Type*} [HomLeftQuasigroup A] [HomLeftQuasigroup B] [HomLeftQuasigroup C]

/-- `EquivLike` instance for `HomLeftQuasigroupEquiv`. -/
instance instEquivLike : EquivLike (HomLeftQuasigroupEquiv A B) A B where
  coe e := e.toMulEquiv
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `MulEquivClass` instance for `HomLeftQuasigroupEquiv`. -/
instance instMulEquivClass : MulEquivClass (HomLeftQuasigroupEquiv A B) A B where
  map_mul e := e.map_mul'

@[ext] lemma ext {e₁ e₂ : HomLeftQuasigroupEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toMulEquiv (e : HomLeftQuasigroupEquiv A B) (x : A) :
    e.toMulEquiv x = e x := rfl

@[simp, grind =] lemma coe_toEquiv (e : HomLeftQuasigroupEquiv A B) (x : A) :
    e.toEquiv x = e x := rfl

/-- Underlying `HomLeftQuasigroupHom` of a left Hom-quasigroup equivalence. -/
@[expose] def toHomLeftQuasigroupHom (e : HomLeftQuasigroupEquiv A B) :
    HomLeftQuasigroupHom A B where
  toMulHom := e.toMulEquiv.toMulHom
  map_hom' := e.map_hom'

lemma toHomLeftQuasigroupHom_def (e : HomLeftQuasigroupEquiv A B) :
    (e.toHomLeftQuasigroupHom : A → B) = e := rfl

@[simp, grind =] lemma toHomLeftQuasigroupHom_apply (e : HomLeftQuasigroupEquiv A B) (x : A) :
    e.toHomLeftQuasigroupHom x = e x := rfl

/-- Every equivalence of left Hom-quasigroups intertwines `HomLeftQuasigroup.hom`. -/
@[simp, grind =] theorem map_hom (e : HomLeftQuasigroupEquiv A B) (x : A) :
    e (HomLeftQuasigroup.hom x) = HomLeftQuasigroup.hom (e x) := e.map_hom' x

/-- Every equivalence of left Hom-quasigroups preserves left division. -/
@[simp, grind =] theorem map_ldiv (e : HomLeftQuasigroupEquiv A B) (x y : A) :
    e (LeftQuasigroup.ldiv x y) = LeftQuasigroup.ldiv (e x) (e y) :=
  e.toHomLeftQuasigroupHom.map_ldiv x y

variable (A) in
/-- Identity equivalence of left Hom-quasigroups. -/
@[expose] def refl : HomLeftQuasigroupEquiv A A where
  toMulEquiv := MulEquiv.refl A
  map_hom' _ := rfl

lemma refl_def : (refl A).toMulEquiv = MulEquiv.refl A := rfl

@[simp, grind =] lemma refl_apply (x : A) : refl A x = x := rfl

/-- Inverse equivalence of left Hom-quasigroups. -/
@[expose] def symm (e : HomLeftQuasigroupEquiv A B) : HomLeftQuasigroupEquiv B A where
  toMulEquiv := e.toMulEquiv.symm
  map_hom' y := e.toEquiv.injective <|
    (e.toMulEquiv.apply_symm_apply (HomLeftQuasigroup.hom y)).trans <|
      (congr_arg HomLeftQuasigroup.hom (e.toMulEquiv.apply_symm_apply y)).symm.trans
        (e.map_hom' _).symm

lemma symm_def (e : HomLeftQuasigroupEquiv A B) : e.symm.toMulEquiv = e.toMulEquiv.symm := rfl

@[simp, grind =] lemma apply_symm_apply (e : HomLeftQuasigroupEquiv A B) (y : B) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp, grind =] lemma symm_apply_apply (e : HomLeftQuasigroupEquiv A B) (x : A) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma symm_symm (e : HomLeftQuasigroupEquiv A B) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of equivalences of left Hom-quasigroups. -/
@[expose] def trans (e₁ : HomLeftQuasigroupEquiv A B) (e₂ : HomLeftQuasigroupEquiv B C) :
    HomLeftQuasigroupEquiv A C where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_hom' x := by
    change e₂ (e₁ (HomLeftQuasigroup.hom x)) = HomLeftQuasigroup.hom (e₂ (e₁ x))
    rw [e₁.map_hom, e₂.map_hom]

lemma trans_def (e₁ : HomLeftQuasigroupEquiv A B) (e₂ : HomLeftQuasigroupEquiv B C) :
    (e₁.trans e₂).toMulEquiv = e₁.toMulEquiv.trans e₂.toMulEquiv := rfl

@[simp, grind =] lemma trans_apply (e₁ : HomLeftQuasigroupEquiv A B)
    (e₂ : HomLeftQuasigroupEquiv B C) (x : A) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

private theorem isDeltaBijective_mp (e : HomLeftQuasigroupEquiv A B)
    (h : IsDeltaBijective A) : IsDeltaBijective B := by
  rw [isDeltaBijective_iff] at h ⊢
  let p : (A × A) ≃ (B × B) := e.toEquiv.prodCongr e.toEquiv
  have hc : magmaDiag B = p ∘ magmaDiag A ∘ p.symm := funext fun ⟨x, y⟩ ↦ Prod.ext
    (by change x * y = e (e.symm x * e.symm y)
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply])
    (by change y * x = e (e.symm y * e.symm x)
        rw [map_mul, e.apply_symm_apply, e.apply_symm_apply])
  rw [hc]; exact p.bijective.comp (h.comp p.symm.bijective)

/-- Invariance of `IsDeltaBijective` across `HomLeftQuasigroupEquiv`. -/
theorem isDeltaBijective_iff (e : HomLeftQuasigroupEquiv A B) :
    IsDeltaBijective A ↔ IsDeltaBijective B := ⟨e.isDeltaBijective_mp, e.symm.isDeltaBijective_mp⟩

end HomLeftQuasigroupEquiv

section Bridge

variable {X : Type*} {r : X × X → X × X} {α : X → X}

/-- Left Hom-quasigroup structure on `(X, α)` associated to a left non-degenerate Hom-quadratic
set `(X, r, α)`, with $x \cdot y = \lambda_x^{-1}(y)$ and endomorphism $\alpha$. -/
@[expose, instance_reducible] noncomputable def toHomLeftQuasigroup
    (hL : IsLeftNondegenerate r) (hQ : IsHomQuadratic r α) : HomLeftQuasigroup X where
  toLeftQuasigroup := hL.toLeftQuasigroup
  hom := α
  hom_mul x y := congr_fun ((hL.ybeLeft_comm_iff_leftPerm_symm_comm hL α).mp
    ((isHomQuadratic_iff_ybeLeft_ybeRight r α).mp hQ).1 x) y

lemma toHomLeftQuasigroup_toLeftQuasigroup (hL : IsLeftNondegenerate r)
    (hQ : IsHomQuadratic r α) :
    (toHomLeftQuasigroup hL hQ).toLeftQuasigroup = hL.toLeftQuasigroup := rfl

@[simp] lemma toHomLeftQuasigroup_mul (hL : IsLeftNondegenerate r)
    (hQ : IsHomQuadratic r α) (x y : X) :
    @HMul.hMul X X X (@instHMul X (toHomLeftQuasigroup hL hQ).toLeftQuasigroup.toMul) x y =
      (hL.leftPerm x).symm y := rfl

@[simp] lemma toHomLeftQuasigroup_ldiv (hL : IsLeftNondegenerate r)
    (hQ : IsHomQuadratic r α) (x y : X) :
    @LeftQuasigroup.ldiv X (toHomLeftQuasigroup hL hQ).toLeftQuasigroup x y = (r (x, y)).1 := rfl

@[simp] lemma toHomLeftQuasigroup_hom (hL : IsLeftNondegenerate r)
    (hQ : IsHomQuadratic r α) (x : X) :
    @HomLeftQuasigroup.hom X (toHomLeftQuasigroup hL hQ) x = α x := rfl

/-- Recovering `(r, α)` from `toHomLeftQuasigroup hL hQ`. -/
theorem toQuad_toHomLeftQuasigroup (hL : IsLeftNondegenerate r)
    (hI : Function.Involutive r) (hQ : IsHomQuadratic r α) :
    @LeftQuasigroup.toQuad X (toHomLeftQuasigroup hL hQ).toLeftQuasigroup = r :=
  hL.toQuad_toLeftQuasigroup hI

end Bridge

namespace HomLeftQuasigroup

/-- For every left Hom-quasigroup `(Q, hom)`, `(LeftQuasigroup.toQuad Q, hom)` is Hom-quadratic. -/
theorem isHomQuadratic_toQuad (Q : Type*) [HomLeftQuasigroup Q] :
    IsHomQuadratic (LeftQuasigroup.toQuad Q) hom :=
  (isHomQuadratic_iff_forall _ _).mpr fun x y ↦ by
    simp only [LeftQuasigroup.toQuad_apply, hom_ldiv, hom_mul]

/-- Recovering a left Hom-quasigroup from `(LeftQuasigroup.toQuad Q, hom)`. -/
@[simp] theorem toHomLeftQuasigroup_toQuad (Q : Type*) [inst : HomLeftQuasigroup Q] :
    toHomLeftQuasigroup (LeftQuasigroup.isLeftNondegenerate_toQuad Q)
      (isHomQuadratic_toQuad Q) = inst :=
  ext (fun x y ↦ LeftQuasigroup.leftPerm_toQuad_symm_apply Q x y) fun _ ↦ rfl

end HomLeftQuasigroup

section HomMorBridge

variable {X X' : Type*} {r : X × X → X × X} {α : X → X} {r' : X' × X' → X' × X'} {α' : X' → X'}

/-- Morphisms of left non-degenerate involutive Hom-quadratic sets coincide with maps preserving
$\lambda_x^{-1}(y)$ and intertwining $\alpha$. -/
theorem isHomQuadraticHom_iff_leftPerm_symm
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (f : X → X') :
    IsHomQuadraticHom r α r' α' f ↔
      (∀ x y : X, f ((hL.leftPerm x).symm y) = (hL'.leftPerm (f x)).symm (f y)) ∧
        f ∘ α = α' ∘ f := by
  rw [isHomQuadraticHom_iff, hL.isSolHom_iff_leftPerm_symm hI hL' hI' f]
  exact and_congr ⟨fun h x y ↦ congr_fun (h x) y, fun h x ↦ funext fun y ↦ h x y⟩ Iff.rfl

/-- Direct characterization of morphisms of left non-degenerate involutive Hom-quadratic sets as
morphisms of the associated left Hom-quasigroups. -/
theorem isHomQuadraticHom_iff_homLeftQuasigroupHom
    {X X' : Type*} [HomLeftQuasigroup X] [HomLeftQuasigroup X']
    {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r')
    (hmul : ∀ x y : X, x * y = (hL.leftPerm x).symm y)
    (hmul' : ∀ x' y' : X', x' * y' = (hL'.leftPerm x').symm y')
    (f : X → X') :
    IsHomQuadraticHom r HomLeftQuasigroup.hom r' HomLeftQuasigroup.hom f ↔
      (∀ x y : X, f (x * y) = f x * f y) ∧
        f ∘ HomLeftQuasigroup.hom = HomLeftQuasigroup.hom ∘ f := by
  simp only [isHomQuadraticHom_iff_leftPerm_symm hL hI hL' hI' f, ← hmul, ← hmul']

/-- Canonical bijection between `{ f : X → X' // IsHomQuadraticHom r α r' α' f }` and
`HomLeftQuasigroupHom` between the associated left Hom-quasigroups. -/
@[expose] noncomputable def homQuadraticHomEquivHomLeftQuasigroupHom
    (hL : IsLeftNondegenerate r) (hI : Function.Involutive r) (hQ : IsHomQuadratic r α)
    (hL' : IsLeftNondegenerate r') (hI' : Function.Involutive r') (hQ' : IsHomQuadratic r' α') :
    { f : X → X' // IsHomQuadraticHom r α r' α' f } ≃
      @HomLeftQuasigroupHom X X' (toHomLeftQuasigroup hL hQ) (toHomLeftQuasigroup hL' hQ') where
  toFun f :=
    let m₁ := (toHomLeftQuasigroup hL hQ).toLeftQuasigroup.toMul
    let m₂ := (toHomLeftQuasigroup hL' hQ').toLeftQuasigroup.toMul
    @HomLeftQuasigroupHom.mk X X' (toHomLeftQuasigroup hL hQ) (toHomLeftQuasigroup hL' hQ')
      (@MulHom.mk X X' m₁ m₂ f.1
        ((isHomQuadraticHom_iff_leftPerm_symm hL hI hL' hI' f.1).mp f.2).1)
      fun x ↦ congr_fun ((isHomQuadraticHom_iff r α r' α' f.1).mp f.2).2 x
  invFun f :=
    let m₁ := (toHomLeftQuasigroup hL hQ).toLeftQuasigroup.toMul
    let m₂ := (toHomLeftQuasigroup hL' hQ').toLeftQuasigroup.toMul
    let g := @HomLeftQuasigroupHom.toMulHom X X'
      (toHomLeftQuasigroup hL hQ) (toHomLeftQuasigroup hL' hQ') f
    ⟨@MulHom.toFun X X' m₁ m₂ g,
      (isHomQuadraticHom_iff_leftPerm_symm hL hI hL' hI' (@MulHom.toFun X X' m₁ m₂ g)).mpr
        ⟨@MulHom.map_mul' X X' m₁ m₂ g, funext (@HomLeftQuasigroupHom.map_hom' X X'
          (toHomLeftQuasigroup hL hQ) (toHomLeftQuasigroup hL' hQ') f)⟩⟩
  left_inv _ := rfl
  right_inv f := by cases f with | mk hm _ => cases hm; rfl

end HomMorBridge

/-- Morphisms of left Hom-quasigroups coincide with Hom-quadratic morphisms between their
associated Hom-quadratic sets. -/
theorem HomLeftQuasigroup.isHomQuadraticHom_toQuad_iff
    {Q Q' : Type*} [HomLeftQuasigroup Q] [HomLeftQuasigroup Q'] (f : Q → Q') :
    IsHomQuadraticHom (LeftQuasigroup.toQuad Q) HomLeftQuasigroup.hom
        (LeftQuasigroup.toQuad Q') HomLeftQuasigroup.hom f ↔
      (∀ x y : Q, f (x * y) = f x * f y) ∧
        f ∘ HomLeftQuasigroup.hom = HomLeftQuasigroup.hom ∘ f :=
  isHomQuadraticHom_iff_homLeftQuasigroupHom
    (LeftQuasigroup.isLeftNondegenerate_toQuad Q) (LeftQuasigroup.involutive_toQuad Q)
    (LeftQuasigroup.isLeftNondegenerate_toQuad Q') (LeftQuasigroup.involutive_toQuad Q')
    (fun x y ↦ (LeftQuasigroup.leftPerm_toQuad_symm_apply Q x y).symm)
    (fun x' y' ↦ (LeftQuasigroup.leftPerm_toQuad_symm_apply Q' x' y').symm) f

/-! ### Section 2: Categories `LNDIHomQuadCat` ($\mathsf{HQS}$) and `HomLeftQuasigroupCat` -/

section CategoriesHQSHQG

open CategoryTheory

universe u

/-- Bundled object for a left Hom-quasigroup ($\mathsf{HQG}$). -/
structure HomLeftQuasigroupCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Left Hom-quasigroup structure. -/ [str : HomLeftQuasigroup carrier]

scoped[Papers.arxiv_2212_00274] attribute [instance] HomLeftQuasigroupCat.str

namespace HomLeftQuasigroupCat

/-- Morphisms in `HomLeftQuasigroupCat` are `HomLeftQuasigroupHom`. -/
@[ext] structure Hom (A B : HomLeftQuasigroupCat.{u}) : Type u where
  /-- Underlying `HomLeftQuasigroupHom`. -/
  hom : @HomLeftQuasigroupHom A.carrier B.carrier A.str B.str

lemma Hom.ext_apply {A B : HomLeftQuasigroupCat.{u}} {f g : Hom A B}
    (h : ∀ x : A.carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f; cases g; congr; exact HomLeftQuasigroupHom.ext h

/-- Category structure on `HomLeftQuasigroupCat`. -/
instance instCategory : Category.{u} HomLeftQuasigroupCat.{u} where
  Hom := Hom
  id A := ⟨@HomLeftQuasigroupHom.id A.carrier A.str⟩
  comp {A B C} f g := ⟨@HomLeftQuasigroupHom.comp A.carrier B.carrier C.carrier
    A.str B.str C.str g.hom f.hom⟩
  id_comp _ := Hom.ext_apply fun _ ↦ rfl
  comp_id _ := Hom.ext_apply fun _ ↦ rfl
  assoc _ _ _ := Hom.ext_apply fun _ ↦ rfl

lemma comp_toFun {A B C : HomLeftQuasigroupCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom.toFun = g.hom.toFun ∘ f.hom.toFun := rfl

private lemma eqToHom_toFun {A B : HomLeftQuasigroupCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).hom.toFun x = cast (congr_arg carrier h) x := by subst h; rfl

end HomLeftQuasigroupCat

/-- Full subcategory inclusion $\mathsf{QG} \hookrightarrow \mathsf{HQG}$. -/
@[expose] def leftQuasigroupToHomLeftQuasigroup :
    LeftQuasigroupCat.{u} ⥤ HomLeftQuasigroupCat.{u} where
  obj Q := @HomLeftQuasigroupCat.mk Q.carrier (HomLeftQuasigroup.ofId Q.carrier)
  map {Q₁ Q₂} f := ⟨@HomLeftQuasigroupHom.mk Q₁.carrier Q₂.carrier
    (HomLeftQuasigroup.ofId Q₁.carrier) (HomLeftQuasigroup.ofId Q₂.carrier) f.hom fun _ ↦ rfl⟩
  map_id _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- `leftQuasigroupToHomLeftQuasigroup` is full. -/
instance instFullLeftQuasigroupToHomLeftQuasigroup :
    leftQuasigroupToHomLeftQuasigroup.{u}.Full where
  map_surjective f := ⟨⟨f.hom.toMulHom⟩, HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl⟩

/-- `leftQuasigroupToHomLeftQuasigroup` is faithful. -/
instance instFaithfulLeftQuasigroupToHomLeftQuasigroup :
    leftQuasigroupToHomLeftQuasigroup.{u}.Faithful where
  map_injective h := LeftQuasigroupCat.Hom.ext_apply fun x ↦
    DFunLike.congr_fun (congr_arg HomLeftQuasigroupCat.Hom.hom h) x

/-- Bundled object for a left non-degenerate involutive Hom-quadratic set ($\mathsf{HQS}$). -/
structure LNDIHomQuadCat : Type (u + 1) where
  /-- Carrier type. -/ carrier : Type u
  /-- Quadratic map. -/ sol : carrier × carrier → carrier × carrier
  /-- Endomorphism. -/ hom : carrier → carrier
  /-- Left non-degeneracy. -/ isLeftNondegenerate : IsLeftNondegenerate sol
  /-- Involutivity. -/ involutive : Function.Involutive sol
  /-- Hom-quadratic law. -/ isHomQuadratic : IsHomQuadratic sol hom

namespace LNDIHomQuadCat

/-- Morphisms in `LNDIHomQuadCat` are `IsHomQuadraticHom`. -/
@[ext] structure Hom (A B : LNDIHomQuadCat.{u}) : Type u where
  /-- Underlying function. -/ toFun : A.carrier → B.carrier
  /-- Compatibility. -/ isHomQuadraticHom' : IsHomQuadraticHom A.sol A.hom B.sol B.hom toFun

/-- Category structure on `LNDIHomQuadCat`. -/
instance instCategory : Category.{u} LNDIHomQuadCat.{u} where
  Hom := Hom
  id A := ⟨id, isHomQuadraticHom_id A.sol A.hom⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isHomQuadraticHom'.comp f.isHomQuadraticHom'⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma comp_toFun {A B C : LNDIHomQuadCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

private lemma eqToHom_toFun {A B : LNDIHomQuadCat.{u}} (h : A = B) (x : A.carrier) :
    (eqToHom h).toFun x = cast (congr_arg carrier h) x := by subst h; rfl

private lemma mk_eq_mk {X : Type u} {r₁ r₂ : X × X → X × X} {α₁ α₂ : X → X}
    {hL₁ : IsLeftNondegenerate r₁} {hI₁ : Function.Involutive r₁} {hQ₁ : IsHomQuadratic r₁ α₁}
    {hL₂ : IsLeftNondegenerate r₂} {hI₂ : Function.Involutive r₂} {hQ₂ : IsHomQuadratic r₂ α₂}
    (hr : r₁ = r₂) (hα : α₁ = α₂) :
    mk X r₁ α₁ hL₁ hI₁ hQ₁ = mk X r₂ α₂ hL₂ hI₂ hQ₂ := by subst hr; subst hα; rfl

end LNDIHomQuadCat

/-- Full subcategory inclusion $\mathsf{QS} \hookrightarrow \mathsf{HQS}$. -/
@[expose] def lndiQuadToLNDIHomQuad : LNDIQuadCat.{u} ⥤ LNDIHomQuadCat.{u} where
  obj A := ⟨A.carrier, A.sol, id, A.isLeftNondegenerate, A.involutive, isHomQuadratic_id A.sol⟩
  map f := ⟨f.toFun, (isHomQuadraticHom_id_id_iff _ _ _).mpr f.isSolHom'⟩
  map_id _ := LNDIHomQuadCat.Hom.ext rfl
  map_comp _ _ := LNDIHomQuadCat.Hom.ext rfl

/-- `lndiQuadToLNDIHomQuad` is full. -/
instance instFullLNDIQuadToLNDIHomQuad : lndiQuadToLNDIHomQuad.{u}.Full where
  map_surjective f :=
    ⟨⟨f.toFun, (isHomQuadraticHom_id_id_iff _ _ _).mp f.isHomQuadraticHom'⟩,
      LNDIHomQuadCat.Hom.ext rfl⟩

/-- `lndiQuadToLNDIHomQuad` is faithful. -/
instance instFaithfulLNDIQuadToLNDIHomQuad : lndiQuadToLNDIHomQuad.{u}.Faithful where
  map_injective h := LNDIQuadCat.Hom.ext (congr_arg LNDIHomQuadCat.Hom.toFun h)

/-- Functor $G : \mathsf{HQS} \to \mathsf{HQG}$ with $x \cdot y = \lambda_x^{-1}(y)$. -/
@[expose] noncomputable def lndiHomQuadToHomLeftQuasigroup :
    LNDIHomQuadCat.{u} ⥤ HomLeftQuasigroupCat.{u} where
  obj A := @HomLeftQuasigroupCat.mk A.carrier
    (toHomLeftQuasigroup A.isLeftNondegenerate A.isHomQuadratic)
  map {A B} f := ⟨(homQuadraticHomEquivHomLeftQuasigroupHom
    A.isLeftNondegenerate A.involutive A.isHomQuadratic
    B.isLeftNondegenerate B.involutive B.isHomQuadratic)
    ⟨f.toFun, f.isHomQuadraticHom'⟩⟩
  map_id _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl
  map_comp _ _ := HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- Functor $S : \mathsf{HQG} \to \mathsf{HQS}$ sending $(Q, \cdot, \alpha)$ to
$(Q, \mathrm{toQuad}(Q), \alpha)$. -/
@[expose] def homLeftQuasigroupToLNDIHomQuad :
    HomLeftQuasigroupCat.{u} ⥤ LNDIHomQuadCat.{u} where
  obj Q := ⟨Q.carrier, LeftQuasigroup.toQuad Q.carrier, HomLeftQuasigroup.hom,
    LeftQuasigroup.isLeftNondegenerate_toQuad Q.carrier, LeftQuasigroup.involutive_toQuad Q.carrier,
    HomLeftQuasigroup.isHomQuadratic_toQuad Q.carrier⟩
  map f := ⟨f.hom.toFun, (HomLeftQuasigroup.isHomQuadraticHom_toQuad_iff f.hom.toFun).mpr
    ⟨f.hom.map_mul', funext f.hom.map_hom'⟩⟩
  map_id _ := LNDIHomQuadCat.Hom.ext rfl
  map_comp _ _ := LNDIHomQuadCat.Hom.ext rfl

/-- Strict composition identity $S \circ G = \mathrm{Id}_{\mathsf{HQS}}$. -/
theorem lndiHomQuadToHomLeftQuasigroup_comp_homLeftQuasigroupToLNDIHomQuad :
    lndiHomQuadToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupToLNDIHomQuad.{u} =
      𝟭 LNDIHomQuadCat.{u} :=
  CategoryTheory.Functor.ext
    (fun ⟨_, _, _, hL, hI, hQ⟩ ↦
      LNDIHomQuadCat.mk_eq_mk (toQuad_toHomLeftQuasigroup hL hI hQ) rfl)
    fun _ _ _ ↦ LNDIHomQuadCat.Hom.ext <| funext fun _ ↦ by
      simp only [LNDIHomQuadCat.comp_toFun, Function.comp_apply, LNDIHomQuadCat.eqToHom_toFun,
        Functor.id_map]
      rfl

/-- Strict composition identity $G \circ S = \mathrm{Id}_{\mathsf{HQG}}$. -/
theorem homLeftQuasigroupToLNDIHomQuad_comp_lndiHomQuadToHomLeftQuasigroup :
    homLeftQuasigroupToLNDIHomQuad.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u} =
      𝟭 HomLeftQuasigroupCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by cases C with | @mk X inst =>
      exact congr_arg (@HomLeftQuasigroupCat.mk X)
        (@HomLeftQuasigroup.toHomLeftQuasigroup_toQuad X inst))
    fun _ _ _ ↦ HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ by
      simp only [HomLeftQuasigroupCat.comp_toFun, Function.comp_apply,
        HomLeftQuasigroupCat.eqToHom_toFun, Functor.id_map]
      rfl

/-- Categorical equivalence (isomorphism) $\mathsf{HQS} \simeq \mathsf{HQG}$. -/
@[expose] noncomputable def lndiHomQuadEquivHomLeftQuasigroup :
    LNDIHomQuadCat.{u} ≌ HomLeftQuasigroupCat.{u} :=
  CategoryTheory.Equivalence.mk lndiHomQuadToHomLeftQuasigroup homLeftQuasigroupToLNDIHomQuad
    (eqToIso lndiHomQuadToHomLeftQuasigroup_comp_homLeftQuasigroupToLNDIHomQuad.symm)
    (eqToIso homLeftQuasigroupToLNDIHomQuad_comp_lndiHomQuadToHomLeftQuasigroup)

/-- Compatibility of $G$ with $\mathsf{QS} \hookrightarrow \mathsf{HQS}$ and
$\mathsf{QG} \hookrightarrow \mathsf{HQG}$. -/
theorem lndiQuadToLeftQuasigroup_comp_leftQuasigroupToHomLeftQuasigroup :
    lndiQuadToLeftQuasigroup.{u} ⋙ leftQuasigroupToHomLeftQuasigroup.{u} =
      lndiQuadToLNDIHomQuad.{u} ⋙ lndiHomQuadToHomLeftQuasigroup.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ HomLeftQuasigroupCat.Hom.ext_apply fun _ ↦ rfl

/-- Compatibility of $S$ with $\mathsf{QG} \hookrightarrow \mathsf{HQG}$ and
$\mathsf{QS} \hookrightarrow \mathsf{HQS}$. -/
theorem leftQuasigroupToLNDIQuad_comp_lndiQuadToLNDIHomQuad :
    leftQuasigroupToLNDIQuad.{u} ⋙ lndiQuadToLNDIHomQuad.{u} =
      leftQuasigroupToHomLeftQuasigroup.{u} ⋙ homLeftQuasigroupToLNDIHomQuad.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ LNDIHomQuadCat.Hom.ext rfl

end CategoriesHQSHQG

end Papers.arxiv_2212_00274
