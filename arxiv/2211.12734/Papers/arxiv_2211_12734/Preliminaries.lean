module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Lyu, X. Xie, H. Kou, "A note on the
   category of c-spaces", arXiv:2211.12734, https://arxiv.org/abs/2211.12734, DOI:
   https://doi.org/10.46298/entics.10362. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12734.Defs

/-!
# Section 2: Preliminaries on Directed Spaces, $c$-Spaces, Exponential Objects, and $d$-Spaces

This module formalizes Section 2 ("Preliminaries") of Z. Lyu, X. Xie, and H. Kou,
*A Note on the Category of c-spaces* (`arXiv:2211.12734v2`), building on
`Papers.«arxiv-2211.12734».Defs` (`ExponentialObject` from Definition 2.3):

- **Specialization order, dcpos, Scott spaces, $c$-spaces, locally finitary compact spaces,
  directed convergence, and directed-open sets**: connected to canonical carriers
  `Specialization` (`specialization_le_iff_mem_closure`), `Order.IsDirectedComplete`,
  `Topology.IsScott`, `TopologicalSpace.IsCSpace`, `TopologicalSpace.IsLocallyFinitaryCompact`,
  `TopologicalSpace.DirectedConverges`, and `TopologicalSpace.IsDirectedOpen`
  (`isUpperSet_specialization_of_isDirectedOpen`).
- **Definition 2.1** (`isDirectedSpace_iff_forall_isDirectedOpen`): directed spaces
  (`TopologicalSpace.IsDirectedSpace`).
- **Example 2.2** (`example2_2_1_isDirectedSpace_of_isScott`,
  `example2_2_2_isDirectedSpace_of_isCSpace`,
  `example2_2_2_isCSpace_of_alexandrovDiscrete`,
  `example2_2_2_isDirectedSpace_of_alexandrovDiscrete`,
  `example2_2_3_isDirectedSpace_of_isLocallyFinitaryCompact`,
  `example2_2_3_isLocallyFinitaryCompact_of_isCSpace`):
  (1) every poset with the Scott topology is a directed space;
  (2) all $c$-spaces (and in particular all Alexandrov $T_0$ spaces) are directed spaces;
  (3) all locally finitary compact spaces are directed spaces, and every $c$-space is locally
      finitary compact.
- **Proposition 2.4** (`prop2_4_exponentialHomeomorphOfTopSubcat`,
  `prop2_4_exponentialObject_homeomorph`): Goubault-Larrecq's characterization of the underlying set
  $[X \to Y]$ (`C(X, Y)`), unique topology, and unique homeomorphism of exponential objects in full
  subcategories of $\mathbf{Top}$ with finite products containing $1 = \{\star\}$.
- **Theorem 2.5** (`thm2_5_directedTopCat_cartesianClosed`,
  `thm2_5_directedTopCat_has_exponentials`): Kou and Yu's theorem that the category $\mathbf{DTop}$
  (`TopologicalSpace.DirectedTopCat`) of directed spaces and continuous maps is cartesian closed.
- **Definition 2.6** (`isDSpace_iff_paper`): $d$-spaces (`IsDSpace`).
- **Lemma 2.7** (`isDirectedOpen_of_isOpen_scott_of_isDSpace`, `lem2_7_isScott_iff_isDSpace`):
  a directed space is a Scott space if and only if it is a $d$-space.
- **Theorem 2.8** (`thm2_8_isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous`):
  Lawson's theorem characterizing locally finitary compact $T_0$ spaces by automatic joint
  continuity of separately continuous maps.
- **Corollary 2.9** (`cor2_9_continuous_iff_separatelyContinuous_of_isCSpace`):
  for any $c$-space $X$ and topological spaces $Y, Z$ (generalizing the paper's $T_0$ hypotheses on
  $Y, Z$), a map $f : X \times Y \to Z$ is jointly continuous if and only if it is separately
  continuous.
-/

public section

namespace Papers.arxiv_2211_12734

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Order Set Topology TopologicalSpace

universe u

/-! ### Directed Convergence, Directed-Open Sets, and Definition 2.1 -/

/-- In a topological space `X`, `x ≤ y` in the specialization order (`Specialization X`) holds if
and only if `x ∈ closure {y}` (equivalently `y ⤳ x`). -/
theorem specialization_le_iff_mem_closure {X : Type*} [TopologicalSpace X] (x y : X) :
    Specialization.toEquiv x ≤ Specialization.toEquiv y ↔ x ∈ closure ({y} : Set X) :=
  Specialization.ofEquiv_specializes_ofEquiv.symm.trans specializes_iff_mem_closure

/-- Every directed-open subset of a topological space `X` is an upper set in the specialization
order (Section 2, p. 2: "It is easy to see that every directed open set is an upper set"). -/
theorem isUpperSet_specialization_of_isDirectedOpen {X : Type*} [TopologicalSpace X]
    {V : Set X} (hV : IsDirectedOpen V) :
    IsUpperSet (Specialization.ofEquiv ⁻¹' V : Set (Specialization X)) :=
  fun _ _ hab haV ↦
    hV.stableUnderGeneralization (Specialization.ofEquiv_specializes_ofEquiv.mpr hab) haV

/-- **Definition 2.1 (`[KouY15]`)**:
A $T_0$ topological space `X` is a *directed space* (`TopologicalSpace.IsDirectedSpace X`) if and
only if every directed-open subset of `X` is open. -/
theorem isDirectedSpace_iff_forall_isDirectedOpen (X : Type*) [TopologicalSpace X] [T0Space X] :
    IsDirectedSpace X ↔ ∀ ⦃V : Set X⦄, IsDirectedOpen V → IsOpen V :=
  ⟨fun h ↦ h.isOpen_of_isDirectedOpen, fun h ↦ @IsDirectedSpace.mk X _ ‹_› h⟩

/-! ### Example 2.2: Hierarchy of Spaces in Domain Theory -/

/-- **Example 2.2(1)**: Every poset equipped with the Scott topology is a directed space. -/
theorem example2_2_1_isDirectedSpace_of_isScott (P : Type*) [PartialOrder P]
    [TopologicalSpace P] [Topology.IsScott P univ] : IsDirectedSpace P :=
  IsDirectedSpace.of_isScott P

/-- **Example 2.2(2a)**: Every $T_0$ $c$-space is a directed space. -/
theorem example2_2_2_isDirectedSpace_of_isCSpace (X : Type*) [TopologicalSpace X] [T0Space X]
    [IsCSpace X] : IsDirectedSpace X :=
  IsDirectedSpace.of_isCSpace X

/-- **Example 2.2(2b)**: Every Alexandrov-discrete space is a $c$-space. -/
theorem example2_2_2_isCSpace_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] : IsCSpace X :=
  IsCSpace.of_alexandrovDiscrete X

/-- **Example 2.2(2c)**: Every Alexandrov-discrete $T_0$ space is a directed space. -/
theorem example2_2_2_isDirectedSpace_of_alexandrovDiscrete (X : Type*) [TopologicalSpace X]
    [T0Space X] [AlexandrovDiscrete X] : IsDirectedSpace X := by
  have : IsCSpace X := IsCSpace.of_alexandrovDiscrete X
  exact IsDirectedSpace.of_isCSpace X

/-- **Example 2.2(3a)**: Every locally finitary compact space is a directed space. -/
theorem example2_2_3_isDirectedSpace_of_isLocallyFinitaryCompact (X : Type*) [TopologicalSpace X]
    [IsLocallyFinitaryCompact X] : IsDirectedSpace X :=
  IsDirectedSpace.of_isLocallyFinitaryCompact X

/-- **Example 2.2(3b)**: Every $T_0$ $c$-space is locally finitary compact. -/
theorem example2_2_3_isLocallyFinitaryCompact_of_isCSpace (X : Type*) [TopologicalSpace X]
    [T0Space X] [IsCSpace X] : IsLocallyFinitaryCompact X :=
  IsLocallyFinitaryCompact.of_isCSpace X

/-! ### Proposition 2.4: Goubault-Larrecq's Characterization of Exponential Objects -/

/-- **Proposition 2.4 (`[Goubault13]`)**:
Let $\mathcal{C}$ be any full subcategory of $\mathbf{Top}$ (`P.FullSubcategory`) with finite
products, and assume $1 = \{\star\}$ (`TopCat.of PUnit`) is an object of $\mathcal{C}$. If $X, Y$
have an exponential object $Y^X$ in $\mathcal{C}$, then there is a unique topology $\tau$ on
$[X \to Y] = C(X, Y)$ and a unique homeomorphism $\theta : Y^X \cong [X \to Y]_\tau$ such that
$\mathrm{App}(h, x) = \theta(h)(x)$ for all $h \in Y^X, x \in X$, and
$\bar{f}(z) = \theta^{-1}(f(z, -))$ for all $f : X \times Z \to Y$ and $z \in Z$. -/
theorem prop2_4_exponentialHomeomorphOfTopSubcat {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    [CartesianMonoidalCategory P.FullSubcategory]
    (X Y : P.FullSubcategory) [Closed X] :
    ∃! (τ : TopologicalSpace C(X.obj, Y.obj)),
      ∃! (θ : (((ihom X).obj Y).obj : Type u) ≃ₜ @TopCat.of C(X.obj, Y.obj) τ),
        (∀ (h : ((ihom X).obj Y).obj) (x : X.obj),
          θ h x = (ihom.ev X).app Y ((prodPointEquiv h1 X ((ihom X).obj Y)).symm (x, h))) ∧
        (∀ {Z : P.FullSubcategory} (f : X ⊗ Z ⟶ Y) (z : Z.obj) (x : X.obj),
          θ ((MonoidalClosed.curry f).hom z) x =
            f.hom ((prodPointEquiv h1 X Z).symm (x, z))) := by
  obtain ⟨τ₀, ⟨θ₀, hθ₀_app, hθ₀_curry⟩, hτ_uniq⟩ := exponentialHomeomorphOfTopSubcat h1 X Y
  refine ⟨τ₀, ⟨θ₀, ⟨hθ₀_app, hθ₀_curry⟩, fun θ' ⟨hθ'_app, _⟩ ↦ ?_⟩, ?_⟩
  · exact Homeomorph.toEquiv_injective (Equiv.ext fun h ↦ ContinuousMap.ext fun x ↦
      (hθ'_app h x).trans (hθ₀_app h x).symm)
  · rintro τ ⟨θ, hθ_spec, _⟩
    exact hτ_uniq τ ⟨θ, hθ_spec⟩

/-- **Proposition 2.4 (explicit `ExponentialObject` form)**:
For any single `E : ExponentialObject X Y` in a full subcategory `P.FullSubcategory` of
`TopCat.{u}` with finite products containing `TopCat.of PUnit.{u + 1}`, there exists a unique
topology `τ` on `C(X.obj, Y.obj)` and a unique homeomorphism
`θ : E.expObj.obj ≃ₜ (C(X.obj, Y.obj), τ)` satisfying `θ h x = E.app (h, x)` and
`θ (E.curry f z) x = f (z, x)`. -/
theorem prop2_4_exponentialObject_homeomorph {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    [CartesianMonoidalCategory P.FullSubcategory]
    {X Y : P.FullSubcategory} (E : ExponentialObject X Y) :
    ∃! (τ : TopologicalSpace C(X.obj, Y.obj)),
      ∃! (θ : (E.expObj.obj : Type u) ≃ₜ @TopCat.of C(X.obj, Y.obj) τ),
        (∀ (h : E.expObj.obj) (x : X.obj),
          θ h x = E.app.hom ((prodPointEquiv h1 E.expObj X).symm (h, x))) ∧
        (∀ {Z : P.FullSubcategory} (f : Z ⊗ X ⟶ Y) (z : Z.obj) (x : X.obj),
          θ ((E.curry f).hom z) x =
            f.hom ((prodPointEquiv h1 Z X).symm (z, x))) := by
  let pt : P.FullSubcategory := ⟨TopCat.of PUnit.{u + 1}, h1⟩
  have hprod_right : ∀ (h : E.expObj.obj) (x : X.obj),
      (prodPointEquiv h1 E.expObj X).symm (h, x) =
        (CartesianMonoidalCategory.lift
          (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ E.expObj)
          (𝟙 X)).hom x := by
    intro h x
    let kx : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))
    let kh : pt ⟶ E.expObj :=
      ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} h))
    let m : X ⟶ E.expObj ⊗ X := CartesianMonoidalCategory.lift
      (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ E.expObj) (𝟙 X)
    have hcomp : kx ≫ m = CartesianMonoidalCategory.lift kh kx := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst]
        apply ObjectProperty.hom_ext; ext _; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.lift_snd]
        apply ObjectProperty.hom_ext; ext _; rfl
    exact (congrArg (fun q : pt ⟶ E.expObj ⊗ X ↦ q.hom PUnit.unit) hcomp).symm
  have hprod_curry : ∀ {Z : P.FullSubcategory} (f : Z ⊗ X ⟶ Y) (z : Z.obj) (x : X.obj),
      (prodPointEquiv h1 E.expObj X).symm ((E.curry f).hom z, x) =
        (E.curry f ▷ X).hom ((prodPointEquiv h1 Z X).symm (z, x)) := by
    intro Z f z x
    let kx : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x))
    let kz : pt ⟶ Z := ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} z))
    let kz' : pt ⟶ E.expObj := ObjectProperty.homMk
      (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} ((E.curry f).hom z)))
    have hkz : kz ≫ E.curry f = kz' := by
      apply ObjectProperty.hom_ext; ext _; rfl
    have hcomp : CartesianMonoidalCategory.lift kz kx ≫ (E.curry f ▷ X) =
        CartesianMonoidalCategory.lift kz' kx := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          ← Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_fst, hkz]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    exact (congrArg (fun q : pt ⟶ E.expObj ⊗ X ↦ q.hom PUnit.unit) hcomp).symm
  let θ_fun (h : E.expObj.obj) : C(X.obj, Y.obj) :=
    ContinuousMap.mk (fun x ↦ E.app.hom ((prodPointEquiv h1 E.expObj X).symm (h, x))) (by
      have h_eq : (fun x : X.obj ↦ E.app.hom ((prodPointEquiv h1 E.expObj X).symm (h, x))) =
          (CartesianMonoidalCategory.lift
            (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const X.obj h)) : X ⟶ E.expObj)
            (𝟙 X) ≫ E.app).hom := by
        ext x
        exact congrArg E.app.hom (hprod_right h x)
      rw [h_eq]
      exact ContinuousMap.continuous _)
  let θ_inv : C(X.obj, Y.obj) → (E.expObj.obj : Type u) := fun g ↦
    let f : pt ⊗ X ⟶ Y := (CartesianMonoidalCategory.snd pt X) ≫
      ObjectProperty.homMk (TopCat.ofHom g)
    (E.curry f).hom PUnit.unit
  have hθ_curry : ∀ {Z : P.FullSubcategory} (f : Z ⊗ X ⟶ Y) (z : Z.obj) (x : X.obj),
      θ_fun ((E.curry f).hom z) x =
        f.hom ((prodPointEquiv h1 Z X).symm (z, x)) := by
    intro Z f z x
    change E.app.hom ((prodPointEquiv h1 E.expObj X).symm ((E.curry f).hom z, x)) =
      f.hom ((prodPointEquiv h1 Z X).symm (z, x))
    rw [hprod_curry f z x]
    exact congrArg (fun m : Z ⊗ X ⟶ Y ↦ m.hom ((prodPointEquiv h1 Z X).symm (z, x)))
      (E.curry_comp_app f)
  have h_left_inv : Function.LeftInverse θ_inv θ_fun := by
    intro h
    let f : pt ⊗ X ⟶ Y := (CartesianMonoidalCategory.snd pt X) ≫
      ObjectProperty.homMk (TopCat.ofHom (θ_fun h))
    let kh : pt ⟶ E.expObj :=
      ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} h))
    have hf_eq : (kh ▷ X) ≫ E.app = f := by
      have h_id_snd : ∀ p : (pt ⊗ X).obj,
          (kh ▷ X).hom p =
            (prodPointEquiv h1 E.expObj X).symm
              (h, (CartesianMonoidalCategory.snd pt X).hom p) := by
        intro p
        let pu : pt ⟶ pt := ObjectProperty.homMk
          (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} PUnit.unit))
        let px : pt ⟶ X := ObjectProperty.homMk (TopCat.ofHom
          (ContinuousMap.const PUnit.{u + 1} ((CartesianMonoidalCategory.snd pt X).hom p)))
        let fp : pt ⟶ pt ⊗ X := ObjectProperty.homMk
          (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} p))
        have hfp : fp = CartesianMonoidalCategory.lift pu px := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [CartesianMonoidalCategory.lift_fst]
            apply ObjectProperty.hom_ext; ext _
          · rw [CartesianMonoidalCategory.lift_snd]
            apply ObjectProperty.hom_ext; ext _; rfl
        have hcomp : CartesianMonoidalCategory.lift pu px ≫ (kh ▷ X) =
            CartesianMonoidalCategory.lift kh px := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
              ← Category.assoc, CartesianMonoidalCategory.lift_fst,
              CartesianMonoidalCategory.lift_fst]
            apply ObjectProperty.hom_ext; ext _; rfl
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
              CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
        have hp_lhs : (kh ▷ X).hom p = (fp ≫ (kh ▷ X)).hom PUnit.unit := rfl
        rw [hp_lhs, hfp, hcomp]
        rfl
      apply ObjectProperty.hom_ext
      ext p
      change E.app.hom ((kh ▷ X).hom p) =
        E.app.hom ((prodPointEquiv h1 E.expObj X).symm
          (h, (CartesianMonoidalCategory.snd pt X).hom p))
      rw [h_id_snd p]
    have hcurry_eq : E.curry f = kh := (E.curry_unique f kh hf_eq).symm
    exact congrArg (fun q : pt ⟶ E.expObj ↦ q.hom PUnit.unit) hcurry_eq
  have h_right_inv : Function.RightInverse θ_inv θ_fun := by
    intro g
    ext x
    let f : pt ⊗ X ⟶ Y := (CartesianMonoidalCategory.snd pt X) ≫
      ObjectProperty.homMk (TopCat.ofHom g)
    rw [hθ_curry f PUnit.unit x]
    have hsnd : (CartesianMonoidalCategory.snd pt X).hom
        ((prodPointEquiv h1 pt X).symm (PUnit.unit, x)) = x :=
      congrArg Prod.snd ((prodPointEquiv h1 pt X).apply_symm_apply (PUnit.unit, x))
    change g ((CartesianMonoidalCategory.snd pt X).hom
      ((prodPointEquiv h1 pt X).symm (PUnit.unit, x))) = g x
    rw [hsnd]
  let θ_eqv : E.expObj.obj ≃ C(X.obj, Y.obj) := ⟨θ_fun, θ_inv, h_left_inv, h_right_inv⟩
  let τ₀ : TopologicalSpace C(X.obj, Y.obj) := TopologicalSpace.coinduced θ_eqv E.expObj.obj.str
  let θ₀ : E.expObj.obj ≃ₜ @TopCat.of C(X.obj, Y.obj) τ₀ :=
    { toEquiv := θ_eqv
      continuous_toFun := @continuous_coinduced_rng _ _ θ_eqv E.expObj.obj.str
      continuous_invFun := @continuous_def _ _ τ₀ E.expObj.obj.str θ_eqv.symm |>.mpr fun U _ ↦ by
        change @IsOpen _ E.expObj.obj.str (θ_eqv ⁻¹' (θ_eqv.symm ⁻¹' U))
        have hpre : θ_eqv ⁻¹' (θ_eqv.symm ⁻¹' U) = U := by ext y; simp
        rwa [hpre] }
  refine ⟨τ₀, ⟨θ₀, ⟨fun _ _ ↦ rfl, hθ_curry⟩, fun θ' ⟨hθ'_app, _⟩ ↦ ?_⟩, ?_⟩
  · exact Homeomorph.toEquiv_injective (Equiv.ext fun h ↦ ContinuousMap.ext fun x ↦
      hθ'_app h x)
  · rintro τ ⟨θ, ⟨hθ_app, _⟩, _⟩
    have hθ_eq : (θ : E.expObj.obj → C(X.obj, Y.obj)) = θ_eqv := by
      ext h x
      exact hθ_app h x
    ext U
    have h1' : @IsOpen (@TopCat.of C(X.obj, Y.obj) τ) τ U ↔
        @IsOpen _ E.expObj.obj.str (θ ⁻¹' U) :=
      (@Homeomorph.isOpen_preimage E.expObj.obj (@TopCat.of C(X.obj, Y.obj) τ)
        E.expObj.obj.str τ θ U).symm
    change @IsOpen (@TopCat.of C(X.obj, Y.obj) τ) τ U ↔
      @IsOpen _ E.expObj.obj.str (θ_eqv ⁻¹' U)
    rw [h1', hθ_eq]

/-! ### Theorem 2.5: Cartesian Closedness of $\mathbf{DTop}$ -/

/-- **Theorem 2.5 (`[KouY15]`)**:
The category `DirectedTopCat.{u}` ($\mathbf{DTop}$) of directed spaces and continuous maps is
cartesian closed (`Nonempty (MonoidalClosed DirectedTopCat.{u})`, witnessed by
`DirectedTopCat.instMonoidalClosed`). -/
theorem thm2_5_directedTopCat_cartesianClosed :
    Nonempty (MonoidalClosed DirectedTopCat.{u}) :=
  ⟨DirectedTopCat.instMonoidalClosed⟩

/-- Every pair of objects `X, Y : DirectedTopCat.{u}` admits an exponential object in
$\mathbf{DTop}$. -/
theorem thm2_5_directedTopCat_has_exponentials (X Y : DirectedTopCat.{u}) :
    Nonempty (ExponentialObject X Y) :=
  ⟨ExponentialObject.ofClosed X Y⟩

/-! ### Definition 2.6 and Lemma 2.7: $d$-Spaces vs. Scott Spaces -/

/-- **Definition 2.6**:
A topological space `X` is a *$d$-space* (`IsDSpace X`) if and only if `(X, ≤)` under the
specialization preorder is directed-complete (`Order.IsDirectedComplete (Specialization X)`) and
every open subset of `X` is Scott open in `(X, ≤)` (generalizing the paper's standing $T_0$
convention to arbitrary topological spaces). -/
theorem isDSpace_iff_paper (X : Type*) [TopologicalSpace X] :
    IsDSpace X ↔
      Order.IsDirectedComplete (Specialization X) ∧
        ∀ U : Set X, IsOpen U →
          @IsOpen (Specialization X) (Topology.scott (Specialization X) univ)
            (Specialization.ofEquiv ⁻¹' U) :=
  isDSpace_iff_isDirectedComplete_and_isOpen_scott

/-- Key proof step of **Lemma 2.7**: in any $d$-space `X`, every Scott-open subset `S` of the
specialization preorder `Specialization X` pulls back to a directed-open subset of `X`.
Proof follows Section 2, Lemma 2.7 verbatim: if `D` is a directed subset of `X` converging to
`x ∈ U` and `D ∩ U = ∅`, then `b = ⋁↑ D ∉ U`, so `x ∈ X \ ↓b = (closure {b})ᶜ`, an open
neighborhood of `x`, yielding some `d ∈ D` with `d ∉ ↓b`, contradicting `d ≤ b`. -/
theorem isDirectedOpen_of_isOpen_scott_of_isDSpace (X : Type*) [TopologicalSpace X]
    [IsDSpace X] {S : Set (Specialization X)}
    (hS : @IsOpen (Specialization X) (Topology.scott (Specialization X) univ) S) :
    IsDirectedOpen (Specialization.toEquiv ⁻¹' S) := by
  obtain ⟨hdc, _⟩ := (isDSpace_iff_isDirectedComplete_and_isOpen_scott (X := X)).mp ‹_›
  let U : Set X := Specialization.toEquiv ⁻¹' S
  intro D x hDx hxU
  obtain ⟨hDne, hDdir⟩ := isDirectedSet_iff_specialization.mp hDx.1
  have hDne' : (Specialization.toEquiv '' D).Nonempty := hDne.image _
  have hDdir' : DirectedOn (· ≤ ·) (Specialization.toEquiv '' D) := by
    rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
    obtain ⟨c, hcD, hac, hbc⟩ := hDdir (Specialization.toEquiv a) haD (Specialization.toEquiv b) hbD
    exact ⟨Specialization.toEquiv c, mem_image_of_mem _ hcD, hac, hbc⟩
  obtain ⟨b, hb⟩ := @Order.IsDirectedComplete.exists_isLUB (Specialization X) _ hdc
    (Specialization.toEquiv '' D) hDne' hDdir'
  by_contra! hdisj
  have h_no_mem : ∀ d ∈ D, d ∉ U := fun d hdD hdU ↦ by
    have hmem : d ∈ D ∩ U := ⟨hdD, hdU⟩
    rw [hdisj] at hmem
    exact hmem
  let : TopologicalSpace (Specialization X) := Topology.scott (Specialization X) univ
  have : Topology.IsScott (Specialization X) univ := ⟨rfl⟩
  have hb_not_S : b ∉ S := by
    intro hbS
    have hSinacc :=
      (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hS).2
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdS⟩ := (dirSupInaccOn_univ.mp hSinacc) hDne' hDdir' hb hbS
    exact h_no_mem d hdD hdS
  have h_open_compl : IsOpen (closure ({Specialization.ofEquiv b} : Set X))ᶜ :=
    isClosed_closure.isOpen_compl
  have hx_mem_compl : x ∈ (closure ({Specialization.ofEquiv b} : Set X))ᶜ := by
    intro hxb
    have hxb_le : Specialization.toEquiv x ≤ b :=
      Specialization.ofEquiv_specializes_ofEquiv.mp (specializes_iff_mem_closure.mpr hxb)
    have hSup : IsUpperSet S := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hS
    exact hb_not_S (hSup hxb_le hxU)
  obtain ⟨d, hdD, hd_compl⟩ := hDx.2 _ h_open_compl hx_mem_compl
  exact hd_compl (specializes_iff_mem_closure.mp
    (Specialization.ofEquiv_specializes_ofEquiv.mpr (hb.1 (mem_image_of_mem _ hdD))))

/-- **Lemma 2.7**:
A directed space `X` is a Scott space (its specialization order is a dcpo and its topology equals
the Scott topology on its specialization order) if and only if it is a $d$-space. -/
theorem lem2_7_isScott_iff_isDSpace (X : Type*) [TopologicalSpace X] [IsDirectedSpace X] :
    (Order.IsDirectedComplete (Specialization X) ∧
      @Topology.IsScott (Specialization X) univ _
        (TopologicalSpace.induced Specialization.ofEquiv ‹TopologicalSpace X›)) ↔ IsDSpace X :=
  isScott_iff_isDSpace X

/-! ### Theorem 2.8 and Corollary 2.9: Separate vs. Joint Continuity -/

/-- **Theorem 2.8 (`[Lawson85]`)**:
For a $T_0$ space `E`, `E` is locally finitary compact if and only if for all $T_0$ spaces `X, Z`,
every separately continuous map `f : X × E → Z` is jointly continuous. -/
theorem thm2_8_isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous (E : Type u)
    [TopologicalSpace E] [T0Space E] :
    IsLocallyFinitaryCompact E ↔
      ∀ (X Z : Type u) [TopologicalSpace X] [T0Space X] [TopologicalSpace Z] [T0Space Z]
        (f : X × E → Z), SeparatelyContinuous f → Continuous f :=
  isLocallyFinitaryCompact_iff_continuous_of_separatelyContinuous E

/-- **Corollary 2.9 (`\label{sepa}`)**:
Let `X` be a $c$-space and `Y, Z` be topological spaces (generalizing the paper's standing $T_0$
hypotheses on `X, Y, Z`). A map `f : X × Y → Z` is continuous (jointly continuous) if and only if
it is separately continuous. -/
theorem cor2_9_continuous_iff_separatelyContinuous_of_isCSpace {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [IsCSpace X]
    {f : X × Y → Z} :
    Continuous f ↔ SeparatelyContinuous f :=
  continuous_iff_separatelyContinuous_of_isCSpace

end Papers.arxiv_2211_12734
