module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07826.FamiliesWithInequality
public import Papers.arxiv_2208_07826.CompletelySeparated

/-!
# Families of Completely Separated Sets and Dependent Products/Sums

This module formalizes indexed families of completely separated sets and their dependent
products and sums from Section 4 of Iosif Petrakis, *Sets completely
separated by functions in Bishop Set Theory* (`arXiv:2208.07826`): families of completely
separated sets `\mathbf{S} = (\lambda_0, \lambda_1; \phi_0, \phi_1)`,
their canonical properties and induced families, complete separation of
the Pi-set `\prod_I \mathbf{S}`, and criteria for the Sigma-set
`\sum_I \mathbf{S}`, along with concrete non-constant witnesses.

## Main declarations

- `ComplSepSet.bool2`, `ComplSepFamily`, `ComplSepFamily.complSepFiber`,
  `ComplSepFamily.const`, `ComplSepFamily.two`: families of completely separated sets over
  `(\mathbf{I}; K)`.
- `ComplSepFamily.sepMap_isStronglyExtensional`, `ComplSepFamily.map_isAffine`,
  `ComplSepFamily.sepIneqFamily`, `ComplSepFamily.sepComplSepFamily`: properties of
  `\mathbf{S}` and the induced family on `(\phi_0, \phi_1)`.
- `ComplSepFamily.tensorProdPi`, `ComplSepFamily.pi`, `ComplSepFamily.piProjAffine`:
  complete separation of `\prod_I \mathbf{S}` and affine projections.
- `ComplSepFamily.sigmaBaseHatSet`, `ComplSepFamily.sigmaPiHatSet`,
  `ComplSepFamily.sigmaHatUnion`, `ComplSepFamily.inducedNe_sigmaHatUnion_imp_ne`,
  `ComplSepFamily.ne_imp_inducedNe_sigmaHatUnion`: Sigma-set criteria.

## Source correspondence

-  (`main.tex:1912-1961`): `ComplSepFamily`, `ComplSepSet.bool2`,
  `ComplSepFamily.const`, `ComplSepFamily.two`, `ComplSepFamily.complSepFiber`.
-  (`main.tex:1964-2020`):
  `ComplSepFamily.sepMap_isStronglyExtensional` (`(i)`), `ComplSepFamily.map_isAffine` (`(ii)`),
  `ComplSepFamily.sepIneqFamily` (`(iii)`), `ComplSepFamily.sepComplSepFamily` (`(iv)`).
-  (`main.tex:2035-2062`): `ComplSepFamily.tensorProdPi`,
  `ComplSepFamily.pi`, `ComplSepFamily.piProjAffine`.
-  (`main.tex:2075-2114`): `ComplSepFamily.sigmaBaseHatSet`,
  `ComplSepFamily.sigmaPiHatSet`, `ComplSepFamily.inducedNe_sigmaHatUnion_imp_ne` (`(i)`),
  `ComplSepFamily.ne_imp_inducedNe_sigmaHatUnion` (`(ii)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. The two-element set `\mathbf{2}` and families -/

namespace ComplSepSet

/-- Canonical real-valued coordinate function `(b ↦ (b.1 : ℝ))` on `IneqSet.bool2`. -/
def bool2ValFun : BishopFun IneqSet.bool2.toBishopSet BishopSet.real where
  toFun (b : {x : ℕ // x = 0 ∨ x = 1}) := (b.1 : ℝ)
  map_rel' (a b : {x : ℕ // x = 0 ∨ x = 1}) hab := by
    have h1 : a.1 = b.1 := hab
    exact congrArg Nat.cast h1

/-- The completely separated two-element set `(\mathbf{2}; \mathbb{F}(\mathbb{2}))`
(`main.tex:1961`). -/
abbrev bool2 : ComplSepSet.{0} where
  toIneqSet := IneqSet.bool2
  sepSet := ExtFunSet.univ IneqSet.bool2.toBishopSet BishopSet.real
  ne_iff_induced' (a b : {x : ℕ // x = 0 ∨ x = 1}) := by
    constructor
    · intro hab
      refine ⟨bool2ValFun, ExtFunSet.mem_univ _, ?_⟩
      change |(a.1 : ℝ) - (b.1 : ℝ)| > 0
      rw [gt_iff_lt, abs_pos, sub_ne_zero]
      exact Nat.cast_injective.ne hab
    · rintro ⟨f, _, hne⟩
      intro heq
      have hsub : a = b := Subtype.ext ((IneqSet.bool2_rel a b).mp heq)
      rw [hsub] at hne
      exact IneqSet.real.ne_self_false (f b) hne
  tight_induced' (a b : {x : ℕ // x = 0 ∨ x = 1}) heq := by
    have hval : (a.1 : ℝ) = (b.1 : ℝ) := heq bool2ValFun (ExtFunSet.mem_univ _)
    exact Nat.cast_injective hval

end ComplSepSet

/-- A family of completely separated sets `\mathbf{S} = (\lambda_0, \lambda_1; \phi_0, \phi_1)`
indexed by `(\mathbf{I}; K)`. -/
@[ext]
structure ComplSepFamily (I : ComplSepSet.{u}) : Type (max u (v + 1)) where
  /-- The underlying `\mathbf{I}`-family of sets with an inequality. -/
  toIneqFamily : IneqFamily.{u, v} I.toIneqSet
  /-- Fiber separating function sets `\phi_0(i) := F_i \subseteq \mathbb{F}(\lambda_0(i))`. -/
  sepSet : ∀ i : I, RealFunSet (toIneqFamily.fiber i).toBishopSet
  /-- Transport maps `\phi_{ij} : F_i → F_j` for `(i, j) ∈ D(I)`. -/
  sepMap : ∀ ⦃i j : I⦄, i ≈ j →
    BishopFun
      ((sepSet i).asIneqSet (toIneqFamily.fiber i).toBishopSet IneqSet.real).toBishopSet
      ((sepSet j).asIneqSet (toIneqFamily.fiber j).toBishopSet IneqSet.real).toBishopSet
  /-- Condition `(a)`: `\neq_{\lambda_0(i)}` equals `\neq_{(\lambda_0(i), F_i)}`. -/
  ne_iff_induced' : ∀ (i : I) (x x' : toIneqFamily.fiber i),
    (toIneqFamily.fiber i).ne x x' ↔
      inducedNe (toIneqFamily.fiber i).toBishopSet (Y := IneqSet.real) (sepSet i) x x'
  /-- Condition `(b)`: `F_i` separates points of `\lambda_0(i)`. -/
  tight_induced' : ∀ (i : I) ⦃x x' : toIneqFamily.fiber i⦄,
    inducedEq (toIneqFamily.fiber i).toBishopSet (sepSet i) x x' → x ≈ x'
  /-- Condition `(c)`: `\phi_{ij}(f_i) = f_i \circ \lambda_{ji}` for `i =_I j`. -/
  sepMap_eq' : ∀ ⦃i j : I⦄ (h : i ≈ j) (f : sepSet i) (y : toIneqFamily.fiber j),
    (sepMap h f).1 y = f.1 (toIneqFamily.map (Setoid.symm h) y)

namespace ComplSepFamily

section Basic

variable {I : ComplSepSet.{u}} (S : ComplSepFamily.{u, v} I)

lemma ne_iff_induced (i : I) (x x' : S.toIneqFamily.fiber i) :
    (S.toIneqFamily.fiber i).ne x x' ↔
      inducedNe (S.toIneqFamily.fiber i).toBishopSet (Y := IneqSet.real) (S.sepSet i) x x' :=
  S.ne_iff_induced' i x x'

lemma isSeparating (i : I) : (S.sepSet i).IsSeparating :=
  S.tight_induced' i

lemma sepMap_apply {i j : I} (h : i ≈ j) (f : S.sepSet i) (y : S.toIneqFamily.fiber j) :
    (S.sepMap h f).1 y = f.1 (S.toIneqFamily.map (Setoid.symm h) y) :=
  S.sepMap_eq' h f y

/-- Each fiber `(\mathbf{\lambda_0}(i); F_i)` is a completely separated set
(`main.tex:1952`). -/
def complSepFiber (i : I) : ComplSepSet.{v} where
  toIneqSet := S.toIneqFamily.fiber i
  sepSet := S.sepSet i
  ne_iff_induced' := S.ne_iff_induced' i
  tight_induced' := S.tight_induced' i

lemma complSepFiber_toIneqSet (i : I) :
    (S.complSepFiber i).toIneqSet = S.toIneqFamily.fiber i := rfl

lemma complSepFiber_sepSet (i : I) :
    (S.complSepFiber i).sepSet = S.sepSet i := rfl

end Basic

/-- The constant family `(\mathbf{X}; F)` over `(\mathbf{I}; K)` (`main.tex:1958-1961`). -/
def const (I : ComplSepSet.{u}) (X : ComplSepSet.{v}) : ComplSepFamily.{u, v} I where
  toIneqFamily := IneqFamily.const I.toIneqSet X.toIneqSet
  sepSet _ := X.sepSet
  sepMap _ _ _ := BishopFun.id _
  ne_iff_induced' _ := X.ne_iff_induced
  tight_induced' _ := X.isSeparating
  sepMap_eq' _ _ _ _ _ := rfl

@[simp]
lemma const_sepSet (I : ComplSepSet.{u}) (X : ComplSepSet.{v}) (i : I) :
    (const I X).sepSet i = X.sepSet := rfl

/-- Transport Bishop function along an equality of `IneqSet`s. -/
def ineqSetCast {A B : IneqSet.{u}} (h : A = B) : BishopFun A.toBishopSet B.toBishopSet where
  toFun x := cast (by rw [h]) x
  map_rel' _ _ hr := by subst h; exact hr

private lemma ineqSetCast_ne_iff {A B : IneqSet.{u}} (h : A = B) (x x' : A) :
    B.ne (ineqSetCast h x) (ineqSetCast h x') ↔ A.ne x x' := by
  subst h; rfl

private lemma ineqSetCast_rel_iff {A B : IneqSet.{u}} (h : A = B) (x x' : A) :
    ineqSetCast h x ≈ ineqSetCast h x' ↔ x ≈ x' := by
  subst h; rfl

lemma two_fiber_eq_zero {X Y : IneqSet.{u}} {b : IneqSet.bool2} (hb : b.1 = 0) :
    (IneqFamily.two X Y).fiber b = X := by
  have hb0 : b = ⟨0, Or.inl rfl⟩ := Subtype.ext hb
  rw [hb0, IneqFamily.two_fiber_zero]

lemma two_fiber_eq_one {X Y : IneqSet.{u}} {b : IneqSet.bool2} (hb : b.1 ≠ 0) :
    (IneqFamily.two X Y).fiber b = Y := by
  have hb1 : b = ⟨1, Or.inr rfl⟩ := Subtype.ext (b.2.resolve_left hb)
  rw [hb1, IneqFamily.two_fiber_one]

/-- Separating subset on the `b`-fiber of the `2`-indexed family (`X` at `0`, `Y` at `1`). -/
def twoSepSet (X Y : ComplSepSet.{u}) (b : ComplSepSet.bool2) :
    RealFunSet ((IneqFamily.two X.toIneqSet Y.toIneqSet).fiber b).toBishopSet :=
  if hb : b.1 = 0 then
    RealFunSet.ofSet {f | ∃ g ∈ X.sepSet, f = g.comp (ineqSetCast (two_fiber_eq_zero hb))}
  else
    RealFunSet.ofSet {f | ∃ g ∈ Y.sepSet, f = g.comp (ineqSetCast (two_fiber_eq_one hb))}

private lemma mem_twoSepSet_of_zero {X Y : ComplSepSet.{u}} {b : ComplSepSet.bool2}
    (hb : b.1 = 0)
    (f : BishopFun ((IneqFamily.two X.toIneqSet Y.toIneqSet).fiber b).toBishopSet BishopSet.real) :
    f ∈ twoSepSet X Y b ↔ ∃ g ∈ X.sepSet, f = g.comp (ineqSetCast (two_fiber_eq_zero hb)) := by
  simp [twoSepSet, hb]

private lemma mem_twoSepSet_of_one {X Y : ComplSepSet.{u}} {b : ComplSepSet.bool2}
    (hb : b.1 ≠ 0)
    (f : BishopFun ((IneqFamily.two X.toIneqSet Y.toIneqSet).fiber b).toBishopSet BishopSet.real) :
    f ∈ twoSepSet X Y b ↔ ∃ g ∈ Y.sepSet, f = g.comp (ineqSetCast (two_fiber_eq_one hb)) := by
  simp [twoSepSet, hb]

/-- The `(\mathbf{2}; \mathbb{F}(\mathbb{2}))`-family of `(\mathbf{X}; F)` and `(\mathbf{Y}; G)`
(`main.tex:1961`). -/
def two (X Y : ComplSepSet.{u}) : ComplSepFamily.{0, u} ComplSepSet.bool2 where
  toIneqFamily := IneqFamily.two X.toIneqSet Y.toIneqSet
  sepSet := twoSepSet X Y
  sepMap {_i _j} h :=
    { toFun := fun f ↦ cast (by have h1 : _i.1 = _j.1 := h; cases Subtype.ext h1; rfl) f
      map_rel' := fun _ _ hf ↦ by
        have h1 : _i.1 = _j.1 := h
        cases Subtype.ext h1
        exact hf }
  ne_iff_induced' b x x' := by
    by_cases hb : b.1 = 0
    · constructor
      · intro hne
        have hneX := (ineqSetCast_ne_iff (two_fiber_eq_zero hb) x x').mpr hne
        rcases (X.ne_iff_induced _ _).mp hneX with ⟨g, hg, hne_g⟩
        exact ⟨g.comp (ineqSetCast (two_fiber_eq_zero hb)),
          (mem_twoSepSet_of_zero hb _).mpr ⟨g, hg, rfl⟩, hne_g⟩
      · rintro ⟨f, hf, hne_f⟩
        rcases (mem_twoSepSet_of_zero hb f).mp hf with ⟨g, hg, rfl⟩
        exact (ineqSetCast_ne_iff (two_fiber_eq_zero hb) x x').mp
          ((X.ne_iff_induced _ _).mpr ⟨g, hg, hne_f⟩)
    · constructor
      · intro hne
        have hneY := (ineqSetCast_ne_iff (two_fiber_eq_one hb) x x').mpr hne
        rcases (Y.ne_iff_induced _ _).mp hneY with ⟨g, hg, hne_g⟩
        exact ⟨g.comp (ineqSetCast (two_fiber_eq_one hb)),
          (mem_twoSepSet_of_one hb _).mpr ⟨g, hg, rfl⟩, hne_g⟩
      · rintro ⟨f, hf, hne_f⟩
        rcases (mem_twoSepSet_of_one hb f).mp hf with ⟨g, hg, rfl⟩
        exact (ineqSetCast_ne_iff (two_fiber_eq_one hb) x x').mp
          ((Y.ne_iff_induced _ _).mpr ⟨g, hg, hne_f⟩)
  tight_induced' b x x' heq := by
    by_cases hb : b.1 = 0
    · refine (ineqSetCast_rel_iff (two_fiber_eq_zero hb) x x').mp (X.isSeparating fun g hg ↦ ?_)
      exact heq (g.comp (ineqSetCast (two_fiber_eq_zero hb)))
        ((mem_twoSepSet_of_zero hb _).mpr ⟨g, hg, rfl⟩)
    · refine (ineqSetCast_rel_iff (two_fiber_eq_one hb) x x').mp (Y.isSeparating fun g hg ↦ ?_)
      exact heq (g.comp (ineqSetCast (two_fiber_eq_one hb)))
        ((mem_twoSepSet_of_one hb _).mpr ⟨g, hg, rfl⟩)
  sepMap_eq' _ _ h f y := by
    have h1 : _ = _ := h
    cases Subtype.ext h1
    rfl

/-! ### 2. Remark : strong extensionality, affinity, and induced families -/

section RemarkFamcss1

variable {I : ComplSepSet.{u}} (S : ComplSepFamily.{u, v} I)

/-- Remark `(i)`: each `\phi_{ij} : F_i → F_j` is strongly extensional. -/
theorem sepMap_isStronglyExtensional {i j : I} (h : i ≈ j) :
    IsStronglyExtensional
      (X := (S.sepSet i).asIneqSet (S.toIneqFamily.fiber i).toBishopSet IneqSet.real)
      (Y := (S.sepSet j).asIneqSet (S.toIneqFamily.fiber j).toBishopSet IneqSet.real)
      (S.sepMap h) := by
  rintro f f' ⟨y, hy⟩
  refine ⟨S.toIneqFamily.map (Setoid.symm h) y, ?_⟩
  let a : ℝ := f.1 (S.toIneqFamily.map (Setoid.symm h) y)
  let b : ℝ := f'.1 (S.toIneqFamily.map (Setoid.symm h) y)
  change |a - b| > 0
  dsimp only [a, b]
  rw [← S.sepMap_apply h f y, ← S.sepMap_apply h f' y]
  exact hy

/-- Strongly extensional bundled form of `\phi_{ij}`. -/
def sepStrongExtMap {i j : I} (h : i ≈ j) :
    StrongExtFun
      ((S.sepSet i).asIneqSet (S.toIneqFamily.fiber i).toBishopSet IneqSet.real)
      ((S.sepSet j).asIneqSet (S.toIneqFamily.fiber j).toBishopSet IneqSet.real) where
  toBishopFun := S.sepMap h
  strongExt' := S.sepMap_isStronglyExtensional h

@[simp]
lemma sepStrongExtMap_apply {i j : I} (h : i ≈ j) (f : S.sepSet i)
    (y : S.toIneqFamily.fiber j) :
    (S.sepStrongExtMap h f).1 y = f.1 (S.toIneqFamily.map (Setoid.symm h) y) :=
  S.sepMap_apply h f y

/-- Remark `(ii)`: `\lambda_{ij}` is an affine arrow between fibers for
every `(i, j) ∈ D(I)`. -/
theorem map_isAffine {i j : I} (h : i ≈ j) :
    IsAffine (X := S.complSepFiber i) (Y := S.complSepFiber j)
      (S.toIneqFamily.map h).toBishopFun := by
  intro g hg
  have hmem : (S.sepMap (Setoid.symm h) ⟨g, hg⟩).1 ∈ S.sepSet i :=
    (S.sepMap (Setoid.symm h) ⟨g, hg⟩).2
  refine (S.sepSet i).mem_of_rel hmem fun x ↦ ?_
  change (S.sepMap (Setoid.symm h) ⟨g, hg⟩).1 x = g (S.toIneqFamily.map h x)
  exact S.sepMap_apply (Setoid.symm h) ⟨g, hg⟩ x

/-- Remark `(iii)`: `(\phi_0, \phi_1)` induces an `\mathbf{I}`-family of
sets with an inequality. -/
def sepIneqFamily : IneqFamily.{u, v} I.toIneqSet where
  fiber i := (S.sepSet i).asIneqSet (S.toIneqFamily.fiber i).toBishopSet IneqSet.real
  map _ _ h := S.sepStrongExtMap h
  map_refl' i h f x := by
    change (S.sepStrongExtMap h f).1 x = f.1 x
    rw [S.sepStrongExtMap_apply h f x]
    exact f.1.map_rel (S.toIneqFamily.map_refl i (Setoid.symm h) x)
  map_trans' i j k hij hjk hik f z := by
    change (S.sepStrongExtMap hjk (S.sepStrongExtMap hij f)).1 z =
      (S.sepStrongExtMap hik f).1 z
    rw [S.sepStrongExtMap_apply hjk _ z, S.sepStrongExtMap_apply hij f _,
      S.sepStrongExtMap_apply hik f z]
    exact f.1.map_rel (S.toIneqFamily.map_trans (Setoid.symm hjk) (Setoid.symm hij)
      (Setoid.symm hik) z)

lemma sepIneqFamily_fiber (i : I) :
    S.sepIneqFamily.fiber i =
      (S.sepSet i).asIneqSet (S.toIneqFamily.fiber i).toBishopSet IneqSet.real := rfl

lemma sepIneqFamily_map_apply {i j : I} (h : i ≈ j) (f : S.sepSet i)
    (y : S.toIneqFamily.fiber j) :
    (S.sepIneqFamily.map h f).1 y = f.1 (S.toIneqFamily.map (Setoid.symm h) y) :=
  S.sepMap_apply h f y

/-- Point evaluation functional `\widehat{x} : F_i → ℝ`, `\widehat{x}(f_i) := f_i(x)`
(`main.tex:2014-2015`). -/
def fiberEvalFun (i : I) (x : S.toIneqFamily.fiber i) :
    BishopFun (S.sepIneqFamily.fiber i).toBishopSet BishopSet.real where
  toFun f := f.1 x
  map_rel' _ _ hrel := hrel x

@[simp]
lemma fiberEvalFun_apply (i : I) (x : S.toIneqFamily.fiber i) (f : S.sepSet i) :
    S.fiberEvalFun i x f = f.1 x := rfl

/-- Evaluation separating set `\theta_0(i) := \widehat{\lambda_0(i)}`
(`(iv)`). -/
def evalSepSet (i : I) : RealFunSet (S.sepIneqFamily.fiber i).toBishopSet :=
  RealFunSet.ofSet {u | ∃ x : S.toIneqFamily.fiber i, ∀ f : S.sepSet i, u f = f.1 x}

@[simp]
lemma mem_evalSepSet (i : I)
    (u : BishopFun (S.sepIneqFamily.fiber i).toBishopSet BishopSet.real) :
    u ∈ S.evalSepSet i ↔ ∃ x : S.toIneqFamily.fiber i, ∀ f : S.sepSet i, u f = f.1 x := Iff.rfl

/-- Transport map `\theta_{ij}(\widehat{x}) := \widehat{\lambda_{ij}(x)}` for
`(iv)`. -/
def evalSepMap {i j : I} (h : i ≈ j) :
    BishopFun
      ((S.evalSepSet i).asIneqSet (S.sepIneqFamily.fiber i).toBishopSet IneqSet.real).toBishopSet
      ((S.evalSepSet j).asIneqSet (S.sepIneqFamily.fiber j).toBishopSet IneqSet.real).toBishopSet
    where
  toFun u :=
    ⟨{ toFun := fun g ↦ u.1 (S.sepMap (Setoid.symm h) g)
       map_rel' := fun g g' hgg' ↦ by
         apply u.1.map_rel
         intro x
         change (S.sepMap (Setoid.symm h) g).1 x = (S.sepMap (Setoid.symm h) g').1 x
         rw [S.sepMap_apply (Setoid.symm h) g x, S.sepMap_apply (Setoid.symm h) g' x]
         exact hgg' _ },
     by
       rcases u.2 with ⟨x, hx⟩
       refine ⟨S.toIneqFamily.map h x, fun g ↦ ?_⟩
       change u.1 (S.sepMap (Setoid.symm h) g) = g.1 (S.toIneqFamily.map h x)
       rw [hx (S.sepMap (Setoid.symm h) g)]
       exact S.sepMap_apply (Setoid.symm h) g x⟩
  map_rel' _ _ hu g := hu (S.sepMap (Setoid.symm h) g)

/-- Remark `(iv)`: `(\phi_0, \phi_1)` induces an `(\mathbf{I}; K)`-family
of completely separated sets `(\overline{\mathbf{\phi}}_0, \phi_1; \theta_0, \theta_1)`. -/
def sepComplSepFamily : ComplSepFamily.{u, v} I where
  toIneqFamily := S.sepIneqFamily
  sepSet := S.evalSepSet
  sepMap {_i _j} h := S.evalSepMap h
  ne_iff_induced' i f f' := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨S.fiberEvalFun i x, ⟨x, fun _ ↦ rfl⟩, hx⟩
    · rintro ⟨u, ⟨x, hx⟩, hne⟩
      refine ⟨x, ?_⟩
      let a : ℝ := f.1 x
      let b : ℝ := f'.1 x
      change |a - b| > 0
      dsimp only [a, b]
      rw [← hx f, ← hx f']
      exact hne
  tight_induced' i f f' heq x := by
    exact heq (S.fiberEvalFun i x) ⟨x, fun _ ↦ rfl⟩
  sepMap_eq' _ _ _ _ _ := by rfl

end RemarkFamcss1

/-! ### 3. Proposition : Pi-set of a completely separated family -/

section PropFcl2

variable {I : ComplSepSet.{u}} (S : ComplSepFamily.{u, v} I)

/-- Canonical `i`-th projection `\mathrm{pr}_i^\Lambda : \prod_I \Lambda → \lambda_0(i)`
(`main.tex:2042, 2056`). -/
def piProj (Λ : IneqFamily.{u, v} I.toIneqSet) (i : I) :
    StrongExtFun Λ.pi (Λ.fiber i) where
  toBishopFun :=
    { toFun := fun Θ ↦ Θ.1 i
      map_rel' := fun _ _ hrel ↦ hrel i }
  strongExt' _ _ hne := ⟨i, hne⟩

@[simp]
lemma piProj_apply (Λ : IneqFamily.{u, v} I.toIneqSet) (i : I) (Θ : Λ.pi) :
    piProj Λ i Θ = Θ.1 i := rfl

/-- Tensor separating set
`\bigotimes_{i \in I} F_i := \{f_i \circ \mathrm{pr}_i^\Lambda \mid f_i \in F_i, i \in I\}`. -/
def tensorProdPi : RealFunSet S.toIneqFamily.pi.toBishopSet :=
  RealFunSet.ofSet {h | ∃ (i : I) (f : BishopFun (S.toIneqFamily.fiber i).toBishopSet
    BishopSet.real), f ∈ S.sepSet i ∧ h = f.comp (piProj S.toIneqFamily i).toBishopFun}

@[simp]
lemma mem_tensorProdPi (h : BishopFun S.toIneqFamily.pi.toBishopSet BishopSet.real) :
    h ∈ S.tensorProdPi ↔
      ∃ (i : I) (f : BishopFun (S.toIneqFamily.fiber i).toBishopSet BishopSet.real),
        f ∈ S.sepSet i ∧ h = f.comp (piProj S.toIneqFamily i).toBishopFun := Iff.rfl

/-- Proposition : the Pi-set `\prod_I \mathbf{S}` of an
`(\mathbf{I}; K)`-family of completely separated sets is in `\mathbf{SetComplSep}`. -/
def pi : ComplSepSet.{max u v} where
  toIneqSet := S.toIneqFamily.pi
  sepSet := S.tensorProdPi
  ne_iff_induced' Θ Θ' := by
    constructor
    · rintro ⟨i, hi⟩
      rcases (S.ne_iff_induced i (Θ.1 i) (Θ'.1 i)).mp hi with ⟨f, hf, hne⟩
      exact ⟨f.comp (piProj S.toIneqFamily i).toBishopFun, ⟨i, f, hf, rfl⟩, hne⟩
    · rintro ⟨h, ⟨i, f, hf, rfl⟩, hne⟩
      exact ⟨i, (S.ne_iff_induced i (Θ.1 i) (Θ'.1 i)).mpr ⟨f, hf, hne⟩⟩
  tight_induced' Θ Θ' heq i :=
    S.isSeparating i fun f hf ↦
      heq (f.comp (piProj S.toIneqFamily i).toBishopFun) ⟨i, f, hf, rfl⟩

/-- The `i`-th projection `\mathrm{pr}_i^\Lambda : \prod_I \mathbf{S} → (\lambda_0(i); F_i)`
is an affine arrow (`main.tex:2055-2057`). -/
def piProjAffine (i : I) : AffineFun S.pi (S.complSepFiber i) where
  toBishopFun := (piProj S.toIneqFamily i).toBishopFun
  affine' f hf := ⟨i, f, hf, rfl⟩

@[simp]
lemma piProjAffine_apply (i : I) (Θ : S.pi) :
    S.piProjAffine i Θ = Θ.1 i := rfl

end PropFcl2

/-! ### 4. Proposition : Sigma-set induced inequality criteria -/

section PropFcl3

variable {I : ComplSepSet.{u}} (S : ComplSepFamily.{u, v} I)

/-- Pullback `\widehat{k}((i, x)) := k(i)` of `k ∈ K` to `\sum_I \lambda_0(i)`
(`main.tex:2080-2081`). -/
def sigmaBaseHatFun (k : BishopFun I.toIneqSet.toBishopSet BishopSet.real) :
    BishopFun S.toIneqFamily.sigma.toBishopSet BishopSet.real :=
  k.comp S.toIneqFamily.pr₁.toBishopFun

@[simp]
lemma sigmaBaseHatFun_apply (k : BishopFun I.toIneqSet.toBishopSet BishopSet.real)
    (p : S.toIneqFamily.sigma) :
    S.sigmaBaseHatFun k p = k p.1 := rfl

/-- The extensional subset `\widehat{K} := \{\widehat{k} \mid k \in K\}` on `\sum_I \lambda_0(i)`
(`main.tex:2079-2081`). -/
def sigmaBaseHatSet : RealFunSet S.toIneqFamily.sigma.toBishopSet :=
  RealFunSet.ofSet {u | ∃ k ∈ I.sepSet, u = S.sigmaBaseHatFun k}

@[simp]
lemma mem_sigmaBaseHatSet (u : BishopFun S.toIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaBaseHatSet ↔ ∃ k ∈ I.sepSet, u = S.sigmaBaseHatFun k := Iff.rfl

/-- Fiberwise evaluation `\widehat{\Phi}(i, x) := \Phi_i(x)` for `\Phi ∈ \prod_{i \in I} F_i`
(`main.tex:2083-2084`). -/
def sigmaPiHatFun (Φ : S.sepIneqFamily.pi) :
    BishopFun S.toIneqFamily.sigma.toBishopSet BishopSet.real where
  toFun p := (Φ.1 p.1).1 p.2
  map_rel' {p q} hpq := by
    rcases hpq with ⟨hij, hxy⟩
    have hphi : (Φ.1 p.1).1 ≈ (S.sepIneqFamily.map (Setoid.symm hij) (Φ.1 q.1)).1 :=
      Φ.2 (Setoid.symm hij)
    have h1 : (Φ.1 p.1).1 p.2 = (S.sepIneqFamily.map (Setoid.symm hij) (Φ.1 q.1)).1 p.2 :=
      hphi p.2
    have h2 : (S.sepIneqFamily.map (Setoid.symm hij) (Φ.1 q.1)).1 p.2 =
        (Φ.1 q.1).1 (S.toIneqFamily.map hij p.2) :=
      S.sepMap_apply (Setoid.symm hij) (Φ.1 q.1) p.2
    have h3 : (Φ.1 q.1).1 (S.toIneqFamily.map hij p.2) = (Φ.1 q.1).1 q.2 :=
      (Φ.1 q.1).1.map_rel hxy
    exact h1.trans (h2.trans h3)

@[simp]
lemma sigmaPiHatFun_apply (Φ : S.sepIneqFamily.pi) (p : S.toIneqFamily.sigma) :
    S.sigmaPiHatFun Φ p = (Φ.1 p.1).1 p.2 := rfl

/-- The extensional subset `\widehat{H} := \{\widehat{\Phi} \mid \Phi ∈ \prod_{i \in I} F_i\}` on
`\sum_I \lambda_0(i)` (`main.tex:2082-2084`). -/
def sigmaPiHatSet : RealFunSet S.toIneqFamily.sigma.toBishopSet :=
  RealFunSet.ofSet {u | ∃ Φ : S.sepIneqFamily.pi, u = S.sigmaPiHatFun Φ}

@[simp]
lemma mem_sigmaPiHatSet (u : BishopFun S.toIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaPiHatSet ↔ ∃ Φ : S.sepIneqFamily.pi, u = S.sigmaPiHatFun Φ := Iff.rfl

/-- Union `\widehat{K} \cup \widehat{H}` on `\sum_I \lambda_0(i)`. -/
def sigmaHatUnion : RealFunSet S.toIneqFamily.sigma.toBishopSet :=
  S.sigmaBaseHatSet.union S.sigmaPiHatSet

@[simp]
lemma mem_sigmaHatUnion (u : BishopFun S.toIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaHatUnion ↔ u ∈ S.sigmaBaseHatSet ∨ u ∈ S.sigmaPiHatSet := Iff.rfl

/-- Proposition `(i)`: `(i, x) \neq_{\widehat{K} \cup \widehat{H}} (j, y)`
implies `(i, x) \neq_{\sum_I \lambda_0(i)} (j, y)`. -/
theorem inducedNe_sigmaHatUnion_imp_ne (hI : I.toIneqSet.IsDiscrete)
    {p q : S.toIneqFamily.sigma}
    (hne : inducedNe S.toIneqFamily.sigma.toBishopSet (Y := IneqSet.real) S.sigmaHatUnion p q) :
    S.toIneqFamily.sigma.ne p q := by
  rcases hne with ⟨u, hu, hne_u⟩
  rcases hu with ⟨k, hk, rfl⟩ | ⟨Φ, rfl⟩
  · exact Or.inl ((I.ne_iff_induced p.1 q.1).mpr ⟨k, hk, hne_u⟩)
  · rcases hI p.1 q.1 with hij | hij
    · refine Or.inr ⟨hij, ?_⟩
      apply (S.ne_iff_induced q.1 (S.toIneqFamily.map hij p.2) q.2).mpr
      refine ⟨(Φ.1 q.1).1, (Φ.1 q.1).2, ?_⟩
      have hphi : (Φ.1 p.1).1 ≈ (S.sepIneqFamily.map (Setoid.symm hij) (Φ.1 q.1)).1 :=
        Φ.2 (Setoid.symm hij)
      have hval : (Φ.1 p.1).1 p.2 = (Φ.1 q.1).1 (S.toIneqFamily.map hij p.2) :=
        (hphi p.2).trans (S.sepMap_apply (Setoid.symm hij) (Φ.1 q.1) p.2)
      let a : ℝ := (Φ.1 q.1).1 (S.toIneqFamily.map hij p.2)
      let b : ℝ := (Φ.1 q.1).1 q.2
      change |a - b| > 0
      dsimp only [a, b]
      rw [← hval]
      exact hne_u
    · exact Or.inl hij

/-- Proposition `(ii)`: if every `h ∈ F_j` extends to some
`\Phi ∈ \prod_{i \in I} F_i`, then `(i, x) \neq_{\sum_I \lambda_0(i)} (j, y)` implies
`(i, x) \neq_{\widehat{K} \cup \widehat{H}} (j, y)` (without requiring discreteness of `I`). -/
theorem ne_imp_inducedNe_sigmaHatUnion
    (hext : ∀ (j : I) (h : BishopFun (S.toIneqFamily.fiber j).toBishopSet BishopSet.real),
      h ∈ S.sepSet j → ∃ Φ : S.sepIneqFamily.pi, (Φ.1 j).1 ≈ h)
    {p q : S.toIneqFamily.sigma} (hne : S.toIneqFamily.sigma.ne p q) :
    inducedNe S.toIneqFamily.sigma.toBishopSet (Y := IneqSet.real) S.sigmaHatUnion p q := by
  rcases hne with hij | ⟨hij, hxy⟩
  · rcases (I.ne_iff_induced p.1 q.1).mp hij with ⟨k, hk, hne_k⟩
    exact ⟨S.sigmaBaseHatFun k, Or.inl ⟨k, hk, rfl⟩, hne_k⟩
  · rcases (S.ne_iff_induced q.1 (S.toIneqFamily.map hij p.2) q.2).mp hxy with ⟨h, hh, hne_h⟩
    rcases hext q.1 h hh with ⟨Φ, hΦ⟩
    refine ⟨S.sigmaPiHatFun Φ, Or.inr ⟨Φ, rfl⟩, ?_⟩
    have hphi : (Φ.1 p.1).1 ≈ (S.sepIneqFamily.map (Setoid.symm hij) (Φ.1 q.1)).1 :=
      Φ.2 (Setoid.symm hij)
    have hpval : (Φ.1 p.1).1 p.2 = h (S.toIneqFamily.map hij p.2) :=
      ((hphi p.2).trans (S.sepMap_apply (Setoid.symm hij) (Φ.1 q.1) p.2)).trans (hΦ _)
    have hqval : (Φ.1 q.1).1 q.2 = h q.2 := hΦ q.2
    let a : ℝ := (Φ.1 p.1).1 p.2
    let b : ℝ := (Φ.1 q.1).1 q.2
    change |a - b| > 0
    dsimp only [a, b]
    rw [hpval, hqval]
    exact hne_h

end PropFcl3

/-! ### 5. Non-constant intended-domain family witness -/

/-- Completely separated structure on `IneqSet.nat`. -/
abbrev complSepNat : ComplSepSet.{0} where
  toIneqSet := IneqSet.nat
  sepSet := RealFunSet.ofSet {f | ∃ c : ℝ → ℝ, ∀ n : ℕ, f n = c n}
  ne_iff_induced' (m n : ℕ) := by
    constructor
    · intro hne
      refine ⟨⟨fun (k : ℕ) ↦ (k : ℝ), fun (a b : ℕ) (h : a = b) ↦ congrArg Nat.cast h⟩,
        ⟨id, fun _ ↦ rfl⟩, ?_⟩
      change |(m : ℝ) - (n : ℝ)| > 0
      rw [gt_iff_lt, abs_pos, sub_ne_zero]
      exact Nat.cast_injective.ne hne
    · rintro ⟨f, _, hne⟩ hmn
      have hsub : m = n := hmn
      rw [hsub] at hne
      exact IneqSet.real.ne_self_false (f n) hne
  tight_induced' (m n : ℕ) heq := by
    have hval : (m : ℝ) = (n : ℝ) := heq
      ⟨fun (k : ℕ) ↦ (k : ℝ), fun (a b : ℕ) (h : a = b) ↦ congrArg Nat.cast h⟩
      ⟨id, fun _ ↦ rfl⟩
    exact Nat.cast_injective hval

/-- A non-constant discrete family of completely separated sets over `complSepNat` with
fibers `Fin (n + 1) ⊆ ℝ`. -/
def natFinComplSepFamily : ComplSepFamily.{0, 0} complSepNat where
  toIneqFamily := IneqFamily.natFinIneqFamily
  sepSet (n : ℕ) := RealFunSet.ofSet {f | ∃ c : ℝ, ∀ k : Fin (n + 1), f k = c * (k.1 : ℝ)}
  sepMap {_i _j} h :=
    { toFun := fun f ↦
        ⟨cast (by cases show _i = _j from h; rfl) f.1,
         by cases show _i = _j from h; exact f.2⟩
      map_rel' := fun _ _ hf ↦ by
        cases show _i = _j from h
        exact hf }
  ne_iff_induced' (n : ℕ) (x y : Fin (n + 1)) := by
    constructor
    · intro hne
      refine ⟨⟨fun (k : Fin (n + 1)) ↦ (k.1 : ℝ),
          fun (a b : Fin (n + 1)) (h : a.1 = b.1) ↦ congrArg Nat.cast h⟩,
        ⟨1, fun (k : Fin (n + 1)) ↦ (one_mul (k.1 : ℝ)).symm⟩, ?_⟩
      change |(x.1 : ℝ) - (y.1 : ℝ)| > 0
      rw [gt_iff_lt, abs_pos, sub_ne_zero]
      exact Nat.cast_injective.ne hne
    · rintro ⟨f, ⟨c, hc⟩, hne⟩ hxy
      have hsub : x.1 = y.1 := hxy
      let a : ℝ := f x
      let b : ℝ := f y
      have hne' : |a - b| > 0 := hne
      dsimp only [a, b] at hne'
      rw [hc x, hc y, hsub, sub_self, abs_zero] at hne'
      exact lt_irrefl 0 hne'
  tight_induced' (n : ℕ) (x y : Fin (n + 1)) heq := by
    have hval : (x.1 : ℝ) = (y.1 : ℝ) := heq
      ⟨fun (k : Fin (n + 1)) ↦ (k.1 : ℝ),
        fun (a b : Fin (n + 1)) (h : a.1 = b.1) ↦ congrArg Nat.cast h⟩
      ⟨1, fun (k : Fin (n + 1)) ↦ (one_mul (k.1 : ℝ)).symm⟩
    exact Nat.cast_injective hval
  sepMap_eq' _ _ h _ _ := by
    cases show _ = _ from h
    rfl

/-- Concrete witness of  on `natFinComplSepFamily`: its Sigma-set inequality
coincides with `\neq_{\widehat{K} \cup \widehat{H}}`. -/
theorem natFinComplSepFamily_sigma_ne_iff_induced
    (p q : natFinComplSepFamily.toIneqFamily.sigma) :
    natFinComplSepFamily.toIneqFamily.sigma.ne p q ↔
      inducedNe natFinComplSepFamily.toIneqFamily.sigma.toBishopSet (Y := IneqSet.real)
        natFinComplSepFamily.sigmaHatUnion p q := by
  have hdisc : complSepNat.toIneqSet.IsDiscrete := IneqSet.isDiscrete_nat
  constructor
  · refine natFinComplSepFamily.ne_imp_inducedNe_sigmaHatUnion
      fun (j : complSepNat.toIneqSet.toBishopSet.carrier) h hh ↦ ?_
    classical
    let zeroFun (i : complSepNat.toIneqSet.toBishopSet.carrier) : natFinComplSepFamily.sepSet i :=
      ⟨⟨fun _ ↦ (0 : ℝ), fun _ _ _ ↦ rfl⟩,
       ⟨0, fun k ↦ by change (0 : ℝ) = 0 * (k.1 : ℝ); rw [zero_mul]⟩⟩
    let Φ : natFinComplSepFamily.sepIneqFamily.pi :=
      ⟨fun i ↦ if hij : i = j then hij ▸ ⟨h, hh⟩ else zeroFun i,
       by
         intro i i' hii'
         cases show i = i' from hii'
         exact Setoid.refl _⟩
    refine ⟨Φ, ?_⟩
    have hPhi : Φ.1 j = ⟨h, hh⟩ := by
      dsimp only [Φ]
      exact dite_eq_left_iff.mpr fun hneg ↦ absurd rfl hneg
    intro x
    rw [hPhi]
  · exact natFinComplSepFamily.inducedNe_sigmaHatUnion_imp_ne hdisc

end ComplSepFamily

end Papers.arxiv_2208_07826
