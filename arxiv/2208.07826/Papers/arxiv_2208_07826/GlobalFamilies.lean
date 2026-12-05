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

public import Papers.arxiv_2208_07826.FamiliesCompletelySeparated

/-!
# Global Families of Completely Separated Sets and Strongly Extensional Dependent Functions

This module formalizes global families and strongly extensional dependent functions from
Section 4 of Iosif Petrakis, *Sets completely separated by functions in
Bishop Set Theory* (`arXiv:2208.07826`): global families `\mathbf{\Lambda}^*` and
`\mathbf{S}^*`, the complete separation of the Sigma-set
`\sum_I \mathbf{S}^*` over a completely separated index set, strongly
extensional dependent functions `\Phi ∈ \prod_I \Lambda^*`, and the strong
extensionality of `\mathrm{pr}_2^{\Lambda^*}` over the Sigma-pullback global family
`\mathbf{\Sigma}^*`, together with a concrete non-constant witness over
`(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})`.

## Main declarations

- `GlobalIneqFamily`, `GlobalIneqFamily.toIneqFamily`, `GlobalIneqFamily.sigma`,
  `GlobalIneqFamily.pi`, `GlobalIneqFamily.const`, `GlobalIneqFamily.two`: global families of
  sets with an inequality.
- `GlobalComplSepFamily`, `GlobalComplSepFamily.toComplSepFamily`,
  `GlobalComplSepFamily.const`, `GlobalComplSepFamily.two`: global families of completely
  separated sets.
- `GlobalComplSepFamily.sigmaBaseHatSet`, `GlobalComplSepFamily.sigmaPiHatSet`,
  `GlobalComplSepFamily.sigmaHatUnion`,
  `GlobalComplSepFamily.sigma_ne_iff_inducedNe_sigmaHatUnion`,
  `GlobalComplSepFamily.sigma`: complete separation of `\sum_I \mathbf{S}^*`.
- `GlobalIneqFamily.IsStronglyExtensionalPi`, `GlobalIneqFamily.not_rel_of_ne_map_pi`,
  `GlobalIneqFamily.isStronglyExtensionalPi_const_iff`: strongly extensional dependent functions.
- `GlobalIneqFamily.sigmaPullback`, `GlobalIneqFamily.pr₂Pi`,
  `GlobalIneqFamily.pr₂Pi_isStronglyExtensional`: the pullback global family
  `\mathbf{\Sigma}^*` indexed by `\sum_I \Lambda^*` and strong extensionality of
  `\mathrm{pr}_2^{\Lambda^*}` (; note that `main.tex:2343` has a minor
  index-label slip writing `\mathbf{I}`-family where lines `2338-2342` and `2351-2352` index
  over `\sum_{i \in I} \lambda_0(i)`).
- `realShiftGlobalFamily`: a concrete non-constant global family of metric spaces over
  `(\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})`.

## Source correspondence

-  (`main.tex:2136-2228`): `GlobalIneqFamily`, `GlobalComplSepFamily`,
  `GlobalIneqFamily.sigma`, `GlobalIneqFamily.pi`, `GlobalIneqFamily.const`,
  `GlobalIneqFamily.const_sigma_ne_iff_prod`, `GlobalIneqFamily.two`,
  `GlobalComplSepFamily.const`, `GlobalComplSepFamily.two`.
-  (`main.tex:2236-2296`): `GlobalComplSepFamily.sigmaHatUnion`,
  `GlobalComplSepFamily.sigma_ne_iff_inducedNe_sigmaHatUnion`, `GlobalComplSepFamily.sigma`.
-  (`main.tex:2315-2326`): `GlobalIneqFamily.IsStronglyExtensionalPi`,
  `GlobalIneqFamily.not_rel_of_ne_map_pi`, `GlobalIneqFamily.isStronglyExtensionalPi_const_iff`.
-  (`main.tex:2335-2365`): `GlobalIneqFamily.sigmaPullback` (`(i)`),
  `GlobalIneqFamily.pr₂Pi`, `GlobalIneqFamily.pr₂Pi_isStronglyExtensional` (`(ii)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Definition : global families -/

/-- A global `\mathbf{I}`-family of sets with an inequality
`\mathbf{\Lambda}^* := (\lambda_0, \lambda_1^*)`, with transport
maps defined for every `(i, j) ∈ I × I`. -/
@[ext]
structure GlobalIneqFamily (I : IneqSet.{u}) : Type (max u (v + 1)) where
  /-- Fiber assignment `\lambda_0 : I \rightsquigarrow \mathbb{V}_0^{\neq}`. -/
  fiber : I → IneqSet.{v}
  /-- Global transport maps `\lambda_{ij}^* ∈ \mathbb{F}^{\neq}(\lambda_0(i), \lambda_0(j))`. -/
  map : ∀ i j : I, StrongExtFun (fiber i) (fiber j)
  /-- Condition `(a)`: `\lambda_{ii}^* = \mathrm{id}_{\lambda_0(i)}`. -/
  map_refl' : ∀ (i : I) (x : fiber i), map i i x ≈ x
  /-- Condition `(b)`: `\lambda_{jk}^* ∘ \lambda_{ij}^* = \lambda_{ik}^*` whenever `i =_I j` and
  `k ∈ I` is arbitrary (`main.tex:2147-2149`). -/
  map_trans' : ∀ ⦃i j : I⦄ (k : I), i ≈ j → ∀ x : fiber i,
    map j k (map i j x) ≈ map i k x

namespace GlobalIneqFamily

section Core

variable {I : IneqSet.{u}} (Λ : GlobalIneqFamily.{u, v} I)

lemma map_refl (i : I) (x : Λ.fiber i) : Λ.map i i x ≈ x :=
  Λ.map_refl' i x

lemma map_trans {i j : I} (k : I) (hij : i ≈ j) (x : Λ.fiber i) :
    Λ.map j k (Λ.map i j x) ≈ Λ.map i k x :=
  Λ.map_trans' k hij x

/-- Restriction of a global `\mathbf{I}`-family `\mathbf{\Lambda}^*` to the diagonal `D(I)`. -/
def toIneqFamily : IneqFamily.{u, v} I where
  fiber := Λ.fiber
  map _ _ _ := Λ.map _ _
  map_refl' i _ x := Λ.map_refl i x
  map_trans' _ _ k hij _ _ x := Λ.map_trans k hij x

/-- Canonical equality on `\sum_{i \in I} \lambda_0(i)` of a global family:
`(i, x) =_\Sigma (j, y) ↔ i =_I j ∧ \lambda_{ij}^*(x) =_{\lambda_0(j)} y`. -/
def sigmaSetoid : Setoid ((i : I) × Λ.fiber i) where
  r p q := p.1 ≈ q.1 ∧ Λ.map p.1 q.1 p.2 ≈ q.2
  iseqv :=
    ⟨fun p ↦ ⟨Setoid.refl p.1, Λ.map_refl p.1 p.2⟩,
     fun {p _q} hpq ↦ ⟨Setoid.symm hpq.1,
       Setoid.trans ((Λ.map _ p.1).map_rel (Setoid.symm hpq.2))
         (Setoid.trans (Λ.map_trans p.1 hpq.1 p.2) (Λ.map_refl p.1 p.2))⟩,
     fun {p _q r} hpq hqr ↦ ⟨Setoid.trans hpq.1 hqr.1,
       Setoid.trans (Setoid.symm (Λ.map_trans r.1 hpq.1 p.2))
         (Setoid.trans ((Λ.map _ r.1).map_rel hpq.2) hqr.2)⟩⟩

/-- The Sigma-set `\sum_I \mathbf{\Lambda}^*`, with global inequality
`i \neq_I j ∨ \lambda_{ij}^*(x) \neq_{\lambda_0(j)} y`. -/
abbrev sigma : IneqSet.{max u v} where
  toBishopSet := BishopSet.mk ((i : I) × Λ.fiber i) (sigmaSetoid Λ)
  neRel := {pq | I.ne pq.1.1 pq.2.1 ∨
    (Λ.fiber pq.2.1).ne (Λ.map pq.1.1 pq.2.1 pq.1.2) pq.2.2}
  irrefl' p q hpq hne := by
    rcases hne with hi | hxy
    · exact I.irrefl hpq.1 hi
    · exact (Λ.fiber q.1).irrefl hpq.2 hxy

@[simp]
lemma sigma_rel (p q : (i : I) × Λ.fiber i) :
    Λ.sigma.toBishopSet.setoid.r p q ↔ p.1 ≈ q.1 ∧ Λ.map p.1 q.1 p.2 ≈ q.2 := Iff.rfl

@[simp]
lemma sigma_ne (p q : (i : I) × Λ.fiber i) :
    Λ.sigma.ne p q ↔ I.ne p.1 q.1 ∨ (Λ.fiber q.1).ne (Λ.map p.1 q.1 p.2) q.2 := Iff.rfl

/-- First projection `\mathrm{pr}_1^{\Lambda^*} : \sum_I \mathbf{\Lambda}^* → I`. -/
def pr₁ : StrongExtFun Λ.sigma I where
  toBishopFun :=
    { toFun := fun p ↦ p.1
      map_rel' := fun _ _ h ↦ h.1 }
  strongExt' _ _ h := Or.inl h

@[simp]
lemma pr₁_apply (p : Λ.sigma) : Λ.pr₁ p = p.1 := rfl

/-- Second projection `\mathrm{pr}_2^{\Lambda^*}` on `\sum_I \mathbf{\Lambda}^*`. -/
def pr₂ (p : Λ.sigma) : Λ.fiber p.1 := p.2

@[simp]
lemma pr₂_apply (p : Λ.sigma) : Λ.pr₂ p = p.2 := rfl

/-- The Pi-set `\prod_I \mathbf{\Lambda}^*` (`main.tex:2165`). -/
abbrev pi : IneqSet.{max u v} := Λ.toIneqFamily.pi

end Core

/-- The constant global `\mathbf{I}`-family `\mathbf{C}^X` (`main.tex:2172-2175`). -/
def const (I : IneqSet.{u}) (X : IneqSet.{v}) : GlobalIneqFamily.{u, v} I where
  fiber _ := X
  map _ _ := StrongExtFun.id X
  map_refl' _ x := Setoid.refl x
  map_trans' _ _ _ _ x := Setoid.refl x

/-- For the constant global `\mathbf{I}`-family `\mathbf{C}^X`, the Sigma-set inequality
coincides with the product inequality (`main.tex:2174-2175`). -/
lemma const_sigma_ne_iff_prod (I : IneqSet.{u}) (X : IneqSet.{v}) (i j : I) (x y : X) :
    (GlobalIneqFamily.const I X).sigma.ne ⟨i, x⟩ ⟨j, y⟩ ↔ (I.prod X).ne (i, x) (j, y) :=
  Iff.rfl

/-- Transport strongly extensional function along an equality of `IneqSet`s. -/
def ineqSetCastStrongExt {A B : IneqSet.{u}} (h : A = B) : StrongExtFun A B where
  toBishopFun := ComplSepFamily.ineqSetCast h
  strongExt' _ _ hr := by subst h; exact hr

@[simp]
lemma ineqSetCastStrongExt_self {A : IneqSet.{u}} (h : A = A) (x : A) :
    ineqSetCastStrongExt h x = x := rfl

/-- Left branch equality for the two-element fiber `(if b.1 = 0 then X else Y) = X`. -/
lemma twoFiber_eq_zero {X Y : IneqSet.{u}} {b : IneqSet.bool2} (hb : b.1 = 0) :
    (if b.1 = 0 then X else Y) = X := by simp [hb]

/-- Right branch equality for the two-element fiber `(if b.1 = 0 then X else Y) = Y`. -/
lemma twoFiber_eq_one {X Y : IneqSet.{u}} {b : IneqSet.bool2} (hb : b.1 ≠ 0) :
    (if b.1 = 0 then X else Y) = Y := by simp [hb]

/-- The global `\mathbf{2}`-family `\mathbf{\Lambda}^{\mathbb{2}}(\mathbf{X}, \mathbf{Y})`
determined by any two strongly extensional maps `\lambda_{01}^* : X → Y` and
`\lambda_{10}^* : Y → X` (`main.tex:2179-2201`). -/
abbrev two (X Y : IneqSet.{u}) (f01 : StrongExtFun X Y) (f10 : StrongExtFun Y X) :
    GlobalIneqFamily.{0, u} IneqSet.bool2 where
  fiber b := if b.1 = 0 then X else Y
  map i j :=
    if hi : i.1 = 0 then
      if hj : j.1 = 0 then
        ineqSetCastStrongExt (by rw [twoFiber_eq_zero hi, twoFiber_eq_zero hj])
      else
        (ineqSetCastStrongExt (twoFiber_eq_one hj).symm).comp
          (f01.comp (ineqSetCastStrongExt (twoFiber_eq_zero hi)))
    else
      if hj : j.1 = 0 then
        (ineqSetCastStrongExt (twoFiber_eq_zero hj).symm).comp
          (f10.comp (ineqSetCastStrongExt (twoFiber_eq_one hi)))
      else
        ineqSetCastStrongExt (by rw [twoFiber_eq_one hi, twoFiber_eq_one hj])
  map_refl' i x := by
    by_cases hi : i.1 = 0 <;> simp [hi, Setoid.refl]
  map_trans' i j k hij x := by
    have hij' : i.1 = j.1 := hij
    cases Subtype.ext hij'
    by_cases hi : i.1 = 0 <;> by_cases hk : k.1 = 0 <;> simp [hi, hk, Setoid.refl]

end GlobalIneqFamily

/-- A global `(\mathbf{I}; K)`-family of completely separated sets
`\mathbf{S}^* := (\lambda_0, \lambda_1^*; \phi_0, \phi_1^*)`. -/
@[ext]
structure GlobalComplSepFamily (I : ComplSepSet.{u}) : Type (max u (v + 1)) where
  /-- The underlying global `\mathbf{I}`-family of sets with an inequality. -/
  toGlobalIneqFamily : GlobalIneqFamily.{u, v} I.toIneqSet
  /-- Fiber separating function sets `\phi_0(i) := F_i \subseteq \mathbb{F}(\lambda_0(i))`. -/
  sepSet : ∀ i : I, RealFunSet (toGlobalIneqFamily.fiber i).toBishopSet
  /-- Global transport maps `\phi_{ij}^* : F_i → F_j` for all `(i, j) ∈ I × I`. -/
  sepMap : ∀ i j : I,
    BishopFun
      ((sepSet i).asIneqSet (toGlobalIneqFamily.fiber i).toBishopSet IneqSet.real).toBishopSet
      ((sepSet j).asIneqSet (toGlobalIneqFamily.fiber j).toBishopSet IneqSet.real).toBishopSet
  /-- Condition `(a)`: `\neq_{\lambda_0(i)}` equals `\neq_{(\lambda_0(i), F_i)}`. -/
  ne_iff_induced' : ∀ (i : I) (x x' : toGlobalIneqFamily.fiber i),
    (toGlobalIneqFamily.fiber i).ne x x' ↔
      inducedNe (toGlobalIneqFamily.fiber i).toBishopSet (Y := IneqSet.real) (sepSet i) x x'
  /-- Condition `(b)`: `F_i` separates points of `\lambda_0(i)`. -/
  tight_induced' : ∀ (i : I) ⦃x x' : toGlobalIneqFamily.fiber i⦄,
    inducedEq (toGlobalIneqFamily.fiber i).toBishopSet (sepSet i) x x' → x ≈ x'
  /-- Condition `(c)`: `\phi_{ij}^*(f_i) = f_i \circ \lambda_{ji}^*` for every `i, j ∈ I`. -/
  sepMap_eq' : ∀ (i j : I) (f : sepSet i) (y : toGlobalIneqFamily.fiber j),
    (sepMap i j f).1 y = f.1 (toGlobalIneqFamily.map j i y)

namespace GlobalComplSepFamily

section Core

variable {I : ComplSepSet.{u}} (S : GlobalComplSepFamily.{u, v} I)

lemma ne_iff_induced (i : I) (x x' : S.toGlobalIneqFamily.fiber i) :
    (S.toGlobalIneqFamily.fiber i).ne x x' ↔
      inducedNe (S.toGlobalIneqFamily.fiber i).toBishopSet (Y := IneqSet.real)
        (S.sepSet i) x x' :=
  S.ne_iff_induced' i x x'

lemma isSeparating (i : I) : (S.sepSet i).IsSeparating :=
  S.tight_induced' i

lemma sepMap_apply (i j : I) (f : S.sepSet i) (y : S.toGlobalIneqFamily.fiber j) :
    (S.sepMap i j f).1 y = f.1 (S.toGlobalIneqFamily.map j i y) :=
  S.sepMap_eq' i j f y

/-- Underlying non-global `ComplSepFamily` obtained by restricting to `D(I)`. -/
def toComplSepFamily : ComplSepFamily.{u, v} I where
  toIneqFamily := S.toGlobalIneqFamily.toIneqFamily
  sepSet := S.sepSet
  sepMap {_i _j} _ := S.sepMap _i _j
  ne_iff_induced' := S.ne_iff_induced'
  tight_induced' := S.tight_induced'
  sepMap_eq' _ _ _ f y := S.sepMap_apply _ _ f y

/-- Extension of `h ∈ F_j` to `\Phi^h ∈ \prod_{i \in I} F_i` defined by
`\Phi_i^h := h \circ \lambda_{ij}^*` (`main.tex:2258-2285`). -/
def piLift (j : I) (h : S.sepSet j) : S.toComplSepFamily.sepIneqFamily.pi where
  val i := S.sepMap j i h
  property i k hik z := by
    change (S.sepMap j k h).1 z =
      (S.toComplSepFamily.sepIneqFamily.map hik (S.sepMap j i h)).1 z
    have hcomp :
        (S.toComplSepFamily.sepIneqFamily.map hik (S.sepMap j i h)).1 z =
          h.1 (S.toGlobalIneqFamily.map i j (S.toGlobalIneqFamily.map k i z)) := by
      change (S.sepMap i k (S.sepMap j i h)).1 z = _
      rw [S.sepMap_apply i k (S.sepMap j i h) z, S.sepMap_apply j i h]
    rw [S.sepMap_apply j k h z, hcomp]
    exact h.1.map_rel (Setoid.symm (S.toGlobalIneqFamily.map_trans j (Setoid.symm hik) z))

lemma piLift_apply (j : I) (h : S.sepSet j) (i : I) (x : S.toGlobalIneqFamily.fiber i) :
    ((S.piLift j h).1 i).1 x = h.1 (S.toGlobalIneqFamily.map i j x) :=
  S.sepMap_apply j i h x

/-! ### 2. Theorem : Sigma-set of a global family -/

/-- Pullback `\widehat{k}((i, x)) := k(i)` of `k ∈ K` to `\sum_I \lambda_0(i)`. -/
def sigmaBaseHatFun (k : BishopFun I.toIneqSet.toBishopSet BishopSet.real) :
    BishopFun S.toGlobalIneqFamily.sigma.toBishopSet BishopSet.real :=
  k.comp S.toGlobalIneqFamily.pr₁.toBishopFun

@[simp]
lemma sigmaBaseHatFun_apply (k : BishopFun I.toIneqSet.toBishopSet BishopSet.real)
    (p : S.toGlobalIneqFamily.sigma) :
    S.sigmaBaseHatFun k p = k p.1 := rfl

/-- The extensional subset `\widehat{K} := \{\widehat{k} \mid k \in K\}` on
`\sum_I \mathbf{\Lambda}^*`. -/
def sigmaBaseHatSet : RealFunSet S.toGlobalIneqFamily.sigma.toBishopSet :=
  RealFunSet.ofSet {u | ∃ k ∈ I.sepSet, u = S.sigmaBaseHatFun k}

@[simp]
lemma mem_sigmaBaseHatSet
    (u : BishopFun S.toGlobalIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaBaseHatSet ↔ ∃ k ∈ I.sepSet, u = S.sigmaBaseHatFun k := Iff.rfl

/-- Evaluation `\widehat{\Phi}(i, x) := \Phi_i(x)` for `\Phi ∈ \prod_{i \in I} F_i` on
`\sum_I \mathbf{\Lambda}^*`. -/
def sigmaPiHatFun (Φ : S.toComplSepFamily.sepIneqFamily.pi) :
    BishopFun S.toGlobalIneqFamily.sigma.toBishopSet BishopSet.real where
  toFun p := (Φ.1 p.1).1 p.2
  map_rel' {p q} hpq := by
    have hphi : (Φ.1 p.1).1 ≈ (S.sepMap q.1 p.1 (Φ.1 q.1)).1 :=
      Φ.2 (Setoid.symm hpq.1)
    have h1 : (Φ.1 p.1).1 p.2 = (S.sepMap q.1 p.1 (Φ.1 q.1)).1 p.2 := hphi p.2
    have h2 : (S.sepMap q.1 p.1 (Φ.1 q.1)).1 p.2 =
        (Φ.1 q.1).1 (S.toGlobalIneqFamily.map p.1 q.1 p.2) :=
      S.sepMap_apply q.1 p.1 (Φ.1 q.1) p.2
    have h3 : (Φ.1 q.1).1 (S.toGlobalIneqFamily.map p.1 q.1 p.2) = (Φ.1 q.1).1 q.2 :=
      (Φ.1 q.1).1.map_rel hpq.2
    exact h1.trans (h2.trans h3)

@[simp]
lemma sigmaPiHatFun_apply (Φ : S.toComplSepFamily.sepIneqFamily.pi)
    (p : S.toGlobalIneqFamily.sigma) :
    S.sigmaPiHatFun Φ p = (Φ.1 p.1).1 p.2 := rfl

/-- The extensional subset `\widehat{H} := \{\widehat{\Phi} \mid \Phi ∈ \prod_{i \in I} F_i\}`
on `\sum_I \mathbf{\Lambda}^*`. -/
def sigmaPiHatSet : RealFunSet S.toGlobalIneqFamily.sigma.toBishopSet :=
  RealFunSet.ofSet {u | ∃ Φ : S.toComplSepFamily.sepIneqFamily.pi, u = S.sigmaPiHatFun Φ}

@[simp]
lemma mem_sigmaPiHatSet
    (u : BishopFun S.toGlobalIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaPiHatSet ↔ ∃ Φ : S.toComplSepFamily.sepIneqFamily.pi, u = S.sigmaPiHatFun Φ :=
  Iff.rfl

/-- Union `\widehat{K} \cup \widehat{H}` on `\sum_I \mathbf{\Lambda}^*`. -/
def sigmaHatUnion : RealFunSet S.toGlobalIneqFamily.sigma.toBishopSet :=
  S.sigmaBaseHatSet.union S.sigmaPiHatSet

@[simp]
lemma mem_sigmaHatUnion
    (u : BishopFun S.toGlobalIneqFamily.sigma.toBishopSet BishopSet.real) :
    u ∈ S.sigmaHatUnion ↔ u ∈ S.sigmaBaseHatSet ∨ u ∈ S.sigmaPiHatSet := Iff.rfl

/-- Theorem  (equivalence of inequalities):
`(i, x) \neq_{\sum_I \mathbf{\Lambda}^*} (j, y) ↔ (i, x) \neq_{\widehat{K} \cup \widehat{H}} (j, y)`
for any global `(\mathbf{I}; K)`-family `\mathbf{S}^*` over a completely separated
`(\mathbf{I}; K)`. -/
theorem sigma_ne_iff_inducedNe_sigmaHatUnion (p q : S.toGlobalIneqFamily.sigma) :
    S.toGlobalIneqFamily.sigma.ne p q ↔
      inducedNe S.toGlobalIneqFamily.sigma.toBishopSet (Y := IneqSet.real)
        S.sigmaHatUnion p q := by
  constructor
  · rintro (hij | hxy)
    · rcases (I.ne_iff_induced p.1 q.1).mp hij with ⟨k, hk, hne_k⟩
      exact ⟨S.sigmaBaseHatFun k, Or.inl ⟨k, hk, rfl⟩, hne_k⟩
    · rcases (S.ne_iff_induced q.1 (S.toGlobalIneqFamily.map p.1 q.1 p.2) q.2).mp hxy with
        ⟨h, hh, hne_h⟩
      let Φ := S.piLift q.1 ⟨h, hh⟩
      refine ⟨S.sigmaPiHatFun Φ, Or.inr ⟨Φ, rfl⟩, ?_⟩
      let a : ℝ := (Φ.1 p.1).1 p.2
      let b : ℝ := (Φ.1 q.1).1 q.2
      change |a - b| > 0
      dsimp only [a, b]
      rw [S.piLift_apply q.1 ⟨h, hh⟩ p.1 p.2, S.piLift_apply q.1 ⟨h, hh⟩ q.1 q.2]
      have hrefl : h (S.toGlobalIneqFamily.map q.1 q.1 q.2) = h q.2 :=
        h.map_rel (S.toGlobalIneqFamily.map_refl q.1 q.2)
      rw [hrefl]
      exact hne_h
  · rintro ⟨u, hu, hne_u⟩
    rcases hu with ⟨k, hk, rfl⟩ | ⟨Φ, rfl⟩
    · exact Or.inl ((I.ne_iff_induced p.1 q.1).mpr ⟨k, hk, hne_u⟩)
    · classical
      by_cases hij : p.1 ≈ q.1
      · refine Or.inr ((S.ne_iff_induced q.1 _ q.2).mpr ⟨(Φ.1 q.1).1, (Φ.1 q.1).2, ?_⟩)
        have hphi : (Φ.1 p.1).1 ≈ (S.sepMap q.1 p.1 (Φ.1 q.1)).1 :=
          Φ.2 (Setoid.symm hij)
        have hval : (Φ.1 p.1).1 p.2 = (Φ.1 q.1).1 (S.toGlobalIneqFamily.map p.1 q.1 p.2) :=
          (hphi p.2).trans (S.sepMap_apply q.1 p.1 (Φ.1 q.1) p.2)
        let a : ℝ := (Φ.1 q.1).1 (S.toGlobalIneqFamily.map p.1 q.1 p.2)
        let b : ℝ := (Φ.1 q.1).1 q.2
        change |a - b| > 0
        dsimp only [a, b]
        rw [← hval]
        exact hne_u
      · refine Or.inl ?_
        by_contra hnot
        exact hij (I.isTight hnot)

/-- Theorem : `\sum_I \mathbf{S}^* := (\sum_I \lambda_0(i),
=_\Sigma, \neq_\Sigma; \widehat{K} \cup \widehat{H})` belongs to `\mathbf{SetComplSep}`. -/
def sigma : ComplSepSet.{max u v} where
  toIneqSet := S.toGlobalIneqFamily.sigma
  sepSet := S.sigmaHatUnion
  ne_iff_induced' := S.sigma_ne_iff_inducedNe_sigmaHatUnion
  tight_induced' p q heq := by
    have hij : p.1 ≈ q.1 :=
      I.isSeparating fun k hk ↦ heq (S.sigmaBaseHatFun k) (Or.inl ⟨k, hk, rfl⟩)
    refine ⟨hij, S.isSeparating q.1 fun h hh ↦ ?_⟩
    let Φ := S.piLift q.1 ⟨h, hh⟩
    have hpi := heq (S.sigmaPiHatFun Φ) (Or.inr ⟨Φ, rfl⟩)
    change (Φ.1 p.1).1 p.2 = (Φ.1 q.1).1 q.2 at hpi
    rw [S.piLift_apply q.1 ⟨h, hh⟩ p.1 p.2, S.piLift_apply q.1 ⟨h, hh⟩ q.1 q.2] at hpi
    have hrefl : h (S.toGlobalIneqFamily.map q.1 q.1 q.2) = h q.2 :=
      h.map_rel (S.toGlobalIneqFamily.map_refl q.1 q.2)
    rw [hrefl] at hpi
    exact hpi

end Core

/-- The constant global `(\mathbf{I}; K)`-family of `(\mathbf{X}; F)` (`main.tex:2176-2178`). -/
def const (I : ComplSepSet.{u}) (X : ComplSepSet.{v}) : GlobalComplSepFamily.{u, v} I where
  toGlobalIneqFamily := GlobalIneqFamily.const I.toIneqSet X.toIneqSet
  sepSet _ := X.sepSet
  sepMap _ _ := BishopFun.id _
  ne_iff_induced' _ := X.ne_iff_induced
  tight_induced' _ := X.isSeparating
  sepMap_eq' _ _ _ _ := rfl

private lemma ineqSetCast_ne_iff {A B : IneqSet.{u}} (h : A = B) (x x' : A) :
    B.ne (ComplSepFamily.ineqSetCast h x) (ComplSepFamily.ineqSetCast h x') ↔ A.ne x x' := by
  subst h; rfl

private lemma ineqSetCast_rel_iff {A B : IneqSet.{u}} (h : A = B) (x x' : A) :
    ComplSepFamily.ineqSetCast h x ≈ ComplSepFamily.ineqSetCast h x' ↔ x ≈ x' := by
  subst h; rfl

/-- Separating subset on the `b`-fiber of the global `2`-indexed family. -/
def globalTwoSepSet (X Y : ComplSepSet.{u}) (b : ComplSepSet.bool2) :
    RealFunSet (if b.1 = 0 then X.toIneqSet else Y.toIneqSet).toBishopSet :=
  if hb : b.1 = 0 then
    RealFunSet.ofSet {f | ∃ g ∈ X.sepSet,
      f = g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_zero hb))}
  else
    RealFunSet.ofSet {f | ∃ g ∈ Y.sepSet,
      f = g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_one hb))}

private lemma mem_globalTwoSepSet_of_zero {X Y : ComplSepSet.{u}}
    {b : ComplSepSet.bool2} (hb : b.1 = 0)
    (f : BishopFun (if b.1 = 0 then X.toIneqSet else Y.toIneqSet).toBishopSet BishopSet.real) :
    f ∈ globalTwoSepSet X Y b ↔
      ∃ g ∈ X.sepSet,
        f = g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_zero hb)) := by
  simp [globalTwoSepSet, hb]

private lemma mem_globalTwoSepSet_of_one {X Y : ComplSepSet.{u}}
    {b : ComplSepSet.bool2} (hb : b.1 ≠ 0)
    (f : BishopFun (if b.1 = 0 then X.toIneqSet else Y.toIneqSet).toBishopSet BishopSet.real) :
    f ∈ globalTwoSepSet X Y b ↔
      ∃ g ∈ Y.sepSet,
        f = g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_one hb)) := by
  simp [globalTwoSepSet, hb]

/-- The global `(\mathbf{2}; \mathbb{F}(\mathbb{2}))`-family of `(\mathbf{X}; F)` and
`(\mathbf{Y}; G)` determined by two affine maps `f01 : X → Y` and `f10 : Y → X`
(`main.tex:2202-2228`). -/
def two (X Y : ComplSepSet.{u}) (f01 : AffineFun X Y) (f10 : AffineFun Y X) :
    GlobalComplSepFamily.{0, u} ComplSepSet.bool2 where
  toGlobalIneqFamily := GlobalIneqFamily.two X.toIneqSet Y.toIneqSet
    f01.toStrongExtFun f10.toStrongExtFun
  sepSet := globalTwoSepSet X Y
  sepMap i j :=
    { toFun := fun f ↦
        ⟨f.1.comp ((GlobalIneqFamily.two X.toIneqSet Y.toIneqSet
          f01.toStrongExtFun f10.toStrongExtFun).map j i).toBishopFun,
         by
           rcases i with ⟨_, rfl | rfl⟩ <;> rcases j with ⟨_, rfl | rfl⟩
           · rcases (mem_globalTwoSepSet_of_zero rfl f.1).mp f.2 with ⟨g, hg, hfg⟩
             exact (mem_globalTwoSepSet_of_zero rfl _).mpr
               ⟨g, hg, DFunLike.ext _ _ fun z ↦ DFunLike.congr_fun hfg z⟩
           · rcases (mem_globalTwoSepSet_of_zero rfl f.1).mp f.2 with ⟨g, hg, hfg⟩
             exact (mem_globalTwoSepSet_of_one (by decide) _).mpr
               ⟨g.comp f10.toBishopFun, f10.affine hg,
                 DFunLike.ext _ _ fun z ↦ DFunLike.congr_fun hfg (f10 z)⟩
           · rcases (mem_globalTwoSepSet_of_one (by decide) f.1).mp f.2 with ⟨g, hg, hfg⟩
             exact (mem_globalTwoSepSet_of_zero rfl _).mpr
               ⟨g.comp f01.toBishopFun, f01.affine hg,
                 DFunLike.ext _ _ fun z ↦ DFunLike.congr_fun hfg (f01 z)⟩
           · rcases (mem_globalTwoSepSet_of_one (by decide) f.1).mp f.2 with ⟨g, hg, hfg⟩
             exact (mem_globalTwoSepSet_of_one (by decide) _).mpr
               ⟨g, hg, DFunLike.ext _ _ fun z ↦ DFunLike.congr_fun hfg z⟩⟩
      map_rel' _ _ hrel y := hrel _ }
  ne_iff_induced' b x x' := by
    by_cases hb : b.1 = 0
    · constructor
      · intro hne
        have hneX := (ineqSetCast_ne_iff (GlobalIneqFamily.twoFiber_eq_zero hb) x x').mpr hne
        rcases (X.ne_iff_induced _ _).mp hneX with ⟨g, hg, hne_g⟩
        exact ⟨g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_zero hb)),
          (mem_globalTwoSepSet_of_zero hb _).mpr ⟨g, hg, rfl⟩, hne_g⟩
      · rintro ⟨f, hf, hne_f⟩
        rcases (mem_globalTwoSepSet_of_zero hb f).mp hf with ⟨g, hg, rfl⟩
        exact (ineqSetCast_ne_iff (GlobalIneqFamily.twoFiber_eq_zero hb) x x').mp
          ((X.ne_iff_induced _ _).mpr ⟨g, hg, hne_f⟩)
    · constructor
      · intro hne
        have hneY := (ineqSetCast_ne_iff (GlobalIneqFamily.twoFiber_eq_one hb) x x').mpr hne
        rcases (Y.ne_iff_induced _ _).mp hneY with ⟨g, hg, hne_g⟩
        exact ⟨g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_one hb)),
          (mem_globalTwoSepSet_of_one hb _).mpr ⟨g, hg, rfl⟩, hne_g⟩
      · rintro ⟨f, hf, hne_f⟩
        rcases (mem_globalTwoSepSet_of_one hb f).mp hf with ⟨g, hg, rfl⟩
        exact (ineqSetCast_ne_iff (GlobalIneqFamily.twoFiber_eq_one hb) x x').mp
          ((Y.ne_iff_induced _ _).mpr ⟨g, hg, hne_f⟩)
  tight_induced' b x x' heq := by
    by_cases hb : b.1 = 0
    · refine (ineqSetCast_rel_iff (GlobalIneqFamily.twoFiber_eq_zero hb) x x').mp
        (X.isSeparating fun g hg ↦ ?_)
      exact heq (g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_zero hb)))
        ((mem_globalTwoSepSet_of_zero hb _).mpr ⟨g, hg, rfl⟩)
    · refine (ineqSetCast_rel_iff (GlobalIneqFamily.twoFiber_eq_one hb) x x').mp
        (Y.isSeparating fun g hg ↦ ?_)
      exact heq (g.comp (ComplSepFamily.ineqSetCast (GlobalIneqFamily.twoFiber_eq_one hb)))
        ((mem_globalTwoSepSet_of_one hb _).mpr ⟨g, hg, rfl⟩)
  sepMap_eq' _ _ _ _ := rfl

end GlobalComplSepFamily

/-! ### 3. Definition  and Corollary  -/

namespace GlobalIneqFamily

section StrongExtDep

variable {I : IneqSet.{u}} (Λ : GlobalIneqFamily.{u, v} I)

/-- Strong extensionality of a dependent function `\Phi ∈ \prod_I \mathbf{\Lambda}^*`:
`\lambda_{ij}^*(\Phi_i) \neq_{\lambda_0(j)} \Phi_j → i \neq_I j`. -/
def IsStronglyExtensionalPi (Φ : Λ.pi) : Prop :=
  ∀ i j : I, (Λ.fiber j).ne (Λ.map i j (Φ.1 i)) (Φ.1 j) → I.ne i j

@[simp]
lemma isStronglyExtensionalPi_iff (Φ : Λ.pi) :
    Λ.IsStronglyExtensionalPi Φ ↔
      ∀ i j : I, (Λ.fiber j).ne (Λ.map i j (Φ.1 i)) (Φ.1 j) → I.ne i j := Iff.rfl

/-- Observation `main.tex:2323-2324`: if `\lambda_{ij}^*(\Phi_i) \neq_{\lambda_0(j)} \Phi_j`,
then `\neg (i =_I j)`. -/
lemma not_rel_of_ne_map_pi (Φ : Λ.pi) {i j : I}
    (hne : (Λ.fiber j).ne (Λ.map i j (Φ.1 i)) (Φ.1 j)) : ¬ (i ≈ j) :=
  fun hij ↦ (Λ.fiber j).irrefl (Setoid.symm (Φ.2 hij)) hne

/-- Corollary `(i)`: the pullback global family `\mathbf{\Sigma}^*` indexed
by `\sum_I \mathbf{\Lambda}^*` with fibers `\sigma_0(i, x) := \lambda_0(i)` and transport
`\sigma_{(i,x),(j,y)}^* := \lambda_{ij}^*`. -/
def sigmaPullback : GlobalIneqFamily.{max u v, v} Λ.sigma where
  fiber p := Λ.fiber p.1
  map p q := Λ.map p.1 q.1
  map_refl' p x := Λ.map_refl p.1 x
  map_trans' _ _ r hpq x := Λ.map_trans r.1 hpq.1 x

/-- The second projection `\mathrm{pr}_2^{\Lambda^*}` packaged as an element of
`\prod_{(i, x) \in \sum_I \lambda_0(i)} \sigma_0(i, x)` (`(ii)`). -/
def pr₂Pi : Λ.sigmaPullback.pi where
  val p := p.2
  property _ _ hpq := Setoid.symm hpq.2

@[simp]
lemma pr₂Pi_apply (p : Λ.sigma) : Λ.pr₂Pi.1 p = p.2 := rfl

/-- Corollary `(ii)`: the second projection `\mathrm{pr}_2^{\Lambda^*}` is a
strongly extensional dependent function over `\mathbf{\Sigma}^*`. -/
theorem pr₂Pi_isStronglyExtensional :
    Λ.sigmaPullback.IsStronglyExtensionalPi Λ.pr₂Pi :=
  fun _ _ hne ↦ Or.inr hne

end StrongExtDep

/-- Strong extensionality of a dependent function in `\prod_I \mathbf{C}^X` over a constant
global family coincides with ordinary strong extensionality of the underlying map `I → X`
(`main.tex:2325-2326`). -/
lemma isStronglyExtensionalPi_const_iff {I : IneqSet.{u}} {X : IneqSet.{v}}
    (Φ : (GlobalIneqFamily.const I X).pi) :
    (GlobalIneqFamily.const I X).IsStronglyExtensionalPi Φ ↔
      IsStronglyExtensional (X := I) (Y := X) ⟨Φ.1, fun _ _ h ↦ Setoid.symm (Φ.2 h)⟩ :=
  ⟨fun h _ _ hne ↦ h _ _ hne, fun h _ _ hne ↦ h hne⟩

end GlobalIneqFamily

/-! ### 4. Concrete non-constant intended-domain witness over `(ℝ; {id_ℝ})` -/

/-- A concrete non-constant global family of completely separated metric spaces over
`ComplSepSet.real`, with fibers `ComplSepSet.ofMetric ℝ` and shift transport
`\lambda_{rs}^*(x) = x + (s - r)`. -/
def realShiftGlobalFamily : GlobalComplSepFamily.{0, 0} ComplSepSet.real where
  toGlobalIneqFamily :=
    { fiber _ := IneqSet.ofMetric ℝ
      map (r s : ℝ) :=
        { toBishopFun :=
            { toFun := fun x ↦ x + (s - r)
              map_rel' := fun x y hxy ↦ by
                change dist x y = 0 at hxy
                change dist (x + (s - r)) (y + (s - r)) = 0
                simp [Real.dist_eq, add_sub_add_right_eq_sub, show |x - y| = 0 from hxy] }
          strongExt' := fun x y hxy ↦ by
            change dist (x + (s - r)) (y + (s - r)) > 0 at hxy
            change dist x y > 0
            simpa [Real.dist_eq, add_sub_add_right_eq_sub] using hxy }
      map_refl' (r : ℝ) x := by change dist (x + (r - r)) x = 0; simp
      map_trans' := fun {r s} t hrs x ↦ by
        let r' : ℝ := r
        let s' : ℝ := s
        let t' : ℝ := t
        have hrs' : r' = s' := hrs
        change dist (x + (s' - r') + (t' - s')) (x + (t' - r')) = 0
        rw [hrs']
        simp }
  sepSet _ := RealFunSet.distSet ℝ
  sepMap r s :=
    let r' : ℝ := r
    let s' : ℝ := s
    { toFun := fun g ↦
        ⟨{ toFun := fun x ↦ g.1 (x + (r' - s'))
           map_rel' := fun x y hxy ↦ by
             apply g.1.map_rel
             change dist x y = 0 at hxy
             change dist (x + (r' - s')) (y + (r' - s')) = 0
             have h0 : |x - y| = 0 := by simpa [Real.dist_eq] using hxy
             simpa [Real.dist_eq, add_sub_add_right_eq_sub] using h0 },
         by
           rcases g.2 with ⟨z, hz⟩
           refine ⟨z - (r' - s'), fun x ↦ ?_⟩
           change g.1 (x + (r' - s')) = dist (z - (r' - s')) x
           rw [hz (x + (r' - s')), Real.dist_eq, Real.dist_eq]
           have hring : z - (x + (r' - s')) = z - (r' - s') - x := by ring
           rw [hring]⟩
      map_rel' _ _ h x := h _ }
  ne_iff_induced' _ := RealFunSet.distSet_hasInducedIneq ℝ
  tight_induced' _ := RealFunSet.distSet_isSeparating ℝ
  sepMap_eq' _ _ _ _ := rfl

/-- Concrete witness of  and `(v)`: the Sigma-set of
`realShiftGlobalFamily` carries a completely separated apartness inequality. -/
theorem realShiftGlobalFamily_sigma_isApartness :
    realShiftGlobalFamily.sigma.toIneqSet.IsApartness :=
  realShiftGlobalFamily.sigma.isApartness

end Papers.arxiv_2208_07826
