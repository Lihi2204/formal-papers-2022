module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Kötters, Stefan E. Schmidt, "Orbital
   Semilattices", arXiv:2206.07790 (v1), https://arxiv.org/abs/2206.07790v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Hom.Lattice
public import Papers.arxiv_2206_07790.PartialTrans

/-!
# Axiomatic Definition of Orbital Semilattices and Homomorphisms

Formalization of Section 3.1 ("Axiomatic Definition") of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), together with homomorphisms of orbital
semilattices.

An orbital semilattice is a bounded meet-semilattice `(V, ⊓, ⊥, ⊤)` equipped with a right
semigroup action `rmul : V → NamedTuple ℕ → V` of the semigroup of finite partial
transformations on variables, diagonal elements `diag x y : V`, and a domain map
`dom : V → Set ℕ`, satisfying axioms (A1)–(A13).

## Main declarations

* `OrbitalSemilattice`: typeclass axiomatizing orbital semilattices (axioms (A1)–(A13)).
* `OrbitalSemilattice.domFinset`: the finite domain of a nonzero element as a `Finset ℕ`.
* `OrbitalHom`: structure-preserving homomorphisms between orbital semilattices, with bridges to
  `InfHom` and `BoundedOrderHom`.

## Source correspondence

* `arxiv.tex` Section 3.1 (Definition "Orbital Semilattice", `\label{axone0}`–`\label{axdom0}`):
  `OrbitalSemilattice`.
* `arxiv.tex` Section 5.1 & Section 6.2 (Representation Theorem):
  `OrbitalHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

open NamedTuple

/-- An orbital semilattice (`arxiv.tex`, Section 3.1): a bounded meet-semilattice `(V, ⊓, ⊥, ⊤)`
equipped with a right action `rmul` of finite partial transformations `NamedTuple ℕ`, diagonals
`diag x y`, and a domain map `dom : V → Set ℕ` satisfying axioms (A1)–(A13).

In axioms (A6) and (A8), the partial identities $\pi_{\mathrm{dom}(u) \setminus \{y\}}$ and
$\pi_{\mathrm{dom}(u)}$ are finite partial transformations whenever $\mathrm{dom}(u)$ is finite
(which by (A12) and (A13) holds if and only if $u \neq \bot$); this is stated cleanly via a
`Finset ℕ` equal to `dom u`. -/
class OrbitalSemilattice (V : Type*) extends SemilatticeInf V, BoundedOrder V where
  /-- Right multiplication $u \cdot \lambda$ by a finite partial transformation. -/
  rmul : V → NamedTuple ℕ → V
  /-- Diagonal element $d_{xy}$ for variables `x, y : ℕ`. -/
  diag : ℕ → ℕ → V
  /-- Domain $\mathrm{dom}(u) \subseteq \mathbb{N}$ of an element `u : V`. -/
  dom : V → Set ℕ
  /-- Axiom (A1): $u \neq 0 \Rightarrow u \cdot \pi_\emptyset = 1$. -/
  rmul_empty : ∀ {u : V}, u ≠ ⊥ → rmul u (partialId ∅) = ⊤
  /-- Axiom (A2): $0 \cdot \lambda = 0$. -/
  bot_rmul : ∀ (f : NamedTuple ℕ), rmul ⊥ f = ⊥
  /-- Axiom (A3): $\mathrm{dom}(u) \subseteq Y \Rightarrow (u \wedge v) \cdot \pi_Y =
  u \wedge (v \cdot \pi_Y)$. -/
  inf_rmul_partialId : ∀ {u v : V} {Y : Finset ℕ},
    dom u ⊆ (Y : Set ℕ) → rmul (u ⊓ v) (partialId Y) = u ⊓ rmul v (partialId Y)
  /-- Axiom (A4): $u \leq u \cdot \pi_Y$. -/
  le_rmul_partialId : ∀ (u : V) (Y : Finset ℕ), u ≤ rmul u (partialId Y)
  /-- Axiom (A5): $u \leq v \Rightarrow u \cdot \lambda \leq v \cdot \lambda$. -/
  rmul_mono : ∀ {u v : V} (f : NamedTuple ℕ), u ≤ v → rmul u f ≤ rmul v f
  /-- Axiom (A6): $(0 \neq u \leq d_{xy} \land x \neq y) \Rightarrow
  u = (u \cdot \pi_{\mathrm{dom}(u) \setminus \{y\}}) \wedge d_{xy}$. -/
  eq_rmul_erase_inf_diag : ∀ {u : V} {x y : ℕ} {Y : Finset ℕ},
    u ≠ ⊥ → u ≤ diag x y → x ≠ y → (Y : Set ℕ) = dom u →
    u = rmul u (partialId (Y.erase y)) ⊓ diag x y
  /-- Axiom (A7): $(u \cdot \lambda) \cdot \mu = u \cdot (\lambda \circ \mu)$. -/
  rmul_comp : ∀ (u : V) (f g : NamedTuple ℕ), rmul (rmul u f) g = rmul u (f.comp g)
  /-- Axiom (A8): $u \cdot \pi_{\mathrm{dom}(u)} = u$ (for finite `dom u`). -/
  rmul_partialId_dom : ∀ {u : V} {Y : Finset ℕ},
    (Y : Set ℕ) = dom u → rmul u (partialId Y) = u
  /-- Axiom (A9): $d_{xx} \neq 0$. -/
  diag_self_ne_bot : ∀ (x : ℕ), diag x x ≠ ⊥
  /-- Axiom (A10): $d_{xy} = d_{xx} \cdot \tfrac{xx}{xy}$. -/
  diag_eq_rmul : ∀ (x y : ℕ), diag x y = rmul (diag x x) (constPair x y)
  /-- Axiom (A11): $u \neq 0 \Rightarrow \mathrm{dom}(u \cdot \lambda) =
  \lambda^{-1}(\mathrm{dom}(u))$. -/
  dom_rmul : ∀ {u : V} (f : NamedTuple ℕ), u ≠ ⊥ → dom (rmul u f) = f.preimage (dom u)
  /-- Axiom (A12): $u \neq 0 \Rightarrow \mathrm{dom}(u)$ is finite. -/
  dom_finite : ∀ {u : V}, u ≠ ⊥ → (dom u).Finite
  /-- Axiom (A13): $\mathrm{dom}(u) = \{x \in \mathbb{N} \mid u \leq d_{xx}\}$. -/
  dom_eq : ∀ (u : V), dom u = {x : ℕ | u ≤ diag x x}

namespace OrbitalSemilattice

variable {V : Type*} [OrbitalSemilattice V]

/-- The finite domain of a nonzero element `u : V` as a `Finset ℕ`. -/
noncomputable def domFinset (u : V) (hu : u ≠ ⊥) : Finset ℕ :=
  (dom_finite hu).toFinset

@[simp]
theorem coe_domFinset (u : V) (hu : u ≠ ⊥) : (domFinset u hu : Set ℕ) = dom u :=
  (dom_finite hu).coe_toFinset

@[simp]
theorem mem_domFinset (u : V) (hu : u ≠ ⊥) (x : ℕ) : x ∈ domFinset u hu ↔ x ∈ dom u :=
  (dom_finite hu).mem_toFinset

theorem mem_dom_iff {u : V} {x : ℕ} : x ∈ dom u ↔ u ≤ diag x x := by
  rw [dom_eq]
  rfl

theorem rmul_partialId_domFinset {u : V} (hu : u ≠ ⊥) :
    rmul u (partialId (domFinset u hu)) = u :=
  rmul_partialId_dom (coe_domFinset u hu)

theorem rmul_ne_bot {u : V} (hu : u ≠ ⊥) (f : NamedTuple ℕ) : rmul u f ≠ ⊥ := by
  intro hbot
  have hdom : dom (rmul u f) = f.preimage (dom u) := dom_rmul f hu
  rw [hbot] at hdom
  have hfin : (dom (⊥ : V)).Finite := hdom ▸ f.preimage_finite (dom u)
  have huniv : dom (⊥ : V) = Set.univ := by
    rw [dom_eq]
    ext x
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

end OrbitalSemilattice

/-- A homomorphism of orbital semilattices preserving the infimum, bottom, top, right
multiplication, diagonals, and domain function. -/
@[ext]
structure OrbitalHom (V W : Type*) [OrbitalSemilattice V] [OrbitalSemilattice W] where
  /-- The underlying function `V → W`. -/
  toFun : V → W
  /-- Preservation of the infimum. -/
  map_inf' : ∀ u v, toFun (u ⊓ v) = toFun u ⊓ toFun v
  /-- Preservation of the bottom element. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of the top element. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of right multiplication by finite partial transformations. -/
  map_rmul' : ∀ u f, toFun (OrbitalSemilattice.rmul u f) = OrbitalSemilattice.rmul (toFun u) f
  /-- Preservation of diagonal elements. -/
  map_diag' : ∀ x y, toFun (OrbitalSemilattice.diag x y) = OrbitalSemilattice.diag x y
  /-- Preservation of the domain function. -/
  map_dom' : ∀ u, OrbitalSemilattice.dom (toFun u) = OrbitalSemilattice.dom u

namespace OrbitalHom

section

variable {V W : Type*} [OrbitalSemilattice V] [OrbitalSemilattice W]

instance instFunLike : FunLike (OrbitalHom V W) V W where
  coe := OrbitalHom.toFun
  coe_injective _ _ h := OrbitalHom.ext h

@[simp]
theorem coe_mk (f : V → W) (hinf hbot htop hrmul hdiag hdom) :
    ⇑(OrbitalHom.mk f hinf hbot htop hrmul hdiag hdom) = f := by
  rfl

@[simp]
theorem map_inf (φ : OrbitalHom V W) (u v : V) : φ (u ⊓ v) = φ u ⊓ φ v :=
  φ.map_inf' u v

@[simp]
theorem map_bot (φ : OrbitalHom V W) : φ ⊥ = ⊥ :=
  φ.map_bot'

@[simp]
theorem map_top (φ : OrbitalHom V W) : φ ⊤ = ⊤ :=
  φ.map_top'

@[simp]
theorem map_rmul (φ : OrbitalHom V W) (u : V) (f : NamedTuple ℕ) :
    φ (OrbitalSemilattice.rmul u f) = OrbitalSemilattice.rmul (φ u) f :=
  φ.map_rmul' u f

@[simp]
theorem map_diag (φ : OrbitalHom V W) (x y : ℕ) :
    φ (OrbitalSemilattice.diag x y) = OrbitalSemilattice.diag x y :=
  φ.map_diag' x y

@[simp]
theorem map_dom (φ : OrbitalHom V W) (u : V) :
    OrbitalSemilattice.dom (φ u) = OrbitalSemilattice.dom u :=
  φ.map_dom' u

theorem map_mono (φ : OrbitalHom V W) {u v : V} (h : u ≤ v) : φ u ≤ φ v := by
  rw [← inf_eq_left] at h ⊢
  rw [← φ.map_inf, h]

/-- Underlying meet-semilattice homomorphism `InfHom V W`. -/
def toInfHom (φ : OrbitalHom V W) : InfHom V W where
  toFun := φ
  map_inf' := φ.map_inf

@[simp]
theorem toInfHom_apply (φ : OrbitalHom V W) (u : V) : φ.toInfHom u = φ u := by
  rfl

/-- Underlying bounded order homomorphism `BoundedOrderHom V W`. -/
def toBoundedOrderHom (φ : OrbitalHom V W) : BoundedOrderHom V W where
  toFun := φ
  monotone' _ _ h := φ.map_mono h
  map_top' := φ.map_top
  map_bot' := φ.map_bot

@[simp]
theorem toBoundedOrderHom_apply (φ : OrbitalHom V W) (u : V) :
    φ.toBoundedOrderHom u = φ u := by
  rfl

end

/-- Identity homomorphism on an orbital semilattice. -/
def id (V : Type*) [OrbitalSemilattice V] : OrbitalHom V V where
  toFun := _root_.id
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  map_rmul' _ _ := rfl
  map_diag' _ _ := rfl
  map_dom' _ := rfl

@[simp]
theorem id_apply {V : Type*} [OrbitalSemilattice V] (u : V) : OrbitalHom.id V u = u := by
  rfl

/-- Composition of orbital semilattice homomorphisms. -/
def comp {V W U : Type*} [OrbitalSemilattice V] [OrbitalSemilattice W] [OrbitalSemilattice U]
    (ψ : OrbitalHom W U) (φ : OrbitalHom V W) : OrbitalHom V U where
  toFun u := ψ (φ u)
  map_inf' u v := by simp
  map_bot' := by simp
  map_top' := by simp
  map_rmul' u f := by simp
  map_diag' x y := by simp
  map_dom' u := by simp

@[simp]
theorem comp_apply {V W U : Type*} [OrbitalSemilattice V] [OrbitalSemilattice W]
    [OrbitalSemilattice U] (ψ : OrbitalHom W U) (φ : OrbitalHom V W) (u : V) :
    ψ.comp φ u = ψ (φ u) := by
  rfl

end OrbitalHom

end Papers.arxiv_2206_07790
