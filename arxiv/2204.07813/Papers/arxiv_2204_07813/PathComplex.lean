module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Muranov, A. Szczepkowska, V. Vershinin,
   "Homology of weighted path complexes and directed hypergraphs", arXiv:2204.07813,
   https://arxiv.org/abs/2204.07813. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Equiv.Defs
public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Path Complexes, Weighted Path Complexes, and Weighted Digraphs

This module formalizes Section 2 (through Proposition 2.3 and the functor `\mathfrak{D}^w`) of
Muranov, Szczepkowska, and Vershinin (`arXiv:2204.07813`):

1. **Path complexes and cylinders**: elementary `n`-paths `ElemPath V n`, path complexes
   `PathComplex V`, morphisms `PathComplex.Hom`, isomorphisms `PathComplex.Iso`, the cylinder path
   complex `PathComplex.cylinder` (`\Pi^\uparrow`) with inclusions `inlHom` and `inrHom`, and
   one-step path-complex homotopy.
2. **Weighted path complexes**:
   `WeightedPathComplex V R`, weighted morphisms `WeightedPathComplex.Hom`, isomorphisms
   `WeightedPathComplex.Iso`, weighted cylinder `WeightedPathComplex.cylinder`, weighted one-step
   homotopy `WeightedOneStepHomotopic`, weighted homotopy `WeightedHomotopic`, and
   `weightedOneStepHomotopic_of_oneStepHomotopic`.
3. **Weighted digraphs and `\mathfrak{D}^w`**: `WeightedDigraph V R` on canonical `Digraph V`
   and the functor `WeightedDigraph.toWeightedPathComplex` (`\mathfrak{D}^w`).

## Main declarations

- `Papers.arxiv_2204_07813.ElemPath`
- `Papers.arxiv_2204_07813.PathComplex`, `Papers.arxiv_2204_07813.PathComplex.Hom`,
  `Papers.arxiv_2204_07813.PathComplex.Iso`, `Papers.arxiv_2204_07813.PathComplex.cylinder`
- `Papers.arxiv_2204_07813.WeightedPathComplex`,
  `Papers.arxiv_2204_07813.WeightedPathComplex.Hom`,
  `Papers.arxiv_2204_07813.WeightedPathComplex.Iso`,
  `Papers.arxiv_2204_07813.WeightedPathComplex.cylinder`
- `Papers.arxiv_2204_07813.WeightedOneStepHomotopic`,
  `Papers.arxiv_2204_07813.WeightedHomotopic`,
  `Papers.arxiv_2204_07813.weightedOneStepHomotopic_of_oneStepHomotopic`
- `Papers.arxiv_2204_07813.WeightedDigraph`,
  `Papers.arxiv_2204_07813.WeightedDigraph.toWeightedPathComplex`

## Source correspondence

-  (`main.tex`, Section 2): path complexes,
  morphisms, cylinder `\Pi^\uparrow`, and inclusions `i_\bullet, j_\bullet`.
- : `WeightedPathComplex`, `WeightedPathComplex.Hom`.
- : `WeightedOneStepHomotopic`, `WeightedHomotopic`.
- : `weightedOneStepHomotopic_of_oneStepHomotopic`.
-  (weighted digraphs): `WeightedDigraph`, `WeightedDigraph.toWeightedPathComplex`.
-/

@[expose] public section

namespace Papers.arxiv_2204_07813

section PathComplexes

/-- An elementary path of length `n` on a vertex type `V`, represented as a sequence
`(i_0, ..., i_n)` indexed by `Fin (n + 1)`. -/
abbrev ElemPath (V : Type*) (n : ℕ) : Type _ :=
  Fin (n + 1) → V

/-- Transport an elementary path along a vertex map `f : V → W`. -/
def mapElemPath {V W : Type*} (f : V → W) {n : ℕ} (p : ElemPath V n) : ElemPath W n :=
  f ∘ p

@[simp]
lemma mapElemPath_apply {V W : Type*} (f : V → W) {n : ℕ} (p : ElemPath V n) (j : Fin (n + 1)) :
    mapElemPath f p j = f (p j) :=
  rfl

@[simp]
lemma mapElemPath_id {V : Type*} {n : ℕ} (p : ElemPath V n) :
    mapElemPath id p = p :=
  rfl

@[simp]
lemma mapElemPath_comp {U V W : Type*} (g : V → W) (f : U → V) {n : ℕ} (p : ElemPath U n) :
    mapElemPath g (mapElemPath f p) = mapElemPath (g ∘ f) p :=
  rfl

/-- A path complex `\Pi = (V, P)` consists of a vertex type `V` and a family of sets of
elementary paths `paths n` of length `n` containing all singleton paths and closed under front
(`Fin.init`) and back (`Fin.tail`) truncations. -/
@[ext]
structure PathComplex (V : Type*) where
  /-- The set of elementary paths of length `n`. -/
  paths : ∀ n : ℕ, Set (ElemPath V n)
  /-- Every one-element sequence `(v)` lies in `paths 0`. -/
  singleton_mem : ∀ v : V, (fun _ : Fin 1 ↦ v) ∈ paths 0
  /-- If `(i_0 ... i_{n+1}) ∈ P`, then `(i_0 ... i_n) ∈ P`. -/
  init_mem : ∀ {n : ℕ} {p : ElemPath V (n + 1)}, p ∈ paths (n + 1) → Fin.init p ∈ paths n
  /-- If `(i_0 ... i_{n+1}) ∈ P`, then `(i_1 ... i_{n+1}) ∈ P`. -/
  tail_mem : ∀ {n : ℕ} {p : ElemPath V (n + 1)}, p ∈ paths (n + 1) → Fin.tail p ∈ paths n

namespace PathComplex

/-- The complete path complex `\Pi_V = (V, P_V)` containing all elementary paths on `V`. -/
def complete (V : Type*) : PathComplex V where
  paths _ := Set.univ
  singleton_mem _ := trivial
  init_mem _ := trivial
  tail_mem _ := trivial

@[simp]
lemma mem_complete_paths {V : Type*} {n : ℕ} (p : ElemPath V n) :
    p ∈ (complete V).paths n :=
  trivial

/-- A morphism of path complexes `f : (V, P) → (W, Q)` is a vertex map `f_V : V → W` sending
every elementary path in `P` to an elementary path in `Q`. -/
@[ext]
structure Hom {V W : Type*} (P : PathComplex V) (Q : PathComplex W) where
  /-- The underlying map on vertices. -/
  toFun : V → W
  /-- Elementary paths in `P` map to elementary paths in `Q`. -/
  map_path : ∀ {n : ℕ} {p : ElemPath V n}, p ∈ P.paths n → mapElemPath toFun p ∈ Q.paths n

instance {V W : Type*} {P : PathComplex V} {Q : PathComplex W} :
    CoeFun (Hom P Q) (fun _ ↦ V → W) where
  coe := Hom.toFun

/-- The identity morphism on a path complex. -/
def Hom.id {V : Type*} (P : PathComplex V) : Hom P P where
  toFun := _root_.id
  map_path hp := hp

@[simp]
lemma Hom.id_apply {V : Type*} (P : PathComplex V) (v : V) :
    Hom.id P v = v :=
  rfl

/-- Composition of morphisms of path complexes. -/
def Hom.comp {U V W : Type*} {P : PathComplex U} {Q : PathComplex V} {S : PathComplex W}
    (g : Hom Q S) (f : Hom P Q) : Hom P S where
  toFun := g.toFun ∘ f.toFun
  map_path hp := g.map_path (f.map_path hp)

@[simp]
lemma Hom.comp_apply {U V W : Type*} {P : PathComplex U} {Q : PathComplex V} {S : PathComplex W}
    (g : Hom Q S) (f : Hom P Q) (u : U) :
    (g.comp f) u = g (f u) :=
  rfl

@[simp]
lemma Hom.comp_id {V W : Type*} {P : PathComplex V} {Q : PathComplex W} (f : Hom P Q) :
    f.comp (Hom.id P) = f := by
  ext; rfl

@[simp]
lemma Hom.id_comp {V W : Type*} {P : PathComplex V} {Q : PathComplex W} (f : Hom P Q) :
    (Hom.id Q).comp f = f := by
  ext; rfl

lemma Hom.comp_assoc {T U V W : Type*} {P₁ : PathComplex T} {P₂ : PathComplex U}
    {P₃ : PathComplex V} {P₄ : PathComplex W}
    (h : Hom P₃ P₄) (g : Hom P₂ P₃) (f : Hom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext; rfl

/-- An isomorphism of path complexes `P ≃ Q`. -/
structure Iso {V W : Type*} (P : PathComplex V) (Q : PathComplex W) where
  /-- Forward morphism. -/
  hom : Hom P Q
  /-- Inverse morphism. -/
  inv : Hom Q P
  /-- Left inverse identity. -/
  inv_comp_hom : inv.comp hom = Hom.id P
  /-- Right inverse identity. -/
  hom_comp_inv : hom.comp inv = Hom.id Q

/-- The underlying bijection on vertices of an isomorphism of path complexes. -/
def Iso.toEquiv {V W : Type*} {P : PathComplex V} {Q : PathComplex W} (e : Iso P Q) : V ≃ W where
  toFun := e.hom
  invFun := e.inv
  left_inv v := congrArg (fun φ ↦ φ.toFun v) e.inv_comp_hom
  right_inv w := congrArg (fun φ ↦ φ.toFun w) e.hom_comp_inv

/-- The cylinder bridge path `q^\#_k = (i_0 ... i_k i'_k i'_{k+1} ... i'_n)` in `V ⊕ V`
associated to a path `q = (i_0 ... i_n)` of length `n` and an index `k : Fin (n + 1)`. -/
def cylBridge {V : Type*} {n : ℕ} (p : ElemPath V n) (k : Fin (n + 1)) :
    ElemPath (V ⊕ V) (n + 1) :=
  fun j ↦
    if h : j.val ≤ k.val then
      Sum.inl (p ⟨j.val, Nat.lt_of_le_of_lt h k.isLt⟩)
    else
      Sum.inr (p ⟨j.val - 1, by omega⟩)

lemma cylBridge_of_le {V : Type*} {n : ℕ} (p : ElemPath V n) (k : Fin (n + 1))
    {j : Fin (n + 2)} (hj : j.val ≤ k.val) :
    cylBridge p k j = Sum.inl (p ⟨j.val, Nat.lt_of_le_of_lt hj k.isLt⟩) := by
  simp [cylBridge, hj]

lemma cylBridge_of_gt {V : Type*} {n : ℕ} (p : ElemPath V n) (k : Fin (n + 1))
    {j : Fin (n + 2)} (hj : k.val < j.val) :
    cylBridge p k j = Sum.inr (p ⟨j.val - 1, by omega⟩) := by
  simp [cylBridge, Nat.not_le_of_gt hj]

lemma init_cylBridge_last {V : Type*} {n : ℕ} (p : ElemPath V n) :
    Fin.init (cylBridge p (Fin.last n)) = mapElemPath Sum.inl p := by
  ext j
  simp only [Fin.init, mapElemPath_apply]
  rw [cylBridge_of_le p (Fin.last n) (by dsimp [Fin.last]; omega)]
  rfl

lemma init_cylBridge_castSucc {V : Type*} {m : ℕ} (p : ElemPath V (m + 1))
    (k : Fin (m + 1)) :
    Fin.init (cylBridge p k.castSucc) = cylBridge (Fin.init p) k := by
  ext j
  simp only [Fin.init]
  by_cases hj : j.val ≤ k.val
  · rw [cylBridge_of_le p k.castSucc (by dsimp; omega), cylBridge_of_le (Fin.init p) k hj]
    rfl
  · rw [cylBridge_of_gt p k.castSucc (by dsimp; omega), cylBridge_of_gt (Fin.init p) k (by omega)]
    rfl

lemma tail_cylBridge_zero {V : Type*} {n : ℕ} (p : ElemPath V n) :
    Fin.tail (cylBridge p 0) = mapElemPath Sum.inr p := by
  ext j
  simp only [Fin.tail, mapElemPath_apply]
  rw [cylBridge_of_gt p 0 (by simp)]
  rfl

lemma tail_cylBridge_succ {V : Type*} {m : ℕ} (p : ElemPath V (m + 1))
    (k : Fin (m + 1)) :
    Fin.tail (cylBridge p k.succ) = cylBridge (Fin.tail p) k := by
  ext j
  simp only [Fin.tail]
  by_cases hj : j.val ≤ k.val
  · rw [cylBridge_of_le p k.succ (by dsimp; omega), cylBridge_of_le (Fin.tail p) k hj]
    rfl
  · rw [cylBridge_of_gt p k.succ (by dsimp; omega), cylBridge_of_gt (Fin.tail p) k (by omega)]
    simp only [Sum.inr.injEq]
    congr 1
    ext
    dsimp
    omega

/-- The set `P^\uparrow = P \cup P' \cup P^\#` of elementary paths of length `n` in the
cylinder path complex `\Pi^\uparrow`. -/
def cylinderPaths {V : Type*} (P : PathComplex V) (n : ℕ) : Set (ElemPath (V ⊕ V) n) :=
  { q |
    (∃ p ∈ P.paths n, q = mapElemPath Sum.inl p) ∨
    (∃ p ∈ P.paths n, q = mapElemPath Sum.inr p) ∨
    (∃ (m : ℕ) (p : ElemPath V m) (k : Fin (m + 1)),
      p ∈ P.paths m ∧ ∃ h : m + 1 = n, ∀ j : Fin (n + 1),
        q j = cylBridge p k ⟨j.val, by omega⟩) }

lemma inl_mem_cylinderPaths {V : Type*} (P : PathComplex V) {n : ℕ} {p : ElemPath V n}
    (hp : p ∈ P.paths n) :
    mapElemPath Sum.inl p ∈ cylinderPaths P n :=
  Or.inl ⟨p, hp, rfl⟩

lemma inr_mem_cylinderPaths {V : Type*} (P : PathComplex V) {n : ℕ} {p : ElemPath V n}
    (hp : p ∈ P.paths n) :
    mapElemPath Sum.inr p ∈ cylinderPaths P n :=
  Or.inr (Or.inl ⟨p, hp, rfl⟩)

lemma cylBridge_mem_cylinderPaths {V : Type*} (P : PathComplex V) {m : ℕ} {p : ElemPath V m}
    (hp : p ∈ P.paths m) (k : Fin (m + 1)) :
    cylBridge p k ∈ cylinderPaths P (m + 1) :=
  Or.inr (Or.inr ⟨m, p, k, hp, rfl, fun _ ↦ rfl⟩)

lemma init_cylinderPaths {V : Type*} (P : PathComplex V) {n : ℕ}
    {q : ElemPath (V ⊕ V) (n + 1)} (hq : q ∈ cylinderPaths P (n + 1)) :
    Fin.init q ∈ cylinderPaths P n := by
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
  · exact inl_mem_cylinderPaths P (P.init_mem hp)
  · exact inr_mem_cylinderPaths P (P.init_mem hp)
  · have hm' : m = n := Nat.succ.inj hm
    subst hm'
    have hq_eq : q = cylBridge p k := funext hq
    subst hq_eq
    refine Fin.lastCases ?_ ?_ k
    · rw [init_cylBridge_last]
      exact inl_mem_cylinderPaths P hp
    · intro k'
      rcases m with _ | m
      · exact Fin.elim0 k'
      · rw [init_cylBridge_castSucc]
        exact cylBridge_mem_cylinderPaths P (P.init_mem hp) k'

lemma tail_cylinderPaths {V : Type*} (P : PathComplex V) {n : ℕ}
    {q : ElemPath (V ⊕ V) (n + 1)} (hq : q ∈ cylinderPaths P (n + 1)) :
    Fin.tail q ∈ cylinderPaths P n := by
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
  · exact inl_mem_cylinderPaths P (P.tail_mem hp)
  · exact inr_mem_cylinderPaths P (P.tail_mem hp)
  · have hm' : m = n := Nat.succ.inj hm
    subst hm'
    have hq_eq : q = cylBridge p k := funext hq
    subst hq_eq
    refine Fin.cases ?_ ?_ k
    · rw [tail_cylBridge_zero]
      exact inr_mem_cylinderPaths P hp
    · intro k'
      rcases m with _ | m
      · exact Fin.elim0 k'
      · rw [tail_cylBridge_succ]
        exact cylBridge_mem_cylinderPaths P (P.tail_mem hp) k'

/-- The cylinder path complex `\Pi^\uparrow = (V \oplus V, P^\uparrow)`. -/
def cylinder {V : Type*} (P : PathComplex V) : PathComplex (V ⊕ V) where
  paths := cylinderPaths P
  singleton_mem v := by
    cases v with
    | inl x => exact inl_mem_cylinderPaths P (P.singleton_mem x)
    | inr x => exact inr_mem_cylinderPaths P (P.singleton_mem x)
  init_mem := init_cylinderPaths P
  tail_mem := tail_cylinderPaths P

/-- The bottom inclusion `i_\bullet : \Pi \to \Pi^\uparrow` sending `v \mapsto \mathrm{inl}\,v`. -/
def inlHom {V : Type*} (P : PathComplex V) : Hom P P.cylinder where
  toFun := Sum.inl
  map_path hp := inl_mem_cylinderPaths P hp

/-- The top inclusion `j_\bullet : \Pi \to \Pi^\uparrow` sending `v \mapsto \mathrm{inr}\,v`. -/
def inrHom {V : Type*} (P : PathComplex V) : Hom P P.cylinder where
  toFun := Sum.inr
  map_path hp := inr_mem_cylinderPaths P hp

/-- Two morphisms `f, g : \Pi \to \Sigma` of path complexes are one-step homotopic if there
exists a morphism `F : \Pi^\uparrow \to \Sigma` with `F \circ i_\bullet = f` and
`F \circ j_\bullet = g`. -/
def OneStepHomotopic {V W : Type*} {P : PathComplex V} {Q : PathComplex W}
    (f g : Hom P Q) : Prop :=
  ∃ F : Hom P.cylinder Q, F.comp P.inlHom = f ∧ F.comp P.inrHom = g

end PathComplex

/-! ### Weighted path complexes (Definitions 2.1–2.2 and Proposition 2.3) -/

/-- A weighted path complex `\Pi^\delta = (V, P, \delta_V)` over a commutative ring `R`. -/
@[ext]
structure WeightedPathComplex (V R : Type*) [CommRing R] extends PathComplex V where
  /-- The vertex weight function `\delta_V : V \to R`. -/
  weight : V → R

namespace WeightedPathComplex

/-- A weighted morphism `f^\delta : (V, P, \delta_V) \to (W, S, \delta_W)` is a morphism of
path complexes satisfying `\delta_W(f_V(v)) = \delta_V(v)` for all `v \in V`. -/
@[ext]
structure Hom {V W R : Type*} [CommRing R]
    (P : WeightedPathComplex V R) (Q : WeightedPathComplex W R)
    extends PathComplex.Hom P.toPathComplex Q.toPathComplex where
  /-- Preservation of vertex weights. -/
  weight_comp : ∀ v : V, Q.weight (toFun v) = P.weight v

instance {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R} :
    CoeFun (Hom P Q) (fun _ ↦ V → W) where
  coe f := f.toFun

/-- Identity weighted morphism. -/
def Hom.id {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) : Hom P P where
  toHom := PathComplex.Hom.id P.toPathComplex
  weight_comp _ := rfl

@[simp]
lemma Hom.id_apply {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) (v : V) :
    Hom.id P v = v :=
  rfl

/-- Composition of weighted morphisms. -/
def Hom.comp {U V W R : Type*} [CommRing R]
    {P : WeightedPathComplex U R} {Q : WeightedPathComplex V R} {S : WeightedPathComplex W R}
    (g : Hom Q S) (f : Hom P Q) : Hom P S where
  toHom := g.toHom.comp f.toHom
  weight_comp u := by
    change S.weight (g (f u)) = P.weight u
    rw [g.weight_comp, f.weight_comp]

@[simp]
lemma Hom.comp_apply {U V W R : Type*} [CommRing R]
    {P : WeightedPathComplex U R} {Q : WeightedPathComplex V R} {S : WeightedPathComplex W R}
    (g : Hom Q S) (f : Hom P Q) (u : U) :
    (g.comp f) u = g (f u) :=
  rfl

@[simp]
lemma Hom.comp_id {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R} (f : Hom P Q) :
    f.comp (Hom.id P) = f := by
  ext; rfl

@[simp]
lemma Hom.id_comp {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R} (f : Hom P Q) :
    (Hom.id Q).comp f = f := by
  ext; rfl

lemma Hom.comp_assoc {T U V W R : Type*} [CommRing R]
    {P₁ : WeightedPathComplex T R} {P₂ : WeightedPathComplex U R}
    {P₃ : WeightedPathComplex V R} {P₄ : WeightedPathComplex W R}
    (h : Hom P₃ P₄) (g : Hom P₂ P₃) (f : Hom P₁ P₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext; rfl

/-- An isomorphism of weighted path complexes `P ≃ Q`. -/
structure Iso {V W R : Type*} [CommRing R]
    (P : WeightedPathComplex V R) (Q : WeightedPathComplex W R) where
  /-- Forward weighted morphism. -/
  hom : Hom P Q
  /-- Inverse weighted morphism. -/
  inv : Hom Q P
  /-- Left inverse identity. -/
  inv_comp_hom : inv.comp hom = Hom.id P
  /-- Right inverse identity. -/
  hom_comp_inv : hom.comp inv = Hom.id Q

/-- The underlying isomorphism of path complexes of a weighted isomorphism. -/
def Iso.toPathComplexIso {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R} (e : Iso P Q) :
    PathComplex.Iso P.toPathComplex Q.toPathComplex where
  hom := e.hom.toHom
  inv := e.inv.toHom
  inv_comp_hom := congrArg Hom.toHom e.inv_comp_hom
  hom_comp_inv := congrArg Hom.toHom e.hom_comp_inv

/-- The cylinder weighted path complex `{\Pi^\uparrow}^\delta` with weight function
`\delta_{V \oplus V}(\mathrm{inl}\,v) = \delta_{V \oplus V}(\mathrm{inr}\,v) = \delta_V(v)`. -/
def cylinder {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) :
    WeightedPathComplex (V ⊕ V) R where
  toPathComplex := P.toPathComplex.cylinder
  weight := Sum.elim P.weight P.weight

@[simp]
lemma cylinder_weight_inl {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) (v : V) :
    P.cylinder.weight (Sum.inl v) = P.weight v :=
  rfl

@[simp]
lemma cylinder_weight_inr {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) (v : V) :
    P.cylinder.weight (Sum.inr v) = P.weight v :=
  rfl

/-- Bottom weighted inclusion `i_\bullet : \Pi^\delta \to {\Pi^\uparrow}^\delta`. -/
def inlHom {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) :
    Hom P P.cylinder where
  toHom := P.toPathComplex.inlHom
  weight_comp _ := rfl

/-- Top weighted inclusion `j_\bullet : \Pi^\delta \to {\Pi^\uparrow}^\delta`. -/
def inrHom {V R : Type*} [CommRing R] (P : WeightedPathComplex V R) :
    Hom P P.cylinder where
  toHom := P.toPathComplex.inrHom
  weight_comp _ := rfl

end WeightedPathComplex

/-- Definition 2.2(i): weighted morphisms `f^\delta, g^\delta` are weighted
one-step homotopic if there exists a weighted morphism `F : {\Pi^\uparrow}^\delta \to \Sigma^\delta`
such that `F \circ i_\bullet = f^\delta` and `F \circ j_\bullet = g^\delta`. -/
def WeightedOneStepHomotopic {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    (f g : WeightedPathComplex.Hom P Q) : Prop :=
  ∃ F : WeightedPathComplex.Hom P.cylinder Q, F.comp P.inlHom = f ∧ F.comp P.inrHom = g

/-- Definition 2.2(ii): weighted morphisms `f^\delta, g^\delta` are weighted
homotopic if they are connected by a finite chain of weighted one-step homotopies. -/
def WeightedHomotopic {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    (f g : WeightedPathComplex.Hom P Q) : Prop :=
  Relation.EqvGen WeightedOneStepHomotopic f g

lemma WeightedOneStepHomotopic.weightedHomotopic {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    {f g : WeightedPathComplex.Hom P Q} (h : WeightedOneStepHomotopic f g) :
    WeightedHomotopic f g :=
  Relation.EqvGen.rel _ _ h

lemma weightedHomotopic_equivalence {V W R : Type*} [CommRing R]
    (P : WeightedPathComplex V R) (Q : WeightedPathComplex W R) :
    Equivalence (WeightedHomotopic (P := P) (Q := Q)) where
  refl := Relation.EqvGen.refl
  symm := Relation.EqvGen.symm _ _
  trans := Relation.EqvGen.trans _ _ _

/-- Proposition 2.3: if two weighted morphisms `f^\delta, g^\delta :
\Pi^\delta \to \Sigma^\delta` are one-step homotopic as morphisms of underlying path complexes,
then they are weighted one-step homotopic. -/
theorem weightedOneStepHomotopic_of_oneStepHomotopic {V W R : Type*} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    {f g : WeightedPathComplex.Hom P Q}
    (h : PathComplex.OneStepHomotopic f.toHom g.toHom) :
    WeightedOneStepHomotopic f g := by
  rcases h with ⟨F, hF0, hF1⟩
  refine ⟨⟨F, ?_⟩, ?_, ?_⟩
  · intro x
    cases x with
    | inl v =>
      have hv : F (Sum.inl v) = f v := congrArg (fun φ ↦ φ.toFun v) hF0
      rw [hv, f.weight_comp]
      rfl
    | inr v =>
      have hv : F (Sum.inr v) = g v := congrArg (fun φ ↦ φ.toFun v) hF1
      rw [hv, g.weight_comp]
      rfl
  · ext v
    exact congrArg (fun φ ↦ φ.toFun v) hF0
  · ext v
    exact congrArg (fun φ ↦ φ.toFun v) hF1

/-! ### Weighted digraphs and the functor `\mathfrak{D}^w` -/

/-- A loopless weighted digraph `G^\delta = (V_G, E_G, \delta_{V_G})` over `R`. -/
@[ext]
structure WeightedDigraph (V R : Type*) [CommRing R] where
  /-- The underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- Absence of self-loops. -/
  loopless : digraph.IsLoopless
  /-- The vertex weight function `\delta_{V_G} : V \to R`. -/
  weight : V → R

namespace WeightedDigraph

/-- A morphism of weighted digraphs `f^\delta : G^\delta \to H^\delta` is a digraph morphism
preserving vertex weights. -/
@[ext]
structure Hom {V W R : Type*} [CommRing R]
    (G : WeightedDigraph V R) (H : WeightedDigraph W R) where
  /-- Underlying map on vertices. -/
  toFun : V → W
  /-- Preservation of directed edges. -/
  map_adj : ∀ {u v : V}, G.digraph.Adj u v → H.digraph.Adj (toFun u) (toFun v)
  /-- Preservation of vertex weights. -/
  weight_comp : ∀ v : V, H.weight (toFun v) = G.weight v

instance {V W R : Type*} [CommRing R]
    {G : WeightedDigraph V R} {H : WeightedDigraph W R} :
    CoeFun (Hom G H) (fun _ ↦ V → W) where
  coe f := f.toFun

/-- Identity morphism of weighted digraphs. -/
def Hom.id {V R : Type*} [CommRing R] (G : WeightedDigraph V R) : Hom G G where
  toFun := _root_.id
  map_adj h := h
  weight_comp _ := rfl

/-- Composition of morphisms of weighted digraphs. -/
def Hom.comp {U V W R : Type*} [CommRing R]
    {G : WeightedDigraph U R} {H : WeightedDigraph V R} {K : WeightedDigraph W R}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun := g.toFun ∘ f.toFun
  map_adj h := g.map_adj (f.map_adj h)
  weight_comp u := by
    change K.weight (g (f u)) = G.weight u
    rw [g.weight_comp, f.weight_comp]

/-- The functor `\mathfrak{D}^w` on objects: sends a loopless weighted digraph `G^\delta` to
the weighted path complex `(V_G, P_G, \delta_{V_G})` whose paths are directed walks in `G`. -/
def toWeightedPathComplex {V R : Type*} [CommRing R] (G : WeightedDigraph V R) :
    WeightedPathComplex V R where
  paths n := { p | ∀ k : Fin n, G.digraph.Adj (p k.castSucc) (p k.succ) }
  singleton_mem _ k := Fin.elim0 k
  init_mem {n p} hp k := by
    simpa [Fin.init] using hp k.castSucc
  tail_mem {n p} hp k := by
    simpa [Fin.tail] using hp k.succ
  weight := G.weight

@[simp]
lemma mem_toWeightedPathComplex_paths {V R : Type*} [CommRing R] (G : WeightedDigraph V R)
    {n : ℕ} (p : ElemPath V n) :
    p ∈ (G.toWeightedPathComplex).paths n ↔
      ∀ k : Fin n, G.digraph.Adj (p k.castSucc) (p k.succ) :=
  Iff.rfl

/-- The functor `\mathfrak{D}^w` on morphisms. -/
def Hom.mapWeightedPathComplex {V W R : Type*} [CommRing R]
    {G : WeightedDigraph V R} {H : WeightedDigraph W R} (f : Hom G H) :
    WeightedPathComplex.Hom G.toWeightedPathComplex H.toWeightedPathComplex where
  toFun := f.toFun
  map_path {_ _} hp k := f.map_adj (hp k)
  weight_comp := f.weight_comp

end WeightedDigraph

end PathComplexes

end Papers.arxiv_2204_07813
