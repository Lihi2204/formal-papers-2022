module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.UpperLower.Principal

/-!
# Posets, Galois Connections, Constructible Functions, and Rota's Galois Connection Theorem

This module formalizes Sections 2 and 3 of Gülen and McCleary, *Galois Connections in Persistent
Homology* (`arXiv:2201.06650`), under standard Lean axioms:

- **Posets, upsets, downsets, and interval posets**: the recurring four-element poset
  `DiamondYPoset`, principal upsets/downsets and the downset lattice embedding,
  the product-order interval poset `ProdInterval P` ($\bar P$), its underlying equivalence with the
  reverse-containment interval poset `(NonemptyInterval P)ᵒᵈ` ($\hat P$), the diagonal predicate
  `ProdInterval.IsDiag`, and extended nonnegative real arithmetic on `ℝ≥0∞`.
- **Galois connections and Galois insertions**: uniqueness via extremal formulas, ceiling/floor
  adjunctions on `ℤ ↪ ℝ`, extension of Galois connections and insertions to `ProdInterval`,
  composition of Galois connections and insertions, and the order isomorphism between closed and
  coclosed images.
- **Möbius inversion and constructible functions**: finitely supported zeta sums `zetaSum`,
  `IsMoebiusInversion` and its uniqueness on arbitrary (possibly infinite) posets, canonical
  `moebiusInv` ($\partial_P$) and its incidence-algebra formula on finite posets, pushforward
  `pushforward` ($f_\sharp$) and pullback `pullback` ($f^\sharp$), constructible functions, and
  existence/formula for Möbius inversions of
  constructible functions.
- **Rota's Galois connection theorem**: operator formulation $\partial_Q \circ g^\sharp =
  f_\sharp \circ \partial_P$, equivalence with Rota's classical Möbius fiber
  identity, and extension to constructible functions on arbitrary posets.

## Main declarations

- `Papers.arxiv_2201_06650.DiamondYPoset`
- `Papers.arxiv_2201_06650.ProdInterval`
- `Papers.arxiv_2201_06650.ProdInterval.galoisConnection`
- `Papers.arxiv_2201_06650.ProdInterval.galoisInsertion`
- `Papers.arxiv_2201_06650.zetaSum`, `Papers.arxiv_2201_06650.IsMoebiusInversion`,
  `Papers.arxiv_2201_06650.moebiusInv`
- `Papers.arxiv_2201_06650.pushforward`, `Papers.arxiv_2201_06650.pullback`
- `Papers.arxiv_2201_06650.IsSConstructibleFun`, `Papers.arxiv_2201_06650.IsConstructibleFun`
- `Papers.arxiv_2201_06650.moebiusInv_constructible_eq`
- `Papers.arxiv_2201_06650.moebiusInv_pullback_eq_pushforward`
- `Papers.arxiv_2201_06650.rota_galois_connection_iff_fiber_sum`
- `Papers.arxiv_2201_06650.moebiusInv_pullback_constructible`

## Source correspondence

- `main.tex` (`arXiv:2201.06650`):
  - Section 2.1 (`main.tex:218–272`, ): `DiamondYPoset`,
    `lowerSetIicOrderEmbedding`, `ProdInterval`, `ProdInterval.equivDualNonemptyInterval`,
    `ennreal_add_top`, `ennreal_mul_top`.
  - Section 2.2 (`main.tex:292–349`, ):
    `isGreatest_of_galoisConnection`, `isLeast_of_galoisConnection`,
    `galoisConnection_ceil_intCast`, `galoisConnection_intCast_floor`,
    `ProdInterval.galoisConnection`, `ProdInterval.galoisInsertion`,
    `galoisConnection_comp`, `galoisInsertion_comp`, `rangeOrderIso_of_galoisConnection`.
  - Section 2.3–2.4 (`main.tex:361–428`, ,
    ): `zetaSum`, `IsMoebiusInversion`,
    `IsMoebiusInversion.unique`, `isMoebiusInversion_moebiusInv_of_finite`,
    `moebiusInv_apply_eq_sum_mu`, `moebiusInv`, `pushforward`, `pullback`,
    `IsSConstructibleFun`, `IsConstructibleFun`, `isMoebiusInversion_pushforward_moebiusInv`,
    `moebiusInv_constructible_eq`.
  - Section 3 (`main.tex:443–503`, , ,
    ): `moebiusInv_pullback_eq_pushforward`,
    `rota_galois_connection_iff_fiber_sum`, `moebiusInv_pullback_constructible`.

## Formalization Notes

- Remark 2.11 (`main.tex:348`, ) writes that for a Galois
  insertion $f : P \leftrightarrows Q : g$, $P \cong \mathrm{im}(f) \subseteq Q$; in fact
  $Q \simeq_o \mathrm{im}(g) \subseteq P$ (`galoisInsertionRangeOrderIso`, refuted for $P$ by
  `erratum_rmk2_11_galoisInsertion_counterexample`).
- Definition 2.14 (`main.tex:407–411`) writes "Galois insertion $\alpha : S \leftrightarrows P :
  \beta$" where Definition 2.7 (`main.tex:295`) defines a Galois insertion by $\alpha \circ \beta =
  \mathrm{id}_P$ (forcing $\alpha : S \to P$ to be surjective, so no infinite poset such as
  $[0,\infty]$ admits one from a finite poset $S$; see `not_exists_galoisInsertion_finite_ennreal`).
  Using `GaloisConnection α β` matches the proof of Theorem 3.1 (`main.tex:450`, "$g^\sharp m$ is
  $P$-constructible" for an arbitrary Galois connection) and Remark 4.2 (`main.tex:520`).
-/

public section

namespace Papers.arxiv_2201_06650

open Finset OrderDual IncidenceAlgebra
open scoped ENNReal

/-! ### 1. Posets, Downsets, and Interval Posets -/

/-- The four-element Y-shaped poset $P = \{a, b, c, d\}$ with $a \le b$, $b \le c$, and $b \le d$
($c$ and $d$ incomparable). -/
inductive DiamondYPoset : Type
  | a : DiamondYPoset
  | b : DiamondYPoset
  | c : DiamondYPoset
  | d : DiamondYPoset
  deriving DecidableEq, Repr

namespace DiamondYPoset

/-- Boolean ordering predicate on `DiamondYPoset`: $a \le b$, $b \le c$, $b \le d$, and reflexive
closure. -/
def leBool : DiamondYPoset → DiamondYPoset → Bool
  | .a, _ => true
  | .b, .b | .b, .c | .b, .d => true
  | .c, .c => true
  | .d, .d => true
  | _, _ => false

/-- Partial order instance on `DiamondYPoset`. -/
instance instPartialOrder : PartialOrder DiamondYPoset where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable `≤` instance on `DiamondYPoset`. -/
instance instDecidableLE : DecidableLE DiamondYPoset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Decidable `<` instance on `DiamondYPoset`. -/
instance instDecidableLT : DecidableLT DiamondYPoset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true ∧ ¬ leBool y x = true))

/-- Finite enumeration of `DiamondYPoset`. -/
instance instFintype : Fintype DiamondYPoset where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> simp

/-- Verification of the defining relations and incomparability of $c$ and $d$ in `DiamondYPoset`. -/
theorem relations_spec :
    (.a : DiamondYPoset) < .b ∧ (.b : DiamondYPoset) < .c ∧ (.b : DiamondYPoset) < .d ∧
      ¬ ((.c : DiamondYPoset) ≤ .d) ∧ ¬ ((.d : DiamondYPoset) ≤ .c) := by
  decide

end DiamondYPoset

/-- Principal downsets embed any poset $P$ order-isomorphically onto its image in the lattice
`LowerSet P` of downsets ordered by inclusion, with meets and joins given by intersections and
unions. -/
@[expose] def lowerSetIicOrderEmbedding (P : Type*) [PartialOrder P] : P ↪o LowerSet P :=
  OrderEmbedding.ofMapLEIff LowerSet.Iic fun a b ↦ by
    rw [← LowerSet.coe_subset_coe, LowerSet.coe_Iic, LowerSet.coe_Iic, Set.Iic_subset_Iic]

@[simp]
theorem lowerSetIicOrderEmbedding_apply {P : Type*} [PartialOrder P] (a : P) :
    lowerSetIicOrderEmbedding P a = LowerSet.Iic a := by
  unfold lowerSetIicOrderEmbedding; rfl

/-- The product-order poset of intervals $\bar P = \{[a, b] \in P \times P \mid a \le b\}$, ordered
componentwise by $[a, b] \le [c, d] \iff a \le c \wedge b \le d$. -/
@[ext]
structure ProdInterval (P : Type*) [LE P] where
  /-- Left endpoint of the interval. -/
  fst : P
  /-- Right endpoint of the interval. -/
  snd : P
  /-- Proof that `fst ≤ snd`. -/
  fst_le_snd : fst ≤ snd

namespace ProdInterval

section LE
variable {P : Type*} [LE P]

instance instDecidableEq [DecidableEq P] : DecidableEq (ProdInterval P) :=
  fun x y ↦ decidable_of_iff (x.fst = y.fst ∧ x.snd = y.snd)
    ⟨fun ⟨h₁, h₂⟩ ↦ ProdInterval.ext h₁ h₂, fun h ↦ ⟨congrArg fst h, congrArg snd h⟩⟩

/-- Componentwise product order on `ProdInterval P`. -/
instance instLE : LE (ProdInterval P) where
  le I J := I.fst ≤ J.fst ∧ I.snd ≤ J.snd

@[simp]
theorem le_iff (I J : ProdInterval P) : I ≤ J ↔ I.fst ≤ J.fst ∧ I.snd ≤ J.snd := Iff.rfl

instance instDecidableLE [DecidableLE P] : DecidableLE (ProdInterval P) :=
  fun I J ↦ inferInstanceAs (Decidable (I.fst ≤ J.fst ∧ I.snd ≤ J.snd))

/-- Underlying-set bijection between the product-order interval poset $\bar P$ (`ProdInterval P`)
and the reverse-containment interval poset $\hat P$ (`(NonemptyInterval P)ᵒᵈ`). -/
def equivDualNonemptyInterval : ProdInterval P ≃ (NonemptyInterval P)ᵒᵈ where
  toFun I := toDual ⟨(I.fst, I.snd), I.fst_le_snd⟩
  invFun J := ⟨(ofDual J).fst, (ofDual J).snd, (ofDual J).fst_le_snd⟩
  left_inv I := by cases I; rfl
  right_inv _ := rfl

@[simp]
theorem equivDualNonemptyInterval_fst (I : ProdInterval P) :
    (ofDual (equivDualNonemptyInterval I)).fst = I.fst := by
  unfold equivDualNonemptyInterval; rfl

@[simp]
theorem equivDualNonemptyInterval_snd (I : ProdInterval P) :
    (ofDual (equivDualNonemptyInterval I)).snd = I.snd := by
  unfold equivDualNonemptyInterval; rfl

@[simp]
theorem equivDualNonemptyInterval_symm_fst (I : (NonemptyInterval P)ᵒᵈ) :
    (equivDualNonemptyInterval.symm I).fst = (ofDual I).fst := by
  unfold equivDualNonemptyInterval; rfl

@[simp]
theorem equivDualNonemptyInterval_symm_snd (I : (NonemptyInterval P)ᵒᵈ) :
    (equivDualNonemptyInterval.symm I).snd = (ofDual I).snd := by
  unfold equivDualNonemptyInterval; rfl

/-- Reverse-containment order characterization on `(NonemptyInterval P)ᵒᵈ` ($\hat P$):
$[a, b] \le_{\hat P} [c, d] \iff a \le c \wedge d \le b$. -/
theorem dualNonemptyInterval_le_iff (I J : ProdInterval P) :
    equivDualNonemptyInterval I ≤ equivDualNonemptyInterval J ↔
      I.fst ≤ J.fst ∧ J.snd ≤ I.snd := by
  unfold equivDualNonemptyInterval
  exact NonemptyInterval.le_def

/-- Diagonal predicate $\Delta_P = \{(a, a) \mid a \in P\}$ on `ProdInterval P`. -/
def IsDiag (I : ProdInterval P) : Prop := I.fst = I.snd

@[simp]
theorem isDiag_iff (I : ProdInterval P) : I.IsDiag ↔ I.fst = I.snd := by
  unfold IsDiag; rfl

end LE

section Preorder
variable {P Q : Type*} [Preorder P] [Preorder Q]

instance instPreorder : Preorder (ProdInterval P) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Diagonal interval $[a, a] \in \bar P$. -/
def diag (a : P) : ProdInterval P := ⟨a, a, le_rfl⟩

@[simp]
theorem diag_fst (a : P) : (diag a).fst = a := by unfold diag; rfl

@[simp]
theorem diag_snd (a : P) : (diag a).snd = a := by unfold diag; rfl

theorem isDiag_diag (a : P) : (diag a).IsDiag := by simp

theorem eq_diag_of_isDiag {I : ProdInterval P} (h : I.IsDiag) : I = diag I.fst := by
  ext
  · simp
  · rw [diag_snd]; exact ((isDiag_iff I).mp h).symm

instance instNonempty [Nonempty P] : Nonempty (ProdInterval P) :=
  Nonempty.map diag ‹Nonempty P›

/-- Order-preserving extension $\bar f : \bar P \to \bar Q$ of a monotone map $f : P \to Q$. -/
def map (f : P →o Q) : ProdInterval P →o ProdInterval Q where
  toFun I := ⟨f I.fst, f I.snd, f.monotone I.fst_le_snd⟩
  monotone' _ _ h := ⟨f.monotone h.1, f.monotone h.2⟩

@[simp]
theorem map_fst (f : P →o Q) (I : ProdInterval P) : (map f I).fst = f I.fst := by
  unfold map; rfl

@[simp]
theorem map_snd (f : P →o Q) (I : ProdInterval P) : (map f I).snd = f I.snd := by
  unfold map; rfl

@[simp]
theorem map_mk (f : P →o Q) (a b : P) (h : a ≤ b) :
    map f ⟨a, b, h⟩ = ⟨f a, f b, f.monotone h⟩ := by
  ext <;> simp

@[simp]
theorem map_diag (f : P →o Q) (a : P) : map f (diag a) = diag (f a) := by
  ext <;> simp

theorem isDiag_map (f : P →o Q) {I : ProdInterval P} (hI : I.IsDiag) : (map f I).IsDiag := by
  rw [isDiag_iff] at hI ⊢
  simp [hI]

@[simp]
theorem map_id : map (OrderHom.id : P →o P) = OrderHom.id := by
  ext I <;> simp

theorem map_comp {R : Type*} [Preorder R] (g : Q →o R) (f : P →o Q) :
    map (g.comp f) = (map g).comp (map f) := by
  ext I <;> simp

end Preorder

section PartialOrder
variable {P : Type*} [PartialOrder P]

instance instPartialOrder : PartialOrder (ProdInterval P) where
  le_antisymm _ _ h₁ h₂ := ProdInterval.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

instance instFintype [Fintype P] [DecidableLE P] : Fintype (ProdInterval P) :=
  have instSub : Fintype {p : P × P // p.1 ≤ p.2} :=
    { elems := (Finset.univ : Finset (P × P)).subtype (fun p ↦ p.1 ≤ p.2)
      complete := fun x ↦ Finset.mem_subtype.mpr (Finset.mem_univ x.1) }
  @Fintype.ofEquiv _ _ instSub
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun I ↦ ⟨(I.fst, I.snd), I.fst_le_snd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun I ↦ by cases I; rfl }

instance instFinite [Finite P] : Finite (ProdInterval P) :=
  Finite.of_injective (fun I : ProdInterval P ↦ (I.fst, I.snd))
    (fun _ _ h ↦ ProdInterval.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end PartialOrder

end ProdInterval

/-- Arithmetic convention $a + \infty = \infty$ on $[0, \infty]$ (`ℝ≥0∞`). -/
theorem ennreal_add_top (a : ℝ≥0∞) : a + ⊤ = ⊤ := add_top a

/-- Arithmetic convention $\varepsilon \cdot \infty = \infty$ for $\varepsilon \in (0, \infty]$ on
`ℝ≥0∞`. -/
theorem ennreal_mul_top {ε : ℝ≥0∞} (hε : 0 < ε) : ε * ⊤ = ⊤ :=
  WithTop.mul_top hε.ne'

/-! ### 2. Galois Connections and Galois Insertions -/

/-- Right adjoint formula $g(q) = \max \{p \in P \mid f(p) \le q\}$. -/
theorem isGreatest_of_galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) (q : Q) :
    IsGreatest {p : P | f p ≤ q} (g q) :=
  ⟨gc.l_u_le q, fun _ hp ↦ (gc _ _).mp hp⟩

/-- Left adjoint formula $f(p) = \min \{q \in Q \mid p \le g(q)\}$. -/
theorem isLeast_of_galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) (p : P) :
    IsLeast {q : Q | p ≤ g q} (f p) :=
  ⟨gc.le_u_l p, fun _ hq ↦ (gc _ _).mpr hq⟩

/-- The ceiling map `Int.ceil : ℝ → ℤ` is left adjoint to the inclusion `Int.cast : ℤ → ℝ`. -/
theorem galoisConnection_ceil_intCast : GaloisConnection (Int.ceil : ℝ → ℤ) (Int.cast : ℤ → ℝ) :=
  Int.gc_ceil_coe

/-- The floor map `Int.floor : ℝ → ℤ` is right adjoint to the inclusion `Int.cast : ℤ → ℝ`. -/
theorem galoisConnection_intCast_floor : GaloisConnection (Int.cast : ℤ → ℝ) (Int.floor : ℝ → ℤ) :=
  Int.gc_coe_floor

/-- Extending a Galois connection $(f, g)$ between posets $P$ and $Q$ to $(\bar f, \bar g)$ between
$\bar P$ and $\bar Q$. -/
theorem ProdInterval.galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    GaloisConnection (ProdInterval.map ⟨f, gc.monotone_l⟩)
      (ProdInterval.map ⟨g, gc.monotone_u⟩) :=
  fun _ _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(gc _ _).mp h₁, (gc _ _).mp h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨(gc _ _).mpr h₁, (gc _ _).mpr h₂⟩⟩

/-- Extending a Galois insertion $(f, g)$ between posets $P$ and $Q$ to $(\bar f, \bar g)$ between
$\bar P$ and $\bar Q$. -/
def ProdInterval.galoisInsertion {P Q : Type*} [Preorder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gi : GaloisInsertion f g) :
    GaloisInsertion (ProdInterval.map ⟨f, gi.gc.monotone_l⟩)
      (ProdInterval.map ⟨g, gi.gc.monotone_u⟩) :=
  (ProdInterval.galoisConnection gi.gc).toGaloisInsertion fun J ↦
    ⟨(gi.l_u_eq J.fst).ge, (gi.l_u_eq J.snd).ge⟩

/-- Composition of Galois connections $f : P \leftrightarrows Q : g$ and
$h : Q \leftrightarrows R : \ell$. -/
theorem galoisConnection_comp {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    {f : P → Q} {g : Q → P} {h : Q → R} {ℓ : R → Q}
    (gc₁ : GaloisConnection f g) (gc₂ : GaloisConnection h ℓ) :
    GaloisConnection (h ∘ f) (g ∘ ℓ) :=
  gc₁.compose gc₂

/-- Composition of Galois insertions $f : P \leftrightarrows Q : g$ and
$h : Q \leftrightarrows R : \ell$. -/
def galoisInsertion_comp {P Q R : Type*} [Preorder P] [PartialOrder Q] [PartialOrder R]
    {f : P → Q} {g : Q → P} {h : Q → R} {ℓ : R → Q}
    (gi₁ : GaloisInsertion f g) (gi₂ : GaloisInsertion h ℓ) :
    GaloisInsertion (h ∘ f) (g ∘ ℓ) :=
  (gi₁.gc.compose gi₂.gc).toGaloisInsertion fun r ↦ by
    simp only [Function.comp_apply, gi₁.l_u_eq, gi₂.l_u_eq, le_rfl]

/-- Idempotence of $f \circ g$ and $g \circ f$ and the induced order isomorphism
$\mathrm{im}(f \circ g) \simeq_o \mathrm{im}(g \circ f)$ for any Galois connection $(f, g)$. -/
def rangeOrderIso_of_galoisConnection {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    Set.range (f ∘ g) ≃o Set.range (g ∘ f) where
  toFun y := ⟨g y.1, by
    rcases y.2 with ⟨q, hq⟩
    exact ⟨g q, by
      simp only [Function.comp_apply] at hq ⊢
      rw [← hq, gc.u_l_u_eq_u]⟩⟩
  invFun x := ⟨f x.1, by
    rcases x.2 with ⟨p, hp⟩
    exact ⟨f p, by
      simp only [Function.comp_apply] at hp ⊢
      rw [← hp, gc.l_u_l_eq_l]⟩⟩
  left_inv y := by
    apply Subtype.ext
    rcases y.2 with ⟨q, hq⟩
    change f (g y.1) = y.1
    simp only [Function.comp_apply] at hq
    rw [← hq, gc.l_u_l_eq_l]
  right_inv x := by
    apply Subtype.ext
    rcases x.2 with ⟨p, hp⟩
    change g (f x.1) = x.1
    simp only [Function.comp_apply] at hp
    rw [← hp, gc.u_l_u_eq_u]
  map_rel_iff' {y₁ y₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ gc.monotone_u h⟩
    rcases y₁.2 with ⟨q₁, hq₁⟩
    rcases y₂.2 with ⟨q₂, hq₂⟩
    have hfg : f (g y₁.1) ≤ f (g y₂.1) := gc.monotone_l h
    have hy₁ : f (g y₁.1) = y₁.1 := by
      simp only [Function.comp_apply] at hq₁
      rw [← hq₁, gc.l_u_l_eq_l]
    have hy₂ : f (g y₂.1) = y₂.1 := by
      simp only [Function.comp_apply] at hq₂
      rw [← hq₂, gc.l_u_l_eq_l]
    rw [hy₁, hy₂] at hfg
    exact hfg

/-- For a Galois insertion $f : P \leftrightarrows Q : g$ ($f \circ g = \mathrm{id}_Q$), $Q$ is
order-isomorphic to $\mathrm{im}(g) \subseteq P$ ( correction). -/
def galoisInsertionRangeOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gi : GaloisInsertion f g) :
    Q ≃o Set.range g where
  toFun q := ⟨g q, q, rfl⟩
  invFun x := f x.1
  left_inv q := gi.l_u_eq q
  right_inv x := by
    apply Subtype.ext
    rcases x.2 with ⟨q, hq⟩
    change g (f x.1) = x.1
    rw [← hq, gi.gc.u_l_u_eq_u]
  map_rel_iff' {q₁ q₂} := by
    change g q₁ ≤ g q₂ ↔ q₁ ≤ q₂
    exact ⟨fun h ↦ by simpa [gi.l_u_eq] using gi.gc.monotone_l h, fun h ↦ gi.gc.monotone_u h⟩

/-- **Source erratum (`main.tex:348`, )**: Remark 2.11 states that
for a Galois insertion $f : P \leftrightarrows Q : g$, $P$ is isomorphic to
$\mathrm{im}(f) \subseteq Q$; in fact $Q \simeq_o \mathrm{im}(g) \subseteq P$, whereas
$P = \mathrm{Fin}\,2$, $Q = \mathrm{Unit}$ admits a Galois insertion with
$P \not\simeq \mathrm{im}(f)$. -/
theorem erratum_rmk2_11_galoisInsertion_counterexample :
    ∃ (f : Fin 2 → Unit) (g : Unit → Fin 2),
      Nonempty (GaloisInsertion f g) ∧ IsEmpty (Fin 2 ≃o Set.range f) := by
  let f : Fin 2 → Unit := fun _ ↦ ()
  let g : Unit → Fin 2 := fun _ ↦ 1
  have gc : GaloisConnection f g := fun a b ↦ by simp [f, g]; omega
  let gi : GaloisInsertion f g := gc.toGaloisInsertion fun _ ↦ le_rfl
  refine ⟨f, g, ⟨gi⟩, ⟨fun e ↦ ?_⟩⟩
  have hne : (e 0 : Unit) = (e 1 : Unit) := Subsingleton.elim _ _
  have hinj : (0 : Fin 2) = 1 := e.injective (Subtype.ext hne)
  exact absurd hinj (by decide)

/-! ### 3. Möbius Inversion, Pushforward, Pullback, and Constructible Functions -/

/-- Lower-cone zeta sum $(w \zeta)(b) = \sum_{a \le b} w(a)$ of a finitely supported integral
function $w : P \to_0 \mathbb{Z}$ on any preordered set $P$. -/
noncomputable def zetaSum {P : Type*} [Preorder P] (w : P →₀ ℤ) (b : P) : ℤ := by
  classical
  exact w.sum fun a v ↦ if a ≤ b then v else 0

theorem zetaSum_def {P : Type*} [Preorder P] (w : P →₀ ℤ) (b : P)
    [DecidablePred fun a : P ↦ a ≤ b] :
    zetaSum w b = ∑ a ∈ w.support.filter (· ≤ b), w a := by
  classical
  unfold zetaSum Finsupp.sum
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; split_ifs <;> rfl

@[simp]
theorem zetaSum_zero {P : Type*} [Preorder P] (b : P) :
    zetaSum (0 : P →₀ ℤ) b = 0 := by
  unfold zetaSum
  exact Finsupp.sum_zero_index

theorem zetaSum_eq_sum_fintype {P : Type*} [Preorder P] [Fintype P] [DecidableLE P]
    (w : P →₀ ℤ) (b : P) :
    zetaSum w b = ∑ a : P with a ≤ b, w a := by
  classical
  unfold zetaSum
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl

theorem zetaSum_add {P : Type*} [Preorder P] (w₁ w₂ : P →₀ ℤ) (b : P) :
    zetaSum (w₁ + w₂) b = zetaSum w₁ b + zetaSum w₂ b := by
  classical
  unfold zetaSum
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)

theorem zetaSum_neg {P : Type*} [Preorder P] (w : P →₀ ℤ) (b : P) :
    zetaSum (-w) b = -zetaSum w b := by
  classical
  unfold zetaSum
  have hneg : ((-w).sum fun a v ↦ if a ≤ b then v else 0) =
      w.sum fun a v ↦ if a ≤ b then -v else 0 :=
    Finsupp.sum_neg_index (fun _ ↦ by simp)
  rw [hneg]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by beta_reduce; split_ifs <;> simp

theorem zetaSum_sub {P : Type*} [Preorder P] (w₁ w₂ : P →₀ ℤ) (b : P) :
    zetaSum (w₁ - w₂) b = zetaSum w₁ b - zetaSum w₂ b := by
  rw [sub_eq_add_neg, zetaSum_add, zetaSum_neg, sub_eq_add_neg]

/-- Predicate asserting that a finitely supported function $w : P \to_0 \mathbb{Z}$ satisfies the
Möbius inversion formula $m(b) = \sum_{a \le b} w(a)$ for all $b \in P$. -/
def IsMoebiusInversion {P : Type*} [PartialOrder P] (m : P → ℤ) (w : P →₀ ℤ) : Prop :=
  ∀ b : P, zetaSum w b = m b

@[simp]
theorem isMoebiusInversion_iff {P : Type*} [PartialOrder P] (m : P → ℤ) (w : P →₀ ℤ) :
    IsMoebiusInversion m w ↔ ∀ b : P, zetaSum w b = m b := by
  unfold IsMoebiusInversion; rfl

/-- Uniqueness of finitely supported Möbius inversions on any (not necessarily finite) poset $P$. -/
theorem IsMoebiusInversion.unique {P : Type*} [PartialOrder P] {m : P → ℤ} {w₁ w₂ : P →₀ ℤ}
    (h₁ : IsMoebiusInversion m w₁) (h₂ : IsMoebiusInversion m w₂) : w₁ = w₂ := by
  classical
  by_contra hne
  have hd : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsupp : (w₁ - w₂).support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  obtain ⟨b₀, hb₀⟩ := (w₁ - w₂).support.exists_minimal hsupp
  have hsum : zetaSum (w₁ - w₂) b₀ = 0 := by
    rw [zetaSum_sub, (isMoebiusInversion_iff _ _).mp h₁ b₀,
      (isMoebiusInversion_iff _ _).mp h₂ b₀, sub_self]
  rw [zetaSum_def] at hsum
  have hfilter : ((w₁ - w₂).support.filter (· ≤ b₀)) = {b₀} := by
    ext a
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨ha, hab⟩ ↦ le_antisymm hab (hb₀.le_of_le ha hab),
      fun h ↦ ⟨h ▸ hb₀.prop, h.le⟩⟩
  rw [hfilter, sum_singleton] at hsum
  exact (Finsupp.mem_support_iff.mp hb₀.prop) hsum

theorem IsMoebiusInversion.add {P : Type*} [PartialOrder P] {m₁ m₂ : P → ℤ} {w₁ w₂ : P →₀ ℤ}
    (h₁ : IsMoebiusInversion m₁ w₁) (h₂ : IsMoebiusInversion m₂ w₂) :
    IsMoebiusInversion (m₁ + m₂) (w₁ + w₂) := by
  rw [isMoebiusInversion_iff] at h₁ h₂ ⊢
  intro b
  rw [zetaSum_add, h₁ b, h₂ b, Pi.add_apply]

theorem IsMoebiusInversion.sub {P : Type*} [PartialOrder P] {m₁ m₂ : P → ℤ} {w₁ w₂ : P →₀ ℤ}
    (h₁ : IsMoebiusInversion m₁ w₁) (h₂ : IsMoebiusInversion m₂ w₂) :
    IsMoebiusInversion (m₁ - m₂) (w₁ - w₂) := by
  rw [isMoebiusInversion_iff] at h₁ h₂ ⊢
  intro b
  rw [zetaSum_sub, h₁ b, h₂ b, Pi.sub_apply]

/-- Canonical Möbius inversion $\partial_P m : P \to_0 \mathbb{Z}$, equal to the unique finitely
supported function $w$ satisfying `IsMoebiusInversion m w` whenever one exists (and `0`
otherwise). -/
noncomputable def moebiusInv {P : Type*} [PartialOrder P] (m : P → ℤ) : P →₀ ℤ := by
  classical
  exact if h : ∃ w : P →₀ ℤ, IsMoebiusInversion m w then h.choose else 0

theorem moebiusInv_eq_of_isMoebiusInversion {P : Type*} [PartialOrder P] {m : P → ℤ}
    {w : P →₀ ℤ} (hw : IsMoebiusInversion m w) : moebiusInv m = w := by
  classical
  unfold moebiusInv
  have hex : ∃ w' : P →₀ ℤ, IsMoebiusInversion m w' := ⟨w, hw⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique hw

@[simp]
theorem moebiusInv_zero {P : Type*} [PartialOrder P] : moebiusInv (0 : P → ℤ) = 0 :=
  moebiusInv_eq_of_isMoebiusInversion <| (isMoebiusInversion_iff _ _).mpr fun b ↦ zetaSum_zero b

/-- On any finite locally finite poset $S$, the incidence-algebra formula
$b \mapsto \sum_{a \in S} m(a) \mu_S(a, b)$ satisfies `IsMoebiusInversion m`. -/
private theorem isMoebiusInversion_sum_mu {S : Type*} [PartialOrder S] [Fintype S]
    [DecidableEq S] [LocallyFiniteOrder S] (m : S → ℤ) :
    IsMoebiusInversion m (Finsupp.equivFunOnFinite.symm fun b ↦ ∑ a : S, m a * mu ℤ a b) := by
  classical
  rw [isMoebiusInversion_iff]
  intro b
  rw [zetaSum_eq_sum_fintype]
  have h1 : (∑ a : S with a ≤ b,
        (Finsupp.equivFunOnFinite.symm fun y ↦ ∑ x : S, m x * mu ℤ x y) a) =
      ∑ a : S with a ≤ b, ∑ x : S, m x * mu ℤ x a := rfl
  rw [h1, Finset.sum_filter]
  have h2 : (∑ a : S, if a ≤ b then ∑ x : S, m x * mu ℤ x a else 0) =
      ∑ x : S, m x * ∑ a ∈ Finset.Icc x b, mu ℤ x a := by
    calc
      (∑ a : S, if a ≤ b then ∑ x : S, m x * mu ℤ x a else 0)
        = ∑ a : S, ∑ x : S, if a ≤ b then m x * mu ℤ x a else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ = ∑ x : S, ∑ a : S, if a ≤ b then m x * mu ℤ x a else 0 := Finset.sum_comm
      _ = ∑ x : S, m x * ∑ a ∈ Finset.Icc x b, mu ℤ x a := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          symm
          calc
            ∑ a ∈ Finset.Icc x b, m x * mu ℤ x a
              = ∑ a ∈ Finset.Icc x b, if a ≤ b then m x * mu ℤ x a else 0 :=
                Finset.sum_congr rfl fun a ha ↦ by
                  have hab : a ≤ b := (Finset.mem_Icc.mp ha).2
                  simp [hab]
            _ = ∑ a : S, if a ≤ b then m x * mu ℤ x a else 0 :=
                Finset.sum_subset (subset_univ _) fun a _ ha ↦ by
                  rw [Finset.mem_Icc, not_and] at ha
                  split_ifs with hab
                  · rw [apply_eq_zero_of_not_le (fun hxa ↦ ha hxa hab), mul_zero]
                  · rfl
  rw [h2]
  simp [sum_Icc_mu_right]

/-- Explicit incidence-algebra formula $(\partial_S m)(b) = \sum_{a \in S} m(a) \mu_S(a, b)$ on a
finite poset $S$. -/
theorem moebiusInv_apply_eq_sum_mu {S : Type*} [PartialOrder S] [Fintype S] [DecidableEq S]
    [LocallyFiniteOrder S] (m : S → ℤ) (b : S) :
    moebiusInv m b = ∑ a : S, m a * mu ℤ a b := by
  rw [moebiusInv_eq_of_isMoebiusInversion (isMoebiusInversion_sum_mu m)]
  rfl

/-- Every function $m : S \to \mathbb{Z}$ on a finite poset $S$ admits a Möbius inversion given by
`moebiusInv m`. -/
theorem isMoebiusInversion_moebiusInv_of_finite {S : Type*} [PartialOrder S] [Finite S]
    (m : S → ℤ) : IsMoebiusInversion m (moebiusInv m) := by
  classical
  cases nonempty_fintype S
  let instLF : LocallyFiniteOrder S :=
    LocallyFiniteOrder.ofIcc' S
      (fun a b ↦ Finset.univ.filter (fun x ↦ a ≤ x ∧ x ≤ b))
      (fun _ _ _ ↦ by simp)
  have hw := @isMoebiusInversion_sum_mu S _ _ _ instLF m
  rwa [moebiusInv_eq_of_isMoebiusInversion hw]

/-- Pushforward $f_\sharp w : Q \to_0 \mathbb{Z}$ of a finitely supported function
$w : P \to_0 \mathbb{Z}$ along any map $f : P \to Q$, defined by
$(f_\sharp w)(q) = \sum_{p \in f^{-1}(q)} w(p)$. -/
noncomputable def pushforward {P Q : Type*} (f : P → Q) (w : P →₀ ℤ) : Q →₀ ℤ :=
  Finsupp.mapDomain f w

theorem pushforward_def {P Q : Type*} (f : P → Q) (w : P →₀ ℤ) :
    pushforward f w = Finsupp.mapDomain f w := by
  unfold pushforward; rfl

theorem pushforward_apply {P Q : Type*} [DecidableEq Q] (f : P → Q) (w : P →₀ ℤ) (q : Q) :
    pushforward f w q = ∑ p ∈ w.support with f p = q, w p := by
  unfold pushforward Finsupp.mapDomain
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only; rw [Finsupp.single_apply]

@[simp]
theorem pushforward_id {P : Type*} (w : P →₀ ℤ) : pushforward id w = w := by
  unfold pushforward
  exact Finsupp.mapDomain_id

theorem pushforward_comp {P Q R : Type*} (g : Q → R) (f : P → Q) (w : P →₀ ℤ) :
    pushforward (g ∘ f) w = pushforward g (pushforward f w) := by
  unfold pushforward
  exact Finsupp.mapDomain_comp

@[simp]
theorem pushforward_zero {P Q : Type*} (f : P → Q) : pushforward f (0 : P →₀ ℤ) = 0 := by
  unfold pushforward
  exact Finsupp.mapDomain_zero

theorem pushforward_add {P Q : Type*} (f : P → Q) (w₁ w₂ : P →₀ ℤ) :
    pushforward f (w₁ + w₂) = pushforward f w₁ + pushforward f w₂ := by
  unfold pushforward
  exact Finsupp.mapDomain_add

theorem pushforward_sub {P Q : Type*} (f : P → Q) (w₁ w₂ : P →₀ ℤ) :
    pushforward f (w₁ - w₂) = pushforward f w₁ - pushforward f w₂ := by
  unfold pushforward
  exact map_sub (Finsupp.mapDomain.addMonoidHom f) w₁ w₂

/-- Pullback $f^\sharp n = n \circ f : P \to \mathbb{Z}$ of an integral function
$n : Q \to \mathbb{Z}$ along $f : P \to Q$. -/
def pullback {P Q : Type*} (f : P → Q) (n : Q → ℤ) : P → ℤ := n ∘ f

@[simp]
theorem pullback_apply {P Q : Type*} (f : P → Q) (n : Q → ℤ) (p : P) :
    pullback f n p = n (f p) := by
  unfold pullback; rfl

@[simp]
theorem pullback_id {P : Type*} (n : P → ℤ) : pullback id n = n := by
  unfold pullback; rfl

theorem pullback_comp {P Q R : Type*} (g : Q → R) (f : P → Q) (n : R → ℤ) :
    pullback (g ∘ f) n = pullback f (pullback g n) := by
  unfold pullback; rfl

/-- No finite preordered set $S$ admits a Galois insertion $\alpha : S \leftrightarrows [0,\infty]
: \beta$ satisfying $\alpha \circ \beta = \mathrm{id}_{[0,\infty]}$ (since $\alpha$ would have to
be surjective onto the infinite type `ℝ≥0∞`). -/
theorem not_exists_galoisInsertion_finite_ennreal (S : Type*) [Preorder S] [Finite S] :
    ¬ ∃ (α : S → ℝ≥0∞) (β : ℝ≥0∞ → S), Nonempty (GaloisInsertion α β) := by
  rintro ⟨α, β, ⟨gi⟩⟩
  have hfin : Finite ℝ≥0∞ := Finite.of_surjective α gi.l_surjective
  have hinf : Infinite ℝ≥0∞ :=
    Infinite.of_injective (Nat.cast : ℕ → ℝ≥0∞) Nat.cast_injective
  exact hinf.not_finite hfin

/-- A function $m : P \to \mathbb{Z}$ is $S$-constructible if $S$ is a finite poset and there
exist a Galois connection $\alpha : S \leftrightarrows P : \beta$ and $m' : S \to \mathbb{Z}$ such
that $m = m' \circ \beta$. -/
def IsSConstructibleFun {P : Type*} [PartialOrder P] (S : Type*) [PartialOrder S]
    (m : P → ℤ) : Prop :=
  Finite S ∧ ∃ (α : S → P) (β : P → S), GaloisConnection α β ∧ ∃ m' : S → ℤ, m = pullback β m'

/-- A function $m : P \to \mathbb{Z}$ is constructible if it is $S$-constructible for some finite
poset $S$. -/
def IsConstructibleFun {P : Type*} [PartialOrder P] (m : P → ℤ) : Prop :=
  ∃ (S : Type) (_ : PartialOrder S), IsSConstructibleFun S m

/-- Constructor for `IsSConstructibleFun` across module boundaries. -/
theorem IsSConstructibleFun.mk' {P : Type*} [PartialOrder P] {S : Type*} [PartialOrder S]
    {m : P → ℤ} (hfin : Finite S) (α : S → P) (β : P → S) (gc : GaloisConnection α β)
    (m' : S → ℤ) (hm : m = pullback β m') : IsSConstructibleFun S m :=
  ⟨hfin, α, β, gc, m', hm⟩

/-- Destructor for `IsSConstructibleFun` across module boundaries. -/
theorem IsSConstructibleFun.elim {P : Type*} [PartialOrder P] {S : Type*} [PartialOrder S]
    {m : P → ℤ} (hm : IsSConstructibleFun S m) :
    Finite S ∧ ∃ (α : S → P) (β : P → S), GaloisConnection α β ∧ ∃ m' : S → ℤ, m = pullback β m' :=
  hm

/-- Destructor for `IsConstructibleFun` across module boundaries. -/
theorem IsConstructibleFun.elim {P : Type*} [PartialOrder P] {m : P → ℤ}
    (hm : IsConstructibleFun m) :
    ∃ (S : Type) (_ : PartialOrder S),
      Finite S ∧
        ∃ (α : S → P) (β : P → S), GaloisConnection α β ∧ ∃ m' : S → ℤ, m = pullback β m' :=
  hm

/-- Universe-polymorphic constructor for `IsConstructibleFun`: any finite poset `S : Type v` can be
transported to `Fin n : Type`. -/
theorem IsSConstructibleFun.isConstructibleFun {P : Type*} [PartialOrder P]
    {S : Type*} [PartialOrder S] {m : P → ℤ} (hm : IsSConstructibleFun S m) :
    IsConstructibleFun m := by
  classical
  rcases hm with ⟨hfin, α, β, gc, m', rfl⟩
  cases nonempty_fintype S
  let e := Fintype.equivFin S
  let instPO : PartialOrder (Fin (Fintype.card S)) := PartialOrder.lift e.symm e.symm.injective
  refine ⟨Fin (Fintype.card S), instPO, inferInstance, α ∘ e.symm, e ∘ β, ?_, m' ∘ e.symm, ?_⟩
  · intro i p
    change α (e.symm i) ≤ p ↔ e.symm i ≤ e.symm (e (β p))
    rw [e.symm_apply_apply]
    exact gc (e.symm i) p
  · ext p
    simp

private theorem zetaSum_pushforward {P Q : Type*} [Preorder Q] (f : P → Q) (w : P →₀ ℤ) (b : Q) :
    zetaSum (pushforward f w) b =
      by classical exact w.sum fun p v ↦ if f p ≤ b then v else 0 := by
  classical
  unfold zetaSum pushforward
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)

/-- Zeta sum of a pushforward along the left adjoint of a Galois connection `f ⊣ g`. -/
theorem zetaSum_pushforward_of_galoisConnection {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) (w : P →₀ ℤ) (q : Q) :
    zetaSum (pushforward f w) q = zetaSum w (g q) := by
  classical
  rw [zetaSum_pushforward]
  unfold zetaSum Finsupp.sum
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only; simp [gc p q]

/-- **Möbius inversion of an $S$-constructible function**:
if $m = m' \circ \beta$ for a Galois connection $\alpha : S \leftrightarrows P : \beta$ from a
finite poset $S$, then $\alpha_\sharp (\partial_S m')$ satisfies the Möbius inversion formula for
$m$. -/
theorem isMoebiusInversion_pushforward_moebiusInv {P S : Type*} [PartialOrder P]
    [PartialOrder S] [Finite S] {α : S → P} {β : P → S} (gc : GaloisConnection α β)
    (m' : S → ℤ) :
    IsMoebiusInversion (pullback β m') (pushforward α (moebiusInv m')) := by
  classical
  rw [isMoebiusInversion_iff]
  intro b
  rw [zetaSum_pushforward]
  have hcongr : ((moebiusInv m').sum fun s v ↦ if α s ≤ b then v else 0) =
      zetaSum (moebiusInv m') (β b) := by
    unfold zetaSum Finsupp.sum
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp only; simp [gc s b]
  rw [hcongr, (isMoebiusInversion_iff _ _).mp (isMoebiusInversion_moebiusInv_of_finite m') (β b),
    pullback_apply]

/-- Formula $\partial_P (m' \circ \beta) = \alpha_\sharp (\partial_S m')$ for an $S$-constructible
function. -/
theorem moebiusInv_constructible_eq {P S : Type*} [PartialOrder P] [PartialOrder S] [Finite S]
    {α : S → P} {β : P → S} (gc : GaloisConnection α β) (m' : S → ℤ) :
    moebiusInv (pullback β m') = pushforward α (moebiusInv m') :=
  moebiusInv_eq_of_isMoebiusInversion (isMoebiusInversion_pushforward_moebiusInv gc m')

/-- Every constructible function $m : P \to \mathbb{Z}$ admits a unique finitely supported Möbius
inversion `moebiusInv m`. -/
theorem isMoebiusInversion_moebiusInv {P : Type*} [PartialOrder P] {m : P → ℤ}
    (hm : IsConstructibleFun m) : IsMoebiusInversion m (moebiusInv m) := by
  rcases hm with ⟨S, _, hfin, α, β, gc, m', rfl⟩
  rw [moebiusInv_constructible_eq gc m']
  exact isMoebiusInversion_pushforward_moebiusInv gc m'

/-! ### 4. Rota's Galois Connection Theorem -/

/-- **Rota's Galois Connection Theorem**: for any finite poset $P$, any poset
$Q$, and any Galois connection $f : P \leftrightarrows Q : g$,
$\partial_Q \circ g^\sharp = f_\sharp \circ \partial_P$. -/
theorem moebiusInv_pullback_eq_pushforward {P Q : Type*} [PartialOrder P] [Finite P]
    [PartialOrder Q] {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    moebiusInv ∘ pullback g = pushforward f ∘ moebiusInv := by
  funext m
  exact moebiusInv_constructible_eq gc m

/-- Equivalence between the operator identity
$\partial_Q \circ g^\sharp = f_\sharp \circ \partial_P$ and Rota's classical Möbius fiber identity
$\sum_{g(v) = p} \mu_Q(v, q) = \sum_{f(u) = q} \mu_P(p, u)$ on finite posets.
-/
theorem rota_galois_connection_iff_fiber_sum {P Q : Type*} [PartialOrder P] [Fintype P]
    [DecidableEq P] [LocallyFiniteOrder P] [PartialOrder Q] [Fintype Q] [DecidableEq Q]
    [LocallyFiniteOrder Q] (f : P → Q) (g : Q → P) :
    (moebiusInv ∘ pullback g = pushforward f ∘ moebiusInv) ↔
      ∀ (p : P) (q : Q),
        ∑ v ∈ Finset.univ.filter (fun v ↦ g v = p), mu ℤ v q =
          ∑ u ∈ Finset.univ.filter (fun u ↦ f u = q), mu ℤ p u := by
  refine ⟨fun hop p q ↦ ?_, fun hfib ↦ ?_⟩
  · let ind : P → ℤ := fun u ↦ if u = p then 1 else 0
    have hq := DFunLike.congr_fun (congr_fun hop ind) q
    simp only [Function.comp_apply, pushforward_apply, moebiusInv_apply_eq_sum_mu,
      pullback_apply] at hq
    have hL : (∑ v : Q, ind (g v) * mu ℤ v q) =
        ∑ v ∈ Finset.univ.filter (fun v ↦ g v = p), mu ℤ v q := by
      simp [ind, Finset.sum_filter, ite_mul]
    have hR : (∑ u ∈ (moebiusInv ind).support with f u = q, ∑ a : P, ind a * mu ℤ a u) =
        ∑ u ∈ Finset.univ.filter (fun u ↦ f u = q), mu ℤ p u := by
      have hsupp : ∑ u ∈ (moebiusInv ind).support.filter (fun u ↦ f u = q),
            (∑ a : P, ind a * mu ℤ a u) =
          ∑ u ∈ Finset.univ.filter (fun u ↦ f u = q), (∑ a : P, ind a * mu ℤ a u) :=
        Finset.sum_subset (filter_subset_filter _ (subset_univ _)) fun u hu hnu ↦ by
          simp only [mem_filter, mem_univ, true_and, Finsupp.mem_support_iff, not_and] at hu hnu
          rw [← moebiusInv_apply_eq_sum_mu ind u]
          by_contra h0
          exact absurd hu (hnu h0)
      rw [hsupp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [ind, ite_mul]
    rw [← hL, ← hR]
    exact hq
  · funext m
    ext q
    simp only [Function.comp_apply, pushforward_apply, moebiusInv_apply_eq_sum_mu,
      pullback_apply]
    have hR : (∑ p ∈ (moebiusInv m).support with f p = q, ∑ a : P, m a * mu ℤ a p) =
        ∑ u ∈ Finset.univ.filter (fun u ↦ f u = q), ∑ p : P, m p * mu ℤ p u :=
      Finset.sum_subset (filter_subset_filter _ (subset_univ _)) fun u hu hnu ↦ by
        simp only [mem_filter, mem_univ, true_and, Finsupp.mem_support_iff, not_and] at hu hnu
        rw [← moebiusInv_apply_eq_sum_mu m u]
        by_contra h0
        exact absurd hu (hnu h0)
    rw [hR, Finset.sum_comm]
    have hL : (∑ v : Q, m (g v) * mu ℤ v q) =
        ∑ p : P, m p * ∑ v ∈ Finset.univ.filter (fun v ↦ g v = p), mu ℤ v q := by
      rw [← Finset.sum_fiberwise _ g]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]
    rw [hL]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hfib p q, Finset.mul_sum]

/-- Pullback of a constructible function along the right adjoint of a Galois connection is
constructible. -/
theorem IsConstructibleFun.pullback_of_galoisConnection {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    {m : P → ℤ} (hm : IsConstructibleFun m) :
    IsConstructibleFun (pullback g m) := by
  rcases hm with ⟨S, _, hfin, α, β, gcS, m', rfl⟩
  exact ⟨S, inferInstance, hfin, f ∘ α, β ∘ g, gcS.compose gc, m', rfl⟩

/-- **Constructible Rota's Galois Connection Theorem**: for any
(not necessarily finite) posets $P$ and $Q$, any Galois connection $f : P \leftrightarrows Q : g$,
and any constructible function $m : P \to \mathbb{Z}$,
$(\partial_Q \circ g^\sharp)(m) = (f_\sharp \circ \partial_P)(m)$. -/
theorem moebiusInv_pullback_constructible {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) {m : P → ℤ}
    (hm : IsConstructibleFun m) :
    moebiusInv (pullback g m) = pushforward f (moebiusInv m) := by
  rcases hm with ⟨S, _, hfin, α, β, gcS, m', rfl⟩
  have hcomp : pullback g (pullback β m') = pullback (β ∘ g) m' := rfl
  rw [hcomp, moebiusInv_constructible_eq (gcS.compose gc) m',
    moebiusInv_constructible_eq gcS m', pushforward_comp]

end Papers.arxiv_2201_06650
