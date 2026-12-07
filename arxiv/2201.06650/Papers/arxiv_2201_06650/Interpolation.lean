module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650v4,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Weak
public import Papers.arxiv_2201_06650.FreePresentations

import Mathlib.Data.Finset.Max

/-!
# Interleavings of Persistence Modules (Subsection 6.1)

This module formalizes Subsection 6.1 of Gülen and McCleary, *Galois Connections in Persistent
Homology* (`arXiv:2201.06650v4`), under standard Lean axioms:

- **Interleavings**: `Interleaving`, `interleavingCost`,
  `interleavingDist`, `Interleaving.symm`, `interleavingDist_comm`, `interleavingDist_self`,
  `interleavingDist_le_of_interleaving`.
- **Remark 6.3**: `EpsInterleavingPoset`,
  `ClassicalEpsInterleaving`, `classicalInterleavingDist`,
  `classicalEpsInterleavingOfInterleaving`, `interleavingDist_eq_classicalInterleavingDist`,
  `classicalInterleavingDist_eq_interleavingDist_mk`.
- **Finite interleavings**: `exists_finite_interleaving`.
- **Example 6.2 (`interleaving.pdf`)**: `ex62BadRel`,
  `erratum_ex6_2_preorder_counterexample`, `Ex62Poset`,
  `erratum_ex6_2_no_finite_galoisConnection`, `ex62Module0`, `ex62Module1`,
  `ex62Interleaving`, `ex62Interleaving_cost`.

## Source correspondence

- `main.tex:844–944` (`arXiv:2201.06650v4`) and `interleaving.pdf`.

## Formalization Notes

- Example 6.2 (`main.tex:876–877`) states $(x,t) \le (y,s) \iff x \le y + |t-s|$ with
  $f_t(x) = (x,t)$ and $g_t(x,s) = x + |t-s|$; this flips the shift sign so transitivity and
  antisymmetry fail (`erratum_ex6_2_preorder_counterexample`) and swaps adjoint roles relative to
  Remark 6.3 (`main.tex:888–902`). Even on the corrected poset `Ex62Poset`, no finite poset admits
  a Galois connection to `Ex62Poset` (`erratum_ex6_2_no_finite_galoisConnection`), so
  `ex62Interleaving` discretizes over `{0, 1, 2}`. On `[0, ∞] ×_ε {0, 1}`, antisymmetry fails
  between `(∞, 0)` and `(∞, 1)`, so `EpsInterleavingPoset ε` is a preorder.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u v w

/-! ### 1. Interleavings and Interleaving Distance (Subsection 6.1) -/

section InterleavingDefs

/-- An *interleaving* between persistence modules `M` and `N` in
$\mathsf{PMod}$ is a span `M ⟵ apex ⟶ N`. -/
structure Interleaving {K : Type u} [Field K] (M N : PersistenceModule.{u, v} K) where
  /-- Apex persistence module $\Gamma : R \to \mathsf{Vec}_K$. -/
  apex : PersistenceModule.{u, v} K
  /-- Morphism $\Gamma \to M$ in $\mathsf{PMod}$. -/
  leftHom : apex ⟶ M
  /-- Morphism $\Gamma \to N$ in $\mathsf{PMod}$. -/
  rightHom : apex ⟶ N

/-- Swapping the two legs of an interleaving `Γ : Interleaving M N` yields `Γ.symm`. -/
@[expose]
def Interleaving.symm {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    (Γ : Interleaving M N) : Interleaving N M where
  apex := Γ.apex; leftHom := Γ.rightHom; rightHom := Γ.leftHom

@[simp] theorem Interleaving.symm_apex {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    (Γ : Interleaving M N) : Γ.symm.apex = Γ.apex := rfl
@[simp] theorem Interleaving.symm_leftHom {K : Type u} [Field K]
    {M N : PersistenceModule.{u, v} K} (Γ : Interleaving M N) :
    Γ.symm.leftHom = Γ.rightHom := rfl
@[simp] theorem Interleaving.symm_rightHom {K : Type u} [Field K]
    {M N : PersistenceModule.{u, v} K} (Γ : Interleaving M N) :
    Γ.symm.rightHom = Γ.leftHom := rfl
@[simp] theorem Interleaving.symm_symm {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    (Γ : Interleaving M N) : Γ.symm.symm = Γ := by cases Γ; rfl

/-- The *cost* $\|\Gamma\| = \sup_{r \in R} d_X(\mathrm{emb}_P(f_M(r)), \mathrm{emb}_Q(f_N(r)))$
of an interleaving `Γ : Interleaving M N`. -/
noncomputable def interleavingCost {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    {X : Type w} [EDist X] (embP : M.Poset → X) (embQ : N.Poset → X)
    (Γ : Interleaving M N) : ℝ≥0∞ :=
  ⨆ r : Γ.apex.Poset, edist (embP (Γ.leftHom.leftAdj r)) (embQ (Γ.rightHom.leftAdj r))

theorem interleavingCost_def {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    {X : Type w} [EDist X] (embP : M.Poset → X) (embQ : N.Poset → X) (Γ : Interleaving M N) :
    interleavingCost embP embQ Γ = ⨆ r : Γ.apex.Poset,
      edist (embP (Γ.leftHom.leftAdj r)) (embQ (Γ.rightHom.leftAdj r)) := by rfl

theorem interleavingCost_le_iff {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    {X : Type w} [EDist X] (embP : M.Poset → X) (embQ : N.Poset → X)
    (Γ : Interleaving M N) (c : ℝ≥0∞) :
    interleavingCost embP embQ Γ ≤ c ↔ ∀ r : Γ.apex.Poset,
      edist (embP (Γ.leftHom.leftAdj r)) (embQ (Γ.rightHom.leftAdj r)) ≤ c := by
  rw [interleavingCost_def, iSup_le_iff]

theorem interleavingCost_symm {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    {X : Type w} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    (embP : M.Poset → X) (embQ : N.Poset → X) (Γ : Interleaving M N) :
    interleavingCost embQ embP Γ.symm = interleavingCost embP embQ Γ := by
  simp only [interleavingCost_def, Interleaving.symm_leftHom, Interleaving.symm_rightHom,
    edist_comm]; rfl

/-- The *interleaving distance* $d_I(M, N) = \inf_\Gamma \|\Gamma\|$. -/
noncomputable def interleavingDist {K : Type u} [Field K] {X : Type w} [EDist X]
    (M N : PersistenceModule.{u, v} K) (embP : M.Poset → X) (embQ : N.Poset → X) : ℝ≥0∞ :=
  ⨅ Γ : Interleaving M N, interleavingCost embP embQ Γ

theorem interleavingDist_def {K : Type u} [Field K] {X : Type w} [EDist X]
    (M N : PersistenceModule.{u, v} K) (embP : M.Poset → X) (embQ : N.Poset → X) :
    interleavingDist M N embP embQ =
      ⨅ Γ : Interleaving M N, interleavingCost embP embQ Γ := by rfl

theorem interleavingDist_le_of_interleaving {K : Type u} [Field K] {X : Type w} [EDist X]
    {M N : PersistenceModule.{u, v} K} {embP : M.Poset → X} {embQ : N.Poset → X}
    (Γ : Interleaving M N) : interleavingDist M N embP embQ ≤ interleavingCost embP embQ Γ :=
  iInf_le _ Γ

theorem interleavingDist_comm {K : Type u} [Field K] {X : Type w} [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] (M N : PersistenceModule.{u, v} K)
    (embP : M.Poset → X) (embQ : N.Poset → X) :
    interleavingDist M N embP embQ = interleavingDist N M embQ embP := by
  apply le_antisymm <;> refine le_iInf fun Γ ↦
    (interleavingDist_le_of_interleaving Γ.symm).trans_eq (interleavingCost_symm _ _ Γ)

@[simp]
theorem interleavingDist_self {K : Type u} [Field K] {X : Type w} [TopologicalSpace X]
    [WeakPseudoEMetricSpace X] (M : PersistenceModule.{u, v} K) (embP : M.Poset → X) :
    interleavingDist M M embP embP = 0 := by
  refine le_antisymm ?_ bot_le
  exact (interleavingDist_le_of_interleaving ⟨M, 𝟙 M, 𝟙 M⟩).trans
    ((interleavingCost_le_iff embP embP ⟨M, 𝟙 M, 𝟙 M⟩ 0).mpr fun r ↦ by simp [edist_self])

end InterleavingDefs

/-! ### 2. Classical Interleavings and Remark 6.3 -/

section ClassicalInterleaving

/-- The $\varepsilon$-interleaving preordered set $[0, \infty] \times_\varepsilon \{0, 1\}$. -/
@[ext]
structure EpsInterleavingPoset (ε : ℝ≥0∞) : Type where
  /-- Coordinate $x \in [0, \infty]$. -/
  coord : ℝ≥0∞
  /-- Sheet index $t \in \{0, 1\}$. -/
  side : Bool

namespace EpsInterleavingPoset

/-- Order relation $(x, t) \le (y, s) \iff (t = s \wedge x \le y) \vee
(t \neq s \wedge x + \varepsilon \le y)$ on `EpsInterleavingPoset ε`. -/
instance instPreorder (ε : ℝ≥0∞) : Preorder (EpsInterleavingPoset ε) where
  le a b := (a.side = b.side ∧ a.coord ≤ b.coord) ∨ (a.side ≠ b.side ∧ a.coord + ε ≤ b.coord)
  le_refl _ := Or.inl ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rcases hbc with ⟨hs', hc'⟩ | ⟨hs', hc'⟩
    · exact Or.inl ⟨hs.trans hs', hc.trans hc'⟩
    · exact Or.inr ⟨hs ▸ hs', le_trans (add_le_add_left hc ε) hc'⟩
    · exact Or.inr ⟨hs' ▸ hs, hc.trans hc'⟩
    · refine Or.inl ⟨?_, (le_self_add.trans hc).trans (le_self_add.trans hc')⟩
      cases ha : a.side <;> cases hb : b.side <;> cases hc : c.side <;> simp_all

theorem le_iff {ε : ℝ≥0∞} (a b : EpsInterleavingPoset ε) :
    a ≤ b ↔ (a.side = b.side ∧ a.coord ≤ b.coord) ∨ (a.side ≠ b.side ∧ a.coord + ε ≤ b.coord) :=
  Iff.rfl

/-- Right-adjoint sheet inclusion $\iota_t : [0, \infty] \hookrightarrow
[0, \infty] \times_\varepsilon \{0, 1\}$. -/
def incl (ε : ℝ≥0∞) (t : Bool) (x : ℝ≥0∞) : EpsInterleavingPoset ε := ⟨x, t⟩

@[simp] theorem incl_coord (ε : ℝ≥0∞) (t : Bool) (x : ℝ≥0∞) : (incl ε t x).coord = x := by rfl
@[simp] theorem incl_side (ε : ℝ≥0∞) (t : Bool) (x : ℝ≥0∞) : (incl ε t x).side = t := by rfl

/-- Left-adjoint projection $\pi_t : [0, \infty] \times_\varepsilon \{0, 1\} \to [0, \infty]$. -/
def proj (ε : ℝ≥0∞) (t : Bool) (p : EpsInterleavingPoset ε) : ℝ≥0∞ :=
  if p.side = t then p.coord else p.coord + ε

@[simp] theorem proj_same (ε : ℝ≥0∞) (t : Bool) (x : ℝ≥0∞) : proj ε t (incl ε t x) = x := by
  dsimp only [proj, incl]; simp
theorem proj_ne (ε : ℝ≥0∞) {t s : Bool} (h : s ≠ t) (x : ℝ≥0∞) :
    proj ε t (incl ε s x) = x + ε := by dsimp only [proj, incl]; simp [h]

/-- Galois connection $\pi_t \dashv \iota_t$ (`main.tex:901`). -/
theorem galoisConnection (ε : ℝ≥0∞) (t : Bool) : GaloisConnection (proj ε t) (incl ε t) := by
  intro p y; dsimp only [proj, incl]; rw [le_iff]
  by_cases hs : p.side = t <;> simp [hs]

theorem monotone_incl (ε : ℝ≥0∞) (t : Bool) : Monotone (incl ε t) :=
  (galoisConnection ε t).monotone_u
theorem monotone_proj (ε : ℝ≥0∞) (t : Bool) : Monotone (proj ε t) :=
  (galoisConnection ε t).monotone_l

end EpsInterleavingPoset

/-- Classical $\varepsilon$-interleaving between functors
`M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat K`. -/
structure ClassicalEpsInterleaving {K : Type u} [Field K]
    (M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K) (ε : ℝ≥0∞) where
  /-- Functor $\Phi : [0,\infty] \times_\varepsilon \{0, 1\} \to \mathsf{Vec}_K$. -/
  functor : EpsInterleavingPoset ε ⥤ FGModuleCat.{u} K
  /-- Natural isomorphism $\Phi \circ \iota_0 \cong M_0$. -/
  leftIso : (EpsInterleavingPoset.monotone_incl ε false).functor ⋙ functor ≅ M₀
  /-- Natural isomorphism $\Phi \circ \iota_1 \cong M_1$. -/
  rightIso : (EpsInterleavingPoset.monotone_incl ε true).functor ⋙ functor ≅ M₁

/-- Classical interleaving distance (`main.tex:898`). -/
noncomputable def classicalInterleavingDist {K : Type u} [Field K]
    (M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : Nonempty (ClassicalEpsInterleaving M₀ M₁ ε)), ε

theorem classicalInterleavingDist_def {K : Type u} [Field K]
    (M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K) :
    classicalInterleavingDist M₀ M₁ =
      ⨅ (ε : ℝ≥0∞) (_ : Nonempty (ClassicalEpsInterleaving M₀ M₁ ε)), ε := by rfl

theorem classicalInterleavingDist_le {K : Type u} [Field K]
    {M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K} {ε : ℝ≥0∞} (Φ : ClassicalEpsInterleaving M₀ M₁ ε) :
    classicalInterleavingDist M₀ M₁ ≤ ε :=
  iInf₂_le ε ⟨Φ⟩

/-- One direction of Remark 6.3 (`main.tex:904–930`): any interleaving `Γ` in $\mathsf{PMod}$
induces a classical $\varepsilon$-interleaving of cost $\varepsilon = \|\Gamma\|$. -/
noncomputable def classicalEpsInterleavingOfInterleaving {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩) :
    ClassicalEpsInterleaving F₀ F₁ (interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ) := by
  let ε : ℝ≥0∞ := interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ
  let adj (p : EpsInterleavingPoset ε) : Γ.apex.Poset :=
    if p.side then Γ.rightHom.rightAdj p.coord else Γ.leftHom.rightAdj p.coord
  have hadj : Monotone adj := fun p q hpq ↦ by
    rcases hpq with ⟨hps, hpc⟩ | ⟨hps, hpc⟩
    · cases hb : p.side <;> have hq : q.side = p.side := hps.symm
      · simp only [adj, hb, hq, Bool.false_eq_true, ↓reduceIte]; exact Γ.leftHom.gc.monotone_u hpc
      · simp only [adj, hb, hq, ↓reduceIte]; exact Γ.rightHom.gc.monotone_u hpc
    · have hsup : ∀ r, edist (Γ.leftHom.leftAdj r) (Γ.rightHom.leftAdj r) ≤ ε := fun r ↦
        le_iSup (fun x ↦ edist (Γ.leftHom.leftAdj x) (Γ.rightHom.leftAdj x)) r
      cases hp : p.side
      · have hq : q.side = true := by cases hqb : q.side <;> simp_all
        simp only [adj, hp, hq, Bool.false_eq_true, ↓reduceIte]
        have hle := Γ.leftHom.gc.l_u_le p.coord
        have hhs := hsup (Γ.leftHom.rightAdj p.coord)
        rw [edist_comm] at hhs
        exact (Γ.rightHom.gc _ _).mp
          ((ENNReal.le_add_edist _ _).trans ((add_le_add hle hhs).trans hpc))
      · have hq : q.side = false := by cases hqb : q.side <;> simp_all
        simp only [adj, hp, hq, Bool.false_eq_true, ↓reduceIte]
        have hle := Γ.rightHom.gc.l_u_le p.coord
        have hhs := hsup (Γ.rightHom.rightAdj p.coord)
        exact (Γ.leftHom.gc _ _).mp
          ((ENNReal.le_add_edist _ _).trans ((add_le_add hle hhs).trans hpc))
  have hcompL : (EpsInterleavingPoset.monotone_incl ε false).functor ⋙ hadj.functor =
      Γ.leftHom.gc.monotone_u.functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hcompR : (EpsInterleavingPoset.monotone_incl ε true).functor ⋙ hadj.functor =
      Γ.rightHom.gc.monotone_u.functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  exact
    { functor := hadj.functor ⋙ Γ.apex.functor
      leftIso := (Functor.associator _ _ _).symm ≪≫
        eqToIso (congrArg (· ⋙ Γ.apex.functor) hcompL) ≪≫ Γ.leftHom.iso_exists.some
      rightIso := (Functor.associator _ _ _).symm ≪≫
        eqToIso (congrArg (· ⋙ Γ.apex.functor) hcompR) ≪≫ Γ.rightHom.iso_exists.some }

private theorem iso_of_classicalEpsInterleaving_zero {K : Type u} [Field K]
    {M₀ M₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K} (Φ : ClassicalEpsInterleaving M₀ M₁ 0) :
    Nonempty (M₀ ≅ M₁) := by
  have h01 : (EpsInterleavingPoset.monotone_incl 0 false).functor ⋙ Φ.functor ≅
      (EpsInterleavingPoset.monotone_incl 0 true).functor ⋙ Φ.functor :=
    NatIso.ofComponents (fun x ↦ Φ.functor.mapIso
        { hom := homOfLE ((EpsInterleavingPoset.le_iff _ _).mpr (Or.inr ⟨by simp, by simp⟩))
          inv := homOfLE ((EpsInterleavingPoset.le_iff _ _).mpr (Or.inr ⟨by simp, by simp⟩)) })
      fun {x y} f ↦ by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.mapIso_hom]
        rw [← Φ.functor.map_comp, ← Φ.functor.map_comp]
        exact congrArg Φ.functor.map (Subsingleton.elim _ _)
  exact ⟨Φ.leftIso.symm ≪≫ h01 ≪≫ Φ.rightIso⟩

private inductive FinEpsQ (U : Finset ℝ≥0) (ε₀ : ℝ≥0) : Type
  | node (u : U) (side : Bool) : FinEpsQ U ε₀ | finTop : FinEpsQ U ε₀ | infty : FinEpsQ U ε₀

namespace FinEpsQ

private def leRel {U : Finset ℝ≥0} (ε₀ : ℝ≥0) : FinEpsQ U ε₀ → FinEpsQ U ε₀ → Prop
  | node u s, node v t => (s = t ∧ u.1 ≤ v.1) ∨ (s ≠ t ∧ u.1 + ε₀ ≤ v.1)
  | node _ _, finTop | node _ _, infty | finTop, finTop | finTop, infty | infty, infty => True
  | _, _ => False

private instance instPartialOrder {U : Finset ℝ≥0} {ε₀ : ℝ≥0} [hε : Fact (0 < ε₀)] :
    PartialOrder (FinEpsQ U ε₀) where
  le := leRel ε₀
  le_refl x := by cases x with | node _ _ => exact Or.inl ⟨rfl, le_rfl⟩ | _ => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · rcases hxy with ⟨hst, huv⟩ | ⟨hst, huv⟩ <;> rcases hyz with ⟨htr, hvw⟩ | ⟨htr, hvw⟩
      · exact Or.inl ⟨hst.trans htr, huv.trans hvw⟩
      · exact Or.inr ⟨hst ▸ htr, le_trans (add_le_add_left huv ε₀) hvw⟩
      · exact Or.inr ⟨htr ▸ hst, huv.trans hvw⟩
      · refine Or.inl ⟨?_, (le_self_add.trans huv).trans (le_self_add.trans hvw)⟩
        cases ‹Bool› <;> cases ‹Bool› <;> cases ‹Bool› <;> simp_all
    all_goals first | exact False.elim hxy | exact False.elim hyz | trivial
  le_antisymm x y hxy hyx := by
    cases x with
    | node u s =>
      cases y with
      | node v t =>
        rcases hxy with ⟨hst, huv⟩ | ⟨hst, huv⟩ <;> rcases hyx with ⟨hts, hvu⟩ | ⟨hts, hvu⟩
        · subst hst; congr; exact Subtype.ext (le_antisymm huv hvu)
        · exact absurd hst.symm hts
        · exact absurd hts.symm hst
        · have hlt : u.1 < u.1 + ε₀ + ε₀ :=
            (lt_add_of_pos_right u.1 hε.out).trans (lt_add_of_pos_right (u.1 + ε₀) hε.out)
          exact False.elim (hlt.not_ge ((add_le_add_left huv ε₀).trans hvu))
      | _ => exact False.elim hyx
    | finTop => cases y <;> first | exact False.elim hxy | exact False.elim hyx | rfl
    | infty => cases y <;> first | exact False.elim hxy | rfl

private theorem le_iff {U : Finset ℝ≥0} {ε₀ : ℝ≥0} [Fact (0 < ε₀)]
    (a b : FinEpsQ U ε₀) : a ≤ b ↔ leRel ε₀ a b := Iff.rfl

private instance instFinite {U : Finset ℝ≥0} {ε₀ : ℝ≥0} : Finite (FinEpsQ U ε₀) :=
  let f : FinEpsQ U ε₀ → Option (Option (U × Bool)) :=
    fun | .node u s => some (some (u, s)) | .finTop => some none | .infty => none
  Finite.of_injective f fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl

end FinEpsQ

private inductive FinBase (U : Finset ℝ≥0) : Type
  | node (u : U) : FinBase U | finTop : FinBase U | infty : FinBase U

namespace FinBase

private def leRel {U : Finset ℝ≥0} : FinBase U → FinBase U → Prop
  | node u, node v => u.1 ≤ v.1
  | node _, finTop | node _, infty | finTop, finTop | finTop, infty | infty, infty => True
  | _, _ => False

private instance instPartialOrder {U : Finset ℝ≥0} : PartialOrder (FinBase U) where
  le := leRel
  le_refl x := by cases x with | node _ => exact le_rfl | _ => trivial
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    · exact le_trans hxy hyz
    all_goals first | exact False.elim hxy | exact False.elim hyz | trivial
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    · congr; exact Subtype.ext (le_antisymm hxy hyx)
    all_goals first | exact False.elim hxy | exact False.elim hyx | rfl

end FinBase

private theorem isIso_functor_map_of_no_jump {K : Type u} [Field K]
    {S : Type} [PartialOrder S] {α : S → ℝ≥0∞} {β : ℝ≥0∞ → S}
    (gc : GaloisConnection α β) {M' : S ⥤ FGModuleCat.{u} K}
    {M : ℝ≥0∞ ⥤ FGModuleCat.{u} K} (e : gc.monotone_u.functor ⋙ M' ≅ M)
    {a b : ℝ≥0∞} (hab : a ≤ b) (hb : b ≠ ⊤)
    (hnojump : ∀ s : S, α s ≠ ⊤ → α s ≤ b → α s ≤ a) : IsIso (M.map (homOfLE hab)) := by
  have hβ_eq : β a = β b := le_antisymm (gc.monotone_u hab)
    ((gc (β b) a).mp (hnojump (β b)
      (lt_of_le_of_lt (gc.l_u_le b) (lt_top_iff_ne_top.mpr hb)).ne (gc.l_u_le b)))
  have : IsIso (gc.monotone_u.functor.map (homOfLE hab)) :=
    ⟨⟨homOfLE hβ_eq.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have : IsIso ((gc.monotone_u.functor ⋙ M').map (homOfLE hab)) := Functor.map_isIso M' _
  have : IsIso (e.hom.app a ≫ M.map (homOfLE hab)) := by
    rw [← e.hom.naturality (homOfLE hab)]; infer_instance
  exact IsIso.of_isIso_comp_left (e.hom.app a) (M.map (homOfLE hab))

private noncomputable def finEpsMax (U : Finset ℝ≥0) (h0U : 0 ∈ U) (x : ℝ≥0) : U :=
  let S := U.filter (· ≤ x)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0U, bot_le⟩⟩
  ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).1⟩

private theorem finEpsMax_le (U : Finset ℝ≥0) (h0U : 0 ∈ U) (x : ℝ≥0) :
    (finEpsMax U h0U x).1 ≤ x :=
  (Finset.mem_filter.mp
    (Finset.max'_mem (U.filter (· ≤ x)) ⟨0, Finset.mem_filter.mpr ⟨h0U, bot_le⟩⟩)).2

private theorem le_finEpsMax (U : Finset ℝ≥0) (h0U : 0 ∈ U) {x u : ℝ≥0}
    (hu : u ∈ U) (hux : u ≤ x) : u ≤ (finEpsMax U h0U x).1 :=
  Finset.le_max' (U.filter (· ≤ x)) u (Finset.mem_filter.mpr ⟨hu, hux⟩)

private noncomputable def finBaseOf (B : ℝ≥0) (U : Finset ℝ≥0) (h0U : 0 ∈ U) (x : ℝ≥0∞) :
    FinBase U :=
  if x = ⊤ then .infty else if B ≤ x.toNNReal then .finTop else .node (finEpsMax U h0U x.toNNReal)

private def finBaseToFinEps (i : Bool) (U : Finset ℝ≥0) (ε₀ : ℝ≥0) : FinBase U → FinEpsQ U ε₀
  | .node u => .node u i | .finTop => .finTop | .infty => .infty

private theorem finBaseToFinEps_mono (i : Bool) (U : Finset ℝ≥0) (ε₀ : ℝ≥0) [Fact (0 < ε₀)] :
    Monotone (finBaseToFinEps i U ε₀) := fun a b hab ↦ by
  cases a <;> cases b <;> first | exact False.elim hab | exact Or.inl ⟨rfl, hab⟩ | trivial

private def finBaseToENNReal (B : ℝ≥0) {U : Finset ℝ≥0} : FinBase U → ℝ≥0∞
  | .node u => (u.1 : ℝ≥0∞) | .finTop => (B : ℝ≥0∞) | .infty => ⊤

private theorem finBaseToENNReal_mono (B : ℝ≥0) {U : Finset ℝ≥0} (hUB : ∀ u ∈ U, u < B) :
    Monotone (finBaseToENNReal (U := U) B) := fun a b hab ↦ by
  cases a <;> cases b <;> first | exact False.elim hab | exact le_top | exact le_rfl |
    exact ENNReal.coe_le_coe.mpr hab |
    exact ENNReal.coe_le_coe.mpr (hUB _ (Subtype.coe_prop _)).le

private theorem finBaseToENNReal_le (B : ℝ≥0) {U : Finset ℝ≥0} (h0U : 0 ∈ U) (x : ℝ≥0∞) :
    finBaseToENNReal B (finBaseOf B U h0U x) ≤ x := by
  dsimp only [finBaseOf]; split_ifs with hx hBx
  · subst hx; exact le_rfl
  · exact ENNReal.coe_toNNReal hx ▸ ENNReal.coe_le_coe.mpr hBx
  · exact ENNReal.coe_toNNReal hx ▸ ENNReal.coe_le_coe.mpr (finEpsMax_le U h0U x.toNNReal)

private theorem finBaseOf_mono (B : ℝ≥0) {U : Finset ℝ≥0} (h0U : 0 ∈ U) :
    Monotone (finBaseOf B U h0U) := fun x y hxy ↦ by
  dsimp only [finBaseOf]; by_cases hx : x = ⊤
  · subst hx; cases top_unique hxy; exact le_rfl
  · by_cases hy : y = ⊤
    · subst hy; simp only [hx, ↓reduceIte]; split_ifs <;> trivial
    · simp only [hx, hy, ↓reduceIte]; have hxy' := ENNReal.toNNReal_mono hy hxy
      split_ifs with hBx hBy
      · exact le_rfl
      · exact False.elim (hBy (hBx.trans hxy'))
      · trivial
      · exact le_finEpsMax U h0U (finEpsMax U h0U x.toNNReal).2 ((finEpsMax_le U h0U _).trans hxy')

private def finEpsF (i : Bool) (ε₀ B : ℝ≥0) {U : Finset ℝ≥0} : FinEpsQ U ε₀ → ℝ≥0∞
  | .node u s => if s = i then (u.1 : ℝ≥0∞) else (min (u.1 + ε₀) B : ℝ≥0∞)
  | .finTop => (B : ℝ≥0∞) | .infty => ⊤

private noncomputable def finEpsG (i : Bool) (B : ℝ≥0) (U : Finset ℝ≥0) (h0U : 0 ∈ U)
    (ε₀ : ℝ≥0) (x : ℝ≥0∞) : FinEpsQ U ε₀ :=
  finBaseToFinEps i U ε₀ (finBaseOf B U h0U x)

private theorem finEps_gc (i : Bool) {ε₀ B : ℝ≥0} [Fact (0 < ε₀)] {U : Finset ℝ≥0}
    (h0U : 0 ∈ U) (hUB : ∀ u ∈ U, u < B) (hUcl : ∀ u ∈ U, u + ε₀ < B → u + ε₀ ∈ U) :
    GaloisConnection (finEpsF i ε₀ B (U := U)) (finEpsG i B U h0U ε₀) := by
  intro q x; by_cases hx : x = ⊤
  · subst hx
    cases q <;> simp [finEpsF, finEpsG, finBaseOf, finBaseToFinEps, FinEpsQ.le_iff, FinEpsQ.leRel]
  · have hcoe : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
    rcases le_or_gt B x.toNNReal with hBr | hrB
    · have hg : finEpsG i B U h0U ε₀ x = .finTop := by
        simp [finEpsG, finBaseOf, finBaseToFinEps, hx, hBr]
      rw [hg]; cases q with
      | node u s =>
        by_cases hsi : s = i <;>
          simp only [finEpsF, hsi, FinEpsQ.le_iff, FinEpsQ.leRel, ↓reduceIte, iff_true]
        · exact hcoe ▸ ENNReal.coe_le_coe.mpr ((hUB u.1 u.2).le.trans hBr)
        · exact hcoe ▸ ENNReal.coe_le_coe.mpr ((min_le_right _ B).trans hBr)
      | finTop =>
        simp only [finEpsF, FinEpsQ.le_iff, FinEpsQ.leRel, iff_true]
        exact hcoe ▸ ENNReal.coe_le_coe.mpr hBr
      | infty => simp [finEpsF, hx, FinEpsQ.le_iff, FinEpsQ.leRel]
    · have hg : finEpsG i B U h0U ε₀ x = .node (finEpsMax U h0U x.toNNReal) i := by
        simp [finEpsG, finBaseOf, finBaseToFinEps, hx, hrB.not_ge]
      rw [hg]; cases q with
      | node u s =>
        by_cases hsi : s = i
        · subst hsi; simp only [finEpsF, ↓reduceIte, FinEpsQ.le_iff, FinEpsQ.leRel, true_and,
            ne_self_iff_false, false_and, or_false]
          exact ⟨fun h ↦ le_finEpsMax U h0U u.2 (ENNReal.coe_le_coe.mp (hcoe.symm ▸ h)),
            fun h ↦ hcoe ▸ ENNReal.coe_le_coe.mpr (h.trans (finEpsMax_le U h0U _))⟩
        · simp only [finEpsF, hsi, ↓reduceIte, FinEpsQ.le_iff, FinEpsQ.leRel, false_and,
            false_or, ne_eq, not_false_eq_true, true_and]
          refine ⟨fun h ↦ ?_, fun h ↦ hcoe ▸ ENNReal.coe_le_coe.mpr
            ((min_le_left _ B).trans (h.trans (finEpsMax_le U h0U _)))⟩
          have hm : min (u.1 + ε₀) B ≤ x.toNNReal := ENNReal.coe_le_coe.mp (hcoe.symm ▸ h)
          rcases min_cases (u.1 + ε₀) B with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact le_finEpsMax U h0U (hUcl u.1 u.2 ((h1 ▸ hm).trans_lt hrB)) (h1 ▸ hm)
          · exact absurd (h1 ▸ hm) hrB.not_ge
      | finTop =>
        simp only [finEpsF, FinEpsQ.le_iff, FinEpsQ.leRel]
        exact ⟨fun h ↦ absurd (ENNReal.coe_le_coe.mp (hcoe.symm ▸ h)) hrB.not_ge, False.elim⟩
      | infty => simp [finEpsF, hx, FinEpsQ.le_iff, FinEpsQ.leRel]

private def finEpsIotaFun (ε₀ B : ℝ≥0) {U : Finset ℝ≥0} :
    FinEpsQ U ε₀ → EpsInterleavingPoset (ε₀ : ℝ≥0∞)
  | .node u s => ⟨(u.1 : ℝ≥0∞), s⟩
  | .finTop => ⟨((B + ε₀ : ℝ≥0) : ℝ≥0∞), false⟩ | .infty => ⟨⊤, false⟩

private theorem finEpsIota_mono (ε₀ B : ℝ≥0) {U : Finset ℝ≥0} [Fact (0 < ε₀)]
    (hUB : ∀ u ∈ U, u < B) : Monotone (finEpsIotaFun ε₀ B (U := U)) := fun x y hxy ↦ by
  rw [EpsInterleavingPoset.le_iff]
  cases x <;> cases y
  · rcases hxy with ⟨hst, huv⟩ | ⟨hst, huv⟩
    · exact Or.inl ⟨hst, ENNReal.coe_le_coe.mpr huv⟩
    · exact Or.inr ⟨hst, by
        simpa [finEpsIotaFun, ENNReal.coe_add] using ENNReal.coe_le_coe.mpr huv⟩
  · cases ‹Bool›
    · exact Or.inl ⟨rfl, ENNReal.coe_le_coe.mpr ((hUB _ (Subtype.coe_prop _)).le.trans le_self_add)⟩
    · exact Or.inr ⟨Bool.false_ne_true.symm, by
        simpa [finEpsIotaFun, ENNReal.coe_add] using
          ENNReal.coe_le_coe.mpr (add_le_add_right (hUB _ (Subtype.coe_prop _)).le ε₀)⟩
  · cases ‹Bool› <;> [exact Or.inl ⟨rfl, le_top⟩; exact Or.inr ⟨Bool.false_ne_true.symm, le_top⟩]
  all_goals first | exact False.elim hxy | exact Or.inl ⟨rfl, le_rfl⟩ | exact Or.inl ⟨rfl, le_top⟩

private theorem isIso_of_comp_isIso {C : Type*} [Category C] {A B D E : C}
    (m₁ : A ⟶ B) (m₂ : B ⟶ D) (m₃ : D ⟶ E) [IsIso (m₁ ≫ m₂)] [IsIso (m₂ ≫ m₃)] : IsIso m₁ := by
  let L : D ⟶ B := inv (m₁ ≫ m₂) ≫ m₁; let R : D ⟶ B := m₃ ≫ inv (m₂ ≫ m₃)
  have hLm : L ≫ m₂ = 𝟙 D := by simp [L]
  have hmR : m₂ ≫ R = 𝟙 B := by simp [R, ← Category.assoc]
  have hLR : L = R := by calc L = L ≫ 𝟙 B := (Category.comp_id L).symm
    _ = L ≫ (m₂ ≫ R) := by rw [hmR]
    _ = R := by rw [← Category.assoc, hLm, Category.id_comp]
  have : IsIso m₂ := ⟨⟨R, hmR, hLR ▸ hLm⟩⟩
  rw [show m₁ = (m₁ ≫ m₂) ≫ inv m₂ by simp]; infer_instance

private theorem isIso_comp_from_natIso {K : Type u} [Field K] {P Q : Type} [Preorder P]
    [Preorder Q] {Φ : P ⥤ FGModuleCat.{u} K} {F : Q ⥤ FGModuleCat.{u} K}
    {g : Q ⥤ P} (e : g ⋙ Φ ≅ F) {a b : Q} (hab : a ≤ b)
    [IsIso (F.map (homOfLE hab))] {c : P} (m₁ : g.obj a ⟶ c) (m₂ : c ⟶ g.obj b) :
    IsIso (Φ.map m₁ ≫ Φ.map m₂) := by
  have hcomp : Φ.map m₁ ≫ Φ.map m₂ = e.hom.app a ≫ F.map (homOfLE hab) ≫ e.inv.app b := by
    rw [← Φ.map_comp, Subsingleton.elim (m₁ ≫ m₂) (g.map (homOfLE hab))]
    have hnat := e.hom.naturality (homOfLE hab)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    calc Φ.map (g.map (homOfLE hab))
        = (Φ.map (g.map (homOfLE hab)) ≫ e.hom.app b) ≫ e.inv.app b := by simp
      _ = (e.hom.app a ≫ F.map (homOfLE hab)) ≫ e.inv.app b := by rw [hnat]
      _ = e.hom.app a ≫ F.map (homOfLE hab) ≫ e.inv.app b := Category.assoc _ _ _
  rw [hcomp]; infer_instance

private theorem map_homOfLE_eq {P : Type*} [Preorder P] {C : Type*} [Category C]
    (F : P ⥤ C) {a a' b b' : P} (ha : a = a') (hb : b = b') (hab : a ≤ b) (hab' : a' ≤ b') :
    F.map (homOfLE hab) =
      eqToHom (congrArg F.obj ha) ≫ F.map (homOfLE hab') ≫ eqToHom (congrArg F.obj hb.symm) := by
  subst ha; subst hb; simp [Subsingleton.elim (homOfLE hab) (homOfLE hab')]

private noncomputable def finBaseIsoFunctor {K : Type u} [Field K]
    (B : ℝ≥0) {U : Finset ℝ≥0} (h0U : 0 ∈ U) (hUB : ∀ u ∈ U, u < B)
    (F : ℝ≥0∞ ⥤ FGModuleCat.{u} K)
    (hstep : ∀ r : ℝ≥0,
      IsIso (F.map (homOfLE (ENNReal.coe_le_coe.mpr (finEpsMax_le U h0U r)))))
    (htail : ∀ {a b : ℝ≥0}, B ≤ a → ∀ hab : a ≤ b,
      IsIso (F.map (homOfLE (ENNReal.coe_le_coe.mpr hab)))) :
    (finBaseOf_mono B h0U).functor ⋙ (finBaseToENNReal_mono B hUB).functor ⋙ F ≅ F := by
  have hiso : ∀ x : ℝ≥0∞, IsIso (F.map (homOfLE (finBaseToENNReal_le B h0U x))) := fun x ↦ by
    by_cases hx : x = ⊤
    · subst hx
      rw [map_homOfLE_eq F (by simp [finBaseOf, finBaseToENNReal]) rfl _ le_rfl,
        Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), F.map_id]; infer_instance
    · by_cases hBx : B ≤ x.toNNReal
      · have := htail le_rfl hBx
        rw [map_homOfLE_eq F (by simp [finBaseOf, finBaseToENNReal, hx, hBx])
          (ENNReal.coe_toNNReal hx).symm _ (ENNReal.coe_le_coe.mpr hBx)]; infer_instance
      · have := hstep x.toNNReal
        rw [map_homOfLE_eq F (by simp [finBaseOf, finBaseToENNReal, hx, hBx])
          (ENNReal.coe_toNNReal hx).symm _
          (ENNReal.coe_le_coe.mpr (finEpsMax_le U h0U x.toNNReal))]; infer_instance
  exact NatIso.ofComponents
    (fun x ↦ @asIso _ _ _ _ (F.map (homOfLE (finBaseToENNReal_le B h0U x))) (hiso x))
    fun {x y} f ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, asIso_hom]
      rw [← F.map_comp, ← F.map_comp]; exact congrArg F.map (Subsingleton.elim _ _)

private structure FinEpsGrid (ε₀ B : ℝ≥0) where
  U : Finset ℝ≥0
  h0U : 0 ∈ U
  hUB : ∀ u ∈ U, u < B
  hUcl : ∀ u ∈ U, u + ε₀ < B → u + ε₀ ∈ U

private structure FinJumpWitness {K : Type u} [Field K]
    (U : Finset ℝ≥0) (F : ℝ≥0∞ ⥤ FGModuleCat.{u} K) where
  S : Type
  instS : PartialOrder S
  α : S → ℝ≥0∞
  β : ℝ≥0∞ → S
  gc : GaloisConnection α β
  M' : S ⥤ FGModuleCat.{u} K
  iso : gc.monotone_u.functor ⋙ M' ≅ F
  jumps : ∀ s : S, α s ≠ ⊤ → ∃ u ∈ U, (u : ℝ≥0∞) = α s

private theorem finEps_step_isIso {K : Type u} [Field K] {U : Finset ℝ≥0} (h0U : 0 ∈ U)
    {F : ℝ≥0∞ ⥤ FGModuleCat.{u} K} (w : FinJumpWitness U F) (r : ℝ≥0) :
    IsIso (F.map (homOfLE (ENNReal.coe_le_coe.mpr (finEpsMax_le U h0U r)))) := by
  let _ := w.instS
  refine isIso_functor_map_of_no_jump w.gc w.iso _ ENNReal.coe_ne_top fun s hs hsr ↦ ?_
  obtain ⟨u, huU, hu_eq⟩ := w.jumps s hs; rw [← hu_eq] at hsr ⊢
  exact ENNReal.coe_le_coe.mpr (le_finEpsMax U h0U huU (ENNReal.coe_le_coe.mp hsr))

private theorem finEps_tail_isIso {K : Type u} [Field K] {B : ℝ≥0} {U : Finset ℝ≥0}
    (hUB : ∀ u ∈ U, u < B) {F : ℝ≥0∞ ⥤ FGModuleCat.{u} K} (w : FinJumpWitness U F)
    {a b : ℝ≥0} (ha : B ≤ a) (hab : a ≤ b) :
    IsIso (F.map (homOfLE (ENNReal.coe_le_coe.mpr hab))) := by
  let _ := w.instS
  refine isIso_functor_map_of_no_jump w.gc w.iso _ ENNReal.coe_ne_top fun s hs _ ↦ ?_
  obtain ⟨u, huU, hu_eq⟩ := w.jumps s hs; rw [← hu_eq]
  exact ENNReal.coe_le_coe.mpr ((hUB u huU).le.trans ha)

private noncomputable def finEpsInterleaving {K : Type u} [Field K]
    {ε₀ B : ℝ≥0} (hε : 0 < ε₀) (G : FinEpsGrid ε₀ B) {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁)
    (Φ : ClassicalEpsInterleaving F₀ F₁ (ε₀ : ℝ≥0∞))
    (w₀ : FinJumpWitness G.U F₀) (w₁ : FinJumpWitness G.U F₁) :
    Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩ := by
  have : Fact (0 < ε₀) := ⟨hε⟩
  let ι := finEpsIota_mono ε₀ B G.hUB
  let ΓF : FinEpsQ G.U ε₀ ⥤ FGModuleCat.{u} K := ι.functor ⋙ Φ.functor
  let hgc₀ := finEps_gc (B := B) false G.h0U G.hUB G.hUcl
  let hgc₁ := finEps_gc (B := B) true G.h0U G.hUB G.hUcl
  have hBε : (B : ℝ≥0∞) ≤ ((B + ε₀ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_self_add
  have : IsIso (F₀.map (homOfLE hBε)) := finEps_tail_isIso G.hUB w₀ le_rfl le_self_add
  have hbase₀ : (finBaseToFinEps_mono false G.U ε₀).functor ⋙ ΓF ≅
      (finBaseToENNReal_mono B G.hUB).functor ⋙ F₀ := by
    refine NatIso.ofComponents
      (fun | .node u => Φ.leftIso.app (u.1 : ℝ≥0∞)
           | .finTop => Φ.leftIso.app ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≪≫
               (asIso (F₀.map (homOfLE hBε))).symm
           | .infty => Φ.leftIso.app ⊤)
      fun {a b} f ↦ ?_
    cases a <;> cases b <;> try exact False.elim f.le
    · exact Φ.leftIso.hom.naturality (homOfLE (ENNReal.coe_le_coe.mpr f.le))
    · rename_i u
      have huB : (u.1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (G.hUB u.1 u.2).le
      change Φ.functor.map ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.map
            (homOfLE (huB.trans hBε))) ≫
          (Φ.leftIso.hom.app ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≫ inv (F₀.map (homOfLE hBε))) =
        Φ.leftIso.hom.app (u.1 : ℝ≥0∞) ≫ F₀.map (homOfLE huB)
      have hnt := Φ.leftIso.hom.naturality (homOfLE (huB.trans hBε))
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnt
      have heq : F₀.map (homOfLE (huB.trans hBε)) =
          F₀.map (homOfLE huB) ≫ F₀.map (homOfLE hBε) := by
        rw [← F₀.map_comp]; exact congrArg F₀.map (Subsingleton.elim _ _)
      rw [← Category.assoc, hnt, Category.assoc, heq, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    · exact Φ.leftIso.hom.naturality (homOfLE (le_top : (_ : ℝ≥0∞) ≤ ⊤))
    · change Φ.functor.map (𝟙 ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.obj
            ((B + ε₀ : ℝ≥0) : ℝ≥0∞))) ≫
          (Φ.leftIso.hom.app ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≫ inv (F₀.map (homOfLE hBε))) =
        (Φ.leftIso.hom.app ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≫ inv (F₀.map (homOfLE hBε))) ≫
          F₀.map (𝟙 (B : ℝ≥0∞))
      rw [Φ.functor.map_id, F₀.map_id, Category.id_comp, Category.comp_id]
    · have h1 : ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≤ ⊤ := le_top; have h2 : (B : ℝ≥0∞) ≤ ⊤ := le_top
      change Φ.functor.map ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.map
            (homOfLE h1)) ≫ Φ.leftIso.hom.app ⊤ =
        (Φ.leftIso.hom.app ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≫ inv (F₀.map (homOfLE hBε))) ≫
          F₀.map (homOfLE h2)
      have hnt := Φ.leftIso.hom.naturality (homOfLE h1)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnt
      rw [hnt, Category.assoc]; congr 1
      rw [IsIso.eq_inv_comp, ← F₀.map_comp]; exact congrArg F₀.map (Subsingleton.elim _ _)
    · change Φ.functor.map (𝟙 ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.obj
            ⊤)) ≫ Φ.leftIso.hom.app ⊤ = Φ.leftIso.hom.app ⊤ ≫ F₀.map (𝟙 ⊤)
      rw [Φ.functor.map_id, F₀.map_id, Category.id_comp, Category.comp_id]
  have hB12 : (B : ℝ≥0∞) ≤ ((B + 2 * ε₀ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_self_add
  have hB13_nn : B + ε₀ ≤ B + 3 * ε₀ :=
    add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0) ≤ 3))
  have hB13 : ((B + ε₀ : ℝ≥0) : ℝ≥0∞) ≤ ((B + 3 * ε₀ : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr hB13_nn
  have : IsIso (F₁.map (homOfLE hB12)) := finEps_tail_isIso G.hUB w₁ le_rfl le_self_add
  have : IsIso (F₀.map (homOfLE hB13)) := finEps_tail_isIso G.hUB w₀ le_self_add hB13_nn
  let pB1 := (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.obj (B : ℝ≥0∞)
  let pB2 := (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.obj
    ((B + ε₀ : ℝ≥0) : ℝ≥0∞)
  let pB3 := (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.obj
    ((B + 2 * ε₀ : ℝ≥0) : ℝ≥0∞)
  let pB4 := (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) false).functor.obj
    ((B + 3 * ε₀ : ℝ≥0) : ℝ≥0∞)
  have hp12 : pB1 ≤ pB2 := (EpsInterleavingPoset.le_iff _ _).mpr
    (Or.inr ⟨Bool.false_ne_true.symm,
      by simp [pB1, pB2, EpsInterleavingPoset.incl, ENNReal.coe_add]⟩)
  have hp23 : pB2 ≤ pB3 := (EpsInterleavingPoset.le_iff _ _).mpr
    (Or.inr ⟨Bool.false_ne_true, by
      simpa [pB2, pB3, EpsInterleavingPoset.incl, ENNReal.coe_add] using
        ENNReal.coe_le_coe.mpr (le_of_eq (by ring) : B + ε₀ + ε₀ ≤ B + 2 * ε₀)⟩)
  have hp34 : pB3 ≤ pB4 := (EpsInterleavingPoset.le_iff _ _).mpr
    (Or.inr ⟨Bool.false_ne_true.symm, by
      simpa [pB3, pB4, EpsInterleavingPoset.incl, ENNReal.coe_add] using
        ENNReal.coe_le_coe.mpr (le_of_eq (by ring) : B + 2 * ε₀ + ε₀ ≤ B + 3 * ε₀)⟩)
  let m₁ := Φ.functor.map (homOfLE hp12); let m₂ := Φ.functor.map (homOfLE hp23)
  let m₃ := Φ.functor.map (homOfLE hp34)
  have : IsIso (m₁ ≫ m₂) := isIso_comp_from_natIso Φ.rightIso hB12 (homOfLE hp12) (homOfLE hp23)
  have : IsIso (m₂ ≫ m₃) := isIso_comp_from_natIso Φ.leftIso hB13 (homOfLE hp23) (homOfLE hp34)
  have : IsIso m₁ := isIso_of_comp_isIso m₁ m₂ m₃
  let isoTopFT : (⟨⊤, false⟩ : EpsInterleavingPoset (ε₀ : ℝ≥0∞)) ≅
      (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.obj ⊤ :=
    { hom := homOfLE ((EpsInterleavingPoset.le_iff _ _).mpr (Or.inr ⟨by simp, by simp⟩))
      inv := homOfLE ((EpsInterleavingPoset.le_iff _ _).mpr (Or.inr ⟨by simp, by simp⟩)) }
  have hbase₁ : (finBaseToFinEps_mono true G.U ε₀).functor ⋙ ΓF ≅
      (finBaseToENNReal_mono B G.hUB).functor ⋙ F₁ := by
    refine NatIso.ofComponents
      (fun | .node u => Φ.rightIso.app (u.1 : ℝ≥0∞)
           | .finTop => (asIso m₁).symm ≪≫ Φ.rightIso.app (B : ℝ≥0∞)
           | .infty => Φ.functor.mapIso isoTopFT ≪≫ Φ.rightIso.app ⊤)
      fun {a b} f ↦ ?_
    cases a <;> cases b <;> try exact False.elim f.le
    · exact Φ.rightIso.hom.naturality (homOfLE (ENNReal.coe_le_coe.mpr f.le))
    · rename_i u
      have huB : (u.1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (G.hUB u.1 u.2).le
      have hu1 : (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.obj (u.1 : ℝ≥0∞) ≤
          pB1 := EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true huB
      have hu12 := hu1.trans hp12
      change Φ.functor.map (homOfLE hu12) ≫ (inv m₁ ≫ Φ.rightIso.hom.app (B : ℝ≥0∞)) =
        Φ.rightIso.hom.app (u.1 : ℝ≥0∞) ≫ F₁.map (homOfLE huB)
      have hfac : Φ.functor.map (homOfLE hu12) = Φ.functor.map (homOfLE hu1) ≫ m₁ := by
        change _ = Φ.functor.map (homOfLE hu1) ≫ Φ.functor.map (homOfLE hp12)
        rw [← Φ.functor.map_comp]; exact congrArg Φ.functor.map (Subsingleton.elim _ _)
      rw [hfac, ← Category.assoc, Category.assoc _ m₁, IsIso.hom_inv_id, Category.comp_id]
      exact Φ.rightIso.hom.naturality (homOfLE huB)
    · rename_i u
      have huInf : (EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.obj
          (u.1 : ℝ≥0∞) ≤ ⟨⊤, false⟩ :=
        (EpsInterleavingPoset.le_iff _ _).mpr (Or.inr ⟨Bool.false_ne_true.symm, le_top⟩)
      have huTop : (u.1 : ℝ≥0∞) ≤ ⊤ := le_top
      change Φ.functor.map (homOfLE huInf) ≫ (Φ.functor.map isoTopFT.hom ≫ Φ.rightIso.hom.app ⊤) =
        Φ.rightIso.hom.app (u.1 : ℝ≥0∞) ≫ F₁.map (homOfLE huTop)
      have hfac : Φ.functor.map (homOfLE huInf) ≫ Φ.functor.map isoTopFT.hom =
          Φ.functor.map ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.map
            (homOfLE huTop)) := by
        rw [← Φ.functor.map_comp]; exact congrArg Φ.functor.map (Subsingleton.elim _ _)
      rw [← Category.assoc, hfac]; exact Φ.rightIso.hom.naturality (homOfLE huTop)
    · change Φ.functor.map (𝟙 pB2) ≫ (inv m₁ ≫ Φ.rightIso.hom.app (B : ℝ≥0∞)) =
        (inv m₁ ≫ Φ.rightIso.hom.app (B : ℝ≥0∞)) ≫ F₁.map (𝟙 (B : ℝ≥0∞))
      rw [Φ.functor.map_id, F₁.map_id, Category.id_comp, Category.comp_id]
    · have hBInf : pB2 ≤ ⟨⊤, false⟩ := (EpsInterleavingPoset.le_iff _ _).mpr (Or.inl ⟨rfl, le_top⟩)
      have hBTop : (B : ℝ≥0∞) ≤ ⊤ := le_top
      change Φ.functor.map (homOfLE hBInf) ≫ (Φ.functor.map isoTopFT.hom ≫ Φ.rightIso.hom.app ⊤) =
        (inv m₁ ≫ Φ.rightIso.hom.app (B : ℝ≥0∞)) ≫ F₁.map (homOfLE hBTop)
      have hfac : m₁ ≫ Φ.functor.map (homOfLE hBInf) ≫ Φ.functor.map isoTopFT.hom =
          Φ.functor.map ((EpsInterleavingPoset.monotone_incl (ε₀ : ℝ≥0∞) true).functor.map
            (homOfLE hBTop)) := by
        rw [← Φ.functor.map_comp, ← Φ.functor.map_comp]
        exact congrArg Φ.functor.map (Subsingleton.elim _ _)
      have hnt := Φ.rightIso.hom.naturality (homOfLE hBTop)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnt
      rw [← Category.assoc, Category.assoc (inv m₁), ← hnt, IsIso.eq_inv_comp, ← Category.assoc]
      exact congrArg (· ≫ Φ.rightIso.hom.app ⊤) hfac
    · change Φ.functor.map (𝟙 (⟨⊤, false⟩ : EpsInterleavingPoset (ε₀ : ℝ≥0∞))) ≫
          (Φ.functor.map isoTopFT.hom ≫ Φ.rightIso.hom.app ⊤) =
        (Φ.functor.map isoTopFT.hom ≫ Φ.rightIso.hom.app ⊤) ≫ F₁.map (𝟙 ⊤)
      rw [Φ.functor.map_id, F₁.map_id, Category.id_comp, Category.comp_id]
  have hfun0 : hgc₀.monotone_u.functor =
      (finBaseOf_mono B G.h0U).functor ⋙ (finBaseToFinEps_mono false G.U ε₀).functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hfun1 : hgc₁.monotone_u.functor =
      (finBaseOf_mono B G.h0U).functor ⋙ (finBaseToFinEps_mono true G.U ε₀).functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  exact ⟨⟨FinEpsQ G.U ε₀, ΓF, isConstructibleFunctor_of_finite ΓF⟩,
    ⟨finEpsF false ε₀ B, finEpsG false B G.U G.h0U ε₀, hgc₀,
      ⟨eqToIso (congrArg (· ⋙ ΓF) hfun0) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ hbase₀ ≪≫ (Functor.associator _ _ _).symm ≪≫
        finBaseIsoFunctor B G.h0U G.hUB F₀ (finEps_step_isIso G.h0U w₀)
          (fun ha hab ↦ finEps_tail_isIso G.hUB w₀ ha hab)⟩⟩,
    ⟨finEpsF true ε₀ B, finEpsG true B G.U G.h0U ε₀, hgc₁,
      ⟨eqToIso (congrArg (· ⋙ ΓF) hfun1) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ hbase₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
        finBaseIsoFunctor B G.h0U G.hUB F₁ (finEps_step_isIso G.h0U w₁)
          (fun ha hab ↦ finEps_tail_isIso G.hUB w₁ ha hab)⟩⟩⟩

private theorem finEpsInterleaving_cost_le {K : Type u} [Field K]
    {ε₀ B : ℝ≥0} (hε : 0 < ε₀) (G : FinEpsGrid ε₀ B) {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁)
    (Φ : ClassicalEpsInterleaving F₀ F₁ (ε₀ : ℝ≥0∞))
    (w₀ : FinJumpWitness G.U F₀) (w₁ : FinJumpWitness G.U F₁) :
    interleavingCost (X := ℝ≥0∞) _root_.id _root_.id
      (finEpsInterleaving hε G hF₀ hF₁ Φ w₀ w₁) ≤ ε₀ := by
  rw [interleavingCost_le_iff]; dsimp only [finEpsInterleaving]
  rintro (⟨u, s⟩ | _ | _)
  · cases s <;> simp only [finEpsF, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      rw [ENNReal.edist_le_iff_le_add_right]
    · exact ⟨ENNReal.coe_le_coe.mpr ((le_min le_self_add (G.hUB u.1 u.2).le).trans le_self_add),
        ENNReal.coe_le_coe.mpr (min_le_left _ _)⟩
    · exact ⟨ENNReal.coe_le_coe.mpr (min_le_left _ _),
        ENNReal.coe_le_coe.mpr ((le_min le_self_add (G.hUB u.1 u.2).le).trans le_self_add)⟩
  · simp [finEpsF, edist_self]
  · simp [finEpsF, edist_self]

/-- Reverse inequality of Remark 6.3 (`main.tex:900–903`). -/
theorem classicalInterleavingDist_le_interleavingDist {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁) :
    classicalInterleavingDist F₀ F₁ ≤
      interleavingDist (X := ℝ≥0∞) (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        ⟨ℝ≥0∞, F₁, hF₁⟩ _root_.id _root_.id :=
  le_iInf fun Γ ↦ classicalInterleavingDist_le (classicalEpsInterleavingOfInterleaving Γ)

/-- Direct inequality of Remark 6.3 (`main.tex:900–930`). -/
theorem interleavingDist_le_classicalInterleavingDist {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁) :
    interleavingDist (X := ℝ≥0∞) (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        ⟨ℝ≥0∞, F₁, hF₁⟩ _root_.id _root_.id ≤
      classicalInterleavingDist F₀ F₁ := by
  rw [classicalInterleavingDist_def]; refine le_iInf₂ fun ε ⟨Φ⟩ ↦ ?_
  by_cases htop : ε = ⊤
  · subst htop; exact le_top
  · by_cases hzero : ε = 0
    · subst hzero; obtain ⟨e01⟩ := iso_of_classicalEpsInterleaving_zero Φ
      let M₀ : PersistenceModule.{u, 0} K := ⟨ℝ≥0∞, F₀, hF₀⟩
      let rH : M₀ ⟶ ⟨ℝ≥0∞, F₁, hF₁⟩ :=
        ⟨_root_.id, _root_.id, GaloisConnection.id, ⟨Functor.leftUnitor F₀ ≪≫ e01⟩⟩
      exact (interleavingDist_le_of_interleaving ⟨M₀, 𝟙 M₀, rH⟩).trans
        ((interleavingCost_le_iff (X := ℝ≥0∞) _root_.id _root_.id ⟨M₀, 𝟙 M₀, rH⟩ 0).mpr
          fun r ↦ by simp [rH, edist_self])
    · have hε_pos : 0 < ε.toNNReal := ENNReal.toNNReal_pos hzero htop
      have hε_coe : ((ε.toNNReal : ℝ≥0) : ℝ≥0∞) = ε := ENNReal.coe_toNNReal htop
      let ε₀ : ℝ≥0 := ε.toNNReal; let Φ' : ClassicalEpsInterleaving F₀ F₁ (ε₀ : ℝ≥0∞) := hε_coe ▸ Φ
      rcases hF₀.elim with ⟨S₀, instS₀, _, α₀, β₀, gc₀, M₀', ⟨e₀⟩⟩
      rcases hF₁.elim with ⟨S₁, instS₁, _, α₁, β₁, gc₁, M₁', ⟨e₁⟩⟩
      let _ : PartialOrder S₀ := instS₀; let _ : PartialOrder S₁ := instS₁
      let _ : Fintype S₀ := Fintype.ofFinite S₀; let _ : Fintype S₁ := Fintype.ofFinite S₁
      let J : Finset ℝ≥0 := insert 0
        ((Finset.univ.image fun s : S₀ ↦ if α₀ s = ⊤ then 0 else (α₀ s).toNNReal) ∪
          (Finset.univ.image fun s : S₁ ↦ if α₁ s = ⊤ then 0 else (α₁ s).toNNReal))
      let B : ℝ≥0 := J.sup _root_.id + 1; let N : ℕ := Nat.ceil ((B : ℝ) / (ε₀ : ℝ)) + 1
      let U : Finset ℝ≥0 :=
        (J.biUnion fun u₀ ↦ (Finset.range (N + 1)).image fun k ↦ u₀ + k • ε₀).filter (· < B)
      have hJU : ∀ u ∈ J, u ∈ U := fun u hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), by simp⟩⟩,
         lt_of_le_of_lt (Finset.le_sup (f := _root_.id) hu) (lt_add_one _)⟩
      let G : FinEpsGrid ε₀ B :=
        { U := U, h0U := hJU 0 (Finset.mem_insert_self 0 _)
          hUB := fun _ hu ↦ (Finset.mem_filter.mp hu).2
          hUcl := fun u hu hlt ↦ by
            rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hu).1 with ⟨u₀, hu₀, hkmem⟩
            rcases Finset.mem_image.mp hkmem with ⟨k, _, rfl⟩
            have hlt' : (k + 1 : ℕ) • ε₀ < B := lt_of_le_of_lt
              (calc (k + 1 : ℕ) • ε₀ ≤ u₀ + (k + 1 : ℕ) • ε₀ := le_add_self
                _ = u₀ + k • ε₀ + ε₀ := by rw [succ_nsmul, add_assoc]) hlt
            have hdiv : ((k + 1 : ℕ) : ℝ) < (B : ℝ) / (ε₀ : ℝ) :=
              (lt_div_iff₀ (NNReal.coe_pos.mpr hε_pos)).mpr
                (by simpa [nsmul_eq_mul] using NNReal.coe_lt_coe.mpr hlt')
            have hklt : k + 1 < N + 1 := by
              have : k + 1 < Nat.ceil ((B : ℝ) / (ε₀ : ℝ)) + 1 := by
                exact_mod_cast (show ((k + 1 : ℕ) : ℝ) <
                    (Nat.ceil ((B : ℝ) / (ε₀ : ℝ)) : ℝ) + 1 by
                  linarith [Nat.le_ceil ((B : ℝ) / (ε₀ : ℝ))])
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u₀, hu₀, Finset.mem_image.mpr
              ⟨k + 1, Finset.mem_range.mpr hklt, by rw [succ_nsmul, add_assoc]⟩⟩, hlt⟩ }
      let w₀ : FinJumpWitness U F₀ :=
        { S := S₀, instS := instS₀, α := α₀, β := β₀, gc := gc₀, M' := M₀', iso := e₀,
          jumps := fun s hs ↦ ⟨(α₀ s).toNNReal, hJU _ (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨s, Finset.mem_univ s, ite_eq_right_iff.mpr fun h ↦ absurd h hs⟩))),
            ENNReal.coe_toNNReal hs⟩ }
      let w₁ : FinJumpWitness U F₁ :=
        { S := S₁, instS := instS₁, α := α₁, β := β₁, gc := gc₁, M' := M₁', iso := e₁,
          jumps := fun s hs ↦ ⟨(α₁ s).toNNReal, hJU _ (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨s, Finset.mem_univ s, ite_eq_right_iff.mpr fun h ↦ absurd h hs⟩))),
            ENNReal.coe_toNNReal hs⟩ }
      exact (interleavingDist_le_of_interleaving
          (finEpsInterleaving hε_pos G hF₀ hF₁ Φ' w₀ w₁)).trans
        ((finEpsInterleaving_cost_le hε_pos G hF₀ hF₁ Φ' w₀ w₁).trans_eq hε_coe)

/-- Equivalence of categorical interleaving distance and classical $\varepsilon$-interleaving
distance for bundled modules on `[0, ∞]`. -/
theorem classicalInterleavingDist_eq_interleavingDist_mk {K : Type u} [Field K]
    (F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K)
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁) :
    interleavingDist (X := ℝ≥0∞) (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K)
        ⟨ℝ≥0∞, F₁, hF₁⟩ _root_.id _root_.id =
      classicalInterleavingDist F₀ F₁ :=
  le_antisymm (interleavingDist_le_classicalInterleavingDist hF₀ hF₁)
    (classicalInterleavingDist_le_interleavingDist hF₀ hF₁)

/-- Transport a functor on a poset `P` equal to `ℝ≥0∞` to a functor on `ℝ≥0∞`. -/
@[expose]
def castENNRealFunctor {K : Type u} [Field K] (P : Type) [hP : PartialOrder P]
    (h : P = ℝ≥0∞) (ho : HEq hP (inferInstance : PartialOrder ℝ≥0∞))
    (F : P ⥤ FGModuleCat.{u} K) : ℝ≥0∞ ⥤ FGModuleCat.{u} K :=
  cast (by subst h; cases eq_of_heq ho; rfl) F

/-- Equivalence of categorical interleaving distance and classical $\varepsilon$-interleaving
distance for arbitrary bundled `M₀ M₁` with `Poset = ℝ≥0∞`. -/
theorem interleavingDist_eq_classicalInterleavingDist {K : Type u} [Field K]
    (M₀ M₁ : PersistenceModule.{u, 0} K)
    (h₀ : M₀.Poset = ℝ≥0∞) (ho₀ : HEq M₀.instPartialOrder (inferInstance : PartialOrder ℝ≥0∞))
    (h₁ : M₁.Poset = ℝ≥0∞) (ho₁ : HEq M₁.instPartialOrder (inferInstance : PartialOrder ℝ≥0∞)) :
    interleavingDist (X := ℝ≥0∞) M₀ M₁
        (cast (congrArg (· → ℝ≥0∞) h₀.symm) _root_.id)
        (cast (congrArg (· → ℝ≥0∞) h₁.symm) _root_.id) =
      classicalInterleavingDist
        (castENNRealFunctor M₀.Poset h₀ ho₀ M₀.functor)
        (castENNRealFunctor M₁.Poset h₁ ho₁ M₁.functor) := by
  rcases M₀ with ⟨P₀, F₀, hF₀⟩; rcases M₁ with ⟨P₁, F₁, hF₁⟩
  dsimp only at h₀ h₁ ho₀ ho₁; subst h₀; subst h₁
  cases eq_of_heq ho₀; cases eq_of_heq ho₁
  exact classicalInterleavingDist_eq_interleavingDist_mk F₀ F₁ hF₀ hF₁

end ClassicalInterleaving

/-! ### 3. Finite-Poset Interleavings (Proposition 6.4) -/

section FiniteInterleaving

/-- Every interleaving `Γ` between `M` and `N` can be replaced by a finite-poset interleaving
`Γ'` with `‖Γ'‖ ≤ ‖Γ‖` (`main.tex:936–944`). -/
theorem exists_finite_interleaving {K : Type u} [Field K] {M N : PersistenceModule.{u, v} K}
    {X : Type w} [EDist X] (embP : M.Poset → X) (embQ : N.Poset → X) (Γ : Interleaving M N) :
    ∃ Γ' : Interleaving M N,
      Finite Γ'.apex.Poset ∧ interleavingCost embP embQ Γ' ≤ interleavingCost embP embQ Γ := by
  rcases Γ.apex.constructible.elim with ⟨S, instS, hfin, α, β, gc, M', ⟨e⟩⟩
  let _ : PartialOrder S := instS
  let _ : PartialOrder (ULift.{v} S) :=
    PartialOrder.lift ULift.down (fun x y h ↦ ULift.ext (x := x) (y := y) h)
  let _ : Finite (ULift.{v} S) := Finite.of_equiv S Equiv.ulift.symm
  let downMono : Monotone (ULift.down : ULift.{v} S → S) := fun _ _ h ↦ h
  let M'' : ULift.{v} S ⥤ FGModuleCat.{u} K := downMono.functor ⋙ M'
  let hgc' : GaloisConnection (α ∘ ULift.down) (ULift.up ∘ β) := fun x r ↦ gc x.down r
  have hfun : hgc'.monotone_u.functor ⋙ downMono.functor = gc.monotone_u.functor :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  let φ : (⟨ULift.{v} S, M'', isConstructibleFunctor_of_finite M''⟩ :
      PersistenceModule.{u, v} K) ⟶ Γ.apex :=
    ⟨α ∘ ULift.down, ULift.up ∘ β, hgc',
      ⟨(Functor.associator _ _ _).symm ≪≫ eqToIso (congrArg (· ⋙ M') hfun) ≪≫ e⟩⟩
  refine ⟨⟨_, φ ≫ Γ.leftHom, φ ≫ Γ.rightHom⟩, inferInstance,
    (interleavingCost_le_iff embP embQ _ _).mpr fun s ↦ ?_⟩
  simp only [PersistenceModule.comp_leftAdj, Function.comp_apply]
  exact le_iSup
    (fun r : Γ.apex.Poset ↦ edist (embP (Γ.leftHom.leftAdj r)) (embQ (Γ.rightHom.leftAdj r)))
    (α s.down)

end FiniteInterleaving

/-! ### 4. Example 6.2 (`interleaving.pdf`) -/

section Example62

/-- Naive relation $(x, t) \le (y, s) \iff x \le y + |t - s|$ from `main.tex:876`. -/
def ex62BadRel (a b : ℝ≥0 × Bool) : Prop := a.1 ≤ b.1 + if a.2 = b.2 then 0 else 1

@[simp] theorem ex62BadRel_iff (a b : ℝ≥0 × Bool) :
    ex62BadRel a b ↔ a.1 ≤ b.1 + if a.2 = b.2 then 0 else 1 := Iff.rfl

/-- **Discrepancy witness for Example 6.2 (`main.tex:876`)**: `ex62BadRel` violates both
transitivity and antisymmetry. -/
theorem erratum_ex6_2_preorder_counterexample :
    (∃ a b c : ℝ≥0 × Bool, ex62BadRel a b ∧ ex62BadRel b c ∧ ¬ ex62BadRel a c) ∧
      (∃ a b : ℝ≥0 × Bool, ex62BadRel a b ∧ ex62BadRel b a ∧ a ≠ b) := by
  refine ⟨⟨(1, false), (0, true), (0, false), ?_, ?_, ?_⟩,
    ⟨(0, false), (0, true), ?_, ?_, by simp⟩⟩ <;> simp [ex62BadRel_iff]

/-- Corrected poset $[0, \infty) \times_1 \{0, 1\}$ for Example 6.2 (`main.tex:876`). -/
@[ext] structure Ex62Poset : Type where
  /-- Coordinate $x \in [0, \infty)$. -/
  coord : ℝ≥0
  /-- Sheet index $t \in \{0, 1\}$. -/
  side : Bool

namespace Ex62Poset

/-- Partial order on `Ex62Poset`. -/
instance instPartialOrder : PartialOrder Ex62Poset where
  le a b := (a.side = b.side ∧ a.coord ≤ b.coord) ∨ (a.side ≠ b.side ∧ a.coord + 1 ≤ b.coord)
  le_refl _ := Or.inl ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rcases hbc with ⟨hs', hc'⟩ | ⟨hs', hc'⟩
    · exact Or.inl ⟨hs.trans hs', hc.trans hc'⟩
    · exact Or.inr ⟨hs ▸ hs', le_trans (add_le_add_left hc 1) hc'⟩
    · exact Or.inr ⟨hs' ▸ hs, hc.trans hc'⟩
    · refine Or.inl ⟨?_, (le_self_add.trans hc).trans (le_self_add.trans hc')⟩
      cases ha : a.side <;> cases hb : b.side <;> cases hc : c.side <;> simp_all
  le_antisymm a b hab hba := by
    rcases hab with ⟨hs, hc⟩ | ⟨hs, hc⟩ <;> rcases hba with ⟨hs', hc'⟩ | ⟨hs', hc'⟩
    · exact Ex62Poset.ext (le_antisymm hc hc') hs
    · exact absurd hs.symm hs'
    · exact absurd hs'.symm hs
    · have hlt : a.coord < a.coord + 1 + 1 :=
        (lt_add_of_pos_right _ zero_lt_one).trans (lt_add_of_pos_right _ zero_lt_one)
      exact False.elim (hlt.not_ge ((add_le_add_left hc 1).trans hc'))

@[simp] theorem le_iff (a b : Ex62Poset) :
    a ≤ b ↔ (a.side = b.side ∧ a.coord ≤ b.coord) ∨ (a.side ≠ b.side ∧ a.coord + 1 ≤ b.coord) :=
  Iff.rfl

end Ex62Poset

/-- Even with the corrected partial order on `Ex62Poset`, no finite poset `S` admits a Galois
connection `α : S ↔ Ex62Poset : β`. -/
theorem erratum_ex6_2_no_finite_galoisConnection (S : Type*) [Preorder S] [Finite S] :
    ¬ ∃ (α : S → Ex62Poset) (β : Ex62Poset → S), GaloisConnection α β := by
  rintro ⟨α, β, gc⟩
  have hind : ∀ (k : ℕ) (s : Bool), α (β ⟨(k : ℝ≥0), s⟩) = ⟨(k : ℝ≥0), s⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro s
      rcases (Ex62Poset.le_iff _ _).mp (gc.l_u_le ⟨((0 : ℕ) : ℝ≥0), s⟩) with ⟨hs, hc⟩ | ⟨_, hc⟩
      · exact Ex62Poset.ext (by simpa using le_zero_iff.mp (by simpa using hc)) hs
      · simp at hc
    | succ k ih =>
      intro s; let p := α (β ⟨((k + 1 : ℕ) : ℝ≥0), s⟩)
      have hmono := gc.monotone_l.comp gc.monotone_u
      have h1 : ⟨(k : ℝ≥0), s⟩ ≤ p := by
        have := hmono (Or.inl ⟨rfl, Nat.cast_le.mpr (Nat.le_succ k)⟩ :
          (⟨(k : ℝ≥0), s⟩ : Ex62Poset) ≤ ⟨((k + 1 : ℕ) : ℝ≥0), s⟩)
        dsimp only [Function.comp_apply] at this; rwa [ih s] at this
      have h2 : ⟨(k : ℝ≥0), !s⟩ ≤ p := by
        have := hmono (Or.inr ⟨by cases s <;> simp, by push_cast; rfl⟩ :
          (⟨(k : ℝ≥0), !s⟩ : Ex62Poset) ≤ ⟨((k + 1 : ℕ) : ℝ≥0), s⟩)
        dsimp only [Function.comp_apply] at this; rwa [ih (!s)] at this
      have h3 : p ≤ ⟨((k + 1 : ℕ) : ℝ≥0), s⟩ := gc.l_u_le ⟨((k + 1 : ℕ) : ℝ≥0), s⟩
      by_cases hs : p.side = s
      · rcases (Ex62Poset.le_iff _ _).mp h2 with ⟨hs', _⟩ | ⟨_, hc2⟩
        · exact False.elim (by cases s <;> simp_all)
        · rcases (Ex62Poset.le_iff _ _).mp h3 with ⟨_, hc3⟩ | ⟨hs', _⟩
          · have hc2' : ((k + 1 : ℕ) : ℝ≥0) ≤ p.coord := by
              rw [Nat.cast_succ]
              exact hc2
            exact Ex62Poset.ext (le_antisymm hc3 hc2') hs
          · exact False.elim (hs' hs)
      · rcases (Ex62Poset.le_iff _ _).mp h1 with ⟨hs', _⟩ | ⟨_, hc1⟩
        · exact False.elim (hs hs'.symm)
        · rcases (Ex62Poset.le_iff _ _).mp h3 with ⟨hs', _⟩ | ⟨_, hc3⟩
          · exact False.elim (hs hs')
          · exact False.elim (by
              have : (k : ℝ) + 1 ≤ (p.coord : ℝ) := by simpa using NNReal.coe_le_coe.mpr hc1
              have : (p.coord : ℝ) + 1 ≤ (k : ℝ) + 1 := by simpa using NNReal.coe_le_coe.mpr hc3
              linarith)
  have hinj : Function.Injective (fun k : ℕ ↦ β ⟨(k : ℝ≥0), false⟩) := fun a b hab ↦ by
    have h := congrArg (fun s ↦ (α s).coord) hab
    rw [hind a false, hind b false] at h; exact Nat.cast_injective h
  exact absurd (Finite.of_injective _ hinj) Infinite.not_finite

private noncomputable def ex62Bucket (x : ℝ≥0∞) : Fin 3 :=
  if x < 1 then 0 else if x < 2 then 1 else 2

private theorem ex62Bucket_gc : GaloisConnection (![0, 1, 2] : Fin 3 → ℝ≥0∞) ex62Bucket := by
  intro i x; dsimp only [ex62Bucket]; fin_cases i
  · simp
  · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]; split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h h1.not_ge, fun h ↦ False.elim (by revert h; decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ le_of_not_gt h1⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ le_of_not_gt h1⟩
  · dsimp only [Matrix.cons_val]; split_ifs with h1 h2
    · exact ⟨fun h ↦ absurd h (h1.trans_le one_le_two).not_ge,
        fun h ↦ False.elim (by revert h; decide)⟩
    · exact ⟨fun h ↦ absurd h h2.not_ge, fun h ↦ False.elim (by revert h; decide)⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_of_not_gt h2⟩

private theorem ex62Bucket_step {x y : ℝ≥0∞} (h : x + 1 ≤ y) :
    (ex62Bucket x = 0 ∧ 1 ≤ ex62Bucket y) ∨ ex62Bucket y = 2 := by
  dsimp only [ex62Bucket]; by_cases hy2 : y < 2
  · have hx1 : x < 1 := lt_of_not_ge fun h1x ↦
      hy2.not_ge (le_trans (calc (2 : ℝ≥0∞) = 1 + 1 := one_add_one_eq_two.symm
        _ ≤ x + 1 := add_le_add h1x le_rfl) h)
    have hy1 : ¬ y < 1 := not_lt_of_ge (le_add_self.trans h)
    simp [hx1, hy1, hy2]
  · have hy1 : ¬ y < 1 := not_lt_of_ge (one_le_two.trans (le_of_not_gt hy2))
    simp [hy1, hy2]

private def ex62Dim : Bool → Fin 3 → ℕ
  | false, 0 => 1 | false, 1 => 2 | true, 0 => 1 | true, 1 => 1 | _, _ => 0

private def ex62Inj (K : Type u) [Field K] (k : ℕ) : (Fin 1 → K) →ₗ[K] (Fin 2 → K) where
  toFun v i := if i.1 = k then v ⟨0, Nat.zero_lt_one⟩ else 0
  map_add' _ _ := by funext i; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by funext i; dsimp only [Pi.smul_apply]; split_ifs <;> simp

private def ex62EpsLin (K : Type u) [Field K] :
    (sa sb : Bool) → (a b : Fin 3) → (Fin (ex62Dim sa a) → K) →ₗ[K] (Fin (ex62Dim sb b) → K)
  | false, false, 0, 0 | false, false, 1, 1 | false, false, 2, 2 => LinearMap.id
  | true, true, 0, 0 | true, true, 0, 1 | true, true, 1, 1 | true, true, 2, 2 => LinearMap.id
  | false, true, 0, 1 => LinearMap.id
  | false, false, 0, 1 => ex62Inj K 0 | true, false, 0, 1 => ex62Inj K 1 | _, _, _, _ => 0

private noncomputable def ex62EpsObj (K : Type u) [Field K] (b : Fin 3) (s : Bool) :
    FGModuleCat.{u} K := FGModuleCat.of K (Fin (ex62Dim s b) → K)

private noncomputable def ex62EpsMap (K : Type u) [Field K] (a b : Fin 3) (sa sb : Bool) :
    ex62EpsObj K a sa ⟶ ex62EpsObj K b sb := FGModuleCat.ofHom (ex62EpsLin K sa sb a b)

private theorem ex62EpsMap_id (K : Type u) [Field K] (a : Fin 3) (s : Bool) :
    ex62EpsMap K a a s s = 𝟙 (ex62EpsObj K a s) := by
  fin_cases a <;> cases s <;> exact FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private theorem ex62EpsMap_comp (K : Type u) [Field K] (a b c : Fin 3) (sa sb sc : Bool)
    (hab : (sa = sb ∧ a ≤ b) ∨ (sa ≠ sb ∧ ((a = 0 ∧ 1 ≤ b) ∨ b = 2)))
    (hbc : (sb = sc ∧ b ≤ c) ∨ (sb ≠ sc ∧ ((b = 0 ∧ 1 ≤ c) ∨ c = 2))) :
    ex62EpsMap K a c sa sc = ex62EpsMap K a b sa sb ≫ ex62EpsMap K b c sb sc := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> cases sa <;> cases sb <;> cases sc <;>
    dsimp only at hab hbc ⊢ <;>
    (try exact False.elim (by revert hab; decide)) <;>
    (try exact False.elim (by revert hbc; decide)) <;>
    (apply FGModuleCat.hom_ext; apply LinearMap.ext; intro v; funext i;
      first | exact Fin.elim0 i | (fin_cases i <;> rfl))

private noncomputable def ex62Fin3Functor (K : Type u) [Field K] (s : Bool) :
    Fin 3 ⥤ FGModuleCat.{u} K where
  obj a := ex62EpsObj K a s
  map {a b} _ := ex62EpsMap K a b s s
  map_id a := ex62EpsMap_id K a s
  map_comp {a b c} f g :=
    ex62EpsMap_comp K a b c s s s (Or.inl ⟨rfl, f.le⟩) (Or.inl ⟨rfl, g.le⟩)

/-- Functor $M_0 : [0,\infty] \to \mathsf{Vec}_K$ of Example 6.2 (`interleaving.pdf`). -/
noncomputable def ex62Module0Functor (K : Type u) [Field K] : ℝ≥0∞ ⥤ FGModuleCat.{u} K :=
  ex62Bucket_gc.monotone_u.functor ⋙ ex62Fin3Functor K false

/-- Functor $M_1 : [0,\infty] \to \mathsf{Vec}_K$ of Example 6.2 (`interleaving.pdf`). -/
noncomputable def ex62Module1Functor (K : Type u) [Field K] : ℝ≥0∞ ⥤ FGModuleCat.{u} K :=
  ex62Bucket_gc.monotone_u.functor ⋙ ex62Fin3Functor K true

private theorem ex62Module_constructible (K : Type u) [Field K] (s : Bool) :
    IsConstructibleFunctor (ex62Bucket_gc.monotone_u.functor ⋙ ex62Fin3Functor K s) :=
  (IsSConstructibleFunctor.mk' (S := Fin 3) inferInstance ![0, 1, 2] ex62Bucket ex62Bucket_gc
    (ex62Fin3Functor K s) (Iso.refl _)).isConstructibleFunctor

/-- Constructibility of `ex62Module0Functor K`. -/
theorem ex62Module0_constructible (K : Type u) [Field K] :
    IsConstructibleFunctor (ex62Module0Functor K) := ex62Module_constructible K false

/-- Constructibility of `ex62Module1Functor K`. -/
theorem ex62Module1_constructible (K : Type u) [Field K] :
    IsConstructibleFunctor (ex62Module1Functor K) := ex62Module_constructible K true

theorem ex62Module0Functor_obj_one_finrank (K : Type u) [Field K] :
    Module.finrank K ((ex62Module0Functor K).obj 1) = 2 := by
  have hb : ex62Bucket 1 = 1 := by simp [ex62Bucket]
  change Module.finrank K (ex62EpsObj K (ex62Bucket 1) false) = 2
  rw [hb]
  exact Module.finrank_fin_fun K

theorem ex62Module1Functor_obj_one_finrank (K : Type u) [Field K] :
    Module.finrank K ((ex62Module1Functor K).obj 1) = 1 := by
  have hb : ex62Bucket 1 = 1 := by simp [ex62Bucket]
  change Module.finrank K (ex62EpsObj K (ex62Bucket 1) true) = 1
  rw [hb]
  exact Module.finrank_fin_fun K

/-- First persistence module $M_0$ of Example 6.2 (`interleaving.pdf`).
-/
@[expose] noncomputable def ex62Module0 (K : Type u) [Field K] : PersistenceModule.{u, 0} K :=
  ⟨ℝ≥0∞, ex62Module0Functor K, ex62Module0_constructible K⟩

/-- Second persistence module $M_1$ of Example 6.2 (`interleaving.pdf`). -/
@[expose] noncomputable def ex62Module1 (K : Type u) [Field K] : PersistenceModule.{u, 0} K :=
  ⟨ℝ≥0∞, ex62Module1Functor K, ex62Module1_constructible K⟩

private noncomputable def ex62EpsFunctor (K : Type u) [Field K] :
    EpsInterleavingPoset 1 ⥤ FGModuleCat.{u} K where
  obj p := ex62EpsObj K (ex62Bucket p.coord) p.side
  map {p q} _ := ex62EpsMap K (ex62Bucket p.coord) (ex62Bucket q.coord) p.side q.side
  map_id p := ex62EpsMap_id K (ex62Bucket p.coord) p.side
  map_comp {p q r} f g := by
    have hstep : ∀ {a b : EpsInterleavingPoset 1}, a ≤ b →
        (a.side = b.side ∧ ex62Bucket a.coord ≤ ex62Bucket b.coord) ∨
        (a.side ≠ b.side ∧ ((ex62Bucket a.coord = 0 ∧ 1 ≤ ex62Bucket b.coord) ∨
          ex62Bucket b.coord = 2)) := fun h ↦ by
      rcases (EpsInterleavingPoset.le_iff _ _).mp h with ⟨hs, hc⟩ | ⟨hs, hc⟩
      · exact Or.inl ⟨hs, ex62Bucket_gc.monotone_u hc⟩
      · exact Or.inr ⟨hs, ex62Bucket_step hc⟩
    exact ex62EpsMap_comp K (ex62Bucket p.coord) (ex62Bucket q.coord) (ex62Bucket r.coord)
      p.side q.side r.side (hstep f.le) (hstep g.le)

private noncomputable def ex62Grid : FinEpsGrid 1 3 where
  U := {0, 1, 2}
  h0U := by simp
  hUB u hu := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> norm_num
  hUcl u hu hlt := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))
    · exfalso; norm_num at hlt

private noncomputable def ex62Witness (K : Type u) [Field K] (s : Bool) :
    FinJumpWitness ex62Grid.U (ex62Bucket_gc.monotone_u.functor ⋙ ex62Fin3Functor K s) where
  S := Fin 3; instS := inferInstance; α := ![0, 1, 2]; β := ex62Bucket
  gc := ex62Bucket_gc; M' := ex62Fin3Functor K s; iso := Iso.refl _
  jumps k _ := by
    fin_cases k <;> [exact ⟨0, by simp [ex62Grid], rfl⟩;
      exact ⟨1, by simp [ex62Grid], by simp⟩; exact ⟨2, by simp [ex62Grid], by simp⟩]

/-- Explicit finite-poset interleaving between `ex62Module0 K` and `ex62Module1 K` matching
Example 6.2 (`interleaving.pdf`), discretized over `{0, 1, 2}`. -/
noncomputable def ex62Interleaving (K : Type u) [Field K] :
    Interleaving (ex62Module0 K) (ex62Module1 K) :=
  finEpsInterleaving zero_lt_one ex62Grid (ex62Module0_constructible K)
    (ex62Module1_constructible K) ⟨ex62EpsFunctor K, Iso.refl _, Iso.refl _⟩
    (ex62Witness K false) (ex62Witness K true)

/-- The explicit interleaving `ex62Interleaving K` has cost `1`. -/
theorem ex62Interleaving_cost (K : Type u) [Field K] :
    interleavingCost (X := ℝ≥0∞) _root_.id _root_.id (ex62Interleaving K) = 1 := by
  refine le_antisymm (finEpsInterleaving_cost_le zero_lt_one ex62Grid
    (ex62Module0_constructible K) (ex62Module1_constructible K)
    ⟨ex62EpsFunctor K, Iso.refl _, Iso.refl _⟩ (ex62Witness K false) (ex62Witness K true)) ?_
  have h1 : (1 : ℝ≥0∞) = edist (finEpsF false 1 3 (FinEpsQ.node ⟨0, ex62Grid.h0U⟩ false))
      (finEpsF true 1 3 (FinEpsQ.node ⟨0, ex62Grid.h0U⟩ false)) := by simp [finEpsF]
  change (1 : ℝ≥0∞) ≤ ⨆ r : FinEpsQ ex62Grid.U 1, edist (finEpsF false 1 3 r) (finEpsF true 1 3 r)
  exact h1.trans_le (le_iSup
    (fun r : FinEpsQ ex62Grid.U 1 ↦ edist (finEpsF false 1 3 r) (finEpsF true 1 3 r))
    (FinEpsQ.node ⟨0, ex62Grid.h0U⟩ false))

/-- The apex poset of `ex62Interleaving K` is finite. -/
theorem ex62Interleaving_finite (K : Type u) [Field K] :
    Finite (ex62Interleaving K).apex.Poset := by
  dsimp only [ex62Interleaving, finEpsInterleaving]
  infer_instance

/-- The left/right endpoint pairs of `ex62Interleaving K` are the eight pairs of Example 6.2
(`interpolation.pdf`). -/
theorem ex62Interleaving_pair_range (K : Type u) [Field K] :
    Set.range (fun r ↦
      (((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞),
        ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞))) =
      ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
        Set (ℝ≥0∞ × ℝ≥0∞)) := by
  change Set.range (fun r : FinEpsQ ex62Grid.U 1 ↦
      (finEpsF false 1 3 r, finEpsF true 1 3 r)) =
    ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
      Set (ℝ≥0∞ × ℝ≥0∞))
  ext ⟨x, y⟩
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr]
    cases r with
    | node u s =>
      have hu := u.2
      simp only [ex62Grid, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · cases s <;> simp [finEpsF, hu]
      · cases s <;> (simp [finEpsF, hu]; norm_num)
      · cases s <;> (simp [finEpsF, hu]; norm_num)
    | finTop => simp [finEpsF]
    | infty => simp [finEpsF]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.node ⟨0, by simp [ex62Grid]⟩ false, by simp [finEpsF]⟩
    · exact ⟨.node ⟨0, by simp [ex62Grid]⟩ true, by simp [finEpsF]⟩
    · exact ⟨.node ⟨1, by simp [ex62Grid]⟩ false, by simp [finEpsF]; norm_num⟩
    · exact ⟨.node ⟨1, by simp [ex62Grid]⟩ true, by simp [finEpsF]; norm_num⟩
    · exact ⟨.node ⟨2, by simp [ex62Grid]⟩ false, by simp [finEpsF]; norm_num⟩
    · exact ⟨.node ⟨2, by simp [ex62Grid]⟩ true, by simp [finEpsF]; norm_num⟩
    · exact ⟨.finTop, by simp [finEpsF]⟩
    · exact ⟨.infty, by simp [finEpsF]⟩

end Example62

end Papers.arxiv_2201_06650
