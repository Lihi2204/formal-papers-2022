module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Deh A. Huang, "On product
   decomposition", arXiv:2201.00653, https://arxiv.org/abs/2201.00653. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2201_00653.AlgebraicPreliminaries
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import TauCeti.RingTheory.MvPolynomial.Groebner.Finite

/-!
# Last Fall Degree Calculus and Product Decomposition Bounds

This module formalizes the degree-filtered fall subspaces $V_{\mathcal{F}, i}$, the degree-$i$
polynomial congruence $f \equiv_i g \pmod{\mathcal{F}}$, the last fall degree $d_{\mathcal{F}}$,
its invariance under invertible linear changes of variables and degree-compatible linear changes of
equations, and the product-decomposition upper bound $d_{\mathcal{F}} \le d$ under standard Lean
axioms, corresponding to the opening of Section 3 of Ming-Deh A. Huang, *On product decomposition*
(`arXiv:2201.00653v1`). All core definitions are polymorphic in the variable index type `σ` so they
apply uniformly to `Fin n` and `Fin n × Fin m`.

## Main declarations

* `Papers.«arxiv-2201.00653».polyDegLe`, `Papers.«arxiv-2201.00653».fallSubspace`: degree-$\le i$
  polynomial submodule $R_{\le i}$ and fall subspace $V_{\mathcal{F}, i}$.
* `Papers.«arxiv-2201.00653».ModFall`: degree-$i$ fall congruence $f \equiv_i g \pmod{\mathcal{F}}$
  with degree-tracked arithmetic (`ModFall.add`, `ModFall.sub`, `ModFall.mul_left`,
  `ModFall.pow_of_deg`).
* `Papers.«arxiv-2201.00653».IsFallDegree`, `Papers.«arxiv-2201.00653».fallDegreeSet`,
  `Papers.«arxiv-2201.00653».lastFallDegree`, `Papers.«arxiv-2201.00653».bddAbove_fallDegreeSet`,
  `Papers.«arxiv-2201.00653».lastFallDegree_le_iff_forall_ge_eq_idealDeg`: fall degrees, the last
  fall degree $d_{\mathcal{F}}$, Gröbner finiteness, and the ideal-filtration characterization.
* `Papers.«arxiv-2201.00653».pullbackPolySet`,
  `Papers.«arxiv-2201.00653».lastFallDegree_pullbackPolySet`,
  `Papers.«arxiv-2201.00653».lastFallDegree_union_eq_of_pure_deg_span_eq`,
  `Papers.«arxiv-2201.00653».lastFallDegree_union_le_of_deg_le_of_span_eq`: invariance under linear
  changes of variables and linear changes of equations.
* `Papers.«arxiv-2201.00653».exists_modFall_degreeOf_lt_of_monic_mem_fallSubspace`,
  `Papers.«arxiv-2201.00653».lastFallDegree_le_of_prod_zeroLocus_of_nodal_mem`,
  `Papers.«arxiv-2201.00653».lastFallDegree_le_of_inv_pullback_span`,
  `Papers.«arxiv-2201.00653».lastFallDegree_le_of_pullback_span`,
  `Papers.«arxiv-2201.00653».lastFallDegree_le_of_deg_le`,
  `Papers.«arxiv-2201.00653».spanFallSubspace`, `Papers.«arxiv-2201.00653».spanLastFallDegree`:
  coordinate reduction, product-decomposition bounds, and the span-initialized variant.

## Source correspondence

* Lines 268–282 of `arXiv:2201.00653v1`: `polyDegLe`, `fallSubspace`, `ModFall`, `IsFallDegree`,
  `lastFallDegree`, `bddAbove_fallDegreeSet`, `lastFallDegree_pullbackPolySet`,
  `lastFallDegree_union_eq_of_pure_deg_span_eq`, `lastFallDegree_union_le_of_deg_le_of_span_eq`.
* Theorem 3.1 (`\label{dG}`, lines 284–298 of `arXiv:2201.00653v1`):
  `exists_modFall_degreeOf_lt_of_monic_mem_fallSubspace`,
  `lastFallDegree_le_of_inv_pullback_span`, `lastFallDegree_le_of_pullback_span`,
  `lastFallDegree_le_of_deg_le`, `spanLastFallDegree_le_of_inv_pullback_span`,
  `spanLastFallDegree_le_of_pullback_span`, `lastFallDegree_sharp_example`.
-/

public section

namespace Papers.arxiv_2201_00653

open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Degree Filtration and Fall Subspaces -/

section FallSubspace

variable {σ R : Type*}

private lemma totalDegree_X_le_one [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)

/-- The $R$-submodule $R_{\le i}$ of multivariate polynomials of total degree at most `i`. -/
def polyDegLe (σ R : Type*) [CommSemiring R] (i : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictTotalDegree σ R i

/-- Definitional unfolding of `polyDegLe`. -/
theorem polyDegLe_def (σ R : Type*) [CommSemiring R] (i : ℕ) :
    polyDegLe σ R i = MvPolynomial.restrictTotalDegree σ R i := by rfl

@[simp, grind =]
theorem mem_polyDegLe_iff [CommSemiring R] {i : ℕ} {p : MvPolynomial σ R} :
    p ∈ polyDegLe σ R i ↔ p.totalDegree ≤ i := by
  rw [polyDegLe_def, MvPolynomial.mem_restrictTotalDegree]

theorem polyDegLe_mono [CommSemiring R] {i j : ℕ} (hij : i ≤ j) :
    polyDegLe σ R i ≤ polyDegLe σ R j :=
  fun _ hp ↦ mem_polyDegLe_iff.mpr ((mem_polyDegLe_iff.mp hp).trans hij)

/-- Every bounded-degree polynomial submodule $R_{\le i}$ in finitely many variables is
finitely generated over $R$. -/
instance instModuleFinitePolyDegLe [CommSemiring R] [Finite σ] (i : ℕ) :
    Module.Finite R (polyDegLe σ R i) := by
  rw [polyDegLe_def]; infer_instance

/-- The degree-`i` fall subspace $V_{\mathcal{F}, i}$ of `F`: the smallest $R$-submodule containing
`{f ∈ F | f.totalDegree ≤ i}` and closed under multiples `h * g` with `(h * g).totalDegree ≤ i`. -/
def fallSubspace [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  sInf {V : Submodule R (MvPolynomial σ R) |
    {f ∈ F | f.totalDegree ≤ i} ⊆ (V : Set (MvPolynomial σ R)) ∧
    ∀ g ∈ V, ∀ h : MvPolynomial σ R, (h * g).totalDegree ≤ i → h * g ∈ V}

/-- Definitional unfolding of `fallSubspace`. -/
theorem fallSubspace_def [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace F i = sInf {V : Submodule R (MvPolynomial σ R) |
      {f ∈ F | f.totalDegree ≤ i} ⊆ (V : Set (MvPolynomial σ R)) ∧
      ∀ g ∈ V, ∀ h : MvPolynomial σ R, (h * g).totalDegree ≤ i → h * g ∈ V} := by rfl

/-- Generators in `F` of total degree at most `i` belong to `fallSubspace F i`. -/
theorem subset_fallSubspace [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {f : MvPolynomial σ R} (hf : f ∈ F) (hdeg : f.totalDegree ≤ i) : f ∈ fallSubspace F i :=
  Submodule.mem_sInf.mpr fun _ hV ↦ hV.1 ⟨hf, hdeg⟩

/-- Closure of `fallSubspace F i` under left polynomial multiples of total degree at most `i`. -/
theorem mul_mem_fallSubspace [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {g : MvPolynomial σ R} (hg : g ∈ fallSubspace F i) (h : MvPolynomial σ R)
    (hdeg : (h * g).totalDegree ≤ i) : h * g ∈ fallSubspace F i :=
  Submodule.mem_sInf.mpr fun V hV ↦ hV.2 g (Submodule.mem_sInf.mp hg V hV) h hdeg

theorem mul_mem_fallSubspace_right [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {g : MvPolynomial σ R} (hg : g ∈ fallSubspace F i) (h : MvPolynomial σ R)
    (hdeg : (g * h).totalDegree ≤ i) : g * h ∈ fallSubspace F i := by
  rw [mul_comm] at hdeg ⊢; exact mul_mem_fallSubspace hg h hdeg

/-- Minimality of `fallSubspace F i`. -/
theorem fallSubspace_le_of_closed [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {W : Submodule R (MvPolynomial σ R)}
    (hgen : ∀ f ∈ F, f.totalDegree ≤ i → f ∈ W)
    (hmul : ∀ g ∈ W, ∀ h : MvPolynomial σ R, (h * g).totalDegree ≤ i → h * g ∈ W) :
    fallSubspace F i ≤ W :=
  sInf_le ⟨fun f ⟨hf, hd⟩ ↦ hgen f hf hd, hmul⟩

/-- Induction principle for membership in `fallSubspace F i`. -/
theorem fallSubspace_induction [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {P : MvPolynomial σ R → Prop} (hzero : P 0)
    (hadd : ∀ a b, a ∈ fallSubspace F i → b ∈ fallSubspace F i → P a → P b → P (a + b))
    (hsmul : ∀ (c : R) a, a ∈ fallSubspace F i → P a → P (c • a))
    (hgen : ∀ f ∈ F, f.totalDegree ≤ i → P f)
    (hmul : ∀ g, g ∈ fallSubspace F i → P g →
      ∀ h : MvPolynomial σ R, (h * g).totalDegree ≤ i → P (h * g))
    {x : MvPolynomial σ R} (hx : x ∈ fallSubspace F i) : P x := by
  let W : Submodule R (MvPolynomial σ R) :=
    { carrier := {p | p ∈ fallSubspace F i ∧ P p}
      zero_mem' := ⟨zero_mem _, hzero⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, hadd _ _ ha.1 hb.1 ha.2 hb.2⟩
      smul_mem' := fun c _ ha ↦ ⟨Submodule.smul_mem _ c ha.1, hsmul c _ ha.1 ha.2⟩ }
  exact (fallSubspace_le_of_closed (W := W)
    (fun f hf hd ↦ ⟨subset_fallSubspace hf hd, hgen f hf hd⟩)
    (fun g hg h hd ↦ ⟨mul_mem_fallSubspace hg.1 h hd, hmul g hg.1 hg.2 h hd⟩) hx).2

@[simp, grind =]
theorem fallSubspace_empty [CommSemiring R] (i : ℕ) :
    fallSubspace (∅ : Set (MvPolynomial σ R)) i = ⊥ :=
  le_bot_iff.mp <| fallSubspace_le_of_closed (by simp)
    (fun g hg h _ ↦ by rw [(Submodule.mem_bot (R := R)).mp hg, mul_zero]; exact zero_mem _)

theorem fallSubspace_le_polyDegLe [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace F i ≤ polyDegLe σ R i :=
  fallSubspace_le_of_closed (fun _ _ hd ↦ mem_polyDegLe_iff.mpr hd)
    (fun _ _ _ hd ↦ mem_polyDegLe_iff.mpr hd)

theorem totalDegree_le_of_mem_fallSubspace [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ fallSubspace F i) : p.totalDegree ≤ i :=
  mem_polyDegLe_iff.mp (fallSubspace_le_polyDegLe F i hp)

theorem fallSubspace_le_idealSpan [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace F i ≤ (Ideal.span F).restrictScalars R :=
  fallSubspace_le_of_closed (fun _ hf _ ↦ Ideal.subset_span hf)
    (fun _ hg h _ ↦ Ideal.mul_mem_left (Ideal.span F) h hg)

theorem mem_idealSpan_of_mem_fallSubspace [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ}
    {p : MvPolynomial σ R} (hp : p ∈ fallSubspace F i) : p ∈ Ideal.span F :=
  fallSubspace_le_idealSpan F i hp

theorem fallSubspace_le_idealDeg [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace F i ≤ (Ideal.span F).restrictScalars R ⊓ polyDegLe σ R i :=
  le_inf (fallSubspace_le_idealSpan F i) (fallSubspace_le_polyDegLe F i)

theorem fallSubspace_mono_deg [CommSemiring R] {F : Set (MvPolynomial σ R)} {i j : ℕ}
    (hij : i ≤ j) : fallSubspace F i ≤ fallSubspace F j :=
  fallSubspace_le_of_closed (fun _ hf hd ↦ subset_fallSubspace hf (hd.trans hij))
    (fun _ hg h hd ↦ mul_mem_fallSubspace hg h (hd.trans hij))

theorem fallSubspace_mono_set [CommSemiring R] {F₁ F₂ : Set (MvPolynomial σ R)}
    (hF : F₁ ⊆ F₂) (i : ℕ) : fallSubspace F₁ i ≤ fallSubspace F₂ i :=
  fallSubspace_le_of_closed (fun _ hf hd ↦ subset_fallSubspace (hF hf) hd)
    (fun _ hg h hd ↦ mul_mem_fallSubspace hg h hd)

theorem fallSubspace_le_of_subset_fallSubspace [CommSemiring R]
    {F₁ F₂ : Set (MvPolynomial σ R)} {i : ℕ}
    (h : ∀ f ∈ F₁, f.totalDegree ≤ i → f ∈ fallSubspace F₂ i) :
    fallSubspace F₁ i ≤ fallSubspace F₂ i :=
  fallSubspace_le_of_closed h (fun _ hg q hd ↦ mul_mem_fallSubspace hg q hd)

theorem span_degLe_le_fallSubspace [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    Submodule.span R {f ∈ F | f.totalDegree ≤ i} ≤ fallSubspace F i :=
  Submodule.span_le.mpr fun _ hf ↦ subset_fallSubspace hf.1 hf.2

theorem one_mem_fallSubspace_iff [CommSemiring R] {F : Set (MvPolynomial σ R)} {i : ℕ} :
    (1 : MvPolynomial σ R) ∈ fallSubspace F i ↔ fallSubspace F i = polyDegLe σ R i := by
  refine ⟨fun h1 ↦ le_antisymm (fallSubspace_le_polyDegLe F i) fun p hp ↦ ?_, fun h ↦ ?_⟩
  · simpa using mul_mem_fallSubspace h1 p (by simpa using mem_polyDegLe_iff.mp hp)
  · rw [h, mem_polyDegLe_iff, MvPolynomial.totalDegree_one]; exact Nat.zero_le i

private def fallUnionIdeal [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    Ideal (MvPolynomial σ R) where
  carrier := ⋃ i : ℕ, (fallSubspace F i : Set (MvPolynomial σ R))
  zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem _⟩
  add_mem' {a b} ha hb := by
    obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j, add_mem (fallSubspace_mono_deg (le_max_left i j) hai)
      (fallSubspace_mono_deg (le_max_right i j) hbj)⟩
  smul_mem' c {a} ha := by
    obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨c.totalDegree + i, ?_⟩
    change c * a ∈ fallSubspace F (c.totalDegree + i)
    refine mul_mem_fallSubspace (fallSubspace_mono_deg (Nat.le_add_left i c.totalDegree) hai) c ?_
    exact (MvPolynomial.totalDegree_mul c a).trans
      (Nat.add_le_add_left (totalDegree_le_of_mem_fallSubspace hai) _)

/-- The union of all fall subspaces $V_{\mathcal{F}, i}$ equals `Ideal.span F`. -/
theorem iUnion_fallSubspace_eq_idealSpan [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    (⋃ i : ℕ, (fallSubspace F i : Set (MvPolynomial σ R))) =
      (Ideal.span F : Set (MvPolynomial σ R)) := by
  change (fallUnionIdeal F : Set (MvPolynomial σ R)) = (Ideal.span F : Set (MvPolynomial σ R))
  congr 1
  refine le_antisymm ?_ (Ideal.span_le.mpr fun f hf ↦
    Set.mem_iUnion.mpr ⟨f.totalDegree, subset_fallSubspace hf le_rfl⟩)
  intro p hp
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
  exact mem_idealSpan_of_mem_fallSubspace hpi

end FallSubspace

/-! ### 2. Degree-Bounded Fall Congruence `ModFall` -/

section ModFall

variable {σ R : Type*} [CommRing R]

/-- Polynomial congruence $f \equiv_i g \pmod{\mathcal{F}}$ at degree `i`, defined by
$f - g \in V_{\mathcal{F}, i}$. -/
def ModFall (F : Set (MvPolynomial σ R)) (i : ℕ) (f g : MvPolynomial σ R) : Prop :=
  f - g ∈ fallSubspace F i

/-- Definitional unfolding of `ModFall`. -/
theorem modFall_def (F : Set (MvPolynomial σ R)) (i : ℕ) (f g : MvPolynomial σ R) :
    ModFall F i f g = (f - g ∈ fallSubspace F i) := by rfl

@[simp, grind =]
theorem modFall_iff_sub_mem {F : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R} :
    ModFall F i f g ↔ f - g ∈ fallSubspace F i := by rfl

theorem modFall_zero_right {F : Set (MvPolynomial σ R)} {i : ℕ} {f : MvPolynomial σ R} :
    ModFall F i f 0 ↔ f ∈ fallSubspace F i := by simp [modFall_iff_sub_mem]

@[refl]
theorem ModFall.refl {F : Set (MvPolynomial σ R)} {i : ℕ} (f : MvPolynomial σ R) :
    ModFall F i f f := by simp [modFall_iff_sub_mem]

@[symm]
theorem ModFall.symm {F : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R}
    (h : ModFall F i f g) : ModFall F i g f := by
  rw [modFall_iff_sub_mem, ← neg_sub]; exact Submodule.neg_mem _ h

@[trans]
theorem ModFall.trans {F : Set (MvPolynomial σ R)} {i : ℕ} {f g h : MvPolynomial σ R}
    (h₁ : ModFall F i f g) (h₂ : ModFall F i g h) : ModFall F i f h := by
  rw [modFall_iff_sub_mem, ← sub_add_sub_cancel f g h]; exact add_mem h₁ h₂

theorem ModFall.mono_deg {F : Set (MvPolynomial σ R)} {i j : ℕ} {f g : MvPolynomial σ R}
    (hij : i ≤ j) (h : ModFall F i f g) : ModFall F j f g :=
  fallSubspace_mono_deg hij h

theorem ModFall.mono_set {F₁ F₂ : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R}
    (hF : F₁ ⊆ F₂) (h : ModFall F₁ i f g) : ModFall F₂ i f g :=
  fallSubspace_mono_set hF i h

theorem ModFall.of_mem_of_deg_le {F : Set (MvPolynomial σ R)} {i : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ F) (hd : f.totalDegree ≤ i) : ModFall F i f 0 :=
  modFall_zero_right.mpr (subset_fallSubspace hf hd)

theorem ModFall.sub_of_mem_of_deg_le {F : Set (MvPolynomial σ R)} {i : ℕ}
    {f g : MvPolynomial σ R} (hfg : f - g ∈ F) (hd : (f - g).totalDegree ≤ i) :
    ModFall F i f g := subset_fallSubspace hfg hd

theorem ModFall.add {F : Set (MvPolynomial σ R)} {i : ℕ} {f₁ g₁ f₂ g₂ : MvPolynomial σ R}
    (h₁ : ModFall F i f₁ g₁) (h₂ : ModFall F i f₂ g₂) : ModFall F i (f₁ + f₂) (g₁ + g₂) := by
  rw [modFall_iff_sub_mem, add_sub_add_comm]; exact add_mem h₁ h₂

theorem ModFall.neg {F : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R}
    (h : ModFall F i f g) : ModFall F i (-f) (-g) := by
  rw [modFall_iff_sub_mem, neg_sub_neg]; exact h.symm

theorem ModFall.sub {F : Set (MvPolynomial σ R)} {i : ℕ} {f₁ g₁ f₂ g₂ : MvPolynomial σ R}
    (h₁ : ModFall F i f₁ g₁) (h₂ : ModFall F i f₂ g₂) : ModFall F i (f₁ - f₂) (g₁ - g₂) := by
  rw [modFall_iff_sub_mem, sub_sub_sub_comm]; exact Submodule.sub_mem _ h₁ h₂

theorem ModFall.smul {F : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R}
    (c : R) (h : ModFall F i f g) : ModFall F i (c • f) (c • g) := by
  rw [modFall_iff_sub_mem, ← smul_sub]; exact Submodule.smul_mem _ c h

theorem ModFall.sum {ι : Type*} {F : Set (MvPolynomial σ R)} {i : ℕ} (s : Finset ι)
    {f g : ι → MvPolynomial σ R} (h : ∀ x ∈ s, ModFall F i (f x) (g x)) :
    ModFall F i (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [modFall_iff_sub_mem, ← Finset.sum_sub_distrib]; exact Submodule.sum_mem _ fun x hx ↦ h x hx

/-- Fall congruence preserves membership in `Ideal.span F`. -/
theorem ModFall.mem_idealSpan_iff {F : Set (MvPolynomial σ R)} {i : ℕ}
    {f g : MvPolynomial σ R} (h : ModFall F i f g) :
    f ∈ Ideal.span F ↔ g ∈ Ideal.span F := by
  have hsub : f - g ∈ Ideal.span F := mem_idealSpan_of_mem_fallSubspace h
  exact ⟨fun hf ↦ by simpa using Ideal.sub_mem _ hf hsub,
    fun hg ↦ by simpa using Ideal.add_mem _ hsub hg⟩

theorem ModFall.mul_left_of_deg {F : Set (MvPolynomial σ R)} {i j : ℕ}
    {f g : MvPolynomial σ R} (hij : i ≤ j) (hfg : ModFall F i f g) (h : MvPolynomial σ R)
    (hdeg : (h * (f - g)).totalDegree ≤ j) : ModFall F j (h * f) (h * g) := by
  rw [modFall_iff_sub_mem, ← mul_sub]
  exact mul_mem_fallSubspace (fallSubspace_mono_deg hij hfg) h hdeg

theorem ModFall.mul_right_of_deg {F : Set (MvPolynomial σ R)} {i j : ℕ}
    {f g : MvPolynomial σ R} (hij : i ≤ j) (hfg : ModFall F i f g) (h : MvPolynomial σ R)
    (hdeg : ((f - g) * h).totalDegree ≤ j) : ModFall F j (f * h) (g * h) := by
  rw [modFall_iff_sub_mem, ← sub_mul]
  exact mul_mem_fallSubspace_right (fallSubspace_mono_deg hij hfg) h hdeg

theorem ModFall.mul_left {F : Set (MvPolynomial σ R)} {i j : ℕ} {f g : MvPolynomial σ R}
    (hfg : ModFall F i f g) (h : MvPolynomial σ R) (hdeg : h.totalDegree + i ≤ j) :
    ModFall F j (h * f) (h * g) :=
  hfg.mul_left_of_deg ((Nat.le_add_left i h.totalDegree).trans hdeg) h <|
    (MvPolynomial.totalDegree_mul h (f - g)).trans <|
      (Nat.add_le_add_left (totalDegree_le_of_mem_fallSubspace hfg) _).trans hdeg

theorem ModFall.mul_right {F : Set (MvPolynomial σ R)} {i j : ℕ} {f g : MvPolynomial σ R}
    (hfg : ModFall F i f g) (h : MvPolynomial σ R) (hdeg : i + h.totalDegree ≤ j) :
    ModFall F j (f * h) (g * h) :=
  hfg.mul_right_of_deg ((Nat.le_add_right i h.totalDegree).trans hdeg) h <|
    (MvPolynomial.totalDegree_mul (f - g) h).trans <|
      (Nat.add_le_add_right (totalDegree_le_of_mem_fallSubspace hfg) _).trans hdeg

/-- Raising `f ≡_i g` to the `e`-th power yields `f^e ≡_j g^e` whenever `i ≤ j`,
`e * f.totalDegree ≤ j`, and `e * g.totalDegree ≤ j`. -/
theorem ModFall.pow_of_deg {F : Set (MvPolynomial σ R)} {i j : ℕ} {f g : MvPolynomial σ R}
    (hij : i ≤ j) (e : ℕ) (hfg : ModFall F i f g)
    (hf : e * f.totalDegree ≤ j) (hg : e * g.totalDegree ≤ j) :
    ModFall F j (f ^ e) (g ^ e) := by
  induction e with
  | zero => simp
  | succ k ih =>
    have hih : ModFall F j (f ^ k) (g ^ k) :=
      ih ((Nat.mul_le_mul_right f.totalDegree (Nat.le_succ k)).trans hf)
        ((Nat.mul_le_mul_right g.totalDegree (Nat.le_succ k)).trans hg)
    let m : ℕ := max f.totalDegree g.totalDegree
    have hm : (k + 1) * m ≤ j := by
      rcases max_choice f.totalDegree g.totalDegree with h | h <;> simpa [m, h] using ‹_›
    have hpf : (f ^ k).totalDegree ≤ k * m :=
      (MvPolynomial.totalDegree_pow f k).trans (Nat.mul_le_mul_left k (le_max_left _ _))
    have hpg : (g ^ k).totalDegree ≤ k * m :=
      (MvPolynomial.totalDegree_pow g k).trans (Nat.mul_le_mul_left k (le_max_right _ _))
    have h1 : ModFall F j (f * f ^ k) (f * g ^ k) :=
      hih.mul_left_of_deg le_rfl f <| (MvPolynomial.totalDegree_mul _ _).trans <|
        (Nat.add_le_add (le_max_left _ _)
          ((MvPolynomial.totalDegree_sub _ _).trans (max_le hpf hpg))).trans
          (by simpa [Nat.succ_mul, Nat.add_comm] using hm)
    have h2 : ModFall F j (f * g ^ k) (g * g ^ k) :=
      hfg.mul_right_of_deg hij (g ^ k) <| (MvPolynomial.totalDegree_mul _ _).trans <|
        (Nat.add_le_add (MvPolynomial.totalDegree_sub f g) hpg).trans
          (by simpa [Nat.succ_mul, Nat.add_comm] using hm)
    simpa [pow_succ'] using h1.trans h2

end ModFall

/-! ### 3. Fall Degrees, Last Fall Degree, and Gröbner Finiteness -/

section LastFallDegree

variable {σ R K : Type*}

/-- A positive integer `d ≥ 1` is a *fall degree* of `F` if
$V_{\mathcal{F}, d} \cap R_{\le d - 1} \ne V_{\mathcal{F}, d - 1}$. -/
def IsFallDegree [CommSemiring R] (F : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  1 ≤ d ∧ fallSubspace F d ⊓ polyDegLe σ R (d - 1) ≠ fallSubspace F (d - 1)

/-- Definitional unfolding of `IsFallDegree`. -/
theorem isFallDegree_def [CommSemiring R] (F : Set (MvPolynomial σ R)) (d : ℕ) :
    IsFallDegree F d =
      (1 ≤ d ∧ fallSubspace F d ⊓ polyDegLe σ R (d - 1) ≠ fallSubspace F (d - 1)) := by rfl

theorem fallSubspace_pred_le_inf [CommSemiring R] (F : Set (MvPolynomial σ R)) (d : ℕ) :
    fallSubspace F (d - 1) ≤ fallSubspace F d ⊓ polyDegLe σ R (d - 1) :=
  le_inf (fallSubspace_mono_deg (Nat.sub_le d 1)) (fallSubspace_le_polyDegLe F (d - 1))

theorem isFallDegree_iff_exists [CommSemiring R] {F : Set (MvPolynomial σ R)} {d : ℕ} :
    IsFallDegree F d ↔
      1 ≤ d ∧ ∃ p ∈ fallSubspace F d, p.totalDegree ≤ d - 1 ∧ p ∉ fallSubspace F (d - 1) := by
  rw [isFallDegree_def, Ne]
  refine and_congr_right fun _ ↦ ⟨fun hne ↦ ?_, fun ⟨p, hpd, hpdeg, hpnot⟩ heq ↦ ?_⟩
  · by_contra! hall
    exact hne (le_antisymm (fun p hp ↦ hall p hp.1 (mem_polyDegLe_iff.mp hp.2))
      (fallSubspace_pred_le_inf F d))
  · exact hpnot (heq ▸ ⟨hpd, mem_polyDegLe_iff.mpr hpdeg⟩)

@[simp]
theorem not_isFallDegree_zero [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    ¬ IsFallDegree F 0 := by rintro ⟨h, -⟩; omega

/-- The set of all fall degrees of `F`. -/
def fallDegreeSet [CommSemiring R] (F : Set (MvPolynomial σ R)) : Set ℕ :=
  {d : ℕ | IsFallDegree F d}

/-- Definitional unfolding of `fallDegreeSet`. -/
theorem fallDegreeSet_def [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    fallDegreeSet F = {d : ℕ | IsFallDegree F d} := by rfl

@[simp, grind =]
theorem mem_fallDegreeSet_iff [CommSemiring R] {F : Set (MvPolynomial σ R)} {d : ℕ} :
    d ∈ fallDegreeSet F ↔ IsFallDegree F d := by rfl

/-- The *last fall degree* $d_{\mathcal{F}} = \sup \mathrm{fallDegreeSet}(\mathcal{F})$. -/
def lastFallDegree [CommSemiring R] (F : Set (MvPolynomial σ R)) : ℕ :=
  sSup (fallDegreeSet F)

/-- Definitional unfolding of `lastFallDegree`. -/
theorem lastFallDegree_def [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    lastFallDegree F = sSup (fallDegreeSet F) := by rfl

@[simp, grind =]
theorem lastFallDegree_empty [CommSemiring R] :
    lastFallDegree (∅ : Set (MvPolynomial σ R)) = 0 := by
  have hemp : fallDegreeSet (∅ : Set (MvPolynomial σ R)) = ∅ := by
    ext d; simp [isFallDegree_iff_exists]
  simp [lastFallDegree_def, hemp]

theorem lastFallDegree_eq_zero_of_one_mem_zero [CommSemiring R] {F : Set (MvPolynomial σ R)}
    (h1 : (1 : MvPolynomial σ R) ∈ fallSubspace F 0) : lastFallDegree F = 0 := by
  have hall (i : ℕ) : fallSubspace F i = polyDegLe σ R i :=
    one_mem_fallSubspace_iff.mp (fallSubspace_mono_deg (Nat.zero_le i) h1)
  have hemp : fallDegreeSet F = ∅ := by
    ext d
    simp only [mem_fallDegreeSet_iff, isFallDegree_iff_exists, hall, mem_polyDegLe_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ _ _ hpd hpnot; exact hpnot hpd
  simp [lastFallDegree_def, hemp]

@[simp]
theorem lastFallDegree_singleton_one [CommSemiring R] :
    lastFallDegree ({(1 : MvPolynomial σ R)} : Set (MvPolynomial σ R)) = 0 :=
  lastFallDegree_eq_zero_of_one_mem_zero <| subset_fallSubspace (Set.mem_singleton 1) (by simp)

/-- Over any field `K` and finite variable set `σ`, `fallDegreeSet F` is bounded above via a finite
`MonomialOrder.degLex` Gröbner basis of `Ideal.span F`. -/
theorem bddAbove_fallDegreeSet [Field K] [Finite σ] (F : Set (MvPolynomial σ K)) :
    BddAbove (fallDegreeSet F) := by
  classical
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  let U : Ideal (MvPolynomial σ K) := fallUnionIdeal F
  obtain ⟨G, hG⟩ := MonomialOrder.exists_finset_isGroebnerBasis MonomialOrder.degLex U
  have hexN : ∀ S : Finset (MvPolynomial σ K), (S : Set (MvPolynomial σ K)) ⊆ U →
      ∃ N : ℕ, ∀ g ∈ S, g ∈ fallSubspace F N := by
    intro S; induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨0, by simp⟩
    | insert a s _ ih =>
      intro hsub
      obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.mp (hsub (Finset.mem_insert_self a s))
      obtain ⟨N₂, hN₂⟩ := ih (Set.Subset.trans (Finset.subset_insert a s) hsub)
      refine ⟨max N₁ N₂, fun g hg ↦ ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hgs
      · exact fallSubspace_mono_deg (le_max_left N₁ N₂) hN₁
      · exact fallSubspace_mono_deg (le_max_right N₁ N₂) (hN₂ g hgs)
  obtain ⟨N, hN⟩ := hexN G hG.subset
  have hmem_max : ∀ p ∈ U, p ∈ fallSubspace F (max N p.totalDegree) := by
    intro p hpU
    rcases eq_or_ne p 0 with rfl | hp0
    · exact zero_mem _
    obtain ⟨q, hqp, hqdeg⟩ := (hG.isRemainder_zero_iff_mem.mpr hpU).exists_linearCombination
    rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hqp
    have hsum : ∑ b ∈ q.support, q b • (b : MvPolynomial σ K) ∈
        fallSubspace F (max N p.totalDegree) := by
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      rw [smul_eq_mul]
      rcases eq_or_ne (q b * (b : MvPolynomial σ K)) 0 with hmul0 | hmul0
      · rw [hmul0]; exact zero_mem _
      have hqb0 : q b ≠ 0 := left_ne_zero_of_mul hmul0
      have hb0 : (b : MvPolynomial σ K) ≠ 0 := right_ne_zero_of_mul hmul0
      have hle_syn :=
        (MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hqb0 hp0).mp (hqdeg b)
      have hmul_deg :
          MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree (q b * (b : MvPolynomial σ K))) ≤
            MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree p) :=
        MonomialOrder.degLex.toSyn_degree_mul_le.trans ((add_comm _ _).trans_le hle_syn)
      have htot : (q b * (b : MvPolynomial σ K)).totalDegree ≤ max N p.totalDegree :=
        (MvPolynomial.degLex_totalDegree_monotone hmul_deg).trans (le_max_right N p.totalDegree)
      exact mul_mem_fallSubspace
        (fallSubspace_mono_deg (le_max_left N p.totalDegree) (hN b.1 b.2)) (q b) htot
    rwa [← hqp] at hsum
  refine ⟨N, fun d hd ↦ ?_⟩
  obtain ⟨_, p, hpd, hpdeg, hpnot⟩ := isFallDegree_iff_exists.mp hd
  by_contra! hNd
  exact hpnot (fallSubspace_mono_deg (max_le (by omega) hpdeg)
    (hmem_max p (Set.mem_iUnion.mpr ⟨d, hpd⟩)))

theorem le_lastFallDegree [Field K] [Finite σ] {F : Set (MvPolynomial σ K)} {d : ℕ}
    (hd : IsFallDegree F d) : d ≤ lastFallDegree F :=
  le_csSup (bddAbove_fallDegreeSet F) hd

theorem isFallDegree_lastFallDegree_of_pos [Field K] [Finite σ] {F : Set (MvPolynomial σ K)}
    (hpos : 0 < lastFallDegree F) : IsFallDegree F (lastFallDegree F) := by
  have hne : (fallDegreeSet F).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [lastFallDegree_def, hemp] at hpos
  exact Nat.sSup_mem hne (bddAbove_fallDegreeSet F)

theorem lastFallDegree_le_iff [Field K] [Finite σ] {F : Set (MvPolynomial σ K)} {B : ℕ} :
    lastFallDegree F ≤ B ↔ ∀ d, IsFallDegree F d → d ≤ B := by
  refine ⟨fun h d hd ↦ (le_lastFallDegree hd).trans h, fun h ↦ ?_⟩
  rcases (fallDegreeSet F).eq_empty_or_nonempty with hemp | hne
  · simp [lastFallDegree_def, hemp]
  · exact csSup_le hne h

theorem lastFallDegree_eq_zero_iff [Field K] [Finite σ] {F : Set (MvPolynomial σ K)} :
    lastFallDegree F = 0 ↔ ∀ d, ¬ IsFallDegree F d := by
  rw [← Nat.le_zero, lastFallDegree_le_iff]
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ (h d hd).elim⟩
  have hd1 := hd.1; have hd0 := h d hd; omega

/-- Fundamental characterization of the last fall degree: $d_{\mathcal{F}} \le B$ if and only if
$V_{\mathcal{F}, i} = I \cap R_{\le i}$ for every $i \ge B$, where
$I = \langle \mathcal{F} \rangle$. -/
theorem lastFallDegree_le_iff_forall_ge_eq_idealDeg [Field K] [Finite σ]
    {F : Set (MvPolynomial σ K)} {B : ℕ} :
    lastFallDegree F ≤ B ↔
      ∀ i ≥ B, fallSubspace F i = (Ideal.span F).restrictScalars K ⊓ polyDegLe σ K i := by
  rw [lastFallDegree_le_iff]
  refine ⟨fun hno i hi ↦ le_antisymm (fallSubspace_le_idealDeg F i) fun p hp ↦ ?_,
    fun heq d hd ↦ ?_⟩
  · obtain ⟨hpI, hpdeg⟩ := Submodule.mem_inf.mp hp
    rw [mem_polyDegLe_iff] at hpdeg
    have hpU : p ∈ ⋃ k : ℕ, (fallSubspace F k : Set (MvPolynomial σ K)) := by
      rwa [iUnion_fallSubspace_eq_idealSpan]
    obtain ⟨k, hpk⟩ := Set.mem_iUnion.mp hpU
    have hdesc : ∀ t : ℕ, p ∈ fallSubspace F (i + t) → p ∈ fallSubspace F i := by
      intro t; induction t with
      | zero => simp
      | succ r ih =>
        intro hpr; apply ih
        have hnot : ¬ IsFallDegree F (i + r + 1) := fun hdf ↦ by
          have := hno (i + r + 1) hdf; omega
        by_contra hpnot
        exact hnot <| isFallDegree_iff_exists.mpr ⟨by omega, p, hpr, hpdeg.trans (by omega), hpnot⟩
    exact hdesc (k - i) (fallSubspace_mono_deg (by omega) hpk)
  · by_contra! hBd
    exact hd.2 (by rw [heq d (by omega), heq (d - 1) (by omega), inf_assoc,
      inf_eq_right.mpr (polyDegLe_mono (Nat.sub_le d 1))])

theorem fallSubspace_eq_idealDeg_of_lastFallDegree_le [Field K] [Finite σ]
    {F : Set (MvPolynomial σ K)} {i : ℕ} (hi : lastFallDegree F ≤ i) :
    fallSubspace F i = (Ideal.span F).restrictScalars K ⊓ polyDegLe σ K i :=
  lastFallDegree_le_iff_forall_ge_eq_idealDeg.mp le_rfl i hi

/-- If `fallSubspace F₁ i = fallSubspace F₂ i` for all `i ≥ B`, then
`max (lastFallDegree F₁) B = max (lastFallDegree F₂) B`. -/
theorem max_lastFallDegree_eq_of_fallSubspace_eq_ge [Field K] [Finite σ]
    {F₁ F₂ : Set (MvPolynomial σ K)} {B : ℕ}
    (heq : ∀ i ≥ B, fallSubspace F₁ i = fallSubspace F₂ i) :
    max (lastFallDegree F₁) B = max (lastFallDegree F₂) B := by
  have hiff : ∀ d > B, IsFallDegree F₁ d ↔ IsFallDegree F₂ d := fun d hd ↦ by
    simp only [isFallDegree_def, heq d (by omega), heq (d - 1) (by omega)]
  refine le_antisymm (max_le (lastFallDegree_le_iff.mpr fun d hd ↦ ?_) (le_max_right _ _))
    (max_le (lastFallDegree_le_iff.mpr fun d hd ↦ ?_) (le_max_right _ _))
  · rcases le_or_gt d B with hle | hgt
    · exact hle.trans (le_max_right _ _)
    · exact (le_lastFallDegree ((hiff d hgt).mp hd)).trans (le_max_left _ _)
  · rcases le_or_gt d B with hle | hgt
    · exact hle.trans (le_max_right _ _)
    · exact (le_lastFallDegree ((hiff d hgt).mpr hd)).trans (le_max_left _ _)

end LastFallDegree

/-! ### 4. Invariance under Linear Change of Variables and Equations -/

section Invariance

variable {σ τ R K : Type*}

theorem fallSubspace_image_algEquiv [CommSemiring R]
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (hdeg : ∀ p : MvPolynomial σ R, (φ p).totalDegree = p.totalDegree)
    (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace (φ '' F) i = (fallSubspace F i).map φ.toLinearMap := by
  refine le_antisymm ?_ ?_
  · refine fallSubspace_le_of_closed ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩ hdf
      exact ⟨f, subset_fallSubspace hf ((hdeg f).symm.trans_le hdf), rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ h hmul
      refine ⟨φ.symm h * g, mul_mem_fallSubspace hg (φ.symm h) ?_, by simp⟩
      rw [← hdeg (φ.symm h * g), map_mul, φ.apply_symm_apply]; exact hmul
  · rw [Submodule.map_le_iff_le_comap]
    refine fallSubspace_le_of_closed
      (fun f hf hdf ↦ subset_fallSubspace ⟨f, hf, rfl⟩ ((hdeg f).trans_le hdf)) ?_
    intro g hg h hmul
    change φ (h * g) ∈ fallSubspace (φ '' F) i
    rw [map_mul]
    exact mul_mem_fallSubspace hg (φ h)
      (by simpa only [AlgEquiv.toLinearMap_apply, ← map_mul, hdeg] using hmul)

theorem modFall_algEquiv_iff [CommRing R]
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (hdeg : ∀ p : MvPolynomial σ R, (φ p).totalDegree = p.totalDegree)
    {F : Set (MvPolynomial σ R)} {i : ℕ} {f g : MvPolynomial σ R} :
    ModFall (φ '' F) i (φ f) (φ g) ↔ ModFall F i f g := by
  rw [modFall_iff_sub_mem, modFall_iff_sub_mem, fallSubspace_image_algEquiv φ hdeg, ← map_sub]
  exact ⟨fun ⟨p, hp, hpφ⟩ ↦ φ.injective hpφ ▸ hp, fun h ↦ ⟨f - g, h, rfl⟩⟩

theorem isFallDegree_image_algEquiv_iff [CommSemiring R]
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (hdeg : ∀ p : MvPolynomial σ R, (φ p).totalDegree = p.totalDegree)
    {F : Set (MvPolynomial σ R)} {d : ℕ} :
    IsFallDegree (φ '' F) d ↔ IsFallDegree F d := by
  simp only [isFallDegree_iff_exists, fallSubspace_image_algEquiv φ hdeg, Submodule.mem_map,
    AlgEquiv.toLinearMap_apply]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpdeg, hpnot⟩
    exact ⟨p, hp, (hdeg p).symm.trans_le hpdeg, fun hp' ↦ hpnot ⟨p, hp', rfl⟩⟩
  · rintro ⟨p, hp, hpdeg, hpnot⟩
    exact ⟨φ p, ⟨p, hp, rfl⟩, (hdeg p).trans_le hpdeg,
      fun ⟨q, hq, hqp⟩ ↦ hpnot (φ.injective hqp ▸ hq)⟩

theorem lastFallDegree_image_algEquiv [CommSemiring R]
    (φ : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (hdeg : ∀ p : MvPolynomial σ R, (φ p).totalDegree = p.totalDegree)
    (F : Set (MvPolynomial σ R)) :
    lastFallDegree (φ '' F) = lastFallDegree F := by
  have heq : fallDegreeSet (φ '' F) = fallDegreeSet F := by
    ext d; exact isFallDegree_image_algEquiv_iff φ hdeg
  rw [lastFallDegree_def, lastFallDegree_def, heq]

theorem lastFallDegree_renameEquiv [CommSemiring R] (e : σ ≃ τ) (F : Set (MvPolynomial σ R)) :
    lastFallDegree (MvPolynomial.renameEquiv R e '' F) = lastFallDegree F :=
  lastFallDegree_image_algEquiv (MvPolynomial.renameEquiv R e)
    (fun p ↦ MvPolynomial.totalDegree_renameEquiv e p) F

/-- Pullback $\lambda^*(\mathcal{F}) = \{f \circ \lambda : f \in \mathcal{F}\}$ of a polynomial set
along `g : GL σ R`. -/
def pullbackPolySet [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) : Set (MvPolynomial σ R) :=
  pullbackGL g '' F

/-- Definitional unfolding of `pullbackPolySet`. -/
theorem pullbackPolySet_def [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) :
    pullbackPolySet g F = pullbackGL g '' F := by rfl

@[simp, grind =]
theorem mem_pullbackPolySet_iff [Fintype σ] [DecidableEq σ] [CommRing R]
    {g : Matrix.GeneralLinearGroup σ R} {F : Set (MvPolynomial σ R)} {q : MvPolynomial σ R} :
    q ∈ pullbackPolySet g F ↔ ∃ p ∈ F, pullbackGL g p = q := by rfl

@[simp]
theorem pullbackPolySet_one [Fintype σ] [DecidableEq σ] [CommRing R]
    (F : Set (MvPolynomial σ R)) :
    pullbackPolySet (1 : Matrix.GeneralLinearGroup σ R) F = F := by simp [pullbackPolySet_def]

@[simp]
theorem pullbackPolySet_union [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F₁ F₂ : Set (MvPolynomial σ R)) :
    pullbackPolySet g (F₁ ∪ F₂) = pullbackPolySet g F₁ ∪ pullbackPolySet g F₂ :=
  Set.image_union _ _ _

theorem pullbackPolySet_mul [Fintype σ] [DecidableEq σ] [CommRing R]
    (g₁ g₂ : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) :
    pullbackPolySet (g₁ * g₂) F = pullbackPolySet g₂ (pullbackPolySet g₁ F) := by
  ext q; simp only [mem_pullbackPolySet_iff, pullbackGL_mul]
  exact ⟨fun ⟨p, hp, hpq⟩ ↦ ⟨pullbackGL g₁ p, ⟨p, hp, rfl⟩, hpq⟩,
    fun ⟨_, ⟨p, hp, rfl⟩, hpq⟩ ↦ ⟨p, hp, hpq⟩⟩

theorem fallSubspace_pullbackPolySet [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) (i : ℕ) :
    fallSubspace (pullbackPolySet g F) i =
      (fallSubspace F i).map (pullbackGL g).toLinearMap :=
  fallSubspace_image_algEquiv (pullbackGL g) (totalDegree_pullbackGL g) F i

theorem isFallDegree_pullbackPolySet_iff [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) (d : ℕ) :
    IsFallDegree (pullbackPolySet g F) d ↔ IsFallDegree F d :=
  isFallDegree_image_algEquiv_iff (pullbackGL g) (totalDegree_pullbackGL g)

/-- Invariance of the last fall degree under $\mathrm{GL}_\sigma(R)$ linear changes of variables. -/
@[simp]
theorem lastFallDegree_pullbackPolySet [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) :
    lastFallDegree (pullbackPolySet g F) = lastFallDegree F :=
  lastFallDegree_image_algEquiv (pullbackGL g) (totalDegree_pullbackGL g) F

/-- Zero locus of a pulled-back polynomial set:
$Z(\lambda^*(\mathcal{F})) = \lambda^{-1}(Z(\mathcal{F}))$. -/
theorem zeroLocus_idealSpan_pullbackPolySet [Fintype σ] [DecidableEq σ] [Field K]
    (g : Matrix.GeneralLinearGroup σ K) (F : Set (MvPolynomial σ K)) :
    MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g F)) =
      (fun x ↦ g⁻¹.1 *ᵥ x) '' MvPolynomial.zeroLocus K (Ideal.span F) := by
  have haev : ∀ (x : σ → K) (p : MvPolynomial σ K),
      MvPolynomial.aeval x (pullbackGL g p) = MvPolynomial.aeval (g.1 *ᵥ x) p := by
    intro x p; rw [aeval_pullbackGL]; congr 1
  ext x
  simp only [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, mem_pullbackPolySet_iff,
    forall_exists_index, and_imp, Set.mem_image]
  constructor
  · intro hx
    refine ⟨g.1 *ᵥ x, fun p hp ↦ ?_, by simp [Matrix.mulVec_mulVec]⟩
    have hxp := hx (pullbackGL g p) p hp rfl
    rwa [haev] at hxp
  · rintro ⟨y, hy, rfl⟩ _ p hp rfl
    rw [haev]
    simpa [Matrix.mulVec_mulVec] using hy p hp

/-- Linear change of equations above degree `d`: if `F₁` and `F₂` have total degrees bounded by `d`
and span the same $R$-submodule, then `fallSubspace (F₁ ∪ E) i = fallSubspace (F₂ ∪ E) i` for all
`i ≥ d` and any auxiliary equation set `E`. -/
theorem fallSubspace_union_eq_of_deg_le_of_span_eq [CommSemiring R]
    {F₁ F₂ E : Set (MvPolynomial σ R)} {d i : ℕ}
    (h₁ : ∀ f ∈ F₁, f.totalDegree ≤ d) (h₂ : ∀ f ∈ F₂, f.totalDegree ≤ d)
    (hspan : Submodule.span R F₁ = Submodule.span R F₂) (hi : d ≤ i) :
    fallSubspace (F₁ ∪ E) i = fallSubspace (F₂ ∪ E) i := by
  have hle : ∀ {A B : Set (MvPolynomial σ R)},
      (∀ f ∈ B, f.totalDegree ≤ d) → Submodule.span R A ≤ Submodule.span R B →
      fallSubspace (A ∪ E) i ≤ fallSubspace (B ∪ E) i := fun hB hAB ↦
    fallSubspace_le_of_subset_fallSubspace fun f hf hdf ↦
      hf.elim (fun hfA ↦ Submodule.span_le.mpr
        (fun b hb ↦ subset_fallSubspace (Or.inl hb) ((hB b hb).trans hi))
        (hAB (Submodule.subset_span hfA)))
        (fun hfE ↦ subset_fallSubspace (Or.inr hfE) hdf)
  exact le_antisymm (hle h₂ hspan.le) (hle h₁ hspan.symm.le)

theorem fallSubspace_eq_of_deg_le_of_span_eq [CommSemiring R]
    {F₁ F₂ : Set (MvPolynomial σ R)} {d i : ℕ}
    (h₁ : ∀ f ∈ F₁, f.totalDegree ≤ d) (h₂ : ∀ f ∈ F₂, f.totalDegree ≤ d)
    (hspan : Submodule.span R F₁ = Submodule.span R F₂) (hi : d ≤ i) :
    fallSubspace F₁ i = fallSubspace F₂ i := by
  simpa using fallSubspace_union_eq_of_deg_le_of_span_eq (E := ∅) h₁ h₂ hspan hi

/-- Upper bounds `M ≥ d` on `lastFallDegree (F₂ ∪ E)` transfer across linear changes of equations
between degree-`≤ d` generator sets `F₁` and `F₂`. -/
theorem lastFallDegree_union_le_of_deg_le_of_span_eq [Field K] [Finite σ]
    {F₁ F₂ E : Set (MvPolynomial σ K)} {d M : ℕ}
    (h₁ : ∀ f ∈ F₁, f.totalDegree ≤ d) (h₂ : ∀ f ∈ F₂, f.totalDegree ≤ d)
    (hspan : Submodule.span K F₁ = Submodule.span K F₂)
    (hdM : d ≤ M) (hle : lastFallDegree (F₂ ∪ E) ≤ M) :
    lastFallDegree (F₁ ∪ E) ≤ M := by
  have hmax := max_lastFallDegree_eq_of_fallSubspace_eq_ge (F₁ := F₁ ∪ E) (F₂ := F₂ ∪ E) (B := d)
    (fun i hi ↦ fallSubspace_union_eq_of_deg_le_of_span_eq (E := E) h₁ h₂ hspan hi)
  exact (le_max_left _ d).trans (hmax.trans_le (max_le hle hdM))

/-- Pure-degree linear change of equations: if all nonzero elements of `E₁` and `E₂` have exact
total degree `p` and `Submodule.span R E₁ = Submodule.span R E₂`, then
`fallSubspace (A ∪ E₁) i = fallSubspace (A ∪ E₂) i` for every `i : ℕ`. -/
theorem fallSubspace_union_eq_of_pure_deg_span_eq [CommSemiring R]
    {A E₁ E₂ : Set (MvPolynomial σ R)} {p : ℕ}
    (hE₁ : ∀ f ∈ E₁, f = 0 ∨ f.totalDegree = p)
    (hE₂ : ∀ f ∈ E₂, f = 0 ∨ f.totalDegree = p)
    (hspan : Submodule.span R E₁ = Submodule.span R E₂) (i : ℕ) :
    fallSubspace (A ∪ E₁) i = fallSubspace (A ∪ E₂) i := by
  have hle : ∀ {S₁ S₂ : Set (MvPolynomial σ R)},
      (∀ f ∈ S₁, f = 0 ∨ f.totalDegree = p) → (∀ f ∈ S₂, f = 0 ∨ f.totalDegree = p) →
      Submodule.span R S₁ ≤ Submodule.span R S₂ →
      fallSubspace (A ∪ S₁) i ≤ fallSubspace (A ∪ S₂) i := by
    intro S₁ S₂ hS₁ hS₂ hsub
    refine fallSubspace_le_of_subset_fallSubspace fun f hf hdf ↦ ?_
    rcases hf with hfA | hfS₁
    · exact subset_fallSubspace (Or.inl hfA) hdf
    · rcases hS₁ f hfS₁ with rfl | hfp
      · exact zero_mem _
      · refine Submodule.span_le.mpr (fun g hg ↦ ?_) (hsub (Submodule.subset_span hfS₁))
        rcases hS₂ g hg with rfl | hgp
        · exact zero_mem _
        · exact subset_fallSubspace (Or.inr hg) (hgp.trans_le (hfp ▸ hdf))
  exact le_antisymm (hle hE₁ hE₂ hspan.le) (hle hE₂ hE₁ hspan.symm.le)

/-- Pure-degree linear changes of equations preserve `lastFallDegree` identically. -/
theorem lastFallDegree_union_eq_of_pure_deg_span_eq [CommSemiring R]
    {A E₁ E₂ : Set (MvPolynomial σ R)} {p : ℕ}
    (hE₁ : ∀ f ∈ E₁, f = 0 ∨ f.totalDegree = p)
    (hE₂ : ∀ f ∈ E₂, f = 0 ∨ f.totalDegree = p)
    (hspan : Submodule.span R E₁ = Submodule.span R E₂) :
    lastFallDegree (A ∪ E₁) = lastFallDegree (A ∪ E₂) := by
  have heq : fallDegreeSet (A ∪ E₁) = fallDegreeSet (A ∪ E₂) := by
    ext d; simp [isFallDegree_def, fallSubspace_union_eq_of_pure_deg_span_eq hE₁ hE₂ hspan]
  rw [lastFallDegree_def, lastFallDegree_def, heq]

end Invariance

/-! ### 5. Coordinate Reduction and Product Decomposition Bound -/

section ProductDecompositionBound

variable {σ R K : Type*}

theorem totalDegree_aeval_X_le [CommSemiring R] (i : σ) (q : Polynomial R) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) q).totalDegree ≤ q.natDegree := by
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he ↦ ?_)
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  calc (algebraMap R (MvPolynomial σ R) (q.coeff e) *
          (MvPolynomial.X i : MvPolynomial σ R) ^ e).totalDegree
      ≤ (MvPolynomial.C (q.coeff e) : MvPolynomial σ R).totalDegree +
          ((MvPolynomial.X i : MvPolynomial σ R) ^ e).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + e * (MvPolynomial.X i : MvPolynomial σ R).totalDegree :=
        Nat.add_le_add (MvPolynomial.totalDegree_C (q.coeff e)).le
          (MvPolynomial.totalDegree_pow _ _)
    _ ≤ e * 1 := by simpa using Nat.mul_le_mul_left e (totalDegree_X_le_one i)
    _ ≤ q.natDegree := by simpa using Polynomial.le_natDegree_of_mem_supp e he

theorem totalDegree_prod_X_sub_C_le [CommRing R] (i : σ) (S : Finset R) :
    (∏ a ∈ S, (MvPolynomial.X i - MvPolynomial.C a : MvPolynomial σ R)).totalDegree ≤ S.card :=
  (MvPolynomial.totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦
      (MvPolynomial.totalDegree_sub_C_le _ _).trans (totalDegree_X_le_one i)).trans_eq (by simp)

private lemma natDegree_X_pow_sub_of_monic [CommRing R] {P : Polynomial R} (hP : P.Monic)
    (hd : 1 ≤ P.natDegree) :
    (Polynomial.X ^ P.natDegree - P).natDegree ≤ P.natDegree - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN; rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rcases eq_or_lt_of_le (show P.natDegree ≤ N by omega) with rfl | hlt
  · simp [hP.coeff_natDegree]
  · simp [ne_of_gt hlt, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma monomial_eq_mul_X_pow [CommSemiring R]
    {s : σ →₀ ℕ} {i : σ} {d : ℕ} (hdi : d ≤ s i) (c : R) :
    MvPolynomial.monomial s c =
      MvPolynomial.monomial (s - Finsupp.single i d) c * MvPolynomial.X i ^ d := by
  classical
  have hle : Finsupp.single i d ≤ s := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hdi
    · simp [hji]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    tsub_add_cancel_of_le hle]

/-- Multivariate coordinate reduction modulo monic univariate polynomials in `fallSubspace F B`:
every polynomial `f` is congruent modulo `F` at degree `max B f.totalDegree` to a polynomial `r`
with `r.totalDegree ≤ f.totalDegree` and `r.degreeOf i < (P i).natDegree` for all `i`. -/
theorem exists_modFall_degreeOf_lt_of_monic_mem_fallSubspace [CommRing R]
    {F : Set (MvPolynomial σ R)} {B : ℕ} (P : σ → Polynomial R)
    (hmonic : ∀ i, (P i).Monic) (hpos : ∀ i, 1 ≤ (P i).natDegree)
    (hmem : ∀ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) (P i) ∈ fallSubspace F B)
    (f : MvPolynomial σ R) :
    ∃ r : MvPolynomial σ R,
      ModFall F (max B f.totalDegree) f r ∧
      r.totalDegree ≤ f.totalDegree ∧
      ∀ i, r.degreeOf i < (P i).natDegree := by
  classical
  let M : ℕ := max B f.totalDegree
  have hBM : B ≤ M := le_max_left B f.totalDegree
  suffices hstep : ∀ k : ℕ, k ≤ M → ∀ g : MvPolynomial σ R, g.totalDegree ≤ k →
      ∃ r : MvPolynomial σ R,
        ModFall F M g r ∧ r.totalDegree ≤ k ∧ ∀ i, r.degreeOf i < (P i).natDegree by
    exact hstep f.totalDegree (le_max_right B f.totalDegree) f le_rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkM g hgk
    have hmon : ∀ s : σ →₀ ℕ, ∃ r : MvPolynomial σ R, s ∈ g.support →
        ModFall F M (MvPolynomial.monomial s (g.coeff s)) r ∧
        r.totalDegree ≤ k ∧ ∀ i, r.degreeOf i < (P i).natDegree := by
      intro s
      by_cases hs : s ∈ g.support
      · have hsdeg : s.degree ≤ k := (MvPolynomial.le_totalDegree hs).trans hgk
        by_cases hbad : ∃ i ∈ s.support, (P i).natDegree ≤ s i
        · obtain ⟨i, his, hdi⟩ := hbad
          let di : ℕ := (P i).natDegree
          have hdi_pos : 1 ≤ di := hpos i
          have hsi_deg : s i ≤ s.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) his
          have hk_pos : 1 ≤ k := (hdi_pos.trans hdi).trans (hsi_deg.trans hsdeg)
          let s' : σ →₀ ℕ := s - Finsupp.single i di
          have hs'_add : s' + Finsupp.single i di = s := tsub_add_cancel_of_le fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa [di] using hdi
            · simp [hji]
          have hs'_deg : s'.degree + di = s.degree := by
            rw [← hs'_add, map_add, Finsupp.degree_single]
          have hs'_mon : (MvPolynomial.monomial s' (g.coeff s)).totalDegree ≤ s'.degree :=
            MvPolynomial.totalDegree_monomial_le s' (g.coeff s)
          let Q : Polynomial R := Polynomial.X ^ di - P i
          have hQ_deg :
              (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) Q).totalDegree ≤ di - 1 :=
            (totalDegree_aeval_X_le i Q).trans (natDegree_X_pow_sub_of_monic (hmonic i) hdi_pos)
          let v : MvPolynomial σ R := MvPolynomial.monomial s' (g.coeff s) *
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) (P i)
          let q : MvPolynomial σ R := MvPolynomial.monomial s' (g.coeff s) *
            Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ R) Q
          have hdecomp : MvPolynomial.monomial s (g.coeff s) - q = v := by
            rw [monomial_eq_mul_X_pow hdi (g.coeff s), ← mul_sub]
            congr 1; simp only [Q, map_sub, map_pow, Polynomial.aeval_X]; ring
          have hv_mem : v ∈ fallSubspace F M :=
            mul_mem_fallSubspace (fallSubspace_mono_deg hBM (hmem i)) _ <|
              (MvPolynomial.totalDegree_mul _ _).trans <|
                (Nat.add_le_add hs'_mon (totalDegree_aeval_X_le i _)).trans
                  (hs'_deg.trans_le (hsdeg.trans hkM))
          have hq_deg : q.totalDegree ≤ k - 1 :=
            (MvPolynomial.totalDegree_mul _ _).trans <|
              (Nat.add_le_add hs'_mon hQ_deg).trans (by omega)
          obtain ⟨r, hqr, hrk, hrdeg⟩ := ih (k - 1) (by omega) (by omega) q hq_deg
          have hmq : ModFall F M (MvPolynomial.monomial s (g.coeff s)) q := by
            rw [modFall_iff_sub_mem, hdecomp]; exact hv_mem
          exact ⟨r, fun _ ↦ ⟨hmq.trans hqr, hrk.trans (Nat.sub_le k 1), hrdeg⟩⟩
        · push Not at hbad
          refine ⟨MvPolynomial.monomial s (g.coeff s), fun _ ↦ ⟨ModFall.refl _,
            (MvPolynomial.totalDegree_monomial_le _ _).trans hsdeg, fun i ↦ ?_⟩⟩
          rw [MvPolynomial.degreeOf_lt_iff (hpos i)]
          intro m hm
          have hms : m = s := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hms
          by_cases his : i ∈ m.support
          · exact hbad i his
          · rw [Finsupp.notMem_support_iff.mp his]; exact hpos i
      · exact ⟨0, fun h ↦ absurd h hs⟩
    choose r hr using hmon
    refine ⟨∑ s ∈ g.support, r s, ?_, ?_, fun i ↦ ?_⟩
    · conv_lhs => rw [g.as_sum]
      exact ModFall.sum g.support fun s hs ↦ (hr s hs).1
    · exact (MvPolynomial.totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun s hs ↦ (hr s hs).2.1)
    · rw [MvPolynomial.degreeOf_lt_iff (hpos i)]
      intro m hm
      obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      exact (MvPolynomial.degreeOf_lt_iff (hpos i)).mp ((hr s hs).2.2 i) m hms

/-- Box-vanishing criterion for fall subspaces: if `Ideal.span F` vanishes on $\prod_i V_i$ and
each nodal polynomial $\prod_{a \in V_i} (X_i - a)$ belongs to `fallSubspace F B`, then
`fallSubspace F m = (Ideal.span F) ⊓ polyDegLe σ K m` for all `m ≥ B`. -/
theorem fallSubspace_eq_idealDeg_of_prod_zeroLocus_of_nodal_mem [Field K] [Finite σ]
    {F : Set (MvPolynomial σ K)} {V : σ → Finset K} {B m : ℕ}
    (hvan : ∀ p ∈ Ideal.span F, ∀ x : σ → K, (∀ i, x i ∈ V i) → MvPolynomial.eval x p = 0)
    (hnodal : ∀ i : σ,
      (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈ fallSubspace F B)
    (hm : B ≤ m) :
    fallSubspace F m = (Ideal.span F).restrictScalars K ⊓ polyDegLe σ K m := by
  refine le_antisymm (fallSubspace_le_idealDeg F m) fun f hf ↦ ?_
  obtain ⟨hfI, hfdeg⟩ := Submodule.mem_inf.mp hf
  rw [mem_polyDegLe_iff] at hfdeg
  by_cases hemp : ∃ i : σ, V i = ∅
  · obtain ⟨i, hi⟩ := hemp
    have h1 : (1 : MvPolynomial σ K) ∈ fallSubspace F m := by
      simpa [hi] using fallSubspace_mono_deg hm (hnodal i)
    exact (one_mem_fallSubspace_iff.mp h1).symm ▸ mem_polyDegLe_iff.mpr hfdeg
  · push Not at hemp
    let P : σ → Polynomial K := fun i ↦ ∏ a ∈ V i, (Polynomial.X - Polynomial.C a)
    have hP_monic : ∀ i, (P i).Monic :=
      fun i ↦ Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
    have hP_deg : ∀ i, (P i).natDegree = (V i).card := fun i ↦ by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]; simp
    have hP_pos : ∀ i, 1 ≤ (P i).natDegree :=
      fun i ↦ (hP_deg i).symm ▸ Finset.card_pos.mpr (hemp i)
    have hP_mem : ∀ i,
        Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K) (P i) ∈ fallSubspace F m :=
      fun i ↦ by simpa [P] using fallSubspace_mono_deg hm (hnodal i)
    obtain ⟨r, hfr, -, hrdeg⟩ :=
      exists_modFall_degreeOf_lt_of_monic_mem_fallSubspace P hP_monic hP_pos hP_mem f
    rw [max_eq_left hfdeg] at hfr
    have hrI : r ∈ Ideal.span F := hfr.mem_idealSpan_iff.mp hfI
    have hr0 : r = 0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset r V
      (fun i ↦ by simpa [hP_deg i] using hrdeg i) (fun x hx ↦ hvan r hrI x hx)
    subst hr0; exact modFall_zero_right.mp hfr

/-- Box-vanishing bound on `lastFallDegree`. -/
theorem lastFallDegree_le_of_prod_zeroLocus_of_nodal_mem [Field K] [Finite σ]
    {F : Set (MvPolynomial σ K)} {V : σ → Finset K} {B : ℕ}
    (hvan : ∀ p ∈ Ideal.span F, ∀ x : σ → K, (∀ i, x i ∈ V i) → MvPolynomial.eval x p = 0)
    (hnodal : ∀ i : σ,
      (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈ fallSubspace F B) :
    lastFallDegree F ≤ B :=
  lastFallDegree_le_iff_forall_ge_eq_idealDeg.mpr fun _ hm ↦
    fallSubspace_eq_idealDeg_of_prod_zeroLocus_of_nodal_mem hvan hnodal hm

/-- Product-decomposition upper bound $d_{\mathcal{F}} \le d$ under $(\lambda^{-1})^*(\mathcal{F})$:
if $Z(\mathcal{F}) = W$, $\lambda(W) = \prod_i V_i$, and each coordinate nodal polynomial
$\prod_{\alpha \in V_i} (X_i - \alpha)$ lies in the $K$-span of the degree-`≤ d` elements of
`pullbackPolySet g⁻¹ F`, then `lastFallDegree F ≤ d`. -/
theorem lastFallDegree_le_of_inv_pullback_span [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K {h ∈ pullbackPolySet g⁻¹ F | h.totalDegree ≤ d}) :
    lastFallDegree F ≤ d := by
  rw [← lastFallDegree_pullbackPolySet g⁻¹ F]
  refine lastFallDegree_le_of_prod_zeroLocus_of_nodal_mem ?_
    (fun i ↦ span_degLe_le_fallSubspace (pullbackPolySet g⁻¹ F) d (hspan i))
  have hZ' : MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g⁻¹ F)) =
      {x : σ → K | ∀ i, x i ∈ V i} := by
    rw [zeroLocus_idealSpan_pullbackPolySet, inv_inv, hZ, hW]
  intro p hp x hx
  have hxZ : x ∈ MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g⁻¹ F)) := hZ' ▸ hx
  simpa using hxZ p hp

/-- Product-decomposition upper bound $d_{\mathcal{F}} \le d$ under literal
$\lambda^*(\mathcal{F})$: if $Z(\mathcal{F}) = W$, $\lambda(W) = \prod_i V_i$, and each coordinate
nodal polynomial $\prod_{\alpha \in V_i} (X_i - \alpha)$ lies in the $K$-span of the degree-`≤ d`
elements of `pullbackPolySet g F`, then `lastFallDegree F ≤ d`. -/
theorem lastFallDegree_le_of_pullback_span [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K {h ∈ pullbackPolySet g F | h.totalDegree ≤ d}) :
    lastFallDegree F ≤ d := by
  classical
  rw [← lastFallDegree_pullbackPolySet g F]
  have hnodal : ∀ i : σ,
      (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
        fallSubspace (pullbackPolySet g F) d :=
    fun i ↦ span_degLe_le_fallSubspace (pullbackPolySet g F) d (hspan i)
  refine lastFallDegree_le_of_prod_zeroLocus_of_nodal_mem ?_ hnodal
  let box : Finset (σ → K) := Fintype.piFinset V
  have hbox_coe : (box : Set (σ → K)) = {x : σ → K | ∀ i, x i ∈ V i} := by ext x; simp [box]
  have hW_eq : W = (fun x ↦ g⁻¹.1 *ᵥ x) '' (box : Set (σ → K)) := by
    rw [hbox_coe, ← hW, Set.image_image]; ext x; simp [Matrix.mulVec_mulVec]
  let φ : (σ → K) ↪ (σ → K) :=
    ⟨fun x ↦ g⁻¹.1 *ᵥ (g⁻¹.1 *ᵥ x), fun x y hxy ↦ by
      simpa [Matrix.mulVec_mulVec] using congrArg (fun v ↦ g.1 *ᵥ (g.1 *ᵥ v)) hxy⟩
  have hZ_img : MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g F)) =
      ((box.map φ : Finset (σ → K)) : Set (σ → K)) := by
    rw [zeroLocus_idealSpan_pullbackPolySet, hZ, hW_eq, Set.image_image, Finset.coe_map]; rfl
  have hsub : box.map φ ⊆ box := by
    intro y hy
    have hyZ : y ∈ MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g F)) := hZ_img ▸ hy
    rw [Fintype.mem_piFinset]; intro i
    have hev : MvPolynomial.eval y (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) = 0 := by
      simpa using hyZ _ (mem_idealSpan_of_mem_fallSubspace (hnodal i))
    rw [map_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨a, haV, hya⟩ := hev
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hya
    exact hya ▸ haV
  have hZ_box : MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g F)) =
      {x : σ → K | ∀ i, x i ∈ V i} := by
    rw [hZ_img, Finset.eq_of_subset_of_card_le hsub (by simp), hbox_coe]
  intro p hp x hx
  have hxZ : x ∈ MvPolynomial.zeroLocus K (Ideal.span (pullbackPolySet g F)) := hZ_box ▸ hx
  simpa using hxZ p hp

/-- Product-decomposition upper bound $d_{\mathcal{F}} \le d$ when all generators of `F` have total
degree at most `d` (under $(\lambda^{-1})^*(\mathcal{F})$). -/
theorem lastFallDegree_le_of_deg_le_inv_pullback [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hdeg : ∀ f ∈ F, f.totalDegree ≤ d)
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g⁻¹ F)) :
    lastFallDegree F ≤ d := by
  refine lastFallDegree_le_of_inv_pullback_span hW hZ fun i ↦ ?_
  have hset : {h ∈ pullbackPolySet g⁻¹ F | h.totalDegree ≤ d} = pullbackPolySet g⁻¹ F := by
    ext h; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, mem_pullbackPolySet_iff]
    rintro ⟨f, hf, rfl⟩; simpa using hdeg f hf
  rw [hset]; exact hspan i

/-- Product-decomposition upper bound $d_{\mathcal{F}} \le d$ when all generators of `F` have total
degree at most `d` (under literal $\lambda^*(\mathcal{F})$). -/
theorem lastFallDegree_le_of_deg_le [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hdeg : ∀ f ∈ F, f.totalDegree ≤ d)
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g F)) :
    lastFallDegree F ≤ d := by
  refine lastFallDegree_le_of_pullback_span hW hZ fun i ↦ ?_
  have hset : {h ∈ pullbackPolySet g F | h.totalDegree ≤ d} = pullbackPolySet g F := by
    ext h; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, mem_pullbackPolySet_iff]
    rintro ⟨f, hf, rfl⟩; simpa using hdeg f hf
  rw [hset]; exact hspan i

end ProductDecompositionBound

/-! ### 6. Span-Initialized Variant (`spanFallSubspace` and `spanLastFallDegree`) -/

section SpanInitialized

variable {σ R K : Type*}

/-- Span-initialized fall subspace $V^{\mathrm{span}}_{\mathcal{F}, i}$ seeded with
$\mathrm{Span}_R(\mathcal{F}) \cap R_{\le i}$. -/
def spanFallSubspace [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    Submodule R (MvPolynomial σ R) :=
  fallSubspace (Submodule.span R F : Set (MvPolynomial σ R)) i

/-- Definitional unfolding of `spanFallSubspace`. -/
theorem spanFallSubspace_def [CommSemiring R] (F : Set (MvPolynomial σ R)) (i : ℕ) :
    spanFallSubspace F i = fallSubspace (Submodule.span R F : Set (MvPolynomial σ R)) i := by rfl

/-- Span-initialized last fall degree $d^{\mathrm{span}}_{\mathcal{F}}$. -/
def spanLastFallDegree [CommSemiring R] (F : Set (MvPolynomial σ R)) : ℕ :=
  lastFallDegree (Submodule.span R F : Set (MvPolynomial σ R))

/-- Definitional unfolding of `spanLastFallDegree`. -/
theorem spanLastFallDegree_def [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    spanLastFallDegree F = lastFallDegree (Submodule.span R F : Set (MvPolynomial σ R)) := by rfl

theorem spanLastFallDegree_eq_of_span_eq [CommSemiring R]
    {F₁ F₂ : Set (MvPolynomial σ R)} (hspan : Submodule.span R F₁ = Submodule.span R F₂) :
    spanLastFallDegree F₁ = spanLastFallDegree F₂ := by
  rw [spanLastFallDegree_def, spanLastFallDegree_def, hspan]

private lemma span_pullbackPolySet_eq [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) :
    (Submodule.span R (pullbackPolySet g F) : Set (MvPolynomial σ R)) =
      pullbackPolySet g (Submodule.span R F : Set (MvPolynomial σ R)) := by
  have h := congrArg SetLike.coe (Submodule.map_span (pullbackGL g).toLinearMap F)
  simpa [pullbackPolySet_def] using h.symm

@[simp]
theorem spanLastFallDegree_pullbackPolySet [Fintype σ] [DecidableEq σ] [CommRing R]
    (g : Matrix.GeneralLinearGroup σ R) (F : Set (MvPolynomial σ R)) :
    spanLastFallDegree (pullbackPolySet g F) = spanLastFallDegree F := by
  rw [spanLastFallDegree_def, span_pullbackPolySet_eq, lastFallDegree_pullbackPolySet,
    ← spanLastFallDegree_def]

theorem fallSubspace_eq_spanFallSubspace_of_deg_le [CommSemiring R]
    {F : Set (MvPolynomial σ R)} {d i : ℕ} (hdeg : ∀ f ∈ F, f.totalDegree ≤ d) (hi : d ≤ i) :
    fallSubspace F i = spanFallSubspace F i := by
  rw [spanFallSubspace_def]
  refine le_antisymm (fallSubspace_mono_set Submodule.subset_span i)
    (fallSubspace_le_of_subset_fallSubspace fun f hf _ ↦
      Submodule.span_le.mpr (fun g hg ↦ subset_fallSubspace hg ((hdeg g hg).trans hi)) hf)

private lemma idealSpan_submoduleSpan [Field K] (F : Set (MvPolynomial σ K)) :
    Ideal.span (Submodule.span K F : Set (MvPolynomial σ K)) = Ideal.span F :=
  le_antisymm (Ideal.span_le.mpr fun _ hp ↦
    (Submodule.span_le.mpr Ideal.subset_span :
      Submodule.span K F ≤ (Ideal.span F).restrictScalars K) hp)
    (Ideal.span_mono Submodule.subset_span)

/-- Unconditional product-decomposition bound $d^{\mathrm{span}}_{\mathcal{F}} \le d$ under
$(\lambda^{-1})^*(\mathcal{F})$. -/
theorem spanLastFallDegree_le_of_inv_pullback_span [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hcard : ∀ i, (V i).card ≤ d)
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g⁻¹ F)) :
    spanLastFallDegree F ≤ d := by
  rw [spanLastFallDegree_def]
  refine lastFallDegree_le_of_inv_pullback_span hW (by rwa [idealSpan_submoduleSpan]) fun i ↦
    Submodule.subset_span ⟨by rw [← span_pullbackPolySet_eq]; exact hspan i,
      (totalDegree_prod_X_sub_C_le i (V i)).trans (hcard i)⟩

/-- Unconditional product-decomposition bound $d^{\mathrm{span}}_{\mathcal{F}} \le d$ under literal
$\lambda^*(\mathcal{F})$. -/
theorem spanLastFallDegree_le_of_pullback_span [Field K] [Fintype σ] [DecidableEq σ]
    {W : Set (σ → K)} {g : Matrix.GeneralLinearGroup σ K} {V : σ → Finset K} {d : ℕ}
    {F : Set (MvPolynomial σ K)}
    (hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : σ → K | ∀ i, x i ∈ V i})
    (hcard : ∀ i, (V i).card ≤ d)
    (hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W)
    (hspan : ∀ i : σ, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g F)) :
    spanLastFallDegree F ≤ d := by
  rw [spanLastFallDegree_def]
  refine lastFallDegree_le_of_pullback_span hW (by rwa [idealSpan_submoduleSpan]) fun i ↦
    Submodule.subset_span ⟨by rw [← span_pullbackPolySet_eq]; exact hspan i,
      (totalDegree_prod_X_sub_C_le i (V i)).trans (hcard i)⟩

end SpanInitialized

/-! ### 7. Counterexample for Unbounded Generators and Sharpness Witness -/

section CounterexampleAndSharpness

variable {K : Type*} [Field K]

private lemma totalDegree_X_add_X_sq {σ : Type*} (i : σ) :
    (MvPolynomial.X i + MvPolynomial.X i ^ 2 : MvPolynomial σ K).totalDegree = 2 := by
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, MvPolynomial.totalDegree_X_pow]
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]; omega

/-- Counterexample showing that without a degree-`≤ d` bound on the generators spanning the nodal
polynomials, `lastFallDegree F ≤ d` fails under `{f ∈ F | deg f ≤ i} ⊆ V_{F, i}`: over any field
`K`, `F = {X 0 + X 0 ^ 2, X 0 ^ 2}` satisfies all printed hypotheses at `d = 1` with `W = {0}`,
`V 0 = {0}`, and `g = 1`, yet `lastFallDegree F = 2 > 1`. -/
theorem lastFallDegree_counterexample_unbounded :
    let W : Set (Fin 1 → K) := {0}
    let V : Fin 1 → Finset K := fun _ ↦ {0}
    let g : Matrix.GeneralLinearGroup (Fin 1) K := 1
    let F : Set (MvPolynomial (Fin 1) K) :=
      {MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 ^ 2}
    ((fun x ↦ g.1 *ᵥ x) '' W = {x : Fin 1 → K | ∀ i, x i ∈ V i}) ∧
    (∀ i, (V i).card ≤ 1) ∧
    MvPolynomial.zeroLocus K (Ideal.span F) = W ∧
    (∀ i : Fin 1, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g F)) ∧
    lastFallDegree F = 2 := by
  intro W V g F
  have hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : Fin 1 → K | ∀ i, x i ∈ V i} := by
    ext x
    simp only [g, W, V, Units.val_one, Matrix.one_mulVec, Set.image_id', Set.mem_singleton_iff,
      Finset.mem_singleton, Set.mem_ofPred_eq]
    exact ⟨fun hx i ↦ by simp [hx], fun hx ↦ funext fun i ↦ by fin_cases i; exact hx 0⟩
  have hZ : MvPolynomial.zeroLocus K (Ideal.span F) = W := by
    ext x
    simp only [MvPolynomial.zeroLocus_span, F, W, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, map_add, map_pow, MvPolynomial.aeval_X, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hx2⟩ ↦ funext fun i ↦ ?_, fun hx ↦ by simp [hx]⟩
    fin_cases i; exact sq_eq_zero_iff.mp hx2
  have hspan : ∀ i : Fin 1, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g F) := by
    intro i; fin_cases i
    simp only [V, g, pullbackPolySet_one, Finset.prod_singleton, map_zero, sub_zero]
    simpa using Submodule.sub_mem _ (Submodule.subset_span (s := F) (Or.inl rfl))
      (Submodule.subset_span (s := F) (Or.inr rfl))
  have hV1 : fallSubspace F 1 = ⊥ := le_bot_iff.mp <| fallSubspace_le_of_closed
    (by rintro f (rfl | rfl) hdf
        · rw [totalDegree_X_add_X_sq] at hdf; omega
        · rw [MvPolynomial.totalDegree_X_pow] at hdf; omega)
    (fun p hp q _ ↦ by rw [(Submodule.mem_bot (R := K)).mp hp, mul_zero]; exact zero_mem _)
  have hfall2 : IsFallDegree F 2 := isFallDegree_iff_exists.mpr
    ⟨by omega, MvPolynomial.X 0, by
      simpa using Submodule.sub_mem _
        (subset_fallSubspace (F := F) (Or.inl rfl) (totalDegree_X_add_X_sq (K := K) 0).le)
        (subset_fallSubspace (F := F) (Or.inr rfl)
          (MvPolynomial.totalDegree_X_pow (0 : Fin 1) 2).le),
      totalDegree_X_le_one 0, by rw [hV1, Submodule.mem_bot]; exact MvPolynomial.X_ne_zero 0⟩
  have hle2 : lastFallDegree F ≤ 2 :=
    lastFallDegree_le_of_deg_le (W := W) (g := g) (V := V) (d := 2) hW
      (by rintro f (rfl | rfl)
          · exact (totalDegree_X_add_X_sq (K := K) (0 : Fin 1)).le
          · exact (MvPolynomial.totalDegree_X_pow (0 : Fin 1) 2).le) hZ hspan
  exact ⟨hW, fun _ ↦ by simp [V], hZ, hspan, le_antisymm hle2 (le_lastFallDegree hfall2)⟩

/-- Non-degenerate two-variable sharpness witness for `lastFallDegree_le_of_deg_le`: for `n = 2`,
`d = 2`, `V 0 = {0}`, `V 1 = {0, 1}`, and `G = {X 0 + X 1 * (X 1 - 1), X 1 * (X 1 - 1)}`, all
generators have total degree `2 ≤ d`, `Z(G) = V 0 × V 1`, and `lastFallDegree G = 2 = d`. -/
theorem lastFallDegree_sharp_example :
    let V : Fin 2 → Finset K := ![{0}, Finset.cons 0 {1} (Finset.notMem_singleton.mpr zero_ne_one)]
    let W : Set (Fin 2 → K) := {x | ∀ i, x i ∈ V i}
    let g : Matrix.GeneralLinearGroup (Fin 2) K := 1
    let q₁ : MvPolynomial (Fin 2) K :=
      (MvPolynomial.X 1 - MvPolynomial.C 0) * (MvPolynomial.X 1 - MvPolynomial.C 1)
    let G : Set (MvPolynomial (Fin 2) K) := {MvPolynomial.X 0 + q₁, q₁}
    ((fun x ↦ g.1 *ᵥ x) '' W = {x : Fin 2 → K | ∀ i, x i ∈ V i}) ∧
    (∀ i, (V i).card ≤ 2) ∧
    (∀ f ∈ G, f.totalDegree ≤ 2) ∧
    MvPolynomial.zeroLocus K (Ideal.span G) = W ∧
    (∀ i : Fin 2, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g G)) ∧
    lastFallDegree G = 2 := by
  intro V W g q₁ G
  have hq₁_eq : q₁ = MvPolynomial.X 1 ^ 2 + (-MvPolynomial.X 1) := by
    simp only [q₁, map_zero, sub_zero, map_one]; ring
  have hq₁_deg : q₁.totalDegree = 2 := by
    rw [hq₁_eq, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
      MvPolynomial.totalDegree_X_pow]
    rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]
    omega
  have hX0q₁_deg : (MvPolynomial.X 0 + q₁).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, hq₁_deg]
    rw [MvPolynomial.totalDegree_X, hq₁_deg]; omega
  have hW : (fun x ↦ g.1 *ᵥ x) '' W = {x : Fin 2 → K | ∀ i, x i ∈ V i} := by simp [g, W]
  have hcard : ∀ i, (V i).card ≤ 2 := fun i ↦ by fin_cases i <;> simp [V]
  have hdeg : ∀ f ∈ G, f.totalDegree ≤ 2 := by
    rintro f (rfl | rfl)
    · exact hX0q₁_deg.le
    · exact hq₁_deg.le
  have hZ : MvPolynomial.zeroLocus K (Ideal.span G) = W := by
    ext x
    simp only [MvPolynomial.zeroLocus_span, G, q₁, W, V, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_add, map_mul, map_sub,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      sub_zero, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_singleton, Finset.mem_cons]
    exact ⟨fun ⟨hx01, hx1⟩ ↦ ⟨by linear_combination hx01 - hx1,
        (mul_eq_zero.mp hx1).imp id sub_eq_zero.mp⟩,
      by rintro ⟨hx0, hx1 | hx1⟩ <;> simp [hx0, hx1]⟩
  have hspan : ∀ i : Fin 2, (∏ a ∈ V i, (MvPolynomial.X i - MvPolynomial.C a)) ∈
      Submodule.span K (pullbackPolySet g G) := by
    intro i; simp only [g, pullbackPolySet_one]
    have h1 : MvPolynomial.X 0 + q₁ ∈ Submodule.span K G := Submodule.subset_span (Or.inl rfl)
    have h2 : q₁ ∈ Submodule.span K G := Submodule.subset_span (Or.inr rfl)
    fin_cases i
    · simpa [V] using Submodule.sub_mem _ h1 h2
    · simpa [V, q₁] using h2
  have hV1 : fallSubspace G 1 = ⊥ := le_bot_iff.mp <| fallSubspace_le_of_closed
    (by rintro f (rfl | rfl) hdf
        · rw [hX0q₁_deg] at hdf; omega
        · rw [hq₁_deg] at hdf; omega)
    (fun p hp q _ ↦ by rw [(Submodule.mem_bot (R := K)).mp hp, mul_zero]; exact zero_mem _)
  have hfall2 : IsFallDegree G 2 := isFallDegree_iff_exists.mpr
    ⟨by omega, MvPolynomial.X 0, by
      simpa using Submodule.sub_mem _ (subset_fallSubspace (F := G) (Or.inl rfl) hX0q₁_deg.le)
        (subset_fallSubspace (F := G) (Or.inr rfl) hq₁_deg.le),
      totalDegree_X_le_one 0, by rw [hV1, Submodule.mem_bot]; exact MvPolynomial.X_ne_zero 0⟩
  exact ⟨hW, hcard, hdeg, hZ, hspan,
    le_antisymm (lastFallDegree_le_of_deg_le hW hdeg hZ hspan) (le_lastFallDegree hfall2)⟩

end CounterexampleAndSharpness

end

end Papers.arxiv_2201_00653
