module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local Statistical Systems: Microstate Sheaf and Chain/Cochain Complexes

This module formalizes the microstate sheaf, chain complex of local observables, and cochain
complex of local densities on finite hypergraphs:

1. **Microstate sheaf and observable extensions**: `RegionState`, `restrictState`,
   `restrictState_def`, `restrictState_apply`, `restrictState_self`, `restrictState_comp`,
   `restrictState_surjective`, `extendObservable`, `restrictGlobal`, and `restrictGlobalEquiv`.
2. **Chain complex of local observables**: intersection-closed hypergraphs `IsIntersectionClosed`,
   `0`-chains `C0`, directed region inclusions `RegionEdge`, `1`-chains `C1`, the divergence
   boundary operator `boundary`, homology classes `homologyClass`, global energy `globalEnergy`,
   and energy conservation on boundaries (`globalEnergy_boundary_eq_zero`).
3. **Cochain complex of local densities and duality**: `C0Dual`, `C1Dual`, nondegenerate pairings
   `pairing0` and `pairing1` (`eq_zero_of_forall_pairing0_eq_zero`,
   `eq_zero_of_forall_pairing0_left_eq_zero`), marginal projections `marginalProj`
   (`sum_marginalProj_mul_eq`), the coboundary differential `coboundary`, Stokes adjointness
   `pairing1_coboundary_eq_pairing0_boundary`, consistent densities `consistentDensities`
   (`consistentDensities_marginal_eq`), `exists_linearMap_comp_eq_of_ker_le`, and
   `mem_range_boundary_iff_forall_pairing0_eq_zero`.

## Main declarations

* `Papers.arxiv_2207_00841.RegionState`, `Papers.arxiv_2207_00841.restrictState`,
  `Papers.arxiv_2207_00841.restrictState_def`, `Papers.arxiv_2207_00841.restrictState_apply`,
  `Papers.arxiv_2207_00841.restrictState_self`, `Papers.arxiv_2207_00841.restrictState_comp`,
  `Papers.arxiv_2207_00841.restrictState_surjective`,
  `Papers.arxiv_2207_00841.extendObservable`, `Papers.arxiv_2207_00841.restrictGlobal`,
  `Papers.arxiv_2207_00841.restrictGlobalEquiv`.
* `Papers.arxiv_2207_00841.IsIntersectionClosed`,
  `Papers.arxiv_2207_00841.isIntersectionClosed_def`,
  `Papers.arxiv_2207_00841.isIntersectionClosed_iff`,
  `Papers.arxiv_2207_00841.IsIntersectionClosed.inf'_mem`,
  `Papers.arxiv_2207_00841.C0`, `Papers.arxiv_2207_00841.RegionEdge`,
  `Papers.arxiv_2207_00841.C1`, `Papers.arxiv_2207_00841.boundary`,
  `Papers.arxiv_2207_00841.homologyClass`, `Papers.arxiv_2207_00841.globalEnergy`,
  `Papers.arxiv_2207_00841.globalEnergy_boundary_eq_zero`.
* `Papers.arxiv_2207_00841.C0Dual`, `Papers.arxiv_2207_00841.C1Dual`,
  `Papers.arxiv_2207_00841.pairing0`, `Papers.arxiv_2207_00841.pairing1`,
  `Papers.arxiv_2207_00841.eq_zero_of_forall_pairing0_eq_zero`,
  `Papers.arxiv_2207_00841.eq_zero_of_forall_pairing0_left_eq_zero`,
  `Papers.arxiv_2207_00841.marginalProj`, `Papers.arxiv_2207_00841.sum_marginalProj_mul_eq`,
  `Papers.arxiv_2207_00841.sum_marginalProj_eq`,
  `Papers.arxiv_2207_00841.coboundary`,
  `Papers.arxiv_2207_00841.pairing1_coboundary_eq_pairing0_boundary`,
  `Papers.arxiv_2207_00841.consistentDensities`,
  `Papers.arxiv_2207_00841.consistentDensities_marginal_eq`,
  `Papers.arxiv_2207_00841.exists_linearMap_comp_eq_of_ker_le`,
  `Papers.arxiv_2207_00841.mem_range_boundary_iff_forall_pairing0_eq_zero`.

## Source correspondence

* `section1.tex` (Eqs. 1–3), in `arXiv:2207.00841v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

private lemma sum_fintype_congr {α M : Type*} [AddCommMonoid M] (f : α → M)
    {inst1 inst2 : Fintype α} :
    @Finset.sum _ _ _ (@Finset.univ _ inst1) f =
      @Finset.sum _ _ _ (@Finset.univ _ inst2) f := by rw [Subsingleton.elim inst1 inst2]

private lemma dite_dec_congr {P : Prop} {α : Type*} (d1 d2 : Decidable P)
    (t : P → α) (e : ¬ P → α) : @dite α P d1 t e = @dite α P d2 t e := by
  rw [Subsingleton.elim d1 d2]

private lemma ite_dec_congr {P : Prop} {α : Type*} (d1 d2 : Decidable P) (t e : α) :
    @ite α P d1 t e = @ite α P d2 t e := by rw [Subsingleton.elim d1 d2]

section Sheaf

variable {Ω : Type*} {E : Ω → Type*}

/-- Microstate space `E_a = \prod_{i \in a} E_i` over a finite region `a : Finset Ω`. -/
abbrev RegionState (E : Ω → Type*) (a : Finset Ω) : Type _ := (i : a) → E i

/-- Natural restriction map `\pi^{a \to b} : E_a \to E_b` for `b \subseteq a`. -/
def restrictState {a b : Finset Ω} (hba : b ⊆ a) (x : RegionState E a) : RegionState E b :=
  fun i ↦ x ⟨i.1, hba i.2⟩

theorem restrictState_def {a b : Finset Ω} (hba : b ⊆ a) (x : RegionState E a) :
    restrictState hba x = fun (i : b) ↦ x ⟨i.1, hba i.2⟩ := rfl

@[simp, grind =]
theorem restrictState_apply {a b : Finset Ω} (hba : b ⊆ a) (x : RegionState E a) (i : b) :
    restrictState hba x i = x ⟨i.1, hba i.2⟩ := rfl

@[simp]
theorem restrictState_self {a : Finset Ω} (h : a ⊆ a) (x : RegionState E a) :
    restrictState h x = x := rfl

@[simp]
theorem restrictState_comp {a b c : Finset Ω} (hcb : c ⊆ b) (hba : b ⊆ a) (x : RegionState E a) :
    restrictState hcb (restrictState hba x) = restrictState (hcb.trans hba) x := rfl

/-- Restriction of microstates from `a` to any subregion `b \subseteq a` is surjective when all
fiber state spaces `E i` are nonempty. -/
theorem restrictState_surjective [∀ i, Nonempty (E i)] {a b : Finset Ω} (hba : b ⊆ a) :
    Function.Surjective (restrictState (E := E) hba) := by
  classical
  intro y
  refine ⟨fun i ↦ if hi : i.1 ∈ b then y ⟨i.1, hi⟩ else Classical.arbitrary (E i.1), ?_⟩
  ext i; rw [restrictState_apply]; exact dite_eq_left i.2

/-- Pullback extension of a local observable `f : E_b \to \mathbb{R}` along `b \subseteq a`. -/
def extendObservable {a b : Finset Ω} (hba : b ⊆ a) (f : RegionState E b → ℝ) :
    RegionState E a → ℝ := fun x ↦ f (restrictState hba x)

@[simp, grind =]
theorem extendObservable_apply {a b : Finset Ω} (hba : b ⊆ a) (f : RegionState E b → ℝ)
    (x : RegionState E a) : extendObservable hba f x = f (restrictState hba x) := rfl

/-- Restriction of a global microstate `x : \prod_{i \in \Omega} E_i` to a finite region `a`. -/
def restrictGlobal (x : (i : Ω) → E i) (a : Finset Ω) : RegionState E a := fun i ↦ x i.1

@[simp, grind =]
theorem restrictGlobal_apply (x : (i : Ω) → E i) (a : Finset Ω) (i : a) :
    restrictGlobal x a i = x i.1 := rfl

@[simp]
theorem restrictState_restrictGlobal {a b : Finset Ω} (hba : b ⊆ a) (x : (i : Ω) → E i) :
    restrictState hba (restrictGlobal x a) = restrictGlobal x b := rfl

/-- Equivalence between global microstates on `Ω` and microstates on `Finset.univ`. -/
def restrictGlobalEquiv [Fintype Ω] (E : Ω → Type*) :
    ((i : Ω) → E i) ≃ RegionState E Finset.univ where
  toFun x i := x i.1
  invFun y i := y ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem restrictState_univ_restrictGlobalEquiv [Fintype Ω] (a : Finset Ω)
    (x : (i : Ω) → E i) :
    restrictState (Finset.subset_univ a) (restrictGlobalEquiv E x) = restrictGlobal x a := rfl

end Sheaf

section ChainComplex

variable {Ω : Type*}

/-- A hypergraph `K \subseteq \mathcal{P}(\Omega)` is intersection-closed if `a \cap b \in K`
whenever `a, b \in K`. -/
def IsIntersectionClosed [DecidableEq Ω] (K : Finset (Finset Ω)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ∩ b ∈ K

theorem isIntersectionClosed_def [DecidableEq Ω] (K : Finset (Finset Ω)) :
    IsIntersectionClosed K ↔ ∀ a ∈ K, ∀ b ∈ K, a ∩ b ∈ K := Iff.rfl

@[simp, grind =]
theorem isIntersectionClosed_iff [DecidableEq Ω] (K : Finset (Finset Ω)) :
    IsIntersectionClosed K ↔ ∀ a ∈ K, ∀ b ∈ K, a ∩ b ∈ K := Iff.rfl

/-- An intersection-closed nonempty hypergraph contains the intersection of all its regions. -/
theorem IsIntersectionClosed.inf'_mem [DecidableEq Ω] {K : Finset (Finset Ω)}
    (hK : IsIntersectionClosed K) (hKne : K.Nonempty) : K.inf' hKne id ∈ K := by
  have hsub : ∀ t : Finset (Finset Ω), (ht : t.Nonempty) → t ⊆ K → t.inf' ht id ∈ K := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
    | insert a s _ ih =>
      intro _ hsub
      by_cases hs : s.Nonempty
      · rw [Finset.inf'_insert hs]
        exact hK a (hsub (Finset.mem_insert_self a s)) (s.inf' hs id)
          (ih hs (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)))
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
        simpa using hsub (Finset.mem_insert_self a ∅)
  exact hsub K hKne (fun _ hx ↦ hx)

/-- `0`-chains of local observables `C_0(K, \mathbb{R}^E)`. -/
abbrev C0 (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  (a : K) → RegionState E a.1 → ℝ

/-- Strict inclusions `e = (a, b)` with `b \subsetneq a` in `K`. -/
abbrev RegionEdge (K : Finset (Finset Ω)) : Type _ := { e : K × K // e.2.1 ⊂ e.1.1 }

/-- `1`-chains of local heat fluxes `C_1(K, \mathbb{R}^E)`. -/
abbrev C1 (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  (e : RegionEdge K) → RegionState E e.1.2.1 → ℝ

private lemma sum_regionEdge_eq (K : Finset (Finset Ω)) [DecidableEq Ω] (F : RegionEdge K → ℝ) :
    (∑ e : RegionEdge K, F e) =
      ∑ a : K, ∑ b : K, if h : b.1 ⊂ a.1 then F ⟨(a, b), h⟩ else 0 := by
  have h1 : (∑ e : RegionEdge K, F e) =
      ∑ p ∈ (Finset.univ : Finset (K × K)).filter (fun p ↦ p.2.1 ⊂ p.1.1),
        if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0 :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun e _ ↦ by
        split_ifs with h
        · rfl
        · exact absurd e.2 h)
  have h2 : (∑ p ∈ (Finset.univ : Finset (K × K)).filter (fun p ↦ p.2.1 ⊂ p.1.1),
        if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0) =
      ∑ p : K × K, if h : p.2.1 ⊂ p.1.1 then F ⟨p, h⟩ else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp_all
  rw [h1, h2, Fintype.sum_prod_type]

/-- Divergence boundary operator `\delta : C_1(K, \mathbb{R}^E) \to C_0(K, \mathbb{R}^E)`. -/
noncomputable def boundary (K : Finset (Finset Ω)) (E : Ω → Type*) :
    C1 K E →ₗ[ℝ] C0 K E where
  toFun φ b x :=
    let : DecidableEq Ω := Classical.decEq Ω
    (∑ a : K, if h : b.1 ⊂ a.1 then φ ⟨(a, b), h⟩ x else 0) -
      (∑ c : K, if h : c.1 ⊂ b.1 then φ ⟨(b, c), h⟩ (restrictState h.le x) else 0)
  map_add' φ₁ φ₂ := by
    classical
    ext b x
    simp only [Pi.add_apply]
    trans ((∑ a : K, if h : b.1 ⊂ a.1 then φ₁ ⟨(a, b), h⟩ x else 0) +
        ∑ a : K, if h : b.1 ⊂ a.1 then φ₂ ⟨(a, b), h⟩ x else 0) -
      ((∑ c : K, if h : c.1 ⊂ b.1 then φ₁ ⟨(b, c), h⟩ (restrictState h.le x) else 0) +
        ∑ c : K, if h : c.1 ⊂ b.1 then φ₂ ⟨(b, c), h⟩ (restrictState h.le x) else 0)
    · refine congr_arg₂ (fun u v : ℝ ↦ u - v) ?_ ?_
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : b.1 ⊂ a.1 <;> simp [h]
      · rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by by_cases h : c.1 ⊂ b.1 <;> simp [h]
    · ring
  map_smul' r φ := by
    classical
    ext b x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    trans ((r * ∑ a : K, if h : b.1 ⊂ a.1 then φ ⟨(a, b), h⟩ x else 0 : ℝ) -
      (r * ∑ c : K, if h : c.1 ⊂ b.1 then φ ⟨(b, c), h⟩ (restrictState h.le x) else 0))
    · refine congr_arg₂ (fun u v : ℝ ↦ u - v) ?_ ?_
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by by_cases h : b.1 ⊂ a.1 <;> simp [h]
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by by_cases h : c.1 ⊂ b.1 <;> simp [h]
    · ring

@[simp, grind =]
theorem boundary_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : C1 K E) (b : K) (x : RegionState E b.1) :
    boundary K E φ b x =
      (∑ a : K, if h : b.1 ⊂ a.1 then φ ⟨(a, b), h⟩ x else 0) -
        (∑ c : K, if h : c.1 ⊂ b.1 then φ ⟨(b, c), h⟩ (restrictState h.le x) else 0) :=
  congr_arg₂ (fun u v : ℝ ↦ u - v)
    (Finset.sum_congr rfl fun _ _ ↦ dite_dec_congr _ _ _ _)
    (Finset.sum_congr rfl fun _ _ ↦ dite_dec_congr _ _ _ _)

/-- Homology class `[h] = h + \delta C_1(K, \mathbb{R}^E)` of a `0`-chain `h`. -/
def homologyClass (K : Finset (Finset Ω)) (E : Ω → Type*)
    (h : C0 K E) : Set (C0 K E) :=
  { v | ∃ φ : C1 K E, v = h + boundary K E φ }

@[simp, grind =]
theorem mem_homologyClass_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    (h v : C0 K E) : v ∈ homologyClass K E h ↔ ∃ φ : C1 K E, v = h + boundary K E φ := Iff.rfl

/-- Global energy function `H_\Omega(x) = \sum_{a \in K} h_a(x|_a)`. -/
def globalEnergy (K : Finset (Finset Ω)) (E : Ω → Type*) (h : C0 K E)
    (x : (i : Ω) → E i) : ℝ := ∑ a : K, h a (restrictGlobal x a.1)

theorem globalEnergy_def (K : Finset (Finset Ω)) (E : Ω → Type*) (h : C0 K E)
    (x : (i : Ω) → E i) : globalEnergy K E h x = ∑ a : K, h a (restrictGlobal x a.1) := rfl

@[simp, grind =]
theorem globalEnergy_apply (K : Finset (Finset Ω)) (E : Ω → Type*) (h : C0 K E)
    (x : (i : Ω) → E i) : globalEnergy K E h x = ∑ a : K, h a (restrictGlobal x a.1) := rfl

@[simp]
theorem globalEnergy_add (K : Finset (Finset Ω)) (E : Ω → Type*) (h₁ h₂ : C0 K E) :
    globalEnergy K E (h₁ + h₂) = globalEnergy K E h₁ + globalEnergy K E h₂ := by
  ext x; simp [globalEnergy_apply, Finset.sum_add_distrib]

@[simp]
theorem globalEnergy_sub (K : Finset (Finset Ω)) (E : Ω → Type*) (h₁ h₂ : C0 K E) :
    globalEnergy K E (h₁ - h₂) = globalEnergy K E h₁ - globalEnergy K E h₂ := by
  ext x; simp [globalEnergy_apply, Finset.sum_sub_distrib]

@[simp]
theorem globalEnergy_neg (K : Finset (Finset Ω)) (E : Ω → Type*) (h : C0 K E) :
    globalEnergy K E (-h) = -globalEnergy K E h := by ext x; simp [globalEnergy_apply]

@[simp]
theorem globalEnergy_smul (K : Finset (Finset Ω)) (E : Ω → Type*) (r : ℝ) (h : C0 K E) :
    globalEnergy K E (r • h) = r • globalEnergy K E h := by
  ext x; simp [globalEnergy_apply, Finset.mul_sum]

@[simp]
theorem globalEnergy_zero (K : Finset (Finset Ω)) (E : Ω → Type*) :
    globalEnergy K E (0 : C0 K E) = 0 := by ext x; simp [globalEnergy_apply]

/-- Divergence boundaries preserve global energy identically:
`\sum_{b \in K} (\delta\varphi)_b = 0`. -/
theorem globalEnergy_boundary_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    (φ : C1 K E) (x : (i : Ω) → E i) :
    globalEnergy K E (boundary K E φ) x = 0 := by
  classical
  simp only [globalEnergy_apply, boundary_apply, Finset.sum_sub_distrib]
  have hswap :
      (∑ b : K, ∑ a : K, if h : b.1 ⊂ a.1 then φ ⟨(a, b), h⟩ (restrictGlobal x b.1) else 0) =
      (∑ b : K, ∑ c : K, if h : c.1 ⊂ b.1 then
        φ ⟨(b, c), h⟩ (restrictState h.le (restrictGlobal x b.1)) else 0) := Finset.sum_comm
  rw [hswap, sub_self]

end ChainComplex

section CochainAndDuality

variable {Ω : Type*}

/-- `0`-cochains of local densities `C_0(K, \mathbb{R}^E)^*`. -/
abbrev C0Dual (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  (a : K) → RegionState E a.1 → ℝ

/-- `1`-cochains of local flux duals `C_1(K, \mathbb{R}^E)^*`. -/
abbrev C1Dual (K : Finset (Finset Ω)) (E : Ω → Type*) : Type _ :=
  (e : RegionEdge K) → RegionState E e.1.2.1 → ℝ

/-- Natural bilinear pairing
`\langle p, h \rangle = \sum_{a \in K} \sum_{x_a} p_a(x_a) h_a(x_a)`. -/
noncomputable def pairing0 (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    C0Dual K E →ₗ[ℝ] C0 K E →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun h ↦
        let : DecidableEq Ω := Classical.decEq Ω
        ∑ a : K, ∑ x : RegionState E a.1, p a x * h a x
      map_add' := fun h₁ h₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r h ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, Finset.mul_sum] }
  map_add' p₁ p₂ := by
    ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    ext h; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem pairing0_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (h : C0 K E) :
    pairing0 K E p h = ∑ a : K, ∑ x : RegionState E a.1, p a x * h a x :=
  (sum_fintype_congr _).trans (Finset.sum_congr rfl fun _ _ ↦ sum_fintype_congr _)

/-- Natural bilinear pairing on `1`-cochains and `1`-chains. -/
noncomputable def pairing1 (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    C1Dual K E →ₗ[ℝ] C1 K E →ₗ[ℝ] ℝ where
  toFun q :=
    { toFun := fun φ ↦
        let : DecidableEq Ω := Classical.decEq Ω
        ∑ e : RegionEdge K, ∑ x : RegionState E e.1.2.1, q e x * φ e x
      map_add' := fun φ₁ φ₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm, Finset.mul_sum] }
  map_add' q₁ q₂ := by
    ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' r q := by
    ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem pairing1_apply [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (q : C1Dual K E) (φ : C1 K E) :
    pairing1 K E q φ = ∑ e : RegionEdge K, ∑ x : RegionState E e.1.2.1, q e x * φ e x :=
  (sum_fintype_congr _).trans (Finset.sum_congr rfl fun _ _ ↦ sum_fintype_congr _)

/-- Right nondegeneracy of `pairing0`: if `\langle p, h \rangle = 0` for all `h`, then `p = 0`. -/
theorem eq_zero_of_forall_pairing0_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {p : C0Dual K E} (hp : ∀ h : C0 K E, pairing0 K E p h = 0) :
    p = 0 := by
  classical
  ext a x
  let h : C0 K E := fun b y ↦ if hab : b = a then if (hab ▸ y) = x then 1 else 0 else 0
  have h0 := hp h
  rw [pairing0_apply] at h0
  have hsum : (∑ b : K, ∑ y : RegionState E b.1, p b y * h b y) = p a x := by
    rw [Finset.sum_eq_single a]
    · simp only [h, ↓reduceDIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
    · intro b _ hba; simp [h, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsum] at h0; exact h0

/-- Left nondegeneracy of `pairing0`: if `\langle p, h \rangle = 0` for all `p`, then `h = 0`. -/
theorem eq_zero_of_forall_pairing0_left_eq_zero (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {h : C0 K E} (hh : ∀ p : C0Dual K E, pairing0 K E p h = 0) :
    h = 0 := by
  classical
  refine eq_zero_of_forall_pairing0_eq_zero K E fun p ↦ ?_
  rw [pairing0_apply, ← hh p, pairing0_apply]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Marginal projection `\pi_*^{a \to b} : \mathbb{R}^{E_a *} \to \mathbb{R}^{E_b *}` summing over
microstates `y \in E_a` restricting to `x_b \in E_b`. -/
noncomputable def marginalProj {E : Ω → Type*} [∀ i, Fintype (E i)] {a b : Finset Ω}
    (hba : b ⊆ a) : (RegionState E a → ℝ) →ₗ[ℝ] (RegionState E b → ℝ) where
  toFun p_a x_b :=
    let : DecidableEq Ω := Classical.decEq Ω
    let : ∀ i, DecidableEq (E i) := fun i ↦ Classical.decEq (E i)
    ∑ y : RegionState E a, if restrictState hba y = x_b then p_a y else 0
  map_add' p₁ p₂ := by
    ext x_b; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
  map_smul' r p_a := by
    ext x_b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp

@[simp, grind =]
theorem marginalProj_apply {E : Ω → Type*} [∀ i, Fintype (E i)] [DecidableEq Ω]
    [∀ i, DecidableEq (E i)] {a b : Finset Ω} (hba : b ⊆ a)
    (p_a : RegionState E a → ℝ) (x_b : RegionState E b) :
    marginalProj hba p_a x_b =
      ∑ y : RegionState E a, if restrictState hba y = x_b then p_a y else 0 :=
  (sum_fintype_congr _).trans (Finset.sum_congr rfl fun _ _ ↦ ite_dec_congr _ _ _ _)

@[simp]
theorem marginalProj_self {E : Ω → Type*} [∀ i, Fintype (E i)] {a : Finset Ω}
    (h : a ⊆ a) (p_a : RegionState E a → ℝ) : marginalProj h p_a = p_a := by
  classical
  ext x_a; rw [marginalProj_apply]
  trans ∑ y : RegionState E a, if y = x_a then p_a y else 0
  · exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y = x_a <;> simp [hy]
  · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x_a)]

@[simp]
theorem marginalProj_comp {E : Ω → Type*} [∀ i, Fintype (E i)] {a b c : Finset Ω}
    (hcb : c ⊆ b) (hba : b ⊆ a) (p_a : RegionState E a → ℝ) :
    marginalProj hcb (marginalProj hba p_a) = marginalProj (hcb.trans hba) p_a := by
  classical
  ext x_c; simp only [marginalProj_apply]
  have hpull : ∀ x : RegionState E b,
      (if restrictState hcb x = x_c then
        ∑ y : RegionState E a, if restrictState hba y = x then p_a y else 0 else 0) =
      ∑ y : RegionState E a,
        if restrictState hcb x = x_c ∧ restrictState hba y = x then p_a y else 0 :=
    fun x ↦ by split_ifs with hx <;> simp [hx]
  simp_rw [hpull]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : restrictState (hcb.trans hba) y = x_c
  · have hy' : restrictState hcb (restrictState hba y) = x_c := hy
    rw [ite_eq_left hy, Finset.sum_eq_single (restrictState hba y)]
    · simp [hy']
    · intro z _ hz; exact ite_eq_right fun h ↦ hz h.2.symm
    · intro hz; exact absurd (Finset.mem_univ _) hz
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun ⟨hz1, hz2⟩ ↦ hy ?_
    rw [← hz2] at hz1; exact hz1

/-- Adjointness of marginal projection and observable extension:
`\langle \pi_*^{a \to b} p_a, f_b \rangle = \langle p_a, \tilde{f}_b^a \rangle`. -/
theorem sum_marginalProj_mul_eq [DecidableEq Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    {a b : Finset Ω} (hba : b ⊆ a) (p_a : RegionState E a → ℝ) (f_b : RegionState E b → ℝ) :
    (∑ x_b : RegionState E b, marginalProj hba p_a x_b * f_b x_b) =
      ∑ y_a : RegionState E a, p_a y_a * extendObservable hba f_b y_a := by
  classical
  simp only [marginalProj_apply, extendObservable_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y_a _ ↦ ?_
  have h1 : (∑ x_b : RegionState E b,
      (if restrictState hba y_a = x_b then p_a y_a else 0) * f_b x_b) =
      ∑ x_b : RegionState E b, if restrictState hba y_a = x_b then p_a y_a * f_b x_b else 0 :=
    Finset.sum_congr rfl fun x_b _ ↦ by split_ifs <;> simp
  rw [h1, Finset.sum_ite_eq Finset.univ (restrictState hba y_a) (fun x_b ↦ p_a y_a * f_b x_b),
    ite_eq_left (Finset.mem_univ _)]

/-- Total mass is preserved under marginal projection. -/
theorem sum_marginalProj_eq [DecidableEq Ω] {E : Ω → Type*} [∀ i, Fintype (E i)]
    {a b : Finset Ω} (hba : b ⊆ a) (p_a : RegionState E a → ℝ) :
    (∑ x_b : RegionState E b, marginalProj hba p_a x_b) = ∑ y_a : RegionState E a, p_a y_a := by
  simpa using sum_marginalProj_mul_eq hba p_a (fun _ ↦ 1)

/-- Coboundary operator `d : C_0(K, \mathbb{R}^E)^* \to C_1(K, \mathbb{R}^E)^*`. -/
noncomputable def coboundary (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] :
    C0Dual K E →ₗ[ℝ] C1Dual K E where
  toFun p e x_b := p e.1.2 x_b - marginalProj e.2.le (p e.1.1) x_b
  map_add' p₁ p₂ := by ext e x_b; simp only [Pi.add_apply, map_add]; ring
  map_smul' r p := by
    ext e x_b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; ring

@[simp, grind =]
theorem coboundary_apply (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    (p : C0Dual K E) (e : RegionEdge K) (x_b : RegionState E e.1.2.1) :
    coboundary K E p e x_b = p e.1.2 x_b - marginalProj e.2.le (p e.1.1) x_b := rfl

/-- Stokes duality `\langle dp, \varphi \rangle = \langle p, \delta \varphi \rangle`. -/
theorem pairing1_coboundary_eq_pairing0_boundary (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) (φ : C1 K E) :
    pairing1 K E (coboundary K E p) φ = pairing0 K E p (boundary K E φ) := by
  classical
  simp only [pairing1_apply, coboundary_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      (∑ e : RegionEdge K, ∑ x_b : RegionState E e.1.2.1, p e.1.2 x_b * φ e x_b) =
      ∑ b : K, ∑ x_b : RegionState E b.1,
        p b x_b * (∑ a : K, if h : b.1 ⊂ a.1 then φ ⟨(a, b), h⟩ x_b else 0) := by
    rw [sum_regionEdge_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.mul_sum, mul_dite, mul_zero]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  have h2 :
      (∑ e : RegionEdge K, ∑ x_b : RegionState E e.1.2.1,
        marginalProj e.2.le (p e.1.1) x_b * φ e x_b) =
      ∑ b : K, ∑ x_b : RegionState E b.1,
        p b x_b * (∑ c : K, if h : c.1 ⊂ b.1 then
          φ ⟨(b, c), h⟩ (restrictState h.le x_b) else 0) := by
    have hmarg :
        (∑ e : RegionEdge K, ∑ x_b : RegionState E e.1.2.1,
          marginalProj e.2.le (p e.1.1) x_b * φ e x_b) =
        ∑ e : RegionEdge K, ∑ y_a : RegionState E e.1.1.1,
          p e.1.1 y_a * φ e (restrictState e.2.le y_a) :=
      Finset.sum_congr rfl fun e _ ↦ by
        simpa [extendObservable_apply] using sum_marginalProj_mul_eq e.2.le (p e.1.1) (φ e)
    rw [hmarg, sum_regionEdge_eq]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Finset.mul_sum, mul_dite, mul_zero]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  rw [h1, h2, ← Finset.sum_sub_distrib, pairing0_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x_b _ ↦ ?_
  rw [boundary_apply, mul_sub]

/-- Submodule of consistent local densities `\Ker(d) \subseteq C_0(K, \mathbb{R}^E)^*`. -/
noncomputable def consistentDensities (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] : Submodule ℝ (C0Dual K E) := LinearMap.ker (coboundary K E)

@[simp, grind =]
theorem mem_consistentDensities_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (p : C0Dual K E) :
    p ∈ consistentDensities K E ↔ coboundary K E p = 0 := LinearMap.mem_ker

/-- Consistent local densities satisfy marginal compatibility `\pi_*^{a \to b} p_a = p_b`
for every inclusion `b \subseteq a` in `K`. -/
theorem consistentDensities_marginal_eq (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {p : C0Dual K E} (hp : p ∈ consistentDensities K E)
    {a b : K} (hba : b.1 ⊆ a.1) : marginalProj hba (p a) = p b := by
  classical
  rcases eq_or_ne b a with hba_eq | hne
  · subst hba_eq; exact marginalProj_self hba (p b)
  · have hss : b.1 ⊂ a.1 := ssubset_iff_subset_ne.mpr ⟨hba, Subtype.coe_ne_coe.mpr hne⟩
    have hcob : coboundary K E p = 0 := (mem_consistentDensities_iff K E p).mp hp
    ext x_b
    have hev := congr_fun (congr_fun hcob ⟨(a, b), hss⟩) x_b
    rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at hev
    exact hev.symm

/-- Linear-algebraic duality factorization: for real vector spaces `X` and `Y`, if
`\Ker(L) \subseteq \Ker(\varphi)`, then `\varphi = \psi \circ L` for some linear functional
`\psi`. -/
theorem exists_linearMap_comp_eq_of_ker_le {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y) (φ : X →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker L ≤ LinearMap.ker φ) : ∃ ψ : Y →ₗ[ℝ] ℝ, φ = ψ.comp L := by
  have hmem : φ ∈ (LinearMap.ker L).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator φ).mpr fun x hx ↦ hker hx
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, rfl⟩ := hmem; exact ⟨ψ, rfl⟩

/-- Duality characterization of `\Img(\delta)`: `u \in \Img(\delta)` if and only if
`\langle p, u \rangle = 0` for all consistent densities `p \in \Ker(d)`. -/
theorem mem_range_boundary_iff_forall_pairing0_eq_zero (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u : C0 K E) :
    u ∈ LinearMap.range (boundary K E) ↔
      ∀ p ∈ consistentDensities K E, pairing0 K E p u = 0 := by
  classical
  constructor
  · rintro ⟨φ, rfl⟩ p hp
    rw [← pairing1_coboundary_eq_pairing0_boundary, (mem_consistentDensities_iff K E p).mp hp,
      map_zero, LinearMap.zero_apply]
  · intro hortho
    obtain ⟨ψ, hψ⟩ := exists_linearMap_comp_eq_of_ker_le (coboundary K E)
      ((pairing0 K E).flip u) (fun p hp ↦ hortho p hp)
    let basis1 : (e : RegionEdge K) → RegionState E e.1.2.1 → C1Dual K E :=
      fun e x_b e' y ↦ if he : e' = e then if (he ▸ y) = x_b then (1 : ℝ) else 0 else 0
    let φ : C1 K E := fun e x_b ↦ ψ (basis1 e x_b)
    have hdecomp : ∀ r : C1Dual K E,
        r = ∑ e : RegionEdge K, ∑ x_b : RegionState E e.1.2.1, r e x_b • basis1 e x_b := by
      intro r; ext e' y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single e']
      · simp only [basis1, ↓reduceDIte, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ y)]
      · intro e _ hee'; simp [basis1, hee'.symm]
      · intro he'; exact absurd (Finset.mem_univ e') he'
    have hψ_eq : ∀ r : C1Dual K E, ψ r = pairing1 K E r φ := fun r ↦ by
      conv_lhs => rw [hdecomp r]
      simp only [map_sum, map_smul, smul_eq_mul, pairing1_apply]; rfl
    refine ⟨φ, (sub_eq_zero.mp (eq_zero_of_forall_pairing0_left_eq_zero K E fun p ↦ ?_)).symm⟩
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hψ p).trans
      ((hψ_eq (coboundary K E p)).trans (pairing1_coboundary_eq_pairing0_boundary K E p φ))

end CochainAndDuality

end Papers.arxiv_2207_00841
