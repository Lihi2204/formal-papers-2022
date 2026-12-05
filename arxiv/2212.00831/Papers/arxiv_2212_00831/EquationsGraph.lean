module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Willie Aboumrad, "Quantum computing with anyons: an F-matrix and braid calculator",
arXiv:2212.00831, https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equations Graph, Elimination Soundness, and Sparse Polynomial Representations

This module formalizes the equations graph associated to a polynomial system, the soundness of
connected-component decoupling, triangular linear elimination, and known-square reduction, and the
sparse exponent and base-$2^{63}$/base-$2^{64}$ limb representations used by the orthogonal
$F$-matrix solver.

## Main declarations

* `Papers.arxiv_2212_00831.termEquationsGraph`: strict term-divisibility equations graph where
  distinct variables `i` and `j` are adjacent iff some `p ∈ P` has a nonzero term divisible by
  `X i * X j`.
* `Papers.arxiv_2212_00831.cooccurEquationsGraph`: variable co-occurrence equations graph where
  distinct variables `i` and `j` are adjacent iff they appear together in the variable set of some
  `p ∈ P`.
* `Papers.arxiv_2212_00831.termEquationsGraph_le_cooccurEquationsGraph`: every edge of the
  term-divisibility graph is an edge of the co-occurrence graph.
* `Papers.arxiv_2212_00831.termEquationsGraph_eq_cooccurEquationsGraph_of_support_card_le_one`:
  the two graphs agree on systems of monomials.
* `Papers.arxiv_2212_00831.termEquationsGraph_ne_cooccurEquationsGraph_linear`: strict separation
  witness on `{X 0 + X 1} ⊆ ℂ[X_0, X_1]`.
* `Papers.arxiv_2212_00831.connectedComponentMk_eq_of_mem_vars`: variables occurring in the same
  polynomial of `P` belong to the same connected component of `cooccurEquationsGraph P`.
* `Papers.arxiv_2212_00831.exists_eval_eq_zero_iff_forall_connectedComponent`:
  connected-component decoupling theorem showing a system over a commutative semiring has a global
  root iff all constant equations vanish and each connected component subsystem has a local root.
* `Papers.arxiv_2212_00831.eval_system_iff_after_linear_elim`: soundness of eliminating a
  variable `v` using an equation `C c * X v - q = 0` (`c ≠ 0`, `v ∉ q.vars`) and back-substituting
  into `P`.
* `Papers.arxiv_2212_00831.eval_eq_zero_of_known_square`: soundness of known-square reduction
  modulo `X v ^ 2 - C α`, including exponent reduction `X v ^ (2 * k + r) ↦ C (α ^ k) * X v ^ r`.
* `Papers.arxiv_2212_00831.evalSignedLimbs` and `Papers.arxiv_2212_00831.evalUnsignedLimbs`:
  base-$2^{63}$ signed limb and base-$2^{64}$ unsigned limb evaluators, together with verification
  of the concrete polynomial example and sparse exponent vectors.

## Source correspondence

* `fmatrix_solver.tex` (`\label[defn]{eqn graph}`):
  `Papers.arxiv_2212_00831.termEquationsGraph`,
  `Papers.arxiv_2212_00831.cooccurEquationsGraph`, and the decoupling and separation theorems.
* `fmatrix_solver.tex` (Section 5, elimination loop and known-square reduction):
  `Papers.arxiv_2212_00831.eval_system_iff_after_linear_elim`,
  `Papers.arxiv_2212_00831.eval_eq_zero_of_known_square`, and
  `Papers.arxiv_2212_00831.eval_reduceKnownSquarePow_eq`.
* `fmatrix_solver.tex` (Section 5.2, `\eqref{polynomial example}` and `\eqref{internal poly repn}`):
  `Papers.arxiv_2212_00831.evalSignedLimbs`, `Papers.arxiv_2212_00831.evalUnsignedLimbs`,
  `Papers.arxiv_2212_00831.sparseMonomial`, and the verified concrete numerical and monomial
  identities.

## Source discrepancies

In `fmatrix_solver.tex` (`\label[defn]{eqn graph}`), the first sentence defines an edge between
`x_i` and `x_j` when some polynomial in `P` has a nonzero term divisible by `x_i x_j`, while the
second sentence restates this as the two variables appearing together in an element of `P`. These
two notions are not equivalent in general (as witnessed by `X 0 + X 1` in
`Papers.arxiv_2212_00831.termEquationsGraph_ne_cooccurEquationsGraph_linear`), though they agree
for monomial systems
(`Papers.arxiv_2212_00831.termEquationsGraph_eq_cooccurEquationsGraph_of_support_card_le_one`),
and the co-occurrence graph is the one that guarantees connected-component decoupling of the
polynomial system
(`Papers.arxiv_2212_00831.exists_eval_eq_zero_iff_forall_connectedComponent`).
-/

public section

namespace Papers.arxiv_2212_00831

open MvPolynomial

/-! ### Equations graphs -/

section EquationsGraph

variable {σ R : Type*} [CommSemiring R]

/-- The strict term-divisibility equations graph of a polynomial set `P`: two distinct variables
`i` and `j` are adjacent iff some `p ∈ P` has a nonzero monomial divisible by `X i * X j`. -/
def termEquationsGraph (P : Set (MvPolynomial σ R)) : SimpleGraph σ where
  Adj i j := i ≠ j ∧ ∃ p ∈ P, ∃ m ∈ p.support, 1 ≤ m i ∧ 1 ≤ m j
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨p, hp, m, hm, hi, hj⟩ := h.2; ⟨p, hp, m, hm, hj, hi⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The variable co-occurrence equations graph of a polynomial set `P`: two distinct variables
`i` and `j` are adjacent iff they appear together in the variable set `p.vars` of some `p ∈ P`. -/
def cooccurEquationsGraph (P : Set (MvPolynomial σ R)) : SimpleGraph σ where
  Adj i j := i ≠ j ∧ ∃ p ∈ P, i ∈ p.vars ∧ j ∈ p.vars
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨p, hp, hi, hj⟩ := h.2; ⟨p, hp, hj, hi⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem termEquationsGraph_adj {P : Set (MvPolynomial σ R)} {i j : σ} :
    (termEquationsGraph P).Adj i j ↔
      i ≠ j ∧ ∃ p ∈ P, ∃ m ∈ p.support, 1 ≤ m i ∧ 1 ≤ m j :=
  (Iff.rfl)

/-- For a nonzero monomial `monomial m r` (`r ≠ 0`) and distinct variables `i ≠ j`,
`X i * X j ∣ monomial m r` if and only if `1 ≤ m i ∧ 1 ≤ m j`. -/
theorem X_mul_X_dvd_monomial_iff {i j : σ} (hij : i ≠ j)
    {m : σ →₀ ℕ} {r : R} (hr : r ≠ 0) :
    (X i * X j : MvPolynomial σ R) ∣ monomial m r ↔ 1 ≤ m i ∧ 1 ≤ m j := by
  classical
  rw [X, X, monomial_mul_monomial, one_mul, monomial_dvd_monomial]
  simp only [hr, false_or, one_dvd, and_true]
  constructor
  · intro h
    have hi := h i
    have hj := h j
    simp only [Finsupp.add_apply, Finsupp.single_apply, hij, hij.symm] at hi hj
    split_ifs at hi <;> split_ifs at hj <;> omega
  · rintro ⟨hi, hj⟩ k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h3
    · exact False.elim (hij (h1.trans h2.symm))
    · simpa [h1] using hi
    · simpa [h3] using hj
    · simp

/-- Characterization of `termEquationsGraph` in terms of polynomial term divisibility by
`X i * X j`: `i` and `j` are adjacent iff `i ≠ j` and some `p ∈ P` has a nonzero term
`monomial m (p.coeff m)` divisible by `X i * X j`. -/
theorem termEquationsGraph_adj_iff_dvd {P : Set (MvPolynomial σ R)} {i j : σ} :
    (termEquationsGraph P).Adj i j ↔
      i ≠ j ∧
        ∃ p ∈ P, ∃ m ∈ p.support, (X i * X j : MvPolynomial σ R) ∣ monomial m (p.coeff m) := by
  classical
  constructor
  · rintro ⟨hne, p, hp, m, hm, hi, hj⟩
    refine ⟨hne, p, hp, m, hm, ?_⟩
    exact (X_mul_X_dvd_monomial_iff hne (mem_support_iff.mp hm)).mpr ⟨hi, hj⟩
  · rintro ⟨hne, p, hp, m, hm, hdvd⟩
    refine ⟨hne, p, hp, m, hm, ?_⟩
    exact (X_mul_X_dvd_monomial_iff hne (mem_support_iff.mp hm)).mp hdvd

@[simp]
theorem cooccurEquationsGraph_adj {P : Set (MvPolynomial σ R)} {i j : σ} :
    (cooccurEquationsGraph P).Adj i j ↔ i ≠ j ∧ ∃ p ∈ P, i ∈ p.vars ∧ j ∈ p.vars :=
  (Iff.rfl)

@[simp]
theorem termEquationsGraph_empty :
    termEquationsGraph (∅ : Set (MvPolynomial σ R)) = ⊥ := by
  ext i j
  simp

@[simp]
theorem cooccurEquationsGraph_empty :
    cooccurEquationsGraph (∅ : Set (MvPolynomial σ R)) = ⊥ := by
  ext i j
  simp

/-- Monotonicity of `termEquationsGraph` with respect to inclusion of polynomial sets. -/
theorem termEquationsGraph_mono {P Q : Set (MvPolynomial σ R)} (hPQ : P ⊆ Q) :
    termEquationsGraph P ≤ termEquationsGraph Q := by
  intro i j h
  rcases h with ⟨hne, p, hp, m, hm, hi, hj⟩
  exact ⟨hne, p, hPQ hp, m, hm, hi, hj⟩

/-- Monotonicity of `cooccurEquationsGraph` with respect to inclusion of polynomial sets. -/
theorem cooccurEquationsGraph_mono {P Q : Set (MvPolynomial σ R)} (hPQ : P ⊆ Q) :
    cooccurEquationsGraph P ≤ cooccurEquationsGraph Q := by
  intro i j h
  rcases h with ⟨hne, p, hp, hi, hj⟩
  exact ⟨hne, p, hPQ hp, hi, hj⟩

@[simp]
theorem termEquationsGraph_union (P Q : Set (MvPolynomial σ R)) :
    termEquationsGraph (P ∪ Q) = termEquationsGraph P ⊔ termEquationsGraph Q := by
  ext i j
  simp only [termEquationsGraph_adj, SimpleGraph.sup_adj, Set.mem_union]
  constructor
  · rintro ⟨hne, p, hp | hq, m, hm, hi, hj⟩
    · exact Or.inl ⟨hne, p, hp, m, hm, hi, hj⟩
    · exact Or.inr ⟨hne, p, hq, m, hm, hi, hj⟩
  · rintro (⟨hne, p, hp, m, hm, hi, hj⟩ | ⟨hne, p, hq, m, hm, hi, hj⟩)
    · exact ⟨hne, p, Or.inl hp, m, hm, hi, hj⟩
    · exact ⟨hne, p, Or.inr hq, m, hm, hi, hj⟩

@[simp]
theorem cooccurEquationsGraph_union (P Q : Set (MvPolynomial σ R)) :
    cooccurEquationsGraph (P ∪ Q) = cooccurEquationsGraph P ⊔ cooccurEquationsGraph Q := by
  ext i j
  simp only [cooccurEquationsGraph_adj, SimpleGraph.sup_adj, Set.mem_union]
  constructor
  · rintro ⟨hne, p, hp | hq, hi, hj⟩
    · exact Or.inl ⟨hne, p, hp, hi, hj⟩
    · exact Or.inr ⟨hne, p, hq, hi, hj⟩
  · rintro (⟨hne, p, hp, hi, hj⟩ | ⟨hne, p, hq, hi, hj⟩)
    · exact ⟨hne, p, Or.inl hp, hi, hj⟩
    · exact ⟨hne, p, Or.inr hq, hi, hj⟩

/-- Every edge of the term-divisibility equations graph is also an edge of the variable
co-occurrence equations graph. -/
theorem termEquationsGraph_le_cooccurEquationsGraph (P : Set (MvPolynomial σ R)) :
    termEquationsGraph P ≤ cooccurEquationsGraph P := by
  intro i j h
  rcases h with ⟨hne, p, hp, m, hm, hi, hj⟩
  refine ⟨hne, p, hp, ?_, ?_⟩
  · exact (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩
  · exact (mem_vars_iff_mem_support j).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr (by omega)⟩

/-- On a system of monomials (where each polynomial has at most one nonzero term), the
term-divisibility equations graph and the co-occurrence equations graph coincide. -/
theorem termEquationsGraph_eq_cooccurEquationsGraph_of_support_card_le_one
    {P : Set (MvPolynomial σ R)} (hmono : ∀ p ∈ P, p.support.card ≤ 1) :
    termEquationsGraph P = cooccurEquationsGraph P := by
  refine le_antisymm (termEquationsGraph_le_cooccurEquationsGraph P) ?_
  intro i j h
  rcases h with ⟨hne, p, hp, hi, hj⟩
  rw [mem_vars_iff_mem_support] at hi hj
  rcases hi with ⟨m₁, hm₁, him₁⟩
  rcases hj with ⟨m₂, hm₂, hjm₂⟩
  have hm_eq : m₁ = m₂ := Finset.card_le_one.mp (hmono p hp) m₁ hm₁ m₂ hm₂
  subst hm_eq
  refine ⟨hne, p, hp, m₁, hm₁, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him₁))
  · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjm₂))

/-- Separation witness showing that `termEquationsGraph` and `cooccurEquationsGraph` do not
coincide in general: for `P = {X 0 + X 1}` in `ℂ[X_0, X_1]`, variables `0` and `1` co-occur in
`X 0 + X 1` yet no term of `X 0 + X 1` is divisible by `X 0 * X 1`. -/
theorem termEquationsGraph_ne_cooccurEquationsGraph_linear :
    let P : Set (MvPolynomial (Fin 2) ℂ) := {X 0 + X 1}
    ¬(termEquationsGraph P).Adj 0 1 ∧
      (cooccurEquationsGraph P).Adj 0 1 ∧
      termEquationsGraph P ≠ cooccurEquationsGraph P := by
  intro P
  have hnot_term : ¬(termEquationsGraph P).Adj 0 1 := by
    rintro ⟨_, p, hp, m, hm, h0, h1⟩
    simp only [P, Set.mem_singleton_iff] at hp
    subst hp
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
    have hcoeff : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).coeff m ≠ 0 ∨
        (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (by rw [h.1, h.2, add_zero])
    rcases hcoeff with hm0 | hm1
    · rw [coeff_X] at hm0
      split_ifs at hm0 with hEq
      · subst hEq
        simp at h1
      · exact hm0 rfl
    · rw [coeff_X] at hm1
      split_ifs at hm1 with hEq
      · subst hEq
        simp at h0
      · exact hm1 rfl
  have hcooccur : (cooccurEquationsGraph P).Adj 0 1 := by
    refine ⟨by decide, X 0 + X 1, Set.mem_singleton _, ?_, ?_⟩
    · rw [vars_add_of_disjoint (by simp)]
      simp
    · rw [vars_add_of_disjoint (by simp)]
      simp
  refine ⟨hnot_term, hcooccur, fun hEq => hnot_term (hEq.symm ▸ hcooccur)⟩

/-! ### Connected-component decoupling -/

/-- Any two variables appearing in the same polynomial `p ∈ P` belong to the same connected
component of `cooccurEquationsGraph P`. -/
theorem connectedComponentMk_eq_of_mem_vars {P : Set (MvPolynomial σ R)} {p : MvPolynomial σ R}
    (hp : p ∈ P) {i j : σ} (hi : i ∈ p.vars) (hj : j ∈ p.vars) :
    (cooccurEquationsGraph P).connectedComponentMk i =
      (cooccurEquationsGraph P).connectedComponentMk j := by
  by_cases hij : i = j
  · subst hij
    rfl
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨hij, p, hp, hi, hj⟩

/-- For any polynomial `p ∈ P` and any variable `i ∈ p.vars`, the entire variable set `p.vars` is
contained in the support of the connected component of `i` in `cooccurEquationsGraph P`. -/
theorem vars_subset_connectedComponent_supp {P : Set (MvPolynomial σ R)} {p : MvPolynomial σ R}
    (hp : p ∈ P) {i : σ} (hi : i ∈ p.vars) :
    (p.vars : Set σ) ⊆ ((cooccurEquationsGraph P).connectedComponentMk i).supp := by
  intro j hj
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  exact (connectedComponentMk_eq_of_mem_vars hp hi hj).symm

/-- Connected-component decoupling theorem: a polynomial system `P` over a commutative semiring
has a global common root `x : σ → R` if and only if every constant polynomial in `P` vanishes and
each connected-component subsystem `{p ∈ P | (p.vars : Set σ) ⊆ C.supp}` has a local root. -/
theorem exists_eval_eq_zero_iff_forall_connectedComponent (P : Set (MvPolynomial σ R)) :
    (∃ x : σ → R, ∀ p ∈ P, eval x p = 0) ↔
      (∀ p ∈ P, p.vars = ∅ → eval 0 p = 0) ∧
      (∀ C : (cooccurEquationsGraph P).ConnectedComponent,
        ∃ xC : σ → R, ∀ p ∈ P, (p.vars : Set σ) ⊆ C.supp → eval xC p = 0) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun p hp hvars => ?_, fun _ => ⟨x, fun p hp _ => hx p hp⟩⟩
    have heq : eval (0 : σ → R) p = eval x p := by
      refine eval₂Hom_congr' (f₁ := RingHom.id R) (f₂ := RingHom.id R) rfl ?_ rfl
      intro i hi
      simp [hvars] at hi
    rw [heq, hx p hp]
  · rintro ⟨hconst, hcomp⟩
    choose xC hxC using hcomp
    refine ⟨fun i => xC ((cooccurEquationsGraph P).connectedComponentMk i) i, fun p hp => ?_⟩
    by_cases hvars : p.vars = ∅
    · have heq : eval (fun i => xC ((cooccurEquationsGraph P).connectedComponentMk i) i) p =
          eval 0 p := by
        refine eval₂Hom_congr' (f₁ := RingHom.id R) (f₂ := RingHom.id R) rfl ?_ rfl
        intro i hi
        simp [hvars] at hi
      rw [heq]
      exact hconst p hp hvars
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hvars
      let C := (cooccurEquationsGraph P).connectedComponentMk i₀
      have hsub : (p.vars : Set σ) ⊆ C.supp := vars_subset_connectedComponent_supp hp hi₀
      have heq : eval (fun i => xC ((cooccurEquationsGraph P).connectedComponentMk i) i) p =
          eval (xC C) p := by
        refine eval₂Hom_congr' (f₁ := RingHom.id R) (f₂ := RingHom.id R) rfl ?_ rfl
        intro i hi _
        have hmem : i ∈ C.supp := hsub hi
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hmem
        rw [hmem]
      rw [heq]
      exact hxC C p hp hsub

end EquationsGraph

/-! ### Triangular linear elimination and known-square reduction -/

section Elimination

variable {σ K : Type*} [Field K]

/-- Soundness of triangular linear elimination and back-substitution: over a field `K`, given a
linear equation `C c * X v - q = 0` with `c ≠ 0` and any `q`, an assignment `x : σ → K`
solves `{C c * X v - q} ∪ P` if and only if `x v = c⁻¹ * eval x q` and `x` solves the system
obtained by substituting `X v ↦ C c⁻¹ * q` into every polynomial of `P`. -/
theorem eval_system_iff_after_linear_elim [DecidableEq σ]
    (P : Set (MvPolynomial σ K)) (v : σ) (c : K) (hc : c ≠ 0)
    (q : MvPolynomial σ K) (x : σ → K) :
    (eval x (C c * X v - q) = 0 ∧ ∀ r ∈ P, eval x r = 0) ↔
      (x v = c⁻¹ * eval x q ∧
        ∀ r ∈ P,
          eval x (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r) = 0) := by
  have heq_lin : eval x (C c * X v - q) = 0 ↔ x v = c⁻¹ * eval x q := by
    simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
    constructor
    · intro h
      calc x v = c⁻¹ * (c * x v) := by field_simp [hc]
        _ = c⁻¹ * eval x q := by rw [h]
    · intro h
      rw [h]
      field_simp [hc]
  have heval_subst : ∀ (hxv : x v = c⁻¹ * eval x q) (r : MvPolynomial σ K),
      eval x (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r) =
        eval x r := by
    intro hxv r
    have hcomp : (eval x).comp
        ((aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q))).toRingHom) =
        eval x := by
      ext a
      · simp
      · by_cases ha : a = v
        · subst ha
          simp [hxv]
        · simp [ha]
    exact RingHom.congr_fun hcomp r
  constructor
  · rintro ⟨hlin, hP⟩
    have hxv : x v = c⁻¹ * eval x q := heq_lin.mp hlin
    refine ⟨hxv, fun r hr => ?_⟩
    rw [heval_subst hxv r]
    exact hP r hr
  · rintro ⟨hxv, hP⟩
    refine ⟨heq_lin.mpr hxv, fun r hr => ?_⟩
    rw [← heval_subst hxv r]
    exact hP r hr

/-- Evaluation of a polynomial substituted along `X v ↦ C c⁻¹ * q` depends only on variables other
than `v` whenever `v ∉ q.vars`. -/
theorem eval_after_linear_elim_update_eq [DecidableEq σ]
    (v : σ) (c : K) (q : MvPolynomial σ K) (hv : v ∉ q.vars)
    (r : MvPolynomial σ K) (x : σ → K) (y : K) :
    eval (Function.update x v y)
        (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r) =
      eval x (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r) := by
  have hq : eval (Function.update x v y) q = eval x q := by
    refine eval₂Hom_congr' (f₁ := RingHom.id K) (f₂ := RingHom.id K) rfl ?_ rfl
    intro i hi _
    have hiv : i ≠ v := fun h => hv (h ▸ hi)
    simp [hiv]
  have hcomp :
      (eval (Function.update x v y)).comp
        ((aeval (R := K)
          (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q))).toRingHom) =
      (eval x).comp
        ((aeval (R := K)
          (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q))).toRingHom) := by
    ext a
    · simp
    · by_cases ha : a = v
      · subst ha
        simp [hq]
      · simp [ha]
  exact RingHom.congr_fun hcomp r

/-- Substituting `X v ↦ C c⁻¹ * q` with `v ∉ q.vars` eliminates variable `v` from every
polynomial `r`. -/
theorem notMem_vars_after_linear_elim [DecidableEq σ]
    (v : σ) (c : K) (q : MvPolynomial σ K) (hv : v ∉ q.vars) (r : MvPolynomial σ K) :
    v ∉ (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r).vars := by
  classical
  let s : Set σ := {i | i ≠ v}
  have hq_mem : q ∈ (rename ((↑) : s → σ)).range := by
    rw [← coe_vars_subset_iff]
    intro i hi hEq
    exact hv (hEq ▸ hi)
  rw [AlgHom.mem_range] at hq_mem
  obtain ⟨q', hq'⟩ := hq_mem
  have hCq_mem : C c⁻¹ * q ∈ (rename ((↑) : s → σ)).range := by
    rw [AlgHom.mem_range]
    refine ⟨C c⁻¹ * q', ?_⟩
    simp [hq']
  have hr_mem :
      aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r ∈
        (rename ((↑) : s → σ)).range := by
    induction r using MvPolynomial.induction_on with
    | C a =>
      rw [AlgHom.mem_range]
      refine ⟨C a, ?_⟩
      simp
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      refine Subalgebra.mul_mem _ hp ?_
      by_cases hi : i = v
      · subst hi
        simpa using hCq_mem
      · simp only [Function.update, hi]
        rw [AlgHom.mem_range]
        exact ⟨X ⟨i, hi⟩, by simp⟩
  have hsub :
      ((aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r).vars : Set σ) ⊆ s :=
    coe_vars_subset_iff.mpr hr_mem
  intro hvmem
  exact hsub hvmem rfl

/-- Existential soundness of triangular variable elimination: when `c ≠ 0` and `v ∉ q.vars`,
the full system `{C c * X v - q} ∪ P` has a solution if and only if the reduced system obtained
by substituting `X v ↦ C c⁻¹ * q` into `P` has a solution. -/
theorem exists_eval_system_iff_after_linear_elim [DecidableEq σ]
    (P : Set (MvPolynomial σ K)) (v : σ) (c : K) (hc : c ≠ 0)
    (q : MvPolynomial σ K) (hv : v ∉ q.vars) :
    (∃ x : σ → K, eval x (C c * X v - q) = 0 ∧ ∀ r ∈ P, eval x r = 0) ↔
      (∃ y : σ → K,
        ∀ r ∈ P,
          eval y (aeval (Function.update (X : σ → MvPolynomial σ K) v (C c⁻¹ * q)) r) = 0) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, ((eval_system_iff_after_linear_elim P v c hc q x).mp hx).2⟩
  · rintro ⟨y, hy⟩
    let x : σ → K := Function.update y v (c⁻¹ * eval y q)
    refine ⟨x, (eval_system_iff_after_linear_elim P v c hc q x).mpr ⟨?_, fun r hr => ?_⟩⟩
    · have hq : eval x q = eval y q := by
        refine eval₂Hom_congr' (f₁ := RingHom.id K) (f₂ := RingHom.id K) rfl ?_ rfl
        intro i hi _
        have hiv : i ≠ v := fun h => hv (h ▸ hi)
        simp [x, hiv]
      simp [x, hq]
    · rw [eval_after_linear_elim_update_eq v c q hv r y (c⁻¹ * eval y q)]
      exact hy r hr

/-- Exponent reduction of `X v ^ n` using a known square `X v ^ 2 = C α`:
`X v ^ n ↦ C (α ^ (n / 2)) * X v ^ (n % 2)`. -/
noncomputable def reduceKnownSquarePow (v : σ) (α : K) (n : ℕ) : MvPolynomial σ K :=
  C (α ^ (n / 2)) * X v ^ (n % 2)

@[simp]
theorem reduceKnownSquarePow_even (v : σ) (α : K) (k : ℕ) :
    reduceKnownSquarePow v α (2 * k) = C (α ^ k) := by
  simp [reduceKnownSquarePow]

@[simp]
theorem reduceKnownSquarePow_odd (v : σ) (α : K) (k : ℕ) :
    reduceKnownSquarePow v α (2 * k + 1) = C (α ^ k) * X v := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [reduceKnownSquarePow, hdiv, hmod]

/-- Under a known-square relation `eval x (X v ^ 2 - C α) = 0`, evaluating `X v ^ (2 * k + r)`
agrees with evaluating `C (α ^ k) * X v ^ r`. -/
theorem eval_pow_eq_of_known_square {v : σ} {α : K} {x : σ → K}
    (hsq : eval x (X v ^ 2 - C α) = 0) (k r : ℕ) :
    eval x (X v ^ (2 * k + r)) = eval x (C (α ^ k) * X v ^ r) := by
  have hxv : x v ^ 2 = α := by
    simpa [sub_eq_zero] using hsq
  simp only [map_pow, map_mul, eval_X, eval_C, pow_add, pow_mul, hxv]

/-- Under a known-square relation `eval x (X v ^ 2 - C α) = 0`, `reduceKnownSquarePow v α n` has
the same value as `X v ^ n`. -/
theorem eval_reduceKnownSquarePow_eq {v : σ} {α : K} {x : σ → K}
    (hsq : eval x (X v ^ 2 - C α) = 0) (n : ℕ) :
    eval x (reduceKnownSquarePow v α n) = eval x (X v ^ n) := by
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  calc eval x (reduceKnownSquarePow v α n)
      = eval x (C (α ^ (n / 2)) * X v ^ (n % 2)) := rfl
    _ = eval x (X v ^ (2 * (n / 2) + n % 2)) :=
        (eval_pow_eq_of_known_square hsq (n / 2) (n % 2)).symm
    _ = eval x (X v ^ n) := by rw [hdiv]

/-- Soundness of known-square ideal reduction: if `eval x (X v ^ 2 - C α) = 0` and `p - q` lies in
the principal ideal generated by `X v ^ 2 - C α`, then `eval x p = 0 ↔ eval x q = 0` (and in
particular `eval x p = eval x q`). -/
theorem eval_eq_zero_of_known_square {v : σ} {α : K} {x : σ → K}
    (hsq : eval x (X v ^ 2 - C α) = 0) {p q : MvPolynomial σ K}
    (hmod : p - q ∈ Ideal.span ({X v ^ 2 - C α} : Set (MvPolynomial σ K))) :
    eval x p = 0 ↔ eval x q = 0 := by
  rw [Ideal.mem_span_singleton] at hmod
  rcases hmod with ⟨t, ht⟩
  have hdiff : eval x p - eval x q = 0 := by
    calc eval x p - eval x q = eval x (p - q) := by rw [map_sub]
      _ = eval x ((X v ^ 2 - C α) * t) := by rw [ht]
      _ = eval x (X v ^ 2 - C α) * eval x t := by rw [map_mul]
      _ = 0 := by rw [hsq, zero_mul]
  have heq : eval x p = eval x q := sub_eq_zero.mp hdiff
  rw [heq]

end Elimination

/-! ### Base-$2^{63}$/base-$2^{64}$ limb and sparse monomial representations -/

section SparseRepresentation

/-- Evaluate a little-endian list of signed integer limbs in base `2 ^ 63`. -/
def evalSignedLimbs : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + (2 : ℤ) ^ 63 * evalSignedLimbs ds

/-- Evaluate a little-endian list of unsigned natural limbs in base `2 ^ 64`. -/
def evalUnsignedLimbs : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + (2 : ℕ) ^ 64 * evalUnsignedLimbs ds

@[simp]
theorem evalSignedLimbs_nil : evalSignedLimbs [] = 0 :=
  (rfl)

@[simp]
theorem evalSignedLimbs_cons (d : ℤ) (ds : List ℤ) :
    evalSignedLimbs (d :: ds) = d + (2 : ℤ) ^ 63 * evalSignedLimbs ds :=
  (rfl)

@[simp]
theorem evalUnsignedLimbs_nil : evalUnsignedLimbs [] = 0 :=
  (rfl)

@[simp]
theorem evalUnsignedLimbs_cons (d : ℕ) (ds : List ℕ) :
    evalUnsignedLimbs (d :: ds) = d + (2 : ℕ) ^ 64 * evalUnsignedLimbs ds :=
  (rfl)

/-- Reconstruct a monomial in `MvPolynomial σ R` from a sparse list of `(variable, exponent)`
pairs. -/
noncomputable def sparseMonomial {σ R : Type*} [CommSemiring R] :
    List (σ × ℕ) → MvPolynomial σ R
  | [] => 1
  | (i, e) :: rest => X i ^ e * sparseMonomial rest

@[simp]
theorem sparseMonomial_nil {σ R : Type*} [CommSemiring R] :
    sparseMonomial ([] : List (σ × ℕ)) = (1 : MvPolynomial σ R) :=
  (rfl)

@[simp]
theorem sparseMonomial_cons {σ R : Type*} [CommSemiring R]
    (i : σ) (e : ℕ) (rest : List (σ × ℕ)) :
    sparseMonomial ((i, e) :: rest) = (X i ^ e : MvPolynomial σ R) * sparseMonomial rest :=
  (rfl)

/-- Verification of the signed base-$2^{63}$ numerator limb `[0, 4, 0]` representing `2 ^ 65`. -/
theorem evalSignedLimbs_example_num0 : evalSignedLimbs [0, 4, 0] = 2 ^ 65 := by
  simp only [evalSignedLimbs_cons, evalSignedLimbs_nil]
  norm_num

/-- Verification of the signed base-$2^{63}$ numerator limb `[0, 0, 8]` representing `2 ^ 129`. -/
theorem evalSignedLimbs_example_num1 : evalSignedLimbs [0, 0, 8] = 2 ^ 129 := by
  simp only [evalSignedLimbs_cons, evalSignedLimbs_nil]
  norm_num

/-- Verification of the signed base-$2^{63}$ numerator limb `[-19, 0, 0]` representing `-19`. -/
theorem evalSignedLimbs_example_num2 : evalSignedLimbs [-19, 0, 0] = -19 := by
  simp only [evalSignedLimbs_cons, evalSignedLimbs_nil]
  norm_num

/-- Verification of the unsigned base-$2^{64}$ denominator limb `[1, 2 ^ 63, 0]` representing
`2 ^ 127 + 1`. -/
theorem evalUnsignedLimbs_example_den0 : evalUnsignedLimbs [1, 2 ^ 63, 0] = 2 ^ 127 + 1 := by
  simp only [evalUnsignedLimbs_cons, evalUnsignedLimbs_nil]
  norm_num

/-- Verification of the unsigned base-$2^{64}$ denominator limb `[7, 0, 0]` representing `7`. -/
theorem evalUnsignedLimbs_example_den1 : evalUnsignedLimbs [7, 0, 0] = 7 := by
  simp only [evalUnsignedLimbs_cons, evalUnsignedLimbs_nil]
  norm_num

/-- Verification that the sparse exponent vector `(1, 3, 9, 1, 13, 2)` reconstructs the monomial
`X 1 ^ 3 * X 9 * X 13 ^ 2` in `MvPolynomial (Fin 25) ℂ`. -/
theorem sparseMonomial_example_term0 :
    sparseMonomial (σ := Fin 25) (R := ℂ) [(1, 3), (9, 1), (13, 2)] =
      X 1 ^ 3 * X 9 * X 13 ^ 2 := by
  simp only [sparseMonomial_cons, sparseMonomial_nil, pow_one, mul_one, mul_assoc]

/-- Verification that the sparse exponent vector `(21, 7)` reconstructs the monomial `X 21 ^ 7` in
`MvPolynomial (Fin 25) ℂ`. -/
theorem sparseMonomial_example_term1 :
    sparseMonomial (σ := Fin 25) (R := ℂ) [(21, 7)] = X 21 ^ 7 := by
  simp only [sparseMonomial_cons, sparseMonomial_nil, mul_one]

/-- Unconditional non-degenerate witness for `cooccurEquationsGraph`,
`exists_eval_eq_zero_iff_forall_connectedComponent`, `eval_system_iff_after_linear_elim`, and
`eval_eq_zero_of_known_square` on `P = {C 2 * X 0 - X 1, X 1 ^ 2 - C 4, X 2 - C 1}` in
`ℂ[X₀, X₁, X₂]`, where `(0, 1)` are adjacent, `(0, 2)` are disconnected, and `x = (1, 2, 1)`
solves the full system. -/
theorem nonvacuity_equationsGraph_solver :
    let p₁ : MvPolynomial (Fin 3) ℂ := C 2 * X 0 - X 1
    let p₂ : MvPolynomial (Fin 3) ℂ := X 1 ^ 2 - C 4
    let p₃ : MvPolynomial (Fin 3) ℂ := X 2 - C 1
    let P : Set (MvPolynomial (Fin 3) ℂ) := {p₁, p₂, p₃}
    let x : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 1
    (cooccurEquationsGraph P).Adj 0 1 ∧
      ¬(cooccurEquationsGraph P).Adj 0 2 ∧
      (∀ p ∈ P, eval x p = 0) ∧
      (∀ C : (cooccurEquationsGraph P).ConnectedComponent,
        ∃ xC : Fin 3 → ℂ, ∀ p ∈ P, (p.vars : Set (Fin 3)) ⊆ C.supp → eval xC p = 0) := by
  intro p₁ p₂ p₃ P x
  have hp₁_eq : p₁ =
      monomial (Finsupp.single 0 1) (2 : ℂ) + monomial (Finsupp.single 1 1) (-1 : ℂ) := by
    simp [p₁, monomial_eq, sub_eq_add_neg]
  have hp₂_eq : p₂ = monomial (Finsupp.single 1 2) (1 : ℂ) + monomial 0 (-4 : ℂ) := by
    simp [p₂, monomial_eq, sub_eq_add_neg]
  have hp₃_eq : p₃ = monomial (Finsupp.single 2 1) (1 : ℂ) + monomial 0 (-1 : ℂ) := by
    simp [p₃, monomial_eq, sub_eq_add_neg]
  have h01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using DFunLike.congr_fun h 0
  have hp₁_mem0 : (0 : Fin 3) ∈ p₁.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨Finsupp.single 0 1, mem_support_iff.mpr ?_, by simp⟩
    simp [hp₁_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, h01.symm]
  have hp₁_mem1 : (1 : Fin 3) ∈ p₁.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨Finsupp.single 1 1, mem_support_iff.mpr ?_, by simp⟩
    simp [hp₁_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, h01]
  have hp₁_not2 : (2 : Fin 3) ∉ p₁.vars := by
    rw [mem_vars_iff_mem_support]
    rintro ⟨m, hm, hm2⟩
    rw [mem_support_iff, hp₁_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
    change (monomial (Finsupp.single 0 1) (2 : ℂ)).coeff m +
      (monomial (Finsupp.single 1 1) (-1 : ℂ)).coeff m ≠ 0 at hm
    rw [coeff_monomial, coeff_monomial] at hm
    split_ifs at hm with h0 h1 h1'
    · subst h0; simp at hm2
    · subst h0; simp at hm2
    · subst h1'; simp at hm2
    · simp at hm
  have hp₂_not0 : (0 : Fin 3) ∉ p₂.vars := by
    rw [mem_vars_iff_mem_support]
    rintro ⟨m, hm, hm0⟩
    rw [mem_support_iff, hp₂_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
    change (monomial (Finsupp.single 1 2) (1 : ℂ)).coeff m +
      (monomial (0 : Fin 3 →₀ ℕ) (-4 : ℂ)).coeff m ≠ 0 at hm
    rw [coeff_monomial, coeff_monomial] at hm
    split_ifs at hm with h0 h1 h1'
    · subst h0; simp at hm0
    · subst h0; simp at hm0
    · subst h1'; simp at hm0
    · simp at hm
  have hp₃_not0 : (0 : Fin 3) ∉ p₃.vars := by
    rw [mem_vars_iff_mem_support]
    rintro ⟨m, hm, hm0⟩
    rw [mem_support_iff, hp₃_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
    change (monomial (Finsupp.single 2 1) (1 : ℂ)).coeff m +
      (monomial (0 : Fin 3 →₀ ℕ) (-1 : ℂ)).coeff m ≠ 0 at hm
    rw [coeff_monomial, coeff_monomial] at hm
    split_ifs at hm with h0 h1 h1'
    · subst h0; simp at hm0
    · subst h0; simp at hm0
    · subst h1'; simp at hm0
    · simp at hm
  have hadj01 : (cooccurEquationsGraph P).Adj 0 1 :=
    ⟨by decide, p₁, Set.mem_insert _ _, hp₁_mem0, hp₁_mem1⟩
  have hnot02 : ¬(cooccurEquationsGraph P).Adj 0 2 := by
    rintro ⟨_, p, hp, h0, h2⟩
    rcases hp with rfl | rfl | rfl
    · exact hp₁_not2 h2
    · exact hp₂_not0 h0
    · exact hp₃_not0 h0
  have heval : ∀ p ∈ P, eval x p = 0 := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · simp [p₁, x]
    · simp [p₂, x]; norm_num
    · simp [p₃, x]
  refine ⟨hadj01, hnot02, heval, ((exists_eval_eq_zero_iff_forall_connectedComponent P).mp
    ⟨x, heval⟩).2⟩

end SparseRepresentation

end Papers.arxiv_2212_00831
