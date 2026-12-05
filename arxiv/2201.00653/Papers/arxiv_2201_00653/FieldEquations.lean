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

public import Papers.arxiv_2201_00653.AlgebraicPreliminaries
public import Papers.arxiv_2201_00653.LastFallDegree

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Field Equations and Frobenius-Chain Linear Invariance

This module formalizes Subsection 3.1 of Ming-Deh A. Huang, *On product decomposition*
(`arXiv:2201.00653v1`) under standard Lean axioms, covering the finite-field equation system
$\mathcal{E} = \{X_i^q - X_i\}$, the Frobenius-chain lifting $\mathcal{E}' = \{X_{i, j}^p - X_{i,
j + 1}\}$, their $k$-rational point zero-locus equivalences, and invariance of the last fall degree
under $\mathrm{GL}_\sigma(k)$ changes of variables (Lemmas 3.2 and 3.3).

## Main declarations

* `Papers.«arxiv-2201.00653».fieldEqSet`,
  `Papers.«arxiv-2201.00653».zeroSet_union_fieldEqSet_eq`,
  `Papers.«arxiv-2201.00653».lastFallDegree_pullback_union_fieldEqSet`: finite-field equations
  $\mathcal{E}$, rational-point zero locus, and Lemma 3.2 (`\label{dFq}`).
* `Papers.«arxiv-2201.00653».liftBlockZero`, `Papers.«arxiv-2201.00653».liftBlockZeroSet`,
  `Papers.«arxiv-2201.00653».frobeniusChainSet`, `Papers.«arxiv-2201.00653».frobBlockGL`,
  `Papers.«arxiv-2201.00653».zeroSet_union_frobeniusChainSet_equiv`,
  `Papers.«arxiv-2201.00653».lastFallDegree_union_frobeniusChainSet_eq_pullback`: Frobenius chain
  equations $\mathcal{E}'$, block-diagonal Frobenius $\mathrm{GL}_{nm}(k)$ action, rational-point
  bijection, and Lemma 3.3 (`\label{dFpm}`).

## Source correspondence

* Subsection 3.1 (lines 301–326 of `arXiv:2201.00653v1`): `fieldEqSet`,
  `zeroSet_union_fieldEqSet_eq`, `lastFallDegree_pullback_union_fieldEqSet` (Lemma 3.2,
  `\label{dFq}`).
* Subsection 3.1 (lines 325–359 of `arXiv:2201.00653v1`): `liftBlockZero`, `liftBlockZeroSet`,
  `frobeniusChainSet`, `zeroSet_union_frobeniusChainSet_equiv`, `frobBlockGL`,
  `lastFallDegree_union_frobeniusChainSet_eq_pullback` (Lemma 3.3, `\label{dFpm}`).
-/

public section

namespace Papers.arxiv_2201_00653

open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Field Equations $\mathcal{E}$ and Lemma 3.2 (`\label{dFq}`) -/

section FieldEquations

variable {σ k : Type*}

/-- The finite-field equation set $\mathcal{E} = \{X_i^q - X_i : i \in \sigma\}$ over a finite
field $k$ of cardinality $q = |k|$. -/
def fieldEqSet (σ k : Type*) [Field k] [Fintype k] : Set (MvPolynomial σ k) :=
  Set.range fun i : σ ↦ MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i

/-- Definitional unfolding of `fieldEqSet`. -/
theorem fieldEqSet_def (σ k : Type*) [Field k] [Fintype k] :
    fieldEqSet σ k =
      Set.range fun i : σ ↦ MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i := by rfl

@[simp]
theorem mem_fieldEqSet_iff [Field k] [Fintype k] {p : MvPolynomial σ k} :
    p ∈ fieldEqSet σ k ↔ ∃ i : σ, MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i = p := by
  rfl

/-- Every field equation $X_i^q - X_i$ over a finite field $k$ has exact total degree $q = |k|$. -/
theorem totalDegree_X_pow_card_sub_X [Field k] [Fintype k] (i : σ) :
    (MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i : MvPolynomial σ k).totalDegree =
      Fintype.card k := by
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
    MvPolynomial.totalDegree_X_pow]
  rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]
  exact hq

/-- Adding the field equations $\mathcal{E}$ restricts the zero locus over any extension $K / k$ to
the $k$-rational points $Z(\mathcal{F}) \cap k^n$. -/
theorem zeroSet_union_fieldEqSet_eq {n : ℕ} {K : Type*} [Field k] [Fintype k] [Field K]
    [Algebra k K] (F : Set (MvPolynomial (Fin n) k)) :
    zeroSetOver K (F ∪ fieldEqSet (Fin n) k) =
      zeroSetOver K F ∩ {x : Fin n → K | ∀ i, x i ∈ Set.range (algebraMap k K)} := by
  ext x
  simp only [mem_zeroSetOver_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_fieldEqSet_iff]
  constructor
  · intro h
    refine ⟨fun f hf ↦ h f (Or.inl hf), fun i ↦ ?_⟩
    have hi := h (MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i) (Or.inr ⟨i, rfl⟩)
    simp only [map_sub, map_pow, MvPolynomial.aeval_X, sub_eq_zero] at hi
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (x i)).mp hi
  · rintro ⟨hF, hx⟩ f (hf | ⟨i, rfl⟩)
    · exact hF f hf
    · simp only [map_sub, map_pow, MvPolynomial.aeval_X, sub_eq_zero]
      exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (x i)).mpr (hx i)

/-- Linear pullback of a field equation $X_i^q - X_i$ under $g \in \mathrm{GL}_\sigma(k)$ is a
$k$-linear combination of the field equations $X_j^q - X_j$. -/
theorem pullbackGL_X_pow_card_sub_X [Fintype σ] [DecidableEq σ] [Field k] [Fintype k]
    (g : Matrix.GeneralLinearGroup σ k) (i : σ) :
    pullbackGL g (MvPolynomial.X i ^ Fintype.card k - MvPolynomial.X i) =
      ∑ j : σ, MvPolynomial.C (g.1 i j) *
        (MvPolynomial.X j ^ Fintype.card k - MvPolynomial.X j) := by
  obtain ⟨p, _, m, hp, hcard⟩ := FiniteField.card' k
  have : Fact p.Prime := ⟨hp⟩
  have hX : pullbackGL g (MvPolynomial.X i) =
      ∑ j : σ, MvPolynomial.C (g.1 i j) * MvPolynomial.X j := by
    rw [pullbackGL_def]
    exact MvPolynomial.linearSubst_X g.1 i
  rw [map_sub, map_pow, hX, hcard, sum_pow_char_pow]
  simp_rw [mul_pow, ← map_pow, ← hcard, FiniteField.pow_card, mul_sub, Finset.sum_sub_distrib]

/-- The $k$-linear span of the field equations $\mathcal{E}$ is invariant under any
$g \in \mathrm{GL}_\sigma(k)$. -/
theorem span_pullbackPolySet_fieldEqSet [Fintype σ] [DecidableEq σ] [Field k] [Fintype k]
    (g : Matrix.GeneralLinearGroup σ k) :
    Submodule.span k (pullbackPolySet g (fieldEqSet σ k)) =
      Submodule.span k (fieldEqSet σ k) := by
  have hle : ∀ h : Matrix.GeneralLinearGroup σ k,
      Submodule.span k (pullbackPolySet h (fieldEqSet σ k)) ≤
        Submodule.span k (fieldEqSet σ k) := by
    intro h
    rw [Submodule.span_le]
    intro p hp
    rw [mem_pullbackPolySet_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [mem_fieldEqSet_iff] at hq
    obtain ⟨i, rfl⟩ := hq
    rw [pullbackGL_X_pow_card_sub_X]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine le_antisymm (hle g) ?_
  have hmap := Submodule.map_mono (f := (pullbackGL g).toLinearMap) (hle g⁻¹)
  rw [Submodule.map_span, Submodule.map_span] at hmap
  have hcomp : (pullbackGL g).toLinearMap '' pullbackPolySet g⁻¹ (fieldEqSet σ k) =
      fieldEqSet σ k := by
    ext p
    simp only [Set.mem_image, mem_pullbackPolySet_iff, AlgEquiv.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      simpa [← pullbackGL_symm] using hq
    · intro hp
      exact ⟨pullbackGL g⁻¹ p, ⟨p, hp, rfl⟩, by simp [← pullbackGL_symm]⟩
  rw [hcomp] at hmap
  have himg : (pullbackGL g).toLinearMap '' fieldEqSet σ k =
      pullbackPolySet g (fieldEqSet σ k) := by
    rw [pullbackPolySet_def]; rfl
  rwa [himg] at hmap

/-- **Field-equation invariance of the last fall degree**: for any finite field $k$, any
$g \in \mathrm{GL}_\sigma(k)$, and any polynomial system $\mathcal{F}$,
$d_{\lambda^*(\mathcal{F}) \cup \mathcal{E}} = d_{\mathcal{F} \cup \mathcal{E}}$. -/
theorem lastFallDegree_pullback_union_fieldEqSet [Fintype σ] [DecidableEq σ] [Field k] [Fintype k]
    (g : Matrix.GeneralLinearGroup σ k) (F : Set (MvPolynomial σ k)) :
    lastFallDegree (pullbackPolySet g F ∪ fieldEqSet σ k) =
      lastFallDegree (F ∪ fieldEqSet σ k) := by
  rw [← lastFallDegree_pullbackPolySet g (F ∪ fieldEqSet σ k), pullbackPolySet_union]
  refine lastFallDegree_union_eq_of_pure_deg_span_eq (p := Fintype.card k) ?_ ?_
    (span_pullbackPolySet_fieldEqSet g).symm
  · rintro _ ⟨i, rfl⟩; exact Or.inr (totalDegree_X_pow_card_sub_X i)
  · intro p hp
    rw [mem_pullbackPolySet_iff] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [mem_fieldEqSet_iff] at hq
    obtain ⟨i, rfl⟩ := hq
    exact Or.inr (by rw [totalDegree_pullbackGL, totalDegree_X_pow_card_sub_X])

end FieldEquations

/-! ### 2. Frobenius Chain $\mathcal{E}'$, Block GL Action, and Lemma 3.3 (`\label{dFpm}`) -/

section FrobeniusChain

variable {σ k R : Type*}

/-- Identification $R[X_i] \hookrightarrow R[X_{i, j}]$ embedding base variables into the $j = 0$
Frobenius block $X_i \mapsto X_{i, 0}$. -/
def liftBlockZero (σ : Type*) (m : ℕ) [NeZero m] (R : Type*) [CommSemiring R] :
    MvPolynomial σ R →ₐ[R] MvPolynomial (σ × Fin m) R :=
  MvPolynomial.rename fun i : σ ↦ (i, (0 : Fin m))

/-- Definitional unfolding of `liftBlockZero`. -/
theorem liftBlockZero_def (σ : Type*) (m : ℕ) [NeZero m] (R : Type*) [CommSemiring R] :
    liftBlockZero σ m R = MvPolynomial.rename fun i : σ ↦ (i, (0 : Fin m)) := by rfl

@[simp]
theorem liftBlockZero_X (m : ℕ) [NeZero m] [CommSemiring R] (i : σ) :
    liftBlockZero σ m R (MvPolynomial.X i) = MvPolynomial.X (i, (0 : Fin m)) := by
  simp [liftBlockZero_def]

@[simp]
theorem totalDegree_liftBlockZero (m : ℕ) [NeZero m] [CommSemiring R] (f : MvPolynomial σ R) :
    (liftBlockZero σ m R f).totalDegree = f.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_rename_le _ f) ?_
  let π : MvPolynomial (σ × Fin m) R →ₐ[R] MvPolynomial σ R := MvPolynomial.rename Prod.fst
  have hcomp : π (liftBlockZero σ m R f) = f := by
    rw [liftBlockZero_def, MvPolynomial.rename_rename]
    exact MvPolynomial.rename_id_apply f
  calc f.totalDegree
      = (π (liftBlockZero σ m R f)).totalDegree := by rw [hcomp]
    _ ≤ (liftBlockZero σ m R f).totalDegree := MvPolynomial.totalDegree_rename_le _ _

/-- Image of a polynomial set under the block-zero embedding $X_i \mapsto X_{i, 0}$. -/
def liftBlockZeroSet (m : ℕ) [NeZero m] [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    Set (MvPolynomial (σ × Fin m) R) :=
  liftBlockZero σ m R '' F

/-- Definitional unfolding of `liftBlockZeroSet`. -/
theorem liftBlockZeroSet_def (m : ℕ) [NeZero m] [CommSemiring R] (F : Set (MvPolynomial σ R)) :
    liftBlockZeroSet m F = liftBlockZero σ m R '' F := by rfl

@[simp]
theorem mem_liftBlockZeroSet_iff (m : ℕ) [NeZero m] [CommSemiring R]
    {F : Set (MvPolynomial σ R)} {q : MvPolynomial (σ × Fin m) R} :
    q ∈ liftBlockZeroSet m F ↔ ∃ f ∈ F, liftBlockZero σ m R f = q := by rfl

/-- The Frobenius chain equation set
$\mathcal{E}' = \{X_{i, j}^p - X_{i, j + 1} : i \in \sigma,\; j \in \mathrm{Fin}\, m\}$
(with $j + 1$ taken modulo $m$). -/
def frobeniusChainSet (σ k : Type*) (p m : ℕ) [NeZero m] [CommRing k] :
    Set (MvPolynomial (σ × Fin m) k) :=
  Set.range fun ij : σ × Fin m ↦ MvPolynomial.X ij ^ p - MvPolynomial.X (ij.1, ij.2 + 1)

/-- Definitional unfolding of `frobeniusChainSet`. -/
theorem frobeniusChainSet_def (σ k : Type*) (p m : ℕ) [NeZero m] [CommRing k] :
    frobeniusChainSet σ k p m =
      Set.range fun ij : σ × Fin m ↦
        MvPolynomial.X ij ^ p - MvPolynomial.X (ij.1, ij.2 + 1) := by rfl

@[simp]
theorem mem_frobeniusChainSet_iff (p m : ℕ) [NeZero m] [CommRing k]
    {q : MvPolynomial (σ × Fin m) k} :
    q ∈ frobeniusChainSet σ k p m ↔
      ∃ ij : σ × Fin m, MvPolynomial.X ij ^ p - MvPolynomial.X (ij.1, ij.2 + 1) = q := by rfl

/-- Every Frobenius chain equation $X_{i, j}^p - X_{i, j + 1}$ has exact total degree $p$ whenever
$p \ge 2$. -/
theorem totalDegree_frobeniusChain_eq [CommRing k] [Nontrivial k] {p m : ℕ} [NeZero m]
    (hp : 2 ≤ p) (ij : σ × Fin m) :
    (MvPolynomial.X ij ^ p - MvPolynomial.X (ij.1, ij.2 + 1) :
      MvPolynomial (σ × Fin m) k).totalDegree = p := by
  rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt,
    MvPolynomial.totalDegree_X_pow]
  rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X_pow]
  omega

/-- Auxiliary cyclic Frobenius exponent identity `(a ^ p ^ j.val) ^ p = a ^ p ^ (j + 1).val` over
a finite field of cardinality `p ^ m`. -/
theorem pow_p_pow_fin_succ [Field k] [Fintype k] {p m : ℕ} [NeZero m]
    (hcard : Fintype.card k = p ^ m) (a : k) (j : Fin m) :
    (a ^ p ^ j.val) ^ p = a ^ p ^ (j + 1).val := by
  rw [← pow_mul, ← pow_succ]
  by_cases hlt : j.val + 1 < m
  · have hval : (j + 1).val = j.val + 1 := by
      have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, Fin.val_one', hm1, Nat.mod_eq_of_lt hlt]
    rw [hval]
  · have heq : j.val + 1 = m := by omega
    have hval : (j + 1).val = 0 := by
      rw [Fin.val_add, Fin.val_one']
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by have := NeZero.pos m; omega)
        rw [h1, heq, Nat.mod_self]
    rw [heq, ← hcard, FiniteField.pow_card, hval, pow_zero, pow_one]

/-- Explicit bijection between the zero locus of $\mathcal{F} \cup \mathcal{E}'$ over any field
extension $K / k$ and the $k$-rational solution set $\{x \in k^\sigma \mid \forall f \in
\mathcal{F},\; f(x) = 0\}$. -/
def zeroSet_union_frobeniusChainSet_equiv {K : Type*} [Field k] [Fintype k] [Field K]
    [Algebra k K] {p m : ℕ} [NeZero m] (hcard : Fintype.card k = p ^ m)
    (F : Set (MvPolynomial σ k)) :
    MvPolynomial.zeroLocus K
        (Ideal.span (MvPolynomial.map (algebraMap k K) ''
          (liftBlockZeroSet m F ∪ frobeniusChainSet σ k p m))) ≃
      {x : σ → k | ∀ f ∈ F, MvPolynomial.eval x f = 0} := by
  have hmem : ∀ y : σ × Fin m → K,
      y ∈ MvPolynomial.zeroLocus K
          (Ideal.span (MvPolynomial.map (algebraMap k K) ''
            (liftBlockZeroSet m F ∪ frobeniusChainSet σ k p m))) ↔
        (∀ f ∈ F, MvPolynomial.aeval (fun i ↦ y (i, 0)) f = 0) ∧
        (∀ (i : σ) (j : Fin m), y (i, j) ^ p = y (i, j + 1)) := by
    intro y
    rw [MvPolynomial.zeroLocus_span]
    constructor
    · intro hy
      refine ⟨fun f hf ↦ ?_, fun i j ↦ ?_⟩
      · have h1 := hy (MvPolynomial.map (algebraMap k K) (liftBlockZero σ m k f))
          (Set.mem_image_of_mem _ (Or.inl ⟨f, hf, rfl⟩))
        rw [liftBlockZero_def, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename] at h1
        exact h1
      · have h2 := hy (MvPolynomial.map (algebraMap k K)
            (MvPolynomial.X (i, j) ^ p - MvPolynomial.X (i, j + 1)))
          (Set.mem_image_of_mem _ (Or.inr ⟨(i, j), rfl⟩))
        simpa [MvPolynomial.aeval_map_algebraMap, sub_eq_zero] using h2
    · rintro ⟨hF, hE⟩ _ ⟨q, hq, rfl⟩
      rcases hq with ⟨f, hf, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · have h1 : MvPolynomial.aeval (y ∘ fun i : σ ↦ (i, (0 : Fin m))) f = 0 := hF f hf
        rw [liftBlockZero_def, MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_rename]
        exact h1
      · simpa [MvPolynomial.aeval_map_algebraMap, sub_eq_zero] using hE i j
  have hpow : ∀ (y : σ × Fin m → K),
      (∀ (i : σ) (j : Fin m), y (i, j) ^ p = y (i, j + 1)) →
      ∀ (i : σ) (j : Fin m), y (i, j) = y (i, 0) ^ p ^ j.val := by
    intro y hE i ⟨r, hr⟩
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r < m := Nat.lt_of_succ_lt hr
      have hsucc : (⟨r, hr'⟩ : Fin m) + 1 = ⟨r + 1, hr⟩ := by
        ext
        have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Fin.val_add, Fin.val_one', hm1, Nat.mod_eq_of_lt hr]
      have hih : y (i, ⟨r, hr'⟩) = y (i, 0) ^ p ^ r := ih hr'
      change y (i, ⟨r + 1, hr⟩) = y (i, 0) ^ p ^ (r + 1)
      rw [← hsucc, ← hE i ⟨r, hr'⟩, hih, ← pow_mul, ← pow_succ]
  have hrat : ∀ (y : σ × Fin m → K),
      (∀ (i : σ) (j : Fin m), y (i, j) ^ p = y (i, j + 1)) →
      ∀ i : σ, ∃ a : k, algebraMap k K a = y (i, 0) := by
    intro y hE i
    have hmpos : 0 < m := NeZero.pos m
    let last : Fin m := ⟨m - 1, Nat.sub_lt hmpos Nat.one_pos⟩
    have hwrap : last + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_one', Fin.val_zero]
      rcases eq_or_ne m 1 with rfl | hm1
      · simp [last]
      · have h1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show last.val + 1 = m by dsimp [last]; omega, Nat.mod_self]
    have hfix : y (i, 0) ^ Fintype.card k = y (i, 0) := by
      calc y (i, 0) ^ Fintype.card k
          = (y (i, 0) ^ p ^ (m - 1)) ^ p := by
              rw [hcard, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hmpos]
        _ = y (i, last) ^ p := by rw [← hpow y hE i last]
        _ = y (i, last + 1) := hE i last
        _ = y (i, 0) := by rw [hwrap]
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (y (i, 0))).mp hfix
  let toFun : MvPolynomial.zeroLocus K
      (Ideal.span (MvPolynomial.map (algebraMap k K) ''
        (liftBlockZeroSet m F ∪ frobeniusChainSet σ k p m))) →
      {x : σ → k | ∀ f ∈ F, MvPolynomial.eval x f = 0} := fun y ↦
    ⟨fun i ↦ (hrat y.1 ((hmem y.1).mp y.2).2 i).choose, fun f hf ↦ by
      apply (algebraMap k K).injective
      have hspec : (fun i ↦ algebraMap k K (hrat y.1 ((hmem y.1).mp y.2).2 i).choose) =
          fun i ↦ y.1 (i, 0) :=
        funext fun i ↦ (hrat y.1 ((hmem y.1).mp y.2).2 i).choose_spec
      have hmap : MvPolynomial.aeval
          (fun i ↦ algebraMap k K (hrat y.1 ((hmem y.1).mp y.2).2 i).choose) f =
          algebraMap k K (MvPolynomial.eval
            (fun i ↦ (hrat y.1 ((hmem y.1).mp y.2).2 i).choose) f) := by
        simpa [Function.comp_def] using
          (MvPolynomial.aeval_algebraMap_apply K
            (fun i ↦ (hrat y.1 ((hmem y.1).mp y.2).2 i).choose) f)
      rw [map_zero, ← hmap, hspec]
      exact ((hmem y.1).mp y.2).1 f hf⟩
  let invFun : {x : σ → k | ∀ f ∈ F, MvPolynomial.eval x f = 0} →
      MvPolynomial.zeroLocus K
        (Ideal.span (MvPolynomial.map (algebraMap k K) ''
          (liftBlockZeroSet m F ∪ frobeniusChainSet σ k p m))) := fun x ↦
    ⟨fun ij ↦ algebraMap k K (x.1 ij.1 ^ p ^ ij.2.val), (hmem _).mpr
      ⟨fun f hf ↦ by
        have h0 : (fun i ↦ algebraMap k K (x.1 i ^ p ^ (0 : Fin m).val)) =
            fun i ↦ algebraMap k K (x.1 i) := by
          ext i; rw [Fin.val_zero, pow_zero, pow_one]
        rw [h0]
        have hcomp : MvPolynomial.aeval (fun i ↦ algebraMap k K (x.1 i)) f =
            algebraMap k K (MvPolynomial.eval x.1 f) := by
          simpa [Function.comp_def] using
            (MvPolynomial.aeval_algebraMap_apply K x.1 f)
        rw [hcomp, x.2 f hf, map_zero],
      fun i j ↦ by
        rw [← map_pow, pow_p_pow_fin_succ hcard]⟩⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun y ↦ by
        ext ⟨i, j⟩
        have hE := ((hmem y.1).mp y.2).2
        change algebraMap k K ((hrat y.1 hE i).choose ^ p ^ j.val) = y.1 (i, j)
        rw [map_pow, (hrat y.1 hE i).choose_spec, ← hpow y.1 hE i j]
      right_inv := fun x ↦ by
        ext i
        apply (algebraMap k K).injective
        change algebraMap k K (hrat (invFun x).1 ((hmem (invFun x).1).mp (invFun x).2).2 i).choose =
          algebraMap k K (x.1 i)
        rw [(hrat (invFun x).1 ((hmem (invFun x).1).mp (invFun x).2).2 i).choose_spec]
        change algebraMap k K (x.1 i ^ p ^ (0 : Fin m).val) = algebraMap k K (x.1 i)
        rw [Fin.val_zero, pow_zero, pow_one] }

/-- Block-diagonal Frobenius matrix $\tilde{M} = \mathrm{diag}(M, M^{\sigma}, \ldots,
M^{\sigma^{m-1}})$ acting on $\sigma \times \mathrm{Fin}\, m$. -/
def frobBlockMatrix [CommRing k] (p m : ℕ) (M : Matrix σ σ k) :
    Matrix (σ × Fin m) (σ × Fin m) k :=
  fun a b ↦ if a.2 = b.2 then M a.1 b.1 ^ p ^ a.2.val else 0

private lemma frobBlockMatrix_one [DecidableEq σ] [CommRing k] {p m : ℕ} (hp : p ≠ 0) :
    frobBlockMatrix p m (1 : Matrix σ σ k) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [frobBlockMatrix, Matrix.one_apply, Prod.mk.injEq]
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi, zero_pow (pow_ne_zero j₁.val hp)]
  · simp [hj]

private lemma frobBlockMatrix_mul [Fintype σ] [CommRing k] {p m : ℕ}
    [CharP k p] (hp : Nat.Prime p) (M N : Matrix σ σ k) :
    frobBlockMatrix p m (M * N) = frobBlockMatrix p m M * frobBlockMatrix p m N := by
  have : Fact p.Prime := ⟨hp⟩
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [frobBlockMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, sum_pow_char_pow, mul_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  · simp only [hj, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hjb : j₁ = b
    · subst hjb; simp [hj]
    · simp [hjb]

/-- Block-diagonal Frobenius general linear element $\tilde{g} \in \mathrm{GL}_{\sigma \times
\mathrm{Fin}\, m}(k)$ associated to $g \in \mathrm{GL}_\sigma(k)$. -/
def frobBlockGL [Fintype σ] [DecidableEq σ] [CommRing k] (p m : ℕ) [CharP k p] (hp : Nat.Prime p)
    (g : Matrix.GeneralLinearGroup σ k) : Matrix.GeneralLinearGroup (σ × Fin m) k where
  val := frobBlockMatrix p m g.1
  inv := frobBlockMatrix p m g⁻¹.1
  val_inv := by
    rw [← frobBlockMatrix_mul hp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      frobBlockMatrix_one hp.ne_zero]
  inv_val := by
    rw [← frobBlockMatrix_mul hp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      frobBlockMatrix_one hp.ne_zero]

/-- Definitional unfolding of `frobBlockGL`. -/
theorem frobBlockGL_val_apply [Fintype σ] [DecidableEq σ] [CommRing k] (p m : ℕ) [CharP k p]
    (hp : Nat.Prime p) (g : Matrix.GeneralLinearGroup σ k) (a b : σ × Fin m) :
    (frobBlockGL p m hp g).1 a b = if a.2 = b.2 then g.1 a.1 b.1 ^ p ^ a.2.val else 0 := by rfl

private lemma frobBlockGL_inv [Fintype σ] [DecidableEq σ] [CommRing k] (p m : ℕ) [CharP k p]
    (hp : Nat.Prime p) (g : Matrix.GeneralLinearGroup σ k) :
    (frobBlockGL p m hp g)⁻¹ = frobBlockGL p m hp g⁻¹ := by
  ext a b; rfl

/-- Action of `frobBlockGL` on a coordinate variable $X_{i, j}$. -/
theorem pullbackGL_frobBlockGL_X [Fintype σ] [DecidableEq σ] [CommRing k] {p m : ℕ}
    [CharP k p] (hp : Nat.Prime p) (g : Matrix.GeneralLinearGroup σ k) (i : σ) (j : Fin m) :
    pullbackGL (frobBlockGL p m hp g) (MvPolynomial.X (i, j)) =
      ∑ r : σ, MvPolynomial.C (g.1 i r ^ p ^ j.val) * MvPolynomial.X (r, j) := by
  rw [pullbackGL_def, MvPolynomial.linearSubst_X, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [frobBlockGL_val_apply]
  · intro b _ hb; simp [frobBlockGL_val_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- On the $j = 0$ block, `frobBlockGL` commutes with `liftBlockZero`. -/
theorem pullbackGL_frobBlockGL_liftBlockZero [Fintype σ] [DecidableEq σ] [CommRing k]
    {p m : ℕ} [NeZero m] [CharP k p] (hp : Nat.Prime p) (g : Matrix.GeneralLinearGroup σ k)
    (f : MvPolynomial σ k) :
    pullbackGL (frobBlockGL p m hp g) (liftBlockZero σ m k f) =
      liftBlockZero σ m k (pullbackGL g f) := by
  have hcomp : (pullbackGL (frobBlockGL p m hp g)).toAlgHom.comp (liftBlockZero σ m k) =
      (liftBlockZero σ m k).comp (pullbackGL g).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change pullbackGL (frobBlockGL p m hp g) (liftBlockZero σ m k (MvPolynomial.X i)) =
      liftBlockZero σ m k (pullbackGL g (MvPolynomial.X i))
    rw [liftBlockZero_X, pullbackGL_frobBlockGL_X, pullbackGL_def,
      MvPolynomial.linearSubst_X, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Fin.val_zero, pow_zero, pow_one, map_mul, liftBlockZero_def, MvPolynomial.rename_C,
      MvPolynomial.rename_X]
  exact AlgHom.congr_fun hcomp f

/-- Key Frobenius-chain pullback identity:
$(X_{i, j}^p - X_{i, j + 1}) \circ \tilde{g} = \sum_r g_{ir}^{p^{j+1}} (X_{r, j}^p -
X_{r, j + 1})$. -/
theorem pullbackGL_frobBlockGL_frobeniusChain [Fintype σ] [DecidableEq σ] [Field k]
    [Fintype k] {p m : ℕ} [NeZero m] [CharP k p] (hp : Nat.Prime p)
    (hcard : Fintype.card k = p ^ m) (g : Matrix.GeneralLinearGroup σ k) (i : σ) (j : Fin m) :
    pullbackGL (frobBlockGL p m hp g)
        (MvPolynomial.X (i, j) ^ p - MvPolynomial.X (i, j + 1)) =
      ∑ r : σ, MvPolynomial.C (g.1 i r ^ p ^ (j + 1).val) *
        (MvPolynomial.X (r, j) ^ p - MvPolynomial.X (r, j + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [map_sub, map_pow, pullbackGL_frobBlockGL_X, pullbackGL_frobBlockGL_X,
    sum_pow_char]
  simp_rw [mul_pow, ← map_pow, pow_p_pow_fin_succ hcard, mul_sub, Finset.sum_sub_distrib]

/-- The $k$-linear span of the Frobenius chain $\mathcal{E}'$ is invariant under `frobBlockGL`. -/
theorem span_pullbackPolySet_frobeniusChainSet [Fintype σ] [DecidableEq σ] [Field k] [Fintype k]
    {p m : ℕ} [NeZero m] [CharP k p] (hp : Nat.Prime p) (hcard : Fintype.card k = p ^ m)
    (g : Matrix.GeneralLinearGroup σ k) :
    Submodule.span k (pullbackPolySet (frobBlockGL p m hp g) (frobeniusChainSet σ k p m)) =
      Submodule.span k (frobeniusChainSet σ k p m) := by
  have hle : ∀ h : Matrix.GeneralLinearGroup σ k,
      Submodule.span k (pullbackPolySet (frobBlockGL p m hp h) (frobeniusChainSet σ k p m)) ≤
        Submodule.span k (frobeniusChainSet σ k p m) := by
    intro h
    rw [Submodule.span_le]
    intro q hq
    rw [mem_pullbackPolySet_iff] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    rw [mem_frobeniusChainSet_iff] at hq₀
    obtain ⟨⟨i, j⟩, rfl⟩ := hq₀
    rw [pullbackGL_frobBlockGL_frobeniusChain hp hcard h i j]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, j), rfl⟩)
  refine le_antisymm (hle g) ?_
  have hmap := Submodule.map_mono (f := (pullbackGL (frobBlockGL p m hp g)).toLinearMap)
    (hle g⁻¹)
  rw [Submodule.map_span, Submodule.map_span] at hmap
  have hcomp :
      (pullbackGL (frobBlockGL p m hp g)).toLinearMap ''
        pullbackPolySet (frobBlockGL p m hp g⁻¹) (frobeniusChainSet σ k p m) =
      frobeniusChainSet σ k p m := by
    ext q
    simp only [Set.mem_image, mem_pullbackPolySet_iff, AlgEquiv.toLinearMap_apply,
      ← frobBlockGL_inv]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      simpa [← pullbackGL_symm] using hr
    · intro hq
      exact ⟨pullbackGL (frobBlockGL p m hp g)⁻¹ q, ⟨q, hq, rfl⟩,
        by simp [← pullbackGL_symm]⟩
  rw [hcomp] at hmap
  have himg : (pullbackGL (frobBlockGL p m hp g)).toLinearMap '' frobeniusChainSet σ k p m =
      pullbackPolySet (frobBlockGL p m hp g) (frobeniusChainSet σ k p m) := by
    rw [pullbackPolySet_def]; rfl
  rwa [himg] at hmap

/-- **Frobenius-chain invariance of the last fall degree**: for any finite field $k$ of cardinality
$p^m$, any $g \in \mathrm{GL}_\sigma(k)$, and any polynomial system $\mathcal{F}$,
$d_{\mathcal{F} \cup \mathcal{E}'} = d_{\lambda^*(\mathcal{F}) \cup \mathcal{E}'}$. -/
theorem lastFallDegree_union_frobeniusChainSet_eq_pullback [Fintype σ] [DecidableEq σ] [Field k]
    [Fintype k] {p m : ℕ} [NeZero m] (hp : Nat.Prime p)
    (hcard : Fintype.card k = p ^ m) (g : Matrix.GeneralLinearGroup σ k)
    (F : Set (MvPolynomial σ k)) :
    lastFallDegree (liftBlockZeroSet m F ∪ frobeniusChainSet σ k p m) =
      lastFallDegree (liftBlockZeroSet m (pullbackPolySet g F) ∪ frobeniusChainSet σ k p m) := by
  have hchar : CharP k p := by
    obtain ⟨p₀, hp₀_char, n₀, hp₀, hcard₀⟩ := FiniteField.card' k
    have hpow : p₀ ^ (n₀ : ℕ) = p ^ m := hcard₀.symm.trans hcard
    have hdvd : p₀ ∣ p ^ m := hpow ▸ dvd_pow_self p₀ n₀.pos.ne'
    have hp₀_eq : p₀ = p := (Nat.prime_dvd_prime_iff_eq hp₀ hp).mp (hp₀.dvd_of_dvd_pow hdvd)
    exact hp₀_eq ▸ hp₀_char
  rw [← lastFallDegree_pullbackPolySet (frobBlockGL p m hp g), pullbackPolySet_union]
  have hlift : pullbackPolySet (frobBlockGL p m hp g) (liftBlockZeroSet m F) =
      liftBlockZeroSet m (pullbackPolySet g F) := by
    ext q
    simp only [mem_pullbackPolySet_iff, mem_liftBlockZeroSet_iff]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨pullbackGL g f, ⟨f, hf, rfl⟩,
        (pullbackGL_frobBlockGL_liftBlockZero hp g f).symm⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨liftBlockZero σ m k f, ⟨f, hf, rfl⟩,
        pullbackGL_frobBlockGL_liftBlockZero hp g f⟩
  rw [hlift]
  refine lastFallDegree_union_eq_of_pure_deg_span_eq (p := p) ?_ ?_
    (span_pullbackPolySet_frobeniusChainSet hp hcard g)
  · intro q hq
    rw [mem_pullbackPolySet_iff] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    rw [mem_frobeniusChainSet_iff] at hq₀
    obtain ⟨ij, rfl⟩ := hq₀
    exact Or.inr (by rw [totalDegree_pullbackGL, totalDegree_frobeniusChain_eq hp.two_le])
  · rintro _ ⟨ij, rfl⟩
    exact Or.inr (totalDegree_frobeniusChain_eq hp.two_le ij)

end FrobeniusChain

end

end Papers.arxiv_2201_00653
