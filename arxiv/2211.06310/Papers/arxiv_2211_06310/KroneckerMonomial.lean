module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rick Schieni, Chengwei Zhao, Michael
   Malisoff, Laurent Burlion, "Reference Governor Design in the Presence of Uncertain Polynomial
   Constraints", arXiv:2211.06310 (v2), https://arxiv.org/abs/2211.06310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Basic

/-!
# Kronecker Vector Powers, Symmetric Monomial Compression, and Schur Stability

This module formalizes the Kronecker-product and polynomial monomial-vector machinery from
Section 2.1 of Schieni, Zhao, Malisoff, and Burlion (arXiv:2211.06310v2), along with the
step compression/expansion and coordinate-braiding matrices used for lifted polynomial dynamics.

## Main declarations

- `Papers.arxiv_2211_06310.kronVec`, `Papers.arxiv_2211_06310.kronecker_mulVec_kronVec`:
  vector Kronecker product and the mixed-product identity.
- `Papers.arxiv_2211_06310.kronPowVec`, `Papers.arxiv_2211_06310.kronPowMat`:
  redundant Kronecker vector powers and matrix Kronecker powers.
- `Papers.arxiv_2211_06310.monomialVec`, `Papers.arxiv_2211_06310.toSym`,
  `Papers.arxiv_2211_06310.card_sym_fin_eq_sigma`,
  `Papers.arxiv_2211_06310.card_sym_fin_eq_factorial`:
  reduced monomial vector on `Sym ι p` and its dimension $\sigma(n, p)$.
- `Papers.arxiv_2211_06310.expandMat`, `Papers.arxiv_2211_06310.compressMat`,
  `Papers.arxiv_2211_06310.stepExpandMat`, `Papers.arxiv_2211_06310.stepCompressMat`,
  `Papers.arxiv_2211_06310.commKronMat`, `Papers.arxiv_2211_06310.assocKronMat`:
  compression/expansion matrices, one-step lifting matrices, and braiding/reassociation matrices.
- `Papers.arxiv_2211_06310.symPowerMat`,
  `Papers.arxiv_2211_06310.IsSchurStable.symPowerMat`:
  induced matrix power on `Sym ι p`, its multiplicativity law, and preservation of Schur
  stability for positive degree `p > 0`.

## Source correspondence

Formalizes Section 2.1, Eqs. (1)-(6) of `Main.tex`
(`arXiv:2211.06310v2`):
- Eq. (1): `Matrix.mul_kronecker_mul` and `kronecker_mulVec_kronVec`.
- Eq. (2): `kronPowVec`, `kronPowVec_zero`, `kronPowVec_succ`.
- Eq. (3): `monomialVec`, `card_sym_fin_eq_sigma`,
  `card_sym_fin_eq_factorial`.
- Eqs. (4)-(5): `compressMat`, `expandMat`, `compressMat_mulVec_kronPowVec`,
  `expandMat_mulVec_monomialVec`, `compressMat_mul_expandMat`.
- Eq. (6): `kronVec` for mixed products `θ ⊗ x^p` and `x^p ⊗ w^q`.
- Auxiliary braiding `commKronMat` and step compression `stepCompressMat`/`stepExpandMat` support
  Section 3.1.

## Formalization notes

In Eqs. (2) and (4) of `arXiv:2211.06310v2`, the source writes $p n_x$ where $n_x^p$ is meant
for the dimension of $x^{p\otimes}$ and the inner dimensions of $M_c$ and $M_e$; the witnesses
`card_kronPowIdx_two_three` and `card_kronPowIdx_three_two` record explicit cases where
`Fintype.card (Fin p → Fin n) = n ^ p ≠ p * n`.
-/

public section

namespace Papers.arxiv_2211_06310

open Filter
open scoped Matrix Kronecker Nat Topology

/-! ### Kronecker vector product and mixed-product property -/

section KronVec

/-- The Kronecker product `u ⊗ v` of two vectors `u : l → R` and `v : n → R`, indexed by the
product type `l × n`. -/
def kronVec {R l n : Type*} [Mul R] (u : l → R) (v : n → R) : l × n → R :=
  fun p ↦ u p.1 * v p.2

/-- Definitional unfolding of `kronVec`. -/
theorem kronVec_def {R l n : Type*} [Mul R] (u : l → R) (v : n → R) :
    kronVec u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp]
theorem kronVec_apply {R l n : Type*} [Mul R] (u : l → R) (v : n → R) (p : l × n) :
    kronVec u v p = u p.1 * v p.2 := by rfl

@[simp]
theorem kronVec_zero_left {R l n : Type*} [MulZeroClass R] (v : n → R) :
    kronVec (0 : l → R) v = 0 := by ext p; simp

@[simp]
theorem kronVec_zero_right {R l n : Type*} [MulZeroClass R] (u : l → R) :
    kronVec u (0 : n → R) = 0 := by ext p; simp

/-- Left additivity of the vector Kronecker product. -/
theorem kronVec_add_left {R l n : Type*} [Distrib R] (u₁ u₂ : l → R) (v : n → R) :
    kronVec (u₁ + u₂) v = kronVec u₁ v + kronVec u₂ v := by ext p; simp [add_mul]

/-- Right additivity of the vector Kronecker product. -/
theorem kronVec_add_right {R l n : Type*} [Distrib R] (u : l → R) (v₁ v₂ : n → R) :
    kronVec u (v₁ + v₂) = kronVec u v₁ + kronVec u v₂ := by ext p; simp [mul_add]

/-- Left scalar compatibility of the vector Kronecker product. -/
theorem kronVec_smul_left {S R l n : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (c : S) (u : l → R) (v : n → R) :
    kronVec (c • u) v = c • kronVec u v := by ext p; simp [smul_mul_assoc]

/-- Right scalar compatibility of the vector Kronecker product. -/
theorem kronVec_smul_right {S R l n : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (c : S) (u : l → R) (v : n → R) :
    kronVec u (c • v) = c • kronVec u v := by ext p; simp [mul_smul_comm]

/-- Mixed-product law for matrix-vector multiplication and Kronecker products:
`(A ⊗ₖ B) *ᵥ (u ⊗ v) = (A *ᵥ u) ⊗ (B *ᵥ v)`. -/
theorem kronecker_mulVec_kronVec {R l₁ l₂ n₁ n₂ : Type*} [Fintype l₂] [Fintype n₂]
    [CommSemiring R] (A : Matrix l₁ l₂ R) (B : Matrix n₁ n₂ R) (u : l₂ → R) (v : n₂ → R) :
    (A ⊗ₖ B) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  calc
    ((A ⊗ₖ B) *ᵥ kronVec u v) (i, j)
        = ∑ p : l₂ × n₂, (A i p.1 * B j p.2) * (u p.1 * v p.2) := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ a : l₂, ∑ b : n₂, (A i a * u a) * (B j b * v b) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    _ = (∑ a : l₂, A i a * u a) * (∑ b : n₂, B j b * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = kronVec (A *ᵥ u) (B *ᵥ v) (i, j) := by
          simp [Matrix.mulVec, dotProduct]

end KronVec

/-! ### Kronecker vector powers and matrix Kronecker powers -/

section KronPow

/-- The `p`-fold Kronecker power `x^{p⊗}` of a vector `x : ι → R`, indexed by `Fin p → ι`. -/
def kronPowVec {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) : (Fin p → ι) → R :=
  fun f ↦ ∏ k : Fin p, x (f k)

/-- Definitional unfolding of `kronPowVec`. -/
theorem kronPowVec_def {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) :
    kronPowVec x p = fun f ↦ ∏ k : Fin p, x (f k) := by rfl

@[simp]
theorem kronPowVec_apply {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) (f : Fin p → ι) :
    kronPowVec x p f = ∏ k : Fin p, x (f k) := by rfl

/-- The zeroth Kronecker power `x^{0⊗}` is identically `1`. -/
theorem kronPowVec_zero {R ι : Type*} [CommSemiring R] (x : ι → R) :
    kronPowVec x 0 = 1 := by ext f; simp

/-- The first Kronecker power evaluates a singleton tuple at its sole index. -/
theorem kronPowVec_one_apply {R ι : Type*} [CommSemiring R] (x : ι → R) (f : Fin 1 → ι) :
    kronPowVec x 1 f = x (f 0) := by simp

/-- Recursive decomposition of `kronPowVec x (p + 1)` on `Fin.cons a f`. -/
theorem kronPowVec_cons {R ι : Type*} [CommSemiring R] (x : ι → R) {p : ℕ}
    (a : ι) (f : Fin p → ι) :
    kronPowVec x (p + 1) (Fin.cons a f) = kronVec x (kronPowVec x p) (a, f) := by
  simp [Fin.prod_univ_succ]

/-- Recursive decomposition of `kronPowVec x (p + 1)` via `(Fin.consEquiv _).symm`, matching
`x ⊗ x^{p⊗}`. -/
theorem kronPowVec_succ {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) :
    kronPowVec x (p + 1) =
      kronVec x (kronPowVec x p) ∘ (Fin.consEquiv fun _ : Fin (p + 1) ↦ ι).symm := by
  ext f; simp [Fin.prod_univ_succ]; rfl

/-- The `p`-fold Kronecker power of a matrix `A : Matrix l m R`. -/
def kronPowMat {R l m : Type*} [CommSemiring R] (A : Matrix l m R) (p : ℕ) :
    Matrix (Fin p → l) (Fin p → m) R :=
  Matrix.of fun f g ↦ ∏ k : Fin p, A (f k) (g k)

/-- Definitional unfolding of `kronPowMat`. -/
theorem kronPowMat_def {R l m : Type*} [CommSemiring R] (A : Matrix l m R) (p : ℕ) :
    kronPowMat A p = Matrix.of fun f g ↦ ∏ k : Fin p, A (f k) (g k) := by rfl

@[simp]
theorem kronPowMat_apply {R l m : Type*} [CommSemiring R] (A : Matrix l m R) (p : ℕ)
    (f : Fin p → l) (g : Fin p → m) :
    kronPowMat A p f g = ∏ k : Fin p, A (f k) (g k) := by rfl

/-- The zeroth matrix Kronecker power has every entry equal to `1`. -/
theorem kronPowMat_zero_apply {R l m : Type*} [CommSemiring R] (A : Matrix l m R)
    (f : Fin 0 → l) (g : Fin 0 → m) :
    kronPowMat A 0 f g = 1 := by simp

/-- The zeroth matrix Kronecker power of a square matrix is the `1 × 1` identity matrix. -/
theorem kronPowMat_zero {R l : Type*} [CommSemiring R] [DecidableEq (Fin 0 → l)]
    (A : Matrix l l R) :
    kronPowMat A 0 = 1 := by
  ext f g; have hfg : f = g := Subsingleton.elim f g; subst hfg; simp

/-- Recursive decomposition of `kronPowMat A (p + 1)` as `A ⊗ₖ kronPowMat A p` up to
`Fin.consEquiv`. -/
theorem kronPowMat_succ {R l m : Type*} [CommSemiring R] (A : Matrix l m R) (p : ℕ) :
    kronPowMat A (p + 1) =
      Matrix.reindex (Fin.consEquiv fun _ : Fin (p + 1) ↦ l)
        (Fin.consEquiv fun _ : Fin (p + 1) ↦ m) (A ⊗ₖ kronPowMat A p) := by
  ext f g; simp [Fin.prod_univ_succ]; rfl

/-- Action of a matrix Kronecker power on a vector Kronecker power:
`A^{p⊗} *ᵥ x^{p⊗} = (A *ᵥ x)^{p⊗}`. -/
theorem kronPowMat_mulVec_kronPowVec {R l m : Type*} [Fintype m] [CommSemiring R]
    (A : Matrix l m R) (x : m → R) (p : ℕ) :
    kronPowMat A p *ᵥ kronPowVec x p = kronPowVec (A *ᵥ x) p := by
  ext f
  simp only [Matrix.mulVec, dotProduct, kronPowMat_apply, kronPowVec_apply,
    ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- Multiplicativity of the matrix Kronecker power: `A^{p⊗} * B^{p⊗} = (A * B)^{p⊗}`. -/
theorem kronPowMat_mul {R l m n : Type*} [Fintype m] [CommSemiring R]
    (A : Matrix l m R) (B : Matrix m n R) (p : ℕ) :
    kronPowMat A p * kronPowMat B p = kronPowMat (A * B) p := by
  ext f h
  simp only [Matrix.mul_apply, kronPowMat_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The `p`-fold matrix Kronecker power of the identity matrix is the identity matrix. -/
theorem kronPowMat_one {R l : Type*} [CommSemiring R] [DecidableEq l] (p : ℕ) :
    kronPowMat (1 : Matrix l l R) p = 1 := by
  ext f g
  by_cases h : f = g
  · subst h; simp
  · rw [kronPowMat_apply, Matrix.one_apply_ne h]
    have hex : ∃ k : Fin p, f k ≠ g k := by
      by_contra hforall; push Not at hforall; exact h (funext hforall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- Commutation of matrix powers and matrix Kronecker powers: `(A^{p⊗}) ^ k = (A ^ k)^{p⊗}`. -/
theorem kronPowMat_pow {R l : Type*} [Fintype l] [DecidableEq l] [CommSemiring R]
    (A : Matrix l l R) (p k : ℕ) :
    kronPowMat A p ^ k = kronPowMat (A ^ k) p := by
  induction k with
  | zero => simp [kronPowMat_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, kronPowMat_mul]

end KronPow

/-! ### Reduced monomial vector on `Sym ι p` and its dimension -/

section MonomialVec

/-- The reduced degree-`p` monomial vector `x^p` indexed by unordered `p`-tuples `Sym ι p`. -/
def monomialVec {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) : Sym ι p → R :=
  fun s ↦ (s.1.map x).prod

/-- Definitional unfolding of `monomialVec`. -/
theorem monomialVec_def {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) :
    monomialVec x p = fun s ↦ (s.1.map x).prod := by rfl

@[simp]
theorem monomialVec_apply {R ι : Type*} [CommSemiring R] (x : ι → R) (p : ℕ) (s : Sym ι p) :
    monomialVec x p s = (s.1.map x).prod := by rfl

/-- The degree-0 reduced monomial vector is identically `1`. -/
theorem monomialVec_zero {R ι : Type*} [CommSemiring R] (x : ι → R) :
    monomialVec x 0 = 1 := by
  ext s; rw [Sym.eq_nil_of_card_zero s]; simp

/-- Cons formula for the reduced monomial vector: `(a ::ₛ s)` evaluates to `x a * x^p s`. -/
theorem monomialVec_cons {R ι : Type*} [CommSemiring R] (x : ι → R) {p : ℕ}
    (a : ι) (s : Sym ι p) :
    monomialVec x (p + 1) (a ::ₛ s) = x a * monomialVec x p s := by
  simp [Sym.coe_cons]

/-- On `Sym ι 1`, the monomial vector evaluates `Sym.oneEquiv i` to `x i`. -/
theorem monomialVec_one_apply {R ι : Type*} [CommSemiring R] (x : ι → R) (i : ι) :
    monomialVec x 1 (Sym.oneEquiv i) = x i := by
  rw [monomialVec_apply, Sym.oneEquiv_apply]; simp

/-- Bridge between `monomialVec x 1` and `x` via `(Sym.oneEquiv).symm`. -/
theorem monomialVec_one_symm {R ι : Type*} [CommSemiring R] (x : ι → R) (s : Sym ι 1) :
    monomialVec x 1 s = x (Sym.oneEquiv.symm s) := by
  simpa using monomialVec_one_apply x (Sym.oneEquiv.symm s)

/-- Dimension formula $\sigma(n, p) = \binom{n + p - 1}{p}$ for `Sym (Fin n) p`. -/
theorem card_sym_fin_eq_sigma (n p : ℕ) :
    Fintype.card (Sym (Fin n) p) = (n + p - 1).choose p := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Factorial dimension formula $\sigma(n, p) = \frac{(n + p - 1)!}{p! (n - 1)!}$ for `n > 0`. -/
theorem card_sym_fin_eq_factorial {n : ℕ} (hn : 0 < n) (p : ℕ) :
    Fintype.card (Sym (Fin n) p) = (n + p - 1)! / ((p)! * (n - 1)!) := by
  rw [card_sym_fin_eq_sigma, Nat.choose_eq_factorial_div_factorial (by omega)]
  have hsub : n + p - 1 - p = n - 1 := by omega
  rw [hsub]

/-- Quotient map sending an ordered `p`-tuple `Fin p → ι` to its underlying unordered `p`-tuple in
`Sym ι p`. -/
def toSym {ι : Type*} {p : ℕ} (f : Fin p → ι) : Sym ι p :=
  ⟨(List.ofFn f : Multiset ι), by simp⟩

/-- Definitional unfolding of `toSym`. -/
theorem toSym_def {ι : Type*} {p : ℕ} (f : Fin p → ι) :
    toSym f = ⟨(List.ofFn f : Multiset ι), by simp⟩ := by rfl

@[simp]
theorem coe_toSym {ι : Type*} {p : ℕ} (f : Fin p → ι) :
    ((toSym f : Sym ι p) : Multiset ι) = ↑(List.ofFn f) := by rfl

@[simp]
theorem toSym_zero {ι : Type*} (f : Fin 0 → ι) : toSym f = Sym.nil :=
  Sym.eq_nil_of_card_zero _

@[simp]
theorem toSym_cons {ι : Type*} {p : ℕ} (a : ι) (f : Fin p → ι) :
    toSym (Fin.cons a f) = a ::ₛ toSym f := by
  apply Sym.ext; simp [Sym.coe_cons]

/-- Evaluating `monomialVec x p` at `toSym f` recovers `kronPowVec x p f`. -/
theorem monomialVec_toSym {R ι : Type*} [CommSemiring R] (x : ι → R) {p : ℕ}
    (f : Fin p → ι) :
    monomialVec x p (toSym f) = kronPowVec x p f := by
  rw [monomialVec_apply, Sym.val_eq_coe, coe_toSym, Multiset.map_coe, Multiset.prod_coe,
    ← List.ofFn_comp', Fin.prod_ofFn, kronPowVec_apply]

/-- Every element of `Sym ι p` is realized by `toSym f` for some ordered `p`-tuple `f`. -/
theorem toSym_surjective {ι : Type*} {p : ℕ} :
    Function.Surjective (toSym : (Fin p → ι) → Sym ι p) := by
  intro s
  obtain ⟨l, hl⟩ := Quot.exists_rep s.1
  have hlen : l.length = p := by
    have hcard : Multiset.card (l : Multiset ι) = p := by
      change Multiset.card (Quot.mk _ l) = p; rw [hl]; exact s.2
    simpa [Multiset.coe_card] using hcard
  refine ⟨fun i ↦ l.get (Fin.cast hlen.symm i), ?_⟩
  apply Sym.ext
  rw [coe_toSym, ← List.ofFn_congr hlen l.get, List.ofFn_get, ← Sym.val_eq_coe, ← hl]; rfl

/-- `toSym` is invariant under right composition with permutations of `Fin p`. -/
theorem toSym_comp_perm {ι : Type*} {p : ℕ} (f : Fin p → ι) (σ : Equiv.Perm (Fin p)) :
    toSym (f ∘ σ) = toSym f :=
  Sym.ext (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm f))

private lemma exists_perm_of_toSym_eq {ι : Type*} {p : ℕ}
    {f₁ f₂ : Fin p → ι} (h : toSym f₁ = toSym f₂) :
    ∃ σ : Equiv.Perm (Fin p), f₂ = f₁ ∘ σ := by
  classical
  have hmult : (List.ofFn f₁ : Multiset ι) = (List.ofFn f₂ : Multiset ι) := by
    simpa [coe_toSym] using congrArg (fun s : Sym ι p ↦ (s : Multiset ι)) h
  have hcard : ∀ x : ι,
      Fintype.card { k : Fin p // f₂ k = x } = Fintype.card { k : Fin p // f₁ k = x } := by
    intro x
    have hc := congrArg (Multiset.count x) hmult
    have hcount : ∀ f : Fin p → ι,
        Multiset.count x (List.ofFn f : Multiset ι) = Fintype.card { k : Fin p // f k = x } := by
      intro f; rw [Multiset.coe_count, List.count_ofFn]; simp [Fintype.card_subtype]
    rw [hcount f₁, hcount f₂] at hc; exact hc.symm
  let σ : Equiv.Perm (Fin p) :=
    Equiv.ofFiberEquiv (fun x ↦ Fintype.equivOfCardEq (hcard x))
  refine ⟨σ, funext fun k ↦ ?_⟩
  exact (Equiv.ofFiberEquiv_map (fun x ↦ Fintype.equivOfCardEq (hcard x)) k).symm

end MonomialVec

/-! ### Compression, expansion, step, and braiding matrices -/

section CompressionExpansion

/-- Noncomputable choice of an ordered representative `Fin p → ι` for each element of `Sym ι p`. -/
noncomputable def repSym (ι : Type*) (p : ℕ) (s : Sym ι p) : Fin p → ι :=
  (toSym_surjective s).choose

/-- Every chosen representative `repSym ι p s` maps back to `s` under `toSym`. -/
@[simp]
theorem toSym_repSym (ι : Type*) (p : ℕ) (s : Sym ι p) : toSym (repSym ι p s) = s :=
  (toSym_surjective s).choose_spec

/-- Expansion matrix `M_e` lifting the reduced monomial vector `x^p` to the full Kronecker
power `x^{p⊗}` (`M_e *ᵥ x^p = x^{p⊗}`). -/
def expandMat (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ) :
    Matrix (Fin p → ι) (Sym ι p) R :=
  Matrix.of fun f s ↦ if toSym f = s then 1 else 0

/-- Definitional unfolding of `expandMat`. -/
theorem expandMat_def (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ) :
    expandMat ι R p = Matrix.of fun f s ↦ if toSym f = s then 1 else 0 := by rfl

@[simp]
theorem expandMat_apply (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ)
    (f : Fin p → ι) (s : Sym ι p) :
    expandMat ι R p f s = if toSym f = s then 1 else 0 := by rfl

/-- Compression matrix `M_c` projecting the full Kronecker power `x^{p⊗}` onto the reduced
monomial vector `x^p` (`M_c *ᵥ x^{p⊗} = x^p`). -/
noncomputable def compressMat (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ) :
    Matrix (Sym ι p) (Fin p → ι) R :=
  Matrix.of fun s f ↦ if f = repSym ι p s then 1 else 0

/-- Definitional unfolding of `compressMat`. -/
theorem compressMat_def (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ) :
    compressMat ι R p = Matrix.of fun s f ↦ if f = repSym ι p s then 1 else 0 := by rfl

@[simp]
theorem compressMat_apply (ι R : Type*) [CommSemiring R] [DecidableEq ι] (p : ℕ)
    (s : Sym ι p) (f : Fin p → ι) :
    compressMat ι R p s f = if f = repSym ι p s then 1 else 0 := by rfl

/-- `expandMat` reconstructs the full Kronecker power `x^{p⊗}` from `x^p`:
`M_e *ᵥ x^p = x^{p⊗}`. -/
theorem expandMat_mulVec_monomialVec {ι R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) (p : ℕ) :
    expandMat ι R p *ᵥ monomialVec x p = kronPowVec x p := by
  ext f
  simp only [Matrix.mulVec, dotProduct, expandMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact monomialVec_toSym x f

/-- `compressMat` extracts the reduced monomial vector `x^p` from `x^{p⊗}`:
`M_c *ᵥ x^{p⊗} = x^p`. -/
theorem compressMat_mulVec_kronPowVec {ι R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (x : ι → R) (p : ℕ) :
    compressMat ι R p *ᵥ kronPowVec x p = monomialVec x p := by
  ext s
  simp only [Matrix.mulVec, dotProduct, compressMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← monomialVec_toSym, toSym_repSym]

/-- `compressMat` is a left inverse of `expandMat`: `M_c * M_e = I`. -/
theorem compressMat_mul_expandMat (ι R : Type*) [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (p : ℕ) :
    compressMat ι R p * expandMat ι R p = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (repSym ι p s₁)]
  · simp [Matrix.one_apply]
  · intro f _ hf; simp [hf]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma compressMat_mul_apply {ι κ R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (p : ℕ) (M : Matrix (Fin p → ι) κ R) (s : Sym ι p) (t : κ) :
    (compressMat ι R p * M) s t = M (repSym ι p s) t := by
  simp [Matrix.mul_apply]

private lemma expandMat_mul_apply {ι κ R : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (p : ℕ) (N : Matrix (Sym ι p) κ R) (f : Fin p → ι) (t : κ) :
    (expandMat ι R p * N) f t = N (toSym f) t := by
  simp [Matrix.mul_apply]

/-- One-step expansion matrix relating `x ⊗ x^j` to `x^{j+1}`. -/
def stepExpandMat (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ) :
    Matrix (ι × Sym ι j) (Sym ι (j + 1)) R :=
  Matrix.of fun p s ↦ if p.1 ::ₛ p.2 = s then 1 else 0

/-- Definitional unfolding of `stepExpandMat`. -/
theorem stepExpandMat_def (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ) :
    stepExpandMat ι R j = Matrix.of fun p s ↦ if p.1 ::ₛ p.2 = s then 1 else 0 := by rfl

@[simp]
theorem stepExpandMat_apply (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ)
    (p : ι × Sym ι j) (s : Sym ι (j + 1)) :
    stepExpandMat ι R j p s = if p.1 ::ₛ p.2 = s then 1 else 0 := by rfl

/-- Noncomputable choice of `(a, s') : ι × Sym ι j` such that `a ::ₛ s' = s`. -/
noncomputable def stepRepSym (ι : Type*) (j : ℕ) (s : Sym ι (j + 1)) : ι × Sym ι j :=
  let h := Sym.exists_eq_cons_of_succ s
  (h.choose, h.choose_spec.choose)

/-- `stepRepSym ι j s` reconstructs `s` under `Sym.cons`. -/
@[simp]
theorem stepRepSym_cons (ι : Type*) (j : ℕ) (s : Sym ι (j + 1)) :
    (stepRepSym ι j s).1 ::ₛ (stepRepSym ι j s).2 = s :=
  (Sym.exists_eq_cons_of_succ s).choose_spec.choose_spec.symm

/-- One-step compression matrix mapping `x ⊗ x^j` to `x^{j+1}`. -/
noncomputable def stepCompressMat (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ) :
    Matrix (Sym ι (j + 1)) (ι × Sym ι j) R :=
  Matrix.of fun s p ↦ if p = stepRepSym ι j s then 1 else 0

/-- Definitional unfolding of `stepCompressMat`. -/
theorem stepCompressMat_def (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ) :
    stepCompressMat ι R j = Matrix.of fun s p ↦ if p = stepRepSym ι j s then 1 else 0 := by rfl

@[simp]
theorem stepCompressMat_apply (ι R : Type*) [CommSemiring R] [DecidableEq ι] (j : ℕ)
    (s : Sym ι (j + 1)) (p : ι × Sym ι j) :
    stepCompressMat ι R j s p = if p = stepRepSym ι j s then 1 else 0 := by rfl

/-- `stepCompressMat` is a left inverse of `stepExpandMat`. -/
theorem stepCompressMat_mul_stepExpandMat (ι R : Type*) [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (j : ℕ) :
    stepCompressMat ι R j * stepExpandMat ι R j = 1 := by
  ext s₁ s₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (stepRepSym ι j s₁)]
  · simp [Matrix.one_apply]
  · intro p _ hp; simp [hp]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `stepExpandMat` lifts `x^{j+1}` to `x ⊗ x^j`. -/
theorem stepExpandMat_mulVec_monomialVec {ι R : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (x : ι → R) (j : ℕ) :
    stepExpandMat ι R j *ᵥ monomialVec x (j + 1) = kronVec x (monomialVec x j) := by
  ext ⟨a, s⟩
  simp only [Matrix.mulVec, dotProduct, stepExpandMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, kronVec_apply]
  exact monomialVec_cons x a s

/-- `stepCompressMat` compresses `x ⊗ x^j` into `x^{j+1}`. -/
theorem stepCompressMat_mulVec_kronVec {ι R : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (x : ι → R) (j : ℕ) :
    stepCompressMat ι R j *ᵥ kronVec x (monomialVec x j) = monomialVec x (j + 1) := by
  ext s
  simp only [Matrix.mulVec, dotProduct, stepCompressMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kronVec_apply]
  rw [← monomialVec_cons, stepRepSym_cons]

/-- Coordinate-braiding permutation matrix mapping `(β × (α × γ))` to `(α × (β × γ))`. -/
def commKronMat (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] :
    Matrix (α × (β × γ)) (β × (α × γ)) R :=
  Matrix.of fun p q ↦ if q = (p.2.1, (p.1, p.2.2)) then 1 else 0

/-- Definitional unfolding of `commKronMat`. -/
theorem commKronMat_def (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] :
    commKronMat α β γ R =
      Matrix.of fun p q ↦ if q = (p.2.1, (p.1, p.2.2)) then 1 else 0 := by rfl

@[simp]
theorem commKronMat_apply (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (p : α × (β × γ)) (q : β × (α × γ)) :
    commKronMat α β γ R p q = if q = (p.2.1, (p.1, p.2.2)) then 1 else 0 := by rfl

/-- `commKronMat` swaps the leading two factors of a nested Kronecker product:
`commKronMat *ᵥ (u ⊗ (v ⊗ w)) = v ⊗ (u ⊗ w)`. -/
theorem commKronMat_mulVec {α β γ R : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : β → R) (v : α → R) (w : γ → R) :
    commKronMat α β γ R *ᵥ kronVec u (kronVec v w) = kronVec v (kronVec u w) := by
  ext ⟨a, b, c⟩
  simp only [Matrix.mulVec, dotProduct, commKronMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, kronVec_apply]
  ring

/-- `commKronMat` is involutive under matrix multiplication. -/
theorem commKronMat_mul_commKronMat (α β γ R : Type*) [CommSemiring R] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    commKronMat α β γ R * commKronMat β α γ R = 1 := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (b₁, (a₁, c₁))]
  · simp [Matrix.one_apply, eq_comm]
  · intro q _ hq; simp [hq]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Reassociation matrix mapping `α × (β × γ)` to `(α × β) × γ`. -/
def assocKronMat (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] :
    Matrix ((α × β) × γ) (α × (β × γ)) R :=
  Matrix.of fun p q ↦ if q = (p.1.1, (p.1.2, p.2)) then 1 else 0

/-- Definitional unfolding of `assocKronMat`. -/
theorem assocKronMat_def (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] :
    assocKronMat α β γ R =
      Matrix.of fun p q ↦ if q = (p.1.1, (p.1.2, p.2)) then 1 else 0 := by rfl

@[simp]
theorem assocKronMat_apply (α β γ R : Type*) [CommSemiring R] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (p : (α × β) × γ) (q : α × (β × γ)) :
    assocKronMat α β γ R p q = if q = (p.1.1, (p.1.2, p.2)) then 1 else 0 := by rfl

/-- `assocKronMat` reassociates nested Kronecker products:
`assocKronMat *ᵥ (u ⊗ (v ⊗ w)) = (u ⊗ v) ⊗ w`. -/
theorem assocKronMat_mulVec {α β γ R : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α → R) (v : β → R) (w : γ → R) :
    assocKronMat α β γ R *ᵥ kronVec u (kronVec v w) = kronVec (kronVec u v) w := by
  ext ⟨⟨a, b⟩, c⟩
  simp [Matrix.mulVec, dotProduct, mul_assoc]

end CompressionExpansion

/-! ### Induced symmetric matrix power, Schur stability, and dimension checks -/

section SymPowerMat

/-- The induced degree-`p` matrix power `M_c * A^{p⊗} * M_e` acting on reduced monomial vectors
over `Sym ι p`. -/
noncomputable def symPowerMat {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p : ℕ) : Matrix (Sym ι p) (Sym ι p) R :=
  compressMat ι R p * kronPowMat A p * expandMat ι R p

/-- Definitional unfolding of `symPowerMat`. -/
theorem symPowerMat_def {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p : ℕ) :
    symPowerMat A p = compressMat ι R p * kronPowMat A p * expandMat ι R p := by rfl

@[simp]
theorem symPowerMat_apply {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p : ℕ) (s₁ s₂ : Sym ι p) :
    symPowerMat A p s₁ s₂ = (compressMat ι R p * kronPowMat A p * expandMat ι R p) s₁ s₂ := by rfl

/-- Action of `symPowerMat A p` on the reduced monomial vector:
`(symPowerMat A p) *ᵥ x^p = (A *ᵥ x)^p`. -/
theorem symPowerMat_mulVec_monomialVec {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (x : ι → R) (p : ℕ) :
    symPowerMat A p *ᵥ monomialVec x p = monomialVec (A *ᵥ x) p := by
  rw [symPowerMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    expandMat_mulVec_monomialVec, kronPowMat_mulVec_kronPowVec, compressMat_mulVec_kronPowVec]

private lemma kronPowMat_mul_expandMat_congr {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι R) (p : ℕ) {f₁ f₂ : Fin p → ι}
    (hf : toSym f₁ = toSym f₂) (s : Sym ι p) :
    (kronPowMat B p * expandMat ι R p) f₁ s = (kronPowMat B p * expandMat ι R p) f₂ s := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_toSym_eq hf
  simp only [Matrix.mul_apply, kronPowMat_apply, expandMat_apply]
  let e : (Fin p → ι) ≃ (Fin p → ι) :=
    { toFun := fun g ↦ g ∘ σ
      invFun := fun g ↦ g ∘ σ.symm
      left_inv := fun g ↦ funext fun k ↦ by simp
      right_inv := fun g ↦ funext fun k ↦ by simp }
  refine Fintype.sum_equiv e _ _ fun g ↦ ?_
  have hsym : toSym (e g) = toSym g := toSym_comp_perm g σ
  have hprod : (∏ k : Fin p, B (f₁ k) (g k)) =
      ∏ k : Fin p, B ((f₁ ∘ σ) k) (e g k) :=
    (Fintype.prod_equiv σ (fun k ↦ B ((f₁ ∘ σ) k) (e g k))
      (fun k ↦ B (f₁ k) (g k)) fun _ ↦ rfl).symm
  rw [hsym, hprod]

/-- Multiplicativity of the induced symmetric matrix power:
`symPowerMat A p * symPowerMat B p = symPowerMat (A * B) p`. -/
theorem symPowerMat_mul {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι R) (p : ℕ) :
    symPowerMat A p * symPowerMat B p = symPowerMat (A * B) p := by
  have hproj : expandMat ι R p * (compressMat ι R p * (kronPowMat B p * expandMat ι R p)) =
      kronPowMat B p * expandMat ι R p := by
    ext f s
    rw [expandMat_mul_apply, compressMat_mul_apply]
    exact kronPowMat_mul_expandMat_congr B p (toSym_repSym ι p (toSym f)) s
  calc
    symPowerMat A p * symPowerMat B p
        = compressMat ι R p * kronPowMat A p *
            (expandMat ι R p * (compressMat ι R p * (kronPowMat B p * expandMat ι R p))) := by
          simp only [symPowerMat_def, Matrix.mul_assoc]
    _ = compressMat ι R p * kronPowMat A p * (kronPowMat B p * expandMat ι R p) := by
          rw [hproj]
    _ = compressMat ι R p * (kronPowMat A p * kronPowMat B p) * expandMat ι R p := by
          simp only [Matrix.mul_assoc]
    _ = symPowerMat (A * B) p := by
          rw [kronPowMat_mul, symPowerMat_def]

/-- The induced symmetric matrix power of the identity matrix is the identity matrix. -/
theorem symPowerMat_one {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] (p : ℕ) :
    symPowerMat (1 : Matrix ι ι R) p = 1 := by
  rw [symPowerMat_def, kronPowMat_one, Matrix.mul_one, compressMat_mul_expandMat]

/-- Powers commute with `symPowerMat`: `(symPowerMat A p) ^ k = symPowerMat (A ^ k) p`. -/
theorem symPowerMat_pow {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (p k : ℕ) :
    symPowerMat A p ^ k = symPowerMat (A ^ k) p := by
  induction k with
  | zero => simp [symPowerMat_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, symPowerMat_mul]

private lemma tendsto_matrix_iff {α m n R : Type*} [TopologicalSpace R]
    {l : Filter α} {f : α → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma symPowerMat_isSchurStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) {p : ℕ} (hp : 0 < p) :
    (symPowerMat A p).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at hA ⊢
  have hkron : Tendsto (fun k : ℕ ↦ kronPowMat (A ^ k) p) atTop (𝓝 0) := by
    rw [tendsto_matrix_iff]
    intro f g
    have hentry : ∀ j : Fin p, Tendsto (fun k : ℕ ↦ (A ^ k) (f j) (g j)) atTop (𝓝 0) :=
      fun j ↦ tendsto_matrix_iff.mp hA (f j) (g j)
    have hprod : Tendsto (fun k : ℕ ↦ ∏ j : Fin p, (A ^ k) (f j) (g j)) atTop
        (𝓝 (∏ _j : Fin p, (0 : ℝ))) :=
      tendsto_finsetProd Finset.univ fun j _ ↦ hentry j
    have hzero : (∏ _j : Fin p, (0 : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hp⟩) rfl
    simpa [kronPowMat_apply, hzero] using hprod
  have hcont : Continuous fun M : Matrix (Fin p → ι) (Fin p → ι) ℝ ↦
      compressMat ι ℝ p * M * expandMat ι ℝ p :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hlim : Tendsto
      (fun k : ℕ ↦ compressMat ι ℝ p * kronPowMat (A ^ k) p * expandMat ι ℝ p)
      atTop (𝓝 (compressMat ι ℝ p * (0 : Matrix (Fin p → ι) (Fin p → ι) ℝ) * expandMat ι ℝ p)) :=
    (hcont.tendsto 0).comp hkron
  have hpow : (fun k : ℕ ↦ symPowerMat A p ^ k) =
      fun k : ℕ ↦ compressMat ι ℝ p * kronPowMat (A ^ k) p * expandMat ι ℝ p :=
    funext fun k ↦ by rw [symPowerMat_pow, symPowerMat_def]
  rw [hpow]
  simpa [Matrix.mul_zero, Matrix.zero_mul] using hlim

/-- The induced degree-`p` symmetric power of a Schur-stable matrix is Schur stable whenever
`0 < p`. (Note that for `p = 0`, `symPowerMat A 0` is the `1 × 1` identity matrix, which is not
Schur stable.) -/
theorem IsSchurStable.symPowerMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSchurStable) {p : ℕ} (hp : 0 < p) :
    (symPowerMat A p).IsSchurStable :=
  symPowerMat_isSchurStable hA hp

/-- Dimension-mismatch witness for `(n, p) = (2, 3)`: `2 ^ 3 ≠ 3 * 2`. -/
theorem card_kronPowIdx_two_three :
    Fintype.card (Fin 3 → Fin 2) ≠ 3 * 2 := by
  decide

/-- Dimension-mismatch witness for `(n, p) = (3, 2)`: `3 ^ 2 ≠ 2 * 3`. -/
theorem card_kronPowIdx_three_two :
    Fintype.card (Fin 2 → Fin 3) ≠ 2 * 3 := by
  decide

end SymPowerMat

end Papers.arxiv_2211_06310
