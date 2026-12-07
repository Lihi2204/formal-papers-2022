module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Arreche, Yi Zhang, "Mahler
   discrete residues and summability for rational functions", arXiv:2202.09805 (v5),
   https://arxiv.org/abs/2202.09805, DOI: https://doi.org/10.1145/3476446.3536186. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.CompatibleRootsOfUnity.Basic

/-!
# Mahler Operators, Compatible Roots of Unity, and Laurent Polynomials

Paper-level re-exports and local aliases in `Papers.arxiv_2202_09805` for the general textbook
foundations formalized in `PaperLib.Algebra.Polynomial.CompatibleRootsOfUnity.Basic`: compatible
systems of `p`-power roots of unity `ζ_{p^n}` over an algebraically closed field `K` of
characteristic zero (`p ≥ 2`), the Mahler endomorphism `σ(f(x)) = f(x^p)` on `RatFunc K`, the
Mahler difference operator `Δ = σ - id`, Mahler summability, and the canonical embedding of
`LaurentPolynomial K` into `RatFunc K`.

## Main declarations

* `CompatibleRootsOfUnity`, `isPrimitiveRoot_of_pow_eq_primitiveRoot`: a sequence `(ζ n)_{n ≥ 0}` of
  primitive `p^n`-th roots of unity satisfying `ζ n ^ (p ^ l) = ζ (n - l)` for `l ≤ n`.
* `canonicalRoot`: a canonical choice of compatible `p`-power roots of unity in `K`.
* `expand_nonZeroDivisors_le`, `mahlerOp`: the `K`-algebra endomorphism
  `σ : RatFunc K →ₐ[K] RatFunc K` sending `X` to `X ^ p`.
* `mahlerDelta`: the `K`-linear difference operator `Δ = σ - id` on `RatFunc K`.
* `IsMahlerSummable`: predicate asserting `f = mahlerDelta p g` for some `g : RatFunc K`.
* `laurentToRatFunc`: canonical `K`-algebra embedding `LaurentPolynomial K →ₐ[K] RatFunc K`.
* `laurentMahlerOp`: the `K`-algebra endomorphism `T n ↦ T (n * p)` on `LaurentPolynomial K`.

## Source correspondence

* Standing conventions (`arXiv:2202.09805v5`, Section 2, `sec:preliminaries`):
  `CompatibleRootsOfUnity`, `canonicalRoot`.
* Definition `defn:basic`: `mahlerOp`, `mahlerDelta`, `IsMahlerSummable`.
-/

public section

namespace Papers.arxiv_2202_09805

open Polynomial RatFunc LaurentPolynomial

section RootsOfUnity

variable (K : Type*) [Field K] (p : ℕ)

/-- A compatible system of `p`-power roots of unity `(ζ_{p^n})_{n ≥ 0}` in `K`, where each
`ζ n` has primitive order `p ^ n` and `(ζ n) ^ (p ^ l) = ζ (n - l)` for `l ≤ n`. -/
abbrev CompatibleRootsOfUnity := Polynomial.CompatibleRootsOfUnity K p

variable {K p}

/-- Each root in a compatible system is nonzero when `1 ≤ p`. -/
lemma CompatibleRootsOfUnity.root_ne_zero (sys : CompatibleRootsOfUnity K p) (hp : 1 ≤ p)
    (n : ℕ) : sys.root n ≠ 0 :=
  Polynomial.CompatibleRootsOfUnity.root_ne_zero sys hp n

/-- Each root in a compatible system as a unit of `K`. -/
noncomputable abbrev CompatibleRootsOfUnity.rootUnit (sys : CompatibleRootsOfUnity K p)
    (hp : 1 ≤ p) (n : ℕ) : Kˣ :=
  Polynomial.CompatibleRootsOfUnity.rootUnit sys hp n

@[simp]
lemma CompatibleRootsOfUnity.coe_rootUnit (sys : CompatibleRootsOfUnity K p)
    (hp : 1 ≤ p) (n : ℕ) : ((sys.rootUnit hp n : Kˣ) : K) = sys.root n :=
  rfl

/-- Raising `sys.root (n + 1)` to the `p`-th power yields `sys.root n`. -/
lemma CompatibleRootsOfUnity.root_succ_pow (sys : CompatibleRootsOfUnity K p) (n : ℕ) :
    (sys.root (n + 1)) ^ p = sys.root n :=
  Polynomial.CompatibleRootsOfUnity.root_succ_pow sys n

/-- Raising `sys.root n` to `p ^ n` gives `1`. -/
lemma CompatibleRootsOfUnity.root_pow_prime_pow_self (sys : CompatibleRootsOfUnity K p) (n : ℕ) :
    (sys.root n) ^ (p ^ n) = 1 :=
  Polynomial.CompatibleRootsOfUnity.root_pow_prime_pow_self sys n

/-- For `n ≥ 1` and `2 ≤ p`, any `p`-th root of a primitive `p ^ n`-th root of unity is a
primitive `p ^ (n + 1)`-th root of unity. -/
lemma isPrimitiveRoot_of_pow_eq_primitiveRoot {n : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    {ζ ξ : K} (hζ : IsPrimitiveRoot ζ (p ^ n)) (hξ : ξ ^ p = ζ) :
    IsPrimitiveRoot ξ (p ^ (n + 1)) :=
  Polynomial.isPrimitiveRoot_of_pow_eq_primitiveRoot hn hp hζ hξ

section AlgClosed

variable (K p) [CharZero K] [IsAlgClosed K]

/-- Existence of a compatible system of `p`-power roots of unity in an algebraically closed
field `K` of characteristic zero for `2 ≤ p`. -/
theorem exists_compatibleRootsOfUnity (hp : 2 ≤ p) : Nonempty (CompatibleRootsOfUnity K p) :=
  Polynomial.exists_compatibleRootsOfUnity K p hp

/-- A canonical compatible system of `p`-power roots of unity in `K`. -/
noncomputable abbrev canonicalCompatibleRoots (hp : 2 ≤ p) : CompatibleRootsOfUnity K p :=
  Polynomial.canonicalCompatibleRoots K p hp

/-- The canonical primitive `p ^ n`-th root of unity `ζ_{p^n}` in `K`. -/
noncomputable abbrev canonicalRoot (hp : 2 ≤ p) (n : ℕ) : K :=
  Polynomial.canonicalRoot K p hp n

/-- `canonicalRoot K p hp n` is a primitive `p ^ n`-th root of unity. -/
lemma isPrimitiveRoot_canonicalRoot (hp : 2 ≤ p) (n : ℕ) :
    IsPrimitiveRoot (canonicalRoot K p hp n) (p ^ n) :=
  Polynomial.isPrimitiveRoot_canonicalRoot K p hp n

/-- Compatibility `(canonicalRoot K p hp n) ^ (p ^ l) = canonicalRoot K p hp (n - l)` for
`l ≤ n`. -/
lemma canonicalRoot_pow_prime_pow (hp : 2 ≤ p) {l n : ℕ} (hln : l ≤ n) :
    (canonicalRoot K p hp n) ^ (p ^ l) = canonicalRoot K p hp (n - l) :=
  Polynomial.canonicalRoot_pow_prime_pow K p hp hln

end AlgClosed

end RootsOfUnity

section MahlerOperators

variable {K : Type*} [Field K] (p : ℕ)

/-- Expanding a nonzero polynomial by `p ≥ 1` preserves `nonZeroDivisors K[X]`. -/
lemma expand_nonZeroDivisors_le (hp : 1 ≤ p) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors K[X]).comap (Polynomial.expand K p) :=
  Polynomial.expand_nonZeroDivisors_le p hp

/-- The Mahler operator `σ : K(x) →ₐ[K] K(x)` defined by `σ(f(x)) = f(x^p)`. -/
noncomputable abbrev mahlerOp (hp : 1 ≤ p) : RatFunc K →ₐ[K] RatFunc K :=
  Polynomial.mahlerOp p hp

lemma mahlerOp_X (hp : 1 ≤ p) : mahlerOp p hp (RatFunc.X : RatFunc K) = RatFunc.X ^ p :=
  Polynomial.mahlerOp_X p hp

lemma mahlerOp_C (hp : 1 ≤ p) (c : K) : mahlerOp p hp (RatFunc.C c) = RatFunc.C c :=
  Polynomial.mahlerOp_C p hp c

lemma mahlerOp_algebraMap_polynomial (hp : 1 ≤ p) (q : K[X]) :
    mahlerOp p hp (algebraMap K[X] (RatFunc K) q) =
      algebraMap K[X] (RatFunc K) (Polynomial.expand K p q) :=
  Polynomial.mahlerOp_algebraMap_polynomial p hp q

lemma mahlerOp_injective (hp : 1 ≤ p) : Function.Injective (mahlerOp (K := K) p hp) :=
  Polynomial.mahlerOp_injective p hp

/-- The Mahler difference operator `Δ = σ - id : K(x) →ₗ[K] K(x)` given by
`Δ(f)(x) = f(x^p) - f(x)`. -/
noncomputable abbrev mahlerDelta (hp : 1 ≤ p) : RatFunc K →ₗ[K] RatFunc K :=
  Polynomial.mahlerDelta p hp

@[simp]
lemma mahlerDelta_apply (hp : 1 ≤ p) (f : RatFunc K) :
    mahlerDelta p hp f = mahlerOp p hp f - f :=
  rfl

/-- A rational function `f ∈ K(x)` is *Mahler summable* if `f = Δ(g)` for some `g ∈ K(x)`. -/
abbrev IsMahlerSummable (hp : 1 ≤ p) (f : RatFunc K) : Prop :=
  Polynomial.IsMahlerSummable p hp f

lemma isMahlerSummable_iff_mem_range (hp : 1 ≤ p) (f : RatFunc K) :
    IsMahlerSummable p hp f ↔ f ∈ LinearMap.range (mahlerDelta p hp) :=
  Iff.rfl

lemma isMahlerSummable_zero (hp : 1 ≤ p) : IsMahlerSummable p hp (0 : RatFunc K) :=
  Polynomial.isMahlerSummable_zero p hp

lemma IsMahlerSummable.add (hp : 1 ≤ p) {f g : RatFunc K}
    (hf : IsMahlerSummable p hp f) (hg : IsMahlerSummable p hp g) :
    IsMahlerSummable p hp (f + g) :=
  Polynomial.IsMahlerSummable.add p hp hf hg

lemma IsMahlerSummable.sub (hp : 1 ≤ p) {f g : RatFunc K}
    (hf : IsMahlerSummable p hp f) (hg : IsMahlerSummable p hp g) :
    IsMahlerSummable p hp (f - g) :=
  Polynomial.IsMahlerSummable.sub p hp hf hg

lemma IsMahlerSummable.smul (hp : 1 ≤ p) (c : K) {f : RatFunc K}
    (hf : IsMahlerSummable p hp f) :
    IsMahlerSummable p hp (c • f) :=
  Polynomial.IsMahlerSummable.smul p hp c hf

lemma IsMahlerSummable.mahlerOp (hp : 1 ≤ p) {f : RatFunc K}
    (hf : IsMahlerSummable p hp f) :
    IsMahlerSummable p hp (Papers.arxiv_2202_09805.mahlerOp p hp f) :=
  Polynomial.IsMahlerSummable.mahlerOp p hp hf

end MahlerOperators

section LaurentEmbedding

variable {K : Type*} [Field K]

/-- The invertible indeterminate `X` as a unit in `RatFunc K`. -/
noncomputable abbrev ratFuncXUnit : (RatFunc K)ˣ :=
  Polynomial.ratFuncXUnit

@[simp]
lemma coe_ratFuncXUnit : ((ratFuncXUnit : (RatFunc K)ˣ) : RatFunc K) = RatFunc.X :=
  rfl

/-- Canonical `K`-algebra embedding `K[x, x⁻¹] →ₐ[K] K(x)` sending `C r ↦ RatFunc.C r` and
`T n ↦ RatFunc.X ^ n`. -/
noncomputable abbrev laurentToRatFunc : LaurentPolynomial K →ₐ[K] RatFunc K :=
  Polynomial.laurentToRatFunc

lemma laurentToRatFunc_C (r : K) :
    laurentToRatFunc (LaurentPolynomial.C r) = RatFunc.C r :=
  Polynomial.laurentToRatFunc_C r

lemma laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T n) = (RatFunc.X : RatFunc K) ^ n :=
  Polynomial.laurentToRatFunc_T n

lemma laurentToRatFunc_toLaurent (q : K[X]) :
    laurentToRatFunc (Polynomial.toLaurent q) = algebraMap K[X] (RatFunc K) q :=
  Polynomial.laurentToRatFunc_toLaurent q

lemma laurentToRatFunc_injective : Function.Injective (laurentToRatFunc (K := K)) :=
  Polynomial.laurentToRatFunc_injective

/-- The Mahler operator on Laurent polynomials `σ_L : K[x, x⁻¹] →ₐ[K] K[x, x⁻¹]` sending
`T n` to `T (n * p)`. -/
noncomputable abbrev laurentMahlerOp (p : ℕ) : LaurentPolynomial K →ₐ[K] LaurentPolynomial K :=
  Polynomial.laurentMahlerOp p

lemma laurentMahlerOp_C (p : ℕ) (r : K) :
    laurentMahlerOp p (LaurentPolynomial.C r) = LaurentPolynomial.C r :=
  Polynomial.laurentMahlerOp_C p r

lemma laurentMahlerOp_T (p : ℕ) (n : ℤ) :
    laurentMahlerOp (K := K) p (LaurentPolynomial.T n) = LaurentPolynomial.T (n * (p : ℤ)) :=
  Polynomial.laurentMahlerOp_T p n

lemma laurentMahlerOp_coeff_mul (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) (n : ℤ) :
    (laurentMahlerOp p f).coeff (n * (p : ℤ)) = f.coeff n :=
  Polynomial.laurentMahlerOp_coeff_mul p hp f n

lemma laurentMahlerOp_coeff (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) (m : ℤ) :
    (laurentMahlerOp p f).coeff m = if (p : ℤ) ∣ m then f.coeff (m / (p : ℤ)) else 0 :=
  Polynomial.laurentMahlerOp_coeff p hp f m

lemma laurentMahlerOp_injective (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (laurentMahlerOp (K := K) p) :=
  Polynomial.laurentMahlerOp_injective p hp

/-- The Mahler difference operator `Δ_L = σ_L - id` on `LaurentPolynomial K`. -/
noncomputable abbrev laurentMahlerDelta (p : ℕ) :
    LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
  Polynomial.laurentMahlerDelta p

@[simp]
lemma laurentMahlerDelta_apply (p : ℕ) (f : LaurentPolynomial K) :
    laurentMahlerDelta p f = laurentMahlerOp p f - f :=
  rfl

/-- `laurentToRatFunc` intertwines `laurentMahlerOp` and `mahlerOp`. -/
lemma laurentToRatFunc_laurentMahlerOp (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) :
    laurentToRatFunc (laurentMahlerOp p f) = mahlerOp p hp (laurentToRatFunc f) :=
  Polynomial.laurentToRatFunc_laurentMahlerOp p hp f

/-- `laurentToRatFunc` intertwines `laurentMahlerDelta` and `mahlerDelta`. -/
lemma laurentToRatFunc_laurentMahlerDelta (p : ℕ) (hp : 1 ≤ p) (f : LaurentPolynomial K) :
    laurentToRatFunc (laurentMahlerDelta p f) = mahlerDelta p hp (laurentToRatFunc f) :=
  Polynomial.laurentToRatFunc_laurentMahlerDelta p hp f

end LaurentEmbedding

attribute [nolint defsWithUnderscore]
  CompatibleRootsOfUnity CompatibleRootsOfUnity.rootUnit canonicalCompatibleRoots canonicalRoot
  mahlerOp mahlerDelta IsMahlerSummable ratFuncXUnit laurentToRatFunc laurentMahlerOp
  laurentMahlerDelta

end Papers.arxiv_2202_09805
