module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Suetin, "On Some Algebraic
   Properties of Hermite--Pad\'e Polynomials", arXiv:2202.11809 (v1),
   https://arxiv.org/abs/2202.11809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Formal Series at Infinity, Big-O Calculus, and Hermite--Padé Normality

Core algebraic infrastructure for formal power series in nonnegative powers of $1/z$ (modeled as
`K⟦X⟧` in the local parameter $\zeta = 1/z$), polynomial embeddings into Laurent series
`LaurentSeries K` at $z = \infty$ (`zInfty`, `polyAtInfty`), asymptotic decay `IsBigOInfty`,
Type I and Type II Hermite--Padé multi-index normality (`IsTypeINormal`, `IsTypeIINormal`,
`IsGeneralPosition`), finite-dimensional kernel existence, and Type I / Type II duality bridges.

## Main declarations

* `Papers.«arxiv-2202.11809».zInfty`, `Papers.«arxiv-2202.11809».polyAtInfty`: embedding
  polynomials in $z$ into Laurent series in $\zeta = 1/z$, together with the reversal identity
  `polyAtInfty_eq_single_mul_reflect`.
* `Papers.«arxiv-2202.11809».IsBigOInfty`: formal $O(z^{-M})$ predicate at $z = \infty$, with
  algebraic closure lemmas and `eq_C_of_polyAtInfty_isBigOInfty_zero`.
* `Papers.«arxiv-2202.11809».IsTypeINormal`, `Papers.«arxiv-2202.11809».IsGeneralPosition`,
  `Papers.«arxiv-2202.11809».IsTypeIINormal`: canonical Hermite--Padé multi-index normality
  predicates and duality bridges (`isTypeIINormal_of_isTypeINormal_const`,
  `eq_zero_of_typeII_drop_of_isTypeINormal`).

## Source correspondence

`main.tex` (`arXiv:2202.11809v1`):
* Section 1--3 setup (`main.tex:225-260`, `main.tex:305-325`): formal series in nonnegative
  powers of $1/z$ (`PowerSeries K`), $O(z^{-M})$ asymptotic calculus (`IsBigOInfty`), and
  normality of multi-indices (`IsTypeINormal`, `IsTypeIINormal`, `IsGeneralPosition`).
-/

public section

namespace Papers.arxiv_2202_11809

open scoped PowerSeries Polynomial Matrix

/-! ### 1. Polynomials and formal series at infinity -/

section PolyAtInfty

/-- The variable $z = \zeta^{-1}$ inside `LaurentSeries R`, where `HahnSeries.single 1 1`
represents $\zeta = 1/z$. -/
noncomputable def zInfty (R : Type*) [Semiring R] : LaurentSeries R :=
  HahnSeries.single (-1 : ℤ) 1

theorem zInfty_def (R : Type*) [Semiring R] :
    zInfty R = HahnSeries.single (-1 : ℤ) 1 := by rfl

@[simp, grind =]
theorem zInfty_pow (R : Type*) [Semiring R] (n : ℕ) :
    (zInfty R) ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp [zInfty_def]
  | succ n ih =>
    rw [pow_succ, ih, zInfty_def, HahnSeries.single_mul_single, one_mul]
    congr 1
    rw [Int.natCast_add, Int.natCast_one, neg_add]

/-- Right inverse relation `zInfty R * X = 1` between $z = \zeta^{-1}$ and $\zeta$ in
`LaurentSeries R`. -/
theorem zInfty_mul_powerSeries_X (R : Type*) [Semiring R] :
    zInfty R * ((PowerSeries.X : R⟦X⟧) : LaurentSeries R) = 1 := by
  rw [zInfty_def, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

/-- Left inverse relation `X * zInfty R = 1` between $\zeta$ and $z = \zeta^{-1}$ in
`LaurentSeries R`. -/
theorem powerSeries_X_mul_zInfty (R : Type*) [Semiring R] :
    ((PowerSeries.X : R⟦X⟧) : LaurentSeries R) * zInfty R = 1 := by
  rw [zInfty_def, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp

private lemma single_neg_mul_single_pos (R : Type*) [Semiring R] (n : ℕ) :
    HahnSeries.single (-(n : ℤ)) (1 : R) * HahnSeries.single (n : ℤ) (1 : R) = 1 := by
  rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]

private lemma single_pos_mul_single_neg (R : Type*) [Semiring R] (n : ℕ) :
    HahnSeries.single (n : ℤ) (1 : R) * HahnSeries.single (-(n : ℤ)) (1 : R) = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

/-- Ring homomorphism embedding polynomials $P(z) \in R[z]$ into `LaurentSeries R` via
$z \mapsto \zeta^{-1}$. -/
noncomputable def polyAtInfty (R : Type*) [CommRing R] : R[X] →+* LaurentSeries R :=
  Polynomial.eval₂RingHom HahnSeries.C (zInfty R)

theorem polyAtInfty_def (R : Type*) [CommRing R] :
    polyAtInfty R = Polynomial.eval₂RingHom HahnSeries.C (zInfty R) := by rfl

@[simp, grind =]
theorem polyAtInfty_C {R : Type*} [CommRing R] (c : R) :
    polyAtInfty R (Polynomial.C c) = HahnSeries.C c := by
  rw [polyAtInfty_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

@[simp, grind =]
theorem polyAtInfty_X {R : Type*} [CommRing R] :
    polyAtInfty R Polynomial.X = zInfty R := by
  rw [polyAtInfty_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp]
theorem polyAtInfty_smul {R : Type*} [CommRing R] (c : R) (P : R[X]) :
    polyAtInfty R (c • P) = HahnSeries.C c * polyAtInfty R P := by
  rw [Polynomial.smul_eq_C_mul, map_mul, polyAtInfty_C]

@[simp]
theorem polyAtInfty_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    polyAtInfty R (Polynomial.X ^ n) = HahnSeries.single (-(n : ℤ)) 1 := by
  rw [map_pow, polyAtInfty_X, zInfty_pow]

/-- The $k$-th Laurent coefficient of `polyAtInfty R P` is `P.coeff (-k).toNat` for `k ≤ 0` and
`0` for `k > 0`. -/
@[simp, grind =]
theorem coeff_polyAtInfty {R : Type*} [CommRing R] (P : R[X]) (k : ℤ) :
    (polyAtInfty R P).coeff k = if k ≤ 0 then P.coeff (-k).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add', Pi.add_apply, Polynomial.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polyAtInfty_C, polyAtInfty_X_pow,
      HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
      HahnSeries.coeff_single, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ 0
    · rw [ite_eq_left hk]
      split_ifs with h1 h2 <;> first | rfl | omega
    · rw [ite_eq_right hk]
      split_ifs with h1 <;> first | rfl | omega

/-- Reversal bridge: when `P.natDegree ≤ N`, `polyAtInfty R P` factors as
$\zeta^{-N} \cdot \mathrm{reflect}_N(P)(\zeta)$. -/
theorem polyAtInfty_eq_single_mul_reflect {R : Type*} [CommRing R] {P : R[X]} {N : ℕ}
    (hP : P.natDegree ≤ N) :
    polyAtInfty R P =
      HahnSeries.single (-(N : ℤ)) 1 * (((P.reflect N : R[X]) : R⟦X⟧) : LaurentSeries R) := by
  ext k
  rw [coeff_polyAtInfty]
  by_cases hN : 0 ≤ k + (N : ℤ)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hN
    have hk_eq : k = (j : ℤ) + -(N : ℤ) := by omega
    rw [hk_eq, HahnSeries.coeff_single_mul_add, one_mul,
      LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe, Polynomial.coeff_reflect]
    by_cases hk : (j : ℤ) + -(N : ℤ) ≤ 0
    · have hjN : j ≤ N := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Polynomial.revAt_le hjN]
      congr 1
      omega
    · have hjN : N < j := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Polynomial.revAt_eq_self_of_lt hjN,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hjN)]
  · have hk : k ≤ 0 := by omega
    have hlt : N < (-k).toNat := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hlt)]
    rw [HahnSeries.coeff_single_mul, one_mul]
    change 0 = (HahnSeries.ofPowerSeries ℤ R (P.reflect N : R⟦X⟧)).coeff (k - -(N : ℤ))
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
    simp only [Set.mem_image, Nat.castOrderEmbedding_apply, not_exists, not_and]
    intro n _ hn
    omega

/-- Multiplication by $\zeta^N$ maps `polyAtInfty R P` (for `P.natDegree ≤ N`) to the reflected
polynomial `P.reflect N` in $R\llbracket \zeta \rrbracket$. -/
theorem single_mul_polyAtInfty_eq_reflect {R : Type*} [CommRing R] {P : R[X]} {N : ℕ}
    (hP : P.natDegree ≤ N) :
    HahnSeries.single (N : ℤ) 1 * polyAtInfty R P =
      (((P.reflect N : R[X]) : R⟦X⟧) : LaurentSeries R) := by
  rw [polyAtInfty_eq_single_mul_reflect hP, ← mul_assoc, single_pos_mul_single_neg, one_mul]

/-- Conversely, for `Q` of degree $\le N$, `polyAtInfty R (Q.reflect N)` equals
$\zeta^{-N} Q(\zeta)$. -/
theorem polyAtInfty_reflect_eq_single_mul {R : Type*} [CommRing R] {Q : R[X]} {N : ℕ}
    (hQ : Q.natDegree ≤ N) :
    polyAtInfty R (Q.reflect N) =
      HahnSeries.single (-(N : ℤ)) 1 * ((Q : R⟦X⟧) : LaurentSeries R) := by
  have hdeg : (Q.reflect N).natDegree ≤ N :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hQ)
  rw [polyAtInfty_eq_single_mul_reflect hdeg, Polynomial.reflect_reflect]

/-- A polynomial whose Laurent expansion at $\infty$ has no strictly positive powers of $z$ is
constant, equal to its value at $0$. -/
theorem eq_C_of_polyAtInfty_coeff_lt_zero {R : Type*} [CommRing R] {P : R[X]}
    (h : ∀ r : ℤ, r < 0 → (polyAtInfty R P).coeff r = 0) :
    P = Polynomial.C (P.eval 0) := by
  ext k
  rcases k with _ | k
  · simp [Polynomial.coeff_zero_eq_eval_zero]
  · have hr : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    have hc := h (-((k + 1 : ℕ) : ℤ)) hr
    rw [coeff_polyAtInfty, ite_eq_left_iff.mpr (by omega)] at hc
    simpa [Polynomial.coeff_C] using hc

end PolyAtInfty

/-! ### 2. Formal $O(z^{-M})$ calculus at infinity -/

section BigOInfty

/-- Asymptotic condition $g(z) = O(z^{-M})$ as $z \to \infty$ in `LaurentSeries R`, meaning all
coefficients of $\zeta^r = z^{-r}$ for $r < M$ vanish. -/
def IsBigOInfty {R : Type*} [Zero R] (g : LaurentSeries R) (M : ℤ) : Prop :=
  ∀ r : ℤ, r < M → g.coeff r = 0

theorem isBigOInfty_def {R : Type*} [Zero R] (g : LaurentSeries R) (M : ℤ) :
    IsBigOInfty g M = (∀ r : ℤ, r < M → g.coeff r = 0) := by rfl

@[simp, grind =]
theorem isBigOInfty_iff {R : Type*} [Zero R] (g : LaurentSeries R) (M : ℤ) :
    IsBigOInfty g M ↔ ∀ r : ℤ, r < M → g.coeff r = 0 := by exact Iff.rfl

/-- The zero Laurent series satisfies `IsBigOInfty 0 M` for every `M : ℤ`. -/
theorem isBigOInfty_zero {R : Type*} [Zero R] (M : ℤ) :
    IsBigOInfty (0 : LaurentSeries R) M := fun _ _ ↦ by simp

/-- Monotonicity of `IsBigOInfty`: if `N ≤ M` and `g = O(z^{-M})`, then `g = O(z^{-N})`. -/
theorem isBigOInfty_mono {R : Type*} [Zero R] {g : LaurentSeries R} {M N : ℤ}
    (hNM : N ≤ M) (hg : IsBigOInfty g M) : IsBigOInfty g N :=
  fun r hr ↦ hg r (lt_of_lt_of_le hr hNM)

/-- Closure of `IsBigOInfty` under addition. -/
theorem isBigOInfty_add {R : Type*} [AddCommMonoid R] {f g : LaurentSeries R} {M : ℤ}
    (hf : IsBigOInfty f M) (hg : IsBigOInfty g M) : IsBigOInfty (f + g) M :=
  fun r hr ↦ by rw [HahnSeries.coeff_add, hf r hr, hg r hr, add_zero]

/-- Closure of `IsBigOInfty` under negation. -/
theorem isBigOInfty_neg {R : Type*} [AddCommGroup R] {f : LaurentSeries R} {M : ℤ}
    (hf : IsBigOInfty f M) : IsBigOInfty (-f) M :=
  fun r hr ↦ by rw [HahnSeries.coeff_neg, hf r hr, neg_zero]

/-- Closure of `IsBigOInfty` under subtraction. -/
theorem isBigOInfty_sub {R : Type*} [AddCommGroup R] {f g : LaurentSeries R} {M : ℤ}
    (hf : IsBigOInfty f M) (hg : IsBigOInfty g M) : IsBigOInfty (f - g) M :=
  fun r hr ↦ by rw [HahnSeries.coeff_sub, hf r hr, hg r hr, sub_zero]

/-- Closure of `IsBigOInfty` under finite sums. -/
theorem isBigOInfty_sum {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentSeries R) {M : ℤ} (hf : ∀ i ∈ s, IsBigOInfty (f i) M) :
    IsBigOInfty (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBigOInfty_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Multiplying `g = O(z^{-M})` by `HahnSeries.single d c` yields `O(z^{-(d + M)})`. -/
theorem isBigOInfty_single_mul {R : Type*} [Semiring R] (c : R) (d : ℤ)
    {g : LaurentSeries R} {M : ℤ} (hg : IsBigOInfty g M) :
    IsBigOInfty (HahnSeries.single d c * g) (d + M) := by
  intro r hr
  rw [HahnSeries.coeff_single_mul, hg (r - d) (by omega), mul_zero]

/-- Multiplying `g = O(z^{-M})` by `zInfty R` shifts the decay order to `M - 1`. -/
theorem isBigOInfty_zInfty_mul {R : Type*} [Semiring R] {g : LaurentSeries R} {M : ℤ}
    (hg : IsBigOInfty g M) : IsBigOInfty (zInfty R * g) (M - 1) := by
  rw [zInfty_def]
  simpa [sub_eq_add_neg, add_comm] using isBigOInfty_single_mul (1 : R) (-1) hg

/-- Multiplicativity of `IsBigOInfty`: if `f = O(z^{-M})` and `g = O(z^{-N})`, then
`f * g = O(z^{-(M + N)})`. -/
theorem isBigOInfty_mul {R : Type*} [Semiring R] {f g : LaurentSeries R} {M N : ℤ}
    (hf : IsBigOInfty f M) (hg : IsBigOInfty g N) : IsBigOInfty (f * g) (M + N) := by
  have hf' : (M : WithTop ℤ) ≤ f.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun r hr ↦ hf r (WithTop.coe_lt_coe.mp hr)
  have hg' : (N : WithTop ℤ) ≤ g.orderTop :=
    HahnSeries.le_orderTop_iff_forall.mpr fun r hr ↦ hg r (WithTop.coe_lt_coe.mp hr)
  have hmul : ((M + N : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := by
    rw [WithTop.coe_add]
    exact (add_le_add hf' hg').trans HahnSeries.orderTop_add_le_mul
  exact fun r hr ↦ HahnSeries.le_orderTop_iff_forall.mp hmul r (WithTop.coe_lt_coe.mpr hr)

/-- Every formal power series in nonnegative powers of $\zeta = 1/z$ is $O(1)$ at $z = \infty$. -/
theorem isBigOInfty_powerSeries {R : Type*} [Semiring R] (f : R⟦X⟧) :
    IsBigOInfty (f : LaurentSeries R) 0 := by
  intro r hr
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  simp only [Set.mem_image, Nat.castOrderEmbedding_apply, not_exists, not_and]
  intro n _ hn
  omega

/-- Characterization of `IsBigOInfty (f : LaurentSeries R) M` for `f : R⟦X⟧` and `M : ℕ` via
vanishing of `f.coeff k` for all `k < M`. -/
theorem isBigOInfty_powerSeries_iff {R : Type*} [Semiring R] (f : R⟦X⟧) (M : ℕ) :
    IsBigOInfty (f : LaurentSeries R) M ↔ ∀ k < M, f.coeff k = 0 := by
  constructor
  · intro h k hk
    have hk' := h (k : ℤ) (Int.ofNat_lt.mpr hk)
    simpa [LaurentSeries.coeff_coe_powerSeries] using hk'
  · intro h r hr
    by_cases hr0 : 0 ≤ r
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      rw [LaurentSeries.coeff_coe_powerSeries]
      exact h k (Int.ofNat_lt.mp hr)
    · exact isBigOInfty_powerSeries f r (by omega)

/-- Any polynomial `P` with `P.natDegree ≤ N` satisfies `polyAtInfty R P = O(z^N)` as
$z \to \infty$, i.e. `IsBigOInfty (polyAtInfty R P) (-N)`. -/
theorem isBigOInfty_polyAtInfty {R : Type*} [CommRing R] {P : R[X]} {N : ℕ}
    (hP : P.natDegree ≤ N) : IsBigOInfty (polyAtInfty R P) (-(N : ℤ)) := by
  rw [polyAtInfty_eq_single_mul_reflect hP]
  simpa using isBigOInfty_single_mul (1 : R) (-(N : ℤ)) (isBigOInfty_powerSeries _)

/-- Any polynomial `P` satisfying `polyAtInfty R P = O(1)` as $z \to \infty$ is constant and
equals `Polynomial.C (P.eval 0)`. -/
theorem eq_C_of_polyAtInfty_isBigOInfty_zero {R : Type*} [CommRing R] {P : R[X]}
    (h : IsBigOInfty (polyAtInfty R P) 0) : P = Polynomial.C (P.eval 0) :=
  eq_C_of_polyAtInfty_coeff_lt_zero h

/-- For a power series `f : K⟦X⟧` over a field with `f.coeff 0 ≠ 0`, the embedded series `f`
and `f⁻¹` multiply to `1` in `LaurentSeries K`. -/
theorem powerSeries_mul_inv_laurent {K : Type*} [Field K] {f : K⟦X⟧} (hf : f.coeff 0 ≠ 0) :
    ((f : LaurentSeries K) * ((f⁻¹ : K⟦X⟧) : LaurentSeries K)) = 1 := by
  have hf' : PowerSeries.constantCoeff f ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hf'
  have hcast : ((f * f⁻¹ : K⟦X⟧) : LaurentSeries K) = (1 : LaurentSeries K) := by
    rw [hmul, map_one]
  simpa [map_mul] using hcast

end BigOInfty

/-! ### 3. Normality, linear-algebraic existence, and Type I / Type II duality -/

section Normality

/-- A formal power-series tuple `f : Fin r → K⟦X⟧` has a **Type I normal** multi-index
`N : Fin r → ℕ` (where `N j` is the coefficient bound `deg A_j < N j`) if no nonzero tuple of
polynomials `(A j) ∈ K[X]_{< N j}` satisfies $\sum_j A_j f_j = O(X^{\sum_j N_j})$. -/
def IsTypeINormal {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (N : Fin r → ℕ) : Prop :=
  ∀ A : Fin r → K[X], (∀ j, A j ∈ Polynomial.degreeLT K (N j)) →
    (∀ k < ∑ j, N j, (∑ j, (A j : K⟦X⟧) * f j).coeff k = 0) → ∀ j, A j = 0

theorem isTypeINormal_def {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (N : Fin r → ℕ) :
    IsTypeINormal f N =
      (∀ A : Fin r → K[X], (∀ j, A j ∈ Polynomial.degreeLT K (N j)) →
        (∀ k < ∑ j, N j, (∑ j, (A j : K⟦X⟧) * f j).coeff k = 0) → ∀ j, A j = 0) := by rfl

@[simp, grind =]
theorem isTypeINormal_iff {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (N : Fin r → ℕ) :
    IsTypeINormal f N ↔
      ∀ A : Fin r → K[X], (∀ j, A j ∈ Polynomial.degreeLT K (N j)) →
        (∀ k < ∑ j, N j, (∑ j, (A j : K⟦X⟧) * f j).coeff k = 0) → ∀ j, A j = 0 := by
  exact Iff.rfl

/-- General position (perfect system): every Type I multi-index `N : Fin r → ℕ` is normal for
`f`. -/
def IsGeneralPosition {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧) : Prop :=
  ∀ N : Fin r → ℕ, IsTypeINormal f N

theorem isGeneralPosition_def {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧) :
    IsGeneralPosition f = (∀ N : Fin r → ℕ, IsTypeINormal f N) := by rfl

@[simp, grind =]
theorem isGeneralPosition_iff {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧) :
    IsGeneralPosition f ↔ ∀ N : Fin r → ℕ, IsTypeINormal f N := by exact Iff.rfl

/-- Type II non-degeneracy at component `s` with polynomial degree bound `D` and vanishing order
`M`: no tuple `(P j)` of degrees `≤ D` with `P s ≠ 0` satisfies
$f_s P_j - f_j P_s = O(X^M)$ for all $j \neq s$. -/
def IsTypeIINormal {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (s : Fin r) (D M : ℕ) : Prop :=
  ∀ P : Fin r → K[X], (∀ j, (P j).natDegree ≤ D) →
    (∀ j, j ≠ s → ∀ t < M, ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0) →
    P s = 0

theorem isTypeIINormal_def {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (s : Fin r) (D M : ℕ) :
    IsTypeIINormal f s D M =
      (∀ P : Fin r → K[X], (∀ j, (P j).natDegree ≤ D) →
        (∀ j, j ≠ s → ∀ t < M, ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0) →
        P s = 0) := by rfl

@[simp, grind =]
theorem isTypeIINormal_iff {K : Type*} [CommRing K] {r : ℕ} (f : Fin r → K⟦X⟧)
    (s : Fin r) (D M : ℕ) :
    IsTypeIINormal f s D M ↔
      ∀ P : Fin r → K[X], (∀ j, (P j).natDegree ≤ D) →
        (∀ j, j ≠ s → ∀ t < M, ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0) →
        P s = 0 := by exact Iff.rfl

/-- If `T : V →ₗ[K] W` maps a finite-dimensional vector space into one of strictly smaller
dimension, then `T` has a nonzero kernel element. -/
theorem exists_ne_zero_ker_of_finrank_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (T : V →ₗ[K] W) (hdim : Module.finrank K W < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ T v = 0 := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun v hv ↦ by
    by_contra hv0
    exact hnone v hv0 hv
  have hle : Module.finrank K V ≤ Module.finrank K W := T.finrank_le_finrank_of_injective hinj
  omega

private noncomputable def truncPowerSeries {K : Type*} [CommRing K] (G : K⟦X⟧) (b : ℕ) : K[X] :=
  ∑ t ∈ Finset.range b, Polynomial.monomial t (G.coeff t)

private lemma truncPowerSeries_mem_degreeLT {K : Type*} [CommRing K] (G : K⟦X⟧) (b : ℕ) :
    truncPowerSeries G b ∈ Polynomial.degreeLT K b := by
  refine Polynomial.degreeLT K b |>.sum_mem fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  exact Polynomial.monomial_coe_mem_degreeLT ⟨t, ht⟩ (G.coeff t)

private lemma coeff_truncPowerSeries {K : Type*} [CommRing K] (G : K⟦X⟧) (b t : ℕ) :
    (truncPowerSeries G b).coeff t = if t < b then G.coeff t else 0 := by
  rw [truncPowerSeries, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases ht : t < b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Finset.sum_eq_single t]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_range.mpr ht) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      simp [show k ≠ t by omega]

private lemma coeff_monomial_mul_powerSeries {K : Type*} [CommRing K] (k t : ℕ) (c : K)
    (G : K⟦X⟧) (hk : k ≤ t) :
    (((Polynomial.monomial k c : K[X]) : K⟦X⟧) * G).coeff t = c * G.coeff (t - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Polynomial.coeff_coe, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma coe_powerSeries_sum {K ι : Type*} [CommRing K] (s : Finset ι) (P : ι → K[X]) :
    (((∑ i ∈ s, P i : K[X]) : K⟦X⟧)) = ∑ i ∈ s, ((P i : K[X]) : K⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coe_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_fin_monomial_mul {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) (G : K⟦X⟧) (t : ℕ) (ht : n ≤ t + 1) :
    (((∑ q : Fin n, Polynomial.monomial (n - 1 - q.1) (a q) : K[X]) : K⟦X⟧) * G).coeff t =
      ∑ q : Fin n, a q * G.coeff (t - (n - 1 - q.1)) := by
  rw [coe_powerSeries_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hqn : n - 1 - q.1 ≤ t := by omega
  exact coeff_monomial_mul_powerSeries (n - 1 - q.1) t (a q) G hqn

/-- Core block-Toeplitz duality theorem: Type I normality of
`N = fun j ↦ if j = s then b else n` forces any `R ∈ K[X]_{< m*n}` whose products with
`f j / f s` (`j ≠ s`) vanish in the window `[d0, d0 + n)` (`m * n ≤ d0 + 1`,
`d0 + n = b + m * n`) to be zero. -/
theorem eq_zero_of_mul_ratio_coeff_window_eq_zero {K : Type*} [Field K] {m : ℕ}
    {f : Fin (m + 1) → K⟦X⟧} (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (b n d0 : ℕ) (hd0_lo : m * n ≤ d0 + 1) (hd0_sum : d0 + n = b + m * n)
    (hN : IsTypeINormal f (fun j ↦ if j = s then b else n))
    {R : K[X]} (hRdeg : R ∈ Polynomial.degreeLT K (m * n))
    (hRvan : ∀ j, j ≠ s → ∀ q < n,
      ((R : K⟦X⟧) * (f j * (f s)⁻¹)).coeff (d0 + q) = 0) :
    R = 0 := by
  let g : Fin (m + 1) → K⟦X⟧ := fun j ↦ f j * (f s)⁻¹
  have hgs : g s = 1 := by
    have hfs' : PowerSeries.constantCoeff (f s) ≠ 0 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.mul_inv_cancel (f s) hfs'
  let ι := {j : Fin (m + 1) // j ≠ s} × Fin n
  have hcard : Fintype.card ι = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hcard_ne : Fintype.card {j : Fin (m + 1) // j ≠ s} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hcard_eq : Fintype.card {j : Fin (m + 1) // j = s} = 1 := Fintype.card_unique
      omega
    rw [hcard_ne]
  let e : ι ≃ Fin (m * n) := Fintype.equivFinOfCardEq hcard
  let M : Matrix (Fin (m * n)) (Fin (m * n)) K :=
    Matrix.of fun i p ↦ (g (e.symm i).1.1).coeff (d0 + (e.symm i).2.1 - p.1)
  have hMT_ker : ∀ a : Fin (m * n) → K, Mᵀ *ᵥ a = 0 → a = 0 := by
    intro a ha
    let Aother : Fin (m + 1) → K[X] := fun j ↦
      if hj : j = s then 0
      else ∑ q : Fin n, Polynomial.monomial (n - 1 - q.1) (a (e (⟨j, hj⟩, q)))
    let S : K⟦X⟧ := ∑ j : Fin (m + 1), ((Aother j : K[X]) : K⟦X⟧) * g j
    let A : Fin (m + 1) → K[X] := fun j ↦
      if j = s then -truncPowerSeries S b else Aother j
    have hA_deg : ∀ j, A j ∈ Polynomial.degreeLT K (if j = s then b else n) := by
      intro j
      by_cases hj : j = s
      · simp only [A, hj, ↓reduceIte]
        exact Submodule.neg_mem _ (truncPowerSeries_mem_degreeLT _ b)
      · simp only [A, Aother, hj, ↓reduceIte, ↓reduceDIte]
        refine (Polynomial.degreeLT K n).sum_mem fun q _ ↦ ?_
        exact Polynomial.monomial_coe_mem_degreeLT ⟨n - 1 - q.1, by omega⟩ _
    have hS_coeff : ∀ p : Fin (m * n), S.coeff (d0 + n - 1 - p.1) = 0 := by
      intro p
      have hp_lt : p.1 < m * n := p.isLt
      have hp_le : p.1 ≤ d0 := by omega
      have htn : n ≤ (d0 + n - 1 - p.1) + 1 := by omega
      have hS_expand : S.coeff (d0 + n - 1 - p.1) =
          ∑ j : Fin (m + 1), if hj : j = s then 0 else
            ∑ q : Fin n, a (e (⟨j, hj⟩, q)) *
              (g j).coeff (d0 + q.1 - p.1) := by
        simp only [S, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = s
        · simp [Aother, hj]
        · simp only [Aother, hj, ↓reduceDIte]
          rw [coeff_sum_fin_monomial_mul (fun q ↦ a (e (⟨j, hj⟩, q))) (g j)
            (d0 + n - 1 - p.1) htn]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hq_lt : q.1 < n := q.isLt
          obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hp_le
          refine congrArg (fun c ↦ a (e (⟨j, hj⟩, q)) * (g j).coeff c) ?_
          rw [hd']
          have h1 : p.1 + d' + n - 1 - p.1 = d' + (n - 1) := by
            have hn_pos : 1 ≤ n := by omega
            omega
          rw [h1]
          omega
      have hMT_p : (Mᵀ *ᵥ a) p = 0 := congrFun ha p
      rw [Matrix.mulVec, dotProduct] at hMT_p
      have hsum_eq : (∑ i : Fin (m * n), Mᵀ p i * a i) =
          ∑ x : ι, a (e x) * (g x.1.1).coeff (d0 + x.2.1 - p.1) := by
        refine (Fintype.sum_equiv e.symm _ (fun x ↦ a (e x) *
          (g x.1.1).coeff (d0 + x.2.1 - p.1)) fun i ↦ ?_)
        simp [M, Matrix.transpose_apply, mul_comm]
      have hsum_split : (∑ x : ι, a (e x) * (g x.1.1).coeff (d0 + x.2.1 - p.1)) =
          ∑ j : Fin (m + 1), if hj : j = s then 0 else
            ∑ q : Fin n, a (e (⟨j, hj⟩, q)) * (g j).coeff (d0 + q.1 - p.1) := by
        rw [Fintype.sum_prod_type]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), dite_eq_left rfl, zero_add]
        refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ congrArg Subtype.val h)
          (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj ↦ dite_eq_right (Finset.ne_of_mem_erase hj))
      rw [hS_expand, ← hsum_split, ← hsum_eq, hMT_p]
    let G : K⟦X⟧ := ((-truncPowerSeries S b : K[X]) : K⟦X⟧) + S
    have hG_van : ∀ t < ∑ j : Fin (m + 1), (if j = s then b else n), G.coeff t = 0 := by
      have hsum_N : (∑ j : Fin (m + 1), (if j = s then b else n)) = b + m * n := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        simp only [↓reduceIte]
        have hrest : (∑ j ∈ Finset.univ.erase s, (if j = s then b else n)) = m * n := by
          have hc : (Finset.univ.erase s).card = m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
            omega
          calc
            (∑ j ∈ Finset.univ.erase s, (if j = s then b else n))
              = ∑ j ∈ Finset.univ.erase s, n := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj))]
            _ = m * n := by rw [Finset.sum_const, hc, smul_eq_mul]
        rw [hrest]
      intro t ht
      rw [hsum_N] at ht
      simp only [G, map_add, Polynomial.coe_neg, map_neg, Polynomial.coeff_coe,
        coeff_truncPowerSeries]
      by_cases htb : t < b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htb h), neg_add_cancel]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htb), neg_zero, zero_add]
        have hmn_pos : 0 < m * n := by omega
        let pVal : ℕ := b + m * n - 1 - t
        let p : Fin (m * n) := ⟨pVal, by omega⟩
        have hp_val : p.1 = pVal := rfl
        have ht_eq : d0 + n - 1 - p.1 = t := by
          rw [hp_val]
          dsimp only [pVal]
          omega
        rw [← ht_eq]
        exact hS_coeff p
    have hsum_G : (∑ j : Fin (m + 1), (A j : K⟦X⟧) * f j) = G * f s := by
      have hG_eq : G = ∑ j : Fin (m + 1), (A j : K⟦X⟧) * g j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have hAs : (A s : K⟦X⟧) * g s = ((-truncPowerSeries S b : K[X]) : K⟦X⟧) := by
          simp [A, hgs]
        have hrest : (∑ j ∈ Finset.univ.erase s, (A j : K⟦X⟧) * g j) = S := by
          have hS_erase : S = ∑ j ∈ Finset.univ.erase s, ((Aother j : K[X]) : K⟦X⟧) * g j := by
            dsimp only [S]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
            simp [Aother]
          rw [hS_erase]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [A, Finset.ne_of_mem_erase hj]
        rw [hAs, hrest]
      rw [hG_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hgj : g j * f s = f j := by
        have hfs' : PowerSeries.constantCoeff (f s) ≠ 0 := by
          rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
        rw [show g j = f j * (f s)⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel (f s) hfs',
          mul_one]
      rw [mul_assoc, hgj]
    have hvan_f : ∀ k < ∑ j : Fin (m + 1), (if j = s then b else n),
        (∑ j : Fin (m + 1), (A j : K⟦X⟧) * f j).coeff k = 0 := by
      intro k hk
      rw [hsum_G, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      rw [hG_van x (by omega), zero_mul]
    have hA0 := hN A hA_deg hvan_f
    ext i
    rw [← e.apply_symm_apply i]
    generalize e.symm i = x
    rcases x with ⟨⟨j, hj⟩, q⟩
    have hAj := congrArg (fun P : K[X] ↦ P.coeff (n - 1 - q.1)) (hA0 j)
    have hcoeff_Aj : (A j).coeff (n - 1 - q.1) = a (e (⟨j, hj⟩, q)) := by
      simp only [A, Aother, hj, ↓reduceIte, ↓reduceDIte, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hqq'
        have hne : n - 1 - q'.1 ≠ n - 1 - q.1 := by
          intro heq
          apply hqq'
          ext
          omega
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    rw [hcoeff_Aj, Polynomial.coeff_zero] at hAj
    simpa [Pi.zero_apply] using hAj
  have hMT_det : Mᵀ.det ≠ 0 := by
    intro hdet
    obtain ⟨a, ha0, ha⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Mᵀ)).mpr hdet
    exact ha0 (hMT_ker a ha)
  have hM_det : M.det ≠ 0 := by rwa [← Matrix.det_transpose]
  let rVec : Fin (m * n) → K := fun p ↦ R.coeff p.1
  have hrVec : M *ᵥ rVec = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simp only [M, rVec, Matrix.of_apply]
    generalize e.symm i = x
    rcases x with ⟨⟨j, hj⟩, q⟩
    have hvan := hRvan j hj q.1 q.isLt
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvan
    have hsum_cut : (∑ p ∈ Finset.range (d0 + q.1 + 1),
        (R : K⟦X⟧).coeff p * (g j).coeff (d0 + q.1 - p)) =
        ∑ p : Fin (m * n), (g j).coeff (d0 + q.1 - p.1) * R.coeff p.1 := by
      have hsub : Finset.range (m * n) ⊆ Finset.range (d0 + q.1 + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [Polynomial.coeff_coe, mul_comm]
      · intro p hp hpmem
        rw [Finset.mem_range] at hpmem
        have hlt : R.degree < (m * n : ℕ) := Polynomial.mem_degreeLT.mp hRdeg
        have hcoeff0 : R.coeff p = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (Nat.cast_le.mpr (by omega)))
        rw [Polynomial.coeff_coe, hcoeff0, zero_mul]
    exact hsum_cut.symm.trans hvan
  have hr0 : rVec = 0 := by
    by_contra hr_ne
    exact hM_det ((Matrix.exists_mulVec_eq_zero_iff (M := M)).mp ⟨rVec, hr_ne, hrVec⟩)
  ext k
  by_cases hk : k < m * n
  · exact congrFun hr0 ⟨k, hk⟩
  · have hlt : R.degree < (m * n : ℕ) := Polynomial.mem_degreeLT.mp hRdeg
    exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (Nat.cast_le.mpr (by omega)))

/-- Normality of the uniform Type I multi-index `(n, ..., n)` implies Type II non-degeneracy
`IsTypeIINormal f s (m * n - 1) ((m + 1) * n)` whenever `1 ≤ m`, `1 ≤ n`, and
`(f s).coeff 0 ≠ 0`. -/
theorem isTypeIINormal_of_isTypeINormal_const {K : Type*} [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (s : Fin (m + 1))
    (hfs : (f s).coeff 0 ≠ 0) (hN : IsTypeINormal f (fun _ ↦ n)) :
    IsTypeIINormal f s (m * n - 1) ((m + 1) * n) := by
  intro P hPdeg hPvan
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hPs_lt : (P s).natDegree < m * n :=
    lt_of_le_of_lt (hPdeg s) (Nat.sub_lt hmn Nat.one_pos)
  have hPs_mem : P s ∈ Polynomial.degreeLT K (m * n) :=
    Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hPs_lt))
  have hRvan : ∀ j, j ≠ s → ∀ q < n,
      ((P s : K⟦X⟧) * (f j * (f s)⁻¹)).coeff (m * n + q) = 0 := by
    intro j hj q hq
    have hvan_j : ∀ t < (m + 1) * n,
        ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0 := hPvan j hj
    have hdiv : ((P j : K⟦X⟧) - (P s : K⟦X⟧) * (f j * (f s)⁻¹)) =
        ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j) * (f s)⁻¹ := by
      have hfs' : PowerSeries.constantCoeff (f s) ≠ 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
      rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel (f s) hfs', mul_one, mul_assoc]
    have hsub0 : ((P j : K⟦X⟧) - (P s : K⟦X⟧) * (f j * (f s)⁻¹)).coeff (m * n + q) = 0 := by
      rw [hdiv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      have hlt : x < (m + 1) * n := by
        have : m * n + n = (m + 1) * n := by ring
        omega
      rw [hvan_j x hlt, zero_mul]
    have hPj0 : ((P j : K⟦X⟧)).coeff (m * n + q) = 0 := by
      rw [Polynomial.coeff_coe]
      have hPj_lt : (P j).natDegree < m * n + q :=
        lt_of_le_of_lt (hPdeg j)
          (lt_of_lt_of_le (Nat.sub_lt hmn Nat.one_pos) (Nat.le_add_right _ _))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hPj_lt
    rw [map_sub, hPj0, zero_sub, neg_eq_zero] at hsub0
    exact hsub0
  exact eq_zero_of_mul_ratio_coeff_window_eq_zero s hfs n n (m * n) (by omega)
    (by ring) (by simpa using hN) hPs_mem hRvan

/-- Normality of the shifted Type I multi-index `fun j ↦ if j = s then n - 1 else n` forces
any Type II tuple `(P j)` with `(P s).natDegree ≤ m * n - 1`, `(P j).natDegree ≤ m * n - 2`
(`j ≠ s`), and $f_s P_j - f_j P_s = O(X^{(m+1)n - 1})$ to have `P s = 0`. -/
theorem eq_zero_of_typeII_drop_of_isTypeINormal {K : Type*} [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (s : Fin (m + 1))
    (hfs : (f s).coeff 0 ≠ 0)
    (hN : IsTypeINormal f (fun j ↦ if j = s then n - 1 else n))
    {P : Fin (m + 1) → K[X]} (hPs_deg : (P s).natDegree ≤ m * n - 1)
    (hPj_deg : ∀ j, j ≠ s → (P j).natDegree + 2 ≤ m * n ∨ P j = 0)
    (hPvan : ∀ j, j ≠ s → ∀ t < (m + 1) * n - 1,
      ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0) :
    P s = 0 := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hPs_lt : (P s).natDegree < m * n :=
    lt_of_le_of_lt hPs_deg (Nat.sub_lt hmn Nat.one_pos)
  have hPs_mem : P s ∈ Polynomial.degreeLT K (m * n) :=
    Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hPs_lt))
  have hRvan : ∀ j, j ≠ s → ∀ q < n,
      ((P s : K⟦X⟧) * (f j * (f s)⁻¹)).coeff (m * n - 1 + q) = 0 := by
    intro j hj q hq
    have hvan_j : ∀ t < (m + 1) * n - 1,
        ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j).coeff t = 0 := hPvan j hj
    have hdiv : ((P j : K⟦X⟧) - (P s : K⟦X⟧) * (f j * (f s)⁻¹)) =
        ((P j : K⟦X⟧) * f s - (P s : K⟦X⟧) * f j) * (f s)⁻¹ := by
      have hfs' : PowerSeries.constantCoeff (f s) ≠ 0 := by
        rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
      rw [sub_mul, mul_assoc, PowerSeries.mul_inv_cancel (f s) hfs', mul_one, mul_assoc]
    have hsub0 : ((P j : K⟦X⟧) - (P s : K⟦X⟧) * (f j * (f s)⁻¹)).coeff (m * n - 1 + q) = 0 := by
      rw [hdiv, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx' := Finset.mem_range.mp hx
      have hlt : x < (m + 1) * n - 1 := by
        have : m * n + n = (m + 1) * n := by ring
        omega
      rw [hvan_j x hlt, zero_mul]
    have hPj0 : ((P j : K⟦X⟧)).coeff (m * n - 1 + q) = 0 := by
      rw [Polynomial.coeff_coe]
      rcases hPj_deg j hj with hdeg | h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · simp [h0]
    rw [map_sub, hPj0, zero_sub, neg_eq_zero] at hsub0
    exact hsub0
  exact eq_zero_of_mul_ratio_coeff_window_eq_zero s hfs (n - 1) n (m * n - 1) (by omega)
    (by
      have hm1 : (m + 1) * n = m * n + n := by ring
      omega)
    hN hPs_mem hRvan

end Normality

end Papers.arxiv_2202_11809
