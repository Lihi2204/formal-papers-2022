module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Pal, "Some new classes of (almost)
   perfect $c$-nonlinear permutations", arXiv:2208.01004 (v1), https://arxiv.org/abs/2208.01004.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Cryptography.DifferentialUniformity.Basic
public import TauCeti.Algebra.CharP.Frobenius.Fixed

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Trace

/-!
# $c$-Differential Uniformity Helpers, Relative Trace Sums, and Liang's Trinomial Lemma

This module formalizes Section 1 and Lemma 2.1 of Mohit Pal, *"Some new classes of
(almost) perfect $c$-nonlinear permutations"* (`arXiv:2208.01004v1`) on top of the canonical
shared carriers `FiniteField.cDiffDeriv`, `FiniteField.cDiffCount`, `FiniteField.cDiffUniformity`,
`FiniteField.IsPerfectCNonlinear`, `FiniteField.IsAlmostPerfectCNonlinear`,
`Function.differentialUniformity`, `Polynomial.IsPermutation`, and `TauCeti.frobeniusFixedSubfield`:

1. **$c$-differential uniformity bridges (Section 1)**: characteristic-$2$ identities for
   `FiniteField.cDiffDeriv`, fiber-cardinality characterizations of `FiniteField.cDiffCount` and
   `FiniteField.IsPerfectCNonlinear` for $c \ne 1$, the equivalence between P$0$N and bijectivity /
   permutation polynomials (`isPerfectCNonlinear_zero_iff_bijective`,
   `isPerfectCNonlinear_zero_iff_isPermutation`), and agreement of ${}_1 \Delta_f$ with classical
   differential uniformity `Function.differentialUniformity`
   (`cDiffUniformity_one_eq_differentialUniformity`).
2. **Relative trace sums and Frobenius-fixed subfields (Section 1)**: the explicit trace map
   $\mathrm{Tr}_{q^m/q}(X) = \sum_{j=0}^{m-1} X^{q^j}$ (`traceSum`) and polynomial (`tracePoly`),
   its agreement with `Algebra.trace` via `FiniteField.algebraMap_trace_eq_sum_pow`, and its
   $\mathbb{F}_q$-linearity, Frobenius invariance, tower transitivity (`traceSum_two_mul`), and
   cardinality helpers for `TauCeti.frobeniusFixedSubfield F 2 d`.
3. **Liang's affine $p$-linearized trinomial root count (`\label{L1}`, Section 2)**: over a finite
   field $F$ of characteristic $p$ and cardinality $q = p^t$, for $i > 0$, $\alpha \in F^\times$,
   and $\beta \in F$, the trinomial $X^{p^i} - \alpha X - \beta$ has $0$, $1$, or $p^{\gcd(i, t)}$
   roots in $F$ (`trinomial_root_card_eq`, `trinomial_polynomial_roots_card_eq`), and at most $2$
   roots when $p = 2$ and $\gcd(i, t) = 1$ (`trinomial_root_card_le_two_of_char_two`,
   `frobeniusFixedSubfield_trinomial_root_card_le_two`).

## Main declarations

* `Papers.arxiv_2208_01004.isPerfectCNonlinear_zero_iff_bijective`,
  `Papers.arxiv_2208_01004.isPerfectCNonlinear_zero_iff_isPermutation`,
  `Papers.arxiv_2208_01004.cDiffUniformity_one_eq_differentialUniformity`: Section 1 bridges
  between P$0$N, permutation polynomials, and classical differential uniformity at $c = 1$.
* `Papers.arxiv_2208_01004.traceSum`, `Papers.arxiv_2208_01004.tracePoly`,
  `Papers.arxiv_2208_01004.traceSum_eq_algebraMap_trace`,
  `Papers.arxiv_2208_01004.traceSum_two_mul`: relative trace map, polynomial form, and bridge to
  `Algebra.trace`.
* `Papers.arxiv_2208_01004.trinomial_root_card_eq`,
  `Papers.arxiv_2208_01004.trinomial_polynomial_roots_card_eq`,
  `Papers.arxiv_2208_01004.trinomial_root_card_le_two_of_char_two`,
  `Papers.arxiv_2208_01004.frobeniusFixedSubfield_trinomial_root_card_le_two`: Liang's trinomial
  root count and characteristic-$2$ coprime bound.

## Source correspondence

* `main.tex` (`arXiv:2208.01004v1`):
  * Section 1 (`main.tex:97-106`): `isPerfectCNonlinear_zero_iff_bijective`,
    `isPerfectCNonlinear_zero_iff_isPermutation`, `cDiffUniformity_one_eq_differentialUniformity`,
    `traceSum`, `tracePoly`, `traceSum_eq_algebraMap_trace`.
  * Section 2, Lemma 2.1 (`\label{L1}`, `main.tex:114-117`): `trinomial_root_card_eq`,
    `trinomial_polynomial_roots_card_eq`, `trinomial_root_card_le_two_of_char_two`,
    `frobeniusFixedSubfield_trinomial_root_card_le_two`.
-/

public section

namespace Papers.arxiv_2208_01004

open Finset Polynomial TauCeti FiniteField PaperLib.FiniteField

/-! ### 1. Section 1 Bridges for $c$-Differential Uniformity -/

section CDiffHelpers

/-- In characteristic $2$, subtraction equals addition, so
${}_c D_f(a, x) = f(x + a) + c f(x)$. -/
theorem cDiffDeriv_eq_add_of_char_two {F : Type*} [Ring F] [CharP F 2]
    (f : F → F) (c a x : F) :
    cDiffDeriv f c a x = f (x + a) + c * f x := by
  rw [cDiffDeriv_def, CharTwo.sub_eq_add]

/-- At direction $a = 0$ in characteristic $2$, ${}_c D_f(0, x) = (1 + c) f(x)$. -/
theorem cDiffDeriv_zero_dir_of_char_two {F : Type*} [Ring F] [CharP F 2]
    (f : F → F) (c x : F) :
    cDiffDeriv f c 0 x = (1 + c) * f x := by
  rw [cDiffDeriv_eq_add_of_char_two, add_zero, add_mul, one_mul]

/-- Fiber-cardinality presentation of `FiniteField.cDiffCount` via `FiniteField.cDiffDeriv`. -/
theorem cDiffCount_eq_card_cDiffDeriv {F : Type*} [Field F] (f : F → F) (c a b : F) :
    cDiffCount F f c a b = Nat.card {x : F // cDiffDeriv f c a x = b} := by
  rw [cDiffCount_def]
  simp only [cDiffDeriv_def]

/-- On a finite field, ${}_c \Delta_f(a, b) \le 1$ iff at most one $x \in F$ solves
${}_c D_f(a, x) = b$. -/
theorem cDiffCount_le_one_iff {F : Type*} [Field F] [Finite F] {f : F → F} {c a b : F} :
    cDiffCount F f c a b ≤ 1 ↔
      ∀ x₁ x₂ : F, cDiffDeriv f c a x₁ = b → cDiffDeriv f c a x₂ = b → x₁ = x₂ := by
  rw [cDiffCount_eq_card_cDiffDeriv, Finite.card_le_one_iff_subsingleton, subsingleton_iff]
  exact ⟨fun h x₁ x₂ h₁ h₂ ↦ congrArg Subtype.val (h ⟨x₁, h₁⟩ ⟨x₂, h₂⟩),
    fun h ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ Subtype.ext (h x₁ x₂ h₁ h₂)⟩

/-- The $c$-DDT entry ${}_c \Delta_f(a, b)$ equals $1$ iff ${}_c D_f(a, x) = b$ has a unique
solution $x \in F$. -/
theorem cDiffCount_eq_one_iff {F : Type*} [Field F] {f : F → F} {c a b : F} :
    cDiffCount F f c a b = 1 ↔ ∃! x : F, cDiffDeriv f c a x = b := by
  rw [cDiffCount_eq_card_cDiffDeriv, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨x, hx⟩, huniq⟩ ↦ ⟨x, hx, fun y hy ↦ congrArg Subtype.val (huniq ⟨y, hy⟩)⟩,
    fun ⟨x, hx, huniq⟩ ↦ ⟨⟨x, hx⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (huniq y hy)⟩⟩

/-- When $c \ne 1$, ${}_c \Delta_f \le k$ iff ${}_c \Delta_f(a, b) \le k$ for all $a, b \in F$. -/
theorem cDiffUniformity_le_iff_of_ne_one {F : Type*} [Field F] [Finite F]
    {f : F → F} {c : F} (hc : c ≠ 1) {k : ℕ} :
    cDiffUniformity F f c ≤ k ↔ ∀ a b : F, cDiffCount F f c a b ≤ k := by
  rw [cDiffUniformity_le_iff]
  exact ⟨fun h a b ↦ h a b fun h1 ↦ (hc h1).elim, fun h a b _ ↦ h a b⟩

/-- Over a finite field $F$, $f$ is P$c$N iff ${}_c \Delta_f \le 1$. -/
theorem isPerfectCNonlinear_iff_cDiffUniformity_le_one {F : Type*} [Field F] [Finite F]
    {f : F → F} {c : F} :
    IsPerfectCNonlinear F f c ↔ cDiffUniformity F f c ≤ 1 :=
  ⟨fun h ↦ (isPerfectCNonlinear_def F f c).mp h |>.le,
   fun h ↦ (isPerfectCNonlinear_def F f c).mpr (le_antisymm h (one_le_cDiffUniformity f c))⟩

/-- When $c \ne 1$ over a finite field $F$, $f$ is P$c$N iff for every $a, b \in F$ the equation
${}_c D_f(a, x) = b$ has a unique solution $x \in F$. -/
theorem isPerfectCNonlinear_iff_unique_of_ne_one {F : Type*} [Field F] [Finite F]
    {f : F → F} {c : F} (hc : c ≠ 1) :
    IsPerfectCNonlinear F f c ↔ ∀ a b : F, ∃! x : F, cDiffDeriv f c a x = b := by
  rw [isPerfectCNonlinear_iff_cDiffUniformity_le_one, cDiffUniformity_le_iff_of_ne_one hc]
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ (cDiffCount_eq_one_iff.mpr (h a b)).le⟩
  have hinj : Function.Injective (cDiffDeriv f c a) := fun x₁ x₂ hx ↦
    (cDiffCount_le_one_iff.mp (h a (cDiffDeriv f c a x₂))) x₁ x₂ hx rfl
  have hbij : Function.Bijective (cDiffDeriv f c a) := Finite.injective_iff_bijective.mp hinj
  obtain ⟨x, hx⟩ := hbij.2 b
  exact ⟨x, hx, fun y hy ↦ hinj (hy.trans hx.symm)⟩

/-- When $c \ne 1$ over a finite field $F$, $f$ is P$c$N iff every directional $c$-derivative
$x \mapsto {}_c D_f(a, x)$ is bijective. -/
theorem isPerfectCNonlinear_iff_bijective_cDiffDeriv_of_ne_one {F : Type*} [Field F] [Finite F]
    {f : F → F} {c : F} (hc : c ≠ 1) :
    IsPerfectCNonlinear F f c ↔ ∀ a : F, Function.Bijective (cDiffDeriv f c a) := by
  rw [isPerfectCNonlinear_iff_unique_of_ne_one hc]
  exact ⟨fun h a ↦ (Function.bijective_iff_existsUnique (cDiffDeriv f c a)).mpr (h a),
    fun h a ↦ (Function.bijective_iff_existsUnique (cDiffDeriv f c a)).mp (h a)⟩

/-- At $c = 0$ over a finite field $F$, $f$ is P$0$N iff $f$ is a permutation of $F$
(`main.tex:106`). -/
theorem isPerfectCNonlinear_zero_iff_bijective {F : Type*} [Field F] [Finite F] {f : F → F} :
    IsPerfectCNonlinear F f 0 ↔ Function.Bijective f := by
  rw [isPerfectCNonlinear_iff_bijective_cDiffDeriv_of_ne_one (zero_ne_one (α := F))]
  refine ⟨fun h ↦ ?_, fun hf a ↦ ?_⟩
  · have h0 : cDiffDeriv f 0 0 = f := by
      ext x
      simp
    simpa [h0] using h 0
  · have hcomp : cDiffDeriv f 0 a = f ∘ fun x ↦ x + a := by
      ext x
      simp
    rw [hcomp]
    exact hf.comp (AddGroup.addRight_bijective a)

/-- A polynomial $f \in F[X]$ over a finite field $F$ is a permutation polynomial iff its
evaluation map is P$0$N (`main.tex:106`). -/
theorem isPerfectCNonlinear_zero_iff_isPermutation {F : Type*} [Field F] [Finite F]
    {f : F[X]} :
    IsPerfectCNonlinear F (fun x ↦ f.eval x) 0 ↔ f.IsPermutation := by
  rw [isPerfectCNonlinear_zero_iff_bijective, Polynomial.isPermutation_iff]

/-- At $c = 1$, the $c$-DDT entry ${}_1 \Delta_f(a, b)$ coincides with the classical DDT entry
`Function.diffTableCount f a b` (`main.tex:100`). -/
theorem cDiffCount_one_eq_diffTableCount {F : Type*} [Field F] (f : F → F) (a b : F) :
    cDiffCount F f 1 a b = Function.diffTableCount f a b := by
  rw [cDiffCount_def, Function.diffTableCount_def]
  simp only [one_mul, Function.addDeriv_def]

/-- At $c = 1$, the $c$-differential uniformity ${}_1 \Delta_f$ coincides with the classical
differential uniformity `Function.differentialUniformity f` (`main.tex:100`). -/
theorem cDiffUniformity_one_eq_differentialUniformity {F : Type*} [Field F] [Finite F]
    (f : F → F) :
    cDiffUniformity F f 1 = Function.differentialUniformity f := by
  apply le_antisymm
  · rw [cDiffUniformity_le_iff]
    intro a b ha
    rw [cDiffCount_one_eq_diffTableCount]
    exact Function.le_differentialUniformity f (ha rfl) b
  · apply Function.differentialUniformity_le
    intro a ha b
    rw [← cDiffCount_one_eq_diffTableCount]
    exact cDiffCount_le_cDiffUniformity fun _ ↦ ha

end CDiffHelpers

/-! ### 2. Relative Trace Sums and Frobenius-Fixed Subfields -/

section TraceSum

/-- The explicit relative trace sum $\mathrm{Tr}_{q^m/q}(x) = \sum_{j=0}^{m-1} x^{q^j}$ over a
commutative semiring $F$ (`main.tex:98`). -/
def traceSum {F : Type*} [CommSemiring F] (q m : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range m, x ^ q ^ j

/-- Definitional unfolding of `traceSum`. -/
theorem traceSum_def {F : Type*} [CommSemiring F] (q m : ℕ) (x : F) :
    traceSum q m x = ∑ j ∈ Finset.range m, x ^ q ^ j := by
  rfl

/-- The explicit relative trace polynomial $\mathrm{Tr}_{q^m/q}(X) = \sum_{j=0}^{m-1} X^{q^j}
\in F[X]$. -/
noncomputable def tracePoly (F : Type*) [CommSemiring F] (q m : ℕ) : F[X] :=
  ∑ j ∈ Finset.range m, X ^ q ^ j

/-- Definitional unfolding of `tracePoly`. -/
theorem tracePoly_def (F : Type*) [CommSemiring F] (q m : ℕ) :
    tracePoly F q m = ∑ j ∈ Finset.range m, X ^ q ^ j := by
  rfl

/-- Evaluating `tracePoly F q m` at `x` yields `traceSum q m x`. -/
@[simp, grind =]
theorem eval_tracePoly {F : Type*} [CommSemiring F] (q m : ℕ) (x : F) :
    (tracePoly F q m).eval x = traceSum q m x := by
  induction m with
  | zero => simp [tracePoly, traceSum]
  | succ m ih =>
    rw [tracePoly_def F q (m + 1), Finset.sum_range_succ, eval_add, eval_pow, eval_X,
      ← tracePoly_def, ih, traceSum_def q (m + 1), Finset.sum_range_succ, ← traceSum_def]

/-- In any finite field extension $L / K$, `traceSum (Nat.card K) (Module.finrank K L) x` coincides
with the embedded relative trace `algebraMap K L (Algebra.trace K L x)`. -/
theorem traceSum_eq_algebraMap_trace (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]
    (x : L) :
    traceSum (Nat.card K) (Module.finrank K L) x = algebraMap K L (Algebra.trace K L x) :=
  (FiniteField.algebraMap_trace_eq_sum_pow K L x).symm

/-- For $q > 0$, `traceSum q m 0 = 0`. -/
@[simp]
theorem traceSum_zero {F : Type*} [CommSemiring F] {q : ℕ} (hq : 0 < q) (m : ℕ) :
    traceSum q m (0 : F) = 0 := by
  rw [traceSum, Finset.sum_eq_zero]
  intro j _
  exact zero_pow (pow_pos hq j).ne'

/-- Degree-$2$ trace formula: `traceSum q 2 x = x + x ^ q`. -/
@[simp]
theorem traceSum_two {F : Type*} [CommSemiring F] (q : ℕ) (x : F) :
    traceSum q 2 x = x + x ^ q := by
  rw [traceSum, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one]

/-- If $u^q = u$, then $u^{q^j} = u$ for every natural number $j$. -/
theorem pow_pow_eq_self_of_pow_eq_self {M : Type*} [Monoid M] {u : M} {q : ℕ}
    (hu : u ^ q = u) (j : ℕ) :
    u ^ q ^ j = u := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, hu]

/-- Left $\mathbb{F}_q$-homogeneity of `traceSum`: if $u^q = u$, then
$\mathrm{Tr}_{q^m/q}(u x) = u \mathrm{Tr}_{q^m/q}(x)$. -/
theorem traceSum_mul_left_of_pow_eq_self {F : Type*} [CommSemiring F] {q : ℕ} (m : ℕ)
    {u : F} (hu : u ^ q = u) (x : F) :
    traceSum q m (u * x) = u * traceSum q m x := by
  rw [traceSum, traceSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, pow_pow_eq_self_of_pow_eq_self hu j]

/-- Right $\mathbb{F}_q$-homogeneity of `traceSum`. -/
theorem traceSum_mul_right_of_pow_eq_self {F : Type*} [CommSemiring F] {q : ℕ} (m : ℕ)
    (x : F) {u : F} (hu : u ^ q = u) :
    traceSum q m (x * u) = traceSum q m x * u := by
  rw [mul_comm, traceSum_mul_left_of_pow_eq_self m hu, mul_comm]

/-- For $u$ fixed by the $q$-power map ($u^q = u$), $\mathrm{Tr}_{q^m/q}(u) = m \cdot u$. -/
theorem traceSum_of_pow_eq_self {F : Type*} [CommSemiring F] {q : ℕ} (m : ℕ)
    {u : F} (hu : u ^ q = u) :
    traceSum q m u = (m : F) * u := by
  rw [traceSum]
  have hcongr : ∑ j ∈ Finset.range m, u ^ q ^ j = ∑ _j ∈ Finset.range m, u :=
    Finset.sum_congr rfl fun j _ ↦ pow_pow_eq_self_of_pow_eq_self hu j
  rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Tower transitivity
$\mathrm{Tr}_{q^{2n}/q}(x) = \mathrm{Tr}_{q^2/q}(\mathrm{Tr}_{q^{2n}/q^2}(x))$
in characteristic $2$. -/
theorem traceSum_two_mul {F : Type*} [CommSemiring F] [CharP F 2] (t n : ℕ) (x : F) :
    traceSum (2 ^ t) (2 * n) x = traceSum (2 ^ t) 2 (traceSum ((2 ^ t) ^ 2) n x) := by
  induction n with
  | zero =>
    simp [traceSum]
  | succ n ih =>
    rw [Nat.mul_succ, traceSum_def (2 ^ t) (2 * n + 2), Finset.sum_range_succ,
      Finset.sum_range_succ, ← traceSum_def, ih, traceSum_two, traceSum_two]
    have hexp : ((2 ^ t) ^ 2) ^ n = (2 ^ t) ^ (2 * n) := (pow_mul (2 ^ t) 2 n).symm
    have hstep : traceSum ((2 ^ t) ^ 2) (n + 1) x =
        traceSum ((2 ^ t) ^ 2) n x + x ^ (2 ^ t) ^ (2 * n) := by
      rw [traceSum_def ((2 ^ t) ^ 2) (n + 1), Finset.sum_range_succ, ← traceSum_def, hexp]
    have hpow : (x ^ (2 ^ t) ^ (2 * n)) ^ 2 ^ t = x ^ (2 ^ t) ^ (2 * n + 1) := by
      have h1 : (2 ^ t) ^ (2 * n) * 2 ^ t = (2 ^ t) ^ (2 * n + 1) := (pow_succ (2 ^ t) (2 * n)).symm
      rw [← pow_mul, h1]
    rw [hstep, add_pow_expChar_pow (p := 2), hpow]
    ring

variable {F : Type*} [Field F] [CharP F 2]

/-- In characteristic $2$, `traceSum (2 ^ t) m` is additive. -/
theorem traceSum_add (t m : ℕ) (x y : F) :
    traceSum (2 ^ t) m (x + y) = traceSum (2 ^ t) m x + traceSum (2 ^ t) m y := by
  rw [traceSum, traceSum, traceSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, add_pow_expChar_pow (p := 2)]

/-- In characteristic $2$, `traceSum (2 ^ t) m` commutes with $2^i$-th powers. -/
theorem traceSum_pow_two_pow (t m i : ℕ) (x : F) :
    traceSum (2 ^ t) m (x ^ 2 ^ i) = (traceSum (2 ^ t) m x) ^ 2 ^ i := by
  rw [traceSum, traceSum]
  have hhom : (∑ j ∈ Finset.range m, x ^ (2 ^ t) ^ j) ^ 2 ^ i =
      ∑ j ∈ Finset.range m, (x ^ (2 ^ t) ^ j) ^ 2 ^ i :=
    map_sum (iterateFrobenius F 2 i) _ _
  rw [hhom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul]

/-- Over a characteristic-$2$ field, if $u^q = u$, then $\mathrm{Tr}_{q^{2n}/q}(u) = 0$. -/
theorem traceSum_even_of_pow_eq_self {q : ℕ} (n : ℕ) {u : F} (hu : u ^ q = u) :
    traceSum q (2 * n) u = 0 := by
  rw [traceSum_of_pow_eq_self (2 * n) hu, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_mul]

/-- Over a characteristic-$2$ field, if $u^q = u$ and $n$ is odd, then
$\mathrm{Tr}_{q^n/q}(u) = u$. -/
theorem traceSum_odd_of_pow_eq_self {q n : ℕ} (hn : Odd n) {u : F} (hu : u ^ q = u) :
    traceSum q n u = u := by
  rcases hn with ⟨k, rfl⟩
  rw [traceSum_of_pow_eq_self (2 * k + 1) hu, Nat.cast_add, Nat.cast_mul,
    CharP.cast_eq_zero F 2, zero_mul, zero_add, Nat.cast_one, one_mul]

omit [CharP F 2] in
/-- Whenever $x^{q^m} = x$, we have $\mathrm{Tr}_{q^m/q}(x^q) = \mathrm{Tr}_{q^m/q}(x)$. -/
theorem traceSum_pow_eq_self {q m : ℕ} {x : F} (hx : x ^ q ^ m = x) :
    traceSum q m (x ^ q) = traceSum q m x := by
  rcases eq_or_ne m 0 with rfl | hm
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [traceSum, traceSum, Finset.sum_range_succ, Finset.sum_range_succ']
    have hstep : ∑ j ∈ Finset.range k, (x ^ q) ^ q ^ j =
        ∑ j ∈ Finset.range k, x ^ q ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_succ']
    have htop : (x ^ q) ^ q ^ k = x := by
      rw [← pow_mul, ← pow_succ']
      exact hx
    rw [hstep, htop, pow_zero, pow_one]

/-- Whenever $x^{q^m} = x$ with $q = 2^t$, $\mathrm{Tr}_{q^m/q}(x)^q = \mathrm{Tr}_{q^m/q}(x)$. -/
theorem traceSum_pow_base {t m : ℕ} {x : F} (hx : x ^ (2 ^ t) ^ m = x) :
    (traceSum (2 ^ t) m x) ^ 2 ^ t = traceSum (2 ^ t) m x := by
  rw [← traceSum_pow_two_pow, traceSum_pow_eq_self hx]

omit [CharP F 2] in
/-- Whenever $x^{q^m} = x$, $\mathrm{Tr}_{q^m/q}(x^{q^k}) = \mathrm{Tr}_{q^m/q}(x)$ for every
$k \in \mathbb{N}$. -/
theorem traceSum_pow_base_pow_eq_self {q m : ℕ} {x : F} (hx : x ^ q ^ m = x) (k : ℕ) :
    traceSum q m (x ^ q ^ k) = traceSum q m x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : (x ^ q ^ k) ^ q ^ m = x ^ q ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, hx]
    rw [pow_succ, pow_mul, traceSum_pow_eq_self hxk, ih]

/-- Whenever $x^{q^m} = x$ with $q = 2^t$, $\mathrm{Tr}_{q^m/q}(x^{q^k} + x) = 0$ for every
$k \in \mathbb{N}$. -/
theorem traceSum_pow_base_pow_add_self_eq_zero {t m : ℕ} {x : F}
    (hx : x ^ (2 ^ t) ^ m = x) (k : ℕ) :
    traceSum (2 ^ t) m (x ^ (2 ^ t) ^ k + x) = 0 := by
  rw [traceSum_add, traceSum_pow_base_pow_eq_self hx k, CharTwo.add_self_eq_zero]

/-- An element of a characteristic-$2$ field belongs to the prime subfield
`frobeniusFixedSubfield F 2 1` ($\mathbb{F}_2$) iff it is $0$ or $1$. -/
theorem mem_frobeniusFixedSubfield_two_one_iff {x : F} :
    x ∈ frobeniusFixedSubfield F 2 1 ↔ x = 0 ∨ x = 1 := by
  rw [mem_frobeniusFixedSubfield, pow_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmul : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

/-- If $c \notin \mathbb{F}_2$, then $c \ne 0$, $c \ne 1$, and $1 + c \ne 0$. -/
theorem ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one {c : F}
    (hc : c ∉ frobeniusFixedSubfield F 2 1) :
    c ≠ 0 ∧ c ≠ 1 ∧ 1 + c ≠ 0 := by
  rw [mem_frobeniusFixedSubfield_two_one_iff, not_or] at hc
  refine ⟨hc.1, hc.2, fun h ↦ hc.2 ?_⟩
  have h' : 1 + (1 + c) = 1 + 0 := congrArg (1 + ·) h
  simpa [← add_assoc, CharTwo.add_self_eq_zero] using h'

omit [CharP F 2] in
/-- Over a finite field $F$ of cardinality $M$, every element satisfies $x^M = x$. -/
theorem pow_card_eq_self_of_natCard [Finite F] {M : ℕ} (hcard : Nat.card F = M) (x : F) :
    x ^ M = x := by
  let _ := Fintype.ofFinite F
  rw [← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

/-- Elements of `frobeniusFixedSubfield F 2 (2 * t)` satisfy $x^{q^2} = x$ for $q = 2^t$. -/
theorem pow_q_sq_eq_self_of_mem_two_mul {t : ℕ} {x : F}
    (hx : x ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    x ^ (2 ^ t) ^ 2 = x := by
  rw [mem_frobeniusFixedSubfield] at hx
  rw [← pow_mul, mul_comm t 2]
  exact hx

/-- Elements of `frobeniusFixedSubfield F 2 (2 * t)` satisfy $x^{q^4} = x$ for $q = 2^t$. -/
theorem pow_q_fourth_eq_self_of_mem_two_mul {t : ℕ} {x : F}
    (hx : x ∈ frobeniusFixedSubfield F 2 (2 * t)) :
    x ^ (2 ^ t) ^ 4 = x := by
  have hq2 : x ^ (2 ^ t) ^ 2 = x := pow_q_sq_eq_self_of_mem_two_mul hx
  have h4 : (2 ^ t) ^ 4 = ((2 ^ t) ^ 2) ^ 2 := by ring
  rw [h4, pow_succ, pow_one, pow_mul, hq2, hq2]

/-- Elements of `frobeniusFixedSubfield F 2 (4 * t)` satisfy $x^{q^4} = x$ for $q = 2^t$. -/
theorem pow_q_fourth_eq_self_of_mem_four_mul {t : ℕ} {x : F}
    (hx : x ∈ frobeniusFixedSubfield F 2 (4 * t)) :
    x ^ (2 ^ t) ^ 4 = x := by
  rw [mem_frobeniusFixedSubfield] at hx
  rw [← pow_mul, mul_comm t 4]
  exact hx

/-- Over a characteristic-$2$ finite field $F$ of cardinality $2^M$, the fixed subfield
`frobeniusFixedSubfield F 2 d` has cardinality $2^{\gcd(d, M)}$. -/
theorem natCard_frobeniusFixedSubfield_eq_gcd [Finite F] {M : ℕ}
    (hcard : Nat.card F = 2 ^ M) (d : ℕ) :
    Nat.card (frobeniusFixedSubfield F 2 d) = 2 ^ Nat.gcd d M := by
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hfinrank : Module.finrank (ZMod 2) F = M := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc.symm
  have hE_equiv : frobeniusFixedSubfield F 2 d ≃ IntermediateField.frobeniusPow (ZMod 2) F d :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_frobeniusFixedSubfield, IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  rw [Nat.card_congr hE_equiv, IntermediateField.natCard_frobeniusPow, Nat.card_zmod, hfinrank]

/-- When $d \mid M$ and $|F| = 2^M$, `frobeniusFixedSubfield F 2 d` has cardinality $2^d$. -/
theorem natCard_frobeniusFixedSubfield_of_dvd [Finite F] {M d : ℕ}
    (hcard : Nat.card F = 2 ^ M) (hd : d ∣ M) :
    Nat.card (frobeniusFixedSubfield F 2 d) = 2 ^ d := by
  rw [natCard_frobeniusFixedSubfield_eq_gcd hcard d, Nat.gcd_eq_left hd]

/-- If $d_1 < d_2$ both divide $M$ and $|F| = 2^M$, then
$\mathbb{F}_{2^{d_2}} \setminus \mathbb{F}_{2^{d_1}}$ is nonempty. -/
theorem exists_mem_frobeniusFixedSubfield_notMem_of_lt [Finite F] {M d₁ d₂ : ℕ}
    (hcard : Nat.card F = 2 ^ M) (hlt : d₁ < d₂) (hd₁ : d₁ ∣ M) (hd₂ : d₂ ∣ M) :
    ∃ x ∈ frobeniusFixedSubfield F 2 d₂, x ∉ frobeniusFixedSubfield F 2 d₁ := by
  by_contra hall
  push Not at hall
  let ι : frobeniusFixedSubfield F 2 d₂ → frobeniusFixedSubfield F 2 d₁ :=
    fun ⟨x, hx⟩ ↦ ⟨x, hall x hx⟩
  have hinj : Function.Injective ι := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg (fun z : frobeniusFixedSubfield F 2 d₁ ↦ (z : F)) h)
  have hle : Nat.card (frobeniusFixedSubfield F 2 d₂) ≤
      Nat.card (frobeniusFixedSubfield F 2 d₁) :=
    Nat.card_le_card_of_injective ι hinj
  rw [natCard_frobeniusFixedSubfield_of_dvd hcard hd₂,
    natCard_frobeniusFixedSubfield_of_dvd hcard hd₁] at hle
  have hpow_lt : 2 ^ d₁ < 2 ^ d₂ := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
  omega

end TraceSum

/-! ### 3. Liang's Affine $p$-Linearized Trinomial Root Lemma -/

section LiangTrinomial

/-- **Liang's trinomial root lemma** (`\label{L1}`, [Liang 1978]): over a finite field $F$ of
prime characteristic $p$ and cardinality $q = p^t$, for every $i \in \mathbb{N}$,
$\alpha \in F^\times$, and $\beta \in F$, the trinomial $X^{p^i} - \alpha X - \beta$ has either
$0$, $1$, or $p^{\gcd(i, t)}$ roots in $F$. -/
theorem trinomial_root_card_eq {F : Type*} [Field F] [Finite F] {p t : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Nat.card F = p ^ t) (i : ℕ)
    {α : F} (hα : α ≠ 0) (β : F) :
    Nat.card {x : F // x ^ p ^ i - α * x - β = 0} = 0 ∨
      Nat.card {x : F // x ^ p ^ i - α * x - β = 0} = 1 ∨
      Nat.card {x : F // x ^ p ^ i - α * x - β = 0} = p ^ Nat.gcd i t := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  by_cases hex : ∃ x₀ : F, x₀ ^ p ^ i - α * x₀ - β = 0
  · right
    rcases hex with ⟨x₀, hx₀⟩
    have hshift : ∀ x : F, x ^ p ^ i - α * x - β = 0 ↔
        (x - x₀) ^ p ^ i - α * (x - x₀) = 0 := fun x ↦ by
      rw [sub_pow_expChar_pow]
      have hlin : x ^ p ^ i - α * x - β - (x₀ ^ p ^ i - α * x₀ - β) =
          x ^ p ^ i - x₀ ^ p ^ i - α * (x - x₀) := by ring
      rw [hx₀, sub_zero] at hlin
      rw [← hlin]
    have hequiv₁ : {x : F // x ^ p ^ i - α * x - β = 0} ≃
        {z : F // z ^ p ^ i - α * z = 0} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, (hshift x).mp hx⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z + x₀, (hshift (z + x₀)).mpr (by simpa using hz)⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z x₀) }
    rw [Nat.card_congr hequiv₁]
    by_cases hnz : ∃ z₀ : F, z₀ ≠ 0 ∧ z₀ ^ p ^ i - α * z₀ = 0
    · right
      rcases hnz with ⟨z₀, hz₀_ne, hz₀⟩
      have hz₀_pow : z₀ ^ p ^ i = α * z₀ := sub_eq_zero.mp hz₀
      have hαz₀ : α * z₀ ≠ 0 := mul_ne_zero hα hz₀_ne
      have hmul_iff : ∀ y : F, (y * z₀) ^ p ^ i - α * (y * z₀) = 0 ↔
          y ∈ IntermediateField.frobeniusPow (ZMod p) F i := fun y ↦ by
        rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, mul_pow, hz₀_pow,
          show y ^ p ^ i * (α * z₀) - α * (y * z₀) = (y ^ p ^ i - y) * (α * z₀) by ring,
          mul_eq_zero, or_iff_left hαz₀, sub_eq_zero]
      have hequiv₂ : IntermediateField.frobeniusPow (ZMod p) F i ≃
          {z : F // z ^ p ^ i - α * z = 0} :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨y * z₀, (hmul_iff y).mpr hy⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z * z₀⁻¹, (hmul_iff (z * z₀⁻¹)).mp
            (by simpa [inv_mul_cancel_right₀ hz₀_ne] using hz)⟩
          left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_inv_cancel_right₀ hz₀_ne y)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (inv_mul_cancel_right₀ hz₀_ne z) }
      have hfinrank : Module.finrank (ZMod p) F = t := by
        have hcard' := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
        rw [hcard, Nat.card_zmod] at hcard'
        exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard'.symm
      rw [← Nat.card_congr hequiv₂, IntermediateField.natCard_frobeniusPow, Nat.card_zmod,
        hfinrank]
    · left
      push Not at hnz
      rw [Nat.card_eq_one_iff_exists]
      have h0 : (0 : F) ^ p ^ i - α * 0 = 0 := by
        rw [zero_pow (pow_pos (Fact.out : p.Prime).pos i).ne', mul_zero, sub_zero]
      refine ⟨⟨0, h0⟩, fun ⟨z, hz⟩ ↦ Subtype.ext ?_⟩
      exact by_contra fun h ↦ hnz z h hz
  · left
    push Not at hex
    rw [Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨x, hx⟩ ↦ hex x hx⟩

/-- Polynomial `roots.card` formulation of Liang's trinomial root lemma. -/
theorem trinomial_polynomial_roots_card_eq {F : Type*} [Field F] [Finite F] {p t i : ℕ}
    [Fact p.Prime] [CharP F p] (hcard : Nat.card F = p ^ t) (hi : 0 < i)
    {α : F} (hα : α ≠ 0) (β : F) :
    (X ^ p ^ i - C α * X - C β : F[X]).roots.card = 0 ∨
      (X ^ p ^ i - C α * X - C β : F[X]).roots.card = 1 ∨
      (X ^ p ^ i - C α * X - C β : F[X]).roots.card = p ^ Nat.gcd i t := by
  classical
  let _ := Fintype.ofFinite F
  let P : F[X] := X ^ p ^ i - C α * X - C β
  have hP_deriv : derivative P = -C α := by
    have hpow : derivative (X ^ p ^ i : F[X]) = 0 := by
      rw [derivative_X_pow, Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow hi.ne', map_zero,
        zero_mul]
    simp [P, hpow]
  have hP_ne : P ≠ 0 := fun h0 ↦
    hα (by simpa [h0, hP_deriv] using congrArg (fun q : F[X] ↦ q.coeff 0) hP_deriv)
  have hsep : P.Separable := by
    change IsCoprime P (derivative P)
    rw [hP_deriv]
    exact ⟨0, -C α⁻¹, by simp [← map_mul, inv_mul_cancel₀ hα]⟩
  have hnodup : P.roots.Nodup := nodup_roots hsep
  have hcard_eq : P.roots.card = Nat.card {x : F // x ^ p ^ i - α * x - β = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Multiset.toFinset_card_of_nodup hnodup]
    congr 1
    ext x
    simp [P, mem_roots hP_ne, IsRoot.def]
  rw [hcard_eq]
  exact trinomial_root_card_eq hcard i hα β

/-- Over a characteristic-$2$ finite field $F$ of cardinality $2^t$ with $\gcd(i, t) = 1$,
for any $\alpha \ne 0$ and $\beta \in F$, the trinomial $x^{2^i} + \alpha x + \beta = 0$ has at
most $2$ roots in $F$. -/
theorem trinomial_root_card_le_two_of_char_two {F : Type*} [Field F] [Finite F] [CharP F 2]
    {t i : ℕ} (hcard : Nat.card F = 2 ^ t) (hcop : Nat.Coprime i t)
    {α : F} (hα : α ≠ 0) (β : F) :
    Nat.card {x : F // x ^ 2 ^ i + α * x + β = 0} ≤ 2 := by
  have hrew : ∀ x : F, x ^ 2 ^ i + α * x + β = x ^ 2 ^ i - α * x - β := fun x ↦ by
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
  simp_rw [hrew]
  rcases trinomial_root_card_eq (p := 2) hcard i hα β with h0 | h1 | hd
  · omega
  · omega
  · rw [hd, hcop.gcd_eq_one, pow_one]

/-- Inside an ambient characteristic-$2$ finite field $F$ of cardinality $(2^t)^{2n}$, for any
$\alpha, \beta \in \mathbb{F}_q$ ($q = 2^t$) with $\alpha \ne 0$ and $\gcd(i, t) = 1$,
the equation $v^{2^i} + \alpha v + \beta = 0$ has at most $2$ solutions $v \in \mathbb{F}_q$. -/
theorem frobeniusFixedSubfield_trinomial_root_card_le_two {F : Type*} [Field F] [Finite F]
    [CharP F 2] {t n i : ℕ} (hcop : Nat.Coprime i t)
    (hcard : Nat.card F = (2 ^ t) ^ (2 * n))
    {α β : F} (hα_mem : α ∈ frobeniusFixedSubfield F 2 t) (hα : α ≠ 0)
    (hβ_mem : β ∈ frobeniusFixedSubfield F 2 t) :
    Nat.card {v : F // v ∈ frobeniusFixedSubfield F 2 t ∧
      v ^ 2 ^ i + α * v + β = 0} ≤ 2 := by
  let E := frobeniusFixedSubfield F 2 t
  have _ : Finite E := Subtype.finite
  have hcard' : Nat.card F = 2 ^ (t * (2 * n)) := by rw [hcard, ← pow_mul]
  have hcardE : Nat.card E = 2 ^ t :=
    natCard_frobeniusFixedSubfield_of_dvd hcard' (dvd_mul_right t (2 * n))
  let αE : E := ⟨α, hα_mem⟩
  let βE : E := ⟨β, hβ_mem⟩
  have hαE : αE ≠ 0 := fun h ↦ hα (congrArg Subtype.val h)
  have hequiv : {v : F // v ∈ E ∧ v ^ 2 ^ i + α * v + β = 0} ≃
      {x : E // x ^ 2 ^ i + αE * x + βE = 0} :=
    { toFun := fun ⟨v, hv, heq⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext heq⟩
      invFun := fun ⟨⟨v, hv⟩, heq⟩ ↦ ⟨v, hv, congrArg Subtype.val heq⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv]
  exact trinomial_root_card_le_two_of_char_two hcardE hcop hαE βE

end LiangTrinomial

end Papers.arxiv_2208_01004
