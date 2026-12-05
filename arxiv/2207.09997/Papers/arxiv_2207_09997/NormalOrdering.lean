module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate r-stirling numbers via boson operators", arXiv:2207.09997,
   https://arxiv.org/abs/2207.09997, DOI: https://doi.org/10.1134/S1061920822040094. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09997.DegenerateRStirling
public import Papers.arxiv_2207_09997.BosonOperators

/-!
# Normal Ordering and Formal Differential Identities for Degenerate $r$-Stirling Numbers

This module formalizes the formal power-series differential operator expansions and bosonic
normal-ordering and inversion identities involving degenerate $r$-Stirling numbers of both kinds in
standard Lean axioms.

Every operator identity is proved in full generality for any bosonic pair $a, a^+ \in B$ satisfying
$a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$, and specialized unconditionally both to the
concrete Fock-space operators `bosonAnnihilate`, `bosonCreate`, and `bosonNumber` on `FockSpace`
(with $\lambda \in \mathbb{C}$ and $\lambda \in \mathbb{R}$) and to the universal Weyl-algebra
generators `weylAnnihilate R`, `weylCreate R`, and `weylNumber R` in `WeylAlgebra R Unit`, alongside
both $\mathbb{N}$-indexed and $\mathbb{Z}$-indexed formulations.

## Main declarations

- `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_add_eq_sum`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_add_apply_eq_sum`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_add_apply_complex_eq_sum`: normal-ordered
  formal differential expansion $(X D + r)_{n, \lambda} f = \sum_{k=0}^{n}
  {n + r \brace k + r}_{r, \lambda} X^k D^k f$ in $\mathrm{End}_R(R\llbracket X \rrbracket)$,
  $R\llbracket X \rrbracket$, and $\mathbb{C}\llbracket X \rrbracket$.
- `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_X_pow_mul_eq_sum`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc`:
  degenerate Euler-operator expansions of $(X D)_{m, \lambda} (X^r f)$,
  $(X D)_{m - r, \lambda} (X^r f)$, and $(X D)_{m - r, \lambda} (X^r D^r f)$ in
  $\mathbb{N}$-indexed, $\mathbb{Z}$-indexed, and $\mathbb{C}\llbracket X \rrbracket$ forms.
- `Papers.arxiv_2207_09997.psMulX_pow_mul_psDeriv_pow_eq_sum_unsignedDegRStirlingFirst`,
  `Papers.arxiv_2207_09997.X_pow_mul_psDeriv_pow_apply_eq_sum`: inverse formal differential
  expansion $X^k D^k f = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
  (X D + r)_{m, \lambda} f$.
- `Papers.arxiv_2207_09997.algDegDescFactorial_number_add_eq_sum`,
  `Papers.arxiv_2207_09997.create_intertwining_and_normal_ordering`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_bosonNumber_add_eq_sum`,
  `Papers.arxiv_2207_09997.bosonCreate_intertwining_and_normal_ordering`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_weylNumber_add_eq_sum`: bosonic normal ordering of
  $(a^+ a + r)_{n, \lambda}$ and creation-operator intertwining in associative algebras, Fock space,
  and the one-mode Weyl algebra.
- `Papers.arxiv_2207_09997.algDegDescFactorial_number_mul_create_pow_eq_sum`,
  `algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum`,
  `Papers.arxiv_2207_09997.algDegDescFactorial_weylNumber_mul_weylCreate_pow_eq_sum`: normal
  ordering of $(a^+ a)_{m, \lambda} (a^+)^r$ and $(a^+ a)_{m - r, \lambda} (a^+)^r a^r$.
- `Papers.arxiv_2207_09997.create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst`,
  `Papers.arxiv_2207_09997.create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc`,
  `Papers.arxiv_2207_09997.bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum`,
  `Papers.arxiv_2207_09997.bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc`,
  `Papers.arxiv_2207_09997.weylCreate_pow_mul_weylAnnihilate_pow_eq_sum`: inverse normal-ordering
  expansions of $(a^+)^k a^k$ and $(a^+)^{k - r} a^{k - r}$ in terms of
  $(\hat{n} + r)_{m, \lambda}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2207.09997v1`):

- Section 2, Eqs. (15)--(18) and Theorem 1 (`main.tex:188--221`):
  `algDegDescFactorial_psEuler_X_pow_mul_eq_sum`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc`,
  `algDegDescFactorial_psEuler_X_pow_mul_eq_sum_int`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc_int`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc_int`,
  `algDegDescFactorial_psEuler_X_pow_mul_complex_eq_sum`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_complex_eq_sum_Icc`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_complex_eq_sum_Icc`,
  `algDegDescFactorial_psEuler_X_pow_mul_complex_eq_sum_int`,
  `algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_complex_eq_sum_Icc_int`.
- Section 2, Corollary 2 (`main.tex:224--233`):
  `algDegDescFactorial_number_mul_create_pow_eq_sum`,
  `algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc`,
  `algDegDescFactorial_number_mul_create_pow_eq_sum_int`,
  `algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc_int`,
  `algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum`,
  `algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc`,
  `algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_real_eq_sum`,
  `algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_real_eq_sum_Icc`,
  `algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum_int`,
  `algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc_int`,
  `algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_real_eq_sum_int`,
  `algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_real_eq_sum_Icc_int`,
  `algDegDescFactorial_weylNumber_mul_weylCreate_pow_eq_sum`,
  `algDegDescFactorial_weylNumber_sub_mul_create_annihilate_pow_eq_sum_Icc`,
  `algDegDescFactorial_weylNumber_mul_weylCreate_pow_eq_sum_int`,
  `algDegDescFactorial_weylNumber_sub_mul_create_annihilate_pow_eq_sum_Icc_int`.
- Section 2, Eqs. (21)--(22) and Theorem 3 (`main.tex:246--259`):
  `psMulX_pow_mul_psDeriv_pow_eq_sum_unsignedDegRStirlingFirst`,
  `X_pow_mul_psDeriv_pow_apply_eq_sum`, `X_pow_mul_psDeriv_pow_apply_eq_sum_int`,
  `X_pow_mul_psDeriv_pow_apply_complex_eq_sum`, `X_pow_mul_psDeriv_pow_apply_complex_eq_sum_int`.
- Section 2, Eqs. (23)--(24) and Theorem 4 (`main.tex:260--280`):
  `create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst`,
  `create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_algebraMap`,
  `create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc`,
  `create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_int`,
  `create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc_int`,
  `create_pow_mul_annihilate_pow_inversions_int`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum_algebraMap`,
  `bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_real_eq_sum`,
  `bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_real_eq_sum_Icc`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum_int`,
  `bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc_int`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_inversions_int`,
  `bosonCreate_pow_mul_bosonAnnihilate_pow_inversions_real_int`,
  `weylCreate_pow_mul_weylAnnihilate_pow_eq_sum`,
  `weylCreate_pow_sub_mul_weylAnnihilate_pow_sub_eq_sum_Icc`,
  `weylCreate_pow_mul_weylAnnihilate_pow_eq_sum_int`,
  `weylCreate_pow_sub_mul_weylAnnihilate_pow_sub_eq_sum_Icc_int`,
  `weylCreate_pow_mul_weylAnnihilate_pow_inversions_int`.
- Section 2, Eqs. (25)--(26) and Theorem 5 (`main.tex:281--294`):
  `algDegDescFactorial_psEuler_add_eq_sum`, `algDegDescFactorial_psEuler_add_apply_eq_sum`,
  `algDegDescFactorial_psEuler_add_apply_eq_sum_int`,
  `algDegDescFactorial_psEuler_add_apply_complex_eq_sum`,
  `algDegDescFactorial_psEuler_add_apply_complex_eq_sum_int`.
- Section 2, Eqs. (28)--(30) and Theorem 6 (`main.tex:295--317`):
  `algDegDescFactorial_number_add_eq_sum`,
  `algDegDescFactorial_number_add_algebraMap_nat_eq_sum`,
  `create_intertwining_and_normal_ordering`,
  `algDegDescFactorial_number_add_eq_sum_int`,
  `create_intertwining_and_normal_ordering_int`,
  `algDegDescFactorial_bosonNumber_add_eq_sum`,
  `algDegDescFactorial_bosonNumber_add_algebraMap_nat_eq_sum`,
  `bosonCreate_intertwining_and_normal_ordering`,
  `algDegDescFactorial_bosonNumber_add_real_eq_sum`,
  `bosonCreate_intertwining_and_normal_ordering_real`,
  `algDegDescFactorial_bosonNumber_add_eq_sum_int`,
  `bosonCreate_intertwining_and_normal_ordering_int`,
  `bosonCreate_intertwining_and_normal_ordering_real_int`,
  `algDegDescFactorial_weylNumber_add_eq_sum`,
  `weylCreate_intertwining_and_normal_ordering`,
  `algDegDescFactorial_weylNumber_add_eq_sum_int`,
  `weylCreate_intertwining_and_normal_ordering_int`.

## Formalization Notes

None in the formal power-series differential and bosonic normal-ordering identities formalized in
this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_09997

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Internal interval-reindexing helpers -/

private lemma sum_range_sub_eq_sum_Icc {M : Type*} [AddCommMonoid M] {r m : ℕ} (hmr : r ≤ m)
    (h : ℕ → M) :
    ∑ j ∈ Finset.range (m - r + 1), h j = ∑ l ∈ Finset.Icc r m, h (l - r) := by
  refine Finset.sum_bij (fun j _ ↦ j + r) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - r, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel]

private lemma sum_Icc_zero_natCast {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℤ → M) :
    ∑ l ∈ Finset.Icc (0 : ℤ) (m : ℤ), g l = ∑ l ∈ Finset.range (m + 1), g (l : ℤ) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc]
    omega
  · intro l₁ _ l₂ _ heq
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma sum_Icc_natCast {M : Type*} [AddCommMonoid M] (r m : ℕ) (g : ℤ → M) :
    ∑ l ∈ Finset.Icc (r : ℤ) (m : ℤ), g l = ∑ l ∈ Finset.Icc r m, g (l : ℤ) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ (l : ℤ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    omega
  · intro l₁ _ l₂ _ heq
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    exact ⟨z.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro _ _
    rfl

private lemma degRStirlingFirst_add_add_eq_neg_one_pow_mul_unsigned {R : Type*} [CommRing R]
    (r : ℕ) (lam : R) (k m : ℕ) :
    degRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r) =
      (-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r) := by
  rw [degRStirlingFirst_def,
    show (((k : ℤ) + (r : ℤ)) - ((m : ℤ) + (r : ℤ))).toNat = k - m by omega]

private lemma lift_eq_sum_Icc_zero_int {M : Type*} [AddCommMonoid M] {m r : ℤ} (hm : 0 ≤ m)
    (hr : 0 ≤ r) (L : ℕ → ℕ → M) (F : ℕ → ℕ → ℕ → M)
    (hnat : ∀ a b : ℕ, L a b = ∑ l ∈ Finset.range (a + 1), F a b l) (G : ℤ → M)
    (hG : ∀ l ∈ Finset.Icc 0 m, G l = F m.toNat r.toNat l.toNat) :
    L m.toNat r.toNat = ∑ l ∈ Finset.Icc 0 m, G l := by
  lift m to ℕ using hm
  lift r to ℕ using hr
  rw [Finset.sum_congr rfl hG, Int.toNat_natCast, Int.toNat_natCast, sum_Icc_zero_natCast,
    hnat m r]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Int.toNat_natCast]

private lemma lift_eq_sum_Icc_int {M : Type*} [AddCommMonoid M] {r m : ℤ} (hr : 0 ≤ r)
    (hmr : r ≤ m) (L : ℕ → ℕ → M) (F : ℕ → ℕ → ℕ → M)
    (hnat : ∀ {a b : ℕ}, a ≤ b → L (b - a) a = ∑ l ∈ Finset.Icc a b, F a b l) (G : ℤ → M)
    (hG : ∀ l ∈ Finset.Icc r m, G l = F r.toNat m.toNat l.toNat) :
    L (m - r).toNat r.toNat = ∑ l ∈ Finset.Icc r m, G l := by
  have hm : 0 ≤ m := le_trans hr hmr
  lift m to ℕ using hm
  lift r to ℕ using hr
  have hmr_nat : r ≤ m := by omega
  rw [Finset.sum_congr rfl hG, Int.toNat_natCast, Int.toNat_natCast,
    show ((m : ℤ) - (r : ℤ)).toNat = m - r by omega, sum_Icc_natCast, hnat hmr_nat]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Int.toNat_natCast]

/-! ### 2. Shifted Euler-operator differential identities -/

section PowerSeriesIdentities

variable {R : Type*} [CommRing R]

/-- Normal-ordered operator expansion
$(X D + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} X^k D^k$ in
$\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem algDegDescFactorial_psEuler_add_eq_sum (lam : R) (r n : ℕ) :
    algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
          (psMulX R ^ k * psDeriv R ^ k) := by
  have hcast : (r : R[X]) = C (r : R) := (C_eq_natCast r).symm
  rw [algDegDescFactorial_def, ← aeval_comp_X_add_natCast, hcast,
    shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, ← Algebra.smul_def, ← psMulX_pow_mul_psDeriv_pow_eq_aeval]

/-- Pointwise formal power-series expansion
$(X D + r)_{n, \lambda} f = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} X^k D^k f$ in
$R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem algDegDescFactorial_psEuler_add_apply_eq_sum (lam : R) (r n : ℕ) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) n) f =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
          (PowerSeries.X ^ k * (psDeriv R ^ k) f) := by
  have h := LinearMap.congr_fun (algDegDescFactorial_psEuler_add_eq_sum lam r n) f
  rw [LinearMap.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [LinearMap.smul_apply, mul_apply_eq_comp, psMulX_pow_apply]

/-- Integer-indexed formal power-series expansion of $(X D + r)_{n, \lambda} f$ for $n, r \in
\mathbb{Z}$ with $0 \le n$ and $0 \le r$. -/
theorem algDegDescFactorial_psEuler_add_apply_eq_sum_int (lam : R) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R + (r.toNat : Module.End R R⟦X⟧)) n.toNat) f =
      ∑ k ∈ Finset.Icc 0 n,
        degRStirlingSecond r.toNat lam (n + r) (k + r) •
          (PowerSeries.X ^ k.toNat * (psDeriv R ^ k.toNat) f) := by
  lift n to ℕ using hn
  lift r to ℕ using hr
  simp only [Int.toNat_natCast, sum_Icc_zero_natCast]
  exact algDegDescFactorial_psEuler_add_apply_eq_sum lam r n f

/-- Complex formal power-series specialization of $(X D + r)_{n, \lambda} f =
\sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} X^k D^k f$ for $\lambda \in \mathbb{R}$ and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_add_apply_complex_eq_sum (lam : ℝ) (r n : ℕ) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ + (r : Module.End ℂ ℂ⟦X⟧)) n) f =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r (lam : ℂ) ((n : ℤ) + r) ((k : ℤ) + r) •
          (PowerSeries.X ^ k * (psDeriv ℂ ^ k) f) :=
  algDegDescFactorial_psEuler_add_apply_eq_sum (lam : ℂ) r n f

/-- Integer-indexed complex formal power-series specialization of $(X D + r)_{n, \lambda} f$ for
$\lambda \in \mathbb{R}$, $n, r \in \mathbb{Z}$ with $0 \le n, r$, and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_add_apply_complex_eq_sum_int (lam : ℝ) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ + (r.toNat : Module.End ℂ ℂ⟦X⟧)) n.toNat) f =
      ∑ k ∈ Finset.Icc 0 n,
        degRStirlingSecond r.toNat (lam : ℂ) (n + r) (k + r) •
          (PowerSeries.X ^ k.toNat * (psDeriv ℂ ^ k.toNat) f) :=
  algDegDescFactorial_psEuler_add_apply_eq_sum_int (lam : ℂ) hn hr f

/-! ### 3. Degenerate Euler-operator action on monomial-multiplied power series -/

/-- Formal power-series identity
$(X D)_{m, \lambda} (X^r f) = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} X^{l + r} D^l f$
in $R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem algDegDescFactorial_psEuler_X_pow_mul_eq_sum (lam : R) (m r : ℕ) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) m) (PowerSeries.X ^ r * f) =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r lam ((m : ℤ) + r) ((l : ℤ) + r) •
          (PowerSeries.X ^ (l + r) * (psDeriv R ^ l) f) := by
  rw [← X_pow_mul_algDegDescFactorial_psEuler_add_apply,
    algDegDescFactorial_psEuler_add_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, ← mul_assoc, ← pow_add, add_comm r l]

/-- Shifted-index formal power-series identity
$(X D)_{m - r, \lambda} (X^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^{l - r} f$
for $r \le m$ in $R\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc (lam : R) {m r : ℕ} (hmr : r ≤ m)
    (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) (m - r)) (PowerSeries.X ^ r * f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r lam (m : ℤ) (l : ℤ) •
          (PowerSeries.X ^ l * (psDeriv R ^ (l - r)) f) := by
  rw [algDegDescFactorial_psEuler_X_pow_mul_eq_sum, sum_range_sub_eq_sum_Icc hmr]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hrl : r ≤ l := (Finset.mem_Icc.mp hl).1
  rw [show ((m - r : ℕ) : ℤ) + (r : ℤ) = (m : ℤ) by omega,
    show ((l - r : ℕ) : ℤ) + (r : ℤ) = (l : ℤ) by omega, Nat.sub_add_cancel hrl]

/-- Formal power-series identity
$(X D)_{m - r, \lambda} (X^r D^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^l f$
for $r \le m$ in $R\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc (lam : R) {m r : ℕ}
    (hmr : r ≤ m) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) (m - r)) (PowerSeries.X ^ r * (psDeriv R ^ r) f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r lam (m : ℤ) (l : ℤ) •
          (PowerSeries.X ^ l * (psDeriv R ^ l) f) := by
  rw [algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc lam hmr]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hrl : r ≤ l := (Finset.mem_Icc.mp hl).1
  rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hrl]

/-- Integer-indexed formal power-series identity
$(X D)_{m, \lambda} (X^r f) = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} X^{l + r} D^l f$
for $m, r \in \mathbb{Z}$ with $0 \le m$ and $0 \le r$. -/
theorem algDegDescFactorial_psEuler_X_pow_mul_eq_sum_int (lam : R) {m r : ℤ} (hm : 0 ≤ m)
    (hr : 0 ≤ r) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) m.toNat) (PowerSeries.X ^ r.toNat * f) =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat lam (m + r) (l + r) •
          (PowerSeries.X ^ (l + r).toNat * (psDeriv R ^ l.toNat) f) :=
  lift_eq_sum_Icc_zero_int hm hr
    (fun a b ↦ (algDegDescFactorial lam (psEuler R) a) (PowerSeries.X ^ b * f))
    (fun a b l ↦ degRStirlingSecond b lam ((a : ℤ) + b) ((l : ℤ) + b) •
      (PowerSeries.X ^ (l + b) * (psDeriv R ^ l) f))
    (fun a b ↦ algDegDescFactorial_psEuler_X_pow_mul_eq_sum lam a b f) _ fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show (m.toNat : ℤ) + r.toNat = m + r by omega,
        show (l.toNat : ℤ) + r.toNat = l + r by omega,
        show (l + r).toNat = l.toNat + r.toNat by omega]

/-- Integer-indexed shifted formal power-series identity
$(X D)_{m - r, \lambda} (X^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^{l - r} f$
for $m, r \in \mathbb{Z}$ with $0 \le r \le m$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc_int (lam : R) {m r : ℤ}
    (hr : 0 ≤ r) (hmr : r ≤ m) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) (m - r).toNat) (PowerSeries.X ^ r.toNat * f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat lam m l •
          (PowerSeries.X ^ l.toNat * (psDeriv R ^ (l - r).toNat) f) :=
  lift_eq_sum_Icc_int hr hmr
    (fun d b ↦ (algDegDescFactorial lam (psEuler R) d) (PowerSeries.X ^ b * f))
    (fun a b l ↦ degRStirlingSecond a lam (b : ℤ) (l : ℤ) •
      (PowerSeries.X ^ l * (psDeriv R ^ (l - a)) f))
    (fun hab ↦ algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc lam hab f) _ fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show (m.toNat : ℤ) = m by omega, show (l.toNat : ℤ) = l by omega,
        show (l - r).toNat = l.toNat - r.toNat by omega]

/-- Integer-indexed formal power-series identity
$(X D)_{m - r, \lambda} (X^r D^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^l f$
for $m, r \in \mathbb{Z}$ with $0 \le r \le m$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc_int (lam : R) {m r : ℤ}
    (hr : 0 ≤ r) (hmr : r ≤ m) (f : R⟦X⟧) :
    (algDegDescFactorial lam (psEuler R) (m - r).toNat)
        (PowerSeries.X ^ r.toNat * (psDeriv R ^ r.toNat) f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat lam m l •
          (PowerSeries.X ^ l.toNat * (psDeriv R ^ l.toNat) f) :=
  lift_eq_sum_Icc_int hr hmr
    (fun d b ↦ (algDegDescFactorial lam (psEuler R) d) (PowerSeries.X ^ b * (psDeriv R ^ b) f))
    (fun a b l ↦ degRStirlingSecond a lam (b : ℤ) (l : ℤ) •
      (PowerSeries.X ^ l * (psDeriv R ^ l) f))
    (fun hab ↦ algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc lam hab f) _
    fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show (m.toNat : ℤ) = m by omega, show (l.toNat : ℤ) = l by omega]

/-- Complex formal power-series specialization of
$(X D)_{m, \lambda} (X^r f) = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} X^{l + r} D^l f$
for $\lambda \in \mathbb{R}$ and $f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_X_pow_mul_complex_eq_sum (lam : ℝ) (m r : ℕ) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ) m) (PowerSeries.X ^ r * f) =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r (lam : ℂ) ((m : ℤ) + r) ((l : ℤ) + r) •
          (PowerSeries.X ^ (l + r) * (psDeriv ℂ ^ l) f) :=
  algDegDescFactorial_psEuler_X_pow_mul_eq_sum (lam : ℂ) m r f

/-- Complex formal power-series specialization of
$(X D)_{m - r, \lambda} (X^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^{l - r} f$
for $\lambda \in \mathbb{R}$, $r \le m$, and $f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_complex_eq_sum_Icc (lam : ℝ) {m r : ℕ}
    (hmr : r ≤ m) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ) (m - r)) (PowerSeries.X ^ r * f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r (lam : ℂ) (m : ℤ) (l : ℤ) •
          (PowerSeries.X ^ l * (psDeriv ℂ ^ (l - r)) f) :=
  algDegDescFactorial_psEuler_sub_X_pow_mul_eq_sum_Icc (lam : ℂ) hmr f

/-- Complex formal power-series specialization of
$(X D)_{m - r, \lambda} (X^r D^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^l f$
for $\lambda \in \mathbb{R}$, $r \le m$, and $f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_complex_eq_sum_Icc (lam : ℝ)
    {m r : ℕ} (hmr : r ≤ m) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ) (m - r))
        (PowerSeries.X ^ r * (psDeriv ℂ ^ r) f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r (lam : ℂ) (m : ℤ) (l : ℤ) •
          (PowerSeries.X ^ l * (psDeriv ℂ ^ l) f) :=
  algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc (lam : ℂ) hmr f

/-- Integer-indexed complex formal power-series specialization of
$(X D)_{m, \lambda} (X^r f) = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} X^{l + r} D^l f$
for $\lambda \in \mathbb{R}$, $m, r \in \mathbb{Z}$ with $0 \le m, r$, and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_X_pow_mul_complex_eq_sum_int (lam : ℝ) {m r : ℤ} (hm : 0 ≤ m)
    (hr : 0 ≤ r) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ) m.toNat) (PowerSeries.X ^ r.toNat * f) =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat (lam : ℂ) (m + r) (l + r) •
          (PowerSeries.X ^ (l + r).toNat * (psDeriv ℂ ^ l.toNat) f) :=
  algDegDescFactorial_psEuler_X_pow_mul_eq_sum_int (lam : ℂ) hm hr f

/-- Integer-indexed complex formal power-series specialization of
$(X D)_{m - r, \lambda} (X^r D^r f) = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} X^l D^l f$
for $\lambda \in \mathbb{R}$, $m, r \in \mathbb{Z}$ with $0 \le r \le m$, and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_complex_eq_sum_Icc_int (lam : ℝ)
    {m r : ℤ} (hr : 0 ≤ r) (hmr : r ≤ m) (f : ℂ⟦X⟧) :
    (algDegDescFactorial (lam : ℂ) (psEuler ℂ) (m - r).toNat)
        (PowerSeries.X ^ r.toNat * (psDeriv ℂ ^ r.toNat) f) =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat (lam : ℂ) m l •
          (PowerSeries.X ^ l.toNat * (psDeriv ℂ ^ l.toNat) f) :=
  algDegDescFactorial_psEuler_sub_X_pow_mul_psDeriv_pow_eq_sum_Icc_int (lam : ℂ) hr hmr f

/-! ### 4. Formal differential inversion via unsigned degenerate $r$-Stirling numbers -/

/-- Inverse formal differential operator expansion
$X^k D^k = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda} (X D + r)_{m, \lambda}$
in $\mathrm{End}_R(R\llbracket X \rrbracket)$ over any commutative ring $R$. -/
theorem psMulX_pow_mul_psDeriv_pow_eq_sum_unsignedDegRStirlingFirst (lam : R) (r k : ℕ) :
    psMulX R ^ k * psDeriv R ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) m := by
  have hcast : C (r : R) = (r : R[X]) := C_eq_natCast r
  rw [psMulX_pow_mul_psDeriv_pow_eq_aeval,
    descPochhammer_eq_sum_degRStirlingFirst_mul_shifted r lam, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, ← Algebra.smul_def, hcast, aeval_comp_X_add_natCast,
    ← algDegDescFactorial_def, degRStirlingFirst_add_add_eq_neg_one_pow_mul_unsigned]

/-- Pointwise formal power-series inversion
$X^k D^k f = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
(X D + r)_{m, \lambda} f$ in $R\llbracket X \rrbracket$ over any commutative ring $R$. -/
theorem X_pow_mul_psDeriv_pow_apply_eq_sum (lam : R) (r k : ℕ) (f : R⟦X⟧) :
    PowerSeries.X ^ k * (psDeriv R ^ k) f =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          (algDegDescFactorial lam (psEuler R + (r : Module.End R R⟦X⟧)) m) f := by
  have h := LinearMap.congr_fun
    (psMulX_pow_mul_psDeriv_pow_eq_sum_unsignedDegRStirlingFirst lam r k) f
  rw [mul_apply_eq_comp, psMulX_pow_apply, LinearMap.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [LinearMap.smul_apply]

/-- Integer-indexed formal power-series inversion of $X^k D^k f$ for $k, r \in \mathbb{Z}$ with
$0 \le k$ and $0 \le r$. -/
theorem X_pow_mul_psDeriv_pow_apply_eq_sum_int (lam : R) {k r : ℤ} (hk : 0 ≤ k) (hr : 0 ≤ r)
    (f : R⟦X⟧) :
    PowerSeries.X ^ k.toNat * (psDeriv R ^ k.toNat) f =
      ∑ m ∈ Finset.Icc 0 k,
        ((-1 : R) ^ (k - m).toNat *
          unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
          (algDegDescFactorial lam (psEuler R + (r.toNat : Module.End R R⟦X⟧)) m.toNat) f :=
  lift_eq_sum_Icc_zero_int hk hr
    (fun a b ↦ PowerSeries.X ^ a * (psDeriv R ^ a) f)
    (fun a b m ↦ ((-1 : R) ^ (a - m) *
      unsignedDegRStirlingFirst b lam ((a : ℤ) + b) ((m : ℤ) + b)) •
      (algDegDescFactorial lam (psEuler R + (b : Module.End R R⟦X⟧)) m) f)
    (fun a b ↦ X_pow_mul_psDeriv_pow_apply_eq_sum lam b a f) _ fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [show (k - m).toNat = k.toNat - m.toNat by omega,
        show (k.toNat : ℤ) + r.toNat = k + r by omega,
        show (m.toNat : ℤ) + r.toNat = m + r by omega]

/-- Complex formal power-series specialization of
$X^k D^k f = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
(X D + r)_{m, \lambda} f$ for $\lambda \in \mathbb{R}$ and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem X_pow_mul_psDeriv_pow_apply_complex_eq_sum (lam : ℝ) (r k : ℕ) (f : ℂ⟦X⟧) :
    PowerSeries.X ^ k * (psDeriv ℂ ^ k) f =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - m) *
          unsignedDegRStirlingFirst r (lam : ℂ) ((k : ℤ) + r) ((m : ℤ) + r)) •
          (algDegDescFactorial (lam : ℂ) (psEuler ℂ + (r : Module.End ℂ ℂ⟦X⟧)) m) f :=
  X_pow_mul_psDeriv_pow_apply_eq_sum (lam : ℂ) r k f

/-- Integer-indexed complex formal power-series specialization of $X^k D^k f$ for
$\lambda \in \mathbb{R}$, $k, r \in \mathbb{Z}$ with $0 \le k, r$, and
$f \in \mathbb{C}\llbracket X \rrbracket$. -/
theorem X_pow_mul_psDeriv_pow_apply_complex_eq_sum_int (lam : ℝ) {k r : ℤ} (hk : 0 ≤ k)
    (hr : 0 ≤ r) (f : ℂ⟦X⟧) :
    PowerSeries.X ^ k.toNat * (psDeriv ℂ ^ k.toNat) f =
      ∑ m ∈ Finset.Icc 0 k,
        ((-1 : ℂ) ^ (k - m).toNat *
          unsignedDegRStirlingFirst r.toNat (lam : ℂ) (k + r) (m + r)) •
          (algDegDescFactorial (lam : ℂ) (psEuler ℂ + (r.toNat : Module.End ℂ ℂ⟦X⟧)) m.toNat) f :=
  X_pow_mul_psDeriv_pow_apply_eq_sum_int (lam : ℂ) hk hr f

end PowerSeriesIdentities

/-! ### 5. Bosonic normal ordering of shifted number-operator powers -/

section BosonShiftedNormalOrdering

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- Normal ordering
$(a^+ a + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} (a^+)^k a^k$
for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_add_eq_sum {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r n : ℕ) :
    algDegDescFactorial lam (aPlus * a + (r : B)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) • (aPlus ^ k * a ^ k) := by
  have hcast : (r : R[X]) = C (r : R) := (C_eq_natCast r).symm
  rw [algDegDescFactorial_def, ← aeval_comp_X_add_natCast, hcast,
    shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, ← Algebra.smul_def,
    aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow hcomm k]

/-- Normal ordering of $(a^+ a + \mathrm{algebraMap}(r))_{n, \lambda}$ for any bosonic pair
$a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_add_algebraMap_nat_eq_sum {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r n : ℕ) :
    algDegDescFactorial lam (aPlus * a + algebraMap R B (r : R)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) • (aPlus ^ k * a ^ k) := by
  rw [map_natCast]
  exact algDegDescFactorial_number_add_eq_sum hcomm lam r n

/-- Combined creation-operator intertwining $(a^+)^r (a^+ a + r)_{n, \lambda} =
(a^+ a)_{n, \lambda} (a^+)^r$ and normal ordering $(a^+ a + r)_{n, \lambda} =
\sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} (a^+)^k a^k$ in an associative $R$-algebra $B$. -/
theorem create_intertwining_and_normal_ordering {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r n : ℕ) :
    aPlus ^ r * algDegDescFactorial lam (aPlus * a + (r : B)) n =
        algDegDescFactorial lam (aPlus * a) n * aPlus ^ r ∧
      algDegDescFactorial lam (aPlus * a + (r : B)) n =
        ∑ k ∈ Finset.range (n + 1),
          degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) • (aPlus ^ k * a ^ k) :=
  ⟨create_pow_mul_algDegDescFactorial_number_add hcomm lam r n,
    algDegDescFactorial_number_add_eq_sum hcomm lam r n⟩

/-- Integer-indexed normal ordering of $(a^+ a + r)_{n, \lambda}$ in an associative $R$-algebra $B$
for $n, r \in \mathbb{Z}$ with $0 \le n$ and $0 \le r$. -/
theorem algDegDescFactorial_number_add_eq_sum_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {n r : ℤ} (hn : 0 ≤ n) (hr : 0 ≤ r) :
    algDegDescFactorial lam (aPlus * a + (r.toNat : B)) n.toNat =
      ∑ k ∈ Finset.Icc 0 n,
        degRStirlingSecond r.toNat lam (n + r) (k + r) • (aPlus ^ k.toNat * a ^ k.toNat) := by
  lift n to ℕ using hn
  lift r to ℕ using hr
  simp only [Int.toNat_natCast, sum_Icc_zero_natCast]
  exact algDegDescFactorial_number_add_eq_sum hcomm lam r n

/-- Integer-indexed creation-operator intertwining and normal ordering of
$(a^+ a + r)_{n, \lambda}$ in an associative $R$-algebra $B$ for $0 \le n$ and $0 \le r$. -/
theorem create_intertwining_and_normal_ordering_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {n r : ℤ} (hn : 0 ≤ n) (hr : 0 ≤ r) :
    aPlus ^ r.toNat * algDegDescFactorial lam (aPlus * a + (r.toNat : B)) n.toNat =
        algDegDescFactorial lam (aPlus * a) n.toNat * aPlus ^ r.toNat ∧
      algDegDescFactorial lam (aPlus * a + (r.toNat : B)) n.toNat =
        ∑ k ∈ Finset.Icc 0 n,
          degRStirlingSecond r.toNat lam (n + r) (k + r) • (aPlus ^ k.toNat * a ^ k.toNat) :=
  ⟨create_pow_mul_algDegDescFactorial_number_add hcomm lam r.toNat n.toNat,
    algDegDescFactorial_number_add_eq_sum_int hcomm lam hn hr⟩

/-- Unconditional Fock-space normal ordering
$(\hat{n} + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} (a^+)^k a^k$
on `FockSpace` for $\lambda \in \mathbb{C}$. -/
theorem algDegDescFactorial_bosonNumber_add_eq_sum (lam : ℂ) (r n : ℕ) :
    algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
          (bosonCreate ^ k * bosonAnnihilate ^ k) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_add_eq_sum bosonAnnihilate_mul_bosonCreate_sub lam r n

/-- Unconditional Fock-space normal ordering of
$(\hat{n} + \mathrm{algebraMap}(r))_{n, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{C}$. -/
theorem algDegDescFactorial_bosonNumber_add_algebraMap_nat_eq_sum (lam : ℂ) (r n : ℕ) :
    algDegDescFactorial lam
        (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) (r : ℂ)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
          (bosonCreate ^ k * bosonAnnihilate ^ k) := by
  rw [map_natCast]
  exact algDegDescFactorial_bosonNumber_add_eq_sum lam r n

/-- Unconditional Fock-space creation intertwining and normal ordering of
$(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{C}$. -/
theorem bosonCreate_intertwining_and_normal_ordering (lam : ℂ) (r n : ℕ) :
    bosonCreate ^ r * algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) n =
        algDegDescFactorial lam bosonNumber n * bosonCreate ^ r ∧
      algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) n =
        ∑ k ∈ Finset.range (n + 1),
          degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
            (bosonCreate ^ k * bosonAnnihilate ^ k) :=
  ⟨bosonCreate_pow_mul_algDegDescFactorial_bosonNumber_add lam r n,
    algDegDescFactorial_bosonNumber_add_eq_sum lam r n⟩

/-- Unconditional Fock-space normal ordering of $(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for
$\lambda \in \mathbb{R}$. -/
theorem algDegDescFactorial_bosonNumber_add_real_eq_sum (lam : ℝ) (r n : ℕ) :
    algDegDescFactorial (lam : ℂ) (bosonNumber + (r : Module.End ℂ FockSpace)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r (lam : ℂ) ((n : ℤ) + r) ((k : ℤ) + r) •
          (bosonCreate ^ k * bosonAnnihilate ^ k) :=
  algDegDescFactorial_bosonNumber_add_eq_sum (lam : ℂ) r n

/-- Unconditional Fock-space creation intertwining and normal ordering of
$(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{R}$. -/
theorem bosonCreate_intertwining_and_normal_ordering_real (lam : ℝ) (r n : ℕ) :
    bosonCreate ^ r *
          algDegDescFactorial (lam : ℂ) (bosonNumber + (r : Module.End ℂ FockSpace)) n =
        algDegDescFactorial (lam : ℂ) bosonNumber n * bosonCreate ^ r ∧
      algDegDescFactorial (lam : ℂ) (bosonNumber + (r : Module.End ℂ FockSpace)) n =
        ∑ k ∈ Finset.range (n + 1),
          degRStirlingSecond r (lam : ℂ) ((n : ℤ) + r) ((k : ℤ) + r) •
            (bosonCreate ^ k * bosonAnnihilate ^ k) :=
  bosonCreate_intertwining_and_normal_ordering (lam : ℂ) r n

/-- Integer-indexed Fock-space normal ordering of $(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for
$\lambda \in \mathbb{C}$ and $0 \le n, r$. -/
theorem algDegDescFactorial_bosonNumber_add_eq_sum_int (lam : ℂ) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) :
    algDegDescFactorial lam (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) n.toNat =
      ∑ k ∈ Finset.Icc 0 n,
        degRStirlingSecond r.toNat lam (n + r) (k + r) •
          (bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_add_eq_sum_int bosonAnnihilate_mul_bosonCreate_sub lam hn hr

/-- Integer-indexed Fock-space creation intertwining and normal ordering of
$(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{C}$ and $0 \le n, r$. -/
theorem bosonCreate_intertwining_and_normal_ordering_int (lam : ℂ) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) :
    bosonCreate ^ r.toNat *
          algDegDescFactorial lam (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) n.toNat =
        algDegDescFactorial lam bosonNumber n.toNat * bosonCreate ^ r.toNat ∧
      algDegDescFactorial lam (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) n.toNat =
        ∑ k ∈ Finset.Icc 0 n,
          degRStirlingSecond r.toNat lam (n + r) (k + r) •
            (bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat) :=
  ⟨bosonCreate_pow_mul_algDegDescFactorial_bosonNumber_add lam r.toNat n.toNat,
    algDegDescFactorial_bosonNumber_add_eq_sum_int lam hn hr⟩

/-- Integer-indexed Fock-space creation intertwining and normal ordering of
$(\hat{n} + r)_{n, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{R}$ and $0 \le n, r$. -/
theorem bosonCreate_intertwining_and_normal_ordering_real_int (lam : ℝ) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) :
    bosonCreate ^ r.toNat *
          algDegDescFactorial (lam : ℂ)
            (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) n.toNat =
        algDegDescFactorial (lam : ℂ) bosonNumber n.toNat * bosonCreate ^ r.toNat ∧
      algDegDescFactorial (lam : ℂ) (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) n.toNat =
        ∑ k ∈ Finset.Icc 0 n,
          degRStirlingSecond r.toNat (lam : ℂ) (n + r) (k + r) •
            (bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat) :=
  bosonCreate_intertwining_and_normal_ordering_int (lam : ℂ) hn hr

/-- Unconditional normal ordering
$(\hat{n} + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda} (a^+)^k a^k$
in `WeylAlgebra R Unit` over any commutative ring $R$. -/
theorem algDegDescFactorial_weylNumber_add_eq_sum (lam : R) (r n : ℕ) :
    algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
          (weylCreate R ^ k * weylAnnihilate R ^ k) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_add_eq_sum (weylAnnihilate_mul_weylCreate_sub R) lam r n

/-- Unconditional creation intertwining and normal ordering of $(\hat{n} + r)_{n, \lambda}$ in
`WeylAlgebra R Unit` over any commutative ring $R$. -/
theorem weylCreate_intertwining_and_normal_ordering (lam : R) (r n : ℕ) :
    weylCreate R ^ r * algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) n =
        algDegDescFactorial lam (weylNumber R) n * weylCreate R ^ r ∧
      algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) n =
        ∑ k ∈ Finset.range (n + 1),
          degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) •
            (weylCreate R ^ k * weylAnnihilate R ^ k) :=
  ⟨weylCreate_pow_mul_algDegDescFactorial_weylNumber_add lam r n,
    algDegDescFactorial_weylNumber_add_eq_sum lam r n⟩

/-- Integer-indexed normal ordering of $(\hat{n} + r)_{n, \lambda}$ in `WeylAlgebra R Unit` over any
commutative ring $R$ for $0 \le n$ and $0 \le r$. -/
theorem algDegDescFactorial_weylNumber_add_eq_sum_int (lam : R) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) :
    algDegDescFactorial lam (weylNumber R + (r.toNat : WeylAlgebra R Unit)) n.toNat =
      ∑ k ∈ Finset.Icc 0 n,
        degRStirlingSecond r.toNat lam (n + r) (k + r) •
          (weylCreate R ^ k.toNat * weylAnnihilate R ^ k.toNat) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_add_eq_sum_int (weylAnnihilate_mul_weylCreate_sub R) lam hn hr

/-- Integer-indexed creation intertwining and normal ordering of $(\hat{n} + r)_{n, \lambda}$ in
`WeylAlgebra R Unit` over any commutative ring $R$ for $0 \le n$ and $0 \le r$. -/
theorem weylCreate_intertwining_and_normal_ordering_int (lam : R) {n r : ℤ} (hn : 0 ≤ n)
    (hr : 0 ≤ r) :
    weylCreate R ^ r.toNat *
          algDegDescFactorial lam (weylNumber R + (r.toNat : WeylAlgebra R Unit)) n.toNat =
        algDegDescFactorial lam (weylNumber R) n.toNat * weylCreate R ^ r.toNat ∧
      algDegDescFactorial lam (weylNumber R + (r.toNat : WeylAlgebra R Unit)) n.toNat =
        ∑ k ∈ Finset.Icc 0 n,
          degRStirlingSecond r.toNat lam (n + r) (k + r) •
            (weylCreate R ^ k.toNat * weylAnnihilate R ^ k.toNat) :=
  ⟨weylCreate_pow_mul_algDegDescFactorial_weylNumber_add lam r.toNat n.toNat,
    algDegDescFactorial_weylNumber_add_eq_sum_int lam hn hr⟩

end BosonShiftedNormalOrdering

/-! ### 6. Normal ordering of degenerate number-operator powers multiplied by creation powers -/

section BosonCreationNormalOrdering

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- Normal ordering
$(a^+ a)_{m, \lambda} (a^+)^r = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} (a^+)^{l + r} a^l$
for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_mul_create_pow_eq_sum {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (m r : ℕ) :
    algDegDescFactorial lam (aPlus * a) m * aPlus ^ r =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r lam ((m : ℤ) + r) ((l : ℤ) + r) • (aPlus ^ (l + r) * a ^ l) := by
  rw [← create_pow_mul_algDegDescFactorial_number_add hcomm lam r m,
    algDegDescFactorial_number_add_eq_sum hcomm lam r m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_smul_comm, ← mul_assoc, ← pow_add, add_comm r l]

/-- Normal ordering
$(a^+ a)_{m - r, \lambda} (a^+)^r a^r = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} (a^+)^l a^l$
for $r \le m$ and any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {m r : ℕ} (hmr : r ≤ m) :
    algDegDescFactorial lam (aPlus * a) (m - r) * aPlus ^ r * a ^ r =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r lam (m : ℤ) (l : ℤ) • (aPlus ^ l * a ^ l) := by
  rw [algDegDescFactorial_number_mul_create_pow_eq_sum hcomm lam (m - r) r, Finset.sum_mul,
    sum_range_sub_eq_sum_Icc hmr]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hrl : r ≤ l := (Finset.mem_Icc.mp hl).1
  rw [smul_mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hrl,
    show ((m - r : ℕ) : ℤ) + (r : ℤ) = (m : ℤ) by omega,
    show ((l - r : ℕ) : ℤ) + (r : ℤ) = (l : ℤ) by omega]

/-- Integer-indexed normal ordering
$(a^+ a)_{m, \lambda} (a^+)^r = \sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} (a^+)^{l + r} a^l$
in an associative $R$-algebra $B$ for $m, r \in \mathbb{Z}$ with $0 \le m$ and $0 \le r$. -/
theorem algDegDescFactorial_number_mul_create_pow_eq_sum_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {m r : ℤ} (hm : 0 ≤ m) (hr : 0 ≤ r) :
    algDegDescFactorial lam (aPlus * a) m.toNat * aPlus ^ r.toNat =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat lam (m + r) (l + r) •
          (aPlus ^ (l + r).toNat * a ^ l.toNat) :=
  lift_eq_sum_Icc_zero_int hm hr
    (fun c b ↦ algDegDescFactorial lam (aPlus * a) c * aPlus ^ b)
    (fun c b l ↦ degRStirlingSecond b lam ((c : ℤ) + b) ((l : ℤ) + b) •
      (aPlus ^ (l + b) * a ^ l))
    (fun c b ↦ algDegDescFactorial_number_mul_create_pow_eq_sum hcomm lam c b) _ fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show (m.toNat : ℤ) + r.toNat = m + r by omega,
        show (l.toNat : ℤ) + r.toNat = l + r by omega,
        show (l + r).toNat = l.toNat + r.toNat by omega]

/-- Integer-indexed normal ordering
$(a^+ a)_{m - r, \lambda} (a^+)^r a^r = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} (a^+)^l a^l$
in an associative $R$-algebra $B$ for $m, r \in \mathbb{Z}$ with $0 \le r \le m$. -/
theorem algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc_int
    {a aPlus : B} (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {m r : ℤ} (hr : 0 ≤ r)
    (hmr : r ≤ m) :
    algDegDescFactorial lam (aPlus * a) (m - r).toNat * aPlus ^ r.toNat * a ^ r.toNat =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat lam m l • (aPlus ^ l.toNat * a ^ l.toNat) :=
  lift_eq_sum_Icc_int hr hmr
    (fun d b ↦ algDegDescFactorial lam (aPlus * a) d * aPlus ^ b * a ^ b)
    (fun c b l ↦ degRStirlingSecond c lam (b : ℤ) (l : ℤ) • (aPlus ^ l * a ^ l))
    (fun hab ↦
      algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc hcomm lam hab)
    _ fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      rw [show (m.toNat : ℤ) = m by omega, show (l.toNat : ℤ) = l by omega]

/-- Unconditional Fock-space normal ordering
$(\hat{n})_{m, \lambda} (a^+)^r =
\sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} (a^+)^{l + r} a^l$ on `FockSpace` for
$\lambda \in \mathbb{C}$. -/
theorem algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum (lam : ℂ) (m r : ℕ) :
    algDegDescFactorial lam bosonNumber m * bosonCreate ^ r =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r lam ((m : ℤ) + r) ((l : ℤ) + r) •
          (bosonCreate ^ (l + r) * bosonAnnihilate ^ l) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_mul_create_pow_eq_sum bosonAnnihilate_mul_bosonCreate_sub lam m r

/-- Unconditional Fock-space normal ordering
$(\hat{n})_{m - r, \lambda} (a^+)^r a^r =
\sum_{l=r}^{m} {m \brace l}_{r, \lambda} (a^+)^l a^l$ on `FockSpace` for $\lambda \in \mathbb{C}$
and $r \le m$. -/
theorem algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc
    (lam : ℂ) {m r : ℕ} (hmr : r ≤ m) :
    algDegDescFactorial lam bosonNumber (m - r) * bosonCreate ^ r * bosonAnnihilate ^ r =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r lam (m : ℤ) (l : ℤ) •
          (bosonCreate ^ l * bosonAnnihilate ^ l) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc
    bosonAnnihilate_mul_bosonCreate_sub lam hmr

/-- Unconditional Fock-space normal ordering of $(\hat{n})_{m, \lambda} (a^+)^r$ on `FockSpace` for
$\lambda \in \mathbb{R}$. -/
theorem algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_real_eq_sum (lam : ℝ) (m r : ℕ) :
    algDegDescFactorial (lam : ℂ) bosonNumber m * bosonCreate ^ r =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r (lam : ℂ) ((m : ℤ) + r) ((l : ℤ) + r) •
          (bosonCreate ^ (l + r) * bosonAnnihilate ^ l) :=
  algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum (lam : ℂ) m r

/-- Unconditional Fock-space normal ordering of $(\hat{n})_{m - r, \lambda} (a^+)^r a^r$ on
`FockSpace` for $\lambda \in \mathbb{R}$ and $r \le m$. -/
theorem algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_real_eq_sum_Icc
    (lam : ℝ) {m r : ℕ} (hmr : r ≤ m) :
    algDegDescFactorial (lam : ℂ) bosonNumber (m - r) * bosonCreate ^ r * bosonAnnihilate ^ r =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r (lam : ℂ) (m : ℤ) (l : ℤ) •
          (bosonCreate ^ l * bosonAnnihilate ^ l) :=
  algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc (lam : ℂ) hmr

/-- Integer-indexed Fock-space normal ordering of $(\hat{n})_{m, \lambda} (a^+)^r$ on `FockSpace`
for $\lambda \in \mathbb{C}$ and $0 \le m, r$. -/
theorem algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum_int (lam : ℂ) {m r : ℤ}
    (hm : 0 ≤ m) (hr : 0 ≤ r) :
    algDegDescFactorial lam bosonNumber m.toNat * bosonCreate ^ r.toNat =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat lam (m + r) (l + r) •
          (bosonCreate ^ (l + r).toNat * bosonAnnihilate ^ l.toNat) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_mul_create_pow_eq_sum_int
    bosonAnnihilate_mul_bosonCreate_sub lam hm hr

/-- Integer-indexed Fock-space normal ordering of $(\hat{n})_{m - r, \lambda} (a^+)^r a^r$ on
`FockSpace` for $\lambda \in \mathbb{C}$ and $0 \le r \le m$. -/
theorem algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc_int
    (lam : ℂ) {m r : ℤ} (hr : 0 ≤ r) (hmr : r ≤ m) :
    algDegDescFactorial lam bosonNumber (m - r).toNat *
        bosonCreate ^ r.toNat * bosonAnnihilate ^ r.toNat =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat lam m l •
          (bosonCreate ^ l.toNat * bosonAnnihilate ^ l.toNat) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc_int
    bosonAnnihilate_mul_bosonCreate_sub lam hr hmr

/-- Integer-indexed Fock-space normal ordering of $(\hat{n})_{m, \lambda} (a^+)^r$ on `FockSpace`
for $\lambda \in \mathbb{R}$ and $0 \le m, r$. -/
theorem algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_real_eq_sum_int (lam : ℝ) {m r : ℤ}
    (hm : 0 ≤ m) (hr : 0 ≤ r) :
    algDegDescFactorial (lam : ℂ) bosonNumber m.toNat * bosonCreate ^ r.toNat =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat (lam : ℂ) (m + r) (l + r) •
          (bosonCreate ^ (l + r).toNat * bosonAnnihilate ^ l.toNat) :=
  algDegDescFactorial_bosonNumber_mul_bosonCreate_pow_eq_sum_int (lam : ℂ) hm hr

/-- Integer-indexed Fock-space normal ordering of $(\hat{n})_{m - r, \lambda} (a^+)^r a^r$ on
`FockSpace` for $\lambda \in \mathbb{R}$ and $0 \le r \le m$. -/
theorem algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_real_eq_sum_Icc_int
    (lam : ℝ) {m r : ℤ} (hr : 0 ≤ r) (hmr : r ≤ m) :
    algDegDescFactorial (lam : ℂ) bosonNumber (m - r).toNat *
        bosonCreate ^ r.toNat * bosonAnnihilate ^ r.toNat =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat (lam : ℂ) m l •
          (bosonCreate ^ l.toNat * bosonAnnihilate ^ l.toNat) :=
  algDegDescFactorial_bosonNumber_sub_mul_create_annihilate_pow_eq_sum_Icc_int (lam : ℂ) hr hmr

/-- Unconditional normal ordering
$(\hat{n})_{m, \lambda} (a^+)^r =
\sum_{l=0}^{m} {m + r \brace l + r}_{r, \lambda} (a^+)^{l + r} a^l$ in `WeylAlgebra R Unit` over
any commutative ring $R$. -/
theorem algDegDescFactorial_weylNumber_mul_weylCreate_pow_eq_sum (lam : R) (m r : ℕ) :
    algDegDescFactorial lam (weylNumber R) m * weylCreate R ^ r =
      ∑ l ∈ Finset.range (m + 1),
        degRStirlingSecond r lam ((m : ℤ) + r) ((l : ℤ) + r) •
          (weylCreate R ^ (l + r) * weylAnnihilate R ^ l) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_mul_create_pow_eq_sum
    (weylAnnihilate_mul_weylCreate_sub R) lam m r

/-- Unconditional normal ordering
$(\hat{n})_{m - r, \lambda} (a^+)^r a^r = \sum_{l=r}^{m} {m \brace l}_{r, \lambda} (a^+)^l a^l$
in `WeylAlgebra R Unit` over any commutative ring $R$ for $r \le m$. -/
theorem algDegDescFactorial_weylNumber_sub_mul_create_annihilate_pow_eq_sum_Icc
    (lam : R) {m r : ℕ} (hmr : r ≤ m) :
    algDegDescFactorial lam (weylNumber R) (m - r) * weylCreate R ^ r * weylAnnihilate R ^ r =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r lam (m : ℤ) (l : ℤ) •
          (weylCreate R ^ l * weylAnnihilate R ^ l) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc
    (weylAnnihilate_mul_weylCreate_sub R) lam hmr

/-- Integer-indexed normal ordering of $(\hat{n})_{m, \lambda} (a^+)^r$ in `WeylAlgebra R Unit` over
any commutative ring $R$ for $0 \le m$ and $0 \le r$. -/
theorem algDegDescFactorial_weylNumber_mul_weylCreate_pow_eq_sum_int (lam : R) {m r : ℤ}
    (hm : 0 ≤ m) (hr : 0 ≤ r) :
    algDegDescFactorial lam (weylNumber R) m.toNat * weylCreate R ^ r.toNat =
      ∑ l ∈ Finset.Icc 0 m,
        degRStirlingSecond r.toNat lam (m + r) (l + r) •
          (weylCreate R ^ (l + r).toNat * weylAnnihilate R ^ l.toNat) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_mul_create_pow_eq_sum_int
    (weylAnnihilate_mul_weylCreate_sub R) lam hm hr

/-- Integer-indexed normal ordering of $(\hat{n})_{m - r, \lambda} (a^+)^r a^r$ in
`WeylAlgebra R Unit` over any commutative ring $R$ for $0 \le r \le m$. -/
theorem algDegDescFactorial_weylNumber_sub_mul_create_annihilate_pow_eq_sum_Icc_int
    (lam : R) {m r : ℤ} (hr : 0 ≤ r) (hmr : r ≤ m) :
    algDegDescFactorial lam (weylNumber R) (m - r).toNat *
        weylCreate R ^ r.toNat * weylAnnihilate R ^ r.toNat =
      ∑ l ∈ Finset.Icc r m,
        degRStirlingSecond r.toNat lam m l •
          (weylCreate R ^ l.toNat * weylAnnihilate R ^ l.toNat) := by
  rw [weylNumber_def]
  exact algDegDescFactorial_number_sub_mul_create_pow_mul_annihilate_pow_eq_sum_Icc_int
    (weylAnnihilate_mul_weylCreate_sub R) lam hr hmr

end BosonCreationNormalOrdering

/-! ### 7. Bosonic normal-ordering inversion via unsigned degenerate $r$-Stirling numbers -/

section BosonInversion

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- Inverse normal-ordering expansion
$(a^+)^k a^k = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
(a^+ a + r)_{m, \lambda}$ for any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra
$B$. -/
theorem create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus ^ k * a ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam (aPlus * a + (r : B)) m := by
  have hcast : C (r : R) = (r : R[X]) := C_eq_natCast r
  rw [← aeval_descPochhammer_number_eq_create_pow_mul_annihilate_pow (R := R) hcomm k,
    descPochhammer_eq_sum_degRStirlingFirst_mul_shifted r lam k, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C, ← Algebra.smul_def, hcast, aeval_comp_X_add_natCast,
    ← algDegDescFactorial_def, degRStirlingFirst_add_add_eq_neg_one_pow_mul_unsigned]

/-- Inverse normal-ordering expansion of $(a^+)^k a^k$ in terms of
$(a^+ a + \mathrm{algebraMap}(r))_{m, \lambda}$ in an associative $R$-algebra $B$. -/
theorem create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_algebraMap {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) (r k : ℕ) :
    aPlus ^ k * a ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam (aPlus * a + algebraMap R B (r : R)) m := by
  rw [map_natCast]
  exact create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst hcomm lam r k

/-- Shifted inverse normal-ordering expansion
$(a^+)^{k - r} a^{k - r} =
\sum_{m=r}^{k} (-1)^{k - m} {k \brack m}_{r, \lambda} (a^+ a + r)_{m - r, \lambda}$
for $r \le k$ and any bosonic pair $a a^+ - a^+ a = 1$ in an associative $R$-algebra $B$. -/
theorem create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {k r : ℕ} (hkr : r ≤ k) :
    aPlus ^ (k - r) * a ^ (k - r) =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam (k : ℤ) (m : ℤ)) •
          algDegDescFactorial lam (aPlus * a + (r : B)) (m - r) := by
  rw [create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst hcomm lam r (k - r),
    sum_range_sub_eq_sum_Icc hkr]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [show k - r - (m - r) = k - m by omega,
    show ((k - r : ℕ) : ℤ) + (r : ℤ) = (k : ℤ) by omega,
    show ((m - r : ℕ) : ℤ) + (r : ℤ) = (m : ℤ) by omega]

/-- Integer-indexed inverse normal-ordering expansion of $(a^+)^k a^k$ in an associative $R$-algebra
$B$ for $k, r \in \mathbb{Z}$ with $0 \le k$ and $0 \le r$. -/
theorem create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {k r : ℤ} (hk : 0 ≤ k) (hr : 0 ≤ r) :
    aPlus ^ k.toNat * a ^ k.toNat =
      ∑ m ∈ Finset.Icc 0 k,
        ((-1 : R) ^ (k - m).toNat *
          unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
          algDegDescFactorial lam (aPlus * a + (r.toNat : B)) m.toNat :=
  lift_eq_sum_Icc_zero_int hk hr
    (fun c b ↦ aPlus ^ c * a ^ c)
    (fun c b m ↦ ((-1 : R) ^ (c - m) *
      unsignedDegRStirlingFirst b lam ((c : ℤ) + b) ((m : ℤ) + b)) •
      algDegDescFactorial lam (aPlus * a + (b : B)) m)
    (fun c b ↦ create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst hcomm lam b c) _
    fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [show (k - m).toNat = k.toNat - m.toNat by omega,
        show (k.toNat : ℤ) + r.toNat = k + r by omega,
        show (m.toNat : ℤ) + r.toNat = m + r by omega]

/-- Integer-indexed shifted inverse normal-ordering expansion of $(a^+)^{k - r} a^{k - r}$ in an
associative $R$-algebra $B$ for $k, r \in \mathbb{Z}$ with $0 \le r \le k$. -/
theorem create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {k r : ℤ} (hr : 0 ≤ r) (hkr : r ≤ k) :
    aPlus ^ (k - r).toNat * a ^ (k - r).toNat =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : R) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
          algDegDescFactorial lam (aPlus * a + (r.toNat : B)) (m - r).toNat :=
  lift_eq_sum_Icc_int hr hkr
    (fun d _ ↦ aPlus ^ d * a ^ d)
    (fun c b m ↦ ((-1 : R) ^ (b - m) * unsignedDegRStirlingFirst c lam (b : ℤ) (m : ℤ)) •
      algDegDescFactorial lam (aPlus * a + (c : B)) (m - c))
    (fun hab ↦ create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc hcomm lam hab) _ fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      rw [show (k - m).toNat = k.toNat - m.toNat by omega,
        show (k.toNat : ℤ) = k by omega, show (m.toNat : ℤ) = m by omega,
        show (m - r).toNat = m.toNat - r.toNat by omega]

/-- Combined integer-indexed inverse normal-ordering expansions of $(a^+)^k a^k$ and
$(a^+)^{k - r} a^{k - r}$ in an associative $R$-algebra $B$ for $k, r \in \mathbb{Z}$ with
$0 \le r \le k$. -/
theorem create_pow_mul_annihilate_pow_inversions_int {a aPlus : B}
    (hcomm : a * aPlus - aPlus * a = 1) (lam : R) {k r : ℤ} (hr : 0 ≤ r) (hkr : r ≤ k) :
    aPlus ^ k.toNat * a ^ k.toNat =
        ∑ m ∈ Finset.Icc 0 k,
          ((-1 : R) ^ (k - m).toNat *
            unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
            algDegDescFactorial lam (aPlus * a + (r.toNat : B)) m.toNat ∧
      aPlus ^ (k - r).toNat * a ^ (k - r).toNat =
        ∑ m ∈ Finset.Icc r k,
          ((-1 : R) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
            algDegDescFactorial lam (aPlus * a + (r.toNat : B)) (m - r).toNat :=
  ⟨create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_int hcomm lam
      (le_trans hr hkr) hr,
    create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc_int hcomm lam hr hkr⟩

/-- Unconditional Fock-space inverse normal-ordering expansion
$(a^+)^k a^k = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
(\hat{n} + r)_{m, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{C}$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum (lam : ℂ) (r k : ℕ) :
    bosonCreate ^ k * bosonAnnihilate ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) m := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst
    bosonAnnihilate_mul_bosonCreate_sub lam r k

/-- Unconditional Fock-space inverse normal-ordering expansion of $(a^+)^k a^k$ in terms of
$(\hat{n} + \mathrm{algebraMap}(r))_{m, \lambda}$ on `FockSpace` for $\lambda \in \mathbb{C}$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum_algebraMap (lam : ℂ) (r k : ℕ) :
    bosonCreate ^ k * bosonAnnihilate ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam
            (bosonNumber + algebraMap ℂ (Module.End ℂ FockSpace) (r : ℂ)) m := by
  rw [map_natCast]
  exact bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum lam r k

/-- Unconditional Fock-space shifted inverse normal-ordering expansion
$(a^+)^{k - r} a^{k - r} =
\sum_{m=r}^{k} (-1)^{k - m} {k \brack m}_{r, \lambda} (\hat{n} + r)_{m - r, \lambda}$ on
`FockSpace` for $\lambda \in \mathbb{C}$ and $r \le k$. -/
theorem bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc (lam : ℂ) {k r : ℕ}
    (hkr : r ≤ k) :
    bosonCreate ^ (k - r) * bosonAnnihilate ^ (k - r) =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : ℂ) ^ (k - m) * unsignedDegRStirlingFirst r lam (k : ℤ) (m : ℤ)) •
          algDegDescFactorial lam (bosonNumber + (r : Module.End ℂ FockSpace)) (m - r) := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc
    bosonAnnihilate_mul_bosonCreate_sub lam hkr

/-- Unconditional Fock-space inverse normal-ordering expansion of $(a^+)^k a^k$ on `FockSpace` for
$\lambda \in \mathbb{R}$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_real_eq_sum (lam : ℝ) (r k : ℕ) :
    bosonCreate ^ k * bosonAnnihilate ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - m) *
          unsignedDegRStirlingFirst r (lam : ℂ) ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial (lam : ℂ) (bosonNumber + (r : Module.End ℂ FockSpace)) m :=
  bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum (lam : ℂ) r k

/-- Unconditional Fock-space shifted inverse normal-ordering expansion of
$(a^+)^{k - r} a^{k - r}$ on `FockSpace` for $\lambda \in \mathbb{R}$ and $r \le k$. -/
theorem bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_real_eq_sum_Icc (lam : ℝ) {k r : ℕ}
    (hkr : r ≤ k) :
    bosonCreate ^ (k - r) * bosonAnnihilate ^ (k - r) =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : ℂ) ^ (k - m) * unsignedDegRStirlingFirst r (lam : ℂ) (k : ℤ) (m : ℤ)) •
          algDegDescFactorial (lam : ℂ) (bosonNumber + (r : Module.End ℂ FockSpace)) (m - r) :=
  bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc (lam : ℂ) hkr

/-- Integer-indexed Fock-space inverse normal-ordering expansion of $(a^+)^k a^k$ on `FockSpace`
for $\lambda \in \mathbb{C}$ and $0 \le k, r$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum_int (lam : ℂ) {k r : ℤ} (hk : 0 ≤ k)
    (hr : 0 ≤ r) :
    bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat =
      ∑ m ∈ Finset.Icc 0 k,
        ((-1 : ℂ) ^ (k - m).toNat *
          unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
          algDegDescFactorial lam (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) m.toNat := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_int
    bosonAnnihilate_mul_bosonCreate_sub lam hk hr

/-- Integer-indexed Fock-space shifted inverse normal-ordering expansion of
$(a^+)^{k - r} a^{k - r}$ on `FockSpace` for $\lambda \in \mathbb{C}$ and $0 \le r \le k$. -/
theorem bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc_int (lam : ℂ) {k r : ℤ}
    (hr : 0 ≤ r) (hkr : r ≤ k) :
    bosonCreate ^ (k - r).toNat * bosonAnnihilate ^ (k - r).toNat =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : ℂ) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
          algDegDescFactorial lam
            (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) (m - r).toNat := by
  rw [bosonNumber_eq_create_mul_annihilate]
  exact create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc_int
    bosonAnnihilate_mul_bosonCreate_sub lam hr hkr

/-- Combined integer-indexed Fock-space inverse normal-ordering expansions of $(a^+)^k a^k$ and
$(a^+)^{k - r} a^{k - r}$ in terms of $\hat{n}$ on `FockSpace` for $\lambda \in \mathbb{C}$ and
$0 \le r \le k$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_inversions_int (lam : ℂ) {k r : ℤ}
    (hr : 0 ≤ r) (hkr : r ≤ k) :
    bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat =
        ∑ m ∈ Finset.Icc 0 k,
          ((-1 : ℂ) ^ (k - m).toNat *
            unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
            algDegDescFactorial lam
              (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) m.toNat ∧
      bosonCreate ^ (k - r).toNat * bosonAnnihilate ^ (k - r).toNat =
        ∑ m ∈ Finset.Icc r k,
          ((-1 : ℂ) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
            algDegDescFactorial lam
              (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) (m - r).toNat :=
  ⟨bosonCreate_pow_mul_bosonAnnihilate_pow_eq_sum_int lam (le_trans hr hkr) hr,
    bosonCreate_pow_sub_mul_bosonAnnihilate_pow_sub_eq_sum_Icc_int lam hr hkr⟩

/-- Combined integer-indexed Fock-space inverse normal-ordering expansions of $(a^+)^k a^k$ and
$(a^+)^{k - r} a^{k - r}$ in terms of $\hat{n}$ on `FockSpace` for $\lambda \in \mathbb{R}$ and
$0 \le r \le k$. -/
theorem bosonCreate_pow_mul_bosonAnnihilate_pow_inversions_real_int (lam : ℝ) {k r : ℤ}
    (hr : 0 ≤ r) (hkr : r ≤ k) :
    bosonCreate ^ k.toNat * bosonAnnihilate ^ k.toNat =
        ∑ m ∈ Finset.Icc 0 k,
          ((-1 : ℂ) ^ (k - m).toNat *
            unsignedDegRStirlingFirst r.toNat (lam : ℂ) (k + r) (m + r)) •
            algDegDescFactorial (lam : ℂ)
              (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) m.toNat ∧
      bosonCreate ^ (k - r).toNat * bosonAnnihilate ^ (k - r).toNat =
        ∑ m ∈ Finset.Icc r k,
          ((-1 : ℂ) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat (lam : ℂ) k m) •
            algDegDescFactorial (lam : ℂ)
              (bosonNumber + (r.toNat : Module.End ℂ FockSpace)) (m - r).toNat :=
  bosonCreate_pow_mul_bosonAnnihilate_pow_inversions_int (lam : ℂ) hr hkr

/-- Unconditional inverse normal-ordering expansion
$(a^+)^k a^k = \sum_{m=0}^{k} (-1)^{k - m} {k + r \brack m + r}_{r, \lambda}
(\hat{n} + r)_{m, \lambda}$ in `WeylAlgebra R Unit` over any commutative ring $R$. -/
theorem weylCreate_pow_mul_weylAnnihilate_pow_eq_sum (lam : R) (r k : ℕ) :
    weylCreate R ^ k * weylAnnihilate R ^ k =
      ∑ m ∈ Finset.range (k + 1),
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) •
          algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) m := by
  rw [weylNumber_def]
  exact create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst
    (weylAnnihilate_mul_weylCreate_sub R) lam r k

/-- Unconditional shifted inverse normal-ordering expansion
$(a^+)^{k - r} a^{k - r} =
\sum_{m=r}^{k} (-1)^{k - m} {k \brack m}_{r, \lambda} (\hat{n} + r)_{m - r, \lambda}$
in `WeylAlgebra R Unit` over any commutative ring $R$ for $r \le k$. -/
theorem weylCreate_pow_sub_mul_weylAnnihilate_pow_sub_eq_sum_Icc (lam : R) {k r : ℕ}
    (hkr : r ≤ k) :
    weylCreate R ^ (k - r) * weylAnnihilate R ^ (k - r) =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : R) ^ (k - m) * unsignedDegRStirlingFirst r lam (k : ℤ) (m : ℤ)) •
          algDegDescFactorial lam (weylNumber R + (r : WeylAlgebra R Unit)) (m - r) := by
  rw [weylNumber_def]
  exact create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc
    (weylAnnihilate_mul_weylCreate_sub R) lam hkr

/-- Integer-indexed inverse normal-ordering expansion of $(a^+)^k a^k$ in `WeylAlgebra R Unit` over
any commutative ring $R$ for $0 \le k$ and $0 \le r$. -/
theorem weylCreate_pow_mul_weylAnnihilate_pow_eq_sum_int (lam : R) {k r : ℤ} (hk : 0 ≤ k)
    (hr : 0 ≤ r) :
    weylCreate R ^ k.toNat * weylAnnihilate R ^ k.toNat =
      ∑ m ∈ Finset.Icc 0 k,
        ((-1 : R) ^ (k - m).toNat *
          unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
          algDegDescFactorial lam (weylNumber R + (r.toNat : WeylAlgebra R Unit)) m.toNat := by
  rw [weylNumber_def]
  exact create_pow_mul_annihilate_pow_eq_sum_unsignedDegRStirlingFirst_int
    (weylAnnihilate_mul_weylCreate_sub R) lam hk hr

/-- Integer-indexed shifted inverse normal-ordering expansion of $(a^+)^{k - r} a^{k - r}$ in
`WeylAlgebra R Unit` over any commutative ring $R$ for $0 \le r \le k$. -/
theorem weylCreate_pow_sub_mul_weylAnnihilate_pow_sub_eq_sum_Icc_int (lam : R) {k r : ℤ}
    (hr : 0 ≤ r) (hkr : r ≤ k) :
    weylCreate R ^ (k - r).toNat * weylAnnihilate R ^ (k - r).toNat =
      ∑ m ∈ Finset.Icc r k,
        ((-1 : R) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
          algDegDescFactorial lam
            (weylNumber R + (r.toNat : WeylAlgebra R Unit)) (m - r).toNat := by
  rw [weylNumber_def]
  exact create_pow_sub_mul_annihilate_pow_sub_eq_sum_Icc_int
    (weylAnnihilate_mul_weylCreate_sub R) lam hr hkr

/-- Combined integer-indexed inverse normal-ordering expansions of $(a^+)^k a^k$ and
$(a^+)^{k - r} a^{k - r}$ in `WeylAlgebra R Unit` over any commutative ring $R$ for
$0 \le r \le k$. -/
theorem weylCreate_pow_mul_weylAnnihilate_pow_inversions_int (lam : R) {k r : ℤ}
    (hr : 0 ≤ r) (hkr : r ≤ k) :
    weylCreate R ^ k.toNat * weylAnnihilate R ^ k.toNat =
        ∑ m ∈ Finset.Icc 0 k,
          ((-1 : R) ^ (k - m).toNat *
            unsignedDegRStirlingFirst r.toNat lam (k + r) (m + r)) •
            algDegDescFactorial lam
              (weylNumber R + (r.toNat : WeylAlgebra R Unit)) m.toNat ∧
      weylCreate R ^ (k - r).toNat * weylAnnihilate R ^ (k - r).toNat =
        ∑ m ∈ Finset.Icc r k,
          ((-1 : R) ^ (k - m).toNat * unsignedDegRStirlingFirst r.toNat lam k m) •
            algDegDescFactorial lam
              (weylNumber R + (r.toNat : WeylAlgebra R Unit)) (m - r).toNat :=
  ⟨weylCreate_pow_mul_weylAnnihilate_pow_eq_sum_int lam (le_trans hr hkr) hr,
    weylCreate_pow_sub_mul_weylAnnihilate_pow_sub_eq_sum_Icc_int lam hr hkr⟩

end BosonInversion

end Papers.arxiv_2207_09997
