module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayad, Boualem Benseba, Mohamed
   Madi, "Stability of binomials over finite fields", arXiv:2212.10518 (v1),
   https://arxiv.org/abs/2212.10518v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10518.FiniteFieldPowers
public import Papers.arxiv_2212_10518.Irreducibility

import PaperLib.FieldTheory.Minpoly.Charpoly

/-!
# Auxiliary Orbit Polynomials and the Binomial Stability Criterion

This module formalizes the first half of Section 4 (together with Theorem A of Section 1 and
Remark 4.8) of Mohamed Ayad, Boualem Benseba, and Mohamed Madi, *"Stability of binomials over
finite fields"* (`arXiv:2212.10518v1`), under standard Lean axioms:

1. **Auxiliary polynomials $P_n(X)$ and scalar orbit $P_n(a)$**: for $d \in \mathbb{N}$ and
   $n \ge 1$, the paper defines $P_1(X) = X$ and $P_n(X) = P_{n-1}(X)^d + (-1)^{d-1} X$ for
   $n \ge 2$ (`binomialOrbitPoly`, `binomialOrbit`), with value $0$ at $n = 0$ as a guarded index
   convention. We establish the odd-degree sign symmetry $P_n(-a) = -P_n(a)$ and the closed-form
   relation between $P_n(a)$ and the critical orbit $(X^d - a)^{[n]}(0)$.
2. **Coherent tower descent and ascent along simple radical extensions**: using `AdjoinRoot`
   extensions along irreducible iterates $f^{[k]}$, we prove:
   - If $4 \nmid d$, $a \in F^\times$, $n \ge 2$, $f^{[n-1]}$ is irreducible over $F$, and
     $f^{[n]}$ is reducible over $F$, then $P_n(a)$ is an $l$-th power in $F^\times$ for some prime
     $l \mid d$ (using norm computation on `AdjoinRoot` and the sign-flip automorphism
     $\alpha \mapsto -\alpha$ when $2 \mid d$).
   - If $4 \nmid d$ and $a \in F^\times$, then $P_n(a) = 0$ for some $n \ge 2$ implies
     reducibility of $f = X^d - a$, and if $P_n(a) \in (F^\times)^l$ (or $P_n(a) \in F^l$) for some
     $n \ge 1$ and prime $l \mid d$, then $f^{[n]}$ is reducible over $F$.
3. **Minimal repeat indices $(n_0, m_0)$ and dynamical stability criterion**: over a finite field
   $F$, the sequence $(P_n(a))_{n \ge 1}$ repeats; choosing minimal $n_0 \ge 1$ and minimal
   $m_0 > n_0$ with $P_{n_0}(a) = P_{m_0}(a)$ (`firstRepeatStart`, `firstRepeatEnd`), one has
   $m_0 \le |F| + 1$, $\{P_n(a) \mid n \ge 1\} = \{P_1(a), \dots, P_{m_0 - 1}(a)\}$, and for
   $d \ge 2$ with $4 \nmid d$ and $a \in F$, $X^d - a$ is dynamically stable over $F$ if and only
   if $P_k(a) \notin F^l$ for every prime $l \mid d$ and every $1 \le k \le m_0 - 1$.
4. **First prime-power hit index $n_0$**: if $P_n(a) \in F^l$ for some $n \ge 1$ and prime
   $l \mid d$, and $n_0 \ge 1$ is minimal with this property (`firstPowerIndex`), then
   $P_{n_0}(a) = 0$ or $n_0 = 1$ implies $f$ is reducible, $n_0 \ge 2$ implies $f^{[n_0]}$ is
   reducible while $f^{[n_0 - 1]}$ is irreducible (and automatically $P_{n_0}(a) \neq 0$), and
   $X^d - P_{n_0}(a)$ is always reducible over $F$.

## Main declarations

* `Papers.arxiv_2212_10518.binomialOrbitPoly`, `Papers.arxiv_2212_10518.binomialOrbit`,
  `Papers.arxiv_2212_10518.eval_binomialOrbitPoly`,
  `Papers.arxiv_2212_10518.binomialOrbit_neg_of_odd`,
  `Papers.arxiv_2212_10518.eval_zero_polyIterate_X_pow_sub_C`: auxiliary polynomials $P_n(X)$ and
  orbit elements $P_n(a)$, odd-degree sign symmetry, and critical-orbit formula.
* `Papers.arxiv_2212_10518.exists_prime_dvd_and_units_pow_eq_binomialOrbit`,
  `Papers.arxiv_2212_10518.not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero`,
  `Papers.arxiv_2212_10518.not_irreducible_polyIterate_of_pow_eq_binomialOrbit`,
  `Papers.arxiv_2212_10518.not_irreducible_polyIterate_of_units_pow_eq_binomialOrbit`:
  necessary and sufficient prime-power conditions for iterate reducibility.
* `Papers.arxiv_2212_10518.firstRepeatStart`, `Papers.arxiv_2212_10518.firstRepeatEnd`,
  `Papers.arxiv_2212_10518.injOn_binomialOrbit_Icc_firstRepeatEnd_sub_one`,
  `Papers.arxiv_2212_10518.firstRepeatEnd_le_of_eq`,
  `Papers.arxiv_2212_10518.firstRepeatEnd_le_card_add_one`,
  `Papers.arxiv_2212_10518.image_binomialOrbit_Ici_eq_Icc`,
  `Papers.arxiv_2212_10518.isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd`,
  `Papers.arxiv_2212_10518.isDynamicallyStable_X_pow_sub_C_iff_of_minimal_repeat`:
  minimal repeat indices and finite-orbit dynamical stability characterization.
* `Papers.arxiv_2212_10518.firstPowerIndex`, `Papers.arxiv_2212_10518.firstPowerIndex_spec`,
  `Papers.arxiv_2212_10518.firstPowerIndex_le`,
  `Papers.arxiv_2212_10518.binomialOrbit_firstPowerIndex_ne_zero_of_two_le`,
  `Papers.arxiv_2212_10518.not_irreducible_at_firstPowerIndex`: minimal prime-power index and
  exact first reducible iterate theorem.

## Source correspondence

* `main.tex` (`arXiv:2212.10518v1`):
  - Section 1, lines 101--115 (definition of $P_n(x)$ and Theorem A): `binomialOrbitPoly`,
    `binomialOrbit`, `isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd`,
    `isDynamicallyStable_X_pow_sub_C_iff_of_minimal_repeat`.
  - Section 4, lines 375--378 (definition of $P_n(x)$): `binomialOrbitPoly`, `binomialOrbit`.
  - Section 4, Lemma 4.1 (lines 380--485):
    `exists_prime_dvd_and_units_pow_eq_binomialOrbit`,
    `not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero`,
    `not_irreducible_polyIterate_of_units_pow_eq_binomialOrbit`,
    `not_irreducible_polyIterate_of_pow_eq_binomialOrbit`.
  - Section 4, lines 487--492 (minimal $(n_0, m_0)$, orbit range, $m_0 \le q + 1$):
    `firstRepeatStart`, `firstRepeatEnd`, `firstRepeatEnd_le_card_add_one`,
    `image_binomialOrbit_Ici_eq_Icc`.
  - Section 4, Theorem 4.2 (lines 494--514):
    `isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd`,
    `isDynamicallyStable_X_pow_sub_C_iff_of_minimal_repeat`.
  - Section 4, Theorem 4.3 (lines 515--520):
    `firstPowerIndex`, `binomialOrbit_firstPowerIndex_ne_zero_of_two_le`,
    `not_irreducible_at_firstPowerIndex`.
  - Section 4, Remark 4.8 (lines 548--551): `eval_zero_polyIterate_X_pow_sub_C`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_10518

open Polynomial

/-! ### 1. Auxiliary Polynomials $P_n(X)$ and Orbit Sequence $P_n(a)$ -/

section OrbitDefs

/-- For an exponent $d \in \mathbb{N}$ and index $n \in \mathbb{N}$, `binomialOrbitPoly d n` is the
auxiliary polynomial $P_n(X) \in R[X]$ defined for $n \ge 1$ by $P_1(X) = X$ and
$P_{n+1}(X) = P_n(X)^d + (-1)^{d-1} X$ (with `binomialOrbitPoly d 0 = 0`). -/
noncomputable def binomialOrbitPoly {R : Type*} [CommRing R] (d : ℕ) : ℕ → R[X]
  | 0 => 0
  | 1 => X
  | n + 2 => (binomialOrbitPoly d (n + 1)) ^ d + C ((-1 : R) ^ (d - 1)) * X

/-- Unapplied definitional equation for `binomialOrbitPoly`. -/
theorem binomialOrbitPoly_def {R : Type*} [CommRing R] (d n : ℕ) :
    (binomialOrbitPoly d n : R[X]) =
      match n with
      | 0 => 0
      | 1 => X
      | m + 2 => (binomialOrbitPoly d (m + 1)) ^ d + C ((-1 : R) ^ (d - 1)) * X := by
  cases n with
  | zero => rw [binomialOrbitPoly]
  | succ m => cases m <;> rw [binomialOrbitPoly]

@[simp, grind =]
theorem binomialOrbitPoly_zero {R : Type*} [CommRing R] (d : ℕ) :
    (binomialOrbitPoly d 0 : R[X]) = 0 := by
  rw [binomialOrbitPoly]

@[simp, grind =]
theorem binomialOrbitPoly_one {R : Type*} [CommRing R] (d : ℕ) :
    (binomialOrbitPoly d 1 : R[X]) = X := by
  rw [binomialOrbitPoly]

@[simp, grind =]
theorem binomialOrbitPoly_succ_succ {R : Type*} [CommRing R] (d n : ℕ) :
    (binomialOrbitPoly d (n + 2) : R[X]) =
      (binomialOrbitPoly d (n + 1)) ^ d + C ((-1 : R) ^ (d - 1)) * X := by
  rw [binomialOrbitPoly]

/-- Recurrence equation for `binomialOrbitPoly` for every $n \ge 1$. -/
theorem binomialOrbitPoly_succ_of_one_le {R : Type*} [CommRing R] (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (binomialOrbitPoly d (n + 1) : R[X]) =
      (binomialOrbitPoly d n) ^ d + C ((-1 : R) ^ (d - 1)) * X := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact binomialOrbitPoly_succ_succ d m

/-- For an exponent $d \in \mathbb{N}$, scalar $a \in R$, and index $n \in \mathbb{N}$,
`binomialOrbit d a n` is the scalar value $P_n(a) \in R$ defined for $n \ge 1$ by $P_1(a) = a$ and
$P_{n+1}(a) = P_n(a)^d + (-1)^{d-1} a$ (with `binomialOrbit d a 0 = 0`). -/
def binomialOrbit {R : Type*} [CommRing R] (d : ℕ) (a : R) : ℕ → R
  | 0 => 0
  | 1 => a
  | n + 2 => (binomialOrbit d a (n + 1)) ^ d + (-1 : R) ^ (d - 1) * a

/-- Unapplied definitional equation for `binomialOrbit`. -/
theorem binomialOrbit_def {R : Type*} [CommRing R] (d : ℕ) (a : R) (n : ℕ) :
    binomialOrbit d a n =
      match n with
      | 0 => 0
      | 1 => a
      | m + 2 => (binomialOrbit d a (m + 1)) ^ d + (-1 : R) ^ (d - 1) * a := by
  cases n with
  | zero => rw [binomialOrbit]
  | succ m => cases m <;> rw [binomialOrbit]

@[simp, grind =]
theorem binomialOrbit_zero {R : Type*} [CommRing R] (d : ℕ) (a : R) :
    binomialOrbit d a 0 = 0 := by
  rw [binomialOrbit]

@[simp, grind =]
theorem binomialOrbit_one {R : Type*} [CommRing R] (d : ℕ) (a : R) :
    binomialOrbit d a 1 = a := by
  rw [binomialOrbit]

@[simp, grind =]
theorem binomialOrbit_succ_succ {R : Type*} [CommRing R] (d : ℕ) (a : R) (n : ℕ) :
    binomialOrbit d a (n + 2) = (binomialOrbit d a (n + 1)) ^ d + (-1 : R) ^ (d - 1) * a := by
  rw [binomialOrbit]

/-- Recurrence equation for `binomialOrbit` for every $n \ge 1$. -/
theorem binomialOrbit_succ_of_one_le {R : Type*} [CommRing R] (d : ℕ) (a : R) {n : ℕ}
    (hn : 1 ≤ n) :
    binomialOrbit d a (n + 1) = (binomialOrbit d a n) ^ d + (-1 : R) ^ (d - 1) * a := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact binomialOrbit_succ_succ d a m

/-- Evaluating the auxiliary polynomial `binomialOrbitPoly d n` at $a \in R$ agrees with
`binomialOrbit d a n` for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem eval_binomialOrbitPoly {R : Type*} [CommRing R] (d : ℕ) (a : R) (n : ℕ) :
    (binomialOrbitPoly d n).eval a = binomialOrbit d a n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [binomialOrbitPoly_succ_succ, binomialOrbit_succ_succ, eval_add, eval_pow, eval_mul,
        eval_C, eval_X, ih]

/-- Compatibility of `binomialOrbit` with ring homomorphisms. -/
@[simp, grind =]
theorem map_binomialOrbit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d : ℕ) (a : R)
    (n : ℕ) :
    φ (binomialOrbit d a n) = binomialOrbit d (φ a) n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [binomialOrbit_succ_succ, map_add, map_pow, map_mul, map_neg, map_one, ih]

/-- When $d$ is odd, the auxiliary sequence satisfies $P_n(-a) = -P_n(a)$ for all
$n \in \mathbb{N}$. -/
theorem binomialOrbit_neg_of_odd {R : Type*} [CommRing R] {d : ℕ} (hd : Odd d) (a : R) (n : ℕ) :
    binomialOrbit d (-a) n = -binomialOrbit d a n := by
  have hd_sub : Even (d - 1) := by
    rcases hd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [binomialOrbit_succ_succ, binomialOrbit_succ_succ, ih, hd.neg_pow, hd_sub.neg_one_pow,
        one_mul, one_mul, neg_add]

/-- Relation between the critical orbit $(X^d - a)^{[n]}(0)$ and `binomialOrbit d a n`:
for $d \ge 1$, if $d$ is odd then $f^{[n]}(0) = -P_n(a)$ for all $n \ge 1$; if $d$ is even then
$f^{[1]}(0) = -P_1(a)$ and $f^{[n]}(0) = P_n(a)$ for all $n \ge 2$. -/
theorem eval_zero_polyIterate_X_pow_sub_C {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d) (a : R) :
    (Odd d → ∀ n : ℕ, 1 ≤ n → ((X ^ d - C a : R[X]).polyIterate n).eval 0 = -binomialOrbit d a n) ∧
      (Even d → ((X ^ d - C a : R[X]).polyIterate 1).eval 0 = -binomialOrbit d a 1 ∧
        ∀ n : ℕ, 2 ≤ n → ((X ^ d - C a : R[X]).polyIterate n).eval 0 = binomialOrbit d a n) := by
  have hstep : ∀ (k : ℕ) (x : R),
      ((X ^ d - C a : R[X]).polyIterate (k + 1)).eval x =
        ((X ^ d - C a : R[X]).polyIterate k).eval x ^ d - a := by
    intro k x
    rw [polyIterate_succ, eval_comp, eval_sub, eval_pow, eval_X, eval_C]
  refine ⟨fun hodd n hn ↦ ?_, fun heven ↦ ⟨?_, fun n hn ↦ ?_⟩⟩
  · have hev : Even (d - 1) := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero =>
      rw [zero_add, polyIterate_one, eval_sub, eval_pow, eval_X, zero_pow (by omega), eval_C,
        zero_sub, binomialOrbit_one]
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, hstep (m + 1) 0, ih, hodd.neg_pow,
        binomialOrbit_succ_succ, hev.neg_one_pow, one_mul]
      ring
  · rw [polyIterate_one, eval_sub, eval_pow, eval_X, zero_pow (by omega), eval_C, zero_sub,
      binomialOrbit_one]
  · have hodd_sub : Odd (d - 1) := by
      rcases heven with ⟨k, rfl⟩
      refine ⟨k - 1, ?_⟩
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero =>
      rw [zero_add, hstep 1 0, polyIterate_one, eval_sub, eval_pow, eval_X, zero_pow (by omega),
        eval_C, zero_sub, heven.neg_pow, show (2 : ℕ) = 0 + 2 from rfl, binomialOrbit_succ_succ,
        binomialOrbit_one, hodd_sub.neg_one_pow]
      ring
    | succ m ih =>
      have hidx1 : m + 1 + 2 = (m + 2) + 1 := by omega
      rw [hidx1, hstep (m + 2) 0, ih,
        binomialOrbit_succ_of_one_le d a (show 1 ≤ m + 2 by omega), hodd_sub.neg_one_pow]
      ring

end OrbitDefs

/-! ### 2. Radical Norm Identities and Iterate Reducibility Criteria -/

section Lemma41

open scoped IntermediateField

private lemma norm_add_root_X_pow_sub_C {L : Type*} [Field L] {d : ℕ} {c : L}
    (hirr : Irreducible (X ^ d - C c)) (u : L) :
    Algebra.norm L (algebraMap L (AdjoinRoot (X ^ d - C c)) u + AdjoinRoot.root (X ^ d - C c)) =
      u ^ d + (-1 : L) ^ (d - 1) * c := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hC : (X ^ 0 - C c : L[X]) = C (1 - c) := by rw [pow_zero, map_sub, map_one]
    exact not_irreducible_C (1 - c) (hC ▸ hirr)
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  set g : L[X] := X ^ d - C c
  have : Fact (Irreducible g) := ⟨hirr⟩
  set α : AdjoinRoot g := AdjoinRoot.root g
  set β : AdjoinRoot g := algebraMap L (AdjoinRoot g) u + α
  let q : L[X] := (X - C u) ^ d - C c
  have hq_eq_comp : q = g.comp (X - C u) := by
    simp [q, g, sub_comp]
  have hq_monic : q.Monic := by
    rw [hq_eq_comp]
    exact (monic_X_pow_sub_C c hd0).comp_X_sub_C u
  have hq_irr : Irreducible q := by
    rw [hq_eq_comp]
    have hlin : (X - C u : L[X]) = C 1 * X + C (-u) := by simp [sub_eq_add_neg]
    rw [hlin]
    exact (Polynomial.irreducible_affine_comp_iff one_ne_zero (-u) g).mpr hirr
  have hβ_root : aeval β q = 0 := by
    have hsub : β - algebraMap L (AdjoinRoot g) u = α := add_sub_cancel_left _ _
    have hα_root : α ^ d - algebraMap L (AdjoinRoot g) c = 0 := by
      have hmk : aeval α g = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simpa [g, map_sub, map_pow, aeval_X, aeval_C] using hmk
    simp only [q, map_sub, map_pow, aeval_X, aeval_C, hsub, hα_root]
  have hmin : minpoly L β = q := (minpoly.eq_of_irreducible_of_monic hq_irr hβ_root hq_monic).symm
  let pbα := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hd1 c)
  have hfin_L : Module.finrank L (AdjoinRoot g) = d := by
    rw [pbα.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hint_β : IsIntegral L β := ⟨q, hq_monic, hβ_root⟩
  have hdeg_q : q.natDegree = d := by
    rw [hq_eq_comp, natDegree_comp, natDegree_X_pow_sub_C, natDegree_X_sub_C, mul_one]
  have hfin_β : Module.finrank L L⟮β⟯ = d := by
    rw [IntermediateField.adjoin.finrank hint_β, hmin, hdeg_q]
  have : FiniteDimensional L (AdjoinRoot g) := pbα.finite
  have hfin_rel : Module.finrank L⟮β⟯ (AdjoinRoot g) = 1 := by
    have hmul := Module.finrank_mul_finrank L L⟮β⟯ (AdjoinRoot g)
    rw [hfin_β, hfin_L] at hmul
    nlinarith
  have hq0 : q.coeff 0 = (-u) ^ d - c := by
    rw [coeff_zero_eq_eval_zero]
    simp [q]
  rw [Algebra.norm_eq_sign_mul_minpoly_coeff_zero_pow β, hfin_L, hmin, hfin_rel, pow_one, hq0]
  have hneg_u : (-1 : L) ^ d * (-u) ^ d = u ^ d := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  have hd_split : (-1 : L) ^ d = (-1 : L) ^ (d - 1) * (-1 : L) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_add, pow_one]
  calc
    (-1 : L) ^ d * ((-u) ^ d - c) = (-1 : L) ^ d * (-u) ^ d - (-1 : L) ^ d * c := mul_sub _ _ _
    _ = u ^ d - ((-1 : L) ^ (d - 1) * (-1 : L)) * c := by rw [hneg_u, hd_split]
    _ = u ^ d + (-1 : L) ^ (d - 1) * c := by ring

private noncomputable def adjoinRootEquivOfEq {K : Type*} [Field K] {p q : K[X]} (h : p = q) :
    AdjoinRoot p ≃ₐ[K] AdjoinRoot q :=
  h ▸ AlgEquiv.refl

private lemma adjoinRootEquivOfEq_root {K : Type*} [Field K] {p q : K[X]} (h : p = q) :
    adjoinRootEquivOfEq h (AdjoinRoot.root p) = AdjoinRoot.root q := by
  subst h
  simp [adjoinRootEquivOfEq]

private lemma irreducible_X_pow_sub_C_add_root_iff {K : Type*} [Field K] {d : ℕ} {a : K}
    {m : ℕ} (hm_irr : Irreducible ((X ^ d - C a : K[X]).polyIterate m)) :
    Irreducible ((X ^ d - C a : K[X]).polyIterate (m + 1)) ↔
      Irreducible (X ^ d - C (algebraMap K (AdjoinRoot ((X ^ d - C a : K[X]).polyIterate m)) a +
        AdjoinRoot.root ((X ^ d - C a : K[X]).polyIterate m))) := by
  set f : K[X] := X ^ d - C a
  set g : K[X] := f.polyIterate m
  have hcomp : f.polyIterate (m + 1) = g.comp f := polyIterate_succ_right f m
  rw [hcomp, Polynomial.irreducible_comp_iff, and_iff_right hm_irr]
  have hmap : f.map (AdjoinRoot.of g) - C (AdjoinRoot.root g) =
      X ^ d - C (algebraMap K (AdjoinRoot g) a + AdjoinRoot.root g) := by
    simp [f, Polynomial.map_sub, Polynomial.map_pow, sub_sub]
  rw [hmap]

private lemma adjoinRoot_polyIterate_succ_root_eval {F : Type*} [Field F] {d : ℕ} (a : F) (m : ℕ) :
    aeval
      (AdjoinRoot.root (X ^ d - C
        (algebraMap F (AdjoinRoot ((X ^ d - C a : F[X]).polyIterate m)) a +
          AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m))))
      ((X ^ d - C a : F[X]).polyIterate (m + 1)) = 0 := by
  set f : F[X] := X ^ d - C a
  set gm : F[X] := f.polyIterate m
  let Lm := AdjoinRoot gm
  set αm : Lm := AdjoinRoot.root gm
  set c : Lm := algebraMap F Lm a + αm
  let E := AdjoinRoot (X ^ d - C c : Lm[X])
  let αm1 : E := AdjoinRoot.root (X ^ d - C c : Lm[X])
  have hαm1_pow : αm1 ^ d - algebraMap Lm E c = 0 := by
    have hmk : aeval αm1 (X ^ d - C c : Lm[X]) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [map_sub, map_pow, aeval_X, aeval_C] using hmk
  have hf_αm1 : aeval αm1 f = algebraMap Lm E αm := by
    have hsub : aeval αm1 f = αm1 ^ d - algebraMap F E a := by
      simp only [f, map_sub, map_pow, aeval_X, aeval_C]
    have hc_eq : algebraMap Lm E c = algebraMap F E a + algebraMap Lm E αm := by
      simp [c, IsScalarTower.algebraMap_apply F Lm E]
    rw [hsub]
    linear_combination hαm1_pow + hc_eq
  rw [polyIterate_succ_right, aeval_comp, hf_αm1]
  have hgm_αm : aeval αm gm = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hcomm : aeval (algebraMap Lm E αm) gm = algebraMap Lm E (aeval αm gm) := by
    simpa only [IsScalarTower.algebraMap_eq F Lm E, aeval_def, eval₂_map] using
      (hom_eval₂ gm (algebraMap F Lm) (algebraMap Lm E) αm).symm
  rw [hcomm, hgm_αm, map_zero]

/-- Single tower step equivalence between `AdjoinRoot (f.polyIterate (m + 1))` and
`AdjoinRoot (X ^ d - C (a + root_m))` over `AdjoinRoot (f.polyIterate m)`. -/
private noncomputable def adjoinRootPolyIterateSuccEquiv {F : Type*} [Field F] {d : ℕ}
    (hd : 0 < d) (a : F) (m : ℕ)
    (hm_irr : Irreducible ((X ^ d - C a : F[X]).polyIterate m))
    (hm1_irr : Irreducible ((X ^ d - C a : F[X]).polyIterate (m + 1))) :
    AdjoinRoot ((X ^ d - C a : F[X]).polyIterate (m + 1)) ≃ₐ[F]
      AdjoinRoot (X ^ d - C
        (algebraMap F (AdjoinRoot ((X ^ d - C a : F[X]).polyIterate m)) a +
          AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m))) := by
  set f : F[X] := X ^ d - C a
  set gm : F[X] := f.polyIterate m
  have : Fact (Irreducible gm) := ⟨hm_irr⟩
  have : Fact (Irreducible (f.polyIterate (m + 1))) := ⟨hm1_irr⟩
  let Lm := AdjoinRoot gm
  set c : Lm := algebraMap F Lm a + AdjoinRoot.root gm
  have hrel_irr : Irreducible (X ^ d - C c : Lm[X]) :=
    (irreducible_X_pow_sub_C_add_root_iff hm_irr).mp hm1_irr
  have : Fact (Irreducible (X ^ d - C c : Lm[X])) := ⟨hrel_irr⟩
  let E := AdjoinRoot (X ^ d - C c : Lm[X])
  let αm1 : E := AdjoinRoot.root (X ^ d - C c : Lm[X])
  let ψ : AdjoinRoot (f.polyIterate (m + 1)) →ₐ[F] E :=
    AdjoinRoot.liftAlgHom (f.polyIterate (m + 1)) (Algebra.ofId F E) αm1
      (adjoinRoot_polyIterate_succ_root_eval a m)
  let pb_m := AdjoinRoot.powerBasis hm_irr.ne_zero
  let pb_m1 := AdjoinRoot.powerBasis hm1_irr.ne_zero
  let pb_E := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hd c)
  have : FiniteDimensional F Lm := pb_m.finite
  have : FiniteDimensional F (AdjoinRoot (f.polyIterate (m + 1))) := pb_m1.finite
  have : FiniteDimensional Lm E := pb_E.finite
  have : FiniteDimensional F E := Module.Finite.trans Lm E
  have hfin_m1 : Module.finrank F (AdjoinRoot (f.polyIterate (m + 1))) = d ^ (m + 1) := by
    rw [pb_m1.finrank, AdjoinRoot.powerBasis_dim, natDegree_polyIterate, natDegree_X_pow_sub_C]
  have hfin_Lm : Module.finrank F Lm = d ^ m := by
    rw [pb_m.finrank, AdjoinRoot.powerBasis_dim, natDegree_polyIterate, natDegree_X_pow_sub_C]
  have hfin_E_Lm : Module.finrank Lm E = d := by
    rw [pb_E.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hfin_E : Module.finrank F E = d ^ (m + 1) := by
    rw [← Module.finrank_mul_finrank F Lm E, hfin_Lm, hfin_E_Lm, pow_succ]
  have hinj : Function.Injective ψ.toLinearMap := RingHom.injective ψ.toRingHom
  have hsurj : Function.Surjective ψ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_m1.trans hfin_E.symm)).mp hinj
  exact AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩

private lemma adjoinRootPolyIterateSuccEquiv_root {F : Type*} [Field F] {d : ℕ}
    (hd : 0 < d) (a : F) (m : ℕ)
    (hm_irr : Irreducible ((X ^ d - C a : F[X]).polyIterate m))
    (hm1_irr : Irreducible ((X ^ d - C a : F[X]).polyIterate (m + 1))) :
    adjoinRootPolyIterateSuccEquiv hd a m hm_irr hm1_irr
      (AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate (m + 1))) =
      AdjoinRoot.root (X ^ d - C
        (algebraMap F (AdjoinRoot ((X ^ d - C a : F[X]).polyIterate m)) a +
          AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m))) := by
  exact AdjoinRoot.liftAlgHom_root
    ((X ^ d - C a : F[X]).polyIterate (m + 1))
    (Algebra.ofId F _)
    (AdjoinRoot.root _)
    (adjoinRoot_polyIterate_succ_root_eval a m)

private lemma neg_root_polyIterate_eval {F : Type*} [Field F] {d : ℕ} (heven : Even d) (a : F)
    {m : ℕ} (hm : 1 ≤ m) :
    aeval (-AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m))
      ((X ^ d - C a : F[X]).polyIterate m) = 0 := by
  set f : F[X] := X ^ d - C a
  set gm : F[X] := f.polyIterate m
  set αm : AdjoinRoot gm := AdjoinRoot.root gm
  have hgm_even : gm.comp (-X) = gm := by
    have hf_even : f.comp (-X) = f := by
      simp [f, sub_comp, pow_comp, heven.neg_pow]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction s with
    | zero => simpa only [zero_add, polyIterate_one, gm] using hf_even
    | succ s _ =>
      change (f.polyIterate ((s + 1) + 1)).comp (-X) = f.polyIterate ((s + 1) + 1)
      rw [polyIterate_succ_right, comp_assoc, hf_even, ← polyIterate_succ_right]
  have hcomp0 : aeval αm (gm.comp (-X)) = 0 := by
    rw [hgm_even, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [aeval_comp] using hcomp0

/-- Sign-flip endomorphism `root ↦ -root` on `AdjoinRoot (f.polyIterate m)` for `m ≥ 1` and
`Even d`. -/
private noncomputable def negRootEndo {F : Type*} [Field F] {d : ℕ} (heven : Even d) (a : F)
    {m : ℕ} (hm : 1 ≤ m) :
    AdjoinRoot ((X ^ d - C a : F[X]).polyIterate m) →ₐ[F]
      AdjoinRoot ((X ^ d - C a : F[X]).polyIterate m) :=
  AdjoinRoot.liftAlgHom ((X ^ d - C a : F[X]).polyIterate m)
    (Algebra.ofId F _) (-AdjoinRoot.root _) (neg_root_polyIterate_eval heven a hm)

private lemma negRootEndo_root {F : Type*} [Field F] {d : ℕ} (heven : Even d) (a : F)
    {m : ℕ} (hm : 1 ≤ m) :
    negRootEndo heven a hm (AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m)) =
      -AdjoinRoot.root ((X ^ d - C a : F[X]).polyIterate m) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Over any field $F$, let $d \ge 2$ with $4 \nmid d$, and let $f(X) = X^d - a \in F[X]$ with
$a \in F^\times$. If $n \ge 2$ is such that $f^{[n-1]}$ is irreducible over $F$ and $f^{[n]}$ is
reducible over $F$, then there exists a prime $l \mid d$ such that $P_n(a)$ is an $l$-th power in
$F^\times$. -/
theorem exists_prime_dvd_and_units_pow_eq_binomialOrbit {F : Type*} [Field F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) (a : Fˣ) {n : ℕ} (hn : 2 ≤ n)
    (hirr_prev : Irreducible ((X ^ d - C (a : F) : F[X]).polyIterate (n - 1)))
    (hred : ¬ Irreducible ((X ^ d - C (a : F) : F[X]).polyIterate n)) :
    ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : Fˣ, ((b ^ l : Fˣ) : F) = binomialOrbit d (a : F) n := by
  have hd_pos : 0 < d := by omega
  set f : F[X] := X ^ d - C (a : F)
  have hirr_all : ∀ j : ℕ, j ≤ n - 1 → Irreducible (f.polyIterate j) := by
    intro j hj
    obtain ⟨r, hr⟩ : ∃ r, j + r = n - 1 := ⟨n - 1 - j, by omega⟩
    have hcomp : f.polyIterate (n - 1) = (f.polyIterate j).comp (f.polyIterate r) := by
      rw [← hr, polyIterate_add]
    rw [hcomp, Polynomial.irreducible_comp_iff] at hirr_prev
    exact hirr_prev.1
  have : Fact (Irreducible (f.polyIterate (n - 1))) := ⟨hirr_prev⟩
  have hn_eq : n = (n - 1) + 1 := by omega
  rw [hn_eq, irreducible_X_pow_sub_C_add_root_iff hirr_prev] at hred
  have hred_cap :=
    mt (irreducible_X_pow_sub_C_iff_of_not_four_dvd
      (K := AdjoinRoot (f.polyIterate (n - 1))) hd4).mpr hred
  push Not at hred_cap
  rcases hred_cap with ⟨l, hl, hld, b₁, hb₁⟩
  have hdescent : ∀ k : ℕ, k ≤ n - 2 →
      ∃ b : AdjoinRoot (f.polyIterate (n - 1 - k)),
        b ^ l = algebraMap F (AdjoinRoot (f.polyIterate (n - 1 - k)))
          (binomialOrbit d (a : F) (k + 1)) +
          AdjoinRoot.root (f.polyIterate (n - 1 - k)) := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.sub_zero, zero_add, binomialOrbit_one]
      exact ⟨b₁, hb₁⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨bk, hbk⟩
      set m := n - 1 - (k + 1)
      have hm1 : 1 ≤ m := by omega
      have hm_succ : n - 1 - k = m + 1 := by omega
      let eqv := adjoinRootEquivOfEq (congrArg f.polyIterate hm_succ)
      have hbk' : (eqv bk) ^ l =
          algebraMap F (AdjoinRoot (f.polyIterate (m + 1))) (binomialOrbit d (a : F) (k + 1)) +
            AdjoinRoot.root (f.polyIterate (m + 1)) := by
        rw [← map_pow, hbk, map_add, AlgEquiv.commutes, adjoinRootEquivOfEq_root]
      have hm_irr : Irreducible (f.polyIterate m) := hirr_all m (by omega)
      have hm1_irr : Irreducible (f.polyIterate (m + 1)) := hirr_all (m + 1) (by omega)
      have : Fact (Irreducible (f.polyIterate m)) := ⟨hm_irr⟩
      let ψ := adjoinRootPolyIterateSuccEquiv hd_pos (a : F) m hm_irr hm1_irr
      let Lm := AdjoinRoot (f.polyIterate m)
      let αm : Lm := AdjoinRoot.root (f.polyIterate m)
      let c : Lm := algebraMap F Lm (a : F) + αm
      have hrel_irr : Irreducible (X ^ d - C c : Lm[X]) :=
        (irreducible_X_pow_sub_C_add_root_iff hm_irr).mp hm1_irr
      have hψ_root : ψ (AdjoinRoot.root (f.polyIterate (m + 1))) =
          AdjoinRoot.root (X ^ d - C c : Lm[X]) :=
        adjoinRootPolyIterateSuccEquiv_root hd_pos (a : F) m hm_irr hm1_irr
      have hE_pow : (ψ (eqv bk)) ^ l =
          algebraMap Lm (AdjoinRoot (X ^ d - C c : Lm[X]))
            (algebraMap F Lm (binomialOrbit d (a : F) (k + 1))) +
            AdjoinRoot.root (X ^ d - C c : Lm[X]) := by
        calc (ψ (eqv bk)) ^ l = ψ ((eqv bk) ^ l) := (map_pow ψ (eqv bk) l).symm
          _ = ψ (algebraMap F (AdjoinRoot (f.polyIterate (m + 1)))
                (binomialOrbit d (a : F) (k + 1)) +
                AdjoinRoot.root (f.polyIterate (m + 1))) := by rw [hbk']
          _ = ψ (algebraMap F (AdjoinRoot (f.polyIterate (m + 1)))
                (binomialOrbit d (a : F) (k + 1))) +
                ψ (AdjoinRoot.root (f.polyIterate (m + 1))) := map_add ψ _ _
          _ = algebraMap Lm (AdjoinRoot (X ^ d - C c : Lm[X]))
                (algebraMap F Lm (binomialOrbit d (a : F) (k + 1))) +
                AdjoinRoot.root (X ^ d - C c : Lm[X]) :=
            congrArg₂ (· + ·) (ψ.commutes (binomialOrbit d (a : F) (k + 1))) hψ_root
      have hnorm_pow : (Algebra.norm Lm (ψ (eqv bk))) ^ l =
          algebraMap F Lm (binomialOrbit d (a : F) (k + 2)) + (-1 : Lm) ^ (d - 1) * αm := by
        rw [← map_pow, hE_pow, norm_add_root_X_pow_sub_C hrel_irr]
        have hc_def : c = algebraMap F Lm (a : F) + αm := rfl
        have hpk := binomialOrbit_succ_succ d (a : F) k
        rw [hc_def, hpk, map_add, map_pow, map_mul]
        have hneg_map : algebraMap F Lm ((-1 : F) ^ (d - 1)) = (-1 : Lm) ^ (d - 1) := by
          rw [map_pow, map_neg, map_one]
        rw [hneg_map]
        ring
      rcases Nat.even_or_odd d with heven | hodd
      · have hodd_sub : Odd (d - 1) := by
          rcases heven with ⟨t, ht⟩
          exact ⟨t - 1, by omega⟩
        have hminus : (Algebra.norm Lm (ψ (eqv bk))) ^ l =
            algebraMap F Lm (binomialOrbit d (a : F) (k + 2)) - αm := by
          rw [hnorm_pow, hodd_sub.neg_one_pow]
          ring
        let τ := negRootEndo heven (a : F) hm1
        have hτ_root : τ αm = -αm := negRootEndo_root heven (a : F) hm1
        refine ⟨τ (Algebra.norm Lm (ψ (eqv bk))), ?_⟩
        rw [← map_pow, hminus, map_sub, AlgHom.commutes, hτ_root, sub_neg_eq_add]
      · have hev_sub : Even (d - 1) := by
          rcases hodd with ⟨t, ht⟩
          exact ⟨t, by omega⟩
        refine ⟨Algebra.norm Lm (ψ (eqv bk)), ?_⟩
        rw [hnorm_pow, hev_sub.neg_one_pow, one_mul]
  rcases hdescent (n - 2) le_rfl with ⟨b_pen, hb_pen⟩
  have hsub1 : n - 1 - (n - 2) = 1 := by omega
  have hadd1 : n - 2 + 1 = n - 1 := by omega
  let eqv1 := adjoinRootEquivOfEq (congrArg f.polyIterate hsub1 |>.trans (polyIterate_one f))
  have hb_pen' : (eqv1 b_pen) ^ l =
      algebraMap F (AdjoinRoot (X ^ d - C (a : F))) (binomialOrbit d (a : F) (n - 1)) +
        AdjoinRoot.root (X ^ d - C (a : F)) := by
    rw [← map_pow, hb_pen, hadd1, map_add, AlgEquiv.commutes, adjoinRootEquivOfEq_root]
  have hirr1 : Irreducible (X ^ d - C (a : F)) := by
    simpa only [polyIterate_one, f] using hirr_all 1 (by omega)
  have hbF : (Algebra.norm F (eqv1 b_pen)) ^ l = binomialOrbit d (a : F) n := by
    rw [← map_pow, hb_pen', norm_add_root_X_pow_sub_C hirr1]
    have hrec := (binomialOrbit_succ_of_one_le d (a : F) (show 1 ≤ n - 1 by omega)).symm
    rwa [show n - 1 + 1 = n by omega] at hrec
  have hPn_ne : binomialOrbit d (a : F) n ≠ 0 := by
    intro h0
    have hrec := (binomialOrbit_succ_of_one_le d (a : F) (show 1 ≤ n - 1 by omega)).symm
    rw [show n - 1 + 1 = n by omega, h0] at hrec
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    rcases Nat.even_or_odd (p * m) with heven | hodd
    · have hodd_sub : Odd (p * m - 1) := by
        rcases heven with ⟨t, ht⟩
        exact ⟨t - 1, by omega⟩
      rw [hodd_sub.neg_one_pow] at hrec
      have hpow_eq : binomialOrbit (p * m) (a : F) (n - 1) ^ (p * m) = (a : F) := by
        linear_combination hrec
      exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr1) p hp ⟨m, rfl⟩
        (binomialOrbit (p * m) (a : F) (n - 1) ^ m)
        (by rw [← pow_mul, mul_comm m p, hpow_eq])
    · have hev_sub : Even (p * m - 1) := by
        rcases hodd with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      rw [hev_sub.neg_one_pow, one_mul] at hrec
      have hpow_eq : (-binomialOrbit (p * m) (a : F) (n - 1)) ^ (p * m) = (a : F) := by
        rw [hodd.neg_pow]
        linear_combination -hrec
      exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr1) p hp ⟨m, rfl⟩
        ((-binomialOrbit (p * m) (a : F) (n - 1)) ^ m)
        (by rw [← pow_mul, mul_comm m p, hpow_eq])
  have hb0 : Algebra.norm F (eqv1 b_pen) ≠ 0 := by
    rintro h0
    exact hPn_ne (by rw [← hbF, h0, zero_pow hl.ne_zero])
  exact ⟨l, hl, hld, Units.mk0 (Algebra.norm F (eqv1 b_pen)) hb0, by simpa using hbF⟩

/-- Over any field $F$, if $d \ge 2$ with $4 \nmid d$ and $P_n(a) = 0$ for some $n \ge 2$,
then $X^d - a$ is reducible over $F$. -/
theorem not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero {F : Type*} [Field F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F} {n : ℕ} (hn : 2 ≤ n)
    (h0 : binomialOrbit d a n = 0) :
    ¬ Irreducible (X ^ d - C a) := by
  intro hirr
  have hprev : binomialOrbit d a (n - 1) ^ d + (-1 : F) ^ (d - 1) * a = 0 := by
    have hrec := (binomialOrbit_succ_of_one_le d a (show 1 ≤ n - 1 by omega)).symm
    rwa [show n - 1 + 1 = n by omega, h0] at hrec
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  rcases Nat.even_or_odd (p * m) with heven | hodd
  · have hodd_sub : Odd (p * m - 1) := by
      rcases heven with ⟨t, ht⟩
      exact ⟨t - 1, by omega⟩
    rw [hodd_sub.neg_one_pow] at hprev
    have hpow_eq : binomialOrbit (p * m) a (n - 1) ^ (p * m) = a := by linear_combination hprev
    exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr) p hp ⟨m, rfl⟩
      (binomialOrbit (p * m) a (n - 1) ^ m) (by rw [← pow_mul, mul_comm m p, hpow_eq])
  · have hev_sub : Even (p * m - 1) := by
      rcases hodd with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    rw [hev_sub.neg_one_pow, one_mul] at hprev
    have hpow_eq : (-binomialOrbit (p * m) a (n - 1)) ^ (p * m) = a := by
      rw [hodd.neg_pow]
      linear_combination -hprev
    exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr) p hp ⟨m, rfl⟩
      ((-binomialOrbit (p * m) a (n - 1)) ^ m) (by rw [← pow_mul, mul_comm m p, hpow_eq])

/-- Over a finite field $F$, if $d \ge 2$ with $4 \nmid d$, $a \in F$, $n \ge 1$, $l$ is a prime
dividing $d$, and $P_n(a) \in F^l$, then $(X^d - a)^{[n]}$ is reducible over $F$. -/
theorem not_irreducible_polyIterate_of_pow_eq_binomialOrbit {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F} {n : ℕ} (hn : 1 ≤ n)
    {l : ℕ} (hl : l.Prime) (hld : l ∣ d) (hpow : ∃ b : F, b ^ l = binomialOrbit d a n) :
    ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate n) := by
  have hd_pos : 0 < d := by omega
  intro hirr_n
  set f : F[X] := X ^ d - C a
  have hirr_all : ∀ j : ℕ, j ≤ n → Irreducible (f.polyIterate j) := by
    intro j hj
    obtain ⟨r, hr⟩ : ∃ r, j + r = n := ⟨n - j, by omega⟩
    have hcomp : f.polyIterate n = (f.polyIterate j).comp (f.polyIterate r) := by
      rw [← hr, polyIterate_add]
    rw [hcomp, Polynomial.irreducible_comp_iff] at hirr_n
    exact hirr_n.1
  have hirr1 : Irreducible (X ^ d - C a) := by
    simpa only [polyIterate_one, f] using hirr_all 1 hn
  rcases eq_or_ne n 1 with rfl | hn_ne1
  · rcases hpow with ⟨b, hb⟩
    rw [binomialOrbit_one] at hb
    exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr1) l hl hld b hb
  · have hn2 : 2 ≤ n := by omega
    have hlq : l ∣ Nat.card F - 1 := prime_dvd_card_sub_one_of_irreducible_X_pow_sub_C hirr1 hl hld
    have hascent : ∀ m : ℕ, m + 1 ≤ n - 1 →
        ∃ b : AdjoinRoot (f.polyIterate (m + 1)),
          b ^ l = algebraMap F (AdjoinRoot (f.polyIterate (m + 1)))
            (binomialOrbit d a (n - (m + 1))) + AdjoinRoot.root (f.polyIterate (m + 1)) := by
      intro m hm_le
      induction m with
      | zero =>
        rw [zero_add]
        have hnorm1 : Algebra.norm F
            (algebraMap F (AdjoinRoot (X ^ d - C a)) (binomialOrbit d a (n - 1)) +
              AdjoinRoot.root (X ^ d - C a)) = binomialOrbit d a n := by
          rw [norm_add_root_X_pow_sub_C hirr1]
          have hrec := (binomialOrbit_succ_of_one_le d a (show 1 ≤ n - 1 by omega)).symm
          rwa [show n - 1 + 1 = n by omega] at hrec
        have : Fact (Irreducible (X ^ d - C a)) := ⟨hirr1⟩
        let pb1' := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hd_pos a)
        have : FiniteDimensional F (AdjoinRoot (X ^ d - C a)) := pb1'.finite
        cases nonempty_fintype F
        let _ : Fintype (AdjoinRoot (X ^ d - C a)) := Module.fintypeOfFintype pb1'.basis
        have hpow1 : ∃ b : AdjoinRoot (X ^ d - C a),
            b ^ l = algebraMap F (AdjoinRoot (X ^ d - C a)) (binomialOrbit d a (n - 1)) +
              AdjoinRoot.root (X ^ d - C a) := by
          rw [exists_pow_eq_iff_norm_of_dvd hlq, hnorm1]
          exact hpow
        rcases hpow1 with ⟨b0, hb0⟩
        let eqv1 := adjoinRootEquivOfEq (polyIterate_one f).symm
        refine ⟨eqv1 b0, ?_⟩
        rw [← map_pow, hb0, map_add, AlgEquiv.commutes, adjoinRootEquivOfEq_root]
      | succ m ih =>
        have hk_lt : m + 1 < n - 1 := by omega
        rcases ih (Nat.le_of_lt hk_lt) with ⟨bk, hbk⟩
        have hgk_irr : Irreducible (f.polyIterate (m + 1)) := hirr_all (m + 1) (by omega)
        have hirr_k1 : Irreducible (f.polyIterate (m + 2)) := hirr_all (m + 2) (by omega)
        have : Fact (Irreducible (f.polyIterate (m + 1))) := ⟨hgk_irr⟩
        let Lk := AdjoinRoot (f.polyIterate (m + 1))
        let pbk := AdjoinRoot.powerBasis hgk_irr.ne_zero
        have : FiniteDimensional F Lk := pbk.finite
        cases nonempty_fintype F
        let _ : Fintype Lk := Module.fintypeOfFintype pbk.basis
        have hlLk : l ∣ Nat.card Lk - 1 := by
          have hdvd_card : Nat.card F - 1 ∣ Nat.card Lk - 1 := by
            rw [Module.natCard_eq_pow_finrank (K := F) (V := Lk)]
            simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (Module.finrank F Lk)
          exact dvd_trans hlq hdvd_card
        let αk : Lk := AdjoinRoot.root (f.polyIterate (m + 1))
        let c : Lk := algebraMap F Lk a + αk
        have hrel_irr : Irreducible (X ^ d - C c : Lk[X]) :=
          (irreducible_X_pow_sub_C_add_root_iff hgk_irr).mp hirr_k1
        have : Fact (Irreducible (X ^ d - C c : Lk[X])) := ⟨hrel_irr⟩
        let E := AdjoinRoot (X ^ d - C c : Lk[X])
        let pbE := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hd_pos c)
        have : FiniteDimensional Lk E := pbE.finite
        let _ : Fintype E := Module.fintypeOfFintype pbE.basis
        let αk1 : E := AdjoinRoot.root (X ^ d - C c : Lk[X])
        have htarget_Lk : ∃ b_adj : Lk,
            b_adj ^ l = algebraMap F Lk (binomialOrbit d a (n - (m + 1))) +
              (-1 : Lk) ^ (d - 1) * αk := by
          rcases Nat.even_or_odd d with heven | hodd
          · have hodd_sub : Odd (d - 1) := by
              rcases heven with ⟨t, ht⟩
              exact ⟨t - 1, by omega⟩
            rw [hodd_sub.neg_one_pow, neg_one_mul]
            let τ := negRootEndo heven a (show 1 ≤ m + 1 by omega)
            have hτ_root : τ αk = -αk := negRootEndo_root heven a (show 1 ≤ m + 1 by omega)
            refine ⟨τ bk, ?_⟩
            have hbk_Lk : bk ^ l = algebraMap F Lk (binomialOrbit d a (n - (m + 1))) + αk := hbk
            calc (τ bk) ^ l = τ (bk ^ l) := (map_pow τ bk l).symm
              _ = τ (algebraMap F Lk (binomialOrbit d a (n - (m + 1))) + αk) := by rw [hbk_Lk]
              _ = algebraMap F Lk (binomialOrbit d a (n - (m + 1))) + -αk := by
                rw [map_add, hτ_root]
                exact congrArg (· + -αk) (τ.commutes (binomialOrbit d a (n - (m + 1))))
          · have hev_sub : Even (d - 1) := by
              rcases hodd with ⟨t, ht⟩
              exact ⟨t, by omega⟩
            rw [hev_sub.neg_one_pow, one_mul]
            exact ⟨bk, hbk⟩
        have hnorm_E : Algebra.norm Lk
            (algebraMap Lk E (algebraMap F Lk (binomialOrbit d a (n - (m + 2)))) + αk1) =
              algebraMap F Lk (binomialOrbit d a (n - (m + 1))) + (-1 : Lk) ^ (d - 1) * αk := by
          rw [norm_add_root_X_pow_sub_C hrel_irr]
          have hrec := binomialOrbit_succ_of_one_le d a (show 1 ≤ n - (m + 2) by omega)
          have hidx : n - (m + 2) + 1 = n - (m + 1) := by omega
          rw [hidx] at hrec
          have hc_def : c = algebraMap F Lk a + αk := rfl
          have hneg_map : algebraMap F Lk ((-1 : F) ^ (d - 1)) = (-1 : Lk) ^ (d - 1) := by
            rw [map_pow, map_neg, map_one]
          rw [hc_def, ← map_pow, hrec, map_add, map_mul, hneg_map]
          ring
        have hpow_E : ∃ bE : E,
            bE ^ l = algebraMap Lk E (algebraMap F Lk (binomialOrbit d a (n - (m + 2)))) + αk1 := by
          rw [exists_pow_eq_iff_norm_of_dvd hlLk, hnorm_E]
          exact htarget_Lk
        let eψ := adjoinRootPolyIterateSuccEquiv hd_pos a (m + 1) hgk_irr hirr_k1
        have heψ_root : eψ (AdjoinRoot.root (f.polyIterate (m + 2))) = αk1 :=
          adjoinRootPolyIterateSuccEquiv_root hd_pos a (m + 1) hgk_irr hirr_k1
        rcases hpow_E with ⟨bE, hbE⟩
        refine ⟨eψ.symm bE, ?_⟩
        apply eψ.injective
        calc eψ ((eψ.symm bE) ^ l)
            = (eψ (eψ.symm bE)) ^ l := map_pow eψ _ l
          _ = bE ^ l := by rw [eψ.apply_symm_apply]
          _ = algebraMap Lk E (algebraMap F Lk (binomialOrbit d a (n - (m + 2)))) + αk1 := hbE
          _ = eψ (algebraMap F (AdjoinRoot (f.polyIterate (m + 2)))
                (binomialOrbit d a (n - (m + 2)))) +
              eψ (AdjoinRoot.root (f.polyIterate (m + 2))) :=
            congrArg₂ (· + ·) (eψ.commutes (binomialOrbit d a (n - (m + 2)))).symm heψ_root.symm
          _ = eψ (algebraMap F (AdjoinRoot (f.polyIterate (m + 2)))
                (binomialOrbit d a (n - (m + 2))) +
              AdjoinRoot.root (f.polyIterate (m + 2))) := (map_add eψ _ _).symm
    rcases hascent (n - 2) (by omega) with ⟨b_last, hb_last⟩
    have hidx_last : n - 2 + 1 = n - 1 := by omega
    let eqv_last := adjoinRootEquivOfEq (congrArg f.polyIterate hidx_last)
    have hb_last' : (eqv_last b_last) ^ l =
        algebraMap F (AdjoinRoot (f.polyIterate (n - 1))) a +
          AdjoinRoot.root (f.polyIterate (n - 1)) := by
      have h1 : n - (n - 2 + 1) = 1 := by omega
      rw [← map_pow, hb_last, h1, binomialOrbit_one, map_add, AlgEquiv.commutes,
        adjoinRootEquivOfEq_root]
    have hn_eq : n = (n - 1) + 1 := by omega
    have hirr_prev : Irreducible (f.polyIterate (n - 1)) := hirr_all (n - 1) (by omega)
    have : Fact (Irreducible (f.polyIterate (n - 1))) := ⟨hirr_prev⟩
    rw [hn_eq, irreducible_X_pow_sub_C_add_root_iff hirr_prev] at hirr_n
    have hirr_cap :=
      (irreducible_X_pow_sub_C_iff_of_not_four_dvd
        (K := AdjoinRoot (f.polyIterate (n - 1))) hd4).mp hirr_n
    exact hirr_cap l hl hld (eqv_last b_last) hb_last'

/-- Over a finite field $F$, if $d \ge 2$ with $4 \nmid d$, $a \in F^\times$, $n \ge 1$, $l$ is a
prime dividing $d$, and $P_n(a) = b^l$ for some $b \in F^\times$, then $(X^d - a)^{[n]}$ is
reducible over $F$. -/
theorem not_irreducible_polyIterate_of_units_pow_eq_binomialOrbit {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) (a : Fˣ) {n : ℕ} (hn : 1 ≤ n)
    {l : ℕ} (hl : l.Prime) (hld : l ∣ d) {b : Fˣ}
    (hb : ((b ^ l : Fˣ) : F) = binomialOrbit d (a : F) n) :
    ¬ Irreducible ((X ^ d - C (a : F) : F[X]).polyIterate n) :=
  not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hn hl hld ⟨(b : F), by simpa using hb⟩

end Lemma41

/-! ### 3. Minimal Repeat Indices $(n_0, m_0)$, Dynamical Stability, and First Hit Index -/

section MinimalRepeatAndStability

private lemma exists_repeat_binomialOrbit {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) :
    (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ m : ℕ, n₀ < m ∧ binomialOrbit d a n₀ = binomialOrbit d a m) := by
  cases nonempty_fintype F
  let g : Fin (Fintype.card F + 1) → F := fun i ↦ binomialOrbit d a (i.1 + 1)
  have hlt : Fintype.card F < Fintype.card (Fin (Fintype.card F + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
  rcases lt_trichotomy i.1 j.1 with hlt_ij | heq_ij | hgt_ij
  · exact ⟨i.1 + 1, Nat.succ_pos _, j.1 + 1, by omega, heq⟩
  · exact absurd (Fin.ext heq_ij) hij
  · exact ⟨j.1 + 1, Nat.succ_pos _, i.1 + 1, by omega, heq.symm⟩

/-- For a finite field $F$, exponent $d \in \mathbb{N}$, and scalar $a \in F$,
`firstRepeatStart d a` is the smallest integer $n_0 \ge 1$ for which there exists $m > n_0$ with
$P_{n_0}(a) = P_m(a)$. -/
noncomputable def firstRepeatStart {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) : ℕ := by
  classical
  exact Nat.find (exists_repeat_binomialOrbit d a)

/-- Defining specification of `firstRepeatStart d a`. -/
theorem firstRepeatStart_spec {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) :
    1 ≤ firstRepeatStart d a ∧
      ∃ m : ℕ, firstRepeatStart d a < m ∧
        binomialOrbit d a (firstRepeatStart d a) = binomialOrbit d a m := by
  classical
  exact Nat.find_spec (exists_repeat_binomialOrbit d a)

/-- Minimality of `firstRepeatStart d a` among all repeat start indices $n \ge 1$. -/
theorem firstRepeatStart_min {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) {n m : ℕ}
    (hn : 1 ≤ n) (hnm : n < m) (heq : binomialOrbit d a n = binomialOrbit d a m) :
    firstRepeatStart d a ≤ n := by
  classical
  exact Nat.find_le ⟨hn, m, hnm, heq⟩

/-- For a finite field $F$, exponent $d \in \mathbb{N}$, and scalar $a \in F$,
`firstRepeatEnd d a` is the smallest integer $m_0 > \mathrm{firstRepeatStart}\,d\,a$ such that
$P_{n_0}(a) = P_{m_0}(a)$. -/
noncomputable def firstRepeatEnd {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) : ℕ := by
  classical
  exact Nat.find (firstRepeatStart_spec d a).2

/-- Strict inequality `firstRepeatStart d a < firstRepeatEnd d a`. -/
theorem firstRepeatStart_lt_firstRepeatEnd {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) :
    firstRepeatStart d a < firstRepeatEnd d a := by
  classical
  exact (Nat.find_spec (firstRepeatStart_spec d a).2).1

/-- Orbit equality at `firstRepeatStart d a` and `firstRepeatEnd d a`. -/
theorem binomialOrbit_firstRepeatStart_eq_firstRepeatEnd {F : Type*} [Field F] [Finite F]
    (d : ℕ) (a : F) :
    binomialOrbit d a (firstRepeatStart d a) = binomialOrbit d a (firstRepeatEnd d a) := by
  classical
  exact (Nat.find_spec (firstRepeatStart_spec d a).2).2

/-- Minimality of `firstRepeatEnd d a` among all $m > \mathrm{firstRepeatStart}\,d\,a$ repeating
$P_{n_0}(a)$. -/
theorem firstRepeatEnd_min {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) {m : ℕ}
    (hm : firstRepeatStart d a < m)
    (heq : binomialOrbit d a (firstRepeatStart d a) = binomialOrbit d a m) :
    firstRepeatEnd d a ≤ m := by
  classical
  exact Nat.find_le ⟨hm, heq⟩

private lemma not_lt_and_eq_before_firstRepeatEnd {F : Type*} [Field F] [Finite F]
    (d : ℕ) (a : F) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj2 : j ≤ firstRepeatEnd d a - 1)
    (heq : binomialOrbit d a i = binomialOrbit d a j) : False := by
  have hlt_end := firstRepeatStart_lt_firstRepeatEnd d a
  have hn0_le : firstRepeatStart d a ≤ i := firstRepeatStart_min d a hi1 hij heq
  by_cases hn0_eq : i = firstRepeatStart d a
  · subst hn0_eq
    have hm0_le : firstRepeatEnd d a ≤ j := firstRepeatEnd_min d a hij heq
    omega
  · have hn0_lt_i : firstRepeatStart d a < i := by omega
    have hshift : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v →
        binomialOrbit d a u = binomialOrbit d a v →
        ∀ t : ℕ, binomialOrbit d a (u + t) = binomialOrbit d a (v + t) := by
      intro u v hu hv huv t
      induction t with
      | zero => simpa using huv
      | succ t iht =>
        rw [Nat.add_succ, Nat.add_succ,
          binomialOrbit_succ_of_one_le d a (by omega),
          binomialOrbit_succ_of_one_le d a (by omega), iht]
    set p := j - i
    have hp : 1 ≤ p := by omega
    have hmod_period : ∀ t : ℕ, binomialOrbit d a (i + t) = binomialOrbit d a (i + t % p) := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t iht =>
        by_cases hlt_p : t < p
        · rw [Nat.mod_eq_of_lt hlt_p]
        · have hge_p : p ≤ t := by omega
          have hstep_p : binomialOrbit d a (i + t) = binomialOrbit d a (i + (t - p)) := by
            have heq_ij := (hshift hi1 (by omega) heq (t - p)).symm
            have h1 : j + (t - p) = i + t := by omega
            rwa [h1] at heq_ij
          rw [hstep_p, iht (t - p) (by omega), Nat.mod_eq_sub_mod hge_p]
    have hm0_ge_i : i ≤ firstRepeatEnd d a := by omega
    have hm0_eq := hmod_period (firstRepeatEnd d a - i)
    rw [Nat.add_sub_of_le hm0_ge_i] at hm0_eq
    set s := i + (firstRepeatEnd d a - i) % p
    have hs_lt_j : s < j := by
      have hlt_mod : (firstRepeatEnd d a - i) % p < p := Nat.mod_lt _ (by omega)
      omega
    have hn0_lt_s : firstRepeatStart d a < s := by omega
    have hn0_eq_s : binomialOrbit d a (firstRepeatStart d a) = binomialOrbit d a s :=
      (binomialOrbit_firstRepeatStart_eq_firstRepeatEnd d a).trans hm0_eq
    have hm0_le_s : firstRepeatEnd d a ≤ s := firstRepeatEnd_min d a hn0_lt_s hn0_eq_s
    omega

/-- The prefix elements $P_1(a), \dots, P_{m_0 - 1}(a)$ up to `firstRepeatEnd d a - 1` are pairwise
distinct. -/
theorem injOn_binomialOrbit_Icc_firstRepeatEnd_sub_one {F : Type*} [Field F] [Finite F]
    (d : ℕ) (a : F) :
    Set.InjOn (binomialOrbit d a) (Set.Icc 1 (firstRepeatEnd d a - 1)) := by
  intro i hi j hj heq
  rcases Set.mem_Icc.mp hi with ⟨hi1, hi2⟩
  rcases Set.mem_Icc.mp hj with ⟨hj1, hj2⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (not_lt_and_eq_before_firstRepeatEnd d a hi1 hij hj2 heq).elim
  · rfl
  · exact (not_lt_and_eq_before_firstRepeatEnd d a hj1 hji hi2 heq.symm).elim

/-- For any repeat $1 \le i < j$ with $P_i(a) = P_j(a)$, one has `firstRepeatEnd d a ≤ j`. -/
theorem firstRepeatEnd_le_of_eq {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (heq : binomialOrbit d a i = binomialOrbit d a j) :
    firstRepeatEnd d a ≤ j := by
  by_contra hlt
  have hi_mem : i ∈ Set.Icc 1 (firstRepeatEnd d a - 1) := ⟨hi, by omega⟩
  have hj_mem : j ∈ Set.Icc 1 (firstRepeatEnd d a - 1) := ⟨by omega, by omega⟩
  have hij_eq := injOn_binomialOrbit_Icc_firstRepeatEnd_sub_one d a hi_mem hj_mem heq
  omega

/-- Over a finite field $F$, the minimal repeat index `firstRepeatEnd d a` satisfies
`firstRepeatEnd d a ≤ Nat.card F + 1`. -/
theorem firstRepeatEnd_le_card_add_one {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) :
    firstRepeatEnd d a ≤ Nat.card F + 1 := by
  cases nonempty_fintype F
  have hinj := injOn_binomialOrbit_Icc_firstRepeatEnd_sub_one d a
  set M := firstRepeatEnd d a - 1
  have hlt_end := firstRepeatStart_lt_firstRepeatEnd d a
  have hn0_ge1 := (firstRepeatStart_spec d a).1
  let g : Fin M → F := fun k ↦ binomialOrbit d a (k.1 + 1)
  have hg_inj : Function.Injective g := by
    intro u v huv
    have hu : u.1 + 1 ∈ Set.Icc 1 M := ⟨Nat.succ_pos _, by omega⟩
    have hv : v.1 + 1 ∈ Set.Icc 1 M := ⟨Nat.succ_pos _, by omega⟩
    have heq := hinj hu hv huv
    exact Fin.ext (by omega)
  have hcard_le : Fintype.card (Fin M) ≤ Fintype.card F := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard_le
  omega

/-- Over a finite field $F$, for any $a \in F$, the full orbit $\{P_n(a) \mid n \ge 1\}$ equals the
finite prefix $\{P_1(a), \dots, P_{m_0 - 1}(a)\}$ where $m_0 = \mathrm{firstRepeatEnd}\,d\,a$. -/
theorem image_binomialOrbit_Ici_eq_Icc {F : Type*} [Field F] [Finite F] (d : ℕ) (a : F) :
    binomialOrbit d a '' Set.Ici 1 =
      binomialOrbit d a '' Set.Icc 1 (firstRepeatEnd d a - 1) := by
  set n₀ := firstRepeatStart d a
  set m₀ := firstRepeatEnd d a
  have hn₀ : 1 ≤ n₀ := (firstRepeatStart_spec d a).1
  have hlt : n₀ < m₀ := firstRepeatStart_lt_firstRepeatEnd d a
  have hrep : binomialOrbit d a n₀ = binomialOrbit d a m₀ :=
    binomialOrbit_firstRepeatStart_eq_firstRepeatEnd d a
  have hshift : ∀ t : ℕ, binomialOrbit d a (n₀ + t) = binomialOrbit d a (m₀ + t) := by
    intro t
    induction t with
    | zero => simpa using hrep
    | succ t iht =>
      rw [Nat.add_succ, Nat.add_succ,
        binomialOrbit_succ_of_one_le d a (by omega),
        binomialOrbit_succ_of_one_le d a (by omega), iht]
  apply Set.Subset.antisymm
  · rintro _ ⟨n, hn, rfl⟩
    rw [Set.mem_Ici] at hn
    have hreduce : ∀ k : ℕ, 1 ≤ k → ∃ r ∈ Set.Icc 1 (m₀ - 1),
        binomialOrbit d a k = binomialOrbit d a r := by
      intro k hk
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        by_cases hle : k ≤ m₀ - 1
        · exact ⟨k, ⟨hk, hle⟩, rfl⟩
        · have hk_ge : m₀ ≤ k := by omega
          have heq_step := hshift (k - m₀)
          rw [Nat.add_sub_of_le hk_ge] at heq_step
          set k' := n₀ + (k - m₀)
          rcases ihk k' (by omega) (by omega) with ⟨r, hr, hkr⟩
          exact ⟨r, hr, heq_step.symm.trans hkr⟩
    rcases hreduce n hn with ⟨r, hr, hnr⟩
    exact ⟨r, hr, hnr.symm⟩
  · exact Set.image_mono fun k hk ↦ hk.1

/-- Over a finite field $F$, for any $d \ge 2$ with $4 \nmid d$ and any $a \in F$, the binomial
$f(X) = X^d - a \in F[X]$ is dynamically stable over $F$ if and only if for every prime $l \mid d$
and every $k \in \{1, \dots, m_0 - 1\}$ (where $m_0 = \mathrm{firstRepeatEnd}\,d\,a$),
$P_k(a) \notin F^l$ (which in particular entails $P_k(a) \neq 0$ since $0 = 0^l \in F^l$). -/
theorem isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd {F : Type*} [Field F]
    [Finite F] {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) (a : F) :
    (X ^ d - C a : F[X]).IsDynamicallyStable ↔
      ∀ l : ℕ, l.Prime → l ∣ d →
        ∀ k : ℕ, 1 ≤ k → k ≤ firstRepeatEnd d a - 1 → ∀ b : F, b ^ l ≠ binomialOrbit d a k := by
  constructor
  · intro hstab l hl hld k hk1 _ b hb
    exact not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hk1 hl hld ⟨b, hb⟩
      (hstab.irreducible_polyIterate k)
  · intro hcond
    rw [Polynomial.isDynamicallyStable_iff_forall_one_le]
    by_contra! hnot
    classical
    let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate n)
    have hexP : ∃ n, P n := hnot
    set n := Nat.find hexP
    have hn_spec : 1 ≤ n ∧ ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate n) := Nat.find_spec hexP
    have ha_ne0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, hl, hld⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hlt_end := firstRepeatStart_lt_firstRepeatEnd d (0 : F)
      have hn0_ge1 := (firstRepeatStart_spec d (0 : F)).1
      exact hcond l hl hld 1 le_rfl (by omega) 0 (by simp [zero_pow hl.ne_zero])
    rcases eq_or_ne n 1 with hn1 | hn_ne1
    · have hred1 : ¬ Irreducible (X ^ d - C a) := by
        simpa only [hn1, polyIterate_one] using hn_spec.2
      rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4] at hred1
      push Not at hred1
      rcases hred1 with ⟨l, hl, hld, b, hb⟩
      have hlt_end := firstRepeatStart_lt_firstRepeatEnd d a
      have hn0_ge1 := (firstRepeatStart_spec d a).1
      exact hcond l hl hld 1 le_rfl (by omega) b (by simpa only [binomialOrbit_one] using hb)
    · have hn2 : 2 ≤ n := by omega
      have hirr_prev : Irreducible ((X ^ d - C a : F[X]).polyIterate (n - 1)) := by
        by_contra hred_prev
        have hle : n ≤ n - 1 := Nat.find_min' hexP ⟨by omega, hred_prev⟩
        omega
      let ua : Fˣ := Units.mk0 a ha_ne0
      obtain ⟨l, hl, hld, ub, hub⟩ :=
        exists_prime_dvd_and_units_pow_eq_binomialOrbit hd hd4 ua hn2 hirr_prev hn_spec.2
      have hmem : binomialOrbit d a n ∈ binomialOrbit d a '' Set.Ici 1 :=
        ⟨n, hn_spec.1, rfl⟩
      rw [image_binomialOrbit_Ici_eq_Icc d a] at hmem
      rcases hmem with ⟨k, ⟨hk1, hk2⟩, hkn⟩
      exact hcond l hl hld k hk1 hk2 (ub : F) (by
        have hub' : (ub : F) ^ l = binomialOrbit d a n := by simpa [ua] using hub
        rw [hub', hkn])

/-- Explicit-binder form of the dynamical stability criterion matching the source statement:
given any integers $1 \le n_0 < m_0$ that are minimal (first $n_0$, then $m_0$) with
$P_{n_0}(a) = P_{m_0}(a)$, $X^d - a$ is dynamically stable over $F$ if and only if
$P_k(a) \notin F^l$ for every prime $l \mid d$ and every $k \in \{1, \dots, m_0 - 1\}$. -/
theorem isDynamicallyStable_X_pow_sub_C_iff_of_minimal_repeat {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) (a : F) {n₀ m₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hnm : n₀ < m₀) (heq : binomialOrbit d a n₀ = binomialOrbit d a m₀)
    (hn₀_min : ∀ n' m' : ℕ, 1 ≤ n' → n' < m' → binomialOrbit d a n' = binomialOrbit d a m' →
      n₀ ≤ n')
    (hm₀_min : ∀ m' : ℕ, n₀ < m' → binomialOrbit d a n₀ = binomialOrbit d a m' → m₀ ≤ m') :
    (X ^ d - C a : F[X]).IsDynamicallyStable ↔
      ∀ l : ℕ, l.Prime → l ∣ d →
        ∀ k : ℕ, 1 ≤ k → k ≤ m₀ - 1 → ∀ b : F, b ^ l ≠ binomialOrbit d a k := by
  have hn₀_eq : n₀ = firstRepeatStart d a := by
    apply le_antisymm
    · exact hn₀_min (firstRepeatStart d a) (firstRepeatEnd d a)
        (firstRepeatStart_spec d a).1 (firstRepeatStart_lt_firstRepeatEnd d a)
        (binomialOrbit_firstRepeatStart_eq_firstRepeatEnd d a)
    · exact firstRepeatStart_min d a hn₀ hnm heq
  subst hn₀_eq
  have hm₀_eq : m₀ = firstRepeatEnd d a := by
    apply le_antisymm
    · exact hm₀_min (firstRepeatEnd d a) (firstRepeatStart_lt_firstRepeatEnd d a)
        (binomialOrbit_firstRepeatStart_eq_firstRepeatEnd d a)
    · exact firstRepeatEnd_min d a hnm heq
  rw [hm₀_eq]
  exact isDynamicallyStable_X_pow_sub_C_iff_forall_lt_firstRepeatEnd hd hd4 a

/-- Given that some positive iterate index $n \ge 1$ has $P_n(a) \in F^l$ for a prime $l \mid d$,
`firstPowerIndex h` is the smallest positive integer $n_0 \ge 1$ satisfying this property. -/
noncomputable def firstPowerIndex {F : Type*} [Field F] {d : ℕ} {a : F}
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n) :
    ℕ := by
  classical
  exact Nat.find h

/-- Defining specification of `firstPowerIndex h`. -/
theorem firstPowerIndex_spec {F : Type*} [Field F] {d : ℕ} {a : F}
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n) :
    1 ≤ firstPowerIndex h ∧
      ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a (firstPowerIndex h) := by
  classical
  exact Nat.find_spec h

/-- Minimality of `firstPowerIndex h`. -/
theorem firstPowerIndex_le {F : Type*} [Field F] {d : ℕ} {a : F}
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n)
    {n : ℕ} (hn : 1 ≤ n)
    (hn_pow : ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n) :
    firstPowerIndex h ≤ n := by
  classical
  exact Nat.find_le ⟨hn, hn_pow⟩

/-- When $d \ge 2$ and $4 \nmid d$, if the minimal prime-power index $n_0$ satisfies $n_0 \ge 2$,
then automatically $P_{n_0}(a) \neq 0$ (because $P_{n_0}(a) = 0$ makes $X^d - a$ reducible, forcing
$P_1(a) = a \in F^l$ for some prime $l \mid d$ and hence $n_0 = 1$). -/
theorem binomialOrbit_firstPowerIndex_ne_zero_of_two_le {F : Type*} [Field F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F}
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n)
    (hn₀ : 2 ≤ firstPowerIndex h) :
    binomialOrbit d a (firstPowerIndex h) ≠ 0 := by
  intro h0
  have hred1 : ¬ Irreducible (X ^ d - C a) :=
    not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero hd hd4 hn₀ h0
  rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4] at hred1
  push Not at hred1
  rcases hred1 with ⟨l, hl, hld, b, hb⟩
  have hle1 : firstPowerIndex h ≤ 1 :=
    firstPowerIndex_le h le_rfl ⟨l, hl, hld, b, by simpa only [binomialOrbit_one] using hb⟩
  omega

/-- Over a finite field $F$, let $d \ge 2$ with $4 \nmid d$, and let $f(X) = X^d - a \in F[X]$ with
$a \neq 0$. Suppose there exist $n \ge 1$ and a prime $l \mid d$ such that $P_n(a) \in F^l$, and
let $n_0 \ge 1$ be the smallest positive integer with this property:
1. If $P_{n_0}(a) = 0$ or $n_0 = 1$, then $f$ is reducible over $F$.
2. If $n_0 \ge 2$, then $f^{[n_0]}$ is reducible over $F$ while $f^{[n_0 - 1]}$ is irreducible over
   $F$.
3. In every case, $X^d - P_{n_0}(a)$ is reducible over $F$. -/
theorem not_irreducible_at_firstPowerIndex {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 2 ≤ d) (hd4 : ¬ 4 ∣ d) {a : F} (ha : a ≠ 0) {n₀ : ℕ} (hn₀1 : 1 ≤ n₀)
    (hn₀_pow : ∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a n₀)
    (hn₀_min : ∀ m : ℕ, 1 ≤ m →
      (∃ l : ℕ, l.Prime ∧ l ∣ d ∧ ∃ b : F, b ^ l = binomialOrbit d a m) → n₀ ≤ m) :
    ((binomialOrbit d a n₀ = 0 ∨ n₀ = 1) → ¬ Irreducible (X ^ d - C a)) ∧
      (2 ≤ n₀ → ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate n₀) ∧
        Irreducible ((X ^ d - C a : F[X]).polyIterate (n₀ - 1))) ∧
      ¬ Irreducible (X ^ d - C (binomialOrbit d a n₀)) := by
  rcases hn₀_pow with ⟨l₀, hl₀, hld₀, b₀, hb₀⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro (h0 | rfl)
    · rcases eq_or_ne n₀ 1 with rfl | hne1
      · rw [binomialOrbit_one] at h0
        exact absurd h0 ha
      · exact not_irreducible_X_pow_sub_C_of_binomialOrbit_eq_zero hd hd4 (by omega) h0
    · rw [binomialOrbit_one] at hb₀
      intro hirr
      exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr) l₀ hl₀ hld₀ b₀ hb₀
  · intro hn₀2
    refine ⟨not_irreducible_polyIterate_of_pow_eq_binomialOrbit hd hd4 hn₀1 hl₀ hld₀ ⟨b₀, hb₀⟩,
      ?_⟩
    by_contra hred_prev
    classical
    let Q : ℕ → Prop := fun m ↦ 1 ≤ m ∧ ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate m)
    have hexQ : ∃ m, Q m := ⟨n₀ - 1, by omega, hred_prev⟩
    set m := Nat.find hexQ
    have hm_spec : 1 ≤ m ∧ ¬ Irreducible ((X ^ d - C a : F[X]).polyIterate m) := Nat.find_spec hexQ
    have hm_le : m ≤ n₀ - 1 := Nat.find_min' hexQ ⟨by omega, hred_prev⟩
    rcases eq_or_ne m 1 with hm1 | hm_ne1
    · have hred1 : ¬ Irreducible (X ^ d - C a) := by
        simpa only [hm1, polyIterate_one] using hm_spec.2
      rw [irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4] at hred1
      push Not at hred1
      rcases hred1 with ⟨l, hl, hld, b, hb⟩
      have hle1 := hn₀_min 1 le_rfl ⟨l, hl, hld, b, by simpa only [binomialOrbit_one] using hb⟩
      omega
    · have hm2 : 2 ≤ m := by omega
      have hirr_m_prev : Irreducible ((X ^ d - C a : F[X]).polyIterate (m - 1)) := by
        by_contra hred_mp
        have hle : m ≤ m - 1 := Nat.find_min' hexQ ⟨by omega, hred_mp⟩
        omega
      obtain ⟨l, hl, hld, ub, hub⟩ :=
        exists_prime_dvd_and_units_pow_eq_binomialOrbit hd hd4 (Units.mk0 a ha) hm2 hirr_m_prev
          hm_spec.2
      have hle_m := hn₀_min m hm_spec.1 ⟨l, hl, hld, (ub : F), by simpa using hub⟩
      omega
  · intro hirr_Pn
    exact ((irreducible_X_pow_sub_C_iff_of_not_four_dvd hd4).mp hirr_Pn) l₀ hl₀ hld₀ b₀ hb₀

end MinimalRepeatAndStability

end Papers.arxiv_2212_10518
