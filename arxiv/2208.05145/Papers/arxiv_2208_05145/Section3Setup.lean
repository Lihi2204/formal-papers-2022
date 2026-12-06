module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Santicola, "Reverse Engineered
   Diophantine Equations over $\mathbb{Q}$", arXiv:2208.05145 (v1),
   https://arxiv.org/abs/2208.05145, DOI: https://doi.org/10.5802/jtnb.1268. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2208_05145.Preliminaries

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Explicit Polynomial Construction, Reduced Fractions, and Lemma 9

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Section 3 construction, reduced-fraction arithmetic, and Lemma 9 of Katerina Santicola, *Reverse
engineered Diophantine equations over $\mathbb{Q}$* (`arXiv:2208.05145v1`), in
`namespace Papers.arxiv_2208_05145` (`main.tex`):

1. **Section 3 parameters and polynomials** (`\eqref{eqn:kdef}`–`\eqref{eqn:fSdef}`):
   `santicolaExp` ($k$), `santicolaRootPoly` ($F_S$), `santicolaNonzeroRoots`, `santicolaKappa`
   ($\kappa_S$), `santicolaShift` ($s = 2^{\kappa_S} - 1$), `santicolaFactor` ($g_S$),
   `santicolaAux` ($h_S$), and `santicolaPoly` ($f_S$), together with their `_def` equations,
   evaluation identities, and threshold dominance `santicolaThreshold_le_santicolaShift`.
2. **Reduced-fraction arithmetic and Lemma 9** (`\eqref{eqn:uvdef}`–`\eqref{eqn:gh}`):
   `santicolaProdA` ($A$), `santicolaRedB` ($B$), `santicolaRedW` ($w$), coprimality
   `isCoprime_santicolaRedB_santicolaRedW`, vanishing equivalence `santicolaRedB_eq_zero_iff_mem`,
   cleared-denominator identities `aeval_santicolaFactor_mul_pow_santicolaRedW` and
   `aeval_santicolaAux_mul_den_mul_pow_santicolaRedW`, and `Lemma 9`
   (`exists_pow_two_eq_gcd_santicolaRedB_pow_add`: $\gcd(B^k + w^k, v) = 2^e$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_05145

open Polynomial

/-! ### 1. Explicit Parameters and Polynomials -/

/-- Santicola's exponent $k := \mathrm{lcm}(4,\; \mathrm{lcm}_{p \mid \prod_{\beta \in S} c_\beta}
(p - 1))$, divisible by $4$ and by $p - 1$ for every prime factor $p$ of the denominator of any
element of $S$. -/
def santicolaExp (S : Finset ℚ) : ℕ :=
  Nat.lcm 4 ((∏ β ∈ S, β.den).primeFactors.lcm (fun p ↦ p - 1))

theorem santicolaExp_def (S : Finset ℚ) :
    santicolaExp S = Nat.lcm 4 ((∏ β ∈ S, β.den).primeFactors.lcm (fun p ↦ p - 1)) := by rfl

/-- Four divides Santicola's exponent `santicolaExp S` for every finite subset
$S \subseteq \mathbb{Q}$. -/
theorem four_dvd_santicolaExp (S : Finset ℚ) : 4 ∣ santicolaExp S := Nat.dvd_lcm_left 4 _

/-- Santicola's exponent satisfies $4 \le \mathrm{santicolaExp}(S)$ for every finite subset
$S \subseteq \mathbb{Q}$. -/
theorem four_le_santicolaExp (S : Finset ℚ) : 4 ≤ santicolaExp S := by
  have hlcm_ne : (∏ β ∈ S, β.den).primeFactors.lcm (fun p ↦ p - 1) ≠ 0 := by
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨p, hp, hp0⟩
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    omega
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) hlcm_ne))
    (four_dvd_santicolaExp S)

/-- Santicola's exponent `santicolaExp S` is even for every finite subset
$S \subseteq \mathbb{Q}$. -/
theorem even_santicolaExp (S : Finset ℚ) : Even (santicolaExp S) := by
  obtain ⟨m, hm⟩ := four_dvd_santicolaExp S
  exact ⟨2 * m, by omega⟩

/-- For every $\beta \in S$ and every prime $p$ dividing the denominator $\beta.\mathrm{den}$,
$p - 1$ divides `santicolaExp S`. -/
theorem dvd_santicolaExp_of_prime_dvd_den {S : Finset ℚ} {β : ℚ} (hβ : β ∈ S)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ β.den) : p - 1 ∣ santicolaExp S := by
  have hp_prod : p ∣ ∏ γ ∈ S, γ.den :=
    dvd_trans hp_dvd (Finset.dvd_prod_of_mem (fun γ ↦ γ.den) hβ)
  have hprod_ne : (∏ γ ∈ S, γ.den) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ _ ↦ γ.den_nz
  have hp_mem : p ∈ (∏ γ ∈ S, γ.den).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hp_prod, hprod_ne⟩
  exact dvd_trans (Finset.dvd_lcm (f := fun q ↦ q - 1) hp_mem) (Nat.dvd_lcm_right 4 _)

/-- Santicola's auxiliary root polynomial
$F_S(X) := \prod_{\beta \in S} (c_\beta X - a_\beta)^2 - 1 \in \mathbb{Z}[X]$. -/
noncomputable def santicolaRootPoly (S : Finset ℚ) : Polynomial ℤ :=
  (∏ β ∈ S, (C (β.den : ℤ) * X - C β.num) ^ 2) - 1

theorem santicolaRootPoly_def (S : Finset ℚ) :
    santicolaRootPoly S = (∏ β ∈ S, (C (β.den : ℤ) * X - C β.num) ^ 2) - 1 := by rfl

@[simp]
theorem aeval_santicolaRootPoly (S : Finset ℚ) (x : ℚ) :
    aeval x (santicolaRootPoly S) =
      (∏ β ∈ S, ((β.den : ℚ) * x - β.num) ^ 2) - 1 := by
  rw [santicolaRootPoly_def, map_sub, map_one, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [map_pow, map_sub, map_mul, aeval_C, aeval_X, aeval_C]
  simp [eq_intCast]

private lemma den_mul_sub_num_self (β : ℚ) : (β.den : ℚ) * β - β.num = 0 := by
  rw [mul_comm, Rat.mul_den_eq_num, sub_self]

/-- Evaluating $F_S$ at any member $\beta \in S$ yields $-1$. -/
theorem aeval_santicolaRootPoly_of_mem {S : Finset ℚ} {β : ℚ} (hβ : β ∈ S) :
    aeval β (santicolaRootPoly S) = -1 := by
  rw [aeval_santicolaRootPoly, Finset.prod_eq_zero hβ]
  · ring
  · rw [den_mul_sub_num_self, zero_pow two_ne_zero]

/-- Whenever $S$ is nonempty, the rationalized polynomial $F_S(X) \in \mathbb{Q}[X]$ is nonzero. -/
theorem map_santicolaRootPoly_ne_zero {S : Finset ℚ} (hS : S.Nonempty) :
    (santicolaRootPoly S).map (Int.castRingHom ℚ) ≠ 0 := by
  rcases hS with ⟨β₀, hβ₀⟩
  intro hzero
  have heval : aeval β₀ (santicolaRootPoly S) =
      ((santicolaRootPoly S).map (Int.castRingHom ℚ)).eval β₀ := by
    rw [aeval_def, ← eval_map]; rfl
  rw [hzero, eval_zero, aeval_santicolaRootPoly_of_mem hβ₀] at heval
  norm_num at heval

/-- The finite set of nonzero rational roots of $F_S(X)$ over $\mathbb{Q}$. -/
noncomputable def santicolaNonzeroRoots (S : Finset ℚ) : Finset ℚ :=
  (((santicolaRootPoly S).map (Int.castRingHom ℚ)).roots.toFinset).erase 0

theorem santicolaNonzeroRoots_def (S : Finset ℚ) :
    santicolaNonzeroRoots S =
      (((santicolaRootPoly S).map (Int.castRingHom ℚ)).roots.toFinset).erase 0 := by rfl

/-- For nonempty $S \subseteq \mathbb{Q}$, a rational $x \in \mathbb{Q}$ belongs to
`santicolaNonzeroRoots S` if and only if $x \neq 0$ and $F_S(x) = 0$. -/
theorem mem_santicolaNonzeroRoots_iff {S : Finset ℚ} (hS : S.Nonempty) {x : ℚ} :
    x ∈ santicolaNonzeroRoots S ↔ x ≠ 0 ∧ aeval x (santicolaRootPoly S) = 0 := by
  rw [santicolaNonzeroRoots_def, Finset.mem_erase, Multiset.mem_toFinset,
    Polynomial.mem_roots (map_santicolaRootPoly_ne_zero hS), Polynomial.IsRoot.def,
    show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.eval_map_algebraMap]

/-- The positive exponent parameter $\kappa_S \ge 1$ in $s = 2^{\kappa_S} - 1$, defined as
$1 + \max_{\delta \in \mathrm{santicolaNonzeroRoots}(S)} D(4 \delta)$. -/
noncomputable def santicolaKappa (S : Finset ℚ) : ℕ :=
  (santicolaNonzeroRoots S).sup (fun δ ↦ santicolaThreshold (4 * δ)) + 1

theorem santicolaKappa_def (S : Finset ℚ) :
    santicolaKappa S =
      (santicolaNonzeroRoots S).sup (fun δ ↦ santicolaThreshold (4 * δ)) + 1 := by rfl

/-- Santicola's parameter $\kappa_S$ satisfies $\kappa_S \ge 1$. -/
theorem one_le_santicolaKappa (S : Finset ℚ) : 1 ≤ santicolaKappa S := Nat.le_add_left 1 _

/-- Santicola's dyadic shift exponent $s := 2^{\kappa_S} - 1 \in \mathbb{N}$. -/
noncomputable def santicolaShift (S : Finset ℚ) : ℕ :=
  2 ^ santicolaKappa S - 1

theorem santicolaShift_def (S : Finset ℚ) : santicolaShift S = 2 ^ santicolaKappa S - 1 := by rfl

/-- Adding $1$ to Santicola's shift recovers $2^{\kappa_S}$. -/
theorem santicolaShift_add_one (S : Finset ℚ) : santicolaShift S + 1 = 2 ^ santicolaKappa S := by
  rw [santicolaShift_def]
  exact Nat.sub_add_cancel (Nat.one_le_pow (santicolaKappa S) 2 (by decide))

/-- For every nonzero rational root $\delta \in \mathrm{santicolaNonzeroRoots}(S)$ of $F_S$,
Santicola's threshold satisfies $D(4 \delta) \le s$. -/
theorem santicolaThreshold_le_santicolaShift {S : Finset ℚ} {δ : ℚ}
    (hδ : δ ∈ santicolaNonzeroRoots S) :
    santicolaThreshold (4 * δ) ≤ santicolaShift S := by
  have hle_sup : santicolaThreshold (4 * δ) ≤
      (santicolaNonzeroRoots S).sup (fun γ ↦ santicolaThreshold (4 * γ)) :=
    Finset.le_sup (f := fun γ ↦ santicolaThreshold (4 * γ)) hδ
  have hlt_kappa : santicolaThreshold (4 * δ) < santicolaKappa S := by
    rw [santicolaKappa_def]; omega
  have hkappa_lt : santicolaKappa S < 2 ^ santicolaKappa S := (santicolaKappa S).lt_two_pow_self
  have hshift := santicolaShift_add_one S
  omega

/-- The factor $g_S(X) := \prod_{\beta \in S} (c_\beta X - a_\beta)^k + 1 \in \mathbb{Z}[X]$ in
Santicola's construction. -/
noncomputable def santicolaFactor (S : Finset ℚ) : Polynomial ℤ :=
  (∏ β ∈ S, (C (β.den : ℤ) * X - C β.num) ^ santicolaExp S) + 1

theorem santicolaFactor_def (S : Finset ℚ) :
    santicolaFactor S = (∏ β ∈ S, (C (β.den : ℤ) * X - C β.num) ^ santicolaExp S) + 1 := by rfl

/-- The auxiliary polynomial $h_S(X) := (X - 2^s) g_S(X) + 2^s \in \mathbb{Z}[X]$ in Santicola's
construction. -/
noncomputable def santicolaAux (S : Finset ℚ) : Polynomial ℤ :=
  (X - C ((2 : ℤ) ^ santicolaShift S)) * santicolaFactor S + C ((2 : ℤ) ^ santicolaShift S)

theorem santicolaAux_def (S : Finset ℚ) :
    santicolaAux S =
      (X - C ((2 : ℤ) ^ santicolaShift S)) * santicolaFactor S +
        C ((2 : ℤ) ^ santicolaShift S) := by rfl

/-- Santicola's integer polynomial $f_S(X) \in \mathbb{Z}[X]$ satisfying
$f_S(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$ whenever $S \subseteq \mathcal{P}_{\mathbb{Q}}$,
defined as $g_S(X) h_S(X)$ when $S \neq \emptyset$ and the constant polynomial
$2 \notin \mathcal{P}_{\mathbb{Q}}$ when $S = \emptyset$. -/
noncomputable def santicolaPoly (S : Finset ℚ) : Polynomial ℤ :=
  if S.Nonempty then santicolaFactor S * santicolaAux S else C 2

theorem santicolaPoly_def (S : Finset ℚ) :
    santicolaPoly S = if S.Nonempty then santicolaFactor S * santicolaAux S else C 2 := by rfl

@[simp]
theorem aeval_santicolaFactor (S : Finset ℚ) (x : ℚ) :
    aeval x (santicolaFactor S) =
      (∏ β ∈ S, ((β.den : ℚ) * x - β.num) ^ santicolaExp S) + 1 := by
  rw [santicolaFactor_def, map_add, map_one, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [map_pow, map_sub, map_mul, aeval_C, aeval_X, aeval_C]
  simp [eq_intCast]

@[simp]
theorem aeval_santicolaAux (S : Finset ℚ) (x : ℚ) :
    aeval x (santicolaAux S) =
      (x - (2 : ℚ) ^ santicolaShift S) * aeval x (santicolaFactor S) +
        (2 : ℚ) ^ santicolaShift S := by
  rw [santicolaAux_def, map_add, map_mul, map_sub, aeval_X, aeval_C]
  simp [eq_intCast]

/-- For nonempty $S \subseteq \mathbb{Q}$, $f_S(x) = g_S(x) h_S(x)$ at every $x \in \mathbb{Q}$. -/
theorem aeval_santicolaPoly_of_nonempty {S : Finset ℚ} (hS : S.Nonempty) (x : ℚ) :
    aeval x (santicolaPoly S) = aeval x (santicolaFactor S) * aeval x (santicolaAux S) := by
  rw [santicolaPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hS h, map_mul]

@[simp]
theorem aeval_santicolaPoly_empty (x : ℚ) : aeval x (santicolaPoly ∅) = 2 := by
  rw [santicolaPoly_def, ite_eq_right_iff.mpr fun h ↦ absurd h Finset.not_nonempty_empty, aeval_C]
  norm_num

/-- Evaluating $g_S$ at any member $\beta \in S$ yields $1$. -/
theorem aeval_santicolaFactor_of_mem {S : Finset ℚ} {β : ℚ} (hβ : β ∈ S) :
    aeval β (santicolaFactor S) = 1 := by
  have hk_ne : santicolaExp S ≠ 0 := by have h4 := four_le_santicolaExp S; omega
  rw [aeval_santicolaFactor, Finset.prod_eq_zero hβ, zero_add]
  rw [den_mul_sub_num_self, zero_pow hk_ne]

/-- Evaluating $h_S$ at any member $\beta \in S$ yields $\beta$. -/
theorem aeval_santicolaAux_of_mem {S : Finset ℚ} {β : ℚ} (hβ : β ∈ S) :
    aeval β (santicolaAux S) = β := by
  rw [aeval_santicolaAux, aeval_santicolaFactor_of_mem hβ]; ring

/-- Evaluating $f_S$ at any member $\beta \in S$ yields $f_S(\beta) = \beta$. -/
theorem aeval_santicolaPoly_of_mem {S : Finset ℚ} {β : ℚ} (hβ : β ∈ S) :
    aeval β (santicolaPoly S) = β := by
  rw [aeval_santicolaPoly_of_nonempty ⟨β, hβ⟩, aeval_santicolaFactor_of_mem hβ,
    aeval_santicolaAux_of_mem hβ, one_mul]

/-! ### 2. Reduced-Fraction Quantities $A, B, w$ and Lemma 9 -/

/-- The unreduced integer product $A_S(x) := \prod_{\beta \in S} (c_\beta u - a_\beta v)$, where
$x = u / v$ in lowest terms ($u = x.\mathrm{num}$, $v = x.\mathrm{den}$). -/
def santicolaProdA (S : Finset ℚ) (x : ℚ) : ℤ :=
  ∏ β ∈ S, ((β.den : ℤ) * x.num - β.num * (x.den : ℤ))

theorem santicolaProdA_def (S : Finset ℚ) (x : ℚ) :
    santicolaProdA S x = ∏ β ∈ S, ((β.den : ℤ) * x.num - β.num * (x.den : ℤ)) := by rfl

/-- The reduced numerator $B_S(x) := A / \gcd(A, v^{\# S}) \in \mathbb{Z}$. -/
def santicolaRedB (S : Finset ℚ) (x : ℚ) : ℤ :=
  santicolaProdA S x / (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ)

theorem santicolaRedB_def (S : Finset ℚ) (x : ℚ) :
    santicolaRedB S x =
      santicolaProdA S x / (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) := by rfl

/-- The reduced denominator $w_S(x) := v^{\# S} / \gcd(A, v^{\# S}) \in \mathbb{Z}$. -/
def santicolaRedW (S : Finset ℚ) (x : ℚ) : ℤ :=
  (x.den : ℤ) ^ S.card / (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ)

theorem santicolaRedW_def (S : Finset ℚ) (x : ℚ) :
    santicolaRedW S x =
      (x.den : ℤ) ^ S.card / (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) := by rfl

private lemma gcd_santicolaProdA_pos (S : Finset ℚ) (x : ℚ) :
    0 < Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) :=
  Int.gcd_pos_of_ne_zero_right _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr x.den_nz))

/-- Cancelling $\gcd(A_S(x), x.\mathrm{den}^{\# S})$ from the reduced numerator $B_S(x)$ recovers
$A_S(x)$. -/
theorem santicolaRedB_mul_gcd (S : Finset ℚ) (x : ℚ) :
    santicolaRedB S x * (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) =
      santicolaProdA S x := by
  rw [santicolaRedB_def]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

/-- Cancelling $\gcd(A_S(x), x.\mathrm{den}^{\# S})$ from the reduced denominator $w_S(x)$ recovers
$x.\mathrm{den}^{\# S}$. -/
theorem santicolaRedW_mul_gcd (S : Finset ℚ) (x : ℚ) :
    santicolaRedW S x * (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) =
      (x.den : ℤ) ^ S.card := by
  rw [santicolaRedW_def]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

/-- The reduced denominator $w_S(x)$ satisfies $w_S(x) \ge 1$. -/
theorem one_le_santicolaRedW (S : Finset ℚ) (x : ℚ) : 1 ≤ santicolaRedW S x := by
  have hg_pos : (0 : ℤ) < (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) :=
    Nat.cast_pos.mpr (gcd_santicolaProdA_pos S x)
  have hv_pos : (0 : ℤ) < (x.den : ℤ) ^ S.card := pow_pos (Nat.cast_pos.mpr x.den_pos) _
  have hmul := santicolaRedW_mul_gcd S x
  have hw_pos : 0 < santicolaRedW S x := by
    by_contra hle
    have hnonpos : santicolaRedW S x *
        (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hg_pos.le
    omega
  omega

/-- The reduced quantities $B_S(x)$ and $w_S(x)$ are coprime. -/
theorem isCoprime_santicolaRedB_santicolaRedW (S : Finset ℚ) (x : ℚ) :
    IsCoprime (santicolaRedB S x) (santicolaRedW S x) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g : ℕ := Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card)
  set d : ℕ := Int.gcd (santicolaRedB S x) (santicolaRedW S x)
  have hg_pos : 0 < g := gcd_santicolaProdA_pos S x
  have hd_pos : 0 < d := by
    have hw_ne : santicolaRedW S x ≠ 0 := by have hw1 := one_le_santicolaRedW S x; omega
    exact Int.gcd_pos_of_ne_zero_right _ hw_ne
  have hdg_A : ((d * g : ℕ) : ℤ) ∣ santicolaProdA S x := by
    rw [Nat.cast_mul, ← santicolaRedB_mul_gcd S x]
    exact mul_dvd_mul_right (Int.gcd_dvd_left _ _) (g : ℤ)
  have hdg_V : ((d * g : ℕ) : ℤ) ∣ (x.den : ℤ) ^ S.card := by
    rw [Nat.cast_mul, ← santicolaRedW_mul_gcd S x]
    exact mul_dvd_mul_right (Int.gcd_dvd_right _ _) (g : ℤ)
  have hdg_le : d * g ≤ 1 * g := by
    simpa only [one_mul] using
      Nat.le_of_dvd hg_pos (Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hdg_A hdg_V))
  have hd_le : d ≤ 1 := Nat.le_of_mul_le_mul_right hdg_le hg_pos
  omega

/-- The reduced numerator $B_S(x)$ vanishes if and only if $x \in S$. -/
theorem santicolaRedB_eq_zero_iff_mem {S : Finset ℚ} {x : ℚ} :
    santicolaRedB S x = 0 ↔ x ∈ S := by
  have hg_ne : (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (gcd_santicolaProdA_pos S x).ne'
  have hBA : santicolaRedB S x = 0 ↔ santicolaProdA S x = 0 := by
    rw [← santicolaRedB_mul_gcd S x, mul_eq_zero, or_iff_left hg_ne]
  rw [hBA, santicolaProdA_def, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨β, hβ, hzero⟩
    have hq : ((β.den : ℚ) * x.num - β.num * (x.den : ℚ)) = 0 := by exact_mod_cast hzero
    have hdiv : (x.num : ℚ) / (x.den : ℚ) = (β.num : ℚ) / (β.den : ℚ) := by
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr x.den_nz) (Nat.cast_ne_zero.mpr β.den_nz)]
      linarith
    rw [Rat.num_div_den, Rat.num_div_den] at hdiv
    rwa [hdiv]
  · intro hx
    exact ⟨x, hx, by ring⟩

/-- Rational product identity relating $\prod_{\beta \in S} (c_\beta x - a_\beta)$ to the reduced
quantities $B_S(x)$ and $w_S(x)$: $(\prod_{\beta \in S} (c_\beta x - a_\beta)) \cdot w_S(x) =
B_S(x)$. -/
theorem prod_den_mul_sub_num_mul_santicolaRedW (S : Finset ℚ) (x : ℚ) :
    (∏ β ∈ S, ((β.den : ℚ) * x - β.num)) * (santicolaRedW S x : ℚ) =
      (santicolaRedB S x : ℚ) := by
  set g : ℕ := Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card)
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_santicolaProdA_pos S x).ne'
  have hprod_den : (∏ β ∈ S, ((β.den : ℚ) * x - β.num)) * (x.den : ℚ) ^ S.card =
      (santicolaProdA S x : ℚ) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, santicolaProdA_def, Int.cast_prod]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    calc ((β.den : ℚ) * x - β.num) * (x.den : ℚ)
        = (β.den : ℚ) * (x * (x.den : ℚ)) - β.num * (x.den : ℚ) := by ring
      _ = (β.den : ℚ) * x.num - β.num * (x.den : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (((β.den : ℤ) * x.num - β.num * (x.den : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hB : (santicolaProdA S x : ℚ) = (santicolaRedB S x : ℚ) * (g : ℚ) := by
    exact_mod_cast (santicolaRedB_mul_gcd S x).symm
  have hW : ((x.den : ℚ) ^ S.card) = (santicolaRedW S x : ℚ) * (g : ℚ) := by
    exact_mod_cast (santicolaRedW_mul_gcd S x).symm
  apply mul_right_cancel₀ hg_ne
  calc (∏ β ∈ S, ((β.den : ℚ) * x - β.num)) * (santicolaRedW S x : ℚ) * (g : ℚ)
      = (∏ β ∈ S, ((β.den : ℚ) * x - β.num)) * ((santicolaRedW S x : ℚ) * (g : ℚ)) := by ring
    _ = (santicolaRedB S x : ℚ) * (g : ℚ) := by rw [← hW, hprod_den, hB]

/-- Cleared-denominator evaluation of $g_S(x)$: $g_S(x) \cdot w^k = B^k + w^k$. -/
theorem aeval_santicolaFactor_mul_pow_santicolaRedW (S : Finset ℚ) (x : ℚ) :
    aeval x (santicolaFactor S) * (santicolaRedW S x : ℚ) ^ santicolaExp S =
      ((santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S : ℤ) : ℚ) := by
  have hpow := congrArg (fun z : ℚ ↦ z ^ santicolaExp S)
    (prod_den_mul_sub_num_mul_santicolaRedW S x)
  simp only [mul_pow, ← Finset.prod_pow] at hpow
  rw [aeval_santicolaFactor, add_mul, one_mul, hpow]
  push_cast; rfl

/-- Cleared-denominator evaluation of $h_S(x)$:
$h_S(x) \cdot v \cdot w^k = (u - 2^s v)(B^k + w^k) + 2^s v w^k$. -/
theorem aeval_santicolaAux_mul_den_mul_pow_santicolaRedW (S : Finset ℚ) (x : ℚ) :
    aeval x (santicolaAux S) * (x.den : ℚ) *
        (santicolaRedW S x : ℚ) ^ santicolaExp S =
      (((x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)) *
          (santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) +
        (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) *
          santicolaRedW S x ^ santicolaExp S : ℤ) : ℚ) := by
  have hx_den : (x - (2 : ℚ) ^ santicolaShift S) * (x.den : ℚ) =
      (x.num : ℚ) - (2 : ℚ) ^ santicolaShift S * (x.den : ℚ) := by
    rw [sub_mul, Rat.mul_den_eq_num]
  calc aeval x (santicolaAux S) * (x.den : ℚ) * (santicolaRedW S x : ℚ) ^ santicolaExp S
      = ((x - (2 : ℚ) ^ santicolaShift S) * (x.den : ℚ)) *
          (aeval x (santicolaFactor S) * (santicolaRedW S x : ℚ) ^ santicolaExp S) +
        (2 : ℚ) ^ santicolaShift S * (x.den : ℚ) *
          (santicolaRedW S x : ℚ) ^ santicolaExp S := by rw [aeval_santicolaAux]; ring
    _ = (((x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)) *
          (santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) +
        (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) *
          santicolaRedW S x ^ santicolaExp S : ℤ) : ℚ) := by
          rw [hx_den, aeval_santicolaFactor_mul_pow_santicolaRedW]; push_cast; ring

/-- Positivity bound $B_S(x)^k + w_S(x)^k \ge 1$. -/
theorem one_le_santicolaRedB_pow_add (S : Finset ℚ) (x : ℚ) :
    1 ≤ santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S := by
  have hB : 0 ≤ santicolaRedB S x ^ santicolaExp S :=
    (even_santicolaExp S).pow_nonneg (santicolaRedB S x)
  have hW : 1 ≤ santicolaRedW S x ^ santicolaExp S := one_le_pow₀ (one_le_santicolaRedW S x)
  omega

/-- Since $k$ is even and $\gcd(B_S(x), w_S(x)) = 1$, $4 \nmid B_S(x)^k + w_S(x)^k$. -/
theorem not_four_dvd_santicolaRedB_pow_add (S : Finset ℚ) (x : ℚ) :
    ¬ ((4 : ℤ) ∣ santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) := by
  obtain ⟨m, hm⟩ := even_santicolaExp S
  set B' : ℤ := santicolaRedB S x ^ m
  set w' : ℤ := santicolaRedW S x ^ m
  have hsum : santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S =
      B' ^ 2 + w' ^ 2 := by
    dsimp only [B', w']; rw [hm, ← two_mul, mul_comm 2 m, pow_mul, pow_mul]
  rw [hsum]
  rintro ⟨q, hq⟩
  rcases Int.even_or_odd B' with ⟨q₁, hB'⟩ | ⟨q₁, hB'⟩ <;>
    rcases Int.even_or_odd w' with ⟨q₂, hw'⟩ | ⟨q₂, hw'⟩
  · have h2B' : (2 : ℤ) ∣ B' := ⟨q₁, by omega⟩
    have h2w' : (2 : ℤ) ∣ w' := ⟨q₂, by omega⟩
    have h2B : (2 : ℤ) ∣ santicolaRedB S x := Int.Prime.dvd_pow' Nat.prime_two h2B'
    have h2w : (2 : ℤ) ∣ santicolaRedW S x := Int.Prime.dvd_pow' Nat.prime_two h2w'
    rcases Int.isUnit_iff.mp
        ((isCoprime_santicolaRedB_santicolaRedW S x).isUnit_of_dvd' h2B h2w) with
      h1 | hneg1 <;> omega
  · have hmod : B' ^ 2 + w' ^ 2 = 4 * (q₁ ^ 2 + q₂ ^ 2 + q₂) + 1 := by rw [hB', hw']; ring
    omega
  · have hmod : B' ^ 2 + w' ^ 2 = 4 * (q₁ ^ 2 + q₁ + q₂ ^ 2) + 1 := by rw [hB', hw']; ring
    omega
  · have hmod : B' ^ 2 + w' ^ 2 = 4 * (q₁ ^ 2 + q₁ + q₂ ^ 2 + q₂) + 2 := by rw [hB', hw']; ring
    omega

/-- Any prime dividing $B_S(x)^k + w_S(x)^k$ cannot divide $w_S(x)$. -/
theorem not_dvd_santicolaRedW_of_prime_dvd_pow_add {S : Finset ℚ} {x : ℚ} {p : ℕ}
    (hp : p.Prime)
    (hp_dvd : (p : ℤ) ∣ santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) :
    ¬ ((p : ℤ) ∣ santicolaRedW S x) := by
  intro hpw
  have hk_ne : santicolaExp S ≠ 0 := by have h4 := four_le_santicolaExp S; omega
  have hpB : (p : ℤ) ∣ santicolaRedB S x :=
    Int.Prime.dvd_pow' hp ((dvd_add_left (dvd_pow hpw hk_ne)).mp hp_dvd)
  rcases Int.isUnit_iff.mp
      ((isCoprime_santicolaRedB_santicolaRedW S x).isUnit_of_dvd' hpB hpw) with
    h1 | hneg1
  · exact hp.ne_one (by omega)
  · omega

/-- No odd prime $p$ can divide both $B_S(x)^k + w_S(x)^k$ and the reduced denominator
$v = x.\mathrm{den}$. -/
theorem not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add {S : Finset ℚ} {x : ℚ} {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hp_dvd : (p : ℤ) ∣ santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) :
    ¬ ((p : ℤ) ∣ (x.den : ℤ)) := by
  intro hp_v
  set k : ℕ := santicolaExp S
  have hk_ne : k ≠ 0 := by have h4 := four_le_santicolaExp S; omega
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have hA1 : santicolaProdA ∅ x = 1 := by simp [santicolaProdA_def]
    have hB1 : santicolaRedB ∅ x = 1 := by simp [santicolaRedB_def, hA1]
    have hW1 : santicolaRedW ∅ x = 1 := by simp [santicolaRedW_def, hA1]
    rw [hB1, hW1, one_pow, show (1 + 1 : ℤ) = ((2 : ℕ) : ℤ) by norm_num] at hp_dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hp_dvd) with rfl | rfl
    · exact hp.ne_one rfl
    · exact hp2 rfl
  · set g : ℤ := (Int.gcd (santicolaProdA S x) ((x.den : ℤ) ^ S.card) : ℤ)
    have hsum_unred : santicolaProdA S x ^ k + ((x.den : ℤ) ^ S.card) ^ k =
        (santicolaRedB S x ^ k + santicolaRedW S x ^ k) * g ^ k := by
      rw [add_mul, ← mul_pow, ← mul_pow, santicolaRedB_mul_gcd, santicolaRedW_mul_gcd]
    have hp_unred : (p : ℤ) ∣ santicolaProdA S x ^ k + ((x.den : ℤ) ^ S.card) ^ k :=
      hsum_unred ▸ dvd_mul_of_dvd_left hp_dvd _
    have hp_vcard : (p : ℤ) ∣ ((x.den : ℤ) ^ S.card) ^ k :=
      dvd_pow (dvd_pow hp_v (Finset.card_ne_zero.mpr hS_ne)) hk_ne
    have hp_A : (p : ℤ) ∣ santicolaProdA S x :=
      Int.Prime.dvd_pow' hp ((dvd_add_left hp_vcard).mp hp_unred)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [santicolaProdA_def] at hp_A
    obtain ⟨β, hβ, hp_fac⟩ := hp_int.exists_mem_finset_dvd hp_A
    have hp_den_u : (p : ℤ) ∣ (β.den : ℤ) * x.num := by
      have hadd := dvd_add hp_fac (dvd_mul_of_dvd_right hp_v β.num)
      rwa [sub_add_cancel] at hadd
    have hp_βden : p ∣ β.den := by
      rcases hp_int.dvd_or_dvd hp_den_u with hp_c | hp_u
      · exact Int.natCast_dvd_natCast.mp hp_c
      · have hcop_uv : IsCoprime x.num (x.den : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
        rcases Int.isUnit_iff.mp (hcop_uv.isUnit_of_dvd' hp_u hp_v) with h1 | hneg1
        · exact absurd (by omega : p = 1) hp.ne_one
        · omega
    obtain ⟨q, hkq⟩ := dvd_santicolaExp_of_prime_dvd_den hβ hp hp_βden
    have hFact : Fact p.Prime := ⟨hp⟩
    have hpw_ndvd : ¬ ((p : ℤ) ∣ santicolaRedW S x) :=
      not_dvd_santicolaRedW_of_prime_dvd_pow_add hp hp_dvd
    have hpB_ndvd : ¬ ((p : ℤ) ∣ santicolaRedB S x) := fun hpB ↦
      hpw_ndvd (Int.Prime.dvd_pow' hp ((dvd_add_right (dvd_pow hpB hk_ne)).mp hp_dvd))
    set bBar : ZMod p := (santicolaRedB S x : ZMod p)
    set wBar : ZMod p := (santicolaRedW S x : ZMod p)
    have hb_ne : bBar ≠ 0 := by dsimp only [bBar]; rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hw_ne : wBar ≠ 0 := by dsimp only [wBar]; rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hflt : (bBar * wBar⁻¹) ^ k = 1 := by
      change (bBar * wBar⁻¹) ^ santicolaExp S = 1
      rw [hkq, pow_mul, ZMod.pow_card_sub_one_eq_one (mul_ne_zero hb_ne (inv_ne_zero hw_ne)),
        one_pow]
    have hbw_eq : bBar ^ k = wBar ^ k := by
      calc bBar ^ k
          = (bBar * wBar⁻¹ * wBar) ^ k := by rw [inv_mul_cancel_right₀ hw_ne]
        _ = (bBar * wBar⁻¹) ^ k * wBar ^ k := by rw [mul_pow]
        _ = wBar ^ k := by rw [hflt, one_mul]
    have hsum_zero : bBar ^ k + wBar ^ k = 0 := by
      have hz : ((santicolaRedB S x ^ k + santicolaRedW S x ^ k : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      simpa [bBar, wBar] using hz
    rw [hbw_eq, ← two_mul] at hsum_zero
    have h2_zero : (2 : ZMod p) = 0 :=
      (mul_eq_zero.mp hsum_zero).resolve_right (pow_ne_zero k hw_ne)
    have hp_two : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h2_zero)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp_two with rfl | rfl
    · exact hp.ne_one rfl
    · exact hp2 rfl

/-- **Lemma 9**: the greatest common divisor
$\gcd(B_S(x)^k + w_S(x)^k, x.\mathrm{den})$ is a power of $2$. -/
theorem exists_pow_two_eq_gcd_santicolaRedB_pow_add (S : Finset ℚ) (x : ℚ) :
    ∃ e : ℕ,
      Int.gcd
        (santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S)
        (x.den : ℤ) = 2 ^ e := by
  set d : ℕ := Int.gcd
    (santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S) (x.den : ℤ)
  have hd_pos : 0 < d := Int.gcd_pos_of_ne_zero_right _ (Nat.cast_ne_zero.mpr x.den_nz)
  obtain ⟨e, m, hm_odd, hd_eq⟩ := Nat.exists_eq_two_pow_mul_odd hd_pos.ne'
  refine ⟨e, ?_⟩
  have hm1 : m = 1 := by
    by_contra hm_ne1
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hp_m : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := by
      intro hp_eq; rw [hp_eq] at hp_m
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hp_m)
    have hp_d : (p : ℤ) ∣ (d : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hp_m ⟨2 ^ e, by rw [hd_eq, mul_comm]⟩)
    exact not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add hp hp2
      (dvd_trans hp_d (Int.gcd_dvd_left _ _)) (dvd_trans hp_d (Int.gcd_dvd_right _ _))
  rw [hd_eq, hm1, mul_one]

end Papers.arxiv_2208_05145
