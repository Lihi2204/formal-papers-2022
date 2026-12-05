module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.Defs
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Topology

import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.Padics.Basic

/-!
# Hecke Root Norms and Gauss-Norm Bounds on Amice Discs

This module establishes the ultrametric root norm dichotomy for Hecke root pairs and the closed-disc
Gauss-norm estimates at the Amice radii $r_h = p^{-1 / ((p - 1) p^h)}$ over a normed field $K$
extending $\mathbb{Q}_p$:
- the supersingular ($p^{-1} < \|\alpha\|, \|\beta\| < 1$) and ordinary ($\|\alpha\| = 1$,
  $\|\beta\| = p^{-1}$) norm bounds for roots of $X^2 - a_p X + \varepsilon p$, together with
  entry formulas for the root normalization matrix $R_n$;
- Amice radius identities including $r_h^{p^h} = r_0$ and ultrametric binomial estimates showing
  $\|\zeta - 1\| < 1$ for $p^k$-th roots of unity;
- Gauss-norm bounds for $(1 + T)^{p^k} - 1$, $\Phi_{p^k}(1 + T)$, $\Phi_{p^{h+m+1}}(1 + T) - p$,
  and shifted cyclotomic prefix matrix products on closed subdiscs of the open unit disc.

## Main declarations

- `Papers.«arxiv-2211.08334».norm_roots_of_supersingular` and
  `Papers.«arxiv-2211.08334».norm_roots_of_ordinary`: norm dichotomy for Hecke root pairs.
- `Papers.«arxiv-2211.08334».amiceRadiusIoo` and
  `Papers.«arxiv-2211.08334».amiceRadius_pow_prime_pow`: Amice radii in $(0, 1)$ and $r_h^{p^h} =
  r_0$.
- `Papers.«arxiv-2211.08334».norm_sub_one_lt_one_of_pow_prime_pow_eq_one`: every $p^k$-th root of
  unity $\zeta$ satisfies $\|\zeta - 1\| < 1$.
- `Papers.«arxiv-2211.08334».norm_restrict_one_add_X_pow_prime_pow_add_sub_one_le` and
  `Papers.«arxiv-2211.08334».norm_restrict_cyclotomic_comp_one_add_sub_p_le`: geometric Gauss-norm
  decay at the Amice radius $r_h$.
- `Papers.«arxiv-2211.08334».norm_restrict_prefixProd_le_one`: unit Gauss-norm bound for the
  shifted cyclotomic step-matrix prefix product.

## Source correspondence

- Section 2 (`arXiv:2211.08334`, p. 2, `\label{logarithmmatrix}` and `\label{evaluation}`):
  $p$-adic root norms for $X^2 - a_p X + \varepsilon p$ and cyclotomic factor bounds underlying
  convergence of $\mathcal{Log}_{a_p}^{(n)}(1 + T)$.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_2211_08334

attribute [local instance] TauCeti.PowerSeries.OnOpenDisc.radius_pos

private local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Ultrametric norm helpers -/

/-- Ultrametric triangle inequality for differences: $\|x - y\| \le \max(\|x\|, \|y\|)$. -/
theorem norm_sub_le_max {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max x (-y)

/-- Telescoping ultrametric bound: if every consecutive step satisfies $\|f(k+1) - f(k)\| \le B$
with $B \ge 0$, then $\|f(m) - f(0)\| \le B$ for all $m$. -/
theorem norm_sub_le_of_ultrametric_steps {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {f : ℕ → E} {B : ℝ} (hB : 0 ≤ B)
    (hstep : ∀ k, ‖f (k + 1) - f k‖ ≤ B) (m : ℕ) :
    ‖f m - f 0‖ ≤ B := by
  induction m with
  | zero => simpa using hB
  | succ m ih =>
    have heq : f (m + 1) - f 0 = (f (m + 1) - f m) + (f m - f 0) := by abel
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hstep m) ih)

/-! ### Root norm dichotomy for Hecke root pairs -/

section RootNorms

variable {p : ℕ} [hp : Fact p.Prime]

private theorem norm_p_eq_inv {K : Type*} [SeminormedRing K] [NormOneClass K]
    [NormedAlgebra ℚ_[p] K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_p]

/-- Every natural number cast into a normed $\mathbb{Q}_p$-algebra has norm at most $1$. -/
theorem norm_natCast_le_one_of_padic {K : Type*} [SeminormedRing K] [NormOneClass K]
    [NormedAlgebra ℚ_[p] K] (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  rw [TauCeti.norm_natCast_eq_norm_padic (p := p)]
  simpa using Padic.norm_int_le_one (p := p) (m : ℤ)

private theorem natCast_prime_ne_zero {K : Type*} [NormedRing K] [NormOneClass K]
    [NormedAlgebra ℚ_[p] K] : (p : K) ≠ 0 := by
  intro h0
  have hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹ := norm_p_eq_inv
  rw [h0, norm_zero] at hnorm
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  linarith

/-- If $\|\varepsilon\| = 1$ in a normed field over $\mathbb{Q}_p$, then $\varepsilon p \neq 0$. -/
theorem mul_prime_ne_zero {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    {ε : K} (hε : ‖ε‖ = 1) : ε * (p : K) ≠ 0 := by
  refine mul_ne_zero ?_ (natCast_prime_ne_zero (p := p))
  intro h0
  rw [h0, norm_zero] at hε
  norm_num at hε

/-- Top-row entries of `rootMatrix`: $R_n(0, j) = -\lambda_j^{-(c(p)+n)}$. -/
theorem rootMatrix_entry_zero {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (n : ℕ) (j : Fin 2) :
    rootMatrix a_p ε α β p n 0 j = -((![α, β] j)⁻¹ ^ (rootMatrixShift p + n)) := by
  have hεp : ε * (p : K) ≠ 0 := mul_prime_ne_zero (p := p) hε
  rw [rootMatrix_def, inv_frobeniusStepMatrix_pow_mul_eigMatrix h hεp]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Bottom-row entries of `rootMatrix`: $R_n(1, 0) = \beta \alpha^{-(c(p)+n)}$ and
$R_n(1, 1) = \alpha \beta^{-(c(p)+n)}$. -/
theorem rootMatrix_entry_one {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (n : ℕ) (j : Fin 2) :
    rootMatrix a_p ε α β p n 1 j = ![β, α] j * (![α, β] j)⁻¹ ^ (rootMatrixShift p + n) := by
  have hεp : ε * (p : K) ≠ 0 := mul_prime_ne_zero (p := p) hε
  rw [rootMatrix_def, inv_frobeniusStepMatrix_pow_mul_eigMatrix h hεp]
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

private theorem norm_fst_lt_one_of_supersingular {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) : ‖α‖ < 1 := by
  obtain ⟨hsum_eq, hprod_eq⟩ := isHeckeRootPair_iff.mp h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hprod : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by
    rw [← norm_mul, hprod_eq, norm_mul, hε, one_mul, norm_p_eq_inv]
  by_contra hge
  push Not at hge
  have hα_pos : 0 < ‖α‖ := zero_lt_one.trans_le hge
  have hβ_le : ‖β‖ ≤ (p : ℝ)⁻¹ := by
    have h1 : ‖α‖ * ‖β‖ ≤ ‖α‖ * (p : ℝ)⁻¹ := by
      rw [hprod]
      exact le_mul_of_one_le_left (inv_nonneg.mpr (zero_lt_one.trans hp1).le) hge
    exact le_of_mul_le_mul_left h1 hα_pos
  have hlt : ‖β‖ < ‖α‖ := hβ_le.trans_lt (hpinv_lt.trans_le hge)
  have hsum : ‖a_p‖ = ‖α‖ := by
    rw [← hsum_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  linarith

/-- **Supersingular root norm bounds.** If $(\alpha, \beta)$ is a root pair of
$X^2 - a_p X + \varepsilon p$ with $\|\varepsilon\| = 1$ and $\|a_p\| < 1$, then both roots lie
strictly in the annulus $p^{-1} < \|\lambda\| < 1$. -/
theorem norm_roots_of_supersingular {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ < 1) :
    ‖α‖ < 1 ∧ ‖β‖ < 1 ∧ (p : ℝ)⁻¹ < ‖α‖ ∧ (p : ℝ)⁻¹ < ‖β‖ := by
  have hα : ‖α‖ < 1 := norm_fst_lt_one_of_supersingular h hε ha
  have hβ : ‖β‖ < 1 := norm_fst_lt_one_of_supersingular h.symm hε ha
  have hprod : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by
    rw [← norm_mul, (isHeckeRootPair_iff.mp h).2, norm_mul, hε, one_mul, norm_p_eq_inv]
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hp.out.pos)
  have hα_pos : 0 < ‖α‖ := by
    by_contra hle
    have h0 : ‖α‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg α)
    rw [h0, zero_mul] at hprod
    linarith
  have hβ_pos : 0 < ‖β‖ := by
    by_contra hle
    have h0 : ‖β‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg β)
    rw [h0, mul_zero] at hprod
    linarith
  refine ⟨hα, hβ, ?_, ?_⟩
  · calc (p : ℝ)⁻¹ = ‖α‖ * ‖β‖ := hprod.symm
      _ < ‖α‖ * 1 := mul_lt_mul_of_pos_left hβ hα_pos
      _ = ‖α‖ := mul_one _
  · calc (p : ℝ)⁻¹ = ‖α‖ * ‖β‖ := hprod.symm
      _ < 1 * ‖β‖ := mul_lt_mul_of_pos_right hα hβ_pos
      _ = ‖β‖ := one_mul _

/-- **Ordinary root norm dichotomy.** If $(\alpha, \beta)$ is a root pair of
$X^2 - a_p X + \varepsilon p$ with $\|\varepsilon\| = 1$, $\|a_p\| = 1$, and
$\|\beta\| \le \|\alpha\|$, then $\alpha$ is a $p$-adic unit ($\|\alpha\| = 1$) and
$\|\beta\| = p^{-1}$. -/
theorem norm_roots_of_ordinary {a_p ε α β : K}
    (h : IsHeckeRootPair a_p ε p α β) (hε : ‖ε‖ = 1) (ha : ‖a_p‖ = 1) (hβα : ‖β‖ ≤ ‖α‖) :
    ‖α‖ = 1 ∧ ‖β‖ = (p : ℝ)⁻¹ := by
  obtain ⟨hsum_eq, hprod_eq⟩ := isHeckeRootPair_iff.mp h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hprod : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by
    rw [← norm_mul, hprod_eq, norm_mul, hε, one_mul, norm_p_eq_inv]
  have hα_ge : 1 ≤ ‖α‖ := by
    calc (1 : ℝ) = ‖a_p‖ := ha.symm
      _ = ‖α + β‖ := by rw [hsum_eq]
      _ ≤ max ‖α‖ ‖β‖ := IsUltrametricDist.norm_add_le_max α β
      _ = ‖α‖ := max_eq_left hβα
  have hα_le : ‖α‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hα_pos : 0 < ‖α‖ := zero_lt_one.trans hgt
    have hβ_le : ‖β‖ ≤ (p : ℝ)⁻¹ := by
      have h1 : ‖α‖ * ‖β‖ ≤ ‖α‖ * (p : ℝ)⁻¹ := by
        rw [hprod]
        exact le_mul_of_one_le_left (inv_nonneg.mpr (zero_lt_one.trans hp1).le) hα_ge
      exact le_of_mul_le_mul_left h1 hα_pos
    have hlt : ‖β‖ < ‖α‖ := hβ_le.trans_lt (hpinv_lt.trans hgt)
    have hsum : ‖a_p‖ = ‖α‖ := by
      rw [← hsum_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
    linarith
  have hα_eq : ‖α‖ = 1 := le_antisymm hα_le hα_ge
  refine ⟨hα_eq, ?_⟩
  simpa [hα_eq] using hprod

end RootNorms

/-! ### Amice radii, $p^k$-th roots of unity, and Gauss-norm bounds -/

section AmiceBounds

/-- The Amice radius $r_h = p^{-1 / ((p - 1) p^h)}$ packaged as an element of $(0, 1)$. -/
noncomputable def amiceRadiusIoo (p h : ℕ) [Fact p.Prime] : Set.Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.amiceRadius p h, TauCeti.amiceRadius_pos h, TauCeti.amiceRadius_lt_one h⟩

/-- Unfolding lemma for `amiceRadiusIoo`. -/
theorem amiceRadiusIoo_def (p h : ℕ) [Fact p.Prime] :
    amiceRadiusIoo p h =
      ⟨TauCeti.amiceRadius p h, TauCeti.amiceRadius_pos h, TauCeti.amiceRadius_lt_one h⟩ := by
  rfl

@[simp]
theorem coe_amiceRadiusIoo (p h : ℕ) [Fact p.Prime] :
    (amiceRadiusIoo p h : ℝ) = TauCeti.amiceRadius p h := by
  rfl

/-- Raising the $h$-th Amice radius $r_h = p^{-1 / ((p - 1) p^h)}$ to the $p^h$-th power recovers
$r_0 = p^{-1 / (p - 1)}$. -/
theorem amiceRadius_pow_prime_pow (p h : ℕ) [Fact p.Prime] :
    TauCeti.amiceRadius p h ^ (p ^ h) = TauCeti.amiceRadius p 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', pow_mul, TauCeti.amiceRadius_succ_pow, ih]

variable {p : ℕ} [hp : Fact p.Prime]

private theorem one_add_pow_sub_one_eq {A : Type*} [CommRing A] (u : A) (n : ℕ) (hn : 1 ≤ n) :
    (1 + u) ^ n - 1 = u ^ n + ∑ j ∈ Finset.Ico 1 n, (n.choose j : A) * u ^ j := by
  have hbin : (u + 1) ^ n = ∑ j ∈ Finset.range (n + 1), (n.choose j : A) * u ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [add_comm (1 : A) u, hbin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hrange : ∑ j ∈ Finset.range n, (n.choose j : A) * u ^ j =
      1 + ∑ j ∈ Finset.Ico 1 n, (n.choose j : A) * u ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp
  rw [hrange]
  ring

private theorem norm_choose_mul_pow_le {A : Type*} [NormedCommRing A]
    (hnat : ∀ m : ℕ, ‖(m : A)‖ ≤ 1) (hp_norm : ‖(p : A)‖ ≤ (p : ℝ)⁻¹)
    {u : A} (hu : ‖u‖ ≤ 1) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    ‖(p.choose j : A) * u ^ j‖ ≤ (p : ℝ)⁻¹ * ‖u‖ := by
  rw [Finset.mem_Ico] at hj
  obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (by omega) hj.2
  have hchoose : ‖(p.choose j : A)‖ ≤ (p : ℝ)⁻¹ := by
    rw [hq, Nat.cast_mul]
    calc ‖(p : A) * (q : A)‖ ≤ ‖(p : A)‖ * ‖(q : A)‖ := norm_mul_le _ _
      _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul hp_norm (hnat q) (norm_nonneg _) (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
  have hpow : ‖u ^ j‖ ≤ ‖u‖ := by
    calc ‖u ^ j‖ ≤ ‖u‖ ^ j := norm_pow_le' u (by omega)
      _ ≤ ‖u‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg u) hu hj.1
      _ = ‖u‖ := pow_one _
  exact (norm_mul_le _ _).trans <|
    mul_le_mul hchoose hpow (norm_nonneg _) (by positivity)

/-- General ultrametric bound showing $\|\zeta - 1\| < 1$ whenever $\zeta^{p^k} = 1$ in a
multiplicative ultrametric commutative ring with $\|m\| \le 1$ and $\|p\| \le p^{-1}$. -/
theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one_aux {A : Type*} [NormedCommRing A]
    [NormMulClass A] [NormOneClass A] [IsUltrametricDist A]
    (hnat : ∀ m : ℕ, ‖(m : A)‖ ≤ 1) (hp_norm : ‖(p : A)‖ ≤ (p : ℝ)⁻¹)
    {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) : ‖ζ - 1‖ < 1 := by
  induction k generalizing ζ with
  | zero =>
    simp only [pow_zero, pow_one] at hζ
    simp [hζ]
  | succ k ih =>
    have hpowp : (ζ ^ p) ^ (p ^ k) = 1 := by
      rw [← pow_mul, ← pow_succ', hζ]
    have hih : ‖ζ ^ p - 1‖ < 1 := ih hpowp
    have hnormζ : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ (p ^ (k + 1)) = 1 := by
        rw [← norm_pow, hζ, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (pow_ne_zero _ hp.out.ne_zero)).mp h1
    have hu1 : ‖ζ - 1‖ ≤ 1 := by
      refine (norm_sub_le_max ζ 1).trans ?_
      simp [hnormζ]
    have hbin : (ζ - 1) ^ p =
        (ζ ^ p - 1) - ∑ j ∈ Finset.Ico 1 p, (p.choose j : A) * (ζ - 1) ^ j := by
      have h1 := one_add_pow_sub_one_eq (ζ - 1) p hp.out.one_le
      rw [add_sub_cancel] at h1
      exact eq_sub_of_add_eq h1.symm
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hsum_le : ‖∑ j ∈ Finset.Ico 1 p, (p.choose j : A) * (ζ - 1) ^ j‖ ≤ (p : ℝ)⁻¹ := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ ?_
      calc ‖(p.choose j : A) * (ζ - 1) ^ j‖ ≤ (p : ℝ)⁻¹ * ‖ζ - 1‖ :=
            norm_choose_mul_pow_le hnat hp_norm hu1 hj
        _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
    have hpow_lt : ‖ζ - 1‖ ^ p < 1 := by
      rw [← norm_pow, hbin]
      exact (norm_sub_le_max _ _).trans_lt
        (max_lt hih (hsum_le.trans_lt hpinv_lt))
    by_contra hge
    push Not at hge
    have h1 : 1 ≤ ‖ζ - 1‖ ^ p := one_le_pow₀ hge
    linarith

/-- Every $p^k$-th root of unity $\zeta$ in a normed field extending $\mathbb{Q}_p$ lies in the
open unit disc around $1$, i.e., $\|\zeta - 1\| < 1$. -/
theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one {A : Type*} [NormedField A]
    [NormedAlgebra ℚ_[p] A] {k : ℕ} {ζ : A} (hζ : ζ ^ (p ^ k) = 1) : ‖ζ - 1‖ < 1 := by
  have : IsUltrametricDist A := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  exact norm_sub_one_lt_one_of_pow_prime_pow_eq_one_aux
    (norm_natCast_le_one_of_padic (p := p)) (norm_p_eq_inv (p := p)).le hζ

private theorem norm_one_add_pow_prime_sub_one_le_aux {A : Type*} [NormedCommRing A]
    [IsUltrametricDist A] (hnat : ∀ m : ℕ, ‖(m : A)‖ ≤ 1) (hp_norm : ‖(p : A)‖ ≤ (p : ℝ)⁻¹)
    {u : A} (hu : ‖u‖ ≤ TauCeti.amiceRadius p 0) :
    ‖(1 + u) ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖u‖ := by
  have hu1 : ‖u‖ ≤ 1 := hu.trans (TauCeti.amiceRadius_lt_one (p := p) 0).le
  rw [one_add_pow_sub_one_eq u p hp.out.one_le]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc ‖u ^ p‖ ≤ ‖u‖ ^ p := norm_pow_le' u hp.out.pos
      _ = ‖u‖ ^ (p - 1) * ‖u‖ := by
          conv_lhs => rw [← Nat.sub_add_cancel hp.out.one_le, pow_succ]
      _ ≤ TauCeti.amiceRadius p 0 ^ (p - 1) * ‖u‖ := by
        gcongr
      _ = (p : ℝ)⁻¹ * ‖u‖ := by rw [TauCeti.amiceRadius_zero_pow_sub_one]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ ?_
    exact norm_choose_mul_pow_le hnat hp_norm hu1 hj

private theorem norm_one_add_pow_prime_sub_one_le_amice_aux {A : Type*} [NormedCommRing A]
    [IsUltrametricDist A] (hnat : ∀ m : ℕ, ‖(m : A)‖ ≤ 1) (hp_norm : ‖(p : A)‖ ≤ (p : ℝ)⁻¹)
    {h : ℕ} {u : A} (hu : ‖u‖ ≤ TauCeti.amiceRadius p (h + 1)) :
    ‖(1 + u) ^ p - 1‖ ≤ TauCeti.amiceRadius p h := by
  have hu1 : ‖u‖ ≤ 1 := hu.trans (TauCeti.amiceRadius_lt_one (p := p) (h + 1)).le
  have hpinv_le : (p : ℝ)⁻¹ ≤ TauCeti.amiceRadius p h := by
    have h1 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.out.two_le
    calc (p : ℝ)⁻¹ = TauCeti.amiceRadius p 0 ^ (p - 1) :=
          (TauCeti.amiceRadius_zero_pow_sub_one (p := p)).symm
      _ ≤ TauCeti.amiceRadius p 0 ^ 1 :=
          pow_le_pow_of_le_one (TauCeti.amiceRadius_pos 0).le
            (TauCeti.amiceRadius_lt_one 0).le h1
      _ = TauCeti.amiceRadius p 0 := pow_one _
      _ ≤ TauCeti.amiceRadius p h :=
          TauCeti.strictMono_amiceRadius.monotone (Nat.zero_le h)
  rw [one_add_pow_sub_one_eq u p hp.out.one_le]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · calc ‖u ^ p‖ ≤ ‖u‖ ^ p := norm_pow_le' u hp.out.pos
      _ ≤ TauCeti.amiceRadius p (h + 1) ^ p := by gcongr
      _ = TauCeti.amiceRadius p h := TauCeti.amiceRadius_succ_pow h
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (TauCeti.amiceRadius_pos h).le fun j hj ↦ ?_
    calc ‖(p.choose j : A) * u ^ j‖ ≤ (p : ℝ)⁻¹ * ‖u‖ :=
          norm_choose_mul_pow_le hnat hp_norm hu1 hj
      _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
      _ ≤ TauCeti.amiceRadius p h := hpinv_le

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Isometric embedding of constants into the closed-disc Tate algebra `IsRestricted.subring r`. -/
theorem norm_algebraMap_isRestricted {r : ℝ} [Fact (0 < r)] (a : K) :
    ‖algebraMap K (PowerSeries.IsRestricted.subring (R := K) r) a‖ = ‖a‖ := by
  have h : algebraMap K (PowerSeries.IsRestricted.subring (R := K) r) a =
      ⟨PowerSeries.C a, PowerSeries.isRestricted_C r a⟩ :=
    Subtype.ext (MvPowerSeries.coe_algebraMap_isRestrictedSubring a)
  rw [h, TauCeti.PowerSeries.norm_C]

private theorem norm_natCast_isRestricted {r : ℝ} [Fact (0 < r)] (m : ℕ) :
    ‖(m : PowerSeries.IsRestricted.subring (R := K) r)‖ = ‖(m : K)‖ := by
  rw [← map_natCast (algebraMap K (PowerSeries.IsRestricted.subring (R := K) r)),
    norm_algebraMap_isRestricted]

private theorem restrict_one_add_X_pow_succ {q : ℕ} (r : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (q ^ (k + 1)) - 1)) =
      (1 + TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (q ^ k) - 1))) ^ q -
        1 := by
  have h1 : (1 : PowerSeries.IsRestricted.subring (R := K) (r : ℝ)) +
      TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (q ^ k) - 1)) =
      TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (q ^ k))) := by
    simp only [map_sub, map_one, add_sub_cancel]
  rw [h1, ← map_pow, ← map_pow, ← pow_mul, ← pow_succ, map_sub, map_sub, map_one, map_one]

/-- Monotonicity of the closed-subdisc Gauss norm `restrict r f` in the radius $r \in (0, 1)$. -/
theorem norm_restrict_le_of_le {r s : Set.Ioo (0 : ℝ) 1} (hrs : (r : ℝ) ≤ s)
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict r f‖ ≤
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict s f‖ := by
  rw [TauCeti.PowerSeries.norm_le_iff]
  intro n
  have h1 := TauCeti.PowerSeries.norm_coeff_mul_pow_le
    (TauCeti.PowerSeries.OnOpenDisc.restrict s f) n
  simp only [TauCeti.PowerSeries.OnOpenDisc.coe_restrict] at h1 ⊢
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.2.1.le hrs n) (norm_nonneg _)).trans h1

/-- The shifted cyclotomic polynomial $\Phi_{p^k}(1 + T)$ has Gauss norm at most $1$ on every
closed subdisc of radius $r \in (0, 1)$. -/
theorem norm_restrict_cyclotomic_comp_one_add_le_one (r : Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom
          ((Polynomial.cyclotomic (p ^ k) K).comp (Polynomial.X + 1)))‖ ≤ 1 := by
  have hx1 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
      (PowerSeries.OnOpenDisc.polynomialHom (Polynomial.X + 1 : K[X]))‖ ≤ 1 := by
    rw [map_add, map_add, map_one, map_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
    rw [TauCeti.PowerSeries.OnOpenDisc.norm_restrict_X]
    exact r.2.2.le
  cases k with
  | zero =>
    have hcomp : (Polynomial.cyclotomic (p ^ 0) K).comp (Polynomial.X + 1) = Polynomial.X := by
      simp [Polynomial.cyclotomic_one]
    rw [hcomp, TauCeti.PowerSeries.OnOpenDisc.norm_restrict_X]
    exact r.2.2.le
  | succ n =>
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, Polynomial.sum_comp, map_sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
    rw [Polynomial.pow_comp, Polynomial.X_pow_comp, map_pow, map_pow, map_pow, map_pow]
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _)
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hx1)))

variable [NormedAlgebra ℚ_[p] K]

private theorem norm_p_isRestricted_le {r : ℝ} [Fact (0 < r)] :
    ‖(p : PowerSeries.IsRestricted.subring (R := K) r)‖ ≤ (p : ℝ)⁻¹ := by
  rw [norm_natCast_isRestricted, norm_p_eq_inv]

/-- Contraction of $u \mapsto (1 + u)^p - 1$ by $p^{-1}$ inside the ball of radius $r_0$ in
the closed-disc Tate algebra `IsRestricted.subring r`. -/
theorem norm_restrict_one_add_X_pow_prime_sub_one_le {r : ℝ} [Fact (0 < r)]
    {u : PowerSeries.IsRestricted.subring (R := K) r} (hu : ‖u‖ ≤ TauCeti.amiceRadius p 0) :
    ‖(1 + u) ^ p - 1‖ ≤ (p : ℝ)⁻¹ * ‖u‖ :=
  norm_one_add_pow_prime_sub_one_le_aux
    (fun m ↦ by rw [norm_natCast_isRestricted]; exact norm_natCast_le_one_of_padic (p := p) m)
    (norm_p_isRestricted_le (p := p) (K := K)) hu

/-- Step bound for $u \mapsto (1 + u)^p - 1$ sending the ball of radius $r_{h+1}$ into the ball
of radius $r_h$ in `IsRestricted.subring r`. -/
theorem norm_restrict_one_add_pow_prime_sub_one_le_amiceRadius {r : ℝ} [Fact (0 < r)] {h : ℕ}
    {u : PowerSeries.IsRestricted.subring (R := K) r}
    (hu : ‖u‖ ≤ TauCeti.amiceRadius p (h + 1)) :
    ‖(1 + u) ^ p - 1‖ ≤ TauCeti.amiceRadius p h :=
  norm_one_add_pow_prime_sub_one_le_amice_aux
    (fun m ↦ by rw [norm_natCast_isRestricted]; exact norm_natCast_le_one_of_padic (p := p) m)
    (norm_p_isRestricted_le (p := p) (K := K)) hu

/-- Gauss-norm bound for $(1 + T)^{p^k} - 1$ at the Amice radius $r_h$ when $k \le h$. -/
theorem norm_restrict_one_add_X_pow_prime_pow_sub_one_le {h k : ℕ} (hkh : k ≤ h) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
        (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ k) - 1))‖ ≤
      TauCeti.amiceRadius p (h - k) := by
  induction k with
  | zero =>
    simp [TauCeti.PowerSeries.OnOpenDisc.norm_restrict_X]
  | succ k ih =>
    have hstep : h - k = (h - (k + 1)) + 1 := by omega
    rw [restrict_one_add_X_pow_succ]
    refine norm_restrict_one_add_pow_prime_sub_one_le_amiceRadius ?_
    rw [← hstep]
    exact ih (Nat.le_of_succ_le hkh)

/-- Geometric Gauss-norm decay for $(1 + T)^{p^{h+m}} - 1$ at the Amice radius $r_h$. -/
theorem norm_restrict_one_add_X_pow_prime_pow_add_sub_one_le (h m : ℕ) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
        (PowerSeries.OnOpenDisc.polynomialHom
          ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)) - 1))‖ ≤
      (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 := by
  induction m with
  | zero =>
    simpa using norm_restrict_one_add_X_pow_prime_pow_sub_one_le (p := p) (K := K) (le_refl h)
  | succ m ih =>
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpinv_le : (p : ℝ)⁻¹ ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le
    have hle0 : ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
        (PowerSeries.OnOpenDisc.polynomialHom
          ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)) - 1))‖ ≤ TauCeti.amiceRadius p 0 :=
      ih.trans <| by
        simpa using mul_le_mul_of_nonneg_right hpinv_le (TauCeti.amiceRadius_pos (p := p) 0).le
    rw [← Nat.add_assoc, restrict_one_add_X_pow_succ]
    calc ‖(1 + TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
            (PowerSeries.OnOpenDisc.polynomialHom
              ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)) - 1))) ^ p - 1‖
        ≤ (p : ℝ)⁻¹ * ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
            (PowerSeries.OnOpenDisc.polynomialHom
              ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)) - 1))‖ :=
          norm_restrict_one_add_X_pow_prime_sub_one_le hle0
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (p : ℝ)⁻¹ ^ (m + 1) * TauCeti.amiceRadius p 0 := by rw [pow_succ', mul_assoc]

/-- Gauss-norm bound for $\Phi_{p^{h+m+1}}(1 + T) - p$ at the Amice radius $r_h$. -/
theorem norm_restrict_cyclotomic_comp_one_add_sub_p_le (h m : ℕ) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict (amiceRadiusIoo p h)
        (PowerSeries.OnOpenDisc.polynomialHom
          ((Polynomial.cyclotomic (p ^ (h + m + 1)) K).comp (Polynomial.X + 1) -
            Polynomial.C (p : K)))‖ ≤
      (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 := by
  let r := amiceRadiusIoo p h
  let u : PowerSeries.IsRestricted.subring (R := K) (r : ℝ) :=
    TauCeti.PowerSeries.OnOpenDisc.restrict r
      (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)) - 1))
  have hu : ‖u‖ ≤ (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 :=
    norm_restrict_one_add_X_pow_prime_pow_add_sub_one_le h m
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hr0 : 0 ≤ TauCeti.amiceRadius p 0 := (TauCeti.amiceRadius_pos (p := p) 0).le
  have hu1 : ‖u‖ ≤ 1 :=
    hu.trans <| (mul_le_of_le_one_left hr0
      (pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1).le)).trans
      (TauCeti.amiceRadius_lt_one (p := p) 0).le
  have h1u : ‖1 + u‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max 1 u).trans (max_le (by simp) hu1)
  have hrew : TauCeti.PowerSeries.OnOpenDisc.restrict r
      (PowerSeries.OnOpenDisc.polynomialHom
        ((Polynomial.cyclotomic (p ^ (h + m + 1)) K).comp (Polynomial.X + 1) -
          Polynomial.C (p : K))) =
      ∑ j ∈ Finset.range p, ((1 + u) ^ j - 1) := by
    have hpoly : (Polynomial.cyclotomic (p ^ (h + m + 1)) K).comp (Polynomial.X + 1) -
        Polynomial.C (p : K) =
        ∑ j ∈ Finset.range p, (((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m))) ^ j - 1) := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, Polynomial.sum_comp,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        map_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.pow_comp, Polynomial.X_pow_comp]
    have h1u_eq : (1 : PowerSeries.IsRestricted.subring (R := K) (r : ℝ)) + u =
        TauCeti.PowerSeries.OnOpenDisc.restrict r
          (PowerSeries.OnOpenDisc.polynomialHom ((Polynomial.X + 1 : K[X]) ^ (p ^ (h + m)))) := by
      simp only [u, map_sub, map_one, add_sub_cancel]
    rw [hpoly, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_sub, map_pow, map_one, h1u_eq]
  rw [hrew]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
  have hfac : (1 + u) ^ j - 1 = (∑ i ∈ Finset.range j, (1 + u) ^ i) * u := by
    simpa [add_sub_cancel_left] using (geom_sum_mul (1 + u) j).symm
  rw [hfac]
  have hsum_le : ‖∑ i ∈ Finset.range j, (1 + u) ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦
      (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) h1u)
  calc ‖(∑ i ∈ Finset.range j, (1 + u) ^ i) * u‖
      ≤ ‖∑ i ∈ Finset.range j, (1 + u) ^ i‖ * ‖u‖ := norm_mul_le _ _
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg u)
    _ = ‖u‖ := one_mul _
    _ ≤ (p : ℝ)⁻¹ ^ m * TauCeti.amiceRadius p 0 := hu

end AmiceBounds

/-! ### Prefix matrix Gauss-norm bounds on closed subdiscs -/

section PrefixBounds

/-- Ring homomorphism sending $P(X) \in K[X]$ to $P(1 + T)$ in the closed-disc Tate algebra
`IsRestricted.subring r` for $r \in (0, 1)$. -/
noncomputable def evalOneAddRestrictHom {K : Type*} [NormedCommRing K]
    [IsUltrametricDist K] (r : Set.Ioo (0 : ℝ) 1) :
    K[X] →+* PowerSeries.IsRestricted.subring (R := K) (r : ℝ) :=
  (TauCeti.PowerSeries.OnOpenDisc.restrict r).comp
    (PowerSeries.OnOpenDisc.polynomialHom.comp
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)))

/-- Unfolding lemma for `evalOneAddRestrictHom`. -/
theorem evalOneAddRestrictHom_def {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    (r : Set.Ioo (0 : ℝ) 1) :
    evalOneAddRestrictHom (K := K) r =
      (TauCeti.PowerSeries.OnOpenDisc.restrict r).comp
        (PowerSeries.OnOpenDisc.polynomialHom.comp
          (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1))) := by
  rfl

/-- Evaluation formula for `evalOneAddRestrictHom`. -/
theorem evalOneAddRestrictHom_apply {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    (r : Set.Ioo (0 : ℝ) 1) (P : K[X]) :
    evalOneAddRestrictHom r P =
      TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom (P.comp (Polynomial.X + 1))) := by
  rfl

/-- Action of `evalOneAddRestrictHom` on constant polynomials. -/
theorem evalOneAddRestrictHom_C {K : Type*} [NormedCommRing K] [IsUltrametricDist K]
    (r : Set.Ioo (0 : ℝ) 1) (a : K) :
    evalOneAddRestrictHom r (Polynomial.C a) =
      algebraMap K (PowerSeries.IsRestricted.subring (R := K) (r : ℝ)) a := by
  simp [evalOneAddRestrictHom_apply]

private theorem norm_matrix_mul_le_one {S : Type*} [NormedRing S] [IsUltrametricDist S]
    {P Q : Matrix (Fin 2) (Fin 2) S} (hP : ∀ i j, ‖P i j‖ ≤ 1) (hQ : ∀ i j, ‖Q i j‖ ≤ 1)
    (i j : Fin 2) : ‖(P * Q) i j‖ ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (norm_mul_le _ _).trans
      (by simpa using mul_le_mul (hP i 0) (hQ 0 j) (norm_nonneg _) zero_le_one)
  · exact (norm_mul_le _ _).trans
      (by simpa using mul_le_mul (hP i 1) (hQ 1 j) (norm_nonneg _) zero_le_one)

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- When $\|a_p\| \le 1$ and $\|\varepsilon\| \le 1$, every entry of the shifted prefix product
$\prod_{k=0}^{n-1} \begin{pmatrix} a_p & 1 \\ -\varepsilon \Phi_{p^{k+1}}(1 + T) & 0 \end{pmatrix}$
has Gauss norm at most $1$ on every closed subdisc of radius $r \in (0, 1)$. -/
theorem norm_restrict_prefixProd_le_one {a_p ε : K} (ha : ‖a_p‖ ≤ 1) (hε : ‖ε‖ ≤ 1)
    (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) (i j : Fin 2) :
    ‖TauCeti.PowerSeries.OnOpenDisc.restrict r
        (PowerSeries.OnOpenDisc.polynomialHom
          ((((List.range n).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod i j).comp
            (Polynomial.X + 1)))‖ ≤ 1 := by
  change ‖(evalOneAddRestrictHom r).mapMatrix
      ((List.range n).map fun k ↦ cyclotomicStepMatrix a_p ε p (k + 1)).prod i j‖ ≤ 1
  induction n generalizing i j with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil, map_one]
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, map_mul]
    refine norm_matrix_mul_le_one ih ?_ i j
    intro a b
    fin_cases a <;> fin_cases b
    · simp [RingHom.mapMatrix_apply, evalOneAddRestrictHom_C, norm_algebraMap_isRestricted, ha]
    · simp [RingHom.mapMatrix_apply]
    · change ‖evalOneAddRestrictHom r (cyclotomicStepMatrix a_p ε p (n + 1) 1 0)‖ ≤ 1
      rw [cyclotomicStepMatrix_apply_one_zero, map_neg, norm_neg, map_mul,
        evalOneAddRestrictHom_C, evalOneAddRestrictHom_apply]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_algebraMap_isRestricted]
      simpa using mul_le_mul hε
        (norm_restrict_cyclotomic_comp_one_add_le_one (p := p) (K := K) r (n + 1))
        (norm_nonneg _) zero_le_one
    · simp [RingHom.mapMatrix_apply]

end PrefixBounds

end Papers.arxiv_2211_08334

end
