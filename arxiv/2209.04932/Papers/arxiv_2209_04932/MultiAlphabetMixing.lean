module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2209_04932.SumsetDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-Dimensional Mixing, Linear Forms, and Zero-One Sumsets on $\mathbb{F}_p^k$ (§4)

Generalization of the $\{0, 1\}$-convolution decomposition, Fourier mixing bound, and iterated
sumset density lower bound from $\mathbb{F}_p$ (`SumsetDensity`) to $\mathbb{F}_p^k$, affine
avoidance for linearly independent alphabets, multi-alphabet linear form equidistribution, and
single-variable polynomial bias decay, formalizing Section 4 (lines 678–750) of Gowers and Karam
(`arXiv:2209.04932`) under standard Lean axioms.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`, Section 4):
- Lemma 4.1 (writing a distribution as a convolution with $\{0,1\}^k$, line 678):
  `exists_pmfAdd_zeroOne_pi_eq`.
- Lemma 4.2 (mixing of distributions on $\mathbb{F}_p^k$, line 695): `pmfPiFourierCoeff`,
  `pmfPiFourierCoeff_pmfAdd`, `pmfPiFourierCoeff_pmfNsmul`, `pmfPi_toReal_eq_fourier_inv`,
  `norm_pmfNsmul_sub_inv_pi_le`.
- Proposition 4.3 (dense sumsets for distributions on $\mathbb{F}_p^k$, line 713):
  `dense_sumset_of_pmfPow_pi`, `affine_avoidance_of_pi_nonspan`.
- Proposition 4.4 (equidistribution of multi-alphabet linear forms, line 732):
  `norm_biasUniform_multiAlphabet_linearForm_le_at`,
  `norm_biasUniform_multiAlphabet_linearForm_le`,
  `norm_biasUniform_multiAlphabet_linearForm_le_allPrimes_at`,
  `norm_biasUniform_multiAlphabet_linearForm_le_allPrimes`.
- Remark after Proposition 4.4 (low bias for polynomials without products of two variables,
  line 748): `norm_biasSet_singleVar_sum_le`, `norm_biasSet_singleVar_polyRank_le`.

## Formalization notes

In Proposition 4.4 (equidistribution of multi-alphabet linear forms, `main.tex`, line 733),
the paper states $(1 - \pi^2 / (C_0 p^2))^{\mathrm{rk}_1(l_1)}$, inheriting the missing square
root from Lemma 2.1 (average of roots of unity, disproved in
`Errata.errata_multiAlphabet_linearForm_counterexample`). We formalize the repaired bound
$\exp(-\pi^2 \mathrm{rk}_1(l_1) / (C_0 p^2))$ for $p \ge 3$ and the
$\exp(-\pi^2 \mathrm{rk}_1(l_1) / (2 C_0 p^2))$ corollary for all primes $p \ge 2$.
-/

public section

namespace Papers.arxiv_2209_04932

open scoped BigOperators Pointwise

/-! ### Decomposing near-uniform distributions on $\mathbb{F}_p^k$ via $\{0, 1\}^k$ -/

section ZeroOnePi

private lemma conv_zeroOne_altSign_1d {p : ℕ} [NeZero p] (hp : 3 ≤ p) (hp_odd : Odd p)
    (y : ZMod p) :
    ∑ x : ZMod p, (pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp) x).toReal *
        ((-1 : ℝ) ^ (y - x).val) = if y = 0 then 1 else 0 := by
  have : Fact (1 < p) := ⟨by omega⟩; have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
  let U₁ : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
  have hsum : ∑ x : ZMod p, (U₁ x).toReal * ((-1 : ℝ) ^ (y - x).val) =
      (2 : ℝ)⁻¹ * ((-1 : ℝ) ^ y.val + (-1 : ℝ) ^ (y - 1).val) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (ZMod p))) fun _ _ hx ↦ by
        rw [pmfUniformFinset_toReal_of_notMem _ hx, zero_mul], Finset.sum_pair h01,
      pmfUniformFinset_toReal_of_mem _ (by simp), pmfUniformFinset_toReal_of_mem _ (by simp),
      Finset.card_pair h01, sub_zero]; push_cast; ring
  change ∑ x : ZMod p, (U₁ x).toReal * (-1 : ℝ) ^ (y - x).val = _; rw [hsum]
  split_ifs with hy
  · subst hy
    have hev : Even (p - 1) := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [ZMod.val_zero, pow_zero, zero_sub, show (-1 : ZMod p).val = p - 1 by
        rw [← show ((p - 1 : ℕ) : ZMod p) = -1 by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one],
          ZMod.val_natCast_of_lt (by omega)], hev.neg_one_pow]; norm_num
  · have hy1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hy ((ZMod.val_eq_zero y).mp h)
    rw [show (y - 1).val = y.val - 1 by
        rw [← show ((y.val - 1 : ℕ) : ZMod p) = y - 1 by
          rw [Nat.cast_sub hy1, ZMod.natCast_zmod_val, Nat.cast_one],
          ZMod.val_natCast_of_lt (by have := ZMod.val_lt y; omega)],
      show (-1 : ℝ) ^ y.val = (-1 : ℝ) ^ (y.val - 1) * (-1) by
        rw [← pow_succ, Nat.sub_add_cancel hy1]]; ring

/-- Lemma (`Writing a distribution as a convolution with 0,1`): if $p \ge 3$ is odd, $k \ge 1$,
$U = \mathrm{Unif}(\{0, 1\})$ on $\mathbb{Z}/p\mathbb{Z}$, and $D$ on $(\mathbb{Z}/p\mathbb{Z})^k$
satisfies $|D(x) - p^{-k}| \le p^{-2k}$ for all $x$, then $D = U^k + E$ for some distribution $E$
on $(\mathbb{Z}/p\mathbb{Z})^k$. -/
theorem exists_pmfAdd_zeroOne_pi_eq {p k : ℕ} [NeZero p] (hp : 3 ≤ p) (hp_odd : Odd p)
    (_hk : 1 ≤ k) (D : PMF (Fin k → ZMod p))
    (hD : ∀ x : Fin k → ZMod p, |(D x).toReal - ((p : ℝ) ^ k)⁻¹| ≤ ((p : ℝ) ^ (2 * k))⁻¹) :
    ∃ E : PMF (Fin k → ZMod p),
      D = pmfAdd (pmfPi (fun _ : Fin k ↦ pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)))
        E := by
  let U₁ := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
  let U : PMF (Fin k → ZMod p) := pmfPi (fun _ : Fin k ↦ U₁)
  let φ : (Fin k → ZMod p) → ℝ := fun z ↦ ∏ j : Fin k, (-1 : ℝ) ^ (z j).val
  have hconv_φ (y : Fin k → ZMod p) :
      ∑ u : Fin k → ZMod p, (U u).toReal * φ (y - u) = if y = 0 then 1 else 0 := by
    rw [show ∑ u : Fin k → ZMod p, (U u).toReal * φ (y - u) =
        ∏ j : Fin k, ∑ a : ZMod p, (U₁ a).toReal * (-1 : ℝ) ^ (y j - a).val by
      rw [Fintype.prod_sum]; exact Finset.sum_congr rfl fun u _ ↦ by
        simp only [U, U₁, φ, pmfPi_toReal, Pi.sub_apply, ← Finset.prod_mul_distrib]]
    dsimp only [U₁]; simp_rw [conv_zeroOne_altSign_1d hp hp_odd]
    by_cases hy : y = 0
    · subst hy; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
      have hj' : y j ≠ 0 := hj
      rw [ite_eq_right hy]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])
  let f : (Fin k → ZMod p) → ℝ := fun x ↦ (D x).toReal - ((p : ℝ) ^ k)⁻¹
  let g : (Fin k → ZMod p) → ℝ := fun x ↦ ∑ z : Fin k → ZMod p, f z * φ (x - z)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hconv_g (x : Fin k → ZMod p) : ∑ u : Fin k → ZMod p, (U u).toReal * g (x - u) = f x := by
    simp only [g, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun z _ ↦ show ∑ u : Fin k → ZMod p,
        (U u).toReal * (f z * φ (x - u - z)) = if x - z = 0 then f z else 0 by
      rw [Finset.sum_congr rfl fun u _ ↦ show (U u).toReal * (f z * φ (x - u - z)) =
          f z * ((U u).toReal * φ (x - z - u)) by rw [sub_right_comm]; ring,
        ← Finset.mul_sum, hconv_φ]; split_ifs <;> simp]; simp [sub_eq_zero]
  have hg_bound (x : Fin k → ZMod p) : |g x| ≤ ((p : ℝ) ^ k)⁻¹ := by
    calc |g x| ≤ ∑ z : Fin k → ZMod p, |f z * φ (x - z)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Fin k → ZMod p, |f z| := Finset.sum_congr rfl fun z _ ↦ by
          rw [abs_mul, show |φ (x - z)| = 1 by simp [φ, Finset.abs_prod], mul_one]
      _ ≤ ∑ _ : Fin k → ZMod p, ((p : ℝ) ^ (2 * k))⁻¹ := Finset.sum_le_sum fun z _ ↦ hD z
      _ = ((p : ℝ) ^ k)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            nsmul_eq_mul, Nat.cast_pow, show 2 * k = k + k by omega, pow_add]
          field_simp [pow_ne_zero k hp_pos.ne']
  have hg_sum : ∑ x : Fin k → ZMod p, g x = 0 := by
    have htot : ∑ x : Fin k → ZMod p, ∑ u : Fin k → ZMod p, (U u).toReal * g (x - u) = 0 := by
      simp_rw [hconv_g, f, Finset.sum_sub_distrib, sum_pmf_toReal_eq_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul,
        Nat.cast_pow]; field_simp [pow_ne_zero k hp_pos.ne']; ring
    have hsh (u : Fin k → ZMod p) : ∑ x : Fin k → ZMod p, g (x - u) = ∑ x, g x :=
      Equiv.sum_comp (Equiv.subRight u) g
    rw [Finset.sum_comm] at htot
    simpa [← Finset.mul_sum, hsh, ← Finset.sum_mul, sum_pmf_toReal_eq_one] using htot
  have he_nn (x : Fin k → ZMod p) : 0 ≤ g x + ((p : ℝ) ^ k)⁻¹ := by
    linarith [(abs_le.mp (hg_bound x)).1]
  have he_sum : ∑ x : Fin k → ZMod p, (g x + ((p : ℝ) ^ k)⁻¹) = 1 := by
    rw [Finset.sum_add_distrib, hg_sum, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero k hp_pos.ne')
  refine ⟨PMF.ofFintype (fun x ↦ ENNReal.ofReal (g x + ((p : ℝ) ^ k)⁻¹))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ he_nn x, he_sum, ENNReal.ofReal_one]), ?_⟩
  ext x; rw [← ENNReal.toReal_eq_toReal_iff' (D.apply_ne_top x) ((pmfAdd U _).apply_ne_top x),
    pmfAdd_toReal]
  simp_rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (he_nn _), mul_add, Finset.sum_add_distrib,
    hconv_g, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]; dsimp only [f]; ring

end ZeroOnePi

/-! ### Multivariate Fourier coefficients and mixing in $\mathbb{F}_p^k$ -/

section MixingPi

/-- The multivariate Fourier coefficient $\widehat{D}(r) = \mathbb{E}_{y \sim D} \chi_1(r \cdot y)$
of a probability distribution $D$ on $(\mathbb{Z}/p\mathbb{Z})^k$. -/
noncomputable def pmfPiFourierCoeff (p k : ℕ) [NeZero p] (D : PMF (Fin k → ZMod p))
    (r : Fin k → ZMod p) : ℂ :=
  ∑ y : Fin k → ZMod p, ((D y).toReal : ℂ) * charOf p 1 (dotProduct r y)

lemma pmfPiFourierCoeff_def (p k : ℕ) [NeZero p] (D : PMF (Fin k → ZMod p)) (r : Fin k → ZMod p) :
    pmfPiFourierCoeff p k D r =
      ∑ y : Fin k → ZMod p, ((D y).toReal : ℂ) * charOf p 1 (dotProduct r y) := by rfl

@[simp] lemma pmfPiFourierCoeff_zero {p k : ℕ} [NeZero p] (D : PMF (Fin k → ZMod p)) :
    pmfPiFourierCoeff p k D 0 = 1 := by
  rw [pmfPiFourierCoeff_def]; simp_rw [zero_dotProduct, AddChar.map_zero_eq_one, mul_one,
    ← Complex.ofReal_sum, sum_pmf_toReal_eq_one, Complex.ofReal_one]

/-- Multiplicativity of multivariate Fourier coefficients under convolution on
$(\mathbb{Z}/p\mathbb{Z})^k$. -/
theorem pmfPiFourierCoeff_pmfAdd {p k : ℕ} [NeZero p] (D₁ D₂ : PMF (Fin k → ZMod p))
    (r : Fin k → ZMod p) :
    pmfPiFourierCoeff p k (pmfAdd D₁ D₂) r =
      pmfPiFourierCoeff p k D₁ r * pmfPiFourierCoeff p k D₂ r := by
  simp_rw [pmfPiFourierCoeff_def, pmfAdd_toReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [show ∀ x : Fin k → ZMod p, ((D₁ y).toReal : ℂ) * ((D₂ (x - y)).toReal : ℂ) *
      charOf p 1 (dotProduct r x) = ((D₁ y).toReal : ℂ) * charOf p 1 (dotProduct r y) *
        (((D₂ (x - y)).toReal : ℂ) * charOf p 1 (dotProduct r (x - y))) from fun x ↦ by
    rw [show charOf p 1 (dotProduct r x) = charOf p 1 (dotProduct r y) *
        charOf p 1 (dotProduct r (x - y)) by
      rw [← AddChar.map_add_eq_mul, ← dotProduct_add]; congr 2; ext j; simp]; ring,
    ← Finset.mul_sum]
  exact congrArg _ (Equiv.sum_comp (Equiv.subRight y)
    fun z ↦ ((D₂ z).toReal : ℂ) * charOf p 1 (dotProduct r z))

/-- Multivariate Fourier coefficients of $M$-fold self-convolution on
$(\mathbb{Z}/p\mathbb{Z})^k$. -/
theorem pmfPiFourierCoeff_pmfNsmul {p k : ℕ} [NeZero p] (M : ℕ) (D : PMF (Fin k → ZMod p))
    (r : Fin k → ZMod p) :
    pmfPiFourierCoeff p k (pmfNsmul M D) r = (pmfPiFourierCoeff p k D r) ^ M := by
  induction M with
  | zero =>
    rw [pmfNsmul_zero, pmfPiFourierCoeff_def, pow_zero, Finset.sum_eq_single_of_mem 0
      (Finset.mem_univ 0) fun y _ hy ↦ by simp [PMF.pure_apply, hy]]
    simp
  | succ M ih => rw [pmfNsmul_succ, pmfPiFourierCoeff_pmfAdd, ih, pow_succ']

/-- Multivariate Fourier inversion formula on $(\mathbb{Z}/p\mathbb{Z})^k$. -/
theorem pmfPi_toReal_eq_fourier_inv {p k : ℕ} [NeZero p] (D : PMF (Fin k → ZMod p))
    (x : Fin k → ZMod p) :
    ((D x).toReal : ℂ) = ((p : ℂ) ^ k)⁻¹ *
      ∑ r : Fin k → ZMod p, pmfPiFourierCoeff p k D r * charOf p 1 (dotProduct r (-x)) := by
  simp_rw [pmfPiFourierCoeff_def, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm (y : Fin k → ZMod p) :
      ∑ r : Fin k → ZMod p,
          ((D y).toReal : ℂ) * charOf p 1 (dotProduct r y) * charOf p 1 (dotProduct r (-x)) =
        if y = x then (p : ℂ) ^ k * ((D x).toReal : ℂ) else 0 := by
    have hprod : ∑ r : Fin k → ZMod p, charOf p 1 (dotProduct r (y - x)) =
        ∏ j : Fin k, ∑ a : ZMod p, charOf p (y j - x j) a := by
      rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [dotProduct, Pi.sub_apply, charOf_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [charOf_apply, charOf_apply, one_mul, mul_comm]
    rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [mul_assoc, ← AddChar.map_add_eq_mul, ← dotProduct_add, ← sub_eq_add_neg],
      ← Finset.mul_sum, hprod]; simp_rw [sum_charOf_eq_ite]
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hyx; rw [ite_eq_right hyx]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sub_ne_zero.mpr hj]), mul_zero]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h),
    inv_mul_cancel_left₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne p)))]

private lemma pmfMap_toReal {α β : Type*} [Fintype α] [DecidableEq β] (D : PMF α) (f : α → β)
    (b : β) :
    (D.map f b).toReal = ∑ a : α, if f a = b then (D a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ by split_ifs; exacts [D.apply_ne_top _, ENNReal.zero_ne_top]]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [eq_comm (a := b)]; split_ifs <;> simp

private lemma norm_pmfPiFourierCoeff_le_exp {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {c : ℝ} (hc : 0 < c) (D : PMF (Fin k → ZMod p))
    (hD : ∀ (W : AffineSubspace (ZMod p) (Fin k → ZMod p)) [DecidablePred (· ∈ W)], W ≠ ⊤ →
      pmfDensity D (Finset.univ.filter (fun y ↦ y ∈ W)) ≤ 1 - c)
    {r : Fin k → ZMod p} (hr : r ≠ 0) :
    ‖pmfPiFourierCoeff p k D r‖ ≤ Real.exp (-c * Real.pi ^ 2 / (p : ℝ) ^ 2) := by
  classical
  have _ : Fact (1 < p) := ⟨by omega⟩; obtain ⟨j, hrj⟩ := Function.ne_iff.mp hr
  let f : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun y ↦ dotProduct r y, map_add' := dotProduct_add r,
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  let D_r : PMF (ZMod p) := D.map f
  have hDr_toReal (t : ZMod p) :
      (D_r t).toReal = pmfDensity D (Finset.univ.filter (fun y ↦ f y = t)) := by
    rw [pmfDensity_def, Finset.sum_filter, show D_r = D.map f from rfl, pmfMap_toReal]
  have hDr_le (t : ZMod p) : (D_r t).toReal ≤ 1 - c := by
    let p₀ : Fin k → ZMod p := (t * (r j)⁻¹) • Pi.single j 1
    let W := AffineSubspace.mk' p₀ (LinearMap.ker f)
    have hfp₀ : f p₀ = t := by simp [f, p₀, dotProduct_single, mul_assoc, inv_mul_cancel₀ hrj]
    have hmem (y : Fin k → ZMod p) : y ∈ W ↔ f y = t := by
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hfp₀, sub_eq_zero]
    rw [hDr_toReal, show Finset.univ.filter (fun y ↦ f y = t) =
        Finset.univ.filter (fun y ↦ y ∈ W) by ext y; simp [hmem]]
    exact hD W fun htop ↦ hrj <| by
      have hm := (hmem _).mp (htop ▸ AffineSubspace.mem_top (ZMod p) _ (p₀ + Pi.single j 1))
      rwa [map_add, hfp₀, show f (Pi.single j 1) = r j by simp [f], add_eq_left] at hm
  have hfour : pmfPiFourierCoeff p k D r = ∑ t : ZMod p, ((D_r t).toReal : ℂ) * charOf p 1 t := by
    rw [pmfPiFourierCoeff_def]
    simp_rw [hDr_toReal, pmfDensity_def, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (f y) fun t ↦ ((D y).toReal : ℂ) * charOf p 1 t]; simp [f]
  rw [hfour]; exact norm_expect_charOf_le_exp hp hc D_r hDr_le one_ne_zero

/-- Lemma (`Mixing of distributions`): for prime $p \ge 3$, $k \ge 1$, $c > 0$, distribution $D$
on $(\mathbb{Z}/p\mathbb{Z})^k$ assigning probability at most $1 - c$ to every proper affine
subspace $W \ne \top$, and $M \ge 2 k p^2 \log p / (c \pi^2)$, the $M$-fold convolution $M D$
satisfies $|(M D)(x) - p^{-k}| \le p^{-2k}$ for all $x \in (\mathbb{Z}/p\mathbb{Z})^k$. -/
theorem norm_pmfNsmul_sub_inv_pi_le {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (_hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c) (D : PMF (Fin k → ZMod p))
    (hD : ∀ (W : AffineSubspace (ZMod p) (Fin k → ZMod p)) [DecidablePred (· ∈ W)], W ≠ ⊤ →
      pmfDensity D (Finset.univ.filter (fun y ↦ y ∈ W)) ≤ 1 - c)
    {M : ℕ} (hM : 2 * (k : ℝ) * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M)
    (x : Fin k → ZMod p) :
    |(pmfNsmul M D x).toReal - ((p : ℝ) ^ k)⁻¹| ≤ ((p : ℝ) ^ (2 * k))⁻¹ := by
  classical
  have hp_pos : (0 : ℝ) < p := by positivity
  have hdiff : (((pmfNsmul M D x).toReal - ((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) = ((p : ℂ) ^ k)⁻¹ *
      ∑ r ∈ Finset.univ.erase 0,
        (pmfPiFourierCoeff p k D r) ^ M * charOf p 1 (dotProduct r (-x)) := by
    rw [Complex.ofReal_sub, pmfPi_toReal_eq_fourier_inv (pmfNsmul M D) x]
    simp_rw [pmfPiFourierCoeff_pmfNsmul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → ZMod p)),
      pmfPiFourierCoeff_zero, one_pow, zero_dotProduct, AddChar.map_zero_eq_one, mul_one, mul_add]
    simp
  have hsum_le : ‖∑ r ∈ Finset.univ.erase 0,
        (pmfPiFourierCoeff p k D r) ^ M * charOf p 1 (dotProduct r (-x))‖ ≤
      ((p : ℝ) ^ k) * Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ : Fin k → ZMod p ↦ Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2))
      fun r hr ↦ ?_).trans ?_)
    · rw [norm_mul, norm_charOf, mul_one, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_pmfPiFourierCoeff_le_exp hp hc D hD (Finset.mem_erase.mp hr).1) M).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring)
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (p ^ k) 1) (Real.exp_pos _).le
  have hexp_le : Real.exp (-c * Real.pi ^ 2 * (M : ℝ) / (p : ℝ) ^ 2) ≤ ((p : ℝ) ^ (2 * k))⁻¹ := by
    have hmul := (div_le_iff₀ (by positivity : 0 < c * Real.pi ^ 2)).mp hM
    refine (Real.exp_le_exp.mpr ?_).trans_eq
      (by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos])
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)]
    push_cast; linarith
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, norm_pow,
    Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hsum_le.trans (mul_le_mul_of_nonneg_left hexp_le
    (by positivity))) (by positivity)).trans_eq (by field_simp [pow_ne_zero k hp_pos.ne'])

private lemma iterSumset_addHom_image {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (m : ℕ) (A : Finset G) :
    iterSumset m (A.image f) = (iterSumset m A).image f := by
  induction m with
  | zero => simp [iterSumset_zero]
  | succ m ih => rw [iterSumset_succ, iterSumset_succ, ih, Finset.image_add]

private lemma iterSumset_image_add_nsmul_subset_pi {G : Type*} [AddCommGroup G] [DecidableEq G]
    (m : ℕ) {Y B : Finset G} {z : G} (hYB : ∀ y ∈ Y, y + z ∈ B) :
    (iterSumset m Y).image (· + m • z) ⊆ iterSumset m B := by
  induction m with
  | zero => intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; simp_all
  | succ m ih =>
    intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    rw [iterSumset_succ] at hy ⊢; rcases Finset.mem_add.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [succ_nsmul, show y₁ + y₂ + (m • z + z) = (y₁ + z) + (y₂ + m • z) by abel]
    exact Finset.add_mem_add (hYB y₁ hy₁) (ih (Finset.mem_image_of_mem _ hy₂))

private lemma pmfPow_pmfPi_zeroOne_toReal {p k n : ℕ} [NeZero p] (hp : 2 ≤ p)
    (y : Fin n → Fin k → ZMod p) :
    (pmfPow n (pmfPi (fun _ : Fin k ↦
        pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp))) y).toReal =
      if ∀ (i : Fin n) (j : Fin k), y i j = 0 ∨ y i j = 1 then ((2 : ℝ) ^ (n * k))⁻¹ else 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have hcard : ({0, 1} : Finset (ZMod p)).card = 2 := Finset.card_pair zero_ne_one
  rw [pmfPow_toReal]; simp_rw [pmfPi_toReal]
  split_ifs with hy
  · have hterm (i : Fin n) (j : Fin k) :
        (pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp) (y i j)).toReal = (2 : ℝ)⁻¹ := by
      rw [pmfUniformFinset_toReal_of_mem _ (by simp [hy i j]), hcard]; norm_num
    simp [hterm, ← pow_mul, Nat.mul_comm]
  · push Not at hy; obtain ⟨i, j, hij0, hij1⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ i) <| Finset.prod_eq_zero (Finset.mem_univ j)
      (pmfUniformFinset_toReal_of_notMem _ (by simp [hij0, hij1]))

/-- Proposition (`Dense sumsets for distributions on F_p^k`): for prime $p \ge 3$, $k \ge 1$,
$c > 0$, $M \ge 2 k p^2 \log p / (c \pi^2)$, $D(W) \le 1 - c$ on all proper affine subspaces
$W \ne \top$, and $D^n(A) \ge \varepsilon \ge 0$, $(p - 1) M A$ has uniform density
$\ge \varepsilon^{(p - 1) M}$. -/
theorem dense_sumset_of_pmfPow_pi {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 < c) {M : ℕ}
    (hM : 2 * (k : ℝ) * (p : ℝ) ^ 2 * Real.log p / (c * Real.pi ^ 2) ≤ M)
    (D : PMF (Fin k → ZMod p))
    (hD : ∀ (W : AffineSubspace (ZMod p) (Fin k → ZMod p)) [DecidablePred (· ∈ W)], W ≠ ⊤ →
      pmfDensity D (Finset.univ.filter (fun y ↦ y ∈ W)) ≤ 1 - c)
    {n : ℕ} (A : Finset (Fin n → Fin k → ZMod p)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ pmfDensity (pmfPow n D) A) :
    ε ^ ((p - 1) * M) ≤
      pmfDensity (pmfUniform (Fin n → Fin k → ZMod p)) (iterSumset ((p - 1) * M) A) := by
  classical
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let U := pmfPi (fun _ : Fin k ↦ pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp))
  obtain ⟨E, hUE⟩ := exists_pmfAdd_zeroOne_pi_eq hp hp_odd hk (pmfNsmul M D)
    (norm_pmfNsmul_sub_inv_pi_le hp hk hc D hD hM)
  let B := iterSumset M A
  have hB_den : ε ^ M ≤ pmfDensity (pmfPow n (pmfNsmul M D)) B :=
    (pow_le_pow_left₀ hε0 hε M).trans <| by rw [pmfPow_nsmul]; exact pmfDensity_nsmul_ge_pow _ A M
  rw [hUE, pmfPow_add, pmfAdd_comm] at hB_den
  let shiftDen : (Fin n → Fin k → ZMod p) → ℝ := fun z ↦ pmfDensity (pmfPow n U) (B.image (· - z))
  have havg : pmfDensity (pmfAdd (pmfPow n E) (pmfPow n U)) B =
      ∑ z : Fin n → Fin k → ZMod p, (pmfPow n E z).toReal * shiftDen z := by
    simp only [pmfDensity_def, pmfAdd_toReal]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_; simp only [shiftDen, pmfDensity_def, Finset.mul_sum]
    exact (Finset.sum_nbij' (fun y ↦ y + z) (fun x ↦ x - z)
      (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; simpa using hx)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp)).symm
  obtain ⟨z, _, hz_max⟩ := Finset.univ.exists_max_image shiftDen Finset.univ_nonempty
  have hshift_ge : ε ^ M ≤ shiftDen z := hB_den.trans <| havg ▸
    (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hz_max w (Finset.mem_univ w))
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul])
  let Y := (B.image (· - z)).filter (fun y ↦ ∀ (i : Fin n) (j : Fin k), y i j = 0 ∨ y i j = 1)
  have hY_den : shiftDen z = (Y.card : ℝ) / (2 : ℝ) ^ (n * k) := by
    simp only [shiftDen, pmfDensity_def, U, pmfPow_pmfPi_zeroOne_toReal (by omega : 2 ≤ p),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, mul_comm, Y]
  let eHom : (Fin n → Fin k → ZMod p) →+ (Fin (n * k) → ZMod p) :=
    { toFun := fun y r ↦ y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have heHom_inj : Function.Injective eHom := fun y₁ y₂ h ↦ funext fun i ↦ funext fun j ↦ by
    have h' := congrFun h (finProdFinEquiv (i, j))
    dsimp only [eHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
    rwa [finProdFinEquiv.symm_apply_apply] at h'
  have hbits := uniform_density_iterSumset_bits_ge hp (Y := Y.image eHom) (fun w hw r ↦ by
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2 _ _)
    (pow_nonneg hε0 M) ((Finset.card_image_of_injective Y heHom_inj) ▸ hY_den ▸ hshift_ge)
  rw [← pow_mul, mul_comm M (p - 1)] at hbits; refine hbits.trans ?_
  rw [pmfDensity_uniform, pmfDensity_uniform, iterSumset_addHom_image,
    Finset.card_image_of_injective _ heHom_inj, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ← pow_mul, mul_comm k n]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [← Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h), iterSumset_mul]
  exact Finset.card_le_card (iterSumset_image_add_nsmul_subset_pi (p - 1) (z := z) fun y hy ↦ by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨b, hb, rfl⟩; simpa using hb)

end MixingPi

/-! ### Affine avoidance, multi-alphabet linear forms, and single-variable polynomials -/

section MultiAlphabetLinear

private lemma linearForm_apply_eq_sum {F : Type*} [CommSemiring F] {n : ℕ}
    (l : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    l x = ∑ i : Fin n, l (Pi.single i 1) * x i := by
  conv_lhs => rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : F) by ext j; simp [Pi.single_apply]]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm (x i)]

private lemma pmfDensity_map_uniform_le_one_sub {Sig α : Type*} [Fintype Sig] [Nonempty Sig]
    {C₀ : ℕ} (hcard : Fintype.card Sig ≤ C₀) (ψ : Sig → α) (T : Finset α)
    (hex : ∃ u₀ : Sig, ψ u₀ ∉ T) :
    pmfDensity ((pmfUniform Sig).map ψ) T ≤ 1 - (C₀ : ℝ)⁻¹ := by
  classical
  let _ := Classical.decEq α; obtain ⟨u₀, hu₀⟩ := hex
  have hden : pmfDensity ((pmfUniform Sig).map ψ) T =
      ((Finset.univ.filter (fun u : Sig ↦ ψ u ∈ T)).card : ℝ) / (Fintype.card Sig : ℝ) := by
    simp_rw [pmfDensity_def, pmfMap_toReal, pmfUniform_toReal]
    rw [Finset.sum_comm]; simp [← Finset.sum_filter, div_eq_mul_inv, mul_comm]
  have hfilt : (Finset.univ.filter (fun u : Sig ↦ ψ u ∈ T)).card ≤ Fintype.card Sig - 1 :=
    (Finset.card_le_card fun u hu ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ hu₀ (by subst h; exact (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩).trans
      (by simp [Finset.card_erase_of_mem])
  have hpos : (0 : ℝ) < Fintype.card Sig := Nat.cast_pos.mpr Fintype.card_pos
  rw [hden]; refine (div_le_div_of_nonneg_right ((Nat.cast_le.mpr hfilt).trans_eq
    (by rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one])) hpos.le).trans ?_
  rw [sub_div, div_self hpos.ne', one_div]
  exact sub_le_sub_left (inv_anti₀ hpos (Nat.cast_le.mpr hcard)) 1

/-- Pushforward of uniform on $\Sigma$ along linearly independent $\pi_1, \dots, \pi_k$ not
spanning $1$ assigns mass $\le 1 - C_0^{-1}$ to every proper affine subspace $W \ne \top$. -/
theorem affine_avoidance_of_pi_nonspan {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p k C₀ : ℕ} [Fact p.Prime] (_hC₀ : 1 ≤ C₀) (hcard : Fintype.card Sig ≤ C₀)
    (π : Fin k → Sig → ZMod p)
    (hπ : ∀ (β : Fin k → ZMod p) (w : ZMod p),
      (∀ u : Sig, ∑ j : Fin k, β j * π j u = w) → (∀ j, β j = 0) ∧ w = 0)
    (W : AffineSubspace (ZMod p) (Fin k → ZMod p)) [DecidablePred (· ∈ W)] (hW : W ≠ ⊤) :
    pmfDensity ((pmfUniform Sig).map (fun u j ↦ π j u))
        (Finset.univ.filter (fun y ↦ y ∈ W)) ≤ 1 - (C₀ : ℝ)⁻¹ := by
  classical
  let ψ : Sig → Fin k → ZMod p := fun u j ↦ π j u
  refine pmfDensity_map_uniform_le_one_sub hcard ψ _ ?_
  by_cases hne : (W : Set (Fin k → ZMod p)).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have _ : Nontrivial ((Fin k → ZMod p) ⧸ W.direction) :=
      Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ hW (eq_top_iff.mpr fun y _ ↦ by
        rw [← vsub_vadd y y₀]
        exact AffineSubspace.vadd_mem_of_mem_direction (htop ▸ Submodule.mem_top) hy₀)
    let b := Module.finBasis (ZMod p) ((Fin k → ZMod p) ⧸ W.direction)
    let i₀ : Fin (Module.finrank (ZMod p) ((Fin k → ZMod p) ⧸ W.direction)) :=
      ⟨0, Module.finrank_pos⟩
    let L : (Fin k → ZMod p) →ₗ[ZMod p] ZMod p := (b.coord i₀).comp W.direction.mkQ
    have hL_ne : L ≠ 0 := fun h0 ↦ by
      obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective W.direction (b i₀)
      have h := DFunLike.congr_fun h0 y₁
      change b.coord i₀ (W.direction.mkQ y₁) = 0 at h
      rw [Submodule.mkQ_apply, hy₁, b.coord_apply, b.repr_self, Finsupp.single_eq_same] at h
      exact one_ne_zero h
    let β : Fin k → ZMod p := fun j ↦ L (Pi.single j 1)
    obtain ⟨j, hj⟩ : ∃ j : Fin k, β j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hL_ne (LinearMap.ext fun y ↦ by rw [linearForm_apply_eq_sum]; simp [β, hall])
    by_contra hall; push Not at hall
    exact hj <| (hπ β (L y₀) fun u ↦ by
      have hmk : W.direction.mkQ (ψ u - y₀) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        (AffineSubspace.vsub_mem_direction (by simpa using hall u) hy₀)
      rw [← sub_eq_zero, ← linearForm_apply_eq_sum L (ψ u), ← map_sub]
      change b.coord i₀ (W.direction.mkQ (ψ u - y₀)) = 0; rw [hmk, map_zero]).1 j
  · exact ⟨Classical.arbitrary Sig, fun hu ↦ hne ⟨_, (Finset.mem_filter.mp hu).2⟩⟩

private lemma pmf_map_uniform_toReal_le {Sig : Type*} [Fintype Sig] [Nonempty Sig] {p C₀ : ℕ}
    (hcard : Fintype.card Sig ≤ C₀) {g : Sig → ZMod p}
    (hnc : ¬ ∃ w : ZMod p, ∀ u : Sig, g u = w) (y : ZMod p) :
    ((PMF.map g (pmfUniform Sig) y).toReal) ≤ 1 - (C₀ : ℝ)⁻¹ := by
  have hex : ∃ u₀ : Sig, g u₀ ∉ ({y} : Finset (ZMod p)) := by
    by_contra h; push Not at h; exact hnc ⟨y, fun u ↦ Finset.mem_singleton.mp (h u)⟩
  simpa [pmfDensity_def] using pmfDensity_map_uniform_le_one_sub hcard g {y} hex

private lemma expect_charOf_pmfMap_uniform {Sig : Type*} [Fintype Sig] [Nonempty Sig] {p : ℕ}
    [NeZero p] (g : Sig → ZMod p) (t : ZMod p) :
    ∑ y : ZMod p, ((PMF.map g (pmfUniform Sig) y).toReal : ℂ) * charOf p t y =
      biasUniform t g := by
  classical
  rw [biasUniform_def]
  simp_rw [pmfMap_toReal, pmfUniform_toReal, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.sum_mul, ite_mul,
    zero_mul]
  rw [Finset.sum_comm]; simp [Finset.mul_sum]

private lemma multiAlphabet_coord_nonconst {Sig : Type*} {p k : ℕ} [Fact p.Prime]
    (π : Fin k → Sig → ZMod p) {j₀ : Fin k}
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π j₀ u = c₀ + ∑ j ∈ Finset.univ.erase j₀, β j * π j u)
    {c : Fin k → ZMod p} (hc : c j₀ ≠ 0) :
    ¬ ∃ w : ZMod p, ∀ u : Sig, (∑ j : Fin k, c j * π j u) = w := by
  rintro ⟨w, hw⟩; apply hπ; refine ⟨(c j₀)⁻¹ * w, fun j ↦ -(c j₀)⁻¹ * c j, fun u ↦ ?_⟩
  have hu := hw u
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * π j u) (Finset.mem_univ j₀)] at hu
  have hmul := congrArg ((c j₀)⁻¹ * ·) (eq_sub_of_add_eq hu)
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_sub, Finset.mul_sum] at hmul
  rw [hmul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma norm_biasUniform_multiAlphabet_linearForm_le_pow {Sig : Type*} [Fintype Sig]
    [Nonempty Sig] {p n k : ℕ} [Fact p.Prime] (π : Fin k → Sig → ZMod p) {j₀ : Fin k}
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π j₀ u = c₀ + ∑ j ∈ Finset.univ.erase j₀, β j * π j u)
    (l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (a : Fin k → ZMod p) (ha : a j₀ ≠ 0)
    (t : ZMod p) (B : ℝ)
    (hB : ∀ (g : Sig → ZMod p), (¬ ∃ w : ZMod p, ∀ u : Sig, g u = w) → ‖biasUniform t g‖ ≤ B) :
    ‖biasUniform t (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i)))‖ ≤
      B ^ linearFormRank (l j₀) := by
  classical
  let g : Fin n → Sig → ZMod p := fun i u ↦ ∑ j : Fin k, a j * l j (Pi.single i 1) * π j u
  rw [show (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i))) =
      fun x ↦ ∑ i : Fin n, g i (x i) by
    ext x; rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [linearForm_apply_eq_sum (l j), Finset.mul_sum], Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    biasUniform_pi_sum, norm_prod]
  let p_nz : Fin n → Prop := fun i ↦ l j₀ (Pi.single i 1) ≠ 0
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p_nz]
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_biasUniform_le_one t _)).trans ?_
  rw [linearFormRank_def]
  calc ∏ i ∈ Finset.univ.filter p_nz, ‖biasUniform t (g i)‖
      ≤ ∏ _ ∈ Finset.univ.filter p_nz, B := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i hi ↦ hB (g i) (multiAlphabet_coord_nonconst π hπ
          (mul_ne_zero ha (Finset.mem_filter.mp hi).2))
    _ = B ^ (Finset.univ.filter p_nz).card := by simp

/-- Repaired Proposition (`Equidistribution of multi-alphabet linear forms`, index `j₀`): for
prime $p \ge 3$, $C_0 \ge 1$, $|\Sigma| \le C_0$, $\pi_{j_0}$ outside the affine span of
$\{\pi_j : j \ne j_0\}$, $a_{j_0} \ne 0$, $t \ne 0$, bias is
$\le \exp(-\pi^2 \mathrm{rk}_1(l_{j_0}) / (C_0 p^2))$. -/
theorem norm_biasUniform_multiAlphabet_linearForm_le_at {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n k C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (_hC₀ : 1 ≤ C₀) (hcard : Fintype.card Sig ≤ C₀)
    (π : Fin k → Sig → ZMod p) (j₀ : Fin k)
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π j₀ u = c₀ + ∑ j ∈ Finset.univ.erase j₀, β j * π j u)
    (l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (a : Fin k → ZMod p) (ha : a j₀ ≠ 0)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i)))‖ ≤
      Real.exp (-Real.pi ^ 2 * (linearFormRank (l j₀) : ℝ) / ((C₀ : ℝ) * (p : ℝ) ^ 2)) := by
  have hC_pos : (0 : ℝ) < C₀ := Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos hcard)
  let B := Real.exp (-(C₀ : ℝ)⁻¹ * Real.pi ^ 2 / (p : ℝ) ^ 2)
  refine (norm_biasUniform_multiAlphabet_linearForm_le_pow π hπ l a ha t B fun g hg ↦ ?_).trans_eq
    (by dsimp only [B]; rw [← Real.exp_nat_mul]; congr 1; field_simp [hC_pos.ne'])
  rw [← expect_charOf_pmfMap_uniform g t]
  exact norm_expect_charOf_le_exp hp (inv_pos.mpr hC_pos) _ (pmf_map_uniform_toReal_le hcard hg) ht

/-- Repaired Proposition (`Equidistribution of multi-alphabet linear forms`, `j₀ = 0`). -/
theorem norm_biasUniform_multiAlphabet_linearForm_le {Sig : Type*} [Fintype Sig] [Nonempty Sig]
    {p n k C₀ : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hC₀ : 1 ≤ C₀) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π ⟨0, hk⟩ u = c₀ + ∑ j ∈ Finset.univ.erase ⟨0, hk⟩, β j * π j u)
    (l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (a : Fin k → ZMod p) (ha : a ⟨0, hk⟩ ≠ 0)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i)))‖ ≤
      Real.exp (-Real.pi ^ 2 * (linearFormRank (l ⟨0, hk⟩) : ℝ) / ((C₀ : ℝ) * (p : ℝ) ^ 2)) :=
  norm_biasUniform_multiAlphabet_linearForm_le_at hp hC₀ hcard π ⟨0, hk⟩ hπ l a ha ht

/-- All-primes corollary of `norm_biasUniform_multiAlphabet_linearForm_le_at` for $p \ge 2$. -/
theorem norm_biasUniform_multiAlphabet_linearForm_le_allPrimes_at {Sig : Type*} [Fintype Sig]
    [Nonempty Sig] {p n k C₀ : ℕ} [Fact p.Prime] (hC₀ : 1 ≤ C₀) (hcard : Fintype.card Sig ≤ C₀)
    (π : Fin k → Sig → ZMod p) (j₀ : Fin k)
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π j₀ u = c₀ + ∑ j ∈ Finset.univ.erase j₀, β j * π j u)
    (l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (a : Fin k → ZMod p) (ha : a j₀ ≠ 0)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i)))‖ ≤
      Real.exp (-Real.pi ^ 2 * (linearFormRank (l j₀) : ℝ) / (2 * (C₀ : ℝ) * (p : ℝ) ^ 2)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · let B := Real.exp (-Real.pi ^ 2 / (2 * (C₀ : ℝ) * (2 : ℝ) ^ 2))
    refine (norm_biasUniform_multiAlphabet_linearForm_le_pow π hπ l a ha t B fun g hg ↦
      ?_).trans_eq (by dsimp only [B]; rw [← Real.exp_nat_mul]; congr 1; ring)
    have htwo : 2 ≤ Fintype.card Sig := by
      let u₀ : Sig := Classical.arbitrary Sig
      obtain ⟨u₁, hu₁⟩ : ∃ u₁ : Sig, g u₁ ≠ g u₀ := by
        by_contra h; push Not at h; exact hg ⟨g u₀, h⟩
      exact Fintype.one_lt_card_iff.mpr ⟨u₀, u₁, fun h ↦ hu₁ (h ▸ rfl)⟩
    have hc2 : (C₀ : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
      exact_mod_cast htwo.trans hcard
    have hstep := norm_expect_charOf_le_of_two (by positivity) hc2 (PMF.map g (pmfUniform Sig))
      (pmf_map_uniform_toReal_le hcard hg) ht
    rw [expect_charOf_pmfMap_uniform] at hstep
    have hpi16 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hC_pos : (0 : ℝ) < C₀ := Nat.cast_pos.mpr (by omega)
    refine hstep.trans ((by linarith [Real.add_one_le_exp (-2 * (C₀ : ℝ)⁻¹)] :
      1 - 2 * (C₀ : ℝ)⁻¹ ≤ Real.exp (-2 * (C₀ : ℝ)⁻¹)).trans (Real.exp_le_exp.mpr ?_))
    rw [neg_div, le_neg, show -(-2 * (C₀ : ℝ)⁻¹) = 2 / (C₀ : ℝ) by ring,
      div_le_div_iff₀ (by positivity) hC_pos]; nlinarith
  · refine (norm_biasUniform_multiAlphabet_linearForm_le_at hp3 hC₀ hcard π j₀ hπ l a ha
      ht).trans (Real.exp_le_exp.mpr ?_)
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- All-primes corollary of `norm_biasUniform_multiAlphabet_linearForm_le` at index `0`. -/
theorem norm_biasUniform_multiAlphabet_linearForm_le_allPrimes {Sig : Type*} [Fintype Sig]
    [Nonempty Sig] {p n k C₀ : ℕ} [Fact p.Prime] (hC₀ : 1 ≤ C₀) (hk : 1 ≤ k)
    (hcard : Fintype.card Sig ≤ C₀) (π : Fin k → Sig → ZMod p)
    (hπ : ¬ ∃ (c₀ : ZMod p) (β : Fin k → ZMod p),
      ∀ u : Sig, π ⟨0, hk⟩ u = c₀ + ∑ j ∈ Finset.univ.erase ⟨0, hk⟩, β j * π j u)
    (l : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (a : Fin k → ZMod p) (ha : a ⟨0, hk⟩ ≠ 0)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasUniform t (fun x : Fin n → Sig ↦ ∑ j : Fin k, a j * l j (fun i ↦ π j (x i)))‖ ≤
      Real.exp (-Real.pi ^ 2 * (linearFormRank (l ⟨0, hk⟩) : ℝ) /
        (2 * (C₀ : ℝ) * (p : ℝ) ^ 2)) :=
  norm_biasUniform_multiAlphabet_linearForm_le_allPrimes_at hC₀ hcard π ⟨0, hk⟩ hπ l a ha ht

private lemma norm_biasSet_const_add_eq {p n : ℕ} [NeZero p] (t : ZMod p) (S : Finset (ZMod p))
    (c₀ : ZMod p) (g : (Fin n → ZMod p) → ZMod p) :
    ‖biasSet t S (fun x ↦ c₀ + g x)‖ = ‖biasSet t S g‖ := by
  rw [biasSet_def, biasSet_def, show (∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      charOf p t (c₀ + g x)) = charOf p t c₀ * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      charOf p t (g x) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ AddChar.map_add_eq_mul _ _ _,
    norm_mul, norm_mul, norm_charOf, one_mul, ← norm_mul]

/-- Remark (`Low bias for polynomials without products of two variables`): for prime $p \ge 3$,
$1 \le d \le p - 1$, $S \subseteq \mathbb{F}_p$ with $|S| \ge d + 1$, and
$P(x) = \sum_{i, j \le d} c_{ij} x_i^j$, $|\mathrm{bias}_{t, S}(P)| \le
\exp(-\pi^2 |\{i : c_{id} \ne 0\}| / p^3)$. -/
theorem norm_biasSet_singleVar_sum_le {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hd1 : 1 ≤ d)
    (_hdp : d ≤ p - 1) {S : Finset (ZMod p)} (hS : d + 1 ≤ S.card)
    (c : Fin n → Fin (d + 1) → ZMod p) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P = ∑ i : Fin n, ∑ j : Fin (d + 1), MvPolynomial.C (c i j) * MvPolynomial.X i ^ j.1)
    {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      Real.exp (-Real.pi ^ 2 *
        ((Finset.univ.filter (fun i : Fin n ↦ c i ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).card : ℝ) /
          (p : ℝ) ^ 3) := by
  classical
  have _ : Nonempty ↥S := (Finset.card_pos.mp (by omega)).coe_sort
  let powMap : Fin d → ↥S → ZMod p := fun r u ↦ u.1 ^ (r.1 + 1)
  let l : Fin d → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun r ↦
    { toFun := fun v ↦ ∑ i : Fin n, c i r.succ * v i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  let j₀ : Fin d := ⟨d - 1, by omega⟩
  rw [show (fun x : Fin n → ZMod p ↦ MvPolynomial.eval x P) =
      fun x ↦ (∑ i : Fin n, c i 0) + ∑ r : Fin d, l r (fun i ↦ x i ^ (r.1 + 1)) by
    ext x; rw [hP, map_sum]; simp_rw [map_sum, map_mul, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_X, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    rw [Finset.sum_add_distrib, Finset.sum_comm]; rfl, norm_biasSet_const_add_eq]
  let e : (Fin n → ↥S) ≃ {x : Fin n → ZMod p // x ∈ Fintype.piFinset (fun _ : Fin n ↦ S)} :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, Fintype.mem_piFinset.mpr fun i ↦ (x i).2⟩
      invFun := fun x i ↦ ⟨x.1 i, Fintype.mem_piFinset.mp x.2 i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [show biasSet t S (fun x ↦ ∑ r : Fin d, l r (fun i ↦ x i ^ (r.1 + 1))) = biasUniform t
      (fun x : Fin n → ↥S ↦ ∑ r : Fin d, (1 : ZMod p) * l r (fun i ↦ powMap r (x i))) by
    rw [biasSet_def, biasUniform_def, ← Finset.sum_coe_sort (Fintype.piFinset (fun _ : Fin n ↦ S)),
      ← e.sum_comp, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; simp [powMap, e]]
  have hcard : Fintype.card ↥S ≤ p :=
    (Fintype.card_coe S).trans_le (S.card_le_univ.trans_eq (ZMod.card p))
  have hpow : ¬ ∃ (w : ZMod p) (β : Fin d → ZMod p),
      ∀ u : ↥S, powMap j₀ u = w + ∑ r ∈ Finset.univ.erase j₀, β r * powMap r u := by
    rintro ⟨w, β, hβ⟩
    let R := Polynomial.C w +
      ∑ r ∈ Finset.univ.erase j₀, Polynomial.C (β r) * Polynomial.X ^ (r.1 + 1)
    have hlow_deg : R.natDegree < d := (Polynomial.natDegree_add_le _ _).trans_lt <| max_lt
      (by simpa using (by omega : 0 < d))
      ((Polynomial.natDegree_sum_le_of_forall_le _ _ (n := d - 1) fun r hr ↦
        (Polynomial.natDegree_C_mul_X_pow_le (β r) (r.1 + 1)).trans (by
          have h1 : r.1 ≠ d - 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          have h2 := r.isLt; omega)).trans_lt (by omega))
    have hQ_deg : (Polynomial.X ^ d - R : Polynomial (ZMod p)).natDegree = d := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hlow_deg]
    have hQ_ne : (Polynomial.X ^ d - R : Polynomial (ZMod p)) ≠ 0 :=
      fun h ↦ by simp [h] at hQ_deg; omega
    have hroots : S ⊆ (Polynomial.X ^ d - R : Polynomial (ZMod p)).roots.toFinset := fun s hs ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      have hu := hβ ⟨s, hs⟩; simp only [powMap, j₀, Nat.sub_add_cancel hd1] at hu
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero,
        ← Polynomial.coe_evalRingHom, map_add, map_sum]
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X] using hu
    have := (Finset.card_le_card hroots).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hQ_deg)); omega
  have hrk : linearFormRank (l j₀) =
      (Finset.univ.filter (fun i : Fin n ↦ c i ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).card := by
    rw [linearFormRank_def]; congr 1; ext i
    have hsum : ∑ k : Fin n, c k j₀.succ * (Pi.single i (1 : ZMod p) : Fin n → ZMod p) k =
        c i j₀.succ := (Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ i)).elim)).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, l, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum, show j₀.succ = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by simp [j₀]; omega)]
  exact (norm_biasUniform_multiAlphabet_linearForm_le_at hp (by omega) hcard powMap j₀ hpow l
    (fun _ ↦ 1) one_ne_zero ht).trans_eq (by rw [hrk]; congr 1; ring)

/-- Rank-form Remark (`Low bias for polynomials without products of two variables`): when
`P.totalDegree = d`, the exponent numerator is bounded below by `(polyRank P : ℝ) - 1`. -/
theorem norm_biasSet_singleVar_polyRank_le {p n d : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hd1 : 1 ≤ d)
    (hdp : d ≤ p - 1) {S : Finset (ZMod p)} (hS : d + 1 ≤ S.card)
    (c : Fin n → Fin (d + 1) → ZMod p) {P : MvPolynomial (Fin n) (ZMod p)}
    (hP : P = ∑ i : Fin n, ∑ j : Fin (d + 1), MvPolynomial.C (c i j) * MvPolynomial.X i ^ j.1)
    (hdeg : P.totalDegree = d) {t : ZMod p} (ht : t ≠ 0) :
    ‖biasSet t S (fun x ↦ MvPolynomial.eval x P)‖ ≤
      Real.exp (-Real.pi ^ 2 * ((polyRank P : ℝ) - 1) / (p : ℝ) ^ 3) := by
  classical
  have hrank : polyRank P ≤
      (Finset.univ.filter (fun i : Fin n ↦ c i ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).card + 1 := by
    rw [polyRank_def, hdeg]; rcases eq_or_lt_of_le hd1 with rfl | hd2
    · rw [polyRankDeg_one_eq_card_support hdeg.le]
      refine le_trans (Finset.card_le_card fun i hi ↦ ?_) (Nat.le_succ _)
      have hcoeff : P.coeff (Finsupp.single i 1) = c i ⟨1, by omega⟩ := by
        rw [hP, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [MvPolynomial.coeff_sum,
            Finset.sum_eq_single_of_mem (⟨1, by omega⟩ : Fin 2) (Finset.mem_univ _)]
          · simp [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
          · intro j _ hj; rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.coeff_monomial]
            exact mul_eq_zero.mpr (Or.inr (ite_eq_right_iff.mpr fun h1 ↦ False.elim <| hj <|
              Fin.ext (by simpa using congrArg (fun f : Fin n →₀ ℕ ↦ f i) h1)))
        · intro i' _ hi'; rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
          refine mul_eq_zero.mpr (Or.inr (ite_eq_right_iff.mpr fun h1 ↦ False.elim ?_))
          have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h1; simp [Ne.symm hi'] at this
      simpa [hcoeff] using hi
    · let Ptop := ∑ i : Fin n, MvPolynomial.C (c i ⟨d, Nat.lt_succ_self d⟩) * MvPolynomial.X i ^ d
      let Plow := ∑ i : Fin n, ∑ j : Fin d, MvPolynomial.C (c i j.castSucc) * MvPolynomial.X i ^ j.1
      have hsplit : P = Ptop + Plow := by
        rw [hP, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_castSucc, add_comm]; rfl
      have hCX_deg (a : ZMod p) (i : Fin n) (m : ℕ) :
          (MvPolynomial.C a * MvPolynomial.X i ^ m : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤
            m := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have htop_deg : Ptop.totalDegree ≤ d :=
        MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ hCX_deg _ i d
      have hlow_deg : Plow.totalDegree < d := (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
          (hCX_deg _ i j.1).trans (Nat.le_sub_one_of_lt j.isLt)).trans_lt
            (Nat.sub_lt (by omega) zero_lt_one)
      let Sidx := Finset.univ.filter (fun i : Fin n ↦ c i ⟨d, Nat.lt_succ_self d⟩ ≠ 0)
      let e : Fin Sidx.card ≃ ↥Sidx := (Fintype.equivFinOfCardEq (Fintype.card_coe Sidx)).symm
      have htop_rk : polyRankDeg d Ptop ≤ Sidx.card := by
        rw [polyRankDeg_le_iff htop_deg, hasPolyRankDegLe_iff_of_two_le hd2]
        let p_f (r : Fin Sidx.card) :=
          MvPolynomial.C (c (e r).1 ⟨d, Nat.lt_succ_self d⟩) * MvPolynomial.X (e r).1
        refine ⟨p_f, fun r ↦ MvPolynomial.X (e r).1 ^ (d - 1),
          fun r ↦ by simpa only [p_f, pow_one] using (hCX_deg _ (e r).1 1).trans_lt hd2,
          fun r ↦ by simp; omega, fun r ↦ (Nat.add_le_add
            (by simpa only [p_f, pow_one] using hCX_deg _ (e r).1 1)
            (by simp : (MvPolynomial.X (e r).1 ^ (d - 1) :
              MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ d - 1)).trans_eq (by omega), ?_⟩
        rw [show Ptop = ∑ i ∈ Sidx, MvPolynomial.C (c i ⟨d, Nat.lt_succ_self d⟩) *
            MvPolynomial.X i ^ d from (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            simp [hi]).symm, ← Finset.sum_coe_sort Sidx, ← e.sum_comp]
        exact Finset.sum_congr rfl fun r _ ↦ by
          dsimp only [p_f]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
      rw [hsplit]
      exact (polyRankDeg_add_le hd2 htop_deg hlow_deg.le).trans
        (Nat.add_le_add htop_rk (polyRankDeg_of_totalDegree_lt hd2 hlow_deg))
  refine (norm_biasSet_singleVar_sum_le hp hd1 hdp hS c hP ht).trans (Real.exp_le_exp.mpr ?_)
  rw [div_le_div_iff_of_pos_right (by positivity), neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by exact_mod_cast hrank))
    (sq_nonneg Real.pi)

end MultiAlphabetLinear

end Papers.arxiv_2209_04932
