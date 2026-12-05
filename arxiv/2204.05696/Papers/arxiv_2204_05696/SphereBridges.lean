module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v1, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerAddition
public import Papers.arxiv_2204_05696.QuadrantStrictPosDef

/-!
# Sphere Domain Bridges, Scaled Gegenbauer Polynomials, and Addition Formula Bridges

Formalizes Section 2.1 (domain-level Schoenberg and Chen--Menegatto--Sun bridges on $\mathbb{S}^d$,
scaled Gegenbauer polynomials $Z_n^\lambda$, the spherical harmonic reproducing kernel addition
formula, and the Gegenbauer addition formula `\label{eq:addtionC}` together with its $\lambda \le
1/2$ threshold counterexamples) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v1`, `main.tex`, lines 284--384), under
standard Lean axioms, together with shared multivariate parity-substitution and harmonic-span
finite-sum helpers used by the unit-ball and hyperbolic-surface addition formulas.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `isPosDefOnDomain_sphere_iff`, `isPosDefOnDomain_sphere_iff_exists_hasSum`,
  `isPosDefOnDistDomain_sphere_iff`, `isStrictlyPosDefOnDomain_sphere_iff`,
  `isStrictlyPosDefOnDistDomain_sphere_iff`,
  `fourierGegenbauer_unnormalized_typo_counterexample`.
* `scaledGegenbauerPoly`, `scaledGegenbauerPoly_def`, `eval_scaledGegenbauerPoly`,
  `scaledGegenbauerPoly_zero`, `scaledGegenbauerPoly_comp_neg_X`,
  `scaledGegenbauerPoly_eval_neg`, `natDegree_scaledGegenbauerPoly_le`.
* `zonalHarmonic_eq_eval_scaledGegenbauerPoly`,
  `isReproducingKernelOn_scaledGegenbauerPoly_sphere`,
  `gegenbauerPoly_addition_sphere`, `gegenbauerAdditionCoeff_sphere_pos`,
  `gegenbauer_addition_pos_lam_counterexample`,
  `exists_mvPolynomial_even_last_subst`, `sphereEval_mem_le_exists_sum`,
  `continuous_mvPolynomial_eval_pi`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v1`), Section 2.1
  (`\label{eq:FourierGegen}`, `\label{thm:PDF-Sphere}`, `\label{eq:series-f}`,
  `\label{thm:SPDF-Sphere}`, `\label{eq:additionS}`, `\label{eq:Zn}`, `\label{eq:addtionC}`,
  lines 284--384): `isPosDefOnDomain_sphere_iff`, `isPosDefOnDomain_sphere_iff_exists_hasSum`,
  `isPosDefOnDistDomain_sphere_iff`, `isStrictlyPosDefOnDomain_sphere_iff`,
  `isStrictlyPosDefOnDistDomain_sphere_iff`, `scaledGegenbauerPoly`,
  `zonalHarmonic_eq_eval_scaledGegenbauerPoly`,
  `isReproducingKernelOn_scaledGegenbauerPoly_sphere`, `gegenbauerPoly_addition_sphere`,
  `gegenbauerAdditionCoeff_sphere_pos`.

## Formalization notes

* **Equation `\label{eq:FourierGegen}` (`arXiv:2204.05696v1`, `main.tex`, lines 294 & 302)**:
  $c_\lambda = \Gamma(\lambda + 1/2)\Gamma(1/2)/\Gamma(\lambda)$ is reciprocal to the unit-integral
  normalization $\Gamma(\lambda + 1)/(\Gamma(\lambda + 1/2)\Gamma(1/2))$, and line 302 writes
  $[h_n^\lambda]^{-1/2}$ instead of $[h_n^\lambda]^{-1}$; witnessed at $\lambda = 1/2, f = 1, n = 0$
  by `fourierGegenbauer_unnormalized_typo_counterexample`.
* **Equation `\label{eq:addtionC}` (`arXiv:2204.05696v1`, `main.tex`, lines 375--383 & 577--580)**:
  stated for $\lambda > 0$ (and invoked at line 577 for $d \ge 2$, which includes $\lambda = 1/2$ at
  $d = 2$), whereas under $C_k^\mu(1) = (2\mu)_k / k!$ the identity requires $\lambda > 1/2$
  ($d \ge 3$): at $\lambda = 1/2$, $C_k^0 = 0$ for $k \ge 1$ refutes `\label{eq:addtionC}` for every
  choice of coefficients, and at $\lambda = 1/4 \in (0, 1/2)$, $b_{1,1}^{1/4} = -1 < 0$; witnessed
  by `gegenbauer_addition_pos_lam_counterexample` and repaired for $\lambda > 1/2$ ($d \ge 3$) by
  `gegenbauerPoly_addition_sphere` and `gegenbauerAdditionCoeff_sphere_pos`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

section SphereSection

open InnerProductSpace Matrix MeasureTheory

private lemma sphere_inner_mem_Icc {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ξ η : sphere (0 : E) 1) : ⟪(ξ : E), (η : E)⟫ ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (ξ : E) (η : E)

/-- **Domain-level Schoenberg characterization on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem isPosDefOnDomain_sphere_iff {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    IsPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧
        ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  rw [isPosDefOnDomain_iff_posSemidef]
  exact and_congr_right fun hf ↦ posSemidef_zonal_sphere_iff hd hf

/-- **Series-expansion characterization of $\Phi(\mathbb{S}^d)$** (`2 ≤ d`). -/
theorem isPosDefOnDomain_sphere_iff_exists_hasSum {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    IsPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧
        Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t)
            (f t) := by
  rw [isPosDefOnDomain_iff_posSemidef]
  constructor
  · rintro ⟨hf, hpsd⟩
    exact ((posSemidef_zonal_sphere_tfae hd hf).out 1 3).mp hpsd
  · rintro ⟨a, ha_nn, hsum, hhas⟩
    have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have habs : Summable (fun n : ℕ ↦
        |a n| * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1) :=
      hsum.congr fun n ↦ by rw [abs_of_nonneg (ha_nn n)]
    have hf : ContinuousOn f (Icc (-1 : ℝ) 1) :=
      (Polynomial.tendstoUniformlyOn_gegenbauer_series hlam habs).2.1.congr
        fun t ht ↦ (hhas t ht).tsum_eq.symm
    have hex : ∃ b : ℕ → ℝ, (∀ n : ℕ, 0 ≤ b n) ∧
        Summable (fun n : ℕ ↦ b n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          HasSum (fun n : ℕ ↦ b n * (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval t)
            (f t) := ⟨a, ha_nn, hsum, hhas⟩
    exact ⟨hf, ((posSemidef_zonal_sphere_tfae hd hf).out 3 1).mp hex⟩

/-- **Geodesic-distance Schoenberg characterization on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem isPosDefOnDistDomain_sphere_iff {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    IsPosDefOnDistDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          Real.arccos
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧
        ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n := by
  rw [isPosDefOnDistDomain_arccos_iff (fun ξ η ↦ sphere_inner_mem_Icc ξ η)]
  exact isPosDefOnDomain_sphere_iff hd f

/-- **Domain-level Chen--Menegatto--Sun characterization on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem isStrictlyPosDefOnDomain_sphere_iff {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧
        (∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) ∧
        {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_iff_isStrictlyPosDef]
  exact and_congr_right fun hf ↦ isStrictlyPosDef_zonal_sphere_iff hd hf

/-- **Geodesic-distance Chen--Menegatto--Sun characterization on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem isStrictlyPosDefOnDistDomain_sphere_iff {d : ℕ} (hd : 2 ≤ d) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDistDomain
        (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          Real.arccos
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) f ↔
      ContinuousOn f (Icc (-1 : ℝ) 1) ∧
        (∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n) ∧
        {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff (((d : ℝ) - 1) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDistDomain_arccos_iff (fun ξ η ↦ sphere_inner_mem_Icc ξ η)]
  exact isStrictlyPosDefOnDomain_sphere_iff hd f

end SphereSection

section ScaledGegenbauerSection

open Polynomial

/-- **Counterexample to the unnormalized Fourier--Gegenbauer prefactor**. -/
theorem fourierGegenbauer_unnormalized_typo_counterexample :
    ((1 : ℝ) / 1) ^ (-(1 / 2 : ℝ)) * (Real.Gamma 1 * Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 ∧
      gegenbauerCoeff (1 / 2) (fun _ ↦ 1) 0 = 1 ∧
      ((1 : ℝ) / 1) ^ (-(1 / 2 : ℝ)) * (Real.Gamma 1 * Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) ≠ gegenbauerCoeff (1 / 2) (fun _ ↦ 1) 0 := by
  have hint : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
    rw [integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
  have hval : ((1 : ℝ) / 1) ^ (-(1 / 2 : ℝ)) *
      (Real.Gamma 1 * Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) *
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
    rw [div_one, Real.one_rpow, one_mul, Real.Gamma_one, one_mul,
      div_self (Real.Gamma_pos_of_pos (by norm_num)).ne', one_mul, hint]
  have hcoeff : gegenbauerCoeff (1 / 2) (fun _ ↦ 1) 0 = 1 := by
    have h0 : (fun _ : ℝ ↦ (1 : ℝ)) = fun t ↦ (gegenbauerPoly ℝ (1 / 2) 0).eval t := by
      ext; simp only [gegenbauerPoly_zero, eval_one]
    rw [h0, gegenbauerCoeff_gegenbauerPoly (by norm_num), ite_eq_left rfl]
  exact ⟨hval, hcoeff, by rw [hval, hcoeff]; norm_num⟩

/-- The scaled Gegenbauer polynomial $Z_n^\lambda(X) = \frac{n + \lambda}{\lambda} C_n^\lambda(X)$.
-/
def scaledGegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) : K[X] :=
  Polynomial.C (((n : K) + lam) / lam) * Polynomial.gegenbauerPoly K lam n

theorem scaledGegenbauerPoly_def (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    scaledGegenbauerPoly K lam n =
      Polynomial.C (((n : K) + lam) / lam) * Polynomial.gegenbauerPoly K lam n := by rfl

@[simp, grind =]
theorem eval_scaledGegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) (x : K) :
    (scaledGegenbauerPoly K lam n).eval x =
      ((n : K) + lam) / lam * (gegenbauerPoly K lam n).eval x := by
  rw [scaledGegenbauerPoly_def, eval_mul, eval_C]

@[simp]
theorem scaledGegenbauerPoly_zero (K : Type*) [Field K] [CharZero K] {lam : K} (hlam : lam ≠ 0) :
    scaledGegenbauerPoly K lam 0 = 1 := by
  rw [scaledGegenbauerPoly_def, Nat.cast_zero, zero_add, div_self hlam, map_one,
    gegenbauerPoly_zero, mul_one]

theorem scaledGegenbauerPoly_comp_neg_X (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (scaledGegenbauerPoly K lam n).comp (-X) = (-1 : K) ^ n • scaledGegenbauerPoly K lam n := by
  rw [scaledGegenbauerPoly_def, mul_comp, C_comp, gegenbauerPoly_comp_neg_X, mul_smul_comm]

theorem scaledGegenbauerPoly_eval_neg (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ)
    (x : K) :
    (scaledGegenbauerPoly K lam n).eval (-x) =
      (-1 : K) ^ n * (scaledGegenbauerPoly K lam n).eval x := by
  rw [eval_scaledGegenbauerPoly, eval_scaledGegenbauerPoly, gegenbauerPoly_eval_neg]; ring

theorem natDegree_scaledGegenbauerPoly_le (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (scaledGegenbauerPoly K lam n).natDegree ≤ n :=
  natDegree_C_mul_le _ _ |>.trans (natDegree_gegenbauerPoly_le K lam n)

end ScaledGegenbauerSection

section SphericalHarmonicSection

open MvPolynomial InnerProductSpace MeasureTheory

/-- **Addition-formula evaluation identity on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem zonalHarmonic_eq_eval_scaledGegenbauerPoly {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (zonalHarmonic n ξ : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) η =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [zonalHarmonic_fin_succ_apply hd n ξ η, eval_scaledGegenbauerPoly]
  congr 1
  field_simp [hd1]; ring

/-- **Spherical harmonic reproducing kernel addition formula on $\mathbb{S}^d$** (`2 ≤ d`). -/
theorem isReproducingKernelOn_scaledGegenbauerPoly_sphere {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsReproducingKernelOn
      ((sphericalHarmonicSubmodule (Fin (d + 1)) n).map (ContinuousMap.coeFnLinearMap ℝ))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), (η : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  rw [isReproducingKernelOn_def]
  refine ⟨fun ξ η ↦ by rw [real_inner_comm (ξ : E) (η : E)], fun η ↦ ?_, fun Q hQ ξ ↦ ?_,
    fun Q hQ ξ ↦ ?_⟩
  · refine ⟨zonalHarmonic n η, (zonalHarmonic n η).2, ?_⟩
    ext ξ
    exact (zonalHarmonic_eq_eval_scaledGegenbauerPoly hd n η ξ).trans
      (by rw [real_inner_comm (η : E) (ξ : E)])
  · rcases hQ with ⟨Y, _, rfl⟩
    have hcont : Continuous (fun η : S ↦
        (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval ⟪(ξ : E), (η : E)⟫ *
          (ContinuousMap.coeFnLinearMap ℝ) Y η) :=
      ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).continuous.comp
        (continuous_const.inner continuous_subtype_val)).mul Y.continuous
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · rcases hQ with ⟨Y, hY, rfl⟩
    change ∫ η : S, (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        ⟪(ξ : E), (η : E)⟫ * Y η ∂TauCeti.Probability.uniformSphereMeasure E = Y ξ
    simp_rw [← zonalHarmonic_eq_eval_scaledGegenbauerPoly hd n ξ]
    exact integral_zonalHarmonic_mul n ξ ⟨Y, hY⟩

/-- Shared multivariate parity-substitution helper used on both $\mathbb{B}^d$ and
${}_\varrho\mathbb{X}_0^{d+1}$. -/
theorem exists_mvPolynomial_even_last_subst (d m : ℕ) (S : MvPolynomial (Fin d) ℝ)
    (hS : S.totalDegree ≤ 2) (p : MvPolynomial (Fin (d + 1)) ℝ) (hp : p.totalDegree ≤ m) :
    ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ m ∧
      ∀ (x : Fin d → ℝ) (z : ℝ), z ^ 2 = eval x S →
        (eval (Fin.snoc x z) p + eval (Fin.snoc x (-z)) p) / 2 = eval x q := by
  classical
  let q : MvPolynomial (Fin d) ℝ := ∑ s ∈ p.support,
    if Even (s (Fin.last d)) then
      C (p.coeff s) * (∏ i : Fin d, X i ^ s (Fin.castSucc i)) * S ^ (s (Fin.last d) / 2)
    else 0
  refine ⟨q, (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_), fun x z hz ↦ ?_⟩
  · by_cases hev : Even (s (Fin.last d))
    · rw [ite_eq_left hev]
      have hs_le : (∑ i : Fin (d + 1), s i) ≤ m := by
        have h1 : s.sum (fun _ e ↦ e) ≤ p.totalDegree := le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
        exact h1.trans hp
      rw [Fin.sum_univ_castSucc] at hs_le
      have hprod_deg :
          (∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ) ^ s (Fin.castSucc i)).totalDegree ≤
            ∑ i : Fin d, s (Fin.castSucc i) :=
        (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
          (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))
      have hpow_deg : (S ^ (s (Fin.last d) / 2)).totalDegree ≤ s (Fin.last d) :=
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hS).trans (by omega))
      have hmul1 := totalDegree_mul (C (p.coeff s))
        (∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ) ^ s (Fin.castSucc i))
      have hmul2 := totalDegree_mul
        (C (p.coeff s) * ∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ) ^ s (Fin.castSucc i))
        (S ^ (s (Fin.last d) / 2))
      rw [totalDegree_C, zero_add] at hmul1
      omega
    · rw [ite_eq_right hev, totalDegree_zero]; exact Nat.zero_le _
  · rw [eval_eq', eval_eq', ← Finset.sum_add_distrib, Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rcases Nat.even_or_odd (s (Fin.last d)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hev : Even (s (Fin.last d)) := ⟨k, hk⟩
      rw [ite_eq_left hev]
      simp only [map_mul, map_pow, eval_C, map_prod, eval_X, ← hz, hk, show k + k = 2 * k by omega,
        Nat.mul_div_right _ two_pos, pow_mul, neg_sq]
      ring
    · have hnot : ¬ Even (s (Fin.last d)) := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
      rw [ite_eq_right hnot, map_zero, hk, pow_add, pow_one, pow_add, pow_one]
      have hneg : (-z) ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
      rw [hneg]; ring

private lemma sphereEval_mem_biSup_exists_sum {D : ℕ} :
    ∀ {m : ℕ} {z : C(sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1, ℝ)},
      z ∈ (⨆ k < m, sphericalHarmonicSubmodule (Fin (D + 1)) k) →
        ∃ Y : ℕ → C(sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1, ℝ),
          (∀ k < m, Y k ∈ sphericalHarmonicSubmodule (Fin (D + 1)) k) ∧
          z = ∑ k ∈ Finset.range m, Y k
  | 0, z, hz => by
    simp only [Nat.not_lt_zero, iSup_false, iSup_bot, Submodule.mem_bot] at hz
    exact ⟨0, fun _ hk ↦ by omega, by simp [hz]⟩
  | m + 1, z, hz => by
    let U := fun k ↦ sphericalHarmonicSubmodule (Fin (D + 1)) k
    have hsup : (⨆ k < m + 1, U k) = U m ⊔ (⨆ k < m, U k) := le_antisymm
      (iSup₂_le fun k hk ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hkm
        · exact le_sup_left
        · exact (le_iSup₂ (f := fun k (_ : k < m) ↦ U k) k hkm).trans le_sup_right)
      (sup_le (le_iSup₂_of_le m (Nat.lt_succ_self m) le_rfl)
        (iSup₂_mono' fun k hk ↦ ⟨k, Nat.lt_succ_of_lt hk, le_rfl⟩))
    rw [hsup, Submodule.mem_sup] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    obtain ⟨Y, hY, rfl⟩ := sphereEval_mem_biSup_exists_sum hv
    refine ⟨fun k ↦ if k = m then u else Y k, fun k hk ↦ ?_, ?_⟩
    · by_cases hkm : k = m
      · subst hkm; simpa using hu
      · simp [hkm, hY k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm)]
    · rw [Finset.sum_range_succ, ite_eq_left rfl, add_comm u]
      exact congrArg (· + u)
        (Finset.sum_congr rfl fun k hk ↦ (ite_eq_right (Finset.mem_range.mp hk).ne).symm)

/-- Finite-sum decomposition of a continuous function in the spherical-harmonic span up to
degree `n`. -/
theorem sphereEval_mem_le_exists_sum {D n : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1, ℝ)}
    (hf : f ∈ ⨆ (k : ℕ) (_ : k ≤ n), sphericalHarmonicSubmodule (Fin (D + 1)) k) :
    ∃ Y : ℕ → C(sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1, ℝ),
      (∀ k ≤ n, Y k ∈ sphericalHarmonicSubmodule (Fin (D + 1)) k) ∧
      f = ∑ k ∈ Finset.range (n + 1), Y k := by
  have hle : (⨆ (k : ℕ) (_ : k ≤ n), sphericalHarmonicSubmodule (Fin (D + 1)) k) ≤
      ⨆ (k : ℕ) (_ : k < n + 1), sphericalHarmonicSubmodule (Fin (D + 1)) k :=
    iSup₂_mono' fun k hk ↦ ⟨k, Nat.lt_succ_of_le hk, le_rfl⟩
  obtain ⟨Y, hY, hsum⟩ := sphereEval_mem_biSup_exists_sum (hle hf)
  exact ⟨Y, fun k hk ↦ hY k (Nat.lt_succ_of_le hk), hsum⟩

/-- Continuity of real multivariate polynomial evaluation on `Fin N → ℝ`. -/
theorem continuous_mvPolynomial_eval_pi {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Continuous (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const (y := a)
  | add p q hp hq =>
      simpa only [map_add] using show Continuous (fun x ↦ MvPolynomial.eval x p +
        MvPolynomial.eval x q) from hp.add hq
  | mul_X p i hp =>
      simpa only [map_mul, MvPolynomial.eval_X] using
        show Continuous (fun x ↦ MvPolynomial.eval x p * x i) from hp.mul (continuous_apply i)

end SphericalHarmonicSection

section GegenbauerAdditionBridge

/-- Positivity of the Gegenbauer addition coefficients $b_{k,n}^{(d-1)/2}$ for `3 ≤ d`
($\lambda = (d - 1)/2 > 1/2$) and `k ≤ n`. -/
theorem gegenbauerAdditionCoeff_sphere_pos {d : ℕ} (hd : 3 ≤ d) {n k : ℕ} (hkn : k ≤ n) :
    0 < Polynomial.gegenbauerAdditionCoeff (((d : ℝ) - 1) / 2) n k := by
  have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact Polynomial.gegenbauerAdditionCoeff_pos (by linarith) hkn

/-- Spherical-parameter Gegenbauer addition theorem on $\mathbb{S}^d$ for `3 ≤ d`
($\lambda = (d - 1)/2 > 1/2$): expands $C_n^{(d-1)/2}(\cos\theta\cos\phi + u\sin\theta\sin\phi)$ in
the lower-dimensional basis $C_k^{(d-2)/2}(u)$. -/
theorem gegenbauerPoly_addition_sphere {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (θ phi u : ℝ) :
    (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.gegenbauerAdditionCoeff (((d : ℝ) - 1) / 2) n k *
          Polynomial.gegenbauerAssocTrig (((d : ℝ) - 1) / 2) n k θ *
          Polynomial.gegenbauerAssocTrig (((d : ℝ) - 1) / 2) n k phi *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) k).eval u := by
  have hd_cast : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 1 / 2 < ((d : ℝ) - 1) / 2 := by linarith
  have hsub : ((d : ℝ) - 1) / 2 - 1 / 2 = ((d : ℝ) - 2) / 2 := by ring
  simpa only [hsub] using Polynomial.gegenbauerPoly_eval_cos_mul_cos_add hlam n θ phi u

/-- Counterexample to the unguarded $\lambda > 0$ ($d \ge 2$) domain of the Gegenbauer addition
formula under classical normalization $C_k^\mu(1) = (2\mu)_k / k!$:
1. At $\lambda = 1 / 2 > 0$ ($d = 2$), no coefficient sequence $(b_k)$ satisfies the $n = 1$
   addition expansion because $C_1^0 = 0$;
2. At $\lambda = 1 / 4 > 0$, $b_{1,1}^{1/4} = -1 < 0$. -/
theorem gegenbauer_addition_pos_lam_counterexample :
    ((0 : ℝ) < 1 / 2 ∧
      ¬ ∃ b : ℕ → ℝ, ∀ θ phi u : ℝ,
        (Polynomial.gegenbauerPoly ℝ (1 / 2) 1).eval
            (Real.cos θ * Real.cos phi + u * Real.sin θ * Real.sin phi) =
          ∑ k ∈ Finset.range 2,
            b k * Polynomial.gegenbauerAssocTrig (1 / 2) 1 k θ *
              Polynomial.gegenbauerAssocTrig (1 / 2) 1 k phi *
              (Polynomial.gegenbauerPoly ℝ (1 / 2 - 1 / 2) k).eval u) ∧
    ((0 : ℝ) < 1 / 4 ∧ Polynomial.gegenbauerAdditionCoeff (1 / 4) 1 1 < 0) :=
  ⟨⟨by norm_num, Polynomial.not_exists_gegenbauer_addition_at_half⟩,
    ⟨by norm_num, by rw [Polynomial.gegenbauerAdditionCoeff_quarter_one_one_neg]; norm_num⟩⟩

end GegenbauerAdditionBridge

end Papers.arxiv_2204_05696

end

