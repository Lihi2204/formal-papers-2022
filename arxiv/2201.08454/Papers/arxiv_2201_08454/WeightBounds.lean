module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concetta Laurita, "An error estimate for
   the Gauss-Jacobi-Lobatto quadrature rule", arXiv:2201.08454,
   https://arxiv.org/abs/2201.08454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.WeightBounds
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.ZeroWeightBounds
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiLobatto

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quadrature Setup, Jacobi Asymptotics, and Gauss–Jacobi–Lobatto Node–Weight Relations

Formalizes the Gauss–Jacobi–Lobatto quadrature setup and uniform-norm error bound (Section 1),
the classical Jacobi and Gauss–Jacobi preliminary identities and asymptotic bounds (Section 2.2),
and the Gauss–Jacobi–Lobatto node–weight equivalence and comparison relations (Section 3,
Lemma 3.1) of Concetta Laurita, *"An error estimate for the Gauss-Jacobi-Lobatto quadrature
rule"*, `arXiv:2201.08454v1` (`Laurita.tex`), proved under standard
Lean axioms.

## Main declarations

* **Quadrature rule and uniform-norm error bound**:
  `lobatto_quadrature_decomposition`, `lobatto_exactness`, `lobatto_exactness_integral`,
  `bestUniformError_eq_sInf_Icc`, `lobatto_uniform_error_estimate`.
* **Jacobi and Gauss–Jacobi preliminary bounds and identities**:
  `gauss_jacobi_node_spacing`, `gauss_jacobi_christoffel_bounds`,
  `orthonormal_jacobi_leadingCoeff_pos`, `orthonormal_jacobi_leadingCoeff_ratio_bounds`,
  `nevai_jacobi_zero_identity`, `orthonormal_jacobi_endpoint_bounds_repaired`,
  `orthonormal_jacobi_near_one_bounds_repaired`,
  `orthonormal_jacobi_near_neg_one_bounds_repaired`.
* **Gauss–Jacobi–Lobatto mesh spacings, weight integrals, and node–weight bounds**:
  `lobattoDelta`, `lobattoDelta_def`, `lobattoDelta_apply`, `lobattoDelta_pos`,
  `lobatto_weight_zero_alt_integral`, `lobatto_weight_interior_alt_integral`,
  `lobatto_weight_interior_eq_christoffel_div`, `lobatto_weight_last_alt_integral`,
  `lobatto_weight_zero_orthogonality_identity`, `lobatto_weight_zero_sq_integral`,
  `lobatto_first_christoffel_bounds`, `lobatto_weight_zero_asymptotics`,
  `lobatto_delta_zero_mul_weight_bounds`, `lobatto_weight_zero_bounds_delta_mul_weight`,
  `lobatto_weight_zero_le_delta_mul_weight`, `lobatto_weight_interior_bounds_delta_mul_weight`,
  `lobatto_delta_last_mul_weight_bounds`, `lobatto_weight_last_bounds_delta_mul_weight`,
  `lobatto_weight_last_le_delta_mul_weight`, `lobatto_node_weight_relations`.
* **Intended-domain concrete witnesses**:
  `lobatto_one_zero_one_witness`, `lobatto_half_neg_half_two_witness`.

## Source correspondence

* `Laurita.tex`:
  - `\eqref{LobattoRule}` (`Laurita.tex:160`): `lobatto_quadrature_decomposition`.
  - Unnumbered polynomial exactness (`Laurita.tex:164`): `lobatto_exactness`,
    `lobatto_exactness_integral`.
  - Unnumbered uniform-norm error bound (`Laurita.tex:175-179`):
    `bestUniformError_eq_sInf_Icc`, `lobatto_uniform_error_estimate`.
  - Orthonormal leading coefficient positivity (`Laurita.tex:197`):
    `orthonormal_jacobi_leadingCoeff_pos`.
  - `\eqref{Deltaxnk}` (`Laurita.tex:215`): `gauss_jacobi_node_spacing`.
  - `\eqref{lambdaktilde}` (`Laurita.tex:219`): `gauss_jacobi_christoffel_bounds`.
  - `\eqref{gamman}` (`Laurita.tex:223`): `orthonormal_jacobi_leadingCoeff_ratio_bounds`.
  - `\eqref{Nevaiequality}` (`Laurita.tex:227`): `nevai_jacobi_zero_identity`.
  - `\eqref{pnendpoints}` (`Laurita.tex:233`, repaired):
    `orthonormal_jacobi_endpoint_bounds_repaired`.
  - `\eqref{pnendintervals1}` (`Laurita.tex:237`, repaired):
    `orthonormal_jacobi_near_one_bounds_repaired`.
  - `\eqref{pnendintervals2}` (`Laurita.tex:240`, repaired):
    `orthonormal_jacobi_near_neg_one_bounds_repaired`.
  - Lemma 3.1 (, `\eqref{weight1tilde}`–`\eqref{weight3tilde}`,
    `Laurita.tex:244-255`): `lobattoDelta`, `lobatto_weight_zero_le_delta_mul_weight`,
    `lobatto_weight_interior_bounds_delta_mul_weight`,
    `lobatto_weight_last_le_delta_mul_weight`, `lobatto_node_weight_relations`.
  - `\eqref{weight1}`–`\eqref{weight3}` and interior Christoffel identity
    (`Laurita.tex:260-268`): `lobatto_weight_zero_alt_integral`,
    `lobatto_weight_interior_alt_integral`, `lobatto_weight_interior_eq_christoffel_div`,
    `lobatto_weight_last_alt_integral`.
  - Endpoint orthogonality, Christoffel, and asymptotic steps (`Laurita.tex:276-316`,
    `\eqref{lambda1tilde}`, `\eqref{estw01}`): `lobatto_weight_zero_orthogonality_identity`,
    `lobatto_weight_zero_sq_integral`, `lobatto_first_christoffel_bounds`,
    `lobatto_weight_zero_asymptotics`, `lobatto_delta_zero_mul_weight_bounds`,
    `lobatto_weight_zero_bounds_delta_mul_weight`, `lobatto_delta_last_mul_weight_bounds`,
    `lobatto_weight_last_bounds_delta_mul_weight`.

## Formalization Notes

* **Endpoint asymptotic parameter typo in Section 2.2 `(7)`–`(9)`**
  (`\eqref{pnendpoints}`, `\eqref{pnendintervals1}`, `\eqref{pnendintervals2}`,
  `Laurita.tex:233-241`): the compiled text states endpoint and near-endpoint growth of
  `p_n^{γ,δ}` with exponents `α + 1 / 2` and `β + 1 / 2` instead of `γ + 1 / 2` and `δ + 1 / 2`
  (refuted in `ErrataWitnesses.lean` and proved in repaired `(γ, δ)` form here, matching the
  paper's own instantiation `γ = α + 1, δ = β + 1` in Section 3).
* **Singular rational factors in the proof of Lemma 3.1** (`Laurita.tex:284, 308`): the proof
  claims `(t - t_1)^2 / (1 + t) ≤ C` and `(t - t_n)^2 / (1 - t) ≤ C` on `(-1, 1)`, whereas these
  ratios diverge as `t → -1⁺` and `t → 1⁻` (refuted in `ErrataWitnesses.lean`). Both endpoint
  asymptotics `w_0 ≍ n^{-(2β + 2)}` (`\eqref{estw01}`) and `w_{n+1} ≍ n^{-(2α + 2)}` and the
  full statement of Lemma 3.1 (`\eqref{weight1tilde}`–`\eqref{weight3tilde}`) hold
  unconditionally via the closed-form Gamma representations of `w_0` and `w_{n+1}`.

## References

* C. Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  `arXiv:2201.08454v1` (2022).
* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* G. Mastroianni and M. G. Russo, *Weighted Marcinkiewicz inequalities and boundedness of the
  Lagrange operator*, Constr. Approx. **32** (2010), 217–246.
-/

public section
noncomputable section

open Filter MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped BigOperators Finset Nat Real Topology

namespace Papers.arxiv_2201_08454

/-! ### Section 1: Gauss–Jacobi–Lobatto Quadrature Rule and Uniform Error Bound -/

/-- Decomposition of the Jacobi-weighted integral on `[-1, 1]` into the `(n + 2)`-point
Gauss–Jacobi–Lobatto quadrature sum (separating the endpoints `-1` and `1` and the `n` interior
nodes) plus the quadrature remainder `gaussJacobiLobattoError α β n f`. -/
theorem lobatto_quadrature_decomposition (α β : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, jacobiWeight α β t * f t =
      gaussJacobiLobattoWeight α β n 0 * f (-1) +
        (∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          f (gaussJacobiLobattoNode α β n k.castSucc.succ)) +
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) * f 1 +
        gaussJacobiLobattoError α β n f := by
  rw [gaussJacobiLobattoError_def]
  have hsum :
      ∑ j : Fin (n + 2),
          gaussJacobiLobattoWeight α β n j * f (gaussJacobiLobattoNode α β n j) =
        gaussJacobiLobattoWeight α β n 0 * f (-1) +
          (∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
            f (gaussJacobiLobattoNode α β n k.castSucc.succ)) +
          gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) * f 1 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.succ_last, gaussJacobiLobattoNode_zero, gaussJacobiLobattoNode_last, add_assoc]
  linarith

/-- Vanishing of the `(n + 2)`-point Gauss–Jacobi–Lobatto quadrature remainder on every algebraic
polynomial of degree at most `2 * n + 1`. -/
theorem lobatto_exactness {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * n + 1) :
    gaussJacobiLobattoError α β n (fun t ↦ P.eval t) = 0 :=
  gaussJacobiLobattoError_poly_eq_zero hα hβ n hP

/-- Exactness of the `(n + 2)`-point Gauss–Jacobi–Lobatto quadrature rule in integral form on
every algebraic polynomial of degree at most `2 * n + 1`. -/
theorem lobatto_exactness_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * n + 1) :
    ∫ t in (-1 : ℝ)..1, jacobiWeight α β t * P.eval t =
      gaussJacobiLobattoWeight α β n 0 * P.eval (-1) +
        (∑ k : Fin n, gaussJacobiLobattoWeight α β n k.castSucc.succ *
          P.eval (gaussJacobiLobattoNode α β n k.castSucc.succ)) +
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) * P.eval 1 := by
  rw [lobatto_quadrature_decomposition α β n (fun t ↦ P.eval t),
    lobatto_exactness hα hβ n hP, add_zero]

/-- Identification of `bestUniformError (-1) 1 m` for a continuous function on `[-1, 1]` with the
infimum of `sup_{t ∈ [-1, 1]} |f(t) - P(t)|` over all algebraic polynomials `P` of degree at most
`m`. -/
theorem bestUniformError_eq_sInf_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (m : ℕ) :
    bestUniformError (-1) 1 m ⟨fun t ↦ f t.1, hf.domRestrict⟩ =
      sInf {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ m ∧
        d = sSup ((fun t : ℝ ↦ |f t - P.eval t|) '' Icc (-1 : ℝ) 1)} := by
  let fMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ f t.1, hf.domRestrict⟩
  have hnorm_eq : ∀ P : ℝ[X],
      ‖fMap - P.toContinuousMapOn (Icc (-1 : ℝ) 1)‖ =
        sSup ((fun t : ℝ ↦ |f t - P.eval t|) '' Icc (-1 : ℝ) 1) := fun P ↦ by
    let g := fMap - P.toContinuousMapOn (Icc (-1 : ℝ) 1)
    let S := (fun t : ℝ ↦ |f t - P.eval t|) '' Icc (-1 : ℝ) 1
    have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ |f t - P.eval t|) (Icc (-1 : ℝ) 1) :=
      (hf.sub P.continuous.continuousOn).abs
    have hbdd : BddAbove S := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine le_antisymm ?_ ?_
    · refine ContinuousMap.norm_le _ (Real.sSup_nonneg fun y hy ↦ ?_) |>.mpr fun x ↦ ?_
      · rcases hy with ⟨t, _, rfl⟩; exact abs_nonneg _
      · exact le_csSup hbdd (mem_image_of_mem _ x.2)
    · refine csSup_le (hne.image _) ?_
      rintro y ⟨t, ht, rfl⟩
      have h1 : ‖g ⟨t, ht⟩‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g ⟨t, ht⟩
      have h2 : ‖g ⟨t, ht⟩‖ = |f t - P.eval t| := by
        simp [g, fMap, Real.norm_eq_abs]; rfl
      linarith
  rw [bestUniformError_def]
  congr 1
  ext d
  constructor
  · rintro ⟨⟨P, hP⟩, rfl⟩
    exact ⟨P, natDegree_le_of_degree_le (mem_degreeLE.mp hP), hnorm_eq P⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, mem_degreeLE.mpr (degree_le_natDegree.trans (by exact_mod_cast hP))⟩,
      hnorm_eq P⟩

/-- Uniform-norm Gauss–Jacobi–Lobatto quadrature error estimate: for `-1 < α`, `-1 < β`, `n : ℕ`,
and any `f : ℝ → ℝ` continuous on `[-1, 1]`,
`|e_n(f)| ≤ 2 * (∫_{-1}^1 w^{α,β}(t) dt) * E_{2n + 1}(f)_∞`. -/
theorem lobatto_uniform_error_estimate {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    |gaussJacobiLobattoError α β n f| ≤
      2 * (∫ t in (-1 : ℝ)..1, jacobiWeight α β t) *
        bestUniformError (-1) 1 (2 * n + 1) ⟨fun t ↦ f t.1, hf.domRestrict⟩ :=
  abs_gaussJacobiLobattoError_le_bestUniformError_of_continuousOn hα hβ n hf

/-! ### Section 2.2: Jacobi Polynomial and Gauss–Jacobi Quadrature Preliminaries -/

/-- Uniform two-sided spacing equivalence for consecutive `n`-point Gauss–Jacobi quadrature nodes:
for `-1 < γ` and `-1 < δ`, `x_{n, k + 1}^{γ,δ} - x_{n, k}^{γ,δ} ≍ φ(t) / n` uniformly for `n ≥ 1`,
`k + 1 < n`, and `t ∈ [x_{n, k}^{γ,δ}, x_{n, k + 1}^{γ,δ}]`. -/
theorem gauss_jacobi_node_spacing {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n ≥ 1, ∀ (k : Fin n) (hk : k.val + 1 < n),
      ∀ t ∈ Icc (jacobiZero γ δ n k) (jacobiZero γ δ n ⟨k.val + 1, hk⟩),
        c * jacobiPhi t / (n : ℝ) ≤
          jacobiZero γ δ n ⟨k.val + 1, hk⟩ - jacobiZero γ δ n k ∧
        jacobiZero γ δ n ⟨k.val + 1, hk⟩ - jacobiZero γ δ n k ≤
          C * jacobiPhi t / (n : ℝ) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_jacobiZero_succ_sub_bounds hγ hδ
  refine ⟨c, hc, C, hC, fun n hn k hk t ht ↦ ?_⟩
  rw [jacobiPhi_def]
  exact hbd n hn k hk t ht

/-- Uniform two-sided bounds for the `n`-point Gauss–Jacobi Christoffel numbers: for `-1 < γ` and
`-1 < δ`, `λ_{n, k}^{γ,δ} ≍ (φ(x_{n, k}^{γ,δ}) / n) * w^{γ,δ}(x_{n, k}^{γ,δ})` uniformly for
`n ≥ 1` and `k : Fin n`. -/
theorem gauss_jacobi_christoffel_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ k : Fin n,
      c * (jacobiPhi (jacobiZero γ δ n k) / (n : ℝ) *
          jacobiWeight γ δ (jacobiZero γ δ n k)) ≤
        gaussJacobiWeight γ δ n k ∧
      gaussJacobiWeight γ δ n k ≤
        C * (jacobiPhi (jacobiZero γ δ n k) / (n : ℝ) *
          jacobiWeight γ δ (jacobiZero γ δ n k)) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_gaussJacobiWeight_bounds hγ hδ
  refine ⟨c, hc, C, hC, fun n hn k ↦ ?_⟩
  have hx := jacobiZero_mem_Ioo hγ hδ n k
  have hphi := jacobiPhi_pow_mul_jacobiWeight γ δ 1 hx
  simp only [pow_one, Nat.cast_one] at hphi
  obtain ⟨hlo, hhi⟩ := hbd n hn k
  constructor
  · refine le_trans ?_ hlo
    rw [← hphi]
    exact le_of_eq (by ring)
  · refine hhi.trans ?_
    rw [← hphi]
    exact le_of_eq (by ring)

/-- Strict positivity of the leading coefficient `γ_n^{γ,δ}` of the degree-`n` orthonormal Jacobi
polynomial `orthonormalJacobiPoly γ δ n` for `-1 < γ` and `-1 < δ`. -/
theorem orthonormal_jacobi_leadingCoeff_pos {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) (n : ℕ) :
    0 < (orthonormalJacobiPoly γ δ n).leadingCoeff :=
  leadingCoeff_orthonormalJacobiPoly_pos hγ hδ n

/-- Uniform positive two-sided bounds on the consecutive leading-coefficient ratio
`γ_n^{γ,δ} / γ_{n - 1}^{γ,δ}` of orthonormal Jacobi polynomials for `-1 < γ`, `-1 < δ`, and
`n ≥ 1`. -/
theorem orthonormal_jacobi_leadingCoeff_ratio_bounds {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c ≤ (orthonormalJacobiPoly γ δ n).leadingCoeff /
          (orthonormalJacobiPoly γ δ (n - 1)).leadingCoeff ∧
      (orthonormalJacobiPoly γ δ n).leadingCoeff /
          (orthonormalJacobiPoly γ δ (n - 1)).leadingCoeff ≤ C := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_orthonormalJacobiRecA_bounds hγ hδ
  refine ⟨C⁻¹, inv_pos.mpr hC, c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd n hn
  have ha_pos : 0 < orthonormalJacobiRecA γ δ n := lt_of_lt_of_le hc hlo
  have hrec := orthonormalJacobiRecA_eq_leadingCoeff_div hγ hδ hn
  have hinv : (orthonormalJacobiPoly γ δ n).leadingCoeff /
      (orthonormalJacobiPoly γ δ (n - 1)).leadingCoeff =
      (orthonormalJacobiRecA γ δ n)⁻¹ := by
    rw [hrec, inv_div]
  rw [hinv]
  exact ⟨inv_anti₀ ha_pos hhi, inv_anti₀ hc hlo⟩

/-- Nevai's identity at the `k`-th Gauss–Jacobi node `x_{n, k}^{γ,δ}` (`1 ≤ n`, `-1 < γ`,
`-1 < δ`), expressing `1 / p_{n - 1}^{γ,δ}(x_{n, k}^{γ,δ})` in terms of the leading-coefficient
ratio `γ_{n - 1}^{γ,δ} / γ_n^{γ,δ}`, the Christoffel number `λ_{n, k}^{γ,δ}`, and
`(p_n^{γ,δ})'(x_{n, k}^{γ,δ})`. -/
theorem nevai_jacobi_zero_identity {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) {n : ℕ} (hn : 1 ≤ n)
    (k : Fin n) :
    1 / (orthonormalJacobiPoly γ δ (n - 1)).eval (jacobiZero γ δ n k) =
      ((orthonormalJacobiPoly γ δ (n - 1)).leadingCoeff /
          (orthonormalJacobiPoly γ δ n).leadingCoeff) *
        gaussJacobiWeight γ δ n k *
        (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k) := by
  rw [one_div, (inv_orthonormalJacobiPoly_pred_jacobiZero hγ hδ hn k).2,
    orthonormalJacobiRecA_eq_leadingCoeff_div hγ hδ hn]

/-- Uniform two-sided endpoint asymptotic bounds for `orthonormalJacobiPoly γ δ n` at `1` and `-1`
(`-1 < γ`, `-1 < δ`, `n ≥ 1`), with exponents `γ + 1 / 2` at `1` and `δ + 1 / 2` at `-1`. -/
theorem orthonormal_jacobi_endpoint_bounds_repaired {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (c * (n : ℝ) ^ (γ + 1 / 2) ≤ (orthonormalJacobiPoly γ δ n).eval 1 ∧
        (orthonormalJacobiPoly γ δ n).eval 1 ≤ C * (n : ℝ) ^ (γ + 1 / 2)) ∧
      (c * (n : ℝ) ^ (δ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval (-1)| ∧
        |(orthonormalJacobiPoly γ δ n).eval (-1)| ≤ C * (n : ℝ) ^ (δ + 1 / 2)) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := exists_pos_orthonormalJacobiPoly_eval_one_bounds hγ hδ
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := exists_pos_abs_orthonormalJacobiPoly_eval_neg_one_bounds hγ hδ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun n hn ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hlo, hhi⟩ := h1 n hn
    have hnn : 0 ≤ (n : ℝ) ^ (γ + 1 / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hnn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)⟩
  · obtain ⟨hlo, hhi⟩ := h2 n hn
    have hnn : 0 ≤ (n : ℝ) ^ (δ + 1 / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hnn).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩

/-- Uniform two-sided asymptotic bounds `|p_n^{γ,δ}(t)| ≍ n^{γ + 1 / 2}` on a `Θ(n⁻²)` right
endpoint neighborhood `[1 - c_int / n^2, 1]` for `-1 < γ`, `-1 < δ`, and `n ≥ 1`. -/
theorem orthonormal_jacobi_near_one_bounds_repaired {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c_int > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ t ∈ Icc (1 - c_int / (n : ℝ) ^ 2) 1,
        c * (n : ℝ) ^ (γ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval t| ∧
          |(orthonormalJacobiPoly γ δ n).eval t| ≤ C * (n : ℝ) ^ (γ + 1 / 2) :=
  exists_pos_orthonormalJacobiPoly_near_one_bounds hγ hδ

/-- Uniform two-sided asymptotic bounds `|p_n^{γ,δ}(t)| ≍ n^{δ + 1 / 2}` on a `Θ(n⁻²)` left
endpoint neighborhood `[-1, -1 + c_int / n^2]` for `-1 < γ`, `-1 < δ`, and `n ≥ 1`. -/
theorem orthonormal_jacobi_near_neg_one_bounds_repaired {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) :
    ∃ c_int > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ t ∈ Icc (-1 : ℝ) (-1 + c_int / (n : ℝ) ^ 2),
        c * (n : ℝ) ^ (δ + 1 / 2) ≤ |(orthonormalJacobiPoly γ δ n).eval t| ∧
          |(orthonormalJacobiPoly γ δ n).eval t| ≤ C * (n : ℝ) ^ (δ + 1 / 2) :=
  exists_pos_orthonormalJacobiPoly_near_neg_one_bounds hγ hδ

/-! ### Section 3: Gauss–Jacobi–Lobatto Mesh Spacings and Weight Representations -/

/-- Forward mesh spacing `Δt_k = t_{k + 1} - t_k` (`k : Fin (n + 1)`) between consecutive nodes of
the `(n + 2)`-point Gauss–Jacobi–Lobatto quadrature rule for `(α, β)`. -/
def lobattoDelta (α β : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  gaussJacobiLobattoNode α β n k.succ - gaussJacobiLobattoNode α β n k.castSucc

/-- Unapplied definitional equality for `lobattoDelta`. -/
theorem lobattoDelta_def (α β : ℝ) (n : ℕ) :
    lobattoDelta α β n = fun k ↦
      gaussJacobiLobattoNode α β n k.succ - gaussJacobiLobattoNode α β n k.castSucc := by
  unfold lobattoDelta; rfl

/-- Pointwise evaluation formula for `lobattoDelta`. -/
@[simp, grind =]
theorem lobattoDelta_apply (α β : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    lobattoDelta α β n k =
      gaussJacobiLobattoNode α β n k.succ - gaussJacobiLobattoNode α β n k.castSucc := by
  unfold lobattoDelta; rfl

/-- Strict positivity of every Gauss–Jacobi–Lobatto mesh spacing `lobattoDelta α β n k` for
`-1 < α` and `-1 < β`. -/
theorem lobattoDelta_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin (n + 1)) :
    0 < lobattoDelta α β n k :=
  sub_pos.mpr (strictMono_gaussJacobiLobattoNode hα hβ n (Fin.castSucc_lt_succ (i := k)))

private lemma orthonormalJacobiPoly_div_eq_jacobiPoly_div {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    (n : ℕ) (t x : ℝ) :
    (orthonormalJacobiPoly γ δ n).eval t / (orthonormalJacobiPoly γ δ n).eval x =
      (jacobiPoly ℝ γ δ n).eval t / (jacobiPoly ℝ γ δ n).eval x := by
  have hs_pos : 0 < (Real.sqrt (jacobiNormSq γ δ n))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hγ hδ n))
  simp only [orthonormalJacobiPoly_def, eval_mul, eval_C]
  exact mul_div_mul_left _ _ hs_pos.ne'

/-- Integral representation of the left endpoint Gauss–Jacobi–Lobatto weight `w_0` in terms of the
orthonormal Jacobi polynomial `p_n^{α + 1, β + 1}` and shifted weight `w^{α + 1, β}`. -/
theorem lobatto_weight_zero_alt_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n 0 =
      1 / (1 - gaussJacobiLobattoNode α β n 0) *
        ∫ t in (-1 : ℝ)..1,
          ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
            (orthonormalJacobiPoly (α + 1) (β + 1) n).eval
              (gaussJacobiLobattoNode α β n 0)) *
            jacobiWeight (α + 1) β t := by
  rw [gaussJacobiLobattoNode_zero, show (1 : ℝ) / (1 - -1) = 1 / 2 by norm_num,
    gaussJacobiLobattoWeight_zero_eq_integral hα hβ n]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [orthonormalJacobiPoly_div_eq_jacobiPoly_div (by linarith) (by linarith) n t (-1)]

/-- Exact relation expressing each interior Gauss–Jacobi–Lobatto weight `w_{k + 1}` (`k : Fin n`)
as `λ_{n, k}^{α + 1, β + 1} / (1 - (x_{n, k}^{α + 1, β + 1})^2)`. -/
theorem lobatto_weight_interior_eq_christoffel_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoWeight α β n k.castSucc.succ =
      gaussJacobiWeight (α + 1) (β + 1) n k /
        (1 - jacobiZero (α + 1) (β + 1) n k ^ 2) :=
  gaussJacobiLobattoWeight_interior_eq_gaussJacobiWeight hα hβ n k

private lemma orthonormal_lagrangeBasis_eq_div {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ) (n : ℕ)
    (k : Fin n) {t : ℝ} (ht : t ≠ jacobiZero γ δ n k) :
    (Lagrange.basis Finset.univ (jacobiZero γ δ n) k).eval t =
      (orthonormalJacobiPoly γ δ n).eval t /
        ((t - jacobiZero γ δ n k) *
          (orthonormalJacobiPoly γ δ n).derivative.eval (jacobiZero γ δ n k)) := by
  have hn : 1 ≤ n := Fin.pos k
  let p := orthonormalJacobiPoly γ δ n
  let xk := jacobiZero γ δ n k
  have hpx : p.eval xk = 0 := by
    simp [p, xk, orthonormalJacobiPoly_def, eval_jacobiZero hγ hδ n k]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hpx
  have hq_ne : q ≠ 0 := fun hq0 ↦
    orthonormalJacobiPoly_ne_zero hγ hδ n (by change p = 0; rw [hq, hq0, mul_zero])
  have hq_eval : q.eval xk = p.derivative.eval xk := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hp'_ne : p.derivative.eval xk ≠ 0 := fun h0 ↦ by
    obtain ⟨hpred_ne, hnevai⟩ := inv_orthonormalJacobiPoly_pred_jacobiZero hγ hδ hn k
    change _ = _ * p.derivative.eval xk at hnevai
    rw [h0, mul_zero] at hnevai
    exact inv_ne_zero hpred_ne hnevai
  have hq_deg : q.natDegree = n - 1 := by
    have hpn_nd : p.natDegree = n := natDegree_orthonormalJacobiPoly hγ hδ n
    have hmul_nd := natDegree_mul (X_sub_C_ne_zero xk) hq_ne
    rw [← hq, hpn_nd, natDegree_X_sub_C] at hmul_nd; omega
  let Q : ℝ[X] := C (p.derivative.eval xk)⁻¹ * q
  have hQ_deg : Q.degree < #(Finset.univ : Finset (Fin n)) := by
    have hQ_nd : Q.natDegree ≤ n - 1 := (natDegree_C_mul_le _ q).trans hq_deg.le
    simpa using degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : Q.natDegree < n))
  have hinj : Set.InjOn (jacobiZero γ δ n) (Finset.univ : Finset (Fin n)) :=
    (strictMono_jacobiZero hγ hδ n).injective.injOn
  have hQ_eq : Q = Lagrange.basis Finset.univ (jacobiZero γ δ n) k := by
    have hinterp := Lagrange.eq_interpolate_of_eval_eq
      (fun j : Fin n ↦ if j = k then (1 : ℝ) else 0) hinj hQ_deg (fun j _ ↦ by
        by_cases hjk : j = k
        · subst hjk; simp [Q, xk, hq_eval, inv_mul_cancel₀ hp'_ne]
        · have hxj : jacobiZero γ δ n j ≠ xk :=
            fun heq ↦ hjk ((strictMono_jacobiZero hγ hδ n).injective heq)
          have hpj : p.eval (jacobiZero γ δ n j) = 0 := by
            simp [p, orthonormalJacobiPoly_def, eval_jacobiZero hγ hδ n j]
          rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpj
          simp [Q, hjk, (mul_eq_zero.mp hpj).resolve_left (sub_ne_zero.mpr hxj)])
    rw [hinterp, Lagrange.interpolate_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  rw [← hQ_eq]
  have hsub_ne : t - xk ≠ 0 := sub_ne_zero.mpr ht
  simp only [Q, eval_mul, eval_C]
  change (p.derivative.eval xk)⁻¹ * q.eval t = p.eval t / ((t - xk) * p.derivative.eval xk)
  rw [hq, eval_mul, eval_sub, eval_X, eval_C]
  field_simp [hsub_ne, hp'_ne]

/-- Integral representation of each interior Gauss–Jacobi–Lobatto weight `w_{k + 1}` (`k : Fin n`)
in terms of `p_n^{α + 1, β + 1}` and `(p_n^{α + 1, β + 1})'(t_{k + 1})`. -/
theorem lobatto_weight_interior_alt_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    gaussJacobiLobattoWeight α β n k.castSucc.succ =
      1 / (1 - gaussJacobiLobattoNode α β n k.castSucc.succ ^ 2) *
        ∫ t in (-1 : ℝ)..1,
          ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
            ((t - gaussJacobiLobattoNode α β n k.castSucc.succ) *
              (orthonormalJacobiPoly (α + 1) (β + 1) n).derivative.eval
                (gaussJacobiLobattoNode α β n k.castSucc.succ))) *
            jacobiWeight (α + 1) (β + 1) t := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  rw [lobatto_weight_interior_eq_christoffel_div hα hβ n k,
    gaussJacobiLobattoNode_castSucc_succ, gaussJacobiWeight_def, div_eq_inv_mul, ← one_div]
  congr 1
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ jacobiZero (α + 1) (β + 1) n k := ae_iff.mpr (by simp)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with t ht _
  rw [orthonormal_lagrangeBasis_eq_div hα1 hβ1 n k ht, mul_comm]

/-- Integral representation of the right endpoint Gauss–Jacobi–Lobatto weight `w_{n + 1}` in terms
of the orthonormal Jacobi polynomial `p_n^{α + 1, β + 1}` and shifted weight `w^{α, β + 1}`. -/
theorem lobatto_weight_last_alt_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) =
      1 / (1 + gaussJacobiLobattoNode α β n (Fin.last (n + 1))) *
        ∫ t in (-1 : ℝ)..1,
          ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
            (orthonormalJacobiPoly (α + 1) (β + 1) n).eval
              (gaussJacobiLobattoNode α β n (Fin.last (n + 1)))) *
            jacobiWeight α (β + 1) t := by
  rw [gaussJacobiLobattoNode_last, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    gaussJacobiLobattoWeight_last_eq_integral hα hβ n]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [orthonormalJacobiPoly_div_eq_jacobiPoly_div (by linarith) (by linarith) n t 1]

private lemma one_add_mul_jacobiWeight (α : ℝ) {β : ℝ} (hβ : -1 < β) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    (1 + t) * jacobiWeight α β t = jacobiWeight α (β + 1) t := by
  have ht1 : 0 ≤ 1 + t := by linarith [ht.1]
  rw [jacobiWeight_def, jacobiWeight_def]
  rcases eq_or_lt_of_le ht1 with h0 | hpos
  · have ht_eq : t = -1 := by linarith
    subst ht_eq; norm_num [Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  · rw [Real.rpow_add hpos, Real.rpow_one]; ring

/-- Orthogonality identity showing that `p_n^{α+1, β+1}(t) / p_n^{α+1, β+1}(t_0)` and its square
have the same integral against `w^{α + 1, β}` on `[-1, 1]`. -/
theorem lobatto_weight_zero_orthogonality_identity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
          (orthonormalJacobiPoly (α + 1) (β + 1) n).eval (gaussJacobiLobattoNode α β n 0) -
        ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
          (orthonormalJacobiPoly (α + 1) (β + 1) n).eval
            (gaussJacobiLobattoNode α β n 0)) ^ 2) *
        jacobiWeight (α + 1) β t = 0 := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  rw [gaussJacobiLobattoNode_zero]
  let P : ℝ[X] := jacobiPoly ℝ (α + 1) (β + 1) n
  have hPneg_ne : P.eval (-1) ≠ 0 := fun h0 ↦ by
    have hsign := eval_neg_one_jacobiPoly_sign (α + 1) hβ1 n
    change P.eval (-1) = 0 at h0; rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  let R : ℝ[X] := 1 - C (P.eval (-1))⁻¹ * P
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr
    (by simp [R, inv_mul_cancel₀ hPneg_ne] : R.eval (-1) = 0)
  have hs_deg : s.degree < (n : ℕ) := by
    by_cases hs0 : s = 0
    · subst hs0; exact WithBot.bot_lt_coe n
    · have hR_nd : R.natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ P).trans (natDegree_jacobiPoly_le ℝ (α + 1) (β + 1) n)))
      have hmul_nd := natDegree_mul (X_sub_C_ne_zero (-1)) hs0
      rw [← hs, natDegree_X_sub_C] at hmul_nd
      rw [degree_eq_natDegree hs0]; exact_mod_cast (by omega : s.natDegree < n)
  have hcongr :
      ∫ t in (-1 : ℝ)..1,
        ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
            (orthonormalJacobiPoly (α + 1) (β + 1) n).eval (-1) -
          ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
            (orthonormalJacobiPoly (α + 1) (β + 1) n).eval (-1)) ^ 2) *
          jacobiWeight (α + 1) β t =
      (P.eval (-1))⁻¹ * ∫ t in (-1 : ℝ)..1,
        (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * s.eval t * P.eval t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    rw [orthonormalJacobiPoly_div_eq_jacobiPoly_div hα1 hβ1 n t (-1)]
    have hR_ev : 1 - P.eval t / P.eval (-1) = (1 + t) * s.eval t := by
      have hev := congrArg (eval t) hs
      simp only [R, eval_sub, eval_one, eval_mul, eval_C, eval_X] at hev
      rw [div_eq_inv_mul]; linarith
    calc (P.eval t / P.eval (-1) - (P.eval t / P.eval (-1)) ^ 2) * jacobiWeight (α + 1) β t
        = (P.eval (-1))⁻¹ * (((1 + t) * jacobiWeight (α + 1) β t) * s.eval t * P.eval t) := by
          rw [show P.eval t / P.eval (-1) - (P.eval t / P.eval (-1)) ^ 2 =
            (P.eval t / P.eval (-1)) * (1 - P.eval t / P.eval (-1)) by ring, hR_ev, div_eq_inv_mul]
          ring
      _ = (P.eval (-1))⁻¹ *
            ((1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * s.eval t * P.eval t) := by
          rw [one_add_mul_jacobiWeight (α + 1) hβ ht, jacobiWeight_def]
  rw [hcongr, integral_jacobiWeight_mul_poly_eq_zero hα1 hβ1 n hs_deg, mul_zero]

/-- Squared-polynomial integral representation of the left endpoint Gauss–Jacobi–Lobatto weight
`w_0` against `w^{α + 1, β}`. -/
theorem lobatto_weight_zero_sq_integral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    gaussJacobiLobattoWeight α β n 0 =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
        ((orthonormalJacobiPoly (α + 1) (β + 1) n).eval t /
          (orthonormalJacobiPoly (α + 1) (β + 1) n).eval
            (gaussJacobiLobattoNode α β n 0)) ^ 2 *
          jacobiWeight (α + 1) β t := by
  have h1 := lobatto_weight_zero_alt_integral hα hβ n
  have h0 := lobatto_weight_zero_orthogonality_identity hα hβ n
  rw [gaussJacobiLobattoNode_zero, show (1 : ℝ) / (1 - -1) = 1 / 2 by norm_num] at h1
  rw [gaussJacobiLobattoNode_zero] at h0 ⊢
  let p := orthonormalJacobiPoly (α + 1) (β + 1) n
  let f1 : ℝ → ℝ := fun t ↦ (p.eval t / p.eval (-1)) * jacobiWeight (α + 1) β t
  let f2 : ℝ → ℝ := fun t ↦ (p.eval t / p.eval (-1)) ^ 2 * jacobiWeight (α + 1) β t
  have hα1 : -1 < α + 1 := by linarith
  have hint1 : IntervalIntegrable f1 volume (-1) 1 := by
    simpa [f1, jacobiWeight_def, mul_comm, mul_left_comm, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul hα1 hβ (p.continuous.continuousOn.div_const _)
  have hint2 : IntervalIntegrable f2 volume (-1) 1 := by
    simpa [f2, jacobiWeight_def, mul_comm, mul_left_comm, mul_assoc] using
      intervalIntegrable_jacobiWeight_mul hα1 hβ ((p.continuous.continuousOn.div_const _).pow 2)
  have hsub : ∫ t in (-1 : ℝ)..1, (f1 t - f2 t) = 0 := by
    have hfun : (fun t ↦ f1 t - f2 t) = fun t ↦
        (p.eval t / p.eval (-1) - (p.eval t / p.eval (-1)) ^ 2) * jacobiWeight (α + 1) β t := by
      ext t; dsimp [f1, f2]; ring
    rw [hfun]; exact h0
  rw [intervalIntegral.integral_sub hint1 hint2] at hsub
  change gaussJacobiLobattoWeight α β n 0 = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, f1 t at h1
  change gaussJacobiLobattoWeight α β n 0 = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, f2 t
  rw [h1, sub_eq_zero.mp hsub]

/-! ### Section 3: Lemma 3.1 Node–Weight Equivalence and Bounds -/

private lemma exists_pos_one_sub_first_lobattoNode_bounds {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ d_min > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      d_min ≤ 1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ∧
        1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩ ≤ 2 := by
  obtain ⟨_, _, C₀, _, hbd0⟩ := exists_pos_gaussJacobiLobattoNode_one_add_bounds hα hβ
  let N₀ : ℕ := Nat.ceil C₀ + 1
  let g : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then 1 - gaussJacobiLobattoNode α β m ⟨1, by omega⟩ else 1
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ by
    by_cases hm : 1 ≤ m
    · have h1 : (⟨1, by omega⟩ : Fin (m + 2)) = (⟨0, by omega⟩ : Fin m).castSucc.succ := by
        ext; simp
      have hpos : 0 < 1 - gaussJacobiLobattoNode α β m ⟨1, by omega⟩ := by
        rw [h1]
        exact sub_pos.mpr (gaussJacobiLobattoNode_interior_mem_Ioo hα hβ m ⟨0, by omega⟩).2
      simpa [g, hm] using hpos
    · simp [g, hm]
  let S : Finset ℕ := insert 0 (Finset.range N₀)
  have hSne : S.Nonempty := Finset.insert_nonempty 0 _
  let d_min : ℝ := min 1 (S.inf' hSne g)
  have hd_pos : 0 < d_min :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hSne).mpr fun m _ ↦ hg_pos m)
  refine ⟨d_min, hd_pos, fun n hn ↦ ⟨?_, ?_⟩⟩
  · by_cases hnN : n < N₀
    · have hmem : n ∈ S := Finset.mem_insert_of_mem (Finset.mem_range.mpr hnN)
      have hle : d_min ≤ g n := (min_le_right 1 _).trans (Finset.inf'_le g hmem)
      have hgn : g n = 1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩ := by simp [g, hn]
      rwa [hgn] at hle
    · push Not at hnN
      have hC_le : C₀ ≤ (n : ℝ) ^ 2 := by
        have h1 : C₀ ≤ (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith [Nat.le_ceil C₀]
        have h2 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        have h3 : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hnN
        nlinarith
      have hdiv_le : C₀ / (n : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hC_le
      exact (min_le_left _ _).trans (by linarith [(hbd0 n hn).2])
  · have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = (⟨0, by omega⟩ : Fin n).castSucc.succ := by
      ext; simp
    have hmem := gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n ⟨0, by omega⟩
    rw [← h1] at hmem; linarith [hmem.1]

private lemma rpow_bounds_of_Icc {d_min x : ℝ} (hd : 0 < d_min) (hx1 : d_min ≤ x) (hx2 : x ≤ 2)
    (γ : ℝ) :
    min (d_min ^ γ) ((2 : ℝ) ^ γ) ≤ x ^ γ ∧ x ^ γ ≤ max (d_min ^ γ) ((2 : ℝ) ^ γ) := by
  rcases le_or_gt 0 γ with hγ | hγ
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hd.le hx1 hγ),
      (Real.rpow_le_rpow (hd.le.trans hx1) hx2 hγ).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (hd.trans_le hx1) hx2 hγ.le),
      (Real.rpow_le_rpow_of_nonpos hd hx1 hγ.le).trans (le_max_left _ _)⟩

private lemma div_sq_rpow_eq {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (c / (n : ℝ) ^ 2) ^ s = c ^ s / (n : ℝ) ^ (2 * s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.div_rpow hc.le (sq_nonneg (n : ℝ)), ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul hn_pos.le]
  push_cast
  rfl

private lemma exists_pos_first_node_rpow_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (p : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c / (n : ℝ) ^ (2 * q) ≤
        (1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ p *
          (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q ∧
      (1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ p *
          (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q ≤
        C / (n : ℝ) ^ (2 * q) := by
  obtain ⟨c₀, hc₀, C₀, hC₀, hbd0⟩ := exists_pos_gaussJacobiLobattoNode_one_add_bounds hα hβ
  obtain ⟨d_min, hd_min, hd_bd⟩ := exists_pos_one_sub_first_lobattoNode_bounds hα hβ
  let a_lo : ℝ := min (d_min ^ p) ((2 : ℝ) ^ p)
  let a_hi : ℝ := max (d_min ^ p) ((2 : ℝ) ^ p)
  have ha_lo : 0 < a_lo := lt_min (Real.rpow_pos_of_pos hd_min _) (Real.rpow_pos_of_pos two_pos _)
  have ha_hi : 0 < a_hi := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_min _) (le_max_left _ _)
  refine ⟨a_lo * c₀ ^ q, mul_pos ha_lo (Real.rpow_pos_of_pos hc₀ _),
    a_hi * C₀ ^ q, mul_pos ha_hi (Real.rpow_pos_of_pos hC₀ _), fun n hn ↦ ?_⟩
  obtain ⟨h0_lo, h0_hi⟩ := hbd0 n hn
  obtain ⟨hd1, hd2⟩ := hd_bd n hn
  obtain ⟨ha1, ha2⟩ := rpow_bounds_of_Icc hd_min hd1 hd2 p
  have h1t_nn : 0 ≤ 1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩ :=
    le_trans (by positivity) h0_lo
  have hb1 : c₀ ^ q / (n : ℝ) ^ (2 * q) ≤
      (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q := by
    rw [← div_sq_rpow_eq hc₀ hn]; exact Real.rpow_le_rpow (by positivity) h0_lo hq
  have hb2 : (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q ≤
      C₀ ^ q / (n : ℝ) ^ (2 * q) := by
    rw [← div_sq_rpow_eq hC₀ hn]; exact Real.rpow_le_rpow h1t_nn h0_hi hq
  refine ⟨?_, ?_⟩
  · calc a_lo * c₀ ^ q / (n : ℝ) ^ (2 * q)
        = a_lo * (c₀ ^ q / (n : ℝ) ^ (2 * q)) := by ring
      _ ≤ (1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ p *
            (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q :=
          mul_le_mul ha1 hb1 (by positivity) (ha_lo.le.trans ha1)
  · calc (1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ p *
            (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ q
        ≤ a_hi * (C₀ ^ q / (n : ℝ) ^ (2 * q)) :=
          mul_le_mul ha2 hb2 (Real.rpow_nonneg h1t_nn _) ha_hi.le
      _ = a_hi * C₀ ^ q / (n : ℝ) ^ (2 * q) := by ring

/-- Uniform `Θ(n^{-(2β + 4)})` asymptotic bounds for the first shifted Gauss–Jacobi Christoffel
number `λ_{n, 1}^{α + 1, β + 1}` (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem lobatto_first_christoffel_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c / (n : ℝ) ^ (2 * β + 4) ≤ gaussJacobiWeight (α + 1) (β + 1) n ⟨0, by omega⟩ ∧
        gaussJacobiWeight (α + 1) (β + 1) n ⟨0, by omega⟩ ≤ C / (n : ℝ) ^ (2 * β + 4) := by
  obtain ⟨cw, hcw, Cw, hCw, hgw⟩ := exists_pos_gaussJacobiWeight_bounds
    (γ := α + 1) (δ := β + 1) (by linarith) (by linarith)
  obtain ⟨cr, hcr, Cr, hCr, hrp⟩ := exists_pos_first_node_rpow_bounds hα hβ (α + 3 / 2)
    (q := β + 3 / 2) (by linarith)
  refine ⟨cw * cr, mul_pos hcw hcr, Cw * Cr, mul_pos hCw hCr, fun n hn ↦ ?_⟩
  let k0 : Fin n := ⟨0, by omega⟩
  have hnode : jacobiZero (α + 1) (β + 1) n k0 =
      gaussJacobiLobattoNode α β n ⟨1, by omega⟩ := by
    have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = k0.castSucc.succ := by ext; simp [k0]
    rw [h1, gaussJacobiLobattoNode_castSucc_succ]
  obtain ⟨hw_lo, hw_hi⟩ := hgw n hn k0
  obtain ⟨hr_lo, hr_hi⟩ := hrp n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_eq : (n : ℝ) ^ (2 * (β + 3 / 2)) * (n : ℝ) = (n : ℝ) ^ (2 * β + 4) := by
    rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
  rw [hnode, jacobiWeight_def, show α + 1 + 1 / 2 = α + 3 / 2 by ring,
    show β + 1 + 1 / 2 = β + 3 / 2 by ring] at hw_lo hw_hi
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hw_lo
    calc cw * cr / (n : ℝ) ^ (2 * β + 4)
        = cw * (cr / (n : ℝ) ^ (2 * (β + 3 / 2))) / (n : ℝ) := by
          rw [← hpow_eq, div_mul_eq_div_div]; ring
      _ ≤ cw * ((1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ (α + 3 / 2) *
            (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ (β + 3 / 2)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_lo hcw.le) hn_pos.le
  · refine hw_hi.trans ?_
    calc Cw * ((1 - gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ (α + 3 / 2) *
            (1 + gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ^ (β + 3 / 2)) / (n : ℝ)
        ≤ Cw * (Cr / (n : ℝ) ^ (2 * (β + 3 / 2))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_hi hCw.le) hn_pos.le
      _ = Cw * Cr / (n : ℝ) ^ (2 * β + 4) := by
          rw [← hpow_eq, div_mul_eq_div_div]; ring

/-- Uniform `Θ(n^{-(2β + 2)})` two-sided bounds on the left endpoint Gauss–Jacobi–Lobatto weight
`w_0` for `-1 < α`, `-1 < β`, and `n ≥ 1`. -/
theorem lobatto_weight_zero_asymptotics {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ^ (2 * β + 2) ≤ gaussJacobiLobattoWeight α β n 0 ∧
        gaussJacobiLobattoWeight α β n 0 ≤ C / (n : ℝ) ^ (2 * β + 2) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_pos_gaussJacobiLobattoWeight_zero_bounds_of_pos hα hβ
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd n hn
  rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Uniform `Θ(n^{-(2β + 2)})` two-sided bounds on `Δt_0 * w^{α,β}(t_1)` for `-1 < α`, `-1 < β`,
and `n ≥ 1`. -/
theorem lobatto_delta_zero_mul_weight_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c / (n : ℝ) ^ (2 * β + 2) ≤
        lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ∧
      lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ≤
        C / (n : ℝ) ^ (2 * β + 2) := by
  obtain ⟨c, hc, C, hC, hrp⟩ := exists_pos_first_node_rpow_bounds hα hβ α
    (q := β + 1) (by linarith)
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  let t1 : ℝ := gaussJacobiLobattoNode α β n ⟨1, by omega⟩
  have h1t_pos : 0 < 1 + t1 := by
    have h1 : (⟨1, by omega⟩ : Fin (n + 2)) = (⟨0, by omega⟩ : Fin n).castSucc.succ := by
      ext; simp
    have hmem := gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n ⟨0, by omega⟩
    rw [← h1] at hmem; linarith [hmem.1]
  have hprod : lobattoDelta α β n 0 * jacobiWeight α β t1 =
      (1 - t1) ^ α * (1 + t1) ^ (β + 1) := by
    rw [lobattoDelta_apply]
    have hsucc : (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ := rfl
    have hcast : (0 : Fin (n + 1)).castSucc = 0 := rfl
    rw [hsucc, hcast, gaussJacobiLobattoNode_zero, jacobiWeight_def,
      show t1 - -1 = 1 + t1 by ring, Real.rpow_add h1t_pos, Real.rpow_one]
    ring
  obtain ⟨hlo, hhi⟩ := hrp n hn
  rw [show 2 * (β + 1) = 2 * β + 2 by ring] at hlo hhi
  change c / (n : ℝ) ^ (2 * β + 2) ≤ lobattoDelta α β n 0 * jacobiWeight α β t1 ∧
    lobattoDelta α β n 0 * jacobiWeight α β t1 ≤ C / (n : ℝ) ^ (2 * β + 2)
  rw [hprod]
  exact ⟨hlo, hhi⟩

/-- Uniform two-sided equivalence `w_0 ≍ Δt_0 * w^{α,β}(t_1)` for the left endpoint
Gauss–Jacobi–Lobatto weight (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem lobatto_weight_zero_bounds_delta_mul_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      c * (lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩)) ≤
        gaussJacobiLobattoWeight α β n 0 ∧
      gaussJacobiLobattoWeight α β n 0 ≤
        C * (lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩)) := by
  obtain ⟨cw, hcw, Cw, hCw, hw⟩ := lobatto_weight_zero_asymptotics hα hβ
  obtain ⟨cd, hcd, Cd, hCd, hd⟩ := lobatto_delta_zero_mul_weight_bounds hα hβ
  refine ⟨cw / Cd, div_pos hcw hCd, Cw / cd, div_pos hCw hcd, fun n hn ↦ ?_⟩
  obtain ⟨hw_lo, hw_hi⟩ := hw n hn
  obtain ⟨hd_lo, hd_hi⟩ := hd n hn
  have hpow_pos : 0 < (n : ℝ) ^ (2 * β + 2) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  constructor
  · refine le_trans ?_ hw_lo
    calc cw / Cd * (lobattoDelta α β n 0 *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩))
        ≤ cw / Cd * (Cd / (n : ℝ) ^ (2 * β + 2)) :=
          mul_le_mul_of_nonneg_left hd_hi (div_nonneg hcw.le hCd.le)
      _ = cw / (n : ℝ) ^ (2 * β + 2) := by field_simp [hCd.ne', hpow_pos.ne']
  · refine hw_hi.trans ?_
    calc Cw / (n : ℝ) ^ (2 * β + 2)
        = Cw / cd * (cd / (n : ℝ) ^ (2 * β + 2)) := by field_simp [hcd.ne', hpow_pos.ne']
      _ ≤ Cw / cd * (lobattoDelta α β n 0 *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩)) :=
          mul_le_mul_of_nonneg_left hd_lo (div_nonneg hCw.le hcd.le)

/-- Uniform upper bound `w_0 ≤ C * Δt_0 * w^{α,β}(t_1)` for the left endpoint
Gauss–Jacobi–Lobatto weight (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem lobatto_weight_zero_le_delta_mul_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      gaussJacobiLobattoWeight α β n 0 ≤
        C * lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩) := by
  obtain ⟨_, _, C, hC, hbd⟩ := lobatto_weight_zero_bounds_delta_mul_weight hα hβ
  exact ⟨C, hC, fun n hn ↦ by simpa [mul_assoc] using (hbd n hn).2⟩

private lemma sandwich_of_ratio_bounds {cw Cw cd Cd c C φn Δ wt w : ℝ}
    (hcw : 0 < cw) (hCw : 0 < Cw) (hcd : 0 < cd) (hCd : 0 < Cd)
    (hc_le : c ≤ cw / Cd) (hC_ge : Cw / cd ≤ C)
    (hΔ_nn : 0 ≤ Δ) (hwt_nn : 0 ≤ wt)
    (hd_lo : cd * φn ≤ Δ) (hd_hi : Δ ≤ Cd * φn)
    (hw_lo : cw * φn * wt ≤ w) (hw_hi : w ≤ Cw * φn * wt) :
    c * (Δ * wt) ≤ w ∧ w ≤ C * (Δ * wt) := by
  have h1 : (cw / Cd) * (Δ * wt) ≤ cw * φn * wt := by
    have hstep : Δ / Cd ≤ φn := (div_le_iff₀ hCd).mpr (by linarith)
    calc (cw / Cd) * (Δ * wt) = cw * (Δ / Cd) * wt := by ring
      _ ≤ cw * φn * wt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hcw.le) hwt_nn
  have h2 : Cw * φn * wt ≤ (Cw / cd) * (Δ * wt) := by
    have hstep : φn ≤ Δ / cd := (le_div_iff₀ hcd).mpr (by linarith)
    calc Cw * φn * wt ≤ Cw * (Δ / cd) * wt :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hCw.le) hwt_nn
      _ = (Cw / cd) * (Δ * wt) := by ring
  exact ⟨(mul_le_mul_of_nonneg_right hc_le (mul_nonneg hΔ_nn hwt_nn)).trans (h1.trans hw_lo),
    hw_hi.trans (h2.trans (mul_le_mul_of_nonneg_right hC_ge (mul_nonneg hΔ_nn hwt_nn)))⟩

/-- Uniform two-sided equivalence between interior Gauss–Jacobi–Lobatto weights and mesh-weighted
point evaluations: for `-1 < α`, `-1 < β`, and `n ≥ 1`, `w_k ≍ Δt_k * w^{α,β}(t_k)` for
`1 ≤ k < n` and `w_n ≍ Δt_{n - 1} * w^{α,β}(t_n)`. -/
theorem lobatto_weight_interior_bounds_delta_mul_weight {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k < n,
        c * (lobattoDelta α β n ⟨k, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩)) ≤
          gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ∧
        gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ≤
          C * (lobattoDelta α β n ⟨k, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩))) ∧
      (c * (lobattoDelta α β n ⟨n - 1, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)) ≤
        gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ ∧
        gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ ≤
          C * (lobattoDelta α β n ⟨n - 1, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩))) := by
  obtain ⟨cw, hcw, Cw, hCw, hbw⟩ := exists_pos_gaussJacobiLobattoWeight_interior_bounds hα hβ
  obtain ⟨cd, hcd, Cd, hCd, hbd⟩ :=
    exists_pos_gaussJacobiLobattoNode_interior_succ_sub_bounds hα hβ
  let L₁ : ℝ := lobattoDelta α β 1 0 *
    jacobiWeight α β (gaussJacobiLobattoNode α β 1 ⟨1, by omega⟩)
  let W₁ : ℝ := gaussJacobiLobattoWeight α β 1 ⟨1, by omega⟩
  have hL₁_pos : 0 < L₁ := by
    have ht1 : gaussJacobiLobattoNode α β 1 ⟨1, by omega⟩ ∈ Ioo (-1 : ℝ) 1 := by
      simpa using gaussJacobiLobattoNode_interior_mem_Ioo hα hβ 1 ⟨0, by omega⟩
    exact mul_pos (lobattoDelta_pos hα hβ 1 0) (jacobiWeight_pos α β ht1)
  let r₁ : ℝ := W₁ / L₁
  have hr₁_pos : 0 < r₁ := div_pos (gaussJacobiLobattoWeight_pos hα hβ 1 ⟨1, by omega⟩) hL₁_pos
  let c : ℝ := min (cw / Cd) r₁
  let C : ℝ := max (Cw / cd) r₁
  have hw_interior : ∀ (n : ℕ), 1 ≤ n → ∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n),
      cw * (jacobiPhi (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) / (n : ℝ)) *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) ≤
        gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ∧
      gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ≤
        Cw * (jacobiPhi (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) / (n : ℝ)) *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩) :=
    fun n hn k hk1 hkn ↦ by
      let m : Fin n := ⟨k - 1, by omega⟩
      have hm_eq : m.castSucc.succ = (⟨k, by omega⟩ : Fin (n + 2)) := by ext; dsimp [m]; omega
      obtain ⟨hlo, hhi⟩ := hbw n hn m
      have hphi := jacobiPhi_pow_mul_jacobiWeight α β 1
        (gaussJacobiLobattoNode_interior_mem_Ioo hα hβ n m)
      simp only [pow_one, Nat.cast_one] at hphi
      rw [← hphi, hm_eq] at hlo hhi
      exact ⟨(le_of_eq (by ring)).trans hlo, hhi.trans (le_of_eq (by ring))⟩
  refine ⟨c, lt_min (div_pos hcw hCd) hr₁_pos, C,
    lt_of_lt_of_le (div_pos hCw hcd) (le_max_left _ _), fun n hn ↦ ⟨?_, ?_⟩⟩
  · intro k hk1 hkn
    let tk := gaussJacobiLobattoNode α β n ⟨k, by omega⟩
    have htk_mem : tk ∈ Icc tk (gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩) :=
      ⟨le_rfl, (strictMono_gaussJacobiLobattoNode hα hβ n (by change k < k + 1; omega)).le⟩
    obtain ⟨hd_lo, hd_hi⟩ := hbd n (by omega) k hk1 (by omega) tk htk_mem
    have hdel_eq : gaussJacobiLobattoNode α β n ⟨k + 1, by omega⟩ - tk =
        lobattoDelta α β n ⟨k, by omega⟩ := by
      rw [lobattoDelta_apply]; rfl
    rw [← jacobiPhi_def, hdel_eq, mul_div_assoc] at hd_lo hd_hi
    obtain ⟨hw_lo, hw_hi⟩ := hw_interior n hn k hk1 hkn.le
    exact sandwich_of_ratio_bounds hcw hCw hcd hCd (min_le_left _ _) (le_max_left _ _)
      (lobattoDelta_pos hα hβ n ⟨k, by omega⟩).le
      (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨k, by omega⟩))
      hd_lo hd_hi hw_lo hw_hi
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · change c * L₁ ≤ W₁ ∧ W₁ ≤ C * L₁
      have hrL : r₁ * L₁ = W₁ := div_mul_cancel₀ W₁ hL₁_pos.ne'
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hL₁_pos.le).trans_eq hrL,
        hrL.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hL₁_pos.le)⟩
    · let tn := gaussJacobiLobattoNode α β n ⟨n, by omega⟩
      have hsucc_eq : (⟨n - 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨n, by omega⟩ := by
        ext; dsimp; omega
      have htn_mem : tn ∈ Icc (gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩)
          (gaussJacobiLobattoNode α β n ⟨n - 1 + 1, by omega⟩) := by
        rw [hsucc_eq]
        exact ⟨(strictMono_gaussJacobiLobattoNode hα hβ n (by change n - 1 < n; omega)).le,
          le_rfl⟩
      obtain ⟨hd_lo, hd_hi⟩ := hbd n hn2 (n - 1) (by omega) (by omega) tn htn_mem
      have hdel_eq : gaussJacobiLobattoNode α β n ⟨n - 1 + 1, by omega⟩ -
          gaussJacobiLobattoNode α β n ⟨n - 1, by omega⟩ =
          lobattoDelta α β n ⟨n - 1, by omega⟩ := by
        have hs : (⟨n - 1, by omega⟩ : Fin (n + 1)).succ = ⟨n - 1 + 1, by omega⟩ := rfl
        have hc_eq : (⟨n - 1, by omega⟩ : Fin (n + 1)).castSucc = ⟨n - 1, by omega⟩ := rfl
        rw [lobattoDelta_apply, hs, hc_eq]
      rw [← jacobiPhi_def, hdel_eq, mul_div_assoc] at hd_lo hd_hi
      obtain ⟨hw_lo, hw_hi⟩ := hw_interior n hn n hn le_rfl
      exact sandwich_of_ratio_bounds hcw hCw hcd hCd (min_le_left _ _) (le_max_left _ _)
        (lobattoDelta_pos hα hβ n ⟨n - 1, by omega⟩).le
        (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨n, by omega⟩))
        hd_lo hd_hi hw_lo hw_hi

private lemma lobatto_last_reflection {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (hn : 1 ≤ n) :
    gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) = gaussJacobiLobattoWeight β α n 0 ∧
      lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) =
        lobattoDelta β α n 0 *
          jacobiWeight β α (gaussJacobiLobattoNode β α n ⟨1, by omega⟩) := by
  have hrev_last : (Fin.last (n + 1)).rev = 0 := by ext; simp
  have hrev_n : (⟨n, by omega⟩ : Fin (n + 2)).rev = ⟨1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  refine ⟨?_, ?_⟩
  · rw [gaussJacobiLobattoWeight_eq_rev hα hβ n (Fin.last (n + 1)), hrev_last]
  · have htn : gaussJacobiLobattoNode α β n ⟨n, by omega⟩ =
        -gaussJacobiLobattoNode β α n ⟨1, by omega⟩ := by
      rw [gaussJacobiLobattoNode_eq_neg_rev hα hβ n ⟨n, by omega⟩, hrev_n]
    have hdel : lobattoDelta α β n ⟨n, by omega⟩ = lobattoDelta β α n 0 := by
      rw [lobattoDelta_apply, lobattoDelta_apply]
      have hs1 : (⟨n, by omega⟩ : Fin (n + 1)).succ = Fin.last (n + 1) := by ext; simp
      have hc1 : (⟨n, by omega⟩ : Fin (n + 1)).castSucc = ⟨n, by omega⟩ := rfl
      have hs0 : (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ := rfl
      have hc0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
      rw [hs1, hc1, hs0, hc0, gaussJacobiLobattoNode_last, gaussJacobiLobattoNode_zero, htn]
      ring
    have hwt : jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) =
        jacobiWeight β α (gaussJacobiLobattoNode β α n ⟨1, by omega⟩) := by
      rw [htn, jacobiWeight_def, jacobiWeight_def, sub_neg_eq_add,
        show (1 : ℝ) + -gaussJacobiLobattoNode β α n ⟨1, by omega⟩ =
          1 - gaussJacobiLobattoNode β α n ⟨1, by omega⟩ by ring, mul_comm]
    rw [hdel, hwt]

/-- Uniform `Θ(n^{-(2α + 2)})` two-sided bounds on `Δt_n * w^{α,β}(t_n)` for `-1 < α`, `-1 < β`,
and `n ≥ 1`. -/
theorem lobatto_delta_last_mul_weight_bounds {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c / (n : ℝ) ^ (2 * α + 2) ≤
        lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) ∧
      lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) ≤
        C / (n : ℝ) ^ (2 * α + 2) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := lobatto_delta_zero_mul_weight_bounds hβ hα
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  rw [(lobatto_last_reflection hα hβ hn).2]
  exact hbd n hn

/-- Uniform two-sided equivalence `w_{n + 1} ≍ Δt_n * w^{α,β}(t_n)` for the right endpoint
Gauss–Jacobi–Lobatto weight (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem lobatto_weight_last_bounds_delta_mul_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      c * (lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)) ≤
        gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ∧
      gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤
        C * (lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := lobatto_weight_zero_bounds_delta_mul_weight hβ hα
  refine ⟨c, hc, C, hC, fun n hn ↦ ?_⟩
  obtain ⟨hw_eq, hd_eq⟩ := lobatto_last_reflection hα hβ hn
  rw [hw_eq, hd_eq]
  exact hbd n hn

/-- Uniform upper bound `w_{n + 1} ≤ C * Δt_n * w^{α,β}(t_n)` for the right endpoint
Gauss–Jacobi–Lobatto weight (`-1 < α`, `-1 < β`, `n ≥ 1`). -/
theorem lobatto_weight_last_le_delta_mul_weight {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤
        C * lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) := by
  obtain ⟨_, _, C, hC, hbd⟩ := lobatto_weight_last_bounds_delta_mul_weight hα hβ
  exact ⟨C, hC, fun n hn ↦ by simpa [mul_assoc] using (hbd n hn).2⟩

/-- Unified Gauss–Jacobi–Lobatto node–weight bounds: for `-1 < α` and `-1 < β`, there exist
positive constants `c, C` independent of `n` such that for every `n ≥ 1`,
`w_0 ≤ C * Δt_0 * w^{α,β}(t_1)`, `w_k ≍ Δt_k * w^{α,β}(t_k)` (`1 ≤ k < n`),
`w_n ≍ Δt_{n - 1} * w^{α,β}(t_n)`, and `w_{n + 1} ≤ C * Δt_n * w^{α,β}(t_n)`. -/
theorem lobatto_node_weight_relations {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n,
      gaussJacobiLobattoWeight α β n 0 ≤
        C * lobattoDelta α β n 0 *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨1, by omega⟩) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ hkn : k < n,
        c * (lobattoDelta α β n ⟨k, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩)) ≤
          gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ∧
        gaussJacobiLobattoWeight α β n ⟨k, by omega⟩ ≤
          C * (lobattoDelta α β n ⟨k, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨k, by omega⟩))) ∧
      (c * (lobattoDelta α β n ⟨n - 1, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩)) ≤
        gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ ∧
        gaussJacobiLobattoWeight α β n ⟨n, by omega⟩ ≤
          C * (lobattoDelta α β n ⟨n - 1, by omega⟩ *
            jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩))) ∧
      gaussJacobiLobattoWeight α β n (Fin.last (n + 1)) ≤
        C * lobattoDelta α β n ⟨n, by omega⟩ *
          jacobiWeight α β (gaussJacobiLobattoNode α β n ⟨n, by omega⟩) := by
  obtain ⟨C₀, _, h0⟩ := lobatto_weight_zero_le_delta_mul_weight hα hβ
  obtain ⟨ci, hci, Ci, hCi, hi⟩ := lobatto_weight_interior_bounds_delta_mul_weight hα hβ
  obtain ⟨C₁, _, h1⟩ := lobatto_weight_last_le_delta_mul_weight hα hβ
  let C : ℝ := max Ci (max C₀ C₁)
  refine ⟨ci, hci, C, lt_of_lt_of_le hCi (le_max_left _ _), fun n hn ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hnn := mul_nonneg (lobattoDelta_pos hα hβ n 0).le
      (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨1, by omega⟩))
    have hle : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact (h0 n hn).trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn)
  · intro k hk1 hkn
    obtain ⟨hlo, hhi⟩ := (hi n hn).1 k hk1 hkn
    have hnn := mul_nonneg (lobattoDelta_pos hα hβ n ⟨k, by omega⟩).le
      (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨k, by omega⟩))
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)⟩
  · obtain ⟨hlo, hhi⟩ := (hi n hn).2
    have hnn := mul_nonneg (lobattoDelta_pos hα hβ n ⟨n - 1, by omega⟩).le
      (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨n, by omega⟩))
    exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)⟩
  · have hnn := mul_nonneg (lobattoDelta_pos hα hβ n ⟨n, by omega⟩).le
      (jacobiWeight_nonneg α β (gaussJacobiLobattoNode_mem_Icc hα hβ n ⟨n, by omega⟩))
    have hle : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    exact (h1 n hn).trans (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn)

/-! ### Concrete Intended-Domain Witnesses -/

/-- Explicit non-degenerate asymmetric 3-point (`n = 1`, `α = 1`, `β = 0`) Gauss–Jacobi–Lobatto
nodes, spacings, weights, and degree-3 polynomial exactness. -/
theorem lobatto_one_zero_one_witness :
    gaussJacobiLobattoNode 1 0 1 0 = -1 ∧
      gaussJacobiLobattoNode 1 0 1 1 = -1 / 5 ∧
      gaussJacobiLobattoNode 1 0 1 2 = 1 ∧
      lobattoDelta 1 0 1 0 = 4 / 5 ∧
      lobattoDelta 1 0 1 1 = 6 / 5 ∧
      gaussJacobiLobattoWeight 1 0 1 0 = 1 / 2 ∧
      gaussJacobiLobattoWeight 1 0 1 1 = 25 / 18 ∧
      gaussJacobiLobattoWeight 1 0 1 2 = 1 / 9 ∧
      gaussJacobiLobattoError 1 0 1 (fun t ↦ (X ^ 3 : ℝ[X]).eval t) = 0 := by
  have ht0 : gaussJacobiLobattoNode 1 0 1 0 = -1 := gaussJacobiLobattoNode_zero 1 0 1
  have ht2 : gaussJacobiLobattoNode 1 0 1 2 = 1 := gaussJacobiLobattoNode_last 1 0 1
  have ht1 : gaussJacobiLobattoNode 1 0 1 1 = -1 / 5 := by
    have hev := eval_jacobiPoly_gaussJacobiLobattoNode_interior (α := 1) (β := 0)
      (by norm_num) (by norm_num) 1 0
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num, jacobiPoly_one] at hev
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    change (2 + 1 + 2) / 2 * gaussJacobiLobattoNode 1 0 1 1 + (2 - 1) / 2 = 0 at hev
    linarith
  have hd0 : lobattoDelta 1 0 1 0 = 4 / 5 := by
    rw [lobattoDelta_apply]
    change gaussJacobiLobattoNode 1 0 1 1 - gaussJacobiLobattoNode 1 0 1 0 = 4 / 5
    linarith
  have hd1 : lobattoDelta 1 0 1 1 = 6 / 5 := by
    rw [lobattoDelta_apply]
    change gaussJacobiLobattoNode 1 0 1 2 - gaussJacobiLobattoNode 1 0 1 1 = 6 / 5
    linarith
  have hw0 : gaussJacobiLobattoWeight 1 0 1 0 = 1 / 2 := by
    have hsucc := gaussJacobiLobattoWeight_zero_succ (α := 1) (β := 0)
      (by norm_num) (by norm_num) 0
    rw [gaussJacobiLobattoWeight_one_zero_zero.1] at hsucc
    push_cast at hsucc
    linarith
  have hw2 : gaussJacobiLobattoWeight 1 0 1 2 = 1 / 9 := by
    change gaussJacobiLobattoWeight 1 0 1 (Fin.last 2) = 1 / 9
    rw [gaussJacobiLobattoWeight_last_eq_gamma (by norm_num) (by norm_num) 1]
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG3 : Real.Gamma 3 = 2 := by simp
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hG5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    push_cast
    norm_num [hG2, hG3, hG4, hG5]
  have hw1 : gaussJacobiLobattoWeight 1 0 1 1 = 25 / 18 := by
    have hsum := sum_gaussJacobiLobattoWeight_eq_integral (α := 1) (β := 0)
      (by norm_num) (by norm_num) 1
    rw [Fin.sum_univ_three, hw0, hw2] at hsum
    have hint : ∫ t in (-1 : ℝ)..1, jacobiWeight 1 0 t = 2 := by
      have h0 := sum_gaussJacobiLobattoWeight_eq_integral (α := 1) (β := 0)
        (by norm_num) (by norm_num) 0
      rw [Fin.sum_univ_two, gaussJacobiLobattoWeight_one_zero_zero.1,
        gaussJacobiLobattoWeight_one_zero_zero.2] at h0
      linarith
    linarith
  have herr : gaussJacobiLobattoError 1 0 1 (fun t ↦ (X ^ 3 : ℝ[X]).eval t) = 0 :=
    lobatto_exactness (by norm_num) (by norm_num) 1 (by simp)
  exact ⟨ht0, ht1, ht2, hd0, hd1, hw0, hw1, hw2, herr⟩

/-- Non-degenerate asymmetric 4-point (`n = 2`, `α = 1 / 2`, `β = -1 / 2`) witness exercising all
four branches (`k = 0`, `1 ≤ k < n` at `k = 1`, `k = n = 2`, and `k = n + 1 = 3`) of
`lobatto_node_weight_relations` with strictly positive weights and spacings. -/
theorem lobatto_half_neg_half_two_witness :
    (∀ j : Fin 4, 0 < gaussJacobiLobattoWeight (1 / 2) (-(1 / 2)) 2 j) ∧
      (∀ k : Fin 3, 0 < lobattoDelta (1 / 2) (-(1 / 2)) 2 k) ∧
      ∃ c > 0, ∃ C > 0,
        gaussJacobiLobattoWeight (1 / 2) (-(1 / 2)) 2 0 ≤
          C * lobattoDelta (1 / 2) (-(1 / 2)) 2 0 *
            jacobiWeight (1 / 2) (-(1 / 2)) (gaussJacobiLobattoNode (1 / 2) (-(1 / 2)) 2 1) ∧
        c * (lobattoDelta (1 / 2) (-(1 / 2)) 2 1 *
            jacobiWeight (1 / 2) (-(1 / 2)) (gaussJacobiLobattoNode (1 / 2) (-(1 / 2)) 2 1)) ≤
          gaussJacobiLobattoWeight (1 / 2) (-(1 / 2)) 2 1 ∧
        c * (lobattoDelta (1 / 2) (-(1 / 2)) 2 1 *
            jacobiWeight (1 / 2) (-(1 / 2)) (gaussJacobiLobattoNode (1 / 2) (-(1 / 2)) 2 2)) ≤
          gaussJacobiLobattoWeight (1 / 2) (-(1 / 2)) 2 2 ∧
        gaussJacobiLobattoWeight (1 / 2) (-(1 / 2)) 2 3 ≤
          C * lobattoDelta (1 / 2) (-(1 / 2)) 2 2 *
            jacobiWeight (1 / 2) (-(1 / 2)) (gaussJacobiLobattoNode (1 / 2) (-(1 / 2)) 2 2) := by
  have hα : (-1 : ℝ) < 1 / 2 := by norm_num
  have hβ : (-1 : ℝ) < -(1 / 2) := by norm_num
  refine ⟨fun j ↦ gaussJacobiLobattoWeight_pos hα hβ 2 j,
    fun k ↦ lobattoDelta_pos hα hβ 2 k, ?_⟩
  obtain ⟨c, hc, C, hC, hrel⟩ := lobatto_node_weight_relations hα hβ
  obtain ⟨h0, hint, hn, hlast⟩ := hrel 2 (by omega)
  have h1 := (hint 1 le_rfl (by omega)).1
  exact ⟨c, hc, C, hC, h0, h1, hn.1, hlast⟩

end Papers.arxiv_2201_08454
end
