module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of a Certain Class of Spherical Designs", arXiv:2212.04594,
   https://arxiv.org/abs/2212.04594. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import Papers.arxiv_2212_04594.Defs

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Gegenbauer Quadrature and Characterization of Spherical Designs

Formalizes the zonal probability weight $w_d$, the $0$-th Gegenbauer coefficient $a_0(q)$,
orthogonality and zeros of the normalized Gegenbauer polynomials $P_n^{(d)}$, and the
Delsarte–Goethals–Seidel characterization of spherical $n$-designs (Theorem 7.1) from Sergiy
Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
(`arXiv:2212.04594`).

## Main declarations

* `Papers.arxiv_2212_04594.sphereWeight`,
  `Papers.arxiv_2212_04594.zerothGegenbauerCoeff`,
  `Papers.arxiv_2212_04594.gegenbauerRoot`,
  `Papers.arxiv_2212_04594.sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly`,
  `Papers.arxiv_2212_04594.integral_sphericalGegenbauerPoly_mul_sphereWeight_eq_zero`,
  `Papers.arxiv_2212_04594.zerothGegenbauerCoeff_mul_sphericalGegenbauerPoly_eq_zero`,
  `Papers.arxiv_2212_04594.eval_sphericalGegenbauerPoly_two`,
  `Papers.arxiv_2212_04594.eval_sphericalGegenbauerPoly_three`.
* `Papers.arxiv_2212_04594.isSphericalDesignSet_iff_innerPotential_eq_const`,
  `Papers.arxiv_2212_04594.isSphericalDesignSet_iff_sum_gegenbauer_eq_zero`,
  `Papers.arxiv_2212_04594.sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd`.

## Source correspondence

* `main.tex` (`arXiv:2212.04594`):
  - Section 2 (, equation `\eqref{fund}`): `sphereWeight`,
    `zerothGegenbauerCoeff`, `gegenbauerRoot`,
    `integral_sphericalGegenbauerPoly_mul_sphereWeight_eq_zero`.
  - Section 7, Theorem 7.1: `isSphericalDesignSet_iff_innerPotential_eq_const`,
    `isSphericalDesignSet_iff_sum_gegenbauer_eq_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_04594

open Finset MeasureTheory Metric Polynomial Set TauCeti TauCeti.Probability
open scoped InnerProductSpace

/-! ### 1. Zonal Weight, $0$-th Gegenbauer Coefficient, and Gegenbauer Polynomials -/

/-- The normalized zonal probability density $w_d(t) = \gamma_d (1 - t^2)^{d/2 - 1}$ on
$[-1, 1]$ corresponding to the uniform surface measure on $S^d \subset \mathbb{R}^{d+1}$. -/
def sphereWeight (d : ℕ) (t : ℝ) : ℝ :=
  (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
    (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)

/-- Definitional unfolding of `sphereWeight`. -/
theorem sphereWeight_def (d : ℕ) (t : ℝ) :
    sphereWeight d t =
      (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) := by rfl

/-- Positivity of `sphereWeight d t` for `t ∈ (-1, 1)`. -/
theorem sphereWeight_pos (d : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < sphereWeight d t := by
  rw [sphereWeight_def]
  exact mul_pos (div_pos (TauCeti.roundSphereVolume_pos (d - 1)) (TauCeti.roundSphereVolume_pos d))
    (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _)

/-- Nonnegativity of `sphereWeight d t` for `t ∈ [-1, 1]`. -/
theorem sphereWeight_nonneg (d : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ sphereWeight d t := by
  rw [sphereWeight_def]
  exact mul_nonneg
    (div_nonneg (TauCeti.roundSphereVolume_pos (d - 1)).le (TauCeti.roundSphereVolume_pos d).le)
    (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)

private lemma one_sub_sq_rpow_eq_jacobi {d : ℕ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) =
      (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1) := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht.2
  have h2 : 0 < 1 + t := by linarith [ht.1]
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring, Real.mul_rpow h1.le h2.le,
    show ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 - 1 by ring]

private lemma intervalIntegrable_mul_one_sub_sq_rpow {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ g t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) volume (-1) 1 := by
  have hbase : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr <| by
      have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr (by omega))
      simpa [show (d : ℝ) / 2 - 1 = ((d : ℝ) - 2) / 2 by ring] using
        TauCeti.integrableOn_Ioo_one_sub_sq_rpow hd_pos
  have hg' : ContinuousOn g (Set.uIcc (-1 : ℝ) 1) := by rwa [Set.uIcc_of_le (by norm_num)]
  simpa [mul_comm] using hbase.continuousOn_mul hg'

/-- For `d ≥ 1`, any function continuous on `[-1, 1]` is interval integrable against
`sphereWeight d`. -/
theorem intervalIntegrable_mul_sphereWeight {d : ℕ} (hd : 1 ≤ d) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ g t * sphereWeight d t) volume (-1) 1 := by
  have hrew : (fun t : ℝ ↦ g t * sphereWeight d t) = fun t ↦
      (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        (g t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
    funext t; rw [sphereWeight_def]; ring
  rw [hrew]
  exact (intervalIntegrable_mul_one_sub_sq_rpow hd hg).const_mul _

/-- Zonal integration identity on `EuclideanSphere (d + 1)` (`d ≥ 1`): integrating a continuous
zonal function $y \mapsto g(\langle x, y \rangle)$ against `uniformSphereMeasure` equals
$\int_{-1}^1 g(t) w_d(t)\,dt$. -/
theorem integral_sphere_comp_inner_eq_intervalIntegral {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSphere (d + 1)) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    ∫ y : EuclideanSphere (d + 1),
        g ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
      ∫ t in (-1 : ℝ)..1, g t * sphereWeight d t := by
  have hto := MvPolynomial.integral_toSphere_comp_inner hd x
    (intervalIntegrable_mul_one_sub_sq_rpow hd hg)
  rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure,
    integral_smul_measure, ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos d).le,
    smul_eq_mul] at hto
  have hpos : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  have hrew : (fun t : ℝ ↦ g t * sphereWeight d t) = fun t ↦
      (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        (g t * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) := by
    funext t; rw [sphereWeight_def]; ring
  rw [hrew, intervalIntegral.integral_const_mul, div_mul_eq_mul_div, ← hto,
    mul_div_cancel_left₀ _ hpos]

/-- For `d ≥ 1`, `sphereWeight d` integrates to `1` on `[-1, 1]`. -/
theorem integral_sphereWeight_eq_one {d : ℕ} (hd : 1 ≤ d) :
    ∫ t in (-1 : ℝ)..1, sphereWeight d t = 1 := by
  let x₀ : EuclideanSphere (d + 1) :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h := integral_sphere_comp_inner_eq_intervalIntegral hd x₀ (g := fun _ ↦ 1) continuousOn_const
  simpa using h.symm

/-- The $0$-th Gegenbauer coefficient $a_0(q) = \int_{-1}^1 q(t) w_d(t)\,dt$ of a univariate
polynomial $q \in \mathbb{R}[X]$ for $S^d$. -/
def zerothGegenbauerCoeff (d : ℕ) (q : ℝ[X]) : ℝ :=
  ∫ t in (-1 : ℝ)..1, q.eval t * sphereWeight d t

/-- Definitional unfolding of `zerothGegenbauerCoeff`. -/
theorem zerothGegenbauerCoeff_def (d : ℕ) (q : ℝ[X]) :
    zerothGegenbauerCoeff d q = ∫ t in (-1 : ℝ)..1, q.eval t * sphereWeight d t := by rfl

/-- Evaluation of `zerothGegenbauerCoeff` at the constant polynomial `1` equals `1` (`d ≥ 1`). -/
@[simp]
theorem zerothGegenbauerCoeff_one {d : ℕ} (hd : 1 ≤ d) : zerothGegenbauerCoeff d 1 = 1 := by
  simpa [zerothGegenbauerCoeff_def] using integral_sphereWeight_eq_one hd

/-- Evaluation of `zerothGegenbauerCoeff` at `0` equals `0`. -/
@[simp]
theorem zerothGegenbauerCoeff_zero (d : ℕ) : zerothGegenbauerCoeff d 0 = 0 := by
  simp [zerothGegenbauerCoeff_def]

/-- Additivity of `zerothGegenbauerCoeff d` (`d ≥ 1`). -/
theorem zerothGegenbauerCoeff_add {d : ℕ} (hd : 1 ≤ d) (p q : ℝ[X]) :
    zerothGegenbauerCoeff d (p + q) = zerothGegenbauerCoeff d p + zerothGegenbauerCoeff d q := by
  rw [zerothGegenbauerCoeff_def, zerothGegenbauerCoeff_def, zerothGegenbauerCoeff_def]
  have hp := intervalIntegrable_mul_sphereWeight hd p.continuous.continuousOn
  have hq := intervalIntegrable_mul_sphereWeight hd q.continuous.continuousOn
  rw [← intervalIntegral.integral_add hp hq]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [add_mul]

/-- Scalar linearity of `zerothGegenbauerCoeff d`. -/
theorem zerothGegenbauerCoeff_C_mul (d : ℕ) (c : ℝ) (q : ℝ[X]) :
    zerothGegenbauerCoeff d (C c * q) = c * zerothGegenbauerCoeff d q := by
  rw [zerothGegenbauerCoeff_def, zerothGegenbauerCoeff_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [mul_assoc]

/-- Integral of a univariate polynomial in the inner product $\langle x, y \rangle$ over
`EuclideanSphere (d + 1)` equals `zerothGegenbauerCoeff d q`. -/
theorem integral_eval_inner_eq_zerothGegenbauerCoeff {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSphere (d + 1)) (q : ℝ[X]) :
    ∫ y : EuclideanSphere (d + 1),
        q.eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
      zerothGegenbauerCoeff d q :=
  integral_sphere_comp_inner_eq_intervalIntegral hd x q.continuous.continuousOn

/-- Strict positivity of `zerothGegenbauerCoeff d q` when `q ≥ 0` on `[-1, 1]` and `q(t₀) > 0`
at some point `t₀ ∈ (-1, 1)`. -/
theorem zerothGegenbauerCoeff_pos_of_nonneg {d : ℕ} (hd : 1 ≤ d) {q : ℝ[X]}
    (hnn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ q.eval t) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < q.eval t₀) : 0 < zerothGegenbauerCoeff d q := by
  let i₀ : Fin (d + 1) := 0
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single i₁ 1
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁, hi₀₁]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  let x₀ : EuclideanSphere (d + 1) := ⟨e₀, mem_sphere_zero_iff_norm.mpr (by simp [e₀])⟩
  let y₀v : EuclideanSpace ℝ (Fin (d + 1)) := t₀ • e₀ + Real.sqrt (1 - t₀ ^ 2) • e₁
  have hy₀_norm : ‖y₀v‖ = 1 := by
    have hsq : ‖y₀v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [y₀v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he₀₀, he₁₁, he₀₁, he₁₀]
      nlinarith [Real.mul_self_sqrt (show 0 ≤ 1 - t₀ ^ 2 by nlinarith [ht₀.1, ht₀.2])]
    nlinarith [norm_nonneg y₀v]
  let y₀ : EuclideanSphere (d + 1) := ⟨y₀v, mem_sphere_zero_iff_norm.mpr hy₀_norm⟩
  have hxy₀ : ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
      t₀ := by
    change ⟪e₀, t₀ • e₀ + Real.sqrt (1 - t₀ ^ 2) • e₁⟫_ℝ = t₀
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, he₀₀, he₀₁]; ring
  rw [← integral_eval_inner_eq_zerothGegenbauerCoeff hd x₀ q]
  let f : EuclideanSphere (d + 1) → ℝ := fun y ↦
    q.eval ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
  have hf_cont : Continuous f :=
    q.continuous.comp (continuous_const.inner continuous_subtype_val)
  have hf_nn : ∀ y : EuclideanSphere (d + 1), 0 ≤ f y := fun y ↦ hnn _ (inner_mem_Icc x₀ y)
  have hf_int : Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn_int : 0 ≤ ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_nonneg hf_nn
  refine lt_of_le_of_ne hnn_int fun hzero ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hzero.symm
  have hall := Quadrature.eq_zero_of_continuous_ae_eq_zero hf_cont
    (by rwa [Quadrature.sphereProbMeasure_def])
  have h0 : f y₀ = 0 := hall y₀
  simp only [f, hxy₀] at h0
  linarith

/-- Lift a univariate polynomial $q \in \mathbb{R}[X]$ and unit vector $y \in S^{D-1}$ to a
multivariate polynomial $Q \in \mathbb{R}[X_0, \dots, X_{D-1}]$ of total degree $\le \deg q$
satisfying `sphereEval Q x = q.eval ⟪y, x⟫`. -/
theorem exists_mvPoly_eval_inner {D : ℕ} (y : EuclideanSphere D) (q : ℝ[X]) :
    ∃ Q : MvPolynomial (Fin D) ℝ, Q.totalDegree ≤ q.natDegree ∧
      ∀ x : EuclideanSphere D,
        MvPolynomial.sphereEval Q x =
          q.eval ⟪(y : EuclideanSpace ℝ (Fin D)), (x : EuclideanSpace ℝ (Fin D))⟫_ℝ := by
  let lin : MvPolynomial (Fin D) ℝ := ∑ i : Fin D, MvPolynomial.C (y.1 i) * MvPolynomial.X i
  have hlin_deg : lin.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]))
  refine ⟨Polynomial.aeval lin q, ?_, fun x ↦ ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hk_le : k ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    exact (Nat.mul_le_mul_left k hlin_deg).trans (by simpa using hk_le)
  · rw [MvPolynomial.sphereEval_apply, ← MvPolynomial.aeval_eq_eval,
      ← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
    congr 1
    simp only [lin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma finrank_harmonicSubmodule_pos {d : ℕ} (hd : 1 ≤ d) (l : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ l) := by
  rcases l with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]; simp
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]; simp
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hlt : (d + 1).multichoose e < (d + 1).multichoose (e + 2) := by
      rw [Nat.multichoose_eq, Nat.multichoose_eq]
      have h1 : (d + 1 + e - 1).choose e < (d + 1 + (e + 1) - 1).choose (e + 1) := by
        rw [show d + 1 + e - 1 = d + e by omega, show d + 1 + (e + 1) - 1 = d + e + 1 by omega,
          Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
      have h2 : (d + 1 + (e + 1) - 1).choose (e + 1) <
          (d + 1 + (e + 2) - 1).choose (e + 2) := by
        rw [show d + 1 + (e + 1) - 1 = d + e + 1 by omega,
          show d + 1 + (e + 2) - 1 = d + e + 2 by omega, Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
      exact h1.trans h2
    omega

/-- Orthogonality of `Polynomial.sphericalGegenbauerPoly ℝ (d + 1) i` and
`Polynomial.sphericalGegenbauerPoly ℝ (d + 1) j` for `i ≠ j` under `sphereWeight d` (`d ≥ 1`). -/
theorem integral_sphericalGegenbauerPoly_mul_sphereWeight_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {i j : ℕ} (hij : i ≠ j) :
    ∫ t in (-1 : ℝ)..1,
      (sphericalGegenbauerPoly ℝ (d + 1) i).eval t *
        (sphericalGegenbauerPoly ℝ (d + 1) j).eval t * sphereWeight d t = 0 := by
  let x₀ : EuclideanSphere (d + 1) :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hdim_pos : ∀ l : ℕ,
      0 < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ l) : ℝ) :=
    fun l ↦ Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos hd l)
  have h1 : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ i) : ℝ) *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ j) : ℝ) *
      ∫ t in (-1 : ℝ)..1, (sphericalGegenbauerPoly ℝ (d + 1) i).eval t *
        (sphericalGegenbauerPoly ℝ (d + 1) j).eval t * sphereWeight d t = 0 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (sphericalGegenbauerPoly ℝ (d + 1) i).eval t *
        (sphericalGegenbauerPoly ℝ (d + 1) j).eval t) (Icc (-1 : ℝ) 1) :=
      ((sphericalGegenbauerPoly ℝ (d + 1) i).continuous.mul
        (sphericalGegenbauerPoly ℝ (d + 1) j).continuous).continuousOn
    rw [← integral_sphere_comp_inner_eq_intervalIntegral hd x₀ hcont, ← integral_const_mul]
    have hfun : (fun y : EuclideanSphere (d + 1) ↦
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ i) : ℝ) *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ j) : ℝ) *
            ((sphericalGegenbauerPoly ℝ (d + 1) i).eval
                ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ *
              (sphericalGegenbauerPoly ℝ (d + 1) j).eval
                ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ)) =
        fun y : EuclideanSphere (d + 1) ↦
          (MvPolynomial.zonalHarmonic i x₀ : C(EuclideanSphere (d + 1), ℝ)) y *
            (MvPolynomial.zonalHarmonic j x₀ : C(EuclideanSphere (d + 1), ℝ)) y := by
      funext y
      rw [InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
            (by omega : 2 ≤ d + 1) i x₀ y,
          InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
            (by omega : 2 ≤ d + 1) j x₀ y,
          real_inner_comm (y : EuclideanSpace ℝ (Fin (d + 1)))
            (x₀ : EuclideanSpace ℝ (Fin (d + 1)))]
      ring
    rw [hfun]
    have horth := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin (d + 1)) hij
      (MvPolynomial.sphericalHarmonicEquivLp i (MvPolynomial.zonalHarmonic i x₀))
      (MvPolynomial.sphericalHarmonicEquivLp j (MvPolynomial.zonalHarmonic j x₀))
    simp only [Submodule.coe_subtypeₗᵢ, L2.inner_def] at horth
    refine (integral_congr_ae ?_).trans horth
    filter_upwards [(MvPolynomial.zonalHarmonic i x₀ : C(_, ℝ)).coeFn_toAEEqFun _,
      (MvPolynomial.zonalHarmonic j x₀ : C(_, ℝ)).coeFn_toAEEqFun _] with y hy1 hy2
    simp [hy1, hy2, mul_comm]
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (hdim_pos i).ne' (hdim_pos j).ne')

/-- Bridge identifying `Polynomial.sphericalGegenbauerPoly ℝ (d + 1) n` as the value-1 normalized
scalar multiple of `Polynomial.ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) n` for all `d ≥ 1`. -/
theorem sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    sphericalGegenbauerPoly ℝ (d + 1) n =
      C ((ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) n).eval 1)⁻¹ *
        ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) n := by
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hlam : -1 / 2 < lam := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    dsimp only [lam]; linarith
  have hα : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hsub : lam - (2 : ℝ)⁻¹ = (d : ℝ) / 2 - 1 := by dsimp only [lam]; ring
  set P := sphericalGegenbauerPoly ℝ (d + 1) n
  set U := ultrasphericalPoly ℝ lam n
  have hP_orth : ∀ Q : ℝ[X], Q.degree < n →
      ∫ t in (-1 : ℝ)..1, Q.eval t * P.eval t * sphereWeight d t = 0 := by
    intro Q hQ
    have hdeg_ind : ∀ m : ℕ, ∀ S : ℝ[X], S.natDegree ≤ m → S.degree < n →
        ∫ t in (-1 : ℝ)..1, S.eval t * P.eval t * sphereWeight d t = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro S hSm hSn
        by_cases hS0 : S = 0
        · simp [hS0]
        · have hdn : S.natDegree < n := by rwa [natDegree_lt_iff_degree_lt hS0]
          have hP_deg : (sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).natDegree = S.natDegree :=
            natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) S.natDegree
          have hP_ne : sphericalGegenbauerPoly ℝ (d + 1) S.natDegree ≠ 0 := fun h0 ↦ by
            have := congrArg (eval (1 : ℝ)) h0
            rw [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), eval_zero] at this
            exact one_ne_zero this
          have hlc : (sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).coeff S.natDegree ≠ 0 := by
            have h := leadingCoeff_ne_zero.mpr hP_ne
            rwa [leadingCoeff, hP_deg] at h
          set c := S.coeff S.natDegree /
            (sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).coeff S.natDegree
          set T := S - C c * sphericalGegenbauerPoly ℝ (d + 1) S.natDegree
          have hS_eq : S = T + C c * sphericalGegenbauerPoly ℝ (d + 1) S.natDegree := by
            dsimp only [T]; ring
          have hT_deg : T.degree < S.natDegree := by
            by_cases hT0 : T = 0
            · simp [hT0]
            · rw [degree_eq_natDegree hT0, Nat.cast_lt]
              have hT_le : T.natDegree ≤ S.natDegree :=
                (natDegree_sub_le _ _).trans
                  (max_le le_rfl ((natDegree_C_mul_le _ _).trans hP_deg.le))
              refine lt_of_le_of_ne hT_le fun heq ↦ ?_
              have hcoeff : T.coeff S.natDegree = 0 := by
                simp only [T, coeff_sub, coeff_C_mul, c, div_mul_cancel₀ _ hlc, sub_self]
              exact (leadingCoeff_ne_zero.mpr hT0) (by rw [leadingCoeff, heq]; exact hcoeff)
          have hT_int : ∫ t in (-1 : ℝ)..1, T.eval t * P.eval t * sphereWeight d t = 0 := by
            by_cases hT0 : T = 0
            · simp [hT0]
            · have hT_nat : T.natDegree < S.natDegree := (natDegree_lt_iff_degree_lt hT0).mpr hT_deg
              exact ih T.natDegree (lt_of_lt_of_le hT_nat hSm) T le_rfl
                (hT_deg.trans (Nat.cast_lt.mpr hdn))
          have hP_int : ∫ t in (-1 : ℝ)..1,
              (sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).eval t * P.eval t *
                sphereWeight d t = 0 :=
            integral_sphericalGegenbauerPoly_mul_sphereWeight_eq_zero hd hdn.ne
          have h1 : IntervalIntegrable (fun t : ℝ ↦ T.eval t * P.eval t * sphereWeight d t)
              volume (-1) 1 := by
            simpa [eval_mul] using
              intervalIntegrable_mul_sphereWeight hd (T * P).continuous.continuousOn
          have h2 : IntervalIntegrable (fun t : ℝ ↦ c *
              ((sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).eval t * P.eval t *
                sphereWeight d t)) volume (-1) 1 := by
            have hbase := intervalIntegrable_mul_sphereWeight hd
              ((sphericalGegenbauerPoly ℝ (d + 1) S.natDegree) * P).continuous.continuousOn
            simpa [eval_mul] using hbase.const_mul c
          rw [hS_eq]
          have hcongr : ∫ t in (-1 : ℝ)..1,
              (T + C c * sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).eval t *
                P.eval t * sphereWeight d t =
              (∫ t in (-1 : ℝ)..1, T.eval t * P.eval t * sphereWeight d t) +
                c * (∫ t in (-1 : ℝ)..1,
                  (sphericalGegenbauerPoly ℝ (d + 1) S.natDegree).eval t * P.eval t *
                    sphereWeight d t) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp [eval_add, eval_mul]; ring
          rw [hcongr, hT_int, hP_int, mul_zero, add_zero]
    exact hdeg_ind Q.natDegree Q le_rfl hQ
  have hU_orth : ∀ Q : ℝ[X], Q.degree < n →
      ∫ t in (-1 : ℝ)..1, Q.eval t * U.eval t * sphereWeight d t = 0 := by
    intro Q hQ
    have hj := integral_jacobiWeight_mul_poly_eq_zero hα hα n hQ
    have hconst : ∫ t in (-1 : ℝ)..1, Q.eval t * U.eval t * sphereWeight d t =
        (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
          ∫ t in (-1 : ℝ)..1, (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
            Q.eval t * (jacobiPoly ℝ ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) n).eval t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(volume : Measure ℝ).ae_ne (-1), (volume : Measure ℝ).ae_ne 1] with t _ h1 ht
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have ht_oo : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
      dsimp only [U]
      rw [ultrasphericalPoly_def, hsub, sphereWeight_def, one_sub_sq_rpow_eq_jacobi ht_oo]
      ring
    rw [hconst, hj, mul_zero]
  have hP_deg : P.natDegree = n := natDegree_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1) n
  have hU_deg : U.natDegree = n := natDegree_ultrasphericalPoly hlam n
  have hU_lc : U.coeff n ≠ 0 := by
    rw [← hU_deg]; exact leadingCoeff_ne_zero.mpr (ultrasphericalPoly_ne_zero hlam n)
  set α := P.coeff n / U.coeff n
  set S := P - C α * U
  have hS_deg : S.degree < n := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · rw [degree_eq_natDegree hS0, Nat.cast_lt]
      have hS_le : S.natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le hP_deg.le ((natDegree_C_mul_le _ _).trans hU_deg.le))
      refine lt_of_le_of_ne hS_le fun heq ↦ ?_
      have hcoeff : S.coeff n = 0 := by
        simp only [S, coeff_sub, coeff_C_mul, α, div_mul_cancel₀ _ hU_lc, sub_self]
      exact (leadingCoeff_ne_zero.mpr hS0) (by rw [leadingCoeff, heq]; exact hcoeff)
  have hS_sq_zero : zerothGegenbauerCoeff d (S * S) = 0 := by
    rw [zerothGegenbauerCoeff_def]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ S.eval t * P.eval t * sphereWeight d t)
        volume (-1) 1 := by
      simpa [eval_mul] using intervalIntegrable_mul_sphereWeight hd (S * P).continuous.continuousOn
    have h2 : IntervalIntegrable (fun t : ℝ ↦ α * (S.eval t * U.eval t * sphereWeight d t))
        volume (-1) 1 := by
      simpa [eval_mul] using
        (intervalIntegrable_mul_sphereWeight hd (S * U).continuous.continuousOn).const_mul α
    have heq : ∫ t in (-1 : ℝ)..1, (S * S).eval t * sphereWeight d t =
        (∫ t in (-1 : ℝ)..1, S.eval t * P.eval t * sphereWeight d t) -
          α * (∫ t in (-1 : ℝ)..1, S.eval t * U.eval t * sphereWeight d t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [S, eval_mul, eval_sub]; ring
    rw [heq, hP_orth S hS_deg, hU_orth S hS_deg, mul_zero, sub_zero]
  have hS_zero : S = 0 := by
    by_contra hSne
    have hfin : (S.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    have hinf : (Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    obtain ⟨t₀, ht₀_oo, ht₀_not⟩ := (hinf.sdiff hfin).nonempty
    have hSt₀ : S.eval t₀ ≠ 0 := fun h0 ↦ ht₀_not (Multiset.mem_toFinset.mpr
      ((mem_roots hSne).mpr h0))
    have hpos : 0 < zerothGegenbauerCoeff d (S * S) :=
      zerothGegenbauerCoeff_pos_of_nonneg hd
        (fun t _ ↦ by simpa [eval_mul] using mul_self_nonneg (S.eval t))
        ht₀_oo (by simpa [eval_mul] using mul_self_pos.mpr hSt₀)
    linarith
  have hP_eq : P = C α * U := sub_eq_zero.mp hS_zero
  have hα_eq : α = (U.eval 1)⁻¹ := by
    have h1 := congrArg (eval (1 : ℝ)) hP_eq
    rw [eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1), eval_mul, eval_C] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm
  rw [hP_eq, hα_eq]

/-- For `d ≥ 1` and `1 ≤ k`, the $0$-th Gegenbauer coefficient of $P_k^{(d)}$ vanishes. -/
theorem zerothGegenbauerCoeff_sphericalGegenbauerPoly_eq_zero {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) : zerothGegenbauerCoeff d (sphericalGegenbauerPoly ℝ (d + 1) k) = 0 := by
  have h := integral_sphericalGegenbauerPoly_mul_sphereWeight_eq_zero hd
    (i := 0) (j := k) (by omega)
  simpa [zerothGegenbauerCoeff_def, sphericalGegenbauerPoly_zero] using h

/-- Orthogonality of $P_m^{(d)}$ against every polynomial of degree `< m` under `sphereWeight d`. -/
theorem zerothGegenbauerCoeff_mul_sphericalGegenbauerPoly_eq_zero {d m : ℕ} (hd : 1 ≤ d)
    {q : ℝ[X]} (hq : q.degree < m) :
    zerothGegenbauerCoeff d (q * sphericalGegenbauerPoly ℝ (d + 1) m) = 0 := by
  rw [zerothGegenbauerCoeff_def, sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly hd m]
  set lam : ℝ := ((d : ℝ) - 1) / 2
  have hα : -1 < (d : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have hsub : lam - (2 : ℝ)⁻¹ = (d : ℝ) / 2 - 1 := by dsimp only [lam]; ring
  have hj := integral_jacobiWeight_mul_poly_eq_zero hα hα m hq
  have hconst : ∫ t in (-1 : ℝ)..1,
      (q * (C ((ultrasphericalPoly ℝ lam m).eval 1)⁻¹ *
        ultrasphericalPoly ℝ lam m)).eval t * sphereWeight d t =
      ((TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        ((ultrasphericalPoly ℝ lam m).eval 1)⁻¹) *
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 + t) ^ ((d : ℝ) / 2 - 1) *
          q.eval t * (jacobiPoly ℝ ((d : ℝ) / 2 - 1) ((d : ℝ) / 2 - 1) m).eval t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (-1), (volume : Measure ℝ).ae_ne 1] with t _ h1 ht
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have ht_oo : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
    rw [eval_mul, eval_mul, eval_C, ultrasphericalPoly_def, hsub,
      sphereWeight_def, one_sub_sq_rpow_eq_jacobi ht_oo]
    ring
  rw [hconst, hj, mul_zero]

/-- The $k$-th smallest zero $\kappa_k^m \in (-1, 1)$ of the Gegenbauer polynomial
$P_m^{(d)}$ for $S^d \subset \mathbb{R}^{d+1}$ ($k : \mathrm{Fin}\,m$). -/
def gegenbauerRoot (d m : ℕ) (k : Fin m) : ℝ :=
  Polynomial.gegenbauerZero (((d : ℝ) - 1) / 2) m k

/-- Definitional unfolding of `gegenbauerRoot`. -/
theorem gegenbauerRoot_def (d m : ℕ) (k : Fin m) :
    gegenbauerRoot d m k = Polynomial.gegenbauerZero (((d : ℝ) - 1) / 2) m k := by rfl

private lemma half_sub_one_gt_neg_half {d : ℕ} (hd : 1 ≤ d) :
    (-1 : ℝ) / 2 < ((d : ℝ) - 1) / 2 := by
  have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  linarith

/-- The zeros `gegenbauerRoot d m` are strictly increasing for `d ≥ 1`. -/
theorem strictMono_gegenbauerRoot {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    StrictMono (gegenbauerRoot d m) :=
  strictMono_gegenbauerZero (half_sub_one_gt_neg_half hd) m

/-- Every `gegenbauerRoot d m k` lies strictly inside `(-1, 1)` for `d ≥ 1`. -/
theorem gegenbauerRoot_mem_Ioo {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (k : Fin m) :
    gegenbauerRoot d m k ∈ Ioo (-1 : ℝ) 1 :=
  gegenbauerZero_mem_Ioo (half_sub_one_gt_neg_half hd) m k

/-- Every `gegenbauerRoot d m k` is a root of `sphericalGegenbauerPoly ℝ (d + 1) m` (`d ≥ 1`). -/
@[simp]
theorem eval_sphericalGegenbauerPoly_gegenbauerRoot {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (k : Fin m) :
    (sphericalGegenbauerPoly ℝ (d + 1) m).eval (gegenbauerRoot d m k) = 0 := by
  rw [sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly hd m, eval_mul, eval_C,
    gegenbauerRoot_def, eval_gegenbauerZero (half_sub_one_gt_neg_half hd) m k, mul_zero]

/-- Root membership characterization for `sphericalGegenbauerPoly ℝ (d + 1) m` (`d ≥ 1`). -/
theorem eval_sphericalGegenbauerPoly_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {m : ℕ} {x : ℝ} :
    (sphericalGegenbauerPoly ℝ (d + 1) m).eval x = 0 ↔ ∃ k : Fin m, gegenbauerRoot d m k = x := by
  have hlam := half_sub_one_gt_neg_half hd
  have hne : ((ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) m).eval 1)⁻¹ ≠ 0 :=
    inv_ne_zero (eval_one_ultrasphericalPoly_pos hlam m).ne'
  rw [sphericalGegenbauerPoly_eq_C_mul_ultrasphericalPoly hd m, eval_mul, eval_C,
    mul_eq_zero, or_iff_right hne]
  change (ultrasphericalPoly ℝ (((d : ℝ) - 1) / 2) m).IsRoot x ↔ _
  rw [← mem_roots (ultrasphericalPoly_ne_zero hlam m),
    mem_roots_ultrasphericalPoly_iff_exists_gegenbauerZero hlam]
  rfl

/-- Explicit formula $P_2^{(d)}(t) = \frac{d + 1}{d} t^2 - \frac{1}{d}$ for `d ≥ 1`. -/
theorem eval_sphericalGegenbauerPoly_two {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ (d + 1) 2).eval t =
      ((d : ℝ) + 1) / (d : ℝ) * t ^ 2 - 1 / (d : ℝ) := by
  have h := sphericalGegenbauerPoly_two ℝ (d + 1)
  have hval := congrArg (eval t) h
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, Nat.cast_add,
    Nat.cast_one] at hval
  apply mul_left_cancel₀ hd0
  rw [hval, show (d : ℝ) + 1 - 1 = (d : ℝ) by ring]
  field_simp [hd0]

/-- Explicit formula $P_3^{(d)}(t) = \frac{d + 3}{d} t^3 - \frac{3}{d} t$ for `d ≥ 1`. -/
theorem eval_sphericalGegenbauerPoly_three {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ (d + 1) 3).eval t =
      ((d : ℝ) + 3) / (d : ℝ) * t ^ 3 - 3 / (d : ℝ) * t := by
  have h := sphericalGegenbauerPoly_add_two ℝ (d + 1) 1
  have hval := congrArg (eval t) h
  simp only [eval_sub, eval_mul, eval_C, eval_X, sphericalGegenbauerPoly_one,
    eval_sphericalGegenbauerPoly_two hd t, Nat.cast_add, Nat.cast_one] at hval
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [hval]
  field_simp [hd0, hd1]; ring

/-- Explicit formula
$P_4^{(d)}(t) = \frac{(d + 5)(d + 3) t^4 - 6(d + 3) t^2 + 3}{d(d + 2)}$ for `d ≥ 1`. -/
theorem eval_sphericalGegenbauerPoly_four {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (sphericalGegenbauerPoly ℝ (d + 1) 4).eval t =
      (((d : ℝ) + 5) * ((d : ℝ) + 3) * t ^ 4 - 6 * ((d : ℝ) + 3) * t ^ 2 + 3) /
        ((d : ℝ) * ((d : ℝ) + 2)) := by
  have h := sphericalGegenbauerPoly_add_two ℝ (d + 1) 2
  have hval := congrArg (eval t) h
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_sphericalGegenbauerPoly_two hd t,
    eval_sphericalGegenbauerPoly_three hd t, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hval
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [hval, show (2 : ℝ) + ((d : ℝ) + 1) - 1 = (d : ℝ) + 2 by ring]
  field_simp [hd0, hd2]; ring

/-! ### 2. Delsarte–Goethals–Seidel Characterization of Spherical Designs (Theorem 7.1) -/

private lemma sum_zonalHarmonic_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {k : ℕ}
    (ω : Finset (EuclideanSphere (d + 1))) :
    (∑ x ∈ ω, MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) k
        (MvPolynomial.zonalHarmonic k x) = 0) ↔
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ x ∈ ω, ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
  set S : MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k :=
    ∑ x ∈ ω, MvPolynomial.sphericalHarmonicEquivLp k (MvPolynomial.zonalHarmonic k x)
  have hnorm : ⟪S, S⟫_ℝ =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) : ℝ) *
        ∑ x ∈ ω, ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
    simp only [S, sum_inner, inner_sum, MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic,
      InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly
        (by omega : 2 ≤ d + 1),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [real_inner_comm (x : EuclideanSpace ℝ (Fin (d + 1))) (y : EuclideanSpace ℝ (Fin (d + 1)))]
  rw [← inner_self_eq_zero (𝕜 := ℝ), hnorm]

private lemma isSphericalDesignSet_of_sum_gegenbauer_eq_zero {d n : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hne : ω.Nonempty)
    (hdouble : ∀ k, 1 ≤ k → k ≤ n →
      ∑ x ∈ ω, ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0) :
    IsSphericalDesignSet n ω := by
  rw [isSphericalDesignSet_iff]
  refine ⟨hne, fun P hP ↦ ?_⟩
  have hcard_ne : (ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hharm : ∀ k, 1 ≤ k → k ≤ n →
      ∀ Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k,
        ∑ x ∈ ω, (Y : C(EuclideanSphere (d + 1), ℝ)) x = 0 := by
    intro k hk1 hkn Y
    have hZ0 : ∑ x ∈ ω, MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) k
        (MvPolynomial.zonalHarmonic k x) = 0 :=
      (sum_zonalHarmonic_eq_zero_iff hd ω).mpr (by rw [hdouble k hk1 hkn, mul_zero])
    have hinner : ⟪∑ x ∈ ω, MvPolynomial.sphericalHarmonicEquivLp k
          (MvPolynomial.zonalHarmonic k x),
        MvPolynomial.sphericalHarmonicEquivLp k Y⟫_ℝ = 0 := by rw [hZ0, inner_zero_left]
    rwa [sum_inner, Finset.sum_congr rfl fun x _ ↦
      MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic k x Y] at hinner
  have hne_fin : Nonempty (Fin (d + 1)) := ⟨0⟩
  have hmem := MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule (σ := Fin (d + 1)) hP
  let L : Submodule ℝ C(EuclideanSphere (d + 1), ℝ) :=
    { carrier := {f | (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, f x =
        ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        change (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, (f x + g x) = _
        have hintf : Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hintg : Integrable g (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [Finset.sum_add_distrib, mul_add, hf, hg, ← integral_add hintf hintg]; rfl
      smul_mem' := fun c {f} hf ↦ by
        change (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, c * f x = _
        rw [← Finset.mul_sum, mul_left_comm, hf, ← integral_const_mul]; rfl }
  have hsub : (⨆ (k : ℕ) (_ : k ≤ n), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k) ≤
      L := by
    refine iSup_le fun k ↦ iSup_le fun hkn f hf ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
      have hp_hom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
      have hp_eq : p = MvPolynomial.C (MvPolynomial.constantCoeff p) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp_hom.totalDegree_le)
      change (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, MvPolynomial.sphereEval p x = _
      rw [hp_eq]
      simp [integral_const, hcard_ne]
    · have hsum0 : ∑ x ∈ ω, f x = 0 := hharm k (by omega) hkn ⟨f, hf⟩
      have hint0 : ∫ y, f y ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
        have horth := MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin (d + 1))
          (Ne.symm hk0)
          (MvPolynomial.sphericalHarmonicEquivLp 0 ⟨1, by
            simpa using
              MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin (d + 1))⟩)
          (MvPolynomial.sphericalHarmonicEquivLp k ⟨f, hf⟩)
        simp only [Submodule.coe_subtypeₗᵢ, L2.inner_def] at horth
        refine (integral_congr_ae ?_).trans horth
        filter_upwards [(1 : C(EuclideanSphere (d + 1), ℝ)).coeFn_toAEEqFun _,
          f.coeFn_toAEEqFun _] with y h1 h2
        simp [h1, h2]
      change (ω.card : ℝ)⁻¹ * ∑ x ∈ ω, f x = _
      rw [hsum0, mul_zero, hint0]
  exact hsub hmem

/-- **Delsarte–Goethals–Seidel Characterization (Theorem 7.1, (i) $\iff$ (iii))**: for $d \ge 1$
and nonempty $\omega \subset S^d$, $\omega$ is a spherical $n$-design iff for every univariate
polynomial $q \in \mathbb{P}_n$ and every $y \in S^d$,
$\sum_{x \in \omega} q(\langle y, x \rangle) = a_0(q) |\omega|$. -/
theorem isSphericalDesignSet_iff_innerPotential_eq_const {d n : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hne : ω.Nonempty) :
    IsSphericalDesignSet n ω ↔
      ∀ q : ℝ[X], q.natDegree ≤ n → ∀ y : EuclideanSphere (d + 1),
        ∑ x ∈ ω, q.eval
            ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
          zerothGegenbauerCoeff d q * (ω.card : ℝ) := by
  have hcard_ne : (ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  constructor
  · intro hω q hq y
    obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_mvPoly_eval_inner y q
    have hdes := ((isSphericalDesignSet_iff n ω).mp hω).2 Q (hQ_deg.trans hq)
    have hsum : ∑ x ∈ ω, MvPolynomial.sphereEval Q x =
        ∑ x ∈ ω, q.eval
          ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ :=
      Finset.sum_congr rfl fun x _ ↦ hQ_eval x
    have hint : ∫ u, MvPolynomial.sphereEval Q u
          ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) =
        zerothGegenbauerCoeff d q := by
      rw [← integral_eval_inner_eq_zerothGegenbauerCoeff hd y q]
      exact integral_congr_ae (Filter.Eventually.of_forall hQ_eval)
    rw [hsum, hint] at hdes
    have hmul := congrArg (fun t ↦ (ω.card : ℝ) * t) hdes
    rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, mul_comm] at hmul
    exact hmul
  · intro hconst
    refine isSphericalDesignSet_of_sum_gegenbauer_eq_zero hd hne fun k hk1 hkn ↦ ?_
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hconst _ ((natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k).trans hkn) x,
      zerothGegenbauerCoeff_sphericalGegenbauerPoly_eq_zero hd hk1, zero_mul]

/-- **Delsarte–Goethals–Seidel Characterization (Theorem 7.1, (i) $\iff$ (ii))**: for $d \ge 1$
and nonempty $\omega \subset S^d$, $\omega$ is a spherical $n$-design iff for every $1 \le k \le n$,
$\sum_{x \in \omega} \sum_{y \in \omega} P_k^{(d)}(\langle x, y \rangle) = 0$. -/
theorem isSphericalDesignSet_iff_sum_gegenbauer_eq_zero {d n : ℕ} (hd : 1 ≤ d)
    {ω : Finset (EuclideanSphere (d + 1))} (hne : ω.Nonempty) :
    IsSphericalDesignSet n ω ↔
      ∀ k, 1 ≤ k → k ≤ n →
        ∑ x ∈ ω, ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
  refine ⟨fun hω k hk1 hkn ↦ ?_, isSphericalDesignSet_of_sum_gegenbauer_eq_zero hd hne⟩
  have hconst := (isSphericalDesignSet_iff_innerPotential_eq_const hd hne).mp hω
    (sphericalGegenbauerPoly ℝ (d + 1) k)
    ((natDegree_sphericalGegenbauerPoly_le ℝ (d + 1) k).trans hkn)
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [hconst x, zerothGegenbauerCoeff_sphericalGegenbauerPoly_eq_zero hd hk1, zero_mul]

/-- For any centrally symmetric configuration $\omega = -\omega \subset S^d$ and any odd degree $k$,
the Gegenbauer double sum $\sum_{x, y \in \omega} P_k^{(d)}(\langle x, y \rangle)$ vanishes. -/
theorem sum_sphericalGegenbauerPoly_eq_zero_of_antipodal_of_odd {d k : ℕ} (hk : Odd k)
    {ω : Finset (EuclideanSphere (d + 1))} (hsym : antipodalConfig ω = ω) :
    ∑ x ∈ ω, ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
  have hneg : ∀ x : EuclideanSphere (d + 1),
      ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ = 0 := by
    intro x
    set S := ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
    have hS : S = -S := by
      calc S = ∑ y ∈ antipodalConfig ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
              rw [hsym]
        _ = ∑ y ∈ ω, (sphericalGegenbauerPoly ℝ (d + 1) k).eval
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
                -(y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
              rw [sum_antipodalConfig]
              exact Finset.sum_congr rfl fun y _ ↦ by rw [coe_antipodalPoint]
        _ = ∑ y ∈ ω, -(sphericalGegenbauerPoly ℝ (d + 1) k).eval
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [inner_neg_right, sphericalGegenbauerPoly_eval_neg, hk.neg_one_pow, neg_one_mul]
        _ = -S := Finset.sum_neg_distrib _
    linarith
  exact Finset.sum_eq_zero fun x _ ↦ hneg x

end Papers.arxiv_2212_04594

end
