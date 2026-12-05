module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.SolidHyperboloidMeasure

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Solid Hyperboloid Orthogonal Polynomials and Reproducing Kernels

Formalizes Section 4.3 (reproducing kernels) of Buhmann and Xu, *Positive definite functions on
a regular domain* (`arXiv:2204.05696v3`, `main.tex`), under standard Lean axioms, building on
`Papers.«arxiv-2204.05696».SolidHyperboloidPDF` and
`Papers.«arxiv-2204.05696».SolidHyperboloidMeasure`, and proving $t$-even orthogonal polynomials
$\mathcal{V}_n^E({}_\varrho\mathbb{X}^{d+1})$, the 4-fold reflection reproducing kernel addition
formula Eq. (4.6), and the counterexamples to the single-branch reproducing claim and spurious
$\mathrm{sign}(ts)$ factor.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»` (re-exporting
`solidHyperboloidChebyshevMeasure`, `map_coe_solidHyperboloidChebyshevMeasure`, and
`paperSolidHyperboloidWeight_zero_not_withDensity` from
`Papers.«arxiv-2204.05696».SolidHyperboloidMeasure`):

* `solidHyperboloidEvenOrthoPolySubmodule`, `mem_solidHyperboloidEvenOrthoPolySubmodule_iff`.
* `solidHyperboloidReprodKernel_comp_sphereTo`,
  `isReproducingKernelOn_solidHyperboloidEvenReprodKernel`,
  `isWeightedReproducingKernelOn_solidHyperboloidEvenReprodKernel`,
  `posSemidef_solidHyperboloidEvenReprodKernel`.
* `solidHyperboloid_branchPlusPlus_not_reproducing_counterexample`,
  `solidHyperboloid_paperSignKernel_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.3, Eq. (4.6) (see `README.md` for formalization
  notes on the Chebyshev weight radicands, parameter shift, single-branch reproduction, and
  $\mathrm{sign}(ts)$ factor).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.3(d): $t$-Even Orthogonal Polynomials and Reproducing Kernel -/

section SolidHyperboloidReproducingKernel

/-- Space $\mathcal{V}_n^E({}_\varrho\mathbb{X}^{d+1})$ of $t$-even orthogonal polynomials of
degree `n` on ${}_\varrho\mathbb{X}^{d+1}$. -/
def solidHyperboloidEvenOrthoPolySubmodule (d n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Submodule ℝ (solidHyperboloid d ϱ → ℝ) where
  carrier := {Q | Q ∈ solidHyperboloidEvenPolySubmodule d n ϱ ∧
    ∀ m < n, ∀ R ∈ solidHyperboloidEvenPolySubmodule d m ϱ,
      ∫ p, Q p * R p ∂solidHyperboloidChebyshevMeasure d hϱ = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun m hm R hR ↦ by
    have hi₁ : Integrable (fun p ↦ Q₁ p * R p) (solidHyperboloidChebyshevMeasure d hϱ) :=
      ((continuous_of_mem_solidHyperboloidEvenPoly h₁.1).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun p ↦ Q₂ p * R p) (solidHyperboloidChebyshevMeasure d hϱ) :=
      ((continuous_of_mem_solidHyperboloidEvenPoly h₂.1).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ p, (Q₁ p + Q₂ p) * R p ∂solidHyperboloidChebyshevMeasure d hϱ = 0
    simp_rw [add_mul]; rw [integral_add hi₁ hi₂, h₁.2 m hm R hR, h₂.2 m hm R hR, add_zero]⟩
  smul_mem' c {Q} hQ := ⟨Submodule.smul_mem _ c hQ.1, fun m hm R hR ↦ by
    change ∫ p, (c * Q p) * R p ∂solidHyperboloidChebyshevMeasure d hϱ = 0
    simp_rw [mul_assoc]; rw [integral_const_mul, hQ.2 m hm R hR, mul_zero]⟩

@[simp, grind =]
theorem mem_solidHyperboloidEvenOrthoPolySubmodule_iff {d n : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Q : solidHyperboloid d ϱ → ℝ} :
    Q ∈ solidHyperboloidEvenOrthoPolySubmodule d n hϱ ↔
      Q ∈ solidHyperboloidEvenPolySubmodule d n ϱ ∧
        ∀ m < n, ∀ R ∈ solidHyperboloidEvenPolySubmodule d m ϱ,
          ∫ p, Q p * R p ∂solidHyperboloidChebyshevMeasure d hϱ = 0 := by rfl

private lemma measurePreserving_flipCoord_unitSphere {d : ℕ}
    (L : EuclideanSpace ℝ (Fin (d + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2))) :
    MeasurePreserving L.unitSphereEquiv
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2))))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))) :=
  ⟨L.isometry_unitSphereEquiv.continuous.measurable, by
    rw [show ⇑L.unitSphereEquiv = Subtype.map L (fun x hx ↦ (L.map_mem_unitSphere_iff x).mpr hx)
      from funext fun η ↦ Subtype.ext (L.coe_unitSphereEquiv_apply η)]
    exact L.map_uniformSphereMeasure⟩

private lemma exists_spherePoly_of_solidHyperboloidEvenPoly {d m : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Q : solidHyperboloid d ϱ → ℝ} (hQ : Q ∈ solidHyperboloidEvenPolySubmodule d m ϱ) :
    ∃ P' : MvPolynomial (Fin (d + 2)) ℝ, P'.totalDegree ≤ m ∧
      ∀ (s : ℝ) (hs : s ^ 2 = 1) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1),
        MvPolynomial.sphereEval P' ξ = Q (sphereToSolidHyperboloid d hϱ s hs ξ) := by
  obtain ⟨P, hP_deg, heP, hPQ⟩ := mem_solidHyperboloidEvenPolySubmodule_iff.mp hQ
  let S : MvPolynomial (Fin (d + 1)) ℝ :=
    MvPolynomial.C (1 + ϱ ^ 2) - (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℝ) ^ 2
  have hS_deg : S.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
      ((MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])))
  let mapIdx : Fin (d + 1) → Fin (d + 2) :=
    Fin.lastCases (Fin.last (d + 1)) (fun j : Fin d ↦ Fin.castSucc (Fin.castSucc j))
  obtain ⟨q, hq_deg, hq_ev⟩ := exists_mvPolynomial_even_last_subst (d + 1) m S hS_deg
    (MvPolynomial.rename mapIdx P) ((MvPolynomial.totalDegree_rename_le _ _).trans hP_deg)
  refine ⟨MvPolynomial.rename mapIdx q, (MvPolynomial.totalDegree_rename_le _ _).trans hq_deg,
    fun s hs ξ ↦ ?_⟩
  let x : Fin (d + 1) → ℝ :=
    Fin.snoc (fun i : Fin d ↦ (ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i)))
      ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1)))
  set p := sphereToSolidHyperboloid d hϱ s hs ξ
  have hz : p.1.2 ^ 2 = MvPolynomial.eval x S := by
    have h2 := (solidHyperboloid_norm_sq_of_sphere d hϱ s hs ξ).2
    simp only [S, x, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Fin.snoc_last]
    linarith
  have h_avg := hq_ev x p.1.2 hz
  have hev_P₁ (z : ℝ) : MvPolynomial.eval (Fin.snoc x z) (MvPolynomial.rename mapIdx P) =
      MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) z) P := by
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun i ↦
      Fin.lastCases (by simp [mapIdx, x, p]) (fun j ↦ by simp [mapIdx, x, p]) i)
  rw [hev_P₁ p.1.2, hev_P₁ (-p.1.2), eval_snoc_neg_eq_of_even_last heP] at h_avg
  have hP'_eval : MvPolynomial.sphereEval (MvPolynomial.rename mapIdx q) ξ =
      MvPolynomial.eval x q := by
    rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_rename]
    exact congrArg (fun v ↦ MvPolynomial.eval v q) (funext fun i ↦
      Fin.lastCases (by simp [mapIdx, x]) (fun j ↦ by simp [mapIdx, x]) i)
  rw [hP'_eval, hPQ p]; linarith

/-- Composition of the 4-fold reflection reproducing kernel with `sphereToSolidHyperboloid`
equals the 4-fold average of sphere zonal harmonics (Section 4.3, Eq. (4.6)). -/
theorem solidHyperboloidReprodKernel_comp_sphereTo {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s : ℝ) (hs : s ^ 2 = 1) (p : solidHyperboloid d ϱ)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    solidHyperboloidEvenReprodKernel d n ϱ p (sphereToSolidHyperboloid d hϱ s hs η) =
      (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
        (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
          (if b₁ then -1 else 1) (if b₂ then -1 else 1)
          (by cases b₁ <;> norm_num) (by cases b₂ <;> norm_num) p) :
            C(sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, ℝ)) η := by
  let E := EuclideanSpace ℝ (Fin (d + 2)); let q := sphereToSolidHyperboloid d hϱ s hs η
  obtain ⟨hq1, hq2⟩ := solidHyperboloid_norm_sq_of_sphere d hϱ s hs η
  have hsqrt1 : Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) =
      |(η : E) (Fin.castSucc (Fin.last d))| := by rw [hq1, Real.sqrt_sq_eq_abs]
  have hsqrt2 : Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2) = |(η : E) (Fin.last (d + 1))| := by
    rw [hq2, Real.sqrt_sq_eq_abs]
  have hinner (b₁ b₂ : Bool) :
      ⟪(solidHyperboloidLiftSphere d hϱ (if b₁ then -1 else 1) (if b₂ then -1 else 1)
          (bool_sign_sq b₁) (bool_sign_sq b₂) p : E), (η : E)⟫ =
        ⟪p.1.1, q.1.1⟫ +
          (if b₁ then (-1 : ℝ) else 1) * Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
            (η : E) (Fin.castSucc (Fin.last d)) +
          (if b₂ then (-1 : ℝ) else 1) * Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) *
            (η : E) (Fin.last (d + 1)) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [coe_solidHyperboloidLiftSphere_castSucc_castSucc,
      coe_solidHyperboloidLiftSphere_castSucc_last, coe_solidHyperboloidLiftSphere_last,
      RCLike.inner_apply, conj_trivial]
    have hq_i (i : Fin d) : q.1.1 i = (η : E) (Fin.castSucc (Fin.castSucc i)) :=
      sphereToSolidHyperboloid_fst_apply d hϱ s hs η i
    simp_rw [hq_i]; ring
  rw [solidHyperboloidEvenReprodKernel_apply]; congr 1
  simp_rw [zonalHarmonic_eq_eval_scaledGegenbauerPoly (d := d + 1) (by omega) n _ η,
    show (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 by push_cast; ring, hinner,
    solidHyperboloidBranchKernel_apply]
  change ∑ b₁ : Bool, ∑ b₂ : Bool, (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
      (⟪p.1.1, q.1.1⟫ +
        (if b₁ then (-1 : ℝ) else 1) * (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
          Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
        (if b₂ then (-1 : ℝ) else 1) * (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) *
          Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2))) = _
  rw [hsqrt1, hsqrt2]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rcases abs_cases ((η : E) (Fin.castSucc (Fin.last d))) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases ((η : E) (Fin.last (d + 1))) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] <;> ring_nf

private lemma solidHyperboloidEvenReprodKernel_slice_mem_poly (d n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (q : solidHyperboloid d ϱ) :
    (fun p ↦ solidHyperboloidEvenReprodKernel d n ϱ p q) ∈
      solidHyperboloidEvenPolySubmodule d n ϱ := by
  let poly := scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n
  let L : MvPolynomial (Fin (d + 2)) ℝ :=
    (∑ i : Fin d, MvPolynomial.C (q.1.1 i) * MvPolynomial.X (Fin.castSucc (Fin.castSucc i))) +
      MvPolynomial.C (Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) *
        MvPolynomial.X (Fin.castSucc (Fin.last d)) +
      MvPolynomial.C (Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) * MvPolynomial.X (Fin.last (d + 1))
  have hL_deg : L.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
          (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
        ((MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))))
      ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])))
  let pMv : MvPolynomial (Fin (d + 2)) ℝ :=
    ∑ k ∈ poly.support, MvPolynomial.C (poly.coeff k) * L ^ k
  have hpMv_deg : pMv.totalDegree ≤ n :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ by
      have hk_le : k ≤ n :=
        (Polynomial.le_natDegree_of_mem_supp k hk).trans (natDegree_scaledGegenbauerPoly_le _ _ n)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left k hL_deg).trans (by omega)))
  obtain ⟨P, hP_deg, heP, hP_ev⟩ := exists_evenPoly_fourFold_avg d n ϱ pMv hpMv_deg
  refine mem_solidHyperboloidEvenPolySubmodule_iff.mpr ⟨P, hP_deg, heP, fun p ↦ ?_⟩
  have hev_pMv (s₁ s₂ : Bool) :
      MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ p.1.1 i)
        ((if s₁ then (-1 : ℝ) else 1) * Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)))
        ((if s₂ then (-1 : ℝ) else 1) * Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))) pMv =
        solidHyperboloidBranchKernel d n ϱ s₁ s₂ p q := by
    have hL_ev : MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ p.1.1 i)
        ((if s₁ then (-1 : ℝ) else 1) * Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)))
        ((if s₂ then (-1 : ℝ) else 1) * Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))) L =
        ⟪p.1.1, q.1.1⟫ +
          (if s₁ then (-1 : ℝ) else 1) * (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
            Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
          (if s₂ then (-1 : ℝ) else 1) *
            (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) := by
      simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fin.snoc_castSucc, Fin.snoc_last, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      ring
    rw [solidHyperboloidBranchKernel_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [pMv, poly, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hL_ev]
  change solidHyperboloidEvenReprodKernel d n ϱ p q = _
  rw [solidHyperboloidEvenReprodKernel_apply, ← hP_ev p.1.1 p.1.2
    (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)) (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))
    (Real.sq_sqrt (solidHyperboloid_rad1_nonneg hϱ p))
    (Real.sq_sqrt (solidHyperboloid_rad2_nonneg p))]
  congr 1; exact Finset.sum_congr rfl fun s₁ _ ↦
    Finset.sum_congr rfl fun s₂ _ ↦ (hev_pMv s₁ s₂).symm

private lemma sphereEval_comp_solidHyperboloid_mem_harmonic {d n : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Q : solidHyperboloid d ϱ → ℝ} (hQ : Q ∈ solidHyperboloidEvenOrthoPolySubmodule d n hϱ) :
    ∃ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) n,
      ∀ (s : ℝ) (hs : s ^ 2 = 1) (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1),
        Y η = Q (sphereToSolidHyperboloid d hϱ s hs η) := by
  let E := EuclideanSpace ℝ (Fin (d + 2)); let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  have : μS.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  have hQ_poly := (mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mp hQ |>.1
  have hQ_ortho := (mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mp hQ |>.2
  obtain ⟨P', hP'_deg, hP'_eval⟩ := exists_spherePoly_of_solidHyperboloidEvenPoly hϱ hQ_poly
  obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
    (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
  have hortho_lt (m : ℕ) (hm : m < n) (H : C(S, ℝ))
      (hH : H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 2)) m) :
      ∫ η : S, MvPolynomial.sphereEval P' η * H η ∂μS = 0 := by
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hH
    obtain ⟨Rpoly, hR_deg, heR, hR_ev⟩ := exists_evenPoly_fourFold_avg d m ϱ p
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le
    let L (b₁ b₂ : Bool) : E ≃ₗᵢ[ℝ] E :=
      (if b₁ then flipCoordLinearIsometry d (Fin.castSucc (Fin.last d))
        else LinearIsometryEquiv.refl ℝ E).trans
      (if b₂ then flipCoordLinearIsometry d (Fin.last (d + 1)) else LinearIsometryEquiv.refl ℝ E)
    let Umap (b₁ b₂ : Bool) : S → S := (L b₁ b₂).unitSphereEquiv
    have hUmap_mp (b₁ b₂ : Bool) : MeasurePreserving (Umap b₁ b₂) μS μS ∧
        MeasurableEmbedding (Umap b₁ b₂) ∧ Continuous (Umap b₁ b₂) :=
      ⟨measurePreserving_flipCoord_unitSphere (L b₁ b₂),
        (L b₁ b₂).isometry_unitSphereEquiv.continuous.measurableEmbedding
          (L b₁ b₂).unitSphereEquiv.injective, (L b₁ b₂).isometry_unitSphereEquiv.continuous⟩
    have hne1 (i : Fin d) : Fin.castSucc (Fin.castSucc i) ≠ Fin.castSucc (Fin.last d) :=
      fun h ↦ Fin.castSucc_lt_last i |>.ne (Fin.castSucc_injective _ h)
    have hne2 (i : Fin d) : Fin.castSucc (Fin.castSucc i) ≠ Fin.last (d + 1) :=
      (Fin.castSucc_lt_last _).ne
    have hne12 : Fin.last (d + 1) ≠ Fin.castSucc (Fin.last d) := (Fin.castSucc_lt_last _).ne.symm
    have hUmap_coord (b₁ b₂ : Bool) (η : S) :
        (∀ i : Fin d, (Umap b₁ b₂ η : E) (Fin.castSucc (Fin.castSucc i)) =
            (η : E) (Fin.castSucc (Fin.castSucc i))) ∧
          (Umap b₁ b₂ η : E) (Fin.castSucc (Fin.last d)) =
            (if b₁ then (-1 : ℝ) else 1) * (η : E) (Fin.castSucc (Fin.last d)) ∧
          (Umap b₁ b₂ η : E) (Fin.last (d + 1)) =
            (if b₂ then (-1 : ℝ) else 1) * (η : E) (Fin.last (d + 1)) := by
      have hcoe (k : Fin (d + 2)) : (Umap b₁ b₂ η : E).ofLp k = (L b₁ b₂ (η : E)).ofLp k :=
        congrArg (fun v : E ↦ v.ofLp k) ((L b₁ b₂).coe_unitSphereEquiv_apply η)
      refine ⟨fun i ↦ ?_, ?_, ?_⟩ <;> rw [hcoe] <;> cases b₁ <;> cases b₂
      · rfl
      · exact (flipCoord_apply d (Fin.last (d + 1)) (η : E) _).trans (ite_eq_right (hne2 i))
      · exact (flipCoord_apply d (Fin.castSucc (Fin.last d)) (η : E) _).trans
          (ite_eq_right (hne1 i))
      · change (flipCoordLinearIsometry d (Fin.last (d + 1))
          (flipCoordLinearIsometry d (Fin.castSucc (Fin.last d)) (η : E))).ofLp _ = _
        rw [flipCoord_apply, ite_eq_right (hne2 i), flipCoord_apply, ite_eq_right (hne1 i)]
      · change (η : E).ofLp _ = 1 * (η : E).ofLp _; ring
      · change (flipCoordLinearIsometry d (Fin.last (d + 1)) (η : E)).ofLp _ = 1 * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_right hne12.symm, one_mul]
      · change (flipCoordLinearIsometry d (Fin.castSucc (Fin.last d)) (η : E)).ofLp _ =
          (-1 : ℝ) * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_left rfl]; ring
      · change (flipCoordLinearIsometry d (Fin.last (d + 1))
          (flipCoordLinearIsometry d (Fin.castSucc (Fin.last d)) (η : E))).ofLp _ =
          (-1 : ℝ) * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_right hne12.symm, flipCoord_apply, ite_eq_left rfl]; ring
      · change (η : E).ofLp _ = 1 * (η : E).ofLp _; ring
      · change (flipCoordLinearIsometry d (Fin.last (d + 1)) (η : E)).ofLp _ =
          (-1 : ℝ) * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_left rfl]; ring
      · change (flipCoordLinearIsometry d (Fin.castSucc (Fin.last d)) (η : E)).ofLp _ =
          1 * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_right hne12, one_mul]
      · change (flipCoordLinearIsometry d (Fin.last (d + 1))
          (flipCoordLinearIsometry d (Fin.castSucc (Fin.last d)) (η : E))).ofLp _ =
          (-1 : ℝ) * (η : E).ofLp _
        rw [flipCoord_apply, ite_eq_left rfl, flipCoord_apply, ite_eq_right hne12]; ring
    have hUmap_proj (b₁ b₂ : Bool) (η : S) :
        sphereToSolidHyperboloid d hϱ 1 (by norm_num) (Umap b₁ b₂ η) =
          sphereToSolidHyperboloid d hϱ 1 (by norm_num) η := by
      obtain ⟨hc0, _, hcl⟩ := hUmap_coord b₁ b₂ η; apply Subtype.ext; apply Prod.ext
      · ext i
        rw [sphereToSolidHyperboloid_fst_apply, sphereToSolidHyperboloid_fst_apply]
        exact hc0 i
      · rw [sphereToSolidHyperboloid_snd, sphereToSolidHyperboloid_snd, hcl, mul_pow,
          bool_sign_sq b₂]; simp only [one_mul]
    have hflip_int (b₁ b₂ : Bool) :
        ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
          ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η) ∂μS := by
      obtain ⟨hmp, hemb, -⟩ := hUmap_mp b₁ b₂
      conv_lhs => rw [← hmp.integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hP'_eval 1 (by norm_num), hUmap_proj, ← hP'_eval 1 (by norm_num)]
    have hR_eq (η : S) :
        (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, MvPolynomial.sphereEval p (Umap b₁ b₂ η) =
          MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦
              (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η).1.1 i)
            (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η).1.2) Rpoly := by
      set q := sphereToSolidHyperboloid d hϱ 1 (by norm_num) η
      obtain ⟨hq1, hq2⟩ := solidHyperboloid_norm_sq_of_sphere d hϱ 1 (by norm_num) η
      rw [← hR_ev q.1.1 q.1.2 ((η : E) (Fin.castSucc (Fin.last d))) ((η : E) (Fin.last (d + 1)))
        hq1.symm hq2.symm]
      congr 1; refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      obtain ⟨hc0, hc1, hc2⟩ := hUmap_coord b₁ b₂ η; rw [MvPolynomial.sphereEval_apply]
      refine congrArg (fun v ↦ MvPolynomial.eval v p) (funext fun i ↦
        Fin.lastCases (by rw [hc2, Fin.snoc_last]) (fun j ↦ Fin.lastCases
          (by rw [hc1, Fin.snoc_castSucc, Fin.snoc_last]) (fun k ↦ by
            rw [hc0 k, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact (sphereToSolidHyperboloid_fst_apply d hϱ 1 (by norm_num) η k).symm) j) i)
    have hi (b₁ b₂ : Bool) : Integrable (fun η : S ↦
        MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η)) μS :=
      ((MvPolynomial.sphereEval P').continuous.mul ((MvPolynomial.sphereEval p).continuous.comp
        (hUmap_mp b₁ b₂).2.2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_int : ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
        ∫ η : S, Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η) *
          MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦
              (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η).1.1 i)
            (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η).1.2) Rpoly ∂μS := by
      have h4 : ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
          (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            ∫ η : S, MvPolynomial.sphereEval P' η *
              MvPolynomial.sphereEval p (Umap b₁ b₂ η) ∂μS := by
        simp_rw [← hflip_int]; simp only [Fintype.sum_bool]; ring
      have hswap : (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η) ∂μS =
          ∫ η : S, (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η) ∂μS := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun b₁ _ ↦
          integrable_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂]
        congr 1; exact Finset.sum_congr rfl fun b₁ _ ↦
          (integral_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂).symm
      rw [h4, hswap]; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      have hfac : (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η) =
          MvPolynomial.sphereEval P' η *
            ((1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool, MvPolynomial.sphereEval p (Umap b₁ b₂ η)) := by
        simp only [Fintype.sum_bool]; ring
      change (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
          MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap b₁ b₂ η) = _
      rw [hfac, hR_eq η, hP'_eval 1 (by norm_num)]
    rw [hsum_int]
    let R : solidHyperboloid d ϱ → ℝ :=
      fun p ↦ MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2) Rpoly
    have hR_mem : R ∈ solidHyperboloidEvenPolySubmodule d m ϱ :=
      mem_solidHyperboloidEvenPolySubmodule_iff.mpr ⟨Rpoly, hR_deg, heR, fun _ ↦ rfl⟩
    have h_int := integral_solidHyperboloidChebyshevMeasure hϱ
      ((continuous_of_mem_solidHyperboloidEvenPoly hQ_poly).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR_mem))
    have hev_prod (η : S) : Q (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) η) *
          R (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) η) =
        Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η) *
          R (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η) := by
      rw [even_of_mem_solidHyperboloidEvenPoly hϱ hQ_poly,
        even_of_mem_solidHyperboloidEvenPoly hϱ hR_mem]
    have h_int2 : ∫ p, Q p * R p ∂solidHyperboloidChebyshevMeasure d hϱ =
        (∫ ξ : S, Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ) *
            R (sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ) ∂μS +
          ∫ ξ : S, Q (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ) *
            R (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ) ∂μS) / 2 := h_int
    simp_rw [hev_prod] at h_int2
    have h0 := hQ_ortho m hm R hR_mem
    change ∫ η : S, Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η) *
      R (sphereToSolidHyperboloid d hϱ 1 (by norm_num) η) ∂μS = 0
    linarith [h_int2]
  have hY_zero : ∀ k ∈ Finset.range (n + 1), k ≠ n → Yfam k = 0 := fun k hk hkn ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h0 := hortho_lt k (lt_of_le_of_ne hk_le hkn) (Yfam k) (hYfam_mem k hk_le)
    rw [hYfam_sum] at h0
    have hfun : (fun η : S ↦ (∑ j ∈ Finset.range (n + 1), Yfam j) η * Yfam k η) =
        fun η : S ↦ ∑ j ∈ Finset.range (n + 1), Yfam j η * Yfam k η := by
      ext η; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
    have hsum_int : ∫ η : S, ∑ j ∈ Finset.range (n + 1), Yfam j η * Yfam k η ∂μS =
        ∑ j ∈ Finset.range (n + 1), ∫ η : S, Yfam j η * Yfam k η ∂μS :=
      integral_finsetSum (Finset.range (n + 1)) fun j _ ↦ ((Yfam j).continuous.mul
        (Yfam k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hfun, hsum_int, Finset.sum_eq_single k (fun j hj hjk ↦ by
        rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
          (hYfam_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) with ⟨pj, hpj, hpj_eq⟩
        rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le) with
          ⟨pk, hpk, hpk_eq⟩
        rw [← hpj_eq, ← hpk_eq]
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpj hpk hjk)
      (fun hnot ↦ False.elim (hnot hk))] at h0
    have hlp0 : ContinuousMap.toLp 2 μS ℝ (Yfam k) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply k ⟨Yfam k, hYfam_mem k hk_le⟩,
        ← Submodule.coe_inner, MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral]; exact h0
    exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS (hlp0.trans (map_zero _).symm)
  refine ⟨Yfam n, hYfam_mem n le_rfl, fun s hs η ↦ ?_⟩
  rw [← hP'_eval s hs η, hYfam_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single n (fun k hk hkn ↦ by rw [hY_zero k hk hkn, ContinuousMap.zero_apply])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))))]

/-- **Repaired 4-fold reflection reproducing kernel addition formula on
${}_\varrho\mathbb{X}^{d+1}$** (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem isReproducingKernelOn_solidHyperboloidEvenReprodKernel {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    IsReproducingKernelOn (solidHyperboloidEvenOrthoPolySubmodule d n hϱ)
      (solidHyperboloidChebyshevMeasure d hϱ) (solidHyperboloidEvenReprodKernel d n ϱ) := by
  let E := EuclideanSpace ℝ (Fin (d + 2)); let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  rw [isReproducingKernelOn_def]
  refine ⟨solidHyperboloidEvenReprodKernel_symm d n ϱ, fun q ↦ ?_, fun Q hQ p ↦ ?_,
    fun Q hQ p ↦ ?_⟩
  · refine (mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mpr
      ⟨solidHyperboloidEvenReprodKernel_slice_mem_poly d n hϱ q, fun m hm R hR ↦ ?_⟩
    obtain ⟨P', hP'_deg, hP'_eval⟩ := exists_spherePoly_of_solidHyperboloidEvenPoly hϱ hR
    have hcont : Continuous (fun p : solidHyperboloid d ϱ ↦
        solidHyperboloidEvenReprodKernel d n ϱ p q * R p) :=
      (continuous_of_mem_solidHyperboloidEvenPoly
        (solidHyperboloidEvenReprodKernel_slice_mem_poly d n hϱ q)).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR)
    rw [integral_solidHyperboloidChebyshevMeasure hϱ hcont]
    have hbranch (s : ℝ) (hs : s ^ 2 = 1) :
        ∫ η : S, solidHyperboloidEvenReprodKernel d n ϱ
            (sphereToSolidHyperboloid d hϱ s hs η) q *
            R (sphereToSolidHyperboloid d hϱ s hs η) ∂μS = 0 := by
      have hrew : (fun η : S ↦ solidHyperboloidEvenReprodKernel d n ϱ
            (sphereToSolidHyperboloid d hϱ s hs η) q *
            R (sphereToSolidHyperboloid d hϱ s hs η)) =
          fun η : S ↦ (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
              (if b₁ then -1 else 1) (if b₂ then -1 else 1)
              (bool_sign_sq b₁) (bool_sign_sq b₂) q) : C(S, ℝ)) η *
              MvPolynomial.sphereEval P' η := by
        ext η
        rw [solidHyperboloidEvenReprodKernel_symm,
          solidHyperboloidReprodKernel_comp_sphereTo hd n hϱ s hs q η, ← hP'_eval s hs η]
        simp only [Fintype.sum_bool]; ring
      obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
        (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
      have hz_orth (ξ : S) :
          ∫ η : S, (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η *
            MvPolynomial.sphereEval P' η ∂μS = 0 := by
        rw [hYfam_sum]
        have hfun : (fun η : S ↦ (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η *
              (∑ k ∈ Finset.range (m + 1), Yfam k) η) =
            fun η : S ↦ ∑ k ∈ Finset.range (m + 1),
              (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η * Yfam k η := by
          ext η; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
        have hsum_int : ∫ η : S, ∑ k ∈ Finset.range (m + 1),
              (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η * Yfam k η ∂μS =
            ∑ k ∈ Finset.range (m + 1), ∫ η : S,
              (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η * Yfam k η ∂μS :=
          integral_finsetSum (Finset.range (m + 1)) fun k _ ↦
            ((MvPolynomial.zonalHarmonic n ξ).1.continuous.mul
              (Yfam k).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [hfun, hsum_int]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic n ξ).2
          with ⟨pz, hpz, hpz_eq⟩
        rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le) with
          ⟨pk, hpk, hpk_eq⟩
        rw [← hpz_eq, ← hpk_eq]
        exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpz hpk
          (Nat.ne_of_gt (lt_of_le_of_lt hk_le hm))
      have hi (b₁ b₂ : Bool) : Integrable (fun η : S ↦
          (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
            (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) q) : C(S, ℝ)) η *
            MvPolynomial.sphereEval P' η) μS :=
        ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
          (MvPolynomial.sphereEval P').continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun b₁ _ ↦
        integrable_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂]
      have hzero : ∑ b₁ : Bool, ∫ η : S, ∑ b₂ : Bool,
            (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
              (if b₁ then -1 else 1) (if b₂ then -1 else 1)
              (bool_sign_sq b₁) (bool_sign_sq b₂) q) : C(S, ℝ)) η *
              MvPolynomial.sphereEval P' η ∂μS = 0 :=
        Finset.sum_eq_zero fun b₁ _ ↦ by
          rw [integral_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂]
          exact Finset.sum_eq_zero fun b₂ _ ↦ hz_orth _
      rw [hzero, mul_zero]
    rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)]; norm_num
  · have hK_cont : Continuous (fun q ↦ solidHyperboloidEvenReprodKernel d n ϱ p q) := by
      simpa only [solidHyperboloidEvenReprodKernel_symm d n ϱ p] using
        continuous_of_mem_solidHyperboloidEvenPoly
          (solidHyperboloidEvenReprodKernel_slice_mem_poly d n hϱ p)
    exact (hK_cont.mul (continuous_of_mem_solidHyperboloidEvenPoly
      ((mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mp
        hQ).1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Y, hY, hYQ⟩ := sphereEval_comp_solidHyperboloid_mem_harmonic hϱ hQ
    have hK_cont : Continuous (fun q ↦ solidHyperboloidEvenReprodKernel d n ϱ p q * Q q) := by
      have hc : Continuous (fun q ↦ solidHyperboloidEvenReprodKernel d n ϱ p q) := by
        simpa only [solidHyperboloidEvenReprodKernel_symm d n ϱ p] using
          continuous_of_mem_solidHyperboloidEvenPoly
            (solidHyperboloidEvenReprodKernel_slice_mem_poly d n hϱ p)
      exact hc.mul (continuous_of_mem_solidHyperboloidEvenPoly
        ((mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mp hQ).1)
    rw [integral_solidHyperboloidChebyshevMeasure hϱ hK_cont]
    have hproj_lift (b₁ b₂ : Bool) :
        Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num)
          (solidHyperboloidLiftSphere d hϱ (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) p)) = Q p := by
      obtain ⟨P, _, heP, hPQ⟩ :=
        mem_solidHyperboloidEvenPolySubmodule_iff.mp
          ((mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mp hQ).1
      rw [hPQ, hPQ]
      have h1 : (fun i : Fin d ↦ (sphereToSolidHyperboloid d hϱ 1 (by norm_num)
          (solidHyperboloidLiftSphere d hϱ (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) p)).1.1 i) = fun i : Fin d ↦ p.1.1 i := by
        ext i; rw [sphereToSolidHyperboloid_fst_apply]
        exact coe_solidHyperboloidLiftSphere_castSucc_castSucc d hϱ _ _ (bool_sign_sq b₁)
          (bool_sign_sq b₂) p i
      have h2 : (sphereToSolidHyperboloid d hϱ 1 (by norm_num)
          (solidHyperboloidLiftSphere d hϱ (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) p)).1.2 = |p.1.2| := by
        rw [sphereToSolidHyperboloid_snd, one_mul, coe_solidHyperboloidLiftSphere_last, mul_pow,
          bool_sign_sq b₂, one_mul, Real.sq_sqrt (solidHyperboloid_rad2_nonneg p),
          show 1 + ϱ ^ 2 - (1 + ϱ ^ 2 - p.1.2 ^ 2) = p.1.2 ^ 2 by ring, Real.sqrt_sq_eq_abs]
      rw [h1, h2]; rcases abs_cases p.1.2 with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h]; exact eval_snoc_neg_eq_of_even_last heP _ _
    have hbranch (s : ℝ) (hs : s ^ 2 = 1) :
        ∫ η : S, solidHyperboloidEvenReprodKernel d n ϱ p
            (sphereToSolidHyperboloid d hϱ s hs η) *
            Q (sphereToSolidHyperboloid d hϱ s hs η) ∂μS = Q p := by
      have hrew : (fun η : S ↦ solidHyperboloidEvenReprodKernel d n ϱ p
            (sphereToSolidHyperboloid d hϱ s hs η) *
            Q (sphereToSolidHyperboloid d hϱ s hs η)) =
          fun η : S ↦ (1 / 4 : ℝ) * ∑ b₁ : Bool, ∑ b₂ : Bool,
            (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
              (if b₁ then -1 else 1) (if b₂ then -1 else 1)
              (bool_sign_sq b₁) (bool_sign_sq b₂) p) : C(S, ℝ)) η * Y η := by
        ext η
        rw [solidHyperboloidReprodKernel_comp_sphereTo hd n hϱ s hs p η, ← hYQ s hs η]
        simp only [Fintype.sum_bool]; ring
      have hi (b₁ b₂ : Bool) : Integrable (fun η : S ↦
          (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
            (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) p) : C(S, ℝ)) η * Y η) μS :=
        ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
          Y.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hrew, integral_const_mul, integral_finsetSum Finset.univ fun b₁ _ ↦
        integrable_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂]
      have hterm (b₁ b₂ : Bool) :
          ∫ η : S, (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
            (if b₁ then -1 else 1) (if b₂ then -1 else 1)
            (bool_sign_sq b₁) (bool_sign_sq b₂) p) : C(S, ℝ)) η * Y η ∂μS = Q p := by
        rw [MvPolynomial.integral_zonalHarmonic_mul n _ ⟨Y, hY⟩]
        change Y _ = Q p; rw [hYQ 1 (by norm_num), hproj_lift b₁ b₂]
      have hsum : ∑ b₁ : Bool, ∫ η : S, ∑ b₂ : Bool,
            (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
              (if b₁ then -1 else 1) (if b₂ then -1 else 1)
              (bool_sign_sq b₁) (bool_sign_sq b₂) p) : C(S, ℝ)) η * Y η ∂μS = 4 * Q p := by
        have hinner_sum (b₁ : Bool) :
            ∫ η : S, ∑ b₂ : Bool, (MvPolynomial.zonalHarmonic n (solidHyperboloidLiftSphere d hϱ
              (if b₁ then -1 else 1) (if b₂ then -1 else 1)
              (bool_sign_sq b₁) (bool_sign_sq b₂) p) : C(S, ℝ)) η * Y η ∂μS = 2 * Q p := by
          rw [integral_finsetSum Finset.univ fun b₂ _ ↦ hi b₁ b₂]
          simp_rw [hterm b₁]; simp only [Fintype.sum_bool]; ring
        simp_rw [hinner_sum]; simp only [Fintype.sum_bool]; ring
      rw [hsum]; ring
    rw [hbranch 1 (by norm_num), hbranch (-1) (by norm_num)]; ring

/-- **Counterexample to the spurious `Real.sign (t * s)` factor in the solid hyperboloid addition
formula**: at `d = 1, ϱ = 1, n = 1`, `Q(x, t) = x 0 ∈ solidHyperboloidEvenOrthoPolySubmodule 1 1`
fails reproduction under the sign-twisted 4-fold average kernel. -/
theorem solidHyperboloid_paperSignKernel_counterexample :
    let h1 : (0 : ℝ) ≤ 1 := by norm_num
    let μ := solidHyperboloidChebyshevMeasure 1 h1
    let Q : solidHyperboloid 1 1 → ℝ := fun p ↦ p.1.1 0
    let K_sign : solidHyperboloid 1 1 → solidHyperboloid 1 1 → ℝ := fun p q ↦
      (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
        (scaledGegenbauerPoly ℝ (1 / 2) 1).eval
          ((⟪p.1.1, q.1.1⟫ +
            (if s₁ then (-1 : ℝ) else 1) *
              (Real.sqrt (p.1.2 ^ 2 - 1 ^ 2 - ‖p.1.1‖ ^ 2) *
                Real.sqrt (q.1.2 ^ 2 - 1 ^ 2 - ‖q.1.1‖ ^ 2))) * Real.sign (p.1.2 * q.1.2) +
            (if s₂ then (-1 : ℝ) else 1) *
              (Real.sqrt (1 + 1 ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + 1 ^ 2 - q.1.2 ^ 2)))
    let p₁ : solidHyperboloid 1 1 :=
      ⟨(EuclideanSpace.single 0 (1 : ℝ), Real.sqrt 2),
        ⟨by rw [PiLp.norm_single, Real.sq_sqrt (by norm_num)]; norm_num,
          by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.one_le_sqrt.mpr (by norm_num),
          by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num⟩⟩
    Q ∈ solidHyperboloidEvenOrthoPolySubmodule 1 1 h1 ∧
      Q p₁ = 1 ∧
      ∫ q, K_sign p₁ q * Q q ∂μ = 0 ∧
      ∫ q, K_sign p₁ q * Q q ∂μ ≠ Q p₁ := by
  intro h1 μ Q K_sign p₁
  have hQ_poly : Q ∈ solidHyperboloidEvenPolySubmodule 1 1 1 := by
    refine mem_solidHyperboloidEvenPolySubmodule_iff.mpr
      ⟨MvPolynomial.X (Fin.castSucc 0), by simp, fun s hs ↦ ?_, fun p ↦ ?_⟩
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs; simp
    · simp only [Q, MvPolynomial.eval_X, Fin.snoc_castSucc]
  have hQ_orth : Q ∈ solidHyperboloidEvenOrthoPolySubmodule 1 1 h1 := by
    refine (mem_solidHyperboloidEvenOrthoPolySubmodule_iff h1).mpr ⟨hQ_poly, fun m hm R hR ↦ ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0; obtain ⟨P, hP_deg, -, hPR⟩ := mem_solidHyperboloidEvenPolySubmodule_iff.mp hR
    have hP0 : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP_deg)
    let c := MvPolynomial.constantCoeff P
    have hRconst (p : solidHyperboloid 1 1) : R p = c := by rw [hPR p, hP0, MvPolynomial.eval_C]
    have hR_mem : R ∈ solidHyperboloidEvenPolySubmodule 1 0 1 :=
      mem_solidHyperboloidEvenPolySubmodule_iff.mpr ⟨MvPolynomial.C c, by simp,
        fun s hs ↦ by
          rw [MvPolynomial.C_apply] at hs
          rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hs) with rfl; simp,
        fun p ↦ by simp [hRconst p]⟩
    have hcontQR : Continuous (fun p : solidHyperboloid 1 1 ↦ Q p * R p) :=
      (continuous_of_mem_solidHyperboloidEvenPoly hQ_poly).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR_mem)
    change ∫ p, Q p * R p ∂solidHyperboloidChebyshevMeasure 1 h1 = 0
    rw [integral_solidHyperboloidChebyshevMeasure h1 hcontQR]
    let E := EuclideanSpace ℝ (Fin 3); let S := sphere (0 : E) 1
    let μS := TauCeti.Probability.uniformSphereMeasure E
    let U0 := flipCoordLinearIsometry 1 (0 : Fin 3)
    have hzero (s : ℝ) (hs : s ^ 2 = 1) :
        ∫ ξ : S, Q (sphereToSolidHyperboloid 1 h1 s hs ξ) *
          R (sphereToSolidHyperboloid 1 h1 s hs ξ) ∂μS = 0 := by
      have hfun : (fun ξ : S ↦ Q (sphereToSolidHyperboloid 1 h1 s hs ξ) *
            R (sphereToSolidHyperboloid 1 h1 s hs ξ)) = fun ξ : S ↦ (ξ : E) 0 * c := by
        ext ξ; rw [hRconst]; simp only [Q, sphereToSolidHyperboloid_fst_apply]; rfl
      rw [hfun]
      have hsym : ∫ ξ : S, (ξ : E) 0 * c ∂μS = ∫ ξ : S, (U0.unitSphereEquiv ξ : E) 0 * c ∂μS :=
        ((measurePreserving_flipCoord_unitSphere U0).integral_comp
          (U0.isometry_unitSphereEquiv.continuous.measurableEmbedding
            U0.unitSphereEquiv.injective) (g := fun ξ : S ↦ (ξ : E) 0 * c)).symm
      have hodd : (fun ξ : S ↦ (U0.unitSphereEquiv ξ : E) 0 * c) =
          fun ξ : S ↦ -((ξ : E) 0 * c) := by
        ext ξ
        have h0 : ((U0.unitSphereEquiv ξ : E)).ofLp 0 = (U0 (ξ : E)).ofLp 0 :=
          congrArg (fun v : E ↦ v.ofLp 0) (U0.coe_unitSphereEquiv_apply ξ)
        change ((U0.unitSphereEquiv ξ : E)).ofLp 0 * c = -((ξ : E).ofLp 0 * c)
        rw [h0, flipCoord_apply, ite_eq_left rfl]; ring
      rw [hodd, integral_neg] at hsym; linarith
    rw [hzero 1 (by norm_num), hzero (-1) (by norm_num)]; norm_num
  have hQp₁ : Q p₁ = 1 := by change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp
  have hZ1 (t : ℝ) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) 1).eval t = 3 * t := by
    rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one]; ring
  have hKs_eq (q : solidHyperboloid 1 1) :
      K_sign p₁ q = 3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) := by
    have hin : ⟪p₁.1.1, q.1.1⟫ = q.1.1 0 := by
      change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), q.1.1⟫ = q.1.1 0
      rw [EuclideanSpace.inner_single_left]; simp
    have hrad1 : p₁.1.2 ^ 2 - 1 ^ 2 - ‖p₁.1.1‖ ^ 2 = 0 := by
      change (Real.sqrt 2) ^ 2 - 1 ^ 2 - ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 0
      rw [Real.sq_sqrt (by norm_num), PiLp.norm_single]; norm_num
    have hrad2 : 1 + 1 ^ 2 - p₁.1.2 ^ 2 = 0 := by
      change 1 + 1 ^ 2 - (Real.sqrt 2) ^ 2 = 0; rw [Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [K_sign]
    simp only [hZ1, hin, hrad1, hrad2, Real.sqrt_zero, zero_mul, mul_zero, add_zero,
      Fintype.sum_bool]
    change (1 / 4 : ℝ) * (3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) +
      3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) +
      (3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) +
        3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)))) = _
    ring
  have hcont : Continuous (fun q : solidHyperboloid 1 1 ↦ K_sign p₁ q * Q q) := by
    rw [show (fun q : solidHyperboloid 1 1 ↦ K_sign p₁ q * Q q) =
        fun q ↦ 3 * (q.1.1 0 * Real.sign (Real.sqrt 2 * q.1.2)) * Q q from
      funext fun q ↦ by rw [hKs_eq q]]
    have hcont_sign :
        Continuous (fun q : solidHyperboloid 1 1 ↦ Real.sign (Real.sqrt 2 * q.1.2)) := by
      rw [continuous_iff_continuousAt]; intro q
      have hne : q.1.2 ≠ 0 := abs_pos.mp (by linarith [q.2.2.1])
      have hcont_prod : Continuous (fun r : solidHyperboloid 1 1 ↦ Real.sqrt 2 * r.1.2) :=
        continuous_const.mul (continuous_snd.comp continuous_subtype_val)
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt : Real.sqrt 2 * q.1.2 < 0 :=
          mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) h
        have hev : ∀ᶠ r in 𝓝 q, Real.sign (Real.sqrt 2 * r.1.2) = -1 := by
          filter_upwards [hcont_prod.continuousAt.eventually (isOpen_Iio.mem_nhds hlt)] with r hr
          exact Real.sign_of_neg hr
        exact continuousAt_const.congr (hev.mono fun r hr ↦ hr.symm)
      · have hgt : 0 < Real.sqrt 2 * q.1.2 := mul_pos (Real.sqrt_pos.mpr (by norm_num)) h
        have hev : ∀ᶠ r in 𝓝 q, Real.sign (Real.sqrt 2 * r.1.2) = 1 := by
          filter_upwards [hcont_prod.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)] with r hr
          exact Real.sign_of_pos hr
        exact continuousAt_const.congr (hev.mono fun r hr ↦ hr.symm)
    have hcont0 : Continuous (fun q : solidHyperboloid 1 1 ↦ q.1.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_subtype_val)
    exact (continuous_const.mul (hcont0.mul hcont_sign)).mul hcont0
  have hint0 : ∫ q, K_sign p₁ q * Q q ∂μ = 0 := by
    have h_int := integral_solidHyperboloidChebyshevMeasure h1 hcont
    have hpos_t (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        0 < Real.sqrt 2 * (sphereToSolidHyperboloid 1 h1 1 (by norm_num) ξ).1.2 := by
      have hrad : 0 < 1 + 1 ^ 2 - ((ξ : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)) ^ 2 := by
        have hnorm := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin 3))
        rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_three] at hnorm
        simp only [Real.norm_eq_abs, sq_abs] at hnorm
        have hle : ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 3)) 0),
            sq_nonneg ((ξ : EuclideanSpace ℝ (Fin 3)) 1)]
        change 0 < 1 + 1 ^ 2 - ((ξ : EuclideanSpace ℝ (Fin 3)) 2) ^ 2; linarith
      rw [sphereToSolidHyperboloid_snd, one_mul]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hrad)
    have hneg_t (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        Real.sqrt 2 * (sphereToSolidHyperboloid 1 h1 (-1) (by norm_num) ξ).1.2 < 0 := by
      have h2 : (sphereToSolidHyperboloid 1 h1 (-1) (by norm_num) ξ).1.2 =
          -(sphereToSolidHyperboloid 1 h1 1 (by norm_num) ξ).1.2 := by
        rw [sphereToSolidHyperboloid_snd, sphereToSolidHyperboloid_snd]; ring
      rw [h2, mul_neg, neg_lt_zero]; exact hpos_t ξ
    have hpos_val (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        K_sign p₁ (sphereToSolidHyperboloid 1 h1 1 (by norm_num) ξ) *
            Q (sphereToSolidHyperboloid 1 h1 1 (by norm_num) ξ) =
          3 * ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 := by
      rw [hKs_eq, Real.sign_of_pos (hpos_t ξ)]
      simp only [Q, sphereToSolidHyperboloid_fst_apply]
      change 3 * ((ξ : EuclideanSpace ℝ (Fin 3)) 0 * 1) * (ξ : EuclideanSpace ℝ (Fin 3)) 0 = _
      ring
    have hneg_val (ξ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        K_sign p₁ (sphereToSolidHyperboloid 1 h1 (-1) (by norm_num) ξ) *
            Q (sphereToSolidHyperboloid 1 h1 (-1) (by norm_num) ξ) =
          -(3 * ((ξ : EuclideanSpace ℝ (Fin 3)) 0) ^ 2) := by
      rw [hKs_eq, Real.sign_of_neg (hneg_t ξ)]
      simp only [Q, sphereToSolidHyperboloid_fst_apply]
      change 3 * ((ξ : EuclideanSpace ℝ (Fin 3)) 0 * -1) * (ξ : EuclideanSpace ℝ (Fin 3)) 0 = _
      ring
    change ∫ q, K_sign p₁ q * Q q ∂solidHyperboloidChebyshevMeasure 1 h1 = 0
    rw [h_int]; simp_rw [hpos_val, hneg_val, integral_neg]; ring
  exact ⟨hQ_orth, hQp₁, hint0, by rw [hint0, hQp₁]; norm_num⟩

/-- Positive semidefiniteness of the 4-fold reflection reproducing kernel
`solidHyperboloidEvenReprodKernel d n ϱ` on ${}_\varrho\mathbb{X}^{d+1}$ (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem posSemidef_solidHyperboloidEvenReprodKernel {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Matrix.PosSemidef (solidHyperboloidEvenReprodKernel d n ϱ) :=
  (isReproducingKernelOn_solidHyperboloidEvenReprodKernel hd n hϱ).posSemidef

/-- Weighted reproducing-kernel formulation of the solid-hyperboloid addition formula with
respect to restricted Lebesgue measure on ${}_\varrho\mathbb{X}^{d+1}$ and Chebyshev weight
$(2 / \omega_{d+1}) W_{0,0}^\varrho(x, t)$. -/
theorem isWeightedReproducingKernelOn_solidHyperboloidEvenReprodKernel {d : ℕ} (hd : 1 ≤ d)
    (n : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    IsWeightedReproducingKernelOn (solidHyperboloidEvenOrthoPolySubmodule d n hϱ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).comap
        (Subtype.val : solidHyperboloid d ϱ → _))
      (fun p ↦ (2 / TauCeti.roundSphereVolume (d + 1)) *
        solidHyperboloidChebyshevWeight d ϱ p.1)
      (solidHyperboloidEvenReprodKernel d n ϱ) := by
  let E := EuclideanSpace ℝ (Fin d) × ℝ; let X := solidHyperboloid d ϱ
  let wE : E → ℝ := fun p ↦ (2 / TauCeti.roundSphereVolume (d + 1)) *
    solidHyperboloidChebyshevWeight d ϱ p
  have hwE_meas : Measurable wE :=
    measurable_const.mul (measurable_solidHyperboloidChebyshevWeight ϱ)
  have hw_nn : ∀ p : X, 0 ≤ wE p.1 := fun p ↦ by
    have hvol := TauCeti.roundSphereVolume_pos (d + 1)
    dsimp only [wE]; rw [solidHyperboloidChebyshevWeight_apply]; positivity
  change IsWeightedReproducingKernelOn _ _ (wE ∘ Subtype.val) _
  rw [isWeightedReproducingKernelOn_iff_withDensity (hwE_meas.comp measurable_subtype_coe) hw_nn]
  have hemb : MeasurableEmbedding (Subtype.val : X → E) :=
    MeasurableEmbedding.subtype_coe (measurableSet_solidHyperboloid ϱ)
  have hmap := hemb.map_withDensity_comp (μ := (volume : Measure E).comap (Subtype.val : X → E))
    (fun p : E ↦ ENNReal.ofReal (wE p))
  rw [hemb.map_comap, Subtype.range_coe, ← map_coe_solidHyperboloidChebyshevMeasure hd hϱ] at hmap
  have hcomap := congrArg (Measure.comap (Subtype.val : X → E)) hmap
  rw [hemb.comap_map, hemb.comap_map] at hcomap
  exact hcomap ▸ isReproducingKernelOn_solidHyperboloidEvenReprodKernel hd n hϱ

private def subZeroEquivFinTwo : {i : Fin 3 // i ≠ 0} ≃ Fin 2 where
  toFun
    | ⟨0, h⟩ => absurd rfl h
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
  invFun
    | 0 => ⟨1, by decide⟩
    | 1 => ⟨2, by decide⟩
  left_inv := fun ⟨i, hi⟩ ↦ match i, hi with
    | 0, h => absurd rfl h
    | 1, _ => rfl
    | 2, _ => rfl
  right_inv := fun j ↦ match j with
    | 0 => rfl
    | 1 => rfl

/-- **Counterexample to the single-branch reproducing claim in Section 4.3** (`main.tex`, lines
888--889): even for the dimension- and sign-repaired kernel `P_n^{+,+}`, at `d = 1, n = 2` there
exist `Q ∈ solidHyperboloidEvenOrthoPolySubmodule 1 2 hϱ` ($Q(x, t) = 3 x_0^2 - 1$) and
`p : solidHyperboloid 1 ϱ` such that `∫ q, P_2^{+,+}(p, q) Q(q) dμ(q) ≠ Q(p)`. -/
theorem solidHyperboloid_branchPlusPlus_not_reproducing_counterexample {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∃ Q ∈ solidHyperboloidEvenOrthoPolySubmodule 1 2 hϱ,
      ∃ p : solidHyperboloid 1 ϱ,
        ∫ q, solidHyperboloidBranchKernel 1 2 ϱ false false p q * Q q
          ∂solidHyperboloidChebyshevMeasure 1 hϱ ≠ Q p := by
  let E := EuclideanSpace ℝ (Fin 3); let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  let Q : solidHyperboloid 1 ϱ → ℝ := fun q ↦ 3 * (q.1.1 0) ^ 2 - 1
  let Hpoly : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 2 * (MvPolynomial.X 0) ^ 2 - (MvPolynomial.X 1) ^ 2 - (MvPolynomial.X 2) ^ 2
  have hH_deg2 : Hpoly.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 3)).pow 2 |>.C_mul 2).sub
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 3)).pow 2) |>.sub
      ((MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow 2)
  have hH_lap : MvPolynomial.laplacian Hpoly = 0 := by
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three]
    have hp0 : MvPolynomial.pderiv 0 Hpoly = MvPolynomial.C 4 * MvPolynomial.X 0 := by
      suffices h : MvPolynomial.pderiv 0 Hpoly = MvPolynomial.C 2 * (2 * MvPolynomial.X 0) by
        rw [h, map_ofNat, map_ofNat]; ring
      simp [Hpoly]
    have hp1 : MvPolynomial.pderiv 1 Hpoly = -(MvPolynomial.C 2 * MvPolynomial.X 1) := by
      suffices h : MvPolynomial.pderiv 1 Hpoly = -(2 * MvPolynomial.X 1) by
        rw [h, map_ofNat]
      simp [Hpoly]
    have hp2 : MvPolynomial.pderiv 2 Hpoly = -(MvPolynomial.C 2 * MvPolynomial.X 2) := by
      suffices h : MvPolynomial.pderiv 2 Hpoly = -(2 * MvPolynomial.X 2) by
        rw [h, map_ofNat]
      simp [Hpoly]
    rw [hp0, hp1, hp2]
    simp only [Fin.isValue, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_eq_same,
      smul_eq_mul, mul_one, MvPolynomial.derivation_C, mul_zero, add_zero, map_neg]
    rw [map_ofNat, map_ofNat]; ring
  have hQ_poly : Q ∈ solidHyperboloidEvenPolySubmodule 1 2 ϱ := by
    refine mem_solidHyperboloidEvenPolySubmodule_iff.mpr
      ⟨MvPolynomial.C 3 * (MvPolynomial.X (Fin.castSucc 0)) ^ 2 - MvPolynomial.C 1,
      ?_, fun s hs ↦ ?_, fun q ↦ ?_⟩
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]
            exact (MvPolynomial.totalDegree_pow _ _).trans
              (by rw [MvPolynomial.totalDegree_X, mul_one]))
    · rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hs) with hs1 | hs1
      · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs1) with ⟨a, ha, b, hb, rfl⟩
        have ha0 : a = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
        have hb0 : b = Finsupp.single (Fin.castSucc 0) 2 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial] at hb
          simp only [one_ne_zero, ↓reduceIte] at hb
          exact Finset.mem_singleton.mp hb
        subst ha0 hb0; simp
      · rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hs1) with rfl; simp
    · simp only [Q, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fin.snoc_castSucc]
  have hQ_sph (s : ℝ) (hs : s ^ 2 = 1) (η : S) :
      Q (sphereToSolidHyperboloid 1 hϱ s hs η) = MvPolynomial.sphereEval Hpoly η := by
    have hnorm := EuclideanSpace.norm_sq_eq (η : E)
    rw [mem_sphere_zero_iff_norm.mp η.2, one_pow, Fin.sum_univ_three] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    rw [MvPolynomial.sphereEval_apply]
    simp only [Q, Hpoly, sphereToSolidHyperboloid_fst_apply, map_sub, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    change 3 * ((η : E) 0) ^ 2 - 1 = 2 * ((η : E) 0) ^ 2 - ((η : E) 1) ^ 2 - ((η : E) 2) ^ 2
    linarith
  have hQ_orth : Q ∈ solidHyperboloidEvenOrthoPolySubmodule 1 2 hϱ := by
    refine (mem_solidHyperboloidEvenOrthoPolySubmodule_iff hϱ).mpr ⟨hQ_poly, fun m hm R hR ↦ ?_⟩
    obtain ⟨P', hP'_deg, hP'_ev⟩ := exists_spherePoly_of_solidHyperboloidEvenPoly hϱ hR
    have hcontQR : Continuous (fun p : solidHyperboloid 1 ϱ ↦ Q p * R p) :=
      (continuous_of_mem_solidHyperboloidEvenPoly hQ_poly).mul
        (continuous_of_mem_solidHyperboloidEvenPoly hR)
    rw [integral_solidHyperboloidChebyshevMeasure hϱ hcontQR]
    have hH_harm : Hpoly ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 2 :=
      MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hH_deg2, hH_lap⟩
    have horth_s (s : ℝ) (hs : s ^ 2 = 1) :
        ∫ η : S, Q (sphereToSolidHyperboloid 1 hϱ s hs η) *
          R (sphereToSolidHyperboloid 1 hϱ s hs η) ∂μS = 0 := by
      rw [show (fun η : S ↦ Q (sphereToSolidHyperboloid 1 hϱ s hs η) *
            R (sphereToSolidHyperboloid 1 hϱ s hs η)) =
          fun η : S ↦ MvPolynomial.sphereEval Hpoly η * MvPolynomial.sphereEval P' η from
          funext fun η ↦ by rw [hQ_sph s hs η, hP'_ev s hs η]]
      obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
        (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
      have hfun2 : (fun η : S ↦ MvPolynomial.sphereEval Hpoly η *
            MvPolynomial.sphereEval P' η) =
          fun η : S ↦ ∑ k ∈ Finset.range (m + 1),
            MvPolynomial.sphereEval Hpoly η * Yfam k η := by
        ext η; rw [hYfam_sum]; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
      rw [hfun2, integral_finsetSum (Finset.range (m + 1))
        (f := fun k η ↦ MvPolynomial.sphereEval Hpoly η * Yfam k η) fun k _ ↦
        ((MvPolynomial.sphereEval Hpoly).continuous.mul
          (Yfam k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le) with
        ⟨pk, hpk, hpk_eq⟩
      rw [← hpk_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hH_harm hpk
        (Nat.ne_of_gt (lt_of_le_of_lt hk_le hm))
    rw [horth_s 1 (by norm_num), horth_s (-1) (by norm_num)]; norm_num
  let ξ₀v : E := WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hξ₀_mem : ξ₀v ∈ S := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [ξ₀v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, zero_pow two_ne_zero, zero_add]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let ξ₀ : S := ⟨ξ₀v, hξ₀_mem⟩
  let p := sphereToSolidHyperboloid 1 hϱ 1 (by norm_num) ξ₀
  refine ⟨Q, hQ_orth, p, ?_⟩
  have hZ2 (t : ℝ) :
      (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) 2).eval t = (15 / 2 : ℝ) * t ^ 2 - 5 / 2 := by
    rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_half_two]; simp; ring
  have hp_fst : p.1.1 = 0 := by
    ext i; fin_cases i; simp [p, sphereToSolidHyperboloid_fst_apply, ξ₀, ξ₀v]
  have hp_r1 : Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) = 1 / Real.sqrt 2 := by
    rw [(solidHyperboloid_norm_sq_of_sphere 1 hϱ 1 (by norm_num) ξ₀).1, Real.sqrt_sq_eq_abs]
    simp [ξ₀, ξ₀v, abs_of_nonneg]
  have hp_r2 : Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) = 1 / Real.sqrt 2 := by
    rw [(solidHyperboloid_norm_sq_of_sphere 1 hϱ 1 (by norm_num) ξ₀).2, Real.sqrt_sq_eq_abs]
    simp [ξ₀, ξ₀v, abs_of_nonneg]
  have hQp : Q p = -1 := by simp [Q, hp_fst]
  have hK_pull (s : ℝ) (hs : s ^ 2 = 1) (η : S) :
      solidHyperboloidBranchKernel 1 2 ϱ false false p (sphereToSolidHyperboloid 1 hϱ s hs η) =
        (MvPolynomial.zonalHarmonic 2 ξ₀ : C(S, ℝ)) η +
          (15 / 2 : ℝ) * (|(η : E) 1 * (η : E) 2| - (η : E) 1 * (η : E) 2) := by
    obtain ⟨hq1, hq2⟩ := solidHyperboloid_norm_sq_of_sphere 1 hϱ s hs η
    have hs1 : Real.sqrt ((sphereToSolidHyperboloid 1 hϱ s hs η).1.2 ^ 2 - ϱ ^ 2 -
        ‖(sphereToSolidHyperboloid 1 hϱ s hs η).1.1‖ ^ 2) = |(η : E) 1| := by
      rw [hq1, Real.sqrt_sq_eq_abs]; rfl
    have hs2 : Real.sqrt (1 + ϱ ^ 2 - (sphereToSolidHyperboloid 1 hϱ s hs η).1.2 ^ 2) =
        |(η : E) 2| := by rw [hq2, Real.sqrt_sq_eq_abs]; rfl
    rw [zonalHarmonic_eq_eval_scaledGegenbauerPoly (d := 2) (by norm_num) 2 ξ₀ η,
      show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num, solidHyperboloidBranchKernel_apply,
      Nat.cast_one, hp_r1, hp_r2, hp_fst, inner_zero_left, zero_add, hs1, hs2,
      show ⟪(ξ₀ : E), (η : E)⟫ = (1 / Real.sqrt 2) * (η : E) 1 + (1 / Real.sqrt 2) * (η : E) 2 by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [ξ₀, ξ₀v, RCLike.inner_apply, conj_trivial]; ring]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hZ2]
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [add_sq, add_sq,
      show 2 * (1 / Real.sqrt 2 * (η : E) 1) * (1 / Real.sqrt 2 * (η : E) 2) =
        ((1 / Real.sqrt 2) ^ 2 * 2) * ((η : E) 1 * (η : E) 2) by ring,
      show 2 * (1 / Real.sqrt 2 * |(η : E) 1|) * (1 / Real.sqrt 2 * |(η : E) 2|) =
        ((1 / Real.sqrt 2) ^ 2 * 2) * |(η : E) 1 * (η : E) 2| by rw [abs_mul]; ring,
      hsq2, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hcontK : Continuous (fun q : solidHyperboloid 1 ϱ ↦
      solidHyperboloidBranchKernel 1 2 ϱ false false p q * Q q) := by
    have hc1 : Continuous (fun q : solidHyperboloid 1 ϱ ↦ ⟪p.1.1, q.1.1⟫) :=
      continuous_const.inner (continuous_fst.comp continuous_subtype_val)
    have hrad1 : Continuous (fun q : solidHyperboloid 1 ϱ ↦
        Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) :=
      Real.continuous_sqrt.comp ((((continuous_snd.comp continuous_subtype_val).pow 2).sub
        continuous_const).sub ((continuous_fst.comp continuous_subtype_val).norm.pow 2))
    have hrad2 : Continuous (fun q : solidHyperboloid 1 ϱ ↦ Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_snd.comp continuous_subtype_val).pow 2))
    have hcK : Continuous (fun q : solidHyperboloid 1 ϱ ↦
        solidHyperboloidBranchKernel 1 2 ϱ false false p q) := by
      let g : solidHyperboloid 1 ϱ → ℝ := fun q ↦
        ⟪p.1.1, q.1.1⟫ + (1 : ℝ) * (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
          Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
          (1 : ℝ) * (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2))
      have hg_cont : Continuous g :=
        (hc1.add (continuous_const.mul (continuous_const.mul hrad1))).add
          (continuous_const.mul (continuous_const.mul hrad2))
      have hfun : (fun q : solidHyperboloid 1 ϱ ↦
            solidHyperboloidBranchKernel 1 2 ϱ false false p q) =
          fun q ↦ (scaledGegenbauerPoly ℝ ((1 : ℝ) / 2) 2).eval (g q) := by
        ext q; simp [solidHyperboloidBranchKernel_apply, g]
      rw [hfun]
      exact (scaledGegenbauerPoly ℝ ((1 : ℝ) / 2) 2).continuous.comp hg_cont
    exact hcK.mul (continuous_of_mem_solidHyperboloidEvenPoly hQ_poly)
  rw [integral_solidHyperboloidChebyshevMeasure hϱ hcontK]
  have hH_harm : Hpoly ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 2 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hH_deg2, hH_lap⟩
  have hrep_z : ∫ η : S, (MvPolynomial.zonalHarmonic 2 ξ₀ : C(S, ℝ)) η *
      MvPolynomial.sphereEval Hpoly η ∂μS = -1 := by
    rw [MvPolynomial.integral_zonalHarmonic_mul 2 ξ₀
      ⟨MvPolynomial.sphereEval Hpoly,
        MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hH_harm⟩]
    change MvPolynomial.sphereEval Hpoly ξ₀ = -1
    rw [← hQ_sph 1 (by norm_num) ξ₀]; exact hQp
  have hodd_int : ∫ η : S, (η : E) 1 * (η : E) 2 * MvPolynomial.sphereEval Hpoly η ∂μS = 0 := by
    let U1 := flipCoordLinearIsometry 1 (1 : Fin 3)
    have hsym := ((measurePreserving_flipCoord_unitSphere U1).integral_comp
      (U1.isometry_unitSphereEquiv.continuous.measurableEmbedding
        U1.unitSphereEquiv.injective)
      (g := fun η : S ↦ (η : E) 1 * (η : E) 2 * MvPolynomial.sphereEval Hpoly η)).symm
    have hneg : (fun η : S ↦ (U1.unitSphereEquiv η : E) 1 * (U1.unitSphereEquiv η : E) 2 *
          MvPolynomial.sphereEval Hpoly (U1.unitSphereEquiv η)) =
        fun η : S ↦ -((η : E) 1 * (η : E) 2 * MvPolynomial.sphereEval Hpoly η) := by
      ext η
      have hc (k : Fin 3) : (U1.unitSphereEquiv η : E).ofLp k = (U1 (η : E)).ofLp k :=
        congrArg (fun v : E ↦ v.ofLp k) (U1.coe_unitSphereEquiv_apply η)
      have h0 : (U1.unitSphereEquiv η : E) 0 = (η : E) 0 := by
        rw [hc, flipCoord_apply]; simp
      have h1 : (U1.unitSphereEquiv η : E) 1 = -(η : E) 1 := by
        rw [hc, flipCoord_apply]; simp
      have h2 : (U1.unitSphereEquiv η : E) 2 = (η : E) 2 := by
        rw [hc, flipCoord_apply]; simp
      rw [MvPolynomial.sphereEval_apply, MvPolynomial.sphereEval_apply]
      simp only [Hpoly, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Fin.isValue]
      rw [h0, h1, h2]; ring
    rw [hneg, integral_neg] at hsym; linarith
  have habs_int_neg :
      ∫ η : S, |(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η ∂μS < 0 := by
    let sqMap : S → E := fun u ↦ WithLp.toLp 2 fun i ↦ (u : E).ofLp i ^ 2
    have hsq_mp := TauCeti.Probability.map_sq_uniformSphereMeasure (ι := Fin 3)
    have hdir := TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
      (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (0 : Fin 3)
    have hrew_S : (fun η : S ↦ |(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η) =
        (fun y : E ↦ Real.sqrt (y 1 * y 2) * (3 * y 0 - 1)) ∘ sqMap := by
      ext η; simp only [Function.comp_apply, sqMap, ← hQ_sph 1 (by norm_num) η, Q,
        sphereToSolidHyperboloid_fst_apply]
      rw [← Real.sqrt_sq_eq_abs ((η : E) 1 * (η : E) 2), mul_pow]
      congr 2
    have hcont_y : Continuous (fun y : E ↦ Real.sqrt (y 1 * y 2) * (3 * y 0 - 1)) :=
      (Real.continuous_sqrt.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).mul
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2))).mul
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).sub continuous_const)
    have hsq_cont : Continuous sqMap := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp continuous_subtype_val).pow 2)
    have hi_S : Integrable (fun y : E ↦ Real.sqrt (y 1 * y 2) * (3 * y 0 - 1))
        (μS.map sqMap) :=
      (integrable_map_measure hcont_y.aestronglyMeasurable hsq_cont.measurable.aemeasurable).mpr
        ((hcont_y.comp hsq_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have hi_dir : Integrable (fun y : E ↦ Real.sqrt (y 1 * y 2) * (3 * y 0 - 1))
        (TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) :=
      hsq_mp ▸ hi_S
    have h_to_dir : ∫ η : S, |(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η ∂μS =
        ∫ y : E, Real.sqrt (y 1 * y 2) * (3 * y 0 - 1)
          ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
      rw [hrew_S]
      change ∫ η : S, (fun y : E ↦ Real.sqrt (y 1 * y 2) * (3 * y 0 - 1)) (sqMap η) ∂μS = _
      rw [← integral_map hsq_cont.measurable.aemeasurable hi_S.aestronglyMeasurable, hsq_mp]
    let e2 := subZeroEquivFinTwo
    let cD : ℝ := Real.Gamma (3 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) ^ 3
    have hcD_pos : 0 < cD := div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 3)
    let R2 : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}
    let fD : ({i : Fin 3 // i ≠ 0} → ℝ) → ℝ := fun x ↦
      Real.sqrt ((TauCeti.Probability.dirichletChart 0 x).ofLp 1 *
        (TauCeti.Probability.dirichletChart 0 x).ofLp 2) *
        (3 * (TauCeti.Probability.dirichletChart 0 x).ofLp 0 - 1) *
        TauCeti.Probability.dirichletChartPDFReal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 x
    let pEquiv : ({i : Fin 3 // i ≠ 0} → ℝ) ≃ᵐ (ℝ × ℝ) :=
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e2).trans MeasurableEquiv.finTwoArrow
    have hpEquiv_mp : MeasurePreserving pEquiv volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e2).trans
        (volume_preserving_finTwoArrow ℝ)
    let gR2 : ℝ × ℝ → ℝ := fun z ↦
      if z ∈ R2 then cD * ((2 - 3 * z.1 - 3 * z.2) * (1 - z.1 - z.2) ^ (-1 / 2 : ℝ)) else 0
    have hfD_eq : fD = gR2 ∘ pEquiv := by
      ext x
      have hx1 : (pEquiv x).1 = x ⟨1, by decide⟩ := by
        simp [pEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e2,
          subZeroEquivFinTwo]
      have hx2 : (pEquiv x).2 = x ⟨2, by decide⟩ := by
        simp [pEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e2,
          subZeroEquivFinTwo]
      have hsum : (∑ j : {i : Fin 3 // i ≠ 0}, x j) = x ⟨1, by decide⟩ + x ⟨2, by decide⟩ := by
        have hsub := Fintype.sum_equiv e2 x (fun k ↦ x (e2.symm k))
          (fun i ↦ by rw [e2.symm_apply_apply])
        rw [hsub, Fin.sum_univ_two]; rfl
      by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion 0
      · have hx' := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx
        have h1pos : 0 < x ⟨1, by decide⟩ := hx'.1 ⟨1, by decide⟩
        have h2pos : 0 < x ⟨2, by decide⟩ := hx'.1 ⟨2, by decide⟩
        have hcond : pEquiv x ∈ R2 := by
          change 0 < (pEquiv x).1 ∧ 0 < (pEquiv x).2 ∧ (pEquiv x).1 + (pEquiv x).2 < 1
          rw [hx1, hx2]; exact ⟨h1pos, h2pos, by rw [← hsum]; exact hx'.2⟩
        dsimp only [fD, Function.comp_apply, gR2]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
          TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide : (1 : Fin 3) ≠ 0),
          TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide : (2 : Fin 3) ≠ 0),
          TauCeti.Probability.dirichletChart_apply_self 0 x, hsum,
          TauCeti.Probability.dirichletChartPDFReal_of_mem _ hx, hsum]
        have hprod2 : (∏ j : {i : Fin 3 // i ≠ 0}, x j ^ ((1 / 2 : ℝ) - 1)) =
            (x ⟨1, by decide⟩) ^ (-1 / 2 : ℝ) * (x ⟨2, by decide⟩) ^ (-1 / 2 : ℝ) := by
          have hsub := Fintype.prod_equiv e2
            (fun j : {i : Fin 3 // i ≠ 0} ↦ x j ^ ((1 / 2 : ℝ) - 1))
            (fun k : Fin 2 ↦ x (e2.symm k) ^ ((1 / 2 : ℝ) - 1))
            (fun i ↦ by rw [e2.symm_apply_apply])
          rw [hsub, Fin.prod_univ_two]
          change x ⟨1, by decide⟩ ^ ((1 / 2 : ℝ) - 1) * x ⟨2, by decide⟩ ^ ((1 / 2 : ℝ) - 1) = _
          norm_num
        rw [show (∑ _ : Fin 3, (1 / 2 : ℝ)) = 3 / 2 by norm_num,
          show (∏ _ : Fin 3, Real.Gamma (1 / 2 : ℝ)) = Real.Gamma (1 / 2 : ℝ) ^ 3 by norm_num,
          hprod2, hx1, hx2]
        have hcan : Real.sqrt (x ⟨1, by decide⟩ * x ⟨2, by decide⟩) *
            ((x ⟨1, by decide⟩) ^ (-1 / 2 : ℝ) * (x ⟨2, by decide⟩) ^ (-1 / 2 : ℝ)) = 1 := by
          rw [Real.sqrt_mul h1pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            show (x ⟨1, by decide⟩) ^ (1 / 2 : ℝ) * (x ⟨2, by decide⟩) ^ (1 / 2 : ℝ) *
              ((x ⟨1, by decide⟩) ^ (-1 / 2 : ℝ) * (x ⟨2, by decide⟩) ^ (-1 / 2 : ℝ)) =
              ((x ⟨1, by decide⟩) ^ (1 / 2 : ℝ) * (x ⟨1, by decide⟩) ^ (-1 / 2 : ℝ)) *
              ((x ⟨2, by decide⟩) ^ (1 / 2 : ℝ) * (x ⟨2, by decide⟩) ^ (-1 / 2 : ℝ)) by ring,
            ← Real.rpow_add h1pos, ← Real.rpow_add h2pos,
            show (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, Real.rpow_zero,
            mul_one]
        rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by norm_num,
          sub_add_eq_sub_sub 1 (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)]
        linear_combination ((Real.Gamma (3 / 2) / Real.Gamma (1 / 2) ^ 3) *
          (3 * (1 - x ⟨1, by decide⟩ - x ⟨2, by decide⟩) - 1) *
          (1 - x ⟨1, by decide⟩ - x ⟨2, by decide⟩) ^ (-1 / 2 : ℝ)) * hcan
      · have hnot : pEquiv x ∉ R2 := by
          intro h; apply hx; rw [TauCeti.Probability.mem_dirichletChartRegion_iff, hsum]
          change 0 < (pEquiv x).1 ∧ 0 < (pEquiv x).2 ∧ (pEquiv x).1 + (pEquiv x).2 < 1 at h
          rw [hx1, hx2] at h; refine ⟨fun ⟨j, hj⟩ ↦ ?_, h.2.2⟩
          match j, hj with
          | 0, hj => exact absurd rfl hj
          | 1, _ => exact h.1
          | 2, _ => exact h.2.1
        dsimp only [fD, Function.comp_apply, gR2]
        rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem _ hx, mul_zero,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
    have hcomp_int : Integrable fD volume := by
      have hbd (x : {i : Fin 3 // i ≠ 0} → ℝ) : ‖fD x‖ ≤
          2 * TauCeti.Probability.dirichletChartPDFReal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 x := by
        by_cases hx : x ∈ TauCeti.Probability.dirichletChartRegion 0
        · have hx' := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hx
          have hpdf_nn := TauCeti.Probability.dirichletChartPDFReal_nonneg
            (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) 0 x
          have hc1 : (TauCeti.Probability.dirichletChart 0 x).ofLp 1 ≤ 1 := by
            rw [TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide)]
            exact (Finset.single_le_sum (fun j _ ↦ (hx'.1 j).le)
              (Finset.mem_univ _)).trans hx'.2.le
          have hc2 : (TauCeti.Probability.dirichletChart 0 x).ofLp 2 ≤ 1 := by
            rw [TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide)]
            exact (Finset.single_le_sum (fun j _ ↦ (hx'.1 j).le)
              (Finset.mem_univ _)).trans hx'.2.le
          have hc1_nn : 0 ≤ (TauCeti.Probability.dirichletChart 0 x).ofLp 1 := by
            rw [TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide)]
            exact (hx'.1 _).le
          have hc2_nn : 0 ≤ (TauCeti.Probability.dirichletChart 0 x).ofLp 2 := by
            rw [TauCeti.Probability.dirichletChart_apply_of_ne 0 x (by decide)]
            exact (hx'.1 _).le
          have hc0_0 : 0 ≤ (TauCeti.Probability.dirichletChart 0 x).ofLp 0 := by
            rw [TauCeti.Probability.dirichletChart_apply_self]; linarith [hx'.2]
          have hc0_1 : (TauCeti.Probability.dirichletChart 0 x).ofLp 0 ≤ 1 := by
            rw [TauCeti.Probability.dirichletChart_apply_self]
            have hsum_nn : 0 ≤ ∑ j : {i : Fin 3 // i ≠ 0}, x j :=
              Finset.sum_nonneg fun j _ ↦ (hx'.1 j).le
            linarith
          have hsq_le : Real.sqrt ((TauCeti.Probability.dirichletChart 0 x).ofLp 1 *
              (TauCeti.Probability.dirichletChart 0 x).ofLp 2) ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
          have hlin_abs : |3 * (TauCeti.Probability.dirichletChart 0 x).ofLp 0 - 1| ≤ 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : Real.sqrt ((TauCeti.Probability.dirichletChart 0 x).ofLp 1 *
              (TauCeti.Probability.dirichletChart 0 x).ofLp 2) *
              |3 * (TauCeti.Probability.dirichletChart 0 x).ofLp 0 - 1| ≤ 2 :=
            (mul_le_mul hsq_le hlin_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
          dsimp only [fD]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpdf_nn,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right h2 hpdf_nn
        · dsimp only [fD]
          rw [TauCeti.Probability.dirichletChartPDFReal_of_notMem _ hx, mul_zero, norm_zero,
            mul_zero]
      have hm0 : Measurable (fun x : {i : Fin 3 // i ≠ 0} → ℝ ↦
          TauCeti.Probability.dirichletChart 0 x 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp
          TauCeti.Probability.measurable_dirichletChart
      have hm1 : Measurable (fun x : {i : Fin 3 // i ≠ 0} → ℝ ↦
          TauCeti.Probability.dirichletChart 0 x 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable.comp
          TauCeti.Probability.measurable_dirichletChart
      have hm2 : Measurable (fun x : {i : Fin 3 // i ≠ 0} → ℝ ↦
          TauCeti.Probability.dirichletChart 0 x 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable.comp
          TauCeti.Probability.measurable_dirichletChart
      have hm_fD : Measurable fD :=
        ((Real.continuous_sqrt.measurable.comp (hm1.mul hm2)).mul
          ((measurable_const.mul hm0).sub measurable_const)).mul
          (TauCeti.Probability.measurable_dirichletChartPDFReal _ _)
      exact ((TauCeti.Probability.integrable_dirichletChartPDFReal
        (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) 0).const_mul 2).mono'
        hm_fD.aestronglyMeasurable (ae_of_all _ hbd)
    have hgR2_int : Integrable gR2 volume :=
      (hpEquiv_mp.integrable_comp_emb pEquiv.measurableEmbedding).mp (hfD_eq ▸ hcomp_int)
    have h_to_R2 : ∫ y : E, Real.sqrt (y 1 * y 2) * (3 * y 0 - 1)
          ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) =
        cD * ∫ z : ℝ × ℝ in R2, (2 - 3 * z.1 - 3 * z.2) * (1 - z.1 - z.2) ^ (-1 / 2 : ℝ) := by
      rw [hdir] at hi_dir
      have hfun_pdf : TauCeti.Probability.dirichletChartPDF (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 =
          fun x ↦ ENNReal.ofReal
            (TauCeti.Probability.dirichletChartPDFReal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 x) :=
        funext fun x ↦ TauCeti.Probability.dirichletChartPDF_eq_ofReal _ 0 x
      rw [hdir, integral_map TauCeti.Probability.measurable_dirichletChart.aemeasurable
        hi_dir.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀
        (by rw [hfun_pdf]
            exact (TauCeti.Probability.measurable_dirichletChartPDFReal _
              _).ennreal_ofReal.aemeasurable)
        (ae_of_all _ fun x ↦ by rw [hfun_pdf]; exact ENNReal.ofReal_lt_top)]
      have hcongr :
          (∫ x, (TauCeti.Probability.dirichletChartPDF
              (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 x).toReal •
            (Real.sqrt ((TauCeti.Probability.dirichletChart 0 x).ofLp 1 *
              (TauCeti.Probability.dirichletChart 0 x).ofLp 2) *
              (3 * (TauCeti.Probability.dirichletChart 0 x).ofLp 0 - 1))) = ∫ x, fD x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          rw [TauCeti.Probability.dirichletChartPDF_eq_ofReal (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) 0 x,
            ENNReal.toReal_ofReal (TauCeti.Probability.dirichletChartPDFReal_nonneg
              (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) 0 x),
            smul_eq_mul, mul_comm])
      rw [hcongr, hfD_eq]; dsimp only [Function.comp_apply]
      rw [hpEquiv_mp.integral_comp pEquiv.measurableEmbedding]
      have hmR : MeasurableSet R2 :=
        (measurableSet_lt measurable_const continuous_fst.measurable).inter
          ((measurableSet_lt measurable_const continuous_snd.measurable).inter
            (measurableSet_lt (continuous_fst.add continuous_snd).measurable measurable_const))
      rw [← integral_const_mul, ← integral_indicator hmR]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ R2 <;> simp [gR2, hz]
    have hR2_neg :
        ∫ z : ℝ × ℝ in R2, (2 - 3 * z.1 - 3 * z.2) * (1 - z.1 - z.2) ^ (-1 / 2 : ℝ) < 0 := by
      let g2 : ℝ × ℝ → ℝ := fun z ↦ (2 - 3 * z.1 - 3 * z.2) * (1 - z.1 - z.2) ^ (-1 / 2 : ℝ)
      let f2 : ℝ × ℝ → ℝ := R2.indicator g2
      have hmR : MeasurableSet R2 :=
        (measurableSet_lt measurable_const continuous_fst.measurable).inter
          ((measurableSet_lt measurable_const continuous_snd.measurable).inter
            (measurableSet_lt (continuous_fst.add continuous_snd).measurable measurable_const))
      have hf2_eq : f2 = fun z ↦ cD⁻¹ * gR2 z := by
        ext z; dsimp only [f2, g2, gR2]
        by_cases hz : z ∈ R2
        · rw [indicator_of_mem hz, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
            ← mul_assoc, inv_mul_cancel₀ hcD_pos.ne', one_mul]
        · rw [indicator_of_notMem hz, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hz), mul_zero]
      have hf2_int : Integrable f2 (volume.prod volume) := by
        rw [← Measure.volume_eq_prod ℝ ℝ, hf2_eq]; exact hgR2_int.const_mul cD⁻¹
      rw [← integral_indicator hmR, show R2.indicator g2 = f2 from rfl,
        Measure.volume_eq_prod ℝ ℝ, integral_prod f2 hf2_int]
      have h_slice (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
          (∫ y : ℝ, f2 (x, y)) = 2 * (1 - x) ^ (3 / 2 : ℝ) - 2 * (1 - x) ^ (1 / 2 : ℝ) := by
        have ha_pos : 0 < 1 - x := sub_pos.mpr hx.2
        have hIoo_sub : ∀ y : ℝ, (x, y) ∈ R2 ↔ y ∈ Ioo (0 : ℝ) (1 - x) := fun y ↦ by
          change (0 < x ∧ 0 < y ∧ x + y < 1) ↔ (0 < y ∧ y < 1 - x)
          exact ⟨fun ⟨_, hy, hxy⟩ ↦ ⟨hy, by linarith⟩, fun ⟨hy1, hy2⟩ ↦ ⟨hx.1, hy1, by linarith⟩⟩
        have hfun_y : (fun y : ℝ ↦ f2 (x, y)) =
            (Ioo (0 : ℝ) (1 - x)).indicator (fun y ↦
              3 * (1 - x - y) ^ (1 / 2 : ℝ) - (1 - x - y) ^ (-1 / 2 : ℝ)) := by
          ext y; dsimp only [f2, g2]
          by_cases hy : y ∈ Ioo (0 : ℝ) (1 - x)
          · have hyR : (x, y) ∈ R2 := (hIoo_sub y).mpr hy
            rw [indicator_of_mem hyR, indicator_of_mem hy]
            have hu : 0 < 1 - x - y := sub_pos.mpr hy.2
            have hrp : (1 - x - y) * (1 - x - y) ^ (-1 / 2 : ℝ) = (1 - x - y) ^ (1 / 2 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (1 - x - y)]
              rw [← Real.rpow_add hu]; norm_num
            linear_combination 3 * hrp
          · rw [indicator_of_notMem (mt (hIoo_sub y).mp hy), indicator_of_notMem hy]
        have hi1 : IntervalIntegrable
            (fun y : ℝ ↦ 3 * (1 - x - y) ^ (1 / 2 : ℝ)) volume 0 (1 - x) := by
          have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) volume (1 - x) 0 :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2)).symm
          simpa only [sub_self, sub_zero] using (hbase.comp_sub_left (1 - x)).const_mul 3
        have hi2 : IntervalIntegrable
            (fun y : ℝ ↦ (1 - x - y) ^ (-1 / 2 : ℝ)) volume 0 (1 - x) := by
          have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume (1 - x) 0 :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).symm
          simpa only [sub_self, sub_zero] using hbase.comp_sub_left (1 - x)
        rw [hfun_y, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) (1 - x),
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (1 - x),
          sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
          integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
          Real.zero_rpow (by norm_num), sub_zero, sub_zero]
        norm_num; ring
      have h_out : (fun x : ℝ ↦ ∫ y : ℝ, f2 (x, y)) =
          (Ioo (0 : ℝ) 1).indicator (fun x ↦
            2 * (1 - x) ^ (3 / 2 : ℝ) - 2 * (1 - x) ^ (1 / 2 : ℝ)) := by
        ext x
        by_cases hx : x ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hx, h_slice x hx]
        · rw [indicator_of_notMem hx]
          have h0 : ∀ y : ℝ, f2 (x, y) = 0 := fun y ↦ by
            dsimp only [f2]
            refine indicator_of_notMem (fun (hxy : (x, y) ∈ R2) ↦ hx ⟨hxy.1, ?_⟩) g2
            linarith [hxy.2.1, hxy.2.2]
          simp_rw [h0]; exact integral_zero ℝ ℝ
      have ho1 : IntervalIntegrable (fun x : ℝ ↦ 2 * (1 - x) ^ (3 / 2 : ℝ)) volume 0 1 := by
        have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) volume 1 0 :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 3 / 2)).symm
        simpa only [sub_self, sub_zero] using (hbase.comp_sub_left 1).const_mul 2
      have ho2 : IntervalIntegrable (fun x : ℝ ↦ 2 * (1 - x) ^ (1 / 2 : ℝ)) volume 0 1 := by
        have hbase : IntervalIntegrable (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) volume 1 0 :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2)).symm
        simpa only [sub_self, sub_zero] using (hbase.comp_sub_left 1).const_mul 2
      rw [h_out, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_sub ho1 ho2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) 1,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) 1,
        sub_self, sub_zero, integral_rpow (Or.inl (by norm_num)),
        integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.one_rpow,
        Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
      norm_num
    rw [h_to_dir, h_to_R2]
    exact mul_neg_of_pos_of_neg hcD_pos hR2_neg
  have hiZ : Integrable (fun η : S ↦ (MvPolynomial.zonalHarmonic 2 ξ₀ : C(S, ℝ)) η *
      MvPolynomial.sphereEval Hpoly η) μS :=
    ((MvPolynomial.zonalHarmonic 2 ξ₀).1.continuous.mul
      (MvPolynomial.sphereEval Hpoly).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiAbs : Integrable (fun η : S ↦
      |(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η) μS :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val)).abs.mul
      (MvPolynomial.sphereEval Hpoly).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiOdd : Integrable (fun η : S ↦
      (η : E) 1 * (η : E) 2 * MvPolynomial.sphereEval Hpoly η) μS :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val)).mul
      (MvPolynomial.sphereEval Hpoly).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hval (s : ℝ) (hs : s ^ 2 = 1) :
      ∫ η : S, solidHyperboloidBranchKernel 1 2 ϱ false false p
          (sphereToSolidHyperboloid 1 hϱ s hs η) *
          Q (sphereToSolidHyperboloid 1 hϱ s hs η) ∂μS =
        -1 + (15 / 2 : ℝ) *
          ∫ η : S, |(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η ∂μS := by
    rw [show (fun η : S ↦ solidHyperboloidBranchKernel 1 2 ϱ false false p
        (sphereToSolidHyperboloid 1 hϱ s hs η) *
        Q (sphereToSolidHyperboloid 1 hϱ s hs η)) =
        fun η : S ↦ (MvPolynomial.zonalHarmonic 2 ξ₀ : C(S, ℝ)) η *
          MvPolynomial.sphereEval Hpoly η +
          ((15 / 2 : ℝ) * (|(η : E) 1 * (η : E) 2| * MvPolynomial.sphereEval Hpoly η) -
            (15 / 2 : ℝ) * ((η : E) 1 * (η : E) 2 * MvPolynomial.sphereEval Hpoly η)) from
        funext fun η ↦ by rw [hK_pull s hs η, hQ_sph s hs η]; ring]
    have hdiff := integral_sub (hiAbs.const_mul (15 / 2 : ℝ)) (hiOdd.const_mul (15 / 2 : ℝ))
    have hsum :=
      integral_add hiZ ((hiAbs.const_mul (15 / 2 : ℝ)).sub (hiOdd.const_mul (15 / 2 : ℝ)))
    dsimp only [Pi.sub_apply] at hsum
    rw [hsum, hdiff, integral_const_mul, integral_const_mul,
      hrep_z, hodd_int, mul_zero, sub_zero]
  rw [hval 1 (by norm_num), hval (-1) (by norm_num), hQp]
  linarith

end SolidHyperboloidReproducingKernel

end Papers.arxiv_2204_05696

end
