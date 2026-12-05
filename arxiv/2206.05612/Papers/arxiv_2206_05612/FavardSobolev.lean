module

/- Source paper attribution (adapted work):
   Adapted from: Héctor Pijeira-Cabrera, Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo,
   "Hessenberg-Sobolev matrices and Favard type theorems", arXiv:2206.05612 (v1, 2022-06-11),
   https://arxiv.org/abs/2206.05612. Copyright (c) 2022 Héctor Pijeira-Cabrera,
   Laura Decalo-Salgado, and Ignacio Pérez-Yzquierdo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2206_05612.HankelSobolev
public import Papers.arxiv_2206_05612.HessenbergFormal

/-!
# Characterization of Hessenberg-Sobolev Matrices and Favard-Type Theorems

Formalization of Theorem 2 (`\label{ThCharact-HessenS}`), Theorem 3 (`\label{ThFavardSobolev}`),
and Section 4 (`Favard type theorems`) of Pijeira-Cabrera, Decalo-Salgado, and Pérez-Yzquierdo,
*Hessenberg-Sobolev matrices and Favard type theorems* (arXiv:2206.05612v1):
1. **Operator characterization of Hessenberg-Sobolev matrices**: a non-degenerate lower
   Hessenberg infinite matrix `G` is a Hessenberg-Sobolev matrix of finite index `d` if and only if
   `Ψ(G, 2d + 1) = 0` and `Ψ(G, 2d) ≠ 0`.
2. **Classical Favard theorem and shift-matrix counterexample**: a non-degenerate lower
   Hessenberg infinite matrix `G` admits an infinite-support Borel measure `μ` on `ℝ` with finite
   polynomial moments satisfying `⟨p, q⟩_μ = ⟨p, q⟩_G` for all `p, q ∈ ℝ[X]` if and only if
   `Ψ(G, 1) = 0`; the upper shift matrix `G = U` generates `{1, X, X^2, ...}` with `Ψ(U, 1) ≠ 0`
   and admits no representing measure.
3. **Favard-type theorems for Sobolev orthogonality**: characterization of non-degenerate lower
   Hessenberg infinite matrices `G` represented by a finite-index Sobolev inner product
   `⟨p, q⟩_μ = ⟨p, q⟩_G` in the continuous case (all `d + 1` component Hankel matrices positive
   definite of infinite order), the discrete case (`H_0` positive definite of infinite order and
   `H_1, ..., H_d` positive definite of finite orders), and the discrete-continuous case (`H_d`
   positive definite of infinite order and `H_0, ..., H_{d-1}` positive definite of finite orders).
4. **Intended-domain joint non-vacuity check**: explicit symmetric tridiagonal Jacobi matrix
   `chebyshevJacobi` satisfying all hypotheses of the classical and Sobolev Favard theorems.

## Main declarations

* `Papers.arxiv_2206_05612.isHessenbergSobolevOfIndex_iff_psiOp`
* `Papers.arxiv_2206_05612.polyInner_X_mul_left`,
  `Papers.arxiv_2206_05612.favard_classical`
* `Papers.arxiv_2206_05612.hessenbergInner_upperShift_X_pow`,
  `Papers.arxiv_2206_05612.psiOp_upperShift_one_ne_zero`,
  `Papers.arxiv_2206_05612.not_exists_measure_upperShift`
* `Papers.arxiv_2206_05612.sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq`,
  `Papers.arxiv_2206_05612.favard_sobolev_continuous`,
  `Papers.arxiv_2206_05612.favard_sobolev_continuous_rev`,
  `Papers.arxiv_2206_05612.favard_sobolev_discrete`,
  `Papers.arxiv_2206_05612.favard_sobolev_discrete_rev`,
  `Papers.arxiv_2206_05612.favard_sobolev_discreteCont`,
  `Papers.arxiv_2206_05612.favard_sobolev_discreteCont_rev`,
  `Papers.arxiv_2206_05612.exists_favard_sobolev_continuous`,
  `Papers.arxiv_2206_05612.exists_favard_sobolev_discrete`,
  `Papers.arxiv_2206_05612.exists_favard_sobolev_discreteCont`
* `Papers.arxiv_2206_05612.chebyshevJacobi`,
  `Papers.arxiv_2206_05612.isNonDegenerateHessenberg_chebyshevJacobi`,
  `Papers.arxiv_2206_05612.isHessenbergSobolevOfIndex_chebyshevJacobi_zero`,
  `Papers.arxiv_2206_05612.chebyshevJacobi_satisfies_favard_hypotheses`

## Source correspondence

* `main.tex`: `\label{ThCharact-HessenS}`,
  `\label{ThCharact-HessenS-01}`, `\label{ThFavardSobolev}`, `\label{3D-InnerProd}`,
  `\label{Th-Favard}`, Example in Section 4 (lines 602–612), `\label{ThFavardSobolevDiscrete}`,
  `\label{ThFavardSobolevDiscreteCont}`.
-/

@[expose] public section

namespace Papers.arxiv_2206_05612

open Papers.arxiv_2206_05612
open Finset Function Polynomial Matrix MeasureTheory
open scoped BigOperators Matrix

/-! ### 1. Operator Characterization of Hessenberg-Sobolev Matrices -/

/-- **Intrinsic operator characterization of Hessenberg-Sobolev matrices**: a non-degenerate lower
Hessenberg infinite matrix `G` is a Hessenberg-Sobolev matrix of finite index `d` (with initial
normalization `t₀ > 0`) if and only if `Ψ(G, 2d + 1) = 0` and `Ψ(G, 2d) ≠ 0`. -/
theorem isHessenbergSobolevOfIndex_iff_psiOp {G : Matrix ℕ ℕ ℝ}
    (hG : IsNonDegenerateHessenberg G) {t₀ : ℝ} (ht₀ : 0 < t₀) {d : ℕ} :
    IsHessenbergSobolevOfIndex G t₀ d ↔
      psiOp G (2 * d + 1) = 0 ∧ psiOp G (2 * d) ≠ 0 := by
  rw [isHessenbergSobolevOfIndex_iff, isHankelSobolevOfIndex_iff_phiOp,
    psiOp_eq_zero_iff_phiOp_eq_zero hG ht₀ (2 * d + 1),
    (psiOp_eq_zero_iff_phiOp_eq_zero hG ht₀ (2 * d)).ne]
  exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hG, isSymm_formalMomentMatrix G t₀, h1, h2⟩⟩

/-! ### 2. Classical Favard Theorem and the Upper-Shift Counterexample -/

/-- Multiplication by `X` is symmetric with respect to the polynomial `L^2(μ)` inner product:
`⟨X * p, q⟩_μ = ⟨p, X * q⟩_μ`. -/
theorem polyInner_X_mul_left (μ : Measure ℝ) (p q : ℝ[X]) :
    polyInner μ (X * p) q = polyInner μ p (X * q) := by
  simp only [polyInner_def, Polynomial.eval_mul, Polynomial.eval_X]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- **Classical Favard theorem**: for a non-degenerate lower Hessenberg infinite matrix `G` and
initial normalization `t₀ > 0`, there exists a Borel measure `μ` on `ℝ` with finite polynomial
moments and infinite topological support representing `⟨p, q⟩_G = ⟨p, q⟩_μ` for all `p, q ∈ ℝ[X]`
if and only if `Ψ(G, 1) = 0` (i.e. `G` is symmetric tridiagonal). -/
theorem favard_classical {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (∃ μ : Measure ℝ, HasFiniteMoments μ ∧ (Measure.support μ).Infinite ∧
      ∀ p q : ℝ[X], polyInner μ p q = hessenbergInner G t₀ p q) ↔
    psiOp G 1 = 0 := by
  refine ⟨fun ⟨μ, _, _, heq⟩ ↦ ?_, fun hpsi ↦ ?_⟩
  · have hsymm : Gᵀ = G := by
      ext j k
      rw [Matrix.transpose_apply, ← hessenbergInner_X_mul_hessenbergPoly hG ht₀ k j,
        ← hessenbergInner_X_mul_hessenbergPoly hG ht₀ j k, ← heq, polyInner_X_mul_left, heq,
        hessenbergInner_comm]
    rw [psiOp_one, hsymm, sub_self]
  · have hphi : phiOp (formalMomentMatrix G t₀) 1 = 0 :=
      (psiOp_eq_zero_iff_phiOp_eq_zero hG ht₀ 1).mp hpsi
    have hhankel : IsInfHankel (formalMomentMatrix G t₀) :=
      isInfHankel_iff_upperShift_comm.mpr (by rwa [← phiOp_one])
    have hpd : IsPosDefInfiniteOrder (infHankelOfSeq (formalMomentMatrix G t₀ 0)) := by
      rw [← hhankel.eq_infHankelOfSeq]
      exact isPosDefInfiniteOrder_formalMomentMatrix hG ht₀
    obtain ⟨μ, hrep, hsupp⟩ :=
      exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mpr hpd
    refine ⟨μ, hasFiniteMoments_iff.mpr hrep.integrable_pow, hsupp, fun p q ↦ ?_⟩
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, q.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow, q.as_sum_range_C_mul_X_pow]
    have hm : HasFiniteMoments μ := hasFiniteMoments_iff.mpr hrep.integrable_pow
    rw [polyInner_sum_left hm]
    simp_rw [polyInner_sum_right hm, polyInner_C_mul_left, polyInner_C_mul_right]
    rw [hessenbergInner_sum_left]
    simp_rw [hessenbergInner_sum_right, hessenbergInner_C_mul_left, hessenbergInner_C_mul_right,
      hessenbergInner_X_pow_X_pow]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [polyInner_def]
    have hpow : (∫ x : ℝ, (X ^ i : ℝ[X]).eval x * (X ^ j : ℝ[X]).eval x ∂μ) =
        ∫ x : ℝ, x ^ (i + j) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [pow_add])
    rw [hpow, hrep.integral_pow_eq, hhankel.apply_eq_zero_add i j]

/-- The monomials `{1, X, X^2, ...}` are orthonormal with respect to `hessenbergInner upperShift 1`.
-/
theorem hessenbergInner_upperShift_X_pow (m n : ℕ) :
    hessenbergInner upperShift 1 (X ^ m) (X ^ n) = if m = n then 1 else 0 := by
  rw [← hessenbergPoly_upperShift_one m, ← hessenbergPoly_upperShift_one n]
  exact hessenbergInner_hessenbergPoly
    isMonicLowerHessenberg_upperShift.isNonDegenerateHessenberg zero_lt_one m n

/-- Because `U` is not symmetric, `Ψ(U, 1) = Uᵀ - U ≠ 0`. -/
theorem psiOp_upperShift_one_ne_zero : psiOp upperShift 1 ≠ 0 := by
  intro h0
  have h01 := congrFun (congrFun h0 0) 1
  simp [psiOp_one] at h01

/-- **Upper-shift counterexample to measure representation**: there is no infinite-support Borel
measure `μ` on `ℝ` representing `hessenbergInner upperShift 1`. -/
theorem not_exists_measure_upperShift :
    ¬ ∃ μ : Measure ℝ, HasFiniteMoments μ ∧ (Measure.support μ).Infinite ∧
      ∀ p q : ℝ[X], polyInner μ p q = hessenbergInner upperShift 1 p q := by
  rw [favard_classical isMonicLowerHessenberg_upperShift.isNonDegenerateHessenberg zero_lt_one]
  exact psiOp_upperShift_one_ne_zero

/-! ### 3. Favard-Type Theorems for Sobolev Orthogonality -/

/-- Equality of the Sobolev polynomial inner product `sobolevPolyInner d μ` and the formal
Hessenberg inner product `hessenbergInner G t₀` on `ℝ[X]` is equivalent to equality of the
infinite moment matrices `sobolevMomentMatrix d μ = formalMomentMatrix G t₀`. -/
theorem sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq
    {d : ℕ} {μ : Fin (d + 1) → Measure ℝ} (hμ : ∀ k : Fin (d + 1), HasFiniteMoments (μ k))
    (G : Matrix ℕ ℕ ℝ) (t₀ : ℝ) :
    (∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
      sobolevMomentMatrix d μ = formalMomentMatrix G t₀ := by
  refine ⟨fun heq ↦ ?_, fun hMeq p q ↦ ?_⟩
  · ext i j
    rw [sobolevMomentMatrix_apply, ← hessenbergInner_X_pow_X_pow G t₀ i j, heq]
  · rw [sobolevPolyInner_eq_sum_sobolevMomentMatrix hμ, hMeq, hessenbergInner_def]

private lemma isInfHankel_hankelSobolevComponent_formalMomentMatrix
    {G : Matrix ℕ ℕ ℝ} {t₀ : ℝ} {d : ℕ}
    (hHS : IsHessenbergSobolevOfIndex G t₀ d) (j : ℕ) :
    IsInfHankel (hankelSobolevComponent (formalMomentMatrix G t₀) d j) := by
  have hPhi1 : phiOp (formalMomentMatrix G t₀) (2 * d + 1) = 0 :=
    (isHankelSobolevOfIndex_iff_phiOp.mp hHS.2).2.1
  exact isInfHankel_hankelSobolevComponent (isSymm_formalMomentMatrix G t₀) hPhi1 j

private lemma isClassicalMomentSolution_univ_of_representsHamburgerMoment
    {H : Matrix ℕ ℕ ℝ} (hH : IsInfHankel H) {μ : Measure ℝ}
    (hrep : RepresentsHamburgerMoment μ (H 0)) :
    IsClassicalMomentSolution H Set.univ μ := by
  rw [hH.eq_infHankelOfSeq]
  exact isClassicalMomentSolution_univ_iff_representsHamburgerMoment.mpr hrep

/-- **Favard-type theorem for Sobolev orthogonality (continuous case)**: a non-degenerate lower
Hessenberg infinite matrix `G` admits `d + 1` finite-moment Borel measures `μ_0, ..., μ_d` on `ℝ`
with infinite supports satisfying `⟨p, q⟩_μ = ⟨p, q⟩_G` for all `p, q ∈ ℝ[X]` if and only if
`G` is a Hessenberg-Sobolev matrix of index `d` and every recovered Hankel component `H_k`
(`0 ≤ k ≤ d`) is positive definite of infinite order. -/
theorem favard_sobolev_continuous {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsContinuousSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      ∀ k : Fin (d + 1),
        IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) := by
  refine ⟨fun ⟨μ, hcont, heq⟩ ↦ ?_, fun ⟨hHS, hpd⟩ ↦ ?_⟩
  · have hMeq : sobolevMomentMatrix d μ = formalMomentMatrix G t₀ :=
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hcont.1 G t₀).mp heq
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      ⟨fun k ↦ ⟨hcont.1 k, Set.subset_univ _⟩,
        fun h0 ↦ hcont.2 (Fin.last d) (by simp [h0]), hMeq.symm⟩
    obtain ⟨hPhi1, hPhi0, hclass⟩ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mp hsol
    refine ⟨⟨hG, isHankelSobolevOfIndex_iff_phiOp.mpr
      ⟨isSymm_formalMomentMatrix G t₀, hPhi1, hPhi0⟩⟩, fun k ↦ ?_⟩
    have hhankel : IsInfHankel (hankelSobolevComponent (formalMomentMatrix G t₀) d k) :=
      isInfHankel_hankelSobolevComponent (isSymm_formalMomentMatrix G t₀) hPhi1 k
    have hrep : RepresentsHamburgerMoment (μ k)
        (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) := by
      have hck := hclass k
      rw [hhankel.eq_infHankelOfSeq,
        isClassicalMomentSolution_univ_iff_representsHamburgerMoment] at hck
      exact hck
    rw [hhankel.eq_infHankelOfSeq]
    exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mp
      ⟨μ k, hrep, hcont.2 k⟩
  · have hex : ∀ k : Fin (d + 1), ∃ ν : Measure ℝ,
        RepresentsHamburgerMoment ν (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) ∧
          (Measure.support ν).Infinite := fun k ↦ by
      have hhankel := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      have hpd_seq : IsPosDefInfiniteOrder
          (infHankelOfSeq (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0)) := by
        rw [← hhankel.eq_infHankelOfSeq]; exact hpd k
      exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mpr hpd_seq
    let μ : Fin (d + 1) → Measure ℝ := fun k ↦ (hex k).choose
    have hspec : ∀ k : Fin (d + 1),
        RepresentsHamburgerMoment (μ k)
          (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) ∧
          (Measure.support (μ k)).Infinite := fun k ↦ (hex k).choose_spec
    have hPhi := (isHankelSobolevOfIndex_iff_phiOp.mp hHS.2).2
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mpr
        ⟨hPhi.1, hPhi.2, fun k ↦ isClassicalMomentSolution_univ_of_representsHamburgerMoment
          (isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k) (hspec k).1⟩
    have hcont : IsContinuousSobolevTuple d μ :=
      ⟨fun k ↦ (hsol.1 k).1, fun k ↦ (hspec k).2⟩
    refine ⟨μ, hcont,
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hcont.1 G t₀).mpr
        hsol.2.2.symm⟩

/-- Reverse-indexed (`H_{d - k}` for `0 ≤ k ≤ d`) statement of `favard_sobolev_continuous`
matching `\eqref{ThCharact-02}` verbatim. -/
theorem favard_sobolev_continuous_rev {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsContinuousSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      ∀ k ∈ Finset.range (d + 1),
        IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d (d - k)) := by
  rw [favard_sobolev_continuous hG]
  refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · have hkd : d - k < d + 1 := by have := Finset.mem_range.mp hk; omega
    exact h ⟨d - k, hkd⟩
  · have hk_range : d - (k : ℕ) ∈ Finset.range (d + 1) :=
      Finset.mem_range.mpr (by omega)
    simpa [Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)] using h (d - (k : ℕ)) hk_range

/-- **Favard-type theorem for Sobolev orthogonality (discrete case)**: a non-degenerate lower
Hessenberg infinite matrix `G` admits a discrete Sobolev measure tuple `μ = (μ_0, ..., μ_d)`
(`supp(μ_0)` infinite and `supp(μ_1), ..., supp(μ_d)` finite) representing `⟨p, q⟩_μ = ⟨p, q⟩_G`
if and only if `G` is a Hessenberg-Sobolev matrix of index `d`, `H_0` is positive definite of
infinite order, and each `H_k` (`1 ≤ k ≤ d`) is positive definite of finite order `m_k ∈ ℕ`. -/
theorem favard_sobolev_discrete {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteSobolevTuple d μ ∧ μ (Fin.last d) ≠ 0 ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d 0) ∧
      ∀ k : Fin (d + 1), k ≠ 0 →
        ∃ m : ℕ, IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) m := by
  refine ⟨fun ⟨μ, hdisc, hlast, heq⟩ ↦ ?_, fun ⟨hHS, hpd0, hpd_fin⟩ ↦ ?_⟩
  · have hMeq : sobolevMomentMatrix d μ = formalMomentMatrix G t₀ :=
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hdisc.1 G t₀).mp heq
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      ⟨fun k ↦ ⟨hdisc.1 k, Set.subset_univ _⟩, hlast, hMeq.symm⟩
    obtain ⟨hPhi1, hPhi0, hclass⟩ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mp hsol
    have hHS : IsHessenbergSobolevOfIndex G t₀ d :=
      ⟨hG, isHankelSobolevOfIndex_iff_phiOp.mpr ⟨isSymm_formalMomentMatrix G t₀, hPhi1, hPhi0⟩⟩
    have hrep : ∀ k : Fin (d + 1), RepresentsHamburgerMoment (μ k)
        (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) := fun k ↦ by
      have hhankel := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      have hck := hclass k
      rw [hhankel.eq_infHankelOfSeq,
        isClassicalMomentSolution_univ_iff_representsHamburgerMoment] at hck
      exact hck
    refine ⟨hHS, ?_, fun k hk ↦ ?_⟩
    · have hhankel0 := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS 0
      rw [hhankel0.eq_infHankelOfSeq]
      exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mp
        ⟨μ 0, hrep 0, hdisc.2.1⟩
    · have hhankelk := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      refine ⟨(Measure.support (μ k)).ncard, ?_⟩
      rw [hhankelk.eq_infHankelOfSeq]
      exact exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder.mp
        ⟨μ k, hrep k, hdisc.2.2 k hk, rfl⟩
  · have hex0 : ∃ ν : Measure ℝ,
        RepresentsHamburgerMoment ν (hankelSobolevComponent (formalMomentMatrix G t₀) d 0 0) ∧
          (Measure.support ν).Infinite := by
      have hhankel0 := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS 0
      have hpd0_seq : IsPosDefInfiniteOrder
          (infHankelOfSeq (hankelSobolevComponent (formalMomentMatrix G t₀) d 0 0)) := by
        rw [← hhankel0.eq_infHankelOfSeq]; exact hpd0
      exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mpr hpd0_seq
    have hexk : ∀ k : Fin (d + 1), k ≠ 0 → ∃ ν : Measure ℝ,
        RepresentsHamburgerMoment ν (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) ∧
          (Measure.support ν).Finite := fun k hk ↦ by
      obtain ⟨m, hm⟩ := hpd_fin k hk
      have hhankelk := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      have hmk_seq : IsPosDefOfOrder
          (infHankelOfSeq (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0)) m := by
        rw [← hhankelk.eq_infHankelOfSeq]; exact hm
      obtain ⟨ν, hrep, hfin, _⟩ :=
        exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder.mpr hmk_seq
      exact ⟨ν, hrep, hfin⟩
    classical
    let μ : Fin (d + 1) → Measure ℝ := fun k ↦
      if hk : k = 0 then hex0.choose else (hexk k hk).choose
    have hrep_all : ∀ k : Fin (d + 1),
        RepresentsHamburgerMoment (μ k)
          (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) := fun k ↦ by
      dsimp only [μ]; split_ifs with hk
      · subst hk; exact hex0.choose_spec.1
      · exact (hexk k hk).choose_spec.1
    have hPhi := (isHankelSobolevOfIndex_iff_phiOp.mp hHS.2).2
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mpr
        ⟨hPhi.1, hPhi.2, fun k ↦ isClassicalMomentSolution_univ_of_representsHamburgerMoment
          (isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k) (hrep_all k)⟩
    have hdisc : IsDiscreteSobolevTuple d μ :=
      ⟨fun k ↦ (hsol.1 k).1,
        by dsimp only [μ]; rw [dite_eq_left rfl]; exact hex0.choose_spec.2,
        fun k hk ↦ by dsimp only [μ]; rw [dite_eq_right hk]; exact (hexk k hk).choose_spec.2⟩
    refine ⟨μ, hdisc, hsol.2.1,
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hdisc.1 G t₀).mpr
        hsol.2.2.symm⟩

/-- Reverse-indexed (`H_{d - k}` for `0 ≤ k ≤ d - 1`) statement of `favard_sobolev_discrete`
matching `\label{ThFavardSobolevDiscrete}` verbatim. -/
theorem favard_sobolev_discrete_rev {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteSobolevTuple d μ ∧ μ (Fin.last d) ≠ 0 ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d 0) ∧
      ∀ k ∈ Finset.range d, ∃ m : ℕ,
        IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d (d - k)) m := by
  rw [favard_sobolev_discrete hG]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hkd : d - k < d + 1 := by have := Finset.mem_range.mp hk; omega
    have hne : (⟨d - k, hkd⟩ : Fin (d + 1)) ≠ 0 := by
      intro h0; have := congrArg Fin.val h0; dsimp at this; have := Finset.mem_range.mp hk; omega
    exact h ⟨d - k, hkd⟩ hne
  · have hk_val : (k : ℕ) ≠ 0 := fun h0 ↦ hk (Fin.ext h0)
    have hk_range : d - (k : ℕ) ∈ Finset.range d :=
      Finset.mem_range.mpr (by have := k.isLt; omega)
    simpa [Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)] using h (d - (k : ℕ)) hk_range

/-- **Favard-type theorem for Sobolev orthogonality (discrete-continuous case)**: a non-degenerate
lower Hessenberg infinite matrix `G` admits a discrete-continuous Sobolev measure tuple
`μ = (μ_0, ..., μ_d)` (`supp(μ_d)` infinite and `supp(μ_0), ..., supp(μ_{d-1})` finite)
representing `⟨p, q⟩_μ = ⟨p, q⟩_G` if and only if `G` is a Hessenberg-Sobolev matrix of index `d`,
`H_d` is positive definite of infinite order, and each `H_k` (`0 ≤ k < d`) is positive definite of
finite order `m_k ∈ ℕ`. -/
theorem favard_sobolev_discreteCont {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteContSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d d) ∧
      ∀ k : Fin (d + 1), k ≠ Fin.last d →
        ∃ m : ℕ, IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) m := by
  refine ⟨fun ⟨μ, hdc, heq⟩ ↦ ?_, fun ⟨hHS, hpdd, hpd_fin⟩ ↦ ?_⟩
  · have hMeq : sobolevMomentMatrix d μ = formalMomentMatrix G t₀ :=
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hdc.1 G t₀).mp heq
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      ⟨fun k ↦ ⟨hdc.1 k, Set.subset_univ _⟩,
        fun h0 ↦ hdc.2.1 (by simp [h0]), hMeq.symm⟩
    obtain ⟨hPhi1, hPhi0, hclass⟩ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mp hsol
    have hHS : IsHessenbergSobolevOfIndex G t₀ d :=
      ⟨hG, isHankelSobolevOfIndex_iff_phiOp.mpr ⟨isSymm_formalMomentMatrix G t₀, hPhi1, hPhi0⟩⟩
    have hrep : ∀ k : Fin (d + 1), RepresentsHamburgerMoment (μ k)
        (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) := fun k ↦ by
      have hhankel := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      have hck := hclass k
      rw [hhankel.eq_infHankelOfSeq,
        isClassicalMomentSolution_univ_iff_representsHamburgerMoment] at hck
      exact hck
    refine ⟨hHS, ?_, fun k hk ↦ ?_⟩
    · have hhankeld := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS d
      rw [hhankeld.eq_infHankelOfSeq]
      exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mp
        ⟨μ (Fin.last d), hrep (Fin.last d), hdc.2.1⟩
    · have hhankelk := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      refine ⟨(Measure.support (μ k)).ncard, ?_⟩
      rw [hhankelk.eq_infHankelOfSeq]
      exact exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder.mp
        ⟨μ k, hrep k, hdc.2.2 k hk, rfl⟩
  · have hexd : ∃ ν : Measure ℝ,
        RepresentsHamburgerMoment ν (hankelSobolevComponent (formalMomentMatrix G t₀) d d 0) ∧
          (Measure.support ν).Infinite := by
      have hhankeld := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS d
      have hpdd_seq : IsPosDefInfiniteOrder
          (infHankelOfSeq (hankelSobolevComponent (formalMomentMatrix G t₀) d d 0)) := by
        rw [← hhankeld.eq_infHankelOfSeq]; exact hpdd
      exact exists_hamburger_infinite_support_iff_isPosDefInfiniteOrder.mpr hpdd_seq
    have hexk : ∀ k : Fin (d + 1), k ≠ Fin.last d → ∃ ν : Measure ℝ,
        RepresentsHamburgerMoment ν (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) ∧
          (Measure.support ν).Finite := fun k hk ↦ by
      obtain ⟨m, hm⟩ := hpd_fin k hk
      have hhankelk := isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k
      have hmk_seq : IsPosDefOfOrder
          (infHankelOfSeq (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0)) m := by
        rw [← hhankelk.eq_infHankelOfSeq]; exact hm
      obtain ⟨ν, hrep, hfin, _⟩ :=
        exists_hamburger_ncard_support_eq_iff_isPosDefOfOrder.mpr hmk_seq
      exact ⟨ν, hrep, hfin⟩
    classical
    let μ : Fin (d + 1) → Measure ℝ := fun k ↦
      if hk : k = Fin.last d then hexd.choose else (hexk k hk).choose
    have hrep_all : ∀ k : Fin (d + 1),
        RepresentsHamburgerMoment (μ k)
          (hankelSobolevComponent (formalMomentMatrix G t₀) d k 0) := fun k ↦ by
      dsimp only [μ]; split_ifs with hk
      · subst hk; exact hexd.choose_spec.1
      · exact (hexk k hk).choose_spec.1
    have hPhi := (isHankelSobolevOfIndex_iff_phiOp.mp hHS.2).2
    have hsol : IsSobolevMomentSolution (formalMomentMatrix G t₀) d (fun _ ↦ Set.univ) μ :=
      (isSobolevMomentSolution_iff_phiOp_and_classical (isSymm_formalMomentMatrix G t₀)).mpr
        ⟨hPhi.1, hPhi.2, fun k ↦ isClassicalMomentSolution_univ_of_representsHamburgerMoment
          (isInfHankel_hankelSobolevComponent_formalMomentMatrix hHS k) (hrep_all k)⟩
    have hdc : IsDiscreteContSobolevTuple d μ :=
      ⟨fun k ↦ (hsol.1 k).1,
        by dsimp only [μ]; rw [dite_eq_left rfl]; exact hexd.choose_spec.2,
        fun k hk ↦ by dsimp only [μ]; rw [dite_eq_right hk]; exact (hexk k hk).choose_spec.2⟩
    refine ⟨μ, hdc,
      (sobolevPolyInner_eq_hessenbergInner_iff_sobolevMomentMatrix_eq hdc.1 G t₀).mpr
        hsol.2.2.symm⟩

/-- Reverse-indexed (`H_{d - k}` for `1 ≤ k ≤ d`) statement of `favard_sobolev_discreteCont`
matching `\label{ThFavardSobolevDiscreteCont}` verbatim. -/
theorem favard_sobolev_discreteCont_rev {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} {d : ℕ} :
    (∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteContSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d d) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ d → ∃ m : ℕ,
        IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d (d - k)) m := by
  rw [favard_sobolev_discreteCont hG]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h k hk1 hkd ↦ ?_, fun h k hk ↦ ?_⟩
  · have hlt : d - k < d + 1 := by omega
    have hne : (⟨d - k, hlt⟩ : Fin (d + 1)) ≠ Fin.last d := by
      intro h0; have := congrArg Fin.val h0; dsimp at this; omega
    exact h ⟨d - k, hlt⟩ hne
  · have hk_ne : (k : ℕ) ≠ d := fun heq ↦ hk (Fin.ext heq)
    have h1 : 1 ≤ d - (k : ℕ) := by have := k.isLt; omega
    have h2 : d - (k : ℕ) ≤ d := Nat.sub_le d (k : ℕ)
    simpa [Nat.sub_sub_self (Nat.lt_succ_iff.mp k.isLt)] using h (d - (k : ℕ)) h1 h2

/-- Existential-index (`∃ d : ℕ`) form of `favard_sobolev_continuous`. -/
theorem exists_favard_sobolev_continuous {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} :
    (∃ d : ℕ, ∃ μ : Fin (d + 1) → Measure ℝ, IsContinuousSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    ∃ d : ℕ, IsHessenbergSobolevOfIndex G t₀ d ∧
      ∀ k : Fin (d + 1),
        IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) :=
  exists_congr fun _ ↦ favard_sobolev_continuous hG

/-- Existential-index (`∃ d : ℕ`) form of `favard_sobolev_discrete`. -/
theorem exists_favard_sobolev_discrete {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} :
    (∃ d : ℕ, ∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    ∃ d : ℕ, IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d 0) ∧
      ∀ k : Fin (d + 1), k ≠ 0 →
        ∃ m : ℕ, IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) m := by
  classical
  refine ⟨fun ⟨d, μ, hdisc, heq⟩ ↦ ?_, fun ⟨d, hHS, hpd0, hpd_fin⟩ ↦ ?_⟩
  · let S : Finset ℕ := (Finset.range (d + 1)).filter fun j ↦
      if hj : j < d + 1 then μ ⟨j, hj⟩ ≠ 0 else False
    have h0S : 0 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ d), by
        rw [dite_eq_left (Nat.zero_lt_succ d)]
        exact fun h0 ↦ hdisc.2.1 (by change μ 0 = 0 at h0; simp [h0])⟩
    let d' : ℕ := S.max' ⟨0, h0S⟩
    have hd'_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have hd'_lt : d' < d + 1 := Finset.mem_range.mp hd'_mem.1
    have hd'_ne : μ ⟨d', hd'_lt⟩ ≠ 0 := by
      have htmp := hd'_mem.2; rwa [dite_eq_left hd'_lt] at htmp
    have hzero_gt : ∀ j : Fin (d + 1), d' < (j : ℕ) → μ j = 0 := fun j hj ↦ by
      by_contra hne
      have hjS : (j : ℕ) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr j.isLt, by rw [dite_eq_left j.isLt]; exact hne⟩
      exact (Finset.le_max' S (j : ℕ) hjS).not_gt hj
    let μ' : Fin (d' + 1) → Measure ℝ := fun k ↦ μ ⟨k.1, Nat.lt_of_lt_of_le k.isLt hd'_lt⟩
    have hdisc' : IsDiscreteSobolevTuple d' μ' :=
      ⟨fun k ↦ hdisc.1 _, hdisc.2.1, fun k hk ↦ hdisc.2.2 _ fun h0 ↦
        hk (Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h0))⟩
    have hlast' : μ' (Fin.last d') ≠ 0 := hd'_ne
    have heq' : ∀ p q : ℝ[X], sobolevPolyInner d' μ' p q = hessenbergInner G t₀ p q := fun p q ↦ by
      let f : Fin (d + 1) → ℝ := fun j ↦
        polyInner (μ j) (Polynomial.derivative^[(j : ℕ)] p) (Polynomial.derivative^[(j : ℕ)] q)
      rw [← heq p q, sobolevPolyInner_def, sobolevPolyInner_def]
      change ∑ k : Fin (d' + 1), f (Fin.castLEEmb hd'_lt k) = ∑ j : Fin (d + 1), f j
      rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hd'_lt) f]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hjd : d' < (j : ℕ) := by
        by_contra hle
        exact hj_not (Finset.mem_map.mpr
          ⟨⟨(j : ℕ), Nat.lt_succ_of_le (Nat.not_lt.mp hle)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [f]; rw [hzero_gt j hjd]; simp [polyInner_def]
    exact ⟨d', (favard_sobolev_discrete hG).mp ⟨μ', hdisc', hlast', heq'⟩⟩
  · obtain ⟨μ, hdisc, _, heq⟩ := (favard_sobolev_discrete hG).mpr ⟨hHS, hpd0, hpd_fin⟩
    exact ⟨d, μ, hdisc, heq⟩

/-- Existential-index (`∃ d : ℕ`) form of `favard_sobolev_discreteCont`. -/
theorem exists_favard_sobolev_discreteCont {G : Matrix ℕ ℕ ℝ} (hG : IsNonDegenerateHessenberg G)
    {t₀ : ℝ} :
    (∃ d : ℕ, ∃ μ : Fin (d + 1) → Measure ℝ, IsDiscreteContSobolevTuple d μ ∧
      ∀ p q : ℝ[X], sobolevPolyInner d μ p q = hessenbergInner G t₀ p q) ↔
    ∃ d : ℕ, IsHessenbergSobolevOfIndex G t₀ d ∧
      IsPosDefInfiniteOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d d) ∧
      ∀ k : Fin (d + 1), k ≠ Fin.last d →
        ∃ m : ℕ, IsPosDefOfOrder (hankelSobolevComponent (formalMomentMatrix G t₀) d k) m :=
  exists_congr fun _ ↦ favard_sobolev_discreteCont hG

/-! ### 4. Intended-Domain Joint Non-Vacuity Check -/

/-- The symmetric tridiagonal Jacobi matrix `G` with `G_{i, i+1} = G_{i+1, i} = 1` and `0`
elsewhere (associated with Chebyshev polynomials of the second kind). -/
def chebyshevJacobi : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 ∨ i = j + 1 then 1 else 0

lemma chebyshevJacobi_def :
    chebyshevJacobi = Matrix.of fun i j ↦ if j = i + 1 ∨ i = j + 1 then 1 else 0 := rfl

@[simp, grind =] theorem chebyshevJacobi_apply (i j : ℕ) :
    chebyshevJacobi i j = if j = i + 1 ∨ i = j + 1 then 1 else 0 := rfl

/-- `chebyshevJacobi` is a non-degenerate lower Hessenberg infinite matrix. -/
theorem isNonDegenerateHessenberg_chebyshevJacobi :
    IsNonDegenerateHessenberg chebyshevJacobi :=
  isNonDegenerateHessenberg_iff.mpr
    ⟨fun i j hij ↦ by simp [show ¬ (j = i + 1 ∨ i = j + 1) by omega], fun i ↦ by simp⟩

/-- `chebyshevJacobi` is symmetric and satisfies `Ψ(chebyshevJacobi, 1) = 0`. -/
theorem psiOp_chebyshevJacobi_one : psiOp chebyshevJacobi 1 = 0 := by
  have hsymm : chebyshevJacobiᵀ = chebyshevJacobi := by
    ext i j; simp [or_comm]
  rw [psiOp_one, hsymm, sub_self]

/-- `chebyshevJacobi` is a Hessenberg-Sobolev matrix of index `0` (`t₀ = 1`). -/
theorem isHessenbergSobolevOfIndex_chebyshevJacobi_zero :
    IsHessenbergSobolevOfIndex chebyshevJacobi 1 0 := by
  rw [isHessenbergSobolevOfIndex_iff_psiOp isNonDegenerateHessenberg_chebyshevJacobi zero_lt_one]
  refine ⟨psiOp_chebyshevJacobi_one, fun h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

/-- Intended-domain joint non-vacuity check: `chebyshevJacobi` (`t₀ = 1`, `d = 0`) jointly
satisfies all hypotheses of the classical Favard theorem (`favard_classical`) and all three
Sobolev Favard theorems (`favard_sobolev_continuous`, `favard_sobolev_discrete`, and
`favard_sobolev_discreteCont`). -/
theorem chebyshevJacobi_satisfies_favard_hypotheses :
    IsNonDegenerateHessenberg chebyshevJacobi ∧
      psiOp chebyshevJacobi 1 = 0 ∧
      IsHessenbergSobolevOfIndex chebyshevJacobi 1 0 ∧
      ∀ k : Fin 1, IsPosDefInfiniteOrder
        (hankelSobolevComponent (formalMomentMatrix chebyshevJacobi 1) 0 k) := by
  refine ⟨isNonDegenerateHessenberg_chebyshevJacobi, psiOp_chebyshevJacobi_one,
    isHessenbergSobolevOfIndex_chebyshevJacobi_zero, fun k ↦ ?_⟩
  fin_cases k
  rw [hankelSobolevComponent_self]
  simpa using isPosDefInfiniteOrder_formalMomentMatrix
    isNonDegenerateHessenberg_chebyshevJacobi zero_lt_one

end Papers.arxiv_2206_05612
