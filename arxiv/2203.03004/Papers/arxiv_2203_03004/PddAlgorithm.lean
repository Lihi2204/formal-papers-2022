module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2203_03004.PddFormulation
public import Papers.arxiv_2203_03004.PddBlockUpdates
public import Papers.arxiv_2203_03004.PddProjections

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# IRS Phase Update and Algorithm 1 PDD-BSUM Monotone Descent

Formalization of Steps 7–10 and full Algorithm 1 inner/outer PDD-BSUM iteration from
`arXiv:2203.03004v2`: the Hermitian positive-semidefinite quadratic reformulation (37)-(39) for
the IRS phase vector `v`, coordinate-wise unit-modulus optimality (40)-(41), the full primal
BSUM inner loop `pddBsumInnerStep`, the outer dual and penalty updates (42)-(43), monotone
descent `pddBsum_monotone_descent`, and a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2203_03004.pddMatA`, `Papers.arxiv_2203_03004.posSemidef_pddMatA`,
  `Papers.arxiv_2203_03004.pddVecC`, `Papers.arxiv_2203_03004.pdd_v_quadratic_equiv`,
  `Papers.arxiv_2203_03004.pddCoordB`, `Papers.arxiv_2203_03004.pdd_v_coord_quad`,
  `Papers.arxiv_2203_03004.vCoordUpdate`, `Papers.arxiv_2203_03004.pdd_v_coord_isMin`,
  `Papers.arxiv_2203_03004.vCoordUpdate_isMin`.
* `Papers.arxiv_2203_03004.PddState`, `Papers.arxiv_2203_03004.bsumSurrogate`,
  `Papers.arxiv_2203_03004.natsAugLagrangian`, `Papers.arxiv_2203_03004.pddBsumInnerStep`,
  `Papers.arxiv_2203_03004.pddDualUpdate`, `Papers.arxiv_2203_03004.pddPenaltyUpdate`,
  `Papers.arxiv_2203_03004.pddOuterStep`,
  `Papers.arxiv_2203_03004.pddBsum_monotone_descent`,
  `Papers.arxiv_2203_03004.exists_pddBsum_monotone_descent_nontrivial`.

## Source correspondence

* Section III.A (`main.tex:541-633`): equations (37)-(43) and
  Algorithm 1.

## Formalization Notes

None in this module (using the repaired `tBarOpt` and `circleProj` updates in Steps 5-6).
-/

public section

noncomputable section

open Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2203_03004

/-! ### 1. Phase-Shift `v`-Update: Quadratic Equivalence and Coordinate Optimality -/

/-- Hermitian positive-semidefinite matrix `A` in the `v`-subproblem. -/
def pddMatA {M N : ℕ} (γ : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ((1 / (2 * γ) : ℝ) : ℂ) •
    ∑ i : Fin 2, ∑ j : Fin 2,
      Matrix.vecMulVec (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)
        (star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i))

/-- Definitional unfolding of `pddMatA`. -/
theorem pddMatA_def {M N : ℕ} (γ : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ) :
    pddMatA γ Hc1 Hc2 w1 w2 =
      ((1 / (2 * γ) : ℝ) : ℂ) •
        ∑ i : Fin 2, ∑ j : Fin 2,
          Matrix.vecMulVec (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)
            (star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)) :=
  (rfl)

/-- `pddMatA` is Hermitian. -/
theorem pddMatA_conjTranspose {M N : ℕ} (γ : ℝ) (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ)
    (w1 w2 : Fin N → ℂ) :
    (pddMatA γ Hc1 Hc2 w1 w2)ᴴ = pddMatA γ Hc1 Hc2 w1 w2 := by
  rw [pddMatA_def]
  ext m n
  have hs : ∀ u : Fin M → ℂ,
      star (Matrix.vecMulVec u (star u) n m) = Matrix.vecMulVec u (star u) m n := fun u ↦ by
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star]
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal, star_sum, hs]
  ring

/-- `pddMatA` is positive semidefinite for `0 < γ`. -/
theorem posSemidef_pddMatA {M N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ) :
    (pddMatA γ Hc1 Hc2 w1 w2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (pddMatA_conjTranspose γ Hc1 Hc2 w1 w2) fun x ↦ ?_
  rw [pddMatA_def]
  have hterm : ∀ u : Fin M → ℂ,
      star x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) = ((‖star u ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    have hmul : star x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x) =
        (∑ m : Fin M, star (x m) * u m) * (∑ n : Fin M, star (u n) * x n) := by
      calc
        star x ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ x)
            = ∑ m : Fin M, star (x m) * ∑ n : Fin M, (u m * star (u n)) * x n := by
              simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply]
        _ = ∑ m : Fin M, ∑ n : Fin M, star (x m) * ((u m * star (u n)) * x n) := by
              simp_rw [Finset.mul_sum]
        _ = ∑ m : Fin M, ∑ n : Fin M, (star (x m) * u m) * (star (u n) * x n) := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_; ring
        _ = (∑ m : Fin M, star (x m) * u m) * (∑ n : Fin M, star (u n) * x n) := by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hc : star (star u ⬝ᵥ x) = ∑ k : Fin M, star (x k) * u k := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
    have hdot : (∑ n : Fin M, star (u n) * x n) = star u ⬝ᵥ x := by simp [dotProduct]
    rw [hmul, ← hc, hdot, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : star x ⬝ᵥ (((((1 / (2 * γ) : ℝ) : ℂ) •
      ∑ i : Fin 2, ∑ j : Fin 2,
        Matrix.vecMulVec (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)
          (star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)))) *ᵥ x) =
      (((1 / (2 * γ) : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    simp only [Matrix.sum_mulVec, dotProduct_sum, hterm, Complex.ofReal_sum]
  rw [h1]
  have hsum : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      ‖star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i) ⬝ᵥ x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact Complex.nonneg_iff.mpr ⟨mul_nonneg (by positivity) hsum, rfl⟩

/-- Linear coefficient vector `c` in the `v`-subproblem. -/
def pddVecC {M N : ℕ} (γ : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ)
    (T lamH : Matrix (Fin 2) (Fin 2) ℂ) : Fin M → ℂ :=
  ((1 / (2 * γ) : ℝ) : ℂ) •
    ∑ i : Fin 2, ∑ j : Fin 2,
      (star (T i j) + (γ : ℂ) * star (lamH i j) -
        chanInner (pairSel hAU1 hAU2 j) (pairSel w1 w2 i)) •
        star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)

/-- Definitional unfolding of `pddVecC`. -/
theorem pddVecC_def {M N : ℕ} (γ : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (Hc1 Hc2 : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ)
    (T lamH : Matrix (Fin 2) (Fin 2) ℂ) :
    pddVecC γ hAU1 hAU2 Hc1 Hc2 w1 w2 T lamH =
      ((1 / (2 * γ) : ℝ) : ℂ) •
        ∑ i : Fin 2, ∑ j : Fin 2,
          (star (T i j) + (γ : ℂ) * star (lamH i j) -
            chanInner (pairSel hAU1 hAU2 j) (pairSel w1 w2 i)) •
            star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i) :=
  (rfl)

/-- Exact equivalence between the `v`-dependent penalty term in `Q_γ` and the Hermitian
quadratic form `Re(v * A * v^H) - 2 Re(c * v^H)` plus a `v`-independent constant. -/
theorem pdd_v_quadratic_equiv {M N : ℕ} (γ : ℝ) (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (w1 w2 : Fin N → ℂ)
    (T lamH : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ) :
    let Hc1 := cascadedChannel hIU1 GAI
    let Hc2 := cascadedChannel hIU2 GAI
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let A := pddMatA γ Hc1 Hc2 w1 w2
    let c := pddVecC γ hAU1 hAU2 Hc1 Hc2 w1 w2 T lamH
    (1 / (2 * γ)) * ∑ i : Fin 2, ∑ j : Fin 2,
        ‖T i j - channelTargetMatrix h1 h2 w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2 =
      ((v ᵥ* A) ⬝ᵥ star v).re - 2 * (c ⬝ᵥ star v).re +
        (1 / (2 * γ)) * ∑ i : Fin 2, ∑ j : Fin 2,
          ‖star (T i j) + (γ : ℂ) * star (lamH i j) -
            chanInner (pairSel hAU1 hAU2 j) (pairSel w1 w2 i)‖ ^ 2 := by
  intro Hc1 Hc2 h1 h2 A c
  have hterm : ∀ i j : Fin 2,
      let hAU := pairSel hAU1 hAU2 j
      let Hc := pairSel Hc1 Hc2 j
      let w := pairSel w1 w2 i
      let z := star (T i j) + (γ : ℂ) * star (lamH i j) - chanInner hAU w
      let u := Hc *ᵥ w
      ‖T i j - channelTargetMatrix h1 h2 w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2 =
        ((v ᵥ* Matrix.vecMulVec u (star u)) ⬝ᵥ star v).re -
          2 * ((z • star u) ⬝ᵥ star v).re + ‖z‖ ^ 2 := by
    intro i j hAU Hc w z u
    have heff : pairSel h1 h2 j = hAU + v ᵥ* Hc := by
      fin_cases j <;> simp [h1, h2, hAU, Hc, Hc1, Hc2, effectiveChannel_def]
    have hchan : chanInner (pairSel h1 h2 j) w = chanInner hAU w + v ⬝ᵥ u := by
      rw [heff, chanInner_def, add_dotProduct, Matrix.dotProduct_mulVec, chanInner_def]
    have hconj : ‖T i j - channelTargetMatrix h1 h2 w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2 =
        ‖z - v ⬝ᵥ u‖ ^ 2 := by
      rw [← norm_star (T i j - channelTargetMatrix h1 h2 w1 w2 i j + (γ : ℂ) * lamH i j)]
      congr 2
      simp only [channelTargetMatrix_apply, star_add, star_sub, star_mul, Complex.star_def,
        Complex.conj_ofReal, starRingEnd_self_apply]
      rw [hchan]; dsimp only [z]; simp only [Complex.star_def]; ring
    have hquad : ‖v ⬝ᵥ u‖ ^ 2 = ((v ᵥ* Matrix.vecMulVec u (star u)) ⬝ᵥ star v).re := by
      have hmul : (v ᵥ* Matrix.vecMulVec u (star u)) ⬝ᵥ star v =
          (v ⬝ᵥ u) * star (v ⬝ᵥ u) := by
        simp only [dotProduct, Matrix.vecMul, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_; ring
      rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hlin : (z * star (v ⬝ᵥ u)).re = ((z • star u) ⬝ᵥ star v).re := by
      have hmul : z * star (v ⬝ᵥ u) = (z • star u) ⬝ᵥ star v := by
        simp only [dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_sum, star_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
      rw [hmul]
    calc
      ‖T i j - channelTargetMatrix h1 h2 w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2
          = ‖z - v ⬝ᵥ u‖ ^ 2 := hconj
      _ = ‖z‖ ^ 2 - 2 * (z * star (v ⬝ᵥ u)).re + ‖v ⬝ᵥ u‖ ^ 2 := norm_sq_sub_complex _ _
      _ = ((v ᵥ* Matrix.vecMulVec u (star u)) ⬝ᵥ star v).re -
            2 * ((z • star u) ⬝ᵥ star v).re + ‖z‖ ^ 2 := by
          rw [hquad, hlin]; ring
  have hA : ((v ᵥ* A) ⬝ᵥ star v).re =
      (1 / (2 * γ)) * ∑ i : Fin 2, ∑ j : Fin 2,
        ((v ᵥ* Matrix.vecMulVec (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)
          (star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i))) ⬝ᵥ star v).re := by
    simp only [A, pddMatA_def, Matrix.vecMul_smul, smul_dotProduct, Matrix.vecMul_sum,
      sum_dotProduct, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  have hc : (c ⬝ᵥ star v).re =
      (1 / (2 * γ)) * ∑ i : Fin 2, ∑ j : Fin 2,
        (((star (T i j) + (γ : ℂ) * star (lamH i j) -
          chanInner (pairSel hAU1 hAU2 j) (pairSel w1 w2 i)) •
            star (pairSel Hc1 Hc2 j *ᵥ pairSel w1 w2 i)) ⬝ᵥ star v).re := by
    simp only [c, pddVecC_def, smul_dotProduct, sum_dotProduct, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, Finset.mul_sum]
  rw [hA, hc]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Coordinate-update complex numerator `b_k = c_k - ∑_{i ≠ k} v_i a_{ik}`. -/
def pddCoordB {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) : ℂ :=
  c k - ∑ i ∈ Finset.univ.erase k, v i * A i k

/-- Definitional unfolding of `pddCoordB`. -/
theorem pddCoordB_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    pddCoordB A c v k = c k - ∑ i ∈ Finset.univ.erase k, v i * A i k :=
  (rfl)

/-- Coordinate-wise expansion of `Re(v * A * v^H) - 2 Re(c * v^H)` when varying entry `k` for
Hermitian `A`. -/
theorem pdd_v_coord_quad {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (k : Fin M) (θ : ℂ) :
    let v0 := Function.update v k 0
    let v' := Function.update v k θ
    ((v' ᵥ* A) ⬝ᵥ star v').re - 2 * (c ⬝ᵥ star v').re =
      ‖θ‖ ^ 2 * (A k k).re - 2 * (pddCoordB A c v k * star θ).re +
        (((v0 ᵥ* A) ⬝ᵥ star v0).re - 2 * (c ⬝ᵥ star v0).re) := by
  intro v0 v'
  have hv' : v' = v0 + Pi.single k θ := by
    ext i; by_cases hi : i = k <;> simp [v', v0, hi]
  have hs : star (Pi.single k θ : Fin M → ℂ) = Pi.single k (star θ) := by
    ext i; by_cases hi : i = k <;> simp [hi]
  have hrow : Pi.single k θ ᵥ* A = fun j ↦ θ * A k j := by
    ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hv0_sum : ∑ i : Fin M, v0 i * A i k = ∑ i ∈ Finset.univ.erase k, v i * A i k := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v0 i * A i k) (Finset.mem_univ k)
    have hk0 : v0 k * A k k = 0 := by simp [v0]
    rw [hk0, zero_add] at hsplit
    rw [← hsplit]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [v0, Finset.ne_of_mem_erase hi]
  have hkk : ((Pi.single k θ ᵥ* A) ⬝ᵥ star (Pi.single k θ)).re = ‖θ‖ ^ 2 * (A k k).re := by
    rw [hrow, hs, dotProduct_single]
    have hcomm : θ * A k k * star θ = (θ * star θ) * A k k := by ring
    have hns : θ * star θ = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hcomm, hns, Complex.re_ofReal_mul]
  have hcross1 : ((v0 ᵥ* A) ⬝ᵥ star (Pi.single k θ)).re =
      ((∑ i ∈ Finset.univ.erase k, v i * A i k) * star θ).re := by
    rw [hs, dotProduct_single, Matrix.vecMul, dotProduct, hv0_sum]
  have hcross2 : ((Pi.single k θ ᵥ* A) ⬝ᵥ star v0).re =
      ((∑ i ∈ Finset.univ.erase k, v i * A i k) * star θ).re := by
    rw [hrow]
    have hconj : (fun j ↦ θ * A k j) ⬝ᵥ star v0 =
        star ((∑ j : Fin M, v0 j * A j k) * star θ) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAkj : A k j = star (A j k) := by
        simpa [Matrix.conjTranspose_apply] using (congrArg (fun M ↦ M k j) hA).symm
      rw [hAkj]; ring
    rw [hconj, Complex.star_def, Complex.conj_re, hv0_sum]
  have hc_single : (c ⬝ᵥ star (Pi.single k θ)).re = (c k * star θ).re := by
    rw [hs, dotProduct_single]
  rw [hv', Matrix.add_vecMul, star_add, dotProduct_add, dotProduct_add, add_dotProduct,
    add_dotProduct]
  simp only [Complex.add_re, hkk, hcross1, hcross2, hc_single, pddCoordB_def,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Unit-modulus coordinate update for `v k` achieving global coordinate optimality. -/
def vCoordUpdate {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    Fin M → ℂ :=
  let b := pddCoordB A c v k
  Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ))

/-- Definitional unfolding of `vCoordUpdate`. -/
theorem vCoordUpdate_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) (c v : Fin M → ℂ) (k : Fin M) :
    vCoordUpdate A c v k =
      let b := pddCoordB A c v k
      Function.update v k (if b = 0 then v k else b / (‖b‖ : ℂ)) :=
  (rfl)

/-- `vCoordUpdate` preserves `continuousPhaseVec M`. -/
theorem vCoordUpdate_mem_continuousPhaseVec {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) :
    vCoordUpdate A c v k ∈ continuousPhaseVec M := by
  rw [mem_continuousPhaseVec_iff] at hv ⊢
  intro m
  rw [vCoordUpdate_def]
  by_cases hm : m = k
  · subst hm
    simp only [Function.update_self]
    split_ifs with hb
    · exact hv m
    · have hbpos : 0 < ‖pddCoordB A c v m‖ := norm_pos_iff.mpr hb
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbpos.le, div_self hbpos.ne']
  · simp only [Function.update_of_ne hm]; exact hv m

/-- Coordinate-wise optimality over `‖θ‖ = 1` when `pddCoordB A c v k ≠ 0`. -/
theorem pdd_v_coord_isMin {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (k : Fin M) (hb : pddCoordB A c v k ≠ 0) (θ : ℂ) (hθ : ‖θ‖ = 1) :
    let b := pddCoordB A c v k
    let θOpt := b / (‖b‖ : ℂ)
    let vOpt := Function.update v k θOpt
    let vAlt := Function.update v k θ
    ‖θOpt‖ = 1 ∧
      ((vOpt ᵥ* A) ⬝ᵥ star vOpt).re - 2 * (c ⬝ᵥ star vOpt).re ≤
        ((vAlt ᵥ* A) ⬝ᵥ star vAlt).re - 2 * (c ⬝ᵥ star vAlt).re := by
  intro b θOpt vOpt vAlt
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnorm : ‖θOpt‖ = 1 := by
    dsimp only [θOpt]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hbpos.le, div_self hbpos.ne']
  have hreOpt : (b * star θOpt).re = ‖b‖ := by
    dsimp only [θOpt]
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← mul_div_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdiv : (((‖b‖ ^ 2 : ℝ) : ℂ) / ((‖b‖ : ℝ) : ℂ)) = ((‖b‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ hbpos.ne']
    rw [hdiv, Complex.ofReal_re]
  have hreAlt : (b * star θ).re ≤ ‖b‖ := by
    calc (b * star θ).re ≤ ‖b * star θ‖ := Complex.re_le_norm _
      _ = ‖b‖ * ‖star θ‖ := norm_mul _ _
      _ = ‖b‖ := by rw [norm_star, hθ, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [pdd_v_coord_quad hA c v k θOpt, pdd_v_coord_quad hA c v k θ, hnorm, hθ]
  linarith

/-- Total optimality of `vCoordUpdate` across all `b : ℂ` (including `b = 0`). -/
theorem vCoordUpdate_isMin {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ} (hA : Aᴴ = A)
    (c v : Fin M → ℂ) (hv : v ∈ continuousPhaseVec M) (k : Fin M) (θ : ℂ) (hθ : ‖θ‖ = 1) :
    let vOpt := vCoordUpdate A c v k
    let vAlt := Function.update v k θ
    ((vOpt ᵥ* A) ⬝ᵥ star vOpt).re - 2 * (c ⬝ᵥ star vOpt).re ≤
      ((vAlt ᵥ* A) ⬝ᵥ star vAlt).re - 2 * (c ⬝ᵥ star vAlt).re := by
  intro vOpt vAlt
  by_cases hb : pddCoordB A c v k = 0
  · have hOpt : vOpt = Function.update v k (v k) := by simp [vOpt, vCoordUpdate_def, hb]
    have hvk : ‖v k‖ = 1 := (mem_continuousPhaseVec_iff v).mp hv k
    rw [hOpt, pdd_v_coord_quad hA c v k (v k), pdd_v_coord_quad hA c v k θ, hvk, hθ, hb]
    simp only [zero_mul, Complex.zero_re, mul_zero, sub_zero, le_refl]
  · have hOpt : vOpt = Function.update v k (pddCoordB A c v k / (‖pddCoordB A c v k‖ : ℂ)) := by
      simp [vOpt, vCoordUpdate_def, hb]
    rw [hOpt]
    exact (pdd_v_coord_isMin hA c v k hb θ hθ).2

/-! ### 2. Algorithm 1: Outer & Inner PDD-BSUM Steps and Monotone Descent -/

/-- Full iterate state `(v, W, a, T, Tbar, Wbar, abar, q, d, Λ, γ)` of Algorithm 1. -/
@[ext]
structure PddState (M N : ℕ) where
  /-- IRS passive phase vector `v`. -/
  v : Fin M → ℂ
  /-- Active beamforming vector `w_1` for User 1. -/
  w1 : Fin N → ℂ
  /-- Active beamforming vector `w_2` for User 2. -/
  w2 : Fin N → ℂ
  /-- Power allocation coefficient `α_1` for User 1. -/
  α1 : ℝ
  /-- Power allocation coefficient `α_2` for User 2. -/
  α2 : ℝ
  /-- Splitting channel-beamforming product matrix `T`. -/
  T : Matrix (Fin 2) (Fin 2) ℂ
  /-- Auxiliary constrained matrix `Tbar`. -/
  TBar : Matrix (Fin 2) (Fin 2) ℂ
  /-- Auxiliary constrained beamforming vector `wBar_1`. -/
  wBar1 : Fin N → ℂ
  /-- Auxiliary constrained beamforming vector `wBar_2`. -/
  wBar2 : Fin N → ℂ
  /-- Auxiliary unit-circle power coefficient `αBar_1`. -/
  αBar1 : ℝ
  /-- Auxiliary unit-circle power coefficient `αBar_2`. -/
  αBar2 : ℝ
  /-- WMMSE equalizer weight `q_1` for User 1. -/
  q1 : ℂ
  /-- WMMSE equalizer weight `q_2` for User 2. -/
  q2 : ℂ
  /-- WMMSE MSE weight `d_1` for User 1. -/
  d1 : ℝ
  /-- WMMSE MSE weight `d_2` for User 2. -/
  d2 : ℝ
  /-- Dual variable vector `λ_{w_1}`. -/
  lamW1 : Fin N → ℂ
  /-- Dual variable vector `λ_{w_2}`. -/
  lamW2 : Fin N → ℂ
  /-- Dual variable matrix `Λ_h` for `T = W^H H^H`. -/
  lamH : Matrix (Fin 2) (Fin 2) ℂ
  /-- Dual variable matrix `Λ_t` for `T = Tbar`. -/
  lamT : Matrix (Fin 2) (Fin 2) ℂ
  /-- Dual scalar variable `λ_{a_1}`. -/
  lamA1 : ℝ
  /-- Dual scalar variable `λ_{a_2}`. -/
  lamA2 : ℝ
  /-- Augmented Lagrangian penalty parameter `γ`. -/
  γ : ℝ

/-- Negated nats WMMSE augmented-Lagrangian surrogate `∑ (d_i f_i - log d_i) - 2 + Q_γ(S)`. -/
def bsumSurrogate {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ) (s : PddState M N) : ℝ :=
  (s.d1 * wmmseF1 s.q1 s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq - Real.log s.d1) +
    (s.d2 * wmmseF2 s.q2 s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq - Real.log s.d2) -
    2 +
    penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
      hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2

/-- Definitional unfolding of `bsumSurrogate`. -/
theorem bsumSurrogate_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ) (s : PddState M N) :
    bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s =
      (s.d1 * wmmseF1 s.q1 s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq - Real.log s.d1) +
        (s.d2 * wmmseF2 s.q2 s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq -
          Real.log s.d2) - 2 +
        penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
          hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 :=
  (rfl)

/-- Nats augmented-Lagrangian objective `pddNatsObj - Q_γ`. -/
def natsAugLagrangian {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ) (s : PddState M N) : ℝ :=
  pddNatsObj s.α1 s.α2 s.T s.w1 s.w2 σh_sq σn_sq -
    penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
      hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2

/-- Definitional unfolding of `natsAugLagrangian`. -/
theorem natsAugLagrangian_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ) (s : PddState M N) :
    natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s =
      pddNatsObj s.α1 s.α2 s.T s.w1 s.w2 σh_sq σn_sq -
        penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
          hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 :=
  (rfl)

/-- Exact identity `bsumSurrogate = -wmmseSurrogate + penaltyQ`. -/
theorem bsumSurrogate_eq_neg_wmmse_add_penalty {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ)
    (s : PddState M N) :
    bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s =
      -wmmseSurrogate s.d1 s.d2 s.q1 s.q2 s.α1 s.α2 s.T s.w1 s.w2 σh_sq σn_sq +
        penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
          hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 := by
  rw [bsumSurrogate_def, wmmseSurrogate_def]; ring

/-- Exact identity connecting `bsumSurrogate` to `pddBsumObj`. -/
theorem bsumSurrogate_eq_pddBsumObj_sub {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ) (s : PddState M N) :
    bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s =
      pddBsumObj s.γ s.d1 s.d2 s.q1 s.q2 s.α1 s.α2 s.T s.TBar s.v s.w1 s.w2 s.wBar1 s.wBar2
          s.αBar1 s.αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT
          s.lamA1 s.lamA2 -
        Real.log s.d1 - Real.log s.d2 - 2 := by
  rw [bsumSurrogate_def, pddBsumObj_def]; ring

/-- Step 1 of Algorithm 1: update `(q1, q2, d1, d2)`. -/
def pddStepQD {M N : ℕ} (σh_sq σn_sq : ℝ) (s : PddState M N) : PddState M N :=
  { s with
    q1 := q1Opt s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq
    q2 := q2Opt s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq
    d1 := d1Opt s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq
    d2 := d2Opt s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq }

/-- Definitional unfolding of `pddStepQD`. -/
theorem pddStepQD_def {M N : ℕ} (σh_sq σn_sq : ℝ) (s : PddState M N) :
    pddStepQD σh_sq σn_sq s =
      { s with
        q1 := q1Opt s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq
        q2 := q2Opt s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq
        d1 := d1Opt s.α1 (s.T 0 0) s.w1 s.w2 σh_sq σn_sq
        d2 := d2Opt s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 σh_sq σn_sq } :=
  (rfl)

/-- Step 2 of Algorithm 1: update `(w1, w2)`. -/
def pddStepW {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq : ℝ) (s : PddState M N) : PddState M N :=
  let h1 := effectiveChannel hAU1 hIU1 GAI s.v
  let h2 := effectiveChannel hAU2 hIU2 GAI s.v
  { s with
    w1 := w1Update s.γ s.d1 s.d2 σh_sq s.q1 s.q2 h1 h2 s.wBar1 s.lamW1 s.T s.lamH
    w2 := w2Update s.γ s.d1 s.d2 σh_sq s.q1 s.q2 h1 h2 s.wBar2 s.lamW2 s.T s.lamH }

/-- Definitional unfolding of `pddStepW`. -/
theorem pddStepW_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq : ℝ) (s : PddState M N) :
    pddStepW hAU1 hAU2 hIU1 hIU2 GAI σh_sq s =
      let h1 := effectiveChannel hAU1 hIU1 GAI s.v
      let h2 := effectiveChannel hAU2 hIU2 GAI s.v
      { s with
        w1 := w1Update s.γ s.d1 s.d2 σh_sq s.q1 s.q2 h1 h2 s.wBar1 s.lamW1 s.T s.lamH
        w2 := w2Update s.γ s.d1 s.d2 σh_sq s.q1 s.q2 h1 h2 s.wBar2 s.lamW2 s.T s.lamH } :=
  (rfl)

/-- Step 3 of Algorithm 1: update `(α1, α2)`. -/
def pddStepA {M N : ℕ} (s : PddState M N) : PddState M N :=
  { s with
    α1 := a1Update s.γ s.d1 s.d2 s.q1 s.q2 (s.T 0 0) (s.T 0 1) s.αBar1 s.lamA1
    α2 := a2Update s.γ s.d2 s.q2 (s.T 1 1) s.αBar2 s.lamA2 }

/-- Definitional unfolding of `pddStepA`. -/
theorem pddStepA_def {M N : ℕ} (s : PddState M N) :
    pddStepA s =
      { s with
        α1 := a1Update s.γ s.d1 s.d2 s.q1 s.q2 (s.T 0 0) (s.T 0 1) s.αBar1 s.lamA1
        α2 := a2Update s.γ s.d2 s.q2 (s.T 1 1) s.αBar2 s.lamA2 } :=
  (rfl)

/-- Step 4 of Algorithm 1: update `T`. -/
def pddStepT {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) : PddState M N :=
  let h1 := effectiveChannel hAU1 hIU1 GAI s.v
  let h2 := effectiveChannel hAU2 hIU2 GAI s.v
  { s with T := tUpdate s.γ s.d1 s.d2 s.α1 s.α2 s.q1 s.q2 h1 h2 s.w1 s.w2 s.TBar s.lamH s.lamT }

/-- Definitional unfolding of `pddStepT`. -/
theorem pddStepT_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) :
    pddStepT hAU1 hAU2 hIU1 hIU2 GAI s =
      let h1 := effectiveChannel hAU1 hIU1 GAI s.v
      let h2 := effectiveChannel hAU2 hIU2 GAI s.v
      { s with
        T := tUpdate s.γ s.d1 s.d2 s.α1 s.α2 s.q1 s.q2 h1 h2 s.w1 s.w2 s.TBar s.lamH s.lamT } :=
  (rfl)

/-- Step 5 of Algorithm 1: update `TBar` via `tBarOpt`. -/
def pddStepTBar {M N : ℕ} (s : PddState M N) : PddState M N :=
  { s with TBar := tBarOpt (s.T + (s.γ : ℂ) • s.lamT) }

/-- Definitional unfolding of `pddStepTBar`. -/
theorem pddStepTBar_def {M N : ℕ} (s : PddState M N) :
    pddStepTBar s = { s with TBar := tBarOpt (s.T + (s.γ : ℂ) • s.lamT) } :=
  (rfl)

/-- Step 6 of Algorithm 1: update `(wBar1, wBar2)` and `(αBar1, αBar2)`. -/
def pddStepWBarABar {M N : ℕ} (P : ℝ) (s : PddState M N) : PddState M N :=
  let wPair := wBarUpdate P (s.w1 + (s.γ : ℂ) • s.lamW1) (s.w2 + (s.γ : ℂ) • s.lamW2)
  let aPair := circleProj (s.α1 + s.γ * s.lamA1) (s.α2 + s.γ * s.lamA2)
  { s with wBar1 := wPair.1, wBar2 := wPair.2, αBar1 := aPair.1, αBar2 := aPair.2 }

/-- Definitional unfolding of `pddStepWBarABar`. -/
theorem pddStepWBarABar_def {M N : ℕ} (P : ℝ) (s : PddState M N) :
    pddStepWBarABar P s =
      let wPair := wBarUpdate P (s.w1 + (s.γ : ℂ) • s.lamW1) (s.w2 + (s.γ : ℂ) • s.lamW2)
      let aPair := circleProj (s.α1 + s.γ * s.lamA1) (s.α2 + s.γ * s.lamA2)
      { s with wBar1 := wPair.1, wBar2 := wPair.2, αBar1 := aPair.1, αBar2 := aPair.2 } :=
  (rfl)

/-- Steps 7-8 of Algorithm 1: coordinate-descent sweep over `v ∈ continuousPhaseVec M`. -/
def pddStepV {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) : PddState M N :=
  let Hc1 := cascadedChannel hIU1 GAI
  let Hc2 := cascadedChannel hIU2 GAI
  let A := pddMatA s.γ Hc1 Hc2 s.w1 s.w2
  let c := pddVecC s.γ hAU1 hAU2 Hc1 Hc2 s.w1 s.w2 s.T s.lamH
  { s with v := (List.finRange M).foldl (fun cur k ↦ vCoordUpdate A c cur k) s.v }

/-- Definitional unfolding of `pddStepV`. -/
theorem pddStepV_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) :
    pddStepV hAU1 hAU2 hIU1 hIU2 GAI s =
      let Hc1 := cascadedChannel hIU1 GAI
      let Hc2 := cascadedChannel hIU2 GAI
      let A := pddMatA s.γ Hc1 Hc2 s.w1 s.w2
      let c := pddVecC s.γ hAU1 hAU2 Hc1 Hc2 s.w1 s.w2 s.T s.lamH
      { s with v := (List.finRange M).foldl (fun cur k ↦ vCoordUpdate A c cur k) s.v } :=
  (rfl)

/-- Complete BSUM inner iteration (all primal and WMMSE blocks). -/
def pddBsumInnerStep {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P σh_sq σn_sq : ℝ) (s : PddState M N) : PddState M N :=
  pddStepV hAU1 hAU2 hIU1 hIU2 GAI
    (pddStepWBarABar P
      (pddStepTBar
        (pddStepT hAU1 hAU2 hIU1 hIU2 GAI
          (pddStepA
            (pddStepW hAU1 hAU2 hIU1 hIU2 GAI σh_sq
              (pddStepQD σh_sq σn_sq s))))))

/-- Definitional unfolding of `pddBsumInnerStep`. -/
theorem pddBsumInnerStep_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P σh_sq σn_sq : ℝ) (s : PddState M N) :
    pddBsumInnerStep hAU1 hAU2 hIU1 hIU2 GAI P σh_sq σn_sq s =
      pddStepV hAU1 hAU2 hIU1 hIU2 GAI
        (pddStepWBarABar P
          (pddStepTBar
            (pddStepT hAU1 hAU2 hIU1 hIU2 GAI
              (pddStepA
                (pddStepW hAU1 hAU2 hIU1 hIU2 GAI σh_sq
                  (pddStepQD σh_sq σn_sq s)))))) :=
  (rfl)

/-- Dual-variable update step `λ^k = λ^{k-1} + (1 / γ) * residual`. -/
def pddDualUpdate {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) : PddState M N :=
  let h1 := effectiveChannel hAU1 hIU1 GAI s.v
  let h2 := effectiveChannel hAU2 hIU2 GAI s.v
  let W_H := channelTargetMatrix h1 h2 s.w1 s.w2
  let invγC : ℂ := ((1 / s.γ : ℝ) : ℂ)
  { s with
    lamW1 := s.lamW1 + invγC • (s.w1 - s.wBar1)
    lamW2 := s.lamW2 + invγC • (s.w2 - s.wBar2)
    lamH := s.lamH + invγC • (s.T - W_H)
    lamT := s.lamT + invγC • (s.T - s.TBar)
    lamA1 := s.lamA1 + (1 / s.γ) * (s.α1 - s.αBar1)
    lamA2 := s.lamA2 + (1 / s.γ) * (s.α2 - s.αBar2) }

/-- Definitional unfolding of `pddDualUpdate`. -/
theorem pddDualUpdate_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (s : PddState M N) :
    pddDualUpdate hAU1 hAU2 hIU1 hIU2 GAI s =
      let h1 := effectiveChannel hAU1 hIU1 GAI s.v
      let h2 := effectiveChannel hAU2 hIU2 GAI s.v
      let W_H := channelTargetMatrix h1 h2 s.w1 s.w2
      let invγC : ℂ := ((1 / s.γ : ℝ) : ℂ)
      { s with
        lamW1 := s.lamW1 + invγC • (s.w1 - s.wBar1)
        lamW2 := s.lamW2 + invγC • (s.w2 - s.wBar2)
        lamH := s.lamH + invγC • (s.T - W_H)
        lamT := s.lamT + invγC • (s.T - s.TBar)
        lamA1 := s.lamA1 + (1 / s.γ) * (s.α1 - s.αBar1)
        lamA2 := s.lamA2 + (1 / s.γ) * (s.α2 - s.αBar2) } :=
  (rfl)

/-- Penalty-parameter decrease step `γ^k = ζ * γ^{k-1}`. -/
def pddPenaltyUpdate {M N : ℕ} (ζ : ℝ) (s : PddState M N) : PddState M N :=
  { s with γ := ζ * s.γ }

/-- Definitional unfolding of `pddPenaltyUpdate`. -/
theorem pddPenaltyUpdate_def {M N : ℕ} (ζ : ℝ) (s : PddState M N) :
    pddPenaltyUpdate ζ s = { s with γ := ζ * s.γ } :=
  (rfl)

/-- Outer dual-vs-penalty branch of Algorithm 1. -/
def pddOuterStep {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (η ζ : ℝ) (s : PddState M N) : PddState M N :=
  let h1 := effectiveChannel hAU1 hIU1 GAI s.v
  let h2 := effectiveChannel hAU2 hIU2 GAI s.v
  let W_H := channelTargetMatrix h1 h2 s.w1 s.w2
  let viol := max (Real.sqrt (frobNormSq2x2 (s.T - W_H)))
    (max (Real.sqrt (vecNormSq (s.w1 - s.wBar1) + vecNormSq (s.w2 - s.wBar2)))
      (max (Real.sqrt (frobNormSq2x2 (s.T - s.TBar)))
        (Real.sqrt ((s.α1 - s.αBar1) ^ 2 + (s.α2 - s.αBar2) ^ 2))))
  if viol ≤ η then pddDualUpdate hAU1 hAU2 hIU1 hIU2 GAI s else pddPenaltyUpdate ζ s

/-- Definitional unfolding of `pddOuterStep`. -/
theorem pddOuterStep_def {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (η ζ : ℝ) (s : PddState M N) :
    pddOuterStep hAU1 hAU2 hIU1 hIU2 GAI η ζ s =
      let h1 := effectiveChannel hAU1 hIU1 GAI s.v
      let h2 := effectiveChannel hAU2 hIU2 GAI s.v
      let W_H := channelTargetMatrix h1 h2 s.w1 s.w2
      let viol := max (Real.sqrt (frobNormSq2x2 (s.T - W_H)))
        (max (Real.sqrt (vecNormSq (s.w1 - s.wBar1) + vecNormSq (s.w2 - s.wBar2)))
          (max (Real.sqrt (frobNormSq2x2 (s.T - s.TBar)))
            (Real.sqrt ((s.α1 - s.αBar1) ^ 2 + (s.α2 - s.αBar2) ^ 2))))
      if viol ≤ η then pddDualUpdate hAU1 hAU2 hIU1 hIU2 GAI s else pddPenaltyUpdate ζ s :=
  (rfl)

private lemma foldl_vCoordUpdate_prop_and_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : Aᴴ = A) (c : Fin M → ℂ) (ks : List (Fin M)) (v0 : Fin M → ℂ)
    (hv0 : v0 ∈ continuousPhaseVec M) :
    let vOut := ks.foldl (fun cur k ↦ vCoordUpdate A c cur k) v0
    vOut ∈ continuousPhaseVec M ∧
      ((vOut ᵥ* A) ⬝ᵥ star vOut).re - 2 * (c ⬝ᵥ star vOut).re ≤
        ((v0 ᵥ* A) ⬝ᵥ star v0).re - 2 * (c ⬝ᵥ star v0).re := by
  induction ks generalizing v0 with
  | nil => exact ⟨hv0, le_refl _⟩
  | cons k ks ih =>
    simp only [List.foldl_cons]
    have hvk := vCoordUpdate_mem_continuousPhaseVec A c v0 hv0 k
    have hstep := vCoordUpdate_isMin hA c v0 hv0 k (v0 k) ((mem_continuousPhaseVec_iff v0).mp hv0 k)
    rw [Function.update_eq_self] at hstep
    obtain ⟨hvOut, hle⟩ := ih (vCoordUpdate A c v0 k) hvk
    exact ⟨hvOut, le_trans hle hstep⟩

private lemma pddStepV_feas_and_descent {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ)
    (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ) (σh_sq σn_sq : ℝ)
    (s : PddState M N) (hv : s.v ∈ continuousPhaseVec M) :
    (pddStepV hAU1 hAU2 hIU1 hIU2 GAI s).v ∈ continuousPhaseVec M ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq
          (pddStepV hAU1 hAU2 hIU1 hIU2 GAI s) ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s := by
  set Hc1 := cascadedChannel hIU1 GAI
  set Hc2 := cascadedChannel hIU2 GAI
  set A := pddMatA s.γ Hc1 Hc2 s.w1 s.w2
  set c := pddVecC s.γ hAU1 hAU2 Hc1 Hc2 s.w1 s.w2 s.T s.lamH
  obtain ⟨hvOut, hquad⟩ :=
    foldl_vCoordUpdate_prop_and_le (pddMatA_conjTranspose s.γ Hc1 Hc2 s.w1 s.w2)
      c (List.finRange M) s.v hv
  set vOut := (List.finRange M).foldl (fun cur k ↦ vCoordUpdate A c cur k) s.v
  have hq_old := pdd_v_quadratic_equiv s.γ hAU1 hAU2 hIU1 hIU2 GAI s.w1 s.w2 s.T s.lamH s.v
  have hq_new := pdd_v_quadratic_equiv s.γ hAU1 hAU2 hIU1 hIU2 GAI s.w1 s.w2 s.T s.lamH vOut
  dsimp only at hq_old hq_new
  have hpen : penaltyQ s.γ vOut s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
      hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 ≤
      penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
        hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 := by
    rw [penaltyQ_def, penaltyQ_def]; linarith
  refine ⟨hvOut, ?_⟩
  have hpen' : penaltyQ s.γ
      (List.foldl (fun cur k ↦ vCoordUpdate A c cur k) s.v (List.finRange M)) s.w1 s.w2
      s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2 hAU1 hAU2 hIU1 hIU2 GAI
      s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 ≤
      penaltyQ s.γ s.v s.w1 s.w2 s.wBar1 s.wBar2 s.T s.TBar s.α1 s.α2 s.αBar1 s.αBar2
        hAU1 hAU2 hIU1 hIU2 GAI s.lamW1 s.lamW2 s.lamH s.lamT s.lamA1 s.lamA2 := hpen
  simp only [bsumSurrogate_def, pddStepV_def]
  linarith [hpen']

/-- **Algorithm 1 Monotone Descent**: every block coordinate update and the full inner BSUM step
preserve feasibility `IsPddPenaltyFeasible`, monotonically decrease `bsumSurrogate`, and
monotonically increase `natsAugLagrangian`. -/
theorem pddBsum_monotone_descent {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) {P σh_sq σn_sq : ℝ}
    (hP : 0 < P) (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq)
    (s : PddState M N) (hγ : 0 < s.γ) (hd1 : 0 < s.d1) (hd2 : 0 < s.d2)
    (hfeas : IsPddPenaltyFeasible P s.TBar s.v s.wBar1 s.wBar2 s.αBar1 s.αBar2) :
    let s1 := pddStepQD σh_sq σn_sq s
    let s2 := pddStepW hAU1 hAU2 hIU1 hIU2 GAI σh_sq s1
    let s3 := pddStepA s2
    let s4 := pddStepT hAU1 hAU2 hIU1 hIU2 GAI s3
    let s5 := pddStepTBar s4
    let s6 := pddStepWBarABar P s5
    let s7 := pddBsumInnerStep hAU1 hAU2 hIU1 hIU2 GAI P σh_sq σn_sq s
    IsPddPenaltyFeasible P s7.TBar s7.v s7.wBar1 s7.wBar2 s7.αBar1 s7.αBar2 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s1 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s1 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s3 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s4 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s3 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s5 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s4 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s6 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s5 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s6 ∧
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s ∧
      natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s ≤
        natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 := by
  intro s1 s2 s3 s4 s5 s6 s7
  rw [isPddPenaltyFeasible_iff] at hfeas
  rcases hfeas with ⟨hv, hw, ha, hT⟩
  have hd1_s1 : 1 ≤ s1.d1 := d1Opt_ge_one s.α1 (s.T 0 0) s.w1 s.w2 hσh hσn.le
  have hd2_s1 : 1 ≤ s1.d2 := d2Opt_ge_one s.α1 s.α2 (s.T 0 1) (s.T 1 1) s.w1 s.w2 hσh hσn.le
  have hd1_pos : 0 < s1.d1 := lt_of_lt_of_le zero_lt_one hd1_s1
  have hd2_pos : 0 < s1.d2 := lt_of_lt_of_le zero_lt_one hd2_s1
  have hγ1 : 0 < s1.γ := hγ
  have hγ2 : 0 < s2.γ := hγ
  have hd1_s2 : 0 < s2.d1 := hd1_pos
  have hd2_s2 : 0 < s2.d2 := hd2_pos
  have hγ3 : 0 < s3.γ := hγ
  have hd1_s3 : 0 < s3.d1 := hd1_pos
  have hd2_s3 : 0 < s3.d2 := hd2_pos
  have hγ4 : 0 < s4.γ := hγ
  have hγ5 : 0 < s5.γ := hγ
  have hqd1 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s1 =
      -natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s := by
    rw [bsumSurrogate_eq_neg_wmmse_add_penalty, natsAugLagrangian_def]
    dsimp only [s1, pddStepQD]
    rw [(theorem2_lower_bound_tight s.α1 s.α2 s.T s.w1 s.w2 hσh hσn).1]; ring
  have hqd2 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s1 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s := by
    rw [hqd1, bsumSurrogate_eq_neg_wmmse_add_penalty, natsAugLagrangian_def]
    linarith [(theorem2_wmmse_nats_eq s.d1 s.d2 hd1 hd2 s.q1 s.q2
      s.α1 s.α2 s.T s.w1 s.w2 hσh hσn).1]
  have h12 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s1 := by
    have hm := wUpdate_isMin (σn_sq := σn_sq) hγ1 hd1_pos.le hd2_pos.le hσh s1.q1 s1.q2 s1.α1
      s1.α2 s1.T s1.TBar s1.v s1.wBar1 s1.wBar2 s1.αBar1 s1.αBar2 hAU1 hAU2 hIU1 hIU2 GAI
      s1.lamW1 s1.lamW2 s1.lamH s1.lamT s1.lamA1 s1.lamA2 s1.w1 s1.w2
    rw [bsumSurrogate_eq_pddBsumObj_sub, bsumSurrogate_eq_pddBsumObj_sub]
    dsimp only [s2, pddStepW]; linarith
  have h23 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s3 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2 := by
    set s2' : PddState M N :=
      { s2 with
        α1 := a1Update s2.γ s2.d1 s2.d2 s2.q1 s2.q2 (s2.T 0 0) (s2.T 0 1) s2.αBar1 s2.lamA1 }
    have hm1 := a1Update_isMin hγ2 hd1_s2.le hd2_s2.le s2.q1 s2.q2 s2.α2 s2.T s2.TBar s2.v
      s2.w1 s2.w2 s2.wBar1 s2.wBar2 s2.αBar1 s2.αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
      s2.lamW1 s2.lamW2 s2.lamH s2.lamT s2.lamA1 s2.lamA2 s2.α1
    have hm2 := a2Update_isMin (d1 := s2.d1) hγ2 hd2_s2.le s2.q1 s2.q2 s2'.α1 s2.T s2.TBar
      s2.v s2.w1 s2.w2 s2.wBar1 s2.wBar2 s2.αBar1 s2.αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
      s2.lamW1 s2.lamW2 s2.lamH s2.lamT s2.lamA1 s2.lamA2 s2.α2
    have hle1 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2' ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2 := by
      rw [bsumSurrogate_eq_pddBsumObj_sub, bsumSurrogate_eq_pddBsumObj_sub]
      dsimp only [s2']; linarith
    have hle2 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s3 ≤
        bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s2' := by
      rw [bsumSurrogate_eq_pddBsumObj_sub, bsumSurrogate_eq_pddBsumObj_sub]
      dsimp only [s3, pddStepA, s2']; linarith
    exact le_trans hle2 hle1
  have h34 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s4 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s3 := by
    have hm := tUpdate_isMin hγ3 hd1_s3.le hd2_s3.le s3.q1 s3.q2 s3.α1 s3.α2 s3.T s3.TBar
      s3.v s3.w1 s3.w2 s3.wBar1 s3.wBar2 s3.αBar1 s3.αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI s3.lamW1 s3.lamW2 s3.lamH s3.lamT s3.lamA1 s3.lamA2
    rw [bsumSurrogate_eq_pddBsumObj_sub, bsumSurrogate_eq_pddBsumObj_sub]
    dsimp only [s4, pddStepT]; linarith
  have h45 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s5 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s4 := by
    set Y := s4.T + (s4.γ : ℂ) • s4.lamT
    have hm := tBarOpt_isMin Y s4.TBar hT
    have hrew : ∀ TBar' : Matrix (Fin 2) (Fin 2) ℂ,
        (∑ i : Fin 2, ∑ j : Fin 2, ‖s4.T i j - TBar' i j + (s4.γ : ℂ) * s4.lamT i j‖ ^ 2) =
          frobNormSq2x2 (Y - TBar') := fun TBar' ↦ by
      rw [frobNormSq2x2_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring_nf
    have hpen : penaltyQ s4.γ s4.v s4.w1 s4.w2 s4.wBar1 s4.wBar2 s4.T (tBarOpt Y) s4.α1 s4.α2
        s4.αBar1 s4.αBar2 hAU1 hAU2 hIU1 hIU2 GAI s4.lamW1 s4.lamW2 s4.lamH s4.lamT s4.lamA1
        s4.lamA2 ≤ penaltyQ s4.γ s4.v s4.w1 s4.w2 s4.wBar1 s4.wBar2 s4.T s4.TBar s4.α1 s4.α2
        s4.αBar1 s4.αBar2 hAU1 hAU2 hIU1 hIU2 GAI s4.lamW1 s4.lamW2 s4.lamH s4.lamT s4.lamA1
        s4.lamA2 := by
      rw [penaltyQ_def, penaltyQ_def, hrew (tBarOpt Y), hrew s4.TBar]
      exact mul_le_mul_of_nonneg_left (by linarith [hm]) (by positivity)
    simp only [bsumSurrogate_def, s5, pddStepTBar_def]; linarith
  have hT5 : ‖s5.TBar 1 1‖ ^ 2 ≤ ‖s5.TBar 0 0‖ ^ 2 := tBarOpt_feasible _
  have h56 : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s6 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s5 := by
    set y1 := s5.w1 + (s5.γ : ℂ) • s5.lamW1
    set y2 := s5.w2 + (s5.γ : ℂ) • s5.lamW2
    set z1 := s5.α1 + s5.γ * s5.lamA1
    set z2 := s5.α2 + s5.γ * s5.lamA2
    have hwMin := wBarUpdate_isMin hP y1 y2 s5.wBar1 s5.wBar2 hw
    have haMin := circleProj_isMin z1 z2 s5.αBar1 s5.αBar2 ha
    have hpen : penaltyQ s5.γ s5.v s5.w1 s5.w2 s6.wBar1 s6.wBar2 s5.T s5.TBar s5.α1 s5.α2
        s6.αBar1 s6.αBar2 hAU1 hAU2 hIU1 hIU2 GAI s5.lamW1 s5.lamW2 s5.lamH s5.lamT
        s5.lamA1 s5.lamA2 ≤
        penaltyQ s5.γ s5.v s5.w1 s5.w2 s5.wBar1 s5.wBar2 s5.T s5.TBar s5.α1 s5.α2 s5.αBar1
          s5.αBar2 hAU1 hAU2 hIU1 hIU2 GAI s5.lamW1 s5.lamW2 s5.lamH s5.lamT s5.lamA1
          s5.lamA2 := by
      have e1 : s5.w1 - (wBarUpdate P y1 y2).1 + (s5.γ : ℂ) • s5.lamW1 =
          y1 - (wBarUpdate P y1 y2).1 := by dsimp only [y1]; abel
      have e2 : s5.w2 - (wBarUpdate P y1 y2).2 + (s5.γ : ℂ) • s5.lamW2 =
          y2 - (wBarUpdate P y1 y2).2 := by dsimp only [y2]; abel
      have e3 : s5.w1 - s5.wBar1 + (s5.γ : ℂ) • s5.lamW1 = y1 - s5.wBar1 := by
        dsimp only [y1]; abel
      have e4 : s5.w2 - s5.wBar2 + (s5.γ : ℂ) • s5.lamW2 = y2 - s5.wBar2 := by
        dsimp only [y2]; abel
      have hsub : penaltyQ s5.γ s5.v s5.w1 s5.w2 (wBarUpdate P y1 y2).1
          (wBarUpdate P y1 y2).2 s5.T s5.TBar s5.α1 s5.α2 (circleProj z1 z2).1
          (circleProj z1 z2).2 hAU1 hAU2 hIU1 hIU2 GAI s5.lamW1 s5.lamW2 s5.lamH s5.lamT
          s5.lamA1 s5.lamA2 ≤
          penaltyQ s5.γ s5.v s5.w1 s5.w2 s5.wBar1 s5.wBar2 s5.T s5.TBar s5.α1 s5.α2 s5.αBar1
            s5.αBar2 hAU1 hAU2 hIU1 hIU2 GAI s5.lamW1 s5.lamW2 s5.lamH s5.lamT s5.lamA1
            s5.lamA2 := by
        rw [penaltyQ_def, penaltyQ_def, e1, e2, e3, e4]
        have ha_rew : ∀ b1 b2 : ℝ, (s5.α1 - b1 + s5.γ * s5.lamA1) ^ 2 +
            (s5.α2 - b2 + s5.γ * s5.lamA2) ^ 2 = (z1 - b1) ^ 2 + (z2 - b2) ^ 2 := by
          intro b1 b2; dsimp only [z1, z2]; ring
        rw [ha_rew, ha_rew]
        exact mul_le_mul_of_nonneg_left (by linarith [hwMin, haMin]) (by positivity)
      exact hsub
    have h1 : s6.d1 = s5.d1 := rfl
    have h2 : s6.d2 = s5.d2 := rfl
    have h3 : s6.q1 = s5.q1 := rfl
    have h4 : s6.q2 = s5.q2 := rfl
    have h5 : s6.α1 = s5.α1 := rfl
    have h6 : s6.α2 = s5.α2 := rfl
    have h7 : s6.T = s5.T := rfl
    have h8 : s6.w1 = s5.w1 := rfl
    have h9 : s6.w2 = s5.w2 := rfl
    have h10 : s6.γ = s5.γ := rfl
    have h11 : s6.v = s5.v := rfl
    have h12 : s6.TBar = s5.TBar := rfl
    have h13 : s6.lamW1 = s5.lamW1 := rfl
    have h14 : s6.lamW2 = s5.lamW2 := rfl
    have h15 : s6.lamH = s5.lamH := rfl
    have h16 : s6.lamT = s5.lamT := rfl
    have h17 : s6.lamA1 = s5.lamA1 := rfl
    have h18 : s6.lamA2 = s5.lamA2 := rfl
    rw [bsumSurrogate_def, bsumSurrogate_def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18]
    linarith [hpen]
  have hw6 : vecNormSq s6.wBar1 + vecNormSq s6.wBar2 ≤ P := wBarUpdate_feasible hP _ _
  have ha6 : s6.αBar1 ^ 2 + s6.αBar2 ^ 2 = 1 := circleProj_norm_sq _ _
  have h67 := pddStepV_feas_and_descent hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s6 hv
  have hs7_eq : s7 = pddStepV hAU1 hAU2 hIU1 hIU2 GAI s6 := (rfl)
  rw [← hs7_eq] at h67
  have hfeas7 : IsPddPenaltyFeasible P s7.TBar s7.v s7.wBar1 s7.wBar2 s7.αBar1 s7.αBar2 := by
    rw [isPddPenaltyFeasible_iff]
    have hw7_1 : s7.wBar1 = s6.wBar1 := rfl
    have hw7_2 : s7.wBar2 = s6.wBar2 := rfl
    have ha7_1 : s7.αBar1 = s6.αBar1 := rfl
    have ha7_2 : s7.αBar2 = s6.αBar2 := rfl
    have hT7 : s7.TBar = s5.TBar := rfl
    refine ⟨h67.1, ?_, ?_, ?_⟩
    · rw [hw7_1, hw7_2]; exact hw6
    · rw [ha7_1, ha7_2]; exact ha6
    · rw [hT7]; exact hT5
  have htotal : bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s :=
    le_trans (le_trans h67.2 (le_trans h56 (le_trans h45 (le_trans h34 (le_trans h23 h12))))) hqd2
  have hbound7 : -natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 ≤
      bsumSurrogate hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 := by
    rw [natsAugLagrangian_def, bsumSurrogate_eq_neg_wmmse_add_penalty]
    have hthm := (theorem2_wmmse_nats_eq s7.d1 s7.d2 (hd1_pos) (hd2_pos)
      s7.q1 s7.q2 s7.α1 s7.α2 s7.T s7.w1 s7.w2 hσh hσn).1
    linarith
  exact ⟨hfeas7, hqd2, h12, h23, h34, h45, h56, h67.2, htotal, by linarith⟩

/-- Non-vacuity witness showing `pddBsum_monotone_descent`'s hypotheses are jointly inhabited on
a non-degenerate `M = 2, N = 2, P = 1` instance and satisfy the monotone descent conclusions. -/
theorem exists_pddBsum_monotone_descent_nontrivial :
    ∃ (hAU1 hAU2 : Fin 2 → ℂ) (hIU1 hIU2 : Fin 2 → ℂ) (GAI : Matrix (Fin 2) (Fin 2) ℂ)
      (P σh_sq σn_sq : ℝ) (s : PddState 2 2),
      0 < P ∧ 0 ≤ σh_sq ∧ 0 < σn_sq ∧ 0 < s.γ ∧ 0 < s.d1 ∧ 0 < s.d2 ∧
      IsPddPenaltyFeasible P s.TBar s.v s.wBar1 s.wBar2 s.αBar1 s.αBar2 ∧
      let s7 := pddBsumInnerStep hAU1 hAU2 hIU1 hIU2 GAI P σh_sq σn_sq s
      IsPddPenaltyFeasible P s7.TBar s7.v s7.wBar1 s7.wBar2 s7.αBar1 s7.αBar2 ∧
      natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s ≤
        natsAugLagrangian hAU1 hAU2 hIU1 hIU2 GAI σh_sq σn_sq s7 := by
  let hAU1 : Fin 2 → ℂ := ![2, 0]
  let hAU2 : Fin 2 → ℂ := ![1, 0]
  let hIU1 : Fin 2 → ℂ := ![1, 1]
  let hIU2 : Fin 2 → ℂ := ![0, 0]
  let GAI : Matrix (Fin 2) (Fin 2) ℂ := 1
  let v0 : Fin 2 → ℂ := ![1, 1]
  let w10 : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]
  let w20 : Fin 2 → ℂ := ![0, (1 / 2 : ℂ)]
  let T0 : Matrix (Fin 2) (Fin 2) ℂ :=
    channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v0)
      (effectiveChannel hAU2 hIU2 GAI v0) w10 w20
  let s : PddState 2 2 :=
    { v := v0, w1 := w10, w2 := w20, α1 := 3 / 5, α2 := 4 / 5, T := T0, TBar := T0,
      wBar1 := w10, wBar2 := w20, αBar1 := 3 / 5, αBar2 := 4 / 5, q1 := 0, q2 := 0,
      d1 := 1, d2 := 1, lamW1 := 0, lamW2 := 0, lamH := 0, lamT := 0,
      lamA1 := 0, lamA2 := 0, γ := 1 }
  have hv : v0 ∈ continuousPhaseVec 2 := by
    rw [mem_continuousPhaseVec_iff]
    intro m; fin_cases m <;> simp [v0]
  have hw : vecNormSq w10 + vecNormSq w20 ≤ 1 := by
    simp only [vecNormSq_def, w10, w20, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
  have ha : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have h1 : chanInner (effectiveChannel hAU1 hIU1 GAI v0) w10 = 3 / 2 := by
    simp [chanInner_def, dotProduct, Fin.sum_univ_two, effectiveChannel_apply,
      hAU1, hIU1, GAI, v0, w10]; norm_num
  have h2 : chanInner (effectiveChannel hAU2 hIU2 GAI v0) w20 = 0 := by
    simp [chanInner_def, dotProduct, Fin.sum_univ_two, effectiveChannel_apply,
      hAU2, hIU2, GAI, v0, w20]
  have hT : ‖T0 1 1‖ ^ 2 ≤ ‖T0 0 0‖ ^ 2 := by
    simp only [T0, channelTargetMatrix_apply, pairSel_zero, pairSel_one, norm_star, h1, h2]
    norm_num
  have hfeas : IsPddPenaltyFeasible 1 s.TBar s.v s.wBar1 s.wBar2 s.αBar1 s.αBar2 := by
    rw [isPddPenaltyFeasible_iff]; exact ⟨hv, hw, ha, hT⟩
  have hdesc := pddBsum_monotone_descent hAU1 hAU2 hIU1 hIU2 GAI
    (zero_lt_one) (zero_le_one) (zero_lt_one) s zero_lt_one zero_lt_one zero_lt_one hfeas
  exact ⟨hAU1, hAU2, hIU1, hIU2, GAI, 1, 1, 1, s,
    zero_lt_one, zero_le_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hfeas, hdesc.1, hdesc.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2203_03004
