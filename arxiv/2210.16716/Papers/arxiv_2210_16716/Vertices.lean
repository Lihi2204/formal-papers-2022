module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu,
   "Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing, Communication,
   and Powering", arXiv:2210.16716, https://arxiv.org/abs/2210.16716. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2210_16716.SystemModel
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import PaperLib.Analysis.Matrix.Fischer
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.CourantFischer


/-!
# Pareto Boundary Definition and Three Vertices of the C-R-E Region

Formalizes the Pareto boundary definition and Section III-A of Yilong Chen, Haocheng Hua, and
Jie Xu, *"Transmit Optimization for Multi-functional MIMO Systems Integrating Sensing,
Communication, and Powering"* (`arXiv:2210.16716v1`):

1. **Pareto Boundary of the C-R-E Region**:
   - `IsParetoOptimal` characterizing boundary points `(CRB, R, E) ∈ C` where no achievable triple
     weakly improves all three metrics and strictly improves at least one.
2. **Rectangular Unitary SVD and Fischer Rate Reduction**:
   - `exists_unitary_rect_svd`, `achievableRate_le_sum_logb_diag_unitary`, and
     `achievableRate_unitary_diagonal` reducing MIMO Gaussian achievable rate optimization under
     unitary channel diagonalization via Fischer's determinant inequality.
3. **Three Vertices of the Pareto Boundary (Section III-A)**:
   - **R-max vertex** (`rmaxCov`, `rmaxVertex`): SVD + water-filling transmit covariance `S_ID`
     maximizing `achievableRate` under `S ⪰ 0` and `tr(S) ≤ P` (`isMaxOn_achievableRate_rmaxCov`,
     `exists_svd_waterfilling_rmaxCov`).
   - **E-max vertex** (`dominantRightSingularVec`, `emaxCov`, `emaxVertex`): rank-one strongest
     eigenmode covariance `S_EH = P v_max v_max^H` maximizing `harvestedEnergy` under `S ⪰ 0` and
     `tr(S) ≤ P` (`isMaxOn_harvestedEnergy_emaxCov`, `harvestedEnergy_emaxCov_eq`).
   - **C-min vertex** (`cminCov`, `cminVertex`): isotropic target-aligned covariance
     `S_S = (P / M) a_t(θ)† a_t(θ)^T` minimizing `crb` when `M < N_S` (`isMinOn_crb_cminCov`,
     `crb_cminCov_eq`).

## Main declarations

- `Papers.arxiv_2210_16716.IsParetoOptimal`, `Papers.arxiv_2210_16716.isParetoOptimal_def`,
  `Papers.arxiv_2210_16716.isParetoOptimal_iff`.
- `Papers.arxiv_2210_16716.exists_unitary_rect_svd`,
  `Papers.arxiv_2210_16716.achievableRate_le_sum_logb_diag_unitary`,
  `Papers.arxiv_2210_16716.achievableRate_unitary_diagonal`.
- `Papers.arxiv_2210_16716.rmaxCov`, `Papers.arxiv_2210_16716.posSemidef_rmaxCov`,
  `Papers.arxiv_2210_16716.trace_rmaxCov_le`,
  `Papers.arxiv_2210_16716.trace_rmaxCov_eq_of_ne_zero`,
  `Papers.arxiv_2210_16716.isMaxOn_achievableRate_rmaxCov`,
  `Papers.arxiv_2210_16716.exists_svd_waterfilling_rmaxCov`,
  `Papers.arxiv_2210_16716.rmaxVertex`.
- `Papers.arxiv_2210_16716.dominantRightSingularVec`, `Papers.arxiv_2210_16716.emaxCov`,
  `Papers.arxiv_2210_16716.posSemidef_emaxCov`, `Papers.arxiv_2210_16716.trace_emaxCov_eq`,
  `Papers.arxiv_2210_16716.harvestedEnergy_emaxCov_eq`,
  `Papers.arxiv_2210_16716.isMaxOn_harvestedEnergy_emaxCov`,
  `Papers.arxiv_2210_16716.emaxVertex`.
- `Papers.arxiv_2210_16716.cminCov`, `Papers.arxiv_2210_16716.posSemidef_cminCov`,
  `Papers.arxiv_2210_16716.trace_cminCov_eq`, `Papers.arxiv_2210_16716.crb_cminCov_eq`,
  `Papers.arxiv_2210_16716.isMinOn_crb_cminCov`, `Papers.arxiv_2210_16716.cminVertex`.

## Source correspondence

Anchored to `ISACSWIPT.tex` (`arXiv:2210.16716v1`, Section III-A):
- Section III intro (Pareto boundary): `IsParetoOptimal`.
- Section III-A (R-max vertex): `rmaxCov`, `isMaxOn_achievableRate_rmaxCov`, `rmaxVertex`.
- Section III-A (E-max vertex): `dominantRightSingularVec`, `emaxCov`,
  `isMaxOn_harvestedEnergy_emaxCov`, `emaxVertex`.
- Section III-A (C-min vertex): `cminCov`, `isMinOn_crb_cminCov`, `cminVertex`.

## Formalization Notes

In Section III-A (`ISACSWIPT.tex`, line 157), the E-max transmit covariance is written with a
`√P` prefactor `S_EH = √P v_max v_max^H` (for unit-norm `v_max`), which has trace `√P ≠ P` when
`P ≠ 1` and fails to satisfy `tr(S) ≤ P` for `0 < P < 1` or attain `E_max` for `P > 1`; the
sharp covariance `S_EH = P v_max v_max^H` is formalized in `emaxCov`, with the counterexample and
repair documented in `Papers/arxiv_2210_16716/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2210_16716

/-! ### Pareto Boundary Definition -/

section ParetoBoundary

/-- A triple `(CRB, R, E) ∈ C` is Pareto-optimal in the C-R-E sense if no achievable triple
`(CRB', R', E') ∈ C` weakly improves all three metrics (`CRB' ≤ CRB`, `R ≤ R'`, `E ≤ E'`) while
strictly improving at least one. -/
def IsParetoOptimal (C : Set (ℝ × ℝ × ℝ)) (pt : ℝ × ℝ × ℝ) : Prop :=
  pt ∈ C ∧ ∀ pt' ∈ C, pt'.1 ≤ pt.1 → pt.2.1 ≤ pt'.2.1 → pt.2.2 ≤ pt'.2.2 → pt' = pt

lemma isParetoOptimal_def (C : Set (ℝ × ℝ × ℝ)) (pt : ℝ × ℝ × ℝ) :
    IsParetoOptimal C pt ↔
      pt ∈ C ∧ ∀ pt' ∈ C, pt'.1 ≤ pt.1 → pt.2.1 ≤ pt'.2.1 → pt.2.2 ≤ pt'.2.2 → pt' = pt :=
  Iff.rfl

theorem isParetoOptimal_iff (C : Set (ℝ × ℝ × ℝ)) (pt : ℝ × ℝ × ℝ) :
    IsParetoOptimal C pt ↔
      pt ∈ C ∧ ∀ pt' ∈ C, pt'.1 ≤ pt.1 → pt.2.1 ≤ pt'.2.1 → pt.2.2 ≤ pt'.2.2 →
        pt'.1 = pt.1 ∧ pt'.2.1 = pt.2.1 ∧ pt'.2.2 = pt.2.2 := by
  refine and_congr_right fun _ ↦ forall₂_congr fun pt' _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rcases pt with ⟨c, r, e⟩
  rcases pt' with ⟨c', r', e'⟩
  simp

end ParetoBoundary

/-! ### Rectangular Unitary SVD and Fischer Rate Reduction -/

section RectangularSVD

/-- Rectangular unitary SVD for an arbitrary `N × M` complex matrix: `H = U * D * Vᴴ` where `U`,
`V` are unitary and `D` has the singular values of `Matrix.toEuclideanLin H` on its diagonal. -/
theorem exists_unitary_rect_svd {N M : ℕ} (H : Matrix (Fin N) (Fin M) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin N) ℂ) (V : Matrix.unitaryGroup (Fin M) ℂ),
      H = (U : Matrix (Fin N) (Fin N) ℂ) *
        (Matrix.of fun (j : Fin N) (i : Fin M) ↦
          if (j : ℕ) = (i : ℕ) then
            ((Matrix.toEuclideanLin H).singularValues (i : ℕ) : ℂ)
          else 0) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin M) ℂ
  let f := EuclideanSpace.basisFun (Fin N) ℂ
  obtain ⟨U, V₀, hH⟩ := (Matrix.toEuclideanLin H).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcU : (U : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) =
      U.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hH
  let U₁ : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨U.toMatrix f.toBasis f.toBasis, U.toMatrix_mem_unitaryGroup f f⟩
  let V₁ : Matrix.unitaryGroup (Fin M) ℂ :=
    ⟨V₀.toMatrix e.toBasis e.toBasis, V₀.toMatrix_mem_unitaryGroup e e⟩
  refine ⟨U₁, star V₁, ?_⟩
  have hVstar : ((star V₁ : Matrix.unitaryGroup (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ)ᴴ =
      (V₁ : Matrix (Fin M) (Fin M) ℂ) := by
    change ((V₁ : Matrix (Fin M) (Fin M) ℂ)ᴴ)ᴴ = (V₁ : Matrix (Fin M) (Fin M) ℂ)
    exact Matrix.conjTranspose_conjTranspose _
  rw [hVstar, Matrix.mul_assoc]
  dsimp only [U₁, V₁]
  have h1 : LinearMap.toMatrix e.toBasis f.toBasis (Matrix.toEuclideanLin H) = H := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin e.toBasis f.toBasis H
  have h2 : LinearMap.toMatrix e.toBasis f.toBasis
      (U.toLinearEquiv.toLinearMap ∘ₗ
        (Matrix.toLin e.toBasis f.toBasis
          (Matrix.of fun (j : Fin N) (i : Fin M) ↦
            if (j : ℕ) = (i : ℕ) then ((Matrix.toEuclideanLin H).singularValues (i : ℕ) : ℂ)
            else 0) ∘ₗ
        V₀.toLinearEquiv.toLinearMap)) =
      (U₁ : Matrix (Fin N) (Fin N) ℂ) *
        ((Matrix.of fun (j : Fin N) (i : Fin M) ↦
          if (j : ℕ) = (i : ℕ) then ((Matrix.toEuclideanLin H).singularValues (i : ℕ) : ℂ)
          else 0) *
        (V₁ : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_toLin]
  exact h1.symm.trans ((congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hH).trans h2)

private lemma re_det_eq_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A.det.re : ℝ) : ℂ) = A.det :=
  Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hA.eq])

private lemma det_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ).det = X.det := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.det_mul, mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Fischer's inequality reduction of `achievableRate` under a unitary SVD `H = U * D * Vᴴ`:
`R(S) ≤ ∑ k : Fin M, log₂(1 + (σ_k² / σ_ID²) (Vᴴ S V)_{k,k})`. -/
theorem achievableRate_le_sum_logb_diag_unitary {N M : ℕ} {H : Matrix (Fin N) (Fin M) ℂ}
    {U : Matrix.unitaryGroup (Fin N) ℂ} {V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_zero : ∀ k : Fin M, N ≤ (k : ℕ) → σ k = 0)
    (hH : H = (U : Matrix (Fin N) (Fin N) ℂ) *
      (Matrix.of fun (j : Fin N) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    let S_tilde := (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * S * (V : Matrix (Fin M) (Fin M) ℂ)
    achievableRate H sigmaIDSq S ≤
      ∑ k : Fin M, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
  intro S_tilde
  let Um : Matrix (Fin N) (Fin N) ℂ := U
  let Vm : Matrix (Fin M) (Fin M) ℂ := V
  let D : Matrix (Fin N) (Fin M) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = (i : ℕ) then (σ i : ℂ) else 0
  have hU_right : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hS_tilde : S_tilde.PosSemidef := by
    simpa [S_tilde, Vm, Matrix.mul_assoc] using hS.conjTranspose_mul_mul_same Vm
  have hconj : idNoisePlusSignal H sigmaIDSq S =
      Um * (1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (D * S_tilde * Dᴴ)) * Umᴴ := by
    rw [idNoisePlusSignal_def, hH]
    have hV : Vmᴴ * S * Vm = S_tilde := rfl
    have hmul : (Um * D * Vmᴴ) * S * (Um * D * Vmᴴ)ᴴ = Um * (D * S_tilde * Dᴴ) * Umᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((Um * D) * Vmᴴ) * S * (Vm * (Dᴴ * Umᴴ))
          = Um * (D * (Vmᴴ * S * Vm) * Dᴴ) * Umᴴ := by simp only [Matrix.mul_assoc]
        _ = Um * (D * S_tilde * Dᴴ) * Umᴴ := by rw [hV]
    rw [hmul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_right,
      Matrix.mul_smul, Matrix.smul_mul]
  let X : Matrix (Fin N) (Fin N) ℂ := 1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (D * S_tilde * Dᴴ)
  have hX_pd : X.PosDef := by
    have hgram : (D * S_tilde * Dᴴ).PosSemidef := by
      simpa [Matrix.mul_assoc] using hS_tilde.mul_mul_conjTranspose_same D
    exact Matrix.PosDef.one.add_posSemidef
      (hgram.smul (RCLike.ofReal_nonneg.mpr (one_div_nonneg.mpr hsigma.le)))
  have hdet_eq : (idNoisePlusSignal H sigmaIDSq S).det.re = X.det.re := by
    rw [hconj, det_unitary_conj U X]
  have hX_det_pos : 0 < X.det.re := by
    have h := hX_pd.det_pos
    rw [← re_det_eq_of_isHermitian hX_pd.isHermitian] at h
    exact_mod_cast h
  have hfischer : X.det.re ≤ ∏ j : Fin N, (X j j).re := by
    have h := hX_pd.posSemidef.det_le_prod_diag_of_fischer
    have hprod_eq : (∏ j : Fin N, X j j) = ((∏ j : Fin N, (X j j).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Complex.conj_eq_iff_re.mp
        (by rw [← Complex.star_def]; exact hX_pd.isHermitian.apply j j)).symm
    rw [← re_det_eq_of_isHermitian hX_pd.isHermitian, hprod_eq] at h
    exact_mod_cast h
  have hX_diag : ∀ j : Fin N, (X j j).re =
      if h : (j : ℕ) < M then 1 + (σ ⟨j, h⟩ ^ 2 / sigmaIDSq) * (S_tilde ⟨j, h⟩ ⟨j, h⟩).re
      else 1 := by
    intro j
    have hDSD : (D * S_tilde * Dᴴ) j j =
        if h : (j : ℕ) < M then ((σ ⟨j, h⟩ ^ 2 : ℝ) : ℂ) * S_tilde ⟨j, h⟩ ⟨j, h⟩ else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, Matrix.of_apply]
      by_cases hlt : (j : ℕ) < M
      · simp only [hlt, ↓reduceDIte]
        have hrow : ∀ x : Fin M,
            (∑ x_1 : Fin M, (if (j : ℕ) = (x_1 : ℕ) then (σ x_1 : ℂ) else 0) * S_tilde x_1 x) *
              star (if (j : ℕ) = (x : ℕ) then (σ x : ℂ) else 0) =
            if x = ⟨j, hlt⟩ then ((σ ⟨j, hlt⟩ ^ 2 : ℝ) : ℂ) * S_tilde ⟨j, hlt⟩ ⟨j, hlt⟩ else 0 := by
          intro x
          rw [Finset.sum_eq_single ⟨j, hlt⟩]
          · simp only [↓reduceIte]
            by_cases hx : x = ⟨j, hlt⟩
            · subst hx
              simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
              push_cast
              ring
            · have hx' : (j : ℕ) ≠ (x : ℕ) := fun heq ↦ hx (Fin.ext heq.symm)
              simp [hx, hx']
          · intro b _ hb
            have hb' : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
            simp [hb']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · simp only [hlt, ↓reduceDIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hzero : (∑ x_1 : Fin M,
            (if (j : ℕ) = (x_1 : ℕ) then (σ x_1 : ℂ) else 0) * S_tilde x_1 x) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hb' : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hlt (heq ▸ b.isLt)
          simp [hb']
        rw [hzero, zero_mul]
    simp only [X, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      hDSD]
    by_cases hlt : (j : ℕ) < M
    · simp only [hlt, ↓reduceDIte, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp [hlt]
  have hprod_match : (∏ j : Fin N, (X j j).re) =
      ∏ k : Fin M, (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
    let fN : Fin N → ℝ := fun j ↦
      if h : (j : ℕ) < M then 1 + (σ ⟨j, h⟩ ^ 2 / sigmaIDSq) * (S_tilde ⟨j, h⟩ ⟨j, h⟩).re else 1
    let fM : Fin M → ℝ := fun k ↦ 1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re
    have h1 : (∏ j : Fin N, (X j j).re) = ∏ j : Fin N, fN j :=
      Finset.prod_congr rfl fun j _ ↦ hX_diag j
    rw [h1]
    have hbij : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < M), fN j =
        ∏ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < N), fM k := by
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
        (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
        (fun j hj ↦ ?_)
      simp [fN, fM, (Finset.mem_filter.mp hj).2]
    have hN_split : (∏ j : Fin N, fN j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < M), fN j := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
      have hge : ¬ (j : ℕ) < M := fun hlt ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [fN, hge]
    have hM_split : (∏ k : Fin M, fM k) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < N), fM k := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      have hge : N ≤ (k : ℕ) :=
        not_lt.mp fun hlt ↦ hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp [fM, hσ_zero k hge]
    rw [hN_split, hM_split, hbij]
  have hterm_pos : ∀ k : Fin M, 0 < 1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re := by
    intro k
    have hk_nn : 0 ≤ (S_tilde k k).re := (RCLike.nonneg_iff.mp (hS_tilde.diag_nonneg)).1
    positivity
  have hprod_pos : 0 < ∏ k : Fin M, (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re) :=
    Finset.prod_pos fun k _ ↦ hterm_pos k
  rw [achievableRate_def, hdet_eq]
  calc Real.logb 2 X.det.re
      ≤ Real.logb 2 (∏ j : Fin N, (X j j).re) := by
        rw [Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log hX_det_pos hfischer)
          (Real.log_pos one_lt_two).le
    _ = Real.logb 2 (∏ k : Fin M, (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re)) := by
        rw [hprod_match]
    _ = ∑ k : Fin M, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
        rw [Real.logb, Real.log_prod (fun k _ ↦ (hterm_pos k).ne'), Finset.sum_div]
        rfl

/-- Exact rate evaluation for a diagonal covariance `S = V * diagonal p * Vᴴ` aligned with a
unitary SVD `H = U * D * Vᴴ`. -/
theorem achievableRate_unitary_diagonal {N M : ℕ} {H : Matrix (Fin N) (Fin M) ℂ}
    {U : Matrix.unitaryGroup (Fin N) ℂ} {V : Matrix.unitaryGroup (Fin M) ℂ} {σ : Fin M → ℝ}
    (hσ_zero : ∀ k : Fin M, N ≤ (k : ℕ) → σ k = 0)
    (hH : H = (U : Matrix (Fin N) (Fin N) ℂ) *
      (Matrix.of fun (j : Fin N) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ)
    {sigmaIDSq : ℝ} (hsigma : 0 < sigmaIDSq) {p : Fin M → ℝ} (hp : ∀ k, 0 ≤ p k) :
    let S := (V : Matrix (Fin M) (Fin M) ℂ) * Matrix.diagonal (fun k ↦ (p k : ℂ)) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ
    achievableRate H sigmaIDSq S =
      ∑ k : Fin M, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) * p k) := by
  intro S
  let Um : Matrix (Fin N) (Fin N) ℂ := U
  let Vm : Matrix (Fin M) (Fin M) ℂ := V
  let D : Matrix (Fin N) (Fin M) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = (i : ℕ) then (σ i : ℂ) else 0
  have hU_right : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hV_left : Vmᴴ * Vm = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  let P_diag : Matrix (Fin M) (Fin M) ℂ := Matrix.diagonal fun k ↦ (p k : ℂ)
  have hconj : idNoisePlusSignal H sigmaIDSq S =
      Um * (1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (D * P_diag * Dᴴ)) * Umᴴ := by
    rw [idNoisePlusSignal_def, hH]
    have hVSV : Vmᴴ * S * Vm = P_diag := by
      calc Vmᴴ * ((Vm * P_diag) * Vmᴴ) * Vm
          = (Vmᴴ * Vm) * P_diag * (Vmᴴ * Vm) := by simp only [Matrix.mul_assoc]
        _ = P_diag := by rw [hV_left, Matrix.one_mul, Matrix.mul_one]
    have hmul : (Um * D * Vmᴴ) * S * (Um * D * Vmᴴ)ᴴ = Um * (D * P_diag * Dᴴ) * Umᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc ((Um * D) * Vmᴴ) * S * (Vm * (Dᴴ * Umᴴ))
          = Um * (D * (Vmᴴ * S * Vm) * Dᴴ) * Umᴴ := by simp only [Matrix.mul_assoc]
        _ = Um * (D * P_diag * Dᴴ) * Umᴴ := by rw [hVSV]
    rw [hmul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_right,
      Matrix.mul_smul, Matrix.smul_mul]
  let dN : Fin N → ℂ := fun j ↦
    if h : (j : ℕ) < M then ((1 + (σ ⟨j, h⟩ ^ 2 / sigmaIDSq) * p ⟨j, h⟩ : ℝ) : ℂ) else 1
  have hX_diag : 1 + ((1 / sigmaIDSq : ℝ) : ℂ) • (D * P_diag * Dᴴ) = Matrix.diagonal dN := by
    ext j l
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hjl : j = l
    · subst hjl
      simp only [↓reduceIte]
      have hDSD : (D * P_diag * Dᴴ) j j =
          if h : (j : ℕ) < M then ((σ ⟨j, h⟩ ^ 2 * p ⟨j, h⟩ : ℝ) : ℂ) else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, P_diag, Matrix.of_apply,
          Matrix.diagonal_apply]
        by_cases hlt : (j : ℕ) < M
        · simp only [hlt, ↓reduceDIte]
          have hrow : ∀ x : Fin M,
              (∑ x_1 : Fin M, (if (j : ℕ) = (x_1 : ℕ) then (σ x_1 : ℂ) else 0) *
                (if x_1 = x then (p x_1 : ℂ) else 0)) *
                star (if (j : ℕ) = (x : ℕ) then (σ x : ℂ) else 0) =
              if x = ⟨j, hlt⟩ then ((σ ⟨j, hlt⟩ ^ 2 * p ⟨j, hlt⟩ : ℝ) : ℂ) else 0 := by
            intro x
            rw [Finset.sum_eq_single ⟨j, hlt⟩]
            · simp only [↓reduceIte]
              by_cases hx : x = ⟨j, hlt⟩
              · subst hx
                simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal]
                push_cast
                ring
              · have hx' : (j : ℕ) ≠ (x : ℕ) := fun heq ↦ hx (Fin.ext heq.symm)
                simp [hx, hx']
            · intro b _ hb
              have hb' : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hb (Fin.ext heq.symm)
              simp [hb']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · simp only [hlt, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hzero : (∑ x_1 : Fin M,
              (if (j : ℕ) = (x_1 : ℕ) then (σ x_1 : ℂ) else 0) *
              (if x_1 = x then (p x_1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hb' : (j : ℕ) ≠ (b : ℕ) := fun heq ↦ hlt (heq ▸ b.isLt)
            simp [hb']
          rw [hzero, zero_mul]
      rw [hDSD]
      dsimp only [dN]
      by_cases hlt : (j : ℕ) < M
      · simp only [hlt, ↓reduceDIte]
        push_cast
        ring
      · simp [hlt]
    · simp only [hjl, ↓reduceIte, zero_add]
      have hDSD_off : (D * P_diag * Dᴴ) j l = 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, D, P_diag, Matrix.of_apply,
          Matrix.diagonal_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hlx : (l : ℕ) = (x : ℕ)
        · have hjx : (j : ℕ) ≠ (x : ℕ) := fun heq ↦ hjl (Fin.ext (heq.trans hlx.symm))
          have h0 : (∑ x_1 : Fin M,
              (if (j : ℕ) = (x_1 : ℕ) then (σ x_1 : ℂ) else 0) *
              (if x_1 = x then (p x_1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hbx : b = x
            · subst hbx; simp [hjx]
            · simp [hbx]
          rw [h0, zero_mul]
        · simp [hlx]
      rw [hDSD_off, mul_zero]
  have hdet_eq : (idNoisePlusSignal H sigmaIDSq S).det.re =
      ∏ k : Fin M, (1 + (σ k ^ 2 / sigmaIDSq) * p k) := by
    rw [hconj, det_unitary_conj U _, hX_diag, Matrix.det_diagonal]
    have hprod_c : (∏ j : Fin N, dN j) =
        ((∏ k : Fin M, (1 + (σ k ^ 2 / sigmaIDSq) * p k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      let fN : Fin N → ℂ := dN
      let fM : Fin M → ℂ := fun k ↦ ((1 + (σ k ^ 2 / sigmaIDSq) * p k : ℝ) : ℂ)
      change (∏ j : Fin N, fN j) = ∏ k : Fin M, fM k
      have hbij : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < M), fN j =
          ∏ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < N), fM k := by
        refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))
          (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
          (fun j hj ↦ ?_)
        simp [fN, fM, dN, (Finset.mem_filter.mp hj).2]
      have hN_split : (∏ j : Fin N, fN j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < M), fN j := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
        have hge : ¬ (j : ℕ) < M :=
          fun hlt ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [fN, dN, hge]
      have hM_split : (∏ k : Fin M, fM k) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin M ↦ (k : ℕ) < N), fM k := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
        have hge : N ≤ (k : ℕ) :=
          not_lt.mp fun hlt ↦ hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [fM, hσ_zero k hge]
      rw [hN_split, hM_split, hbij]
    rw [hprod_c, Complex.ofReal_re]
  have hterm_pos : ∀ k : Fin M, 0 < 1 + (σ k ^ 2 / sigmaIDSq) * p k := by
    intro k; have := hp k; positivity
  rw [achievableRate_def, hdet_eq, Real.logb,
    Real.log_prod (fun k _ ↦ (hterm_pos k).ne'), Finset.sum_div]
  rfl

end RectangularSVD

/-! ### Section III-A: Three Vertices of the Pareto Boundary -/

section Vertices

/-- Canonical SVD right-singular matrix `V` chosen from `exists_unitary_rect_svd` for `H_ID`. -/
noncomputable def idRightUnitary {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ) :
    Matrix.unitaryGroup (Fin M) ℂ :=
  (exists_unitary_rect_svd H_ID).choose_spec.choose

/-- Positive-singular-value index set `{k : Fin M | 0 < σ_k(H_ID)}`. -/
noncomputable def idPosSingularSet {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ) :
    Finset (Fin M) :=
  Finset.univ.filter fun k : Fin M ↦ 0 < (Matrix.toEuclideanLin H_ID).singularValues k

/-- Water-filling power allocation `p_k` for the R-max vertex (`0` when `H_ID = 0` or `P ≤ 0` or
`σ_k = 0`). -/
noncomputable def rmaxWaterfillingPower {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq P : ℝ) (k : Fin M) : ℝ :=
  if h : (idPosSingularSet H_ID).Nonempty ∧ 0 < sigmaIDSq ∧ 0 < P then
    let s := idPosSingularSet H_ID
    let g : Fin M → ℝ := fun j ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq
    let lam := Classical.choose
      (Optimization.existsUnique_waterLevel (s := s) (w := fun _ ↦ 1) (g := g)
        h.1 (fun _ _ ↦ zero_lt_one)
        (fun _ hj ↦ div_pos (sq_pos_of_pos (Finset.mem_filter.mp hj).2) h.2.1) h.2.2).exists
    if k ∈ s then Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k else 0
  else 0

private lemma exists_id_waterLevel {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq P : ℝ} (h : (idPosSingularSet H_ID).Nonempty ∧ 0 < sigmaIDSq ∧ 0 < P) :
    ∃ lam : ℝ, 0 < lam ∧
      Optimization.waterLevelTotal (fun _ ↦ 1)
        (fun (j : Fin M) ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq)
        (idPosSingularSet H_ID) lam = P :=
  (Optimization.existsUnique_waterLevel (s := idPosSingularSet H_ID) (w := fun _ ↦ 1)
    (g := fun (j : Fin M) ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq)
    h.1 (fun _ _ ↦ zero_lt_one)
    (fun _ hj ↦ div_pos (sq_pos_of_pos (Finset.mem_filter.mp hj).2) h.2.1) h.2.2).exists

/-- Optimal transmit covariance `S_ID = V diag(p_1, ..., p_M) Vᴴ` at the R-max vertex,
constructed via SVD of `H_ID` and water-filling power allocation. -/
noncomputable def rmaxCov {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq P : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (idRightUnitary H_ID : Matrix (Fin M) (Fin M) ℂ) *
    Matrix.diagonal (fun k ↦ (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ)) *
    (idRightUnitary H_ID : Matrix (Fin M) (Fin M) ℂ)ᴴ

lemma rmaxWaterfillingPower_nonneg {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq P : ℝ) (k : Fin M) : 0 ≤ rmaxWaterfillingPower H_ID sigmaIDSq P k := by
  dsimp only [rmaxWaterfillingPower]
  split_ifs with h hk
  · exact Optimization.waterfillingAlloc_nonneg _ _ _ k
  · exact le_rfl
  · exact le_rfl

/-- Positive semidefiniteness of `rmaxCov`. -/
theorem posSemidef_rmaxCov {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq P : ℝ) : (rmaxCov H_ID sigmaIDSq P).PosSemidef := by
  have hdiag : (Matrix.diagonal fun k : Fin M ↦
      (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact RCLike.ofReal_nonneg.mpr (rmaxWaterfillingPower_nonneg H_ID sigmaIDSq P k)
  simpa [rmaxCov, Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (idRightUnitary H_ID : Matrix (Fin M) (Fin M) ℂ)

/-- Trace budget bound `Re tr(S_ID) ≤ P` for `0 ≤ P`. -/
theorem trace_rmaxCov_le {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (sigmaIDSq : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ((rmaxCov H_ID sigmaIDSq P).trace).re ≤ P := by
  let V : Matrix (Fin M) (Fin M) ℂ := idRightUnitary H_ID
  let Dp : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal fun k ↦ (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ)
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (idRightUnitary H_ID).property
  have htr : (rmaxCov H_ID sigmaIDSq P).trace =
      ∑ k : Fin M, (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ) := by
    calc (rmaxCov H_ID sigmaIDSq P).trace
        = ((V * Dp) * Vᴴ).trace := rfl
      _ = (Vᴴ * (V * Dp)).trace := Matrix.trace_mul_comm (V * Dp) Vᴴ
      _ = ((Vᴴ * V) * Dp).trace := by rw [← Matrix.mul_assoc]
      _ = Dp.trace := by rw [hV, Matrix.one_mul]
      _ = ∑ k : Fin M, (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ) := Matrix.trace_diagonal _
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
  dsimp only [rmaxWaterfillingPower]
  split_ifs with h
  · let s := idPosSingularSet H_ID
    let g : Fin M → ℝ := fun j ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq
    let lam := Classical.choose (exists_id_waterLevel H_ID h)
    have hlam := Classical.choose_spec (exists_id_waterLevel H_ID h)
    have hsum : (∑ k : Fin M, if k ∈ s then
        Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k else 0) =
        ∑ k ∈ s, Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp
    rw [hsum, Optimization.sum_waterfillingAlloc, hlam.2]
  · simpa using hP

/-- When `H_ID ≠ 0`, `0 < σ_ID²`, and `0 < P`, the R-max covariance uses the full power budget
`Re tr(S_ID) = P`. -/
theorem trace_rmaxCov_eq_of_ne_zero {NID M : ℕ} {H_ID : Matrix (Fin NID) (Fin M) ℂ}
    (hH : H_ID ≠ 0) {sigmaIDSq P : ℝ} (hsigma : 0 < sigmaIDSq) (hP : 0 < P) :
    ((rmaxCov H_ID sigmaIDSq P).trace).re = P := by
  have hs_ne : (idPosSingularSet H_ID).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ k : Fin M, (Matrix.toEuclideanLin H_ID).singularValues k = 0 := by
      intro k
      have hk_not : k ∉ idPosSingularSet H_ID := hemp ▸ Finset.notMem_empty k
      simp only [idPosSingularSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      exact le_antisymm hk_not ((Matrix.toEuclideanLin H_ID).singularValues_nonneg k)
    obtain ⟨U, V, hsvd⟩ := exists_unitary_rect_svd H_ID
    have hD0 : (Matrix.of fun (j : Fin NID) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then
          ((Matrix.toEuclideanLin H_ID).singularValues (i : ℕ) : ℂ)
        else 0) = 0 := by
      ext j i
      simp [h0 i]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul] at hsvd
    exact hH hsvd
  let V : Matrix (Fin M) (Fin M) ℂ := idRightUnitary H_ID
  let Dp : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.diagonal fun k ↦ (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ)
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (idRightUnitary H_ID).property
  have htr : (rmaxCov H_ID sigmaIDSq P).trace =
      ∑ k : Fin M, (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ) := by
    calc (rmaxCov H_ID sigmaIDSq P).trace
        = ((V * Dp) * Vᴴ).trace := rfl
      _ = (Vᴴ * (V * Dp)).trace := Matrix.trace_mul_comm (V * Dp) Vᴴ
      _ = ((Vᴴ * V) * Dp).trace := by rw [← Matrix.mul_assoc]
      _ = ∑ k : Fin M, (rmaxWaterfillingPower H_ID sigmaIDSq P k : ℂ) := by
          rw [hV, Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hcond : (idPosSingularSet H_ID).Nonempty ∧ 0 < sigmaIDSq ∧ 0 < P := ⟨hs_ne, hsigma, hP⟩
  dsimp only [rmaxWaterfillingPower]
  simp only [hcond, and_self, ↓reduceDIte]
  let s := idPosSingularSet H_ID
  let g : Fin M → ℝ := fun j ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq
  let lam := Classical.choose (exists_id_waterLevel H_ID hcond)
  have hlam := Classical.choose_spec (exists_id_waterLevel H_ID hcond)
  have hsum : (∑ k : Fin M, if k ∈ s then
      Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k else 0) =
      ∑ k ∈ s, Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k := by
    rw [← Finset.sum_filter]
    congr 1; ext k; simp
  rw [hsum, Optimization.sum_waterfillingAlloc, hlam.2]

/-- Global optimality of `rmaxCov` at the R-max vertex: `S_ID` maximizes
`achievableRate H_ID sigmaIDSq` over all `{S | S.PosSemidef ∧ (S.trace).re ≤ P}`. -/
theorem isMaxOn_achievableRate_rmaxCov {NID M : ℕ} (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    {sigmaIDSq P : ℝ} (hsigma : 0 < sigmaIDSq) (hP : 0 ≤ P) :
    IsMaxOn (achievableRate H_ID sigmaIDSq)
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P}
      (rmaxCov H_ID sigmaIDSq P) := by
  let U : Matrix.unitaryGroup (Fin NID) ℂ := (exists_unitary_rect_svd H_ID).choose
  let V : Matrix.unitaryGroup (Fin M) ℂ := idRightUnitary H_ID
  have hsvd : H_ID = (U : Matrix (Fin NID) (Fin NID) ℂ) *
      (Matrix.of fun (j : Fin NID) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then
          ((Matrix.toEuclideanLin H_ID).singularValues (i : ℕ) : ℂ)
        else 0) *
      (V : Matrix (Fin M) (Fin M) ℂ)ᴴ :=
    (exists_unitary_rect_svd H_ID).choose_spec.choose_spec
  let σ : Fin M → ℝ := fun k ↦ (Matrix.toEuclideanLin H_ID).singularValues k
  have hσ_zero : ∀ k : Fin M, NID ≤ (k : ℕ) → σ k = 0 := by
    intro k hk
    apply (Matrix.toEuclideanLin H_ID).singularValues_of_finrank_le_right
    simpa [finrank_euclideanSpace_fin] using hk
  intro S ⟨hS, htrS⟩
  have hS_ub := achievableRate_le_sum_logb_diag_unitary hσ_zero hsvd hsigma hS
  have hSID_eq := achievableRate_unitary_diagonal hσ_zero hsvd hsigma
    (rmaxWaterfillingPower_nonneg H_ID sigmaIDSq P)
  change achievableRate H_ID sigmaIDSq S ≤ achievableRate H_ID sigmaIDSq (rmaxCov H_ID sigmaIDSq P)
  dsimp only [rmaxCov]
  rw [hSID_eq]
  refine hS_ub.trans ?_
  let S_tilde := (V : Matrix (Fin M) (Fin M) ℂ)ᴴ * S * (V : Matrix (Fin M) (Fin M) ℂ)
  have hS_tilde : S_tilde.PosSemidef := by
    simpa [S_tilde, Matrix.mul_assoc] using
      hS.conjTranspose_mul_mul_same (V : Matrix (Fin M) (Fin M) ℂ)
  have htr_tilde : (S_tilde.trace).re = (S.trace).re := by
    have hV : (V : Matrix (Fin M) (Fin M) ℂ) * (V : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp V.property
    have hcyc : S_tilde.trace = S.trace := by
      calc S_tilde.trace
          = (((V : Matrix (Fin M) (Fin M) ℂ)ᴴ * S) *
              (V : Matrix (Fin M) (Fin M) ℂ)).trace := rfl
        _ = ((V : Matrix (Fin M) (Fin M) ℂ) *
              ((V : Matrix (Fin M) (Fin M) ℂ)ᴴ * S)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((V : Matrix (Fin M) (Fin M) ℂ) *
              (V : Matrix (Fin M) (Fin M) ℂ)ᴴ) * S).trace := by
            rw [← Matrix.mul_assoc]
        _ = S.trace := by rw [hV, Matrix.one_mul]
    rw [hcyc]
  let s := idPosSingularSet H_ID
  have hsum_S : (∑ k : Fin M, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re)) =
      ∑ k ∈ s, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) * (S_tilde k k).re) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
    have hk_le : σ k ≤ 0 := by
      simpa [s, idPosSingularSet] using hk_not
    have hk_zero : σ k = 0 :=
      le_antisymm hk_le ((Matrix.toEuclideanLin H_ID).singularValues_nonneg k)
    simp [hk_zero]
  have hsum_ID : (∑ k : Fin M, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) *
      rmaxWaterfillingPower H_ID sigmaIDSq P k)) =
      ∑ k ∈ s, Real.logb 2 (1 + (σ k ^ 2 / sigmaIDSq) *
        rmaxWaterfillingPower H_ID sigmaIDSq P k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
    have hk_le : σ k ≤ 0 := by
      simpa [s, idPosSingularSet] using hk_not
    have hk_zero : σ k = 0 :=
      le_antisymm hk_le ((Matrix.toEuclideanLin H_ID).singularValues_nonneg k)
    simp [hk_zero]
  rw [hsum_S, hsum_ID]
  by_cases hs_ne : s.Nonempty
  · rcases eq_or_lt_of_le hP with rfl | hP_pos
    · have hdiag_zero : ∀ k ∈ s, (S_tilde k k).re = 0 := by
        have hsum_nn : ∑ k : Fin M, (S_tilde k k).re ≤ 0 := by
          have htr_sum : (S_tilde.trace).re = ∑ k : Fin M, (S_tilde k k).re := by
            simp [Matrix.trace, Complex.re_sum]
          linarith
        intro k _
        have hk_nn : 0 ≤ (S_tilde k k).re := (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1
        have hk_le : (S_tilde k k).re ≤ ∑ j : Fin M, (S_tilde j j).re :=
          Finset.single_le_sum
            (fun j _ ↦ show 0 ≤ (S_tilde j j).re from (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1)
            (Finset.mem_univ k)
        linarith
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [hdiag_zero k hk, mul_zero, add_zero, Real.logb_one]
      have hp_nn : 0 ≤ rmaxWaterfillingPower H_ID sigmaIDSq 0 k :=
        rmaxWaterfillingPower_nonneg H_ID sigmaIDSq 0 k
      exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg (sq_nonneg _) hsigma.le) hp_nn))
    · have hcond : (idPosSingularSet H_ID).Nonempty ∧ 0 < sigmaIDSq ∧ 0 < P :=
        ⟨hs_ne, hsigma, hP_pos⟩
      let g : Fin M → ℝ := fun j ↦ σ j ^ 2 / sigmaIDSq
      let lam := Classical.choose (exists_id_waterLevel H_ID hcond)
      have hlam := Classical.choose_spec (exists_id_waterLevel H_ID hcond)
      have hwf_opt := Optimization.isMaxOn_waterfillingAlloc_logb (w := fun _ ↦ 1) (g := g)
        (s := s) (P := P) (lam := lam) (fun _ _ ↦ zero_lt_one)
        (fun _ hj ↦ div_pos (sq_pos_of_pos (Finset.mem_filter.mp hj).2) hsigma) hlam.1 hlam.2
      have hq_feas : (fun k ↦ (S_tilde k k).re) ∈
          {p : Fin M → ℝ | (∀ k ∈ s, 0 ≤ p k) ∧ ∑ k ∈ s, p k ≤ P} := by
        refine ⟨fun k _ ↦ (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1, ?_⟩
        have hsub : ∑ k ∈ s, (S_tilde k k).re ≤ ∑ k : Fin M, (S_tilde k k).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            fun k _ _ ↦ (RCLike.nonneg_iff.mp hS_tilde.diag_nonneg).1
        have htr_sum : (S_tilde.trace).re = ∑ k : Fin M, (S_tilde k k).re := by
          simp [Matrix.trace, Complex.re_sum]
        linarith
      have hle := hwf_opt hq_feas
      simp only [one_mul] at hle
      refine hle.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hpk : rmaxWaterfillingPower H_ID sigmaIDSq P k =
          Optimization.waterfillingAlloc (fun _ ↦ 1) g lam k := by
        dsimp only [rmaxWaterfillingPower]
        split_ifs
        rfl
      rw [hpk]
  · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
    simp [hs_ne]

/-- Explicit SVD + water-filling structure theorem for `rmaxCov`: when `H_ID ≠ 0`, `0 < σ_ID²`,
and `0 < P`, there exist unitary `U, V`, singular values `σ`, and a unique water level `λ > 0`
such that `H_ID = U D Vᴴ` and `rmaxCov = V diag(p) Vᴴ` with `p_k = max(0, 1/λ - σ_ID² / σ_k²)`
for `σ_k > 0` and `p_k = 0` for `σ_k = 0`. -/
theorem exists_svd_waterfilling_rmaxCov {NID M : ℕ} {H_ID : Matrix (Fin NID) (Fin M) ℂ}
    (hH : H_ID ≠ 0) {sigmaIDSq P : ℝ} (hsigma : 0 < sigmaIDSq) (hP : 0 < P) :
    ∃ (U : Matrix.unitaryGroup (Fin NID) ℂ) (V : Matrix.unitaryGroup (Fin M) ℂ) (lam : ℝ),
      0 < lam ∧
      H_ID = (U : Matrix (Fin NID) (Fin NID) ℂ) *
        (Matrix.of fun (j : Fin NID) (i : Fin M) ↦
          if (j : ℕ) = (i : ℕ) then
            ((Matrix.toEuclideanLin H_ID).singularValues (i : ℕ) : ℂ)
          else 0) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ ∧
      rmaxCov H_ID sigmaIDSq P = (V : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun k : Fin M ↦
          if 0 < (Matrix.toEuclideanLin H_ID).singularValues k then
            ((max 0 (1 / lam - sigmaIDSq /
              (Matrix.toEuclideanLin H_ID).singularValues k ^ 2) : ℝ) : ℂ)
          else 0) *
        (V : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
  have hs_ne : (idPosSingularSet H_ID).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∀ k : Fin M, (Matrix.toEuclideanLin H_ID).singularValues k = 0 := by
      intro k
      have hk_not : k ∉ idPosSingularSet H_ID := hemp ▸ Finset.notMem_empty k
      simp only [idPosSingularSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk_not
      exact le_antisymm hk_not ((Matrix.toEuclideanLin H_ID).singularValues_nonneg k)
    obtain ⟨U, V, hsvd⟩ := exists_unitary_rect_svd H_ID
    have hD0 : (Matrix.of fun (j : Fin NID) (i : Fin M) ↦
        if (j : ℕ) = (i : ℕ) then
          ((Matrix.toEuclideanLin H_ID).singularValues (i : ℕ) : ℂ)
        else 0) = 0 := by
      ext j i; simp [h0 i]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul] at hsvd
    exact hH hsvd
  let U : Matrix.unitaryGroup (Fin NID) ℂ := (exists_unitary_rect_svd H_ID).choose
  let V : Matrix.unitaryGroup (Fin M) ℂ := idRightUnitary H_ID
  have hsvd := (exists_unitary_rect_svd H_ID).choose_spec.choose_spec
  have hcond : (idPosSingularSet H_ID).Nonempty ∧ 0 < sigmaIDSq ∧ 0 < P := ⟨hs_ne, hsigma, hP⟩
  let g : Fin M → ℝ := fun j ↦ (Matrix.toEuclideanLin H_ID).singularValues j ^ 2 / sigmaIDSq
  let lam := Classical.choose (exists_id_waterLevel H_ID hcond)
  have hlam := Classical.choose_spec (exists_id_waterLevel H_ID hcond)
  refine ⟨U, V, lam, hlam.1, hsvd, ?_⟩
  dsimp only [rmaxCov, rmaxWaterfillingPower]
  congr 2
  congr 1
  ext k
  by_cases hk : 0 < (Matrix.toEuclideanLin H_ID).singularValues k
  · have hks : k ∈ idPosSingularSet H_ID := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    split_ifs
    rw [Optimization.waterfillingAlloc_def]
    dsimp only [lam, g]
    rw [one_div_div]
  · have hks : k ∉ idPosSingularSet H_ID := by simp [idPosSingularSet, hk]
    split_ifs
    rfl

/-- The R-max vertex `(CRB_ID, R_max, E_ID)` of the C-R-E Pareto boundary. -/
noncomputable def rmaxVertex {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P : ℝ) : ℝ × ℝ × ℝ :=
  let S_ID := rmaxCov H_ID sigmaIDSq P
  (crb NS M theta alpha L sigmaSSq S_ID,
    achievableRate H_ID sigmaIDSq S_ID,
    harvestedEnergy H_EH S_ID)

/-- Dominant right singular vector `v_max ∈ ℂ^M` of `H_EH` (the index-`0` right singular vector of
`Matrix.toEuclideanLin H_EH` when `0 < M`, and `0` when `M = 0`). -/
noncomputable def dominantRightSingularVec {NEH M : ℕ}
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) : Fin M → ℂ :=
  if hM : 0 < M then
    ((Matrix.toEuclideanLin H_EH).rightSingularBasis
      ⟨0, by simpa [finrank_euclideanSpace_fin] using hM⟩).ofLp
  else 0

private lemma star_dotProduct_ofLp_eq_inner {M : ℕ} (x y : EuclideanSpace ℂ (Fin M)) :
    star x.ofLp ⬝ᵥ y.ofLp = inner ℂ x y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma star_mulVec_dotProduct_mulVec {N M : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (u : Fin M → ℂ) :
    star (H *ᵥ u) ⬝ᵥ (H *ᵥ u) = star u ⬝ᵥ ((Hᴴ * H) *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Unit Euclidean norm `v_max^H v_max = 1` of the dominant right singular vector when `0 < M`. -/
@[simp]
theorem star_dotProduct_dominantRightSingularVec {NEH M : ℕ} (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) :
    star (dominantRightSingularVec H_EH) ⬝ᵥ dominantRightSingularVec H_EH = 1 := by
  dsimp only [dominantRightSingularVec]
  simp only [hM, ↓reduceDIte]
  rw [star_dotProduct_ofLp_eq_inner, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one]
  simp

/-- Optimal rank-one transmit covariance `S_EH = P v_max v_max^H` at the E-max vertex. -/
noncomputable def emaxCov {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (P : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  ((P : ℝ) : ℂ) •
    Matrix.vecMulVec (dominantRightSingularVec H_EH) (star (dominantRightSingularVec H_EH))

/-- Positive semidefiniteness of `emaxCov` for `0 ≤ P`. -/
theorem posSemidef_emaxCov {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    {P : ℝ} (hP : 0 ≤ P) : (emaxCov H_EH P).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (RCLike.ofReal_nonneg.mpr hP)

/-- Exact trace `Re tr(S_EH) = P` when `0 < M`. -/
theorem trace_emaxCov_eq {NEH M : ℕ} (hM : 0 < M) (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (P : ℝ) :
    ((emaxCov H_EH P).trace).re = P := by
  dsimp only [emaxCov]
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    star_dotProduct_dominantRightSingularVec hM H_EH, mul_one, Complex.ofReal_re]

/-- Exact maximum harvested energy `E(S_EH) = P · σ_max(H_EH)²` when `0 < M`. -/
theorem harvestedEnergy_emaxCov_eq {NEH M : ℕ} (hM : 0 < M)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (P : ℝ) :
    harvestedEnergy H_EH (emaxCov H_EH P) =
      P * (Matrix.toEuclideanLin H_EH).singularValues 0 ^ 2 := by
  rw [harvestedEnergy_eq_re_trace_gram]
  dsimp only [emaxCov]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [Matrix.trace_mul_comm (H_EHᴴ * H_EH), trace_vecMulVec_mul]
  let T := Matrix.toEuclideanLin H_EH
  let idx : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))) :=
    ⟨0, by simpa [finrank_euclideanSpace_fin] using hM⟩
  let v₀ := T.rightSingularBasis idx
  have hv₀ : dominantRightSingularVec H_EH = v₀.ofLp := by
    dsimp only [dominantRightSingularVec, v₀, idx, T]
    simp only [hM, ↓reduceDIte]
  rw [hv₀, ← star_mulVec_dotProduct_mulVec]
  have hTv₀ : (T v₀).ofLp = H_EH *ᵥ v₀.ofLp := by
    ext i
    simp [T, Matrix.toLpLin_apply]
  rw [← hTv₀, star_dotProduct_ofLp_eq_inner, ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq, T.norm_apply_rightSingularBasis idx]

/-- Global optimality of `emaxCov` at the E-max vertex: `S_EH = P v_max v_max^H` maximizes
`harvestedEnergy H_EH` over all `{S | S.PosSemidef ∧ (S.trace).re ≤ P}`. -/
theorem isMaxOn_harvestedEnergy_emaxCov {NEH M : ℕ} (H_EH : Matrix (Fin NEH) (Fin M) ℂ)
    (P : ℝ) :
    IsMaxOn (harvestedEnergy H_EH)
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef ∧ (S.trace).re ≤ P}
      (emaxCov H_EH P) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · intro S ⟨_, _⟩
    have hS0 : S = 0 := Subsingleton.elim S 0
    have hE0 : emaxCov H_EH P = 0 := Subsingleton.elim _ 0
    change harvestedEnergy H_EH S ≤ harvestedEnergy H_EH (emaxCov H_EH P)
    rw [hS0, hE0]
  · intro S ⟨hS, htrS⟩
    change harvestedEnergy H_EH S ≤ harvestedEnergy H_EH (emaxCov H_EH P)
    rw [harvestedEnergy_emaxCov_eq hM H_EH P, harvestedEnergy_eq_re_trace_gram]
    obtain ⟨Q, d, hd_nn, hS_eq⟩ := hS.exists_unitary_mul_diagonal_mul_conjTranspose
    let Qm : Matrix (Fin M) (Fin M) ℂ := Q
    let q : Fin M → (Fin M → ℂ) := fun i r ↦ Qm r i
    have hQ_left : Qmᴴ * Qm = 1 := Matrix.mem_unitaryGroup_iff'.mp Q.property
    have hsum_d : ∑ i : Fin M, d i = (S.trace).re := by
      have htr : S.trace = ∑ i : Fin M, (d i : ℂ) := by
        calc S.trace
            = ((Qm * Matrix.diagonal (fun i ↦ (d i : ℂ))) * Qmᴴ).trace := by
              rw [hS_eq]
              rfl
          _ = (Qmᴴ * (Qm * Matrix.diagonal (fun i ↦ (d i : ℂ)))).trace :=
              Matrix.trace_mul_comm _ Qmᴴ
          _ = ((Qmᴴ * Qm) * Matrix.diagonal (fun i ↦ (d i : ℂ))).trace := by
              rw [← Matrix.mul_assoc]
          _ = ∑ i : Fin M, (d i : ℂ) := by
              rw [hQ_left, Matrix.one_mul, Matrix.trace_diagonal]
      rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hS_sum : S = ∑ i : Fin M, ((d i : ℝ) : ℂ) • Matrix.vecMulVec (q i) (star (q i)) := by
      rw [hS_eq]
      ext r c
      change ((Qm * Matrix.diagonal fun i ↦ (d i : ℂ)) * Qmᴴ) r c = _
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp only [q, ↓reduceIte]
        ring
      · intro j _ hji
        simp [hji.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    let T := Matrix.toEuclideanLin H_EH
    have hray : ∀ i : Fin M,
        (star (q i) ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ (q i))).re ≤ T.singularValues 0 ^ 2 := by
      intro i
      let xi : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (q i)
      have hxi_norm : ‖xi‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← star_dotProduct_ofLp_eq_inner]
        have hdot : star (q i) ⬝ᵥ (q i) = (Qmᴴ * Qm) i i := by
          simp [q, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
        change (star (q i) ⬝ᵥ (q i)).re = 1
        rw [hdot, hQ_left, Matrix.one_apply_eq, Complex.one_re]
      have hTxi_norm : (star (q i) ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ (q i))).re = ‖T xi‖ ^ 2 := by
        rw [← star_mulVec_dotProduct_mulVec]
        have hTxi : (T xi).ofLp = H_EH *ᵥ (q i) := by
          ext r; simp [T, xi, Matrix.toLpLin_apply]
        rw [← hTxi, star_dotProduct_ofLp_eq_inner, ← RCLike.re_eq_complex_re,
          inner_self_eq_norm_sq]
      rw [hTxi_norm]
      have hquad : ‖T xi‖ ^ 2 = RCLike.re (inner ℂ ((LinearMap.adjoint T ∘ₗ T) xi) xi) := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
      rw [hquad, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
        (LinearMap.adjoint T ∘ₗ T) T.rightSingularBasis T.adjoint_comp_self_rightSingularBasis xi]
      have hparseval : ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))),
          ‖T.rightSingularBasis.repr xi j‖ ^ 2 = 1 := by
        rw [← hxi_norm]
        simp_rw [T.rightSingularBasis.repr_apply_apply]
        exact T.rightSingularBasis.sum_sq_norm_inner_right xi
      calc ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))),
            T.singularValues j ^ 2 * ‖T.rightSingularBasis.repr xi j‖ ^ 2
          ≤ ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))),
              T.singularValues 0 ^ 2 * ‖T.rightSingularBasis.repr xi j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (T.sq_singularValues_antitone (Nat.zero_le j))
              (sq_nonneg _)
        _ = T.singularValues 0 ^ 2 *
              ∑ j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin M))),
                ‖T.rightSingularBasis.repr xi j‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = T.singularValues 0 ^ 2 := by rw [hparseval, mul_one]
    have htr_expand : (H_EHᴴ * H_EH * S).trace.re =
        ∑ i : Fin M, d i * (star (q i) ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ (q i))).re := by
      conv_lhs => rw [hS_sum]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        Matrix.trace_mul_comm (H_EHᴴ * H_EH), trace_vecMulVec_mul]
    rw [htr_expand]
    calc ∑ i : Fin M, d i * (star (q i) ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ (q i))).re
        ≤ ∑ i : Fin M, d i * T.singularValues 0 ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hray i) (hd_nn i)
      _ = (∑ i : Fin M, d i) * T.singularValues 0 ^ 2 := by rw [← Finset.sum_mul]
      _ = (S.trace).re * T.singularValues 0 ^ 2 := by rw [hsum_d]
      _ ≤ P * T.singularValues 0 ^ 2 :=
          mul_le_mul_of_nonneg_right htrS (sq_nonneg _)

/-- The E-max vertex `(CRB_EH, R_EH, E_max)` of the C-R-E Pareto boundary. -/
noncomputable def emaxVertex {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P : ℝ) : ℝ × ℝ × ℝ :=
  let S_EH := emaxCov H_EH P
  (crb NS M theta alpha L sigmaSSq S_EH,
    achievableRate H_ID sigmaIDSq S_EH,
    harvestedEnergy H_EH S_EH)

/-- Optimal transmit covariance `S_S = (P / M) a_t(θ)† a_t(θ)^T` at the C-min vertex
(globally minimizing CRB whenever `M < N_S`). -/
noncomputable def cminCov (M : ℕ) (theta P : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  ((P / (M : ℝ) : ℝ) : ℂ) •
    Matrix.vecMulVec (star (transmitSteering M theta)) (transmitSteering M theta)

private lemma vecMulVec_mulVec {M : ℕ} (u v w : Fin M → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_left_comm, mul_comm, Finset.mul_sum]

/-- Positive semidefiniteness of `cminCov` for `0 ≤ P`. -/
theorem posSemidef_cminCov (M : ℕ) (theta : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    (cminCov M theta P).PosSemidef := by
  have hvec : (Matrix.vecMulVec (star (transmitSteering M theta))
      (transmitSteering M theta)).PosSemidef := by
    simpa [star_star] using
      Matrix.posSemidef_vecMulVec_self_star (star (transmitSteering M theta))
  exact hvec.smul (RCLike.ofReal_nonneg.mpr (div_nonneg hP (Nat.cast_nonneg M)))

/-- Exact trace `Re tr(S_S) = P` when `0 < M`. -/
theorem trace_cminCov_eq {M : ℕ} (hM : 0 < M) (theta P : ℝ) :
    ((cminCov M theta P).trace).re = P := by
  dsimp only [cminCov]
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_vecMulVec]
  have hnorm : star (transmitSteering M theta) ⬝ᵥ transmitSteering M theta = (M : ℂ) := by
    rw [transmitSteering_def, star_dotProduct_steeringVec]
  rw [hnorm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]

/-- Target illumination power `Re tr(A^H A S_S) = N_S · M · P` at `cminCov`. -/
theorem re_trace_targetResponse_gram_mul_cminCov (NS : ℕ) {M : ℕ} (hM : 0 < M)
    (theta P : ℝ) :
    (((targetResponse NS M theta)ᴴ * targetResponse NS M theta *
      cminCov M theta P).trace).re = (NS : ℝ) * (M : ℝ) * P := by
  rw [re_trace_targetResponse_gram_mul]
  dsimp only [cminCov]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hnorm : star (star (transmitSteering M theta)) ⬝ᵥ star (transmitSteering M theta) =
      (M : ℂ) := by
    rw [star_star, dotProduct_comm, transmitSteering_def, star_dotProduct_steeringVec]
  have hvec : Matrix.vecMulVec (star (transmitSteering M theta)) (transmitSteering M theta) *ᵥ
      star (transmitSteering M theta) = ((M : ℂ) • star (transmitSteering M theta)) := by
    rw [vecMulVec_mulVec]
    have h1 : transmitSteering M theta ⬝ᵥ star (transmitSteering M theta) = (M : ℂ) := by
      rw [dotProduct_comm, transmitSteering_def, star_dotProduct_steeringVec]
    rw [h1]
  rw [hvec, dotProduct_smul, hnorm, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]

/-- Exact Fisher-information denominator `crbDenom` at `cminCov`. -/
theorem crbDenom_cminCov_eq (NS : ℕ) {M : ℕ} (hM : 0 < M) (theta P : ℝ) :
    crbDenom NS M theta (cminCov M theta P) =
      ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2) *
        ((M : ℝ) * P) ^ 2 := by
  rw [crbDenom_eq_ula_decomp]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hq11 : (star (star (transmitSteering M theta)) ⬝ᵥ
      (cminCov M theta P *ᵥ star (transmitSteering M theta))).re = (M : ℝ) * P := by
    dsimp only [cminCov]
    rw [Matrix.smul_mulVec, vecMulVec_mulVec]
    have h1 : transmitSteering M theta ⬝ᵥ star (transmitSteering M theta) = (M : ℂ) := by
      rw [dotProduct_comm, transmitSteering_def, star_dotProduct_steeringVec]
    have h2 : star (star (transmitSteering M theta)) ⬝ᵥ star (transmitSteering M theta) =
        (M : ℂ) := by
      rw [star_star, h1]
    rw [h1, dotProduct_smul, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hM_ne]
  have horth : transmitSteering M theta ⬝ᵥ star (steeringVecDeriv M theta) = 0 := by
    have h := congrArg star (star_dotProduct_steeringVecDeriv M theta)
    simpa [transmitSteering_def, dotProduct, mul_comm] using h
  have hmulVec_dot : cminCov M theta P *ᵥ star (steeringVecDeriv M theta) = 0 := by
    dsimp only [cminCov]
    rw [Matrix.smul_mulVec, vecMulVec_mulVec, horth, zero_smul, smul_zero]
  rw [hq11, hmulVec_dot, dotProduct_zero, dotProduct_zero, Complex.zero_re,
    Complex.normSq_zero, mul_zero, sub_zero, mul_zero, add_zero]

/-- Exact minimum Cramér–Rao bound `CRB(S_S)` at the C-min vertex:
`CRB_min = 6 σ_S² / (|α|² L N_S M (N_S² - 1) (π cos θ)² P)`. -/
theorem crb_cminCov_eq {NS M L : ℕ} (hNS : 1 < NS) (hM : 0 < M) (hL : 0 < L)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P : ℝ} (hP : 0 < P) :
    crb NS M theta alpha L sigmaSSq (cminCov M theta P) =
      6 * sigmaSSq / (Complex.normSq alpha * (L : ℝ) * (NS : ℝ) * (M : ℝ) *
        ((NS : ℝ) ^ 2 - 1) * (Real.pi * Real.cos theta) ^ 2 * P) := by
  rw [crb_def, re_trace_targetResponse_gram_mul_cminCov NS hM theta P,
    crbDenom_cminCov_eq NS hM theta P]
  have hNS_pos : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast (zero_lt_one.trans hNS)
  have hNS_gt1 : (1 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS
  have hNS_sub_ne : (NS : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have halpha_ne : Complex.normSq alpha ≠ 0 := (Complex.normSq_pos.mpr halpha).ne'
  have hpi_ne : (Real.pi * Real.cos theta) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero Real.pi_pos.ne' hcos)
  have hP_ne : P ≠ 0 := hP.ne'
  field_simp [hNS_pos.ne', hNS_sub_ne, hM_ne, hL_ne, halpha_ne, hpi_ne, hP_ne]
  ring

/-- Orthogonal two-vector projector trace inequality for ULA steering and derivative vectors:
`q₁₁ / M + q₂₂ / ‖ȧ_t(θ)‖² ≤ Re tr(S)` when `1 < M`, `cos θ ≠ 0`, and `S ⪰ 0`. -/
private lemma ula_two_mode_power_le_trace {M : ℕ} (hM : 1 < M) {theta : ℝ}
    (hcos : Real.cos theta ≠ 0) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    let w := star (transmitSteering M theta)
    let wDot := star (steeringVecDeriv M theta)
    let n1 : ℝ := (M : ℝ)
    let n2 : ℝ := (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * (Real.pi * Real.cos theta) ^ 2
    (star w ⬝ᵥ (S *ᵥ w)).re / n1 + (star wDot ⬝ᵥ (S *ᵥ wDot)).re / n2 ≤ (S.trace).re := by
  intro w wDot n1 n2
  have hM_pos : 0 < M := zero_lt_one.trans hM
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hn1_pos : 0 < n1 := by dsimp only [n1]; exact_mod_cast hM_pos
  have hn2_pos : 0 < n2 := by
    have hpi : 0 < (Real.pi * Real.cos theta) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hcos)
    have hsub : 0 < (M : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [n2]
    positivity
  let e1 : Fin M → ℂ := ((1 / Real.sqrt n1 : ℝ) : ℂ) • w
  let e2 : Fin M → ℂ := ((1 / Real.sqrt n2 : ℝ) : ℂ) • wDot
  have hw_norm : star w ⬝ᵥ w = ((n1 : ℝ) : ℂ) := by
    dsimp only [w, n1]
    rw [star_star, dotProduct_comm, transmitSteering_def, star_dotProduct_steeringVec,
      Complex.ofReal_natCast]
  have hwDot_norm : star wDot ⬝ᵥ wDot = ((n2 : ℝ) : ℂ) := by
    dsimp only [wDot, n2]
    rw [star_star]
    have hcomm : steeringVecDeriv M theta ⬝ᵥ star (steeringVecDeriv M theta) =
        star (steeringVecDeriv M theta) ⬝ᵥ steeringVecDeriv M theta := dotProduct_comm _ _
    rw [hcomm, star_steeringVecDeriv_dotProduct_self]
  have hw_orth : star w ⬝ᵥ wDot = 0 := by
    have h := congrArg star (star_dotProduct_steeringVecDeriv M theta)
    simpa [w, wDot, transmitSteering_def, dotProduct, mul_comm] using h
  have hwDot_orth : star wDot ⬝ᵥ w = 0 := by
    have h := congrArg star hw_orth
    simpa [dotProduct, mul_comm] using h
  have he1_norm : star e1 ⬝ᵥ e1 = 1 := by
    dsimp only [e1]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hw_norm, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hn1_pos.ne']
    exact (Real.sq_sqrt hn1_pos.le).symm
  have he2_norm : star e2 ⬝ᵥ e2 = 1 := by
    dsimp only [e2]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hwDot_norm, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hn2_pos.ne']
    exact (Real.sq_sqrt hn2_pos.le).symm
  have he12 : star e1 ⬝ᵥ e2 = 0 := by
    dsimp only [e1, e2]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hw_orth]
    simp
  have he21 : star e2 ⬝ᵥ e1 = 0 := by
    dsimp only [e1, e2]
    rw [star_smul, smul_dotProduct, dotProduct_smul, hwDot_orth]
    simp
  let P1 : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec e1 (star e1)
  let P2 : Matrix (Fin M) (Fin M) ℂ := Matrix.vecMulVec e2 (star e2)
  let Pproj : Matrix (Fin M) (Fin M) ℂ := P1 + P2
  have hP1_herm : P1ᴴ = P1 := by
    ext i j; simp [P1, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hP2_herm : P2ᴴ = P2 := by
    ext i j; simp [P2, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hPproj_herm : Pprojᴴ = Pproj := by
    simp [Pproj, Matrix.conjTranspose_add, hP1_herm, hP2_herm]
  have hP11 : P1 * P1 = P1 := by
    ext i j
    simp only [P1, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hsum : (∑ k : Fin M, e1 i * star (e1 k) * (e1 k * star (e1 j))) =
        e1 i * (star e1 ⬝ᵥ e1) * star (e1 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, he1_norm, mul_one]
  have hP22 : P2 * P2 = P2 := by
    ext i j
    simp only [P2, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hsum : (∑ k : Fin M, e2 i * star (e2 k) * (e2 k * star (e2 j))) =
        e2 i * (star e2 ⬝ᵥ e2) * star (e2 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, he2_norm, mul_one]
  have hP12 : P1 * P2 = 0 := by
    ext i j
    simp only [P1, P2, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have hsum : (∑ k : Fin M, e1 i * star (e1 k) * (e2 k * star (e2 j))) =
        e1 i * (star e1 ⬝ᵥ e2) * star (e2 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, he12, mul_zero, zero_mul]
  have hP21 : P2 * P1 = 0 := by
    ext i j
    simp only [P1, P2, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    have hsum : (∑ k : Fin M, e2 i * star (e2 k) * (e1 k * star (e1 j))) =
        e2 i * (star e2 ⬝ᵥ e1) * star (e1 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum, he21, mul_zero, zero_mul]
  have hPproj_idem : Pproj * Pproj = Pproj := by
    dsimp only [Pproj]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP11, hP12, hP21, hP22, add_zero, zero_add]
  have hcomp_psd : (1 - Pproj).PosSemidef := by
    have hsq : (1 - Pproj)ᴴ * (1 - Pproj) = 1 - Pproj := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPproj_herm,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, hPproj_idem]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - Pproj)
  have htr_nn : 0 ≤ ((1 - Pproj) * S).trace.re := by
    classical
    open scoped MatrixOrder in
    let R := CFC.sqrt S
    have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
    have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hcyc : ((1 - Pproj) * S).trace = (R * (1 - Pproj) * R).trace := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle (1 - Pproj) R R, Matrix.mul_assoc]
    have hpsd : (R * (1 - Pproj) * R).PosSemidef := by
      simpa [Matrix.mul_assoc, hR.eq] using hcomp_psd.conjTranspose_mul_mul_same R
    rw [hcyc]
    exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  have htr_Pproj : (Pproj * S).trace.re =
      (star w ⬝ᵥ (S *ᵥ w)).re / n1 + (star wDot ⬝ᵥ (S *ᵥ wDot)).re / n2 := by
    have hP1_tr : (P1 * S).trace.re = (star w ⬝ᵥ (S *ᵥ w)).re / n1 := by
      have htr1 : (P1 * S).trace = star e1 ⬝ᵥ (S *ᵥ e1) := by
        dsimp only [P1]
        rw [trace_vecMulVec_mul]
      rw [htr1]
      dsimp only [e1]
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      simp only [RCLike.star_def, Complex.conj_ofReal]
      have hmul : ((1 / Real.sqrt n1 : ℝ) : ℂ) *
          (((1 / Real.sqrt n1 : ℝ) : ℂ) * (star w ⬝ᵥ (S *ᵥ w))) =
          ((1 / n1 : ℝ) : ℂ) * (star w ⬝ᵥ (S *ᵥ w)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        field_simp [hn1_pos.ne']
        exact (Real.sq_sqrt hn1_pos.le).symm
      rw [hmul, Complex.re_ofReal_mul, one_div, inv_mul_eq_div]
    have hP2_tr : (P2 * S).trace.re = (star wDot ⬝ᵥ (S *ᵥ wDot)).re / n2 := by
      have htr2 : (P2 * S).trace = star e2 ⬝ᵥ (S *ᵥ e2) := by
        dsimp only [P2]
        rw [trace_vecMulVec_mul]
      rw [htr2]
      dsimp only [e2]
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      simp only [RCLike.star_def, Complex.conj_ofReal]
      have hmul : ((1 / Real.sqrt n2 : ℝ) : ℂ) *
          (((1 / Real.sqrt n2 : ℝ) : ℂ) * (star wDot ⬝ᵥ (S *ᵥ wDot))) =
          ((1 / n2 : ℝ) : ℂ) * (star wDot ⬝ᵥ (S *ᵥ wDot)) := by
        rw [← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        field_simp [hn2_pos.ne']
        exact (Real.sq_sqrt hn2_pos.le).symm
      rw [hmul, Complex.re_ofReal_mul, one_div, inv_mul_eq_div]
    dsimp only [Pproj]
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, hP1_tr, hP2_tr]
  have hsub : ((1 - Pproj) * S).trace.re = (S.trace).re - (Pproj * S).trace.re := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- Global optimality of `cminCov` at the C-min vertex: when `M < N_S`,
`S_S = (P / M) a_t(θ)† a_t(θ)^T` minimizes `crb NS M theta alpha L sigmaSSq` over all
`{S | S.PosSemidef ∧ (S.trace).re ≤ P ∧ 0 < Re tr(A^H A S)}`. -/
theorem isMinOn_crb_cminCov {NS M L : ℕ} (hNM : M < NS) (hM : 0 < M) (hL : 0 < L)
    {theta : ℝ} (hcos : Real.cos theta ≠ 0) {alpha : ℂ} (halpha : alpha ≠ 0)
    {sigmaSSq P : ℝ} (hsigma : 0 < sigmaSSq) (hP : 0 < P) :
    IsMinOn (crb NS M theta alpha L sigmaSSq)
      {S : Matrix (Fin M) (Fin M) ℂ |
        S.PosSemidef ∧ (S.trace).re ≤ P ∧
          0 < (((targetResponse NS M theta)ᴴ * targetResponse NS M theta * S).trace).re}
      (cminCov M theta P) := by
  have hNS : 1 < NS := lt_of_le_of_lt hM hNM
  intro S ⟨hS, htrS, hill⟩
  change crb NS M theta alpha L sigmaSSq (cminCov M theta P) ≤
    crb NS M theta alpha L sigmaSSq S
  rw [crb_cminCov_eq hNS hM hL hcos halpha hP, crb_def, re_trace_targetResponse_gram_mul,
    crbDenom_eq_ula_decomp]
  set w := star (transmitSteering M theta)
  set wDot := star (steeringVecDeriv M theta)
  set q11 := (star w ⬝ᵥ (S *ᵥ w)).re
  set q22 := (star wDot ⬝ᵥ (S *ᵥ wDot)).re
  set q12 := star w ⬝ᵥ (S *ᵥ wDot)
  have hNS_pos : (0 : ℝ) < (NS : ℝ) := by exact_mod_cast (zero_lt_one.trans hNS)
  have hNS_gt1 : (1 : ℝ) < (NS : ℝ) := by exact_mod_cast hNS
  have hNS_gtM : (M : ℝ) < (NS : ℝ) := by exact_mod_cast hNM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have halpha_pos : 0 < Complex.normSq alpha := Complex.normSq_pos.mpr halpha
  set c : ℝ := (Real.pi * Real.cos theta) ^ 2
  have hc_pos : 0 < c := sq_pos_of_ne_zero (mul_ne_zero Real.pi_pos.ne' hcos)
  have hq11_pos : 0 < q11 := by
    rw [re_trace_targetResponse_gram_mul] at hill
    exact pos_of_mul_pos_right hill hNS_pos.le
  have hden_pos : 0 < crbDenom NS M theta S := (crbDenom_pos_iff hNS M hcos hS).mpr hill
  rw [crbDenom_eq_ula_decomp] at hden_pos
  have hcs : 0 ≤ q11 * q22 - Complex.normSq q12 := by
    let B : Matrix (Fin 2) (Fin M) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then star (w j) else star (wDot j)
    let G : Matrix (Fin 2) (Fin 2) ℂ := B * S * Bᴴ
    have hG : G.PosSemidef := by
      simpa [G, Matrix.mul_assoc] using hS.mul_mul_conjTranspose_same B
    have hG00 : G 0 0 = star w ⬝ᵥ (S *ᵥ w) := by
      simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hG11 : G 1 1 = star wDot ⬝ᵥ (S *ᵥ wDot) := by
      simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        one_ne_zero, ↓reduceIte, star_star, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hG01 : G 0 1 = star w ⬝ᵥ (S *ᵥ wDot) := by
      simp only [G, B, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, star_star, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hG10 : G 1 0 = star (G 0 1) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG.isHermitian.eq 1) 0).symm
    have h00_re : ((star w ⬝ᵥ (S *ᵥ w)).re : ℂ) = star w ⬝ᵥ (S *ᵥ w) :=
      Complex.conj_eq_iff_re.mp (hS.isHermitian.star_dotProduct_mulVec_comm w w)
    have h11_re : ((star wDot ⬝ᵥ (S *ᵥ wDot)).re : ℂ) = star wDot ⬝ᵥ (S *ᵥ wDot) :=
      Complex.conj_eq_iff_re.mp (hS.isHermitian.star_dotProduct_mulVec_comm wDot wDot)
    have hmul_conj : (star w ⬝ᵥ (S *ᵥ wDot)) * star (star w ⬝ᵥ (S *ᵥ wDot)) =
        ((Complex.normSq (star w ⬝ᵥ (S *ᵥ wDot)) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    have hdet_eq : G.det = ((q11 * q22 - Complex.normSq q12 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two, hG00, hG11, hG10, hG01, hmul_conj]
      conv_lhs => rw [← h00_re, ← h11_re]
      push_cast
      ring
    have hdet_nn : 0 ≤ G.det := hG.det_nonneg
    rw [hdet_eq] at hdet_nn
    exact_mod_cast hdet_nn
  have hden_ub : ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
      (NS : ℝ) ^ 2 * (q11 * q22 - Complex.normSq q12) ≤
      ((NS : ℝ) * c / 12 * (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P) * ((NS : ℝ) * q11) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM_gt1_nat
    · subst hM1
      have hwDot0 : wDot = 0 := by
        ext k
        fin_cases k
        simp [wDot, steeringVecDeriv_apply, steeringPhaseCoeff_def]
      have hq22_0 : q22 = 0 := by simp [q22, hwDot0]
      have hq12_0 : q12 = 0 := by simp [q12, hwDot0]
      have hq11_le : q11 ≤ 1 * P := by
        have hq11_eq : q11 = (S 0 0).re := by
          simp only [q11, w, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_star]
          have hmul : transmitSteering 1 theta 0 * (S 0 0 * star (transmitSteering 1 theta 0)) =
              S 0 0 * (transmitSteering 1 theta 0 * star (transmitSteering 1 theta 0)) := by ring
          have h1 : transmitSteering 1 theta 0 * star (transmitSteering 1 theta 0) = 1 := by
            have h := star_dotProduct_steeringVec 1 theta
            simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply] at h
            simpa [transmitSteering_def, mul_comm] using h
          rw [hmul, h1, mul_one]
        have htr1 : (S.trace).re = (S 0 0).re := by simp [Matrix.trace]
        linarith
      simp only [hq22_0, hq12_0, mul_zero, Complex.normSq_zero, sub_zero, add_zero, Nat.cast_one]
      have hcoeff_nn : 0 ≤ (NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c := by
        have : 0 ≤ (NS : ℝ) ^ 2 - 1 := by nlinarith
        positivity
      have hrew : ((NS : ℝ) * c / 12 * 1 * ((NS : ℝ) ^ 2 - 1) * P) * ((NS : ℝ) * q11) =
          ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * (q11 * (1 * P)) := by ring
      rw [hrew]
      have hsq_le : q11 ^ 2 ≤ q11 * (1 * P) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hq11_le hq11_pos.le
      exact mul_le_mul_of_nonneg_left hsq_le hcoeff_nn
    · have h2mode := ula_two_mode_power_le_trace hM_gt1_nat hcos hS
      dsimp only at h2mode
      set n2 : ℝ := (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 12 * c
      have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM_gt1_nat
      have hn2_pos : 0 < n2 := by
        have hsub : 0 < (M : ℝ) ^ 2 - 1 := by nlinarith
        dsimp only [n2]
        positivity
      have h2mode' : q11 / (M : ℝ) + q22 / n2 ≤ P := le_trans h2mode htrS
      have hq22_nn : 0 ≤ q22 := hS.re_dotProduct_nonneg wDot
      have hq11_le : q11 ≤ (M : ℝ) * P := by
        have : q11 / (M : ℝ) ≤ P := by linarith [div_nonneg hq22_nn hn2_pos.le]
        have := (div_le_iff₀ hM_pos).mp this
        linarith
      have hq22_le : q22 ≤ n2 * (P - q11 / (M : ℝ)) := by
        have : q22 / n2 ≤ P - q11 / (M : ℝ) := by linarith
        have := (div_le_iff₀ hn2_pos).mp this
        linarith
      have hstep1 : ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
          (NS : ℝ) ^ 2 * (q11 * q22 - Complex.normSq q12) ≤
          ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
            (NS : ℝ) ^ 2 * (q11 * q22) := by
        have hnn : 0 ≤ (NS : ℝ) ^ 2 * Complex.normSq q12 :=
          mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg q12)
        linarith
      have hstep2 : ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
          (NS : ℝ) ^ 2 * (q11 * q22) ≤
          ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
          (NS : ℝ) ^ 2 * (q11 * (n2 * (P - q11 / (M : ℝ)))) := by
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hq22_le hq11_pos.le) (sq_nonneg (NS : ℝ))
        linarith
      have halg : ((NS : ℝ) ^ 2 * ((NS : ℝ) ^ 2 - 1) / 12 * c) * q11 ^ 2 +
          (NS : ℝ) ^ 2 * (q11 * (n2 * (P - q11 / (M : ℝ)))) =
          ((NS : ℝ) * c / 12 * ((M : ℝ) * ((M : ℝ) ^ 2 - 1) * P +
            ((NS : ℝ) ^ 2 - (M : ℝ) ^ 2) * q11)) * ((NS : ℝ) * q11) := by
        dsimp only [n2]
        field_simp [hM_pos.ne']
        ring
      have hdiff_pos : 0 < (NS : ℝ) ^ 2 - (M : ℝ) ^ 2 := by nlinarith
      have hstep3 : (M : ℝ) * ((M : ℝ) ^ 2 - 1) * P + ((NS : ℝ) ^ 2 - (M : ℝ) ^ 2) * q11 ≤
          (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P := by
        have hmul := mul_le_mul_of_nonneg_left hq11_le hdiff_pos.le
        linarith
      have hstep4 : ((NS : ℝ) * c / 12 * ((M : ℝ) * ((M : ℝ) ^ 2 - 1) * P +
          ((NS : ℝ) ^ 2 - (M : ℝ) ^ 2) * q11)) * ((NS : ℝ) * q11) ≤
          ((NS : ℝ) * c / 12 * (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P) * ((NS : ℝ) * q11) := by
        have hfac : 0 ≤ (NS : ℝ) * c / 12 := by positivity
        have hq : 0 ≤ (NS : ℝ) * q11 := by positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep3 hfac) hq
        calc ((NS : ℝ) * c / 12 * ((M : ℝ) * ((M : ℝ) ^ 2 - 1) * P +
              ((NS : ℝ) ^ 2 - (M : ℝ) ^ 2) * q11)) * ((NS : ℝ) * q11)
            ≤ ((NS : ℝ) * c / 12 * ((M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P)) * ((NS : ℝ) * q11) := hmul
          _ = ((NS : ℝ) * c / 12 * (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P) * ((NS : ℝ) * q11) := by ring
      linarith
  have h1 : 6 * sigmaSSq / (Complex.normSq alpha * (L : ℝ) * (NS : ℝ) * (M : ℝ) *
      ((NS : ℝ) ^ 2 - 1) * c * P) =
      (sigmaSSq / (2 * Complex.normSq alpha * (L : ℝ))) *
        (((NS : ℝ) * q11) / (((NS : ℝ) * c / 12 * (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P) *
          ((NS : ℝ) * q11))) := by
    have hNS_sub_ne : (NS : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [halpha_pos.ne', hL_pos.ne', hNS_pos.ne', hM_pos.ne', hNS_sub_ne,
      hc_pos.ne', hP.ne', hq11_pos.ne']
    ring
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbig_pos :
      0 < ((NS : ℝ) * c / 12 * (M : ℝ) * ((NS : ℝ) ^ 2 - 1) * P) * ((NS : ℝ) * q11) := by
    have hsub : 0 < (NS : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ub

/-- The C-min vertex `(CRB_min, R_S, E_S)` of the C-R-E Pareto boundary. -/
noncomputable def cminVertex {NID NEH M : ℕ} (NS : ℕ) (H_ID : Matrix (Fin NID) (Fin M) ℂ)
    (H_EH : Matrix (Fin NEH) (Fin M) ℂ) (theta : ℝ) (alpha : ℂ) (L : ℕ)
    (sigmaSSq sigmaIDSq P : ℝ) : ℝ × ℝ × ℝ :=
  let S_S := cminCov M theta P
  (crb NS M theta alpha L sigmaSSq S_S,
    achievableRate H_ID sigmaIDSq S_S,
    harvestedEnergy H_EH S_S)

end Vertices

end Papers.arxiv_2210_16716
