module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04510.MajoranaConductance
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Basic.Real.Sign

/-!
# Band Theory and Spectral Projectors (Section 2.1)

Formalizes the spectral projector $P = \frac{1}{2}(I - \mathrm{sgn}(h))$ of a gapped Hermitian
single-particle Hamiltonian (Eqs. 2.1–2.2), its many-body Gaussian ground-state energy
minimization over `QuantumInformation.FermionicFock ι`, real skew-symmetric Majorana Hamiltonians
$H = \frac{i}{2} m$ and their spectral projectors (Eq. 2.6), and the Majorana two-point correlation
identity $\langle \psi | \chi_a \chi_b | \psi \rangle = (P_{\mathrm{Maj}})_{ba}$ on
`gaussianState`.

## Main declarations

- `spectralProjectorOfHermitian`, `spectralProjectorOfHermitian_mul_self`,
  `spectralProjectorOfHermitian_isHermitian`, `spectralProjectorOfHermitian_eq_sign`,
  `gaussianState_quadFermionOp_eq`, `gaussianState_minimizes_energy`: spectral projector and
  variational ground-state characterization (Eqs. 2.1–2.2).
- `majoranaHam`, `majoranaHam_isHermitian`, `majoranaSpectralProjector`,
  `majoranaSpectralProjector_eq_spectralProjector`, `majoranaSpectralProjector_mul_self`,
  `majoranaSpectralProjector_isHermitian`, `majoranaSpectralProjector_particleHole`: Majorana
  quadratic Hamiltonian and spectral projector (Eq. 2.6).
- `gaussianState_majorana_twoPoint`: two-point Majorana correlation matrix on `gaussianState`
  (Eq. 2.6), discharging `hcorr` in `thermalHall_majorana_commutator`.

## Source correspondence

`main.tex`, Section 2.1:
- Eqs. 2.1–2.2: `spectralProjectorOfHermitian`, `gaussianState_quadFermionOp_eq`,
  `gaussianState_minimizes_energy`.
- Eq. 2.6: `majoranaHam`, `majoranaHam_isHermitian`, `majoranaSpectralProjector`,
  `majoranaSpectralProjector_particleHole`, `gaussianState_majorana_twoPoint`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Hermitian spectral projectors and ground-state energy minimization (Eqs. 2.1–2.2) -/

section SpectralProjector

/-- Orthogonal spectral projector onto the negative-eigenvalue subspace of a Hermitian matrix `h`
(Eq. 2.2): $P = \mathbf{1}_{(-\infty, 0)}(h)$. -/
def spectralProjectorOfHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) : Matrix ι ι ℂ :=
  hHerm.cfc (fun ev ↦ if ev < 0 then 1 else 0)

theorem spectralProjectorOfHermitian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) :
    spectralProjectorOfHermitian hHerm = hHerm.cfc (fun ev ↦ if ev < 0 then 1 else 0) := by
  rw [spectralProjectorOfHermitian]

private lemma cfc_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) (f : ℝ → ℝ) :
    hHerm.cfc f = (hHerm.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (f (hHerm.eigenvalues i) : ℂ)) *
      star (hHerm.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl

/-- Spectral projector $P = \mathbf{1}_{(-\infty, 0)}(h)$ is idempotent: $P^2 = P$. -/
theorem spectralProjectorOfHermitian_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) :
    spectralProjectorOfHermitian hHerm * spectralProjectorOfHermitian hHerm =
      spectralProjectorOfHermitian hHerm := by
  rw [spectralProjectorOfHermitian_def, cfc_apply_eq]
  set U : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hstarU, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star U),
    Matrix.diagonal_mul_diagonal]
  congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp

/-- Spectral projector $P = \mathbf{1}_{(-\infty, 0)}(h)$ is Hermitian: $P^\dagger = P$. -/
theorem spectralProjectorOfHermitian_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) :
    (spectralProjectorOfHermitian hHerm).IsHermitian := by
  rw [spectralProjectorOfHermitian_def, cfc_apply_eq, Matrix.IsHermitian,
    ← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply, Pi.star_apply]
  split_ifs <;> simp

/-- For a gapped Hermitian matrix (`∀ i, eigenvalues i ≠ 0`), the spectral projector equals
$P = \frac{1}{2}(I - \mathrm{sgn}(h))$ (Eq. 2.2). -/
theorem spectralProjectorOfHermitian_eq_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) (hgap : ∀ i : ι, hHerm.eigenvalues i ≠ 0) :
    spectralProjectorOfHermitian hHerm = ((1 : ℂ) / 2) • (1 - hHerm.cfc Real.sign) := by
  rw [spectralProjectorOfHermitian_def, cfc_apply_eq, cfc_apply_eq]
  set U : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUstar : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * star U := by rw [Matrix.mul_one, hUstar]
  rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 1; congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rcases lt_or_gt_of_ne (hgap i) with hlt | hgt
    · simp [hlt, Real.sign_of_neg hlt]; norm_num
    · simp [not_lt.mpr hgt.le, Real.sign_of_pos hgt]
  · simp [hij]

/-- Exact ground-state energy $\langle\psi|Q(h)|\psi\rangle = \sum_{\lambda_m < 0} \lambda_m$
for the Gaussian state associated with `spectralProjectorOfHermitian hHerm` (Eq. 2.2). -/
theorem gaussianState_quadFermionOp_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian) :
    let ψ := gaussianState (spectralProjectorOfHermitian_mul_self hHerm)
      (spectralProjectorOfHermitian_isHermitian hHerm)
    ⟪ψ, quadFermionOp h ψ⟫_ℂ =
      ∑ m : ι, if hHerm.eigenvalues m < 0 then (hHerm.eigenvalues m : ℂ) else 0 := by
  intro ψ
  let P := spectralProjectorOfHermitian hHerm
  have hexp : ⟪ψ, quadFermionOp h ψ⟫_ℂ = (h * P).trace := by
    rw [quadFermionOp_def, LinearMap.sum_apply, inner_sum]
    simp only [inner_sum, inner_smul_right, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    dsimp only [ψ, P]
    simp_rw [gaussianState_twoPoint_create_annihilate]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hexp]
  set U : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hmul : h * P = U *
      Matrix.diagonal (fun m ↦ if hHerm.eigenvalues m < 0 then (hHerm.eigenvalues m : ℂ) else 0) *
      star U := by
    have hspec := spectral_eq_mul_diagonal hHerm
    conv_lhs => arg 1; rw [hspec]
    conv_lhs => arg 2; dsimp only [P]; rw [spectralProjectorOfHermitian_def, cfc_apply_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hstarU, Matrix.one_mul, ← Matrix.mul_assoc _ _ (star U),
      Matrix.diagonal_mul_diagonal]
    congr 2; ext m j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hstarU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag_apply]

/-- Variational characterization of the Gaussian ground state (Eqs. 2.1–2.2):
for any normalized Fock state $\varphi$ ($\langle\varphi|\varphi\rangle = 1$),
$\langle\psi|Q(h)|\psi\rangle \le \langle\varphi|Q(h)|\varphi\rangle$. -/
theorem gaussianState_minimizes_energy {ι : Type*} [Fintype ι] [LinearOrder ι]
    {h : Matrix ι ι ℂ} (hHerm : h.IsHermitian)
    {φ : QuantumInformation.FermionicFock ι} (hφ : ⟪φ, φ⟫_ℂ = 1) :
    let ψ := gaussianState (spectralProjectorOfHermitian_mul_self hHerm)
      (spectralProjectorOfHermitian_isHermitian hHerm)
    (⟪ψ, quadFermionOp h ψ⟫_ℂ).im = 0 ∧
      (⟪φ, quadFermionOp h φ⟫_ℂ).im = 0 ∧
      (⟪ψ, quadFermionOp h ψ⟫_ℂ).re ≤ (⟪φ, quadFermionOp h φ⟫_ℂ).re := by
  intro ψ
  set U : Matrix ι ι ℂ := (hHerm.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
    fun m ↦ ∑ j : ι, star (U j m) • QuantumInformation.fermionAnnihilate j
  let dDag : ι → QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
    fun m ↦ ∑ j : ι, U j m • QuantumInformation.fermionCreate j
  have hadj_dDag : ∀ m : ι, LinearMap.adjoint (dDag m) = d m := fun m ↦ by
    simp only [dDag, d, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, QuantumInformation.adjoint_fermionCreate]
    rfl
  have hadj_d : ∀ m : ι, LinearMap.adjoint (d m) = dDag m := fun m ↦ by
    rw [← hadj_dDag m, LinearMap.adjoint_adjoint]
  have hcar : ∀ m : ι, d m ∘ₗ dDag m + dDag m ∘ₗ d m = LinearMap.id := fun m ↦ by
    refine LinearMap.ext fun x ↦ ?_
    simp only [d, dDag, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, LinearMap.id_apply]
    have hswap : (∑ x_1 : ι, ∑ x_2 : ι, (U x_1 m * star (U x_2 m)) •
          QuantumInformation.fermionAnnihilate x_2 (QuantumInformation.fermionCreate x_1 x)) =
        ∑ j : ι, ∑ k : ι, (star (U j m) * U k m) •
          QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add]
    have hcomm : ∀ j k : ι,
        QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k x) +
          QuantumInformation.fermionCreate k (QuantumInformation.fermionAnnihilate j x) =
          if j = k then x else 0 := fun j k ↦ by
      have h1 := LinearMap.congr_fun
        (QuantumInformation.fermionCreate_annihilate_anticomm k j) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply] at h1
      rw [add_comm, h1]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    have hcol : ∀ j : ι,
        (∑ k : ι, (star (U j m) * U k m) • (if j = k then x else 0)) =
          (star (U j m) * U j m) • x := fun j ↦ by
      rw [Finset.sum_eq_single j (fun k _ hjk ↦ by simp [hjk.symm]) (by simp)]; simp
    have hsum1 : ∑ j : ι, star (U j m) * U j m = 1 := by
      have hU := congrArg (fun M : Matrix ι ι ℂ ↦ M m m)
        (Unitary.coe_star_mul_self hHerm.eigenvectorUnitary)
      simpa [U, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hU
    simp_rw [hcomm, hcol, ← Finset.sum_smul, hsum1, one_smul]
  have hself_im_re : ∀ x : QuantumInformation.FermionicFock ι,
      (⟪x, x⟫_ℂ).im = 0 ∧ 0 ≤ (⟪x, x⟫_ℂ).re := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ) ^ 2).im = 0 ∧ 0 ≤ ((‖x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have hocc_bound : ∀ m : ι, 0 ≤ (⟪d m φ, d m φ⟫_ℂ).re ∧
      (⟪d m φ, d m φ⟫_ℂ).re ≤ 1 := fun m ↦ by
    have hd1 := hself_im_re (d m φ)
    have hd2 := hself_im_re (dDag m φ)
    have hsum_one : ⟪d m φ, d m φ⟫_ℂ + ⟪dDag m φ, dDag m φ⟫_ℂ = 1 := by
      have ha : ⟪d m φ, d m φ⟫_ℂ = ⟪φ, dDag m (d m φ)⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, hadj_d m]
      have hb : ⟪dDag m φ, dDag m φ⟫_ℂ = ⟪φ, d m (dDag m φ)⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_right, hadj_dDag m]
      rw [ha, hb, ← inner_add_right]
      have h1 := LinearMap.congr_fun (hcar m) φ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1
      rw [add_comm, h1, hφ]
    have hre1 : (⟪d m φ, d m φ⟫_ℂ).re + (⟪dDag m φ, dDag m φ⟫_ℂ).re = 1 := by
      simpa using congrArg Complex.re hsum_one
    exact ⟨hd1.2, by linarith [hd2.2]⟩
  have hexp_φ : ⟪φ, quadFermionOp h φ⟫_ℂ =
      ∑ m : ι, (hHerm.eigenvalues m : ℂ) * ⟪d m φ, d m φ⟫_ℂ := by
    have hlhs : ⟪φ, quadFermionOp h φ⟫_ℂ =
        ∑ j : ι, ∑ k : ι, h j k *
          ⟪QuantumInformation.fermionAnnihilate j φ, QuantumInformation.fermionAnnihilate k φ⟫_ℂ :=
      by
      rw [quadFermionOp_def, LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right,
        ← QuantumInformation.adjoint_fermionAnnihilate j, LinearMap.adjoint_inner_right]
    have hrhs : ∑ m : ι, (hHerm.eigenvalues m : ℂ) * ⟪d m φ, d m φ⟫_ℂ =
        ∑ j : ι, ∑ k : ι, (∑ m : ι, U j m * (hHerm.eigenvalues m : ℂ) * star (U k m)) *
          ⟪QuantumInformation.fermionAnnihilate j φ,
            QuantumInformation.fermionAnnihilate k φ⟫_ℂ := by
      have hterm : ∀ m : ι, (hHerm.eigenvalues m : ℂ) * ⟪d m φ, d m φ⟫_ℂ =
          ∑ j : ι, ∑ k : ι, (U j m * (hHerm.eigenvalues m : ℂ) * star (U k m)) *
            ⟪QuantumInformation.fermionAnnihilate j φ,
              QuantumInformation.fermionAnnihilate k φ⟫_ℂ := fun m ↦ by
        simp only [d, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, RCLike.star_def, starRingEnd_self_apply,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    have hspec : ∀ j k : ι, h j k = ∑ m : ι, U j m * (hHerm.eigenvalues m : ℂ) * star (U k m) :=
      fun j k ↦ by
        have hs := congrArg (fun M : Matrix ι ι ℂ ↦ M j k) (spectral_eq_mul_diagonal hHerm)
        simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc] using hs
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hspec j k]
  have hψ_eq := gaussianState_quadFermionOp_eq hHerm
  change ⟪ψ, quadFermionOp h ψ⟫_ℂ =
    ∑ m : ι, if hHerm.eigenvalues m < 0 then (hHerm.eigenvalues m : ℂ) else 0 at hψ_eq
  have hψ_im : (⟪ψ, quadFermionOp h ψ⟫_ℂ).im = 0 := by
    rw [hψ_eq, Complex.im_sum]
    exact Finset.sum_eq_zero fun m _ ↦ by split_ifs <;> simp
  have hφ_im : (⟪φ, quadFermionOp h φ⟫_ℂ).im = 0 := by
    rw [hexp_φ, Complex.im_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Complex.mul_im, (hself_im_re (d m φ)).1]
    simp
  refine ⟨hψ_im, hφ_im, ?_⟩
  rw [hψ_eq, hexp_φ, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hb := hocc_bound m
  have hprod : ((hHerm.eigenvalues m : ℂ) * ⟪d m φ, d m φ⟫_ℂ).re =
      hHerm.eigenvalues m * (⟪d m φ, d m φ⟫_ℂ).re := by
    simp [Complex.mul_re]
  rw [hprod]
  split_ifs with hlt
  · simpa using mul_le_mul_of_nonpos_left hb.2 hlt.le
  · simp only [Complex.zero_re]
    exact mul_nonneg (not_lt.mp hlt) hb.1

end SpectralProjector

/-! ### Majorana quadratic Hamiltonians and two-point correlations (Eq. 2.6) -/

section MajoranaBandTheory

/-- Complexified single-particle Hermitian matrix $h_{\mathrm{Maj}} = i m$ associated with a real
skew-symmetric Majorana coupling matrix $m^{\mathsf{T}} = -m$ (Eq. 2.6). -/
def majoranaHam {κ : Type*} (m : Matrix κ κ ℝ) : Matrix κ κ ℂ :=
  Complex.I • m.map Complex.ofReal

theorem majoranaHam_def {κ : Type*} (m : Matrix κ κ ℝ) :
    majoranaHam m = Complex.I • m.map Complex.ofReal := by
  rw [majoranaHam]

/-- For a real skew-symmetric matrix $m = -m^{\mathsf{T}}$, $i m$ is Hermitian (Eq. 2.6). -/
theorem majoranaHam_isHermitian {κ : Type*} {m : Matrix κ κ ℝ} (hm : mᵀ = -m) :
    (majoranaHam m).IsHermitian := by
  rw [majoranaHam_def]
  ext j k
  have hjk := congrArg (fun M : Matrix κ κ ℝ ↦ M k j) hm
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hjk
  simp [Matrix.conjTranspose_apply, hjk]

/-- Spectral projector $P_{\mathrm{Maj}} = \frac{1}{2}(I - \mathrm{sgn}(i m))$ of a Majorana
quadratic Hamiltonian (Section 2.1, Eq. 2.6). -/
def majoranaSpectralProjector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian) : Matrix κ κ ℂ :=
  ((1 : ℂ) / 2) • (1 - hMaj.cfc Real.sign)

theorem majoranaSpectralProjector_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian) :
    majoranaSpectralProjector hMaj = ((1 : ℂ) / 2) • (1 - hMaj.cfc Real.sign) := by
  rw [majoranaSpectralProjector]

theorem majoranaSpectralProjector_eq_spectralProjector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian)
    (hgap : ∀ i : κ, hMaj.eigenvalues i ≠ 0) :
    majoranaSpectralProjector hMaj = spectralProjectorOfHermitian hMaj := by
  rw [majoranaSpectralProjector_def, spectralProjectorOfHermitian_eq_sign hMaj hgap]

theorem majoranaSpectralProjector_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian)
    (hgap : ∀ i : κ, hMaj.eigenvalues i ≠ 0) :
    majoranaSpectralProjector hMaj * majoranaSpectralProjector hMaj =
      majoranaSpectralProjector hMaj := by
  rw [majoranaSpectralProjector_eq_spectralProjector hMaj hgap]
  exact spectralProjectorOfHermitian_mul_self hMaj

theorem majoranaSpectralProjector_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian)
    (hgap : ∀ i : κ, hMaj.eigenvalues i ≠ 0) :
    (majoranaSpectralProjector hMaj).IsHermitian := by
  rw [majoranaSpectralProjector_eq_spectralProjector hMaj hgap]
  exact spectralProjectorOfHermitian_isHermitian hMaj

/-- Particle-hole symmetry of the Majorana spectral projector (Section 2.1, Eq. 2.6):
$I - P_{\mathrm{Maj}} = P_{\mathrm{Maj}}^{\mathsf{T}}$. -/
theorem majoranaSpectralProjector_particleHole {κ : Type*} [Fintype κ] [DecidableEq κ]
    {m : Matrix κ κ ℝ} (hMaj : (majoranaHam m).IsHermitian) :
    1 - majoranaSpectralProjector hMaj = (majoranaSpectralProjector hMaj)ᵀ := by
  set H : Matrix κ κ ℂ := majoranaHam m
  set U : Matrix κ κ ℂ := (hMaj.eigenvectorUnitary : Matrix κ κ ℂ)
  set V : Matrix κ κ ℂ := U.map (starRingEnd ℂ)
  set D : Matrix κ κ ℂ := Matrix.diagonal (fun i ↦ (hMaj.eigenvalues i : ℂ))
  set S : Matrix κ κ ℂ := Matrix.diagonal (fun i ↦ (Real.sign (hMaj.eigenvalues i) : ℂ))
  have hmap_mul : ∀ A B : Matrix κ κ ℂ,
      (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix κ κ ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hstar_map : (star U).map (starRingEnd ℂ) = star V := by
    ext i j; simp [V, Matrix.star_apply]
  have hD_map : D.map (starRingEnd ℂ) = D := by
    ext i j; simp only [D, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have hS_map : S.map (starRingEnd ℂ) = S := by
    ext i j; simp only [S, Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  have hU_starU : U * star U = 1 := Unitary.coe_mul_star_self hMaj.eigenvectorUnitary
  have hstarU_U : star U * U = 1 := Unitary.coe_star_mul_self hMaj.eigenvectorUnitary
  have hV_starV : V * star V = 1 := by
    rw [← hstar_map, ← hmap_mul, hU_starU, hmap_one]
  have hstarV_V : star V * V = 1 := by
    rw [← hstar_map, ← hmap_mul, hstarU_U, hmap_one]
  have hH_conj : H.map (starRingEnd ℂ) = -H := by
    ext i j; simp [H, majoranaHam_def]
  have hH_neg : H = -(V * D * star V) := by
    have hspec : H.map (starRingEnd ℂ) = V * D * star V := by
      conv_lhs => rw [show H = U * D * star U from spectral_eq_mul_diagonal hMaj]
      rw [hmap_mul, hmap_mul, hD_map, hstar_map]
    rw [hH_conj] at hspec
    exact neg_eq_iff_eq_neg.mp hspec
  set C : Matrix κ κ ℂ := star U * V
  have hDC : D * C = -(C * D) := by
    calc
      D * C = (star U * H * U) * (star U * V) := by
        rw [star_eigenvectorUnitary_mul_self_mul hMaj]
      _ = star U * H * ((U * star U) * V) := by simp only [Matrix.mul_assoc]
      _ = star U * (H * V) := by rw [hU_starU, Matrix.one_mul, Matrix.mul_assoc]
      _ = star U * (-(V * D * star V) * V) := by rw [hH_neg]
      _ = -(star U * V * D * (star V * V)) := by simp [Matrix.mul_assoc]
      _ = -(C * D) := by rw [hstarV_V, Matrix.mul_one]
  have hSC : S * C = -(C * S) := by
    ext i j
    simp only [S, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hC : C i j = 0
    · simp [hC]
    · have hij := congrArg (fun M : Matrix κ κ ℂ ↦ M i j) hDC
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at hij
      have hevC : (hMaj.eigenvalues i : ℂ) = -(hMaj.eigenvalues j : ℂ) := by
        apply mul_right_cancel₀ hC
        simpa [mul_comm, neg_mul] using hij
      have hev : hMaj.eigenvalues i = -hMaj.eigenvalues j := by
        exact_mod_cast hevC
      rw [hev, Real.sign_neg]
      push_cast
      ring
  have hcfc_eq : hMaj.cfc Real.sign = U * S * star U := cfc_apply_eq hMaj Real.sign
  have hcfc_herm : (hMaj.cfc Real.sign).IsHermitian := by
    rw [hcfc_eq, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, star_mul, star_mul,
      star_star, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcfc_T : (hMaj.cfc Real.sign)ᵀ = V * S * star V := by
    have h1 : (hMaj.cfc Real.sign)ᵀ = (hMaj.cfc Real.sign).map (starRingEnd ℂ) := by
      ext i j
      have h := congrArg (fun M : Matrix κ κ ℂ ↦ M j i) hcfc_herm.eq
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h.symm
    rw [h1, hcfc_eq, hmap_mul, hmap_mul, hS_map, hstar_map]
  have hcfc_skew : (hMaj.cfc Real.sign)ᵀ = -(hMaj.cfc Real.sign) := by
    rw [hcfc_T, hcfc_eq]
    have hCS : C * S = -(S * C) := by rw [hSC, neg_neg]
    calc
      V * S * star V = (U * star U) * (V * S * star V) := by rw [hU_starU, Matrix.one_mul]
      _ = U * (C * S) * star V := by simp only [C, Matrix.mul_assoc]
      _ = U * (-(S * C)) * star V := by rw [hCS]
      _ = -(U * S * star U * (V * star V)) := by simp [C, Matrix.mul_assoc]
      _ = -(U * S * star U) := by rw [hV_starV, Matrix.mul_one]
  rw [majoranaSpectralProjector_def, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, hcfc_skew, sub_neg_eq_add]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  ring

private lemma gaussianState_twoPoint_annihilate_annihilate {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (j k : ι) :
    ⟪gaussianState hP hHerm,
      QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionAnnihilate k (gaussianState hP hHerm))⟫_ℂ = 0 := by
  let ψ := gaussianState hP hHerm
  let N : QuantumInformation.FermionicFock ι →ₗ[ℂ] QuantumInformation.FermionicFock ι :=
    QuantumInformation.fermionNumber
  let μ : ℂ := P.trace
  have hN_adj : ∀ x y : QuantumInformation.FermionicFock ι, ⟪N x, y⟫_ℂ = ⟪x, N y⟫_ℂ :=
    QuantumInformation.fermionNumber_isSymmetric
  have hμ_star : star μ = μ := by
    simpa [μ, Matrix.trace_conjTranspose] using congrArg Matrix.trace hHerm.eq
  have hN1 : ⟪ψ, N ψ⟫_ℂ = μ := by
    dsimp only [ψ, N]
    rw [QuantumInformation.fermionNumber_def, LinearMap.sum_apply, inner_sum]
    simp only [LinearMap.comp_apply]
    simp_rw [gaussianState_twoPoint_create_annihilate hP hHerm]
    simp [μ, Matrix.trace, Matrix.diag_apply]
  have hN2 : ⟪N ψ, N ψ⟫_ℂ = μ * μ := by
    rw [hN_adj]; dsimp only [ψ, N]
    simp only [QuantumInformation.fermionNumber_def, LinearMap.sum_apply, LinearMap.comp_apply,
      map_sum, inner_sum]
    simp_rw [gaussianState_wick_four hP hHerm, mul_sub]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htr2 : ∑ a : ι, ∑ b : ι, P a b * P b a = μ := by
      simpa [μ, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using congrArg Matrix.trace hP
    have hdiag : (∑ a : ι, ∑ b : ι, P a b * (if b = a then (1 : ℂ) else 0)) = μ :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_eq_single a (fun b _ hab ↦ by simp [hab]) (by simp)]; simp
    rw [hdiag, htr2]
    have htr1 : ∑ i : ι, P i i = μ := rfl
    rw [htr1]; ring
  have hvar : ⟪N ψ - μ • ψ, N ψ - μ • ψ⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hN_adj ψ ψ, hN1, hN2, gaussianState_norm_sq hP hHerm]
    have hμ_conj : (starRingEnd ℂ) μ = μ := hμ_star
    rw [hμ_conj]; ring
  have hNψ : N ψ = μ • ψ := sub_eq_zero.mp (inner_self_eq_zero.mp hvar)
  have hN_comm : ∀ (a : ι) (x : QuantumInformation.FermionicFock ι),
      N (QuantumInformation.fermionAnnihilate a x) =
        QuantumInformation.fermionAnnihilate a (N x) -
          QuantumInformation.fermionAnnihilate a x := fun a x ↦ by
    simp only [N, QuantumInformation.fermionNumber_def, LinearMap.sum_apply, LinearMap.comp_apply,
      map_sum]
    have hterm : ∀ i : ι,
        QuantumInformation.fermionCreate i (QuantumInformation.fermionAnnihilate i
            (QuantumInformation.fermionAnnihilate a x)) =
          QuantumInformation.fermionAnnihilate a (QuantumInformation.fermionCreate i
              (QuantumInformation.fermionAnnihilate i x)) -
            (if a = i then QuantumInformation.fermionAnnihilate i x else 0) := fun i ↦ by
      have haa := LinearMap.congr_fun (QuantumInformation.fermionAnnihilate_anticomm i a) x
      have hca := LinearMap.congr_fun (QuantumInformation.fermionCreate_annihilate_anticomm i a)
        (QuantumInformation.fermionAnnihilate i x)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at haa hca
      rw [eq_neg_of_add_eq_zero_left haa, map_neg, eq_sub_of_add_eq hca]
      by_cases hai : a = i
      · subst hai; simp
      · have hia : i ≠ a := Ne.symm hai
        simp [hai, hia]
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single a (fun i _ hia ↦ by simp [hia.symm]) (by simp)]; simp
  have hN_two : N (QuantumInformation.fermionAnnihilate j
      (QuantumInformation.fermionAnnihilate k ψ)) =
      (μ - 2) • QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionAnnihilate k ψ) := by
    rw [hN_comm j, hN_comm k, hNψ, map_smul, map_sub, map_smul]
    module
  have heig : μ * ⟪ψ, QuantumInformation.fermionAnnihilate j
      (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ =
      (μ - 2) * ⟪ψ, QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ := by
    calc μ * ⟪ψ, QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ
        = ⟪μ • ψ, QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ := by
          rw [inner_smul_left]; exact congrArg (· * _) hμ_star.symm
      _ = ⟪N ψ, QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ := by rw [hNψ]
      _ = ⟪ψ, N (QuantumInformation.fermionAnnihilate j
            (QuantumInformation.fermionAnnihilate k ψ))⟫_ℂ := hN_adj _ _
      _ = _ := by rw [hN_two, inner_smul_right]
  have h2 : (2 : ℂ) * ⟪ψ, QuantumInformation.fermionAnnihilate j
      (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ = 0 := by
    linear_combination heig
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma gaussianState_twoPoint_create_create {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (j k : ι) :
    ⟪gaussianState hP hHerm,
      QuantumInformation.fermionCreate j
        (QuantumInformation.fermionCreate k (gaussianState hP hHerm))⟫_ℂ = 0 := by
  rw [← QuantumInformation.adjoint_fermionAnnihilate j, LinearMap.adjoint_inner_right,
    ← QuantumInformation.adjoint_fermionAnnihilate k, LinearMap.adjoint_inner_right,
    ← inner_conj_symm, gaussianState_twoPoint_annihilate_annihilate hP hHerm k j, map_zero]

/-- Two-point Majorana correlation identity for any Gaussian state $|\psi\rangle$ of an
orthogonal projector $P$ (Eq. 2.6):
$\langle\psi|\chi_a\chi_b|\psi\rangle = (P_{\mathrm{Maj}})_{ba}$. -/
theorem gaussianState_majorana_twoPoint {ι : Type*} [Fintype ι] [LinearOrder ι]
    {P : Matrix ι ι ℂ} (hP : P * P = P) (hHerm : P.IsHermitian) (a b : ι ⊕ ι) :
    let ψ := gaussianState hP hHerm
    ⟪ψ, majoranaOp a (majoranaOp b ψ)⟫_ℂ = (majoranaDoubleMatrix P) b a := by
  intro ψ
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hhalf : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc_pI : (1 / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / 2 := by
    rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc_pm : (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I / 2 := by
    rw [div_mul_div_comm, one_mul, hsqrt2]
  have hc_mI : (-Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [div_mul_div_comm, hsqrt2, neg_mul, Complex.I_mul_I, neg_neg]
  have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  have hs0 : star (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by simp [hsqrt]
  have hs1 : star (-Complex.I / (Real.sqrt 2 : ℂ)) = Complex.I / (Real.sqrt 2 : ℂ) := by
    simp [hsqrt]
  have hs2 : star (Complex.I / (Real.sqrt 2 : ℂ)) = -Complex.I / (Real.sqrt 2 : ℂ) := by
    simp [hsqrt]
  have hcc : ∀ j k : ι,
      ⟪ψ, QuantumInformation.fermionCreate j (QuantumInformation.fermionCreate k ψ)⟫_ℂ = 0 :=
    gaussianState_twoPoint_create_create hP hHerm
  have haa : ∀ j k : ι,
      ⟪ψ, QuantumInformation.fermionAnnihilate j
        (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ = 0 :=
    gaussianState_twoPoint_annihilate_annihilate hP hHerm
  have hca : ∀ j k : ι,
      ⟪ψ, QuantumInformation.fermionCreate j
        (QuantumInformation.fermionAnnihilate k ψ)⟫_ℂ = P k j :=
    gaussianState_twoPoint_create_annihilate hP hHerm
  have hac : ∀ j k : ι,
      ⟪ψ, QuantumInformation.fermionAnnihilate j (QuantumInformation.fermionCreate k ψ)⟫_ℂ =
        (if j = k then 1 else 0) - P j k :=
    gaussianState_twoPoint_annihilate_create hP hHerm
  have hMaj_block : ∀ r s : ι ⊕ ι, (majoranaDoubleMatrix P) r s =
      match r, s with
      | Sum.inl k, Sum.inl j => (1 / 2 : ℂ) * ((if k = j then 1 else 0) + P k j - P j k)
      | Sum.inl k, Sum.inr j => (-Complex.I / 2) * ((if k = j then 1 else 0) - P k j - P j k)
      | Sum.inr k, Sum.inl j => (Complex.I / 2) * ((if k = j then 1 else 0) - P k j - P j k)
      | Sum.inr k, Sum.inr j => (1 / 2 : ℂ) * ((if k = j then 1 else 0) + P k j - P j k) := by
    intro r s
    rw [majoranaDoubleMatrix_def, majoranaUnitary_def, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hs0, hs1, hs2,
      smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, mul_zero, add_zero, zero_add]
    rcases r with k | k <;> rcases s with j | j <;>
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, hhalf, hc_pI, hc_pm,
        mul_comm _ (1 / (Real.sqrt 2 : ℂ)), mul_comm (Complex.I / (Real.sqrt 2 : ℂ)), hc_mI]
      ring
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases a with j | j <;> rcases b with k | k
  · simp only [majoranaOp_inl, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
      inner_smul_right, inner_add_right, hMaj_block, haa j k, hac j k, hca j k, hcc j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring_nf; rw [hinv]
    · simp [hjk, Ne.symm hjk]; ring_nf; rw [hinv]; ring
  · simp only [majoranaOp_inl, majoranaOp_inr, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, map_smul, map_sub, inner_smul_right, inner_add_right, inner_sub_right,
      hMaj_block, haa j k, hac j k, hca j k, hcc j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring_nf; rw [hinv]; ring
    · simp [hjk, Ne.symm hjk]; ring_nf; rw [hinv]; ring
  · simp only [majoranaOp_inl, majoranaOp_inr, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, map_smul, map_add, inner_smul_right, inner_add_right, inner_sub_right,
      hMaj_block, haa j k, hac j k, hca j k, hcc j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring_nf; rw [hinv]; ring
    · simp [hjk, Ne.symm hjk]; ring_nf; rw [hinv]; ring
  · simp only [majoranaOp_inr, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      inner_smul_right, inner_sub_right, hMaj_block, haa j k, hac j k, hca j k, hcc j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring_nf; rw [hinv, Complex.I_sq]; ring
    · simp [hjk, Ne.symm hjk]; ring_nf; rw [hinv, Complex.I_sq]; ring

end MajoranaBandTheory

end Papers.arxiv_2211_04510
