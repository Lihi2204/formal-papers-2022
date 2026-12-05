module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.AdiabaticPerturbation

import Papers.arxiv_2206_07374.SchriefferWolffSetup
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Local Schrieffer–Wolff Unitary Diagonalization Near $1/R = 0$

Formalization under standard Lean axioms of the local $C^3$ unitary Schrieffer–Wolff family
$U(r) = \exp(K(r))$ and diagonalized matrix $M(r) = U(r)^\dagger (\mathbb{D}_0 + r \mathbb{L}_0)
U(r)$ near $r = 0$, from Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of
three particles with Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `exists_small_schriefferWolff_family`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 401–468, Eqs. `C-diag`, `W`):
  `exists_small_schriefferWolff_family`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

private lemma exp_skew_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : Xᴴ = -X) :
    NormedSpace.exp X ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hX,
    ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- Existence of a local $C^3$ unitary Schrieffer–Wolff diagonalizing family $U(r)$ around
$r = 0$ for $\mathbb{D}_0 + r \mathbb{L}_0$ when $\mathbb{D}_0 = \mathrm{diag}(d)$ has simple
entries and $\mathbb{L}$ is Hermitian. -/
theorem exists_small_schriefferWolff_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L V : Matrix ι ι ℂ} {d : ι → ℝ} (hL : L.IsHermitian)
    (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) :
    let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
    let L₀ : Matrix ι ι ℂ := Vᴴ * L * V
    ∃ (U M : ℝ → Matrix ι ι ℂ),
      (∀ r : ℝ, U r ∈ Matrix.unitaryGroup ι ℂ) ∧
      ContDiffAt ℝ 3 U 0 ∧
      U 0 = 1 ∧
      deriv U 0 = adiabaticConnection V L d ∧
      (∀ r : ℝ, (M r).IsHermitian) ∧
      (∀ r : ℝ, M r = (U r)ᴴ * (D₀ + r • L₀) * U r) ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), M r = Matrix.diagonal (Matrix.diag (M r))) ∧
      ContDiffAt ℝ 3 M 0 ∧
      M 0 = D₀ ∧
      deriv M 0 = firstOrderDiagMatrix V L := by
  let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  let L₀ : Matrix ι ι ℂ := Vᴴ * L * V
  have hL₀ : L₀.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hL
  have hD₀ : D₀.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun K ↦ ?_)
    change star (d K : ℂ) = (d K : ℂ); simp
  obtain ⟨K, hK_skew, hK_smooth, hK0, hK_deriv0, hK_diag⟩ :=
    exists_schriefferWolff_implicit (V := V) hL hsim
  let U : ℝ → Matrix ι ι ℂ := fun r ↦ NormedSpace.exp (K r)
  have hU_smooth : ContDiffAt ℝ 3 U 0 :=
    ((NormedSpace.contDiff_exp ℝ).contDiffAt : ContDiffAt ℝ 3 _ (K 0)).comp 0 hK_smooth
  have hU0 : U 0 = 1 := by
    dsimp only [U]
    rw [hK0, NormedSpace.exp_zero]
  have hU_deriv0 : deriv U 0 = adiabaticConnection V L d := by
    have hdK : HasDerivAt K (deriv K 0) 0 :=
      (hK_smooth.differentiableAt (by norm_num)).hasDerivAt
    have hexp0 : HasFDerivAt (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (1 : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) (K 0) := by
      rw [hK0]; exact hasFDerivAt_exp_zero
    have hdU : HasDerivAt U (deriv K 0) 0 := by
      have h := hexp0.comp_hasDerivAt 0 hdK
      exact h.congr_deriv rfl
    exact hdU.deriv.trans hK_deriv0
  let M : ℝ → Matrix ι ι ℂ := fun r ↦ (U r)ᴴ * (D₀ + r • L₀) * U r
  have hM_herm : ∀ r : ℝ, (M r).IsHermitian := by
    intro r
    have hD_r : (D₀ + r • L₀).IsHermitian := by
      refine hD₀.add ?_
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hij := congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hL₀.eq
      rw [Matrix.conjTranspose_apply] at hij
      rw [← Complex.star_def, hij]
    exact Matrix.isHermitian_conjTranspose_mul_mul (U r) hD_r
  have hM_diag : ∀ᶠ r in 𝓝 (0 : ℝ), M r = Matrix.diagonal (Matrix.diag (M r)) := by
    refine hK_diag.mono fun r hr ↦ ?_
    have hU_conj : (U r)ᴴ = NormedSpace.exp (-K r) := by
      dsimp only [U]; rw [← Matrix.exp_conjTranspose, hK_skew r]
    change M r = Matrix.diagonal (Matrix.diag (M r))
    dsimp only [M]; rw [hU_conj]; exact hr
  have hM_smooth : ContDiffAt ℝ 3 M 0 := by
    have hU_conj_smooth : ContDiffAt ℝ 3 (fun r ↦ (U r)ᴴ) 0 := by
      have hexp : ContDiffAt ℝ 3 (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) (-K 0) :=
        (NormedSpace.contDiff_exp ℝ).contDiffAt
      refine (hexp.comp 0 hK_smooth.neg).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
      dsimp only [Function.comp_def, U]
      rw [← Matrix.exp_conjTranspose, hK_skew r]
    have hmid_smooth : ContDiffAt ℝ 3 (fun r : ℝ ↦ D₀ + r • L₀) 0 :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact (hU_conj_smooth.mul hmid_smooth).mul hU_smooth
  have hM0 : M 0 = D₀ := by dsimp only [M]; rw [hU0]; simp
  have hM_deriv0 : deriv M 0 = firstOrderDiagMatrix V L := by
    have hU_has : HasDerivAt U (adiabaticConnection V L d) 0 := by
      rw [← hU_deriv0]; exact (hU_smooth.differentiableAt (by norm_num)).hasDerivAt
    have hUc_has : HasDerivAt (fun r ↦ (U r)ᴴ) (adiabaticConnection V L d)ᴴ 0 :=
      hasDerivAt_conjTranspose hU_has
    have hmid_has : HasDerivAt (fun r : ℝ ↦ D₀ + r • L₀) L₀ 0 := by
      have hl : HasDerivAt (fun r : ℝ ↦ r • L₀) ((1 : ℝ) • L₀) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const L₀
      exact ((hasDerivAt_const (0 : ℝ) D₀).add hl).congr_deriv (by simp)
    have h12 : HasDerivAt (fun r ↦ (U r)ᴴ * (D₀ + r • L₀))
        ((adiabaticConnection V L d)ᴴ * D₀ + L₀) 0 := by
      simpa [hU0] using hasDerivAt_matrix_mul hUc_has hmid_has
    have h123 : HasDerivAt M
        (((adiabaticConnection V L d)ᴴ * D₀ + L₀) * 1 + (1 * D₀) * adiabaticConnection V L d)
        0 := by simpa [hU0] using hasDerivAt_matrix_mul h12 hU_has
    have hdM : deriv M 0 =
        (-adiabaticConnection V L d * D₀ + L₀) * 1 + (1 * D₀) * adiabaticConnection V L d := by
      rw [show deriv M 0 = ((adiabaticConnection V L d)ᴴ * D₀ + L₀) * 1 +
          (1 * D₀) * adiabaticConnection V L d from h123.deriv,
        adiabaticConnection_conjTranspose V hL d]
    rw [hdM]
    ext i j
    have hmat : ((-adiabaticConnection V L d * D₀ + L₀) * 1 +
        (1 * D₀) * adiabaticConnection V L d : Matrix ι ι ℂ) i j =
        -(adiabaticConnection V L d * D₀) i j + L₀ i j +
          (D₀ * adiabaticConnection V L d) i j := by
      rw [Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.add_apply, Matrix.neg_mul,
        Matrix.neg_apply]
    dsimp only [D₀] at hmat
    rw [hmat]
    by_cases hij : i = j
    · subst hij
      rw [firstOrderDiagMatrix_def, Matrix.diagonal_apply_eq, Matrix.mul_diagonal,
        Matrix.diagonal_mul, adiabaticConnection_apply_same, zero_mul, mul_zero, neg_zero,
        zero_add, add_zero]
      exact (firstOrderEigenvalue_eq_entry V hL i).symm
    · rw [firstOrderDiagMatrix_def, Matrix.diagonal_apply_ne _ hij, Matrix.mul_diagonal,
        Matrix.diagonal_mul, adiabaticConnection_apply_ne V L d hij]
      have hne : ((d i - d j : ℝ) : ℂ) ≠ 0 := by
        intro h; apply hsim i j hij; exact sub_eq_zero.mp (by exact_mod_cast h)
      have hsub : ((d i : ℂ) - (d j : ℂ)) = ((d i - d j : ℝ) : ℂ) := by push_cast; rfl
      calc
        -(-((Vᴴ * L * V) i j) / ((d i - d j : ℝ) : ℂ) * (d j : ℂ)) + L₀ i j +
            (d i : ℂ) * (-((Vᴴ * L * V) i j) / ((d i - d j : ℝ) : ℂ))
            = ((d i - d j : ℝ) : ℂ) * (-L₀ i j / ((d i - d j : ℝ) : ℂ)) + L₀ i j := by
                rw [← hsub]; dsimp only [L₀]; ring
        _ = -L₀ i j + L₀ i j := by rw [mul_div_cancel₀ _ hne]
        _ = 0 := neg_add_cancel _
  exact ⟨U, M, fun r ↦ exp_skew_mem_unitaryGroup (hK_skew r), hU_smooth, hU0, hU_deriv0,
    hM_herm, fun _ ↦ rfl, hM_diag, hM_smooth, hM0, hM_deriv0⟩

end Papers.arxiv_2206_07374
