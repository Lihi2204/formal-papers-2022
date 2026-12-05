module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08351.Basic
public import Papers.arxiv_2202_08351.OptLattice
public import Papers.arxiv_2202_08351.PerturbationStationarity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples and Disproofs of Compiled Source Statements

Formal disproofs (under standard Lean axioms) of specific compiled statements in
`arXiv:2202.08351v1` (`main.tex`) that fail literally under the
paper's standing hypotheses, together with pointers to the repaired statements proved across the
companion modules of `Papers.arxiv_2202_08351`.

## Main declarations

- `Papers.arxiv_2202_08351.not_paper_h6_formula`: disproves the printed $d = 6$ scale constant
  $h_6 = 2^{11/6}$ in Table `t:EigTable` (`main.tex:302`), where the true constant is $2^{13/6}$.
- `Papers.arxiv_2202_08351.not_paper_h6_weylRatio`: disproves the printed $d = 6$ Weyl ratio
  $h_6 / g_6 = \pi / (\sqrt{2}\sqrt[3]{3}) \approx 1.54$ (`main.tex:65, 312, 322, 382`).
- `Papers.arxiv_2202_08351.not_paper_k2_multiplicity`: disproves the $k \ge 2$ multiplicity
  regime label in Table `t:EigTable` (`main.tex:326, 328, 346`) at $k = 2$ for $4 \le d \le 8$.
- `Papers.arxiv_2202_08351.not_literal_strictLocalMax`: disproves satisfiability of the literal
  strict local maximum definition (`main.tex:564`) without $\delta G \ne 0$.
- `Papers.arxiv_2202_08351.not_strict_diagDom_linfty_norm_bound`,
  `Papers.arxiv_2202_08351.not_strict_diagDom_l2_norm_bound`: disprove the strict inequality
  $\|\varepsilon\| < 2\beta$ in Appendix A (`main.tex:984-988`) in both $\ell_\infty$ and $\ell_2$
  operator norms for every $d \ge 2$ and $\beta > 0$.
- `Papers.arxiv_2202_08351.not_unitBall_vol_le_two`: disproves $\omega_d \le 2$ for
  $2 \le d \le 10$ (`main.tex:239`).
- `Papers.arxiv_2202_08351.not_printed_d3_gram_det`: disproves the printed $(3,3)$ entry
  $8\kappa^2$ of $G^\circ_{k,3}$ in the worked $d = 3$ example (`main.tex:785-790, 801`).
- `Papers.arxiv_2202_08351.choose_two_lt_symmMat_dim`: records $\binom{d}{2} < d(d+1)/2$ for
  $d \ge 1$ (`main.tex:648, 660, 724`).
-/

public section

open Matrix MeasureTheory UnitAddTorus
open scoped Real

namespace Papers.arxiv_2202_08351

section TableEigTableDisproofs

/-- Disproof of the printed $d = 6$ scale constant $h_6 = 2^{11/6}$ in Table `t:EigTable`
(`main.tex:302`): for every $k \ge 1$, the actual volume-normalized eigenvalue
$\Lambda^\circ_{k,6}$ strictly exceeds the printed formula with $2^{11/6}$ because the true
scale constant is $h_6 = 2^{13/6}$. -/
theorem not_paper_h6_formula {k : ℕ} (hk : 1 ≤ k) :
    volumeNormEigenvalue k (candBasis k 6) ≠
      (2 : ℝ) ^ ((11 : ℝ) / 6) * Real.pi ^ 2 *
        ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst 6)) ^ (1 / (6 : ℝ)) := by
  rw [volumeNormEigenvalue_candBasis hk (by decide) (by decide), candScaleConst_six]
  have hK4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hsub : 0 < (kappa k : ℝ) ^ 2 - candShiftConst 6 := by
    rw [candShiftConst_six]; linarith
  have hfac_pos : 0 < Real.pi ^ 2 *
      ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst 6)) ^ (1 / (6 : ℝ)) := by
    have hK_pos : 0 < (kappa k : ℝ) := by exact_mod_cast kappa_pos_of_pos hk
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hpow_lt : (2 : ℝ) ^ ((11 : ℝ) / 6) < (2 : ℝ) ^ ((13 : ℝ) / 6) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  intro heq
  have hmul : (2 : ℝ) ^ ((13 : ℝ) / 6) *
      (Real.pi ^ 2 *
        ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst 6)) ^ (1 / (6 : ℝ))) =
      (2 : ℝ) ^ ((11 : ℝ) / 6) *
      (Real.pi ^ 2 *
        ((kappa k : ℝ) ^ 4 / ((kappa k : ℝ) ^ 2 - candShiftConst 6)) ^ (1 / (6 : ℝ))) := by
    linarith [heq]
  exact hpow_lt.ne' (mul_right_cancel₀ hfac_pos.ne' hmul)

/-- Disproof of the printed $d = 6$ Weyl ratio $h_6 / g_6 = \pi / (\sqrt{2}\sqrt[3]{3}) \approx
1.54$ (`main.tex:65, 312, 322, 382`): the true ratio `weylRatioConst 6` equals
$\pi \cdot 2^{-1/6} \cdot 3^{-1/3} > 1.94$, so it differs from the printed expression and exceeds
$1.55$. -/
theorem not_paper_h6_weylRatio :
    weylRatioConst 6 ≠ Real.pi / (Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 3)) ∧
      ¬ weylRatioConst 6 < 1.55 := by
  refine ⟨?_, not_lt.mpr (by linarith [weylRatioConst_six_gt])⟩
  rw [weylRatioConst_six]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3pos : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
  have hlt : (2 : ℝ) ^ (-(1 : ℝ) / 2) < (2 : ℝ) ^ (-(1 : ℝ) / 6) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hrhs : Real.pi / (Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 3)) =
      Real.pi * (2 : ℝ) ^ (-(1 : ℝ) / 2) * (3 : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hsqrt, neg_div, neg_div, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  rw [hrhs]
  intro heq
  have h3neg_pos : 0 < (3 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  have h1 := mul_right_cancel₀ h3neg_pos.ne' heq
  have h2 := mul_left_cancel₀ hpi.ne' h1
  exact hlt.ne' h2

/-- Disproof of the `$k \ge 2$` multiplicity row label in Table `t:EigTable`
(`main.tex:326, 328, 346`): for $k = 2$ and every $4 \le d \le 8$, the actual multiplicity of
$\lambda_2(T^\circ_{2,d})$ is $2 \cdot \mathrm{candHalfMultK12}(d)$ (namely `24, 40, 72, 126, 240`),
strictly larger than the printed `$k \ge 2$` entries `22, 38, 62, 106, 182`. -/
theorem not_paper_k2_multiplicity {d : ℕ} (hd4 : 4 ≤ d) (hd8 : d ≤ 8) :
    {n : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 2) (by omega) hd8)) n =
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
          (LatticeFlatTorus (candBasis_det_ne_zero (by decide : 1 ≤ 2) (by omega) hd8)) 2}.ncard ≠
      2 * candHalfMultK3 d := by
  rw [multiplicity_candBasis_k12 (by decide) (by decide) (by omega) hd8]
  have hc : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

end TableEigTableDisproofs

section StrictLocalMaxDisproof

/-- Disproof of satisfiability of the literal strict local maximum definition (`main.tex:564`)
omitting $\delta G \ne 0$: taking $\delta G = 0$ satisfies $\delta G^\top = \delta G$ and
$\langle \delta G, G_0 \rangle_F = 0$, yet $\langle M_j, 0 \rangle_F = 0 \not< 0$ for every $j$. -/
theorem not_literal_strictLocalMax {d m' : ℕ} (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (Λ : ℝ) (vs : Fin m' → (Fin d → ℤ)) :
    ¬ (∀ δG : Matrix (Fin d) (Fin d) ℝ, δG.IsSymm → frobInner δG G₀ = 0 →
      ∃ j : Fin m', frobInner (perturbationMatrix G₀ Λ (vs j)) δG < 0) := by
  intro h
  obtain ⟨j, hj⟩ := h 0 Matrix.isSymm_zero (frobInner_zero_left G₀)
  rw [frobInner_zero_right] at hj
  exact lt_irrefl 0 hj

end StrictLocalMaxDisproof

section DiagDomStrictNormDisproof

private noncomputable def extremalDiagDomMat (d : ℕ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = j then β else β / (d - 1 : ℝ)

private lemma extremalDiagDomMat_diag {d : ℕ} {β : ℝ} (hβ : 0 < β) (i : Fin d) :
    |extremalDiagDomMat d β i i| ≤ β := by
  simp [extremalDiagDomMat, abs_of_pos hβ]

private lemma extremalDiagDomMat_off {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (i j : Fin d) (hij : i ≠ j) :
    |extremalDiagDomMat d β i j| ≤ β / (d - 1 : ℝ) := by
  have hd1 : (0 : ℝ) < (d - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  simp only [extremalDiagDomMat, Matrix.of_apply, hij, ↓reduceIte]
  exact le_of_eq (abs_of_pos (div_pos hβ hd1))

private lemma extremalDiagDomMat_rowSum {d : ℕ} (hd : 2 ≤ d) (β : ℝ) (i : Fin d) :
    ∑ j : Fin d, extremalDiagDomMat d β i j = 2 * β := by
  have hd1 : (d - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : extremalDiagDomMat d β i i = β := by simp [extremalDiagDomMat]
  have hoff : ∑ j ∈ Finset.univ.erase i, extremalDiagDomMat d β i j = β := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, extremalDiagDomMat d β i j =
        ∑ _j ∈ Finset.univ.erase i, (β / (d - 1 : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [extremalDiagDomMat, (Finset.ne_of_mem_erase hj).symm]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one,
      mul_div_cancel₀ β hd1]
  linarith

section LinftyCounterexample

open scoped Matrix.Norms.Operator

/-- Disproof of the strict $\ell_\infty$ diagonally-dominant operator-norm bound
$\|\varepsilon\|_\infty < 2\beta$ in Appendix A (`main.tex:984-988`): for every $d \ge 2$ and
$\beta > 0$, the all-positive extremal matrix satisfies the box constraints with
$\|\varepsilon\|_\infty = 2\beta$. -/
theorem not_strict_diagDom_linfty_norm_bound {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ ε : Matrix (Fin d) (Fin d) ℝ,
      (∀ i, |ε i i| ≤ β) ∧
      (∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) ∧
      ¬ ‖ε‖ < 2 * β := by
  refine ⟨extremalDiagDomMat d β, extremalDiagDomMat_diag hβ, extremalDiagDomMat_off hd hβ, ?_⟩
  have hge : 2 * β ≤ ‖extremalDiagDomMat d β‖ := by
    have hi0 : (⟨0, by omega⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
    have hle_sup : ∑ j : Fin d, ‖extremalDiagDomMat d β ⟨0, by omega⟩ j‖₊ ≤
        ‖extremalDiagDomMat d β‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i : Fin d ↦ ∑ j : Fin d, ‖extremalDiagDomMat d β i j‖₊) hi0
    have hreal : ∑ j : Fin d, |extremalDiagDomMat d β ⟨0, by omega⟩ j| ≤
        ‖extremalDiagDomMat d β‖ := by
      have hcoe := NNReal.coe_le_coe.mpr hle_sup
      simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hcoe
    have hnonneg : ∀ j : Fin d, 0 ≤ extremalDiagDomMat d β ⟨0, by omega⟩ j := fun j ↦ by
      simp only [extremalDiagDomMat, Matrix.of_apply]
      split_ifs
      · exact hβ.le
      · have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact div_nonneg hβ.le (by linarith)
    have habs : ∑ j : Fin d, |extremalDiagDomMat d β ⟨0, by omega⟩ j| = 2 * β := by
      rw [Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hnonneg j)]
      exact extremalDiagDomMat_rowSum hd β ⟨0, by omega⟩
    linarith
  exact not_lt.mpr hge

end LinftyCounterexample

section L2Counterexample

open scoped Matrix.Norms.L2Operator

/-- Disproof of the strict $\ell_2$ (spectral) diagonally-dominant operator-norm bound
$\|\varepsilon\|_2 < 2\beta$ in Appendix A (`main.tex:984-988`): for every $d \ge 2$ and
$\beta > 0$, the all-positive extremal matrix satisfies the box constraints with
$\|\varepsilon\|_2 = 2\beta$ (attained on the all-ones vector). -/
theorem not_strict_diagDom_l2_norm_bound {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ ε : Matrix (Fin d) (Fin d) ℝ,
      (∀ i, |ε i i| ≤ β) ∧
      (∀ i j, i ≠ j → |ε i j| ≤ β / (d - 1 : ℝ)) ∧
      ¬ ‖ε‖ < 2 * β := by
  refine ⟨extremalDiagDomMat d β, extremalDiagDomMat_diag hβ, extremalDiagDomMat_off hd hβ, ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
    simp [x] at this
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hmul : (extremalDiagDomMat d β).toEuclideanLin x = (2 * β) • x := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.smul_apply, smul_eq_mul, x, mul_one]
    exact extremalDiagDomMat_rowSum hd β i
  have hbound := Matrix.l2_opNorm_mulVec (extremalDiagDomMat d β) x
  change ‖(extremalDiagDomMat d β).toEuclideanLin x‖ ≤ ‖extremalDiagDomMat d β‖ * ‖x‖ at hbound
  rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at hbound
  exact not_lt.mpr (le_of_mul_le_mul_right hbound hx_pos)

end L2Counterexample

end DiagDomStrictNormDisproof

section MiscellaneousSourceDisproofs

/-- Disproof of the reversed ball-volume inequality $\omega_d \le 2$ for $2 \le d \le 10$
(`main.tex:239`): in fact $\omega_d > 2$ throughout $2 \le d \le 10$, which is precisely why
Lagacé's lower bound $2^{2 - 2/d}$ exceeds Weyl's constant $g_d = 4 \omega_d^{-2/d}$. -/
theorem not_unitBall_vol_le_two {d : ℕ} (hd2 : 2 ≤ d) (hd10 : d ≤ 10) :
    ¬ volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) ≤ 2 :=
  not_le.mpr (two_lt_volume_real_euclideanUnitBall hd2 hd10)

/-- Disproof of the printed $d = 3$ Gram matrix in the worked stationarity example
(`main.tex:785-790, 801`), where entry $(3, 3)$ is printed as $8\kappa^2$ instead of $8$: for
every $k \ge 1$, the printed matrix neither equals `candGram k 3` nor has the claimed determinant
$8\kappa^2(3\kappa^2 - 4)$ (its actual determinant is $8\kappa^2(3\kappa^4 - 4)$). -/
theorem not_printed_d3_gram_det {k : ℕ} (hk : 1 ≤ k) :
    let G_printed : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2 * (kappa k : ℝ) ^ 2, -(kappa k : ℝ) ^ 2, 0],
                  ![-(kappa k : ℝ) ^ 2, 2 * (kappa k : ℝ) ^ 2, -4],
                  ![0, -4, 8 * (kappa k : ℝ) ^ 2]]
    G_printed ≠ candGram k 3 ∧
      G_printed.det ≠ 8 * (kappa k : ℝ) ^ 2 * (3 * (kappa k : ℝ) ^ 2 - 4) := by
  intro G_printed
  have hK4 : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  refine ⟨?_, ?_⟩
  · intro heq
    have h22 := congrFun (congrFun heq 2) 2
    have hcand : candGram k 3 2 2 = 8 := by
      rw [candGram_apply (by decide : 3 ≤ 8), calG_apply, calGInt_apply]
      norm_num
    rw [hcand] at h22
    simp only [G_printed, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h22
    linarith
  · have hdet : G_printed.det = 8 * (kappa k : ℝ) ^ 2 * (3 * (kappa k : ℝ) ^ 4 - 4) := by
      rw [Matrix.det_fin_three]
      simp only [G_printed, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hdet]
    intro heq
    have hK_pos : 0 < (kappa k : ℝ) ^ 2 := by linarith
    have h4 : 3 * (kappa k : ℝ) ^ 4 - 4 = 3 * (kappa k : ℝ) ^ 2 - 4 :=
      mul_left_cancel₀ (by positivity : (8 * (kappa k : ℝ) ^ 2) ≠ 0) heq
    nlinarith

/-- Disproof of the $\binom{d}{2}$ symmetric-matrix dimension notation in Section 4.1--4.2
(`main.tex:648, 660, 724`): for every $d \ge 1$, $\binom{d}{2} < d(d+1)/2 = \binom{d+1}{2}$
(for instance $\binom{8}{2} = 28 < 36 = \binom{9}{2}$). -/
theorem choose_two_lt_symmMat_dim {d : ℕ} (hd : 1 ≤ d) :
    Nat.choose d 2 < d * (d + 1) / 2 ∧ Nat.choose (d + 1) 2 = d * (d + 1) / 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h1 : d * (d - 1) + 2 * d = d * (d + 1) := by
    zify [hd]; ring
  constructor
  · omega
  · simp [Nat.mul_comm]

end MiscellaneousSourceDisproofs

end Papers.arxiv_2202_08351
