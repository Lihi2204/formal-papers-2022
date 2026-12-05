module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.GaussianStates
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Wigner–Yanase Skew Information and Luo's Uncertainty Relation

Formalizes Subsection 4.3 (`eq:skew`–`eq:Heisenberg_luo`, lines 1496–1534) of Guofeng Zhang and
Zhiyuan Dong, *"Linear quantum systems: a tutorial"*, `arXiv:2205.04080v1`, under standard Lean
axioms. The finite-cutoff thermal Fock bridge and `[FLZ20]` single-mode Gaussian saturation results
continue in `Papers.«arxiv-2205.04080».GaussianSkewThermalBridge` and
`Papers.«arxiv-2205.04080».GaussianSkewSaturation`.

## Main declarations & source correspondence
- Matrix skew information and Luo uncertainty (`eq:skew`, `eq:Heisenberg_luo`):
  `wignerYanaseSkewInfo`, `quantumVariance`, `luoUncertainty`, `wignerYanaseSkewInfo_nonneg`,
  `wignerYanaseSkewInfo_eq_quantumVariance_of_pure`, `wignerYanaseSkewInfo_le_quantumVariance`,
  `luo_uncertainty_relation`, `heisenberg_density_uncertainty`.
- Invariance properties:
  `wignerYanaseSkewInfo_add_smul_one`, `quantumVariance_add_smul_one`,
  `luoUncertainty_add_smul_one`, `wignerYanaseSkewInfo_smul`, `quantumVariance_smul`,
  `luoUncertainty_smul`, `wignerYanaseSkewInfo_unitary_conj`, `quantumVariance_unitary_conj`,
  `luoUncertainty_unitary_conj`, `trace_comm_unitary_conj`.
-/

public section

namespace Papers.arxiv_2205_04080

open Matrix
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

variable {m : Type*}

/-! ### Subsection 4.3: Wigner–Yanase Skew Information and Luo's Uncertainty Relation -/

section SkewInformation

variable [Fintype m]

theorem hs_trace_re (A : Matrix m m ℂ) :
    (Aᴴ * A).trace.re = ∑ i : m, ∑ j : m, ‖A j i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma hs_trace_re_nonneg (A : Matrix m m ℂ) : 0 ≤ (Aᴴ * A).trace.re := by
  rw [hs_trace_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hs_cauchy_schwarz (A B : Matrix m m ℂ) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ (Aᴴ * A).trace.re * (Bᴴ * B).trace.re := by
  let u : EuclideanSpace ℂ (m × m) := WithLp.toLp 2 (fun p ↦ A p.2 p.1)
  let v : EuclideanSpace ℂ (m × m) := WithLp.toLp 2 (fun p ↦ B p.2 p.1)
  have huv : ⟪u, v⟫_ℂ = (Aᴴ * B).trace := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [u, v, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnorm_sq : ∀ (M : Matrix m m ℂ) (x : EuclideanSpace ℂ (m × m)),
      (∀ p, x.ofLp p = M p.2 p.1) → ‖x‖ ^ 2 = (Mᴴ * M).trace.re := fun M x hx ↦ by
    rw [hs_trace_re, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hx]
  rw [← huv, ← hnorm_sq A u (fun _ ↦ rfl), ← hnorm_sq B v (fun _ ↦ rfl), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u v) 2

private lemma trace_mul_hermitian_eq_ofReal_re {ρ X : Matrix m m ℂ}
    (hρ : ρ.IsHermitian) (hX : X.IsHermitian) :
    (ρ * X).trace = (((ρ * X).trace).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hX.eq, hρ.eq,
      trace_mul_comm])).symm

variable [DecidableEq m]

/-- Wigner–Yanase skew information
$I(\rho, X) = -\frac{1}{2}\mathrm{Re}\,\mathrm{Tr}([\sqrt{\rho}, X]^2)$ (`eq:skew`). -/
noncomputable def wignerYanaseSkewInfo (ρ X : Matrix m m ℂ) : ℝ :=
  (-(1 / 2 : ℂ) * ((CFC.sqrt ρ * X - X * CFC.sqrt ρ) ^ 2).trace).re

theorem wignerYanaseSkewInfo_def (ρ X : Matrix m m ℂ) :
    wignerYanaseSkewInfo ρ X =
      (-(1 / 2 : ℂ) * ((CFC.sqrt ρ * X - X * CFC.sqrt ρ) ^ 2).trace).re := by rfl

/-- Quantum variance
$V(\rho, X) = \mathrm{Re}\,\mathrm{Tr}(\rho X^2) - (\mathrm{Re}\,\mathrm{Tr}(\rho X))^2$. -/
def quantumVariance (ρ X : Matrix m m ℂ) : ℝ :=
  ((ρ * (X ^ 2)).trace).re - ((ρ * X).trace).re ^ 2

theorem quantumVariance_def (ρ X : Matrix m m ℂ) :
    quantumVariance ρ X = ((ρ * (X ^ 2)).trace).re - ((ρ * X).trace).re ^ 2 := by rfl

/-- Luo's quantum uncertainty
$U(\rho, X) = \sqrt{V(\rho, X)^2 - (V(\rho, X) - I(\rho, X))^2}$. -/
noncomputable def luoUncertainty (ρ X : Matrix m m ℂ) : ℝ :=
  Real.sqrt (quantumVariance ρ X ^ 2 - (quantumVariance ρ X - wignerYanaseSkewInfo ρ X) ^ 2)

theorem luoUncertainty_def (ρ X : Matrix m m ℂ) :
    luoUncertainty ρ X = Real.sqrt
      (quantumVariance ρ X ^ 2 - (quantumVariance ρ X - wignerYanaseSkewInfo ρ X) ^ 2) := by rfl

theorem wignerYanaseSkewInfo_eq_half_hs {ρ X : Matrix m m ℂ} (hX : X.IsHermitian) :
    wignerYanaseSkewInfo ρ X = (1 / 2 : ℝ) *
      ((CFC.sqrt ρ * X - X * CFC.sqrt ρ)ᴴ * (CFC.sqrt ρ * X - X * CFC.sqrt ρ)).trace.re := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  let C := CFC.sqrt ρ * X - X * CFC.sqrt ρ
  have hsq : -(C ^ 2) = Cᴴ * C := by
    rw [sq, show Cᴴ = -C by
        dsimp [C]; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX.eq, hS.eq,
          neg_sub],
      Matrix.neg_mul]
  have h1 : wignerYanaseSkewInfo ρ X = ((1 / 2 : ℂ) * (-(C ^ 2)).trace).re := by
    dsimp [wignerYanaseSkewInfo, C]; rw [trace_neg]; ring_nf
  rw [h1, hsq]
  dsimp [C]; simp

/-- Nonnegativity $0 \le I(\rho, X)$ of Wigner–Yanase skew information for Hermitian $X$. -/
theorem wignerYanaseSkewInfo_nonneg (ρ : Matrix m m ℂ) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    0 ≤ wignerYanaseSkewInfo ρ X := by
  rw [wignerYanaseSkewInfo_eq_half_hs hX]
  exact mul_nonneg (by positivity) (hs_trace_re_nonneg _)

private lemma trace_sq_comm_smul {S ρ Z : Matrix m m ℂ} (hSS : S * S = ρ) (sgn : ℂ) :
    ((S * Z + sgn • (Z * S)) * (S * Z + sgn • (Z * S))).trace =
      (2 * sgn) * (ρ * (Z ^ 2)).trace + (1 + sgn ^ 2) * (S * Z * S * Z).trace := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_add, trace_smul, smul_eq_mul]
  rw [show (S * Z * (Z * S)).trace = (ρ * (Z ^ 2)).trace by
      rw [show S * Z * (Z * S) = (S * (Z ^ 2)) * S by simp [sq, Matrix.mul_assoc], trace_mul_comm,
        ← Matrix.mul_assoc, hSS],
    show (Z * S * (S * Z)).trace = (ρ * (Z ^ 2)).trace by
      rw [Matrix.mul_assoc Z S (S * Z), ← Matrix.mul_assoc S S Z, hSS, trace_mul_comm,
        Matrix.mul_assoc, ← sq],
    show (Z * S * (Z * S)).trace = (S * Z * S * Z).trace by
      rw [show Z * S * (Z * S) = (Z * (S * Z)) * S by simp [Matrix.mul_assoc], trace_mul_comm]
      simp [Matrix.mul_assoc],
    show S * Z * (S * Z) = S * Z * S * Z by simp [Matrix.mul_assoc]]
  ring

private lemma wignerYanaseSkewInfo_eq_trace_sub {ρ X : Matrix m m ℂ} (hρ : ρ.PosSemidef) :
    wignerYanaseSkewInfo ρ X =
      ((ρ * (X ^ 2)).trace).re - ((CFC.sqrt ρ * X * CFC.sqrt ρ * X).trace).re := by
  have hexp := trace_sq_comm_smul (Z := X) (CFC.sqrt_mul_sqrt_self ρ hρ.nonneg) (-1 : ℂ)
  rw [neg_one_smul, ← sub_eq_add_neg, ← sq] at hexp
  dsimp [wignerYanaseSkewInfo]
  rw [hexp,
    show -(1 / 2 : ℂ) * ((2 * -1 : ℂ) * (ρ * (X ^ 2)).trace +
        (1 + (-1 : ℂ) ^ 2) * (CFC.sqrt ρ * X * CFC.sqrt ρ * X).trace) =
      (ρ * (X ^ 2)).trace - (CFC.sqrt ρ * X * CFC.sqrt ρ * X).trace by ring,
    Complex.sub_re]

/-- For any pure density matrix ($\rho^2 = \rho$) and Hermitian $X$, $I(\rho, X) = V(\rho, X)$. -/
theorem wignerYanaseSkewInfo_eq_quantumVariance_of_pure {ρ X : Matrix m m ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hpure : ρ * ρ = ρ) (hX : X.IsHermitian) :
    wignerYanaseSkewInfo ρ X = quantumVariance ρ X := by
  let U : Matrix m m ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  have hUU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  let d := hρ.isHermitian.eigenvalues
  let D : Matrix m m ℂ := diagonal (fun i ↦ (d i : ℂ))
  have hspec : ρ = U * D * Uᴴ := by
    have h0 := hρ.isHermitian.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h0
  have hd_idem : ∀ i, d i * d i = d i := fun i ↦ by
    have h1 : Uᴴ * (ρ * ρ) * U = Uᴴ * ρ * U := by rw [hpure]
    rw [show Uᴴ * (ρ * ρ) * U = D * D by
        rw [hspec]; simp [Matrix.mul_assoc, hUU', ← Matrix.mul_assoc Uᴴ U],
      show Uᴴ * ρ * U = D by
        rw [hspec]; simp [Matrix.mul_assoc, hUU', ← Matrix.mul_assoc Uᴴ U]] at h1
    exact Complex.ofReal_injective (by simpa [D] using congr_fun (congr_fun h1 i) i)
  have hd_sum : ∑ i : m, d i = 1 := by
    simpa [D, Matrix.trace, Complex.re_sum] using congrArg Complex.re (show D.trace = 1 by
      rw [← htr, hspec, trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul])
  have hex : ∃ k : m, d k ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    simp [hall] at hd_sum
  obtain ⟨k, hdk⟩ := hex
  have hdk1 : d k = 1 := mul_left_cancel₀ hdk ((hd_idem k).trans (mul_one _).symm)
  have hd_eq : ∀ i : m, (d i : ℂ) = if i = k then 1 else 0 := fun i ↦
    if hik : i = k then by subst hik; simp [hdk1]
    else by
      have hpair : d k + d i ≤ ∑ j : m, d j := by
        rw [← Finset.sum_pair (Ne.symm hik)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ hρ.eigenvalues_nonneg j
      have hdi0 : d i = 0 := le_antisymm (by linarith) (hρ.eigenvalues_nonneg i)
      simp [hik, hdi0]
  let Y := Uᴴ * X * U
  have hUY : ∀ M : Matrix m m ℂ, (U * M * Uᴴ * X).trace = (M * Y).trace := fun M ↦ by
    dsimp [Y]; rw [Matrix.mul_assoc U M, Matrix.mul_assoc, trace_mul_comm]; simp [Matrix.mul_assoc]
  have hDY : ∀ M : Matrix m m ℂ, (D * M).trace = M k k := fun M ↦ by simp [D, Matrix.trace, hd_eq]
  have hDYD : D * Y * D = Y k k • D := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.diagonal_apply, hd_eq, smul_eq_mul]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj, @eq_comm _ k j]
  have htr1 : (ρ * X).trace = Y k k := by rw [hspec, hUY, hDY]
  have htr2 : (ρ * X * ρ * X).trace = (ρ * X).trace ^ 2 := by
    rw [show ρ * X * ρ * X = U * (D * Y * D) * Uᴴ * X by
        dsimp [Y]; rw [hspec]; simp [Matrix.mul_assoc],
      hUY, hDYD, Matrix.smul_mul, trace_smul, hDY, htr1, smul_eq_mul, sq]
  rw [wignerYanaseSkewInfo_eq_trace_sub hρ, CFC.sqrt_unique hpure hρ.nonneg, htr2,
    show ((ρ * X).trace ^ 2).re = ((ρ * X).trace).re ^ 2 by
      conv_lhs => rw [trace_mul_hermitian_eq_ofReal_re hρ.isHermitian hX]
      rw [← Complex.ofReal_pow, Complex.ofReal_re],
    quantumVariance]

private lemma shifted_obs_identities {ρ X : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : X.IsHermitian) :
    let X₀ := X - (((ρ * X).trace).re : ℂ) • (1 : Matrix m m ℂ)
    let S := CFC.sqrt ρ
    X₀.IsHermitian ∧ wignerYanaseSkewInfo ρ X = wignerYanaseSkewInfo ρ X₀ ∧
      quantumVariance ρ X = ((ρ * (X₀ ^ 2)).trace).re ∧
      ((S * X₀ - X₀ * S)ᴴ * (S * X₀ - X₀ * S)).trace.re = 2 * wignerYanaseSkewInfo ρ X ∧
      ((S * X₀ + X₀ * S)ᴴ * (S * X₀ + X₀ * S)).trace.re =
        2 * (2 * quantumVariance ρ X - wignerYanaseSkewInfo ρ X) := by
  intro X₀ S
  let μ : ℝ := ((ρ * X).trace).re
  have hX₀_herm : X₀.IsHermitian := by
    change X₀ᴴ = X₀
    dsimp [X₀]; simp [conjTranspose_sub, conjTranspose_smul, hX.eq]
  have hskew_eq : wignerYanaseSkewInfo ρ X = wignerYanaseSkewInfo ρ X₀ := by
    dsimp [wignerYanaseSkewInfo, X₀]; simp [Matrix.mul_sub, Matrix.sub_mul]
  have hvar_eq : quantumVariance ρ X = ((ρ * (X₀ ^ 2)).trace).re := by
    have hsq0 : X₀ ^ 2 = X ^ 2 - ((2 * μ : ℝ) : ℂ) • X + ((μ ^ 2 : ℝ) : ℂ) • 1 := by
      change (X - (μ : ℂ) • 1) ^ 2 = _
      simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      ext i j; simp; ring
    have htr0 : (ρ * (X₀ ^ 2)).trace = (ρ * (X ^ 2)).trace - ((μ ^ 2 : ℝ) : ℂ) := by
      rw [hsq0, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        trace_add, trace_sub, trace_smul, trace_smul,
        trace_mul_hermitian_eq_ofReal_re hρ.isHermitian hX, htr]
      simp; ring
    rw [htr0, Complex.sub_re, Complex.ofReal_re, quantumVariance]
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hA2 : ((S * X₀ + X₀ * S)ᴴ * (S * X₀ + X₀ * S)).trace.re =
      2 * (2 * quantumVariance ρ X - wignerYanaseSkewInfo ρ X) := by
    have hexp := trace_sq_comm_smul (Z := X₀) (CFC.sqrt_mul_sqrt_self ρ hρ.nonneg) 1
    rw [one_smul] at hexp
    have hsub := wignerYanaseSkewInfo_eq_trace_sub (X := X₀) hρ
    have hre := congrArg Complex.re hexp
    norm_num [Complex.add_re, Complex.mul_re] at hre
    rw [show (S * X₀ + X₀ * S)ᴴ = S * X₀ + X₀ * S by
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hX₀_herm.eq,
        hS_psd.isHermitian.eq, add_comm]]
    dsimp [S] at hsub hre ⊢
    linarith [hvar_eq, hskew_eq, hsub, hre]
  exact ⟨hX₀_herm, hskew_eq, hvar_eq,
    by rw [hskew_eq, wignerYanaseSkewInfo_eq_half_hs hX₀_herm]; ring, hA2⟩

/-- For any density matrix and Hermitian $X$, $I(\rho, X) \le V(\rho, X)$. -/
theorem wignerYanaseSkewInfo_le_quantumVariance {ρ X : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : X.IsHermitian) :
    wignerYanaseSkewInfo ρ X ≤ quantumVariance ρ X := by
  obtain ⟨hX₀, hskew, hvar, _, _⟩ := shifted_obs_identities hρ htr hX
  let X₀ := X - (((ρ * X).trace).re : ℂ) • (1 : Matrix m m ℂ)
  let S := CFC.sqrt ρ
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hnn : 0 ≤ (S * X₀ * S * X₀).trace.re := by
    rw [show (S * X₀ * S * X₀).trace = (X₀ * S * X₀ * S).trace by
        rw [show S * X₀ * S * X₀ = (S * (X₀ * S)) * X₀ by simp [Matrix.mul_assoc], trace_mul_comm]
        simp [Matrix.mul_assoc],
      ← hS_psd.trace_sqrt_mul_mul_sqrt_mul_self X₀]
    nth_rw 1 [← (Matrix.isHermitian_sqrt_mul_mul_sqrt S hX₀).eq]
    exact hs_trace_re_nonneg (CFC.sqrt S * X₀ * CFC.sqrt S)
  rw [hskew, hvar, wignerYanaseSkewInfo_eq_trace_sub hρ]
  linarith

private lemma luoUncertainty_sq {ρ Z : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hZ : Z.IsHermitian) :
    luoUncertainty ρ Z ^ 2 =
      wignerYanaseSkewInfo ρ Z * (2 * quantumVariance ρ Z - wignerYanaseSkewInfo ρ Z) := by
  have hI := wignerYanaseSkewInfo_nonneg ρ hZ
  have hV := wignerYanaseSkewInfo_le_quantumVariance hρ htr hZ
  rw [luoUncertainty,
    show quantumVariance ρ Z ^ 2 - (quantumVariance ρ Z - wignerYanaseSkewInfo ρ Z) ^ 2 =
      wignerYanaseSkewInfo ρ Z * (2 * quantumVariance ρ Z - wignerYanaseSkewInfo ρ Z) by ring,
    Real.sq_sqrt (mul_nonneg hI (by linarith))]

/-- Luo uncertainty relation $U(\rho, X)\,U(\rho, Y) \ge \frac{1}{4}\|\mathrm{Tr}(\rho [X, Y])\|^2$
(`eq:Heisenberg_luo`). -/
theorem luo_uncertainty_relation {ρ X Y : Matrix m m ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (1 / 4 : ℝ) * ‖(ρ * (X * Y - Y * X)).trace‖ ^ 2 ≤ luoUncertainty ρ X * luoUncertainty ρ Y := by
  obtain ⟨hX₀, _, _, hA1X, hA2X⟩ := shifted_obs_identities hρ htr hX
  obtain ⟨hY₀, _, _, hA1Y, hA2Y⟩ := shifted_obs_identities hρ htr hY
  let X₀ := X - (((ρ * X).trace).re : ℂ) • (1 : Matrix m m ℂ)
  let Y₀ := Y - (((ρ * Y).trace).re : ℂ) • (1 : Matrix m m ℂ)
  let S := CFC.sqrt ρ
  have hSh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hcross : ∀ (M N : Matrix m m ℂ), M.IsHermitian →
      ((S * M - M * S)ᴴ * (S * N + N * S)).trace = -(ρ * (M * N - N * M)).trace := fun M N hM ↦ by
    rw [show (S * M - M * S)ᴴ = M * S - S * M by
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hM.eq, hSh.eq],
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, trace_sub, trace_add, trace_add,
      show (M * S * (S * N)).trace = (ρ * (N * M)).trace by
        rw [Matrix.mul_assoc M S (S * N), ← Matrix.mul_assoc S S N, hSS, trace_mul_comm,
          Matrix.mul_assoc],
      show (M * S * (N * S)).trace = (S * M * (S * N)).trace by
        rw [show M * S * (N * S) = (M * (S * N)) * S by simp [Matrix.mul_assoc], trace_mul_comm]
        simp [Matrix.mul_assoc],
      show (S * M * (N * S)).trace = (ρ * (M * N)).trace by
        rw [show S * M * (N * S) = (S * (M * N)) * S by simp [Matrix.mul_assoc], trace_mul_comm,
          ← Matrix.mul_assoc, hSS],
      Matrix.mul_sub, trace_sub]
    ring
  have hcomm0 : X₀ * Y₀ - Y₀ * X₀ = X * Y - Y * X := by
    dsimp [X₀, Y₀]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, smul_sub, smul_smul]
    ext i j; simp; ring
  have hcs1 := hs_cauchy_schwarz (S * X₀ - X₀ * S) (S * Y₀ + Y₀ * S)
  have hcs2 := hs_cauchy_schwarz (S * Y₀ - Y₀ * S) (S * X₀ + X₀ * S)
  rw [hcross X₀ Y₀ hX₀, hcomm0, norm_neg] at hcs1
  rw [hcross Y₀ X₀ hY₀, show Y₀ * X₀ - X₀ * Y₀ = -(X * Y - Y * X) by rw [← hcomm0]; abel,
    Matrix.mul_neg, trace_neg, norm_neg, norm_neg] at hcs2
  have hmul := mul_le_mul hcs1 hcs2 (sq_nonneg _)
    (mul_nonneg (hs_trace_re_nonneg _) (hs_trace_re_nonneg _))
  rw [hA1X, hA2Y, hA1Y, hA2X] at hmul
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by rw [mul_pow, mul_pow, luoUncertainty_sq hρ htr hX, luoUncertainty_sq hρ htr hY]; nlinarith)

/-- Heisenberg uncertainty bound
$\sqrt{V(\rho, X)}\sqrt{V(\rho, Y)} \ge \frac{1}{2}\|\mathrm{Tr}(\rho [X, Y])\|$ derived from
Luo's uncertainty relation. -/
theorem heisenberg_density_uncertainty {ρ X Y : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (1 / 2 : ℝ) * ‖(ρ * (X * Y - Y * X)).trace‖ ≤
      Real.sqrt (quantumVariance ρ X) * Real.sqrt (quantumVariance ρ Y) := by
  have hVX :=
    (wignerYanaseSkewInfo_nonneg ρ hX).trans (wignerYanaseSkewInfo_le_quantumVariance hρ htr hX)
  have hVY :=
    (wignerYanaseSkewInfo_nonneg ρ hY).trans (wignerYanaseSkewInfo_le_quantumVariance hρ htr hY)
  have hU_le : ∀ Z : Matrix m m ℂ, Z.IsHermitian → luoUncertainty ρ Z ≤ quantumVariance ρ Z :=
    fun Z hZ ↦ le_of_pow_le_pow_left₀ two_ne_zero
      ((wignerYanaseSkewInfo_nonneg ρ hZ).trans (wignerYanaseSkewInfo_le_quantumVariance hρ htr hZ))
      (by
        rw [luoUncertainty_sq hρ htr hZ]
        nlinarith [sq_nonneg (quantumVariance ρ Z - wignerYanaseSkewInfo ρ Z)])
  have hluo := luo_uncertainty_relation hρ htr hX hY
  have hmul := mul_le_mul (hU_le X hX) (hU_le Y hY) (Real.sqrt_nonneg _) hVX
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by rw [mul_pow, mul_pow, Real.sq_sqrt hVX, Real.sq_sqrt hVY]; linarith)

private lemma norm_sq_invSqrt2C : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]

omit [Fintype m] [DecidableEq m] in
private lemma isHermitian_smul_real (c : ℝ) {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    ((c : ℂ) • X).IsHermitian := by
  simpa [Matrix.IsHermitian, conjTranspose_smul] using congrArg ((c : ℂ) • ·) hX

private lemma unitary_conj_mul {W : Matrix m m ℂ} (hW' : Wᴴ * W = 1) (A B : Matrix m m ℂ) :
    (W * A * Wᴴ) * (W * B * Wᴴ) = W * (A * B) * Wᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hW', Matrix.one_mul]

private lemma trace_unitary_conj {W : Matrix m m ℂ} (hW' : Wᴴ * W = 1) (A : Matrix m m ℂ) :
    (W * A * Wᴴ).trace = A.trace := by
  rw [Matrix.mul_assoc W A Wᴴ, trace_mul_comm, Matrix.mul_assoc A Wᴴ W, hW', Matrix.mul_one]

/-- Shift invariance of Wigner–Yanase skew information under real scalar multiples of `1`. -/
theorem wignerYanaseSkewInfo_add_smul_one (ρ X : Matrix m m ℂ) (c : ℝ) :
    wignerYanaseSkewInfo ρ (X + (c : ℂ) • 1) = wignerYanaseSkewInfo ρ X := by
  rw [wignerYanaseSkewInfo, wignerYanaseSkewInfo]
  simp [Matrix.mul_add, Matrix.add_mul]

/-- Shift invariance of quantum variance under real scalar multiples of `1`. -/
theorem quantumVariance_add_smul_one {ρ X : Matrix m m ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hX : X.IsHermitian) (c : ℝ) :
    quantumVariance ρ (X + (c : ℂ) • 1) = quantumVariance ρ X := by
  have hre_tr : ((ρ * X).trace) = (((ρ * X).trace).re : ℂ) :=
    trace_mul_hermitian_eq_ofReal_re hρ hX
  have hsq : (X + (c : ℂ) • 1) ^ 2 = X ^ 2 + ((2 * c : ℝ) : ℂ) • X + ((c ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp; ring
  have h1 : ((ρ * ((X + (c : ℂ) • 1) ^ 2)).trace).re =
      ((ρ * (X ^ 2)).trace).re + 2 * c * ((ρ * X).trace).re + c ^ 2 := by
    rw [hsq, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      trace_add, trace_add, trace_smul, trace_smul, htr, hre_tr]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_im, zero_mul, add_zero]
  have h2 : ((ρ * (X + (c : ℂ) • 1)).trace).re = ((ρ * X).trace).re + c := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, htr, hre_tr]
    simp
  rw [quantumVariance, h1, h2, quantumVariance]
  ring

/-- Shift invariance of Luo's uncertainty under real scalar multiples of `1`. -/
theorem luoUncertainty_add_smul_one {ρ X : Matrix m m ℂ} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hX : X.IsHermitian) (c : ℝ) :
    luoUncertainty ρ (X + (c : ℂ) • 1) = luoUncertainty ρ X := by
  rw [luoUncertainty, luoUncertainty, wignerYanaseSkewInfo_add_smul_one,
    quantumVariance_add_smul_one hρ htr hX]

/-- Scaling of Wigner–Yanase skew information under real rescaling of the observable. -/
theorem wignerYanaseSkewInfo_smul (ρ X : Matrix m m ℂ) (c : ℝ) :
    wignerYanaseSkewInfo ρ ((c : ℂ) • X) = c ^ 2 * wignerYanaseSkewInfo ρ X := by
  rw [wignerYanaseSkewInfo, wignerYanaseSkewInfo]
  have hcomm : CFC.sqrt ρ * ((c : ℂ) • X) - ((c : ℂ) • X) * CFC.sqrt ρ =
      (c : ℂ) • (CFC.sqrt ρ * X - X * CFC.sqrt ρ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [hcomm, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq (c : ℂ),
    ← sq (CFC.sqrt ρ * X - X * CFC.sqrt ρ), trace_smul, smul_eq_mul,
    show -(1 / 2 : ℂ) * ((c : ℂ) ^ 2 * ((CFC.sqrt ρ * X - X * CFC.sqrt ρ) ^ 2).trace) =
      ((c ^ 2 : ℝ) : ℂ) * (-(1 / 2 : ℂ) * ((CFC.sqrt ρ * X - X * CFC.sqrt ρ) ^ 2).trace) by
      push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Scaling of quantum variance under real rescaling of the observable. -/
theorem quantumVariance_smul (ρ X : Matrix m m ℂ) (c : ℝ) :
    quantumVariance ρ ((c : ℂ) • X) = c ^ 2 * quantumVariance ρ X := by
  rw [quantumVariance, quantumVariance]
  simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Scaling of Luo's uncertainty under real rescaling of the observable. -/
theorem luoUncertainty_smul (ρ X : Matrix m m ℂ) (c : ℝ) :
    luoUncertainty ρ ((c : ℂ) • X) = c ^ 2 * luoUncertainty ρ X := by
  rw [luoUncertainty, luoUncertainty, quantumVariance_smul, wignerYanaseSkewInfo_smul,
    show (c ^ 2 * quantumVariance ρ X) ^ 2 -
        (c ^ 2 * quantumVariance ρ X - c ^ 2 * wignerYanaseSkewInfo ρ X) ^ 2 =
      (c ^ 2) ^ 2 * (quantumVariance ρ X ^ 2 -
        (quantumVariance ρ X - wignerYanaseSkewInfo ρ X) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg (c ^ 2)), Real.sqrt_sq (sq_nonneg c)]

private lemma cfcSqrt_unitary_conj {ρ W : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hW' : Wᴴ * W = 1) :
    CFC.sqrt (W * ρ * Wᴴ) = W * CFC.sqrt ρ * Wᴴ := by
  refine CFC.sqrt_unique (b := W * CFC.sqrt ρ * Wᴴ) ?_ ?_
  · rw [unitary_conj_mul hW', CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  · rw [Matrix.nonneg_iff_posSemidef]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).mul_mul_conjTranspose_same W

/-- Unitary invariance of Wigner–Yanase skew information. -/
theorem wignerYanaseSkewInfo_unitary_conj {ρ X W : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (_hWW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) :
    wignerYanaseSkewInfo (W * ρ * Wᴴ) (W * X * Wᴴ) = wignerYanaseSkewInfo ρ X := by
  rw [wignerYanaseSkewInfo, wignerYanaseSkewInfo, cfcSqrt_unitary_conj hρ hW']
  have hcomm : (W * CFC.sqrt ρ * Wᴴ) * (W * X * Wᴴ) - (W * X * Wᴴ) * (W * CFC.sqrt ρ * Wᴴ) =
      W * (CFC.sqrt ρ * X - X * CFC.sqrt ρ) * Wᴴ := by
    rw [unitary_conj_mul hW', unitary_conj_mul hW', ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [hcomm, sq, unitary_conj_mul hW', trace_unitary_conj hW', ← sq]

/-- Unitary invariance of quantum variance. -/
theorem quantumVariance_unitary_conj {ρ X W : Matrix m m ℂ} (_hWW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) :
    quantumVariance (W * ρ * Wᴴ) (W * X * Wᴴ) = quantumVariance ρ X := by
  rw [quantumVariance, quantumVariance, sq, unitary_conj_mul hW', unitary_conj_mul hW',
    unitary_conj_mul hW', trace_unitary_conj hW', trace_unitary_conj hW', ← sq]

/-- Unitary invariance of Luo's quantum uncertainty. -/
theorem luoUncertainty_unitary_conj {ρ X W : Matrix m m ℂ} (hρ : ρ.PosSemidef)
    (hWW : W * Wᴴ = 1) (hW' : Wᴴ * W = 1) :
    luoUncertainty (W * ρ * Wᴴ) (W * X * Wᴴ) = luoUncertainty ρ X := by
  rw [luoUncertainty, luoUncertainty, wignerYanaseSkewInfo_unitary_conj hρ hWW hW',
    quantumVariance_unitary_conj hWW hW']

/-- Unitary invariance of the commutator expectation trace $\mathrm{Tr}(\rho [X, Y])$. -/
theorem trace_comm_unitary_conj {ρ X Y W : Matrix m m ℂ} (hW' : Wᴴ * W = 1) :
    ((W * ρ * Wᴴ) * ((W * X * Wᴴ) * (W * Y * Wᴴ) - (W * Y * Wᴴ) * (W * X * Wᴴ))).trace =
      (ρ * (X * Y - Y * X)).trace := by
  rw [unitary_conj_mul hW', unitary_conj_mul hW', ← Matrix.sub_mul, ← Matrix.mul_sub,
    unitary_conj_mul hW', trace_unitary_conj hW']

end SkewInformation

end Papers.arxiv_2205_04080
