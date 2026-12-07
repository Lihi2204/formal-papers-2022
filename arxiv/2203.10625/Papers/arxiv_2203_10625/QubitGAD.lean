module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrikant Utagi, Subhashish Banerjee, R.
   Srikanth, "On the eternal non-Markovianity of non-unital quantum channels", arXiv:2203.10625
   (v1), https://arxiv.org/abs/2203.10625, DOI: https://doi.org/10.1142/S0219749923500399.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2203_10625.PauliENM

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Qubit Generalized Amplitude Damping Channel and Impossibility of Eternal Non-Markovianity

Section II.B of Shrikant Utagi, Subhashish Banerjee, and R. Srikanth, *On the eternal
non-Markovianity of non-unital quantum channels* (`arXiv:2203.10625v2`, L270--398).

## Main declarations

- `Papers.arxiv_2203_10625.qubitGADKraus`, `Papers.arxiv_2203_10625.qubitGADChannel`,
  `Papers.arxiv_2203_10625.lemma_one_damping_deriv_nonneg`.
- `Papers.arxiv_2203_10625.qubitBlochMatrix_qubitGADChannel`,
  `Papers.arxiv_2203_10625.qubitGADDampingMatrix`,
  `Papers.arxiv_2203_10625.maxEigenvalue_symm_qubitGADDampingMatrix`,
  `Papers.arxiv_2203_10625.not_eternally_traceDistance_increasing_qubitGAD`.
- `Papers.arxiv_2203_10625.qubitGADGenerator`, `Papers.arxiv_2203_10625.qubitGADRate1`,
  `Papers.arxiv_2203_10625.qubitGADRate2`, `Papers.arxiv_2203_10625.hasDerivAt_qubitGADChannel`,
  `Papers.arxiv_2203_10625.isCPDivisible_qubitGADChannel_const`,
  `Papers.arxiv_2203_10625.not_isEternallyCPIndivisible_qubitGADChannel`,
  `Papers.arxiv_2203_10625.exists_qubitGADRates_nonneg_on_Ioo`,
  `Papers.arxiv_2203_10625.qubitGAD_literal_p_convention_swap`.

## Source correspondence

- `arXiv_version.tex` L272--395; `hasDerivAt_qubitGADChannel` and `hasDerivAt_qubitGADChannel_swap`
  link the $\sqrt{1 - p}$ convention and the $p$ convention.

## Formalization Notes

-  (`arXiv_version.tex` L273--288) places $\sqrt{1 - p}$ on
  $E_1, E_2$ and $\sqrt{p}$ on $E_3, E_4$, which corresponds to replacing $p$ with $1 - p$ (or
  swapping $\gamma_1 \leftrightarrow \gamma_2$) in  (L382--385;
  witnessed by `qubitGAD_literal_p_convention_swap`).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_10625

open Matrix Complex Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma vec_fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

/-! ### 1. Qubit GAD Kraus Operators, Entrywise Action, and Initial Derivative Constraint -/

/-- Four Kraus operators $E_1, E_2, E_3, E_4$ of qubit GAD. -/
def qubitGADKraus (p lam : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Real.sqrt (1 - p) • (Matrix.single 0 0 1 + Real.sqrt (1 - lam) • Matrix.single 1 1 1)
  | 1 => (Real.sqrt (1 - p) * Real.sqrt lam) • Matrix.single 0 1 1
  | 2 => Real.sqrt p • (Real.sqrt (1 - lam) • Matrix.single 0 0 1 + Matrix.single 1 1 1)
  | 3 => (Real.sqrt p * Real.sqrt lam) • Matrix.single 1 0 1
@[simp] theorem qubitGADKraus_zero (p lam : ℝ) : qubitGADKraus p lam 0 =
    Real.sqrt (1 - p) • (Matrix.single 0 0 1 + Real.sqrt (1 - lam) • Matrix.single 1 1 1) := by rfl
@[simp] theorem qubitGADKraus_one (p lam : ℝ) :
    qubitGADKraus p lam 1 = (Real.sqrt (1 - p) * Real.sqrt lam) • Matrix.single 0 1 1 := by rfl
@[simp] theorem qubitGADKraus_two (p lam : ℝ) : qubitGADKraus p lam 2 =
    Real.sqrt p • (Real.sqrt (1 - lam) • Matrix.single 0 0 1 + Matrix.single 1 1 1) := by rfl
@[simp] theorem qubitGADKraus_three (p lam : ℝ) :
    qubitGADKraus p lam 3 = (Real.sqrt p * Real.sqrt lam) • Matrix.single 1 0 1 := by rfl

/-- Qubit generalized amplitude damping channel $\mathcal{E}_{p,\lambda}(\rho) =
\sum_{r=0}^3 E_r \rho E_r^\dagger$. -/
def qubitGADChannel (p lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausChannel (qubitGADKraus p lam)
theorem qubitGADChannel_def (p lam : ℝ) :
    qubitGADChannel p lam = krausChannel (qubitGADKraus p lam) := by rfl
theorem qubitGADChannel_apply (p lam : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitGADChannel p lam ρ = krausChannel (qubitGADKraus p lam) ρ := by rfl

/-- Entrywise action of `qubitGADChannel p lam` on $M_2(\mathbb{C})$ for $p, \lambda \in [0, 1]$. -/
theorem qubitGADChannel_apply_entries {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitGADChannel p lam ρ 0 0 =
        ((1 - lam : ℝ) : ℂ) * ρ 0 0 + (((1 - p) * lam : ℝ) : ℂ) * (ρ 0 0 + ρ 1 1) ∧
      qubitGADChannel p lam ρ 1 1 =
        ((1 - lam : ℝ) : ℂ) * ρ 1 1 + ((p * lam : ℝ) : ℂ) * (ρ 0 0 + ρ 1 1) ∧
      qubitGADChannel p lam ρ 0 1 = (Real.sqrt (1 - lam) : ℂ) * ρ 0 1 ∧
      qubitGADChannel p lam ρ 1 0 = (Real.sqrt (1 - lam) : ℂ) * ρ 1 0 := by
  have ha : (Real.sqrt (1 - p) : ℂ) ^ 2 = 1 - p := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hb : (Real.sqrt p : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt hp0
  have hc : (Real.sqrt (1 - lam) : ℂ) ^ 2 = 1 - lam := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hs : (Real.sqrt lam : ℂ) ^ 2 = lam := by exact_mod_cast Real.sq_sqrt hlam0
  rw [qubitGADChannel_def, krausChannel_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [qubitGADKraus_zero, qubitGADKraus_one, qubitGADKraus_two, qubitGADKraus_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.single_apply, Complex.real_smul, star_add, star_mul', RCLike.star_def,
      Complex.conj_ofReal] <;> norm_num <;> ring_nf <;>
    [rw [ha, hb, hc, hs]; rw [ha, hb, hc, hs]; rw [ha, hb]; rw [ha, hb]] <;> ring

/-- For $p, \lambda \in [0, 1]$, `qubitGADChannel p lam` is a CPTP quantum channel. -/
theorem isQuantumChannel_qubitGADChannel {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : IsQuantumChannel (qubitGADChannel p lam) := by
  have ha : (Real.sqrt (1 - p) : ℂ) ^ 2 = 1 - p := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hb : (Real.sqrt p : ℂ) ^ 2 = p := by exact_mod_cast Real.sq_sqrt hp0
  have hc : (Real.sqrt (1 - lam) : ℂ) ^ 2 = 1 - lam := by exact_mod_cast Real.sq_sqrt (by linarith)
  have hs : (Real.sqrt lam : ℂ) ^ 2 = lam := by exact_mod_cast Real.sq_sqrt hlam0
  rw [qubitGADChannel_def]
  refine isQuantumChannel_krausChannel (matrix_fin2_ext ?_
    (by rw [Fin.sum_univ_four]; simp [Matrix.mul_apply, Matrix.single_apply])
    (by rw [Fin.sum_univ_four]; simp [Matrix.mul_apply, Matrix.single_apply]) ?_) <;> {
    rw [Fin.sum_univ_four]
    simp only [qubitGADKraus_zero, qubitGADKraus_one, qubitGADKraus_two, qubitGADKraus_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.single_apply, Matrix.one_apply, Complex.real_smul, RCLike.star_def]
    norm_num; ring_nf; rw [ha, hb, hc, hs]; ring }

/-- For $0 < \lambda \le 1$ and $p \in [0, 1]$, `qubitGADChannel p lam` is unital iff $p = 1/2$. -/
theorem isUnitalMap_qubitGADChannel_iff {p lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsUnitalMap (qubitGADChannel p lam) ↔ p = 1 / 2 := by
  rw [isUnitalMap_iff]
  obtain ⟨h00, h11, h01, h10⟩ := qubitGADChannel_apply_entries hp0 hp1 hlam0.le hlam1 1
  refine ⟨fun hunital ↦ ?_, fun hp ↦ ?_⟩
  · have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hunital
    rw [h00] at h
    simp only [Matrix.one_apply_eq, add_re, mul_re, ofReal_re, ofReal_im, one_re, mul_one] at h
    nlinarith
  · subst hp; exact matrix_fin2_ext (by rw [h00]; simp; ring) (by rw [h01]; simp)
      (by rw [h10]; simp) (by rw [h11]; simp; ring)

/-- Trace preservation of `qubitGADChannel p lam` ($p \in [0, 1]$) forces $0 \le \lambda$. -/
theorem nonneg_of_isTracePreservingMap_qubitGADChannel {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (htr : IsTracePreservingMap (qubitGADChannel p lam)) : 0 ≤ lam := by
  by_contra hlt; have hneg : lam < 0 := not_le.mp hlt
  have h1 := congr_arg Complex.re (htr 1)
  rw [qubitGADChannel_def, krausChannel_apply, Fin.sum_univ_four] at h1
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, qubitGADKraus_zero,
    qubitGADKraus_one, qubitGADKraus_two, qubitGADKraus_three,
    Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero, zero_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, Matrix.one_apply,
    Complex.real_smul, RCLike.star_def] at h1
  norm_num [← ofReal_mul, ← sq, ← ofReal_pow, ofReal_re, mul_pow, Real.sq_sqrt (by linarith :
    0 ≤ 1 - p), Real.sq_sqrt hp0, Real.sq_sqrt (by linarith : 0 ≤ 1 - lam)] at h1; linarith

/-- For $p, \lambda \in [0, 1]$, `qubitGADChannel p lam = LinearMap.id` iff $\lambda = 0$. -/
theorem qubitGADChannel_eq_id_iff {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : qubitGADChannel p lam = LinearMap.id ↔ lam = 0 := by
  refine ⟨fun hid ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re)
      (LinearMap.congr_fun hid (Matrix.single 0 1 1))
    rw [(qubitGADChannel_apply_entries hp0 hp1 hlam0 hlam1 (Matrix.single 0 1 1)).2.2.1] at h
    simp only [LinearMap.id_apply, Matrix.single_apply] at h; norm_num at h; exact h
  · subst h0; ext1 ρ
    obtain ⟨h00, h11, h01, h10⟩ := qubitGADChannel_apply_entries hp0 hp1 le_rfl zero_le_one ρ
    exact matrix_fin2_ext (by simpa using h00) (by simpa using h01) (by simpa using h10)
      (by simpa using h11)

/-- Initial damping-rate nonnegativity. -/
theorem lemma_one_damping_deriv_nonneg {p lam : ℝ → ℝ} {dlam : ℝ}
    (hid : qubitGADChannel (p 0) (lam 0) = LinearMap.id)
    (hch : ∀ t ≥ 0,
      0 ≤ p t ∧ p t ≤ 1 ∧ lam t ≤ 1 ∧ IsQuantumChannel (qubitGADChannel (p t) (lam t)))
    (hd : HasDerivWithinAt lam dlam (Set.Ici 0) 0) :
    (lam 0 = 0 ∧ ∀ t ≥ 0, 0 ≤ lam t) ∧ 0 ≤ dlam := by
  have hnn : ∀ t ≥ 0, 0 ≤ lam t := fun t ht ↦ nonneg_of_isTracePreservingMap_qubitGADChannel
    (hch t ht).1 (hch t ht).2.1 (hch t ht).2.2.2.isTracePreservingMap
  have hlam0 : lam 0 = 0 := (qubitGADChannel_eq_id_iff (hch 0 le_rfl).1 (hch 0 le_rfl).2.1
    (hnn 0 le_rfl) (hch 0 le_rfl).2.2.1).mp hid
  have hsl : Tendsto (slope lam 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds dlam) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (hd.mono Set.Ioi_subset_Ici_self)
  refine ⟨⟨hlam0, hnn⟩, ge_of_tendsto hsl (eventually_nhdsWithin_iff.mpr
    (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_))⟩
  rw [slope_def_field, hlam0, sub_zero, sub_zero]; exact div_nonneg (hnn t ht.le) ht.le

/-! ### 2. Affine Bloch Representation -/

private lemma qubitGADChannel_pauliBasis {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (j : Fin 3) : qubitGADChannel p lam (pauliBasis j) =
      (![Real.sqrt (1 - lam), Real.sqrt (1 - lam), 1 - lam] j) • pauliBasis j := by
  obtain ⟨h00, h11, h01, h10⟩ := qubitGADChannel_apply_entries hp0 hp1 hlam0 hlam1 (pauliBasis j)
  fin_cases j <;> dsimp only <;> [
    (simp only [Fin.zero_eta] at h00 h11 h01 h10 ⊢; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [h00, h11, h01, h10, pauliBasis_zero_apply, Complex.real_smul]);
    (simp only [Fin.mk_one] at h00 h11 h01 h10 ⊢; refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [h00, h11, h01, h10, pauliBasis_one_apply, Complex.real_smul]);
    (have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl; rw [h2] at h00 h11 h01 h10 ⊢
     refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [h00, h11, h01, h10, pauliBasis_two_apply, Complex.real_smul])]

/-- Bloch $3 \times 3$ damping matrix $M$ of `qubitGADChannel p lam`. -/
theorem qubitBlochMatrix_qubitGADChannel {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) : qubitBlochMatrix (qubitGADChannel p lam) =
      Matrix.diagonal ![Real.sqrt (1 - lam), Real.sqrt (1 - lam), 1 - lam] := by
  ext i j; rw [qubitBlochMatrix_apply, qubitGADChannel_pauliBasis hp0 hp1 hlam0 hlam1 j,
    Matrix.mul_smul, trace_smul, trace_pauliBasis_mul_pauliBasis, Matrix.diagonal_apply]
  by_cases hij : i = j; · simp [hij]; ring
  · simp [hij]

/-- Bloch shift vector $\tau = (0, 0, (1 - 2p)\lambda)^T$. -/
theorem qubitBlochShift_qubitGADChannel {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    qubitBlochShift (qubitGADChannel p lam) = ![0, 0, (1 - 2 * p) * lam] := by
  obtain ⟨h00, h11, h01, h10⟩ := qubitGADChannel_apply_entries hp0 hp1 hlam0 hlam1 1
  refine vec_fin3_ext
    (by rw [qubitBlochShift_apply, Matrix.trace, Fin.sum_univ_two]
        simp [Matrix.mul_apply, Fin.sum_univ_two, pauliBasis_zero_apply, h01, h10])
    (by rw [qubitBlochShift_apply, Matrix.trace, Fin.sum_univ_two]
        simp [Matrix.mul_apply, Fin.sum_univ_two, pauliBasis_one_apply, h01, h10]) ?_
  rw [qubitBlochShift_apply, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliBasis_two_apply, h00,
    h11, h01, h10, Matrix.one_apply]; norm_num; ring

/-- Affine Bloch law $\vec{r}(\mathcal{E}_{p,\lambda}(\rho)) = M \vec{r}(\rho) + \vec{\tau}$. -/
theorem qubitBlochVector_qubitGADChannel {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) : qubitBlochVector (qubitGADChannel p lam ρ) =
      Matrix.diagonal ![Real.sqrt (1 - lam), Real.sqrt (1 - lam), 1 - lam] *ᵥ
        qubitBlochVector ρ + ![0, 0, (1 - 2 * p) * lam] := by
  rw [qubitBlochVector_def, qubitBlochVector_def,
    blochCoord_apply_eq_affine qubitGellMannBasis (qubitGADChannel p lam) hρ htr,
    ← qubitBlochMatrix_def, ← qubitBlochShift_def, qubitBlochMatrix_qubitGADChannel hp0 hp1 hlam0
    hlam1, qubitBlochShift_qubitGADChannel hp0 hp1 hlam0 hlam1]

/-! ### 3. Damping Matrix $D(t)$, Composition, and Impossibility of Eternal P-Indivisibility -/

/-- Canonical $3 \times 3$ Bloch damping rate matrix $D(t)$. -/
def qubitGADDampingMatrix (lam dlam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-dlam / (2 * (1 - lam)), -dlam / (2 * (1 - lam)), -dlam / (1 - lam)]
theorem qubitGADDampingMatrix_def (lam dlam : ℝ) : qubitGADDampingMatrix lam dlam =
    Matrix.diagonal ![-dlam / (2 * (1 - lam)), -dlam / (2 * (1 - lam)), -dlam / (1 - lam)] := by rfl
@[simp] theorem qubitGADDampingMatrix_apply (lam dlam : ℝ) (i j : Fin 3) :
    qubitGADDampingMatrix lam dlam i j = Matrix.diagonal
      ![-dlam / (2 * (1 - lam)), -dlam / (2 * (1 - lam)), -dlam / (1 - lam)] i j := by rfl

/-- Entrywise Bloch damping ODE $\frac{d}{dt} M(t) = D(t) M(t)$ (`arXiv_version.tex` L345). -/
theorem hasDerivAt_qubitBlochMatrix_qubitGADChannel {p lam : ℝ → ℝ} {dlam t : ℝ}
    (hloc : ∀ᶠ s in nhds t, 0 ≤ p s ∧ p s ≤ 1 ∧ 0 ≤ lam s)
    (hlam_lt : lam t < 1) (hdlam : HasDerivAt lam dlam t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ qubitBlochMatrix (qubitGADChannel (p s) (lam s)) i j)
      ((qubitGADDampingMatrix (lam t) dlam *
        qubitBlochMatrix (qubitGADChannel (p t) (lam t))) i j) t := by
  have heq : (fun s ↦ qubitBlochMatrix (qubitGADChannel (p s) (lam s)) i j) =ᶠ[nhds t] fun s ↦
      (Matrix.diagonal ![Real.sqrt (1 - lam s), Real.sqrt (1 - lam s), 1 - lam s] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
    filter_upwards [hloc, hdlam.continuousAt.eventually (gt_mem_nhds hlam_lt)] with s h hs_lt
    rw [qubitBlochMatrix_qubitGADChannel h.1 h.2.1 h.2.2 hs_lt.le]
  obtain ⟨hp0_t, hp1_t, hlam0_t⟩ := hloc.self_of_nhds
  rw [qubitBlochMatrix_qubitGADChannel hp0_t hp1_t hlam0_t hlam_lt.le,
    qubitGADDampingMatrix_def, Matrix.diagonal_mul_diagonal]
  have h1lam_pos : 0 < 1 - lam t := sub_pos.mpr hlam_lt
  have hsqrt_d : HasDerivAt (fun s ↦ Real.sqrt (1 - lam s))
      (-dlam / (2 * (1 - lam t)) * Real.sqrt (1 - lam t)) t :=
    ((hdlam.const_sub 1).sqrt h1lam_pos.ne').congr_deriv <| by
      nth_rw 2 [← Real.mul_self_sqrt h1lam_pos.le]; field_simp [(Real.sqrt_pos.mpr h1lam_pos).ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  by_cases hij : i = j
  · subst hij; fin_cases i <;> dsimp only <;>
      [simpa using hsqrt_d; simpa using hsqrt_d;
       simpa using (hdlam.const_sub 1).congr_deriv (by field_simp [h1lam_pos.ne'])]
  · simpa [Matrix.diagonal_apply, hij] using hasDerivAt_const t (0 : ℝ)

/-- Bloch-volume trace formula $\mathrm{Tr}[D] = \frac{-2\dot{\lambda}}{1 - \lambda}$ (L365). -/
theorem trace_qubitGADDampingMatrix (lam dlam : ℝ) :
    (qubitGADDampingMatrix lam dlam).trace = -2 * dlam / (1 - lam) := by
  rw [qubitGADDampingMatrix_def, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  rw [div_mul_eq_div_div]; ring

/-- For $\lambda < 1$ and $\dot{\lambda} > 0$, $\mathrm{Tr}[D] < 0$ (`arXiv_version.tex` L365). -/
theorem trace_qubitGADDampingMatrix_neg {lam dlam : ℝ} (hlam : lam < 1) (hdlam : 0 < dlam) :
    (qubitGADDampingMatrix lam dlam).trace < 0 := by
  rw [trace_qubitGADDampingMatrix]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hlam)

/-- The symmetrized Bloch damping matrix $D + D^T$ is real symmetric (`IsHermitian`). -/
theorem isHermitian_symm_qubitGADDampingMatrix (lam dlam : ℝ) :
    (qubitGADDampingMatrix lam dlam + (qubitGADDampingMatrix lam dlam)ᵀ).IsHermitian := by
  ext i j; simp [add_comm]

/-- Symmetrized damping-matrix eigenvalue (, L354--363): for $\lambda < 1$ and
$\dot{\lambda} \ge 0$, $h_{\max}(D + D^T) = -\dot{\lambda} / (1 - \lambda)$. -/
theorem maxEigenvalue_symm_qubitGADDampingMatrix {lam dlam : ℝ} (hlam : lam < 1)
    (hdlam : 0 ≤ dlam) :
    (isHermitian_symm_qubitGADDampingMatrix lam dlam).maxEigenvalue = -dlam / (1 - lam) := by
  set S := qubitGADDampingMatrix lam dlam + (qubitGADDampingMatrix lam dlam)ᵀ
  set hS := isHermitian_symm_qubitGADDampingMatrix lam dlam
  set c : ℝ := -dlam / (1 - lam)
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdlam) (sub_pos.mpr hlam).le
  have hS_diag : S = Matrix.diagonal ![c, c, 2 * c] := by
    dsimp only [S, c]; rw [qubitGADDampingMatrix_def, Matrix.diagonal_transpose, diagonal_add]
    congr 1; exact vec_fin3_ext (by simp only [cons_val_zero]; rw [div_mul_eq_div_div]; ring)
      (by simp only [cons_val_one, cons_val_zero]; rw [div_mul_eq_div_div]; ring)
      (by simp only [cons_val_two, tail_cons, head_cons]; ring)
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hS.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u := hS.eigenvectorBasis i
    have hu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [hS.eigenvectorBasis.norm_eq_one i, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn; simpa [dotProduct, Real.norm_eq_abs, sq] using hn
    have heig : u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) = hS.maxEigenvalue := by
      rw [hS.mulVec_eigenvectorBasis i, dotProduct_smul, hu, smul_eq_mul, mul_one, hi]
    have hquad : u.ofLp ⬝ᵥ (S *ᵥ u.ofLp) =
        c * u.ofLp 0 ^ 2 + c * u.ofLp 1 ^ 2 + 2 * c * u.ofLp 2 ^ 2 := by
      rw [hS_diag]; simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three, cons_val_zero,
        cons_val_one, cons_val_two, head_cons, tail_cons]; ring
    have hsum1 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hu
    rw [← heig, hquad]; nlinarith [sq_nonneg (u.ofLp 2)]
  · have hlow := hS.dotProduct_le_maxEigenvalue_mul ![1, 0, 0]
    change (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (S *ᵥ ![1, 0, 0]) ≤ _ at hlow
    rw [show (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 by simp [dotProduct, Fin.sum_univ_three],
      show (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ (S *ᵥ ![1, 0, 0]) = c by
        rw [hS_diag]; simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal], mul_one] at hlow
    exact hlow

/-- Intermediate channel factorization for constant $p \in [0, 1]$ and $0 \le \lambda_1 \le
\lambda_2 \le 1$ with $\lambda_1 < 1$. -/
theorem qubitGADChannel_comp_of_le {p lam₁ lam₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlam₁0 : 0 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (hlam₂1 : lam₂ ≤ 1) (hlam₁_lt : lam₁ < 1) :
    qubitGADChannel p lam₂ =
      (qubitGADChannel p ((lam₂ - lam₁) / (1 - lam₁))).comp (qubitGADChannel p lam₁) := by
  set μ : ℝ := (lam₂ - lam₁) / (1 - lam₁)
  have h1lam₁_pos : 0 < 1 - lam₁ := sub_pos.mpr hlam₁_lt
  have hμ0 : 0 ≤ μ := div_nonneg (sub_nonneg.mpr hlam₁₂) h1lam₁_pos.le
  have hμ1 : μ ≤ 1 := (div_le_one h1lam₁_pos).mpr (by linarith)
  have hmul1 : (1 - μ) * (1 - lam₁) = 1 - lam₂ := by
    have h1μ : 1 - μ = (1 - lam₂) / (1 - lam₁) := by dsimp [μ]; field_simp [h1lam₁_pos.ne']; ring
    rw [h1μ, div_mul_cancel₀ _ h1lam₁_pos.ne']
  have hsqrt_mul : Real.sqrt (1 - μ) * Real.sqrt (1 - lam₁) = Real.sqrt (1 - lam₂) := by
    rw [← Real.sqrt_mul (sub_nonneg.mpr hμ1), hmul1]
  ext1 ρ; change qubitGADChannel p lam₂ ρ = qubitGADChannel p μ (qubitGADChannel p lam₁ ρ)
  obtain ⟨a00, a11, a01, a10⟩ :=
    qubitGADChannel_apply_entries hp0 hp1 (hlam₁0.trans hlam₁₂) hlam₂1 ρ
  obtain ⟨b00, b11, b01, b10⟩ := qubitGADChannel_apply_entries hp0 hp1 hlam₁0 hlam₁_lt.le ρ
  obtain ⟨c00, c11, c01, c10⟩ :=
    qubitGADChannel_apply_entries hp0 hp1 hμ0 hμ1 (qubitGADChannel p lam₁ ρ)
  have htrY : qubitGADChannel p lam₁ ρ 0 0 + qubitGADChannel p lam₁ ρ 1 1 = ρ 0 0 + ρ 1 1 := by
    rw [b00, b11]; push_cast; ring
  have hc1 : (1 - (lam₂ : ℂ)) = (1 - (μ : ℂ)) * (1 - (lam₁ : ℂ)) := by exact_mod_cast hmul1.symm
  have hc2 : (lam₂ : ℂ) = (1 - (μ : ℂ)) * (lam₁ : ℂ) + (μ : ℂ) := by
    exact_mod_cast (by linarith : lam₂ = (1 - μ) * lam₁ + μ)
  exact matrix_fin2_ext
    (by rw [a00, c00, htrY, b00]; push_cast
        linear_combination ρ 0 0 * hc1 + (1 - (p : ℂ)) * (ρ 0 0 + ρ 1 1) * hc2)
    (by rw [a01, c01, b01, ← mul_assoc, ← ofReal_mul, hsqrt_mul])
    (by rw [a10, c10, b10, ← mul_assoc, ← ofReal_mul, hsqrt_mul])
    (by rw [a11, c11, htrY, b11]; push_cast
        linear_combination ρ 1 1 * hc1 + (p : ℂ) * (ρ 0 0 + ρ 1 1) * hc2)

private lemma qubitGADChannel_eq_of_trace_eq_zero {p₁ p₂ lam : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) :
    qubitGADChannel p₁ lam X = qubitGADChannel p₂ lam X := by
  have hdiag : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hX
  obtain ⟨a00, a11, a01, a10⟩ := qubitGADChannel_apply_entries hp₁0 hp₁1 hlam0 hlam1 X
  obtain ⟨b00, b11, b01, b10⟩ := qubitGADChannel_apply_entries hp₂0 hp₂1 hlam0 hlam1 X
  exact matrix_fin2_ext (by rw [a00, b00, hdiag, mul_zero, mul_zero]) (by rw [a01, b01])
    (by rw [a10, b10]) (by rw [a11, b11, hdiag, mul_zero, mul_zero])

/-- Equal-trace Hermitian trace distance contracts whenever $0 \le \lambda_1 \le \lambda_2 \le 1$,
independently of $p_1, p_2 \in [0, 1]$. -/
theorem traceNorm_qubitGADChannel_sub_le {p₁ p₂ lam₁ lam₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hlam₁0 : 0 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (hlam₂1 : lam₂ ≤ 1)
    {ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ} (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian)
    (htr : ρ₁.trace = ρ₂.trace) : (qubitGADChannel p₂ lam₂ (ρ₁ - ρ₂)).traceNorm ≤
      (qubitGADChannel p₁ lam₁ (ρ₁ - ρ₂)).traceNorm := by
  have hX_tr : (ρ₁ - ρ₂).trace = 0 := by simp [trace_sub, htr]
  rw [qubitGADChannel_eq_of_trace_eq_zero hp₁0 hp₁1 hp₂0 hp₂1 hlam₁0 (hlam₁₂.trans hlam₂1) hX_tr]
  rcases eq_or_lt_of_le (hlam₁₂.trans hlam₂1) with rfl | hlam₁_lt
  · rw [le_antisymm hlam₂1 hlam₁₂]
  · have h1lam₁_pos : 0 < 1 - lam₁ := sub_pos.mpr hlam₁_lt
    have hch_μ := isQuantumChannel_qubitGADChannel hp₂0 hp₂1
      (div_nonneg (sub_nonneg.mpr hlam₁₂) h1lam₁_pos.le) ((div_le_one h1lam₁_pos).mpr (by linarith))
    have hch_1 := isQuantumChannel_qubitGADChannel hp₂0 hp₂1 hlam₁0 hlam₁_lt.le
    rw [qubitGADChannel_comp_of_le hp₂0 hp₂1 hlam₁0 hlam₁₂ hlam₂1 hlam₁_lt, LinearMap.comp_apply]
    exact traceNorm_apply_le_of_isPositiveMap hch_μ.isPositiveMap hch_μ.isTracePreservingMap
      (hch_1.isHermitian (hρ₁.sub hρ₂))

private lemma exists_lt_and_le_of_zero_at_zero {lam : ℝ → ℝ} (h0 : lam 0 = 0)
    (hcont : ContinuousWithinAt lam (Set.Ici 0) 0) (hnn : ∀ t ≥ 0, 0 ≤ lam t)
    {δ : ℝ} (hδ : 0 < δ) : ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < δ ∧ lam t₁ ≤ lam t₂ := by
  by_contra hall; push Not at hall
  have hs₁_pos : 0 < δ / 3 := by positivity
  have hlam_pos : 0 < lam (δ / 3) := lt_of_le_of_lt (hnn (δ / 2) (by positivity))
    (hall (δ / 3) (δ / 2) hs₁_pos (by linarith) (by linarith))
  have htend : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [h0] using (hcont.mono Set.Ioi_subset_Ici_self).tendsto
  obtain ⟨t₁, ht₁_lt_lam, ht₁_pos, ht₁_s₁⟩ :=
    ((htend.eventually (gt_mem_nhds hlam_pos)).and (Ioo_mem_nhdsGT hs₁_pos)).exists
  exact lt_irrefl _ (ht₁_lt_lam.trans (hall t₁ (δ / 3) ht₁_pos ht₁_s₁ (by linarith)))

/-- Impossibility of eternal trace-distance non-Markovianity for qubit GAD channels. -/
theorem not_eternally_traceDistance_increasing_qubitGAD {p lam : ℝ → ℝ}
    (h0 : lam 0 = 0) (hcont : ContinuousWithinAt lam (Set.Ici 0) 0)
    (hbounds : ∀ t ≥ 0, 0 ≤ p t ∧ p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < δ ∧ ∀ ⦃ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ⦄,
      ρ₁.IsHermitian → ρ₂.IsHermitian → ρ₁.trace = ρ₂.trace →
      (qubitGADChannel (p t₂) (lam t₂) (ρ₁ - ρ₂)).traceNorm ≤
        (qubitGADChannel (p t₁) (lam t₁) (ρ₁ - ρ₂)).traceNorm := by
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂δ, hle⟩ :=
    exists_lt_and_le_of_zero_at_zero h0 hcont (fun t ht ↦ (hbounds t ht).2.2.1) hδ
  obtain ⟨hp₁0, hp₁1, hlam₁0, _⟩ := hbounds t₁ ht₁.le
  obtain ⟨hp₂0, hp₂1, _, hlam₂1⟩ := hbounds t₂ (ht₁.trans ht₁₂).le
  exact ⟨t₁, t₂, ht₁, ht₁₂, ht₂δ, fun ρ₁ ρ₂ hρ₁ hρ₂ htr ↦
    traceNorm_qubitGADChannel_sub_le hp₁0 hp₁1 hp₂0 hp₂1 hlam₁0 hle hlam₂1 hρ₁ hρ₂ htr⟩

/-! ### 4. Canonical Master Equation, Decay Rates, and Impossibility of Eternal CP-Indivisibility -/

/-- Qubit raising operator $\sigma_+ = |1\rangle\langle 0|$ (`arXiv_version.tex` L380). -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
theorem sigmaPlus_def : sigmaPlus = Matrix.single 1 0 1 := by rfl
/-- Qubit lowering operator $\sigma_- = |0\rangle\langle 1|$ (`arXiv_version.tex` L380). -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
theorem sigmaMinus_def : sigmaMinus = Matrix.single 0 1 1 := by rfl
@[simp] theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus_def, sigmaMinus_def]
@[simp] theorem sigmaMinus_conjTranspose : sigmaMinusᴴ = sigmaPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaPlus_def, sigmaMinus_def]

/-- Canonical GKLS master-equation generator $\mathcal{L}_{\gamma_1,\gamma_2}$. -/
def qubitGADGenerator (γ₁ γ₂ : ℝ) : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  γ₁ • gklsGenerator 0 (fun _ : Unit ↦ sigmaMinus) + γ₂ • gklsGenerator 0 (fun _ : Unit ↦ sigmaPlus)
theorem qubitGADGenerator_def (γ₁ γ₂ : ℝ) : qubitGADGenerator γ₁ γ₂ =
    γ₁ • gklsGenerator 0 (fun _ : Unit ↦ sigmaMinus) +
      γ₂ • gklsGenerator 0 (fun _ : Unit ↦ sigmaPlus) := by rfl
@[simp] theorem qubitGADGenerator_apply (γ₁ γ₂ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitGADGenerator γ₁ γ₂ ρ =
      γ₁ • (sigmaMinus * ρ * sigmaPlus -
          (1 / 2 : ℂ) • (sigmaPlus * sigmaMinus * ρ + ρ * sigmaPlus * sigmaMinus)) +
        γ₂ • (sigmaPlus * ρ * sigmaMinus -
          (1 / 2 : ℂ) • (sigmaMinus * sigmaPlus * ρ + ρ * sigmaMinus * sigmaPlus)) := by
  simp [qubitGADGenerator_def, gklsGenerator_apply, Matrix.mul_assoc]

/-- For $\gamma_1, \gamma_2 \ge 0$, `qubitGADGenerator γ₁ γ₂` equals the two-jump Markovian
`Matrix.gklsGenerator` and satisfies `IsQDSGenerator`. -/
theorem isQDSGenerator_qubitGADGenerator {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    qubitGADGenerator γ₁ γ₂ =
        gklsGenerator 0 ![Real.sqrt γ₁ • sigmaMinus, Real.sqrt γ₂ • sigmaPlus] ∧
      IsQDSGenerator (qubitGADGenerator γ₁ γ₂) := by
  have heq : qubitGADGenerator γ₁ γ₂ =
      gklsGenerator 0 ![Real.sqrt γ₁ • sigmaMinus, Real.sqrt γ₂ • sigmaPlus] := by
    ext ρ i j; rw [qubitGADGenerator_apply, gklsGenerator_apply, Fin.sum_univ_two]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add, cons_val_zero,
      cons_val_one, conjTranspose_smul, star_trivial, sigmaMinus_conjTranspose,
      sigmaPlus_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      Real.mul_self_sqrt hγ₁, Real.mul_self_sqrt hγ₂, ← smul_add, ← smul_sub, smul_comm (1 / 2 : ℂ)]
  exact ⟨heq, heq ▸ isQDSGenerator_gklsGenerator isHermitian_zero _⟩

private lemma qubitGADGenerator_entries (γ₁ γ₂ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitGADGenerator γ₁ γ₂ X 0 0 = (γ₁ : ℂ) * X 1 1 - (γ₂ : ℂ) * X 0 0 ∧
      qubitGADGenerator γ₁ γ₂ X 1 1 = -(γ₁ : ℂ) * X 1 1 + (γ₂ : ℂ) * X 0 0 ∧
      qubitGADGenerator γ₁ γ₂ X 0 1 = -(((γ₁ + γ₂) / 2 : ℝ) : ℂ) * X 0 1 ∧
      qubitGADGenerator γ₁ γ₂ X 1 0 = -(((γ₁ + γ₂) / 2 : ℝ) : ℂ) * X 1 0 := by
  rw [qubitGADGenerator_apply]; refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [sigmaPlus_def, sigmaMinus_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Complex.real_smul, smul_eq_mul,
      ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), and_self,
      and_false, false_and]; push_cast; ring }

/-- First canonical decay rate $\gamma_1 = \lambda \dot{p} + \frac{\dot{\lambda} p}{1 -
\lambda}$. -/
def qubitGADRate1 (p dp lam dlam : ℝ) : ℝ := lam * dp + dlam * p / (1 - lam)
theorem qubitGADRate1_def (p dp lam dlam : ℝ) :
    qubitGADRate1 p dp lam dlam = lam * dp + dlam * p / (1 - lam) := by rfl
/-- Second canonical decay rate $\gamma_2 = -\lambda \dot{p} + \frac{\dot{\lambda}(1 - p)}{1 -
\lambda}$. -/
def qubitGADRate2 (p dp lam dlam : ℝ) : ℝ := -lam * dp + dlam * (1 - p) / (1 - lam)
theorem qubitGADRate2_def (p dp lam dlam : ℝ) :
    qubitGADRate2 p dp lam dlam = -lam * dp + dlam * (1 - p) / (1 - lam) := by rfl
/-- Rate sum identity $\gamma_1 + \gamma_2 = \frac{\dot{\lambda}}{1 - \lambda}$ (L387). -/
theorem qubitGADRate1_add_qubitGADRate2 {lam : ℝ} (p dp dlam : ℝ) (hlam : lam ≠ 1) :
    qubitGADRate1 p dp lam dlam + qubitGADRate2 p dp lam dlam = dlam / (1 - lam) := by
  have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  rw [qubitGADRate1_def, qubitGADRate2_def]; field_simp [hne]; ring

private lemma hasDerivAt_fin2_matrix {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {G : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (h00 : HasDerivAt (fun s ↦ F s 0 0) (G 0 0) t) (h01 : HasDerivAt (fun s ↦ F s 0 1) (G 0 1) t)
    (h10 : HasDerivAt (fun s ↦ F s 1 0) (G 1 0) t) (h11 : HasDerivAt (fun s ↦ F s 1 1) (G 1 1) t) :
    HasDerivAt F G t := by
  let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single i j 1
  have hd (M : Matrix (Fin 2) (Fin 2) ℂ) :
      M 0 0 • E 0 0 + M 0 1 • E 0 1 + M 1 0 • E 1 0 + M 1 1 • E 1 1 = M :=
    matrix_fin2_ext (by simp [E]) (by simp [E]) (by simp [E]) (by simp [E])
  have hs := (((h00.smul_const (E 0 0)).add (h01.smul_const (E 0 1))).add
    (h10.smul_const (E 1 0))).add (h11.smul_const (E 1 1))
  rw [hd G] at hs
  exact hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Pi.add_apply]; exact (hd (F s)).symm)

/-- Canonical GKLS master equation under the
population convention $p_0(s) = p(s)$ (`qubitGADChannel (1 - p s) (lam s)`). -/
theorem hasDerivAt_qubitGADChannel {p lam : ℝ → ℝ} {dp dlam t : ℝ}
    (hp : ∀ᶠ s in nhds t, 0 ≤ p s ∧ p s ≤ 1) (hlam_pos : 0 < lam t) (hlam_lt : lam t < 1)
    (hdp : HasDerivAt p dp t) (hdlam : HasDerivAt lam dlam t) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ qubitGADChannel (1 - p s) (lam s) ρ)
      (qubitGADGenerator (qubitGADRate1 (p t) dp (lam t) dlam)
        (qubitGADRate2 (p t) dp (lam t) dlam) (qubitGADChannel (1 - p t) (lam t) ρ)) t := by
  have hev : ∀ᶠ s in nhds t, 0 ≤ 1 - p s ∧ 1 - p s ≤ 1 ∧ 0 ≤ lam s ∧ lam s ≤ 1 := by
    filter_upwards [hp, hdlam.continuousAt.eventually (lt_mem_nhds hlam_pos),
      hdlam.continuousAt.eventually (gt_mem_nhds hlam_lt)] with s ⟨_, hp1⟩ hl0 hl1
    exact ⟨sub_nonneg.mpr hp1, by linarith, hl0.le, hl1.le⟩
  obtain ⟨hq0_t, hq1_t, hl0_t, hl1_t⟩ := hev.self_of_nhds
  have h1lam_pos : 0 < 1 - lam t := sub_pos.mpr hlam_lt
  have hc_ne : (1 - (lam t : ℂ)) ≠ 0 := by exact_mod_cast h1lam_pos.ne'
  obtain ⟨e00, e11, e01, e10⟩ := qubitGADChannel_apply_entries hq0_t hq1_t hl0_t hl1_t ρ
  obtain ⟨g00, g11, g01, g10⟩ := qubitGADGenerator_entries (qubitGADRate1 (p t) dp (lam t) dlam)
    (qubitGADRate2 (p t) dp (lam t) dlam) (qubitGADChannel (1 - p t) (lam t) ρ)
  have hd_one := ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdlam.const_sub 1)
  have hd_plam := ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdp.mul hdlam)
  have hd_qlam := ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hdp.const_sub 1).mul hdlam)
  have hd_sqrt : HasDerivAt (fun s ↦ (Real.sqrt (1 - lam s) : ℂ))
      (-(((qubitGADRate1 (p t) dp (lam t) dlam +
        qubitGADRate2 (p t) dp (lam t) dlam) / 2 : ℝ) : ℂ) * (Real.sqrt (1 - lam t) : ℂ)) t := by
    refine (ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((hdlam.const_sub 1).sqrt h1lam_pos.ne')).congr_deriv ?_
    dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply]
    rw [qubitGADRate1_add_qubitGADRate2 (p t) dp dlam hlam_lt.ne, ← ofReal_neg, ← ofReal_mul]
    congr 1; nth_rw 2 [← Real.mul_self_sqrt h1lam_pos.le]
    field_simp [(Real.sqrt_pos.mpr h1lam_pos).ne']
  refine hasDerivAt_fin2_matrix ?_ ?_ ?_ ?_
  · refine ((hd_one.mul_const (ρ 0 0)).add (hd_plam.mul_const (ρ 0 0 + ρ 1 1)))
      |>.congr_of_eventuallyEq (hev.mono fun s hs ↦ by
        simpa [sub_sub_cancel] using (qubitGADChannel_apply_entries hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
          ρ).1) |>.congr_deriv ?_
    dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply]
    rw [g00, e00, e11, qubitGADRate1_def, qubitGADRate2_def]; push_cast; field_simp [hc_ne]; ring
  · rw [g01, e01, ← mul_assoc]; exact (hd_sqrt.mul_const (ρ 0 1)).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (qubitGADChannel_apply_entries hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ρ).2.2.1)
  · rw [g10, e10, ← mul_assoc]; exact (hd_sqrt.mul_const (ρ 1 0)).congr_of_eventuallyEq
      (hev.mono fun s hs ↦ (qubitGADChannel_apply_entries hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ρ).2.2.2)
  · refine ((hd_one.mul_const (ρ 1 1)).add (hd_qlam.mul_const (ρ 0 0 + ρ 1 1)))
      |>.congr_of_eventuallyEq (hev.mono fun s hs ↦
        (qubitGADChannel_apply_entries hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ρ).2.1) |>.congr_deriv ?_
    dsimp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ofRealCLM_apply]
    rw [g11, e00, e11, qubitGADRate1_def, qubitGADRate2_def]; push_cast; field_simp [hc_ne]; ring

/-- Master equation for `qubitGADChannel (p s) (lam s)` swapping $\gamma_1 \leftrightarrow
\gamma_2$. -/
theorem hasDerivAt_qubitGADChannel_swap {p lam : ℝ → ℝ} {dp dlam t : ℝ}
    (hp : ∀ᶠ s in nhds t, 0 ≤ p s ∧ p s ≤ 1) (hlam_pos : 0 < lam t) (hlam_lt : lam t < 1)
    (hdp : HasDerivAt p dp t) (hdlam : HasDerivAt lam dlam t) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun s ↦ qubitGADChannel (p s) (lam s) ρ)
      (qubitGADGenerator (qubitGADRate2 (p t) dp (lam t) dlam)
        (qubitGADRate1 (p t) dp (lam t) dlam) (qubitGADChannel (p t) (lam t) ρ)) t := by
  have hr1 : qubitGADRate1 (1 - p t) (-dp) (lam t) dlam = qubitGADRate2 (p t) dp (lam t) dlam := by
    rw [qubitGADRate1_def, qubitGADRate2_def]; ring
  have hr2 : qubitGADRate2 (1 - p t) (-dp) (lam t) dlam = qubitGADRate1 (p t) dp (lam t) dlam := by
    rw [qubitGADRate1_def, qubitGADRate2_def]; ring
  simpa only [sub_sub_cancel, hr1, hr2] using hasDerivAt_qubitGADChannel
    (hp.mono fun s ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩) hlam_pos hlam_lt (hdp.const_sub 1) hdlam ρ

/-- Initial-time limit $\lim_{t \to 0^+} \gamma_1(t) = \dot{\lambda}(0)\,p(0)$. -/
theorem tendsto_qubitGADRate1_nhdsWithin_zero {p dp lam dlam : ℝ → ℝ} (hlam0 : lam 0 = 0)
    (hp : ContinuousWithinAt p (Set.Ici 0) 0) (hdp : ContinuousWithinAt dp (Set.Ici 0) 0)
    (hlam : ContinuousWithinAt lam (Set.Ici 0) 0) (hdlam : ContinuousWithinAt dlam (Set.Ici 0) 0) :
    Tendsto (fun t ↦ qubitGADRate1 (p t) (dp t) (lam t) (dlam t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dlam 0 * p 0)) := by
  have hlam' : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [hlam0] using (hlam.mono Set.Ioi_subset_Ici_self).tendsto
  simpa [qubitGADRate1_def] using (hlam'.mul (hdp.mono Set.Ioi_subset_Ici_self).tendsto).add
    (((hdlam.mono Set.Ioi_subset_Ici_self).tendsto.mul
      (hp.mono Set.Ioi_subset_Ici_self).tendsto).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam') (by norm_num))

/-- Initial-time limit $\lim_{t \to 0^+} \gamma_2(t) = \dot{\lambda}(0)\,(1 - p(0))$. -/
theorem tendsto_qubitGADRate2_nhdsWithin_zero {p dp lam dlam : ℝ → ℝ} (hlam0 : lam 0 = 0)
    (hp : ContinuousWithinAt p (Set.Ici 0) 0) (hdp : ContinuousWithinAt dp (Set.Ici 0) 0)
    (hlam : ContinuousWithinAt lam (Set.Ici 0) 0) (hdlam : ContinuousWithinAt dlam (Set.Ici 0) 0) :
    Tendsto (fun t ↦ qubitGADRate2 (p t) (dp t) (lam t) (dlam t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dlam 0 * (1 - p 0))) := by
  simpa [qubitGADRate1_def, qubitGADRate2_def, neg_mul, mul_neg] using
    tendsto_qubitGADRate1_nhdsWithin_zero (p := fun t ↦ 1 - p t) (dp := fun t ↦ -dp t)
      hlam0 ((continuousWithinAt_const (b := (1 : ℝ))).sub hp) hdp.neg hlam hdlam

/-- Impossibility of eternal CP-indivisibility for constant-$p$ GAD. -/
theorem not_isEternallyCPIndivisible_qubitGADChannel_const {p : ℝ} {lam : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : lam 0 = 0)
    (hcont : ContinuousWithinAt lam (Set.Ici 0) 0) (hbounds : ∀ t ≥ 0, 0 ≤ lam t ∧ lam t < 1) :
    ¬ IsEternallyCPIndivisible (fun t ↦ qubitGADChannel p (lam t)) := by
  rw [isEternallyCPIndivisible_iff]; intro hetern
  obtain ⟨t₁, t₂, ht₁, ht₁₂, _, hle⟩ :=
    exists_lt_and_le_of_zero_at_zero h0 hcont (fun t ht ↦ (hbounds t ht).1) zero_lt_one
  obtain ⟨hlam₁0, hlam₁_lt⟩ := hbounds t₁ ht₁.le
  have h1lam₁_pos : 0 < 1 - lam t₁ := sub_pos.mpr hlam₁_lt
  exact hetern ht₁ ht₁₂ ⟨qubitGADChannel p ((lam t₂ - lam t₁) / (1 - lam t₁)),
    (isQuantumChannel_qubitGADChannel hp0 hp1 (div_nonneg (sub_nonneg.mpr hle) h1lam₁_pos.le)
      ((div_le_one h1lam₁_pos).mpr (by linarith [(hbounds t₂ (ht₁.trans ht₁₂).le).2]))
      ).isCompletelyPositiveMap,
    qubitGADChannel_comp_of_le hp0 hp1 hlam₁0 hle (hbounds t₂ (ht₁.trans ht₁₂).le).2.le hlam₁_lt⟩

/-- Exact rational primitive for $\gamma_1(t) / (1 - \lambda(t))$. -/
theorem hasDerivAt_lam_mul_p_div_one_sub_lam {p lam : ℝ → ℝ} {dp dlam t : ℝ}
    (hlam_ne : lam t ≠ 1) (hdp : HasDerivAt p dp t) (hdlam : HasDerivAt lam dlam t) :
    HasDerivAt (fun s ↦ lam s * p s / (1 - lam s))
      (qubitGADRate1 (p t) dp (lam t) dlam / (1 - lam t)) t := by
  have hne : 1 - lam t ≠ 0 := sub_ne_zero.mpr hlam_ne.symm
  refine ((hdlam.mul hdp).div (hdlam.const_sub 1) hne).congr_deriv ?_
  dsimp only [Pi.mul_apply]; rw [qubitGADRate1_def]; field_simp [hne]; ring

/-- Exact rational primitive for $\gamma_2(t) / (1 - \lambda(t))$. -/
theorem hasDerivAt_lam_mul_one_sub_p_div_one_sub_lam {p lam : ℝ → ℝ} {dp dlam t : ℝ}
    (hlam_ne : lam t ≠ 1) (hdp : HasDerivAt p dp t) (hdlam : HasDerivAt lam dlam t) :
    HasDerivAt (fun s ↦ lam s * (1 - p s) / (1 - lam s))
      (qubitGADRate2 (p t) dp (lam t) dlam / (1 - lam t)) t := by
  simpa [qubitGADRate1_def, qubitGADRate2_def, neg_mul, mul_neg] using
    hasDerivAt_lam_mul_p_div_one_sub_lam hlam_ne (hdp.const_sub 1) hdlam

private lemma exists_rate1_nonneg_on_Ioo {p dp lam dlam : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlam0 : lam 0 = 0) (hp : ContinuousOn p (Set.Icc 0 δ)) (hlam : ContinuousOn lam (Set.Icc 0 δ))
    (hderiv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt p (dp t) t ∧ HasDerivAt lam (dlam t) t)
    (hbounds : ∀ t ∈ Set.Icc 0 δ, 0 ≤ p t ∧ p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t < 1) :
    ∃ t ∈ Set.Ioo 0 δ, 0 ≤ qubitGADRate1 (p t) (dp t) (lam t) (dlam t) := by
  let F : ℝ → ℝ := fun s ↦ lam s * p s / (1 - lam s)
  have hF : ContinuousOn F (Set.Icc 0 δ) := (hlam.mul hp).div (continuousOn_const.sub hlam)
    fun s hs ↦ (sub_pos.mpr (hbounds s hs).2.2.2).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun t ↦ qubitGADRate1 (p t) (dp t) (lam t) (dlam t) / (1 - lam t)) hδ hF fun t ht ↦
      hasDerivAt_lam_mul_p_div_one_sub_lam (hbounds t (Set.Ioo_subset_Icc_self ht)).2.2.2.ne
        (hderiv t ht).1 (hderiv t ht).2
  obtain ⟨hpδ, _, hlamδ0, hlamδ1⟩ := hbounds δ (Set.right_mem_Icc.mpr hδ.le)
  have h1lam_c : 0 < 1 - lam c := sub_pos.mpr (hbounds c (Set.Ioo_subset_Icc_self hc)).2.2.2
  have hq : 0 ≤ qubitGADRate1 (p c) (dp c) (lam c) (dlam c) / (1 - lam c) := by
    rw [hslope]; simp only [F, hlam0, zero_mul, zero_div, sub_zero]
    exact div_nonneg (div_nonneg (mul_nonneg hlamδ0 hpδ) (sub_pos.mpr hlamδ1).le) hδ.le
  exact ⟨c, hc, by have h := mul_nonneg hq h1lam_c.le; rwa [div_mul_cancel₀ _ h1lam_c.ne'] at h⟩

private lemma exists_both_rates_nonneg_of_lt_one {p dp lam dlam : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlam0 : lam 0 = 0) (hp : ContinuousOn p (Set.Icc 0 δ)) (hdp : ContinuousOn dp (Set.Icc 0 δ))
    (hlam : ContinuousOn lam (Set.Icc 0 δ)) (hdlam : ContinuousOn dlam (Set.Icc 0 δ))
    (hderiv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt p (dp t) t ∧ HasDerivAt lam (dlam t) t)
    (hbounds : ∀ t ∈ Set.Icc 0 δ, 0 ≤ p t ∧ p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t < 1)
    (hdlam0 : 0 < dlam 0) (hp0_lt : p 0 < 1) : ∃ t ∈ Set.Ioo 0 δ,
      0 ≤ qubitGADRate1 (p t) (dp t) (lam t) (dlam t) ∧
      0 ≤ qubitGADRate2 (p t) (dp t) (lam t) (dlam t) := by
  have h0m := Set.left_mem_Icc.mpr hδ.le
  have hIci : Set.Icc 0 δ ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) := Icc_mem_nhdsGE hδ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_qubitGADRate2_nhdsWithin_zero hlam0 ((hp 0 h0m).mono_of_mem_nhdsWithin hIci)
      ((hdp 0 h0m).mono_of_mem_nhdsWithin hIci) ((hlam 0 h0m).mono_of_mem_nhdsWithin hIci)
      ((hdlam 0 h0m).mono_of_mem_nhdsWithin hIci)).eventually
      (lt_mem_nhds (mul_pos hdlam0 (sub_pos.mpr hp0_lt))))
  have hsub : Set.Icc 0 (min δ (r / 2)) ⊆ Set.Icc 0 δ := Set.Icc_subset_Icc_right (min_le_left _ _)
  obtain ⟨t, ht, hr1⟩ := exists_rate1_nonneg_on_Ioo (lt_min hδ (by positivity)) hlam0 (hp.mono hsub)
    (hlam.mono hsub) (fun s hs ↦ hderiv s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
    (fun s hs ↦ hbounds s (hsub hs))
  refine ⟨t, ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩, hr1, (hr_sub ⟨?_, ht.1⟩).le⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
  exact lt_trans ht.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-- Mean-value impossibility of eternal negative rates. -/
theorem exists_qubitGADRates_nonneg_on_Ioo {p dp lam dlam : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlam0 : lam 0 = 0) (hp_cont : ContinuousOn p (Set.Icc 0 δ))
    (hlam_cont : ContinuousOn lam (Set.Icc 0 δ))
    (hderiv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt p (dp t) t ∧ HasDerivAt lam (dlam t) t)
    (hbounds : ∀ t ∈ Set.Icc 0 δ, 0 ≤ p t ∧ p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t < 1) :
    (∃ t₁ ∈ Set.Ioo 0 δ, 0 ≤ qubitGADRate1 (p t₁) (dp t₁) (lam t₁) (dlam t₁)) ∧
      (∃ t₂ ∈ Set.Ioo 0 δ, 0 ≤ qubitGADRate2 (p t₂) (dp t₂) (lam t₂) (dlam t₂)) ∧
      (ContinuousOn dp (Set.Icc 0 δ) → ContinuousOn dlam (Set.Icc 0 δ) → 0 < dlam 0 →
        ∃ t ∈ Set.Ioo 0 δ, 0 ≤ qubitGADRate1 (p t) (dp t) (lam t) (dlam t) ∧
          0 ≤ qubitGADRate2 (p t) (dp t) (lam t) (dlam t) ∧
          IsQDSGenerator (qubitGADGenerator (qubitGADRate1 (p t) (dp t) (lam t) (dlam t))
            (qubitGADRate2 (p t) (dp t) (lam t) (dlam t)))) := by
  have hp'_b : ∀ t ∈ Set.Icc 0 δ, 0 ≤ 1 - p t ∧ 1 - p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t < 1 := fun t ht ↦
    ⟨by linarith [(hbounds t ht).2.1], by linarith [(hbounds t ht).1], (hbounds t ht).2.2⟩
  have hp'_d : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt (fun s ↦ 1 - p s) (-dp t) t ∧
      HasDerivAt lam (dlam t) t := fun t ht ↦ ⟨(hderiv t ht).1.const_sub 1, (hderiv t ht).2⟩
  obtain ⟨t₂, ht₂, hnn2⟩ := exists_rate1_nonneg_on_Ioo hδ hlam0 (continuousOn_const.sub hp_cont)
    hlam_cont hp'_d hp'_b
  refine ⟨exists_rate1_nonneg_on_Ioo hδ hlam0 hp_cont hlam_cont hderiv hbounds,
    ⟨t₂, ht₂, by simpa [qubitGADRate1_def, qubitGADRate2_def, neg_mul, mul_neg] using hnn2⟩,
    fun hdp_cont hdlam_cont hdlam0_pos ↦ ?_⟩
  rcases le_total (p 0) (1 / 2) with hp0_half | hp0_half
  · obtain ⟨t, ht, hr1, hr2⟩ := exists_both_rates_nonneg_of_lt_one hδ hlam0 hp_cont hdp_cont
      hlam_cont hdlam_cont hderiv hbounds hdlam0_pos (by linarith)
    exact ⟨t, ht, hr1, hr2, (isQDSGenerator_qubitGADGenerator hr1 hr2).2⟩
  · obtain ⟨t, ht, hr2', hr1'⟩ := exists_both_rates_nonneg_of_lt_one (p := fun s ↦ 1 - p s)
      (dp := fun s ↦ -dp s) hδ hlam0 (continuousOn_const.sub hp_cont) hdp_cont.neg hlam_cont
      hdlam_cont hp'_d hp'_b hdlam0_pos (by linarith)
    exact ⟨t, ht, by simpa [qubitGADRate1_def, qubitGADRate2_def] using hr1',
      by simpa [qubitGADRate1_def, qubitGADRate2_def, neg_mul, mul_neg] using hr2',
      (isQDSGenerator_qubitGADGenerator (by simpa [qubitGADRate1_def, qubitGADRate2_def] using hr1')
        (by simpa [qubitGADRate1_def, qubitGADRate2_def, neg_mul, mul_neg] using hr2')).2⟩

/-- For constant $p \in [0, 1]$ and any nondecreasing schedule $\lambda : \mathbb{R} \to [0, 1]$,
`fun t ↦ qubitGADChannel p (lam t)` is CP-divisible on $[0, \infty)$. -/
theorem isCPDivisible_qubitGADChannel_const {p : ℝ} {lam : ℝ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hmono : MonotoneOn lam (Set.Ici 0))
    (hbounds : ∀ t ≥ 0, 0 ≤ lam t ∧ lam t ≤ 1) :
    IsCPDivisible (fun t ↦ qubitGADChannel p (lam t)) := by
  rw [isCPDivisible_iff]
  intro t₁ t₂ ht₁ ht₁₂
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  have hle : lam t₁ ≤ lam t₂ := hmono ht₁ ht₂ ht₁₂
  rcases eq_or_lt_of_le (hbounds t₁ ht₁).2 with h1 | h1
  · have h2 : lam t₂ = 1 := le_antisymm (hbounds t₂ ht₂).2 (h1 ▸ hle)
    refine ⟨LinearMap.id, IsQuantumChannel.id, ?_⟩
    rw [h1, h2, LinearMap.id_comp]
  · refine ⟨qubitGADChannel p ((lam t₂ - lam t₁) / (1 - lam t₁)), ?_, ?_⟩
    · have hpos : 0 < 1 - lam t₁ := sub_pos.mpr h1
      exact isQuantumChannel_qubitGADChannel hp0 hp1
        (div_nonneg (sub_nonneg.mpr hle) hpos.le)
        ((div_le_one hpos).mpr (by linarith [(hbounds t₂ ht₂).2]))
    · exact qubitGADChannel_comp_of_le hp0 hp1 (hbounds t₁ ht₁).1 hle (hbounds t₂ ht₂).2 h1

private lemma qubitGADChannel_comp_of_rates {p₁ p₂ lam₁ lam₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (hlam₁0 : 0 ≤ lam₁) (hlam₁_lt : lam₁ < 1) (hlam₁₂ : lam₁ ≤ lam₂) (hlam₂1 : lam₂ ≤ 1)
    (ha : 0 ≤ lam₂ * p₂ - (1 - lam₂) * (lam₁ * p₁ / (1 - lam₁)))
    (hb : 0 ≤ lam₂ * (1 - p₂) - (1 - lam₂) * (lam₁ * (1 - p₁) / (1 - lam₁))) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsQuantumChannel Φ ∧ qubitGADChannel p₂ lam₂ = Φ.comp (qubitGADChannel p₁ lam₁) := by
  set a : ℝ := lam₂ * p₂ - (1 - lam₂) * (lam₁ * p₁ / (1 - lam₁))
  set b : ℝ := lam₂ * (1 - p₂) - (1 - lam₂) * (lam₁ * (1 - p₁) / (1 - lam₁))
  set μ : ℝ := (lam₂ - lam₁) / (1 - lam₁)
  have h1lam₁_pos : 0 < 1 - lam₁ := sub_pos.mpr hlam₁_lt
  have hab : a + b = μ := by dsimp [a, b, μ]; field_simp [h1lam₁_pos.ne']; ring
  rcases eq_or_lt_of_le hlam₁₂ with h_eq | hlt
  · have hμ0 : μ = 0 := by dsimp [μ]; rw [h_eq, sub_self, zero_div]
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hp_eq : lam₂ * p₂ = lam₁ * p₁ := by
      dsimp [a] at ha0; rw [← h_eq] at ha0 ⊢; rw [mul_div_cancel₀ _ h1lam₁_pos.ne'] at ha0; linarith
    have hq_eq : lam₂ * (1 - p₂) = lam₁ * (1 - p₁) := by
      dsimp [b] at hb0; rw [← h_eq] at hb0 ⊢; rw [mul_div_cancel₀ _ h1lam₁_pos.ne'] at hb0; linarith
    refine ⟨LinearMap.id, IsQuantumChannel.id, ?_⟩
    ext1 ρ; rw [LinearMap.comp_apply, LinearMap.id_apply]
    obtain ⟨a00, a11, a01, a10⟩ :=
      qubitGADChannel_apply_entries hp₂0 hp₂1 (hlam₁0.trans hlam₁₂) hlam₂1 ρ
    obtain ⟨b00, b11, b01, b10⟩ := qubitGADChannel_apply_entries hp₁0 hp₁1 hlam₁0 hlam₁_lt.le ρ
    have hp_eq' : (1 - p₂) * lam₂ = (1 - p₁) * lam₁ := by linarith
    have hq_eq' : p₂ * lam₂ = p₁ * lam₁ := by linarith
    exact matrix_fin2_ext
      (by rw [a00, b00, hp_eq', h_eq]) (by rw [a01, b01, h_eq])
      (by rw [a10, b10, h_eq]) (by rw [a11, b11, hq_eq', h_eq])
  · have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hlt) h1lam₁_pos
    have hμ_le : μ ≤ 1 := (div_le_one h1lam₁_pos).mpr (by linarith)
    set q : ℝ := a / μ
    have hq0 : 0 ≤ q := div_nonneg ha hμ_pos.le
    have hq1 : q ≤ 1 := (div_le_one hμ_pos).mpr (by linarith)
    have hqμ : q * μ = a := div_mul_cancel₀ a hμ_pos.ne'
    have h1qμ : (1 - q) * μ = b := by
      calc (1 - q) * μ = μ - q * μ := by ring
        _ = μ - a := by rw [hqμ]
        _ = (a + b) - a := by rw [← hab]
        _ = b := by ring
    have hmul1 : (1 - μ) * (1 - lam₁) = 1 - lam₂ := by
      have h1μ : 1 - μ = (1 - lam₂) / (1 - lam₁) := by dsimp [μ]; field_simp [h1lam₁_pos.ne']; ring
      rw [h1μ, div_mul_cancel₀ _ h1lam₁_pos.ne']
    have hsqrt_mul : Real.sqrt (1 - μ) * Real.sqrt (1 - lam₁) = Real.sqrt (1 - lam₂) := by
      rw [← Real.sqrt_mul (sub_nonneg.mpr hμ_le), hmul1]
    refine ⟨qubitGADChannel q μ, isQuantumChannel_qubitGADChannel hq0 hq1 hμ_pos.le hμ_le, ?_⟩
    ext1 ρ; rw [LinearMap.comp_apply]
    obtain ⟨e00, e11, e01, e10⟩ :=
      qubitGADChannel_apply_entries hp₂0 hp₂1 (hlam₁0.trans hlam₁₂) hlam₂1 ρ
    obtain ⟨f00, f11, f01, f10⟩ := qubitGADChannel_apply_entries hp₁0 hp₁1 hlam₁0 hlam₁_lt.le ρ
    obtain ⟨g00, g11, g01, g10⟩ :=
      qubitGADChannel_apply_entries hq0 hq1 hμ_pos.le hμ_le (qubitGADChannel p₁ lam₁ ρ)
    have htrY : qubitGADChannel p₁ lam₁ ρ 0 0 + qubitGADChannel p₁ lam₁ ρ 1 1 = ρ 0 0 + ρ 1 1 := by
      rw [f00, f11]; push_cast; ring
    have hc0 : (1 - p₂) * lam₂ = (1 - μ) * ((1 - p₁) * lam₁) + (1 - q) * μ := by
      rw [h1qμ]; dsimp [b, μ]; field_simp [h1lam₁_pos.ne']; ring
    have hc1 : p₂ * lam₂ = (1 - μ) * (p₁ * lam₁) + q * μ := by
      rw [hqμ]; dsimp [a, μ]; field_simp [h1lam₁_pos.ne']; ring
    have hmul1C : ((1 - lam₂ : ℝ) : ℂ) = ((1 - μ : ℝ) : ℂ) * ((1 - lam₁ : ℝ) : ℂ) := by
      exact_mod_cast hmul1.symm
    have hc0C : (((1 - p₂) * lam₂ : ℝ) : ℂ) =
        ((1 - μ : ℝ) : ℂ) * (((1 - p₁) * lam₁ : ℝ) : ℂ) + (((1 - q) * μ : ℝ) : ℂ) := by
      exact_mod_cast hc0
    have hc1C : ((p₂ * lam₂ : ℝ) : ℂ) =
        ((1 - μ : ℝ) : ℂ) * ((p₁ * lam₁ : ℝ) : ℂ) + ((q * μ : ℝ) : ℂ) := by exact_mod_cast hc1
    exact matrix_fin2_ext
      (by rw [e00, g00, htrY, f00]; linear_combination ρ 0 0 * hmul1C + (ρ 0 0 + ρ 1 1) * hc0C)
      (by rw [e01, g01, f01, ← mul_assoc, ← ofReal_mul, hsqrt_mul])
      (by rw [e10, g10, f10, ← mul_assoc, ← ofReal_mul, hsqrt_mul])
      (by rw [e11, g11, htrY, f11]; linear_combination ρ 1 1 * hmul1C + (ρ 0 0 + ρ 1 1) * hc1C)

/-- General impossibility of eternal CP-indivisibility for qubit GAD channels with possibly
time-dependent mixing parameter $p(t) \in [0, 1]$. -/
theorem not_isEternallyCPIndivisible_qubitGADChannel {p lam : ℝ → ℝ}
    (h0 : lam 0 = 0) (hcont : ContinuousWithinAt lam (Set.Ici 0) 0)
    (hbounds : ∀ t ≥ 0, 0 ≤ p t ∧ p t ≤ 1 ∧ 0 ≤ lam t ∧ lam t < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < δ ∧
      ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        IsQuantumChannel Φ ∧
          qubitGADChannel (p t₂) (lam t₂) = Φ.comp (qubitGADChannel (p t₁) (lam t₁)) := by
  by_cases hzero : ∃ t₁ ∈ Set.Ioo (0 : ℝ) (δ / 2), lam t₁ = 0
  · obtain ⟨t₁, ht₁, hlam₁⟩ := hzero
    refine ⟨t₁, δ / 2, ht₁.1, ht₁.2, by linarith, qubitGADChannel (p (δ / 2)) (lam (δ / 2)),
      isQuantumChannel_qubitGADChannel (hbounds _ (by positivity)).1
        (hbounds _ (by positivity)).2.1 (hbounds _ (by positivity)).2.2.1
        (hbounds _ (by positivity)).2.2.2.le, ?_⟩
    have hid : qubitGADChannel (p t₁) (lam t₁) = LinearMap.id := by
      rw [hlam₁]
      exact (qubitGADChannel_eq_id_iff (hbounds t₁ ht₁.1.le).1 (hbounds t₁ ht₁.1.le).2.1
        le_rfl zero_le_one).mpr rfl
    rw [hid, LinearMap.comp_id]
  · push Not at hzero
    have hlam_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (δ / 2), 0 < lam t := fun t ht ↦
      lt_of_le_of_ne (hbounds t ht.1.le).2.2.1 (Ne.symm (hzero t ht))
    by_cases hmid : ∃ t₂ ∈ Set.Ioo (0 : ℝ) (δ / 2), 0 < p t₂ ∧ p t₂ < 1
    · obtain ⟨t₂, ht₂, hp₂0, hp₂1⟩ := hmid
      have hl₂_pos : 0 < lam t₂ := hlam_pos t₂ ht₂
      have hl₂_lt : lam t₂ < 1 := (hbounds t₂ ht₂.1.le).2.2.2
      have h1l₂_pos : 0 < 1 - lam t₂ := sub_pos.mpr hl₂_lt
      let F₁ : ℝ → ℝ := fun s ↦ lam s * p s / (1 - lam s)
      let F₂ : ℝ → ℝ := fun s ↦ lam s * (1 - p s) / (1 - lam s)
      let c : ℝ := min (F₁ t₂) (F₂ t₂)
      have hc_pos : 0 < c := lt_min (div_pos (mul_pos hl₂_pos hp₂0) h1l₂_pos)
        (div_pos (mul_pos hl₂_pos (sub_pos.mpr hp₂1)) h1l₂_pos)
      have htend : Tendsto (fun s ↦ lam s / (1 - lam s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have ht0 : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa [h0] using (hcont.mono Set.Ioi_subset_Ici_self).tendsto
        have hdiv : Tendsto (fun s ↦ lam s / (1 - lam s)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (0 / (1 - 0))) :=
          ht0.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0) (by norm_num)
        simpa using hdiv
      obtain ⟨t₁, ht₁_lt_c, ht₁_pos, ht₁_lt⟩ :=
        ((htend.eventually (gt_mem_nhds hc_pos)).and (Ioo_mem_nhdsGT ht₂.1)).exists
      have ht₁_le : lam t₁ / (1 - lam t₁) ≤ c := ht₁_lt_c.le
      obtain ⟨hp₁0, hp₁1, hl₁0, hl₁_lt⟩ := hbounds t₁ ht₁_pos.le
      have h1l₁_pos : 0 < 1 - lam t₁ := sub_pos.mpr hl₁_lt
      have hF₁ : F₁ t₁ ≤ F₁ t₂ := calc
        F₁ t₁ ≤ lam t₁ / (1 - lam t₁) := div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hl₁0 hp₁1) h1l₁_pos.le
        _ ≤ c := ht₁_le
        _ ≤ F₁ t₂ := min_le_left _ _
      have hF₂ : F₂ t₁ ≤ F₂ t₂ := calc
        F₂ t₁ ≤ lam t₁ / (1 - lam t₁) := div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hl₁0 (by linarith)) h1l₁_pos.le
        _ ≤ c := ht₁_le
        _ ≤ F₂ t₂ := min_le_right _ _
      have hrat : lam t₁ / (1 - lam t₁) ≤ lam t₂ / (1 - lam t₂) := by
        have hsum₁ : F₁ t₁ + F₂ t₁ = lam t₁ / (1 - lam t₁) := by dsimp [F₁, F₂]; ring
        have hsum₂ : F₁ t₂ + F₂ t₂ = lam t₂ / (1 - lam t₂) := by dsimp [F₁, F₂]; ring
        linarith
      have hle_lam : lam t₁ ≤ lam t₂ := by
        have hm := (div_le_div_iff₀ h1l₁_pos h1l₂_pos).mp hrat
        nlinarith
      have ha : 0 ≤ lam t₂ * p t₂ - (1 - lam t₂) * (lam t₁ * p t₁ / (1 - lam t₁)) := by
        have := mul_nonneg h1l₂_pos.le (sub_nonneg.mpr hF₁)
        dsimp [F₁] at this; field_simp [h1l₂_pos.ne'] at this ⊢; linarith
      have hb : 0 ≤ lam t₂ * (1 - p t₂) - (1 - lam t₂) * (lam t₁ * (1 - p t₁) / (1 - lam t₁)) := by
        have := mul_nonneg h1l₂_pos.le (sub_nonneg.mpr hF₂)
        dsimp [F₂] at this; field_simp [h1l₂_pos.ne'] at this ⊢; linarith
      obtain ⟨Φ, hΦ, hcomp⟩ := qubitGADChannel_comp_of_rates hp₁0 hp₁1 (hbounds t₂ ht₂.1.le).1
        (hbounds t₂ ht₂.1.le).2.1 hl₁0 hl₁_lt hle_lam hl₂_lt.le ha hb
      exact ⟨t₁, t₂, ht₁_pos, ht₁_lt, by linarith [ht₂.2], Φ, hΦ, hcomp⟩
    · push Not at hmid
      have hp01 : ∀ t ∈ Set.Ioo (0 : ℝ) (δ / 2), p t = 0 ∨ p t = 1 := fun t ht ↦ by
        rcases eq_or_lt_of_le (hbounds t ht.1.le).1 with hp0 | hp0
        · exact Or.inl hp0.symm
        · exact Or.inr (le_antisymm (hbounds t ht.1.le).2.1 (hmid t ht hp0))
      let s₀ : ℝ := δ / 4
      have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) (δ / 2) := ⟨by positivity, by dsimp [s₀]; linarith⟩
      have hls₀_pos : 0 < lam s₀ := hlam_pos s₀ hs₀
      have htend : Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [h0] using (hcont.mono Set.Ioi_subset_Ici_self).tendsto
      obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        (htend.eventually (gt_mem_nhds hls₀_pos))
      let η₀ : ℝ := min η s₀
      have hη₀_pos : 0 < η₀ := lt_min hη_pos hs₀.1
      have hη₀_le_η : η₀ ≤ η := min_le_left _ _
      have hη₀_le_s₀ : η₀ ≤ s₀ := min_le_right _ _
      by_cases hhit : ∃ t₁ ∈ Set.Ioo (0 : ℝ) η₀, p t₁ = p s₀
      · obtain ⟨t₁, ht₁, hpt⟩ := hhit
        have ht₁_mem : t₁ ∈ Set.Ioo (0 : ℝ) (δ / 2) :=
          ⟨ht₁.1, lt_trans ht₁.2 (lt_of_le_of_lt hη₀_le_s₀ hs₀.2)⟩
        have hlam₁_le : lam t₁ ≤ lam s₀ := (hη_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁.1]
          exact lt_of_lt_of_le ht₁.2 hη₀_le_η, ht₁.1⟩).le
        obtain ⟨hp0, hp1, hl₁0, hl₁_lt⟩ := hbounds t₁ ht₁.1.le
        have hs₀_lt : lam s₀ < 1 := (hbounds s₀ hs₀.1.le).2.2.2
        have h1l₁_pos : 0 < 1 - lam t₁ := sub_pos.mpr hl₁_lt
        refine ⟨t₁, s₀, ht₁.1, lt_of_lt_of_le ht₁.2 hη₀_le_s₀, by dsimp [s₀]; linarith,
          qubitGADChannel (p s₀) ((lam s₀ - lam t₁) / (1 - lam t₁)),
          isQuantumChannel_qubitGADChannel (hbounds s₀ hs₀.1.le).1 (hbounds s₀ hs₀.1.le).2.1
            (div_nonneg (sub_nonneg.mpr hlam₁_le) h1l₁_pos.le)
            ((div_le_one h1l₁_pos).mpr (by linarith)), ?_⟩
        rw [← hpt]
        exact qubitGADChannel_comp_of_le hp0 hp1 hl₁0 hlam₁_le hs₀_lt.le hl₁_lt
      · push Not at hhit
        let q₀ : ℝ := 1 - p s₀
        have hp_const : ∀ t ∈ Set.Ioo (0 : ℝ) η₀, p t = q₀ := fun t ht ↦ by
          have ht_mem : t ∈ Set.Ioo (0 : ℝ) (δ / 2) :=
            ⟨ht.1, lt_trans ht.2 (lt_of_le_of_lt hη₀_le_s₀ hs₀.2)⟩
          rcases hp01 t ht_mem with hp_t | hp_t <;> rcases hp01 s₀ hs₀ with hp_s | hp_s
          · exact absurd (hp_t.trans hp_s.symm) (hhit t ht)
          · dsimp only [q₀]; rw [hp_t, hp_s]; norm_num
          · dsimp only [q₀]; rw [hp_t, hp_s]; norm_num
          · exact absurd (hp_t.trans hp_s.symm) (hhit t ht)
        obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂η, hle⟩ :=
          exists_lt_and_le_of_zero_at_zero h0 hcont (fun t ht ↦ (hbounds t ht).2.2.1) hη₀_pos
        have ht₂_pos : 0 < t₂ := ht₁.trans ht₁₂
        have ht₁_mem : t₁ ∈ Set.Ioo (0 : ℝ) η₀ := ⟨ht₁, lt_trans ht₁₂ ht₂η⟩
        have ht₂_mem : t₂ ∈ Set.Ioo (0 : ℝ) η₀ := ⟨ht₂_pos, ht₂η⟩
        obtain ⟨hp₁0, hp₁1, hl₁0, hl₁_lt⟩ := hbounds t₁ ht₁.le
        have hl₂_lt : lam t₂ < 1 := (hbounds t₂ ht₂_pos.le).2.2.2
        have h1l₁_pos : 0 < 1 - lam t₁ := sub_pos.mpr hl₁_lt
        have ht₂_lt : t₂ < δ := by
          have h := lt_trans ht₂η (lt_of_le_of_lt hη₀_le_s₀ hs₀.2)
          linarith
        refine ⟨t₁, t₂, ht₁, ht₁₂, ht₂_lt,
          qubitGADChannel q₀ ((lam t₂ - lam t₁) / (1 - lam t₁)),
          isQuantumChannel_qubitGADChannel (hp_const t₁ ht₁_mem ▸ hp₁0)
            (hp_const t₁ ht₁_mem ▸ hp₁1) (div_nonneg (sub_nonneg.mpr hle) h1l₁_pos.le)
            ((div_le_one h1l₁_pos).mpr (by linarith)), ?_⟩
        rw [hp_const t₁ ht₁_mem, hp_const t₂ ht₂_mem]
        exact qubitGADChannel_comp_of_le (hp_const t₁ ht₁_mem ▸ hp₁0)
          (hp_const t₁ ht₁_mem ▸ hp₁1) hl₁0 hle hl₂_lt.le hl₁_lt

/-- Convention-swap counterexample between  ($p$ on $E_3, E_4$) and
 ($p$ on $\gamma_1$): at $p = 1$, $\lambda(t) = 1 - e^{-t}$, and $t = 1$,
`qubitGADChannel 1 (lam t)` obeys the GKLS generator with $(\gamma_2, \gamma_1) = (0, 1)$ rather
than literal $(\gamma_1, \gamma_2) = (1, 0)$. -/
theorem qubitGAD_literal_p_convention_swap :
    let lam : ℝ → ℝ := fun s ↦ 1 - Real.exp (-s)
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    qubitGADRate1 1 0 (lam 1) (Real.exp (-1)) = 1 ∧
      qubitGADRate2 1 0 (lam 1) (Real.exp (-1)) = 0 ∧
      ¬ HasDerivAt (fun s ↦ qubitGADChannel 1 (lam s) ρ)
        (qubitGADGenerator (qubitGADRate1 1 0 (lam 1) (Real.exp (-1)))
          (qubitGADRate2 1 0 (lam 1) (Real.exp (-1))) (qubitGADChannel 1 (lam 1) ρ)) 1 := by
  intro lam ρ
  have hexp_ne : Real.exp (-1 : ℝ) ≠ 0 := Real.exp_ne_zero _
  have hr1 : qubitGADRate1 1 0 (lam 1) (Real.exp (-1)) = 1 := by
    simp only [qubitGADRate1_def, lam, mul_zero, zero_add, mul_one, sub_sub_cancel]
    exact div_self hexp_ne
  have hr2 : qubitGADRate2 1 0 (lam 1) (Real.exp (-1)) = 0 := by
    simp [qubitGADRate2_def]
  refine ⟨hr1, hr2, fun hd ↦ ?_⟩
  have hd_lam : HasDerivAt lam (Real.exp (-1)) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s) (-1) 1 := (hasDerivAt_id' (1 : ℝ)).neg
    simpa [lam] using hlin.exp.const_sub 1
  have hswap := hasDerivAt_qubitGADChannel_swap (p := fun _ ↦ (1 : ℝ)) (lam := lam)
    (dp := 0) (dlam := Real.exp (-1)) (t := 1) (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (by simp [lam]) (by simp [lam, Real.exp_pos]) (hasDerivAt_const 1 1) hd_lam ρ
  have huniq := hswap.unique hd
  rw [hr1, hr2] at huniq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) huniq
  have hent := qubitGADChannel_apply_entries (p := 1) (lam := lam 1) zero_le_one le_rfl
    (by simp [lam]) (by simp only [lam]; exact sub_le_self 1 (Real.exp_pos _).le) ρ
  have hg1 := qubitGADGenerator_entries 0 1 (qubitGADChannel 1 (lam 1) ρ)
  have hg2 := qubitGADGenerator_entries 1 0 (qubitGADChannel 1 (lam 1) ρ)
  rw [hg1.1, hg2.1, hent.1, hent.2.1] at h00
  simp only [ρ, Matrix.single_apply, lam] at h00
  norm_num at h00
  linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num), Real.exp_pos (-1 : ℝ)]

end Papers.arxiv_2203_10625
