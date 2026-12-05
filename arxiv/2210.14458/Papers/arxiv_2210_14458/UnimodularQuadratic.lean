module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, and Mojtaba Soltanalian, "Joint Waveform and
Passive Beamformer Design in Multi-IRS-Aided Radar", arXiv:2210.14458 (v3),
https://arxiv.org/abs/2210.14458. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2210_14458.QuadraticReformulation

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Unimodular Quadratic Programming and Bi-Quadratic Reformulation

This module formalizes Section III (Eq. 12) and Section IV (Eqs. 13–14, 16–20) of
`arXiv:2210.14458v3` (*Joint Waveform and Passive Beamformer Design in Multi-IRS-Aided Radar*,
`ICASSP_2023.tex`):

- Joint unimodular waveform and multi-IRS passive beamformer Fisher information objective
  `jointDesignObj` (Eq. 12).
- Unimodular quadratic program $\mathcal{P}_1$ (`uqpObj`, Eq. 13), power method-like iterations
  (PMLI) $\mathbf{s}^{(t+1)} = e^{\mathrm{j}\arg(\mathbf{G}\mathbf{s}^{(t)})}$ (`pmliStep`,
  `pmliIterate`, Eq. 14), linear inner-product optimality, and monotonic ascent
  `uqpObj_le_uqpObj_pmliStep` for positive semidefinite $\mathbf{G}$.
- Spectral diagonal loading $\mathbf{G} + \lambda_m\mathbf{I}$ (`diagLoadPosSemidef`) for
  $\lambda_m \ge -\lambda_{\min}(\mathbf{G})$ and $\lambda_M\mathbf{I} - \mathbf{E}$
  (`diagLoadNegSemidef`) for $\lambda_M \ge \lambda_{\max}(\mathbf{E})$, preserving the UQP
  objective up to an additive unimodular constant.
- Symmetric bi-quadratic reformulation $g(\boldsymbol{\nu}_1, \boldsymbol{\nu}_2) =
  \mathrm{Re}(\boldsymbol{\nu}_1^{\mathrm{H}}\mathbf{E}(\boldsymbol{\nu}_2)\boldsymbol{\nu}_1)$
  (Eqs. 16–18), quadratic penalty matrix $\mathcal{E}(\boldsymbol{\nu}_i)$ (Eq. 19), and
  augmented positive-semidefinite kernel $\hat{\mathbf{E}}(\boldsymbol{\nu}_i) =
  \hat{\lambda}_M\mathbf{I} - \mathcal{E}(\boldsymbol{\nu}_i)$ for UQP $\mathcal{P}_2$ (Eq. 20).

## Main declarations

- `Papers.arxiv_2210_14458.jointDesignObj`: joint DoA Fisher information objective (Eq. 12).
- `Papers.arxiv_2210_14458.uqpObj`, `Papers.arxiv_2210_14458.pmliStep`,
  `Papers.arxiv_2210_14458.pmliIterate`, `Papers.arxiv_2210_14458.uqpObj_le_uqpObj_pmliStep`:
  UQP $\mathcal{P}_1$ and PMLI monotonicity (Eqs. 13–14).
- `Papers.arxiv_2210_14458.diagLoadPosSemidef`,
  `Papers.arxiv_2210_14458.diagLoadNegSemidef`: spectral diagonal loading operators.
- `Papers.arxiv_2210_14458.biQuadObj`, `Papers.arxiv_2210_14458.biQuadMatrix`,
  `Papers.arxiv_2210_14458.biQuadObj_eq_biQuadMatrix`: bi-quadratic reformulation (Eqs. 16–17).
- `Papers.arxiv_2210_14458.beamformerNegLoadedMat`,
  `Papers.arxiv_2210_14458.beamformerMaxEig`,
  `Papers.arxiv_2210_14458.beamformerPenaltyMat`,
  `Papers.arxiv_2210_14458.beamformerPenaltyMaxEig`,
  `Papers.arxiv_2210_14458.beamformerAugMat`: penalty and augmented matrices (Eqs. 18–20).

## Source correspondence

- `ICASSP_2023.tex` (`arXiv:2210.14458v3`):
  - Section III, Eq. (12) (`eq:opt_crlb`): `unimodularBeamformer`, `jointDesignObj`,
    `crlb_antitone_of_jointDesignObj_le`.
  - Section IV, Eqs. (13)–(14) (`eq:opt_crlb2`, `eq:UQP_it`): `uqpObj`, `phaseAlignVec`,
    `pmliStep`, `pmliIterate`, `uqpObj_le_uqpObj_pmliStep`, `uqpObj_pmliIterate_monotone`.
  - Section IV, diagonal loading: `diagLoadPosSemidef`,
    `posSemidef_diagLoadPosSemidef`, `uqpObj_diagLoadPosSemidef`, `diagLoadNegSemidef`,
    `posSemidef_diagLoadNegSemidef`, `uqpObj_diagLoadNegSemidef`.
  - Section IV, Eqs. (16)–(18) (`eq_Neg_5`, `eq_Neg_6`, `neg8`): `beamformerQuadKernelLeft`,
    `beamformerQuadKernelRight`, `biQuadObj`, `biQuadMatrix`, `biQuadObj_eq_biQuadMatrix`,
    `beamformerMaxEig`, `beamformerNegLoadedMat`, `uqpObj_beamformerNegLoadedMat`.
  - Section IV, Eqs. (19)–(20) (`neg11`, `neg13`): `AugBeamformerIdx`,
    `augmentBeamformer`, `penalizedBiQuadObj`, `beamformerPenaltyMat`, `beamformerPenaltyMaxEig`,
    `uqpObj_beamformerPenaltyMat`, `beamformerAugMat`, `posSemidef_beamformerAugMat`,
    `uqpObj_beamformerAugMat`.
-/

public section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2210_14458

/-! ### Joint Design Objective and Unimodular Beamformer Space (Eq. 14) -/

section JointObjective

/-- The set of unimodular stacked IRS phase-shift vectors
$\boldsymbol{\nu} \in \Omega^{M \times N_m}$. -/
def unimodularBeamformer (M Nm : ℕ) : Set (Fin M × Fin Nm → ℂ) :=
  { nu | ∀ idx, ‖nu idx‖ = 1 }

/-- Definitional formula for `unimodularBeamformer`. -/
theorem unimodularBeamformer_def (M Nm : ℕ) :
    unimodularBeamformer M Nm = { nu | ∀ idx, ‖nu idx‖ = 1 } := by
  rfl

/-- Membership characterization for `unimodularBeamformer`. -/
@[simp, grind =]
theorem mem_unimodularBeamformer {M Nm : ℕ} {nu : Fin M × Fin Nm → ℂ} :
    nu ∈ unimodularBeamformer M Nm ↔ ∀ idx, ‖nu idx‖ = 1 := by
  rfl

/-- For `nu ∈ unimodularBeamformer M Nm`, the squared $\ell_2$ norm is
$\boldsymbol{\nu}^{\mathrm{H}} \boldsymbol{\nu} = M N_m$. -/
theorem dotProduct_self_of_mem_unimodularBeamformer {M Nm : ℕ}
    {nu : Fin M × Fin Nm → ℂ} (hnu : nu ∈ unimodularBeamformer M Nm) :
    star nu ⬝ᵥ nu = (M * Nm : ℕ) := by
  have hterm : ∀ idx : Fin M × Fin Nm, star (nu idx) * nu idx = 1 := fun idx ↦ by
    rw [Complex.star_def, Complex.conj_mul', hnu idx]
    norm_num
  simp only [dotProduct, Pi.star_apply, hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Joint DoA Fisher information objective $F_{\theta}(\boldsymbol{\nu}, \mathbf{X})$ maximized
over $(\mathbf{X}, \boldsymbol{\nu}) \in \Omega^{N_t \times N} \times \Omega^{M N_m}$ in Eq. (14)
(`eq:opt_crlb`). -/
@[expose] noncomputable def jointDesignObj (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ : ℝ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (nu : Fin M × Fin Nm → ℂ) : ℝ :=
  fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ

/-- Definitional formula for `jointDesignObj`. -/
theorem jointDesignObj_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ : ℝ)
    (X : Matrix (Fin Nt) (Fin N) ℂ) (nu : Fin M × Fin Nm → ℂ) :
    jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu =
      fisherInfo M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu) alpha X σ := by
  rfl

/-- Increasing the joint Fisher information objective $F_{\theta}(\boldsymbol{\nu}, \mathbf{X})$
strictly decreases (or preserves) the DoA Cramér–Rao lower bound $\mathrm{CRLB}(\theta) =
F_{\theta}^{-1}$. -/
theorem crlb_antitone_of_jointDesignObj_le (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (σ : ℝ)
    (X₁ X₂ : Matrix (Fin Nt) (Fin N) ℂ) (nu₁ nu₂ : Fin M × Fin Nm → ℂ)
    (hF₁ : 0 < jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₁ nu₁)
    (hle : jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₁ nu₁ ≤
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X₂ nu₂) :
    crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₂) alpha X₂ σ ≤
      crlb M Nt Nt N d lam dm Nm thetaRi offsets theta (beamformerBlock nu₁) alpha X₁ σ := by
  rw [crlb_def, crlb_def, ← jointDesignObj_def, ← jointDesignObj_def,
    inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le hF₁ hle

end JointObjective

/-! ### Unimodular Quadratic Program $\mathcal{P}_1$ and PMLI Monotonicity (Eqs. 15–16) -/

section PMLI

/-- Unimodular quadratic objective $\mathrm{Re}(\mathbf{s}^{\mathrm{H}} \mathbf{G} \mathbf{s})$
for problem $\mathcal{P}_1$ (Eq. 15, `eq:opt_crlb2`). -/
@[expose] noncomputable def uqpObj {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ) (s : ι → ℂ) : ℝ :=
  Complex.re (star s ⬝ᵥ (G *ᵥ s))

/-- Definitional formula for `uqpObj`. -/
theorem uqpObj_def {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s : ι → ℂ) :
    uqpObj G s = Complex.re (star s ⬝ᵥ (G *ᵥ s)) := by
  rfl

/-- Phase-alignment operator $e^{\mathrm{j}\arg(\mathbf{w})}$ mapping any complex vector
$\mathbf{w}$ onto the unimodular torus. -/
@[expose] noncomputable def phaseAlignVec {ι : Type*} (w : ι → ℂ) : ι → ℂ :=
  fun i ↦ Complex.exp (Complex.I * (Complex.arg (w i) : ℂ))

/-- Entrywise evaluation of `phaseAlignVec`. -/
@[simp, grind =]
theorem phaseAlignVec_apply {ι : Type*} (w : ι → ℂ) (i : ι) :
    phaseAlignVec w i = Complex.exp (Complex.I * (Complex.arg (w i) : ℂ)) := by
  rfl

/-- Every coordinate of `phaseAlignVec w` has unit modulus. -/
theorem norm_phaseAlignVec {ι : Type*} (w : ι → ℂ) (i : ι) :
    ‖phaseAlignVec w i‖ = 1 := by
  rw [phaseAlignVec_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- For `Fin n`, `phaseAlignVec w` belongs to `unimodularVec n`. -/
theorem phaseAlignVec_mem_unimodularVec {n : ℕ} (w : Fin n → ℂ) :
    phaseAlignVec w ∈ unimodularVec n :=
  mem_unimodularVec_iff.mpr fun i ↦ norm_phaseAlignVec w i

/-- Power method-like iteration (PMLI) update
$\mathbf{s}^{(t+1)} = e^{\mathrm{j}\arg(\mathbf{G}\mathbf{s}^{(t)})}$ (Eq. 16, `eq:UQP_it`). -/
@[expose] noncomputable def pmliStep {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ) (s : ι → ℂ) : ι → ℂ :=
  phaseAlignVec (G *ᵥ s)

/-- Definitional formula for `pmliStep`. -/
theorem pmliStep_def {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s : ι → ℂ) :
    pmliStep G s = phaseAlignVec (G *ᵥ s) := by
  rfl

/-- Entrywise evaluation of `pmliStep`. -/
@[simp, grind =]
theorem pmliStep_apply {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s : ι → ℂ) (i : ι) :
    pmliStep G s i = Complex.exp (Complex.I * (Complex.arg ((G *ᵥ s) i) : ℂ)) := by
  rfl

/-- Every coordinate of `pmliStep G s` has unit modulus. -/
theorem norm_pmliStep {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s : ι → ℂ) (i : ι) :
    ‖pmliStep G s i‖ = 1 :=
  norm_phaseAlignVec (G *ᵥ s) i

/-- For `Fin n`, `pmliStep G s` lies in $\Omega^n$. -/
theorem pmliStep_mem_unimodularVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → ℂ) :
    pmliStep G s ∈ unimodularVec n :=
  phaseAlignVec_mem_unimodularVec (G *ᵥ s)

/-- Multi-step PMLI trajectory $t \mapsto \mathbf{s}^{(t)}$ starting from $\mathbf{s}^{(0)}$. -/
@[expose] noncomputable def pmliIterate {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (s₀ : ι → ℂ) : ℕ → ι → ℂ
  | 0 => s₀
  | t + 1 => pmliStep G (pmliIterate G s₀ t)

/-- Base step of `pmliIterate`. -/
@[simp, grind =]
theorem pmliIterate_zero {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s₀ : ι → ℂ) :
    pmliIterate G s₀ 0 = s₀ := by
  rfl

/-- Recursive step of `pmliIterate`. -/
@[simp, grind =]
theorem pmliIterate_succ {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (s₀ : ι → ℂ) (t : ℕ) :
    pmliIterate G s₀ (t + 1) = pmliStep G (pmliIterate G s₀ t) := by
  rfl

/-- All PMLI iterates remain unimodular whenever the initialization is unimodular. -/
theorem pmliIterate_mem_unimodularVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    {s₀ : Fin n → ℂ} (hs₀ : s₀ ∈ unimodularVec n) (t : ℕ) :
    pmliIterate G s₀ t ∈ unimodularVec n := by
  induction t with
  | zero => exact hs₀
  | succ k _ => exact pmliStep_mem_unimodularVec G (pmliIterate G s₀ k)

/-- Exact phase alignment identity: $(e^{\mathrm{j}\arg(z)})^{\ast} z = \|z\|$ for all
$z \in \mathbb{C}$. -/
theorem star_exp_I_arg_mul (z : ℂ) :
    star (Complex.exp (Complex.I * (Complex.arg z : ℂ))) * z = (‖z‖ : ℂ) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hpolar : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  calc
    Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z
        = Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by
          rw [hpolar]
          ring_nf
    _ = (‖z‖ : ℂ) * (Complex.exp (-((Complex.arg z : ℂ) * Complex.I)) *
          Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
    _ = (‖z‖ : ℂ) * 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    _ = (‖z‖ : ℂ) := mul_one _

/-- For any complex target vector $\mathbf{w}$, $\mathbf{u}^{\star} =
e^{\mathrm{j}\arg(\mathbf{w})}$ achieves
$\mathrm{Re}((\mathbf{u}^{\star})^{\mathrm{H}}\mathbf{w}) = \sum_i \|\mathbf{w}_i\|$. -/
theorem re_dotProduct_star_phaseAlignVec {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    Complex.re (star (phaseAlignVec w) ⬝ᵥ w) = ∑ i : ι, ‖w i‖ := by
  simp only [dotProduct, Pi.star_apply, phaseAlignVec_apply, star_exp_I_arg_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Linear optimality of phase alignment on the unimodular torus: for any $\mathbf{u}$ with
$\|\mathbf{u}_i\| = 1$, $\mathrm{Re}(\mathbf{u}^{\mathrm{H}}\mathbf{w}) \le
\mathrm{Re}((e^{\mathrm{j}\arg(\mathbf{w})})^{\mathrm{H}}\mathbf{w})$. -/
theorem re_dotProduct_star_le_phaseAlignVec {ι : Type*} [Fintype ι]
    (w u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    Complex.re (star u ⬝ᵥ w) ≤ Complex.re (star (phaseAlignVec w) ⬝ᵥ w) := by
  rw [re_dotProduct_star_phaseAlignVec, dotProduct, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    Complex.re (star (u i) * w i)
        ≤ ‖star (u i) * w i‖ := Complex.re_le_norm _
    _ = ‖star (u i)‖ * ‖w i‖ := norm_mul _ _
    _ = ‖u i‖ * ‖w i‖ := by rw [norm_star]
    _ = 1 * ‖w i‖ := by rw [hu i]
    _ = ‖w i‖ := one_mul _

/-- **PMLI Monotonicity Theorem (Eq. 16)**: if $\mathbf{G}$ is Hermitian positive semidefinite
and $\mathbf{s}$ is unimodular ($\|\mathbf{s}_i\| = 1$), then one PMLI step
$\mathbf{s}_{\mathrm{next}} = e^{\mathrm{j}\arg(\mathbf{G}\mathbf{s})}$ monotonically increases
the UQP objective:
$$\mathrm{Re}(\mathbf{s}^{\mathrm{H}}\mathbf{G}\mathbf{s}) \le
\mathrm{Re}(\mathbf{s}_{\mathrm{next}}^{\mathrm{H}}\mathbf{G}\mathbf{s}) \le
\mathrm{Re}(\mathbf{s}_{\mathrm{next}}^{\mathrm{H}}\mathbf{G}\mathbf{s}_{\mathrm{next}}).$$ -/
theorem uqpObj_le_uqpObj_pmliStep {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℂ} (hG : G.PosSemidef) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    uqpObj G s ≤ Complex.re (star (pmliStep G s) ⬝ᵥ (G *ᵥ s)) ∧
      Complex.re (star (pmliStep G s) ⬝ᵥ (G *ᵥ s)) ≤ uqpObj G (pmliStep G s) := by
  set sNext := pmliStep G s
  have hlin : uqpObj G s ≤ Complex.re (star sNext ⬝ᵥ (G *ᵥ s)) :=
    re_dotProduct_star_le_phaseAlignVec (G *ᵥ s) s hs
  have hquad_nonneg : 0 ≤ Complex.re (star (sNext - s) ⬝ᵥ (G *ᵥ (sNext - s))) :=
    (Complex.nonneg_iff.mp (hG.dotProduct_mulVec_nonneg (sNext - s))).1
  have hsymm : Complex.re (star s ⬝ᵥ (G *ᵥ sNext)) =
      Complex.re (star sNext ⬝ᵥ (G *ᵥ s)) := by
    have h1 : star (star sNext ⬝ᵥ (G *ᵥ s)) = star s ⬝ᵥ (G *ᵥ sNext) := by
      have hH : Gᴴ = G := hG.isHermitian
      calc
        star (star sNext ⬝ᵥ (G *ᵥ s)) = star (G *ᵥ s) ⬝ᵥ sNext := by
          rw [star_dotProduct, star_star, dotProduct_comm]
        _ = (star s ᵥ* Gᴴ) ⬝ᵥ sNext := by rw [Matrix.star_mulVec]
        _ = (star s ᵥ* G) ⬝ᵥ sNext := by rw [hH]
        _ = star s ⬝ᵥ (G *ᵥ sNext) := (Matrix.dotProduct_mulVec _ _ _).symm
    rw [← h1, Complex.star_def, Complex.conj_re]
  have hexp : Complex.re (star (sNext - s) ⬝ᵥ (G *ᵥ (sNext - s))) =
      uqpObj G sNext - 2 * Complex.re (star sNext ⬝ᵥ (G *ᵥ s)) + uqpObj G s := by
    have hvec : star (sNext - s) ⬝ᵥ (G *ᵥ (sNext - s)) =
        star sNext ⬝ᵥ (G *ᵥ sNext) - star sNext ⬝ᵥ (G *ᵥ s) -
          star s ⬝ᵥ (G *ᵥ sNext) + star s ⬝ᵥ (G *ᵥ s) := by
      simp only [Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub]
      ring
    rw [hvec, Complex.add_re, Complex.sub_re, Complex.sub_re, hsymm, uqpObj_def, uqpObj_def]
    ring
  rw [hexp] at hquad_nonneg
  exact ⟨hlin, by linarith⟩

/-- Monotone ascent along PMLI iterates `pmliIterate G s₀`. -/
theorem uqpObj_pmliIterate_monotone {ι : Type*} [Fintype ι]
    {G : Matrix ι ι ℂ} (hG : G.PosSemidef) {s₀ : ι → ℂ} (hs₀ : ∀ i, ‖s₀ i‖ = 1) :
    Monotone (fun t ↦ uqpObj G (pmliIterate G s₀ t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have ht : ∀ i, ‖pmliIterate G s₀ t i‖ = 1 := by
    induction t with
    | zero => exact hs₀
    | succ k _ => exact norm_pmliStep G (pmliIterate G s₀ k)
  have hstep := uqpObj_le_uqpObj_pmliStep hG ht
  exact hstep.1.trans hstep.2

end PMLI

/-! ### Spectral Diagonal Loading and Unimodular Constant Shift (Eqs. 17 & 20) -/

section DiagonalLoading

private noncomputable def toEuclidean {ι : Type*} (s : ι → ℂ) :
    EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm s

private lemma norm_sq_toEuclidean {ι : Type*} [Fintype ι] (s : ι → ℂ) :
    ‖toEuclidean s‖ ^ 2 = Complex.re (star s ⬝ᵥ s) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toEuclidean, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, WithLp.equiv_symm_apply]

private lemma re_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (s : ι → ℂ) :
    RCLike.re (inner ℂ (toEuclidean s) (A.toEuclideanLin (toEuclidean s))) =
      Complex.re (star s ⬝ᵥ (A *ᵥ s)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hlin : (A.toEuclideanLin (toEuclidean s)).ofLp = A *ᵥ s := rfl
  have hs : (toEuclidean s).ofLp = s := rfl
  rw [hlin, hs, RCLike.re_to_complex]
  have hconj : star (star s ⬝ᵥ (A *ᵥ s)) = star (A *ᵥ s) ⬝ᵥ s := by
    rw [star_dotProduct, star_star, dotProduct_comm]
  have hre : (star (A *ᵥ s) ⬝ᵥ s).re = (star s ⬝ᵥ (A *ᵥ s)).re := by
    rw [← hconj, Complex.star_def, Complex.conj_re]
  rw [dotProduct_comm _ (star s)]

private lemma isHermitian_smul_real_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]

private lemma isHermitian_quadForm_im_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ι → ℂ) :
    (star s ⬝ᵥ (A *ᵥ s)).im = 0 := by
  have hH : Aᴴ = A := hA
  have hconj : star (star s ⬝ᵥ (A *ᵥ s)) = star s ⬝ᵥ (A *ᵥ s) := by
    calc
      star (star s ⬝ᵥ (A *ᵥ s)) = star (A *ᵥ s) ⬝ᵥ s := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      _ = (star s ᵥ* Aᴴ) ⬝ᵥ s := by rw [Matrix.star_mulVec]
      _ = (star s ᵥ* A) ⬝ᵥ s := by rw [hH]
      _ = star s ⬝ᵥ (A *ᵥ s) := (Matrix.dotProduct_mulVec _ _ _).symm
  have him : -(star s ⬝ᵥ (A *ᵥ s)).im = (star s ⬝ᵥ (A *ᵥ s)).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- Positive diagonal loading $\tilde{\mathbf{G}} = \mathbf{G} + \lambda_m \mathbf{I}$. -/
@[expose] noncomputable def diagLoadPosSemidef {ι : Type*} [DecidableEq ι]
    (G : Matrix ι ι ℂ) (lamMin : ℝ) : Matrix ι ι ℂ :=
  G + (lamMin : ℂ) • (1 : Matrix ι ι ℂ)

/-- Definitional formula for `diagLoadPosSemidef`. -/
theorem diagLoadPosSemidef_def {ι : Type*} [DecidableEq ι]
    (G : Matrix ι ι ℂ) (lamMin : ℝ) :
    diagLoadPosSemidef G lamMin = G + (lamMin : ℂ) • (1 : Matrix ι ι ℂ) := by
  rfl

/-- For $\lambda_m \ge -\lambda_{\min}(\mathbf{G})$, the diagonally loaded matrix
$\mathbf{G} + \lambda_m \mathbf{I}$ is Hermitian positive semidefinite. -/
theorem posSemidef_diagLoadPosSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) {lamMin : ℝ} (hlam : -hG.minEigenvalue ≤ lamMin) :
    (diagLoadPosSemidef G lamMin).PosSemidef := by
  have hH : (diagLoadPosSemidef G lamMin).IsHermitian := by
    rw [diagLoadPosSemidef_def]
    exact hG.add (isHermitian_smul_real_one lamMin)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun s ↦ ?_⟩
  have hspec := hG.minEigenvalue_mul_norm_sq_le_re_inner (toEuclidean s)
  rw [re_inner_toEuclideanLin, norm_sq_toEuclidean] at hspec
  have hquad : star s ⬝ᵥ (diagLoadPosSemidef G lamMin *ᵥ s) =
      star s ⬝ᵥ (G *ᵥ s) + (lamMin : ℂ) * (star s ⬝ᵥ s) := by
    rw [diagLoadPosSemidef_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have himG : (star s ⬝ᵥ (G *ᵥ s)).im = 0 := isHermitian_quadForm_im_zero hG s
  have hself_eq : star s ⬝ᵥ s = ((∑ x : ι, ‖s x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have himS : (star s ⬝ᵥ s).im = 0 := by
    rw [hself_eq, Complex.ofReal_im]
  have hre : 0 ≤ (star s ⬝ᵥ (diagLoadPosSemidef G lamMin *ᵥ s)).re := by
    rw [hquad, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hnonneg : 0 ≤ (hG.minEigenvalue + lamMin) * (star s ⬝ᵥ s).re :=
      mul_nonneg (by linarith) (by rw [← norm_sq_toEuclidean]; positivity)
    linarith
  have him : 0 = (star s ⬝ᵥ (diagLoadPosSemidef G lamMin *ᵥ s)).im := by
    rw [hquad, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      himG, himS, mul_zero, zero_mul, add_zero, add_zero]
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

/-- Unimodular constant shift identity for positive diagonal loading (`ICASSP_2023.tex`,
Section IV):
$\mathbf{s}^{\mathrm{H}} (\mathbf{G} + \lambda_m \mathbf{I}) \mathbf{s} =
\lambda_m |\iota| + \mathbf{s}^{\mathrm{H}} \mathbf{G} \mathbf{s}$. -/
theorem uqpObj_diagLoadPosSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (lamMin : ℝ) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    uqpObj (diagLoadPosSemidef G lamMin) s =
      lamMin * (Fintype.card ι : ℝ) + uqpObj G s := by
  have hself : star s ⬝ᵥ s = (Fintype.card ι : ℂ) := by
    have h1 : ∀ i, star (s i) * s i = 1 := fun i ↦ by
      rw [Complex.star_def, Complex.conj_mul', hs i]
      norm_num
    simp only [dotProduct, Pi.star_apply, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [uqpObj_def, diagLoadPosSemidef_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hself,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, sub_zero, uqpObj_def, add_comm]

/-- Negative spectral diagonal loading $\tilde{\mathbf{E}} = \lambda_M \mathbf{I} - \mathbf{E}$
converting minimization to positive-semidefinite maximization (Eq. 20). -/
@[expose] noncomputable def diagLoadNegSemidef {ι : Type*} [DecidableEq ι]
    (E : Matrix ι ι ℂ) (lamMax : ℝ) : Matrix ι ι ℂ :=
  (lamMax : ℂ) • (1 : Matrix ι ι ℂ) - E

/-- Definitional formula for `diagLoadNegSemidef`. -/
theorem diagLoadNegSemidef_def {ι : Type*} [DecidableEq ι]
    (E : Matrix ι ι ℂ) (lamMax : ℝ) :
    diagLoadNegSemidef E lamMax = (lamMax : ℂ) • (1 : Matrix ι ι ℂ) - E := by
  rfl

/-- For $\lambda_M \ge \lambda_{\max}(\mathbf{E})$, $\lambda_M \mathbf{I} - \mathbf{E}$ is
Hermitian positive semidefinite. -/
theorem posSemidef_diagLoadNegSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) {lamMax : ℝ} (hlam : hE.maxEigenvalue ≤ lamMax) :
    (diagLoadNegSemidef E lamMax).PosSemidef := by
  have hH : (diagLoadNegSemidef E lamMax).IsHermitian := by
    rw [diagLoadNegSemidef_def]
    exact (isHermitian_smul_real_one lamMax).sub hE
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun s ↦ ?_⟩
  have hspec := hE.re_inner_le_maxEigenvalue_mul_norm_sq (toEuclidean s)
  rw [re_inner_toEuclideanLin, norm_sq_toEuclidean] at hspec
  have hquad : star s ⬝ᵥ (diagLoadNegSemidef E lamMax *ᵥ s) =
      (lamMax : ℂ) * (star s ⬝ᵥ s) - star s ⬝ᵥ (E *ᵥ s) := by
    rw [diagLoadNegSemidef_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have himE : (star s ⬝ᵥ (E *ᵥ s)).im = 0 := isHermitian_quadForm_im_zero hE s
  have hself_eq : star s ⬝ᵥ s = ((∑ x : ι, ‖s x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  have himS : (star s ⬝ᵥ s).im = 0 := by
    rw [hself_eq, Complex.ofReal_im]
  have hre : 0 ≤ (star s ⬝ᵥ (diagLoadNegSemidef E lamMax *ᵥ s)).re := by
    rw [hquad, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hnonneg : 0 ≤ (lamMax - hE.maxEigenvalue) * (star s ⬝ᵥ s).re :=
      mul_nonneg (by linarith) (by rw [← norm_sq_toEuclidean]; positivity)
    linarith
  have him : 0 = (star s ⬝ᵥ (diagLoadNegSemidef E lamMax *ᵥ s)).im := by
    rw [hquad, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      himE, himS, mul_zero, zero_mul, add_zero, sub_zero]
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

/-- Unimodular constant shift identity for negative spectral loading (`ICASSP_2023.tex`,
Section IV):
$\mathbf{s}^{\mathrm{H}} (\lambda_M \mathbf{I} - \mathbf{E}) \mathbf{s} =
\lambda_M |\iota| - \mathbf{s}^{\mathrm{H}} \mathbf{E} \mathbf{s}$. -/
theorem uqpObj_diagLoadNegSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (lamMax : ℝ) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    uqpObj (diagLoadNegSemidef E lamMax) s =
      lamMax * (Fintype.card ι : ℝ) - uqpObj E s := by
  have hself : star s ⬝ᵥ s = (Fintype.card ι : ℂ) := by
    have h1 : ∀ i, star (s i) * s i = 1 := fun i ↦ by
      rw [Complex.star_def, Complex.conj_mul', hs i]
      norm_num
    simp only [dotProduct, Pi.star_apply, h1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [uqpObj_def, diagLoadNegSemidef_def, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hself,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, zero_mul, sub_zero, uqpObj_def]

end DiagonalLoading

/-! ### Bi-Quadratic Reformulation, Penalty Block Matrix, and UQP $\mathcal{P}_2$ (Eqs. 18–23) -/

section BiQuadratic

/-- Left induced quadratic matrix $\mathbf{G}_1(\boldsymbol{\nu}) =
\mathbf{Q}_1(\boldsymbol{\nu})^{\mathrm{H}} \mathbf{T} \mathbf{Q}_1(\boldsymbol{\nu})$
(`ICASSP_2023.tex`, Section IV). -/
noncomputable def beamformerQuadKernelLeft (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × Fin Nm) (Fin M × Fin Nm) ℂ :=
  let Q₁ := beamformerQuadLeft M Nm nu
  let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
  Q₁ᴴ * T * Q₁

/-- Definitional formula for `beamformerQuadKernelLeft`. -/
theorem beamformerQuadKernelLeft_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu =
      (beamformerQuadLeft M Nm nu)ᴴ *
        irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ *
        beamformerQuadLeft M Nm nu := by
  rfl

/-- Right induced quadratic matrix $\mathbf{G}_2(\boldsymbol{\nu}) =
\mathbf{Q}_2(\boldsymbol{\nu})^{\mathrm{H}} \mathbf{T} \mathbf{Q}_2(\boldsymbol{\nu})$
(`ICASSP_2023.tex`, Section IV). -/
noncomputable def beamformerQuadKernelRight (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × Fin Nm) (Fin M × Fin Nm) ℂ :=
  let Q₂ := beamformerQuadRight M Nm nu
  let T := irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
  Q₂ᴴ * T * Q₂

/-- Definitional formula for `beamformerQuadKernelRight`. -/
theorem beamformerQuadKernelRight_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu =
      (beamformerQuadRight M Nm nu)ᴴ *
        irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ *
        beamformerQuadRight M Nm nu := by
  rfl

/-- $\mathbf{G}_1(\boldsymbol{\nu})$ is Hermitian positive semidefinite. -/
theorem posSemidef_beamformerQuadKernelLeft (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).PosSemidef :=
  (posSemidef_irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X
    σ).conjTranspose_mul_mul_same (beamformerQuadLeft M Nm nu)

/-- $\mathbf{G}_2(\boldsymbol{\nu})$ is Hermitian positive semidefinite. -/
theorem posSemidef_beamformerQuadKernelRight (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    (beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      nu).PosSemidef :=
  (posSemidef_irsQuarticMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X
    σ).conjTranspose_mul_mul_same (beamformerQuadRight M Nm nu)

/-- Symmetric bi-quadratic objective
$$g(\boldsymbol{\nu}_1, \boldsymbol{\nu}_2) = \frac{1}{2} \mathrm{Re}\!\left(
\boldsymbol{\nu}_1^{\mathrm{H}} \mathbf{G}_1(\boldsymbol{\nu}_2) \boldsymbol{\nu}_1 +
\boldsymbol{\nu}_2^{\mathrm{H}} \mathbf{G}_1(\boldsymbol{\nu}_1) \boldsymbol{\nu}_2\right)$$
from Eq. (18) (`eq_Neg_5`). -/
noncomputable def biQuadObj (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu₁ nu₂ : Fin M × Fin Nm → ℂ) : ℝ :=
  let G₁ := beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
  (1 / 2 : ℝ) * (uqpObj (G₁ nu₂) nu₁ + uqpObj (G₁ nu₁) nu₂)

/-- Definitional formula for `biQuadObj`. -/
theorem biQuadObj_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu₁ nu₂ : Fin M × Fin Nm → ℂ) :
    biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁ nu₂ =
      (1 / 2 : ℝ) *
        (uqpObj
            (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂)
            nu₁ +
          uqpObj
            (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁)
            nu₂) := by
  rfl

/-- Symmetry
$g(\boldsymbol{\nu}_1, \boldsymbol{\nu}_2) = g(\boldsymbol{\nu}_2, \boldsymbol{\nu}_1)$. -/
theorem biQuadObj_symm (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu₁ nu₂ : Fin M × Fin Nm → ℂ) :
    biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁ nu₂ =
      biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂ nu₁ := by
  simp only [biQuadObj, add_comm]

/-- Diagonal evaluation $g(\boldsymbol{\nu}, \boldsymbol{\nu}) = F_{\theta}(\boldsymbol{\nu})$
(`ICASSP_2023.tex`, Section IV). -/
theorem biQuadObj_self (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu nu =
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu := by
  have h1 : uqpObj
      (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu) nu =
      jointDesignObj M Nt N d lam dm Nm thetaRi offsets theta alpha σ X nu := by
    rw [uqpObj_def, beamformerQuadKernelLeft, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
      ← fisherInfo_eq_quarticLeft, jointDesignObj_def]
  rw [biQuadObj, h1]
  ring

/-- Symmetrized bi-quadratic matrix $\mathbf{E}(\boldsymbol{\nu}) =
\frac{1}{2}\left(\mathbf{G}_1(\boldsymbol{\nu}) + \mathbf{G}_2(\boldsymbol{\nu})\right)$
from Eq. (19) (`eq_Neg_6`). -/
noncomputable def biQuadMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × Fin Nm) (Fin M × Fin Nm) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu +
     beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu)

/-- Definitional formula for `biQuadMatrix`. -/
theorem biQuadMatrix_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu =
      ((1 / 2 : ℝ) : ℂ) •
        (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu +
          beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu) := by
  rfl

/-- $\mathbf{E}(\boldsymbol{\nu})$ is Hermitian positive semidefinite. -/
theorem posSemidef_biQuadMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    (biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).PosSemidef := by
  have hadd :=
    (posSemidef_beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).add
      (posSemidef_beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu)
  exact hadd.smul (Complex.zero_le_real.mpr (by norm_num))

/-- $\mathbf{E}(\boldsymbol{\nu})$ is Hermitian. -/
theorem isHermitian_biQuadMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    (biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).IsHermitian :=
  (posSemidef_biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).isHermitian

/-- Bi-quadratic matrix representation (Eq. 19, `eq_Neg_6`):
$$g(\boldsymbol{\nu}_1, \boldsymbol{\nu}_2) =
\mathrm{Re}\!\left(\boldsymbol{\nu}_1^{\mathrm{H}} \mathbf{E}(\boldsymbol{\nu}_2)
\boldsymbol{\nu}_1\right).$$ -/
theorem biQuadObj_eq_biQuadMatrix (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu₁ nu₂ : Fin M × Fin Nm → ℂ) :
    biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁ nu₂ =
      uqpObj (biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂) nu₁ := by
  have hswap : uqpObj
      (beamformerQuadKernelLeft M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₁) nu₂ =
      uqpObj
      (beamformerQuadKernelRight M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu₂) nu₁ := by
    simp only [uqpObj_def, beamformerQuadKernelLeft, beamformerQuadKernelRight,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      beamformerQuadLeft_mulVec_eq_right M Nm nu₁ nu₂]
  rw [biQuadObj, hswap, uqpObj_def, biQuadMatrix]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    uqpObj_def]

/-- Canonical spectral upper bound $\lambda_M = \lambda_{\max}(\mathbf{E}(\boldsymbol{\nu}))$
for negative diagonal loading in Eq. (20) (`neg8`). -/
noncomputable def beamformerMaxEig {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) : ℝ :=
  let _ : Nonempty (Fin M × Fin Nm) := Nonempty.intro (⟨0, hM⟩, ⟨0, hNm⟩)
  (isHermitian_biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu).maxEigenvalue

/-- Definitional formula for `beamformerMaxEig`. -/
theorem beamformerMaxEig_def {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nu =
      @Matrix.IsHermitian.maxEigenvalue _ _ _ _ _ (Nonempty.intro (⟨0, hM⟩, ⟨0, hNm⟩)) _
        (isHermitian_biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu) := by
  rfl

/-- Diagonally loaded matrix $\tilde{\mathbf{E}}(\boldsymbol{\nu}_i) =
\lambda_M \mathbf{I} - \mathbf{E}(\boldsymbol{\nu}_i)$ for UQP Eq. (20) (`neg8`). -/
noncomputable def beamformerNegLoadedMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    Matrix (Fin M × Fin Nm) (Fin M × Fin Nm) ℂ :=
  diagLoadNegSemidef (biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu) lamMax

/-- Definitional formula for `beamformerNegLoadedMat`. -/
theorem beamformerNegLoadedMat_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nu =
      diagLoadNegSemidef (biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nu)
        lamMax := by
  rfl

/-- For $\lambda_M \ge \lambda_{\max}(\mathbf{E}(\boldsymbol{\nu}_i))$,
$\tilde{\mathbf{E}}(\boldsymbol{\nu}_i)$ is Hermitian positive semidefinite. -/
theorem posSemidef_beamformerNegLoadedMat {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax : ℝ)
    (nu : Fin M × Fin Nm → ℂ)
    (hlam : beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nu ≤
      lamMax) :
    (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
      nu).PosSemidef := by
  let _ : Nonempty (Fin M × Fin Nm) := Nonempty.intro (⟨0, hM⟩, ⟨0, hNm⟩)
  rw [beamformerMaxEig_def] at hlam
  exact posSemidef_diagLoadNegSemidef _ hlam

/-- Canonical spectral loading $\lambda_M = \lambda_{\max}(\mathbf{E}(\boldsymbol{\nu}))$ makes
$\tilde{\mathbf{E}}(\boldsymbol{\nu})$ Hermitian positive semidefinite (Eq. 20). -/
theorem posSemidef_beamformerNegLoadedMat_maxEig {M : ℕ} (hM : 0 < M) (Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) {Nm : ℕ} (hNm : 0 < Nm) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ : ℝ)
    (nu : Fin M × Fin Nm → ℂ) :
    (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ
      (beamformerMaxEig hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ nu)
      nu).PosSemidef :=
  posSemidef_beamformerNegLoadedMat hM Nt N d lam dm hNm thetaRi offsets theta alpha X σ _ nu
    le_rfl

/-- Unimodular shift identity for $\tilde{\mathbf{E}}(\boldsymbol{\nu}_i)$ (`ICASSP_2023.tex`,
Section IV):
$$\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i) \boldsymbol{\nu}_j =
\lambda_M M N_m - g(\boldsymbol{\nu}_j, \boldsymbol{\nu}_i).$$ -/
theorem uqpObj_beamformerNegLoadedMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm) :
    uqpObj (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ)
        nuⱼ =
      lamMax * ((M * Nm : ℕ) : ℝ) -
        biQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nuⱼ nuᵢ := by
  rw [beamformerNegLoadedMat, uqpObj_diagLoadNegSemidef _ lamMax hnuⱼ,
    biQuadObj_eq_biQuadMatrix]
  simp only [Fintype.card_prod, Fintype.card_fin]

/-- Index type $(M \times N_m) \oplus 1$ for the augmented $(M N_m + 1)$-dimensional beamformer
vector $\bar{\boldsymbol{\nu}}_j = [\boldsymbol{\nu}_j^{\top}, 1]^{\top}$ (Eqs. 22–23). -/
abbrev AugBeamformerIdx (M Nm : ℕ) := (Fin M × Fin Nm) ⊕ Unit

/-- Augmented beamformer vector $\bar{\boldsymbol{\nu}}_j =
[\boldsymbol{\nu}_j^{\top}, 1]^{\top} \in \mathbb{C}^{M N_m + 1}$. -/
@[expose] def augmentBeamformer {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) :
    AugBeamformerIdx M Nm → ℂ :=
  Sum.elim nu (fun _ ↦ 1)

/-- Entrywise evaluation of `augmentBeamformer`. -/
@[simp, grind =]
theorem augmentBeamformer_inl {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) (idx : Fin M × Fin Nm) :
    augmentBeamformer nu (Sum.inl idx) = nu idx := by
  rfl

/-- Scalar entry evaluation of `augmentBeamformer`. -/
@[simp, grind =]
theorem augmentBeamformer_inr {M Nm : ℕ} (nu : Fin M × Fin Nm → ℂ) (u : Unit) :
    augmentBeamformer nu (Sum.inr u) = 1 := by
  rfl

/-- Every entry of `augmentBeamformer nu` has unit modulus whenever `nu` is unimodular. -/
theorem norm_augmentBeamformer {M Nm : ℕ} {nu : Fin M × Fin Nm → ℂ}
    (hnu : nu ∈ unimodularBeamformer M Nm) (k : AugBeamformerIdx M Nm) :
    ‖augmentBeamformer nu k‖ = 1 := by
  cases k with
  | inl idx => exact hnu idx
  | inr u => simp

/-- Penalized UQP objective (Eq. 21, `neg11`):
$$\mathrm{Re}\!\left(\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i)
\boldsymbol{\nu}_j\right) + \eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2.$$ -/
noncomputable def penalizedBiQuadObj (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) : ℝ :=
  uqpObj (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ)
      nuⱼ +
    η * ∑ idx : Fin M × Fin Nm, ‖nuᵢ idx - nuⱼ idx‖ ^ 2

/-- Definitional formula for `penalizedBiQuadObj`. -/
theorem penalizedBiQuadObj_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ) :
    penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ =
      uqpObj (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ)
          nuⱼ +
        η * ∑ idx : Fin M × Fin Nm, ‖nuᵢ idx - nuⱼ idx‖ ^ 2 := by
  rfl

/-- Block penalty matrix $\mathcal{E}(\boldsymbol{\nu}_i) =
\begin{pmatrix} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i) & -\eta \boldsymbol{\nu}_i \\
-\eta \boldsymbol{\nu}_i^{\mathrm{H}} & 2\eta M N_m \end{pmatrix}$ from Eq. (22) (`neg12`). -/
noncomputable def beamformerPenaltyMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    Matrix (AugBeamformerIdx M Nm) (AugBeamformerIdx M Nm) ℂ :=
  Matrix.fromBlocks
    (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ)
    (Matrix.of fun idx _ ↦ -((η : ℂ) * nuᵢ idx))
    (Matrix.of fun _ idx ↦ -((η : ℂ) * star (nuᵢ idx)))
    (Matrix.of fun _ _ ↦ ((2 * η * ((M * Nm : ℕ) : ℝ) : ℝ) : ℂ))

/-- Definitional formula for `beamformerPenaltyMat`. -/
theorem beamformerPenaltyMat_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ =
      Matrix.fromBlocks
        (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ)
        (Matrix.of fun idx _ ↦ -((η : ℂ) * nuᵢ idx))
        (Matrix.of fun _ idx ↦ -((η : ℂ) * star (nuᵢ idx)))
        (Matrix.of fun _ _ ↦ ((2 * η * ((M * Nm : ℕ) : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- $\mathcal{E}(\boldsymbol{\nu}_i)$ is Hermitian for any real $\eta \in \mathbb{R}$. -/
theorem isHermitian_beamformerPenaltyMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    (beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
      nuᵢ).IsHermitian := by
  have hEtilde : (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
      nuᵢ).IsHermitian :=
    (isHermitian_smul_real_one lamMax).sub
      (isHermitian_biQuadMatrix M Nt N d lam dm Nm thetaRi offsets theta alpha X σ nuᵢ)
  rw [beamformerPenaltyMat, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨hEtilde, ?_, ?_, ?_⟩
  · ext u idx
    simp [Matrix.conjTranspose_apply]
  · ext idx u
    simp [Matrix.conjTranspose_apply]
  · ext u v
    simp [Matrix.conjTranspose_apply]

/-- Exact block quadratic equivalence (Eq. 22, `neg12`): for unimodular
$\boldsymbol{\nu}_i, \boldsymbol{\nu}_j \in \Omega^{M \times N_m}$,
$$\mathrm{Re}\!\left(\bar{\boldsymbol{\nu}}_j^{\mathrm{H}} \mathcal{E}(\boldsymbol{\nu}_i)
\bar{\boldsymbol{\nu}}_j\right) =
\mathrm{Re}\!\left(\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i)
\boldsymbol{\nu}_j\right) + \eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2.$$ -/
theorem uqpObj_beamformerPenaltyMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ)
    (hnuᵢ : nuᵢ ∈ unimodularBeamformer M Nm) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm) :
    uqpObj (beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ)
        (augmentBeamformer nuⱼ) =
      penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ := by
  have hquad : star (augmentBeamformer nuⱼ) ⬝ᵥ
      (beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ *ᵥ
        augmentBeamformer nuⱼ) =
      star nuⱼ ⬝ᵥ
        (beamformerNegLoadedMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax nuᵢ *ᵥ
          nuⱼ) -
        ((η : ℂ) * (star nuⱼ ⬝ᵥ nuᵢ) + (η : ℂ) * (star nuᵢ ⬝ᵥ nuⱼ)) +
        ((2 * η * ((M * Nm : ℕ) : ℝ) : ℝ) : ℂ) := by
    simp only [beamformerPenaltyMat, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Fintype.sum_unique, PUnit.default_eq_unit, Pi.star_apply, augmentBeamformer_inl,
      augmentBeamformer_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, star_one, mul_one,
      one_mul, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
    have hswap : ∀ f : Fin M × Fin Nm → ℂ,
        (∑ idx : Fin M × Fin Nm, star (nuⱼ idx) * ((η : ℂ) * f idx)) =
          ∑ idx : Fin M × Fin Nm, (η : ℂ) * (star (nuⱼ idx) * f idx) := fun f ↦
      Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hswap]
    ring
  have hre_cross : Complex.re ((η : ℂ) * (star nuⱼ ⬝ᵥ nuᵢ) + (η : ℂ) * (star nuᵢ ⬝ᵥ nuⱼ)) =
      2 * η * Complex.re (star nuᵢ ⬝ᵥ nuⱼ) := by
    have hconj : star (star nuᵢ ⬝ᵥ nuⱼ) = star nuⱼ ⬝ᵥ nuᵢ := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [← hconj, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re]
    ring
  have hnorm_sq : ∑ idx : Fin M × Fin Nm, ‖nuᵢ idx - nuⱼ idx‖ ^ 2 =
      2 * ((M * Nm : ℕ) : ℝ) - 2 * Complex.re (star nuᵢ ⬝ᵥ nuⱼ) := by
    have hterm : ∀ idx : Fin M × Fin Nm,
        ‖nuᵢ idx - nuⱼ idx‖ ^ 2 = 2 - 2 * Complex.re (star (nuᵢ idx) * nuⱼ idx) := by
      intro idx
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
      simp only [Complex.normSq_eq_norm_sq, hnuᵢ idx, hnuⱼ idx, one_pow,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, dotProduct, Pi.star_apply, Complex.re_sum]
    ring
  rw [uqpObj_def, hquad, penalizedBiQuadObj, uqpObj_def, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re, hre_cross, hnorm_sq]
  ring

/-- Augmented Hermitian kernel matrix
$$\hat{\mathbf{E}}(\boldsymbol{\nu}_i) = \hat{\lambda}_M \mathbf{I} -
\mathcal{E}(\boldsymbol{\nu}_i)$$
for UQP $\mathcal{P}_2$ (Eq. 23, `neg13`). -/
@[expose] noncomputable def beamformerAugMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ)
    (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    Matrix (AugBeamformerIdx M Nm) (AugBeamformerIdx M Nm) ℂ :=
  diagLoadNegSemidef
    (beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ) lamHat

/-- Definitional identity $\hat{\mathbf{E}}(\boldsymbol{\nu}_i) =
\hat{\lambda}_M \mathbf{I} - \mathcal{E}(\boldsymbol{\nu}_i)$. -/
theorem beamformerAugMat_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η nuᵢ =
      (lamHat : ℂ) • (1 : Matrix (AugBeamformerIdx M Nm) (AugBeamformerIdx M Nm) ℂ) -
        beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ := by
  rfl

/-- Canonical spectral upper bound $\hat{\lambda}_M =
\lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$ for the augmented UQP $\mathcal{P}_2$
(Eq. 23, `neg13`). -/
noncomputable def beamformerPenaltyMaxEig (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) : ℝ :=
  (isHermitian_beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
    nuᵢ).maxEigenvalue

/-- Definitional formula for `beamformerPenaltyMaxEig`. -/
theorem beamformerPenaltyMaxEig_def (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ =
      (isHermitian_beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
        nuᵢ).maxEigenvalue := by
  rfl

/-- For $\hat{\lambda}_M \ge \lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$, the augmented
matrix $\hat{\mathbf{E}}(\boldsymbol{\nu}_i)$ is Hermitian positive semidefinite (Eq. 23). -/
theorem posSemidef_beamformerAugMat (M Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ)
    (hlam : beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η
      nuᵢ ≤ lamHat) :
    (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η
      nuᵢ).PosSemidef := by
  rw [beamformerPenaltyMaxEig_def] at hlam
  exact posSemidef_diagLoadNegSemidef _ hlam

/-- Canonical spectral loading $\hat{\lambda}_M = \lambda_{\max}(\mathcal{E}(\boldsymbol{\nu}_i))$
renders $\hat{\mathbf{E}}(\boldsymbol{\nu}_i)$ Hermitian positive semidefinite (Eq. 23). -/
theorem posSemidef_beamformerAugMat_maxEig (M Nt N : ℕ) (d lam : ℝ)
    (dm : Fin M → ℝ) (Nm : ℕ) (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ)
    (theta : ℝ) (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax η : ℝ)
    (nuᵢ : Fin M × Fin Nm → ℂ) :
    (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax
      (beamformerPenaltyMaxEig M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ)
      η nuᵢ).PosSemidef :=
  posSemidef_beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax _ η nuᵢ
    le_rfl

/-- Unimodular shift identity for the augmented UQP $\mathcal{P}_2$ (Eq. 23, `neg13`):
$$\bar{\boldsymbol{\nu}}_j^{\mathrm{H}} \hat{\mathbf{E}}(\boldsymbol{\nu}_i)
\bar{\boldsymbol{\nu}}_j = \hat{\lambda}_M (M N_m + 1) - \left(
\boldsymbol{\nu}_j^{\mathrm{H}} \tilde{\mathbf{E}}(\boldsymbol{\nu}_i) \boldsymbol{\nu}_j +
\eta \|\boldsymbol{\nu}_i - \boldsymbol{\nu}_j\|_2^2\right).$$ -/
theorem uqpObj_beamformerAugMat (M Nt N : ℕ) (d lam : ℝ) (dm : Fin M → ℝ) (Nm : ℕ)
    (thetaRi : Fin M → ℝ) (offsets : Fin M → ℝ) (theta : ℝ)
    (alpha : Fin M → ℂ) (X : Matrix (Fin Nt) (Fin N) ℂ) (σ lamMax lamHat η : ℝ)
    (nuᵢ nuⱼ : Fin M × Fin Nm → ℂ)
    (hnuᵢ : nuᵢ ∈ unimodularBeamformer M Nm) (hnuⱼ : nuⱼ ∈ unimodularBeamformer M Nm) :
    uqpObj
        (beamformerAugMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax lamHat η nuᵢ)
        (augmentBeamformer nuⱼ) =
      lamHat * ((M * Nm + 1 : ℕ) : ℝ) -
        penalizedBiQuadObj M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ := by
  rw [beamformerAugMat, uqpObj_diagLoadNegSemidef _ lamHat (norm_augmentBeamformer hnuⱼ),
    uqpObj_beamformerPenaltyMat M Nt N d lam dm Nm thetaRi offsets theta alpha X σ lamMax η nuᵢ nuⱼ
      hnuᵢ hnuⱼ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]

end BiQuadratic

end Papers.arxiv_2210_14458
