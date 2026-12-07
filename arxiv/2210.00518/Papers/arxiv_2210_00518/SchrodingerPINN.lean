module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat S. Mukhametzhanov, "High Precision
   Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed
   Neural Networks", arXiv:2210.00518 (2022-10-02), https://arxiv.org/abs/2210.00518v2. Original
   paper copyright (c) 2022 Marat S. Mukhametzhanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_00518.PINNLoss

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Nonlinear Schrödinger Equation PINN and Taylor `PointSetBC` Formulation

Formalizes Section 5.3 (Nonlinear Schrödinger Equation, eqs. (36)–(37), lines 461–521; eqs./text
in lines 464–484 and Fig. 4 in lines 485–521) of Marat S. Mukhametzhanov, *High Precision
Differentiation Techniques for Data-Driven Solution of Nonlinear PDEs by Physics-Informed Neural
Networks* (`arXiv:2210.00518v2`):

1. **Complex-to-real NLS equivalence**: defines `Papers.arxiv_2210_00518.nlsComplexResidual`,
   the 2-component real RHS `Papers.arxiv_2210_00518.nlsRealRHS`, and the Euclidean residual
   operator `Papers.arxiv_2210_00518.nlsRealOp`, proving the exact equivalence between
   `nlsComplexResidual h p = 0` and the real $(U, V)$ PDE system
   (`Papers.arxiv_2210_00518.nlsComplexResidual_eq_zero_iff`,
   `Papers.arxiv_2210_00518.nlsComplexResidual_eq_zero_iff_realSystem`).
2. **Initial/boundary conditions and PINN loss functionals**: defines
   `Papers.arxiv_2210_00518.nlsIC` ($h(0, x) = 2 \mathrm{sech}(x)$), periodic trace
   `Papers.arxiv_2210_00518.nlsPeriodicTrace` at $x = \pm 5$, field-level and 2-output
   `[2, 64, 64, 64, 64, 64, 2]` ANN losses (`Papers.arxiv_2210_00518.nlsFieldPINNLoss`,
   `Papers.arxiv_2210_00518.nlsFieldTaylorPINNLoss`, `Papers.arxiv_2210_00518.nlsPINNLoss`,
   `Papers.arxiv_2210_00518.nlsTaylorPINNLoss`), with nonnegativity, exact-zero
   characterizations, global minimality, and the quantitative Taylor `PointSetBC` remainder bound
   `Papers.arxiv_2210_00518.nlsFieldTaylorPINNLoss_exact_le`.
3. **Algorithm 1 derivative evaluation and non-vacuity witnesses**: computes the first-order time
   derivative produced by Algorithm 1 at $t = 0$
   (`Papers.arxiv_2210_00518.nls_paperAlgDeriv_one`), exhibits the standing-wave solution
   $h(t, x) = e^{i t}$ (`Papers.arxiv_2210_00518.nlsStandingWave_solves_complexResidual`), and
   gives zero-field and zero-ANN positive-loss witnesses
   (`Papers.arxiv_2210_00518.nlsFieldPINNLoss_zero_pos`,
   `Papers.arxiv_2210_00518.nlsPINNLoss_zeroPaperPINN_pos`).

## Main declarations (`Papers.arxiv_2210_00518.*`)

- `nlsComplexResidual`, `nlsComplexResidual_def`, `nlsRealRHS`, `nlsRealRHS_def`, `nlsRealOp`,
  `nlsRealOp_def`, `nlsComplexResidual_eq_zero_iff`, `nlsComplexResidual_eq_zero_iff_realSystem`
- `nlsIC`, `nlsIC_def`, `nlsPeriodicTrace`, `nlsPeriodicTrace_def`, `nlsFieldPINNLoss`,
  `nlsFieldPINNLoss_def`, `nlsFieldTaylorPINNLoss`, `nlsFieldTaylorPINNLoss_def`, `nlsPINNLoss`,
  `nlsPINNLoss_def`, `nlsTaylorPINNLoss`, `nlsTaylorPINNLoss_def`
- `nlsFieldPINNLoss_nonneg`, `nlsFieldTaylorPINNLoss_nonneg`, `nlsPINNLoss_nonneg`,
  `nlsTaylorPINNLoss_nonneg`, `nlsFieldPINNLoss_eq_zero_iff`, `nlsPINNLoss_eq_zero_iff`,
  `nlsFieldTaylorPINNLoss_eq_zero_iff`, `nlsTaylorPINNLoss_eq_zero_iff`,
  `nlsFieldPINNLoss_eq_zero_of_exact`, `isMinOn_nlsFieldPINNLoss_of_exact`,
  `nlsFieldTaylorPINNLoss_exact_le`
- `nls_paperAlgDeriv_one`, `nlsStandingWave_solves_complexResidual`, `nlsFieldPINNLoss_zero_pos`,
  `nlsPINNLoss_zeroPaperPINN_pos`

## Source correspondence

`pde_diff.tex` (`arXiv:2210.00518v2`, Section 5.3, lines 461–521;
eqs./text 464–484, Fig. 4 485–521):
- Eq. (36) (lines 464–466) and real/imaginary system decomposition (line 478):
  `nlsComplexResidual`, `nlsRealRHS`, `nlsRealOp`, `nlsComplexResidual_eq_zero_iff`,
  `nlsComplexResidual_eq_zero_iff_realSystem`, `nlsStandingWave_solves_complexResidual`.
- Eq. (37) (lines 468–476) and PINN / Taylor `PointSetBC` training
  (lines 478–483): `nlsIC`, `nlsPeriodicTrace`, `nlsFieldPINNLoss`, `nlsFieldTaylorPINNLoss`,
  `nlsPINNLoss`, `nlsTaylorPINNLoss`, `nlsFieldTaylorPINNLoss_exact_le`, `nls_paperAlgDeriv_one`,
  `nlsFieldPINNLoss_zero_pos`, `nlsPINNLoss_zeroPaperPINN_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_00518

open Set
open scoped Nat Topology

private lemma mul_dirichletLoss_pos {X Y : Type*} [NormedAddCommGroup Y] {ι : Type*} [Fintype ι]
    {w : ℝ} (hw : 0 < w) (target : X → Y) (pts : ι → X) (u : X → Y) {k₀ : ι}
    (hk₀ : u (pts k₀) ≠ target (pts k₀)) :
    0 < w * NeuralNetwork.dirichletBoundaryLoss target pts u := by
  rw [NeuralNetwork.dirichletBoundaryLoss_eq]
  have hk : 0 < ‖u (pts k₀) - target (pts k₀)‖ ^ 2 := by
    positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hk₀)]
  exact mul_pos hw
    (div_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, hk⟩)
      (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k₀⟩)))

/-! ### Nonlinear Schrödinger Equation -/

section NonlinearSchrodinger

/-- Complex Nonlinear Schrödinger residual `i h_t + 0.5 h_{xx} + |h|^2 h` (eq. 36). -/
@[expose] noncomputable def nlsComplexResidual (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * partialFst h p + (0.5 : ℂ) * partialSnd (partialSnd h) p +
    ((Complex.normSq (h p) : ℝ) : ℂ) * h p

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsComplexResidual`. -/
theorem nlsComplexResidual_def (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : nlsComplexResidual h p =
    Complex.I * partialFst h p + (0.5 : ℂ) * partialSnd (partialSnd h) p +
      ((Complex.normSq (h p) : ℝ) : ℂ) * h p := rfl

/-- Real two-component right-hand side for the NLS system `h = U + i V`. -/
@[expose] def nlsRealRHS : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ → Fin 2 → ℝ :=
  fun w _ wxx _ _ ↦
    ![-0.5 * wxx 1 - (w 0 ^ 2 + w 1 ^ 2) * w 1, 0.5 * wxx 0 + (w 0 ^ 2 + w 1 ^ 2) * w 0]

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsRealRHS`. -/
theorem nlsRealRHS_def (w wx wxx : Fin 2 → ℝ) (t x : ℝ) : nlsRealRHS w wx wxx t x =
    ![-0.5 * wxx 1 - (w 0 ^ 2 + w 1 ^ 2) * w 1, 0.5 * wxx 0 + (w 0 ^ 2 + w 1 ^ 2) * w 0] := rfl

/-- Euclidean residual operator `w_t - nlsRealRHS(w, w_x, w_{xx}, t, x)` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def nlsRealOp (w : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (partialFst w p -
    nlsRealRHS (w p) (partialSnd w p) (partialSnd (partialSnd w) p) p.1 p.2)

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsRealOp`. -/
theorem nlsRealOp_def (w : ℝ × ℝ → Fin 2 → ℝ) (p : ℝ × ℝ) :
    nlsRealOp w p = WithLp.toLp 2 (partialFst w p -
      nlsRealRHS (w p) (partialSnd w p) (partialSnd (partialSnd w) p) p.1 p.2) := rfl

private lemma partialFst_re_im {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {h : ℝ × ℝ → ℂ}
    (hh : ContDiffOn ℝ 1 h Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ (h q).re) p = (partialFst h p).re ∧
      partialFst (fun q ↦ (h q).im) p = (partialFst h p).im := by
  have hd := (hh.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv⟩

private lemma partialSnd_re_im {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {h : ℝ × ℝ → ℂ}
    (hh : ContDiffOn ℝ 1 h Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ (h q).re) p = (partialSnd h p).re ∧
      partialSnd (fun q ↦ (h q).im) p = (partialSnd h p).im := by
  have hd := (hh.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv⟩

private lemma partialSnd_partialSnd_re_im {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {h : ℝ × ℝ → ℂ}
    (hh : ContDiffOn ℝ 2 h Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (partialSnd (fun q ↦ (h q).re)) p = (partialSnd (partialSnd h) p).re ∧
      partialSnd (partialSnd (fun q ↦ (h q).im)) p = (partialSnd (partialSnd h) p).im := by
  have hh1 : ContDiffOn ℝ 1 h Ω := hh.of_le (by norm_num)
  have hsnd1 : ContDiffOn ℝ 1 (partialSnd h) Ω :=
    ((by norm_num : (1 : WithTop ℕ∞) + 1 = 2) ▸ hh).partialSnd hΩ
  have hmem : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hre2 : partialSnd (partialSnd (fun q ↦ (h q).re)) p =
      partialSnd (fun q ↦ (partialSnd h q).re) p :=
    partialSnd_congr_of_eventuallyEq (G := fun q ↦ (partialSnd h q).re) (by
      filter_upwards [hmem] with y hy using (partialSnd_re_im hΩ hh1 hy).1)
  have him2 : partialSnd (partialSnd (fun q ↦ (h q).im)) p =
      partialSnd (fun q ↦ (partialSnd h q).im) p :=
    partialSnd_congr_of_eventuallyEq (G := fun q ↦ (partialSnd h q).im) (by
      filter_upwards [hmem] with y hy using (partialSnd_re_im hΩ hh1 hy).2)
  rw [hre2, him2]; exact partialSnd_re_im hΩ hsnd1 hp

/-- Exact complex-to-real PDE equivalence for the Nonlinear Schrödinger equation (`pde_diff.tex`,
eq. 36 and lines 473–478). -/
theorem nlsComplexResidual_eq_zero_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {h : ℝ × ℝ → ℂ} (hh : ContDiffOn ℝ 2 h Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    nlsComplexResidual h p = 0 ↔
      partialFst (fun q ↦ (h q).re) p =
        -0.5 * partialSnd (partialSnd (fun q ↦ (h q).im)) p -
          ((h p).re ^ 2 + (h p).im ^ 2) * (h p).im ∧
      partialFst (fun q ↦ (h q).im) p =
        0.5 * partialSnd (partialSnd (fun q ↦ (h q).re)) p +
          ((h p).re ^ 2 + (h p).im ^ 2) * (h p).re := by
  obtain ⟨hfst_re, hfst_im⟩ := partialFst_re_im hΩ (hh.of_le (by norm_num)) hp
  obtain ⟨hsnd2_re, hsnd2_im⟩ := partialSnd_partialSnd_re_im hΩ hh hp
  rw [nlsComplexResidual_def, Complex.ext_iff, Complex.zero_re, Complex.zero_im,
    hfst_re, hfst_im, hsnd2_re, hsnd2_im, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, zero_add, zero_sub]
  rw [show (0.5 : ℂ).re = 0.5 by norm_num, show (0.5 : ℂ).im = 0 by norm_num]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hu, hv⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Complex-to-real equivalence packaged via `nlsRealOp` on `(Re h, Im h)`. -/
theorem nlsComplexResidual_eq_zero_iff_realSystem {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {h : ℝ × ℝ → ℂ} (hh : ContDiffOn ℝ 2 h Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    nlsComplexResidual h p = 0 ↔ nlsRealOp (fun q ↦ ![(h q).re, (h q).im]) p = 0 := by
  let w : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ ![(h q).re, (h q).im]
  have hw_cd : ContDiffOn ℝ 2 w Ω := contDiffOn_pi.mpr fun j ↦ by
    fin_cases j
    · exact (Complex.reCLM.contDiff (n := 2)).comp_contDiffOn hh
    · exact (Complex.imCLM.contDiff (n := 2)).comp_contDiffOn hh
  have hw1 : ContDiffOn ℝ 1 w Ω := hw_cd.of_le (by norm_num)
  have hwsnd : ContDiffOn ℝ 1 (partialSnd w) Ω :=
    ((by norm_num : (1 : WithTop ℕ∞) + 1 = 2) ▸ hw_cd).partialSnd hΩ
  have hmem : {y : ℝ | (p.1, y) ∈ Ω} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hw_fst : ∀ j : Fin 2, partialFst w p j = partialFst (fun q ↦ w q j) p := fun j ↦
    TaylorJet.partialFst_pi_apply hΩ hw1 hp j
  have hw_snd2 : ∀ j : Fin 2,
      partialSnd (partialSnd w) p j = partialSnd (partialSnd (fun q ↦ w q j)) p := fun j ↦ by
    rw [TaylorJet.partialSnd_pi_apply hΩ hwsnd hp j]
    refine partialSnd_congr_of_eventuallyEq (G := fun q ↦ partialSnd (fun r ↦ w r j) q) ?_
    filter_upwards [hmem] with y hy using TaylorJet.partialSnd_pi_apply hΩ hw1 hy j
  rw [nlsComplexResidual_eq_zero_iff hΩ hh hp, nlsRealOp_def]
  have hzero : WithLp.toLp 2 (partialFst w p -
      nlsRealRHS (w p) (partialSnd w p) (partialSnd (partialSnd w) p) p.1 p.2) = 0 ↔
      partialFst w p = nlsRealRHS (w p) (partialSnd w p) (partialSnd (partialSnd w) p) p.1 p.2 := by
    rw [← WithLp.toLp_zero 2 (V := Fin 2 → ℝ), (WithLp.toLp_injective 2).eq_iff, sub_eq_zero]
  rw [hzero, funext_iff, Fin.forall_fin_two]
  simp only [hw_fst, hw_snd2, nlsRealRHS_def, w, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- NLS initial condition `h(0, x) = 2 sech x + 0 i` (`pde_diff.tex`, eq. 37). -/
@[expose] noncomputable def nlsIC (x : ℝ) : Fin 2 → ℝ := ![2 / Real.cosh x, 0]

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsIC`. -/
theorem nlsIC_def (x : ℝ) : nlsIC x = ![2 / Real.cosh x, 0] := rfl

/-- Periodic boundary trace `(w(t, 5) - w(t, -5), w_x(t, 5) - w_x(t, -5))` for NLS. -/
@[expose]
noncomputable def nlsPeriodicTrace (w : ℝ × ℝ → Fin 2 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![w (t, 5) 0 - w (t, -5) 0, w (t, 5) 1 - w (t, -5) 1,
    partialSnd w (t, 5) 0 - partialSnd w (t, -5) 0,
    partialSnd w (t, 5) 1 - partialSnd w (t, -5) 1]

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsPeriodicTrace`. -/
theorem nlsPeriodicTrace_def (w : ℝ × ℝ → Fin 2 → ℝ) (t : ℝ) : nlsPeriodicTrace w t =
    WithLp.toLp 2 ![w (t, 5) 0 - w (t, -5) 0, w (t, 5) 1 - w (t, -5) 1,
      partialSnd w (t, 5) 0 - partialSnd w (t, -5) 0,
      partialSnd w (t, 5) 1 - partialSnd w (t, -5) 1] := rfl

section NLSLosses

variable {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
  (w_p w_b w_ic w_t : ℝ) (K : ℕ) (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ)
  (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)

/-- Field-level PINN loss for the 2-component Nonlinear Schrödinger system (eqs. 36–37). -/
@[expose] noncomputable def nlsFieldPINNLoss (w : ℝ × ℝ → Fin 2 → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss w_p w_b nlsRealOp 0 (fun v p ↦ nlsPeriodicTrace v p.1) 0
      pts_p (fun j ↦ (pts_b j, 0)) w +
    w_ic * NeuralNetwork.dirichletBoundaryLoss (fun x ↦ WithLp.toLp 2 (nlsIC x)) pts_ic
      (fun x ↦ WithLp.toLp 2 (w (0, x)))

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsFieldPINNLoss`. -/
theorem nlsFieldPINNLoss_def (w : ℝ × ℝ → Fin 2 → ℝ) :
    nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w =
      NeuralNetwork.pinnLoss w_p w_b nlsRealOp 0 (fun v p ↦ nlsPeriodicTrace v p.1) 0
          pts_p (fun j ↦ (pts_b j, 0)) w +
        w_ic * NeuralNetwork.dirichletBoundaryLoss (fun x ↦ WithLp.toLp 2 (nlsIC x)) pts_ic
          (fun x ↦ WithLp.toLp 2 (w (0, x))) := rfl

/-- Field-level Taylor `PointSetBC`-augmented PINN loss for the NLS system. -/
@[expose] noncomputable def nlsFieldTaylorPINNLoss (w : ℝ × ℝ → Fin 2 → ℝ) : ℝ :=
  nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w +
    w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
      (fun p ↦ WithLp.toLp 2 (taylorPointSetObs nlsRealRHS nlsIC K pts_x p))
      (fun q ↦ WithLp.toLp 2 (w q))

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsFieldTaylorPINNLoss`. -/
theorem nlsFieldTaylorPINNLoss_def (w : ℝ × ℝ → Fin 2 → ℝ) :
    nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x w =
      nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w +
        w_t * NeuralNetwork.dataLoss (taylorPointSetGrid pts_x)
          (fun p ↦ WithLp.toLp 2 (taylorPointSetObs nlsRealRHS nlsIC K pts_x p))
          (fun q ↦ WithLp.toLp 2 (w q)) := rfl

/-- Standard PINN loss for a 2-output `[2, 64, 64, 64, 64, 64, 2]` ANN solving NLS via
`evalVecPINN 2`. -/
@[expose] noncomputable def nlsPINNLoss (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) : ℝ :=
  nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsPINNLoss`. -/
theorem nlsPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    nlsPINNLoss w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ =
      nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic
        (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

/-- Taylor `PointSetBC`-augmented PINN loss for a 2-output `[2, 64, 64, 64, 64, 64, 2]` ANN
solving NLS via `evalVecPINN 2`. -/
@[expose]
noncomputable def nlsTaylorPINNLoss (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) : ℝ :=
  nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
    (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq)

/-- Definitional expansion of `Papers.arxiv_2210_00518.nlsTaylorPINNLoss`. -/
theorem nlsTaylorPINNLoss_def (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    nlsTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ =
      nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x
        (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) := rfl

variable {w_p w_b w_ic w_t} in
/-- `nlsFieldPINNLoss` is nonnegative for nonnegative weights. -/
theorem nlsFieldPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (w : ℝ × ℝ → Fin 2 → ℝ) : 0 ≤ nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w :=
  add_nonneg (NeuralNetwork.pinnLoss_nonneg hwp hwb _ _ _ _ _ _ _)
    (mul_nonneg hwic (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _))

variable {w_p w_b w_ic w_t} in
/-- `nlsFieldTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem nlsFieldTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (w : ℝ × ℝ → Fin 2 → ℝ) :
    0 ≤ nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x w :=
  add_nonneg (nlsFieldPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic w)
    (mul_nonneg hwt (NeuralNetwork.dataLoss_nonneg _ _ _))

variable {w_p w_b w_ic w_t} in
/-- `nlsPINNLoss` is nonnegative for nonnegative weights. -/
theorem nlsPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    0 ≤ nlsPINNLoss w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ :=
  nlsFieldPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic _

variable {w_p w_b w_ic w_t} in
/-- `nlsTaylorPINNLoss` is nonnegative for nonnegative weights. -/
theorem nlsTaylorPINNLoss_nonneg (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    (hwt : 0 ≤ w_t) (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    0 ≤ nlsTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ :=
  nlsFieldTaylorPINNLoss_nonneg K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

variable {w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.nlsFieldPINNLoss` on nonempty
grids. -/
theorem nlsFieldPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (w : ℝ × ℝ → Fin 2 → ℝ) :
    nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w = 0 ↔
      (∀ i, nlsRealOp w (pts_p i) = 0) ∧ (∀ j, nlsPeriodicTrace w (pts_b j) = 0) ∧
      (∀ k, w (0, pts_ic k) = nlsIC (pts_ic k)) := by
  rw [nlsFieldPINNLoss_def,
    add_eq_zero_iff_of_nonneg (NeuralNetwork.pinnLoss_nonneg hwp.le hwb.le _ _ _ _ _ _ _)
      (mul_nonneg hwic.le (NeuralNetwork.dirichletBoundaryLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwic.ne', NeuralNetwork.pinnLoss_eq_zero_iff hwp hwb,
    NeuralNetwork.dirichletBoundaryLoss_eq_zero_iff, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun _ ↦ (WithLp.toLp_injective 2).eq_iff))

variable {w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.nlsPINNLoss` on nonempty grids. -/
theorem nlsPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    nlsPINNLoss w_p w_b w_ic pts_p pts_b pts_ic Φ hΦ = 0 ↔
      (∀ i, nlsRealOp (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, nlsPeriodicTrace (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j) = 0) ∧
      (∀ k, evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = nlsIC (pts_ic k)) :=
  nlsFieldPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb hwic _

variable {w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.nlsFieldTaylorPINNLoss` on nonempty
grids. -/
theorem nlsFieldTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (w : ℝ × ℝ → Fin 2 → ℝ) :
    nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x w = 0 ↔
      (∀ i, nlsRealOp w (pts_p i) = 0) ∧ (∀ j, nlsPeriodicTrace w (pts_b j) = 0) ∧
      (∀ k, w (0, pts_ic k) = nlsIC (pts_ic k)) ∧
      (∀ p, w (taylorPointSetGrid pts_x p) = taylorPointSetObs nlsRealRHS nlsIC K pts_x p) := by
  rw [nlsFieldTaylorPINNLoss_def,
    add_eq_zero_iff_of_nonneg (nlsFieldPINNLoss_nonneg pts_p pts_b pts_ic hwp.le hwb.le hwic.le w)
      (mul_nonneg hwt.le (NeuralNetwork.dataLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hwt.ne', nlsFieldPINNLoss_eq_zero_iff pts_p pts_b pts_ic hwp hwb hwic,
    NeuralNetwork.dataLoss_eq_zero_iff, and_assoc, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun _ ↦ (WithLp.toLp_injective 2).eq_iff)))

variable {w_p w_b w_ic w_t} in
/-- Exact-zero characterization of `Papers.arxiv_2210_00518.nlsTaylorPINNLoss` on nonempty
grids. -/
theorem nlsTaylorPINNLoss_eq_zero_iff [Nonempty ι_p] [Nonempty ι_b] [Nonempty ι_ic]
    [Nonempty ι_x] (hwp : 0 < w_p) (hwb : 0 < w_b) (hwic : 0 < w_ic) (hwt : 0 < w_t)
    (Φ : NeuralNetwork.ANN) (hΦ : IsPaperPINNArch 2 Φ) :
    nlsTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x Φ hΦ = 0 ↔
      (∀ i, nlsRealOp (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_p i) = 0) ∧
      (∀ j, nlsPeriodicTrace (evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq) (pts_b j) = 0) ∧
      (∀ k, evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq (0, pts_ic k) = nlsIC (pts_ic k)) ∧
      (∀ p, evalVecPINN 2 Φ hΦ.inDim_eq hΦ.outDim_eq (taylorPointSetGrid pts_x p) =
        taylorPointSetObs nlsRealRHS nlsIC K pts_x p) :=
  nlsFieldTaylorPINNLoss_eq_zero_iff K pts_p pts_b pts_ic pts_x hwp hwb hwic hwt _

/-- Any exact solution of the NLS PDE, periodic BC, and IC achieves zero `nlsFieldPINNLoss`. -/
theorem nlsFieldPINNLoss_eq_zero_of_exact {w : ℝ × ℝ → Fin 2 → ℝ}
    (hp : ∀ i, nlsRealOp w (pts_p i) = 0) (hb : ∀ j, nlsPeriodicTrace w (pts_b j) = 0)
    (hic : ∀ k, w (0, pts_ic k) = nlsIC (pts_ic k)) :
    nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic w = 0 := by
  rw [nlsFieldPINNLoss_def, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hb,
    NeuralNetwork.dirichletBoundaryLoss_def,
    NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ fun k ↦ congrArg (WithLp.toLp 2) (hic k)]
  ring

variable {w_p w_b w_ic} in
/-- Any exact solution of the NLS PDE, periodic BC, and IC globally minimizes `nlsFieldPINNLoss`. -/
theorem isMinOn_nlsFieldPINNLoss_of_exact (hwp : 0 ≤ w_p) (hwb : 0 ≤ w_b) (hwic : 0 ≤ w_ic)
    {w : ℝ × ℝ → Fin 2 → ℝ}
    (hp : ∀ i, nlsRealOp w (pts_p i) = 0) (hb : ∀ j, nlsPeriodicTrace w (pts_b j) = 0)
    (hic : ∀ k, w (0, pts_ic k) = nlsIC (pts_ic k)) :
    IsMinOn (nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic) Set.univ w := fun v _ ↦ by
  rw [nlsFieldPINNLoss_eq_zero_of_exact w_p w_b w_ic pts_p pts_b pts_ic hp hb hic]
  exact nlsFieldPINNLoss_nonneg pts_p pts_b pts_ic hwp hwb hwic v

end NLSLosses

/-- Quantitative upper bound on `nlsFieldTaylorPINNLoss` on an exact `C^(K+2)` NLS solution. -/
theorem nlsFieldTaylorPINNLoss_exact_le {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {K : ℕ}
    {ι_p ι_b ι_ic ι_x : Type*} [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] [Fintype ι_x]
    {w_p w_b w_ic w_t B : ℝ} (hwt : 0 ≤ w_t)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ) (pts_x : ι_x → ℝ)
    {D_x : Set ℝ} {w : ℝ × ℝ → Fin 2 → ℝ}
    (hseg : ∀ i k τ, τ ∈ uIcc 0 (taylorPointSetTimes k) → (τ, pts_x i) ∈ Ω)
    (hD : ∀ x, (0, x) ∈ Ω → x ∈ D_x)
    (hsol : IsFirstOrderPDESolutionOn nlsRealRHS nlsIC 0 D_x Ω w)
    (hw : ContDiffOn ℝ (K + 2 : ℕ) w Ω)
    (hp : ∀ i, nlsRealOp w (pts_p i) = 0) (hb : ∀ j, nlsPeriodicTrace w (pts_b j) = 0)
    (hic : ∀ k, w (0, pts_ic k) = nlsIC (pts_ic k))
    (hB : ∀ i k j τ, τ ∈ uIoo 0 (taylorPointSetTimes k) →
      |iteratedDeriv (K + 1) (fun t ↦ w (t, pts_x i) j) τ| ≤ B) :
    nlsFieldTaylorPINNLoss w_p w_b w_ic w_t K pts_p pts_b pts_ic pts_x w ≤
      w_t * (2 * (B * (0.05 : ℝ) ^ (K + 1) / ((K + 1)! : ℝ)) ^ 2) := by
  have hF : ∀ i, ContDiffAt ℝ K (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
      nlsRealRHS q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (w (0, pts_x i), partialSnd w (0, pts_x i), partialSnd (partialSnd w) (0, pts_x i),
        0, pts_x i) := fun _ ↦
    (contDiff_pi.mpr fun j ↦ by
      fin_cases j
      · change ContDiff ℝ K fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
          -0.5 * q.2.2.1 1 - (q.1 0 ^ 2 + q.1 1 ^ 2) * q.1 1
        fun_prop
      · change ContDiff ℝ K fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ × ℝ ↦
          0.5 * q.2.2.1 0 + (q.1 0 ^ 2 + q.1 1 ^ 2) * q.1 0
        fun_prop).contDiffAt
  have hbound := taylorPointSetDataLoss_exact_le hΩ pts_x hseg hD hsol hw hF hB
  rw [nlsFieldTaylorPINNLoss_def,
    nlsFieldPINNLoss_eq_zero_of_exact w_p w_b w_ic pts_p pts_b pts_ic hp hb hic, zero_add]
  simpa using mul_le_mul_of_nonneg_left hbound hwt

private lemma hasDerivAt_sech (x : ℝ) :
    HasDerivAt (fun ξ ↦ (Real.cosh ξ)⁻¹) (-Real.sinh x / Real.cosh x ^ 2) x :=
  (Real.hasDerivAt_cosh x).fun_inv (Real.cosh_pos x).ne'

private lemma hasDerivAt_deriv_sech (x : ℝ) :
    HasDerivAt (deriv (fun ξ ↦ (Real.cosh ξ)⁻¹))
      ((Real.cosh x)⁻¹ - 2 * (Real.cosh x)⁻¹ ^ 3) x := by
  rw [show deriv (fun ξ ↦ (Real.cosh ξ)⁻¹) = fun ξ ↦ -Real.sinh ξ / Real.cosh ξ ^ 2 from
    funext fun ξ ↦ (hasDerivAt_sech ξ).deriv]
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  have hd := ((Real.hasDerivAt_sinh x).neg).div ((Real.hasDerivAt_cosh x).pow 2) hcne
  refine hd.congr_deriv ?_
  have hsq : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq x]
  dsimp only [Pi.pow_apply]; norm_num; field_simp [Real.cosh_pos x |>.ne']; nlinarith [hsq]

/-- First-order time derivative computed by Algorithm 1 for the Nonlinear Schrödinger system. -/
theorem nls_paperAlgDeriv_one (K : ℕ) (x : ℝ) :
    paperAlgDeriv nlsRealRHS nlsIC K 1 x 0 = 0 ∧
      paperAlgDeriv nlsRealRHS nlsIC K 1 x 1 = (Real.cosh x)⁻¹ + 6 * (Real.cosh x)⁻¹ ^ 3 := by
  have hg_cd : ContDiff ℝ 2 nlsIC := contDiff_pi.mpr fun j ↦ by
    fin_cases j
    · change ContDiff ℝ 2 fun ξ ↦ 2 / Real.cosh ξ
      exact contDiff_const.div Real.contDiff_cosh (fun ξ ↦ (Real.cosh_pos ξ).ne')
    · exact contDiff_const
  have hd1 : deriv nlsIC = fun ξ ↦ ![-2 * Real.sinh ξ / Real.cosh ξ ^ 2, 0] := funext fun ξ ↦ by
    have hd : HasDerivAt nlsIC ![-2 * Real.sinh ξ / Real.cosh ξ ^ 2, 0] ξ :=
      hasDerivAt_pi.mpr fun j ↦ by
        fin_cases j
        · simpa [nlsIC_def, div_eq_mul_inv] using
            ((hasDerivAt_sech ξ).const_mul 2).congr_deriv (by ring)
        · simpa [nlsIC_def] using hasDerivAt_const ξ (0 : ℝ)
    exact hd.deriv
  have hd2 : deriv (deriv nlsIC) x = ![2 * ((Real.cosh x)⁻¹ - 2 * (Real.cosh x)⁻¹ ^ 3), 0] := by
    rw [hd1]
    have hd : HasDerivAt (fun ξ : ℝ ↦ ![-2 * Real.sinh ξ / Real.cosh ξ ^ 2, (0 : ℝ)])
        ![2 * ((Real.cosh x)⁻¹ - 2 * (Real.cosh x)⁻¹ ^ 3), 0] x :=
      hasDerivAt_pi.mpr fun j ↦ by
        fin_cases j
        · have hsub := (hasDerivAt_deriv_sech x).const_mul 2
          rwa [show (fun ξ ↦ 2 * deriv (fun η ↦ (Real.cosh η)⁻¹) ξ) =
              fun ξ ↦ -2 * Real.sinh ξ / Real.cosh ξ ^ 2 from funext fun ξ ↦ by
            rw [(hasDerivAt_sech ξ).deriv]; ring] at hsub
        · exact hasDerivAt_const x (0 : ℝ)
    exact hd.deriv
  refine ⟨?_, ?_⟩
  · rw [← (printedAlg1Deriv_eq_paperAlgDeriv_one nlsRealRHS nlsIC K hg_cd.contDiffAt 0).2,
      printedAlg1Deriv_one, firstTimeDeriv_def, nlsRealRHS_def, hd2]; simp [nlsIC_def]
  · rw [← (printedAlg1Deriv_eq_paperAlgDeriv_one nlsRealRHS nlsIC K hg_cd.contDiffAt 1).2,
      printedAlg1Deriv_one, firstTimeDeriv_def, nlsRealRHS_def, hd2]
    simp only [Matrix.cons_val_one, nlsIC_def, Matrix.cons_val_zero]; ring

/-- Standing-wave witness `h(t, x) = exp(i t)`: solves the complex NLS equation
`nlsComplexResidual h p = 0` everywhere, hence also solves the real NLS system on `ℝ × ℝ`. -/
theorem nlsStandingWave_solves_complexResidual (p : ℝ × ℝ) :
    let h : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (q.1 : ℂ))
    nlsComplexResidual h p = 0 ∧ nlsRealOp (fun q ↦ ![(h q).re, (h q).im]) p = 0 := by
  intro h
  have hfun : h = fun q : ℝ × ℝ ↦ Complex.ofReal (Real.cos q.1) +
      Complex.ofReal (Real.sin q.1) * Complex.I := funext fun q ↦ by
    dsimp only [h]; rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]
  have hh : ContDiff ℝ 2 h := by
    rw [hfun]
    exact ((Complex.ofRealCLM.contDiff (n := 2)).comp (Real.contDiff_cos.comp contDiff_fst)).add
      (((Complex.ofRealCLM.contDiff (n := 2)).comp (Real.contDiff_sin.comp contDiff_fst)).mul
        contDiff_const)
  have hfst : partialFst h p = Complex.I * h p := by
    rw [partialFst_def]
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I p.1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := p.1)).const_mul Complex.I
    exact (by simpa [mul_comm] using h1.cexp :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) (Complex.I * h p) p.1).deriv
  have hsnd : partialSnd h = 0 := by ext q; simp [partialSnd_def, h]
  have hnorm : Complex.normSq (h p) = 1 := by
    rw [congrFun hfun p, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]
  have hres : nlsComplexResidual h p = 0 := by
    rw [nlsComplexResidual_def, hfst, hsnd, show partialSnd (0 : ℝ × ℝ → ℂ) p = 0 from
        partialSnd_const (0 : ℂ) p, mul_zero, add_zero, hnorm, Complex.ofReal_one, one_mul,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_add_cancel]
  exact ⟨hres, (nlsComplexResidual_eq_zero_iff_realSystem isOpen_univ hh.contDiffOn
    (mem_univ p)).mp hres⟩

/-- Non-vacuity witness for `nlsFieldPINNLoss`: the zero field solves the PDE and periodic
boundary trace identically, yet has strictly positive `nlsFieldPINNLoss` when `0` is sampled as
an initial point (`2 sech 0 = 2 ≠ 0`). -/
theorem nlsFieldPINNLoss_zero_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 0) :
    0 < nlsFieldPINNLoss w_p w_b w_ic pts_p pts_b pts_ic 0 := by
  obtain ⟨k₀, hk₀⟩ := hk
  have hp : ∀ i, nlsRealOp 0 (pts_p i) = 0 := fun i ↦ by
    rw [nlsRealOp_def]; ext j
    have hsnd0 : partialSnd (0 : ℝ × ℝ → Fin 2 → ℝ) = 0 := funext fun _ ↦ partialSnd_const _ _
    have hfst0 : partialFst (0 : ℝ × ℝ → Fin 2 → ℝ) (pts_p i) = 0 := partialFst_const _ _
    rw [hfst0, hsnd0, hsnd0]; fin_cases j <;> simp [nlsRealRHS_def]
  have hb : ∀ j, nlsPeriodicTrace 0 (pts_b j) = 0 := fun j ↦ by
    rw [nlsPeriodicTrace_def]; ext r
    have hsnd0 : partialSnd (0 : ℝ × ℝ → Fin 2 → ℝ) = 0 := funext fun _ ↦ partialSnd_const _ _
    rw [hsnd0]; fin_cases r <;> simp
  have hz : NeuralNetwork.pinnLoss w_p w_b nlsRealOp 0 (fun v p ↦ nlsPeriodicTrace v p.1) 0
      pts_p (fun j ↦ (pts_b j, 0)) 0 = 0 := by
    rw [NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_eq_zero_of_exact _ _ _ hp,
      NeuralNetwork.boundaryLoss_eq_zero_of_exact _ _ _ hb]; ring
  rw [nlsFieldPINNLoss_def, hz, zero_add]
  exact mul_dirichletLoss_pos hwic (fun x ↦ WithLp.toLp 2 (nlsIC x)) pts_ic
    (fun _ ↦ WithLp.toLp 2 (0 : Fin 2 → ℝ)) (k₀ := k₀) (by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [hk₀] at h0; simp [nlsIC_def] at h0)

/-- Non-vacuity witness on a 2-output `[2, 64, 64, 64, 64, 64, 2]` ANN: `zeroPaperPINN 2`
solves the PDE and periodic boundary trace identically, yet has strictly positive `nlsPINNLoss`
when `0` is sampled as an initial point (`2 sech 0 = 2 ≠ 0`). -/
theorem nlsPINNLoss_zeroPaperPINN_pos {ι_p ι_b ι_ic : Type*}
    [Fintype ι_p] [Fintype ι_b] [Fintype ι_ic] (w_p w_b : ℝ) {w_ic : ℝ} (hwic : 0 < w_ic)
    (pts_p : ι_p → ℝ × ℝ) (pts_b : ι_b → ℝ) (pts_ic : ι_ic → ℝ)
    (hk : ∃ k : ι_ic, pts_ic k = 0) :
    0 < nlsPINNLoss w_p w_b w_ic pts_p pts_b pts_ic (zeroPaperPINN 2)
      (isPaperPINNArch_zeroPaperPINN 2) := by
  rw [nlsPINNLoss_def, evalVecPINN_zeroPaperPINN]
  exact nlsFieldPINNLoss_zero_pos w_p w_b hwic pts_p pts_b pts_ic hk

end NonlinearSchrodinger

end Papers.arxiv_2210_00518
