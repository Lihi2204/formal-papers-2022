module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Melchers, Daan Crommelin, Barry Koren,
   Vlado Menkovski, Benjamin Sanderse, "Comparison of neural closure models for discretised
   PDEs", arXiv:2210.14675 (v1), https://arxiv.org/abs/2210.14675, DOI:
   https://doi.org/10.1016/j.camwa.2023.04.030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2210_14675.NeuralClosureModels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Pseudospectral Kuramoto-Sivashinsky Systems & Intended-Domain Synthesis

This module formalizes the pseudospectral Kuramoto-Sivashinsky formulation on Mathlib's canonical
discrete Fourier transform (`ZMod.dft`) and establishes non-degenerate intended-domain joint
hypothesis witnesses for the continuous- and discrete-time error bounds and valid prediction time
(VPT) criteria on $\mathbb{R}^{64}$ and $\mathbb{R}^{128}$ from Sections 4.2.3 and B.2 of Melchers,
Crommelin, Koren, Menkovski, and Sanderse, *Comparison of neural closure models for discretised
PDEs* (`arXiv:2210.14675v1`), under standard Lean axioms:

1. **Spectral wavenumber diagonal and linear symbol**: the diagonal matrix entries $\lambda_k$
   (with Nyquist mode $\lambda_{N_x/2} = 0$ and odd symmetry $\lambda_{N_x - k} = -\lambda_k$) and
   the stiff linear operator symbol $\lambda_k^2 - \lambda_k^4$ (positive anti-diffusive growth for
   $0 < |\lambda_k| < 1$ and negative hyper-diffusive damping for $|\lambda_k| > 1$).
2. **Pseudospectral Kuramoto-Sivashinsky ODEs via `ZMod.dft`** (Equations (12) and (18)):
   the spectral ODE right-hand sides without and with a physical-space neural closure term
   conjugated by `ZMod.dft.symm` and `ZMod.dft`, mean-mode conservation derived directly from
   `ZMod.dft_apply_zero` and `sum_largeCNNClosure_eq_zero`, exact conjugation on real physical
   fields, and preservation of Hermitian conjugate symmetry.
3. **Non-degenerate intended-domain synthesis on $\mathbb{R}^{64}$ and $\mathbb{R}^{128}$**:
   explicit non-zero, globally Lipschitz `SmallCNN` (57-parameter) and `LargeCNN` (533-parameter)
   configurations coupled with non-zero linear Burgers viscous diffusion and Kuramoto-Sivashinsky
   anti-diffusion/hyper-diffusion operators, jointly witnessing Theorems 3.1 and 3.2 and
   `validPredictionTime` bounds on distinct, non-zero trajectories in `EuclideanSpace ℝ (Fin 64)`
   and `EuclideanSpace ℝ (Fin 128)`.

## Main declarations

* `Papers.arxiv_2210_14675.ksWavenumber`, `Papers.arxiv_2210_14675.ksWavenumber_symm`,
  `Papers.arxiv_2210_14675.ksLinearSymbol`.
* `Papers.arxiv_2210_14675.ksPseudospectralRHS`,
  `Papers.arxiv_2210_14675.ksPseudospectralRHS_zero_mode`,
  `Papers.arxiv_2210_14675.ksPseudospectralRHS_conj_symm`,
  `Papers.arxiv_2210_14675.ksPseudospectralClosureRHS`,
  `Papers.arxiv_2210_14675.ksPseudospectralClosureRHS_conj_symm`,
  `Papers.arxiv_2210_14675.ksPseudospectralClosureRHS_largeCNN_zero_mode`.
* `Papers.arxiv_2210_14675.activeSmallCNN`, `Papers.arxiv_2210_14675.activeLargeCNN`,
  `Papers.arxiv_2210_14675.burgers64_continuous_bound_and_vpt_nonvacuous`,
  `Papers.arxiv_2210_14675.burgers64_discrete_bound_and_vpt_nonvacuous`,
  `Papers.arxiv_2210_14675.ks128_continuous_bound_and_vpt_nonvacuous`,
  `Papers.arxiv_2210_14675.ks128_discrete_bound_and_vpt_nonvacuous`.

## Source correspondence

* `6-appendix.tex`, Section B.2, lines 289–330, Equation (18).
* `4-numerical-experiments.tex`, Section 4.2.3,
  lines 271–286, Equation (12).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2210_14675

/-! ### Section 1: Spectral Wavenumber Diagonal $\Lambda$ & Linear Symbol $\lambda^2 - \lambda^4$ -/

/-- The $k$-th diagonal wavenumber entry $\lambda_k$ of the spectral differentiation matrix
$\mathbf{\Lambda} = \mathrm{diag}(\lambda_0, \dots, \lambda_{N_x - 1})$ on a periodic domain of
length $L$. -/
noncomputable def ksWavenumber (N_x : ℕ) (L : ℝ) (k : ℕ) : ℝ :=
  if 2 * k < N_x then (2 * Real.pi * (k : ℝ)) / L
  else if 2 * k = N_x then 0 else (2 * Real.pi / L) * ((k : ℝ) - (N_x : ℝ))

theorem ksWavenumber_def (N_x : ℕ) (L : ℝ) (k : ℕ) :
    ksWavenumber N_x L k =
      if 2 * k < N_x then (2 * Real.pi * (k : ℝ)) / L
      else if 2 * k = N_x then 0 else (2 * Real.pi / L) * ((k : ℝ) - (N_x : ℝ)) := by rfl

/-- In the low-frequency regime $2k < N_x$, the wavenumber equals $\frac{2\pi k}{L}$. -/
theorem ksWavenumber_of_two_mul_lt {N_x k : ℕ} (h : 2 * k < N_x) (L : ℝ) :
    ksWavenumber N_x L k = (2 * Real.pi * (k : ℝ)) / L := by simp [ksWavenumber, h]

/-- At the Nyquist condition $2k = N_x$, the wavenumber entry is set to zero. -/
theorem ksWavenumber_of_two_mul_eq {N_x k : ℕ} (h : 2 * k = N_x) (L : ℝ) :
    ksWavenumber N_x L k = 0 := by simp [ksWavenumber, h]

/-- In the negative-frequency aliased regime $2k > N_x$, the wavenumber equals
$\frac{2\pi}{L}(k - N_x)$. -/
theorem ksWavenumber_of_gt {N_x k : ℕ} (h : N_x < 2 * k) (L : ℝ) :
    ksWavenumber N_x L k = (2 * Real.pi / L) * ((k : ℝ) - (N_x : ℝ)) := by
  have hnot_lt : ¬ (2 * k < N_x) := by omega
  have hnot_eq : ¬ (2 * k = N_x) := by omega
  simp [ksWavenumber, hnot_lt, hnot_eq]

/-- For $N_x > 0$, the zero-th wavenumber (mean mode $k = 0$) is zero. -/
@[simp] theorem ksWavenumber_zero {N_x : ℕ} (hNx : 0 < N_x) (L : ℝ) :
    ksWavenumber N_x L 0 = 0 := by
  have h : 2 * 0 < N_x := by omega
  rw [ksWavenumber_of_two_mul_lt h]; simp

/-- At the Nyquist mode $k = m$ of an even grid $N_x = 2m$, the wavenumber $\lambda_m$ vanishes. -/
@[simp] theorem ksWavenumber_nyquist (m : ℕ) (L : ℝ) :
    ksWavenumber (2 * m) L m = 0 := ksWavenumber_of_two_mul_eq rfl L

/-- Positive low-frequency wavenumbers ($0 < k$, $2k < N_x$, $L > 0$) are strictly positive. -/
theorem ksWavenumber_pos_of_two_mul_lt {N_x k : ℕ} {L : ℝ}
    (hk0 : 0 < k) (hk : 2 * k < N_x) (hL : 0 < L) : 0 < ksWavenumber N_x L k := by
  rw [ksWavenumber_of_two_mul_lt hk]
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  positivity

/-- High-frequency aliased wavenumbers ($N_x < 2k$, $k < N_x$, $L > 0$) are strictly negative. -/
theorem ksWavenumber_neg_of_gt {N_x k : ℕ} {L : ℝ}
    (hgt : N_x < 2 * k) (hk : k < N_x) (hL : 0 < L) : ksWavenumber N_x L k < 0 := by
  rw [ksWavenumber_of_gt hgt]
  have hsub : (k : ℝ) - (N_x : ℝ) < 0 := sub_neg.mpr (Nat.cast_lt.mpr hk)
  have hcoeff : 0 < 2 * Real.pi / L := by positivity
  exact mul_neg_of_pos_of_neg hcoeff hsub

/-- Conjugate odd symmetry of the spectral wavenumber entries: for every $k < N_x$,
$\lambda_{N_x - k} = -\lambda_k$. -/
theorem ksWavenumber_symm (N_x k : ℕ) (L : ℝ) (hk : k < N_x) :
    ksWavenumber N_x L (N_x - k) = -ksWavenumber N_x L k := by
  rcases lt_trichotomy (2 * k) N_x with hlt | heq | hgt
  · have h_high : N_x < 2 * (N_x - k) := by omega
    rw [ksWavenumber_of_gt h_high, ksWavenumber_of_two_mul_lt hlt, Nat.cast_sub (le_of_lt hk)]; ring
  · have h_eq : 2 * (N_x - k) = N_x := by omega
    rw [ksWavenumber_of_two_mul_eq h_eq, ksWavenumber_of_two_mul_eq heq, neg_zero]
  · have h_low : 2 * (N_x - k) < N_x := by omega
    rw [ksWavenumber_of_two_mul_lt h_low, ksWavenumber_of_gt hgt, Nat.cast_sub (le_of_lt hk)]; ring

/-- Odd symmetry of `ksWavenumber` indexed by `k : ZMod N_x`:
$\lambda_{(-k).\mathrm{val}} = -\lambda_{k.\mathrm{val}}$. -/
theorem ksWavenumber_neg_zmod {N_x : ℕ} [NeZero N_x] (L : ℝ) (k : ZMod N_x) :
    ksWavenumber N_x L (-k).val = -ksWavenumber N_x L k.val := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [ksWavenumber_zero (Nat.pos_of_ne_zero (NeZero.ne N_x))]
  · have hval : (-k).val = N_x - k.val := by
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h ↦ hk0 ((ZMod.val_eq_zero k).mp h))
      have hk_lt : k.val < N_x := ZMod.val_lt k
      have hneg : (-k) = ((N_x - k.val : ℕ) : ZMod N_x) := by
        rw [Nat.cast_sub hk_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    exact ksWavenumber_symm N_x k.val L (ZMod.val_lt k)

/-- The diagonal symbol $\lambda^2 - \lambda^4$ of the linear stiff differential operator
$-\partial_x^2 - \partial_x^4$ in the pseudospectral Kuramoto-Sivashinsky equation. -/
def ksLinearSymbol (lam : ℝ) : ℝ := lam ^ 2 - lam ^ 4

theorem ksLinearSymbol_def (lam : ℝ) : ksLinearSymbol lam = lam ^ 2 - lam ^ 4 := by rfl

theorem ksLinearSymbol_factored (lam : ℝ) :
    ksLinearSymbol lam = lam ^ 2 * (1 - lam ^ 2) := by unfold ksLinearSymbol; ring

@[simp, grind =] theorem ksLinearSymbol_zero : ksLinearSymbol 0 = 0 := by simp [ksLinearSymbol]

@[simp, grind =] theorem ksLinearSymbol_neg (lam : ℝ) :
    ksLinearSymbol (-lam) = ksLinearSymbol lam := by unfold ksLinearSymbol; ring

@[simp] theorem ksLinearSymbol_one : ksLinearSymbol 1 = 0 := by unfold ksLinearSymbol; ring

theorem ksLinearSymbol_neg_one : ksLinearSymbol (-1) = 0 := by unfold ksLinearSymbol; ring

/-- Anti-diffusive instability at low non-zero wavenumbers ($0 < |\lambda| < 1$):
$\lambda^2 - \lambda^4 > 0$. -/
theorem ksLinearSymbol_pos_of_abs_lt_one {lam : ℝ} (h0 : lam ≠ 0) (h1 : |lam| < 1) :
    0 < ksLinearSymbol lam := by
  rw [ksLinearSymbol_factored]
  exact mul_pos (sq_pos_of_ne_zero h0) (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one lam).mpr h1))

/-- Hyper-diffusive damping at high wavenumbers ($|\lambda| > 1$): $\lambda^2 - \lambda^4 < 0$. -/
theorem ksLinearSymbol_neg_of_one_lt_abs {lam : ℝ} (h1 : 1 < |lam|) :
    ksLinearSymbol lam < 0 := by
  rw [ksLinearSymbol_factored]
  have habs_pos : 0 < |lam| := lt_trans zero_lt_one h1
  have hsq_pos : 0 < lam ^ 2 := sq_pos_of_ne_zero (abs_pos.mp habs_pos)
  have hsq_gt : 1 < lam ^ 2 := by
    have h2 : (1 : ℝ) ^ 2 < |lam| ^ 2 := pow_lt_pow_left₀ h1 zero_le_one (by decide)
    simpa [sq_abs] using h2
  exact mul_neg_of_pos_of_neg hsq_pos (sub_neg.mpr hsq_gt)

/-- Conjugate Fourier modes $k$ and $N_x - k$ experience identical linear growth/damping rates. -/
theorem ksLinearSymbol_symm (N_x k : ℕ) (L : ℝ) (hk : k < N_x) :
    ksLinearSymbol (ksWavenumber N_x L (N_x - k)) = ksLinearSymbol (ksWavenumber N_x L k) := by
  rw [ksWavenumber_symm N_x k L hk, ksLinearSymbol_neg]

/-! ### Section 2: Pseudospectral Kuramoto-Sivashinsky ODEs via `ZMod.dft` -/

/-- Right-hand side of the pseudospectral Kuramoto-Sivashinsky ODE without closure (Equation (18)):
$$\frac{\mathrm{d}\hat{\mathbf{u}}}{\mathrm{d}t}
  = (\mathbf{\Lambda}^2 - \mathbf{\Lambda}^4)\hat{\mathbf{u}}
    - \frac{\mathrm{i}}{2}\mathbf{\Lambda}\mathcal{F}\!\left((\mathcal{F}^{-1}\hat{\mathbf{u}})^2
    \right),$$
defined directly on Mathlib's canonical discrete Fourier transform `ZMod.dft` and its inverse
`ZMod.dft.symm`. -/
noncomputable def ksPseudospectralRHS {N_x : ℕ} [NeZero N_x] (L : ℝ)
    (u_hat : ZMod N_x → ℂ) (k : ZMod N_x) : ℂ :=
  ((ksLinearSymbol (ksWavenumber N_x L k.val) : ℂ) * u_hat k) -
    (Complex.I / 2) * (ksWavenumber N_x L k.val : ℂ) *
      ZMod.dft (fun j ↦ (ZMod.dft.symm u_hat j) ^ 2) k

theorem ksPseudospectralRHS_def {N_x : ℕ} [NeZero N_x] (L : ℝ)
    (u_hat : ZMod N_x → ℂ) (k : ZMod N_x) :
    ksPseudospectralRHS L u_hat k =
      ((ksLinearSymbol (ksWavenumber N_x L k.val) : ℂ) * u_hat k) -
        (Complex.I / 2) * (ksWavenumber N_x L k.val : ℂ) *
          ZMod.dft (fun j ↦ (ZMod.dft.symm u_hat j) ^ 2) k := by rfl

@[simp, grind =] theorem ksPseudospectralRHS_apply {N_x : ℕ} [NeZero N_x] (L : ℝ)
    (u_hat : ZMod N_x → ℂ) (k : ZMod N_x) :
    ksPseudospectralRHS L u_hat k =
      (((ksWavenumber N_x L k.val : ℂ) ^ 2 - (ksWavenumber N_x L k.val : ℂ) ^ 4) * u_hat k) -
        (Complex.I / 2) * (ksWavenumber N_x L k.val : ℂ) *
          ZMod.dft (fun j ↦ (ZMod.dft.symm u_hat j) ^ 2) k := by
  simp [ksPseudospectralRHS, ksLinearSymbol]

/-- Spectral conservation of the spatial mean ($k = 0$ mode) under `ksPseudospectralRHS`. -/
theorem ksPseudospectralRHS_zero_mode {N_x : ℕ} [NeZero N_x] (L : ℝ) (u_hat : ZMod N_x → ℂ) :
    ksPseudospectralRHS L u_hat 0 = 0 := by
  have hNx : 0 < N_x := Nat.pos_of_ne_zero (NeZero.ne N_x)
  simp [ksPseudospectralRHS_apply, ZMod.val_zero, ksWavenumber_zero hNx]

/-- Right-hand side of the pseudospectral Kuramoto-Sivashinsky ODE with a physical-space neural
closure term $\mathrm{NN}(\cdot; \vartheta)$ conjugated by `ZMod.dft.symm` and `ZMod.dft`
(Equation (12)). -/
noncomputable def ksPseudospectralClosureRHS {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u_hat : ZMod N_x → ℂ) (ϑ : Θ) (k : ZMod N_x) : ℂ :=
  ksPseudospectralRHS L u_hat k +
    ZMod.dft (fun j ↦ (nn (fun m ↦ (ZMod.dft.symm u_hat m).re) ϑ j : ℂ)) k

theorem ksPseudospectralClosureRHS_def {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u_hat : ZMod N_x → ℂ) (ϑ : Θ) (k : ZMod N_x) :
    ksPseudospectralClosureRHS L nn u_hat ϑ k =
      ksPseudospectralRHS L u_hat k +
        ZMod.dft (fun j ↦ (nn (fun m ↦ (ZMod.dft.symm u_hat m).re) ϑ j : ℂ)) k := by rfl

@[simp, grind =] theorem ksPseudospectralClosureRHS_apply {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (L : ℝ) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ))
    (u_hat : ZMod N_x → ℂ) (ϑ : Θ) (k : ZMod N_x) :
    ksPseudospectralClosureRHS L nn u_hat ϑ k =
      ksPseudospectralRHS L u_hat k +
        ZMod.dft (fun j ↦ (nn (fun m ↦ (ZMod.dft.symm u_hat m).re) ϑ j : ℂ)) k := by rfl

/-- The pseudospectral Kuramoto-Sivashinsky closure ODE is an instance of `closureModelRHS` on
$\mathbb{C}^{\mathbb{Z}/N_x\mathbb{Z}}$. -/
theorem ksPseudospectralClosureRHS_eq_closureModelRHS {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u_hat : ZMod N_x → ℂ) (ϑ : Θ) :
    ksPseudospectralClosureRHS L nn u_hat ϑ =
      closureModelRHS (ksPseudospectralRHS L)
        (fun w θ ↦ ZMod.dft (fun j ↦ (nn (fun m ↦ (ZMod.dft.symm w m).re) θ j : ℂ))) u_hat ϑ := by
  ext k; simp [ksPseudospectralClosureRHS]

/-- When the physical-space neural closure vanishes ($\mathrm{NN} \equiv 0$), the pseudospectral
closure ODE reduces unconditionally to `ksPseudospectralRHS` since `ZMod.dft 0 = 0`. -/
theorem ksPseudospectralClosureRHS_zero_nn {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (u_hat : ZMod N_x → ℂ) (ϑ : Θ) :
    ksPseudospectralClosureRHS L (fun (_ : ZMod N_x → ℝ) (_ : Θ) ↦ (0 : ZMod N_x → ℝ)) u_hat ϑ =
      ksPseudospectralRHS L u_hat := by
  ext k
  rw [ksPseudospectralClosureRHS_apply]
  have hzero : (fun (_ : ZMod N_x) ↦ ((0 : ℝ) : ℂ)) = (0 : ZMod N_x → ℂ) := by ext; simp
  change ksPseudospectralRHS L u_hat k + ZMod.dft (fun _ ↦ ((0 : ℝ) : ℂ)) k =
    ksPseudospectralRHS L u_hat k
  rw [hzero, map_zero, Pi.zero_apply, add_zero]

/-- On the discrete Fourier transform $\hat{\mathbf{u}} = \mathcal{F}\mathbf{u}$ of a real
physical-space grid vector $\mathbf{u} : \mathbb{Z}/N_x\mathbb{Z} \to \mathbb{R}$, the inverse
transform recovers $\mathbf{u}$ exactly, so the closure term evaluates directly to
$\mathcal{F}(\mathrm{NN}(\mathbf{u}; \vartheta))$. -/
theorem ksPseudospectralClosureRHS_of_real {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : Θ) (k : ZMod N_x) :
    ksPseudospectralClosureRHS L nn (ZMod.dft (fun j ↦ (u j : ℂ))) ϑ k =
      ksPseudospectralRHS L (ZMod.dft (fun j ↦ (u j : ℂ))) k +
        ZMod.dft (fun j ↦ (nn u ϑ j : ℂ)) k := by
  have hre : (fun m ↦ (ZMod.dft.symm (ZMod.dft (fun j ↦ (u j : ℂ))) m).re) = u := by
    ext m; simp
  rw [ksPseudospectralClosureRHS_apply, hre]

/-- Any physical-space closure operator conserving discrete momentum
($\sum_j \mathrm{NN}(\mathbf{v}; \vartheta)_j = 0$) automatically conserves the $k = 0$ spectral
mean mode of `ksPseudospectralClosureRHS` via `ZMod.dft_apply_zero`. -/
theorem ksPseudospectralClosureRHS_zero_mode_of_sum_zero {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (L : ℝ) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u_hat : ZMod N_x → ℂ) (ϑ : Θ)
    (hsum : ∀ v : ZMod N_x → ℝ, ∑ j : ZMod N_x, nn v ϑ j = 0) :
    ksPseudospectralClosureRHS L nn u_hat ϑ 0 = 0 := by
  rw [ksPseudospectralClosureRHS_apply, ksPseudospectralRHS_zero_mode, zero_add,
    ZMod.dft_apply_zero, ← Complex.ofReal_sum, hsum, Complex.ofReal_zero]

/-- Unconditional spectral mean-mode conservation for the pseudospectral Kuramoto-Sivashinsky
closure system equipped with the 533-parameter `largeCNNClosure`. -/
theorem ksPseudospectralClosureRHS_largeCNN_zero_mode {N_x : ℕ} [NeZero N_x]
    (L : ℝ) (u_hat : ZMod N_x → ℂ) (ϑ : LargeCNN) :
    ksPseudospectralClosureRHS L largeCNNClosure u_hat ϑ 0 = 0 :=
  ksPseudospectralClosureRHS_zero_mode_of_sum_zero L largeCNNClosure u_hat ϑ
    (fun v ↦ sum_largeCNNClosure_eq_zero v ϑ)

private lemma dft_ofReal_neg {N_x : ℕ} [NeZero N_x] (v : ZMod N_x → ℝ) (k : ZMod N_x) :
    ZMod.dft (fun j ↦ (v j : ℂ)) (-k) = star (ZMod.dft (fun j ↦ (v j : ℂ)) k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hchar : (ZMod.stdAddChar (-(j * -k)) : ℂ) = star (ZMod.stdAddChar (-(j * k)) : ℂ) := by
    have hmul : -(j * -k) = -(-(j * k)) := by ring
    rw [hmul, AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv,
      Circle.coe_inv_eq_conj, Complex.star_def]
  simp only [smul_eq_mul, star_mul']
  rw [hchar, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]

/-- Hermitian conjugate symmetry of `ksPseudospectralRHS` on real physical-space signals:
if $\hat{\mathbf{u}} = \mathcal{F}\mathbf{u}$ for a real vector $\mathbf{u}$, then the spectral
right-hand side satisfies $\mathrm{RHS}(\hat{\mathbf{u}})_{-k} =
\overline{\mathrm{RHS}(\hat{\mathbf{u}})_k}$, preserving reality of the physical-space solution. -/
theorem ksPseudospectralRHS_conj_symm {N_x : ℕ} [NeZero N_x] (L : ℝ) (u : ZMod N_x → ℝ)
    (k : ZMod N_x) :
    ksPseudospectralRHS L (ZMod.dft (fun j ↦ (u j : ℂ))) (-k) =
      star (ksPseudospectralRHS L (ZMod.dft (fun j ↦ (u j : ℂ))) k) := by
  have hsq : (fun j ↦ (ZMod.dft.symm (ZMod.dft (fun m ↦ (u m : ℂ))) j) ^ 2) =
      fun j ↦ (((u j) ^ 2 : ℝ) : ℂ) := by
    ext j; simp
  simp only [ksPseudospectralRHS_def, hsq, ksWavenumber_neg_zmod, ksLinearSymbol_neg,
    dft_ofReal_neg, map_sub, map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- Hermitian conjugate symmetry of `ksPseudospectralClosureRHS` on real physical-space signals:
for any real-valued physical-space closure $\mathrm{NN}(\cdot; \vartheta)$ and real state
$\mathbf{u}$, the closed pseudospectral right-hand side preserves conjugate symmetry
$\mathrm{RHS}_{\mathrm{cl}}(\mathcal{F}\mathbf{u}; \vartheta)_{-k} =
\overline{\mathrm{RHS}_{\mathrm{cl}}(\mathcal{F}\mathbf{u}; \vartheta)_k}$. -/
theorem ksPseudospectralClosureRHS_conj_symm {N_x : ℕ} [NeZero N_x] {Θ : Type*} (L : ℝ)
    (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : Θ) (k : ZMod N_x) :
    ksPseudospectralClosureRHS L nn (ZMod.dft (fun j ↦ (u j : ℂ))) ϑ (-k) =
      star (ksPseudospectralClosureRHS L nn (ZMod.dft (fun j ↦ (u j : ℂ))) ϑ k) := by
  rw [ksPseudospectralClosureRHS_of_real, ksPseudospectralClosureRHS_of_real,
    ksPseudospectralRHS_conj_symm, dft_ofReal_neg, star_add]

/-! ### Section 3: Non-Degenerate Synthesis on $\mathbb{R}^{64}$ & $\mathbb{R}^{128}$ -/

private lemma abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hderiv : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
    intro t
    have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hq := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh_ne
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      have := Real.cosh_sq_sub_sinh_sq t; linarith
    have heq : Real.sinh / Real.cosh = Real.tanh := by
      ext s; exact (Real.tanh_eq_sinh_div_cosh s).symm
    rw [heq, hnum] at hq
    exact hq
  have hbound : ∀ t ∈ Set.univ, ‖(1 : ℝ) / Real.cosh t ^ 2‖ ≤ 1 := by
    intro t _
    have h1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    have hsq : 1 ≤ Real.cosh t ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ hsq (by positivity)
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma abs_tanh_iter_sub_le (n : ℕ) (x y : ℝ) :
    |Real.tanh^[n] x - Real.tanh^[n] y| ≤ |x - y| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (abs_tanh_sub_tanh_le _ _) ih

private lemma norm_zmodToEuclidean_periodicShift {N_x : ℕ} [NeZero N_x] (s : ZMod N_x)
    (v : ZMod N_x → ℝ) :
    ‖zmodToEuclidean (periodicShift s v)‖ = ‖zmodToEuclidean v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have hconv : ∀ w : ZMod N_x → ℝ,
      ∑ i : Fin N_x, ‖zmodToEuclidean w i‖ ^ 2 = ∑ j : ZMod N_x, ‖w j‖ ^ 2 := by
    cases N_x with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      intro w
      simp only [zmodToEuclidean_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcast : ((i.val : ZMod (n + 1)) : ZMod (n + 1)) = (i : ZMod (n + 1)) :=
        Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      rw [hcast]
  rw [hconv, hconv]
  simp_rw [periodicShift_apply]
  exact Equiv.sum_comp (Equiv.addRight s) (fun j ↦ ‖v j‖ ^ 2)

private lemma norm_zmodToEuclidean_fwdDiff_le {N_x : ℕ} [NeZero N_x] (v : ZMod N_x → ℝ) :
    ‖zmodToEuclidean (fwdDiff v)‖ ≤ 2 * ‖zmodToEuclidean v‖ := by
  have hdecomp : zmodToEuclidean (fwdDiff v) =
      zmodToEuclidean (periodicShift 1 v) - zmodToEuclidean v := by
    refine PiLp.ext fun i ↦ ?_; simp [fwdDiff_apply, periodicShift_apply]
  rw [hdecomp]
  calc ‖zmodToEuclidean (periodicShift 1 v) - zmodToEuclidean v‖
    _ ≤ ‖zmodToEuclidean (periodicShift 1 v)‖ + ‖zmodToEuclidean v‖ := norm_sub_le _ _
    _ = ‖zmodToEuclidean v‖ + ‖zmodToEuclidean v‖ := by
        rw [norm_zmodToEuclidean_periodicShift]
    _ = 2 * ‖zmodToEuclidean v‖ := by ring

private lemma norm_zmodToEuclidean_stencilDiff2_le {N_x : ℕ} [NeZero N_x] (v : ZMod N_x → ℝ) :
    ‖zmodToEuclidean (stencilDiff2 v)‖ ≤ 4 * ‖zmodToEuclidean v‖ := by
  have hdecomp : zmodToEuclidean (stencilDiff2 v) =
      zmodToEuclidean (periodicShift (-1) v) - (2 : ℝ) • zmodToEuclidean v +
        zmodToEuclidean (periodicShift 1 v) := by
    refine PiLp.ext fun i ↦ ?_
    simp only [zmodToEuclidean_apply, stencilDiff2_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, periodicShift_apply, smul_eq_mul]
    have hm : (i.val : ZMod N_x) + (-1) = (i.val : ZMod N_x) - 1 := by ring
    rw [hm]
  rw [hdecomp]
  calc ‖zmodToEuclidean (periodicShift (-1) v) - (2 : ℝ) • zmodToEuclidean v +
          zmodToEuclidean (periodicShift 1 v)‖
    _ ≤ ‖zmodToEuclidean (periodicShift (-1) v) - (2 : ℝ) • zmodToEuclidean v‖ +
          ‖zmodToEuclidean (periodicShift 1 v)‖ := norm_add_le _ _
    _ ≤ (‖zmodToEuclidean (periodicShift (-1) v)‖ + ‖(2 : ℝ) • zmodToEuclidean v‖) +
          ‖zmodToEuclidean (periodicShift 1 v)‖ := by gcongr; exact norm_sub_le _ _
    _ = (‖zmodToEuclidean v‖ + 2 * ‖zmodToEuclidean v‖) + ‖zmodToEuclidean v‖ := by
        rw [norm_zmodToEuclidean_periodicShift, norm_zmodToEuclidean_periodicShift,
          norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 4 * ‖zmodToEuclidean v‖ := by ring

private lemma norm_zmodToEuclidean_stencilDiff4_le {N_x : ℕ} [NeZero N_x] (v : ZMod N_x → ℝ) :
    ‖zmodToEuclidean (stencilDiff4 v)‖ ≤ 16 * ‖zmodToEuclidean v‖ := by
  have heq : stencilDiff4 v = stencilDiff2 (stencilDiff2 v) :=
    funext (stencilDiff4_eq_stencilDiff2_comp v)
  rw [heq]
  calc ‖zmodToEuclidean (stencilDiff2 (stencilDiff2 v))‖
    _ ≤ 4 * ‖zmodToEuclidean (stencilDiff2 v)‖ := norm_zmodToEuclidean_stencilDiff2_le _
    _ ≤ 4 * (4 * ‖zmodToEuclidean v‖) :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_stencilDiff2_le v) (by norm_num)
    _ = 16 * ‖zmodToEuclidean v‖ := by ring

private lemma norm_zmodToEuclidean_comp_sub_le {N_x : ℕ} [NeZero N_x]
    {φ : ℝ → ℝ} (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|)
    (u v : EuclideanSpace ℝ (Fin N_x)) :
    ‖zmodToEuclidean (fun i ↦ φ (euclideanToZMod u i)) -
      zmodToEuclidean (fun i ↦ φ (euclideanToZMod v i))‖ ≤ ‖u - v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : (⟨(i.val : ZMod N_x).val, ZMod.val_lt _⟩ : Fin N_x) = i :=
    Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  simp only [PiLp.sub_apply, zmodToEuclidean_apply, euclideanToZMod_apply, hi, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hφ (u i) (v i)) 2

private lemma euclideanSingle_apply {N_x : ℕ} (i j : Fin N_x) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Center-tap 1D convolutional layer placing scalar weight `a` at the central stencil tap `W / 2`
mapping input channel `0` to output channel `0`, with scalar bias `b` on output channel `0`. -/
def centerTapConv1D (C_in C_out W : ℕ) (a b : ℝ) :
    NeuralNetwork.Conv1DLayer C_in C_out W where
  kernel := fun c_out w c_in ↦ if c_out.val = 0 ∧ w.val = W / 2 ∧ c_in.val = 0 then a else 0
  bias := fun c_out ↦ if c_out.val = 0 then b else 0

private lemma evalPeriodicConv1DLinear_centerTap {N_x C_in C_out W : ℕ} [NeZero C_in]
    (hW : W / 2 < W) (a b : ℝ) (x : Fin C_in → ZMod N_x → ℝ) (c_out : Fin C_out) (i : ZMod N_x) :
    evalPeriodicConv1DLinear (centerTapConv1D C_in C_out W a b) x c_out i =
      if c_out.val = 0 then b + a * x ⟨0, Nat.pos_of_ne_zero (NeZero.ne C_in)⟩ i else 0 := by
  rw [evalPeriodicConv1DLinear_def]
  unfold centerTapConv1D
  dsimp only
  split_ifs with hc
  · congr 1
    rw [Finset.sum_eq_single (⟨W / 2, hW⟩ : Fin W)]
    · rw [Finset.sum_eq_single (⟨0, Nat.pos_of_ne_zero (NeZero.ne C_in)⟩ : Fin C_in)]
      · simp [hc]
      · intro c_in _ hc_ne
        have h0 : c_in.val ≠ 0 := fun h ↦ hc_ne (Fin.ext h)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw_ne
      refine Finset.sum_eq_zero fun c_in _ ↦ ?_
      have hw : w.val ≠ W / 2 := fun h ↦ hw_ne (Fin.ext h)
      simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [zero_add]
    exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun c_in _ ↦ by simp [hc]

/-- Active, non-zero 57-parameter `SmallCNN` configuration with non-zero channel-0 weights
(amplitude `α`, final-layer bias `b`) giving a genuinely non-zero, globally Lipschitz closure
operator $\mathbf{u}_i \mapsto \alpha(\tanh(\mathbf{u}_{i+1}) - \tanh(\mathbf{u}_i))$. -/
def activeSmallCNN (α b : ℝ) : SmallCNN where
  conv2 := centerTapConv1D 2 2 9 1 0
  conv3 := centerTapConv1D 2 1 9 α b

theorem smallCNNClosure_activeSmallCNN {N_x : ℕ} (α b : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    smallCNNClosure u (activeSmallCNN α b) i = α * (Real.tanh (u (i + 1)) - Real.tanh (u i)) := by
  have hpre : ∀ j : ZMod N_x,
      smallCNNPreDiff (activeSmallCNN α b) u j = b + α * Real.tanh (u j) := by
    intro j
    rw [smallCNNPreDiff_def, smallCNNHidden_def]
    unfold activeSmallCNN
    dsimp only
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [Fin.val_zero, ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp [quadraticFeatureLift_zero]
  rw [smallCNNClosure_apply, hpre (i + 1), hpre i]
  ring

/-- Global Lipschitz continuity of `smallCNNEuclideanClosure` at `activeSmallCNN α b` on
$\mathbb{R}^{64}$ with Lipschitz constant $2|\alpha|$. -/
theorem smallCNNEuclideanClosure_active_lipschitz (α b : ℝ)
    (u v : EuclideanSpace ℝ (Fin 64)) :
    ‖smallCNNEuclideanClosure u (activeSmallCNN α b) -
      smallCNNEuclideanClosure v (activeSmallCNN α b)‖ ≤ (2 * |α|) * ‖u - v‖ := by
  have hdiff : smallCNNEuclideanClosure u (activeSmallCNN α b) -
      smallCNNEuclideanClosure v (activeSmallCNN α b) =
      α • zmodToEuclidean (fwdDiff (fun i ↦
        Real.tanh (euclideanToZMod u i) - Real.tanh (euclideanToZMod v i))) := by
    refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smallCNNEuclideanClosure_apply,
      zmodToEuclidean_apply, smallCNNClosure_activeSmallCNN, fwdDiff_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hsub_eq : zmodToEuclidean (fun i ↦
      Real.tanh (euclideanToZMod u i) - Real.tanh (euclideanToZMod v i)) =
      zmodToEuclidean (fun i ↦ Real.tanh (euclideanToZMod u i)) -
        zmodToEuclidean (fun i ↦ Real.tanh (euclideanToZMod v i)) :=
    zmodToEuclidean_sub (fun i ↦ Real.tanh (euclideanToZMod u i))
      (fun i ↦ Real.tanh (euclideanToZMod v i))
  calc |α| * ‖zmodToEuclidean (fwdDiff (fun i ↦
          Real.tanh (euclideanToZMod u i) - Real.tanh (euclideanToZMod v i)))‖
    _ ≤ |α| * (2 * ‖zmodToEuclidean (fun i ↦
          Real.tanh (euclideanToZMod u i) - Real.tanh (euclideanToZMod v i))‖) :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_fwdDiff_le _) (abs_nonneg α)
    _ = (2 * |α|) * ‖zmodToEuclidean (fun i ↦ Real.tanh (euclideanToZMod u i)) -
          zmodToEuclidean (fun i ↦ Real.tanh (euclideanToZMod v i))‖ := by
        rw [hsub_eq]; ring
    _ ≤ (2 * |α|) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_comp_sub_le abs_tanh_sub_tanh_le u v)
          (by positivity)

/-- Non-degeneracy of `activeSmallCNN α b`: for $\alpha \neq 0$, the closure operator is genuinely
non-zero on $\mathbb{R}^{64}$ (evaluating non-trivially on `EuclideanSpace.single 0 1`). -/
theorem smallCNNEuclideanClosure_active_ne_zero {α : ℝ} (hα : α ≠ 0) (b : ℝ) :
    smallCNNEuclideanClosure (EuclideanSpace.single 0 1) (activeSmallCNN α b) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 64) ↦ w 0) h
  simp only [smallCNNEuclideanClosure_apply, smallCNNClosure_activeSmallCNN,
    euclideanToZMod_apply, PiLp.zero_apply] at h0
  have he0 : (EuclideanSpace.single (0 : Fin 64) (1 : ℝ)) ⟨((0 : Fin 64).val : ZMod 64).val,
      ZMod.val_lt _⟩ = 1 := by
    rw [euclideanSingle_apply]; simp
  have he1 : (EuclideanSpace.single (0 : Fin 64) (1 : ℝ)) ⟨(((0 : Fin 64).val : ZMod 64) + 1).val,
      ZMod.val_lt _⟩ = 0 := by
    rw [euclideanSingle_apply]
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
      Fin.mk_eq_zero, ZMod.val_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    decide
  rw [he0, he1, Real.tanh_zero, zero_sub, mul_neg] at h0
  have ht1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  exact mul_ne_zero hα ht1.ne' (neg_eq_zero.mp h0)

/-- Active, non-zero 533-parameter `LargeCNN` configuration with non-zero channel-0 weights
(amplitude `α`, final-layer bias `b`) giving a genuinely non-zero, globally Lipschitz closure
operator $\mathbf{u}_i \mapsto \alpha(\tanh^{[5]}(\mathbf{u}_{i+1}) -
\tanh^{[5]}(\mathbf{u}_i))$. -/
def activeLargeCNN (α b : ℝ) : LargeCNN where
  conv2 := centerTapConv1D 2 4 5 1 0
  conv3 := centerTapConv1D 4 6 5 1 0
  conv4 := centerTapConv1D 6 6 5 1 0
  conv5 := centerTapConv1D 6 4 5 1 0
  conv6 := centerTapConv1D 4 2 5 1 0
  conv7 := centerTapConv1D 2 1 5 α b

theorem largeCNNClosure_activeLargeCNN {N_x : ℕ} (α b : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    largeCNNClosure u (activeLargeCNN α b) i =
      α * (Real.tanh^[5] (u (i + 1)) - Real.tanh^[5] (u i)) := by
  have hpre : ∀ j : ZMod N_x,
      largeCNNPreDiff (activeLargeCNN α b) u j = b + α * Real.tanh^[5] (u j) := by
    intro j
    rw [largeCNNPreDiff_def, largeCNNHidden_def]
    unfold activeLargeCNN
    dsimp only
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [Fin.val_zero, ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp only [ite_true, evalPeriodicConv1D_def]
    rw [evalPeriodicConv1DLinear_centerTap (by decide)]
    simp [quadraticFeatureLift_zero, Function.iterate_succ_apply']
  rw [largeCNNClosure_apply, hpre (i + 1), hpre i]
  ring

/-- Global Lipschitz continuity of `largeCNNEuclideanClosure` at `activeLargeCNN α b` on
$\mathbb{R}^{128}$ with Lipschitz constant $2|\alpha|$. -/
theorem largeCNNEuclideanClosure_active_lipschitz (α b : ℝ)
    (u v : EuclideanSpace ℝ (Fin 128)) :
    ‖largeCNNEuclideanClosure u (activeLargeCNN α b) -
      largeCNNEuclideanClosure v (activeLargeCNN α b)‖ ≤ (2 * |α|) * ‖u - v‖ := by
  have hdiff : largeCNNEuclideanClosure u (activeLargeCNN α b) -
      largeCNNEuclideanClosure v (activeLargeCNN α b) =
      α • zmodToEuclidean (fwdDiff (fun i ↦
        Real.tanh^[5] (euclideanToZMod u i) - Real.tanh^[5] (euclideanToZMod v i))) := by
    refine PiLp.ext fun i ↦ ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, largeCNNEuclideanClosure_apply,
      zmodToEuclidean_apply, largeCNNClosure_activeLargeCNN, fwdDiff_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hsub_eq : zmodToEuclidean (fun i ↦
      Real.tanh^[5] (euclideanToZMod u i) - Real.tanh^[5] (euclideanToZMod v i)) =
      zmodToEuclidean (fun i ↦ Real.tanh^[5] (euclideanToZMod u i)) -
        zmodToEuclidean (fun i ↦ Real.tanh^[5] (euclideanToZMod v i)) :=
    zmodToEuclidean_sub (fun i ↦ Real.tanh^[5] (euclideanToZMod u i))
      (fun i ↦ Real.tanh^[5] (euclideanToZMod v i))
  calc |α| * ‖zmodToEuclidean (fwdDiff (fun i ↦
          Real.tanh^[5] (euclideanToZMod u i) - Real.tanh^[5] (euclideanToZMod v i)))‖
    _ ≤ |α| * (2 * ‖zmodToEuclidean (fun i ↦
          Real.tanh^[5] (euclideanToZMod u i) - Real.tanh^[5] (euclideanToZMod v i))‖) :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_fwdDiff_le _) (abs_nonneg α)
    _ = (2 * |α|) * ‖zmodToEuclidean (fun i ↦ Real.tanh^[5] (euclideanToZMod u i)) -
          zmodToEuclidean (fun i ↦ Real.tanh^[5] (euclideanToZMod v i))‖ := by
        rw [hsub_eq]; ring
    _ ≤ (2 * |α|) * ‖u - v‖ :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_comp_sub_le (abs_tanh_iter_sub_le 5) u v)
          (by positivity)

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Non-degeneracy of `activeLargeCNN α b`: for $\alpha \neq 0$, the closure operator is genuinely
non-zero on $\mathbb{R}^{128}$ (evaluating non-trivially on `EuclideanSpace.single 0 1`). -/
theorem largeCNNEuclideanClosure_active_ne_zero {α : ℝ} (hα : α ≠ 0) (b : ℝ) :
    largeCNNEuclideanClosure (EuclideanSpace.single 0 1) (activeLargeCNN α b) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 128) ↦ w 0) h
  simp only [largeCNNEuclideanClosure_apply, largeCNNClosure_activeLargeCNN,
    euclideanToZMod_apply, PiLp.zero_apply] at h0
  have he0 : (EuclideanSpace.single (0 : Fin 128) (1 : ℝ)) ⟨((0 : Fin 128).val : ZMod 128).val,
      ZMod.val_lt _⟩ = 1 := by
    rw [euclideanSingle_apply]; simp
  have he1 :
      (EuclideanSpace.single (0 : Fin 128) (1 : ℝ)) ⟨(((0 : Fin 128).val : ZMod 128) + 1).val,
        ZMod.val_lt _⟩ = 0 := by
    rw [euclideanSingle_apply]
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add,
      Fin.mk_eq_zero, ZMod.val_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    decide
  have htz : Real.tanh^[5] 0 = 0 := by simp [Function.iterate_succ_apply']
  have htp : 0 < Real.tanh^[5] 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    exact tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos
      (tanh_pos_of_pos zero_lt_one))))
  rw [he0, he1, htz, zero_sub, mul_neg] at h0
  exact mul_ne_zero hα htp.ne' (neg_eq_zero.mp h0)

/-- Linear viscous diffusion operator of Burgers' equation on $\mathbb{R}^{N_x}$:
$f_{\mathrm{visc}}(\mathbf{u}) = \frac{\nu}{\Delta x^2} D_2 \mathbf{u}$. -/
noncomputable def burgersLinearEuclideanRHS {N_x : ℕ} [NeZero N_x] (ν dx : ℝ)
    (u : EuclideanSpace ℝ (Fin N_x)) : EuclideanSpace ℝ (Fin N_x) :=
  (ν / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod u))

private lemma burgersLinearEuclideanRHS_lipschitz {N_x : ℕ} [NeZero N_x] {ν dx : ℝ}
    (hν : 0 ≤ ν) (u v : EuclideanSpace ℝ (Fin N_x)) :
    ‖burgersLinearEuclideanRHS ν dx u - burgersLinearEuclideanRHS ν dx v‖ ≤
      (4 * (ν / dx ^ 2)) * ‖u - v‖ := by
  have hsub : burgersLinearEuclideanRHS ν dx u - burgersLinearEuclideanRHS ν dx v =
      (ν / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v))) := by
    refine PiLp.ext fun i ↦ ?_
    simp only [burgersLinearEuclideanRHS, PiLp.sub_apply, PiLp.smul_apply, zmodToEuclidean_apply,
      stencilDiff2_apply, euclideanToZMod_apply, smul_eq_mul]
    ring
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (ν / dx ^ 2) * ‖zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v)))‖
    _ ≤ (ν / dx ^ 2) * (4 * ‖zmodToEuclidean (euclideanToZMod (u - v))‖) :=
        mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_stencilDiff2_le _) (by positivity)
    _ = (4 * (ν / dx ^ 2)) * ‖u - v‖ := by
        rw [zmodToEuclidean_euclideanToZMod]; ring

private lemma burgersLinearEuclideanRHS_const {N_x : ℕ} [NeZero N_x] (ν dx c : ℝ) :
    burgersLinearEuclideanRHS ν dx (WithLp.toLp 2 (fun (_ : Fin N_x) ↦ c)) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  simp only [burgersLinearEuclideanRHS, PiLp.smul_apply, zmodToEuclidean_apply,
    stencilDiff2_apply, euclideanToZMod_apply, PiLp.zero_apply, smul_eq_mul]
  ring

/-- Linear anti-diffusion and hyper-diffusion operator of the Kuramoto-Sivashinsky equation on
$\mathbb{R}^{N_x}$:
$f_{\mathrm{KS,lin}}(\mathbf{u}) = -\frac{1}{\Delta x^2} D_2 \mathbf{u} -
\frac{1}{\Delta x^4} D_4 \mathbf{u}$. -/
noncomputable def ksLinearEuclideanRHS {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (u : EuclideanSpace ℝ (Fin N_x)) : EuclideanSpace ℝ (Fin N_x) :=
  -(1 / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod u)) -
    (1 / dx ^ 4) • zmodToEuclidean (stencilDiff4 (euclideanToZMod u))

private lemma ksLinearEuclideanRHS_lipschitz {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (u v : EuclideanSpace ℝ (Fin N_x)) :
    ‖ksLinearEuclideanRHS dx u - ksLinearEuclideanRHS dx v‖ ≤
      (4 / dx ^ 2 + 16 / dx ^ 4) * ‖u - v‖ := by
  have hsub : ksLinearEuclideanRHS dx u - ksLinearEuclideanRHS dx v =
      -(1 / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v))) -
        (1 / dx ^ 4) • zmodToEuclidean (stencilDiff4 (euclideanToZMod (u - v))) := by
    refine PiLp.ext fun i ↦ ?_
    simp only [ksLinearEuclideanRHS, PiLp.sub_apply, PiLp.smul_apply,
      zmodToEuclidean_apply, stencilDiff2_apply, stencilDiff4_apply, euclideanToZMod_apply,
      smul_eq_mul]
    ring
  rw [hsub]
  calc ‖-(1 / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v))) -
          (1 / dx ^ 4) • zmodToEuclidean (stencilDiff4 (euclideanToZMod (u - v)))‖
    _ ≤ ‖-(1 / dx ^ 2) • zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v)))‖ +
          ‖(1 / dx ^ 4) • zmodToEuclidean (stencilDiff4 (euclideanToZMod (u - v)))‖ :=
        norm_sub_le _ _
    _ = (1 / dx ^ 2) * ‖zmodToEuclidean (stencilDiff2 (euclideanToZMod (u - v)))‖ +
          (1 / dx ^ 4) * ‖zmodToEuclidean (stencilDiff4 (euclideanToZMod (u - v)))‖ := by
        rw [neg_smul, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / dx ^ 2) * (4 * ‖zmodToEuclidean (euclideanToZMod (u - v))‖) +
          (1 / dx ^ 4) * (16 * ‖zmodToEuclidean (euclideanToZMod (u - v))‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_stencilDiff2_le _) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_zmodToEuclidean_stencilDiff4_le _) (by positivity))
    _ = (4 / dx ^ 2 + 16 / dx ^ 4) * ‖u - v‖ := by
        rw [zmodToEuclidean_euclideanToZMod]; ring

private lemma ksLinearEuclideanRHS_const {N_x : ℕ} [NeZero N_x] (dx c : ℝ) :
    ksLinearEuclideanRHS dx (WithLp.toLp 2 (fun (_ : Fin N_x) ↦ c)) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  simp only [ksLinearEuclideanRHS, PiLp.sub_apply, PiLp.smul_apply,
    zmodToEuclidean_apply, stencilDiff2_apply, stencilDiff4_apply, euclideanToZMod_apply,
    PiLp.zero_apply, smul_eq_mul]
  ring

private lemma norm_euclidean_single_one (N_x : ℕ) [NeZero N_x] :
    ‖EuclideanSpace.single (0 : Fin N_x) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N_x)).1 0

private lemma norm_const_one_euclidean (N_x : ℕ) :
    ‖WithLp.toLp 2 (fun (_ : Fin N_x) ↦ (1 : ℝ))‖ = Real.sqrt (N_x : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- Non-degenerate intended-domain joint satisfiability on the Burgers coarse grid $\mathbb{R}^{64}$
(`EuclideanSpace ℝ (Fin 64)`) for Theorem 3.1 (`error_bound_continuous_euclidean`) and Equation (10)
(`validPredictionTime_gt_of_continuous_bound`): both the viscous Burgers operator
($\nu = 0.0005, \Delta x = 1/64$) and the 57-parameter `SmallCNN` closure (`activeSmallCNN`) are
genuinely non-zero, the exact ODE solution $\mathbf{u}(s) = \mathbf{1} \neq 0$ and reference
trajectory $\mathbf{u}_{\mathrm{ref}}(s)$ are distinct at $t_0 = 1/2 > 0$, all hypotheses of
Theorem 3.1 hold jointly, and $\mathrm{VPT} > t_0$. -/
theorem burgers64_continuous_bound_and_vpt_nonvacuous :
    let e0 : EuclideanSpace ℝ (Fin 64) := EuclideanSpace.single 0 1
    let u0 : EuclideanSpace ℝ (Fin 64) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 64) → EuclideanSpace ℝ (Fin 64) :=
      burgersLinearEuclideanRHS (5 / 10000 : ℝ) (1 / 64 : ℝ)
    let ϑ : SmallCNN := activeSmallCNN (1 / 10 : ℝ) 1
    let g := closureModelRHS f smallCNNEuclideanClosure
    let C : ℝ := 4 * ((5 / 10000 : ℝ) / (1 / 64 : ℝ) ^ 2) + 2 * (1 / 10 : ℝ)
    let δ : ℝ := 1 / 20
    let ε : ℝ := δ + C * (δ / 2)
    let u_ref : ℝ → EuclideanSpace ℝ (Fin 64) := fun s ↦ u0 + (δ * s) • e0
    let u : ℝ → EuclideanSpace ℝ (Fin 64) := fun _ ↦ u0
    let du_ref : ℝ → EuclideanSpace ℝ (Fin 64) := fun _ ↦ δ • e0
    let t : Fin 1 → ℝ := fun _ ↦ 1 / 2
    smallCNNEuclideanClosure e0 ϑ ≠ 0 ∧ f e0 ≠ 0 ∧ u0 ≠ 0 ∧ u (t 0) ≠ u_ref (t 0) ∧
    (∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u_ref (du_ref s) s) ∧
    (∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u (g (u s) ϑ) s) ∧ u 0 = u_ref 0 ∧
    (∀ s ∈ Set.Icc 0 (t 0), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε) ∧
    (∀ a b : EuclideanSpace ℝ (Fin 64), ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) ∧ 0 < C ∧
    ‖u_ref (t 0) - u (t 0)‖ ≤ (ε / C) * (Real.exp (C * t 0) - 1) ∧
    ((t 0 : WithTop ℝ) <
      validPredictionTime (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) t) := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 64) := EuclideanSpace.single 0 1
  let u0 : EuclideanSpace ℝ (Fin 64) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 64) → EuclideanSpace ℝ (Fin 64) :=
    burgersLinearEuclideanRHS (5 / 10000 : ℝ) (1 / 64 : ℝ)
  let ϑ : SmallCNN := activeSmallCNN (1 / 10 : ℝ) 1
  let g := closureModelRHS f smallCNNEuclideanClosure
  let C : ℝ := 4 * ((5 / 10000 : ℝ) / (1 / 64 : ℝ) ^ 2) + 2 * (1 / 10 : ℝ)
  let δ : ℝ := 1 / 20
  let ε : ℝ := δ + C * (δ / 2)
  let u_ref : ℝ → EuclideanSpace ℝ (Fin 64) := fun s ↦ u0 + (δ * s) • e0
  let u : ℝ → EuclideanSpace ℝ (Fin 64) := fun _ ↦ u0
  let du_ref : ℝ → EuclideanSpace ℝ (Fin 64) := fun _ ↦ δ • e0
  let t : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have he0 : ‖e0‖ = 1 := norm_euclidean_single_one 64
  have hnn_ne : smallCNNEuclideanClosure e0 ϑ ≠ 0 :=
    smallCNNEuclideanClosure_active_ne_zero (by norm_num) 1
  have hf_ne : f e0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 64) ↦ w 0) h
    simp only [f, burgersLinearEuclideanRHS, zmodToEuclidean_apply, stencilDiff2_apply,
      euclideanToZMod_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, e0,
      euclideanSingle_apply] at h0
    norm_num at h0
    split_ifs at h0 with h1 <;> [exact absurd h1 (by decide); norm_num at h0]
  have hu0_ne : u0 ≠ 0 := by
    intro h; have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 64) ↦ w 0) h
    simp [u0] at h0
  have hne_t : u (t 0) ≠ u_ref (t 0) := by
    intro h
    have hsub : (δ * (1 / 2 : ℝ)) • e0 = 0 := by
      have : u_ref (t 0) - u (t 0) = (δ * (1 / 2 : ℝ)) • e0 := by simp [u_ref, u, t]
      rw [← this, h, sub_self]
    have hnorm := congr_arg norm hsub
    rw [norm_smul, he0, mul_one, norm_zero] at hnorm
    norm_num [δ] at hnorm
  have hgu0 : g u0 ϑ = 0 := by
    have hnn0 : smallCNNEuclideanClosure u0 ϑ = 0 := by
      rw [smallCNNEuclideanClosure_def]
      have hconst : euclideanToZMod u0 = fun _ ↦ (1 : ℝ) := by
        ext i; rw [euclideanToZMod_apply]
      rw [hconst, smallCNNClosure_const, zmodToEuclidean_zero]
    have hf0 : f u0 = 0 := burgersLinearEuclideanRHS_const (5 / 10000) (1 / 64) 1
    change closureModelRHS f smallCNNEuclideanClosure u0 ϑ = 0
    rw [closureModelRHS_apply, hf0, hnn0, add_zero]
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 64), ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖ := by
    intro a b
    exact closureModelRHS_lipschitz_bound f smallCNNEuclideanClosure ϑ _ _ (fun x y ↦
      burgersLinearEuclideanRHS_lipschitz (by norm_num) x y) (fun x y ↦ by
      have habs : 2 * |(1 / 10 : ℝ)| = 2 * (1 / 10 : ℝ) := by norm_num
      simpa only [habs] using smallCNNEuclideanClosure_active_lipschitz (1 / 10) 1 x y) a b
  have hC_pos : 0 < C := by norm_num [C]
  have hderiv_ref : ∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u_ref (du_ref s) s := by
    intro s _
    have hsc : HasDerivAt (fun τ : ℝ ↦ δ * τ) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    exact (hsc.smul_const e0).const_add u0
  have hderiv_u : ∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u (g (u s) ϑ) s := by
    intro s _; dsimp only [u]; rw [hgu0]; exact hasDerivAt_const s u0
  have hu_init : u 0 = u_ref 0 := by simp [u, u_ref]
  have ha : ∀ s ∈ Set.Icc 0 (t 0), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 2 := hs.2
    have hgu : ‖g (u_ref s) ϑ‖ ≤ C * (δ / 2) := by
      have h1 := hlip (u_ref s) u0
      rw [hgu0, sub_zero] at h1
      have hdiff : ‖u_ref s - u0‖ = δ * s := by
        have : u_ref s - u0 = (δ * s) • e0 := by simp [u_ref]
        rw [this, norm_smul, he0, mul_one, Real.norm_of_nonneg (mul_nonneg (by norm_num [δ]) hs0)]
      rw [hdiff] at h1
      have hds : δ * s ≤ δ / 2 := by nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hds hC_pos.le)
    have hdu : ‖du_ref s‖ = δ := by
      dsimp only [du_ref]
      rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by norm_num [δ])]
    have hsum : ‖du_ref s‖ + ‖g (u_ref s) ϑ‖ ≤ ε := by
      rw [hdu]; dsimp only [ε]; linarith
    exact le_trans (norm_sub_le _ _) hsum
  have h_err := error_bound_continuous_euclidean u_ref u du_ref g ϑ C ε (t 0) (by norm_num [t])
    hderiv_ref hderiv_u hu_init ha hlip hC_pos
  have hvpt : (t 0 : WithTop ℝ) <
      validPredictionTime (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) t := by
    refine validPredictionTime_gt_of_continuous_bound u_ref u du_ref g ϑ C ε t 0
      (fun _ ↦ by norm_num [t]) (fun s hs ↦ (hderiv_ref s hs).hasDerivWithinAt)
      (fun s hs ↦ (hderiv_u s hs).hasDerivWithinAt) hu_init ha hlip hC_pos ?_
    have hCt : C * t 0 = 1049 / 250 := by norm_num [C, t]
    have hexp_le : Real.exp (C * t 0) ≤ 71 := by
      rw [hCt]
      have hle : (1049 / 250 : ℝ) ≤ ((4 : ℕ) : ℝ) * (1 : ℝ) + (1 / 5 : ℝ) := by norm_num
      have h1 : Real.exp (1049 / 250 : ℝ) ≤ Real.exp (((4 : ℕ) : ℝ) * (1 : ℝ) + (1 / 5 : ℝ)) :=
        Real.exp_le_exp.mpr hle
      have hadd : Real.exp (((4 : ℕ) : ℝ) * (1 : ℝ) + (1 / 5 : ℝ)) =
          (Real.exp 1) ^ 4 * Real.exp (1 / 5 : ℝ) := by
        rw [Real.exp_add, Real.exp_nat_mul]
      have he1 : Real.exp 1 ≤ 11 / 4 := by
        have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 4) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      have he5 : Real.exp (1 / 5 : ℝ) ≤ 123 / 100 := by
        have hb :=
          Real.exp_bound' (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 2) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      have hpow : (Real.exp 1) ^ 4 ≤ (11 / 4 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos _).le he1 4
      have hmul : (Real.exp 1) ^ 4 * Real.exp (1 / 5 : ℝ) ≤ (11 / 4 : ℝ) ^ 4 * (123 / 100 : ℝ) :=
        mul_le_mul hpow he5 (Real.exp_pos _).le (by norm_num)
      linarith
    have hbound_lt : (ε / C) * (Real.exp (C * t 0) - 1) < 16 / 5 := by
      have hε_pos : 0 < ε := by norm_num [ε, δ, C]
      have h1 : (ε / C) * (Real.exp (C * t 0) - 1) ≤ (ε / C) * (71 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε_pos.le hC_pos.le)
      have h2 : (ε / C) * (71 - 1) < 16 / 5 := by norm_num [ε, δ, C]
      linarith
    have henergy_ge : 8 ≤ ‖u_ref (t 0)‖ := by
      have hnorm_u0 : ‖u0‖ = 8 := by
        dsimp only [u0]
        rw [norm_const_one_euclidean 64, show ((64 : ℕ) : ℝ) = 8 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hsq : ‖u0‖ ^ 2 ≤ ‖u_ref (t 0)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
          fun _ _ ↦ sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = 0
        · subst hi; simp [u_ref, u0, e0, δ, t]; norm_num
        · simp [u_ref, u0, e0, hi]
      nlinarith [norm_nonneg (u_ref (t 0))]
    have hvpt_ge : 16 / 5 ≤ vptThreshold (fun j ↦ u_ref (t j)) := by
      rw [vptThreshold_def, avgTrajectoryEnergy_def]
      have havg : (1 / ((1 : ℕ) : ℝ)) * ∑ j : Fin 1, ‖u_ref (t j)‖ ^ 2 = ‖u_ref (t 0)‖ ^ 2 := by
        simp
      rw [havg, Real.sqrt_sq (norm_nonneg _)]
      linarith
    exact lt_of_lt_of_le hbound_lt hvpt_ge
  exact ⟨hnn_ne, hf_ne, hu0_ne, hne_t, hderiv_ref, hderiv_u, hu_init, ha, hlip, hC_pos, h_err,
    hvpt⟩

/-- Non-degenerate intended-domain joint satisfiability on the Burgers coarse grid $\mathbb{R}^{64}$
(`EuclideanSpace ℝ (Fin 64)`) for Theorem 3.2 (`error_bound_discrete_euclidean`) and Equation (10)
(`validPredictionTime_eq_top_of_discrete_contraction`): the 57-parameter `SmallCNN` closure
(`activeSmallCNN (1/20) 1`) is genuinely non-zero, the predicted and reference trajectories differ
at step $k = 1$, all hypotheses of Theorem 3.2 hold with $C = 3/5$, and $\mathrm{VPT} = \top$. -/
theorem burgers64_discrete_bound_and_vpt_nonvacuous :
    let e0 : EuclideanSpace ℝ (Fin 64) := EuclideanSpace.single 0 1
    let u_ref : ℕ → EuclideanSpace ℝ (Fin 64) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e0
    let ϑ : SmallCNN := activeSmallCNN (1 / 20 : ℝ) 1
    let G := fun x θ ↦ (1 / 2 : ℝ) • x + smallCNNEuclideanClosure x θ
    let u : ℕ → EuclideanSpace ℝ (Fin 64) := discreteTrajectory G ϑ (u_ref 0)
    let C : ℝ := 3 / 5
    let ε : ℝ := 1 / 10
    let t : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
    smallCNNEuclideanClosure e0 ϑ ≠ 0 ∧ u_ref 0 ≠ 0 ∧ u 1 ≠ u_ref 1 ∧ 0 < ε ∧
    (∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε) ∧
    (∀ a b : EuclideanSpace ℝ (Fin 64), ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) ∧
    0 < C ∧ C ≠ 1 ∧ u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ϑ) ∧
    (∀ k : ℕ, ‖u k - u_ref k‖ ≤ ε * ((C ^ k - 1) / (C - 1))) ∧
    ¬ exceedsVPTThreshold (fun j : Fin 2 ↦ u_ref j) (fun j : Fin 2 ↦ u j) 1 ∧
    validPredictionTime (fun j : Fin 2 ↦ u_ref j) (fun j : Fin 2 ↦ u j) t = ⊤ := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 64) := EuclideanSpace.single 0 1
  let u_ref : ℕ → EuclideanSpace ℝ (Fin 64) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e0
  let ϑ : SmallCNN := activeSmallCNN (1 / 20 : ℝ) 1
  let G := fun x θ ↦ (1 / 2 : ℝ) • x + smallCNNEuclideanClosure x θ
  let u : ℕ → EuclideanSpace ℝ (Fin 64) := discreteTrajectory G ϑ (u_ref 0)
  let C : ℝ := 3 / 5
  let ε : ℝ := 1 / 10
  let t : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have he0 : ‖e0‖ = 1 := norm_euclidean_single_one 64
  have hnn_ne : smallCNNEuclideanClosure e0 ϑ ≠ 0 :=
    smallCNNEuclideanClosure_active_ne_zero (by norm_num) 1
  have hu0_ne : u_ref 0 ≠ 0 := by
    simp only [u_ref, pow_zero, one_smul]
    exact norm_ne_zero_iff.mp (by rw [he0]; norm_num)
  have hne1 : u 1 ≠ u_ref 1 := by
    intro h
    have h1 : u 1 = (1 / 2 : ℝ) • e0 + smallCNNEuclideanClosure e0 ϑ := by
      simp [u, G, u_ref]
    have h2 : u_ref 1 = (1 / 2 : ℝ) • e0 := by simp [u_ref]
    rw [h1, h2] at h
    exact hnn_ne (add_left_cancel (h.trans (add_zero _).symm))
  have hnn_lip : ∀ a b, ‖smallCNNEuclideanClosure a ϑ - smallCNNEuclideanClosure b ϑ‖ ≤
      (1 / 10 : ℝ) * ‖a - b‖ := by
    intro a b
    have h := smallCNNEuclideanClosure_active_lipschitz (1 / 20) 1 a b
    norm_num [ϑ] at h ⊢
    exact h
  have hnn0 : smallCNNEuclideanClosure 0 ϑ = 0 := by
    rw [smallCNNEuclideanClosure_def, euclideanToZMod_zero]
    have : (0 : ZMod 64 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [this, smallCNNClosure_const, zmodToEuclidean_zero]
  have hres : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε := by
    intro i
    have hsub : u_ref (i + 1) - G (u_ref i) ϑ = -smallCNNEuclideanClosure (u_ref i) ϑ := by
      simp only [u_ref, G, pow_succ', mul_smul]
      abel
    rw [hsub, norm_neg]
    have h1 := hnn_lip (u_ref i) 0
    rw [hnn0, sub_zero, sub_zero] at h1
    have hnorm : ‖u_ref i‖ ≤ 1 := by
      dsimp only [u_ref]
      rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact le_trans h1 (by linarith)
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 64), ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖ := by
    intro a b
    have h1 : ∀ x y : EuclideanSpace ℝ (Fin 64),
        ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x y; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 := closureModelRHS_lipschitz_bound (fun x ↦ (1 / 2 : ℝ) • x)
      smallCNNEuclideanClosure ϑ (1 / 2) (1 / 10) h1 hnn_lip a b
    simp only [closureModelRHS_apply] at h2
    norm_num [C, G] at h2 ⊢
    exact h2
  have hvpt_lt : ε / (1 - C) < vptThreshold (fun j : Fin 2 ↦ u_ref j) := by
    rw [vptThreshold_def, avgTrajectoryEnergy_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have hn0 : ‖u_ref 0‖ = 1 := by simp [u_ref, he0]
    have hn1 : ‖u_ref 1‖ = 1 / 2 := by simp [u_ref, norm_smul, he0]
    rw [hn0, hn1]
    have hsq : ((1 / 4 : ℝ) / (2 / 5 : ℝ)) ^ 2 <
        (1 / ((2 : ℕ) : ℝ)) * (1 ^ 2 + (1 / 2 : ℝ) ^ 2) := by norm_num
    have hlt : (1 / 4 : ℝ) / (2 / 5 : ℝ) <
        Real.sqrt ((1 / ((2 : ℕ) : ℝ)) * (1 ^ 2 + (1 / 2 : ℝ) ^ 2)) :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    have hfrac : ε / (1 - C) = 1 / 4 := by norm_num [ε, C]
    rw [hfrac]; linarith
  have hu0_eq : u 0 = u_ref 0 := discreteTrajectory_zero G ϑ (u_ref 0)
  have hu_step : ∀ i : ℕ, u (i + 1) = G (u i) ϑ := fun i ↦
    discreteTrajectory_succ G ϑ (u_ref 0) i
  refine ⟨hnn_ne, hu0_ne, hne1, by norm_num [ε], hres, hlip, by norm_num [C], by norm_num [C],
    hu0_eq, hu_step,
    fun k ↦ error_bound_discrete_euclidean u_ref u G ϑ C ε hres hlip (by norm_num [C])
      (by norm_num [C]) hu0_eq hu_step k,
    vpt_valid_of_discrete_contraction u_ref u G ϑ C ε hres hlip (by norm_num [C])
      (by norm_num [C]) (by norm_num [ε]) hu0_eq hu_step hvpt_lt 1,
    validPredictionTime_eq_top_of_discrete_contraction u_ref u G ϑ C ε t hres hlip
      (by norm_num [C]) (by norm_num [C]) (by norm_num [ε]) hu0_eq hu_step hvpt_lt⟩

/-- Non-degenerate intended-domain joint satisfiability on the Kuramoto-Sivashinsky coarse grid
$\mathbb{R}^{128}$ (`EuclideanSpace ℝ (Fin 128)`, $L = 64, \Delta x = 1/2$) for Theorem 3.1
(`error_bound_continuous_euclidean`) and Equation (10)
(`validPredictionTime_gt_of_continuous_bound`): both the stiff Kuramoto-Sivashinsky linear operator
$-\frac{1}{\Delta x^2} D_2 - \frac{1}{\Delta x^4} D_4$ and the 533-parameter `LargeCNN` closure
(`activeLargeCNN`) are genuinely non-zero, the exact ODE solution $\mathbf{u}(s) = \mathbf{1} \neq
0$ and reference trajectory $\mathbf{u}_{\mathrm{ref}}(s)$ are distinct at $t_0 = 1/1000 > 0$, all
hypotheses of Theorem 3.1 hold jointly, and $\mathrm{VPT} > t_0$. -/
theorem ks128_continuous_bound_and_vpt_nonvacuous :
    let e0 : EuclideanSpace ℝ (Fin 128) := EuclideanSpace.single 0 1
    let u0 : EuclideanSpace ℝ (Fin 128) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f : EuclideanSpace ℝ (Fin 128) → EuclideanSpace ℝ (Fin 128) :=
      ksLinearEuclideanRHS (1 / 2 : ℝ)
    let ϑ : LargeCNN := activeLargeCNN (1 / 10 : ℝ) 1
    let g := closureModelRHS f largeCNNEuclideanClosure
    let C : ℝ := 4 / (1 / 2 : ℝ) ^ 2 + 16 / (1 / 2 : ℝ) ^ 4 + 2 * (1 / 10 : ℝ)
    let δ : ℝ := 1 / 20
    let ε : ℝ := δ + C * (δ / 1000)
    let u_ref : ℝ → EuclideanSpace ℝ (Fin 128) := fun s ↦ u0 + (δ * s) • e0
    let u : ℝ → EuclideanSpace ℝ (Fin 128) := fun _ ↦ u0
    let du_ref : ℝ → EuclideanSpace ℝ (Fin 128) := fun _ ↦ δ • e0
    let t : Fin 1 → ℝ := fun _ ↦ 1 / 1000
    largeCNNEuclideanClosure e0 ϑ ≠ 0 ∧ f e0 ≠ 0 ∧ u0 ≠ 0 ∧ u (t 0) ≠ u_ref (t 0) ∧
    (∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u_ref (du_ref s) s) ∧
    (∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u (g (u s) ϑ) s) ∧ u 0 = u_ref 0 ∧
    (∀ s ∈ Set.Icc 0 (t 0), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε) ∧
    (∀ a b : EuclideanSpace ℝ (Fin 128), ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖) ∧ 0 < C ∧
    ‖u_ref (t 0) - u (t 0)‖ ≤ (ε / C) * (Real.exp (C * t 0) - 1) ∧
    ((t 0 : WithTop ℝ) <
      validPredictionTime (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) t) := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 128) := EuclideanSpace.single 0 1
  let u0 : EuclideanSpace ℝ (Fin 128) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 128) → EuclideanSpace ℝ (Fin 128) :=
    ksLinearEuclideanRHS (1 / 2 : ℝ)
  let ϑ : LargeCNN := activeLargeCNN (1 / 10 : ℝ) 1
  let g := closureModelRHS f largeCNNEuclideanClosure
  let C : ℝ := 4 / (1 / 2 : ℝ) ^ 2 + 16 / (1 / 2 : ℝ) ^ 4 + 2 * (1 / 10 : ℝ)
  let δ : ℝ := 1 / 20
  let ε : ℝ := δ + C * (δ / 1000)
  let u_ref : ℝ → EuclideanSpace ℝ (Fin 128) := fun s ↦ u0 + (δ * s) • e0
  let u : ℝ → EuclideanSpace ℝ (Fin 128) := fun _ ↦ u0
  let du_ref : ℝ → EuclideanSpace ℝ (Fin 128) := fun _ ↦ δ • e0
  let t : Fin 1 → ℝ := fun _ ↦ 1 / 1000
  have he0 : ‖e0‖ = 1 := norm_euclidean_single_one 128
  have hnn_ne : largeCNNEuclideanClosure e0 ϑ ≠ 0 :=
    largeCNNEuclideanClosure_active_ne_zero (by norm_num) 1
  have hf_ne : f e0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 128) ↦ w 0) h
    simp only [f, ksLinearEuclideanRHS, zmodToEuclidean_apply, stencilDiff2_apply,
      stencilDiff4_apply, euclideanToZMod_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, e0, euclideanSingle_apply] at h0
    norm_num at h0
    split_ifs at h0 with h1 <;> first | exact absurd h1 (by decide) | norm_num at h0
  have hu0_ne : u0 ≠ 0 := by
    intro h; have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 128) ↦ w 0) h
    simp [u0] at h0
  have hne_t : u (t 0) ≠ u_ref (t 0) := by
    intro h
    have hsub : (δ * (1 / 1000 : ℝ)) • e0 = 0 := by
      have : u_ref (t 0) - u (t 0) = (δ * (1 / 1000 : ℝ)) • e0 := by simp [u_ref, u, t]
      rw [← this, h, sub_self]
    have hnorm := congr_arg norm hsub
    rw [norm_smul, he0, mul_one, norm_zero] at hnorm
    norm_num [δ] at hnorm
  have hgu0 : g u0 ϑ = 0 := by
    have hnn0 : largeCNNEuclideanClosure u0 ϑ = 0 := by
      rw [largeCNNEuclideanClosure_def]
      have hconst : euclideanToZMod u0 = fun _ ↦ (1 : ℝ) := by
        ext i; rw [euclideanToZMod_apply]
      rw [hconst, largeCNNClosure_const, zmodToEuclidean_zero]
    have hf0 : f u0 = 0 := ksLinearEuclideanRHS_const (1 / 2) 1
    change closureModelRHS f largeCNNEuclideanClosure u0 ϑ = 0
    rw [closureModelRHS_apply, hf0, hnn0, add_zero]
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 128), ‖g a ϑ - g b ϑ‖ ≤ C * ‖a - b‖ := by
    intro a b
    exact closureModelRHS_lipschitz_bound f largeCNNEuclideanClosure ϑ _ _ (fun x y ↦
      ksLinearEuclideanRHS_lipschitz (1 / 2) x y) (fun x y ↦ by
      have habs : 2 * |(1 / 10 : ℝ)| = 2 * (1 / 10 : ℝ) := by norm_num
      simpa only [habs] using largeCNNEuclideanClosure_active_lipschitz (1 / 10) 1 x y) a b
  have hC_pos : 0 < C := by norm_num [C]
  have hderiv_ref : ∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u_ref (du_ref s) s := by
    intro s _
    have hsc : HasDerivAt (fun τ : ℝ ↦ δ * τ) δ s := by
      simpa using (hasDerivAt_id s).const_mul δ
    exact (hsc.smul_const e0).const_add u0
  have hderiv_u : ∀ s ∈ Set.Icc 0 (t 0), HasDerivAt u (g (u s) ϑ) s := by
    intro s _; dsimp only [u]; rw [hgu0]; exact hasDerivAt_const s u0
  have hu_init : u 0 = u_ref 0 := by simp [u, u_ref]
  have ha : ∀ s ∈ Set.Icc 0 (t 0), ‖du_ref s - g (u_ref s) ϑ‖ ≤ ε := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 / 1000 := hs.2
    have hgu : ‖g (u_ref s) ϑ‖ ≤ C * (δ / 1000) := by
      have h1 := hlip (u_ref s) u0
      rw [hgu0, sub_zero] at h1
      have hdiff : ‖u_ref s - u0‖ = δ * s := by
        have : u_ref s - u0 = (δ * s) • e0 := by simp [u_ref]
        rw [this, norm_smul, he0, mul_one, Real.norm_of_nonneg (mul_nonneg (by norm_num [δ]) hs0)]
      rw [hdiff] at h1
      have hds : δ * s ≤ δ / 1000 := by nlinarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hds hC_pos.le)
    have hdu : ‖du_ref s‖ = δ := by
      dsimp only [du_ref]
      rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by norm_num [δ])]
    have hsum : ‖du_ref s‖ + ‖g (u_ref s) ϑ‖ ≤ ε := by
      rw [hdu]; dsimp only [ε]; linarith
    exact le_trans (norm_sub_le _ _) hsum
  have h_err := error_bound_continuous_euclidean u_ref u du_ref g ϑ C ε (t 0) (by norm_num [t])
    hderiv_ref hderiv_u hu_init ha hlip hC_pos
  have hvpt : (t 0 : WithTop ℝ) <
      validPredictionTime (fun j ↦ u_ref (t j)) (fun j ↦ u (t j)) t := by
    refine validPredictionTime_gt_of_continuous_bound u_ref u du_ref g ϑ C ε t 0
      (fun _ ↦ by norm_num [t]) (fun s hs ↦ (hderiv_ref s hs).hasDerivWithinAt)
      (fun s hs ↦ (hderiv_u s hs).hasDerivWithinAt) hu_init ha hlip hC_pos ?_
    have hCt : C * t 0 ≤ 1 := by norm_num [C, t]
    have hexp_le : Real.exp (C * t 0) ≤ 3 := by
      have h1 : Real.exp (C * t 0) ≤ Real.exp 1 := Real.exp_le_exp.mpr hCt
      have he1 : Real.exp 1 ≤ 3 := by
        have hb := Real.exp_bound' (x := (1 : ℝ)) zero_le_one le_rfl (n := 3) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        linarith
      linarith
    have hbound_lt : (ε / C) * (Real.exp (C * t 0) - 1) < 1 := by
      have hε_pos : 0 < ε := by norm_num [ε, δ, C]
      have h1 : (ε / C) * (Real.exp (C * t 0) - 1) ≤ (ε / C) * (3 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε_pos.le hC_pos.le)
      have h2 : (ε / C) * (3 - 1) < 1 := by norm_num [ε, δ, C]
      linarith
    have henergy_ge : 8 ≤ ‖u_ref (t 0)‖ := by
      have hnorm_u0 : 8 ≤ ‖u0‖ := by
        rw [norm_const_one_euclidean 128]
        exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hsq : ‖u0‖ ^ 2 ≤ ‖u_ref (t 0)‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg
          fun _ _ ↦ sq_nonneg _), Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i = 0
        · subst hi; simp [u_ref, u0, e0, δ, t]; norm_num
        · simp [u_ref, u0, e0, hi]
      nlinarith [norm_nonneg (u_ref (t 0)), norm_nonneg u0]
    have hvpt_ge : 1 < vptThreshold (fun j ↦ u_ref (t j)) := by
      rw [vptThreshold_def, avgTrajectoryEnergy_def]
      have havg : (1 / ((1 : ℕ) : ℝ)) * ∑ j : Fin 1, ‖u_ref (t j)‖ ^ 2 = ‖u_ref (t 0)‖ ^ 2 := by
        simp
      rw [havg, Real.sqrt_sq (norm_nonneg _)]
      linarith
    exact lt_of_lt_of_le hbound_lt hvpt_ge.le
  exact ⟨hnn_ne, hf_ne, hu0_ne, hne_t, hderiv_ref, hderiv_u, hu_init, ha, hlip, hC_pos, h_err,
    hvpt⟩

/-- Non-degenerate intended-domain joint satisfiability on the Kuramoto-Sivashinsky coarse grid
$\mathbb{R}^{128}$ (`EuclideanSpace ℝ (Fin 128)`) for Theorem 3.2 (`error_bound_discrete_euclidean`)
and Equation (10) (`validPredictionTime_eq_top_of_discrete_contraction`): the 533-parameter
`LargeCNN` closure (`activeLargeCNN (1/20) 1`) is genuinely non-zero, the predicted and reference
trajectories differ at step $k = 1$, all hypotheses of Theorem 3.2 hold with $C = 3/5$, and
$\mathrm{VPT} = \top$. -/
theorem ks128_discrete_bound_and_vpt_nonvacuous :
    let e0 : EuclideanSpace ℝ (Fin 128) := EuclideanSpace.single 0 1
    let u_ref : ℕ → EuclideanSpace ℝ (Fin 128) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e0
    let ϑ : LargeCNN := activeLargeCNN (1 / 20 : ℝ) 1
    let G := fun x θ ↦ (1 / 2 : ℝ) • x + largeCNNEuclideanClosure x θ
    let u : ℕ → EuclideanSpace ℝ (Fin 128) := discreteTrajectory G ϑ (u_ref 0)
    let C : ℝ := 3 / 5
    let ε : ℝ := 1 / 10
    let t : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
    largeCNNEuclideanClosure e0 ϑ ≠ 0 ∧ u_ref 0 ≠ 0 ∧ u 1 ≠ u_ref 1 ∧ 0 < ε ∧
    (∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε) ∧
    (∀ a b : EuclideanSpace ℝ (Fin 128), ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖) ∧
    0 < C ∧ C ≠ 1 ∧ u 0 = u_ref 0 ∧ (∀ i : ℕ, u (i + 1) = G (u i) ϑ) ∧
    (∀ k : ℕ, ‖u k - u_ref k‖ ≤ ε * ((C ^ k - 1) / (C - 1))) ∧
    ¬ exceedsVPTThreshold (fun j : Fin 2 ↦ u_ref j) (fun j : Fin 2 ↦ u j) 1 ∧
    validPredictionTime (fun j : Fin 2 ↦ u_ref j) (fun j : Fin 2 ↦ u j) t = ⊤ := by
  dsimp only
  let e0 : EuclideanSpace ℝ (Fin 128) := EuclideanSpace.single 0 1
  let u_ref : ℕ → EuclideanSpace ℝ (Fin 128) := fun k ↦ ((1 / 2 : ℝ) ^ k) • e0
  let ϑ : LargeCNN := activeLargeCNN (1 / 20 : ℝ) 1
  let G := fun x θ ↦ (1 / 2 : ℝ) • x + largeCNNEuclideanClosure x θ
  let u : ℕ → EuclideanSpace ℝ (Fin 128) := discreteTrajectory G ϑ (u_ref 0)
  let C : ℝ := 3 / 5
  let ε : ℝ := 1 / 10
  let t : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have he0 : ‖e0‖ = 1 := norm_euclidean_single_one 128
  have hnn_ne : largeCNNEuclideanClosure e0 ϑ ≠ 0 :=
    largeCNNEuclideanClosure_active_ne_zero (by norm_num) 1
  have hu0_ne : u_ref 0 ≠ 0 := by
    simp only [u_ref, pow_zero, one_smul]
    exact norm_ne_zero_iff.mp (by rw [he0]; norm_num)
  have hne1 : u 1 ≠ u_ref 1 := by
    intro h
    have h1 : u 1 = (1 / 2 : ℝ) • e0 + largeCNNEuclideanClosure e0 ϑ := by
      simp [u, G, u_ref]
    have h2 : u_ref 1 = (1 / 2 : ℝ) • e0 := by simp [u_ref]
    rw [h1, h2] at h
    exact hnn_ne (add_left_cancel (h.trans (add_zero _).symm))
  have hnn_lip : ∀ a b, ‖largeCNNEuclideanClosure a ϑ - largeCNNEuclideanClosure b ϑ‖ ≤
      (1 / 10 : ℝ) * ‖a - b‖ := by
    intro a b
    have h := largeCNNEuclideanClosure_active_lipschitz (1 / 20) 1 a b
    norm_num [ϑ] at h ⊢
    exact h
  have hnn0 : largeCNNEuclideanClosure 0 ϑ = 0 := by
    rw [largeCNNEuclideanClosure_def, euclideanToZMod_zero]
    have : (0 : ZMod 128 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [this, largeCNNClosure_const, zmodToEuclidean_zero]
  have hres : ∀ i : ℕ, ‖u_ref (i + 1) - G (u_ref i) ϑ‖ ≤ ε := by
    intro i
    have hsub : u_ref (i + 1) - G (u_ref i) ϑ = -largeCNNEuclideanClosure (u_ref i) ϑ := by
      simp only [u_ref, G, pow_succ', mul_smul]
      abel
    rw [hsub, norm_neg]
    have h1 := hnn_lip (u_ref i) 0
    rw [hnn0, sub_zero, sub_zero] at h1
    have hnorm : ‖u_ref i‖ ≤ 1 := by
      dsimp only [u_ref]
      rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact le_trans h1 (by linarith)
  have hlip : ∀ a b : EuclideanSpace ℝ (Fin 128), ‖G a ϑ - G b ϑ‖ ≤ C * ‖a - b‖ := by
    intro a b
    have h1 : ∀ x y : EuclideanSpace ℝ (Fin 128),
        ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      intro x y; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 := closureModelRHS_lipschitz_bound (fun x ↦ (1 / 2 : ℝ) • x)
      largeCNNEuclideanClosure ϑ (1 / 2) (1 / 10) h1 hnn_lip a b
    simp only [closureModelRHS_apply] at h2
    norm_num [C, G] at h2 ⊢
    exact h2
  have hvpt_lt : ε / (1 - C) < vptThreshold (fun j : Fin 2 ↦ u_ref j) := by
    rw [vptThreshold_def, avgTrajectoryEnergy_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have hn0 : ‖u_ref 0‖ = 1 := by simp [u_ref, he0]
    have hn1 : ‖u_ref 1‖ = 1 / 2 := by simp [u_ref, norm_smul, he0]
    rw [hn0, hn1]
    have hsq : ((1 / 4 : ℝ) / (2 / 5 : ℝ)) ^ 2 <
        (1 / ((2 : ℕ) : ℝ)) * (1 ^ 2 + (1 / 2 : ℝ) ^ 2) := by norm_num
    have hlt : (1 / 4 : ℝ) / (2 / 5 : ℝ) <
        Real.sqrt ((1 / ((2 : ℕ) : ℝ)) * (1 ^ 2 + (1 / 2 : ℝ) ^ 2)) :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    have hfrac : ε / (1 - C) = 1 / 4 := by norm_num [ε, C]
    rw [hfrac]; linarith
  have hu0_eq : u 0 = u_ref 0 := discreteTrajectory_zero G ϑ (u_ref 0)
  have hu_step : ∀ i : ℕ, u (i + 1) = G (u i) ϑ := fun i ↦
    discreteTrajectory_succ G ϑ (u_ref 0) i
  refine ⟨hnn_ne, hu0_ne, hne1, by norm_num [ε], hres, hlip, by norm_num [C], by norm_num [C],
    hu0_eq, hu_step,
    fun k ↦ error_bound_discrete_euclidean u_ref u G ϑ C ε hres hlip (by norm_num [C])
      (by norm_num [C]) hu0_eq hu_step k,
    vpt_valid_of_discrete_contraction u_ref u G ϑ C ε hres hlip (by norm_num [C])
      (by norm_num [C]) (by norm_num [ε]) hu0_eq hu_step hvpt_lt 1,
    validPredictionTime_eq_top_of_discrete_contraction u_ref u G ϑ C ε t hres hlip
      (by norm_num [C]) (by norm_num [C]) (by norm_num [ε]) hu0_eq hu_step hvpt_lt⟩

end Papers.arxiv_2210_14675
