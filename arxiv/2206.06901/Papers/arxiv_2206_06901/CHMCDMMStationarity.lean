module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey McGregor, Andy T. S. Wan,
   "Improving sampling efficacy on high dimensional distributions with thin high density regions
   using Conservative Hamiltonian Monte Carlo", arXiv:2206.06901v2,
   https://arxiv.org/abs/2206.06901, DOI: https://doi.org/10.1093/pnasnexus/pgag178. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06901.DMMScheme
public import Papers.arxiv_2206_06901.ImplicitJacobian
public import Papers.arxiv_2206_06901.CompressibleStationarity

/-!
# Jacobian Determinant and Stationarity of Conservative HMC with the DMM Scheme

Culminating integration of the symmetrized Discrete Multiplier Method (DMM) scheme
(`Papers.arxiv_2206_06901.DMMScheme`), implicit Jacobian calculus
(`Papers.arxiv_2206_06901.ImplicitJacobian`), and compressible HMC stationarity theory
(`Papers.arxiv_2206_06901.CompressibleStationarity`) for `arXiv:2206.06901v2` (`CHMC-main.tex`
and `SI Appendix`):

1. **Exact Jacobian determinant and smoothness of `dmmMap` (`SI.pdf`, Section I, Lemma 6)**:
   `det_mul_det_fderiv_dmmMap`, `det_fderiv_dmmMap`, and `contDiff_dmmMap`.
2. **Second-order expansion in $\tau$ (`SI.pdf`, Section I, Lemma 6, p. 8) and sign note**:
   `isBigO_det_fderiv_dmmMap` proves the repaired $O(\tau^6)$ expansion with
   $\mathrm{Tr}((M^{-1} D_{\boldsymbol{Q}}\boldsymbol{F})^2 -
   (M^{-1} D_{\boldsymbol{q}}\boldsymbol{F})^2)$, while `not_jacExp_paper_sign` disproves the
   opposite sign on the $d = 1$ quartic benchmark.
3. **Multi-step DMM stationarity and acceptance bounds (`CHMC-main.tex`, Corollary 1)**:
   `det_fderiv_iterate`, `ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
   `eventually_ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
   `invariant_chmcTransitionKernel_iterate_dmmMap_of_eq_det`,
   `le_chmcAcceptRate_of_energy_tol`, `le_chmcAcceptRate_gradientFree`, and
   `chmcAcceptRate_gradientFree_dmmMap_eq_one`.
4. **Non-vacuous quartic generalized Gaussian instantiation (`CHMC-main.tex`, Eq. at line 169;
   `SI.pdf`, Section L, Eq. (38))**:
   `contDiff_dmmMap_one_quarticPotential`, `det_fderiv_dmmMap_one_quarticPotential`, and
   `det_fderiv_dmmMap_one_quarticPotential_pos`.

## Main declarations

* `det_mul_det_fderiv_dmmMap`, `det_fderiv_dmmMap`, `contDiff_dmmMap`.
* `isBigO_det_fderiv_dmmMap`, `not_jacExp_paper_sign`.
* `contDiff_iterate`, `det_fderiv_iterate`, `det_fderiv_iterate_pos`,
  `ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
  `eventually_ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
  `invariant_chmcTransitionKernel_iterate_dmmMap_of_eq_det`,
  `le_chmcAcceptRate_of_energy_tol`, `le_chmcAcceptRate_gradientFree`,
  `chmcAcceptRate_gradientFree_dmmMap_eq_one`.
* `contDiff_dmmMap_one_quarticPotential`, `det_fderiv_dmmMap_one_quarticPotential`,
  `det_fderiv_dmmMap_one_quarticPotential_pos`.

## Source correspondence

* `CHMC-main.tex` and `SI.pdf`:
  * `SI.pdf` Section I, Lemma 6 (pp. 7–8, Eqs. (26)–(33)):
    `det_mul_det_fderiv_dmmMap`, `det_fderiv_dmmMap`, `contDiff_dmmMap`,
    `isBigO_det_fderiv_dmmMap`, `not_jacExp_paper_sign`.
  * `CHMC-main.tex`, Corollary 1 (lines 124–126) and `SI.pdf` Sections B–C:
    `det_fderiv_iterate`, `ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
    `eventually_ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le`,
    `le_chmcAcceptRate_of_energy_tol`, `le_chmcClampedAcceptProb_of_energy_tol`.
  * `CHMC-main.tex`, Section 1 (Exact Jacobian $J_\infty = \det J_\Psi$ and Gradient-free CHMC
    $J_0 = 1$):
    `invariant_chmcTransitionKernel_iterate_dmmMap_of_eq_det`,
    `le_chmcAcceptRate_gradientFree`, `chmcAcceptRate_gradientFree_dmmMap_eq_one`.
  * `CHMC-main.tex`, line 169 & `SI.pdf` Section L, Eq. (38) ($U(\boldsymbol{q}) =
    \frac{1}{4}\sum_{i=1}^d q_i^4$):
    `contDiff_dmmMap_one_quarticPotential`, `det_fderiv_dmmMap_one_quarticPotential`,
    `det_fderiv_dmmMap_one_quarticPotential_pos`.

## Formalization notes

* In `SI.pdf` Section I, Lemma 6 (p. 8, following Eq. (33), with $\boldsymbol{F}_{\mathrm{paper}}
  = \frac{1}{2}\texttt{dmmForce}$ and $s = \tau^2/2$), the printed $\tau^4/8$ trace term writes
  `Tr((M⁻¹ D_q F)^2 - (M⁻¹ D_Q F)^2)`, reversing the sign of `Tr(B^2 - A^2)` derived in the
  preceding step. Under `dmmForce = 2 * F_paper` ($s = \tau^2/4$), the identical coefficients are
  $\tau^2/4$ and $\tau^4/32$; `not_jacExp_paper_sign` disproves the reversed sign on
  $d = 1, M = 1, U(q) = \frac{1}{4}q^4$ at $(q, p) = (1, 1)$ (where the error is
  $\ge \frac{1}{4}\tau^5$ for $\tau \in (0, 1/10]$), and `isBigO_det_fderiv_dmmMap` proves the
  repaired $O(\tau^6)$ expansion.
* While `CHMC-main.tex` Corollary 1 specializes to $\det \mathcal{J}_{\Psi_{EP}}(z) = 1$, the
  generalized acceptance probability lower bound $\alpha(z) \ge \min(1, e^{-N\delta} J_m^N(z))$
  requires the nonnegativity guard $J_m^N(z) \ge 0$ (`0 ≤ J z` in
  `le_chmcAcceptRate_of_energy_tol` and `le_chmcClampedAcceptProb_of_energy_tol`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2206_06901

local notation:max "PhaseSpace[" d "]" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-! ### 1. Exact Jacobian Determinant and Smoothness of `dmmMap` (`SI.pdf`, Lemma 6) -/

section DMMJacobian

/-- Division-free polynomial determinant identity for the Fréchet derivative of `dmmMap M U τ`
(`SI.pdf`, Section I, Lemma 6):
$$\det\!\left(I + \frac{\tau^2}{4} M^{-1} D_{\boldsymbol{Q}}\boldsymbol{F}\right)
  \det D\Psi_D(z) =
  \det\!\left(I + \frac{\tau^2}{4} M^{-1} D_{\boldsymbol{q}}\boldsymbol{F}\right).$$ -/
theorem det_mul_det_fderiv_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : PhaseSpace[d]}
    (hstep : ∀ᶠ w in 𝓝 z, IsDMMStep M U τ w (dmmMap M U τ w))
    (hΨ : DifferentiableAt ℝ (dmmMap M U τ) z)
    (hF : DifferentiableAt ℝ (Function.uncurry (dmmForce U)) ((dmmMap M U τ z).1, z.1)) :
    (1 + (τ ^ 2 / 4) •
        (M⁻¹ * partialJacobianLeft (dmmForce U) (dmmMap M U τ z).1 z.1)).det *
      (fderiv ℝ (dmmMap M U τ) z).det =
    (1 + (τ ^ 2 / 4) •
      (M⁻¹ * partialJacobianRight (dmmForce U) (dmmMap M U τ z).1 z.1)).det := by
  have hτ : (τ / 2) * (τ / 2) = τ ^ 2 / 4 := by ring
  rw [← hτ]
  exact det_mul_det_fderiv_of_eventually_implicitForceStep hstep hΨ hF

/-- Ratio formula for the Jacobian determinant of `dmmMap M U τ` (`SI.pdf`, Section I, Lemma 6):
$$\det D\Psi_D(z) =
  \frac{\det\bigl(I + \frac{\tau^2}{4} M^{-1}
    D_{\boldsymbol{q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})\bigr)}
       {\det\bigl(I + \frac{\tau^2}{4} M^{-1}
    D_{\boldsymbol{Q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})\bigr)}.$$ -/
theorem det_fderiv_dmmMap {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : PhaseSpace[d]}
    (hstep : ∀ᶠ w in 𝓝 z, IsDMMStep M U τ w (dmmMap M U τ w))
    (hΨ : DifferentiableAt ℝ (dmmMap M U τ) z)
    (hF : DifferentiableAt ℝ (Function.uncurry (dmmForce U)) ((dmmMap M U τ z).1, z.1))
    (hdet : (1 + (τ ^ 2 / 4) •
      (M⁻¹ * partialJacobianLeft (dmmForce U) (dmmMap M U τ z).1 z.1)).det ≠ 0) :
    (fderiv ℝ (dmmMap M U τ) z).det =
      (1 + (τ ^ 2 / 4) •
        (M⁻¹ * partialJacobianRight (dmmForce U) (dmmMap M U τ z).1 z.1)).det /
      (1 + (τ ^ 2 / 4) •
        (M⁻¹ * partialJacobianLeft (dmmForce U) (dmmMap M U τ z).1 z.1)).det := by
  have hτ : (τ / 2) * (τ / 2) = τ ^ 2 / 4 := by ring
  rw [← hτ] at hdet ⊢
  exact det_fderiv_of_eventually_implicitForceStep hstep hΨ hF hdet

/-- Global $C^k$ smoothness of `dmmMap M U τ` from the $C^k$ inverse function theorem whenever
$1 \le k$, the DMM step relation has a unique solution at every point, and
$\det\bigl(I + \frac{\tau^2}{4} M^{-1}
  D_{\boldsymbol{Q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})\bigr) \ne 0$
everywhere. -/
theorem contDiff_dmmMap {k : WithTop ℕ∞} {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    (hk : (1 : WithTop ℕ∞) ≤ k)
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z)
    (hF : ContDiff ℝ k (Function.uncurry (dmmForce U)))
    (hdet : ∀ Q q,
      (1 + (τ ^ 2 / 4) • (M⁻¹ * partialJacobianLeft (dmmForce U) Q q)).det ≠ 0) :
    ContDiff ℝ k (dmmMap M U τ) := by
  have hτ : (τ / 2) * (τ / 2) = τ ^ 2 / 4 := by ring
  exact contDiff_of_implicitForceStep hk hF
    (fun _ _ ↦ dmmMap_eq_iff_isDMMStep huniq)
    (fun Q q ↦ by rw [hτ]; exact hdet Q q)

end DMMJacobian

/-! ### 2. Second-Order Determinant Expansion (`SI.pdf`) and Source Note -/

section DeterminantExpansionInTau

/-- Repaired second-order expansion in $\tau$ (`SI.pdf`, Section I, Lemma 6, p. 8, normalized
to `dmmForce = 2 * F_paper`):
for $A(\tau) = M^{-1} D_{\boldsymbol{q}}\boldsymbol{F}(\boldsymbol{Q}_\tau, \boldsymbol{q})$
and $B(\tau) = M^{-1} D_{\boldsymbol{Q}}\boldsymbol{F}(\boldsymbol{Q}_\tau, \boldsymbol{q})$
entrywise bounded as $\tau \to 0$,
$$\frac{\det(I + \frac{\tau^2}{4} A(\tau))}{\det(I + \frac{\tau^2}{4} B(\tau))}
  = 1 + \frac{\tau^2}{4}\mathrm{Tr}(A(\tau) - B(\tau))
    + \frac{\tau^4}{32}\Bigl((\mathrm{Tr}(B(\tau) - A(\tau)))^2
      + \mathrm{Tr}(B(\tau)^2 - A(\tau)^2)\Bigr) + O(\tau^6).$$ -/
theorem isBigO_det_fderiv_dmmMap {d : ℕ} {A B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {J : ℝ → ℝ} {R : ℝ}
    (hAB : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j, |A τ i j| ≤ R ∧ |B τ i j| ≤ R)
    (hJ : ∀ᶠ τ in 𝓝 (0 : ℝ),
      J τ = (1 + (τ ^ 2 / 4) • A τ).det / (1 + (τ ^ 2 / 4) • B τ).det) :
    (fun τ : ℝ ↦
      J τ -
        (1 + (τ ^ 2 / 4) * (A τ - B τ).trace +
          (τ ^ 4 / 32) * (((B τ - A τ).trace) ^ 2 + (B τ ^ 2 - A τ ^ 2).trace))) =O[𝓝 0]
      fun τ ↦ τ ^ 6 := by
  obtain ⟨δ, hδ, C, _, hC⟩ :=
    exists_pos_abs_det_one_add_smul_div_sub_le d (le_max_right R 0)
  refine Asymptotics.IsBigO.of_bound (C / 64) ?_
  have hcont : Continuous (fun τ : ℝ ↦ |τ ^ 2 / 4|) := by fun_prop
  have hsδ : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), |τ ^ 2 / 4| ≤ δ := by
    have h0 : |(0 : ℝ) ^ 2 / 4| < δ := by simpa using hδ
    exact Filter.Eventually.mono (IsOpen.mem_nhds (isOpen_lt hcont continuous_const) h0)
      fun _ h ↦ h.le
  filter_upwards [hAB, hJ, hsδ] with τ hABτ hJτ hs
  have hstep := (hC (A τ) (B τ) (τ ^ 2 / 4)
    (fun i j ↦ (hABτ i j).1.trans (le_max_left R 0))
    (fun i j ↦ (hABτ i j).2.trans (le_max_left R 0)) hs).2
  have hsq : (τ ^ 2 / 4) ^ 2 / 2 = τ ^ 4 / 32 := by ring
  have hcub : |τ ^ 2 / 4| ^ 3 = |τ ^ 6| / 64 := by
    rw [abs_div, Nat.abs_ofNat, abs_pow, abs_pow]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hJτ]
  rw [hsq, hcub] at hstep
  calc
    |(1 + (τ ^ 2 / 4) • A τ).det / (1 + (τ ^ 2 / 4) • B τ).det -
        (1 + (τ ^ 2 / 4) * (A τ - B τ).trace +
          (τ ^ 4 / 32) * (((B τ - A τ).trace) ^ 2 + (B τ ^ 2 - A τ ^ 2).trace))|
      ≤ C * (|τ ^ 6| / 64) := hstep
    _ = C / 64 * |τ ^ 6| := by ring

private lemma contDiff_dmmForce_quarticPotential (d : ℕ) :
    ContDiff ℝ ⊤ (Function.uncurry (dmmForce (quarticPotential d))) := by
  have heq : Function.uncurry (dmmForce (quarticPotential d)) =
      fun pq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d,
          ((1 / 2 : ℝ) * ((pq.1 i) ^ 2 + (pq.2 i) ^ 2) * (pq.1 i + pq.2 i)) •
            EuclideanSpace.single i 1 := by
    ext ⟨Q, q⟩ j
    rw [Function.uncurry_apply_pair, dmmForce_quarticPotential_apply]
    simp [Pi.single_apply]
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ?_
  have h1 : ContDiff ℝ ⊤ (fun pq : PhaseSpace[d] ↦ pq.1 i) :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst
  have h2 : ContDiff ℝ ⊤ (fun pq : PhaseSpace[d] ↦ pq.2 i) :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      contDiff_snd
  exact (((contDiff_const.mul (h1.pow 2 |>.add (h2.pow 2))).mul (h1.add h2))).smul contDiff_const

private lemma differentiableAt_uncurry_dmmForce_quarticPotential {d : ℕ}
    (Q q : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (Function.uncurry (dmmForce (quarticPotential d))) (Q, q) :=
  (contDiff_dmmForce_quarticPotential d).differentiable (by simp) (Q, q)

private lemma differentiableAt_dmmForce_quarticPotential_left {d : ℕ}
    (Q q : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun Q' ↦ dmmForce (quarticPotential d) Q' q) Q :=
  DifferentiableAt.comp (g := Function.uncurry (dmmForce (quarticPotential d)))
    (f := fun Q' ↦ (Q', q)) Q (differentiableAt_uncurry_dmmForce_quarticPotential Q q)
    (differentiableAt_id.prodMk (differentiableAt_const q))

private lemma differentiableAt_dmmForce_quarticPotential_right {d : ℕ}
    (Q q : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun q' ↦ dmmForce (quarticPotential d) Q q') q :=
  DifferentiableAt.comp (g := Function.uncurry (dmmForce (quarticPotential d)))
    (f := fun q' ↦ (Q, q')) q (differentiableAt_uncurry_dmmForce_quarticPotential Q q)
    ((differentiableAt_const Q).prodMk differentiableAt_id)

private lemma quartic1D_dmm_step_spec (τ : ℝ) :
    let z₀ : PhaseSpace[1] := (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    let Q := (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1 0
    Q + (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) = 1 + τ := by
  intro z₀ Q
  have hstep := isDMMStep_dmmMap_one_quarticPotential 1 τ z₀
  rw [isDMMStep_one_quarticPotential_iff] at hstep
  obtain ⟨hQ, hP⟩ := hstep 0
  have hz1 : z₀.1.ofLp 0 = 1 := rfl
  change Q = z₀.1.ofLp 0 +
    τ / 2 * ((dmmMap 1 (quarticPotential 1) τ z₀).2.ofLp 0 + z₀.2.ofLp 0) at hQ
  rw [hP, hz1] at hQ
  dsimp only [Q] at hQ ⊢
  linarith

private lemma quartic1D_dmm_step_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10) :
    let z₀ : PhaseSpace[1] := (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    let Q := (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1 0
    (4 : ℝ) / 5 ≤ Q ∧ Q ≤ 6 / 5 ∧ τ / 2 ≤ Q - 1 := by
  intro z₀ Q
  have heq : Q + (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) = 1 + τ := quartic1D_dmm_step_spec τ
  have hQ_ge : (4 : ℝ) / 5 ≤ Q := by
    by_contra hlt
    push Not at hlt
    have h1 : Q + 1 < 9 / 5 := by linarith
    have h2 : 0 ≤ Q + 1 := by
      by_contra hneg
      push Not at hneg
      have hnonpos : (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      linarith
    have h3 : Q ^ 2 + 1 < 4 := by nlinarith
    have h4 : (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) ≤ (1 / 800) * 4 * (9 / 5) := by
      have hτsq : τ ^ 2 / 8 ≤ 1 / 800 := by nlinarith
      exact mul_le_mul (mul_le_mul hτsq h3.le (by positivity) (by positivity)) h1.le h2
        (by positivity)
    linarith
  have hQ_le : Q ≤ 6 / 5 := by
    have hnonneg : 0 ≤ (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) := by
      have hQp1 : 0 ≤ Q + 1 := by linarith
      positivity
    linarith
  have hQ_sub : τ / 2 ≤ Q - 1 := by
    have h1 : Q + 1 ≤ 11 / 5 := by linarith
    have h2 : Q ^ 2 + 1 ≤ 61 / 25 := by nlinarith
    have h3 : (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) ≤ (τ ^ 2 / 8) * (61 / 25) * (11 / 5) := by
      have hQp1 : 0 ≤ Q + 1 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 hQp1 (by positivity)
    have h4 : (τ ^ 2 / 8) * (61 / 25) * (11 / 5) ≤ τ / 2 := by nlinarith
    linarith
  exact ⟨hQ_ge, hQ_le, hQ_sub⟩

private lemma quartic1D_partialJacobians (τ : ℝ) :
    let z₀ : PhaseSpace[1] := (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    let Q := (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1 0
    partialJacobianRight (dmmForce (quarticPotential 1))
        (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1 z₀.1 0 0 =
      (1 / 2 : ℝ) * (3 + 2 * Q + Q ^ 2) ∧
    partialJacobianLeft (dmmForce (quarticPotential 1))
        (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1 z₀.1 0 0 =
      (1 / 2 : ℝ) * (3 * Q ^ 2 + 2 * Q + 1) := by
  intro z₀ Q
  let Qvec := (dmmMap (1 : Matrix (Fin 1) (Fin 1) ℝ) (quarticPotential 1) τ z₀).1
  have hR_diff : DifferentiableAt ℝ (fun q' ↦ dmmForce (quarticPotential 1) Qvec q') z₀.1 :=
    differentiableAt_dmmForce_quarticPotential_right Qvec z₀.1
  have hR_has : HasDerivAt (fun t : ℝ ↦
      dmmForce (quarticPotential 1) Qvec (WithLp.toLp 2 (Function.update z₀.1.ofLp 0 t)) 0)
      ((1 / 2 : ℝ) * (3 + 2 * Q + Q ^ 2)) (z₀.1 0) := by
    have hfun : (fun t : ℝ ↦
        dmmForce (quarticPotential 1) Qvec (WithLp.toLp 2 (Function.update z₀.1.ofLp 0 t)) 0) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (Q ^ 2 + t ^ 2) * (Q + t) := by
      ext t
      rw [dmmForce_quarticPotential_apply]
      simp [Q, Qvec]
    rw [hfun]
    have hd := (((hasDerivAt_pow 2 (z₀.1 0)).const_add (Q ^ 2)).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_id (z₀.1 0)).const_add Q)
    convert hd using 1
    · ext t; simp [Pi.mul_apply]
    · have hz1 : z₀.1 0 = 1 := rfl
      simp [hz1]; ring
  have hL_diff : DifferentiableAt ℝ (fun Q' ↦ dmmForce (quarticPotential 1) Q' z₀.1) Qvec :=
    differentiableAt_dmmForce_quarticPotential_left Qvec z₀.1
  have hL_has : HasDerivAt (fun t : ℝ ↦
      dmmForce (quarticPotential 1) (WithLp.toLp 2 (Function.update Qvec.ofLp 0 t)) z₀.1 0)
      ((1 / 2 : ℝ) * (3 * Q ^ 2 + 2 * Q + 1)) Q := by
    have hfun : (fun t : ℝ ↦
        dmmForce (quarticPotential 1) (WithLp.toLp 2 (Function.update Qvec.ofLp 0 t)) z₀.1 0) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + 1 ^ 2) * (t + 1) := by
      ext t
      rw [dmmForce_quarticPotential_apply]
      simp [z₀]
    rw [hfun]
    have hd := (((hasDerivAt_pow 2 Q).add_const (1 ^ 2)).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_id Q).add_const 1)
    convert hd using 1
    · ext t; simp [Pi.mul_apply]
    · simp; ring
  have hR_eq : partialJacobianRight (dmmForce (quarticPotential 1)) Qvec z₀.1 0 0 =
      (1 / 2 : ℝ) * (3 + 2 * Q + Q ^ 2) := by
    rw [partialJacobianRight_apply hR_diff 0 0]
    exact hR_has.deriv
  have hL_eq : partialJacobianLeft (dmmForce (quarticPotential 1)) Qvec z₀.1 0 0 =
      (1 / 2 : ℝ) * (3 * Q ^ 2 + 2 * Q + 1) := by
    rw [partialJacobianLeft_apply hL_diff 0 0]
    exact hL_has.deriv
  exact ⟨hR_eq, hL_eq⟩

/-- Disproof of the printed $\tau^4/32$ sign in the preprint / `SI Appendix` Jacobian expansion:
for $d = 1$, $M = I$, $U(q) = \frac{1}{4}q^4$, and $z_0 = (1, 1)$, the printed expression with
$\mathrm{Tr}(A(\tau)^2 - B(\tau)^2)$ differs from $\det D\Psi_D(z_0)$ by at least
$\frac{1}{4}\tau^5$ on $\tau \in (0, \delta)$, so the remainder is not $O(\tau^6)$ as
$\tau \to 0$. -/
theorem not_jacExp_paper_sign :
    let z₀ : PhaseSpace[1] := (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let U := quarticPotential 1
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦
      M⁻¹ * partialJacobianRight (dmmForce U) (dmmMap M U τ z₀).1 z₀.1
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ ↦
      M⁻¹ * partialJacobianLeft (dmmForce U) (dmmMap M U τ z₀).1 z₀.1
    ¬ ((fun τ : ℝ ↦
        (1 + (τ ^ 2 / 4) • A τ).det / (1 + (τ ^ 2 / 4) • B τ).det -
          (1 + (τ ^ 2 / 4) * (A τ - B τ).trace +
            (τ ^ 4 / 32) * (((B τ - A τ).trace) ^ 2 + (A τ ^ 2 - B τ ^ 2).trace))) =O[𝓝 0]
        fun τ ↦ τ ^ 6) := by
  intro z₀ M U A B hwrong
  have hAB_bdd : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i j : Fin 1, |A τ i j| ≤ 40 ∧ |B τ i j| ≤ 40 := by
    have h0 : |(0 : ℝ)| < 1 / 10 := by norm_num
    refine Filter.Eventually.mono (IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) h0)
      fun τ hτ i j ↦ ?_
    fin_cases i; fin_cases j
    change |A τ 0 0| ≤ 40 ∧ |B τ 0 0| ≤ 40
    let Q := (dmmMap M U τ z₀).1 0
    have hQ_bound : |Q| ≤ 2 := by
      have heq : Q + (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) = 1 + τ := quartic1D_dmm_step_spec τ
      rcases le_or_gt (-1) Q with hge | hlt
      · have hQp1 : 0 ≤ Q + 1 := by linarith
        have hnonneg : 0 ≤ (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) := by positivity
        rw [abs_le]
        have hτle : |τ| ≤ 1 / 10 := hτ.le
        rw [abs_le] at hτle
        constructor <;> linarith
      · exfalso
        have h1 : Q + 1 < 0 := by linarith
        have h2 : (τ ^ 2 / 8) * (Q ^ 2 + 1) * (Q + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h1.le
        have hτle : |τ| ≤ 1 / 10 := hτ.le
        rw [abs_le] at hτle
        linarith
    obtain ⟨hA00, hB00⟩ := quartic1D_partialJacobians τ
    have hA' : A τ 0 0 = (1 / 2 : ℝ) * (3 + 2 * Q + Q ^ 2) := by
      dsimp only [A, M, U]; rw [inv_one, one_mul]; exact hA00
    have hB' : B τ 0 0 = (1 / 2 : ℝ) * (3 * Q ^ 2 + 2 * Q + 1) := by
      dsimp only [B, M, U]; rw [inv_one, one_mul]; exact hB00
    rw [abs_le] at hQ_bound
    rw [hA', hB']
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith
  have hright := isBigO_det_fderiv_dmmMap hAB_bdd (Eventually.of_forall fun _ ↦ rfl)
  have hdiff : (fun τ : ℝ ↦
      (τ ^ 4 / 32) * ((A τ ^ 2 - B τ ^ 2).trace - (B τ ^ 2 - A τ ^ 2).trace)) =O[𝓝 0]
      fun τ ↦ τ ^ 6 := by
    refine (hright.sub hwrong).congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
    ring
  obtain ⟨C, hC⟩ := hdiff.bound
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hC
  let τ : ℝ := min (1 / 10) (min (δ / 2) (1 / (4 * (|C| + 1))))
  have hτ0 : 0 < τ := by
    refine lt_min (by norm_num) (lt_min (half_pos hδ) ?_)
    positivity
  have hτ1 : τ ≤ 1 / 10 := min_le_left _ _
  have hτ_ball : dist τ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hτ_C : |C| * τ < 1 / 4 := by
    have hle : τ ≤ 1 / (4 * (|C| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos1 : 0 < |C| + 1 := by positivity
    have hmul : |C| * τ ≤ |C| * (1 / (4 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg C)
    have hlt1 : |C| * (1 / (4 * (|C| + 1))) < 1 / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hbound :
      |(τ ^ 4 / 32) * ((A τ ^ 2 - B τ ^ 2).trace - (B τ ^ 2 - A τ ^ 2).trace)| ≤ C * |τ ^ 6| := by
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hδ_ball hτ_ball
  obtain ⟨hQ_ge, _, hQ_sub⟩ := quartic1D_dmm_step_bounds hτ0 hτ1
  obtain ⟨hA00, hB00⟩ := quartic1D_partialJacobians τ
  let Q := (dmmMap M U τ z₀).1 0
  have hA' : A τ 0 0 = (1 / 2 : ℝ) * (3 + 2 * Q + Q ^ 2) := by
    dsimp only [A, M, U]; rw [inv_one, one_mul]; exact hA00
  have hB' : B τ 0 0 = (1 / 2 : ℝ) * (3 * Q ^ 2 + 2 * Q + 1) := by
    dsimp only [B, M, U]; rw [inv_one, one_mul]; exact hB00
  have htr : (A τ ^ 2 - B τ ^ 2).trace - (B τ ^ 2 - A τ ^ 2).trace =
      -4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1) := by
    simp only [Matrix.trace_sub, Matrix.trace_fin_one, sq, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hA', hB']
    ring
  have hQm1_nonneg : 0 ≤ Q - 1 := by linarith
  have hQp1_nonneg : 0 ≤ Q + 1 := by linarith
  have hlower : (1 / 4 : ℝ) * τ ^ 5 ≤
      |(τ ^ 4 / 32) * ((A τ ^ 2 - B τ ^ 2).trace - (B τ ^ 2 - A τ ^ 2).trace)| := by
    rw [htr]
    have hprod_nonneg : 0 ≤ (1 / 8 : ℝ) * τ ^ 4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1) := by
      positivity
    have habs_eq :
        |(τ ^ 4 / 32) * (-4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1))| =
          (1 / 8 : ℝ) * τ ^ 4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1) := by
      have hneg_eq :
          (τ ^ 4 / 32) * (-4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1)) =
            -((1 / 8 : ℝ) * τ ^ 4 * (Q - 1) * (Q + 1) * (Q ^ 2 + Q + 1)) := by ring
      rw [hneg_eq, abs_neg, abs_of_nonneg hprod_nonneg]
    rw [habs_eq]
    have hQp1 : (9 : ℝ) / 5 ≤ Q + 1 := by linarith
    have hQquad : (61 : ℝ) / 25 ≤ Q ^ 2 + Q + 1 := by nlinarith
    have h1 : (1 / 8 : ℝ) * τ ^ 4 * (τ / 2) ≤ (1 / 8 : ℝ) * τ ^ 4 * (Q - 1) :=
      mul_le_mul_of_nonneg_left hQ_sub (by positivity)
    have h2 : ((1 / 8 : ℝ) * τ ^ 4 * (τ / 2)) * (9 / 5) ≤
        ((1 / 8 : ℝ) * τ ^ 4 * (Q - 1)) * (Q + 1) :=
      mul_le_mul h1 hQp1 (by positivity) (by positivity)
    have h3 : (((1 / 8 : ℝ) * τ ^ 4 * (τ / 2)) * (9 / 5)) * (61 / 25) ≤
        (((1 / 8 : ℝ) * τ ^ 4 * (Q - 1)) * (Q + 1)) * (Q ^ 2 + Q + 1) :=
      mul_le_mul h2 hQquad (by positivity) (by positivity)
    linarith
  have hupper :
      |(τ ^ 4 / 32) * ((A τ ^ 2 - B τ ^ 2).trace - (B τ ^ 2 - A τ ^ 2).trace)| <
        (1 / 4 : ℝ) * τ ^ 5 := by
    rw [abs_pow, abs_of_pos hτ0] at hbound
    have hpow6 : τ ^ 6 = τ * τ ^ 5 := by ring
    rw [hpow6] at hbound
    have hC_le : C * (τ * τ ^ 5) ≤ (|C| * τ) * τ ^ 5 := by
      have : C ≤ |C| := le_abs_self C
      have : 0 ≤ τ * τ ^ 5 := by positivity
      nlinarith
    have hlt4 : (|C| * τ) * τ ^ 5 < (1 / 4 : ℝ) * τ ^ 5 := by
      have : 0 < τ ^ 5 := by positivity
      nlinarith
    linarith
  linarith

end DeterminantExpansionInTau

/-! ### 3. Multi-Step DMM Stationarity and Acceptance Bounds (`CHMC-main.tex`, Corollary 1) -/

section MultiStepDMMStationarity

/-- Smoothness `ContDiff ℝ n (Ψ^[N])` of the $N$-fold iterate of a $C^n$ map. -/
theorem contDiff_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {Ψ : E → E} (hΨ : ContDiff ℝ n Ψ) (N : ℕ) :
    ContDiff ℝ n (Ψ^[N]) := by
  induction N with
  | zero => simpa using contDiff_id
  | succ N ih =>
    rw [Function.iterate_succ']
    exact hΨ.comp ih

/-- Chain-rule product formula for the Jacobian determinant of the $N$-fold iterate $\Psi^N$:
$$\det D(\Psi^N)(z) = \prod_{k=0}^{N-1} \det D\Psi(\Psi^k(z)).$$ -/
theorem det_fderiv_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → E} (hΨ : ContDiff ℝ 1 Ψ) (N : ℕ) (z : E) :
    (fderiv ℝ (Ψ^[N]) z).det = ∏ k ∈ Finset.range N, (fderiv ℝ Ψ (Ψ^[k] z)).det := by
  induction N with
  | zero =>
    simp only [Function.iterate_zero, fderiv_id, Finset.range_zero, Finset.prod_empty]
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    exact LinearMap.det_id
  | succ N ih =>
    rw [Function.iterate_succ',
      fderiv_comp z ((hΨ.differentiable one_ne_zero) _)
        (((contDiff_iterate hΨ N).differentiable one_ne_zero) _)]
    have hdet_comp :
        ((fderiv ℝ Ψ (Ψ^[N] z)).comp (fderiv ℝ (Ψ^[N]) z)).det =
          (fderiv ℝ Ψ (Ψ^[N] z)).det * (fderiv ℝ (Ψ^[N]) z).det := by
      change LinearMap.det
        ((fderiv ℝ Ψ (Ψ^[N] z)).toLinearMap.comp (fderiv ℝ (Ψ^[N]) z).toLinearMap) = _
      exact LinearMap.det_comp _ _
    rw [hdet_comp, ih, Finset.prod_range_succ, mul_comm]

/-- Positivity of $\det D(\Psi^N)$ everywhere whenever $\Psi$ is $C^1$ and $\det D\Psi > 0$
everywhere. -/
theorem det_fderiv_iterate_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ψ : E → E} (hΨ : ContDiff ℝ 1 Ψ)
    (hpos : ∀ z, 0 < (fderiv ℝ Ψ z).det) (N : ℕ) (z : E) :
    0 < (fderiv ℝ (Ψ^[N]) z).det := by
  rw [det_fderiv_iterate hΨ N z]
  exact Finset.prod_pos fun k _ ↦ hpos _

/-- Almost-everywhere $O(|\tau|^{2(m+1)})$ stationarity error bound for CHMC using the $N$-step
DMM proposal $\Psi_D^N$ (`CHMC-main.tex`, Corollary 1, lines 124–126). -/
theorem ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le {d m N : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {c : Fin m → PhaseSpace[d] → ℝ} {ε π : PhaseSpace[d] → ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z)
    (hΨ : ContDiff ℝ 1 (dmmMap M U τ))
    (hJΨN : MemLp (fun z ↦ fderiv ℝ ((dmmMap M U τ)^[N]) z) ⊤ volume)
    (hc : ∀ k, MemLp (c k) ⊤ volume) (hε : MemLp ε ⊤ volume)
    (hdet : ∀ z, (fderiv ℝ ((dmmMap M U τ)^[N]) z).det =
      chmcApproxDet m 2 c τ z + ε z * τ ^ ((m + 1) * 2))
    (hpos : ∀ z, 0 < (fderiv ℝ (dmmMap M U τ) z).det)
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    Integrable (chmcPushforwardDensity ((dmmMap M U τ)^[N]) π (chmcApproxDet m 2 c τ)) volume ∧
      MemLp (chmcStationarityConstEssSup ((dmmMap M U τ)^[N]) π ε) ⊤ volume ∧
      ∀ᵐ z' ∂volume,
        |chmcPushforwardDensity ((dmmMap M U τ)^[N]) π (chmcApproxDet m 2 c τ) z' - π z'| ≤
          chmcStationarityConstEssSup ((dmmMap M U τ)^[N]) π ε z' * |τ| ^ ((m + 1) * 2) :=
  ae_abs_chmcPushforwardDensity_sub_le
    (momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate huniq N)
    (contDiff_iterate hΨ N) hJΨN hc hε hdet (det_fderiv_iterate_pos hΨ hpos N)
    hπ_int hπ_bdd hπ_nonneg hπ_symm

/-- Asymptotic $\tau \to 0$ stationarity error bound $O(|\tau|^{2(m+1)})$ for CHMC using the
$N$-step DMM proposal $\Psi_D^N$ (`CHMC-main.tex`, Corollary 1, lines 124–126):
positivity of $\det D(\Psi_D^N)$ holds automatically for all sufficiently small $\tau$ and the
error bound holds with a uniform $\tau$-independent constant $K \ge 0$. -/
theorem eventually_ae_abs_chmcPushforwardDensity_iterate_dmmMap_sub_le {d m N : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : ℝ → Fin m → PhaseSpace[d] → ℝ} {ε : ℝ → PhaseSpace[d] → ℝ} {π : PhaseSpace[d] → ℝ}
    (huniq : ∀ᶠ τ in 𝓝 0, ∀ z, ∃! Z, IsDMMStep M U τ z Z)
    (hΨ : ∀ᶠ τ in 𝓝 0, ContDiff ℝ 1 (dmmMap M U τ))
    (hJΨN : ∀ᶠ τ in 𝓝 0, MemLp (fun z ↦ fderiv ℝ ((dmmMap M U τ)^[N]) z) ⊤ volume)
    (hc : ∀ᶠ τ in 𝓝 0, ∀ k, MemLp (c τ k) ⊤ volume)
    (hε : ∀ᶠ τ in 𝓝 0, MemLp (ε τ) ⊤ volume)
    (hbdd : ∃ R : ℝ, ∀ᶠ τ in 𝓝 0,
      (∀ k, (eLpNormEssSup (c τ k) volume).toReal ≤ R) ∧
        (eLpNormEssSup (ε τ) volume).toReal ≤ R)
    (hdet : ∀ᶠ τ in 𝓝 0, ∀ z,
      (fderiv ℝ ((dmmMap M U τ)^[N]) z).det =
        chmcApproxDet m 2 (c τ) τ z + ε τ z * τ ^ ((m + 1) * 2))
    (hπ_int : Integrable π volume) (hπ_bdd : MemLp π ⊤ volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝 (0 : ℝ),
      (∀ z, 0 < (fderiv ℝ ((dmmMap M U τ)^[N]) z).det) ∧
        (∀ᵐ z ∂volume, 0 ≤ chmcApproxDet m 2 (c τ) τ z) ∧
        Integrable
          (chmcPushforwardDensity ((dmmMap M U τ)^[N]) π (chmcApproxDet m 2 (c τ) τ)) volume ∧
        ∀ᵐ z' ∂volume,
          |chmcPushforwardDensity ((dmmMap M U τ)^[N]) π (chmcApproxDet m 2 (c τ) τ) z' - π z'| ≤
            K * |τ| ^ ((m + 1) * 2) :=
  eventually_ae_abs_chmcPushforwardDensity_nat_sub_le (by omega : 1 ≤ 2)
    (huniq.mono fun _ h ↦ momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate h N)
    (hΨ.mono fun _ h ↦ contDiff_iterate h N)
    hJΨN hc hε hbdd hdet hπ_int hπ_bdd hπ_nonneg hπ_symm

/-- Exact stationarity of CHMC using the $N$-step DMM proposal $\Psi_D^N$ and the full Jacobian
determinant $J_\infty(z) = \det D(\Psi_D^N)(z)$ (`CHMC-main.tex`, Section 1; `SI.pdf`, Section A).
-/
theorem invariant_chmcTransitionKernel_iterate_dmmMap_of_eq_det {d N : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {U : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ}
    {π : PhaseSpace[d] → ℝ}
    (huniq : ∀ z, ∃! Z, IsDMMStep M U τ z Z)
    (hΨ : ContDiff ℝ 1 (dmmMap M U τ))
    (hpos : ∀ z, 0 < (fderiv ℝ (dmmMap M U τ) z).det)
    (hπ_meas : Measurable π) (hπ_int : Integrable π volume)
    (hπ_nonneg : ∀ z, 0 ≤ π z) (hπ_symm : π ∘ momentumFlip = π) :
    Kernel.Invariant
      (chmcTransitionKernel ((dmmMap M U τ)^[N]) momentumFlip π
        (fun z ↦ (fderiv ℝ ((dmmMap M U τ)^[N]) z).det))
      (volume.withDensity fun z ↦ ENNReal.ofReal (π z)) :=
  invariant_chmcTransitionKernel_of_eq_det
    (momentumFlip_comp_iterate_dmmMap_comp_momentumFlip_comp_iterate huniq N)
    (contDiff_iterate hΨ N) (det_fderiv_iterate_pos hΨ hpos N)
    hπ_meas hπ_int hπ_nonneg hπ_symm fun _ ↦ rfl

/-- Triangle-inequality propagation of a one-step energy tolerance $|H(\Psi(w)) - H(w)| \le \delta$
to an $N$-step trajectory: $|H(\Psi^N(z)) - H(z)| \le N\delta$. -/
theorem abs_sub_iterate_le_of_step_le {α : Type*} (H : α → ℝ) (Ψ : α → α) {δ : ℝ}
    (hstep : ∀ w, |H (Ψ w) - H w| ≤ δ) (N : ℕ) (z : α) :
    |H (Ψ^[N] z) - H z| ≤ N * δ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    have htri : |H (Ψ (Ψ^[N] z)) - H z| ≤
        |H (Ψ (Ψ^[N] z)) - H (Ψ^[N] z)| + |H (Ψ^[N] z) - H z| :=
      abs_sub_le _ _ _
    have h1 := hstep (Ψ^[N] z)
    linarith

/-- Lower bound on the CHMC acceptance rate $\alpha(z)$ (`CHMC-main.tex`, Corollary 1,
lines 124–126): when $\pi(w) = e^{-H(w)}$, $H(\Psi^N(z)) - H(z) \le N\delta$, and
$J_m^N(z) \ge 0$, we have $\min(1, e^{-N\delta} J_m^N(z)) \le \alpha(z)$. -/
theorem le_chmcAcceptRate_of_energy_tol {Z : Type*} (H : Z → ℝ) (Ψ : Z → Z)
    (J : Z → ℝ) (N : ℕ) (δ : ℝ) (z : Z)
    (hH : H (Ψ^[N] z) - H z ≤ N * δ) (hJ : 0 ≤ J z) :
    min 1 (Real.exp (-(N * δ)) * J z) ≤
      chmcAcceptRate (Ψ^[N]) (fun w ↦ Real.exp (-H w)) J z := by
  rw [chmcAcceptRate_def, ← Real.exp_sub]
  have hexp : Real.exp (-(N * δ)) ≤ Real.exp (-H (Ψ^[N] z) - -H z) := by
    rw [Real.exp_le_exp]
    linarith
  exact min_le_min_left 1 (mul_le_mul_of_nonneg_right hexp hJ)

/-- Clamped $[0, 1]$-valued CHMC acceptance probability lower bound under energy tolerance $\delta$
and $J_m^N(z) \ge 0$ (`CHMC-main.tex`, Corollary 1, lines 124–126). -/
theorem le_chmcClampedAcceptProb_of_energy_tol {Z : Type*} (H : Z → ℝ) (Ψ : Z → Z)
    (J : Z → ℝ) (N : ℕ) (δ : ℝ) (z : Z)
    (hH : H (Ψ^[N] z) - H z ≤ N * δ) (hJ : 0 ≤ J z) :
    min 1 (Real.exp (-(N * δ)) * J z) ≤
      chmcClampedAcceptProb (Ψ^[N]) (fun w ↦ Real.exp (-H w)) J z :=
  (le_chmcAcceptRate_of_energy_tol H Ψ J N δ z hH hJ).trans (le_max_right 0 _)

/-- Gradient-free CHMC ($J_0^N \equiv 1$, `CHMC-main.tex`, line 131) acceptance lower bound
$\min(1, e^{-N\delta}) \le \alpha_{J_0}(z)$ whenever $H(\Psi^N(z)) - H(z) \le N\delta$. -/
theorem le_chmcAcceptRate_gradientFree {Z : Type*} (H : Z → ℝ) (Ψ : Z → Z)
    (N : ℕ) (δ : ℝ) (z : Z) (hH : H (Ψ^[N] z) - H z ≤ N * δ) :
    min 1 (Real.exp (-(N * δ))) ≤
      chmcAcceptRate (Ψ^[N]) (fun w ↦ Real.exp (-H w)) (fun _ ↦ 1) z := by
  simpa using le_chmcAcceptRate_of_energy_tol H Ψ (fun _ ↦ 1) N δ z hH zero_le_one

/-- For the exact DMM map `dmmMap M U τ` with symmetric mass matrix $M$, Gradient-free CHMC
($J_0^N \equiv 1$) achieves unit acceptance rate $\alpha_{J_0}(z) = 1$ everywhere. -/
theorem chmcAcceptRate_gradientFree_dmmMap_eq_one {d N : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (U : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : PhaseSpace[d]) :
    chmcAcceptRate ((dmmMap M U τ)^[N])
        (fun w ↦ Real.exp (-separableHamiltonian M U w)) (fun _ ↦ 1) z = 1 := by
  apply le_antisymm (chmcAcceptRate_le_one _ _ _ _)
  have hH : separableHamiltonian M U ((dmmMap M U τ)^[N] z) - separableHamiltonian M U z ≤
      (N : ℝ) * 0 := by
    rw [separableHamiltonian_iterate_dmmMap hM, sub_self, mul_zero]
  simpa using le_chmcAcceptRate_gradientFree (separableHamiltonian M U) (dmmMap M U τ) N 0 z hH

end MultiStepDMMStationarity

/-! ### 4. Quartic Generalized Gaussian Joint Instantiation (`CHMC-main.tex`, line 169) -/

section QuarticJointInstantiation

/-- Left partial Jacobian $D_{\boldsymbol{Q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ of
the DMM force for the quartic potential $U(\boldsymbol{q}) = \frac{1}{4}\sum_i q_i^4$: diagonal
matrix with entries $\frac{1}{2}(3 Q_i^2 + 2 Q_i q_i + q_i^2)$. -/
theorem partialJacobianLeft_dmmForce_quarticPotential (d : ℕ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianLeft (dmmForce (quarticPotential d)) Q q =
      Matrix.diagonal fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2) := by
  ext i j
  have hdiff : DifferentiableAt ℝ (fun Q' ↦ dmmForce (quarticPotential d) Q' q) Q :=
    differentiableAt_dmmForce_quarticPotential_left Q q
  rw [partialJacobianLeft_apply hdiff]
  rcases eq_or_ne i j with rfl | hne
  · simp only [Matrix.diagonal_apply_eq]
    have hfun : (fun t : ℝ ↦
        dmmForce (quarticPotential d) (WithLp.toLp 2 (Function.update Q.ofLp i t)) q i) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + (q i) ^ 2) * (t + q i) := by
      ext t
      rw [dmmForce_quarticPotential_apply]
      simp
    rw [hfun]
    have hd := (((hasDerivAt_pow 2 (Q i)).add_const ((q i) ^ 2)).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_id (Q i)).add_const (q i))
    have hd' : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + (q i) ^ 2) * (t + q i))
        ((1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2)) (Q i) := by
      convert hd using 1
      · ext t; simp [Pi.mul_apply]
      · simp; ring
    exact hd'.deriv
  · rw [Matrix.diagonal_apply_ne _ hne]
    have hfun : (fun t : ℝ ↦
        dmmForce (quarticPotential d) (WithLp.toLp 2 (Function.update Q.ofLp j t)) q i) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) * ((Q i) ^ 2 + (q i) ^ 2) * (Q i + q i) := by
      ext t
      rw [dmmForce_quarticPotential_apply]
      simp [hne]
    rw [hfun, deriv_const]

/-- Right partial Jacobian $D_{\boldsymbol{q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})$ of
the DMM force for the quartic potential $U(\boldsymbol{q}) = \frac{1}{4}\sum_i q_i^4$: diagonal
matrix with entries $\frac{1}{2}(3 q_i^2 + 2 q_i Q_i + Q_i^2)$. -/
theorem partialJacobianRight_dmmForce_quarticPotential (d : ℕ)
    (Q q : EuclideanSpace ℝ (Fin d)) :
    partialJacobianRight (dmmForce (quarticPotential d)) Q q =
      Matrix.diagonal fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (q i) ^ 2 + 2 * (q i) * (Q i) + (Q i) ^ 2) := by
  have hswap : (fun q' ↦ dmmForce (quarticPotential d) Q q') =
      fun q' ↦ dmmForce (quarticPotential d) q' Q :=
    funext fun q' ↦ (dmmForce_swap (quarticPotential d) Q q').symm
  rw [partialJacobianRight_def, hswap, ← partialJacobianLeft_def,
    partialJacobianLeft_dmmForce_quarticPotential]

/-- Strict positivity of
$\det\bigl(I + s D_{\boldsymbol{Q}}\boldsymbol{F}(\boldsymbol{Q}, \boldsymbol{q})\bigr)$ for the
quartic potential whenever $s \ge 0$. -/
theorem det_one_add_smul_partialJacobianLeft_quarticPotential_pos (d : ℕ)
    (Q q : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs : 0 ≤ s) :
    0 < (1 + s • partialJacobianLeft (dmmForce (quarticPotential d)) Q q).det := by
  rw [partialJacobianLeft_dmmForce_quarticPotential]
  have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) +
      s • Matrix.diagonal (fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2)) =
      Matrix.diagonal fun i : Fin d ↦
        1 + s * ((1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2)) := by
    ext i j
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne]
  rw [hdiag, Matrix.det_diagonal]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hquad : 0 ≤ 3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2 := by
    have : 3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2 =
        (Q i + q i) ^ 2 + 2 * (Q i) ^ 2 := by ring
    rw [this]; positivity
  have : 0 ≤ s * ((1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (q i) + (q i) ^ 2)) := by positivity
  linarith

/-- Global $C^\infty$ smoothness of the DMM map on the quartic generalized Gaussian benchmark
($M = I$, $U(\boldsymbol{q}) = \frac{1}{4}\sum_{i=1}^d q_i^4$, `CHMC-main.tex`, line 169)
for every dimension $d \in \mathbb{N}$ and step size $\tau \in \mathbb{R}$. -/
theorem contDiff_dmmMap_one_quarticPotential (d : ℕ) (τ : ℝ) :
    ContDiff ℝ ⊤ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ) := by
  refine contDiff_dmmMap le_top (existsUnique_isDMMStep_one_quarticPotential d τ)
    (contDiff_dmmForce_quarticPotential d) fun Q q ↦ ?_
  rw [inv_one, one_mul]
  exact (det_one_add_smul_partialJacobianLeft_quarticPotential_pos d Q q (by positivity)).ne'

/-- Exact closed-form Jacobian determinant of `dmmMap 1 (quarticPotential d) τ` at every
$z = (\boldsymbol{q}, \boldsymbol{p}) \in \mathbb{R}^{2d}$ (`SI.pdf`, Section L, Eq. (38)):
$$\det D\Psi_D(z) = \prod_{i=1}^d
  \frac{1 + \frac{\tau^2}{8}(3 q_i^2 + 2 q_i Q_i + Q_i^2)}
       {1 + \frac{\tau^2}{8}(3 Q_i^2 + 2 Q_i q_i + q_i^2)},$$
where $\boldsymbol{Q} = (\Psi_D(z))_1$. -/
theorem det_fderiv_dmmMap_one_quarticPotential (d : ℕ) (τ : ℝ) (z : PhaseSpace[d]) :
    let Q := (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z).1
    (fderiv ℝ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ) z).det =
      ∏ i : Fin d,
        (1 + (τ ^ 2 / 8) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2)) /
          (1 + (τ ^ 2 / 8) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2)) := by
  intro Q
  have hΨ : ContDiff ℝ ⊤ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ) :=
    contDiff_dmmMap_one_quarticPotential d τ
  have hF : DifferentiableAt ℝ (Function.uncurry (dmmForce (quarticPotential d))) (Q, z.1) :=
    differentiableAt_uncurry_dmmForce_quarticPotential Q z.1
  have hdet_ne :
      (1 + (τ ^ 2 / 4) •
        ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
          partialJacobianLeft (dmmForce (quarticPotential d)) Q z.1)).det ≠ 0 := by
    rw [inv_one, one_mul]
    exact (det_one_add_smul_partialJacobianLeft_quarticPotential_pos d Q z.1 (by positivity)).ne'
  rw [det_fderiv_dmmMap
    (Eventually.of_forall fun w ↦ isDMMStep_dmmMap_one_quarticPotential d τ w)
    ((hΨ.differentiable (by simp)) z) hF hdet_ne]
  rw [inv_one, one_mul, one_mul,
    partialJacobianRight_dmmForce_quarticPotential, partialJacobianLeft_dmmForce_quarticPotential]
  have hnum :
      (1 + (τ ^ 2 / 4) • Matrix.diagonal (fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2))).det =
      ∏ i : Fin d, (1 + (τ ^ 2 / 8) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2)) := by
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) + (τ ^ 2 / 4) • Matrix.diagonal (fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2)) =
        Matrix.diagonal fun i : Fin d ↦
          1 + (τ ^ 2 / 8) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2) := by
      ext i j
      rcases eq_or_ne i j with rfl | hne
      · simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        ring
      · simp [hne]
    rw [hdiag, Matrix.det_diagonal]
  have hden :
      (1 + (τ ^ 2 / 4) • Matrix.diagonal (fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2))).det =
      ∏ i : Fin d, (1 + (τ ^ 2 / 8) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2)) := by
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) + (τ ^ 2 / 4) • Matrix.diagonal (fun i : Fin d ↦
        (1 / 2 : ℝ) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2)) =
        Matrix.diagonal fun i : Fin d ↦
          1 + (τ ^ 2 / 8) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2) := by
      ext i j
      rcases eq_or_ne i j with rfl | hne
      · simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        ring
      · simp [hne]
    rw [hdiag, Matrix.det_diagonal]
  rw [hnum, hden, Finset.prod_div_distrib]

/-- Global strict positivity $\det D\Psi_D(z) > 0$ of the DMM map on the quartic generalized
Gaussian benchmark for every dimension $d \in \mathbb{N}$, step size $\tau \in \mathbb{R}$, and
phase-space state $z \in \mathbb{R}^{2d}$. -/
theorem det_fderiv_dmmMap_one_quarticPotential_pos (d : ℕ) (τ : ℝ) (z : PhaseSpace[d]) :
    0 < (fderiv ℝ (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ) z).det := by
  rw [det_fderiv_dmmMap_one_quarticPotential]
  refine Finset.prod_pos fun i _ ↦ ?_
  let Q := (dmmMap (1 : Matrix (Fin d) (Fin d) ℝ) (quarticPotential d) τ z).1
  have h1 : 0 ≤ 3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2 := by
    have : 3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2 =
        (z.1 i + Q i) ^ 2 + 2 * (z.1 i) ^ 2 := by ring
    rw [this]; positivity
  have h2 : 0 ≤ 3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2 := by
    have : 3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2 =
        (Q i + z.1 i) ^ 2 + 2 * (Q i) ^ 2 := by ring
    rw [this]; positivity
  have hnum : 0 < 1 + (τ ^ 2 / 8) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2) := by
    have : 0 ≤ (τ ^ 2 / 8) * (3 * (z.1 i) ^ 2 + 2 * (z.1 i) * (Q i) + (Q i) ^ 2) := by positivity
    linarith
  have hden : 0 < 1 + (τ ^ 2 / 8) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2) := by
    have : 0 ≤ (τ ^ 2 / 8) * (3 * (Q i) ^ 2 + 2 * (Q i) * (z.1 i) + (z.1 i) ^ 2) := by positivity
    linarith
  exact div_pos hnum hden

end QuarticJointInstantiation

end Papers.arxiv_2206_06901
