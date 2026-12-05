module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucy E. Barnes and Andrew N. W. Hone,
"Similarity reductions of peakon equations: the $b$-family", arXiv:2201.00265 (v1),
https://arxiv.org/abs/2201.00265 (DOI: 10.1134/S0040577922080104). Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Papers.arxiv_2201_00265.SimilarityIntegrability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3 (Example 3.3): Camassa–Holm ($b = 2$), Painlevé III, Darboux–Crum, and Toda

Formalization of the general Camassa–Holm ($b = 2$) theory in Section 3, Example 3.3
(lines 876–938) of Lucy E. Barnes and Andrew N. W. Hone, *"Similarity reductions of peakon
equations: the $b$-family"* (`arXiv:2201.00265v1`):
* Painlevé III `(2, a, 0, -1)` reduction,
* Bäcklund transformations $P_\pm$ and their Darboux–Crum Schrödinger derivation
  (`ODE.darbouxPotential`, `ODE.schrodingerOp_darbouxTransform`),
* non-autonomous Hamiltonians $h_\pm$, conjugate momenta, and logarithmic-derivative sum,
* bilinear Toda tau-function equation and its twice-integrated power-law form.

The explicit Table 1 rational solutions and tau functions for
$a \in \{0, \pm 2, \pm 4, \pm 6\}$ are formalized in
`Papers.arxiv_2201_00265.CamassaHolmTable1`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2201_00265

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x := (hf.pow 2).congr_deriv (by ring)

private lemma hasDerivAt_fun_cube {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 3) (3 * (f x) ^ 2 * f') x := (hf.pow 3).congr_deriv (by ring)

/-! ### 3.7 Example 3.3: Camassa–Holm ($b = 2$) and Painlevé III -/

/-- For $b = 2$, the Painlevé-like similarity ODE coincides with Painlevé III
with parameters $(\alpha, \beta, \gamma, \delta) = (2, a, 0, -1)$. -/
theorem chSimilarityRHS_eq_painleveIIIRHS (a Z P P' : ℝ) :
    similarityPainleveLikeRHS 2 a Z P P' = painleveIIIRHS 2 a 0 (-1) Z P P' := by
  rw [similarityPainleveLikeRHS_apply, painleveIIIRHS_apply, Real.rpow_two]; ring

/-- Equivalence between `IsSimilarityPainleveLikeSol 2 a` and `IsPainleveIIISol 2 a 0 (-1)`. -/
theorem chSimilaritySol_iff_painleveIII (a : ℝ) (P : ℝ → ℝ) (S : Set ℝ) :
    IsSimilarityPainleveLikeSol 2 a P S ↔ IsPainleveIIISol 2 a 0 (-1) P S := by
  rw [isSimilarityPainleveLikeSol_iff, isPainleveIIISol_iff]
  constructor <;> intro h Z hZ <;> rcases h Z hZ with ⟨h1, h2, h3, h4, h5⟩ <;>
    exact ⟨h1, h2, h3, h4, by simpa only [chSimilarityRHS_eq_painleveIIIRHS] using h5⟩

/-- Positive Bäcklund transformation $P_+ = \frac{Z(P_Z + 1)}{2 P^2} + \frac{-1 - a}{2 P}$. -/
def chBacklundPos (a Z P P' : ℝ) : ℝ := Z * (P' + 1) / (2 * P ^ 2) + (-1 - a) / (2 * P)

@[simp, grind =]
theorem chBacklundPos_apply (a Z P P' : ℝ) :
    chBacklundPos a Z P P' = Z * (P' + 1) / (2 * P ^ 2) + (-1 - a) / (2 * P) := by rfl

/-- Negative Bäcklund transformation $P_- = \frac{Z(-P_Z + 1)}{2 P^2} + \frac{1 - a}{2 P}$. -/
def chBacklundNeg (a Z P P' : ℝ) : ℝ := Z * (-P' + 1) / (2 * P ^ 2) + (1 - a) / (2 * P)

@[simp, grind =]
theorem chBacklundNeg_apply (a Z P P' : ℝ) :
    chBacklundNeg a Z P P' = Z * (-P' + 1) / (2 * P ^ 2) + (1 - a) / (2 * P) := by rfl

/-- Sign-reflection identity $P_-(a, Z, P, P') = P_+(-a, Z, -P, -P')$. -/
theorem chBacklundNeg_eq_chBacklundPos_neg (a Z P P' : ℝ) :
    chBacklundNeg a Z P P' = chBacklundPos (-a) Z (-P) (-P') := by
  rw [chBacklundNeg_apply, chBacklundPos_apply]; ring

private abbrev chBacklundGen (s a Z P P' : ℝ) : ℝ :=
  Z * (s * P' + 1) / (2 * P ^ 2) + (-s - a) / (2 * P)

private lemma hasDerivAt_chBacklundGen {s a Z : ℝ} (hs : s ^ 2 = 1) {P : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hPd : DifferentiableAt ℝ P Z)
    (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z)) :
    HasDerivAt (fun W ↦ chBacklundGen s a W (P W) (deriv P W))
      (-s * Z * (deriv P Z + s) ^ 2 / (2 * (P Z) ^ 3) +
        (a + s) * (deriv P Z + s) / (2 * (P Z) ^ 2) + s) Z := by
  have h1 := ((hasDerivAt_id' Z).fun_mul ((hdPd.hasDerivAt.const_mul s).add_const 1)).fun_div
    ((hasDerivAt_fun_sq hPd.hasDerivAt).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hP))
  have h2 := (hasDerivAt_const Z (-s - a)).fun_div (hPd.hasDerivAt.const_mul 2)
    (mul_ne_zero two_ne_zero hP)
  refine (h1.fun_add h2).congr_deriv ?_
  rw [hode, painleveIIIRHS_apply]; field_simp [hZ, hP]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

private lemma chBacklundGen_solves {s a Z : ℝ} (hs : s ^ 2 = 1) {P : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : chBacklundGen s a Z (P Z) (deriv P Z) ≠ 0)
    (hPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W)
    (hdPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv P) W)
    (hode_ev : ∀ᶠ W in 𝓝 Z,
      deriv (deriv P) W = painleveIIIRHS 2 a 0 (-1) W (P W) (deriv P W)) :
    deriv (deriv (fun W ↦ chBacklundGen s a W (P W) (deriv P W))) Z =
      painleveIIIRHS 2 (a + 2 * s) 0 (-1) Z (chBacklundGen s a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundGen s a W (P W) (deriv P W)) Z) := by
  have hPd := hPd_ev.self_of_nhds; have hdPd := hdPd_ev.self_of_nhds
  have hQ_ev : ∀ᶠ W in 𝓝 Z, deriv (fun Y ↦ chBacklundGen s a Y (P Y) (deriv P Y)) W =
      -s * W * (deriv P W + s) ^ 2 / (2 * (P W) ^ 3) +
        (a + s) * (deriv P W + s) / (2 * (P W) ^ 2) + s := by
    filter_upwards [eventually_ne_nhds hZ, hPd.continuousAt.eventually_ne hP,
      hPd_ev, hdPd_ev, hode_ev] with W hW hPW hPWd hdPWd hodeW
    exact (hasDerivAt_chBacklundGen hs hW hPW hPWd hdPWd hodeW).deriv
  have hd1 := (((hasDerivAt_id' Z).const_mul (-s)).fun_mul
    (hasDerivAt_fun_sq (hdPd.hasDerivAt.add_const s))).fun_div
    ((hasDerivAt_fun_cube hPd.hasDerivAt).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 3 hP))
  have hd2 := ((hdPd.hasDerivAt.add_const s).const_mul (a + s)).fun_div
    ((hasDerivAt_fun_sq hPd.hasDerivAt).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hP))
  have hQ_eq : chBacklundGen s a Z (P Z) (deriv P Z) =
      (Z * (s * deriv P Z + 1) - (a + s) * P Z) / (2 * (P Z) ^ 2) := by
    dsimp [chBacklundGen]; field_simp [hP]; ring
  set R := Z * (s * deriv P Z + 1) - (a + s) * P Z
  have hR : R ≠ 0 := by intro h0; apply hQ; rw [hQ_eq, h0, zero_div]
  rw [(Filter.EventuallyEq.deriv_eq hQ_ev).trans ((hd1.fun_add hd2).add_const s).deriv,
    hQ_ev.self_of_nhds, hode_ev.self_of_nhds, painleveIIIRHS_apply, painleveIIIRHS_apply, hQ_eq]
  field_simp [hZ, hP, hR]; dsimp [R]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

/-- **Bäcklund transformation $P_+$**: maps solutions of Painlevé III
`(2, a, 0, -1)` to solutions of Painlevé III `(2, a + 2, 0, -1)`. -/
theorem chBacklundPos_solves_painleveIII {a Z : ℝ} {P : ℝ → ℝ} (hZ : Z ≠ 0) (hP : P Z ≠ 0)
    (hQ : chBacklundPos a Z (P Z) (deriv P Z) ≠ 0)
    (hPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W)
    (hdPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv P) W)
    (hode_ev : ∀ᶠ W in 𝓝 Z,
      deriv (deriv P) W = painleveIIIRHS 2 a 0 (-1) W (P W) (deriv P W)) :
    deriv (deriv (fun W ↦ chBacklundPos a W (P W) (deriv P W))) Z =
      painleveIIIRHS 2 (a + 2) 0 (-1) Z (chBacklundPos a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundPos a W (P W) (deriv P W)) Z) := by
  have heq : chBacklundPos = chBacklundGen 1 := by
    ext; simp only [chBacklundPos_apply, one_mul, chBacklundGen]
  simpa [heq] using chBacklundGen_solves (s := 1) (by norm_num) hZ hP
    (by simpa [heq] using hQ) hPd_ev hdPd_ev hode_ev

/-- **Bäcklund transformation $P_-$**: maps solutions of Painlevé III
`(2, a, 0, -1)` to solutions of Painlevé III `(2, a - 2, 0, -1)`. -/
theorem chBacklundNeg_solves_painleveIII {a Z : ℝ} {P : ℝ → ℝ} (hZ : Z ≠ 0) (hP : P Z ≠ 0)
    (hQ : chBacklundNeg a Z (P Z) (deriv P Z) ≠ 0)
    (hPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W)
    (hdPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ (deriv P) W)
    (hode_ev : ∀ᶠ W in 𝓝 Z,
      deriv (deriv P) W = painleveIIIRHS 2 a 0 (-1) W (P W) (deriv P W)) :
    deriv (deriv (fun W ↦ chBacklundNeg a W (P W) (deriv P W))) Z =
      painleveIIIRHS 2 (a - 2) 0 (-1) Z (chBacklundNeg a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundNeg a W (P W) (deriv P W)) Z) := by
  have heq : chBacklundNeg = chBacklundGen (-1) := by
    ext; simp only [chBacklundNeg_apply]; ring
  simpa [heq, sub_eq_add_neg] using chBacklundGen_solves (s := -1) (by norm_num) hZ hP
    (by simpa [heq] using hQ) hPd_ev hdPd_ev hode_ev

/-! #### Darboux–Crum link (`main.tex:893–895`) -/

private lemma darbouxPotential_similarityBarPotential_gen {s a Z : ℝ} (hs : s ^ 2 = 1)
    {P ψ : ℝ → ℝ} (hZ : Z ≠ 0) (hP : P Z ≠ 0)
    (hQ : chBacklundGen s a Z (P Z) (deriv P Z) ≠ 0)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hψ_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ ψ W) (hψ : ψ Z ≠ 0)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv ψ W / ψ W = (deriv P W + s) / (2 * P W)) :
    ODE.darbouxPotential (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ Z =
      -similarityBarPotential 2 (a + 2 * s) Z (chBacklundGen s a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundGen s a W (P W) (deriv P W)) Z) := by
  have hev_log : deriv (fun t ↦ Real.log |ψ t|) =ᶠ[𝓝 Z]
      fun W ↦ (deriv P W + s) / (2 * P W) := by
    filter_upwards [hψ_ev, hψ_ev.self_of_nhds.continuousAt.eventually_ne hψ, hlog] with
      W hWd hWne hWlog
    rw [show (fun t ↦ Real.log |ψ t|) = fun t ↦ Real.log (ψ t) from
      funext fun _ ↦ Real.log_abs _]
    rw [(hWd.hasDerivAt.log hWne).deriv, hWlog]
  have hd_log : HasDerivAt (fun W ↦ (deriv P W + s) / (2 * P W))
      ((deriv (deriv P) Z * (2 * P Z) - (deriv P Z + s) * (2 * deriv P Z)) /
        (2 * P Z) ^ 2) Z :=
    (hdPd.hasDerivAt.add_const s).fun_div (hPd.hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero hP)
  have hQ_eq : chBacklundGen s a Z (P Z) (deriv P Z) =
      (Z * (s * deriv P Z + 1) - (a + s) * P Z) / (2 * (P Z) ^ 2) := by
    dsimp [chBacklundGen]; field_simp [hP]; ring
  set R := Z * (s * deriv P Z + 1) - (a + s) * P Z
  have hR : R ≠ 0 := by intro h0; apply hQ; rw [hQ_eq, h0, zero_div]
  rw [ODE.darbouxPotential_def, hev_log.deriv_eq, hd_log.deriv,
    (hasDerivAt_chBacklundGen hs hZ hP hPd hdPd hode).deriv, hode,
    painleveIIIRHS_apply, similarityBarPotential_apply, similarityBarPotential_apply,
    Real.rpow_two, Real.rpow_two, hQ_eq]
  field_simp [hZ, hP, hR]
  dsimp [R]
  rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;> ring

/-- **Positive Darboux–Bäcklund potential identity (`main.tex:893–895`)**: if $P$ solves
Painlevé III `(2, a, 0, -1)` at $Z \ne 0$ and $\psi_Z / \psi = (P_Z + 1) / (2 P)$ near $Z$, then
applying `ODE.darbouxPotential` to $-\bar{V}_a$ with seed $\psi$ produces $-\bar{V}_{a + 2}$
evaluated at `chBacklundPos a Z (P Z) (deriv P Z)`. -/
theorem darbouxPotential_similarityBarPotential_pos {a Z : ℝ} {P ψ : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : chBacklundPos a Z (P Z) (deriv P Z) ≠ 0)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hψ_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ ψ W) (hψ : ψ Z ≠ 0)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv ψ W / ψ W = (deriv P W + 1) / (2 * P W)) :
    ODE.darbouxPotential (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ Z =
      -similarityBarPotential 2 (a + 2) Z (chBacklundPos a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundPos a W (P W) (deriv P W)) Z) := by
  have heq : chBacklundPos = chBacklundGen 1 := by
    ext; simp only [chBacklundPos_apply, one_mul, chBacklundGen]
  simpa [heq] using darbouxPotential_similarityBarPotential_gen (s := 1) (by norm_num)
    hZ hP (by simpa [heq] using hQ) hPd hdPd hode hψ_ev hψ hlog

/-- **Negative Darboux–Bäcklund potential identity (`main.tex:893–895`)**: if $P$ solves
Painlevé III `(2, a, 0, -1)` at $Z \ne 0$ and $\psi_Z / \psi = (P_Z - 1) / (2 P)$ near $Z$, then
applying `ODE.darbouxPotential` to $-\bar{V}_a$ with seed $\psi$ produces $-\bar{V}_{a - 2}$
evaluated at `chBacklundNeg a Z (P Z) (deriv P Z)`. -/
theorem darbouxPotential_similarityBarPotential_neg {a Z : ℝ} {P ψ : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : chBacklundNeg a Z (P Z) (deriv P Z) ≠ 0)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hψ_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ ψ W) (hψ : ψ Z ≠ 0)
    (hlog : ∀ᶠ W in 𝓝 Z, deriv ψ W / ψ W = (deriv P W - 1) / (2 * P W)) :
    ODE.darbouxPotential (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ Z =
      -similarityBarPotential 2 (a - 2) Z (chBacklundNeg a Z (P Z) (deriv P Z))
        (deriv (fun W ↦ chBacklundNeg a W (P W) (deriv P W)) Z) := by
  have heq : chBacklundNeg = chBacklundGen (-1) := by
    ext; simp only [chBacklundNeg_apply]; ring
  have hlog' : ∀ᶠ W in 𝓝 Z, deriv ψ W / ψ W = (deriv P W + (-1)) / (2 * P W) := by
    simpa [sub_eq_add_neg] using hlog
  simpa [heq, sub_eq_add_neg] using darbouxPotential_similarityBarPotential_gen (s := -1)
    (by norm_num) hZ hP (by simpa [heq] using hQ) hPd hdPd hode hψ_ev hψ hlog'

private lemma schrodingerWronskian_eventually_one {U ψ₁ ψ₂ : ℝ → ℝ} {Z : ℝ}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ Z) (hψ₂ : ContDiffAt ℝ 2 ψ₂ Z)
    (hW : schrodingerWronskian ψ₁ ψ₂ Z = 1)
    (heq₁ : ODE.schrodingerOp U ψ₁ =ᶠ[𝓝 Z] 0)
    (heq₂ : ODE.schrodingerOp U ψ₂ =ᶠ[𝓝 Z] 0) :
    ∀ᶠ W in 𝓝 Z, schrodingerWronskian ψ₁ ψ₂ W = 1 := by
  have h1_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₁ W := hψ₁.eventually (by simp)
  have h2_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₂ W := hψ₂.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem h1_cd h2_cd) (Filter.inter_mem heq₁ heq₂))
  filter_upwards [Metric.ball_mem_nhds Z hr] with W hW_mem
  have hd_zero : ∀ Y ∈ Metric.ball Z r,
      DifferentiableAt ℝ (schrodingerWronskian ψ₁ ψ₂) Y ∧
        deriv (schrodingerWronskian ψ₁ ψ₂) Y = 0 := by
    intro Y hY
    rcases hball hY with ⟨⟨h1Y, h2Y⟩, ⟨e1Y, e2Y⟩⟩
    have h1c : ContDiffAt ℝ 2 ψ₁ Y := h1Y
    have h2c : ContDiffAt ℝ 2 ψ₂ Y := h2Y
    have h1d : DifferentiableAt ℝ ψ₁ Y := h1c.differentiableAt (by norm_num)
    have h2d : DifferentiableAt ℝ ψ₂ Y := h2c.differentiableAt (by norm_num)
    have hd1d : DifferentiableAt ℝ (deriv ψ₁) Y :=
      (h1c.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
    have hd2d : DifferentiableAt ℝ (deriv ψ₂) Y :=
      (h2c.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
    have e1' : ODE.schrodingerOp U ψ₁ Y = 0 := e1Y
    have e2' : ODE.schrodingerOp U ψ₂ Y = 0 := e2Y
    rw [ODE.schrodingerOp_def] at e1' e2'
    have hwr := hasDerivAt_schrodingerWronskian_eq_zero (V := fun t ↦ -U t) h1d hd1d h2d hd2d
      (by linarith) (by linarith)
    exact ⟨hwr.differentiableAt, hwr.deriv⟩
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball Z r).isPreconnected
    (fun Y hY ↦ (hd_zero Y hY).1.differentiableWithinAt) (fun Y hY ↦ (hd_zero Y hY).2)
    hW_mem (Metric.mem_ball_self hr)
  exact hconst.trans hW

/-- **Darboux–Schrödinger Bäcklund theorem (positive step, `main.tex:893–895`)**: if
$P = \psi_1 \psi_2$ near $Z \ne 0$ with $W(\psi_1, \psi_2)(Z) = 1$, $P$ solves Painlevé III
`(2, a, 0, -1)` at $Z$ with $P_+(Z) \ne 0$, and $\psi_1, \psi_2, \varphi$ are $C^2$ solutions near
$Z$ of $(\partial_Z^2 + \bar{V}_a)\,\psi = 0$, then `ODE.darbouxTransform ψ₁ φ` solves
$(\partial_Z^2 + \bar{V}_{a + 2})\,\Phi = 0$ at $Z$. -/
theorem schrodingerOp_darbouxTransform_chBacklundPos {a Z : ℝ} {P ψ₁ ψ₂ φ : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : chBacklundPos a Z (P Z) (deriv P Z) ≠ 0)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ Z) (hψ₂ : ContDiffAt ℝ 2 ψ₂ Z) (hφ : ContDiffAt ℝ 2 φ Z)
    (hprod : P =ᶠ[𝓝 Z] fun W ↦ ψ₁ W * ψ₂ W)
    (hW : schrodingerWronskian ψ₁ ψ₂ Z = 1)
    (heq₁ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ₁ =ᶠ[𝓝 Z] 0)
    (heq₂ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ₂ =ᶠ[𝓝 Z] 0)
    (heqφ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) φ =ᶠ[𝓝 Z] 0) :
    let Q := fun W ↦ chBacklundPos a W (P W) (deriv P W)
    ODE.schrodingerOp (fun W ↦ -similarityBarPotential 2 (a + 2) W (Q W) (deriv Q W))
      (ODE.darbouxTransform ψ₁ φ) Z = 0 := by
  intro Q
  have hP_Z : P Z = ψ₁ Z * ψ₂ Z := hprod.eq_of_nhds
  have hψ₁_ne : ψ₁ Z ≠ 0 := left_ne_zero_of_mul (hP_Z ▸ hP)
  have hψ₂_ne : ψ₂ Z ≠ 0 := right_ne_zero_of_mul (hP_Z ▸ hP)
  have hP_c2 : ContDiffAt ℝ 2 P Z := (hψ₁.mul hψ₂).congr_of_eventuallyEq hprod
  have hPd : DifferentiableAt ℝ P Z := hP_c2.differentiableAt (by norm_num)
  have hdPd : DifferentiableAt ℝ (deriv P) Z :=
    (hP_c2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₁ W := hψ₁.eventually (by simp)
  have h2_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₂ W := hψ₂.eventually (by simp)
  have hW_ev := schrodingerWronskian_eventually_one hψ₁ hψ₂ hW heq₁ heq₂
  have hlog : ∀ᶠ W in 𝓝 Z, deriv ψ₁ W / ψ₁ W = (deriv P W + 1) / (2 * P W) := by
    filter_upwards [h1_cd, h2_cd, hψ₁.continuousAt.eventually_ne hψ₁_ne,
      hψ₂.continuousAt.eventually_ne hψ₂_ne, hW_ev, hprod, hprod.deriv] with
      W h1W h2W h1ne h2ne hWW hpW hdpW
    have hd := deriv_psi_pos_div_eq (h1W.differentiableAt (by norm_num))
      (h2W.differentiableAt (by norm_num)) h1ne h2ne hWW
    dsimp only at hd; rwa [hpW, hdpW]
  have hpot := darbouxPotential_similarityBarPotential_pos hZ hP hQ hPd hdPd hode
    (h1_cd.mono fun _ h ↦ h.differentiableAt (by norm_num)) hψ₁_ne hlog
  have hdt := ODE.schrodingerOp_darbouxTransform (E₀ := 0) (E := 0) hψ₁ hφ hψ₁_ne
    (heq₁.mono fun _ ht ↦ by simp only [Pi.zero_apply, zero_mul] at ht ⊢; exact ht)
    (heqφ.mono fun _ ht ↦ by simp only [Pi.zero_apply, zero_mul] at ht ⊢; exact ht)
  rw [zero_mul] at hdt
  exact (ODE.schrodingerOp_congr hpot.symm EventuallyEq.rfl).trans hdt

/-- **Darboux–Schrödinger Bäcklund theorem (negative step, `main.tex:893–895`)**: if
$P = \psi_1 \psi_2$ near $Z \ne 0$ with $W(\psi_1, \psi_2)(Z) = 1$, $P$ solves Painlevé III
`(2, a, 0, -1)` at $Z$ with $P_-(Z) \ne 0$, and $\psi_1, \psi_2, \varphi$ are $C^2$ solutions near
$Z$ of $(\partial_Z^2 + \bar{V}_a)\,\psi = 0$, then `ODE.darbouxTransform ψ₂ φ` solves
$(\partial_Z^2 + \bar{V}_{a - 2})\,\Phi = 0$ at $Z$. -/
theorem schrodingerOp_darbouxTransform_chBacklundNeg {a Z : ℝ} {P ψ₁ ψ₂ φ : ℝ → ℝ}
    (hZ : Z ≠ 0) (hP : P Z ≠ 0) (hQ : chBacklundNeg a Z (P Z) (deriv P Z) ≠ 0)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z))
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ Z) (hψ₂ : ContDiffAt ℝ 2 ψ₂ Z) (hφ : ContDiffAt ℝ 2 φ Z)
    (hprod : P =ᶠ[𝓝 Z] fun W ↦ ψ₁ W * ψ₂ W)
    (hW : schrodingerWronskian ψ₁ ψ₂ Z = 1)
    (heq₁ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ₁ =ᶠ[𝓝 Z] 0)
    (heq₂ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) ψ₂ =ᶠ[𝓝 Z] 0)
    (heqφ : ODE.schrodingerOp
      (fun W ↦ -similarityBarPotential 2 a W (P W) (deriv P W)) φ =ᶠ[𝓝 Z] 0) :
    let Q := fun W ↦ chBacklundNeg a W (P W) (deriv P W)
    ODE.schrodingerOp (fun W ↦ -similarityBarPotential 2 (a - 2) W (Q W) (deriv Q W))
      (ODE.darbouxTransform ψ₂ φ) Z = 0 := by
  intro Q
  have hP_Z : P Z = ψ₁ Z * ψ₂ Z := hprod.eq_of_nhds
  have hψ₁_ne : ψ₁ Z ≠ 0 := left_ne_zero_of_mul (hP_Z ▸ hP)
  have hψ₂_ne : ψ₂ Z ≠ 0 := right_ne_zero_of_mul (hP_Z ▸ hP)
  have hP_c2 : ContDiffAt ℝ 2 P Z := (hψ₁.mul hψ₂).congr_of_eventuallyEq hprod
  have hPd : DifferentiableAt ℝ P Z := hP_c2.differentiableAt (by norm_num)
  have hdPd : DifferentiableAt ℝ (deriv P) Z :=
    (hP_c2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₁ W := hψ₁.eventually (by simp)
  have h2_cd : ∀ᶠ W in 𝓝 Z, ContDiffAt ℝ 2 ψ₂ W := hψ₂.eventually (by simp)
  have hW_ev := schrodingerWronskian_eventually_one hψ₁ hψ₂ hW heq₁ heq₂
  have hlog : ∀ᶠ W in 𝓝 Z, deriv ψ₂ W / ψ₂ W = (deriv P W - 1) / (2 * P W) := by
    filter_upwards [h1_cd, h2_cd, hψ₁.continuousAt.eventually_ne hψ₁_ne,
      hψ₂.continuousAt.eventually_ne hψ₂_ne, hW_ev, hprod, hprod.deriv] with
      W h1W h2W h1ne h2ne hWW hpW hdpW
    have hd := deriv_psi_neg_div_eq (h1W.differentiableAt (by norm_num))
      (h2W.differentiableAt (by norm_num)) h1ne h2ne hWW
    dsimp only at hd; rwa [hpW, hdpW]
  have hpot := darbouxPotential_similarityBarPotential_neg hZ hP hQ hPd hdPd hode
    (h2_cd.mono fun _ h ↦ h.differentiableAt (by norm_num)) hψ₂_ne hlog
  have hdt := ODE.schrodingerOp_darbouxTransform (E₀ := 0) (E := 0) hψ₂ hφ hψ₂_ne
    (heq₂.mono fun _ ht ↦ by simp only [Pi.zero_apply, zero_mul] at ht ⊢; exact ht)
    (heqφ.mono fun _ ht ↦ by simp only [Pi.zero_apply, zero_mul] at ht ⊢; exact ht)
  rw [zero_mul] at hdt
  exact (ODE.schrodingerOp_congr hpot.symm EventuallyEq.rfl).trans hdt

/-! #### Non-autonomous Hamiltonians, logarithmic sum, and Toda bilinear equation -/

/-- Non-autonomous Hamiltonian $h_+$ (`r = 1`, `s = -1`, $\pi = P_+$, line 898). -/
theorem chHamiltonianPos_eq (a Z P P' : ℝ) :
    similarityNonautonomousHam 2 a 1 (-1) Z P (chBacklundPos a Z P P') =
      Z⁻¹ * P ^ 2 * (chBacklundPos a Z P P') ^ 2 +
        (a + 1) * Z⁻¹ * P * chBacklundPos a Z P P' - chBacklundPos a Z P P' - P := by
  rw [similarityNonautonomousHam_apply, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]; ring

/-- Non-autonomous Hamiltonian $h_-$ (`r = 1`, `s = 1`, $\pi = -P_-$, line 898). -/
theorem chHamiltonianNeg_eq (a Z P P' : ℝ) :
    similarityNonautonomousHam 2 a 1 1 Z P (-chBacklundNeg a Z P P') =
      Z⁻¹ * P ^ 2 * (chBacklundNeg a Z P P') ^ 2 +
        (a - 1) * Z⁻¹ * P * chBacklundNeg a Z P P' - chBacklundNeg a Z P P' - P := by
  rw [similarityNonautonomousHam_apply, show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]; ring

/-- Conjugate momentum identification $\pi = P_+$ for `(r, s) = (1, -1)` (line 900). -/
theorem chConjugateMomentum_neg_one {P : ℝ → ℝ} {Z : ℝ} (hP : P Z ≠ 0) (a : ℝ) :
    similarityConjugateMomentum a 1 (-1) P Z = chBacklundPos a Z (P Z) (deriv P Z) := by
  rw [similarityConjugateMomentum_apply, chBacklundPos_apply]; field_simp [hP]; ring

/-- Conjugate momentum identification $\pi = -P_-$ for `(r, s) = (1, 1)` (line 900). -/
theorem chConjugateMomentum_one {P : ℝ → ℝ} {Z : ℝ} (hP : P Z ≠ 0) (a : ℝ) :
    similarityConjugateMomentum a 1 1 P Z = -chBacklundNeg a Z (P Z) (deriv P Z) := by
  rw [similarityConjugateMomentum_apply, chBacklundNeg_apply]; field_simp [hP]; ring

/-- Sum identity $P_+ + P_- = \frac{Z}{P^2} - \frac{a}{P}$ (line 904). -/
theorem chBacklund_sum_eq {P : ℝ} (hP : P ≠ 0) (a Z P' : ℝ) :
    chBacklundPos a Z P P' + chBacklundNeg a Z P P' = Z / P ^ 2 - a / P := by
  rw [chBacklundPos_apply, chBacklundNeg_apply]; field_simp [hP]; ring

/-- Logarithmic derivative form $P_+ + P_- = 2 P - \frac{\mathrm{d}}{\mathrm{d}Z}(Z P_Z / P)$. -/
theorem chBacklund_sum_eq_sub_logDeriv {a Z : ℝ} {P : ℝ → ℝ} (hZ : Z ≠ 0) (hP : P Z ≠ 0)
    (hPd : DifferentiableAt ℝ P Z) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hode : deriv (deriv P) Z = painleveIIIRHS 2 a 0 (-1) Z (P Z) (deriv P Z)) :
    chBacklundPos a Z (P Z) (deriv P Z) + chBacklundNeg a Z (P Z) (deriv P Z) =
      2 * P Z - deriv (fun W ↦ W * (deriv P W / P W)) Z := by
  have hlog := (similarityLogODE_eq_zero_iff 2 a hZ hP hPd hdPd).mpr
    (hode.trans (chSimilarityRHS_eq_painleveIIIRHS a Z (P Z) (deriv P Z)).symm)
  rw [similarityLogODE_apply, Real.rpow_two] at hlog; rw [chBacklund_sum_eq hP]
  have hdiv :
      P Z * (deriv (fun W ↦ W * (deriv P W / P W)) Z - 2 * P Z + Z / (P Z) ^ 2 - a / P Z) =
        0 := by
    convert hlog using 1; field_simp [hP]
  linarith [(mul_eq_zero.mp hdiv).resolve_left hP]

/-- Tau-function profile $P = -\frac{\mathrm{d}}{\mathrm{d}Z}(Z \sigma_Z / \sigma)$ (line 912). -/
def chTauProfile (σ : ℝ → ℝ) (Z : ℝ) : ℝ := -deriv (fun W ↦ W * (deriv σ W / σ W)) Z

@[simp, grind =]
theorem chTauProfile_apply (σ : ℝ → ℝ) (Z : ℝ) :
    chTauProfile σ Z = -deriv (fun W ↦ W * (deriv σ W / σ W)) Z := by rfl

/-- Second-order Hirota bilinear operator $\mathrm{D}_Z^2(\sigma \cdot \sigma) =
2(\sigma \sigma_{ZZ} - \sigma_Z^2)$ (line 926). -/
def hirotaSecondDeriv (σ : ℝ → ℝ) (Z : ℝ) : ℝ :=
  2 * (σ Z * deriv (deriv σ) Z - (deriv σ Z) ^ 2)

@[simp, grind =]
theorem hirotaSecondDeriv_apply (σ : ℝ → ℝ) (Z : ℝ) :
    hirotaSecondDeriv σ Z = 2 * (σ Z * deriv (deriv σ) Z - (deriv σ Z) ^ 2) := by rfl

/-- Identity $\sigma^2 P = -\left(\frac{Z}{2} \mathrm{D}_Z^2(\sigma \cdot \sigma) +
\sigma \sigma_Z\right)$ relating `chTauProfile` to `hirotaSecondDeriv`. -/
theorem sq_mul_chTauProfile_eq {σ : ℝ → ℝ} {Z : ℝ} (hσ : σ Z ≠ 0)
    (hσd : DifferentiableAt ℝ σ Z) (hdσd : DifferentiableAt ℝ (deriv σ) Z) :
    (σ Z) ^ 2 * chTauProfile σ Z = -((Z / 2) * hirotaSecondDeriv σ Z + σ Z * deriv σ Z) := by
  have hd := (hasDerivAt_id' Z).fun_mul (hdσd.hasDerivAt.fun_div hσd.hasDerivAt hσ)
  rw [chTauProfile_apply, hd.deriv, hirotaSecondDeriv_apply]; field_simp [hσ]; ring

private lemma hasDerivAt_mul_deriv_div {f : ℝ → ℝ} {Z : ℝ} (hf : f Z ≠ 0)
    (hfd : DifferentiableAt ℝ f Z) (hdfd : DifferentiableAt ℝ (deriv f) Z) :
    HasDerivAt (fun W ↦ W * (deriv f W / f W)) (deriv (fun W ↦ W * (deriv f W / f W)) Z) Z :=
  (differentiableAt_id.mul (hdfd.div hfd hf)).hasDerivAt

private lemma chTau_logDeriv_ratio_eventuallyEq {σ σPos σNeg P : ℝ → ℝ} {Z : ℝ}
    (hσ : σ Z ≠ 0) (hσPos : σPos Z ≠ 0) (hσNeg : σNeg Z ≠ 0) (hP : P Z ≠ 0)
    (hσd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σ W)
    (hσPos_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σPos W)
    (hσNeg_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σNeg W)
    (hPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W) :
    (fun W ↦ W * (deriv (fun Y ↦ σPos Y * σNeg Y / ((σ Y) ^ 2 * P Y)) W /
      (σPos W * σNeg W / ((σ W) ^ 2 * P W)))) =ᶠ[𝓝 Z]
      fun W ↦ W * (deriv σPos W / σPos W) + W * (deriv σNeg W / σNeg W) -
        2 * (W * (deriv σ W / σ W)) - W * (deriv P W / P W) := by
  have hσd := hσd_ev.self_of_nhds; have hσPosd := hσPos_ev.self_of_nhds
  have hσNegd := hσNeg_ev.self_of_nhds; have hPd := hPd_ev.self_of_nhds
  filter_upwards [hσd.continuousAt.eventually_ne hσ, hσPosd.continuousAt.eventually_ne hσPos,
    hσNegd.continuousAt.eventually_ne hσNeg, hPd.continuousAt.eventually_ne hP,
    hσd_ev, hσPos_ev, hσNeg_ev, hPd_ev] with W hσW hσPW hσNW hPW hσWd hσPWd hσNWd hPWd
  have hd := (hσPWd.hasDerivAt.fun_mul hσNWd.hasDerivAt).fun_div
    ((hasDerivAt_fun_sq hσWd.hasDerivAt).fun_mul hPWd.hasDerivAt)
    (mul_ne_zero (pow_ne_zero 2 hσW) hPW)
  rw [hd.deriv]; field_simp [hσW, hσPW, hσNW, hPW]; ring

/-- Logarithmic derivative conservation $\frac{\mathrm{d}}{\mathrm{d}Z}
\left(Z \frac{\mathrm{d}}{\mathrm{d}Z}\log\frac{\sigma_+ \sigma_-}{\sigma^2 P}\right) = 0$
(line 915). -/
theorem chTau_logDeriv_ratio_eq_zero {σ σPos σNeg P : ℝ → ℝ} {Z : ℝ}
    (hσ : σ Z ≠ 0) (hσPos : σPos Z ≠ 0) (hσNeg : σNeg Z ≠ 0) (hP : P Z ≠ 0)
    (hσd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σ W) (hdσd : DifferentiableAt ℝ (deriv σ) Z)
    (hσPos_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σPos W) (hdσPos : DifferentiableAt ℝ (deriv σPos) Z)
    (hσNeg_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ σNeg W) (hdσNeg : DifferentiableAt ℝ (deriv σNeg) Z)
    (hPd_ev : ∀ᶠ W in 𝓝 Z, DifferentiableAt ℝ P W) (hdPd : DifferentiableAt ℝ (deriv P) Z)
    (hsum : chTauProfile σPos Z + chTauProfile σNeg Z =
      2 * chTauProfile σ Z - deriv (fun W ↦ W * (deriv P W / P W)) Z) :
    deriv (fun W ↦ W * (deriv (fun Y ↦ σPos Y * σNeg Y / ((σ Y) ^ 2 * P Y)) W /
      (σPos W * σNeg W / ((σ W) ^ 2 * P W)))) Z = 0 := by
  have hev := chTau_logDeriv_ratio_eventuallyEq hσ hσPos hσNeg hP hσd_ev hσPos_ev hσNeg_ev hPd_ev
  have hd_tot := (((hasDerivAt_mul_deriv_div hσPos hσPos_ev.self_of_nhds hdσPos).fun_add
    (hasDerivAt_mul_deriv_div hσNeg hσNeg_ev.self_of_nhds hdσNeg)).fun_sub
    ((hasDerivAt_mul_deriv_div hσ hσd_ev.self_of_nhds hdσd).const_mul 2)).fun_sub
    (hasDerivAt_mul_deriv_div hP hPd_ev.self_of_nhds hdPd)
  rw [Filter.EventuallyEq.deriv_eq hev, hd_tot.deriv]; simp only [chTauProfile_apply] at hsum
  linarith

/-- **Twice-integrated bilinear Toda law (, lines 915–921)**: if $\sigma, \sigma_+,
\sigma_-, P$ are positive and twice differentiable on $(0, \infty)$ and satisfy
$\mathrm{chTauProfile}\,\sigma_+\,Z + \mathrm{chTauProfile}\,\sigma_-\,Z =
2\,\mathrm{chTauProfile}\,\sigma\,Z - \frac{\mathrm{d}}{\mathrm{d}Z}(Z P_Z / P)$, then there exist
constants $C > 0$ and $D \in \mathbb{R}$ such that
$\frac{\sigma_+(Z)\,\sigma_-(Z)}{\sigma(Z)^2 P(Z)} = C Z^D$ for all $Z > 0$. -/
theorem chTau_toda_ratio_eq_const_mul_rpow {σ σPos σNeg P : ℝ → ℝ}
    (hσ_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σ Z)
    (hσPos_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σPos Z)
    (hσNeg_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σNeg Z)
    (hP_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < P Z)
    (hσd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σ Z)
    (hdσd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σ) Z)
    (hσPosd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σPos Z)
    (hdσPosd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σPos) Z)
    (hσNegd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σNeg Z)
    (hdσNegd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σNeg) Z)
    (hPd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ P Z)
    (hdPd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv P) Z)
    (hsum : ∀ Z ∈ Ioi (0 : ℝ), chTauProfile σPos Z + chTauProfile σNeg Z =
      2 * chTauProfile σ Z - deriv (fun W ↦ W * (deriv P W / P W)) Z) :
    ∃ C D : ℝ, 0 < C ∧ ∀ Z ∈ Ioi 0,
      σPos Z * σNeg Z / ((σ Z) ^ 2 * P Z) = C * Z ^ D := by
  let R : ℝ → ℝ := fun Z ↦ σPos Z * σNeg Z / ((σ Z) ^ 2 * P Z)
  let L : ℝ → ℝ := fun W ↦ W * (deriv R W / R W)
  have hR_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < R Z := fun Z hZ ↦
    div_pos (mul_pos (hσPos_pos Z hZ) (hσNeg_pos Z hZ))
      (mul_pos (sq_pos_of_pos (hσ_pos Z hZ)) (hP_pos Z hZ))
  have hRd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ R Z := fun Z hZ ↦
    ((hσPosd Z hZ).mul (hσNegd Z hZ)).div (((hσd Z hZ).pow 2).mul (hPd Z hZ))
      (mul_ne_zero (pow_ne_zero 2 (hσ_pos Z hZ).ne') (hP_pos Z hZ).ne')
  have hLd_zero : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ L Z ∧ deriv L Z = 0 := by
    intro Z hZ
    have hmem := isOpen_Ioi.mem_nhds hZ
    have hev := chTau_logDeriv_ratio_eventuallyEq (hσ_pos Z hZ).ne' (hσPos_pos Z hZ).ne'
      (hσNeg_pos Z hZ).ne' (hP_pos Z hZ).ne'
      (eventually_of_mem hmem hσd) (eventually_of_mem hmem hσPosd)
      (eventually_of_mem hmem hσNegd) (eventually_of_mem hmem hPd)
    have hd_tot := (((hasDerivAt_mul_deriv_div (hσPos_pos Z hZ).ne' (hσPosd Z hZ)
      (hdσPosd Z hZ)).fun_add (hasDerivAt_mul_deriv_div (hσNeg_pos Z hZ).ne' (hσNegd Z hZ)
      (hdσNegd Z hZ))).fun_sub ((hasDerivAt_mul_deriv_div (hσ_pos Z hZ).ne' (hσd Z hZ)
      (hdσd Z hZ)).const_mul 2)).fun_sub (hasDerivAt_mul_deriv_div (hP_pos Z hZ).ne'
      (hPd Z hZ) (hdPd Z hZ))
    refine ⟨hd_tot.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
    exact chTau_logDeriv_ratio_eq_zero (hσ_pos Z hZ).ne' (hσPos_pos Z hZ).ne'
      (hσNeg_pos Z hZ).ne' (hP_pos Z hZ).ne' (eventually_of_mem hmem hσd) (hdσd Z hZ)
      (eventually_of_mem hmem hσPosd) (hdσPosd Z hZ) (eventually_of_mem hmem hσNegd) (hdσNegd Z hZ)
      (eventually_of_mem hmem hPd) (hdPd Z hZ) (hsum Z hZ)
  let D : ℝ := L 1
  have hL_const : ∀ Z ∈ Ioi (0 : ℝ), L Z = D := fun Z hZ ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun W hW ↦ (hLd_zero W hW).1.differentiableWithinAt)
      (fun W hW ↦ (hLd_zero W hW).2) hZ (by norm_num : (1 : ℝ) ∈ Ioi 0)
  let g : ℝ → ℝ := fun Z ↦ R Z * Z ^ (-D)
  have hg_zero : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g Z ∧ deriv g Z = 0 := by
    intro Z hZ
    have hZ_ne : Z ≠ 0 := ne_of_gt hZ
    have hR_ne : R Z ≠ 0 := (hR_pos Z hZ).ne'
    have hrpow : HasDerivAt (fun W : ℝ ↦ W ^ (-D)) (-D * Z ^ (-D - 1)) Z :=
      ((Real.hasDerivAt_rpow_const (p := -D) (Or.inl hZ_ne)).congr_deriv (by ring))
    have hgd := (hRd Z hZ).hasDerivAt.fun_mul hrpow
    have hLD : Z * (deriv R Z / R Z) = D := hL_const Z hZ
    have hpow : Z ^ (-D - 1) = Z ^ (-D) * Z⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hZ, Real.rpow_neg_one]
    refine ⟨hgd.differentiableAt, ?_⟩
    rw [hgd.deriv, hpow]
    have hDR : D * R Z = Z * deriv R Z := by
      calc
        D * R Z = (Z * (deriv R Z / R Z)) * R Z := by rw [hLD]
        _ = Z * deriv R Z := by field_simp [hR_ne]
    calc
      deriv R Z * Z ^ (-D) + R Z * (-D * (Z ^ (-D) * Z⁻¹)) =
          Z ^ (-D) * Z⁻¹ * (Z * deriv R Z - D * R Z) := by field_simp [hZ_ne]; ring
      _ = 0 := by rw [hDR, sub_self, mul_zero]
  let C : ℝ := R 1
  have hC_pos : 0 < C := hR_pos 1 (by norm_num)
  have hg_const : ∀ Z ∈ Ioi (0 : ℝ), g Z = C := fun Z hZ ↦ by
    have hg1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun W hW ↦ (hg_zero W hW).1.differentiableWithinAt)
      (fun W hW ↦ (hg_zero W hW).2) hZ (by norm_num : (1 : ℝ) ∈ Ioi 0)
    simpa [g, C] using hg1
  refine ⟨C, D, hC_pos, fun Z hZ ↦ ?_⟩
  have hmul : Z ^ (-D) * Z ^ D = 1 := by
    rw [← Real.rpow_add hZ, neg_add_cancel, Real.rpow_zero]
  calc
    R Z = R Z * (Z ^ (-D) * Z ^ D) := by rw [hmul, mul_one]
    _ = g Z * Z ^ D := by dsimp [g]; ring
    _ = C * Z ^ D := by rw [hg_const Z hZ]

/-- **Painlevé III + tau-profile specialization of**: if $P$ solves Painlevé III
`(2, a, 0, -1)` on $(0, \infty)$ and positive twice-differentiable tau functions
$\sigma, \sigma_+, \sigma_-$ satisfy `chTauProfile σ = P` and `chTauProfile σ_± = P_±` on
$(0, \infty)$, then $\frac{\sigma_+(Z)\,\sigma_-(Z)}{\sigma(Z)^2 P(Z)} = C Z^D$ for some $C > 0$
and $D \in \mathbb{R}$. -/
theorem chTau_toda_ratio_of_painleveIII {a : ℝ} {σ σPos σNeg P : ℝ → ℝ}
    (hP_sol : IsPainleveIIISol 2 a 0 (-1) P (Ioi 0))
    (hσ_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σ Z)
    (hσPos_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σPos Z)
    (hσNeg_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < σNeg Z)
    (hP_pos : ∀ Z ∈ Ioi (0 : ℝ), 0 < P Z)
    (hσd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σ Z)
    (hdσd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σ) Z)
    (hσPosd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σPos Z)
    (hdσPosd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σPos) Z)
    (hσNegd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ σNeg Z)
    (hdσNegd : ∀ Z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv σNeg) Z)
    (hτ : ∀ Z ∈ Ioi (0 : ℝ), chTauProfile σ Z = P Z)
    (hτPos : ∀ Z ∈ Ioi (0 : ℝ), chTauProfile σPos Z = chBacklundPos a Z (P Z) (deriv P Z))
    (hτNeg : ∀ Z ∈ Ioi (0 : ℝ), chTauProfile σNeg Z = chBacklundNeg a Z (P Z) (deriv P Z)) :
    ∃ C D : ℝ, 0 < C ∧ ∀ Z ∈ Ioi 0,
      σPos Z * σNeg Z / ((σ Z) ^ 2 * P Z) = C * Z ^ D := by
  rw [isPainleveIIISol_iff] at hP_sol
  refine chTau_toda_ratio_eq_const_mul_rpow hσ_pos hσPos_pos hσNeg_pos hP_pos
    hσd hdσd hσPosd hdσPosd hσNegd hdσNegd
    (fun Z hZ ↦ (hP_sol Z hZ).2.2.1) (fun Z hZ ↦ (hP_sol Z hZ).2.2.2.1) fun Z hZ ↦ ?_
  rcases hP_sol Z hZ with ⟨hZ0, hPZ, hPd, hdPd, hode⟩
  rw [hτPos Z hZ, hτNeg Z hZ, hτ Z hZ]
  exact chBacklund_sum_eq_sub_logDeriv hZ0 hPZ hPd hdPd hode

/-- **Bilinear Toda equation**: equivalence between the tau-function ratio
$\frac{\sigma_+ \sigma_-}{\sigma^2 P} = C Z^D$ and
$\sigma_+ \sigma_- + C Z^D \left(\frac{Z}{2} \mathrm{D}_Z^2(\sigma \cdot \sigma) +
\sigma \sigma_Z\right) = 0$. -/
theorem chTau_bilinear_toda_iff {σ σPos σNeg : ℝ → ℝ} {C D Z : ℝ}
    (hσ : σ Z ≠ 0) (hP : chTauProfile σ Z ≠ 0)
    (hσd : DifferentiableAt ℝ σ Z) (hdσd : DifferentiableAt ℝ (deriv σ) Z) :
    σPos Z * σNeg Z / ((σ Z) ^ 2 * chTauProfile σ Z) = C * Z ^ D ↔
      σPos Z * σNeg Z + C * Z ^ D * ((Z / 2) * hirotaSecondDeriv σ Z + σ Z * deriv σ Z) = 0 := by
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hσ) hP), sq_mul_chTauProfile_eq hσ hσd hdσd]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2201_00265

end
