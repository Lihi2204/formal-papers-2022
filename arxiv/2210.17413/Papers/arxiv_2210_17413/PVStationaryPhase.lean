module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.PVStationaryPhaseAux

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Hadamard

/-!
# Multidimensional Principal-Value Stationary Phase (`Lemma 4`)

Formalizes `Lemma 4` (`\label{stat-asymp}`, equation `(\ref{stat-phase2})`) of M. N. Demchenko,
*Asymptotic properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`):
for $F \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$ compactly supported with
$\mathrm{supp}\,F \cup \{0\} \subset V$ and a smooth phase $\Phi$ of polynomial derivative growth
satisfying $\partial \Phi \ne 0$ on $V$, $\partial_{x'}\Phi(x', 0) \ne 0$ for
$(x', 0) \in V \setminus \{0\}$, $\partial_{x'}\Phi(0) = 0$, and
$\det \partial_{x'}^2 \Phi(0) \ne 0$,
$$
\mathrm{v.p.} \int_{E' \times \mathbb{R}} \frac{1}{y} F(x', y) e^{i s \Phi(x', y)}\,dx'\,dy
  = i\pi\, \mathrm{sgn}(\partial_y \Phi(0))
    \left(\frac{2\pi}{s}\right)^{\dim E' / 2}
    |\det \partial_{x'}^2 \Phi(0)|^{-1/2}
    e^{i\frac{\pi}{4}\mathrm{sgn} \partial_{x'}^2 \Phi(0)}
    e^{i s \Phi(0)} F(0)
  + O\left(s^{-(\dim E' + 2)/2}\right)
$$
as $s \to +\infty$ (where $n = \dim E' + 1$, so $(\dim E' + 2)/2 = (n + 1)/2$).

## Main declarations

- `pvStationaryPhase_asymp`: sharp asymptotic expansion of multidimensional principal-value
  oscillatory integrals with $O(s^{-(n+1)/2})$ remainder (`Lemma 4`).
- `pvStationaryPhase_asymp_pos_pow`: corollary with the weaker $O(s^{(n+1)/2})$ bound printed in
  display `(\ref{stat-phase2})` of `arXiv:2210.17413`.
- `pvStationaryPhase_asymp_at`: shifted-origin version centered at an arbitrary base point
  $q_0 = (x'_0, y_0)$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 580–655.

## Formalization notes

See `Papers/arxiv_2210_17413/README.md` under `## Formalization Notes` for the sign note in the
exponent of the remainder term in display `(\ref{stat-phase2})` of `arXiv:2210.17413` (where
$O(s^{(n+1)/2})$ is printed in place of $O(s^{-(n+1)/2})$).
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap unitInterval

section Lemma4PVStationaryPhase

private lemma pvIntegral_add_three_cexp {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ) (s : ℝ)
    (F₁ F₂ F₃ : 𝓢(E' × ℝ, ℂ)) :
    pvIntegral (fun q : E' × ℝ ↦
      (F₁ + F₂ + F₃) q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
    pvIntegral (fun q : E' × ℝ ↦
      F₁ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
    pvIntegral (fun q : E' × ℝ ↦
      F₂ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
    pvIntegral (fun q : E' × ℝ ↦
      F₃ q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) := by
  let H_phase : E' × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))
  have hpoly : HasPolyComplexDerivBound H_phase := by
    obtain ⟨C, M, hC, hb⟩ := hasPolyComplexDerivBound_cexp_phase hΦ
    have hcd : ContDiff ℝ ∞ H_phase :=
      Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ.1)))
    exact ⟨hcd, fun k ↦ ⟨C k * (1 + |s|) ^ k, M k,
      mul_pos (hC k) (pow_pos (by linarith [abs_nonneg s]) k), hb s k⟩⟩
  have h_pair : ∀ G₁ G₂ : 𝓢(E' × ℝ, ℂ),
      pvIntegral (fun q : E' × ℝ ↦ (G₁ + G₂) q * H_phase q) =
        pvIntegral (fun q : E' × ℝ ↦ G₁ q * H_phase q) +
        pvIntegral (fun q : E' × ℝ ↦ G₂ q * H_phase q) := by
    intro G₁ G₂
    let S1 := mulPolyComplexSchwartz hpoly G₁
    let S2 := mulPolyComplexSchwartz hpoly G₂
    have hS1 : (S1 : E' × ℝ → ℂ) = fun q ↦ G₁ q * H_phase q :=
      funext fun q ↦ by dsimp only [S1]; rw [mulPolyComplexSchwartz_apply]; exact mul_comm _ _
    have hS2 : (S2 : E' × ℝ → ℂ) = fun q ↦ G₂ q * H_phase q :=
      funext fun q ↦ by dsimp only [S2]; rw [mulPolyComplexSchwartz_apply]; exact mul_comm _ _
    have hS12 : ((S1 + S2 : 𝓢(E' × ℝ, ℂ)) : E' × ℝ → ℂ) = fun q ↦ (G₁ + G₂) q * H_phase q := by
      ext q; rw [add_apply, hS1, hS2, add_apply]; ring
    rw [← hS12, ← hS1, ← hS2]
    exact pvIntegral_add S1 S2
  change pvIntegral (fun q : E' × ℝ ↦ (F₁ + F₂ + F₃) q * H_phase q) =
    pvIntegral (fun q : E' × ℝ ↦ F₁ q * H_phase q) +
    pvIntegral (fun q : E' × ℝ ↦ F₂ q * H_phase q) +
    pvIntegral (fun q : E' × ℝ ↦ F₃ q * H_phase q)
  rw [h_pair (F₁ + F₂) F₃, h_pair F₁ F₂]

/-- **Multidimensional principal-value stationary phase expansion** (`Lemma 4`, display
`(\ref{stat-phase2})`): for compactly supported
$F \in \mathcal{S}(E' \times \mathbb{R}, \mathbb{C})$ and smooth phase $\Phi$ of polynomial
derivative growth on a neighborhood $V$ of $\mathrm{supp}\,F \cup \{0\}$ with
$\partial \Phi \ne 0$ on $V$,
$\partial_{x'}\Phi(x', 0) \ne 0$ on $(V \cap \{y = 0\}) \setminus \{0\}$,
$\partial_{x'}\Phi(0) = 0$, and $\det \partial_{x'}^2 \Phi(0) \ne 0$,
$$
\mathrm{v.p.} \int_{E' \times \mathbb{R}} \frac{1}{y} F(x', y) e^{i s \Phi(x', y)}\,dx'\,dy
  = i\pi\, \mathrm{sgn}(\partial_y \Phi(0))
    \left(\frac{2\pi}{s}\right)^{\dim E' / 2}
    |\det \partial_{x'}^2 \Phi(0)|^{-1/2}
    e^{i\frac{\pi}{4}\mathrm{sgn} \partial_{x'}^2 \Phi(0)}
    e^{i s \Phi(0)} F(0)
  + O\left(s^{-(\dim E' + 2)/2}\right)
$$
as $s \to +\infty$. -/
theorem pvStationaryPhase_asymp {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : 𝓢(E' × ℝ, ℂ)) (hF_supp : HasCompactSupport (F : E' × ℝ → ℂ))
    {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {V : Set (E' × ℝ)} (hV : IsOpen V) (hFV : tsupport (F : E' × ℝ → ℂ) ∪ {0} ⊆ V)
    (hfd_ne : ∀ q ∈ V, fderiv ℝ Φ q ≠ 0)
    (hgrad'_ne : ∀ x' : E', (x', (0 : ℝ)) ∈ V → x' ≠ 0 → ∇ (fun y' : E' ↦ Φ (y', 0)) x' ≠ 0)
    (hgrad'_0 : ∇ (fun y' : E' ↦ Φ (y', 0)) 0 = 0)
    (hhess'_nondeg : (fderiv ℝ (fderiv ℝ (fun y' : E' ↦ Φ (y', 0))) 0).IsInvertible) :
    (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (realSignInt (deriv (fun t : ℝ ↦ Φ (0, t)) 0) : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((Module.finrank ℝ E' : ℂ) / 2) *
          ((|hessianDet (fun y' : E' ↦ Φ (y', 0)) 0| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ 0 +
              Real.pi * (hessianSignature (fun y' : E' ↦ Φ (y', 0)) 0 : ℝ) / 4 : ℝ) : ℂ)) *
          F 0) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((Module.finrank ℝ E' + 2 : ℕ) : ℝ) / 2)) := by
  classical
  set d' := Module.finrank ℝ E'
  let Φ₀ : E' → ℝ := fun y' ↦ Φ (y', 0)
  let σ₀ : ℤ := realSignInt (deriv (fun t : ℝ ↦ Φ (0, t)) 0)
  -- Step 1: Non-vanishing of `∂_y Φ(0, 0)` from `fderiv Φ(0, 0) ≠ 0` and `∇_{x'} Φ(0, 0) = 0`.
  have h0V : (0 : E' × ℝ) ∈ V := hFV (Or.inr rfl)
  have hdy0_ne : deriv (fun t : ℝ ↦ Φ (0, t)) 0 ≠ 0 := by
    intro hdy0
    apply hfd_ne 0 h0V
    have hd_tot : DifferentiableAt ℝ Φ (0, 0) :=
      (hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hfd_fst : fderiv ℝ Φ (0, 0) =
        (fderiv ℝ Φ₀ 0).comp (ContinuousLinearMap.fst ℝ E' ℝ) +
        (fderiv ℝ (fun t : ℝ ↦ Φ (0, t)) 0).comp (ContinuousLinearMap.snd ℝ E' ℝ) := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
      have hsplit : fderiv ℝ Φ (0, 0) (u, v) =
          fderiv ℝ Φ (0, 0) (u, 0) + fderiv ℝ Φ (0, 0) (0, v) := by
        rw [← map_add]; simp
      have h_u : fderiv ℝ Φ (0, 0) (u, 0) = fderiv ℝ Φ₀ 0 u := by
        have hc := HasFDerivAt.comp (0 : E') hd_tot.hasFDerivAt
          ((ContinuousLinearMap.id ℝ E').hasFDerivAt.prodMk
            (hasFDerivAt_const (0 : ℝ) (0 : E')))
        have h1 := congrArg (fun L : E' →L[ℝ] ℝ ↦ L u) hc.fderiv
        simpa [Φ₀, Function.comp_def] using h1.symm
      have h_v : fderiv ℝ Φ (0, 0) (0, v) = fderiv ℝ (fun t : ℝ ↦ Φ (0, t)) 0 v := by
        have hc := HasFDerivAt.comp (0 : ℝ) hd_tot.hasFDerivAt
          ((hasFDerivAt_const (0 : E') (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
        have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) hc.fderiv
        simpa [Function.comp_def] using h1.symm
      simp [hsplit, h_u, h_v]
    have hgrad0 : fderiv ℝ Φ₀ 0 = 0 := by
      have := congrArg (InnerProductSpace.toDual ℝ E') hgrad'_0
      simpa [Φ₀] using this
    have hgrad_t : fderiv ℝ (fun t : ℝ ↦ Φ (0, t)) 0 = 0 := by
      ext
      have hdt : HasDerivAt (fun t : ℝ ↦ Φ (0, t)) (deriv (fun t : ℝ ↦ Φ (0, t)) 0) 0 :=
        (((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)).hasDerivAt
      rw [hdy0] at hdt
      have hf1 := hdt.hasFDerivAt.fderiv
      have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hf1
      simpa using h1
    change fderiv ℝ Φ ((0 : E'), (0 : ℝ)) = 0
    rw [hfd_fst, hgrad0, hgrad_t, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      zero_add]
  -- Step 2: Local diffeomorphism `(x', y) ↦ (x', Φ(x', y) - Φ(x', 0))` near `(0, 0)`.
  let G : E' × ℝ → ℝ := fun q ↦ Φ q - Φ (q.1, 0)
  have hG_cd : ContDiff ℝ ∞ G :=
    hΦ.1.sub (hΦ.1.comp (contDiff_fst.prodMk contDiff_const))
  let Ψ : E' × ℝ → E' × ℝ := fun q ↦ (q.1, G q)
  have hΨ_cd : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk hG_cd
  have hΨ_strict : HasStrictFDerivAt Ψ (fderiv ℝ Ψ 0) 0 :=
    (hΨ_cd.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).hasStrictFDerivAt_fderiv (by norm_num)
  have hΨ_inv_lin : (fderiv ℝ Ψ 0).IsInvertible := by
    let d0 : ℝ := deriv (fun t : ℝ ↦ Φ (0, t)) 0
    let L₀ : (E' × ℝ) →L[ℝ] (E' × ℝ) :=
      (ContinuousLinearMap.inl ℝ E' ℝ).comp (ContinuousLinearMap.fst ℝ E' ℝ) +
      (ContinuousLinearMap.inr ℝ E' ℝ).comp (d0 • (ContinuousLinearMap.snd ℝ E' ℝ))
    have hfd_Ψ0 : fderiv ℝ Ψ 0 = L₀ := by
      refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext ?_ ?_
      · have hc1 := HasFDerivAt.comp (0 : E' × ℝ)
          (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt
          (((hΨ_cd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
            (by decide)).hasFDerivAt)
        have hcomp_fst : fderiv ℝ (fun q : E' × ℝ ↦ (Ψ q).1) 0 =
            (ContinuousLinearMap.fst ℝ E' ℝ).comp (fderiv ℝ Ψ 0) := by
          change fderiv ℝ ((ContinuousLinearMap.fst ℝ E' ℝ) ∘ Ψ) 0 = _
          exact hc1.fderiv
        have hf1 : fderiv ℝ (fun q : E' × ℝ ↦ (Ψ q).1) 0 =
            ContinuousLinearMap.fst ℝ E' ℝ :=
          (ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt (x := (0 : E' × ℝ)).fderiv
        have hval := congrArg (fun L : (E' × ℝ) →L[ℝ] E' ↦ L (u, v)) (hcomp_fst.symm.trans hf1)
        simpa [L₀] using hval
      · have hdΦ : DifferentiableAt ℝ Φ (0, 0) :=
          (hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
        have hdΦ0 : DifferentiableAt ℝ (fun q : E' × ℝ ↦ Φ (q.1, 0)) (0, 0) :=
          ((hΦ.1.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt.of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
        have hdG : HasFDerivAt G (fderiv ℝ Φ (0, 0) - fderiv ℝ (fun q : E' × ℝ ↦ Φ (q.1, 0)) (0, 0))
            (0, 0) := hdΦ.hasFDerivAt.sub hdΦ0.hasFDerivAt
        have hcomp_snd : fderiv ℝ G ((0 : E'), (0 : ℝ)) =
            (ContinuousLinearMap.snd ℝ E' ℝ).comp (fderiv ℝ Ψ ((0 : E'), (0 : ℝ))) := by
          have hc := HasFDerivAt.comp ((0 : E'), (0 : ℝ))
            (ContinuousLinearMap.snd ℝ E' ℝ).hasFDerivAt
            (((hΨ_cd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
              (by decide)).hasFDerivAt)
          change fderiv ℝ ((ContinuousLinearMap.snd ℝ E' ℝ) ∘ Ψ) ((0 : E'), (0 : ℝ)) = _
          exact hc.fderiv
        change (ContinuousLinearMap.snd ℝ E' ℝ) ((fderiv ℝ Ψ 0) (u, v)) =
          (ContinuousLinearMap.snd ℝ E' ℝ) (L₀ (u, v))
        rw [show (0 : E' × ℝ) = ((0 : E'), (0 : ℝ)) from rfl,
          ← ContinuousLinearMap.comp_apply, ← hcomp_snd, hdG.fderiv]
        simp only [FunLike.coe_sub, Pi.sub_apply]
        have hsplit_uv : fderiv ℝ Φ (0, 0) (u, v) =
            fderiv ℝ Φ (0, 0) (u, 0) + fderiv ℝ Φ (0, 0) (0, v) := by
          rw [← map_add]; simp
        have h_u0 : fderiv ℝ (fun q : E' × ℝ ↦ Φ (q.1, 0)) (0, 0) (u, v) =
            fderiv ℝ Φ (0, 0) (u, 0) := by
          have hc := HasFDerivAt.comp ((0 : E'), (0 : ℝ)) hdΦ.hasFDerivAt
            ((ContinuousLinearMap.fst ℝ E' ℝ).hasFDerivAt.prodMk
              (hasFDerivAt_const (0 : ℝ) ((0 : E'), (0 : ℝ))))
          exact congrArg (fun L : (E' × ℝ) →L[ℝ] ℝ ↦ L (u, v)) hc.fderiv
        have h_0v : fderiv ℝ Φ (0, 0) (0, v) = d0 * v := by
          have hc := HasFDerivAt.comp (0 : ℝ) hdΦ.hasFDerivAt
            ((hasFDerivAt_const (0 : E') (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
          have hdt : HasDerivAt (fun t : ℝ ↦ Φ (0, t)) d0 0 :=
            (((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
              (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)).hasDerivAt
          have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v)
            (hc.fderiv.symm.trans hdt.hasFDerivAt.fderiv)
          simpa [smul_eq_mul, mul_comm] using h1
        rw [hsplit_uv, h_u0, h_0v]
        simp [L₀, smul_eq_mul]
    let e_lin : (E' × ℝ) ≃L[ℝ] (E' × ℝ) :=
      { toFun := fun p ↦ (p.1, d0 * p.2)
        invFun := fun p ↦ (p.1, d0⁻¹ * p.2)
        map_add' := fun p q ↦ Prod.ext rfl (by simp [mul_add])
        map_smul' := fun c p ↦ Prod.ext rfl (by simp [smul_eq_mul]; ring)
        left_inv := fun p ↦ Prod.ext rfl (inv_mul_cancel_left₀ hdy0_ne p.2)
        right_inv := fun p ↦ Prod.ext rfl (mul_inv_cancel_left₀ hdy0_ne p.2)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨e_lin, ?_⟩
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp [hfd_Ψ0, L₀, e_lin, smul_eq_mul]
  obtain ⟨e_Ψ, he_Ψ⟩ := hΨ_inv_lin
  have hΨ_strict' : HasStrictFDerivAt Ψ (e_Ψ : (E' × ℝ) →L[ℝ] (E' × ℝ)) 0 := he_Ψ ▸ hΨ_strict
  let φ_loc := hΨ_strict'.toOpenPartialHomeomorph Ψ
  have h0_src : (0 : E' × ℝ) ∈ φ_loc.source := hΨ_strict'.mem_toOpenPartialHomeomorph_source
  have hΨ0 : Ψ 0 = 0 := Prod.ext rfl (by change Φ (0, 0) - Φ (0, 0) = 0; exact sub_self _)
  have h0_tgt : (0 : E' × ℝ) ∈ φ_loc.target := hΨ0 ▸ φ_loc.map_source h0_src
  -- Find a small product neighborhood `closedBall 0 r' ×ˢ Icc (-δ) δ` inside `V ∩ φ_loc.source`
  -- where `∂_y Φ` has constant nonzero sign `σ₀` and `Ψ` has `C^∞` inverse `φ_loc.symm`.
  have hdy_eq : (fun q : E' × ℝ ↦ deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2) =
      fun q ↦ fderiv ℝ Φ q (0, 1) := by
    ext ⟨x', y⟩
    have hdΦ : DifferentiableAt ℝ Φ (x', y) :=
      (hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
    have hc := HasFDerivAt.comp y hdΦ.hasFDerivAt
      ((hasFDerivAt_const x' y).prodMk (hasFDerivAt_id y))
    exact (hc.hasDerivAt).deriv
  have hdy_cont : Continuous (fun q : E' × ℝ ↦ deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2) := by
    rw [hdy_eq]
    exact (((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous).clm_apply
      continuous_const)
  -- Choose `ρ > 0` so `ball (0 : E' × ℝ) ρ ⊆ V ∩ φ_loc.source ∩ {q | (fderiv ℝ Ψ q).IsInvertible}`
  -- and `|∂_y Φ| > |∂_y Φ(0)| / 2` on `ball (0 : E' × ℝ) ρ`.
  have hhalf0 : |deriv (fun t : ℝ ↦ Φ (0, t)) 0| / 2 < |deriv (fun t : ℝ ↦ Φ (0, t)) 0| :=
    half_lt_self (abs_pos.mpr hdy0_ne)
  have hinv_open : IsOpen {q : E' × ℝ | (fderiv ℝ Ψ q).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      ((hΨ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous)
  have hΨ_inv_open : (fderiv ℝ Ψ 0).IsInvertible := ⟨e_Ψ, he_Ψ⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp
    (((hV.inter φ_loc.open_source).inter hinv_open).inter
      (isOpen_lt continuous_const hdy_cont.abs)) 0 ⟨⟨⟨h0V, h0_src⟩, hΨ_inv_open⟩, hhalf0⟩
  -- On the connected set `ball (0 : E' × ℝ) ρ`, `deriv (fun t ↦ Φ (q.1, t)) q.2` is continuous and
  -- never zero, hence has constant `realSignInt` equal to `σ₀`!
  have hsign_ball : ∀ q ∈ ball (0 : E' × ℝ) ρ,
      realSignInt (deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2) = σ₀ ∧
      |deriv (fun t : ℝ ↦ Φ (0, t)) 0| / 2 < |deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2| := by
    intro q hq
    refine ⟨?_, (hρ_sub hq).2⟩
    have hne_all : ∀ w ∈ ball (0 : E' × ℝ) ρ, deriv (fun t : ℝ ↦ Φ (w.1, t)) w.2 ≠ 0 := by
      intro w hw h0
      have hlt : |deriv (fun t : ℝ ↦ Φ (0, t)) 0| / 2 <
          |deriv (fun t : ℝ ↦ Φ (w.1, t)) w.2| := (hρ_sub hw).2
      rw [h0, abs_zero] at hlt
      linarith [abs_nonneg (deriv (fun t : ℝ ↦ Φ (0, t)) 0)]
    have hconn : IsConnected ((fun w : E' × ℝ ↦ deriv (fun t : ℝ ↦ Φ (w.1, t)) w.2) ''
        ball (0 : E' × ℝ) ρ) :=
      (convex_ball (0 : E' × ℝ) ρ).isConnected (nonempty_ball.mpr hρ_pos)
        |>.image _ hdy_cont.continuousOn
    rcases lt_trichotomy (deriv (fun t : ℝ ↦ Φ (0, t)) 0) 0 with hneg0 | h0 | hpos0
    · have hq_neg : deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2 < 0 := by
        by_contra hge
        push Not at hge
        have hq_pos : 0 < deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2 :=
          lt_of_le_of_ne hge (Ne.symm (hne_all q hq))
        have h0_mem : (0 : ℝ) ∈ (fun w : E' × ℝ ↦ deriv (fun t : ℝ ↦ Φ (w.1, t)) w.2) ''
            ball (0 : E' × ℝ) ρ :=
          hconn.Icc_subset ⟨0, mem_ball_self hρ_pos, rfl⟩ ⟨q, hq, rfl⟩ ⟨hneg0.le, hq_pos.le⟩
        obtain ⟨w, hw, hw0⟩ := h0_mem
        exact hne_all w hw hw0
      rw [realSignInt_neg hq_neg]
      exact (realSignInt_neg hneg0).symm
    · exact absurd h0 hdy0_ne
    · have hq_pos : 0 < deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2 := by
        by_contra hle
        push Not at hle
        have hq_neg : deriv (fun t : ℝ ↦ Φ (q.1, t)) q.2 < 0 :=
          lt_of_le_of_ne hle (hne_all q hq)
        have h0_mem : (0 : ℝ) ∈ (fun w : E' × ℝ ↦ deriv (fun t : ℝ ↦ Φ (w.1, t)) w.2) ''
            ball (0 : E' × ℝ) ρ :=
          hconn.Icc_subset ⟨q, hq, rfl⟩ ⟨0, mem_ball_self hρ_pos, rfl⟩ ⟨hq_neg.le, hpos0.le⟩
        obtain ⟨w, hw, hw0⟩ := h0_mem
        exact hne_all w hw hw0
      rw [realSignInt_pos hq_pos]
      exact (realSignInt_pos hpos0).symm
  -- Choose `r' > 0` and `δ > 0` with `closedBall 0 r' ×ˢ Icc (-δ) δ ⊆ ball (0 : E' × ℝ) ρ`.
  let r' : ℝ := ρ / 4
  let δ : ℝ := ρ / 4
  have hr'_pos : 0 < r' := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hbox_ball : closedBall (0 : E') r' ×ˢ Icc (-δ) δ ⊆ ball (0 : E' × ℝ) ρ := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    rw [mem_closedBall, dist_zero_right] at hx'
    rw [mem_Icc] at hy
    have hy' : ‖y‖ ≤ δ := by rw [Real.norm_eq_abs]; exact abs_le.mpr hy
    exact max_lt (lt_of_le_of_lt hx' (by dsimp [r']; linarith))
      (lt_of_le_of_lt hy' (by dsimp [δ]; linarith))
  -- Also ensure `Φ₀` has `0` as its ONLY critical point in `closedBall (0 : E') r'`.
  -- By `IsNondegenerateCriticalPoint` at `0`, `0` is an isolated critical point of `Φ₀`!
  have hndeg_Φ₀ : TauCeti.IsNondegenerateCriticalPoint Φ₀ 0 := by
    refine ⟨(hΦ.1.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (by simp),
      ?_, hhess'_nondeg⟩
    have := congrArg (InnerProductSpace.toDual ℝ E') hgrad'_0
    simpa [Φ₀] using this
  obtain ⟨c_iso, hc_iso_pos, h_iso⟩ := hndeg_Φ₀.exists_mul_norm_sub_le_norm_fderiv
  obtain ⟨r_iso, hr_iso_pos, hr_iso⟩ := Metric.eventually_nhds_iff.mp h_iso
  let r_sm : ℝ := min (r' / 2) (r_iso / 2)
  have hr_sm_pos : 0 < r_sm := lt_min (by positivity) (by positivity)
  have hΦ₀_uniq : ∀ x' ∈ closedBall (0 : E') r_sm, x' ≠ 0 → fderiv ℝ Φ₀ x' ≠ 0 := by
    intro x' hx' hne hfd0
    have hdist : dist x' 0 < r_iso :=
      lt_of_le_of_lt (mem_closedBall.mp hx')
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_iso_pos))
    have hle := hr_iso hdist
    rw [sub_zero, hfd0, norm_zero] at hle
    have hpos : 0 < c_iso * ‖x'‖ := mul_pos hc_iso_pos (norm_pos_iff.mpr hne)
    linarith
  -- Step 3: Smooth cutoff `χ` localized inside `ball (0 : E') r_sm ×ˢ Ioo (-δ / 2) (δ / 2)`.
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, hχ_tsupp⟩ :=
    (isCompact_singleton (x := (0 : E' × ℝ))).exists_contDiff_cutoff
      ((isOpen_ball (x := (0 : E')) (ε := r_sm)).prod (isOpen_Ioo (a := -δ / 2) (b := δ / 2)))
      (singleton_subset_iff.mpr (by
        refine ⟨mem_ball_self hr_sm_pos, ?_⟩
        change (0 : ℝ) ∈ Ioo (-δ / 2) (δ / 2)
        exact ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩))
  let F_near : 𝓢(E' × ℝ, ℂ) := cutoffMulPVSchwartz hχ_cd hχ_supp F
  let F_far : 𝓢(E' × ℝ, ℂ) := F - F_near
  -- Step 4: Rapid `O(s ^ (-N))` decay of the `F_far` contribution.
  have hfar_tsupp :
      tsupport (F_far : E' × ℝ → ℂ) ⊆ tsupport (F : E' × ℝ → ℂ) \ interior (χ ⁻¹' {1}) := by
    intro q hq
    have hsub_eq : (F_far : E' × ℝ → ℂ) = fun r ↦ ((1 - χ r : ℝ) : ℂ) * F r := by
      ext r
      change F r - ((χ r : ℂ) * F r) = ((1 - χ r : ℝ) : ℂ) * F r
      push_cast
      ring
    have hq1 : q ∈ tsupport (F : E' × ℝ → ℂ) := by
      have hsub_s : tsupport (F_far : E' × ℝ → ℂ) ⊆ tsupport (F : E' × ℝ → ℂ) := by
        rw [hsub_eq]
        exact tsupport_mul_subset_right
      exact hsub_s hq
    have hq2 : q ∉ interior (χ ⁻¹' {1}) := by
      intro hqin
      have hev : (F_far : E' × ℝ → ℂ) =ᶠ[𝓝 q] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hqin] with r hr
        have hχr : χ r = 1 := interior_subset hr
        simp [hsub_eq, hχr]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
    exact ⟨hq1, hq2⟩
  have h0_int_one : (0 : E' × ℝ) ∈ interior (χ ⁻¹' {1}) := hχ_one (mem_singleton 0)
  have hgrad'_cont : Continuous (fun q : E' × ℝ ↦ ‖∇ (fun y' : E' ↦ Φ (y', q.2)) q.1‖) := by
    have heq : (fun q : E' × ℝ ↦ ‖∇ (fun y' : E' ↦ Φ (y', q.2)) q.1‖) =
        fun q ↦ ‖(InnerProductSpace.toDual ℝ E').symm
          ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E' ℝ))‖ := by
      ext ⟨x', y⟩
      congr 2
      simp only [gradient]
      congr 1
      ext u
      have hdΦ : DifferentiableAt ℝ Φ (x', y) :=
        (hΦ.1.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have hc := HasFDerivAt.comp x' hdΦ.hasFDerivAt
        ((ContinuousLinearMap.id ℝ E').hasFDerivAt.prodMk (hasFDerivAt_const y x'))
      exact congrArg (fun L : E' →L[ℝ] ℝ ↦ L u) hc.fderiv
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ E').symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ E' (E' × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ E' ℝ)).continuous.comp
        ((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous))).norm
  have hfar_comp : IsCompact (tsupport (F_far : E' × ℝ → ℂ)) :=
    hF_supp.of_isClosed_subset isClosed_closure (hfar_tsupp.trans sdiff_subset)
  let K₀_slice : Set (E' × ℝ) := tsupport (F_far : E' × ℝ → ℂ) ∩ {q : E' × ℝ | q.2 = 0}
  have hK₀_slice_comp : IsCompact K₀_slice :=
    hfar_comp.inter_right (isClosed_eq continuous_snd continuous_const)
  have hK₀_slice_pos : ∀ q ∈ K₀_slice, 0 < ‖∇ (fun y' : E' ↦ Φ (y', q.2)) q.1‖ := by
    rintro ⟨x', y⟩ ⟨hq_far, hy0 : y = 0⟩
    subst hy0
    have hne0 : (x', (0 : ℝ)) ≠ 0 := fun h ↦ (hfar_tsupp hq_far).2 (h ▸ h0_int_one)
    have hx'0 : x' ≠ 0 := fun hx ↦ hne0 (by simp [hx])
    have hV_mem : (x', (0 : ℝ)) ∈ V := hFV (Or.inl (hfar_tsupp hq_far).1)
    rw [norm_pos_iff]
    exact hgrad'_ne x' hV_mem hx'0
  have hex_η : ∃ (η c₁ : ℝ), 0 < η ∧ η < 1 ∧ 0 < c₁ ∧
      ∀ q ∈ tsupport (F_far : E' × ℝ → ℂ), |q.2| ≤ η →
        c₁ ≤ ‖∇ (fun y' : E' ↦ Φ (y', q.2)) q.1‖ := by
    by_cases hK_emp : K₀_slice.Nonempty
    · obtain ⟨q₀, hq₀, hq₀_min⟩ := hK₀_slice_comp.exists_isMinOn hK_emp hgrad'_cont.continuousOn
      let c₁ : ℝ := ‖∇ (fun y' : E' ↦ Φ (y', q₀.2)) q₀.1‖ / 2
      have hc₁_pos : 0 < c₁ := half_pos (hK₀_slice_pos q₀ hq₀)
      let U_open : Set (E' × ℝ) := {q : E' × ℝ | c₁ < ‖∇ (fun y' : E' ↦ Φ (y', q.2)) q.1‖}
      have hU_open : IsOpen U_open := isOpen_lt continuous_const hgrad'_cont
      have hK_U : K₀_slice ⊆ U_open := fun q hq ↦
        lt_of_lt_of_le (half_lt_self (hK₀_slice_pos q₀ hq₀)) (hq₀_min hq)
      let B_bad : Set (E' × ℝ) := tsupport (F_far : E' × ℝ → ℂ) \ U_open
      by_cases hB_emp : B_bad.Nonempty
      · have hB_comp : IsCompact B_bad := hfar_comp.diff hU_open
        obtain ⟨q₁, hq₁, hq₁_min⟩ :=
          hB_comp.exists_isMinOn hB_emp (continuous_abs.comp continuous_snd).continuousOn
        have hq₁_y_ne : q₁.2 ≠ 0 := by
          intro hy0
          exact hq₁.2 (hK_U ⟨hq₁.1, hy0⟩)
        refine ⟨min (|q₁.2| / 2) (1 / 2), c₁, by positivity,
          by linarith [min_le_right (|q₁.2| / 2) (1 / 2)], hc₁_pos, fun q hq hqy ↦ ?_⟩
        by_cases hqU : q ∈ U_open
        · exact le_of_lt hqU
        · exfalso
          have hle : |q₁.2| ≤ |q.2| := hq₁_min ⟨hq, hqU⟩
          have hlt : |q.2| < |q₁.2| :=
            lt_of_le_of_lt (hqy.trans (min_le_left _ _)) (half_lt_self (abs_pos.mpr hq₁_y_ne))
          linarith
      · rw [not_nonempty_iff_eq_empty] at hB_emp
        refine ⟨1 / 2, c₁, by norm_num, by norm_num, hc₁_pos, fun q hq _ ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        have hmem : q ∈ B_bad := ⟨hq, not_lt.mpr (le_of_lt hlt)⟩
        rw [hB_emp] at hmem
        exact hmem
    · rw [not_nonempty_iff_eq_empty] at hK_emp
      by_cases hfar_emp : (tsupport (F_far : E' × ℝ → ℂ)).Nonempty
      · obtain ⟨q₁, hq₁, hq₁_min⟩ :=
          hfar_comp.exists_isMinOn hfar_emp (continuous_abs.comp continuous_snd).continuousOn
        have hq₁_y_ne : q₁.2 ≠ 0 := by
          intro hy0
          have hmem : q₁ ∈ K₀_slice := ⟨hq₁, hy0⟩
          rw [hK_emp] at hmem
          exact hmem
        refine ⟨min (|q₁.2| / 2) (1 / 2), 1, by positivity,
          by linarith [min_le_right (|q₁.2| / 2) (1 / 2)], zero_lt_one, fun q hq hqy ↦ ?_⟩
        exfalso
        have hle : |q₁.2| ≤ |q.2| := hq₁_min hq
        have hlt : |q.2| < |q₁.2| :=
          lt_of_le_of_lt (hqy.trans (min_le_left _ _)) (half_lt_self (abs_pos.mpr hq₁_y_ne))
        linarith
      · rw [not_nonempty_iff_eq_empty] at hfar_emp
        refine ⟨1 / 2, 1, by norm_num, by norm_num, zero_lt_one, fun q hq _ ↦ ?_⟩
        rw [hfar_emp] at hq
        exact False.elim hq
  obtain ⟨η, c₁, hη_pos, hη_lt_one, hc₁_pos, hgrad'_lb⟩ := hex_η
  obtain ⟨ζ, hζ_cd, _, hζ_one, hζ_supp, hζ_tsupp⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_contDiff_cutoff (isOpen_Ioo (a := -η) (b := η))
      (singleton_subset_iff.mpr ⟨by linarith, hη_pos⟩)
  let ζ_prod : E' × ℝ → ℝ := fun q ↦ ζ q.2
  have hζ_prod_cd : ContDiff ℝ ∞ ζ_prod := hζ_cd.comp contDiff_snd
  have hζ_prod_poly : HasPolyDerivativeBound ζ_prod := by
    have hζ_tg : Function.HasTemperateGrowth ζ := (hζ_supp.toSchwartzMap hζ_cd).hasTemperateGrowth
    have hcomp_tg : Function.HasTemperateGrowth ζ_prod :=
      hζ_tg.comp (ContinuousLinearMap.snd ℝ E' ℝ).hasTemperateGrowth
    exact hasPolyDerivativeBound_of_hasTemperateGrowth hcomp_tg
  have hζ_prod_cexp : HasPolyComplexDerivBound (fun q : E' × ℝ ↦ (ζ_prod q : ℂ)) := by
    obtain ⟨_, hb⟩ := hζ_prod_poly
    refine ⟨Complex.ofRealCLM.contDiff.comp hζ_prod_cd, fun k ↦ ?_⟩
    obtain ⟨C, M, hC, hbk⟩ := hb k
    refine ⟨C, M, hC, fun q ↦ ?_⟩
    have heq : (fun r : E' × ℝ ↦ (ζ_prod r : ℂ)) = ⇑Complex.ofRealLI ∘ ζ_prod := rfl
    have h1 := Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (f := ζ_prod) (x := q) (i := k) (n := ∞) (hζ_prod_cd.contDiffAt.of_le (by simp))
      (by simp)
    rw [heq, h1]
    exact hbk q
  let F_far_near : 𝓢(E' × ℝ, ℂ) :=
    mulPolyComplexSchwartz hζ_prod_cexp F_far
  let F_far_away : 𝓢(E' × ℝ, ℂ) := F_far - F_far_near
  have hfar_near_decay : (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦
        F_far_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((d' + 2 : ℕ) : ℝ) / 2)) := by
    have htsupp_fn : tsupport (F_far_near : E' × ℝ → ℂ) ⊆
        tsupport (F_far : E' × ℝ → ℂ) ∩ {q : E' × ℝ | |q.2| ≤ η} := by
      intro q hq
      have hq1 : q ∈ tsupport (F_far : E' × ℝ → ℂ) := tsupport_mul_subset_right hq
      have hq2 : |q.2| ≤ η := by
        by_contra hgt
        push Not at hgt
        have hnot_ζ : q.2 ∉ tsupport ζ := fun hmem ↦ by
          have := hζ_tsupp hmem
          rw [mem_Ioo] at this
          rcases le_or_gt q.2 0 with hle | hpos
          · rw [abs_of_nonpos hle] at hgt; linarith [this.1]
          · rw [abs_of_pos hpos] at hgt; linarith [this.2]
        have hev : (F_far_near : E' × ℝ → ℂ) =ᶠ[𝓝 q] 0 := by
          filter_upwards [continuous_snd.continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hnot_ζ)] with r hr
          change (ζ r.2 : ℂ) * F_far r = 0
          rw [hr]; simp
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
      exact ⟨hq1, hq2⟩
    have hdec := transversalNonstationaryPhase_pv_decay F_far_near hΦ hc₁_pos (M := 0)
      (fun q hq ↦ by
        have hmem := htsupp_fn hq
        simpa using hgrad'_lb q hmem.1 hmem.2) (d' + 2)
    refine hdec.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      abs_of_pos hs_pos, one_mul]
    refine Real.rpow_le_rpow_of_exponent_le hs ?_
    push_cast
    have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
    linarith
  have hfar_away_decay : (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦
        F_far_away q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((d' + 2 : ℕ) : ℝ) / 2)) := by
    obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior 0 (hζ_one (mem_singleton 0))
    have haway_zero : ∀ q : E' × ℝ, |q.2| < ε₀ → F_far_away q = 0 := by
      intro q hq
      have hmem : q.2 ∈ Metric.ball (0 : ℝ) ε₀ := by simpa [Real.dist_eq] using hq
      have hζq : ζ q.2 = 1 := interior_subset (hε₀_ball hmem)
      change F_far q - (ζ q.2 : ℂ) * F_far q = 0
      rw [hζq, Complex.ofReal_one, one_mul, sub_self]
    obtain ⟨ω_cut, hω_cd, _, hω_one, hω_supp, hω_tsupp⟩ :=
      (isCompact_Icc (a := -(ε₀ / 2)) (b := ε₀ / 2)).exists_contDiff_cutoff
        (isOpen_Ioo (a := -ε₀) (b := ε₀))
        (Icc_subset_Ioo (by linarith) (by linarith))
    let inv_y : ℝ → ℂ := fun y ↦ if y = 0 then 0 else (((1 - ω_cut y) / y : ℝ) : ℂ)
    have hinv_y_cd : ContDiff ℝ ∞ inv_y := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : |y| < ε₀ / 2
      · have hy_mem : y ∈ Icc (-(ε₀ / 2)) (ε₀ / 2) := abs_lt.mp hy |>.imp le_of_lt le_of_lt
        have hev : inv_y =ᶠ[𝓝 y] 0 := by
          filter_upwards [isOpen_interior.mem_nhds (hω_one hy_mem)] with t ht
          have hωt : ω_cut t = 1 := interior_subset ht
          by_cases ht0 : t = 0 <;> simp [inv_y, ht0, hωt]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · push Not at hy
        have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy; linarith
        have hev : inv_y =ᶠ[𝓝 y] fun t : ℝ ↦ (((1 - ω_cut t) / t : ℝ) : ℂ) := by
          filter_upwards [isOpen_ne.mem_nhds hy_ne] with t ht
          simp [inv_y, ht]
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y
          ((contDiffAt_const.sub (hω_cd.contDiffAt.of_le (by simp))).div
            contDiffAt_id hy_ne)).congr_of_eventuallyEq hev
    let G_away_fun : E' × ℝ → ℂ := fun q ↦ inv_y q.2 * F_far_away q
    have hG_away_cd : ContDiff ℝ ∞ G_away_fun :=
      (hinv_y_cd.comp contDiff_snd).mul (F_far_away.smooth (⊤ : ℕ∞))
    have haway_tsupp : tsupport (F_far_away : E' × ℝ → ℂ) ⊆ tsupport (F_far : E' × ℝ → ℂ) := by
      have hsub : (F_far_away : E' × ℝ → ℂ) = fun r ↦ ((1 - ζ_prod r : ℝ) : ℂ) * F_far r := by
        ext r
        change F_far r - (ζ_prod r : ℂ) * F_far r = _
        push_cast; ring
      rw [hsub]
      exact tsupport_mul_subset_right
    have hG_away_supp : HasCompactSupport G_away_fun :=
      HasCompactSupport.of_support_subset_isCompact hfar_comp fun q hq ↦
        haway_tsupp (subset_tsupport _ (Function.support_mul_subset_right _ _ hq))
    let G_away : 𝓢(E' × ℝ, ℂ) := hG_away_supp.toSchwartzMap hG_away_cd
    have hFG_away : ∀ q : E' × ℝ, q.2 ≠ 0 → F_far_away q = (q.2 : ℂ) * G_away q := by
      intro q hq0
      by_cases hy_lt : |q.2| < ε₀
      · rw [haway_zero q hy_lt, eq_comm, mul_eq_zero]
        right
        change inv_y q.2 * F_far_away q = 0
        rw [haway_zero q hy_lt, mul_zero]
      · push Not at hy_lt
        have hnot_ω : q.2 ∉ tsupport ω_cut := fun hmem ↦ by
          have := hω_tsupp hmem
          rw [mem_Ioo] at this
          rcases le_or_gt q.2 0 with hle | hpos
          · rw [abs_of_nonpos hle] at hy_lt; linarith [this.1]
          · rw [abs_of_pos hpos] at hy_lt; linarith [this.2]
        have hω0 : ω_cut q.2 = 0 := image_eq_zero_of_notMem_tsupport hnot_ω
        change F_far_away q = (q.2 : ℂ) * (inv_y q.2 * F_far_away q)
        simp only [inv_y, hq0, ↓reduceIte, hω0, sub_zero]
        rw [← mul_assoc]
        have h1 : (q.2 : ℂ) * (((1 / q.2 : ℝ) : ℂ)) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one,
            mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hq0)]
        rw [h1, one_mul]
    have hG_tsupp_V : tsupport (G_away : E' × ℝ → ℂ) ⊆ V := by
      intro q hq
      have hq_far : q ∈ tsupport (F_far : E' × ℝ → ℂ) :=
        haway_tsupp (tsupport_mul_subset_right hq)
      exact hFV (Or.inl (hfar_tsupp hq_far).1)
    by_cases hG_emp : (tsupport (G_away : E' × ℝ → ℂ)).Nonempty
    · have hfd_cont : Continuous (fun q : E' × ℝ ↦ ‖fderiv ℝ Φ q‖) :=
        ((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous).norm
      obtain ⟨q₀, hq₀, hq₀_min⟩ :=
        (hfar_comp.of_isClosed_subset isClosed_closure
          (tsupport_mul_subset_right.trans haway_tsupp)).exists_isMinOn
          hG_emp hfd_cont.continuousOn
      have hc_away : 0 < ‖fderiv ℝ Φ q₀‖ :=
        (norm_pos_iff (a := fderiv ℝ Φ q₀)).mpr (hfd_ne q₀ (hG_tsupp_V hq₀))
      have hdec := nonstationaryPhase_schwartz_decay_prod G_away hΦ hc_away
        (fun q hq ↦ hq₀_min hq) (d' + 2)
      refine (hdec.trans ?_).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      · refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs_pos : 0 < s := by linarith
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          abs_of_pos hs_pos, one_mul]
        refine Real.rpow_le_rpow_of_exponent_le hs ?_
        push_cast
        have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
        linarith
      · exact (pvIntegral_eq_integral_of_inv_mul F_far_away G_away
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul hΦ.1.continuous)))).measurable
          (fun q ↦ by
            dsimp only [Function.comp_apply, Pi.mul_apply]
            rw [show Complex.I * ((s * Φ q : ℝ) : ℂ) = ((s * Φ q : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I]) hFG_away).symm
    · rw [not_nonempty_iff_eq_empty] at hG_emp
      refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      have hG0 : (G_away : E' × ℝ → ℂ) = 0 := by
        ext q
        have hq : q ∉ tsupport (G_away : E' × ℝ → ℂ) := by simp [hG_emp]
        exact image_eq_zero_of_notMem_tsupport hq
      have hF0 : (F_far_away : E' × ℝ → ℂ) = 0 := by
        ext q
        by_cases hq0 : q.2 = 0
        · have habs : |q.2| < ε₀ := by simp [hq0, hε₀_pos]
          exact haway_zero q habs
        · rw [hFG_away q hq0, hG0, Pi.zero_apply, mul_zero]
      rw [hF0]
      simp only [Pi.zero_apply, zero_mul]
      exact (tendsto_nhds_unique (tendsto_pvTruncated 0)
        (by
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ ?_)
          simp [pvTruncated_def] : Tendsto (pvTruncated 0) (𝓝[>] 0) (𝓝 0))).symm
  -- Step 5: Change of variable `z = σ₀ (Φ(x', y) - Φ(x', 0))` and stationary phase on `F_near`.
  have hσ₀_pm : σ₀ = 1 ∨ σ₀ = -1 := by
    rcases lt_trichotomy (deriv (fun t : ℝ ↦ Φ (0, t)) 0) 0 with hneg | h0 | hpos
    · exact Or.inr (realSignInt_neg hneg)
    · exact absurd h0 hdy0_ne
    · exact Or.inl (realSignInt_pos hpos)
  have hσ₀_sq : (σ₀ : ℝ) * (σ₀ : ℝ) = 1 := by
    rcases hσ₀_pm with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hnear_tsupp : tsupport (F_near : E' × ℝ → ℂ) ⊆
      ball (0 : E') r_sm ×ˢ Ioo (-δ / 2) (δ / 2) := by
    have h1 : tsupport (F_near : E' × ℝ → ℂ) ⊆ tsupport χ := by
      rw [funext (cutoffMulPVSchwartz_apply hχ_cd hχ_supp F)]
      intro q hq
      by_contra hqχ
      have hev : (fun r : E' × ℝ ↦ (χ r : ℂ) * F r) =ᶠ[𝓝 q] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqχ] with r hr
        simp [hr]
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hq
    exact h1.trans hχ_tsupp
  -- Construct global smooth extension `Y_glob` of `y_inv (x', z) = (φ_loc.symm (x', σ₀ z)).2`.
  let u_fn : E' → ℝ → ℝ := fun x' y ↦ (σ₀ : ℝ) * (Φ (x', y) - Φ (x', 0))
  have hu_deriv : ∀ x' ∈ closedBall (0 : E') r', ∀ y ∈ Icc (-δ) δ,
      |deriv (fun t : ℝ ↦ Φ (0, t)) 0| / 2 < deriv (u_fn x') y := by
    intro x' hx' y hy
    have hq_ball : (x', y) ∈ ball (0 : E' × ℝ) ρ := hbox_ball ⟨hx', hy⟩
    obtain ⟨hsg, hlb⟩ := hsign_ball (x', y) hq_ball
    have hd_eq : deriv (u_fn x') y = (σ₀ : ℝ) * deriv (fun t : ℝ ↦ Φ (x', t)) y := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ Φ (x', t)) (deriv (fun t : ℝ ↦ Φ (x', t)) y) y :=
        (((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)).hasDerivAt
      simp [u_fn, ((hd1.sub_const (Φ (x', 0))).const_mul (σ₀ : ℝ)).deriv]
    rw [hd_eq]
    have hprod_abs : (σ₀ : ℝ) * deriv (fun t : ℝ ↦ Φ (x', t)) y =
        |deriv (fun t : ℝ ↦ Φ (x', t)) y| := by
      rcases lt_trichotomy (deriv (fun t : ℝ ↦ Φ (x', t)) y) 0 with hneg | h0 | hpos
      · have hσ : σ₀ = -1 := by rw [← hsg]; exact realSignInt_neg hneg
        have hσr : (σ₀ : ℝ) = -1 := by exact_mod_cast hσ
        rw [hσr, abs_of_neg hneg]; ring
      · rw [h0, abs_zero] at hlb
        linarith [abs_nonneg (deriv (fun t : ℝ ↦ Φ (0, t)) 0)]
      · have hσ : σ₀ = 1 := by rw [← hsg]; exact realSignInt_pos hpos
        have hσr : (σ₀ : ℝ) = 1 := by exact_mod_cast hσ
        rw [hσr, abs_of_pos hpos]; ring
    rw [hprod_abs]
    exact hlb
  have hu_mono : ∀ x' ∈ closedBall (0 : E') r', StrictMonoOn (u_fn x') (Icc (-δ) δ) := by
    intro x' hx'
    refine strictMonoOn_of_deriv_pos (convex_Icc (-δ) δ)
      (((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
        (σ₀ : ℝ)).continuous.continuousOn fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact lt_trans (by positivity) (hu_deriv x' hx' y (Ioo_subset_Icc_self hy))
  let y_inv : E' → ℝ → ℝ := fun x' z ↦ (φ_loc.symm (x', (σ₀ : ℝ) * z)).2
  let W_tgt : Set (E' × ℝ) :=
    {p : E' × ℝ | (p.1, (σ₀ : ℝ) * p.2) ∈ φ_loc.target} ∩
    {p : E' × ℝ | φ_loc.symm (p.1, (σ₀ : ℝ) * p.2) ∈
      ball (0 : E' × ℝ) ρ ∩ {q : E' × ℝ | (fderiv ℝ Ψ q).IsInvertible}}
  have hW_open : IsOpen W_tgt := by
    have hmap_cont : Continuous (fun p : E' × ℝ ↦ (p.1, (σ₀ : ℝ) * p.2)) := by fun_prop
    have h1 : IsOpen {p : E' × ℝ | (p.1, (σ₀ : ℝ) * p.2) ∈ φ_loc.target} :=
      φ_loc.open_target.preimage hmap_cont
    have h2 : ContinuousOn (fun p : E' × ℝ ↦ φ_loc.symm (p.1, (σ₀ : ℝ) * p.2))
        {p : E' × ℝ | (p.1, (σ₀ : ℝ) * p.2) ∈ φ_loc.target} :=
      φ_loc.continuousOn_symm.comp hmap_cont.continuousOn (fun _ hp ↦ hp)
    have h3 := h2.isOpen_inter_preimage h1
      ((isOpen_ball (x := (0 : E' × ℝ)) (ε := ρ)).inter hinv_open)
    convert h3 using 2
    ext a
    simp
  have hW_cd : ContDiffOn ℝ ∞ (fun p : E' × ℝ ↦ y_inv p.1 p.2) W_tgt := by
    intro p hp
    have hw_tgt : (p.1, (σ₀ : ℝ) * p.2) ∈ φ_loc.target := hp.1
    obtain ⟨e_q, he_q⟩ := hp.2.2
    have hΨ_fd : HasFDerivAt Ψ (e_q : (E' × ℝ) →L[ℝ] (E' × ℝ))
        (φ_loc.symm (p.1, (σ₀ : ℝ) * p.2)) :=
      he_q ▸ ((hΨ_cd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
        (by decide)).hasFDerivAt
    have hsymm_cd : ContDiffAt ℝ ∞ φ_loc.symm (p.1, (σ₀ : ℝ) * p.2) :=
      φ_loc.contDiffAt_symm hw_tgt hΨ_fd (hΨ_cd.contDiffAt)
    have hmap_cd : ContDiff ℝ ∞ (fun r : E' × ℝ ↦ (r.1, (σ₀ : ℝ) * r.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact ((contDiff_snd.contDiffAt).comp _ (hsymm_cd.comp p hmap_cd.contDiffAt)).contDiffWithinAt
  let L_z : Set (E' × ℝ) :=
    (fun q : E' × ℝ ↦ (q.1, u_fn q.1 q.2)) '' (closedBall (0 : E') r' ×ˢ Icc (-δ) δ)
  have hL_z_comp : IsCompact L_z :=
    ((isCompact_closedBall (0 : E') r').prod isCompact_Icc).image
      (continuous_fst.prodMk
        (continuous_const.mul ((hΦ.1.continuous).sub (hΦ.1.continuous.comp
          (continuous_fst.prodMk continuous_const)))))
  have hL_z_W : L_z ⊆ W_tgt := by
    rintro _ ⟨⟨x', y⟩, ⟨hx', hy⟩, rfl⟩
    have hq_ball : (x', y) ∈ ball (0 : E' × ℝ) ρ := hbox_ball ⟨hx', hy⟩
    have hq_src : (x', y) ∈ φ_loc.source := (hρ_sub hq_ball).1.1.2
    have hΨ_eq : Ψ (x', y) = (x', (σ₀ : ℝ) * u_fn x' y) := by
      ext
      · rfl
      · dsimp only [Ψ, G, u_fn]
        rw [← mul_assoc, hσ₀_sq, one_mul]
    have hw_tgt : (x', (σ₀ : ℝ) * u_fn x' y) ∈ φ_loc.target := by
      rw [← hΨ_eq]
      exact φ_loc.map_source hq_src
    have hleft : φ_loc.symm (x', (σ₀ : ℝ) * u_fn x' y) = (x', y) := by
      rw [← hΨ_eq]
      exact φ_loc.left_inv hq_src
    refine ⟨hw_tgt, ?_⟩
    change φ_loc.symm (x', (σ₀ : ℝ) * u_fn x' y) ∈
      ball (0 : E' × ℝ) ρ ∩ {q : E' × ℝ | (fderiv ℝ Ψ q).IsInvertible}
    rw [hleft]
    exact ⟨hq_ball, (hρ_sub hq_ball).1.2⟩
  -- Extend `y_inv` smoothly to `Y_glob : E' × ℝ → ℝ` equal to `y_inv` on a neighborhood of `L_z`.
  obtain ⟨η_W, hη_W_cd, _, hη_W_one, hη_W_supp, hη_W_tsupp⟩ :=
    hL_z_comp.exists_contDiff_cutoff hW_open hL_z_W
  let Y_glob : E' × ℝ → ℝ := fun p ↦ η_W p * y_inv p.1 p.2
  have hY_glob_cd : ContDiff ℝ ∞ Y_glob := by
    have h1 : ContDiff ℝ ∞ (fun p : E' × ℝ ↦ η_W p • y_inv p.1 p.2) :=
      hW_cd.contDiff_smul_of_tsupport_subset hW_open ((hη_W_cd.of_le (by simp)).contDiffOn)
        hη_W_tsupp
    simpa only [smul_eq_mul] using h1
  have hY_glob_eq : ∀ᶠ p in 𝓝ˢ L_z, Y_glob p = y_inv p.1 p.2 := by
    rw [eventually_nhdsSet_iff_forall]
    intro p hp
    filter_upwards [isOpen_interior.mem_nhds (hη_W_one hp)] with r hr
    have hηr : η_W r = 1 := interior_subset hr
    simp [Y_glob, hηr]
  -- Hadamard factorization `Y_glob (x', z) - Y_glob (x', 0) = z * q_had (x', z)`
  -- where `q_had > 0` on `L_z`.
  let dY_dz : E' × ℝ → ℝ := fun p ↦ deriv (fun t : ℝ ↦ Y_glob (p.1, t)) p.2
  have hdY_dz_cd : ContDiff ℝ ∞ dY_dz := by
    have heq : dY_dz = fun p : E' × ℝ ↦ fderiv ℝ Y_glob p (0, 1) := by
      ext ⟨x', z⟩
      have hd : DifferentiableAt ℝ Y_glob (x', z) :=
        (hY_glob_cd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have hc := HasFDerivAt.comp z hd.hasFDerivAt
        ((hasFDerivAt_const x' z).prodMk (hasFDerivAt_id z))
      simpa [dY_dz, Function.comp_def] using hc.hasDerivAt.deriv
    rw [heq]
    exact ((hY_glob_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const)
  let q_had : E' × ℝ → ℝ :=
    fun p ↦ segmentAverage (fun _ : ℝ ↦ 1) (fun t : ℝ ↦ dY_dz (p.1, t)) 0 p.2
  have hq_had_cd : ContDiff ℝ ∞ q_had := by
    have hcd := (hdY_dz_cd.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ∞)).contDiff_segmentAverage_param
      (intervalIntegrable_const (c := (1 : ℝ))) 0
    simpa [q_had] using hcd
  have hY_eq_mul_q : ∀ (x' : E') (z : ℝ), Y_glob (x', z) - Y_glob (x', 0) = z * q_had (x', z) := by
    intro x' z
    let sliceY : ℝ → ℝ := fun t ↦ Y_glob (x', t)
    have hslice_cd : ContDiff ℝ ∞ sliceY :=
      hY_glob_cd.comp (contDiff_const.prodMk contDiff_id)
    have hhad := ContDiff.sub_eq_hadamardFactor_apply sliceY
      (hslice_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) 0 z
    rw [sub_zero] at hhad
    have hfd_slice : fderiv ℝ sliceY = fun t : ℝ ↦
        (ContinuousLinearMap.id ℝ ℝ).smulRight (dY_dz (x', t)) := by
      ext t
      have hd : DifferentiableAt ℝ sliceY t :=
        (hslice_cd.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have hder : deriv sliceY t = fderiv ℝ sliceY t 1 := hd.hasDerivAt.deriv
      have hsc : fderiv ℝ sliceY t 1 = deriv sliceY t := hder.symm
      simp [dY_dz, sliceY, hsc]
    have hseg_apply : (hadamardFactor sliceY 0 z) z = z * q_had (x', z) := by
      have h_int : IntegrableOn
          (fun t : ℝ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (dY_dz (x', t * z)))
          (Set.Icc (0 : ℝ) 1) volume :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
          (hdY_dz_cd.continuous.comp
            (continuous_const.prodMk (continuous_id.mul continuous_const)))).integrableOn_Icc
      rw [congrFun (hadamardFactor_eq_integral_Icc sliceY 0) z, hfd_slice]
      simp only [zero_add, sub_zero, smul_eq_mul]
      rw [ContinuousLinearMap.integral_apply h_int z]
      dsimp only [q_had]
      rw [congrFun (segmentAverage_eq_integral_Icc _ _ 0) z]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        zero_add, one_mul]
      rw [← integral_const_mul]
    exact hhad.trans hseg_apply
  -- Show `0 < q_had p` for all `p ∈ L_z`.
  have hq_had_pos_Lz : ∀ p ∈ L_z, 0 < q_had p := by
    rintro _ ⟨q, ⟨hx', hy⟩, rfl⟩
    rcases q with ⟨x', y⟩
    dsimp only at hx' hy
    have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
    have h0_mem : (x', (0 : ℝ)) ∈ L_z :=
      ⟨(x', 0), ⟨hx', h0_cc⟩, by simp [u_fn]⟩
    have hY0 : Y_glob (x', 0) = 0 := by
      have h1 := (eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', 0) h0_mem).self_of_nhds
      have hq0_src : (x', (0 : ℝ)) ∈ φ_loc.source := (hρ_sub (hbox_ball ⟨hx', h0_cc⟩)).1.1.2
      have hΨ0x : Ψ (x', 0) = (x', 0) := by simp [Ψ, G]
      rw [h1]
      dsimp only [y_inv]
      rw [mul_zero, ← hΨ0x]
      exact congrArg Prod.snd (φ_loc.left_inv hq0_src)
    have hYz_eq : Y_glob (x', u_fn x' y) = y := by
      have hmem_Lz : (x', u_fn x' y) ∈ L_z := ⟨(x', y), ⟨hx', hy⟩, rfl⟩
      have h1 := (eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', u_fn x' y) hmem_Lz).self_of_nhds
      have hq_src : (x', y) ∈ φ_loc.source := (hρ_sub (hbox_ball ⟨hx', hy⟩)).1.1.2
      have hΨ_eq : Ψ (x', y) = (x', (σ₀ : ℝ) * u_fn x' y) := by
        ext
        · rfl
        · dsimp only [Ψ, G, u_fn]; rw [← mul_assoc, hσ₀_sq, one_mul]
      rw [h1]
      dsimp only [y_inv]
      rw [← hΨ_eq]
      exact congrArg Prod.snd (φ_loc.left_inv hq_src)
    dsimp only
    by_cases hy0 : y = 0
    · subst hy0
      have hu0 : u_fn x' 0 = 0 := by simp [u_fn]
      rw [hu0]
      dsimp only [q_had]
      rw [segmentAverage_zero, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero,
        one_mul, one_mul]
      -- `dY_dz (x', 0) = (deriv (u_fn x') 0)⁻¹ > 0`
      have hev_slice : (fun t : ℝ ↦ Y_glob (x', t)) =ᶠ[𝓝 (0 : ℝ)] y_inv x' := by
        have hnhds := eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', 0) h0_mem
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnhds]
          with t ht
        exact ht
      rw [show dY_dz (x', 0) = deriv (y_inv x') 0 from hev_slice.deriv_eq]
      have hinv_id : (fun t : ℝ ↦ y_inv x' (u_fn x' t)) =ᶠ[𝓝 (0 : ℝ)] id := by
        filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) (by linarith : (0 : ℝ) < δ)] with t ht
        have hq_src : (x', t) ∈ φ_loc.source :=
          (hρ_sub (hbox_ball ⟨hx', Ioo_subset_Icc_self ht⟩)).1.1.2
        have hΨ_eq : Ψ (x', t) = (x', (σ₀ : ℝ) * u_fn x' t) := by
          ext
          · rfl
          · dsimp only [Ψ, G, u_fn]; rw [← mul_assoc, hσ₀_sq, one_mul]
        dsimp only [y_inv, id_eq]
        rw [← hΨ_eq]
        exact congrArg Prod.snd (φ_loc.left_inv hq_src)
      have hd_u0 : HasDerivAt (u_fn x') (deriv (u_fn x') 0) 0 :=
        ((((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
          (σ₀ : ℝ)).contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt
          (by decide) |>.hasDerivAt
      have hd_y0 : HasDerivAt (y_inv x') (deriv (y_inv x') 0) 0 := by
        have hcd_W : ContDiffAt ℝ ∞ (fun p : E' × ℝ ↦ y_inv p.1 p.2) (x', 0) :=
          hW_cd.contDiffAt (hW_open.mem_nhds (hL_z_W h0_mem))
        have hd_diff : DifferentiableAt ℝ (y_inv x') 0 :=
          ((hcd_W.comp (0 : ℝ) (contDiff_const.prodMk contDiff_id).contDiffAt).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
        exact hd_diff.hasDerivAt
      have hchain : deriv (y_inv x') 0 * deriv (u_fn x') 0 = 1 := by
        have hu0' : u_fn x' 0 = 0 := hu0
        have hd_y0' : HasDerivAt (y_inv x') (deriv (y_inv x') 0) (u_fn x' 0) :=
          hu0'.symm ▸ hd_y0
        have hc := HasDerivAt.comp (0 : ℝ) hd_y0' hd_u0
        have h1 : deriv (y_inv x' ∘ u_fn x') 0 = deriv id 0 := hinv_id.deriv_eq
        rw [hc.deriv] at h1
        simpa using h1
      have hdu_pos : 0 < deriv (u_fn x') 0 :=
        lt_trans (by positivity) (hu_deriv x' hx' 0 h0_cc)
      have hdy_pos : 0 < deriv (y_inv x') 0 := by nlinarith
      exact hdy_pos
    · have hmul_eq : u_fn x' y * q_had (x', u_fn x' y) = y := by
        have h1 := hY_eq_mul_q x' (u_fn x' y)
        rw [hY0, hYz_eq, sub_zero] at h1
        exact h1.symm
      have hu0 : u_fn x' 0 = 0 := by simp [u_fn]
      rcases lt_trichotomy y 0 with hneg | rfl | hpos
      · have hu_neg : u_fn x' y < 0 := by
          rw [← hu0]; exact (hu_mono x' hx') hy h0_cc hneg
        nlinarith
      · exact absurd rfl hy0
      · have hu_pos : 0 < u_fn x' y := by
          rw [← hu0]; exact (hu_mono x' hx') h0_cc hy hpos
        nlinarith
  -- Construct smooth cutoff `η_L` equal to `1` on `L_z` and compactly supported inside
  -- `{p ∈ W_tgt | 0 < q_had p ∧ Y_glob p = y_inv p.1 p.2}`.
  let U_pos : Set (E' × ℝ) :=
    W_tgt ∩ {p : E' × ℝ | 0 < q_had p} ∩ interior {p : E' × ℝ | Y_glob p = y_inv p.1 p.2}
  have hU_pos_open : IsOpen U_pos :=
    (hW_open.inter (isOpen_lt continuous_const hq_had_cd.continuous)).inter isOpen_interior
  have hL_z_U : L_z ⊆ U_pos := fun p hp ↦
    ⟨⟨hL_z_W hp, hq_had_pos_Lz p hp⟩,
      mem_interior_iff_mem_nhds.mpr (eventually_nhdsSet_iff_forall.mp hY_glob_eq p hp)⟩
  obtain ⟨η_L, hη_L_cd, _, hη_L_one, hη_L_supp, hη_L_tsupp⟩ :=
    hL_z_comp.exists_contDiff_cutoff hU_pos_open hL_z_U
  -- Define the pulled-back Schwartz amplitude `E_schwartz : 𝓢(E' × ℝ, ℂ)`.
  let E_fun : E' × ℝ → ℂ := fun p ↦
    ((η_L p * (q_had p)⁻¹ * dY_dz p : ℝ) : ℂ) * F_near (p.1, Y_glob p)
  have hE_cd : ContDiff ℝ ∞ E_fun := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U_pos
    · have hq_ne : q_had p ≠ 0 := hp.1.2.ne'
      have h1 : ContDiffAt ℝ ∞ (fun r : E' × ℝ ↦ η_L r * (q_had r)⁻¹ * dY_dz r) p :=
        ((hη_L_cd.contDiffAt).mul (hq_had_cd.contDiffAt.inv hq_ne)).mul hdY_dz_cd.contDiffAt
      have h2 : ContDiffAt ℝ ∞ (fun r : E' × ℝ ↦ F_near (r.1, Y_glob r)) p :=
        ((F_near.smooth (⊤ : ℕ∞)).contDiffAt).comp p
          (contDiff_fst.contDiffAt.prodMk hY_glob_cd.contDiffAt)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p h1).mul h2
    · have hp_not_tsupp : p ∉ tsupport η_L := fun hmem ↦ hp (hη_L_tsupp hmem)
      have hev : E_fun =ᶠ[𝓝 p] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp_not_tsupp] with r hr
        simp [E_fun, hr]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hE_supp : HasCompactSupport E_fun := by
    have hsub1 : tsupport E_fun ⊆
        tsupport (fun p : E' × ℝ ↦ ((η_L p * (q_had p)⁻¹ * dY_dz p : ℝ) : ℂ)) :=
      tsupport_mul_subset_left
    have hsub2 : tsupport (fun p : E' × ℝ ↦ ((η_L p * (q_had p)⁻¹ * dY_dz p : ℝ) : ℂ)) ⊆
        tsupport (fun p : E' × ℝ ↦ η_L p * (q_had p)⁻¹ * dY_dz p) :=
      tsupport_comp_subset Complex.ofReal_zero _
    have hsub3 : tsupport (fun p : E' × ℝ ↦ η_L p * (q_had p)⁻¹ * dY_dz p) ⊆
        tsupport (fun p : E' × ℝ ↦ η_L p * (q_had p)⁻¹) :=
      tsupport_mul_subset_left
    have hsub4 : tsupport (fun p : E' × ℝ ↦ η_L p * (q_had p)⁻¹) ⊆ tsupport η_L :=
      tsupport_mul_subset_left
    exact hη_L_supp.of_isClosed_subset isClosed_closure
      (hsub1.trans (hsub2.trans (hsub3.trans hsub4)))
  let E_schwartz : 𝓢(E' × ℝ, ℂ) := hE_supp.toSchwartzMap hE_cd
  have hE00 : E_schwartz (0, 0) = F 0 := by
    have h00_Lz : ((0 : E'), (0 : ℝ)) ∈ L_z :=
      ⟨(0, 0), ⟨mem_closedBall_self hr'_pos.le, ⟨by linarith, by linarith⟩⟩, by simp [u_fn]⟩
    have hη00 : η_L (0, 0) = 1 := interior_subset (hη_L_one h00_Lz)
    have hY00 : Y_glob (0, 0) = 0 := by
      have h1 := (eventually_nhdsSet_iff_forall.mp hY_glob_eq (0, 0) h00_Lz).self_of_nhds
      rw [h1]
      change (φ_loc.symm ((0 : E'), (σ₀ : ℝ) * (0 : ℝ))).2 = 0
      rw [mul_zero]
      change (φ_loc.symm (0 : E' × ℝ)).2 = 0
      rw [← hΨ0]
      exact congrArg Prod.snd (φ_loc.left_inv h0_src)
    have hq00 : q_had (0, 0) = dY_dz (0, 0) := by
      dsimp only [q_had]
      rw [segmentAverage_zero, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
        sub_zero, one_mul, one_mul]
    have hdY00_ne : dY_dz (0, 0) ≠ 0 := by
      rw [← hq00]; exact (hq_had_pos_Lz (0, 0) h00_Lz).ne'
    have hχ00 : χ (0, 0) = 1 := interior_subset (hχ_one (mem_singleton 0))
    change ((η_L (0, 0) * (q_had (0, 0))⁻¹ * dY_dz (0, 0) : ℝ) : ℂ) *
        ((χ (0, Y_glob (0, 0)) : ℂ) * F (0, Y_glob (0, 0))) = F 0
    rw [hη00, hY00, hq00, one_mul, inv_mul_cancel₀ hdY00_ne, Complex.ofReal_one, one_mul,
      hχ00, Complex.ofReal_one, one_mul]
    rfl
  -- Pointwise identity between the `x'`-sliced `pvIntegral1D` of `F_near` and `E_schwartz`.
  have hslice_cov : ∀ (x' : E') (s : ℝ),
      pvIntegral1D (fun y : ℝ ↦
        F_near (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))) =
      pvIntegral1D (fun z : ℝ ↦
        E_schwartz (x', z) *
          Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) := by
    intro x' s
    by_cases hx' : x' ∈ closedBall (0 : E') r'
    · -- Apply `pvIntegral1D_comp_monotone` on `[-δ, δ]` with `z = u_fn x'` and `x_inv = y_inv x'`.
      have hcd_F_exp : ContDiff ℝ ∞
          (fun y : ℝ ↦ Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))) :=
        Complex.contDiff_exp.comp
          ((contDiff_const (c := Complex.I)).mul
            (Complex.ofRealCLM.contDiff.comp
              ((contDiff_const (c := s)).mul
                (hΦ.1.comp ((contDiff_const (c := x')).prodMk contDiff_id)))))
      let F_sl : 𝓢(ℝ, ℂ) :=
        { toFun := fun y : ℝ ↦
            F_near (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))
          smooth' := (((F_near.smooth (⊤ : ℕ∞)).comp
            ((contDiff_const (c := x')).prodMk contDiff_id)).mul hcd_F_exp)
          decay' := fun p m ↦ by
            have hpoly : HasPolyComplexDerivBound
                (fun y : ℝ ↦ Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))) := by
              obtain ⟨C, M, hC, hb⟩ := hasPolyComplexDerivBound_cexp_phase
                (hasPolyDerivativeBound_comp_prod_left hΦ x')
              exact ⟨hcd_F_exp, fun k ↦ ⟨C k * (1 + |s|) ^ k, M k,
                mul_pos (hC k) (pow_pos (by linarith [abs_nonneg s]) k), hb s k⟩⟩
            obtain ⟨C, _, hC⟩ := (mulPolyComplexSchwartz hpoly (schwartzSlice F_near x')).decay p m
            refine ⟨C, fun y ↦ ?_⟩
            have h1 := hC y
            change ‖y‖ ^ p *
              ‖iteratedFDeriv ℝ m
                (fun x : ℝ ↦
                  Complex.exp (Complex.I * ((s * Φ (x', x) : ℝ) : ℂ)) * F_near (x', x)) y‖ ≤
              C at h1
            simpa [mul_comm] using h1 }
      have hcd_E_exp : ContDiff ℝ ∞
          (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) :=
        Complex.contDiff_exp.comp
          ((contDiff_const (c := Complex.I)).mul
            (Complex.ofRealCLM.contDiff.comp
              ((contDiff_const (c := s)).mul
                ((contDiff_const (c := Φ₀ x')).add
                  ((contDiff_const (c := (σ₀ : ℝ))).mul contDiff_id)))))
      let E_sl : 𝓢(ℝ, ℂ) :=
        { toFun := fun z : ℝ ↦
            E_schwartz (x', z) *
              Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))
          smooth' := (((E_schwartz.smooth (⊤ : ℕ∞)).comp
            ((contDiff_const (c := x')).prodMk contDiff_id)).mul hcd_E_exp)
          decay' := fun p m ↦ by
            have htg : Function.HasTemperateGrowth
                (fun z : ℝ ↦
                  Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) := by
              have hlin : Function.HasTemperateGrowth
                  (fun z : ℝ ↦ Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ))) :=
                hasTemperateGrowth_cexp_linear (s * (σ₀ : ℝ))
              have heq : (fun z : ℝ ↦
                  Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) =
                  fun z ↦ Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) *
                    Complex.exp (Complex.I * ((s * (σ₀ : ℝ) * z : ℝ) : ℂ)) := by
                ext z
                rw [show s * (Φ₀ x' + (σ₀ : ℝ) * z) = s * Φ₀ x' + s * (σ₀ : ℝ) * z by ring,
                  Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
              rw [heq]
              exact (Function.HasTemperateGrowth.const _).mul hlin
            obtain ⟨C, _, hC⟩ := ((schwartzSlice E_schwartz x').smulLeftCLM ℂ
              (fun z : ℝ ↦
                Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)))).decay p m
            have heq_fn :
                (⇑((schwartzSlice E_schwartz x').smulLeftCLM ℂ
                  (fun z : ℝ ↦
                    Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))))) =
                fun z : ℝ ↦
                  E_schwartz (x', z) *
                    Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)) := by
              ext w
              rw [SchwartzMap.smulLeftCLM_apply_apply htg, schwartzSlice_apply, smul_eq_mul,
                mul_comm]
            refine ⟨C, fun z ↦ ?_⟩
            have h1 := hC z
            rwa [heq_fn] at h1 }
      have hF_sl_apply : ∀ y : ℝ, F_sl y =
          F_near (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ)) := fun _ ↦ rfl
      have hE_sl_apply : ∀ z : ℝ, E_sl z =
          E_schwartz (x', z) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ)) := fun _ ↦ rfl
      refine pvIntegral1D_comp_monotone (F := F_sl) (E := E_sl) (a := -δ) (b := δ)
        (by linarith) hδ_pos
        (z := u_fn x') (x_inv := y_inv x')
        ((((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
          (σ₀ : ℝ)).of_le (by simp))
        (by simp [u_fn])
        (fun y hy ↦ lt_trans (by positivity) (hu_deriv x' hx' y hy))
        ?_ ?_ ?_ ?_ ?_ ?_
      · -- `ContinuousOn (y_inv x') (Icc (u_fn x' (-δ)) (u_fn x' δ))`
        intro z hz
        obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ)
          ((((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
            (σ₀ : ℝ)).continuous.continuousOn) hz
        have hmem_Lz : (x', u_fn x' y) ∈ L_z := ⟨(x', y), ⟨hx', hy⟩, rfl⟩
        exact ((hW_cd.contDiffAt (hW_open.mem_nhds (hL_z_W hmem_Lz))).continuousAt.comp
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
      · -- `∀ y ∈ Icc (-δ) δ, y_inv x' (u_fn x' y) = y`
        intro y hy
        have hq_src : (x', y) ∈ φ_loc.source := (hρ_sub (hbox_ball ⟨hx', hy⟩)).1.1.2
        have hΨ_eq : Ψ (x', y) = (x', (σ₀ : ℝ) * u_fn x' y) := by
          ext
          · rfl
          · dsimp only [Ψ, G, u_fn]; rw [← mul_assoc, hσ₀_sq, one_mul]
        dsimp only [y_inv]
        rw [← hΨ_eq]
        exact congrArg Prod.snd (φ_loc.left_inv hq_src)
      · -- `∀ u ∈ Icc (u_fn x' (-δ)) (u_fn x' δ), u_fn x' (y_inv x' u) = u`
        intro u hu
        obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ)
          ((((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
            (σ₀ : ℝ)).continuous.continuousOn) hu
        have hq_src : (x', y) ∈ φ_loc.source := (hρ_sub (hbox_ball ⟨hx', hy⟩)).1.1.2
        have hΨ_eq : Ψ (x', y) = (x', (σ₀ : ℝ) * u_fn x' y) := by
          ext
          · rfl
          · dsimp only [Ψ, G, u_fn]; rw [← mul_assoc, hσ₀_sq, one_mul]
        have hy_eq : y_inv x' (u_fn x' y) = y := by
          dsimp only [y_inv]; rw [← hΨ_eq]; exact congrArg Prod.snd (φ_loc.left_inv hq_src)
        change u_fn x' (y_inv x' (u_fn x' y)) = u_fn x' y
        rw [hy_eq]
      · -- `hF_supp` on `[-δ / 2, δ / 2] ⊆ (-δ, δ)`
        refine ⟨-(δ / 2), δ / 2, by linarith, by linarith, by linarith, by linarith, fun y hy ↦ ?_⟩
        have hnot_F : (x', y) ∉ tsupport (F_near : E' × ℝ → ℂ) := by
          intro hmem
          have hy_ioo := (hnear_tsupp hmem).2
          rw [mem_Ioo] at hy_ioo
          exact hy ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
        rw [hF_sl_apply, image_eq_zero_of_notMem_tsupport hnot_F, zero_mul]
      · -- `hE_supp : ∀ u ∉ Ioo (u_fn x' (-δ)) (u_fn x' δ), E_sl u = 0`
        intro u hu
        by_cases hu_U : (x', u) ∈ U_pos
        · -- Even on `U_pos`, `y_inv x' u ∉ Icc (-δ) δ` if `u ∉ Ioo (u_fn x' (-δ)) (u_fn x' δ)`!
          have hY_eq : Y_glob (x', u) = y_inv x' u := interior_subset hu_U.2
          have hnot_F : (x', y_inv x' u) ∉ tsupport (F_near : E' × ℝ → ℂ) := by
            intro hmem
            have hy_ioo := (hnear_tsupp hmem).2
            have hy_cc : y_inv x' u ∈ Icc (-δ) δ :=
              ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
            have hy_ioo' : y_inv x' u ∈ Ioo (-δ) δ :=
              ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩
            have hu_back : u_fn x' (y_inv x' u) = u := by
              have hw_tgt : (x', (σ₀ : ℝ) * u) ∈ φ_loc.target := hu_U.1.1.1
              have hΨ_y := φ_loc.right_inv hw_tgt
              have h1 := congrArg Prod.fst hΨ_y
              have h2 := congrArg Prod.snd hΨ_y
              change (φ_loc.symm (x', (σ₀ : ℝ) * u)).1 = x' at h1
              change Φ (φ_loc.symm (x', (σ₀ : ℝ) * u)) -
                  Φ ((φ_loc.symm (x', (σ₀ : ℝ) * u)).1, 0) = (σ₀ : ℝ) * u at h2
              rw [h1] at h2
              have hpair : φ_loc.symm (x', (σ₀ : ℝ) * u) = (x', y_inv x' u) :=
                Prod.ext h1 rfl
              rw [hpair] at h2
              calc u_fn x' (y_inv x' u) = (σ₀ : ℝ) * ((σ₀ : ℝ) * u) := by
                    dsimp only [u_fn]; rw [h2]
                _ = ((σ₀ : ℝ) * (σ₀ : ℝ)) * u := by ring
                _ = u := by rw [hσ₀_sq, one_mul]
            apply hu
            rw [← hu_back, mem_Ioo]
            exact ⟨(hu_mono x' hx') ⟨le_refl (-δ), by linarith⟩ hy_cc hy_ioo'.1,
              (hu_mono x' hx') hy_cc ⟨by linarith, le_refl δ⟩ hy_ioo'.2⟩
          rw [hE_sl_apply]
          change E_fun (x', u) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * u) : ℝ) : ℂ)) = 0
          dsimp only [E_fun]
          rw [hY_eq, image_eq_zero_of_notMem_tsupport hnot_F]
          simp
        · have hnot_η : (x', u) ∉ tsupport η_L := fun hmem ↦ hu_U (hη_L_tsupp hmem)
          rw [hE_sl_apply]
          change E_fun (x', u) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * u) : ℝ) : ℂ)) = 0
          dsimp only [E_fun]
          rw [image_eq_zero_of_notMem_tsupport hnot_η]
          simp
      · -- `hE_eq` on `Ioo (u_fn x' (-δ)) (u_fn x' δ) \ {0}`
        intro u ⟨hu_ioo, hu0⟩
        obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by linarith : -δ ≤ δ)
          ((((hΦ.1.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).const_smul
            (σ₀ : ℝ)).continuous.continuousOn) (Ioo_subset_Icc_self hu_ioo)
        have hu0' : u_fn x' y ≠ 0 := hu0
        have h0_cc : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, by linarith⟩
        have hmem_Lz : (x', u_fn x' y) ∈ L_z := ⟨(x', y), ⟨hx', hy⟩, rfl⟩
        have hη1 : η_L (x', u_fn x' y) = 1 := interior_subset (hη_L_one hmem_Lz)
        have hY_eq : Y_glob (x', u_fn x' y) = y_inv x' (u_fn x' y) :=
          (eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', u_fn x' y) hmem_Lz).self_of_nhds
        have h0_mem : (x', (0 : ℝ)) ∈ L_z :=
          ⟨(x', 0), ⟨hx', h0_cc⟩, by simp [u_fn]⟩
        have hY0 : Y_glob (x', 0) = 0 := by
          have h1 := (eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', 0) h0_mem).self_of_nhds
          have hq0_src : (x', (0 : ℝ)) ∈ φ_loc.source :=
            (hρ_sub (hbox_ball ⟨hx', h0_cc⟩)).1.1.2
          have hΨ0x : Ψ (x', 0) = (x', 0) := by simp [Ψ, G]
          rw [h1]
          dsimp only [y_inv]
          rw [mul_zero, ← hΨ0x]
          exact congrArg Prod.snd (φ_loc.left_inv hq0_src)
        have hmul_q : u_fn x' y * q_had (x', u_fn x' y) = y_inv x' (u_fn x' y) := by
          have h1 := hY_eq_mul_q x' (u_fn x' y)
          rw [hY0, hY_eq, sub_zero] at h1
          exact h1.symm
        have hy_inv_ne : y_inv x' (u_fn x' y) ≠ 0 := by
          intro h0
          rw [h0] at hmul_q
          rcases mul_eq_zero.mp hmul_q with hu_z | hq_z
          · exact hu0' hu_z
          · exact (hq_had_pos_Lz (x', u_fn x' y) hmem_Lz).ne' hq_z
        have hq_inv : (q_had (x', u_fn x' y))⁻¹ = u_fn x' y / y_inv x' (u_fn x' y) := by
          rw [← hmul_q]
          field_simp [hu0']
        have hdY_eq : dY_dz (x', u_fn x' y) = deriv (y_inv x') (u_fn x' y) := by
          have hnhds := eventually_nhdsSet_iff_forall.mp hY_glob_eq (x', u_fn x' y) hmem_Lz
          have hev_t : (fun t : ℝ ↦ Y_glob (x', t)) =ᶠ[𝓝 (u_fn x' y)] y_inv x' := by
            filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hnhds]
              with t ht
            exact ht
          exact hev_t.deriv_eq
        have hphase_eq : Φ (x', y_inv x' (u_fn x' y)) = Φ₀ x' + (σ₀ : ℝ) * u_fn x' y := by
          have hq_src : (x', y) ∈ φ_loc.source := (hρ_sub (hbox_ball ⟨hx', hy⟩)).1.1.2
          have hΨ_eq : Ψ (x', y) = (x', (σ₀ : ℝ) * u_fn x' y) := by
            ext
            · rfl
            · dsimp only [Ψ, G, u_fn]; rw [← mul_assoc, hσ₀_sq, one_mul]
          have hy_back : y_inv x' (u_fn x' y) = y := by
            dsimp only [y_inv]; rw [← hΨ_eq]
            exact congrArg Prod.snd (φ_loc.left_inv hq_src)
          rw [hy_back]
          dsimp only [Φ₀, u_fn]
          rw [← mul_assoc, hσ₀_sq, one_mul]
          ring
        rw [hE_sl_apply, hF_sl_apply]
        have hE_val : E_schwartz (x', u_fn x' y) =
            ((u_fn x' y / y_inv x' (u_fn x' y) * deriv (y_inv x') (u_fn x' y) : ℝ) : ℂ) *
              F_near (x', y_inv x' (u_fn x' y)) := by
          change ((η_L (x', u_fn x' y) * (q_had (x', u_fn x' y))⁻¹ *
              dY_dz (x', u_fn x' y) : ℝ) : ℂ) * F_near (x', Y_glob (x', u_fn x' y)) = _
          rw [hη1, one_mul, hq_inv, hdY_eq, hY_eq]
        change E_schwartz (x', u_fn x' y) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * u_fn x' y) : ℝ) : ℂ)) =
          ((u_fn x' y / y_inv x' (u_fn x' y) : ℝ) : ℂ) *
            ((deriv (y_inv x') (u_fn x' y) : ℝ) : ℂ) *
            (F_near (x', y_inv x' (u_fn x' y)) *
              Complex.exp (Complex.I * ((s * Φ (x', y_inv x' (u_fn x' y)) : ℝ) : ℂ)))
        rw [hE_val, hphase_eq, Complex.ofReal_mul, Complex.ofReal_div]
        ring
    · -- `x' ∉ closedBall (0 : E') r'`: both slices vanish identically!
      have hF_zero : (fun y : ℝ ↦
          F_near (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))) = 0 := by
        ext y
        have hnot_F : (x', y) ∉ tsupport (F_near : E' × ℝ → ℂ) := by
          intro hmem
          have hx'_sm := mem_ball.mp (hnear_tsupp hmem).1
          apply hx'
          rw [mem_closedBall]
          exact le_of_lt (lt_of_lt_of_le hx'_sm ((min_le_left _ _).trans (by dsimp [r']; linarith)))
        simp [image_eq_zero_of_notMem_tsupport hnot_F]
      have hE_zero : (fun z : ℝ ↦
          E_schwartz (x', z) *
            Complex.exp (Complex.I * ((s * (Φ₀ x' + (σ₀ : ℝ) * z) : ℝ) : ℂ))) = 0 := by
        ext z
        have hnot_F : (x', Y_glob (x', z)) ∉ tsupport (F_near : E' × ℝ → ℂ) := by
          intro hmem
          have hx'_sm := mem_ball.mp (hnear_tsupp hmem).1
          apply hx'
          rw [mem_closedBall]
          exact le_of_lt (lt_of_lt_of_le hx'_sm ((min_le_left _ _).trans (by dsimp [r']; linarith)))
        have hE0 : E_schwartz (x', z) = 0 := by
          change ((η_L (x', z) * (q_had (x', z))⁻¹ * dY_dz (x', z) : ℝ) : ℂ) *
            F_near (x', Y_glob (x', z)) = 0
          rw [image_eq_zero_of_notMem_tsupport hnot_F]; simp
        simp [hE0]
      rw [hF_zero, hE_zero]
  -- Combine Fubini (`pvIntegral_eq_integral_pvIntegral1D`), `integral_pvIntegral1D_cexp_asymp`,
  -- and `regularStationaryPhase_asymp` on `E'`.
  have h_fub_and_1D : (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          ∫ x' : E', E_schwartz (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((d' + 2 : ℕ) : ℝ) / 2)) := by
    have hΦ₀_cd : ContDiff ℝ ∞ Φ₀ :=
      hΦ.1.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
    have h1D_big := integral_pvIntegral1D_cexp_asymp E_schwartz hE_supp hΦ₀_cd hσ₀_pm (d' + 2)
    refine (h1D_big.trans ?_).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    · refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs_pos : 0 < s := by linarith
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      refine Real.rpow_le_rpow_of_exponent_le hs ?_
      push_cast
      have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
      linarith
    · let H_phase : E' × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))
      have hpoly : HasPolyComplexDerivBound H_phase := by
        obtain ⟨C, M, hC, hb⟩ := hasPolyComplexDerivBound_cexp_phase hΦ
        have hcd : ContDiff ℝ ∞ H_phase :=
          Complex.contDiff_exp.comp
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ.1)))
        exact ⟨hcd, fun k ↦ ⟨C k * (1 + |s|) ^ k, M k,
          mul_pos (hC k) (pow_pos (by linarith [abs_nonneg s]) k), hb s k⟩⟩
      let F_s : 𝓢(E' × ℝ, ℂ) := mulPolyComplexSchwartz hpoly F_near
      have hF_s : (F_s : E' × ℝ → ℂ) = fun q : E' × ℝ ↦
          F_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)) :=
        funext fun q ↦ by dsimp only [F_s]; rw [mulPolyComplexSchwartz_apply]; exact mul_comm _ _
      dsimp only
      rw [← hF_s, pvIntegral_eq_integral_pvIntegral1D]
      congr 2 with x'
      simpa [hF_s] using (hslice_cov x' s).symm
  -- Apply `regularStationaryPhase_asymp` to `x' ↦ E_schwartz (x', 0)` and phase `Φ₀`.
  let E_slice0 : 𝓢(E', ℂ) :=
    { toFun := fun x' : E' ↦ E_schwartz (x', 0)
      smooth' := (E_schwartz.smooth (⊤ : ℕ∞)).comp (contDiff_id.prodMk contDiff_const)
      decay' := fun p m ↦ by
        obtain ⟨C, hC⟩ := E_schwartz.decay p m
        refine ⟨C, fun x' ↦ ?_⟩
        have hcomp : (fun y' : E' ↦ E_schwartz (y', 0)) =
            (E_schwartz : E' × ℝ → ℂ) ∘ (ContinuousLinearMap.inl ℝ E' ℝ) := rfl
        rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inl ℝ E' ℝ)
          ((E_schwartz.smooth (⊤ : ℕ∞)).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)) x'
          (le_refl (m : WithTop ℕ∞))]
        have hinl : ‖ContinuousLinearMap.inl ℝ E' ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
        have hprod : (∏ _ : Fin m, ‖ContinuousLinearMap.inl ℝ E' ℝ‖) ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact (pow_le_pow_left₀ (norm_nonneg (ContinuousLinearMap.inl ℝ E' ℝ)) hinl m).trans
            (one_pow m).le
        have hnorm : ‖(iteratedFDeriv ℝ m E_schwartz (x', 0)).compContinuousLinearMap
            fun _ ↦ ContinuousLinearMap.inl ℝ E' ℝ‖ ≤ ‖iteratedFDeriv ℝ m E_schwartz (x', 0)‖ :=
          (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
            ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
        have hx_norm : ‖(x', (0 : ℝ))‖ = ‖x'‖ := by simp [Prod.norm_def]
        calc ‖x'‖ ^ p * ‖(iteratedFDeriv ℝ m E_schwartz (x', 0)).compContinuousLinearMap
                fun _ ↦ ContinuousLinearMap.inl ℝ E' ℝ‖
            ≤ ‖(x', (0 : ℝ))‖ ^ p * ‖iteratedFDeriv ℝ m E_schwartz (x', 0)‖ := by
              rw [hx_norm]; gcongr
          _ ≤ C := hC.2 (x', 0) }
  have hE_slice0_supp : tsupport (E_slice0 : E' → ℂ) ⊆ closedBall (0 : E') r' := by
    intro x' hx'
    by_contra hx'_not
    have hev : (E_slice0 : E' → ℂ) =ᶠ[𝓝 x'] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'_not] with y' hy'
      have hnot_F : (y', Y_glob (y', 0)) ∉ tsupport (F_near : E' × ℝ → ℂ) := by
        intro hmem
        have hy'_sm := mem_ball.mp (hnear_tsupp hmem).1
        apply hy'
        rw [mem_closedBall]
        exact le_of_lt (lt_of_lt_of_le hy'_sm ((min_le_left _ _).trans (by dsimp [r']; linarith)))
      have hE0 : E_schwartz (y', 0) = 0 := by
        change ((η_L (y', 0) * (q_had (y', 0))⁻¹ * dY_dz (y', 0) : ℝ) : ℂ) *
          F_near (y', Y_glob (y', 0)) = 0
        rw [image_eq_zero_of_notMem_tsupport hnot_F]; simp
      exact hE0
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hx'
  have hΦ₀_crit : fderiv ℝ Φ₀ 0 = 0 := by
    have := congrArg (InnerProductSpace.toDual ℝ E') hgrad'_0
    simpa [Φ₀] using this
  have hΦ₀_uniq_r' : ∀ x' ∈ closedBall (0 : E') r', x' ≠ 0 → fderiv ℝ Φ₀ x' ≠ 0 := by
    intro x' hx' hne hfd0
    have hV_mem : (x', (0 : ℝ)) ∈ V := (hρ_sub (hbox_ball ⟨hx', ⟨by linarith, by linarith⟩⟩)).1.1.1
    apply hgrad'_ne x' hV_mem hne
    dsimp only [Φ₀] at hfd0
    simp [gradient, hfd0]
  have hstat_E' := regularStationaryPhase_asymp
    (E := E') (S := ball (0 : E') (2 * r')) (K := closedBall (0 : E') r')
    isOpen_ball (isCompact_closedBall (0 : E') r')
    (closedBall_subset_ball (by linarith))
    ((hΦ.1.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (mem_ball_self (by positivity)) hΦ₀_crit hhess'_nondeg hΦ₀_uniq_r'
    E_slice0 hE_slice0_supp
  have hnear_asymp : (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
          ((|hessianDet Φ₀ 0| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ 0 + Real.pi * (hessianSignature Φ₀ 0 : ℝ) / 4 : ℝ) : ℂ)) *
          F 0) =O[atTop]
      (fun s : ℝ ↦ s ^ (-((d' + 2 : ℕ) : ℝ) / 2)) := by
    have hconst := (hstat_E'.const_mul_left (Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ))).congr'
      (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun s ↦ by
        change s ^ (-(d' : ℝ) / 2 - 1) = s ^ (-((d' + 2 : ℕ) : ℝ) / 2)
        congr 1
        push_cast
        ring)
    have hsum := h_fub_and_1D.add hconst
    refine hsum.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    · dsimp only
      have hE0 : E_slice0 0 = F 0 := hE00
      have hΦ00 : (Φ ∘ fun x : E' ↦ (id x, (0 : ℝ))) 0 = Φ 0 := rfl
      have hdet0 : hessianDet (Φ ∘ fun x : E' ↦ (id x, (0 : ℝ))) 0 = hessianDet Φ₀ 0 := rfl
      have hsig0 : hessianSignature (Φ ∘ fun x : E' ↦ (id x, (0 : ℝ))) 0 = hessianSignature Φ₀ 0 :=
        rfl
      have hd' : Module.finrank ℝ E' = d' := rfl
      have hint_eq : (∫ x : E', E_slice0 x *
          Complex.exp (Complex.I * ((s * (Φ ∘ fun x : E' ↦ (id x, (0 : ℝ))) x : ℝ) : ℂ))) =
          ∫ x' : E', E_schwartz (x', 0) * Complex.exp (Complex.I * ((s * Φ₀ x' : ℝ) : ℂ)) :=
        rfl
      rw [hE0, hΦ00, hdet0, hsig0, hd', hint_eq]
      ring
  -- Step 6: Combine `F_near`, `F_far_near`, and `F_far_away`.
  have htot_split : ∀ s : ℝ,
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
          ((|hessianDet Φ₀ 0| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ 0 + Real.pi * (hessianSignature Φ₀ 0 : ℝ) / 4 : ℝ) : ℂ)) *
          F 0 =
      (pvIntegral (fun q : E' × ℝ ↦ F_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) -
        Complex.I * (Real.pi : ℂ) * (σ₀ : ℂ) *
          ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
          ((|hessianDet Φ₀ 0| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * Φ 0 + Real.pi * (hessianSignature Φ₀ 0 : ℝ) / 4 : ℝ) : ℂ)) *
          F 0) +
      pvIntegral (fun q : E' × ℝ ↦ F_far_near q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) +
      pvIntegral (fun q : E' × ℝ ↦
        F_far_away q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) := by
    intro s
    have hF_eq : F = F_near + F_far_near + F_far_away := by
      ext q; simp [F_far_away, F_far]
    conv_lhs => arg 1; rw [hF_eq]
    rw [pvIntegral_add_three_cexp hΦ s F_near F_far_near F_far_away]
    ring
  exact ((hnear_asymp.add hfar_near_decay).add hfar_away_decay).congr'
    (Eventually.of_forall fun s ↦ (htot_split s).symm)
    (Eventually.of_forall fun _ ↦ rfl)

end Lemma4PVStationaryPhase

end Papers.arxiv_2210_17413
