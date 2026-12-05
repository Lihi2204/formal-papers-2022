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

public import Papers.arxiv_2210_17413.PrincipalValue

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Non-Stationary Phase Decay for Oscillatory and Principal Value Integrals

Formalizes the first half of Section 4 (`\label{FPhi}`, `Lemma 1` `\label{stat-triv}`, and
`Lemma 2` `\label{stat-decay}`) of M. N. Demchenko, *Asymptotic properties of solutions to a
certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `HasPolyDerivativeBound`: smoothness with polynomial derivative bounds.
- `mulPolyComplexSchwartz`, `hasPolyComplexDerivBound_cexp_phase`, `cexpPhaseMulSchwartz`,
  `schwartzFunctional_cexpPhaseMulSchwartz_le`, `hasPolyDerivOn_inv`: Schwartz seminorm bounds for
  $e^{i s \Phi} F$ and polynomial-bound reciprocals.
- `nonstationaryPhase_schwartz_decay`, `nonstationaryPhase_schwartz_decay_atBot`: rapid
  $O(|s|^{-N})$ decay for non-stationary Schwartz oscillatory integrals (`Lemma 1`).
- `transversalNonstationaryPhase_pv_decay`, `transversalNonstationaryPhase_pv_decay_atBot`:
  rapid $O(|s|^{-N})$ decay for principal value integrals with non-stationary transversal phase
  (`Lemma 2`).

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 460–543.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function LineDeriv MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section PolyDerivativeBoundsAndNonstationary

/-- Smoothness with polynomial derivative growth:
$\Phi \in C^\infty(E; \mathbb{R})$ and for all $k \ge 0$ there exist $C > 0$ and $M \in \mathbb{N}$
such that $\|D^k \Phi(x)\| \le C (1 + \|x\|)^M$ for all $x \in E$. -/
def HasPolyDerivativeBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ Φ ∧
    ∀ k : ℕ, ∃ (C : ℝ) (M : ℕ), 0 < C ∧
      ∀ x : E, ‖iteratedFDeriv ℝ k Φ x‖ ≤ C * (1 + ‖x‖) ^ M

lemma hasPolyDerivativeBound_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ) :
    HasPolyDerivativeBound Φ ↔
      ContDiff ℝ ∞ Φ ∧
        ∀ k : ℕ, ∃ (C : ℝ) (M : ℕ), 0 < C ∧
          ∀ x : E, ‖iteratedFDeriv ℝ k Φ x‖ ≤ C * (1 + ‖x‖) ^ M :=
  Iff.rfl

/-- Smoothness with polynomial derivative growth for complex-valued functions. -/
def HasPolyComplexDerivBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℂ) : Prop :=
  ContDiff ℝ ∞ g ∧
    ∀ k : ℕ, ∃ (C : ℝ) (M : ℕ), 0 < C ∧
      ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖) ^ M

private lemma leibniz_poly_schwartz_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {u : 𝓢(E, ℂ)} {p k : ℕ} {x : E}
    (hleib : ‖iteratedFDeriv ℝ k (fun y ↦ g y * u y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) u x‖)
    {Cg : ℕ → ℝ} {Mg : ℕ → ℕ} (hCg_pos : ∀ i, 0 < Cg i)
    (hCg : ∀ i, ‖iteratedFDeriv ℝ i g x‖ ≤ Cg i * (1 + ‖x‖) ^ Mg i) :
    ‖x‖ ^ p * ‖iteratedFDeriv ℝ k (fun y ↦ g y * u y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * Cg i *
          schwartzFunctional k (p + ∑ j ∈ Finset.range (k + 1), Mg j) u := by
  let M : ℕ := ∑ j ∈ Finset.range (k + 1), Mg j
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hxp : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p := pow_le_pow_left₀ (norm_nonneg x) (by linarith) p
  refine (mul_le_mul_of_nonneg_left hleib (by positivity)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  have hMi : Mg i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  have hpow : (1 + ‖x‖) ^ (p + Mg i) ≤ (1 + ‖x‖) ^ (p + M) := pow_le_pow_right₀ h1x (by omega)
  have hu_sf := (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
    (norm_iteratedFDeriv_le_schwartzFunctional u (Nat.sub_le k i) (p + M) x)
  have h1 := hCg i; have hc := hCg_pos i
  calc ‖x‖ ^ p * ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) u x‖)
      ≤ (1 + ‖x‖) ^ p * ((k.choose i : ℝ) * (Cg i * (1 + ‖x‖) ^ Mg i) *
          ‖iteratedFDeriv ℝ (k - i) u x‖) := by gcongr
    _ = (k.choose i : ℝ) * Cg i *
          ((1 + ‖x‖) ^ (p + Mg i) * ‖iteratedFDeriv ℝ (k - i) u x‖) := by rw [pow_add]; ring
    _ ≤ (k.choose i : ℝ) * Cg i * schwartzFunctional k (p + M) u := by gcongr

/-- Multiply a Schwartz function by a smooth function with polynomial derivative growth. -/
noncomputable def mulPolyComplexSchwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℂ} (hg : HasPolyComplexDerivBound g) (u : 𝓢(E, ℂ)) :
    𝓢(E, ℂ) where
  toFun x := g x * u x
  smooth' := hg.1.mul ((u.smooth (⊤ : ℕ∞)).of_le (by simp))
  decay' p k := by
    classical
    choose Cg Mg hCg_pos hCg using hg.2
    refine ⟨_, fun x ↦ leibniz_poly_schwartz_bound ?_ hCg_pos fun i ↦ hCg i x⟩
    simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
      hg.1 ((u.smooth (⊤ : ℕ∞)).of_le (by simp)) x (by simp : (k : WithTop ℕ∞) ≤ ∞)

@[simp]
lemma mulPolyComplexSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : HasPolyComplexDerivBound g) (u : 𝓢(E, ℂ)) (x : E) :
    mulPolyComplexSchwartz hg u x = g x * u x := rfl

lemma hasPolyComplexDerivBound_cexp_phase {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) :
    ∃ (C : ℕ → ℝ) (M : ℕ → ℕ),
      (∀ k, 0 < C k) ∧
      ∀ (s : ℝ) (k : ℕ) (x : E), ‖iteratedFDeriv ℝ k
        (fun y : E ↦ Complex.exp (Complex.I * ((s * Φ y : ℝ) : ℂ))) x‖ ≤
          C k * (1 + |s|) ^ k * (1 + ‖x‖) ^ M k := by
  classical
  choose CΦ MΦ hCΦ_pos hCΦ using hΦ.2
  have hkey : ∀ k : ℕ, ∃ (C : ℝ) (M : ℕ), 0 < C ∧
      ∀ (s : ℝ) (x : E), ‖iteratedFDeriv ℝ k
        (fun y : E ↦ Complex.exp (Complex.I * ((s * Φ y : ℝ) : ℂ))) x‖ ≤
          C * (1 + |s|) ^ k * (1 + ‖x‖) ^ M := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · refine ⟨1, 0, zero_lt_one, fun s x ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero]
        have hexp : Complex.I * ((s * Φ x : ℝ) : ℂ) = ((s * Φ x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hexp, Complex.norm_exp_ofReal_mul_I]; norm_num
      · choose Cprev Mprev hCprev_pos hprev using fun j : Fin (m + 1) ↦ ih j.1 j.2
        let M : ℕ := (∑ j : Fin (m + 1), Mprev j) + ∑ j ∈ Finset.range (m + 1), MΦ (m - j + 1)
        let C : ℝ := ∑ j : Fin (m + 1), (m.choose j.1 : ℝ) * Cprev j * CΦ (m - j.1 + 1)
        refine ⟨C, M, ?_, fun s x ↦ ?_⟩
        · let j0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
          have h0 := Finset.single_le_sum
            (f := fun j : Fin (m + 1) ↦ (m.choose j.1 : ℝ) * Cprev j * CΦ (m - j.1 + 1))
            (fun j _ ↦ by have := hCprev_pos j; have := hCΦ_pos (m - j.1 + 1); positivity)
            (Finset.mem_univ j0)
          simp only [j0, Nat.sub_zero] at h0
          have := hCprev_pos j0; have := hCΦ_pos (m + 1)
          have hch : 0 < (m.choose 0 : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.zero_le m)
          linarith [show 0 < (m.choose 0 : ℝ) * Cprev j0 * CΦ (m + 1) by positivity]
        · let ψ : E → ℂ := fun y ↦ Complex.exp (Complex.I * ((s * Φ y : ℝ) : ℂ))
          have hψ_smooth : ContDiff ℝ ∞ ψ :=
            (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ.1))).cexp
          have hfd_eq : fderiv ℝ ψ = fun y : E ↦
              ψ y • ((Complex.I * (s : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ y))) := by
            ext y v
            have hd1 : HasFDerivAt (fun z : E ↦ Complex.I * ((s * Φ z : ℝ) : ℂ))
                ((Complex.I * (s : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ y))) y := by
              have h0 := (Complex.ofRealCLM.hasFDerivAt.comp y
                (((hΦ.1.differentiable (by simp) y).hasFDerivAt).const_mul s)).const_mul
                  Complex.I
              refine (h0.congr_fderiv ?_).congr_of_eventuallyEq
                (Eventually.of_forall fun z ↦ by simp [Complex.ofRealCLM_apply])
              ext w; simp [mul_assoc]
            simpa [ψ, mul_comm] using congrArg (fun L : E →L[ℝ] ℂ ↦ L v) hd1.cexp.fderiv
          change ‖iteratedFDeriv ℝ (m + 1) ψ x‖ ≤ _
          rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
          let g2 : E → E →L[ℝ] ℂ := fun y ↦
            (Complex.I * (s : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ y))
          have hg2_smooth : ContDiff ℝ ∞ g2 :=
            (contDiff_const (c := Complex.I * (s : ℂ))).smul
              ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).contDiff.comp
                (hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)))
          have hleib := (ContinuousLinearMap.lsmul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
            hψ_smooth hg2_smooth x (by simp : (m : WithTop ℕ∞) ≤ ∞)
            ContinuousLinearMap.opNorm_lsmul_le
          have hg2_norm : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g2 x‖ ≤
              |s| * CΦ (j + 1) * (1 + ‖x‖) ^ MΦ (j + 1) := fun j _ ↦ by
            let Lpost : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ E ℝ ℂ
              ((Complex.I * (s : ℂ)) • Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
            have hlin : g2 = ⇑Lpost ∘ fderiv ℝ Φ := by ext y w; simp [g2, Lpost]
            rw [hlin]; refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left Lpost
              ((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffAt)
              (by simp)).trans ?_
            have hopL : ‖Lpost‖ ≤ |s| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s)
              fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
                simp only [Lpost, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
                  smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, norm_mul, Complex.norm_I,
                  one_mul, Complex.norm_real, Real.norm_eq_abs]
                calc |s| * |u v| ≤ |s| * (‖u‖ * ‖v‖) := by gcongr; exact u.le_opNorm v
                  _ = |s| * ‖u‖ * ‖v‖ := by ring
            rw [norm_iteratedFDeriv_fderiv]; have hΦj := hCΦ (j + 1) x
            calc ‖Lpost‖ * ‖iteratedFDeriv ℝ (j + 1) Φ x‖
                ≤ |s| * (CΦ (j + 1) * (1 + ‖x‖) ^ MΦ (j + 1)) := by gcongr
              _ = |s| * CΦ (j + 1) * (1 + ‖x‖) ^ MΦ (j + 1) := by ring
          have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
          have h1s : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
          refine hleib.trans ?_
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hjm : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
          have hMsum : Mprev j + MΦ (m - j.1 + 1) ≤ M :=
            Nat.add_le_add (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
              (Finset.single_le_sum (f := fun r : ℕ ↦ MΦ (m - r + 1))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr j.2))
          have hpowM : (1 + ‖x‖) ^ (Mprev j + MΦ (m - j.1 + 1)) ≤ (1 + ‖x‖) ^ M :=
            pow_le_pow_right₀ h1x hMsum
          have hpows : (1 + |s|) ^ j.1 * |s| ≤ (1 + |s|) ^ (m + 1) :=
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (pow_succ _ _).symm
            |>.trans (pow_le_pow_right₀ h1s (by omega))
          have h1 := hprev j s x; have h2 := hg2_norm (m - j.1) (Nat.sub_le m j.1)
          have hC1 := hCprev_pos j; have hC2 := hCΦ_pos (m - j.1 + 1)
          calc (m.choose j.1 : ℝ) * ‖iteratedFDeriv ℝ j.1 ψ x‖ *
                  ‖iteratedFDeriv ℝ (m - j.1) g2 x‖
              ≤ (m.choose j.1 : ℝ) * (Cprev j * (1 + |s|) ^ j.1 * (1 + ‖x‖) ^ Mprev j) *
                  (|s| * CΦ (m - j.1 + 1) * (1 + ‖x‖) ^ MΦ (m - j.1 + 1)) := by gcongr
            _ = ((m.choose j.1 : ℝ) * Cprev j * CΦ (m - j.1 + 1)) *
                  ((1 + |s|) ^ j.1 * |s|) * (1 + ‖x‖) ^ (Mprev j + MΦ (m - j.1 + 1)) := by
                rw [pow_add]; ring
            _ ≤ ((m.choose j.1 : ℝ) * Cprev j * CΦ (m - j.1 + 1)) *
                  (1 + |s|) ^ (m + 1) * (1 + ‖x‖) ^ M := by gcongr
  choose C M hC_pos hbound using hkey
  exact ⟨C, M, hC_pos, fun s k x ↦ hbound k s x⟩

/-- Multiply a Schwartz function $u$ by the oscillatory phase $x \mapsto e^{i s \Phi(x)}$. -/
noncomputable def cexpPhaseMulSchwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) (s : ℝ) (u : 𝓢(E, ℂ)) :
    𝓢(E, ℂ) :=
  mulPolyComplexSchwartz
    ⟨(contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ.1))).cexp,
      let ⟨C, M, hC_pos, hbound⟩ := hasPolyComplexDerivBound_cexp_phase hΦ
      fun k ↦ ⟨C k * (1 + |s|) ^ k, M k,
        mul_pos (hC_pos k) (pow_pos (by linarith [abs_nonneg s]) k), hbound s k⟩⟩ u

lemma schwartzFunctional_cexpPhaseMulSchwartz_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) (k p : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 0 < C ∧ ∀ (s : ℝ) (u : 𝓢(E, ℂ)),
      schwartzFunctional k p (cexpPhaseMulSchwartz hΦ s u) ≤
        C * (1 + |s|) ^ k * schwartzFunctional k (p + P) u := by
  classical
  obtain ⟨C₀, M₀, hC₀_pos, hb⟩ := hasPolyComplexDerivBound_cexp_phase hΦ
  let P : ℕ := ∑ i ∈ Finset.range (k + 1), M₀ i
  let C : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * C₀ i
  refine ⟨C, P, by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * C₀ i :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ by have := hC₀_pos i; positivity
    dsimp [C]; linarith, fun s u ↦ ?_⟩
  refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
  have hcexp_smooth : ContDiff ℝ ∞
      (fun y : E ↦ Complex.exp (Complex.I * ((s * Φ y : ℝ) : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ.1))).cexp
  have hleib : ‖iteratedFDeriv ℝ j.1 (cexpPhaseMulSchwartz hΦ s u) x‖ ≤
      ∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun z : E ↦ Complex.exp (Complex.I * ((s * Φ z : ℝ) : ℂ))) x‖ *
        ‖iteratedFDeriv ℝ (j.1 - i) u x‖ := by
    change ‖iteratedFDeriv ℝ j.1
      (fun y : E ↦ Complex.exp (Complex.I * ((s * Φ y : ℝ) : ℂ)) * u y) x‖ ≤ _
    simpa [smul_eq_mul] using norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
      hcexp_smooth ((u.smooth (⊤ : ℕ∞)).of_le (by simp)) x (by simp : (j.1 : WithTop ℕ∞) ≤ ∞)
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h1s : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  have hsum_le : ∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * C₀ i ≤ C := by
    have hle := Finset.single_le_sum
      (f := fun m : ℕ ↦ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C₀ i)
      (fun m _ ↦ Finset.sum_nonneg fun i _ ↦ by have := hC₀_pos i; positivity)
      (Finset.mem_range.mpr j.2)
    dsimp [C]; linarith
  have hsf_nn := schwartzFunctional_nonneg k (p + P) u
  refine (mul_le_mul_of_nonneg_left hleib (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum
    (g := fun i ↦ ((j.1.choose i : ℝ) * C₀ i) * (1 + |s|) ^ k * schwartzFunctional k (p + P) u)
    fun i hi ↦ ?_).trans ?_
  · have hi_le : i ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    have hMi : M₀ i ≤ P :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hpowM : (1 + ‖x‖) ^ (p + M₀ i) ≤ (1 + ‖x‖) ^ (p + P) := pow_le_pow_right₀ h1x (by omega)
    have hpows : (1 + |s|) ^ i ≤ (1 + |s|) ^ k := pow_le_pow_right₀ h1s (by omega)
    have hu_sf := (mul_le_mul_of_nonneg_right hpowM (norm_nonneg _)).trans
      (norm_iteratedFDeriv_le_schwartzFunctional u (by omega : j.1 - i ≤ k) (p + P) x)
    have hbi := hb s i x; have hCi := hC₀_pos i
    calc (1 + ‖x‖) ^ p * ((j.1.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun z : E ↦ Complex.exp (Complex.I * ((s * Φ z : ℝ) : ℂ))) x‖ *
            ‖iteratedFDeriv ℝ (j.1 - i) u x‖)
        ≤ (1 + ‖x‖) ^ p * ((j.1.choose i : ℝ) *
            (C₀ i * (1 + |s|) ^ i * (1 + ‖x‖) ^ M₀ i) *
            ‖iteratedFDeriv ℝ (j.1 - i) u x‖) := by gcongr
      _ = ((j.1.choose i : ℝ) * C₀ i) * (1 + |s|) ^ i *
            ((1 + ‖x‖) ^ (p + M₀ i) * ‖iteratedFDeriv ℝ (j.1 - i) u x‖) := by rw [pow_add]; ring
      _ ≤ ((j.1.choose i : ℝ) * C₀ i) * (1 + |s|) ^ k * schwartzFunctional k (p + P) u := by gcongr
  · rw [← Finset.sum_mul, ← Finset.sum_mul]; gcongr

lemma hasPolyDerivOn_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} (hp : HasPolyDerivativeBound p) {U : Set E} (_hU : IsOpen U)
    {C : ℝ} {M : ℕ} (hC : 0 < C) (hlb : ∀ x ∈ U, C * (1 + ‖x‖) ^ (-(M : ℝ)) ≤ p x) :
    ContDiffOn ℝ ∞ (fun x ↦ (p x)⁻¹) U ∧
      ∀ k : ℕ, ∃ (C' : ℝ) (M' : ℕ), 0 < C' ∧
        ∀ x ∈ U, ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖ ≤ C' * (1 + ‖x‖) ^ M' := by
  classical
  have hpos : ∀ x ∈ U, p x ≠ 0 := fun x hx ↦ by
    have : 0 < C * (1 + ‖x‖) ^ (-(M : ℝ)) := by positivity
    linarith [hlb x hx]
  refine ⟨hp.1.contDiffOn.inv hpos, fun k ↦ ?_⟩
  choose Cp Mp hCp_pos hCp using hp.2
  let C_poly : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), Cp i
  let M_poly : ℕ := ∑ i ∈ Finset.range (k + 1), Mp i
  let C_inv : ℝ := max 1 C⁻¹
  have hCinv_pos : 0 < C_inv := zero_lt_one.trans_le (le_max_left 1 C⁻¹)
  have hCpoly_ge1 : 1 ≤ C_poly := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cp i := Finset.sum_nonneg fun i _ ↦ (hCp_pos i).le
    dsimp [C_poly]; linarith
  refine ⟨(k.factorial : ℝ) ^ 2 * C_poly ^ k * C_inv ^ (k + 1), k * M_poly + (k + 1) * M,
    by positivity, fun x hx ↦ ?_⟩
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  let εx : ℝ := min 1 (C * (1 + ‖x‖) ^ (-(M : ℝ)))
  let Cx : ℝ := C_poly * (1 + ‖x‖) ^ M_poly
  have hεx_pos : 0 < εx := lt_min zero_lt_one (by positivity)
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i p x‖ ≤ Cx := fun i _ hik ↦ by
    have hCi : Cp i ≤ C_poly := by
      have := Finset.single_le_sum (fun j _ ↦ (hCp_pos j).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
      dsimp [C_poly]; linarith
    have hMi : Mp i ≤ M_poly := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))
    calc ‖iteratedFDeriv ℝ i p x‖ ≤ Cp i * (1 + ‖x‖) ^ Mp i := hCp i x
      _ ≤ C_poly * (1 + ‖x‖) ^ M_poly := by have := hCp_pos i; gcongr
  have hrec := TauCeti.norm_iteratedFDeriv_inv_comp_le (hp.1.of_le (by simp))
    hεx_pos (min_le_left _ _) ((min_le_right _ _).trans ((hlb x hx).trans (Real.le_norm_self _)))
    (one_le_mul_of_one_le_of_one_le hCpoly_ge1 (one_le_pow₀ h1x)) hD
  have hεx_inv : εx⁻¹ ≤ C_inv * (1 + ‖x‖) ^ M := by
    rw [inv_le_iff_one_le_mul₀ hεx_pos]
    rcases le_total 1 (C * (1 + ‖x‖) ^ (-(M : ℝ))) with hle | hgt
    · dsimp [εx]; rw [min_eq_left hle, mul_one]
      exact one_le_mul_of_one_le_of_one_le (le_max_left 1 C⁻¹) (one_le_pow₀ h1x)
    · dsimp [εx]; rw [min_eq_right hgt]
      have hCinv : C⁻¹ ≤ C_inv := le_max_right 1 C⁻¹
      have hrpow : (1 + ‖x‖) ^ (-(M : ℝ)) * (1 + ‖x‖) ^ M = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      calc 1 = (C * (1 + ‖x‖) ^ (-(M : ℝ))) * (C⁻¹ * (1 + ‖x‖) ^ M) := by
              rw [← mul_mul_mul_comm, mul_inv_cancel₀ hC.ne', hrpow, mul_one]
        _ ≤ (C * (1 + ‖x‖) ^ (-(M : ℝ))) * (C_inv * (1 + ‖x‖) ^ M) := by gcongr
        _ = C_inv * (1 + ‖x‖) ^ M * (C * (1 + ‖x‖) ^ (-(M : ℝ))) := by ring
  calc ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖
      ≤ (k.factorial : ℝ) ^ 2 * Cx ^ k / εx ^ (k + 1) := hrec
    _ = (k.factorial : ℝ) ^ 2 * Cx ^ k * (εx⁻¹) ^ (k + 1) := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (k.factorial : ℝ) ^ 2 * (C_poly * (1 + ‖x‖) ^ M_poly) ^ k *
          (C_inv * (1 + ‖x‖) ^ M) ^ (k + 1) := by gcongr
    _ = ((k.factorial : ℝ) ^ 2 * C_poly ^ k * C_inv ^ (k + 1)) *
          (1 + ‖x‖) ^ (k * M_poly + (k + 1) * M) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

private lemma HasPolyDerivativeBound.hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) : Φ.HasTemperateGrowth :=
  ⟨hΦ.1, fun k ↦ let ⟨C, M, _, hb⟩ := hΦ.2 k; ⟨M, C, hb⟩⟩

private lemma hasPolyDerivativeBound_of_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : g.HasTemperateGrowth) : HasPolyDerivativeBound g := by
  refine ⟨hg.1, fun k ↦ ?_⟩; obtain ⟨M, C, hb⟩ := hg.2 k
  refine ⟨max C 1, M, zero_lt_one.trans_le (le_max_right C 1), fun x ↦ ?_⟩
  have h1 : 1 ≤ (1 + ‖x‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg x])
  calc ‖iteratedFDeriv ℝ k g x‖ ≤ C * (1 + ‖x‖) ^ M := hb x
    _ ≤ max C 1 * (1 + ‖x‖) ^ M := by gcongr; exact le_max_left C 1

private lemma hasTemperateGrowth_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) (v : E) :
    (fun x ↦ fderiv ℝ Φ x v).HasTemperateGrowth := by
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Φ) :=
    hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  refine ⟨ev.contDiff.comp hfd, fun k ↦ ?_⟩; obtain ⟨C, M, _, hb⟩ := hΦ.2 (k + 1)
  refine ⟨M, ‖ev‖ * C, fun x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ k (⇑ev ∘ fderiv ℝ Φ) x‖ ≤ _
  refine (ev.norm_iteratedFDeriv_comp_left hfd.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg ev)).trans_eq (by ring)

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha iht =>
      intro hft; simp_rw [Finset.sum_insert ha]
      exact (hft a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def divPolyPosOnSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} (hp : HasPolyDerivativeBound p) {U : Set E} (hU : IsOpen U)
    {C : ℝ} {M : ℕ} (hC : 0 < C) (hlb : ∀ x ∈ U, C * (1 + ‖x‖) ^ (-(M : ℝ)) ≤ p x)
    (u : 𝓢(E, ℂ)) (hsupp : tsupport u ⊆ U) : 𝓢(E, ℂ) where
  toFun x := (((p x)⁻¹ : ℝ) : ℂ) * u x
  smooth' := by
    obtain ⟨hinv_cd, _⟩ := hasPolyDerivOn_inv hp hU hC hlb
    have hu_cd : ContDiffOn ℝ ∞ (u : E → ℂ) U := (u.smooth ⊤).contDiffOn
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U
    · exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hinv_cd).mul hu_cd).contDiffAt
        (hU.mem_nhds hx)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq (f := (u : E → ℂ)).mp fun h ↦ hx (hsupp h)).mono
          fun y hy ↦ by change (((p y)⁻¹ : ℝ) : ℂ) * u y = 0; rw [show u y = 0 from hy, mul_zero])
  decay' q k := by
    obtain ⟨hinv_cd, hinv_b⟩ := hasPolyDerivOn_inv hp hU hC hlb
    have hu_cd : ContDiffOn ℝ ∞ (u : E → ℂ) U := (u.smooth ⊤).contDiffOn
    choose Ci Mi hCi_pos hCi using hinv_b
    let M' : ℕ := ∑ i ∈ Finset.range (k + 1), Mi i
    refine ⟨∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * Ci i * schwartzFunctional k (q + M') u, fun x ↦ ?_⟩
    by_cases hxu : x ∈ tsupport u
    · have hxU : x ∈ U := hsupp hxu
      have hcd_inv : ContDiffOn ℝ ∞ (fun y ↦ (((p y)⁻¹ : ℝ) : ℂ)) U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn hinv_cd
      refine leibniz_poly_schwartz_bound ?_ hCi_pos fun i ↦ ?_
      · rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
          (((hcd_inv.mul hu_cd).contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU]
        have hw2 : ∀ i, ‖iteratedFDerivWithin ℝ i (fun y ↦ (((p y)⁻¹ : ℝ) : ℂ)) U x‖ =
            ‖iteratedFDeriv ℝ i (fun y ↦ (((p y)⁻¹ : ℝ) : ℂ)) x‖ := fun i ↦ by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
            ((hcd_inv.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU]
        have hw3 : ∀ i, ‖iteratedFDerivWithin ℝ (k - i) u U x‖ =
            ‖iteratedFDeriv ℝ (k - i) u x‖ := fun i ↦ by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
            ((hu_cd.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU]
        have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
          hcd_inv hu_cd hU.uniqueDiffOn hxU (by simp : (k : WithTop ℕ∞) ≤ ∞)
        simp only [smul_eq_mul, hw2, hw3] at hsmul; exact hsmul
      · change ‖iteratedFDeriv ℝ i (⇑Complex.ofRealCLM ∘ fun y ↦ (p y)⁻¹) x‖ ≤ _
        refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          (hinv_cd.contDiffAt (hU.mem_nhds hxU)) (by simp)).trans ?_
        have hop : ‖Complex.ofRealCLM‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
        calc ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ i (fun y ↦ (p y)⁻¹) x‖
            ≤ 1 * (Ci i * (1 + ‖x‖) ^ Mi i) := by gcongr; exact hCi i x hxU
          _ = Ci i * (1 + ‖x‖) ^ Mi i := one_mul _
    · let V : Set E := (tsupport (u : E → ℂ))ᶜ
      have hV : IsOpen V := (isClosed_tsupport (f := (u : E → ℂ))).isOpen_compl
      have hzeroV : EqOn (fun y ↦ (((p y)⁻¹ : ℝ) : ℂ) * u y) (fun _ ↦ 0) V := fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]
      have hcd_x : ContDiffAt ℝ k (fun y ↦ (((p y)⁻¹ : ℝ) : ℂ) * u y) x :=
        (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Eventually.mono (hV.mem_nhds hxu) fun y hy ↦ hzeroV hy)
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hcd_x hxu,
        iteratedFDerivWithin_congr hzeroV hxu,
        iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn contDiffAt_const hxu]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [norm_iteratedFDeriv_zero, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ by
          have := hCi_pos i; have := schwartzFunctional_nonneg 0 (q + M') u; positivity
      · simp only [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ by
          have := hCi_pos i; have := schwartzFunctional_nonneg k (q + M') u; positivity

private lemma schwartz_norm_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u : 𝓢(E, ℂ)) :
    Integrable (fun x : E ↦ ‖u x‖) volume := by
  set p := Module.finrank ℝ E + 1
  refine ((integrable_one_add_norm_rpow_neg E).mul_const (schwartzFunctional 0 p u)).mono'
    u.continuous.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_neg (by positivity), inv_mul_eq_div,
    le_div_iff₀' (by positivity), Real.rpow_natCast]
  exact norm_apply_le_schwartzFunctional u 0 p x

private lemma integrable_mul_cexp_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) (u : 𝓢(E, ℂ)) (s : ℝ) :
    Integrable (fun x : E ↦ u x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ))) volume := by
  refine (schwartz_norm_integrable u).mono'
    (u.continuous.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hΦ.1))).cexp.continuous)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hexp : Complex.I * ((s * Φ x : ℝ) : ℂ) = ((s * Φ x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integral_fderiv_mul_cexp_ibp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ) (v : 𝓢(E, ℂ)) (e : E) {s : ℝ} (hs : s ≠ 0) :
    ∫ x : E, ((fderiv ℝ Φ x e : ℝ) : ℂ) * v x *
        Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) =
      (Complex.I * (s : ℂ))⁻¹ *
        ∫ x : E, (-(lineDerivOp e v)) x *
          Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) := by
  let ψ : E → ℂ := fun x ↦ Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ))
  have hψ_deriv : ∀ x : E,
      fderiv ℝ ψ x e = Complex.I * (s : ℂ) * ((fderiv ℝ Φ x e : ℝ) : ℂ) * ψ x := fun x ↦ by
    have hd : HasFDerivAt (fun z : E ↦ Complex.I * ((s * Φ z : ℝ) : ℂ))
        ((Complex.I * (s : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ Φ x))) x := by
      have h0 := (Complex.ofRealCLM.hasFDerivAt.comp x
        (((hΦ.1.differentiable (by simp) x).hasFDerivAt).const_mul s)).const_mul Complex.I
      refine (h0.congr_fderiv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [Complex.ofRealCLM_apply])
      ext w; simp [mul_assoc]
    simpa [ψ, mul_comm, mul_left_comm, mul_assoc] using
      congrArg (fun L : E →L[ℝ] ℂ ↦ L e) hd.cexp.fderiv
  have his : Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  have hfd_tg : (fun x : E ↦ ((fderiv ℝ Φ x e : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_fderiv_apply hΦ e)
  have hint1 : Integrable (fun x : E ↦ fderiv ℝ v x e * ψ x) volume :=
    (integrable_mul_cexp_phase hΦ (lineDerivOp e v) s).congr
      (ae_of_all _ fun _ ↦ by simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, ψ])
  have hint2 : Integrable (fun x : E ↦ v x * fderiv ℝ ψ x e) volume :=
    ((integrable_mul_cexp_phase hΦ (SchwartzMap.smulLeftCLM ℂ
      (fun x ↦ ((fderiv ℝ Φ x e : ℝ) : ℂ)) v) s).const_mul (Complex.I * (s : ℂ))).congr
      (ae_of_all _ fun x ↦ by
        dsimp only; rw [hψ_deriv, SchwartzMap.smulLeftCLM_apply_apply hfd_tg, smul_eq_mul]; ring)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint1 hint2
    (integrable_mul_cexp_phase hΦ v s) (fun x _ ↦ v.differentiableAt)
    (fun x _ ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hΦ.1))).cexp.differentiable (by simp) x)
  have hlhs : (∫ x : E, ((fderiv ℝ Φ x e : ℝ) : ℂ) * v x * ψ x) =
      (Complex.I * (s : ℂ))⁻¹ * ∫ x : E, v x * fderiv ℝ ψ x e := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hψ_deriv]
    calc ((fderiv ℝ Φ x e : ℝ) : ℂ) * v x * ψ x
        = ((Complex.I * (s : ℂ))⁻¹ * (Complex.I * (s : ℂ))) *
            (((fderiv ℝ Φ x e : ℝ) : ℂ) * v x * ψ x) := by rw [inv_mul_cancel₀ his, one_mul]
      _ = (Complex.I * (s : ℂ))⁻¹ *
            (v x * (Complex.I * (s : ℂ) * ((fderiv ℝ Φ x e : ℝ) : ℂ) * ψ x)) := by ring
  rw [hlhs, hibp, ← integral_neg]; congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, ψ]

private noncomputable def schwartzSliceFst {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (f : 𝓢(E' × ℝ, ℂ)) (y : ℝ) : 𝓢(E', ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (g := fun x' : E' ↦ (x', y))
    (by
      have heq : (fun x' : E' ↦ (x', y)) =
          fun x' : E' ↦ ContinuousLinearMap.inl ℝ E' ℝ x' + (0, y) := by ext x' <;> simp
      rw [heq]; exact (ContinuousLinearMap.inl ℝ E' ℝ).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const (0, y)))
    (AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ by simp [Prod.dist_eq]) f

private lemma slice_fderiv {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E' × ℝ → G) (x' : E') (y : ℝ) (v : E') (hg : DifferentiableAt ℝ g (x', y)) :
    fderiv ℝ (fun z' : E' ↦ g (z', y)) x' v = fderiv ℝ g (x', y) (v, 0) := by
  have hinj : HasFDerivAt (fun z' : E' ↦ (z', y)) (ContinuousLinearMap.inl ℝ E' ℝ) x' :=
    (((ContinuousLinearMap.inl ℝ E' ℝ).hasFDerivAt.add
      (hasFDerivAt_const (0, y) x')).congr_fderiv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun z' ↦ by simp)
  exact congrArg (fun L : E' →L[ℝ] G ↦ L v) (hg.hasFDerivAt.comp x' hinj).fderiv

private lemma exists_open_sq_pos_lowerBound {X : Type*} [NormedAddCommGroup X]
    {g : X → ℝ} (hg : Continuous g) {S : Set X} {C : ℝ} {M : ℕ} (hC : 0 < C)
    (hlb : ∀ x ∈ S, C * (1 + ‖x‖) ^ (-(M : ℝ)) ≤ g x) :
    ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧
      ∀ x ∈ U, (C / 2) ^ 2 * (1 + ‖x‖) ^ (-((2 * M : ℕ) : ℝ)) ≤ g x ^ 2 := by
  refine ⟨{x : X | (C / 2) * (1 + ‖x‖) ^ (-(M : ℝ)) < g x},
    isOpen_lt (continuous_const.mul
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))) hg,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · change (C / 2) * (1 + ‖x‖) ^ (-(M : ℝ)) < g x
    have : 0 < C * (1 + ‖x‖) ^ (-(M : ℝ)) := by positivity
    linarith [hlb x hx]
  · change (C / 2) * (1 + ‖x‖) ^ (-(M : ℝ)) < g x at hx
    have h1 : 0 ≤ (C / 2) * (1 + ‖x‖) ^ (-(M : ℝ)) := by positivity
    have h2 : ((C / 2) * (1 + ‖x‖) ^ (-(M : ℝ))) ^ 2 ≤ g x ^ 2 := by gcongr
    have hrpow : ((1 + ‖x‖) ^ (-(M : ℝ))) ^ 2 = (1 + ‖x‖) ^ (-((2 * M : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((1 + ‖x‖) ^ (-(M : ℝ))) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    calc (C / 2) ^ 2 * (1 + ‖x‖) ^ (-((2 * M : ℕ) : ℝ))
        = (C / 2) ^ 2 * ((1 + ‖x‖) ^ (-(M : ℝ))) ^ 2 := by rw [hrpow]
      _ = ((C / 2) * (1 + ‖x‖) ^ (-(M : ℝ))) ^ 2 := by ring
      _ ≤ g x ^ 2 := h2

private noncomputable def ibpPiece {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → ℝ) {p : X → ℝ} (hp : HasPolyDerivativeBound p) {U : Set X} (hU : IsOpen U)
    {Cp : ℝ} {Mp : ℕ} (hCp : 0 < Cp) (hplb : ∀ x ∈ U, Cp * (1 + ‖x‖) ^ (-(Mp : ℝ)) ≤ p x)
    (u : 𝓢(X, ℂ)) (hsupp : tsupport u ⊆ U) (v : X) : 𝓢(X, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x ↦ ((fderiv ℝ Φ x v : ℝ) : ℂ))
    (divPolyPosOnSupport hp hU hCp hplb u hsupp)

private noncomputable def ibpStep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X → ℝ) {p : X → ℝ} (hp : HasPolyDerivativeBound p) {U : Set X} (hU : IsOpen U)
    {Cp : ℝ} {Mp : ℕ} (hCp : 0 < Cp) (hplb : ∀ x ∈ U, Cp * (1 + ‖x‖) ^ (-(Mp : ℝ)) ≤ p x)
    {d : ℕ} (e : Fin d → X) (u : 𝓢(X, ℂ)) (hsupp : tsupport u ⊆ U) : 𝓢(X, ℂ) :=
  - ∑ k : Fin d, lineDerivOp (e k) (ibpPiece Φ hp hU hCp hplb u hsupp (e k))

private lemma tsupport_ibpStep_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ p : X → ℝ} (hΦ : HasPolyDerivativeBound Φ) (hp : HasPolyDerivativeBound p)
    {U : Set X} (hU : IsOpen U) {Cp : ℝ} {Mp : ℕ} (hCp : 0 < Cp)
    (hplb : ∀ x ∈ U, Cp * (1 + ‖x‖) ^ (-(Mp : ℝ)) ≤ p x)
    {d : ℕ} (e : Fin d → X) (u : 𝓢(X, ℂ)) (hsupp : tsupport u ⊆ U) :
    tsupport (ibpStep Φ hp hU hCp hplb e u hsupp) ⊆ tsupport u := by
  let u' := ibpStep Φ hp hU hCp hplb e u hsupp
  change tsupport (u' : X → ℂ) ⊆ tsupport (u : X → ℂ)
  intro x hx; by_contra hxu
  have hnot : x ∉ tsupport (u' : X → ℂ) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have hu_ev : (u : X → ℂ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxu
    filter_upwards [hu_ev.eventually_nhds] with y hy_nhds
    have hy0 : ∀ k, (lineDerivOp (e k)
        (ibpPiece Φ hp hU hCp hplb u hsupp (e k))) y = 0 := fun k ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have htg : (fun z : X ↦ ((fderiv ℝ Φ z (e k) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_fderiv_apply hΦ (e k))
      have hev : (ibpPiece Φ hp hU hCp hplb u hsupp (e k) : X → ℂ) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [hy_nhds] with z hz
        rw [ibpPiece, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
        change ((fderiv ℝ Φ z (e k) : ℝ) : ℂ) * ((((p z)⁻¹ : ℝ) : ℂ) * u z) = 0
        rw [show u z = 0 from hz, mul_zero, mul_zero]
      rw [hev.fderiv_eq]; simp
    change (- ∑ k, lineDerivOp (e k) (ibpPiece Φ hp hU hCp hplb u hsupp (e k))) y = 0
    simp [hy0]
  exact hnot hx

private lemma ibpStep_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ p : X → ℝ} (hΦ : HasPolyDerivativeBound Φ) (hp : HasPolyDerivativeBound p)
    {U : Set X} (hU : IsOpen U) {Cp : ℝ} {Mp : ℕ} (hCp : 0 < Cp)
    (hplb : ∀ x ∈ U, Cp * (1 + ‖x‖) ^ (-(Mp : ℝ)) ≤ p x)
    {d : ℕ} (e : Fin d → X) (hp_eq : ∀ x, p x = ∑ k, (fderiv ℝ Φ x (e k)) ^ 2)
    (u : 𝓢(X, ℂ)) (hsupp : tsupport u ⊆ U) (x : X) :
    u x = ∑ k : Fin d,
      ((fderiv ℝ Φ x (e k) : ℝ) : ℂ) * (ibpPiece Φ hp hU hCp hplb u hsupp (e k) x) := by
  have htg : ∀ k, (fun z : X ↦ ((fderiv ℝ Φ z (e k) : ℝ) : ℂ)).HasTemperateGrowth := fun k ↦
    Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_fderiv_apply hΦ (e k))
  by_cases hxu : x ∈ tsupport u
  · have hp_pos : p x ≠ 0 := by
      have : 0 < Cp * (1 + ‖x‖) ^ (-(Mp : ℝ)) := by positivity
      linarith [hplb x (hsupp hxu)]
    have hu_eq : u x = ((p x : ℝ) : ℂ) * (divPolyPosOnSupport hp hU hCp hplb u hsupp x) := by
      change u x = ((p x : ℝ) : ℂ) * ((((p x)⁻¹ : ℝ) : ℂ) * u x)
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hp_pos, Complex.ofReal_one, one_mul]
    rw [hu_eq, hp_eq, Complex.ofReal_sum, Finset.sum_mul]; congr 1 with k
    rw [ibpPiece, SchwartzMap.smulLeftCLM_apply_apply (htg k), smul_eq_mul]; push_cast; ring
  · have hux0 : u x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hxu).eq_of_nhds
    rw [hux0]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ibpPiece, SchwartzMap.smulLeftCLM_apply_apply (htg k), smul_eq_mul]
    change ((fderiv ℝ Φ x (e k) : ℝ) : ℂ) *
      (((fderiv ℝ Φ x (e k) : ℝ) : ℂ) * ((((p x)⁻¹ : ℝ) : ℂ) * u x)) = 0
    rw [hux0]; ring

private lemma norm_gradient_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → ℝ) (x : E) : ‖∇ (-g) x‖ = ‖∇ g x‖ := by
  have hg : ∇ (-g) x = -∇ g x := by
    apply ext_inner_right ℝ; intro w
    rw [inner_neg_left, ← InnerProductSpace.toDual_apply_apply,
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient, toDual_gradient]
    change fderiv ℝ (-g) x w = -(fderiv ℝ g x) w; rw [fderiv_neg, neg_apply]
  rw [hg, norm_neg]

/-- Rapid $O(|s|^{-N})$ decay of oscillatory integrals with non-stationary phase on the support
of a Schwartz amplitude (`Lemma 1`), as $s \to +\infty$. -/
theorem nonstationaryPhase_schwartz_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : 𝓢(E, ℂ)) {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {C : ℝ} {M : ℕ} (hC : 0 < C)
    (hlb : ∀ x ∈ tsupport F, C * (1 + ‖x‖) ^ (-(M : ℝ)) ≤ ‖∇ Φ x‖) (N : ℕ) :
    (fun s : ℝ ↦ ∫ x : E, F x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let b := stdOrthonormalBasis ℝ E
  let p : E → ℝ := fun x ↦ ‖∇ Φ x‖ ^ 2
  have hp_eq : ∀ x, p x = ∑ k : Fin (Module.finrank ℝ E), (fderiv ℝ Φ x (b k)) ^ 2 := fun x ↦ by
    have hsq : ‖∇ Φ x‖ ^ 2 = ∑ k : Fin (Module.finrank ℝ E), ⟪b k, ∇ Φ x⟫_ℝ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right (∇ Φ x)).symm
    rw [show p x = ‖∇ Φ x‖ ^ 2 from rfl, hsq]; congr 1 with k
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have hp : HasPolyDerivativeBound p := by
    rw [funext hp_eq]; exact hasPolyDerivativeBound_of_hasTemperateGrowth
      (Function.HasTemperateGrowth.sum fun k _ ↦ (hasTemperateGrowth_fderiv_apply hΦ (b k)).pow 2)
  have hcont_grad : Continuous (fun x : E ↦ ‖∇ Φ x‖) :=
    continuous_norm.comp ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous))
  obtain ⟨U, hU, hFU, hplb⟩ := exists_open_sq_pos_lowerBound hcont_grad hC hlb
  have hiter : ∀ m : ℕ, ∃ F_m : 𝓢(E, ℂ), tsupport F_m ⊆ U ∧ ∀ {s : ℝ}, s ≠ 0 →
      ∫ x : E, F x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) =
        ((Complex.I * (s : ℂ))⁻¹) ^ m *
          ∫ x : E, F_m x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) := by
    intro m; induction m with
    | zero => exact ⟨F, hFU, fun _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨F_m, hFm_supp, hFm_eq⟩ := ih
      let F_next := ibpStep Φ hp hU (by positivity) hplb (fun k ↦ b k) F_m hFm_supp
      refine ⟨F_next,
        (tsupport_ibpStep_subset hΦ hp hU (by positivity) hplb _ F_m hFm_supp).trans hFm_supp,
        fun {s} hs ↦ ?_⟩
      rw [hFm_eq hs, pow_succ, mul_assoc]; congr 1
      let v := fun k ↦ ibpPiece Φ hp hU (by positivity) hplb F_m hFm_supp (b k)
      have htg : ∀ k, (fun x : E ↦ ((fderiv ℝ Φ x (b k) : ℝ) : ℂ)).HasTemperateGrowth := fun k ↦
        Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_fderiv_apply hΦ (b k))
      have hsplit : ∀ x : E, F_m x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) =
          ∑ k, ((fderiv ℝ Φ x (b k) : ℝ) : ℂ) * v k x *
            Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ)) := fun x ↦ by
        rw [ibpStep_split hΦ hp hU (by positivity) hplb _ hp_eq F_m hFm_supp x, Finset.sum_mul]
      simp_rw [hsplit]
      rw [integral_finset_sum_complex _ fun k _ ↦
        (integrable_mul_cexp_phase hΦ (SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ ((fderiv ℝ Φ x (b k) : ℝ) : ℂ)) (v k)) s).congr
          (ae_of_all _ fun _ ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply (htg k)])]
      simp_rw [fun k ↦ integral_fderiv_mul_cexp_ibp hΦ (v k) (b k) hs, ← Finset.mul_sum]
      congr 1
      rw [← integral_finset_sum_complex _ fun k _ ↦
        integrable_mul_cexp_phase hΦ (-(lineDerivOp (b k) (v k))) s]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [F_next, ibpStep, v]; simp [Finset.sum_mul]
  obtain ⟨F_N, _, hFN⟩ := hiter N
  refine Asymptotics.IsBigO.of_bound (∫ x : E, ‖F_N x‖) ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
  rw [hFN hs, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg s), Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ x : E, F_N x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ))‖ ≤
      ∫ x : E, ‖F_N x‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      have hexp : Complex.I * ((s * Φ x : ℝ) : ℂ) = ((s * Φ x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]))
  rw [show (-1 : ℝ) * (N : ℝ) = -(N : ℝ) by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right hint_le (by positivity)

/-- Rapid $O(|s|^{-N})$ decay of oscillatory integrals with non-stationary phase (`Lemma 1`), as
$s \to -\infty$. -/
theorem nonstationaryPhase_schwartz_decay_atBot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : 𝓢(E, ℂ)) {Φ : E → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {C : ℝ} {M : ℕ} (hC : 0 < C)
    (hlb : ∀ x ∈ tsupport F, C * (1 + ‖x‖) ^ (-(M : ℝ)) ≤ ‖∇ Φ x‖) (N : ℕ) :
    (fun s : ℝ ↦ ∫ x : E, F x * Complex.exp (Complex.I * ((s * Φ x : ℝ) : ℂ))) =O[atBot]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  have htop := (nonstationaryPhase_schwartz_decay F
    (hasPolyDerivativeBound_of_hasTemperateGrowth hΦ.hasTemperateGrowth.neg) hC
    (fun x hx ↦ by rw [norm_gradient_neg]; exact hlb x hx) N).comp_tendsto tendsto_neg_atBot_atTop
  refine htop.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ by simp)
  dsimp only [Function.comp_apply]; congr 1 with x; congr 2
  simp only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_mul]; ring

/-- Rapid $O(|s|^{-N})$ decay of Cauchy principal value integrals when the transversal gradient
$\partial_{x'}\Phi$ is non-vanishing on $\mathrm{supp}(F)$ (`Lemma 2`), as
$s \to +\infty$. -/
theorem transversalNonstationaryPhase_pv_decay {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : 𝓢(E' × ℝ, ℂ)) {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {C : ℝ} {M : ℕ} (hC : 0 < C)
    (hlb : ∀ q ∈ tsupport F, C * (1 + ‖q‖) ^ (-(M : ℝ)) ≤ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖)
    (N : ℕ) :
    (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))) =O[atTop]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  let b' := stdOrthonormalBasis ℝ E'
  let p : E' × ℝ → ℝ := fun q ↦ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ ^ 2
  have hp_eq : ∀ q, p q = ∑ k : Fin (Module.finrank ℝ E'), (fderiv ℝ Φ q (b' k, 0)) ^ 2 :=
    fun q ↦ by
      have hsq : ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ ^ 2 =
          ∑ k : Fin (Module.finrank ℝ E'), ⟪b' k, ∇ (fun x' : E' ↦ Φ (x', q.2)) q.1⟫_ℝ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (b'.sum_sq_norm_inner_right (∇ (fun x' : E' ↦ Φ (x', q.2)) q.1)).symm
      rw [show p q = ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖ ^ 2 from rfl, hsq]; congr 1 with k
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
        slice_fderiv Φ q.1 q.2 (b' k) (hΦ.1.differentiable (by simp) q)]
  have hp : HasPolyDerivativeBound p := by
    rw [funext hp_eq]; exact hasPolyDerivativeBound_of_hasTemperateGrowth
      (Function.HasTemperateGrowth.sum fun k _ ↦
        (hasTemperateGrowth_fderiv_apply hΦ (b' k, 0)).pow 2)
  have hcont_g : Continuous (fun q : E' × ℝ ↦ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖) := by
    have heq : (fun q : E' × ℝ ↦ ∇ (fun x' : E' ↦ Φ (x', q.2)) q.1) =
        fun q ↦ (InnerProductSpace.toDual ℝ E').symm
          ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inl ℝ E' ℝ)) := by
      ext q; apply (InnerProductSpace.toDual ℝ E').injective; rw [toDual_gradient]; ext v
      rw [(InnerProductSpace.toDual ℝ E').apply_symm_apply]
      exact slice_fderiv Φ q.1 q.2 v (hΦ.1.differentiable (by simp) q)
    change Continuous (fun q ↦ ‖(fun r : E' × ℝ ↦ ∇ (fun x' : E' ↦ Φ (x', r.2)) r.1) q‖)
    rw [heq]; exact continuous_norm.comp ((InnerProductSpace.toDual ℝ E').symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ E' (E' × ℝ) ℝ).flip
        (ContinuousLinearMap.inl ℝ E' ℝ)).continuous.comp
        ((hΦ.1.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous)))
  obtain ⟨U, hU, hFU, hplb⟩ := exists_open_sq_pos_lowerBound hcont_g hC hlb
  have hiter : ∀ m : ℕ, ∃ F_m : 𝓢(E' × ℝ, ℂ), tsupport F_m ⊆ U ∧ ∀ {s : ℝ}, s ≠ 0 →
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
        ((Complex.I * (s : ℂ))⁻¹) ^ m *
          pvIntegral (fun q : E' × ℝ ↦ F_m q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) := by
    intro m; induction m with
    | zero => exact ⟨F, hFU, fun _ ↦ by simp⟩
    | succ m ih =>
      obtain ⟨F_m, hFm_supp, hFm_eq⟩ := ih
      let F_next := ibpStep Φ hp hU (by positivity) hplb (fun k ↦ (b' k, (0 : ℝ))) F_m hFm_supp
      refine ⟨F_next,
        (tsupport_ibpStep_subset hΦ hp hU (by positivity) hplb _ F_m hFm_supp).trans hFm_supp,
        fun {s} hs ↦ ?_⟩
      rw [hFm_eq hs, pow_succ, mul_assoc]; congr 1
      let v := fun k ↦ ibpPiece Φ hp hU (by positivity) hplb F_m hFm_supp (b' k, (0 : ℝ))
      have hslice : ∀ y : ℝ,
          (∫ x' : E', F_m (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ))) =
            (Complex.I * (s : ℂ))⁻¹ *
              ∫ x' : E', F_next (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ)) := by
        intro y
        have hΦy : HasPolyDerivativeBound (fun x' : E' ↦ Φ (x', y)) := by
          refine hasPolyDerivativeBound_of_hasTemperateGrowth ?_
          have h2 : (fun x' : E' ↦ (x', y)).HasTemperateGrowth := by
            have heq : (fun x' : E' ↦ (x', y)) =
                fun x' : E' ↦ ContinuousLinearMap.inl ℝ E' ℝ x' + (0, y) := by ext x' <;> simp
            rw [heq]; exact (ContinuousLinearMap.inl ℝ E' ℝ).hasTemperateGrowth.add
              (Function.HasTemperateGrowth.const (0, y))
          exact hΦ.hasTemperateGrowth.comp h2
        have hsplit : ∀ x' : E',
            F_m (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ)) =
              ∑ k, ((fderiv ℝ (fun z' : E' ↦ Φ (z', y)) x' (b' k) : ℝ) : ℂ) *
                (schwartzSliceFst (v k) y) x' *
                Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ)) := fun x' ↦ by
          rw [ibpStep_split hΦ hp hU (by positivity) hplb _ hp_eq F_m hFm_supp (x', y),
            Finset.sum_mul]
          congr 1 with k
          rw [slice_fderiv Φ x' y (b' k) (hΦ.1.differentiable (by simp) (x', y))]; rfl
        simp_rw [hsplit]
        have htg' : ∀ k, (fun x' : E' ↦
            ((fderiv ℝ (fun z' : E' ↦ Φ (z', y)) x' (b' k) : ℝ) : ℂ)).HasTemperateGrowth :=
          fun k ↦ Complex.hasTemperateGrowth_ofReal.comp
            (hasTemperateGrowth_fderiv_apply hΦy (b' k))
        rw [integral_finset_sum_complex _ fun k _ ↦
          (integrable_mul_cexp_phase hΦy (SchwartzMap.smulLeftCLM ℂ
            (fun x' : E' ↦ ((fderiv ℝ (fun z' : E' ↦ Φ (z', y)) x' (b' k) : ℝ) : ℂ))
            (schwartzSliceFst (v k) y)) s).congr
            (ae_of_all _ fun _ ↦ by simp [SchwartzMap.smulLeftCLM_apply_apply (htg' k)])]
        simp_rw [fun k ↦ integral_fderiv_mul_cexp_ibp hΦy (schwartzSliceFst (v k) y) (b' k) hs,
          ← Finset.mul_sum]
        congr 1
        rw [← integral_finset_sum_complex _ fun k _ ↦
          integrable_mul_cexp_phase hΦy (-(lineDerivOp (b' k) (schwartzSliceFst (v k) y))) s]
        refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
        have hder : ∀ k : Fin (Module.finrank ℝ E'),
            (-(lineDerivOp (b' k) (schwartzSliceFst (v k) y))) x' =
              -(lineDerivOp (b' k, (0 : ℝ)) (v k)) (x', y) := fun k ↦ by
          simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_inj]
          exact slice_fderiv (v k) x' y (b' k) (v k).differentiableAt
        simp_rw [hder]; dsimp only [F_next, ibpStep, v]; simp [Finset.sum_mul]
      have heq_fn : ∀ f : 𝓢(E' × ℝ, ℂ),
          (fun q : E' × ℝ ↦ f q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
            (cexpPhaseMulSchwartz hΦ s f : E' × ℝ → ℂ) := fun f ↦ funext fun q ↦ by
        rw [mul_comm]; rfl
      have htrunc : ∀ ε : ℝ, 0 < ε →
          pvTruncated (cexpPhaseMulSchwartz hΦ s F_m) ε =
            (Complex.I * (s : ℂ))⁻¹ * pvTruncated (cexpPhaseMulSchwartz hΦ s F_next) ε := by
        intro ε hε
        have hfub : ∀ f : 𝓢(E' × ℝ, ℂ),
            pvTruncated (cexpPhaseMulSchwartz hΦ s f) ε =
              ∫ y in {y : ℝ | ε < |y|}, ((y : ℂ))⁻¹ *
                ∫ x' : E', f (x', y) * Complex.exp (Complex.I * ((s * Φ (x', y) : ℝ) : ℂ)) := by
          intro f; let g := cexpPhaseMulSchwartz hΦ s f
          have hm : MeasurableSet {q : E' × ℝ | ε < |q.2|} :=
            isOpen_lt continuous_const (continuous_abs.comp continuous_snd) |>.measurableSet
          have hm1 : MeasurableSet {y : ℝ | ε < |y|} :=
            (isOpen_lt continuous_const continuous_abs).measurableSet
          have hint_on : IntegrableOn (fun q : E' × ℝ ↦ ((q.2 : ℂ))⁻¹ * g q)
              {q : E' × ℝ | ε < |q.2|} volume := by
            refine (schwartz_integrable_prod g).integrableOn.bdd_mul (c := ε⁻¹)
              (Complex.continuous_ofReal.comp continuous_snd).measurable.inv.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hm] with q hq
            rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]; exact inv_anti₀ hε hq.le
          have hint : Integrable (fun q : E' × ℝ ↦
              {q : E' × ℝ | ε < |q.2|}.indicator (fun r : E' × ℝ ↦ ((r.2 : ℂ))⁻¹ * g r) q)
              volume := hint_on.integrable_indicator hm
          change (∫ q in {q : E' × ℝ | ε < |q.2|}, ((q.2 : ℂ))⁻¹ * g q) = _
          rw [← integral_indicator hm, Measure.volume_eq_prod]
          refine (integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])).trans ?_
          rw [← integral_indicator hm1]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hy : ε < |y|
          · simp only [hy, indicator_of_mem, mem_ofPred_eq, integral_const_mul]
            congr 1; refine integral_congr_ae (ae_of_all _ fun x' ↦ ?_)
            dsimp only; rw [mul_comm]; rfl
          · simp [hy]
        rw [hfub F_m, hfub F_next, ← integral_const_mul]
        refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_abs).measurableSet
          fun y _ ↦ ?_
        rw [hslice y]; ring
      rw [heq_fn F_m, heq_fn F_next]
      refine tendsto_nhds_unique (tendsto_pvTruncated (cexpPhaseMulSchwartz hΦ s F_m)) ?_
      refine ((tendsto_pvTruncated (cexpPhaseMulSchwartz hΦ s F_next)).const_mul
        ((Complex.I * (s : ℂ))⁻¹)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [htrunc ε hε]
  obtain ⟨F_N, _, hFN⟩ := hiter (N + 1)
  obtain ⟨Cp, Pp, hCp, hbp⟩ :=
    schwartzFunctional_cexpPhaseMulSchwartz_le hΦ 1 (Module.finrank ℝ E' + 3)
  let C_dim : ℝ := 2 * (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) +
    (∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ))) *
      (∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ))
  let B : ℝ := 2 * C_dim * Cp * schwartzFunctional 1 (Module.finrank ℝ E' + 3 + Pp) F_N
  refine Asymptotics.IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
  have hs0 : s ≠ 0 := by linarith
  have habs1 : 1 ≤ |s| := by rwa [abs_of_pos (by linarith)]
  have hfn_N : (fun q : E' × ℝ ↦ F_N q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ))) =
      (cexpPhaseMulSchwartz hΦ s F_N : E' × ℝ → ℂ) := funext fun q ↦ by rw [mul_comm]; rfl
  rw [hFN hs0, hfn_N, norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_neg_one, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg s), Real.norm_of_nonneg (by positivity)]
  have hCdim_nn : 0 ≤ C_dim := by
    have : 0 ≤ ∫ x' : E', (1 + ‖x'‖) ^ (-((Module.finrank ℝ E' + 1 : ℕ) : ℝ)) :=
      integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    dsimp [C_dim]; positivity
  have hpv_le := (norm_pvIntegral_le (cexpPhaseMulSchwartz hΦ s F_N)).trans
    (mul_le_mul_of_nonneg_left (hbp s F_N) hCdim_nn)
  have h1s : 1 + |s| ≤ 2 * |s| := by linarith
  rw [show (-1 : ℝ) * ((N + 1 : ℕ) : ℝ) = -((N + 1 : ℕ) : ℝ) by ring]
  have hpow_s : |s| ^ (-((N + 1 : ℕ) : ℝ)) * (2 * |s|) = 2 * |s| ^ (-(N : ℝ)) := by
    have : |s| ^ (-((N + 1 : ℕ) : ℝ)) * |s| = |s| ^ (-(N : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one |s|]
      rw [← Real.rpow_add (by linarith)]; congr 1; push_cast; ring
    linarith
  have hsf_nn := schwartzFunctional_nonneg 1 (Module.finrank ℝ E' + 3 + Pp) F_N
  calc |s| ^ (-((N + 1 : ℕ) : ℝ)) * ‖pvIntegral (cexpPhaseMulSchwartz hΦ s F_N)‖
      ≤ |s| ^ (-((N + 1 : ℕ) : ℝ)) *
          (C_dim * (Cp * (1 + |s|) ^ 1 *
            schwartzFunctional 1 (Module.finrank ℝ E' + 3 + Pp) F_N)) := by gcongr
    _ ≤ |s| ^ (-((N + 1 : ℕ) : ℝ)) *
          (C_dim * (Cp * (2 * |s|) *
            schwartzFunctional 1 (Module.finrank ℝ E' + 3 + Pp) F_N)) := by rw [pow_one]; gcongr
    _ = (|s| ^ (-((N + 1 : ℕ) : ℝ)) * (2 * |s|)) * C_dim * Cp *
          schwartzFunctional 1 (Module.finrank ℝ E' + 3 + Pp) F_N := by ring
    _ = B * |s| ^ (-(N : ℝ)) := by rw [hpow_s]; dsimp [B]; ring

/-- Rapid $O(|s|^{-N})$ decay of Cauchy principal value integrals with non-stationary transversal
phase (`Lemma 2`), as $s \to -\infty$. -/
theorem transversalNonstationaryPhase_pv_decay_atBot {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (F : 𝓢(E' × ℝ, ℂ)) {Φ : E' × ℝ → ℝ} (hΦ : HasPolyDerivativeBound Φ)
    {C : ℝ} {M : ℕ} (hC : 0 < C)
    (hlb : ∀ q ∈ tsupport F, C * (1 + ‖q‖) ^ (-(M : ℝ)) ≤ ‖∇ (fun x' : E' ↦ Φ (x', q.2)) q.1‖)
    (N : ℕ) :
    (fun s : ℝ ↦
      pvIntegral (fun q : E' × ℝ ↦ F q * Complex.exp (Complex.I * ((s * Φ q : ℝ) : ℂ)))) =O[atBot]
      (fun s : ℝ ↦ |s| ^ (-(N : ℝ))) := by
  have htop := (transversalNonstationaryPhase_pv_decay F
    (hasPolyDerivativeBound_of_hasTemperateGrowth hΦ.hasTemperateGrowth.neg) hC
    (fun q hx ↦ by
      rw [show (fun x' : E' ↦ (-Φ) (x', q.2)) = -(fun x' : E' ↦ Φ (x', q.2)) from rfl,
        norm_gradient_neg]
      exact hlb q hx) N).comp_tendsto tendsto_neg_atBot_atTop
  refine htop.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ by simp)
  dsimp only [Function.comp_apply]; congr 1 with q; congr 2
  simp only [Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_mul]; ring

end PolyDerivativeBoundsAndNonstationary

end Papers.arxiv_2210_17413
