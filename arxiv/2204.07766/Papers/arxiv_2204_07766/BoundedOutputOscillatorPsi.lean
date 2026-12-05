module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded Output Oscillator $\boldsymbol{\psi}$ (`arXiv:2204.07766v1`, Sec. 6 & App. B)

This module formalizes the auxiliary target map $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi)$,
the counterexample to the non-strict condition (`thm:psiDefinable`), the strict repair
(`psiDefinable_strict`), positive definiteness of $J_{\boldsymbol{\psi}}$ (Remark 4), and uniform
Lipschitz continuity of $\boldsymbol{s}_1 \mapsto \boldsymbol{\psi}(\boldsymbol{s}_1, \varphi)$.

## Main declarations

* `bmdvoPsiArg`, `bmdvoPsiArg_eq_matrix`, `bmdvoPsi`: auxiliary target map
  $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi) =
  \tanh^{-1}(J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1} \tanh(\boldsymbol{g}_v))$.
* `psiDefinable_unrepaired_counterexample`: $\mathcal{C}^\infty$ periodic counterexample showing
  non-strict Eq. (17) permits $\tanh^{-1}(1)$.
* `psiDefinable_strict`, `bmdvoJacDiag_psi_posDef`: global well-posedness, uniform bound `< 1`,
  target consistency, and uniform positive definiteness of $J_{\boldsymbol{\psi}}$ under strict
  Eq. (17).
* `bmdvoPsi_lipschitz_in_s1`: uniform Lipschitz continuity of $\boldsymbol{\psi}(\cdot, \varphi)$
  in $\boldsymbol{s}_1$ across all phases $\varphi \in \mathbb{R}$.

## Source correspondence

* Section 6, Eq. (17),
  Eq. (19), Remark 4,
  and Appendix B.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2).
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma one_sub_tanh_sq_pos' (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma one_sub_tanh_sq_le_one (x : ℝ) : 1 - Real.tanh x ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (Real.tanh x)]

private lemma hasDerivAt_piLp_of_coord {m : ℕ} {g : ℝ → Fin m → ℝ} {g' : Fin m → ℝ} {t : ℝ}
    (hg : ∀ i : Fin m, HasDerivAt (fun u ↦ g u i) (g' i) t) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (g u)) (WithLp.toLp 2 g') t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have hpi : HasDerivAt g g' t := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact tendsto_pi_nhds.mpr fun i ↦ (hasDerivAt_iff_tendsto_slope.mp (hg i)).congr fun _ ↦ rfl
  exact e.hasFDerivAt.comp_hasDerivAt t hpi

section PsiWellPosedness

/-- Argument $J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1} \tanh(\boldsymbol{g}_v)$ of
$\tanh^{-1}$ in the definition of $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi)$. -/
noncomputable def bmdvoPsiArg {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ((1 - Real.tanh (s₁ i) ^ 2) /
      (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)) *
      (deriv f φ i / dyMax i)

/-- Definitional equation for `bmdvoPsiArg`. -/
lemma bmdvoPsiArg_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPsiArg yMin yMax dyMax f s₁ φ = WithLp.toLp 2 fun i ↦
      ((1 - Real.tanh (s₁ i) ^ 2) /
        (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)) *
        (deriv f φ i / dyMax i) := rfl

@[simp]
lemma bmdvoPsiArg_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoPsiArg yMin yMax dyMax f s₁ φ i =
      ((1 - Real.tanh (s₁ i) ^ 2) /
        (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)) *
        (deriv f φ i / dyMax i) := rfl

/-- Equivalence between `bmdvoPsiArg` and $J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1}
\tanh(\boldsymbol{g}_v)$ when $\boldsymbol{f}(\varphi) \in \mathcal{Q}$. -/
theorem bmdvoPsiArg_eq_matrix {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hfQ : IsCurveInQ yMin yMax dyMax f)
    (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPsiArg yMin yMax dyMax f s₁ φ =
      matMulVec (bmdvoJacDiag (bmdvoDeltaY yMin yMax) s₁ *
        bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
        (vecTanh (bmdvoDesiredVel dyMax f φ)) := by
  ext i
  have hδ := (bmdvoDeltaY_pos hy i).ne'
  rw [bmdvoPsiArg_apply, matMulVec_mul, bmdvoJacDiag_def, bmdvoJacInvDiag_def]
  simp only [matMulVec_apply, diagVec_mulVec, vecTanh_apply]
  rw [tanh_bmdvoDesiredPos hy hfQ φ i, tanh_bmdvoDesiredVel hdy hfQ φ i]
  field_simp [hδ]

/-- Auxiliary state target $\boldsymbol{\psi}(\boldsymbol{s}_1, \varphi) =
\tanh^{-1}\!\left(J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1} \tanh(\boldsymbol{g}_v)
\right)$. -/
noncomputable def bmdvoPsi {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  vecArtanh (bmdvoPsiArg yMin yMax dyMax f s₁ φ)

/-- Definitional equation for `bmdvoPsi`. -/
lemma bmdvoPsi_def {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    bmdvoPsi yMin yMax dyMax f s₁ φ = vecArtanh (bmdvoPsiArg yMin yMax dyMax f s₁ φ) := rfl

@[simp]
lemma bmdvoPsi_apply {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n) :
    bmdvoPsi yMin yMax dyMax f s₁ φ i =
      Real.artanh (bmdvoPsiArg yMin yMax dyMax f s₁ φ i) := rfl

/-- Counterexample to un-repaired Theorem 2: for $n = 1$,
$y_{\min} = -1$, $y_{\max} = 1$, $\delta_{\dot{y}} = 1$, and $f(\varphi) =
\frac{\sqrt{3}}{2}\sin\varphi$, $f$ is $2\pi$-periodic, smooth, strictly inside $\mathcal{Q}$, and
satisfies the non-strict inequality (17) everywhere, yet at $\varphi_0 = \arccos(1/\sqrt{3}) \in
[0, 2\pi]$ and $s_1 = 0$, the argument of $\tanh^{-1}$ equals $1 \notin \mathrm{range}(\tanh)$. -/
theorem psiDefinable_unrepaired_counterexample :
    ∃ (yMin yMax dyMax : EuclideanSpace ℝ (Fin 1)) (f : ℝ → EuclideanSpace ℝ (Fin 1))
      (T φ₀ : ℝ) (s₁ : EuclideanSpace ℝ (Fin 1)),
      0 < T ∧ Function.Periodic f T ∧ ContDiff ℝ ⊤ f ∧
        IsCurveInQ yMin yMax dyMax f ∧
        (∀ φ ∈ Icc (0 : ℝ) T, ∀ i : Fin 1,
          bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| ≤
            |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) ∧
        φ₀ ∈ Icc (0 : ℝ) T ∧
        bmdvoPsiArg yMin yMax dyMax f s₁ φ₀ 0 = 1 ∧
        (1 : ℝ) ∉ Set.range Real.tanh := by
  let yMin : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -1)
  let yMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let dyMax : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun φ ↦ WithLp.toLp 2 (fun _ ↦ (Real.sqrt 3 / 2) * Real.sin φ)
  let T : ℝ := 2 * Real.pi
  let φ₀ : ℝ := Real.arccos (1 / Real.sqrt 3)
  let s₁ : EuclideanSpace ℝ (Fin 1) := 0
  have hderiv : ∀ φ : ℝ, deriv f φ = WithLp.toLp 2 (fun _ ↦ (Real.sqrt 3 / 2) * Real.cos φ) :=
    fun φ ↦ (hasDerivAt_piLp_of_coord
      fun _ ↦ (Real.hasDerivAt_sin φ).const_mul (Real.sqrt 3 / 2)).deriv
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt1 : 1 < Real.sqrt 3 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 3)).trans_eq' Real.sqrt_one
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨yMin, yMax, dyMax, f, T, φ₀, s₁, Real.two_pi_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ; ext i; simp [f, T, Real.sin_add_two_pi]
  · let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
    change ContDiff ℝ ⊤ (fun φ ↦ e (fun _ : Fin 1 ↦ (Real.sqrt 3 / 2) * Real.sin φ))
    exact e.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_const.mul Real.contDiff_sin)
  · intro φ
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      have hbd : |(Real.sqrt 3 / 2) * Real.sin φ| < 1 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : (Real.sqrt 3 / 2) * |Real.sin φ| ≤ Real.sqrt 3 / 2 :=
          mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one φ)
        linarith [hsqrt3_lt2]
      exact abs_lt.mp hbd
    · fin_cases i
      rw [hderiv φ]
      change |(Real.sqrt 3 / 2) * Real.cos φ| < 1
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : (Real.sqrt 3 / 2) * |Real.cos φ| ≤ Real.sqrt 3 / 2 :=
        mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one φ)
      linarith [hsqrt3_lt2]
  · intro φ _ i
    fin_cases i
    simp only [bmdvoDeltaY_apply, bmdvoYAvg_apply, yMin, yMax, dyMax, f, hderiv]
    have hnn : 0 ≤ (1 / 2 * (1 - (-1 : ℝ))) ^ 2 -
        ((Real.sqrt 3 / 2) * Real.sin φ - 1 / 2 * (1 + (-1 : ℝ))) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [abs_of_nonneg hnn, abs_mul, abs_of_pos (by positivity)]
    have hid : (1 / 2 * (1 - (-1 : ℝ))) ^ 2 -
        ((Real.sqrt 3 / 2) * Real.sin φ - 1 / 2 * (1 + (-1 : ℝ))) ^ 2 -
        (Real.sqrt 3 / 2) * |Real.cos φ| =
        (3 / 4 : ℝ) * (|Real.cos φ| - 1 / Real.sqrt 3) ^ 2 := by
      have hsin_sq : ((Real.sqrt 3 / 2) * Real.sin φ - 1 / 2 * (1 + (-1 : ℝ))) ^ 2 =
          (3 / 4 : ℝ) * (1 - |Real.cos φ| ^ 2) := by
        have h1 : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
          rw [div_pow, hsqrt3_sq]
          norm_num
        have h2 : Real.sin φ ^ 2 = 1 - |Real.cos φ| ^ 2 := by
          rw [sq_abs]
          linarith [Real.sin_sq_add_cos_sq φ]
        calc ((Real.sqrt 3 / 2) * Real.sin φ - 1 / 2 * (1 + (-1 : ℝ))) ^ 2
            = (Real.sqrt 3 / 2) ^ 2 * Real.sin φ ^ 2 := by ring
          _ = (3 / 4 : ℝ) * (1 - |Real.cos φ| ^ 2) := by rw [h1, h2]
      rw [hsin_sq]
      have hne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
      field_simp [hne]
      ring_nf
      rw [hsqrt3_sq, show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, hsqrt3_sq]]
      ring
    have hsq : 0 ≤ (3 / 4 : ℝ) * (|Real.cos φ| - 1 / Real.sqrt 3) ^ 2 := by positivity
    linarith
  · refine ⟨Real.arccos_nonneg _, ?_⟩
    linarith [Real.arccos_le_pi (1 / Real.sqrt 3), Real.pi_pos]
  · have hcos_bd : 1 / Real.sqrt 3 ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg zero_le_one hsqrt3_pos.le],
        ((div_lt_one hsqrt3_pos).mpr hsqrt3_gt1).le⟩
    have hcos_eq : Real.cos φ₀ = 1 / Real.sqrt 3 := Real.cos_arccos hcos_bd.1 hcos_bd.2
    have hsin_sq : Real.sin φ₀ ^ 2 = 2 / 3 := by
      have h1 := Real.sin_sq_add_cos_sq φ₀
      rw [hcos_eq, div_pow, one_pow, hsqrt3_sq] at h1
      linarith
    rw [bmdvoPsiArg_apply, bmdvoYAvg_apply, bmdvoDeltaY_apply, hderiv φ₀]
    simp only [s₁, yMin, yMax, dyMax, f, PiLp.zero_apply, Real.tanh_zero]
    have hnum : (Real.sqrt 3 / 2) * Real.cos φ₀ = 1 / 2 := by
      rw [hcos_eq]
      have hne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
      field_simp [hne]
    have hden : 1 - ((Real.sqrt 3 / 2) * Real.sin φ₀) ^ 2 = 1 / 2 := by
      have h1 : ((Real.sqrt 3 / 2) * Real.sin φ₀) ^ 2 = (3 / 4 : ℝ) * Real.sin φ₀ ^ 2 := by
        nlinarith [hsqrt3_sq]
      rw [h1, hsin_sq]
      norm_num
    have h12 : ((Real.sqrt 3 / 2 * Real.sin φ₀ - 1 / 2 * (1 + (-1 : ℝ))) /
        (1 / 2 * (1 - (-1 : ℝ)))) ^ 2 = ((Real.sqrt 3 / 2) * Real.sin φ₀) ^ 2 := by ring
    rw [h12, hden]
    have hnum' : Real.sqrt 3 / 2 * Real.cos φ₀ / 1 = 1 / 2 := by rw [div_one, hnum]
    rw [hnum']
    norm_num
  · rintro ⟨x, hx⟩
    linarith [Real.tanh_lt_one x]

/-- Repaired Theorem 2 & Remark 4: replacing `≤` in Eq. (17) with
strict componentwise `<` on `[0, T]` guarantees $\boldsymbol{f}(\varphi) \in \mathcal{Q}$ globally,
uniform contraction $|(J_{\boldsymbol{s}_1} J_{\boldsymbol{g}_p}^{-1} \tanh(\boldsymbol{g}_v))_i|
\le \theta < 1$, well-definedness and uniform boundedness of $\boldsymbol{\psi}(\boldsymbol{s}_1,
\varphi)$, target consistency $\boldsymbol{\psi}(\boldsymbol{g}_p(\varphi), \varphi) =
\boldsymbol{g}_v(\varphi)$, and uniform positive definiteness of $J_{\boldsymbol{\psi}}$. -/
theorem psiDefinable_strict {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    IsCurveInQ yMin yMax dyMax f ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
        (∀ s₁ : EuclideanSpace ℝ (Fin n), ∀ φ : ℝ, ∀ i : Fin n,
          |bmdvoPsiArg yMin yMax dyMax f s₁ φ i| ≤ θ) ∧
        (∀ s₁ : EuclideanSpace ℝ (Fin n), ∀ φ : ℝ,
          vecTanh (bmdvoPsi yMin yMax dyMax f s₁ φ) = bmdvoPsiArg yMin yMax dyMax f s₁ φ) ∧
        (∀ φ : ℝ,
          bmdvoPsi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ =
            bmdvoDesiredVel dyMax f φ) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
          (v : EuclideanSpace ℝ (Fin n)),
          c * ‖v‖ ^ 2 ≤
            ⟪v, matMulVec (bmdvoJacDiag dyMax (bmdvoPsi yMin yMax dyMax f s₁ φ)) v⟫) := by
  have hd_per := periodic_deriv_of_periodic hf_per
  have hd_cont : Continuous (deriv f) :=
    contDiff_one_iff_deriv.mp (hf.of_le (by decide)) |>.2
  have hQ_Icc : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i : Fin n,
      (yMin i < f φ i ∧ f φ i < yMax i) ∧
        (0 < 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) ∧
        (|deriv f φ i / dyMax i| /
          (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) < 1) ∧
        (|deriv f φ i| < dyMax i) := by
    intro φ hφ i
    have hδ := bmdvoDeltaY_pos hy i
    obtain ⟨hlo, hhi⟩ := hf_pos_bd φ hφ i
    have hlo' : -bmdvoDeltaY yMin yMax i < f φ i - bmdvoYAvg yMin yMax i := by
      rw [← bmdvoYAvg_sub_bmdvoDeltaY yMin yMax i] at hlo; linarith
    have hhi' : f φ i - bmdvoYAvg yMin yMax i < bmdvoDeltaY yMin yMax i := by
      rw [← bmdvoYAvg_add_bmdvoDeltaY yMin yMax i] at hhi; linarith
    have hpos_num : 0 < bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2 := by
      nlinarith
    have hpos_den :
        0 < 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 := by
      have heq : 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 =
          (bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2) /
            bmdvoDeltaY yMin yMax i ^ 2 := by field_simp [hδ.ne']
      rw [heq]; exact div_pos hpos_num (sq_pos_of_pos hδ)
    have hstr := hstrict φ hφ i
    rw [abs_of_pos hpos_num] at hstr
    have hratio : |deriv f φ i / dyMax i| /
        (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) < 1 := by
      rw [div_lt_one hpos_den, abs_div, abs_of_pos (hdy i), div_lt_iff₀ (hdy i)]
      have hmul :
          (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) * dyMax i =
            ((bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2) * dyMax i) /
              bmdvoDeltaY yMin yMax i ^ 2 := by field_simp [hδ.ne']
      rw [hmul, lt_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
      exact hstr
    have hden_le1 : 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i)]
    have hvel : |deriv f φ i| < dyMax i := by
      have h1 := lt_of_lt_of_le ((div_lt_one hpos_den).mp hratio) hden_le1
      rwa [abs_div, abs_of_pos (hdy i), div_lt_one (hdy i)] at h1
    exact ⟨⟨hlo, hhi⟩, hpos_den, hratio, hvel⟩
  have hQ_all : IsCurveInQ yMin yMax dyMax f := fun φ ↦ by
    obtain ⟨τ, hτ, k, hk⟩ := exists_shift_mem_Ico hT φ
    have hτ_icc := Ico_subset_Icc_self hτ
    have hf_sh : f τ = f φ := hk ▸ periodic_add_int_mul hf_per φ k
    have hd_sh : deriv f τ = deriv f φ := hk ▸ periodic_add_int_mul hd_per φ k
    exact ⟨fun i ↦ hf_sh ▸ (hQ_Icc τ hτ_icc i).1, fun i ↦ hd_sh ▸ (hQ_Icc τ hτ_icc i).2.2.2⟩
  refine ⟨hQ_all, ?_⟩
  by_cases hn : Nonempty (Fin n)
  · have hcoord_bound : ∀ i : Fin n, ∃ θᵢ : ℝ, 0 ≤ θᵢ ∧ θᵢ < 1 ∧
        ∀ φ ∈ Icc (0 : ℝ) T,
          |deriv f φ i / dyMax i| /
            (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) ≤ θᵢ := by
      intro i
      let g : ℝ → ℝ := fun φ ↦
        |deriv f φ i / dyMax i| /
          (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)
      have hg_cont : Continuous g := by
        refine ((((coordCLM i).continuous.comp hd_cont).div_const _).abs).div
          (continuous_const.sub (((((coordCLM i).continuous.comp hf.continuous).sub
            continuous_const).div_const _).pow 2)) fun φ ↦ ?_
        obtain ⟨τ, hτ, k, hk⟩ := exists_shift_mem_Ico hT φ
        have hf_sh : f τ = f φ := hk ▸ periodic_add_int_mul hf_per φ k
        exact (hf_sh ▸ (hQ_Icc τ (Ico_subset_Icc_self hτ) i).2.1).ne'
      obtain ⟨φᵢ, hφᵢ_mem, hφᵢ_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.mpr hT.le⟩ hg_cont.continuousOn
      exact ⟨g φᵢ, div_nonneg (abs_nonneg _) (hQ_Icc φᵢ hφᵢ_mem i).2.1.le,
        (hQ_Icc φᵢ hφᵢ_mem i).2.2.1, fun φ hφ ↦ hφᵢ_max hφ⟩
    choose θᵢ hθᵢ_nn hθᵢ_lt hθᵢ_max using hcoord_bound
    let S : Finset ℝ := Finset.univ.image θᵢ
    have hS_ne : S.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let θ : ℝ := S.max' hS_ne
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; rw [← hi₀]; exact hθᵢ_nn i₀
    have hθ_lt : θ < 1 := by dsimp [θ]; rw [← hi₀]; exact hθᵢ_lt i₀
    have hpsi_bd : ∀ (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) (i : Fin n),
        |bmdvoPsiArg yMin yMax dyMax f s₁ φ i| ≤ θ := by
      intro s₁ φ i
      obtain ⟨τ, hτ, k, hk⟩ := exists_shift_mem_Ico hT φ
      have hτ_icc := Ico_subset_Icc_self hτ
      have hf_sh : f τ = f φ := hk ▸ periodic_add_int_mul hf_per φ k
      have hd_sh : deriv f τ = deriv f φ := hk ▸ periodic_add_int_mul hd_per φ k
      have hden_pos :
          0 < 1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 :=
        hf_sh ▸ (hQ_Icc τ hτ_icc i).2.1
      have hle_ratio : |bmdvoPsiArg yMin yMax dyMax f s₁ φ i| ≤
          |deriv f τ i / dyMax i| /
            (1 - ((f τ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) := by
        rw [bmdvoPsiArg_apply, hf_sh, hd_sh, abs_mul, abs_div,
          abs_of_nonneg (one_sub_tanh_sq_pos' (s₁ i)).le, abs_of_pos hden_pos,
          div_mul_eq_mul_div, mul_comm (1 - Real.tanh (s₁ i) ^ 2)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (one_sub_tanh_sq_le_one (s₁ i))) hden_pos.le
      exact hle_ratio.trans ((hθᵢ_max i τ hτ_icc).trans
        (Finset.le_max' S _ (Finset.mem_image_of_mem θᵢ (Finset.mem_univ i))))
    have h_tanh_psi : ∀ (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ),
        vecTanh (bmdvoPsi yMin yMax dyMax f s₁ φ) = bmdvoPsiArg yMin yMax dyMax f s₁ φ :=
      fun s₁ φ ↦ vecTanh_vecArtanh fun i ↦ (hpsi_bd s₁ φ i).trans_lt hθ_lt
    have h_target : ∀ φ : ℝ,
        bmdvoPsi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ =
          bmdvoDesiredVel dyMax f φ := fun φ ↦ by
      ext i
      rw [bmdvoPsi_apply, bmdvoPsiArg_apply, tanh_bmdvoDesiredPos hy hQ_all φ i,
        bmdvoDesiredVel_apply]
      obtain ⟨τ, hτ, k, hk⟩ := exists_shift_mem_Ico hT φ
      have hf_sh : f τ = f φ := hk ▸ periodic_add_int_mul hf_per φ k
      rw [div_self (hf_sh ▸ (hQ_Icc τ (Ico_subset_Icc_self hτ) i).2.1.ne'), one_mul]
    let D : Finset ℝ := Finset.univ.image dyMax
    have hD_ne : D.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let dMin : ℝ := D.min' hD_ne
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
    have hdMin_pos : 0 < dMin := by dsimp [dMin]; rw [← hj]; exact hdy j
    let c : ℝ := dMin * (1 - θ ^ 2)
    have hc_pos : 0 < c := mul_pos hdMin_pos (by nlinarith)
    refine ⟨θ, hθ_nn, hθ_lt, hpsi_bd, h_tanh_psi, h_target, c, hc_pos, fun s₁ φ v ↦ ?_⟩
    rw [inner_matMulVec_eq_dotProduct, PiLp.norm_sq_eq_of_L2, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : dMin ≤ dyMax i :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem dyMax (Finset.mem_univ i))
    have hti : Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i) ^ 2 ≤ θ ^ 2 := by
      have ht_eq : Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i) =
          bmdvoPsiArg yMin yMax dyMax f s₁ φ i :=
        congr_arg (fun u ↦ u i) (h_tanh_psi s₁ φ)
      rw [ht_eq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpsi_bd s₁ φ i) 2
    have h1 : 0 ≤ 1 - θ ^ 2 := by nlinarith
    have hcoeff : c ≤ dyMax i * (1 - Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i) ^ 2) :=
      mul_le_mul hdi (by linarith) h1 (hdy i).le
    rw [bmdvoJacDiag_def, diagVec_mulVec]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v i)]
  · rw [not_nonempty_iff] at hn
    refine ⟨0, le_rfl, zero_lt_one, fun _ _ i ↦ (hn.false i).elim,
      fun _ _ ↦ by ext i; exact (hn.false i).elim,
      fun _ ↦ by ext i; exact (hn.false i).elim, 1, zero_lt_one, fun _ _ v ↦ ?_⟩
    have hv0 : v = 0 := by ext i; exact (hn.false i).elim
    simp [hv0]

/-- Remark 4: under the strict feasibility condition (17), $J_{\boldsymbol{\psi}}(\boldsymbol{s}_1,
\varphi)$ is positive definite for all $(\boldsymbol{s}_1, \varphi) \in \mathbb{R}^n \times
\mathbb{R}$. -/
theorem bmdvoJacDiag_psi_posDef {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (s₁ : EuclideanSpace ℝ (Fin n)) (φ : ℝ) :
    (bmdvoJacDiag dyMax (bmdvoPsi yMin yMax dyMax f s₁ φ)).PosDef := by
  obtain ⟨_, θ, _, hθ_lt, hpsi_bd, h_tanh_psi, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  refine diagVec_posDef fun i ↦ ?_
  dsimp only
  have ht_eq : Real.tanh (bmdvoPsi yMin yMax dyMax f s₁ φ i) =
      bmdvoPsiArg yMin yMax dyMax f s₁ φ i :=
    congr_arg (fun u ↦ u i) (h_tanh_psi s₁ φ)
  have habs : |bmdvoPsiArg yMin yMax dyMax f s₁ φ i| < 1 :=
    (hpsi_bd s₁ φ i).trans_lt hθ_lt
  rw [ht_eq]
  have h1 : 0 < 1 - bmdvoPsiArg yMin yMax dyMax f s₁ φ i ^ 2 := by
    nlinarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]
  exact mul_pos (hdy i) h1

/-- Uniform Lipschitz continuity of $\boldsymbol{s}_1 \mapsto \boldsymbol{\psi}(\boldsymbol{s}_1,
\varphi)$ across all phases $\varphi \in \mathbb{R}$ under strict Eq. (17). -/
theorem bmdvoPsi_lipschitz_in_s1 {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ∃ L_ψ : ℝ, 0 ≤ L_ψ ∧ ∀ (s₁ s₁' : EuclideanSpace ℝ (Fin n)) (φ : ℝ),
      ‖bmdvoPsi yMin yMax dyMax f s₁ φ - bmdvoPsi yMin yMax dyMax f s₁' φ‖ ≤
        L_ψ * ‖s₁ - s₁'‖ := by
  obtain ⟨_, θ, hθ_nn, hθ_lt, hpsi_bd, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  let L_ψ : ℝ := 2 / (1 - θ ^ 2)
  have hden_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hL_nn : 0 ≤ L_ψ := by positivity
  refine ⟨L_ψ, hL_nn, fun s₁ s₁' φ ↦ ?_⟩
  have hcoord : ∀ i : Fin n,
      |bmdvoPsi yMin yMax dyMax f s₁ φ i - bmdvoPsi yMin yMax dyMax f s₁' φ i| ≤
        L_ψ * |s₁ i - s₁' i| := fun i ↦ by
    let c : ℝ :=
      (1 / (1 - ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)) *
        (deriv f φ i / dyMax i)
    have hc_bd : |c| ≤ θ := by
      have h0 := hpsi_bd 0 φ i
      simpa [bmdvoPsiArg_apply, c] using h0
    let g : ℝ → ℝ := fun u ↦ Real.artanh ((1 - Real.tanh u ^ 2) * c)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g
        ((1 - ((1 - Real.tanh u ^ 2) * c) ^ 2)⁻¹ *
          (-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c)) u := fun u ↦ by
      have h1 : HasDerivAt (fun r ↦ (1 - Real.tanh r ^ 2) * c)
          (-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c) u := by
        have ht := Real.hasDerivAt_tanh u
        have hp : HasDerivAt (fun r ↦ 1 - Real.tanh r ^ 2)
            (-2 * Real.tanh u * (1 - Real.tanh u ^ 2)) u := by
          refine ((ht.pow 2).const_sub 1).congr_deriv ?_
          rw [← Real.one_sub_tanh_sq]
          ring
        exact (hp.mul_const c).congr_deriv (by ring)
      have hmem : (1 - Real.tanh u ^ 2) * c ∈ Ioo (-1 : ℝ) 1 := by
        have habs : |(1 - Real.tanh u ^ 2) * c| ≤ θ := by
          rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_pos' u).le]
          exact (mul_le_of_le_one_left (abs_nonneg c) (one_sub_tanh_sq_le_one u)).trans hc_bd
        exact abs_lt.mp (habs.trans_lt hθ_lt)
      exact h1.artanh hmem
    have hg_bd : ∀ u : ℝ,
        ‖(1 - ((1 - Real.tanh u ^ 2) * c) ^ 2)⁻¹ *
          (-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c)‖ ≤ L_ψ := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have habs : |(1 - Real.tanh u ^ 2) * c| ≤ θ := by
        rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_pos' u).le]
        exact (mul_le_of_le_one_left (abs_nonneg c) (one_sub_tanh_sq_le_one u)).trans hc_bd
      have hsq_le : ((1 - Real.tanh u ^ 2) * c) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hden_ge : 1 - θ ^ 2 ≤ 1 - ((1 - Real.tanh u ^ 2) * c) ^ 2 := by linarith
      have hden_u_pos : 0 < 1 - ((1 - Real.tanh u ^ 2) * c) ^ 2 := lt_of_lt_of_le hden_pos hden_ge
      have hinv_le : (1 - ((1 - Real.tanh u ^ 2) * c) ^ 2)⁻¹ ≤ (1 - θ ^ 2)⁻¹ :=
        inv_anti₀ hden_pos hden_ge
      have hnum_le : |-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c| ≤ 2 := by
        have ht1 : |Real.tanh u| ≤ 1 :=
          (abs_lt.mpr ⟨Real.neg_one_lt_tanh u, Real.tanh_lt_one u⟩).le
        have ht2 : |1 - Real.tanh u ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (one_sub_tanh_sq_pos' u).le]
          exact one_sub_tanh_sq_le_one u
        have hc1 : |c| ≤ 1 := hc_bd.trans hθ_lt.le
        calc |-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c|
            = 2 * |Real.tanh u| * |1 - Real.tanh u ^ 2| * |c| := by
                rw [abs_mul, abs_mul, abs_mul]
                norm_num
          _ ≤ 2 * 1 * 1 * 1 := by gcongr
          _ = 2 := by norm_num
      rw [abs_of_pos hden_u_pos]
      calc (1 - ((1 - Real.tanh u ^ 2) * c) ^ 2)⁻¹ *
            |-2 * Real.tanh u * (1 - Real.tanh u ^ 2) * c|
          ≤ (1 - θ ^ 2)⁻¹ * 2 := mul_le_mul hinv_le hnum_le (abs_nonneg _) (by positivity)
        _ = L_ψ := by dsimp [L_ψ]; ring
    have hmvt : ‖g (s₁ i) - g (s₁' i)‖ ≤ L_ψ * ‖s₁ i - s₁' i‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hg_deriv u).hasDerivWithinAt) (fun u _ ↦ hg_bd u) trivial trivial
    have hg_s1 : g (s₁ i) = bmdvoPsi yMin yMax dyMax f s₁ φ i := by
      simp [g, bmdvoPsi_apply, bmdvoPsiArg_apply, c, div_eq_mul_inv, mul_assoc, mul_comm,
        mul_left_comm]
    have hg_s1' : g (s₁' i) = bmdvoPsi yMin yMax dyMax f s₁' φ i := by
      simp [g, bmdvoPsi_apply, bmdvoPsiArg_apply, c, div_eq_mul_inv, mul_assoc, mul_comm,
        mul_left_comm]
    simpa only [Real.norm_eq_abs, hg_s1, hg_s1'] using hmvt
  refine le_of_sq_le_sq ?_ (mul_nonneg hL_nn (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hsq : |bmdvoPsi yMin yMax dyMax f s₁ φ i - bmdvoPsi yMin yMax dyMax f s₁' φ i| ^ 2 ≤
      (L_ψ * |s₁ i - s₁' i|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  exact hsq

end PsiWellPosedness

end Papers.arxiv_2204_07766

end
