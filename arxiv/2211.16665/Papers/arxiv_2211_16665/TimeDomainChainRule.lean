/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengliang Yang, "3D fictitious wave domain
   CSEM inversion by adjoint source estimation", arXiv:2211.16665,
   https://arxiv.org/abs/2211.16665, DOI: https://doi.org/10.1016/j.cageo.2023.105441. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16665.TimeDomainSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A Saddle-Point Chain-Rule Sensitivity and Witness

This module completes the formalization of Appendix A (`\label{sec:appendix}`, lines 651–679 of
`CSEM_inversion.tex`) of Pengliang Yang's *3D fictitious wave
domain CSEM inversion by adjoint source estimation* (`arXiv:2211.16665`) on a bounded 3D box
$X = [a, b] \subset \mathbb{R}^3$ and fictitious time interval $[0, T_{\max}]$:

* Square-root form of `\label{eq:appadj2}` (`hasDerivAt_timeDomainLagrangian_H'_iff_sqrt`).
* Directional derivative of $\mathcal{L}$ with respect to the fictitious permittivity tensor
  $\epsilon$ (line 674): `hasDerivAt_timeDomainLagrangian_eps`.
* Chain-rule sensitivity with respect to the $(i, j)$ entry of the conductivity tensor
  $\sigma = 2\omega_0 \epsilon$ (`\label{eq:chainrule}`, lines 676–679):
  `hasDerivAt_timeDomainLagrangian_sigmaEntry`.
* Saddle-point envelope theorem along forward state solution curves (`\label{eq:chainrule}`, lines
  672–679) is formalized in `Papers.arxiv_2211_16665.TimeDomainEnvelope` (`timeDomainDataMisfit`,
  `timeDomainDataMisfit_eq_timeDomainLagrangian_of_stateEqs`, `hasDerivAt_timeDomainDataMisfit_eps`,
  `hasDerivAt_timeDomainDataMisfit_sigmaEntry`).
* Non-vacuous 3D space-frequency-time saddle-point witness satisfying all eight stationarity
  equations simultaneously (including initial forward and terminal adjoint conditions) with nonzero
  $(1, 0)$ conductivity sensitivity: `exists_nontrivial_timeDomainLagrangian_witness`.
* Source erratum witness for the index swap $\underline{E}'_j \partial_t E'_i$ vs.
  $\underline{E}'_i \partial_t E'_j$ in `\label{eq:chainrule}` (line 678):
  `erratum_chainrule_index_swap`.

## Main declarations

* `hasDerivAt_timeDomainLagrangian_H'_iff_sqrt`.
* `hasDerivAt_timeDomainLagrangian_eps`, `hasDerivAt_timeDomainLagrangian_sigmaEntry`.
* `exists_nontrivial_timeDomainLagrangian_witness`, `erratum_chainrule_index_swap`.

## Source correspondence

Corresponds to `CSEM_inversion.tex` (`arXiv:2211.16665`):
* Square-root adjoint Faraday equation `\label{eq:appadj2}` (lines 651–653):
  `hasDerivAt_timeDomainLagrangian_H'_iff_sqrt`.
* Permittivity sensitivity (line 674): `hasDerivAt_timeDomainLagrangian_eps`.
* Conductivity chain rule `\label{eq:chainrule}` (lines 676–679):
  `hasDerivAt_timeDomainLagrangian_sigmaEntry`, `exists_nontrivial_timeDomainLagrangian_witness`,
  `erratum_chainrule_index_swap`.

## Formalization notes

* Line 678 (`\label{eq:chainrule}`) swaps conductivity indices $i$ and $j$, writing
  $-\sum_s \frac{1}{2\omega_0}\int_0^{T_{\max}} \mathrm{d}t'\, \underline{E}'_j \cdot
  \partial_t E'_i$ rather than $-\sum_s \frac{1}{2\omega_0}\int_0^{T_{\max}} \mathrm{d}t'\,
  \underline{E}'_i \cdot \partial_t E'_j$ for the $(i, j)$ perturbation of $\sigma$
  (`hasDerivAt_timeDomainLagrangian_sigmaEntry`, `erratum_chainrule_index_swap`).
-/

public section

namespace Papers.arxiv_2211_16665

open Electromagnetism MeasureTheory Matrix Set Filter Topology
open scoped Matrix ComplexConjugate

/-! ### Private Continuity and Matrix-Entry Helpers -/

section Helpers

private lemma hasDerivAt_affine_zero_cr (c m : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ c + τ * m) m 0 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ * m) m 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const m
  convert (hasDerivAt_const (0 : ℝ) c).fun_add h1 using 1
  simp

private lemma continuousOn_finset_sum_cr {X β ι : Type*} [TopologicalSpace X]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → X → β}
    {K : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s' ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.fun_add h2 using 1
    ext x
    rw [Finset.sum_insert ha]

private lemma continuousOn_dotProductR_cr {X : Type*} [TopologicalSpace X] {u v : X → Vec3R}
    {s : Set X} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s := by
  simp only [dotProduct]
  exact continuousOn_finset_sum_cr Finset.univ fun i _ ↦
    ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply i).comp_continuousOn hv)

private lemma continuousOn_mat3R_mulVec_cr {X : Type*} [TopologicalSpace X]
    {A : X → Mat3R} {v : X → Vec3R} {s : Set X}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ A x *ᵥ v x) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finset_sum_cr Finset.univ fun j _ ↦ ?_
  have hAij : ContinuousOn (fun x ↦ A x i j) s :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)
  exact hAij.mul ((continuous_apply j).comp_continuousOn hv)

private lemma dotProduct_single_mulVec_one (u v : Vec3R) (i j : Fin 3) :
    u ⬝ᵥ ((Matrix.single i j (1 : ℝ)) *ᵥ v) = u i * v j := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hk
    have h0 : ∑ l : Fin 3, (if i = k ∧ j = l then v l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [hk.symm]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma deriv_vec_t_zero (t : ℝ) :
    deriv (fun s : ℝ ↦ (![s, 0, 0] : Vec3R)) t = ![1, 0, 0] := by
  have heq : (fun s : ℝ ↦ (![s, 0, 0] : Vec3R)) = fun s ↦ s • (![1, 0, 0] : Vec3R) := by
    ext s i; fin_cases i <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (![1, 0, 0] : Vec3R)).deriv

end Helpers

/-! ### Saddle-Point Permittivity and Conductivity Sensitivities -/

section ChainRuleSensitivities

/-- **Square-root form of `\label{eq:appadj2}`** (line 653): for $\omega_k, \omega_0 > 0$,
stationarity of $\mathcal{L}$ with respect to $H'(s_0)$ under $\underline{H}'(\cdot, T_{\max}) = 0$
is equivalent to
$-\mu \partial_t \underline{H}' + \nabla \times \underline{E}' = \Re \sum_k
\sqrt{-\frac{2\omega_0}{\mathrm{i}\omega_k}} \overline{\lambda_2} e^{-\sqrt{\omega_k\omega_0} t'}
e^{\mathrm{i}\sqrt{\omega_k\omega_0} t'}$. -/
theorem hasDerivAt_timeDomainLagrangian_H'_iff_sqrt {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    [DecidableEq Src] {N_ω : ℕ}
    (a b : Vec3R) (hopen : ∀ i : Fin 3, a i < b i)
    (T_max ω₀ : ℝ) (hT : 0 < T_max) (hω₀ : 0 < ω₀) (ω : Fin N_ω → ℝ)
    (hω : ∀ k : Fin N_ω, 0 < ω k)
    (ε μ : Vec3R → Mat3R) (hμ_cont : ContinuousOn μ (Set.Icc a b))
    (hμ_symm : ∀ x ∈ Set.Icc a b, (μ x).IsSymm)
    (χ : Rec → Vec3R → ℝ)
    (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (s₀ : Src)
    (hH_cont : ∀ k : Fin N_ω, ContinuousOn (H s₀ k) (Set.Icc a b))
    (hlambda₂_cont : ∀ k : Fin N_ω, ContinuousOn (lambda₂ s₀ k) (Set.Icc a b))
    (hH' : IsBoxTimeC1 a b T_max (H' s₀))
    (hEadj' : IsBoxTimeC1 a b T_max (E_adj' s₀))
    (hHadj' : IsBoxTimeC1 a b T_max (H_adj' s₀))
    (hHadj'_T : ∀ x ∈ Set.Icc a b, H_adj' s₀ x T_max = 0)
    (hR1_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' s₀ y p.2) p.1 +
        μ p.1 *ᵥ deriv (H' s₀ p.1) p.2 - M' s₀ p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max))
    (hR2_cont : ContinuousOn
      (fun p : Vec3R × ℝ ↦ -(ε p.1 *ᵥ deriv (E' s₀ p.1) p.2 + J' s₀ p.1 p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    (∀ δ : Vec3R → ℝ → Vec3R, IsBoxTimeC1 a b T_max δ →
      (∀ t ∈ Set.Icc (0 : ℝ) T_max, ∀ i : Fin 3, ∀ x ∈ Set.Icc a b,
        (x i = a i ∨ x i = b i) → δ x t = 0) →
      (∀ x ∈ Set.Icc a b, δ x 0 = 0) →
      HasDerivAt (fun τ : ℝ ↦
        timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂ E_obs H_obs J' M' E H E'
          (fun s x t ↦ if s = s₀ then H' s x t + τ • δ x t else H' s x t)
          lambda₁ lambda₂ E_adj' H_adj') 0 0) ↔
    (∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      -(μ x *ᵥ deriv (H_adj' s₀ x) t) + curl3DR (fun y ↦ E_adj' s₀ y t) x =
        ∑ k : Fin N_ω, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s₀ k x i) *
          (Complex.sqrt (-(2 * (ω₀ : ℂ)) / (Complex.I * (ω k : ℂ))) *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))) := by
  simpa only [fun k ↦
    sqrt_neg_two_omega0_div_I_omega_eq_inv_mittetMagneticScale (hω k) hω₀] using
    hasDerivAt_timeDomainLagrangian_H'_iff a b hopen T_max ω₀ hT ω ε μ hμ_cont hμ_symm χ W₁ W₂
      E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' s₀ hH_cont hlambda₂_cont hH'
      hEadj' hHadj' hHadj'_T hR1_cont hR2_cont

/-- **Appendix A permittivity sensitivity (line 674)**: the directional derivative of the
space-frequency-time Lagrangian $\mathcal{L}$ with respect to a perturbation
$\epsilon \mapsto \epsilon + \tau\,\delta\epsilon$ of the fictitious permittivity tensor is
$-\sum_s \int_0^{T_{\max}} \mathrm{d}t'\int_X \mathrm{d}\mathbf{x}\,
\underline{E}'(\mathbf{x}, t'; \mathbf{x}_s) \cdot (\delta\epsilon(\mathbf{x})\,\partial_t
E'(\mathbf{x}, t'; \mathbf{x}_s))$. -/
theorem hasDerivAt_timeDomainLagrangian_eps {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    {N_ω : ℕ} (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (ε μ δε : Vec3R → Mat3R) (hε_cont : ContinuousOn ε (Set.Icc a b))
    (hδε_cont : ContinuousOn δε (Set.Icc a b))
    (χ : Rec → Vec3R → ℝ) (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (hE' : ∀ s : Src, IsBoxTimeC1 a b T_max (E' s))
    (hH' : ∀ s : Src, IsBoxTimeC1 a b T_max (H' s))
    (hEadj' : ∀ s : Src, IsBoxTimeC1 a b T_max (E_adj' s))
    (hJ'_cont : ∀ s : Src, ContinuousOn (fun p : Vec3R × ℝ ↦ J' s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    HasDerivAt (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω (fun x ↦ ε x + τ • δε x) μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj')
      (-∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) 0 := by
  let K : Set (Vec3R × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let L₀ := timeDomainLagrangian a b T_max ω₀ ω ε μ χ W₁ W₂
    E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj'
  let M_eps := -∑ s : Src, ∫ p in K,
    E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)
  have hε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ ε p.1) K :=
    hε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hδε_prod : ContinuousOn (fun p : Vec3R × ℝ ↦ δε p.1) K :=
    hδε_cont.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hL : ∀ τ : ℝ,
      timeDomainLagrangian a b T_max ω₀ ω (fun x ↦ ε x + τ • δε x) μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' =
      L₀ + τ * M_eps := by
    intro τ
    dsimp [L₀, M_eps]
    rw [timeDomainLagrangian_def, timeDomainLagrangian_def]
    have hterm : ∀ s : Src,
        (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - (ε p.1 + τ • δε p.1) *ᵥ deriv (E' s p.1) p.2 -
            J' s p.1 p.2)) =
        (∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) -
        τ * ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2) := by
      intro s
      have hint1 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2))
          K :=
        (continuousOn_dotProductR_cr (hEadj' s).1
          (((hH' s).2.2.1.fun_sub (continuousOn_mat3R_mulVec_cr hε_prod (hE' s).2.2.2.2)).fun_sub
            (hJ'_cont s))).integrableOn_compact hcomp
      have hint2 : IntegrableOn
          (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) K :=
        (continuousOn_dotProductR_cr (hEadj' s).1
          (continuousOn_mat3R_mulVec_cr hδε_prod (hE' s).2.2.2.2)).integrableOn_compact hcomp
      have hpt : (fun p : Vec3R × ℝ ↦ E_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s y p.2) p.1 -
              (ε p.1 + τ • δε p.1) *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) =
          fun p ↦ (E_adj' s p.1 p.2 ⬝ᵥ
            (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 - J' s p.1 p.2)) -
            τ * (E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) := by
        ext p
        rw [Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rw [hpt, integral_sub hint1 (hint2.const_mul τ), integral_const_mul]
    have hsum :
        (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - (ε p.1 + τ • δε p.1) *ᵥ deriv (E' s p.1) p.2 -
            J' s p.1 p.2)) =
        (∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ
          (curl3DR (fun y ↦ H' s y p.2) p.1 - ε p.1 *ᵥ deriv (E' s p.1) p.2 -
            J' s p.1 p.2)) -
        τ * ∑ s : Src, ∫ p in K, E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ hterm s
    change (_ + ∑ s : Src, ∫ p in K, _) = (_ + ∑ s : Src, ∫ p in K, _) + τ * M_eps
    rw [hsum]
    dsimp [M_eps]
    ring
  have hL' : (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω (fun x ↦ ε x + τ • δε x) μ χ W₁ W₂
        E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj') =
      fun τ : ℝ ↦ L₀ + τ * M_eps := funext hL
  rw [hL']
  exact hasDerivAt_affine_zero_cr L₀ M_eps

/-- **Repaired chain-rule sensitivity `\label{eq:chainrule}`** (lines 676–679): substituting
$\epsilon = \frac{1}{2\omega_0}\sigma$ (`fictitiousPermittivity ω₀ σ`) and perturbing the
$(i, j)$ entry of $\sigma$ by $\tau\, w(\mathbf{x})\, e_i e_j^{\mathrm{T}}$ gives
$\frac{\partial\mathcal{L}}{\partial\sigma_{ij}} = -\frac{1}{2\omega_0}\sum_s
\int_0^{T_{\max}} \mathrm{d}t'\int_X \mathrm{d}\mathbf{x}\,
w(\mathbf{x})\,\underline{E}'_i(\mathbf{x}, t'; \mathbf{x}_s)\,
\partial_t E'_j(\mathbf{x}, t'; \mathbf{x}_s)$. -/
theorem hasDerivAt_timeDomainLagrangian_sigmaEntry {Src Rec : Type*} [Fintype Src] [Fintype Rec]
    {N_ω : ℕ} (a b : Vec3R) (T_max ω₀ : ℝ) (ω : Fin N_ω → ℝ)
    (σ μ : Vec3R → Mat3R) (hσ_cont : ContinuousOn σ (Set.Icc a b))
    (w : Vec3R → ℝ) (hw_cont : ContinuousOn w (Set.Icc a b))
    (i j : Fin 3)
    (χ : Rec → Vec3R → ℝ) (W₁ W₂ : Fin N_ω → Rec → Mat3C)
    (E_obs H_obs : Src → Fin N_ω → Rec → Vec3C)
    (J' M' : Src → Vec3R → ℝ → Vec3R)
    (E H : Src → Fin N_ω → Vec3R → Vec3C)
    (E' H' : Src → Vec3R → ℝ → Vec3R)
    (lambda₁ lambda₂ : Src → Fin N_ω → Vec3R → Vec3C)
    (E_adj' H_adj' : Src → Vec3R → ℝ → Vec3R)
    (hE' : ∀ s : Src, IsBoxTimeC1 a b T_max (E' s))
    (hH' : ∀ s : Src, IsBoxTimeC1 a b T_max (H' s))
    (hEadj' : ∀ s : Src, IsBoxTimeC1 a b T_max (E_adj' s))
    (hJ'_cont : ∀ s : Src, ContinuousOn (fun p : Vec3R × ℝ ↦ J' s p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max)) :
    HasDerivAt (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω
        (fictitiousPermittivity ω₀ (fun x ↦ σ x + τ • (w x • Matrix.single i j 1)))
        μ χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj')
      (-(2 * ω₀)⁻¹ * ∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 * (E_adj' s p.1 p.2 i * deriv (E' s p.1) p.2 j)) 0 := by
  let δε : Vec3R → Mat3R := fun x ↦ ((2 * ω₀)⁻¹ * w x) • Matrix.single i j 1
  have hε_eq : fictitiousPermittivity ω₀ σ = fun x ↦ (2 * ω₀)⁻¹ • σ x :=
    funext fun x ↦ fictitiousPermittivity_def ω₀ σ x
  have hε_cont : ContinuousOn (fictitiousPermittivity ω₀ σ) (Set.Icc a b) := by
    rw [hε_eq]
    exact (continuousOn_const (c := (2 * ω₀)⁻¹)).smul hσ_cont
  have hδε_cont : ContinuousOn δε (Set.Icc a b) :=
    (continuousOn_const.mul hw_cont).smul continuousOn_const
  have hpert : ∀ τ : ℝ,
      fictitiousPermittivity ω₀ (fun x ↦ σ x + τ • (w x • Matrix.single i j 1)) =
        fun x ↦ fictitiousPermittivity ω₀ σ x + τ • δε x := by
    intro τ
    ext x r c
    simp only [fictitiousPermittivity_def, δε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hd := hasDerivAt_timeDomainLagrangian_eps a b T_max ω₀ ω
    (fictitiousPermittivity ω₀ σ) μ δε hε_cont hδε_cont
    χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj'
    hE' hH' hEadj' hJ'_cont
  have hval :
      (-∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) =
      -(2 * ω₀)⁻¹ * ∑ s : Src, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
        w p.1 * (E_adj' s p.1 p.2 i * deriv (E' s p.1) p.2 j) := by
    have hpt : ∀ s : Src,
        (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) =
        (2 * ω₀)⁻¹ * ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          w p.1 * (E_adj' s p.1 p.2 i * deriv (E' s p.1) p.2 j) := by
      intro s
      have hfun : (fun p : Vec3R × ℝ ↦
            E_adj' s p.1 p.2 ⬝ᵥ (δε p.1 *ᵥ deriv (E' s p.1) p.2)) =
          fun p ↦ (2 * ω₀)⁻¹ * (w p.1 * (E_adj' s p.1 p.2 i * deriv (E' s p.1) p.2 j)) := by
        ext p
        dsimp [δε]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          dotProduct_single_mulVec_one, mul_assoc]
      rw [hfun, integral_const_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    ring
  simpa only [hpert, hval] using hd

end ChainRuleSensitivities

/-! ### Non-Vacuous Saddle-Point Witness and Source Erratum Witness -/

section SaddlePointWitnesses

/-- **Non-vacuous saddle-point witness for Appendix A**: on $X = [0, 1]^3$, $T_{\max} = \pi$,
$\omega_0 = \omega_1 = 1$, $\sigma = \mu = I_3$, $\epsilon = \frac{1}{2} I_3$, with nonzero linear
time-domain forward field $E'(\mathbf{x}, t) = (t, 0, 0)$ (satisfying $E'(0) = 0$) and nonzero
time-domain adjoint field
$\underline{E}'(\mathbf{x}, t) = (0, e^{-t}(\sin t - \cos t) - e^{-\pi}, 0)$ (satisfying
$\underline{E}'(T_{\max}) = 0$), all eight variational stationarity equations of $\mathcal{L}$
(lines 639–654) hold simultaneously, and the $(1, 0)$ conductivity sensitivity equals
$\frac{\pi e^{-\pi}}{2} \ne 0$. -/
theorem exists_nontrivial_timeDomainLagrangian_witness :
    let a : Vec3R := 0
    let b : Vec3R := 1
    let T_max : ℝ := Real.pi
    let ω₀ : ℝ := 1
    let ω : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Vec3R → Mat3R := fun _ ↦ 1
    let μ : Vec3R → Mat3R := fun _ ↦ 1
    let χ : Unit → Vec3R → ℝ := fun _ _ ↦ 1
    let W₁ : Fin 1 → Unit → Mat3C := fun _ _ ↦ 1
    let W₂ : Fin 1 → Unit → Mat3C := fun _ _ ↦ 1
    let E' : Unit → Vec3R → ℝ → Vec3R := fun _ _ t ↦ ![t, 0, 0]
    let H' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ 0
    let J' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ ![-(1 / 2 : ℝ), 0, 0]
    let M' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ 0
    let E : Unit → Fin 1 → Vec3R → Vec3C := fun s k x ↦
      fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' s x t))
    let H : Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ ↦ 0
    let E_obs : Unit → Fin 1 → Unit → Vec3C := fun s k r ↦
      spatialSensorOp a b χ (E s k) r + ![(0 : ℂ), 1, 0]
    let H_obs : Unit → Fin 1 → Unit → Vec3C := fun _ _ _ ↦ 0
    let lambda₁ : Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ ↦ ![(0 : ℂ), 1, 0]
    let lambda₂ : Unit → Fin 1 → Vec3R → Vec3C := fun _ _ _ ↦ 0
    let φ_adj : ℝ → ℝ := fun t ↦ Real.exp (-t) * (Real.sin t - Real.cos t) - Real.exp (-Real.pi)
    let E_adj' : Unit → Vec3R → ℝ → Vec3R := fun _ _ t ↦ ![0, φ_adj t, 0]
    let H_adj' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ 0
    let ε := fictitiousPermittivity ω₀ σ
    -- Non-degeneracy, zero initial forward condition, and zero terminal adjoint condition
    (∃ x ∈ Set.Icc a b, ∃ t ∈ Set.Icc (0 : ℝ) T_max, E' () x t ≠ 0 ∧ E_adj' () x t ≠ 0) ∧
    (∀ s, ∀ x ∈ Set.Icc a b, E' s x 0 = 0 ∧ H' s x 0 = 0) ∧
    (∀ s, ∀ x ∈ Set.Icc a b, E_adj' s x T_max = 0 ∧ H_adj' s x T_max = 0) ∧
    -- Forward DTFT & Maxwell state equations (line 639)
    (∀ s k, ∀ x ∈ Set.Icc a b,
      E s k x = fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (E' s x t)) ∧
      H s k x = (mittetMagneticScale (ω k) ω₀)⁻¹ •
        fictitiousWaveDTFT T_max ω₀ (ω k) (fun t ↦ realToComplexVec (H' s x t))) ∧
    (∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ E' s y t) x + μ x *ᵥ deriv (H' s x) t = M' s x t ∧
      curl3DR (fun y ↦ H' s y t) x - ε x *ᵥ deriv (E' s x) t = J' s x t) ∧
    -- Frequency-domain adjoint residuals \label{eq:lambda1}, \label{eq:lambda2}
    (∀ s k, ∀ x ∈ Set.Icc a b,
      lambda₁ s k x = electricAdjointResidual a b χ (W₁ k) (E_obs s k) (E s k) x ∧
      lambda₂ s k x = magneticAdjointResidual a b χ (W₂ k) (H_obs s k) (H s k) x) ∧
    -- Time-domain adjoint Maxwell equations \label{eq:appadj1}, \label{eq:appadj2}
    (∀ s, ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) T_max,
      curl3DR (fun y ↦ H_adj' s y t) x + ε x *ᵥ deriv (E_adj' s x) t =
        ∑ k : Fin 1, (fun i : Fin 3 ↦ Complex.re (star (lambda₁ s k x i) *
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))) ∧
      -(μ x *ᵥ deriv (H_adj' s x) t) + curl3DR (fun y ↦ E_adj' s y t) x =
        ∑ k : Fin 1, (fun i : Fin 3 ↦ Complex.re (star (lambda₂ s k x i) *
          ((mittetMagneticScale (ω k) ω₀)⁻¹ *
            Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)))))) ∧
    -- Positive (1, 0) conductivity sensitivity
    (0 < Real.pi * Real.exp (-Real.pi) / 2 ∧
    HasDerivAt (fun τ : ℝ ↦
      timeDomainLagrangian a b T_max ω₀ ω
        (fictitiousPermittivity ω₀ (fun x ↦ σ x + τ • ((1 : ℝ) • Matrix.single 1 0 1)))
        μ χ W₁ W₂ E_obs H_obs J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj')
      (Real.pi * Real.exp (-Real.pi) / 2) 0) := by
  intro a b T_max ω₀ ω σ μ χ W₁ W₂ E' H' J' M' E H E_obs H_obs
    lambda₁ lambda₂ φ_adj E_adj' H_adj' ε
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ_adj (2 * Real.exp (-t) * Real.cos t) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp)
    have htrig : HasDerivAt (fun s : ℝ ↦ Real.sin s - Real.cos s)
        (Real.cos t + Real.sin t) t := by
      simpa [sub_neg_eq_add] using (Real.hasDerivAt_sin t).fun_sub (Real.hasDerivAt_cos t)
    have hprod := (hexp.mul htrig).sub_const (Real.exp (-Real.pi))
    convert hprod using 1
    ring
  have hE'_eq : ∀ s x, E' s x = fun t : ℝ ↦ t • (![1, 0, 0] : Vec3R) := fun s x ↦ by
    ext t i; fin_cases i <;> simp [E']
  have hEadj'_eq : ∀ s x, E_adj' s x = fun t : ℝ ↦ φ_adj t • (![0, 1, 0] : Vec3R) :=
    fun s x ↦ by ext t i; fin_cases i <;> simp [E_adj']
  have hE'_C1 : ∀ s : Unit, IsBoxTimeC1 a b T_max (E' s) := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact continuous_snd.continuousOn
      · exact continuousOn_const
      · exact continuousOn_const
    · intro t _ x _; exact differentiableAt_const _
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E' () y p.2) p.1) = 0 := by
        ext p i; exact congr_fun (curl3DR_const ![p.2, 0, 0] p.1) i
      rw [hcurl]; exact continuousOn_const
    · intro x _ t _
      rw [hE'_eq () x]
      exact differentiableAt_id.smul_const _
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (E' () p.1) p.2) = fun _ ↦ ![1, 0, 0] := by
        ext p; exact congr_fun (deriv_vec_t_zero p.2) _
      rw [hder]; exact continuousOn_const
  have hH'_C1 : ∀ s : Unit, IsBoxTimeC1 a b T_max (H' s) := by
    intro _
    refine ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const _, ?_,
      fun _ _ _ _ ↦ differentiableAt_const _, ?_⟩
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ H' () y p.2) p.1) = 0 := by
        ext p i; exact congr_fun (curl3DR_const 0 p.1) i
      rw [hcurl]; exact continuousOn_const
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (H' () p.1) p.2) = 0 := by
        ext p; simp [H']
      rw [hder]; exact continuousOn_const
  have hEadj'_C1 : ∀ s : Unit, IsBoxTimeC1 a b T_max (E_adj' s) := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact continuousOn_const
      · exact (((Real.continuous_exp.comp continuous_neg).mul
          (Real.continuous_sin.sub Real.continuous_cos)).sub
          continuous_const).comp continuous_snd |>.continuousOn
      · exact continuousOn_const
    · intro t _ x _; exact differentiableAt_const _
    · have hcurl : (fun p : Vec3R × ℝ ↦ curl3DR (fun y ↦ E_adj' () y p.2) p.1) = 0 := by
        ext p i; exact congr_fun (curl3DR_const ![0, φ_adj p.2, 0] p.1) i
      rw [hcurl]; exact continuousOn_const
    · intro x _ t _
      rw [hEadj'_eq () x]
      exact (hφ_deriv t).differentiableAt.smul_const _
    · have hder : (fun p : Vec3R × ℝ ↦ deriv (E_adj' () p.1) p.2) =
          fun p ↦ ![0, 2 * Real.exp (-p.2) * Real.cos p.2, 0] := by
        ext p i
        rw [hEadj'_eq () p.1, ((hφ_deriv p.2).smul_const (![0, 1, 0] : Vec3R)).deriv]
        fin_cases i <;> simp
      rw [hder]
      refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact continuousOn_const
      · exact ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
          Real.continuous_cos).comp continuous_snd |>.continuousOn
      · exact continuousOn_const
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, Set.right_mem_Icc.mpr (fun _ ↦ zero_le_one), Real.pi / 2,
      ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
    · intro h0
      have h00 := congr_fun h0 0
      simp only [E', Pi.zero_apply, Matrix.cons_val_zero] at h00
      exact Real.pi_ne_zero (by linarith)
    · intro h0
      have h1 := congr_fun h0 1
      dsimp [E_adj', φ_adj] at h1
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two, sub_zero, mul_one, sub_eq_zero] at h1
      have hlt : Real.exp (-Real.pi) < Real.exp (-(Real.pi / 2)) :=
        Real.exp_lt_exp.mpr (by linarith [Real.pi_pos])
      exact hlt.ne' h1
  · intro s x _; simp [E', H']
  · intro s x _
    refine ⟨?_, rfl⟩
    ext i; fin_cases i <;> simp [E_adj', φ_adj, T_max, Real.sin_pi, Real.cos_pi]
  · intro s k x _
    refine ⟨rfl, ?_⟩
    have hdtft0 : fictitiousWaveDTFT T_max ω₀ (ω k)
        (fun t : ℝ ↦ realToComplexVec (H' s x t)) = 0 := by
      have hfun : (fun t : ℝ ↦
          Complex.exp (Complex.I * fictitiousFrequency (ω k) ω₀ * (t : ℂ)) •
            realToComplexVec (H' s x t)) = fun _ ↦ 0 := by
        ext t i; simp [H']
      rw [fictitiousWaveDTFT_def, hfun, intervalIntegral.integral_zero]
    rw [hdtft0, smul_zero]
  · intro s x _ t _
    refine ⟨?_, ?_⟩
    · have hder0 : deriv (H' s x) t = 0 := by
        change deriv (fun _ : ℝ ↦ (0 : Vec3R)) t = 0; simp
      rw [curl3DR_const, hder0, Matrix.mulVec_zero, add_zero]
    · rw [curl3DR_const, deriv_vec_t_zero]
      ext i; fin_cases i <;>
        simp [ε, fictitiousPermittivity_def, σ, J', ω₀, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
  · intro s k x _
    refine ⟨?_, ?_⟩
    · rw [electricAdjointResidual_def, spatialSensorOpAdjoint_def]
      ext i
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        χ, one_smul, W₁, Matrix.conjTranspose_one, Matrix.one_mulVec, E_obs,
        add_sub_cancel_left, lambda₁]
    · rw [magneticAdjointResidual_def, spatialSensorOpAdjoint_def]
      have hsop0 : spatialSensorOp a b χ (H s k) () = 0 := by
        have hfun : (fun y ↦ χ () y • H s k y) = fun _ ↦ 0 := by ext y i; simp [H]
        rw [spatialSensorOp_def, hfun, integral_zero]
      ext i; simp [H_obs, hsop0, W₂, χ, lambda₂]
  · intro s x _ t _
    refine ⟨?_, ?_⟩
    · have hder_eadj : deriv (E_adj' s x) t = ![0, 2 * Real.exp (-t) * Real.cos t, 0] := by
        rw [hEadj'_eq s x, ((hφ_deriv t).smul_const (![0, 1, 0] : Vec3R)).deriv]
        ext i; fin_cases i <;> simp
      have hff : Complex.I * fictitiousFrequency (ω 0) ω₀ * (t : ℂ) =
          ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
        simp only [fictitiousFrequency_def, ω, ω₀, mul_one, Real.sqrt_one, Complex.ofReal_one]
        calc Complex.I * (1 + Complex.I) * (t : ℂ)
            = (Complex.I + Complex.I * Complex.I) * (t : ℂ) := by ring
          _ = (Complex.I - 1) * (t : ℂ) := by rw [Complex.I_mul_I]; ring
          _ = ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hexp_re : Complex.re (Complex.exp (Complex.I * fictitiousFrequency 1 1 * (t : ℂ))) =
          Real.exp (-t) * Real.cos t := by
        have hff1 : Complex.I * fictitiousFrequency 1 1 * (t : ℂ) =
            ((-t : ℝ) : ℂ) + ((t : ℝ) : ℂ) * Complex.I := by
          simpa [ω, ω₀] using hff
        rw [hff1, Complex.exp_add, Complex.exp_ofReal_mul_I, Complex.mul_re,
          ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [curl3DR_const, hder_eadj, zero_add]
      ext i
      fin_cases i
      · simp [ε, fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          lambda₁]
      · rw [Fin.sum_univ_one]
        simp only [ε, fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, lambda₁,
          Fin.isValue]
        norm_num
        rw [hexp_re]
        ring
      · simp [ε, fictitiousPermittivity_def, σ, ω₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          lambda₁]
    · have hder0 : deriv (H_adj' s x) t = 0 := by
        change deriv (fun _ : ℝ ↦ (0 : Vec3R)) t = 0; simp
      rw [hder0, Matrix.mulVec_zero, neg_zero, zero_add, curl3DR_const]
      ext i; simp [lambda₂]
  · refine ⟨by positivity, ?_⟩
    have hd := hasDerivAt_timeDomainLagrangian_sigmaEntry a b T_max ω₀ ω σ μ
      continuousOn_const (fun _ ↦ (1 : ℝ)) continuousOn_const 1 0 χ W₁ W₂ E_obs H_obs
      J' M' E H E' H' lambda₁ lambda₂ E_adj' H_adj' hE'_C1 hH'_C1 hEadj'_C1
      (fun _ ↦ continuousOn_const)
    have hvol_x : (volume (Set.Icc a b)).toReal = 1 := by
      rw [Real.volume_Icc_pi]; simp [a, b]
    have hanti : ∫ t in (0 : ℝ)..Real.pi, φ_adj t = -Real.pi * Real.exp (-Real.pi) := by
      let F : ℝ → ℝ := fun t ↦ -Real.exp (-t) * Real.sin t - t * Real.exp (-Real.pi)
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (φ_adj t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg.exp).fun_neg
        have h3 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-Real.pi)) (Real.exp (-Real.pi)) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.exp (-Real.pi))
        have h2 := (h1.fun_mul (Real.hasDerivAt_sin t)).fun_sub h3
        convert h2 using 1
        dsimp [φ_adj]
        ring
      have hint_φ : IntervalIntegrable φ_adj volume 0 Real.pi := by
        have hc : Continuous φ_adj :=
          ((Real.continuous_exp.comp continuous_neg).mul
            (Real.continuous_sin.sub Real.continuous_cos)).sub continuous_const
        exact hc.intervalIntegrable 0 Real.pi
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_φ]
      dsimp [F]
      simp [Real.sin_pi]
    have hval :
        (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
          (1 : ℝ) * (E_adj' s p.1 p.2 1 * deriv (E' s p.1) p.2 0)) =
        Real.pi * Real.exp (-Real.pi) / 2 := by
      have hfun : (fun p : Vec3R × ℝ ↦
            (1 : ℝ) * (E_adj' () p.1 p.2 1 * deriv (E' () p.1) p.2 0)) =
          fun p ↦ φ_adj p.2 := by
        ext p; rw [deriv_vec_t_zero]; simp [E_adj']
      have hint_prod : IntegrableOn (fun p : Vec3R × ℝ ↦ φ_adj p.2)
          (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have hc : Continuous (fun p : Vec3R × ℝ ↦ φ_adj p.2) :=
          (((Real.continuous_exp.comp continuous_neg).mul
            (Real.continuous_sin.sub Real.continuous_cos)).sub continuous_const).comp
            continuous_snd
        exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hint_eq : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, φ_adj p.2) =
          -Real.pi * Real.exp (-Real.pi) := by
        rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
        have hconst_int : ∀ x : Vec3R,
            (∫ t in Set.Icc (0 : ℝ) T_max, φ_adj t) = -Real.pi * Real.exp (-Real.pi) := by
          intro _
          rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ T_max)]
          exact hanti
        have hprod_eq : (∫ x in Set.Icc a b, ∫ t in Set.Icc (0 : ℝ) T_max, φ_adj t) =
            ∫ x in Set.Icc a b, (-Real.pi * Real.exp (-Real.pi)) :=
          setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hconst_int x
        rw [hprod_eq, setIntegral_const, smul_eq_mul, Measure.real_def, hvol_x, one_mul]
      rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hfun, hint_eq]
      dsimp [ω₀]
      ring
    rwa [hval] at hd

/-- **Source erratum witness #8 (`\label{eq:chainrule}`, line 678)**: on a 3D saddle-point
configuration with $E'(\mathbf{x}, t) = (t, 0, 0)$ and $\underline{E}'(\mathbf{x}, t) = (0, 1, 0)$
on $[0, 1]^3 \times [0, 1]$, the true $(1, 0)$ conductivity sensitivity
$-\frac{1}{2\omega_0}\sum_s \int_0^{T_{\max}} \mathrm{d}t'\int_X \mathrm{d}\mathbf{x}\,
\underline{E}'_1 \partial_t E'_0$ equals $-1/2$, whereas the paper's index-swapped expression
$-\frac{1}{2\omega_0}\sum_s \int_0^{T_{\max}} \mathrm{d}t'\int_X \mathrm{d}\mathbf{x}\,
\underline{E}'_0 \partial_t E'_1$ equals $0$. -/
theorem erratum_chainrule_index_swap :
    let a : Vec3R := 0
    let b : Vec3R := 1
    let T_max : ℝ := 1
    let ω₀ : ℝ := 1
    let E' : Unit → Vec3R → ℝ → Vec3R := fun _ _ t ↦ ![t, 0, 0]
    let E_adj' : Unit → Vec3R → ℝ → Vec3R := fun _ _ _ ↦ ![0, 1, 0]
    (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 1 * deriv (E' s p.1) p.2 0) ≠
    (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 0 * deriv (E' s p.1) p.2 1) := by
  intro a b T_max ω₀ E' E_adj'
  have hvol : (∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc_pi]
    simp [a, b, T_max]
  have htrue : (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 1 * deriv (E' s p.1) p.2 0) = -(1 / 2 : ℝ) := by
    have hfun : (fun p : Vec3R × ℝ ↦ E_adj' () p.1 p.2 1 * deriv (E' () p.1) p.2 0) =
        fun _ ↦ (1 : ℝ) := by
      ext p; rw [deriv_vec_t_zero]; simp [E_adj']
    rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hfun, hvol]
    dsimp [ω₀]
    norm_num
  have hswap : (-(2 * ω₀)⁻¹ * ∑ s : Unit, ∫ p in Set.Icc a b ×ˢ Set.Icc (0 : ℝ) T_max,
      E_adj' s p.1 p.2 0 * deriv (E' s p.1) p.2 1) = 0 := by
    have hfun : (fun p : Vec3R × ℝ ↦ E_adj' () p.1 p.2 0 * deriv (E' () p.1) p.2 1) = 0 := by
      ext p; simp [E_adj']
    simp [hfun]
  rw [htrue, hswap]
  norm_num

end SaddlePointWitnesses

end Papers.arxiv_2211_16665

