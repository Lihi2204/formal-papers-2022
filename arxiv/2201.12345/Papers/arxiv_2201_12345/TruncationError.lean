/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12345.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Truncation Error Decomposition and Second-Order Consistency Bounds

Discrete consistency equation, seven-term truncation residual decomposition, and uniform $O(\tau^2)$
consistency and Taylor starting-step bounds under locally Lipschitz $\psi_2''$ for Rogava,
Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
The companion module `Papers.arxiv_2201_12345.TruncationCounterexample` proves that both the
$O(\tau^2)$ residual bound and the $O(\tau^2)$ convergence estimate fail on
$\ell^2(\mathbb{N}, \mathbb{R})$ under mere $\psi_2 \in C^2([0, \infty))$.

## Main declarations

* **Discrete consistency and seven-term residual decomposition:**
  `ballEnergyTrajectory`, `ballEnergyTrajectory_def`, `ballEnergyTrajectory_apply_of_mem`,
  `truncationTerm0`..`truncationTerm6`, `truncationTerm0_def`..`truncationTerm6_def`,
  `truncationTerm4_of_mem`, `truncationResidual`, `truncationResidual_def`, `gridPoint_mem_Icc`,
  `isBallDiscreteSolution_grid_of_cauchy`.
* **Second-order truncation residual and starting-step Taylor bounds:**
  `lipschitzOnWith_iteratedDerivWithin_two_of_contDiffOn_three`,
  `exists_norm_truncationResidual_le`,
  `exists_norm_truncationResidual_le_of_contDiffOn_three`,
  `exists_taylorStepOne_error_le`.

## Source correspondence

* Section 6 (`eq1_1`, `eq14`, `rtau_B1`, `eq_R`, `eq26`, `theorem6.1`):
  `truncationTerm0`..`truncationTerm6`, `truncationResidual`,
  `isBallDiscreteSolution_grid_of_cauchy`, `exists_norm_truncationResidual_le`,
  `exists_norm_truncationResidual_le_of_contDiffOn_three`, `exists_taylorStepOne_error_le`.

## Formalization Notes

* **Erratum 4 (`theorem6.1`, `eq_R`, `Th`):** Section 1 assumes only
  $\psi_1, \psi_2, \psi_3 \in C^2([0, \infty))$, whereas `exists_norm_truncationResidual_le`
  establishes `eq_R` once $\psi_2''$ is locally Lipschitz on $[0, \infty)$ (in particular when
  $\psi_2 \in C^3([0, \infty))$); the companion module
  `Papers.arxiv_2201_12345.TruncationCounterexample` proves under standard Lean axioms that
  neither `eq_R` nor `Th` holds without this additional regularity.
* **Erratum 5 (`rtau_B1` line 812 & `r_{5,\tau}` line 820):** Equation `rtau_B1` writes
  $\sum_{j=0}^5 r_{j,\tau}(t_k)$, omitting the damping remainder $r_{6,\tau}(t_k)$ explicitly
  defined on line 816, and the displayed formula for $r_{5,\tau}(t_k)$ on line 820 omits the
  factor $\frac{1}{2}$ before $\Delta^2 u(t_{k-1})$ arising from
  $\hat{u}(t_k) - u(t_k) = \frac{1}{2}\Delta^2 u(t_{k-1})$. `truncationTerm5` and
  `truncationResidual` incorporate both display corrections so `eq14` holds as an exact identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

/-! ### 1. Exact Consistency Equation and Seven-Term Truncation Residual -/

section Consistency

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Grid nodes $t_j = j (\bar{t}/n)$ lie in $[0, \bar{t}]$ whenever $\bar{t} \ge 0$, $n > 0$,
and $j \le n$. -/
theorem gridPoint_mem_Icc {t_bar : ℝ} (ht_bar : 0 ≤ t_bar) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    gridPoint (t_bar / (n : ℝ)) j ∈ Icc 0 t_bar := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [gridPoint_def]
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (div_nonneg ht_bar hn_pos.le)).trans_eq (mul_div_cancel₀ t_bar hn_pos.ne')⟩

/-- Squared fractional energy $\zeta(t) = \|A^{1/2} u(t)\|^2$ along a trajectory $u$ on
$[0, \bar{t}]$, extended by $0$ outside $[0, \bar{t}]$ or outside $D(A^{1/2})$. -/
def ballEnergyTrajectory [CompleteSpace H] (A : H →ₗ.[ℝ] H) (t_bar : ℝ) (u : ℝ → H) (t : ℝ) : ℝ :=
  @dite _ (t ∈ Icc 0 t_bar) (Classical.dec _)
    (fun _ ↦ @dite _ (u t ∈ (A.posRpow (1 / 2)).domain) (Classical.dec _)
      (fun hu ↦ ‖A.posRpow (1 / 2) ⟨u t, hu⟩‖ ^ 2) (fun _ ↦ 0))
    (fun _ ↦ 0)

/-- Explicit unfolding of `ballEnergyTrajectory`. -/
theorem ballEnergyTrajectory_def [CompleteSpace H] (A : H →ₗ.[ℝ] H) (t_bar : ℝ) (u : ℝ → H)
    (t : ℝ) : ballEnergyTrajectory A t_bar u t =
      @dite _ (t ∈ Icc 0 t_bar) (Classical.dec _)
        (fun _ ↦ @dite _ (u t ∈ (A.posRpow (1 / 2)).domain) (Classical.dec _)
          (fun hu ↦ ‖A.posRpow (1 / 2) ⟨u t, hu⟩‖ ^ 2) (fun _ ↦ 0))
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `ballEnergyTrajectory` at $t \in [0, \bar{t}]$ with $u(t) \in D(A^{1/2})$. -/
theorem ballEnergyTrajectory_apply_of_mem [CompleteSpace H] {A : H →ₗ.[ℝ] H} {t_bar : ℝ}
    {u : ℝ → H} {t : ℝ} (ht : t ∈ Icc 0 t_bar) (hu : u t ∈ (A.posRpow (1 / 2)).domain) :
    ballEnergyTrajectory A t_bar u t = ‖A.posRpow (1 / 2) ⟨u t, hu⟩‖ ^ 2 := by
  rw [ballEnergyTrajectory_def]; simp only [ht, hu, ↓reduceDIte]

private lemma ballEnergyTrajectory_apply_of_notMem [CompleteSpace H] {A : H →ₗ.[ℝ] H} {t_bar : ℝ}
    {u : ℝ → H} {t : ℝ} (ht : t ∉ Icc 0 t_bar) : ballEnergyTrajectory A t_bar u t = 0 := by
  rw [ballEnergyTrajectory_def]; simp only [ht, ↓reduceDIte]

/-- Zeroth truncation residual piece $\Delta^2 u(t_{k-1}) / \tau^2 - u''(t_k)$. -/
def truncationTerm0 (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  secondDiff (t_bar / (n : ℝ)) (fun j ↦ u (gridPoint (t_bar / (n : ℝ)) j)) k -
    iteratedDerivWithin 2 u (Icc 0 t_bar) (gridPoint (t_bar / (n : ℝ)) k)

/-- First truncation residual piece $\frac{1}{2} a_2 B(\Delta^2 u(t_{k-1}))$. -/
def truncationTerm1 (B : H →ₗ.[ℝ] H) (a₂ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ)
  let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
  @dite _ (d2u ∈ B.domain) (Classical.dec _) (fun h ↦ ((1 / 2 : ℝ) * a₂) • B ⟨d2u, h⟩) (fun _ ↦ 0)

/-- Second truncation residual piece
$\frac{1}{2}\widetilde{\psi}_1(\zeta_{k-1}, \zeta_{k+1}) A(\Delta^2 u(t_{k-1})) +
(\widetilde{\psi}_1(\zeta_{k-1}, \zeta_{k+1}) - \psi_1(\zeta_k)) A u(t_k)$. -/
def truncationTerm2 [CompleteSpace H] (A : H →ₗ.[ℝ] H) (ψ₁ : ℝ → ℝ) (t_bar : ℝ) (u : ℝ → H)
    (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ); let ζ := ballEnergyTrajectory A t_bar u
  let a₁k := integralMean ψ₁ (ζ (gridPoint τ (k - 1))) (ζ (gridPoint τ (k + 1)))
  let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
  @dite _ (d2u ∈ A.domain) (Classical.dec _) (fun hd ↦ ((1 / 2 : ℝ) * a₁k) • A ⟨d2u, hd⟩)
      (fun _ ↦ 0) +
    @dite _ (u (gridPoint τ k) ∈ A.domain) (Classical.dec _)
      (fun hu ↦ (a₁k - ψ₁ (ζ (gridPoint τ k))) • A ⟨u (gridPoint τ k), hu⟩) (fun _ ↦ 0)

/-- Third truncation residual piece $a_1 B(\delta u(t_k) - u'(t_k))$. -/
def truncationTerm3 (B : H →ₗ.[ℝ] H) (a₁ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ)
  let diff := centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
    derivWithin u (Icc 0 t_bar) (gridPoint τ k)
  @dite _ (diff ∈ B.domain) (Classical.dec _) (fun h ↦ a₁ • B ⟨diff, h⟩) (fun _ ↦ 0)

/-- Fourth truncation residual piece
$\frac{1}{2} \delta\psi_2(\zeta_k) A(\Delta^2 u(t_{k-1})) +
(\delta\psi_2(\zeta_k) - (\psi_2 \circ \zeta)'(t_k)) A u(t_k)$. -/
def truncationTerm4 [CompleteSpace H] (A : H →ₗ.[ℝ] H) (ψ₂ : ℝ → ℝ) (t_bar : ℝ) (u : ℝ → H)
    (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ); let ζ := ballEnergyTrajectory A t_bar u
  let dk := (ψ₂ (ζ (gridPoint τ (k + 1))) - ψ₂ (ζ (gridPoint τ (k - 1)))) / (2 * τ)
  let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
  @dite _ (d2u ∈ A.domain) (Classical.dec _) (fun hd ↦ (dk * (1 / 2 : ℝ)) • A ⟨d2u, hd⟩)
      (fun _ ↦ 0) +
    @dite _ (u (gridPoint τ k) ∈ A.domain) (Classical.dec _)
      (fun hu ↦ (dk - derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) (gridPoint τ k)) •
        A ⟨u (gridPoint τ k), hu⟩) (fun _ ↦ 0)

/-- Fifth truncation residual piece
$\frac{1}{2}\widetilde{\psi}_3(\|u(t_{k-1})\|^2, \|u(t_{k+1})\|^2) \Delta^2 u(t_{k-1}) +
(\widetilde{\psi}_3(\|u(t_{k-1})\|^2, \|u(t_{k+1})\|^2) - \psi_3(\|u(t_k)\|^2)) u(t_k)$. -/
def truncationTerm5 (ψ₃ : ℝ → ℝ) (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ); let u_grid := fun j ↦ u (gridPoint τ j)
  let a₃k := integralMean ψ₃ (‖u_grid (k - 1)‖ ^ 2) (‖u_grid (k + 1)‖ ^ 2)
  ((1 / 2 : ℝ) * a₃k) • (u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1)) +
    (a₃k - ψ₃ (‖u_grid k‖ ^ 2)) • u_grid k

/-- Sixth truncation residual piece $N(\delta u(t_k) - u'(t_k))$. -/
def truncationTerm6 (N : H →L[ℝ] H) (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  let τ := t_bar / (n : ℝ)
  N (centralDiff τ (fun j ↦ u (gridPoint τ j)) k - derivWithin u (Icc 0 t_bar) (gridPoint τ k))

/-- Total three-layer truncation residual $r_\tau(t_k) = \sum_{j=0}^6 r_{j,\tau}(t_k)$. -/
def truncationResidual [CompleteSpace H] (A B : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (ψ₁ ψ₂ ψ₃ : ℝ → ℝ)
    (a₁ a₂ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) : H :=
  truncationTerm0 t_bar u n k + truncationTerm1 B a₂ t_bar u n k +
    truncationTerm2 A ψ₁ t_bar u n k + truncationTerm3 B a₁ t_bar u n k +
    truncationTerm4 A ψ₂ t_bar u n k + truncationTerm5 ψ₃ t_bar u n k +
    truncationTerm6 N t_bar u n k

/-- Explicit unfolding of `truncationTerm0`. -/
theorem truncationTerm0_def (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationTerm0 t_bar u n k =
      secondDiff (t_bar / (n : ℝ)) (fun j ↦ u (gridPoint (t_bar / (n : ℝ)) j)) k -
        iteratedDerivWithin 2 u (Icc 0 t_bar) (gridPoint (t_bar / (n : ℝ)) k) := by rfl

/-- Explicit unfolding of `truncationTerm1`. -/
theorem truncationTerm1_def (B : H →ₗ.[ℝ] H) (a₂ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationTerm1 B a₂ t_bar u n k =
      let τ := t_bar / (n : ℝ)
      let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
      @dite _ (d2u ∈ B.domain) (Classical.dec _)
        (fun h ↦ ((1 / 2 : ℝ) * a₂) • B ⟨d2u, h⟩) (fun _ ↦ 0) := by rfl

/-- Explicit unfolding of `truncationTerm2`. -/
theorem truncationTerm2_def [CompleteSpace H] (A : H →ₗ.[ℝ] H) (ψ₁ : ℝ → ℝ) (t_bar : ℝ)
    (u : ℝ → H) (n k : ℕ) : truncationTerm2 A ψ₁ t_bar u n k =
      let τ := t_bar / (n : ℝ); let ζ := ballEnergyTrajectory A t_bar u
      let a₁k := integralMean ψ₁ (ζ (gridPoint τ (k - 1))) (ζ (gridPoint τ (k + 1)))
      let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
      @dite _ (d2u ∈ A.domain) (Classical.dec _) (fun hd ↦ ((1 / 2 : ℝ) * a₁k) • A ⟨d2u, hd⟩)
          (fun _ ↦ 0) +
        @dite _ (u (gridPoint τ k) ∈ A.domain) (Classical.dec _)
          (fun hu ↦ (a₁k - ψ₁ (ζ (gridPoint τ k))) • A ⟨u (gridPoint τ k), hu⟩)
          (fun _ ↦ 0) := by rfl

/-- Explicit unfolding of `truncationTerm3`. -/
theorem truncationTerm3_def (B : H →ₗ.[ℝ] H) (a₁ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationTerm3 B a₁ t_bar u n k =
      let τ := t_bar / (n : ℝ)
      let diff := centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
        derivWithin u (Icc 0 t_bar) (gridPoint τ k)
      @dite _ (diff ∈ B.domain) (Classical.dec _) (fun h ↦ a₁ • B ⟨diff, h⟩) (fun _ ↦ 0) := by rfl

/-- Explicit unfolding of `truncationTerm4`. -/
theorem truncationTerm4_def [CompleteSpace H] (A : H →ₗ.[ℝ] H) (ψ₂ : ℝ → ℝ) (t_bar : ℝ)
    (u : ℝ → H) (n k : ℕ) : truncationTerm4 A ψ₂ t_bar u n k =
      let τ := t_bar / (n : ℝ); let ζ := ballEnergyTrajectory A t_bar u
      let dk := (ψ₂ (ζ (gridPoint τ (k + 1))) - ψ₂ (ζ (gridPoint τ (k - 1)))) / (2 * τ)
      let d2u := u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) + u (gridPoint τ (k - 1))
      @dite _ (d2u ∈ A.domain) (Classical.dec _) (fun hd ↦ (dk * (1 / 2 : ℝ)) • A ⟨d2u, hd⟩)
          (fun _ ↦ 0) +
        @dite _ (u (gridPoint τ k) ∈ A.domain) (Classical.dec _)
          (fun hu ↦ (dk - derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) (gridPoint τ k)) •
            A ⟨u (gridPoint τ k), hu⟩) (fun _ ↦ 0) := by rfl

/-- Explicit unfolding of `truncationTerm5`. -/
theorem truncationTerm5_def (ψ₃ : ℝ → ℝ) (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationTerm5 ψ₃ t_bar u n k =
      let τ := t_bar / (n : ℝ); let u_grid := fun j ↦ u (gridPoint τ j)
      let a₃k := integralMean ψ₃ (‖u_grid (k - 1)‖ ^ 2) (‖u_grid (k + 1)‖ ^ 2)
      ((1 / 2 : ℝ) * a₃k) • (u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1)) +
        (a₃k - ψ₃ (‖u_grid k‖ ^ 2)) • u_grid k := by rfl

/-- Explicit unfolding of `truncationTerm6`. -/
theorem truncationTerm6_def (N : H →L[ℝ] H) (t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationTerm6 N t_bar u n k =
      let τ := t_bar / (n : ℝ)
      N (centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
        derivWithin u (Icc 0 t_bar) (gridPoint τ k)) := by rfl

/-- Explicit unfolding of `truncationResidual`. -/
theorem truncationResidual_def [CompleteSpace H] (A B : H →ₗ.[ℝ] H) (N : H →L[ℝ] H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ t_bar : ℝ) (u : ℝ → H) (n k : ℕ) :
    truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n k =
      truncationTerm0 t_bar u n k + truncationTerm1 B a₂ t_bar u n k +
        truncationTerm2 A ψ₁ t_bar u n k + truncationTerm3 B a₁ t_bar u n k +
        truncationTerm4 A ψ₂ t_bar u n k + truncationTerm5 ψ₃ t_bar u n k +
        truncationTerm6 N t_bar u n k := by rfl

private lemma truncationTerm1_of_mem {B : H →ₗ.[ℝ] H} {a₂ t_bar : ℝ} {u : ℝ → H} {n k : ℕ}
    (h : u (gridPoint (t_bar / (n : ℝ)) (k + 1)) - 2 • u (gridPoint (t_bar / (n : ℝ)) k) +
      u (gridPoint (t_bar / (n : ℝ)) (k - 1)) ∈ B.domain) :
    truncationTerm1 B a₂ t_bar u n k = ((1 / 2 : ℝ) * a₂) •
      B ⟨u (gridPoint (t_bar / (n : ℝ)) (k + 1)) -
        2 • u (gridPoint (t_bar / (n : ℝ)) k) + u (gridPoint (t_bar / (n : ℝ)) (k - 1)), h⟩ := by
  classical rw [truncationTerm1_def]; dsimp only; simp only [h, ↓reduceDIte]

private lemma truncationTerm2_of_mem [CompleteSpace H] {A : H →ₗ.[ℝ] H} {ψ₁ : ℝ → ℝ} {t_bar : ℝ}
    {u : ℝ → H} {n k : ℕ}
    (hd : u (gridPoint (t_bar / (n : ℝ)) (k + 1)) - 2 • u (gridPoint (t_bar / (n : ℝ)) k) +
      u (gridPoint (t_bar / (n : ℝ)) (k - 1)) ∈ A.domain)
    (hu : u (gridPoint (t_bar / (n : ℝ)) k) ∈ A.domain) :
    truncationTerm2 A ψ₁ t_bar u n k =
      ((1 / 2 : ℝ) * integralMean ψ₁
        (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k - 1)))
        (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k + 1)))) •
        A ⟨u (gridPoint (t_bar / (n : ℝ)) (k + 1)) - 2 • u (gridPoint (t_bar / (n : ℝ)) k) +
          u (gridPoint (t_bar / (n : ℝ)) (k - 1)), hd⟩ +
      (integralMean ψ₁
        (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k - 1)))
        (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k + 1))) -
        ψ₁ (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) k))) •
        A ⟨u (gridPoint (t_bar / (n : ℝ)) k), hu⟩ := by
  classical rw [truncationTerm2_def]; dsimp only; simp only [hd, hu, ↓reduceDIte]

private lemma truncationTerm3_of_mem {B : H →ₗ.[ℝ] H} {a₁ t_bar : ℝ} {u : ℝ → H} {n k : ℕ}
    (h : centralDiff (t_bar / (n : ℝ)) (fun j ↦ u (gridPoint (t_bar / (n : ℝ)) j)) k -
      derivWithin u (Icc 0 t_bar) (gridPoint (t_bar / (n : ℝ)) k) ∈ B.domain) :
    truncationTerm3 B a₁ t_bar u n k =
      a₁ • B ⟨centralDiff (t_bar / (n : ℝ)) (fun j ↦ u (gridPoint (t_bar / (n : ℝ)) j)) k -
        derivWithin u (Icc 0 t_bar) (gridPoint (t_bar / (n : ℝ)) k), h⟩ := by
  classical rw [truncationTerm3_def]; dsimp only; simp only [h, ↓reduceDIte]

/-- Evaluation of `truncationTerm4` when both $\Delta^2 u(t_{k-1})$ and $u(t_k)$ lie in
$D(A)$. -/
theorem truncationTerm4_of_mem [CompleteSpace H] {A : H →ₗ.[ℝ] H} {ψ₂ : ℝ → ℝ} {t_bar : ℝ}
    {u : ℝ → H} {n k : ℕ}
    (hd : u (gridPoint (t_bar / (n : ℝ)) (k + 1)) - 2 • u (gridPoint (t_bar / (n : ℝ)) k) +
      u (gridPoint (t_bar / (n : ℝ)) (k - 1)) ∈ A.domain)
    (hu : u (gridPoint (t_bar / (n : ℝ)) k) ∈ A.domain) :
    truncationTerm4 A ψ₂ t_bar u n k =
      (((ψ₂ (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k + 1))) -
          ψ₂ (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k - 1)))) /
          (2 * (t_bar / (n : ℝ)))) * (1 / 2 : ℝ)) •
        A ⟨u (gridPoint (t_bar / (n : ℝ)) (k + 1)) - 2 • u (gridPoint (t_bar / (n : ℝ)) k) +
          u (gridPoint (t_bar / (n : ℝ)) (k - 1)), hd⟩ +
      ((ψ₂ (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k + 1))) -
          ψ₂ (ballEnergyTrajectory A t_bar u (gridPoint (t_bar / (n : ℝ)) (k - 1)))) /
          (2 * (t_bar / (n : ℝ))) -
        derivWithin (ψ₂ ∘ ballEnergyTrajectory A t_bar u) (Icc 0 t_bar)
          (gridPoint (t_bar / (n : ℝ)) k)) •
        A ⟨u (gridPoint (t_bar / (n : ℝ)) k), hu⟩ := by
  classical rw [truncationTerm4_def]; dsimp only; simp only [hd, hu, ↓reduceDIte]

private lemma pmap_symAvg_eq_add_half_d2 (T : H →ₗ.[ℝ] H) {u_grid : ℕ → H} {k : ℕ}
    (hp : u_grid (k + 1) ∈ T.domain) (h0 : u_grid k ∈ T.domain) (hm : u_grid (k - 1) ∈ T.domain)
    (hd : u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1) ∈ T.domain) :
    T ⟨symAvg u_grid k, symAvg_mem hp hm⟩ =
      T ⟨u_grid k, h0⟩ + (1 / 2 : ℝ) • T ⟨u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1), hd⟩ := by
  have hsub : (⟨symAvg u_grid k, symAvg_mem hp hm⟩ : T.domain) =
      ⟨u_grid k, h0⟩ + (1 / 2 : ℝ) • ⟨u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1), hd⟩ :=
    Subtype.ext (by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower]
      rw [symAvg_def, two_nsmul]; module)
  rw [hsub, T.map_add, T.map_smul]

/-- **Exact discrete consistency identity:** the grid trace $k \mapsto u(t_k)$ of any continuous
Cauchy solution `IsBallCauchySolution` satisfies the three-layer discrete scheme
`IsBallDiscreteSolution` with perturbed forcing $k \mapsto f(t_k) + r_\tau(t_k)$. -/
theorem isBallDiscreteSolution_grid_of_cauchy [CompleteSpace H] {A B C : H →ₗ.[ℝ] H}
    {N : H →L[ℝ] H} {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}
    {n : ℕ} (ht_bar : 0 ≤ t_bar) (hn : 1 < n)
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    let τ := t_bar / (n : ℝ)
    IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n
      (fun k ↦ u (gridPoint τ k))
      (fun k ↦ f (gridPoint τ k) + truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n k) := by
  intro τ; have hn_pos : 0 < n := by omega
  let u_grid : ℕ → H := fun j ↦ u (gridPoint τ j)
  have huB : ∀ j ≤ n, u_grid j ∈ B.domain := fun j hj ↦
    hsol.mem_domain_B (gridPoint_mem_Icc ht_bar hn_pos hj)
  have huA : ∀ j ≤ n, u_grid j ∈ A.domain := fun j hj ↦
    hsol.mem_domain_A (gridPoint_mem_Icc ht_bar hn_pos hj)
  have huAh : ∀ j ≤ n, u_grid j ∈ (A.posRpow (1 / 2)).domain := fun j hj ↦
    hsol.mem_posRpow_half_A (gridPoint_mem_Icc ht_bar hn_pos hj)
  have huC : ∀ j ≤ n, u_grid j ∈ C.domain := fun j hj ↦
    hsol.mem_domain_C (gridPoint_mem_Icc ht_bar hn_pos hj)
  rw [isBallDiscreteSolution_def]
  refine ⟨huB, huA, huAh, huC, fun k hk₁ hk₂ ↦ ?_⟩
  have htk : gridPoint τ k ∈ Icc 0 t_bar := gridPoint_mem_Icc ht_bar hn_pos (by omega)
  let ζ_raw : ℝ → ℝ := fun s ↦
    if hs : s ∈ Icc 0 t_bar then ‖A.posRpow (1 / 2) ⟨u s, hsol.mem_posRpow_half_A hs⟩‖ ^ 2 else 0
  have hpde : iteratedDerivWithin 2 u (Icc 0 t_bar) (gridPoint τ k) +
      a₁ • B ⟨derivWithin u (Icc 0 t_bar) (gridPoint τ k), hsol.derivWithin_mem_domain_B htk⟩ +
      a₂ • B ⟨u_grid k, huB k (by omega)⟩ +
      ψ₁ (ζ_raw (gridPoint τ k)) • A ⟨u_grid k, huA k (by omega)⟩ +
      derivWithin (ψ₂ ∘ ζ_raw) (Icc 0 t_bar) (gridPoint τ k) • A ⟨u_grid k, huA k (by omega)⟩ +
      ψ₃ (‖u_grid k‖ ^ 2) • u_grid k + C ⟨u_grid k, huC k (by omega)⟩ +
      N (derivWithin u (Icc 0 t_bar) (gridPoint τ k)) + M (u_grid k) = f (gridPoint τ k) :=
    hsol.pde_eq (fun _ ht ↦ hsol.mem_domain_B ht) (fun _ ht ↦ hsol.derivWithin_mem_domain_B ht)
      (fun _ ht ↦ hsol.mem_domain_A ht) (fun _ ht ↦ hsol.mem_posRpow_half_A ht)
      (fun _ ht ↦ hsol.mem_domain_C ht) htk
  have hζ_eq : ζ_raw = ballEnergyTrajectory A t_bar u := by
    ext s; by_cases hs : s ∈ Icc 0 t_bar
    · simp only [ζ_raw, hs, ↓reduceDIte]
      exact (ballEnergyTrajectory_apply_of_mem hs (hsol.mem_posRpow_half_A hs)).symm
    · simp only [ζ_raw, hs, ↓reduceDIte]; exact (ballEnergyTrajectory_apply_of_notMem hs).symm
  rw [hζ_eq] at hpde
  let d2u := u_grid (k + 1) - 2 • u_grid k + u_grid (k - 1)
  have hd2B : d2u ∈ B.domain := B.domain.add_mem
    (B.domain.sub_mem (huB (k + 1) (by omega)) (B.domain.nsmul_mem (huB k (by omega)) 2))
    (huB (k - 1) (by omega))
  have hd2A : d2u ∈ A.domain := A.domain.add_mem
    (A.domain.sub_mem (huA (k + 1) (by omega)) (A.domain.nsmul_mem (huA k (by omega)) 2))
    (huA (k - 1) (by omega))
  have hdiffB : centralDiff τ u_grid k - derivWithin u (Icc 0 t_bar) (gridPoint τ k) ∈ B.domain :=
    B.domain.sub_mem (centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega)))
      (hsol.derivWithin_mem_domain_B htk)
  have hB_cd : B ⟨centralDiff τ u_grid k,
      centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ =
      B ⟨derivWithin u (Icc 0 t_bar) (gridPoint τ k), hsol.derivWithin_mem_domain_B htk⟩ +
        B ⟨centralDiff τ u_grid k - derivWithin u (Icc 0 t_bar) (gridPoint τ k), hdiffB⟩ := by
    rw [← B.map_add]; congr 1; ext; simp
  have hB_avg := pmap_symAvg_eq_add_half_d2 B (huB (k + 1) (by omega)) (huB k (by omega))
    (huB (k - 1) (by omega)) hd2B
  have hA_avg := pmap_symAvg_eq_add_half_d2 A (huA (k + 1) (by omega)) (huA k (by omega))
    (huA (k - 1) (by omega)) hd2A
  have hsym_id : symAvg u_grid k = u_grid k + (1 / 2 : ℝ) • d2u := by
    dsimp only [d2u]; rw [symAvg_def, two_nsmul]; module
  have hγ_p : ballEnergyTrajectory A t_bar u (gridPoint τ (k + 1)) =
      ‖A.posRpow (1 / 2) ⟨u_grid (k + 1), huAh (k + 1) (by omega)⟩‖ ^ 2 :=
    ballEnergyTrajectory_apply_of_mem (gridPoint_mem_Icc ht_bar hn_pos (by omega)) _
  have hγ_m : ballEnergyTrajectory A t_bar u (gridPoint τ (k - 1)) =
      ‖A.posRpow (1 / 2) ⟨u_grid (k - 1), huAh (k - 1) (by omega)⟩‖ ^ 2 :=
    ballEnergyTrajectory_apply_of_mem (gridPoint_mem_Icc ht_bar hn_pos (by omega)) _
  dsimp only
  rw [← hpde, truncationResidual_def, truncationTerm0_def,
    truncationTerm1_of_mem hd2B, truncationTerm2_of_mem hd2A (huA k (by omega)),
    truncationTerm3_of_mem hdiffB, truncationTerm4_of_mem hd2A (huA k (by omega)),
    truncationTerm5_def, truncationTerm6_def]
  dsimp only [τ, u_grid, d2u] at hγ_p hγ_m hB_cd hB_avg hA_avg hsym_id ⊢
  rw [hγ_p, hγ_m, hB_cd, hB_avg, hA_avg, hsym_id, map_sub N]
  module

end Consistency

/-! ### 2. Uniform `O(τ²)` Truncation Residual and Starting-Step Error Bounds -/

section ResidualBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every $C^3([0, \infty))$ scalar function has locally Lipschitz second derivative on compact
subintervals $[0, R]$. -/
theorem lipschitzOnWith_iteratedDerivWithin_two_of_contDiffOn_three {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 3 ψ (Ici 0)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (iteratedDerivWithin 2 ψ (Ici 0)) (Icc 0 R) := by
  have hsub : Icc (0 : ℝ) R ⊆ Ici 0 := fun _ hs ↦ hs.1
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    ((hψ.continuousOn_iteratedDerivWithin (m := 3) le_rfl (uniqueDiffOn_Ici 0)).norm.mono hsub)
  refine ⟨⟨‖iteratedDerivWithin 3 ψ (Ici 0) s₀‖, norm_nonneg _⟩,
    (convex_Icc (0 : ℝ) R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := iteratedDerivWithin 3 ψ (Ici 0)) (fun s hs ↦ ?_)
      (fun s hs ↦ by exact_mod_cast hmax hs)⟩
  have hd := (hψ.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
    (uniqueDiffOn_Ici 0) s (hsub hs)).hasDerivWithinAt.mono hsub
  rwa [← iteratedDerivWithin_succ] at hd

private lemma exists_lipschitzOnWith_iteratedDerivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t_bar : ℝ} (ht_bar : 0 < t_bar) {m : ℕ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (Icc 0 t_bar)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (iteratedDerivWithin m f (Icc 0 t_bar)) (Icc 0 t_bar) := by
  have hud := uniqueDiffOn_Icc ht_bar
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    (hf.continuousOn_iteratedDerivWithin (m := m + 1) le_rfl hud).norm
  refine ⟨⟨‖iteratedDerivWithin (m + 1) f (Icc 0 t_bar) s₀‖, norm_nonneg _⟩,
    (convex_Icc (0 : ℝ) t_bar).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := iteratedDerivWithin (m + 1) f (Icc 0 t_bar)) (fun s hs ↦ ?_)
      (fun s hs ↦ by exact_mod_cast hmax hs)⟩
  have hd := (hf.differentiableOn_iteratedDerivWithin (m := m) (by norm_cast; omega) hud s
    hs).hasDerivWithinAt
  rwa [← iteratedDerivWithin_succ] at hd

private lemma exists_bdd_and_lip_of_contDiffOn_one {t_bar : ℝ} (ht_bar : 0 < t_bar) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 t_bar)) :
    (∃ R ≥ 0, ∀ s ∈ Icc 0 t_bar, |η s| ≤ R) ∧
      ∃ L ≥ 0, ∀ x ∈ Icc 0 t_bar, ∀ y ∈ Icc 0 t_bar, |η x - η y| ≤ L * |x - y| := by
  have hne := nonempty_Icc.mpr ht_bar.le
  obtain ⟨s₀, _, hmax₀⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp_continuousOn hη.continuousOn)
  obtain ⟨s₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp_continuousOn
    (hη.continuousOn_derivWithin (uniqueDiffOn_Icc ht_bar) le_rfl))
  refine ⟨⟨|η s₀|, abs_nonneg _, fun s hs ↦ hmax₀ hs⟩,
    ⟨|derivWithin η (Icc 0 t_bar) s₁|, abs_nonneg _, fun x hx y hy ↦ ?_⟩⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) t_bar).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hη.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hmax₁ hs) hy hx

private lemma exists_integralMean_residual_bound {t_bar : ℝ} (ht_bar : 0 < t_bar)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ 2 ψ (Ici 0))
    {η : ℝ → ℝ} (hη : ContDiffOn ℝ 2 η (Icc 0 t_bar)) (hη_nn : ∀ s ∈ Icc 0 t_bar, 0 ≤ η s)
    {w : ℝ → H} (hw : ContDiffOn ℝ 2 w (Icc 0 t_bar)) :
    ∃ C ≥ 0, ∀ {t τ : ℝ}, 0 < τ → t - τ ∈ Icc 0 t_bar → t + τ ∈ Icc 0 t_bar →
      let ak := integralMean ψ (η (t - τ)) (η (t + τ))
      ‖((1 / 2 : ℝ) * ak) • (w (t + τ) - 2 • w t + w (t - τ)) +
          (ak - ψ (η t)) • w t‖ ≤ C * τ ^ 2 := by
  obtain ⟨⟨R, hR, hη_bd⟩, ⟨Lη, hLη, hη_lip⟩⟩ :=
    exists_bdd_and_lip_of_contDiffOn_one ht_bar (hη.of_le one_le_two)
  have hη_mem : ∀ s ∈ Icc 0 t_bar, η s ∈ Icc 0 R := fun s hs ↦
    ⟨hη_nn s hs, (le_abs_self _).trans (hη_bd s hs)⟩
  obtain ⟨s_ψ, _, hmax_ψ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    ((continuous_abs.comp_continuousOn hψ.continuousOn).mono (fun _ hs ↦ hs.1))
  let Mψ := |ψ s_ψ|; have hMψ_nn : 0 ≤ Mψ := abs_nonneg _
  obtain ⟨s_w, _, hmax_w⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    hw.continuousOn.norm
  let Mw := ‖w s_w‖; have hMw_nn : 0 ≤ Mw := norm_nonneg _
  obtain ⟨C_mid, hC_mid, hmid⟩ := exists_abs_integralMean_sub_midpoint_le hψ hR
  obtain ⟨C_η2, hC_η2, hη2⟩ := norm_secondDiff_le_of_contDiffOn_two ht_bar hη
  obtain ⟨C_w2, hC_w2, hw2⟩ := norm_secondDiff_le_of_contDiffOn_two ht_bar hw
  refine ⟨(1 / 2) * Mψ * C_w2 + C_mid * (4 * Lη ^ 2 + C_η2 / 2) * Mw, by positivity,
    fun {t τ} hτ hm hp ↦ ?_⟩
  intro ak
  have ht : t ∈ Icc 0 t_bar := ⟨by linarith [hm.1, hp.1], by linarith [hm.2, hp.2]⟩
  have hak_bd : |ak| ≤ Mψ := abs_integralMean_le_of_bdd (hψ.continuousOn.mono (fun _ hs ↦ hs.1))
    (fun s hs ↦ hmax_ψ hs) (hη_mem _ hm) (hη_mem _ hp)
  have hdiff_η : |η (t + τ) - η (t - τ)| ≤ 2 * Lη * τ := by
    have h1 := hη_lip _ hp _ hm
    rw [show (t + τ) - (t - τ) = 2 * τ by ring, abs_of_pos (mul_pos two_pos hτ)] at h1; linarith
  have hsq_η : (η (t + τ) - η (t - τ)) ^ 2 ≤ 4 * Lη ^ 2 * τ ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_η 2).trans_eq (by ring)
  have hshift_η : |(η (t - τ) + η (t + τ)) / 2 - η t| ≤ (C_η2 / 2) * τ ^ 2 := by
    have h2 := hη2 hτ hm hp
    rw [Real.norm_eq_abs, two_nsmul, show η (t + τ) - (η t + η t) + η (t - τ) =
      2 * ((η (t - τ) + η (t + τ)) / 2 - η t) by ring, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num] at h2; linarith
  have hak_sub : |ak - ψ (η t)| ≤ C_mid * (4 * Lη ^ 2 + C_η2 / 2) * τ ^ 2 :=
    (hmid (hη_mem _ hm) (hη_mem _ hp) (hη_mem _ ht)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hsq_η hshift_η) hC_mid).trans_eq (by ring))
  have h_part1 : ‖((1 / 2 : ℝ) * ak) • (w (t + τ) - 2 • w t + w (t - τ))‖ ≤
      ((1 / 2) * Mψ * C_w2) * τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hak_bd (by positivity)) (hw2 hτ hm hp)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h_part2 : ‖(ak - ψ (η t)) • w t‖ ≤ (C_mid * (4 * Lη ^ 2 + C_η2 / 2) * Mw) * τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hak_sub (hmax_w ht) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add h_part1 h_part2).trans_eq (by ring))

omit [InnerProductSpace ℝ H] in
private lemma norm_sum7_le {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : H} {b₀ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ}
    (h₀ : ‖a₀‖ ≤ b₀) (h₁ : ‖a₁‖ ≤ b₁) (h₂ : ‖a₂‖ ≤ b₂) (h₃ : ‖a₃‖ ≤ b₃)
    (h₄ : ‖a₄‖ ≤ b₄) (h₅ : ‖a₅‖ ≤ b₅) (h₆ : ‖a₆‖ ≤ b₆) :
    ‖a₀ + a₁ + a₂ + a₃ + a₄ + a₅ + a₆‖ ≤ b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
  linarith [norm_add_le (a₀ + a₁ + a₂ + a₃ + a₄ + a₅) a₆,
    norm_add_le (a₀ + a₁ + a₂ + a₃ + a₄) a₅, norm_add_le (a₀ + a₁ + a₂ + a₃) a₄,
    norm_add_le (a₀ + a₁ + a₂) a₃, norm_add_le (a₀ + a₁) a₂, norm_add_le a₀ a₁]

/-- **Uniform $O(\tau^2)$ truncation residual bound:** under coercive self-adjointness of $A$,
self-adjointness of $B$ with $D(B) \subseteq D(A)$ and $\|A v\|^2 \le b_0^2 \langle v, B v\rangle$,
$\psi_1, \psi_2, \psi_3 \in C^2([0, \infty))$ with locally Lipschitz $\psi_2''$, and
$u \in C^3([0, \bar{t}], H)$ with Lipschitz $u'''$ and Lipschitz $B u''$, there exists $C_R > 0$
independent of $n$ such that $\|r_\tau(t_k)\| \le C_R (\bar{t}/n)^2$ for all $n > 1$ and
$1 \le k \le n - 1$. -/
theorem exists_norm_truncationResidual_le [CompleteSpace H] {A B : H →ₗ.[ℝ] H} (N : H →L[ℝ] H)
    {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} (a₁ a₂ : ℝ) {t_bar : ℝ} (ht_bar : 0 < t_bar)
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ v : B.domain, ‖A ⟨(v : H), hdom v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₂ : ContDiffOn ℝ 2 ψ₂ (Ici 0))
    (hψ₂_lip : ∀ R ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K (iteratedDerivWithin 2 ψ₂ (Ici 0)) (Icc 0 R))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0)) {u : ℝ → H} (hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 t_bar))
    {L_u3 : ℝ≥0} (hL_u3 : LipschitzOnWith L_u3 (iteratedDerivWithin 3 u (Icc 0 t_bar))
      (Icc 0 t_bar))
    (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain)
    {L_Bu2 : ℝ≥0} (hL_Bu2 : LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    ∃ C_R > 0, ∀ {n k : ℕ}, 1 < n → 1 ≤ k → k ≤ n - 1 →
      ‖truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n k‖ ≤ C_R * (t_bar / (n : ℝ)) ^ 2 := by
  let Bu : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0
  let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then A ⟨u t, hdom (huB t ht)⟩ else 0
  let ζ := ballEnergyTrajectory A t_bar u
  obtain ⟨⟨hBu_cd2, hBu_d1, hBu_d2⟩, ⟨hAu_cd2, _, _⟩, hζ_cd3_raw, _⟩ :=
    contDiffOn_two_apply_and_three_energy_of_isSelfAdjoint hA hmA_pos hmA hB hdom hbound ht_bar
      hu_cd3 huB hu'B hu''B hL_Bu2.continuousOn
  have hζ_fun_eq : (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      ‖A.posRpow (1 / 2) ⟨u t, A.domain_le_posRpow_half hA hmA_pos hmA (hdom (huB t ht))⟩‖ ^ 2
      else 0) = ζ := by
    ext t; by_cases ht : t ∈ Icc 0 t_bar
    · simp only [ht, ↓reduceDIte]
      exact (ballEnergyTrajectory_apply_of_mem ht
        (A.domain_le_posRpow_half hA hmA_pos hmA (hdom (huB t ht)))).symm
    · simp only [ht, ↓reduceDIte]; exact (ballEnergyTrajectory_apply_of_notMem ht).symm
  have hζ_cd3 : ContDiffOn ℝ 3 ζ (Icc 0 t_bar) := hζ_fun_eq ▸ hζ_cd3_raw
  have hζ_nn : ∀ t ∈ Icc 0 t_bar, 0 ≤ ζ t := fun t ht ↦ by
    dsimp only [ζ]; rw [ballEnergyTrajectory_apply_of_mem ht
      (A.domain_le_posRpow_half hA hmA_pos hmA (hdom (huB t ht)))]; exact sq_nonneg _
  let ϑ : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  have hϑ_cd3 : ContDiffOn ℝ 3 ϑ (Icc 0 t_bar) :=
    (hu_cd3.inner ℝ hu_cd3).congr (fun t _ ↦ (real_inner_self_eq_norm_sq (u t)).symm)
  obtain ⟨C₀, hC₀, hr₀⟩ := norm_secondDiff_sub_iteratedDerivWithin_two_le ht_bar hu_cd3 hL_u3
  obtain ⟨C_Bu2, hC_Bu2, hBu2⟩ := norm_secondDiff_le_of_contDiffOn_two ht_bar hBu_cd2
  obtain ⟨C₂, hC₂, hr₂⟩ := exists_integralMean_residual_bound ht_bar hψ₁
    (hζ_cd3.of_le (by norm_num)) hζ_nn hAu_cd2
  have hL_Bu2' : LipschitzOnWith L_Bu2 (iteratedDerivWithin 2 Bu (Icc 0 t_bar)) (Icc 0 t_bar) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ by
      rw [hBu_d2 hx, hBu_d2 hy]; exact lipschitzOnWith_iff_dist_le_mul.mp hL_Bu2 x hx y hy)
  obtain ⟨C_Bu1, hC_Bu1, hBu1⟩ :=
    norm_centralDiff_sub_derivWithin_le_of_lipschitz_second_deriv ht_bar hBu_cd2 hL_Bu2'
  obtain ⟨⟨Rζ, hRζ, hζ_bd⟩, ⟨Lζ, hLζ, hζ_lip⟩⟩ :=
    exists_bdd_and_lip_of_contDiffOn_one ht_bar (hζ_cd3.of_le (by norm_num))
  obtain ⟨C_dψ2, hC_dψ2, hdψ2⟩ := abs_div_two_mul_sub_le hψ₂ hRζ
  obtain ⟨C_Au2, hC_Au2, hAu2⟩ := norm_secondDiff_le_of_contDiffOn_two ht_bar hAu_cd2
  obtain ⟨C_comp, hC_comp, hcomp⟩ :=
    exists_abs_centralDiff_comp_sub_derivWithin_le ht_bar hψ₂ hψ₂_lip hζ_cd3 hζ_nn
  obtain ⟨s_Au, _, hmax_Au⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_bar.le)
    hAu_cd2.continuousOn.norm
  let MAu := ‖Au s_Au‖; have hMAu_nn : 0 ≤ MAu := norm_nonneg _
  obtain ⟨C₅, hC₅, hr₅⟩ := exists_integralMean_residual_bound ht_bar hψ₃
    (hϑ_cd3.of_le (by norm_num)) (fun _ _ ↦ sq_nonneg _) (hu_cd3.of_le (by norm_num))
  obtain ⟨C_u1, hC_u1, hu1⟩ := norm_centralDiff_sub_derivWithin_le_of_contDiffOn_three ht_bar hu_cd3
  let C₁ := |(1 / 2 : ℝ) * a₂| * C_Bu2; let C₃ := |a₁| * C_Bu1
  let C₄ := (C_dψ2 * Lζ * (1 / 2)) * C_Au2 + C_comp * MAu; let C₆ := ‖N‖ * C_u1
  refine ⟨C₀ + C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + 1, by positivity, fun {n k} hn hk₁ hk₂ ↦ ?_⟩
  let τ := t_bar / (n : ℝ); have hn_pos : 0 < n := by omega
  have hτ_pos : 0 < τ := div_pos ht_bar (Nat.cast_pos.mpr hn_pos)
  let t := gridPoint τ k
  have ht_mem : t ∈ Icc 0 t_bar := gridPoint_mem_Icc ht_bar.le hn_pos (by omega)
  have htp_eq : gridPoint τ (k + 1) = t + τ := gridPoint_succ τ k
  have htm_eq : gridPoint τ (k - 1) = t - τ := gridPoint_pred τ hk₁
  have hp_mem : t + τ ∈ Icc 0 t_bar := htp_eq ▸ gridPoint_mem_Icc ht_bar.le hn_pos (by omega)
  have hm_mem : t - τ ∈ Icc 0 t_bar := htm_eq ▸ gridPoint_mem_Icc ht_bar.le hn_pos (by omega)
  have hpB : u (gridPoint τ (k + 1)) ∈ B.domain := by rw [htp_eq]; exact huB _ hp_mem
  have htB : u (gridPoint τ k) ∈ B.domain := huB _ ht_mem
  have hmB : u (gridPoint τ (k - 1)) ∈ B.domain := by rw [htm_eq]; exact huB _ hm_mem
  have hd2B : u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
      u (gridPoint τ (k - 1)) ∈ B.domain :=
    B.domain.add_mem (B.domain.sub_mem hpB (B.domain.nsmul_mem htB 2)) hmB
  have hd2A : u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
      u (gridPoint τ (k - 1)) ∈ A.domain := hdom hd2B
  have huAt : u (gridPoint τ k) ∈ A.domain := hdom htB
  have hBd2 : B ⟨u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
      u (gridPoint τ (k - 1)), hd2B⟩ = Bu (t + τ) - 2 • Bu t + Bu (t - τ) := by
    simp only [Bu, hp_mem, ht_mem, hm_mem, ↓reduceDIte]
    have hsub : (⟨u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
        u (gridPoint τ (k - 1)), hd2B⟩ : B.domain) =
        ⟨u (t + τ), huB _ hp_mem⟩ - 2 • ⟨u t, huB _ ht_mem⟩ + ⟨u (t - τ), huB _ hm_mem⟩ :=
      Subtype.ext (by simp [htm_eq, t])
    rw [hsub, B.map_add, B.map_sub, two_nsmul, B.map_add, two_nsmul]
  have hAd2 : A ⟨u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
      u (gridPoint τ (k - 1)), hd2A⟩ = Au (t + τ) - 2 • Au t + Au (t - τ) := by
    simp only [Au, hp_mem, ht_mem, hm_mem, ↓reduceDIte]
    have hsub : (⟨u (gridPoint τ (k + 1)) - 2 • u (gridPoint τ k) +
        u (gridPoint τ (k - 1)), hd2A⟩ : A.domain) =
        ⟨u (t + τ), hdom (huB _ hp_mem)⟩ - 2 • ⟨u t, hdom (huB _ ht_mem)⟩ +
          ⟨u (t - τ), hdom (huB _ hm_mem)⟩ := Subtype.ext (by simp [htm_eq, t])
    rw [hsub, A.map_add, A.map_sub, two_nsmul, A.map_add, two_nsmul]
  have hAut : A ⟨u (gridPoint τ k), huAt⟩ = Au t := by simp only [Au, t, ht_mem, ↓reduceDIte]
  have h_r0 : ‖truncationTerm0 t_bar u n k‖ ≤ C₀ * τ ^ 2 := by
    rw [truncationTerm0_def, secondDiff_def]
    simpa only [τ, t, htp_eq, htm_eq] using hr₀ hτ_pos hm_mem hp_mem
  have h_r1 : ‖truncationTerm1 B a₂ t_bar u n k‖ ≤ C₁ * τ ^ 2 := by
    rw [truncationTerm1_of_mem hd2B, hBd2, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hBu2 hτ_pos hm_mem hp_mem) (abs_nonneg _)).trans_eq
      (by dsimp [C₁]; ring)
  have h_r2 : ‖truncationTerm2 A ψ₁ t_bar u n k‖ ≤ C₂ * τ ^ 2 := by
    rw [truncationTerm2_of_mem hd2A huAt]; dsimp only [τ] at hAd2 hAut ⊢; rw [hAd2, hAut]
    simpa only [ζ, τ, t, htp_eq, htm_eq] using hr₂ hτ_pos hm_mem hp_mem
  have h_r3 : ‖truncationTerm3 B a₁ t_bar u n k‖ ≤ C₃ * τ ^ 2 := by
    have hdiff_mem : centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
        derivWithin u (Icc 0 t_bar) (gridPoint τ k) ∈ B.domain :=
      B.domain.sub_mem (centralDiff_mem hpB hmB) (hu'B _ ht_mem)
    have hB_diff : B ⟨centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
        derivWithin u (Icc 0 t_bar) (gridPoint τ k), hdiff_mem⟩ =
        (2 * τ)⁻¹ • (Bu (t + τ) - Bu (t - τ)) - derivWithin Bu (Icc 0 t_bar) t := by
      rw [hBu_d1 ht_mem]; simp only [Bu, hp_mem, hm_mem, ht_mem, ↓reduceDIte]
      have hsub : (⟨centralDiff τ (fun j ↦ u (gridPoint τ j)) k -
          derivWithin u (Icc 0 t_bar) (gridPoint τ k), hdiff_mem⟩ : B.domain) =
          (2 * τ)⁻¹ • (⟨u (t + τ), huB _ hp_mem⟩ - ⟨u (t - τ), huB _ hm_mem⟩) -
            ⟨derivWithin u (Icc 0 t_bar) t, hu'B _ ht_mem⟩ :=
        Subtype.ext (by simp [centralDiff_def, htm_eq, t])
      rw [hsub, B.map_sub, B.map_smul, B.map_sub]
    rw [truncationTerm3_of_mem hdiff_mem, hB_diff, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hBu1 hτ_pos hm_mem hp_mem) (abs_nonneg _)).trans_eq
      (by dsimp [C₃]; ring)
  have h_r4 : ‖truncationTerm4 A ψ₂ t_bar u n k‖ ≤ C₄ * τ ^ 2 := by
    rw [truncationTerm4_of_mem hd2A huAt]; dsimp only [τ] at hAd2 hAut htp_eq htm_eq ⊢
    rw [hAd2, hAut]
    simp only [show ballEnergyTrajectory A t_bar u = ζ from rfl, htp_eq, htm_eq,
      show gridPoint (t_bar / (n : ℝ)) k = t from rfl]
    have hζ_p : ζ (t + τ) ∈ Icc 0 Rζ := ⟨hζ_nn _ hp_mem, (le_abs_self _).trans (hζ_bd _ hp_mem)⟩
    have hζ_m : ζ (t - τ) ∈ Icc 0 Rζ := ⟨hζ_nn _ hm_mem, (le_abs_self _).trans (hζ_bd _ hm_mem)⟩
    have hζ_quot : |(ζ (t + τ) - ζ (t - τ)) / (2 * τ)| ≤ Lζ := by
      have h2τ : 0 < 2 * τ := mul_pos two_pos hτ_pos
      rw [abs_div, abs_of_pos h2τ, div_le_iff₀ h2τ]
      have h1 := hζ_lip _ hp_mem _ hm_mem
      rwa [show (t + τ) - (t - τ) = 2 * τ by ring, abs_of_pos h2τ] at h1
    have hdk_bd : |(ψ₂ (ζ (t + τ)) - ψ₂ (ζ (t - τ))) / (2 * τ)| ≤ C_dψ2 * Lζ :=
      (hdψ2 hτ_pos hζ_m hζ_p).trans (mul_le_mul_of_nonneg_left hζ_quot hC_dψ2)
    have hp1 : ‖((ψ₂ (ζ (t + τ)) - ψ₂ (ζ (t - τ))) / (2 * τ) * (1 / 2)) •
        (Au (t + τ) - 2 • Au t + Au (t - τ))‖ ≤ (C_dψ2 * Lζ * (1 / 2) * C_Au2) * τ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hdk_bd (by positivity))
        (hAu2 hτ_pos hm_mem hp_mem) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : ‖((ψ₂ (ζ (t + τ)) - ψ₂ (ζ (t - τ))) / (2 * τ) -
        derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) t) • Au t‖ ≤ (C_comp * MAu) * τ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hcomp hτ_pos hm_mem hp_mem) (hmax_Au ht_mem) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by dsimp [C₄]; ring))
  have h_r5 : ‖truncationTerm5 ψ₃ t_bar u n k‖ ≤ C₅ * τ ^ 2 := by
    rw [truncationTerm5_def]; dsimp only
    simpa only [τ, t, htp_eq, htm_eq, ϑ] using hr₅ hτ_pos hm_mem hp_mem
  have h_r6 : ‖truncationTerm6 N t_bar u n k‖ ≤ C₆ * τ ^ 2 := by
    rw [truncationTerm6_def]; dsimp only
    have hcd_eq : centralDiff τ (fun j ↦ u (gridPoint τ j)) k =
        (2 * τ)⁻¹ • (u (t + τ) - u (t - τ)) := by rw [centralDiff_def, htp_eq, htm_eq]
    rw [show t_bar / (n : ℝ) = τ from rfl, show gridPoint τ k = t from rfl, hcd_eq]
    exact (N.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hu1 hτ_pos hm_mem hp_mem) (norm_nonneg N)).trans_eq (by ring))
  rw [truncationResidual_def]
  exact (norm_sum7_le h_r0 h_r1 h_r2 h_r3 h_r4 h_r5 h_r6).trans (by nlinarith [sq_nonneg τ])

/-- Convenience specialization of `exists_norm_truncationResidual_le` when
$\psi_2 \in C^3([0, \infty))$ and $u$ solves `IsBallCauchySolution`. -/
theorem exists_norm_truncationResidual_le_of_contDiffOn_three [CompleteSpace H]
    {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    {φ₀ φ₁ : H} {f u : ℝ → H} (ht_bar : 0 < t_bar) (hA : IsSelfAdjoint A) {mA : ℝ}
    (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (hB : IsSelfAdjoint B)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ v : B.domain, ‖A ⟨(v : H), hdom v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hψ₁ : ContDiffOn ℝ 2 ψ₁ (Ici 0)) (hψ₂ : ContDiffOn ℝ 3 ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 2 ψ₃ (Ici 0))
    (hsol : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 t_bar))
    {L_u3 : ℝ≥0} (hL_u3 : LipschitzOnWith L_u3 (iteratedDerivWithin 3 u (Icc 0 t_bar))
      (Icc 0 t_bar))
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain)
    {L_Bu2 : ℝ≥0} (hL_Bu2 : LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    ∃ C_R > 0, ∀ {n k : ℕ}, 1 < n → 1 ≤ k → k ≤ n - 1 →
      ‖truncationResidual A B N ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar u n k‖ ≤ C_R * (t_bar / (n : ℝ)) ^ 2 :=
  exists_norm_truncationResidual_le N a₁ a₂ ht_bar hA hmA_pos hmA hB hdom hbound hψ₁
    (hψ₂.of_le (by norm_num))
    (fun _ hR ↦ lipschitzOnWith_iteratedDerivWithin_two_of_contDiffOn_three hψ₂ hR) hψ₃ hu_cd3
    hL_u3 (fun _ ht ↦ hsol.mem_domain_B ht) (fun _ ht ↦ hsol.derivWithin_mem_domain_B ht) hu''B
    hL_Bu2

/-- **Second-order Taylor starting-step error bounds:** for $\varphi_0 = u(0)$,
$\varphi_1 = u'(0)$, $\varphi_2 = u''(0)$, and $\Delta \tilde{z}_0 = u(\tau) -
\mathtt{taylorStepOne}\,\tau\,\varphi_0\,\varphi_1\,\varphi_2$, both $\|\Delta \tilde{z}_0\|$,
$\|B(\Delta \tilde{z}_0)\|$, and $\|B^{1/2}(\Delta \tilde{z}_0)\|$ are $O(\tau^3)$, and
$\|B^{1/2}(\Delta \tilde{z}_0)\| + \|\tau^{-1} \Delta \tilde{z}_0\| \le C_{\mathrm{init}} \tau^2$
for all $0 < \tau \le \bar{t}$. -/
theorem exists_taylorStepOne_error_le [CompleteSpace H] {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {t_bar : ℝ} (ht_bar : 0 < t_bar)
    {u : ℝ → H} (hu_cd3 : ContDiffOn ℝ 3 u (Icc 0 t_bar))
    (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain)
    {L_Bu2 : ℝ≥0} (hL_Bu2 : LipschitzOnWith L_Bu2 (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    let φ₀ := u 0; let φ₁ := derivWithin u (Icc 0 t_bar) 0
    let φ₂ := iteratedDerivWithin 2 u (Icc 0 t_bar) 0
    ∃ C_init > 0, ∀ {τ : ℝ} (hτ : 0 < τ) (hτ_le : τ ≤ t_bar),
      let dz₀ := u τ - taylorStepOne τ φ₀ φ₁ φ₂
      let hdzB : dz₀ ∈ B.domain := B.domain.sub_mem (huB τ ⟨hτ.le, hτ_le⟩)
        (taylorStepOne_mem (huB 0 ⟨le_rfl, ht_bar.le⟩) (hu'B 0 ⟨le_rfl, ht_bar.le⟩)
          (hu''B 0 ⟨le_rfl, ht_bar.le⟩))
      ‖dz₀‖ ≤ C_init * τ ^ 3 ∧ ‖B ⟨dz₀, hdzB⟩‖ ≤ C_init * τ ^ 3 ∧
        ‖B.posRpow (1 / 2) ⟨dz₀, B.domain_le_posRpow_half hB hmB_pos hmB hdzB⟩‖ ≤
          C_init * τ ^ 3 ∧
        ‖τ⁻¹ • dz₀‖ ≤ C_init * τ ^ 2 ∧
        ‖B.posRpow (1 / 2) ⟨dz₀, B.domain_le_posRpow_half hB hmB_pos hmB hdzB⟩‖ +
          ‖τ⁻¹ • dz₀‖ ≤ C_init * τ ^ 2 := by
  intro φ₀ φ₁ φ₂; have h0 : (0 : ℝ) ∈ Icc 0 t_bar := ⟨le_rfl, ht_bar.le⟩
  obtain ⟨Mu3, hlip_u2⟩ := exists_lipschitzOnWith_iteratedDerivWithin ht_bar (m := 2) hu_cd3
  obtain ⟨hBu_cd2, hBu_d1, hBu_d2⟩ := contDiffOn_two_apply_of_isSelfAdjoint hB ht_bar
    (hu_cd3.of_le (by norm_num)) huB hu'B hu''B hL_Bu2.continuousOn
  let Bu : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0
  have hL_Bu2' : LipschitzOnWith L_Bu2 (iteratedDerivWithin 2 Bu (Icc 0 t_bar)) (Icc 0 t_bar) :=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy ↦ by
      rw [hBu_d2 hx, hBu_d2 hy]; exact lipschitzOnWith_iff_dist_le_mul.mp hL_Bu2 x hx y hy)
  let C_bh := (1 / Real.sqrt mB) * (L_Bu2 : ℝ)
  let C_raw := (Mu3 : ℝ) + (L_Bu2 : ℝ) + C_bh + C_bh * t_bar + 1
  refine ⟨C_raw, by positivity, fun {τ} hτ hτ_le ↦ ?_⟩
  intro dz₀ hdzB; have hτ_mem : τ ∈ Icc 0 t_bar := ⟨hτ.le, hτ_le⟩
  have h_u := norm_taylorStepOne_sub_le ht_bar (hu_cd3.of_le (by norm_num)) hlip_u2 hτ hτ_le
  rw [← taylorStepOne_def] at h_u
  have hB_eq : B ⟨dz₀, hdzB⟩ = Bu τ - (Bu 0 + τ • derivWithin Bu (Icc 0 t_bar) 0 +
      (τ ^ 2 / 2) • iteratedDerivWithin 2 Bu (Icc 0 t_bar) 0) := by
    rw [hBu_d1 h0, hBu_d2 h0]; simp only [Bu, hτ_mem, h0, ↓reduceDIte]
    have hsub : (⟨dz₀, hdzB⟩ : B.domain) = ⟨u τ, huB τ hτ_mem⟩ -
        (⟨φ₀, huB 0 h0⟩ + τ • ⟨φ₁, hu'B 0 h0⟩ + (τ ^ 2 / 2) • ⟨φ₂, hu''B 0 h0⟩) :=
      Subtype.ext (by simp [dz₀, taylorStepOne_def, φ₀, φ₁, φ₂])
    rw [hsub, B.map_sub, B.map_add, B.map_add, B.map_smul, B.map_smul]
  have h_Bu : ‖B ⟨dz₀, hdzB⟩‖ ≤ (L_Bu2 : ℝ) * τ ^ 3 := by
    rw [hB_eq]; exact norm_taylorStepOne_sub_le ht_bar hBu_cd2 hL_Bu2' hτ hτ_le
  have h_Bh : ‖B.posRpow (1 / 2) ⟨dz₀, B.domain_le_posRpow_half hB hmB_pos hmB hdzB⟩‖ ≤
      C_bh * τ ^ 3 :=
    (norm_posRpow_half_le_one_div_sqrt_mul_norm hB hmB_pos hmB ⟨dz₀, hdzB⟩).trans
      ((mul_le_mul_of_nonneg_left h_Bu (by positivity)).trans_eq (by dsimp [C_bh]; ring))
  have h_div : ‖τ⁻¹ • dz₀‖ ≤ (Mu3 : ℝ) * τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left h_u (inv_nonneg.mpr hτ.le)).trans_eq (by field_simp [hτ.ne'])
  have h_Bh_sq : C_bh * τ ^ 3 ≤ (C_bh * t_bar) * τ ^ 2 := by
    rw [show C_bh * τ ^ 3 = C_bh * τ * τ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hτ_le (by dsimp [C_bh]; positivity)) (sq_nonneg τ)
  have hMu3_nn : (0 : ℝ) ≤ Mu3 := NNReal.coe_nonneg _
  have hLBu2_nn : (0 : ℝ) ≤ L_Bu2 := NNReal.coe_nonneg _
  have hCbh_nn : 0 ≤ C_bh := by dsimp [C_bh]; positivity
  refine ⟨h_u.trans (by
      dsimp [C_raw]; nlinarith [pow_nonneg hτ.le 3, mul_nonneg hCbh_nn ht_bar.le]),
    h_Bu.trans (by dsimp [C_raw]; nlinarith [pow_nonneg hτ.le 3, mul_nonneg hCbh_nn ht_bar.le]),
    h_Bh.trans (by dsimp [C_raw]; nlinarith [pow_nonneg hτ.le 3, mul_nonneg hCbh_nn ht_bar.le]),
    h_div.trans (by dsimp [C_raw]; nlinarith [sq_nonneg τ, mul_nonneg hCbh_nn ht_bar.le]),
    (add_le_add (h_Bh.trans h_Bh_sq) h_div).trans (by dsimp [C_raw]; nlinarith [sq_nonneg τ])⟩

end ResidualBounds

end Papers.arxiv_2201_12345

end
