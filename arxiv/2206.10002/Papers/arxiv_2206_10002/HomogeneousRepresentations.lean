module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Aydin, Nazim I. Mahmudov, "The
   $\mu$-neutral fractional multi-delayed differential equations", arXiv:2206.10002,
   https://arxiv.org/abs/2206.10002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10002.RepresentationTheorems
import Papers.arxiv_2206_10002.ConstHistoryContinuity
import Papers.arxiv_2206_10002.HomHistoryHelpers
import Papers.arxiv_2206_10002.SemilinearWellPosedness

/-!
# Homogeneous and Full Variation-of-Constants Theorems (Section 2.2)

Proves continuity of `constHistoryKernelSol` on $[-r, T]$ together with the repaired positive
homogeneous, constant-history, and three-term variation-of-constants solution theorems from Mustafa
Aydin and Nazim I. Mahmudov, *The $\mu$-neutral fractional multi-delayed differential equations*
(`arXiv:2206.10002v1`, `main.tex`, lines 305–463):

- `continuousOn_constHistoryKernelSol`: continuity of `constHistoryKernelSol A B F r μ α φ` on
  $[-r, T]$ for arbitrary $T \ge 0$, admissible fractional scales $\mu$, and **arbitrary
  noncommutative** operators $A_m, B, F_m$.
- `isLinearNeutralSol_const_history`: repaired **Corollary 5** (`main.tex:305-311`) for constant
  initial history $\varphi(t) \equiv v$, $F = 0$, affine scales $\mu$, arbitrary $T \ge 0$, and
  **arbitrary noncommutative** operators $A_m, B$.
- `isLinearNeutralSol_hom_history_of_const`, `isLinearNeutralSol_hom_history_of_le_delay`,
  `isLinearNeutralSol_hom_history_of_lt_delay`, & `isLinearNeutralSol_hom_history_of_zero_neutral`:
  repaired **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`) for `homHistoryKernelSol` on
  affine scales $\mu$, valid for constant history $\varphi \equiv v$ on arbitrary $T \ge 0$ and
  noncommutative $A_m, B, F_m$, for $C^1([-r, 0], E)$ history $\varphi$ when $T \le r_m$
  (including $T = r_m$) and noncommutative $A_m, B, F_m$, and for $C^1([-r, 0], E)$ history
  $\varphi$ on arbitrary $T \ge 0$ when $A = 0$.
- `isLinearNeutralSol_variationOfConstants_of_const`,
  `isLinearNeutralSol_variationOfConstants_of_le_delay`,
  `isLinearNeutralSol_variationOfConstants_of_lt_delay`,
  `isLinearNeutralSol_variationOfConstants_of_zero_neutral`,
  `isSemilinearNeutralSol_iff_variationOfConstants_of_const`,
  `isSemilinearNeutralSol_iff_variationOfConstants_of_le_delay`, &
  `isSemilinearNeutralSol_iff_variationOfConstants_of_zero_neutral`: repaired **Corollary 9**
  (`\label{soncor}`, `main.tex:456-463`) for linear and semilinear systems on affine scales $\mu$.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped ContDiff Topology

section HomogeneousAndFullRepresentations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompleteSpace E]

/-- Continuity on $[-r, T]$ of `constHistoryKernelSol A B F r μ α φ` for any continuous history
$\varphi \in C([-r, 0], E)$, any $T \ge 0$, any admissible fractional scale $\mu$, and **arbitrary
noncommutative** operators $A_m, B, F_m$. -/
theorem continuousOn_constHistoryKernelSol {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E}
    (hα0 : 0 < α) (hT : 0 ≤ T) (hμ : IsFractionalScale μ 0 T) (hr : ∀ m : Fin d, 0 < r m)
    (hφ : ContinuousOn φ (Icc (-delayRadius r) 0)) :
    ContinuousOn (constHistoryKernelSol A B F r μ α φ) (Icc (-delayRadius r) T) :=
  continuousOn_constHistoryKernelSol_aux A B F hα0 hT hμ hr hφ

/-- **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`, constant initial history on
arbitrary $[0, T]$): for any constant initial history $\varphi(t) \equiv v$, any $T \ge 0$, any
strictly increasing affine scale $\mu$, and **arbitrary noncommutative** operators $A_m, B, F_m$,
`homHistoryKernelSol A B F r μ α (fun _ ↦ v)` is an exact solution of the homogeneous linear
$\mu$-neutral fractional multi-delayed system on $[-r, T]$. -/
theorem isLinearNeutralSol_hom_history_of_const {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E)) (v : E)
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) :
    IsLinearNeutralSol α T μ r A B F (fun _ ↦ v) 0
      (homHistoryKernelSol A B F r μ α (fun _ ↦ v)) :=
  isLinearNeutralSol_hom_history_of_const_equiv A B F hα0 hα1 hT hμ hr contDiffOn_const
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ _ ↦ by rw [psiCaputoDeriv_const, map_zero]

/-- **Corollary 5** (`main.tex:305-311`, repaired for arbitrary $T \ge 0$ and arbitrary
noncommutative operators): for a constant initial history $\varphi(t) \equiv v$, $F = 0$, any
$T \ge 0$, any strictly increasing affine scale $\mu$, and **arbitrary noncommutative** operators
$A_m, B$, `constHistoryKernelSol A B 0 r μ α (fun _ ↦ v)` is an exact solution of the homogeneous
linear $\mu$-neutral fractional multi-delayed system on $[-r, T]$. -/
theorem isLinearNeutralSol_const_history {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ}
    (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (v : E)
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) :
    IsLinearNeutralSol α T μ r A B 0 (fun _ ↦ v) 0
      (constHistoryKernelSol A B 0 r μ α (fun _ ↦ v)) := by
  have hsol := isLinearNeutralSol_hom_history_of_const A B 0 v hα0 hα1 hT hμ hr
  have heq : homHistoryKernelSol A B 0 r μ α (fun _ ↦ v) =
      constHistoryKernelSol A B 0 r μ α (fun _ ↦ v) := by
    ext t; rw [homHistoryKernelSol_def]; split_ifs with ht <;> simp [psiCaputoDeriv_const]
  rwa [heq] at hsol

/-- **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`, repaired on `[0, T]` with
$T \le r_m$): for any $C^1([-r, 0], E)$ initial history $\varphi$ (including $\varphi(0) \ne 0$),
any strictly increasing affine scale $\mu$, and **arbitrary noncommutative** operators
$A_m, B, F_m$, `homHistoryKernelSol` is an exact solution of the homogeneous linear $\mu$-neutral
fractional multi-delayed system whenever $T \le r_m$ for all $m$. -/
theorem isLinearNeutralSol_hom_history_of_le_delay {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T ≤ r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    IsLinearNeutralSol α T μ r A B F φ 0 (homHistoryKernelSol A B F r μ α φ) :=
  isLinearNeutralSol_hom_history_of_le_delay_aux A B F hα0 hα1 hT hμ hr hTr hφ

/-- **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`, repaired on `[0, T]` with
$T < r_m$): for any $C^1([-r, 0], E)$ initial history $\varphi$ (including $\varphi(0) \ne 0$),
any strictly increasing affine scale $\mu$, and **arbitrary noncommutative** operators
$A_m, B, F_m$, `homHistoryKernelSol` is an exact solution of the homogeneous linear $\mu$-neutral
fractional multi-delayed system whenever $T < r_m$ for all $m$. -/
theorem isLinearNeutralSol_hom_history_of_lt_delay {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T < r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    IsLinearNeutralSol α T μ r A B F φ 0 (homHistoryKernelSol A B F r μ α φ) :=
  isLinearNeutralSol_hom_history_of_le_delay A B F hα0 hα1 hT hμ hr (fun m ↦ (hTr m).le) hφ

/-- **Theorem 8** (`\label{thmessential2}`, `main.tex:410-416`, repaired for non-neutral systems
$A = 0$ on arbitrary $[0, T]$): for any $C^1([-r, 0], E)$ initial history $\varphi$ (including
$\varphi(0) \ne 0$), any $T \ge 0$, any strictly increasing affine scale $\mu$, and **arbitrary
noncommutative** operators $B, F_m$, `homHistoryKernelSol 0 B F r μ α φ` is an exact solution of
the homogeneous linear $\mu$-fractional multi-delayed system. -/
theorem isLinearNeutralSol_hom_history_of_zero_neutral {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) :
    IsLinearNeutralSol α T μ r 0 B F φ 0 (homHistoryKernelSol 0 B F r μ α φ) :=
  isLinearNeutralSol_hom_history_of_const_equiv 0 B F hα0 hα1 hT hμ hr hφ
    (fun hs ↦ by
      rw [constHistoryKernelSol_of_nonneg 0 B F r μ hα0 hr φ hs,
        constHistoryKernelSol_of_nonneg 0 B F r μ hα0 hr (fun _ ↦ φ 0) hs])
    (fun t ht ↦ by
      simp [neutralDiff_def, constHistoryKernelSol_of_nonneg 0 B F r μ hα0 hr _ ht.1])
    (fun _ _ _ ↦ rfl)

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, constant initial history on arbitrary
$[0, T]$): the three-term variation-of-constants formula `variationOfConstantsSol` is an exact
solution of the nonhomogeneous linear $\mu$-neutral fractional multi-delayed system with constant
initial history $\varphi(t) \equiv v$ and continuous forcing $g$ on any strictly increasing affine
scale $\mu$, for **arbitrary noncommutative** operators $A_m, B, F_m$ and arbitrary $T \ge 0$. -/
theorem isLinearNeutralSol_variationOfConstants_of_const {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (v : E) {g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F (fun _ ↦ v) g
      (variationOfConstantsSol A B F r μ α (fun _ ↦ v) g) := by
  have hsum := isLinearNeutralSol_add_of_zero hα1 (hμ.isFractionalScale 0 T) (fun m ↦ (hr m).le)
    (isLinearNeutralSol_hom_history_of_const A B F v hα0 hα1 hT hμ hr)
    (isLinearNeutralSol_inhom_of_isAffineScale A B F hα0 hα1 hT hμ hr hg)
  rwa [add_zero, zero_add] at hsum

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, repaired on `[0, T]` with $T \le r_m$):
the three-term variation-of-constants formula `variationOfConstantsSol` is an exact solution of
the nonhomogeneous linear $\mu$-neutral fractional multi-delayed system with history $\varphi$
and continuous forcing $g$ on any strictly increasing affine scale $\mu$, for **arbitrary
noncommutative** operators $A_m, B, F_m$ whenever $T \le r_m$. -/
theorem isLinearNeutralSol_variationOfConstants_of_le_delay {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T ≤ r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F φ g (variationOfConstantsSol A B F r μ α φ g) := by
  have hsum := isLinearNeutralSol_add_of_zero hα1 (hμ.isFractionalScale 0 T) (fun m ↦ (hr m).le)
    (isLinearNeutralSol_hom_history_of_le_delay A B F hα0 hα1 hT hμ hr hTr hφ)
    (isLinearNeutralSol_inhom_of_isAffineScale A B F hα0 hα1 hT hμ hr hg)
  rwa [add_zero, zero_add] at hsum

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, repaired on `[0, T]` with $T < r_m$):
the three-term variation-of-constants formula `variationOfConstantsSol` is an exact solution of
the nonhomogeneous linear $\mu$-neutral fractional multi-delayed system with history $\varphi$
and continuous forcing $g$ on any strictly increasing affine scale $\mu$, for **arbitrary
noncommutative** operators $A_m, B, F_m$ whenever $T < r_m$. -/
theorem isLinearNeutralSol_variationOfConstants_of_lt_delay {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T < r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r A B F φ g (variationOfConstantsSol A B F r μ α φ g) :=
  isLinearNeutralSol_variationOfConstants_of_le_delay A B F hα0 hα1 hT hμ hr
    (fun m ↦ (hTr m).le) hφ hg

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, repaired for non-neutral systems
$A = 0$ on arbitrary $[0, T]$): `variationOfConstantsSol 0 B F r μ α φ g` is an exact solution
of the nonhomogeneous linear $\mu$-fractional multi-delayed system with history $\varphi$ and
continuous forcing $g$ on any strictly increasing affine scale $\mu$, for **arbitrary
noncommutative** operators $B, F_m$. -/
theorem isLinearNeutralSol_variationOfConstants_of_zero_neutral {α T : ℝ} {μ : ℝ → ℝ} {d : ℕ}
    {r : Fin d → ℝ} (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ g : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0)) (hg : ContinuousOn g (Icc 0 T)) :
    IsLinearNeutralSol α T μ r 0 B F φ g (variationOfConstantsSol 0 B F r μ α φ g) := by
  have hsum := isLinearNeutralSol_add_of_zero hα1 (hμ.isFractionalScale 0 T) (fun m ↦ (hr m).le)
    (isLinearNeutralSol_hom_history_of_zero_neutral B F hα0 hα1 hT hμ hr hφ)
    (isLinearNeutralSol_inhom_of_isAffineScale 0 B F hα0 hα1 hT hμ hr hg)
  rwa [add_zero, zero_add] at hsum

private lemma isSemilinearNeutralSol_iff_variationOfConstants_of_linearSol {α T : ℝ}
    {μ : ℝ → ℝ} {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E)
    (F : Fin d → (E →L[ℝ] E)) {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ_scale : IsFractionalScale μ 0 T)
    (hr : ∀ m : Fin d, 0 < r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw_cont : ContinuousOn w (Icc (-delayRadius r) T))
    (hvoc_fn : ContinuousOn (fun s ↦ g s (w s)) (Icc 0 T) →
      IsLinearNeutralSol α T μ r A B F φ (fun s ↦ g s (w s))
        (variationOfConstantsSol A B F r μ α φ (fun s ↦ g s (w s)))) :
    IsSemilinearNeutralSol α T μ r A B F φ g w ↔
      EqOn w (variationOfConstantsSol A B F r μ α φ (fun s ↦ g s (w s)))
        (Icc (-delayRadius r) T) := by
  have hr_nn := fun m ↦ (hr m).le
  have hg_w : ContinuousOn (fun s ↦ g s (w s)) (Icc 0 T) :=
    hg.comp (continuousOn_id.prodMk (hw_cont.mono (Icc_subset_Icc_left
      (neg_nonpos.mpr (delayRadius_nonneg r))))) fun _ hs ↦ ⟨hs, mem_univ _⟩
  have hvoc := hvoc_fn hg_w
  have h_lin_iff :
      IsLinearNeutralSol α T μ r A B F φ (fun s ↦ g s (w s)) w ↔
        IsSemilinearNeutralSol α T μ r A B F φ g w := by
    rw [isLinearNeutralSol_iff, isSemilinearNeutralSol_iff]
    simp only [neutralLinearRhs_def, neutralSemilinearRhs_def]
  constructor
  · intro hw
    exact eqOn_linearNeutralSol hα0 hα1 hT hμ_scale hr hg_w (h_lin_iff.mpr hw) hvoc
  · intro heq
    refine h_lin_iff.mp ?_
    rw [isLinearNeutralSol_iff_volterra hα0 hα1 hμ_scale hr_nn hg_w] at hvoc ⊢
    refine ⟨hw_cont, fun t ht ↦ (heq (Icc_subset_Icc_right hT ht)).trans (hvoc.2.1 ht),
      fun t ht ↦ ?_⟩
    rw [neutralDiff_congr_on A hr_nn heq ht,
      neutralDiff_congr_on A hr_nn heq (left_mem_Icc.mpr hT), hvoc.2.2 t ht]
    refine congrArg _ (psiRiemannLiouvilleIntegral_congr fun s hs ↦ ?_)
    simp only [neutralLinearRhs_def]
    rw [heq ⟨(neg_nonpos.mpr (delayRadius_nonneg r)).trans hs.1.le, hs.2.le.trans ht.2⟩]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [heq ⟨by linarith [hs.1, le_delayRadius r m], by linarith [hs.2.le.trans ht.2, hr m]⟩]

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, semilinear fixed-point equivalence on
$C([-r, T], E)$ for constant initial history $\varphi(t) \equiv v$ on arbitrary $[0, T]$): a
continuous trajectory $w \in C([-r, T], E)$ solves the semilinear system on $[-r, T]$ with
constant history $v$ if and only if $w$ agrees on $[-r, T]$ with the three-term
variation-of-constants integral operator
`variationOfConstantsSol A B F r μ α (fun _ ↦ v) (fun s ↦ g s (w s))`. -/
theorem isSemilinearNeutralSol_iff_variationOfConstants_of_const {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    (v : E) {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m)
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw_cont : ContinuousOn w (Icc (-delayRadius r) T)) :
    IsSemilinearNeutralSol α T μ r A B F (fun _ ↦ v) g w ↔
      EqOn w (variationOfConstantsSol A B F r μ α (fun _ ↦ v) (fun s ↦ g s (w s)))
        (Icc (-delayRadius r) T) :=
  isSemilinearNeutralSol_iff_variationOfConstants_of_linearSol A B F hα0 hα1 hT
    (hμ.isFractionalScale 0 T) hr hg hw_cont fun hg_w ↦
      isLinearNeutralSol_variationOfConstants_of_const A B F v hα0 hα1 hT hμ hr hg_w

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, semilinear fixed-point equivalence on
$C([-r, T], E)$ for $T \le r_m$): a continuous trajectory $w \in C([-r, T], E)$ solves the
semilinear system on $[-r, T]$ if and only if $w$ agrees on $[-r, T]$ with the three-term
variation-of-constants integral operator
`variationOfConstantsSol A B F r μ α φ (fun s ↦ g s (w s))`. -/
theorem isSemilinearNeutralSol_iff_variationOfConstants_of_le_delay {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (A : Fin d → (E →L[ℝ] E)) (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m) (hTr : ∀ m : Fin d, T ≤ r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw_cont : ContinuousOn w (Icc (-delayRadius r) T)) :
    IsSemilinearNeutralSol α T μ r A B F φ g w ↔
      EqOn w (variationOfConstantsSol A B F r μ α φ (fun s ↦ g s (w s)))
        (Icc (-delayRadius r) T) :=
  isSemilinearNeutralSol_iff_variationOfConstants_of_linearSol A B F hα0 hα1 hT
    (hμ.isFractionalScale 0 T) hr hg hw_cont fun hg_w ↦
      isLinearNeutralSol_variationOfConstants_of_le_delay A B F hα0 hα1 hT hμ hr hTr hφ hg_w

/-- **Corollary 9** (`\label{soncor}`, `main.tex:456-463`, semilinear fixed-point equivalence on
$C([-r, T], E)$ for $A = 0$ on arbitrary $[0, T]$): a continuous trajectory $w \in C([-r, T], E)$
solves the semilinear system on $[-r, T]$ if and only if $w$ agrees on $[-r, T]$ with the
three-term variation-of-constants integral operator
`variationOfConstantsSol 0 B F r μ α φ (fun s ↦ g s (w s))`. -/
theorem isSemilinearNeutralSol_iff_variationOfConstants_of_zero_neutral {α T : ℝ} {μ : ℝ → ℝ}
    {d : ℕ} {r : Fin d → ℝ} (B : E →L[ℝ] E) (F : Fin d → (E →L[ℝ] E))
    {φ : ℝ → E} {g : ℝ → E → E} {w : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (hμ : IsAffineScale μ)
    (hr : ∀ m : Fin d, 0 < r m)
    (hφ : ContDiffOn ℝ 1 φ (Icc (-delayRadius r) 0))
    (hg : ContinuousOn (fun p : ℝ × E ↦ g p.1 p.2) (Icc 0 T ×ˢ univ))
    (hw_cont : ContinuousOn w (Icc (-delayRadius r) T)) :
    IsSemilinearNeutralSol α T μ r 0 B F φ g w ↔
      EqOn w (variationOfConstantsSol 0 B F r μ α φ (fun s ↦ g s (w s)))
        (Icc (-delayRadius r) T) :=
  isSemilinearNeutralSol_iff_variationOfConstants_of_linearSol 0 B F hα0 hα1 hT
    (hμ.isFractionalScale 0 T) hr hg hw_cont fun hg_w ↦
      isLinearNeutralSol_variationOfConstants_of_zero_neutral B F hα0 hα1 hT hμ hr hφ hg_w

end HomogeneousAndFullRepresentations

end

end Papers.arxiv_2206_10002
