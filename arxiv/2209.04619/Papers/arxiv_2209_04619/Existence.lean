module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Calamai, Gennaro Infante, "On
   fourth order retarded equations with functional boundary conditions: a unified approach",
   arXiv:2209.04619, https://arxiv.org/abs/2209.04619, DOI:
   https://doi.org/10.3934/dcdss.2023006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04619.GreenOperator

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Perturbed Hammerstein Equivalence and Existence of Positive Solutions

This module formalizes the perturbed Hammerstein operator
$\mathcal{F}_j u(t) = \int_0^1 k_j(t, s) H(t) F(s, u_s)\,ds + H(t)\gamma_{j, 3}(t) B[u]$, its
equivalence with the fourth-order retarded functional boundary value problem (FBVP)
$u^{(4)}(t) + \lambda F(t, u_t) = 0$ on $[0, 1]$, $u = \psi$ on $[-r, 0]$,
$u^{(j)}(1) = \lambda B[u]$ for every $j \in \{0, 1, 2, 3\}$, compactness of $\mathcal{F}_j$
via Arzelà--Ascoli in $C^2([-r, 1], \mathbb{R})$, and the main existence theorem
(Theorem 3.2, , unified across $j = 0, 1, 2, 3$ in Section 3.1) of A. Calamai
and G. Infante, *On fourth order retarded equations with functional boundary conditions: a
unified approach* (`arXiv:2209.04619`).

## Main declarations

* `SolvesCaratheodoryFBVP`, `SolvesClassicalFBVP`,
  `SolvesClassicalFBVP.solvesCaratheodoryFBVP`: Carathéodory ($W^{4,1}$) and classical ($C^4$)
  solution predicates for the fourth-order retarded FBVP across $j \in \{0, 1, 2, 3\}$.
* `hammersteinIntegralOp`, `hammersteinIntegralOp_apply`,
  `hammersteinIntegralOp_mem_delayZeroCone`, `continuous_hammersteinIntegralOp`,
  `isCompact_closure_image_hammersteinIntegralOp`: the Hammerstein integral operator in
  $C^2([-r, 1], \mathbb{R})$, cone invariance, global continuity, and Arzelà--Ascoli compactness.
* `boundaryPerturbationOp`, `perturbedHammersteinOp`, `perturbedHammersteinOp_mem_delayZeroCone`,
  `continuousOn_perturbedHammersteinOp`, `isCompact_closure_image_perturbedHammersteinOp`: the
  rank-one boundary perturbation and full perturbed Hammerstein operator $\mathcal{F}_j$.
* `solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp`,
  `solvesClassicalFBVP_of_eq_add_smul_perturbedHammersteinOp`: equivalence between the fourth-order
  retarded FBVP and the perturbed Hammerstein fixed-point equation
  $u = \widehat\psi_j + \lambda \mathcal{F}_j u$.
* `exists_pos_eigenvalue_fourthOrderFBVP`, `exists_pos_classical_fourthOrderFBVP`: main existence
  theorems (Theorem 3.2 / Section 3.1) producing $(\lambda_\rho, u_\rho) \in (0, \infty) \times
  \partial K_{\widehat\psi_j, \rho}$ solving the FBVP with $u_\rho \ge 0$ on $[-r, 1]$.

## Source correspondence

Corresponds to `main.tex`:
* **Section 3** (lines 286–360, , , ):
  perturbed Hammerstein equation, compactness proof, boundary lower bound, and Theorem 3.2.
* **Section 3.1** (lines 362–553): unified formulation across $j \in \{0, 1, 2, 3\}$.

## Formalization Notes

* Uses the repaired $j = 1$ boundary polynomial $\gamma_{1, 3}(t) = \frac{1}{3} t^3$ and repaired
  $j = 2$ Green's kernel upper branch $\frac{1}{6} t^3 (1 - s)$ from `GreenKernels.lean`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2209_04619

/-! ### Solution predicates for the fourth-order retarded FBVP -/

section SolutionPredicates

/-- Carathéodory solution predicate for the fourth-order retarded FBVP
$u^{(4)}(t) + \lambda F(t, u_t) = 0$ a.e. on $(0, 1)$, $u(t) = \psi(t)$ on $[-r, 0]$, and
$u^{(j)}(1) = \lambda B[u]$ for $j \in \{0, 1, 2, 3\}$ and $r > 0$. -/
def SolvesCaratheodoryFBVP (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ)
    (F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ)
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (lam : ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ) : Prop :=
  ContDiffOn ℝ 3 u.extend (Set.Icc 0 1) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 u.extend (Set.Icc 0 1)) 0 1 ∧
    (∀ᵐ t : ℝ, ∀ ht : t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin 3 u.extend (Set.Icc 0 1))
        (-lam * F ⟨t, Set.Ioo_subset_Icc_self ht⟩
          (retardedSegment hr u ⟨t, Set.Ioo_subset_Icc_self ht⟩)) t) ∧
    ContDiffIcc.restrictCLM (by linarith [hr] : -r ≤ -r) zero_le_one u = ψ ∧
    iteratedDerivWithin j u.extend (Set.Icc 0 1) 1 = lam * B u

/-- Classical $C^4([0, 1], \mathbb{R})$ solution predicate for the fourth-order retarded FBVP
$u^{(4)}(t) + \lambda F(t, u_t) = 0$ everywhere on $[0, 1]$, $u(t) = \psi(t)$ on $[-r, 0]$, and
$u^{(j)}(1) = \lambda B[u]$ for $j \in \{0, 1, 2, 3\}$ and $r > 0$. -/
def SolvesClassicalFBVP (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (ψ : ContDiffIcc 2 (-r) 0 ℝ)
    (F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ)
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (lam : ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ) : Prop :=
  ContDiffOn ℝ 4 u.extend (Set.Icc 0 1) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      iteratedDerivWithin 4 u.extend (Set.Icc 0 1) t +
        lam * F ⟨t, ht⟩ (retardedSegment hr u ⟨t, ht⟩) = 0) ∧
    ContDiffIcc.restrictCLM (by linarith [hr] : -r ≤ -r) zero_le_one u = ψ ∧
    iteratedDerivWithin j u.extend (Set.Icc 0 1) 1 = lam * B u

/-- Every classical $C^4$ solution of the retarded FBVP with jointly continuous $F$ is also a
Carathéodory solution. -/
theorem SolvesClassicalFBVP.solvesCaratheodoryFBVP {j : Fin 4} {r : ℝ} {hr : 0 < r}
    {ψ : ContDiffIcc 2 (-r) 0 ℝ}
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    {B : ContDiffIcc 2 (-r) 1 ℝ → ℝ}
    {lam : ℝ} {u : ContDiffIcc 2 (-r) 1 ℝ}
    (hsol : SolvesClassicalFBVP j hr ψ F B lam u)
    (hF_cont : Continuous (Function.uncurry F)) :
    SolvesCaratheodoryFBVP j hr ψ F B lam u := by
  obtain ⟨hu4, hode, hinit, hbc⟩ := hsol
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ F s (retardedSegment hr u s)
  have hg_cont : Continuous g :=
    hF_cont.comp (continuous_id.prodMk (continuous_retardedSegment hr u))
  have hdiff3 : DifferentiableOn ℝ (iteratedDerivWithin 3 u.extend (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hu4.differentiableOn_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) < 4)
      (uniqueDiffOn_Icc zero_lt_one)
  have hd3 : ∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      HasDerivAt (iteratedDerivWithin 3 u.extend (Set.Icc 0 1))
        (-lam * g ⟨t, Set.Ioo_subset_Icc_self ht⟩) t := fun t ht ↦ by
    have hda : DifferentiableAt ℝ (iteratedDerivWithin 3 u.extend (Set.Icc 0 1)) t :=
      (hdiff3 t (Set.Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have h4eq : deriv (iteratedDerivWithin 3 u.extend (Set.Icc 0 1)) t =
        -lam * g ⟨t, Set.Ioo_subset_Icc_self ht⟩ := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), ← iteratedDerivWithin_succ,
        show (3 + 1 : ℕ) = 4 from rfl]
      linarith [hode t (Set.Ioo_subset_Icc_self ht)]
    exact h4eq ▸ hda.hasDerivAt
  have hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin 3 u.extend (Set.Icc 0 1)) 0 1 := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      (f' := fun t ↦ -lam * g (Set.projIcc 0 1 zero_le_one t)) ?_ countable_empty
      (fun t ht ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
        simpa [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht.1)] using hd3 t ht.1)
      (((hg_cont.comp continuous_projIcc).const_mul (-lam)).intervalIntegrable 0 1)
    rw [uIcc_of_le zero_le_one]
    exact hu4.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  exact ⟨hu4.of_le (by norm_num), hac, Eventually.of_forall fun t ht ↦ hd3 t ht, hinit, hbc⟩

end SolutionPredicates

/-! ### Hammerstein integral operator and boundary perturbation operator -/

section HammersteinOperator

private noncomputable def nemytskiiSlice {r : ℝ} (hr : 0 < r)
    (F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ)
    (u : ContDiffIcc 2 (-r) 1 ℝ) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  F s (retardedSegment hr u s)

private noncomputable def hammersteinRightPiece (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    ContDiffIcc 2 0 1 ℝ :=
  ContDiffIcc.ofContDiffOn _
    ((contDiffOn_three_greenIntegral j (hF.integrable_comp hr u)).of_le (by norm_num))

private lemma hammersteinRightPiece_match (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ) (m : Fin 3) :
    (0 : ContDiffIcc 2 (-r) 0 ℝ).derivMap m ⟨0, ⟨by linarith, le_rfl⟩⟩ =
      (hammersteinRightPiece j hr hF u).derivMap m ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  rw [ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply, hammersteinRightPiece,
    ContDiffIcc.ofContDiffOn_derivMap_apply]
  have hint := hF.integrable_comp hr u
  fin_cases m
  · simp [greenIntegral_zero]
  · exact (iteratedDerivWithin_one_greenIntegral_zero j hint).symm
  · exact (iteratedDerivWithin_two_greenIntegral_zero j hint).symm

/-- The Hammerstein integral operator
$(T_j u)(t) = \int_0^1 k_j(t, s) H(t) F(s, u_s)\,ds$ in $C^2([-r, 1], \mathbb{R})$ constructed by
gluing $0$ on $[-r, 0]$ with `greenIntegral j (fun s ↦ F s u_s)` on $[0, 1]$. -/
noncomputable def hammersteinIntegralOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    ContDiffIcc 2 (-r) 1 ℝ :=
  ContDiffIcc.glue (by linarith [hr] : -r < 0) zero_lt_one 0
    (hammersteinRightPiece j hr hF u) (hammersteinRightPiece_match j hr hF u)

/-- Pointwise integral evaluation of `hammersteinIntegralOp` on $[-r, 1]$. -/
@[simp, grind =]
theorem hammersteinIntegralOp_apply (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (x : Set.Icc (-r) 1) :
    hammersteinIntegralOp j hr hF u x =
      ∫ s : Set.Icc (0 : ℝ) 1,
        greenKernel j x.1 s.1 * heaviside x.1 * F s (retardedSegment hr u s) := by
  by_cases hx : x.1 ≤ 0
  · rw [hammersteinIntegralOp, ContDiffIcc.glue_apply_left _ _ _ _ _ x hx, ContDiffIcc.zero_apply]
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · symm
      exact integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
        simp [hx0, greenKernel_zero_left j s.2.1])
    · simp [heaviside_of_neg hx0]
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    rw [hammersteinIntegralOp, ContDiffIcc.glue_apply_right _ _ _ _ _ x hx0,
      hammersteinRightPiece, ContDiffIcc.ofContDiffOn_apply, greenIntegral_def,
      heaviside_of_nonneg hx0]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

/-- For every $u \in C^2([-r, 1], \mathbb{R})$, `hammersteinIntegralOp j hr hF u` belongs to the
cone `delayZeroCone r`. -/
theorem hammersteinIntegralOp_mem_delayZeroCone (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    hammersteinIntegralOp j hr hF u ∈ delayZeroCone r := by
  rw [mem_delayZeroCone_iff_restrict_eq_zero hr]
  refine ⟨fun x ↦ ?_, ContDiffIcc.restrictCLM_glue_left _ _ _ _ _⟩
  rw [hammersteinIntegralOp_apply]
  by_cases hx : 0 ≤ x.1
  · refine integral_nonneg fun s ↦
      mul_nonneg
        (mul_nonneg (greenKernel_nonneg j ⟨hx, x.2.2⟩ s.2)
          (by rw [heaviside_of_nonneg hx]; exact zero_le_one))
        (hF.nonneg s _)
  · simp [heaviside_of_neg (not_le.mp hx)]

/-- On $[0, 1]$, `(hammersteinIntegralOp j hr hF u).extend` agrees with
`greenIntegral j (fun s ↦ F s (retardedSegment hr u s))`. -/
theorem eqOn_extend_hammersteinIntegralOp_Icc_zero_one (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    Set.EqOn (hammersteinIntegralOp j hr hF u).extend
      (greenIntegral j (fun s ↦ F s (retardedSegment hr u s))) (Set.Icc 0 1) := by
  intro t ht
  rw [(hammersteinIntegralOp j hr hF u).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
    hammersteinIntegralOp_apply, heaviside_of_nonneg ht.1, greenIntegral_def]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

private lemma hammersteinIntegralOp_derivMap_apply_of_nonpos (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (m : Fin 3) {x : Set.Icc (-r) 1} (hx : x.1 ≤ 0) :
    (hammersteinIntegralOp j hr hF u).derivMap m x = 0 := by
  rw [hammersteinIntegralOp, ContDiffIcc.glue_derivMap_apply_left _ _ _ _ _ m x hx,
    ContDiffIcc.derivMap_zero, ContinuousMap.zero_apply]

private lemma hammersteinIntegralOp_derivMap_apply_of_nonneg (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (m : Fin 3) {x : Set.Icc (-r) 1} (hx : 0 ≤ x.1) :
    (hammersteinIntegralOp j hr hF u).derivMap m x =
      iteratedDerivWithin m (greenIntegral j (fun s ↦ F s (retardedSegment hr u s)))
        (Set.Icc 0 1) x.1 := by
  rw [hammersteinIntegralOp, ContDiffIcc.glue_derivMap_apply_right _ _ _ _ _ m x hx,
    hammersteinRightPiece, ContDiffIcc.ofContDiffOn_derivMap_apply]

private lemma boundaryCoeff_le_one (j : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    boundaryCoeff j s ≤ 1 := by
  have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs1 : 1 - s ≤ 1 := by linarith [hs.1]
  fin_cases j
  · simpa using pow_le_one₀ hs0 hs1 (n := 3)
  · simpa using pow_le_one₀ hs0 hs1 (n := 2)
  · simpa using hs1
  · simp

private lemma greenKernel_le_one (j : Fin 4) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenKernel j t s ≤ 1 := by
  rw [greenKernel_eq_sub_max_pow]
  have h1 : t ^ 3 * boundaryCoeff j s ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ ht.1 ht.2) (boundaryCoeff_le_one j hs)
      (boundaryCoeff_nonneg j hs) zero_le_one
  have h2 : 0 ≤ max (t - s) 0 ^ 3 := pow_nonneg (le_max_right _ _) 3
  linarith

private lemma abs_deriv1_kernel_le_one (j : Fin 4) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |(t ^ 2 * boundaryCoeff j s - max (t - s) 0 ^ 2) / 2| ≤ 1 := by
  have ha : 0 ≤ t ^ 2 * boundaryCoeff j s :=
    mul_nonneg (sq_nonneg t) (boundaryCoeff_nonneg j hs)
  have ha1 : t ^ 2 * boundaryCoeff j s ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ ht.1 ht.2) (boundaryCoeff_le_one j hs)
      (boundaryCoeff_nonneg j hs) zero_le_one
  have hb : 0 ≤ max (t - s) 0 ^ 2 := sq_nonneg _
  have hts : max (t - s) 0 ≤ 1 := max_le (by linarith [ht.2, hs.1]) zero_le_one
  have hb1 : max (t - s) 0 ^ 2 ≤ 1 := pow_le_one₀ (le_max_right _ _) hts
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (div_le_one (by norm_num)).mpr ?_
  rw [abs_le]
  constructor <;> linarith

private lemma abs_deriv2_kernel_le_one (j : Fin 4) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |t * boundaryCoeff j s - max (t - s) 0| ≤ 1 := by
  have ha : 0 ≤ t * boundaryCoeff j s := mul_nonneg ht.1 (boundaryCoeff_nonneg j hs)
  have ha1 : t * boundaryCoeff j s ≤ 1 := by
    simpa only [mul_one] using mul_le_mul ht.2 (boundaryCoeff_le_one j hs)
      (boundaryCoeff_nonneg j hs) zero_le_one
  have hb : 0 ≤ max (t - s) 0 := le_max_right _ _
  have hb1 : max (t - s) 0 ≤ 1 := max_le (by linarith [ht.2, hs.1]) zero_le_one
  rw [abs_le]
  constructor <;> linarith

private lemma norm_hammersteinIntegralOp_sub_le (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (u v : ContDiffIcc 2 (-r) 1 ℝ) :
    ‖hammersteinIntegralOp j hr hF u - hammersteinIntegralOp j hr hF v‖ ≤
      ∫ s : Set.Icc (0 : ℝ) 1, |F s (retardedSegment hr u s) - F s (retardedSegment hr v s)| := by
  have hu_int := hF.integrable_comp hr u
  have hv_int := hF.integrable_comp hr v
  have hdiff_int : Integrable
      (fun s : Set.Icc (0 : ℝ) 1 ↦ |F s (retardedSegment hr u s) - F s (retardedSegment hr v s)|)
      volume := (hu_int.sub hv_int).norm
  have hrhs_nn : 0 ≤ ∫ s : Set.Icc (0 : ℝ) 1,
      |F s (retardedSegment hr u s) - F s (retardedSegment hr v s)| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg hrhs_nn]
  intro m
  rw [ContinuousMap.norm_le _ hrhs_nn]
  intro x
  rw [ContDiffIcc.derivMap_sub, ContinuousMap.sub_apply, Real.norm_eq_abs]
  by_cases hx : x.1 ≤ 0
  · rw [hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u m hx,
      hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF v m hx, sub_self, abs_zero]
    exact hrhs_nn
  · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
    have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, x.2.2⟩
    rw [hammersteinIntegralOp_derivMap_apply_of_nonneg j hr hF u m hx0,
      hammersteinIntegralOp_derivMap_apply_of_nonneg j hr hF v m hx0]
    fin_cases m
    · dsimp only
      rw [iteratedDerivWithin_zero, iteratedDerivWithin_zero,
        greenIntegral_def, greenIntegral_def]
      have hk_cont : Continuous (fun s : ℝ ↦ greenKernel j x.1 s) :=
        (continuous_greenKernel j).comp (continuous_const.prodMk continuous_id)
      obtain ⟨M, hM⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
        Set.univ_nonempty (hk_cont.comp continuous_subtype_val).norm.continuousOn
      have h1 := hu_int.bdd_mul (hk_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      have h2 := hv_int.bdd_mul (hk_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      dsimp only [Function.comp_apply] at h1 h2
      rw [← integral_sub h1 h2]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (h1.sub h2).norm hdiff_int fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (greenKernel_nonneg j hxIcc s.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (greenKernel_le_one j hxIcc s.2)
    · dsimp only
      rw [iteratedDerivWithin_one_greenIntegral j hu_int hxIcc,
        iteratedDerivWithin_one_greenIntegral j hv_int hxIcc]
      let φ : ℝ → ℝ := fun s ↦ (x.1 ^ 2 * boundaryCoeff j s - max (x.1 - s) 0 ^ 2) / 2
      have hφ_cont : Continuous φ :=
        (((continuous_const.mul (continuous_boundaryCoeff j)).sub
          (((continuous_const.sub continuous_id).max continuous_const).pow 2)).div_const 2)
      obtain ⟨M, hM⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
        Set.univ_nonempty (hφ_cont.comp continuous_subtype_val).norm.continuousOn
      have h1 := hu_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      have h2 := hv_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      dsimp only [φ, Function.comp_apply] at h1 h2
      rw [← integral_sub h1 h2]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (h1.sub h2).norm hdiff_int fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv1_kernel_le_one j hxIcc s.2)
    · dsimp only
      rw [iteratedDerivWithin_two_greenIntegral j hu_int hxIcc,
        iteratedDerivWithin_two_greenIntegral j hv_int hxIcc]
      let φ : ℝ → ℝ := fun s ↦ x.1 * boundaryCoeff j s - max (x.1 - s) 0
      have hφ_cont : Continuous φ :=
        (continuous_const.mul (continuous_boundaryCoeff j)).sub
          ((continuous_const.sub continuous_id).max continuous_const)
      obtain ⟨M, hM⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
        Set.univ_nonempty (hφ_cont.comp continuous_subtype_val).norm.continuousOn
      have h1 := hu_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      have h2 := hv_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ hM.2 (Set.mem_univ s))
      dsimp only [φ, Function.comp_apply] at h1 h2
      rw [← integral_sub h1 h2]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (h1.sub h2).norm hdiff_int fun s ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv2_kernel_le_one j hxIcc s.2)

/-- Global continuity of `hammersteinIntegralOp j hr hF` on $C^2([-r, 1], \mathbb{R})$. -/
theorem continuous_hammersteinIntegralOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) :
    Continuous (hammersteinIntegralOp j hr hF) := by
  refine SeqContinuous.continuous fun uSeq u huSeq ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_hammersteinIntegralOp_sub_le j hr hF (uSeq n) u) ?_
  exact hF.tendsto_integral_abs_sub_of_tendsto hr huSeq

/-- Arzelà--Ascoli precompactness of the image of any bounded subset of
$C^2([-r, 1], \mathbb{R})$ under `hammersteinIntegralOp j hr hF`. -/
theorem isCompact_closure_image_hammersteinIntegralOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F)
    {S : Set (ContDiffIcc 2 (-r) 1 ℝ)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (hammersteinIntegralOp j hr hF '' S)) := by
  obtain ⟨R_raw, hR_raw⟩ := isBounded_iff_forall_norm_le.mp hS
  let R : ℝ := max R_raw 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R_raw 1)
  obtain ⟨M, hM_nn, hM_ae⟩ := hF.exists_ae_const_bound hR_pos
  refine ContDiffIcc.isCompact_closure_of_bounded_lipschitz_topDeriv
    ⟨M, ?_⟩ ⟨⟨2 * M, by positivity⟩, ?_⟩
  · rintro _ ⟨u, huS, rfl⟩
    have huR : ‖u‖ ≤ R := (hR_raw u huS).trans (le_max_left R_raw 1)
    have hu_int := hF.integrable_comp hr u
    have hF_le : ∀ᵐ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s) ≤ M := by
      filter_upwards [hM_ae] with s hs
      exact hs _ ((norm_retardedSegment_le hr u s).trans huR)
    have hM_int : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ M) volume := integrable_const M
    have hF_int_le : (∫ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s)) ≤ M := by
      calc ∫ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s)
          ≤ ∫ _ : Set.Icc (0 : ℝ) 1, M := integral_mono_ae hu_int hM_int hF_le
        _ = M := by simp
    rw [ContDiffIcc.norm_eq_pi_norm, pi_norm_le_iff_of_nonneg hM_nn]
    intro m
    rw [ContinuousMap.norm_le _ hM_nn]
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x.1 ≤ 0
    · rw [hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u m hx, abs_zero]
      exact hM_nn
    · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
      have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, x.2.2⟩
      rw [hammersteinIntegralOp_derivMap_apply_of_nonneg j hr hF u m hx0]
      fin_cases m
      · dsimp only
        rw [iteratedDerivWithin_zero, greenIntegral_def]
        have hk_cont : Continuous (fun s : ℝ ↦ greenKernel j x.1 s) :=
          (continuous_greenKernel j).comp (continuous_const.prodMk continuous_id)
        obtain ⟨C0, hC0⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hk_cont.comp continuous_subtype_val).norm.continuousOn
        have hint1 := hu_int.bdd_mul (hk_cont.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC0.2 (Set.mem_univ s))
        rw [abs_of_nonneg (integral_nonneg fun s ↦
          mul_nonneg (greenKernel_nonneg j hxIcc s.2) (hF.nonneg s _))]
        exact (integral_mono hint1 hu_int fun s ↦
          mul_le_of_le_one_left (hF.nonneg s _) (greenKernel_le_one j hxIcc s.2)).trans hF_int_le
      · dsimp only
        rw [iteratedDerivWithin_one_greenIntegral j hu_int hxIcc]
        let φ : ℝ → ℝ := fun s ↦ (x.1 ^ 2 * boundaryCoeff j s - max (x.1 - s) 0 ^ 2) / 2
        have hφ_cont : Continuous φ :=
          (((continuous_const.mul (continuous_boundaryCoeff j)).sub
            (((continuous_const.sub continuous_id).max continuous_const).pow 2)).div_const 2)
        obtain ⟨C1, hC1⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hφ_cont.comp continuous_subtype_val).norm.continuousOn
        have hint1 := hu_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC1.2 (Set.mem_univ s))
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono hint1.norm hu_int fun s ↦ ?_).trans hF_int_le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.nonneg s _)]
        exact mul_le_of_le_one_left (hF.nonneg s _) (abs_deriv1_kernel_le_one j hxIcc s.2)
      · dsimp only
        rw [iteratedDerivWithin_two_greenIntegral j hu_int hxIcc]
        let φ : ℝ → ℝ := fun s ↦ x.1 * boundaryCoeff j s - max (x.1 - s) 0
        have hφ_cont : Continuous φ :=
          (continuous_const.mul (continuous_boundaryCoeff j)).sub
            ((continuous_const.sub continuous_id).max continuous_const)
        obtain ⟨C2, hC2⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hφ_cont.comp continuous_subtype_val).norm.continuousOn
        have hint1 := hu_int.bdd_mul (hφ_cont.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC2.2 (Set.mem_univ s))
        refine (norm_integral_le_integral_norm _).trans
          ((integral_mono hint1.norm hu_int fun s ↦ ?_).trans hF_int_le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF.nonneg s _)]
        exact mul_le_of_le_one_left (hF.nonneg s _) (abs_deriv2_kernel_le_one j hxIcc s.2)
  · rintro _ ⟨u, huS, rfl⟩
    have huR : ‖u‖ ≤ R := (hR_raw u huS).trans (le_max_left R_raw 1)
    have hu_int := hF.integrable_comp hr u
    have hF_le : ∀ᵐ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s) ≤ M := by
      filter_upwards [hM_ae] with s hs
      exact hs _ ((norm_retardedSegment_le hr u s).trans huR)
    have hM_int : Integrable (fun _ : Set.Icc (0 : ℝ) 1 ↦ M) volume := integrable_const M
    have hF_int_le : (∫ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s)) ≤ M := by
      calc ∫ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s)
          ≤ ∫ _ : Set.Icc (0 : ℝ) 1, M := integral_mono_ae hu_int hM_int hF_le
        _ = M := by simp
    have hlip_seg : ∀ (y₁ y₂ : Set.Icc (0 : ℝ) 1),
        dist ((hammersteinIntegralOp j hr hF u).derivMap 2
            ⟨y₁.1, ⟨by linarith [hr, y₁.2.1], y₁.2.2⟩⟩)
          ((hammersteinIntegralOp j hr hF u).derivMap 2
            ⟨y₂.1, ⟨by linarith [hr, y₂.2.1], y₂.2.2⟩⟩) ≤
          (2 * M) * dist y₁ y₂ := by
      intro y₁ y₂
      rw [hammersteinIntegralOp_derivMap_apply_of_nonneg j hr hF u 2 y₁.2.1,
        hammersteinIntegralOp_derivMap_apply_of_nonneg j hr hF u 2 y₂.2.1,
        show ((2 : Fin 3) : ℕ) = 2 from rfl,
        iteratedDerivWithin_two_greenIntegral j hu_int y₁.2,
        iteratedDerivWithin_two_greenIntegral j hu_int y₂.2, Real.dist_eq, Subtype.dist_eq,
        Real.dist_eq]
      let φ (t : ℝ) : ℝ → ℝ := fun s ↦ t * boundaryCoeff j s - max (t - s) 0
      have hφ_int (t : ℝ) : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦
          φ t s.1 * F s (retardedSegment hr u s)) volume := by
        have hφc : Continuous (φ t) :=
          (continuous_const.mul (continuous_boundaryCoeff j)).sub
            ((continuous_const.sub continuous_id).max continuous_const)
        obtain ⟨C, hC⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hφc.comp continuous_subtype_val).norm.continuousOn
        exact hu_int.bdd_mul (hφc.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC.2 (Set.mem_univ s))
      rw [← integral_sub (hφ_int y₁.1) (hφ_int y₂.1)]
      have hconst_int : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦
          (2 * |y₁.1 - y₂.1|) * F s (retardedSegment hr u s)) volume :=
        hu_int.const_mul (2 * |y₁.1 - y₂.1|)
      calc ‖∫ s : Set.Icc (0 : ℝ) 1,
              (φ y₁.1 s.1 * F s (retardedSegment hr u s) -
                φ y₂.1 s.1 * F s (retardedSegment hr u s))‖
          ≤ ∫ s : Set.Icc (0 : ℝ) 1,
              ‖φ y₁.1 s.1 * F s (retardedSegment hr u s) -
                φ y₂.1 s.1 * F s (retardedSegment hr u s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s : Set.Icc (0 : ℝ) 1, (2 * |y₁.1 - y₂.1|) * F s (retardedSegment hr u s) := by
            refine integral_mono ((hφ_int y₁.1).sub (hφ_int y₂.1)).norm hconst_int fun s ↦ ?_
            rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hF.nonneg s _)]
            refine mul_le_mul_of_nonneg_right ?_ (hF.nonneg s _)
            have hbc_abs : |boundaryCoeff j s.1| ≤ 1 := by
              rw [abs_of_nonneg (boundaryCoeff_nonneg j s.2)]; exact boundaryCoeff_le_one j s.2
            have h1 : |(y₁.1 - y₂.1) * boundaryCoeff j s.1| ≤ |y₁.1 - y₂.1| := by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hbc_abs
            have h2 : |max (y₁.1 - s.1) 0 - max (y₂.1 - s.1) 0| ≤ |y₁.1 - y₂.1| := by
              calc |max (y₁.1 - s.1) 0 - max (y₂.1 - s.1) 0|
                  ≤ |(y₁.1 - s.1) - (y₂.1 - s.1)| := abs_max_sub_max_le_abs _ _ _
                _ = |y₁.1 - y₂.1| := by ring_nf
            have heq : φ y₁.1 s.1 - φ y₂.1 s.1 =
                (y₁.1 - y₂.1) * boundaryCoeff j s.1 -
                  (max (y₁.1 - s.1) 0 - max (y₂.1 - s.1) 0) := by dsimp [φ]; ring
            rw [heq]
            linarith [abs_sub ((y₁.1 - y₂.1) * boundaryCoeff j s.1)
              (max (y₁.1 - s.1) 0 - max (y₂.1 - s.1) 0)]
        _ = (2 * |y₁.1 - y₂.1|) * ∫ s : Set.Icc (0 : ℝ) 1, F s (retardedSegment hr u s) :=
            integral_const_mul _ _
        _ ≤ (2 * |y₁.1 - y₂.1|) * M :=
            mul_le_mul_of_nonneg_left hF_int_le (by positivity)
        _ = (2 * M) * |y₁.1 - y₂.1| := by ring
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    change dist ((hammersteinIntegralOp j hr hF u).derivMap 2 x₁)
        ((hammersteinIntegralOp j hr hF u).derivMap 2 x₂) ≤ (2 * M) * dist x₁ x₂
    rcases le_or_gt x₁.1 0 with hx1 | hx1 <;> rcases le_or_gt x₂.1 0 with hx2 | hx2
    · rw [hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 hx1,
        hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 hx2, dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    · let y₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      let y₂ : Set.Icc (0 : ℝ) 1 := ⟨x₂.1, ⟨hx2.le, x₂.2.2⟩⟩
      have h0_eq : (hammersteinIntegralOp j hr hF u).derivMap 2
          ⟨y₀.1, ⟨by linarith [hr], zero_le_one⟩⟩ = 0 :=
        hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 le_rfl
      rw [hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 hx1, ← h0_eq]
      refine (hlip_seg y₀ y₂).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg hx2.le, abs_of_nonpos (by linarith : x₁.1 - x₂.1 ≤ 0)]
      linarith
    · let y₁ : Set.Icc (0 : ℝ) 1 := ⟨x₁.1, ⟨hx1.le, x₁.2.2⟩⟩
      let y₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      have h0_eq : (hammersteinIntegralOp j hr hF u).derivMap 2
          ⟨y₀.1, ⟨by linarith [hr], zero_le_one⟩⟩ = 0 :=
        hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 le_rfl
      rw [hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u 2 hx2, ← h0_eq]
      refine (hlip_seg y₁ y₀).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg hx1.le, abs_of_nonneg (by linarith : 0 ≤ x₁.1 - x₂.1)]
      linarith
    · let y₁ : Set.Icc (0 : ℝ) 1 := ⟨x₁.1, ⟨hx1.le, x₁.2.2⟩⟩
      let y₂ : Set.Icc (0 : ℝ) 1 := ⟨x₂.1, ⟨hx2.le, x₂.2.2⟩⟩
      simpa only [Subtype.dist_eq] using hlip_seg y₁ y₂

/-- The finite-rank boundary perturbation operator
$u \mapsto B[u] \cdot (H(t)\gamma_{j, 3}(t))$ in $C^2([-r, 1], \mathbb{R})$. -/
noncomputable def boundaryPerturbationOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    ContDiffIcc 2 (-r) 1 ℝ :=
  B u • boundaryKernelContDiff j hr

/-- Definitional unfolding of `boundaryPerturbationOp`. -/
theorem boundaryPerturbationOp_def (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    boundaryPerturbationOp j hr B u = B u • boundaryKernelContDiff j hr := by rfl

/-- Pointwise evaluation of `boundaryPerturbationOp`. -/
@[simp, grind =]
theorem boundaryPerturbationOp_apply (j : Fin 4) {r : ℝ} (hr : 0 < r)
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (x : Set.Icc (-r) 1) :
    boundaryPerturbationOp j hr B u x =
      B u * (boundaryPoly j 3 x.1 * heaviside x.1) := by
  rw [boundaryPerturbationOp_def, ContDiffIcc.smul_apply, smul_eq_mul,
    boundaryKernelContDiff_apply]

/-- When $B[u] \ge 0$, `boundaryPerturbationOp j hr B u` belongs to `delayZeroCone r`. -/
theorem boundaryPerturbationOp_mem_delayZeroCone (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {B : ContDiffIcc 2 (-r) 1 ℝ → ℝ} {u : ContDiffIcc 2 (-r) 1 ℝ} (hBu : 0 ≤ B u) :
    boundaryPerturbationOp j hr B u ∈ delayZeroCone r :=
  (isProperConvexCone_delayZeroCone r).smul_mem hBu (boundaryKernelContDiff_mem_delayZeroCone j hr)

/-- The full perturbed Hammerstein operator
$\mathcal{F}_j u(t) = \int_0^1 k_j(t, s) H(t) F(s, u_s)\,ds + H(t)\gamma_{j, 3}(t) B[u]$
on $C^2([-r, 1], \mathbb{R})$. -/
noncomputable def perturbedHammersteinOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (u : ContDiffIcc 2 (-r) 1 ℝ) : ContDiffIcc 2 (-r) 1 ℝ :=
  hammersteinIntegralOp j hr hF u + boundaryPerturbationOp j hr B u

/-- Definitional unfolding of `perturbedHammersteinOp`. -/
theorem perturbedHammersteinOp_def (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (u : ContDiffIcc 2 (-r) 1 ℝ) :
    perturbedHammersteinOp j hr hF B u =
      hammersteinIntegralOp j hr hF u + boundaryPerturbationOp j hr B u := by rfl

/-- Pointwise evaluation of `perturbedHammersteinOp`. -/
@[simp, grind =]
theorem perturbedHammersteinOp_apply (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (u : ContDiffIcc 2 (-r) 1 ℝ) (x : Set.Icc (-r) 1) :
    perturbedHammersteinOp j hr hF B u x =
      (∫ s : Set.Icc (0 : ℝ) 1,
        greenKernel j x.1 s.1 * heaviside x.1 * F s (retardedSegment hr u s)) +
      B u * (boundaryPoly j 3 x.1 * heaviside x.1) := by
  rw [perturbedHammersteinOp_def, ContDiffIcc.add_apply, hammersteinIntegralOp_apply,
    boundaryPerturbationOp_apply]

/-- When $B[u] \ge 0$, `perturbedHammersteinOp j hr hF B u` belongs to `delayZeroCone r`. -/
theorem perturbedHammersteinOp_mem_delayZeroCone (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) {B : ContDiffIcc 2 (-r) 1 ℝ → ℝ}
    {u : ContDiffIcc 2 (-r) 1 ℝ} (hBu : 0 ≤ B u) :
    perturbedHammersteinOp j hr hF B u ∈ delayZeroCone r :=
  (isProperConvexCone_delayZeroCone r).add_mem
    (hammersteinIntegralOp_mem_delayZeroCone j hr hF u)
    (boundaryPerturbationOp_mem_delayZeroCone j hr hBu)

/-- Continuity of `perturbedHammersteinOp j hr hF B` on any subset $S$ on which $B$ is
continuous. -/
theorem continuousOn_perturbedHammersteinOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) {B : ContDiffIcc 2 (-r) 1 ℝ → ℝ}
    {S : Set (ContDiffIcc 2 (-r) 1 ℝ)} (hB_cont : ContinuousOn B S) :
    ContinuousOn (perturbedHammersteinOp j hr hF B) S :=
  (continuous_hammersteinIntegralOp j hr hF).continuousOn.add
    (hB_cont.smul continuousOn_const)

/-- Precompactness of `perturbedHammersteinOp j hr hF B '' S` when $S$ is bounded and $B(S)$ is
bounded in $\mathbb{R}$. -/
theorem isCompact_closure_image_perturbedHammersteinOp (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) {B : ContDiffIcc 2 (-r) 1 ℝ → ℝ}
    {S : Set (ContDiffIcc 2 (-r) 1 ℝ)} (hS : Bornology.IsBounded S)
    (hB_bdd : Bornology.IsBounded (B '' S)) :
    IsCompact (closure (perturbedHammersteinOp j hr hF B '' S)) := by
  have hT := isCompact_closure_image_hammersteinIntegralOp j hr hF hS
  obtain ⟨C_raw, hC_raw⟩ := isBounded_iff_forall_norm_le.mp hB_bdd
  let C : ℝ := max C_raw 0
  have hB_sub : B '' S ⊆ Metric.closedBall 0 C := by
    rintro _ ⟨u, huS, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC_raw _ ⟨u, huS, rfl⟩).trans (le_max_left C_raw 0)
  have hB_comp : IsCompact (closure (B '' S)) :=
    (isCompact_closedBall (0 : ℝ) C).of_isClosed_subset isClosed_closure
      (closure_minimal hB_sub isClosed_closedBall)
  have hS_comp : IsCompact ((fun c : ℝ ↦ c • boundaryKernelContDiff j hr) '' closure (B '' S)) :=
    hB_comp.image (continuous_id.smul continuous_const)
  refine (hT.add hS_comp).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hT.add hS_comp).isClosed)
  rintro _ ⟨u, huS, rfl⟩
  exact Set.add_mem_add (subset_closure ⟨u, huS, rfl⟩)
    ⟨B u, subset_closure ⟨u, huS, rfl⟩, rfl⟩

end HammersteinOperator

/-! ### Equivalence between the FBVP and the perturbed Hammerstein equation -/

section Equivalence

/-- On $[0, 1]$, `(perturbedHammersteinOp j hr hF B u).extend` equals
`greenIntegral j (fun s ↦ F s (retardedSegment hr u s)) t + B u * boundaryPoly j 3 t`. -/
theorem eqOn_extend_perturbedHammersteinOp_Icc_zero_one (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (u : ContDiffIcc 2 (-r) 1 ℝ) :
    Set.EqOn (perturbedHammersteinOp j hr hF B u).extend
      (fun t ↦ greenIntegral j (fun s ↦ F s (retardedSegment hr u s)) t +
        B u * boundaryPoly j 3 t) (Set.Icc 0 1) := by
  intro t ht
  dsimp only
  rw [ContDiffIcc.extend_of_mem (perturbedHammersteinOp j hr hF B u)
      ⟨by linarith [hr, ht.1], ht.2⟩,
    perturbedHammersteinOp_apply, heaviside_of_nonneg ht.1, mul_one, greenIntegral_def]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

/-- **Perturbed Hammerstein equivalence (Carathéodory regularity)**: for every
$j \in \{0, 1, 2, 3\}$, $r > 0$, $\psi \in C^2([-r, 0], \mathbb{R})$, Carathéodory $F$, $B$,
$\lambda \in \mathbb{R}$, and $u \in C^2([-r, 1], \mathbb{R})$, $(\lambda, u)$ solves the
fourth-order retarded FBVP if and only if $u = \widehat\psi_j + \lambda \mathcal{F}_j u$
(equation (3.3)). -/
theorem solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp
    (j : Fin 4) {r : ℝ} (hr : 0 < r) (ψ : ContDiffIcc 2 (-r) 0 ℝ)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    (lam : ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ) :
    SolvesCaratheodoryFBVP j hr ψ F B lam u ↔
      u = prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u := by
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ F s (retardedSegment hr u s)
  have hg_int : Integrable g volume := hF.integrable_comp hr u
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := Set.left_mem_Icc.mpr zero_le_one
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hj_le3 : ((j : ℕ) : ℕ∞ω) ≤ 3 := by exact_mod_cast Fin.is_le j
  constructor
  · rintro ⟨hu3, hac, hderiv3, hinit, hbc⟩
    ext x
    by_cases hx : x.1 ≤ 0
    · have hx_left : x.1 ∈ Set.Icc (-r) 0 := ⟨x.2.1, hx⟩
      have hux : u x = ψ ⟨x.1, hx_left⟩ := by
        simpa [ContDiffIcc.restrictCLM_apply] using congr_arg (fun w ↦ w ⟨x.1, hx_left⟩) hinit
      rw [ContDiffIcc.add_apply, ContDiffIcc.smul_apply, smul_eq_mul,
        prolongInitialDatum_apply_of_nonpos j hr ψ hx,
        perturbedHammersteinOp_apply]
      rcases eq_or_lt_of_le hx with hx0 | hx0
      · have hb0 : boundaryPoly j 3 0 = 0 := by
          simpa using iteratedDeriv_boundaryPoly_three_zero j 0
        have hint0 : (∫ s : Set.Icc (0 : ℝ) 1,
            greenKernel j 0 s.1 * F s (retardedSegment hr u s)) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
            simp [greenKernel_zero_left j s.2.1])
        simp [hx0, hb0, hux, hint0]
      · simp [heaviside_of_neg hx0, hux]
    · have hx0 : 0 ≤ x.1 := (not_le.mp hx).le
      have hxIcc : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, x.2.2⟩
      let rhs : ℝ → ℝ := fun t ↦
        (prolongInitialDatum j hr ψ).extend t +
          lam * (greenIntegral j g t + B u * boundaryPoly j 3 t)
      have hrhs_eq : Set.EqOn (prolongInitialDatum j hr ψ +
          lam • perturbedHammersteinOp j hr hF B u).extend rhs (Set.Icc 0 1) := by
        intro t ht
        rw [(prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u).extend_of_mem
          ⟨by linarith [hr, ht.1], ht.2⟩, ContDiffIcc.add_apply, ContDiffIcc.smul_apply,
          smul_eq_mul, ← (prolongInitialDatum j hr ψ).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
          ← (perturbedHammersteinOp j hr hF B u).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
          eqOn_extend_perturbedHammersteinOp_Icc_zero_one j hr hF B u ht]
      have hψ3 : ContDiffOn ℝ 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) :=
        (contDiffOn_four_extend_prolongInitialDatum j hr ψ).of_le (by norm_num)
      have hG3 := contDiffOn_three_greenIntegral j hg_int
      have hb3 : ContDiffOn ℝ 3 (boundaryPoly j 3) (Set.Icc 0 1) :=
        (contDiff_boundaryPoly j 3).contDiffOn.of_le (by simp)
      have hrhs3 : ContDiffOn ℝ 3 rhs (Set.Icc 0 1) :=
        hψ3.add (contDiffOn_const.mul (hG3.add (contDiffOn_const.mul hb3)))
      have hψ_d4 := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
        iteratedDerivWithin_four_extend_prolongInitialDatum j hr ψ ht
      have hψ_d3_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) t =
            iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 0 := by
        intro t ht
        have hcd4 := contDiffOn_four_extend_prolongInitialDatum j hr ψ
        have hdiff3 : DifferentiableOn ℝ
            (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
            (Set.Icc 0 1) :=
          (hcd4.differentiableOn_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) < 4)
            (uniqueDiffOn_Icc zero_lt_one))
        refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1) hdiff3 ?_ ht h0m
        intro τ hτ
        have hd4' : HasDerivWithinAt
            (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
            (derivWithin
              (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
              (Set.Icc 0 1) τ)
            (Set.Icc 0 1) τ := (hdiff3 τ hτ).hasDerivWithinAt
        rw [hd4'.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ),
          ← iteratedDerivWithin_succ, show (3 + 1 : ℕ) = 4 from rfl, hψ_d4 τ hτ]
        simp
      have hb_d3_const : ∀ t : ℝ, iteratedDeriv 3 (boundaryPoly j 3) t =
          iteratedDeriv 3 (boundaryPoly j 3) 0 := fun t ↦
        is_const_of_deriv_eq_zero
          ((contDiff_boundaryPoly j 3).differentiable_iteratedDeriv 3 (by decide))
          (fun τ ↦ by
            rw [← iteratedDeriv_succ, show (3 + 1 : ℕ) = 4 from rfl]
            exact iteratedDeriv_four_boundaryPoly j 3 τ) t 0
      have hrhs_d3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          iteratedDerivWithin 3 rhs (Set.Icc 0 1) t =
            (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 0 +
              lam * (B u * iteratedDeriv 3 (boundaryPoly j 3) 0)) +
              lam * iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1) t := by
        intro t ht
        have hp3 : ContDiffOn ℝ 3 (fun τ ↦ greenIntegral j g τ + B u * boundaryPoly j 3 τ)
            (Set.Icc 0 1) := hG3.add (contDiffOn_const.mul hb3)
        rw [iteratedDerivWithin_fun_add_Icc le_rfl hψ3 (contDiffOn_const.mul hp3) ht,
          hψ_d3_const t ht,
          iteratedDerivWithin_const_mul_Icc le_rfl lam hp3 ht,
          iteratedDerivWithin_fun_add_Icc le_rfl hG3 (contDiffOn_const.mul hb3) ht,
          iteratedDerivWithin_const_mul_Icc le_rfl (B u) hb3 ht,
          iteratedDerivWithin_boundaryPoly_eq j 3 3 ht, hb_d3_const t]
        ring
      let c₀ : ℝ := iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 0 +
        lam * (B u * iteratedDeriv 3 (boundaryPoly j 3) 0)
      have hac_rhs : AbsolutelyContinuousOnInterval
          (iteratedDerivWithin 3 rhs (Set.Icc 0 1)) 0 1 := by
        have hG_ac :=
          (absolutelyContinuousOnInterval_iteratedDerivWithin_three_greenIntegral
            j hg_int).const_mul lam
        refine ((LipschitzWith.const c₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
          hG_ac).congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact (hrhs_d3 t ht).symm
      have hsub_ac : AbsolutelyContinuousOnInterval
          (iteratedDerivWithin 3 (u.extend - rhs) (Set.Icc 0 1)) 0 1 := by
        refine (hac.sub hac_rhs).congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact (iteratedDerivWithin_sub_Icc le_rfl hu3 hrhs3 ht).symm
      have hsub_d3 : ∀ᵐ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 →
          HasDerivAt (iteratedDerivWithin 3 (u.extend - rhs) (Set.Icc 0 1)) 0 t := by
        filter_upwards [hderiv3, ae_hasDerivAt_iteratedDerivWithin_three_greenIntegral j hg_int]
          with t hdu hdG ht
        have hrhs_dt : HasDerivAt (iteratedDerivWithin 3 rhs (Set.Icc 0 1))
            (-lam * g ⟨t, Set.Ioo_subset_Icc_self ht⟩) t := by
          have hd' := ((hasDerivAt_const t c₀).add ((hdG ht).const_mul lam)).congr_deriv
            (by ring : 0 + lam * (-g ⟨t, Set.Ioo_subset_Icc_self ht⟩) =
              -lam * g ⟨t, Set.Ioo_subset_Icc_self ht⟩)
          exact hd'.congr_of_eventuallyEq <| by
            filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
            exact hrhs_d3 τ hτ
        have hd_sub := (hdu ht).sub hrhs_dt
        rw [sub_self] at hd_sub
        exact hd_sub.congr_of_eventuallyEq <| by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
          exact iteratedDerivWithin_sub_Icc le_rfl hu3 hrhs3 hτ
      have hderiv_zero_bridge (w : ContDiffIcc 2 (-r) 1 ℝ) (m : Fin 3) :
          iteratedDerivWithin m w.extend (Set.Icc 0 1) 0 =
            w.derivMap m ⟨0, ⟨by linarith [hr], zero_le_one⟩⟩ := by
        have hca : ContDiffAt ℝ 2 w.extend 0 :=
          (w.contDiffOn_extend 0 ⟨by linarith [hr], zero_le_one⟩).contDiffAt
            (Icc_mem_nhds (by linarith [hr]) zero_lt_one)
        have hcm : ContDiffAt ℝ m w.extend 0 := hca.of_le (by exact_mod_cast Fin.is_le m)
        rw [ContDiffIcc.derivMap_apply_eq_iteratedDerivWithin m w
            ⟨0, ⟨by linarith [hr], zero_le_one⟩⟩,
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcm h0m,
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith [hr])) hcm
            ⟨by linarith [hr], zero_le_one⟩]
      have hderiv_match (m : Fin 3) :
          iteratedDerivWithin m u.extend (Set.Icc 0 1) 0 =
            iteratedDerivWithin m rhs (Set.Icc 0 1) 0 := by
        have h_u0 : iteratedDerivWithin m u.extend (Set.Icc 0 1) 0 =
            ψ.derivMap m ⟨0, ⟨by linarith [hr], le_rfl⟩⟩ := by
          rw [hderiv_zero_bridge u m]
          have hres := congr_arg (fun w : ContDiffIcc 2 (-r) 0 ℝ ↦
            w.derivMap m ⟨0, ⟨by linarith [hr], le_rfl⟩⟩) hinit
          rwa [ContDiffIcc.restrictCLM_derivMap_apply_of_lt (by linarith [hr]) zero_le_one
            (by linarith [hr])] at hres
        have h_rhs0 : iteratedDerivWithin m rhs (Set.Icc 0 1) 0 =
            ψ.derivMap m ⟨0, ⟨by linarith [hr], le_rfl⟩⟩ := by
          rw [← iteratedDerivWithin_congr hrhs_eq h0m,
            hderiv_zero_bridge
              (prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u) m,
            ContDiffIcc.derivMap_add, ContDiffIcc.derivMap_smul, ContinuousMap.add_apply,
            ContinuousMap.smul_apply, smul_eq_mul,
            prolongInitialDatum_derivMap_apply_of_nonpos j hr ψ m le_rfl,
            perturbedHammersteinOp_def, ContDiffIcc.derivMap_add, ContinuousMap.add_apply,
            hammersteinIntegralOp_derivMap_apply_of_nonpos j hr hF u m le_rfl,
            boundaryPerturbationOp_def, ContDiffIcc.derivMap_smul, ContinuousMap.smul_apply,
            boundaryKernelContDiff_derivMap_apply_of_nonpos j hr m le_rfl]
          ring
        rw [h_u0, h_rhs0]
      have hbc_rhs : iteratedDerivWithin j rhs (Set.Icc 0 1) 1 = lam * B u := by
        have hp3 : ContDiffOn ℝ 3 (fun τ ↦ greenIntegral j g τ + B u * boundaryPoly j 3 τ)
            (Set.Icc 0 1) := hG3.add (contDiffOn_const.mul hb3)
        rw [iteratedDerivWithin_fun_add_Icc hj_le3 hψ3 (contDiffOn_const.mul hp3) h1m,
          iteratedDerivWithin_extend_prolongInitialDatum_one j hr ψ,
          iteratedDerivWithin_const_mul_Icc hj_le3 lam hp3 h1m,
          iteratedDerivWithin_fun_add_Icc hj_le3 hG3 (contDiffOn_const.mul hb3) h1m,
          iteratedDerivWithin_greenIntegral_one j hg_int,
          iteratedDerivWithin_const_mul_Icc hj_le3 (B u) hb3 h1m,
          iteratedDerivWithin_boundaryPoly_three_one j]
        ring
      have hzero := eqOn_zero_of_ae_hasDerivAt_iteratedDerivWithin_three_zero j (hu3.sub hrhs3)
        hsub_ac hsub_d3
        (by simpa [iteratedDerivWithin_zero] using sub_eq_zero.mpr (hderiv_match 0))
        (by
          change iteratedDerivWithin 1 (u.extend - rhs) (Set.Icc 0 1) 0 = 0
          rw [iteratedDerivWithin_sub_Icc (by norm_num) hu3 hrhs3 h0m]
          exact sub_eq_zero.mpr (hderiv_match 1))
        (by
          change iteratedDerivWithin 2 (u.extend - rhs) (Set.Icc 0 1) 0 = 0
          rw [iteratedDerivWithin_sub_Icc (by norm_num) hu3 hrhs3 h0m]
          exact sub_eq_zero.mpr (hderiv_match 2))
        (by
          change iteratedDerivWithin j (u.extend - rhs) (Set.Icc 0 1) 1 = 0
          rw [iteratedDerivWithin_sub_Icc hj_le3 hu3 hrhs3 h1m, hbc, hbc_rhs, sub_self])
      have hux_eq_rhs : u x = rhs x.1 := by
        have hsub0 : u.extend x.1 - rhs x.1 = 0 := hzero hxIcc
        rw [u.extend_of_mem x.2] at hsub0
        exact sub_eq_zero.mp hsub0
      rw [hux_eq_rhs, ← hrhs_eq hxIcc,
        (prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u).extend_of_mem x.2]
  · intro heq
    let rhs : ℝ → ℝ := fun t ↦
      (prolongInitialDatum j hr ψ).extend t +
        lam * (greenIntegral j g t + B u * boundaryPoly j 3 t)
    have hrhs_eq : Set.EqOn u.extend rhs (Set.Icc 0 1) := by
      intro t ht
      conv_lhs => rw [heq]
      rw [(prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u).extend_of_mem
        ⟨by linarith [hr, ht.1], ht.2⟩, ContDiffIcc.add_apply, ContDiffIcc.smul_apply,
        smul_eq_mul, ← (prolongInitialDatum j hr ψ).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
        ← (perturbedHammersteinOp j hr hF B u).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
        eqOn_extend_perturbedHammersteinOp_Icc_zero_one j hr hF B u ht]
    have hψ3 : ContDiffOn ℝ 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) :=
      (contDiffOn_four_extend_prolongInitialDatum j hr ψ).of_le (by norm_num)
    have hG3 := contDiffOn_three_greenIntegral j hg_int
    have hb3 : ContDiffOn ℝ 3 (boundaryPoly j 3) (Set.Icc 0 1) :=
      (contDiff_boundaryPoly j 3).contDiffOn.of_le (by simp)
    have hrhs3 : ContDiffOn ℝ 3 rhs (Set.Icc 0 1) :=
      hψ3.add (contDiffOn_const.mul (hG3.add (contDiffOn_const.mul hb3)))
    have hψ_d4 := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
      iteratedDerivWithin_four_extend_prolongInitialDatum j hr ψ ht
    have hψ_d3_const : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) t =
          iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 0 := by
      intro t ht
      have hcd4 := contDiffOn_four_extend_prolongInitialDatum j hr ψ
      have hdiff3 : DifferentiableOn ℝ
          (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
          (Set.Icc 0 1) :=
        (hcd4.differentiableOn_iteratedDerivWithin (by norm_num : (3 : ℕ∞ω) < 4)
          (uniqueDiffOn_Icc zero_lt_one))
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 1) hdiff3 ?_ ht h0m
      intro τ hτ
      have hd4' : HasDerivWithinAt
          (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
          (derivWithin
            (iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1))
            (Set.Icc 0 1) τ)
          (Set.Icc 0 1) τ := (hdiff3 τ hτ).hasDerivWithinAt
      rw [hd4'.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ),
        ← iteratedDerivWithin_succ, show (3 + 1 : ℕ) = 4 from rfl, hψ_d4 τ hτ]
      simp
    have hb_d3_const : ∀ t : ℝ, iteratedDeriv 3 (boundaryPoly j 3) t =
        iteratedDeriv 3 (boundaryPoly j 3) 0 := fun t ↦
      is_const_of_deriv_eq_zero
        ((contDiff_boundaryPoly j 3).differentiable_iteratedDeriv 3 (by decide))
        (fun τ ↦ by
          rw [← iteratedDeriv_succ, show (3 + 1 : ℕ) = 4 from rfl]
          exact iteratedDeriv_four_boundaryPoly j 3 τ) t 0
    let c₀ : ℝ := iteratedDerivWithin 3 (prolongInitialDatum j hr ψ).extend (Set.Icc 0 1) 0 +
      lam * (B u * iteratedDeriv 3 (boundaryPoly j 3) 0)
    have hrhs_d3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin 3 rhs (Set.Icc 0 1) t =
          c₀ + lam * iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1) t := by
      intro t ht
      have hp3 : ContDiffOn ℝ 3 (fun τ ↦ greenIntegral j g τ + B u * boundaryPoly j 3 τ)
          (Set.Icc 0 1) := hG3.add (contDiffOn_const.mul hb3)
      rw [iteratedDerivWithin_fun_add_Icc le_rfl hψ3 (contDiffOn_const.mul hp3) ht,
        hψ_d3_const t ht,
        iteratedDerivWithin_const_mul_Icc le_rfl lam hp3 ht,
        iteratedDerivWithin_fun_add_Icc le_rfl hG3 (contDiffOn_const.mul hb3) ht,
        iteratedDerivWithin_const_mul_Icc le_rfl (B u) hb3 ht,
        iteratedDerivWithin_boundaryPoly_eq j 3 3 ht, hb_d3_const t]
      dsimp only [c₀]; ring
    have hu_d3 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        iteratedDerivWithin 3 u.extend (Set.Icc 0 1) t =
          c₀ + lam * iteratedDerivWithin 3 (greenIntegral j g) (Set.Icc 0 1) t := fun t ht ↦ by
      rw [iteratedDerivWithin_congr hrhs_eq ht, hrhs_d3 t ht]
    refine ⟨hrhs3.congr hrhs_eq, ?_, ?_, ?_, ?_⟩
    · refine ((LipschitzWith.const c₀).lipschitzOnWith.absolutelyContinuousOnInterval.add
        ((absolutelyContinuousOnInterval_iteratedDerivWithin_three_greenIntegral j hg_int).const_mul
          lam)).congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact (hu_d3 t ht).symm
    · filter_upwards [ae_hasDerivAt_iteratedDerivWithin_three_greenIntegral j hg_int] with t hdG ht
      have hd' := ((hasDerivAt_const t c₀).add ((hdG ht).const_mul lam)).congr_deriv
        (by ring : 0 + lam * (-g ⟨t, Set.Ioo_subset_Icc_self ht⟩) =
          -lam * g ⟨t, Set.Ioo_subset_Icc_self ht⟩)
      exact hd'.congr_of_eventuallyEq <| by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
        exact hu_d3 τ hτ
    · ext x
      have hx_le : x.1 ≤ 0 := x.2.2
      rw [ContDiffIcc.restrictCLM_apply]
      conv_lhs => rw [heq]
      rw [ContDiffIcc.add_apply, ContDiffIcc.smul_apply, smul_eq_mul,
        prolongInitialDatum_apply_of_nonpos j hr ψ hx_le, perturbedHammersteinOp_apply]
      rcases eq_or_lt_of_le hx_le with hx0 | hx0
      · have hb0 : boundaryPoly j 3 0 = 0 := by
          simpa using iteratedDeriv_boundaryPoly_three_zero j 0
        have hint0 : (∫ s : Set.Icc (0 : ℝ) 1,
            greenKernel j 0 s.1 * F s (retardedSegment hr u s)) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun s ↦ by
            simp [greenKernel_zero_left j s.2.1])
        have hx_eq : (⟨0, ⟨by linarith [hr], le_rfl⟩⟩ : Set.Icc (-r) 0) = x := Subtype.ext hx0.symm
        simp [hx0, hb0, hint0, hx_eq]
      · simp [heaviside_of_neg hx0]
    · rw [iteratedDerivWithin_congr hrhs_eq h1m]
      have hp3 : ContDiffOn ℝ 3 (fun τ ↦ greenIntegral j g τ + B u * boundaryPoly j 3 τ)
          (Set.Icc 0 1) := hG3.add (contDiffOn_const.mul hb3)
      rw [iteratedDerivWithin_fun_add_Icc hj_le3 hψ3 (contDiffOn_const.mul hp3) h1m,
        iteratedDerivWithin_extend_prolongInitialDatum_one j hr ψ,
        iteratedDerivWithin_const_mul_Icc hj_le3 lam hp3 h1m,
        iteratedDerivWithin_fun_add_Icc hj_le3 hG3 (contDiffOn_const.mul hb3) h1m,
        iteratedDerivWithin_greenIntegral_one j hg_int,
        iteratedDerivWithin_const_mul_Icc hj_le3 (B u) hb3 h1m,
        iteratedDerivWithin_boundaryPoly_three_one j]
      ring

/-- **Classical $C^4$ upgrade**: whenever $F$ is jointly continuous on
$[0, 1] \times C^2([-r, 0], \mathbb{R})$ and $u = \widehat\psi_j + \lambda \mathcal{F}_j u$,
$(\lambda, u)$ solves the classical $C^4([0, 1], \mathbb{R})$ fourth-order retarded FBVP
$u^{(4)}(t) + \lambda F(t, u_t) = 0$ everywhere on $[0, 1]$. -/
theorem solvesClassicalFBVP_of_eq_add_smul_perturbedHammersteinOp
    (j : Fin 4) {r : ℝ} (hr : 0 < r) (ψ : ContDiffIcc 2 (-r) 0 ℝ)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (hF_cont : Continuous (Function.uncurry F))
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ) (lam : ℝ) (u : ContDiffIcc 2 (-r) 1 ℝ)
    (heq : u = prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u) :
    SolvesClassicalFBVP j hr ψ F B lam u := by
  obtain ⟨_, _, _, hinit, hbc⟩ :=
    (solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp j hr ψ hF B lam u).mpr heq
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ F s (retardedSegment hr u s)
  have hg_cont : Continuous g :=
    hF_cont.comp (continuous_id.prodMk (continuous_retardedSegment hr u))
  let rhs : ℝ → ℝ := fun t ↦
    (prolongInitialDatum j hr ψ).extend t +
      lam * (greenIntegral j g t + B u * boundaryPoly j 3 t)
  have hrhs_eq : Set.EqOn u.extend rhs (Set.Icc 0 1) := by
    intro t ht
    conv_lhs => rw [heq]
    rw [(prolongInitialDatum j hr ψ + lam • perturbedHammersteinOp j hr hF B u).extend_of_mem
      ⟨by linarith [hr, ht.1], ht.2⟩, ContDiffIcc.add_apply, ContDiffIcc.smul_apply,
      smul_eq_mul, ← (prolongInitialDatum j hr ψ).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
      ← (perturbedHammersteinOp j hr hF B u).extend_of_mem ⟨by linarith [hr, ht.1], ht.2⟩,
      eqOn_extend_perturbedHammersteinOp_Icc_zero_one j hr hF B u ht]
  have hψ4 := contDiffOn_four_extend_prolongInitialDatum j hr ψ
  have hG4 := contDiffOn_four_greenIntegral j hg_cont
  have hb4 : ContDiffOn ℝ 4 (boundaryPoly j 3) (Set.Icc 0 1) :=
    (contDiff_boundaryPoly j 3).contDiffOn.of_le (by simp)
  have hrhs4 : ContDiffOn ℝ 4 rhs (Set.Icc 0 1) :=
    hψ4.add (contDiffOn_const.mul (hG4.add (contDiffOn_const.mul hb4)))
  refine ⟨hrhs4.congr hrhs_eq, fun t ht ↦ ?_, hinit, hbc⟩
  have hp4 : ContDiffOn ℝ 4 (fun τ ↦ greenIntegral j g τ + B u * boundaryPoly j 3 τ)
      (Set.Icc 0 1) := hG4.add (contDiffOn_const.mul hb4)
  rw [iteratedDerivWithin_congr hrhs_eq ht,
    iteratedDerivWithin_fun_add_Icc le_rfl hψ4 (contDiffOn_const.mul hp4) ht,
    iteratedDerivWithin_four_extend_prolongInitialDatum j hr ψ ht,
    iteratedDerivWithin_const_mul_Icc le_rfl lam hp4 ht,
    iteratedDerivWithin_fun_add_Icc le_rfl hG4 (contDiffOn_const.mul hb4) ht,
    iteratedDerivWithin_const_mul_Icc le_rfl (B u) hb4 ht,
    iteratedDerivWithin_boundaryPoly_eq j 3 4 ht,
    iteratedDeriv_four_boundaryPoly]
  have hG_eq := neg_iteratedDerivWithin_four_greenIntegral j hg_cont ht
  dsimp only [g] at hG_eq ⊢
  rw [← hG_eq]
  ring

end Equivalence

/-! ### Main existence theorems (Theorem 3.2 and unified Section 3.1) -/

section MainExistence

/-- **Theorem 3.2 (, unified across $j \in \{0, 1, 2, 3\}$ in Section 3.1)**:
Given $j \in \{0, 1, 2, 3\}$, $r > 0$, an admissible initial datum
$\psi \in C^2([-r, 0], \mathbb{R})$, a Carathéodory nonlinearity $F$, a functional $B$, and
$\rho > 0$ satisfying:
* `(a)` $F(t, \phi) \ge \underline{\delta}_\rho(t)$ for all $(t, \phi) \in [0, 1] \times
  C^2([-r, 0], \mathbb{R})$ with $\|\phi\|_{[-r, 0], 2} \le \rho + \|\widehat\psi_j\|_{[-r, 1], 2}$,
  for some $\underline{\delta}_\rho \in C([0, 1], \mathbb{R}_+)$;
* `(b)` $B$ is continuous and bounded on $\overline{K}_{\widehat\psi_j, \rho}$ with
  $0 \le B[u]$ for all $u \in \overline{K}_{\widehat\psi_j, \rho}$ and
  $\underline{\eta}_\rho \le B[u]$ for all $u \in \partial K_{\widehat\psi_j, \rho}$, for some
  $\underline{\eta}_\rho \ge 0$;
* `(c)` $\sup_{t \in [0, 1]} \bigl\{\gamma_{j, 3}(t) \underline{\eta}_\rho + \int_0^1 k_j(t, s)
  \underline{\delta}_\rho(s)\,ds\bigr\} > 0$,
there exist $\lambda_\rho \in (0, +\infty)$ and $u_\rho \in \partial K_{\widehat\psi_j, \rho}$
such that $(\lambda_\rho, u_\rho)$ solves the Carathéodory FBVP and $u_\rho(t) \ge 0$ for all
$t \in [-r, 1]$. -/
theorem exists_pos_eigenvalue_fourthOrderFBVP (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {ψ : ContDiffIcc 2 (-r) 0 ℝ} (hψ : IsAdmissibleInitialDatum hr ψ)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (δ_ρ : C(Set.Icc (0 : ℝ) 1, ℝ)) (hδ_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ δ_ρ t)
    (hF_lower : ∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ),
      ‖ϕ‖ ≤ ρ + ‖prolongInitialDatum j hr ψ‖ → δ_ρ t ≤ F t ϕ)
    (hB_cont : ContinuousOn B
      (relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ)))
    (hB_bdd : Bornology.IsBounded
      (B '' relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ)))
    (hB_nonneg : ∀ u ∈ relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
      (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ), 0 ≤ B u)
    {η_ρ : ℝ} (hη_nonneg : 0 ≤ η_ρ)
    (hB_lower : ∀ u ∈ relFrontier (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
      (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ), η_ρ ≤ B u)
    (hcond_c : 0 < ⨆ t : Set.Icc (0 : ℝ) 1,
      (boundaryPoly j 3 t.1 * η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s)) :
    ∃ (lam_ρ : ℝ) (u_ρ : ContDiffIcc 2 (-r) 1 ℝ),
      0 < lam_ρ ∧
      u_ρ ∈ relFrontier (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ) ∧
      (∀ x : Set.Icc (-r) 1, 0 ≤ u_ρ x) ∧
      SolvesCaratheodoryFBVP j hr ψ F B lam_ρ u_ρ := by
  let ψhat := prolongInitialDatum j hr ψ
  let K₀ := delayZeroCone r
  let Kψ := coneTranslate ψhat K₀
  let D := Metric.ball ψhat ρ
  let S := relClosure Kψ (D ∩ Kψ)
  have hK₀ : IsProperConvexCone K₀ := isProperConvexCone_delayZeroCone r
  have hS_eq : S = relClosure Kψ (delayAffineConeBall hr ψhat ρ) := by
    rw [delayAffineConeBall_eq_ball_inter_coneTranslate]
  have hF_maps : Set.MapsTo (perturbedHammersteinOp j hr hF B) S K₀ := fun u hu ↦
    perturbedHammersteinOp_mem_delayZeroCone j hr hF (hB_nonneg u (hS_eq ▸ hu))
  have hF_cont : ContinuousOn (perturbedHammersteinOp j hr hF B) S :=
    continuousOn_perturbedHammersteinOp j hr hF (hS_eq ▸ hB_cont)
  have hF_comp : IsCompact (closure (perturbedHammersteinOp j hr hF B '' S)) :=
    isCompact_closure_image_perturbedHammersteinOp j hr hF
      (by
        rw [hS_eq, relClosure_delayAffineConeBall_eq hr ψhat hρ]
        refine (Metric.isBounded_closedBall (x := ψhat) (r := ρ)).subset fun u hu ↦ ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hu.2)
      (hS_eq ▸ hB_bdd)
  let c₀ : ℝ := ⨆ t : Set.Icc (0 : ℝ) 1,
    (boundaryPoly j 3 t.1 * η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s)
  have hbd_lower : ∀ u ∈ relFrontier Kψ (D ∩ Kψ), c₀ ≤ ‖perturbedHammersteinOp j hr hF B u‖ := by
    intro u hu
    have hu_front : u ∈ relFrontier Kψ (delayAffineConeBall hr ψhat ρ) := by
      rwa [delayAffineConeBall_eq_ball_inter_coneTranslate]
    have hu_clos : u ∈ relClosure Kψ (delayAffineConeBall hr ψhat ρ) :=
      relFrontier_subset_relClosure _ _ hu_front
    have hδ_int : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦ δ_ρ s) volume :=
      δ_ρ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hbdd_sup : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
        boundaryPoly j 3 t.1 * η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s) := by
      refine ⟨η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, δ_ρ s, ?_⟩
      rintro _ ⟨t, rfl⟩
      have hb_le : boundaryPoly j 3 t.1 ≤ 1 := by
        have ht1 : t.1 ^ 3 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
        have ht0 : 0 ≤ t.1 ^ 3 := pow_nonneg t.2.1 3
        fin_cases j
        · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, boundaryPoly_zero_three]; linarith
        · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, boundaryPoly_one_three]; linarith
        · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, boundaryPoly_two_three]; linarith
        · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, boundaryPoly_three_three]; linarith
      have hk_int : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦
          greenKernel j t.1 s.1 * δ_ρ s) volume := by
        have hkc : Continuous (fun s : ℝ ↦ greenKernel j t.1 s) :=
          (continuous_greenKernel j).comp (continuous_const.prodMk continuous_id)
        obtain ⟨C, hC⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hkc.comp continuous_subtype_val).norm.continuousOn
        exact hδ_int.bdd_mul (hkc.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC.2 (Set.mem_univ s))
      have hint_le : (∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s) ≤
          ∫ s : Set.Icc (0 : ℝ) 1, δ_ρ s :=
        integral_mono hk_int hδ_int fun s ↦
          mul_le_of_le_one_left (hδ_nonneg s) (greenKernel_le_one j t.2 s.2)
      nlinarith [boundaryPoly_nonneg j 3 t.2]
    refine ciSup_le fun t ↦ ?_
    have hpt_le : boundaryPoly j 3 t.1 * η_ρ +
        ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s ≤
        perturbedHammersteinOp j hr hF B u ⟨t.1, ⟨by linarith [hr, t.2.1], t.2.2⟩⟩ := by
      simp only [perturbedHammersteinOp_apply, heaviside_of_nonneg t.2.1, mul_one]
      have hk_δ : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦
          greenKernel j t.1 s.1 * δ_ρ s) volume := by
        have hkc : Continuous (fun s : ℝ ↦ greenKernel j t.1 s) :=
          (continuous_greenKernel j).comp (continuous_const.prodMk continuous_id)
        obtain ⟨C, hC⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hkc.comp continuous_subtype_val).norm.continuousOn
        exact hδ_int.bdd_mul (hkc.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC.2 (Set.mem_univ s))
      have hk_F : Integrable (fun s : Set.Icc (0 : ℝ) 1 ↦
          greenKernel j t.1 s.1 * F s (retardedSegment hr u s)) volume := by
        have hkc : Continuous (fun s : ℝ ↦ greenKernel j t.1 s) :=
          (continuous_greenKernel j).comp (continuous_const.prodMk continuous_id)
        obtain ⟨C, hC⟩ := (isCompact_univ (X := Set.Icc (0 : ℝ) 1)).exists_isMaxOn
          Set.univ_nonempty (hkc.comp continuous_subtype_val).norm.continuousOn
        exact (hF.integrable_comp hr u).bdd_mul
          (hkc.comp continuous_subtype_val).aestronglyMeasurable
          (Eventually.of_forall fun s ↦ hC.2 (Set.mem_univ s))
      have hint_ge : (∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s) ≤
          ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * F s (retardedSegment hr u s) :=
        integral_mono hk_δ hk_F fun s ↦
          mul_le_mul_of_nonneg_left
            (hF_lower s (retardedSegment hr u s)
              (norm_retardedSegment_le_of_mem_relClosure hu_clos s))
            (greenKernel_nonneg j t.2 s.2)
      have hb_ge : boundaryPoly j 3 t.1 * η_ρ ≤ B u * boundaryPoly j 3 t.1 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hB_lower u hu_front) (boundaryPoly_nonneg j 3 t.2)
      linarith
    have hnonneg_pt : 0 ≤ boundaryPoly j 3 t.1 * η_ρ +
        ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s :=
      add_nonneg (mul_nonneg (boundaryPoly_nonneg j 3 t.2) hη_nonneg)
        (integral_nonneg fun s ↦ mul_nonneg (greenKernel_nonneg j t.2 s.2) (hδ_nonneg s))
    calc boundaryPoly j 3 t.1 * η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s
        ≤ |perturbedHammersteinOp j hr hF B u ⟨t.1, ⟨by linarith [hr, t.2.1], t.2.2⟩⟩| :=
          (le_abs_self _).trans (abs_le_abs_of_nonneg hnonneg_pt hpt_le)
      _ ≤ ‖perturbedHammersteinOp j hr hF B u‖ := by
          simpa only [Real.norm_eq_abs] using
            ContDiffIcc.norm_apply_le (perturbedHammersteinOp j hr hF B u)
              ⟨t.1, ⟨by linarith [hr, t.2.1], t.2.2⟩⟩
  have hfront_ne : (relFrontier Kψ (D ∩ Kψ)).Nonempty := by
    have hne := nonempty_relFrontier_delayAffineConeBall hr ψhat hρ
    rwa [delayAffineConeBall_eq_ball_inter_coneTranslate] at hne
  have hinf_pos : 0 < sInf ((fun u ↦ ‖perturbedHammersteinOp j hr hF B u‖) ''
      relFrontier Kψ (D ∩ Kψ)) :=
    lt_of_lt_of_le hcond_c
      (le_csInf (hfront_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hbd_lower u hu))
  have hD_open : IsOpen D := Metric.isOpen_ball
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball
  have hψ_mem : ψhat ∈ D ∩ Kψ := ⟨Metric.mem_ball_self hρ, self_mem_coneTranslate hK₀.zero_mem⟩
  have hS_ne_Kψ : S ≠ Kψ := by
    have hne := relClosure_delayAffineConeBall_ne_coneTranslate hr ψhat hρ
    rwa [delayAffineConeBall_eq_ball_inter_coneTranslate] at hne
  obtain ⟨u_ρ, hu_front_D, lam_ρ, hlam_pos, heq_u⟩ :=
    exists_pos_eigenvalue_birkhoffKellogg_coneTranslate hK₀ hD_open hD_bdd hψ_mem hS_ne_Kψ
      hF_cont hF_maps hF_comp hinf_pos
  have hu_front : u_ρ ∈ relFrontier Kψ (delayAffineConeBall hr ψhat ρ) := by
    rwa [delayAffineConeBall_eq_ball_inter_coneTranslate]
  have hu_nonneg : ∀ x : Set.Icc (-r) 1, 0 ≤ u_ρ x := fun x ↦ by
    have hu_Kψ : u_ρ ∈ Kψ := relFrontier_subset_left _ _ hu_front
    rw [mem_coneTranslate_iff, mem_delayZeroCone_iff] at hu_Kψ
    have hsub_nn : 0 ≤ (u_ρ - ψhat) x := hu_Kψ.1 x
    rw [ContDiffIcc.sub_apply] at hsub_nn
    linarith [prolongInitialDatum_nonneg j hψ x]
  exact ⟨lam_ρ, u_ρ, hlam_pos, hu_front, hu_nonneg,
    (solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp j hr ψ hF B lam_ρ u_ρ).mpr heq_u⟩

/-- **Classical $C^4$ version of Theorem 3.2**: under the hypotheses of
`exists_pos_eigenvalue_fourthOrderFBVP`, if in addition $F$ is jointly continuous on
$[0, 1] \times C^2([-r, 0], \mathbb{R})$, then $u_\rho \in \partial K_{\widehat\psi_j, \rho}$
satisfies the classical $C^4([0, 1], \mathbb{R})$ equation
$u_\rho^{(4)}(t) + \lambda_\rho F(t, (u_\rho)_t) = 0$ everywhere on $[0, 1]$. -/
theorem exists_pos_classical_fourthOrderFBVP (j : Fin 4) {r : ℝ} (hr : 0 < r)
    {ψ : ContDiffIcc 2 (-r) 0 ℝ} (hψ : IsAdmissibleInitialDatum hr ψ)
    {F : Set.Icc (0 : ℝ) 1 → ContDiffIcc 2 (-r) 0 ℝ → ℝ}
    (hF : IsCaratheodoryNonlinearity r F) (hF_cont : Continuous (Function.uncurry F))
    (B : ContDiffIcc 2 (-r) 1 ℝ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (δ_ρ : C(Set.Icc (0 : ℝ) 1, ℝ)) (hδ_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ δ_ρ t)
    (hF_lower : ∀ (t : Set.Icc (0 : ℝ) 1) (ϕ : ContDiffIcc 2 (-r) 0 ℝ),
      ‖ϕ‖ ≤ ρ + ‖prolongInitialDatum j hr ψ‖ → δ_ρ t ≤ F t ϕ)
    (hB_cont : ContinuousOn B
      (relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ)))
    (hB_bdd : Bornology.IsBounded
      (B '' relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ)))
    (hB_nonneg : ∀ u ∈ relClosure (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
      (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ), 0 ≤ B u)
    {η_ρ : ℝ} (hη_nonneg : 0 ≤ η_ρ)
    (hB_lower : ∀ u ∈ relFrontier (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
      (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ), η_ρ ≤ B u)
    (hcond_c : 0 < ⨆ t : Set.Icc (0 : ℝ) 1,
      (boundaryPoly j 3 t.1 * η_ρ + ∫ s : Set.Icc (0 : ℝ) 1, greenKernel j t.1 s.1 * δ_ρ s)) :
    ∃ (lam_ρ : ℝ) (u_ρ : ContDiffIcc 2 (-r) 1 ℝ),
      0 < lam_ρ ∧
      u_ρ ∈ relFrontier (coneTranslate (prolongInitialDatum j hr ψ) (delayZeroCone r))
        (delayAffineConeBall hr (prolongInitialDatum j hr ψ) ρ) ∧
      (∀ x : Set.Icc (-r) 1, 0 ≤ u_ρ x) ∧
      SolvesClassicalFBVP j hr ψ F B lam_ρ u_ρ := by
  obtain ⟨lam_ρ, u_ρ, hlam_pos, hu_front, hu_nonneg, hsol_car⟩ :=
    exists_pos_eigenvalue_fourthOrderFBVP j hr hψ hF B hρ δ_ρ hδ_nonneg hF_lower hB_cont hB_bdd
      hB_nonneg hη_nonneg hB_lower hcond_c
  have heq :=
    (solvesCaratheodoryFBVP_iff_eq_add_smul_perturbedHammersteinOp j hr ψ hF B lam_ρ u_ρ).mp
      hsol_car
  exact ⟨lam_ρ, u_ρ, hlam_pos, hu_front, hu_nonneg,
    solvesClassicalFBVP_of_eq_add_smul_perturbedHammersteinOp j hr ψ hF hF_cont B lam_ρ u_ρ heq⟩

end MainExistence

end Papers.arxiv_2209_04619



