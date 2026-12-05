module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v1), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import PaperLib.Analysis.ODE.InvolutiveDistribution
public import Papers.arxiv_2210_05046.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Involutivity of Distributions and Nilpotency of the Closed-Loop Koopman Generator

This module formalizes the geometric equivalence between involutivity of the iterated adjoint
control distribution and local nilpotency of the closed-loop Koopman generator, together with
genuine-carrier sharpness counterexamples, for `arXiv:2210.05046v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.05046».ctrlDistFrame`, `Papers.«arxiv-2210.05046».contDiffOn_adVecField`,
  `Papers.«arxiv-2210.05046».lieDeriv_adVecField_eq_zero`,
  `Papers.«arxiv-2210.05046».lieDeriv_adVecField_antidiag`,
  `Papers.«arxiv-2210.05046».hasRelativeDegreeOn_of_annihilates_ctrlDistFrame`: the `(r - 1)`-frame
  `{g, ad_f g, ..., ad_f^{r-2} g}`, smoothness of iterated Lie-bracket adjoints, anti-triangular
  Leibniz pairing, and characterization of relative degree via annihilating differentials.
* `Papers.«arxiv-2210.05046».linearIndependent_fderiv_lieDeriv_iterate`,
  `Papers.«arxiv-2210.05046».linearIndependent_adVecField_of_hasRelativeDegreeOn`,
  `Papers.«arxiv-2210.05046».linearIndependent_domRestrict_lieDeriv_iterate`: linear independence
  of iterated Lie differentials, iterated adjoint vector fields, and restricted observables.
* `Papers.«arxiv-2210.05046».koopmanGenOn_closedLoop_pow_lt`,
  `Papers.«arxiv-2210.05046».koopmanGenOn_closedLoop_pow_eq_zero`,
  `Papers.«arxiv-2210.05046».isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn`,
  `Papers.«arxiv-2210.05046».cyclicSubspace_koopmanGenOn_invariant_and_finrank`,
  `Papers.«arxiv-2210.05046».lieDeriv_closedLoop_stateTransform_eq_brunovsky`,
  `Papers.«arxiv-2210.05046».isGateauxStableSubspace_closedLoop_bcf_iff`,
  `Papers.«arxiv-2210.05046».hasRelativeDegreeOn_of_isLocallyNilpotentWithIndex`: closed-loop
  Koopman generator nilpotency, cyclic invariance, Brunovsky representation, Gâteaux stability,
  and operator-level converse.
* `Papers.«arxiv-2210.05046».exists_family_nilpotent_koopman_of_involutive`,
  `Papers.«arxiv-2210.05046».exists_nilpotent_koopman_of_involutive`,
  `Papers.«arxiv-2210.05046».involutive_iff_exists_nilpotent_koopman_fullState`,
  `Papers.«arxiv-2210.05046».forward_koopman_nilpotent_counterexample_zero_drift`,
  `Papers.«arxiv-2210.05046».converse_koopman_nilpotent_counterexample_r3_n4`,
  `Papers.«arxiv-2210.05046».converse_koopman_nilpotent_counterexample_single_open`: Frobenius
  construction of nilpotent closed-loop Koopman observables, full-state local equivalence, and
  genuine-carrier counterexamples when `ad_f^{r-1} g ∈ Δ`, `r < dim E`, or nilpotency is tested on
  only a single disconnected open set.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v1`):
  - Subsection III-A (`\label{thm:Koopman-nilpotent}`, lines 785–813) and Appendix A
    (`\label{app:proof_koopman_nilpotent}`, lines 1336–1373).

## Formalization notes

In `arXiv:2210.05046v1` (`\label{thm:Koopman-nilpotent}`), the forward implication requires
transversality `ad_f^{r-1} g(x₀) ∉ Δ(x₀)` (ensured by linear independence of
`{g, ad_f g, ..., ad_f^{r-1} g}` at `x₀`), and the local converse implication holds in full-state
dimension `r = dim E` across nonempty open subsets `V ⊆ W` (preventing observables that vanish near
`x₀`) but fails for partial relative degree `r < dim E`; see
`forward_koopman_nilpotent_counterexample_zero_drift`,
`converse_koopman_nilpotent_counterexample_r3_n4`,
`converse_koopman_nilpotent_counterexample_single_open`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_05046

open Set Filter Matrix
open scoped Topology ContDiff BoundedContinuousFunction

/-! ### 1. Iterated adjoint smoothness, Leibniz pairing, and linear independence -/

section AdjointAndRelativeDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `(r - 1)`-frame `(i : Fin (r - 1)) ↦ ad_f^i g` spanning the control distribution
`Δ = span{g, ad_f g, ..., ad_f^{r-2} g}`. -/
noncomputable def ctrlDistFrame (f g : E → E) (r : ℕ) (i : Fin (r - 1)) (x : E) : E :=
  adVecField f g (i : ℕ) x

theorem ctrlDistFrame_def (f g : E → E) (r : ℕ) :
    ctrlDistFrame f g r = fun (i : Fin (r - 1)) (x : E) ↦ adVecField f g (i : ℕ) x := by rfl

@[simp, grind =]
theorem ctrlDistFrame_apply (f g : E → E) (r : ℕ) (i : Fin (r - 1)) (x : E) :
    ctrlDistFrame f g r i x = adVecField f g (i : ℕ) x := by rfl

/-- Smoothness of the `j`-th iterated Lie-bracket adjoint `adVecField f g j` on an open set `U`:
if `f` and `g` are `C^{m + j}` on `U`, then `ad_f^j g` is `C^m` on `U`. -/
theorem contDiffOn_adVecField {U : Set E} (hU : IsOpen U) {f g : E → E} {m j : ℕ}
    (hf : ContDiffOn ℝ (m + j : ℕ) f U) (hg : ContDiffOn ℝ (m + j : ℕ) g U) :
    ContDiffOn ℝ (m : ℕ) (adVecField f g j) U := by
  induction j generalizing m with
  | zero =>
    rw [adVecField_zero]
    simpa using hg
  | succ j ih =>
    rw [adVecField_succ]
    have hf_step : ContDiffOn ℝ ((m + 1) + j : ℕ) f U := by
      refine hf.of_le ?_; norm_cast; omega
    have hg_step : ContDiffOn ℝ ((m + 1) + j : ℕ) g U := by
      refine hg.of_le ?_; norm_cast; omega
    have had : ContDiffOn ℝ (m + 1 : ℕ) (adVecField f g j) U := ih hf_step hg_step
    have hf_m1 : ContDiffOn ℝ (m + 1 : ℕ) f U := by
      refine hf.of_le ?_; norm_cast; omega
    intro x hx
    have hf_at : ContDiffAt ℝ (m + 1 : ℕ) f x := hf_m1.contDiffAt (hU.mem_nhds hx)
    have had_at : ContDiffAt ℝ (m + 1 : ℕ) (adVecField f g j) x :=
      had.contDiffAt (hU.mem_nhds hx)
    exact (hf_at.lieBracket_vectorField had_at (by norm_cast)).contDiffWithinAt

/-- `C^∞` smoothness of `adVecField f g j` on an open set `U`. -/
theorem contDiffOn_infty_adVecField {U : Set E} (hU : IsOpen U) (j : ℕ) {f g : E → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (adVecField f g j) U := by
  rw [contDiffOn_infty]
  intro m
  have hle : ((m + j : ℕ) : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : ((m + j : ℕ) : ℕ∞) ≤ ⊤)
  exact contDiffOn_adVecField hU (hf.of_le hle) (hg.of_le hle)

private lemma lieDeriv_adVecField_succ_apply {U : Set E} (hU : IsOpen U) {f g : E → E}
    {r : ℕ} {h : E → ℝ} (hf : ContDiffOn ℝ (r - 1 : ℕ) f U)
    (hg : ContDiffOn ℝ (r - 1 : ℕ) g U) (hh : ContDiffOn ℝ (r : ℕ) h U)
    {m j : ℕ} (hm : m + 2 ≤ r) (hj : j + 1 ≤ r - 1) {x : E} (hx : x ∈ U) :
    lieDeriv (adVecField f g (j + 1)) ((lieDeriv f)^[m] h) x =
      lieDeriv f (lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h)) x -
        lieDeriv (adVecField f g j) ((lieDeriv f)^[m + 1] h) x := by
  rw [adVecField_succ, lieDeriv_iterate_succ]
  have hφ_c2_on : ContDiffOn ℝ (2 : ℕ) ((lieDeriv f)^[m] h) U := by
    refine contDiffOn_lieDeriv_iterate hU 2 m (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  have hφ_c2 : ContDiffAt ℝ 2 ((lieDeriv f)^[m] h) x :=
    hφ_c2_on.contDiffAt (hU.mem_nhds hx)
  have hf_c1 : ContDiffOn ℝ (1 : ℕ) f U := by
    refine hf.of_le ?_; norm_cast; omega
  have hf_diff : DifferentiableAt ℝ f x :=
    (hf_c1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have had_c1 : ContDiffOn ℝ (1 : ℕ) (adVecField f g j) U := by
    refine contDiffOn_adVecField hU (hf.of_le ?_) (hg.of_le ?_) <;>
    · norm_cast; omega
  have had_diff : DifferentiableAt ℝ (adVecField f g j) x :=
    (had_c1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  exact lieDeriv_lieBracket hφ_c2 hf_diff had_diff

/-- Above-antidiagonal vanishing of the Leibniz pairing: under `IsFeedbackStableCyclicOn f g U r h`,
`L_{ad_f^j g} (L_f^m h)(x) = 0` for every `x ∈ U` whenever `m + j + 1 < r`. -/
theorem lieDeriv_adVecField_eq_zero {U : Set E} (hU : IsOpen U) {f g : E → E} {r : ℕ}
    {h : E → ℝ} (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) (hstab : IsFeedbackStableCyclicOn f g U r h)
    {m j : ℕ} (hmj : m + j + 1 < r) {x : E} (hx : x ∈ U) :
    lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h) x = 0 := by
  induction j generalizing m x with
  | zero =>
    rw [adVecField_zero]
    exact isFeedbackStableCyclicOn_iff.mp hstab m (by omega) x hx
  | succ j ih =>
    rw [lieDeriv_adVecField_succ_apply hU hf hg hh (by omega) (by omega) hx]
    have hev : lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih (by omega) hy
    have hfirst : lieDeriv f (lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h)) x = 0 := by
      rw [lieDeriv_apply, hev.fderiv_eq]
      simp
    rw [hfirst, ih (by omega) hx, sub_zero]

/-- Antidiagonal Leibniz identity: under `IsFeedbackStableCyclicOn f g U r h`, for all `j < r`
and `x ∈ U`, `L_{ad_f^j g} (L_f^{r - 1 - j} h)(x) = (-1)^j L_g (L_f^{r - 1} h)(x)`. -/
theorem lieDeriv_adVecField_antidiag {U : Set E} (hU : IsOpen U) {f g : E → E} {r : ℕ}
    {h : E → ℝ} (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) (hstab : IsFeedbackStableCyclicOn f g U r h)
    {j : ℕ} (hj : j < r) {x : E} (hx : x ∈ U) :
    lieDeriv (adVecField f g j) ((lieDeriv f)^[r - 1 - j] h) x =
      (-1 : ℝ) ^ j * lieDeriv g ((lieDeriv f)^[r - 1] h) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    set m := r - 1 - (j + 1)
    rw [lieDeriv_adVecField_succ_apply hU hf hg hh (by omega) (by omega) hx]
    have hev : lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact lieDeriv_adVecField_eq_zero hU hf hg hh hstab (by omega) hy
    have hfirst : lieDeriv f (lieDeriv (adVecField f g j) ((lieDeriv f)^[m] h)) x = 0 := by
      rw [lieDeriv_apply, hev.fderiv_eq]
      simp
    have hm1 : m + 1 = r - 1 - j := by omega
    rw [hfirst, hm1, ih (by omega), pow_succ']
    ring

/-- Converse Leibniz criterion for relative degree: if `dh` annihilates `ctrlDistFrame f g r` on
`U` while pairing non-trivially with `ad_f^{r-1} g` everywhere on `U`, then `h` has relative
degree `r` on `U`. -/
theorem hasRelativeDegreeOn_of_annihilates_ctrlDistFrame {U : Set E} (hU : IsOpen U)
    {f g : E → E} {r : ℕ} {h : E → ℝ} (hr : 1 ≤ r)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U)
    (hann : ∀ x ∈ U, ∀ i : Fin (r - 1), fderiv ℝ h x (ctrlDistFrame f g r i x) = 0)
    (hne : ∀ x ∈ U, fderiv ℝ h x (adVecField f g (r - 1) x) ≠ 0) :
    HasRelativeDegreeOn f g U r h := by
  have hzero : ∀ k j : ℕ, k + j + 1 < r →
      ∀ x ∈ U, lieDeriv (adVecField f g j) ((lieDeriv f)^[k] h) x = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj x hx
      rw [lieDeriv_iterate_zero, lieDeriv_apply]
      simpa [ctrlDistFrame_apply] using hann x hx ⟨j, by omega⟩
    | succ k ih =>
      intro j hj x hx
      have hbr := lieDeriv_adVecField_succ_apply hU hf hg hh (m := k) (j := j)
        (by omega) (by omega) hx
      have hev : lieDeriv (adVecField f g j) ((lieDeriv f)^[k] h) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih j (by omega) y hy
      have hfirst : lieDeriv f (lieDeriv (adVecField f g j) ((lieDeriv f)^[k] h)) x = 0 := by
        rw [lieDeriv_apply, hev.fderiv_eq]
        simp
      have hsecond : lieDeriv (adVecField f g (j + 1)) ((lieDeriv f)^[k] h) x = 0 :=
        ih (j + 1) (by omega) x hx
      linarith
  have hstab : IsFeedbackStableCyclicOn f g U r h := by
    rw [isFeedbackStableCyclicOn_iff]
    intro k hk x hx
    simpa using hzero k 0 (by omega) x hx
  rw [hasRelativeDegreeOn_iff]
  refine ⟨hr, isFeedbackStableCyclicOn_iff.mp hstab, fun x hx hc ↦ ?_⟩
  have hant := lieDeriv_adVecField_antidiag hU hf hg hh hstab (by omega : r - 1 < r) hx
  rw [Nat.sub_self, lieDeriv_iterate_zero, lieDeriv_apply, hc, mul_zero] at hant
  exact hne x hx hant

private lemma linearIndependent_of_antidiag_pairing {r : ℕ} {M N : Type*}
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (B : M →ₗ[ℝ] N →ₗ[ℝ] ℝ) (u : Fin r → M) (v : Fin r → N)
    (hzero : ∀ i j : Fin r, (i : ℕ) + (j : ℕ) + 1 < r → B (u i) (v j) = 0)
    (hne : ∀ j : Fin r, ∀ i : Fin r, (i : ℕ) = r - 1 - (j : ℕ) → B (u i) (v j) ≠ 0) :
    LinearIndependent ℝ u := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstep : ∀ n : ℕ, (hn : n < r) → c ⟨r - 1 - n, by omega⟩ = 0 := by
    intro n
    refine Nat.strongRecOn n fun j ih hj ↦ ?_
    have heval : (B (∑ i : Fin r, c i • u i)) (v ⟨j, hj⟩) = 0 := by
      rw [hc, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at heval
    have hsingle :
        ∑ i : Fin r, (B (c i • u i)) (v ⟨j, hj⟩) =
          c ⟨r - 1 - j, by omega⟩ * B (u ⟨r - 1 - j, by omega⟩) (v ⟨j, hj⟩) := by
      rw [Finset.sum_eq_single ⟨r - 1 - j, by omega⟩]
      · simp
      · intro i _ hine
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hval : (i : ℕ) ≠ r - 1 - j := fun hq ↦ hine (Fin.ext hq)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have hij : (i : ℕ) + ((⟨j, hj⟩ : Fin r) : ℕ) + 1 < r := by dsimp; omega
          rw [hzero i ⟨j, hj⟩ hij, mul_zero]
        · have hm_lt : r - 1 - (i : ℕ) < j := by omega
          have hi_eq : i = ⟨r - 1 - (r - 1 - (i : ℕ)), by omega⟩ := by
            ext; dsimp; omega
          rw [hi_eq, ih (r - 1 - (i : ℕ)) hm_lt (by omega), zero_mul]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    rw [hsingle, mul_eq_zero] at heval
    exact heval.resolve_right (hne ⟨j, hj⟩ ⟨r - 1 - j, by omega⟩ rfl)
  intro k
  have hk_eq : k = ⟨r - 1 - (r - 1 - (k : ℕ)), by omega⟩ := by
    ext; dsimp; omega
  rw [hk_eq]
  exact hstep (r - 1 - (k : ℕ)) (by omega)

/-- Pointwise linear independence of the differentials
`{dh(x), d(L_f h)(x), ..., d(L_f^{r-1} h)(x)}` at every `x ∈ U` when `h` has relative degree `r`
on `U`. -/
theorem linearIndependent_fderiv_lieDeriv_iterate {U : Set E} (hU : IsOpen U) {f g : E → E}
    {r : ℕ} {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) {x : E} (hx : x ∈ U) :
    LinearIndependent ℝ (fun k : Fin r ↦ fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x) := by
  let B : (E →L[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun ℓ ↦ (ℓ : E →ₗ[ℝ] ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine linearIndependent_of_antidiag_pairing B
    (fun k : Fin r ↦ fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x)
    (fun j : Fin r ↦ adVecField f g (j : ℕ) x) ?_ ?_
  · intro i j hij
    dsimp [B]
    rw [← lieDeriv_apply]
    exact lieDeriv_adVecField_eq_zero hU hf hg hh hr.isFeedbackStableCyclicOn hij hx
  · intro j i hij
    dsimp [B]
    rw [← lieDeriv_apply, hij,
      lieDeriv_adVecField_antidiag hU hf hg hh hr.isFeedbackStableCyclicOn j.2 hx]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((hasRelativeDegreeOn_iff.mp hr).2.2 x hx)

/-- Pointwise linear independence of `{g(x), ad_f g(x), ..., ad_f^{r-1} g(x)}` at every `x ∈ U`
when `h` has relative degree `r` on `U`. -/
theorem linearIndependent_adVecField_of_hasRelativeDegreeOn {U : Set E} (hU : IsOpen U)
    {f g : E → E} {r : ℕ} {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) {x : E} (hx : x ∈ U) :
    LinearIndependent ℝ (fun j : Fin r ↦ adVecField f g (j : ℕ) x) := by
  let evalCLM : (E →L[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun ℓ ↦ (ℓ : E →ₗ[ℝ] ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine linearIndependent_of_antidiag_pairing evalCLM.flip
    (fun j : Fin r ↦ adVecField f g (j : ℕ) x)
    (fun k : Fin r ↦ fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x) ?_ ?_
  · intro j k hjk
    dsimp [evalCLM]
    rw [← lieDeriv_apply]
    exact lieDeriv_adVecField_eq_zero hU hf hg hh hr.isFeedbackStableCyclicOn
      (by omega : (k : ℕ) + (j : ℕ) + 1 < r) hx
  · intro k j hjk
    dsimp [evalCLM]
    have hkj : (k : ℕ) = r - 1 - (j : ℕ) := by omega
    rw [← lieDeriv_apply, hkj,
      lieDeriv_adVecField_antidiag hU hf hg hh hr.isFeedbackStableCyclicOn j.2 hx]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ((hasRelativeDegreeOn_iff.mp hr).2.2 x hx)

/-- Linear independence of the restricted observables `{h|_U, (L_f h)|_U, ..., (L_f^{r-1} h)|_U}`
over `ℝ` on a nonempty open domain `U` when `h` has relative degree `r` on `U`. -/
theorem linearIndependent_domRestrict_lieDeriv_iterate {U : Set E} (hU : IsOpen U)
    (hUne : U.Nonempty) {f g : E → E} {r : ℕ} {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) :
    LinearIndependent ℝ (fun k : Fin r ↦ U.domRestrict ((lieDeriv f)^[(k : ℕ)] h)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hUne
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev : (∑ k : Fin r, c k • (lieDeriv f)^[(k : ℕ)] h) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    have hy0 := congrFun hc ⟨y, hy⟩
    simpa [Finset.sum_apply, Set.domRestrict] using hy0
  have hhas : ∀ s : Finset (Fin r),
      HasFDerivAt (∑ k ∈ s, c k • (lieDeriv f)^[(k : ℕ)] h)
        (∑ k ∈ s, c k • fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x₀) x₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      change HasFDerivAt (fun _ : E ↦ (0 : ℝ)) 0 x₀
      exact hasFDerivAt_const (0 : ℝ) x₀
    | @insert k s hk ih =>
      have hc1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[(k : ℕ)] h) U := by
        refine contDiffOn_lieDeriv_iterate hU 1 (k : ℕ) (hf.of_le ?_) (hh.of_le ?_) <;>
        · norm_cast; omega
      have hterm : HasFDerivAt (c k • (lieDeriv f)^[(k : ℕ)] h)
          (c k • fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x₀) x₀ :=
        ((hc1.contDiffAt (hU.mem_nhds hx₀)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (c k)
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact hterm.add ih
  have hzero : ∑ k : Fin r, c k • fderiv ℝ ((lieDeriv f)^[(k : ℕ)] h) x₀ = 0 := by
    rw [← (hhas Finset.univ).fderiv, hev.fderiv_eq]
    simp
  exact Fintype.linearIndependent_iff.mp
    (linearIndependent_fderiv_lieDeriv_iterate hU hr hf hg hh hx₀) c hzero

/-- Continuity of `linearizingAlpha f g r h` on an open set `U` where `h` is `C^r` and has
relative degree `r`. -/
theorem continuousOn_linearizingAlpha {U : Set E} (hU : IsOpen U) {f g : E → E} {r : ℕ}
    {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContinuousOn g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) :
    ContinuousOn (linearizingAlpha f g r h) U := by
  have hr_ge : 1 ≤ r := (hasRelativeDegreeOn_iff.mp hr).1
  have hne : ∀ x ∈ U, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0 :=
    (hasRelativeDegreeOn_iff.mp hr).2.2
  have hlfr : ContinuousOn ((lieDeriv f)^[r] h) U := by
    have hc0 : ContDiffOn ℝ (0 : ℕ) ((lieDeriv f)^[r] h) U := by
      refine contDiffOn_lieDeriv_iterate hU 0 r (hf.of_le ?_) (hh.of_le ?_) <;>
      · norm_cast; omega
    exact hc0.continuousOn
  have hlfr1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[r - 1] h) U := by
    refine contDiffOn_lieDeriv_iterate hU 1 (r - 1) (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  have hlg : ContinuousOn (lieDeriv g ((lieDeriv f)^[r - 1] h)) U := by
    have hg0 : ContDiffOn ℝ 0 g U := contDiffOn_zero.mpr hg
    exact (contDiffOn_lieDeriv hU hg0 hlfr1).continuousOn
  rw [linearizingAlpha_def]
  exact ((hlg.inv₀ hne).neg).mul hlfr

end AdjointAndRelativeDegree

/-! ### 2. Closed-loop Koopman nilpotency, Gâteaux stability, and Brunovsky dynamics -/

section ClosedLoopNilpotency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under `IsFeedbackStableCyclicOn f g U r h`, for any feedback law `α : E → ℝ` and every `k < r`,
the `k`-th iterate of the closed-loop Koopman generator `koopmanGenOn (closedLoopField f g α) U`
agrees on `h|_U` with `(L_f^k h)|_U`. -/
theorem koopmanGenOn_closedLoop_pow_lt (α : E → ℝ) {U : Set E} (hU : IsOpen U) {f g : E → E}
    {r : ℕ} {h : E → ℝ} (hstab : IsFeedbackStableCyclicOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hh : ContDiffOn ℝ (r : ℕ) h U)
    {k : ℕ} (hk : k < r) :
    ((koopmanGenOn (closedLoopField f g α) U) ^ k) (U.domRestrict h) =
      U.domRestrict ((lieDeriv f)^[k] h) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih (by omega)]
    ext x
    have hc1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[k] h) U := by
      refine contDiffOn_lieDeriv_iterate hU 1 k (hf.of_le ?_) (hh.of_le ?_) <;>
      · norm_cast; omega
    have hdiff : DifferentiableAt ℝ ((lieDeriv f)^[k] h) x.1 :=
      (hc1.contDiffAt (hU.mem_nhds x.2)).differentiableAt one_ne_zero
    rw [koopmanGenOn_closedLoopField, koopmanGenOn_restrict_apply f hU x hdiff,
      koopmanGenOn_restrict_apply g hU x hdiff,
      isFeedbackStableCyclicOn_iff.mp hstab k hk x.1 x.2, mul_zero, add_zero]
    exact (lieDeriv_iterate_succ_apply f k h x.1).symm

/-- With the feedback-linearizing drift cancellation `α = linearizingAlpha f g r h`, the `r`-th
power of the closed-loop Koopman generator annihilates `h|_U`. -/
theorem koopmanGenOn_closedLoop_pow_eq_zero {U : Set E} (hU : IsOpen U) {f g : E → E}
    {r : ℕ} {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hh : ContDiffOn ℝ (r : ℕ) h U) :
    ((koopmanGenOn (closedLoopField f g (linearizingAlpha f g r h)) U) ^ r)
      (U.domRestrict h) = 0 := by
  have hr1 : 1 ≤ r := (hasRelativeDegreeOn_iff.mp hr).1
  have hne : ∀ x ∈ U, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0 :=
    (hasRelativeDegreeOn_iff.mp hr).2.2
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
  rw [hr_eq, pow_succ', mul_apply_eq_comp,
    koopmanGenOn_closedLoop_pow_lt _ hU hr.isFeedbackStableCyclicOn hf hh (by omega)]
  ext x
  have hc1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[r - 1] h) U := by
    refine contDiffOn_lieDeriv_iterate hU 1 (r - 1) (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  have hdiff : DifferentiableAt ℝ ((lieDeriv f)^[r - 1] h) x.1 :=
    (hc1.contDiffAt (hU.mem_nhds x.2)).differentiableAt one_ne_zero
  rw [koopmanGenOn_closedLoopField, koopmanGenOn_restrict_apply f hU x hdiff,
    koopmanGenOn_restrict_apply g hU x hdiff, ← lieDeriv_iterate_succ_apply, ← hr_eq,
    linearizingAlpha_apply]
  have hgx := hne x.1 x.2
  change (lieDeriv f)^[r] h x.1 +
      -(lieDeriv g ((lieDeriv f)^[r - 1] h) x.1)⁻¹ * (lieDeriv f)^[r] h x.1 *
        lieDeriv g ((lieDeriv f)^[r - 1] h) x.1 = 0
  have hcancel :
      -(lieDeriv g ((lieDeriv f)^[r - 1] h) x.1)⁻¹ * (lieDeriv f)^[r] h x.1 *
          lieDeriv g ((lieDeriv f)^[r - 1] h) x.1 =
        -(lieDeriv f)^[r] h x.1 := by
    calc
      -(lieDeriv g ((lieDeriv f)^[r - 1] h) x.1)⁻¹ * (lieDeriv f)^[r] h x.1 *
            lieDeriv g ((lieDeriv f)^[r - 1] h) x.1 =
          -((lieDeriv g ((lieDeriv f)^[r - 1] h) x.1)⁻¹ *
            lieDeriv g ((lieDeriv f)^[r - 1] h) x.1) * (lieDeriv f)^[r] h x.1 := by ring
      _ = -(lieDeriv f)^[r] h x.1 := by rw [inv_mul_cancel₀ hgx]; ring
  rw [hcancel, add_neg_cancel]

/-- If `h` has relative degree `r` on a nonempty open domain `U`, then the closed-loop Koopman
generator under `linearizingAlpha f g r h` is locally nilpotent with index `r` at `h|_U`. -/
theorem isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn {U : Set E}
    (hU : IsOpen U) (hUne : U.Nonempty) {f g : E → E} {r : ℕ} {h : E → ℝ}
    (hr : HasRelativeDegreeOn f g U r h) (hf : ContDiffOn ℝ (r - 1 : ℕ) f U)
    (hg : ContDiffOn ℝ (r - 1 : ℕ) g U) (hh : ContDiffOn ℝ (r : ℕ) h U) :
    IsLocallyNilpotentWithIndex
      (koopmanGenOn (closedLoopField f g (linearizingAlpha f g r h)) U) r
      (U.domRestrict h) := by
  rw [isLocallyNilpotentWithIndex_iff]
  refine ⟨fun k hk ↦ ?_, koopmanGenOn_closedLoop_pow_eq_zero hU hr hf hh⟩
  rw [koopmanGenOn_closedLoop_pow_lt _ hU hr.isFeedbackStableCyclicOn hf hh hk]
  exact (linearIndependent_domRestrict_lieDeriv_iterate hU hUne hr hf hg hh).ne_zero ⟨k, hk⟩

/-- Under `IsFeedbackStableCyclicOn f g U r h`, the `r`-step cyclic subspace of the closed-loop
Koopman generator at `h|_U` coincides with the open-loop `r`-step cyclic subspace
`span{h|_U, (L_f h)|_U, ..., (L_f^{r-1} h)|_U}`. -/
theorem cyclicSubspace_koopmanGenOn_closedLoop_eq (α : E → ℝ) {U : Set E} (hU : IsOpen U)
    {f g : E → E} {r : ℕ} {h : E → ℝ} (hstab : IsFeedbackStableCyclicOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hh : ContDiffOn ℝ (r : ℕ) h U) :
    cyclicSubspace (koopmanGenOn (closedLoopField f g α) U) r (U.domRestrict h) =
      cyclicSubspace (koopmanGenOn f U) r (U.domRestrict h) := by
  rw [cyclicSubspace_def, cyclicSubspace_def]
  congr 1
  ext φ
  constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩ <;> dsimp only
  · rw [koopmanGenOn_closedLoop_pow_lt α hU hstab hf hh k.2,
      koopmanGenOn_pow_restrict_of_contDiffOn f hU
        (hf.of_le (by norm_cast; omega)) (hh.of_le (by norm_cast; omega))]
  · rw [koopmanGenOn_closedLoop_pow_lt α hU hstab hf hh k.2,
      koopmanGenOn_pow_restrict_of_contDiffOn f hU
        (hf.of_le (by norm_cast; omega)) (hh.of_le (by norm_cast; omega))]

/-- Invariance and dimension `r` of the closed-loop Koopman cyclic subspace generated by `h|_U`
under `linearizingAlpha f g r h`. -/
theorem cyclicSubspace_koopmanGenOn_invariant_and_finrank {U : Set E} (hU : IsOpen U)
    (hUne : U.Nonempty) {f g : E → E} {r : ℕ} {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hg : ContDiffOn ℝ (r - 1 : ℕ) g U)
    (hh : ContDiffOn ℝ (r : ℕ) h U) :
    let T := koopmanGenOn (closedLoopField f g (linearizingAlpha f g r h)) U
    IsInvariantSubspace T (cyclicSubspace T r (U.domRestrict h)) ∧
      Module.finrank ℝ (cyclicSubspace T r (U.domRestrict h)) = r := by
  have hnil := isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn
    hU hUne hr hf hg hh
  exact ⟨isInvariantSubspace_cyclicSubspace_of_pow_eq_zero
    (isLocallyNilpotentWithIndex_iff.mp hnil).2, finrank_cyclicSubspace_eq hnil⟩

/-- Closed-loop Brunovsky shift identity: along `closedLoopField f g (linearizingAlpha f g r h)`,
the coordinate vector `H(x) = stateTransform f r h x` satisfies `L_{f + α g} H(x) = A H(x)` at
every `x ∈ U`. -/
theorem lieDeriv_closedLoop_stateTransform_eq_brunovsky {U : Set E} {f g : E → E} {r : ℕ}
    {h : E → ℝ} (hr : HasRelativeDegreeOn f g U r h) {x : E} (hx : x ∈ U) (i : Fin r) :
    lieDeriv (closedLoopField f g (linearizingAlpha f g r h))
      (fun y ↦ stateTransform f r h y i) x =
        (brunovskyA r *ᵥ stateTransform f r h x) i := by
  have hfun : (fun y ↦ stateTransform f r h y i) = (lieDeriv f)^[(i : ℕ)] h := by
    ext y; exact stateTransform_apply f r h y i
  rw [hfun, lieDeriv_closedLoopField, brunovskyA_mulVec_apply]
  split_ifs with hlt
  · rw [(hasRelativeDegreeOn_iff.mp hr).2.1 (i : ℕ) hlt x hx, mul_zero, add_zero,
      stateTransform_apply, lieDeriv_iterate_succ_apply]
  · have hi_eq : (i : ℕ) = r - 1 := by omega
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [hi_eq, ← lieDeriv_iterate_succ_apply, hr_eq, linearizingAlpha_apply]
    have hgx := (hasRelativeDegreeOn_iff.mp hr).2.2 x hx
    calc
      (lieDeriv f)^[r] h x +
            -(lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ * (lieDeriv f)^[r] h x *
              lieDeriv g ((lieDeriv f)^[r - 1] h) x =
          (lieDeriv f)^[r] h x -
            ((lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ *
              lieDeriv g ((lieDeriv f)^[r - 1] h) x) * (lieDeriv f)^[r] h x := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hgx]; ring

/-- Affine closed-loop observable map `α ↦ a + α * b` on bounded continuous scalar functions
`X₀ →ᵇ ℝ`. -/
def closedLoopBcfMap {X₀ : Type*} [TopologicalSpace X₀] (a b : X₀ →ᵇ ℝ) (α : X₀ →ᵇ ℝ) :
    X₀ →ᵇ ℝ :=
  a + α * b

theorem closedLoopBcfMap_def {X₀ : Type*} [TopologicalSpace X₀] (a b : X₀ →ᵇ ℝ) :
    closedLoopBcfMap a b = fun α : X₀ →ᵇ ℝ ↦ a + α * b := by rfl

@[simp, grind =]
theorem closedLoopBcfMap_apply {X₀ : Type*} [TopologicalSpace X₀] (a b α : X₀ →ᵇ ℝ) :
    closedLoopBcfMap a b α = a + α * b := by rfl

/-- Gâteaux stability of `closedLoopBcfMap a b` along every feedback perturbation `η : X₀ →ᵇ ℝ`
holds if and only if the control multiplier `b` vanishes identically. -/
theorem isGateauxStableSubspace_closedLoop_bcf_iff {X₀ : Type*} [TopologicalSpace X₀]
    (a b : X₀ →ᵇ ℝ) :
    (∀ η : X₀ →ᵇ ℝ, IsGateauxStableSubspace (closedLoopBcfMap a b) Set.univ η) ↔
      ∀ x : X₀, b x = 0 := by
  let L : (X₀ →ᵇ ℝ) →L[ℝ] (X₀ →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun α ↦ α * b
        map_add' := fun α₁ α₂ ↦ add_mul α₁ α₂ b
        map_smul' := fun c α ↦ smul_mul_assoc c α b }
      ‖b‖
      (fun α ↦ by
        change ‖α * b‖ ≤ ‖b‖ * ‖α‖
        rw [mul_comm ‖b‖ ‖α‖]
        exact norm_mul_le α b)
  have hgat : ∀ w : X₀ →ᵇ ℝ, HasGateauxDerivAt (closedLoopBcfMap a b) L w := by
    intro w
    have hf : HasFDerivAt (closedLoopBcfMap a b) (0 + L) w :=
      (hasFDerivAt_const a w).add L.hasFDerivAt
    rw [zero_add] at hf
    exact hf.hasGateauxDerivAt
  constructor
  · intro hstab x
    have h1 := (isGateauxStableSubspace_iff.mp (hstab 1) 0 (Set.mem_univ 0)).2
    rw [(hgat 0).gateauxDeriv] at h1
    have hx := DFunLike.congr_fun h1 x
    simpa [L] using hx
  · intro hb η
    rw [isGateauxStableSubspace_iff]
    have hb0 : b = 0 := by ext x; exact hb x
    intro w _
    refine ⟨(hgat w).gateauxDifferentiableAt, ?_⟩
    rw [(hgat w).gateauxDeriv]
    ext x
    simp [L, hb0]

/-- Operator-level converse: if the closed-loop Koopman generator `L_{f + α g}` is locally
nilpotent with index `r ≥ 1` at `h|_U`, the cyclic subspace satisfies
`IsFeedbackStableCyclicOn f g U r h`, and `L_g (L_f^{r-1} h)` is nowhere zero on `U`, then `h` has
relative degree `r` on `U` and `α` agrees on `U` with `linearizingAlpha f g r h`. -/
theorem hasRelativeDegreeOn_of_isLocallyNilpotentWithIndex {U : Set E} (hU : IsOpen U)
    {f g : E → E} {r : ℕ} {h α : E → ℝ} (hr : 1 ≤ r)
    (hf : ContDiffOn ℝ (r - 1 : ℕ) f U) (hh : ContDiffOn ℝ (r : ℕ) h U)
    (hnil : IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g α) U) r
      (U.domRestrict h))
    (hstab : IsFeedbackStableCyclicOn f g U r h)
    (hne : ∀ x ∈ U, lieDeriv g ((lieDeriv f)^[r - 1] h) x ≠ 0) :
    HasRelativeDegreeOn f g U r h ∧ ∀ x ∈ U, α x = linearizingAlpha f g r h x := by
  refine ⟨hasRelativeDegreeOn_iff.mpr ⟨hr, isFeedbackStableCyclicOn_iff.mp hstab, hne⟩, ?_⟩
  intro x hx
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  have hpow0 := (isLocallyNilpotentWithIndex_iff.mp hnil).2
  rw [hr_eq, pow_succ', mul_apply_eq_comp,
    koopmanGenOn_closedLoop_pow_lt α hU hstab hf hh (by omega)] at hpow0
  have hc1 : ContDiffOn ℝ (1 : ℕ) ((lieDeriv f)^[r - 1] h) U := by
    refine contDiffOn_lieDeriv_iterate hU 1 (r - 1) (hf.of_le ?_) (hh.of_le ?_) <;>
    · norm_cast; omega
  have hdiff : DifferentiableAt ℝ ((lieDeriv f)^[r - 1] h) x :=
    (hc1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hx0 := congrFun hpow0 ⟨x, hx⟩
  change koopmanGenOn (closedLoopField f g α) U
    (U.domRestrict ((lieDeriv f)^[r - 1] h)) ⟨x, hx⟩ = 0 at hx0
  rw [koopmanGenOn_closedLoopField, koopmanGenOn_restrict_apply f hU ⟨x, hx⟩ hdiff,
    koopmanGenOn_restrict_apply g hU ⟨x, hx⟩ hdiff, ← lieDeriv_iterate_succ_apply,
    ← hr_eq] at hx0
  have hgx := hne x hx
  rw [linearizingAlpha_apply]
  have hmul : α x * lieDeriv g ((lieDeriv f)^[r - 1] h) x = -(lieDeriv f)^[r] h x :=
    eq_neg_of_add_eq_zero_right hx0
  calc
    α x = (α x * lieDeriv g ((lieDeriv f)^[r - 1] h) x) *
          (lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hgx, mul_one]
    _ = -(lieDeriv g ((lieDeriv f)^[r - 1] h) x)⁻¹ * (lieDeriv f)^[r] h x := by
        rw [hmul]; ring

end ClosedLoopNilpotency

/-! ### 3. Frobenius equivalence and sharpness counterexamples -/

section FrobeniusNilpotencyAndCounterexamples

/-- Multi-observable forward theorem: if `ctrlDistFrame f g r` is involutive on an open set `U`
and `{g(x₀), ..., ad_f^{r-1} g(x₀)}` is linearly independent at `x₀ ∈ U`, then on an open
neighborhood `W ⊆ U` of `x₀` there exist `dim E - (r - 1) > 0` observables `h a` of class `C^r`
with linearly independent differentials and continuous feedbacks `α a` rendering each closed-loop
Koopman generator locally nilpotent of index `r` with feedback-stable cyclic subspace. -/
theorem exists_family_nilpotent_koopman_of_involutive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℕ} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {x₀ : E} (hx₀ : x₀ ∈ U) {f g : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ adVecField f g (j : ℕ) x₀))
    (hinv : VectorField.IsInvolutiveOn (ctrlDistFrame f g r) U) :
    0 < Module.finrank ℝ E - (r - 1) ∧
      ∃ (W : Set E) (h α : Fin (Module.finrank ℝ E - (r - 1)) → E → ℝ),
        W ⊆ U ∧ IsOpen W ∧ x₀ ∈ W ∧
          (∀ a, ContDiffOn ℝ (r : ℕ) (h a) W) ∧
          (∀ a, ContinuousOn (α a) W) ∧
          (∀ x ∈ W, LinearIndependent ℝ (fun a ↦ fderiv ℝ (h a) x)) ∧
          ∀ a, HasRelativeDegreeOn f g W r (h a) ∧
            IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g (α a)) W) r
              (W.domRestrict (h a)) ∧
            IsFeedbackStableCyclicOn f g W r (h a) := by
  have hk_eq : (((r - 1 : ℕ) : ℕ∞) : ℕ∞ω) + 1 = (r : ℕ) := by
    norm_cast
    omega
  have hr_le_inf : ((r : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hX_smooth : ∀ i : Fin (r - 1),
      ContDiffOn ℝ (((r - 1 : ℕ) : ℕ∞) + 1) (ctrlDistFrame f g r i) U := by
    intro i
    rw [hk_eq]
    exact (contDiffOn_infty_adVecField hU i hf hg).of_le hr_le_inf
  have hli_sub : LinearIndependent ℝ (fun i : Fin (r - 1) ↦ ctrlDistFrame f g r i x₀) :=
    hli.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)
  have hZ_cont : ContinuousAt (adVecField f g (r - 1)) x₀ :=
    (contDiffOn_infty_adVecField hU (r - 1) hf hg).continuousOn.continuousAt (hU.mem_nhds hx₀)
  have hZ_notMem :
      adVecField f g (r - 1) x₀ ∉ VectorField.distributionSubmodule (ctrlDistFrame f g r) x₀ := by
    rw [VectorField.distributionSubmodule_def, Submodule.mem_span_range_iff_exists_fun ℝ]
    rintro ⟨c, hc⟩
    let d : Fin r → ℝ := fun j ↦ if hj : (j : ℕ) < r - 1 then c ⟨j, hj⟩ else -1
    let j₀ : Fin r := ⟨r - 1, by omega⟩
    have hsum : ∑ j : Fin r, d j • adVecField f g (j : ℕ) x₀ = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀, d j • adVecField f g (j : ℕ) x₀ =
          ∑ i : Fin (r - 1), c i • ctrlDistFrame f g r i x₀ := by
        refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), ?_⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
          (fun i _ ↦ ⟨⟨(i : ℕ), by omega⟩, ?_, rfl⟩)
          (fun j hj ↦ ?_)
        · have hjne : (j : ℕ) ≠ r - 1 := fun hq ↦
            Finset.ne_of_mem_erase hj (Fin.ext hq)
          omega
        · simp [j₀, Fin.ext_iff, ne_of_lt i.2]
        · have hjlt : (j : ℕ) < r - 1 := by
            have hjne : (j : ℕ) ≠ r - 1 := fun hq ↦
              Finset.ne_of_mem_erase hj (Fin.ext hq)
            omega
          simp [d, hjlt, ctrlDistFrame_apply]
      have hj₀ : d j₀ • adVecField f g (j₀ : ℕ) x₀ = -adVecField f g (r - 1) x₀ := by
        simp [d, j₀]
      rw [herase, hc, hj₀, add_neg_cancel]
    have hd0 := Fintype.linearIndependent_iff.mp hli d hsum j₀
    simp [d, j₀] at hd0
  obtain ⟨hq_pos, W, h₀, hWU, hW, hx₀W, hh₀_smooth, hh₀_li, hh₀_ann, hh₀_Z⟩ :=
    VectorField.exists_annihilators_ne_zero_of_notMem hU hx₀ hX_smooth hli_sub hinv
      hZ_cont hZ_notMem
  rw [Fintype.card_fin] at hq_pos
  let eIdx : Fin (Module.finrank ℝ E - (r - 1)) ≃
      Fin (Module.finrank ℝ E - Fintype.card (Fin (r - 1))) :=
    finCongr (by rw [Fintype.card_fin])
  let h_fam : Fin (Module.finrank ℝ E - (r - 1)) → E → ℝ := fun a ↦ h₀ (eIdx a)
  have hh_r : ∀ a, ContDiffOn ℝ (r : ℕ) (h_fam a) W := fun a ↦ by
    have hs : ContDiffOn ℝ ((((r - 1 : ℕ) : ℕ∞) : ℕ∞ω) + 1) (h_fam a) W :=
      hh₀_smooth (eIdx a)
    rwa [hk_eq] at hs
  have hr1_le_inf : ((r - 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfW : ContDiffOn ℝ (r - 1 : ℕ) f W := (hf.mono hWU).of_le hr1_le_inf
  have hgW : ContDiffOn ℝ (r - 1 : ℕ) g W := (hg.mono hWU).of_le hr1_le_inf
  have hrd : ∀ a, HasRelativeDegreeOn f g W r (h_fam a) := fun a ↦
    hasRelativeDegreeOn_of_annihilates_ctrlDistFrame hW hr hfW hgW (hh_r a)
      (fun x hx i ↦ hh₀_ann x hx (eIdx a) i) (fun x hx ↦ hh₀_Z x hx (eIdx a))
  refine ⟨hq_pos, W, h_fam, fun a ↦ linearizingAlpha f g r (h_fam a), hWU, hW, hx₀W, hh_r,
    fun a ↦ continuousOn_linearizingAlpha hW (hrd a) hfW hgW.continuousOn (hh_r a),
    fun x hx ↦ (hh₀_li x hx).comp eIdx eIdx.injective, fun a ↦ ⟨hrd a,
      isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn hW ⟨x₀, hx₀W⟩
        (hrd a) hfW hgW (hh_r a),
      (hrd a).isFeedbackStableCyclicOn⟩⟩

/-- Forward existence from distribution involutivity to local nilpotency of the closed-loop
Koopman generator at a `C^r` observable `h` under continuous state feedback `α`. -/
theorem exists_nilpotent_koopman_of_involutive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℕ} (hr : 1 ≤ r) {U : Set E} (hU : IsOpen U)
    {x₀ : E} (hx₀ : x₀ ∈ U) {f g : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hli : LinearIndependent ℝ (fun j : Fin r ↦ adVecField f g (j : ℕ) x₀))
    (hinv : VectorField.IsInvolutiveOn (ctrlDistFrame f g r) U) :
    ∃ (W : Set E) (h α : E → ℝ),
      W ⊆ U ∧ IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ (r : ℕ) h W ∧ ContinuousOn α W ∧
        HasRelativeDegreeOn f g W r h ∧
        IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g α) W) r
          (W.domRestrict h) ∧
        IsFeedbackStableCyclicOn f g W r h := by
  obtain ⟨hq_pos, W, h, α, hWU, hW, hx₀W, hh, hα, -, hall⟩ :=
    exists_family_nilpotent_koopman_of_involutive hr hU hx₀ hf hg hli hinv
  let a₀ : Fin (Module.finrank ℝ E - (r - 1)) := ⟨0, hq_pos⟩
  exact ⟨W, h a₀, α a₀, hWU, hW, hx₀W, hh a₀, hα a₀, (hall a₀).1, (hall a₀).2.1, (hall a₀).2.2⟩

private lemma continuousOn_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {U : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have hi_c : ContinuousOn (f i) U := hf i (Finset.mem_insert_self i s)
    have hs_c : ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) U :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : ContinuousOn (fun x ↦ f i x + ∑ j ∈ s, f j x) U := hi_c.add hs_c
    simpa [Finset.sum_insert hi] using hadd

private lemma continuousOn_finset_prod_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {U : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have hi_c : ContinuousOn (f i) U := hf i (Finset.mem_insert_self i s)
    have hs_c : ContinuousOn (fun x ↦ ∏ j ∈ s, f j x) U :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hmul : ContinuousOn (fun x ↦ f i x * ∏ j ∈ s, f j x) U := hi_c.mul hs_c
    simpa [Finset.prod_insert hi] using hmul

private lemma continuousOn_matrix_det {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n]
    [DecidableEq n] {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) :
    ContinuousOn (fun x ↦ (A x).det) s := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finset_sum_real _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finset_prod_real _ fun i _ ↦ hA (σ i) i)

private lemma continuousOn_matrix_adjugate {X : Type*} [TopologicalSpace X] {n : Type*}
    [Fintype n] [DecidableEq n] {A : X → Matrix n n ℝ} {s : Set X}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) s) (i j : n) :
    ContinuousOn (fun x ↦ (A x).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine continuousOn_matrix_det fun p q ↦ ?_
  by_cases hp : p = j
  · subst hp; simp [Matrix.updateRow_self, continuousOn_const]
  · simp [Matrix.updateRow_ne hp, hA p q]

private lemma linearIndependent_singleton_covector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (hm : m = 1) {cov : E →L[ℝ] ℝ} (hcov : cov ≠ 0) :
    LinearIndependent ℝ (fun _ : Fin m ↦ cov) := by
  subst hm
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have ha0 : a = 0 := Subsingleton.elim a 0
  subst ha0
  rw [Fin.sum_univ_one, smul_eq_zero] at hc
  exact hc.resolve_right hcov

/-- Full equivalence between local involutivity of `ctrlDistFrame f g (dim E)` and existence of a
`C^r` observable `h` and continuous feedback `α` on an open neighborhood `W` of `x₀` whose
closed-loop Koopman generator is locally nilpotent of full-state index `r = dim E` on nonempty open
subsets of `W` with feedback-stable cyclic subspace. -/
theorem involutive_iff_exists_nilpotent_koopman_fullState {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hn : 1 ≤ Module.finrank ℝ E) {U : Set E}
    (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U) {f g : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U)
    (hli : LinearIndependent ℝ (fun j : Fin (Module.finrank ℝ E) ↦ adVecField f g (j : ℕ) x₀)) :
    let r := Module.finrank ℝ E
    (∃ W ⊆ U, IsOpen W ∧ x₀ ∈ W ∧ VectorField.IsInvolutiveOn (ctrlDistFrame f g r) W) ↔
      ∃ (W : Set E) (h α : E → ℝ),
        W ⊆ U ∧ IsOpen W ∧ x₀ ∈ W ∧ ContDiffOn ℝ (r : ℕ) h W ∧ ContinuousOn α W ∧
          (∀ V ⊆ W, IsOpen V → V.Nonempty →
            IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g α) V) r
              (V.domRestrict h)) ∧
          IsFeedbackStableCyclicOn f g W r h := by
  set r := Module.finrank ℝ E
  have hr1_le_inf : ((r - 1 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  constructor
  · rintro ⟨W₀, hW₀U, hW₀, hx₀W₀, hinv₀⟩
    obtain ⟨W, h, -, hWW₀, hW, hx₀W, hh, -, hrd, -, hstab⟩ :=
      exists_nilpotent_koopman_of_involutive hn hW₀ hx₀W₀ (hf.mono hW₀U) (hg.mono hW₀U) hli hinv₀
    have hWU : W ⊆ U := hWW₀.trans hW₀U
    have hfW : ContDiffOn ℝ (r - 1 : ℕ) f W := (hf.mono hWU).of_le hr1_le_inf
    have hgW : ContDiffOn ℝ (r - 1 : ℕ) g W := (hg.mono hWU).of_le hr1_le_inf
    refine ⟨W, h, linearizingAlpha f g r h, hWU, hW, hx₀W, hh,
      continuousOn_linearizingAlpha hW hrd hfW hgW.continuousOn hh, fun V hVW hV hVne ↦ ?_, hstab⟩
    have hrdV : HasRelativeDegreeOn f g V r h := by
      rw [hasRelativeDegreeOn_iff] at hrd ⊢
      exact ⟨hrd.1, fun k hk x hx ↦ hrd.2.1 k hk x (hVW hx), fun x hx ↦ hrd.2.2 x (hVW hx)⟩
    exact isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn hV hVne hrdV
      (hfW.mono hVW) (hgW.mono hVW) (hh.mono hVW)
  · rintro ⟨W, h, α, hWU, hW, hx₀W, hh, -, hnil, hstab⟩
    rcases eq_or_lt_of_le hn with hr1 | hr2
    · have hsub : Subsingleton (Fin (r - 1)) := by
        rw [show r - 1 = 0 by omega]
        infer_instance
      exact ⟨U, Subset.rfl, hU, hx₀, VectorField.isInvolutiveOn_of_subsingleton _ U⟩
    · have hinf_ne : (∞ : ℕ∞ω) ≠ 0 := by simp
      have hfW : ContDiffOn ℝ (r - 1 : ℕ) f W := (hf.mono hWU).of_le hr1_le_inf
      have hgW : ContDiffOn ℝ (r - 1 : ℕ) g W := (hg.mono hWU).of_le hr1_le_inf
      let b₀ : Module.Basis (Fin r) ℝ E :=
        basisOfLinearIndependentOfCardEqFinrank'
          (fun j : Fin r ↦ adVecField f g (j : ℕ) x₀) hli (Fintype.card_fin r)
      let c₀ : Fin r → E →L[ℝ] ℝ := fun k ↦ LinearMap.toContinuousLinearMap (b₀.coord k)
      let M : E → Matrix (Fin r) (Fin r) ℝ :=
        fun x ↦ Matrix.of fun k j ↦ c₀ k (adVecField f g (j : ℕ) x)
      have hM_cont : ∀ k j, ContinuousOn (fun x ↦ M x k j) W := fun k j ↦
        (c₀ k).continuous.comp_continuousOn
          ((contDiffOn_infty_adVecField hU j hf hg).continuousOn.mono hWU)
      have hdet_cont : ContinuousOn (fun x ↦ (M x).det) W := continuousOn_matrix_det hM_cont
      have hMx₀ : M x₀ = 1 := by
        ext k j
        have hb : adVecField f g (j : ℕ) x₀ = b₀ j := by
          simp [b₀]
        change b₀.repr (adVecField f g (j : ℕ) x₀) k = (1 : Matrix (Fin r) (Fin r) ℝ) k j
        rw [hb, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
        by_cases hkj : j = k
        · subst hkj; simp
        · simp [hkj, Ne.symm hkj]
      let W₁ : Set E := W ∩ (fun x ↦ (M x).det) ⁻¹' ({0}ᶜ)
      have hW₁W : W₁ ⊆ W := Set.inter_subset_left
      have hW₁ : IsOpen W₁ := hdet_cont.isOpen_inter_preimage hW isOpen_compl_singleton
      have hx₀W₁ : x₀ ∈ W₁ := ⟨hx₀W, by simp [hMx₀]⟩
      let jLast : Fin r := ⟨r - 1, by omega⟩
      let cov : E → (E →L[ℝ] ℝ) := fun x ↦ ∑ k : Fin r, (M x).adjugate jLast k • c₀ k
      have hcov_ad : ∀ (x : E) (j : Fin r),
          cov x (adVecField f g (j : ℕ) x) =
            ((M x).det • (1 : Matrix (Fin r) (Fin r) ℝ)) jLast j := by
        intro x j
        rw [← Matrix.adjugate_mul (M x), Matrix.mul_apply]
        simp [cov, M]
      have hcov_frame : ∀ (x : E) (p : Fin (r - 1)), cov x (ctrlDistFrame f g r p x) = 0 := by
        intro x p
        let jp : Fin r := ⟨p.1, by omega⟩
        have hne : jLast ≠ jp := fun heq ↦ by
          have hv := congrArg Fin.val heq
          dsimp [jLast, jp] at hv
          omega
        simpa [ctrlDistFrame_apply, jp, Matrix.one_apply, hne] using hcov_ad x jp
      have hcov_span : ∀ (x : E) {v : E},
          v ∈ VectorField.distributionSubmodule (ctrlDistFrame f g r) x → cov x v = 0 := by
        intro x v hv
        have hle : VectorField.distributionSubmodule (ctrlDistFrame f g r) x ≤
            LinearMap.ker (cov x : E →ₗ[ℝ] ℝ) := by
          rw [VectorField.distributionSubmodule_def, Submodule.span_le]
          rintro _ ⟨p, rfl⟩
          exact hcov_frame x p
        exact hle hv
      have hli_on : ∀ x ∈ W₁,
          LinearIndependent ℝ (fun p : Fin (r - 1) ↦ ctrlDistFrame f g r p x) := by
        intro x hx
        have hli_full : LinearIndependent ℝ (fun j : Fin r ↦ adVecField f g (j : ℕ) x) := by
          rw [Fintype.linearIndependent_iff]
          intro a ha
          have hmul : M x *ᵥ a = 0 := by
            ext k
            have hk := congrArg (c₀ k) ha
            simpa [M, mulVec, dotProduct, map_sum, map_smul, mul_comm] using hk
          have hadj : (M x).det • a = 0 := by
            calc
              (M x).det • a = ((M x).det • (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ a := by
                rw [smul_mulVec, one_mulVec]
              _ = ((M x).adjugate * M x) *ᵥ a := by rw [Matrix.adjugate_mul]
              _ = (M x).adjugate *ᵥ (M x *ᵥ a) := (mulVec_mulVec a _ _).symm
              _ = 0 := by rw [hmul, mulVec_zero]
          intro j
          have hj := congrFun hadj j
          exact (mul_eq_zero.mp hj).resolve_left hx.2
        exact hli_full.comp (Fin.castLE (by omega)) (Fin.castLE_injective _)
      have hcodim : Module.finrank ℝ E - Fintype.card (Fin (r - 1)) = 1 := by
        rw [Fintype.card_fin]
        omega
      refine ⟨W₁, hW₁W.trans hWU, hW₁, hx₀W₁, ?_⟩
      rw [VectorField.isInvolutiveOn_iff]
      intro x₁ hx₁ i j
      have hcov_ne : cov x₁ ≠ 0 := by
        intro h0
        have hlast := hcov_ad x₁ jLast
        rw [h0, zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hlast
        exact hx₁.2 hlast.symm
      have hker₁ := VectorField.ker_iInter_eq_distributionSubmodule (hli_on x₁ hx₁)
        (linearIndependent_singleton_covector hcodim hcov_ne)
        (fun _ p ↦ hcov_frame x₁ p)
      rw [← SetLike.mem_coe, ← hker₁]
      intro _
      by_contra hne₁
      let Y : E → E := VectorField.lieBracket ℝ (ctrlDistFrame f g r i) (ctrlDistFrame f g r j)
      let φ : E → ℝ := fun x ↦ cov x (Y x)
      have hY_smooth : ContDiffOn ℝ ∞ Y U := by
        intro y hy
        have hi_at : ContDiffAt ℝ ∞ (ctrlDistFrame f g r i) y :=
          (contDiffOn_infty_adVecField hU i hf hg).contDiffAt (hU.mem_nhds hy)
        have hj_at : ContDiffAt ℝ ∞ (ctrlDistFrame f g r j) y :=
          (contDiffOn_infty_adVecField hU j hf hg).contDiffAt (hU.mem_nhds hy)
        exact (hi_at.lieBracket_vectorField hj_at (by simp)).contDiffWithinAt
      have hφ_cont : ContinuousOn φ W₁ := by
        have hφ_eq : φ = fun x ↦ ∑ k : Fin r, (M x).adjugate jLast k * c₀ k (Y x) := by
          ext x; simp [φ, cov]
        rw [hφ_eq]
        exact continuousOn_finset_sum_real _ fun k _ ↦
          ((continuousOn_matrix_adjugate hM_cont jLast k).mono hW₁W).mul
            ((c₀ k).continuous.comp_continuousOn (hY_smooth.continuousOn.mono (hW₁W.trans hWU)))
      let V : Set E := W₁ ∩ φ ⁻¹' ({0}ᶜ)
      have hVW₁ : V ⊆ W₁ := Set.inter_subset_left
      have hVW : V ⊆ W := hVW₁.trans hW₁W
      have hV : IsOpen V := hφ_cont.isOpen_inter_preimage hW₁ isOpen_compl_singleton
      have hx₁V : x₁ ∈ V := ⟨hx₁, hne₁⟩
      have hnilV := hnil V hVW hV ⟨x₁, hx₁V⟩
      have hstabV : IsFeedbackStableCyclicOn f g V r h := by
        rw [isFeedbackStableCyclicOn_iff] at hstab ⊢
        exact fun k hk x hx ↦ hstab k hk x (hVW hx)
      have hpow1_ne : (koopmanGenOn (closedLoopField f g α) V ^ 1) (V.domRestrict h) ≠ 0 :=
        (isLocallyNilpotentWithIndex_iff.mp hnilV).1 1 hr2
      rw [koopmanGenOn_closedLoop_pow_lt α hV hstabV (hfW.mono hVW) (hh.mono hVW) hr2] at hpow1_ne
      have hex_y : ∃ y : V, lieDeriv f h y.1 ≠ 0 := by
        by_contra hall
        apply hpow1_ne
        ext y
        exact not_not.mp fun hne ↦ hall ⟨y, hne⟩
      obtain ⟨⟨y₀, hy₀V⟩, hy₀_ne⟩ := hex_y
      have hy₀W₁ : y₀ ∈ W₁ := hVW₁ hy₀V
      have hy₀W : y₀ ∈ W := hVW hy₀V
      have hy₀U : y₀ ∈ U := hWU hy₀W
      have hfd_ne : fderiv ℝ h y₀ ≠ 0 := by
        intro hfd0
        apply hy₀_ne
        rw [lieDeriv_apply, hfd0, zero_apply]
      have h2_le_r : (2 : ℕ∞ω) ≤ (r : ℕ) := by
        exact_mod_cast (show 2 ≤ r by omega)
      have hh_c2 : ContDiffAt ℝ 2 h y₀ :=
        (hh.contDiffAt (hW.mem_nhds hy₀W)).of_le h2_le_r
      have hXi_diff : DifferentiableAt ℝ (ctrlDistFrame f g r i) y₀ :=
        ((contDiffOn_infty_adVecField hU i hf hg).contDiffAt
          (hU.mem_nhds hy₀U)).differentiableAt hinf_ne
      have hXj_diff : DifferentiableAt ℝ (ctrlDistFrame f g r j) y₀ :=
        ((contDiffOn_infty_adVecField hU j hf hg).contDiffAt
          (hU.mem_nhds hy₀U)).differentiableAt hinf_ne
      have hann_W : ∀ y ∈ W, ∀ p : Fin (r - 1), fderiv ℝ h y (ctrlDistFrame f g r p y) = 0 := by
        intro y hy p
        simpa [ctrlDistFrame_apply, lieDeriv_apply] using
          lieDeriv_adVecField_eq_zero hW hfW hgW hh hstab (m := 0) (j := p) (by omega) hy
      have hev_i : (fun y ↦ fderiv ℝ h y (ctrlDistFrame f g r i y)) =ᶠ[𝓝 y₀] 0 := by
        filter_upwards [hW.mem_nhds hy₀W] with y hy
        exact hann_W y hy i
      have hev_j : (fun y ↦ fderiv ℝ h y (ctrlDistFrame f g r j y)) =ᶠ[𝓝 y₀] 0 := by
        filter_upwards [hW.mem_nhds hy₀W] with y hy
        exact hann_W y hy j
      have hbr0 : fderiv ℝ h y₀ (Y y₀) = 0 :=
        VectorField.fderiv_lieBracket_eq_zero_of_eventually_eq_zero hh_c2 hXi_diff hXj_diff
          hev_i hev_j
      have hker_y₀ := VectorField.ker_iInter_eq_distributionSubmodule (hli_on y₀ hy₀W₁)
        (linearIndependent_singleton_covector hcodim hfd_ne)
        (fun _ p ↦ hann_W y₀ hy₀W p)
      have hmem_y₀ : Y y₀ ∈ VectorField.distributionSubmodule (ctrlDistFrame f g r) y₀ := by
        rw [← SetLike.mem_coe, ← hker_y₀]
        intro _
        exact hbr0
      exact hy₀V.2 (hcov_span y₀ hmem_y₀)

/-- Forward counterexample with zero drift on `ℝ²`: for `f = 0` and `g(x) = (1, 0)`, the rank-`1`
distribution `ctrlDistFrame f g 2` (`r = 2`) has linearly independent generator everywhere and is
involutive on `Set.univ`, yet no open set `W`, differentiable observable `h`, and feedback `α`
satisfying `IsFeedbackStableCyclicOn f g W 2 h` can make `L_{f + α g}` locally nilpotent of index
`2` at `h|_W` (since `ad_f g = 0 ∈ Δ`). -/
theorem forward_koopman_nilpotent_counterexample_zero_drift :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E := 0
    let g : E → E := fun _ ↦ WithLp.toLp 2 ![1, 0]
    (∀ x : E, LinearIndependent ℝ (fun i : Fin (2 - 1) ↦ ctrlDistFrame f g 2 i x)) ∧
      VectorField.IsInvolutiveOn (ctrlDistFrame f g 2) Set.univ ∧
      ∀ (W : Set E) (h α : E → ℝ),
        IsOpen W → DifferentiableOn ℝ h W → IsFeedbackStableCyclicOn f g W 2 h →
          ¬ IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g α) W) 2
              (W.domRestrict h) := by
  dsimp only
  have hsub21 : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨fun x ↦ ?_, VectorField.isInvolutiveOn_of_subsingleton _ Set.univ, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simpa [ctrlDistFrame_apply] using h0
  · intro W h α hW hh hstab hnil
    have hpow1 :
        ((koopmanGenOn (closedLoopField 0 (fun _ ↦ WithLp.toLp 2 ![1, 0]) α) W) ^ 1)
          (W.domRestrict h) = 0 := by
      rw [pow_one]
      ext x
      have hdiff : DifferentiableAt ℝ h x.1 := hh.differentiableAt (hW.mem_nhds x.2)
      have hg0 : lieDeriv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![1, 0]) h x.1 = 0 :=
        isFeedbackStableCyclicOn_iff.mp hstab 0 (by omega) x.1 x.2
      rw [koopmanGenOn_closedLoopField, koopmanGenOn_restrict_apply _ hW x hdiff,
        koopmanGenOn_restrict_apply _ hW x hdiff, lieDeriv_zero_left, hg0, mul_zero, add_zero]
      rfl
    exact (isLocallyNilpotentWithIndex_iff.mp hnil).1 1 (by omega) hpow1

/-- Drift vector field `f(x) = (x₁, x₂, 0, x₂² / 2)` on `ℝ⁴` for the partial-state (`r = 3 < 4`)
converse counterexample. -/
noncomputable def counterexR3N4F (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 1, x 2, 0, (1 / 2 : ℝ) * (x 2) ^ 2]

theorem counterexR3N4F_def :
    counterexR3N4F = fun x : EuclideanSpace ℝ (Fin 4) ↦
      WithLp.toLp 2 ![x 1, x 2, 0, (1 / 2 : ℝ) * (x 2) ^ 2] := by rfl

@[simp, grind =]
theorem counterexR3N4F_apply (x : EuclideanSpace ℝ (Fin 4)) :
    counterexR3N4F x = WithLp.toLp 2 ![x 1, x 2, 0, (1 / 2 : ℝ) * (x 2) ^ 2] := by rfl

/-- Constant control vector field `g(x) = (0, 0, 1, 0)` on `ℝ⁴` for the partial-state
(`r = 3 < 4`) converse counterexample. -/
noncomputable def counterexR3N4G (_ : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, 0, 1, 0]

theorem counterexR3N4G_def :
    counterexR3N4G = fun _ : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 ![0, 0, 1, 0] := by rfl

@[simp, grind =]
theorem counterexR3N4G_apply (x : EuclideanSpace ℝ (Fin 4)) :
    counterexR3N4G x = WithLp.toLp 2 ![0, 0, 1, 0] := by rfl

private lemma hasFDerivAt_counterexR3N4F (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt counterexR3N4F
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 1 1) +
        (x 2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 3 1))
      x := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hfun : counterexR3N4F = fun y : EuclideanSpace ℝ (Fin 4) ↦
      p1.smulRight e0 y + p2.smulRight e1 y + ((1 / 2 : ℝ) * (p2 y * p2 y)) • e3 := by
    ext y i
    fin_cases i <;>
      simp [counterexR3N4F_apply, p1, p2, e0, e1, e3, EuclideanSpace.proj, EuclideanSpace.single,
        sq]
  rw [hfun]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * (p2 y * p2 y))
      (x 2 • p2) x := by
    have hp := (p2.hasFDerivAt (x := x)).mul (p2.hasFDerivAt (x := x))
    have hm := hp.const_mul (1 / 2 : ℝ)
    convert hm using 1
    ext v
    simp [p2]
    ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ((1 / 2 : ℝ) * (p2 y * p2 y)) • e3)
      ((x 2 • p2).smulRight e3) x := hsq.smul_const e3
  exact ((p1.smulRight e0).hasFDerivAt.add (p2.smulRight e1).hasFDerivAt).add h3

private lemma contDiff_counterexR3N4F : ContDiff ℝ ∞ counterexR3N4F := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hfun : counterexR3N4F = fun y : EuclideanSpace ℝ (Fin 4) ↦
      p1.smulRight e0 y + p2.smulRight e1 y + ((1 / 2 : ℝ) * (p2 y) ^ 2) • e3 := by
    ext y i
    fin_cases i <;>
      simp [counterexR3N4F_apply, p1, p2, e0, e1, e3, EuclideanSpace.proj, EuclideanSpace.single]
  rw [hfun]
  exact (((p1.smulRight e0).contDiff.add (p2.smulRight e1).contDiff).add
    ((contDiff_const.mul (p2.contDiff.pow 2)).smul contDiff_const))

private lemma adVecField_counterexR3N4_one :
    adVecField counterexR3N4F counterexR3N4G 1 =
      fun x : EuclideanSpace ℝ (Fin 4) ↦
        -EuclideanSpace.single 1 1 -
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single 3 1) x := by
  ext x i
  rw [adVecField_succ, adVecField_zero, VectorField.lieBracket_eq]
  dsimp only
  have hg : HasFDerivAt counterexR3N4G
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x := by
    have hg_eq : counterexR3N4G =
        fun _ : EuclideanSpace ℝ (Fin 4) ↦
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) := by
      ext y k; fin_cases k <;> simp [counterexR3N4G_apply, EuclideanSpace.single]
    rw [hg_eq]
    exact hasFDerivAt_const _ x
  have hf := hasFDerivAt_counterexR3N4F x
  rw [hg.fderiv, hf.fderiv]
  fin_cases i <;>
    simp [counterexR3N4G_apply, EuclideanSpace.proj, EuclideanSpace.single]

private lemma adVecField_counterexR3N4_two :
    adVecField counterexR3N4F counterexR3N4G 2 =
      fun _ : EuclideanSpace ℝ (Fin 4) ↦
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) := by
  ext x i
  rw [show (2 : ℕ) = 1 + 1 by rfl, adVecField_succ, adVecField_counterexR3N4_one,
    VectorField.lieBracket_eq]
  dsimp only
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have had1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ -e1 - p2.smulRight e3 y)
      (-(p2.smulRight e3)) x := by
    have hsub := (hasFDerivAt_const (-e1) x).sub ((p2.smulRight e3).hasFDerivAt (x := x))
    rwa [zero_sub] at hsub
  have hf := hasFDerivAt_counterexR3N4F x
  rw [had1.fderiv, hf.fderiv]
  fin_cases i <;>
    simp [counterexR3N4F_apply, p2, e3, EuclideanSpace.proj, EuclideanSpace.single]

/-- Converse counterexample in partial dimension `r = 3 < 4` on `ℝ⁴`: for `counterexR3N4F` and
`counterexR3N4G`, `{g, ad_f g, ad_f^2 g}` is linearly independent everywhere (so `Δ` has constant
dimension `2`), and `h(x) = x₀` with `α = 0` gives a `C³` relative-degree-`3` observable making
`L_{f + α g}` locally nilpotent of index `3` with feedback-stable cyclic subspace on `Set.univ`,
yet `Δ = ctrlDistFrame counterexR3N4F counterexR3N4G 3` is not involutive on any nonempty set `W`
because `[g, ad_f g](x) = (0, 0, 0, -1) ∉ Δ(x)`. -/
theorem converse_koopman_nilpotent_counterexample_r3_n4 :
    let h : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0
    let α : EuclideanSpace ℝ (Fin 4) → ℝ := 0
    (∀ x, LinearIndependent ℝ
      (fun j : Fin 3 ↦ adVecField counterexR3N4F counterexR3N4G (j : ℕ) x)) ∧
      (ContDiff ℝ 3 h ∧ Continuous α ∧
        HasRelativeDegreeOn counterexR3N4F counterexR3N4G Set.univ 3 h ∧
        IsLocallyNilpotentWithIndex
          (koopmanGenOn (closedLoopField counterexR3N4F counterexR3N4G α) Set.univ) 3
          (Set.univ.domRestrict h) ∧
        IsFeedbackStableCyclicOn counterexR3N4F counterexR3N4G Set.univ 3 h) ∧
      ∀ {W : Set (EuclideanSpace ℝ (Fin 4))}, W.Nonempty →
        ¬ VectorField.IsInvolutiveOn (ctrlDistFrame counterexR3N4F counterexR3N4G 3) W := by
  dsimp only
  have hli : ∀ x, LinearIndependent ℝ
      (fun j : Fin 3 ↦ adVecField counterexR3N4F counterexR3N4G (j : ℕ) x) := by
    intro x
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hc
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hc
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, adVecField_zero,
      adVecField_counterexR3N4_one, adVecField_counterexR3N4_two] at h0 h1 h2
    have hc0 : c 0 = 0 := by
      simpa [counterexR3N4G_apply, EuclideanSpace.single, EuclideanSpace.proj] using h2
    have hc1 : c 1 = 0 := by
      have hn : -c 1 = 0 := by
        simpa [counterexR3N4G_apply, EuclideanSpace.single, EuclideanSpace.proj] using h1
      linarith
    have hc2 : c 2 = 0 := by
      simpa [counterexR3N4G_apply, EuclideanSpace.single, EuclideanSpace.proj] using h0
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  have hl1 : (lieDeriv counterexR3N4F)^[1] (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) =
      fun x ↦ x 1 := by
    ext x
    rw [lieDeriv_iterate_succ_apply, lieDeriv_iterate_zero, lieDeriv_apply]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x (counterexR3N4F x) = x 1
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv]
    simp [counterexR3N4F_apply, EuclideanSpace.proj]
  have hl2 : (lieDeriv counterexR3N4F)^[2] (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) =
      fun x ↦ x 2 := by
    ext x
    rw [lieDeriv_iterate_succ_apply counterexR3N4F 1, hl1, lieDeriv_apply]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x (counterexR3N4F x) = x 2
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).fderiv]
    simp [counterexR3N4F_apply, EuclideanSpace.proj]
  have hl3 : (lieDeriv counterexR3N4F)^[3] (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) = 0 := by
    ext x
    rw [lieDeriv_iterate_succ_apply counterexR3N4F 2, hl2, lieDeriv_apply]
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x (counterexR3N4F x) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).fderiv]
    simp [counterexR3N4F_apply, EuclideanSpace.proj]
  have hrd : HasRelativeDegreeOn counterexR3N4F counterexR3N4G Set.univ 3
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) := by
    rw [hasRelativeDegreeOn_iff]
    refine ⟨by omega, fun k hk x _ ↦ ?_, fun x _ ↦ ?_⟩
    · have hkcases : k = 0 ∨ k = 1 := by omega
      rcases hkcases with rfl | rfl
      · rw [lieDeriv_iterate_zero, lieDeriv_apply]
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x (counterexR3N4G x) = 0
        rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv]
        simp [counterexR3N4G_apply, EuclideanSpace.proj]
      · rw [hl1, lieDeriv_apply]
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x (counterexR3N4G x) = 0
        rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).fderiv]
        simp [counterexR3N4G_apply, EuclideanSpace.proj]
    · rw [show 3 - 1 = 2 by rfl, hl2, lieDeriv_apply]
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x (counterexR3N4G x) ≠ 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).fderiv]
      simp [counterexR3N4G_apply, EuclideanSpace.proj]
  have hα_eq : linearizingAlpha counterexR3N4F counterexR3N4G 3
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) = 0 := by
    ext x
    rw [linearizingAlpha_apply, hl3]
    simp
  have hh_smooth : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have h2_le_inf : ((2 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h3_le_inf : ((3 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hnil : IsLocallyNilpotentWithIndex
      (koopmanGenOn (closedLoopField counterexR3N4F counterexR3N4G 0) Set.univ) 3
      (Set.univ.domRestrict fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) := by
    rw [← hα_eq]
    exact isLocallyNilpotentWithIndex_koopmanGenOn_of_hasRelativeDegreeOn isOpen_univ
      Set.univ_nonempty hrd (contDiff_counterexR3N4F.contDiffOn.of_le h2_le_inf)
      contDiffOn_const (hh_smooth.contDiffOn.of_le h3_le_inf)
  refine ⟨hli, ⟨hh_smooth.of_le h3_le_inf, continuous_const, hrd, hnil,
    hrd.isFeedbackStableCyclicOn⟩, fun {W} hW hinv ↦ ?_⟩
  obtain ⟨x, hx⟩ := hW
  have hmem := VectorField.isInvolutiveOn_iff.mp hinv x hx 0 1
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
  let e3 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hf0 : ctrlDistFrame counterexR3N4F counterexR3N4G 3 0 = counterexR3N4G := by
    ext y k; simp [ctrlDistFrame_apply]
  have hf1 : ctrlDistFrame counterexR3N4F counterexR3N4G 3 1 =
      fun y : EuclideanSpace ℝ (Fin 4) ↦ -e1 - p2.smulRight e3 y := by
    ext y k
    rw [ctrlDistFrame_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v k)
      (congrFun adVecField_counterexR3N4_one y)
  have hbr : VectorField.lieBracket ℝ (ctrlDistFrame counterexR3N4F counterexR3N4G 3 0)
      (ctrlDistFrame counterexR3N4F counterexR3N4G 3 1) x = -e3 := by
    rw [hf0, hf1, VectorField.lieBracket_eq]
    dsimp only
    have hg_d : HasFDerivAt counterexR3N4G
        (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) x := by
      have hg_eq : counterexR3N4G =
          fun _ : EuclideanSpace ℝ (Fin 4) ↦
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) := by
        ext y k; fin_cases k <;> simp [counterexR3N4G_apply, EuclideanSpace.single]
      rw [hg_eq]; exact hasFDerivAt_const _ x
    have had1_d : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ -e1 - p2.smulRight e3 y)
        (-(p2.smulRight e3)) x := by
      have hsub := (hasFDerivAt_const (-e1) x).sub ((p2.smulRight e3).hasFDerivAt (x := x))
      rwa [zero_sub] at hsub
    rw [had1_d.fderiv, hg_d.fderiv]
    ext k
    fin_cases k <;>
      simp [counterexR3N4G_apply, p2, e3, EuclideanSpace.proj, EuclideanSpace.single]
  rw [hbr, VectorField.distributionSubmodule_def, Submodule.mem_span_range_iff_exists_fun ℝ]
    at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Fin.sum_univ_two, hf0, hf1] at hc
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hc
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hc
  have hc3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hc
  have h_c0 : c 0 = 0 := by
    simpa [counterexR3N4G_apply, p2, e1, e3, EuclideanSpace.proj, EuclideanSpace.single] using hc2
  have h_c1 : c 1 = 0 := by
    have hneg : -c 1 = 0 := by
      simpa [counterexR3N4G_apply, p2, e1, e3, EuclideanSpace.proj, EuclideanSpace.single] using hc1
    linarith
  simp [h_c0, h_c1, counterexR3N4G_apply, p2, e1, e3, EuclideanSpace.proj,
    EuclideanSpace.single] at hc3

/-- Converse counterexample for single-open-set nilpotency in full dimension `r = dim ℝ³ = 3`: on
the disconnected open set `U = {x | x 0 < 1} ∪ {x | 2 < x 0}` containing `0`, there exist `C^∞`
vector fields `f, g` on `U` with `{g(0), ad_f g(0), ad_f^2 g(0)}` linearly independent and a `C³`
observable `h` (vanishing on `{x | x 0 < 1}` and equal to `x 0` on `{x | 2 < x 0}`) with `α = 0`
such that `L_{f + α g}` is locally nilpotent of index `3` at `h|_U` on `U` as a whole with
feedback-stable cyclic subspace, yet `ctrlDistFrame f g 3` is not involutive on any subset `W ⊆ U`
containing `0`. -/
theorem converse_koopman_nilpotent_counterexample_single_open :
    let E := EuclideanSpace ℝ (Fin 3)
    let U : Set E := {x | x 0 < 1} ∪ {x | 2 < x 0}
    ∃ (f g : E → E) (h α : E → ℝ),
      IsOpen U ∧ (0 : E) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g U ∧
        LinearIndependent ℝ (fun j : Fin 3 ↦ adVecField f g (j : ℕ) 0) ∧
        ContDiffOn ℝ 3 h U ∧ ContinuousOn α U ∧
        IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g α) U) 3
          (U.domRestrict h) ∧
        IsFeedbackStableCyclicOn f g U 3 h ∧
        ∀ W ⊆ U, IsOpen W → (0 : E) ∈ W →
          ¬ VectorField.IsInvolutiveOn (ctrlDistFrame f g 3) W := by
  dsimp only
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 2
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let Lf : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    p1.smulRight e0 + p2.smulRight e1
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ Lf x
  let g₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ p1.smulRight e0 x + e2
  let g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e2
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ if x 0 < 1 then g₀ x else g₁ x
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ if x 0 < 1 then 0 else p0 x
  let U₁ : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 < 1}
  let U₂ : Set (EuclideanSpace ℝ (Fin 3)) := {x | 2 < x 0}
  let U : Set (EuclideanSpace ℝ (Fin 3)) := U₁ ∪ U₂
  have hU₁ : IsOpen U₁ := isOpen_lt p0.continuous continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const p0.continuous
  have hU : IsOpen U := hU₁.union hU₂
  have h0U₁ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U₁ := by change (0 : ℝ) < 1; norm_num
  have h0U : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := Or.inl h0U₁
  have hg_ev₁ : ∀ x ∈ U₁, g =ᶠ[𝓝 x] g₀ := fun x hx ↦ by
    filter_upwards [hU₁.mem_nhds hx] with y hy
    have hlt : y 0 < 1 := hy
    simp [g, hlt]
  have hg_ev₂ : ∀ x ∈ U₂, g =ᶠ[𝓝 x] g₁ := fun x hx ↦ by
    filter_upwards [hU₂.mem_nhds hx] with y hy
    have hnlt : ¬ y 0 < 1 := by change 2 < y 0 at hy; linarith
    simp [g, hnlt]
  have hh_ev₁ : ∀ x ∈ U₁, h =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [hU₁.mem_nhds hx] with y hy
    have hlt : y 0 < 1 := hy
    simp [h, hlt]
  have hh_ev₂ : ∀ x ∈ U₂, h =ᶠ[𝓝 x] p0 := fun x hx ↦ by
    filter_upwards [hU₂.mem_nhds hx] with y hy
    have hnlt : ¬ y 0 < 1 := by change 2 < y 0 at hy; linarith
    simp [h, hnlt]
  have hf : ContDiffOn ℝ ∞ f U := Lf.contDiff.contDiffOn
  have hg : ContDiffOn ℝ ∞ g U := fun x hx ↦ by
    rcases hx with hx₁ | hx₂
    · exact (((p1.smulRight e0).contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq
        (hg_ev₁ x hx₁)).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq (hg_ev₂ x hx₂)).contDiffWithinAt
  have hh : ContDiffOn ℝ (3 : ℕ) h U := fun x hx ↦ by
    rcases hx with hx₁ | hx₂
    · exact ((contDiff_const.contDiffAt.congr_of_eventuallyEq
        (hh_ev₁ x hx₁)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    · exact ((p0.contDiff.contDiffAt.congr_of_eventuallyEq
        (hh_ev₂ x hx₂)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have had1_U₁ : ∀ x ∈ U₁, adVecField f g 1 x = p2.smulRight e0 x - e1 := fun x hx ↦ by
    rw [adVecField_succ, adVecField_zero, VectorField.lieBracket_eq]; dsimp only
    rw [(hg_ev₁ x hx).fderiv_eq, Lf.fderiv, ((p1.smulRight e0).hasFDerivAt.add_const e2).fderiv]
    have hx_lt : x 0 < 1 := hx
    ext k; fin_cases k <;> simp [f, Lf, g, hx_lt, g₀, p1, p2, e0, e1, e2,
      EuclideanSpace.proj, EuclideanSpace.single]
  have had1_ev :
      adVecField f g 1 =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] fun x ↦ p2.smulRight e0 x - e1 := by
    filter_upwards [hU₁.mem_nhds h0U₁] with y hy using had1_U₁ y hy
  have had0_0 : adVecField f g 0 0 = e2 := by
    ext k; fin_cases k <;> simp [adVecField_zero, g, g₀, p1, e0, e2,
      EuclideanSpace.proj, EuclideanSpace.single]
  have had1_0 : adVecField f g 1 0 = -e1 := by rw [had1_U₁ 0 h0U₁]; simp [p2]
  have had2_0 : adVecField f g 2 0 = e0 := by
    rw [adVecField_succ, VectorField.lieBracket_eq]; dsimp only
    rw [had1_ev.fderiv_eq, had1_0, Lf.fderiv,
      ((p2.smulRight e0).hasFDerivAt.sub_const e1).fderiv]
    ext k; fin_cases k <;> simp [f, Lf, p1, p2, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
  have hli : LinearIndependent ℝ (fun j : Fin 3 ↦ adVecField f g (j : ℕ) 0) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hc
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      had0_0, had1_0, had2_0] at hc0 hc1 hc2
    fin_cases j
    · simpa [e0, e1, e2, EuclideanSpace.single] using hc2
    · have hn : -c 1 = 0 := by simpa [e0, e1, e2, EuclideanSpace.single] using hc1
      change c 1 = 0; linarith
    · simpa [e0, e1, e2, EuclideanSpace.single] using hc0
  have hl1_U₁ : ∀ x ∈ U₁, (lieDeriv f)^[1] h x = 0 := fun x hx ↦ by
    rw [lieDeriv_iterate_succ_apply, lieDeriv_iterate_zero, lieDeriv_apply,
      (hh_ev₁ x hx).fderiv_eq]; simp
  have hl1_U₂ : ∀ x ∈ U₂, (lieDeriv f)^[1] h x = p1 x := fun x hx ↦ by
    rw [lieDeriv_iterate_succ_apply, lieDeriv_iterate_zero, lieDeriv_apply,
      (hh_ev₂ x hx).fderiv_eq, p0.fderiv]
    simp [f, Lf, p0, p1, p2, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
  have hl2_U₁ : ∀ x ∈ U₁, (lieDeriv f)^[2] h x = 0 := fun x hx ↦ by
    have hev : (lieDeriv f)^[1] h =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU₁.mem_nhds hx] with y hy using hl1_U₁ y hy
    rw [lieDeriv_iterate_succ_apply f 1, lieDeriv_apply, hev.fderiv_eq]; simp
  have hl2_U₂ : ∀ x ∈ U₂, (lieDeriv f)^[2] h x = p2 x := fun x hx ↦ by
    have hev : (lieDeriv f)^[1] h =ᶠ[𝓝 x] p1 := by
      filter_upwards [hU₂.mem_nhds hx] with y hy using hl1_U₂ y hy
    rw [lieDeriv_iterate_succ_apply f 1, lieDeriv_apply, hev.fderiv_eq, p1.fderiv]
    simp [f, Lf, p1, p2, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
  have hl3_U : ∀ x ∈ U, (lieDeriv f)^[3] h x = 0 := fun x hx ↦ by
    rcases hx with hx₁ | hx₂
    · have hev : (lieDeriv f)^[2] h =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU₁.mem_nhds hx₁] with y hy using hl2_U₁ y hy
      rw [lieDeriv_iterate_succ_apply f 2, lieDeriv_apply, hev.fderiv_eq]; simp
    · have hev : (lieDeriv f)^[2] h =ᶠ[𝓝 x] p2 := by
        filter_upwards [hU₂.mem_nhds hx₂] with y hy using hl2_U₂ y hy
      rw [lieDeriv_iterate_succ_apply f 2, lieDeriv_apply, hev.fderiv_eq, p2.fderiv]
      simp [f, Lf, p1, p2, e0, e1, EuclideanSpace.proj, EuclideanSpace.single]
  have hstab : IsFeedbackStableCyclicOn f g U 3 h := by
    rw [isFeedbackStableCyclicOn_iff]
    intro k hk x hx
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rcases hx with hx₁ | hx₂
    · rw [lieDeriv_iterate_zero, lieDeriv_apply, (hh_ev₁ x hx₁).fderiv_eq]; simp
    · have hx_nlt : ¬ x 0 < 1 := by change 2 < x 0 at hx₂; linarith
      rw [lieDeriv_iterate_zero, lieDeriv_apply, (hh_ev₂ x hx₂).fderiv_eq, p0.fderiv]
      simp [g, hx_nlt, g₁, p0, e2, EuclideanSpace.proj, EuclideanSpace.single]
    · have hev : (lieDeriv f)^[1] h =ᶠ[𝓝 x] 0 := by
        filter_upwards [hU₁.mem_nhds hx₁] with y hy using hl1_U₁ y hy
      rw [lieDeriv_apply, hev.fderiv_eq]; simp
    · have hx_nlt : ¬ x 0 < 1 := by change 2 < x 0 at hx₂; linarith
      have hev : (lieDeriv f)^[1] h =ᶠ[𝓝 x] p1 := by
        filter_upwards [hU₂.mem_nhds hx₂] with y hy using hl1_U₂ y hy
      rw [lieDeriv_apply, hev.fderiv_eq, p1.fderiv]
      simp [g, hx_nlt, g₁, p1, e2, EuclideanSpace.proj, EuclideanSpace.single]
  have hcl_eq : closedLoopField f g 0 = f := by ext x; simp [closedLoopField_apply]
  have hnil : IsLocallyNilpotentWithIndex (koopmanGenOn (closedLoopField f g 0) U) 3
      (U.domRestrict h) := by
    rw [hcl_eq, isLocallyNilpotentWithIndex_iff]
    let yStar : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e0 + e1 + e2
    have hyStarU₂ : yStar ∈ U₂ := by
      change 2 < yStar 0
      simp [yStar, e0, e1, e2, EuclideanSpace.single]
      norm_num
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [koopmanGenOn_pow_restrict_of_contDiffOn f hU
        (hf.of_le (WithTop.coe_le_coe.mpr le_top)) (hh.of_le (by norm_cast; omega))]
      intro hzero
      have hy0 : (lieDeriv f)^[k] h yStar = 0 := congrFun hzero ⟨yStar, Or.inr hyStarU₂⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · simp [lieDeriv_iterate_zero, h, yStar, p0, e0, e1, e2,
          EuclideanSpace.proj, EuclideanSpace.single] at hy0
      · rw [hl1_U₂ yStar hyStarU₂] at hy0
        simp [yStar, p1, e0, e1, e2, EuclideanSpace.proj, EuclideanSpace.single] at hy0
      · rw [hl2_U₂ yStar hyStarU₂] at hy0
        simp [yStar, p2, e0, e1, e2, EuclideanSpace.proj, EuclideanSpace.single] at hy0
    · rw [koopmanGenOn_pow_restrict_of_contDiffOn f hU
        (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hh]
      ext ⟨x, hx⟩; exact hl3_U x hx
  refine ⟨f, g, h, 0, hU, h0U, hf, hg, hli, hh, continuousOn_const, hnil, hstab,
    fun W _ _ h0W hinv ↦ ?_⟩
  have hmem := VectorField.isInvolutiveOn_iff.mp hinv 0 h0W 0 1
  have hf0_ev : ctrlDistFrame f g 3 0 =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] g₀ := by
    filter_upwards [hg_ev₁ 0 h0U₁] with y hy; simpa [ctrlDistFrame_apply] using hy
  have hf1_ev : ctrlDistFrame f g 3 1 =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))]
      fun x ↦ p2.smulRight e0 x - e1 := by
    filter_upwards [had1_ev] with y hy; simpa [ctrlDistFrame_apply] using hy
  have hf0_0 : ctrlDistFrame f g 3 0 0 = e2 := by simpa [ctrlDistFrame_apply] using had0_0
  have hf1_0 : ctrlDistFrame f g 3 1 0 = -e1 := by simpa [ctrlDistFrame_apply] using had1_0
  have hbr : VectorField.lieBracket ℝ (ctrlDistFrame f g 3 0) (ctrlDistFrame f g 3 1) 0 =
      (2 : ℝ) • e0 := by
    rw [VectorField.lieBracket_eq]; dsimp only
    rw [hf1_ev.fderiv_eq, hf0_ev.fderiv_eq, hf0_0, hf1_0,
      ((p2.smulRight e0).hasFDerivAt.sub_const e1).fderiv,
      ((p1.smulRight e0).hasFDerivAt.add_const e2).fderiv]
    ext k; fin_cases k <;>
      simp [p1, p2, e0, e1, e2, EuclideanSpace.proj, EuclideanSpace.single]; norm_num
  rw [hbr, VectorField.distributionSubmodule_def, Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Fin.sum_univ_two, hf0_0, hf1_0] at hc
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
  simp [e0, e1, e2, EuclideanSpace.single] at hc0

end FrobeniusNilpotencyAndCounterexamples

end Papers.arxiv_2210_05046

end
