module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Jeffers, Jeffery W. Lyons,
   "Solutions of the Variational Equation for an nth Order Boundary Value Problem with an
   Integral Boundary Condition", arXiv:2209.08164, https://arxiv.org/abs/2209.08164. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2209_08164.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# First-Order Companion System, Smooth Radial Cutoff, and Canonical IVP Flow

Companion-system equivalence, smooth radial cutoffs on compact trajectory tubes, IVP uniqueness,
canonical global-on-`(a, b)` IVP solutions, and local identification with `ODE.nonautFlow` for
`arXiv:2209.08164`:
- `hasDerivAt_jetVec_of_isNthOrderODESol` and `isNthOrderODESol_of_hasDerivAt_companionField`:
  equivalence between $n$-th order scalar ODE solutions and trajectories of `companionField`.
- `radialCutoff`, `cutoffCompanionField`, and `cutoffCompanionField_regular`: smooth compactly
  supported radial cutoff extending `companionField n f` to a globally Lipschitz `C^1` vector field
  on `[α, β] × ℝ^n`.
- `ivp_unique_on_Ioo`, `ivpSol`, and `jetVec_ivpSol_eventually_eq_nonautFlow`: uniqueness and
  canonical solution of initial value problems on `(a, b)` under conditions `(i)`–`(iii)`.

## Main declarations

- `Papers.arxiv_2209_08164.hasDerivAt_jetVec_of_isNthOrderODESol`
- `Papers.arxiv_2209_08164.isNthOrderODESol_of_hasDerivAt_companionField`
- `Papers.arxiv_2209_08164.radialCutoff`, `Papers.arxiv_2209_08164.cutoffCompanionField`,
  `Papers.arxiv_2209_08164.cutoffCompanionField_regular`
- `Papers.arxiv_2209_08164.ivp_unique_on_Ioo`, `Papers.arxiv_2209_08164.ivpSol`,
  `Papers.arxiv_2209_08164.isNthOrderODESol_ivpSol`,
  `Papers.arxiv_2209_08164.jetVec_ivpSol_self`,
  `Papers.arxiv_2209_08164.eqOn_ivpSol_of_isNthOrderODESol`,
  `Papers.arxiv_2209_08164.jetVec_ivpSol_eventually_eq_nonautFlow`

## Source correspondence

- `main.tex` (`arXiv:2209.08164`):
  - Initial value problem formulation (`main.tex:112-113, 132-136`): `ivp_unique_on_Ioo`,
    `ivpSol`, `jetVec_ivpSol_eventually_eq_nonautFlow`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2209_08164

/-! ### 1. First-Order Companion System Equivalence -/

section CompanionEquiv

private lemma differentiableOn_iteratedDeriv_of_contDiffOn {n k : ℕ} {a b : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y (Ioo a b)) (hk : k < n) :
    DifferentiableOn ℝ (iteratedDeriv k y) (Ioo a b) := by
  induction k generalizing n y with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    push_cast at hy
    rw [iteratedDeriv_zero]
    exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hy).1
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    push_cast at hy
    rw [iteratedDeriv_succ']
    have hderiv : ContDiffOn ℝ m (deriv y) (Ioo a b) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hy).2.2
    exact ih hderiv (Nat.lt_of_succ_lt_succ hk)

/-- If `y` solves `y^{(n)} = f(x, y, ..., y^{(n-1)})` on `(a, b)`, then `jetVec n y` solves the
first-order companion system `Y'(t) = companionField n f t (Y t)` at every `t ∈ (a, b)`. -/
theorem hasDerivAt_jetVec_of_isNthOrderODESol {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    {y : ℝ → ℝ} (hy : IsNthOrderODESol n f a b y) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (jetVec n y) (companionField n f t (jetVec n y t)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hdiff_i : DifferentiableAt ℝ (iteratedDeriv (i : ℕ) y) t :=
    (differentiableOn_iteratedDeriv_of_contDiffOn hy.1 i.isLt).differentiableAt
      (Ioo_mem_nhds ht.1 ht.2)
  have hd : HasDerivAt (iteratedDeriv (i : ℕ) y) (iteratedDeriv ((i : ℕ) + 1) y t) t := by
    rw [iteratedDeriv_succ]
    exact hdiff_i.hasDerivAt
  refine hd.congr_deriv ?_
  simp only [companionField_apply]
  split_ifs with hlt
  · rfl
  · have heq : (i : ℕ) + 1 = n := by omega
    rw [heq]
    exact hy.2 t ht

/-- Conversely, if `Y : ℝ → (Fin n → ℝ)` (`1 ≤ n`) solves `Y'(t) = companionField n f t (Y t)`
on `(a, b)`, then its zeroth component `y(t) = Y(t)_0` solves `IsNthOrderODESol n f a b y` and
has `jetVec n y t = Y t` for all `t ∈ (a, b)`. -/
theorem isNthOrderODESol_of_hasDerivAt_companionField {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ} (hf : SatisfiesCondI n f a b)
    {Y : ℝ → (Fin n → ℝ)} (hY : ∀ t ∈ Ioo a b, HasDerivAt Y (companionField n f t (Y t)) t) :
    IsNthOrderODESol n f a b (fun t ↦ Y t ⟨0, hn⟩) ∧
      ∀ t ∈ Ioo a b, jetVec n (fun s ↦ Y s ⟨0, hn⟩) t = Y t := by
  let y : ℝ → ℝ := fun t ↦ Y t ⟨0, hn⟩
  have hY_cont : ContinuousOn Y (Ioo a b) := fun t ht ↦ (hY t ht).continuousAt.continuousWithinAt
  have hY_comp : ∀ (k : ℕ) (hk : k < n) {t : ℝ}, t ∈ Ioo a b →
      HasDerivAt (fun s ↦ Y s ⟨k, hk⟩)
        (if hlt : k + 1 < n then Y t ⟨k + 1, hlt⟩ else f t (Y t)) t := by
    intro k hk t ht
    have hpi := (hasDerivAt_pi.mp (hY t ht)) ⟨k, hk⟩
    simpa only [companionField_apply] using hpi
  have hjet : ∀ (k : ℕ) (hk : k < n),
      EqOn (iteratedDeriv k y) (fun t ↦ Y t ⟨k, hk⟩) (Ioo a b) := by
    intro k
    induction k with
    | zero =>
      intro hk t _
      simp [y]
    | succ k ih =>
      intro hk t ht
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have heq_nhds : iteratedDeriv k y =ᶠ[𝓝 t] fun s ↦ Y s ⟨k, hk'⟩ :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ih hk' hs
      rw [iteratedDeriv_succ, heq_nhds.deriv_eq]
      have hd := (hY_comp k hk' ht).deriv
      simpa only [hk, ↓reduceDIte] using hd
  have hfinal : ∀ t ∈ Ioo a b, iteratedDeriv n y t = f t (jetVec n y t) := by
    intro t ht
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst hm
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have heq_nhds : iteratedDeriv m y =ᶠ[𝓝 t] fun s ↦ Y s ⟨m, hm_lt⟩ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hjet m hm_lt hs
    rw [iteratedDeriv_succ, heq_nhds.deriv_eq]
    have hd := (hY_comp m hm_lt ht).deriv
    have hnot_lt : ¬ (m + 1 < m + 1) := Nat.lt_irrefl _
    simp only [hnot_lt, ↓reduceDIte] at hd
    rw [hd]
    congr 1
    ext i
    exact (hjet i i.isLt ht).symm
  have hcont_mk : ∀ (m k : ℕ), k + m ≤ n → ContDiffOn ℝ m (iteratedDeriv k y) (Ioo a b) := by
    intro m
    induction m with
    | zero =>
      intro k hkm
      rw [Nat.cast_zero, contDiffOn_zero]
      by_cases hkn : k < n
      · exact ((continuous_apply (⟨k, hkn⟩ : Fin n)).comp_continuousOn hY_cont).congr
          fun t ht ↦ hjet k hkn ht
      · have hkeq : k = n := by omega
        subst hkeq
        have hfY : ContinuousOn (fun t ↦ f t (jetVec k y t)) (Ioo a b) := by
          have hj_eq : EqOn (jetVec k y) Y (Ioo a b) := fun t ht ↦
            funext fun i ↦ hjet i i.isLt ht
          exact (hf.comp (continuousOn_id.prodMk (hY_cont.congr hj_eq))
            fun t ht ↦ ⟨ht, mem_univ _⟩)
        exact hfY.congr fun t ht ↦ hfinal t ht
    | succ m ih =>
      intro k hkm
      have hkn : k < n := by omega
      have hdiff : DifferentiableOn ℝ (iteratedDeriv k y) (Ioo a b) := fun t ht ↦ by
        have heq_nhds : iteratedDeriv k y =ᶠ[𝓝 t] fun s ↦ Y s ⟨k, hkn⟩ :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hjet k hkn hs
        exact ((hY_comp k hkn ht).differentiableAt.congr_of_eventuallyEq
          heq_nhds).differentiableWithinAt
      have hsucc : ContDiffOn ℝ m (deriv (iteratedDeriv k y)) (Ioo a b) := by
        have h1 := ih (k + 1) (by omega)
        rwa [iteratedDeriv_succ] at h1
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨hdiff, ⟨fun h ↦ absurd h (WithTop.natCast_ne_top m), hsucc⟩⟩
  have hcont_n : ContDiffOn ℝ n y (Ioo a b) := by
    simpa [iteratedDeriv_zero] using hcont_mk n 0 (by omega)
  exact ⟨⟨hcont_n, hfinal⟩, fun t ht ↦ funext fun i ↦ hjet i i.isLt ht⟩

end CompanionEquiv

/-! ### 2. Smooth Radial Cutoff and Globally Lipschitz Companion Extension -/

section SmoothCutoff

/-- Smooth radial cutoff on `Fin n → ℝ` equal to `1` on `‖v‖ ≤ R` and vanishing for
`∑ i, (v i)^2 ≥ n * R^2 + 1`. -/
noncomputable def radialCutoff (n : ℕ) (R : ℝ) (v : Fin n → ℝ) : ℝ :=
  1 - Real.smoothTransition ((∑ i : Fin n, (v i) ^ 2) - (n : ℝ) * R ^ 2)

theorem contDiff_radialCutoff (n : ℕ) (R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (radialCutoff n R) := by
  unfold radialCutoff
  have hpoly : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun v : Fin n → ℝ ↦ (∑ i : Fin n, (v i) ^ 2) - (n : ℝ) * R ^ 2) := by
    fun_prop
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp hpoly)

theorem radialCutoff_eq_one_of_norm_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {v : Fin n → ℝ}
    (hv : ‖v‖ ≤ R) : radialCutoff n R v = 1 := by
  unfold radialCutoff
  have hsum : ∑ i : Fin n, (v i) ^ 2 ≤ (n : ℝ) * R ^ 2 := by
    calc ∑ i : Fin n, (v i) ^ 2
      _ ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |v i| ≤ R := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans hv
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
      _ = (n : ℝ) * R ^ 2 := by simp
  have htr : Real.smoothTransition ((∑ i : Fin n, (v i) ^ 2) - (n : ℝ) * R ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  linarith

theorem radialCutoff_eq_zero_of_le_norm {n : ℕ} {R : ℝ} {v : Fin n → ℝ}
    (hv : Real.sqrt ((n : ℝ) * R ^ 2 + 1) + 1 ≤ ‖v‖) : radialCutoff n R v = 0 := by
  unfold radialCutoff
  have hpos_rad : 0 ≤ (n : ℝ) * R ^ 2 + 1 := by positivity
  have hsqrt_lt : Real.sqrt ((n : ℝ) * R ^ 2 + 1) < ‖v‖ := by linarith
  have hsq_lt : (n : ℝ) * R ^ 2 + 1 < ‖v‖ ^ 2 := by
    have h1 := Real.sq_sqrt hpos_rad
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * R ^ 2 + 1), norm_nonneg v]
  have hsum_ge : ‖v‖ ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 := by
    by_cases hn : n = 0
    · subst hn
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖v i‖)
        Finset.univ_nonempty
      have hnorm_eq : ‖v‖ ≤ |v i₀| := by
        simpa only [Real.norm_eq_abs] using
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
      have hle_sum : (v i₀) ^ 2 ≤ ∑ i : Fin n, (v i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀)
      have h1 : ‖v‖ ^ 2 ≤ (v i₀) ^ 2 := by
        nlinarith [norm_nonneg v, abs_nonneg (v i₀), sq_abs (v i₀)]
      linarith
  have htr : Real.smoothTransition ((∑ i : Fin n, (v i) ^ 2) - (n : ℝ) * R ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  linarith

/-- Cut-off companion vector field agreeing with `companionField n f` inside `closedBall 0 R`. -/
noncomputable def cutoffCompanionField (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (R : ℝ)
    (t : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  companionField n (fun s w ↦ radialCutoff n R w * f s w) t v

theorem cutoffCompanionField_eq_of_norm_le {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (t : ℝ) {v : Fin n → ℝ} (hv : ‖v‖ ≤ R) :
    cutoffCompanionField n f R t v = companionField n f t v := by
  ext i
  simp only [cutoffCompanionField, companionField_apply]
  split_ifs
  · rfl
  · rw [radialCutoff_eq_one_of_norm_le hR hv, one_mul]

private lemma continuous_clm_pi {n : ℕ} :
    Continuous (fun (tuple : Fin n → (Fin n → ℝ) →L[ℝ] ℝ) ↦ ContinuousLinearMap.pi tuple) := by
  rw [Metric.continuous_iff]
  intro tuple ε hε
  refine ⟨ε, hε, fun tuple' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) hdist
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  change ‖tuple' i v - tuple i v‖ ≤ ‖tuple' - tuple‖ * ‖v‖
  calc ‖tuple' i v - tuple i v‖
    _ = ‖(tuple' i - tuple i) v‖ := rfl
    _ ≤ ‖tuple' i - tuple i‖ * ‖v‖ := (tuple' i - tuple i).le_opNorm v
    _ ≤ ‖tuple' - tuple‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (tuple' - tuple) i) (norm_nonneg v)

theorem cutoffCompanionField_regular {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    {α β R : ℝ} (hαβ : Icc α β ⊆ Ioo a b) :
    ContinuousOn (uncurry (cutoffCompanionField n f R)) (Icc α β ×ˢ univ) ∧
      (∀ t ∈ Icc α β, ContDiff ℝ 1 (cutoffCompanionField n f R t)) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ 1 →
        ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦
          iteratedFDeriv ℝ k (cutoffCompanionField n f R p.1) p.2) (Icc α β ×ˢ univ)) ∧
      ∃ K : ℝ, ∀ t ∈ Icc α β, ∀ v w : Fin n → ℝ,
        ‖cutoffCompanionField n f R t v - cutoffCompanionField n f R t w‖ ≤ K * ‖v - w‖ := by
  let g : ℝ → (Fin n → ℝ) → ℝ := fun t v ↦ radialCutoff n R v * f t v
  have hχ_cont : Continuous (radialCutoff n R) := (contDiff_radialCutoff n R).continuous
  have hg_cont : ContinuousOn (uncurry g) (Icc α β ×ˢ univ) := by
    have hf_sub : ContinuousOn (uncurry f) (Icc α β ×ˢ univ) := hI.mono (prod_mono_left hαβ)
    exact (hχ_cont.comp continuous_snd).continuousOn.mul hf_sub
  have hg_smooth : ∀ t ∈ Icc α β, ContDiff ℝ 1 (g t) := fun t ht ↦
    ((contDiff_radialCutoff n R).of_le (by simp)).mul
      (contDiff_apply_of_satisfiesCondII hII (hαβ ht))
  have hg_fderiv_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (g p.1) p.2)
      (Icc α β ×ˢ univ) := by
    have hf_sub : ContinuousOn (uncurry f) (Icc α β ×ˢ univ) := hI.mono (prod_mono_left hαβ)
    have hDf_sub : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (f p.1) p.2)
        (Icc α β ×ˢ univ) :=
      (continuousOn_fderiv_of_satisfiesCondII hII).mono (prod_mono_left hαβ)
    have hDχ : Continuous (fun v : Fin n → ℝ ↦ fderiv ℝ (radialCutoff n R) v) :=
      ((contDiff_radialCutoff n R).fderiv_right (m := 1) (by simp)).continuous
    have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (g p.1) p.2)
        (fun p : ℝ × (Fin n → ℝ) ↦
          radialCutoff n R p.2 • fderiv ℝ (f p.1) p.2 +
            f p.1 p.2 • fderiv ℝ (radialCutoff n R) p.2) (Icc α β ×ˢ univ) := by
      intro p hp
      have hdχ := ((contDiff_radialCutoff n R).differentiable (by simp) p.2).hasFDerivAt
      have hdf := ((contDiff_apply_of_satisfiesCondII hII (hαβ hp.1)).differentiable
        one_ne_zero p.2).hasFDerivAt
      exact (hdχ.mul hdf).fderiv
    refine ContinuousOn.congr ?_ heq
    exact ((hχ_cont.comp continuous_snd).continuousOn.smul hDf_sub).add
      (hf_sub.smul (hDχ.comp continuous_snd).continuousOn)
  have hF_cont : ContinuousOn (uncurry (cutoffCompanionField n f R)) (Icc α β ×ˢ univ) := by
    rw [continuousOn_pi]
    intro i
    simp only [uncurry, cutoffCompanionField, companionField_apply]
    split_ifs
    · exact (continuous_apply _).comp_continuousOn continuousOn_snd
    · exact hg_cont
  have hF_smooth : ∀ t ∈ Icc α β, ContDiff ℝ 1 (cutoffCompanionField n f R t) := by
    intro t ht
    rw [contDiff_pi]
    intro i
    simp only [cutoffCompanionField, companionField_apply]
    split_ifs
    · exact contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) _
    · exact hg_smooth t ht
  have hF_fderiv_cont : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (cutoffCompanionField n f R p.1) p.2)
      (Icc α β ×ˢ univ) := by
    have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (cutoffCompanionField n f R p.1) p.2)
        (fun p : ℝ × (Fin n → ℝ) ↦ ContinuousLinearMap.pi fun i : Fin n ↦
          if hlt : (i : ℕ) + 1 < n then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨(i : ℕ) + 1, hlt⟩
          else fderiv ℝ (g p.1) p.2) (Icc α β ×ˢ univ) := by
      intro p hp
      refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
      simp only [cutoffCompanionField, companionField_apply]
      split_ifs with hlt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨(i : ℕ) + 1, hlt⟩).hasFDerivAt
      · exact ((hg_smooth p.1 hp.1).differentiable one_ne_zero p.2).hasFDerivAt
    refine ContinuousOn.congr ?_ heq
    refine continuous_clm_pi.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
    split_ifs
    · exact continuousOn_const
    · exact hg_fderiv_cont
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦
        iteratedFDeriv ℝ k (cutoffCompanionField n f R p.1) p.2) (Icc α β ×ˢ univ) := by
    intro k hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    interval_cases k
    · have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦
          iteratedFDeriv ℝ 0 (cutoffCompanionField n f R p.1) p.2)
          ((continuousMultilinearCurryFin0 ℝ (Fin n → ℝ) (Fin n → ℝ)).symm ∘
            uncurry (cutoffCompanionField n f R)) (Icc α β ×ˢ univ) := by
        intro p _; ext; simp [uncurry]
      exact ContinuousOn.congr
        ((continuousMultilinearCurryFin0 ℝ (Fin n → ℝ) (Fin n → ℝ)).symm.continuous
          |>.comp_continuousOn hF_cont) heq
    · have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦
          iteratedFDeriv ℝ 1 (cutoffCompanionField n f R p.1) p.2)
          ((continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)).symm ∘
            fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (cutoffCompanionField n f R p.1) p.2)
          (Icc α β ×ˢ univ) := by
        intro p _; ext v; simp
      exact ContinuousOn.congr
        ((continuousMultilinearCurryFin1 ℝ (Fin n → ℝ) (Fin n → ℝ)).symm.continuous
          |>.comp_continuousOn hF_fderiv_cont) heq
  let R_out : ℝ := Real.sqrt ((n : ℝ) * R ^ 2 + 1) + 2
  have hcpt : IsCompact (Icc α β ×ˢ closedBall (0 : Fin n → ℝ) R_out) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Fin n → ℝ) R_out)
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (hF_fderiv_cont.mono (prod_mono_right (subset_univ _)))
  refine ⟨hF_cont, hF_smooth, hF_iter, max M 1, fun t ht v w ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hF_smooth t ht).differentiable one_ne_zero z)
    (fun z _ ↦ ?_) (mem_univ w) (mem_univ v)
  by_cases hz : ‖z‖ ≤ R_out
  · exact (hM (t, z) ⟨ht, by simpa [dist_eq_norm] using hz⟩).trans (le_max_left M 1)
  · push Not at hz
    have hball_out : ball z 1 ⊆ {u : Fin n → ℝ | Real.sqrt ((n : ℝ) * R ^ 2 + 1) + 1 ≤ ‖u‖} := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have htri : ‖z‖ ≤ ‖u‖ + ‖u - z‖ := by
        simpa [norm_sub_rev] using norm_le_insert' z u
      have hRout_def : R_out = Real.sqrt ((n : ℝ) * R ^ 2 + 1) + 2 := rfl
      change Real.sqrt ((n : ℝ) * R ^ 2 + 1) + 1 ≤ ‖u‖
      linarith
    have hev_const : cutoffCompanionField n f R t =ᶠ[𝓝 z]
        fun u : Fin n → ℝ ↦ companionField n (fun _ _ ↦ 0) t u := by
      filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with u hu
      ext i
      simp only [cutoffCompanionField, companionField_apply]
      split_ifs
      · rfl
      · rw [radialCutoff_eq_zero_of_le_norm (hball_out hu), zero_mul]
    have hclm : HasFDerivAt (fun u : Fin n → ℝ ↦ companionField n (fun _ _ ↦ 0) t u)
        (ContinuousLinearMap.pi fun i : Fin n ↦
          if hlt : (i : ℕ) + 1 < n then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨(i : ℕ) + 1, hlt⟩
          else 0) z := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      simp only [companionField_apply]
      split_ifs with hlt
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          ⟨(i : ℕ) + 1, hlt⟩).hasFDerivAt
      · exact hasFDerivAt_const 0 z
    have hfd : fderiv ℝ (cutoffCompanionField n f R t) z =
        ContinuousLinearMap.pi fun i : Fin n ↦
          if hlt : (i : ℕ) + 1 < n then
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
              ⟨(i : ℕ) + 1, hlt⟩
          else 0 :=
      (hclm.congr_of_eventuallyEq hev_const).fderiv
    rw [hfd]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_).trans
      (le_max_right M 1)
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro i
    simp only [ContinuousLinearMap.pi_apply]
    split_ifs
    · exact norm_le_pi_norm u _
    · simp [norm_nonneg]

end SmoothCutoff

/-! ### 3. IVP Uniqueness and Canonical Solution Operator -/

section IVPUniqueness

/-- **Uniqueness of IVP solutions on `(a, b)`**: under conditions `(i)` and `(ii)`, two
solutions `y₁, y₂` of `(\ref{eq1})` on `(a, b)` sharing the same `n`-jet at `x₀ ∈ (a, b)`
agree on `(a, b)`. -/
theorem ivp_unique_on_Ioo {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b) (hx₀ : x₀ ∈ Ioo a b)
    {y₁ y₂ : ℝ → ℝ} (hy₁ : IsNthOrderODESol n f a b y₁) (hy₂ : IsNthOrderODESol n f a b y₂)
    (hinit : jetVec n y₁ x₀ = jetVec n y₂ x₀) : EqOn y₁ y₂ (Ioo a b) := by
  by_cases hn : n = 0
  · subst hn
    intro t ht
    have h1 := hy₁.2 t ht
    have h2 := hy₂.2 t ht
    have hj : jetVec 0 y₁ t = jetVec 0 y₂ t := Subsingleton.elim _ _
    rw [iteratedDeriv_zero] at h1 h2
    rw [h1, h2, hj]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  intro t ht
  let α : ℝ := min x₀ t
  let β : ℝ := max x₀ t
  have hαβ : Icc α β ⊆ Ioo a b := fun s hs ↦
    ⟨lt_of_lt_of_le (lt_min hx₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hx₀.2 ht.2)⟩
  have ht₀_mem : x₀ ∈ Icc α β := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc α β := ⟨min_le_right _ _, le_max_right _ _⟩
  have hY₁_cont : ContinuousOn (jetVec n y₁) (Icc α β) := fun s hs ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol hy₁ (hαβ hs)).continuousAt.continuousWithinAt
  have hY₂_cont : ContinuousOn (jetVec n y₂) (Icc α β) := fun s hs ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol hy₂ (hαβ hs)).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₁_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₂_cont
  let R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨hF_cont, _, _, K, hF_lip⟩ :=
    cutoffCompanionField_regular hI hII hαβ
  have hY₁_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀_mem hF_cont hF_lip hY₁_cont hinit
    fun s hs ↦ by
      have hs_mem : s ∈ Icc α β := Ioo_subset_Icc_self hs
      rw [cutoffCompanionField_eq_of_norm_le hR_pos.le s
        ((hR₁ s hs_mem).trans ((le_max_left _ _).trans (le_max_left _ _)))]
      exact hasDerivAt_jetVec_of_isNthOrderODESol hy₁ (hαβ hs_mem)
  have hY₂_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀_mem hF_cont hF_lip hY₂_cont rfl
    fun s hs ↦ by
      have hs_mem : s ∈ Icc α β := Ioo_subset_Icc_self hs
      rw [cutoffCompanionField_eq_of_norm_le hR_pos.le s
        ((hR₂ s hs_mem).trans ((le_max_right _ _).trans (le_max_left _ _)))]
      exact hasDerivAt_jetVec_of_isNthOrderODESol hy₂ (hαβ hs_mem)
  have hvec := (hY₁_eq ht_mem).trans (hY₂_eq ht_mem).symm
  exact congrFun hvec ⟨0, hn1⟩

/-- Canonical IVP solution on `(a, b)` for `y^{(n)} = f(x, y, ..., y^{(n-1)})` with initial
`n`-jet `c` at `x₀`. -/
noncomputable def ivpSol (n : ℕ) (f : ℝ → (Fin n → ℝ) → ℝ) (a b x₀ : ℝ) (c : Fin n → ℝ) :
    ℝ → ℝ :=
  @dite _ (∃ y : ℝ → ℝ, IsNthOrderODESol n f a b y ∧ jetVec n y x₀ = c)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem isNthOrderODESol_ivpSol {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b) (c : Fin n → ℝ) :
    IsNthOrderODESol n f a b (ivpSol n f a b x₀ c) := by
  have hex := hIII x₀ hx₀ c
  rw [ivpSol, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

theorem jetVec_ivpSol_self {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b) (c : Fin n → ℝ) :
    jetVec n (ivpSol n f a b x₀ c) x₀ = c := by
  have hex := hIII x₀ hx₀ c
  rw [ivpSol, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

theorem eqOn_ivpSol_of_isNthOrderODESol {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} {a b x₀ : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) (hx₀ : x₀ ∈ Ioo a b) {y : ℝ → ℝ}
    (hy : IsNthOrderODESol n f a b y) :
    EqOn y (ivpSol n f a b x₀ (jetVec n y x₀)) (Ioo a b) :=
  ivp_unique_on_Ioo hI hII hx₀ hy (isNthOrderODESol_ivpSol hIII hx₀ _)
    (jetVec_ivpSol_self hIII hx₀ _).symm

private lemma nonautFlow_tube_helper {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b α β x₀ R K : ℝ} (hI : SatisfiesCondI n f a b)
    (hII : SatisfiesCondII n f a b) (hIII : SatisfiesCondIII n f a b)
    (hαβ : Icc α β ⊆ Ioo a b) (hx₀ : x₀ ∈ Ioo α β)
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hF_cont : ContinuousOn (uncurry F) (Icc α β ×ˢ univ))
    (hF_lip : ∀ t ∈ Icc α β, ∀ v w : Fin n → ℝ, ‖F t v - F t w‖ ≤ K * ‖v - w‖)
    (hF_eq : ∀ (t : ℝ) (v : Fin n → ℝ), ‖v‖ ≤ R → F t v = companionField n f t v)
    (c_star : Fin n → ℝ)
    (htube : ∀ t ∈ Icc α β, ‖jetVec n (ivpSol n f a b x₀ c_star) t‖ ≤ R - 2) :
    ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (x₀, c_star),
      p.1 ∈ Ioo α β ∧
      ∀ t ∈ Icc α β,
        jetVec n (ivpSol n f a b p.1 p.2) t = ODE.nonautFlow F α β p.1 p.2 t := by
  have hx₀_ab : x₀ ∈ Ioo a b := hαβ (Ioo_subset_Icc_self hx₀)
  have hY0_cont : ContinuousOn (jetVec n (ivpSol n f a b x₀ c_star)) (Icc α β) := fun s hs ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol (isNthOrderODESol_ivpSol hIII hx₀_ab c_star)
      (hαβ hs)).continuousAt.continuousWithinAt
  let K' : ℝ := max K 0
  have hK'_nn : 0 ≤ K' := le_max_right K 0
  have hF_lip' : ∀ t ∈ Icc α β, ∀ v w : Fin n → ℝ, ‖F t v - F t w‖ ≤ K' * ‖v - w‖ :=
    fun t ht v w ↦ (hF_lip t ht v w).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  have hY0_flow : EqOn (jetVec n (ivpSol n f a b x₀ c_star))
      (ODE.nonautFlow F α β x₀ c_star) (Icc α β) :=
    ODE.eq_nonautFlow_of_hasDerivAt (Ioo_subset_Icc_self hx₀) hF_cont hF_lip hY0_cont
      (jetVec_ivpSol_self hIII hx₀_ab c_star) fun s hs ↦ by
        have hs_mem := Ioo_subset_Icc_self hs
        rw [hF_eq s _ ((htube s hs_mem).trans (by linarith))]
        exact hasDerivAt_jetVec_of_isNthOrderODESol
          (isNthOrderODESol_ivpSol hIII hx₀_ab c_star) (hαβ hs_mem)
  obtain ⟨C_init, hC_init⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s : ℝ ↦ F s c_star)
    (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩)
  let M_init : ℝ := max C_init 1
  have hM_init_pos : 0 < M_init := by positivity
  let δ_flow : ℝ := Real.exp (-K' * (β - α)) / 2
  have hδ_flow_pos : 0 < δ_flow := by positivity
  let η₁ : ℝ := min (min (x₀ - α) (β - x₀))
    ((δ_flow / 2) / (M_init * Real.exp (K' * (β - α))))
  let η₂ : ℝ := (δ_flow / 2) / Real.exp (K' * (β - α))
  have hη₁_pos : 0 < η₁ := by
    have : 0 < x₀ - α := sub_pos.mpr hx₀.1
    have : 0 < β - x₀ := sub_pos.mpr hx₀.2
    have : 0 < Real.exp (K' * (β - α)) := Real.exp_pos _
    positivity
  have hη₂_pos : 0 < η₂ := by
    have : 0 < Real.exp (K' * (β - α)) := Real.exp_pos _
    positivity
  filter_upwards [Metric.ball_mem_nhds (x₀, c_star) (lt_min hη₁_pos hη₂_pos)] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hp1_η₁ : dist p.1 x₀ < η₁ := lt_of_lt_of_le hp.1 (min_le_left _ _)
  have hp2_η₂ : dist p.2 c_star < η₂ := lt_of_lt_of_le hp.2 (min_le_right _ _)
  rw [Real.dist_eq] at hp1_η₁
  have hp1_oo : p.1 ∈ Ioo α β := by
    have h1 : |p.1 - x₀| < x₀ - α := lt_of_lt_of_le hp1_η₁
      ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |p.1 - x₀| < β - x₀ := lt_of_lt_of_le hp1_η₁
      ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hp1_cc : p.1 ∈ Icc α β := Ioo_subset_Icc_self hp1_oo
  have hx₀_cc : x₀ ∈ Icc α β := Ioo_subset_Icc_self hx₀
  have habs_p1 : |x₀ - p.1| ≤ β - α := by
    rw [abs_le]; constructor <;> linarith [hp1_cc.1, hp1_cc.2, hx₀_cc.1, hx₀_cc.2]
  have hterm1 : dist (ODE.nonautFlow F α β p.1 p.2 x₀)
      (ODE.nonautFlow F α β p.1 c_star x₀) ≤ δ_flow / 2 := by
    calc dist (ODE.nonautFlow F α β p.1 p.2 x₀) (ODE.nonautFlow F α β p.1 c_star x₀)
      _ ≤ dist p.2 c_star * Real.exp (K' * |x₀ - p.1|) :=
          ODE.dist_nonautFlow_self_le hp1_cc hx₀_cc hF_cont hF_lip' p.2 c_star
      _ ≤ η₂ * Real.exp (K' * (β - α)) :=
          mul_le_mul hp2_η₂.le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_p1 hK'_nn))
            (Real.exp_pos _).le (by positivity)
      _ = δ_flow / 2 := by
          have : Real.exp (K' * (β - α)) ≠ 0 := Real.exp_ne_zero _
          dsimp only [η₂]; field_simp
  have hterm2 : dist (ODE.nonautFlow F α β p.1 c_star x₀) c_star ≤ δ_flow / 2 := by
    rw [dist_eq_norm]
    have hgr : ‖ODE.nonautFlow F α β p.1 c_star x₀ - c_star‖ ≤
        gronwallBound 0 K' M_init |x₀ - p.1| := by
      rcases le_total p.1 x₀ with hle | hge
      · have hsub : Icc p.1 x₀ ⊆ Icc α β := fun s hs ↦ ⟨hp1_cc.1.trans hs.1, hs.2.trans hx₀_cc.2⟩
        have h := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := fun s ↦ ODE.nonautFlow F α β p.1 c_star s - c_star)
          (f' := fun s ↦ F s (ODE.nonautFlow F α β p.1 c_star s))
          (δ := 0) (K := K') (ε := M_init) (a := p.1) (b := x₀)
          ((ODE.continuousOn_nonautFlow hp1_cc hF_cont hF_lip c_star).mono hsub |>.sub
            continuousOn_const)
          (fun s hs ↦ ((ODE.hasDerivWithinAt_nonautFlow hp1_cc hF_cont hF_lip c_star
            (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Ico_mem_nhdsGE (hs.2.trans_le hx₀_cc.2))
                fun r hr ↦ ⟨hp1_cc.1.trans (hs.1.trans hr.1), hr.2.le⟩)).sub_const c_star)
          (by simp [ODE.nonautFlow_init _ hp1_cc])
          (fun s hs ↦ by
            have hs_cc := hsub (Ico_subset_Icc_self hs)
            rw [← sub_add_cancel (F s (ODE.nonautFlow F α β p.1 c_star s)) (F s c_star)]
            exact (norm_add_le _ _).trans (add_le_add (hF_lip' s hs_cc _ _)
              ((hC_init s hs_cc).trans (le_max_left _ _))))
          x₀ ⟨hle, le_rfl⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
      · let r₀ : ℝ := p.1 - x₀
        have hr₀_nn : 0 ≤ r₀ := sub_nonneg.mpr hge
        have hmap : ∀ r ∈ Icc 0 r₀, p.1 - r ∈ Icc α β := fun r hr ↦
          ⟨by dsimp [r₀] at hr; linarith [hx₀_cc.1, hr.2],
           by linarith [hp1_cc.2, hr.1]⟩
        have h := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := fun r ↦ ODE.nonautFlow F α β p.1 c_star (p.1 - r) - c_star)
          (f' := fun r ↦ -(F (p.1 - r) (ODE.nonautFlow F α β p.1 c_star (p.1 - r))))
          (δ := 0) (K := K') (ε := M_init) (a := 0) (b := r₀)
          (((ODE.continuousOn_nonautFlow hp1_cc hF_cont hF_lip c_star).comp
            (continuous_const.sub continuous_id).continuousOn hmap).sub continuousOn_const)
          (fun r hr ↦ by
            have hr_cc := hmap r (Ico_subset_Icc_self hr)
            have hd1 : HasDerivWithinAt (fun u ↦ p.1 - u) (-1) (Ici r) r := by
              convert ((hasDerivAt_const r p.1).sub (hasDerivAt_id' r)).hasDerivWithinAt using 1
              ring
            have hd1_ico : HasDerivWithinAt (fun u ↦ p.1 - u) (-1) (Ico r r₀) r :=
              hd1.mono Ico_subset_Ici_self
            have hd2_ico :=
              (ODE.hasDerivWithinAt_nonautFlow hp1_cc hF_cont hF_lip c_star hr_cc).scomp
                r hd1_ico (fun u hu ↦
                  ⟨by dsimp [r₀] at hu; linarith [hx₀_cc.1, hu.2],
                   by linarith [hp1_cc.2, hr.1, hu.1]⟩)
            have hd2 := hd2_ico.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hr.2)
            simpa [neg_smul] using hd2.sub_const c_star)
          (by simp [ODE.nonautFlow_init _ hp1_cc])
          (fun r hr ↦ by
            have hr_cc := hmap r (Ico_subset_Icc_self hr)
            rw [norm_neg, ← sub_add_cancel
              (F (p.1 - r) (ODE.nonautFlow F α β p.1 c_star (p.1 - r))) (F (p.1 - r) c_star)]
            exact (norm_add_le _ _).trans (add_le_add (hF_lip' (p.1 - r) hr_cc _ _)
              ((hC_init (p.1 - r) hr_cc).trans (le_max_left _ _))))
          r₀ ⟨hr₀_nn, le_rfl⟩
        have hsub_r₀ : p.1 - r₀ = x₀ := by dsimp [r₀]; ring
        have habs_eq : |x₀ - p.1| = r₀ - 0 := by
          rw [abs_sub_comm, abs_of_nonneg hr₀_nn]; dsimp [r₀]; ring
        rw [hsub_r₀] at h
        rwa [habs_eq]
    have hgr_le : gronwallBound 0 K' M_init |x₀ - p.1| ≤
        M_init * |p.1 - x₀| * Real.exp (K' * (β - α)) := by
      unfold gronwallBound
      split_ifs with hK0
      · simp [hK0, abs_sub_comm]
      · have hKpos : 0 < K' := lt_of_le_of_ne hK'_nn (Ne.symm hK0)
        have hexp : Real.exp (K' * |x₀ - p.1|) - 1 ≤
            K' * |x₀ - p.1| * Real.exp (K' * |x₀ - p.1|) := by
          have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K' * |x₀ - p.1|)))
            (Real.exp_pos (K' * |x₀ - p.1|)).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
        have hexp_mon : Real.exp (K' * |p.1 - x₀|) ≤ Real.exp (K' * (β - α)) := by
          rw [abs_sub_comm]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_p1 hK'_nn)
        calc 0 * Real.exp (K' * |x₀ - p.1|) + M_init / K' * (Real.exp (K' * |x₀ - p.1|) - 1)
          _ = M_init / K' * (Real.exp (K' * |x₀ - p.1|) - 1) := by ring
          _ ≤ M_init / K' * (K' * |x₀ - p.1| * Real.exp (K' * |x₀ - p.1|)) :=
              mul_le_mul_of_nonneg_left hexp (div_nonneg hM_init_pos.le hKpos.le)
          _ = M_init * |p.1 - x₀| * Real.exp (K' * |p.1 - x₀|) := by
              rw [abs_sub_comm]; field_simp
          _ ≤ M_init * |p.1 - x₀| * Real.exp (K' * (β - α)) :=
              mul_le_mul_of_nonneg_left hexp_mon (mul_nonneg hM_init_pos.le (abs_nonneg _))
    have hp1_bound : |p.1 - x₀| ≤ (δ_flow / 2) / (M_init * Real.exp (K' * (β - α))) :=
      hp1_η₁.le.trans (min_le_right _ _)
    have hexp_ne : Real.exp (K' * (β - α)) ≠ 0 := Real.exp_ne_zero _
    calc ‖ODE.nonautFlow F α β p.1 c_star x₀ - c_star‖
      _ ≤ gronwallBound 0 K' M_init |x₀ - p.1| := hgr
      _ ≤ M_init * |p.1 - x₀| * Real.exp (K' * (β - α)) := hgr_le
      _ ≤ M_init * ((δ_flow / 2) / (M_init * Real.exp (K' * (β - α)))) *
            Real.exp (K' * (β - α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp1_bound hM_init_pos.le) (Real.exp_pos _).le
      _ = δ_flow / 2 := by field_simp
  have hdist_x₀ : dist (ODE.nonautFlow F α β p.1 p.2 x₀) c_star ≤ δ_flow := by
    calc dist (ODE.nonautFlow F α β p.1 p.2 x₀) c_star
      _ ≤ dist (ODE.nonautFlow F α β p.1 p.2 x₀) (ODE.nonautFlow F α β p.1 c_star x₀) +
            dist (ODE.nonautFlow F α β p.1 c_star x₀) c_star := dist_triangle _ _ _
      _ ≤ δ_flow / 2 + δ_flow / 2 := add_le_add hterm1 hterm2
      _ = δ_flow := add_halves δ_flow
  refine ⟨hp1_oo, fun t ht ↦ ?_⟩
  have hstay : ∀ s ∈ Icc α β, ‖ODE.nonautFlow F α β p.1 p.2 s‖ ≤ R := by
    intro s hs
    have hcomp : ODE.nonautFlow F α β p.1 p.2 s =
        ODE.nonautFlow F α β x₀ (ODE.nonautFlow F α β p.1 p.2 x₀) s :=
      (ODE.nonautFlow_comp hp1_cc hx₀_cc hs hF_cont hF_lip p.2).symm
    have habs_s : |s - x₀| ≤ β - α := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hx₀_cc.1, hx₀_cc.2]
    have hdist_s : dist (ODE.nonautFlow F α β p.1 p.2 s)
        (ODE.nonautFlow F α β x₀ c_star s) ≤ 1 := by
      rw [hcomp]
      calc dist (ODE.nonautFlow F α β x₀ (ODE.nonautFlow F α β p.1 p.2 x₀) s)
            (ODE.nonautFlow F α β x₀ c_star s)
        _ ≤ dist (ODE.nonautFlow F α β p.1 p.2 x₀) c_star * Real.exp (K' * |s - x₀|) :=
            ODE.dist_nonautFlow_self_le hx₀_cc hs hF_cont hF_lip' _ c_star
        _ ≤ δ_flow * Real.exp (K' * (β - α)) :=
            mul_le_mul hdist_x₀
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_s hK'_nn))
              (Real.exp_pos _).le (by positivity)
        _ = 1 / 2 := by
            dsimp only [δ_flow]
            rw [neg_mul, Real.exp_neg]
            have : Real.exp (K' * (β - α)) ≠ 0 := Real.exp_ne_zero _
            field_simp
        _ ≤ 1 := by norm_num
    have hnorm_tri : ‖ODE.nonautFlow F α β p.1 p.2 s‖ ≤
        ‖ODE.nonautFlow F α β x₀ c_star s‖ +
          ‖ODE.nonautFlow F α β p.1 p.2 s - ODE.nonautFlow F α β x₀ c_star s‖ :=
      norm_le_insert' _ _
    rw [← dist_eq_norm] at hnorm_tri
    have h0_s : ‖ODE.nonautFlow F α β x₀ c_star s‖ ≤ R - 2 := by
      rw [← hY0_flow hs]; exact htube s hs
    linarith
  have hsub_oo : Ioo α β ⊆ Ioo a b := Ioo_subset_Icc_self.trans hαβ
  have hsol_αβ : IsNthOrderODESol n f α β
      (fun s ↦ ODE.nonautFlow F α β p.1 p.2 s ⟨0, hn⟩) ∧
      ∀ s ∈ Ioo α β,
        jetVec n (fun r ↦ ODE.nonautFlow F α β p.1 p.2 r ⟨0, hn⟩) s =
          ODE.nonautFlow F α β p.1 p.2 s := by
    refine isNthOrderODESol_of_hasDerivAt_companionField hn (hI.mono (prod_mono_left hsub_oo))
      fun s hs ↦ ?_
    have hd := ODE.hasDerivAt_nonautFlow hp1_cc hF_cont hF_lip p.2 hs
    rwa [hF_eq s _ (hstay s (Ioo_subset_Icc_self hs))] at hd
  have hinit_αβ : jetVec n (fun r ↦ ODE.nonautFlow F α β p.1 p.2 r ⟨0, hn⟩) p.1 =
      jetVec n (ivpSol n f a b p.1 p.2) p.1 := by
    rw [hsol_αβ.2 p.1 hp1_oo, ODE.nonautFlow_init _ hp1_cc,
      jetVec_ivpSol_self hIII (hαβ hp1_cc) p.2]
  have hy_αβ : IsNthOrderODESol n f α β (ivpSol n f a b p.1 p.2) := by
    have hfull := isNthOrderODESol_ivpSol hIII (hαβ hp1_cc) p.2
    exact ⟨hfull.1.mono hsub_oo, fun s hs ↦ hfull.2 s (hsub_oo hs)⟩
  have hII_oo : SatisfiesCondII n f α β := by
    obtain ⟨df, hc, hd⟩ := hII
    exact ⟨df, fun i ↦ (hc i).mono (prod_mono_left hsub_oo),
      fun i x hx v ↦ hd i x (hsub_oo hx) v⟩
  have heq_oo : EqOn
      (fun r ↦ ODE.nonautFlow F α β p.1 p.2 r ⟨0, hn⟩)
      (ivpSol n f a b p.1 p.2) (Ioo α β) :=
    ivp_unique_on_Ioo (hI.mono (prod_mono_left hsub_oo)) hII_oo
      hp1_oo hsol_αβ.1 hy_αβ hinit_αβ
  have hjet1_cont : ContinuousOn (jetVec n (ivpSol n f a b p.1 p.2)) (Icc α β) := fun s hs ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol (isNthOrderODESol_ivpSol hIII (hαβ hp1_cc) p.2)
      (hαβ hs)).continuousAt.continuousWithinAt
  have hjet2_cont : ContinuousOn (ODE.nonautFlow F α β p.1 p.2) (Icc α β) :=
    ODE.continuousOn_nonautFlow hp1_cc hF_cont hF_lip p.2
  have hjet_oo : EqOn (jetVec n (ivpSol n f a b p.1 p.2))
      (ODE.nonautFlow F α β p.1 p.2) (Ioo α β) := fun s hs ↦ by
    have hev : ivpSol n f a b p.1 p.2 =ᶠ[𝓝 s]
        fun r ↦ ODE.nonautFlow F α β p.1 p.2 r ⟨0, hn⟩ :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ (heq_oo hr).symm
    rw [← hsol_αβ.2 s hs]
    ext j
    exact (hev.iteratedDeriv (j : ℕ)).eq_of_nhds
  have hcl : closure (Ioo α β) = Icc α β := closure_Ioo (hp1_oo.1.trans hp1_oo.2).ne
  have hjet_cc : EqOn (jetVec n (ivpSol n f a b p.1 p.2))
      (ODE.nonautFlow F α β p.1 p.2) (Icc α β) :=
    hjet_oo.of_subset_closure hjet1_cont hjet2_cont Ioo_subset_Icc_self (by rw [hcl])
  exact hjet_cc ht

/-- On a compact subinterval `[α, β] ⊂ (a, b)` containing `x₀`, for `(t₀, γ)` in a neighborhood of
`(x₀, c*)`, `jetVec n (ivpSol n f a b t₀ γ) t` coincides with `ODE.nonautFlow` of the cut-off
companion field `cutoffCompanionField n f R`. -/
theorem jetVec_ivpSol_eventually_eq_nonautFlow {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → (Fin n → ℝ) → ℝ} {a b : ℝ}
    (hI : SatisfiesCondI n f a b) (hII : SatisfiesCondII n f a b)
    (hIII : SatisfiesCondIII n f a b) {α β x₀ : ℝ} (hαβ : Icc α β ⊆ Ioo a b)
    (hx₀ : x₀ ∈ Ioo α β) (c_star : Fin n → ℝ) :
    ∃ R > 0, (∀ t ∈ Icc α β, ‖jetVec n (ivpSol n f a b x₀ c_star) t‖ ≤ R - 2) ∧
      ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (x₀, c_star),
        p.1 ∈ Ioo α β ∧
        ∀ t ∈ Icc α β,
          jetVec n (ivpSol n f a b p.1 p.2) t =
            ODE.nonautFlow (cutoffCompanionField n f R) α β p.1 p.2 t := by
  have hx₀_ab : x₀ ∈ Ioo a b := hαβ (Ioo_subset_Icc_self hx₀)
  have hY0_cont : ContinuousOn (jetVec n (ivpSol n f a b x₀ c_star)) (Icc α β) := fun s hs ↦
    (hasDerivAt_jetVec_of_isNthOrderODESol (isNthOrderODESol_ivpSol hIII hx₀_ab c_star)
      (hαβ hs)).continuousAt.continuousWithinAt
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hY0_cont
  let R : ℝ := max R₀ 0 + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨hF_cont, _, _, K, hF_lip⟩ := cutoffCompanionField_regular hI hII hαβ
  have htube : ∀ t ∈ Icc α β, ‖jetVec n (ivpSol n f a b x₀ c_star) t‖ ≤ R - 2 := fun t ht ↦
    (hR₀ t ht).trans (by dsimp only [R]; linarith [le_max_left R₀ 0])
  exact ⟨R, hR_pos, htube, nonautFlow_tube_helper hn hI hII hIII hαβ hx₀
    hF_cont hF_lip (fun t _ hv ↦ cutoffCompanionField_eq_of_norm_le hR_pos.le t hv)
    c_star htube⟩

end IVPUniqueness

end Papers.arxiv_2209_08164
