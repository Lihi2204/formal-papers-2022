module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09802.Attractor

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Goh–Takeuchi Lyapunov Function and Takeuchi's GASS Theorem

Formalizes Theorem 5 (Takeuchi, Theorem 3.2.1) and its subcommunity restriction Corollary 6 in
Section 2 of `arXiv:2209.09802v6` via the Goh–Takeuchi logarithmic Lyapunov function and
generalized $L^1 + L^\infty$-derivative Barbalat convergence.

## Main declarations

- `gassOf`, `gassOf_isLCPSolution`, `gassOf_mem_nonnegCone`, `lvField_gassOf`,
  `gassOf_rate_nonpos`, `gassOf_unique_lcp`, `gassOf_eq_of_pos_solve`: unique $LCP(-A, -b)$
  stationary point $u^*$ and its equilibrium/complementarity properties.
- `gohTakeuchiLyapunov`, `gohTakeuchiLyapunov_nonneg`, `gohTakeuchiLyapunov_deriv_le`,
  `tendsto_lvSol_gassOf`, `gassOf_lyapunovStable`, `takeuchi_thm_3_2_1`: Goh–Takeuchi Lyapunov
  function, global attractivity on $C_+^{J(u^*)}$, Lyapunov stability, and Takeuchi Theorem 3.2.1.
- `subvector_gassOf_eq`, `orderedSubvector_gassOf_eq`: restriction of $u^*$ to any subcommunity
  $J \supseteq J(u^*)$.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  - Section 2, Theorem 5 (Takeuchi Theorem 3.2.1).
  - Section 2, Corollary 6: restriction of $u^*$ to $J \supseteq J(u^*)$.
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### 2. Goh–Takeuchi Lyapunov Function and Takeuchi GASS Theorem -/

section GohTakeuchiAndTakeuchi

variable {ι : Type*} [Fintype ι]

/-- The globally asymptotically stable stationary point (GASS) $u^* \in \overline{C}_+$ defined as
the unique solution of $LCP(-A, -b)$ when `A` is Volterra–Lyapunov stable. -/
noncomputable def gassOf [DecidableEq ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (hA : A.IsVolterraLyapunovStable) : ι → ℝ :=
  (appendixC_vlStable_existsUnique_lcp hA b).choose

lemma gassOf_isLCPSolution [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    Complementarity.IsLCPSolution (-A) (-b) (gassOf A b hA) :=
  (appendixC_vlStable_existsUnique_lcp hA b).choose_spec.1

lemma gassOf_mem_nonnegCone [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    gassOf A b hA ∈ nonnegCone ι :=
  (appendixC_lcp_eq_lvField_zero (gassOf_isLCPSolution hA b)).1

lemma lvField_gassOf [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    lvField A b (gassOf A b hA) = 0 :=
  (appendixC_lcp_eq_lvField_zero (gassOf_isLCPSolution hA b)).2.1

lemma gassOf_rate_nonpos [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) (i : ι) :
    b i + (A *ᵥ gassOf A b hA) i ≤ 0 :=
  (appendixC_lcp_eq_lvField_zero (gassOf_isLCPSolution hA b)).2.2 i

lemma gassOf_rate_eq_zero_of_pos [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {i : ι} (hi : 0 < gassOf A b hA i) :
    b i + (A *ᵥ gassOf A b hA) i = 0 := by
  have hzero := congrFun (lvField_gassOf hA b) i
  rw [lvField_apply, Pi.zero_apply] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hi.ne'

lemma gassOf_unique_lcp [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {u : ι → ℝ}
    (hu : Complementarity.IsLCPSolution (-A) (-b) u) :
    u = gassOf A b hA :=
  (appendixC_vlStable_existsUnique_lcp hA b).choose_spec.2 u hu

lemma gassOf_eq_of_pos_solve [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {u : ι → ℝ} (hu : u ∈ nonnegCone ι)
    (hsol : A *ᵥ u = -b) :
    gassOf A b hA = u := by
  refine (gassOf_unique_lcp hA b ?_).symm
  rw [Complementarity.isLCPSolution_iff]
  refine ⟨hu, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [Matrix.neg_mulVec, hsol]
  · simp [Matrix.neg_mulVec, hsol]

lemma lvSol_gassOf [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lvSol A b hA (gassOf A b hA) (gassOf_mem_nonnegCone hA b) t = gassOf A b hA := by
  have heq := lvSol_eq_of_hasDerivWithinAt (A := A) (b := b) hA (gassOf_mem_nonnegCone hA b)
    (δ := fun _ ↦ gassOf A b hA) rfl fun s _ ↦ by
      rw [lvField_gassOf hA b]
      exact (hasDerivAt_const s (gassOf A b hA)).hasDerivWithinAt
  exact (heq ht).symm

/-- The Goh–Takeuchi Lyapunov function
`V(u) = \sum_i h_i (u_i - u^*_i - u^*_i \log(u_i / u^*_i))` on coordinates with `u^*_i > 0`,
and `h_i u_i` on coordinates with `u^*_i ≤ 0`. -/
noncomputable def gohTakeuchiLyapunov (h ustar u : ι → ℝ) : ℝ :=
  ∑ i : ι, h i *
    if 0 < ustar i then (u i - ustar i - ustar i * Real.log (u i / ustar i)) else u i

lemma gohTakeuchiLyapunov_def (h ustar u : ι → ℝ) :
    gohTakeuchiLyapunov h ustar u =
      ∑ i : ι, h i *
        if 0 < ustar i then (u i - ustar i - ustar i * Real.log (u i / ustar i)) else u i := by
  rfl

@[simp]
lemma gohTakeuchiLyapunov_self {h ustar : ι → ℝ} (hustar : ustar ∈ nonnegCone ι) :
    gohTakeuchiLyapunov h ustar ustar = 0 := by
  classical
  rw [gohTakeuchiLyapunov_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · rw [div_self hi.ne', Real.log_one]; ring
  · have h0 : ustar i = 0 := le_antisymm (not_lt.mp hi) (hustar i)
    simp [h0]

lemma gohTakeuchiLyapunov_nonneg {h ustar u : ι → ℝ} (hh : ∀ i, 0 ≤ h i)
    (hu : u ∈ posConeOn (supportFinset ustar : Set ι)) :
    0 ≤ gohTakeuchiLyapunov h ustar u := by
  classical
  rw [gohTakeuchiLyapunov_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i) ?_
  split_ifs with hi
  · have hui : 0 < u i := hu.2 i (by simpa [mem_supportFinset_iff] using hi)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hui hi)
    have hmul := mul_le_mul_of_nonneg_left hlog hi.le
    rw [mul_sub, mul_div_cancel₀ _ hi.ne', mul_one] at hmul
    linarith
  · exact hu.1 i

private lemma gohTakeuchiLyapunov_pos_of_ne {h ustar u : ι → ℝ} (hh : ∀ i, 0 < h i)
    (hustar : ustar ∈ nonnegCone ι) (hu : u ∈ posConeOn (supportFinset ustar : Set ι))
    (hne : u ≠ ustar) :
    0 < gohTakeuchiLyapunov h ustar u := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  rw [gohTakeuchiLyapunov_def]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hh i).le ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · split_ifs with hi
    · have hui : 0 < u i := hu.2 i (by simpa [mem_supportFinset_iff] using hi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hui hi)
      have hmul := mul_le_mul_of_nonneg_left hlog hi.le
      rw [mul_sub, mul_div_cancel₀ _ hi.ne', mul_one] at hmul
      linarith
    · exact hu.1 i
  · refine mul_pos (hh i₀) ?_
    split_ifs with hi
    · have hui : 0 < u i₀ := hu.2 i₀ (by simpa [mem_supportFinset_iff] using hi)
      have hdiv_ne : u i₀ / ustar i₀ ≠ 1 := by
        intro h1; exact hi₀ ((div_eq_one_iff_eq hi.ne').mp h1)
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hui hi) hdiv_ne
      have hmul := mul_lt_mul_of_pos_left hlog hi
      rw [mul_sub, mul_div_cancel₀ _ hi.ne', mul_one] at hmul
      linarith
    · have hu0 : ustar i₀ = 0 := le_antisymm (not_lt.mp hi) (hustar i₀)
      exact lt_of_le_of_ne (hu.1 i₀) (by rw [hu0] at hi₀; exact hi₀.symm)

/-- Derivative identity and quadratic dissipation upper bound for the Goh–Takeuchi Lyapunov
function along trajectories starting in `posConeOn (supportFinset (gassOf A b hA))`. -/
theorem gohTakeuchiLyapunov_deriv_le [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) {μ : ℝ}
    (hcoerc : ∀ x : ι → ℝ,
      μ * ∑ i : ι, (x i) ^ 2 ≤ x ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ x))
    {u₀ : ι → ℝ} (hu₀ : u₀ ∈ posConeOn (supportFinset (gassOf A b hA) : Set ι))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt
      (fun s ↦ gohTakeuchiLyapunov h (gassOf A b hA) (lvSol A b hA u₀ hu₀.1 s))
      (∑ i : ι, h i * ((lvSol A b hA u₀ hu₀.1 t i - gassOf A b hA i) *
        (b i + (A *ᵥ lvSol A b hA u₀ hu₀.1 t) i))) t ∧
    ∑ i : ι, h i * ((lvSol A b hA u₀ hu₀.1 t i - gassOf A b hA i) *
        (b i + (A *ᵥ lvSol A b hA u₀ hu₀.1 t) i)) ≤
      -(μ / 2) * ∑ i : ι, (lvSol A b hA u₀ hu₀.1 t i - gassOf A b hA i) ^ 2 := by
  classical
  let ustar := gassOf A b hA
  let u := lvSol A b hA u₀ hu₀.1
  have hu_pos_t : u t ∈ posConeOn (supportFinset ustar : Set ι) := by
    have hinv := lv_mem_posConeOn_iff (convex_Ici 0)
      (fun s hs ↦ (lvSol_hasDerivAt (b := b) hA hu₀.1 hs).hasDerivWithinAt)
      (le_rfl : (0 : ℝ) ∈ Ici 0) ht (supportFinset ustar : Set ι)
    rw [lvSol_zero] at hinv
    exact hinv.mpr hu₀
  have hderiv :
      HasDerivAt (fun s ↦ gohTakeuchiLyapunov h ustar (u s))
        (∑ i : ι, h i * ((u t i - ustar i) * (b i + (A *ᵥ u t) i))) t := by
    simp_rw [gohTakeuchiLyapunov_def]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hui : HasDerivAt (fun s ↦ u s i) (lvField A b (u t) i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (lvSol_hasDerivAt hA hu₀.1 ht)
    split_ifs with hi
    · have hut_pos : 0 < u t i := hu_pos_t.2 i (by simpa [mem_supportFinset_iff] using hi)
      have hdiv_ne : u t i / ustar i ≠ 0 := div_ne_zero hut_pos.ne' hi.ne'
      have hterm := ((hui.sub_const (ustar i)).sub
        (((hui.div_const (ustar i)).log hdiv_ne).const_mul (ustar i))).const_mul (h i)
      refine hterm.congr_deriv ?_
      rw [lvField_apply]
      field_simp [hut_pos.ne', hi.ne']
    · have hu0 : ustar i = 0 := le_antisymm (not_lt.mp hi) (gassOf_mem_nonnegCone hA b i)
      refine (hui.const_mul (h i)).congr_deriv ?_
      rw [lvField_apply, hu0, sub_zero]
  refine ⟨hderiv, ?_⟩
  let z : ι → ℝ := fun i ↦ u t i - ustar i
  have hsplit :
      ∑ i : ι, h i * (z i * (b i + (A *ᵥ u t) i)) =
        (∑ i : ι, h i * z i * (b i + (A *ᵥ ustar) i)) +
          ∑ i : ι, h i * z i * (A *ᵥ z) i := by
    have hz_mv : ∀ i, b i + (A *ᵥ u t) i = (b i + (A *ᵥ ustar) i) + (A *ᵥ z) i := fun i ↦ by
      have hz_eq : z = u t - ustar := rfl
      rw [hz_eq, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    simp_rw [hz_mv, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hstat_nonpos : ∑ i : ι, h i * z i * (b i + (A *ᵥ ustar) i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    by_cases hi : 0 < ustar i
    · rw [gassOf_rate_eq_zero_of_pos hA b hi, mul_zero]
    · have hu0 : ustar i = 0 := le_antisymm (not_lt.mp hi) (gassOf_mem_nonnegCone hA b i)
      have hz_nn : 0 ≤ z i := by dsimp [z]; rw [hu0, sub_zero]; exact hu_pos_t.1 i
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hh i) hz_nn) (gassOf_rate_nonpos hA b i)
  have hquad :
      z ⬝ᵥ ((-(diagonal h * A + Aᵀ * diagonal h)) *ᵥ z) =
        -2 * ∑ i : ι, h i * z i * (A *ᵥ z) i := by
    have htr : (diagonal h * A)ᵀ = Aᵀ * diagonal h := by rw [transpose_mul, diagonal_transpose]
    have hsym : z ⬝ᵥ ((Aᵀ * diagonal h) *ᵥ z) = z ⬝ᵥ ((diagonal h * A) *ᵥ z) := by
      rw [← htr, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [neg_mulVec, add_mulVec, dotProduct_neg, dotProduct_add, hsym, ← Matrix.mulVec_mulVec,
      dotProduct]
    simp only [Matrix.mulVec_diagonal]
    have hcomm : ∑ i : ι, z i * (h i * (A *ᵥ z) i) = ∑ i : ι, h i * z i * (A *ᵥ z) i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm]
    ring
  have hco := hcoerc z
  rw [hquad] at hco
  have hquad_le : ∑ i : ι, h i * z i * (A *ᵥ z) i ≤ -(μ / 2) * ∑ i : ι, (z i) ^ 2 := by
    linarith
  change ∑ i : ι, h i * (z i * (b i + (A *ᵥ u t) i)) ≤ -(μ / 2) * ∑ i : ι, (z i) ^ 2
  rw [hsplit]
  linarith

/-- Global attractivity of `gassOf A b hA` on `posConeOn (supportFinset (gassOf A b hA))` via
the Goh–Takeuchi Lyapunov function and the $L^1 + L^\infty$ Barbalat lemma (Takeuchi Theorem
3.2.1). -/
theorem tendsto_lvSol_gassOf [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ)
    {u₀ : ι → ℝ} (hu₀ : u₀ ∈ posConeOn (supportFinset (gassOf A b hA) : Set ι)) :
    Tendsto (lvSol A b hA u₀ hu₀.1) atTop (𝓝 (gassOf A b hA)) := by
  let ustar := gassOf A b hA
  let u := lvSol A b hA u₀ hu₀.1
  obtain ⟨h, hh, hP⟩ := Matrix.isVolterraLyapunovStable_iff.mp hA
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_dotProduct_mulVec_ge_sum_sq hP
  let V : ℝ → ℝ := fun t ↦ gohTakeuchiLyapunov h ustar (u t)
  let V' : ℝ → ℝ := fun t ↦ ∑ i : ι, h i * ((u t i - ustar i) * (b i + (A *ᵥ u t) i))
  let W : ℝ → ℝ := fun t ↦ ∑ i : ι, (u t i - ustar i) ^ 2
  let W' : ℝ → ℝ := fun t ↦ ∑ i : ι, 2 * (u t i - ustar i) * lvField A b (u t) i
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t ∧ V' t ≤ -(μ / 2) * W t := fun t ht ↦
    gohTakeuchiLyapunov_deriv_le hA (fun i ↦ (hh i).le) hcoerc hu₀ ht
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦ by
    have hinv := lv_mem_posConeOn_iff (convex_Ici 0)
      (fun s hs ↦ (lvSol_hasDerivAt (b := b) hA hu₀.1 hs).hasDerivWithinAt)
      (le_rfl : (0 : ℝ) ∈ Ici 0) ht (supportFinset ustar : Set ι)
    rw [lvSol_zero] at hinv
    exact gohTakeuchiLyapunov_nonneg (fun i ↦ (hh i).le) (hinv.mpr hu₀)
  have hsum_at : ∀ {f : ι → ℝ → ℝ} {t : ℝ},
      (∀ i, ContinuousAt (f i) t) → ContinuousAt (fun s ↦ ∑ i : ι, f i s) t := by
    classical
    intro f t hf
    suffices ∀ S : Finset ι, ContinuousAt (fun s ↦ ∑ i ∈ S, f i s) t from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a).add ih
  have hV'_cont : ContinuousOn V' (Ici 0) := fun t ht ↦ by
    refine ContinuousAt.continuousWithinAt (hsum_at fun i ↦ ?_)
    have hu_at : ContinuousAt u t := (lvSol_hasDerivAt hA hu₀.1 ht).continuousAt
    have hui : ContinuousAt (fun s ↦ u s i) t := (continuous_apply i).continuousAt.comp hu_at
    have hAi : ContinuousAt (fun s ↦ (A *ᵥ u s) i) t :=
      ((continuous_apply i).comp A.mulVecLin.toContinuousLinearMap.continuous).continuousAt.comp
        hu_at
    exact continuousAt_const.mul ((hui.sub continuousAt_const).mul (continuousAt_const.add hAi))
  have hW_cont : ContinuousOn W (Ici 0) := fun t ht ↦ by
    refine ContinuousAt.continuousWithinAt (hsum_at fun i ↦ ?_)
    have hui : ContinuousAt (fun s ↦ u s i) t :=
      (continuous_apply i).continuousAt.comp (lvSol_hasDerivAt hA hu₀.1 ht).continuousAt
    exact (hui.sub continuousAt_const).pow 2
  have hW_int : IntegrableOn W (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded ((2 / μ) * V 0) 0
      (fun T ↦ ?_) tendsto_id (eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
    · rcases le_total T 0 with hT0 | hT0
      · dsimp only [id]; rw [Ioc_eq_empty (not_lt.mpr hT0)]; exact integrableOn_empty
      · exact ((hW_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hV'_int : IntervalIntegrable V' volume 0 T :=
        (hV'_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
      have hW_int_T : IntervalIntegrable W volume 0 T :=
        (hW_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
      have hftc : ∫ t in (0 : ℝ)..T, V' t = V T - V 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ (hV_deriv t (by rw [uIcc_of_le hT] at ht; exact ht.1)).1) hV'_int
      have hmono : ∫ t in (0 : ℝ)..T, ‖W t‖ ≤ ∫ t in (0 : ℝ)..T, (2 / μ) * (-V' t) := by
        refine intervalIntegral.integral_mono_on hT hW_int_T.norm (hV'_int.neg.const_mul _)
          fun t ht ↦ ?_
        have hWt_nn : 0 ≤ W t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        rw [Real.norm_of_nonneg hWt_nn]
        have hle := (hV_deriv t ht.1).2
        have hmu : (0 : ℝ) < μ := hμ
        calc W t = (2 / μ) * ((μ / 2) * W t) := by field_simp [hmu.ne']
          _ ≤ (2 / μ) * (-V' t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hint_eq : ∫ t in (0 : ℝ)..T, (2 / μ) * (-V' t) = (2 / μ) * (V 0 - V T) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hftc]; ring
      have hVT_nn : 0 ≤ V T := hV_nn T hT
      calc ∫ t in (0 : ℝ)..T, ‖W t‖ ≤ (2 / μ) * (V 0 - V T) := hmono.trans_eq hint_eq
        _ ≤ (2 / μ) * V 0 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hW_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt W (0 + W' t) t := fun t ht ↦ by
    rw [zero_add]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hui : HasDerivAt (fun s ↦ u s i) (lvField A b (u t) i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (lvSol_hasDerivAt hA hu₀.1 ht)
    have hsq := (hui.sub_const (ustar i)).pow 2
    refine hsq.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hW'_cont : ContinuousOn W' (Ici 0) := fun t ht ↦ by
    refine ContinuousAt.continuousWithinAt (hsum_at fun i ↦ ?_)
    have hu_at : ContinuousAt u t := (lvSol_hasDerivAt hA hu₀.1 ht).continuousAt
    have h1 : ContinuousAt (fun s ↦ u s i - ustar i) t :=
      ((continuous_apply i).continuousAt.comp hu_at).sub continuousAt_const
    have h2 : ContinuousAt (fun s ↦ lvField A b (u s) i) t :=
      ((continuous_apply i).comp (contDiff_lvField A b).continuous).continuousAt.comp hu_at
    exact (continuousAt_const.mul h1).mul h2
  obtain ⟨R, hR⟩ := lvSol_bounded hA b hu₀.1
  let K_A : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  let M_field : ℝ := max R 0 * (‖b‖ + ‖K_A‖ * max R 0)
  let M : ℝ := (Fintype.card ι : ℝ) * (2 * (max R 0 + ‖ustar‖) * M_field)
  have hW'_bd : ∀ t ≥ (0 : ℝ), ‖W' t‖ ≤ M := fun t ht ↦ by
    have huR : ‖u t‖ ≤ max R 0 := (hR t ht).trans (le_max_left R 0)
    have hF_bd : ∀ i, |lvField A b (u t) i| ≤ M_field := fun i ↦ by
      rw [lvField_apply, abs_mul]
      have hui : |u t i| ≤ max R 0 := (norm_le_pi_norm (u t) i).trans huR
      have hbi : |b i| ≤ ‖b‖ := norm_le_pi_norm b i
      have hAi : |(A *ᵥ u t) i| ≤ ‖K_A‖ * max R 0 :=
        (norm_le_pi_norm (A *ᵥ u t) i).trans
          ((K_A.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_left huR (norm_nonneg _)))
      refine mul_le_mul hui ((abs_add_le _ _).trans (add_le_add hbi hAi)) (abs_nonneg _)
        (le_max_right R 0)
    rw [Real.norm_eq_abs]
    calc |W' t| ≤ ∑ i : ι, |2 * (u t i - ustar i) * lvField A b (u t) i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, 2 * (max R 0 + ‖ustar‖) * M_field := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hsub_le : |u t i - ustar i| ≤ max R 0 + ‖ustar‖ :=
            (abs_sub _ _).trans (add_le_add ((norm_le_pi_norm (u t) i).trans huR)
              (norm_le_pi_norm ustar i))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsub_le two_pos.le) (hF_bd i)
            (abs_nonneg _) (by positivity)
      _ = M := by simp [M]
  have hW_zero : Tendsto W atTop (𝓝 0) :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound hW_int hW_deriv
      integrableOn_zero (hW'_cont.aestronglyMeasurable measurableSet_Ici) hW'_bd).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hW_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hWt : W t < ε ^ 2 := by
    have hlt := hT t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hlt
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro i
  have hsq : (u t i - ustar i) ^ 2 < ε ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (u t j - ustar j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_lt hWt
  change |u t i - ustar i| < ε
  rw [abs_lt]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Lyapunov stability of `gassOf A b hA` on `posConeOn (supportFinset (gassOf A b hA))`. -/
theorem gassOf_lyapunovStable [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (u₀ : ι → ℝ) (hu₀ : u₀ ∈ posConeOn (supportFinset (gassOf A b hA) : Set ι)),
        ‖u₀ - gassOf A b hA‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖lvSol A b hA u₀ hu₀.1 t - gassOf A b hA‖ < ε := by
  classical
  intro ε hε
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
  · refine ⟨1, one_pos, fun u₀ hu₀ _ t _ ↦ ?_⟩
    have heq : lvSol A b hA u₀ hu₀.1 t = gassOf A b hA := Subsingleton.elim _ _
    simpa [heq] using hε
  · have : Nonempty ι := ⟨i₀⟩
    let ustar := gassOf A b hA
    obtain ⟨h, hh, hP⟩ := Matrix.isVolterraLyapunovStable_iff.mp hA
    obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_dotProduct_mulVec_ge_sum_sq hP
    let J := supportFinset ustar
    let r₀ : ℝ := if hJ : J.Nonempty then (Finset.inf' J hJ ustar) / 2 else 1
    have hr₀_pos : 0 < r₀ := by
      dsimp [r₀]
      split_ifs with hJ
      · exact half_pos ((Finset.lt_inf'_iff hJ).mpr fun i hi ↦
          mem_supportFinset_iff.mp hi)
      · exact one_pos
    have hr₀_le : ∀ i ∈ J, 2 * r₀ ≤ ustar i := fun i hi ↦ by
      have hJ : J.Nonempty := ⟨i, hi⟩
      have hr₀_eq : r₀ = (Finset.inf' J hJ ustar) / 2 := dite_eq_left_of_eq_true (eq_true hJ)
      rw [hr₀_eq]
      linarith [Finset.inf'_le ustar hi]
    have hball_pos : ∀ v ∈ Metric.ball ustar (2 * r₀), ∀ i ∈ J, 0 < v i := fun v hv i hi ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hsub : -(2 * r₀) < v i - ustar i :=
        (abs_lt.mp ((norm_le_pi_norm (v - ustar) i).trans_lt hv)).1
      linarith [hr₀_le i hi]
    have hV_cont : ContinuousOn (gohTakeuchiLyapunov h ustar) (Metric.ball ustar (2 * r₀)) := by
      intro v hv
      refine ContinuousAt.continuousWithinAt ?_
      change ContinuousAt (fun w ↦ gohTakeuchiLyapunov h ustar w) v
      simp_rw [gohTakeuchiLyapunov_def]
      suffices ∀ S : Finset ι, ContinuousAt
          (fun w ↦ ∑ i ∈ S, h i *
            if 0 < ustar i then w i - ustar i - ustar i * Real.log (w i / ustar i) else w i) v from
        this Finset.univ
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | @insert i S hiS ih =>
          simp_rw [Finset.sum_insert hiS]
          refine (continuousAt_const.mul ?_).add ih
          split_ifs with hi
          · have hvi : 0 < v i := hball_pos v hv i (mem_supportFinset_iff.mpr hi)
            have hcont_i : ContinuousAt (fun w : ι → ℝ ↦ w i) v := (continuous_apply i).continuousAt
            exact (hcont_i.sub continuousAt_const).sub
              (continuousAt_const.mul ((hcont_i.div_const (ustar i)).log
                (div_ne_zero hvi.ne' hi.ne')))
          · exact (continuous_apply i).continuousAt
    let r : ℝ := min (ε / 2) r₀
    have hr_pos : 0 < r := lt_min (half_pos hε) hr₀_pos
    have hr_lt_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hr_lt_2r₀ : r < 2 * r₀ := (min_le_right _ _).trans_lt (lt_two_mul_self hr₀_pos)
    let S : Set (ι → ℝ) := nonnegCone ι ∩ Metric.sphere ustar r
    have hS_comp : IsCompact S := (isCompact_sphere ustar r).inter_left (isClosed_nonnegCone ι)
    have hS_ne : S.Nonempty := by
      refine ⟨ustar + fun _ ↦ r, fun i ↦ add_nonneg (gassOf_mem_nonnegCone hA b i) hr_pos.le, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hr_pos]
    have hS_ball : S ⊆ Metric.ball ustar (2 * r₀) := fun v hv ↦ by
      rw [Metric.mem_ball, dist_eq_norm, mem_sphere_iff_norm.mp hv.2]
      exact hr_lt_2r₀
    obtain ⟨v_min, hv_min_S, hv_min⟩ := hS_comp.exists_isMinOn hS_ne (hV_cont.mono hS_ball)
    let α : ℝ := gohTakeuchiLyapunov h ustar v_min
    have hv_min_pos : v_min ∈ posConeOn (supportFinset ustar : Set ι) :=
      ⟨hv_min_S.1, fun i hi ↦ hball_pos v_min (hS_ball hv_min_S) i hi⟩
    have hv_min_ne : v_min ≠ ustar := fun heq ↦ by
      have hnorm : ‖v_min - ustar‖ = r := mem_sphere_iff_norm.mp hv_min_S.2
      rw [heq, sub_self, norm_zero] at hnorm
      linarith
    have hα_pos : 0 < α :=
      gohTakeuchiLyapunov_pos_of_ne hh (gassOf_mem_nonnegCone hA b) hv_min_pos hv_min_ne
    have hV_at : ContinuousAt (gohTakeuchiLyapunov h ustar) ustar :=
      hV_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    obtain ⟨δ₁, hδ₁, hV_close⟩ := Metric.continuousAt_iff.mp hV_at α hα_pos
    refine ⟨min δ₁ r, lt_min hδ₁ hr_pos, fun u₀ hu₀ hu₀_lt t ht ↦ ?_⟩
    by_contra hnot
    have hr_le : r ≤ ‖lvSol A b hA u₀ hu₀.1 t - ustar‖ := not_lt.mp (by
      intro hlt; exact hnot (hlt.trans hr_lt_ε))
    let g : ℝ → ℝ := fun s ↦ ‖lvSol A b hA u₀ hu₀.1 s - ustar‖
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      refine (ContinuousOn.sub (fun s hs ↦ ?_) continuousOn_const).norm
      exact (lvSol_hasDerivAt hA hu₀.1 hs.1).continuousAt.continuousWithinAt
    have hg0 : g 0 ≤ r := by
      dsimp [g]; rw [lvSol_zero]; exact (hu₀_lt.trans_le (min_le_right _ _)).le
    obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc ht hg_cont ⟨hg0, hr_le⟩
    have ht₁_S : lvSol A b hA u₀ hu₀.1 t₁ ∈ S :=
      ⟨lvSol_mem_nonnegCone hA hu₀.1 ht₁.1, mem_sphere_iff_norm.mpr ht₁_eq⟩
    have hV_ge : α ≤ gohTakeuchiLyapunov h ustar (lvSol A b hA u₀ hu₀.1 t₁) := hv_min ht₁_S
    have hV_anti : AntitoneOn
        (fun s ↦ gohTakeuchiLyapunov h ustar (lvSol A b hA u₀ hu₀.1 s)) (Icc 0 t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
        (fun s hs ↦ ((gohTakeuchiLyapunov_deriv_le hA (fun i ↦ (hh i).le) hcoerc hu₀
          hs.1).1.continuousAt.continuousWithinAt))
        (fun s hs ↦ (gohTakeuchiLyapunov_deriv_le hA (fun i ↦ (hh i).le) hcoerc hu₀
          (interior_subset hs).1).1.hasDerivWithinAt)
        fun s hs ↦ ?_
      have hle := (gohTakeuchiLyapunov_deriv_le hA (fun i ↦ (hh i).le) hcoerc hu₀
        (interior_subset hs).1).2
      have hsum_nn : 0 ≤ ∑ i : ι, (lvSol A b hA u₀ hu₀.1 s i - ustar i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum_nn)
    have hV_le : gohTakeuchiLyapunov h ustar (lvSol A b hA u₀ hu₀.1 t₁) ≤
        gohTakeuchiLyapunov h ustar u₀ := by
      simpa only [lvSol_zero] using hV_anti ⟨le_rfl, ht₁.1⟩ ⟨ht₁.1, le_rfl⟩ ht₁.1
    have hV_u₀ : gohTakeuchiLyapunov h ustar u₀ < α := by
      have h1 := hV_close (by rw [dist_eq_norm]; exact hu₀_lt.trans_le (min_le_left _ _))
      rw [gohTakeuchiLyapunov_self (gassOf_mem_nonnegCone hA b), Real.dist_eq, sub_zero] at h1
      exact (abs_lt.mp h1).2
    linarith

/-- **Takeuchi Theorem 3.2.1** (`\label{thm:take}`, L233–235): when `A` is Volterra–Lyapunov
stable, for every `b : ι → ℝ` there exists an equilibrium `ustar ∈ nonnegCone ι` of `\eqref{lv}`
which is the unique solution of `LCP(-A, -b)`, is Lyapunov stable and globally attractive on
`posConeOn (supportFinset ustar)`, is the unique equilibrium globally attractive on `posCone ι`
(and hence on `posConeOn (supportFinset v)`), and satisfies `ustar = ubar` whenever `A *ᵥ ubar = -b`
with `ubar ∈ posCone ι`. -/
theorem takeuchi_thm_3_2_1 [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    ∃ ustar : ι → ℝ,
      ustar ∈ nonnegCone ι ∧
      lvField A b ustar = 0 ∧
      Complementarity.IsLCPSolution (-A) (-b) ustar ∧
      (∀ v : ι → ℝ, Complementarity.IsLCPSolution (-A) (-b) v → v = ustar) ∧
      (∀ ε > 0, ∃ δ > 0,
        ∀ (u₀ : ι → ℝ) (hu₀ : u₀ ∈ posConeOn (supportFinset ustar : Set ι)),
          ‖u₀ - ustar‖ < δ → ∀ t ≥ (0 : ℝ), ‖lvSol A b hA u₀ hu₀.1 t - ustar‖ < ε) ∧
      (∀ (u₀ : ι → ℝ) (hu₀ : u₀ ∈ posConeOn (supportFinset ustar : Set ι)),
        Tendsto (lvSol A b hA u₀ hu₀.1) atTop (𝓝 ustar)) ∧
      (∀ v ∈ nonnegCone ι, lvField A b v = 0 →
        (∀ (u₀ : ι → ℝ) (hu₀ : u₀ ∈ posCone ι),
          Tendsto (lvSol A b hA u₀ (fun i ↦ (hu₀ i).le)) atTop (𝓝 v)) →
        v = ustar) ∧
      (∀ ubar ∈ posCone ι, A *ᵥ ubar = -b → ustar = ubar) := by
  refine ⟨gassOf A b hA, gassOf_mem_nonnegCone hA b, lvField_gassOf hA b,
    gassOf_isLCPSolution hA b, fun _ hv ↦ gassOf_unique_lcp hA b hv,
    gassOf_lyapunovStable hA b, fun u₀ hu₀ ↦ tendsto_lvSol_gassOf hA b hu₀, ?_,
    fun ubar hubar hsol ↦ gassOf_eq_of_pos_solve hA b (fun i ↦ (hubar i).le) hsol⟩
  intro v _ _ hv_attr
  let u₁ : ι → ℝ := fun _ ↦ 1
  have hu₁_pos : u₁ ∈ posCone ι := fun _ ↦ zero_lt_one
  have hu₁_cone : u₁ ∈ posConeOn (supportFinset (gassOf A b hA) : Set ι) :=
    ⟨fun i ↦ (hu₁_pos i).le, fun i _ ↦ hu₁_pos i⟩
  exact tendsto_nhds_unique (hv_attr u₁ hu₁_pos) (tendsto_lvSol_gassOf hA b hu₁_cone)

end GohTakeuchiAndTakeuchi

/-! ### 3. Restriction of GASS to Supersupport Subcommunities -/

section GASSRestriction

variable {ι : Type*} [Fintype ι]

/-- Corollary (L237–239): if `supportFinset (gassOf A b hA) ⊆ J`, then the subvector of
`gassOf A b hA` indexed by `J` is the GASS for `principalSubmatrix A J` and `subvector b J`. -/
theorem subvector_gassOf_eq [DecidableEq ι] {A : Matrix ι ι ℝ} {b : ι → ℝ}
    (hA : A.IsVolterraLyapunovStable) {J : Finset ι}
    (hJ : supportFinset (gassOf A b hA) ⊆ J) :
    subvector (gassOf A b hA) J =
      gassOf (principalSubmatrix A J) (subvector b J)
        (appendixC_vlStable_principalSubmatrix hA J) := by
  let ustar := gassOf A b hA
  have hext : extendByZero J (subvector ustar J) = ustar := by
    ext i
    by_cases hi : i ∈ J
    · simp [hi]
    · rw [extendByZero_apply_of_notMem _ hi]
      have hle : ustar i ≤ 0 := by
        by_contra hpos
        exact hi (hJ (mem_supportFinset_iff.mpr (not_le.mp hpos)))
      exact (le_antisymm hle (gassOf_mem_nonnegCone hA b i)).symm
  have hlcp := gassOf_isLCPSolution hA b
  rw [Complementarity.isLCPSolution_iff] at hlcp
  refine gassOf_unique_lcp (appendixC_vlStable_principalSubmatrix hA J) (subvector b J) ?_
  rw [Complementarity.isLCPSolution_iff]
  have hmv : ∀ i : J, (-(principalSubmatrix A J) *ᵥ subvector ustar J + -(subvector b J)) i =
      (-A *ᵥ ustar + -b) i.1 := fun i ↦ by
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, subvector_apply]
    rw [← mulVec_extendByZero_of_mem A J (subvector ustar J) i.2, hext]
  refine ⟨fun i ↦ hlcp.1 i.1, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hmv i]; exact hlcp.2.1 i.1
  · rw [hmv i]; exact hlcp.2.2 i.1

/-- Ordered-index Corollary (L237–239) on `Fin n`: if `supportFinset (gassOf A b hA) ⊆ J`, then
`orderedSubvector (gassOf A b hA) J` is the GASS for `orderedPrincipalSubmatrix A J` and
`orderedSubvector b J`. -/
theorem orderedSubvector_gassOf_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    (hA : A.IsVolterraLyapunovStable) {J : Finset (Fin n)}
    (hJ : supportFinset (gassOf A b hA) ⊆ J) :
    orderedSubvector (gassOf A b hA) J =
      gassOf (orderedPrincipalSubmatrix A J) (orderedSubvector b J)
        (appendixC_vlStable_orderedPrincipalSubmatrix hA J) := by
  let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
  have he_val : ∀ i : Fin J.card, (e i).1 = J.orderEmbOfFin rfl i := fun _ ↦ rfl
  have hsub := subvector_gassOf_eq hA hJ
  have hlcp := gassOf_isLCPSolution (appendixC_vlStable_principalSubmatrix hA J) (subvector b J)
  rw [← hsub, Complementarity.isLCPSolution_iff] at hlcp
  refine gassOf_unique_lcp (appendixC_vlStable_orderedPrincipalSubmatrix hA J)
    (orderedSubvector b J) ?_
  rw [Complementarity.isLCPSolution_iff]
  have hmv : ∀ i : Fin J.card,
      (-(orderedPrincipalSubmatrix A J) *ᵥ orderedSubvector (gassOf A b hA) J +
          -(orderedSubvector b J)) i =
        (-(principalSubmatrix A J) *ᵥ subvector (gassOf A b hA) J + -(subvector b J)) (e i) := by
    intro i
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, Matrix.mulVec, dotProduct,
      orderedPrincipalSubmatrix_apply, orderedSubvector_apply, principalSubmatrix_apply,
      subvector_apply]
    have hsum :
        ∑ j : Fin J.card, A (J.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) *
            gassOf A b hA (J.orderEmbOfFin rfl j) =
          ∑ j : J, A (e i).1 j.1 * gassOf A b hA j.1 :=
      Equiv.sum_comp e fun j : J ↦ A (e i).1 j.1 * gassOf A b hA j.1
    rw [hsum, he_val i]
  refine ⟨fun i ↦ hlcp.1 (e i), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hmv i]; exact hlcp.2.1 (e i)
  · rw [hmv i]; exact hlcp.2.2 (e i)

end GASSRestriction

end Papers.arxiv_2209_09802
