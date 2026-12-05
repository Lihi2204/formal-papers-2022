module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.BoundednessInvariance

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Global Existence and Forward Uniqueness for the SIHUR Model

Formalizes global existence on $[0, \infty)$ for all initial states in $\mathbb{R}_+^5$ (and in the
feasible region $\Upsilon$) together with forward trajectory uniqueness on $[0, \infty)$ for the
integer-order SIHUR system of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`, Section 3, Subsection `\label{sec103}`).

## Main declarations

- `Papers.«arxiv-2208.07717».exists_isSIHURSolution`,
  `Papers.«arxiv-2208.07717».exists_isSIHURSolution_mem_feasibleRegion`: global existence of
  integer-order SIHUR solutions on $[0, \infty)$ in $\mathbb{R}_+^5$ and in $\Upsilon$.
- `Papers.«arxiv-2208.07717».eqOn_Ici_of_isSIHURSolution`: forward uniqueness of integer-order
  SIHUR trajectories on $[0, \infty)$ from identical nonnegative initial states.

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`), Section `\label{sec101}`
  and Subsection `\label{sec103}`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped NNReal Topology

/-! ### 5. Global Existence and Forward Uniqueness on `[0, ∞)` -/

section GlobalExistenceAndUniqueness

private lemma norm_sihurState_le_of_coord_le {x : SIHURState} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i : Fin 5, |x i| ≤ C) : ‖x‖ ≤ 3 * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_five]
  have hs (i : Fin 5) : x i ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    have hxi := hx i
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hC])
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2; have h3 := hs 3; have h4 := hs 4
  nlinarith

private lemma exists_global_sol_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {L : ℝ≥0} (hV : LipschitzWith L V)
    (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivAt x (V (x t)) t := by
  have hforw : ∀ n : ℕ, ∃ y : ℝ → E,
      ContinuousOn y (Icc 0 ((n : ℝ) + 1)) ∧ y 0 = x₀ ∧
      (∀ t ∈ Icc 0 ((n : ℝ) + 1), HasDerivWithinAt y (V (y t)) (Icc 0 ((n : ℝ) + 1)) t) ∧
      (∀ t ∈ Ioo 0 ((n : ℝ) + 1), HasDerivAt y (V (y t)) t) ∧
      ∀ z : ℝ → E, ContinuousOn z (Icc 0 ((n : ℝ) + 1)) → z 0 = x₀ →
        (∀ t ∈ Ioo 0 ((n : ℝ) + 1), HasDerivAt z (V (z t)) t) →
        EqOn z y (Icc 0 ((n : ℝ) + 1)) := by
    intro n
    obtain ⟨y, hy1, hy2, hy3, hy4, _, hy6⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz
      (v := fun _ ↦ V) (a := 0) (b := (n : ℝ) + 1) (by positivity)
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hV) x₀
    exact ⟨y, hy1, hy2, hy3, hy4, hy6⟩
  choose yf hyf_cont hyf0 hyf_within hyf_deriv hyf_uniq using hforw
  obtain ⟨u, hu_cont, hu0, hu_within, hu_deriv, _, _⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ y ↦ -V y) (a := 0) (b := 1) zero_le_one
      (fun _ ↦ continuousOn_const) (fun _ _ ↦ hV.neg) x₀
  let x_neg : ℝ → E := fun t ↦ u (-t)
  have hx_neg_within : HasDerivWithinAt x_neg (V (x_neg 0)) (Icc (-1) 0) 0 := by
    have hmap : MapsTo (fun r : ℝ ↦ -r) (Icc (-1) 0) (Icc 0 1) := fun r hr ↦
      ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd := (hu_within 0 ⟨le_rfl, zero_le_one⟩).scomp_of_eq 0
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmap neg_zero.symm
    simpa [x_neg, Function.comp_def] using hd
  let x : ℝ → E := fun t ↦ if t < 0 then x_neg t else yf ⌊t⌋₊ t
  have hx_agree : ∀ n : ℕ, EqOn x (yf n) (Icc 0 ((n : ℝ) + 1)) := by
    intro n s hs
    have hs_nneg : ¬ (s < 0) := not_lt.mpr hs.1
    simp only [x, hs_nneg, ↓reduceIte]
    rcases le_total ⌊s⌋₊ n with hle | hle
    · have hle_r : (⌊s⌋₊ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      have hs_k : s ∈ Icc 0 ((⌊s⌋₊ : ℝ) + 1) := ⟨hs.1, (Nat.lt_floor_add_one s).le⟩
      exact (hyf_uniq ⌊s⌋₊ (yf n) ((hyf_cont n).mono (Icc_subset_Icc_right hle_r)) (hyf0 n)
        (fun r hr ↦ hyf_deriv n r ⟨hr.1, hr.2.trans_le hle_r⟩) hs_k).symm
    · have hle_r : (n : ℝ) + 1 ≤ (⌊s⌋₊ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
      exact hyf_uniq n (yf ⌊s⌋₊) ((hyf_cont ⌊s⌋₊).mono (Icc_subset_Icc_right hle_r)) (hyf0 ⌊s⌋₊)
        (fun r hr ↦ hyf_deriv ⌊s⌋₊ r ⟨hr.1, hr.2.trans_le hle_r⟩) hs
  refine ⟨x, ?_, fun t ht ↦ ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Icc 0 (((0 : ℕ) : ℝ) + 1) := ⟨le_rfl, by positivity⟩
    rw [hx_agree 0 h0_mem, hyf0 0]
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have h0_mem : (0 : ℝ) ∈ Icc 0 (((0 : ℕ) : ℝ) + 1) := ⟨le_rfl, by positivity⟩
      have hx0_eq : x 0 = yf 0 0 := hx_agree 0 h0_mem
      have hright : HasDerivWithinAt x (V (x 0)) (Ici 0) 0 := by
        have hsub : HasDerivWithinAt (yf 0) (V (x 0)) (Icc 0 (((0 : ℕ) : ℝ) + 1)) 0 :=
          (hyf_within 0 0 h0_mem).congr_deriv (congrArg V hx0_eq.symm)
        have hcongr : HasDerivWithinAt x (V (x 0)) (Icc 0 (((0 : ℕ) : ℝ) + 1)) 0 :=
          hsub.congr (fun s hs ↦ hx_agree 0 hs) hx0_eq
        exact hcongr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
      have hleft : HasDerivWithinAt x (V (x 0)) (Iic 0) 0 := by
        have hx_neg0 : x 0 = x_neg 0 := by
          rw [hx0_eq, hyf0 0]
          simpa [x_neg] using hu0.symm
        have hcongr : HasDerivWithinAt x (V (x 0)) (Icc (-1) 0) 0 := by
          refine (hx_neg_within.congr_deriv (congrArg V hx_neg0.symm)).congr
            (fun s hs ↦ ?_) hx_neg0
          rcases eq_or_lt_of_le hs.2 with rfl | hs_neg
          · exact hx_neg0
          · simp [x, hs_neg]
        exact hcongr.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0))
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright
    · let n : ℕ := ⌊t⌋₊
      have ht_mem : t ∈ Ioo 0 ((n : ℝ) + 1) := ⟨ht_pos, Nat.lt_floor_add_one t⟩
      have hev : x =ᶠ[𝓝 t] yf n :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2)
          fun s hs ↦ hx_agree n (Ioo_subset_Icc_self hs)
      have hdt := (hyf_deriv n t ht_mem).congr_of_eventuallyEq hev
      exact hdt.congr_deriv (congrArg V (hx_agree n (Ioo_subset_Icc_self ht_mem)).symm)

private noncomputable def clampedSihurField (p : SIHURParams) (c₀ : ℝ) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (P : SIHURState) : SIHURState :=
  let P_tilde : SIHURState := ODE.clampCube hM₀ P
  let phi_tilde : ℝ := p.β * (infected P_tilde + p.q * hospitalized P_tilde + p.m * icu P_tilde) /
    max c₀ (totalPop P)
  mkState
    (p.Λ - phi_tilde * susceptible P_tilde - p.μ * susceptible P)
    (phi_tilde * susceptible P_tilde - p.k₁ * infected P)
    (p.γ₁ * infected P - p.k₂ * hospitalized P)
    (p.γ₂ * infected P + p.τ * hospitalized P - p.k₃ * icu P)
    (p.θ₁ * infected P + p.θ₂ * hospitalized P + p.θ₃ * icu P - p.μ * recovered P)

private lemma clampedSihurField_eq_of_mem (p : SIHURParams) (c₀ : ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    {P : SIHURState} (hP_nn : P ∈ ODE.nonnegOrthant (Fin 5))
    (hc₀ : c₀ ≤ totalPop P) (hM : totalPop P ≤ M₀) :
    clampedSihurField p c₀ hM₀ P = sihurField p P := by
  have hbox : P ∈ ODE.boxCube (Fin 5) 0 M₀ := fun i ↦ by
    refine ⟨hP_nn i, ?_⟩
    have hsum : P i ≤ totalPop P := by
      rw [totalPop_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ hP_nn j) (Finset.mem_univ i)
    exact hsum.trans hM
  have hclamp : ODE.clampCube hM₀ P = P := ODE.clampCube_eq_self hM₀ hbox
  have hmax : max c₀ (totalPop P) = totalPop P := max_eq_right hc₀
  simp only [clampedSihurField, sihurField_def, forceOfInfection_def, hclamp, hmax]

private lemma totalPop_clampedSihurField (p : SIHURParams) (c₀ : ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (P : SIHURState) :
    totalPop (clampedSihurField p c₀ hM₀ P) =
      p.Λ - p.μ * totalPop P - p.δ₁ * infected P - p.δ₂ * hospitalized P - p.δ₃ * icu P := by
  simp only [totalPop_def, clampedSihurField, SIHURParams.k₁_def, SIHURParams.k₂_def,
    SIHURParams.k₃_def, susceptible_mkState, infected_mkState, hospitalized_mkState, icu_mkState,
    recovered_mkState]
  ring

private lemma clampedSihurField_inward {p : SIHURParams} (hp : p.IsBiological)
    {c₀ M₀ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀)
    {y : SIHURState} (hy : y ∈ ODE.nonnegOrthant (Fin 5)) (i : Fin 5) (hyi : y i = 0) :
    0 ≤ clampedSihurField p c₀ hM₀ y i := by
  let y_tilde : SIHURState := ODE.clampCube hM₀ y
  have hy_tilde_nn : ∀ j : Fin 5, 0 ≤ y_tilde j := fun j ↦ (ODE.clampCube_mem_boxCube hM₀ y j).1
  have hD_pos : 0 < max c₀ (totalPop y) := hc₀.trans_le (le_max_left _ _)
  have hφ_nn : 0 ≤ p.β * (infected y_tilde + p.q * hospitalized y_tilde + p.m * icu y_tilde) /
      max c₀ (totalPop y) := by
    rw [infected_def, hospitalized_def, icu_def]
    have hβ := hp.hβ.le; have hq := hp.hq; have hm := hp.hm
    have h1 := hy_tilde_nn 1; have h2 := hy_tilde_nn 2; have h3 := hy_tilde_nn 3
    positivity
  fin_cases i
  · have hy0 : y 0 = 0 := hyi
    have hy_tilde0 : y_tilde 0 = 0 := ODE.clampCube_apply_eq_left_of_le hM₀ hy0.le
    change 0 ≤ p.Λ - _ * susceptible y_tilde - p.μ * y 0
    have hS_tilde0 : susceptible y_tilde = 0 := hy_tilde0
    rw [hS_tilde0, hy0, mul_zero, mul_zero, sub_zero, sub_zero]
    exact hp.hΛ.le
  · have hy1 : y 1 = 0 := hyi
    change 0 ≤ _ * susceptible y_tilde - p.k₁ * y 1
    rw [hy1, mul_zero, sub_zero]
    exact mul_nonneg hφ_nn (hy_tilde_nn 0)
  · have hy2 : y 2 = 0 := hyi
    change 0 ≤ p.γ₁ * y 1 - p.k₂ * y 2
    rw [hy2, mul_zero, sub_zero]
    exact mul_nonneg hp.hγ₁ (hy 1)
  · have hy3 : y 3 = 0 := hyi
    change 0 ≤ p.γ₂ * y 1 + p.τ * y 2 - p.k₃ * y 3
    rw [hy3, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg hp.hγ₂ (hy 1)) (mul_nonneg hp.hτ (hy 2))
  · have hy4 : y 4 = 0 := hyi
    change 0 ≤ p.θ₁ * y 1 + p.θ₂ * y 2 + p.θ₃ * y 3 - p.μ * y 4
    rw [hy4, mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hp.hθ₁ (hy 1)) (mul_nonneg hp.hθ₂ (hy 2)))
      (mul_nonneg hp.hθ₃ (hy 3))

private noncomputable def clampedPhi (p : SIHURParams) (c₀ : ℝ) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) (X : SIHURState) : ℝ :=
  let X_tilde := ODE.clampCube hM₀ X
  p.β * (infected X_tilde + p.q * hospitalized X_tilde + p.m * icu X_tilde) /
    max c₀ (totalPop X)

private lemma clampedPhi_lipschitz {p : SIHURParams} (hp : p.IsBiological)
    {c₀ M₀ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) :
    let Fmax := p.β * (M₀ + p.q * M₀ + p.m * M₀)
    let Lφ := p.β * (1 + p.q + p.m) / c₀ + 5 * Fmax / c₀ ^ 2
    ∀ P Q : SIHURState,
      |clampedPhi p c₀ hM₀ Q| ≤ Fmax / c₀ ∧
      |clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q| ≤ Lφ * ‖P - Q‖ := by
  intro Fmax Lφ P Q
  have hβ := hp.hβ.le; have hq := hp.hq; have hm := hp.hm
  have hFmax : 0 ≤ Fmax := by dsimp only [Fmax]; positivity
  have hc (i : Fin 5) : |P i - Q i| ≤ ‖P - Q‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (P - Q) i
  let P_tilde : SIHURState := ODE.clampCube hM₀ P
  let Q_tilde : SIHURState := ODE.clampCube hM₀ Q
  have hP_tilde_box (i : Fin 5) : 0 ≤ P_tilde i ∧ P_tilde i ≤ M₀ :=
    ODE.clampCube_mem_boxCube hM₀ P i
  have hQ_tilde_box (i : Fin 5) : 0 ≤ Q_tilde i ∧ Q_tilde i ≤ M₀ :=
    ODE.clampCube_mem_boxCube hM₀ Q i
  have hc_tilde (i : Fin 5) : |P_tilde i - Q_tilde i| ≤ ‖P - Q‖ := by
    have h1 : |P_tilde i - Q_tilde i| ≤ ‖P_tilde - Q_tilde‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (P_tilde - Q_tilde) i
    have h2 : ‖P_tilde - Q_tilde‖ ≤ ‖P - Q‖ := by
      simpa using (ODE.lipschitzWith_one_clampCube hM₀).norm_sub_le P Q
    exact h1.trans h2
  let D : SIHURState → ℝ := fun X ↦ max c₀ (totalPop X)
  have hDP : c₀ ≤ D P := le_max_left _ _
  have hDQ : c₀ ≤ D Q := le_max_left _ _
  have hD_lip : |D P - D Q| ≤ 5 * ‖P - Q‖ := by
    have h1 : |D P - D Q| ≤ |totalPop P - totalPop Q| := by
      simpa [D, max_comm] using abs_max_sub_max_le_abs (totalPop P) (totalPop Q) c₀
    have h2 : |totalPop P - totalPop Q| ≤ 5 * ‖P - Q‖ := by
      have heq : totalPop P - totalPop Q =
          (P 0 - Q 0) + (P 1 - Q 1) + (P 2 - Q 2) + (P 3 - Q 3) + (P 4 - Q 4) := by
        simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
          recovered_def]
        ring
      rw [heq]
      have h0 := hc 0; have h1' := hc 1; have h2' := hc 2; have h3 := hc 3; have h4 := hc 4
      calc |(P 0 - Q 0) + (P 1 - Q 1) + (P 2 - Q 2) + (P 3 - Q 3) + (P 4 - Q 4)|
        _ ≤ |(P 0 - Q 0) + (P 1 - Q 1) + (P 2 - Q 2) + (P 3 - Q 3)| + |P 4 - Q 4| := abs_add_le _ _
        _ ≤ |(P 0 - Q 0) + (P 1 - Q 1) + (P 2 - Q 2)| + |P 3 - Q 3| + |P 4 - Q 4| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |(P 0 - Q 0) + (P 1 - Q 1)| + |P 2 - Q 2| + |P 3 - Q 3| + |P 4 - Q 4| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |P 0 - Q 0| + |P 1 - Q 1| + |P 2 - Q 2| + |P 3 - Q 3| + |P 4 - Q 4| := by
            gcongr; exact abs_add_le _ _
        _ ≤ 5 * ‖P - Q‖ := by linarith
    exact h1.trans h2
  let f : SIHURState → ℝ := fun X ↦
    let X_tilde := ODE.clampCube hM₀ X
    p.β * (infected X_tilde + p.q * hospitalized X_tilde + p.m * icu X_tilde)
  have hfQ_nn : 0 ≤ f Q := by
    dsimp only [f]
    rw [infected_def, hospitalized_def, icu_def]
    have := (hQ_tilde_box 1).1; have := (hQ_tilde_box 2).1; have := (hQ_tilde_box 3).1
    positivity
  have hfQ_le : f Q ≤ Fmax := by
    have h1 := (hQ_tilde_box 1).2; have h2 := (hQ_tilde_box 2).2; have h3 := (hQ_tilde_box 3).2
    dsimp only [f, Fmax]
    rw [infected_def, hospitalized_def, icu_def]
    gcongr
  have hf_lip : |f P - f Q| ≤ p.β * (1 + p.q + p.m) * ‖P - Q‖ := by
    have heq : f P - f Q =
      p.β * ((P_tilde 1 - Q_tilde 1) + p.q * (P_tilde 2 - Q_tilde 2) +
        p.m * (P_tilde 3 - Q_tilde 3)) := by
      dsimp only [f, P_tilde, Q_tilde, infected_def, hospitalized_def, icu_def]; ring
    rw [heq, abs_mul, abs_of_nonneg hβ]
    calc p.β * |(P_tilde 1 - Q_tilde 1) + p.q * (P_tilde 2 - Q_tilde 2) +
      p.m * (P_tilde 3 - Q_tilde 3)|
      _ ≤ p.β * (|(P_tilde 1 - Q_tilde 1) + p.q * (P_tilde 2 - Q_tilde 2)| +
        |p.m * (P_tilde 3 - Q_tilde 3)|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ p.β * (|P_tilde 1 - Q_tilde 1| + |p.q * (P_tilde 2 - Q_tilde 2)| +
        |p.m * (P_tilde 3 - Q_tilde 3)|) := by
          gcongr; exact abs_add_le _ _
      _ = p.β * (|P_tilde 1 - Q_tilde 1| + p.q * |P_tilde 2 - Q_tilde 2| +
        p.m * |P_tilde 3 - Q_tilde 3|) := by
          rw [abs_mul, abs_of_nonneg hq, abs_mul, abs_of_nonneg hm]
      _ ≤ p.β * (‖P - Q‖ + p.q * ‖P - Q‖ + p.m * ‖P - Q‖) := by
          have := hc_tilde 1; have := hc_tilde 2; have := hc_tilde 3; gcongr
      _ = p.β * (1 + p.q + p.m) * ‖P - Q‖ := by ring
  have hφQ_eq : clampedPhi p c₀ hM₀ Q = f Q / D Q := rfl
  have hφP_eq : clampedPhi p c₀ hM₀ P = f P / D P := rfl
  refine ⟨?_, ?_⟩
  · rw [hφQ_eq, abs_of_nonneg (div_nonneg hfQ_nn (hc₀.le.trans hDQ))]
    exact div_le_div₀ hFmax hfQ_le hc₀ hDQ
  · have hDP_pos : 0 < D P := hc₀.trans_le hDP
    have hDQ_pos : 0 < D Q := hc₀.trans_le hDQ
    have heq : clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q =
        (f P - f Q) / D P + f Q * (D Q - D P) / (D P * D Q) := by
      rw [hφP_eq, hφQ_eq]
      field_simp [hDP_pos.ne', hDQ_pos.ne']
      ring
    rw [heq]
    have ht1 : |(f P - f Q) / D P| ≤ (p.β * (1 + p.q + p.m) / c₀) * ‖P - Q‖ := by
      rw [abs_div, abs_of_pos hDP_pos]
      calc |f P - f Q| / D P ≤ |f P - f Q| / c₀ :=
            div_le_div_of_nonneg_left (abs_nonneg _) hc₀ hDP
        _ ≤ (p.β * (1 + p.q + p.m) * ‖P - Q‖) / c₀ :=
            div_le_div_of_nonneg_right hf_lip hc₀.le
        _ = (p.β * (1 + p.q + p.m) / c₀) * ‖P - Q‖ := by ring
    have ht2 : |f Q * (D Q - D P) / (D P * D Q)| ≤ (5 * Fmax / c₀ ^ 2) * ‖P - Q‖ := by
      rw [abs_div, abs_mul, abs_of_nonneg hfQ_nn, abs_of_pos (mul_pos hDP_pos hDQ_pos),
        abs_sub_comm]
      calc f Q * |D P - D Q| / (D P * D Q)
        _ ≤ f Q * |D P - D Q| / (c₀ * c₀) :=
            div_le_div_of_nonneg_left (mul_nonneg hfQ_nn (abs_nonneg _)) (mul_pos hc₀ hc₀)
              (mul_le_mul hDP hDQ hc₀.le hDP_pos.le)
        _ ≤ Fmax * (5 * ‖P - Q‖) / (c₀ * c₀) := by
            gcongr
        _ = (5 * Fmax / c₀ ^ 2) * ‖P - Q‖ := by ring
    calc |(f P - f Q) / D P + f Q * (D Q - D P) / (D P * D Q)|
      _ ≤ |(f P - f Q) / D P| + |f Q * (D Q - D P) / (D P * D Q)| := abs_add_le _ _
      _ ≤ (p.β * (1 + p.q + p.m) / c₀) * ‖P - Q‖ + (5 * Fmax / c₀ ^ 2) * ‖P - Q‖ :=
          add_le_add ht1 ht2
      _ = Lφ * ‖P - Q‖ := by dsimp only [Lφ]; ring

private lemma clampedSihurField_lipschitz {p : SIHURParams} (hp : p.IsBiological)
    {c₀ M₀ : ℝ} (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) :
    ∃ L : ℝ≥0, LipschitzWith L (clampedSihurField p c₀ hM₀) := by
  let Fmax : ℝ := p.β * (M₀ + p.q * M₀ + p.m * M₀)
  let Lφ : ℝ := p.β * (1 + p.q + p.m) / c₀ + 5 * Fmax / c₀ ^ 2
  let LN : ℝ := Lφ * M₀ + Fmax / c₀
  let B : ℝ := LN + p.μ + p.k₁ + p.γ₁ + p.k₂ + p.γ₂ + p.τ + p.k₃ + p.θ₁ + p.θ₂ + p.θ₃
  have hμ := hp.hμ.le; have hk₁ := hp.k₁_pos.le; have hγ₁ := hp.hγ₁
  have hk₂ := hp.k₂_pos.le; have hγ₂ := hp.hγ₂; have hτ := hp.hτ
  have hk₃ := hp.k₃_pos.le; have hθ₁ := hp.hθ₁; have hθ₂ := hp.hθ₂; have hθ₃ := hp.hθ₃
  have hB : 0 ≤ B := by
    have := hp.hβ.le; have := hp.hq; have := hp.hm
    dsimp only [B, LN, Lφ, Fmax]; positivity
  let L : ℝ≥0 := ⟨3 * B, by positivity⟩
  have hL_coe : (L : ℝ) = 3 * B := rfl
  refine ⟨L, LipschitzWith.of_dist_le_mul fun P Q ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, hL_coe, mul_assoc]
  have hc (i : Fin 5) : |P i - Q i| ≤ ‖P - Q‖ := by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (P - Q) i
  let P_tilde : SIHURState := ODE.clampCube hM₀ P
  let Q_tilde : SIHURState := ODE.clampCube hM₀ Q
  have hP_tilde_box (i : Fin 5) : 0 ≤ P_tilde i ∧ P_tilde i ≤ M₀ :=
    ODE.clampCube_mem_boxCube hM₀ P i
  have hc_tilde0 : |P_tilde 0 - Q_tilde 0| ≤ ‖P - Q‖ := by
    have h1 : |P_tilde 0 - Q_tilde 0| ≤ ‖P_tilde - Q_tilde‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (P_tilde - Q_tilde) 0
    have h2 : ‖P_tilde - Q_tilde‖ ≤ ‖P - Q‖ := by
      simpa using (ODE.lipschitzWith_one_clampCube hM₀).norm_sub_le P Q
    exact h1.trans h2
  obtain ⟨hφQ_le, hφ_lip⟩ := clampedPhi_lipschitz hp hc₀ hM₀ P Q
  have hN_lip : |clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0| ≤
      LN * ‖P - Q‖ := by
    have hFmax_nn : 0 ≤ Fmax := by
      have := hp.hβ.le; have := hp.hq; have := hp.hm; dsimp only [Fmax]; positivity
    have hLφ_nn : 0 ≤ Lφ := by
      have := hp.hβ.le; have := hp.hq; have := hp.hm; dsimp only [Lφ]; positivity
    have heq : clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0 =
        (clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q) * P_tilde 0 +
          clampedPhi p c₀ hM₀ Q * (P_tilde 0 - Q_tilde 0) := by ring
    rw [heq]
    have hP_tilde0_abs : |P_tilde 0| ≤ M₀ := by
      rw [abs_of_nonneg (hP_tilde_box 0).1]
      exact (hP_tilde_box 0).2
    calc |(clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q) * P_tilde 0 +
          clampedPhi p c₀ hM₀ Q * (P_tilde 0 - Q_tilde 0)|
      _ ≤ |(clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q) * P_tilde 0| +
            |clampedPhi p c₀ hM₀ Q * (P_tilde 0 - Q_tilde 0)| := abs_add_le _ _
      _ = |clampedPhi p c₀ hM₀ P - clampedPhi p c₀ hM₀ Q| * |P_tilde 0| +
            |clampedPhi p c₀ hM₀ Q| * |P_tilde 0 - Q_tilde 0| := by rw [abs_mul, abs_mul]
      _ ≤ (Lφ * ‖P - Q‖) * M₀ + (Fmax / c₀) * ‖P - Q‖ := by gcongr
      _ = LN * ‖P - Q‖ := by dsimp only [LN]; ring
  have hLN_nn : 0 ≤ LN := by
    have := hp.hβ.le; have := hp.hq; have := hp.hm
    dsimp only [LN, Lφ, Fmax]; positivity
  have hB0 : LN + p.μ ≤ B := by
    dsimp only [B]; linarith
  have hB1 : LN + p.k₁ ≤ B := by
    dsimp only [B]; linarith
  have hB2 : p.γ₁ + p.k₂ ≤ B := by
    dsimp only [B]; linarith
  have hB3 : p.γ₂ + p.τ + p.k₃ ≤ B := by
    dsimp only [B]; linarith
  have hB4 : p.θ₁ + p.θ₂ + p.θ₃ + p.μ ≤ B := by
    dsimp only [B]; linarith
  refine norm_sihurState_le_of_coord_le (mul_nonneg hB (norm_nonneg _)) fun i ↦ ?_
  have hnorm := norm_nonneg (P - Q)
  fin_cases i
  · have heq : (clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 0 =
        -(clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0) -
          p.μ * (P 0 - Q 0) := by
      change (p.Λ - clampedPhi p c₀ hM₀ P * P_tilde 0 - p.μ * P 0) -
        (p.Λ - clampedPhi p c₀ hM₀ Q * Q_tilde 0 - p.μ * Q 0) = _
      ring
    change |(clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 0| ≤ B * ‖P - Q‖
    rw [heq]
    calc |-(clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0) -
          p.μ * (P 0 - Q 0)|
      _ ≤ |-(clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0)| +
            |p.μ * (P 0 - Q 0)| := abs_sub _ _
      _ = |clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0| +
            p.μ * |P 0 - Q 0| := by rw [abs_neg, abs_mul, abs_of_nonneg hμ]
      _ ≤ LN * ‖P - Q‖ + p.μ * ‖P - Q‖ := by have := hc 0; gcongr
      _ = (LN + p.μ) * ‖P - Q‖ := by ring
      _ ≤ B * ‖P - Q‖ := mul_le_mul_of_nonneg_right hB0 hnorm
  · have heq : (clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 1 =
        (clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0) -
          p.k₁ * (P 1 - Q 1) := by
      change (clampedPhi p c₀ hM₀ P * P_tilde 0 - p.k₁ * P 1) -
        (clampedPhi p c₀ hM₀ Q * Q_tilde 0 - p.k₁ * Q 1) = _
      ring
    change |(clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 1| ≤ B * ‖P - Q‖
    rw [heq]
    calc |(clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0) -
          p.k₁ * (P 1 - Q 1)|
      _ ≤ |clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0| +
            |p.k₁ * (P 1 - Q 1)| := abs_sub _ _
      _ = |clampedPhi p c₀ hM₀ P * P_tilde 0 - clampedPhi p c₀ hM₀ Q * Q_tilde 0| +
            p.k₁ * |P 1 - Q 1| := by rw [abs_mul, abs_of_nonneg hk₁]
      _ ≤ LN * ‖P - Q‖ + p.k₁ * ‖P - Q‖ := by have := hc 1; gcongr
      _ = (LN + p.k₁) * ‖P - Q‖ := by ring
      _ ≤ B * ‖P - Q‖ := mul_le_mul_of_nonneg_right hB1 hnorm
  · have heq : (clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 2 =
        p.γ₁ * (P 1 - Q 1) - p.k₂ * (P 2 - Q 2) := by
      change (p.γ₁ * P 1 - p.k₂ * P 2) - (p.γ₁ * Q 1 - p.k₂ * Q 2) = _
      ring
    change |(clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 2| ≤ B * ‖P - Q‖
    rw [heq]
    calc |p.γ₁ * (P 1 - Q 1) - p.k₂ * (P 2 - Q 2)|
      _ ≤ |p.γ₁ * (P 1 - Q 1)| + |p.k₂ * (P 2 - Q 2)| := abs_sub _ _
      _ = p.γ₁ * |P 1 - Q 1| + p.k₂ * |P 2 - Q 2| := by
          rw [abs_mul, abs_of_nonneg hγ₁, abs_mul, abs_of_nonneg hk₂]
      _ ≤ p.γ₁ * ‖P - Q‖ + p.k₂ * ‖P - Q‖ := by have := hc 1; have := hc 2; gcongr
      _ = (p.γ₁ + p.k₂) * ‖P - Q‖ := by ring
      _ ≤ B * ‖P - Q‖ := mul_le_mul_of_nonneg_right hB2 hnorm
  · have heq : (clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 3 =
        p.γ₂ * (P 1 - Q 1) + p.τ * (P 2 - Q 2) - p.k₃ * (P 3 - Q 3) := by
      change (p.γ₂ * P 1 + p.τ * P 2 - p.k₃ * P 3) - (p.γ₂ * Q 1 + p.τ * Q 2 - p.k₃ * Q 3) = _
      ring
    change |(clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 3| ≤ B * ‖P - Q‖
    rw [heq]
    calc |p.γ₂ * (P 1 - Q 1) + p.τ * (P 2 - Q 2) - p.k₃ * (P 3 - Q 3)|
      _ ≤ |p.γ₂ * (P 1 - Q 1) + p.τ * (P 2 - Q 2)| + |p.k₃ * (P 3 - Q 3)| := abs_sub _ _
      _ ≤ |p.γ₂ * (P 1 - Q 1)| + |p.τ * (P 2 - Q 2)| + |p.k₃ * (P 3 - Q 3)| := by
          gcongr; exact abs_add_le _ _
      _ = p.γ₂ * |P 1 - Q 1| + p.τ * |P 2 - Q 2| + p.k₃ * |P 3 - Q 3| := by
          rw [abs_mul, abs_of_nonneg hγ₂, abs_mul, abs_of_nonneg hτ, abs_mul, abs_of_nonneg hk₃]
      _ ≤ p.γ₂ * ‖P - Q‖ + p.τ * ‖P - Q‖ + p.k₃ * ‖P - Q‖ := by
          have := hc 1; have := hc 2; have := hc 3; gcongr
      _ = (p.γ₂ + p.τ + p.k₃) * ‖P - Q‖ := by ring
      _ ≤ B * ‖P - Q‖ := mul_le_mul_of_nonneg_right hB3 hnorm
  · have heq : (clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 4 =
        p.θ₁ * (P 1 - Q 1) + p.θ₂ * (P 2 - Q 2) + p.θ₃ * (P 3 - Q 3) - p.μ * (P 4 - Q 4) := by
      change (p.θ₁ * P 1 + p.θ₂ * P 2 + p.θ₃ * P 3 - p.μ * P 4) -
        (p.θ₁ * Q 1 + p.θ₂ * Q 2 + p.θ₃ * Q 3 - p.μ * Q 4) = _
      ring
    change |(clampedSihurField p c₀ hM₀ P - clampedSihurField p c₀ hM₀ Q) 4| ≤ B * ‖P - Q‖
    rw [heq]
    calc |p.θ₁ * (P 1 - Q 1) + p.θ₂ * (P 2 - Q 2) + p.θ₃ * (P 3 - Q 3) - p.μ * (P 4 - Q 4)|
      _ ≤ |p.θ₁ * (P 1 - Q 1) + p.θ₂ * (P 2 - Q 2) + p.θ₃ * (P 3 - Q 3)| +
            |p.μ * (P 4 - Q 4)| := abs_sub _ _
      _ ≤ |p.θ₁ * (P 1 - Q 1) + p.θ₂ * (P 2 - Q 2)| + |p.θ₃ * (P 3 - Q 3)| +
            |p.μ * (P 4 - Q 4)| := by gcongr; exact abs_add_le _ _
      _ ≤ |p.θ₁ * (P 1 - Q 1)| + |p.θ₂ * (P 2 - Q 2)| + |p.θ₃ * (P 3 - Q 3)| +
            |p.μ * (P 4 - Q 4)| := by gcongr; exact abs_add_le _ _
      _ = p.θ₁ * |P 1 - Q 1| + p.θ₂ * |P 2 - Q 2| + p.θ₃ * |P 3 - Q 3| +
            p.μ * |P 4 - Q 4| := by
          rw [abs_mul, abs_of_nonneg hθ₁, abs_mul, abs_of_nonneg hθ₂,
            abs_mul, abs_of_nonneg hθ₃, abs_mul, abs_of_nonneg hμ]
      _ ≤ p.θ₁ * ‖P - Q‖ + p.θ₂ * ‖P - Q‖ + p.θ₃ * ‖P - Q‖ + p.μ * ‖P - Q‖ := by
          have := hc 1; have := hc 2; have := hc 3; have := hc 4; gcongr
      _ = (p.θ₁ + p.θ₂ + p.θ₃ + p.μ) * ‖P - Q‖ := by ring
      _ ≤ B * ‖P - Q‖ := mul_le_mul_of_nonneg_right hB4 hnorm

/-- **Global existence of integer-order SIHUR trajectories on `[0, ∞)`**: under `p.IsBiological`,
for every initial state `P₀ ∈ ODE.nonnegOrthant (Fin 5)` there exists a curve `P : ℝ → SIHURState`
with `P 0 = P₀` and `IsSIHURSolution p P`. -/
theorem exists_isSIHURSolution {p : SIHURParams} (hp : p.IsBiological)
    {P₀ : SIHURState} (hP₀ : P₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ P : ℝ → SIHURState, P 0 = P₀ ∧ IsSIHURSolution p P := by
  by_cases hN₀ : 0 < totalPop P₀
  · let δmax : ℝ := max p.δ₁ (max p.δ₂ p.δ₃)
    have hδmax : 0 ≤ δmax := le_max_of_le_left hp.hδ₁
    let c₀ : ℝ := min (totalPop P₀) (p.Λ / (p.μ + δmax)) / 2
    have hΛ := hp.hΛ; have hμ := hp.hμ
    have hc₀_pos : 0 < c₀ := by positivity
    have hc₀_N : c₀ ≤ totalPop P₀ := (half_le_self (by positivity)).trans (min_le_left _ _)
    have hc₀_div : c₀ ≤ p.Λ / (p.μ + δmax) :=
      (half_le_self (by positivity)).trans (min_le_right _ _)
    let M₀ : ℝ := max (totalPop P₀) (p.Λ / p.μ) + 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hM₀_N : totalPop P₀ ≤ M₀ := (le_max_left _ _).trans (by linarith)
    have hM₀_div : p.Λ / p.μ ≤ M₀ := (le_max_right _ _).trans (by linarith)
    obtain ⟨L, hV_lip⟩ := clampedSihurField_lipschitz hp hc₀_pos hM₀_pos.le
    obtain ⟨P, hP_init, hP_sol⟩ := exists_global_sol_of_lipschitz hV_lip P₀
    have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦
      (hP_sol t ht).continuousAt.continuousWithinAt
    have hP_orth : ∀ t ≥ (0 : ℝ), P t ∈ ODE.nonnegOrthant (Fin 5) := fun T hT ↦ by
      refine ODE.mem_nonnegOrthant_of_inward (hP_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ hP_sol t ht.1.le) (hP_init ▸ hP₀)
        (fun _ _ y z ↦ hV_lip.norm_sub_le y z)
        (fun _ _ y hy i hyi ↦ clampedSihurField_inward hp hc₀_pos hM₀_pos.le hy i hyi)
        T ⟨hT, le_rfl⟩
    have hN_deriv_eq : ∀ t ≥ (0 : ℝ),
        HasDerivAt (fun s ↦ totalPop (P s))
          (p.Λ - p.μ * totalPop (P t) - p.δ₁ * infected (P t) -
            p.δ₂ * hospitalized (P t) - p.δ₃ * icu (P t)) t := fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ totalPop (P s))
          (totalPop (clampedSihurField p c₀ hM₀_pos.le (P t))) t := by
        have h0 := (EuclideanSpace.proj (0 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hP_sol t ht)
        have h1 := (EuclideanSpace.proj (1 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hP_sol t ht)
        have h2 := (EuclideanSpace.proj (2 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hP_sol t ht)
        have h3 := (EuclideanSpace.proj (3 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hP_sol t ht)
        have h4 := (EuclideanSpace.proj (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt t (hP_sol t ht)
        exact (((h0.add h1).add h2).add h3).add h4
      rwa [totalPop_clampedSihurField] at hd
    have htot_cont : ContinuousOn (fun t ↦ totalPop (P t)) (Ici 0) := by
      simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
        recovered_def]
      exact (((continuousOn_coord hP_cont 0).add (continuousOn_coord hP_cont 1)).add
        (continuousOn_coord hP_cont 2)).add (continuousOn_coord hP_cont 3) |>.add
        (continuousOn_coord hP_cont 4)
    have hN_bounds : ∀ t ≥ (0 : ℝ), c₀ ≤ totalPop (P t) ∧ totalPop (P t) ≤ M₀ := by
      intro T hT
      have hN_der : ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ totalPop (P s)) (deriv (fun s ↦ totalPop (P s)) t) t := fun t ht ↦
        (hN_deriv_eq t ht.1.le).deriv ▸ hN_deriv_eq t ht.1.le
      have hlb_ineq : ∀ t ∈ Ioo 0 T,
          p.Λ ≤ deriv (fun s ↦ totalPop (P s)) t + (p.μ + δmax) * totalPop (P t) := fun t ht ↦ by
        rw [(hN_deriv_eq t ht.1.le).deriv]
        have hnn := hP_orth t ht.1.le
        have hI := hnn 1; have hH := hnn 2; have hU := hnn 3
        have htot_ge : infected (P t) + hospitalized (P t) + icu (P t) ≤ totalPop (P t) := by
          rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def, recovered_def]
          have := hnn 0; have := hnn 4
          change (P t).ofLp 1 + (P t).ofLp 2 + (P t).ofLp 3 ≤
            (P t).ofLp 0 + (P t).ofLp 1 + (P t).ofLp 2 + (P t).ofLp 3 + (P t).ofLp 4
          linarith
        have h1 : p.δ₁ * infected (P t) ≤ δmax * infected (P t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hI
        have h2 : p.δ₂ * hospitalized (P t) ≤ δmax * hospitalized (P t) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hH
        have h3 : p.δ₃ * icu (P t) ≤ δmax * icu (P t) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hU
        nlinarith
      have hlb := const_linear_deriv_ge_bound hT (htot_cont.mono Icc_subset_Ici_self)
        hN_der hlb_ineq T ⟨hT, le_rfl⟩
      have hc_pos : 0 < p.μ + δmax := by positivity
      rw [integral_exp_neg_mul_sub hc_pos.ne', hP_init] at hlb
      have hexp1_pos : 0 < Real.exp (-(p.μ + δmax) * T) := Real.exp_pos _
      have hexp1_sub : 0 ≤ 1 - Real.exp (-(p.μ + δmax) * T) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hc₀_low : c₀ ≤ totalPop (P T) := by
        have hmul1 : c₀ * Real.exp (-(p.μ + δmax) * T) ≤
            totalPop P₀ * Real.exp (-(p.μ + δmax) * T) :=
          mul_le_mul_of_nonneg_right hc₀_N hexp1_pos.le
        have hmul2 : c₀ * (1 - Real.exp (-(p.μ + δmax) * T)) ≤
            (p.Λ / (p.μ + δmax)) * (1 - Real.exp (-(p.μ + δmax) * T)) :=
          mul_le_mul_of_nonneg_right hc₀_div hexp1_sub
        have hring : p.Λ * ((1 - Real.exp (-(p.μ + δmax) * T)) / (p.μ + δmax)) =
            (p.Λ / (p.μ + δmax)) * (1 - Real.exp (-(p.μ + δmax) * T)) := by ring
        linarith
      let y : ℝ → ℝ := fun t ↦ -totalPop (P t)
      have hy_der : ∀ t ∈ Ioo 0 T, HasDerivAt y (deriv y t) t := fun t ht ↦
        ((hN_deriv_eq t ht.1.le).neg).deriv ▸ (hN_deriv_eq t ht.1.le).neg
      have hub_ineq : ∀ t ∈ Ioo 0 T, -p.Λ ≤ deriv y t + p.μ * y t := fun t ht ↦ by
        have hd_neg : HasDerivAt y (-(p.Λ - p.μ * totalPop (P t) - p.δ₁ * infected (P t) -
            p.δ₂ * hospitalized (P t) - p.δ₃ * icu (P t))) t :=
          (hN_deriv_eq t ht.1.le).neg
        rw [hd_neg.deriv, infected_def, hospitalized_def, icu_def]
        have hnn := hP_orth t ht.1.le
        have h1 := mul_nonneg hp.hδ₁ (hnn 1)
        have h2 := mul_nonneg hp.hδ₂ (hnn 2)
        have h3 := mul_nonneg hp.hδ₃ (hnn 3)
        dsimp only [y]; linarith
      have hub := const_linear_deriv_ge_bound hT (htot_cont.mono Icc_subset_Ici_self).neg
        hy_der hub_ineq T ⟨hT, le_rfl⟩
      rw [integral_exp_neg_mul_sub hp.hμ.ne'] at hub
      change -totalPop (P 0) * Real.exp (-p.μ * T) +
        -p.Λ * ((1 - Real.exp (-p.μ * T)) / p.μ) ≤ -totalPop (P T) at hub
      rw [hP_init] at hub
      have hexp2_pos : 0 < Real.exp (-p.μ * T) := Real.exp_pos _
      have hexp2_sub : 0 ≤ 1 - Real.exp (-p.μ * T) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      have hM₀_up : totalPop (P T) ≤ M₀ := by
        have hmul1 : totalPop P₀ * Real.exp (-p.μ * T) ≤ M₀ * Real.exp (-p.μ * T) :=
          mul_le_mul_of_nonneg_right hM₀_N hexp2_pos.le
        have hmul2 : (p.Λ / p.μ) * (1 - Real.exp (-p.μ * T)) ≤ M₀ * (1 - Real.exp (-p.μ * T)) :=
          mul_le_mul_of_nonneg_right hM₀_div hexp2_sub
        have hring : -p.Λ * ((1 - Real.exp (-p.μ * T)) / p.μ) =
            -((p.Λ / p.μ) * (1 - Real.exp (-p.μ * T))) := by ring
        linarith
      exact ⟨hc₀_low, hM₀_up⟩
    refine ⟨P, hP_init, fun t ht ↦ ?_⟩
    have hV_eq := clampedSihurField_eq_of_mem p c₀ hM₀_pos.le (hP_orth t ht)
      (hN_bounds t ht).1 (hN_bounds t ht).2
    exact hV_eq ▸ hP_sol t ht
  · have hN₀_eq : totalPop P₀ = 0 := le_antisymm (not_lt.mp hN₀) (totalPop_nonneg hP₀)
    have hP₀_zero : P₀ = 0 := by
      have h0 := hP₀ 0; have h1 := hP₀ 1; have h2 := hP₀ 2; have h3 := hP₀ 3; have h4 := hP₀ 4
      rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
        recovered_def] at hN₀_eq
      ext i
      fin_cases i <;> simp <;> linarith
    let P : ℝ → SIHURState := fun t ↦
      mkState ((p.Λ / p.μ) * (1 - Real.exp (-p.μ * t))) 0 0 0 0
    have hP_init0 : P 0 = P₀ := by
      rw [hP₀_zero]
      ext i
      fin_cases i <;> simp [P]
    refine ⟨P, hP_init0, fun t _ ↦ ?_⟩
    let e0 : SIHURState := mkState 1 0 0 0 0
    have hP_eq : P = fun s ↦ ((p.Λ / p.μ) * (1 - Real.exp (-p.μ * s))) • e0 := by
      funext s; ext i; fin_cases i <;> simp [P, e0]
    have hS_deriv : HasDerivAt (fun s ↦ (p.Λ / p.μ) * (1 - Real.exp (-p.μ * s)))
        (p.Λ * Real.exp (-p.μ * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -p.μ * s) (-p.μ) t := by
        simpa using (hasDerivAt_id t).const_mul (-p.μ)
      have h2 : HasDerivAt (fun s ↦ 1 - Real.exp (-p.μ * s)) (-(Real.exp (-p.μ * t) * (-p.μ))) t :=
        ((Real.hasDerivAt_exp (-p.μ * t)).comp t h1).const_sub 1
      refine (h2.const_mul (p.Λ / p.μ)).congr_deriv ?_
      field_simp [hp.hμ.ne']
    have hfield : (p.Λ * Real.exp (-p.μ * t)) • e0 = sihurField p (P t) := by
      apply sihurState_ext
      · have hφ : forceOfInfection p (P t) = 0 := by simp [P, forceOfInfection_def]
        have hcomp : susceptible (sihurField p (P t)) = p.Λ * Real.exp (-p.μ * t) := by
          rw [susceptible_sihurField, hφ]
          simp only [P, susceptible_mkState, zero_mul, sub_zero]
          field_simp [hp.hμ.ne']
          ring
        have hL : susceptible ((p.Λ * Real.exp (-p.μ * t)) • e0) = p.Λ * Real.exp (-p.μ * t) := by
          simp [susceptible_def, e0]
        exact hL.trans hcomp.symm
      · have hcomp : infected (sihurField p (P t)) = 0 := by
          simp [P, infected_sihurField, forceOfInfection_def]
        have hL : infected ((p.Λ * Real.exp (-p.μ * t)) • e0) = 0 := by
          simp [infected_def, e0]
        exact hL.trans hcomp.symm
      · have hcomp : hospitalized (sihurField p (P t)) = 0 := by
          simp [P, hospitalized_sihurField]
        have hL : hospitalized ((p.Λ * Real.exp (-p.μ * t)) • e0) = 0 := by
          simp [hospitalized_def, e0]
        exact hL.trans hcomp.symm
      · have hcomp : icu (sihurField p (P t)) = 0 := by
          simp [P, icu_sihurField]
        have hL : icu ((p.Λ * Real.exp (-p.μ * t)) • e0) = 0 := by
          simp [icu_def, e0]
        exact hL.trans hcomp.symm
      · have hcomp : recovered (sihurField p (P t)) = 0 := by
          simp [P, recovered_sihurField]
        have hL : recovered ((p.Λ * Real.exp (-p.μ * t)) • e0) = 0 := by
          simp [recovered_def, e0]
        exact hL.trans hcomp.symm
    rw [hP_eq]
    refine (hS_deriv.smul_const e0).congr_deriv ?_
    rw [← hP_eq]
    exact hfield

/-- **Global existence in the feasible region `Υ`**: under `p.IsBiological`, for every
initial state `P₀ ∈ feasibleRegion p` there exists a global integer-order SIHUR solution `P`
with `P 0 = P₀` that remains in `feasibleRegion p` for all `t ≥ 0`. -/
theorem exists_isSIHURSolution_mem_feasibleRegion {p : SIHURParams} (hp : p.IsBiological)
    {P₀ : SIHURState} (hP₀ : P₀ ∈ feasibleRegion p) :
    ∃ P : ℝ → SIHURState, P 0 = P₀ ∧ IsSIHURSolution p P ∧
      ∀ t ≥ (0 : ℝ), P t ∈ feasibleRegion p := by
  obtain ⟨P, hinit, hsol⟩ := exists_isSIHURSolution hp hP₀.1
  exact ⟨P, hinit, hsol, mem_feasibleRegion_of_isSIHURSolution hp hsol (hinit ▸ hP₀)⟩

private lemma eqOn_Icc_of_isSIHURSolution_of_pos {p : SIHURParams} (hp : p.IsBiological)
    {P Q : ℝ → SIHURState} (hP : IsSIHURSolution p P) (hQ : IsSIHURSolution p Q)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) (hN0 : 0 < totalPop (P 0))
    (hinit : P 0 = Q 0) {T : ℝ} (hT : 0 ≤ T) :
    EqOn P Q (Icc 0 T) := by
  have hQ0 : Q 0 ∈ ODE.nonnegOrthant (Fin 5) := hinit ▸ hP0
  have hNQ0 : 0 < totalPop (Q 0) := hinit ▸ hN0
  have hP_all := totalPop_pos_and_mem_nonnegOrthant_of_pos hp hP hP0 hN0
  have hQ_all := totalPop_pos_and_mem_nonnegOrthant_of_pos hp hQ hQ0 hNQ0
  have hP_cont : ContinuousOn P (Icc 0 T) := fun t ht ↦ (hP t ht.1).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn Q (Icc 0 T) := fun t ht ↦ (hQ t ht.1).continuousAt.continuousWithinAt
  have htot_cont {X : ℝ → SIHURState} (hX : ContinuousOn X (Icc 0 T)) :
      ContinuousOn (fun t ↦ totalPop (X t)) (Icc 0 T) := by
    simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def]
    exact (((continuousOn_coord hX 0).add (continuousOn_coord hX 1)).add
      (continuousOn_coord hX 2)).add (continuousOn_coord hX 3) |>.add
      (continuousOn_coord hX 4)
  obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hT⟩⟩ (htot_cont hP_cont)
  obtain ⟨t₂, ht₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hT⟩⟩ (htot_cont hQ_cont)
  let c₀ : ℝ := min (totalPop (P t₁)) (totalPop (Q t₂))
  have hc₀_pos : 0 < c₀ := lt_min (hP_all t₁ ht₁.1).1 (hQ_all t₂ ht₂.1).1
  let M₀ : ℝ := totalPop (P 0) + p.Λ / p.μ + 1
  have hΛ := hp.hΛ; have hμ := hp.hμ
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨L, hV_lip⟩ := clampedSihurField_lipschitz hp hc₀_pos hM₀_pos.le
  have hN_ub {X : ℝ → SIHURState} (hX : IsSIHURSolution p X)
      (hX0 : X 0 ∈ ODE.nonnegOrthant (Fin 5)) (hinitX : totalPop (X 0) = totalPop (P 0))
      (t : ℝ) (ht : 0 ≤ t) : totalPop (X t) ≤ M₀ := by
    have hub := totalPop_le_exp_bound hp hX hX0 t ht
    rw [hinitX] at hub
    have hexp_le : Real.exp (-p.μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsub_le : 1 - Real.exp (-p.μ * t) ≤ 1 := by linarith [Real.exp_pos (-p.μ * t)]
    have h1 : totalPop (P 0) * Real.exp (-p.μ * t) ≤ totalPop (P 0) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le hN0.le
    have h2 : (p.Λ / p.μ) * (1 - Real.exp (-p.μ * t)) ≤ (p.Λ / p.μ) * 1 :=
      mul_le_mul_of_nonneg_left hsub_le (by positivity)
    dsimp only [M₀]; linarith
  have hdiff_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ P s - Q s)
        (clampedSihurField p c₀ hM₀_pos.le (P t) - clampedSihurField p c₀ hM₀_pos.le (Q t)) t := by
    intro t ht
    have ht_cc := Ioo_subset_Icc_self ht
    have hVP : clampedSihurField p c₀ hM₀_pos.le (P t) = sihurField p (P t) :=
      clampedSihurField_eq_of_mem p c₀ hM₀_pos.le (hP_all t ht.1.le).2
        ((min_le_left _ _).trans (hmin₁ ht_cc)) (hN_ub hP hP0 rfl t ht.1.le)
    have hVQ : clampedSihurField p c₀ hM₀_pos.le (Q t) = sihurField p (Q t) :=
      clampedSihurField_eq_of_mem p c₀ hM₀_pos.le (hQ_all t ht.1.le).2
        ((min_le_right _ _).trans (hmin₂ ht_cc))
        (hN_ub hQ hQ0 (congrArg totalPop hinit.symm) t ht.1.le)
    rw [hVP, hVQ]
    exact (hP t ht.1.le).sub (hQ t ht.1.le)
  have hdiff_bound : ∀ t ∈ Ioo 0 T,
      ‖clampedSihurField p c₀ hM₀_pos.le (P t) - clampedSihurField p c₀ hM₀_pos.le (Q t)‖ ≤
        (L : ℝ) * ‖P t - Q t‖ + 0 := fun t _ ↦ by
    rw [add_zero]
    exact hV_lip.norm_sub_le (P t) (Q t)
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) (δ := 0) (K := (L : ℝ))
    (ε := 0) ⟨le_rfl, hT⟩ (hP_cont.sub hQ_cont) hdiff_deriv (by simp [hinit]) hdiff_bound t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- **Forward uniqueness of integer-order SIHUR trajectories on `[0, ∞)`**: under
`p.IsBiological`, any two integer-order SIHUR solutions `P` and `Q` starting at the same state
`P 0 = Q 0 ∈ ODE.nonnegOrthant (Fin 5)` coincide on `[0, ∞)`. -/
theorem eqOn_Ici_of_isSIHURSolution {p : SIHURParams} (hp : p.IsBiological)
    {P Q : ℝ → SIHURState} (hP : IsSIHURSolution p P) (hQ : IsSIHURSolution p Q)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) (hinit : P 0 = Q 0) :
    EqOn P Q (Ici 0) := by
  by_cases hN0 : 0 < totalPop (P 0)
  · intro T hT
    exact eqOn_Icc_of_isSIHURSolution_of_pos hp hP hQ hP0 hN0 hinit hT ⟨hT, le_rfl⟩
  · have hN0_eq : totalPop (P 0) = 0 := le_antisymm (not_lt.mp hN0) (totalPop_nonneg hP0)
    have hQ0 : Q 0 ∈ ODE.nonnegOrthant (Fin 5) := hinit ▸ hP0
    have hNQ0_eq : totalPop (Q 0) = 0 := hinit ▸ hN0_eq
    obtain ⟨δ₁, hδ₁_pos, hP_pos, hP_orth, hP_zero⟩ :=
      vanishing_infected_on_Icc_of_zero hp hP hP0 hN0_eq
    obtain ⟨δ₂, hδ₂_pos, _, _, hQ_zero⟩ :=
      vanishing_infected_on_Icc_of_zero hp hQ hQ0 hNQ0_eq
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have heq_Icc : EqOn P Q (Icc 0 δ) := by
      have hP_cont : ContinuousOn P (Icc 0 δ) := fun t ht ↦
        (hP t ht.1).continuousAt.continuousWithinAt
      have hQ_cont : ContinuousOn Q (Icc 0 δ) := fun t ht ↦
        (hQ t ht.1).continuousAt.continuousWithinAt
      let f : ℝ → ℝ := fun t ↦ susceptible (P t) - susceptible (Q t)
      have hf_cont : ContinuousOn f (Icc 0 δ) :=
        (continuousOn_coord hP_cont 0).sub (continuousOn_coord hQ_cont 0)
      have hf0 : ‖f 0‖ ≤ 0 := by simp [f, hinit]
      have hf_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt f (-p.μ * f t) t := fun t ht ↦ by
        obtain ⟨hIP, hHP, hUP, _⟩ := hP_zero t ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
        obtain ⟨hIQ, hHQ, hUQ, _⟩ := hQ_zero t ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
        have hdP := hasDerivAt_coord (hP t ht.1.le) 0
        have hdQ := hasDerivAt_coord (hQ t ht.1.le) 0
        refine (hdP.sub hdQ).congr_deriv ?_
        change susceptible (sihurField p (P t)) - susceptible (sihurField p (Q t)) = -p.μ * f t
        have hφP : forceOfInfection p (P t) = 0 := by
          simp [forceOfInfection_def, hIP, hHP, hUP]
        have hφQ : forceOfInfection p (Q t) = 0 := by
          simp [forceOfInfection_def, hIQ, hHQ, hUQ]
        rw [susceptible_sihurField, susceptible_sihurField, hφP, hφQ]
        dsimp only [f]; ring
      have hf_bound : ∀ t ∈ Ioo 0 δ, ‖-p.μ * f t‖ ≤ p.μ * ‖f t‖ + 0 := fun t _ ↦ by
        rw [add_zero, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp.hμ, Real.norm_eq_abs]
      intro t ht
      have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) (δ := 0) (K := p.μ)
        (ε := 0) ⟨le_rfl, hδ_pos.le⟩ hf_cont hf_deriv hf0 hf_bound t ht
      rw [gronwallBound_ε0_δ0] at hgr
      have hS_eq : susceptible (P t) = susceptible (Q t) :=
        sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
      obtain ⟨hIP, hHP, hUP, hRP⟩ := hP_zero t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      obtain ⟨hIQ, hHQ, hUQ, hRQ⟩ := hQ_zero t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
      exact sihurState_ext hS_eq (hIP.trans hIQ.symm) (hHP.trans hHQ.symm)
        (hUP.trans hUQ.symm) (hRP.trans hRQ.symm)
    intro T hT
    rcases le_or_gt T δ with hTδ | hTδ
    · exact heq_Icc ⟨hT, hTδ⟩
    · let t₀ : ℝ := δ / 2
      have ht₀_pos : 0 < t₀ := half_pos hδ_pos
      have ht₀_le : t₀ ≤ δ := half_le_self hδ_pos.le
      have ht₀_le₁ : t₀ ≤ δ₁ := ht₀_le.trans (min_le_left _ _)
      let P_tilde : ℝ → SIHURState := fun s ↦ P (t₀ + s)
      let Q_tilde : ℝ → SIHURState := fun s ↦ Q (t₀ + s)
      have hP_tilde_sol : IsSIHURSolution p P_tilde := fun s hs ↦ by
        have hds : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
          simpa using (hasDerivAt_id s).const_add t₀
        have hc := (hP (t₀ + s) (by linarith)).scomp s hds
        rw [one_smul] at hc
        exact hc
      have hQ_tilde_sol : IsSIHURSolution p Q_tilde := fun s hs ↦ by
        have hds : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
          simpa using (hasDerivAt_id s).const_add t₀
        have hc := (hQ (t₀ + s) (by linarith)).scomp s hds
        rw [one_smul] at hc
        exact hc
      have hP_tilde0_orth : P_tilde 0 ∈ ODE.nonnegOrthant (Fin 5) := by
        simpa [P_tilde] using hP_orth t₀ ⟨ht₀_pos.le, ht₀_le₁⟩
      have hP_tilde0_pos : 0 < totalPop (P_tilde 0) := by
        simpa [P_tilde] using hP_pos t₀ ⟨ht₀_pos, ht₀_le₁⟩
      have hPQ_init : P_tilde 0 = Q_tilde 0 := by
        simpa [P_tilde, Q_tilde] using heq_Icc ⟨ht₀_pos.le, ht₀_le⟩
      have hs_nn : 0 ≤ T - t₀ := by linarith
      have heq_shift : P_tilde (T - t₀) = Q_tilde (T - t₀) :=
        eqOn_Icc_of_isSIHURSolution_of_pos hp hP_tilde_sol hQ_tilde_sol hP_tilde0_orth
          hP_tilde0_pos hPQ_init hs_nn ⟨hs_nn, le_rfl⟩
      simpa [P_tilde, Q_tilde, add_sub_cancel] using heq_shift

end GlobalExistenceAndUniqueness

end Papers.arxiv_2208_07717
