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

public import Papers.arxiv_2201_12345.PicardIteration

import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2201_12345.IterativeMethod

/-!
# Single-Step Fixed-Point Solvability and Multi-Step Global Existence

Single-step Banach fixed-point solvability and uniqueness in $D(B)$, global multi-step existence of
three-layer discrete solutions via uniform Lyapunov/Grönwall prefix bounds, and an
infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ large-step divergence counterexample for
Rogava, Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).
All declarations are verified under standard Lean axioms.

## Main declarations

* `IsPicardMidpointStep`, `isPicardMidpointStep_def`.
* `exists_unique_step_solution_of_small_step`, `exists_isBallDiscreteSolution_of_small_step`.
* `exists_divergent_picardIter_of_large_step`.

## Source correspondence

* Section 7 (`i1.1`, `i1.3`, `i2.39`, `i7.25`, `theorem7.4`): `IsPicardMidpointStep`,
  `exists_unique_step_solution_of_small_step`, `exists_isBallDiscreteSolution_of_small_step`.

## Formalization Notes

* Erratum 3c (`README.md#formalization-notes`): `theorem7.4` (line 1081) omits from its
  displayed statement the smallness conditions $\sqrt{\tau} M_3 \le q_0 < 1$ and
  $\sqrt{\tau} K_0 \le q < 1$ (together with $1 - \tau \|N\| > 0$ from `theorem2.1`) assumed in
  its proof at lines 960 and 1075. Without small $\tau$,
  `exists_divergent_picardIter_of_large_step` exhibits an $\ell^2(\mathbb{N}, \mathbb{R})$
  instance satisfying all Section 1 assumptions and $D(A) = D(B^{1/2})$ whose Picard iterates
  diverge exponentially ($\|B^{1/2}(v_2 - v_2^{(m)})\| = 2^m / 2 \to +\infty$).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

private lemma pmap_congr_arg {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E →ₗ.[ℝ] E}
    {x y : E} (hxy : x = y) (hx : x ∈ f.domain) (hy : y ∈ f.domain) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst hxy; rfl

/-! ### 1. Single-Step Fixed-Point Solvability and Multi-Step Global Existence -/

section DiscreteSolvability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step midpoint equation `(i1.1)` for a candidate next step $u_{\mathrm{next}} \in D(B)$
given $(u_{\mathrm{prev}}, u_{\mathrm{curr}}, f_k)$: with
$v = \frac{1}{2}(u_{\mathrm{next}} + u_{\mathrm{prev}})$,
$T(v) v = \frac{1}{2}\tau\psi_2(\|A^{1/2} u_{\mathrm{prev}}\|^2) A v - \tau N v +
\widetilde{f}_k$. -/
def IsPicardMidpointStep (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (u_next : B.domain) : Prop :=
  let v : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)),
    B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)⟩
  let up_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
  let v_Ah : (A.posRpow (1 / 2)).domain := ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩
  let α := picardAlpha ψ₃ τ (u_prev : H) (v : H)
  let β := τ * (a₁ + τ * a₂)
  let γ := picardGamma A ψ₁ ψ₂ τ up_Ah v_Ah
  picardStepOp A B hdom_BA α β γ ⟨(v : H), mem_picardStepOp_domain hdom_BA α β γ v.2⟩ =
    ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
      A ⟨(v : H), hdom_BA v.2⟩ - τ • N (v : H) +
      picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k

/-- Definitional unfolding of `IsPicardMidpointStep`. -/
theorem isPicardMidpointStep_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (hdom_BA : B.domain ≤ A.domain)
    (hdom_AC : A.domain ≤ C.domain) (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain)
    (u_prev u_curr : B.domain) (f_k : H) (u_next : B.domain) :
    IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr
        f_k u_next ↔
      let v : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)),
        B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)⟩
      let up_Ah : (A.posRpow (1 / 2)).domain := ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
      let v_Ah : (A.posRpow (1 / 2)).domain := ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩
      let α := picardAlpha ψ₃ τ (u_prev : H) (v : H)
      let β := τ * (a₁ + τ * a₂)
      let γ := picardGamma A ψ₁ ψ₂ τ up_Ah v_Ah
      picardStepOp A B hdom_BA α β γ ⟨(v : H), mem_picardStepOp_domain hdom_BA α β γ v.2⟩ =
        ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
          A ⟨(v : H), hdom_BA v.2⟩ - τ • N (v : H) +
          picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k := by
  rfl

private lemma discrete_step_of_isPicardMidpointStep {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ τ : ℝ} (hτ : τ ≠ 0)
    (hdom_BA : B.domain ≤ A.domain) (hdom_AC : A.domain ≤ C.domain)
    (hdom_A_Ah : A.domain ≤ (A.posRpow (1 / 2)).domain) (u : ℕ → H) (m : ℕ) (f_m : H)
    (u_prev u_curr u_next : B.domain) (hprev : (u_prev : H) = u (m - 1))
    (hcurr : (u_curr : H) = u m) (hnext : (u_next : H) = u (m + 1))
    (hmid : IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
      u_prev u_curr f_m u_next) :
    let γ_prev := ‖A.posRpow (1 / 2) ⟨u (m - 1), hdom_A_Ah (hdom_BA (hprev ▸ u_prev.2))⟩‖ ^ 2
    let γ_next := ‖A.posRpow (1 / 2) ⟨u (m + 1), hdom_A_Ah (hdom_BA (hnext ▸ u_next.2))⟩‖ ^ 2
    let a₁k := integralMean ψ₁ γ_prev γ_next
    let dk := (ψ₂ γ_next - ψ₂ γ_prev) / (2 * τ)
    let a₃k := integralMean ψ₃ (‖u (m - 1)‖ ^ 2) (‖u (m + 1)‖ ^ 2)
    secondDiff τ u m +
        a₁ • B ⟨centralDiff τ u m, centralDiff_mem (hnext ▸ u_next.2) (hprev ▸ u_prev.2)⟩ +
        a₂ • B ⟨symAvg u m, symAvg_mem (hnext ▸ u_next.2) (hprev ▸ u_prev.2)⟩ +
        a₁k • A ⟨symAvg u m,
          symAvg_mem (hdom_BA (hnext ▸ u_next.2)) (hdom_BA (hprev ▸ u_prev.2))⟩ +
        dk • A ⟨symAvg u m,
          symAvg_mem (hdom_BA (hnext ▸ u_next.2)) (hdom_BA (hprev ▸ u_prev.2))⟩ +
        a₃k • symAvg u m + C ⟨u m, hdom_AC (hdom_BA (hcurr ▸ u_curr.2))⟩ +
        N (centralDiff τ u m) + M (u m) = f_m := by
  have hp : u (m + 1) ∈ B.domain := hnext ▸ u_next.2
  have h0 : u m ∈ B.domain := hcurr ▸ u_curr.2
  have hm : u (m - 1) ∈ B.domain := hprev ▸ u_prev.2
  refine (discrete_step_iff_midpoint_eq N M ψ₁ ψ₂ ψ₃ a₁ a₂ hτ hdom_BA hdom_AC hdom_A_Ah u m f_m
    hp h0 hm).mpr ?_
  have hup_eq : u_prev = ⟨u (m - 1), hm⟩ := Subtype.ext hprev
  have huc_eq : u_curr = ⟨u m, h0⟩ := Subtype.ext hcurr
  have hun_eq : u_next = ⟨u (m + 1), hp⟩ := Subtype.ext hnext
  subst hup_eq; subst huc_eq; subst hun_eq
  rw [isPicardMidpointStep_def] at hmid
  have hsym_eq : (⟨(2 : ℝ)⁻¹ • (u (m + 1) + u (m - 1)),
      B.domain.smul_mem _ (B.domain.add_mem hp hm)⟩ : B.domain) =
      ⟨symAvg u m, symAvg_mem hp hm⟩ := Subtype.ext (symAvg_def u m).symm
  let P : B.domain → Prop := fun v ↦
    let up_Ah : (A.posRpow (1 / 2)).domain :=
      ⟨u (m - 1), hdom_A_Ah (hdom_BA hm)⟩
    let v_Ah : (A.posRpow (1 / 2)).domain := ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩
    let α := picardAlpha ψ₃ τ (u (m - 1)) (v : H)
    let β := τ * (a₁ + τ * a₂)
    let γ := picardGamma A ψ₁ ψ₂ τ up_Ah v_Ah
    picardStepOp A B hdom_BA α β γ ⟨(v : H), mem_picardStepOp_domain hdom_BA α β γ v.2⟩ =
      ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) up_Ah‖ ^ 2)) •
        A ⟨(v : H), hdom_BA v.2⟩ - τ • N (v : H) +
        picardRhsVec B C N M a₁ τ ⟨u (m - 1), hm⟩ ⟨u m, hdom_AC (hdom_BA h0)⟩ f_m
  change P ⟨symAvg u m, symAvg_mem hp hm⟩
  rw [← hsym_eq]; exact hmid

private lemma exists_unique_step_solution_uniform_of_small_step
    {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_B R_f : ℝ) :
    ∃ τ₀ > 0, ∃ R_star > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ (u_prev u_curr : B.domain) (f_k : H),
        ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
          R_B →
        ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
          R_B →
        ‖f_k‖ ≤ R_f →
        ∃ u_next : B.domain,
          let hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
          let v_sol : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)),
            B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)⟩
          ‖B.posRpow (1 / 2) ⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩‖ ≤
            R_star ∧
          IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
            u_prev u_curr f_k u_next ∧
          (∀ u_alt : B.domain,
            let v_alt : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_alt : H) + (u_prev : H)),
              B.domain.smul_mem _ (B.domain.add_mem u_alt.2 u_prev.2)⟩
            ‖B.posRpow (1 / 2) ⟨(v_alt : H), B.domain_le_posRpow_half hB hmB_pos hmB v_alt.2⟩‖ ≤
              R_star →
            IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
              u_prev u_curr f_k u_alt →
            u_alt = u_next) ∧
          let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
            u_prev u_curr f_k
          ∃ hvB : ∀ m, v_seq m ∈ B.domain,
            ∀ m, ‖B.posRpow (1 / 2) ⟨(v_sol : H) - v_seq m,
                (B.posRpow (1 / 2)).domain.sub_mem
                  (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
                  (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩‖ ≤
              (1 / 2 : ℝ) ^ m * ‖B.posRpow (1 / 2) ⟨(v_sol : H) - v_seq 0,
                (B.posRpow (1 / 2)).domain.sub_mem
                  (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
                  (B.domain_le_posRpow_half hB hmB_pos hmB (hvB 0))⟩‖ := by
  obtain ⟨M₃, hM₃, M₆, hM₆, hstep1_s⟩ := picard_step_one_single (N := N) hA hmA_pos hmA hB hmB_pos
    hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁.continuousOn hψ₁_nn
    hψ₂.continuousOn hψ₂_nn hψ₃.continuousOn hψ₃_nn R_B R_f
  let R_star : ℝ := max (max R_B 0) (2 * M₆)
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨K₀, hK₀, hstep2_s⟩ := picardStepTwoLip (N := N) hA hmA_pos hmA hB hmB_pos hmB
    hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar hψ₁ hψ₁_nn hψ₂ hψ₂_nn hψ₃ hψ₃_nn
    R_B R_f R_star
  let τ₀ : ℝ := min t_bar (min ((1 / (2 * M₃)) ^ 2) ((1 / (2 * K₀)) ^ 2))
  refine ⟨τ₀, by positivity, R_star, hR_star_pos,
    fun {τ} hτ hτ_le u_prev u_curr f_k hup_RB huc_RB hf_bd ↦ ?_⟩
  have hτ_tbar : τ ≤ t_bar := hτ_le.trans (min_le_left _ _)
  have hτ_M₃ : Real.sqrt τ * M₃ ≤ 1 / 2 := by
    have h1 : Real.sqrt τ ≤ 1 / (2 * M₃) :=
      (Real.sqrt_le_sqrt (hτ_le.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_right h1 hM₃.le).trans_eq (by field_simp [hM₃.ne'])
  have hτ_K₀ : Real.sqrt τ * K₀ ≤ 1 / 2 := by
    have h1 : Real.sqrt τ ≤ 1 / (2 * K₀) :=
      (Real.sqrt_le_sqrt (hτ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_right h1 hK₀.le).trans_eq (by field_simp [hK₀.ne'])
  have hβ : 0 < τ * (a₁ + τ * a₂) := mul_pos hτ (by positivity)
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  let hBh := B.domain_le_posRpow_half hB hmB_pos hmB
  let step := picardIterStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr f_k
  let Φ : H → H := fun w ↦
    let v : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) w, B.posInv_rpow_mem_posRpow_domain (1 / 2) w⟩
    let hv_step : step (v : H) ∈ B.domain := (picardHalfMap_step_eq N M hA hmA_pos hmA hB hmB_pos
      hmB hdom_BA hb₀.le hAB hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn
      hψ₃_nn hτ hβ u_prev u_curr f_k v).choose
    B.posRpow (1 / 2) ⟨step (v : H), hBh hv_step⟩
  let s : Set H := Metric.closedBall 0 R_star
  have hs_comp : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hΦ_maps : MapsTo Φ s s := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    let v : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) w, B.posInv_rpow_mem_posRpow_domain (1 / 2) w⟩
    obtain ⟨hv', hle⟩ := hstep1_s hτ hτ_tbar u_prev u_curr f_k hup_RB huc_RB hf_bd v
    rw [B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) w] at hle
    have hΦ_eq : ‖Φ w‖ ≤ Real.sqrt τ * M₃ * ‖w‖ + M₆ := by
      dsimp only [Φ]; rwa [pmap_congr_arg rfl _ (hBh hv')]
    have hR2 : M₆ ≤ (1 / 2) * R_star := by linarith [le_max_right (max R_B 0) (2 * M₆)]
    have h1 := mul_le_mul hτ_M₃ hw (norm_nonneg w) (by positivity)
    linarith
  have hΦ_lip : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) (hΦ_maps.restrict Φ s s) := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num),
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm]
    let v₁ : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) (x : H), B.posInv_rpow_mem_posRpow_domain (1 / 2) (x : H)⟩
    let v₂ : (B.posRpow (1 / 2)).domain :=
      ⟨(B.posInv ^ (1 / 2 : ℝ)) (y : H), B.posInv_rpow_mem_posRpow_domain (1 / 2) (y : H)⟩
    have hv₁_eq : B.posRpow (1 / 2) v₁ = (x : H) :=
      B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) (x : H)
    have hv₂_eq : B.posRpow (1 / 2) v₂ = (y : H) :=
      B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) (y : H)
    have hx_bd : ‖B.posRpow (1 / 2) v₁‖ ≤ R_star := by
      rw [hv₁_eq]; have hx' : (x : H) ∈ s := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hx'
    have hy_bd : ‖B.posRpow (1 / 2) v₂‖ ≤ R_star := by
      rw [hv₂_eq]; have hy' : (y : H) ∈ s := y.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hy'
    obtain ⟨h₁, h₂, hle⟩ := hstep2_s hτ hτ_tbar u_prev u_curr f_k hup_RB huc_RB hf_bd v₁ v₂
      hx_bd hy_bd
    rw [hv₁_eq, hv₂_eq] at hle
    have hΦ_diff : Φ (x : H) - Φ (y : H) =
        B.posRpow (1 / 2) ⟨step (v₁ : H), hBh h₁⟩ -
          B.posRpow (1 / 2) ⟨step (v₂ : H), hBh h₂⟩ := rfl
    rw [hΦ_diff]; exact hle.trans (mul_le_mul_of_nonneg_right hτ_K₀ (norm_nonneg _))
  obtain ⟨w_fix, hw_mem, hw_fix, -, -⟩ := hΦ_lip.exists_fixedPoint' hs_comp hΦ_maps
    (show (0 : H) ∈ s by simp [s, Metric.mem_closedBall, hR_star_pos.le]) (edist_ne_top 0 (Φ 0))
  let v_fix_h : (B.posRpow (1 / 2)).domain :=
    ⟨(B.posInv ^ (1 / 2 : ℝ)) w_fix, B.posInv_rpow_mem_posRpow_domain (1 / 2) w_fix⟩
  have hBv_fix : B.posRpow (1 / 2) v_fix_h = w_fix :=
    B.posRpow_posInv_rpow_apply hB hmB_pos hmB (by norm_num) w_fix
  have hv_fix_step_B : step (v_fix_h : H) ∈ B.domain := (picardHalfMap_step_eq N M hA hmA_pos hmA hB
    hmB_pos hmB hdom_BA hb₀.le hAB hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn
    hψ₃_nn hτ hβ u_prev u_curr f_k v_fix_h).choose
  have hstep_fix : step (v_fix_h : H) = (v_fix_h : H) := by
    have hB_eq : B.posRpow (1 / 2) ⟨step (v_fix_h : H), hBh hv_fix_step_B⟩ =
        B.posRpow (1 / 2) v_fix_h := hw_fix.trans hBv_fix.symm
    have h1 := congrArg (B.posInv ^ (1 / 2 : ℝ)) hB_eq
    rwa [B.posInv_rpow_posRpow_apply hB hmB_pos hmB (by norm_num),
      B.posInv_rpow_posRpow_apply hB hmB_pos hmB (by norm_num)] at h1
  have hv_fix_B : (v_fix_h : H) ∈ B.domain := hstep_fix ▸ hv_fix_step_B
  let u_next : B.domain := ⟨(2 : ℝ) • (v_fix_h : H) - (u_prev : H),
    B.domain.sub_mem (B.domain.smul_mem 2 hv_fix_B) u_prev.2⟩
  have hv_sol_eq : ((2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H))) = (v_fix_h : H) := by
    dsimp only [u_next]; module
  have hstep_iff_sol : ∀ v : B.domain,
      (picardStepOp A B hdom_BA (picardAlpha ψ₃ τ (u_prev : H) (v : H)) (τ * (a₁ + τ * a₂))
          (picardGamma A ψ₁ ψ₂ τ ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
            ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩)
          ⟨(v : H), mem_picardStepOp_domain hdom_BA _ _ _ v.2⟩ =
        ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) ⟨(u_prev : H),
            hdom_A_Ah (hdom_BA u_prev.2)⟩‖ ^ 2)) • A ⟨(v : H), hdom_BA v.2⟩ - τ • N (v : H) +
          picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k) →
      step (v : H) = (v : H) := fun v hv ↦ by
    dsimp only [step]; rw [picardIterStep_def]; simp only [hdom_BA v.2, ↓reduceDIte, ← hv]
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃.continuousOn hψ₃_nn τ (u_prev : H)
      (v : H))
    have hγ := picardGamma_nonneg hψ₁.continuousOn hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩
    exact ((isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB hα
      hβ hγ).2.2.2.2.2 v).1
  have hsol_fix : picardStepOp A B hdom_BA (picardAlpha ψ₃ τ (u_prev : H) (v_fix_h : H))
        (τ * (a₁ + τ * a₂)) (picardGamma A ψ₁ ψ₂ τ ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          ⟨(v_fix_h : H), hdom_A_Ah (hdom_BA hv_fix_B)⟩)
        ⟨(v_fix_h : H), mem_picardStepOp_domain hdom_BA _ _ _ hv_fix_B⟩ =
      ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) ⟨(u_prev : H),
          hdom_A_Ah (hdom_BA u_prev.2)⟩‖ ^ 2)) •
        A ⟨(v_fix_h : H), hdom_BA hv_fix_B⟩ - τ • N (v_fix_h : H) +
        picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k := by
    let rhs : H := ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) ⟨(u_prev : H),
        hdom_A_Ah (hdom_BA u_prev.2)⟩‖ ^ 2)) •
      A ⟨(v_fix_h : H), hdom_BA hv_fix_B⟩ - τ • N (v_fix_h : H) +
      picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k
    have hstep_unfold : (v_fix_h : H) = picardStepInv A B
        (picardAlpha ψ₃ τ (u_prev : H) (v_fix_h : H)) (τ * (a₁ + τ * a₂))
        (picardGamma A ψ₁ ψ₂ τ ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          ⟨(v_fix_h : H), hdom_A_Ah (hdom_BA hv_fix_B)⟩) rhs := by
      refine hstep_fix.symm.trans ?_
      dsimp only [step, rhs]; rw [picardIterStep_def]
      simp only [hdom_BA hv_fix_B, ↓reduceDIte]
    have hα := lt_of_lt_of_le two_pos (two_le_picardAlpha hψ₃.continuousOn hψ₃_nn τ (u_prev : H)
      (v_fix_h : H))
    have hγ := picardGamma_nonneg hψ₁.continuousOn hψ₁_nn hψ₂_nn hτ.le
      ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩ ⟨(v_fix_h : H), hdom_A_Ah (hdom_BA hv_fix_B)⟩
    obtain ⟨_, hTu, -, -⟩ := (isSelfAdjoint_and_picardStepInv_spec hA hmA_pos hmA hB hmB_pos hmB
      hdom_BA hb₀.le hAB hα hβ hγ).2.2.2.2.1 rhs
    exact (pmap_congr_arg hstep_unfold _ _).trans hTu
  have hw_mem_bd : ‖w_fix‖ ≤ R_star := by
    have hw' : w_fix ∈ s := hw_mem
    rwa [Metric.mem_closedBall, dist_zero_right] at hw'
  refine ⟨u_next, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [pmap_congr_arg hv_sol_eq _ v_fix_h.2, hBv_fix]; exact hw_mem_bd
  · rw [isPicardMidpointStep_def]; dsimp only
    have hsol_v : ∀ v : B.domain, (v : H) = (v_fix_h : H) →
        picardStepOp A B hdom_BA (picardAlpha ψ₃ τ (u_prev : H) (v : H)) (τ * (a₁ + τ * a₂))
            (picardGamma A ψ₁ ψ₂ τ ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
              ⟨(v : H), hdom_A_Ah (hdom_BA v.2)⟩)
            ⟨(v : H), mem_picardStepOp_domain hdom_BA _ _ _ v.2⟩ =
          ((1 / 2 : ℝ) * τ * ψ₂ (‖A.posRpow (1 / 2) ⟨(u_prev : H),
              hdom_A_Ah (hdom_BA u_prev.2)⟩‖ ^ 2)) • A ⟨(v : H), hdom_BA v.2⟩ - τ • N (v : H) +
            picardRhsVec B C N M a₁ τ u_prev ⟨(u_curr : H), hdom_AC (hdom_BA u_curr.2)⟩ f_k := by
      intro v hv
      have hveq : v = ⟨(v_fix_h : H), hv_fix_B⟩ := Subtype.ext hv
      subst hveq; exact hsol_fix
    exact hsol_v ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)),
      B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)⟩ hv_sol_eq
  · dsimp only; intro u_alt hv_alt_bd halt_eq
    rw [isPicardMidpointStep_def] at halt_eq
    let v_alt : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_alt : H) + (u_prev : H)),
      B.domain.smul_mem _ (B.domain.add_mem u_alt.2 u_prev.2)⟩
    have hfix_alt : step (v_alt : H) = (v_alt : H) := hstep_iff_sol v_alt halt_eq
    obtain ⟨h₁, h₂, hle⟩ := hstep2_s hτ hτ_tbar u_prev u_curr f_k hup_RB huc_RB hf_bd
      ⟨(v_alt : H), hBh v_alt.2⟩ v_fix_h hv_alt_bd (by rwa [hBv_fix])
    rw [pmap_congr_arg hfix_alt _ (hBh v_alt.2), pmap_congr_arg hstep_fix _ v_fix_h.2] at hle
    have hle' := hle.trans (mul_le_mul_of_nonneg_right hτ_K₀ (norm_nonneg _))
    have hzero : ‖B.posRpow (1 / 2) ⟨(v_alt : H), hBh v_alt.2⟩ -
        B.posRpow (1 / 2) v_fix_h‖ = 0 := by linarith [norm_nonneg (B.posRpow (1 / 2)
      ⟨(v_alt : H), hBh v_alt.2⟩ - B.posRpow (1 / 2) v_fix_h)]
    have hB_eq : B.posRpow (1 / 2) ⟨(v_alt : H), hBh v_alt.2⟩ = B.posRpow (1 / 2) v_fix_h :=
      sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hv_eq : (v_alt : H) = (v_fix_h : H) := by
      have h1 := congrArg (B.posInv ^ (1 / 2 : ℝ)) hB_eq
      rwa [B.posInv_rpow_posRpow_apply hB hmB_pos hmB (by norm_num),
        B.posInv_rpow_posRpow_apply hB hmB_pos hmB (by norm_num)] at h1
    ext1; dsimp only [v_alt, u_next] at hv_eq ⊢
    have h2 := congrArg ((2 : ℝ) • ·) hv_eq
    rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h2
    exact eq_sub_of_add_eq h2
  · dsimp only
    let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah u_prev u_curr
      f_k
    have hvB := (existsUnique_isPicardIterSeq N M hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀.le hAB
      hdom_AC hdom_A_Ah hψ₁.continuousOn hψ₁_nn hψ₂_nn hψ₃.continuousOn hψ₃_nn hτ hβ u_prev u_curr
      f_k).1
    refine ⟨hvB, ?_⟩
    have hseq_bd : ∀ m, ‖B.posRpow (1 / 2) ⟨v_seq m, hBh (hvB m)⟩‖ ≤ R_star := fun m ↦ by
      induction m with
      | zero =>
        have h0 : v_seq 0 = (2 : ℝ)⁻¹ • ((u_curr : H) + (u_prev : H)) := by
          dsimp only [v_seq]; rw [picardIterSeq_def, Function.iterate_zero_apply]
        have h0_el : (⟨v_seq 0, hBh (hvB 0)⟩ : (B.posRpow (1 / 2)).domain) =
            (2 : ℝ)⁻¹ • (⟨(u_curr : H), hBh u_curr.2⟩ + ⟨(u_prev : H), hBh u_prev.2⟩) :=
          Subtype.ext (by change v_seq 0 = _; rw [h0, Submodule.coe_smul, Submodule.coe_add])
        rw [h0_el, (B.posRpow (1 / 2)).map_smul, (B.posRpow (1 / 2)).map_add, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
        have h1 : (2 : ℝ)⁻¹ * ‖B.posRpow (1 / 2) ⟨(u_curr : H), hBh u_curr.2⟩ +
            B.posRpow (1 / 2) ⟨(u_prev : H), hBh u_prev.2⟩‖ ≤ max R_B 0 := by
          have htri := norm_add_le (B.posRpow (1 / 2) ⟨(u_curr : H), hBh u_curr.2⟩)
            (B.posRpow (1 / 2) ⟨(u_prev : H), hBh u_prev.2⟩)
          have h2 : R_B ≤ max R_B 0 := le_max_left _ _
          linarith
        exact h1.trans (le_max_left _ _)
      | succ m ih =>
        obtain ⟨hv', hle⟩ := hstep1_s hτ hτ_tbar u_prev u_curr f_k hup_RB huc_RB hf_bd
          ⟨v_seq m, hBh (hvB m)⟩
        have hsucc : v_seq (m + 1) = step (v_seq m) := by
          dsimp only [v_seq]
          rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
        rw [pmap_congr_arg hsucc _ (hBh hv')]
        have h1 := mul_le_mul hτ_M₃ ih (norm_nonneg _) (by positivity)
        have hR2 : M₆ ≤ (1 / 2) * R_star := by linarith [le_max_right (max R_B 0) (2 * M₆)]
        linarith
    have hstep_c : ∀ m, ‖B.posRpow (1 / 2) ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) -
          v_seq (m + 1), (B.posRpow (1 / 2)).domain.sub_mem
            (hBh (B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2))) (hBh (hvB (m + 1)))⟩‖ ≤
        (1 / 2 : ℝ) * ‖B.posRpow (1 / 2) ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) - v_seq m,
          (B.posRpow (1 / 2)).domain.sub_mem
            (hBh (B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)))
            (hBh (hvB m))⟩‖ := fun m ↦ by
      obtain ⟨h₁, h₂, hle⟩ := hstep2_s hτ hτ_tbar u_prev u_curr f_k hup_RB huc_RB hf_bd v_fix_h
        ⟨v_seq m, hBh (hvB m)⟩ (by rwa [hBv_fix]) (hseq_bd m)
      have hsucc : v_seq (m + 1) = step (v_seq m) := by
        dsimp only [v_seq]
        rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def]
      have hl : B.posRpow (1 / 2) ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) - v_seq (m + 1),
            (B.posRpow (1 / 2)).domain.sub_mem
              (hBh (B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)))
              (hBh (hvB (m + 1)))⟩ =
          B.posRpow (1 / 2) ⟨step (v_fix_h : H), hBh h₁⟩ -
            B.posRpow (1 / 2) ⟨step (v_seq m), hBh h₂⟩ := by
        rw [← (B.posRpow (1 / 2)).map_sub]
        refine pmap_congr_arg ?_ _ _
        change (2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) - v_seq (m + 1) =
          step (v_fix_h : H) - step (v_seq m)
        rw [hv_sol_eq, hstep_fix, hsucc]
      have hr : B.posRpow (1 / 2) ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) - v_seq m,
            (B.posRpow (1 / 2)).domain.sub_mem
              (hBh (B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)))
              (hBh (hvB m))⟩ =
          B.posRpow (1 / 2) v_fix_h - B.posRpow (1 / 2) ⟨v_seq m, hBh (hvB m)⟩ := by
        rw [← (B.posRpow (1 / 2)).map_sub]
        refine pmap_congr_arg ?_ _ _
        change (2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)) - v_seq m = (v_fix_h : H) - v_seq m
        rw [hv_sol_eq]
      rw [hl, hr]; exact hle.trans (mul_le_mul_of_nonneg_right hτ_K₀ (norm_nonneg _))
    exact geom_contraction_iterate_bound (by norm_num) hstep_c

/-- Single-step Banach fixed-point solvability and uniqueness in $D(B)$: given arbitrary
$u_{\mathrm{prev}}, u_{\mathrm{curr}} \in D(B)$ and forcing $f_k \in H$, there exist $\tau_0 > 0$
and $R_* > 0$ such that for every $0 < \tau \le \tau_0$, the nonlinear three-layer discrete step
equation has a solution $u_{\mathrm{next}} \in D(B)$ with midpoint
$\|B^{1/2}(\frac{1}{2}(u_{\mathrm{next}} + u_{\mathrm{prev}}))\| \le R_*$, unique among such
solutions, and the Picard iterates $v^{(m)}$ converge geometrically to
$\frac{1}{2}(u_{\mathrm{next}} + u_{\mathrm{prev}})$ in the $B^{1/2}$-norm. -/
theorem exists_unique_step_solution_of_small_step {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (u_prev u_curr : B.domain) (f_k : H) :
    ∃ τ₀ > 0, ∃ R_star > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ u_next : B.domain,
        let hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
        let v_sol : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_next : H) + (u_prev : H)),
          B.domain.smul_mem _ (B.domain.add_mem u_next.2 u_prev.2)⟩
        ‖B.posRpow (1 / 2) ⟨(v_sol : H), B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2⟩‖ ≤
          R_star ∧
        IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
          u_prev u_curr f_k u_next ∧
        (∀ u_alt : B.domain,
          let v_alt : B.domain := ⟨(2 : ℝ)⁻¹ • ((u_alt : H) + (u_prev : H)),
            B.domain.smul_mem _ (B.domain.add_mem u_alt.2 u_prev.2)⟩
          ‖B.posRpow (1 / 2) ⟨(v_alt : H), B.domain_le_posRpow_half hB hmB_pos hmB v_alt.2⟩‖ ≤
            R_star →
          IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
            u_prev u_curr f_k u_alt →
          u_alt = u_next) ∧
        let v_seq := picardIterSeq A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
          u_prev u_curr f_k
        ∃ hvB : ∀ m, v_seq m ∈ B.domain,
          ∀ m, ‖B.posRpow (1 / 2) ⟨(v_sol : H) - v_seq m,
              (B.posRpow (1 / 2)).domain.sub_mem
                (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
                (B.domain_le_posRpow_half hB hmB_pos hmB (hvB m))⟩‖ ≤
            (1 / 2 : ℝ) ^ m * ‖B.posRpow (1 / 2) ⟨(v_sol : H) - v_seq 0,
              (B.posRpow (1 / 2)).domain.sub_mem
                (B.domain_le_posRpow_half hB hmB_pos hmB v_sol.2)
                (B.domain_le_posRpow_half hB hmB_pos hmB (hvB 0))⟩‖ := by
  let R_B : ℝ := max
    ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖
    ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖
  obtain ⟨τ₀, hτ₀, R_star, hR_star, hunif⟩ := exists_unique_step_solution_uniform_of_small_step
    hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂ ht_bar
    hψ₁ hψ₁_nn hψ₂ hψ₂_nn hψ₃ hψ₃_nn R_B ‖f_k‖
  exact ⟨τ₀, hτ₀, R_star, hR_star, fun {τ} hτ hτ_le ↦
    hunif hτ hτ_le u_prev u_curr f_k (le_max_left _ _) (le_max_right _ _) le_rfl⟩

private lemma prefix_uniform_posRpow_half_bound
    {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H}
    {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hM : LipschitzWith K_M M) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁_cont : ContinuousOn ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃_cont : ContinuousOn ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 R_f : ℝ) :
    ∃ R_unif > 0, R_B0 ≤ R_unif ∧ R_B1 ≤ R_unif ∧ ∀ {n m : ℕ} (hm : 1 < m), m ≤ n →
      let τ : ℝ := t_bar / (n : ℝ)
      τ * ‖N‖ ≤ 1 / 2 →
      ∀ (u f : ℕ → H) (hu : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ m u f),
        ‖forwardDiff τ u 0‖ ≤ R_d0 →
        ‖B.posRpow (1 / 2) ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩‖ ≤ R_B0 →
        ‖B.posRpow (1 / 2) ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩‖ ≤ R_B1 →
        (∀ k, 1 ≤ k → k ≤ m - 1 → ‖f k‖ ≤ R_f) →
        ∀ (j : ℕ) (hj : j ≤ m),
          ‖B.posRpow (1 / 2) ⟨u j, hu.mem_posRpow_half_B hB hmB_pos hmB hj⟩‖ ≤ R_unif := by
  let Rd0' : ℝ := max R_d0 0; let RB0' : ℝ := max R_B0 0
  let RB1' : ℝ := max R_B1 0; let Rf' : ℝ := max R_f 0
  have hRB0' : 0 ≤ RB0' := le_max_right _ _; have hRB1' : 0 ≤ RB1' := le_max_right _ _
  have hRf' : 0 ≤ Rf' := le_max_right _ _
  let cA : ℝ := b₀ / Real.sqrt mA; let cB : ℝ := 1 / Real.sqrt mB
  let Γ_m : ℝ := max ((cA * RB0') ^ 2) ((cA * RB1') ^ 2)
  let U_m : ℝ := max ((cB * RB0') ^ 2) ((cB * RB1') ^ 2)
  obtain ⟨M₁_raw, hM₁_bd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Γ_m)).exists_bound_of_continuousOn
      (hψ₁_cont.mono Icc_subset_Ici_self)
  obtain ⟨M₃_raw, hM₃_bd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := U_m)).exists_bound_of_continuousOn
      (hψ₃_cont.mono Icc_subset_Ici_self)
  let M₁ : ℝ := max M₁_raw 0; let M₃ : ℝ := max M₃_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _; have hM₃_nn : 0 ≤ M₃ := le_max_right _ _
  let Δ₁ : ℝ := Real.sqrt (Rd0' ^ 2 + (a₂ / 2) * (RB1' ^ 2 + RB0' ^ 2) +
    M₁ * Γ_m + M₃ * U_m)
  let C_step : ℝ := 2 * (K_M : ℝ) * t_bar + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖
  let K_gr_max : ℝ := 2 * C_step
  let η_max : ℝ := Δ₁ + 2 * t_bar * ((K_M : ℝ) * (cB * RB0') + ‖M 0‖) + 2 * t_bar * Rf'
  let E_max : ℝ := (2 * η_max + K_gr_max * t_bar * Δ₁) * Real.exp (K_gr_max * t_bar)
  let R_unif : ℝ := max (Real.sqrt (2 / a₂) * E_max) (max RB0' RB1') + 1
  have hB0_Ru : R_B0 ≤ R_unif :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (by linarith)))
  have hB1_Ru : R_B1 ≤ R_unif :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (by linarith)))
  refine ⟨R_unif, by positivity, hB0_Ru, hB1_Ru,
    fun {n m} hm hmn hτN u f hu hd0 hB0 hB1 hf j hj ↦ ?_⟩
  let τ : ℝ := t_bar / (n : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (zero_lt_one.trans hm) hmn)
  let t_m : ℝ := (m : ℝ) * τ
  have ht_m : 0 < t_m := mul_pos hm_pos (div_pos ht_bar hn_pos)
  have ht_m_le : t_m ≤ t_bar := by
    dsimp only [t_m, τ]
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    calc (m : ℝ) * (t_bar / (n : ℝ)) = t_bar * ((m : ℝ) / (n : ℝ)) := by ring
      _ ≤ t_bar * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn_pos).mpr hmn_r) ht_bar.le
      _ = t_bar := mul_one t_bar
  have hτ_eq : τ = t_m / (m : ℝ) := by
    dsimp only [t_m]; rw [mul_div_cancel_left₀ _ hm_pos.ne']
  have hτ_le_tm : τ ≤ t_m := by
    rw [hτ_eq]; exact div_le_self ht_m.le (by exact_mod_cast (by omega : 1 ≤ m))
  have hτ_pos : 0 < τ := div_pos ht_bar hn_pos
  have h1τN_ge : 1 / 2 ≤ 1 - τ * ‖N‖ := by linarith
  have h1τN_pos : 0 < 1 - τ * ‖N‖ := by linarith
  have hu_tm : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ (t_m / (m : ℝ)) m u f := by
    rwa [← hτ_eq]
  have hgr := ball_discrete_gronwall_bound hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀
    hCA hM ha₁ ha₂ ht_m hψ₁_cont hψ₁_nn hψ₂_mono hψ₃_cont hψ₃_nn hm (by rwa [← hτ_eq]) hu_tm
  have hδ1 : Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u 1
      (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le)
      (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m))
      (hu_tm.mem_posRpow_half_A hm.le) (hu_tm.mem_posRpow_half_A (Nat.zero_le m))) ≤ Δ₁ := by
    rw [discreteLyapunov_def]
    have hfd_rw : forwardDiff (t_m / (m : ℝ)) u (1 - 1) = forwardDiff τ u 0 := by
      rw [← hτ_eq, Nat.sub_self]
    rw [hfd_rw]
    refine Real.sqrt_le_sqrt ?_
    have hfd : ‖forwardDiff τ u 0‖ ^ 2 ≤ Rd0' ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (forwardDiff τ u 0), le_max_right R_d0 0])
        (hd0.trans (le_max_left _ _))
    have hB0' : ‖B.posRpow (1 / 2) ⟨u 0, hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩‖ ^
        2 ≤ RB0' ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (B.posRpow (1 / 2) ⟨u 0,
        hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩), le_max_right R_B0 0])
        (show ‖B.posRpow (1 / 2) ⟨u 0,
            hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩‖ ≤ RB0' from
          hB0.trans (le_max_left _ _))
    have hB1' : ‖B.posRpow (1 / 2) ⟨u 1, hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩‖ ^ 2 ≤
        RB1' ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (B.posRpow (1 / 2) ⟨u 1,
        hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩), le_max_right R_B1 0])
        (show ‖B.posRpow (1 / 2) ⟨u 1, hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩‖ ≤ RB1' from
          hB1.trans (le_max_left _ _))
    have hA0 : ‖A.posRpow (1 / 2) ⟨u 0, hu_tm.mem_posRpow_half_A (Nat.zero_le m)⟩‖ ^ 2 ≤ Γ_m := by
      have h1 : ‖A.posRpow (1 / 2) ⟨u 0, hu_tm.mem_posRpow_half_A (Nat.zero_le m)⟩‖ ≤ cA * RB0' :=
        (norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB
          hdom_BA hb₀.le hAB ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩).trans
          (mul_le_mul_of_nonneg_left (hB0.trans (le_max_left _ _)) (by positivity))
      exact (sq_le_sq'
        (by linarith [norm_nonneg (A.posRpow (1 / 2) ⟨u 0,
          hu_tm.mem_posRpow_half_A (Nat.zero_le m)⟩), mul_nonneg (by positivity : 0 ≤ cA) hRB0'])
        h1).trans (le_max_left _ _)
    have hA1 : ‖A.posRpow (1 / 2) ⟨u 1, hu_tm.mem_posRpow_half_A hm.le⟩‖ ^ 2 ≤ Γ_m := by
      have h1 : ‖A.posRpow (1 / 2) ⟨u 1, hu_tm.mem_posRpow_half_A hm.le⟩‖ ≤ cA * RB1' :=
        (norm_posRpow_half_le_div_sqrt_mul_posRpow_half hA hmA_pos hmA hB hmB_pos hmB
          hdom_BA hb₀.le hAB ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩).trans
          (mul_le_mul_of_nonneg_left (hB1.trans (le_max_left _ _)) (by positivity))
      exact (sq_le_sq'
        (by linarith [norm_nonneg (A.posRpow (1 / 2) ⟨u 1,
          hu_tm.mem_posRpow_half_A hm.le⟩), mul_nonneg (by positivity : 0 ≤ cA) hRB1'])
        h1).trans (le_max_right _ _)
    have hH0 : ‖u 0‖ ^ 2 ≤ U_m := by
      have h1 : ‖u 0‖ ≤ cB * RB0' := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
        ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩).trans
        (mul_le_mul_of_nonneg_left (hB0.trans (le_max_left _ _)) (by positivity))
      exact (sq_le_sq' (by linarith [norm_nonneg (u 0)]) h1).trans (le_max_left _ _)
    have hH1 : ‖u 1‖ ^ 2 ≤ U_m := by
      have h1 : ‖u 1‖ ≤ cB * RB1' := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
        ⟨u 1, hu.mem_posRpow_half_B hB hmB_pos hmB hm.le⟩).trans
        (mul_le_mul_of_nonneg_left (hB1.trans (le_max_left _ _)) (by positivity))
      exact (sq_le_sq' (by linarith [norm_nonneg (u 1)]) h1).trans (le_max_right _ _)
    have int_bd : ∀ {ψ : ℝ → ℝ} {M_val b_val x : ℝ}, 0 ≤ M_val → 0 ≤ x → x ≤ b_val →
        (∀ s ∈ Icc 0 b_val, ‖ψ s‖ ≤ M_val) → ∫ s in (0 : ℝ)..x, ψ s ≤ M_val * b_val := by
      intro ψ M_val b_val x hM_nn hx0 hxb hbd
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
        (C := M_val) (f := ψ) fun s hs ↦ by
          rw [Set.uIoc_of_le hx0] at hs
          exact hbd s ⟨hs.1.le, hs.2.trans hxb⟩
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx0] at hnorm
      exact (le_abs_self _).trans (hnorm.trans (mul_le_mul_of_nonneg_left hxb hM_nn))
    have hiA1 := int_bd hM₁_nn (sq_nonneg _) hA1 fun s hs ↦ (hM₁_bd s hs).trans (le_max_left _ _)
    have hiA0 := int_bd hM₁_nn (sq_nonneg _) hA0 fun s hs ↦ (hM₁_bd s hs).trans (le_max_left _ _)
    have hiH1 := int_bd hM₃_nn (sq_nonneg _) hH1 fun s hs ↦ (hM₃_bd s hs).trans (le_max_left _ _)
    have hiH0 := int_bd hM₃_nn (sq_nonneg _) hH0 fun s hs ↦ (hM₃_bd s hs).trans (le_max_left _ _)
    simp only [Nat.sub_self] at *; nlinarith [ha₂.le]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact hB0.trans hB0_Ru
  · have hgr_j := hgr j hj_pos hj
    have hK_gr_le : (1 - t_m / (m : ℝ) * ‖N‖)⁻¹ *
        (2 * (K_M : ℝ) * t_m + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖) ≤ K_gr_max := by
      rw [← hτ_eq]
      have hinv : (1 - τ * ‖N‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1τN_pos two_pos]; linarith
      have hC : 2 * (K_M : ℝ) * t_m + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖ ≤ C_step := by
        dsimp only [C_step]; gcongr
      exact (mul_le_mul hinv hC (by positivity) zero_le_two).trans_eq (by dsimp only [K_gr_max])
    have hM0_bd : ‖M (u 0)‖ ≤ (K_M : ℝ) * (cB * RB0') + ‖M 0‖ := by
      have hu0_n : ‖u 0‖ ≤ cB * RB0' := (norm_le_inv_sqrt_mul_posRpow_half hB hmB_pos hmB
        ⟨u 0, hu.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m)⟩).trans
        (mul_le_mul_of_nonneg_left (hB0.trans (le_max_left _ _)) (by positivity))
      have hlip := hM.dist_le_mul (u 0) 0; rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have htri := norm_add_le (M (u 0) - M 0) (M 0); rw [sub_add_cancel] at htri
      linarith [mul_le_mul_of_nonneg_left hu0_n (NNReal.coe_nonneg K_M)]
    have hsum_bd : (t_m / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖ ≤ t_bar * Rf' := by
      rw [← hτ_eq]
      have hcard : (Finset.Icc 1 (j - 1)).card ≤ m := by simp [Nat.card_Icc]; omega
      have hsum_le : ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖ ≤ (m : ℝ) * Rf' :=
        (Finset.sum_le_card_nsmul _ _ Rf' fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact (hf i hi.1 (by omega)).trans (le_max_left _ _)).trans (by
            rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hRf')
      have hmt_le : τ * (m : ℝ) ≤ t_bar := by
        dsimp only [t_m] at ht_m_le; linarith [mul_comm τ (m : ℝ)]
      exact (mul_le_mul_of_nonneg_left hsum_le hτ_pos.le).trans
        ((mul_le_mul_of_nonneg_right hmt_le hRf').trans_eq' (by ring))
    have hη_le : Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u 1
        (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le)
        (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m))
        (hu_tm.mem_posRpow_half_A hm.le) (hu_tm.mem_posRpow_half_A (Nat.zero_le m))) +
        2 * t_m * ‖M (u 0)‖ +
        2 * (t_m / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖ ≤ η_max := by
      dsimp only [η_max]
      have htm_M : 2 * t_m * ‖M (u 0)‖ ≤ 2 * t_bar * ((K_M : ℝ) * (cB * RB0') + ‖M 0‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht_m_le zero_le_two) hM0_bd (norm_nonneg _)
          (by positivity)
      linarith
    have hgp_le : gridPoint (t_m / (m : ℝ)) (j - 2) ≤ t_bar := by
      rw [gridPoint_def, ← hτ_eq]
      have hj2 : ((j - 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : j - 2 ≤ m)
      have hmt_le : (m : ℝ) * τ ≤ t_bar := ht_m_le
      exact (mul_le_mul_of_nonneg_right hj2 hτ_pos.le).trans hmt_le
    have hδj_le : Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u j
        (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hj)
        (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu_tm.mem_posRpow_half_A hj) (hu_tm.mem_posRpow_half_A (by omega))) ≤ E_max := by
      refine hgr_j.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity))
      · have hinv : (1 - t_m / (m : ℝ) * ‖N‖)⁻¹ ≤ 2 := by
          rw [← hτ_eq, inv_le_comm₀ h1τN_pos two_pos]; linarith
        have hs : 0 ≤ ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hη_nn : 0 ≤ Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u 1
            (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le)
            (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m))
            (hu_tm.mem_posRpow_half_A hm.le) (hu_tm.mem_posRpow_half_A (Nat.zero_le m))) +
            2 * t_m * ‖M (u 0)‖ +
            2 * (t_m / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖ := by positivity
        have h1 : (1 - t_m / (m : ℝ) * ‖N‖)⁻¹ *
            (Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u 1
              (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le)
              (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m))
              (hu_tm.mem_posRpow_half_A hm.le) (hu_tm.mem_posRpow_half_A (Nat.zero_le m))) +
              2 * t_m * ‖M (u 0)‖ +
              2 * (t_m / (m : ℝ)) * ∑ i ∈ Finset.Icc 1 (j - 1), ‖f i‖) ≤ 2 * η_max :=
          mul_le_mul hinv hη_le hη_nn zero_le_two
        have h2 : (1 - t_m / (m : ℝ) * ‖N‖)⁻¹ *
            (2 * (K_M : ℝ) * t_m + 2 * a₀ * b₀ * Real.sqrt (2 / a₂) + 2 * ‖N‖) *
            (t_m / (m : ℝ)) *
            Real.sqrt (discreteLyapunov A B ψ₁ ψ₃ a₂ (t_m / (m : ℝ)) u 1
              (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hm.le)
              (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (Nat.zero_le m))
              (hu_tm.mem_posRpow_half_A hm.le) (hu_tm.mem_posRpow_half_A (Nat.zero_le m))) ≤
            K_gr_max * t_bar * Δ₁ :=
          mul_le_mul (mul_le_mul hK_gr_le (hτ_eq ▸ hτ_le_tm.trans ht_m_le) (by positivity)
            (by positivity)) hδ1 (Real.sqrt_nonneg _) (by positivity)
        exact add_le_add h1 h2
      · exact mul_le_mul hK_gr_le hgp_le (by rw [gridPoint_def]; positivity) (by positivity)
    have hnorm_le : ‖B.posRpow (1 / 2) ⟨u j,
        hu.mem_posRpow_half_B hB hmB_pos hmB hj⟩‖ ≤ Real.sqrt (2 / a₂) * E_max := by
      have h1 := norm_posRpow_half_le_sqrt_discreteLyapunov (A := A) (B := B) (τ := t_m / (m : ℝ))
        ha₂ hψ₁_nn hψ₃_nn u j (hu_tm.mem_posRpow_half_B hB hmB_pos hmB hj)
        (hu_tm.mem_posRpow_half_B hB hmB_pos hmB (by omega))
        (hu_tm.mem_posRpow_half_A hj) (hu_tm.mem_posRpow_half_A (by omega))
      exact (congrArg norm (pmap_congr_arg (E := H) (f := B.posRpow (1 / 2)) rfl _ _)).trans_le
        (h1.trans (mul_le_mul_of_nonneg_left hδj_le (by positivity)))
    exact hnorm_le.trans ((le_max_left _ _).trans (by linarith))

/-- **Global multi-step existence of three-layer discrete solutions:** under the standing coercive
self-adjoint operator hierarchy $D(B) \subseteq D(A) \subseteq D(C)$, the domain equality
$D(A) = D(B^{1/2})$, $C^1$ nonnegative coefficients $\psi_1, \psi_2, \psi_3$ with monotone
$\psi_2$, Lipschitz $M$, and uniform initial/forcing bounds $(R_{d0}, R_{B0}, R_{B1}, R_f)$, there
exists a uniform step-size threshold $\tau_0 > 0$ (independent of $n$) such that for every $n > 1$
with $\tau = \bar{t} / n \le \tau_0$, any starting vectors $u_0, u_1 \in D(B)$ and forcing
$f : \mathbb{N} \to H$ satisfying the uniform bounds admit a full discrete solution
$u : \mathbb{N} \to H$ of `IsBallDiscreteSolution` with $u(0) = u_0$ and $u(1) = u_1$. -/
theorem exists_isBallDiscreteSolution_of_small_step {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H}
    {M : H → H} {K_M : ℝ≥0} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ} {a₁ a₂ t_bar : ℝ}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom_BA : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    (hdom_AC : A.domain ≤ C.domain) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hCA : ∀ v : A.domain, ‖C ⟨(v : H), hdom_AC v.2⟩‖ ≤ a₀ * ‖A v‖)
    (hdom_eq : A.domain = (B.posRpow (1 / 2)).domain) (hM : LipschitzWith K_M M)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ht_bar : 0 < t_bar)
    (hψ₁ : ContDiffOn ℝ 1 ψ₁ (Ici 0)) (hψ₁_nn : ∀ s ≥ 0, 0 ≤ ψ₁ s)
    (hψ₂ : ContDiffOn ℝ 1 ψ₂ (Ici 0)) (hψ₂_nn : ∀ s ≥ 0, 0 ≤ ψ₂ s)
    (hψ₂_mono : MonotoneOn ψ₂ (Ici 0))
    (hψ₃ : ContDiffOn ℝ 1 ψ₃ (Ici 0)) (hψ₃_nn : ∀ s ≥ 0, 0 ≤ ψ₃ s)
    (R_d0 R_B0 R_B1 R_f : ℝ) :
    ∃ τ₀ > 0, ∀ (n : ℕ), 1 < n →
      let τ : ℝ := t_bar / (n : ℝ)
      τ ≤ τ₀ →
      ∀ (u₀ u₁ : B.domain) (f : ℕ → H),
        ‖forwardDiff τ (fun k ↦ if k = 0 then (u₀ : H) else (u₁ : H)) 0‖ ≤ R_d0 →
        ‖B.posRpow (1 / 2) ⟨(u₀ : H), B.domain_le_posRpow_half hB hmB_pos hmB u₀.2⟩‖ ≤ R_B0 →
        ‖B.posRpow (1 / 2) ⟨(u₁ : H), B.domain_le_posRpow_half hB hmB_pos hmB u₁.2⟩‖ ≤ R_B1 →
        (∀ k, 1 ≤ k → k ≤ n - 1 → ‖f k‖ ≤ R_f) →
        ∃ u : ℕ → H, u 0 = (u₀ : H) ∧ u 1 = (u₁ : H) ∧
          IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f := by
  obtain ⟨R_unif, hR_unif, hB0_Ru, hB1_Ru, hprefix⟩ := prefix_uniform_posRpow_half_bound (N := N)
    hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hM ha₁ ha₂ ht_bar
    hψ₁.continuousOn hψ₁_nn hψ₂_mono hψ₃.continuousOn hψ₃_nn R_d0 R_B0 R_B1 R_f
  obtain ⟨τ₁, hτ₁, R_star, hR_star, hstep_unif⟩ := exists_unique_step_solution_uniform_of_small_step
    (N := N) hA hmA_pos hmA hB hmB_pos hmB hdom_BA hb₀ hAB hdom_AC ha₀ hCA hdom_eq hM ha₁ ha₂
    ht_bar hψ₁ hψ₁_nn hψ₂ hψ₂_nn hψ₃ hψ₃_nn R_unif R_f
  let τN_bd : ℝ := 1 / (2 * (‖N‖ + 1))
  let τ₀ : ℝ := min τ₁ τN_bd
  refine ⟨τ₀, lt_min hτ₁ (by positivity), fun n hn hτ_le u₀ u₁ f hd0 hB0 hB1 hf ↦ ?_⟩
  let τ : ℝ := t_bar / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hτ_pos : 0 < τ := div_pos ht_bar hn_pos
  have hτ_τ₁ : τ ≤ τ₁ := hτ_le.trans (min_le_left _ _)
  have hτN : τ * ‖N‖ ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * (‖N‖ + 1)) := hτ_le.trans (min_le_right _ _)
    calc τ * ‖N‖ ≤ (1 / (2 * (‖N‖ + 1))) * ‖N‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg N)
      _ ≤ (1 / (2 * (‖N‖ + 1))) * (‖N‖ + 1) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show (‖N‖ + 1 : ℝ) ≠ 0 by positivity]
  have hdom_A_Ah := A.domain_le_posRpow_half hA hmA_pos hmA
  have hstep_choice : ∀ (u_prev u_curr : B.domain) (f_k : H),
      ‖B.posRpow (1 / 2) ⟨(u_prev : H), B.domain_le_posRpow_half hB hmB_pos hmB u_prev.2⟩‖ ≤
        R_unif →
      ‖B.posRpow (1 / 2) ⟨(u_curr : H), B.domain_le_posRpow_half hB hmB_pos hmB u_curr.2⟩‖ ≤
        R_unif →
      ‖f_k‖ ≤ R_f →
      ∃ u_next : B.domain,
        IsPicardMidpointStep A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ hdom_BA hdom_AC hdom_A_Ah
          u_prev u_curr f_k u_next := by
    intro u_prev u_curr f_k hup huc hfk
    obtain ⟨u_next, -, hsol, -, -⟩ := hstep_unif hτ_pos hτ_τ₁ u_prev u_curr f_k hup huc hfk
    exact ⟨u_next, hsol⟩
  let nextFn : B.domain × B.domain × ℕ → B.domain := fun ⟨u_p, u_c, k⟩ ↦
    if h : ‖B.posRpow (1 / 2) ⟨(u_p : H), B.domain_le_posRpow_half hB hmB_pos hmB u_p.2⟩‖ ≤
          R_unif ∧
        ‖B.posRpow (1 / 2) ⟨(u_c : H), B.domain_le_posRpow_half hB hmB_pos hmB u_c.2⟩‖ ≤
          R_unif ∧
        ‖f k‖ ≤ R_f
    then (hstep_choice u_p u_c (f k) h.1 h.2.1 h.2.2).choose
    else 0
  let pairSeq : ℕ → B.domain × B.domain := Nat.rec (u₀, u₁) fun k p ↦
    (p.2, nextFn (p.1, p.2, k + 1))
  let uB : ℕ → B.domain := fun k ↦ (pairSeq k).1
  let u : ℕ → H := fun k ↦ (uB k : H)
  have hu0 : u 0 = (u₀ : H) := rfl
  have hu1 : u 1 = (u₁ : H) := rfl
  have hfd_eq : forwardDiff τ u 0 =
      forwardDiff τ (fun k ↦ if k = 0 then (u₀ : H) else (u₁ : H)) 0 := by
    rw [forwardDiff_def, forwardDiff_def, zero_add, hu0, hu1]; simp
  have hprefix_sol : ∀ m, 1 ≤ m → m ≤ n →
      ∃ hm_sol : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ m u f,
        ∀ j ≤ m, ‖B.posRpow (1 / 2) ⟨u j, B.domain_le_posRpow_half hB hmB_pos hmB (uB j).2⟩‖ ≤
          R_unif := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm_eq : m = 0
      · subst hm_eq
        have hu_sol1 : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ 1 u f :=
          IsBallDiscreteSolution.of_mem_domain_B hdom_BA hdom_AC hA hmA_pos hmA
            (fun j _ ↦ (uB j).2) fun k hk₁ hk₂ ↦ by omega
        refine ⟨hu_sol1, fun j hj ↦ ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
        · exact (pmap_congr_arg hu0 _ _ ▸ hB0).trans hB0_Ru
        · exact (pmap_congr_arg hu1 _ _ ▸ hB1).trans hB1_Ru
      · have hm1' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_eq
        obtain ⟨hm_sol, hm_bd⟩ := ih hm1' (by omega)
        have hm_le_n1 : m ≤ n - 1 := by omega
        have hcond : ‖B.posRpow (1 / 2) ⟨(uB (m - 1) : H),
              B.domain_le_posRpow_half hB hmB_pos hmB (uB (m - 1)).2⟩‖ ≤ R_unif ∧
            ‖B.posRpow (1 / 2) ⟨(uB m : H),
              B.domain_le_posRpow_half hB hmB_pos hmB (uB m).2⟩‖ ≤ R_unif ∧
            ‖f m‖ ≤ R_f :=
          ⟨hm_bd (m - 1) (by omega), hm_bd m le_rfl, hf m hm1' hm_le_n1⟩
        have huBm_step : uB (m + 1) = (hstep_choice (uB (m - 1)) (uB m) (f m)
            hcond.1 hcond.2.1 hcond.2.2).choose := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          change (pairSeq (m' + 2)).1 = _
          have h1 : (pairSeq (m' + 2)).1 = (pairSeq (m' + 1)).2 := rfl
          have h2 : (pairSeq (m' + 1)).2 = nextFn ((pairSeq m').1, (pairSeq m').2, m' + 1) := rfl
          have h3 : (pairSeq m').2 = (pairSeq (m' + 1)).1 := rfl
          rw [h1, h2, h3]; dsimp only [nextFn]
          have hcond' :
              ‖B.posRpow (1 / 2) ⟨((pairSeq m').1 : H),
                  B.domain_le_posRpow_half hB hmB_pos hmB (pairSeq m').1.2⟩‖ ≤ R_unif ∧
                ‖B.posRpow (1 / 2) ⟨((pairSeq (m' + 1)).1 : H),
                  B.domain_le_posRpow_half hB hmB_pos hmB (pairSeq (m' + 1)).1.2⟩‖ ≤ R_unif ∧
                ‖f (m' + 1)‖ ≤ R_f := by
            simpa [uB, Nat.add_sub_cancel] using hcond
          simp only [hcond']; rfl
        have hstep_mid := (hstep_choice (uB (m - 1)) (uB m) (f m)
          hcond.1 hcond.2.1 hcond.2.2).choose_spec
        have hsol_m := discrete_step_of_isPicardMidpointStep hτ_pos.ne' hdom_BA hdom_AC hdom_A_Ah u
          m (f m) (uB (m - 1)) (uB m)
          (hstep_choice (uB (m - 1)) (uB m) (f m) hcond.1 hcond.2.1 hcond.2.2).choose
          rfl rfl (congrArg Subtype.val huBm_step).symm hstep_mid
        have hu_sol_succ : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ (m + 1) u f := by
          refine IsBallDiscreteSolution.of_mem_domain_B hdom_BA hdom_AC hA hmA_pos hmA
            (fun j _ ↦ (uB j).2) fun k hk₁ hk₂ ↦ ?_
          have hk_le : k ≤ m := by omega
          rcases Nat.lt_or_eq_of_le hk_le with h_lt | rfl
          · exact hm_sol.step_eq (fun j hj ↦ hm_sol.mem_domain_B hj)
              (fun j hj ↦ hm_sol.mem_domain_A hj) (fun j hj ↦ hm_sol.mem_posRpow_half_A hj)
              (fun j hj ↦ hm_sol.mem_domain_C hj) hk₁ (by omega)
          · exact hsol_m
        refine ⟨hu_sol_succ, fun j hj ↦ ?_⟩
        have hle := hprefix (by omega : 1 < m + 1) hm2 hτN u f hu_sol_succ
          (by rw [hfd_eq]; exact hd0) (by simpa [hu0] using hB0) (by simpa [hu1] using hB1)
          (fun k hk₁ hk₂ ↦ hf k hk₁ (by omega)) j hj
        exact (congrArg norm (pmap_congr_arg (E := H) (f := B.posRpow (1 / 2))
          rfl _ _)).trans_le hle
  obtain ⟨hu_sol, -⟩ := hprefix_sol n hn.le le_rfl
  exact ⟨u, hu0, hu1, hu_sol⟩

end DiscreteSolvability

/-! ### 2. Large-Step Divergence Counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section LargeStepCounterexample

/-- On the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ with unbounded
coercive self-adjoint operators $A = \mathrm{natLinShiftDiag}$ and $B = \mathrm{natSqShiftDiag}$
satisfying $D(A) = D(B^{1/2})$, dropping the step-size smallness requirement on $\tau$ allows a
discrete solution satisfying all standing operator, domain, regularity, and monotonicity
assumptions whose Picard iteration error grows exponentially:
$\|B^{1/2}(v_2 - v_2^{(m)})\| = 2^m / 2 \to +\infty$ as $m \to \infty$. -/
theorem exists_divergent_picardIter_of_large_step :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : H →ₗ.[ℝ] H := natLinShiftDiag
    let B : H →ₗ.[ℝ] H := natSqShiftDiag
    let C : H →ₗ.[ℝ] H := natLinShiftDiag
    let N : H →L[ℝ] H := (8 : ℝ) • ContinuousLinearMap.id ℝ H
    let M : H → H := fun _ ↦ 0
    let ψ : ℝ → ℝ := fun _ ↦ 0
    let t_bar : ℝ := 2
    let n : ℕ := 2
    let τ : ℝ := t_bar / (n : ℝ)
    let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    let u : ℕ → H := fun k ↦ if k = 2 then e₀ else 0
    let f : ℕ → H := fun _ ↦ (6 : ℝ) • e₀
    ¬ FiniteDimensional ℝ H ∧
      IsSelfAdjoint A ∧ A.HasLowerBound 1 ∧ IsSelfAdjoint B ∧ B.HasLowerBound 1 ∧
      B.domain < A.domain ∧ A.domain ≠ ⊤ ∧ A.domain = (B.posRpow (1 / 2)).domain ∧
      (∀ v : B.domain,
        ‖A ⟨(v : H), natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le v.2⟩‖ ^ 2 ≤
          (1 : ℝ) ^ 2 * ⟪(v : H), B v⟫_ℝ) ∧
      A.domain ≤ C.domain ∧ (∀ v : A.domain, ‖C v‖ ≤ 1 * ‖A v‖) ∧
      LipschitzWith 0 M ∧ ContDiffOn ℝ 2 ψ (Ici 0) ∧
      (∀ s ≥ 0, 0 ≤ ψ s) ∧ MonotoneOn ψ (Ici 0) ∧
      ∃ hu : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u f,
        let u_prev : B.domain := ⟨u 0, hu.mem_domain_B (by omega)⟩
        let u_curr : B.domain := ⟨u 1, hu.mem_domain_B (by omega)⟩
        let v_seq := picardIterSeq A B C N M ψ ψ ψ 1 1 τ
          natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le le_rfl
          (A.domain_le_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
            hasLowerBound_natLinShiftDiag) u_prev u_curr (f 1)
        ∃ hvB : ∀ m, v_seq m ∈ B.domain,
          let Z : ℕ → H := fun m ↦ B.posRpow (1 / 2) ⟨symAvg u 1 - v_seq m,
            (B.posRpow (1 / 2)).domain.sub_mem
              (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
                hasLowerBound_natSqShiftDiag
                (symAvg_mem (hu.mem_domain_B (by omega)) (hu.mem_domain_B (by omega))))
              (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
                hasLowerBound_natSqShiftDiag (hvB m))⟩
          (∀ m, ‖Z m‖ = (2 : ℝ) ^ m / 2) ∧
            Tendsto (fun m ↦ ‖Z m‖) atTop atTop := by
  intro H A B C N M ψ t_bar n τ e₀ u f
  have hτ_eq : τ = 1 := by dsimp only [τ, t_bar, n]; norm_num
  have hdom_BA : B.domain ≤ A.domain := natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le
  have hAB : ∀ v : B.domain, ‖A ⟨(v : H), hdom_BA v.2⟩‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ⟪(v : H), B v⟫_ℝ :=
    fun v ↦ by rw [one_pow, one_mul, norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag v]
  have he₀_B : e₀ ∈ B.domain := single_mem_natSqShiftDiag_domain 0
  have hBe₀ : B ⟨e₀, he₀_B⟩ = e₀ := by
    have h := natSqShiftDiag_single 0; simpa [B, e₀] using h
  have he₀_Bh : e₀ ∈ (B.posRpow (1 / 2)).domain := single_mem_natSqShiftDiag_posRpow_half_domain 0
  have hBhe₀ : B.posRpow (1 / 2) ⟨e₀, he₀_Bh⟩ = e₀ := by
    have h := posRpow_half_natSqShiftDiag_single 0; simpa [B, e₀] using h
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have huB : ∀ k ≤ n, u k ∈ B.domain := fun k _ ↦ by
    dsimp only [u]; split_ifs
    · exact he₀_B
    · exact B.domain.zero_mem
  have hu_sol : IsBallDiscreteSolution A B C N M ψ ψ ψ 1 1 τ n u f := by
    refine IsBallDiscreteSolution.of_mem_domain_B hdom_BA le_rfl isSelfAdjoint_natLinShiftDiag
      zero_lt_one hasLowerBound_natLinShiftDiag huB fun k hk₁ hk₂ ↦ ?_
    have hk_eq : k = 1 := by omega
    subst hk_eq; dsimp only [ψ, M, f]
    have hsd : secondDiff τ u 1 = e₀ := by
      rw [secondDiff_def, hτ_eq]; dsimp only [u]; simp
    have hcd : centralDiff τ u 1 = (1 / 2 : ℝ) • e₀ := by
      rw [centralDiff_def, hτ_eq]; dsimp only [u]; simp
    have hsa : symAvg u 1 = (1 / 2 : ℝ) • e₀ := by
      rw [symAvg_def]; dsimp only [u]; simp
    have hB_cd : B ⟨centralDiff τ u 1, centralDiff_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ =
        (1 / 2 : ℝ) • e₀ := by
      rw [show (⟨centralDiff τ u 1, _⟩ : B.domain) = (1 / 2 : ℝ) • ⟨e₀, he₀_B⟩ from
        Subtype.ext hcd, B.map_smul, hBe₀]
    have hB_sa : B ⟨symAvg u 1, symAvg_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ =
        (1 / 2 : ℝ) • e₀ := by
      rw [show (⟨symAvg u 1, _⟩ : B.domain) = (1 / 2 : ℝ) • ⟨e₀, he₀_B⟩ from
        Subtype.ext hsa, B.map_smul, hBe₀]
    have hC0 : C ⟨u 1, hdom_BA (huB 1 (by omega))⟩ = 0 := by
      rw [show (⟨u 1, hdom_BA (huB 1 (by omega))⟩ : C.domain) = 0 from Subtype.ext (by simp [u]),
        C.map_zero]
    rw [hsd, hB_cd, hB_sa, hcd, hC0, integralMean_const, integralMean_const]
    change e₀ + (1 : ℝ) • ((1 / 2 : ℝ) • e₀) + (1 : ℝ) • ((1 / 2 : ℝ) • e₀) + (0 : ℝ) • _ +
      ((0 - 0) / (2 * τ)) • _ + (0 : ℝ) • _ + 0 + ((8 : ℝ) • ((1 / 2 : ℝ) • e₀)) + 0 = (6 : ℝ) • e₀
    module
  refine ⟨not_finiteDimensional_lp_two_real, isSelfAdjoint_natLinShiftDiag,
    hasLowerBound_natLinShiftDiag, isSelfAdjoint_natSqShiftDiag, hasLowerBound_natSqShiftDiag,
    natSqShiftDiag_domain_lt_natLinShiftDiag_domain, natLinShiftDiag_domain_ne_top,
    natLinShiftDiag_domain_eq_posRpow_half, hAB, le_rfl, fun v ↦ by rw [one_mul],
    LipschitzWith.const 0, contDiffOn_const, fun _ _ ↦ le_rfl, monotoneOn_const, hu_sol, ?_⟩
  let u_prev : B.domain := ⟨u 0, hu_sol.mem_domain_B (by omega)⟩
  let u_curr : B.domain := ⟨u 1, hu_sol.mem_domain_B (by omega)⟩
  have hdom_A_Ah := A.domain_le_posRpow_half isSelfAdjoint_natLinShiftDiag zero_lt_one
    hasLowerBound_natLinShiftDiag
  have hβ : 0 < τ * (1 + τ * 1) := by rw [hτ_eq]; norm_num
  have hvB := (existsUnique_isPicardIterSeq N M isSelfAdjoint_natLinShiftDiag zero_lt_one
    hasLowerBound_natLinShiftDiag isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag hdom_BA zero_le_one hAB le_rfl hdom_A_Ah continuousOn_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) continuousOn_const (fun _ _ ↦ le_rfl)
    (by rw [hτ_eq]; exact zero_lt_one) hβ u_prev u_curr (f 1)).1
  have hTinv_e₀ : ∀ d : ℝ, picardStepInv A B 2 2 0 (d • e₀) = (d / 4) • e₀ := fun d ↦ by
    let w : B.domain := ⟨(d / 4) • e₀, B.domain.smul_mem _ he₀_B⟩
    have hTw : picardStepOp A B hdom_BA 2 2 0 ⟨(w : H), mem_picardStepOp_domain hdom_BA 2 2 0 w.2⟩ =
        d • e₀ := by
      rw [picardStepOp_apply A B hdom_BA 2 2 0 _ w.2]
      have hBw : B w = (d / 4) • e₀ := by
        rw [show w = (d / 4) • ⟨e₀, he₀_B⟩ from Subtype.ext rfl, B.map_smul, hBe₀]
      rw [hBw, zero_smul, add_zero]; dsimp only [w]; module
    have hleft := ((isSelfAdjoint_and_picardStepInv_spec isSelfAdjoint_natLinShiftDiag zero_lt_one
      hasLowerBound_natLinShiftDiag isSelfAdjoint_natSqShiftDiag zero_lt_one
      hasLowerBound_natSqShiftDiag hdom_BA zero_le_one hAB two_pos two_pos le_rfl).2.2.2.2.2 w).1
    rw [hTw] at hleft; exact hleft
  have hv_form : ∀ m, picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA le_rfl hdom_A_Ah u_prev u_curr
      (f 1) m = ((1 - (-2 : ℝ) ^ m) / 2) • e₀ := fun m ↦ by
    induction m with
    | zero =>
      rw [picardIterSeq_def, Function.iterate_zero_apply]
      have h0 : (u_curr : H) = 0 := rfl; have h1 : (u_prev : H) = 0 := rfl
      rw [h0, h1]; simp
    | succ m ih =>
      rw [picardIterSeq_def, Function.iterate_succ_apply', ← picardIterSeq_def, ih]
      have hmemA : ((1 - (-2 : ℝ) ^ m) / 2) • e₀ ∈ A.domain :=
        A.domain.smul_mem _ (hdom_BA he₀_B)
      rw [picardIterStep_def]; simp only [hmemA, ↓reduceDIte]
      have hα_val : picardAlpha ψ τ (u_prev : H) (((1 - (-2 : ℝ) ^ m) / 2) • e₀) = 2 := by
        rw [picardAlpha_def, integralMean_const]; ring
      have hβ_val : τ * (1 + τ * 1) = 2 := by rw [hτ_eq]; norm_num
      have hγ_val : picardGamma A ψ ψ τ ⟨(u_prev : H), hdom_A_Ah (hdom_BA u_prev.2)⟩
          ⟨((1 - (-2 : ℝ) ^ m) / 2) • e₀, hdom_A_Ah hmemA⟩ = 0 := by
        rw [picardGamma_def]; dsimp only [ψ]; rw [integralMean_const]; ring
      have hrhs_val : ((1 / 2 : ℝ) * τ * ψ 0) • A ⟨_, hmemA⟩ -
          τ • N (((1 - (-2 : ℝ) ^ m) / 2) • e₀) +
          picardRhsVec B C N M 1 τ u_prev ⟨(u_curr : H), hdom_BA u_curr.2⟩ (f 1) =
          (2 + 4 * (-2 : ℝ) ^ m) • e₀ := by
        dsimp only [ψ, M, f]; rw [picardRhsVec_def, hτ_eq]
        have hBu : B u_prev = 0 := by
          rw [show u_prev = 0 from Subtype.ext rfl, B.map_zero]
        have hCu : C ⟨(u_curr : H), hdom_BA u_curr.2⟩ = 0 := by
          rw [show (⟨(u_curr : H), hdom_BA u_curr.2⟩ : C.domain) = 0 from Subtype.ext rfl,
            C.map_zero]
        have hu0 : (u_prev : H) = 0 := rfl; have hu1 : (u_curr : H) = 0 := rfl
        rw [hBu, hCu, hu0, hu1, _root_.map_zero]
        simp only [mul_zero, zero_smul, zero_sub, sub_zero, add_zero, smul_zero, one_smul]
        change -(N (((1 - (-2 : ℝ) ^ m) / 2) • e₀)) + (6 : ℝ) • e₀ = (2 + 4 * (-2 : ℝ) ^ m) • e₀
        change -((8 : ℝ) • (((1 - (-2 : ℝ) ^ m) / 2) • e₀)) + (6 : ℝ) • e₀ =
          (2 + 4 * (-2 : ℝ) ^ m) • e₀
        module
      rw [hα_val, hβ_val, hγ_val, hrhs_val, hTinv_e₀]
      congr 1; ring
  have hZ_norm : ∀ m, ‖B.posRpow (1 / 2) ⟨symAvg u 1 - picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA
      le_rfl hdom_A_Ah u_prev u_curr (f 1) m, (B.posRpow (1 / 2)).domain.sub_mem
        (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag
          (symAvg_mem (hu_sol.mem_domain_B (by omega)) (hu_sol.mem_domain_B (by omega))))
        (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag (hvB m))⟩‖ = (2 : ℝ) ^ m / 2 := fun m ↦ by
    have hdiff : symAvg u 1 - picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA le_rfl hdom_A_Ah u_prev
        u_curr (f 1) m = (((-2 : ℝ) ^ m) / 2) • e₀ := by
      have hsa : symAvg u 1 = (1 / 2 : ℝ) • e₀ := by rw [symAvg_def]; dsimp only [u]; simp
      rw [hv_form m, hsa]; module
    have hmem_sub : symAvg u 1 - picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA le_rfl hdom_A_Ah
        u_prev u_curr (f 1) m ∈ (B.posRpow (1 / 2)).domain :=
      (B.posRpow (1 / 2)).domain.sub_mem
        (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag
          (symAvg_mem (hu_sol.mem_domain_B (by omega)) (hu_sol.mem_domain_B (by omega))))
        (B.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
          hasLowerBound_natSqShiftDiag (hvB m))
    have hsub : (⟨symAvg u 1 - picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA le_rfl hdom_A_Ah u_prev
          u_curr (f 1) m, hmem_sub⟩ : (B.posRpow (1 / 2)).domain) =
        (((-2 : ℝ) ^ m) / 2) • ⟨e₀, he₀_Bh⟩ := Subtype.ext hdiff
    rw [hsub, (B.posRpow (1 / 2)).map_smul, hBhe₀, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      abs_div, abs_pow, abs_neg, abs_of_pos two_pos]
  refine ⟨hvB, hZ_norm, ?_⟩
  rw [show (fun m ↦ ‖B.posRpow (1 / 2) ⟨symAvg u 1 - picardIterSeq A B C N M ψ ψ ψ 1 1 τ hdom_BA
      le_rfl hdom_A_Ah u_prev u_curr (f 1) m, _⟩‖) = fun m ↦ (2 : ℝ) ^ m / 2 from funext hZ_norm]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const two_pos

end LargeStepCounterexample

end Papers.arxiv_2201_12345

end
