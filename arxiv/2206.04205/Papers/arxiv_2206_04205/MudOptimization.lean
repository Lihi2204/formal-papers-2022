module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Li, Wanming Hao, Fuhui Zhou, Shouyi
   Yang, Naofal Al-Dhahir, "Min-Max Latency Optimization for IRS-aided Cell-Free Mobile Edge
   Computing Systems", arXiv:2206.04205 (v1), https://arxiv.org/abs/2206.04205. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2206_04205.SystemModel

import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Multi-User Detection (MUD) Matrix Optimization via Bisection and SOCP

This module formalizes Section III-B1 of *Min-Max Latency Optimization for IRS-aided Cell-Free
Mobile Edge Computing Systems* (`arXiv:2206.04205v1`), establishing:
1. Subproblems `P3`, `P3.1`, and `P3.2` with domain positivity guards preventing division by
   zero, together with bisection feasibility monotonicity (`t₁ ≤ t₂`) and lower-boundedness.
2. Equivalence (`eq1`) between the edge-latency constraint `D_k^e ≤ t` and the quadratic SINR
   inequality for given positive system parameters and `t_{c,k} < t`.
3. Phase-rotation invariance (`eq2`): any MUD vector `w_k` with `‖w_k‖^2 ≤ 1` can be phase-rotated
   to make `⟪w_k', h_k⟫_ℂ` real and non-negative while preserving all interference powers and norm.
4. Exact equivalence (`eq3` / `OptH`) between `P3.2` and the convex second-order cone program
   (SOCP) `P3.3`, together with convexity of the `P3.3` feasible set (`isConvex_feasibleP3_3`).

## Main declarations
- `IsFeasibleP3`, `IsFeasibleP3_1`, `IsFeasibleP3_2`, `isFeasibleP3_1_iff_p3_2`: MUD subproblem
  formulations with positive-rate and positive-CPU domain guards (`0 < ℓ k → 0 < R_k ∧ 0 < f_e k`)
  and `P3 ↔ P3.1` / `P3.1 ↔ P3.2` equivalences.
- `isFeasibleP3_2_mono`, `p3_2_feasible_bddBelow`, `p3_2_feasible_of_gt_sInf`,
  `not_p3_2_feasible_of_lt_sInf`: bisection soundness over `t`.
- `quad_sinr_imp_edgeLatency_le`, `edgeLatency_le_iff_quad_sinr`: quadratic SINR equivalence
  (`eq1`) automatically implying `⟪w k, h_k⟫_ℂ ≠ 0`.
- `exists_phase_rotated_mud_nonneg_real`: phase-rotation invariance (`eq2`).
- `socpResidualVec`, `norm_sq_socpResidualVec`, `IsFeasibleP3_3`, `isConvex_feasibleP3_3`,
  `isFeasibleP3_2_iff_p3_3_socp`: exact convexity and unconditional equivalence between `P3.2`
  and the SOCP `P3.3` (`eq3` / `OptH`).

## Source correspondence
- `main.tex` Section III-B (`OptE`, lines 313–320): subproblem `P3`.
- `main.tex` Section III-B1 (`OptF`, `OptG`, `eq1`, `eq2`, `eq3`, `OptH`, lines 324–377):
  MUD matrix optimization via bisection and SOCP.

## Formalization Notes
- `main.tex` lines 357 and 369 write `\mathbf{A}^H \mathbf{e}_k` for the vector whose `j`-th
  entry is `\sqrt{p_t} \mathbf{w}_k^H (\mathbf{h}_{d,j} + \mathbf{G} \mathbf{\Theta}
  \mathbf{h}_{r,j})`; under `(j, k)` indexing of `\mathbf{A}` (`main.tex` line 355), this is the
  `k`-th column `\mathbf{A} \mathbf{e}_k` rather than `\mathbf{A}^H \mathbf{e}_k`.
- `main.tex` lines 357 and 368 omit the `\sqrt{p_t}` factor on the left-hand side of `eq3` and
  `OptH` while keeping `\sqrt{p_t}` inside the entries of `\mathbf{A}` on the right-hand side.
- `main.tex` lines 357 and 369 abbreviate `t_{c,k}` as `t_c` and `\sigma` as `\sigma_k`; we
  retain per-WD `t_{c,k} = \ell_k c_k / f_k^e` and common noise standard deviation `\sigma`.
-/

public section

namespace Papers.arxiv_2206_04205

open scoped InnerProductSpace Matrix ComplexConjugate

section MudSubproblems

/-- Joint constraint set of subproblem `P3` (`OptE1`–`OptE3`) for fixed `(ℓ, f^e)`, guarding
`0 < achievableRate ... ∧ 0 < f_e k` whenever `0 < ℓ k`. -/
def IsFeasibleP3 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) : Prop :=
  IsValidPhaseShifts θ ∧ IsValidMudMatrix w ∧
    (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
    ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (c k) (f_e k) (ℓ k) ≤ t

theorem isFeasibleP3_def {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ t ↔
      IsValidPhaseShifts θ ∧ IsValidMudMatrix w ∧
        (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
        ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
  unfold IsFeasibleP3
  rfl

/-- Bridge from `P1` to `P3`: fixing `(ℓ, f_e)` inside `IsFeasibleP1` directly gives
`IsFeasibleP3` at the same `(w, θ, t)`. -/
theorem isFeasibleP1_imp_p3 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (L : Fin K → ℕ) (c f_l : Fin K → ℝ) (f_total_e : ℝ)
    (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (h_p1 : IsFeasibleP1 B_bw P_t σ_sq h_d G_bs h_r L c f_l f_total_e ℓ f_e w θ t) :
    IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ t := by
  rw [isFeasibleP1_def, isFeasibleP0_def] at h_p1
  rw [isFeasibleP3_def]
  refine ⟨h_p1.1.1, h_p1.1.2.2.2.2.1, h_p1.1.2.2.2.2.2, fun k => ?_⟩
  have hk := h_p1.2 k
  rw [overallLatency_def] at hk
  exact (le_max_right _ _).trans hk

/-- Joint constraint set of subproblem `P3.1` (`OptF1`–`OptF2`) for fixed `(ℓ, f^e, θ)`,
guarding `0 < achievableRate ... ∧ 0 < f_e k` whenever `0 < ℓ k`. -/
def IsFeasibleP3_1 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (t : ℝ) : Prop :=
  IsValidMudMatrix w ∧
    (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
    ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (c k) (f_e k) (ℓ k) ≤ t

theorem isFeasibleP3_1_def {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (t : ℝ) :
    IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ w t ↔
      IsValidMudMatrix w ∧
        (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
        ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
  unfold IsFeasibleP3_1
  rfl

/-- Bridge between `P3` and `P3.1` (`main.tex` lines 325–332). -/
theorem isFeasibleP3_iff_validPhase_and_p3_1 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    IsFeasibleP3 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e w θ t ↔
      IsValidPhaseShifts θ ∧
        IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ w t := by
  rw [isFeasibleP3_def, isFeasibleP3_1_def]

/-- Feasibility-check constraint set `P3.2` (`OptG1`) for fixed `(ℓ, f^e, θ, t)`,
guarding `0 < achievableRate ... ∧ 0 < f_e k` whenever `0 < ℓ k`. -/
def IsFeasibleP3_2 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) : Prop :=
  IsValidMudMatrix w ∧
    (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
    ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
      (c k) (f_e k) (ℓ k) ≤ t

theorem isFeasibleP3_2_def {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) :
    IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w ↔
      IsValidMudMatrix w ∧
        (∀ k, 0 < ℓ k → 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧ 0 < f_e k) ∧
        ∀ k, edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
  unfold IsFeasibleP3_2
  rfl

/-- Monotonicity of `P3.2` feasibility in the target latency `t` (`main.tex` line 341). -/
theorem isFeasibleP3_2_mono {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    (h_feas : IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t₁ w) :
    IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t₂ w := by
  rw [isFeasibleP3_2_def] at h_feas ⊢
  exact ⟨h_feas.1, h_feas.2.1, fun k => le_trans (h_feas.2.2 k) ht⟩

/-- Pointwise feasibility equivalence between `P3.1` and `P3.2` (`main.tex` lines 334–341). -/
theorem isFeasibleP3_1_iff_p3_2 {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (t : ℝ) :
    IsFeasibleP3_1 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ w t ↔
      IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w :=
  Iff.rfl

/-- Lower bound for the feasible target latency set of `P3.2` when `K ≥ 1`. -/
theorem p3_2_feasible_bddBelow {K I B M N : ℕ} [Nonempty (Fin K)]
    {B_bw P_t σ_sq : ℝ} (hB : 0 ≤ B_bw) (hP : 0 ≤ P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    {c : Fin K → ℝ} (ℓ : Fin K → ℕ) {f_e : Fin K → ℝ}
    (hc : ∀ k, 0 ≤ c k) (hfe : ∀ k, 0 ≤ f_e k)
    (θ : Fin I → Fin N → ℝ) :
    BddBelow {t : ℝ | ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w} := by
  refine ⟨0, ?_⟩
  rintro t ⟨w, hw⟩
  obtain ⟨k₀⟩ := ‹Nonempty (Fin K)›
  have hlat := ((isFeasibleP3_2_def ..).mp hw).2.2 k₀
  have hnonneg :
      0 ≤ edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k₀)
        (c k₀) (f_e k₀) (ℓ k₀) :=
    edgeLatency_nonneg (achievableRate_nonneg hB hP hσ h_d G_bs h_r θ w k₀)
      (hc k₀) (hfe k₀) (Nat.cast_nonneg _)
  exact hnonneg.trans hlat

/-- Bisection threshold property for `P3.2`: any `t` strictly above the optimal `P3.1` latency
is feasible for `P3.2` (`main.tex` line 341). -/
theorem p3_2_feasible_of_gt_sInf {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ)
    (h_ne : {t : ℝ | ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w}.Nonempty)
    {t : ℝ}
    (ht : sInf {t : ℝ | ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w} < t) :
    ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w := by
  rcases exists_lt_of_csInf_lt h_ne ht with ⟨t', ⟨w, hw⟩, ht'⟩
  exact ⟨w, isFeasibleP3_2_mono B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ ht'.le hw⟩

/-- Bisection infeasibility below the infimum of feasible `P3.2` latencies (`main.tex` line 341). -/
theorem not_p3_2_feasible_of_lt_sInf {K I B M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ)
    (h_bdd : BddBelow {t : ℝ | ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w})
    {t : ℝ}
    (ht : t < sInf {t : ℝ | ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w}) :
    ¬ ∃ w, IsFeasibleP3_2 B_bw P_t σ_sq h_d G_bs h_r c ℓ f_e θ t w := by
  intro h_ex
  exact not_lt_of_ge (csInf_le h_bdd h_ex) ht

end MudSubproblems

section QuadraticSinrAndPhaseRotation

private lemma sum_receivedSignalPower_add_noise {K B I M N : ℕ}
    (P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (k : Fin K) :
    P_t * ∑ j : Fin K,
        ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq =
      receivedSignalPower P_t h_d G_bs h_r θ w k k +
        interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k := by
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    interferenceNoisePower_def, receivedSignalPower_def]
  simp only [receivedSignalPower_def]
  ring

/-- Positive achievable rate implies nonzero desired signal inner product. -/
theorem inner_ne_zero_of_achievableRate_pos {K B I M N : ℕ}
    (B_bw P_t σ_sq : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) (k : Fin K)
    (hR : 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k) :
    ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ ≠ 0 := by
  intro hz
  rw [achievableRate_def, sinr_def, receivedSignalPower_def, hz, norm_zero, zero_pow two_ne_zero,
    mul_zero, zero_div, add_zero, Real.logb_one, mul_zero] at hR
  exact lt_irrefl 0 hR

/-- Sufficient quadratic SINR condition (`eq1`) implying both `0 < achievableRate` and `D_k^e ≤ t`.
-/
theorem quad_sinr_imp_edgeLatency_le {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (k : Fin K) {t : ℝ}
    (hℓ : 0 < ℓ k)
    (ht : (ℓ k : ℝ) * c k / f_e k < t)
    (h_quad :
      (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
        (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
        (P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2) ≥
      P_t * ∑ j : Fin K,
        ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq) :
    0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧
      edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
        (c k) (f_e k) (ℓ k) ≤ t := by
  set t_c := (ℓ k : ℝ) * c k / f_e k
  set τ := (ℓ k : ℝ) / (B_bw * (t - t_c))
  set S_k := receivedSignalPower P_t h_d G_bs h_r θ w k k
  set I_k := interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k
  have hℓ_pos : (0 : ℝ) < (ℓ k : ℝ) := Nat.cast_pos.mpr hℓ
  have hτ_pos : 0 < τ := div_pos hℓ_pos (mul_pos hB (sub_pos.mpr ht))
  have h2τ_gt : 1 < (2 : ℝ) ^ τ := Real.one_lt_rpow (by norm_num) hτ_pos
  have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr h2τ_gt
  have hI_pos : 0 < I_k := interferenceNoisePower_pos hP.le hσ h_d G_bs h_r θ w k
  have hS_def :
      S_k = P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2 :=
    receivedSignalPower_def P_t h_d G_bs h_r θ w k k
  rw [sum_receivedSignalPower_add_noise, ← hS_def] at h_quad
  have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := by
    have hmul : (1 + 1 / ((2 : ℝ) ^ τ - 1)) * S_k = S_k + S_k / ((2 : ℝ) ^ τ - 1) := by ring
    linarith
  have h2 : ((2 : ℝ) ^ τ - 1) * I_k ≤ S_k := (le_div_iff₀' hα_pos).mp h1
  have h3 : (2 : ℝ) ^ τ - 1 ≤ sinr P_t σ_sq h_d G_bs h_r θ w k := by
    rw [sinr_def]
    exact (le_div_iff₀ hI_pos).mpr h2
  have h4 : (2 : ℝ) ^ τ ≤ 1 + sinr P_t σ_sq h_d G_bs h_r θ w k := by linarith
  have hγ_nonneg : 0 ≤ sinr P_t σ_sq h_d G_bs h_r θ w k :=
    sinr_nonneg hP.le hσ h_d G_bs h_r θ w k
  have h5 : τ ≤ Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr h4
  have hR_pos : 0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k := by
    rw [achievableRate_def]
    exact mul_pos hB (lt_of_lt_of_le hτ_pos h5)
  have h6 : (ℓ k : ℝ) ≤ achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k * (t - t_c) := by
    rw [achievableRate_def]
    have hmul := mul_le_mul_of_nonneg_left h5 (mul_pos hB (sub_pos.mpr ht)).le
    have hsimp : B_bw * (t - t_c) * τ = (ℓ k : ℝ) := by
      dsimp only [τ]
      field_simp [(mul_pos hB (sub_pos.mpr ht)).ne']
    linarith
  refine ⟨hR_pos, ?_⟩
  rw [edgeLatency_def]
  have hdiv : (ℓ k : ℝ) / achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ≤ t - t_c := by
    rw [div_le_iff₀ hR_pos]
    linarith
  linarith

/-- Exact equivalence (`eq1`, `main.tex` lines 344–347) between `(0 < R_k ∧ D_k^e ≤ t)` and the
quadratic SINR inequality under guarded positive parameters (`0 < ℓ k`, `t_{c,k} < t`). -/
theorem edgeLatency_le_iff_quad_sinr {K B I M N : ℕ}
    {B_bw P_t σ_sq : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : 0 < σ_sq)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (k : Fin K) {t : ℝ}
    (hℓ : 0 < ℓ k)
    (ht : (ℓ k : ℝ) * c k / f_e k < t) :
    (0 < achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ∧
      edgeLatency (achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k)
        (c k) (f_e k) (ℓ k) ≤ t) ↔
    (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
      (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
      (P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2) ≥
    P_t * ∑ j : Fin K,
      ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ_sq := by
  refine ⟨fun ⟨hR_pos, h_lat⟩ => ?_,
    quad_sinr_imp_edgeLatency_le hB hP hσ h_d G_bs h_r θ w c ℓ f_e k hℓ ht⟩
  have hw_k : ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ ≠ 0 :=
    inner_ne_zero_of_achievableRate_pos B_bw P_t σ_sq h_d G_bs h_r θ w k hR_pos
  set t_c := (ℓ k : ℝ) * c k / f_e k
  set τ := (ℓ k : ℝ) / (B_bw * (t - t_c))
  set S_k := receivedSignalPower P_t h_d G_bs h_r θ w k k
  set I_k := interferenceNoisePower P_t σ_sq h_d G_bs h_r θ w k
  have hℓ_pos : (0 : ℝ) < (ℓ k : ℝ) := Nat.cast_pos.mpr hℓ
  have hτ_pos : 0 < τ := div_pos hℓ_pos (mul_pos hB (sub_pos.mpr ht))
  have h2τ_gt : 1 < (2 : ℝ) ^ τ := Real.one_lt_rpow (by norm_num) hτ_pos
  have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr h2τ_gt
  have hI_pos : 0 < I_k := interferenceNoisePower_pos hP.le hσ h_d G_bs h_r θ w k
  have hS_pos : 0 < S_k := by
    dsimp only [S_k]
    rw [receivedSignalPower_def]
    exact mul_pos hP (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw_k))
  have hγ_pos : 0 < sinr P_t σ_sq h_d G_bs h_r θ w k := by
    rw [sinr_def]
    exact div_pos hS_pos hI_pos
  rw [edgeLatency_def] at h_lat
  have hdiv : (ℓ k : ℝ) / achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k ≤ t - t_c := by linarith
  have hmul : (ℓ k : ℝ) ≤ (t - t_c) * achievableRate B_bw P_t σ_sq h_d G_bs h_r θ w k :=
    (div_le_iff₀ hR_pos).mp hdiv
  have hlog : τ ≤ Real.logb 2 (1 + sinr P_t σ_sq h_d G_bs h_r θ w k) := by
    dsimp only [τ]
    rw [div_le_iff₀ (mul_pos hB (sub_pos.mpr ht))]
    rw [achievableRate_def] at hmul
    linarith
  have hrpow : (2 : ℝ) ^ τ ≤ 1 + sinr P_t σ_sq h_d G_bs h_r θ w k :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mp hlog
  have hsinr : (2 : ℝ) ^ τ - 1 ≤ S_k / I_k := by
    rw [sinr_def] at hrpow
    linarith
  have h2 : ((2 : ℝ) ^ τ - 1) * I_k ≤ S_k := (le_div_iff₀ hI_pos).mp hsinr
  have h1 : I_k ≤ S_k / ((2 : ℝ) ^ τ - 1) := (le_div_iff₀' hα_pos).mpr h2
  have hS_def :
      S_k = P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2 :=
    receivedSignalPower_def P_t h_d G_bs h_r θ w k k
  rw [sum_receivedSignalPower_add_noise, ← hS_def]
  have hsplit : (1 + 1 / ((2 : ℝ) ^ τ - 1)) * S_k = S_k + S_k / ((2 : ℝ) ^ τ - 1) := by ring
  linarith

/-- Phase-rotation invariance (`eq2`, `main.tex` lines 348–354): any MUD vector `w_k` satisfying
`‖w_k‖^2 ≤ 1` can be rotated by a unit-modulus scalar so that all channel inner-product magnitudes
`‖⟪w_k, h_j⟫‖^2` are preserved while `⟪w_k', h_k⟫` has non-negative real part and zero imaginary
part. -/
theorem exists_phase_rotated_mud_nonneg_real {K B M : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) (w_k : EuclideanSpace ℂ (Fin B × Fin M)) (hw : ‖w_k‖ ^ 2 ≤ 1) :
    ∃ w_k' : EuclideanSpace ℂ (Fin B × Fin M),
      ‖w_k'‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin K, ‖⟪w_k', h j⟫_ℂ‖ ^ 2 = ‖⟪w_k, h j⟫_ℂ‖ ^ 2) ∧
      0 ≤ (⟪w_k', h k⟫_ℂ).re ∧
      (⟪w_k', h k⟫_ℂ).im = 0 := by
  by_cases hz : ⟪w_k, h k⟫_ℂ = 0
  · refine ⟨w_k, hw, fun _ => rfl, ?_, ?_⟩
    · simp [hz]
    · simp [hz]
  · set z := ⟪w_k, h k⟫_ℂ
    have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    set u : ℂ := z / (‖z‖ : ℂ)
    have hunorm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
        div_self hznorm]
    have hprod : starRingEnd ℂ u * z = (‖z‖ : ℂ) := by
      dsimp only [u]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq (‖z‖ : ℂ),
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hznorm)]
    refine ⟨u • w_k, ?_, ?_, ?_, ?_⟩
    · rw [norm_smul, hunorm, one_mul]
      exact hw
    · intro j
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, hunorm, one_mul]
    · rw [inner_smul_left, hprod, Complex.ofReal_re]
      exact norm_nonneg z
    · rw [inner_smul_left, hprod, Complex.ofReal_im]

end QuadraticSinrAndPhaseRotation

section SocpReformulation

/-- Second-order cone residual vector `[A e_k; σ] ∈ ℂ^{K + 1}` (`main.tex` line 357, where
`A_{j,k} = √P_t w_k^H h_j` puts the `k`-th detector's inner products in column `k`, `A e_k`). -/
noncomputable def socpResidualVec {K B I M N : ℕ}
    (P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) : EuclideanSpace ℂ (Option (Fin K)) :=
  WithLp.toLp 2 fun o => match o with
    | some j => (Real.sqrt P_t : ℂ) *
        ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ
    | none => (σ : ℂ)

theorem socpResidualVec_def {K B I M N : ℕ}
    (P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    socpResidualVec P_t σ h_d G_bs h_r θ w k =
      WithLp.toLp 2 fun o => match o with
        | some j => (Real.sqrt P_t : ℂ) *
            ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ
        | none => (σ : ℂ) := by
  unfold socpResidualVec
  rfl

@[simp]
theorem socpResidualVec_apply_some {K B I M N : ℕ}
    (P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k j : Fin K) :
    (socpResidualVec P_t σ h_d G_bs h_r θ w k).ofLp (some j) =
      (Real.sqrt P_t : ℂ) *
        ⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ := by
  rw [socpResidualVec_def]

@[simp]
theorem socpResidualVec_apply_none {K B I M N : ℕ}
    (P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    (socpResidualVec P_t σ h_d G_bs h_r θ w k).ofLp none = (σ : ℂ) := by
  rw [socpResidualVec_def]

/-- Squared Euclidean norm of the SOCP residual vector `‖[A e_k; σ]‖_2^2`. -/
theorem norm_sq_socpResidualVec {K B I M N : ℕ}
    {P_t : ℝ} (hP : 0 ≤ P_t) (σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (θ : Fin I → Fin N → ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M))
    (k : Fin K) :
    ‖socpResidualVec P_t σ h_d G_bs h_r θ w k‖ ^ 2 =
      P_t * ∑ j : Fin K,
        ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)⟫_ℂ‖ ^ 2 + σ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp only [socpResidualVec_apply_none, socpResidualVec_apply_some, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P_t), mul_pow,
    Real.sq_sqrt hP, sq_abs, ← Finset.mul_sum]
  ring

/-- Second-order cone program (SOCP) feasibility set `P3.3` (`OptH`, `main.tex` lines 364–375),
with the `√P_t` factor matching the `√P_t`-scaled entries of `A` in `eq1` (`main.tex` line 345). -/
def IsFeasibleP3_3 {K B I M N : ℕ}
    (B_bw P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) : Prop :=
  IsValidMudMatrix w ∧
    (∀ k, 0 ≤ (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ∧
      (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).im = 0) ∧
    (∀ k, ‖socpResidualVec P_t σ h_d G_bs h_r θ w k‖ ≤
      Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
        (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
        (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re)

theorem isFeasibleP3_3_def {K B I M N : ℕ}
    (B_bw P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) (t : ℝ)
    (w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)) :
    IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w ↔
      IsValidMudMatrix w ∧
        (∀ k, 0 ≤ (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ∧
          (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).im = 0) ∧
        (∀ k, ‖socpResidualVec P_t σ h_d G_bs h_r θ w k‖ ≤
          Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
            (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
            (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) := by
  unfold IsFeasibleP3_3
  rfl

/-- Any SOCP-feasible MUD matrix `w` for `P3.3` is directly feasible for `P3.2`. -/
theorem isFeasibleP3_3_imp_p3_2 {K B I M N : ℕ}
    {B_bw P_t σ : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : σ ≠ 0)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) {t : ℝ}
    (hℓ : ∀ k, 0 < ℓ k) (hfe : ∀ k, 0 < f_e k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k < t)
    {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M)}
    (h_socp : IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w) :
    IsFeasibleP3_2 B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e θ t w := by
  rw [isFeasibleP3_3_def] at h_socp
  rw [isFeasibleP3_2_def]
  have h_quad_res : ∀ k : Fin K,
      0 < achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k ∧
        edgeLatency (achievableRate B_bw P_t (σ ^ 2) h_d G_bs h_r θ w k)
          (c k) (f_e k) (ℓ k) ≤ t := by
    intro k
    rcases h_socp.2.1 k with ⟨hre, him⟩
    have hsocp_k := h_socp.2.2 k
    set τ := (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))
    have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr (hℓ k)) (mul_pos hB (sub_pos.mpr (ht k)))
    have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hτ_pos)
    have hcoeff_nonneg : 0 ≤ 1 + 1 / ((2 : ℝ) ^ τ - 1) := by positivity
    have hrhs_nonneg :
        0 ≤ Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
          (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re := by
      positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsocp_k 2
    have h_rhs_sq :
        (Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
          (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) ^ 2 =
        P_t * (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
          (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ^ 2 := by
      calc (Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
              (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) ^ 2
          = (Real.sqrt P_t) ^ 2 * (Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1))) ^ 2 *
              (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ^ 2 := by
            ring
        _ = P_t * (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
              (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ^ 2 := by
            rw [Real.sq_sqrt hP.le, Real.sq_sqrt hcoeff_nonneg]
    rw [norm_sq_socpResidualVec hP.le σ, h_rhs_sq] at hsq
    have hnorm_eq : ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2 =
        (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re ^ 2 := by
      rw [Complex.sq_norm (⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ),
        Complex.normSq_apply, him]
      ring
    rw [← hnorm_eq] at hsq
    refine quad_sinr_imp_edgeLatency_le hB hP (sq_pos_of_ne_zero hσ) h_d G_bs h_r θ w c ℓ f_e k
      (hℓ k) (ht k) ?_
    linarith
  exact ⟨h_socp.1, fun k _ => ⟨(h_quad_res k).1, hfe k⟩, fun k => (h_quad_res k).2⟩

/-- Exact unconditional SOCP equivalence (`eq3` / `OptH`, `main.tex` lines 355–376): `P3.2` is
feasible if and only if the SOCP `P3.3` is feasible. -/
theorem isFeasibleP3_2_iff_p3_3_socp {K B I M N : ℕ}
    {B_bw P_t σ : ℝ} (hB : 0 < B_bw) (hP : 0 < P_t) (hσ : σ ≠ 0)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) {t : ℝ}
    (hℓ : ∀ k, 0 < ℓ k) (hfe : ∀ k, 0 < f_e k)
    (ht : ∀ k, (ℓ k : ℝ) * c k / f_e k < t) :
    (∃ w, IsFeasibleP3_2 B_bw P_t (σ ^ 2) h_d G_bs h_r c ℓ f_e θ t w) ↔
      (∃ w, IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w) := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ =>
    ⟨w, isFeasibleP3_3_imp_p3_2 hB hP hσ h_d G_bs h_r c ℓ f_e θ hℓ hfe ht hw⟩⟩
  rw [isFeasibleP3_2_def] at hw
  have hw_valid : ∀ k, ‖w k‖ ^ 2 ≤ 1 := (isValidMudMatrix_def w).mp hw.1
  let h_vec : Fin K → EuclideanSpace ℂ (Fin B × Fin M) :=
    fun j => WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ j)
  have h_rot : ∀ k : Fin K, ∃ w_k' : EuclideanSpace ℂ (Fin B × Fin M),
      ‖w_k'‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin K, ‖⟪w_k', h_vec j⟫_ℂ‖ ^ 2 = ‖⟪w k, h_vec j⟫_ℂ‖ ^ 2) ∧
      0 ≤ (⟪w_k', h_vec k⟫_ℂ).re ∧
      (⟪w_k', h_vec k⟫_ℂ).im = 0 :=
    fun k => exists_phase_rotated_mud_nonneg_real h_vec k (w k) (hw_valid k)
  let w' : Fin K → EuclideanSpace ℂ (Fin B × Fin M) := fun k => (h_rot k).choose
  have hw'_prop : ∀ k, ‖w' k‖ ^ 2 ≤ 1 ∧
      (∀ j : Fin K, ‖⟪w' k, h_vec j⟫_ℂ‖ ^ 2 = ‖⟪w k, h_vec j⟫_ℂ‖ ^ 2) ∧
      0 ≤ (⟪w' k, h_vec k⟫_ℂ).re ∧
      (⟪w' k, h_vec k⟫_ℂ).im = 0 :=
    fun k => (h_rot k).choose_spec
  refine ⟨w', ?_⟩
  rw [isFeasibleP3_3_def]
  refine ⟨(isValidMudMatrix_def w').mpr fun k => (hw'_prop k).1,
    fun k => ⟨(hw'_prop k).2.2.1, (hw'_prop k).2.2.2⟩, fun k => ?_⟩
  have hquad := (edgeLatency_le_iff_quad_sinr hB hP (sq_pos_of_ne_zero hσ)
    h_d G_bs h_r θ w c ℓ f_e k (hℓ k) (ht k)).mp
    ⟨(hw.2.1 k (hℓ k)).1, hw.2.2 k⟩
  rcases hw'_prop k with ⟨_, hnorms, hre, him⟩
  set τ := (ℓ k : ℝ) / (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))
  have hτ_pos : 0 < τ := div_pos (Nat.cast_pos.mpr (hℓ k)) (mul_pos hB (sub_pos.mpr (ht k)))
  have hα_pos : 0 < (2 : ℝ) ^ τ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hτ_pos)
  have hcoeff_nonneg : 0 ≤ 1 + 1 / ((2 : ℝ) ^ τ - 1) := by positivity
  have hrhs_nonneg :
      0 ≤ Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1)) * (⟪w' k, h_vec k⟫_ℂ).re := by
    positivity
  have hnorm_re : ‖⟪w' k, h_vec k⟫_ℂ‖ ^ 2 = (⟪w' k, h_vec k⟫_ℂ).re ^ 2 := by
    rw [Complex.sq_norm (⟪w' k, h_vec k⟫_ℂ), Complex.normSq_apply, him]
    ring
  have hassoc :
      P_t * (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
        ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2 =
      (1 + 1 / ((2 : ℝ) ^ τ - 1)) *
        (P_t * ‖⟪w k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ‖ ^ 2) := by
    ring
  have hsq_le : ‖socpResidualVec P_t σ h_d G_bs h_r θ w' k‖ ^ 2 ≤
      (Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ τ - 1)) * (⟪w' k, h_vec k⟫_ℂ).re) ^ 2 := by
    simp only [norm_sq_socpResidualVec hP.le σ, mul_pow, Real.sq_sqrt hP.le,
      Real.sq_sqrt hcoeff_nonneg, ← hnorm_re]
    dsimp only [h_vec] at hnorms ⊢
    simp only [hnorms]
    linarith
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nonneg] at habs

/-- Convexity of the SOCP feasible set `P3.3` (`main.tex` line 376): for fixed `(ℓ, f^e, θ, t)`,
the set of `P3.3`-feasible MUD matrices `w` is a convex subset of the real vector space of MUD
matrices. -/
theorem isConvex_feasibleP3_3 {K B I M N : ℕ}
    (B_bw P_t σ : ℝ)
    (h_d : Fin K → Fin B → Fin M → ℂ)
    (G_bs : Fin B → Fin I → Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin I → Fin N → ℂ)
    (c : Fin K → ℝ) (ℓ : Fin K → ℕ) (f_e : Fin K → ℝ)
    (θ : Fin I → Fin N → ℝ) (t : ℝ) :
    Convex ℝ {w : Fin K → EuclideanSpace ℂ (Fin B × Fin M) |
      IsFeasibleP3_3 B_bw P_t σ h_d G_bs h_r c ℓ f_e θ t w} := by
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isFeasibleP3_3_def] at hw₁ hw₂ ⊢
  rcases hw₁ with ⟨hvalid₁, hphase₁, hsocp₁⟩
  rcases hw₂ with ⟨hvalid₂, hphase₂, hsocp₂⟩
  have hinner_comb : ∀ (k : Fin K) (v : EuclideanSpace ℂ (Fin B × Fin M)),
      ⟪(a • w₁ + b • w₂) k, v⟫_ℂ = (a : ℂ) * ⟪w₁ k, v⟫_ℂ + (b : ℂ) * ⟪w₂ k, v⟫_ℂ := by
    intro k v
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal]
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [isValidMudMatrix_def] at hvalid₁ hvalid₂ ⊢
    intro k
    have hnorm₁ : ‖w₁ k‖ ≤ 1 := by nlinarith [hvalid₁ k, norm_nonneg (w₁ k)]
    have hnorm₂ : ‖w₂ k‖ ≤ 1 := by nlinarith [hvalid₂ k, norm_nonneg (w₂ k)]
    have hnorm_comb : ‖(a • w₁ + b • w₂) k‖ ≤ 1 := by
      calc ‖(a • w₁ + b • w₂) k‖
          = ‖a • w₁ k + b • w₂ k‖ := rfl
        _ ≤ ‖a • w₁ k‖ + ‖b • w₂ k‖ := norm_add_le _ _
        _ = |a| * ‖w₁ k‖ + |b| * ‖w₂ k‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs]
        _ = a * ‖w₁ k‖ + b * ‖w₂ k‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hnorm₁ ha)
            (mul_le_mul_of_nonneg_left hnorm₂ hb)
        _ = 1 := by linarith
    nlinarith [norm_nonneg ((a • w₁ + b • w₂) k)]
  · rw [hinner_comb]
    rcases hphase₁ k with ⟨hre₁, him₁⟩
    rcases hphase₂ k with ⟨hre₂, him₂⟩
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    exact ⟨by nlinarith, by rw [him₁, him₂]; ring⟩
  · have hres_eq :
        socpResidualVec P_t σ h_d G_bs h_r θ (a • w₁ + b • w₂) k =
          a • socpResidualVec P_t σ h_d G_bs h_r θ w₁ k +
            b • socpResidualVec P_t σ h_d G_bs h_r θ w₂ k := by
      ext o
      cases o with
      | none =>
        simp only [socpResidualVec_apply_none, PiLp.add_apply, PiLp.smul_apply,
          Complex.real_smul]
        have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc (σ : ℂ) = ((a : ℂ) + (b : ℂ)) * (σ : ℂ) := by rw [hab_c, one_mul]
          _ = (a : ℂ) * (σ : ℂ) + (b : ℂ) * (σ : ℂ) := by ring
      | some j =>
        simp only [socpResidualVec_apply_some, PiLp.add_apply, PiLp.smul_apply,
          Complex.real_smul, hinner_comb]
        ring
    rw [hres_eq, hinner_comb]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    calc ‖a • socpResidualVec P_t σ h_d G_bs h_r θ w₁ k +
            b • socpResidualVec P_t σ h_d G_bs h_r θ w₂ k‖
        ≤ ‖a • socpResidualVec P_t σ h_d G_bs h_r θ w₁ k‖ +
            ‖b • socpResidualVec P_t σ h_d G_bs h_r θ w₂ k‖ := norm_add_le _ _
      _ = a * ‖socpResidualVec P_t σ h_d G_bs h_r θ w₁ k‖ +
            b * ‖socpResidualVec P_t σ h_d G_bs h_r θ w₂ k‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
            (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
            (⟪w₁ k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) +
          b * (Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
            (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
            (⟪w₂ k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) :=
          add_le_add (mul_le_mul_of_nonneg_left (hsocp₁ k) ha)
            (mul_le_mul_of_nonneg_left (hsocp₂ k) hb)
      _ = Real.sqrt P_t * Real.sqrt (1 + 1 / ((2 : ℝ) ^ ((ℓ k : ℝ) /
            (B_bw * (t - (ℓ k : ℝ) * c k / f_e k))) - 1)) *
          (a * (⟪w₁ k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re +
            b * (⟪w₂ k, WithLp.toLp 2 (stackedEffectiveChannel h_d G_bs h_r θ k)⟫_ℂ).re) := by
          ring

end SocpReformulation

end Papers.arxiv_2206_04205
