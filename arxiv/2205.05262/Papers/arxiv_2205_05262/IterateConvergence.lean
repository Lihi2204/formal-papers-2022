/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Tanabe, Ellen H. Fukuda, Nobuo
   Yamashita, "A globally convergent fast iterative shrinkage-thresholding algorithm with a new
   momentum factor for single and multi-objective convex optimization", arXiv:2205.05262 (v1),
   https://arxiv.org/abs/2205.05262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05262.ConvergenceRate
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Global Iterate Convergence

Formalization of Section 4 (`\label{sec: convergence sequence}`) of Hiroki Tanabe, Ellen H. Fukuda,
and Nobuo Yamashita, *A globally convergent fast iterative shrinkage-thresholding algorithm with a
new momentum factor for single and multi-objective convex optimization* (`arXiv:2205.05262v1`).
Concrete test-problem instantiations and witnesses are formalized in
`Papers.arxiv_2205_05262.Examples`.

## Main declarations

* `omegaSeq`, `nuSeq`: the auxiliary scalar sequences `\omega_k(z)` (`\label{eq:omega}`) and
  `\nu_k(z)` (`\label{eq:nu}`).
* `exists_weakParetoOpt_dominating_le_levelRadius`: Lemma 13 (`\label{thm:z exist}`).
* `sum_omegaSeq_le`, `nuSeq_succ_le`: Lemma 15 (i)–(ii) (`\label{thm:omega nu}`).
* `accPGX_bounded`, `exists_subseq_tendsto_accPGX`: Theorem 12 (i)
  (`\label{thm:main convergence:bound}`).
* `mem_weakParetoOpt_of_subseq_tendsto`: Corollary 4 (`\label{thm:accumulation point}`).
* `tendsto_norm_sub_of_subseq_tendsto`: Lemma 16 (`\label{thm:convergence norm}`).
* `accPGX_tendsto_weakParetoOpt`: Theorem 12 (ii) (`\label{thm:main convergence:Pareto}`),
  establishing full-sequence convergence `x^k \to x^* \in X^*` for `a > 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2205_05262

/-! ### Auxiliary sequences `ω_k(z)` (`\label{eq:omega}`) and `ν_k(z)` (`\label{eq:nu}`) -/

section Definitions

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι]

/-- Auxiliary nonnegative step-squared-distance increment
`\omega_k(z) := \max(0, ‖x^k - z‖^2 - ‖x^{k-1} - z‖^2)` (`\label{eq:omega}`). -/
def omegaSeq
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (k : ℕ) (z : E) : ℝ :=
  max 0 (‖accPGX f gradF g ℓ a b x₀ k - z‖ ^ 2 - ‖accPGX f gradF g ℓ a b x₀ (k - 1) - z‖ ^ 2)

/-- Auxiliary compensated squared-distance sequence
`\nu_k(z) := ‖x^k - z‖^2 - \sum_{s=1}^k \omega_s(z)` (`\label{eq:nu}`). -/
def nuSeq
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (k : ℕ) (z : E) : ℝ :=
  ‖accPGX f gradF g ℓ a b x₀ k - z‖ ^ 2 -
    ∑ s ∈ Finset.Icc 1 k, omegaSeq f gradF g ℓ a b x₀ s z

/-- Nonnegativity `0 ≤ omegaSeq ... k z`. -/
theorem omegaSeq_nonneg
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (k : ℕ) (z : E) :
    0 ≤ omegaSeq f gradF g ℓ a b x₀ k z :=
  le_max_left 0 _

/-- Lower bound `‖x^k - z‖^2 - ‖x^{k-1} - z‖^2 ≤ omegaSeq ... k z`. -/
theorem sub_norm_sq_le_omegaSeq
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (k : ℕ) (z : E) :
    ‖accPGX f gradF g ℓ a b x₀ k - z‖ ^ 2 - ‖accPGX f gradF g ℓ a b x₀ (k - 1) - z‖ ^ 2 ≤
      omegaSeq f gradF g ℓ a b x₀ k z :=
  le_max_right 0 _

/-- At `k = 0`, `nuSeq ... 0 z = ‖x₀ - z‖^2`. -/
theorem nuSeq_zero
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ z : E) :
    nuSeq f gradF g ℓ a b x₀ 0 z = ‖x₀ - z‖ ^ 2 := by
  simp [nuSeq, accPGX_zero]

/-- At `k = 1`, `nuSeq ... 1 z ≤ ‖x₀ - z‖^2`. -/
theorem nuSeq_one_le
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ z : E) :
    nuSeq f gradF g ℓ a b x₀ 1 z ≤ ‖x₀ - z‖ ^ 2 := by
  simp only [nuSeq, Finset.Icc_self, Finset.sum_singleton, omegaSeq, Nat.sub_self, accPGX_zero]
  have hle : ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 - ‖x₀ - z‖ ^ 2 ≤
      max 0 (‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 - ‖x₀ - z‖ ^ 2) := le_max_right 0 _
  linarith

/-- Lemma 15 (ii) (`\label{thm:omega nu:nu}`): `\nu_{r+1}(z) \le \nu_r(z)` for all `r : ℕ`. -/
theorem nuSeq_succ_le
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (r : ℕ) (z : E) :
    nuSeq f gradF g ℓ a b x₀ (r + 1) z ≤ nuSeq f gradF g ℓ a b x₀ r z := by
  dsimp only [nuSeq]
  have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hle := sub_norm_sq_le_omegaSeq f gradF g ℓ a b x₀ (r + 1) z
  rw [Nat.add_sub_cancel] at hle
  linarith

/-- Antitonicity `k ≤ m → nuSeq ... m z ≤ nuSeq ... k z`. -/
theorem nuSeq_antitone
    (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ a b : ℝ) (x₀ : E) (z : E) :
    Antitone fun k : ℕ ↦ nuSeq f gradF g ℓ a b x₀ k z :=
  antitone_nat_of_succ_le fun r ↦ nuSeq_succ_le f gradF g ℓ a b x₀ r z

end Definitions

/-! ### Lower semicontinuity of `F_i` and Lemma 13 (`\label{thm:z exist}`) -/

private lemma isClosed_sublevel_objective
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (g i)) (i : ι) (c : EReal) :
    IsClosed {w : E | objective f g w i ≤ c} := by
  have hf_cont : Continuous (f i) :=
    continuous_iff_continuousAt.2 fun x ↦ ((hf_lip i).2.1 x).continuousAt
  cases c with
  | top =>
    simp
  | bot =>
    have hempty : {w : E | objective f g w i ≤ ⊥} = ∅ := by
      ext w
      simp [le_bot_iff, objective_ne_bot hbot w i]
    rw [hempty]
    exact isClosed_empty
  | coe r =>
    have heq : {w : E | objective f g w i ≤ (r : EReal)} =
        (fun w : E ↦ (w, r - f i w)) ⁻¹' {q : E × ℝ | g i q.1 ≤ (q.2 : EReal)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, objective_def]
      cases hg : g i w with
      | bot => exact absurd hg (hbot i w)
      | top =>
        have h1 : ¬ ((f i w : EReal) + ⊤ ≤ (r : EReal)) := by
          rw [EReal.coe_add_top]
          exact not_le_of_gt (EReal.coe_lt_top r)
        have h2 : ¬ ((⊤ : EReal) ≤ ((r - f i w : ℝ) : EReal)) :=
          not_le_of_gt (EReal.coe_lt_top _)
        exact iff_of_false h1 h2
      | coe y =>
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
    rw [heq]
    have hclosed_epi : IsClosed {q : E × ℝ | g i q.1 ≤ (q.2 : EReal)} :=
      (hlsc i).isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    exact hclosed_epi.preimage (continuous_id.prodMk (continuous_const.sub hf_cont))

section ExistenceZ

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι]

/-- Lemma 13 (`\label{thm:z exist}`): in a proper Hilbert space `E`, under `HasBoundedLevelRadius`,
for every `k : ℕ` there exists `z ∈ weakParetoOpt f g ∩ levelSet f g (objective f g x₀)` such
that `0 ≤ sigmaSeq ... k z` and `‖z - x₀‖^2 ≤ levelRadius f g x₀`. -/
theorem exists_weakParetoOpt_dominating_le_levelRadius [ProperSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) (k : ℕ) :
    ∃ z : E, z ∈ weakParetoOpt f g ∧ z ∈ levelSet f g (objective f g x₀) ∧
      0 ≤ sigmaSeq f gradF g ℓ a b x₀ k z ∧ ‖z - x₀‖ ^ 2 ≤ levelRadius f g x₀ := by
  set xk := accPGX f gradF g ℓ a b x₀ k
  have hxk_lvl : xk ∈ levelSet f g (objective f g x₀) := fun i ↦
    objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ k i
  have hxk_dom : xk ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hxk_lvl
  set S : Set E :=
    {w : E | w ∈ levelSet f g (objective f g xk) ∧ ‖w - x₀‖ ^ 2 ≤ levelRadius f g x₀ + 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨w₀, hw₀_le, hw₀_norm⟩ := exists_dominating_bounded_point hxk_lvl hb zero_lt_one
    exact ⟨w₀, hw₀_le, hw₀_norm⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (levelSet f g (objective f g xk)) := by
      have heq : levelSet f g (objective f g xk) =
          ⋂ i : ι, {w : E | objective f g w i ≤ objective f g xk i} := by
        ext w; simp [levelSet_def]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_sublevel_objective hf_lip hbot hlsc i _
    have h2 : IsClosed {w : E | ‖w - x₀‖ ^ 2 ≤ levelRadius f g x₀ + 1} :=
      isClosed_le ((continuous_id.sub continuous_const).norm.pow 2) continuous_const
    exact h1.inter h2
  have hS_sub : S ⊆ Metric.closedBall x₀ (Real.sqrt (levelRadius f g x₀ + 1)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le hw.2
  have hS_compact : IsCompact S :=
    (isCompact_closedBall x₀ (Real.sqrt (levelRadius f g x₀ + 1))).of_isClosed_subset
      hS_closed hS_sub
  let ψ : E → ℝ := fun w ↦ ∑ i : ι, (objective f g w i).toReal
  have hψ_lsc : LowerSemicontinuousOn ψ S := by
    refine lowerSemicontinuousOn_sum fun i _ ↦ ?_
    rw [← lowerSemicontinuous_restrict_iff, lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have heq : {w : S | (objective f g w.1 i).toReal ≤ c} =
        Subtype.val ⁻¹' {w : E | objective f g w i ≤ (c : EReal)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hw_lvl0 : w.1 ∈ levelSet f g (objective f g x₀) :=
        fun j ↦ (w.2.1 j).trans (hxk_lvl j)
      have hw_dom : w.1 ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hw_lvl0
      rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i, EReal.toReal_coe,
        EReal.coe_le_coe_iff]
    change IsClosed {w : S | (objective f g w.1 i).toReal ≤ c}
    rw [heq]
    exact (isClosed_sublevel_objective hf_lip hbot hlsc i (c : EReal)).preimage
      continuous_subtype_val
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hS_ne hS_compact hψ_lsc
  have hwStar_lvl0 : wStar ∈ levelSet f g (objective f g x₀) :=
    fun i ↦ (hwStar_mem.1 i).trans (hxk_lvl i)
  have hwStar_dom : wStar ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hwStar_lvl0
  have hwStar_pareto : wStar ∈ weakParetoOpt f g := by
    rw [mem_weakParetoOpt_iff]
    intro w hw
    have hw_lvlk : w ∈ levelSet f g (objective f g xk) :=
      fun i ↦ (hw i).le.trans (hwStar_mem.1 i)
    have hw_lvl0 : w ∈ levelSet f g (objective f g x₀) :=
      fun i ↦ (hw_lvlk i).trans (hxk_lvl i)
    obtain ⟨w₁, hw₁_le, hw₁_norm⟩ := exists_dominating_bounded_point hw_lvl0 hb zero_lt_one
    have hw₁_lvlk : w₁ ∈ levelSet f g (objective f g xk) :=
      fun i ↦ (hw₁_le i).trans (hw_lvlk i)
    have hw₁_lvl0 : w₁ ∈ levelSet f g (objective f g x₀) :=
      fun i ↦ (hw₁_lvlk i).trans (hxk_lvl i)
    have hw₁_dom : w₁ ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hw₁_lvl0
    have hw₁_mem_S : w₁ ∈ S := ⟨hw₁_lvlk, hw₁_norm⟩
    have hlt_sum : ψ w₁ < ψ wStar := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have hwi : objective f g w₁ i < objective f g wStar i :=
        lt_of_le_of_lt (hw₁_le i) (hw i)
      rw [objective_eq_coe_of_mem_effDomain hbot hw₁_dom i,
        objective_eq_coe_of_mem_effDomain hbot hwStar_dom i, EReal.coe_lt_coe_iff] at hwi
      rw [objective_eq_coe_of_mem_effDomain hbot hw₁_dom i,
        objective_eq_coe_of_mem_effDomain hbot hwStar_dom i, EReal.toReal_coe, EReal.toReal_coe]
      exact hwi
    exact not_lt_of_ge (hwStar_min hw₁_mem_S) hlt_sum
  set D_fiber : Set ℝ :=
    {d : ℝ | ∃ z : E, objective f g z = objective f g wStar ∧ d = ‖z - x₀‖ ^ 2}
  have hD_ne : D_fiber.Nonempty := ⟨‖wStar - x₀‖ ^ 2, wStar, rfl, rfl⟩
  have hsInf_le_R : sInf D_fiber ≤ levelRadius f g x₀ :=
    le_csSup hb.2 ⟨objective f g wStar, ⟨wStar, ⟨hwStar_pareto, hwStar_lvl0⟩, rfl⟩, rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ z : E,
      objective f g z = objective f g wStar ∧
        ‖z - x₀‖ ^ 2 ≤ levelRadius f g x₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨d, ⟨z, hz_eq, rfl⟩, hd_lt⟩ :=
      exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right (sInf D_fiber) hpos)
    exact ⟨z, hz_eq, by linarith⟩
  choose zn hzn_eq hzn_norm using hex_seq
  have hzn_mem_S : ∀ n : ℕ, zn n ∈ S := by
    intro n
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hzn_eq n]; exact hwStar_mem.1 i
    · have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [hzn_norm n]
  obtain ⟨zStar, hzStar_mem_S, φ, hφ_mono, hφ⟩ := hS_compact.tendsto_subseq hzn_mem_S
  have hzStar_lvl0 : zStar ∈ levelSet f g (objective f g x₀) :=
    fun i ↦ (hzStar_mem_S.1 i).trans (hxk_lvl i)
  have hzStar_dom : zStar ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hzStar_lvl0
  have hψ_zStar_le : ψ zStar ≤ ψ wStar := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem_nhds : {w : E | ψ zStar - ε < ψ w} ∈ 𝓝[S] zStar :=
      hψ_lsc zStar hzStar_mem_S (ψ zStar - ε) (by linarith)
    have hφ_within : Tendsto (zn ∘ φ) atTop (𝓝[S] zStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (zn ∘ φ) hφ
        (Eventually.of_forall fun m ↦ hzn_mem_S (φ m))
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (hφ_within hmem_nhds)
    have hψ_eq : ψ (zn (φ n)) = ψ wStar := by
      dsimp only [ψ]; simp only [hzn_eq]
    have hlt := hn n le_rfl
    rw [Set.mem_ofPred_eq, Function.comp_apply, hψ_eq] at hlt
    linarith
  have hzStar_pareto : zStar ∈ weakParetoOpt f g := by
    rw [mem_weakParetoOpt_iff]
    intro w hw
    have hw_lvlk : w ∈ levelSet f g (objective f g xk) :=
      fun i ↦ (hw i).le.trans (hzStar_mem_S.1 i)
    have hw_lvl0 : w ∈ levelSet f g (objective f g x₀) :=
      fun i ↦ (hw_lvlk i).trans (hxk_lvl i)
    obtain ⟨w₁, hw₁_le, hw₁_norm⟩ := exists_dominating_bounded_point hw_lvl0 hb zero_lt_one
    have hw₁_lvlk : w₁ ∈ levelSet f g (objective f g xk) :=
      fun i ↦ (hw₁_le i).trans (hw_lvlk i)
    have hw₁_lvl0 : w₁ ∈ levelSet f g (objective f g x₀) :=
      fun i ↦ (hw₁_lvlk i).trans (hxk_lvl i)
    have hw₁_dom : w₁ ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hw₁_lvl0
    have hw₁_mem_S : w₁ ∈ S := ⟨hw₁_lvlk, hw₁_norm⟩
    have hlt_sum : ψ w₁ < ψ zStar := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have hwi : objective f g w₁ i < objective f g zStar i :=
        lt_of_le_of_lt (hw₁_le i) (hw i)
      rw [objective_eq_coe_of_mem_effDomain hbot hw₁_dom i,
        objective_eq_coe_of_mem_effDomain hbot hzStar_dom i, EReal.coe_lt_coe_iff] at hwi
      rw [objective_eq_coe_of_mem_effDomain hbot hw₁_dom i,
        objective_eq_coe_of_mem_effDomain hbot hzStar_dom i, EReal.toReal_coe, EReal.toReal_coe]
      exact hwi
    exact not_lt_of_ge (hwStar_min hw₁_mem_S) (hlt_sum.trans_le hψ_zStar_le)
  have hzStar_sig : 0 ≤ sigmaSeq f gradF g ℓ a b x₀ k zStar := by
    rw [sigmaSeq_def, Finset.le_inf'_iff]
    intro i _
    have hi := hzStar_mem_S.1 i
    rw [objective_eq_coe_of_mem_effDomain hbot hzStar_dom i,
      objective_eq_coe_of_mem_effDomain hbot hxk_dom i, EReal.coe_le_coe_iff] at hi
    rw [objective_eq_coe_of_mem_effDomain hbot hzStar_dom i,
      objective_eq_coe_of_mem_effDomain hbot hxk_dom i, EReal.toReal_coe, EReal.toReal_coe]
    linarith
  have hzStar_norm : ‖zStar - x₀‖ ^ 2 ≤ levelRadius f g x₀ := by
    have htend_lhs :
        Tendsto (fun n : ℕ ↦ ‖zn (φ n) - x₀‖ ^ 2) atTop (𝓝 (‖zStar - x₀‖ ^ 2)) :=
      (((continuous_id.sub continuous_const).norm.pow 2).tendsto zStar).comp hφ
    have htend_rhs :
        Tendsto (fun n : ℕ ↦ levelRadius f g x₀ + 1 / ((φ n : ℝ) + 1)) atTop
          (𝓝 (levelRadius f g x₀)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
          have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa only [Function.comp_def, one_div] using hinv
        exact h1.comp hφ_mono.tendsto_atTop
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Eventually.of_forall fun n ↦ hzn_norm (φ n))
  exact ⟨zStar, hzStar_pareto, hzStar_lvl0, hzStar_sig, hzStar_norm⟩

end ExistenceZ

/-! ### Lemma 15 (i) (`\label{thm:omega nu:omega}`) and Theorem 12 (i)
(`\label{thm:main convergence:bound}`) -/

section OmegaBoundAndBoundedness

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι] [CompleteSpace E]

private lemma sub_norm_sq_step_le
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {z : E} (hz : z ∈ effDomain g)
    {p k : ℕ} (hp : 1 ≤ p) (hpk : p + 1 ≤ k) {δ : ℝ}
    (hz_sig : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ k z) :
    ‖accPGX f gradF g ℓ a b x₀ (p + 1) - z‖ ^ 2 - ‖accPGX f gradF g ℓ a b x₀ p - z‖ ^ 2 ≤
      momentumGamma a b p *
        (omegaSeq f gradF g ℓ a b x₀ p z +
          2 * ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) +
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGX f gradF g ℓ a b x₀ p‖ ^ 2 +
        (2 / ℓ) * δ := by
  set xp := accPGX f gradF g ℓ a b x₀ p
  set yp := accPGY f gradF g ℓ a b x₀ p
  set xp1 := accPGX f gradF g ℓ a b x₀ (p + 1)
  set xpm1 := accPGX f gradF g ℓ a b x₀ (p - 1)
  set γ := momentumGamma a b p
  have hyp_eq : yp = xp + γ • (xp - xpm1) :=
    accPGY_of_one_le f gradF g ℓ a b x₀ hp
  have hpyth1 :
      ‖xp1 - z‖ ^ 2 - ‖xp - z‖ ^ 2 =
        -‖xp1 - xp‖ ^ 2 + 2 * inner ℝ (xp1 - yp) (yp - z) + 2 * ‖xp1 - yp‖ ^ 2 +
          2 * γ * inner ℝ (xp - xpm1) (xp1 - z) := by
    have hv1 : xp - z = (xp1 - z) - (xp1 - xp) := by abel
    have h1 : ‖xp - z‖ ^ 2 =
        ‖xp1 - z‖ ^ 2 + ‖xp1 - xp‖ ^ 2 - 2 * inner ℝ (xp1 - xp) (xp1 - z) := by
      calc
        ‖xp - z‖ ^ 2 = ‖(xp1 - z) - (xp1 - xp)‖ ^ 2 := by rw [hv1]
        _ = ‖xp1 - z‖ ^ 2 - 2 * inner ℝ (xp1 - z) (xp1 - xp) + ‖xp1 - xp‖ ^ 2 :=
            norm_sub_sq_real _ _
        _ = ‖xp1 - z‖ ^ 2 + ‖xp1 - xp‖ ^ 2 - 2 * inner ℝ (xp1 - xp) (xp1 - z) := by
            rw [real_inner_comm]; ring
    have hv2 : xp1 - xp = (xp1 - yp) + γ • (xp - xpm1) := by rw [hyp_eq]; abel
    have hv3 : xp1 - z = (yp - z) + (xp1 - yp) := by abel
    have h2 : inner ℝ (xp1 - xp) (xp1 - z) =
        inner ℝ (xp1 - yp) (yp - z) + ‖xp1 - yp‖ ^ 2 + γ * inner ℝ (xp - xpm1) (xp1 - z) := by
      calc
        inner ℝ (xp1 - xp) (xp1 - z)
            = inner ℝ (xp1 - yp) (xp1 - z) + γ * inner ℝ (xp - xpm1) (xp1 - z) := by
              rw [hv2, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        _ = inner ℝ (xp1 - yp) ((yp - z) + (xp1 - yp)) + γ * inner ℝ (xp - xpm1) (xp1 - z) := by
              rw [← hv3]
        _ = inner ℝ (xp1 - yp) (yp - z) + ‖xp1 - yp‖ ^ 2 + γ * inner ℝ (xp - xpm1) (xp1 - z) := by
              rw [inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hs1 := sigmaSeq_succ_le hf_conv hf_lip hbot hconv hlsc hℓ_pos a b hx₀ p hz
  have hsk := sigmaSeq_sub_ge hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀
    (k₁ := p + 1) (k₂ := k) (Nat.le_add_right_of_le hp) hpk z
  simp only [Nat.add_sub_cancel] at hsk
  change ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 -
      ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGX f gradF g ℓ a b x₀ p‖ ^ 2 +
    ∑ r ∈ Finset.Ico (p + 1) k,
      1 / momentumT a b r * ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) ≤
    sigmaSeq f gradF g ℓ a b x₀ (p + 1) z - sigmaSeq f gradF g ℓ a b x₀ k z at hsk
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.Ico (p + 1) k,
      1 / momentumT a b r *
        ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (one_div_nonneg.2 (momentumT_pos ha1 hb1 r).le)
      (sq_nonneg _)
  have hsig_p1_bound :
      -2 / ℓ * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z ≤ ‖xp1 - xp‖ ^ 2 + (2 / ℓ) * δ := by
    have h1 : -δ + ℓ / 2 * (-‖xp1 - xp‖ ^ 2) ≤ sigmaSeq f gradF g ℓ a b x₀ (p + 1) z := by
      have hpos :
          0 ≤ ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 +
            ∑ r ∈ Finset.Ico (p + 1) k, 1 / momentumT a b r *
              ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) := by
        positivity
      have hdist :
          ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 -
              ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGX f gradF g ℓ a b x₀ p‖ ^ 2 +
            ∑ r ∈ Finset.Ico (p + 1) k, 1 / momentumT a b r *
              ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) =
          ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 +
              ∑ r ∈ Finset.Ico (p + 1) k, 1 / momentumT a b r *
                ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) +
            ℓ / 2 * (-‖xp1 - xp‖ ^ 2) := by
        dsimp only [xp1, xp]
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / ℓ by positivity)
    have hcancel1 : 2 / ℓ * (-δ + ℓ / 2 * -‖xp1 - xp‖ ^ 2) = -(2 / ℓ) * δ - ‖xp1 - xp‖ ^ 2 := by
      field_simp [hℓ_pos.ne']
      ring
    have hcancel2 : 2 / ℓ * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z =
        -(-2 / ℓ * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z) := by ring
    linarith
  have hinner_bound :
      2 * inner ℝ (xp1 - yp) (yp - z) ≤
        ‖xp1 - xp‖ ^ 2 + (2 / ℓ) * δ - (2 * ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 / ℓ by positivity)
    have hc1 : 2 / ℓ * (-(ℓ / 2) * (2 * inner ℝ (xp1 - yp) (yp - z) + ‖xp1 - yp‖ ^ 2) -
        (ℓ - maxLipschitz L) / 2 * ‖xp1 - yp‖ ^ 2) =
        -(2 * inner ℝ (xp1 - yp) (yp - z) + (2 * ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2) := by
      field_simp [hℓ_pos.ne']
      ring
    have hc2 : 2 / ℓ * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z =
        -(-2 / ℓ * sigmaSeq f gradF g ℓ a b x₀ (p + 1) z) := by ring
    linarith
  have hpyth2 :
      2 * inner ℝ (xp - xpm1) (xp1 - z) =
        ‖xp - z‖ ^ 2 - ‖xpm1 - z‖ ^ 2 + ‖xp - xpm1‖ ^ 2 +
          2 * inner ℝ (xp - xpm1) (xp1 - xp) := by
    have hv1 : xpm1 - z = (xp - z) - (xp - xpm1) := by abel
    have h1 : ‖xpm1 - z‖ ^ 2 =
        ‖xp - z‖ ^ 2 + ‖xp - xpm1‖ ^ 2 - 2 * inner ℝ (xp - xpm1) (xp - z) := by
      calc
        ‖xpm1 - z‖ ^ 2 = ‖(xp - z) - (xp - xpm1)‖ ^ 2 := by rw [hv1]
        _ = ‖xp - z‖ ^ 2 - 2 * inner ℝ (xp - z) (xp - xpm1) + ‖xp - xpm1‖ ^ 2 :=
            norm_sub_sq_real _ _
        _ = ‖xp - z‖ ^ 2 + ‖xp - xpm1‖ ^ 2 - 2 * inner ℝ (xp - xpm1) (xp - z) := by
            rw [real_inner_comm]; ring
    have hv2 : xp1 - z = (xp - z) + (xp1 - xp) := by abel
    rw [hv2, inner_add_right]
    linarith
  have hrel_y :
      ‖xp1 - yp‖ ^ 2 + 2 * γ * inner ℝ (xp - xpm1) (xp1 - xp) =
        ‖xp1 - xp‖ ^ 2 + γ ^ 2 * ‖xp - xpm1‖ ^ 2 := by
    have hv : xp1 - yp = (xp1 - xp) - γ • (xp - xpm1) := by rw [hyp_eq]; abel
    rw [hv, norm_sub_sq_real, inner_smul_right, real_inner_comm (xp - xpm1) (xp1 - xp),
      norm_smul, Real.norm_of_nonneg (momentumGamma_nonneg ha1 hb1 p), mul_pow]
    ring
  have hγ0 : 0 ≤ γ := momentumGamma_nonneg ha1 hb1 p
  have hγ1 : γ ≤ 1 := by
    have hle := momentumGamma_le ha0 ha1 hb1 hb2 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) + 1 / 2 := by positivity
    have hdiv_le : ((p : ℝ) - 1) / ((p : ℝ) + 1 / 2) ≤ 1 := by
      rw [div_le_one hp_pos]; linarith
    exact hle.trans hdiv_le
  have hcomb :
      ‖xp1 - z‖ ^ 2 - ‖xp - z‖ ^ 2 ≤
        -(ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 + ‖xp1 - xp‖ ^ 2 + (2 / ℓ) * δ +
          γ * (‖xp - z‖ ^ 2 - ‖xpm1 - z‖ ^ 2) + (γ + γ ^ 2) * ‖xp - xpm1‖ ^ 2 := by
    have hcoeff_y :
        (2 - (2 * ℓ - maxLipschitz L) / ℓ) * ‖xp1 - yp‖ ^ 2 =
          -(ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 + ‖xp1 - yp‖ ^ 2 := by
      field_simp [hℓ_pos.ne']; ring
    have hγ_sub :
        2 * γ * inner ℝ (xp - xpm1) (xp1 - z) =
          γ * (2 * inner ℝ (xp - xpm1) (xp1 - z)) := by ring
    rw [hγ_sub, hpyth2] at hpyth1
    have hγ_dist :
        γ * (‖xp - z‖ ^ 2 - ‖xpm1 - z‖ ^ 2 + ‖xp - xpm1‖ ^ 2 +
            2 * inner ℝ (xp - xpm1) (xp1 - xp)) =
          γ * (‖xp - z‖ ^ 2 - ‖xpm1 - z‖ ^ 2) + γ * ‖xp - xpm1‖ ^ 2 +
            2 * γ * inner ℝ (xp - xpm1) (xp1 - xp) := by
      ring
    linarith [hpyth1, hinner_bound, hrel_y, hcoeff_y, hγ_dist]
  have hdrop_y : -(ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 ≤ 0 := by
    have h1 : 0 ≤ (ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 := by
      have : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
      positivity
    have heq : -(ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2 =
        -((ℓ - maxLipschitz L) / ℓ * ‖xp1 - yp‖ ^ 2) := by ring
    linarith
  have hγ_sq : γ + γ ^ 2 ≤ 2 * γ := by nlinarith
  have hωp : ‖xp - z‖ ^ 2 - ‖xpm1 - z‖ ^ 2 ≤ omegaSeq f gradF g ℓ a b x₀ p z :=
    sub_norm_sq_le_omegaSeq f gradF g ℓ a b x₀ p z
  nlinarith [sq_nonneg ‖xp - xpm1‖]

private lemma omegaSeq_succ_le
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {z : E} (hz : z ∈ effDomain g)
    {p k : ℕ} (hp : 1 ≤ p) (hpk : p + 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz_sig : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ k z) :
    omegaSeq f gradF g ℓ a b x₀ (p + 1) z ≤
      momentumGamma a b p *
        (omegaSeq f gradF g ℓ a b x₀ p z +
          2 * ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) +
        ‖accPGX f gradF g ℓ a b x₀ (p + 1) - accPGX f gradF g ℓ a b x₀ p‖ ^ 2 +
        (2 / ℓ) * δ := by
  dsimp only [omegaSeq]
  rw [Nat.add_sub_cancel]
  refine max_le ?_ (sub_norm_sq_step_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    ha0 ha1 hb1 hb2 hx₀ hz hp hpk hz_sig)
  have hγ0 : 0 ≤ momentumGamma a b p := momentumGamma_nonneg ha1 hb1 p
  have hω0 : 0 ≤ omegaSeq f gradF g ℓ a b x₀ p z := omegaSeq_nonneg f gradF g ℓ a b x₀ p z
  dsimp only [omegaSeq] at hω0
  positivity

private lemma omegaSeq_le_sum_prod
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {z : E} (hz : z ∈ effDomain g)
    {s k : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz_sig : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ k z) :
    omegaSeq f gradF g ℓ a b x₀ s z ≤
      3 * ∑ p ∈ Finset.Ico 1 s, (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
        ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
      ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 +
      (s : ℝ) * ((2 / ℓ) * δ) := by
  induction s, hs1 using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add, Nat.cast_one, one_mul]
    exact max_le (by positivity) (by
      have : ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 - ‖accPGX f gradF g ℓ a b x₀ 0 - z‖ ^ 2 ≤
          ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 + (2 / ℓ) * δ := by
        have hpyth := norm_sub_sq_add_two_inner (accPGX f gradF g ℓ a b x₀ 0)
          (accPGX f gradF g ℓ a b x₀ 1) z
        have hstep1 : sigmaSeq f gradF g ℓ a b x₀ 1 z ≤
            -(ℓ / 2) * (2 * inner ℝ (accPGX f gradF g ℓ a b x₀ 1 - x₀) (x₀ - z) +
              ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2) := by
          have hs := sigmaSeq_succ_le hf_conv hf_lip hbot hconv hlsc hℓ_pos a b hx₀ 0 hz
          simp only [accPGY_zero, Nat.zero_add] at hs
          have hrem : 0 ≤ (ℓ - maxLipschitz L) / 2 *
              ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2 := by
            have : 0 ≤ ℓ - maxLipschitz L := sub_nonneg.2 hℓ
            positivity
          linarith
        have hsig1 : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ 1 z := by
          rcases eq_or_lt_of_le hsk with rfl | hk1
          · exact hz_sig
          · have hsub := sigmaSeq_sub_ge hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀
              le_rfl hsk z
            simp only [Nat.sub_self] at hsub
            change ℓ / 2 * (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 -
                ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 +
              ∑ r ∈ Finset.Ico 1 k,
                1 / momentumT a b r *
                  ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2) ≤
              sigmaSeq f gradF g ℓ a b x₀ 1 z - sigmaSeq f gradF g ℓ a b x₀ k z at hsub
            rw [Finset.sum_eq_sum_Ico_succ_bot hk1, momentumT_one, div_one, one_mul,
              Nat.sub_self] at hsub
            have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico 2 k, 1 / momentumT a b r *
                ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2 :=
              Finset.sum_nonneg fun r _ ↦ mul_nonneg (one_div_nonneg.2 (momentumT_pos ha1 hb1 r).le)
                (sq_nonneg _)
            have hpos_lhs : 0 ≤ ℓ / 2 *
                (‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖ ^ 2 -
                  ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 +
                (‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 +
                  ∑ r ∈ Finset.Ico 2 k, 1 / momentumT a b r *
                    ‖accPGX f gradF g ℓ a b x₀ r - accPGX f gradF g ℓ a b x₀ (r - 1)‖ ^ 2)) :=
              mul_nonneg (by positivity) (by
                linarith
                  [sq_nonneg ‖accPGX f gradF g ℓ a b x₀ k - accPGX f gradF g ℓ a b x₀ (k - 1)‖])
            linarith
        have hmul := mul_le_mul_of_nonneg_left (hsig1.trans hstep1) (show 0 ≤ 2 / ℓ by positivity)
        have hc1 : 2 / ℓ * -δ = -((2 / ℓ) * δ) := by ring
        have hc2 : 2 / ℓ * (-(ℓ / 2) * (2 * inner ℝ (accPGX f gradF g ℓ a b x₀ 1 - x₀) (x₀ - z) +
            ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2)) =
            -(2 * inner ℝ (accPGX f gradF g ℓ a b x₀ 1 - x₀) (x₀ - z) +
              ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2) := by
          field_simp [hℓ_pos.ne']
        rw [accPGX_zero] at hpyth ⊢
        have hpyth' :
            2 * inner ℝ (accPGX f gradF g ℓ a b x₀ 1 - x₀) (x₀ - z) +
              ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖ ^ 2 =
            ‖accPGX f gradF g ℓ a b x₀ 1 - z‖ ^ 2 - ‖x₀ - z‖ ^ 2 := by
          rw [add_comm]
          exact hpyth
        rw [hc1, hc2, hpyth'] at hmul
        linarith [sq_nonneg ‖accPGX f gradF g ℓ a b x₀ 1 - x₀‖]
      exact this)
  | succ m hm ih =>
    have hm_le_k : m ≤ k := Nat.le_of_succ_le hsk
    have hstep := omegaSeq_succ_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hz
      hm hsk hδ hz_sig
    have hih := ih hm_le_k
    have hγ0 : 0 ≤ momentumGamma a b m := momentumGamma_nonneg ha1 hb1 m
    have hγ1 : momentumGamma a b m ≤ 1 := by
      have hle := momentumGamma_le ha0 ha1 hb1 hb2 hm
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
      have hdiv_le : ((m : ℝ) - 1) / ((m : ℝ) + 1 / 2) ≤ 1 := by
        rw [div_le_one hm_pos]; linarith
      exact hle.trans hdiv_le
    have hIco_sum : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco_sum, Finset.sum_insert (by simp)]
    have hprod_mm1 : ∏ q ∈ Finset.Ico m (m + 1), momentumGamma a b q = momentumGamma a b m := by
      have hI : Finset.Ico m (m + 1) = {m} := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hI, Finset.prod_singleton]
    rw [hprod_mm1]
    have hprod_split :
        momentumGamma a b m *
          (3 * ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p m, momentumGamma a b q) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
          ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2) +
          momentumGamma a b m *
            (2 * ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2) =
        3 * (momentumGamma a b m *
              ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2 +
            ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p (m + 1), momentumGamma a b q) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) := by
      have hrest :
          momentumGamma a b m *
            ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p m, momentumGamma a b q) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
          ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p (m + 1), momentumGamma a b q) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpm : p ≤ m := (Finset.mem_Ico.1 hp).2.le
        have hI : Finset.Ico p (m + 1) = insert m (Finset.Ico p m) := by
          ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp), mul_assoc]
      calc
        momentumGamma a b m *
            (3 * ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p m, momentumGamma a b q) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
            ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2) +
            momentumGamma a b m *
              (2 * ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2)
            = 3 * (momentumGamma a b m *
                  ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2 +
                momentumGamma a b m *
                  ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p m, momentumGamma a b q) *
                    ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) := by
              ring
        _ = 3 * (momentumGamma a b m *
                  ‖accPGX f gradF g ℓ a b x₀ m - accPGX f gradF g ℓ a b x₀ (m - 1)‖ ^ 2 +
                ∑ p ∈ Finset.Ico 1 m, (∏ q ∈ Finset.Ico p (m + 1), momentumGamma a b q) *
                  ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2) := by
              rw [hrest]
    have hδ_step : momentumGamma a b m * ((m : ℝ) * ((2 / ℓ) * δ)) + (2 / ℓ) * δ ≤
        ((m + 1 : ℕ) : ℝ) * ((2 / ℓ) * δ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * ((2 / ℓ) * δ) := by positivity
      nlinarith
    simp only [Nat.add_sub_cancel]
    nlinarith [mul_le_mul_of_nonneg_left hih hγ0]

/-- Quantitative slack version of Lemma 15 (i) (`\label{thm:omega nu:omega}`): if
`-δ ≤ sigmaSeq ... k z` with `0 ≤ δ`, then `\sum_{s=1}^r \omega_s(z) \le`
`\sum_{s=1}^r (6s - 5) ‖x^s - x^{s-1}‖^2 + r(r + 1) δ / ℓ`. -/
theorem sum_omegaSeq_le_of_neg_le
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {z : E} (hz : z ∈ effDomain g)
    {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz_sig : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ k z) :
    ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s z ≤
      ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
        ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 +
      (r : ℝ) * ((r : ℝ) + 1) / ℓ * δ := by
  have hsum_s : ∑ s ∈ Finset.Icc 1 r, (s : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) / 2 := by
    clear hr1 hrk
    refine le_of_eq ?_
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.cast_add,
        Nat.cast_one]
      ring
  have h1 :
      ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s z ≤
        3 * ∑ s ∈ Finset.Icc 1 r, ∑ p ∈ Finset.Ico 1 s,
          (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
        ∑ s ∈ Finset.Icc 1 r,
          ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 +
        (∑ s ∈ Finset.Icc 1 r, (s : ℝ)) * ((2 / ℓ) * δ) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hs
    exact omegaSeq_le_sum_prod hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hz
      hs1 (hsr.trans hrk) hδ hz_sig
  have htri :
      ∑ s ∈ Finset.Icc 1 r, ∑ p ∈ Finset.Ico 1 s,
        (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
      ∑ s ∈ Finset.Icc 1 r,
        (∑ u ∈ Finset.Icc s (r - 1), ∏ q ∈ Finset.Icc s u, momentumGamma a b q) *
          ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 := by
    have hite :
        ∑ s ∈ Finset.Icc 1 r, ∑ p ∈ Finset.Ico 1 s,
          (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
            ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 =
        ∑ s ∈ Finset.Icc 1 r, ∑ p ∈ Finset.Icc 1 r,
          if p < s then
            (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
              ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2
          else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr := (Finset.mem_Icc.1 hs).2
      rw [← Finset.sum_filter]
      congr 1
      ext p; simp only [Finset.mem_Ico, Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.1 hs
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_bij (fun p _ ↦ p - 1)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        omega)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
        omega)
      (fun u hu ↦ by
        simp only [Finset.mem_Icc] at hu
        refine ⟨u + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩,
          Nat.add_sub_cancel u 1⟩)
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp
        congr 1
        ext q
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega)
  have hmain_sum :
      3 * ∑ s ∈ Finset.Icc 1 r, ∑ p ∈ Finset.Ico 1 s,
        (∏ q ∈ Finset.Ico p s, momentumGamma a b q) *
          ‖accPGX f gradF g ℓ a b x₀ p - accPGX f gradF g ℓ a b x₀ (p - 1)‖ ^ 2 +
      ∑ s ∈ Finset.Icc 1 r,
        ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 ≤
      ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
        ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 := by
    rw [htri, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs1 := (Finset.mem_Icc.1 hs).1
    have hprod := sum_prod_momentumGamma_le ha0 ha1 hb1 hb2 hs1 (r := r - 1)
    have hcoeff : 3 * (∑ u ∈ Finset.Icc s (r - 1), ∏ q ∈ Finset.Icc s u, momentumGamma a b q) + 1 ≤
        6 * (s : ℝ) - 5 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (sq_nonneg ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖)
    linarith
  have hδ_tail : (∑ s ∈ Finset.Icc 1 r, (s : ℝ)) * ((2 / ℓ) * δ) ≤
      (r : ℝ) * ((r : ℝ) + 1) / ℓ * δ := by
    have hmul := mul_le_mul_of_nonneg_right hsum_s (show 0 ≤ (2 / ℓ) * δ by positivity)
    refine hmul.trans_eq ?_
    field_simp [hℓ_pos.ne']
  linarith

/-- Lemma 15 (i) (`\label{thm:omega nu:omega}`): if `0 ≤ sigmaSeq ... k z`, then
`\sum_{s=1}^r \omega_s(z) \le \sum_{s=1}^r (6s - 5) ‖x^s - x^{s-1}‖^2` for all `1 ≤ r ≤ k`. -/
theorem sum_omegaSeq_le
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) {z : E} (hz : z ∈ effDomain g)
    {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (hz_sig : 0 ≤ sigmaSeq f gradF g ℓ a b x₀ k z) :
    ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s z ≤
      ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
        ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 := by
  have h := sum_omegaSeq_le_of_neg_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2
    hx₀ hz hr1 hrk le_rfl (by simpa only [neg_zero] using hz_sig)
  simpa only [mul_zero, add_zero] using h

/-- Theorem 12 (i) (`\label{thm:main convergence:bound}`): when `a > 0` and
`HasBoundedLevelRadius f g x₀`, the sequence `{x^k}` generated by Algorithm 3.1
(`\label{alg:acc-pgm general}`) is bounded. -/
theorem accPGX_bounded [ProperSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    ∃ C : ℝ, ∀ k : ℕ, ‖accPGX f gradF g ℓ a b x₀ k - x₀‖ ≤ C := by
  have hsum :=
    summable_mul_norm_sub_accPGX_sq hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  set S_inf : ℝ := ∑' m : ℕ,
    (m : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (m + 1) - accPGX f gradF g ℓ a b x₀ m‖ ^ 2
  set B_inf : ℝ :=
    ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 + 7 * S_inf
  have hS_nonneg : 0 ≤ S_inf :=
    tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
  have hB_nonneg : 0 ≤ B_inf := by positivity
  have hR_nonneg : 0 ≤ levelRadius f g x₀ := levelRadius_nonneg hb
  refine ⟨Real.sqrt (levelRadius f g x₀) + Real.sqrt (levelRadius f g x₀ + B_inf), fun k ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [accPGX_zero, sub_self, norm_zero]
    positivity
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    obtain ⟨z, _, hz_lvl0, hz_sig, hz_norm⟩ :=
      exists_weakParetoOpt_dominating_le_levelRadius hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
        ha1 hb1 hx₀ hb k
    have hz_dom : z ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hz_lvl0
    have hnu_k : nuSeq f gradF g ℓ a b x₀ k z ≤ ‖x₀ - z‖ ^ 2 :=
      (nuSeq_antitone f gradF g ℓ a b x₀ z hk1).trans (nuSeq_one_le f gradF g ℓ a b x₀ z)
    have hω_k :=
      sum_omegaSeq_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0.le ha1 hb1 hb2 hx₀ hz_dom
        hk1 le_rfl hz_sig
    have h6_le :
        ∑ s ∈ Finset.Icc 1 k, (6 * (s : ℝ) - 5) *
          ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 ≤
        B_inf := by
      have hpt :
          ∑ s ∈ Finset.Icc 1 k, (6 * (s : ℝ) - 5) *
            ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 ≤
          ∑ s ∈ Finset.Icc 1 k,
            ((if s = 1 then
                ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 else 0) +
              7 * (((s - 1 : ℕ) : ℝ) *
                ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        rcases eq_or_ne s 1 with rfl | hs_ne1
        · simp; norm_num
        · have hs2 : 2 ≤ s := by omega
          have hsq_nn : 0 ≤ ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 :=
            sq_nonneg _
          have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            rw [Nat.cast_sub hs1, Nat.cast_one]
          have hcoeff : 6 * (s : ℝ) - 5 ≤ 7 * ((s : ℝ) - 1) := by
            have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
            linarith
          simp only [hs_ne1, ↓reduceIte, zero_add, hcast]
          nlinarith
      rw [Finset.sum_add_distrib] at hpt
      have hite :
          ∑ s ∈ Finset.Icc 1 k,
            (if s = 1 then
              ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 else 0) ≤
          ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      have heq_sum :
          ∑ s ∈ Finset.Icc 1 k,
            7 * (((s - 1 : ℕ) : ℝ) *
              ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2) =
          7 * ∑ m ∈ Finset.range k,
            (m : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (m + 1) - accPGX f gradF g ℓ a b x₀ m‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ s - 1)
          (fun s hs ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hs; omega))
          (fun s₁ hs₁ s₂ hs₂ heq ↦ by
            have := Finset.mem_Icc.1 hs₁; have := Finset.mem_Icc.1 hs₂; omega)
          (fun m hm ↦ ⟨m + 1,
            Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le m),
              Nat.succ_le_of_lt (Finset.mem_range.1 hm)⟩,
            Nat.add_sub_cancel m 1⟩)
          (fun s hs ↦ ?_)
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        rw [Nat.sub_add_cancel hs1]
      have h7 :
          ∑ s ∈ Finset.Icc 1 k,
            7 * (((s - 1 : ℕ) : ℝ) *
              ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2) ≤
          7 * S_inf := by
        rw [heq_sum]
        exact mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range k) fun m _ ↦ by positivity) (by norm_num)
      dsimp only [B_inf]
      linarith
    have hxk_z_sq : ‖accPGX f gradF g ℓ a b x₀ k - z‖ ^ 2 ≤ levelRadius f g x₀ + B_inf := by
      rw [nuSeq] at hnu_k
      have hx0_z : ‖x₀ - z‖ ^ 2 = ‖z - x₀‖ ^ 2 := by rw [norm_sub_rev]
      linarith
    have htri : ‖accPGX f gradF g ℓ a b x₀ k - x₀‖ ≤
        ‖z - x₀‖ + ‖accPGX f gradF g ℓ a b x₀ k - z‖ := by
      calc
        ‖accPGX f gradF g ℓ a b x₀ k - x₀‖
            = ‖(z - x₀) + (accPGX f gradF g ℓ a b x₀ k - z)‖ := by congr 1; abel
        _ ≤ ‖z - x₀‖ + ‖accPGX f gradF g ℓ a b x₀ k - z‖ := norm_add_le _ _
    exact htri.trans (add_le_add (Real.le_sqrt_of_sq_le hz_norm) (Real.le_sqrt_of_sq_le hxk_z_sq))

/-- Theorem 12 (i) (`\label{thm:main convergence:bound}`, accumulation point existence):
when `a > 0` in a proper Hilbert space, `{x^k}` has at least one accumulation point. -/
theorem exists_subseq_tendsto_accPGX [ProperSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    ∃ zBar : E, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun j ↦ accPGX f gradF g ℓ a b x₀ (φ j)) atTop (𝓝 zBar) := by
  obtain ⟨C, hC⟩ :=
    accPGX_bounded hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  have hmem : ∀ k : ℕ, accPGX f gradF g ℓ a b x₀ k ∈ Metric.closedBall x₀ (max C 0) := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hC k).trans (le_max_left C 0)
  obtain ⟨zBar, _, φ, hφ_mono, hφ⟩ := (isCompact_closedBall x₀ (max C 0)).tendsto_subseq hmem
  exact ⟨zBar, φ, hφ_mono, hφ⟩

end OmegaBoundAndBoundedness

/-! ### Corollary 4 (`\label{thm:accumulation point}`), Lemma 16 (`\label{thm:convergence norm}`),
and Theorem 12 (ii) (`\label{thm:main convergence:Pareto}`) -/

section GlobalConvergence

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι] [CompleteSpace E]

/-- Any accumulation point of `{x^k}` belongs to `levelSet f g (objective f g x₀)` and hence
to `effDomain g`. -/
theorem mem_levelSet_of_subseq_tendsto
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b)
    {x₀ zBar : E} (hx₀ : x₀ ∈ effDomain g)
    {φ : ℕ → ℕ} (hφ : Tendsto (fun j ↦ accPGX f gradF g ℓ a b x₀ (φ j)) atTop (𝓝 zBar)) :
    zBar ∈ levelSet f g (objective f g x₀) := by
  intro i
  have hclosed := isClosed_sublevel_objective hf_lip hbot hlsc i (objective f g x₀ i)
  exact hclosed.mem_of_tendsto hφ (Eventually.of_forall fun j ↦
    objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ (φ j) i)

/-- Corollary 4 (`\label{thm:accumulation point}`): every accumulation point of Algorithm 3.1
(`\label{alg:acc-pgm general}`) is weakly Pareto optimal (`zBar ∈ weakParetoOpt f g`). -/
theorem mem_weakParetoOpt_of_subseq_tendsto
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ zBar : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ : Tendsto (fun j ↦ accPGX f gradF g ℓ a b x₀ (φ j)) atTop (𝓝 zBar)) :
    zBar ∈ weakParetoOpt f g := by
  have hz_lvl := mem_levelSet_of_subseq_tendsto hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    ha1 hb1 hx₀ hφ
  have hz_dom : zBar ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hz_lvl
  rw [mem_weakParetoOpt_iff]
  intro w hw
  have hw_lvl : w ∈ levelSet f g (objective f g x₀) := fun i ↦ (hw i).le.trans (hz_lvl i)
  have hw_dom : w ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hw_lvl
  set η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
    (objective f g zBar i).toReal - (objective f g w i).toReal
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]
    intro i _
    have hwi := hw i
    rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i,
      objective_eq_coe_of_mem_effDomain hbot hz_dom i, EReal.coe_lt_coe_iff] at hwi
    rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i,
      objective_eq_coe_of_mem_effDomain hbot hz_dom i, EReal.toReal_coe, EReal.toReal_coe]
    linarith
  have hev_i : ∀ i : ι, ∀ᶠ j in atTop,
      (objective f g zBar i).toReal - η / 2 ≤
        (objective f g (accPGX f gradF g ℓ a b x₀ (φ j)) i).toReal := by
    intro i
    have hclosed := isClosed_sublevel_objective hf_lip hbot hlsc i
      (((objective f g zBar i).toReal - η / 2 : ℝ) : EReal)
    have hmem_compl : zBar ∈ {x : E | objective f g x i ≤
        (((objective f g zBar i).toReal - η / 2 : ℝ) : EReal)}ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i, EReal.toReal_coe, EReal.coe_lt_coe_iff]
      linarith
    filter_upwards [hφ (hclosed.isOpen_compl.mem_nhds hmem_compl)] with j hj
    have hxj_lvl : accPGX f gradF g ℓ a b x₀ (φ j) ∈ levelSet f g (objective f g x₀) :=
      fun r ↦ objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ (φ j) r
    have hxj_dom : accPGX f gradF g ℓ a b x₀ (φ j) ∈ effDomain g :=
      mem_effDomain_of_mem_levelSet hx₀ hxj_lvl
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hj
    rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i, EReal.coe_lt_coe_iff] at hj
    rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i, EReal.toReal_coe]
    exact hj.le
  have hev_all : ∀ᶠ j in atTop,
      η / 2 ≤ (meritFn f g (accPGX f gradF g ℓ a b x₀ (φ j))).toReal := by
    filter_upwards [eventually_all.2 hev_i, Filter.eventually_ge_atTop 1] with j hj hj1
    have hxj_lvl : accPGX f gradF g ℓ a b x₀ (φ j) ∈ levelSet f g (objective f g x₀) :=
      fun r ↦ objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1 hx₀ (φ j) r
    have hxj_dom : accPGX f gradF g ℓ a b x₀ (φ j) ∈ effDomain g :=
      mem_effDomain_of_mem_levelSet hx₀ hxj_lvl
    have hbound : ((η / 2 : ℝ) : EReal) ≤ meritFn f g (accPGX f gradF g ℓ a b x₀ (φ j)) := by
      rw [meritFn_eq_of_mem_effDomain hxj_dom]
      refine le_iSup_of_le w ?_
      rw [Finset.le_inf'_iff]
      intro i _
      have hji := hj i
      have hη_le : η ≤ (objective f g zBar i).toReal - (objective f g w i).toReal :=
        Finset.inf'_le _ (Finset.mem_univ i)
      rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i, EReal.toReal_coe] at hji
      rw [objective_eq_coe_of_mem_effDomain hbot hw_dom i, EReal.toReal_coe] at hη_le
      rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i,
        objective_eq_coe_of_mem_effDomain hbot hw_dom i, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    have htop : meritFn f g (accPGX f gradF g ℓ a b x₀ (φ j)) ≠ ⊤ := by
      have hφ_pos : 1 ≤ φ j := hj1.trans (hφ_mono.id_le j)
      have hle := meritFn_accPGX_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2
        hx₀ hb hφ_pos
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have hbot_m : meritFn f g (accPGX f gradF g ℓ a b x₀ (φ j)) ≠ ⊥ :=
      ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (meritFn_nonneg hbot _))
    rw [← EReal.coe_toReal htop hbot_m, EReal.coe_le_coe_iff] at hbound
    exact hbound
  have hbigO :=
    isBigO_meritFn_accPGX hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  have htend_zero :
      Tendsto (fun j : ℕ ↦ (meritFn f g (accPGX f gradF g ℓ a b x₀ (φ j))).toReal)
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_def, one_div] using hinv
    exact (hbigO.trans_tendsto h1).comp hφ_mono.tendsto_atTop
  have hlim_ge : η / 2 ≤ 0 := ge_of_tendsto htend_zero hev_all
  linarith

/-- Lemma 16 (`\label{thm:convergence norm}`): when `a > 0`, for any accumulation point `zBar`
of `{x^k}`, the sequences `k ↦ ‖x^k - zBar‖^2` and `k ↦ ‖x^k - zBar‖` converge. -/
theorem tendsto_norm_sub_of_subseq_tendsto
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ zBar : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ : Tendsto (fun j ↦ accPGX f gradF g ℓ a b x₀ (φ j)) atTop (𝓝 zBar)) :
    (∃ r : ℝ, Tendsto (fun k : ℕ ↦ ‖accPGX f gradF g ℓ a b x₀ k - zBar‖ ^ 2) atTop (𝓝 r)) ∧
      (∃ d : ℝ, Tendsto (fun k : ℕ ↦ ‖accPGX f gradF g ℓ a b x₀ k - zBar‖) atTop (𝓝 d)) := by
  have hz_lvl := mem_levelSet_of_subseq_tendsto hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
    ha1 hb1 hx₀ hφ
  have hz_dom : zBar ∈ effDomain g := mem_effDomain_of_mem_levelSet hx₀ hz_lvl
  have hsum :=
    summable_mul_norm_sub_accPGX_sq hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  set S_inf : ℝ := ∑' m : ℕ,
    (m : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (m + 1) - accPGX f gradF g ℓ a b x₀ m‖ ^ 2
  set B_inf : ℝ :=
    ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 + 7 * S_inf
  have hS_nonneg : 0 ≤ S_inf :=
    tsum_nonneg fun m ↦ mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
  have hB_nonneg : 0 ≤ B_inf := by positivity
  have hω_bnd : ∀ r : ℕ,
      ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s zBar ≤ B_inf := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [Order.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty]
      exact hB_nonneg
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 hr0
      have hω_le :
          ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s zBar ≤
            ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
              ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hr_pos : (0 : ℝ) < (r : ℝ) * ((r : ℝ) + 1) := by positivity
        set δ : ℝ := ε * ℓ / ((r : ℝ) * ((r : ℝ) + 1))
        have hδ_pos : 0 < δ := by positivity
        have hev_i : ∀ i : ι, ∀ᶠ j in atTop,
            -δ ≤ (objective f g (accPGX f gradF g ℓ a b x₀ (φ j)) i).toReal -
              (objective f g zBar i).toReal := by
          intro i
          have hclosed := isClosed_sublevel_objective hf_lip hbot hlsc i
            (((objective f g zBar i).toReal - δ : ℝ) : EReal)
          have hmem_compl : zBar ∈ {x : E | objective f g x i ≤
              (((objective f g zBar i).toReal - δ : ℝ) : EReal)}ᶜ := by
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
            rw [objective_eq_coe_of_mem_effDomain hbot hz_dom i, EReal.toReal_coe,
              EReal.coe_lt_coe_iff]
            linarith
          filter_upwards [hφ (hclosed.isOpen_compl.mem_nhds hmem_compl)] with j hj
          have hxj_lvl : accPGX f gradF g ℓ a b x₀ (φ j) ∈ levelSet f g (objective f g x₀) :=
            fun m ↦ objective_accPGX_le_zero hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha1 hb1
              hx₀ (φ j) m
          have hxj_dom : accPGX f gradF g ℓ a b x₀ (φ j) ∈ effDomain g :=
            mem_effDomain_of_mem_levelSet hx₀ hxj_lvl
          rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hj
          rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i, EReal.coe_lt_coe_iff] at hj
          rw [objective_eq_coe_of_mem_effDomain hbot hxj_dom i, EReal.toReal_coe]
          linarith
        have hev_r : ∀ᶠ j in atTop, r ≤ φ j :=
          hφ_mono.tendsto_atTop (eventually_ge_atTop r)
        obtain ⟨j, hj_all, hj_r⟩ := ((eventually_all.2 hev_i).and hev_r).exists
        have hle_sig : -δ ≤ sigmaSeq f gradF g ℓ a b x₀ (φ j) zBar := by
          rw [sigmaSeq_def, Finset.le_inf'_iff]
          intro i _; exact hj_all i
        have hbound := sum_omegaSeq_le_of_neg_le hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
          ha0.le ha1 hb1 hb2 hx₀ hz_dom hr1 hj_r hδ_pos.le hle_sig
        have hδ_eq : (r : ℝ) * ((r : ℝ) + 1) / ℓ * δ = ε := by
          dsimp only [δ]
          field_simp [hℓ_pos.ne', hr_pos.ne']
        linarith
      have hpt :
          ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
            ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 ≤
          ∑ s ∈ Finset.Icc 1 r,
            ((if s = 1 then
                ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 else 0) +
              7 * (((s - 1 : ℕ) : ℝ) *
                ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        rcases eq_or_ne s 1 with rfl | hs_ne1
        · simp; norm_num
        · have hs2 : 2 ≤ s := by omega
          have hsq_nn : 0 ≤ ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 :=
            sq_nonneg _
          have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
            rw [Nat.cast_sub hs1, Nat.cast_one]
          have hcoeff : 6 * (s : ℝ) - 5 ≤ 7 * ((s : ℝ) - 1) := by
            have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
            linarith
          simp only [hs_ne1, ↓reduceIte, zero_add, hcast]
          nlinarith
      rw [Finset.sum_add_distrib] at hpt
      have hite :
          ∑ s ∈ Finset.Icc 1 r,
            (if s = 1 then
              ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 else 0) ≤
          ‖accPGX f gradF g ℓ a b x₀ 1 - accPGX f gradF g ℓ a b x₀ 0‖ ^ 2 := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      have heq_sum :
          ∑ s ∈ Finset.Icc 1 r,
            7 * (((s - 1 : ℕ) : ℝ) *
              ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2) =
          7 * ∑ m ∈ Finset.range r,
            (m : ℝ) * ‖accPGX f gradF g ℓ a b x₀ (m + 1) - accPGX f gradF g ℓ a b x₀ m‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ s - 1)
          (fun s hs ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hs; omega))
          (fun s₁ hs₁ s₂ hs₂ heq ↦ by
            have := Finset.mem_Icc.1 hs₁; have := Finset.mem_Icc.1 hs₂; omega)
          (fun m hm ↦ ⟨m + 1,
            Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le m),
              Nat.succ_le_of_lt (Finset.mem_range.1 hm)⟩,
            Nat.add_sub_cancel m 1⟩)
          (fun s hs ↦ ?_)
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        rw [Nat.sub_add_cancel hs1]
      have h7 :
          ∑ s ∈ Finset.Icc 1 r,
            7 * (((s - 1 : ℕ) : ℝ) *
              ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2) ≤
          7 * S_inf := by
        rw [heq_sum]
        exact mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range r) fun m _ ↦ by positivity) (by norm_num)
      have h6_le :
          ∑ s ∈ Finset.Icc 1 r, (6 * (s : ℝ) - 5) *
            ‖accPGX f gradF g ℓ a b x₀ s - accPGX f gradF g ℓ a b x₀ (s - 1)‖ ^ 2 ≤
          B_inf := by
        dsimp only [B_inf]
        linarith
      exact hω_le.trans h6_le
  set Ω : ℕ → ℝ := fun r ↦ ∑ s ∈ Finset.Icc 1 r, omegaSeq f gradF g ℓ a b x₀ s zBar
  have hΩ_mono : Monotone Ω := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    dsimp only [Ω]
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    linarith [omegaSeq_nonneg f gradF g ℓ a b x₀ (r + 1) zBar]
  have hΩ_bdd : BddAbove (Set.range Ω) := ⟨B_inf, by rintro _ ⟨r, rfl⟩; exact hω_bnd r⟩
  have hΩ_tendsto : Tendsto Ω atTop (𝓝 (⨆ r, Ω r)) := tendsto_atTop_ciSup hΩ_mono hΩ_bdd
  have hnu_bdd : BddBelow (Set.range fun r : ℕ ↦ nuSeq f gradF g ℓ a b x₀ r zBar) := by
    refine ⟨-B_inf, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only [nuSeq]
    have h1 := hω_bnd m
    have h2 : 0 ≤ ‖accPGX f gradF g ℓ a b x₀ m - zBar‖ ^ 2 := sq_nonneg _
    linarith
  have hnu_tendsto :
      Tendsto (fun r : ℕ ↦ nuSeq f gradF g ℓ a b x₀ r zBar) atTop
        (𝓝 (⨅ r, nuSeq f gradF g ℓ a b x₀ r zBar)) :=
    tendsto_atTop_ciInf (nuSeq_antitone f gradF g ℓ a b x₀ zBar) hnu_bdd
  have hsq_eq :
      (fun k : ℕ ↦ ‖accPGX f gradF g ℓ a b x₀ k - zBar‖ ^ 2) =
        fun k : ℕ ↦ nuSeq f gradF g ℓ a b x₀ k zBar + Ω k := by
    ext k
    dsimp only [nuSeq]
    change ‖accPGX f gradF g ℓ a b x₀ k - zBar‖ ^ 2 =
      (‖accPGX f gradF g ℓ a b x₀ k - zBar‖ ^ 2 -
        ∑ s ∈ Finset.Icc 1 k, omegaSeq f gradF g ℓ a b x₀ s zBar) +
      ∑ s ∈ Finset.Icc 1 k, omegaSeq f gradF g ℓ a b x₀ s zBar
    ring
  refine ⟨⟨(⨅ r, nuSeq f gradF g ℓ a b x₀ r zBar) + (⨆ r, Ω r), ?_⟩, ?_⟩
  · rw [hsq_eq]
    exact hnu_tendsto.add hΩ_tendsto
  · have hsqrt :
        Tendsto (fun k : ℕ ↦ ‖accPGX f gradF g ℓ a b x₀ k - zBar‖) atTop
          (𝓝 (Real.sqrt ((⨅ r, nuSeq f gradF g ℓ a b x₀ r zBar) + (⨆ r, Ω r)))) := by
      have h := (hnu_tendsto.add hΩ_tendsto).sqrt
      refine h.congr fun k ↦ ?_
      have hk := congr_fun hsq_eq k
      rw [← hk, Real.sqrt_sq (norm_nonneg _)]
    exact ⟨_, hsqrt⟩

/-- Theorem 12 (ii) (`\label{thm:main convergence:Pareto}`): in a proper Hilbert space `E`,
when `a > 0` and `HasBoundedLevelRadius f g x₀`, the full sequence `{x^k}` generated by
Algorithm 3.1 (`\label{alg:acc-pgm general}`) converges to a weakly Pareto optimal point
`xStar ∈ weakParetoOpt f g`. -/
theorem accPGX_tendsto_weakParetoOpt [ProperSpace E]
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : maxLipschitz L ≤ ℓ) (hℓ_pos : 0 < ℓ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb1 : a ^ 2 / 4 ≤ b) (hb2 : b ≤ 1 / 4)
    {x₀ : E} (hx₀ : x₀ ∈ effDomain g) (hb : HasBoundedLevelRadius f g x₀) :
    ∃ xStar : E, xStar ∈ weakParetoOpt f g ∧
      Tendsto (accPGX f gradF g ℓ a b x₀) atTop (𝓝 xStar) := by
  obtain ⟨zBar₁, φ₁, hφ₁_mono, hφ₁⟩ :=
    exists_subseq_tendsto_accPGX hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  have hz₁_pareto : zBar₁ ∈ weakParetoOpt f g :=
    mem_weakParetoOpt_of_subseq_tendsto hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
      ha0.le ha1 hb1 hb2 hx₀ hb hφ₁_mono hφ₁
  refine ⟨zBar₁, hz₁_pareto, ?_⟩
  obtain ⟨C, hC⟩ :=
    accPGX_bounded hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos ha0 ha1 hb1 hb2 hx₀ hb
  have hball : ∀ k : ℕ, accPGX f gradF g ℓ a b x₀ k ∈ Metric.closedBall x₀ (max C 0) := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hC k).trans (le_max_left C 0)
  rw [tendsto_nhds]
  intro U hU hz₁U
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, accPGX f gradF g ℓ a b x₀ k ∉ U :=
    Filter.not_eventually.1 hnot
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨zBar₂, _, θ, hθ_mono, hθ⟩ :=
    (isCompact_closedBall x₀ (max C 0)).tendsto_subseq fun j ↦ hball (ψ j)
  have hφ₂_mono : StrictMono (ψ ∘ θ) := hψ_mono.comp hθ_mono
  obtain ⟨⟨r₁, hr₁⟩, _⟩ :=
    tendsto_norm_sub_of_subseq_tendsto hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
      ha0 ha1 hb1 hb2 hx₀ hb hφ₁_mono hφ₁
  obtain ⟨⟨r₂, hr₂⟩, _⟩ :=
    tendsto_norm_sub_of_subseq_tendsto hf_conv hf_lip hbot hconv hlsc hℓ hℓ_pos
      ha0 ha1 hb1 hb2 hx₀ hb hφ₂_mono hθ
  have hdiff_tendsto :
      Tendsto (fun k : ℕ ↦
          ‖accPGX f gradF g ℓ a b x₀ k - zBar₁‖ ^ 2 -
            ‖accPGX f gradF g ℓ a b x₀ k - zBar₂‖ ^ 2)
        atTop (𝓝 (r₁ - r₂)) := hr₁.sub hr₂
  have hcont_diff :
      Continuous fun y : E ↦ ‖y - zBar₁‖ ^ 2 - ‖y - zBar₂‖ ^ 2 :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub
      ((continuous_id.sub continuous_const).norm.pow 2)
  have hlim1 :
      Tendsto (fun j : ℕ ↦
          ‖accPGX f gradF g ℓ a b x₀ (φ₁ j) - zBar₁‖ ^ 2 -
            ‖accPGX f gradF g ℓ a b x₀ (φ₁ j) - zBar₂‖ ^ 2)
        atTop (𝓝 (‖zBar₁ - zBar₁‖ ^ 2 - ‖zBar₁ - zBar₂‖ ^ 2)) :=
    (hcont_diff.tendsto zBar₁).comp hφ₁
  have hlim2 :
      Tendsto (fun j : ℕ ↦
          ‖accPGX f gradF g ℓ a b x₀ ((ψ ∘ θ) j) - zBar₁‖ ^ 2 -
            ‖accPGX f gradF g ℓ a b x₀ ((ψ ∘ θ) j) - zBar₂‖ ^ 2)
        atTop (𝓝 (‖zBar₂ - zBar₁‖ ^ 2 - ‖zBar₂ - zBar₂‖ ^ 2)) :=
    (hcont_diff.tendsto zBar₂).comp hθ
  have heq1 : r₁ - r₂ = -‖zBar₁ - zBar₂‖ ^ 2 := by
    have h := tendsto_nhds_unique (hdiff_tendsto.comp hφ₁_mono.tendsto_atTop) hlim1
    simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub] using h
  have heq2 : r₁ - r₂ = ‖zBar₁ - zBar₂‖ ^ 2 := by
    have h := tendsto_nhds_unique (hdiff_tendsto.comp hφ₂_mono.tendsto_atTop) hlim2
    rw [sub_self, norm_zero, zero_pow (by norm_num), sub_zero, norm_sub_rev zBar₂ zBar₁] at h
    exact h
  have hnorm_zero : ‖zBar₁ - zBar₂‖ ^ 2 = 0 := by linarith
  have hz_eq : zBar₂ = zBar₁ := by
    have : ‖zBar₁ - zBar₂‖ = 0 := sq_eq_zero_iff.1 hnorm_zero
    exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
  rw [hz_eq] at hθ
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 (hθ (hU.mem_nhds hz₁U))
  exact hψ_not (θ j) (hj j le_rfl)

end GlobalConvergence

end Papers.arxiv_2205_05262

end

