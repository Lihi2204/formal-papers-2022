module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.BinaryTreeExample
public import Papers.arxiv_2205_04535.CoveringTime
public import Papers.arxiv_2205_04535.GraphExamples
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Repeated Averages on Graphs: Counterexamples for Compiled-Source Discrepancies

Compiling counterexamples on canonical connected graphs for each compiled-source discrepancy
documented in `README.md#formalization-notes` for Movassagh–Szegedy–Wang (`arXiv:2205.04535`):

1. **Unrounded continuous mixing-time upper bounds** (`Cor:L2mixing`, `thm: t_1`, `cor: t_12`,
   `thm: t_12,delocalize`, `eg: complete, L2`, `eg: star, L2`, `eg: binary tree, L2`,
   `eg: complete, t12`):
   - `erratum_L2_unrounded_upper_counterexample` (`K_3`, `ε = 4 / 5`),
   - `erratum_L1_and_L21_unrounded_upper_counterexample` (`K_2`, `ε = 9 / 10`),
   - `erratum_star_L2_unrounded_upper_counterexample` (`S_2`, `ε = 9 / 10`),
   - `erratum_binTree_L2_unrounded_upper_counterexample` (`B_7`, `ε = 199 / 200`).
2. **Binary tree spectral upper bound at height `h = 1` (`n = 3`)** (`eg: binary tree, L2`):
   - `erratum_binTree_h1_algebraicConnectivity`: `λ₂(B_3) = 1`, falsifying `λ₂(B_n) < 2 / n`
     at `n = 3` (holds for all `h ≥ 2`, `n ≥ 7`).
3. **Covering-time proof steps and weighted-averaging generality** (`prop: t_1, alternative bound`,
   `arxiv_MSW.tex:1156–1160, 1188–1191`, and `para: proof covering time`, `2067–2079`):
   - `erratum_covering_proof_endpoint_counterexample` (`K_2`, `ε = 1 / 3`): at `t = T_cov = 1`,
     `‖v(1) - v̄‖₁ = 0 < 1 / 3`, refuting the claimed `t ≤ T_cov` inequality at the endpoint.
   - `erratum_covering_proof_expectation_counterexample` (`K_3`, `ε = 8 / 9`):
     `t_{8/9, 1}(K_3) = 1 < 3 / 2 = 𝔼[τ_{8/9}(0)]`, refuting the inference
     `(∀ t < T, ‖v(t) - v̄‖₁ ≥ ε) ⟹ t_{ε, 1} ≥ 𝔼[T]`.
   - `erratum_weighted_covering_counterexample` (weighted `P_3` with edge probabilities
     `(19/20, 1/20)`, equivalently a 20-edge connected multigraph on 3 vertices, `ε = 199 / 300`):
     `∀ v₀, ‖v₀‖₁ = 1 → 𝔼[‖v(19) - v̄‖₁] ≤ 199 / 300` while `t_cov(1 - 199/300, 2) = 20 > 19`,
     refuting the generality claim (`arxiv_MSW.tex:1188–1191`) and ruling out any
     weight-independent proof of constant `1`.
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

variable {V : Type*}

/-! ### Helpers -/

private lemma top_fin2_edge_eq (e : (⊤ : SimpleGraph (Fin 2)).edgeFinset) :
    e.1 = s((0 : Fin 2), (1 : Fin 2)) := by
  rcases e with ⟨e, he⟩
  have hmem := SimpleGraph.mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := hmem
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

private lemma one_le_mixingTimeL2_of_lt_one [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ mixingTimeL2 G hE ε := by
  by_contra hlt
  push Not at hlt
  have h0 : mixingTimeL2 G hE ε = 0 := by omega
  let S : Set ℕ := {t : ℕ | ∀ v₀ : V → ℝ, l2Norm v₀ = 1 →
    Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ t ω - vecMean v₀))) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log ε⁻¹⌉₊
  have hT_mem : T ∈ S := by
    intro v₀ hv₀
    have hg : 0 < gammaParam G := gammaParam_pos hconn
    have hg1 : 1 ≤ 2 * gammaParam G := one_le_two_mul_gammaParam hconn
    have hv_le : l2Norm (vecMean v₀ - v₀) ≤ 1 := by
      rw [show vecMean v₀ - v₀ = -(v₀ - vecMean v₀) by abel, l2Norm_def, l2NormSq_def]
      simp only [Pi.neg_apply, neg_sq]
      rw [← l2NormSq_def, ← l2Norm_def, ← hv₀]
      exact l2Norm_sub_vecMean_le v₀
    have hT_ge : 4 * gammaParam G * Real.log ε⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
      have : (2 * gammaParam G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
      linarith
    have hexp : (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) ≤ ε := by
      have h1 : 1 - (2 * gammaParam G)⁻¹ ≤ Real.exp (-(2 * gammaParam G)⁻¹) := by
        linarith [Real.add_one_le_exp (-(2 * gammaParam G)⁻¹)]
      have h2 : (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) ≤
          Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by
        calc (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2)
            ≤ (Real.exp (-(2 * gammaParam G)⁻¹)) ^ ((T : ℝ) / 2) :=
              Real.rpow_le_rpow hrate0 h1 (by positivity)
          _ = Real.exp (-(2 * gammaParam G)⁻¹ * ((T : ℝ) / 2)) := (Real.exp_mul _ _).symm
          _ = Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by
              congr 1; field_simp [hg.ne']; ring
      have harg : -(T : ℝ) / (4 * gammaParam G) ≤ Real.log ε := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam G)]
        have hlog : Real.log ε⁻¹ = -Real.log ε := Real.log_inv ε
        nlinarith
      exact h2.trans ((Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log hε0))
    calc Real.sqrt (avgExpect G hE (fun ω ↦ l2NormSq (avgWalk G v₀ T ω - vecMean v₀)))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) * l2Norm (vecMean v₀ - v₀) :=
          l2_convergence_upper hconn hE v₀ T
      _ ≤ ε * 1 := mul_le_mul hexp hv_le (l2Norm_nonneg _) hε0.le
      _ = ε := mul_one ε
  have hmem : mixingTimeL2 G hE ε ∈ S := by
    rw [mixingTimeL2_def]
    exact Nat.sInf_mem ⟨T, hT_mem⟩
  rw [h0] at hmem
  obtain ⟨u, hunorm, husum, _⟩ := SimpleGraph.exists_unit_eigenvector_algebraicConnectivity G
  have hu2 : l2Norm u = 1 := by rw [l2Norm_def, l2NormSq_def, hunorm, Real.sqrt_one]
  have hmean : vecMean u = 0 := by funext x; simp [vecMean_apply, husum]
  have hle := hmem u hu2
  simp only [avgWalk_zero, hmean, sub_zero, avgExpect_const] at hle
  rw [← l2Norm_def, hu2] at hle
  linarith

/-! ### Item 1: Unrounded continuous upper bounds on integer mixing times -/

/-- Counterexample to the unrounded upper bounds of `Cor:L2mixing` (`eq:L2_Mixing`) and
`eg: complete, L2` (`arxiv_MSW.tex:565, 1953`): on `K_3` (`n = 3`, `γ(K_3) = 1`) with
`ε = 4 / 5 ∈ (0, 1)`, `t_{4/5, 2}(K_3) ≥ 1 > 4 γ(K_3) log((4/5)⁻¹) = (2 · 3 - 2) log((4/5)⁻¹)`. -/
theorem erratum_L2_unrounded_upper_counterexample :
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 3)).Connected)
    (1 : ℝ) ≤ (mixingTimeL2 (⊤ : SimpleGraph (Fin 3)) hE (4 / 5) : ℝ) ∧
      4 * gammaParam (⊤ : SimpleGraph (Fin 3)) * Real.log ((4 / 5 : ℝ)⁻¹) <
        (mixingTimeL2 (⊤ : SimpleGraph (Fin 3)) hE (4 / 5) : ℝ) ∧
      (2 * (3 : ℝ) - 2) * Real.log ((4 / 5 : ℝ)⁻¹) <
        (mixingTimeL2 (⊤ : SimpleGraph (Fin 3)) hE (4 / 5) : ℝ) := by
  intro hE
  have h1 : 1 ≤ mixingTimeL2 (⊤ : SimpleGraph (Fin 3)) hE (4 / 5) :=
    one_le_mixingTimeL2_of_lt_one SimpleGraph.connected_top hE (by norm_num) (by norm_num)
  have h1r : (1 : ℝ) ≤ (mixingTimeL2 (⊤ : SimpleGraph (Fin 3)) hE (4 / 5) : ℝ) := by
    exact_mod_cast h1
  have hgam : gammaParam (⊤ : SimpleGraph (Fin 3)) = 1 := by
    rw [gammaParam_top_fin (by omega : 2 ≤ 3)]; norm_num
  have hlog : Real.log ((4 / 5 : ℝ)⁻¹) < 1 / 4 := by
    have hinv : (4 / 5 : ℝ)⁻¹ = 5 / 4 := by norm_num
    rw [hinv]
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)
    linarith
  refine ⟨h1r, ?_, ?_⟩
  · rw [hgam]; linarith
  · linarith

/-- Counterexample to the unrounded upper bounds of `thm: t_1` (`eqn: t_1, first formula`),
`cor: t_12` (`eqn: t_12, first formula`), `thm: t_12,delocalize` (`eqn: t_12, delocalize`), and
`eg: complete, t12` (`arxiv_MSW.tex:602, 1496, 1526, 2394`): on `K_2` (`n = 2`, `γ(K_2) = 1 / 2`,
with a `1`-delocalized unit Fiedler eigenvector `u₂`) and `ε = 9 / 10 ∈ (0, 1)`, both
`t_{9/10, 1}(K_2) ≥ 1` and `t_{9/10, 2 → 1}(K_2) ≥ 1`, whereas
`4 γ(K_2) log(√2 · (9/10)⁻¹) = log(200 / 81) < 1`. -/
theorem erratum_L1_and_L21_unrounded_upper_counterexample :
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 2)).Connected)
    (1 : ℝ) ≤ (mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) ∧
      (1 : ℝ) ≤ (mixingTimeL21 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) ∧
      4 * gammaParam (⊤ : SimpleGraph (Fin 2)) *
          (Real.log (Real.sqrt (Fintype.card (Fin 2) : ℝ)) + Real.log ((9 / 10 : ℝ)⁻¹)) <
        (mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) ∧
      4 * gammaParam (⊤ : SimpleGraph (Fin 2)) *
          Real.log (Real.sqrt (Fintype.card (Fin 2) : ℝ) * (9 / 10 : ℝ)⁻¹) <
        (mixingTimeL21 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) ∧
      ∃ u₂ : Fin 2 → ℝ, l2Norm u₂ = 1 ∧
        (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ u₂ =
          (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity • u₂ ∧
        IsDelocalized u₂ 1 := by
  intro hE
  have hmix1 : 1 ≤ mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) := by
    by_contra hlt
    push Not at hlt
    have h0 : mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) = 0 := by omega
    let S : Set ℕ := {t : ℕ | ∀ v₀ : Fin 2 → ℝ, l1Norm v₀ = 1 →
      avgExpect (⊤ : SimpleGraph (Fin 2)) hE
        (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph (Fin 2)) v₀ t ω - vecMean v₀)) ≤ 9 / 10}
    have hne : S.Nonempty := by
      refine ⟨1, fun v₀ _ ↦ ?_⟩
      have hstep : ∀ ω : ℕ → (⊤ : SimpleGraph (Fin 2)).edgeFinset,
          avgWalk (⊤ : SimpleGraph (Fin 2)) v₀ 1 ω = vecMean v₀ := by
        intro ω
        rw [avgWalk_succ, avgWalk_zero, top_fin2_edge_eq (ω 0)]
        funext k
        fin_cases k <;> simp [avgStep_mk, vecMean_apply, Fin.sum_univ_two] <;> ring
      have hzero : (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph (Fin 2)) v₀ 1 ω - vecMean v₀)) =
          fun _ ↦ (0 : ℝ) := by
        funext ω; rw [hstep ω, sub_self, l1Norm_def]; simp
      rw [hzero, avgExpect_const]; norm_num
    have hmem : mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) ∈ S := by
      rw [mixingTimeL1_def]; exact Nat.sInf_mem hne
    rw [h0] at hmem
    have hle := hmem (stdBasis 0) (l1Norm_stdBasis 0)
    simp only [avgWalk_zero, avgExpect_const] at hle
    have hl1 : l1Norm (stdBasis (0 : Fin 2) - vecMean (stdBasis 0)) = 1 := by
      rw [l1Norm_def, Fin.sum_univ_two]
      simp only [Pi.sub_apply, stdBasis_apply, vecMean_stdBasis, Fintype.card_fin]
      norm_num
    linarith
  have hmix21 : 1 ≤ mixingTimeL21 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) :=
    hmix1.trans (mixingTimeL1_le_mixingTimeL21 SimpleGraph.connected_top hE (by norm_num))
  have h1r : (1 : ℝ) ≤ (mixingTimeL1 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) := by
    exact_mod_cast hmix1
  have h21r : (1 : ℝ) ≤ (mixingTimeL21 (⊤ : SimpleGraph (Fin 2)) hE (9 / 10) : ℝ) := by
    exact_mod_cast hmix21
  have hgam : gammaParam (⊤ : SimpleGraph (Fin 2)) = 1 / 2 := by
    rw [gammaParam_top_fin (by omega : 2 ≤ 2)]; norm_num
  have hlog_eq : Real.log (Real.sqrt 2 * (9 / 10 : ℝ)⁻¹) =
      Real.log (Real.sqrt 2) + Real.log ((9 / 10 : ℝ)⁻¹) :=
    Real.log_mul (by positivity) (by norm_num)
  have hrhs_lt : 4 * gammaParam (⊤ : SimpleGraph (Fin 2)) *
      Real.log (Real.sqrt 2 * (9 / 10 : ℝ)⁻¹) < 1 := by
    rw [hgam]
    have harg : Real.sqrt 2 * (9 / 10 : ℝ)⁻¹ = Real.sqrt (200 / 81 : ℝ) := by
      rw [show (9 / 10 : ℝ)⁻¹ = 10 / 9 by norm_num,
        show (200 / 81 : ℝ) = 2 * (10 / 9) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [harg, Real.log_sqrt (by norm_num)]
    have h200 : (200 / 81 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog200 : Real.log (200 / 81 : ℝ) < 1 := by
      calc Real.log (200 / 81 : ℝ) < Real.log (Real.exp 1) :=
            Real.log_lt_log (by norm_num) h200
        _ = 1 := Real.log_exp 1
    linarith
  let u₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
  have hu2_l2 : l2Norm u₂ = 1 := by
    rw [l2Norm_def, l2NormSq_def, Fin.sum_univ_two]
    have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simp only [u₂, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, neg_sq, hsq]
    norm_num
  have hu2_eig : (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ u₂ =
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity • u₂ := by
    rw [algebraicConnectivity_top_fin (by omega : 2 ≤ 2)]
    funext x
    rw [lapMatrix_top_mulVec_apply, Fin.sum_univ_two]
    fin_cases x <;> simp [u₂]
  have hu2_deloc : IsDelocalized u₂ 1 := by
    rw [isDelocalized_def, hu2_l2, mul_one, one_mul, Fintype.card_fin, l1Norm_def, Fin.sum_univ_two]
    simp only [u₂, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
      field_simp [hne]; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  refine ⟨h1r, h21r, ?_, ?_, u₂, hu2_l2, hu2_eig, hu2_deloc⟩
  · simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [← hlog_eq]; linarith
  · simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith

/-- Counterexample to the unrounded upper bound of `eg: star, L2` (`arxiv_MSW.tex:1972`): on the
star graph `S_2` (`n = 3`, `γ(S_2) = 2`) with `ε = 9 / 10 ∈ (0, 1)`,
`t_{9/10, 2}(S_2) ≥ 1 > (4 · 3 - 4) log((9/10)⁻¹)`. -/
theorem erratum_star_L2_unrounded_upper_counterexample :
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_starGraph (none : Option (Fin 2)))
    (1 : ℝ) ≤ (mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin 2))) hE (9 / 10) : ℝ) ∧
      (4 * (3 : ℝ) - 4) * Real.log ((9 / 10 : ℝ)⁻¹) <
        (mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin 2))) hE (9 / 10) : ℝ) := by
  intro hE
  have h1 : 1 ≤ mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin 2))) hE (9 / 10) :=
    one_le_mixingTimeL2_of_lt_one (SimpleGraph.connected_starGraph _) hE
      (by norm_num) (by norm_num)
  have h1r : (1 : ℝ) ≤
      (mixingTimeL2 (SimpleGraph.starGraph (none : Option (Fin 2))) hE (9 / 10) : ℝ) := by
    exact_mod_cast h1
  have hlog : Real.log ((9 / 10 : ℝ)⁻¹) < 1 / 9 := by
    have hinv : (9 / 10 : ℝ)⁻¹ = 10 / 9 := by norm_num
    rw [hinv]
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9) (by norm_num)
    linarith
  exact ⟨h1r, by linarith⟩

/-- Counterexample to the unrounded upper bound of `eg: binary tree, L2` (`arxiv_MSW.tex:1990`):
on the height-2 balanced full binary tree `B_7` (`n = 7`, `n² - n = 42`) with
`ε = 199 / 200 ∈ (0, 1)`, `t_{199/200, 2}(B_7) ≥ 1 > 4 (n² - n) log((199/200)⁻¹)`. -/
theorem erratum_binTree_L2_unrounded_upper_counterexample [DecidableRel (binTree 2).Adj] :
    let _ : Nontrivial (BinTreeVertex 2) := binTree_nontrivial (by omega)
    let hE := edgeFinset_nonempty_of_connected (binTree_connected 2)
    let n : ℝ := (Fintype.card (BinTreeVertex 2) : ℝ)
    (1 : ℝ) ≤ (mixingTimeL2 (binTree 2) hE (199 / 200) : ℝ) ∧
      4 * (n ^ 2 - n) * Real.log ((199 / 200 : ℝ)⁻¹) <
        (mixingTimeL2 (binTree 2) hE (199 / 200) : ℝ) := by
  intro _ hE n
  have h1 : 1 ≤ mixingTimeL2 (binTree 2) hE (199 / 200) :=
    one_le_mixingTimeL2_of_lt_one (binTree_connected 2) hE (by norm_num) (by norm_num)
  have h1r : (1 : ℝ) ≤ (mixingTimeL2 (binTree 2) hE (199 / 200) : ℝ) := by exact_mod_cast h1
  have hn : n = 7 := by dsimp only [n]; rw [card_binTreeVertex]; norm_num
  have hlog : Real.log ((199 / 200 : ℝ)⁻¹) < 1 / 199 := by
    have hinv : (199 / 200 : ℝ)⁻¹ = 200 / 199 := by norm_num
    rw [hinv]
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 199) (by norm_num)
    linarith
  refine ⟨h1r, ?_⟩
  rw [hn]
  linarith

/-! ### Item 2: Binary tree spectral upper bound at height `h = 1` (`n = 3`) -/

private lemma binTree1_idx_lt_two {v : BinTreeVertex 1} (h1 : v.level.val = 1) :
    v.idx.val < 2 := by
  have hlt := v.idx.isLt
  have hcard : SimpleGraph.levelCard 1 (binBranch 1) v.level.val = 2 := by
    rw [h1, levelCard_binBranch 1 1 (le_refl 1)]; norm_num
  omega

private lemma binTree1_idx_eq_zero {v : BinTreeVertex 1} (h0 : v.level.val = 0) :
    v.idx.val = 0 := by
  have hlt := v.idx.isLt
  have hcard : SimpleGraph.levelCard 1 (binBranch 1) v.level.val = 1 := by
    rw [h0, levelCard_binBranch 1 0 (Nat.zero_le 1)]; norm_num
  omega

/-- Explicit graph isomorphism `binTree 1 ≃g SimpleGraph.starGraph (none : Option (Fin 2))`. -/
private def binTree1IsoStar2 :
    binTree 1 ≃g SimpleGraph.starGraph (none : Option (Fin 2)) where
  toFun v :=
    if h0 : v.level.val = 0 then none
    else some ⟨v.idx.val, binTree1_idx_lt_two (by have := v.level.isLt; omega)⟩
  invFun
    | none => binTreeRoot 1
    | some j =>
      ⟨⟨1, by omega⟩, ⟨j.val, by
        change j.val < SimpleGraph.levelCard 1 (binBranch 1) 1
        rw [levelCard_binBranch 1 1 (le_refl 1)]; exact j.isLt⟩⟩
  left_inv v := by
    by_cases h0 : v.level.val = 0
    · simp only [h0, ↓reduceDIte]
      rw [SimpleGraph.BalancedTreeVertex.ext_iff_val]
      refine ⟨Fin.ext ?_, ?_⟩
      · rw [binTreeRoot_def, SimpleGraph.balancedTreeRoot_level]; exact h0.symm
      · rw [binTreeRoot_def, SimpleGraph.balancedTreeRoot_idx_val]
        exact (binTree1_idx_eq_zero h0).symm
    · have h1 : v.level.val = 1 := by have := v.level.isLt; omega
      simp only [h0, ↓reduceDIte]
      rw [SimpleGraph.BalancedTreeVertex.ext_iff_val]
      exact ⟨Fin.ext h1.symm, rfl⟩
  right_inv x := by
    cases x with
    | none =>
      have hrl : (binTreeRoot 1).level.val = 0 := by
        rw [binTreeRoot_def, SimpleGraph.balancedTreeRoot_level]; rfl
      simp [hrl]
    | some j => simp
  map_rel_iff' {u v} := by
    have hlu : u.level.val = 0 ∨ u.level.val = 1 := by have := u.level.isLt; omega
    have hlv : v.level.val = 0 ∨ v.level.val = 1 := by have := v.level.isLt; omega
    rw [binTree_def, SimpleGraph.balancedTree_adj_iff]
    rcases hlu with hu0 | hu1 <;> rcases hlv with hv0 | hv1
    · simp only [Equiv.coe_fn_mk, hu0, hv0, ↓reduceDIte, SimpleGraph.starGraph_adj, ne_eq,
        not_true_eq_false, false_and, false_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · simp only [Equiv.coe_fn_mk, hu0, hv1, ↓reduceDIte, one_ne_zero, SimpleGraph.starGraph_adj,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, true_or, true_iff]
      left
      refine ⟨trivial, ?_⟩
      have hiu : u.idx.val = 0 := binTree1_idx_eq_zero hu0
      have hiv : v.idx.val < 2 := binTree1_idx_lt_two hv1
      have hbb : ∀ i, (binBranch 1 i : ℕ) = 2 := fun i ↦ by rw [binBranch_def]; rfl
      rw [hiu, hbb]
      exact Nat.div_eq_of_lt hiv
    · simp only [Equiv.coe_fn_mk, hu1, hv0, ↓reduceDIte, one_ne_zero, SimpleGraph.starGraph_adj,
        ne_eq, reduceCtorEq, not_false_eq_true, and_self, or_true, true_iff]
      right
      refine ⟨trivial, ?_⟩
      have hiv : v.idx.val = 0 := binTree1_idx_eq_zero hv0
      have hiu : u.idx.val < 2 := binTree1_idx_lt_two hu1
      have hbb : ∀ i, (binBranch 1 i : ℕ) = 2 := fun i ↦ by rw [binBranch_def]; rfl
      rw [hiv, hbb]
      exact Nat.div_eq_of_lt hiu
    · simp only [Equiv.coe_fn_mk, hu1, hv1, one_ne_zero, ↓reduceDIte, SimpleGraph.starGraph_adj,
        reduceCtorEq, or_self, and_false, false_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

/-- Counterexample to the unrestricted `λ₂(B_n) < 2 / n` bound in `eg: binary tree, L2`
(`arxiv_MSW.tex:1982`): at height `h = 1` (`n = 3`), `B_3 ≅ S_2` is connected with
`λ₂(B_3) = 1 > 2 / 3 = 2 / n`. (The strict inequality `λ₂(B_n) < 2 / n` holds for all `h ≥ 2`.)
-/
theorem erratum_binTree_h1_algebraicConnectivity :
    Fintype.card (BinTreeVertex 1) = 3 ∧
      (binTree 1).Connected ∧
      (binTree 1).algebraicConnectivity = 1 ∧
      ¬ ((binTree 1).algebraicConnectivity < 2 / (Fintype.card (BinTreeVertex 1) : ℝ)) := by
  have hcard : Fintype.card (BinTreeVertex 1) = 3 := by rw [card_binTreeVertex]; norm_num
  have hconn : (binTree 1).Connected := binTree_connected 1
  have hlam : (binTree 1).algebraicConnectivity = 1 := by
    rw [binTree1IsoStar2.algebraicConnectivity_eq,
      algebraicConnectivity_starGraph_option_fin (by omega : 2 ≤ 2)]
  refine ⟨hcard, hconn, hlam, ?_⟩
  rw [hcard, hlam]
  norm_num

/-! ### Item 3: Covering-time proof steps (`para: proof covering time`) -/

/-- Counterexample to the endpoint inequality `∀ t ≤ T_cov(1 - ε, i), ‖v(t) - v̄‖₁ ≥ ε` in
`para: proof covering time` (`arxiv_MSW.tex:2069–2072`): on `K_2` with `ε = 1 / 3 ∈ (0, 1)`, the
`(1 - 1/3)`-covering time starting at `e_0` is deterministically `T_cov = 1`, yet at `t = 1`,
`‖v(1) - v̄‖₁ = 0 < 1 / 3` along every edge sequence `ω`. -/
theorem erratum_covering_proof_endpoint_counterexample :
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 2)).Connected)
    coverTimeFrom (⊤ : SimpleGraph (Fin 2)) hE (1 - 1 / 3) 0 = 1 ∧
      ∀ ω : ℕ → (⊤ : SimpleGraph (Fin 2)).edgeFinset,
        (supportCard (avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) 0 ω) : ℝ) <
            (1 - 1 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ) ∧
          (1 - 1 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ) ≤
            (supportCard (avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) 1 ω) : ℝ) ∧
          l1Norm (avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) 1 ω -
            vecMean (stdBasis 0)) < 1 / 3 := by
  intro hE
  have hwalk1 : ∀ ω : ℕ → (⊤ : SimpleGraph (Fin 2)).edgeFinset,
      avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) 1 ω = fun _ ↦ (1 / 2 : ℝ) := by
    intro ω
    rw [avgWalk_succ, avgWalk_zero, top_fin2_edge_eq (ω 0)]
    funext k; fin_cases k <;> simp [avgStep_mk, stdBasis_apply]
  have hwalk_ge1 : ∀ (t : ℕ), 1 ≤ t → ∀ ω : ℕ → (⊤ : SimpleGraph (Fin 2)).edgeFinset,
      avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) t ω = fun _ ↦ (1 / 2 : ℝ) := by
    intro t ht ω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction m with
    | zero => exact hwalk1 ω
    | succ m ih =>
      rw [show m + 1 + 1 = (m + 1) + 1 by omega, avgWalk_succ, ih (by omega), avgStep_const]
  have hsupp_const : supportCard (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 2 := by
    rw [supportCard_def]
    have hfil : Finset.univ.filter (fun _ : Fin 2 ↦ (1 / 2 : ℝ) ≠ 0) = Finset.univ := by
      ext x; simp
    rw [hfil, Finset.card_univ, Fintype.card_fin]
  have hcardE2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have htail0 : coverTailProb (⊤ : SimpleGraph (Fin 2)) hE (1 - 1 / 3) 0 0 = 1 := by
    rw [coverTailProb_eq_finset_avg, hcardE2]
    have hfil : (Finset.univ.filter fun σ : Fin 0 → (⊤ : SimpleGraph (Fin 2)).edgeFinset ↦
        (supportCard (avgWalkFin (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) σ) : ℝ) <
          (1 - 1 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ)) = Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, avgWalkFin_zero,
        supportCard_stdBasis, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    rw [hfil, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    norm_num
  have htail_pos : ∀ t : ℕ, 1 ≤ t →
      coverTailProb (⊤ : SimpleGraph (Fin 2)) hE (1 - 1 / 3) 0 t = 0 := by
    intro t ht
    rw [coverTailProb_eq_finset_avg, hcardE2]
    have hfil : (Finset.univ.filter fun σ : Fin t → (⊤ : SimpleGraph (Fin 2)).edgeFinset ↦
        (supportCard (avgWalkFin (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) σ) : ℝ) <
          (1 - 1 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ)) = ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      let ω : ℕ → (⊤ : SimpleGraph (Fin 2)).edgeFinset :=
        fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hω : avgWalkFin (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) σ =
          avgWalk (⊤ : SimpleGraph (Fin 2)) (stdBasis 0) t ω := by
        rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
      rw [hω, hwalk_ge1 t ht ω, hsupp_const, Fintype.card_fin]
      norm_num
    rw [hfil, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hcov : coverTimeFrom (⊤ : SimpleGraph (Fin 2)) hE (1 - 1 / 3) 0 = 1 := by
    rw [coverTimeFrom_def, tsum_eq_single 0]
    · exact htail0
    · intro t ht; exact htail_pos t (Nat.pos_of_ne_zero ht)
  refine ⟨hcov, fun ω ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [avgWalk_zero, supportCard_stdBasis, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  · rw [hwalk1 ω, hsupp_const]; simp only [Fintype.card_fin, Nat.cast_ofNat]; norm_num
  · rw [hwalk1 ω, vecMean_stdBasis, l1Norm_def, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Fintype.card_fin]
    norm_num

/-- Counterexample to the proof step `(∀ t < T, ‖v(t) - v̄‖₁ ≥ ε) ⟹ t_{ε, 1} ≥ 𝔼[T]` in
`para: proof covering time` (`arxiv_MSW.tex:2073–2078`): on `K_3` with `ε = 8 / 9 ∈ (0, 1)`,
`t_{8/9, 1}(K_3) = 1`, whereas the `L¹` `(8/9)`-hitting time starting from `e_0` has expectation
`𝔼[τ_{8/9}(0)] = 3 / 2 > 1`. -/
theorem erratum_covering_proof_expectation_counterexample :
    let hE := edgeFinset_nonempty_of_connected
      (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 3)).Connected)
    mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) = 1 ∧
      expectL1HitTime (⊤ : SimpleGraph (Fin 3)) hE 0 (8 / 9) = 3 / 2 ∧
      (mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) : ℝ) <
        expectL1HitTime (⊤ : SimpleGraph (Fin 3)) hE 0 (8 / 9) := by
  intro hE
  have hcardE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hstep_l1 : ∀ (i : Fin 3) (e : (⊤ : SimpleGraph (Fin 3)).edgeFinset),
      l1Norm (avgStep e.1 (stdBasis i) - vecMean (stdBasis i)) =
        if i ∈ e.1 then (2 / 3 : ℝ) else 4 / 3 := by
    intro i ⟨e, he⟩
    have hadj := SimpleGraph.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := hadj
      fin_cases i <;> fin_cases a <;> fin_cases b <;>
        simp_all [l1Norm_def, Fin.sum_univ_three, avgStep_mk, stdBasis_apply, vecMean_stdBasis] <;>
        norm_num
  have hexp1 : ∀ i : Fin 3,
      avgExpect (⊤ : SimpleGraph (Fin 3)) hE
        (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis i) 1 ω -
          vecMean (stdBasis i))) = 8 / 9 := by
    intro i
    rw [avgExpect_state_eq_finset_avg (⊤ : SimpleGraph (Fin 3)) hE (stdBasis i) 1
      (fun w ↦ l1Norm (w - vecMean (stdBasis i)))]
    rw [hcardE, pow_one]
    have hsum :
        (∑ σ : Fin 1 → (⊤ : SimpleGraph (Fin 3)).edgeFinset,
          l1Norm (avgWalkFin (⊤ : SimpleGraph (Fin 3)) (stdBasis i) σ - vecMean (stdBasis i))) =
        ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeFinset,
          l1Norm (avgStep e.1 (stdBasis i) - vecMean (stdBasis i)) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun σ ↦ ?_
      have hfin1 : avgWalkFin (⊤ : SimpleGraph (Fin 3)) (stdBasis i) σ =
          avgStep (σ 0).1 (stdBasis i) := by
        rw [avgWalkFin_succ, avgWalkFin_zero]; rfl
      rw [hfin1]; rfl
    rw [hsum]
    simp_rw [hstep_l1 i]
    have hE3 : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeFinset) =
        {⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩} := by decide
    have hcount :
        ∑ e : (⊤ : SimpleGraph (Fin 3)).edgeFinset,
          (if i ∈ e.1 then (2 / 3 : ℝ) else 4 / 3) = 8 / 3 := by
      rw [hE3]
      fin_cases i <;> simp <;> norm_num
    rw [hcount]; norm_num
  have hmix_le : mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) ≤ 1 := by
    rw [mixingTimeL1_eq_sInf_corners]
    exact Nat.sInf_le (fun i ↦ (hexp1 i).le)
  have hmix_ge : 1 ≤ mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) := by
    by_contra hlt
    push Not at hlt
    have h0 : mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) = 0 := by omega
    have hne : {t : ℕ | ∀ i : Fin 3, avgExpect (⊤ : SimpleGraph (Fin 3)) hE
        (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis i) t ω -
          vecMean (stdBasis i))) ≤ 8 / 9}.Nonempty := ⟨1, fun i ↦ (hexp1 i).le⟩
    have hmem : 0 ∈ {t : ℕ | ∀ i : Fin 3, avgExpect (⊤ : SimpleGraph (Fin 3)) hE
        (fun ω ↦ l1Norm (avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis i) t ω -
          vecMean (stdBasis i))) ≤ 8 / 9} := by
      have hm := Nat.sInf_mem hne
      rwa [← mixingTimeL1_eq_sInf_corners, h0] at hm
    have h0i := hmem 0
    simp only [avgWalk_zero, avgExpect_const] at h0i
    have hl10 : l1Norm (stdBasis (0 : Fin 3) - vecMean (stdBasis 0)) = 4 / 3 := by
      rw [l1Norm_def, Fin.sum_univ_three]
      simp only [Pi.sub_apply, stdBasis_apply, vecMean_stdBasis, Fintype.card_fin]
      norm_num
    linarith
  have hmix_eq : mixingTimeL1 (⊤ : SimpleGraph (Fin 3)) hE (8 / 9) = 1 :=
    le_antisymm hmix_le hmix_ge
  let e12 : (⊤ : SimpleGraph (Fin 3)).edgeFinset := ⟨s((1 : Fin 3), (2 : Fin 3)), by decide⟩
  have hwalk_e12 : ∀ (t : ℕ), avgWalkFin (⊤ : SimpleGraph (Fin 3)) (stdBasis 0)
      (fun _ : Fin t ↦ e12) = stdBasis 0 := by
    intro t
    induction t with
    | zero => rw [avgWalkFin_zero]
    | succ t ih =>
      rw [avgWalkFin_succ, ih]
      funext k; fin_cases k <;> simp [e12, avgStep_mk, stdBasis_apply]
  have htail : ∀ t : ℕ,
      l1HitTailProb (⊤ : SimpleGraph (Fin 3)) hE 0 (8 / 9) t = (1 / 3 : ℝ) ^ t := by
    intro t
    rw [l1HitTailProb_eq_finset_avg, hcardE]
    have hfil :
        (Finset.univ.filter fun σ : Fin t → (⊤ : SimpleGraph (Fin 3)).edgeFinset ↦
          (8 / 9 : ℝ) ≤ l1Norm (avgWalkFin (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) σ -
            vecMean (stdBasis 0))) = {fun _ ↦ e12} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hge
        by_contra hne
        have hex : ∃ j : Fin t, σ j ≠ e12 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        let P : ℕ → Prop := fun k ↦ ∃ hk : k < t, σ ⟨k, hk⟩ ≠ e12
        classical
        let k₀ : ℕ := Nat.find (show ∃ k, P k from let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)
        have hk₀_spec : P k₀ := Nat.find_spec (show ∃ k, P k from
          let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩)
        obtain ⟨hk₀_lt, hk₀_ne⟩ := hk₀_spec
        have hprev : ∀ j : Fin t, j.val < k₀ → σ j = e12 := by
          intro j hj
          by_contra hne'
          exact Nat.find_min (show ∃ k, P k from let ⟨j', hj'⟩ := hex; ⟨j'.val, j'.isLt, hj'⟩) hj
            ⟨j.isLt, hne'⟩
        let ω : ℕ → (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
          fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else e12
        have hω_eq : avgWalkFin (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) σ =
            avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) t ω := by
          rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
        have hbefore : avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) k₀ ω = stdBasis 0 := by
          rw [avgWalk_eq_avgWalkFin]
          have hconst : (fun j : Fin k₀ ↦ ω j.val) = fun _ : Fin k₀ ↦ e12 := by
            funext j
            have hjlt : j.val < t := lt_trans j.isLt hk₀_lt
            simp only [ω, hjlt, ↓reduceDIte]
            exact hprev ⟨j.val, hjlt⟩ j.isLt
          rw [hconst, hwalk_e12]
        have h0_mem : (0 : Fin 3) ∈ (σ ⟨k₀, hk₀_lt⟩).1 := by
          rcases hσe : (σ ⟨k₀, hk₀_lt⟩) with ⟨e, he⟩
          have hadj := SimpleGraph.mem_edgeFinset.mp he
          induction e using Sym2.ind with
          | _ a b =>
            have hneab : a ≠ b := hadj
            have hne_e : s(a, b) ≠ s((1 : Fin 3), (2 : Fin 3)) := by
              intro heq; apply hk₀_ne; apply Subtype.ext; rw [hσe]; exact heq
            fin_cases a <;> fin_cases b
            · exact absurd rfl hneab
            · simp
            · simp
            · simp
            · exact absurd rfl hneab
            · exact absurd rfl hne_e
            · simp
            · exact absurd Sym2.eq_swap hne_e
            · exact absurd rfl hneab
        have hstep_val :
            l1Norm (avgWalk (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) (k₀ + 1) ω -
              vecMean (stdBasis 0)) = 2 / 3 := by
          rw [avgWalk_succ, hbefore]
          have hωk : ω k₀ = σ ⟨k₀, hk₀_lt⟩ := by simp [ω, hk₀_lt]
          rw [hωk, hstep_l1 0 (σ ⟨k₀, hk₀_lt⟩)]
          simp [h0_mem]
        have hanti := l1Norm_sub_vecMean_antitone (⊤ : SimpleGraph (Fin 3)) (stdBasis 0) ω
          (show k₀ + 1 ≤ t by omega)
        rw [hω_eq] at hge
        linarith
      · rintro rfl
        rw [hwalk_e12, l1Norm_def, Fin.sum_univ_three]
        simp only [Pi.sub_apply, stdBasis_apply, vecMean_stdBasis, Fintype.card_fin]
        norm_num
    rw [hfil, Finset.card_singleton, Nat.cast_one, mul_one, Nat.cast_ofNat, one_div]
  have hhit : expectL1HitTime (⊤ : SimpleGraph (Fin 3)) hE 0 (8 / 9) = 3 / 2 := by
    rw [expectL1HitTime_def]
    simp_rw [htail]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hmix_eq, hhit, by rw [hmix_eq, hhit]; norm_num⟩

/-! ### Weighted `P_3` counterexample (`arxiv_MSW.tex:1188–1191` & constant-`1` barrier) -/

/-- Edge selection probability on `SimpleGraph.pathGraph 3` assigning probability `19 / 20` to
`{0, 1}` and `1 / 20` to `{1, 2}` (equivalently, uniform edge selection on the 20-edge connected
multigraph on 3 vertices with 19 parallel `{0, 1}` edges and 1 `{1, 2}` edge). -/
noncomputable def weightedP3Prob (e : (SimpleGraph.pathGraph 3).edgeFinset) : ℝ :=
  if e.1 = s((1 : Fin 3), (2 : Fin 3)) then 1 / 20 else 19 / 20

lemma weightedP3Prob_def (e : (SimpleGraph.pathGraph 3).edgeFinset) :
    weightedP3Prob e = if e.1 = s((1 : Fin 3), (2 : Fin 3)) then 1 / 20 else 19 / 20 := by rfl

/-- Product probability of a length-`t` edge sequence under `weightedP3Prob`. -/
noncomputable def weightedP3SeqProb (t : ℕ)
    (σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset) : ℝ :=
  ∏ j : Fin t, weightedP3Prob (σ j)

lemma weightedP3SeqProb_def (t : ℕ) (σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset) :
    weightedP3SeqProb t σ = ∏ j : Fin t, weightedP3Prob (σ j) := by rfl

/-- Expected `L¹` distance to the mean after `t` averaging steps on `SimpleGraph.pathGraph 3`
under the i.i.d. edge distribution `weightedP3Prob`. -/
noncomputable def weightedP3ExpectL1 (v₀ : Fin 3 → ℝ) (t : ℕ) : ℝ :=
  ∑ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
    weightedP3SeqProb t σ *
      l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v₀ σ - vecMean v₀)

lemma weightedP3ExpectL1_def (v₀ : Fin 3 → ℝ) (t : ℕ) :
    weightedP3ExpectL1 v₀ t =
      ∑ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
        weightedP3SeqProb t σ *
          l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v₀ σ - vecMean v₀) := by rfl

/-- Tail probability `ℙ[T_cov(α, i) > t]` under `weightedP3Prob`. -/
noncomputable def weightedP3CoverTailProb (α : ℝ) (i : Fin 3) (t : ℕ) : ℝ :=
  ∑ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
    if (supportCard (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ) : ℝ) <
        α * (Fintype.card (Fin 3) : ℝ) then weightedP3SeqProb t σ else 0

lemma weightedP3CoverTailProb_def (α : ℝ) (i : Fin 3) (t : ℕ) :
    weightedP3CoverTailProb α i t =
      ∑ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
        if (supportCard (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ) : ℝ) <
            α * (Fintype.card (Fin 3) : ℝ) then weightedP3SeqProb t σ else 0 := by rfl

/-- Expected `α`-covering time starting at `eᵢ` under `weightedP3Prob`. -/
noncomputable def weightedP3CoverTimeFrom (α : ℝ) (i : Fin 3) : ℝ :=
  ∑' t : ℕ, weightedP3CoverTailProb α i t

lemma weightedP3CoverTimeFrom_def (α : ℝ) (i : Fin 3) :
    weightedP3CoverTimeFrom α i = ∑' t : ℕ, weightedP3CoverTailProb α i t := by rfl

private def p3E01 : (SimpleGraph.pathGraph 3).edgeFinset :=
  ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩

private def p3E12 : (SimpleGraph.pathGraph 3).edgeFinset :=
  ⟨s((1 : Fin 3), (2 : Fin 3)), by decide⟩

private lemma p3_edgeFinset_univ :
    (Finset.univ : Finset (SimpleGraph.pathGraph 3).edgeFinset) = {p3E01, p3E12} := by decide

private lemma avgWalkFin_cons_p3 (v : Fin 3 → ℝ) (e : (SimpleGraph.pathGraph 3).edgeFinset)
    {t : ℕ} (σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset) :
    avgWalkFin (SimpleGraph.pathGraph 3) v (Fin.cons e σ) =
      avgWalkFin (SimpleGraph.pathGraph 3) (avgStep e.1 v) σ := by
  induction t with
  | zero =>
    rw [avgWalkFin_succ, avgWalkFin_zero, avgWalkFin_zero]
    rfl
  | succ m ih =>
    have hlast :
        (Fin.cons e σ : Fin (m + 2) → (SimpleGraph.pathGraph 3).edgeFinset) (Fin.last (m + 1)) =
          σ (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    have hinit :
        (fun i : Fin (m + 1) ↦
            (Fin.cons e σ : Fin (m + 2) → (SimpleGraph.pathGraph 3).edgeFinset) i.castSucc) =
          Fin.cons e (fun j : Fin m ↦ σ j.castSucc) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    conv_lhs => rw [avgWalkFin_succ]
    conv_rhs => rw [avgWalkFin_succ]
    rw [hlast, hinit, ih (fun j ↦ σ j.castSucc)]

private lemma weightedP3ExpectL1_succ (v : Fin 3 → ℝ) (t : ℕ) :
    weightedP3ExpectL1 v (t + 1) =
      (19 / 20 : ℝ) * weightedP3ExpectL1 (avgStep p3E01.1 v) t +
      (1 / 20 : ℝ) * weightedP3ExpectL1 (avgStep p3E12.1 v) t := by
  rw [weightedP3ExpectL1_def]
  let eEquiv :
      ((SimpleGraph.pathGraph 3).edgeFinset ×
        (Fin t → (SimpleGraph.pathGraph 3).edgeFinset)) ≃
      (Fin (t + 1) → (SimpleGraph.pathGraph 3).edgeFinset) :=
    (Fin.consEquiv (fun _ : Fin (t + 1) ↦ (SimpleGraph.pathGraph 3).edgeFinset))
  rw [Fintype.sum_equiv eEquiv.symm _ (fun p ↦
    weightedP3SeqProb (t + 1) (Fin.cons p.1 p.2) *
      l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v (Fin.cons p.1 p.2) - vecMean v))]
  swap
  · intro σ
    change weightedP3SeqProb (t + 1) σ *
        l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v σ - vecMean v) =
      weightedP3SeqProb (t + 1) (eEquiv (eEquiv.symm σ)) *
        l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v (eEquiv (eEquiv.symm σ)) - vecMean v)
    rw [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, p3_edgeFinset_univ, Finset.sum_pair (by decide : p3E01 ≠ p3E12)]
  have hbranch : ∀ e : (SimpleGraph.pathGraph 3).edgeFinset,
      (∑ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
        weightedP3SeqProb (t + 1) (Fin.cons e σ) *
          l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v (Fin.cons e σ) - vecMean v)) =
      weightedP3Prob e * weightedP3ExpectL1 (avgStep e.1 v) t := by
    intro e
    rw [weightedP3ExpectL1_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [weightedP3SeqProb_def, weightedP3SeqProb_def, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hmean_step : vecMean (avgStep e.1 v) = vecMean v := by
      funext k; simp [vecMean_apply, sum_avgStep]
    rw [avgWalkFin_cons_p3, hmean_step]
    ring
  rw [hbranch p3E01, hbranch p3E12]
  have hp01 : weightedP3Prob p3E01 = 19 / 20 := by
    rw [weightedP3Prob_def, p3E01]; simp
  have hp12 : weightedP3Prob p3E12 = 1 / 20 := by
    rw [weightedP3Prob_def, p3E12]; simp
  rw [hp01, hp12]

private lemma p3_l1_of_eq01 {v : Fin 3 → ℝ} (h : v 0 = v 1) :
    l1Norm (v - vecMean v) = (4 / 3 : ℝ) * |v 2 - v 0| := by
  rw [l1Norm_def, Fin.sum_univ_three]
  simp only [Pi.sub_apply, vecMean_apply, Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
  rw [h]
  have h1 : v 1 - (3 : ℝ)⁻¹ * (v 1 + v 1 + v 2) = -(1 / 3 : ℝ) * (v 2 - v 1) := by ring
  have h2 : v 2 - (3 : ℝ)⁻¹ * (v 1 + v 1 + v 2) = (2 / 3 : ℝ) * (v 2 - v 1) := by ring
  rw [h1, h2, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  ring

private lemma p3_l1_of_eq12 {v : Fin 3 → ℝ} (h : v 1 = v 2) :
    l1Norm (v - vecMean v) = (4 / 3 : ℝ) * |v 2 - v 0| := by
  rw [l1Norm_def, Fin.sum_univ_three]
  simp only [Pi.sub_apply, vecMean_apply, Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat]
  rw [h]
  have h0 : v 0 - (3 : ℝ)⁻¹ * (v 0 + v 2 + v 2) = -(2 / 3 : ℝ) * (v 2 - v 0) := by ring
  have h2 : v 2 - (3 : ℝ)⁻¹ * (v 0 + v 2 + v 2) = (1 / 3 : ℝ) * (v 2 - v 0) := by ring
  rw [h0, h2, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  ring

private noncomputable def p3Val : ℕ → Bool → ℝ
  | 0, _ => 4 / 3
  | t + 1, true => (19 / 20 : ℝ) * p3Val t true + (1 / 40 : ℝ) * p3Val t false
  | t + 1, false => (19 / 40 : ℝ) * p3Val t true + (1 / 20 : ℝ) * p3Val t false

private lemma weightedP3ExpectL1_state (t : ℕ) :
    (∀ v : Fin 3 → ℝ, v 0 = v 1 → weightedP3ExpectL1 v t = p3Val t true * |v 2 - v 0|) ∧
    (∀ v : Fin 3 → ℝ, v 1 = v 2 → weightedP3ExpectL1 v t = p3Val t false * |v 2 - v 0|) := by
  induction t with
  | zero =>
    constructor <;> intro v hv
    · rw [weightedP3ExpectL1_def, Fintype.sum_unique]
      simp only [weightedP3SeqProb_def, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        avgWalkFin_zero, p3Val]
      exact p3_l1_of_eq01 hv
    · rw [weightedP3ExpectL1_def, Fintype.sum_unique]
      simp only [weightedP3SeqProb_def, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
        avgWalkFin_zero, p3Val]
      exact p3_l1_of_eq12 hv
  | succ t ih =>
    constructor <;> intro v hv
    · rw [weightedP3ExpectL1_succ]
      have h01_eq : avgStep p3E01.1 v = v := by
        funext k; fin_cases k <;> simp [p3E01, avgStep_mk, hv]
      have h12_B : avgStep p3E12.1 v 1 = avgStep p3E12.1 v 2 := by
        simp [p3E12, avgStep_mk]
      have h12_gap : |avgStep p3E12.1 v 2 - avgStep p3E12.1 v 0| = (1 / 2 : ℝ) * |v 2 - v 0| := by
        simp only [p3E12, avgStep_mk, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, or_true]
        rw [← hv, show (v 0 + v 2) / 2 - v 0 = (1 / 2 : ℝ) * (v 2 - v 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h01_eq, ih.1 v hv, ih.2 _ h12_B, h12_gap]
      simp only [p3Val]; ring
    · rw [weightedP3ExpectL1_succ]
      have h12_eq : avgStep p3E12.1 v = v := by
        funext k; fin_cases k <;> simp [p3E12, avgStep_mk, hv]
      have h01_A : avgStep p3E01.1 v 0 = avgStep p3E01.1 v 1 := by
        simp [p3E01, avgStep_mk]
      have h01_gap : |avgStep p3E01.1 v 2 - avgStep p3E01.1 v 0| = (1 / 2 : ℝ) * |v 2 - v 0| := by
        simp only [p3E01, avgStep_mk, Fin.isValue, Fin.reduceEq, or_self, ↓reduceIte, true_or]
        rw [hv, show v 2 - (v 0 + v 2) / 2 = (1 / 2 : ℝ) * (v 2 - v 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h12_eq, ih.1 _ h01_A, ih.2 v hv, h01_gap]
      simp only [p3Val]; ring

private lemma p3Val_bound (k : ℕ) :
    p3Val (k + 2) true ≤ (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k ∧
    p3Val (k + 2) false ≤ (21 / 40 : ℝ) * (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k := by
  induction k with
  | zero =>
    constructor <;> simp [p3Val] <;> norm_num
  | succ k ih =>
    have hpow : 0 ≤ (1541 / 1600 : ℝ) ^ k := by positivity
    constructor
    · change (19 / 20 : ℝ) * p3Val (k + 2) true + (1 / 40 : ℝ) * p3Val (k + 2) false ≤ _
      calc (19 / 20 : ℝ) * p3Val (k + 2) true + (1 / 40 : ℝ) * p3Val (k + 2) false
          ≤ (19 / 20 : ℝ) * ((501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k) +
            (1 / 40 : ℝ) * ((21 / 40 : ℝ) * (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k) := by
            linarith [ih.1, ih.2]
        _ = (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    · change (19 / 40 : ℝ) * p3Val (k + 2) true + (1 / 20 : ℝ) * p3Val (k + 2) false ≤ _
      calc (19 / 40 : ℝ) * p3Val (k + 2) true + (1 / 20 : ℝ) * p3Val (k + 2) false
          ≤ (19 / 40 : ℝ) * ((501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k) +
            (1 / 20 : ℝ) * ((21 / 40 : ℝ) * (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ k) := by
            linarith [ih.1, ih.2]
        _ ≤ (21 / 40 : ℝ) * (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; nlinarith

private lemma avgWalkFin_linear_comb_p3 (t : ℕ) (σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset)
    (v₀ : Fin 3 → ℝ) :
    avgWalkFin (SimpleGraph.pathGraph 3) v₀ σ - vecMean v₀ =
      ∑ i : Fin 3, v₀ i • (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
        vecMean (stdBasis i)) := by
  let ω : ℕ → (SimpleGraph.pathGraph 3).edgeFinset :=
    fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else p3E01
  have hω : ∀ u : Fin 3 → ℝ,
      avgWalkFin (SimpleGraph.pathGraph 3) u σ = avgWalk (SimpleGraph.pathGraph 3) u t ω := by
    intro u
    rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
  simp_rw [hω]
  have hv₀ : v₀ = v₀ 0 • stdBasis 0 + v₀ 1 • stdBasis 1 + v₀ 2 • stdBasis 2 := by
    funext k; fin_cases k <;> simp [stdBasis_apply]
  have hwalk : avgWalk (SimpleGraph.pathGraph 3) v₀ t ω =
      ∑ i : Fin 3, v₀ i • avgWalk (SimpleGraph.pathGraph 3) (stdBasis i) t ω := by
    rw [Fin.sum_univ_three]
    conv_lhs => rw [hv₀]
    rw [avgWalk_add, avgWalk_add, avgWalk_smul, avgWalk_smul, avgWalk_smul]
  have hmean : vecMean v₀ = ∑ i : Fin 3, v₀ i • vecMean (stdBasis i) := by
    funext k
    simp only [vecMean_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
      stdBasis_apply, Fintype.card_fin]
    norm_num; ring
  rw [hwalk, hmean, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_sub]

/-- Counterexample to the weighted-averaging generality claim (`arxiv_MSW.tex:1188–1191`) for
Proposition `prop: t_1, alternative bound` (`arxiv_MSW.tex:1156–1160`): on the connected path
graph `SimpleGraph.pathGraph 3` (`0 -- 1 -- 2`) with edge probabilities `19 / 20` on `{0, 1}`
and `1 / 20` on `{1, 2}` (equivalently, uniform edge averaging on the 20-edge connected multigraph
with 19 parallel `{0, 1}` edges and 1 `{1, 2}` edge) and `ε = 199 / 300 ∈ (0, 1)`, every
`L¹`-unit initial vector satisfies `𝔼[‖v(19) - v̄‖₁] ≤ 199 / 300` (so weighted `t_{ε, 1} ≤ 19`),
whereas the weighted `(1 - ε)`-covering time starting at `e_2` is `20 > 19`. -/
theorem erratum_weighted_covering_counterexample :
    (SimpleGraph.pathGraph 3).Connected ∧
      (∀ e : (SimpleGraph.pathGraph 3).edgeFinset, 0 < weightedP3Prob e) ∧
      (∑ e : (SimpleGraph.pathGraph 3).edgeFinset, weightedP3Prob e = 1) ∧
      (∀ v₀ : Fin 3 → ℝ, l1Norm v₀ = 1 → weightedP3ExpectL1 v₀ 19 ≤ 199 / 300) ∧
      weightedP3CoverTimeFrom (1 - 199 / 300) 2 = 20 ∧
      (19 : ℝ) < weightedP3CoverTimeFrom (1 - 199 / 300) 2 := by
  have hconn : (SimpleGraph.pathGraph 3).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by omega)
  have hprob_pos : ∀ e : (SimpleGraph.pathGraph 3).edgeFinset, 0 < weightedP3Prob e := by
    intro e; rw [weightedP3Prob_def]; split_ifs <;> norm_num
  have hprob_sum : ∑ e : (SimpleGraph.pathGraph 3).edgeFinset, weightedP3Prob e = 1 := by
    rw [p3_edgeFinset_univ, Finset.sum_pair (by decide : p3E01 ≠ p3E12)]
    simp only [weightedP3Prob_def, p3E01, p3E12]
    norm_num
  have hpow17 : (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ 17 ≤ 199 / 300 := by norm_num
  have hcorner : ∀ i : Fin 3, weightedP3ExpectL1 (stdBasis i) 19 ≤ 199 / 300 := by
    intro i
    have hb19 := p3Val_bound 17
    have hb18 := p3Val_bound 16
    fin_cases i
    · change weightedP3ExpectL1 (stdBasis (0 : Fin 3)) 19 ≤ 199 / 300
      have h0 : weightedP3ExpectL1 (stdBasis (0 : Fin 3)) 19 = p3Val 19 false := by
        rw [(weightedP3ExpectL1_state 19).2 (stdBasis 0) (by simp [stdBasis_apply])]
        simp [stdBasis_apply]
      rw [h0]
      have hpos : 0 ≤ (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ 17 := by positivity
      linarith [hb19.2]
    · change weightedP3ExpectL1 (stdBasis (1 : Fin 3)) 19 ≤ 199 / 300
      rw [weightedP3ExpectL1_succ]
      have hA : avgStep p3E01.1 (stdBasis (1 : Fin 3)) 0 =
          avgStep p3E01.1 (stdBasis (1 : Fin 3)) 1 := by simp [p3E01, avgStep_mk]
      have hB : avgStep p3E12.1 (stdBasis (1 : Fin 3)) 1 =
          avgStep p3E12.1 (stdBasis (1 : Fin 3)) 2 := by simp [p3E12, avgStep_mk]
      have hgA : |avgStep p3E01.1 (stdBasis (1 : Fin 3)) 2 -
          avgStep p3E01.1 (stdBasis (1 : Fin 3)) 0| = 1 / 2 := by
        simp [p3E01, avgStep_mk, stdBasis_apply]
      have hgB : |avgStep p3E12.1 (stdBasis (1 : Fin 3)) 2 -
          avgStep p3E12.1 (stdBasis (1 : Fin 3)) 0| = 1 / 2 := by
        simp [p3E12, avgStep_mk, stdBasis_apply]
      rw [(weightedP3ExpectL1_state 18).1 _ hA, (weightedP3ExpectL1_state 18).2 _ hB, hgA, hgB]
      have hpow16 : 0 ≤ (1541 / 1600 : ℝ) ^ 16 := by positivity
      have hstep : (19 / 20 : ℝ) * (p3Val 18 true * (1 / 2)) +
          (1 / 20 : ℝ) * (p3Val 18 false * (1 / 2)) ≤
          (501 / 400 : ℝ) * (1541 / 1600 : ℝ) ^ 17 := by
        have hpow_eq : (1541 / 1600 : ℝ) ^ 17 = (1541 / 1600 : ℝ) ^ 16 * (1541 / 1600 : ℝ) :=
          pow_succ _ 16
        rw [hpow_eq]
        nlinarith [hb18.1, hb18.2]
      linarith
    · change weightedP3ExpectL1 (stdBasis (2 : Fin 3)) 19 ≤ 199 / 300
      have h2 : weightedP3ExpectL1 (stdBasis (2 : Fin 3)) 19 = p3Val 19 true := by
        rw [(weightedP3ExpectL1_state 19).1 (stdBasis 2) (by simp [stdBasis_apply])]
        simp [stdBasis_apply]
      rw [h2]; linarith [hb19.1]
  have hall : ∀ v₀ : Fin 3 → ℝ, l1Norm v₀ = 1 → weightedP3ExpectL1 v₀ 19 ≤ 199 / 300 := by
    intro v₀ hv₀
    rw [weightedP3ExpectL1_def]
    have hpt : ∀ σ : Fin 19 → (SimpleGraph.pathGraph 3).edgeFinset,
        l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v₀ σ - vecMean v₀) ≤
          ∑ i : Fin 3, |v₀ i| *
            l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
              vecMean (stdBasis i)) := by
      intro σ
      rw [avgWalkFin_linear_comb_p3 19 σ v₀, l1Norm_def]
      calc ∑ x : Fin 3, |(∑ i : Fin 3, v₀ i • (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
              vecMean (stdBasis i))) x|
          = ∑ x : Fin 3, |∑ i : Fin 3, v₀ i * (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
              vecMean (stdBasis i)) x| := by
            refine Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_apply, smul_eq_mul]
        _ ≤ ∑ x : Fin 3, ∑ i : Fin 3, |v₀ i * (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
              vecMean (stdBasis i)) x| :=
            Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, ∑ x : Fin 3, |v₀ i| *
              |(avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ - vecMean (stdBasis i)) x| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
        _ = ∑ i : Fin 3, |v₀ i| *
              l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
                vecMean (stdBasis i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, l1Norm_def]
    calc ∑ σ : Fin 19 → (SimpleGraph.pathGraph 3).edgeFinset,
          weightedP3SeqProb 19 σ *
            l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) v₀ σ - vecMean v₀)
        ≤ ∑ σ : Fin 19 → (SimpleGraph.pathGraph 3).edgeFinset,
            weightedP3SeqProb 19 σ * (∑ i : Fin 3, |v₀ i| *
              l1Norm (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis i) σ -
                vecMean (stdBasis i))) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hpt σ) ?_
          rw [weightedP3SeqProb_def]
          exact Finset.prod_nonneg fun j _ ↦ (hprob_pos (σ j)).le
      _ = ∑ i : Fin 3, |v₀ i| * weightedP3ExpectL1 (stdBasis i) 19 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [weightedP3ExpectL1_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
      _ ≤ ∑ i : Fin 3, |v₀ i| * (199 / 300 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcorner i) (abs_nonneg _)
      _ = l1Norm v₀ * (199 / 300 : ℝ) := by rw [← Finset.sum_mul, l1Norm_def]
      _ = 199 / 300 := by rw [hv₀, one_mul]
  have hwalk_e01 : ∀ t : ℕ, avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis (2 : Fin 3))
      (fun _ : Fin t ↦ p3E01) = stdBasis (2 : Fin 3) := by
    intro t
    induction t with
    | zero => rw [avgWalkFin_zero]
    | succ t ih =>
      rw [avgWalkFin_succ, ih]
      funext k; fin_cases k <;> simp [p3E01, avgStep_mk, stdBasis_apply]
  have htail : ∀ t : ℕ, weightedP3CoverTailProb (1 - 199 / 300) 2 t = (19 / 20 : ℝ) ^ t := by
    intro t
    rw [weightedP3CoverTailProb_def]
    have hcond : ∀ σ : Fin t → (SimpleGraph.pathGraph 3).edgeFinset,
        ((supportCard (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis 2) σ) : ℝ) <
            (1 - 199 / 300 : ℝ) * (Fintype.card (Fin 3) : ℝ)) ↔
          σ = fun _ ↦ p3E01 := by
      intro σ
      constructor
      · intro hlt
        by_contra hne
        have hex : ∃ j : Fin t, σ j ≠ p3E01 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        classical
        let P : ℕ → Prop := fun k ↦ ∃ hk : k < t, σ ⟨k, hk⟩ ≠ p3E01
        have hP : ∃ k, P k := let ⟨j, hj⟩ := hex; ⟨j.val, j.isLt, hj⟩
        let k₀ : ℕ := Nat.find hP
        obtain ⟨hk₀_lt, hk₀_ne⟩ := Nat.find_spec hP
        have hk₀_lt' : k₀ < t := hk₀_lt
        have hprev : ∀ j : Fin t, j.val < k₀ → σ j = p3E01 := by
          intro j hj
          by_contra hne'
          exact Nat.find_min hP hj ⟨j.isLt, hne'⟩
        have hk₀_eq : σ ⟨k₀, hk₀_lt'⟩ = p3E12 := by
          have hmem : σ ⟨k₀, hk₀_lt'⟩ ∈ ({p3E01, p3E12} : Finset _) := by
            rw [← p3_edgeFinset_univ]; exact Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.resolve_left hk₀_ne
        let ω : ℕ → (SimpleGraph.pathGraph 3).edgeFinset :=
          fun m ↦ if hm : m < t then σ ⟨m, hm⟩ else p3E01
        have hω_eq : avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis 2) σ =
            avgWalk (SimpleGraph.pathGraph 3) (stdBasis 2) t ω := by
          rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
        have hbefore : avgWalk (SimpleGraph.pathGraph 3) (stdBasis 2) k₀ ω = stdBasis 2 := by
          rw [avgWalk_eq_avgWalkFin]
          have hconst : (fun j : Fin k₀ ↦ ω j.val) = fun _ : Fin k₀ ↦ p3E01 := by
            funext j
            have hjlt : j.val < t := lt_trans j.isLt hk₀_lt'
            simp only [ω, hjlt, ↓reduceDIte]
            exact hprev ⟨j.val, hjlt⟩ j.isLt
          rw [hconst, hwalk_e01]
        have hsupp2 :
            2 ≤ supportCard (avgWalk (SimpleGraph.pathGraph 3) (stdBasis 2) (k₀ + 1) ω) := by
          rw [avgWalk_succ, hbefore]
          have hωk : ω k₀ = p3E12 := by simp [ω, hk₀_lt', hk₀_eq]
          rw [hωk, supportCard_def]
          have hsub : ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) ⊆
              Finset.univ.filter (fun i : Fin 3 ↦ avgStep p3E12.1 (stdBasis 2) i ≠ 0) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with rfl | rfl <;> simp [p3E12, avgStep_mk, stdBasis_apply]
          exact (show 2 ≤ ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)).card by decide).trans
            (Finset.card_le_card hsub)
        have hmono : supportCard (avgWalk (SimpleGraph.pathGraph 3) (stdBasis 2) (k₀ + 1) ω) ≤
            supportCard (avgWalk (SimpleGraph.pathGraph 3) (stdBasis 2) t ω) :=
          supportCard_avgWalk_mono (SimpleGraph.pathGraph 3) (fun j ↦ by
            simp [stdBasis_apply]; split_ifs <;> norm_num) ω (show k₀ + 1 ≤ t by omega)
        have hge2 :
            (2 : ℝ) ≤ (supportCard (avgWalkFin (SimpleGraph.pathGraph 3) (stdBasis 2) σ) : ℝ) := by
          rw [hω_eq]; exact_mod_cast hsupp2.trans hmono
        simp only [Fintype.card_fin, Nat.cast_ofNat] at hlt
        linarith
      · rintro rfl
        rw [hwalk_e01, supportCard_stdBasis, Fintype.card_fin]
        norm_num
    simp_rw [hcond]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin t ↦ p3E01)]
    simp only [Finset.mem_univ, ↓reduceIte, weightedP3SeqProb_def, weightedP3Prob_def, p3E01]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  have hcov : weightedP3CoverTimeFrom (1 - 199 / 300) 2 = 20 := by
    rw [weightedP3CoverTimeFrom_def]
    simp_rw [htail]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hconn, hprob_pos, hprob_sum, hall, hcov, by linarith⟩

end

end Papers.arxiv_2205_04535
