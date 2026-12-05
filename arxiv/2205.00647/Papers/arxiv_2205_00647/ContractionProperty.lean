module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Verma, Marcos M. Vasconcelos,
   Urbashi Mitra, Behrouz Touri, "Maximal Dissent: a State-Dependent Way to Agree in Distributed
   Convex Optimization", arXiv:2205.00647, https://arxiv.org/abs/2205.00647. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00647.ProblemAndLyapunov
public import Papers.arxiv_2205_00647.AlgorithmsAndMaxEdge
public import Papers.arxiv_2205_00647.SubgradientConvergence

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contraction Property and Convergence of State-Dependent Averaging Schemes

This module formalizes Section 5 and Appendix C of Verma–Vasconcelos–Mitra–Touri
(`arXiv:2205.00647`), proving the max-edge contraction property, its extension to time-varying
connected graphs, and almost sure convergence of the four state-dependent averaging algorithms,
using only standard Lean axioms.

## Main declarations

* `two_mul_lyapunovV_le_sub_one_mul_globalMaxDist_sq`,
  `two_mul_lyapunovV_le_mul_graphMaxDist_sq`: deterministic variance-vs-diameter inequalities
  relating `lyapunovV X` to `globalMaxDist X` and `graphMaxDist G X`.
* `contractionFactor`, `contractionFactor_def`, `contractionFactor_lt_one`,
  `contractionFactor_nonneg`, `contractionFactor_mono_diam`: explicit contraction factor
  `1 - 2 * δ / ((n - 1) * d ^ 2)` and its monotonicity and range bounds.
* `maxEdgeContraction_step`, `maxEdgeContraction`: one-step and uniform contraction property.
* `maxEdgeContraction_timeVarying`: contraction property for time-varying connected graphs.
* `isContractingWith_globalMaxGossip`, `isContractingWith_localMaxGossip`,
  `isContractingWith_randomizedGossip`, `isContractingWith_loadBalancing`: quantitative
  contraction bounds for Global Max-Gossip, Local Max-Gossip, Randomized Gossip, and
  Load-Balancing.
* `ae_tendsto_optSet_globalMaxGossip`, `ae_tendsto_optSet_localMaxGossip`,
  `ae_tendsto_optSet_loadBalancing`, `ae_tendsto_optSet_randomizedGossip`: almost sure
  convergence of all four averaging schemes.

## Source correspondence

* Appendix C variance-vs-diameter bound (`arxiv-version.tex:865-896`):
  `two_mul_lyapunovV_le_sub_one_mul_globalMaxDist_sq`,
  `two_mul_lyapunovV_le_mul_graphMaxDist_sq`.
*  (`arxiv-version.tex:413-425, 828-904`):
  `contractionFactor`, `maxEdgeContraction_step`, `maxEdgeContraction`.
* Time-varying connected graph remark (`arxiv-version.tex:428-435`):
  `maxEdgeContraction_timeVarying`.
*  (`arxiv-version.tex:460-468`):
  `isContractingWith_globalMaxGossip`, `isContractingWith_localMaxGossip`,
  `isContractingWith_randomizedGossip`, `isContractingWith_loadBalancing`,
  `ae_tendsto_optSet_globalMaxGossip`, `ae_tendsto_optSet_localMaxGossip`,
  `ae_tendsto_optSet_loadBalancing`, `ae_tendsto_optSet_randomizedGossip`.

## Formalization Notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory Optimization PaperLib.Optimization Set
open scoped BigOperators InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped Papers.arxiv_2205_00647

namespace Papers.arxiv_2205_00647

/-! ### 1. Deterministic Variance-vs-Diameter Inequality -/

section VarianceDiameter

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Deterministic variance-vs-diameter inequality: `2 * lyapunovV X ≤ (n - 1) * globalMaxDist X ^ 2`
for `1 < n`. -/
theorem two_mul_lyapunovV_le_sub_one_mul_globalMaxDist_sq (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    (2 : ℝ) * lyapunovV X ≤ ((n : ℝ) - 1) * globalMaxDist X ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  let z : Fin n → E := fun i ↦ X i - meanState X
  have hsum_z : ∑ i : Fin n, z i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ n, meanState_def, smul_smul, mul_inv_cancel₀ hn0, one_smul,
      sub_self]
  have hsum_sq : ∑ i : Fin n, ‖z i‖ ^ 2 = lyapunovV X := by
    rw [lyapunovV_def]
  have hpair_eq :
      ∑ i : Fin n, ∑ j : Fin n, ‖X i - X j‖ ^ 2 = 2 * (n : ℝ) * lyapunovV X := by
    have hexp : ∀ i j : Fin n,
        ‖X i - X j‖ ^ 2 = ‖z i‖ ^ 2 + ‖z j‖ ^ 2 - 2 * ⟪z i, z j⟫_ℝ := fun i j ↦ by
      rw [show X i - X j = z i - z j by dsimp [z]; abel, norm_sub_sq_real]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ _j : Fin n, ‖z i‖ ^ 2 = (n : ℝ) * lyapunovV X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_sq]
    have h2 : ∑ _i : Fin n, ∑ j : Fin n, ‖z j‖ ^ 2 = (n : ℝ) * lyapunovV X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_sq]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * ⟪z i, z j⟫_ℝ = 0 := by
      have hinner : ∀ i : Fin n, ∑ j : Fin n, 2 * ⟪z i, z j⟫_ℝ = 0 := fun i ↦ by
        rw [← Finset.mul_sum, ← inner_sum, hsum_z, inner_zero_right, mul_zero]
      simp [hinner]
    rw [h1, h2, h3]
    ring
  have hpair_le :
      ∑ i : Fin n, ∑ j : Fin n, ‖X i - X j‖ ^ 2 ≤
        (n : ℝ) * (((n : ℝ) - 1) * globalMaxDist X ^ 2) := by
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, ‖X i - X j‖ ^ 2 ≤ ((n : ℝ) - 1) * globalMaxDist X ^ 2 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, zero_pow two_ne_zero,
        zero_add]
      calc ∑ j ∈ Finset.univ.erase i, ‖X i - X j‖ ^ 2
          ≤ ∑ _j ∈ Finset.univ.erase i, globalMaxDist X ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hle := norm_sub_le_globalMaxDist X i j
              nlinarith [norm_nonneg (X i - X j), globalMaxDist_nonneg X]
        _ = ((Finset.univ.erase i).card : ℝ) * globalMaxDist X ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((n : ℝ) - 1) * globalMaxDist X ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega), Nat.cast_one]
    calc ∑ i : Fin n, ∑ j : Fin n, ‖X i - X j‖ ^ 2
        ≤ ∑ _i : Fin n, ((n : ℝ) - 1) * globalMaxDist X ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (n : ℝ) * (((n : ℝ) - 1) * globalMaxDist X ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : (n : ℝ) * ((2 : ℝ) * lyapunovV X) ≤
      (n : ℝ) * (((n : ℝ) - 1) * globalMaxDist X ^ 2) := by
    linarith [hpair_eq, hpair_le]
  exact le_of_mul_le_mul_left hmul hn_pos

/-- Connected-graph variance-vs-edge-diameter inequality:
`2 * lyapunovV X ≤ (n - 1) * G.diam ^ 2 * graphMaxDist G X ^ 2`. -/
theorem two_mul_lyapunovV_le_mul_graphMaxDist_sq {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    (2 : ℝ) * lyapunovV X ≤ ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 * graphMaxDist G X ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hdist := globalMaxDist_le_diam_mul_graphMaxDist hconn X
  have hsq : globalMaxDist X ^ 2 ≤ (G.diam : ℝ) ^ 2 * graphMaxDist G X ^ 2 := by
    have hnn : 0 ≤ globalMaxDist X := globalMaxDist_nonneg X
    have hrhs_nn : 0 ≤ (G.diam : ℝ) * graphMaxDist G X :=
      mul_nonneg (Nat.cast_nonneg _) (graphMaxDist_nonneg X)
    calc globalMaxDist X ^ 2
        ≤ ((G.diam : ℝ) * graphMaxDist G X) ^ 2 := by nlinarith
      _ = (G.diam : ℝ) ^ 2 * graphMaxDist G X ^ 2 := by ring
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  calc (2 : ℝ) * lyapunovV X
      ≤ ((n : ℝ) - 1) * globalMaxDist X ^ 2 :=
          two_mul_lyapunovV_le_sub_one_mul_globalMaxDist_sq hn X
    _ ≤ ((n : ℝ) - 1) * ((G.diam : ℝ) ^ 2 * graphMaxDist G X ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hn1
    _ = ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 * graphMaxDist G X ^ 2 := by ring

end VarianceDiameter

/-! ### 2. Contraction Factor and Max-Edge Contraction Property -/

section ContractionFactorAndTheorem

/-- Contraction factor `1 - 2 * δ / ((n - 1) * d ^ 2)` associated with `n` nodes, graph diameter
`d`, and max-edge conditional weight lower bound `δ`. -/
noncomputable def contractionFactor (n d : ℕ) (δ : ℝ) : ℝ :=
  1 - 2 * δ / (((n : ℝ) - 1) * (d : ℝ) ^ 2)

/-- Definitional expansion of `contractionFactor`. -/
theorem contractionFactor_def (n d : ℕ) (δ : ℝ) :
    contractionFactor n d δ = 1 - 2 * δ / (((n : ℝ) - 1) * (d : ℝ) ^ 2) := by rfl

/-- When `1 < n`, `1 ≤ d`, and `0 < δ`, the contraction factor is strictly less than `1`. -/
theorem contractionFactor_lt_one {n d : ℕ} {δ : ℝ} (hn : 1 < n) (hd : 1 ≤ d) (hδ : 0 < δ) :
    contractionFactor n d δ < 1 := by
  rw [contractionFactor_def]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hfrac : 0 < 2 * δ / (((n : ℝ) - 1) * (d : ℝ) ^ 2) := by positivity
  linarith

/-- When `1 < n`, `1 ≤ d`, and `δ ≤ 1 / 2`, the contraction factor is nonnegative. -/
theorem contractionFactor_nonneg {n d : ℕ} {δ : ℝ} (hn : 1 < n) (hd : 1 ≤ d) (hδ : δ ≤ 1 / 2) :
    0 ≤ contractionFactor n d δ := by
  rw [contractionFactor_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden1 : (1 : ℝ) ≤ ((n : ℝ) - 1) * (d : ℝ) ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * (d : ℝ) ^ 2 := by linarith
  have hfrac : 2 * δ / (((n : ℝ) - 1) * (d : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  linarith

/-- Monotonicity of `contractionFactor` in the diameter parameter `d`. -/
theorem contractionFactor_mono_diam {n d₁ d₂ : ℕ} {δ : ℝ} (hn : 1 < n) (hd₁ : 1 ≤ d₁)
    (hd : d₁ ≤ d₂) (hδ : 0 ≤ δ) :
    contractionFactor n d₁ δ ≤ contractionFactor n d₂ δ := by
  rw [contractionFactor_def, contractionFactor_def]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd_le : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd
  have hden1_pos : (0 : ℝ) < ((n : ℝ) - 1) * (d₁ : ℝ) ^ 2 := by positivity
  have hden_le : ((n : ℝ) - 1) * (d₁ : ℝ) ^ 2 ≤ ((n : ℝ) - 1) * (d₂ : ℝ) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hn1.le
    nlinarith
  have hdiv : 2 * δ / (((n : ℝ) - 1) * (d₂ : ℝ) ^ 2) ≤
      2 * δ / (((n : ℝ) - 1) * (d₁ : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by linarith) hden1_pos hden_le
  linarith

private lemma graphMaxDist_sq_le_four_mul_lyapunovV {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    (X : PiLp 2 (fun _ : Fin n ↦ E)) :
    graphMaxDist G X ^ 2 ≤ 4 * lyapunovV X := by
  set p := maxEdge G hconn hn X
  rw [← maxEdge_norm_eq G hconn hn X]
  have htri : ‖X p.1 - X p.2‖ ≤ ‖X p.1 - meanState X‖ + ‖X p.2 - meanState X‖ := by
    have heq : X p.1 - X p.2 = (X p.1 - meanState X) - (X p.2 - meanState X) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have h1 := norm_sub_meanState_le_sqrt_lyapunovV X p.1
  have h2 := norm_sub_meanState_le_sqrt_lyapunovV X p.2
  have hle : ‖X p.1 - X p.2‖ ≤ 2 * Real.sqrt (lyapunovV X) := by linarith
  have hsq : ‖X p.1 - X p.2‖ ^ 2 ≤ (2 * Real.sqrt (lyapunovV X)) ^ 2 := by
    nlinarith [norm_nonneg (X p.1 - X p.2), Real.sqrt_nonneg (lyapunovV X)]
  calc ‖X p.1 - X p.2‖ ^ 2
      ≤ (2 * Real.sqrt (lyapunovV X)) ^ 2 := hsq
    _ = 4 * Real.sqrt (lyapunovV X) ^ 2 := by ring
    _ = 4 * lyapunovV X := by rw [Real.sq_sqrt (lyapunovV_nonneg X)]

private lemma continuous_meanState_aux {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (meanState : PiLp 2 (fun _ : Fin n ↦ E) → E) := by
  have hfun : (meanState : PiLp 2 (fun _ : Fin n ↦ E) → E) =
      fun X ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X i := funext meanState_def
  rw [hfun]
  exact Continuous.const_smul
    (continuous_multiset_sum Finset.univ.val fun i _ ↦
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i) _

private lemma continuous_lyapunovV_aux {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (lyapunovV : PiLp 2 (fun _ : Fin n ↦ E) → ℝ) := by
  have hfun : (lyapunovV : PiLp 2 (fun _ : Fin n ↦ E) → ℝ) =
      fun X ↦ ∑ i : Fin n, ‖X i - meanState X‖ ^ 2 := funext lyapunovV_def
  rw [hfun]
  exact continuous_multiset_sum Finset.univ.val fun i _ ↦
    (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) i).sub continuous_meanState_aux).norm).pow 2

private lemma continuous_gossipAction_aux {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      gossipAction p.1 p.2) := by
  have hfun : (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      gossipAction p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, p.1 i j • p.2 j) :=
    funext fun p ↦ gossipAction_def p.1 p.2
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ E)).comp
    (continuous_pi fun i ↦ continuous_multiset_sum Finset.univ.val fun j _ ↦ ?_)
  have hentry : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × PiLp 2 (fun _ : Fin n ↦ E) ↦
      p.1 i j) :=
    (continuous_apply j).comp
      ((continuous_apply i).comp
        (continuous_fst : Continuous fun p : Matrix (Fin n) (Fin n) ℝ ×
          PiLp 2 (fun _ : Fin n ↦ E) ↦ (p.1 : Fin n → Fin n → ℝ)))
  exact hentry.smul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) j).comp continuous_snd)

private lemma stronglyMeasurable_transpose_mul_self_entry {n : ℕ} {Ω : Type*}
    {m : MeasurableSpace Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : StronglyMeasurable[m] M)
    (i j : Fin n) :
    StronglyMeasurable[m] (fun ω ↦ ((M ω)ᵀ * M ω) i j) := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (Aᵀ * A) i j) := by
    have hfun : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ (Aᵀ * A) i j) =
        fun A ↦ ∑ k : Fin n, A k i * A k j := by
      ext A
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun]
    refine continuous_multiset_sum Finset.univ.val fun k _ ↦ ?_
    have h1 : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A k i) :=
      (continuous_apply i).comp
        ((continuous_apply k).comp
          (continuous_id : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ (A : Fin n → Fin n → ℝ)))
    have h2 : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A k j) :=
      (continuous_apply j).comp
        ((continuous_apply k).comp
          (continuous_id : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ (A : Fin n → Fin n → ℝ)))
    exact h1.mul h2
  exact hcont.comp_stronglyMeasurable hM

private lemma stronglyMeasurable_graphMaxDist_sq_comp {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} {m : MeasurableSpace Ω} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {Y : Ω → PiLp 2 (fun _ : Fin n ↦ E)} (hY : StronglyMeasurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ graphMaxDist G (Y ω) ^ 2) := by
  have hme := measurable_maxEdge_comp hconn hn hY
  have heq : (fun ω ↦ graphMaxDist G (Y ω) ^ 2) =
      fun ω ↦ ∑ p : Fin n × Fin n,
        (if maxEdge G hconn hn (Y ω) = p then (1 : ℝ) else 0) * ‖Y ω p.1 - Y ω p.2‖ ^ 2 := by
    ext ω
    rw [← maxEdge_norm_eq G hconn hn (Y ω)]
    simp
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun p _ ↦ ?_
  have hind : StronglyMeasurable[m] (fun ω ↦ if maxEdge G hconn hn (Y ω) = p then (1 : ℝ) else 0) :=
    (Measurable.ite (hme (measurableSet_singleton p))
      measurable_const measurable_const).stronglyMeasurable
  have hnorm : StronglyMeasurable[m] (fun ω ↦ ‖Y ω p.1 - Y ω p.2‖ ^ 2) :=
    ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) p.1).sub
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ E) p.2)).norm).pow 2).comp_stronglyMeasurable hY
  exact hind.mul hnorm

private lemma stronglyMeasurable_maxEdge_gram {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} {m : MeasurableSpace Ω} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {M : Ω → Matrix (Fin n) (Fin n) ℝ} {Y : Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    (hM : StronglyMeasurable[m] M) (hY : StronglyMeasurable[m] Y) :
    StronglyMeasurable[m] (fun ω ↦ ((M ω)ᵀ * M ω)
      (maxEdge G hconn hn (Y ω)).1 (maxEdge G hconn hn (Y ω)).2) := by
  have hme := measurable_maxEdge_comp hconn hn hY
  have heq : (fun ω ↦ ((M ω)ᵀ * M ω) (maxEdge G hconn hn (Y ω)).1 (maxEdge G hconn hn (Y ω)).2) =
      fun ω ↦ ∑ p : Fin n × Fin n,
        (if maxEdge G hconn hn (Y ω) = p then (1 : ℝ) else 0) * ((M ω)ᵀ * M ω) p.1 p.2 := by
    ext ω
    simp
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun p _ ↦ ?_
  have hind : StronglyMeasurable[m] (fun ω ↦ if maxEdge G hconn hn (Y ω) = p then (1 : ℝ) else 0) :=
    (Measurable.ite (hme (measurableSet_singleton p))
      measurable_const measurable_const).stronglyMeasurable
  exact hind.mul (stronglyMeasurable_transpose_mul_self_entry hM p.1 p.2)

/-- One-step contraction property: if `A t` is `ℱ (t + 1)`-strongly measurable and doubly
stochastic and satisfies `𝔼[(A tᵀ * A t)_{i* j*} | ℱ t] ≥ δ > 0` a.s. on the max-edge of `G`,
then `𝔼[lyapunovV (gossipAction (A t) (X t)) | ℱ t] ≤`
`contractionFactor n G.diam δ * lyapunovV (X t)` a.s., and
`contractionFactor n G.diam δ ∈ [0, 1)`. -/
theorem maxEdgeContraction_step {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {δ : ℝ} {t : ℕ}
    (hX : StronglyAdapted ℱ X)
    (hV_int : Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA_meas : StronglyMeasurable[ℱ (t + 1)] (A t))
    (hA_ds : ∀ ω, A t ω ∈ doublyStochastic ℝ (Fin n))
    (hδ : 0 < δ)
    (hcond : (fun _ ↦ δ) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t]) :
    (μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
        fun ω ↦ contractionFactor n G.diam δ * lyapunovV (X t ω)) ∧
      0 ≤ contractionFactor n G.diam δ ∧ contractionFactor n G.diam δ < 1 := by
  let cMax : Ω → ℝ := fun ω ↦
    ((A t ω)ᵀ * A t ω) (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2
  let Dsq : Ω → ℝ := fun ω ↦ graphMaxDist G (X t ω) ^ 2
  let VX : Ω → ℝ := fun ω ↦ lyapunovV (X t ω)
  let VAX : Ω → ℝ := fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω))
  have hX_succ : StronglyMeasurable[ℱ (t + 1)] (X t) := (hX t).mono (ℱ.mono (Nat.le_succ t))
  have hcMax_sm : StronglyMeasurable[ℱ (t + 1)] cMax :=
    stronglyMeasurable_maxEdge_gram hconn hn hA_meas hX_succ
  have hcMax_nn : ∀ ω, 0 ≤ cMax ω := fun ω ↦
    nonneg_of_mem_doublyStochastic (transpose_mul_self_mem_doublyStochastic (hA_ds ω))
  have hcMax_le : ∀ ω, cMax ω ≤ 1 / 2 := fun ω ↦
    transpose_mul_self_apply_le_half (hA_ds ω) (maxEdge_ne G hconn hn (X t ω))
  have hcMax_int : Integrable cMax μ :=
    (integrable_const (1 / 2 : ℝ)).mono' (hcMax_sm.mono (ℱ.le (t + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcMax_nn ω)]
        exact hcMax_le ω)
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 := integral_mono_ae (integrable_const δ) integrable_condExp hcond
    rw [integral_const, integral_condExp (ℱ.le t)] at h1
    have h2 : ∫ ω, cMax ω ∂μ ≤ ∫ _ω, (1 / 2 : ℝ) ∂μ :=
      integral_mono hcMax_int (integrable_const (1 / 2 : ℝ)) hcMax_le
    rw [integral_const] at h2
    simp only [probReal_univ, one_smul] at h1 h2
    exact h1.trans h2
  have hdiam_ge : 1 ≤ G.diam := one_le_diam_of_connected hconn hn
  have hcf_nn : 0 ≤ contractionFactor n G.diam δ :=
    contractionFactor_nonneg hn hdiam_ge hδ_le_half
  have hcf_lt : contractionFactor n G.diam δ < 1 :=
    contractionFactor_lt_one hn hdiam_ge hδ
  have hVX_sm : StronglyMeasurable[ℱ t] VX :=
    continuous_lyapunovV_aux.comp_stronglyMeasurable (hX t)
  have hVAX_sm : StronglyMeasurable[ℱ (t + 1)] VAX :=
    (continuous_lyapunovV_aux.comp continuous_gossipAction_aux).comp_stronglyMeasurable
      (hA_meas.prodMk hX_succ)
  have hVAX_int : Integrable VAX μ :=
    hV_int.mono' (hVAX_sm.mono (ℱ.le (t + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lyapunovV_nonneg _)]
        exact lyapunovV_gossipAction_le_of_doublyStochastic (hA_ds ω) (X t ω))
  have hDsq_sm : StronglyMeasurable[ℱ t] Dsq :=
    stronglyMeasurable_graphMaxDist_sq_comp hconn hn (hX t)
  have hprod_int : Integrable (fun ω ↦ cMax ω * Dsq ω) μ :=
    (hV_int.const_mul 2).mono'
      (((hcMax_sm.mono (ℱ.le (t + 1))).mul (hDsq_sm.mono (ℱ.le t))).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ cMax ω * Dsq ω := mul_nonneg (hcMax_nn ω) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hD_le := graphMaxDist_sq_le_four_mul_lyapunovV hconn hn (X t ω)
        have hV_nn : 0 ≤ VX ω := lyapunovV_nonneg _
        nlinarith [hcMax_le ω])
  have hpt : (fun ω ↦ cMax ω * Dsq ω) ≤ᵐ[μ] VX - VAX := Eventually.of_forall fun ω ↦ by
    change cMax ω * Dsq ω ≤ VX ω - VAX ω
    have hdrop := lyapunovV_gossipAction_eq (hA_ds ω) (X t ω)
    set iStar := (maxEdge G hconn hn (X t ω)).1
    set jStar := (maxEdge G hconn hn (X t ω)).2
    have hC_ds := transpose_mul_self_mem_doublyStochastic (hA_ds ω)
    have hterm_nn : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
        0 ≤ ((A t ω)ᵀ * A t ω) i j * ‖X t ω i - X t ω j‖ ^ 2 := fun i j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hC_ds) (sq_nonneg _)
    have hinner_le : ((A t ω)ᵀ * A t ω) iStar jStar * ‖X t ω iStar - X t ω jStar‖ ^ 2 ≤
        ∑ j ∈ Finset.Ioi iStar, ((A t ω)ᵀ * A t ω) iStar j * ‖X t ω iStar - X t ω j‖ ^ 2 :=
      Finset.single_le_sum (hterm_nn iStar)
        (Finset.mem_Ioi.mpr (maxEdge_lt G hconn hn (X t ω)))
    have houter_le :
        (∑ j ∈ Finset.Ioi iStar, ((A t ω)ᵀ * A t ω) iStar j * ‖X t ω iStar - X t ω j‖ ^ 2) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((A t ω)ᵀ * A t ω) i j * ‖X t ω i - X t ω j‖ ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg (hterm_nn i)) (Finset.mem_univ iStar)
    have heq_term : cMax ω * Dsq ω =
        ((A t ω)ᵀ * A t ω) iStar jStar * ‖X t ω iStar - X t ω jStar‖ ^ 2 := by
      dsimp [cMax, Dsq]
      rw [maxEdge_norm_eq G hconn hn (X t ω)]
    linarith [hdrop, hinner_le, houter_le, heq_term]
  have hmono := condExp_mono (m := ℱ t) hprod_int (hV_int.sub hVAX_int) hpt
  have hsub := condExp_sub hV_int hVAX_int (ℱ t)
  have hVX_ce : μ[VX | ℱ t] = VX := condExp_of_stronglyMeasurable (ℱ.le t) hVX_sm hV_int
  have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_right hDsq_sm hprod_int hcMax_int
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd_pos : (0 : ℝ) < (G.diam : ℝ) := by exact_mod_cast (by omega : 0 < G.diam)
    positivity
  refine ⟨?_, hcf_nn, hcf_lt⟩
  filter_upwards [hmono, hsub, hpull, hcond] with ω h1 h2 h3 h4
  change μ[fun ω' ↦ cMax ω' * Dsq ω' | ℱ t] ω ≤ μ[VX - VAX | ℱ t] ω at h1
  rw [h2, Pi.sub_apply, hVX_ce] at h1
  have h3' : μ[fun ω' ↦ cMax ω' * Dsq ω' | ℱ t] ω = μ[cMax | ℱ t] ω * Dsq ω := h3
  rw [h3'] at h1
  have hD_nn : 0 ≤ Dsq ω := sq_nonneg _
  have hδD : δ * Dsq ω ≤ μ[cMax | ℱ t] ω * Dsq ω := mul_le_mul_of_nonneg_right h4 hD_nn
  have hvar := two_mul_lyapunovV_le_mul_graphMaxDist_sq hconn hn (X t ω)
  have hfrac_le : 2 * δ / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2) * VX ω ≤ δ * Dsq ω := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hmul : δ * ((2 : ℝ) * VX ω) ≤ δ * (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2 * Dsq ω) :=
      mul_le_mul_of_nonneg_left hvar hδ.le
    linarith
  rw [contractionFactor_def]
  change μ[VAX | ℱ t] ω ≤ (1 - 2 * δ / (((n : ℝ) - 1) * (G.diam : ℝ) ^ 2)) * VX ω
  linarith

/-- Contraction property for a fixed connected graph: if a sequence of `ℱ (t + 1)`-measurable
doubly stochastic averaging matrices places at least `δ > 0` conditional expected weight on the
max-edge of `G` at every time `t`, then it satisfies `IsContractingWith` with factor
`contractionFactor n G.diam δ`. -/
theorem maxEdgeContraction {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {δ : ℝ}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (A t))
    (hA_ds : ∀ t ω, A t ω ∈ doublyStochastic ℝ (Fin n))
    (hδ : 0 < δ)
    (hcond : ∀ t, (fun _ ↦ δ) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge G hconn hn (X t ω)).1 (maxEdge G hconn hn (X t ω)).2 | ℱ t]) :
    IsContractingWith A X ℱ μ (contractionFactor n G.diam δ) := by
  have hstep0 := maxEdgeContraction_step hconn hn hX (hV_int 0) (hA_meas 0) (hA_ds 0) hδ (hcond 0)
  refine isContractingWith_iff.mpr ⟨hstep0.2.1, hstep0.2.2, fun t ↦ ?_⟩
  exact (maxEdgeContraction_step hconn hn hX (hV_int t) (hA_meas t) (hA_ds t) hδ (hcond t)).1

end ContractionFactorAndTheorem

/-! ### 3. Extension to Time-Varying Connected Graphs -/

section TimeVaryingGraphs

/-- Contraction property for time-varying connected graphs `G t`: each step contracts with factor
`contractionFactor n (G t).diam δ ≤ 1 - 2 * δ / (n - 1) ^ 3`, yielding a uniform contraction
property with factor `1 - 2 * δ / (n - 1) ^ 3`. -/
theorem maxEdgeContraction_timeVarying {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : ℕ → SimpleGraph (Fin n)}
    (hconn : ∀ t, (G t).Connected) (hn : 1 < n)
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {δ : ℝ}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (A t))
    (hA_ds : ∀ t ω, A t ω ∈ doublyStochastic ℝ (Fin n))
    (hδ : 0 < δ)
    (hcond : ∀ t, (fun _ ↦ δ) ≤ᵐ[μ]
      μ[fun ω ↦ ((A t ω)ᵀ * A t ω)
        (maxEdge (G t) (hconn t) hn (X t ω)).1 (maxEdge (G t) (hconn t) hn (X t ω)).2 | ℱ t]) :
    (∀ t, μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
        fun ω ↦ contractionFactor n (G t).diam δ * lyapunovV (X t ω)) ∧
      (∀ t, contractionFactor n (G t).diam δ ≤ 1 - 2 * δ / ((n : ℝ) - 1) ^ 3) ∧
      IsContractingWith A X ℱ μ (1 - 2 * δ / ((n : ℝ) - 1) ^ 3) ∧
      IsContracting A X ℱ μ := by
  have : NeZero n := ⟨by omega⟩
  have hstep : ∀ t,
      (μ[fun ω ↦ lyapunovV (gossipAction (A t ω) (X t ω)) | ℱ t] ≤ᵐ[μ]
          fun ω ↦ contractionFactor n (G t).diam δ * lyapunovV (X t ω)) ∧
        0 ≤ contractionFactor n (G t).diam δ ∧ contractionFactor n (G t).diam δ < 1 := fun t ↦
    maxEdgeContraction_step (hconn t) hn hX (hV_int t) (hA_meas t) (hA_ds t) hδ (hcond t)
  have hcf_sub : contractionFactor n (n - 1) δ = 1 - 2 * δ / ((n : ℝ) - 1) ^ 3 := by
    rw [contractionFactor_def, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hbound : ∀ t, contractionFactor n (G t).diam δ ≤ 1 - 2 * δ / ((n : ℝ) - 1) ^ 3 := fun t ↦ by
    rw [← hcf_sub]
    exact contractionFactor_mono_diam hn (one_le_diam_of_connected (hconn t) hn)
      (diam_le_sub_one_of_connected (hconn t)) hδ.le
  have hlam_nn : 0 ≤ 1 - 2 * δ / ((n : ℝ) - 1) ^ 3 :=
    (hstep 0).2.1.trans (hbound 0)
  have hlam_lt : 1 - 2 * δ / ((n : ℝ) - 1) ^ 3 < 1 := by
    rw [← hcf_sub]
    exact contractionFactor_lt_one hn (by omega) hδ
  have hconWith : IsContractingWith A X ℱ μ (1 - 2 * δ / ((n : ℝ) - 1) ^ 3) := by
    refine isContractingWith_iff.mpr ⟨hlam_nn, hlam_lt, fun t ↦ ?_⟩
    filter_upwards [(hstep t).1] with ω hω
    exact hω.trans (mul_le_mul_of_nonneg_right (hbound t) (lyapunovV_nonneg _))
  exact ⟨fun t ↦ (hstep t).1, hbound, hconWith, hconWith.isContracting⟩

end TimeVaryingGraphs

/-! ### 4. Contraction and Almost Sure Convergence Corollaries for the Four Schemes -/

section SchemeCorollaries

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Global Max-Gossip satisfies `IsContractingWith` with factor
`contractionFactor n G.diam (1 / 2)`. -/
theorem isContractingWith_globalMaxGossip {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA : IsGlobalMaxGossip G hconn hn A X) :
    IsContractingWith A X ℱ μ (contractionFactor n G.diam (1 / 2)) :=
  maxEdgeContraction hconn hn hX hV_int (hA.stronglyMeasurable hX) hA.mem_doublyStochastic
    (by norm_num) (globalMaxGossip_maxEdge_condExp_ge G hconn hn A X ℱ μ hA)

/-- Local Max-Gossip satisfies `IsContractingWith` with factor
`contractionFactor n G.diam (1 / n)`. -/
theorem isContractingWith_localMaxGossip {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {s : ℕ → Ω → Fin n}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA : IsLocalMaxGossip G hconn hn A X s ℱ μ) :
    IsContractingWith A X ℱ μ (contractionFactor n G.diam (1 / (n : ℝ))) := by
  have hδ : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact maxEdgeContraction hconn hn hX hV_int (hA.stronglyMeasurable hX) hA.mem_doublyStochastic
    hδ (localMaxGossip_maxEdge_condExp_ge G hconn hn A X s ℱ μ hX hA)

/-- Randomized Gossip satisfies `IsContractingWith` with factor
`contractionFactor n G.diam (minEdgeProb G P / n)`. -/
theorem isContractingWith_randomizedGossip {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {P : Matrix (Fin n) (Fin n) ℝ} {ℱ : Filtration ℕ mΩ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {u v : ℕ → Ω → Fin n}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA : IsRandomizedGossip G P A u v ℱ μ) :
    IsContractingWith A X ℱ μ (contractionFactor n G.diam (minEdgeProb G P / (n : ℝ))) := by
  have hP_pos : 0 < minEdgeProb G P :=
    minEdgeProb_pos hconn hn (fun i j hadj ↦ ((isRandomizedGossip_iff.mp hA).2.2.1 i j).mpr hadj)
  have hδ : 0 < minEdgeProb G P / (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact maxEdgeContraction hconn hn hX hV_int hA.stronglyMeasurable hA.mem_doublyStochastic
    hδ (randomizedGossip_maxEdge_condExp_ge G hconn hn P A X u v ℱ μ hX hA)

/-- Load-Balancing satisfies `IsContractingWith` with factor
`contractionFactor n G.diam (1 / (2 * (n - 1) ^ 2))`. -/
theorem isContractingWith_loadBalancing {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hn : 1 < n) {ℱ : Filtration ℕ mΩ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {X : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)}
    (hX : StronglyAdapted ℱ X)
    (hV_int : ∀ t, Integrable (fun ω ↦ lyapunovV (X t ω)) μ)
    (hA : IsLoadBalancing G A X rank ℱ μ) :
    IsContractingWith A X ℱ μ (contractionFactor n G.diam (1 / (2 * ((n : ℝ) - 1) ^ 2))) := by
  have hδ : (0 : ℝ) < 1 / (2 * ((n : ℝ) - 1) ^ 2) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  exact maxEdgeContraction hconn hn hX hV_int (hA.stronglyMeasurable hX) hA.mem_doublyStochastic
    hδ (loadBalancing_maxEdge_condExp_ge G hconn hn A X rank ℱ μ hX hA)

/-- Almost sure convergence of distributed subgradient optimization under Global Max-Gossip. -/
theorem ae_tendsto_optSet_globalMaxGossip [FiniteDimensional ℝ E]
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X Gsub : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X Gsub ℱ)
    (hA : IsGlobalMaxGossip G hconn hn A X)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar) := by
  have : NeZero n := ⟨by omega⟩
  have hcon : IsContracting A X ℱ μ :=
    (isContractingWith_globalMaxGossip hconn hn (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn hL hX0) hA).isContracting
  exact ae_tendsto_optSet_of_contracting hdyn hcon hf hopt hL hα hX0

/-- Almost sure convergence of distributed subgradient optimization under Local Max-Gossip. -/
theorem ae_tendsto_optSet_localMaxGossip [FiniteDimensional ℝ E]
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X Gsub : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {s : ℕ → Ω → Fin n}
    {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X Gsub ℱ)
    (hA : IsLocalMaxGossip G hconn hn A X s ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar) := by
  have : NeZero n := ⟨by omega⟩
  have hcon : IsContracting A X ℱ μ :=
    (isContractingWith_localMaxGossip hconn hn (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn hL hX0) hA).isContracting
  exact ae_tendsto_optSet_of_contracting hdyn hcon hf hopt hL hα hX0

/-- Almost sure convergence of distributed subgradient optimization under Load-Balancing. -/
theorem ae_tendsto_optSet_loadBalancing [FiniteDimensional ℝ E]
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {f : Fin n → E → ℝ} {α : ℕ → ℝ} {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X Gsub : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)}
    {rank : ℕ → Ω → Fin n → Equiv.Perm (Fin n)}
    {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X Gsub ℱ)
    (hA : IsLoadBalancing G A X rank ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar) := by
  have : NeZero n := ⟨by omega⟩
  have hcon : IsContracting A X ℱ μ :=
    (isContractingWith_loadBalancing hconn hn (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn hL hX0) hA).isContracting
  exact ae_tendsto_optSet_of_contracting hdyn hcon hf hopt hL hα hX0

/-- Almost sure convergence of distributed subgradient optimization under Randomized Gossip. -/
theorem ae_tendsto_optSet_randomizedGossip [FiniteDimensional ℝ E]
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hn : 1 < n)
    {P : Matrix (Fin n) (Fin n) ℝ} {f : Fin n → E → ℝ} {α : ℕ → ℝ}
    {A : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {W X Gsub : ℕ → Ω → PiLp 2 (fun _ : Fin n ↦ E)} {u v : ℕ → Ω → Fin n}
    {ℱ : Filtration ℕ mΩ} {L : Fin n → ℝ}
    (hdyn : IsSubgradDynamics f α A W X Gsub ℱ)
    (hA : IsRandomizedGossip G P A u v ℱ μ)
    (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hopt : (optSet f).Nonempty) (hL : BoundedSubgradients f L)
    (hα : DiminishingStepSize α) (hX0 : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, ∃ wStar ∈ optSet f, ∀ i : Fin n, Tendsto (fun t ↦ W (t + 1) ω i) atTop (𝓝 wStar) := by
  have : NeZero n := ⟨by omega⟩
  have hcon : IsContracting A X ℱ μ :=
    (isContractingWith_randomizedGossip hconn hn (isSubgradDynamics_iff.mp hdyn).1
      (integrable_lyapunovV_X hdyn hL hX0) hA).isContracting
  exact ae_tendsto_optSet_of_contracting hdyn hcon hf hopt hL hα hX0

end SchemeCorollaries

end Papers.arxiv_2205_00647
