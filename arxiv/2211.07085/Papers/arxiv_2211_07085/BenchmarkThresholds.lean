module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v2), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07085.BenchmarkCerts
public import Papers.arxiv_2211_07085.CouplingBenchmarks
public import Papers.arxiv_2211_07085.StabilityThreshold

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_07085.ThresholdAnalysis

/-!
# Benchmark Decoding Threshold Separations (`arXiv:2211.07085v2`)

Rigorous decoding-threshold upper bounds on the three independent benchmark LDPC ensembles,
lower bounds on the marginal-matched correlated benchmark ensembles via certified integer-step
contraction trajectories (`BenchmarkCerts`) and linear tail contraction, and strict threshold
separation theorems for Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin
Lee, *Degree-degree Correlated Low-density Parity-check Codes Over a Binary Erasure Channel*
(`arXiv:2211.07085v2`), formalized under standard Lean axioms.

## Main declarations

- **Independent ensemble threshold upper bounds**: `threshold_le_of_indep_inv`,
  `threshold_bazziIndependent01115_le`, `threshold_richardsonUrbankeIndependent_le`.
- **Correlated ensemble threshold lower bounds**: `le_threshold_bazziCorrelated01115`,
  `le_threshold_richardsonUrbankeCorrelated`.
- **Strict threshold separation theorems**: `threshold_bazziIndependent01115_lt_correlated`,
  `threshold_richardsonUrbankeIndependent_lt_correlated`.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v2`):
- Section I (`lines 523–524`), Section IV-B (`\label{sec:generalnum}`, lines 1461–1462), and
  Appendix D (`\label{sec:appdetail}`, lines 1960–2058):
  `threshold_richardsonUrbankeIndependent_lt_correlated`,
  `threshold_bazziIndependent01115_lt_correlated`.
-/

public section

namespace Papers.arxiv_2211_07085

open scoped BigOperators Topology
open Filter Finset

/-! ### 1. General Independent Threshold Upper Bound and Integer Rounding Soundness -/

/-- Expected variable-to-check erasure probability incoming to a check node of degree `y`. -/
noncomputable def vBar (B : BivariateEdgeEnsemble) (δ : ℝ) (i y : ℕ) : ℝ :=
  ∑ x ∈ B.varDegs, alpha B δ i x * B.condVarGivenCheck x y

/-- Definitional unfolding of `vBar`. -/
lemma vBar_def (B : BivariateEdgeEnsemble) (δ : ℝ) :
    vBar B δ = fun i y : ℕ ↦ ∑ x ∈ B.varDegs, alpha B δ i x * B.condVarGivenCheck x y := by
  rfl

/-- Pointwise evaluation formula for `vBar`. -/
theorem vBar_apply (B : BivariateEdgeEnsemble) (δ : ℝ) (i y : ℕ) :
    vBar B δ i y = ∑ x ∈ B.varDegs, alpha B δ i x * B.condVarGivenCheck x y := by rfl

/-- At iteration `0`, `vBar` equals `δ` whenever `0 < B.checkEdgeMarginal y`. -/
lemma vBar_zero (B : BivariateEdgeEnsemble) (δ : ℝ) {y : ℕ}
    (hy : 0 < B.checkEdgeMarginal y) : vBar B δ 0 y = δ := by
  simp_rw [vBar_apply, alpha_zero, ← Finset.mul_sum, B.sum_condVarGivenCheck hy, mul_one]

/-- Nonnegativity of `vBar`. -/
lemma vBar_nonneg (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i y : ℕ) : 0 ≤ vBar B δ i y :=
  Finset.sum_nonneg fun x _ ↦
    mul_nonneg (alpha_nonneg B hδ0 hδ1 i x) (B.condVarGivenCheck_nonneg x y)

/-- Upper bound `vBar ≤ δ`. -/
lemma vBar_le_delta (B : BivariateEdgeEnsemble) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (i y : ℕ) : vBar B δ i y ≤ δ :=
  (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_right (alpha_le_delta B hδ0 hδ1 i x)
      (B.condVarGivenCheck_nonneg x y)).trans
    (by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hδ0 (B.sum_condVarGivenCheck_le_one y))

/-- Rewrite `beta B δ (i + 1) y` in terms of `vBar B δ i y`. -/
lemma beta_succ_eq_vBar (B : BivariateEdgeEnsemble) (δ : ℝ) (i y : ℕ) :
    beta B δ (i + 1) y = 1 - (1 - vBar B δ i y) ^ (y - 1) := by
  rw [beta_succ, vBar_apply]

private lemma one_sub_pow_ge_linear {z : ℝ} (hz : z ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * z ≤ (1 - z) ^ k := by
  have h := one_add_mul_le_pow (a := -z) (by linarith) k
  rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h

/-- Linear upper bound `beta B δ (i + 1) y ≤ (y - 1) * vBar B δ i y`. -/
lemma beta_succ_le_deg_mul_vBar (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ℕ) {y : ℕ} :
    beta B δ (i + 1) y ≤ ((y - 1 : ℕ) : ℝ) * vBar B δ i y := by
  have hv1 := (vBar_le_delta B hδ0 hδ1 i y).trans hδ1
  rw [beta_succ_eq_vBar]
  linarith [one_sub_pow_ge_linear hv1 (y - 1)]

/-- Independent-product invariant upper-bound criterion for `threshold`: if `B` is product-form
with positive marginals on its degree supports and `(v₀, u₀)` satisfies `0 < u₀ ≤ 1`,
`u₀ ≤ ∑ y, (1 - (1 - v₀)^(y-1)) q(y)`, and `v₀ ≤ δ ∑ x, u₀^(x-1) p(x)`, then `threshold B ≤ δ`. -/
theorem threshold_le_of_indep_inv (B : BivariateEdgeEnsemble) {δ v₀ u₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hu0_pos : 0 < u₀) (hu0_le : u₀ ≤ 1)
    (hind : ∀ x y, B.jointProb x y = B.varEdgeMarginal x * B.checkEdgeMarginal y)
    (hvm : ∀ x ∈ B.varDegs, 0 < B.varEdgeMarginal x)
    (hcm : ∀ y ∈ B.checkDegs, 0 < B.checkEdgeMarginal y)
    (hu_inv : u₀ ≤ ∑ y ∈ B.checkDegs, (1 - (1 - v₀) ^ (y - 1)) * B.checkEdgeMarginal y)
    (hv_inv : v₀ ≤ δ * ∑ x ∈ B.varDegs, u₀ ^ (x - 1) * B.varEdgeMarginal x) :
    threshold B ≤ δ := by
  have hcv : ∀ x ∈ B.varDegs, ∀ y ∈ B.checkDegs,
      B.condCheckGivenVar x y = B.checkEdgeMarginal y := fun x hx y _ ↦ by
    rw [B.condCheckGivenVar_apply, hind x y, mul_div_cancel_left₀ _ (hvm x hx).ne']
  have hvc : ∀ x ∈ B.varDegs, ∀ y ∈ B.checkDegs,
      B.condVarGivenCheck x y = B.varEdgeMarginal x := fun x _ y hy ↦ by
    rw [B.condVarGivenCheck_apply, hind x y, mul_div_cancel_right₀ _ (hcm y hy).ne']
  have hv_step : ∀ i : ℕ, (∀ x ∈ B.varDegs, δ * u₀ ^ (x - 1) ≤ alpha B δ i x) →
      ∀ y ∈ B.checkDegs, v₀ ≤ vBar B δ i y := fun i ha y hy ↦ by
    refine hv_inv.trans ?_
    rw [Finset.mul_sum, vBar_apply]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [hvc x hx y hy]
    calc δ * (u₀ ^ (x - 1) * B.varEdgeMarginal x)
        = (δ * u₀ ^ (x - 1)) * B.varEdgeMarginal x := by ring
      _ ≤ alpha B δ i x * B.varEdgeMarginal x :=
          mul_le_mul_of_nonneg_right (ha x hx) (B.varEdgeMarginal_nonneg x)
  have hβ_ge : ∀ i : ℕ, (∀ x ∈ B.varDegs, δ * u₀ ^ (x - 1) ≤ alpha B δ i x) →
      ∀ x ∈ B.varDegs,
        u₀ ≤ ∑ y ∈ B.checkDegs, beta B δ (i + 1) y * B.condCheckGivenVar x y := fun i ha x hx ↦ by
    refine hu_inv.trans (Finset.sum_le_sum fun y hy ↦ ?_)
    rw [hcv x hx y hy]
    refine mul_le_mul_of_nonneg_right ?_ (B.checkEdgeMarginal_nonneg y)
    rw [beta_succ_eq_vBar]
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr ((vBar_le_delta B hδ0.le hδ1 i y).trans
      hδ1)) (sub_le_sub_left (hv_step i ha y hy) 1) (y - 1)) 1
  have ha_ge : ∀ i : ℕ, ∀ x ∈ B.varDegs, δ * u₀ ^ (x - 1) ≤ alpha B δ i x :=
    Nat.rec (fun x _ ↦ by
      rw [alpha_zero]
      exact mul_le_of_le_one_right hδ0.le (pow_le_one₀ hu0_pos.le hu0_le)) fun i ih x hx ↦ by
      rw [alpha_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0_pos.le (hβ_ge i ih x hx) (x - 1)) hδ0.le
  have hg_le : ∀ i : ℕ, gamma B δ (i + 1) ≤
      1 - δ * ∑ x ∈ B.varDegs, u₀ ^ x * B.varNodeDist x := fun i ↦ by
    rw [gamma_eq_one_sub]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx ↦ ?_)
      hδ0.le) 1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0_pos.le (hβ_ge i (ha_ge i) x hx) x)
      (B.varNodeDist_nonneg x)
  have hsum_pos : 0 < ∑ x ∈ B.varDegs, u₀ ^ x * B.varNodeDist x := by
    obtain ⟨x₀, hx₀⟩ := B.varDegs_nonempty
    have hx₀_pos : 0 < B.varNodeDist x₀ := by
      rw [B.varNodeDist_of_mem hx₀]
      exact div_pos (div_pos (hvm x₀ hx₀) (Nat.cast_pos.mpr (B.varDegs_pos x₀ hx₀)))
        B.invAvgVarDeg_pos
    exact (mul_pos (pow_pos hu0_pos x₀) hx₀_pos).trans_le
      (Finset.single_le_sum (fun x _ ↦
        mul_nonneg (pow_nonneg hu0_pos.le x) (B.varNodeDist_nonneg x)) hx₀)
  refine threshold_le_of_not_tendsto_gamma B hδ0.le fun ht ↦ ?_
  have hc_lt : 1 - δ * ∑ x ∈ B.varDegs, u₀ ^ x * B.varNodeDist x < 1 := by
    linarith [mul_pos hδ0 hsum_pos]
  exact hc_lt.not_ge (le_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr ht)
    (Filter.Eventually.of_forall hg_le))

private lemma ceilDiv_ge {num den : ℕ} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (ceilDiv num den : ℝ) := by
  rw [ceilDiv_def, div_le_iff₀ (Nat.cast_pos.mpr hden)]
  exact_mod_cast (by
    have h := Nat.lt_div_mul_add hden (a := num + den - 1)
    omega : num ≤ ((num + den - 1) / den) * den)

private lemma nat_div_le_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma powLowerInt_le_real {z M : ℕ} (hM : 0 < M) (hz : z ≤ M) :
    ∀ k : ℕ, (powLowerInt z k M : ℝ) / (M : ℝ) ≤ ((z : ℝ) / (M : ℝ)) ^ k
  | 0 => by rw [powLowerInt_zero, div_self (Nat.cast_ne_zero.mpr hM.ne'), pow_zero]
  | k + 1 => by
      have ih := powLowerInt_le_real hM hz k
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hstep : (powLowerInt z (k + 1) M : ℝ) ≤ ((powLowerInt z k M * z : ℕ) : ℝ) / (M : ℝ) := by
        rw [powLowerInt_succ]; exact nat_div_le_real hM
      rw [div_le_iff₀ hM_pos]
      calc (powLowerInt z (k + 1) M : ℝ)
          ≤ ((powLowerInt z k M : ℝ) * (z : ℝ)) / (M : ℝ) := by simpa [Nat.cast_mul] using hstep
        _ = ((powLowerInt z k M : ℝ) / (M : ℝ)) * (z : ℝ) := by ring
        _ ≤ ((z : ℝ) / (M : ℝ)) ^ k * (z : ℝ) := mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg z)
        _ = ((z : ℝ) / (M : ℝ)) ^ (k + 1) * (M : ℝ) := by
            rw [pow_succ]; field_simp [hM_pos.ne']

private lemma powLowerInt_le_M {z M : ℕ} (hM : 0 < M) (hz : z ≤ M) :
    ∀ k : ℕ, powLowerInt z k M ≤ M
  | 0 => by rw [powLowerInt_zero]
  | k + 1 => by
      rw [powLowerInt_succ]
      exact (Nat.div_le_div_right (Nat.mul_le_mul (powLowerInt_le_M hM hz k) hz)).trans_eq
        (Nat.mul_div_left M hM)

/-- Soundness of upper-bound integer power `powUpperInt`. -/
lemma real_pow_le_powUpperInt {x M : ℕ} (hM : 0 < M) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r ≤ (x : ℝ) / (M : ℝ)) :
    ∀ k : ℕ, r ^ k ≤ (powUpperInt x k M : ℝ) / (M : ℝ)
  | 0 => by rw [pow_zero, powUpperInt_zero, div_self (Nat.cast_ne_zero.mpr hM.ne')]
  | k + 1 => by
      have ih := real_pow_le_powUpperInt hM r hr0 hr k
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have h1 : r ^ (k + 1) ≤ ((powUpperInt x k M : ℝ) / (M : ℝ)) * ((x : ℝ) / (M : ℝ)) := by
        rw [pow_succ]; exact mul_le_mul ih hr hr0 (div_nonneg (Nat.cast_nonneg _) hM_pos.le)
      have h2 : (((powUpperInt x k M * x : ℕ) : ℝ) / (M : ℝ)) ≤
          (powUpperInt x (k + 1) M : ℝ) := by
        rw [powUpperInt_succ]; exact ceilDiv_ge hM
      have h1' : r ^ (k + 1) ≤ (((powUpperInt x k M * x : ℕ) : ℝ) / (M : ℝ)) / (M : ℝ) := by
        refine h1.trans_eq ?_
        rw [Nat.cast_mul]
        ring
      exact h1'.trans (div_le_div_of_nonneg_right h2 hM_pos.le)

/-- Integer upper bound on `1 - (1 - v)^k` from `v ≤ a / 100000`. -/
lemma one_sub_powLower_bound {v : ℝ} {a : ℕ} (k : ℕ)
    (hva : v ≤ (a : ℝ) / 100000) (ha : a ≤ 100000) :
    1 - (1 - v) ^ k ≤ ((100000000 - powLowerInt ((100000 - a) * 1000) k 100000000 : ℕ) : ℝ) /
      100000000 := by
  have hz_le : (100000 - a) * 1000 ≤ 100000000 := by omega
  have hlow := powLowerInt_le_real (z := (100000 - a) * 1000) (M := 100000000)
    (by decide) hz_le k
  have hle_M := powLowerInt_le_M (z := (100000 - a) * 1000) (M := 100000000) (by decide) hz_le k
  have hcast : (((100000 - a) * 1000 : ℕ) : ℝ) / (100000000 : ℝ) = 1 - (a : ℝ) / 100000 := by
    rw [Nat.cast_mul, Nat.cast_sub ha]; norm_num; ring
  have ha1 : (a : ℝ) / 100000 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast ha)
  have hbase_nn : 0 ≤ (((100000 - a) * 1000 : ℕ) : ℝ) / (100000000 : ℝ) := by
    rw [hcast]; linarith
  have hpow : ((((100000 - a) * 1000 : ℕ) : ℝ) / (100000000 : ℝ)) ^ k ≤ (1 - v) ^ k :=
    pow_le_pow_left₀ hbase_nn (by rw [hcast]; linarith) k
  have htr : (powLowerInt ((100000 - a) * 1000) k 100000000 : ℝ) / (100000000 : ℝ) ≤ (1 - v) ^ k :=
    hlow.trans (by exact_mod_cast hpow)
  rw [Nat.cast_sub hle_M]
  norm_num at htr ⊢
  linarith

/-- Soundness of integer convex combination via `ceilDiv`. -/
lemma linear_conv_ceilDiv {w₁ w₂ C b₁ b₂ U : ℕ} (hC : 0 < C) {val : ℝ}
    (hval : val ≤ (w₁ : ℝ) / (C : ℝ) * ((b₁ : ℝ) / (U : ℝ)) +
      (w₂ : ℝ) / (C : ℝ) * ((b₂ : ℝ) / (U : ℝ))) :
    val ≤ (ceilDiv (w₁ * b₁ + w₂ * b₂) C : ℝ) / (U : ℝ) := by
  have hc := ceilDiv_ge (num := w₁ * b₁ + w₂ * b₂) (den := C) hC
  have hc' : (((w₁ * b₁ + w₂ * b₂ : ℕ) : ℝ) / (C : ℝ)) / (U : ℝ) ≤
      (ceilDiv (w₁ * b₁ + w₂ * b₂) C : ℝ) / (U : ℝ) :=
    div_le_div_of_nonneg_right hc (Nat.cast_nonneg U)
  push_cast at hc'
  refine hval.trans (hc'.trans_eq' ?_)
  ring

/-- Soundness of one scaled `vBar` integer ceiling step. -/
lemma vBar_ceil_step_le {n sum C D U m next : ℕ} (hC : 0 < C) (hD : 0 < D) (hU : 0 < U)
    (hm : m ≤ next) (hm_eq : m = ceilDiv (n * sum * 100000) (D * C * U)) {val : ℝ}
    (hval : val ≤ (n : ℝ) / (D : ℝ) * ((sum : ℝ) / ((C : ℝ) * (U : ℝ)))) :
    val ≤ (next : ℝ) / 100000 := by
  have hc := ceilDiv_ge (num := n * sum * 100000) (den := D * C * U) (by positivity)
  have h1 : val ≤ ((ceilDiv (n * sum * 100000) (D * C * U) : ℕ) : ℝ) / 100000 := by
    have hdiv := div_le_div_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 100000)
    push_cast at hdiv
    refine hval.trans (hdiv.trans_eq' ?_)
    have hD0 : (D : ℝ) ≠ 0 := by positivity
    have hC0 : (C : ℝ) ≠ 0 := by positivity
    have hU0 : (U : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hm_eq] at h1
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num))

/-- Linear Lyapunov contraction criterion showing `f, g → 0`. -/
lemma linear_tail_bound {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) {W₀ : ℝ} (hW₀ : 0 ≤ W₀) {f g : ℕ → ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hg0 : ∀ j, 0 ≤ g j) (hbase : w₀ * f 0 + w₁ * g 0 ≤ W₀)
    (hstep : ∀ j, w₀ * f j + w₁ * g j ≤ W₀ → w₀ * f (j + 1) + w₁ * g (j + 1) ≤
      c * (w₀ * f j + w₁ * g j)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) := by
  have hW_bound : ∀ k, w₀ * f k + w₁ * g k ≤ c ^ k * W₀ :=
    Nat.rec (by simpa using hbase) fun k ih ↦ by
      have hk : w₀ * f k + w₁ * g k ≤ W₀ :=
        ih.trans (mul_le_of_le_one_left hW₀ (pow_le_one₀ hc0 hc1.le))
      exact (hstep k hk).trans
        ((mul_le_mul_of_nonneg_left ih hc0).trans_eq (by rw [pow_succ']; ring))
  have ht0 : Tendsto (fun k : ℕ ↦ c ^ k * W₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const W₀
  have hW_tendsto : Tendsto (fun k : ℕ ↦ w₀ * f k + w₁ * g k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun k ↦ add_nonneg (mul_nonneg hw₀.le (hf0 k)) (mul_nonneg hw₁.le (hg0 k))) hW_bound
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using hW_tendsto.div_const w₀) hf0 fun k ↦ (le_div_iff₀ hw₀).mpr ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using hW_tendsto.div_const w₁) hg0 fun k ↦ (le_div_iff₀ hw₁).mpr ?_⟩
  · linarith [mul_nonneg hw₁.le (hg0 k)]
  · linarith [mul_nonneg hw₀.le (hf0 k)]

private lemma tendsto_sum_finset_bench {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun i ↦ ∑ a ∈ s, f a i) atTop (𝓝 (∑ a ∈ s, g a)) :=
  s.cons_induction (by simp) (fun a s _ ih h ↦ by
    simp_rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb))) hf

/-- Transport convergence `vBar B δ · y → 0` for all `y ∈ B.checkDegs` to `alpha B δ · x → 0`. -/
lemma tendsto_alpha_zero_of_vBar_tendsto (B : BivariateEdgeEnsemble) {δ : ℝ}
    (hdv : 2 ≤ B.minVarDeg) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hv : ∀ y ∈ B.checkDegs, Tendsto (fun i ↦ vBar B δ i y) atTop (𝓝 0)) :
    ∀ x ∈ B.varDegs, Tendsto (fun i ↦ alpha B δ i x) atTop (𝓝 0) := fun x hx ↦ by
  have hx2 : 2 ≤ x := hdv.trans (B.minVarDeg_le hx)
  have hβ : ∀ y ∈ B.checkDegs, Tendsto (fun i ↦ beta B δ (i + 1) y) atTop (𝓝 0) := fun y hy ↦ by
    have h0 : Tendsto (fun i ↦ ((y - 1 : ℕ) : ℝ) * vBar B δ i y) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hv y hy).const_mul ((y - 1 : ℕ) : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun i ↦ beta_nonneg B hδ0 hδ1 (i + 1) y) (fun i ↦ beta_succ_le_deg_mul_vBar B hδ0 hδ1 i)
  have hu : Tendsto (fun i ↦ ∑ y ∈ B.checkDegs,
      beta B δ (i + 1) y * B.condCheckGivenVar x y) atTop (𝓝 0) := by
    have hs := tendsto_sum_finset_bench B.checkDegs fun y hy ↦ by
      simpa only [zero_mul] using (hβ y hy).mul_const (B.condCheckGivenVar x y)
    simpa only [Finset.sum_const_zero] using hs
  have ha1 : Tendsto (fun i ↦ alpha B δ (i + 1) x) atTop (𝓝 0) := by
    have hpow := hu.pow (x - 1)
    rw [zero_pow (by omega : x - 1 ≠ 0)] at hpow
    have hm := hpow.const_mul δ
    rw [mul_zero] at hm
    simpa [alpha_succ] using hm
  exact (tendsto_add_atTop_iff_nat 1).mp ha1

/-! ### 2. Bazzi et al. (2004) Example 9 Benchmark (`a = 0.1115`) -/

/-- Upper bound `threshold bazziIndependent01115 ≤ 392 / 1000` (Section IV-B / Appendix D.3). -/
theorem threshold_bazziIndependent01115_le :
    threshold bazziIndependent01115 ≤ 392 / 1000 := by
  have hvm : ∀ x ∈ bazziIndependent01115.varDegs,
      0 < bazziIndependent01115.varEdgeMarginal x := fun x hx ↦ by
    rw [bazziIndependent01115_varDegs] at hx
    rw [bazziIndependent01115_varEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hcm : ∀ y ∈ bazziIndependent01115.checkDegs,
      0 < bazziIndependent01115.checkEdgeMarginal y := fun y hy ↦ by
    rw [bazziIndependent01115_checkDegs] at hy
    rw [bazziIndependent01115_checkEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  refine threshold_le_of_indep_inv bazziIndependent01115 (δ := 392 / 1000) (v₀ := 133 / 500)
    (u₀ := 8741 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    bazziIndependent01115_jointProb_eq_mul hvm hcm ?_ ?_
  · rw [bazziIndependent01115_checkDegs, Finset.sum_pair (by decide : (7 : ℕ) ≠ 8)]
    simp only [bazziIndependent01115_checkEdgeMarginal]; norm_num
  · rw [bazziIndependent01115_varDegs, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
    simp only [bazziIndependent01115_varEdgeMarginal]; norm_num

private lemma bazziCor_varDegs : bazziCorrelated01115.varDegs = {3, 4} := by
  simp [bazziCorrelated01115_def]

private lemma bazziCor_checkDegs : bazziCorrelated01115.checkDegs = {7, 8} := by
  simp [bazziCorrelated01115_def]

private lemma bazziCor_condCheck (x y : ℕ) :
    (x = 3 → y = 7 → bazziCorrelated01115.condCheckGivenVar x y = 0) ∧
    (x = 3 → y = 8 → bazziCorrelated01115.condCheckGivenVar x y = 1) ∧
    (x = 4 → y = 7 → bazziCorrelated01115.condCheckGivenVar x y = 1561 / 5331) ∧
    (x = 4 → y = 8 → bazziCorrelated01115.condCheckGivenVar x y = 3770 / 5331) := by
  have hinv := bazzi01115_preserves_invariants
  have h0 : bazziCorrelated01115.varEdgeMarginal 3 = 1115 / 10000 := by
    rw [hinv.1, bazziIndependent01115_varEdgeMarginal]; norm_num
  have h1 : bazziCorrelated01115.varEdgeMarginal 4 = 8885 / 10000 := by
    rw [hinv.1, bazziIndependent01115_varEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, bazziCorrelated01115_jointProb,
      bazziCorrelatedJointProb_apply]
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, h0]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, h1]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, h1]
    norm_num

private lemma bazziCor_condVar (x y : ℕ) :
    (x = 3 → y = 7 → bazziCorrelated01115.condVarGivenCheck x y = 0) ∧
    (x = 3 → y = 8 → bazziCorrelated01115.condVarGivenCheck x y = 669 / 4439) ∧
    (x = 4 → y = 7 → bazziCorrelated01115.condVarGivenCheck x y = 1) ∧
    (x = 4 → y = 8 → bazziCorrelated01115.condVarGivenCheck x y = 3770 / 4439) := by
  have hinv := bazzi01115_preserves_invariants
  have h7 : bazziCorrelated01115.checkEdgeMarginal 7 = 7 * (1115 / 10000) / 3 := by
    rw [hinv.2.1, bazziIndependent01115_checkEdgeMarginal]; norm_num
  have h8 : bazziCorrelated01115.checkEdgeMarginal 8 = 1 - 7 * (1115 / 10000) / 3 := by
    rw [hinv.2.1, bazziIndependent01115_checkEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condVarGivenCheck_apply, bazziCorrelated01115_jointProb,
      bazziCorrelatedJointProb_apply]
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, h8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, h7]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, h8]
    norm_num

private lemma bazziCor_step_sound (u v da db : ℕ)
    (h1 : (bzCorStep u v).1 ≤ u - da) (h2 : (bzCorStep u v).2 ≤ v - db)
    (_ : da ≤ u) (_ : db ≤ v)
    (hP : ∃ i : ℕ, vBar bazziCorrelated01115 (3922 / 10000) i 7 ≤ (u : ℝ) / 100000 ∧
      vBar bazziCorrelated01115 (3922 / 10000) i 8 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000) :
    ∃ i : ℕ, vBar bazziCorrelated01115 (3922 / 10000) i 7 ≤ ((u - da : ℕ) : ℝ) / 100000 ∧
      vBar bazziCorrelated01115 (3922 / 10000) i 8 ≤ ((v - db : ℕ) : ℝ) / 100000 ∧
      u - da ≤ 100000 ∧ v - db ≤ 100000 := by
  obtain ⟨i, hi7, hi8, hu10, hv10⟩ := hP
  have hδ0 : (0 : ℝ) ≤ 3922 / 10000 := by norm_num
  have hδ1 : (3922 / 10000 : ℝ) ≤ 1 := by norm_num
  have hβ7_le : beta bazziCorrelated01115 (3922 / 10000) (i + 1) 7 ≤
      ((100000000 - powLowerInt ((100000 - u) * 1000) 6 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 6 hi7 hu10
  have hβ8_le : beta bazziCorrelated01115 (3922 / 10000) (i + 1) 8 ≤
      ((100000000 - powLowerInt ((100000 - v) * 1000) 7 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 7 hi8 hv10
  set B7 := 100000000 - powLowerInt ((100000 - u) * 1000) 6 100000000
  set B8 := 100000000 - powLowerInt ((100000 - v) * 1000) 7 100000000
  set u1 := ceilDiv (1561 * B7 + 3770 * B8) 5331
  set q0 := powUpperInt B8 2 100000000
  set q1 := powUpperInt u1 3 100000000
  have hu3_nn : 0 ≤ ∑ y ∈ bazziCorrelated01115.checkDegs,
      beta bazziCorrelated01115 (3922 / 10000) (i + 1) y *
        bazziCorrelated01115.condCheckGivenVar 3 y :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 (i + 1) y)
      (bazziCorrelated01115.condCheckGivenVar_nonneg 3 y)
  have hu3_le : ∑ y ∈ bazziCorrelated01115.checkDegs,
      beta bazziCorrelated01115 (3922 / 10000) (i + 1) y *
        bazziCorrelated01115.condCheckGivenVar 3 y ≤ (B8 : ℝ) / 100000000 := by
    rw [bazziCor_checkDegs, Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
      (bazziCor_condCheck 3 7).1 rfl rfl, (bazziCor_condCheck 3 8).2.1 rfl rfl]
    linarith
  have hu4_nn : 0 ≤ ∑ y ∈ bazziCorrelated01115.checkDegs,
      beta bazziCorrelated01115 (3922 / 10000) (i + 1) y *
        bazziCorrelated01115.condCheckGivenVar 4 y :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 (i + 1) y)
      (bazziCorrelated01115.condCheckGivenVar_nonneg 4 y)
  have hu4_le : ∑ y ∈ bazziCorrelated01115.checkDegs,
      beta bazziCorrelated01115 (3922 / 10000) (i + 1) y *
        bazziCorrelated01115.condCheckGivenVar 4 y ≤ (u1 : ℝ) / 100000000 := by
    rw [bazziCor_checkDegs, Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
      (bazziCor_condCheck 4 7).2.2.1 rfl rfl, (bazziCor_condCheck 4 8).2.2.2 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have ha3_le : alpha bazziCorrelated01115 (3922 / 10000) (i + 1) 3 ≤
      (3922 / 10000 : ℝ) * ((q0 : ℝ) / 100000000) := by
    rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
    exact mul_le_mul_of_nonneg_left (real_pow_le_powUpperInt (by decide) _ hu3_nn hu3_le 2) hδ0
  have ha4_le : alpha bazziCorrelated01115 (3922 / 10000) (i + 1) 4 ≤
      (3922 / 10000 : ℝ) * ((q1 : ℝ) / 100000000) := by
    rw [alpha_succ, show (4 - 1 : ℕ) = 3 by decide]
    exact mul_le_mul_of_nonneg_left (real_pow_le_powUpperInt (by decide) _ hu4_nn hu4_le 3) hδ0
  rw [bzCorStep_def] at h1 h2
  dsimp only at h1 h2
  refine ⟨i + 1, ?_, ?_, by omega, by omega⟩
  · have hv7 : vBar bazziCorrelated01115 (3922 / 10000) (i + 1) 7 ≤
        (3922 : ℝ) / 10000 * (((1561 * q1 : ℕ) : ℝ) / ((1561 : ℝ) * 100000000)) := by
      rw [vBar_apply, bazziCor_varDegs, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
        (bazziCor_condVar 3 7).1 rfl rfl, (bazziCor_condVar 4 7).2.2.1 rfl rfl]
      push_cast
      nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h1 rfl hv7
  · have hv8 : vBar bazziCorrelated01115 (3922 / 10000) (i + 1) 8 ≤
        (3922 : ℝ) / 10000 * (((669 * q0 + 3770 * q1 : ℕ) : ℝ) / ((4439 : ℝ) * 100000000)) := by
      rw [vBar_apply, bazziCor_varDegs, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
        (bazziCor_condVar 3 8).2.1 rfl rfl, (bazziCor_condVar 4 8).2.2.2 rfl rfl]
      push_cast
      nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h2 rfl hv8

/-- Lower bound `3922 / 10000 ≤ threshold bazziCorrelated01115` (Section IV-B / Appendix D.3). -/
theorem le_threshold_bazziCorrelated01115 :
    3922 / 10000 ≤ threshold bazziCorrelated01115 := by
  have hδ0 : (0 : ℝ) ≤ 3922 / 10000 := by norm_num
  have hδ1 : (3922 / 10000 : ℝ) ≤ 1 := by norm_num
  have h0 : ∃ i : ℕ, vBar bazziCorrelated01115 (3922 / 10000) i 7 ≤ (39220 : ℝ) / 100000 ∧
      vBar bazziCorrelated01115 (3922 / 10000) i 8 ≤ (39220 : ℝ) / 100000 ∧
      39220 ≤ 100000 ∧ 39220 ≤ 100000 := by
    refine ⟨0, ?_, ?_, by decide, by decide⟩
    · rw [vBar_apply, bazziCor_varDegs, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
        alpha_zero, alpha_zero, (bazziCor_condVar 3 7).1 rfl rfl,
        (bazziCor_condVar 4 7).2.2.1 rfl rfl]
      norm_num
    · rw [vBar_apply, bazziCor_varDegs, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
        alpha_zero, alpha_zero, (bazziCor_condVar 3 8).2.1 rfl rfl,
        (bazziCor_condVar 4 8).2.2.2 rfl rfl]
      norm_num
  obtain ⟨i₀, hi7, hi8, -, -⟩ := bzCorStep_chain
    (fun u v ↦ ∃ i : ℕ, vBar bazziCorrelated01115 (3922 / 10000) i 7 ≤ (u : ℝ) / 100000 ∧
      vBar bazziCorrelated01115 (3922 / 10000) i 8 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000)
    bazziCor_step_sound h0
  let f : ℕ → ℝ := fun k ↦ vBar bazziCorrelated01115 (3922 / 10000) (i₀ + k) 7
  let g : ℕ → ℝ := fun k ↦ vBar bazziCorrelated01115 (3922 / 10000) (i₀ + k) 8
  have htail := linear_tail_bound (w₀ := 1) (w₁ := 1) (by norm_num) (by norm_num) (c := 1 / 2)
    (by norm_num) (by norm_num) (W₀ := 1 / 100) (by norm_num)
    (fun k ↦ vBar_nonneg bazziCorrelated01115 hδ0 hδ1 (i₀ + k) 7)
    (fun k ↦ vBar_nonneg bazziCorrelated01115 hδ0 hδ1 (i₀ + k) 8)
    (by dsimp [f, g]; linarith) (fun j hj ↦ by
      have hj' : f j + g j ≤ 1 / 100 := by dsimp [f, g] at hj ⊢; linarith
      have hj7_nn : 0 ≤ f j := vBar_nonneg bazziCorrelated01115 hδ0 hδ1 (i₀ + j) 7
      have hj8_nn : 0 ≤ g j := vBar_nonneg bazziCorrelated01115 hδ0 hδ1 (i₀ + j) 8
      have hβ7 : beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 7 ≤ 6 * f j := by
        simpa [f] using beta_succ_le_deg_mul_vBar bazziCorrelated01115 hδ0 hδ1 (i₀ + j) (y := 7)
      have hβ8 : beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 8 ≤ 7 * g j := by
        simpa [g] using beta_succ_le_deg_mul_vBar bazziCorrelated01115 hδ0 hδ1 (i₀ + j) (y := 8)
      have hu3_nn : 0 ≤ ∑ y ∈ bazziCorrelated01115.checkDegs,
          beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
            bazziCorrelated01115.condCheckGivenVar 3 y :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 _ y)
          (bazziCorrelated01115.condCheckGivenVar_nonneg 3 y)
      have hu3_le : ∑ y ∈ bazziCorrelated01115.checkDegs,
          beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
            bazziCorrelated01115.condCheckGivenVar 3 y ≤ 7 * (f j + g j) := by
        rw [bazziCor_checkDegs, Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
          (bazziCor_condCheck 3 7).1 rfl rfl, (bazziCor_condCheck 3 8).2.1 rfl rfl]
        linarith
      have hu4_nn : 0 ≤ ∑ y ∈ bazziCorrelated01115.checkDegs,
          beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
            bazziCorrelated01115.condCheckGivenVar 4 y :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 _ y)
          (bazziCorrelated01115.condCheckGivenVar_nonneg 4 y)
      have hu4_le : ∑ y ∈ bazziCorrelated01115.checkDegs,
          beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
            bazziCorrelated01115.condCheckGivenVar 4 y ≤ 7 * (f j + g j) := by
        rw [bazziCor_checkDegs, Finset.sum_pair (by decide : (7 : ℕ) ≠ 8),
          (bazziCor_condCheck 4 7).2.2.1 rfl rfl, (bazziCor_condCheck 4 8).2.2.2 rfl rfl]
        linarith
      have ha3 : alpha bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 3 ≤
          (1 / 4 : ℝ) * (f j + g j) := by
        rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
        have hS0 : 0 ≤ f j + g j := add_nonneg hj7_nn hj8_nn
        have hsq : (7 * (f j + g j)) ^ 2 ≤ (7 / 100 : ℝ) * (7 * (f j + g j)) := by
          nlinarith [pow_two (7 * (f j + g j))]
        have h1 : (∑ y ∈ bazziCorrelated01115.checkDegs,
            beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
              bazziCorrelated01115.condCheckGivenVar 3 y) ^ 2 ≤
            (49 / 100 : ℝ) * (f j + g j) :=
          (pow_le_pow_left₀ hu3_nn hu3_le 2).trans (by nlinarith)
        nlinarith
      have ha4 : alpha bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 4 ≤
          (1 / 4 : ℝ) * (f j + g j) := by
        rw [alpha_succ, show (4 - 1 : ℕ) = 3 by decide]
        have hS0 : 0 ≤ f j + g j := add_nonneg hj7_nn hj8_nn
        have h1 : (∑ y ∈ bazziCorrelated01115.checkDegs,
            beta bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) y *
              bazziCorrelated01115.condCheckGivenVar 4 y) ^ 3 ≤
            (49 / 100 : ℝ) * (f j + g j) := by
          have hp := pow_le_pow_left₀ hu4_nn hu4_le 3
          have hu4_1 : (7 * (f j + g j)) ^ 3 ≤ (7 * (f j + g j)) ^ 2 := by nlinarith
          nlinarith [pow_two (7 * (f j + g j))]
        nlinarith
      have hv7' : f (j + 1) ≤ (1 / 4 : ℝ) * (f j + g j) := by
        dsimp only [f]
        rw [← Nat.add_assoc, vBar_apply, bazziCor_varDegs,
          Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
          (bazziCor_condVar 3 7).1 rfl rfl, (bazziCor_condVar 4 7).2.2.1 rfl rfl]
        dsimp only [f, g] at ha3 ha4 ⊢
        linarith
      have hv8' : g (j + 1) ≤ (1 / 4 : ℝ) * (f j + g j) := by
        dsimp only [g]
        rw [← Nat.add_assoc, vBar_apply, bazziCor_varDegs,
          Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
          (bazziCor_condVar 3 8).2.1 rfl rfl, (bazziCor_condVar 4 8).2.2.2 rfl rfl]
        have ha3_nn : 0 ≤ alpha bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 3 :=
          alpha_nonneg _ hδ0 hδ1 _ 3
        have ha4_nn : 0 ≤ alpha bazziCorrelated01115 (3922 / 10000) (i₀ + j + 1) 4 :=
          alpha_nonneg _ hδ0 hδ1 _ 4
        dsimp only [f, g] at ha3 ha4 ⊢
        linarith
      dsimp only [f, g] at hv7' hv8' ⊢
      linarith)
  refine le_threshold_of_tendsto_alpha_zero bazziCorrelated01115 hδ0 hδ1 ?_
  refine tendsto_alpha_zero_of_vBar_tendsto bazziCorrelated01115 ?_ hδ0 hδ1 fun y hy ↦ ?_
  · rw [BivariateEdgeEnsemble.le_minVarDeg_iff, bazziCor_varDegs]; decide
  · rw [bazziCor_checkDegs] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.1)
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.2)

/-- Strict decoding-threshold improvement on the Bazzi et al. (2004) Example 9 benchmark
($a = 0.1115$): `threshold bazziIndependent01115 < threshold bazziCorrelated01115`. -/
theorem threshold_bazziIndependent01115_lt_correlated :
    threshold bazziIndependent01115 < threshold bazziCorrelated01115 :=
  (threshold_bazziIndependent01115_le.trans_lt
    (by norm_num : (392 / 1000 : ℝ) < 3922 / 10000)).trans_le le_threshold_bazziCorrelated01115

/-! ### 3. Richardson–Urbanke (2008) Example 3.63 Benchmark -/

private lemma sum_ru_varDegs (f : ℕ → ℝ) :
    ∑ x ∈ ({2, 3, 11, 20} : Finset ℕ), f x = f 2 + f 3 + f 11 + f 20 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

/-- Upper bound `threshold richardsonUrbankeIndependent ≤ 475 / 1000`
(Section IV-B / Appendix D.2). -/
theorem threshold_richardsonUrbankeIndependent_le :
    threshold richardsonUrbankeIndependent ≤ 475 / 1000 := by
  have hvm : ∀ x ∈ richardsonUrbankeIndependent.varDegs,
      0 < richardsonUrbankeIndependent.varEdgeMarginal x := fun x hx ↦ by
    rw [richardsonUrbankeIndependent_varDegs] at hx
    rw [richardsonUrbankeIndependent_varEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hcm : ∀ y ∈ richardsonUrbankeIndependent.checkDegs,
      0 < richardsonUrbankeIndependent.checkEdgeMarginal y := fun y hy ↦ by
    rw [richardsonUrbankeIndependent_checkDegs] at hy
    rw [richardsonUrbankeIndependent_checkEdgeMarginal]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> norm_num
  refine threshold_le_of_indep_inv richardsonUrbankeIndependent (δ := 475 / 1000)
    (v₀ := 179 / 500) (u₀ := 963 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    richardsonUrbankeIndependent_jointProb_eq_mul hvm hcm ?_ ?_
  · rw [richardsonUrbankeIndependent_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9)]
    simp only [richardsonUrbankeIndependent_checkEdgeMarginal]; norm_num
  · rw [richardsonUrbankeIndependent_varDegs, sum_ru_varDegs]
    simp only [richardsonUrbankeIndependent_varEdgeMarginal]; norm_num

private lemma ruCor_varDegs : richardsonUrbankeCorrelated.varDegs = {2, 3, 11, 20} := by
  simp [richardsonUrbankeCorrelated_def]

private lemma ruCor_checkDegs : richardsonUrbankeCorrelated.checkDegs = {8, 9} := by
  simp [richardsonUrbankeCorrelated_def]

private lemma ruCor_condCheck (x y : ℕ) :
    (x = 2 → y = 8 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 0) ∧
    (x = 2 → y = 9 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 1) ∧
    (x = 3 → y = 8 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 27400 / 48666) ∧
    (x = 3 → y = 9 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 21266 / 48666) ∧
    (x = 11 → y = 8 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 700 / 1039) ∧
    (x = 11 → y = 9 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 339 / 1039) ∧
    (x = 20 → y = 8 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 21900 / 39669) ∧
    (x = 20 → y = 9 → richardsonUrbankeCorrelated.condCheckGivenVar x y = 17769 / 39669) := by
  have hinv := richardsonUrbanke_preserves_invariants
  have hv2 : richardsonUrbankeCorrelated.varEdgeMarginal 2 = 10626 / 100000 := by
    rw [hinv.1, richardsonUrbankeIndependent_varEdgeMarginal]; norm_num
  have hv3 : richardsonUrbankeCorrelated.varEdgeMarginal 3 = 48666 / 100000 := by
    rw [hinv.1, richardsonUrbankeIndependent_varEdgeMarginal]; norm_num
  have hv11 : richardsonUrbankeCorrelated.varEdgeMarginal 11 = 1039 / 100000 := by
    rw [hinv.1, richardsonUrbankeIndependent_varEdgeMarginal]; norm_num
  have hv20 : richardsonUrbankeCorrelated.varEdgeMarginal 20 = 39669 / 100000 := by
    rw [hinv.1, richardsonUrbankeIndependent_varEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_,
    fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, richardsonUrbankeCorrelated_jointProb,
      fourByTwoJointProb_apply]
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv2]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv3]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hv3]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv11]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv11]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hv20]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hv20]; norm_num

private lemma ruCor_condVar (x y : ℕ) :
    (x = 2 → y = 8 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 0) ∧
    (x = 2 → y = 9 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 10626 / 50000) ∧
    (x = 3 → y = 8 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 27400 / 50000) ∧
    (x = 3 → y = 9 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 21266 / 50000) ∧
    (x = 11 → y = 8 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 700 / 50000) ∧
    (x = 11 → y = 9 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 339 / 50000) ∧
    (x = 20 → y = 8 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 21900 / 50000) ∧
    (x = 20 → y = 9 → richardsonUrbankeCorrelated.condVarGivenCheck x y = 17769 / 50000) := by
  have hinv := richardsonUrbanke_preserves_invariants
  have hc8 : richardsonUrbankeCorrelated.checkEdgeMarginal 8 = 1 / 2 := by
    rw [hinv.2.1, richardsonUrbankeIndependent_checkEdgeMarginal]; norm_num
  have hc9 : richardsonUrbankeCorrelated.checkEdgeMarginal 9 = 1 / 2 := by
    rw [hinv.2.1, richardsonUrbankeIndependent_checkEdgeMarginal]; norm_num
  refine ⟨fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_,
    fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_, fun hx hy ↦ ?_⟩ <;>
    subst hx <;> subst hy <;>
    rw [BivariateEdgeEnsemble.condVarGivenCheck_apply, richardsonUrbankeCorrelated_jointProb,
      fourByTwoJointProb_apply]
  · simp
  · rw [ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc8]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]
    norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left ⟨rfl, rfl⟩, hc8]; norm_num
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left ⟨rfl, rfl⟩, hc9]; norm_num

private lemma ruCor_step_sound (u v da db : ℕ)
    (h1 : (ruCorStep u v).1 ≤ u - da) (h2 : (ruCorStep u v).2 ≤ v - db)
    (_ : da ≤ u) (_ : db ≤ v)
    (hP : ∃ i : ℕ, vBar richardsonUrbankeCorrelated (478 / 1000) i 8 ≤ (u : ℝ) / 100000 ∧
      vBar richardsonUrbankeCorrelated (478 / 1000) i 9 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000) :
    ∃ i : ℕ, vBar richardsonUrbankeCorrelated (478 / 1000) i 8 ≤ ((u - da : ℕ) : ℝ) / 100000 ∧
      vBar richardsonUrbankeCorrelated (478 / 1000) i 9 ≤ ((v - db : ℕ) : ℝ) / 100000 ∧
      u - da ≤ 100000 ∧ v - db ≤ 100000 := by
  obtain ⟨i, hi8, hi9, hu10, hv10⟩ := hP
  have hδ0 : (0 : ℝ) ≤ 478 / 1000 := by norm_num
  have hδ1 : (478 / 1000 : ℝ) ≤ 1 := by norm_num
  have hβ8_le : beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) 8 ≤
      ((100000000 - powLowerInt ((100000 - u) * 1000) 7 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 7 hi8 hu10
  have hβ9_le : beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) 9 ≤
      ((100000000 - powLowerInt ((100000 - v) * 1000) 8 100000000 : ℕ) : ℝ) / 100000000 := by
    rw [beta_succ_eq_vBar]; exact one_sub_powLower_bound 8 hi9 hv10
  set B8 := 100000000 - powLowerInt ((100000 - u) * 1000) 7 100000000
  set B9 := 100000000 - powLowerInt ((100000 - v) * 1000) 8 100000000
  set u1 := ceilDiv (27400 * B8 + 21266 * B9) 48666
  set u2 := ceilDiv (700 * B8 + 339 * B9) 1039
  set u3 := ceilDiv (21900 * B8 + 17769 * B9) 39669
  set q1 := powUpperInt u1 2 100000000
  set q2 := powUpperInt u2 10 100000000
  set q3 := powUpperInt u3 19 100000000
  have hu_nn : ∀ x : ℕ, 0 ≤ ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
      beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) y *
        richardsonUrbankeCorrelated.condCheckGivenVar x y := fun x ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 (i + 1) y)
      (richardsonUrbankeCorrelated.condCheckGivenVar_nonneg x y)
  have hu2_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
      beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) y *
        richardsonUrbankeCorrelated.condCheckGivenVar 2 y ≤ (B9 : ℝ) / 100000000 := by
    rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ruCor_condCheck 2 8).1 rfl rfl, (ruCor_condCheck 2 9).2.1 rfl rfl]
    linarith
  have hu3_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
      beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) y *
        richardsonUrbankeCorrelated.condCheckGivenVar 3 y ≤ (u1 : ℝ) / 100000000 := by
    rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ruCor_condCheck 3 8).2.2.1 rfl rfl, (ruCor_condCheck 3 9).2.2.2.1 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have hu11_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
      beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) y *
        richardsonUrbankeCorrelated.condCheckGivenVar 11 y ≤ (u2 : ℝ) / 100000000 := by
    rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ruCor_condCheck 11 8).2.2.2.2.1 rfl rfl, (ruCor_condCheck 11 9).2.2.2.2.2.1 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have hu20_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
      beta richardsonUrbankeCorrelated (478 / 1000) (i + 1) y *
        richardsonUrbankeCorrelated.condCheckGivenVar 20 y ≤ (u3 : ℝ) / 100000000 := by
    rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
      (ruCor_condCheck 20 8).2.2.2.2.2.2.1 rfl rfl,
      (ruCor_condCheck 20 9).2.2.2.2.2.2.2 rfl rfl]
    exact linear_conv_ceilDiv (by decide) (by push_cast; nlinarith)
  have ha2_le : alpha richardsonUrbankeCorrelated (478 / 1000) (i + 1) 2 ≤
      (478 / 1000 : ℝ) * ((B9 : ℝ) / 100000000) := by
    rw [alpha_succ, show (2 - 1 : ℕ) = 1 by decide, pow_one]
    exact mul_le_mul_of_nonneg_left hu2_le hδ0
  have ha3_le : alpha richardsonUrbankeCorrelated (478 / 1000) (i + 1) 3 ≤
      (478 / 1000 : ℝ) * ((q1 : ℝ) / 100000000) := by
    rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
    exact mul_le_mul_of_nonneg_left (real_pow_le_powUpperInt (by decide) _ (hu_nn 3) hu3_le 2) hδ0
  have ha11_le : alpha richardsonUrbankeCorrelated (478 / 1000) (i + 1) 11 ≤
      (478 / 1000 : ℝ) * ((q2 : ℝ) / 100000000) := by
    rw [alpha_succ, show (11 - 1 : ℕ) = 10 by decide]
    exact mul_le_mul_of_nonneg_left
      (real_pow_le_powUpperInt (by decide) _ (hu_nn 11) hu11_le 10) hδ0
  have ha20_le : alpha richardsonUrbankeCorrelated (478 / 1000) (i + 1) 20 ≤
      (478 / 1000 : ℝ) * ((q3 : ℝ) / 100000000) := by
    rw [alpha_succ, show (20 - 1 : ℕ) = 19 by decide]
    exact mul_le_mul_of_nonneg_left
      (real_pow_le_powUpperInt (by decide) _ (hu_nn 20) hu20_le 19) hδ0
  rw [ruCorStep_def] at h1 h2
  dsimp only at h1 h2
  refine ⟨i + 1, ?_, ?_, by omega, by omega⟩
  · have hv8 : vBar richardsonUrbankeCorrelated (478 / 1000) (i + 1) 8 ≤
        (478 : ℝ) / 1000 * (((27400 * q1 + 700 * q2 + 21900 * q3 : ℕ) : ℝ) /
          ((50000 : ℝ) * 100000000)) := by
      rw [vBar_apply, ruCor_varDegs, sum_ru_varDegs, (ruCor_condVar 2 8).1 rfl rfl,
        (ruCor_condVar 3 8).2.2.1 rfl rfl, (ruCor_condVar 11 8).2.2.2.2.1 rfl rfl,
        (ruCor_condVar 20 8).2.2.2.2.2.2.1 rfl rfl]
      push_cast; nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h1 rfl hv8
  · have hv9 : vBar richardsonUrbankeCorrelated (478 / 1000) (i + 1) 9 ≤
        (478 : ℝ) / 1000 * (((10626 * B9 + 21266 * q1 + 339 * q2 + 17769 * q3 : ℕ) : ℝ) /
          ((50000 : ℝ) * 100000000)) := by
      rw [vBar_apply, ruCor_varDegs, sum_ru_varDegs, (ruCor_condVar 2 9).2.1 rfl rfl,
        (ruCor_condVar 3 9).2.2.2.1 rfl rfl, (ruCor_condVar 11 9).2.2.2.2.2.1 rfl rfl,
        (ruCor_condVar 20 9).2.2.2.2.2.2.2 rfl rfl]
      push_cast; nlinarith
    exact vBar_ceil_step_le (by decide) (by decide) (by decide) h2 rfl hv9

/-- Lower bound `478 / 1000 ≤ threshold richardsonUrbankeCorrelated`
(Section IV-B / Appendix D.2). -/
theorem le_threshold_richardsonUrbankeCorrelated :
    478 / 1000 ≤ threshold richardsonUrbankeCorrelated := by
  have hδ0 : (0 : ℝ) ≤ 478 / 1000 := by norm_num
  have hδ1 : (478 / 1000 : ℝ) ≤ 1 := by norm_num
  have h0 : ∃ i : ℕ, vBar richardsonUrbankeCorrelated (478 / 1000) i 8 ≤ (47800 : ℝ) / 100000 ∧
      vBar richardsonUrbankeCorrelated (478 / 1000) i 9 ≤ (47800 : ℝ) / 100000 ∧
      47800 ≤ 100000 ∧ 47800 ≤ 100000 := by
    refine ⟨0, ?_, ?_, by decide, by decide⟩
    · rw [vBar_zero richardsonUrbankeCorrelated _ (by
        rw [richardsonUrbanke_preserves_invariants.2.1,
          richardsonUrbankeIndependent_checkEdgeMarginal]
        norm_num)]
      norm_num
    · rw [vBar_zero richardsonUrbankeCorrelated _ (by
        rw [richardsonUrbanke_preserves_invariants.2.1,
          richardsonUrbankeIndependent_checkEdgeMarginal]
        norm_num)]
      norm_num
  obtain ⟨i₀, hi8, hi9, -, -⟩ := ruCorStep_chain
    (fun u v ↦ ∃ i : ℕ, vBar richardsonUrbankeCorrelated (478 / 1000) i 8 ≤ (u : ℝ) / 100000 ∧
      vBar richardsonUrbankeCorrelated (478 / 1000) i 9 ≤ (v : ℝ) / 100000 ∧
      u ≤ 100000 ∧ v ≤ 100000)
    ruCor_step_sound h0
  let f : ℕ → ℝ := fun k ↦ vBar richardsonUrbankeCorrelated (478 / 1000) (i₀ + k) 8
  let g : ℕ → ℝ := fun k ↦ vBar richardsonUrbankeCorrelated (478 / 1000) (i₀ + k) 9
  have htail := linear_tail_bound (w₀ := 1) (w₁ := 1) (by norm_num) (by norm_num) (c := 97 / 100)
    (by norm_num) (by norm_num) (W₀ := 1 / 200) (by norm_num)
    (fun k ↦ vBar_nonneg richardsonUrbankeCorrelated hδ0 hδ1 (i₀ + k) 8)
    (fun k ↦ vBar_nonneg richardsonUrbankeCorrelated hδ0 hδ1 (i₀ + k) 9)
    (by dsimp [f, g]; linarith) (fun j hj ↦ by
      have hj' : f j + g j ≤ 1 / 200 := by dsimp [f, g] at hj ⊢; linarith
      have hj8_nn : 0 ≤ f j := vBar_nonneg richardsonUrbankeCorrelated hδ0 hδ1 (i₀ + j) 8
      have hj9_nn : 0 ≤ g j := vBar_nonneg richardsonUrbankeCorrelated hδ0 hδ1 (i₀ + j) 9
      have hβ8 : beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 8 ≤ 7 * f j := by
        simpa [f] using beta_succ_le_deg_mul_vBar richardsonUrbankeCorrelated hδ0 hδ1
          (i₀ + j) (y := 8)
      have hβ9 : beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 9 ≤ 8 * g j := by
        simpa [g] using beta_succ_le_deg_mul_vBar richardsonUrbankeCorrelated hδ0 hδ1
          (i₀ + j) (y := 9)
      have hu_nn : ∀ x : ℕ, 0 ≤ ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
          beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) y *
            richardsonUrbankeCorrelated.condCheckGivenVar x y := fun x ↦
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (beta_nonneg _ hδ0 hδ1 _ y)
          (richardsonUrbankeCorrelated.condCheckGivenVar_nonneg x y)
      have hu2_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
          beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) y *
            richardsonUrbankeCorrelated.condCheckGivenVar 2 y ≤ 8 * (f j + g j) := by
        rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ruCor_condCheck 2 8).1 rfl rfl, (ruCor_condCheck 2 9).2.1 rfl rfl]
        linarith
      have hu3_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
          beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) y *
            richardsonUrbankeCorrelated.condCheckGivenVar 3 y ≤ 8 * (f j + g j) := by
        rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ruCor_condCheck 3 8).2.2.1 rfl rfl, (ruCor_condCheck 3 9).2.2.2.1 rfl rfl]
        linarith
      have hu11_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
          beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) y *
            richardsonUrbankeCorrelated.condCheckGivenVar 11 y ≤ 8 * (f j + g j) := by
        rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ruCor_condCheck 11 8).2.2.2.2.1 rfl rfl,
          (ruCor_condCheck 11 9).2.2.2.2.2.1 rfl rfl]
        linarith
      have hu20_le : ∑ y ∈ richardsonUrbankeCorrelated.checkDegs,
          beta richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) y *
            richardsonUrbankeCorrelated.condCheckGivenVar 20 y ≤ 8 * (f j + g j) := by
        rw [ruCor_checkDegs, Finset.sum_pair (by decide : (8 : ℕ) ≠ 9),
          (ruCor_condCheck 20 8).2.2.2.2.2.2.1 rfl rfl,
          (ruCor_condCheck 20 9).2.2.2.2.2.2.2 rfl rfl]
        linarith
      have h8W1 : 8 * (f j + g j) ≤ 1 / 25 := by linarith
      have ha2 : alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 2 ≤
          (478 / 125 : ℝ) * f j + (478 / 125 : ℝ) * g j := by
        rw [alpha_succ, show (2 - 1 : ℕ) = 1 by decide, pow_one]
        nlinarith [mul_le_mul_of_nonneg_left hu2_le hδ0]
      have ha3 : alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 3 ≤
          (478 / 3125 : ℝ) * f j + (478 / 3125 : ℝ) * g j := by
        rw [alpha_succ, show (3 - 1 : ℕ) = 2 by decide]
        have hp := pow_le_pow_left₀ (hu_nn 3) hu3_le 2
        nlinarith [pow_two (8 * (f j + g j))]
      have ha11 : alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 11 ≤
          (478 / 78125 : ℝ) * f j + (478 / 78125 : ℝ) * g j := by
        rw [alpha_succ, show (11 - 1 : ℕ) = 10 by decide]
        have h10 : (8 * (f j + g j)) ^ 10 ≤ (8 * (f j + g j)) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by decide)
        have hp := (pow_le_pow_left₀ (hu_nn 11) hu11_le 10).trans h10
        nlinarith [pow_two (8 * (f j + g j)), pow_three (8 * (f j + g j))]
      have ha20 : alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 20 ≤
          (478 / 78125 : ℝ) * f j + (478 / 78125 : ℝ) * g j := by
        rw [alpha_succ, show (20 - 1 : ℕ) = 19 by decide]
        have h19 : (8 * (f j + g j)) ^ 19 ≤ (8 * (f j + g j)) ^ 3 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by decide)
        have hp := (pow_le_pow_left₀ (hu_nn 20) hu20_le 19).trans h19
        nlinarith [pow_two (8 * (f j + g j)), pow_three (8 * (f j + g j))]
      have hv8' : f (j + 1) = ∑ x ∈ ({2, 3, 11, 20} : Finset ℕ),
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) x *
            richardsonUrbankeCorrelated.condVarGivenCheck x 8 := by
        dsimp only [f]; rw [← Nat.add_assoc, vBar_apply, ruCor_varDegs]
      have hv9' : g (j + 1) = ∑ x ∈ ({2, 3, 11, 20} : Finset ℕ),
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) x *
            richardsonUrbankeCorrelated.condVarGivenCheck x 9 := by
        dsimp only [g]; rw [← Nat.add_assoc, vBar_apply, ruCor_varDegs]
      rw [sum_ru_varDegs, (ruCor_condVar 2 8).1 rfl rfl, (ruCor_condVar 3 8).2.2.1 rfl rfl,
        (ruCor_condVar 11 8).2.2.2.2.1 rfl rfl,
        (ruCor_condVar 20 8).2.2.2.2.2.2.1 rfl rfl] at hv8'
      rw [sum_ru_varDegs, (ruCor_condVar 2 9).2.1 rfl rfl, (ruCor_condVar 3 9).2.2.2.1 rfl rfl,
        (ruCor_condVar 11 9).2.2.2.2.2.1 rfl rfl,
        (ruCor_condVar 20 9).2.2.2.2.2.2.2 rfl rfl] at hv9'
      have hv_sum : f (j + 1) + g (j + 1) =
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 2 * (10626 / 50000) +
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 3 * (48666 / 50000) +
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 11 * (1039 / 50000) +
          alpha richardsonUrbankeCorrelated (478 / 1000) (i₀ + j + 1) 20 * (39669 / 50000) := by
        rw [hv8', hv9']; ring
      have h1 := mul_le_mul_of_nonneg_right ha2 (by norm_num : (0 : ℝ) ≤ 10626 / 50000)
      have h2 := mul_le_mul_of_nonneg_right ha3 (by norm_num : (0 : ℝ) ≤ 48666 / 50000)
      have h3 := mul_le_mul_of_nonneg_right ha11 (by norm_num : (0 : ℝ) ≤ 1039 / 50000)
      have h4 := mul_le_mul_of_nonneg_right ha20 (by norm_num : (0 : ℝ) ≤ 39669 / 50000)
      have hfg : f (j + 1) + g (j + 1) ≤ 97 / 100 * (f j + g j) := by
        calc f (j + 1) + g (j + 1)
            ≤ (478 / 125 * f j + 478 / 125 * g j) * (10626 / 50000) +
              (478 / 3125 * f j + 478 / 3125 * g j) * (48666 / 50000) +
              (478 / 78125 * f j + 478 / 78125 * g j) * (1039 / 50000) +
              (478 / 78125 * f j + 478 / 78125 * g j) * (39669 / 50000) := by
                linarith only [hv_sum, h1, h2, h3, h4]
          _ ≤ 97 / 100 * (f j + g j) := by ring_nf; linarith only [hj8_nn, hj9_nn]
      dsimp only [f, g] at hfg ⊢
      linarith only [hfg])
  refine le_threshold_of_tendsto_alpha_zero richardsonUrbankeCorrelated hδ0 hδ1 ?_
  refine tendsto_alpha_zero_of_vBar_tendsto richardsonUrbankeCorrelated ?_ hδ0 hδ1 fun y hy ↦ ?_
  · rw [BivariateEdgeEnsemble.le_minVarDeg_iff, ruCor_varDegs]; decide
  · rw [ruCor_checkDegs] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.1)
    · simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat i₀).mp
        (by simpa [Nat.add_comm] using htail.2)

/-- Strict decoding-threshold improvement on the Richardson–Urbanke (2008) Example 3.63 benchmark:
`threshold richardsonUrbankeIndependent < threshold richardsonUrbankeCorrelated`. -/
theorem threshold_richardsonUrbankeIndependent_lt_correlated :
    threshold richardsonUrbankeIndependent < threshold richardsonUrbankeCorrelated :=
  (threshold_richardsonUrbankeIndependent_le.trans_lt
    (by norm_num : (475 / 1000 : ℝ) < 478 / 1000)).trans_le
    le_threshold_richardsonUrbankeCorrelated

end Papers.arxiv_2211_07085

end
