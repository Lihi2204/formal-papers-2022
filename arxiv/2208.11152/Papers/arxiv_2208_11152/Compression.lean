module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.CompressionAnalysis
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol Compression Lemma (`compression.tex:16-55, 530-590`)

This module finishes the proof of Lemma `lem_compression` (`compression.tex:16-55`) and its
`maxSuccessProb` corollary `lem_compression_maxSuccessProb` by combining `compTau_hasRoundCost`,
`compTau_sucProb_ge`, `lem_small_prob`, `lem_small_prob_2`, `part1Dist_agree_le`,
`part1Dist_agree_ge`, `part2AcceptProb_in_window`, `part2AcceptProb_outside_window`, and
`approx_ideal_tau_ge`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section CompressionMain

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)] [∀ i, Nonempty (Msg i)]

omit [∀ i, Nonempty (Msg i)] in
/-- Reindex a predicate sum of `probEqOn` over triples `(x, y, m)` into an ambient `evProb`. -/
private theorem sum_ite_probEqOn_triple (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (P : X → Y → Transcript r Msg → Prop) [∀ x y m, Decidable (P x y m)] :
    (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      if P x y m then
        probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)
      else 0) =
      evProb v.law ({ω | P (v.xOf ω) (v.yOf ω) (v.mOf ω)} ∩ W) := by
  classical
  rw [evProb_eq_sum]
  simp_rw [probEqOn_eq_sum]
  trans ∑ ω : Ω, ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      if P x y m then
        if ω ∈ W ∧ (v.xOf ω, v.yOf ω, v.mOf ω) = (x, y, m) then (v.law ω).toReal else 0
      else 0
  · symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (v.xOf ω)]
    · rw [Finset.sum_eq_single (v.yOf ω)]
      · rw [Finset.sum_eq_single (v.mOf ω)]
        · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_true]
          by_cases h1 : P (v.xOf ω) (v.yOf ω) (v.mOf ω) <;>
            by_cases h2 : ω ∈ W <;> simp [h1, h2]
        · intro m _ hm; split_ifs with h1 h2
          · exact absurd (Prod.mk.inj (Prod.mk.inj h2.2).2).2 hm.symm
          · rfl
          · rfl
        · simp
      · intro y _ hy; exact Finset.sum_eq_zero fun m _ => by
          split_ifs with h1 h2
          · exact absurd (Prod.mk.inj (Prod.mk.inj h2.2).2).1 hy.symm
          · rfl
          · rfl
      · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => by
        split_ifs with h1 h2
        · exact absurd (Prod.mk.inj h2.2).1 hx.symm
        · rfl
        · rfl
    · simp

/-- Lemma `lem_compression` (`compression.tex:16-55`): for every `r ≥ 2`, protocol view `v` with
boolean last message `eLast : Msg (Fin.last r) ≃ Bool`, event `W` of positive probability such
that `(v | W)` has the rectangle property with respect to `μ`, and accuracy parameters
`δ₁, δ₂ ∈ (0, 1/2)`, there exists a standard `r`-round protocol `τ` with per-round
communication bounded by `compBudget` and success probability at least
`1/2 + (δ₁ / (32 * max 3 (thetaCostView v μ W))) * (weightedAdvOn - 3 * δ₁) - r * δ₂`. -/
theorem lem_compression (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (μ : PMF (X × Y))
    (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) :
    ∃ τ : StandardProtocol X Y r μ,
      τ.HasRoundCost
        (compBudget (chiSqCostAView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂)
        (compBudget (chiSqCostBView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂) ∧
      1 / 2 + (δ₁ / (32 * max 3 (thetaCostView v μ W))) *
        (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) - (r : ℝ) * δ₂ ≤
        τ.sucProb f := by
  classical
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hCA_nn :
      0 ≤ compBudget (chiSqCostAView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂ :=
    compBudget_nonneg hrR hδ₁0 hδ₁1 hδ₂0 hδ₂1
  have hCB_nn :
      0 ≤ compBudget (chiSqCostBView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂ :=
    compBudget_nonneg hrR hδ₁0 hδ₁1 hδ₂0 hδ₂1
  -- Trivial regime: `weightedAdvOn ≤ 3 * δ₁` is beaten by a constant 0-bit protocol.
  by_cases htriv : weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
      (fun z => (v.xOf z, v.mOf z)) W ≤ 3 * δ₁
  · have hsum_const : (DetRoundProtocol.const (X := X) (Y := Y) (r := r) false).sucProb μ f +
        (DetRoundProtocol.const (X := X) (Y := Y) (r := r) true).sucProb μ f = 1 := by
      rw [DetRoundProtocol.sucProb_eq_evProb, DetRoundProtocol.sucProb_eq_evProb,
        evProb_eq_sum, evProb_eq_sum, ← Finset.sum_add_distrib,
        ← Cslib.Probability.PMF.sum_toReal μ]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Set.mem_ofPred_eq, DetRoundProtocol.run_const]
      cases f p.1 p.2 <;> simp
    have hconst_cost : ∀ b : Bool,
        (StandardProtocol.ofDet
            (DetRoundProtocol.const (X := X) (Y := Y) (r := r) b) μ).HasRoundCost
          (compBudget (chiSqCostAView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂)
          (compBudget (chiSqCostBView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂) :=
      fun b => StandardProtocol.hasRoundCost_ofDet
        (DetRoundProtocol.const_hasRoundCost hCA_nn hCB_nn b)
    have htarget_le_half : 1 / 2 + (δ₁ / (32 * max 3 (thetaCostView v μ W))) *
        (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) - (r : ℝ) * δ₂ ≤ 1 / 2 := by
      have hfac_nn : 0 ≤ δ₁ / (32 * max 3 (thetaCostView v μ W)) :=
        div_nonneg hδ₁0.le (mul_nonneg (by norm_num) (le_trans (by norm_num) (le_max_left 3 _)))
      have hprod_le : (δ₁ / (32 * max 3 (thetaCostView v μ W))) *
          (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
            (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfac_nn (by linarith)
      have hrδ_nn : 0 ≤ (r : ℝ) * δ₂ := mul_nonneg (by positivity) hδ₂0.le
      linarith
    by_cases hfalse : (1 / 2 : ℝ) ≤
        (DetRoundProtocol.const (X := X) (Y := Y) (r := r) false).sucProb μ f
    · exact ⟨StandardProtocol.ofDet (DetRoundProtocol.const false) μ, hconst_cost false,
        by rw [StandardProtocol.sucProb_ofDet]; linarith⟩
    · exact ⟨StandardProtocol.ofDet (DetRoundProtocol.const true) μ, hconst_cost true,
        by rw [StandardProtocol.sucProb_ofDet]; linarith⟩
  -- Main regime: `3 * δ₁ < weightedAdvOn`.
  push Not at htriv
  let ρ := v.toGenProtocol
  let θ := max 3 (thetaCostView v μ W)
  have hθ3 : (3 : ℝ) ≤ θ := le_max_left 3 _
  have hθ_ge : thetaCostView v μ W ≤ θ := le_max_right 3 _
  have hθ6 : 6 * δ₁ < θ := by linarith
  let T₁ : ℝ := (6 * (r : ℝ) / δ₁) ^ (5 : ℕ)
  have h6r_gt1 : 1 < 6 * (r : ℝ) / δ₁ := by rw [one_lt_div hδ₁0]; linarith
  have hT₁_gt1 : 1 < T₁ := one_lt_pow₀ h6r_gt1 (by norm_num)
  have hT₁_rpow : 6 * (r : ℝ) * T₁ ^ (-(1 / 5 : ℝ)) = δ₁ := by
    have hbase_pos : 0 < 6 * (r : ℝ) / δ₁ := lt_trans zero_lt_one h6r_gt1
    dsimp only [T₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
    field_simp [hδ₁0.ne']
  let C₀ : ℝ :=
    Real.logb 2 (max 1 (chiSqCostAView v μ W)) + 5 * Real.logb 2 (6 * (r : ℝ) / δ₁)
  let C₁ : ℝ :=
    Real.logb 2 (max 1 (chiSqCostBView v μ W)) + 5 * Real.logb 2 (6 * (r : ℝ) / δ₁)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (Real.logb_nonneg (by norm_num) (le_max_left 1 _))
    (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h6r_gt1.le))
  have hC₁_nn : 0 ≤ C₁ := add_nonneg (Real.logb_nonneg (by norm_num) (le_max_left 1 _))
    (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) h6r_gt1.le))
  have h2C₀ : (2 : ℝ) ^ C₀ = T₁ * max 1 (chiSqCostAView v μ W) := by
    dsimp only [C₀, T₁]
    rw [Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)),
      show (5 : ℝ) * Real.logb 2 (6 * (r : ℝ) / δ₁) =
        Real.logb 2 ((6 * (r : ℝ) / δ₁) ^ (5 : ℕ)) by rw [Real.logb_pow]; norm_num,
      Real.rpow_logb two_pos (by norm_num) (pow_pos (lt_trans zero_lt_one h6r_gt1) 5), mul_comm]
  have h2C₁ : (2 : ℝ) ^ C₁ = T₁ * max 1 (chiSqCostBView v μ W) := by
    dsimp only [C₁, T₁]
    rw [Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)),
      show (5 : ℝ) * Real.logb 2 (6 * (r : ℝ) / δ₁) =
        Real.logb 2 ((6 * (r : ℝ) / δ₁) ^ (5 : ℕ)) by rw [Real.logb_pow]; norm_num,
      Real.rpow_logb two_pos (by norm_num) (pow_pos (lt_trans zero_lt_one h6r_gt1) 5), mul_comm]
  let L₁ : ℕ := compL1 δ₁
  let L₂ : ℕ := compL2 θ δ₁
  let R : ℕ := compR θ δ₁ δ₂
  let γ : ℝ := compGamma θ δ₁ δ₂
  rcases hrect with ⟨g₁, g₂, hg₁, hg₂, hfacW⟩
  have hprobW_fac : ∀ x y m,
      probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) =
        evProb v.law W * (μ (x, y)).toReal * g₁ x m * g₂ y m := by
    intro x y m
    have hfilt := hfacW x y m
    have hmap : ((v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol (x, y, m)).toReal =
        probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) / evProb v.law W := by
      rw [← probEq_id, ProtocolView.filterView_toGenProtocol, probEq_map]
      change probEq (v.law.filter W ((evProb_pos_iff v.law W).mp hW))
        (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) = _
      rw [probEq_filter]
    rw [hmap, div_eq_iff hW.ne'] at hfilt
    linarith [show (μ (x, y)).toReal * g₁ x m * g₂ y m * evProb v.law W =
      evProb v.law W * (μ (x, y)).toReal * g₁ x m * g₂ y m by ring]
  let gA : X → Transcript r Msg → ℝ := compGA ρ (evProb v.law W) g₁
  let gB : Y → Transcript r Msg → ℝ := compGB ρ g₂
  let E : ℕ :=
    (Finset.univ : Finset (X × Y × Transcript r Msg)).sup (fun q =>
      max (dyadicExp (gA q.1 q.2.2)).natAbs (dyadicExp (gB q.2.1 q.2.2)).natAbs) + L₁ + L₂
  have hmem_E_A : ∀ x m, dyadicExp (gA x m) ∈ compDom E := by
    intro x m
    obtain ⟨ω₀, _, _⟩ := (evProb_pos_iff v.law W).mp hW
    have h1 : (dyadicExp (gA x m)).natAbs ≤
        max (dyadicExp (gA x m)).natAbs (dyadicExp (gB (v.yOf ω₀) m)).natAbs := le_max_left ..
    have h2 := Finset.le_sup (f := fun q : X × Y × Transcript r Msg =>
        max (dyadicExp (gA q.1 q.2.2)).natAbs (dyadicExp (gB q.2.1 q.2.2)).natAbs)
      (Finset.mem_univ (x, v.yOf ω₀, m))
    dsimp only at h2
    have hle : (dyadicExp (gA x m)).natAbs ≤ E := by dsimp only [E]; omega
    rw [mem_compDom_iff]
    omega
  have hmem_E_B : ∀ y m, dyadicExp (gB y m) ∈ compDom E := by
    intro y m
    obtain ⟨ω₀, _, _⟩ := (evProb_pos_iff v.law W).mp hW
    have h1 : (dyadicExp (gB y m)).natAbs ≤
        max (dyadicExp (gA (v.xOf ω₀) m)).natAbs (dyadicExp (gB y m)).natAbs := le_max_right ..
    have h2 := Finset.le_sup (f := fun q : X × Y × Transcript r Msg =>
        max (dyadicExp (gA q.1 q.2.2)).natAbs (dyadicExp (gB q.2.1 q.2.2)).natAbs)
      (Finset.mem_univ (v.xOf ω₀, y, m))
    dsimp only at h2
    have hle : (dyadicExp (gB y m)).natAbs ≤ E := by dsimp only [E]; omega
    rw [mem_compDom_iff]
    omega
  have hwin_E_A : ∀ x m (z : ℤ),
      -dyadicExp (gA x m) - (L₁ : ℤ) ≤ z → z ≤ -dyadicExp (gA x m) + (L₂ : ℤ) →
      z ∈ compDom E := by
    intro x m z h1 h2
    obtain ⟨ω₀, _, _⟩ := (evProb_pos_iff v.law W).mp hW
    have hsup1 : (dyadicExp (gA x m)).natAbs ≤
        max (dyadicExp (gA x m)).natAbs (dyadicExp (gB (v.yOf ω₀) m)).natAbs := le_max_left ..
    have hsup2 := Finset.le_sup (f := fun q : X × Y × Transcript r Msg =>
        max (dyadicExp (gA q.1 q.2.2)).natAbs (dyadicExp (gB q.2.1 q.2.2)).natAbs)
      (Finset.mem_univ (x, v.yOf ω₀, m))
    dsimp only at hsup2
    rw [mem_compDom_iff]; dsimp only [E]; omega
  have hwin_E_B : ∀ y m (z : ℤ),
      -dyadicExp (gB y m) - (L₁ : ℤ) ≤ z → z ≤ -dyadicExp (gB y m) + (L₂ : ℤ) →
      z ∈ compDom E := by
    intro y m z h1 h2
    obtain ⟨ω₀, _, _⟩ := (evProb_pos_iff v.law W).mp hW
    have hsup1 : (dyadicExp (gB y m)).natAbs ≤
        max (dyadicExp (gA (v.xOf ω₀) m)).natAbs (dyadicExp (gB y m)).natAbs := le_max_right ..
    have hsup2 := Finset.le_sup (f := fun q : X × Y × Transcript r Msg =>
        max (dyadicExp (gA q.1 q.2.2)).natAbs (dyadicExp (gB q.2.1 q.2.2)).natAbs)
      (Finset.mem_univ (v.xOf ω₀, y, m))
    dsimp only at hsup2
    rw [mem_compDom_iff]; dsimp only [E]; omega
  let P := compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hmem_E_A hmem_E_B
  have hPcost : P.HasRoundCost
      (compBudget (chiSqCostAView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂)
      (compBudget (chiSqCostBView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂) :=
    compTau_hasRoundCost hr v W f eLast hδ₁0 hδ₁1 hδ₂0 hδ₂1 L₁ L₂ E gA gB
      hmem_E_A hmem_E_B
  obtain ⟨τ, hτcost, hτsuc⟩ := P.exists_standardProtocol_of_statefulProtocol μ f hPcost
  refine ⟨τ, hτcost, le_trans ?_ hτsuc⟩
  let facLast (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
    if r % 2 = 0 then
      condProbEq ρ (fun q => q.2.2 (Fin.last r)) (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
        (m (Fin.last r)) (y, msgLt m (Fin.last r))
    else
      condProbEq ρ (fun q => q.2.2 (Fin.last r)) (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
        (m (Fin.last r)) (x, msgLt m (Fin.last r))
  let p2 (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
    if r % 2 = 0 then part2AcceptProb (R := R) L₁ L₂ (gA x m) (gB y m) (hmem_E_A x m)
    else part2AcceptProb (R := R) L₁ L₂ (gB y m) (gA x m) (hmem_E_B y m)
  let qAcc (x : X) (y : Y) (m : Transcript r Msg) : ℝ :=
    (μ (x, y)).toReal *
      evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1))
        {s | s.1.2 = true ∧ s.2.2 = true ∧ agreesUpTo s.1.1 m (r - 1) ∧
          agreesUpTo s.2.1 m (r - 1)} *
      facLast x y m * p2 x y m
  have hPsuc_ge :
      1 / 2 + ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2) -
        (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤ P.sucProb μ f :=
    compTau_sucProb_ge hr v μ W f eLast hC₀_nn hC₁_nn hδ₂0 hδ₂1 L₁ L₂ E R
      gA gB hmem_E_A hmem_E_B
  have hideal := approx_ideal_tau_ge v W f γ qAcc
  have hsw_eq : ∀ x y m,
      (μ (x, y)).toReal * (idealGenPrefix ρ x y m (r - 1) * facLast x y m) =
        standardizeWeight ρ μ x y m := by
    intro x y m
    rw [← mul_idealGenPrefix_full ρ μ x y m]
    congr 1
    have hr_succ : r = (r - 1) + 1 := by omega
    have hlt : r - 1 < r := by omega
    have hstep := idealGenPrefix_succ ρ x y m hlt
    have hidx : (⟨(r - 1) + 1, Nat.succ_lt_succ hlt⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by dsimp [Fin.last]; omega)
    dsimp only at hstep
    rw [hidx] at hstep
    rw [show idealGenPrefix ρ x y m r = idealGenPrefix ρ x y m ((r - 1) + 1) by rw [← hr_succ],
      hstep]
    dsimp only [facLast]
    congr 1
    by_cases hr0 : r % 2 = 0
    · have hodd : ¬ (r - 1) % 2 = 0 := by omega
      rw [ite_eq_right hodd, ite_eq_left hr0]
    · have heven : (r - 1) % 2 = 0 := by omega
      rw [ite_eq_left heven, ite_eq_right hr0]
  have hqAcc_le : ∀ x y m, qAcc x y m ≤ standardizeWeight ρ μ x y m * p2 x y m := by
    intro x y m
    have hp1_le :=
      part1Dist_agree_le ρ hC₀_nn hC₁_nn hδ₂0 hδ₂1 x y m (r - 1) (Nat.sub_le r 1)
    have hfac_nn : 0 ≤ facLast x y m := by
      dsimp only [facLast]; split_ifs <;> exact condProbEq_nonneg ..
    have hp2_nn : 0 ≤ p2 x y m := by
      dsimp only [p2]; split_ifs <;> exact part2AcceptProb_nonneg ..
    dsimp only [qAcc]
    calc
      (μ (x, y)).toReal * evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)) _ * facLast x y m *
          p2 x y m
        = (μ (x, y)).toReal *
            (evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)) _ * facLast x y m) *
            p2 x y m := by ring
      _ ≤ (μ (x, y)).toReal * (idealGenPrefix ρ x y m (r - 1) * facLast x y m) * p2 x y m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp1_le hfac_nn)
                ENNReal.toReal_nonneg) hp2_nn
      _ = standardizeWeight ρ μ x y m * p2 x y m := by rw [hsw_eq]
  have hqAcc_nn : ∀ x y m, 0 ≤ qAcc x y m := fun x y m =>
    mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (evProb_nonneg ..))
      (by dsimp only [facLast]; split_ifs <;> exact condProbEq_nonneg ..))
      (by dsimp only [p2]; split_ifs <;> exact part2AcceptProb_nonneg ..)
  let B₁ : Set Ω :=
    {ω | (∃ i : Fin (r + 1), isOddRound i = true ∧
            T₁ * chiSqCostAView v μ W <
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) /
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)) ∨
         (∃ i : Fin (r + 1), isEvenRound i = true ∧
            T₁ * chiSqCostBView v μ W <
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) /
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i))}
  let B₂ : Set Ω :=
    {ω | δ₁⁻¹ * thetaCostView v μ W <
           scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) ∨
         scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) < (δ₁⁻¹)⁻¹}
  have hB₁_le : evProb v.law (B₁ ∩ W) ≤ δ₁ := by
    have hsp := lem_small_prob v μ W hW ⟨g₁, g₂, hg₁, hg₂, hfacW⟩ hT₁_gt1
    dsimp only at hsp
    rw [evProbCond_eq_div, div_le_iff₀ hW] at hsp
    calc
      evProb v.law (B₁ ∩ W)
        ≤ 6 * (r : ℝ) * T₁ ^ (-(1 / 5 : ℝ)) * (evProb v.law W)⁻¹ * evProb v.law W := hsp
      _ = 6 * (r : ℝ) * T₁ ^ (-(1 / 5 : ℝ)) := by field_simp [hW.ne']
      _ = δ₁ := hT₁_rpow
  have hB₂_le : evProb v.law (B₂ ∩ W) ≤ 2 * δ₁ := by
    have hT₂ : 1 < δ₁⁻¹ := by rw [one_lt_inv₀ hδ₁0]; linarith
    have hsp2 := lem_small_prob_2 v μ W hW ⟨g₁, g₂, hg₁, hg₂, hfacW⟩ hT₂
    rw [evProbCond_eq_div, div_le_iff₀ hW] at hsp2
    calc
      evProb v.law (B₂ ∩ W)
        ≤ 2 * (δ₁⁻¹)⁻¹ * (evProb v.law W)⁻¹ * evProb v.law W := hsp2
      _ = 2 * δ₁ := by rw [inv_inv]; field_simp [hW.ne']
  let inB1 (x : X) (y : Y) (m : Transcript r Msg) : Prop :=
    ¬ Part1GoodRatio ρ C₀ C₁ x y m (r - 1)
  let inWin (x : X) (y : Y) (m : Transcript r Msg) : Prop :=
    -(L₁ : ℤ) ≤ dyadicExp (gA x m) + dyadicExp (gB y m) ∧
      dyadicExp (gA x m) + dyadicExp (gB y m) ≤ (L₂ : ℤ)
  have hpos_props : ∀ x y m,
      0 < probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) →
      0 < gA x m ∧ 0 < gB y m ∧
        gA x m * gB y m = scaledThetaWeight v μ W x y m ∧
        standardizeWeight ρ μ x y m * (gA x m * gB y m) =
          probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by
    intro x y m hpW
    obtain ⟨ω, ⟨hωW, hωeq⟩, hωs⟩ :=
      (evProb_pos_iff v.law _).mp (by rwa [← probEqOn_eq_evProb])
    simp only [Prod.mk.injEq] at hωeq
    rcases hωeq with ⟨hx, hy, hm⟩
    subst hx; subst hy; subst hm
    have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ ρ.support := by
      change _ ∈ (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
      rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
    have hsw : 0 < standardizeWeight ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) :=
      standardizeWeight_pos_of_mem_rect_support v μ W hW
        ⟨g₁, g₂, hg₁, hg₂, hfacW⟩ hωW hωs
    have hideal_pos : 0 < idealGenPrefix ρ (v.xOf ω) (v.yOf ω) (v.mOf ω) r := by
      by_contra h0
      have h0' : idealGenPrefix ρ (v.xOf ω) (v.yOf ω) (v.mOf ω) r = 0 :=
        le_antisymm (not_lt.mp h0) (idealGenPrefix_nonneg ..)
      rw [← mul_idealGenPrefix_full, h0', mul_zero] at hsw; exact lt_irrefl 0 hsw
    have hprod_id := idealGenPrefix_mul_compGA_mul_compGB ρ (evProb v.law W) g₁ g₂
      (v.xOf ω) (v.yOf ω) (v.mOf ω) hideal_pos
    have hsw_prod : standardizeWeight ρ μ (v.xOf ω) (v.yOf ω) (v.mOf ω) *
        (gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω)) =
        probEqOn v.law W (fun z => (v.xOf z, v.yOf z, v.mOf z)) (v.xOf ω, v.yOf ω, v.mOf ω) := by
      rw [← mul_idealGenPrefix_full, mul_assoc, hprod_id, hprobW_fac]; ring
    have hsc_eq : gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω) =
        scaledThetaWeight v μ W (v.xOf ω) (v.yOf ω) (v.mOf ω) := by
      rw [scaledThetaWeight_eq_div v μ W hρs, eq_div_iff hsw.ne', mul_comm, hsw_prod]
    have hgA_pos : 0 < gA (v.xOf ω) (v.mOf ω) := by
      refine lt_of_le_of_ne (compGA_nonneg hW.le hg₁ (v.xOf ω) (v.mOf ω)) fun h0 => ?_
      rw [← h0, zero_mul, mul_zero] at hsw_prod; exact hpW.ne' hsw_prod.symm
    have hgB_pos : 0 < gB (v.yOf ω) (v.mOf ω) := by
      refine lt_of_le_of_ne (compGB_nonneg hg₂ (v.yOf ω) (v.mOf ω)) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hsw_prod; exact hpW.ne' hsw_prod.symm
    exact ⟨hgA_pos, hgB_pos, hsc_eq, hsw_prod⟩
  have hpoint_err : ∀ x y m,
      |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)| ≤
        ((r - 1 : ℕ) : ℝ) * δ₂ * γ *
          probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) +
        (if inB1 x y m then
          γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) +
        (if ¬ inWin x y m then
          standardizeWeight ρ μ x y m * δ₂ +
            γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) := by
    intro x y m
    have hγ_nn : 0 ≤ γ :=
      le_trans (by positivity) (compGamma_ge hδ₁0 hδ₁1 hδ₂0 hδ₂1 hθ6)
    have hsw_nn : 0 ≤ standardizeWeight ρ μ x y m := standardizeWeight_nonneg ..
    by_cases hpW0 : probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) = 0
    · have hq0 : qAcc x y m = 0 := by
        by_cases hμ0 : (μ (x, y)).toReal = 0
        · dsimp only [qAcc]; rw [hμ0, zero_mul, zero_mul, zero_mul]
        · have hfac0 := hprobW_fac x y m
          rw [hpW0] at hfac0
          have hg12 : g₁ x m = 0 ∨ g₂ y m = 0 := by
            rcases mul_eq_zero.mp hfac0.symm with h1 | h2
            · rcases mul_eq_zero.mp h1 with h11 | h12
              · rcases mul_eq_zero.mp h11 with hw | hμ'
                · exact absurd hw hW.ne'
                · exact absurd hμ' hμ0
              · exact Or.inl h12
            · exact Or.inr h2
          have hp2_0 : p2 x y m = 0 := by
            rcases hg12 with h1 | h2
            · have hA0 : gA x m = 0 := by
                dsimp only [gA]; rw [compGA_eq, h1, mul_zero, zero_div]
              dsimp only [p2]; split_ifs
              · exact part2AcceptProb_eq_zero_of_nonpos L₁ L₂ _ (Or.inl hA0.le)
              · exact part2AcceptProb_eq_zero_of_nonpos L₁ L₂ _ (Or.inr hA0.le)
            · have hB0 : gB y m = 0 := by dsimp only [gB]; rw [compGB_eq, h2, zero_div]
              dsimp only [p2]; split_ifs
              · exact part2AcceptProb_eq_zero_of_nonpos L₁ L₂ _ (Or.inr hB0.le)
              · exact part2AcceptProb_eq_zero_of_nonpos L₁ L₂ _ (Or.inl hB0.le)
          dsimp only [qAcc]; rw [hp2_0, mul_zero]
      rw [hq0, hpW0]
      simp only [mul_zero, sub_zero, abs_zero, add_zero, zero_add, ite_self]
      split_ifs <;> positivity
    · have hpW_pos : 0 < probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) :=
        lt_of_le_of_ne (probEqOn_nonneg ..) (Ne.symm hpW0)
      obtain ⟨hgA_pos, hgB_pos, _, hsw_prod⟩ := hpos_props x y m hpW_pos
      by_cases hwin : inWin x y m
      · have hp2_eq : p2 x y m = γ * (gA x m * gB y m) := by
          dsimp only [p2]
          by_cases hr0 : r % 2 = 0
          · rw [ite_eq_left hr0,
              part2AcceptProb_in_window L₁ L₂ hgA_pos hgB_pos (hmem_E_A x m) (hwin_E_B y m)
                hwin.1 hwin.2]
            rfl
          · rw [ite_eq_right hr0,
              part2AcceptProb_in_window L₁ L₂ hgB_pos hgA_pos (hmem_E_B y m) (hwin_E_A x m)
                (by linarith [hwin.1]) (by linarith [hwin.2]), mul_comm (gB y m)]
            rfl
        have hq_le : qAcc x y m ≤
            γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by
          calc
            qAcc x y m ≤ standardizeWeight ρ μ x y m * p2 x y m := hqAcc_le x y m
            _ = γ * (standardizeWeight ρ μ x y m * (gA x m * gB y m)) := by rw [hp2_eq]; ring
            _ = γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by
                rw [hsw_prod]
        have habs_eq :
            |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω))
              (x, y, m)| =
            γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) -
              qAcc x y m := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [habs_eq]
        by_cases hb1 : inB1 x y m
        · rw [ite_eq_left hb1, ite_eq_right (not_not.mpr hwin), add_zero]
          have h1_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * δ₂ * γ *
              probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by positivity
          linarith [hqAcc_nn x y m]
        · rw [ite_eq_right hb1, ite_eq_right (not_not.mpr hwin), add_zero, add_zero]
          have hgood : Part1GoodRatio ρ C₀ C₁ x y m (r - 1) := not_not.mp hb1
          have hp1_ge := part1Dist_agree_ge ρ hC₀_nn hC₁_nn hδ₂0 hδ₂1 x y m (r - 1)
            (Nat.sub_le r 1) hgood
          have hfac_nn : 0 ≤ facLast x y m := by
            dsimp only [facLast]; split_ifs <;> exact condProbEq_nonneg ..
          have hp2_nn : 0 ≤ p2 x y m := by
            dsimp only [p2]; split_ifs <;> exact part2AcceptProb_nonneg ..
          have hq_ge : (1 - δ₂) ^ (r - 1) *
              (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) ≤
              qAcc x y m := by
            calc
              (1 - δ₂) ^ (r - 1) *
                  (γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m))
                = (1 - δ₂) ^ (r - 1) * (standardizeWeight ρ μ x y m * p2 x y m) := by
                    rw [hp2_eq, ← hsw_prod]; ring
              _ = (μ (x, y)).toReal *
                    (((1 - δ₂) ^ (r - 1) * idealGenPrefix ρ x y m (r - 1)) * facLast x y m) *
                    p2 x y m := by rw [← hsw_eq]; ring
              _ ≤ (μ (x, y)).toReal *
                    (evProb (part1Dist ρ C₀ C₁ δ₂ x y (r - 1)) _ * facLast x y m) *
                    p2 x y m :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp1_ge hfac_nn)
                      ENNReal.toReal_nonneg) hp2_nn
              _ = qAcc x y m := by dsimp only [qAcc]; ring
          have hbern := one_sub_mul_le_one_sub_pow (p := δ₂) (by linarith) (r - 1)
          have hγp_nn : 0 ≤ γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω))
              (x, y, m) := mul_nonneg hγ_nn hpW_pos.le
          nlinarith
      · have hout : dyadicExp (gA x m) + dyadicExp (gB y m) < -(L₁ : ℤ) ∨
            (L₂ : ℤ) < dyadicExp (gA x m) + dyadicExp (gB y m) := by
          dsimp only [inWin] at hwin; omega
        have hp2_le : p2 x y m ≤ δ₂ := by
          have hdiv := comp_window_div_R_le hδ₁0 hδ₁1 hδ₂0 hθ6
          dsimp only [p2]
          by_cases hr0 : r % 2 = 0
          · rw [ite_eq_left hr0]
            exact (part2AcceptProb_outside_window L₁ L₂
              (hmem_E_A x m) (hwin_E_B y m) hout).trans hdiv
          · rw [ite_eq_right hr0]
            have hout' : dyadicExp (gB y m) + dyadicExp (gA x m) < -(L₁ : ℤ) ∨
                (L₂ : ℤ) < dyadicExp (gB y m) + dyadicExp (gA x m) := by omega
            exact (part2AcceptProb_outside_window L₁ L₂
              (hmem_E_B y m) (hwin_E_A x m) hout').trans hdiv
        have hq_le : qAcc x y m ≤ standardizeWeight ρ μ x y m * δ₂ :=
          (hqAcc_le x y m).trans (mul_le_mul_of_nonneg_left hp2_le hsw_nn)
        have habs_le :
            |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω))
              (x, y, m)| ≤
            qAcc x y m +
              γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by
          rw [abs_le]
          constructor <;> linarith [hqAcc_nn x y m, mul_nonneg hγ_nn hpW_pos.le]
        rw [ite_eq_left hwin]
        have h1_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * δ₂ * γ *
            probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) := by positivity
        have h2_nn : 0 ≤ (if inB1 x y m then
            γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) := by
          split_ifs; exacts [mul_nonneg hγ_nn hpW_pos.le, le_rfl]
        linarith
  have hsum_err1 : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      ((r - 1 : ℕ) : ℝ) * δ₂ * γ *
        probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) ≤
      ((r - 1 : ℕ) : ℝ) * δ₂ := by
    simp_rw [← Finset.mul_sum]
    have htot : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) =
        evProb v.law W := by
      have h := sum_probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω))
      rwa [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _] at h
    rw [htot]
    have hγ1 : γ ≤ 1 := compGamma_le_one θ δ₁ δ₂
    have hW1 : evProb v.law W ≤ 1 := evProb_le_one v.law W
    have hmul1 : γ * evProb v.law W ≤ 1 :=
      (mul_le_mul hγ1 hW1 hW.le zero_le_one).trans (by norm_num)
    have hcoeff_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * δ₂ := by positivity
    calc
      ((r - 1 : ℕ) : ℝ) * δ₂ * γ * evProb v.law W
        = (((r - 1 : ℕ) : ℝ) * δ₂) * (γ * evProb v.law W) := by ring
      _ ≤ (((r - 1 : ℕ) : ℝ) * δ₂) * 1 := mul_le_mul_of_nonneg_left hmul1 hcoeff_nn
      _ = ((r - 1 : ℕ) : ℝ) * δ₂ := mul_one _
  have hsum_errB1 : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      if inB1 x y m then
        γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) ≤
      γ * δ₁ := by
    have hγ_nn : 0 ≤ γ :=
      le_trans (by positivity) (compGamma_ge hδ₁0 hδ₁1 hδ₂0 hδ₂1 hθ6)
    have hpull : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        if inB1 x y m then
          γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) =
        γ * ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          if inB1 x y m then
            probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0 := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ hγ_nn
    rw [sum_ite_probEqOn_triple v W inB1]
    refine le_trans ?_ hB₁_le
    rw [evProb_eq_sum, evProb_eq_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hωs : ω ∈ v.law.support
    · by_cases hm : ω ∈ {ω | inB1 (v.xOf ω) (v.yOf ω) (v.mOf ω)} ∩ W
      · have hωB1 : ω ∈ B₁ := by
          rcases hm with ⟨hnb, _⟩
          have hρs : (v.xOf ω, v.yOf ω, v.mOf ω) ∈ ρ.support := by
            change _ ∈ (v.law.map fun z => (v.xOf z, v.yOf z, v.mOf z)).support
            rw [PMF.mem_support_map_iff]; exact ⟨ω, hωs, rfl⟩
          dsimp only [Set.mem_ofPred_eq, inB1] at hnb
          rw [part1GoodRatio_iff] at hnb
          push Not at hnb
          by_cases hodd_all : ∀ i : Fin (r + 1), i.val ≤ r - 1 → isOddRound i = true →
              0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i)) (v.yOf ω, msgLt (v.mOf ω) i) ∧
              condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) ≤
                (2 : ℝ) ^ C₀ *
                  condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                  (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i)
          · obtain ⟨i, _, heven, hbad⟩ := hnb hodd_all
            have hposA : 0 < probEq ρ (fun q => (q.1, msgLt q.2.2 i))
                (v.xOf ω, msgLt (v.mOf ω) i) := by
              rw [probEq_eq_evProb, evProb_pos_iff]
              exact ⟨(v.xOf ω, v.yOf ω, v.mOf ω), rfl, hρs⟩
            have hgt := hbad hposA
            have hden_pos : 0 < condProbEq ρ (fun q => q.2.2 i) (fun q => (q.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.xOf ω, msgLt (v.mOf ω) i) := by
              rw [condProbEq_eq_div]
              refine div_pos ?_ hposA
              rw [probEq_eq_evProb, evProb_pos_iff]
              exact ⟨(v.xOf ω, v.yOf ω, v.mOf ω), rfl, hρs⟩
            refine Or.inr ⟨i, heven, ?_⟩
            rw [lt_div_iff₀ hden_pos]
            have hle : T₁ * chiSqCostBView v μ W ≤ (2 : ℝ) ^ C₁ := by
              rw [h2C₁]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hden_pos.le) hgt
          · push Not at hodd_all
            obtain ⟨i, _, hodd, hbad⟩ := hodd_all
            have hposB : 0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 i))
                (v.yOf ω, msgLt (v.mOf ω) i) := by
              rw [probEq_eq_evProb, evProb_pos_iff]
              exact ⟨(v.xOf ω, v.yOf ω, v.mOf ω), rfl, hρs⟩
            have hgt := hbad hposB
            have hden_pos : 0 < condProbEq ρ (fun q => q.2.2 i) (fun q => (q.2.1, msgLt q.2.2 i))
                (v.mOf ω i) (v.yOf ω, msgLt (v.mOf ω) i) := by
              rw [condProbEq_eq_div]
              refine div_pos ?_ hposB
              rw [probEq_eq_evProb, evProb_pos_iff]
              exact ⟨(v.xOf ω, v.yOf ω, v.mOf ω), rfl, hρs⟩
            refine Or.inl ⟨i, hodd, ?_⟩
            rw [lt_div_iff₀ hden_pos]
            have hle : T₁ * chiSqCostAView v μ W ≤ (2 : ℝ) ^ C₀ := by
              rw [h2C₀]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hden_pos.le) hgt
        rw [ite_eq_left hm, ite_eq_left ⟨hωB1, hm.2⟩]
      · rw [ite_eq_right hm]
        split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
    · simp [(PMF.apply_eq_zero_iff v.law ω).mpr hωs]
  have hsum_errB2 : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      if ¬ inWin x y m then
        standardizeWeight ρ μ x y m * δ₂ +
          γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) ≤
      δ₂ + 2 * γ * δ₁ := by
    have hγ_nn : 0 ≤ γ :=
      le_trans (by positivity) (compGamma_ge hδ₁0 hδ₁1 hδ₂0 hδ₂1 hθ6)
    have hsplit : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        if ¬ inWin x y m then
          standardizeWeight ρ μ x y m * δ₂ +
            γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) =
        (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          if ¬ inWin x y m then standardizeWeight ρ μ x y m * δ₂ else 0) +
        γ * (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          if ¬ inWin x y m then
            probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hsplit]
    have hpart1 : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        if ¬ inWin x y m then standardizeWeight ρ μ x y m * δ₂ else 0) ≤ δ₂ := by
      calc
        _ ≤ ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
              standardizeWeight ρ μ x y m * δ₂ :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum fun m _ => by
                by_cases hw : inWin x y m
                · simp [hw, mul_nonneg (standardizeWeight_nonneg ..) hδ₂0.le]
                · simp [hw]
        _ = (∑ q : X × Y × Transcript r Msg, standardizeWeight ρ μ q.1 q.2.1 q.2.2) *
              δ₂ := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
        _ ≤ 1 * δ₂ :=
            mul_le_mul_of_nonneg_right (sum_standardizeWeight_le_one ρ μ) hδ₂0.le
        _ = δ₂ := one_mul δ₂
    have hpart2 : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
        if ¬ inWin x y m then
          probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)
        else 0) ≤ 2 * δ₁ := by
      rw [sum_ite_probEqOn_triple v W (fun x y m => ¬ inWin x y m)]
      refine le_trans ?_ hB₂_le
      rw [evProb_eq_sum, evProb_eq_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases hωs : ω ∈ v.law.support
      · by_cases hm : ω ∈ {ω | ¬ inWin (v.xOf ω) (v.yOf ω) (v.mOf ω)} ∩ W
        · have hωB2 : ω ∈ B₂ := by
            rcases hm with ⟨hnw, hωW⟩
            have hpW_pos : 0 < probEqOn v.law W (fun z => (v.xOf z, v.yOf z, v.mOf z))
                (v.xOf ω, v.yOf ω, v.mOf ω) := by
              rw [probEqOn_eq_evProb, evProb_pos_iff]; exact ⟨ω, ⟨hωW, rfl⟩, hωs⟩
            obtain ⟨hgA_pos, hgB_pos, hsc_eq, _⟩ :=
              hpos_props (v.xOf ω) (v.yOf ω) (v.mOf ω) hpW_pos
            dsimp only [Set.mem_ofPred_eq, inWin] at hnw
            by_contra hnotB2
            dsimp only [B₂, Set.mem_ofPred_eq] at hnotB2
            push Not at hnotB2
            rcases hnotB2 with ⟨hup, hlo⟩
            rw [inv_inv] at hlo
            have hsc_lo : δ₁ ≤ gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω) := by
              rwa [hsc_eq]
            have hsc_up : gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω) ≤ θ / δ₁ := by
              rw [hsc_eq]
              refine hup.trans ?_
              rw [div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left hθ_ge (inv_nonneg.mpr hδ₁0.le)
            have hge_lo : -(L₁ : ℤ) ≤ dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                dyadicExp (gB (v.yOf ω) (v.mOf ω)) := by
              have hlt1 := lt_two_zpow_dyadicExp_add_one hgA_pos
              have hlt2 := lt_two_zpow_dyadicExp_add_one hgB_pos
              have hprod_lt : gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω) <
                  (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                    dyadicExp (gB (v.yOf ω) (v.mOf ω)) + 2) := by
                calc
                  _ < (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) + 1) *
                        (2 : ℝ) ^ (dyadicExp (gB (v.yOf ω) (v.mOf ω)) + 1) :=
                      mul_lt_mul'' hlt1 hlt2 hgA_pos.le hgB_pos.le
                  _ = _ := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
              have hL1_ge : Real.logb 2 (4 / δ₁) ≤ (L₁ : ℝ) := Nat.le_ceil _
              have h2L1 : (2 : ℝ) ^ (-(L₁ : ℤ) + 2) ≤ δ₁ := by
                rw [← Real.rpow_intCast]
                have hexp : ((-(L₁ : ℤ) + 2 : ℤ) : ℝ) ≤ Real.logb 2 δ₁ := by
                  push_cast
                  have hlog4 : Real.logb 2 (4 / δ₁) = 2 - Real.logb 2 δ₁ := by
                    rw [Real.logb_div (by norm_num) hδ₁0.ne',
                      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
                      Real.logb_self_eq_one (by norm_num)]; ring
                  linarith
                calc
                  (2 : ℝ) ^ (((-(L₁ : ℤ) + 2 : ℤ) : ℝ))
                    ≤ (2 : ℝ) ^ Real.logb 2 δ₁ :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
                  _ = δ₁ := Real.rpow_logb two_pos (by norm_num) hδ₁0
              have hlt_pow : (2 : ℝ) ^ (-(L₁ : ℤ) + 2) <
                  (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                    dyadicExp (gB (v.yOf ω) (v.mOf ω)) + 2) :=
                lt_of_le_of_lt (h2L1.trans hsc_lo) hprod_lt
              have hlt_exp : -(L₁ : ℤ) + 2 < dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                  dyadicExp (gB (v.yOf ω) (v.mOf ω)) + 2 := by
                by_contra hle; push Not at hle
                exact not_le.mpr hlt_pow (zpow_le_zpow_right₀ (by norm_num) hle)
              omega
            have hle_up : dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                dyadicExp (gB (v.yOf ω) (v.mOf ω)) ≤ (L₂ : ℤ) := by
              have hle1 := two_zpow_dyadicExp_le hgA_pos
              have hle2 := two_zpow_dyadicExp_le hgB_pos
              have hprod_ge : (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                  dyadicExp (gB (v.yOf ω) (v.mOf ω))) ≤
                  gA (v.xOf ω) (v.mOf ω) * gB (v.yOf ω) (v.mOf ω) := by
                rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact mul_le_mul hle1 hle2 (by positivity) hgA_pos.le
              have hL2_ge : Real.logb 2 (θ / δ₁) ≤ (L₂ : ℝ) := Nat.le_ceil _
              have h2L2 : θ / δ₁ ≤ (2 : ℝ) ^ (L₂ : ℤ) := by
                rw [← Real.rpow_intCast]
                calc
                  θ / δ₁ = (2 : ℝ) ^ Real.logb 2 (θ / δ₁) :=
                      (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
                  _ ≤ (2 : ℝ) ^ ((L₂ : ℤ) : ℝ) := by
                      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                      push_cast; exact hL2_ge
              have hle_pow : (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                  dyadicExp (gB (v.yOf ω) (v.mOf ω))) ≤ (2 : ℝ) ^ (L₂ : ℤ) :=
                (hprod_ge.trans hsc_up).trans h2L2
              by_contra hgt; push Not at hgt
              have hlt_pow : (2 : ℝ) ^ (L₂ : ℤ) <
                  (2 : ℝ) ^ (dyadicExp (gA (v.xOf ω) (v.mOf ω)) +
                    dyadicExp (gB (v.yOf ω) (v.mOf ω))) :=
                zpow_lt_zpow_right₀ (by norm_num) hgt
              linarith
            exact hnw ⟨hge_lo, hle_up⟩
          rw [ite_eq_left hm, ite_eq_left ⟨hωB2, hm.2⟩]
        · rw [ite_eq_right hm]
          split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
      · simp [(PMF.apply_eq_zero_iff v.law ω).mpr hωs]
    linarith [mul_le_mul_of_nonneg_left hpart2 hγ_nn]
  have hsum_err_tot : (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
      |qAcc x y m - γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)|) ≤
      ((r - 1 : ℕ) : ℝ) * δ₂ + γ * δ₁ + (δ₂ + 2 * γ * δ₁) := by
    calc
      _ ≤ ∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            (((r - 1 : ℕ) : ℝ) * δ₂ * γ *
              probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) +
            (if inB1 x y m then
              γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) +
            (if ¬ inWin x y m then
              standardizeWeight ρ μ x y m * δ₂ +
                γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)
              else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ =>
            hpoint_err x y m
      _ = (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            ((r - 1 : ℕ) : ℝ) * δ₂ * γ *
              probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)) +
          (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            if inB1 x y m then
              γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m) else 0) +
          (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            if ¬ inWin x y m then
              standardizeWeight ρ μ x y m * δ₂ +
                γ * probEqOn v.law W (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)
            else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ ((r - 1 : ℕ) : ℝ) * δ₂ + γ * δ₁ + (δ₂ + 2 * γ * δ₁) :=
          add_le_add (add_le_add hsum_err1 hsum_errB1) hsum_errB2
  have hr_sub : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  have hγ_ge : δ₁ / (16 * θ) ≤ γ := compGamma_ge hδ₁0 hδ₁1 hδ₂0 hδ₂1 hθ6
  have hadv_pos : 0 < weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
      (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁ := by linarith only [htriv]
  have hγ_mul : (δ₁ / (32 * θ)) * (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
      (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) ≤
      (γ / 2) * (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
        (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) := by
    have h1 : δ₁ / (32 * θ) ≤ γ / 2 := by
      have : δ₁ / (32 * θ) = (δ₁ / (16 * θ)) / 2 := by ring
      linarith only [hγ_ge, this]
    exact mul_le_mul_of_nonneg_right h1 hadv_pos.le
  have hδ_bound :
      (1 / 2) * (((r - 1 : ℕ) : ℝ) * δ₂ + δ₂) +
        (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
      (r : ℝ) * δ₂ := by
    nlinarith only [hr_sub, hδ₂0]
  have hstep1 :
      1 / 2 + (δ₁ / (32 * θ)) * (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) - (r : ℝ) * δ₂ ≤
        1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W -
          (1 / 2) * (((r - 1 : ℕ) : ℝ) * δ₂ + γ * δ₁ + (δ₂ + 2 * γ * δ₁)) -
          (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ := by
    linarith only [hγ_mul, hδ_bound]
  have hstep2 :
      1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W -
          (1 / 2) * (((r - 1 : ℕ) : ℝ) * δ₂ + γ * δ₁ + (δ₂ + 2 * γ * δ₁)) -
          (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
        1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W -
          (1 / 2) * (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            |qAcc x y m - γ * probEqOn v.law W
              (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)|) -
          (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ := by
    linarith only [hsum_err_tot]
  have hstep3 :
      1 / 2 + (γ / 2) * weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
          (fun z => (v.xOf z, v.mOf z)) W -
          (1 / 2) * (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
            |qAcc x y m - γ * probEqOn v.law W
              (fun ω => (v.xOf ω, v.yOf ω, v.mOf ω)) (x, y, m)|) -
          (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ ≤
        1 / 2 + (∑ x : X, ∑ y : Y, ∑ m : Transcript r Msg,
          qAcc x y m * ((if majorityBitOn v W f x m = f x y then (1 : ℝ) else 0) - 1 / 2)) -
          (1 / 2) * ((r - 1 : ℕ) : ℝ) * δ₂ :=
    sub_le_sub_right hideal _
  exact ((hstep1.trans hstep2).trans hstep3).trans hPsuc_ge

/-- Direct `maxSuccessProb` corollary of Lemma `lem_compression`. -/
theorem lem_compression_maxSuccessProb (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg)
    (μ : PMF (X × Y)) (W : Set Ω) (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (hW : 0 < evProb v.law W)
    (hrect : HasRectProp (v.filterView W ((evProb_pos_iff v.law W).mp hW)).toGenProtocol μ)
    {δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) :
    1 / 2 + (δ₁ / (32 * max 3 (thetaCostView v μ W))) *
      (weightedAdvOn v.law (fun z => f (v.xOf z) (v.yOf z))
        (fun z => (v.xOf z, v.mOf z)) W - 3 * δ₁) - (r : ℝ) * δ₂ ≤
      maxSuccessProb μ f
        (compBudget (chiSqCostAView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂)
        (compBudget (chiSqCostBView v μ W) (thetaCostView v μ W) (r : ℝ) δ₁ δ₂) r := by
  obtain ⟨τ, hcost, hsuc⟩ :=
    lem_compression hr v μ W f eLast hW hrect hδ₁0 hδ₁1 hδ₂0 hδ₂1
  exact hsuc.trans (sucProb_le_maxSuccessProb τ hcost)

end CompressionMain

end Papers.arxiv_2208_11152
