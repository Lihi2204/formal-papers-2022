module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MinDegreeThreshold.Basic
public import Papers.arxiv_2206_07525.MainTheorem
public import Papers.arxiv_2206_07525.RandomBorsuk

/-!
# Positive Homomorphism Threshold of Odd Cycles

Formalization under standard Lean axioms of the main threshold theorems of Maya Sankar,
*Homotopy and the Homomorphism Threshold of Odd Cycles* (`arXiv:2206.07525v1`):

## Source correspondence

* `main.tex`:
  * Section 1.1 remark (line 179): `chromaticThreshold_le_homThreshold_any`
    ($\delta_\chi(H) \le \delta_{\mathrm{hom}}(H)$).
  * Section 5, Corollary 5.8 (`\label{cor:bound-dhom}`, lines 883–902):
    `not_isHomAdmissible_cycleGraph_of_lt_capMeasure` and
    `capMeasure_le_homThreshold_cycleGraph`
    ($\delta_{\mathrm{hom}}(C_{2r+1}) \ge \mu(8r^2 - 2, \pi / (2r + 1))$ for all $r \ge 2$).
  * Section 1.1, Theorem 1.1 (`\label{thm:dhom>0}`, lines 184–186):
    `homThreshold_cycleGraph_pos` ($\delta_{\mathrm{hom}}(C_{2r+1}) > 0$ for all $r \ge 2$).
  * Section 7.1, Question 7.2 (lines 1023–1025): `BorsukCapThresholdQuestion`,
    `BorsukCapThresholdSharpQuestion`,
    `BorsukCapThresholdSharpQuestion.to_borsukCapThresholdQuestion`.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped Topology

noncomputable section

/-! ### 1. Universal Inequality $\delta_\chi(H) \le \delta_{\mathrm{hom}}(H)$ (§1.1, line 179) -/

/-- For every simple graph `H`, its chromatic threshold is at most its homomorphism threshold. -/
theorem chromaticThreshold_le_homThreshold_any {W : Type*} (H : SimpleGraph W) :
    H.chromaticThreshold ≤ H.homThreshold :=
  SimpleGraph.chromaticThreshold_le_homThreshold H

/-! ### 2. Spherical Cap Lower Bound and Positivity of $\delta_{\mathrm{hom}}(C_{2r+1})$ -/

private lemma strictAnti_borsukDeltaSeq {c : ℝ} (hc : 0 < c) :
    StrictAnti (fun k : ℕ ↦ c / ((k : ℝ) + 2)) := fun _ _ hij ↦
  div_lt_div_of_pos_left hc (by positivity)
    (by linarith [Nat.cast_lt (α := ℝ).mpr hij])

private lemma tendsto_borsukDeltaSeq_zero (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
    Filter.Tendsto.inv_tendsto_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
  simpa [div_eq_mul_inv] using h1.const_mul c

/-- For `r ≥ 2`, no parameter `α < capMeasure (8 * r ^ 2 - 2) (π / (2r + 1))` is homomorphically
admissible for `cycleGraph (2 * r + 1)`. -/
theorem not_isHomAdmissible_cycleGraph_of_lt_capMeasure {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα : α < capMeasure (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1))) :
    ¬ (cycleGraph (2 * r + 1)).IsHomAdmissible α := by
  rintro ⟨M, F, hF_free, hF_hom⟩
  set n : ℕ := 8 * r ^ 2 - 2
  set ε : ℝ := Real.pi / (2 * r + 1)
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hε_pos : 0 < ε := div_pos Real.pi_pos (by positivity)
  have hε_half : ε ≤ Real.pi / 2 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by exact_mod_cast (show 2 ≤ 2 * r + 1 by omega))
  set c : ℝ := min 1 (ε / 4)
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  let δ : ℕ → ℝ := fun k ↦ c / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos hc_pos (by positivity)
  have hδ_lt_min : ∀ k, δ k < min 1 ε := fun k ↦ by
    have hle_c : δ k < c := div_lt_self hc_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hle_c.trans_le (min_le_min le_rfl (by linarith))
  have hδ_lim : Filter.Tendsto δ Filter.atTop (𝓝 0) := tendsto_borsukDeltaSeq_zero c
  have hprod_lim :
      Filter.Tendsto (fun k ↦ (1 - δ k) * capMeasure n ε) Filter.atTop (𝓝 (capMeasure n ε)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const (capMeasure n ε))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hprod_lim.eventually (Ioi_mem_nhds hα))
  have hex : ∀ k : ℕ, ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (V : Set (Sphere n)),
      IsBorsukApproxSet n (δ k) ε V ∧
        ∃ (_ : G ≃g (borsukGraph n ε).induce V),
          0 < m ∧ ∀ [DecidableRel G.Adj],
            (1 - δ k) * capMeasure n ε * (m : ℝ) ≤ (G.minDegree : ℝ) :=
    fun k ↦ exists_fin_borsukApprox_minDegree_ge hn1 hε_pos hε_half (hδ_pos k) (hδ_lt_min k)
  let m : ℕ → ℕ := fun j ↦ Classical.choose (hex (j + K))
  let G : ∀ j : ℕ, SimpleGraph (Fin (m j)) :=
    fun j ↦ Classical.choose (Classical.choose_spec (hex (j + K)))
  let V : ℕ → Set (Sphere n) :=
    fun j ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hex (j + K))))
  have hspec : ∀ j : ℕ, IsBorsukApproxSet n (δ (j + K)) ε (V j) ∧
      ∃ (_ : G j ≃g (borsukGraph n ε).induce (V j)),
        0 < m j ∧ ∀ [DecidableRel (G j).Adj],
          (1 - δ (j + K)) * capMeasure n ε * (m j : ℝ) ≤ ((G j).minDegree : ℝ) :=
    fun j ↦ Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hex (j + K))))
  let δ' : ℕ → ℝ := fun j ↦ δ (j + K)
  have hδ'0 : δ' 0 < ε / 3 := by
    have h0 : δ K ≤ c / 2 := div_le_div_of_nonneg_left hc_pos.le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have hc4 : c ≤ ε / 4 := min_le_right _ _
    have hδ'0_eq : δ' 0 = δ K := by simp [δ']
    linarith
  have hδ'_anti : StrictAnti δ' := fun _ _ hij ↦
    strictAnti_borsukDeltaSeq hc_pos (Nat.add_lt_add_right hij K)
  have hδ'_lim : Filter.Tendsto δ' Filter.atTop (𝓝 0) :=
    hδ_lim.comp (Filter.tendsto_add_atTop_nat K)
  refine not_exists_finite_cycleFree_hom_of_borsukApprox_seq hr hδ'0 hδ'_anti hδ'_lim
    (fun j ↦ (hspec j).1) hF_free (fun j ↦ ?_)
  obtain ⟨e_j, _, hdeg_j⟩ := (hspec j).2
  let _ : DecidableRel (G j).Adj := Classical.decRel (G j).Adj
  have hGj_free : (cycleGraph (2 * r + 1)).Free (G j) := fun hcont ↦
    induce_borsukGraph_cycleGraph_free n (by omega : 1 ≤ r) le_rfl (V j)
      (hcont.trans ⟨e_j.toHom, e_j.injective⟩)
  have hα_le : α ≤ (1 - δ (j + K)) * capMeasure n ε := (hK (j + K) (Nat.le_add_left K j)).le
  have hdeg_α : α * (m j : ℝ) ≤ ((G j).minDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg (m j))).trans hdeg_j
  obtain ⟨ψ⟩ := hF_hom (m j) (G j) hGj_free hdeg_α
  exact ⟨ψ.comp e_j.symm.toHom⟩

/-- Spherical-cap lower bound on the homomorphism threshold of odd cycles: for every `r ≥ 2`,
`capMeasure (8 * r ^ 2 - 2) (π / (2r + 1)) ≤ (cycleGraph (2 * r + 1)).homThreshold`. -/
theorem capMeasure_le_homThreshold_cycleGraph {r : ℕ} (hr : 2 ≤ r) :
    capMeasure (8 * r ^ 2 - 2) (Real.pi / (2 * r + 1)) ≤
      (cycleGraph (2 * r + 1)).homThreshold := by
  have _ : Nonempty (Fin (2 * r + 1)) := ⟨⟨0, by omega⟩⟩
  refine le_csInf (SimpleGraph.nonempty_homAdmissibleSet (cycleGraph (2 * r + 1))) ?_
  rintro α ⟨_, hα⟩
  by_contra! hlt
  exact not_isHomAdmissible_cycleGraph_of_lt_capMeasure hr hlt hα

/-- Strict positivity of the homomorphism threshold of odd cycles: for every `r ≥ 2`,
`0 < (cycleGraph (2 * r + 1)).homThreshold`. -/
theorem homThreshold_cycleGraph_pos {r : ℕ} (hr : 2 ≤ r) :
    0 < (cycleGraph (2 * r + 1)).homThreshold :=
  (capMeasure_pos (8 * r ^ 2 - 2) (div_pos Real.pi_pos (by positivity))).trans_le
    (capMeasure_le_homThreshold_cycleGraph hr)

/-! ### 3. Question 7.2 on Exact Spherical-Cap Values (§7.1, lines 1023–1025) -/

/-- Predicate asking whether `δ_hom(C_{2r+1})` equals the spherical cap measure
`capMeasure n (π / (2r + 1))` for some dimension `n : ℕ`. -/
def BorsukCapThresholdQuestion (r : ℕ) : Prop :=
  ∃ n : ℕ, (cycleGraph (2 * r + 1)).homThreshold = capMeasure n (Real.pi / (2 * r + 1))

/-- Definitional unfolding of `BorsukCapThresholdQuestion`. -/
theorem borsukCapThresholdQuestion_def (r : ℕ) :
    BorsukCapThresholdQuestion r =
      (∃ n : ℕ, (cycleGraph (2 * r + 1)).homThreshold = capMeasure n (Real.pi / (2 * r + 1))) :=
  by rfl

/-- Characterization of `BorsukCapThresholdQuestion`. -/
@[simp] theorem borsukCapThresholdQuestion_iff {r : ℕ} :
    BorsukCapThresholdQuestion r ↔
      ∃ n : ℕ, (cycleGraph (2 * r + 1)).homThreshold = capMeasure n (Real.pi / (2 * r + 1)) :=
  Iff.rfl

/-- Predicate asking whether `δ_hom(C_{2r+1})` equals the `(2r - 1)`-dimensional spherical cap
measure `capMeasure (2 * r - 1) (π / (2r + 1))`. -/
def BorsukCapThresholdSharpQuestion (r : ℕ) : Prop :=
  (cycleGraph (2 * r + 1)).homThreshold = capMeasure (2 * r - 1) (Real.pi / (2 * r + 1))

/-- Definitional unfolding of `BorsukCapThresholdSharpQuestion`. -/
theorem borsukCapThresholdSharpQuestion_def (r : ℕ) :
    BorsukCapThresholdSharpQuestion r =
      ((cycleGraph (2 * r + 1)).homThreshold =
        capMeasure (2 * r - 1) (Real.pi / (2 * r + 1))) :=
  by rfl

/-- Characterization of `BorsukCapThresholdSharpQuestion`. -/
@[simp] theorem borsukCapThresholdSharpQuestion_iff {r : ℕ} :
    BorsukCapThresholdSharpQuestion r ↔
      (cycleGraph (2 * r + 1)).homThreshold = capMeasure (2 * r - 1) (Real.pi / (2 * r + 1)) :=
  Iff.rfl

/-- If `BorsukCapThresholdSharpQuestion r` holds, then `BorsukCapThresholdQuestion r` holds with
`n = 2r - 1`. -/
theorem BorsukCapThresholdSharpQuestion.to_borsukCapThresholdQuestion {r : ℕ}
    (h : BorsukCapThresholdSharpQuestion r) : BorsukCapThresholdQuestion r :=
  ⟨2 * r - 1, h⟩

end

end Papers.arxiv_2206_07525
