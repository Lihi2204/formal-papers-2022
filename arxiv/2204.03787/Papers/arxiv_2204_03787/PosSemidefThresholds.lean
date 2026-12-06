module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.JoinSpectra

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Positive Semidefiniteness Thresholds for $RD_\alpha(G)$

This module establishes the positive semidefiniteness threshold theory for the generalized
reciprocal distance matrix $RD_\alpha(G) = \alpha RT(G) + (1 - \alpha) RD(G)$ under standard Lean
axioms, proving monotonicity in $\alpha$, Lipschitz continuity of eigenvalues, existence of the
threshold $\alpha_0 \in (0, 1/2]$ for connected graphs on at least two vertices, the explicit
threshold formula for reciprocal transmission regular graphs, and exact thresholds for complete
bipartite graphs $K_{a, n-a}$ and wheel graphs $W(n)$.

## Main declarations

- **General PSD monotonicity and threshold existence**:
  `Iso.posSemidef_genReciprocalDistMatrix_iff`, `posSemidef_genReciprocalDistMatrix_mono`,
  `posSemidef_genReciprocalDistMatrix_iff_eigenvalues_nonneg`,
  `posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg`,
  `posSemidef_genReciprocalDistMatrix_iff_last_eigenvalue_nonneg`,
  `Connected.not_posSemidef_genReciprocalDistMatrix_zero`,
  `Connected.genReciprocalDistEigenvalues_zero_last_neg`,
  `abs_genReciprocalDistEigenvalues_sub_le`, `continuous_genReciprocalDistEigenvalues`,
  `Connected.exists_posSemidef_threshold_forall`, `Connected.exists_posSemidef_threshold`,
  `Connected.exists_posSemidef_threshold_mem_Icc`,
  `posSemidef_genReciprocalDistMatrix_of_subsingleton`,
  `posSemidef_genReciprocalDistMatrix_fin_one_errata`.
- **Reciprocal transmission regular graphs**:
  `genReciprocalDistMatrix_of_regular`,
  `Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular`,
  `Connected.posSemidef_threshold_of_regular_pos`,
  `Connected.posSemidef_threshold_of_regular_le_half`,
  `Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular_of_nonneg`,
  `Connected.posSemidef_genReciprocalDistMatrix_mem_Icc_iff_of_regular`.
- **Complete bipartite and wheel graphs**:
  `posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff_general`,
  `posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff`,
  `posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_mem_Icc_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelGraph_odd_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_mem_Icc_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelGraph_even_iff`,
  `posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_mem_Icc_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 3
(Lines 434–496): Problem 3.9 (L434–438), Proposition 3.10 (L440–446), Theorem 3.11 (L448–465),
and Theorem 3.12 (L468–495).

## Formalization Notes

- **Trivial one-vertex graph $K_1$ in Problem 3.9 and Proposition 3.10 (L434–446)**:
  For $n = 1$ vertex, $RD_\alpha(K_1) = 0$ is positive semidefinite for all $\alpha \in \mathbb{R}$,
  so $\lambda_{\min}(RD_0(K_1)) = 0$ (not $< 0$), $\alpha_0 = 0 \notin (0, 1/2]$, and the regular
  threshold formula $-\lambda_{\min}(RD(G)) / (k - \lambda_{\min}(RD(G)))$ has denominator $0$
  (`posSemidef_genReciprocalDistMatrix_fin_one_errata`). Accordingly, Problem 3.9 and
  Proposition 3.10 require $n \ge 2$ (`[Nontrivial V]`), while the one-vertex case is recorded
  directly in `posSemidef_genReciprocalDistMatrix_of_subsingleton`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. General Positive Semidefiniteness Criteria, Monotonicity, and Threshold Existence -/

section GeneralThresholds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph isomorphisms preserve positive semidefiniteness of `genReciprocalDistMatrix α`. -/
theorem Iso.posSemidef_genReciprocalDistMatrix_iff {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (α : ℝ) :
    (genReciprocalDistMatrix α G).PosSemidef ↔ (genReciprocalDistMatrix α H).PosSemidef := by
  rw [← reindex_genReciprocalDistMatrix e α, Matrix.reindex_apply]
  exact (Matrix.posSemidef_submatrix_equiv e.symm.toEquiv).symm

/-- Positive semidefiniteness of `RD_α(G)` is monotone in `α` for all `α ≤ β`. -/
theorem posSemidef_genReciprocalDistMatrix_mono {G : SimpleGraph V} {α β : ℝ} (hαβ : α ≤ β)
    (hα : (genReciprocalDistMatrix α G).PosSemidef) :
    (genReciprocalDistMatrix β G).PosSemidef := by
  rw [eq_add_of_sub_eq' (genReciprocalDistMatrix_sub_eq β α G)]
  exact hα.add ((posSemidef_reciprocalLapMatrix G).smul (sub_nonneg.mpr hαβ))

/-- `RD_α(G)` is positive semidefinite iff all its sorted eigenvalues are nonnegative. -/
theorem posSemidef_genReciprocalDistMatrix_iff_eigenvalues_nonneg (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).PosSemidef ↔
      ∀ i : Fin (Fintype.card V), 0 ≤ genReciprocalDistEigenvalues α G i := by
  let hH := isHermitian_genReciprocalDistMatrix α G
  refine ⟨fun hpsd i ↦ ?_, fun hnn ↦ ?_⟩
  · rw [genReciprocalDistEigenvalues_def]; exact hpsd.eigenvalues₀_nonneg i
  · rw [hH.posSemidef_iff_eigenvalues_nonneg]
    intro v
    let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hidx : hH.eigenvalues v = genReciprocalDistEigenvalues α G (eqv.symm v) := by
      rw [genReciprocalDistEigenvalues_def, ← hH.eigenvalues_apply_equivOfCardEq (eqv.symm v),
        eqv.apply_symm_apply]
    exact hidx ▸ hnn (eqv.symm v)

/-- `RD_α(G)` is positive semidefinite iff every eigenvalue in `genReciprocalDistSpectrum α G` is
nonnegative. -/
theorem posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg (α : ℝ) (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).PosSemidef ↔
      ∀ μ ∈ genReciprocalDistSpectrum α G, 0 ≤ μ := by
  rw [posSemidef_genReciprocalDistMatrix_iff_eigenvalues_nonneg,
    genReciprocalDistSpectrum_eq_map_eigenvalues]
  exact ⟨fun h _ hμ ↦ by obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hμ; exact h i,
    fun h i ↦ h _ (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩

/-- On a nonempty vertex type, `RD_α(G)` is positive semidefinite iff its smallest sorted
eigenvalue is nonnegative. -/
theorem posSemidef_genReciprocalDistMatrix_iff_last_eigenvalue_nonneg [Nonempty V] (α : ℝ)
    (G : SimpleGraph V) :
    (genReciprocalDistMatrix α G).PosSemidef ↔
      0 ≤ genReciprocalDistEigenvalues α G
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [posSemidef_genReciprocalDistMatrix_iff_eigenvalues_nonneg]
  exact ⟨fun h ↦ h _, fun hlast i ↦ hlast.trans (genReciprocalDistEigenvalues_antitone α G
    (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))⟩

/-- For a connected graph on at least two vertices, `RD_0(G) = RD(G)` is not positive
semidefinite. -/
theorem Connected.not_posSemidef_genReciprocalDistMatrix_zero [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ¬ (genReciprocalDistMatrix 0 G).PosSemidef := by
  intro hpsd
  have hzero : genReciprocalDistMatrix 0 G = 0 :=
    hpsd.trace_eq_zero_iff.mp (by rw [trace_genReciprocalDistMatrix]; ring)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpos : 0 < genReciprocalDistMatrix 0 G u v := by
    rw [genReciprocalDistMatrix_zero]; exact Connected.reciprocalDistMatrix_pos_of_ne hG huv
  rw [hzero, Matrix.zero_apply] at hpos
  exact hpos.false

/-- For a connected graph on at least two vertices, the smallest eigenvalue of `RD_0(G) = RD(G)`
is strictly negative. -/
theorem Connected.genReciprocalDistEigenvalues_zero_last_neg [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 0 := by
  have hnot := Connected.not_posSemidef_genReciprocalDistMatrix_zero hG
  rw [posSemidef_genReciprocalDistMatrix_iff_last_eigenvalue_nonneg] at hnot
  exact lt_of_not_ge hnot

omit [Fintype V] [DecidableEq V] in
private lemma reciprocalDistMatrix_le_one (G : SimpleGraph V) (u v : V) :
    reciprocalDistMatrix G u v ≤ 1 := by
  rw [reciprocalDistMatrix_apply]
  rcases Nat.eq_zero_or_pos (G.dist u v) with hd | hd
  · simp [hd]
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd)

private lemma abs_reciprocalLapMatrix_apply_le (G : SimpleGraph V) (u v : V) :
    |reciprocalLapMatrix G u v| ≤ (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨u⟩
  by_cases huv : u = v
  · subst huv
    rw [reciprocalLapMatrix_apply_self, abs_of_nonneg (reciprocalTransmission_nonneg G u),
      reciprocalTransmission_def]
    calc ∑ w : V, reciprocalDistMatrix G u w
        ≤ ∑ _w : V, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦ reciprocalDistMatrix_le_one G u w
      _ = (Fintype.card V : ℝ) := by simp
  · rw [reciprocalLapMatrix_apply_ne G huv, abs_neg,
      abs_of_nonneg (reciprocalDistMatrix_nonneg G u v)]
    exact (reciprocalDistMatrix_le_one G u v).trans (Nat.one_le_cast.mpr Fintype.card_pos)

/-- Each sorted eigenvalue `genReciprocalDistEigenvalues α G k` is Lipschitz continuous in `α`. -/
theorem abs_genReciprocalDistEigenvalues_sub_le (G : SimpleGraph V) (α β : ℝ)
    (k : Fin (Fintype.card V)) :
    |genReciprocalDistEigenvalues α G k - genReciprocalDistEigenvalues β G k| ≤
      (Fintype.card V : ℝ) ^ 2 * |α - β| := by
  rw [genReciprocalDistEigenvalues_def, genReciprocalDistEigenvalues_def]
  have hentry : ∀ i j : V,
      ‖genReciprocalDistMatrix α G i j - genReciprocalDistMatrix β G i j‖ ≤
        (Fintype.card V : ℝ) * |α - β| := fun i j ↦ by
    have hsub := congrFun (congrFun (genReciprocalDistMatrix_sub_eq α β G) i) j
    change genReciprocalDistMatrix α G i j - genReciprocalDistMatrix β G i j =
      (α - β) * reciprocalLapMatrix G i j at hsub
    rw [hsub, Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_reciprocalLapMatrix_apply_le G i j) (abs_nonneg _)
  exact ((isHermitian_genReciprocalDistMatrix α G).abs_eigenvalues₀_sub_le_of_entry_le
    (isHermitian_genReciprocalDistMatrix β G) hentry k).trans_eq (by ring)

/-- Each sorted eigenvalue `α ↦ genReciprocalDistEigenvalues α G k` is continuous in `α : ℝ`. -/
theorem continuous_genReciprocalDistEigenvalues (G : SimpleGraph V) (k : Fin (Fintype.card V)) :
    Continuous fun α : ℝ ↦ genReciprocalDistEigenvalues α G k :=
  (LipschitzWith.of_dist_le_mul (K := ⟨(Fintype.card V : ℝ) ^ 2, sq_nonneg _⟩) fun α β ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_genReciprocalDistEigenvalues_sub_le G α β k).continuous

/-- For a connected graph on at least two vertices, there exists `α₀ ∈ (0, 1 / 2]` such that
`RD_α(G)` is positive semidefinite for any `α : ℝ` if and only if `α₀ ≤ α`. -/
theorem Connected.exists_posSemidef_threshold_forall [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
      ∀ α : ℝ, (genReciprocalDistMatrix α G).PosSemidef ↔ α₀ ≤ α := by
  let S : Set ℝ := {α : ℝ | (genReciprocalDistMatrix α G).PosSemidef}
  let idxLast : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hS_closed : IsClosed S := by
    rw [show S = {α : ℝ | 0 ≤ genReciprocalDistEigenvalues α G idxLast} from Set.ext fun α ↦
      posSemidef_genReciprocalDistMatrix_iff_last_eigenvalue_nonneg α G]
    exact isClosed_le continuous_const (continuous_genReciprocalDistEigenvalues G idxLast)
  have hhalf : (1 / 2 : ℝ) ∈ S :=
    posSemidef_genReciprocalDistMatrix_of_half_le (le_refl (1 / 2 : ℝ)) G
  have hzero_not : (0 : ℝ) ∉ S := Connected.not_posSemidef_genReciprocalDistMatrix_zero hG
  have h0lb : ∀ α ∈ S, 0 ≤ α := fun α hα ↦ by_contra fun hlt ↦
    hzero_not (posSemidef_genReciprocalDistMatrix_mono (not_le.mp hlt).le hα)
  have hbdd : BddBelow S := ⟨0, h0lb⟩
  let α₀ : ℝ := sInf S
  have hα₀_mem : α₀ ∈ S := hS_closed.csInf_mem ⟨1 / 2, hhalf⟩ hbdd
  refine ⟨α₀, lt_of_le_of_ne (le_csInf ⟨1 / 2, hhalf⟩ h0lb) fun heq ↦ hzero_not (heq ▸ hα₀_mem),
    csInf_le hbdd hhalf, fun α ↦ ⟨fun hα ↦ csInf_le hbdd hα, fun hle ↦
      posSemidef_genReciprocalDistMatrix_mono hle hα₀_mem⟩⟩

/-- For a connected graph on at least two vertices, there exists `α₀ ∈ (0, 1 / 2]` such that for
`α ∈ [0, 1]`, `RD_α(G)` is positive semidefinite if and only if `α₀ ≤ α`. -/
theorem Connected.exists_posSemidef_threshold [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, (genReciprocalDistMatrix α G).PosSemidef ↔ α₀ ≤ α :=
  let ⟨α₀, hpos, hhalf, hiff⟩ := Connected.exists_posSemidef_threshold_forall hG
  ⟨α₀, hpos, hhalf, fun α _ ↦ hiff α⟩

/-- Interval version of `Connected.exists_posSemidef_threshold`: `RD_α(G)` is positive
semidefinite for `α ∈ [0, 1]` iff `α ∈ [α₀, 1]`. -/
theorem Connected.exists_posSemidef_threshold_mem_Icc [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, (genReciprocalDistMatrix α G).PosSemidef ↔ α ∈ Set.Icc α₀ 1 :=
  let ⟨α₀, hpos, hhalf, hiff⟩ := Connected.exists_posSemidef_threshold_forall hG
  ⟨α₀, hpos, hhalf, fun α hα ↦ (hiff α).trans ⟨fun h ↦ ⟨h, hα.2⟩, fun h ↦ h.1⟩⟩

/-- On any subsingleton vertex type (`|V| ≤ 1`), `RD_α(G) = 0` is positive semidefinite for all
`α : ℝ`. -/
theorem posSemidef_genReciprocalDistMatrix_of_subsingleton [Subsingleton V] (α : ℝ)
    (G : SimpleGraph V) : (genReciprocalDistMatrix α G).PosSemidef := by
  have h0 : genReciprocalDistMatrix α G = 0 := by
    ext u v
    rw [Subsingleton.elim v u, genReciprocalDistMatrix_apply_self,
      reciprocalTransmission_eq_zero_of_subsingleton G u, mul_zero, Matrix.zero_apply]
  rw [h0]
  exact Matrix.PosSemidef.zero

/-- **One-vertex boundary witness for Problem 3.9 and Proposition 3.10**: on `K_1`
(`⊥ : SimpleGraph (Fin 1)`), the graph is connected and `0`-reciprocal transmission regular, yet
`RD_α(K_1) = 0` is positive semidefinite for every `α : ℝ` (so `λ_min(RD(K_1)) = 0` is not
strictly negative and no positive threshold `α₀ ∈ (0, 1 / 2]` exists). -/
theorem posSemidef_genReciprocalDistMatrix_fin_one_errata :
    let G : SimpleGraph (Fin 1) := ⊥
    G.Connected ∧
      IsReciprocalTransmissionRegular G 0 ∧
      (∀ α : ℝ, (genReciprocalDistMatrix α G).PosSemidef) ∧
      ¬ ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1, (genReciprocalDistMatrix α G).PosSemidef ↔ α₀ ≤ α := by
  intro G
  refine ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩,
    (isReciprocalTransmissionRegular_iff G 0).mpr
      fun v ↦ reciprocalTransmission_eq_zero_of_subsingleton G v,
    fun α ↦ posSemidef_genReciprocalDistMatrix_of_subsingleton α G, ?_⟩
  rintro ⟨α₀, hpos, _, hiff⟩
  have h0 := (hiff 0 ⟨le_rfl, zero_le_one⟩).mp
    (posSemidef_genReciprocalDistMatrix_of_subsingleton 0 G)
  linarith

end GeneralThresholds

/-! ### 2. Thresholds for Reciprocal Transmission Regular Graphs -/

section RegularGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a `k`-reciprocal transmission regular graph `G`,
`RD_α(G) = (α * k) • 1 + (1 - α) • RD(G)`. -/
theorem genReciprocalDistMatrix_of_regular {G : SimpleGraph V} {k : ℝ}
    (hreg : IsReciprocalTransmissionRegular G k) (α : ℝ) :
    genReciprocalDistMatrix α G =
      (α * k) • (1 : Matrix V V ℝ) + (1 - α) • reciprocalDistMatrix G := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [(isReciprocalTransmissionRegular_iff G k).mp hreg u]
  · simp [huv]

private lemma isSymm_minEigenvalue_eq_last [Nonempty V] {A : Matrix V V ℝ} (hS : A.IsSymm) :
    hS.minEigenvalue =
      (Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := Matrix.isHermitian_iff_isSymm.mpr hS
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [Matrix.IsSymm.minEigenvalue_def, show
    @Matrix.IsHermitian.eigenvalues _ _ _ _ A (Classical.decEq V) hH =
      @Matrix.IsHermitian.eigenvalues _ _ _ _ A ‹DecidableEq V› hH by
      have hd : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; subst hd; rfl]
  refine IsLeast.csInf_eq ⟨⟨eqv ⟨Fintype.card V - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, hH.eigenvalues_apply_equivOfCardEq _⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [show hH.eigenvalues j = hH.eigenvalues₀ (eqv.symm j) by
    rw [← hH.eigenvalues_apply_equivOfCardEq (eqv.symm j), eqv.apply_symm_apply]]
  exact hH.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt (eqv.symm j).isLt))

/-- For a connected `k`-reciprocal transmission regular graph `G` on at least two vertices,
`RD_α(G)` is positive semidefinite iff `-λ_min(RD(G)) / (k - λ_min(RD(G))) ≤ α`. -/
theorem Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hreg : IsReciprocalTransmissionRegular G k)
    (α : ℝ) :
    let lamMin := genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (genReciprocalDistMatrix α G).PosSemidef ↔ (-lamMin) / (k - lamMin) ≤ α := by
  intro lamMin
  have hk_pos : 0 < k := by
    obtain ⟨v₀⟩ := hG.nonempty
    rw [← (isReciprocalTransmissionRegular_iff G k).mp hreg v₀]
    exact Connected.reciprocalTransmission_pos hG v₀
  have hlam_neg : lamMin < 0 := Connected.genReciprocalDistEigenvalues_zero_last_neg hG
  have hden_pos : 0 < k - lamMin := by linarith
  have hsymm0 : (genReciprocalDistMatrix 0 G).IsSymm := isSymm_genReciprocalDistMatrix 0 G
  have hmin_eq : hsymm0.minEigenvalue = lamMin := by
    rw [isSymm_minEigenvalue_eq_last hsymm0, ← genReciprocalDistEigenvalues_def]
  rcases le_or_gt 1 α with hα1 | hα1
  · exact iff_of_true (posSemidef_genReciprocalDistMatrix_of_half_le (by linarith) G)
      (((div_lt_one hden_pos).mpr (by linarith)).le.trans hα1)
  · have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    have hmat := genReciprocalDistMatrix_of_regular hreg α
    rw [← genReciprocalDistMatrix_zero] at hmat
    refine ⟨fun hpsd ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨v, hv1, heig⟩ := hsymm0.exists_unit_eigenvector_minEigenvalue
      rw [hmin_eq] at heig
      have hnonneg : 0 ≤ v ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ v) := by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
      have hquad : v ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ v) = (k - lamMin) * α + lamMin := by
        rw [hmat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          heig, dotProduct_smul, smul_eq_mul, hv1]; ring
      rw [hquad] at hnonneg; exact (div_le_iff₀ hden_pos).mpr (by linarith)
    · have hcomb : 0 ≤ α * k + (1 - α) * lamMin := by
        have := (div_le_iff₀ hden_pos).mp hle; linarith
      refine .of_dotProduct_mulVec_nonneg (isHermitian_genReciprocalDistMatrix α G) fun x ↦ ?_
      have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hray : lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (genReciprocalDistMatrix 0 G *ᵥ x) := by
        rw [← hmin_eq]; exact hsymm0.minEigenvalue_mul_dotProduct_le x
      have hquad : x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
          α * k * (x ⬝ᵥ x) + (1 - α) * (x ⬝ᵥ (genReciprocalDistMatrix 0 G *ᵥ x)) := by
        rw [hmat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [star_trivial, hquad]; exact (mul_nonneg hcomb hx_nn).trans (by nlinarith)

/-- Positivity of the positive-semidefiniteness threshold `-λ_min(RD(G)) / (k - λ_min(RD(G)))` for
a connected `k`-reciprocal transmission regular graph on at least two vertices. -/
theorem Connected.posSemidef_threshold_of_regular_pos [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℝ} (hreg : IsReciprocalTransmissionRegular G k) :
    let lamMin := genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    0 < (-lamMin) / (k - lamMin) := by
  intro lamMin; obtain ⟨v₀⟩ := hG.nonempty
  have hk_pos : 0 < k := by
    rw [← (isReciprocalTransmissionRegular_iff G k).mp hreg v₀]
    exact Connected.reciprocalTransmission_pos hG v₀
  have hlam := Connected.genReciprocalDistEigenvalues_zero_last_neg hG
  exact div_pos (neg_pos.mpr hlam) (by linarith)

/-- Upper bound `≤ 1 / 2` on the positive-semidefiniteness threshold
`-λ_min(RD(G)) / (k - λ_min(RD(G)))` for a connected `k`-reciprocal transmission regular graph on
at least two vertices. -/
theorem Connected.posSemidef_threshold_of_regular_le_half [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℝ} (hreg : IsReciprocalTransmissionRegular G k) :
    let lamMin := genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (-lamMin) / (k - lamMin) ≤ 1 / 2 :=
  (Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular hG hreg (1 / 2)).mp
    (posSemidef_genReciprocalDistMatrix_of_half_le (le_refl (1 / 2 : ℝ)) G)

/-- Nonnegative-`α` specialization of `Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular`
for connected `k`-reciprocal transmission regular graphs on at least two vertices. -/
theorem Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular_of_nonneg [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hreg : IsReciprocalTransmissionRegular G k)
    {α : ℝ} (_hα : 0 ≤ α) :
    let lamMin := genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (genReciprocalDistMatrix α G).PosSemidef ↔ (-lamMin) / (k - lamMin) ≤ α :=
  Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular hG hreg α

/-- Interval characterization of positive semidefiniteness for a connected `k`-reciprocal
transmission regular graph on at least two vertices (`α ≤ 1`). -/
theorem Connected.posSemidef_genReciprocalDistMatrix_mem_Icc_iff_of_regular [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hreg : IsReciprocalTransmissionRegular G k)
    {α : ℝ} (hα : α ≤ 1) :
    let lamMin := genReciprocalDistEigenvalues 0 G
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (genReciprocalDistMatrix α G).PosSemidef ↔ α ∈ Set.Icc ((-lamMin) / (k - lamMin)) 1 := by
  intro lamMin; have h := Connected.posSemidef_genReciprocalDistMatrix_iff_of_regular hG hreg α
  dsimp only at h; rw [h]; exact ⟨fun h' ↦ ⟨h', hα⟩, fun h' ↦ h'.1⟩

end RegularGraphs

/-! ### 3. Thresholds for Complete Bipartite Graphs $K_{a, n-a}$ -/

section CompleteBipartiteThresholds

private lemma completeBipartite_quad_prod (a b β : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let n : ℝ := a + b
    let rad : ℝ := (β - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - β) ^ 2 * a * b
    let μ₁ : ℝ := ((β + 1 / 2) * n - 1 + Real.sqrt rad) / 2
    let μ₂ : ℝ := ((β + 1 / 2) * n - 1 - Real.sqrt rad) / 2
    4 * (μ₁ * μ₂) = (2 * n * (n - 1) + 4 * a * b) * β - (n - 1 + 3 * a * b) := by
  intro n rad μ₁ μ₂
  have hsq : Real.sqrt rad ^ 2 = rad := Real.sq_sqrt (by dsimp [rad]; positivity)
  rw [show 4 * (μ₁ * μ₂) = ((β + 1 / 2) * n - 1) ^ 2 - Real.sqrt rad ^ 2 by dsimp [μ₁, μ₂]; ring,
    hsq]; dsimp [rad, n]; ring

/-- For `completeBipartiteGraph V₁ V₂` with `1 ≤ |V₁| ≤ |V₂|` and `4 ≤ |V₁| + |V₂|`,
`RD_α(K_{a,b})` is positive semidefinite iff `α₀ ≤ α`, where
`α₀ = (n - 1 + 3 a b) / (2 n (n - 1) + 4 a b)`. -/
theorem posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff_general
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (ha1 : 1 ≤ Fintype.card V₁) (hab : Fintype.card V₁ ≤ Fintype.card V₂)
    (hn : 4 ≤ Fintype.card V₁ + Fintype.card V₂) (α : ℝ) :
    let a : ℝ := Fintype.card V₁
    let b : ℝ := Fintype.card V₂
    let n : ℝ := a + b
    let α₀ : ℝ := (n - 1 + 3 * a * b) / (2 * n * (n - 1) + 4 * a * b)
    (genReciprocalDistMatrix α (completeBipartiteGraph V₁ V₂)).PosSemidef ↔ α₀ ≤ α := by
  intro a b n α₀
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  have ha_ge1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha1
  have hab_real : a ≤ b := Nat.cast_le.mpr hab
  have hb_ge2 : (2 : ℝ) ≤ b := Nat.ofNat_le_cast.mpr (by omega)
  have hn_ge4 : (4 : ℝ) ≤ n := by dsimp [n, a, b]; exact_mod_cast hn
  have hden_pos : 0 < 2 * n * (n - 1) + 4 * a * b := by nlinarith
  have hα₀_pos : 0 < α₀ := div_pos (by nlinarith) hden_pos
  have hpsd_at : (genReciprocalDistMatrix α₀ (completeBipartiteGraph V₁ V₂)).PosSemidef := by
    rw [posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg]
    have hspec := genReciprocalDistSpectrum_completeBipartiteGraph (V₁ := V₁) (V₂ := V₂) α₀
    dsimp only at hspec; rw [hspec]
    intro μ hμ; simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_replicate] at hμ
    set rad : ℝ := (α₀ - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α₀) ^ 2 * a * b
    set μ₁ : ℝ := ((α₀ + 1 / 2) * n - 1 + Real.sqrt rad) / 2
    set μ₂ : ℝ := ((α₀ + 1 / 2) * n - 1 - Real.sqrt rad) / 2
    have hle_μ : μ₂ ≤ μ₁ := by dsimp [μ₁, μ₂]; linarith [Real.sqrt_nonneg rad]
    have hsum_pos : 0 < μ₁ + μ₂ := by
      rw [show μ₁ + μ₂ = (α₀ + 1 / 2) * n - 1 by dsimp [μ₁, μ₂]; ring]; nlinarith
    have h4 := completeBipartite_quad_prod a b α₀ (by linarith) (by linarith)
    change 4 * (μ₁ * μ₂) = (2 * n * (n - 1) + 4 * a * b) * α₀ - (n - 1 + 3 * a * b) at h4
    have hval : (2 * n * (n - 1) + 4 * a * b) * α₀ - (n - 1 + 3 * a * b) = 0 := by
      dsimp [α₀]; field_simp [hden_pos.ne']; ring
    have hμ₂_nn : 0 ≤ μ₂ := by nlinarith
    have hφ₂_pos : 0 < (α₀ * (n + a) - 1) / 2 := by
      have hdiff : (n - 1 + 3 * a * b) * (n + a) - (2 * n * (n - 1) + 4 * a * b) =
          b * (a * (3 * n + 3 * a - 4) - (n - 1)) := by dsimp [n]; ring
      have hlin : 1 * (3 * n + 3 * 1 - 4) ≤ a * (3 * n + 3 * a - 4) :=
        mul_le_mul ha_ge1 (by linarith) (by linarith) (by linarith)
      have h1lt : 1 < α₀ * (n + a) := by
        dsimp [α₀]; rw [div_mul_eq_mul_div, one_lt_div hden_pos]; nlinarith
      linarith
    have hφ₁_pos : 0 < (α₀ * (n + b) - 1) / 2 := by
      have : α₀ * (n + a) ≤ α₀ * (n + b) := mul_le_mul_of_nonneg_left (by linarith) hα₀_pos.le
      linarith
    rcases hμ with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hμ₂_nn.trans hle_μ
    · exact hμ₂_nn
    · exact hφ₁_pos.le
    · exact hφ₂_pos.le
  refine ⟨fun hpsd ↦ ?_, fun hle ↦ posSemidef_genReciprocalDistMatrix_mono hle hpsd_at⟩
  by_contra hlt; have hlt' : α < α₀ := not_le.mp hlt
  have hspec := genReciprocalDistSpectrum_completeBipartiteGraph (V₁ := V₁) (V₂ := V₂) α
  dsimp only at hspec
  set rad : ℝ := (α - 1 / 2) ^ 2 * (a - b) ^ 2 + 4 * (1 - α) ^ 2 * a * b
  set μ₁ : ℝ := ((α + 1 / 2) * n - 1 + Real.sqrt rad) / 2
  set μ₂ : ℝ := ((α + 1 / 2) * n - 1 - Real.sqrt rad) / 2
  have hμ₂_nn : 0 ≤ μ₂ :=
    (posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg α _).mp hpsd μ₂ <| by
      rw [hspec]; exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons_self _ _))
  have hle_μ : μ₂ ≤ μ₁ := by dsimp [μ₁, μ₂]; linarith [Real.sqrt_nonneg rad]
  have h4 := completeBipartite_quad_prod a b α (by linarith) (by linarith)
  change 4 * (μ₁ * μ₂) = (2 * n * (n - 1) + 4 * a * b) * α - (n - 1 + 3 * a * b) at h4
  have hmul_lt : (2 * n * (n - 1) + 4 * a * b) * α < n - 1 + 3 * a * b := by
    have := mul_lt_mul_of_pos_left hlt' hden_pos
    have hcancel : (2 * n * (n - 1) + 4 * a * b) * α₀ = n - 1 + 3 * a * b := by
      dsimp [α₀]; field_simp [hden_pos.ne']
    linarith
  exact (not_le_of_gt (by linarith : μ₁ * μ₂ < 0)) (mul_nonneg (hμ₂_nn.trans hle_μ) hμ₂_nn)

/-- For `K_{a, n - a}` with `4 ≤ n` and `1 ≤ a ≤ n / 2`, `RD_α(K_{a, n - a})` is positive
semidefinite iff `(n - 1 + 3 a (n - a)) / (2 n (n - 1) + 4 a (n - a)) ≤ α`. -/
theorem posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff {n a : ℕ} (hn : 4 ≤ n)
    (ha1 : 1 ≤ a) (ha_le : a ≤ n / 2) (α : ℝ) :
    let α₀ : ℝ :=
      ((n : ℝ) - 1 + 3 * (a : ℝ) * ((n : ℝ) - (a : ℝ))) /
        (2 * (n : ℝ) * ((n : ℝ) - 1) + 4 * (a : ℝ) * ((n : ℝ) - (a : ℝ)))
    (genReciprocalDistMatrix α (completeBipartiteGraph (Fin a) (Fin (n - a)))).PosSemidef ↔
      α₀ ≤ α := by
  have hgen := posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff_general
    (V₁ := Fin a) (V₂ := Fin (n - a)) (by simp [ha1]) (by simp; omega) (by simp; omega) α
  have hsub : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub (by omega)
  dsimp only at hgen ⊢; simp only [Fintype.card_fin, hsub] at hgen
  rwa [show (((a : ℝ) + ((n : ℝ) - (a : ℝ)) - 1 + 3 * (a : ℝ) * ((n : ℝ) - (a : ℝ))) /
      (2 * ((a : ℝ) + ((n : ℝ) - (a : ℝ))) * (((a : ℝ) + ((n : ℝ) - (a : ℝ))) - 1) +
        4 * (a : ℝ) * ((n : ℝ) - (a : ℝ)))) =
      ((n : ℝ) - 1 + 3 * (a : ℝ) * ((n : ℝ) - (a : ℝ))) /
        (2 * (n : ℝ) * ((n : ℝ) - 1) + 4 * (a : ℝ) * ((n : ℝ) - (a : ℝ))) by ring] at hgen

/-- Interval characterization of positive semidefiniteness for `K_{a, n - a}` (`α ≤ 1`). -/
theorem posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_mem_Icc_iff {n a : ℕ}
    (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha_le : a ≤ n / 2) {α : ℝ} (hα : α ≤ 1) :
    let α₀ : ℝ :=
      ((n : ℝ) - 1 + 3 * (a : ℝ) * ((n : ℝ) - (a : ℝ))) /
        (2 * (n : ℝ) * ((n : ℝ) - 1) + 4 * (a : ℝ) * ((n : ℝ) - (a : ℝ)))
    (genReciprocalDistMatrix α (completeBipartiteGraph (Fin a) (Fin (n - a)))).PosSemidef ↔
      α ∈ Set.Icc α₀ 1 := by
  intro α₀; have h := posSemidef_genReciprocalDistMatrix_completeBipartiteGraph_iff hn ha1 ha_le α
  dsimp only at h; rw [h]; exact ⟨fun h' ↦ ⟨h', hα⟩, fun h' ↦ h'.1⟩

end CompleteBipartiteThresholds

/-! ### 4. Thresholds for Wheel Graphs $W(n)$ -/

section WheelGraphThresholds

private lemma wheel_quadratic_eigenvalues_nonneg {n : ℕ} (hn : 4 ≤ n) {α : ℝ}
    (hα : 2 / ((n : ℝ) + 4) ≤ α) :
    let rad : ℝ := (α * ((n : ℝ) - 2) - (n : ℝ) / 2) ^ 2 + 4 * (1 - α) ^ 2 * ((n : ℝ) - 1)
    0 ≤ ((α + 1 / 2) * (n : ℝ) - Real.sqrt rad) / 2 ∧
      0 ≤ ((α + 1 / 2) * (n : ℝ) + Real.sqrt rad) / 2 := by
  intro rad
  set μ₁ : ℝ := ((α + 1 / 2) * (n : ℝ) + Real.sqrt rad) / 2
  set μ₂ : ℝ := ((α + 1 / 2) * (n : ℝ) - Real.sqrt rad) / 2
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos two_pos (by linarith)) hα
  have hsum_pos : 0 < μ₁ + μ₂ := by
    rw [show μ₁ + μ₂ = (α + 1 / 2) * (n : ℝ) by dsimp [μ₁, μ₂]; ring]; positivity
  have hle : μ₂ ≤ μ₁ := by dsimp [μ₁, μ₂]; linarith [Real.sqrt_nonneg rad]
  have hrad_nn : 0 ≤ rad := by dsimp [rad]; nlinarith
  have h4 : 4 * (μ₁ * μ₂) = 2 * ((n : ℝ) - 1) * (((n : ℝ) + 4) * α - 2) := by
    rw [show 4 * (μ₁ * μ₂) = ((α + 1 / 2) * (n : ℝ)) ^ 2 - Real.sqrt rad ^ 2 by
      dsimp [μ₁, μ₂]; ring, Real.sq_sqrt hrad_nn]; dsimp [rad]; ring
  have hlin : 0 ≤ ((n : ℝ) + 4) * α - 2 := by
    linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 4)).mp hα]
  have hμ₂_nn : 0 ≤ μ₂ := by nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1) hlin]
  exact ⟨hμ₂_nn, hμ₂_nn.trans hle⟩

private lemma wheelJoinGraph_posSemidef_iff_of_cos_min {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc_le : c ≤ -1 / 2)
    (hcos_ge : ∀ j ∈ Finset.Icc 1 (n - 2),
      c ≤ Real.cos (2 * (j : ℝ) * Real.pi / ((n : ℝ) - 1)))
    (hcos_hit : ∃ j₀ ∈ Finset.Icc 1 (n - 2),
      Real.cos (2 * (j₀ : ℝ) * Real.pi / ((n : ℝ) - 1)) = c) (α : ℝ) :
    (genReciprocalDistMatrix α (wheelJoinGraph n)).PosSemidef ↔
      (1 - 2 * c) / ((n : ℝ) + 3 - 2 * c) ≤ α := by
  let α₀ : ℝ := (1 - 2 * c) / ((n : ℝ) + 3 - 2 * c)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden_pos : 0 < (n : ℝ) + 3 - 2 * c := by linarith
  have hα₀_le1 : α₀ ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hα₀_ge_quad : 2 / ((n : ℝ) + 4) ≤ α₀ := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith
  have hcancel : ((n : ℝ) + 3 - 2 * c) * α₀ = 1 - 2 * c := by
    dsimp [α₀]; field_simp [hden_pos.ne']
  have hpsd_at : (genReciprocalDistMatrix α₀ (wheelJoinGraph n)).PosSemidef := by
    rw [posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg]
    have hspec := genReciprocalDistSpectrum_wheelJoinGraph hn α₀
    dsimp only at hspec; rw [hspec]
    intro μ hμ; simp only [Multiset.mem_cons, Multiset.mem_map, Finset.mem_val] at hμ
    obtain ⟨hμ₂, hμ₁⟩ := wheel_quadratic_eigenvalues_nonneg hn hα₀_ge_quad
    rcases hμ with rfl | rfl | ⟨j, hj, rfl⟩
    · exact hμ₁
    · exact hμ₂
    · have hcos := hcos_ge j hj; have h1mα : 0 ≤ 1 - α₀ := sub_nonneg.mpr hα₀_le1
      nlinarith
  refine ⟨fun hpsd ↦ ?_, fun hle ↦ posSemidef_genReciprocalDistMatrix_mono hle hpsd_at⟩
  by_contra hlt; have hlt' : α < α₀ := not_le.mp hlt
  obtain ⟨j₀, hj₀, hcos_j₀⟩ := hcos_hit
  have hspec := genReciprocalDistSpectrum_wheelJoinGraph hn α; dsimp only at hspec
  set ev : ℝ := (α * ((n : ℝ) + 3) - 1 +
    2 * (1 - α) * Real.cos (2 * (j₀ : ℝ) * Real.pi / ((n : ℝ) - 1))) / 2
  have hev_nn : 0 ≤ ev :=
    (posSemidef_genReciprocalDistMatrix_iff_mem_spectrum_nonneg α _).mp hpsd ev <| by
      rw [hspec]; exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons.mpr (Or.inr
        (Multiset.mem_map.mpr ⟨j₀, Finset.mem_val.mpr hj₀, rfl⟩))))
  dsimp [ev] at hev_nn; rw [hcos_j₀] at hev_nn
  linarith [mul_lt_mul_of_pos_left hlt' hden_pos]

private lemma cos_two_mul_pi_div_odd_bounds {k : ℕ} (hk : 1 ≤ k) :
    Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) ≤ -1 / 2 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  let θ : ℝ := 2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)
  have hden_pos : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hlow : 2 * Real.pi / 3 ≤ θ := by
    dsimp [θ]; rw [div_le_div_iff₀ zero_lt_three hden_pos]; nlinarith [Real.pi_pos]
  have hle_pi : θ ≤ Real.pi := (div_le_iff₀ hden_pos).mpr (by nlinarith [Real.pi_pos])
  rw [← show Real.cos (2 * Real.pi / 3) = -1 / 2 by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring]
  exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨(by positivity : (0 : ℝ) ≤ 2 * Real.pi / 3).trans hlow, hle_pi⟩ hlow

private lemma cos_two_mul_pi_div_odd_le {k j : ℕ} (hj : j ∈ Finset.Icc 1 (2 * k)) :
    Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) ≤
      Real.cos (2 * (j : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) := by
  have hj_le : j ≤ 2 * k := (Finset.mem_Icc.mp hj).2
  have hden_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  have hθk_mem : 2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, (div_le_iff₀ hden_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hmono : ∀ m : ℕ, m ≤ k → Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) ≤
      Real.cos (2 * (m : ℝ) * Real.pi / (2 * (k : ℝ) + 1)) := fun m hm ↦ by
    have hm' : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
    have hθm : 2 * (m : ℝ) * Real.pi / (2 * (k : ℝ) + 1) ≤
        2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
        hden_pos.le
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hθm.trans hθk_mem.2⟩ hθk_mem hθm
  rcases le_or_gt j k with hjk | hjk
  · exact hmono j hjk
  · have hj'_real : ((2 * k + 1 - j : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have harg : 2 * (j : ℝ) * Real.pi / (2 * (k : ℝ) + 1) =
        2 * Real.pi - 2 * ((2 * k + 1 - j : ℕ) : ℝ) * Real.pi / (2 * (k : ℝ) + 1) := by
      rw [hj'_real]; field_simp [hden_pos.ne']; ring
    rw [harg, Real.cos_two_pi_sub]
    exact hmono (2 * k + 1 - j) (by omega)

/-- For odd wheel order `n = 2 * k + 1` with `2 ≤ k`, `RD_α(W(n))` on `wheelJoinGraph (2 * k + 1)`
is positive semidefinite iff `3 / (n + 5) ≤ α`. -/
theorem posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_iff {k : ℕ} (hk : 2 ≤ k)
    (α : ℝ) :
    (genReciprocalDistMatrix α (wheelJoinGraph (2 * k + 1))).PosSemidef ↔
      (3 : ℝ) / ((2 * k + 1 : ℝ) + 5) ≤ α := by
  have hcos_hit : Real.cos (2 * (k : ℝ) * Real.pi / (((2 * k + 1 : ℕ) : ℝ) - 1)) = -1 := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 2 * (k : ℝ) * Real.pi / (((2 * k + 1 : ℕ) : ℝ) - 1) = Real.pi by
      push_cast; field_simp [hk_ne]; ring, Real.cos_pi]
  have hmain := wheelJoinGraph_posSemidef_iff_of_cos_min (by omega : 4 ≤ 2 * k + 1) (c := -1)
    (by norm_num) (fun j _ ↦ Real.neg_one_le_cos _)
    ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcos_hit⟩ α
  rwa [show (1 - 2 * (-1 : ℝ)) / (((2 * k + 1 : ℕ) : ℝ) + 3 - 2 * (-1)) =
      (3 : ℝ) / ((2 * k + 1 : ℝ) + 5) by push_cast; ring] at hmain

/-- For odd wheel order `n = 2 * k + 1` with `2 ≤ k`, `RD_α(SimpleGraph.wheelGraph (2 * k))` is
positive semidefinite iff `3 / ((2 * k + 1) + 5) ≤ α`. -/
theorem posSemidef_genReciprocalDistMatrix_wheelGraph_odd_iff {k : ℕ} (hk : 2 ≤ k) (α : ℝ) :
    (genReciprocalDistMatrix α (SimpleGraph.wheelGraph (2 * k))).PosSemidef ↔
      (3 : ℝ) / ((2 * k + 1 : ℝ) + 5) ≤ α := by
  rw [show 2 * k = (2 * k + 1) - 1 by omega, ← Iso.posSemidef_genReciprocalDistMatrix_iff
    (wheelJoinGraphIsoWheelGraph (2 * k + 1)) α]
  exact posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_iff hk α

/-- Interval characterization of positive semidefiniteness for odd-order wheel graphs (`α ≤ 1`). -/
theorem posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_mem_Icc_iff {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα : α ≤ 1) :
    (genReciprocalDistMatrix α (wheelJoinGraph (2 * k + 1))).PosSemidef ↔
      α ∈ Set.Icc ((3 : ℝ) / ((2 * k + 1 : ℝ) + 5)) 1 := by
  rw [posSemidef_genReciprocalDistMatrix_wheelJoinGraph_odd_iff hk α]
  exact ⟨fun h ↦ ⟨h, hα⟩, fun h ↦ h.1⟩

/-- For even wheel order `n = 2 * k + 2` with `1 ≤ k`, `RD_α(W(n))` on `wheelJoinGraph (2 * k + 2)`
is positive semidefinite iff `(1 - 2 cos(2 k π / (2 k + 1))) / (n + 3 -
2 cos(2 k π / (2 k + 1))) ≤ α`. -/
theorem posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_iff {k : ℕ} (hk : 1 ≤ k)
    (α : ℝ) :
    let c : ℝ := Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))
    let α₀ : ℝ := (1 - 2 * c) / ((2 * k + 2 : ℝ) + 3 - 2 * c)
    (genReciprocalDistMatrix α (wheelJoinGraph (2 * k + 2))).PosSemidef ↔ α₀ ≤ α := by
  intro c α₀
  have hden : (((2 * k + 2 : ℕ) : ℝ) - 1) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hcos_ge : ∀ j ∈ Finset.Icc 1 ((2 * k + 2) - 2),
      c ≤ Real.cos (2 * (j : ℝ) * Real.pi / (((2 * k + 2 : ℕ) : ℝ) - 1)) := fun j hj ↦ by
    rw [hden]; exact cos_two_mul_pi_div_odd_le (by simpa using hj)
  have hcos_hit : Real.cos (2 * (k : ℝ) * Real.pi / (((2 * k + 2 : ℕ) : ℝ) - 1)) = c := by
    rw [hden]
  have hmain := wheelJoinGraph_posSemidef_iff_of_cos_min (by omega : 4 ≤ 2 * k + 2)
    (cos_two_mul_pi_div_odd_bounds hk) hcos_ge
    ⟨k, Finset.mem_Icc.mpr ⟨hk, by omega⟩, hcos_hit⟩ α
  rwa [show (1 - 2 * c) / (((2 * k + 2 : ℕ) : ℝ) + 3 - 2 * c) = α₀ by
    dsimp [α₀]; push_cast; ring] at hmain

/-- For even wheel order `n = 2 * k + 2` with `1 ≤ k`, `RD_α(SimpleGraph.wheelGraph (2 * k + 1))`
is positive semidefinite iff `(1 - 2 cos(2 k π / (2 k + 1))) / (n + 3 -
2 cos(2 k π / (2 k + 1))) ≤ α`. -/
theorem posSemidef_genReciprocalDistMatrix_wheelGraph_even_iff {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    let c : ℝ := Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))
    let α₀ : ℝ := (1 - 2 * c) / ((2 * k + 2 : ℝ) + 3 - 2 * c)
    (genReciprocalDistMatrix α (SimpleGraph.wheelGraph (2 * k + 1))).PosSemidef ↔ α₀ ≤ α := by
  rw [show 2 * k + 1 = (2 * k + 2) - 1 by omega, ← Iso.posSemidef_genReciprocalDistMatrix_iff
    (wheelJoinGraphIsoWheelGraph (2 * k + 2)) α]
  exact posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_iff hk α

/-- Interval characterization of positive semidefiniteness for even-order wheel graphs (`α ≤ 1`). -/
theorem posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_mem_Icc_iff {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : α ≤ 1) :
    let c : ℝ := Real.cos (2 * (k : ℝ) * Real.pi / (2 * (k : ℝ) + 1))
    let α₀ : ℝ := (1 - 2 * c) / ((2 * k + 2 : ℝ) + 3 - 2 * c)
    (genReciprocalDistMatrix α (wheelJoinGraph (2 * k + 2))).PosSemidef ↔
      α ∈ Set.Icc α₀ 1 := by
  intro c α₀
  have h := posSemidef_genReciprocalDistMatrix_wheelJoinGraph_even_iff hk α
  dsimp only at h; rw [h]; exact ⟨fun h' ↦ ⟨h', hα⟩, fun h' ↦ h'.1⟩

end WheelGraphThresholds

end Papers.arxiv_2204_03787
