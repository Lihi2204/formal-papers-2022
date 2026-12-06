module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2201_12301.CharacteristicSets
public import Papers.arxiv_2201_12301.ChebyshevHaar
public import Papers.arxiv_2201_12301.Defs
public import Papers.arxiv_2201_12301.Equidistant
public import Papers.arxiv_2201_12301.Optimality

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Closed

/-!
# Low-Rank Chebyshev Approximation of Matrices

Formalizes Sections 2 and 5 of `arXiv:2201.12301` (`main.tex`,
lines 254–263 and 956–988): `exists_bestLowRankApprox`, `simple_necessary_condition`,
`exists_row_alternance_of_global_opt`, `exists_col_alternance_of_global_opt`,
`exists_row_col_alternance_of_global_opt`, `errata_sec5_universal_row_optimality_false`,
`alternatingStepRight`, `alternatingStepLeft`, `alternatingSeq`, `alternatingSeq_antitone`,
`alternatingSeq_tendsto`, and `rankApprox_intended_domain_nonvacuous`.

## Formalization Notes
* `main.tex:254–263`: omits `A - u vᵀ ≠ 0`, needed for
  nonzero cycle entries and strict `< 0` alternation.
* `main.tex:973–980` (Sec. 5.1): claims *every* maximal-error row/column solves its `1`-factor
  subproblem; `errata_sec5_universal_row_optimality_false` shows this holds only for *some* row
  and column.
* `main.tex:987` (Sec. 5.2): assumes Chebyshev iterates; monotone convergence holds via
  `exists_bestMatrixApprox`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2201_12301

private lemma isClosed_rank_le_of_continuous_apply {𝕜 m n : Type*} [Field 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜] [Finite m] [Fintype n]
    {t : TopologicalSpace (Matrix m n 𝕜)}
    (hcont : ∀ i j, @Continuous (Matrix m n 𝕜) 𝕜 t _ (fun Y ↦ Y i j)) (r : ℕ) :
    @IsClosed (Matrix m n 𝕜) t {Y : Matrix m n 𝕜 | Y.rank ≤ r} :=
  @IsClosed.preimage _ _ t Pi.topologicalSpace id
    (@continuous_pi _ m _ t _ id fun i ↦ @continuous_pi _ n _ t _ (fun Y ↦ Y i) (hcont i))
    _ (Matrix.isClosed_setOfPred_rank_le (m := m) (n := n) (K := 𝕜) r)

open scoped Matrix.Norms.Elementwise

private lemma norm_transpose_sub_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (U : Matrix m (Fin r) 𝕜) (V : Matrix n (Fin r) 𝕜) :
    ‖Aᵀ - V * Uᵀ‖ = ‖A - U * Vᵀ‖ := by
  rw [← Matrix.norm_transpose]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Existence of a best rank-`≤ r` Chebyshev approximation `(U, V)` for any finite matrix
`A : Matrix m n 𝕜` (`arXiv:2201.12301`, Sec. 1 and Sec. 5). -/
theorem exists_bestLowRankApprox {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (r : ℕ) :
    ∃ (U : Matrix m (Fin r) 𝕜) (V : Matrix n (Fin r) 𝕜),
      ‖A - U * Vᵀ‖ = lowRankChebError A r := by
  classical
  let S : Set (Matrix m n 𝕜) := {Y | Y.rank ≤ r}
  have hS : IsClosed S := isClosed_rank_le_of_continuous_apply (fun i j ↦
    Metric.continuous_iff.mpr fun Y ε hε ↦ ⟨ε, hε, fun Z hZ ↦ by
      rw [dist_eq_norm] at hZ ⊢; exact (Matrix.norm_apply_le_norm (Z - Y)).trans_lt hZ⟩) r
  have : ProperSpace (Matrix m n 𝕜) := FiniteDimensional.proper_rclike 𝕜 (Matrix m n 𝕜)
  have h0 : (0 : Matrix m n 𝕜) ∈ Metric.closedBall A ‖A‖ ∩ S :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_left], by simp [S]⟩
  obtain ⟨Y₀, hY₀, hmin₀⟩ := ((isCompact_closedBall A ‖A‖).inter_right hS).exists_isMinOn
    ⟨0, h0⟩ (continuous_const.sub continuous_id).norm.continuousOn
  have herr : ‖A - Y₀‖ = lowRankChebError A r := le_antisymm (by
    rw [lowRankChebError_def]; refine le_csInf ⟨‖A - 0‖, 0, (by simp), rfl⟩ ?_
    rintro _ ⟨Y, hY, rfl⟩
    by_cases hb : Y ∈ Metric.closedBall A ‖A‖
    · exact hmin₀ ⟨hb, hY⟩
    · rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hb
      exact ((hmin₀ h0).trans_eq (by simp)).trans hb.le)
    (lowRankChebError_le_norm_sub A hY₀.2)
  obtain ⟨U, R, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul Y₀ r).mp hY₀.2
  exact ⟨U, Rᵀ, by simpa only [Matrix.transpose_transpose] using herr⟩

/-- Equivalence between `‖A - U * Vᵀ‖ = lowRankChebError A r` and minimizing `‖A - U' * V'ᵀ‖`. -/
theorem eq_lowRankChebError_iff_forall_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {A : Matrix m n 𝕜} {r : ℕ} {U : Matrix m (Fin r) 𝕜} {V : Matrix n (Fin r) 𝕜} :
    ‖A - U * Vᵀ‖ = lowRankChebError A r ↔
      ∀ (U' : Matrix m (Fin r) 𝕜) (V' : Matrix n (Fin r) 𝕜), ‖A - U * Vᵀ‖ ≤ ‖A - U' * V'ᵀ‖ := by
  rw [lowRankChebError_eq_sInf_mul]
  have hbd : BddBelow {x | ∃ (U' : Matrix m (Fin r) 𝕜) (V' : Matrix n (Fin r) 𝕜),
      ‖A - U' * V'ᵀ‖ = x} := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  exact ⟨fun h U' V' ↦ h ▸ csInf_le hbd ⟨U', V', rfl⟩, fun h ↦ le_antisymm
    (le_csInf ⟨_, 0, 0, rfl⟩ (by rintro _ ⟨U', V', rfl⟩; exact h U' V'))
    (csInf_le hbd ⟨U, V, rfl⟩)⟩

/-- Transposition preserves `lowRankChebError`. -/
theorem lowRankChebError_transpose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (r : ℕ) : lowRankChebError Aᵀ r = lowRankChebError A r := by
  rw [lowRankChebError_eq_sInf_mul, lowRankChebError_eq_sInf_mul]; congr 1; ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨V, U, h⟩ ↦ ⟨U, V, h ▸ (norm_transpose_sub_mul A U V).symm⟩,
    fun ⟨U, V, h⟩ ↦ ⟨V, U, h ▸ norm_transpose_sub_mul A U V⟩⟩

private lemma exists_neg_mul_in_row {m n : Type*} [Fintype n] (w : Matrix m n ℝ)
    (hrow : ∀ i, ∑ j : n, w i j = 0) {i : m} {j : n} (hw : w i j ≠ 0) :
    ∃ j' : n, w i j' * w i j < 0 := by
  by_contra hnot; push Not at hnot
  linarith [Finset.sum_pos' (fun j' _ ↦ hnot j') ⟨j, Finset.mem_univ j, mul_self_pos.mpr hw⟩,
    show ∑ j' : n, w i j' * w i j = 0 by rw [← Finset.sum_mul, hrow i, zero_mul]]

private lemma injOn_Iic_succ {α : Type*} {f : ℕ → α} {t : ℕ}
    (hf : Set.InjOn f (Set.Iic t)) (hnew : ∀ s ≤ t, f (t + 1) ≠ f s) :
    Set.InjOn f (Set.Iic (t + 1)) := fun a ha b hb hab ↦ by
  rcases Nat.lt_or_eq_of_le ha with ha' | rfl <;> rcases Nat.lt_or_eq_of_le hb with hb' | rfl
  · exact hf (Nat.lt_succ_iff.mp ha') (Nat.lt_succ_iff.mp hb') hab
  · exact absurd hab.symm (hnew a (Nat.lt_succ_iff.mp ha'))
  · exact absurd hab (hnew b (Nat.lt_succ_iff.mp hb'))
  · rfl

private lemma exists_alt_cycle_of_row_col_sum_zero {m n : Type*} [Fintype m] [Fintype n]
    (w : Matrix m n ℝ) (hrow : ∀ i, ∑ j : n, w i j = 0) (hcol : ∀ j, ∑ i : m, w i j = 0)
    {i₀ : m} {j₀ : n} (hw₀ : w i₀ j₀ ≠ 0) :
    ∃ (k : ℕ) (rows : Fin (k + 2) ↪ m) (cols : Fin (k + 2) ↪ n),
      ∀ t : Fin (k + 2),
        w (rows t) (cols t) ≠ 0 ∧ w (rows t) (cols (t + 1)) ≠ 0 ∧
        w (rows t) (cols t) * w (rows t) (cols (t + 1)) < 0 ∧
        w (rows t) (cols (t + 1)) * w (rows (t + 1)) (cols (t + 1)) < 0 := by
  classical
  let stepC (i : m) (j : n) :=
    if h : w i j = 0 then j else (exists_neg_mul_in_row w hrow h).choose
  let stepR (i : m) (j : n) :=
    if h : w i j = 0 then i else (exists_neg_mul_in_row wᵀ hcol h).choose
  let walk : ℕ → m × n :=
    Nat.rec (i₀, j₀) fun _ p ↦ (stepR p.1 (stepC p.1 p.2), stepC p.1 p.2)
  let R (t : ℕ) := (walk t).1; let C (t : ℕ) := (walk t).2
  have hstepC {i j} (h : w i j ≠ 0) : w i (stepC i j) * w i j < 0 := by
    simp only [stepC, h, ↓reduceDIte]; exact (exists_neg_mul_in_row w hrow h).choose_spec
  have hstepR {i j} (h : w i j ≠ 0) : w (stepR i j) j * w i j < 0 := by
    simp only [stepR, h, ↓reduceDIte]; exact (exists_neg_mul_in_row wᵀ hcol h).choose_spec
  have hc2 := mul_self_pos.mpr hw₀
  have hwalk : ∀ t, 0 < w (R t) (C t) * w i₀ j₀ ∧ w (R t) (C (t + 1)) * w i₀ j₀ < 0 := by
    intro t; induction t with
    | zero => exact ⟨hc2, hstepC hw₀⟩
    | succ t ih =>
      have hC : w (R t) (C (t + 1)) ≠ 0 := fun h0 ↦ by simp [h0] at ih
      have hs1 : 0 < w (R (t + 1)) (C (t + 1)) * w i₀ j₀ := pos_of_mul_neg_left
        (by have := mul_lt_mul_of_pos_right (hstepR hC) hc2; linarith) ih.2.le
      have hR : w (R (t + 1)) (C (t + 1)) ≠ 0 := fun h0 ↦ by simp [h0] at hs1
      exact ⟨hs1, neg_of_mul_neg_left
        (by have := mul_lt_mul_of_pos_right (hstepC hR) hc2; linarith) hs1.le⟩
  have hex_bad : ∃ T, ¬ (Set.InjOn R (Set.Iic T) ∧ Set.InjOn C (Set.Iic T)) := by
    by_contra hnot; push Not at hnot
    have := Fintype.card_le_of_injective (fun p : Fin (Fintype.card m + 1) ↦ R p.1)
      fun a b hab ↦ Fin.ext ((hnot (Fintype.card m)).1
        (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) hab)
    rw [Fintype.card_fin] at this; omega
  have hT₀_pos : 1 ≤ Nat.find hex_bad := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    Nat.find_spec hex_bad (by rw [h0]; exact ⟨fun _ ha _ hb _ ↦ by simp_all,
      fun _ ha _ hb _ ↦ by simp_all⟩)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex_bad = t + 1 := ⟨Nat.find hex_bad - 1, by omega⟩
  have hgood : Set.InjOn R (Set.Iic t) ∧ Set.InjOn C (Set.Iic t) := by
    by_contra hbad; have := Nat.find_min' hex_bad hbad; omega
  obtain ⟨s, hs_lt, h0_pos, hmid_C⟩ : ∃ s < t,
      0 < w (R s) (C (t + 1)) * w i₀ j₀ ∧ ∀ a, s < a → a ≤ t → C (t + 1) ≠ C a := by
    by_cases hC : ∃ s ≤ t, C (t + 1) = C s
    · obtain ⟨s, hst, hCs⟩ := hC
      refine ⟨s, lt_of_le_of_ne hst fun heq ↦ by
          subst heq; have := (hwalk s).1; have := (hwalk s).2; rw [hCs] at *; linarith,
        hCs ▸ (hwalk s).1, fun a hsa hat hCa ↦ ?_⟩
      have := hgood.2 hst hat (hCs.symm.trans hCa); omega
    · push Not at hC
      obtain ⟨s, hst, hRs⟩ : ∃ s ≤ t, R (t + 1) = R s := by
        by_contra hnoR; push Not at hnoR
        exact Nat.find_spec hex_bad
          (ht ▸ ⟨injOn_Iic_succ hgood.1 hnoR, injOn_Iic_succ hgood.2 hC⟩)
      exact ⟨s, lt_of_le_of_ne hst fun heq ↦ by
          subst heq; have := (hwalk (s + 1)).1; have := (hwalk s).2; rw [hRs] at *; linarith,
        hRs ▸ (hwalk (t + 1)).1, fun a _ hat ↦ hC a hat⟩
  let k := t - s - 1
  let rows : Fin (k + 2) ↪ m := ⟨fun q ↦ R (s + q.1), fun q₁ q₂ hq ↦ Fin.ext
    (by have := hgood.1 (by omega : s + q₁.1 ≤ t) (by omega : s + q₂.1 ≤ t) hq; omega)⟩
  let cols : Fin (k + 2) ↪ n :=
    ⟨fun q ↦ if q.1 = 0 then C (t + 1) else C (s + q.1), fun q₁ q₂ hq ↦ Fin.ext (by
      by_cases h1 : q₁.1 = 0 <;> by_cases h2 : q₂.1 = 0 <;> simp only [h1, h2, ↓reduceIte] at hq
      · omega
      · exact absurd hq (hmid_C (s + q₂.1) (by omega) (by omega))
      · exact absurd hq.symm (hmid_C (s + q₁.1) (by omega) (by omega))
      · have := hgood.2 (by omega : s + q₁.1 ≤ t) (by omega : s + q₂.1 ≤ t) hq; omega)⟩
  have hpos (q : Fin (k + 2)) : 0 < w (rows q) (cols q) * w i₀ j₀ := by
    change 0 < w (R (s + q.1)) (if q.1 = 0 then C (t + 1) else C (s + q.1)) * w i₀ j₀
    split_ifs with hq0; · rw [hq0, add_zero]; exact h0_pos
    · exact (hwalk (s + q.1)).1
  have hneg (q : Fin (k + 2)) : w (rows q) (cols (q + 1)) * w i₀ j₀ < 0 := by
    change w (R (s + q.1)) (if (q + 1 : Fin (k + 2)).1 = 0 then C (t + 1)
      else C (s + (q + 1 : Fin (k + 2)).1)) * w i₀ j₀ < 0
    rcases Nat.lt_or_eq_of_le (show q.1 + 1 ≤ k + 2 from q.2) with hlt | heq
    · rw [show (q + 1 : Fin (k + 2)).1 = q.1 + 1
          from by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hlt],
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _), ← add_assoc]
      exact (hwalk (s + q.1)).2
    · rw [show (q + 1 : Fin (k + 2)).1 = 0 by simp [Fin.val_add, heq],
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show s + q.1 = t by omega]
      exact (hwalk t).2
  refine ⟨k, rows, cols, fun q ↦ ⟨fun h0 ↦ by have := hpos q; simp_all,
    fun h0 ↦ by have := hneg q; simp_all,
    neg_of_mul_neg_left (by linarith [mul_neg_of_pos_of_neg (hpos q) (hneg q)]) hc2.le,
    neg_of_mul_neg_left (by linarith [mul_neg_of_neg_of_pos (hneg q) (hpos (q + 1))]) hc2.le⟩⟩

/-- **Daugavet's rank-1 necessary condition** (Statement 1,
`arXiv:2201.12301`, Sec. 2, lines 254–263): if `(u, v)` with all entries nonzero minimizes
`‖A - Matrix.of (fun i j ↦ u i * v j)‖` and `R := A - Matrix.of (fun i j ↦ u i * v j) ≠ 0`,
then `R` contains a simple row-column cycle of length `2 * (k + 2) ≥ 4` whose entries all attain
`‖R‖` and whose `u i * v j * R i j` values strictly alternate in sign along the cycle. -/
theorem simple_necessary_condition {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (u : m → ℝ) (v : n → ℝ) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (hopt : ∀ (u' : m → ℝ) (v' : n → ℝ),
      ‖A - Matrix.of (fun i j ↦ u i * v j)‖ ≤ ‖A - Matrix.of (fun i j ↦ u' i * v' j)‖)
    (hR : A - Matrix.of (fun i j ↦ u i * v j) ≠ 0) :
    ∃ (k : ℕ) (rows : Fin (k + 2) ↪ m) (cols : Fin (k + 2) ↪ n),
      let R := A - Matrix.of (fun i j ↦ u i * v j)
      (∀ t : Fin (k + 2),
        ‖R (rows t) (cols t)‖ = ‖R‖ ∧ ‖R (rows t) (cols (t + 1))‖ = ‖R‖) ∧
      (∀ t : Fin (k + 2),
        (u (rows t) * v (cols t) * R (rows t) (cols t)) *
          (u (rows t) * v (cols (t + 1)) * R (rows t) (cols (t + 1))) < 0 ∧
        (u (rows t) * v (cols (t + 1)) * R (rows t) (cols (t + 1))) *
          (u (rows (t + 1)) * v (cols (t + 1)) * R (rows (t + 1)) (cols (t + 1))) < 0) := by
  classical
  let R : Matrix m n ℝ := A - Matrix.of (fun i j ↦ u i * v j)
  have hR_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR
  have ⟨i_ne, j_ne, _⟩ : ∃ i j, R i j ≠ 0 := by_contra fun hz ↦
    hR (Matrix.ext (by push Not at hz; exact hz))
  have : Nonempty m := ⟨i_ne⟩; have : Nonempty n := ⟨j_ne⟩
  let E : Finset (m × n) := Finset.univ.filter fun p ↦ |R p.1 p.2| = ‖R‖
  have hE_ne : E.Nonempty := by
    obtain ⟨p, _, hp⟩ := Finset.univ.exists_max_image (fun p : m × n ↦ |R p.1 p.2|)
      Finset.univ_nonempty
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, le_antisymm
      (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm R)
      ((Matrix.norm_le_iff (abs_nonneg _)).mpr fun i j ↦
        by simpa only [Real.norm_eq_abs] using hp (i, j) (Finset.mem_univ _))⟩⟩
  let U : Matrix E (m ⊕ n) ℝ := fun p k ↦ match k with
    | Sum.inl i => if i = p.1.1 then u p.1.1 * v p.1.2 * R p.1.1 p.1.2 else 0
    | Sum.inr j => if j = p.1.2 then u p.1.1 * v p.1.2 * R p.1.1 p.1.2 else 0
  have hno_descent : ¬ ∃ c : m ⊕ n → ℝ, ∀ p : E, 0 < ∑ k : m ⊕ n, c k * U p k := by
    rintro ⟨c, hc⟩
    let α i := c (Sum.inl i); let β j := c (Sum.inr j)
    let L i j := (α i + β j) * (u i * v j); let Qm i j := α i * β j * (u i * v j)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := E.exists_min_image
      (fun p : m × n ↦ (α p.1 + β p.2) * (u p.1 * v p.2 * R p.1 p.2)) hE_ne
    let c₀ := (α p₀.1 + β p₀.2) * (u p₀.1 * v p₀.2 * R p₀.1 p₀.2)
    have hc₀_pos : 0 < c₀ := by
      have h := hc ⟨p₀, hp₀⟩; rw [Fintype.sum_sum_type] at h
      simp only [U, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero] at h
      simpa only [c₀, α, β, add_mul] using h
    let M : ℝ := 1 + ∑ p : m × n, (|L p.1 p.2| + |Qm p.1 p.2|)
    have hM_pos : 0 < M := by positivity
    have hLQ (i j) : |L i j| ≤ M ∧ |Qm i j| ≤ M := by
      have hs := Finset.single_le_sum (f := fun p : m × n ↦ |L p.1 p.2| + |Qm p.1 p.2|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ (i, j))
      exact ⟨by linarith [abs_nonneg (Qm i j)], by linarith [abs_nonneg (L i j)]⟩
    obtain ⟨hgap, hhgap_pos, hgap_spec⟩ : ∃ hgap > 0, ∀ p ∉ E, |R p.1 p.2| + hgap < ‖R‖ := by
      by_cases hEc : (Eᶜ : Finset (m × n)).Nonempty
      · obtain ⟨p₁, hp₁, hp₁_max⟩ := (Eᶜ).exists_max_image (fun p : m × n ↦ |R p.1 p.2|) hEc
        have hlt : |R p₁.1 p₁.2| < ‖R‖ := lt_of_le_of_ne
          (by simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm R)
          fun heq ↦ (Finset.mem_compl.mp hp₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact ⟨(‖R‖ - |R p₁.1 p₁.2|) / 2, div_pos (sub_pos.mpr hlt) zero_lt_two,
          fun p hp ↦ by linarith [hp₁_max p (Finset.mem_compl.mpr hp)]⟩
      · exact ⟨1, zero_lt_one, fun p hp ↦ absurd ⟨p, Finset.mem_compl.mpr hp⟩ hEc⟩
    let t := min 1 (min (‖R‖ / (4 * M)) (min (c₀ / (2 * ‖R‖ * M)) (hgap / (2 * M))))
    have ht_pos : 0 < t := lt_min zero_lt_one (lt_min (div_pos hR_pos (by positivity))
      (lt_min (div_pos hc₀_pos (by positivity)) (div_pos hhgap_pos (by positivity))))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_M1 : t * M ≤ ‖R‖ / 4 := (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le).trans_eq (by field_simp)
    have ht_MQ : t * M ≤ c₀ / (2 * ‖R‖) := (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hM_pos.le).trans_eq (by field_simp)
    have ht_gap : t * (2 * M) ≤ hgap := (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by positivity)).trans_eq (by field_simp)
    let u' i := u i * (1 + t * α i); let v' j := v j * (1 + t * β j)
    let R' : Matrix m n ℝ := A - Matrix.of (fun i j ↦ u' i * v' j)
    have hR'_eq (i j) : R' i j = R i j - t * L i j - t ^ 2 * Qm i j := by
      simp only [R', R, u', v', L, Qm, Matrix.sub_apply, Matrix.of_apply]; ring
    have hR'_lt (i : m) (j : n) : |R' i j| < ‖R‖ := by
      by_cases hijE : (i, j) ∈ E
      · let s : ℝ := if 0 ≤ R i j then 1 else -1
        have hs1 : R i j = s * ‖R‖ := by
          rcases (abs_eq hR_pos.le).mp (Finset.mem_filter.mp hijE).2 with h | h <;>
            simp [s, h, hR_pos.le, not_le.mpr (neg_lt_zero.mpr hR_pos)]
        have hs_abs : |s| = 1 := by by_cases h : 0 ≤ R i j <;> simp [s, h]
        have hsm (x : ℝ) : |s * x| = |x| := by rw [abs_mul, hs_abs, one_mul]
        have hsR : s * R i j = ‖R‖ := by rw [hs1, ← mul_assoc, ← sq, ← sq_abs, hs_abs]; ring
        have hs_L : c₀ / ‖R‖ ≤ s * L i j := (div_le_div_of_nonneg_right
          ((hp₀_min (i, j) hijE).trans_eq (by simp only [L, hs1]; ring)) hR_pos.le).trans_eq
          (mul_div_cancel_right₀ _ hR_pos.ne')
        have hL_bd : t * (s * L i j) ≤ t * M := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans_eq (hsm _) |>.trans (hLQ i j).1) ht_pos.le
        have hq_abs : |t ^ 2 * (s * Qm i j)| ≤ t * (t * M) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t), hsm, sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hLQ i j).2 ht_pos.le) ht_pos.le
        have hq1 : t * (t * M) ≤ t * M :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM_pos.le ht_le_one) ht_pos.le
        have hs_prod : s * R' i j = ‖R‖ - t * (s * L i j) - t ^ 2 * (s * Qm i j) := by
          rw [hR'_eq i j, mul_sub, mul_sub, hsR]; ring
        have hpos_sR' : 0 < s * R' i j := by linarith [le_abs_self (t ^ 2 * (s * Qm i j))]
        have hlt_sR' : s * R' i j < ‖R‖ := by
          linarith [neg_le_abs (t ^ 2 * (s * Qm i j)), mul_le_mul_of_nonneg_left hs_L ht_pos.le,
            mul_le_mul_of_nonneg_left ht_MQ ht_pos.le,
            mul_pos ht_pos (div_pos hc₀_pos (by positivity) : 0 < c₀ / (2 * ‖R‖)),
            show t * (c₀ / ‖R‖) - t * (c₀ / (2 * ‖R‖)) = t * (c₀ / (2 * ‖R‖)) by ring]
        rw [← hsm (R' i j), abs_of_pos hpos_sR']; exact hlt_sR'
      · have h1 : |t * L i j| ≤ t * M := by
          rw [abs_mul, abs_of_pos ht_pos]; exact mul_le_mul_of_nonneg_left (hLQ i j).1 ht_pos.le
        have h2 : |t ^ 2 * Qm i j| ≤ t * M := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
          exact mul_le_mul (by nlinarith) (hLQ i j).2 (abs_nonneg _) ht_pos.le
        have hg := hgap_spec (i, j) hijE; rw [hR'_eq i j]
        linarith [abs_sub (R i j - t * L i j) (t ^ 2 * Qm i j), abs_sub (R i j) (t * L i j)]
    exact ((Matrix.norm_lt_iff hR_pos).mpr fun i j ↦ by
      simpa only [Real.norm_eq_abs] using hR'_lt i j).not_ge (hopt u' v')
  obtain ⟨δ, hδ_nonneg, ⟨p₀, hp₀_pos⟩, hδ_sum⟩ := (real_farkas_alternative U).mpr hno_descent
  let δ' (p : m × n) : ℝ := if h : p ∈ E then δ ⟨p, h⟩ else 0
  let w : Matrix m n ℝ := fun i j ↦ δ' (i, j) * (u i * v j * R i j)
  have hsum_eq (g : m × n → ℝ) : (∑ p : E, δ p * g p.1) = ∑ p : m × n, δ' p * g p := by
    rw [Finset.sum_congr rfl (fun (p : E) _ ↦ show δ p * g p.1 = δ' p.1 * g p.1 by
          simp [δ', p.2]), Finset.sum_coe_sort E fun p ↦ δ' p * g p]
    exact Finset.sum_subset (Finset.subset_univ E) fun p _ hp ↦ by simp [δ', hp]
  have hrow_sum (i : m) : ∑ j : n, w i j = 0 := by
    have h0 := hδ_sum (Sum.inl i); dsimp only [U] at h0
    rw [← h0, hsum_eq fun p ↦ if i = p.1 then u p.1 * v p.2 * R p.1 p.2 else 0,
      Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun i' _ hi' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi']) (by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w]
  have hcol_sum (j : n) : ∑ i : m, w i j = 0 := by
    have h0 := hδ_sum (Sum.inr j); dsimp only [U] at h0
    rw [← h0, hsum_eq fun p ↦ if j = p.2 then u p.1 * v p.2 * R p.1 p.2 else 0,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j
        (fun j' _ hj' ↦ Finset.sum_eq_zero fun i _ ↦ by simp [Ne.symm hj']) (by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [w]
  have hw₀_ne : w p₀.1.1 p₀.1.2 ≠ 0 := by
    have hR0 : R p₀.1.1 p₀.1.2 ≠ 0 := fun h0 ↦ by
      have ha := (Finset.mem_filter.mp p₀.2).2; rw [h0, abs_zero] at ha; exact hR_pos.ne' ha.symm
    simp only [w, δ', p₀.2, ↓reduceDIte]
    exact mul_ne_zero hp₀_pos.ne' (mul_ne_zero (mul_ne_zero (hu _) (hv _)) hR0)
  obtain ⟨k, rows, cols, hcycle⟩ :=
    exists_alt_cycle_of_row_col_sum_zero w hrow_sum hcol_sum hw₀_ne
  have hw_E {i j} (hw : w i j ≠ 0) :
      (i, j) ∈ E ∧ ∃ d > 0, w i j = d * (u i * v j * R i j) := by
    by_cases hmem : (i, j) ∈ E
    · exact ⟨hmem, δ ⟨(i, j), hmem⟩, lt_of_le_of_ne (hδ_nonneg _)
        (fun h0 ↦ hw (by simp [w, δ', hmem, ← h0])), by simp [w, δ', hmem]⟩
    · exact absurd (by simp [w, δ', hmem]) hw
  refine ⟨k, rows, cols, fun t ↦ ⟨
    by simpa only [Real.norm_eq_abs] using (Finset.mem_filter.mp (hw_E (hcycle t).1).1).2,
    by simpa only [Real.norm_eq_abs] using (Finset.mem_filter.mp (hw_E (hcycle t).2.1).1).2⟩,
    fun t ↦ ?_⟩
  obtain ⟨_, d₁, hd₁, hw1⟩ := hw_E (hcycle t).1
  obtain ⟨_, d₂, hd₂, hw2⟩ := hw_E (hcycle t).2.1
  obtain ⟨_, d₃, hd₃, hw3⟩ := hw_E (hcycle (t + 1)).1
  have hneg1 := (hcycle t).2.2.1; have hneg2 := (hcycle t).2.2.2
  rw [hw1, hw2] at hneg1; rw [hw2, hw3] at hneg2
  exact ⟨neg_of_mul_neg_right (by linarith) (mul_pos hd₁ hd₂).le,
    neg_of_mul_neg_right (by linarith) (mul_pos hd₂ hd₃).le⟩

private lemma row_mul_transpose_eq_mulVec {m n r : Type*} [Fintype r]
    (U : Matrix m r ℝ) (V : Matrix n r ℝ) (i : m) : (U * Vᵀ) i = V *ᵥ (U i) := by
  ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- **Section 5.1 row optimality and sign alternance** (`arXiv:2201.12301`, Sec. 5.1, corrected):
for any global rank-`r` optimum `(U, V)` with `A ≠ U * Vᵀ`, some row `i₀` attains `‖A - U * Vᵀ‖`
and minimizes row error; if `V` is Chebyshev and `r + 1 ≤ card n`, `r + 1` columns on `i₀`
attain `‖A - U * Vᵀ‖` with alternating determinant-weighted residual signs. -/
theorem exists_row_alternance_of_global_opt {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n ℝ) (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ)
    (hopt : ‖A - U * Vᵀ‖ = lowRankChebError A r) (hne : A ≠ U * Vᵀ) :
    ∃ i₀ : m,
      ‖A i₀ - V *ᵥ (U i₀)‖ = ‖A - U * Vᵀ‖ ∧
      IsBestCoeff V (A i₀) (U i₀) ∧
      (IsChebyshevSystem V → r + 1 ≤ Fintype.card n →
        ∃ emb : Fin (r + 1) ↪ n,
          (∀ k : Fin (r + 1), ‖A i₀ (emb k) - (U * Vᵀ) i₀ (emb k)‖ = ‖A - U * Vᵀ‖) ∧
          let term : Fin (r + 1) → ℝ := fun k ↦
            (A i₀ (emb k) - (U * Vᵀ) i₀ (emb k)) * deletedRowDet (V.submatrix emb id) k
          ∀ k : Fin r, term k.castSucc * term k.succ < 0) := by
  classical
  have hpos : 0 < ‖A - U * Vᵀ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have ⟨i_ne, j_ne, _⟩ : ∃ i j, (A - U * Vᵀ) i j ≠ 0 := by_contra fun hz ↦
    hne (sub_eq_zero.mp (Matrix.ext (by push Not at hz; exact hz)))
  have : Nonempty m := ⟨i_ne⟩; have : Nonempty n := ⟨j_ne⟩
  have hmat_err : ‖A - U * Vᵀ‖ = matrixApproxError V A := le_antisymm
    (by obtain ⟨U', hU'⟩ := exists_bestMatrixApprox V A
        exact hopt ▸ hU' ▸ lowRankChebError_le_norm_sub A
          ((Matrix.rank_le_iff_exists_eq_mul (U' * Vᵀ) r).mpr ⟨U', Vᵀ, rfl⟩))
    (matrixApproxError_le_norm_sub V A U)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.univ.exists_max_image
    (fun i : m ↦ Real.toNNReal (chebApproxError V (A i))) Finset.univ_nonempty
  have hi₀_err : chebApproxError V (A i₀) = ‖A - U * Vᵀ‖ := by
    rw [hmat_err, matrixApproxError_eq_sup V A, le_antisymm
        (Finset.sup_le fun i _ ↦ hi₀_max i (Finset.mem_univ i))
        (Finset.le_sup (f := fun i : m ↦ Real.toNNReal (chebApproxError V (A i)))
          (Finset.mem_univ i₀)),
      Real.coe_toNNReal _ (chebApproxError_nonneg V (A i₀))]
  have hrow_norm : ‖A i₀ - V *ᵥ (U i₀)‖ = ‖A - U * Vᵀ‖ := le_antisymm
    (by rw [← row_mul_transpose_eq_mulVec U V i₀]; exact norm_le_pi_norm (A - U * Vᵀ) i₀)
    (hi₀_err ▸ chebApproxError_le_norm_sub V (A i₀) (U i₀))
  refine ⟨i₀, hrow_norm, isBestCoeff_iff_norm_eq.mpr (hrow_norm.trans hi₀_err.symm),
    fun hV hcard ↦ ?_⟩
  have ha_not : A i₀ ∉ approxSubspace V := by
    rw [← chebApproxError_eq_zero_iff, hi₀_err]; exact hpos.ne'
  obtain ⟨J', hJ', hJ'_card⟩ := exists_characteristicSet_chebyshev_real hV
    (by simpa only [Fintype.card_fin] using Nat.le_of_succ_le hcard) ha_not
  let e : Fin (r + 1) ≃ J' :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hJ'_card])
  let emb : Fin (r + 1) ↪ n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let Vsub : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix emb id
  let asub : Fin (r + 1) → ℝ := A i₀ ∘ emb
  have hnorm_sub (w : Fin r → ℝ) :
      ‖asub - Vsub *ᵥ w‖ = ‖subVec (A i₀) J' - subMatrix V J' *ᵥ w‖ := by
    have hpt (k) : (asub - Vsub *ᵥ w) k = (subVec (A i₀) J' - subMatrix V J' *ᵥ w) (e k) := by
      simp [asub, Vsub, Matrix.mulVec, dotProduct, emb, subVec_apply, subMatrix_apply]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ hpt k ▸ norm_le_pi_norm _ (e k))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
        have hj := hpt (e.symm j); rw [e.apply_symm_apply] at hj; exact hj ▸ norm_le_pi_norm _ _)
  have herr_sub : chebApproxError Vsub asub = ‖A - U * Vᵀ‖ := by
    rw [← hi₀_err, ← (isCharacteristicSet_iff.mp hJ').1, subsetChebError_def,
      chebApproxError_eq_sInf, chebApproxError_eq_sInf]
    congr 1; ext x; simp only [Set.mem_ofPred_eq]; exact exists_congr fun w ↦ by rw [hnorm_sub w]
  have hVsub_cheb : IsChebyshevSystem Vsub :=
    (isChebyshevSystem_iff_det_ne_zero _).mpr fun row ↦ by
      rw [show Vsub.submatrix row id = V.submatrix (row.trans emb) id by ext i j; simp [Vsub]]
      exact (isChebyshevSystem_iff_det_ne_zero V).mp hV (row.trans emb)
  have hD (j : Fin (r + 1)) : deletedRowDet Vsub j ≠ 0 := by
    rw [deletedRowDet_def, deletedRowMatrix_def]
    exact (isChebyshevSystem_iff_det_ne_zero Vsub).mp hVsub_cheb
      ⟨j.succAbove, Fin.succAbove_right_injective⟩
  have hUi_sub : IsBestCoeff Vsub asub (U i₀) := by
    rw [isBestCoeff_iff_norm_eq, herr_sub]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hpos.le).mpr fun k ↦ ?_)
      (herr_sub ▸ chebApproxError_le_norm_sub Vsub asub (U i₀))
    rw [show (asub - Vsub *ᵥ U i₀) k = (A i₀ - V *ᵥ U i₀) (emb k) by
      simp [asub, Vsub, Matrix.mulVec, dotProduct]]
    exact (norm_le_pi_norm (A i₀ - V *ᵥ U i₀) (emb k)).trans_eq hrow_norm
  have hu_eq : U i₀ = bestEquidistantSol Vsub asub :=
    hVsub_cheb.unique_isBestCoeff (by simp) asub hUi_sub
      (isBestCoeff_bestEquidistantSol_of_exists_det_ne_zero Vsub asub ⟨0, hD 0⟩)
  have ha_sub_not : asub ∉ approxSubspace Vsub := by
    rw [← chebApproxError_eq_zero_iff, herr_sub]; exact hpos.ne'
  obtain ⟨_, _, _, _, hbest_eq, _, _, hrad⟩ := best_equidistant_solution ha_sub_not hD
  have hentry_eq (k : Fin (r + 1)) :
      A i₀ (emb k) - (U * Vᵀ) i₀ (emb k) = asub k - (Vsub *ᵥ bestEquidistantSol Vsub asub) k := by
    rw [congrFun (row_mul_transpose_eq_mulVec U V i₀) (emb k), hu_eq]
    simp [asub, Vsub, Matrix.mulVec, dotProduct]
  refine ⟨emb, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hentry_eq k, norm_sub_rev,
      ← (isBestEquidistantPoint_iff.mp hbest_eq).1.norm_sub_mulVec_eq k,
      norm_sub_mulVec_bestEquidistantSol_eq Vsub asub ⟨0, hD 0⟩, ← hrad, herr_sub]
  · dsimp only
    rw [hentry_eq k.castSucc, hentry_eq k.succ,
      mul_deletedRowDet_sub_mulVec_bestEquidistantSol Vsub asub ⟨0, hD 0⟩ k.castSucc,
      mul_deletedRowDet_sub_mulVec_bestEquidistantSol Vsub asub ⟨0, hD 0⟩ k.succ]
    have hX := sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha_sub_not ⟨0, hD 0⟩
    have hS : 0 < ∑ ν : Fin (r + 1), |deletedRowDet Vsub ν| :=
      Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨0, Finset.mem_univ 0, abs_pos.mpr (hD 0)⟩
    have hpow : (-1 : ℝ) ^ (k.castSucc : ℕ) * (-1 : ℝ) ^ (k.succ : ℕ) = -1 := by
      rw [Fin.val_castSucc, Fin.val_succ, pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [show ∀ a b c d X S : ℝ, (a * c * X / S) * (b * d * X / S) =
        (a * b) * (c * d * (X / S) ^ 2) by intros; ring, hpow]
    nlinarith [mul_pos (mul_pos (abs_pos.mpr (hD k.castSucc)) (abs_pos.mpr (hD k.succ)))
      (sq_pos_of_ne_zero (div_ne_zero hX hS.ne'))]

/-- **Section 5.1 column optimality and sign alternance** (`arXiv:2201.12301`, Sec. 5.1,
corrected): symmetric column counterpart of `exists_row_alternance_of_global_opt`. -/
theorem exists_col_alternance_of_global_opt {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n ℝ) (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ)
    (hopt : ‖A - U * Vᵀ‖ = lowRankChebError A r) (hne : A ≠ U * Vᵀ) :
    ∃ j₀ : n,
      ‖A.col j₀ - U *ᵥ (V j₀)‖ = ‖A - U * Vᵀ‖ ∧
      IsBestCoeff U (A.col j₀) (V j₀) ∧
      (IsChebyshevSystem U → r + 1 ≤ Fintype.card m →
        ∃ emb : Fin (r + 1) ↪ m,
          (∀ k : Fin (r + 1), ‖A (emb k) j₀ - (U * Vᵀ) (emb k) j₀‖ = ‖A - U * Vᵀ‖) ∧
          let term : Fin (r + 1) → ℝ := fun k ↦
            (A (emb k) j₀ - (U * Vᵀ) (emb k) j₀) * deletedRowDet (U.submatrix emb id) k
          ∀ k : Fin r, term k.castSucc * term k.succ < 0) := by
  have hnorm_T : ‖Aᵀ - V * Uᵀ‖ = ‖A - U * Vᵀ‖ := norm_transpose_sub_mul A U V
  obtain ⟨j₀, hj₀_norm, hj₀_best, hj₀_alt⟩ := exists_row_alternance_of_global_opt Aᵀ V U
    (by rw [hnorm_T, lowRankChebError_transpose, hopt])
    (fun heq ↦ hne (by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose heq))
  refine ⟨j₀, by simpa only [hnorm_T, show Aᵀ j₀ = A.col j₀ from rfl] using hj₀_norm,
    hj₀_best, fun hU hm ↦ ?_⟩
  obtain ⟨emb, hemb_norm, hemb_alt⟩ := hj₀_alt hU hm
  exact ⟨emb, fun k ↦ by simpa only [Matrix.transpose_apply, Matrix.mul_apply, mul_comm,
      hnorm_T] using hemb_norm k, fun k ↦ by
    simpa only [Matrix.transpose_apply, Matrix.mul_apply, mul_comm] using hemb_alt k⟩

/-- Combined Section 5.1 necessary optimality condition for global rank-`r` Chebyshev
approximations (`arXiv:2201.12301`, Sec. 5.1, corrected). -/
theorem exists_row_col_alternance_of_global_opt {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n ℝ) (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ)
    (hopt : ‖A - U * Vᵀ‖ = lowRankChebError A r) (hne : A ≠ U * Vᵀ) :
    (∃ i₀ : m,
      ‖A i₀ - V *ᵥ (U i₀)‖ = ‖A - U * Vᵀ‖ ∧
      IsBestCoeff V (A i₀) (U i₀) ∧
      (IsChebyshevSystem V → r + 1 ≤ Fintype.card n →
        ∃ emb : Fin (r + 1) ↪ n,
          (∀ k : Fin (r + 1), ‖A i₀ (emb k) - (U * Vᵀ) i₀ (emb k)‖ = ‖A - U * Vᵀ‖) ∧
          let term : Fin (r + 1) → ℝ := fun k ↦
            (A i₀ (emb k) - (U * Vᵀ) i₀ (emb k)) * deletedRowDet (V.submatrix emb id) k
          ∀ k : Fin r, term k.castSucc * term k.succ < 0)) ∧
    (∃ j₀ : n,
      ‖A.col j₀ - U *ᵥ (V j₀)‖ = ‖A - U * Vᵀ‖ ∧
      IsBestCoeff U (A.col j₀) (V j₀) ∧
      (IsChebyshevSystem U → r + 1 ≤ Fintype.card m →
        ∃ emb : Fin (r + 1) ↪ m,
          (∀ k : Fin (r + 1), ‖A (emb k) j₀ - (U * Vᵀ) (emb k) j₀‖ = ‖A - U * Vᵀ‖) ∧
          let term : Fin (r + 1) → ℝ := fun k ↦
            (A (emb k) j₀ - (U * Vᵀ) (emb k) j₀) * deletedRowDet (U.submatrix emb id) k
          ∀ k : Fin r, term k.castSucc * term k.succ < 0)) :=
  ⟨exists_row_alternance_of_global_opt A U V hopt hne,
    exists_col_alternance_of_global_opt A U V hopt hne⟩

private lemma half_le_norm_sub_of_rank_le_one {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i₀ i₁ : m) (j₀ j₁ : n)
    (h00 : A i₀ j₀ = 1) (h11 : A i₁ j₁ = 1) (h01 : A i₀ j₁ = 0) (h10 : A i₁ j₀ = 0)
    {Y : Matrix m n ℝ} (hY : Y.rank ≤ 1) : (1 / 2 : ℝ) ≤ ‖A - Y‖ := by
  obtain ⟨L, R, rfl⟩ := (Matrix.rank_le_iff_exists_eq_mul Y 1).mp hY
  have hdet : (L * R) i₀ j₀ * (L * R) i₁ j₁ = (L * R) i₀ j₁ * (L * R) i₁ j₀ := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one]; ring
  by_contra hlt; push Not at hlt
  have hlt_e (i j) : |(A - L * R) i j| < 1 / 2 := by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm (A - L * R)).trans_lt hlt
  have ha00 := hlt_e i₀ j₀; have ha11 := hlt_e i₁ j₁
  have ha01 := hlt_e i₀ j₁; have ha10 := hlt_e i₁ j₀
  simp only [Matrix.sub_apply, h00, h11, h01, h10, zero_sub, abs_neg] at ha00 ha11 ha01 ha10
  rw [abs_lt] at ha00 ha11 ha01 ha10; nlinarith

private lemma isChebyshevSystem_constCol {m : Type*} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix m (Fin 1) ℝ) (hM : ∀ i, M i 0 = c) : IsChebyshevSystem M := by
  rw [isChebyshevSystem_iff_det_ne_zero]; intro row
  rw [Matrix.det_unique, Matrix.submatrix_apply, id_eq, Fin.default_eq_zero, hM (row 0)]; exact hc

private lemma rank1_half_opt {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (U : Matrix m (Fin 1) ℝ) (V : Matrix n (Fin 1) ℝ) (i₀ i₁ : m) (j₀ j₁ : n)
    (h00 : A i₀ j₀ = 1) (h11 : A i₁ j₁ = 1) (h01 : A i₀ j₁ = 0) (h10 : A i₁ j₀ = 0)
    (hle : ∀ i j, |(A - U * Vᵀ) i j| ≤ 1 / 2) (hat : |(A - U * Vᵀ) i₀ j₀| = 1 / 2) :
    ‖A - U * Vᵀ‖ = 1 / 2 ∧ lowRankChebError A 1 = 1 / 2 := by
  have hnorm : ‖A - U * Vᵀ‖ = 1 / 2 := le_antisymm
    ((Matrix.norm_le_iff (by norm_num)).mpr fun i j ↦
      by simpa only [Real.norm_eq_abs] using hle i j)
    (by simpa only [Real.norm_eq_abs, hat] using
      Matrix.norm_apply_le_norm (A - U * Vᵀ) (i := i₀) (j := j₀))
  refine ⟨hnorm, le_antisymm (hnorm ▸ lowRankChebError_le_norm_sub A
    ((Matrix.rank_le_iff_exists_eq_mul (U * Vᵀ) 1).mpr ⟨U, Vᵀ, rfl⟩)) ?_⟩
  rw [lowRankChebError_def]
  exact le_csInf ⟨‖A - 0‖, 0, (by simp), rfl⟩ fun _ ⟨Y, hY, hy⟩ ↦
    hy ▸ half_le_norm_sub_of_rank_le_one A i₀ i₁ j₀ j₁ h00 h11 h01 h10 hY

/-- **Section 5.1 erratum counterexample**: for `A = diag(1, 1, 1 / 2)`, `U = [1, 1, 1]ᵀ`,
`V = [1 / 2, 1 / 2, 1 / 2]ᵀ`, `U` and `V` are Chebyshev and row `2` attains `1 / 2` twice with
equal signs `-1 / 2`, yet `chebApproxError V (A 2) = 1 / 4 < 1 / 2` (`¬ IsBestCoeff`). -/
theorem errata_sec5_universal_row_optimality_false :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 1, 1 / 2]
    let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![1]]
    let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1 / 2], ![1 / 2]]
    ‖A - U * Vᵀ‖ = lowRankChebError A 1 ∧
      lowRankChebError A 1 = 1 / 2 ∧
      IsChebyshevSystem U ∧
      IsChebyshevSystem V ∧
      ‖(A - U * Vᵀ) 2 0‖ = ‖A - U * Vᵀ‖ ∧
      ‖(A - U * Vᵀ) 2 1‖ = ‖A - U * Vᵀ‖ ∧
      ¬ IsBestCoeff V (A 2) (U 2) ∧
      chebApproxError V (A 2) = 1 / 4 ∧
      (∀ emb : Fin 2 ↪ Fin 3,
        (∀ k : Fin 2, ‖A 2 (emb k) - (U * Vᵀ) 2 (emb k)‖ = ‖A - U * Vᵀ‖) →
        0 < ((A 2 (emb 0) - (U * Vᵀ) 2 (emb 0)) * deletedRowDet (V.submatrix emb id) 0) *
          ((A 2 (emb 1) - (U * Vᵀ) 2 (emb 1)) * deletedRowDet (V.submatrix emb id) 1)) := by
  intro A U V
  have hU_all (i : Fin 3) : U i 0 = 1 := by fin_cases i <;> rfl
  have hV_all (i : Fin 3) : V i 0 = 1 / 2 := by fin_cases i <;> rfl
  have hUV (i j : Fin 3) : (U * Vᵀ) i j = 1 / 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hU_all i, hV_all j]; norm_num
  have hV_mv (w : Fin 1 → ℝ) (j : Fin 3) : (V *ᵥ w) j = 1 / 2 * w 0 := by
    simp [Matrix.mulVec, dotProduct, hV_all j]
  have hA2 (j : Fin 3) : A 2 j = if j = 2 then 1 / 2 else 0 := by fin_cases j <;> simp [A]
  obtain ⟨hnorm_AU, hlow_err⟩ := rank1_half_opt A U V 0 1 0 1
    (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
    (fun i j ↦ by
      rw [Matrix.sub_apply, hUV i j]; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num)
    (by rw [Matrix.sub_apply, hUV 0 0]; simp [A]; norm_num)
  have hhalf_norm : ‖A 2 - V *ᵥ ![1 / 2]‖ = 1 / 4 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
      rw [Pi.sub_apply, hA2 j, hV_mv, Real.norm_eq_abs]; fin_cases j <;> norm_num)
    (by have h0 := norm_le_pi_norm (A 2 - V *ᵥ ![1 / 2]) 0
        rw [Pi.sub_apply, hA2 0, hV_mv, Real.norm_eq_abs] at h0; norm_num at h0; exact h0)
  have hrow2_best_err : chebApproxError V (A 2) = 1 / 4 := by
    refine le_antisymm ((chebApproxError_le_norm_sub V (A 2) ![1 / 2]).trans_eq hhalf_norm) ?_
    rw [chebApproxError_eq_sInf]; refine le_csInf ⟨‖A 2 - V *ᵥ 0‖, 0, rfl⟩ ?_; rintro _ ⟨w, rfl⟩
    have h0 := norm_le_pi_norm (A 2 - V *ᵥ w) 0; have h2 := norm_le_pi_norm (A 2 - V *ᵥ w) 2
    simp only [Pi.sub_apply, hA2, Fin.reduceEq, ↓reduceIte, hV_mv, Real.norm_eq_abs] at h0 h2
    linarith [neg_le_abs (0 - 1 / 2 * w 0), le_abs_self (1 / 2 - 1 / 2 * w 0)]
  have hnot_best : ¬ IsBestCoeff V (A 2) (U 2) := by
    rw [isBestCoeff_iff]; push Not; refine ⟨![1 / 2], ?_⟩
    have h := norm_le_pi_norm (A 2 - V *ᵥ U 2) 0
    rw [Pi.sub_apply, hA2 0, hV_mv, hU_all 2, Real.norm_eq_abs] at h; norm_num at h; linarith
  refine ⟨hnorm_AU.trans hlow_err.symm, hlow_err,
    isChebyshevSystem_constCol one_ne_zero U hU_all,
    isChebyshevSystem_constCol (by norm_num) V hV_all,
    by rw [Matrix.sub_apply, hUV 2 0, hA2 0, hnorm_AU, Real.norm_eq_abs]; norm_num,
    by rw [Matrix.sub_apply, hUV 2 1, hA2 1, hnorm_AU, Real.norm_eq_abs]; norm_num,
    hnot_best, hrow2_best_err, fun emb hemb ↦ ?_⟩
  have hval (k : Fin 2) :
      (A 2 (emb k) - (U * Vᵀ) 2 (emb k)) * deletedRowDet (V.submatrix emb id) k = -1 / 4 := by
    have hk := hemb k; rw [hnorm_AU, hUV 2 (emb k), hA2 (emb k)] at hk
    have hne2 : emb k ≠ 2 := fun h2 ↦ by rw [h2] at hk; norm_num at hk
    rw [hA2 (emb k), hUV 2 (emb k), ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
      deletedRowDet_def, deletedRowMatrix_def, Matrix.det_unique]
    simp only [Matrix.submatrix_apply, id_eq, Fin.default_eq_zero, hV_all]; norm_num
  rw [hval 0, hval 1]; norm_num

/-- Best right factor minimizing `‖A - U * Vᵀ‖` for fixed `U` (`arXiv:2201.12301`, Sec. 5.2). -/
@[nolint defsWithUnderscore]
noncomputable def alternatingStepRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (U : Matrix m (Fin r) 𝕜) : Matrix n (Fin r) 𝕜 :=
  (exists_bestMatrixApprox U Aᵀ).choose

theorem alternatingStepRight_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U : Matrix m (Fin r) 𝕜) :
    alternatingStepRight A U = (exists_bestMatrixApprox U Aᵀ).choose := by rfl

/-- Best left factor minimizing `‖A - U * Vᵀ‖` for fixed `V` (`arXiv:2201.12301`, Sec. 5.2). -/
@[nolint defsWithUnderscore]
noncomputable def alternatingStepLeft {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (V : Matrix n (Fin r) 𝕜) : Matrix m (Fin r) 𝕜 :=
  (exists_bestMatrixApprox V A).choose

theorem alternatingStepLeft_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (V : Matrix n (Fin r) 𝕜) :
    alternatingStepLeft A V = (exists_bestMatrixApprox V A).choose := by rfl

theorem norm_sub_mul_alternatingStepRight_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (U : Matrix m (Fin r) 𝕜) (V' : Matrix n (Fin r) 𝕜) :
    ‖A - U * (alternatingStepRight A U)ᵀ‖ ≤ ‖A - U * V'ᵀ‖ := by
  rw [← norm_transpose_sub_mul A U, ← norm_transpose_sub_mul A U V', alternatingStepRight_def,
    (exists_bestMatrixApprox U Aᵀ).choose_spec]
  exact matrixApproxError_le_norm_sub U Aᵀ V'

theorem norm_sub_alternatingStepLeft_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (V : Matrix n (Fin r) 𝕜) (U' : Matrix m (Fin r) 𝕜) :
    ‖A - alternatingStepLeft A V * Vᵀ‖ ≤ ‖A - U' * Vᵀ‖ := by
  rw [alternatingStepLeft_def, (exists_bestMatrixApprox V A).choose_spec]
  exact matrixApproxError_le_norm_sub V A U'

/-- Alternating best-approximation sequence `(U_k, V_{k+1})` initialized from `U₀`
(`arXiv:2201.12301`, Sec. 5.2, lines 987–988). -/
@[nolint defsWithUnderscore]
noncomputable def alternatingSeq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) :
    ℕ → Matrix m (Fin r) 𝕜 × Matrix n (Fin r) 𝕜
  | 0 => (U₀, alternatingStepRight A U₀)
  | k + 1 => let U' := alternatingStepLeft A (alternatingSeq A U₀ k).2
    (U', alternatingStepRight A U')

@[simp, grind =]
theorem alternatingSeq_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) :
    alternatingSeq A U₀ 0 = (U₀, alternatingStepRight A U₀) := by rfl

@[simp, grind =]
theorem alternatingSeq_succ {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) (k : ℕ) :
    alternatingSeq A U₀ (k + 1) =
      (alternatingStepLeft A (alternatingSeq A U₀ k).2,
        alternatingStepRight A (alternatingStepLeft A (alternatingSeq A U₀ k).2)) := by rfl

/-- Chebyshev error sequence of `alternatingSeq` is antitone (`arXiv:2201.12301`, Sec. 5.2). -/
theorem alternatingSeq_antitone {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) :
    Antitone fun k ↦ ‖A - (alternatingSeq A U₀ k).1 * (alternatingSeq A U₀ k).2ᵀ‖ :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [alternatingSeq_succ]; exact (norm_sub_mul_alternatingStepRight_le A _
      (alternatingSeq A U₀ k).2).trans (norm_sub_alternatingStepLeft_le A _ _)

theorem lowRankChebError_le_alternatingSeq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) (k : ℕ) :
    lowRankChebError A r ≤ ‖A - (alternatingSeq A U₀ k).1 * (alternatingSeq A U₀ k).2ᵀ‖ :=
  lowRankChebError_le_norm_sub A ((Matrix.rank_le_iff_exists_eq_mul _ r).mpr
    ⟨(alternatingSeq A U₀ k).1, (alternatingSeq A U₀ k).2ᵀ, rfl⟩)

/-- Alternating error converges to `L ≥ lowRankChebError A r` (`arXiv:2201.12301`, Sec. 5.2). -/
theorem alternatingSeq_tendsto {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n 𝕜) (U₀ : Matrix m (Fin r) 𝕜) :
    ∃ L : ℝ, 0 ≤ L ∧ lowRankChebError A r ≤ L ∧
      Filter.Tendsto (fun k ↦ ‖A - (alternatingSeq A U₀ k).1 * (alternatingSeq A U₀ k).2ᵀ‖)
        Filter.atTop (nhds L) :=
  ⟨_, le_ciInf fun _ ↦ norm_nonneg _, le_ciInf (lowRankChebError_le_alternatingSeq A U₀),
    tendsto_atTop_ciInf (alternatingSeq_antitone A U₀) ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩⟩

/-- Joint intended-domain witness on `I₂` with `r = 1` instantiating `exists_bestLowRankApprox`,
`simple_necessary_condition`, `exists_row_col_alternance_of_global_opt`, `IsCharacteristicSet`,
and `alternatingSeq_tendsto`. -/
theorem rankApprox_intended_domain_nonvacuous :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1 / 2]]
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ‖A - U * Vᵀ‖ = lowRankChebError A 1 ∧
      lowRankChebError A 1 = 1 / 2 ∧
      A ≠ U * Vᵀ ∧
      IsChebyshevSystem U ∧
      IsChebyshevSystem V ∧
      IsCharacteristicSet V (A 0) Finset.univ ∧
      (∀ i, u i ≠ 0) ∧
      (∀ j, v j ≠ 0) ∧
      (∀ (u' v' : Fin 2 → ℝ),
        ‖A - Matrix.of (fun i j ↦ u i * v j)‖ ≤ ‖A - Matrix.of (fun i j ↦ u' i * v' j)‖) ∧
      A - Matrix.of (fun i j ↦ u i * v j) ≠ 0 := by
  intro A U V u v
  have hU_all (i : Fin 2) : U i 0 = 1 := by fin_cases i <;> rfl
  have hV_all (i : Fin 2) : V i 0 = 1 / 2 := by fin_cases i <;> rfl
  have hUV (i j : Fin 2) : (U * Vᵀ) i j = 1 / 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, hU_all i, hV_all j]; norm_num
  have hV_mv (w : Fin 1 → ℝ) (j : Fin 2) : (V *ᵥ w) j = 1 / 2 * w 0 := by
    simp [Matrix.mulVec, dotProduct, hV_all j]
  obtain ⟨hnorm_AU, hlow_err⟩ := rank1_half_opt A U V 0 1 0 1 rfl rfl rfl rfl
    (fun i j ↦ by
      rw [Matrix.sub_apply, hUV i j]; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num)
    (by rw [Matrix.sub_apply, hUV 0 0]; simp [A]; norm_num)
  have hne : A ≠ U * Vᵀ := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hnorm_AU; norm_num at hnorm_AU
  have huv_eq : Matrix.of (fun i j ↦ u i * v j) = U * Vᵀ := by
    ext i j; rw [Matrix.of_apply, hUV i j]; fin_cases i <;> fin_cases j <;> norm_num [u, v]
  have herr0 : chebApproxError V (A 0) = 1 / 2 := by
    refine le_antisymm ((chebApproxError_le_norm_sub V (A 0) (U 0)).trans (by
      rw [← row_mul_transpose_eq_mulVec U V 0]
      exact (norm_le_pi_norm (A - U * Vᵀ) 0).trans_eq hnorm_AU)) ?_
    rw [chebApproxError_eq_sInf]; refine le_csInf ⟨‖A 0 - V *ᵥ 0‖, 0, rfl⟩ ?_; rintro _ ⟨w, rfl⟩
    have h0 := norm_le_pi_norm (A 0 - V *ᵥ w) 0; have h1 := norm_le_pi_norm (A 0 - V *ᵥ w) 1
    simp only [Pi.sub_apply, A, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, hV_mv, Real.norm_eq_abs] at h0 h1
    linarith [le_abs_self (1 - 1 / 2 * w 0), neg_le_abs (0 - 1 / 2 * w 0)]
  have hchar : IsCharacteristicSet V (A 0) Finset.univ := by
    rw [isCharacteristicSet_iff]; refine ⟨?_, fun J'' hJ'' ↦ ?_⟩
    · rw [subsetChebError_def, chebApproxError_eq_sInf, chebApproxError_eq_sInf]
      congr 1; ext x; simp only [Set.mem_ofPred_eq]; refine exists_congr fun w ↦ ?_
      let lhs := subVec (A 0) Finset.univ - subMatrix V Finset.univ *ᵥ w
      have hpt (k : Finset.univ) : lhs k = (A 0 - V *ᵥ w) k.1 := by
        simp [lhs, subVec_apply, subMatrix_mulVec]
      rw [le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦
          hpt k ▸ norm_le_pi_norm (A 0 - V *ᵥ w) k.1)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
          (hpt ⟨j, Finset.mem_univ j⟩).symm ▸ norm_le_pi_norm lhs ⟨j, Finset.mem_univ j⟩)]
    · rw [herr0]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp
          (by simpa only [Finset.card_fin] using Finset.card_lt_card hJ'')) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, subsetChebError_empty]; norm_num
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1; subst hj
        rw [subsetChebError_def, show chebApproxError (subMatrix V {j}) (subVec (A 0) {j}) = 0 by
          rw [chebApproxError_eq_zero_iff, mem_approxSubspace_iff]; refine ⟨![2 * A 0 j], ?_⟩
          ext ⟨k, hk⟩; rw [Finset.mem_singleton] at hk; subst hk
          rw [subMatrix_mulVec, subVec_apply, hV_mv]; simp]
        norm_num
  refine ⟨hnorm_AU.trans hlow_err.symm, hlow_err, hne,
    isChebyshevSystem_constCol one_ne_zero U hU_all,
    isChebyshevSystem_constCol (by norm_num) V hV_all, hchar,
    fun i ↦ by fin_cases i <;> norm_num [u],
    fun j ↦ by fin_cases j <;> norm_num [v],
    fun u' v' ↦ ?_, by simpa only [huv_eq, sub_ne_zero] using hne⟩
  rw [huv_eq]
  exact (hnorm_AU.trans hlow_err.symm).trans_le (lowRankChebError_le_norm_sub A
    ((Matrix.rank_le_iff_exists_eq_mul _ 1).mpr ⟨Matrix.of fun i _ ↦ u' i,
      Matrix.of fun _ j ↦ v' j, by ext i j; simp [Matrix.mul_apply]⟩))

/-- Exact-fit boundary lemma for Statement 1 (`main.tex:254`):
when `A = Matrix.of (fun i j ↦ u i * v j)`, the residual vanishes (`R = 0`) and strict `< 0`
sign alternation cannot hold on any cycle. -/
theorem errata_simple_necessary_condition_zero_residual {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    let A := Matrix.of (fun i j ↦ u i * v j)
    let R := A - Matrix.of (fun i j ↦ u i * v j)
    R = 0 ∧ ¬ ∃ (k : ℕ) (rows : Fin (k + 2) ↪ m) (cols : Fin (k + 2) ↪ n),
      (u (rows 0) * v (cols 0) * R (rows 0) (cols 0)) *
        (u (rows 0) * v (cols 1) * R (rows 0) (cols 1)) < 0 := by
  intro A R
  have hR0 : R = 0 := sub_self _
  exact ⟨hR0, by rintro ⟨k, rows, cols, hlt⟩; simp [hR0] at hlt⟩

end Papers.arxiv_2201_12301
