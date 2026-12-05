module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.Preliminaries
public import Papers.arxiv_2208_09091.SupportingCantor.CantorSet
public import Papers.arxiv_2208_09091.SupportingCantor.MassDistribution

import Papers.arxiv_2208_09091.CriticalExponents.Limits
import Papers.arxiv_2208_09091.SupportingCantor.Gaps
import Papers.arxiv_2208_09091.SupportingCantor.UpperBound

/-!
# General-Ball Frostman Lower Bounds and Theorem 1.7 (`arXiv:2208.09091v1`)

General-ball Frostman estimate on `sparseCantorSet`, Mass Distribution Principle lower bound
`ofReal_le_dimH_sparseCantorSet`, master sparse consecutive-band dimension lower bound
`le_dimH_of_forall_sparseCantorSet_subset`, boundary emptiness results, and Theorem 1.7
(`dimH_consecBandSet` and `dimH_unitConsecBandSet`) for `arXiv:2208.09091v1` (Sections 3.5–3.6,
lines 1368–1420, and Theorem 1.7 `\label{dim E(A_1,A_2)}`).

## Main declarations

- `ofReal_le_dimH_sparseCantorSet`: Mass Distribution Principle lower bound
  `ENNReal.ofReal (min s g / (1 + ε)) ≤ dimH (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)`.
- `le_dimH_of_forall_sparseCantorSet_subset`: master sparse consecutive-band lower bound along
  any frequent index predicate `P : ℕ → Prop`.
- `consecBandSet_eq_empty_of_lt_one`, `consecBandSet_eq_empty_of_eq_one_of_le_half`: sharp
  boundary emptiness theorems for `consecBandSet`.
- `dimH_consecBandSet`, `dimH_unitConsecBandSet`: Theorem 1.7 (`\label{dim E(A_1,A_2)}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: General-Ball Frostman Estimate and `ofReal_le_dimH_sparseCantorSet` -/

section GeneralBallFrostman

private lemma eq_of_Icc_eq_Icc {v V a b : ℕ} (hvV : v ≤ V) (hab : a ≤ b)
    (h : Finset.Icc v V = Finset.Icc a b) : v = a ∧ V = b := by
  have h1 : v ∈ Finset.Icc a b := h ▸ Finset.mem_Icc.mpr ⟨le_rfl, hvV⟩
  have h2 : V ∈ Finset.Icc a b := h ▸ Finset.mem_Icc.mpr ⟨hvV, le_rfl⟩
  have h3 : a ∈ Finset.Icc v V := h.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  have h4 : b ∈ Finset.Icc v V := h.symm ▸ Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  simp only [Finset.mem_Icc] at h1 h2 h3 h4; omega

private lemma eq_of_Ico_eq_Icc {a b v V : ℕ} (hab : a < b) (hvV : v ≤ V)
    (h : Finset.Ico a b = Finset.Icc v V) : v = a ∧ V = b - 1 := by
  have h1 : v ∈ Finset.Ico a b := h.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, hvV⟩
  have h2 : V ∈ Finset.Ico a b := h.symm ▸ Finset.mem_Icc.mpr ⟨hvV, le_rfl⟩
  have h3 : a ∈ Finset.Icc v V := h ▸ Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  have h4 : b - 1 ∈ Finset.Icc v V := h ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2 h3 h4; omega

private lemma cfDenSeq_update_succ_eq' (a : ℕ → ℕ) (n d : ℕ) :
    cfDenSeq (Function.update a (n + 1) d) (n + 1) = d * cfDenSeq a n + cfDenPrev a n := by
  rw [cfDenSeq_succ_eq_mul_add_prev, Function.update_self,
    cfDenSeq_congr (b := a) (fun j _ h2 ↦ Function.update_of_ne (by omega) _ _),
    cfDenPrev_congr (b := a) (fun j _ h2 ↦ Function.update_of_ne (by omega) _ _)]

private lemma two_mul_le_sparseBlockStart {nSeq : ℕ → ℕ} (h0 : 1 ≤ nSeq 0)
    (hstep : ∀ k, nSeq k + 2 ≤ nSeq (k + 1)) (k : ℕ) :
    2 * k ≤ sparseBlockStart nSeq k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sparseBlockStart_succ]
    have hlt := sparseBlockStart_lt_nSeq h0 hstep k
    omega

private lemma exists_max_contained_level {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    {x r : ℝ} (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) (hr : 0 < r) :
    ∃ n : ℕ,
      Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
        sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n ∧
      ∃ y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂,
        cfDigit y (n + 1) ≠ cfDigit x (n + 1) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ by have := hs.step_two j; omega
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m := fun m hm ↦
    one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have h0_sub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) 0 := by
    intro z ⟨_, hz⟩
    rw [mem_sparseBasicCylinder_iff, digitCylinder_zero]
    exact ⟨hz.1, hz.2 1 le_rfl⟩
  have hex_not : ∃ m : ℕ, ¬ (Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) m) := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    let S := sparseBlockStart nSeq (k + 1)
    have hSk : k + 1 ≤ S := by
      have h2 := two_mul_le_sparseBlockStart hs.one_le_zero hs.step_two (k + 1)
      change 2 * (k + 1) ≤ S at h2; omega
    let ω := (sparseBlockEquiv hs.one_le_zero hs.step_two hN1 M c₁ c₂ A₁ A₂).symm ⟨x, hx⟩
    have hω_eval : sparseBlockEval nSeq N ω = x :=
      congrArg Subtype.val
        ((sparseBlockEquiv hs.one_le_zero hs.step_two hN1 M c₁ c₂ A₁ A₂).apply_symm_apply ⟨x, hx⟩)
    let i0 : Fin (sparseWordCount nSeq N (k + 1)) := ⟨0, hs.one_le_wordCount (k + 1)⟩
    let r0 : Fin N := ⟨0, hN1⟩
    let d0 : ℕ := ((ω (k + 1)).1 i0).1 r0
    let d0' : ℕ := if d0 = 1 then 2 else 1
    have hd0'_ne : d0' ≠ d0 := by dsimp [d0']; split_ifs <;> omega
    have hd0'_mem : d0' ∈ Set.Icc 1 M := by dsimp [d0']; split_ifs <;> exact ⟨by omega, by omega⟩
    let w0' : {u : Fin N → ℕ // ∀ j, u j ∈ Set.Icc 1 M} :=
      ⟨Function.update ((ω (k + 1)).1 i0).1 r0 d0', fun j ↦ by
        by_cases hj : j = r0
        · subst hj; simpa using hd0'_mem
        · rw [Function.update_of_ne hj]; exact ((ω (k + 1)).1 i0).2 j⟩
    let b' := (Function.update (ω (k + 1)).1 i0 w0', (ω (k + 1)).2)
    let ω' : SparseBlockSpace nSeq N M c₁ c₂ A₁ A₂ := Function.update ω (k + 1) b'
    let y : ℝ := sparseBlockEval nSeq N ω'
    have hyE : y ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ :=
      sparseBlockEval_mem_sparseCantorSet hs.one_le_zero hs.step_two hN1 ω'
    have hpre_eq : ∀ j, 1 ≤ j → j ≤ S → cfDigit y j = cfDigit x j := by
      intro j hj1 hjS
      rw [← hω_eval, cfDigit_sparseBlockEval nSeq N ω' hj1, cfDigit_sparseBlockEval nSeq N ω hj1,
        sparseCodeDigits_def, sparseCodeDigits_def]
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      have hidx_ne : sparseBlockIdx nSeq j ≠ k + 1 := by
        intro heq
        have hlt := (sparseBlockIdx_spec hmono hj1).1
        rw [heq] at hlt; change S < j at hlt; omega
      dsimp [ω']; rw [Function.update_of_ne hidx_ne]
    have hx_cyl : x ∈ digitCylinder (cfDigit x) S := ⟨hx.1, fun _ _ _ ↦ rfl⟩
    have hy_cyl : y ∈ digitCylinder (cfDigit x) S := ⟨hyE.1, hpre_eq⟩
    have hdiam_lt : Metric.diam (digitCylinder (cfDigit x) S) < r := by
      have h2 := two_rpow_sub_one_div_two_le_cfDenSeq (a := cfDigit x) (n := S)
        fun j hj1 _ ↦ ha1 j hj1
      have hq_sq : (2 : ℝ) ^ k ≤ (cfDenSeq (cfDigit x) S : ℝ) ^ 2 := by
        have h1 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ (((S : ℝ) - 1) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2,
            ← Real.rpow_mul zero_le_two]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hSkR : (k : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hSk
          push_cast; linarith
        exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
      have hdiam_le := diam_digitCylinder_le_one_div_sq (a := cfDigit x) (n := S)
        fun j hj1 _ ↦ ha1 j hj1
      have hinv : 1 / (cfDenSeq (cfDigit x) S : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) hq_sq
      exact (hdiam_le.trans hinv).trans_lt hk
    have hyB : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball]
      have hbdd : Bornology.IsBounded (digitCylinder (cfDigit x) S) :=
        Metric.isBounded_Ico (0 : ℝ) 1 |>.subset (digitCylinder_subset_Ico _ _)
      exact (Metric.dist_le_diam_of_mem hbdd hy_cyl hx_cyl).trans_lt hdiam_lt
    have hdiff : cfDigit y (S + 1) ≠ cfDigit x (S + 1) := by
      have hS1 : S + 1 = sparseBlockStart nSeq (k + 1) + i0.1 * N + r0.1 + 1 := by
        dsimp [S, i0, r0]; simp
      rw [hS1, ← hω_eval, cfDigit_sparseBlockEval nSeq N ω' (by omega),
        cfDigit_sparseBlockEval nSeq N ω (by omega),
        sparseCodeDigits_word hs.one_le_zero hs.step_two hN1 ω' (k + 1) i0 r0,
        sparseCodeDigits_word hs.one_le_zero hs.step_two hN1 ω (k + 1) i0 r0]
      dsimp [ω']; rw [Function.update_self]
      dsimp [b']; rw [Function.update_self]
      dsimp [w0']; rw [Function.update_self]
      exact hd0'_ne
    refine ⟨S + 1, fun hsub ↦ hdiff ?_⟩
    exact (mem_sparseBasicCylinder_iff.mp (hsub ⟨hyB, hyE⟩)).1.2 (S + 1) (by omega) le_rfl
  let m0 : ℕ := Nat.find hex_not
  have hm0_spec : ¬ (Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) m0) := Nat.find_spec hex_not
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0
    have hm0_eq : m0 = 0 := by omega
    rw [hm0_eq] at hm0_spec
    exact hm0_spec h0_sub
  let n : ℕ := m0 - 1
  have hn_sub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n :=
    not_not.mp (Nat.find_min hex_not (by omega : n < m0))
  have hn_not : ¬ (Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) := by
    rwa [show n + 1 = m0 by omega]
  rw [Set.not_subset] at hn_not
  obtain ⟨y, hy, hy_not⟩ := hn_not
  refine ⟨n, hn_sub, y, hy, fun heq ↦ hy_not ?_⟩
  have hyn := mem_sparseBasicCylinder_iff.mp (hn_sub hy)
  rw [mem_sparseBasicCylinder_iff]
  refine ⟨⟨hy.2.1, fun j hj1 hjn1 ↦ ?_⟩, hy.2.2 (n + 2) (by omega)⟩
  rcases eq_or_lt_of_le hjn1 with rfl | hlt
  · exact heq
  · exact hyn.1.2 j hj1 (by omega)

private lemma sibling_margin_lt_of_mem_ball {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε x y r : ℝ}
    {n : ℕ} (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hy : y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hdiff : cfDigit y (n + 1) ≠ cfDigit x (n + 1)) :
    let a := cfDigit x
    let d_lo := min (a (n + 1)) (cfDigit y (n + 1))
    let d_hi := max (a (n + 1)) (cfDigit y (n + 1))
    rangeLeftMargin (Function.update a (n + 1) d_lo) (n + 1)
        (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)) +
      rangeRightMargin (Function.update a (n + 1) d_hi) (n + 1)
        (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) < r := by
  intro a d_lo d_hi
  have hM1 : 1 ≤ M := by omega
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ a m := fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have hyn := mem_sparseBasicCylinder_iff.mp (hsub hy)
  have hx_up : x ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
      (Function.update a (n + 1) (a (n + 1))) (n + 1) := by
    rw [Function.update_eq_self]; exact (mem_sparseBasicCylinder_cfDigit hx (n + 1)).2
  have hy_up : y ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
      (Function.update a (n + 1) (cfDigit y (n + 1))) (n + 1) := by
    rw [mem_sparseBasicCylinder_iff]
    refine ⟨⟨hy.2.1, fun j hj1 hjn1 ↦ ?_⟩, hy.2.2 (n + 2) (by omega)⟩
    rcases eq_or_lt_of_le hjn1 with rfl | _
    · simp
    · rw [Function.update_of_ne (by omega)]; exact hyn.1.2 j hj1 (by omega)
  have hdist : |x - y| < r := by
    rw [abs_sub_comm]; simpa [Metric.mem_ball, Real.dist_eq] using hy.1
  have hd₁_pos : 1 ≤ a (n + 1) := ha1 (n + 1) (by omega)
  have hd₂_pos : 1 ≤ cfDigit y (n + 1) :=
    one_le_of_mem_sparseDigitFinset (hy.2.2 (n + 1) (by omega))
  rcases lt_or_gt_of_ne hdiff.symm with hlt | hgt
  · have hmin : d_lo = a (n + 1) := min_eq_left hlt.le
    have hmax : d_hi = cfDigit y (n + 1) := max_eq_right hlt.le
    rw [hmin, hmax]
    exact (le_abs_sub_of_mem_sibling_sparseBasicCylinder hs.one_le_zero hs.step_two N hM1
      hs.one_le_burst₁ hs.one_le_burst₂ (fun j h1 _ ↦ ha1 j h1) hd₁_pos hlt hx_up hy_up).trans_lt
      hdist
  · have hmin : d_lo = cfDigit y (n + 1) := min_eq_right hgt.le
    have hmax : d_hi = a (n + 1) := max_eq_left hgt.le
    rw [hmin, hmax]
    rw [abs_sub_comm] at hdist
    exact (le_abs_sub_of_mem_sibling_sparseBasicCylinder hs.one_le_zero hs.step_two N hM1
      hs.one_le_burst₁ hs.one_le_burst₂ (fun j h1 _ ↦ ha1 j h1) hd₂_pos hgt hy_up hx_up).trans_lt
      hdist

private lemma one_le_update_succ {a : ℕ → ℕ} {n d : ℕ} (ha : ∀ m, 1 ≤ m → 1 ≤ a m)
    (hd : 1 ≤ d) : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ Function.update a (n + 1) d j := fun j h1 h2 ↦ by
  rcases eq_or_lt_of_le h2 with rfl | _
  · simpa using hd
  · rw [Function.update_of_ne (by omega)]; exact ha j h1

private lemma rangeRightMargin_lt_of_mem_ball {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε x y r : ℝ}
    {n : ℕ} (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hy : y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hdiff : cfDigit y (n + 1) ≠ cfDigit x (n + 1)) :
    rangeRightMargin
      (Function.update (cfDigit x) (n + 1) (max (cfDigit x (n + 1)) (cfDigit y (n + 1))))
      (n + 1) (sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)) < r := by
  have hsep := sibling_margin_lt_of_mem_ball hM hs hx hy hsub hdiff
  dsimp only at hsep
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m :=
    fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have hd_lo : 1 ≤ min (cfDigit x (n + 1)) (cfDigit y (n + 1)) :=
    le_min (ha1 (n + 1) (by omega)) (one_le_of_mem_sparseDigitFinset (hy.2.2 (n + 1) (by omega)))
  have hL0 := rangeLeftMargin_nonneg (one_le_update_succ ha1 hd_lo (n := n))
    (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2))
  linarith

private lemma cfDenSeq_update_max_le_three_mul {a : ℕ → ℕ} {n d₂ m : ℕ} {c A : ℝ}
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (hX : 1 ≤ c * A ^ m)
    (hd₁ : a (n + 1) ∈ sparseBurstRange c A m) (hd₂ : d₂ ∈ sparseBurstRange c A m) :
    (cfDenSeq (Function.update a (n + 1) (max (a (n + 1)) d₂)) (n + 1) : ℝ) ≤
      3 * (cfDenSeq a (n + 1) : ℝ) := by
  set X : ℝ := c * A ^ m
  set d_hi := max (a (n + 1)) d₂
  have hd_hi : d_hi ∈ sparseBurstRange c A m := by
    dsimp only [d_hi]
    rcases le_total (a (n + 1)) d₂ with hle | hle
    · rwa [max_eq_right hle]
    · rwa [max_eq_left hle]
  have hqn : (cfDenPrev a n : ℝ) ≤ (cfDenSeq a n : ℝ) :=
    Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq fun j h1 _ ↦ ha j h1)
  have hq1 : X * (cfDenSeq a n : ℝ) ≤ (cfDenSeq a (n + 1) : ℝ) := by
    have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_succ_eq_mul_add_prev a n)
    push_cast at hrec; rw [hrec]
    have hlo : X ≤ (a (n + 1) : ℝ) := (mem_sparseBurstRange_iff.mp hd₁).1
    nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)]
  have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_update_succ_eq' a n d_hi)
  push_cast at hrec; rw [hrec]
  have hhi : (d_hi : ℝ) < 2 * X := by
    have := (mem_sparseBurstRange_iff.mp hd_hi).2; rwa [mul_assoc] at this
  nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenSeq a n)]

private lemma word_slot_diam_le {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε x y r : ℝ}
    {n k : ℕ} (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hy : y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) (hr : 0 < r)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hdiff : cfDigit y (n + 1) ≠ cfDigit x (n + 1))
    (hlo : sparseBlockStart nSeq k < n + 1) (hhi : n + 1 ≤ sparsePadStart nSeq N k) :
    Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      12 * ((M : ℝ) + 2) ^ 3 * r := by
  set a := cfDigit x
  set d_lo := min (a (n + 1)) (cfDigit y (n + 1))
  set d_hi := max (a (n + 1)) (cfDigit y (n + 1))
  have hM1 : 1 ≤ M := by omega
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ a m := fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have hword_fin := sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂ hlo hhi
  have hd1_mem : a (n + 1) ∈ Finset.Icc 1 M := hword_fin ▸ hx.2 (n + 1) (by omega)
  have hd2_mem : cfDigit y (n + 1) ∈ Finset.Icc 1 M := hword_fin ▸ hy.2.2 (n + 1) (by omega)
  have hd_lo_mem : d_lo ∈ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc] at hd1_mem hd2_mem ⊢
    exact ⟨le_min hd1_mem.1 hd2_mem.1, min_le_of_left_le hd1_mem.2⟩
  have hd_hi_mem : d_hi ∈ Finset.Icc 1 M := by
    simp only [Finset.mem_Icc] at hd1_mem hd2_mem ⊢
    exact ⟨le_max_of_le_left hd1_mem.1, max_le hd1_mem.2 hd2_mem.2⟩
  have ha_lo := one_le_update_succ ha1 (Finset.mem_Icc.mp hd_lo_mem).1 (n := n)
  have ha_hi := one_le_update_succ ha1 (Finset.mem_Icc.mp hd_hi_mem).1 (n := n)
  have hsep := sibling_margin_lt_of_mem_ball hM hs hx hy hsub hdiff
  dsimp only at hsep
  set v₂ := sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)
  set V₂ := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)
  obtain ⟨_, hvV₂, hfin₂⟩ := sparseDigitFinset_eq_Icc hs.one_le_zero hs.step_two N hM1
    hs.one_le_burst₁ hs.one_le_burst₂ (m := n + 2) (by omega)
  have hq_pos : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
  have hqn1_ge : (cfDenSeq a n : ℝ) ≤ (cfDenSeq a (n + 1) : ℝ) := by
    have hrec := cfDenSeq_succ_eq_mul_add_prev a n
    have : cfDenSeq a n ≤ cfDenSeq a (n + 1) := by
      rw [hrec]
      exact (Nat.le_mul_of_pos_left _ (ha1 (n + 1) (by omega))).trans (Nat.le_add_right _ _)
    exact_mod_cast this
  have hq_up_le : ∀ {d : ℕ}, d ∈ Finset.Icc 1 M →
      (cfDenSeq (Function.update a (n + 1) d) (n + 1) : ℝ) ≤ ((M : ℝ) + 1) * (cfDenSeq a n : ℝ) :=
    fun {d} hd ↦ by
      have hrec := congrArg (Nat.cast : ℕ → ℝ) (cfDenSeq_update_succ_eq' a n d)
      push_cast at hrec; rw [hrec]
      have hdM : (d : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2
      have hprev : (cfDenPrev a n : ℝ) ≤ (cfDenSeq a n : ℝ) :=
        Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq fun j h1 _ ↦ ha1 j h1)
      nlinarith
  have hinv_q_le : 1 / (cfDenSeq a n : ℝ) ^ 2 ≤ 12 * ((M : ℝ) + 2) ^ 3 * r := by
    have hpad_lt := sparsePadStart_lt_nSeq hs.one_le_zero hs.step_two N k
    by_cases hnext : n + 2 = nSeq k
    · have hv2_ge : 2 ≤ v₂ := by
        have hfin_nk := sparseDigitFinset_nSeq (nSeq := nSeq) N M c₁ c₂ A₁ A₂ k
        have hfin_eq : Finset.Ico ⌈c₁ * A₁ ^ nSeq k⌉₊ ⌈2 * c₁ * A₁ ^ nSeq k⌉₊ =
            Finset.Icc v₂ V₂ := by
          rw [← sparseBurstRange_def, ← hfin_nk, ← hnext]; exact hfin₂
        have hne := sparseBurstRange_nonempty (hs.one_le_burst₁ k)
        rw [sparseBurstRange_def, Finset.nonempty_Ico] at hne
        have hv_eq : v₂ = ⌈c₁ * A₁ ^ nSeq k⌉₊ := (eq_of_Ico_eq_Icc hne hvV₂ hfin_eq).1
        rw [hv_eq]
        exact Nat.cast_le (α := ℝ).mp (by
          push_cast; linarith [hs.two_le_burst₁ k, Nat.le_ceil (c₁ * A₁ ^ nSeq k)])
      have hR_pos := rangeRightMargin_pos ha_hi V₂
      have hL_lt : rangeLeftMargin (Function.update a (n + 1) d_lo) (n + 1) v₂ < r := by linarith
      have hL_ge := one_div_six_mul_le_rangeLeftMargin ha_lo hv2_ge
      have hcyl_ge := one_div_two_mul_sq_le_diam_cylinder ha_lo
      set qlo : ℝ := (cfDenSeq (Function.update a (n + 1) d_lo) (n + 1) : ℝ)
      have hqlo_pos : 0 < qlo := Nat.cast_pos.mpr (cfDenSeq_pos ha_lo)
      have hqlo_sq : qlo ^ 2 ≤ ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ hqlo_pos.le (hq_up_le hd_lo_mem) 2).trans_eq (by ring)
      have hr_ge : 1 / (12 * ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2) ≤ r := by
        calc 1 / (12 * ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2)
            ≤ (1 / 6 : ℝ) * (1 / (2 * qlo ^ 2)) := by
              rw [one_div_mul_one_div]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          _ ≤ (1 / 6 : ℝ) * Metric.diam (cylinder (Function.update a (n + 1) d_lo) (n + 1)) :=
              mul_le_mul_of_nonneg_left hcyl_ge (by norm_num)
          _ ≤ rangeLeftMargin (Function.update a (n + 1) d_lo) (n + 1) v₂ := hL_ge
          _ ≤ r := hL_lt.le
      have h1 : 1 / (cfDenSeq a n : ℝ) ^ 2 ≤ 12 * ((M : ℝ) + 1) ^ 2 * r := by
        rw [div_le_iff₀ (sq_pos_of_pos hq_pos)]
        have h2 := (div_le_iff₀ (show 0 < 12 * ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2 by
          positivity)).mp hr_ge
        linarith
      have hM_cub : 12 * ((M : ℝ) + 1) ^ 2 ≤ 12 * ((M : ℝ) + 2) ^ 3 := by
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hM_cub hr.le)
    · have hV2_le : V₂ ≤ M := by
        rcases le_or_gt (n + 2) (sparsePadStart nSeq N k) with hw | hp
        · have hfin_w := sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
            (k := k) (by omega) hw
          rw [hfin_w] at hfin₂
          exact (eq_of_Icc_eq_Icc hvV₂ hM1 hfin₂.symm).2.le
        · have hfin_p := sparseDigitFinset_of_pad hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
            (k := k) hp (by omega)
          rw [hfin_p, show ({2} : Finset ℕ) = Finset.Icc 2 2 by decide] at hfin₂
          have hV_eq := (eq_of_Icc_eq_Icc hvV₂ le_rfl hfin₂.symm).2; omega
      have hL_nn := rangeLeftMargin_nonneg ha_lo v₂
      have hR_lt : rangeRightMargin (Function.update a (n + 1) d_hi) (n + 1) V₂ < r := by linarith
      set qhi : ℝ := (cfDenSeq (Function.update a (n + 1) d_hi) (n + 1) : ℝ)
      have hqhi_pos : 0 < qhi := Nat.cast_pos.mpr (cfDenSeq_pos ha_hi)
      have hqhi_prev : (cfDenPrev (Function.update a (n + 1) d_hi) (n + 1) : ℝ) ≤ qhi :=
        Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha_hi)
      have hV2_r : (V₂ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hV2_le
      have hqhi_sq : qhi ^ 2 ≤ ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2 :=
        (pow_le_pow_left₀ hqhi_pos.le (hq_up_le hd_hi_mem) 2).trans_eq (by ring)
      have hr_ge : 1 / (((M : ℝ) + 2) * ((M : ℝ) + 1) ^ 2 * (cfDenSeq a n : ℝ) ^ 2) ≤ r := by
        refine le_trans ?_ hR_lt.le
        rw [rangeRightMargin_def]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hden : qhi * (((V₂ : ℝ) + 1) * qhi +
            (cfDenPrev (Function.update a (n + 1) d_hi) (n + 1) : ℝ)) ≤
            ((M : ℝ) + 2) * qhi ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hqhi_sq (show 0 ≤ (M : ℝ) + 2 by positivity)]
      have h1 : 1 / (cfDenSeq a n : ℝ) ^ 2 ≤ ((M : ℝ) + 2) * ((M : ℝ) + 1) ^ 2 * r := by
        rw [div_le_iff₀ (sq_pos_of_pos hq_pos)]
        have h2 := (div_le_iff₀ (show 0 < ((M : ℝ) + 2) * ((M : ℝ) + 1) ^ 2 *
          (cfDenSeq a n : ℝ) ^ 2 by positivity)).mp hr_ge
        linarith
      have hM_cub : ((M : ℝ) + 2) * ((M : ℝ) + 1) ^ 2 ≤ 12 * ((M : ℝ) + 2) ^ 3 := by
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hM_cub hr.le)
  have hsub_cyl : sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1) ⊆
      digitCylinder a (n + 1) := fun _ hz ↦ (mem_sparseBasicCylinder_iff.mp hz).1
  have hbdd : Bornology.IsBounded (digitCylinder a (n + 1)) :=
    Metric.isBounded_Ico (0 : ℝ) 1 |>.subset (digitCylinder_subset_Ico _ _)
  calc Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))
      ≤ Metric.diam (digitCylinder a (n + 1)) := Metric.diam_mono hsub_cyl hbdd
    _ ≤ 1 / (cfDenSeq a (n + 1) : ℝ) ^ 2 :=
        diam_digitCylinder_le_one_div_sq fun j h1 _ ↦ ha1 j h1
    _ ≤ 1 / (cfDenSeq a n : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) (pow_le_pow_left₀ hq_pos.le hqn1_ge 2)
    _ ≤ 12 * ((M : ℝ) + 2) ^ 3 * r := hinv_q_le

private lemma first_burst_diam_le {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε x y r : ℝ}
    {n k : ℕ} (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hy : y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) (hr : 0 < r)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hdiff : cfDigit y (n + 1) ≠ cfDigit x (n + 1)) (hm1 : n + 1 = nSeq k) :
    Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      9 * ((M : ℝ) + 2) * r := by
  have hM1 : 1 ≤ M := by omega
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m :=
    fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have hfin_eq₁ : sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1) =
      sparseBurstRange c₁ A₁ (nSeq k) := by rw [hm1, sparseDigitFinset_nSeq]
  have hd1_mem : cfDigit x (n + 1) ∈ sparseBurstRange c₁ A₁ (nSeq k) :=
    hfin_eq₁ ▸ hx.2 (n + 1) (by omega)
  have hd2_mem : cfDigit y (n + 1) ∈ sparseBurstRange c₁ A₁ (nSeq k) :=
    hfin_eq₁ ▸ hy.2.2 (n + 1) (by omega)
  set d_hi := max (cfDigit x (n + 1)) (cfDigit y (n + 1))
  have ha_hi := one_le_update_succ ha1
    (le_max_of_le_left (c := cfDigit y (n + 1)) (one_le_of_mem_sparseBurstRange hd1_mem)) (n := n)
  set V₂ := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)
  obtain ⟨_, hvV₂, hfin₂⟩ := sparseDigitFinset_eq_Icc hs.one_le_zero hs.step_two N hM1
    hs.one_le_burst₁ hs.one_le_burst₂ (m := n + 2) (by omega)
  have hV₂_eq : V₂ = ⌈2 * c₂ * A₂ ^ nSeq k⌉₊ - 1 := by
    have hfin_nk1 := sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂ k
    have hfin_eq : Finset.Ico ⌈c₂ * A₂ ^ nSeq k⌉₊ ⌈2 * c₂ * A₂ ^ nSeq k⌉₊ =
        Finset.Icc (sparseDigitLower nSeq N c₁ c₂ A₁ A₂ (n + 2)) V₂ := by
      rw [← sparseBurstRange_def, ← hfin_nk1, show nSeq k + 1 = n + 2 by omega]; exact hfin₂
    have hne := sparseBurstRange_nonempty (hs.one_le_burst₂ k)
    rw [sparseBurstRange_def, Finset.nonempty_Ico] at hne
    exact (eq_of_Ico_eq_Icc hne hvV₂ hfin_eq).2
  set X₂ : ℝ := c₂ * A₂ ^ nSeq k
  have hX₂ : 1 ≤ X₂ := hs.one_le_burst₂ k
  have hR_lt : rangeRightMargin (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) V₂ < r :=
    rangeRightMargin_lt_of_mem_ball hM hs hx hy hsub hdiff
  have hV2_hi : (V₂ : ℝ) < 2 * X₂ := by
    rw [hV₂_eq]
    have hpos2 : 1 ≤ ⌈2 * X₂⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have hsub1 : ((⌈2 * X₂⌉₊ - 1 : ℕ) : ℝ) = (⌈2 * X₂⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hpos2, Nat.cast_one]
    rw [show 2 * c₂ * A₂ ^ nSeq k = 2 * X₂ by dsimp [X₂]; ring, hsub1]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * X₂ by linarith)]
  set q1 : ℝ := (cfDenSeq (cfDigit x) (n + 1) : ℝ)
  set qhi : ℝ := (cfDenSeq (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ)
  have hq1_pos : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
  have hqhi_pos : 0 < qhi := Nat.cast_pos.mpr (cfDenSeq_pos ha_hi)
  have hqhi_le : qhi ≤ 3 * q1 :=
    cfDenSeq_update_max_le_three_mul ha1 (hs.one_le_burst₁ k) hd1_mem hd2_mem
  have hqhi_prev : (cfDenPrev (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ) ≤ qhi :=
    Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha_hi)
  have hdiam_le : Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      1 / (X₂ * q1 ^ 2) := by
    dsimp only [q1, X₂]; rw [hm1]
    exact (diam_sparseBasicCylinder_nSeq_bounds hs.one_le_zero hs.step_two N hM1
      hs.one_le_burst₁ hs.one_le_burst₂ fun j h1 _ ↦ ha1 j h1).2
  have hr_ge : 1 / (36 * X₂ * q1 ^ 2) ≤ r := by
    refine le_trans ?_ hR_lt.le
    rw [rangeRightMargin_def]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hden : qhi * (((V₂ : ℝ) + 1) * qhi +
        (cfDenPrev (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ)) ≤
        4 * X₂ * qhi ^ 2 := by nlinarith
    have hsq : qhi ^ 2 ≤ 9 * q1 ^ 2 :=
      (pow_le_pow_left₀ hqhi_pos.le hqhi_le 2).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * X₂ by positivity)]
  have h1 : 1 / (X₂ * q1 ^ 2) ≤ 36 * r := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := (div_le_iff₀ (show 0 < 36 * X₂ * q1 ^ 2 by positivity)).mp hr_ge
    linarith
  have h36 : (36 : ℝ) ≤ 9 * ((M : ℝ) + 2) := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM; linarith
  exact hdiam_le.trans (h1.trans (mul_le_mul_of_nonneg_right h36 hr.le))

private lemma second_burst_diam_le {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε x y r : ℝ}
    {n k : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hy : y ∈ Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hdiff : cfDigit y (n + 1) ≠ cfDigit x (n + 1)) (hm2 : n + 1 = nSeq k + 1) :
    Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      9 * ((M : ℝ) + 2) * r := by
  have hM1 : 1 ≤ M := by omega
  have ha1 : ∀ m, 1 ≤ m → 1 ≤ cfDigit x m :=
    fun m hm ↦ one_le_of_mem_sparseDigitFinset (hx.2 m hm)
  have hfin_eq₂ : sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1) =
      sparseBurstRange c₂ A₂ (nSeq k) := by
    rw [hm2, sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two]
  have hd1_mem : cfDigit x (n + 1) ∈ sparseBurstRange c₂ A₂ (nSeq k) :=
    hfin_eq₂ ▸ hx.2 (n + 1) (by omega)
  have hd2_mem : cfDigit y (n + 1) ∈ sparseBurstRange c₂ A₂ (nSeq k) :=
    hfin_eq₂ ▸ hy.2.2 (n + 1) (by omega)
  set d_hi := max (cfDigit x (n + 1)) (cfDigit y (n + 1))
  have ha_hi := one_le_update_succ ha1
    (le_max_of_le_left (c := cfDigit y (n + 1)) (one_le_of_mem_sparseBurstRange hd1_mem)) (n := n)
  set V₂ := sparseDigitUpper nSeq N M c₁ c₂ A₁ A₂ (n + 2)
  obtain ⟨_, hvV₂, hfin₂⟩ := sparseDigitFinset_eq_Icc hs.one_le_zero hs.step_two N hM1
    hs.one_le_burst₁ hs.one_le_burst₂ (m := n + 2) (by omega)
  have hV₂_eq : V₂ = M := by
    have hwc := hs.one_le_wordCount (k + 1)
    have hword_hi : n + 2 ≤ sparsePadStart nSeq N (k + 1) := by
      rw [sparsePadStart_def, sparseBlockStart_succ]
      have : 1 * N ≤ sparseWordCount nSeq N (k + 1) * N := Nat.mul_le_mul_right N hwc
      omega
    have hfin_w := sparseDigitFinset_of_word hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂
      (k := k + 1) (by rw [sparseBlockStart_succ]; omega) hword_hi
    rw [hfin_w] at hfin₂
    exact (eq_of_Icc_eq_Icc hvV₂ hM1 hfin₂.symm).2
  have hR_lt : rangeRightMargin (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) V₂ < r :=
    rangeRightMargin_lt_of_mem_ball hM hs hx hy hsub hdiff
  set q1 : ℝ := (cfDenSeq (cfDigit x) (n + 1) : ℝ)
  set qhi : ℝ := (cfDenSeq (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ)
  have hq1_pos : 0 < q1 := Nat.cast_pos.mpr (cfDenSeq_pos fun j h1 _ ↦ ha1 j h1)
  have hqhi_pos : 0 < qhi := Nat.cast_pos.mpr (cfDenSeq_pos ha_hi)
  have hqhi_le : qhi ≤ 3 * q1 :=
    cfDenSeq_update_max_le_three_mul ha1 (hs.one_le_burst₂ k) hd1_mem hd2_mem
  have hqhi_prev : (cfDenPrev (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ) ≤ qhi :=
    Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha_hi)
  have hdiam_le : Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      1 / q1 ^ 2 := by
    dsimp only [q1]; rw [hm2]
    exact (diam_sparseBasicCylinder_nSeq_add_one_bounds hs.one_le_zero hs.step_two hM1
      hs.one_le_burst₁ hs.one_le_burst₂ (hs.one_le_wordCount (k + 1))
      ((mem_sparseBasicCylinder_cfDigit hx (nSeq k + 1)).1)).2.1
  have hr_ge : 1 / (9 * ((M : ℝ) + 2) * q1 ^ 2) ≤ r := by
    refine le_trans ?_ hR_lt.le
    rw [rangeRightMargin_def, hV₂_eq]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hden : qhi * (((M : ℝ) + 1) * qhi +
        (cfDenPrev (Function.update (cfDigit x) (n + 1) d_hi) (n + 1) : ℝ)) ≤
        ((M : ℝ) + 2) * qhi ^ 2 := by nlinarith
    have hsq : qhi ^ 2 ≤ 9 * q1 ^ 2 :=
      (pow_le_pow_left₀ hqhi_pos.le hqhi_le 2).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (M : ℝ) + 2 by positivity)]
  have h1 : 1 / q1 ^ 2 ≤ 9 * ((M : ℝ) + 2) * r := by
    rw [div_le_iff₀ (sq_pos_of_pos hq1_pos)]
    have h2 := (div_le_iff₀ (show 0 < 9 * ((M : ℝ) + 2) * q1 ^ 2 by positivity)).mp hr_ge
    linarith
  exact hdiam_le.trans h1

private lemma burst_ball_measure_bound {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε c A τ C₃ x r : ℝ}
    {n : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂)
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hC₃ : 0 < C₃)
    (hx : x ∈ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) (hr : 0 < r)
    (hsub : Metric.ball x r ∩ sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n)
    (hX : 1 ≤ c * A ^ (n + 1))
    (hdig : sparseDigitFinset nSeq N M c₁ c₂ A₁ A₂ (n + 1) = sparseBurstRange c A (n + 1))
    (hstep_meas : ∀ d ∈ sparseBurstRange c A (n + 1),
      sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
          (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update (cfDigit x) (n + 1) d)
            (n + 1)) =
        ((sparseBurstRange c A (n + 1)).card : ℝ≥0∞)⁻¹ *
          sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
            (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n))
    (hparent : sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) n) ≤
      ENNReal.ofReal (C₃ * (1 / (c * A ^ (n + 1) * (cfDenSeq (cfDigit x) n : ℝ) ^ 2)) ^ τ))
    (hchild : sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
        (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      ENNReal.ofReal (C₃ *
        (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1))) ^ τ))
    (hsmall_diam : Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (cfDigit x) (n + 1)) ≤
      9 * ((M : ℝ) + 2) * r) :
    sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂ (Metric.ball x r) ≤
      ENNReal.ofReal (max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ) * r ^ τ) := by
  set a := cfDigit x
  set E := sparseCantorSet nSeq N M c₁ c₂ A₁ A₂
  set μ := sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
  set B := sparseBurstRange c A (n + 1)
  set X : ℝ := c * A ^ (n + 1)
  set q : ℝ := (cfDenSeq a n : ℝ)
  set d₀ : ℕ := a (n + 1)
  set K : ℕ := ⌊16 * r * X ^ 2 * q ^ 2⌋₊ + 1
  set S : Finset ℕ := B ∩ Finset.Icc (d₀ - K) (d₀ + K)
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j hj1 _ ↦
    one_le_of_mem_sparseDigitFinset (hx.2 j hj1)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha1)
  have hd₀_mem : d₀ ∈ B := by rw [← hdig]; exact hx.2 (n + 1) (by omega)
  have hx_closed : x ∈ closedCylinder (Function.update a (n + 1) d₀) (n + 1) := by
    rw [show Function.update a (n + 1) d₀ = a from Function.update_eq_self _ _]
    have ha_n1 : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j := fun j hj1 _ ↦
      one_le_of_mem_sparseDigitFinset (hx.2 j hj1)
    exact cylinder_subset_closedCylinder _ _
      (digitCylinder_subset_cylinder ha_n1 ⟨hx.1, fun _ _ _ ↦ rfl⟩)
  have hcover : Metric.ball x r ∩ E ⊆ ⋃ d ∈ S,
      sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ (Function.update a (n + 1) d) (n + 1) := by
    intro z hz
    have hzn := mem_sparseBasicCylinder_iff.mp (hsub hz)
    have hdz_mem : cfDigit z (n + 1) ∈ B := by rw [← hdig]; exact hz.2.2 (n + 1) (by omega)
    have hz_cyl : z ∈ sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
        (Function.update a (n + 1) (cfDigit z (n + 1))) (n + 1) := by
      rw [mem_sparseBasicCylinder_iff]
      refine ⟨⟨hz.2.1, fun j hj1 hjn1 ↦ ?_⟩, hz.2.2 (n + 2) (by omega)⟩
      rcases eq_or_lt_of_le hjn1 with rfl | _
      · simp
      · rw [Function.update_of_ne (by omega)]; exact hzn.1.2 j hj1 (by omega)
    have hz_closed :
        z ∈ closedCylinder (Function.update a (n + 1) (cfDigit z (n + 1))) (n + 1) := by
      have ha_up : ∀ j, 1 ≤ j → j ≤ n + 1 →
          1 ≤ Function.update a (n + 1) (cfDigit z (n + 1)) j := fun j hj1 hjn1 ↦ by
        rcases eq_or_lt_of_le hjn1 with rfl | _
        · simpa using one_le_of_mem_sparseBurstRange hdz_mem
        · rw [Function.update_of_ne (by omega)]; exact ha1 j hj1 (by omega)
      exact cylinder_subset_closedCylinder _ _
        (digitCylinder_subset_cylinder ha_up (mem_sparseBasicCylinder_iff.mp hz_cyl).1)
    have hloc := mem_Icc_of_mem_closedCylinder_of_mem_ball ha1 hX hdz_mem hd₀_mem hx_closed
      hz_closed hz.1
    exact mem_iUnion₂.mpr ⟨cfDigit z (n + 1), Finset.mem_inter.mpr ⟨hdz_mem, hloc⟩, hz_cyl⟩
  have hcompl : μ Eᶜ = 0 := sparseDualMeasure_compl_sparseCantorSet hs.one_le_zero hs.step_two hN1
    hM1 hA₁ hA₂ hs.one_le_burst₁ hs.one_le_burst₂
  have hball_le_sum : μ (Metric.ball x r) ≤
      (S.card : ℝ≥0∞) * (((B.card : ℝ≥0∞)⁻¹) *
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) := by
    have hsplit : Metric.ball x r ⊆ (Metric.ball x r ∩ E) ∪ Eᶜ := fun z hz ↦ by
      by_cases hzE : z ∈ E
      · exact Or.inl ⟨hz, hzE⟩
      · exact Or.inr hzE
    calc μ (Metric.ball x r)
        ≤ μ ((Metric.ball x r ∩ E) ∪ Eᶜ) := measure_mono hsplit
      _ ≤ μ (Metric.ball x r ∩ E) + μ Eᶜ := measure_union_le _ _
      _ = μ (Metric.ball x r ∩ E) := by rw [hcompl, add_zero]
      _ ≤ μ (⋃ d ∈ S, sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
            (Function.update a (n + 1) d) (n + 1)) := measure_mono hcover
      _ ≤ ∑ d ∈ S, μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂
            (Function.update a (n + 1) d) (n + 1)) := measure_biUnion_finset_le S _
      _ = ∑ _d ∈ S, ((B.card : ℝ≥0∞)⁻¹ * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) :=
            Finset.sum_congr rfl fun d hd ↦ hstep_meas d (Finset.mem_inter.mp hd).1
      _ = (S.card : ℝ≥0∞) * ((B.card : ℝ≥0∞)⁻¹ *
            μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) := by simp
  have hS_le_K : S.card ≤ 2 * K + 1 := by
    have h : S.card ≤ (Finset.Icc (d₀ - K) (d₀ + K)).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Nat.card_Icc] at h; omega
  rcases lt_or_ge (16 * r * X ^ 2 * q ^ 2) 1 with hsmall | hbig
  · have hK1 : K = 1 := by dsimp only [K]; rw [Nat.floor_eq_zero.mpr hsmall]
    have hS3 : (S.card : ℝ≥0∞) ≤ 3 := by exact_mod_cast (by omega : S.card ≤ 3)
    have hchild_eq : ((B.card : ℝ≥0∞)⁻¹) * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) =
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) := by
      simpa [d₀, Function.update_eq_self] using (hstep_meas d₀ hd₀_mem).symm
    calc μ (Metric.ball x r)
        ≤ 3 * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) := by
          rw [hchild_eq] at hball_le_sum; exact hball_le_sum.trans (mul_le_mul_left hS3 _)
      _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (C₃ *
            (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ) := by
          rw [ENNReal.ofReal_ofNat]; exact mul_le_mul_right hchild _
      _ = ENNReal.ofReal (3 * (C₃ *
            (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ)) :=
          (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ) * r ^ τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ ≤
              (9 * ((M : ℝ) + 2)) ^ τ * r ^ τ := by
            rw [← Real.mul_rpow (by positivity) hr.le]
            exact Real.rpow_le_rpow Metric.diam_nonneg hsmall_diam hτ0
          calc 3 * (C₃ * (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ)
              ≤ 3 * (C₃ * ((9 * ((M : ℝ) + 2)) ^ τ * r ^ τ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC₃.le) (by norm_num)
            _ = (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) * r ^ τ := by ring
            _ ≤ max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ) * r ^ τ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hB_card_lo : X / 2 ≤ (B.card : ℝ) := div_two_le_card_sparseBurstRange hX
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hB_card_lo
    have hS_le_B : S.card ≤ B.card := Finset.card_le_card Finset.inter_subset_left
    let u : ℝ := (S.card : ℝ) / (B.card : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one hB_pos).mpr (Nat.cast_le.mpr hS_le_B)
    have hu_le_rpow : u ≤ u ^ τ := by
      rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
      · rw [← hu_eq]; exact Real.rpow_nonneg le_rfl τ
      · conv_lhs => rw [← Real.rpow_one u]
        exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hτ1
    have hK_le : (K : ℝ) ≤ 16 * r * X ^ 2 * q ^ 2 + 1 := by
      dsimp only [K]; push_cast
      linarith [Nat.floor_le (show 0 ≤ 16 * r * X ^ 2 * q ^ 2 by positivity)]
    have hS_real : (S.card : ℝ) ≤ 80 * r * X ^ 2 * q ^ 2 := by
      have hS_K : (S.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast hS_le_K
      linarith
    have hu_le_bound : u ≤ 160 * r * X * q ^ 2 := by
      dsimp only [u]
      rw [div_le_iff₀ hB_pos]
      have hmul := mul_le_mul_of_nonneg_left hB_card_lo
        (show 0 ≤ 160 * r * X * q ^ 2 by positivity)
      linarith [show 160 * r * X * q ^ 2 * (X / 2) = 80 * r * X ^ 2 * q ^ 2 by ring]
    have hcoeff_eq : (S.card : ℝ≥0∞) * (B.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_natCast B.card,
        ← ENNReal.ofReal_inv_of_pos hB_pos, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      dsimp only [u]; rw [div_eq_mul_inv]
    calc μ (Metric.ball x r)
        ≤ ((S.card : ℝ≥0∞) * (B.card : ℝ≥0∞)⁻¹) *
            μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) := by
          rwa [← mul_assoc] at hball_le_sum
      _ ≤ ENNReal.ofReal u * ENNReal.ofReal (C₃ * (1 / (X * q ^ 2)) ^ τ) := by
          rw [hcoeff_eq]; exact mul_le_mul_right hparent _
      _ = ENNReal.ofReal (u * (C₃ * (1 / (X * q ^ 2)) ^ τ)) :=
          (ENNReal.ofReal_mul hu0).symm
      _ ≤ ENNReal.ofReal (max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ) * r ^ τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hu_rpow_le : u ^ τ ≤ (160 * r * X * q ^ 2) ^ τ :=
            Real.rpow_le_rpow hu0 hu_le_bound hτ0
          have hcancel : (160 * r * X * q ^ 2) ^ τ * (1 / (X * q ^ 2)) ^ τ =
              (160 : ℝ) ^ τ * r ^ τ := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by norm_num) hr.le]
            congr 1; field_simp
          calc u * (C₃ * (1 / (X * q ^ 2)) ^ τ)
              ≤ u ^ τ * (C₃ * (1 / (X * q ^ 2)) ^ τ) :=
                mul_le_mul_of_nonneg_right hu_le_rpow (by positivity)
            _ ≤ (160 * r * X * q ^ 2) ^ τ * (C₃ * (1 / (X * q ^ 2)) ^ τ) :=
                mul_le_mul_of_nonneg_right hu_rpow_le (by positivity)
            _ = C₃ * ((160 * r * X * q ^ 2) ^ τ * (1 / (X * q ^ 2)) ^ τ) := by ring
            _ = (C₃ * (160 : ℝ) ^ τ) * r ^ τ := by rw [hcancel]; ring
            _ ≤ max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ) * r ^ τ :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Mass Distribution Principle lower bound on `sparseCantorSet`**: for any sparse sequence
`nSeq` satisfying `IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε` with `2 ≤ N`, `2 ≤ M`, `2 ≤ A₁ ^ N`, and
`4 ≤ (2 ^ (N - 1)) ^ (ε / 2)`,
`ENNReal.ofReal (min s_{N, A₁}(M) g_{N, A₁ A₂, A₁}(M) / (1 + ε)) ≤ dimH (sparseCantorSet ...)`. -/
theorem ofReal_le_dimH_sparseCantorSet {nSeq : ℕ → ℕ} {N M : ℕ} {c₁ c₂ A₁ A₂ ε : ℝ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂)
    (hε : 0 < ε) (hA₁_pow : 2 ≤ A₁ ^ N)
    (hN_eps : 4 ≤ ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2))
    (hs : IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε) :
    ENNReal.ofReal
      (min (singleTruncStageExp N M A₁) (mixedTruncStageExp N M (A₁ * A₂) A₁) / (1 + ε)) ≤
      dimH (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) := by
  set τ := min (singleTruncStageExp N M A₁) (mixedTruncStageExp N M (A₁ * A₂) A₁) / (1 + ε)
  set μ := sparseDualMeasure nSeq N M c₁ c₂ A₁ A₂
  set E := sparseCantorSet nSeq N M c₁ c₂ A₁ A₂
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hA₂0 : 0 < A₂ := zero_lt_one.trans_le hA₂
  have hs0 : 0 ≤ singleTruncStageExp N M A₁ := singleTruncStageExp_nonneg N M A₁
  have hg0 : 0 ≤ mixedTruncStageExp N M (A₁ * A₂) A₁ :=
    mixedTruncStageExp_nonneg N M (A₁ * A₂) A₁
  have hs1 : singleTruncStageExp N M A₁ ≤ 1 :=
    singleTruncStageExp_le_one_of_two_le_pow M hA₁0 hA₁_pow
  have hτ0 : 0 ≤ τ := div_nonneg (le_min hs0 hg0) (by linarith)
  have hτ1 : τ ≤ 1 := (div_le_self (le_min hs0 hg0) (by linarith)).trans (min_le_of_left_le hs1)
  have := isProbabilityMeasure_sparseDualMeasure nSeq N hM1 hA₁ hA₂
    hs.one_le_burst₁ hs.one_le_burst₂
  have hsupp : μ Eᶜ = 0 := sparseDualMeasure_compl_sparseCantorSet hs.one_le_zero hs.step_two hN1
    hM1 hA₁ hA₂ hs.one_le_burst₁ hs.one_le_burst₂
  obtain ⟨C₃, hC₃, hholder⟩ := sparseDualMeasure_basicCylinder_holder hN hM1 hc₁ hc₂ hA₁ hA₂ hε
    hA₁_pow hN_eps hs
  obtain ⟨c_min, hc_min_pos, hc_min⟩ := exists_pos_mul_le_sparseDualMeasure_succ_of_nonburst
    hs.one_le_zero hs.step_two hN1 hM1 hA₁ hA₂ hs.one_le_burst₁ hs.one_le_burst₂
  let c₀ : ℝ≥0∞ := min c_min 1
  have hc₀_pos : 0 < c₀ := lt_min hc_min_pos zero_lt_one
  have hc₀_ne_top : c₀ ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hc₀_real_pos : 0 < c₀.toReal := ENNReal.toReal_pos hc₀_pos.ne' hc₀_ne_top
  let C_word : ℝ := c₀.toReal⁻¹ * C₃ * (12 * ((M : ℝ) + 2) ^ 3) ^ τ
  let C_burst : ℝ := max (3 * C₃ * (9 * ((M : ℝ) + 2)) ^ τ) (C₃ * (160 : ℝ) ^ τ)
  let C₄ : ℝ := max C_word C_burst
  have hC₄_pos : 0 < C₄ := lt_of_lt_of_le (by positivity : 0 < C_word) (le_max_left _ _)
  refine ofReal_le_dimH_of_measure_ball_le (μ := μ) hsupp hC₄_pos zero_lt_one
    fun x hx r hr _ ↦ ?_
  obtain ⟨n, hsub, y, hy, hdiff⟩ := exists_max_contained_level hN hM hs hx hr
  set a := cfDigit x
  have ha_all : ∀ m, a ∈ sparsePrefixSet nSeq N M c₁ c₂ A₁ A₂ m :=
    fun m ↦ (mem_sparseBasicCylinder_cfDigit hx m).1
  have hcases := sparseIndex_four_cases hs.one_le_zero hs.step_two N (m := n + 1) (by omega)
  generalize hk_eq : sparseBlockIdx nSeq (n + 1) = k at hcases
  have hmono : StrictMono nSeq :=
    strictMono_nat_of_lt_succ fun j ↦ by have := hs.step_two j; omega
  rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hm1 | hm2
  · -- Case 1: `n + 1` is a `[1, M]` word slot
    have hnot1 : ∀ j, n + 1 ≠ nSeq j := fun j hj ↦ by
      have hpad := sparsePadStart_lt_nSeq hs.one_le_zero hs.step_two N k
      have hj_idx := (sparseBlockIdx_eq_iff hmono (by omega) j).mpr
        ⟨hj ▸ sparseBlockStart_lt_nSeq hs.one_le_zero hs.step_two j, by omega⟩
      have hjk : k = j := hk_eq.symm.trans hj_idx; subst hjk; omega
    have hnot2 : ∀ j, n + 1 ≠ nSeq j + 1 := fun j hj ↦ by
      have hpad := sparsePadStart_lt_nSeq hs.one_le_zero hs.step_two N k
      have hj_lt : sparseBlockStart nSeq j < n + 1 :=
        (sparseBlockStart_lt_nSeq hs.one_le_zero hs.step_two j).trans (by omega)
      have hj_idx := (sparseBlockIdx_eq_iff hmono (by omega) j).mpr ⟨hj_lt, by omega⟩
      have hjk : k = j := hk_eq.symm.trans hj_idx; subst hjk; omega
    have hdiam_n1 := word_slot_diam_le hM hs hx hy hr hsub hdiff hlo hhi
    have hball_le_Jn : μ (Metric.ball x r) ≤
        μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) := by
      have hsplit : Metric.ball x r ⊆ (Metric.ball x r ∩ E) ∪ Eᶜ := fun z hz ↦ by
        by_cases hzE : z ∈ E
        · exact Or.inl ⟨hz, hzE⟩
        · exact Or.inr hzE
      calc μ (Metric.ball x r)
          ≤ μ ((Metric.ball x r ∩ E) ∪ Eᶜ) := measure_mono hsplit
        _ ≤ μ (Metric.ball x r ∩ E) + μ Eᶜ := measure_union_le _ _
        _ = μ (Metric.ball x r ∩ E) := by rw [hsupp, add_zero]
        _ ≤ μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) := measure_mono hsub
    have hstep := (mul_le_mul_left (min_le_left c_min 1) _).trans
      (hc_min hnot1 hnot2 (ha_all (n + 1)))
    have hJn_le : μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n) ≤
        c₀⁻¹ * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) := by
      calc μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)
          = c₀⁻¹ * (c₀ * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_ne_top, one_mul]
        _ ≤ c₀⁻¹ * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) :=
            mul_le_mul_right hstep _
    have hc₀_inv : c₀⁻¹ = ENNReal.ofReal (c₀.toReal⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hc₀_real_pos, ENNReal.ofReal_toReal hc₀_ne_top]
    calc μ (Metric.ball x r)
        ≤ c₀⁻¹ * μ (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1)) :=
          hball_le_Jn.trans hJn_le
      _ ≤ ENNReal.ofReal (c₀.toReal⁻¹) * ENNReal.ofReal (C₃ *
            (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ) := by
          rw [hc₀_inv]; exact mul_le_mul_right ((hholder x hx).2.2 (n + 1)) _
      _ = ENNReal.ofReal (c₀.toReal⁻¹ * (C₃ *
            (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (C₄ * r ^ τ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ ≤
              (12 * ((M : ℝ) + 2) ^ 3) ^ τ * r ^ τ := by
            rw [← Real.mul_rpow (by positivity) hr.le]
            exact Real.rpow_le_rpow Metric.diam_nonneg hdiam_n1 hτ0
          calc c₀.toReal⁻¹ * (C₃ *
                (Metric.diam (sparseBasicCylinder nSeq N M c₁ c₂ A₁ A₂ a (n + 1))) ^ τ)
              ≤ c₀.toReal⁻¹ * (C₃ * ((12 * ((M : ℝ) + 2) ^ 3) ^ τ * r ^ τ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC₃.le) (by positivity)
            _ = C_word * r ^ τ := by dsimp [C_word]; ring
            _ ≤ C₄ * r ^ τ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Padding case: impossible since `sparseDigitFinset (n + 1) = {2}`
    exfalso
    have hpad_fin := sparseDigitFinset_of_pad hs.one_le_zero hs.step_two N M c₁ c₂ A₁ A₂ hlo hhi
    have hx2 : cfDigit x (n + 1) = 2 := by
      have hm := hx.2 (n + 1) (by omega); rwa [hpad_fin, Finset.mem_singleton] at hm
    have hy2 : cfDigit y (n + 1) = 2 := by
      have hm := hy.2.2 (n + 1) (by omega); rwa [hpad_fin, Finset.mem_singleton] at hm
    exact hdiff (hy2.trans hx2.symm)
  · -- Case 2: `n + 1 = nSeq k` (1st burst slot)
    have hn_eq : n = nSeq k - 1 := by omega
    have hburst_bd := burst_ball_measure_bound (c := c₁) (A := A₁) (n := n) hN hM hA₁ hA₂ hs
      hτ0 hτ1 hC₃ hx hr hsub (hm1 ▸ hs.one_le_burst₁ k)
      (by rw [hm1, sparseDigitFinset_nSeq])
      (fun d hd ↦ by
        rw [hm1] at hd ⊢; rw [hn_eq]
        exact sparseDualMeasure_nSeq_update hs.one_le_zero hs.step_two hN1 hM1 hA₁ hA₂
          hs.one_le_burst₁ hs.one_le_burst₂ (ha_all (nSeq k - 1)) hd)
      (by rw [hm1, hn_eq]; exact (hholder x hx).1 k)
      ((hholder x hx).2.2 (n + 1))
      (first_burst_diam_le hM hs hx hy hr hsub hdiff hm1)
    exact hburst_bd.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · -- Case 3: `n + 1 = nSeq k + 1` (2nd burst slot)
    have hn_eq : n = nSeq k := by omega
    have hX2_eq : (c₂ / A₂) * A₂ ^ (n + 1) = c₂ * A₂ ^ nSeq k := by
      rw [hm2, pow_succ]; field_simp [hA₂0.ne']
    have hburst_eq : sparseBurstRange (c₂ / A₂) A₂ (n + 1) = sparseBurstRange c₂ A₂ (nSeq k) := by
      rw [sparseBurstRange_def, sparseBurstRange_def, hX2_eq,
        show 2 * (c₂ / A₂) * A₂ ^ (n + 1) = 2 * c₂ * A₂ ^ nSeq k by
          rw [mul_assoc, hX2_eq]; ring]
    have hburst_bd := burst_ball_measure_bound (c := c₂ / A₂) (A := A₂) (n := n) hN hM hA₁ hA₂ hs
      hτ0 hτ1 hC₃ hx hr hsub (hX2_eq ▸ hs.one_le_burst₂ k)
      (by rw [hburst_eq, hm2, sparseDigitFinset_nSeq_add_one hs.one_le_zero hs.step_two])
      (fun d hd ↦ by
        rw [hburst_eq] at hd ⊢; rw [hm2, hn_eq]
        exact sparseDualMeasure_nSeq_add_one_update hs.one_le_zero hs.step_two hN1 hM1 hA₁ hA₂
          hs.one_le_burst₁ hs.one_le_burst₂ (ha_all (nSeq k)) hd)
      (by rw [hX2_eq, hn_eq]; exact (hholder x hx).2.1 k)
      ((hholder x hx).2.2 (n + 1))
      (second_burst_diam_le hN hM hs hx hy hsub hdiff hm2)
    exact hburst_bd.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end GeneralBallFrostman

/-! ### Section 2: Master Sparse Lower Bound, Boundary Emptiness, and Theorem 1.7 -/

section MasterLowerBoundAndTheorem17

/-- **Master Sparse Consecutive-Band Lower Bound**: for any frequent index predicate
`P : ℕ → Prop` and any target set `S : Set ℝ` containing `sparseCantorSet nSeq N M c₁ c₂ A₁ A₂`
whenever `nSeq` is sparse (`IsSparseSeq`) and supported in `P`,
`ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) ≤ dimH S`. -/
theorem le_dimH_of_forall_sparseCantorSet_subset {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n)
    {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂)
    (hband : A₂ = 1 → 1 ≤ c₂) {S : Set ℝ}
    (hsub : ∀ {N M : ℕ} {ε : ℝ} {nSeq : ℕ → ℕ},
      2 ≤ N → 2 ≤ M → 0 < ε →
      IsSparseSeq nSeq N M c₁ c₂ A₁ A₂ ε → (∀ k, P (nSeq k)) →
      sparseCantorSet nSeq N M c₁ c₂ A₁ A₂ ⊆ S) :
    ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) ≤ dimH S := by
  set L : ℝ := min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)
  have h12 : 1 < A₁ * A₂ := one_lt_mul_of_lt_of_le hA₁ hA₂
  rcases le_or_gt L 0 with hL0 | hL_pos
  · rw [ENNReal.ofReal_of_nonpos hL0]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
    have hr_lt : r.toReal < L := ENNReal.toReal_lt_of_lt_ofReal hr
    let t : ℝ := (max r.toReal 0 + L) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_right r.toReal 0]
    have hr_le_t : r.toReal ≤ t := by dsimp [t]; linarith [le_max_left r.toReal 0]
    have ht_lt : t < L := by dsimp [t]; linarith [max_lt hr_lt hL_pos]
    let ε : ℝ := (L - t) / (2 * t)
    have hε : 0 < ε := div_pos (sub_pos.mpr ht_lt) (by linarith)
    let t' : ℝ := t * (1 + ε)
    have ht'_lt : t' < L := by
      have : t' = (t + L) / 2 := by dsimp [t', ε]; field_simp [ht_pos.ne']; ring
      linarith
    have ht'_s : t' < singleCritExp A₁ := ht'_lt.trans_le (min_le_left _ _)
    have ht'_g : t' < mixedCritExp (A₁ * A₂) A₁ := ht'_lt.trans_le (min_le_right _ _)
    have hevM1 := (tendsto_singleTruncExp hA₁).eventually (lt_mem_nhds ht'_s)
    have hevM2 := (tendsto_mixedTruncExp h12 hA₁).eventually (lt_mem_nhds ht'_g)
    have hevM3 : ∀ᶠ M : ℕ in atTop, 2 ≤ M := eventually_ge_atTop 2
    obtain ⟨M, hM, hMs, hMg⟩ := (hevM3.and (hevM1.and hevM2)).exists
    have hM1 : 1 ≤ M := by omega
    have hevN1 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
    have hevN2 := (tendsto_singleTruncStageExp hM1 hA₁).eventually (lt_mem_nhds hMs)
    have hevN3 := (tendsto_mixedTruncStageExp hM1 h12 hA₁).eventually (lt_mem_nhds hMg)
    have hevN4 : ∀ᶠ N : ℕ in atTop, 2 ≤ A₁ ^ N :=
      (tendsto_pow_atTop_atTop_of_one_lt hA₁).eventually_ge_atTop 2
    have hevN5 : ∀ᶠ N : ℕ in atTop, 4 ≤ ((2 : ℝ) ^ ((N - 1 : ℕ) : ℝ)) ^ (ε / 2) := by
      have hbase : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) := Real.one_lt_rpow (by norm_num) (half_pos hε)
      have htend := (tendsto_pow_atTop_atTop_of_one_lt hbase).comp
        (tendsto_sub_atTop_nat 1)
      exact (htend.eventually_ge_atTop 4).mono fun N hN ↦ by
        refine hN.trans_eq ?_
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (ε / 2),
          Real.rpow_mul zero_le_two]
    obtain ⟨N, hN, hNs, hNg, hA₁_pow, hN_eps⟩ :=
      (hevN1.and (hevN2.and (hevN3.and (hevN4.and hevN5)))).exists
    obtain ⟨nSeq, hs, hPn⟩ :=
      exists_isSparseSeq_of_frequently (M := M) hP hN hc₁ hc₂ hA₁ hA₂ hband hε
    have ht_le_τ : t ≤ min (singleTruncStageExp N M A₁)
        (mixedTruncStageExp N M (A₁ * A₂) A₁) / (1 + ε) := by
      rw [le_div_iff₀ (by linarith)]
      exact le_min hNs.le hNg.le
    calc r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_ne_top).symm
      _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hr_le_t
      _ ≤ ENNReal.ofReal (min (singleTruncStageExp N M A₁)
            (mixedTruncStageExp N M (A₁ * A₂) A₁) / (1 + ε)) := ENNReal.ofReal_le_ofReal ht_le_τ
      _ ≤ dimH (sparseCantorSet nSeq N M c₁ c₂ A₁ A₂) :=
            ofReal_le_dimH_sparseCantorSet hN hM hc₁ hc₂ hA₁ hA₂ hε hA₁_pow hN_eps hs
      _ ≤ dimH S := dimH_mono (hsub hN hM hε hs hPn)

/-- Sharp boundary emptiness of `consecBandSet c₁ c₂ A₁ A₂` when `0 < c₂`, `0 ≤ A₂`, and
`A₂ < 1`: eventually `2 * c₂ * A₂ ^ n < 1` so no integer partial quotient can lie in
`[c₂ * A₂ ^ n, 2 * c₂ * A₂ ^ n)`. -/
theorem consecBandSet_eq_empty_of_lt_one {c₁ c₂ A₁ A₂ : ℝ} (hc₂ : 0 < c₂) (hA₂0 : 0 ≤ A₂)
    (hA₂1 : A₂ < 1) : consecBandSet c₁ c₂ A₁ A₂ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_consecBandSet_iff] at hx
  rcases eq_or_lt_of_le hA₂0 with rfl | hA₂_pos
  · obtain ⟨n, ⟨_, _, _, hlt⟩, hn1⟩ := (hx.2.and_eventually (eventually_ge_atTop 1)).exists
    rw [zero_pow (by omega : n ≠ 0), mul_zero] at hlt
    exact not_lt_of_ge (Nat.cast_nonneg (cfDigit x (n + 1))) hlt
  · have htend : Tendsto (fun n : ℕ ↦ 2 * c₂ * A₂ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA₂0 hA₂1).const_mul (2 * c₂)
    have hev : ∀ᶠ n : ℕ in atTop, 2 * c₂ * A₂ ^ n < 1 := htend.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨n, ⟨_, _, hlo, hhi⟩, hlt1⟩ := (hx.2.and_eventually hev).exists
    have hd_pos : 0 < cfDigit x (n + 1) := by
      have : (0 : ℝ) < (cfDigit x (n + 1) : ℝ) := lt_of_lt_of_le (by positivity) hlo
      exact_mod_cast this
    have hd_ge1 : (1 : ℝ) ≤ (cfDigit x (n + 1) : ℝ) := Nat.one_le_cast.mpr hd_pos
    linarith

/-- Sharp boundary emptiness of `consecBandSet c₁ c₂ A₁ 1` when `0 < c₂` and `c₂ ≤ 1 / 2`:
`[c₂, 2 * c₂) ⊆ (0, 1)` contains no natural number. -/
theorem consecBandSet_eq_empty_of_eq_one_of_le_half {c₁ c₂ A₁ : ℝ} (hc₂ : 0 < c₂)
    (hc₂_half : c₂ ≤ 1 / 2) : consecBandSet c₁ c₂ A₁ 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_consecBandSet_iff] at hx
  obtain ⟨n, _, _, hlo, hhi⟩ := hx.2.exists
  simp only [one_pow, mul_one] at hlo hhi
  have hd_pos : 0 < cfDigit x (n + 1) := by
    have : (0 : ℝ) < (cfDigit x (n + 1) : ℝ) := lt_of_lt_of_le hc₂ hlo
    exact_mod_cast this
  have hd_ge1 : (1 : ℝ) ≤ (cfDigit x (n + 1) : ℝ) := Nat.one_le_cast.mpr hd_pos
  linarith

/-- Hausdorff dimension of the consecutive-band set `consecBandSet c₁ c₂ A₁ A₂` with general
positive coefficients: for `0 < c₁`, `0 < c₂`, `1 < A₁`, `1 ≤ A₂`, and the sharp non-emptiness
boundary condition `A₂ = 1 → 1 / 2 < c₂`,
`dimH (consecBandSet c₁ c₂ A₁ A₂) =
  ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁))`. -/
theorem dimH_consecBandSet {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hA₁ : 1 < A₁)
    (hA₂ : 1 ≤ A₂) (hband : A₂ = 1 → 1 / 2 < c₂) :
    dimH (consecBandSet c₁ c₂ A₁ A₂) =
      ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) := by
  refine le_antisymm
    (dimH_consecBandSet_le hc₁ hc₂ hA₁ (zero_lt_one.trans_le hA₂)
      (one_lt_mul_of_lt_of_le hA₁ hA₂)) ?_
  by_cases hA₂_eq : A₂ = 1 ∧ c₂ < 1
  · rcases hA₂_eq with ⟨rfl, hc₂_lt⟩
    have hc₂_gt : 1 / 2 < c₂ := hband rfl
    have hsub1 : consecBandSet c₁ 1 A₁ 1 ⊆ consecBandSet c₁ c₂ A₁ 1 := by
      intro x hx
      rw [mem_consecBandSet_iff] at hx ⊢
      refine ⟨hx.1, hx.2.mono fun n ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
      simp only [one_pow, mul_one] at h3 h4 ⊢
      have hd_eq : cfDigit x (n + 1) = 1 := by
        have hlo1 : 1 ≤ cfDigit x (n + 1) := by exact_mod_cast h3
        have hhi2 : cfDigit x (n + 1) < 2 := by exact_mod_cast h4
        omega
      rw [hd_eq, Nat.cast_one]
      exact ⟨h1, h2, hc₂_lt.le, by linarith⟩
    refine (le_dimH_of_forall_sparseCantorSet_subset (P := fun _ ↦ True)
      (Eventually.of_forall fun _ ↦ trivial).frequently hc₁ zero_lt_one hA₁ le_rfl
      (fun _ ↦ le_rfl) fun _ _ _ hs _ ↦
        sparseCantorSet_subset_consecBandSet hs.one_le_zero hs.step_two _ _ _ _ _ _).trans
      (dimH_mono hsub1)
  · have hband1 : A₂ = 1 → 1 ≤ c₂ := fun h ↦ by
      by_contra hlt; exact hA₂_eq ⟨h, not_le.mp hlt⟩
    exact le_dimH_of_forall_sparseCantorSet_subset (P := fun _ ↦ True)
      (Eventually.of_forall fun _ ↦ trivial).frequently hc₁ hc₂ hA₁ hA₂ hband1
      fun _ _ _ hs _ ↦
        sparseCantorSet_subset_consecBandSet hs.one_le_zero hs.step_two _ _ _ _ _ _

/-- Hausdorff dimension of the unit-coefficient consecutive-band set `unitConsecBandSet A₁ A₂`:
for `1 < A₁` and `1 ≤ A₂`,
`dimH (unitConsecBandSet A₁ A₂) =
  ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁))`. -/
theorem dimH_unitConsecBandSet {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) :
    dimH (unitConsecBandSet A₁ A₂) =
      ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) := by
  rw [unitConsecBandSet_def]
  exact dimH_consecBandSet zero_lt_one zero_lt_one hA₁ hA₂ fun _ ↦ by norm_num

/-- Sharpness counterexample for `unitConsecBandSet A₁ A₂` when `A₂ < 1`: at `A₁ = 4 > 1` and
`A₂ = 1 / 2`, the product `A₁ * A₂ = 2 > 1` satisfies
`1 / 2 < min (singleCritExp 4) (mixedCritExp (4 * (1 / 2)) 4)`, yet
`unitConsecBandSet 4 (1 / 2) = ∅` has Hausdorff dimension `0`. -/
theorem erratum_unitConsecBandSet_lt_one_counterexample :
    unitConsecBandSet 4 (1 / 2) = ∅ ∧
      dimH (unitConsecBandSet 4 (1 / 2)) = 0 ∧
      (1 / 2 : ℝ) < min (singleCritExp 4) (mixedCritExp (4 * (1 / 2)) 4) ∧
      dimH (unitConsecBandSet 4 (1 / 2)) ≠
        ENNReal.ofReal (min (singleCritExp 4) (mixedCritExp (4 * (1 / 2)) 4)) := by
  have hemp : unitConsecBandSet 4 (1 / 2) = ∅ := by
    rw [unitConsecBandSet_def]
    exact consecBandSet_eq_empty_of_lt_one zero_lt_one (by norm_num) (by norm_num)
  have hmin : (1 / 2 : ℝ) < min (singleCritExp 4) (mixedCritExp (4 * (1 / 2)) 4) :=
    lt_min (half_lt_singleCritExp (by norm_num))
      (half_lt_mixedCritExp_and_lt_one (by norm_num) (by norm_num) (by norm_num)).1
  have hpos : (0 : ℝ≥0∞) <
      ENNReal.ofReal (min (singleCritExp 4) (mixedCritExp (4 * (1 / 2)) 4)) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  refine ⟨hemp, by rw [hemp, dimH_empty], hmin, ?_⟩
  rw [hemp, dimH_empty]; exact hpos.ne

end MasterLowerBoundAndTheorem17

end Papers.arxiv_2208_09091
