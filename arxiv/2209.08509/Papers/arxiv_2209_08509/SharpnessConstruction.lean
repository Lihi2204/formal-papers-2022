module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess
public import Papers.arxiv_2209_08509.GreedySequence

/-!
# Ruzsa Block-Union Complement and Sharpness of Second-Order Excess

This module constructs the Ruzsa block-union exact additive complement `fangSandorB` associated
with the greedy super-lacunary sequence `fangSandorA` and establishes the sharpness results
(Theorem 2, the abstract subsequence little-o formulation, and Theorem D) of Jin-Hui Fang and
Csaba Sándor, *"Additive completition of thin sets"* (`arXiv:2209.08509v1`), in Lean with standard
axioms:

1. **Block multipliers, optimal modular covers, and Ruzsa block-union complement**: defines
   `fangSandorQ`, `fangSandorU`, and `fangSandorB`, proving the floor-division inequalities
   `q_j (j + 1)^4 a_j < a_{j+1} < (q_j + 1) (j + 1)^4 a_j` for `j ≥ 1`, `fangSandorB ⊆ Set.Ici 1`,
   and `fangSandorA.IsExactAdditiveComplement fangSandorB`.
2. **Prefix counting bounds, subsequence excess bound, Theorem 2, and Theorem D**: proves
   block-union prefix bounds on `[q_j a_j, (q_{j+1} - 1) a_{j+1}]`, the quantitative upper bound at
   `x_k = a_{n_k + 1}`, coboundedness of `fangSandorRatio fangSandorA fangSandorB`, the `EReal`
   `liminf ≤ 1` sharpness theorem over both `ℝ` and `ℕ`, the abstract `IsLittleO` second-order
   excess sharpness theorem, and the Chen–Fang first-order sharpness theorem.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

/-! ### 1. Block multipliers, optimal modular covers, and Ruzsa block-union complement -/

section BlockUnionComplement

/-- Block multiplier sequence `q_j = ⌊a_{j+2} / ((j + 1)^4 a_{j+1})⌋` in 0-indexed notation. -/
@[expose] def fangSandorQ (j : ℕ) : ℕ :=
  fangSandorSeq (j + 1) / ((j + 1) ^ 4 * fangSandorSeq j)

/-- Definitional unfolding of `fangSandorQ`. -/
theorem fangSandorQ_def (j : ℕ) :
    fangSandorQ j = fangSandorSeq (j + 1) / ((j + 1) ^ 4 * fangSandorSeq j) := rfl

private lemma max_four_sq_le_fangSandorQ (j : ℕ) :
    max 4 ((j + 1) ^ 2) ≤ fangSandorQ j := by
  rw [fangSandorQ_def]
  have hden_pos : 0 < (j + 1) ^ 4 * fangSandorSeq j :=
    Nat.mul_pos (by positivity) (one_le_fangSandorSeq j)
  exact (Nat.le_div_iff_mul_le hden_pos).mpr (max_four_sq_mul_pow_four_le_fangSandorSeq_succ j)

/-- Every block multiplier satisfies `2 ≤ fangSandorQ j`. -/
theorem two_le_fangSandorQ (j : ℕ) : 2 ≤ fangSandorQ j :=
  le_trans (by decide : 2 ≤ 4) ((le_max_left _ _).trans (max_four_sq_le_fangSandorQ j))

/-- Quadratic lower bound `(j + 1) ^ 2 ≤ fangSandorQ j` for every `j : ℕ`. -/
theorem sq_add_one_le_fangSandorQ (j : ℕ) : (j + 1) ^ 2 ≤ fangSandorQ j :=
  (le_max_right _ _).trans (max_four_sq_le_fangSandorQ j)

/-- Defining floor upper inequality `fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j ≤
fangSandorSeq (j + 1)`. -/
theorem fangSandorQ_mul_pow_four_le (j : ℕ) :
    fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j ≤ fangSandorSeq (j + 1) := by
  rw [fangSandorQ_def, mul_assoc]
  exact Nat.div_mul_le_self _ _

/-- Strict lower floor inequality `fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j <
fangSandorSeq (j + 1)` for every `1 ≤ j`. -/
theorem fangSandorQ_mul_pow_four_lt_of_pos {j : ℕ} (hj : 1 ≤ j) :
    fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j < fangSandorSeq (j + 1) := by
  refine lt_of_le_of_ne (fangSandorQ_mul_pow_four_le j) fun heq ↦ ?_
  exact fangSandorSeq_succ_not_dvd_of_pos hj ⟨fangSandorQ j, by linarith⟩

/-- Strict upper floor inequality `fangSandorSeq (j + 1) <
(fangSandorQ j + 1) * (j + 1) ^ 4 * fangSandorSeq j` for every `j : ℕ`. -/
theorem fangSandorSeq_succ_lt_succ_fangSandorQ (j : ℕ) :
    fangSandorSeq (j + 1) < (fangSandorQ j + 1) * (j + 1) ^ 4 * fangSandorSeq j := by
  have hden_pos : 0 < (j + 1) ^ 4 * fangSandorSeq j :=
    Nat.mul_pos (by positivity) (one_le_fangSandorSeq j)
  have hlt := Nat.lt_div_mul_add hden_pos (a := fangSandorSeq (j + 1))
  rw [← fangSandorQ_def] at hlt
  have hrew : fangSandorQ j * ((j + 1) ^ 4 * fangSandorSeq j) + (j + 1) ^ 4 * fangSandorSeq j =
      (fangSandorQ j + 1) * (j + 1) ^ 4 * fangSandorSeq j := by ring
  omega

private lemma fangSandorQ_mul_seq_le (j : ℕ) :
    fangSandorQ j * fangSandorSeq j ≤ fangSandorSeq (j + 1) := by
  have hp : 1 ≤ (j + 1) ^ 4 := Nat.one_le_pow 4 (j + 1) (Nat.succ_pos j)
  calc fangSandorQ j * fangSandorSeq j
      ≤ fangSandorQ j * ((j + 1) ^ 4 * fangSandorSeq j) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
    _ = fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j := (mul_assoc _ _ _).symm
    _ ≤ fangSandorSeq (j + 1) := fangSandorQ_mul_pow_four_le j

/-- Optimal modular-covering finite subset `U_j ⊆ Finset.Icc 1 (fangSandorSeq j)` of cardinality
`fangSandorA.modCoverNum (fangSandorSeq j)` for block `j`. -/
@[expose] noncomputable def fangSandorU (j : ℕ) : Finset ℕ :=
  (Set.exists_finset_Icc_modCover (A := fangSandorA) (one_le_fangSandorSeq j)
    ⟨fangSandorSeq j, ⟨j, rfl⟩, Set.mem_Iic.mpr le_rfl⟩).choose

/-- Definitional unfolding of `fangSandorU`. -/
theorem fangSandorU_def (j : ℕ) :
    fangSandorU j =
      (Set.exists_finset_Icc_modCover (A := fangSandorA) (one_le_fangSandorSeq j)
        ⟨fangSandorSeq j, ⟨j, rfl⟩, Set.mem_Iic.mpr le_rfl⟩).choose := rfl

/-- Inclusion `fangSandorU j ⊆ Finset.Icc 1 (fangSandorSeq j)`. -/
theorem fangSandorU_subset (j : ℕ) : fangSandorU j ⊆ Finset.Icc 1 (fangSandorSeq j) :=
  (Set.exists_finset_Icc_modCover (A := fangSandorA) (one_le_fangSandorSeq j)
    ⟨fangSandorSeq j, ⟨j, rfl⟩, Set.mem_Iic.mpr le_rfl⟩).choose_spec.1

@[simp, grind =]
theorem card_fangSandorU (j : ℕ) :
    #(fangSandorU j) = fangSandorA.modCoverNum (fangSandorSeq j) :=
  (Set.exists_finset_Icc_modCover (A := fangSandorA) (one_le_fangSandorSeq j)
    ⟨fangSandorSeq j, ⟨j, rfl⟩, Set.mem_Iic.mpr le_rfl⟩).choose_spec.2.1

/-- Modular residue-covering property of `fangSandorU j` modulo `fangSandorSeq j`. -/
theorem fangSandorU_modCover (j : ℕ) (r : ZMod (fangSandorSeq j)) :
    ∃ a ∈ fangSandorA ∩ Set.Iic (fangSandorSeq j), ∃ u ∈ fangSandorU j,
      ((a + u : ℕ) : ZMod (fangSandorSeq j)) = r :=
  (Set.exists_finset_Icc_modCover (A := fangSandorA) (one_le_fangSandorSeq j)
    ⟨fangSandorSeq j, ⟨j, rfl⟩, Set.mem_Iic.mpr le_rfl⟩).choose_spec.2.2 r

/-- Ruzsa block-union complement `B = Set.ruzsaBlockUnion fangSandorSeq fangSandorQ fangSandorU`
associated with `fangSandorA`. -/
@[expose] noncomputable def fangSandorB : Set ℕ :=
  Set.ruzsaBlockUnion fangSandorSeq fangSandorQ fangSandorU

/-- Definitional unfolding of `fangSandorB`. -/
theorem fangSandorB_def :
    fangSandorB = Set.ruzsaBlockUnion fangSandorSeq fangSandorQ fangSandorU := rfl

/-- `fangSandorB` consists exclusively of positive integers (`fangSandorB ⊆ Set.Ici 1`). -/
theorem fangSandorB_subset_Ici_one : fangSandorB ⊆ Set.Ici 1 := fun _ hb ↦ by
  rw [fangSandorB_def] at hb
  exact Set.pos_of_mem_ruzsaBlockUnion fangSandorU_subset hb

/-- `(fangSandorA, fangSandorB)` is an exact additive complement (`A + B` cofinite and
`A(x) B(x) / x → 1`). -/
theorem isExactAdditiveComplement_fangSandorA_fangSandorB :
    fangSandorA.IsExactAdditiveComplement fangSandorB := by
  rw [fangSandorB_def]
  have hq_top : Filter.Tendsto fangSandorQ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by
      have hsq := sq_add_one_le_fangSandorQ j
      nlinarith⟩
  have hAq : Filter.Tendsto
      (fun j ↦ (fangSandorA.natCount (fangSandorSeq j) : ℝ) / (fangSandorQ j : ℝ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hc.trans_le (by positivity),
      fun ε hε ↦ Filter.eventually_atTop.mpr ⟨⌈1 / ε⌉₊ + 1, fun j hj ↦ ?_⟩⟩
    rw [natCount_fangSandorA_seq]
    have hq_pos : (0 : ℝ) < (fangSandorQ j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (two_le_fangSandorQ j))
    rw [div_lt_iff₀ hq_pos]
    have hsq : ((j : ℝ) + 1) ^ 2 ≤ (fangSandorQ j : ℝ) := by
      exact_mod_cast sq_add_one_le_fangSandorQ j
    have hj_gt : 1 / ε < (j : ℝ) + 1 := by
      have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hε_mul : 1 < ε * ((j : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hj_gt
      linarith
    push_cast
    nlinarith
  have hA_ratio : Filter.Tendsto
      (fun j ↦ (fangSandorA.natCount (fangSandorSeq (j + 1)) : ℝ) /
        (fangSandorA.natCount (fangSandorSeq j) : ℝ))
      Filter.atTop (nhds 1) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun j ↦ hc.trans_le ?_,
      fun c hc ↦ Filter.eventually_atTop.mpr ⟨⌈1 / (c - 1)⌉₊ + 1, fun j hj ↦ ?_⟩⟩
    · rw [natCount_fangSandorA_seq, natCount_fangSandorA_seq, le_div_iff₀ (by positivity)]
      push_cast
      linarith
    · rw [natCount_fangSandorA_seq, natCount_fangSandorA_seq, div_lt_iff₀ (by positivity)]
      have h1 : 1 / (c - 1) < (j : ℝ) + 1 :=
        (Nat.le_ceil _).trans_lt
          (by exact_mod_cast (Nat.lt_succ_self _).trans_le (Nat.le_succ_of_le hj))
      have hmul := (div_lt_iff₀ (sub_pos.mpr hc)).mp h1
      push_cast
      linarith
  have hU_asymp : Filter.Tendsto
      (fun j ↦ (fangSandorA.natCount (fangSandorSeq j) * #(fangSandorU j) : ℝ) /
        (fangSandorSeq j : ℝ))
      Filter.atTop (nhds 1) := by
    have hmod := Set.tendsto_natCount_mul_modCoverNum_div_of_superLacunary
      (fun a ha ↦ fangSandorA_subset_Ici_one ha) infinite_fangSandorA isSuperLacunary_fangSandorA.2
    refine (hmod.comp strictMono_fangSandorSeq.tendsto_atTop).congr fun j ↦ ?_
    simp only [Function.comp_def, card_fangSandorU]
  exact Set.isExactAdditiveComplement_ruzsaBlockUnion infinite_fangSandorA one_le_fangSandorSeq
    two_le_fangSandorQ fangSandorQ_mul_seq_le fangSandorU_subset fangSandorU_modCover
    hq_top hAq hA_ratio hU_asymp

end BlockUnionComplement

/-! ### 2. Prefix bounds, subsequence upper bound, Theorem 2, and Theorem D -/

section SharpnessTheorems

/-- Discrete block-sum upper bound on `fangSandorB.realCount x` across
`[q_j * a_j, (q_{j+1} - 1) * a_{j+1}]`. -/
theorem fangSandorB_realCount_le_sum {j : ℕ} {x : ℝ}
    (hx_lo : ((fangSandorQ j * fangSandorSeq j : ℕ) : ℝ) ≤ x)
    (hx_hi : x ≤ (((fangSandorQ (j + 1) - 1 : ℕ) * fangSandorSeq (j + 1) : ℕ) : ℝ)) :
    fangSandorB.realCount x ≤
      (⌊x / (fangSandorSeq j : ℝ)⌋₊ - fangSandorQ j + 2) *
        fangSandorA.modCoverNum (fangSandorSeq j) +
      ∑ i ∈ Finset.range j,
        ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
          fangSandorA.modCoverNum (fangSandorSeq i) := by
  rw [fangSandorB_def]
  simpa only [card_fangSandorU] using
    Set.ruzsaBlockUnion_realCount_le one_le_fangSandorSeq two_le_fangSandorQ
      fangSandorQ_mul_seq_le fangSandorU_subset hx_lo hx_hi

private lemma fangSandor_tail_sum_le (j : ℕ) :
    ∑ i ∈ Finset.range j,
      ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
        fangSandorA.modCoverNum (fangSandorSeq i) ≤
      2 * (fangSandorQ j * fangSandorSeq j) := by
  have hterm_le : ∀ i : ℕ,
      ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
        fangSandorA.modCoverNum (fangSandorSeq i) ≤
      fangSandorQ (i + 1) * fangSandorSeq (i + 1) := fun i ↦ by
    have hmi := one_le_fangSandorSeq i
    have hqi2 := two_le_fangSandorQ i
    have hqi1 := two_le_fangSandorQ (i + 1)
    have hgrow_i := fangSandorQ_mul_seq_le i
    have hdiv_ge : fangSandorQ i ≤
        (fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i :=
      (Nat.le_div_iff_mul_le hmi).mpr (by nlinarith)
    have hsub_le :
        (fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2 ≤
          (fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i := by omega
    have hcov_le : fangSandorA.modCoverNum (fangSandorSeq i) ≤ fangSandorSeq i :=
      Set.modCoverNum_le_self hmi ⟨fangSandorSeq i, ⟨i, rfl⟩, Set.mem_Iic.mpr le_rfl⟩
    calc ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
            fangSandorA.modCoverNum (fangSandorSeq i)
        ≤ ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i) * fangSandorSeq i :=
          Nat.mul_le_mul hsub_le hcov_le
      _ ≤ fangSandorQ (i + 1) * fangSandorSeq (i + 1) := Nat.div_mul_le_self _ _
  cases j with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ]
    have hprefix : ∑ i ∈ Finset.range r,
        ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
          fangSandorA.modCoverNum (fangSandorSeq i) ≤
        fangSandorQ (r + 1) * fangSandorSeq (r + 1) := by
      calc ∑ i ∈ Finset.range r,
            ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
              fangSandorA.modCoverNum (fangSandorSeq i)
          ≤ ∑ _i ∈ Finset.range r, fangSandorSeq (r + 1) := Finset.sum_le_sum fun i hi ↦ by
            have hir : i + 2 ≤ r + 1 := by
              rw [Finset.mem_range] at hi
              omega
            exact (hterm_le i).trans ((fangSandorQ_mul_seq_le (i + 1)).trans
              (strictMono_fangSandorSeq.monotone hir))
        _ = r * fangSandorSeq (r + 1) := by simp
        _ ≤ fangSandorQ (r + 1) * fangSandorSeq (r + 1) := by
            refine Nat.mul_le_mul_right _ ?_
            have hsq := sq_add_one_le_fangSandorQ (r + 1)
            nlinarith
    have hlast := hterm_le r
    omega

/-- Linear-plus-error upper bound on `fangSandorB.realCount x` across
`[q_j * a_j, (q_{j+1} - 1) * a_{j+1}]`:
`B(x) ≤ (x / a_j) L(a_j) + 2 a_{j+1} / (j + 1)^4`. -/
theorem fangSandorB_realCount_le_linear_add {j : ℕ} {x : ℝ}
    (hx_lo : ((fangSandorQ j * fangSandorSeq j : ℕ) : ℝ) ≤ x)
    (hx_hi : x ≤ (((fangSandorQ (j + 1) - 1 : ℕ) * fangSandorSeq (j + 1) : ℕ) : ℝ)) :
    (fangSandorB.realCount x : ℝ) ≤
      (x / (fangSandorSeq j : ℝ)) * (fangSandorA.modCoverNum (fangSandorSeq j) : ℝ) +
      2 * (fangSandorSeq (j + 1) : ℝ) / ((j + 1 : ℝ) ^ 4) := by
  have hsum := fangSandorB_realCount_le_sum hx_lo hx_hi
  have hmj_pos : (0 : ℝ) < (fangSandorSeq j : ℝ) := by exact_mod_cast one_le_fangSandorSeq j
  have hfl_ge : fangSandorQ j ≤ ⌊x / (fangSandorSeq j : ℝ)⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hmj_pos).mpr (by simpa only [Nat.cast_mul] using hx_lo))
  have hqj2 := two_le_fangSandorQ j
  have hmain_nat : ⌊x / (fangSandorSeq j : ℝ)⌋₊ - fangSandorQ j + 2 ≤
      ⌊x / (fangSandorSeq j : ℝ)⌋₊ := by omega
  have hmain_r : (((⌊x / (fangSandorSeq j : ℝ)⌋₊ - fangSandorQ j + 2) *
      fangSandorA.modCoverNum (fangSandorSeq j) : ℕ) : ℝ) ≤
      (x / (fangSandorSeq j : ℝ)) * (fangSandorA.modCoverNum (fangSandorSeq j) : ℝ) := by
    have h1 : (((⌊x / (fangSandorSeq j : ℝ)⌋₊ - fangSandorQ j + 2) : ℕ) : ℝ) ≤
        x / (fangSandorSeq j : ℝ) := by
      exact (Nat.cast_le.mpr hmain_nat).trans
        (Nat.floor_le (div_nonneg ((Nat.cast_nonneg _).trans hx_lo) hmj_pos.le))
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have htail_r : ((∑ i ∈ Finset.range j,
      ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
        fangSandorA.modCoverNum (fangSandorSeq i) : ℕ) : ℝ) ≤
      2 * (fangSandorSeq (j + 1) : ℝ) / ((j + 1 : ℝ) ^ 4) := by
    have h1 : ((∑ i ∈ Finset.range j,
        ((fangSandorQ (i + 1) * fangSandorSeq (i + 1)) / fangSandorSeq i - fangSandorQ i + 2) *
          fangSandorA.modCoverNum (fangSandorSeq i) : ℕ) : ℝ) ≤
        2 * ((fangSandorQ j * fangSandorSeq j : ℕ) : ℝ) := by
      exact_mod_cast fangSandor_tail_sum_le j
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hq4 : ((fangSandorQ j * (j + 1) ^ 4 * fangSandorSeq j : ℕ) : ℝ) ≤
        (fangSandorSeq (j + 1) : ℝ) := by
      exact_mod_cast fangSandorQ_mul_pow_four_le j
    push_cast at hq4 ⊢
    linarith
  have hcast : (fangSandorB.realCount x : ℝ) ≤ _ := Nat.cast_le.mpr hsum
  rw [Nat.cast_add] at hcast
  linarith

/-- Quantitative second-order excess bound along `x_k = fangSandorSeq (fangSandorMod k)` for every
`k : ℕ`:
`A(x_k) B(x_k) - x_k ≤ a^*(x_k) / A(x_k) + a^*(x_k) / A(x_k)^2 + 34 a^*(x_k) / A(x_k)^3`. -/
theorem fangSandor_subseq_excess_le (k : ℕ) :
    (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) *
      fangSandorB.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) -
      (fangSandorSeq (fangSandorMod k) : ℝ) ≤
      (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
        (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) +
      (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
        (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 2 +
      34 * ((fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
        (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 3) := by
  set n := fangSandorMod k
  have hn2 : 2 ≤ n := two_le_fangSandorMod k
  set j := n - 1
  have hjn : j + 1 = n := Nat.sub_add_cancel (by omega)
  set xk := fangSandorSeq n
  have hxk_eq : xk = fangSandorSeq (j + 1) := by rw [hjn]
  have hx_lo : ((fangSandorQ j * fangSandorSeq j : ℕ) : ℝ) ≤ (xk : ℝ) := by
    rw [hxk_eq]
    exact_mod_cast fangSandorQ_mul_seq_le j
  have hx_hi : (xk : ℝ) ≤ (((fangSandorQ (j + 1) - 1 : ℕ) * fangSandorSeq (j + 1) : ℕ) : ℝ) := by
    rw [hxk_eq]
    have hq2 := two_le_fangSandorQ (j + 1)
    exact_mod_cast Nat.le_mul_of_pos_left (fangSandorSeq (j + 1))
      (by omega : 0 < fangSandorQ (j + 1) - 1)
  have hB_lin := fangSandorB_realCount_le_linear_add hx_lo hx_hi
  rw [fangSandorB.realCount_natCast, ← hxk_eq] at hB_lin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcov_eq : (fangSandorA.modCoverNum (fangSandorSeq j) : ℝ) =
      (fangSandorSeq j : ℝ) / (n : ℝ) := by
    have hmod := modCoverNum_fangSandorA_mod k
    change fangSandorA.modCoverNum (fangSandorSeq j) = fangSandorSeq j / n at hmod
    obtain ⟨d, hd⟩ := fangSandorMod_dvd_seq k
    change fangSandorSeq j = n * d at hd
    rw [hmod, hd, Nat.mul_div_right d (by omega : 0 < n)]
    push_cast
    field_simp
  have hmj_pos : (0 : ℝ) < (fangSandorSeq j : ℝ) := by exact_mod_cast one_le_fangSandorSeq j
  have hmj_ne : (fangSandorSeq j : ℝ) ≠ 0 := hmj_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hB_bound : (fangSandorB.natCount xk : ℝ) ≤
      (xk : ℝ) / (n : ℝ) + 2 * (xk : ℝ) / (n : ℝ) ^ 4 := by
    have h1 : ((xk : ℝ) / (fangSandorSeq j : ℝ)) * ((fangSandorSeq j : ℝ) / (n : ℝ)) =
        (xk : ℝ) / (n : ℝ) := by field_simp
    have h2 : ((j : ℝ) + 1) ^ 4 = (n : ℝ) ^ 4 := by
      have hjr : (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hjn
      rw [hjr]
    rw [hcov_eq, h1, h2] at hB_lin
    exact hB_lin
  rw [natCount_fangSandorA_seq n, natMaxLe_fangSandorA_seq n]
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hB_bound hn1_pos.le
  have hrat1 : ((n : ℝ) + 1) * ((xk : ℝ) / (n : ℝ)) - (xk : ℝ) =
      (xk : ℝ) / ((n : ℝ) + 1) + (xk : ℝ) / ((n : ℝ) + 1) ^ 2 +
        (xk : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
    field_simp
    ring
  have hxk_nn : (0 : ℝ) ≤ (xk : ℝ) := Nat.cast_nonneg xk
  have hn1_le_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have herr1 : (xk : ℝ) / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) ≤
      2 * ((xk : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    rw [show 2 * ((xk : ℝ) / ((n : ℝ) + 1) ^ 3) = (2 * (xk : ℝ)) / ((n : ℝ) + 1) ^ 3 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : ((n : ℝ) + 1) ^ 3 ≤ 2 * ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
      have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 := sq_nonneg _
      nlinarith
    nlinarith
  have herr2 : ((n : ℝ) + 1) * (2 * (xk : ℝ) / (n : ℝ) ^ 4) ≤
      32 * ((xk : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    rw [show ((n : ℝ) + 1) * (2 * (xk : ℝ) / (n : ℝ) ^ 4) =
        (2 * ((n : ℝ) + 1) * (xk : ℝ)) / (n : ℝ) ^ 4 by ring,
      show 32 * ((xk : ℝ) / ((n : ℝ) + 1) ^ 3) = (32 * (xk : ℝ)) / ((n : ℝ) + 1) ^ 3 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow4 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
      have hp : ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hn1_pos.le hn1_le_2n 4
      linarith [show (2 * (n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 4 by ring]
    have h4 : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 = 2 * ((n : ℝ) + 1) ^ 4 := by ring
    nlinarith
  linarith

private lemma fangSandor_subseq_ratio_le (k : ℕ) :
    let xk := fangSandorSeq (fangSandorMod k)
    ((fangSandorA.natCount xk * fangSandorB.natCount xk : ℝ) - (xk : ℝ) -
      (fangSandorA.natMaxLe xk : ℝ) / (fangSandorA.natCount xk : ℝ)) /
      ((fangSandorA.natMaxLe xk : ℝ) / (fangSandorA.natCount xk : ℝ) ^ 2) ≤
      1 + 34 / ((fangSandorMod k : ℝ) + 1) := by
  dsimp only
  set n := fangSandorMod k
  set xk := fangSandorSeq n
  have hex := fangSandor_subseq_excess_le k
  have hxk_pos : (0 : ℝ) < (xk : ℝ) := by exact_mod_cast one_le_fangSandorSeq n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcnt : (fangSandorA.natCount xk : ℝ) = (n : ℝ) + 1 := by
    rw [natCount_fangSandorA_seq n]
    push_cast
    rfl
  have hmax : (fangSandorA.natMaxLe xk : ℝ) = (xk : ℝ) := by
    rw [natMaxLe_fangSandorA_seq n]
  rw [hcnt, hmax] at hex ⊢
  have hden_pos : 0 < (xk : ℝ) / ((n : ℝ) + 1) ^ 2 := div_pos hxk_pos (by positivity)
  rw [div_le_iff₀ hden_pos]
  have halg : (1 + 34 / ((n : ℝ) + 1)) * ((xk : ℝ) / ((n : ℝ) + 1) ^ 2) =
      (xk : ℝ) / ((n : ℝ) + 1) ^ 2 + 34 * ((xk : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    field_simp
  linarith

/-- Along the strictly increasing integer sequence `x_k = fangSandorSeq (fangSandorMod k)`, for
every `ε > 0`, eventually `A(x_k) B(x_k) - x_k ≤ a^*(x_k) / A(x_k) + (1 + ε) a^*(x_k) / A(x_k)^2`.
-/
theorem fangSandor_subseq_upper_bound :
    StrictMono (fun k ↦ fangSandorSeq (fangSandorMod k)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
        (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) *
          fangSandorB.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) -
          (fangSandorSeq (fangSandorMod k) : ℝ) ≤
          (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
            (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) +
          (1 + ε) * ((fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
            (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 2) := by
  refine ⟨strictMono_fangSandorSeq.comp strictMono_fangSandorMod, fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (strictMono_fangSandorMod.tendsto_atTop (Filter.Ici_mem_atTop (⌈34 / ε⌉₊ + 1)))
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
  have hmod_ge : ⌈34 / ε⌉₊ + 1 ≤ fangSandorMod k := hK₀ k hk
  have hdiv_le : 34 / ((fangSandorMod k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 34 / ε ≤ (fangSandorMod k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hmod_ge)
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have hrat := fangSandor_subseq_ratio_le k
  dsimp only at hrat
  set xk := fangSandorSeq (fangSandorMod k)
  set M : ℝ := (fangSandorA.natMaxLe xk : ℝ) / (fangSandorA.natCount xk : ℝ)
  set D : ℝ := (fangSandorA.natMaxLe xk : ℝ) / (fangSandorA.natCount xk : ℝ) ^ 2
  have hden_pos : 0 < D := by
    dsimp only [D]
    rw [natMaxLe_fangSandorA_seq, natCount_fangSandorA_seq]
    exact div_pos (by exact_mod_cast one_le_fangSandorSeq _) (by positivity)
  have hrat_ε : ((fangSandorA.natCount xk * fangSandorB.natCount xk : ℝ) - (xk : ℝ) - M) / D ≤
      1 + ε := hrat.trans (by linarith)
  have hmul : (fangSandorA.natCount xk * fangSandorB.natCount xk : ℝ) - (xk : ℝ) - M ≤
      (1 + ε) * D := (div_le_iff₀ hden_pos).mp hrat_ε
  linarith

/-- **Fang–Sándor abstract second-order excess sharpness theorem.**
There exist exact additive complements `A, B ⊆ Set.Ici 1` with `IsSuperLacunary A`, a strictly
increasing sequence `x : ℕ → ℕ` of positive integers, and an error sequence
`E = o(a^*(x_k) / A(x_k)^2)` such that
`A(x_k) B(x_k) - x_k ≤ a^*(x_k) / A(x_k) + a^*(x_k) / A(x_k)^2 + E k` for every `k : ℕ`. -/
theorem fang_sandor_subseq_isLittleO :
    ∃ A B : Set ℕ, A ⊆ Set.Ici 1 ∧ B ⊆ Set.Ici 1 ∧
      A.IsExactAdditiveComplement B ∧ IsSuperLacunary A ∧
      ∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ StrictMono x ∧
        ∃ E : ℕ → ℝ,
          Asymptotics.IsLittleO Filter.atTop E
            (fun k ↦ (A.natMaxLe (x k) : ℝ) / (A.natCount (x k) : ℝ) ^ 2) ∧
          ∀ k, (A.natCount (x k) * B.natCount (x k) : ℝ) - (x k : ℝ) ≤
            (A.natMaxLe (x k) : ℝ) / (A.natCount (x k) : ℝ) +
            (A.natMaxLe (x k) : ℝ) / (A.natCount (x k) : ℝ) ^ 2 + E k := by
  let x : ℕ → ℕ := fun k ↦ fangSandorSeq (fangSandorMod k)
  let E : ℕ → ℝ := fun k ↦
    34 * ((fangSandorA.natMaxLe (x k) : ℝ) / (fangSandorA.natCount (x k) : ℝ) ^ 3)
  refine ⟨fangSandorA, fangSandorB, fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB, isSuperLacunary_fangSandorA,
    x, fun k ↦ one_le_fangSandorSeq _,
    strictMono_fangSandorSeq.comp strictMono_fangSandorMod, E, ?_, fun k ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · rw [tendsto_order]
      refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun k ↦ hc.trans_le ?_,
        fun ε hε ↦ ?_⟩
      · dsimp only [E, x]
        positivity
      · obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
          (strictMono_fangSandorMod.tendsto_atTop (Filter.Ici_mem_atTop (⌈34 / ε⌉₊ + 1)))
        refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
        set n := fangSandorMod k
        have hn_ge : ⌈34 / ε⌉₊ + 1 ≤ n := hK₀ k hk
        have hxk_ne : (fangSandorSeq n : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (one_le_fangSandorSeq n)).ne'
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hquot : E k / ((fangSandorA.natMaxLe (x k) : ℝ) /
            (fangSandorA.natCount (x k) : ℝ) ^ 2) = 34 / ((n : ℝ) + 1) := by
          dsimp only [E, x]
          rw [natMaxLe_fangSandorA_seq n, natCount_fangSandorA_seq n]
          push_cast
          field_simp
        rw [hquot, div_lt_iff₀ hn1_pos]
        have h34_lt : 34 / ε < (n : ℝ) + 1 :=
          (Nat.le_ceil _).trans_lt
            (by exact_mod_cast (Nat.lt_succ_self _).trans_le (Nat.le_succ_of_le hn_ge))
        have hmul := (div_lt_iff₀ hε).mp h34_lt
        linarith
    · refine Filter.Eventually.of_forall fun k h0 ↦ False.elim ?_
      dsimp only [x] at h0
      rw [natMaxLe_fangSandorA_seq, natCount_fangSandorA_seq] at h0
      have hpos : 0 < (fangSandorSeq (fangSandorMod k) : ℝ) /
          ((fangSandorMod k + 1 : ℕ) : ℝ) ^ 2 :=
        div_pos (by exact_mod_cast one_le_fangSandorSeq _) (by positivity)
      linarith
  · exact fangSandor_subseq_excess_le k

/-- Real-valued normalized second-order excess ratio for `(fangSandorA, fangSandorB)` is cobounded
under `(· ≥ ·)` along `Filter.atTop`, preventing real `Filter.liminf` unbounded-above degeneracy. -/
theorem isCoboundedUnder_ge_fangSandor_ratio :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun x : ℝ ↦ fangSandorRatio fangSandorA fangSandorB x) := by
  refine ⟨35, fun a ha ↦ ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop] at ha
  obtain ⟨X₀, hX₀⟩ := ha
  have htop : Filter.Tendsto (fun k : ℕ ↦ (fangSandorSeq (fangSandorMod k) : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (strictMono_fangSandorSeq.comp strictMono_fangSandorMod).tendsto_atTop
  obtain ⟨k, hk⟩ := (htop.eventually_ge_atTop X₀).exists
  have hlo := hX₀ (fangSandorSeq (fangSandorMod k) : ℝ) hk
  simp only [fangSandorRatio_def, Set.realCount_natCast, Set.maxLe_natCast] at hlo
  have hhi := fangSandor_subseq_ratio_le k
  dsimp only at hhi
  have h35 : 1 + 34 / ((fangSandorMod k : ℝ) + 1) ≤ 35 := by
    have hge1 : (1 : ℝ) ≤ (fangSandorMod k : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (fangSandorMod k)]
    have hdiv : 34 / ((fangSandorMod k : ℝ) + 1) ≤ 34 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) zero_lt_one hge1
    linarith
  linarith

/-- Extended-real discrete `Filter.liminf ≤ 1` sharpness witness directly on `(fangSandorA,
fangSandorB)`. -/
theorem fang_sandor_thm2_witness_nat_ereal :
    Filter.liminf
      (fun n : ℕ ↦
        (((fangSandorA.natCount n * fangSandorB.natCount n : ℝ) - (n : ℝ) -
          (fangSandorA.natMaxLe n : ℝ) / (fangSandorA.natCount n : ℝ)) /
          ((fangSandorA.natMaxLe n : ℝ) / (fangSandorA.natCount n : ℝ) ^ 2) : EReal))
      Filter.atTop ≤ 1 := by
  rw [Filter.liminf_le_iff]
  intro y hy
  obtain ⟨c, hc1, hcy⟩ := EReal.exists_between_coe_real hy
  have hc_gt : (1 : ℝ) < c := by exact_mod_cast hc1
  set ε : ℝ := (c - 1) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  rw [Filter.frequently_atTop]
  intro N₀
  have hseq_top := (strictMono_fangSandorSeq.comp strictMono_fangSandorMod).tendsto_atTop
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (hseq_top (Filter.Ici_mem_atTop N₀))
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    (strictMono_fangSandorMod.tendsto_atTop (Filter.Ici_mem_atTop (⌈34 / ε⌉₊ + 1)))
  set k := max K₁ K₂
  refine ⟨fangSandorSeq (fangSandorMod k), hK₁ k (le_max_left _ _), ?_⟩
  have hmod_ge : ⌈34 / ε⌉₊ + 1 ≤ fangSandorMod k := hK₂ k (le_max_right _ _)
  have hdiv_le : 34 / ((fangSandorMod k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 34 / ε ≤ (fangSandorMod k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hmod_ge)
    linarith [(div_le_iff₀ hε_pos).mp h1]
  have hrat := fangSandor_subseq_ratio_le k
  dsimp only at hrat
  have hlt_c :
      ((fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) *
        fangSandorB.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) -
        (fangSandorSeq (fangSandorMod k) : ℝ) -
        (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ)) /
        ((fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 2) < c := by
    dsimp only [ε] at hdiv_le
    linarith
  have hcast_eq :
      ((((fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) *
        fangSandorB.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) -
        (fangSandorSeq (fangSandorMod k) : ℝ) -
        (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ)) /
        ((fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 2) : ℝ) : EReal) =
      (((fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) *
        fangSandorB.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) -
        (fangSandorSeq (fangSandorMod k) : ℝ) -
        (fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ)) /
        ((fangSandorA.natMaxLe (fangSandorSeq (fangSandorMod k)) : ℝ) /
          (fangSandorA.natCount (fangSandorSeq (fangSandorMod k)) : ℝ) ^ 2) : EReal) := by
    simp only [EReal.coe_div, EReal.coe_sub, EReal.coe_pow]
  rw [← hcast_eq]
  exact (EReal.coe_lt_coe_iff.mpr hlt_c).trans hcy

/-- Extended-real real-threshold `Filter.liminf ≤ 1` sharpness witness directly on `(fangSandorA,
fangSandorB)`. -/
theorem fang_sandor_thm2_witness_ereal :
    Filter.liminf
      (fun x : ℝ ↦
        (((fangSandorA.realCount x * fangSandorB.realCount x : ℝ) - x -
          (fangSandorA.maxLe x : ℝ) / (fangSandorA.realCount x : ℝ)) /
          ((fangSandorA.maxLe x : ℝ) / (fangSandorA.realCount x : ℝ) ^ 2) : EReal))
      Filter.atTop ≤ 1 := by
  rw [Filter.liminf_le_iff]
  intro y hy
  have hfreq_nat := (Filter.liminf_le_iff).mp fang_sandor_thm2_witness_nat_ereal y hy
  rw [Filter.frequently_atTop] at hfreq_nat ⊢
  intro X₀
  obtain ⟨n, hn_ge, hn_lt⟩ := hfreq_nat ⌈max X₀ 0⌉₊
  refine ⟨(n : ℝ), ?_, ?_⟩
  · have h1 : max X₀ 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_ge)
    linarith [le_max_left X₀ 0]
  · simpa only [Set.realCount_natCast, Set.maxLe_natCast] using hn_lt

/-- Discrete-threshold formulation of Fang–Sándor's second-order sharpness theorem: there exist
exact additive complements `A, B ⊆ Set.Ici 1` with `IsSuperLacunary A` whose normalized
second-order excess ratio over `ℕ` has `EReal` limit inferior at most `1`. -/
theorem fang_sandor_thm2_nat_ereal :
    ∃ A B : Set ℕ, A ⊆ Set.Ici 1 ∧ B ⊆ Set.Ici 1 ∧
      A.IsExactAdditiveComplement B ∧ IsSuperLacunary A ∧
      Filter.liminf
        (fun n : ℕ ↦
          (((A.natCount n * B.natCount n : ℝ) - (n : ℝ) -
            (A.natMaxLe n : ℝ) / (A.natCount n : ℝ)) /
            ((A.natMaxLe n : ℝ) / (A.natCount n : ℝ) ^ 2) : EReal))
        Filter.atTop ≤ 1 :=
  ⟨fangSandorA, fangSandorB, fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB, isSuperLacunary_fangSandorA,
    fang_sandor_thm2_witness_nat_ereal⟩

/-- **Fang–Sándor second-order excess sharpness theorem.**
There exist exact additive complements `A, B ⊆ Set.Ici 1` of positive integers satisfying
`IsSuperLacunary A` such that
`liminf_{x → ∞} ((A(x) B(x) - x - a^*(x) / A(x)) / (a^*(x) / A(x)^2)) ≤ 1` in `EReal`. -/
theorem fang_sandor_thm2_ereal :
    ∃ A B : Set ℕ, A ⊆ Set.Ici 1 ∧ B ⊆ Set.Ici 1 ∧
      A.IsExactAdditiveComplement B ∧ IsSuperLacunary A ∧
      Filter.liminf
        (fun x : ℝ ↦
          (((A.realCount x * B.realCount x : ℝ) - x -
            (A.maxLe x : ℝ) / (A.realCount x : ℝ)) /
            ((A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2) : EReal))
        Filter.atTop ≤ 1 :=
  ⟨fangSandorA, fangSandorB, fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB, isSuperLacunary_fangSandorA,
    fang_sandor_thm2_witness_ereal⟩

/-- **Chen–Fang first-order excess sharpness theorem.**
There exist exact additive complements `A, B ⊆ Set.Ici 1` satisfying `A(2x) / A(x) → 1`, a strictly
increasing sequence `x : ℕ → ℕ` of positive integers, and an error sequence `E = o(a^*(x_k) /
A(x_k))` such that `A(x_k) B(x_k) - x_k ≤ a^*(x_k) / A(x_k) + E k` for every `k : ℕ`. -/
theorem chen_fang_theoremD :
    ∃ A B : Set ℕ, A ⊆ Set.Ici 1 ∧ B ⊆ Set.Ici 1 ∧
      A.IsExactAdditiveComplement B ∧
      Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
        Filter.atTop (nhds 1) ∧
      ∃ x : ℕ → ℕ, (∀ k, 1 ≤ x k) ∧ StrictMono x ∧
        ∃ E : ℕ → ℝ,
          Asymptotics.IsLittleO Filter.atTop E
            (fun k ↦ (A.natMaxLe (x k) : ℝ) / (A.natCount (x k) : ℝ)) ∧
          ∀ k, (A.natCount (x k) * B.natCount (x k) : ℝ) - (x k : ℝ) ≤
            (A.natMaxLe (x k) : ℝ) / (A.natCount (x k) : ℝ) + E k := by
  let x : ℕ → ℕ := fun k ↦ fangSandorSeq (fangSandorMod k)
  let E : ℕ → ℝ := fun k ↦
    (fangSandorA.natMaxLe (x k) : ℝ) / (fangSandorA.natCount (x k) : ℝ) ^ 2 +
      34 * ((fangSandorA.natMaxLe (x k) : ℝ) / (fangSandorA.natCount (x k) : ℝ) ^ 3)
  refine ⟨fangSandorA, fangSandorB, fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB,
    isSuperLacunary_fangSandorA.tendsto_realCount_two_mul fangSandorA_subset_Ici_one,
    x, fun k ↦ one_le_fangSandorSeq _,
    strictMono_fangSandorSeq.comp strictMono_fangSandorMod, E, ?_, fun k ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · rw [tendsto_order]
      refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun k ↦ hc.trans_le ?_,
        fun ε hε ↦ ?_⟩
      · dsimp only [E, x]
        positivity
      · obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
          (strictMono_fangSandorMod.tendsto_atTop (Filter.Ici_mem_atTop (⌈35 / ε⌉₊ + 1)))
        refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk ↦ ?_⟩
        set n := fangSandorMod k
        have hn_ge : ⌈35 / ε⌉₊ + 1 ≤ n := hK₀ k hk
        have hxk_ne : (fangSandorSeq n : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (one_le_fangSandorSeq n)).ne'
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hquot : E k / ((fangSandorA.natMaxLe (x k) : ℝ) /
            (fangSandorA.natCount (x k) : ℝ)) =
            (1 + 34 / ((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
          dsimp only [E, x]
          rw [natMaxLe_fangSandorA_seq n, natCount_fangSandorA_seq n]
          push_cast
          field_simp
        rw [hquot, div_lt_iff₀ hn1_pos]
        have h34 : 34 / ((n : ℝ) + 1) ≤ 34 := by
          have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 34) zero_lt_one this]
        have h35_lt : 35 / ε < (n : ℝ) + 1 :=
          (Nat.le_ceil _).trans_lt
            (by exact_mod_cast (Nat.lt_succ_self _).trans_le (Nat.le_succ_of_le hn_ge))
        have hmul := (div_lt_iff₀ hε).mp h35_lt
        linarith
    · refine Filter.Eventually.of_forall fun k h0 ↦ False.elim ?_
      dsimp only [x] at h0
      rw [natMaxLe_fangSandorA_seq, natCount_fangSandorA_seq] at h0
      have hpos : 0 < (fangSandorSeq (fangSandorMod k) : ℝ) /
          ((fangSandorMod k + 1 : ℕ) : ℝ) :=
        div_pos (by exact_mod_cast one_le_fangSandorSeq _) (by positivity)
      linarith
  · dsimp only [E, x]
    linarith [fangSandor_subseq_excess_le k]

end SharpnessTheorems

end Papers.arxiv_2209_08509
