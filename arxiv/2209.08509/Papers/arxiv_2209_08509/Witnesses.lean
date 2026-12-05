module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_08509.Defs
public import Papers.arxiv_2209_08509.LacunaryExcess
public import Papers.arxiv_2209_08509.RuzsaCovering
public import Papers.arxiv_2209_08509.RuzsaTheoremB
public import Papers.arxiv_2209_08509.RuzsaTheoremC
public import Papers.arxiv_2209_08509.ExcessDecomposition
public import Papers.arxiv_2209_08509.LowerBound
public import Papers.arxiv_2209_08509.GreedySequence
public import Papers.arxiv_2209_08509.SharpnessConstruction

/-!
# Real-Valued `liminf` Sharpness, Sandwich Bounds, and Joint Non-Vacuity Witnesses

This module combines the lower-bound and sharpness-construction modules of Jin-Hui Fang and
Csaba Sándor, *"Additive completition of thin sets"* (`arXiv:2209.08509v1`), inside
`Papers.arxiv_2209_08509`:

1. **Real-valued `Filter.liminf` Theorem 2 and `[0, 1]` sandwich bounds**:
   `fang_sandor_thm2_real`, `fang_sandor_liminf_sandwich_ereal`,
   `fang_sandor_liminf_sandwich_real`.
2. **Unconditional non-degenerate joint-hypothesis witnesses**:
   `fang_sandor_thm1_nonvacuity`, `ruzsa_theoremB_nonvacuity`, `ruzsa_theoremC_nonvacuity`, and
   the concrete Erratum 1 counterexample instantiation
   `strict_lt_displayed_excess_decomp_fangSandor`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2209_08509

/-- Real-valued `Filter.liminf` formulation of Fang–Sándor's second-order excess sharpness
theorem: there exist exact additive complements
`A, B ⊆ Set.Ici 1` with `IsSuperLacunary A` such that
`Filter.liminf (fangSandorRatio A B) Filter.atTop ≤ (1 : ℝ)`. -/
theorem fang_sandor_thm2_real :
    ∃ A B : Set ℕ, A ⊆ Set.Ici 1 ∧ B ⊆ Set.Ici 1 ∧
      A.IsExactAdditiveComplement B ∧ IsSuperLacunary A ∧
      Filter.liminf (fangSandorRatio A B) Filter.atTop ≤ (1 : ℝ) := by
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fangSandorRatio fangSandorA fangSandorB) :=
    isBoundedUnder_ge_fangSandorRatio fangSandorA_subset_Ici_one fangSandorB_subset_Ici_one
      isExactAdditiveComplement_fangSandorA_fangSandorB isSuperLacunary_fangSandorA
  have hcb : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fangSandorRatio fangSandorA fangSandorB) :=
    isCoboundedUnder_ge_fangSandor_ratio
  refine ⟨fangSandorA, fangSandorB, fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB, isSuperLacunary_fangSandorA,
    (Filter.liminf_le_iff hcb hbdd).mpr fun b hb ↦ ?_⟩
  have hfreq := (Filter.liminf_le_iff).mp fang_sandor_thm2_witness_ereal (b : EReal)
    (EReal.coe_lt_coe_iff.mpr hb)
  refine hfreq.mono fun x hx ↦ EReal.coe_lt_coe_iff.mp ?_
  simpa only [fangSandorRatio_def, EReal.coe_div, EReal.coe_sub, EReal.coe_mul,
    EReal.coe_natCast, EReal.coe_pow] using hx

/-- Two-sided `EReal` `liminf` sandwich `(0 : EReal) ≤ liminf ≤ 1` for the normalized second-order
excess ratio of `(fangSandorA, fangSandorB)`. -/
theorem fang_sandor_liminf_sandwich_ereal :
    (0 : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ (fangSandorRatio fangSandorA fangSandorB x : EReal))
          Filter.atTop ∧
      Filter.liminf (fun x : ℝ ↦ (fangSandorRatio fangSandorA fangSandorB x : EReal))
          Filter.atTop ≤ 1 := by
  refine ⟨zero_le_liminf_fangSandorRatio_ereal fangSandorA_subset_Ici_one
    fangSandorB_subset_Ici_one isExactAdditiveComplement_fangSandorA_fangSandorB
    isSuperLacunary_fangSandorA, ?_⟩
  simpa only [fangSandorRatio_def, EReal.coe_div, EReal.coe_sub, EReal.coe_mul,
    EReal.coe_natCast, EReal.coe_pow] using fang_sandor_thm2_witness_ereal

/-- Two-sided `ℝ` `liminf` sandwich `(0 : ℝ) ≤ liminf ≤ 1` for the normalized second-order
excess ratio of `(fangSandorA, fangSandorB)`. -/
theorem fang_sandor_liminf_sandwich_real :
    (0 : ℝ) ≤ Filter.liminf (fangSandorRatio fangSandorA fangSandorB) Filter.atTop ∧
      Filter.liminf (fangSandorRatio fangSandorA fangSandorB) Filter.atTop ≤ 1 := by
  refine ⟨zero_le_liminf_fangSandorRatio_real fangSandorA_subset_Ici_one
    fangSandorB_subset_Ici_one isExactAdditiveComplement_fangSandorA_fangSandorB
    isSuperLacunary_fangSandorA, ?_⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fangSandorRatio fangSandorA fangSandorB) :=
    isBoundedUnder_ge_fangSandorRatio fangSandorA_subset_Ici_one fangSandorB_subset_Ici_one
      isExactAdditiveComplement_fangSandorA_fangSandorB isSuperLacunary_fangSandorA
  refine (Filter.liminf_le_iff isCoboundedUnder_ge_fangSandor_ratio hbdd).mpr fun b hb ↦ ?_
  have hfreq := (Filter.liminf_le_iff).mp fang_sandor_thm2_witness_ereal (b : EReal)
    (EReal.coe_lt_coe_iff.mpr hb)
  refine hfreq.mono fun x hx ↦ EReal.coe_lt_coe_iff.mp ?_
  simpa only [fangSandorRatio_def, EReal.coe_div, EReal.coe_sub, EReal.coe_mul,
    EReal.coe_natCast, EReal.coe_pow] using hx

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1 (`fang_sandor_thm1_isLittleO`
and `fang_sandor_thm1_eventually`): `(fangSandorA, fangSandorB)` consists of positive integers,
forms an exact additive complement, and satisfies `IsSuperLacunary`. -/
theorem fang_sandor_thm1_nonvacuity :
    fangSandorA ⊆ Set.Ici 1 ∧ fangSandorB ⊆ Set.Ici 1 ∧
      fangSandorA.IsExactAdditiveComplement fangSandorB ∧ IsSuperLacunary fangSandorA :=
  ⟨fangSandorA_subset_Ici_one, fangSandorB_subset_Ici_one,
    isExactAdditiveComplement_fangSandorA_fangSandorB, isSuperLacunary_fangSandorA⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem B (`ruzsa_theoremB_tfae`):
`fangSandorA` is infinite, satisfies `A(2x) / A(x) → 1`, and admits an exact additive complement
in `Set.Ici 1`. -/
theorem ruzsa_theoremB_nonvacuity :
    fangSandorA.Infinite ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (fangSandorA.realCount (2 * x) : ℝ) / (fangSandorA.realCount x : ℝ))
        Filter.atTop (nhds 1) ∧
      ∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ fangSandorA.IsExactAdditiveComplement B :=
  ⟨infinite_fangSandorA,
    isSuperLacunary_fangSandorA.tendsto_realCount_two_mul fangSandorA_subset_Ici_one,
    ⟨fangSandorB, fangSandorB_subset_Ici_one, isExactAdditiveComplement_fangSandorA_fangSandorB⟩⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem C (`ruzsa_theoremC_isLittleO`
and `ruzsa_theoremC_eventually`). -/
theorem ruzsa_theoremC_nonvacuity :
    fangSandorA.Infinite ∧ fangSandorA.IsExactAdditiveComplement fangSandorB ∧
      Filter.Tendsto
        (fun x : ℝ ↦ (fangSandorA.realCount (2 * x) : ℝ) / (fangSandorA.realCount x : ℝ))
        Filter.atTop (nhds 1) :=
  ⟨infinite_fangSandorA, isExactAdditiveComplement_fangSandorA_fangSandorB,
    isSuperLacunary_fangSandorA.tendsto_realCount_two_mul fangSandorA_subset_Ici_one⟩

/-- Concrete Erratum 1 counterexample instantiation on `(fangSandorA, fangSandorB)` at `X = 1`:
the displayed sum-excess identity without `- #{1 ≤ n ≤ X | σ(X, n) = 0}` is a strict
inequality. -/
theorem strict_lt_displayed_excess_decomp_fangSandor :
    (fangSandorA.natCount 1 * fangSandorB.natCount 1 : ℝ) - (1 : ℝ) <
      (∑ n ∈ Finset.Icc 1 1 with 1 ≤ truncSumRep fangSandorA fangSandorB 1 n,
          ((truncSumRep fangSandorA fangSandorB 1 n : ℝ) - 1)) +
        ∑ n ∈ Finset.Icc (1 + 1) (2 * 1) with 1 ≤ truncSumRep fangSandorA fangSandorB 1 n,
          (truncSumRep fangSandorA fangSandorB 1 n : ℝ) := by
  simpa only [Nat.cast_one] using
    strict_lt_displayed_excess_decomp fangSandorA_subset_Ici_one fangSandorB_subset_Ici_one le_rfl

end Papers.arxiv_2209_08509
