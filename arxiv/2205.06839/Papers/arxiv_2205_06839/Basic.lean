module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v3), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GreedyBasis.Truncation
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import TauCeti.Analysis.Normed.Module.Bases.Subsequence

/-!
# Schauder Basis Constants, Operations, and `c₀`-Equivalence

Standing semi-normalized Schauder basis constants (`ed1`, `ed2`, `K_b`), the
`GreedyBasis.MarkushevichBasis` bridge, finite projections, indicator vectors, support,
signs, greedy sets, and canonical `c₀`-equivalence predicates in Lean with standard axioms.

## Main declarations

- Basis constants & bridge: `basisLowerConst`, `basisUpperConst`, `basisConst`,
  `coordLowerConst`, `coordUpperConst`, `ed1_bounds`, `one_le_basisConst`,
  `norm_proj_le_basisConst`, `ed2_bounds`, `toMarkushevich`, `isSchauderWith_toMarkushevich`.
- Operations: `finsetProj`, `indicatorVec`, `signedIndicatorVec`, `supp`,
  `AreDisjointWithSupp`, `coordSupNorm`, `scalarSign`, `IsSignSeq`, `IsGreedySet`,
  `exists_isGreedySet`, `supp_subset_iff_eq_finsetProj`, `supp_subset_iff_exists_sum`.
- Canonical `c₀` basis & equivalence: `c0Basis`, `IsEquivalentToC0`, `HasSubseqEquivalentToC0`.

## Source correspondence

Corresponds to `main.tex` (Sections 1–3):
- `\label{ed1}`, `\label{ed2}` (lines 102–106): `ed1_bounds`, `ed2_bounds`, `basisConst`.
- Greedy sets & signs (lines 107–120, 209–211): `IsGreedySet`, `exists_isGreedySet`,
  `finsetProj`, `indicatorVec`, `signedIndicatorVec`, `supp`, `AreDisjointWithSupp`,
  `coordSupNorm`, `scalarSign`, `IsSignSeq`.
- Section 3 (lines 350–376): `c0Basis`, `IsEquivalentToC0`, `HasSubseqEquivalentToC0`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Section 1: Semi-normalized Schauder basis constants and `MarkushevichBasis` bridge -/

section BasisConstants

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Lower norm bound `c₁ := inf_n ‖b n‖` of a Schauder basis. -/
def basisLowerConst (b : SchauderBasis 𝕜 X) : ℝ := ⨅ n : ℕ, ‖b n‖

theorem basisLowerConst_def (b : SchauderBasis 𝕜 X) :
    basisLowerConst b = ⨅ n : ℕ, ‖b n‖ := (rfl)

/-- Upper norm bound `c₂ := sup_n ‖b n‖` of a Schauder basis. -/
def basisUpperConst (b : SchauderBasis 𝕜 X) : ℝ := ⨆ n : ℕ, ‖b n‖

theorem basisUpperConst_def (b : SchauderBasis 𝕜 X) :
    basisUpperConst b = ⨆ n : ℕ, ‖b n‖ := (rfl)

/-- The Schauder basis constant `K_b := sup_m ‖S_m‖`. -/
def basisConst (b : SchauderBasis 𝕜 X) : ℝ := (b.nnNormProjBound : ℝ)

theorem basisConst_def (b : SchauderBasis 𝕜 X) :
    basisConst b = (b.nnNormProjBound : ℝ) := (rfl)

/-- Lower dual norm bound `c₁^* := inf_n ‖b.coord n‖` of a Schauder basis. -/
def coordLowerConst (b : SchauderBasis 𝕜 X) : ℝ := ⨅ n : ℕ, ‖b.coord n‖

theorem coordLowerConst_def (b : SchauderBasis 𝕜 X) :
    coordLowerConst b = ⨅ n : ℕ, ‖b.coord n‖ := (rfl)

/-- Upper dual norm bound `c₂^* := sup_n ‖b.coord n‖` of a Schauder basis. -/
def coordUpperConst (b : SchauderBasis 𝕜 X) : ℝ := ⨆ n : ℕ, ‖b.coord n‖

theorem coordUpperConst_def (b : SchauderBasis 𝕜 X) :
    coordUpperConst b = ⨆ n : ℕ, ‖b.coord n‖ := (rfl)

/-- Every semi-normalized Schauder basis satisfies `0 < c₁ ≤ ‖b n‖ ≤ c₂`. -/
theorem ed1_bounds {b : SchauderBasis 𝕜 X} (hb : b.IsSeminormalized) :
    0 < basisLowerConst b ∧ (∀ n : ℕ, basisLowerConst b ≤ ‖b n‖ ∧ ‖b n‖ ≤ basisUpperConst b) ∧
      basisLowerConst b ≤ basisUpperConst b := by
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := (GeneralSchauderBasis.isSeminormalized_iff).mp hb
  have hbb : BddBelow (Set.range fun n : ℕ ↦ ‖b n‖) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hba : BddAbove (Set.range fun n : ℕ ↦ ‖b n‖) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hupp n⟩
  have hc1_pos : 0 < basisLowerConst b := lt_of_lt_of_le hδ (le_ciInf fun n ↦ hlow n)
  have hbounds : ∀ n : ℕ, basisLowerConst b ≤ ‖b n‖ ∧ ‖b n‖ ≤ basisUpperConst b := fun n ↦
    ⟨ciInf_le hbb n, le_ciSup hba n⟩
  exact ⟨hc1_pos, hbounds, (hbounds 0).1.trans (hbounds 0).2⟩

/-- For a Schauder basis of a Banach space, `1 ≤ K_b`. -/
theorem one_le_basisConst (b : SchauderBasis 𝕜 X) [CompleteSpace X] : 1 ≤ basisConst b := by
  have h0 : ‖b 0‖ = ‖b.proj 1 (b 0)‖ := by
    rw [b.proj_apply_basis_mem 1 0, ite_eq_left Nat.zero_lt_one]
  have hle : ‖b 0‖ ≤ basisConst b * ‖b 0‖ := by
    calc ‖b 0‖ = ‖b.proj 1 (b 0)‖ := h0
      _ ≤ ‖b.proj 1‖ * ‖b 0‖ := (b.proj 1).le_opNorm (b 0)
      _ ≤ basisConst b * ‖b 0‖ :=
          mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound 1) (norm_nonneg _)
  have hpos : 0 < ‖b 0‖ := b.norm_pos 0
  nlinarith

/-- Every initial projection `b.proj m` of a Schauder basis in a Banach space has norm bounded
by `basisConst b * ‖x‖`. -/
theorem norm_proj_le_basisConst (b : SchauderBasis 𝕜 X) [CompleteSpace X] (m : ℕ) (x : X) :
    ‖b.proj m x‖ ≤ basisConst b * ‖x‖ :=
  ((b.proj m).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound m) (norm_nonneg x))

/-- Every semi-normalized Schauder basis of a Banach space has semi-normalized biorthogonal
coordinate functionals `0 < c₁^* ≤ ‖b.coord n‖ ≤ c₂^*`. -/
theorem ed2_bounds {b : SchauderBasis 𝕜 X} [CompleteSpace X] (hb : b.IsSeminormalized) :
    0 < coordLowerConst b ∧
      (∀ n : ℕ, coordLowerConst b ≤ ‖b.coord n‖ ∧ ‖b.coord n‖ ≤ coordUpperConst b) ∧
      coordLowerConst b ≤ coordUpperConst b := by
  obtain ⟨⟨δ, hδ, hlow⟩, ⟨M, hupp⟩⟩ := (GeneralSchauderBasis.isSeminormalized_iff).mp hb
  have hM : 0 < M := hδ.trans_le ((hlow 0).trans (hupp 0))
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hlow_c : ∀ n : ℕ, 1 / M ≤ ‖b.coord n‖ := fun n ↦ by
    have h1 : 1 ≤ ‖b.coord n‖ * ‖b n‖ := b.one_le_norm_coord_mul_norm n
    have hbn_pos : 0 < ‖b n‖ := b.norm_pos n
    exact (one_div_le_one_div_of_le hbn_pos (hupp n)).trans
      ((div_le_iff₀ hbn_pos).mpr (by simpa only [one_mul] using h1))
  have hupp_c : ∀ n : ℕ, ‖b.coord n‖ ≤ 2 * basisConst b / δ := fun n ↦ by
    refine (b.coord n).opNorm_le_bound (div_nonneg (mul_nonneg zero_le_two hKb0) hδ.le) fun x ↦ ?_
    have hid : b.coord n x • b n = b.proj (n + 1) x - b.proj n x := by
      simp only [SchauderBasis.proj_apply, Finset.sum_range_succ, add_sub_cancel_left]
    have hnorm : ‖b.coord n x‖ * ‖b n‖ ≤ 2 * basisConst b * ‖x‖ := by
      rw [← norm_smul, hid]
      calc ‖b.proj (n + 1) x - b.proj n x‖ ≤ ‖b.proj (n + 1) x‖ + ‖b.proj n x‖ := norm_sub_le _ _
        _ ≤ basisConst b * ‖x‖ + basisConst b * ‖x‖ :=
            add_le_add (norm_proj_le_basisConst b (n + 1) x) (norm_proj_le_basisConst b n x)
        _ = 2 * basisConst b * ‖x‖ := by ring
    have hmul : ‖b.coord n x‖ * δ ≤ 2 * basisConst b * ‖x‖ :=
      (mul_le_mul_of_nonneg_left (hlow n) (norm_nonneg _)).trans hnorm
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact hmul
  have hbb : BddBelow (Set.range fun n : ℕ ↦ ‖b.coord n‖) := ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hba : BddAbove (Set.range fun n : ℕ ↦ ‖b.coord n‖) :=
    ⟨2 * basisConst b / δ, by rintro _ ⟨n, rfl⟩; exact hupp_c n⟩
  have hc1_pos : 0 < coordLowerConst b := lt_of_lt_of_le (one_div_pos.mpr hM) (le_ciInf hlow_c)
  have hbounds : ∀ n : ℕ, coordLowerConst b ≤ ‖b.coord n‖ ∧ ‖b.coord n‖ ≤ coordUpperConst b :=
    fun n ↦ ⟨ciInf_le hbb n, le_ciSup hba n⟩
  exact ⟨hc1_pos, hbounds, (hbounds 0).1.trans (hbounds 0).2⟩

private lemma seminormalized_pack {b : SchauderBasis 𝕜 X} [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ (∀ n : ℕ, c₁ ≤ ‖b n‖ ∧ ‖b n‖ ≤ c₂) ∧
      (∀ (n : ℕ) (x : X), ‖b.coord n x‖ ≤ c₂ * ‖x‖) := by
  have hed1 := ed1_bounds hb
  have hed2 := ed2_bounds hb
  refine ⟨basisLowerConst b, max (basisUpperConst b) (coordUpperConst b), hed1.1, fun n ↦ ?_,
    fun n x ↦ ?_⟩
  · exact ⟨(hed1.2.1 n).1, (hed1.2.1 n).2.trans (le_max_left _ _)⟩
  · exact ((b.coord n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hed2.2.1 n).2.trans (le_max_right _ _)) (norm_nonneg x))

/-- Bridges a semi-normalized Schauder basis of a Banach space to a `GreedyBasis.MarkushevichBasis`.
-/
def toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized) :
    GreedyBasis.MarkushevichBasis 𝕜 X :=
  b.toMarkushevichBasis (seminormalized_pack hb)

@[simp, grind =]
theorem coe_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized) :
    ⇑(toMarkushevich b hb) = ⇑b :=
  b.coe_toMarkushevichBasis _

@[simp, grind =]
theorem toMarkushevich_coord (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).coord = b.coord :=
  b.toMarkushevichBasis_coord _

end BasisConstants

/-! ### Section 2: Vector, support, sign, and greedy-set operations -/

section Operations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Finite coordinate projection `P_A(x) = ∑ n ∈ A, b.coord n x • b n`. -/
def finsetProj (b : SchauderBasis 𝕜 X) (A : Finset ℕ) : X →L[𝕜] X :=
  GeneralSchauderBasis.proj b A

theorem finsetProj_def (b : SchauderBasis 𝕜 X) (A : Finset ℕ) :
    finsetProj b A = GeneralSchauderBasis.proj b A := (rfl)

@[simp, grind =]
theorem finsetProj_apply (b : SchauderBasis 𝕜 X) (A : Finset ℕ) (x : X) :
    finsetProj b A x = ∑ n ∈ A, b.coord n x • b n := by
  simp [finsetProj_def]

@[simp, grind =]
theorem finsetProj_empty (b : SchauderBasis 𝕜 X) : finsetProj b ∅ = 0 := by
  simp [finsetProj_def]

theorem finsetProj_union (b : SchauderBasis 𝕜 X) {A B : Finset ℕ} (h : Disjoint A B) (x : X) :
    finsetProj b (A ∪ B) x = finsetProj b A x + finsetProj b B x := by
  simp [finsetProj_apply, Finset.sum_union h]

theorem finsetProj_comp (b : SchauderBasis 𝕜 X) (A B : Finset ℕ) (x : X) :
    finsetProj b A (finsetProj b B x) = finsetProj b (A ∩ B) x := by
  classical
  simp [finsetProj_apply, map_sum, map_smul, b.ortho, Pi.single_apply, Finset.sum_ite_eq',
    Finset.sum_ite_mem, Finset.inter_comm]

theorem finsetProj_basis (b : SchauderBasis 𝕜 X) (A : Finset ℕ) (i : ℕ) :
    finsetProj b A (b i) = if i ∈ A then b i else 0 := by
  rw [finsetProj_def]
  convert GeneralSchauderBasis.proj_apply_basis_mem b A i

theorem proj_eq_finsetProj_range (b : SchauderBasis 𝕜 X) (m : ℕ) :
    b.proj m = finsetProj b (Finset.range m) := (rfl)

/-- Unsigned indicator vector `1_A = ∑ n ∈ A, b n`. -/
def indicatorVec (b : SchauderBasis 𝕜 X) (A : Finset ℕ) : X := ∑ n ∈ A, b n

theorem indicatorVec_def (b : SchauderBasis 𝕜 X) (A : Finset ℕ) :
    indicatorVec b A = ∑ n ∈ A, b n := (rfl)

@[simp, grind =]
theorem indicatorVec_empty (b : SchauderBasis 𝕜 X) : indicatorVec b ∅ = 0 := by
  simp [indicatorVec_def]

/-- Signed indicator vector `1_{ε A} = ∑ n ∈ A, ε n • b n`. -/
def signedIndicatorVec (b : SchauderBasis 𝕜 X) (ε : ℕ → 𝕜) (A : Finset ℕ) : X :=
  ∑ n ∈ A, ε n • b n

theorem signedIndicatorVec_def (b : SchauderBasis 𝕜 X) (ε : ℕ → 𝕜) (A : Finset ℕ) :
    signedIndicatorVec b ε A = ∑ n ∈ A, ε n • b n := (rfl)

@[simp, grind =]
theorem signedIndicatorVec_empty (b : SchauderBasis 𝕜 X) (ε : ℕ → 𝕜) :
    signedIndicatorVec b ε ∅ = 0 := by
  simp [signedIndicatorVec_def]

@[simp, grind =]
theorem signedIndicatorVec_const_one (b : SchauderBasis 𝕜 X) (A : Finset ℕ) :
    signedIndicatorVec b (fun _ ↦ 1) A = indicatorVec b A := by
  simp [signedIndicatorVec_def, indicatorVec_def]

/-- Coordinate support `supp(x) = {n : ℕ | b.coord n x ≠ 0}`. -/
def supp (b : SchauderBasis 𝕜 X) (x : X) : Set ℕ := {n : ℕ | b.coord n x ≠ 0}

@[simp, grind =]
theorem mem_supp (b : SchauderBasis 𝕜 X) {x : X} {n : ℕ} :
    n ∈ supp b x ↔ b.coord n x ≠ 0 := Iff.rfl

/-- Pairwise disjointness `A ⊔ B ⊔ x` between finite sets `A, B` and `supp b x`. -/
def AreDisjointWithSupp (b : SchauderBasis 𝕜 X) (A B : Finset ℕ) (x : X) : Prop :=
  Disjoint A B ∧ Disjoint (↑A : Set ℕ) (supp b x) ∧ Disjoint (↑B : Set ℕ) (supp b x)

theorem areDisjointWithSupp_def (b : SchauderBasis 𝕜 X) (A B : Finset ℕ) (x : X) :
    AreDisjointWithSupp b A B x ↔
      Disjoint A B ∧ Disjoint (↑A : Set ℕ) (supp b x) ∧ Disjoint (↑B : Set ℕ) (supp b x) :=
  Iff.rfl

@[simp, grind =]
theorem areDisjointWithSupp_iff (b : SchauderBasis 𝕜 X) (A B : Finset ℕ) (x : X) :
    AreDisjointWithSupp b A B x ↔
      Disjoint A B ∧ Disjoint (↑A : Set ℕ) (supp b x) ∧ Disjoint (↑B : Set ℕ) (supp b x) :=
  Iff.rfl

/-- Coordinate supremum norm `‖x‖_∞ = sup_n ‖b.coord n x‖`. -/
def coordSupNorm (b : SchauderBasis 𝕜 X) (x : X) : ℝ := ⨆ n : ℕ, ‖b.coord n x‖

theorem coordSupNorm_def (b : SchauderBasis 𝕜 X) (x : X) :
    coordSupNorm b x = ⨆ n : ℕ, ‖b.coord n x‖ := (rfl)

@[simp, grind =]
theorem coordSupNorm_zero (b : SchauderBasis 𝕜 X) : coordSupNorm b 0 = 0 := by
  simp [coordSupNorm_def]

/-- Unit sign scalar `sgn(c)` (`1` at `0`, `c / ‖c‖` for `c ≠ 0`). -/
def scalarSign (c : 𝕜) : 𝕜 := GreedyBasis.unitSign c

theorem scalarSign_def (c : 𝕜) : scalarSign c = GreedyBasis.unitSign c := (rfl)

@[simp, grind =]
theorem norm_scalarSign (c : 𝕜) : ‖scalarSign c‖ = 1 :=
  GreedyBasis.norm_unitSign c

@[simp, grind =]
theorem scalarSign_mul_norm (c : 𝕜) : scalarSign c * ((‖c‖ : ℝ) : 𝕜) = c :=
  GreedyBasis.unitSign_mul_norm c

/-- Predicate asserting `ε : ℕ → 𝕜` is a unit-modulus sign sequence (`‖ε n‖ = 1` for all `n`). -/
def IsSignSeq (ε : ℕ → 𝕜) : Prop := GreedyBasis.IsUnitSign ε

theorem isSignSeq_def (ε : ℕ → 𝕜) : IsSignSeq ε ↔ ∀ n : ℕ, ‖ε n‖ = 1 :=
  GreedyBasis.isUnitSign_iff ε

@[simp, grind =]
theorem isSignSeq_iff (ε : ℕ → 𝕜) : IsSignSeq ε ↔ ∀ n : ℕ, ‖ε n‖ = 1 :=
  GreedyBasis.isUnitSign_iff ε

theorem isSignSeq_const_one : IsSignSeq (fun _ : ℕ ↦ (1 : 𝕜)) :=
  GreedyBasis.isUnitSign_const_one

/-- `A` is a greedy set of order `m` for `x` (`Λ_m(x)`): `A.card = m` and
`‖b.coord k x‖ ≤ ‖b.coord n x‖` for all `n ∈ A` and `k ∉ A`. -/
def IsGreedySet (b : SchauderBasis 𝕜 X) (x : X) (m : ℕ) (A : Finset ℕ) : Prop :=
  A.card = m ∧ ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖

theorem isGreedySet_def (b : SchauderBasis 𝕜 X) (x : X) (m : ℕ) (A : Finset ℕ) :
    IsGreedySet b x m A ↔ A.card = m ∧ ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖ :=
  Iff.rfl

@[simp, grind =]
theorem isGreedySet_iff (b : SchauderBasis 𝕜 X) (x : X) (m : ℕ) (A : Finset ℕ) :
    IsGreedySet b x m A ↔ A.card = m ∧ ∀ n ∈ A, ∀ k ∉ A, ‖b.coord k x‖ ≤ ‖b.coord n x‖ :=
  Iff.rfl

@[simp, grind =]
theorem finsetProj_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (A : Finset ℕ) (x : X) :
    (toMarkushevich b hb).proj A x = finsetProj b A x := by
  simp [GreedyBasis.MarkushevichBasis.proj_def, finsetProj_apply, toMarkushevich_coord,
    coe_toMarkushevich]

@[simp, grind =]
theorem partialSum_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (m : ℕ) (x : X) :
    (toMarkushevich b hb).partialSum m x = b.proj m x := by
  simp [GreedyBasis.MarkushevichBasis.partialSum_def, SchauderBasis.proj_apply,
    toMarkushevich_coord, coe_toMarkushevich]

@[simp, grind =]
theorem indicatorSum_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (ε : ℕ → 𝕜) (A : Finset ℕ) :
    (toMarkushevich b hb).indicatorSum ε A = signedIndicatorVec b ε A := by
  simp [GreedyBasis.MarkushevichBasis.indicatorSum_def, signedIndicatorVec_def, coe_toMarkushevich]

@[simp, grind =]
theorem unsignedIndicatorSum_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (A : Finset ℕ) :
    (toMarkushevich b hb).unsignedIndicatorSum A = indicatorVec b A := by
  simp [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, indicatorVec_def,
    coe_toMarkushevich]

@[simp, grind =]
theorem support_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (x : X) :
    (toMarkushevich b hb).support x = supp b x := by
  ext n; simp [GreedyBasis.MarkushevichBasis.mem_support, mem_supp, toMarkushevich_coord]

/-- `toMarkushevich b hb` is `basisConst b`-Schauder. -/
theorem isSchauderWith_toMarkushevich (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) :
    (toMarkushevich b hb).IsSchauderWith (basisConst b) := by
  refine ((toMarkushevich b hb).isSchauderWith_iff (basisConst b)).mpr
    ⟨zero_lt_one.trans_le (one_le_basisConst b), fun m x ↦ ?_⟩
  rw [partialSum_toMarkushevich]
  exact norm_proj_le_basisConst b m x

/-- Characterization of `coordSupNorm b x ≤ r` for a semi-normalized Schauder basis in a Banach
space. -/
theorem coordSupNorm_le_iff {b : SchauderBasis 𝕜 X} [CompleteSpace X] (hb : b.IsSeminormalized)
    {x : X} {r : ℝ} : coordSupNorm b x ≤ r ↔ ∀ n : ℕ, ‖b.coord n x‖ ≤ r := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  have hlim : Tendsto (fun n ↦ ‖b.coord n x‖) atTop (𝓝 0) := by
    have h0 := ((toMarkushevich b hb).tendsto_coord_zero hX x).norm
    simpa only [toMarkushevich_coord, norm_zero] using h0
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖b.coord n x‖) := by
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      fun n ↦ ‖b.coord n x‖), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖b.coord k x‖) (Finset.mem_range.mpr hn)).trans
        (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.le.trans (le_max_left _ _)
  rw [coordSupNorm_def]
  exact ⟨fun h n ↦ (le_ciSup hbdd n).trans h, fun h ↦ ciSup_le h⟩

/-- Every vector in a Banach space with a semi-normalized Schauder basis admits a greedy set of
every order `m`. -/
theorem exists_isGreedySet {b : SchauderBasis 𝕜 X} [CompleteSpace X] (hb : b.IsSeminormalized)
    (x : X) (m : ℕ) : ∃ A : Finset ℕ, IsGreedySet b x m A := by
  have hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace 𝕜 X
  obtain ⟨A, hcard, hA⟩ := (toMarkushevich b hb).exists_isGreedySet_card hX m x
  refine ⟨A, hcard, ?_⟩
  have hA' := ((toMarkushevich b hb).isGreedySet_iff x A).mp hA
  simpa only [toMarkushevich_coord] using hA'

/-- Characterization of finite coordinate support: `supp b w ⊆ A ↔ finsetProj b A w = w`. -/
theorem supp_subset_iff_eq_finsetProj (b : SchauderBasis 𝕜 X) (w : X) (A : Finset ℕ) :
    supp b w ⊆ (A : Set ℕ) ↔ finsetProj b A w = w := by
  classical
  constructor
  · intro hsub
    have h0 : ∀ n ∉ A, b.coord n w = 0 := fun n hn ↦ by
      by_contra hne
      exact hn (Finset.mem_coe.mp (hsub hne))
    have hev : ∀ᶠ m : ℕ in atTop, b.proj m w = finsetProj b A w := by
      refine eventually_atTop.mpr ⟨A.sup id + 1, fun m hm ↦ ?_⟩
      have hsubA : A ⊆ Finset.range m := fun n hn ↦
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hn) hm)
      rw [SchauderBasis.proj_apply, finsetProj_apply, ← Finset.sum_sdiff hsubA]
      have hzero : ∑ n ∈ Finset.range m \ A, b.coord n w • b n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by rw [h0 n (Finset.mem_sdiff.mp hn).2, zero_smul]
      rw [hzero, zero_add]
    exact tendsto_nhds_unique (b.tendsto_proj w)
      (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) |>.symm
  · intro heq n hn
    rw [Finset.mem_coe]
    by_contra hnA
    have hcn : b.coord n (finsetProj b A w) = 0 := by
      rw [finsetProj_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [map_smul, show b.coord n (b i) = 0 by simp [b.ortho, ne_of_mem_of_not_mem hi hnA],
        smul_zero]
    exact hn (by rw [← heq, hcn])

theorem supp_subset_iff_exists_sum (b : SchauderBasis 𝕜 X) (w : X) (A : Finset ℕ) :
    supp b w ⊆ (A : Set ℕ) ↔ ∃ a : ℕ → 𝕜, w = ∑ n ∈ A, a n • b n := by
  classical
  rw [supp_subset_iff_eq_finsetProj]
  refine ⟨fun h ↦ ⟨fun n ↦ b.coord n w, ?_⟩, ?_⟩
  · rw [← finsetProj_apply]; exact h.symm
  · rintro ⟨a, rfl⟩
    rw [finsetProj_apply]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [GeneralSchauderBasis.coord_sum b a hn]

end Operations

/-! ### Section 3: Canonical `c₀` basis and equivalence -/

section C0Equivalence

/-- The canonical unit basis of `c₀ = C₀(ℕ, 𝕜)`. -/
def c0Basis (𝕜 : Type*) [RCLike 𝕜] : SchauderBasis 𝕜 C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).toSchauderBasis

@[simp, grind =]
theorem c0Basis_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    c0Basis 𝕜 n = ZeroAtInftyContinuousMap.single n (1 : 𝕜) := by
  rw [c0Basis, UnconditionalSchauderBasis.coe_toSchauderBasis,
    ZeroAtInftyContinuousMap.unconditionalBasis_apply]

@[simp, grind =]
theorem c0Basis_coord (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (c0Basis 𝕜).coord n = ZeroAtInftyContinuousMap.evalCLM 𝕜 n := by
  rw [c0Basis, UnconditionalSchauderBasis.toSchauderBasis_coord,
    ZeroAtInftyContinuousMap.unconditionalBasis_coord]

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `b` is equivalent to the canonical basis of `c₀`. -/
def IsEquivalentToC0 (b : SchauderBasis 𝕜 X) : Prop :=
  b.IsEquivalent (c0Basis 𝕜)

@[simp, grind =]
theorem isEquivalentToC0_iff (b : SchauderBasis 𝕜 X) :
    IsEquivalentToC0 b ↔ b.IsEquivalent (c0Basis 𝕜) := Iff.rfl

/-- `b` contains a strictly increasing subsequence equivalent to the canonical basis of `c₀`. -/
def HasSubseqEquivalentToC0 (b : SchauderBasis 𝕜 X) : Prop :=
  ∃ (u : ℕ → ℕ) (hu : StrictMono u), (b.subsequence u hu).IsEquivalent (c0Basis 𝕜)

@[simp, grind =]
theorem hasSubseqEquivalentToC0_iff (b : SchauderBasis 𝕜 X) :
    HasSubseqEquivalentToC0 b ↔
      ∃ (u : ℕ → ℕ) (hu : StrictMono u), (b.subsequence u hu).IsEquivalent (c0Basis 𝕜) := Iff.rfl

end C0Equivalence

end Papers.arxiv_2205_06839
