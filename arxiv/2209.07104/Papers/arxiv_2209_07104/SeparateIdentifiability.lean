module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Kong, Salah Sukkarieh, Travis J.
   Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, "Identifiability Analysis of Noise
   Covariances for LTI Stochastic Systems with Unknown Inputs", arXiv:2209.07104,
   https://arxiv.org/abs/2209.07104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_07104.Defs

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Separate Identifiability of `Q` and `R` (`arXiv:2209.07104`, Sections III.C–D)

This module formalizes the separate identifiability analysis for the process-noise covariance `Q`
(with `R` known) and the measurement-noise covariance `R` (with `Q` known) from Sections III.C–D
of He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng,
*Identifiability Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*
(`arXiv:2209.07104`, `NCI_TAC_V3.tex`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

All references are to `NCI_TAC_V3.tex`:
- **Full left annihilator**: `IsFullLeftAnnihilator`, `isFullLeftAnnihilator_def`,
  `isFullLeftAnnihilator_iff`, `isFullLeftAnnihilator_iff_ker_eq_range`.
- **Proposition 3 (`\label{only_Q}`, lines 844–928)**: `designMatQ_rank_eq_card_iff`,
  `prop3_card_le`, `prop3_caseA_mp`, `prop3_onlyQ_iff`, `prop3_caseB_mp`, `prop3_caseB_iff`,
  `prop3_caseC_mp`, `prop3_caseC_iff`, and counterexamples
  `exists_prop3_caseA_converse_counterexample`, `exists_prop3_caseB_converse_counterexample`,
  `exists_prop3_caseC_converse_counterexample`.
- **Corollary 1 (`\label{corco_estimateQ}`, lines 935–1002)**: `cor1_card_le`,
  `cor1_caseA_not_fullColRank`, `cor1_caseA_rank_ne`, `cor1_caseA_iff`,
  `cor1_caseB_not_fullColRank`, `cor1_caseC_mp`, `cor1_caseC_iff`, and
  `exists_cor1_caseC_converse_counterexample`.
- **Proposition 4 (`\label{corco_estimateR}`, lines 1056–1065) and positive witnesses**:
  `prop4_designMatR_necessary`, `prop4_card_le_two_mul`, `prop4_card_sq_le_two_mul_sq`,
  `exists_designMatQ_fullColRank_caseC_witness`, `exists_designMatR_fullColRank_witness`.

## Formalization Notes

1. **Proposition 3(ii)–(iv) and Corollary 1(iv) missing maximality condition on `K`**:
   The paper states only `K ≠ 0` and `K * H = 0`, which suffices for `(→)` (`prop3_caseA_mp`,
   `prop3_caseB_mp`, `prop3_caseC_mp`, `cor1_caseC_mp`), but not for `(←)`. When
   `K.rank < |p| - H.rank`, `K` can annihilate `C * G` as well as `H`; explicit admissible
   counterexamples in Cases (a), (b), (c) and `G = I_n` Case (c) are proved below. Adding
   `IsFullLeftAnnihilator K H` (`K * H = 0 ∧ K.rank + H.rank = |p|`, equivalently
   `ker K = range H`) restores all four `↔` equivalences.
2. **Corollary 1(ii) holds only by mutual impossibility**:
   When `G = I_n`, `C.rank = |n|`, `IsCaseA A B C D`, and `K * H = 0`, neither side of
   `\label{G_identity}` can ever hold (`cor1_caseA_not_fullColRank` and `cor1_caseA_rank_ne`),
   so `cor1_caseA_iff` is true vacuously.
-/

public section

namespace Papers.arxiv_2209_07104

open Matrix
open scoped Kronecker Matrix

/-! ### 1. Full left annihilator predicate and column-space helpers -/

section FullLeftAnnihilator

/-- `K : Matrix r p ℝ` is a **full left annihilator** of `H : Matrix p m ℝ` when `K * H = 0` and
`K.rank + H.rank = Fintype.card p` (equivalently `LinearMap.ker K.mulVecLin =
LinearMap.range H.mulVecLin`). -/
def IsFullLeftAnnihilator {r p m : Type*} [Fintype p] [Fintype m]
    (K : Matrix r p ℝ) (H : Matrix p m ℝ) : Prop :=
  K * H = 0 ∧ K.rank + H.rank = Fintype.card p

/-- Definitional unfolding of `IsFullLeftAnnihilator`. -/
theorem isFullLeftAnnihilator_def {r p m : Type*} [Fintype p] [Fintype m]
    (K : Matrix r p ℝ) (H : Matrix p m ℝ) :
    IsFullLeftAnnihilator K H = (K * H = 0 ∧ K.rank + H.rank = Fintype.card p) := by rfl

/-- Characterization of `IsFullLeftAnnihilator`. -/
@[simp, grind =]
theorem isFullLeftAnnihilator_iff {r p m : Type*} [Fintype p] [Fintype m]
    {K : Matrix r p ℝ} {H : Matrix p m ℝ} :
    IsFullLeftAnnihilator K H ↔ K * H = 0 ∧ K.rank + H.rank = Fintype.card p := by exact Iff.rfl

private lemma mul_eq_zero_iff_range_le_ker {r p m : Type*} [Fintype p] [Fintype m]
    (K : Matrix r p ℝ) (H : Matrix p m ℝ) :
    K * H = 0 ↔ LinearMap.range H.mulVecLin ≤ LinearMap.ker K.mulVecLin := by
  constructor
  · intro hKH y hy
    rcases hy with ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hKH, zero_mulVec]
  · intro hle
    classical
    ext i j
    have hj : H.mulVecLin (Pi.single j 1) ∈ LinearMap.ker K.mulVecLin :=
      hle ⟨Pi.single j 1, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec] at hj
    have hij := congrFun hj i
    simpa [mulVec_single] using hij

/-- A matrix `K` is a full left annihilator of `H` if and only if the right kernel of `K` equals
the column space of `H`. -/
theorem isFullLeftAnnihilator_iff_ker_eq_range {r p m : Type*} [Fintype p] [Fintype m]
    {K : Matrix r p ℝ} {H : Matrix p m ℝ} :
    IsFullLeftAnnihilator K H ↔ LinearMap.ker K.mulVecLin = LinearMap.range H.mulVecLin := by
  rw [isFullLeftAnnihilator_iff, mul_eq_zero_iff_range_le_ker]
  have hnull := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hnull
  have hH : Module.finrank ℝ ↥(LinearMap.range H.mulVecLin) = H.rank := rfl
  constructor
  · rintro ⟨hle, hdim⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hH]; omega)).symm
  · intro heq
    refine ⟨heq.symm.le, ?_⟩
    have hfin := congrArg (fun S : Submodule ℝ (p → ℝ) ↦ Module.finrank ℝ S) heq
    rw [hH] at hfin
    omega

end FullLeftAnnihilator

section BlockColHelpers

private lemma range_mulVecLin_fromCols {p n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix p n₁ ℝ) (B : Matrix p n₂ ℝ) :
    LinearMap.range (Matrix.fromCols A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [mulVecLin_apply, show (Matrix.fromCols A B) *ᵥ v =
        A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr) by
      rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext (j | j) <;> rfl,
        fromCols_mulVec]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  · refine sup_le ?_ ?_
    · rintro y ⟨v, rfl⟩; exact ⟨Sum.elim v 0, by simp [fromCols_mulVec]⟩
    · rintro y ⟨v, rfl⟩; exact ⟨Sum.elim 0 v, by simp [fromCols_mulVec]⟩

private lemma rank_fromCols_eq_add_of_disjoint {p n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A : Matrix p n₁ ℝ} {B : Matrix p n₂ ℝ}
    (hdisj : LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin = ⊥) :
    (Matrix.fromCols A B).rank = A.rank + B.rank := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [← range_mulVecLin_fromCols, hdisj, finrank_bot, add_zero] at hsum
  exact hsum

private lemma range_mulVecLin_zero {p n : Type*} [Fintype n] :
    LinearMap.range (0 : Matrix p n ℝ).mulVecLin = ⊥ := by ext y; simp

private lemma rank_fromCols_fromCols_zero_left {p n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (B : Matrix p n₂ ℝ) (C : Matrix p n₃ ℝ) :
    (Matrix.fromCols (Matrix.fromCols (0 : Matrix p n₁ ℝ) B) C).rank =
      (Matrix.fromCols B C).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_fromCols, range_mulVecLin_fromCols,
    range_mulVecLin_fromCols, range_mulVecLin_zero, bot_sup_eq]

private lemma rank_fromCols_fromCols_zero_right {p n₁ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (A : Matrix p n₁ ℝ) (C : Matrix p n₃ ℝ) :
    (Matrix.fromCols (Matrix.fromCols A (0 : Matrix p n₂ ℝ)) C).rank =
      (Matrix.fromCols A C).rank := by
  rw [Matrix.rank, Matrix.rank, range_mulVecLin_fromCols, range_mulVecLin_fromCols,
    range_mulVecLin_fromCols, range_mulVecLin_zero, sup_bot_eq]

private lemma rank_fromCols_eq_add_card_iff {p m g : Type*} [Fintype m] [Fintype g]
    (H : Matrix p m ℝ) (X : Matrix p g ℝ) :
    H.rank + Fintype.card g = (Matrix.fromCols H X).rank ↔
      X.rank = Fintype.card g ∧
        LinearMap.range H.mulVecLin ⊓ LinearMap.range X.mulVecLin = ⊥ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range H.mulVecLin) (LinearMap.range X.mulVecLin)
  rw [← range_mulVecLin_fromCols, ← Matrix.rank, ← Matrix.rank, ← Matrix.rank] at hsum
  have hle : X.rank ≤ Fintype.card g := X.rank_le_card_width
  constructor
  · intro h
    have hX : X.rank = Fintype.card g := by omega
    have hfin : Module.finrank ℝ
        ↥(LinearMap.range H.mulVecLin ⊓ LinearMap.range X.mulVecLin) = 0 := by omega
    exact ⟨hX, Submodule.finrank_eq_zero.mp hfin⟩
  · rintro ⟨hX, hbot⟩
    rw [hbot, finrank_bot, add_zero, hX] at hsum
    exact hsum.symm

end BlockColHelpers

/-! ### 2. Identifiability of `Q` when `R` is known (Proposition 3) -/

section Proposition3

/-- Characterization of full column rank for `designMatQ G C K`:
`(K C G ⊗ K C G)` has full column rank `|g × g|` if and only if `K C G` has full column rank
`|g|`. -/
theorem designMatQ_rank_eq_card_iff {n g p r : Type*} [Fintype n] [Fintype g] [Fintype p]
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ) :
    (designMatQ G C K).rank = Fintype.card (g × g) ↔
      (K * C * G).rank = Fintype.card g := by
  rw [designMatQ_eq_kronecker, rank_kronecker, Fintype.card_prod]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h]⟩

/-- **Proposition 3(i)**: `designMatQ G C K` can have full column rank only if
`Fintype.card g ≤ Fintype.card r`. -/
theorem prop3_card_le {n g p r : Type*} [Fintype n] [Fintype g] [Fintype p] [Fintype r]
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (hQ : (designMatQ G C K).rank = Fintype.card (g × g)) :
    Fintype.card g ≤ Fintype.card r := by
  rw [designMatQ_rank_eq_card_iff] at hQ
  exact hQ ▸ (K * C * G).rank_le_card_height

/-- **Proposition 3(ii), forward direction**: if `designMatQ G C K` has
full column rank and `K * decouplingMat A B C D = 0`, then
`rank H + |g| = rank [H, C * G]`. -/
theorem prop3_caseA_mp {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hQ : (designMatQ G C K).rank = Fintype.card (g × g))
    (hKH : K * decouplingMat A B C D = 0) :
    (decouplingMat A B C D).rank + Fintype.card g =
      (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank := by
  rw [designMatQ_rank_eq_card_iff] at hQ
  have hCG : (C * G).rank = Fintype.card g := by
    refine le_antisymm (C * G).rank_le_card_width ?_
    calc Fintype.card g = (K * (C * G)).rank := by rw [← Matrix.mul_assoc, hQ]
      _ ≤ (C * G).rank := rank_mul_le_right K (C * G)
  have hKCG_inj : Function.Injective (K * C * G).mulVec :=
    (rank_eq_card_iff_mulVec_injective _).mp hQ
  have hdisj : LinearMap.range (decouplingMat A B C D).mulVecLin ⊓
      LinearMap.range (C * G).mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr fun w ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ?_
    simp only [mulVecLin_apply] at hu hv
    have hv0 : (K * C * G) *ᵥ v = 0 := by
      calc (K * C * G) *ᵥ v = K *ᵥ ((C * G) *ᵥ v) := by rw [Matrix.mul_assoc, mulVec_mulVec]
        _ = K *ᵥ (decouplingMat A B C D *ᵥ u) := by rw [hv, ← hu]
        _ = (K * decouplingMat A B C D) *ᵥ u := by rw [mulVec_mulVec]
        _ = 0 := by rw [hKH, zero_mulVec]
    have hvz : v = 0 := hKCG_inj (hv0.trans (mulVec_zero _).symm)
    rw [Submodule.mem_bot, ← hv, hvz, mulVec_zero]
  rw [rank_fromCols_eq_add_of_disjoint hdisj, hCG]

/-- **Proposition 3(ii), repaired equivalence**: under
`IsFullLeftAnnihilator K (decouplingMat A B C D)`, `designMatQ G C K` has full column rank if and
only if `rank H + |g| = rank [H, C * G]`. -/
theorem prop3_onlyQ_iff {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hAnn : IsFullLeftAnnihilator K (decouplingMat A B C D)) :
    (designMatQ G C K).rank = Fintype.card (g × g) ↔
      (decouplingMat A B C D).rank + Fintype.card g =
        (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank := by
  constructor
  · exact fun hQ ↦ prop3_caseA_mp A B G C D K hQ hAnn.1
  · intro hrank
    obtain ⟨hCG, hdisj⟩ :=
      (rank_fromCols_eq_add_card_iff (decouplingMat A B C D) (C * G)).mp hrank
    have hCG_inj : Function.Injective (C * G).mulVec :=
      (rank_eq_card_iff_mulVec_injective _).mp hCG
    have hker : LinearMap.ker K.mulVecLin = LinearMap.range (decouplingMat A B C D).mulVecLin :=
      isFullLeftAnnihilator_iff_ker_eq_range.mp hAnn
    rw [designMatQ_rank_eq_card_iff, rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hveq
    suffices h0 : ∀ v : g → ℝ, (K * C * G) *ᵥ v = 0 → v = 0 by
      exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [mulVec_sub, hveq, sub_self]))
    intro v hv
    have hmemKer : (C * G) *ᵥ v ∈ LinearMap.ker K.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, hv]
    have hmemInf : (C * G) *ᵥ v ∈
        LinearMap.range (decouplingMat A B C D).mulVecLin ⊓ LinearMap.range (C * G).mulVecLin :=
      ⟨hker ▸ hmemKer, ⟨v, rfl⟩⟩
    rw [hdisj, Submodule.mem_bot] at hmemInf
    exact hCG_inj (hmemInf.trans (mulVec_zero _).symm)

private lemma rank_decouplingMat_of_D_eq_zero {n q p : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n) (hD : D = 0) :
    (decouplingMat A B C D).rank = B.rank := by
  rw [decouplingMat_def, hD, Matrix.mul_zero, sub_zero, rank_fromCols_zero_right,
    rank_mul_eq_right_of_rank_eq_card C B hC]

private lemma rank_fromCols_decouplingMat_of_D_eq_zero {n q g p : Type*} [Fintype n]
    [DecidableEq n] [Fintype q] [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) {C : Matrix p n ℝ} {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n)
    (hD : D = 0) :
    (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank = (Matrix.fromCols B G).rank := by
  rw [decouplingMat_def, hD, Matrix.mul_zero, sub_zero, rank_fromCols_fromCols_zero_right,
    ← mul_fromCols, rank_mul_eq_right_of_rank_eq_card C (Matrix.fromCols B G) hC]

/-- **Proposition 3(iii), forward direction**: in Case (b), when `C` has
full column rank and `K * decouplingMat A B C D = 0`, full column rank of `designMatQ G C K`
implies `B.rank + |g| = rank [B, G]`. -/
theorem prop3_caseB_mp {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hC : C.rank = Fintype.card n) (hB : IsCaseB A B C D)
    (hQ : (designMatQ G C K).rank = Fintype.card (g × g))
    (hKH : K * decouplingMat A B C D = 0) :
    B.rank + Fintype.card g = (Matrix.fromCols B G).rank := by
  have hD : D = 0 := (isCaseB_iff.mp hB).2
  have h := prop3_caseA_mp A B G C D K hQ hKH
  rwa [rank_decouplingMat_of_D_eq_zero A B hC hD,
    rank_fromCols_decouplingMat_of_D_eq_zero A B G hC hD] at h

/-- **Proposition 3(iii), repaired equivalence**: in Case (b), when `C`
has full column rank and `IsFullLeftAnnihilator K (decouplingMat A B C D)`, `designMatQ G C K` has
full column rank if and only if `B.rank + |g| = rank [B, G]`. -/
theorem prop3_caseB_iff {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hC : C.rank = Fintype.card n) (hB : IsCaseB A B C D)
    (hAnn : IsFullLeftAnnihilator K (decouplingMat A B C D)) :
    (designMatQ G C K).rank = Fintype.card (g × g) ↔
      B.rank + Fintype.card g = (Matrix.fromCols B G).rank := by
  have hD : D = 0 := (isCaseB_iff.mp hB).2
  rw [prop3_onlyQ_iff A B G C D K hAnn, rank_decouplingMat_of_D_eq_zero A B hC hD,
    rank_fromCols_decouplingMat_of_D_eq_zero A B G hC hD]

private lemma sub_mul_leftPseudoInv_eq_zero_of_isCaseC {n q p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D) :
    B - A * leftPseudoInv C * D = 0 := by
  have h0 : C * (B - A * leftPseudoInv C * D) = 0 := (isCaseC_iff.mp hCaseC).1
  calc B - A * leftPseudoInv C * D
      = (leftPseudoInv C * C) * (B - A * leftPseudoInv C * D) := by
          rw [leftPseudoInv_mul_self hC, Matrix.one_mul]
    _ = leftPseudoInv C * (C * (B - A * leftPseudoInv C * D)) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h0, Matrix.mul_zero]

private lemma rank_decouplingMat_of_isCaseC {n q p : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype p] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} (hCaseC : IsCaseC A B C D) :
    (decouplingMat A B C D).rank = D.rank := by
  rw [decouplingMat_def, (isCaseC_iff.mp hCaseC).1, rank_fromCols_zero_left]

private lemma rank_fromCols_decouplingMat_of_isCaseC {n q g p : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype g] [Fintype p] {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    (G : Matrix n g ℝ) {C : Matrix p n ℝ} {D : Matrix p q ℝ} (hCaseC : IsCaseC A B C D) :
    (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank =
      (Matrix.fromCols D (C * G)).rank := by
  rw [decouplingMat_def, (isCaseC_iff.mp hCaseC).1, rank_fromCols_fromCols_zero_left]

/-- **Proposition 3(iv), forward direction**: in Case (c), when `C` has
full column rank and `K * decouplingMat A B C D = 0`, full column rank of `designMatQ G C K`
implies `B - A M D = 0` and `D.rank + |g| = rank [D, C * G]`. -/
theorem prop3_caseC_mp {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D)
    (hQ : (designMatQ G C K).rank = Fintype.card (g × g))
    (hKH : K * decouplingMat A B C D = 0) :
    B - A * leftPseudoInv C * D = 0 ∧
      D.rank + Fintype.card g = (Matrix.fromCols D (C * G)).rank := by
  refine ⟨sub_mul_leftPseudoInv_eq_zero_of_isCaseC hC hCaseC, ?_⟩
  have h := prop3_caseA_mp A B G C D K hQ hKH
  rwa [rank_decouplingMat_of_isCaseC hCaseC,
    rank_fromCols_decouplingMat_of_isCaseC G hCaseC] at h

/-- **Proposition 3(iv), repaired equivalence**: in Case (c), when `C`
has full column rank and `IsFullLeftAnnihilator K (decouplingMat A B C D)`, `designMatQ G C K` has
full column rank if and only if `B - A M D = 0` and `D.rank + |g| = rank [D, C * G]`. -/
theorem prop3_caseC_iff {n q g p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype g] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (K : Matrix r p ℝ)
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D)
    (hAnn : IsFullLeftAnnihilator K (decouplingMat A B C D)) :
    (designMatQ G C K).rank = Fintype.card (g × g) ↔
      B - A * leftPseudoInv C * D = 0 ∧
        D.rank + Fintype.card g = (Matrix.fromCols D (C * G)).rank := by
  rw [prop3_onlyQ_iff A B G C D K hAnn, rank_decouplingMat_of_isCaseC hCaseC,
    rank_fromCols_decouplingMat_of_isCaseC G hCaseC]
  have hBMD := sub_mul_leftPseudoInv_eq_zero_of_isCaseC hC hCaseC
  exact ⟨fun h ↦ ⟨hBMD, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-! #### Errata counterexamples for unguarded Proposition 3 `(←)` -/

private lemma rank_col_fin1_eq_one {m : Type*} (v : Matrix m (Fin 1) ℝ) {i : m}
    (hi : v i 0 ≠ 0) : v.rank = Fintype.card (Fin 1) := by
  rw [rank_eq_card_iff_mulVec_injective]
  intro x y hxy
  have h0 : v i 0 * x 0 = v i 0 * y 0 := by simpa [mulVec, dotProduct] using congrFun hxy i
  ext j; fin_cases j; exact mul_left_cancel₀ hi h0

/-- **Erratum counterexample for unguarded Proposition 3(ii) `(←)` (Case (a))**:
with `n = 3, p = 4, q = 1, g = 1, r = 1`, `IsAdmissiblePlant A G C`, `C.rank = 3`, `IsCaseA`,
`r ≥ g`, `K ≠ 0`, `K * H = 0`, and `H.rank + 1 = (fromCols H (C * G)).rank` (`2 + 1 = 3`), yet
`designMatQ G C K = 0` has rank `0 ≠ 1`. -/
theorem exists_prop3_caseA_converse_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 1) ℝ)
      (G : Matrix (Fin 3) (Fin 1) ℝ) (C : Matrix (Fin 4) (Fin 3) ℝ)
      (D : Matrix (Fin 4) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 4) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 3) ∧
        IsCaseA A B C D ∧ Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        (decouplingMat A B C D).rank + Fintype.card (Fin 1) =
          (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank ∧
        (designMatQ G C K).rank ≠ Fintype.card (Fin 1 × Fin 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 0
  let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let G : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1]]
  let C : Matrix (Fin 4) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let D : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![1], ![0], ![0]]
  let K : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1]]
  have hC : C.rank = Fintype.card (Fin 3) := by
    rw [rank_eq_card_iff_mulVec_injective]; intro v₁ v₂ hv; ext i; fin_cases i
    · simpa [C, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
    · simpa [C, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
    · simpa [C, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 2
  have hAdm : IsAdmissiblePlant A G C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, by simp,
      rank_col_fin1_eq_one G (i := 2) (by simp [G])⟩
  have hCB : C * (B - A * leftPseudoInv C * D) = Matrix.of ![![1], ![0], ![0], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hCaseA : IsCaseA A B C D := by
    rw [isCaseA_iff, hCB]
    exact ⟨fun h0 ↦ by simpa using congrFun (congrFun h0 0) 0,
      fun h0 ↦ by simpa [D] using congrFun (congrFun h0 1) 0⟩
  have hKne : K ≠ 0 := fun h0 ↦ by simpa [K] using congrFun (congrFun h0 0) 3
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [decouplingMat_def, hCB, mul_fromCols]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [K, D]
  have hHrank : (decouplingMat A B C D).rank = 2 := by
    have hinj : Function.Injective (decouplingMat A B C D).mulVec := by
      intro v₁ v₂ hv; ext (j | j) <;> fin_cases j
      · simpa [decouplingMat_def, hCB, D, mulVec, dotProduct] using congrFun hv 0
      · simpa [decouplingMat_def, hCB, D, mulVec, dotProduct] using congrFun hv 1
    simpa using (rank_eq_card_iff_mulVec_injective (decouplingMat A B C D)).mpr hinj
  have hHCG_rank : (Matrix.fromCols (decouplingMat A B C D) (C * G)).rank = 3 := by
    have hCG : C * G = Matrix.of ![![0], ![0], ![1], ![0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, G, Matrix.mul_apply, Fin.sum_univ_three]
    have hinj : Function.Injective (Matrix.fromCols (decouplingMat A B C D) (C * G)).mulVec := by
      intro v₁ v₂ hv; ext ((j | j) | j) <;> fin_cases j
      · simpa [decouplingMat_def, hCB, D, hCG, mulVec, dotProduct] using congrFun hv 0
      · simpa [decouplingMat_def, hCB, D, hCG, mulVec, dotProduct] using congrFun hv 1
      · simpa [decouplingMat_def, hCB, D, hCG, mulVec, dotProduct] using congrFun hv 2
    simpa using (rank_eq_card_iff_mulVec_injective _).mpr hinj
  have hKCG : K * C * G = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [K, C, G, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨A, B, G, C, D, K, hAdm, hC, hCaseA, le_rfl, hKne, hKH, by rw [hHrank, hHCG_rank]; simp,
    by rw [designMatQ_eq_kronecker, hKCG, zero_kronecker, rank_zero]; simp⟩

/-- **Erratum counterexample for unguarded Proposition 3(iii) `(←)` (Case (b))**:
using the Example 3 plant (`n = 2, p = 3, q = 1, g = 1, r = 1`) with `K = ![![1, 1, 1]]`,
all standing hypotheses plus `K ≠ 0`, `K * H = 0`, and `B.rank + 1 = (fromCols B G).rank` hold,
yet `K * C * G = 0` so `designMatQ G C K = 0` has rank `0 ≠ 1`. -/
theorem exists_prop3_caseB_converse_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (G : Matrix (Fin 2) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 2) ℝ)
      (D : Matrix (Fin 3) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 3) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 2) ∧
        IsCaseB A B C D ∧ Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        B.rank + Fintype.card (Fin 1) = (Matrix.fromCols B G).rank ∧
        (designMatQ G C K).rank ≠ Fintype.card (Fin 1 × Fin 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![4]]
  let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, -2], ![1, 1], ![-2, 1]]
  let D : Matrix (Fin 3) (Fin 1) ℝ := 0
  let K : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 1]]
  have hC : C.rank = Fintype.card (Fin 2) := by
    rw [rank_eq_card_iff_mulVec_injective]; intro v₁ v₂ hv
    have h0 : v₁ 0 - 2 * v₁ 1 = v₂ 0 - 2 * v₂ 1 := by
      simpa [C, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_comm] using
        congrFun hv 0
    have h1 : v₁ 0 + v₁ 1 = v₂ 0 + v₂ 1 := by
      simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    ext i; fin_cases i <;> dsimp <;> linarith
  have hAdm : IsAdmissiblePlant A G C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, by simp,
      rank_col_fin1_eq_one G (i := 0) (by simp [G])⟩
  have hCB : C * B = Matrix.of ![![1], ![1], ![-2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hCaseB : IsCaseB A B C D := by
    rw [isCaseB_iff, hCB]
    exact ⟨fun h0 ↦ by simpa using congrFun (congrFun h0 0) 0, rfl⟩
  have hKne : K ≠ 0 := fun h0 ↦ by simpa [K] using congrFun (congrFun h0 0) 0
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [decouplingMat_def]; simp only [D, Matrix.mul_zero, sub_zero, mul_fromCols, hCB]
    ext i (j | j) <;> fin_cases i <;> fin_cases j
    · simp [K]; norm_num
    · simp [K]
  have hBrank : B.rank = 1 := rank_col_fin1_eq_one B (i := 0) (by simp [B])
  have hBG_rank : (Matrix.fromCols B G).rank = 2 := by
    have hinj : Function.Injective (Matrix.fromCols B G).mulVec := by
      intro v₁ v₂ hv
      have h0 : v₁ (Sum.inl 0) + v₁ (Sum.inr 0) = v₂ (Sum.inl 0) + v₂ (Sum.inr 0) := by
        simpa [B, G, mulVec, dotProduct] using congrFun hv 0
      have h1 : 4 * v₁ (Sum.inr 0) = 4 * v₂ (Sum.inr 0) := by
        simpa [B, G, mulVec, dotProduct] using congrFun hv 1
      ext (j | j) <;> fin_cases j <;> dsimp <;> linarith
    simpa using (rank_eq_card_iff_mulVec_injective (Matrix.fromCols B G)).mpr hinj
  have hKCG : K * C * G = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [K, C, G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  exact ⟨A, B, G, C, D, K, hAdm, hC, hCaseB, le_rfl, hKne, hKH, by rw [hBrank, hBG_rank]; simp,
    by rw [designMatQ_eq_kronecker, hKCG, zero_kronecker, rank_zero]; simp⟩

/-- **Erratum counterexample for unguarded Proposition 3(iv) `(←)` (Case (c))**:
with `n = 2, p = 3, q = 1, g = 1, r = 1`, `IsAdmissiblePlant A G C`, `C.rank = 2`, `IsCaseC`,
`r ≥ g`, `K ≠ 0`, `K * H = 0`, `B - A * M * D = 0`, and `D.rank + 1 = (fromCols D (C * G)).rank`
(`1 + 1 = 2`), yet `designMatQ G C K = 0` has rank `0 ≠ 1`. -/
theorem exists_prop3_caseC_converse_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (G : Matrix (Fin 2) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 2) ℝ)
      (D : Matrix (Fin 3) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 3) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 2) ∧
        IsCaseC A B C D ∧ Fintype.card (Fin 1) ≤ Fintype.card (Fin 1) ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        B - A * leftPseudoInv C * D = 0 ∧
        D.rank + Fintype.card (Fin 1) = (Matrix.fromCols D (C * G)).rank ∧
        (designMatQ G C K).rank ≠ Fintype.card (Fin 1 × Fin 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let C : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let K : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 0, 1]]
  have hC : C.rank = Fintype.card (Fin 2) := by
    rw [rank_eq_card_iff_mulVec_injective]; intro v₁ v₂ hv; ext i; fin_cases i
    · simpa [C, mulVec, dotProduct] using congrFun hv 0
    · simpa [C, mulVec, dotProduct] using congrFun hv 1
  have hAdm : IsAdmissiblePlant A G C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, by simp,
      rank_col_fin1_eq_one G (i := 1) (by simp [G])⟩
  have hBMD : B - A * leftPseudoInv C * D = 0 := by simp [A, B]
  have hCaseC : IsCaseC A B C D := by
    rw [isCaseC_iff, hBMD, Matrix.mul_zero]
    exact ⟨rfl, fun h0 ↦ by simpa [D] using congrFun (congrFun h0 0) 0⟩
  have hKne : K ≠ 0 := fun h0 ↦ by simpa [K] using congrFun (congrFun h0 0) 2
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [decouplingMat_def, hBMD, Matrix.mul_zero, mul_fromCols]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [K, D]
  have hDrank : D.rank = 1 := rank_col_fin1_eq_one D (i := 0) (by simp [D])
  have hDCG_rank : (Matrix.fromCols D (C * G)).rank = 2 := by
    have hCG : C * G = Matrix.of ![![0], ![1], ![0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C, G, Matrix.mul_apply, Fin.sum_univ_two]
    have hinj : Function.Injective (Matrix.fromCols D (C * G)).mulVec := by
      intro v₁ v₂ hv; ext (j | j) <;> fin_cases j
      · simpa [D, hCG, mulVec, dotProduct] using congrFun hv 0
      · simpa [D, hCG, mulVec, dotProduct] using congrFun hv 1
    simpa using (rank_eq_card_iff_mulVec_injective (Matrix.fromCols D (C * G))).mpr hinj
  have hKCG : K * C * G = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [K, C, G, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨A, B, G, C, D, K, hAdm, hC, hCaseC, le_rfl, hKne, hKH, hBMD,
    by rw [hDrank, hDCG_rank]; simp,
    by rw [designMatQ_eq_kronecker, hKCG, zero_kronecker, rank_zero]; simp⟩

end Proposition3

/-! ### 3. Specialization `G = I_n` (Corollary 1) -/

section Corollary1

private lemma mul_left_eq_zero_of_rank_mul_eq_card {n q p r : Type*} [Fintype n] [Fintype p]
    {K : Matrix r p ℝ} {C : Matrix p n ℝ} {M : Matrix n q ℝ}
    (hKC : (K * C).rank = Fintype.card n) (hKCM : K * (C * M) = 0) : M = 0 := by
  have hinj := (rank_eq_card_iff_mulVec_injective (K * C)).mp hKC
  ext i j
  have hcol : (K * C) *ᵥ (fun k ↦ M k j) = 0 := by
    ext a
    calc ((K * C) *ᵥ (fun k ↦ M k j)) a
        = ∑ k, (∑ b, K a b * C b k) * M k j := rfl
      _ = ∑ k, ∑ b, K a b * (C b k * M k j) := by simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ b, ∑ k, K a b * (C b k * M k j) := Finset.sum_comm
      _ = (K * (C * M)) a j := by simp only [Matrix.mul_apply, Finset.mul_sum]
      _ = 0 := by rw [hKCM, Matrix.zero_apply]
  exact congrFun (hinj (hcol.trans (mulVec_zero _).symm)) i

/-- **Corollary 1(i)**: when `G = 1`, `designMatQ 1 C K` can have full
column rank only if `Fintype.card n ≤ Fintype.card r`. -/
theorem cor1_card_le {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype r]
    (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (hQ : (designMatQ (1 : Matrix n n ℝ) C K).rank = Fintype.card (n × n)) :
    Fintype.card n ≤ Fintype.card r :=
  prop3_card_le 1 C K hQ

/-- **Corollary 1(ii), impossibility of LHS**: in Case (a) with
`G = 1`, if `K * decouplingMat A B C D = 0`, then `designMatQ 1 C K` never has full column rank
(neither `C.rank = |n|` nor `IsFullLeftAnnihilator` is needed). -/
theorem cor1_caseA_not_fullColRank {n q p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (K : Matrix r p ℝ) (hA : IsCaseA A B C D) (hKH : K * decouplingMat A B C D = 0) :
    (designMatQ (1 : Matrix n n ℝ) C K).rank < Fintype.card (n × n) := by
  refine lt_of_le_of_ne (rank_le_card_width _) fun hQ ↦ ?_
  rw [designMatQ_rank_eq_card_iff, Matrix.mul_one] at hQ
  have hX0 := mul_left_eq_zero_of_rank_mul_eq_card hQ (mul_decouplingMat_eq_zero_iff.mp hKH).1
  exact (isCaseA_iff.mp hA).1 (by rw [hX0, Matrix.mul_zero])

/-- **Corollary 1(ii), impossibility of RHS**: when `C` has full column
rank and `IsCaseA A B C D` holds, `rank [C, D]` can never equal `rank H + |n|`. -/
theorem cor1_caseA_rank_ne {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (hC : C.rank = Fintype.card n) (hA : IsCaseA A B C D) :
    (Matrix.fromCols C D).rank ≠ (decouplingMat A B C D).rank + Fintype.card n := by
  intro heq
  let X := B - A * leftPseudoInv C * D
  have hrange : LinearMap.range (Matrix.fromCols (decouplingMat A B C D) C).mulVecLin =
      LinearMap.range (Matrix.fromCols C D).mulVecLin := by
    rw [decouplingMat_def, range_mulVecLin_fromCols, range_mulVecLin_fromCols,
      range_mulVecLin_fromCols]
    have hle : LinearMap.range (C * X).mulVecLin ≤ LinearMap.range C.mulVecLin := by
      rintro y ⟨v, rfl⟩
      exact ⟨X *ᵥ v, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩
    rw [sup_assoc, sup_comm (LinearMap.range D.mulVecLin), ← sup_assoc, sup_of_le_right hle]
  have hrank : (Matrix.fromCols (decouplingMat A B C D) C).rank =
      (decouplingMat A B C D).rank + C.rank := by
    rw [Matrix.rank, hrange, ← Matrix.rank, heq, hC]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (decouplingMat A B C D).mulVecLin) (LinearMap.range C.mulVecLin)
  rw [← range_mulVecLin_fromCols, ← Matrix.rank, ← Matrix.rank, ← Matrix.rank] at hsum
  have hinf : LinearMap.range (decouplingMat A B C D).mulVecLin ⊓
      LinearMap.range C.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hCX0 : C * X = 0 := by
    classical
    ext i j
    have hmemH : (C * X) *ᵥ Pi.single j 1 ∈ LinearMap.range (decouplingMat A B C D).mulVecLin :=
      ⟨Sum.elim (Pi.single j 1) 0, by
        rw [mulVecLin_apply, decouplingMat_def, fromCols_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero]
        rfl⟩
    have hmemBot : (C * X) *ᵥ Pi.single j 1 ∈ (⊥ : Submodule ℝ (p → ℝ)) :=
      hinf ▸ ⟨hmemH, ⟨X *ᵥ Pi.single j 1, by rw [mulVecLin_apply, mulVec_mulVec]⟩⟩
    rw [Submodule.mem_bot] at hmemBot
    simpa [mulVec_single] using congrFun hmemBot i
  exact (isCaseA_iff.mp hA).1 hCX0

/-- **Corollary 1(ii)**: in Case (a) with
`G = 1`, `C.rank = |n|`, and `K * H = 0`, full column rank of `designMatQ 1 C K` is equivalent
to `rank [C, D] = rank H + |n|`, both sides being identically false. -/
theorem cor1_caseA_iff {n q p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (K : Matrix r p ℝ) (hC : C.rank = Fintype.card n) (hA : IsCaseA A B C D)
    (hKH : K * decouplingMat A B C D = 0) :
    (designMatQ (1 : Matrix n n ℝ) C K).rank = Fintype.card (n × n) ↔
      (Matrix.fromCols C D).rank = (decouplingMat A B C D).rank + Fintype.card n :=
  iff_of_false (cor1_caseA_not_fullColRank A B C D K hA hKH).ne
    (cor1_caseA_rank_ne A B C D hC hA)

/-- **Corollary 1(iii)**: in Case (b) with `G = 1`, if
`K * decouplingMat A B C D = 0`, then `designMatQ 1 C K` is never of full column rank. -/
theorem cor1_caseB_not_fullColRank {n q p r : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (K : Matrix r p ℝ) (hB : IsCaseB A B C D) (hKH : K * decouplingMat A B C D = 0) :
    (designMatQ (1 : Matrix n n ℝ) C K).rank < Fintype.card (n × n) := by
  refine lt_of_le_of_ne (rank_le_card_width _) fun hQ ↦ ?_
  rw [designMatQ_rank_eq_card_iff, Matrix.mul_one] at hQ
  obtain ⟨hCB_ne, hD0⟩ := isCaseB_iff.mp hB
  have hKCB : K * (C * B) = 0 := by simpa [hD0] using (mul_decouplingMat_eq_zero_iff.mp hKH).1
  have hB0 := mul_left_eq_zero_of_rank_mul_eq_card hQ hKCB
  exact hCB_ne (by rw [hB0, Matrix.mul_zero])

/-- **Corollary 1(iv), forward direction**: in Case (c) with `G = 1`,
when `C` has full column rank and `K * H = 0`, full column rank of `designMatQ 1 C K` implies
`B - A M D = 0` and `D.rank + |n| = rank [D, C]`. -/
theorem cor1_caseC_mp {n q p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (K : Matrix r p ℝ) (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D)
    (hQ : (designMatQ (1 : Matrix n n ℝ) C K).rank = Fintype.card (n × n))
    (hKH : K * decouplingMat A B C D = 0) :
    B - A * leftPseudoInv C * D = 0 ∧
      D.rank + Fintype.card n = (Matrix.fromCols D C).rank := by
  simpa only [Matrix.mul_one] using
    prop3_caseC_mp A B (1 : Matrix n n ℝ) C D K hC hCaseC hQ hKH

/-- **Corollary 1(iv), repaired equivalence**: in Case (c) with
`G = 1`, when `C` has full column rank and `IsFullLeftAnnihilator K (decouplingMat A B C D)`,
`designMatQ 1 C K` has full column rank if and only if `B - A M D = 0` and
`D.rank + |n| = rank [D, C]`. -/
theorem cor1_caseC_iff {n q p r : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ)
    (K : Matrix r p ℝ) (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D)
    (hAnn : IsFullLeftAnnihilator K (decouplingMat A B C D)) :
    (designMatQ (1 : Matrix n n ℝ) C K).rank = Fintype.card (n × n) ↔
      B - A * leftPseudoInv C * D = 0 ∧
        D.rank + Fintype.card n = (Matrix.fromCols D C).rank := by
  simpa only [Matrix.mul_one] using
    prop3_caseC_iff A B (1 : Matrix n n ℝ) C D K hC hCaseC hAnn

/-- **Erratum counterexample for unguarded Corollary 1(iv) `(←)` (Case (c) with `G = 1`)**:
with `n = 2, p = 4, q = 1, r = 2`, `IsAdmissiblePlant A 1 C`, `C.rank = 2`, `IsCaseC`, `r ≥ n`,
`K ≠ 0`, `K * H = 0`, `B - A * M * D = 0`, and `D.rank + 2 = (fromCols D C).rank` (`1 + 2 = 3`),
yet `K.rank = 1 < 3 = p - H.rank` and `designMatQ 1 C K = 0` has rank `0 ≠ 4`. -/
theorem exists_cor1_caseC_converse_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 4) (Fin 2) ℝ) (D : Matrix (Fin 4) (Fin 1) ℝ)
      (K : Matrix (Fin 2) (Fin 4) ℝ),
      IsAdmissiblePlant A (1 : Matrix (Fin 2) (Fin 2) ℝ) C ∧ C.rank = Fintype.card (Fin 2) ∧
        IsCaseC A B C D ∧ Fintype.card (Fin 2) ≤ Fintype.card (Fin 2) ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        B - A * leftPseudoInv C * D = 0 ∧
        D.rank + Fintype.card (Fin 2) = (Matrix.fromCols D C).rank ∧
        (designMatQ (1 : Matrix (Fin 2) (Fin 2) ℝ) C K).rank ≠ Fintype.card (Fin 2 × Fin 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := 0
  let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  let D : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1], ![0]]
  let K : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 1]]
  have hC : C.rank = Fintype.card (Fin 2) := by
    rw [rank_eq_card_iff_mulVec_injective]; intro v₁ v₂ hv; ext i; fin_cases i
    · simpa [C, mulVec, dotProduct] using congrFun hv 0
    · simpa [C, mulVec, dotProduct] using congrFun hv 1
  have hAdm : IsAdmissiblePlant A (1 : Matrix (Fin 2) (Fin 2) ℝ) C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, le_rfl, rank_one⟩
  have hBMD : B - A * leftPseudoInv C * D = 0 := by simp [A, B]
  have hCaseC : IsCaseC A B C D := by
    rw [isCaseC_iff, hBMD, Matrix.mul_zero]
    exact ⟨rfl, fun h0 ↦ by simpa [D] using congrFun (congrFun h0 2) 0⟩
  have hKne : K ≠ 0 := fun h0 ↦ by simpa [K] using congrFun (congrFun h0 0) 3
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [decouplingMat_def, hBMD, Matrix.mul_zero, mul_fromCols]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [K, D]
  have hDrank : D.rank = 1 := rank_col_fin1_eq_one D (i := 2) (by simp [D])
  have hDC_rank : (Matrix.fromCols D C).rank = 3 := by
    have hinj : Function.Injective (Matrix.fromCols D C).mulVec := by
      intro v₁ v₂ hv; ext (j | j) <;> fin_cases j
      · simpa [D, C, mulVec, dotProduct] using congrFun hv 2
      · simpa [D, C, mulVec, dotProduct] using congrFun hv 0
      · simpa [D, C, mulVec, dotProduct] using congrFun hv 1
    simpa using (rank_eq_card_iff_mulVec_injective (Matrix.fromCols D C)).mpr hinj
  have hKC : K * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, C, Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨A, B, C, D, K, hAdm, hC, hCaseC, le_rfl, hKne, hKH, hBMD,
    by rw [hDrank, hDC_rank]; simp,
    by rw [designMatQ_eq_kronecker, Matrix.mul_one, hKC, zero_kronecker, rank_zero]; simp⟩

end Corollary1

/-! ### 4. Identifiability of `R` when `Q` is known (Proposition 4) -/

section Proposition4

private lemma mul_vecMulVec_mul_transpose {r p : Type*} [Fintype p]
    (L M : Matrix r p ℝ) (h k : p → ℝ) :
    L * Matrix.vecMulVec h k * Mᵀ = Matrix.vecMulVec (L *ᵥ h) (M *ᵥ k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Proposition 4**: `designMatR A C K` is of full column rank only
if `kmMatrix A C K` has full column rank `|p|`. -/
theorem prop4_designMatR_necessary {n p r : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix r p ℝ)
    (hR : (designMatR A C K).rank = Fintype.card (p × p)) :
    (kmMatrix A C K).rank = Fintype.card p := by
  have hR_inj : Function.Injective (designMatR A C K).mulVec :=
    (rank_eq_card_iff_mulVec_injective _).mp hR
  rw [rank_eq_card_iff_mulVec_injective]
  intro h₁ h₂ heq
  suffices h0 : ∀ h : p → ℝ, kmMatrix A C K *ᵥ h = 0 → h = 0 by
    exact sub_eq_zero.mp (h0 (h₁ - h₂) (by rw [mulVec_sub, heq, sub_self]))
  intro h hh
  have hKh : K *ᵥ h = 0 := by
    ext i; simpa [kmMatrix_def, fromRows_mulVec] using congrFun hh (Sum.inl i)
  have hKCAMh : (K * C * A * leftPseudoInv C) *ᵥ h = 0 := by
    ext i; simpa [kmMatrix_def, fromRows_mulVec] using congrFun hh (Sum.inr i)
  let R₀ : Matrix p p ℝ := Matrix.vecMulVec h h
  have hS0 : autoCovZero A (0 : Matrix n (Fin 0) ℝ) C K 0 R₀ = 0 := by
    rw [autoCovZero_def, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      mul_vecMulVec_mul_transpose, mul_vecMulVec_mul_transpose, hKh, hKCAMh,
      Matrix.vecMulVec_zero, zero_add]
  have hS1 : autoCovOne A C K R₀ = 0 := by
    rw [autoCovOne_def, Matrix.neg_mul, Matrix.neg_mul, neg_eq_zero,
      mul_vecMulVec_mul_transpose, hKCAMh, hKh, Matrix.vecMulVec_zero]
  have hmul : designMatR A C K *ᵥ R₀.vec = 0 := by
    rw [designMatR_mulVec_vec A (0 : Matrix n (Fin 0) ℝ) C K 0 R₀, hS0, hS1]
    ext (i | i) <;> simp [Matrix.vec_zero]
  have hR0 : R₀ = 0 := vec_inj.mp (hR_inj (hmul.trans (mulVec_zero _).symm))
  ext i
  exact mul_self_eq_zero.mp (congrFun (congrFun hR0 i) i)

/-- Necessary row-count lower bound from Proposition 4:
`(designMatR A C K).rank = Fintype.card (p × p) → Fintype.card p ≤ 2 * Fintype.card r`. -/
theorem prop4_card_le_two_mul {n p r : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype r] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (hR : (designMatR A C K).rank = Fintype.card (p × p)) :
    Fintype.card p ≤ 2 * Fintype.card r := by
  have hle := (kmMatrix A C K).rank_le_card_height
  rwa [prop4_designMatR_necessary A C K hR, Fintype.card_sum, ← two_mul] at hle

/-- Necessary quadratic row-count lower bound from Proposition 4:
`(designMatR A C K).rank = Fintype.card (p × p) → Fintype.card p ^ 2 ≤ 2 * Fintype.card r ^ 2`. -/
theorem prop4_card_sq_le_two_mul_sq {n p r : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype r] (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (K : Matrix r p ℝ) (hR : (designMatR A C K).rank = Fintype.card (p × p)) :
    Fintype.card p ^ 2 ≤ 2 * Fintype.card r ^ 2 := by
  have hle := (designMatR A C K).rank_le_card_height
  rwa [hR, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, ← sq, ← sq, ← two_mul] at hle

end Proposition4

/-! ### 5. Positive non-vacuity witnesses -/

section PositiveWitnesses

/-- **Positive Case (c) witness with `G = 1` (`n = 1, p = 2, q = 1, r = 1`)**:
`IsAdmissiblePlant A 1 C`, `C.rank = 1`, `IsCaseC A B C D`, `IsFullLeftAnnihilator K H`,
`B - A * M * D = 0`, `D.rank + 1 = (fromCols D C).rank`, and `designMatQ 1 C K` has full column
rank `1`. -/
theorem exists_designMatQ_fullColRank_caseC_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 1) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissiblePlant A (1 : Matrix (Fin 1) (Fin 1) ℝ) C ∧ C.rank = Fintype.card (Fin 1) ∧
        IsCaseC A B C D ∧ IsFullLeftAnnihilator K (decouplingMat A B C D) ∧
        B - A * leftPseudoInv C * D = 0 ∧
        D.rank + Fintype.card (Fin 1) = (Matrix.fromCols D C).rank ∧
        (designMatQ (1 : Matrix (Fin 1) (Fin 1) ℝ) C K).rank = Fintype.card (Fin 1 × Fin 1) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hC : C.rank = Fintype.card (Fin 1) := rank_col_fin1_eq_one C (i := 0) (by simp [C])
  have hAdm : IsAdmissiblePlant A (1 : Matrix (Fin 1) (Fin 1) ℝ) C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, le_rfl, rank_one⟩
  have hBMD : B - A * leftPseudoInv C * D = 0 := by simp [A, B]
  have hCaseC : IsCaseC A B C D := by
    rw [isCaseC_iff, hBMD, Matrix.mul_zero]
    exact ⟨rfl, fun h0 ↦ by simpa [D] using congrFun (congrFun h0 1) 0⟩
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [decouplingMat_def, hBMD, Matrix.mul_zero, mul_fromCols]
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [K, D]
  have hKrank : K.rank = 1 := by
    refine le_antisymm (by simpa using K.rank_le_card_height) ?_
    rw [Matrix.rank, Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨K *ᵥ Pi.single 0 1, ⟨Pi.single 0 1, rfl⟩⟩, fun h0 ↦ by
      simpa [K, mulVec, dotProduct] using congrFun (congrArg Subtype.val h0) 0⟩
  have hDrank : D.rank = 1 := rank_col_fin1_eq_one D (i := 1) (by simp [D])
  have hAnn : IsFullLeftAnnihilator K (decouplingMat A B C D) := by
    rw [isFullLeftAnnihilator_iff, hKrank, rank_decouplingMat_of_isCaseC hCaseC, hDrank]
    exact ⟨hKH, rfl⟩
  have hDC_rank : (Matrix.fromCols D C).rank = 2 := by
    have hinj : Function.Injective (Matrix.fromCols D C).mulVec := by
      intro v₁ v₂ hv; ext (j | j) <;> fin_cases j
      · simpa [D, C, mulVec, dotProduct] using congrFun hv 1
      · simpa [D, C, mulVec, dotProduct] using congrFun hv 0
    simpa using (rank_eq_card_iff_mulVec_injective (Matrix.fromCols D C)).mpr hinj
  have hKC : K * C = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [K, C, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨A, B, C, D, K, hAdm, hC, hCaseC, hAnn, hBMD, by rw [hDrank, hDC_rank]; simp,
    by rw [designMatQ_rank_eq_card_iff, Matrix.mul_one, hKC, rank_one]⟩

/-- **Positive `designMatR` full-column-rank witness (`n = 1, p = 2, r = 2`)**:
with `A = 1`, `G = 1`, `C = ![![1], ![0]]`, `K = 1`, the plant is admissible with `C.rank = 1`,
`(designMatR A C K).rank = 4`, and `(kmMatrix A C K).rank = 2`. -/
theorem exists_designMatR_fullColRank_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 1) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧
        (designMatR A C K).rank = Fintype.card (Fin 2 × Fin 2) ∧
        (kmMatrix A C K).rank = Fintype.card (Fin 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hC : C.rank = Fintype.card (Fin 1) := rank_col_fin1_eq_one C (i := 0) (by simp [C])
  have hAdm : IsAdmissiblePlant A G C :=
    isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, le_rfl, rank_one⟩
  have hK1 : K = 1 := rfl
  have hR_rank : (designMatR A C K).rank = Fintype.card (Fin 2 × Fin 2) := by
    rw [rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv
    suffices h0 : ∀ v : Fin 2 × Fin 2 → ℝ, designMatR A C K *ᵥ v = 0 → v = 0 by
      exact sub_eq_zero.mp (h0 (v₁ - v₂) (by rw [mulVec_sub, hv, sub_self]))
    intro v hv
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ v (j, i)
    have hR₀_vec : R₀.vec = v := rfl
    rw [← hR₀_vec, designMatR_mulVec_vec A (0 : Matrix (Fin 1) (Fin 0) ℝ) C K 0 R₀] at hv
    have hS0 : autoCovZero A (0 : Matrix (Fin 1) (Fin 0) ℝ) C K 0 R₀ = 0 := by
      apply vec_inj.mp; ext ij; simpa [Matrix.vec_zero] using congrFun hv (Sum.inl ij)
    have hS1 : autoCovOne A C K R₀ = 0 := by
      apply vec_inj.mp; ext ij; simpa using congrFun hv (Sum.inr ij)
    simp only [autoCovOne_def, hK1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.neg_mul, neg_eq_zero] at hS1
    simp only [autoCovZero_def, Matrix.mul_zero, Matrix.zero_mul, zero_add, hK1,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hS0
    have hR0 : R₀ = 0 := by rwa [hS1, Matrix.zero_mul, add_zero] at hS0
    rw [← hR₀_vec, hR0, Matrix.vec_zero]
  exact ⟨A, G, C, K, hAdm, hC, hR_rank, prop4_designMatR_necessary A C K hR_rank⟩

end PositiveWitnesses

end Papers.arxiv_2209_07104
