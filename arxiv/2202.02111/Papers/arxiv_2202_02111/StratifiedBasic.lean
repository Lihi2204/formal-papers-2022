module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junze Zhang, "Complex structures on
   stratified Lie algebras", arXiv:2202.02111v1, https://arxiv.org/abs/2202.02111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ComplexSubalgebra
public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Papers.arxiv_2202_02111.IntermediateSeries

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Stratified Lie Algebras, Strata-Preserving Complex Structures, and Basic Obstructions

Formalization of Section 3.1 (Definition 3.1 through Proposition 3.8) of *Complex structures on
stratified Lie algebras* by Junze Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.IsStepStratification`,
  `Papers.arxiv_2202_02111.IsStrataPreserving`,
  `Papers.arxiv_2202_02111.AdmitsStratification`,
  `Papers.arxiv_2202_02111.AdmitsJInvariantStratification`: exact step-`k` stratifications built
  on `LieAlgebra.IsCarnotStratification`, strata-preserving complex structures, and existence of
  (`J`-invariant) stratifications.
- `Papers.arxiv_2202_02111.gradedBracket_of_isCarnotStratification`: proof that Definition 3.1's
  bracket-generating relations automatically satisfy `SetLike.GradedBracket`.
- `Papers.arxiv_2202_02111.twoStepStrata`,
  `Papers.arxiv_2202_02111.admitsStratification_of_isNilpotentOfStep_two`: canonical step-2
  stratification from any complement of `c_1`.
- `Papers.arxiv_2202_02111.not_admitsStratification_of_finrank_lcs_eq`: non-existence of a
  stratification when `dim c_j = 2n - 2j` for `2 ≤ n` (repaired for `2 ≤ n`; `n = 1` counterexample
  in `StepTwoCounterexamples.lean`).
- `Papers.arxiv_2202_02111.not_isStrataPreserving_of_finrank_one_eq_two`: a step-`k` (`k ≥ 2`)
  stratified Lie algebra with `dim n_1 = 2` admits no strata-preserving complex structure.
- `Papers.arxiv_2202_02111.admitsJInvariantStratification_of_isNilpotentOfStep_two`: every step-2
  nilpotent Lie algebra with a complex structure preserving `c_1` admits a `J`-invariant
  stratification.
- `Papers.arxiv_2202_02111.invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving`: a
  strata-preserving complex structure on a step-`k` stratified Lie algebra preserves every `c_j` and
  is nilpotent of step `k`.

## Source correspondence

- `Complex_structures_on_stratified_Lie_algebras.tex` (Section 3,
  lines 367–435, `arXiv:2202.02111v1`):
  - Definition 3.1 (L371–375): `IsStepStratification`, `IsStrataPreserving`,
    `AdmitsStratification`, `AdmitsJInvariantStratification`,
    `gradedBracket_of_isCarnotStratification`.
  -  (`\eqref{eq:e}`, L379–384): `lowerCentralSeries_toSubmodule_eq_iSup_Icc`,
    `lowerCentralSeries_pred_toSubmodule_eq_topStratum`,
    `isNilpotentOfStep_of_isStepStratification`, `stratum_ne_bot_of_isStepStratification`,
    `finrank_lowerCentralSeries_eq_sum_Icc`, `finrank_stratum_add_finrank_lcs_eq`,
    `lie_lowerCentralSeries_one_eq_bot_of_step_le_three`.
  -  (L387–394): `finrank_lieBracketSpan_le_one_of_finrank_eq_two`,
    `finrank_lcs_one_le_lcs_two_add_one_of_finrank_quot_eq_two`,
    `not_admitsStratification_of_finrank_lcs_eq`, `false_of_finrank_lcs_eq_two_mul_sub`.
  -  (L396–402), Remark 3.5 (L404–406):
    `not_isStrataPreserving_of_finrank_one_eq_two`,
    `eight_le_finrank_of_step_three_strataPreserving`,
    `finrank_ne_four_and_ne_six_of_step_three_strataPreserving`.
  -  (L410–419): `jInvariantBilinForm`, `exists_isCompl_invtSubmodule`,
    `admitsJInvariantStratification_of_isNilpotentOfStep_two`.
  - Remark 3.7 (L421–425): `invt_lcs_of_isBiInvariantComplexStructure`,
    `invt_ucs_of_isBiInvariantComplexStructure`, `invt_ucs_of_isAbelianComplexLieStructure`,
    `even_finrank_stratum_of_isBiInvariantComplexStructure`.
  -  (L427–434): `invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving`.

## Formalization Notes

- Proposition  (L387–390): requires `2 ≤ n`; for `n = 1` the 2-dimensional abelian
  Lie algebra `ℝ²` satisfies all hypotheses and admits a step-1 stratification (see
  `StepTwoCounterexamples.lean` and `README.md#formalization-notes`). For `2 ≤ n`, the hypotheses
  are in fact
  unsatisfiable for any `2n`-dimensional Lie algebra (`false_of_finrank_lcs_eq_two_mul_sub`).
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 1. Exact Step-`k` Stratifications and Strata-Preserving Complex Structures -/

section StratificationDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `ℕ`-indexed submodule family `𝒱` is an *exact step-`k` stratification* of `L` if `1 ≤ k`,
`𝒱 k ≠ ⊥`, and `𝒱` is a Carnot stratification of step at most `k`
(`LieAlgebra.IsCarnotStratification 𝒱 k`). -/
def IsStepStratification (𝒱 : ℕ → Submodule R L) (k : ℕ) : Prop :=
  1 ≤ k ∧ 𝒱 k ≠ ⊥ ∧ LieAlgebra.IsCarnotStratification 𝒱 k

/-- Definitional unfolding of `IsStepStratification`. -/
theorem isStepStratification_def (𝒱 : ℕ → Submodule R L) (k : ℕ) :
    IsStepStratification 𝒱 k =
      (1 ≤ k ∧ 𝒱 k ≠ ⊥ ∧ LieAlgebra.IsCarnotStratification 𝒱 k) := by rfl

@[simp, grind =]
theorem isStepStratification_iff {𝒱 : ℕ → Submodule R L} {k : ℕ} :
    IsStepStratification 𝒱 k ↔
      1 ≤ k ∧ 𝒱 k ≠ ⊥ ∧ LieAlgebra.IsCarnotStratification 𝒱 k := Iff.rfl

end StratificationDefs

section AdmitsStratificationDefs

/-- A Lie algebra `L` *admits a stratification* if there exist `k : ℕ` and an `ℕ`-graded Lie
algebra decomposition `𝒱` forming an exact step-`k` stratification. -/
def AdmitsStratification (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ∃ (k : ℕ) (𝒱 : ℕ → Submodule R L) (_ : GradedLieAlgebra 𝒱), IsStepStratification 𝒱 k

/-- Definitional unfolding of `AdmitsStratification`. -/
theorem admitsStratification_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    AdmitsStratification R L =
      ∃ (k : ℕ) (𝒱 : ℕ → Submodule R L) (_ : GradedLieAlgebra 𝒱),
        IsStepStratification 𝒱 k := by rfl

@[simp, grind =]
theorem admitsStratification_iff {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] :
    AdmitsStratification R L ↔
      ∃ (k : ℕ) (𝒱 : ℕ → Submodule R L) (_ : GradedLieAlgebra 𝒱),
        IsStepStratification 𝒱 k := Iff.rfl

end AdmitsStratificationDefs

section GradedBracketFromCarnot

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Carnot bracket-generating conditions (`LieAlgebra.IsCarnotStratification 𝒱 k`)
automatically satisfy the graded bracket law `[𝒱 i, 𝒱 j] ≤ 𝒱 (i + j)` by the Jacobi identity. -/
theorem gradedBracket_of_isCarnotStratification {𝒱 : ℕ → Submodule R L} {k : ℕ}
    (h𝒱 : LieAlgebra.IsCarnotStratification 𝒱 k) : SetLike.GradedBracket 𝒱 𝒱 where
  bracket_mem := by
    intro i j x y hx hy
    change ⁅x, y⁆ ∈ 𝒱 (i + j)
    have hlayer : ∀ m : ℕ, 𝒱 m = LieAlgebra.bracketLayer (𝒱 1) m := h𝒱.eq_bracketLayer
    have hzero : ∀ n : ℕ, ∀ u ∈ 𝒱 0, ∀ v ∈ 𝒱 n, ⁅u, v⁆ ∈ 𝒱 (0 + n) := by
      intro n u hu _ _
      rw [h𝒱.zero_eq_bot, Submodule.mem_bot] at hu
      simp [hu]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hzero j x hx y hy
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [h𝒱.zero_eq_bot, Submodule.mem_bot] at hy
        simp [hy]
      · rw [hlayer (i + j)]
        rw [hlayer i] at hx
        rw [hlayer j] at hy
        exact LieAlgebra.lieBracketSpan_bracketLayer_le (𝒱 1) hi hj
          (Submodule.lie_mem_lieBracketSpan hx hy)

end GradedBracketFromCarnot

section StrataPreservingDefs

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A real linear endomorphism `J` (in particular a complex structure) is *strata-preserving* for
`𝒱` if it preserves every stratum `𝒱 j`. -/
def IsStrataPreserving (𝒱 : ℕ → Submodule ℝ L) (J : Module.End ℝ L) : Prop :=
  ∀ j : ℕ, 𝒱 j ∈ Module.End.invtSubmodule J

/-- Definitional unfolding of `IsStrataPreserving`. -/
theorem isStrataPreserving_def (𝒱 : ℕ → Submodule ℝ L) (J : Module.End ℝ L) :
    IsStrataPreserving 𝒱 J = ∀ j : ℕ, 𝒱 j ∈ Module.End.invtSubmodule J := by rfl

@[simp, grind =]
theorem isStrataPreserving_iff {𝒱 : ℕ → Submodule ℝ L} {J : Module.End ℝ L} :
    IsStrataPreserving 𝒱 J ↔ ∀ j : ℕ, 𝒱 j ∈ Module.End.invtSubmodule J := Iff.rfl

/-- A Lie algebra `(L, J)` *admits a `J`-invariant step-`k` stratification* if it admits an exact
step-`k` stratification preserved by `J`. -/
def AdmitsJInvariantStratification (J : Module.End ℝ L) (k : ℕ) : Prop :=
  ∃ (𝒱 : ℕ → Submodule ℝ L) (_ : GradedLieAlgebra 𝒱),
    IsStepStratification 𝒱 k ∧ IsStrataPreserving 𝒱 J

/-- Definitional unfolding of `AdmitsJInvariantStratification`. -/
theorem admitsJInvariantStratification_def (J : Module.End ℝ L) (k : ℕ) :
    AdmitsJInvariantStratification J k =
      ∃ (𝒱 : ℕ → Submodule ℝ L) (_ : GradedLieAlgebra 𝒱),
        IsStepStratification 𝒱 k ∧ IsStrataPreserving 𝒱 J := by rfl

@[simp, grind =]
theorem admitsJInvariantStratification_iff {J : Module.End ℝ L} {k : ℕ} :
    AdmitsJInvariantStratification J k ↔
      ∃ (𝒱 : ℕ → Submodule ℝ L) (_ : GradedLieAlgebra 𝒱),
        IsStepStratification 𝒱 k ∧ IsStrataPreserving 𝒱 J := Iff.rfl

end StrataPreservingDefs

/-! ### 2. Lower Central Series, Dimensions, and Step-2 Stratifications -/

section StratifiedSeries

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  {𝒱 : ℕ → Submodule R L} [GradedLieAlgebra 𝒱]

/-- For a step-`k` stratified Lie algebra, `c_j` equals the internal direct sum (join) of the
strata `𝒱 l` over `j + 1 ≤ l ≤ k`. -/
theorem lowerCentralSeries_toSubmodule_eq_iSup_Icc {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    (j : ℕ) :
    (lowerCentralSeries R L L j).toSubmodule = ⨆ l ∈ Finset.Icc (j + 1) k, 𝒱 l := by
  have hcar : LieAlgebra.IsCarnotStratification 𝒱 k := (isStepStratification_iff.mp h𝒱).2.2
  rw [hcar.lowerCentralSeries_toSubmodule_eq_iSup j]
  refine le_antisymm (iSup₂_le fun l hl ↦ ?_) (iSup₂_le fun l hl ↦ ?_)
  · by_cases hlk : l ≤ k
    · exact le_iSup₂_of_le l (Finset.mem_Icc.mpr ⟨hl, hlk⟩) le_rfl
    · rw [hcar.eq_bot_of_gt (Nat.lt_of_not_ge hlk)]
      exact bot_le
  · exact le_iSup₂_of_le l (Finset.mem_Icc.mp hl).1 le_rfl

/-- In a step-`k` stratified Lie algebra, `(c_{k - 1}).toSubmodule = 𝒱 k`. -/
theorem lowerCentralSeries_pred_toSubmodule_eq_topStratum {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k) :
    (lowerCentralSeries R L L (k - 1)).toSubmodule = 𝒱 k := by
  have hk : 1 ≤ k := (isStepStratification_iff.mp h𝒱).1
  rw [lowerCentralSeries_toSubmodule_eq_iSup_Icc h𝒱 (k - 1)]
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hsub, Finset.Icc_self]
  simp

/-- Every step-`k` stratified Lie algebra is nilpotent of step `k`. -/
theorem isNilpotentOfStep_of_isStepStratification {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k) :
    IsNilpotentOfStep R L k := by
  obtain ⟨hk, hne, hcar⟩ := isStepStratification_iff.mp h𝒱
  refine (isNilpotentOfStep_iff R L k).mpr ⟨hk, hcar.lowerCentralSeries_eq_bot, fun hbot ↦ ?_⟩
  have htop := lowerCentralSeries_pred_toSubmodule_eq_topStratum h𝒱
  rw [hbot, LieSubmodule.bot_toSubmodule] at htop
  exact hne htop.symm

/-- In a step-`k` stratified Lie algebra with `k ≤ 3`, the derived ideal `c_1` is abelian
(`[c_1, c_1] = ⊥`). -/
theorem lie_lowerCentralSeries_one_eq_bot_of_step_le_three {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    (hk3 : k ≤ 3) :
    ⁅lowerCentralSeries R L L 1, lowerCentralSeries R L L 1⁆ = ⊥ := by
  have hcar : LieAlgebra.IsCarnotStratification 𝒱 k := (isStepStratification_iff.mp h𝒱).2.2
  rw [eq_bot_iff, ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hx' : x ∈ ⨆ l ∈ Finset.Icc 2 k, 𝒱 l := by
    rw [← lowerCentralSeries_toSubmodule_eq_iSup_Icc h𝒱 1]; exact hx
  have hy' : y ∈ ⨆ l ∈ Finset.Icc 2 k, 𝒱 l := by
    rw [← lowerCentralSeries_toSubmodule_eq_iSup_Icc h𝒱 1]; exact hy
  rw [SetLike.mem_coe, Submodule.mem_bot]
  refine Submodule.iSup_induction _ (motive := fun x ↦ ⁅x, y⁆ = 0) hx'
    (fun i u hu ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
  refine Submodule.iSup_induction _ (motive := fun u ↦ ⁅u, y⁆ = 0) hu
    (fun hi u hu' ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [add_lie, ha, hb, add_zero])
  refine Submodule.iSup_induction _ (motive := fun y ↦ ⁅u, y⁆ = 0) hy'
    (fun j v hv ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
  refine Submodule.iSup_induction _ (motive := fun v ↦ ⁅u, v⁆ = 0) hv
    (fun hj v hv' ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [lie_add, ha, hb, add_zero])
  have hmem : ⁅u, v⁆ ∈ 𝒱 (i + j) := by
    simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hu' hv'
  have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [hcar.eq_bot_of_gt (by omega), Submodule.mem_bot] at hmem
  exact hmem

end StratifiedSeries

section StratifiedNonzero

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every stratum `𝒱 j` with `1 ≤ j ≤ k` in a step-`k` stratified Lie algebra is nonzero. -/
theorem stratum_ne_bot_of_isStepStratification {𝒱 : ℕ → Submodule R L} {k j : ℕ}
    (h𝒱 : IsStepStratification 𝒱 k) (hj1 : 1 ≤ j) (hjk : j ≤ k) : 𝒱 j ≠ ⊥ := by
  have hcar : LieAlgebra.IsCarnotStratification 𝒱 k := (isStepStratification_iff.mp h𝒱).2.2
  have hne_k : 𝒱 k ≠ ⊥ := (isStepStratification_iff.mp h𝒱).2.1
  intro hbot
  have hall : ∀ m : ℕ, 𝒱 (j + m) = ⊥ := fun m ↦ by
    induction m with
    | zero => simpa using hbot
    | succ m ih =>
      rw [← Nat.add_assoc, hcar.succ_eq_lieBracketSpan (by omega), ih,
        Submodule.lieBracketSpan_bot_right]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact hne_k (hall m)

end StratifiedNonzero

section StratifiedFinrank

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {𝒱 : ℕ → Submodule K L} [GradedLieAlgebra 𝒱]

/-- In a finite-dimensional step-`k` stratified Lie algebra over a field `K`,
`dim c_j = ∑_{l = j + 1}^k dim (𝒱 l)`. -/
theorem finrank_lowerCentralSeries_eq_sum_Icc {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k) (j : ℕ) :
    Module.finrank K (lowerCentralSeries K L L j) =
      ∑ l ∈ Finset.Icc (j + 1) k, Module.finrank K (𝒱 l) := by
  have hind : iSupIndep 𝒱 :=
    (DirectSum.Decomposition.isInternal 𝒱).submodule_iSupIndep
  let s : Finset ℕ := Finset.Icc (j + 1) k
  have hind_s : iSupIndep (fun i : s ↦ 𝒱 i.1) :=
    hind.comp (Subtype.val_injective)
  have hsup : (lowerCentralSeries K L L j).toSubmodule = ⨆ i : s, 𝒱 i.1 := by
    rw [lowerCentralSeries_toSubmodule_eq_iSup_Icc h𝒱 j]
    exact iSup_subtype' (p := fun l ↦ l ∈ s) (f := fun l _ ↦ 𝒱 l)
  change Module.finrank K (lowerCentralSeries K L L j).toSubmodule = _
  rw [hsup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind_s]
  exact Finset.sum_coe_sort s (fun l ↦ Module.finrank K (𝒱 l))

/-- For `1 ≤ j ≤ k` in a finite-dimensional step-`k` stratified Lie algebra,
`dim (𝒱 j) + dim c_j = dim c_{j - 1}`. -/
theorem finrank_stratum_add_finrank_lcs_eq {k j : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    Module.finrank K (𝒱 j) + Module.finrank K (lowerCentralSeries K L L j) =
      Module.finrank K (lowerCentralSeries K L L (j - 1)) := by
  rw [finrank_lowerCentralSeries_eq_sum_Icc h𝒱 j,
    finrank_lowerCentralSeries_eq_sum_Icc h𝒱 (j - 1)]
  have hsub : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  rw [hsub]
  have hinsert : Finset.Icc j k = insert j (Finset.Icc (j + 1) k) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : j ∉ Finset.Icc (j + 1) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hinsert, Finset.sum_insert hnotmem]

end StratifiedFinrank

section TwoStepConstruction

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `ℕ`-indexed family `1 ↦ V₁`, `2 ↦ c_1`, `_ ↦ ⊥` built from a complement `V₁` of `c_1`. -/
def twoStepStrata (V₁ : Submodule R L) : ℕ → Submodule R L
  | 1 => V₁
  | 2 => (lowerCentralSeries R L L 1).toSubmodule
  | _ => ⊥

/-- Definitional values of `twoStepStrata` at `0`, `1`, `2`, and `n + 3`. -/
@[simp]
theorem twoStepStrata_zero (V₁ : Submodule R L) : twoStepStrata V₁ 0 = ⊥ := by rfl

/-- Value of `twoStepStrata` at degree `1`. -/
@[simp]
theorem twoStepStrata_one (V₁ : Submodule R L) : twoStepStrata V₁ 1 = V₁ := by rfl

/-- Value of `twoStepStrata` at degree `2`. -/
@[simp]
theorem twoStepStrata_two (V₁ : Submodule R L) :
    twoStepStrata V₁ 2 = (lowerCentralSeries R L L 1).toSubmodule := by rfl

/-- Value of `twoStepStrata` at degrees `n + 3`. -/
@[simp]
theorem twoStepStrata_add_three (V₁ : Submodule R L) (n : ℕ) :
    twoStepStrata V₁ (n + 3) = ⊥ := by rfl

private lemma isInternal_twoStepStrata {V₁ : Submodule R L}
    (hcompl : IsCompl V₁ (lowerCentralSeries R L L 1).toSubmodule) :
    DirectSum.IsInternal (twoStepStrata V₁) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro i
    rcases i with _ | _ | _ | n
    · simp [twoStepStrata_zero]
    · have hle : (⨆ (j : ℕ) (_ : j ≠ 1), twoStepStrata V₁ j) ≤
          (lowerCentralSeries R L L 1).toSubmodule := by
        refine iSup₂_le fun j hj ↦ ?_
        rcases j with _ | _ | _ | m
        · exact bot_le
        · exact (hj rfl).elim
        · exact le_rfl
        · exact bot_le
      exact hcompl.disjoint.mono_right hle
    · have hle : (⨆ (j : ℕ) (_ : j ≠ 2), twoStepStrata V₁ j) ≤ V₁ := by
        refine iSup₂_le fun j hj ↦ ?_
        rcases j with _ | _ | _ | m
        · exact bot_le
        · exact le_rfl
        · exact (hj rfl).elim
        · exact bot_le
      exact hcompl.disjoint.symm.mono_right hle
    · simp [twoStepStrata_add_three]
  · refine eq_top_iff.mpr ?_
    calc
      ⊤ = V₁ ⊔ (lowerCentralSeries R L L 1).toSubmodule := hcompl.sup_eq_top.symm
      _ ≤ ⨆ j, twoStepStrata V₁ j :=
        sup_le (le_iSup (twoStepStrata V₁) 1) (le_iSup (twoStepStrata V₁) 2)

/-- On a step-2 nilpotent Lie algebra, any complementary submodule `V₁` to `c_1` yields an exact
step-2 Carnot stratification `twoStepStrata V₁`. -/
theorem isStepStratification_twoStepStrata (hk : IsNilpotentOfStep R L 2) {V₁ : Submodule R L}
    (hcompl : IsCompl V₁ (lowerCentralSeries R L L 1).toSubmodule) :
    IsStepStratification (twoStepStrata V₁) 2 := by
  obtain ⟨_, hc2, hc1⟩ := (isNilpotentOfStep_iff R L 2).mp hk
  have hc1_sub_ne : (lowerCentralSeries R L L 1).toSubmodule ≠ ⊥ := by
    intro hbot
    exact hc1 (LieSubmodule.toSubmodule_injective hbot)
  have hbr_c1 : ∀ x : L, ∀ z ∈ lowerCentralSeries R L L 1, ⁅x, z⁆ = 0 := by
    intro x z hz
    have hmem : ⁅x, z⁆ ∈ lowerCentralSeries R L L 2 := by
      rw [lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hz
    rw [hc2, LieSubmodule.mem_bot] at hmem
    exact hmem
  have hv1_br : Submodule.lieBracketSpan V₁ V₁ = (lowerCentralSeries R L L 1).toSubmodule := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.lieBracketSpan_le]
      intro u _ v _
      change ⁅u, v⁆ ∈ lowerCentralSeries R L L 1
      rw [lowerCentralSeries_one_eq_top_lie_top]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
    · rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      have hx : x ∈ V₁ ⊔ (lowerCentralSeries R L L 1).toSubmodule := by
        rw [hcompl.sup_eq_top]; trivial
      have hy : y ∈ V₁ ⊔ (lowerCentralSeries R L L 1).toSubmodule := by
        rw [hcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      rw [add_lie, lie_add, lie_add, hbr_c1 x₁ y₂ hy₂, hbr_c1 x₂ y₂ hy₂,
        ← lie_skew x₂ y₁, hbr_c1 y₁ x₂ hx₂, neg_zero, add_zero, zero_add, add_zero]
      exact Submodule.lie_mem_lieBracketSpan hx₁ hy₁
  refine isStepStratification_iff.mpr ⟨by omega, hc1_sub_ne, ?_⟩
  refine LieAlgebra.isCarnotStratification_iff.mpr ⟨rfl, ?_, ?_⟩
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rfl
  · intro m hm
    rcases m with _ | _ | _ | n
    · omega
    · exact hv1_br.symm
    · rw [twoStepStrata_add_three, twoStepStrata_one, twoStepStrata_two, eq_comm, eq_bot_iff,
        Submodule.lieBracketSpan_le]
      intro u _ z hz
      rw [Submodule.mem_bot]
      exact hbr_c1 u z hz
    · rw [twoStepStrata_add_three, twoStepStrata_add_three, Submodule.lieBracketSpan_bot_right]

/-- `GradedLieAlgebra` structure on `twoStepStrata V₁` for any step-2 nilpotent Lie algebra and
complement `V₁` of `c_1`. -/
@[instance_reducible]
noncomputable def gradedLieAlgebraTwoStepStrata (hk : IsNilpotentOfStep R L 2)
    {V₁ : Submodule R L} (hcompl : IsCompl V₁ (lowerCentralSeries R L L 1).toSubmodule) :
    GradedLieAlgebra (twoStepStrata V₁) where
  toGradedBracket :=
    gradedBracket_of_isCarnotStratification (isStepStratification_twoStepStrata hk hcompl).2.2
  toDecomposition := (isInternal_twoStepStrata hcompl).chooseDecomposition

end TwoStepConstruction

/-- Every step-2 nilpotent Lie algebra over a field admits a step-2 stratification. -/
theorem admitsStratification_of_isNilpotentOfStep_two {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] (hk : IsNilpotentOfStep K L 2) :
    ∃ (𝒱 : ℕ → Submodule K L) (_ : GradedLieAlgebra 𝒱), IsStepStratification 𝒱 2 := by
  obtain ⟨V₁, hcompl⟩ := Submodule.exists_isCompl (lowerCentralSeries K L L 1).toSubmodule
  exact ⟨twoStepStrata V₁, gradedLieAlgebraTwoStepStrata hk hcompl.symm,
    isStepStratification_twoStepStrata hk hcompl.symm⟩

/-! ### 3. Two-Dimensional Horizontal Obstructions (Propositions 3.3 and 3.4) -/

section DimTwoObstructions

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- If a subspace `V` of a Lie algebra over a field `K` has dimension `2`, then `[V, V]` has
dimension at most `1`. -/
theorem finrank_lieBracketSpan_le_one_of_finrank_eq_two {V : Submodule K L}
    (hV : Module.finrank K V = 2) :
    Module.finrank K (Submodule.lieBracketSpan V V) ≤ 1 := by
  have hfinV : FiniteDimensional K V :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K V)
  let b : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hV
  let v₀ : L := (b 0 : L)
  let v₁ : L := (b 1 : L)
  have hle : Submodule.lieBracketSpan V V ≤ Submodule.span K {⁅v₀, v₁⁆} := by
    rw [Submodule.lieBracketSpan_le]
    intro x hx y hy
    have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • v₀ + (b.repr ⟨x, hx⟩ 1) • v₁ := by
      have h := (b.sum_repr ⟨x, hx⟩).symm
      rw [Fin.sum_univ_two] at h
      simpa [v₀, v₁] using congrArg Subtype.val h
    have hy_eq : y = (b.repr ⟨y, hy⟩ 0) • v₀ + (b.repr ⟨y, hy⟩ 1) • v₁ := by
      have h := (b.sum_repr ⟨y, hy⟩).symm
      rw [Fin.sum_univ_two] at h
      simpa [v₀, v₁] using congrArg Subtype.val h
    have hskew : ⁅v₁, v₀⁆ = -⁅v₀, v₁⁆ := by rw [← lie_skew]
    rw [hx_eq, hy_eq, add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
      lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, smul_zero, smul_zero,
      smul_zero, smul_zero, zero_add, add_zero, hskew, smul_neg, smul_neg]
    have hrew :
        (b.repr ⟨x, hx⟩ 0) • (b.repr ⟨y, hy⟩ 1) • ⁅v₀, v₁⁆ +
          -((b.repr ⟨x, hx⟩ 1) • (b.repr ⟨y, hy⟩ 0) • ⁅v₀, v₁⁆) =
        (b.repr ⟨x, hx⟩ 0 * b.repr ⟨y, hy⟩ 1 -
          b.repr ⟨x, hx⟩ 1 * b.repr ⟨y, hy⟩ 0) • ⁅v₀, v₁⁆ := by
      rw [smul_smul, smul_smul, sub_smul, sub_eq_add_neg]
    rw [hrew]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 : Module.finrank K (Submodule.span K {⁅v₀, v₁⁆}) ≤ 1 := by
    by_cases h0 : ⁅v₀, v₁⁆ = 0
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton h0]
  exact (Submodule.finrank_mono hle).trans h1

/-- In any finite-dimensional Lie algebra over a field `K` with `dim c_1 + 2 = dim L`, one has
`dim c_1 ≤ dim c_2 + 1`. -/
theorem finrank_lcs_one_le_lcs_two_add_one_of_finrank_quot_eq_two [FiniteDimensional K L]
    (hdim : Module.finrank K (lowerCentralSeries K L L 1) + 2 = Module.finrank K L) :
    Module.finrank K (lowerCentralSeries K L L 1) ≤
      Module.finrank K (lowerCentralSeries K L L 2) + 1 := by
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (lowerCentralSeries K L L 1).toSubmodule
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (lowerCentralSeries K L L 1).toSubmodule W
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hdimW : Module.finrank K W = 2 := by
    change Module.finrank K (lowerCentralSeries K L L 1).toSubmodule + 2 =
      Module.finrank K L at hdim
    omega
  have hc1_le : (lowerCentralSeries K L L 1).toSubmodule ≤
      Submodule.lieBracketSpan W W ⊔ (lowerCentralSeries K L L 2).toSubmodule := by
    rw [lowerCentralSeries_one_eq_top_lie_top, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have hx : x ∈ (lowerCentralSeries K L L 1).toSubmodule ⊔ W := by
      rw [hcompl.sup_eq_top]; trivial
    have hy : y ∈ (lowerCentralSeries K L L 1).toSubmodule ⊔ W := by
      rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hc2_l : ∀ u : L, ∀ z ∈ lowerCentralSeries K L L 1,
        ⁅u, z⁆ ∈ (lowerCentralSeries K L L 2).toSubmodule := fun u z hz ↦ by
      change ⁅u, z⁆ ∈ lowerCentralSeries K L L 2
      rw [lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hz
    have hc2_r : ∀ z ∈ lowerCentralSeries K L L 1, ∀ u : L,
        ⁅z, u⁆ ∈ (lowerCentralSeries K L L 2).toSubmodule := fun z hz u ↦ by
      rw [← lie_skew]
      exact (lowerCentralSeries K L L 2).neg_mem (hc2_l u z hz)
    rw [add_lie, lie_add, lie_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_right (hc2_r x₁ hx₁ y₁)
    · exact Submodule.mem_sup_right (hc2_r x₁ hx₁ y₂)
    · exact Submodule.mem_sup_right (hc2_l x₂ y₁ hy₁)
    · exact Submodule.mem_sup_left (Submodule.lie_mem_lieBracketSpan hx₂ hy₂)
  have h1 : Module.finrank K (Submodule.lieBracketSpan W W) ≤ 1 :=
    finrank_lieBracketSpan_le_one_of_finrank_eq_two hdimW
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.lieBracketSpan W W) (lowerCentralSeries K L L 2).toSubmodule
  have h3 : Module.finrank K (lowerCentralSeries K L L 1).toSubmodule ≤
      Module.finrank K ↥(Submodule.lieBracketSpan W W ⊔
        (lowerCentralSeries K L L 2).toSubmodule) :=
    Submodule.finrank_mono hc1_le
  change Module.finrank K (lowerCentralSeries K L L 1).toSubmodule ≤
    Module.finrank K (lowerCentralSeries K L L 2).toSubmodule + 1
  omega

/-- For `2 ≤ n`, no `2n`-dimensional Lie algebra over a field `K` satisfies
`dim c_j = 2n - 2j` for all `1 ≤ j ≤ n`. -/
theorem false_of_finrank_lcs_eq_two_mul_sub [FiniteDimensional K L] {n : ℕ} (hn : 2 ≤ n)
    (hdimL : Module.finrank K L = 2 * n)
    (hdimc : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Module.finrank K (lowerCentralSeries K L L j) = 2 * n - 2 * j) : False := by
  have h1 := hdimc 1 le_rfl (by omega)
  have h2 := hdimc 2 (by omega) hn
  have hbound := finrank_lcs_one_le_lcs_two_add_one_of_finrank_quot_eq_two (K := K) (L := L)
    (by omega)
  omega

/-- A `2n`-dimensional step-`n` nilpotent Lie algebra (`2 ≤ n`) over a field `K` with
`dim c_j = 2n - 2j` for `1 ≤ j ≤ n` does not admit a stratification. -/
theorem not_admitsStratification_of_finrank_lcs_eq [FiniteDimensional K L] {n : ℕ} (hn : 2 ≤ n)
    (hdimL : Module.finrank K L = 2 * n)
    (hstep : IsNilpotentOfStep K L n)
    (hdimc : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      Module.finrank K (lowerCentralSeries K L L j) = 2 * n - 2 * j) :
    ¬ AdmitsStratification K L := by
  intro hadm
  obtain ⟨k, 𝒱, hgr, h𝒱⟩ := admitsStratification_iff.mp hadm
  have hk_step : IsNilpotentOfStep K L k := isNilpotentOfStep_of_isStepStratification h𝒱
  have hkn : k = n := by
    have h1 := nilpotencyLength_eq_of_isNilpotentOfStep hk_step
    have h2 := nilpotencyLength_eq_of_isNilpotentOfStep hstep
    omega
  subst hkn
  have hdim1 : Module.finrank K (𝒱 1) = 2 := by
    have hsum := finrank_stratum_add_finrank_lcs_eq h𝒱 (j := 1) le_rfl (by omega)
    rw [Nat.sub_self, lowerCentralSeries_zero] at hsum
    have htop : Module.finrank K (⊤ : LieIdeal K L) = Module.finrank K L := by
      change Module.finrank K (⊤ : LieIdeal K L).toSubmodule = Module.finrank K L
      rw [LieSubmodule.top_toSubmodule, finrank_top]
    have hc1 := hdimc 1 le_rfl (by omega)
    omega
  have hv2_eq : 𝒱 2 = Submodule.lieBracketSpan (𝒱 1) (𝒱 1) :=
    (isStepStratification_iff.mp h𝒱).2.2.succ_eq_lieBracketSpan le_rfl
  have hdim2_le : Module.finrank K (𝒱 2) ≤ 1 := by
    rw [hv2_eq]
    exact finrank_lieBracketSpan_le_one_of_finrank_eq_two hdim1
  have hsum2 := finrank_stratum_add_finrank_lcs_eq h𝒱 (j := 2) (by omega) hn
  rw [show 2 - 1 = 1 from rfl] at hsum2
  have hc1 := hdimc 1 le_rfl (by omega)
  have hc2 := hdimc 2 (by omega) hn
  omega

end DimTwoObstructions

section StrataPreservingObstructions

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A finite-dimensional step-`k` stratified Lie algebra (`k ≥ 2`) with `dim n_1 = 2` admits no
strata-preserving complex structure. -/
theorem not_isStrataPreserving_of_finrank_one_eq_two [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    (hk2 : 2 ≤ k) (hdim1 : Module.finrank ℝ (𝒱 1) = 2) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    ¬ IsStrataPreserving 𝒱 J := by
  intro hpres
  have hne2 : 𝒱 2 ≠ ⊥ := stratum_ne_bot_of_isStepStratification h𝒱 (by omega) hk2
  have h2_ge : 2 ≤ Module.finrank ℝ (𝒱 2) :=
    two_le_finrank_of_invtSubmodule hJ.1 (isStrataPreserving_iff.mp hpres 2) hne2
  have hv2_eq : 𝒱 2 = Submodule.lieBracketSpan (𝒱 1) (𝒱 1) :=
    (isStepStratification_iff.mp h𝒱).2.2.succ_eq_lieBracketSpan le_rfl
  have h2_le : Module.finrank ℝ (𝒱 2) ≤ 1 := by
    rw [hv2_eq]
    exact finrank_lieBracketSpan_le_one_of_finrank_eq_two hdim1
  omega

/-- Any finite-dimensional step-3 stratified Lie algebra admitting a strata-preserving complex
structure has dimension at least `8`. -/
theorem eight_le_finrank_of_step_three_strataPreserving [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hpres : IsStrataPreserving 𝒱 J) :
    8 ≤ Module.finrank ℝ L := by
  have hsum : Module.finrank ℝ L = ∑ j ∈ Finset.Icc 1 3, Module.finrank ℝ (𝒱 j) :=
    LieAlgebra.finrank_eq_sum_Icc_of_isCarnotStratification (isStepStratification_iff.mp h𝒱).2.2
  have hsum3 : Module.finrank ℝ L =
      Module.finrank ℝ (𝒱 1) + Module.finrank ℝ (𝒱 2) + Module.finrank ℝ (𝒱 3) := by
    rw [hsum]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp [add_assoc]
  have hd1_ge : 2 ≤ Module.finrank ℝ (𝒱 1) :=
    two_le_finrank_of_invtSubmodule hJ.1 (isStrataPreserving_iff.mp hpres 1)
      (stratum_ne_bot_of_isStepStratification h𝒱 le_rfl (by omega))
  have hd2_ge : 2 ≤ Module.finrank ℝ (𝒱 2) :=
    two_le_finrank_of_invtSubmodule hJ.1 (isStrataPreserving_iff.mp hpres 2)
      (stratum_ne_bot_of_isStepStratification h𝒱 (by omega) (by omega))
  have hd3_ge : 2 ≤ Module.finrank ℝ (𝒱 3) :=
    two_le_finrank_of_invtSubmodule hJ.1 (isStrataPreserving_iff.mp hpres 3)
      (stratum_ne_bot_of_isStepStratification h𝒱 (by omega) le_rfl)
  have hev1 : Even (Module.finrank ℝ (𝒱 1)) :=
    even_finrank_of_invtSubmodule hJ.1 (𝒱 1) (isStrataPreserving_iff.mp hpres 1)
  have hne2 : Module.finrank ℝ (𝒱 1) ≠ 2 := fun h2 ↦
    not_isStrataPreserving_of_finrank_one_eq_two h𝒱 (by omega) h2 hJ hpres
  obtain ⟨m, hm⟩ := hev1
  omega

/-- A finite-dimensional step-3 stratified Lie algebra with a strata-preserving complex structure
cannot have dimension `4` or `6`. -/
theorem finrank_ne_four_and_ne_six_of_step_three_strataPreserving [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] (h𝒱 : IsStepStratification 𝒱 3)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hpres : IsStrataPreserving 𝒱 J) :
    Module.finrank ℝ L ≠ 4 ∧ Module.finrank ℝ L ≠ 6 := by
  have h8 := eight_le_finrank_of_step_three_strataPreserving h𝒱 hJ hpres
  omega

end StrataPreservingObstructions

/-! ### 4. Existence of `J`-Invariant Stratifications on Step-2 Nilpotent Lie Algebras -/

section StepTwoExistence

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The `J`-invariant bilinear form `ψ(X, Y) = φ(X, Y) + φ(J X, J Y)` averaged from a bilinear
form `φ`. -/
def jInvariantBilinForm (φ : LinearMap.BilinForm ℝ L) (J : Module.End ℝ L) :
    LinearMap.BilinForm ℝ L :=
  φ + φ.compl₁₂ J J

/-- Definitional unfolding of `jInvariantBilinForm`. -/
theorem jInvariantBilinForm_def (φ : LinearMap.BilinForm ℝ L) (J : Module.End ℝ L) :
    jInvariantBilinForm φ J = φ + φ.compl₁₂ J J := by rfl

/-- Evaluation of `jInvariantBilinForm`. -/
@[simp, grind =]
theorem jInvariantBilinForm_apply (φ : LinearMap.BilinForm ℝ L) (J : Module.End ℝ L) (x y : L) :
    jInvariantBilinForm φ J x y = φ x y + φ (J x) (J y) := by rfl

/-- `jInvariantBilinForm φ J` is `J`-invariant whenever `J ∘ₗ J = -id`. -/
theorem jInvariantBilinForm_map (φ : LinearMap.BilinForm ℝ L) {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) (x y : L) :
    jInvariantBilinForm φ J (J x) (J y) = jInvariantBilinForm φ J x y := by
  have hJJ : ∀ z : L, J (J z) = -z := fun z ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 z
  simp only [jInvariantBilinForm_apply, hJJ, map_neg, LinearMap.neg_apply, neg_neg, add_comm]

/-- `jInvariantBilinForm φ J` is symmetric whenever `φ` is symmetric. -/
theorem jInvariantBilinForm_isSymm {φ : LinearMap.BilinForm ℝ L} (hφ : φ.IsSymm)
    (J : Module.End ℝ L) : (jInvariantBilinForm φ J).IsSymm :=
  ⟨fun x y ↦ by
    simp only [jInvariantBilinForm_apply]
    rw [hφ.eq x y, hφ.eq (J x) (J y)]⟩

/-- `jInvariantBilinForm φ J` is positive definite whenever `φ` is positive definite. -/
theorem jInvariantBilinForm_pos {φ : LinearMap.BilinForm ℝ L}
    (hpos : ∀ x : L, x ≠ 0 → 0 < φ x x) (J : Module.End ℝ L) {x : L} (hx : x ≠ 0) :
    0 < jInvariantBilinForm φ J x x := by
  have h1 : 0 < φ x x := hpos x hx
  have h2 : 0 ≤ φ (J x) (J x) := by
    by_cases hJx : J x = 0
    · simp [hJx]
    · exact (hpos (J x) hJx).le
  rw [jInvariantBilinForm_apply]
  linarith

/-- Every `J`-invariant subspace `W` of a real vector space with `J ∘ₗ J = -id` admits a
`J`-invariant complement `U` (`IsCompl U W`), with no finite-dimensionality assumption. -/
theorem exists_isCompl_invtSubmodule {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (W : Submodule ℝ L) (hW : W ∈ Module.End.invtSubmodule J) :
    ∃ U : Submodule ℝ L, IsCompl U W ∧ U ∈ Module.End.invtSubmodule J := by
  let J_acs : TauCeti.AlmostComplexStructure L := ⟨J, hJ2⟩
  let := J_acs.complexModule
  have : IsScalarTower ℝ ℂ L := J_acs.complexModule_isScalarTower
  let WC : Submodule ℂ L :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := fun z x hx ↦ by
        change z • x ∈ W
        rw [J_acs.complexModule_smul_def z x]
        exact W.add_mem (W.smul_mem z.re hx) (W.smul_mem z.im (hW hx)) }
  obtain ⟨UC, hcomplC⟩ := Submodule.exists_isCompl WC
  let U : Submodule ℝ L := UC.restrictScalars ℝ
  have hUinv : U ∈ Module.End.invtSubmodule J := fun x hx ↦ by
    change J x ∈ UC
    have hI : Complex.I • x ∈ UC := UC.smul_mem Complex.I hx
    rwa [J_acs.complexModule_I_smul x] at hI
  refine ⟨U, ⟨?_, ?_⟩, hUinv⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxU, hxW⟩
    have hmem : x ∈ UC ⊓ WC := ⟨hxU, hxW⟩
    rw [hcomplC.symm.inf_eq_bot] at hmem
    exact hmem
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hmem : x ∈ UC ⊔ WC := by rw [hcomplC.symm.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, rfl⟩
    exact Submodule.add_mem_sup hu hw

/-- Every step-2 nilpotent real Lie algebra (of arbitrary dimension) with a complex structure `J`
preserving `c_1` admits a `J`-invariant step-2 stratification. -/
theorem admitsJInvariantStratification_of_isNilpotentOfStep_two (hk : IsNilpotentOfStep ℝ L 2)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hc1 : (lowerCentralSeries ℝ L L 1).toSubmodule ∈ Module.End.invtSubmodule J) :
    AdmitsJInvariantStratification J 2 := by
  obtain ⟨V₁, hcompl, hV₁⟩ :=
    exists_isCompl_invtSubmodule hJ.1 (lowerCentralSeries ℝ L L 1).toSubmodule hc1
  refine ⟨twoStepStrata V₁, gradedLieAlgebraTwoStepStrata hk hcompl,
    isStepStratification_twoStepStrata hk hcompl, ?_⟩
  rw [isStrataPreserving_iff]
  intro j
  rcases j with _ | _ | _ | n
  · intro x hx; rw [twoStepStrata_zero, Submodule.mem_bot] at hx; subst hx; simp
  · exact hV₁
  · exact hc1
  · intro x hx; rw [twoStepStrata_add_three, Submodule.mem_bot] at hx; subst hx; simp

end StepTwoExistence

/-! ### 5. Bi-Invariant, Abelian, and Strata-Preserving Complex Structures -/

section BiInvariantAndStrataPreserving

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A bi-invariant complex structure preserves every term `c_j` of the descending central series. -/
theorem invt_lcs_of_isBiInvariantComplexStructure {J : Module.End ℝ L}
    (hbi : LieAlgebra.IsBiInvariantComplexStructure J) (j : ℕ) :
    (lowerCentralSeries ℝ L L j).toSubmodule ∈ Module.End.invtSubmodule J := by
  have hbi_eq : ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆ :=
    (LieAlgebra.isBiInvariantComplexStructure_iff.mp hbi).2
  induction j with
  | zero => intro _ _; trivial
  | succ j _ =>
    intro x hx
    rw [Submodule.mem_comap]
    change x ∈ (lowerCentralSeries ℝ L L (j + 1)).toSubmodule at hx
    rw [lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx ⊢
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨u, -, v, hv, rfl⟩
    rw [hbi_eq u v]
    exact Submodule.subset_span ⟨J u, trivial, v, hv, rfl⟩

/-- A bi-invariant complex structure preserves every term `c^j` of the ascending central series. -/
theorem invt_ucs_of_isBiInvariantComplexStructure {J : Module.End ℝ L}
    (hbi : LieAlgebra.IsBiInvariantComplexStructure J) (j : ℕ) :
    ((⊥ : LieIdeal ℝ L).ucs j).toSubmodule ∈ Module.End.invtSubmodule J := by
  have hbi_eq : ∀ x y : L, J ⁅x, y⁆ = ⁅J x, y⁆ :=
    (LieAlgebra.isBiInvariantComplexStructure_iff.mp hbi).2
  induction j with
  | zero =>
    intro x hx
    rw [Submodule.mem_comap]
    change x ∈ (⊥ : LieIdeal ℝ L).ucs 0 at hx
    rw [LieSubmodule.ucs_zero, LieSubmodule.mem_bot] at hx
    subst hx; simp
  | succ j ih =>
    intro x hx
    rw [Submodule.mem_comap]
    change x ∈ (⊥ : LieIdeal ℝ L).ucs (j + 1) at hx
    change J x ∈ (⊥ : LieIdeal ℝ L).ucs (j + 1)
    rw [mem_ucs_bot_succ_iff] at hx ⊢
    intro y
    rw [← hbi_eq x y]
    exact ih (hx y)

/-- An abelian complex structure preserves every term `c^j` of the ascending central series. -/
theorem invt_ucs_of_isAbelianComplexLieStructure {J : Module.End ℝ L}
    (hab : LinearMap.IsAbelianComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    ((⊥ : LieIdeal ℝ L).ucs j).toSubmodule ∈ Module.End.invtSubmodule J := by
  obtain ⟨hJ, hcomm⟩ := LinearMap.isAbelianComplexLieStructure_iff.mp hab
  have hJJ : ∀ z : L, J (J z) = -z := hJ.apply_apply
  induction j with
  | zero =>
    intro x hx
    rw [Submodule.mem_comap]
    change x ∈ (⊥ : LieIdeal ℝ L).ucs 0 at hx
    rw [LieSubmodule.ucs_zero, LieSubmodule.mem_bot] at hx
    subst hx; simp
  | succ j ih =>
    intro x hx
    rw [Submodule.mem_comap]
    change x ∈ (⊥ : LieIdeal ℝ L).ucs (j + 1) at hx
    change J x ∈ (⊥ : LieIdeal ℝ L).ucs (j + 1)
    rw [mem_ucs_bot_succ_iff] at hx ⊢
    intro y
    have hbr : ⁅J x, y⁆ = -⁅x, J y⁆ := by
      have h1 : ⁅J x, J (J y)⁆ = ⁅x, J y⁆ := hcomm x (J y)
      rw [hJJ y, lie_neg] at h1
      exact neg_eq_iff_eq_neg.mp h1
    rw [hbr]
    exact ((⊥ : LieIdeal ℝ L).ucs j).neg_mem (hx (J y))

/-- On a finite-dimensional step-`k` stratified Lie algebra with a bi-invariant complex structure
`J`, every stratum `𝒱 j` has even real dimension. -/
theorem even_finrank_stratum_of_isBiInvariantComplexStructure [FiniteDimensional ℝ L]
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    {J : Module.End ℝ L} (hbi : LieAlgebra.IsBiInvariantComplexStructure J) (j : ℕ) :
    Even (Module.finrank ℝ (𝒱 j)) := by
  have hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J :=
    (LieAlgebra.isBiInvariantComplexStructure_iff.mp hbi).1
  have hcar : LieAlgebra.IsCarnotStratification 𝒱 k := (isStepStratification_iff.mp h𝒱).2.2
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rw [hcar.zero_eq_bot, finrank_bot]
    exact Even.zero
  · by_cases hjk : j ≤ k
    · have hsum := finrank_stratum_add_finrank_lcs_eq h𝒱 hj1 hjk
      have hev1 : Even (Module.finrank ℝ (lowerCentralSeries ℝ L L j)) :=
        even_finrank_of_invtSubmodule hJ.1 _ (invt_lcs_of_isBiInvariantComplexStructure hbi j)
      have hev2 : Even (Module.finrank ℝ (lowerCentralSeries ℝ L L (j - 1))) :=
        even_finrank_of_invtSubmodule hJ.1 _
          (invt_lcs_of_isBiInvariantComplexStructure hbi (j - 1))
      obtain ⟨a, ha⟩ := hev1
      obtain ⟨b, hb⟩ := hev2
      refine ⟨b - a, ?_⟩
      omega
    · rw [hcar.eq_bot_of_gt (Nat.lt_of_not_ge hjk), finrank_bot]
      exact Even.zero

/-- If `J` is a strata-preserving complex structure on a step-`k` stratified Lie algebra, then `J`
preserves every descending central series term `c_j` (hence `J c_j = c_j`) and `J` is nilpotent of
step `k`. -/
theorem invt_lcs_and_isNilpotentComplexOfStep_of_isStrataPreserving
    {𝒱 : ℕ → Submodule ℝ L} [GradedLieAlgebra 𝒱] {k : ℕ} (h𝒱 : IsStepStratification 𝒱 k)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hpres : IsStrataPreserving 𝒱 J) :
    (∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule ∈ Module.End.invtSubmodule J) ∧
      (∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule.map J =
        (lowerCentralSeries ℝ L L j).toSubmodule) ∧
      IsNilpotentComplexOfStep hJ k := by
  have hinv : ∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule ∈ Module.End.invtSubmodule J := by
    intro j
    rw [lowerCentralSeries_toSubmodule_eq_iSup_Icc h𝒱 j]
    intro x hx
    rw [Submodule.mem_comap]
    refine Submodule.iSup_induction _ (motive := fun x ↦ J x ∈ ⨆ l ∈ Finset.Icc (j + 1) k, 𝒱 l) hx
      (fun l u hu ↦ ?_) (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    refine Submodule.iSup_induction _ (motive := fun u ↦ J u ∈ ⨆ l ∈ Finset.Icc (j + 1) k, 𝒱 l) hu
      (fun hl u hu' ↦ Submodule.mem_iSup_of_mem l
        (Submodule.mem_iSup_of_mem hl (isStrataPreserving_iff.mp hpres l hu')))
      (by simp) (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
  have hmap : ∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule.map J =
      (lowerCentralSeries ℝ L L j).toSubmodule := fun j ↦
    map_eq_self_of_invtSubmodule hJ.1 (hinv j)
  have hstep : IsNilpotentOfStep ℝ L k := isNilpotentOfStep_of_isStepStratification h𝒱
  exact ⟨hinv, hmap,
    (pSeries_eq_lcs_and_isNilpotentComplexOfStep_of_invt_lcs hstep hJ hinv).2⟩

end BiInvariantAndStrataPreserving

end Papers.arxiv_2202_02111
