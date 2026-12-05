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

public import PaperLib.Geometry.Lie.ComplexProduct
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Real.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Nilpotent Complex Structures and $J$-Invariant Central Series

Formalization of Sections 2.1–2.3 of *Complex structures on stratified Lie algebras* by Junze
Zhang (`arXiv:2202.02111v1`, 2022).

## Main declarations

- `Papers.arxiv_2202_02111.IsNilpotentOfStep`: step-`k` nilpotency predicate on Lie algebras
  (`1 ≤ k ∧ c_k = ⊥ ∧ c_{k - 1} ≠ ⊥`).
- `Papers.arxiv_2202_02111.jInvAscending`, `Papers.arxiv_2202_02111.jInvDescending`: the
  $J$-invariant ascending central series $\mathfrak{d}^j$ and $J$-invariant descending central
  series $\mathfrak{d}_j$ of Lie ideals.
- `Papers.arxiv_2202_02111.IsNilpotentComplexOfStep`,
  `Papers.arxiv_2202_02111.IsNilpotentComplex`: nilpotent complex structures of step `j₀`.
- `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_iff_jInvDescending_le_of_isNilpotentOfStep`,
  `Papers.arxiv_2202_02111.isNilpotentComplexOfStep_iff_isLieAbelian_quot_of_isNilpotentOfStep`:
  characterizations of nilpotent complex structures of step `k` on step-`k` nilpotent Lie algebras.

## Source correspondence

- `Complex_structures_on_stratified_Lie_algebras.tex` (Section 2,
  `arXiv:2202.02111v1`):
  - , : `mem_ucs_bot_succ_iff`, `ucs_bot_one_eq_center`,
    `lowerCentralSeries_one_eq_top_lie_top`, `map_mkQ_ucs_bot_succ_eq_center`,
    `map_mkQ_lowerCentralSeries_le_center`, `IsNilpotentOfStep`,
    `isNilpotent_of_isNilpotentOfStep`.
  - , : `jInvAscending`, `jInvDescending`, `IsNilpotentComplexOfStep`,
    `IsNilpotentComplex`, `map_mkQ_jInvAscending_succ_eq_center_inf_map`,
    `jInvAscending_one_eq_center_inf_map`, `jInvAscending_one_ne_bot_of_isNilpotentComplex`,
    `jInvAscending_strictMono_of_lt`, `step_le_complexStep`, `two_mul_complexStep_le_finrank`,
    `isNilpotent_of_isNilpotentComplex`, `lowerCentralSeries_sup_map_le_jInvDescending`,
    `invt_ucs_iff_jInvAscending_eq_ucs`, `invt_lcs_iff_jInvDescending_eq_lcs`.
  - , , Cor 2.7, Rem 2.8: `isLieAbelian_quot_jInvAscending_of_step`,
    `isNilpotentComplex_le_of_isLieAbelian_quot`, `jInvDescending_le_jInvAscending`,
    `isNilpotentComplex_le_of_jInvDescending_le_jInvAscending`,
    `jInvDescending_pred_le_jInvAscending_one`, `isLieAbelian_jInvDescending_pred`,
    `isLieAbelian_quot_iff_forall_jInvDescending_le`,
    `isNilpotentComplexOfStep_iff_jInvDescending_le_of_isNilpotentOfStep`,
    `isNilpotentComplexOfStep_iff_isLieAbelian_quot_of_isNilpotentOfStep`.

## Formalization Notes

- None in Section 2 (`Lemma \ref{9}` converse explicitly includes `[Nontrivial L]` and `1 ≤ j₀`).
-/

public section

namespace Papers.arxiv_2202_02111

open LieModule LieAlgebra

/-! ### 1. Central Series and Nilpotency Step -/

/-- A Lie algebra `L` over `R` is *nilpotent of step `k`* (`1 ≤ k`) if
`lowerCentralSeries R L L k = ⊥` and `lowerCentralSeries R L L (k - 1) ≠ ⊥`. -/
def IsNilpotentOfStep (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (k : ℕ) : Prop :=
  1 ≤ k ∧ lowerCentralSeries R L L k = ⊥ ∧ lowerCentralSeries R L L (k - 1) ≠ ⊥

/-- Definitional unfolding of `IsNilpotentOfStep`. -/
theorem isNilpotentOfStep_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (k : ℕ) :
    IsNilpotentOfStep R L k =
      (1 ≤ k ∧ lowerCentralSeries R L L k = ⊥ ∧ lowerCentralSeries R L L (k - 1) ≠ ⊥) := by rfl

@[simp, grind =]
theorem isNilpotentOfStep_iff (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (k : ℕ) :
    IsNilpotentOfStep R L k ↔
      1 ≤ k ∧ lowerCentralSeries R L L k = ⊥ ∧ lowerCentralSeries R L L (k - 1) ≠ ⊥ := Iff.rfl

section CentralSeriesBasics

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Membership in the `(j + 1)`-st upper central series term `(⊥ : LieIdeal R L).ucs (j + 1)`
holds iff all Lie brackets with `L` land in `(⊥ : LieIdeal R L).ucs j`. -/
theorem mem_ucs_bot_succ_iff (j : ℕ) (x : L) :
    x ∈ (⊥ : LieIdeal R L).ucs (j + 1) ↔ ∀ y : L, ⁅x, y⁆ ∈ (⊥ : LieIdeal R L).ucs j := by
  rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
  refine forall_congr' fun y ↦ ?_
  rw [← lie_skew x y, neg_mem_iff]

/-- The first upper central series term equals the center of `L`. -/
theorem ucs_bot_one_eq_center :
    (⊥ : LieIdeal R L).ucs 1 = LieAlgebra.center R L := by
  simpa using (LieSubmodule.ucs_bot_one (R := R) (L := L) (M := L))

/-- The first lower central series term equals `[⊤, ⊤]`. -/
theorem lowerCentralSeries_one_eq_top_lie_top :
    lowerCentralSeries R L L 1 = ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ := by
  rw [lowerCentralSeries_succ, lowerCentralSeries_zero]

/-- The quotient `c^{j+1} / c^j` equals the center of `L ⧸ c^j`. -/
theorem map_mkQ_ucs_bot_succ_eq_center (j : ℕ) :
    LieIdeal.map (LieIdeal.mkQ ((⊥ : LieIdeal R L).ucs j)) ((⊥ : LieIdeal R L).ucs (j + 1)) =
      LieAlgebra.center R (L ⧸ (⊥ : LieIdeal R L).ucs j) := by
  set I : LieIdeal R L := (⊥ : LieIdeal R L).ucs j
  apply LieSubmodule.toSubmodule_injective
  rw [LieIdeal.coe_map_of_surjective I.surjective_mkQ]
  ext q
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q
  simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, LieHom.coe_toLinearMap,
    LieModule.mem_maxTrivSubmodule]
  constructor
  · rintro ⟨y, hy, hyx⟩ z
    obtain ⟨w, rfl⟩ := I.surjective_mkQ z
    rw [← hyx, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero, ← lie_skew]
    exact neg_mem ((mem_ucs_bot_succ_iff j y).mp hy w)
  · intro hx
    refine ⟨x, (mem_ucs_bot_succ_iff j x).mpr fun y ↦ ?_, rfl⟩
    rw [← lie_skew, neg_mem_iff, ← LieIdeal.mkQ_eq_zero (I := I), LieHom.map_lie]
    exact hx (I.mkQ y)

/-- For every `j : ℕ`, `c_j / c_{j+1}` is contained in the center of `L ⧸ c_{j+1}`. -/
theorem map_mkQ_lowerCentralSeries_le_center (j : ℕ) :
    LieIdeal.map (LieIdeal.mkQ (lowerCentralSeries R L L (j + 1))) (lowerCentralSeries R L L j) ≤
      LieAlgebra.center R (L ⧸ lowerCentralSeries R L L (j + 1)) := by
  set I : LieIdeal R L := lowerCentralSeries R L L (j + 1)
  intro q hq
  rw [← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective I.surjective_mkQ] at hq
  rcases hq with ⟨x, hx, rfl⟩
  rw [LieModule.mem_maxTrivSubmodule]
  intro q'
  obtain ⟨y, rfl⟩ := I.surjective_mkQ q'
  rw [LieHom.coe_toLinearMap, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  change ⁅y, x⁆ ∈ lowerCentralSeries R L L (j + 1)
  rw [lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx

/-- Any Lie algebra nilpotent of step `k` is nilpotent (`LieRing.IsNilpotent L`). -/
theorem isNilpotent_of_isNilpotentOfStep {k : ℕ} (hk : IsNilpotentOfStep R L k) :
    LieRing.IsNilpotent L :=
  (LieModule.isNilpotent_iff R L L).mpr ⟨k, hk.2.1⟩

/-- Any Lie algebra nilpotent of step `k` is nontrivial. -/
theorem nontrivial_of_isNilpotentOfStep {k : ℕ} (hk : IsNilpotentOfStep R L k) : Nontrivial L := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hk.2.2 (Subsingleton.elim _ _)

/-- A Lie algebra `L` of nilpotency step `k` has `nilpotencyLength L L = k`. -/
theorem nilpotencyLength_eq_of_isNilpotentOfStep {k : ℕ} (hk : IsNilpotentOfStep R L k) :
    LieModule.nilpotencyLength L L = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
  rw [isNilpotentOfStep_iff, add_tsub_cancel_right] at hk
  exact (LieModule.nilpotencyLength_eq_succ_iff R L L m).mpr hk.2

/-- A nontrivial nilpotent Lie algebra has a unique nilpotency step `k ≥ 1`. -/
theorem isNilpotentOfStep_nilpotencyLength [Nontrivial L] [LieRing.IsNilpotent L] :
    IsNilpotentOfStep R L (LieModule.nilpotencyLength L L) := by
  have hpos : 0 < LieModule.nilpotencyLength L L := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [LieModule.nilpotencyLength_eq_zero_iff] at h0
    exact false_of_nontrivial_of_subsingleton L
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm]
  refine ⟨Nat.succ_pos m, ?_⟩
  simpa only [Nat.succ_sub_one] using (LieModule.nilpotencyLength_eq_succ_iff R L L m).mp hm

end CentralSeriesBasics

/-! ### 2. Complex Structures, Invariant Subspaces, and Quotients -/

section ComplexHelpers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private lemma comp_self_apply {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) (x : L) :
    J (J x) = -x := by
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ2 x

/-- Pointwise Newlander--Nirenberg expansion for a complex structure `J`. -/
theorem nijenhuis_apply_eq_zero {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (x y : L) :
    ⁅J x, J y⁆ - ⁅x, y⁆ - J (⁅J x, y⁆ + ⁅x, J y⁆) = 0 := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun hJ.2 x) y
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hJ.1, LinearMap.zero_apply,
    LinearMap.zero_apply] at h
  simp only [LieAlgebra.lieBracket_apply] at h
  rw [map_add, ← h]
  abel

private lemma map_bracket_eq_of_nijenhuis {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (x y : L) :
    J ⁅x, y⁆ = ⁅J x, y⁆ + ⁅x, J y⁆ + J ⁅J x, J y⁆ := by
  have hN := nijenhuis_apply_eq_zero hJ x y
  have hJ_N := congrArg J hN
  have hJJ : ∀ z : L, J (J z) = -z := comp_self_apply hJ.1
  simp only [map_zero, map_sub, map_add, hJJ] at hJ_N
  rw [← sub_eq_zero]
  calc
    J ⁅x, y⁆ - (⁅J x, y⁆ + ⁅x, J y⁆ + J ⁅J x, J y⁆)
      = -(J ⁅J x, J y⁆ - J ⁅x, y⁆ - (-⁅J x, y⁆ + -⁅x, J y⁆)) := by abel
    _ = -0 := congrArg Neg.neg hJ_N
    _ = 0 := neg_zero

/-- An invariant submodule `W` under `J` with `J ∘ₗ J = -id` satisfies `W.map J = W`. -/
theorem map_eq_self_of_invtSubmodule {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {W : Submodule ℝ L} (hW : W ∈ Module.End.invtSubmodule J) : W.map J = W := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr hW) fun x hx ↦ ?_
  refine ⟨-J x, W.neg_mem (hW hx), ?_⟩
  rw [map_neg, comp_self_apply hJ2 x, neg_neg]

/-- Restricting an endomorphism `J` (`J ∘ₗ J = -id`) to a `J`-invariant submodule yields a
`TauCeti.AlmostComplexStructure` on that submodule. -/
def almostComplexOfInvtSubmodule {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (W : Submodule ℝ L) (hW : W ∈ Module.End.invtSubmodule J) :
    TauCeti.AlmostComplexStructure W where
  toLinearMap := J.restrict (fun _ hx ↦ hW hx)
  square_neg := by
    ext ⟨x, hx⟩
    exact comp_self_apply hJ2 x

/-- Any `J`-invariant subspace of `(L, J)` has even real `finrank` (automatically `0` if
infinite-dimensional). -/
theorem even_finrank_of_invtSubmodule {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    (W : Submodule ℝ L) (hW : W ∈ Module.End.invtSubmodule J) :
    Even (Module.finrank ℝ W) := by
  let Jw := almostComplexOfInvtSubmodule hJ2 W hW
  let := Jw.complexModule
  have : IsScalarTower ℝ ℂ W := Jw.complexModule_isScalarTower
  have hdim : Module.finrank ℝ W = 2 * Module.finrank ℂ W :=
    TauCeti.finrank_real_eq_two_mul_finrank_complex
  exact ⟨Module.finrank ℂ W, by omega⟩

/-- Any nontrivial finite-dimensional `J`-invariant subspace has real dimension at least `2`. -/
theorem two_le_finrank_of_invtSubmodule {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {W : Submodule ℝ L} (hW : W ∈ Module.End.invtSubmodule J) (hne : W ≠ ⊥)
    [Module.Finite ℝ W] : 2 ≤ Module.finrank ℝ W := by
  have hpos : 0 < Module.finrank ℝ W := by
    rw [Module.finrank_pos_iff]
    exact Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨m, hm⟩ := even_finrank_of_invtSubmodule hJ2 W hW
  omega

/-- Every real vector space with `J ∘ₗ J = -id` has even real `finrank` (automatically `0` if
infinite-dimensional). -/
theorem even_finrank_of_comp_self_eq_neg_id {J : Module.End ℝ L}
    (hJ2 : J ∘ₗ J = -LinearMap.id) : Even (Module.finrank ℝ L) := by
  have hev := even_finrank_of_invtSubmodule hJ2 ⊤ (fun _ _ ↦ trivial)
  simpa only [finrank_top] using hev

/-- Descending an invariant endomorphism `J` on `L` to the quotient Lie algebra `L ⧸ I`. -/
def quotientEnd (J : Module.End ℝ L) (I : LieIdeal ℝ L)
    (hI : I.toSubmodule ∈ Module.End.invtSubmodule J) : Module.End ℝ (L ⧸ I) :=
  I.toSubmodule.mapQ I.toSubmodule J hI

/-- Definitional unfolding of `quotientEnd`. -/
theorem quotientEnd_def (J : Module.End ℝ L) (I : LieIdeal ℝ L)
    (hI : I.toSubmodule ∈ Module.End.invtSubmodule J) :
    quotientEnd J I hI = I.toSubmodule.mapQ I.toSubmodule J hI := by rfl

/-- Evaluation of `quotientEnd` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem quotientEnd_mk (J : Module.End ℝ L) (I : LieIdeal ℝ L)
    (hI : I.toSubmodule ∈ Module.End.invtSubmodule J) (x : L) :
    quotientEnd J I hI (Submodule.Quotient.mk x) = Submodule.Quotient.mk (J x) := by rfl

/-- Evaluation of `quotientEnd` on `I.mkQ x`. -/
theorem quotientEnd_mkQ (J : Module.End ℝ L) (I : LieIdeal ℝ L)
    (hI : I.toSubmodule ∈ Module.End.invtSubmodule J) (x : L) :
    quotientEnd J I hI (I.mkQ x) = I.mkQ (J x) := by rfl

/-- The induced endomorphism `quotientEnd J I hI` on `L ⧸ I` is an integrable complex structure
whenever `J` is. -/
theorem isComplexLieStructure_quotientEnd {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (I : LieIdeal ℝ L)
    (hI : I.toSubmodule ∈ Module.End.invtSubmodule J) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (L ⧸ I)) (quotientEnd J I hI) := by
  have hsq : quotientEnd J I hI ∘ₗ quotientEnd J I hI = -LinearMap.id := by
    ext q
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    simp only [LinearMap.comp_apply, quotientEnd_mkQ, comp_self_apply hJ.1, map_neg,
      LinearMap.neg_apply, LinearMap.id_apply]
  refine ⟨hsq, ?_⟩
  ext u v
  obtain ⟨x, rfl⟩ := I.surjective_mkQ u
  obtain ⟨y, rfl⟩ := I.surjective_mkQ v
  rw [LinearMap.nijenhuisTorsion_of_comp_self_eq_neg_id _ hsq]
  simp only [LieAlgebra.lieBracket_apply, quotientEnd_mkQ, LinearMap.zero_apply]
  have h1 : ⁅I.mkQ (J x), I.mkQ y⁆ = I.mkQ ⁅J x, y⁆ := (I.mkQ.map_lie _ _).symm
  have h2 : ⁅I.mkQ x, I.mkQ (J y)⁆ = I.mkQ ⁅x, J y⁆ := (I.mkQ.map_lie _ _).symm
  have h3 : ⁅I.mkQ (J x), I.mkQ (J y)⁆ = I.mkQ ⁅J x, J y⁆ := (I.mkQ.map_lie _ _).symm
  have h4 : ⁅I.mkQ x, I.mkQ y⁆ = I.mkQ ⁅x, y⁆ := (I.mkQ.map_lie _ _).symm
  rw [h1, h2, h3, h4, quotientEnd_mkQ, quotientEnd_mkQ]
  have hN := congrArg I.mkQ (nijenhuis_apply_eq_zero hJ x y)
  simp only [map_zero, map_sub, map_add] at hN
  rw [← hN]
  abel

end ComplexHelpers

/-! ### 3. $J$-Invariant Ascending and Descending Central Series -/

section JInvariantCentralSeries

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private def jInvAscendingSubmodule (J : Module.End ℝ L) : ℕ → Submodule ℝ L
  | 0 => ⊥
  | j + 1 =>
    let prev := jInvAscendingSubmodule J j
    { carrier := {x | ∀ y : L, ⁅x, y⁆ ∈ prev ∧ ⁅J x, y⁆ ∈ prev}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {a b} ha hb y ↦
        ⟨by rw [add_lie]; exact prev.add_mem (ha y).1 (hb y).1,
         by rw [map_add, add_lie]; exact prev.add_mem (ha y).2 (hb y).2⟩
      smul_mem' := fun c {a} ha y ↦
        ⟨by rw [smul_lie]; exact prev.smul_mem c (ha y).1,
         by rw [map_smul, smul_lie]; exact prev.smul_mem c (ha y).2⟩ }

private lemma jInvAscendingSubmodule_invt_and_ideal {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    jInvAscendingSubmodule J j ∈ Module.End.invtSubmodule J ∧
      ∀ x ∈ jInvAscendingSubmodule J j, ∀ y : L, ⁅y, x⁆ ∈ jInvAscendingSubmodule J j := by
  induction j with
  | zero =>
    refine ⟨fun x hx ↦ ?_, fun x hx y ↦ ?_⟩
    · rw [jInvAscendingSubmodule, Submodule.mem_bot] at hx
      subst hx; simp
    · rw [jInvAscendingSubmodule, Submodule.mem_bot] at hx
      subst hx; simp
  | succ j ih =>
    have hinv_succ : ∀ x ∈ jInvAscendingSubmodule J (j + 1),
        J x ∈ jInvAscendingSubmodule J (j + 1) := fun x hx y ↦
      ⟨(hx y).2, by
        rw [comp_self_apply hJ.1, neg_lie]
        exact (jInvAscendingSubmodule J j).neg_mem (hx y).1⟩
    refine ⟨fun x hx ↦ hinv_succ x hx, fun x hx y z ↦ ?_⟩
    have hid : ∀ u ∈ jInvAscendingSubmodule J (j + 1), ∀ v : L,
        ⁅⁅v, u⁆, z⁆ ∈ jInvAscendingSubmodule J j := fun u hu v ↦ by
      have hjac := leibniz_lie v u z
      have h1 : ⁅v, ⁅u, z⁆⁆ ∈ jInvAscendingSubmodule J j := ih.2 ⁅u, z⁆ (hu z).1 v
      have h2 : ⁅u, ⁅v, z⁆⁆ ∈ jInvAscendingSubmodule J j := (hu ⁅v, z⁆).1
      have hrew : ⁅⁅v, u⁆, z⁆ = ⁅v, ⁅u, z⁆⁆ - ⁅u, ⁅v, z⁆⁆ := eq_sub_of_add_eq hjac.symm
      rw [hrew]
      exact (jInvAscendingSubmodule J j).sub_mem h1 h2
    refine ⟨hid x hx y, ?_⟩
    rw [map_bracket_eq_of_nijenhuis hJ y x, add_lie, add_lie]
    refine (jInvAscendingSubmodule J j).add_mem
      ((jInvAscendingSubmodule J j).add_mem (hid x hx (J y)) (hid (J x) (hinv_succ x hx) y)) ?_
    have hJxy : ⁅J y, J x⁆ ∈ jInvAscendingSubmodule J j := by
      rw [← lie_skew]
      exact (jInvAscendingSubmodule J j).neg_mem (hx (J y)).2
    have hJJxy : J ⁅J y, J x⁆ ∈ jInvAscendingSubmodule J j := ih.1 hJxy
    rw [← lie_skew]
    exact (jInvAscendingSubmodule J j).neg_mem (ih.2 _ hJJxy z)

/-- The *$J$-invariant ascending central series* $\mathfrak{d}^j$ of Lie ideals of `(L, J)`,
with `d^0 = ⊥` and `d^{j+1} = {X ∈ L | ∀ Y, ⁅X, Y⁆ ∈ d^j ∧ ⁅J X, Y⁆ ∈ d^j}`. -/
def jInvAscending {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    LieIdeal ℝ L where
  __ := jInvAscendingSubmodule J j
  lie_mem := fun {x m} hm ↦ (jInvAscendingSubmodule_invt_and_ideal hJ j).2 m hm x

@[simp]
theorem jInvAscending_zero {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    jInvAscending hJ 0 = ⊥ := by rfl

@[simp]
theorem mem_jInvAscending_succ_iff {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) (x : L) :
    x ∈ jInvAscending hJ (j + 1) ↔
      ∀ y : L, ⁅x, y⁆ ∈ jInvAscending hJ j ∧ ⁅J x, y⁆ ∈ jInvAscending hJ j := Iff.rfl

/-- Every term `jInvAscending hJ j` is `J`-invariant. -/
theorem jInvAscending_invt {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    (jInvAscending hJ j).toSubmodule ∈ Module.End.invtSubmodule J :=
  (jInvAscendingSubmodule_invt_and_ideal hJ j).1

/-- Monotonicity of `jInvAscending hJ` in `j`. -/
theorem jInvAscending_mono {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    Monotone (jInvAscending hJ) := by
  have hstep : ∀ m : ℕ, jInvAscending hJ m ≤ jInvAscending hJ (m + 1) := fun m ↦ by
    induction m with
    | zero => exact bot_le
    | succ k hk =>
      intro x hx
      rw [mem_jInvAscending_succ_iff] at hx ⊢
      intro y
      exact ⟨hk (hx y).1, hk (hx y).2⟩
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hstep m)

/-- Every term `jInvAscending hJ j` is contained in `(⊥ : LieIdeal ℝ L).ucs j`. -/
theorem jInvAscending_le_ucs_bot {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    jInvAscending hJ j ≤ (⊥ : LieIdeal ℝ L).ucs j := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro x hx
    rw [mem_ucs_bot_succ_iff]
    exact fun y ↦ ih ((mem_jInvAscending_succ_iff hJ j x).mp hx y).1

/-- A complex structure `J` is *nilpotent of step `j₀`* (`1 ≤ j₀`) if `d^{j₀} = ⊤` and
`d^{j₀ - 1} ≠ ⊤`. -/
def IsNilpotentComplexOfStep {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) : Prop :=
  1 ≤ j₀ ∧ jInvAscending hJ j₀ = ⊤ ∧ jInvAscending hJ (j₀ - 1) ≠ ⊤

/-- Definitional unfolding of `IsNilpotentComplexOfStep`. -/
theorem isNilpotentComplexOfStep_def {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) :
    IsNilpotentComplexOfStep hJ j₀ =
      (1 ≤ j₀ ∧ jInvAscending hJ j₀ = ⊤ ∧ jInvAscending hJ (j₀ - 1) ≠ ⊤) := by rfl

@[simp, grind =]
theorem isNilpotentComplexOfStep_iff {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j₀ : ℕ) :
    IsNilpotentComplexOfStep hJ j₀ ↔
      1 ≤ j₀ ∧ jInvAscending hJ j₀ = ⊤ ∧ jInvAscending hJ (j₀ - 1) ≠ ⊤ := Iff.rfl

/-- A complex structure `J` is *nilpotent* if it is nilpotent of step `j₀` for some `j₀`. -/
def IsNilpotentComplex {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) : Prop :=
  ∃ j₀ : ℕ, IsNilpotentComplexOfStep hJ j₀

/-- Definitional unfolding of `IsNilpotentComplex`. -/
theorem isNilpotentComplex_def {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplex hJ = ∃ j₀ : ℕ, IsNilpotentComplexOfStep hJ j₀ := by rfl

@[simp, grind =]
theorem isNilpotentComplex_iff {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplex hJ ↔ ∃ j₀ : ℕ, IsNilpotentComplexOfStep hJ j₀ := Iff.rfl

private def jInvDescendingAux (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) :
    ℕ → Σ' (I : LieIdeal ℝ L), I.toSubmodule ∈ Module.End.invtSubmodule J
  | 0 => ⟨⊤, fun _ _ ↦ trivial⟩
  | j + 1 =>
    let prev := jInvDescendingAux J hJ2 j
    let B : LieIdeal ℝ L := ⁅prev.1, (⊤ : LieIdeal ℝ L)⁆
    let S : Submodule ℝ L := B.toSubmodule ⊔ B.toSubmodule.map J
    have hSinv : S ∈ Module.End.invtSubmodule J := fun x hx ↦ by
      rw [Submodule.mem_sup] at hx
      rw [Submodule.mem_comap, Submodule.mem_sup]
      rcases hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨-b, B.neg_mem hb, J a, ⟨a, ha, rfl⟩, ?_⟩
      rw [map_add, comp_self_apply hJ2 b, add_comm]
    have hSlie : ∀ {y x : L}, x ∈ S → ⁅y, x⁆ ∈ S := fun {y x} hx ↦ by
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      rw [lie_add]
      refine S.add_mem (Submodule.mem_sup_left (B.lie_mem ha)) (Submodule.mem_sup_left ?_)
      have hb_prev : b ∈ prev.1 := LieSubmodule.lie_le_left prev.1 (⊤ : LieIdeal ℝ L) hb
      have hJb_prev : J b ∈ prev.1 := prev.2 hb_prev
      rw [← lie_skew]
      exact B.neg_mem (LieSubmodule.lie_mem_lie hJb_prev (LieSubmodule.mem_top y))
    ⟨{ __ := S, lie_mem := hSlie }, hSinv⟩

/-- The *$J$-invariant descending central series* $\mathfrak{d}_j$ of Lie ideals, with
`d_0 = ⊤` and `d_{j+1} = [d_j, ⊤] + J[d_j, ⊤]`. -/
def jInvDescending (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) : LieIdeal ℝ L :=
  (jInvDescendingAux J hJ2 j).1

@[simp]
theorem jInvDescending_zero (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) :
    jInvDescending J hJ2 0 = ⊤ := by rfl

/-- Unfolding of `jInvDescending` at `j + 1` on underlying submodules:
`d_{j+1} = [d_j, ⊤] + J [d_j, ⊤]`. -/
theorem jInvDescending_succ_toSubmodule (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id)
    (j : ℕ) :
    (jInvDescending J hJ2 (j + 1)).toSubmodule =
      (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
        (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J := by rfl

/-- Every term `jInvDescending J hJ2 j` is `J`-invariant. -/
theorem jInvDescending_invt (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) :
    (jInvDescending J hJ2 j).toSubmodule ∈ Module.End.invtSubmodule J :=
  (jInvDescendingAux J hJ2 j).2

/-- Antitonicity of `jInvDescending`: `d_{j+1} ≤ d_j`, and in general `i ≤ j → d_j ≤ d_i`. -/
theorem jInvDescending_antitone (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) :
    Antitone (jInvDescending J hJ2) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    intro x hx
    change x ∈ (jInvDescending J hJ2 (m + 1)).toSubmodule at hx
    rw [jInvDescending_succ_toSubmodule] at hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    have hle : ⁅jInvDescending J hJ2 m, (⊤ : LieIdeal ℝ L)⁆ ≤ jInvDescending J hJ2 m :=
      LieSubmodule.lie_le_left _ _
    exact (jInvDescending J hJ2 m).add_mem (hle hu) (jInvDescending_invt J hJ2 m (hle hv))

/-- Each term `d^{j+1} / d^j` equals `Z(L / d^j) ∩ J_q Z(L / d^j)`. -/
theorem map_mkQ_jInvAscending_succ_eq_center_inf_map {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) (j : ℕ) :
    (LieIdeal.map (jInvAscending hJ j).mkQ (jInvAscending hJ (j + 1))).toSubmodule =
      (LieAlgebra.center ℝ (L ⧸ jInvAscending hJ j)).toSubmodule ⊓
        (LieAlgebra.center ℝ (L ⧸ jInvAscending hJ j)).toSubmodule.map
          (quotientEnd J (jInvAscending hJ j) (jInvAscending_invt hJ j)) := by
  set I := jInvAscending hJ j
  set Jq := quotientEnd J I (jInvAscending_invt hJ j)
  have hJq2 : Jq ∘ₗ Jq = -LinearMap.id := (isComplexLieStructure_quotientEnd hJ I _).1
  rw [LieIdeal.coe_map_of_surjective I.surjective_mkQ]
  ext q
  obtain ⟨x, rfl⟩ := I.surjective_mkQ q
  simp only [Submodule.mem_map, Submodule.mem_inf, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule, LieHom.coe_toLinearMap]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨fun z ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := I.surjective_mkQ z
      rw [← hyx, ← LieHom.map_lie, LieIdeal.mkQ_eq_zero, ← lie_skew]
      exact I.neg_mem ((mem_jInvAscending_succ_iff hJ j y).mp hy w).1
    · refine ⟨-Jq (I.mkQ x), fun z ↦ ?_, ?_⟩
      · obtain ⟨w, rfl⟩ := I.surjective_mkQ z
        rw [← hyx, quotientEnd_mkQ, lie_neg, ← LieHom.map_lie, neg_eq_zero,
          LieIdeal.mkQ_eq_zero, ← lie_skew]
        exact I.neg_mem ((mem_jInvAscending_succ_iff hJ j y).mp hy w).2
      · rw [map_neg, comp_self_apply hJq2, neg_neg]
  · rintro ⟨hx, u, hu, hux⟩
    refine ⟨x, (mem_jInvAscending_succ_iff hJ j x).mpr fun y ↦ ⟨?_, ?_⟩, rfl⟩
    · rw [← lie_skew, neg_mem_iff, ← LieIdeal.mkQ_eq_zero (I := I), LieHom.map_lie]
      exact hx (I.mkQ y)
    · have hJx_mem : I.mkQ (J x) ∈ LieAlgebra.center ℝ (L ⧸ I) := by
        rw [← quotientEnd_mkQ J I (jInvAscending_invt hJ j) x, ← hux,
          LieModule.mem_maxTrivSubmodule]
        intro z
        obtain ⟨w, rfl⟩ := I.surjective_mkQ z
        have hJu : Jq (Jq u) = -u := comp_self_apply hJq2 u
        rw [hJu, lie_neg, hu (I.mkQ w), neg_zero]
      rw [← lie_skew, neg_mem_iff, ← LieIdeal.mkQ_eq_zero (I := I), LieHom.map_lie]
      exact (LieModule.mem_maxTrivSubmodule ℝ (L ⧸ I) (L ⧸ I) _).mp hJx_mem (I.mkQ y)

/-- In particular, `d^1 = z ∩ J z` as submodules of `L`. -/
theorem jInvAscending_one_eq_center_inf_map {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (jInvAscending hJ 1).toSubmodule =
      (LieAlgebra.center ℝ L).toSubmodule ⊓ (LieAlgebra.center ℝ L).toSubmodule.map J := by
  ext x
  rw [LieSubmodule.mem_toSubmodule, mem_jInvAscending_succ_iff, jInvAscending_zero,
    Submodule.mem_inf, LieSubmodule.mem_toSubmodule, Submodule.mem_map]
  simp only [LieSubmodule.mem_bot, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    refine ⟨fun y ↦ by rw [← lie_skew, (hx y).1, neg_zero], ⟨-J x, ?_, by
      rw [map_neg, comp_self_apply hJ.1, neg_neg]⟩⟩
    intro y
    rw [lie_neg, lie_skew, (hx y).2]
  · rintro ⟨hx, y, hy, hyx⟩ z
    refine ⟨by rw [← lie_skew, hx z, neg_zero], ?_⟩
    rw [← hyx, comp_self_apply hJ.1 y, neg_lie, neg_eq_zero, ← lie_skew, hy z, neg_zero]

/-- `d^1` is the largest `J`-invariant subspace contained in the center `z`. -/
theorem le_jInvAscending_one_of_invt_le_center {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {W : Submodule ℝ L} (hWz : W ≤ (LieAlgebra.center ℝ L).toSubmodule)
    (hWJ : W ∈ Module.End.invtSubmodule J) : W ≤ (jInvAscending hJ 1).toSubmodule := by
  rw [jInvAscending_one_eq_center_inf_map hJ]
  refine le_inf hWz ?_
  calc
    W = W.map J := (map_eq_self_of_invtSubmodule hJ.1 hWJ).symm
    _ ≤ (LieAlgebra.center ℝ L).toSubmodule.map J := Submodule.map_mono hWz

/-- If `J` is nilpotent, then `d^1 ≠ ⊥`. -/
theorem jInvAscending_one_ne_bot_of_isNilpotentComplex {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hnil : IsNilpotentComplex hJ) : jInvAscending hJ 1 ≠ ⊥ := by
  obtain ⟨j₀, hj₀, htop, hne⟩ := hnil
  intro hbot
  have hall : ∀ j : ℕ, jInvAscending hJ j = ⊥ := fun j ↦ by
    induction j with
    | zero => exact jInvAscending_zero hJ
    | succ j ih =>
      ext x
      rw [mem_jInvAscending_succ_iff, LieSubmodule.mem_bot]
      have hx : x ∈ jInvAscending hJ 1 ↔ x = 0 := by rw [hbot, LieSubmodule.mem_bot]
      rw [← hx, mem_jInvAscending_succ_iff, jInvAscending_zero]
      simp [ih]
  have h01 : ⊥ = (⊤ : LieIdeal ℝ L) := (hall j₀).symm.trans htop
  exact hne (by rw [hall (j₀ - 1), h01])

/-- If `J` is nilpotent of step `j₀`, then `d^j` is strictly increasing for `j < j₀`. -/
theorem jInvAscending_strictMono_of_lt {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) {j : ℕ} (hj : j < j₀) :
    jInvAscending hJ j < jInvAscending hJ (j + 1) := by
  refine lt_of_le_of_ne (jInvAscending_mono hJ (Nat.le_succ j)) ?_
  intro heq
  have hconst : ∀ m : ℕ, jInvAscending hJ (j + m) = jInvAscending hJ j := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      ext x
      rw [← Nat.add_assoc, mem_jInvAscending_succ_iff, ih, ← mem_jInvAscending_succ_iff, ← heq]
  have hsub : jInvAscending hJ j = ⊤ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj.le
    rw [← hconst m, ← hm, hj₀.2.1]
  have hpred : jInvAscending hJ (j₀ - 1) = ⊤ :=
    top_unique (hsub ▸ jInvAscending_mono hJ (Nat.le_pred_of_lt hj))
  exact hj₀.2.2 hpred

/-- A Lie algebra admitting a nilpotent complex structure is nilpotent. -/
theorem isNilpotent_of_isNilpotentComplex {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hnil : IsNilpotentComplex hJ) : LieRing.IsNilpotent L := by
  obtain ⟨j₀, -, htop, -⟩ := hnil
  change LieModule.IsNilpotent L L
  rw [LieModule.isNilpotent_iff_exists_ucs_eq_top ℝ]
  exact ⟨j₀, top_unique (htop ▸ jInvAscending_le_ucs_bot hJ j₀)⟩

/-- If `L` is nilpotent of step `k` and `J` is nilpotent of step `j₀`, then `k ≤ j₀`. -/
theorem step_le_complexStep {k j₀ : ℕ} (hk : IsNilpotentOfStep ℝ L k)
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) : k ≤ j₀ := by
  have hucs : (⊥ : LieIdeal ℝ L).ucs j₀ = ⊤ :=
    top_unique (hj₀.2.1 ▸ jInvAscending_le_ucs_bot hJ j₀)
  have hlcs : lowerCentralSeries ℝ L L j₀ = ⊥ :=
    eq_bot_iff.mpr (((⊥ : LieIdeal ℝ L).ucs_eq_top_iff j₀).mp hucs)
  by_contra hlt
  have hjm : j₀ ≤ k - 1 := by omega
  have hbot : lowerCentralSeries ℝ L L (k - 1) = ⊥ :=
    eq_bot_iff.mpr ((antitone_lowerCentralSeries ℝ L L hjm).trans hlcs.le)
  exact hk.2.2 hbot

/-- If `L` is finite-dimensional and `J` is nilpotent of step `j₀`, then
`2 * j₀ ≤ Module.finrank ℝ L`. -/
theorem two_mul_complexStep_le_finrank [FiniteDimensional ℝ L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) : 2 * j₀ ≤ Module.finrank ℝ L := by
  let J_acs : TauCeti.AlmostComplexStructure L := ⟨J, hJ.1⟩
  let := J_acs.complexModule
  have : IsScalarTower ℝ ℂ L := J_acs.complexModule_isScalarTower
  let CSub : ℕ → Submodule ℂ L := fun j ↦
    { carrier := (jInvAscending hJ j).toSubmodule
      zero_mem' := (jInvAscending hJ j).zero_mem
      add_mem' := (jInvAscending hJ j).add_mem
      smul_mem' := fun z x hx ↦ by
        change z • x ∈ (jInvAscending hJ j).toSubmodule
        rw [J_acs.complexModule_smul_def z x]
        exact (jInvAscending hJ j).add_mem
          ((jInvAscending hJ j).smul_mem z.re hx)
          ((jInvAscending hJ j).smul_mem z.im (jInvAscending_invt hJ j hx)) }
  have hle : ∀ j ≤ j₀, j ≤ Module.finrank ℂ (CSub j) := fun j hj ↦ by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt_sub : CSub j < CSub (j + 1) := by
        have hlt_real := jInvAscending_strictMono_of_lt hJ hj₀ (by omega : j < j₀)
        refine lt_of_le_of_ne (fun x hx ↦ (le_of_lt hlt_real) hx) fun heq ↦ ?_
        apply ne_of_lt hlt_real
        ext x
        change x ∈ CSub j ↔ x ∈ CSub (j + 1)
        rw [heq]
      have hlt_fin : Module.finrank ℂ (CSub j) < Module.finrank ℂ (CSub (j + 1)) := by
        have : FiniteDimensional ℂ L := Module.Finite.of_restrictScalars_finite ℝ ℂ L
        exact Submodule.finrank_lt_finrank_of_lt hlt_sub
      have := ih (Nat.le_of_succ_le hj)
      omega
  have htop : Module.finrank ℂ (CSub j₀) = Module.finrank ℂ L := by
    have heq_top : CSub j₀ = ⊤ :=
      SetLike.coe_injective (by
        change ((jInvAscending hJ j₀).toSubmodule : Set L) = Set.univ
        rw [hj₀.2.1, LieSubmodule.top_toSubmodule, Submodule.top_coe])
    rw [heq_top, finrank_top]
  have hC : j₀ ≤ Module.finrank ℂ L := htop ▸ hle j₀ le_rfl
  have hdim : Module.finrank ℝ L = 2 * Module.finrank ℂ L :=
    TauCeti.finrank_real_eq_two_mul_finrank_complex
  omega

/-- Every lower central series term `c_j` is contained in `d_j`. -/
theorem lowerCentralSeries_le_jInvDescending (J : Module.End ℝ L)
    (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) :
    lowerCentralSeries ℝ L L j ≤ jInvDescending J hJ2 j := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro x hx
    rw [lowerCentralSeries_succ] at hx
    have hbr : x ∈ ⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆ := by
      have h1 : ⁅(⊤ : LieIdeal ℝ L), lowerCentralSeries ℝ L L j⁆ =
          ⁅lowerCentralSeries ℝ L L j, (⊤ : LieIdeal ℝ L)⁆ := LieSubmodule.lie_comm _ _
      rw [h1] at hx
      exact LieSubmodule.mono_lie_left (⊤ : LieIdeal ℝ L) ih hx
    change x ∈ (jInvDescending J hJ2 (j + 1)).toSubmodule
    rw [jInvDescending_succ_toSubmodule]
    exact Submodule.mem_sup_left hbr

/-- `c_j + J c_j` is contained in `d_j` for all `j : ℕ`. -/
theorem lowerCentralSeries_sup_map_le_jInvDescending (J : Module.End ℝ L)
    (hJ2 : J ∘ₗ J = -LinearMap.id) (j : ℕ) :
    (lowerCentralSeries ℝ L L j).toSubmodule ⊔
        (lowerCentralSeries ℝ L L j).toSubmodule.map J ≤
      (jInvDescending J hJ2 j).toSubmodule := by
  refine sup_le (lowerCentralSeries_le_jInvDescending J hJ2 j) ?_
  calc
    (lowerCentralSeries ℝ L L j).toSubmodule.map J
      ≤ (jInvDescending J hJ2 j).toSubmodule.map J :=
        Submodule.map_mono (lowerCentralSeries_le_jInvDescending J hJ2 j)
    _ = (jInvDescending J hJ2 j).toSubmodule :=
        map_eq_self_of_invtSubmodule hJ2 (jInvDescending_invt J hJ2 j)

/-- `J` preserves every term `c^j` of the ascending central series iff `d^j = c^j` for all
`j : ℕ`. -/
theorem invt_ucs_iff_jInvAscending_eq_ucs {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    (∀ j : ℕ, ((⊥ : LieIdeal ℝ L).ucs j).toSubmodule ∈ Module.End.invtSubmodule J) ↔
      ∀ j : ℕ, jInvAscending hJ j = (⊥ : LieIdeal ℝ L).ucs j := by
  constructor
  · intro hinv j
    induction j with
    | zero => simp
    | succ j ih =>
      refine le_antisymm (jInvAscending_le_ucs_bot hJ (j + 1)) fun x hx ↦ ?_
      rw [mem_jInvAscending_succ_iff]
      intro y
      rw [ih]
      exact ⟨(mem_ucs_bot_succ_iff j x).mp hx y,
        (mem_ucs_bot_succ_iff j (J x)).mp ((hinv (j + 1)) hx) y⟩
  · intro heq j
    rw [← heq j]
    exact jInvAscending_invt hJ j

/-- `J` preserves every term `c_j` of the descending central series iff `d_j = c_j` for all
`j : ℕ`. -/
theorem invt_lcs_iff_jInvDescending_eq_lcs (J : Module.End ℝ L) (hJ2 : J ∘ₗ J = -LinearMap.id) :
    (∀ j : ℕ, (lowerCentralSeries ℝ L L j).toSubmodule ∈ Module.End.invtSubmodule J) ↔
      ∀ j : ℕ, jInvDescending J hJ2 j = lowerCentralSeries ℝ L L j := by
  constructor
  · intro hinv j
    refine le_antisymm ?_ (lowerCentralSeries_le_jInvDescending J hJ2 j)
    induction j with
    | zero => simp
    | succ j ih =>
      intro x hx
      change x ∈ (jInvDescending J hJ2 (j + 1)).toSubmodule at hx
      rw [jInvDescending_succ_toSubmodule] at hx
      have hbr_le : ⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆ ≤
          lowerCentralSeries ℝ L L (j + 1) := by
        rw [lowerCentralSeries_succ, LieSubmodule.lie_comm (⊤ : LieIdeal ℝ L)]
        exact LieSubmodule.mono_lie_left (⊤ : LieIdeal ℝ L) ih
      have hsup : (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
          (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J ≤
          (lowerCentralSeries ℝ L L (j + 1)).toSubmodule := by
        refine sup_le hbr_le ?_
        calc
          (⁅jInvDescending J hJ2 j, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J
            ≤ (lowerCentralSeries ℝ L L (j + 1)).toSubmodule.map J := Submodule.map_mono hbr_le
          _ = (lowerCentralSeries ℝ L L (j + 1)).toSubmodule :=
            map_eq_self_of_invtSubmodule hJ2 (hinv (j + 1))
      exact hsup hx
  · intro heq j
    rw [← heq j]
    exact jInvDescending_invt J hJ2 j

/-- If `J` is nilpotent of step `j₀`, then `L ⧸ d^{j₀ - 1}` is abelian. -/
theorem isLieAbelian_quot_jInvAscending_of_step {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) :
    IsLieAbelian (L ⧸ jInvAscending hJ (j₀ - 1)) := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ u
  obtain ⟨y, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ v
  rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  have hx : x ∈ jInvAscending hJ j₀ := hj₀.2.1 ▸ LieSubmodule.mem_top x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj₀.1
  rw [Nat.add_sub_cancel]
  exact ((mem_jInvAscending_succ_iff hJ m x).mp hx y).1

/-- Conversely, for a nontrivial Lie algebra `L`, if `L ⧸ d^{j₀ - 1}` is abelian (`1 ≤ j₀`), then
`J` is nilpotent of step at most `j₀`. -/
theorem isNilpotentComplex_le_of_isLieAbelian_quot [Nontrivial L] {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hab : IsLieAbelian (L ⧸ jInvAscending hJ (j₀ - 1))) :
    ∃ m ≤ j₀, IsNilpotentComplexOfStep hJ m := by
  classical
  have htop : jInvAscending hJ j₀ = ⊤ := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj₀
    rw [Nat.add_sub_cancel] at hab
    rw [eq_top_iff]
    intro x _
    rw [mem_jInvAscending_succ_iff]
    intro y
    refine ⟨?_, ?_⟩
    · rw [← LieIdeal.mkQ_eq_zero (I := jInvAscending hJ p), LieHom.map_lie]
      exact hab.trivial _ _
    · rw [← LieIdeal.mkQ_eq_zero (I := jInvAscending hJ p), LieHom.map_lie]
      exact hab.trivial _ _
  have hex : ∃ m : ℕ, jInvAscending hJ m = ⊤ := ⟨j₀, htop⟩
  let m := Nat.find hex
  have hm_top : jInvAscending hJ m = ⊤ := Nat.find_spec hex
  have hm_le : m ≤ j₀ := Nat.find_min' hex htop
  have hm_ne_zero : m ≠ 0 := by
    intro h0
    rw [h0, jInvAscending_zero] at hm_top
    exact bot_ne_top hm_top
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne_zero
  have hm_pred : jInvAscending hJ (m - 1) ≠ ⊤ :=
    Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
  exact ⟨m, hm_le, hm_pos, hm_top, hm_pred⟩

/-- If `J` is nilpotent of step `j₀`, then `d_j ≤ d^{j₀ - j}` for all `j : ℕ`. -/
theorem jInvDescending_le_jInvAscending {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) (j : ℕ) :
    jInvDescending J hJ.1 j ≤ jInvAscending hJ (j₀ - j) := by
  have hmain : ∀ s ≤ j₀, jInvDescending J hJ.1 s ≤ jInvAscending hJ (j₀ - s) := fun s hs ↦ by
    induction s with
    | zero =>
      rw [jInvDescending_zero, Nat.sub_zero, hj₀.2.1]
    | succ s ih =>
      have hs_le : s ≤ j₀ := Nat.le_of_succ_le hs
      have ih_s := ih hs_le
      have hsucc : j₀ - s = (j₀ - (s + 1)) + 1 := by omega
      have hbr : ⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆ ≤
          jInvAscending hJ (j₀ - (s + 1)) := by
        intro x hx
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ↦ add_mem)
          (fun c _ _ ↦ Submodule.smul_mem _ c) hx
        rintro _ ⟨u, hu, y, -, rfl⟩
        have hu' : u ∈ jInvAscending hJ ((j₀ - (s + 1)) + 1) := hsucc ▸ ih_s hu
        exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).1
      intro x hx
      change x ∈ (jInvDescending J hJ.1 (s + 1)).toSubmodule at hx
      rw [jInvDescending_succ_toSubmodule] at hx
      have hsup : (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
          (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J ≤
          (jInvAscending hJ (j₀ - (s + 1))).toSubmodule := by
        refine sup_le hbr ?_
        calc
          (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J
            ≤ (jInvAscending hJ (j₀ - (s + 1))).toSubmodule.map J := Submodule.map_mono hbr
          _ = (jInvAscending hJ (j₀ - (s + 1))).toSubmodule :=
            map_eq_self_of_invtSubmodule hJ.1 (jInvAscending_invt hJ _)
      exact hsup hx
  by_cases hj : j ≤ j₀
  · exact hmain j hj
  · have hj0_le : j₀ ≤ j := Nat.le_of_not_ge hj
    have hd_bot : jInvDescending J hJ.1 j₀ = ⊥ := by
      have := hmain j₀ le_rfl
      rw [Nat.sub_self, jInvAscending_zero] at this
      exact eq_bot_iff.mpr this
    have hj_bot : jInvDescending J hJ.1 j = ⊥ :=
      eq_bot_iff.mpr ((jInvDescending_antitone J hJ.1 hj0_le).trans hd_bot.le)
    rw [hj_bot]
    exact bot_le

/-- Conversely, for a nontrivial Lie algebra `L`, if `d_j ≤ d^{j₀ - j}` for all `j` (`1 ≤ j₀`),
then `J` is nilpotent of step at most `j₀`. -/
theorem isNilpotentComplex_le_of_jInvDescending_le_jInvAscending [Nontrivial L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀)
    (hle : ∀ j : ℕ, jInvDescending J hJ.1 j ≤ jInvAscending hJ (j₀ - j)) :
    ∃ m ≤ j₀, IsNilpotentComplexOfStep hJ m := by
  refine isNilpotentComplex_le_of_isLieAbelian_quot hJ hj₀ ⟨fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ u
  obtain ⟨y, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ v
  rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  have hbr : ⁅x, y⁆ ∈ lowerCentralSeries ℝ L L 1 := by
    rw [lowerCentralSeries_one_eq_top_lie_top]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  exact hle 1 (lowerCentralSeries_le_jInvDescending J hJ.1 1 hbr)

/-- Under `IsNilpotentComplexOfStep hJ j₀`, `d_{j₀ - 1} ≤ d^1`. -/
theorem jInvDescending_pred_le_jInvAscending_one {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) :
    jInvDescending J hJ.1 (j₀ - 1) ≤ jInvAscending hJ 1 := by
  have h := jInvDescending_le_jInvAscending hJ hj₀ (j₀ - 1)
  rwa [Nat.sub_sub_self hj₀.1] at h

/-- Under `IsNilpotentComplexOfStep hJ j₀`, the ideal `d_{j₀ - 1}` is abelian. -/
theorem isLieAbelian_jInvDescending_pred {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ}
    (hj₀ : IsNilpotentComplexOfStep hJ j₀) :
    IsLieAbelian (jInvDescending J hJ.1 (j₀ - 1)) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hx1 : (x : L) ∈ jInvAscending hJ 1 :=
    jInvDescending_pred_le_jInvAscending_one hJ hj₀ x.2
  have hxz : (x : L) ∈ (⊥ : LieIdeal ℝ L).ucs 1 := jInvAscending_le_ucs_bot hJ 1 hx1
  rw [ucs_bot_one_eq_center, LieModule.mem_maxTrivSubmodule] at hxz
  change ⁅(x : L), (y : L)⁆ = 0
  rw [← lie_skew, hxz y, neg_zero]

/-- For any `1 ≤ j₀`, `L ⧸ d^{j₀ - 1}` is abelian iff `d_j ≤ d^{j₀ - j}` for all `j : ℕ`. -/
theorem isLieAbelian_quot_iff_forall_jInvDescending_le {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) {j₀ : ℕ} (hj₀ : 1 ≤ j₀) :
    IsLieAbelian (L ⧸ jInvAscending hJ (j₀ - 1)) ↔
      ∀ j : ℕ, jInvDescending J hJ.1 j ≤ jInvAscending hJ (j₀ - j) := by
  constructor
  · intro hab
    have htop : jInvAscending hJ j₀ = ⊤ := by
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hj₀
      rw [Nat.add_sub_cancel] at hab
      rw [eq_top_iff]
      intro x _
      rw [mem_jInvAscending_succ_iff]
      intro y
      refine ⟨?_, ?_⟩
      · rw [← LieIdeal.mkQ_eq_zero (I := jInvAscending hJ p), LieHom.map_lie]
        exact hab.trivial _ _
      · rw [← LieIdeal.mkQ_eq_zero (I := jInvAscending hJ p), LieHom.map_lie]
        exact hab.trivial _ _
    have hmain : ∀ s ≤ j₀, jInvDescending J hJ.1 s ≤ jInvAscending hJ (j₀ - s) := fun s hs ↦ by
      induction s with
      | zero => rw [jInvDescending_zero, Nat.sub_zero, htop]
      | succ s ih =>
        have ih_s := ih (Nat.le_of_succ_le hs)
        have hsucc : j₀ - s = (j₀ - (s + 1)) + 1 := by omega
        have hbr : ⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆ ≤
            jInvAscending hJ (j₀ - (s + 1)) := by
          intro x hx
          rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ↦ add_mem)
            (fun c _ _ ↦ Submodule.smul_mem _ c) hx
          rintro _ ⟨u, hu, y, -, rfl⟩
          have hu' : u ∈ jInvAscending hJ ((j₀ - (s + 1)) + 1) := hsucc ▸ ih_s hu
          exact ((mem_jInvAscending_succ_iff hJ _ u).mp hu' y).1
        intro x hx
        change x ∈ (jInvDescending J hJ.1 (s + 1)).toSubmodule at hx
        rw [jInvDescending_succ_toSubmodule] at hx
        have hsup : (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule ⊔
            (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J ≤
            (jInvAscending hJ (j₀ - (s + 1))).toSubmodule := by
          refine sup_le hbr ?_
          calc
            (⁅jInvDescending J hJ.1 s, (⊤ : LieIdeal ℝ L)⁆).toSubmodule.map J
              ≤ (jInvAscending hJ (j₀ - (s + 1))).toSubmodule.map J := Submodule.map_mono hbr
            _ = (jInvAscending hJ (j₀ - (s + 1))).toSubmodule :=
              map_eq_self_of_invtSubmodule hJ.1 (jInvAscending_invt hJ _)
        exact hsup hx
    intro j
    by_cases hj : j ≤ j₀
    · exact hmain j hj
    · have hj0_le : j₀ ≤ j := Nat.le_of_not_ge hj
      have hd_bot : jInvDescending J hJ.1 j₀ = ⊥ := by
        have := hmain j₀ le_rfl
        rw [Nat.sub_self, jInvAscending_zero] at this
        exact eq_bot_iff.mpr this
      rw [eq_bot_iff.mpr ((jInvDescending_antitone J hJ.1 hj0_le).trans hd_bot.le)]
      exact bot_le
  · intro hle
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ u
    obtain ⟨y, rfl⟩ := (jInvAscending hJ (j₀ - 1)).surjective_mkQ v
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    have hbr : ⁅x, y⁆ ∈ lowerCentralSeries ℝ L L 1 := by
      rw [lowerCentralSeries_one_eq_top_lie_top]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    exact hle 1 (lowerCentralSeries_le_jInvDescending J hJ.1 1 hbr)

/-- On a step-`k` nilpotent Lie algebra, `J` is nilpotent of step `k` iff `d_j ≤ d^{k - j}` for
all `j : ℕ`. -/
theorem isNilpotentComplexOfStep_iff_jInvDescending_le_of_isNilpotentOfStep {k : ℕ}
    (hk : IsNilpotentOfStep ℝ L k) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ k ↔
      ∀ j : ℕ, jInvDescending J hJ.1 j ≤ jInvAscending hJ (k - j) := by
  have := nontrivial_of_isNilpotentOfStep hk
  constructor
  · exact fun hkJ ↦ jInvDescending_le_jInvAscending hJ hkJ
  · intro hle
    obtain ⟨m, hm_le, hm⟩ :=
      isNilpotentComplex_le_of_jInvDescending_le_jInvAscending hJ hk.1 hle
    have hk_le : k ≤ m := step_le_complexStep hk hJ hm
    have heq : m = k := le_antisymm hm_le hk_le
    rwa [← heq]

/-- On a step-`k` nilpotent Lie algebra, `J` is nilpotent of step `k` iff `L ⧸ d^{k - 1}` is
abelian. -/
theorem isNilpotentComplexOfStep_iff_isLieAbelian_quot_of_isNilpotentOfStep {k : ℕ}
    (hk : IsNilpotentOfStep ℝ L k) {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J) :
    IsNilpotentComplexOfStep hJ k ↔ IsLieAbelian (L ⧸ jInvAscending hJ (k - 1)) := by
  rw [isNilpotentComplexOfStep_iff_jInvDescending_le_of_isNilpotentOfStep hk hJ,
    ← isLieAbelian_quot_iff_forall_jInvDescending_le hJ hk.1]

end JInvariantCentralSeries

end Papers.arxiv_2202_02111
