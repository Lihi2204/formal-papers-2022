module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Towers, "Zinbiel algebras are
   nilpotent", arXiv:2202.12026, https://arxiv.org/abs/2202.12026, DOI:
   https://doi.org/10.1142/s0219498823501669. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12026.MinimalIdeals

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Nilpotency, Maximal Subalgebras, and the Frattini Ideal of Zinbiel Algebras

Lean 4 formalization of Section 1 (Frattini subalgebra and Frattini ideal definitions) and
Section 2 (Theorem 2.4, Corollary 2.5, and Corollary 2.6) of David A. Towers, *Zinbiel algebras
are nilpotent* (`main.tex`, `arXiv:2202.12026v1`).

## Main declarations

- **Nilpotency of finite-dimensional Zinbiel algebras** (`Papers.arxiv_2202_12026`):
  - `leftPower_finrank_eq_bot`, `leftPowerSeries_finrank_succ_eq_bot`,
    `isNilpotent_of_finiteDimensional`, `exists_leftPowerSeries_eq_bot_of_finiteDimensional`,
    `exists_magmaWord_eval_eq_zero_of_finiteDimensional`.
- **Frattini subalgebra, Frattini ideal, and universal square upper bound**
  (`Papers.arxiv_2202_12026`):
  - `frattiniSubalgebra`, `frattiniSubalgebra_def`, `mem_frattiniSubalgebra_iff`,
    `frattiniSubalgebra_le_of_isCoatom`, `frattiniSubalgebra_toSubmodule`.
  - `frattiniIdeal`, `frattiniIdeal_def`, `frattiniIdeal_toSubmodule_le`, `le_frattiniIdeal_iff`,
    `frattiniIdeal_eq_of_isTwoSidedIdeal_frattiniSubalgebra`.
  - `nonUnitalSubalgebraOfSquareLe`, `isCoatom_nonUnitalSubalgebraOfSquareLe`,
    `frattiniSubalgebra_toSubmodule_le_squareSubmodule`.
- **Maximal subalgebras of Zinbiel algebras are two-sided ideals** (`Papers.arxiv_2202_12026`):
  - `isTwoSidedIdeal_of_isCoatom_of_isNilpotent`, `maximalSubalgebraToIdealOfIsNilpotent`,
    `isTwoSidedIdeal_of_isCoatom`, `maximalSubalgebraToIdeal`.
- **Coincidence of the Frattini subalgebra, Frattini ideal, and `Z²`**
  (`Papers.arxiv_2202_12026`):
  - `squareSubmodule_le_toSubmodule_of_isCoatom_of_isNilpotent`,
    `frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent`,
    `frattiniIdeal_eq_squareSubmodule_of_isNilpotent`,
    `frattiniSubalgebra_toSubmodule_eq_squareSubmodule`,
    `frattiniIdeal_toSubmodule_eq_squareSubmodule`,
    `frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule`,
    `frattiniSubalgebra_eq_frattiniIdeal_and_eq_leftPowerSeries_two`.
- **Intended-domain and positive-characteristic witnesses on `TruncatedDividedPowerZinbiel F 3`**:
  - `truncatedDividedPower_three_frattini_witness`,
    `truncatedDividedPower_three_zmod_two_frattini_witness`,
    `truncatedDividedPower_three_zmod_three_frattini_witness`.

## Source correspondence

- `main.tex` (`arXiv:2202.12026v1`):
  - **Section 1 (`line 47`)**:
    - Frattini subalgebra $F(Z)$ and Frattini ideal $\phi(Z)$:
      `Papers.arxiv_2202_12026.frattiniSubalgebra`,
      `Papers.arxiv_2202_12026.frattiniIdeal`,
      `Papers.arxiv_2202_12026.le_frattiniIdeal_iff`.
  - **Section 2 (`lines 82–96`)**:
    - Theorem 2.4 (`lines 82–85`):
      `Papers.arxiv_2202_12026.isNilpotent_of_finiteDimensional`,
      `Papers.arxiv_2202_12026.leftPower_finrank_eq_bot`,
      `Papers.arxiv_2202_12026.leftPowerSeries_finrank_succ_eq_bot`,
      `Papers.arxiv_2202_12026.exists_leftPowerSeries_eq_bot_of_finiteDimensional`,
      `Papers.arxiv_2202_12026.exists_magmaWord_eval_eq_zero_of_finiteDimensional`.
    - Corollary 2.5 (, `lines 87–90`):
      `Papers.arxiv_2202_12026.isTwoSidedIdeal_of_isCoatom`,
      `Papers.arxiv_2202_12026.maximalSubalgebraToIdeal`.
    - Corollary 2.6 (`lines 92–95`):
      `Papers.arxiv_2202_12026.frattiniSubalgebra_toSubmodule_eq_squareSubmodule`,
      `Papers.arxiv_2202_12026.frattiniIdeal_toSubmodule_eq_squareSubmodule`,
      `Papers.arxiv_2202_12026.frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule`,
      `Papers.arxiv_2202_12026.frattiniSubalgebra_eq_frattiniIdeal_and_eq_leftPowerSeries_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12026

open Zinbiel

/-! ### 1. Nilpotency of finite-dimensional Zinbiel algebras -/

section NilpotencyOfFiniteDimensional

private lemma leftPower_finrank_eq_bot_aux :
    ∀ (n : ℕ) {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z]
      [IsScalarTower F Z Z] [SMulCommClass F Z Z] [FiniteDimensional F Z],
      Module.finrank F Z = n → leftPower F Z n = ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F Z _ _ _ _ _ _ hfin
    rcases n with _ | n
    · have hsub : Subsingleton Z := Module.finrank_zero_iff.mp hfin
      exact Subsingleton.elim _ _
    · have hnt : Nontrivial Z := Module.finrank_pos_iff.mp (by rw [hfin]; exact Nat.succ_pos n)
      obtain ⟨A, hA⟩ := exists_isAtom_ideal (F := F) (Z := Z)
      have hcent := minimalIdeal_central_and_finrank_eq_one hA
      have hZA : NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = ⊥ := hcent.1
      have hfinA : Module.finrank F A.toSubmodule = 1 := hcent.2.2
      have hqfin : Module.finrank F A.Quotient + 1 = n + 1 := by
        rw [A.quotientLinearEquiv.finrank_eq]
        conv_lhs => rw [← hfinA]
        rw [Submodule.finrank_quotient_add_finrank, hfin]
      have hqn : Module.finrank F A.Quotient = n := Nat.succ.inj hqfin
      have hQbot : leftPower F A.Quotient n = ⊥ := ih n (Nat.lt_succ_self n) hqn
      have hmap : (leftPower F Z n).map A.mkQLinear = ⊥ := by
        change (leftPower F Z n).map (A.mkQ : Z →ₗ[F] A.Quotient) = ⊥
        rw [leftPower_map_surjective A.mkQ A.mkQ_surjective n, hQbot]
      have hleA : leftPower F Z n ≤ A.toSubmodule := by
        intro x hx
        have hx0 : A.mkQLinear x = 0 :=
          (Submodule.mem_bot F).mp (hmap ▸ Submodule.mem_map_of_mem hx)
        rw [A.mkQLinear_apply, A.mkQ_eq_zero_iff] at hx0
        exact hx0
      rw [eq_bot_iff, leftPower_succ, ← hZA]
      exact NonAssocAlgebra.mulSubmodule_mono le_rfl hleA

variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z] [FiniteDimensional F Z]

/-- Every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F` satisfies
`leftPower F Z (Module.finrank F Z) = ⊥`. -/
theorem leftPower_finrank_eq_bot : leftPower F Z (Module.finrank F Z) = ⊥ :=
  leftPower_finrank_eq_bot_aux (Module.finrank F Z) rfl

/-- Every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F` satisfies
`leftPowerSeries F Z (Module.finrank F Z + 1) = ⊥`. -/
theorem leftPowerSeries_finrank_succ_eq_bot :
    leftPowerSeries F Z (Module.finrank F Z + 1) = ⊥ := by
  rw [leftPowerSeries_eq_leftPower F Z (by omega), Nat.add_sub_cancel]
  exact leftPower_finrank_eq_bot

/-- Every finite-dimensional Zinbiel algebra over an arbitrary field `F` is nilpotent. -/
theorem isNilpotent_of_finiteDimensional : NonAssocAlgebra.IsNilpotent F Z :=
  (isNilpotent_iff_exists_leftPower_eq_bot F Z).mpr
    ⟨Module.finrank F Z, leftPower_finrank_eq_bot⟩

/-- Every finite-dimensional Zinbiel algebra over an arbitrary field `F` admits `n ≥ 1` with
`leftPowerSeries F Z n = ⊥`. -/
theorem exists_leftPowerSeries_eq_bot_of_finiteDimensional :
    ∃ n ≥ 1, leftPowerSeries F Z n = ⊥ :=
  ⟨Module.finrank F Z + 1, by omega, leftPowerSeries_finrank_succ_eq_bot⟩

include F in
/-- In a finite-dimensional Zinbiel algebra over an arbitrary field `F`, there exists `n ≥ 1` such
that every parenthesized magma word of length at least `n` evaluates to `0`. -/
theorem exists_magmaWord_eval_eq_zero_of_finiteDimensional :
    ∃ n ≥ 1, ∀ w : MagmaWord Z, n ≤ w.length → w.eval = 0 :=
  exists_word_length_eval_eq_zero_of_isNilpotent
    (isNilpotent_of_finiteDimensional (F := F) (Z := Z))

end NilpotencyOfFiniteDimensional

/-! ### 2. Frattini subalgebra, Frattini ideal, and universal square upper bound -/

section FrattiniDefs
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]
  [IsScalarTower R Z Z] [SMulCommClass R Z Z]

/-- The Frattini subalgebra `F(Z)` of a non-unital `R`-algebra `Z`: the intersection of all
maximal proper non-unital `R`-subalgebras of `Z`. -/
def frattiniSubalgebra : NonUnitalSubalgebra R Z :=
  sInf {M : NonUnitalSubalgebra R Z | IsCoatom M}

theorem frattiniSubalgebra_def :
    frattiniSubalgebra R Z = sInf {M : NonUnitalSubalgebra R Z | IsCoatom M} :=
  rfl

variable {R Z} in
@[simp, grind =] theorem mem_frattiniSubalgebra_iff {x : Z} :
    x ∈ frattiniSubalgebra R Z ↔ ∀ M : NonUnitalSubalgebra R Z, IsCoatom M → x ∈ M := by
  rw [frattiniSubalgebra_def, NonUnitalAlgebra.mem_sInf]
  rfl

variable {R Z} in
/-- The Frattini subalgebra is contained in every maximal non-unital `R`-subalgebra of `Z`. -/
theorem frattiniSubalgebra_le_of_isCoatom {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    frattiniSubalgebra R Z ≤ M :=
  sInf_le hM

/-- The underlying `R`-submodule of `frattiniSubalgebra R Z` equals the infimum of `M.toSubmodule`
over all maximal non-unital `R`-subalgebras `M`. -/
theorem frattiniSubalgebra_toSubmodule :
    (frattiniSubalgebra R Z).toSubmodule =
      ⨅ (M : NonUnitalSubalgebra R Z) (_ : IsCoatom M), M.toSubmodule := by
  ext x
  simp only [NonUnitalSubalgebra.mem_toSubmodule, mem_frattiniSubalgebra_iff, Submodule.mem_iInf]

/-- The Frattini ideal `φ(Z)` of a non-unital `R`-algebra `Z`: the largest two-sided ideal of `Z`
contained in `frattiniSubalgebra R Z`. -/
def frattiniIdeal : ZinbielIdeal R Z :=
  sSup {I : ZinbielIdeal R Z | I.toSubmodule ≤ (frattiniSubalgebra R Z).toSubmodule}

theorem frattiniIdeal_def :
    frattiniIdeal R Z =
      sSup {I : ZinbielIdeal R Z | I.toSubmodule ≤ (frattiniSubalgebra R Z).toSubmodule} :=
  rfl

/-- The Frattini ideal is contained in the Frattini subalgebra. -/
theorem frattiniIdeal_toSubmodule_le :
    (frattiniIdeal R Z).toSubmodule ≤ (frattiniSubalgebra R Z).toSubmodule := by
  rw [frattiniIdeal_def, ZinbielIdeal.toSubmodule_sSup]
  exact sSup_le fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸ hI

variable {R Z} in
@[simp, grind =] theorem le_frattiniIdeal_iff {I : ZinbielIdeal R Z} :
    I ≤ frattiniIdeal R Z ↔ I.toSubmodule ≤ (frattiniSubalgebra R Z).toSubmodule :=
  ⟨fun h ↦ (ZinbielIdeal.toSubmodule_le_toSubmodule.mpr h).trans
      (frattiniIdeal_toSubmodule_le R Z),
    fun h ↦ le_sSup h⟩

variable {R Z} in
/-- Whenever `frattiniSubalgebra R Z` is itself a two-sided ideal submodule, its underlying
submodule coincides with `(frattiniIdeal R Z).toSubmodule`. -/
theorem frattiniIdeal_eq_of_isTwoSidedIdeal_frattiniSubalgebra
    (hF : NonAssocAlgebra.IsTwoSidedIdealSubmodule R (frattiniSubalgebra R Z).toSubmodule) :
    (frattiniIdeal R Z).toSubmodule = (frattiniSubalgebra R Z).toSubmodule := by
  refine le_antisymm (frattiniIdeal_toSubmodule_le R Z) ?_
  let F_ideal : ZinbielIdeal R Z := ZinbielIdeal.ofIsTwoSidedIdealSubmodule hF
  have hle : F_ideal ≤ frattiniIdeal R Z :=
    le_frattiniIdeal_iff.mpr (by rw [ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule])
  simpa [F_ideal] using ZinbielIdeal.toSubmodule_le_toSubmodule.mpr hle

end FrattiniDefs

section UniversalSquareSubalgebra
variable {F Z : Type*} [Field F] [NonUnitalNonAssocRing Z] [Module F Z]

/-- Every `F`-submodule `W` containing `NonAssocAlgebra.squareSubmodule F Z` is closed under
multiplication and therefore defines a non-unital `F`-subalgebra of `Z`. -/
def nonUnitalSubalgebraOfSquareLe {W : Submodule F Z}
    (hW : NonAssocAlgebra.squareSubmodule F Z ≤ W) : NonUnitalSubalgebra F Z :=
  W.toNonUnitalSubalgebra fun x y _ _ ↦ hW (NonAssocAlgebra.mul_mem_squareSubmodule x y)

@[simp, grind =] theorem toSubmodule_nonUnitalSubalgebraOfSquareLe {W : Submodule F Z}
    (hW : NonAssocAlgebra.squareSubmodule F Z ≤ W) :
    (nonUnitalSubalgebraOfSquareLe hW).toSubmodule = W :=
  Submodule.toNonUnitalSubalgebra_toSubmodule W _

@[simp, grind =] theorem mem_nonUnitalSubalgebraOfSquareLe {W : Submodule F Z}
    (hW : NonAssocAlgebra.squareSubmodule F Z ≤ W) {x : Z} :
    x ∈ nonUnitalSubalgebraOfSquareLe hW ↔ x ∈ W :=
  Iff.rfl

private lemma isCoatom_ker_of_ne_zero {f : Z →ₗ[F] F} (hf : f ≠ 0) :
    IsCoatom (LinearMap.ker f) := by
  have hnotTop : LinearMap.ker f ≠ ⊤ := by
    intro htop
    apply hf
    ext x
    have hx : x ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker] using hx
  refine ⟨hnotTop, fun W hlt ↦ ?_⟩
  obtain ⟨x, hxW, hxker⟩ := IsConcreteLE.exists_of_lt hlt
  have hfx : f x ≠ 0 := by simpa [LinearMap.mem_ker] using hxker
  rw [eq_top_iff]
  intro y _
  let c : F := f y * (f x)⁻¹
  have hy_sub : y - c • x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hfx,
      mul_one, sub_self]
  have hy_eq : y = (y - c • x) + c • x := (sub_add_cancel y (c • x)).symm
  rw [hy_eq]
  exact W.add_mem (hlt.le hy_sub) (W.smul_mem c hxW)

end UniversalSquareSubalgebra

section UniversalSquareUpperBound
variable {F Z : Type*} [Field F] [NonUnitalNonAssocRing Z] [Module F Z]
  [IsScalarTower F Z Z] [SMulCommClass F Z Z]

/-- Every maximal proper `F`-subspace `W` containing `NonAssocAlgebra.squareSubmodule F Z` is a
maximal non-unital `F`-subalgebra of `Z`. -/
theorem isCoatom_nonUnitalSubalgebraOfSquareLe {W : Submodule F Z}
    (hsq : NonAssocAlgebra.squareSubmodule F Z ≤ W) (hW : IsCoatom W) :
    IsCoatom (nonUnitalSubalgebraOfSquareLe hsq) := by
  refine ⟨fun htop ↦ hW.1 ?_, fun N hlt ↦ ?_⟩
  · have hsub := congrArg NonUnitalSubalgebra.toSubmodule htop
    simpa [toSubmodule_nonUnitalSubalgebraOfSquareLe] using hsub
  · have hsublt : W < N.toSubmodule := by
      rw [← toSubmodule_nonUnitalSubalgebraOfSquareLe hsq]
      exact NonUnitalSubalgebra.toSubmodule'.strictMono hlt
    have hNtop : N.toSubmodule = ⊤ := hW.2 N.toSubmodule hsublt
    exact NonUnitalAlgebra.toSubmodule_eq_top.mp hNtop

/-- Over any field `F`, the Frattini subalgebra of any non-unital non-associative `F`-algebra `Z`
is contained in `Z²`. -/
theorem frattiniSubalgebra_toSubmodule_le_squareSubmodule :
    (frattiniSubalgebra F Z).toSubmodule ≤ NonAssocAlgebra.squareSubmodule F Z := by
  intro x hx
  by_contra hx_not
  obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx_not inferInstance
  have hsq_le : NonAssocAlgebra.squareSubmodule F Z ≤ LinearMap.ker f := by
    intro y hy
    rw [LinearMap.mem_ker, ← Submodule.mem_bot F, ← hmap]
    exact Submodule.mem_map_of_mem hy
  have hf_ne : f ≠ 0 := fun h0 ↦ hfx (by simp [h0])
  let M : NonUnitalSubalgebra F Z := nonUnitalSubalgebraOfSquareLe hsq_le
  have hM : IsCoatom M :=
    isCoatom_nonUnitalSubalgebraOfSquareLe hsq_le (isCoatom_ker_of_ne_zero hf_ne)
  have hxM : x ∈ M := (frattiniSubalgebra_le_of_isCoatom hM) hx
  rw [mem_nonUnitalSubalgebraOfSquareLe, LinearMap.mem_ker] at hxM
  exact hfx hxM

end UniversalSquareUpperBound

/-! ### 3. Maximal subalgebras of Zinbiel algebras are two-sided ideals -/

section MaximalSubalgebraIsIdeal

private lemma exists_leftPower_not_le_succ_le {R Z : Type*} [CommRing R] [ZinbielRing Z]
    [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]
    (hnil : NonAssocAlgebra.IsNilpotent R Z) {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    ∃ k : ℕ, ¬ (leftPower R Z k ≤ M.toSubmodule) ∧ leftPower R Z (k + 1) ≤ M.toSubmodule := by
  classical
  obtain ⟨N, hN⟩ := (isNilpotent_iff_exists_leftPower_eq_bot R Z).mp hnil
  have hex : ∃ m : ℕ, leftPower R Z m ≤ M.toSubmodule := ⟨N, by rw [hN]; exact bot_le⟩
  let m : ℕ := Nat.find hex
  have hm_le : leftPower R Z m ≤ M.toSubmodule := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rw [hm0, leftPower_zero] at hm_le
    exact hM.1 (NonUnitalAlgebra.toSubmodule_eq_top.mp (top_unique hm_le))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  rw [hk] at hm_le
  exact ⟨k, Nat.find_min hex (by omega), hm_le⟩

/-- Every maximal non-unital `R`-subalgebra of a nilpotent Zinbiel `R`-algebra is a two-sided
ideal. -/
theorem isTwoSidedIdeal_of_isCoatom_of_isNilpotent {R Z : Type*} [CommRing R] [ZinbielRing Z]
    [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]
    (hnil : NonAssocAlgebra.IsNilpotent R Z) {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R M.toSubmodule := by
  obtain ⟨k, hk_not, hk1_le⟩ := exists_leftPower_not_le_succ_le hnil hM
  let S : Submodule R Z := M.toSubmodule ⊔ leftPower R Z k
  have hS_mul : ∀ x y : Z, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, z₁, hz₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, z₂, hz₂, rfl⟩
    rw [add_mul, mul_add, mul_add]
    have hm₁₂ : m₁ * m₂ ∈ S := Submodule.mem_sup_left (M.mul_mem hm₁ hm₂)
    have hI := isTwoSidedIdealSubmodule_leftPower R Z k
    have hm₁z₂ : m₁ * z₂ ∈ S := Submodule.mem_sup_right (hI.1 m₁ z₂ hz₂)
    have hz₁m₂ : z₁ * m₂ ∈ S := Submodule.mem_sup_right (hI.2 z₁ hz₁ m₂)
    have hz₁₂ : z₁ * z₂ ∈ S := Submodule.mem_sup_right (hI.1 z₁ z₂ hz₂)
    exact S.add_mem (S.add_mem hm₁₂ hm₁z₂) (S.add_mem hz₁m₂ hz₁₂)
  let N : NonUnitalSubalgebra R Z := S.toNonUnitalSubalgebra hS_mul
  have hMN : M ≤ N := by
    intro x hx
    exact Submodule.mem_sup_left hx
  have hMN_ne : M ≠ N := by
    intro hEq
    apply hk_not
    intro z hz
    have hzS : z ∈ N := Submodule.mem_sup_right hz
    rwa [← hEq] at hzS
  have hNtop : N = ⊤ := hM.2 N (lt_of_le_of_ne hMN hMN_ne)
  have hStop : S = ⊤ := by
    have hsub := congrArg NonUnitalSubalgebra.toSubmodule hNtop
    simpa [N] using hsub
  refine ⟨?_, ?_⟩
  · intro a m hm
    have haS : a ∈ S := hStop ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp haS with ⟨m', hm', z, hz, rfl⟩
    rw [add_mul]
    have hmm : m' * m ∈ M.toSubmodule := M.mul_mem hm' hm
    have hzm : z * m ∈ M.toSubmodule :=
      hk1_le (mulSubmodule_leftPower_top_le R Z k
        (NonAssocAlgebra.mul_mem_mulSubmodule hz Submodule.mem_top))
    exact M.toSubmodule.add_mem hmm hzm
  · intro m hm a
    have haS : a ∈ S := hStop ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp haS with ⟨m', hm', z, hz, rfl⟩
    rw [mul_add]
    have hmm : m * m' ∈ M.toSubmodule := M.mul_mem hm hm'
    have hmz : m * z ∈ M.toSubmodule :=
      hk1_le (by
        rw [leftPower_succ]
        exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hz)
    exact M.toSubmodule.add_mem hmm hmz

/-- Bundles a maximal non-unital `R`-subalgebra of a nilpotent Zinbiel `R`-algebra as a two-sided
`ZinbielIdeal R Z`. -/
def maximalSubalgebraToIdealOfIsNilpotent {R Z : Type*} [CommRing R] [ZinbielRing Z]
    [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]
    (hnil : NonAssocAlgebra.IsNilpotent R Z) {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    ZinbielIdeal R Z :=
  ZinbielIdeal.ofIsTwoSidedIdealSubmodule (isTwoSidedIdeal_of_isCoatom_of_isNilpotent hnil hM)

@[simp, grind =] theorem toSubmodule_maximalSubalgebraToIdealOfIsNilpotent {R Z : Type*}
    [CommRing R] [ZinbielRing Z] [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]
    (hnil : NonAssocAlgebra.IsNilpotent R Z) {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    (maximalSubalgebraToIdealOfIsNilpotent hnil hM).toSubmodule = M.toSubmodule :=
  rfl

section FiniteDimensionalField
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z] [FiniteDimensional F Z]

/-- Every maximal non-unital `F`-subalgebra of a finite-dimensional Zinbiel algebra over an
arbitrary field `F` is a two-sided ideal. -/
theorem isTwoSidedIdeal_of_isCoatom {M : NonUnitalSubalgebra F Z} (hM : IsCoatom M) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule F M.toSubmodule :=
  isTwoSidedIdeal_of_isCoatom_of_isNilpotent (isNilpotent_of_finiteDimensional (F := F) (Z := Z))
    hM

/-- Bundles a maximal non-unital `F`-subalgebra of a finite-dimensional Zinbiel algebra over a
field `F` as a two-sided `ZinbielIdeal F Z`. -/
def maximalSubalgebraToIdeal {M : NonUnitalSubalgebra F Z} (hM : IsCoatom M) :
    ZinbielIdeal F Z :=
  ZinbielIdeal.ofIsTwoSidedIdealSubmodule (isTwoSidedIdeal_of_isCoatom hM)

@[simp, grind =] theorem toSubmodule_maximalSubalgebraToIdeal {M : NonUnitalSubalgebra F Z}
    (hM : IsCoatom M) : (maximalSubalgebraToIdeal hM).toSubmodule = M.toSubmodule :=
  rfl

end FiniteDimensionalField

end MaximalSubalgebraIsIdeal

/-! ### 4. Coincidence of the Frattini subalgebra, Frattini ideal, and `Z²` -/

section FrattiniEquality

private lemma leftPower_one_eq_bot_of_subalgebra_trivial {R Q : Type*} [CommRing R]
    [ZinbielRing Q] [Module R Q] [IsScalarTower R Q Q] [SMulCommClass R Q Q]
    [Nontrivial Q] (hnil : NonAssocAlgebra.IsNilpotent R Q)
    (htriv : ∀ S : NonUnitalSubalgebra R Q, S = ⊥ ∨ S = ⊤) :
    leftPower R Q 1 = ⊥ := by
  let L1 : NonUnitalSubalgebra R Q :=
    (isTwoSidedIdealSubmodule_leftPower R Q 1).toNonUnitalSubalgebra
  rcases htriv L1 with hbot | htop
  · have hsub := congrArg NonUnitalSubalgebra.toSubmodule hbot
    change leftPower R Q 1 = (⊥ : NonUnitalSubalgebra R Q).toSubmodule at hsub
    rwa [NonUnitalAlgebra.toSubmodule_bot] at hsub
  · exfalso
    have hL1top : leftPower R Q 1 = ⊤ := by
      have hsub := congrArg NonUnitalSubalgebra.toSubmodule htop
      change leftPower R Q 1 = (⊤ : NonUnitalSubalgebra R Q).toSubmodule at hsub
      rwa [NonUnitalAlgebra.top_toSubmodule] at hsub
    have hall : ∀ k : ℕ, leftPower R Q k = ⊤ := fun k ↦ by
      induction k with
      | zero => exact leftPower_zero R Q
      | succ k ih =>
        rw [leftPower_succ, ih]
        simpa [leftPower_succ, leftPower_zero] using hL1top
    obtain ⟨n, hn⟩ := (isNilpotent_iff_exists_leftPower_eq_bot R Q).mp hnil
    rw [hall n] at hn
    exact bot_ne_top (hn.symm : (⊥ : Submodule R Q) = ⊤)

/-- For every maximal non-unital `R`-subalgebra `M` of a nilpotent Zinbiel `R`-algebra `Z`,
the quotient `Z / M` is a zero algebra (`Z² ≤ M`). -/
theorem squareSubmodule_le_toSubmodule_of_isCoatom_of_isNilpotent {R Z : Type*} [CommRing R]
    [ZinbielRing Z] [Module R Z] [IsScalarTower R Z Z] [SMulCommClass R Z Z]
    (hnil : NonAssocAlgebra.IsNilpotent R Z) {M : NonUnitalSubalgebra R Z} (hM : IsCoatom M) :
    NonAssocAlgebra.squareSubmodule R Z ≤ M.toSubmodule := by
  let I : ZinbielIdeal R Z := maximalSubalgebraToIdealOfIsNilpotent hnil hM
  have hI_ne_top : I.toSubmodule ≠ ⊤ := by
    intro htop
    exact hM.1 (NonUnitalAlgebra.toSubmodule_eq_top.mp htop)
  have hQ_nt : Nontrivial I.Quotient := Submodule.Quotient.nontrivial_iff.mpr hI_ne_top
  have hQ_nil : NonAssocAlgebra.IsNilpotent R I.Quotient := isNilpotent_quotient I hnil
  have hQ_triv : ∀ S' : NonUnitalSubalgebra R I.Quotient, S' = ⊥ ∨ S' = ⊤ := by
    intro S'
    let S := (I.subalgebraOrderIso S').1
    have hMS : M ≤ S := fun x hx ↦ by
      change I.mkQ x ∈ S'
      have hxI : x ∈ I := hx
      rw [I.mkQ_eq_zero_iff.mpr hxI]
      exact S'.zero_mem
    rcases hMS.eq_or_lt with hEq | hLt
    · left
      apply I.subalgebraOrderIso.injective
      ext x
      have hsub : I.subalgebraOrderIso (⊥ : NonUnitalSubalgebra R I.Quotient) =
          ⟨M, fun y hy ↦ hy⟩ := by
        ext y
        simp only [ZinbielIdeal.subalgebraOrderIso_apply, NonUnitalSubalgebra.mem_comap,
          NonUnitalAlgebra.mem_bot, I.mkQ_eq_zero_iff]
        rfl
      rw [hsub]
      change x ∈ S ↔ x ∈ M
      rw [← hEq]
    · right
      have hStop : S = ⊤ := hM.2 S hLt
      apply I.subalgebraOrderIso.injective
      ext x
      have htop_iso : (I.subalgebraOrderIso (⊤ : NonUnitalSubalgebra R I.Quotient)).1 = ⊤ := by
        ext y
        simp only [ZinbielIdeal.subalgebraOrderIso_apply, NonUnitalAlgebra.comap_top,
          NonUnitalAlgebra.mem_top]
      rw [htop_iso]
      change x ∈ S ↔ x ∈ (⊤ : NonUnitalSubalgebra R Z)
      rw [hStop]
  have hQ_L1 : leftPower R I.Quotient 1 = ⊥ :=
    leftPower_one_eq_bot_of_subalgebra_trivial hQ_nil hQ_triv
  rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
  intro x _ y _
  have hmem1 : x * y ∈ leftPower R Z 1 := by
    rw [leftPower_succ, leftPower_zero]
    exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have hqmem : I.mkQ (x * y) ∈ leftPower R I.Quotient 1 := by
    rw [← leftPower_map_surjective I.mkQ I.mkQ_surjective 1]
    exact Submodule.mem_map_of_mem hmem1
  rw [hQ_L1, Submodule.mem_bot, I.mkQ_eq_zero_iff] at hqmem
  exact hqmem

section NilpotentField
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z]

/-- In any nilpotent Zinbiel algebra over an arbitrary field `F`, the Frattini subalgebra equals
`Z²`. -/
theorem frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent
    (hnil : NonAssocAlgebra.IsNilpotent F Z) :
    (frattiniSubalgebra F Z).toSubmodule = NonAssocAlgebra.squareSubmodule F Z := by
  refine le_antisymm frattiniSubalgebra_toSubmodule_le_squareSubmodule ?_
  rw [frattiniSubalgebra_toSubmodule]
  exact le_iInf₂ fun M hM ↦ squareSubmodule_le_toSubmodule_of_isCoatom_of_isNilpotent hnil hM

/-- In any nilpotent Zinbiel algebra over an arbitrary field `F`, the Frattini ideal equals `Z²`. -/
theorem frattiniIdeal_eq_squareSubmodule_of_isNilpotent
    (hnil : NonAssocAlgebra.IsNilpotent F Z) :
    (frattiniIdeal F Z).toSubmodule = NonAssocAlgebra.squareSubmodule F Z := by
  have hF_sq := frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent hnil
  have hsq_eq : NonAssocAlgebra.squareSubmodule F Z = leftPower F Z 1 := by
    rw [NonAssocAlgebra.squareSubmodule_def, leftPower_succ, leftPower_zero]
  have hsq_ideal :
      NonAssocAlgebra.IsTwoSidedIdealSubmodule F (frattiniSubalgebra F Z).toSubmodule := by
    rw [hF_sq, hsq_eq]
    exact isTwoSidedIdealSubmodule_leftPower F Z 1
  exact (frattiniIdeal_eq_of_isTwoSidedIdeal_frattiniSubalgebra hsq_ideal).trans hF_sq

end NilpotentField

section FiniteDimensionalField
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z] [FiniteDimensional F Z]

/-- For every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F`,
`F(Z) = Z²`. -/
theorem frattiniSubalgebra_toSubmodule_eq_squareSubmodule :
    (frattiniSubalgebra F Z).toSubmodule = NonAssocAlgebra.squareSubmodule F Z :=
  frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent
    (isNilpotent_of_finiteDimensional (F := F) (Z := Z))

/-- For every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F`,
`φ(Z) = Z²`. -/
theorem frattiniIdeal_toSubmodule_eq_squareSubmodule :
    (frattiniIdeal F Z).toSubmodule = NonAssocAlgebra.squareSubmodule F Z :=
  frattiniIdeal_eq_squareSubmodule_of_isNilpotent
    (isNilpotent_of_finiteDimensional (F := F) (Z := Z))

/-- For every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F`,
`F(Z) = φ(Z) = Z²`. -/
theorem frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule :
    (frattiniSubalgebra F Z).toSubmodule = (frattiniIdeal F Z).toSubmodule ∧
      (frattiniIdeal F Z).toSubmodule = NonAssocAlgebra.squareSubmodule F Z :=
  ⟨frattiniSubalgebra_toSubmodule_eq_squareSubmodule.trans
      frattiniIdeal_toSubmodule_eq_squareSubmodule.symm,
    frattiniIdeal_toSubmodule_eq_squareSubmodule⟩

/-- For every finite-dimensional Zinbiel algebra `Z` over an arbitrary field `F`,
`F(Z) = φ(Z) = leftPowerSeries F Z 2`. -/
theorem frattiniSubalgebra_eq_frattiniIdeal_and_eq_leftPowerSeries_two :
    (frattiniSubalgebra F Z).toSubmodule = (frattiniIdeal F Z).toSubmodule ∧
      (frattiniIdeal F Z).toSubmodule = leftPowerSeries F Z 2 := by
  have h2 : NonAssocAlgebra.squareSubmodule F Z = leftPowerSeries F Z 2 := by
    rw [leftPowerSeries_succ F Z le_rfl, leftPowerSeries_one,
      NonAssocAlgebra.squareSubmodule_def]
  exact ⟨frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule.1,
    frattiniIdeal_toSubmodule_eq_squareSubmodule.trans h2⟩

end FiniteDimensionalField

end FrattiniEquality

/-! ### 5. Intended-domain and positive-characteristic witnesses -/

section NonVacuityWitnesses

private lemma squareSubmodule_truncatedDividedPower_eq (F : Type*) [Field F] :
    NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) =
      Submodule.span F {TruncatedDividedPowerZinbiel.basisElem F 3 i |
        (i : Fin 3) (_ : 1 ≤ i.val)} := by
  have hsq : NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) =
      leftPower F (TruncatedDividedPowerZinbiel F 3) 1 := by
    rw [NonAssocAlgebra.squareSubmodule_def, leftPower_succ, leftPower_zero]
  rw [hsq]
  exact TruncatedDividedPowerZinbiel.leftPower_eq_span 3 1

private lemma basisElem_zero_notMem_squareSubmodule (F : Type*) [Field F] :
    TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩ ∉
      NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) := by
  rw [squareSubmodule_truncatedDividedPower_eq]
  intro hmem
  have hle : Submodule.span F {TruncatedDividedPowerZinbiel.basisElem F 3 i |
      (i : Fin 3) (_ : 1 ≤ i.val)} ≤
      LinearMap.ker ((LinearMap.proj ⟨0, by decide⟩ : (Fin 3 → F) →ₗ[F] F).comp
        (TruncatedDividedPowerZinbiel.equivFun F 3).toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change TruncatedDividedPowerZinbiel.basisElem F 3 i ⟨0, by decide⟩ = 0
    rw [TruncatedDividedPowerZinbiel.basisElem_apply]
    exact ite_eq_right_iff.mpr fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  have hzero : TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 :=
    hle hmem
  rw [TruncatedDividedPowerZinbiel.basisElem_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    at hzero
  exact one_ne_zero hzero

private lemma exists_isCoatom_truncatedDividedPower (F : Type*) [Field F] :
    ∃ M : NonUnitalSubalgebra F (TruncatedDividedPowerZinbiel F 3), IsCoatom M := by
  let p : TruncatedDividedPowerZinbiel F 3 →ₗ[F] F :=
    (LinearMap.proj ⟨0, by decide⟩ : (Fin 3 → F) →ₗ[F] F).comp
      (TruncatedDividedPowerZinbiel.equivFun F 3).toLinearMap
  have hp_ne : p ≠ 0 := by
    intro h0
    have hval : p (TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩) = 0 := by
      simp [h0]
    change TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 at hval
    rw [TruncatedDividedPowerZinbiel.basisElem_apply,
      ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)] at hval
    exact one_ne_zero hval
  have hsq_le : NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) ≤
      LinearMap.ker p := by
    rw [squareSubmodule_truncatedDividedPower_eq, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change TruncatedDividedPowerZinbiel.basisElem F 3 i ⟨0, by decide⟩ = 0
    rw [TruncatedDividedPowerZinbiel.basisElem_apply]
    exact ite_eq_right_iff.mpr fun heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  exact ⟨nonUnitalSubalgebraOfSquareLe hsq_le,
    isCoatom_nonUnitalSubalgebraOfSquareLe hsq_le (isCoatom_ker_of_ne_zero hp_ne)⟩

private lemma finrank_squareSubmodule_truncatedDividedPower (F : Type*) [Field F] :
    Module.finrank F
      (NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3)) = 2 := by
  have htop :
      NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) ⊔
        Submodule.span F {TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let c : F := x ⟨0, by decide⟩
    let y : TruncatedDividedPowerZinbiel F 3 :=
      x - c • TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩
    have hy_mem : y ∈ NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) := by
      rw [squareSubmodule_truncatedDividedPower_eq]
      have hy_eq : y =
          x ⟨1, by decide⟩ • TruncatedDividedPowerZinbiel.basisElem F 3 ⟨1, by decide⟩ +
          x ⟨2, by decide⟩ • TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩ := by
        apply (TruncatedDividedPowerZinbiel.equivFun F 3).injective
        ext k
        simp only [map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, TruncatedDividedPowerZinbiel.equivFun_apply,
          TruncatedDividedPowerZinbiel.basisElem_apply, y, c]
        fin_cases k <;> simp
      rw [hy_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by decide⟩, by decide, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2, by decide⟩, by decide, rfl⟩))
    have hx_eq :
        x = y + c • TruncatedDividedPowerZinbiel.basisElem F 3 ⟨0, by decide⟩ := by
      simp [y]
    rw [hx_eq]
    exact Submodule.add_mem_sup hy_mem
      (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))
  have hcodim1 :
      Module.finrank F
        (TruncatedDividedPowerZinbiel F 3 ⧸
          NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3)) = 1 :=
    (Submodule.sup_span_singleton_eq_top_iff
      (basisElem_zero_notMem_squareSubmodule F)).mp htop
  have hsum :=
    Submodule.finrank_quotient_add_finrank
      (NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3))
  rw [hcodim1, TruncatedDividedPowerZinbiel.finrank_eq] at hsum
  omega

/-- Joint non-vacuity witness on `TruncatedDividedPowerZinbiel F 3` over any field `F`: the
algebra is 3-dimensional, non-commutative, non-associative, nilpotent of left-power index 4
(`leftPowerSeries F Z 3 ≠ ⊥` and `leftPowerSeries F Z 4 = ⊥`), admits maximal subalgebras, and
satisfies `F(Z) = φ(Z) = Z² ≠ ⊥` with `dim F(Z) = 2`. -/
theorem truncatedDividedPower_three_frattini_witness (F : Type*) [Field F] :
    Module.finrank F (TruncatedDividedPowerZinbiel F 3) = 3 ∧
      (∃ x y : TruncatedDividedPowerZinbiel F 3, x * y ≠ y * x) ∧
      (∃ x y z : TruncatedDividedPowerZinbiel F 3, (x * y) * z ≠ x * (y * z)) ∧
      leftPowerSeries F (TruncatedDividedPowerZinbiel F 3) 3 ≠ ⊥ ∧
      leftPowerSeries F (TruncatedDividedPowerZinbiel F 3) 4 = ⊥ ∧
      (∃ M : NonUnitalSubalgebra F (TruncatedDividedPowerZinbiel F 3), IsCoatom M) ∧
      (frattiniSubalgebra F (TruncatedDividedPowerZinbiel F 3)).toSubmodule =
        (frattiniIdeal F (TruncatedDividedPowerZinbiel F 3)).toSubmodule ∧
      (frattiniIdeal F (TruncatedDividedPowerZinbiel F 3)).toSubmodule =
        NonAssocAlgebra.squareSubmodule F (TruncatedDividedPowerZinbiel F 3) ∧
      (frattiniSubalgebra F (TruncatedDividedPowerZinbiel F 3)).toSubmodule ≠ ⊥ ∧
      Module.finrank F
        (frattiniSubalgebra F (TruncatedDividedPowerZinbiel F 3)).toSubmodule = 2 := by
  have hF_eq := frattiniSubalgebra_eq_frattiniIdeal_and_eq_squareSubmodule
    (F := F) (Z := TruncatedDividedPowerZinbiel F 3)
  have hdimF :
      Module.finrank F
        (frattiniSubalgebra F (TruncatedDividedPowerZinbiel F 3)).toSubmodule = 2 := by
    rw [frattiniSubalgebra_toSubmodule_eq_squareSubmodule]
    exact finrank_squareSubmodule_truncatedDividedPower F
  have hF_ne :
      (frattiniSubalgebra F (TruncatedDividedPowerZinbiel F 3)).toSubmodule ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdimF
    omega
  have hl3 : leftPowerSeries F (TruncatedDividedPowerZinbiel F 3) 3 ≠ ⊥ := by
    rw [leftPowerSeries_eq_leftPower F _ (by omega)]
    exact TruncatedDividedPowerZinbiel.leftPower_pred_ne_bot (F := F) (d := 3) (by omega)
  have hl4 : leftPowerSeries F (TruncatedDividedPowerZinbiel F 3) 4 = ⊥ := by
    rw [leftPowerSeries_eq_leftPower F _ (by omega)]
    exact TruncatedDividedPowerZinbiel.leftPower_self_eq_bot (F := F) 3
  exact ⟨TruncatedDividedPowerZinbiel.finrank_eq,
    TruncatedDividedPowerZinbiel.exists_mul_ne_comm (R := F) (by decide),
    TruncatedDividedPowerZinbiel.exists_mul_assoc_ne (R := F) (by decide),
    hl3, hl4, exists_isCoatom_truncatedDividedPower F, hF_eq.1, hF_eq.2, hF_ne, hdimF⟩

/-- Positive-characteristic witness over `ZMod 2` on `TruncatedDividedPowerZinbiel (ZMod 2) 3`. -/
theorem truncatedDividedPower_three_zmod_two_frattini_witness :
    Module.finrank (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3) = 3 ∧
      (∃ x y : TruncatedDividedPowerZinbiel (ZMod 2) 3, x * y ≠ y * x) ∧
      (∃ x y z : TruncatedDividedPowerZinbiel (ZMod 2) 3, (x * y) * z ≠ x * (y * z)) ∧
      leftPowerSeries (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3) 3 ≠ ⊥ ∧
      leftPowerSeries (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3) 4 = ⊥ ∧
      (∃ M : NonUnitalSubalgebra (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3),
        IsCoatom M) ∧
      (frattiniSubalgebra (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3)).toSubmodule =
        (frattiniIdeal (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3)).toSubmodule ∧
      (frattiniIdeal (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3)).toSubmodule =
        NonAssocAlgebra.squareSubmodule (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3) ∧
      (frattiniSubalgebra (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3)).toSubmodule ≠ ⊥ ∧
      Module.finrank (ZMod 2)
        (frattiniSubalgebra (ZMod 2) (TruncatedDividedPowerZinbiel (ZMod 2) 3)).toSubmodule = 2 :=
  truncatedDividedPower_three_frattini_witness (ZMod 2)

/-- Positive-characteristic witness over `ZMod 3` on `TruncatedDividedPowerZinbiel (ZMod 3) 3`. -/
theorem truncatedDividedPower_three_zmod_three_frattini_witness :
    Module.finrank (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3) = 3 ∧
      (∃ x y : TruncatedDividedPowerZinbiel (ZMod 3) 3, x * y ≠ y * x) ∧
      (∃ x y z : TruncatedDividedPowerZinbiel (ZMod 3) 3, (x * y) * z ≠ x * (y * z)) ∧
      leftPowerSeries (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3) 3 ≠ ⊥ ∧
      leftPowerSeries (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3) 4 = ⊥ ∧
      (∃ M : NonUnitalSubalgebra (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3),
        IsCoatom M) ∧
      (frattiniSubalgebra (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3)).toSubmodule =
        (frattiniIdeal (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3)).toSubmodule ∧
      (frattiniIdeal (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3)).toSubmodule =
        NonAssocAlgebra.squareSubmodule (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3) ∧
      (frattiniSubalgebra (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3)).toSubmodule ≠ ⊥ ∧
      Module.finrank (ZMod 3)
        (frattiniSubalgebra (ZMod 3) (TruncatedDividedPowerZinbiel (ZMod 3) 3)).toSubmodule = 2 :=
  truncatedDividedPower_three_frattini_witness (ZMod 3)

end NonVacuityWitnesses

end Papers.arxiv_2202_12026
