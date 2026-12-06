module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugba Pakel, Tugce Pekacar Calci, Sait
   Halicioglu, Abdullah Harmanci, Burcu Ungor, "The Natural partial order on modules",
   arXiv:2210.00456, https://arxiv.org/abs/2210.00456. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2210_00456.OrderComparisons

import Mathlib.LinearAlgebra.Pi

/-!
# Lattice and Maximality Properties of the Mitsch Order

Formalization of the first half of Section 4 of *The Natural partial order on modules*
(`arXiv:2210.00456`), covering the standard Morita context idempotents for regular elements,
maximality and submodule-closure criteria (`maxicin`, minimum element $0$, `maxelement`),
faithful/cyclic/torsion-free corollaries, counterexamples, universal disproofs, and domain or
annihilator repairs, and non-lattice behavior via regular modules (`Fin 2 -> ZMod 2`), proved in
Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2210_00456.standardMoritaContext_idempotents_of_mul`,
  `Papers.arxiv_2210_00456.IsZelmanowitzRegular.exists_standardMoritaContext_idempotents`:
  idempotents in the standard Morita context associated to a Zelmanowitz-regular element.
- `Papers.arxiv_2210_00456.eq_of_mitschLE_of_isLeftInvertible`,
  `Papers.arxiv_2210_00456.eq_of_mitschLE_of_isRightInvertible`,
  `Papers.arxiv_2210_00456.eq_of_mitschLE_of_mem_span_right`,
  `Papers.arxiv_2210_00456.eq_of_mitschLE_of_mem_span_end`,
  `Papers.arxiv_2210_00456.mem_submodule_of_mitschLE`,
  `Papers.arxiv_2210_00456.mitschLE_sub_left`,
  `Papers.arxiv_2210_00456.maxicin`: equality, submodule closure, and complement properties
  under $m_1 \le_M m_2$.
- `Papers.arxiv_2210_00456.mitschLE_eq_zero_iff`,
  `Papers.arxiv_2210_00456.mitschOrderBot`: minimum element $0$ of $(M, \le_M)$.
- `Papers.arxiv_2210_00456.IsLeftInvertible.isMitschMaximal`,
  `Papers.arxiv_2210_00456.IsRightInvertible.isMitschMaximal`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_forall_isUnit_add_one_rightAnnihilator`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_forall_isUnit_add_one_leftAnnihilator`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_rightAnnihilator_eq_bot`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_leftAnnihilator_eq_bot`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_span_right_eq_top`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_span_end_eq_top`,
  `Papers.arxiv_2210_00456.cor_part1_faithful_right_counterexample`,
  `Papers.arxiv_2210_00456.cor_part1_faithful_end_counterexample`,
  `Papers.arxiv_2210_00456.not_faithful_right_nonzero_isMitschMaximal`,
  `Papers.arxiv_2210_00456.not_faithful_end_nonzero_isMitschMaximal`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_isDomain_of_isTorsionFree_of_ne_zero`,
  `Papers.arxiv_2210_00456.cor_part3_torsionFree_counterexample`,
  `Papers.arxiv_2210_00456.not_torsionFree_isMitschMaximal`,
  `Papers.arxiv_2210_00456.not_regular_smul_ne_zero_isMitschMaximal`,
  `Papers.arxiv_2210_00456.ne_zero_of_forall_isRegular_smul_ne_zero`,
  `Papers.arxiv_2210_00456.isMitschMaximal_of_isDomain_of_regular_smul_ne_zero`,
  `Papers.arxiv_2210_00456.cor_part3_repair_rightAnnihilator`,
  `Papers.arxiv_2210_00456.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2210_00456.standing_orders_nonvacuous`: sufficient conditions for
  maximality with respect to $\le_M$, plus counterexamples, universal disproofs, non-vacuity
  witnesses, and domain/annihilator repairs for the faithful and torsion-free claims.
- `Papers.arxiv_2210_00456.IsRegularModule.isUpperBound_minusLE_of_isUpperBound_mitschLE`,
  `Papers.arxiv_2210_00456.IsRegularModule.isLUB_minusLE_of_isLUB_mitschLE`,
  `Papers.arxiv_2210_00456.IsRegularModule.exists_lattice_mitschLE_iff_exists_lattice_minusLE`,
  `Papers.arxiv_2210_00456.isRegularModule_fin2_zmod2`,
  `Papers.arxiv_2210_00456.not_exists_upperBound_mitschLE_fin2_zmod2`,
  `Papers.arxiv_2210_00456.not_exists_lattice_mitschLE_fin2_zmod2`,
  `Papers.arxiv_2210_00456.not_exists_lattice_minusLE_fin2_zmod2`: regular module
  non-lattice witness on $\mathbb{Z}_2^2$.

## Source correspondence

- `main.tex` (`lines 569-674`):
  - Section 4 (`Remark 4.1`, `lines 578-589`): `standardMoritaContext_idempotents_of_mul`,
    `IsZelmanowitzRegular.exists_standardMoritaContext_idempotents`.
  - Section 4 (`Theorem 4.2`, `lines 603-628`): `eq_of_mitschLE_of_isLeftInvertible`,
    `eq_of_mitschLE_of_isRightInvertible`, `eq_of_mitschLE_of_mem_span_right`,
    `eq_of_mitschLE_of_mem_span_end`, `mem_submodule_of_mitschLE`, `mitschLE_sub_left`,
    `maxicin`.
  - Section 4 (`line 630`): `mitschLE_eq_zero_iff`, `mitschOrderBot`.
  - Section 4 (`Theorem 4.3`, `lines 634-654`): `IsLeftInvertible.isMitschMaximal`,
    `IsRightInvertible.isMitschMaximal`,
    `isMitschMaximal_of_forall_isUnit_add_one_rightAnnihilator`,
    `isMitschMaximal_of_forall_isUnit_add_one_leftAnnihilator`,
    `isMitschMaximal_of_rightAnnihilator_eq_bot`,
    `isMitschMaximal_of_leftAnnihilator_eq_bot`.
  - Section 4 (`Corollary 4.4`, `lines 659-665`): `isMitschMaximal_of_span_right_eq_top`,
    `isMitschMaximal_of_span_end_eq_top`, `cor_part1_faithful_right_counterexample`,
    `cor_part1_faithful_end_counterexample`, `not_faithful_right_nonzero_isMitschMaximal`,
    `not_faithful_end_nonzero_isMitschMaximal`,
    `isMitschMaximal_of_isDomain_of_isTorsionFree_of_ne_zero`,
    `cor_part3_torsionFree_counterexample`, `not_torsionFree_isMitschMaximal`,
    `not_regular_smul_ne_zero_isMitschMaximal`,
    `ne_zero_of_forall_isRegular_smul_ne_zero`,
    `isMitschMaximal_of_isDomain_of_regular_smul_ne_zero`,
    `cor_part3_repair_rightAnnihilator`, `standing_hypotheses_nonvacuous`,
    `standing_orders_nonvacuous`.
  - Section 4 (`Remark 4.5`, `lines 671-674`):
    `IsRegularModule.isUpperBound_minusLE_of_isUpperBound_mitschLE`,
    `IsRegularModule.isLUB_minusLE_of_isLUB_mitschLE`,
    `IsRegularModule.exists_lattice_mitschLE_iff_exists_lattice_minusLE`,
    `isRegularModule_fin2_zmod2`, `not_exists_upperBound_mitschLE_fin2_zmod2`,
    `not_exists_lattice_mitschLE_fin2_zmod2`, `not_exists_lattice_minusLE_fin2_zmod2`.

## Formalization notes

Two claims in lines 659-665 of Section 4 of `arXiv:2210.00456` admit counterexamples under the
standing assumptions of the paper and are formalized alongside universal disproofs and sharp
repairs (the remaining Section 4 discrepancies on integer multiples and right-idempotent
multiplication are formalized in `Papers.arxiv_2210_00456.CompatibilityAndIdempotents`):
1. Faithful modules (`line 661`): $R = \mathbb{Z} \times \mathbb{Z}$ as a module over itself is
   faithful over both $R$ and $S = \mathrm{End}_R(M)$, yet $(1, 0) \neq 0$ satisfies
   $(1, 0) \le_M (1, 1)$ (`cor_part1_faithful_right_counterexample`,
   `cor_part1_faithful_end_counterexample`, `not_faithful_right_nonzero_isMitschMaximal`,
   `not_faithful_end_nonzero_isMitschMaximal`). Repaired under `IsDomain R` and
   `Module.IsTorsionFree Rᵐᵒᵖ M` (`isMitschMaximal_of_isDomain_of_isTorsionFree_of_ne_zero`).
2. Torsion-free elements (`line 663`): in $M = (\mathbb{Z} \times \mathbb{Z})_R$, the module is
   torsion-free and no regular element annihilates $(1, 0) \neq 0$, yet $(1, 0) \le_M (1, 1)$
   (`cor_part3_torsionFree_counterexample`, `not_torsionFree_isMitschMaximal`,
   `not_regular_smul_ne_zero_isMitschMaximal`). Repaired under `IsDomain R` or trivial right
   annihilator `rightAnnihilator R m = ⊥` (`isMitschMaximal_of_isDomain_of_regular_smul_ne_zero`,
   `cor_part3_repair_rightAnnihilator`).
-/

public section

namespace Papers.arxiv_2210_00456

section StandardMoritaIdempotents

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- If $\varphi \in M^*$ and $m \in M$ satisfy $m \cdot \varphi(m) = m$, then the standard Morita
context pairings $\varphi m \in R$ and $m \varphi \in \mathrm{End}_R(M)$ are idempotent. -/
theorem standardMoritaContext_idempotents_of_mul {φ : M →ₗ[Rᵐᵒᵖ] R} {m : M}
    (hφ : MulOpposite.op (φ m) • m = m) :
    IsIdempotentElem ((standardMoritaContext R M).fstPairing φ m) ∧
      IsIdempotentElem ((standardMoritaContext R M).sndPairing m φ) := by
  rw [standardMoritaContext_fstPairing, standardMoritaContext_sndPairing]
  refine ⟨?_, ?_⟩
  · change φ m * φ m = φ m
    calc
      φ m * φ m = MulOpposite.op (φ m) • φ m := rfl
      _ = φ (MulOpposite.op (φ m) • m) := (map_smul φ (MulOpposite.op (φ m)) m).symm
      _ = φ m := by rw [hφ]
  · ext x
    change rankOneEnd m φ (rankOneEnd m φ x) = rankOneEnd m φ x
    rw [rankOneEnd_apply, rankOneEnd_apply, map_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, MulOpposite.op_mul, mul_smul, hφ]

/-- Every Zelmanowitz-regular element $m \in M$ produces a dual functional $\varphi \in M^*$
satisfying $m \cdot \varphi(m) = m$ whose standard Morita context products $\varphi m \in R$ and
$m \varphi \in \mathrm{End}_R(M)$ are idempotent. -/
theorem IsZelmanowitzRegular.exists_standardMoritaContext_idempotents {m : M}
    (hm : IsZelmanowitzRegular R m) :
    ∃ φ : M →ₗ[Rᵐᵒᵖ] R,
      MulOpposite.op (φ m) • m = m ∧
        IsIdempotentElem ((standardMoritaContext R M).fstPairing φ m) ∧
        IsIdempotentElem ((standardMoritaContext R M).sndPairing m φ) := by
  obtain ⟨φ, hφ⟩ := isZelmanowitzRegular_iff.mp hm
  exact ⟨φ, hφ, standardMoritaContext_idempotents_of_mul hφ⟩

end StandardMoritaIdempotents

section MaximalityAndMinimum

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- If $m_1 \le_M m_2$ and $m_1$ is left invertible, then $m_1 = m_2$. -/
theorem eq_of_mitschLE_of_isLeftInvertible {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂) (hinv : IsLeftInvertible R m₁) : m₁ = m₂ := by
  obtain ⟨_, a, hm₂a, _, hm₁a⟩ := mitschLE_iff_mul_right.mp h
  obtain ⟨φ, hφ⟩ := isLeftInvertible_iff.mp hinv
  have ha : a = 1 := by
    calc
      a = φ m₁ * a := by rw [hφ, one_mul]
      _ = MulOpposite.op a • φ m₁ := rfl
      _ = φ (MulOpposite.op a • m₁) := (map_smul φ (MulOpposite.op a) m₁).symm
      _ = φ m₁ := by rw [← hm₁a]
      _ = 1 := hφ
  rw [hm₂a, ha, MulOpposite.op_one, one_smul]

/-- If $m_1 \le_M m_2$ and $m_1$ is right invertible, then $m_1 = m₂$. -/
theorem eq_of_mitschLE_of_isRightInvertible {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂) (hinv : IsRightInvertible R m₁) : m₁ = m₂ := by
  obtain ⟨f, _, _, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  obtain ⟨φ, hφ⟩ := isRightInvertible_iff.mp hinv
  have hf : f = 1 := by
    calc
      f = f * 1 := (mul_one f).symm
      _ = f * rankOneEnd m₁ φ := by rw [hφ]
      _ = rankOneEnd (f m₁) φ := end_mul_rankOneEnd f m₁ φ
      _ = rankOneEnd m₁ φ := by rw [← hm₁f]
      _ = 1 := hφ
  rw [hm₂f, hf]
  rfl

/-- If $m_1 \le_M m_2$ and $m_2 \in m_1 R$, then $m_1 = m_2$. -/
theorem eq_of_mitschLE_of_mem_span_right {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂) (hm₂ : m₂ ∈ Submodule.span Rᵐᵒᵖ ({m₁} : Set M)) : m₁ = m₂ := by
  obtain ⟨f, _, _, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm₂
  calc
    m₁ = f m₂ := hm₂f
    _ = f (b • m₁) := by rw [hb]
    _ = b • f m₁ := map_smul f b m₁
    _ = b • m₁ := by rw [← hm₁f]
    _ = m₂ := hb

/-- If $m_1 \le_M m_2$ and $m_2 \in S m_1$ ($S = \mathrm{End}_R(M)$), then $m_1 = m_2$. -/
theorem eq_of_mitschLE_of_mem_span_end {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂)
    (hm₂ : m₂ ∈ Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M)) : m₁ = m₂ := by
  obtain ⟨_, a, hm₂a, _, hm₁a⟩ := mitschLE_iff_mul_right.mp h
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hm₂
  change g m₁ = m₂ at hg
  calc
    m₁ = MulOpposite.op a • m₂ := hm₂a
    _ = MulOpposite.op a • g m₁ := by rw [hg]
    _ = g (MulOpposite.op a • m₁) := (map_smul g (MulOpposite.op a) m₁).symm
    _ = g m₁ := by rw [← hm₁a]
    _ = m₂ := hg

/-- If $m_1 \le_M m_2$ and $m_2 \in N$ for a submodule $N \le M_R$, then $m_1 \in N$. -/
theorem mem_submodule_of_mitschLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂)
    {N : Submodule Rᵐᵒᵖ M} (hm₂ : m₂ ∈ N) : m₁ ∈ N := by
  obtain ⟨_, a, hm₂a, _, _⟩ := mitschLE_iff.mp h
  rw [hm₂a]
  exact N.smul_mem (MulOpposite.op a) hm₂

/-- If $m_1 \le_M m_2$, then $m_2 - m_1 \le_M m_2$. -/
theorem mitschLE_sub_left {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    mitschLE R (m₂ - m₁) m₂ := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  refine mitschLE_iff.mpr ⟨1 - f, 1 - a, ?_, ?_, ?_⟩
  · rw [MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul, ← hm₂a]
  · rw [LinearMap.sub_apply]
    change m₂ - m₁ = m₂ - f m₂
    rw [← hm₂f]
  · rw [LinearMap.sub_apply, map_sub, map_sub]
    change m₂ - m₁ = (m₂ - m₁) - (f m₂ - f m₁)
    rw [← hm₂f, ← hm₁f, sub_self, sub_zero]

/-- Bundled equality, submodule-closure, and subtraction consequences of $m_1 \le_M m_2$. -/
theorem maxicin {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    (IsLeftInvertible R m₁ → m₁ = m₂) ∧
      (IsRightInvertible R m₁ → m₁ = m₂) ∧
      (m₂ ∈ Submodule.span Rᵐᵒᵖ ({m₁} : Set M) → m₁ = m₂) ∧
      (m₂ ∈ Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) → m₁ = m₂) ∧
      (∀ N : Submodule Rᵐᵒᵖ M, m₂ ∈ N → m₁ ∈ N) ∧
      mitschLE R (m₂ - m₁) m₂ :=
  ⟨eq_of_mitschLE_of_isLeftInvertible h, eq_of_mitschLE_of_isRightInvertible h,
    eq_of_mitschLE_of_mem_span_right h, eq_of_mitschLE_of_mem_span_end h,
    fun _ hm₂ ↦ mem_submodule_of_mitschLE h hm₂, mitschLE_sub_left h⟩

/-- An element $m \in M$ satisfies $m \le_M 0$ if and only if $m = 0$. -/
theorem mitschLE_eq_zero_iff {m : M} : mitschLE R m 0 ↔ m = 0 := by
  constructor
  · intro h
    obtain ⟨_, a, ha, _, _⟩ := mitschLE_iff.mp h
    simpa using ha
  · rintro rfl
    exact mitschLE_zero_left 0

/-- A left invertible element of $M$ is maximal with respect to `mitschLE`. -/
theorem IsLeftInvertible.isMitschMaximal {m : M} (hm : IsLeftInvertible R m) :
    IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  exact eq_of_mitschLE_of_isLeftInvertible hmn hm

/-- A right invertible element of $M$ is maximal with respect to `mitschLE`. -/
theorem IsRightInvertible.isMitschMaximal {m : M} (hm : IsRightInvertible R m) :
    IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  exact eq_of_mitschLE_of_isRightInvertible hmn hm

/-- If $b + 1$ is a unit in $R$ for every $b \in r_R(m)$, then $m$ is maximal with respect to
`mitschLE`. -/
theorem isMitschMaximal_of_forall_isUnit_add_one_rightAnnihilator {m : M}
    (h : ∀ b ∈ rightAnnihilator R m, IsUnit (b + 1)) : IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  obtain ⟨_, a, hna, _, hma⟩ := mitschLE_iff_mul_right.mp hmn
  have hmem : a - 1 ∈ rightAnnihilator R m := by
    rw [mem_rightAnnihilator_iff, MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul,
      ← hma, sub_self]
  have hu : IsUnit a := by simpa only [sub_add_cancel] using h (a - 1) hmem
  obtain ⟨u, rfl⟩ := hu
  calc
    m = MulOpposite.op ((u : R) * ((u⁻¹ : Rˣ) : R)) • m := by simp
    _ = MulOpposite.op ((u⁻¹ : Rˣ) : R) • (MulOpposite.op (u : R) • m) := by
      rw [MulOpposite.op_mul, mul_smul]
    _ = MulOpposite.op ((u⁻¹ : Rˣ) : R) • (MulOpposite.op (u : R) • n) := by rw [← hma, ← hna]
    _ = MulOpposite.op ((u : R) * ((u⁻¹ : Rˣ) : R)) • n := by rw [← mul_smul, ← MulOpposite.op_mul]
    _ = n := by simp

/-- If $g + 1$ is a unit in $S = \mathrm{End}_R(M)$ for every $g \in l_S(m)$, then $m$ is maximal
with respect to `mitschLE`. -/
theorem isMitschMaximal_of_forall_isUnit_add_one_leftAnnihilator {m : M}
    (h : ∀ g ∈ leftAnnihilator R m, IsUnit (g + 1)) : IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  obtain ⟨f, _, _, hnf, hmf⟩ := mitschLE_iff.mp hmn
  have hmem : f - 1 ∈ leftAnnihilator R m := by
    rw [mem_leftAnnihilator_iff, LinearMap.sub_apply]
    change f m - m = 0
    rw [← hmf, sub_self]
  have hu : IsUnit f := by simpa only [sub_add_cancel] using h (f - 1) hmem
  obtain ⟨u, rfl⟩ := hu
  calc
    m = ((u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val * (u : (Module.End Rᵐᵒᵖ M)ˣ).val) m := by simp
    _ = (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) m) := rfl
    _ = (u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val ((u : Module.End Rᵐᵒᵖ M) n) := by rw [← hmf, ← hnf]
    _ = ((u⁻¹ : (Module.End Rᵐᵒᵖ M)ˣ).val * (u : (Module.End Rᵐᵒᵖ M)ˣ).val) n := rfl
    _ = n := by simp

/-- If $r_R(m) = 0$, then $m$ is maximal with respect to `mitschLE`. -/
theorem isMitschMaximal_of_rightAnnihilator_eq_bot {m : M}
    (h : rightAnnihilator R m = ⊥) : IsMitschMaximal R m :=
  isMitschMaximal_of_forall_isUnit_add_one_rightAnnihilator fun b hb ↦ by
    rw [h, Submodule.mem_bot] at hb
    rw [hb, zero_add]
    exact isUnit_one

/-- If $l_S(m) = 0$, then $m$ is maximal with respect to `mitschLE`. -/
theorem isMitschMaximal_of_leftAnnihilator_eq_bot {m : M}
    (h : leftAnnihilator R m = ⊥) : IsMitschMaximal R m :=
  isMitschMaximal_of_forall_isUnit_add_one_leftAnnihilator fun g hg ↦ by
    rw [h, Submodule.mem_bot] at hg
    rw [hg, zero_add]
    exact isUnit_one

/-- If $M_R$ is cyclic generated by $m$, then $m$ is maximal with respect to `mitschLE`. -/
theorem isMitschMaximal_of_span_right_eq_top {m : M}
    (h : Submodule.span Rᵐᵒᵖ ({m} : Set M) = ⊤) : IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  exact eq_of_mitschLE_of_mem_span_right hmn (h ▸ Submodule.mem_top)

/-- If ${}_S M$ is cyclic generated by $m$ ($S = \mathrm{End}_R(M)$), then $m$ is maximal with
respect to `mitschLE`. -/
theorem isMitschMaximal_of_span_end_eq_top {m : M}
    (h : Submodule.span (Module.End Rᵐᵒᵖ M) ({m} : Set M) = ⊤) : IsMitschMaximal R m := by
  rw [isMitschMaximal_iff]
  intro n hmn
  exact eq_of_mitschLE_of_mem_span_end hmn (h ▸ Submodule.mem_top)

end MaximalityAndMinimum

/-- Explicit `OrderBot` structure on $(M, \le_M)$ with minimum element `0`. -/
@[expose, instance_reducible]
def mitschOrderBot (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    @OrderBot M (mitschPartialOrder R M).toLE :=
  @OrderBot.mk M (mitschPartialOrder R M).toLE ⟨0⟩ mitschLE_zero_left

section MaximalityCounterexamplesAndRepairs

private lemma intProd_mitschLE_one_zero_one_one :
    mitschLE (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (1 : ℤ)) := by
  refine mitschLE_iff.mpr
    ⟨(endOpSelfRingEquiv (ℤ × ℤ)).symm ((1 : ℤ), (0 : ℤ)), ((1 : ℤ), (0 : ℤ)),
      ?_, ?_, ?_⟩
  · rfl
  · rw [endOpSelfRingEquiv_symm_apply]; rfl
  · rw [endOpSelfRingEquiv_symm_apply]; rfl

private lemma intProd_not_isMitschMaximal_one_zero :
    ¬ IsMitschMaximal (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) := by
  intro hmax
  have heq := (isMitschMaximal_iff.mp hmax) ((1 : ℤ), (1 : ℤ))
    intProd_mitschLE_one_zero_one_one
  exact absurd (congrArg Prod.snd heq) zero_ne_one

/-- Counterexample to the faithful right-module maximality claim in `arXiv:2210.00456`:
$M = (\mathbb{Z} \times \mathbb{Z})_{\mathbb{Z} \times \mathbb{Z}}$ is faithful over
$\mathbb{Z} \times \mathbb{Z}$, yet $(1, 0) \neq 0$ satisfies $(1, 0) \le_M (1, 1)$ and is not
maximal. -/
theorem cor_part1_faithful_right_counterexample :
    FaithfulSMul (ℤ × ℤ)ᵐᵒᵖ (ℤ × ℤ) ∧
      ((1 : ℤ), (0 : ℤ)) ≠ (0 : ℤ × ℤ) ∧
      mitschLE (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (1 : ℤ)) ∧
      ¬ IsMitschMaximal (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) :=
  ⟨inferInstance, by decide, intProd_mitschLE_one_zero_one_one,
    intProd_not_isMitschMaximal_one_zero⟩

/-- Counterexample to the faithful endomorphism-module maximality claim in `arXiv:2210.00456`:
$M = \mathbb{Z} \times \mathbb{Z}$ is faithful as a left module over
$S = \mathrm{End}_{\mathbb{Z} \times \mathbb{Z}}(M)$, yet $(1, 0) \neq 0$ satisfies
$(1, 0) \le_M (1, 1)$ and is not maximal. -/
theorem cor_part1_faithful_end_counterexample :
    FaithfulSMul (Module.End (ℤ × ℤ)ᵐᵒᵖ (ℤ × ℤ)) (ℤ × ℤ) ∧
      ((1 : ℤ), (0 : ℤ)) ≠ (0 : ℤ × ℤ) ∧
      mitschLE (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (1 : ℤ)) ∧
      ¬ IsMitschMaximal (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) :=
  ⟨inferInstance, by decide, intProd_mitschLE_one_zero_one_one,
    intProd_not_isMitschMaximal_one_zero⟩

/-- Universal disproof of the faithful right-module maximality claim in `arXiv:2210.00456`:
it is false that every nonzero element of a faithful right $R$-module is maximal with respect to
`mitschLE`. -/
theorem not_faithful_right_nonzero_isMitschMaximal :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M],
      FaithfulSMul Rᵐᵒᵖ M → ∀ m : M, m ≠ 0 → IsMitschMaximal R m) := by
  intro h
  obtain ⟨hfaith, hne, _, hnmax⟩ := cor_part1_faithful_right_counterexample
  exact hnmax (h (ℤ × ℤ) (ℤ × ℤ) hfaith ((1 : ℤ), (0 : ℤ)) hne)

/-- Universal disproof of the faithful endomorphism-module maximality claim in
`arXiv:2210.00456`: it is false that every nonzero element of a module $M$ faithful over
$\mathrm{End}_R(M)$ is maximal with respect to `mitschLE`. -/
theorem not_faithful_end_nonzero_isMitschMaximal :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M],
      FaithfulSMul (Module.End Rᵐᵒᵖ M) M → ∀ m : M, m ≠ 0 → IsMitschMaximal R m) := by
  intro h
  obtain ⟨hfaith, hne, _, hnmax⟩ := cor_part1_faithful_end_counterexample
  exact hnmax (h (ℤ × ℤ) (ℤ × ℤ) hfaith ((1 : ℤ), (0 : ℤ)) hne)

/-- Sharp repair for the faithful-module maximality claim: over a domain $R$, every nonzero
element of a torsion-free right $R$-module is maximal with respect to `mitschLE`. -/
theorem isMitschMaximal_of_isDomain_of_isTorsionFree_of_ne_zero {R M : Type*}
    [Ring R] [IsDomain R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.IsTorsionFree Rᵐᵒᵖ M]
    {m : M} (hm : m ≠ 0) : IsMitschMaximal R m := by
  apply isMitschMaximal_of_rightAnnihilator_eq_bot
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [mem_rightAnnihilator_iff] at hr
  have hop : MulOpposite.op r = 0 := (smul_eq_zero.mp hr).resolve_right hm
  exact MulOpposite.op_injective hop

/-- Counterexample to the torsion-free element maximality claim in `arXiv:2210.00456`: over
$R = \mathbb{Z} \times \mathbb{Z}$, $M = R_R$ is torsion-free and no regular element annihilates
$(1, 0) \neq 0$, yet $(1, 0)$ is not maximal with respect to `mitschLE`. -/
theorem cor_part3_torsionFree_counterexample :
    Module.IsTorsionFree (ℤ × ℤ)ᵐᵒᵖ (ℤ × ℤ) ∧
      (∀ r : ℤ × ℤ, IsRegular r → MulOpposite.op r • ((1 : ℤ), (0 : ℤ)) ≠ 0) ∧
      ((1 : ℤ), (0 : ℤ)) ≠ (0 : ℤ × ℤ) ∧
      ¬ IsMitschMaximal (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) := by
  refine ⟨inferInstance, ?_, by decide, intProd_not_isMitschMaximal_one_zero⟩
  intro r hr heq
  rcases r with ⟨a, b⟩
  have ha : a = 0 := by simpa using congrArg Prod.fst heq
  subst ha
  have hmul : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), b) = ((0 : ℤ), (0 : ℤ)) * ((0 : ℤ), b) := by
    ext <;> simp
  have h10 : ((1 : ℤ), (0 : ℤ)) = ((0 : ℤ), (0 : ℤ)) := hr.right hmul
  exact one_ne_zero (congrArg Prod.fst h10)

/-- Universal disproof of the torsion-free module maximality claim in `arXiv:2210.00456`: it is
false that every nonzero element of a torsion-free right $R$-module is maximal with respect to
`mitschLE`. -/
theorem not_torsionFree_isMitschMaximal :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M],
      Module.IsTorsionFree Rᵐᵒᵖ M → ∀ m : M, m ≠ 0 → IsMitschMaximal R m) := by
  intro h
  obtain ⟨htf, _, hne, hnmax⟩ := cor_part3_torsionFree_counterexample
  exact hnmax (h (ℤ × ℤ) (ℤ × ℤ) htf ((1 : ℤ), (0 : ℤ)) hne)

/-- Universal disproof of the torsion-free element maximality claim in `arXiv:2210.00456`: it is
false that every element not annihilated by any regular ring element is maximal with respect to
`mitschLE`. -/
theorem not_regular_smul_ne_zero_isMitschMaximal :
    ¬ (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M],
      ∀ m : M, (∀ r : R, IsRegular r → MulOpposite.op r • m ≠ 0) → IsMitschMaximal R m) := by
  intro h
  obtain ⟨_, hreg, _, hnmax⟩ := cor_part3_torsionFree_counterexample
  exact hnmax (h (ℤ × ℤ) (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) hreg)

/-- Any element not annihilated by any regular element is automatically nonzero (witnessed by
$r = 1$). -/
theorem ne_zero_of_forall_isRegular_smul_ne_zero {R M : Type*} [Ring R] [AddCommGroup M]
    [Module Rᵐᵒᵖ M] {m : M} (hreg : ∀ r : R, IsRegular r → MulOpposite.op r • m ≠ 0) :
    m ≠ 0 := by
  have h1 := hreg 1 isRegular_one
  rwa [MulOpposite.op_one, one_smul] at h1

/-- First sharp repair for the torsion-free element claim: over a domain $R$, any element not
annihilated by any regular element (hence automatically nonzero) has trivial right annihilator
and is maximal with respect to `mitschLE`. -/
theorem isMitschMaximal_of_isDomain_of_regular_smul_ne_zero {R M : Type*}
    [Ring R] [IsDomain R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {m : M}
    (hreg : ∀ r : R, IsRegular r → MulOpposite.op r • m ≠ 0) :
    IsMitschMaximal R m := by
  apply isMitschMaximal_of_rightAnnihilator_eq_bot
  rw [Submodule.eq_bot_iff]
  intro r hr
  rw [mem_rightAnnihilator_iff] at hr
  by_contra hr0
  have hne : MulOpposite.op r • m ≠ 0 := hreg r (IsRegular.of_ne_zero hr0)
  exact hne hr

/-- Second sharp repair for the torsion-free element claim: over an arbitrary ring $R$, any
element $m \in M$ with trivial right annihilator $r_R(m) = 0$ is maximal with respect to
`mitschLE`. -/
theorem cor_part3_repair_rightAnnihilator {R M : Type*}
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {m : M}
    (h : rightAnnihilator R m = ⊥) : IsMitschMaximal R m :=
  isMitschMaximal_of_rightAnnihilator_eq_bot h

/-- Non-vacuity witness for the standing hypotheses of `arXiv:2210.00456`: there exist an
associative unital ring $R$, a right $R$-module $M$, and distinct nonzero elements
$m_1, m_2 \in M$ with $m_1 \le_M m_2$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module Rᵐᵒᵖ M) (m₁ m₂ : M),
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧ mitschLE R m₁ m₂ :=
  ⟨ℤ × ℤ, ℤ × ℤ, inferInstance, inferInstance, inferInstance,
    ((1 : ℤ), (0 : ℤ)), ((1 : ℤ), (1 : ℤ)),
    by decide, by decide, by decide, intProd_mitschLE_one_zero_one_one⟩

/-- Joint non-vacuity witness for all five module orders (`minusLE`, `jonesLE`, `mitschLE`,
`directSumLE`, `spaceLE`) on distinct nonzero elements of $M = (\mathbb{Z} \times \mathbb{Z})_R$
over $R = \mathbb{Z} \times \mathbb{Z}$. -/
theorem standing_orders_nonvacuous :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module Rᵐᵒᵖ M) (m₁ m₂ : M),
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧
        minusLE R m₁ m₂ ∧ jonesLE R m₁ m₂ ∧ mitschLE R m₁ m₂ ∧
        directSumLE R m₁ m₂ ∧ spaceLE R m₁ m₂ := by
  let φ : (ℤ × ℤ) →ₗ[(ℤ × ℤ)ᵐᵒᵖ] (ℤ × ℤ) :=
    { toFun := fun x ↦ (x.1, 0)
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by
        ext <;> simp [MulOpposite.smul_eq_mul_unop] }
  have hminus : minusLE (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)) ((1 : ℤ), (1 : ℤ)) := by
    refine minusLE_iff.mpr ⟨φ, ?_, ?_, rfl⟩
    · rfl
    · ext <;> simp [rankOneEnd_apply, φ, MulOpposite.smul_eq_mul_unop]
  exact ⟨ℤ × ℤ, ℤ × ℤ, inferInstance, inferInstance, inferInstance,
    ((1 : ℤ), (0 : ℤ)), ((1 : ℤ), (1 : ℤ)), by decide, by decide, by decide,
    hminus, minusLE_imp_jonesLE hminus, minusLE_imp_mitschLE hminus,
    minusLE_imp_directSumLE hminus, minusLE_imp_spaceLE hminus⟩

end MaximalityCounterexamplesAndRepairs

section NonLatticeRemark

/-- On a regular right $R$-module $M$, any upper bound of a subset $s \subseteq M$ with respect
to `mitschLE` is also an upper bound of $s$ with respect to `minusLE`. -/
theorem IsRegularModule.isUpperBound_minusLE_of_isUpperBound_mitschLE
    {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hM : IsRegularModule R M) {s : Set M} {m : M}
    (hm : m ∈ @upperBounds M (mitschPartialOrder R M).toLE s) :
    m ∈ @upperBounds M ⟨minusLE R⟩ s :=
  fun _ hx ↦ (hM.minusLE_iff_mitschLE).mpr (hm hx)

/-- On a regular right $R$-module $M$, any least upper bound of a subset $s \subseteq M$ with
respect to `mitschLE` is also a least upper bound of $s$ with respect to `minusLE`. -/
theorem IsRegularModule.isLUB_minusLE_of_isLUB_mitschLE
    {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hM : IsRegularModule R M) {s : Set M} {m : M}
    (hm : @IsLUB M (mitschPartialOrder R M).toLE s m) :
    @IsLUB M ⟨minusLE R⟩ s m := by
  refine ⟨hM.isUpperBound_minusLE_of_isUpperBound_mitschLE hm.1, fun b hb ↦ ?_⟩
  exact (hM.minusLE_iff_mitschLE).mpr
    (hm.2 fun _ hx ↦ (hM.minusLE_iff_mitschLE).mp (hb hx))

/-- On a regular right $R$-module $M$, `mitschLE` extends to a lattice structure if and only if
`minusLE` does. -/
theorem IsRegularModule.exists_lattice_mitschLE_iff_exists_lattice_minusLE
    {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hM : IsRegularModule R M) :
    (∃ L : Lattice M, ∀ x y : M, @LE.le _ L.toLE x y ↔ mitschLE R x y) ↔
      (∃ L : Lattice M, ∀ x y : M, @LE.le _ L.toLE x y ↔ minusLE R x y) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun x y ↦ (hL x y).trans hM.minusLE_iff_mitschLE.symm⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun x y ↦ (hL x y).trans hM.minusLE_iff_mitschLE⟩

/-- The right $\mathbb{Z}_2$-module $\mathbb{Z}_2^2$ (`Fin 2 → ZMod 2`) is Zelmanowitz
regular. -/
theorem isRegularModule_fin2_zmod2 : IsRegularModule (ZMod 2) (Fin 2 → ZMod 2) := by
  rw [isRegularModule_iff]
  intro v
  rw [isZelmanowitzRegular_iff]
  by_cases hv : v = 0
  · refine ⟨0, ?_⟩
    simp [hv]
  · have hex : ∃ i : Fin 2, v i ≠ 0 := by
      by_contra h
      apply hv
      ext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hvi : v i = 1 := by
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (hcases (v i)).resolve_left hi
    refine ⟨LinearMap.proj i, ?_⟩
    change MulOpposite.op (v i) • v = v
    rw [hvi, MulOpposite.op_one, one_smul]

/-- In the regular $\mathbb{Z}_2$-module $\mathbb{Z}_2^2$, the standard basis vectors
$(1, 0)$ and $(0, 1)$ have no common upper bound under `mitschLE`. -/
theorem not_exists_upperBound_mitschLE_fin2_zmod2 :
    ¬ ∃ u : Fin 2 → ZMod 2,
      mitschLE (ZMod 2) (fun i ↦ if i = 0 then (1 : ZMod 2) else 0) u ∧
        mitschLE (ZMod 2) (fun i ↦ if i = 1 then (1 : ZMod 2) else 0) u := by
  rintro ⟨u, h0, h1⟩
  obtain ⟨_, a₀, ha₀, _, _⟩ := mitschLE_iff.mp h0
  obtain ⟨_, a₁, ha₁, _, _⟩ := mitschLE_iff.mp h1
  have ha0_eq : a₀ = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases a₀ with rfl | rfl
    · have hc := congrFun ha₀ 0
      simp at hc
    · rfl
  have ha1_eq : a₁ = 1 := by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hcases a₁ with rfl | rfl
    · have hc := congrFun ha₁ 1
      simp at hc
    · rfl
  rw [ha0_eq, MulOpposite.op_one, one_smul] at ha₀
  rw [ha1_eq, MulOpposite.op_one, one_smul] at ha₁
  have hc := congrFun (ha₀.trans ha₁.symm) 0
  simp at hc

/-- Neither `mitschLE` nor `minusLE` makes the regular module $\mathbb{Z}_2^2$ a lattice. -/
theorem not_exists_lattice_mitschLE_fin2_zmod2 :
    ¬ ∃ L : Lattice (Fin 2 → ZMod 2),
      ∀ x y : Fin 2 → ZMod 2, @LE.le _ L.toLE x y ↔ mitschLE (ZMod 2) x y := by
  rintro ⟨L, hL⟩
  let _ : Lattice (Fin 2 → ZMod 2) := L
  let e₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  exact not_exists_upperBound_mitschLE_fin2_zmod2
    ⟨e₀ ⊔ e₁, (hL e₀ (e₀ ⊔ e₁)).mp le_sup_left, (hL e₁ (e₀ ⊔ e₁)).mp le_sup_right⟩

/-- The minus order `minusLE` does not form a lattice on the regular module $\mathbb{Z}_2^2$. -/
theorem not_exists_lattice_minusLE_fin2_zmod2 :
    ¬ ∃ L : Lattice (Fin 2 → ZMod 2),
      ∀ x y : Fin 2 → ZMod 2, @LE.le _ L.toLE x y ↔ minusLE (ZMod 2) x y :=
  fun h ↦ not_exists_lattice_mitschLE_fin2_zmod2
    (isRegularModule_fin2_zmod2.exists_lattice_mitschLE_iff_exists_lattice_minusLE.mpr h)

end NonLatticeRemark

end Papers.arxiv_2210_00456
