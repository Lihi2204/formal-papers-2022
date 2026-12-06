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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2210_00456.BasicProperties

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Projection

/-!
# Comparisons Between the Mitsch Order and Related Module Orders

Formalization of Section 3 of *The Natural partial order on modules* (`arXiv:2210.00456`),
establishing implications, conditional equivalences, and separation counterexamples among the
minus order (`minusLE`), Jones order (`jonesLE`), Mitsch order (`mitschLE`), direct sum order
(`directSumLE`), and space pre-order (`spaceLE`) on right $R$-modules, proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2210_00456.minusLE_imp_mitschLE`,
  `Papers.arxiv_2210_00456.IsZelmanowitzRegular.minusLE_of_mitschLE`,
  `Papers.arxiv_2210_00456.IsRegularModule.mitschLE_imp_minusLE`,
  `Papers.arxiv_2210_00456.IsRegularModule.minusLE_iff_mitschLE`: the minus order implies the
  Mitsch order, and they coincide for Zelmanowitz-regular elements and regular modules.
- `Papers.arxiv_2210_00456.instSMulIntOpZMod`,
  `Papers.arxiv_2210_00456.instModuleIntOpZMod`,
  `Papers.arxiv_2210_00456.linearMap_zmod_int_eq_zero`,
  `Papers.arxiv_2210_00456.not_isRegularModule_zmod12`,
  `Papers.arxiv_2210_00456.mitschLE_zmod12_six_two`,
  `Papers.arxiv_2210_00456.not_minusLE_zmod12_six_two`: separation on $\mathbb{Z}_{12}$ showing
  that `mitschLE` does not imply `minusLE` in general.
- `Papers.arxiv_2210_00456.jonesLE_imp_mitschLE`,
  `Papers.arxiv_2210_00456.mitJonRing_mitschLE`,
  `Papers.arxiv_2210_00456.mitJonRing_not_jonesLE`: the Jones order implies the Mitsch order,
  separated by the monoid algebra $\mathbb{Z}_2[C^1]$ (`MitJonRing`) with trivial idempotents.
- `Papers.arxiv_2210_00456.mitschLE_imp_jonesLE_of_annihilators`,
  `Papers.arxiv_2210_00456.IsZelmanowitzRegular.mitschLE_imp_jonesLE`: sufficient
  annihilator and regularity conditions forcing `mitschLE` to imply `jonesLE`.
- `Papers.arxiv_2210_00456.mitschLE_imp_directSumLE`,
  `Papers.arxiv_2210_00456.directSumLE_imp_mitschLE_of_regular`,
  `Papers.arxiv_2210_00456.IsRegularModule.mitschLE_iff_directSumLE`,
  `Papers.arxiv_2210_00456.subringU3`, `Papers.arxiv_2210_00456.u3Ex_directSumLE`,
  `Papers.arxiv_2210_00456.u3Ex_not_mitschLE`: the Mitsch order implies the direct sum order,
  coinciding when regular and separated by a subring of $U_3(F)$.
- `Papers.arxiv_2210_00456.mitschLE_imp_spaceLE`,
  `Papers.arxiv_2210_00456.evenOffDiagSubring`,
  `Papers.arxiv_2210_00456.evenOffDiagEx_spaceLE`,
  `Papers.arxiv_2210_00456.evenOffDiagEx_not_mitschLE`: the Mitsch order implies the space
  pre-order, separated by $2 \times 2$ integer matrices with even off-diagonal entries.
- `Papers.arxiv_2210_00456.minusLE_imp_jonesLE`,
  `Papers.arxiv_2210_00456.jonesLE_zmod_self`,
  `Papers.arxiv_2210_00456.not_minusLE_zmod_self`,
  `Papers.arxiv_2210_00456.jonesLE_imp_directSumLE`,
  `Papers.arxiv_2210_00456.jonesLE_imp_spaceLE`,
  `Papers.arxiv_2210_00456.minusLE_imp_directSumLE`,
  `Papers.arxiv_2210_00456.minusLE_imp_spaceLE`: the minus order implies the Jones order
  (separated by nonzero elements of $\mathbb{Z}_n$) and composed Section 1 diagram implications.

## Source correspondence

- `main.tex`:
  - Section 3 (`Proposition 3.1`, `lines 391-400`): `minusLE_imp_mitschLE`,
    `IsZelmanowitzRegular.minusLE_of_mitschLE`, `IsRegularModule.mitschLE_imp_minusLE`,
    `IsRegularModule.minusLE_iff_mitschLE`.
  - Section 3 (`Example 3.2`, `lines 405-412`): `instSMulIntOpZMod`,
    `instModuleIntOpZMod`, `op_smul_zmod_eq`, `linearMap_zmod_int_eq_zero`,
    `not_isRegularModule_zmod`, `not_isRegularModule_zmod12`, `mitschLE_zmod12_six_two`,
    `not_minusLE_zmod12_six_two`, `exists_mitschLE_not_minusLE`.
  - Section 3 (`Proposition 3.3`, `lines 421-427`): `jonesLE_imp_mitschLE`.
  - Section 3 (`Example 3.4`, `lines 432-447`): `mitJonRing_mitschLE`,
    `mitJonRing_not_jonesLE`, `exists_mitschLE_not_jonesLE`.
  - Section 3 (`Theorem 3.5`, `lines 452-460`):
    `mitschLE_imp_jonesLE_of_annihilators`, `IsZelmanowitzRegular.mitschLE_imp_jonesLE`.
  - Section 3 (`Proposition 3.6`, `lines 466-472`): `mitschLE_imp_directSumLE`,
    `directSumLE_imp_mitschLE_of_regular`, `IsRegularModule.directSumLE_imp_mitschLE`,
    `IsRegularModule.mitschLE_iff_directSumLE`.
  - Section 3 (`Example 3.7`, `lines 476-480`): `subringU3`, `u3ExM₁`, `u3ExM₂`,
    `u3Ex_directSumLE`, `u3Ex_not_mitschLE`, `exists_directSumLE_not_mitschLE`.
  - Section 3 (`Proposition 3.8`, `lines 489-495`): `mitschLE_imp_spaceLE`.
  - Section 3 (`Example 3.9`, `lines 501-523`): `evenOffDiagSubring`, `evenOffDiagExM₁`,
    `evenOffDiagExM₂`, `evenOffDiagExA`, `evenOffDiagExF`, `evenOffDiagEx_spaceLE`,
    `evenOffDiagEx_not_mitschLE`, `exists_spaceLE_not_mitschLE`.
  - Section 3 (`Proposition 3.10`, `lines 532-540`): `minusLE_imp_jonesLE`.
  - Section 3 (`Example 3.11`, `lines 543-546`): `jonesLE_zmod_self`, `not_minusLE_zmod_self`,
    `exists_jonesLE_not_minusLE`.
  - Section 1 & Section 3 diagram implications: `jonesLE_imp_directSumLE`,
    `jonesLE_imp_spaceLE`, `minusLE_imp_directSumLE`, `minusLE_imp_spaceLE`.

## Formalization notes

In Example 3.4 (`main.tex:432-447`), `MitJonRing` uses the unital semigroup ring
$\mathbb{Z}_2[C^1]$ (`WithOne MitJonSemigroup`) to conform to the paper's standing unital-ring
convention (`main.tex:73`) and the statement (`main.tex:446`) that the trivial idempotents of $R$
are $\{0, 1\}$.
-/

public section

namespace Papers.arxiv_2210_00456

section MinusVsMitsch

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The minus order implies the Mitsch order on any right $R$-module $M$: if $m_1 \le^- m_2$,
then $m_1 \le_M m_2$. -/
theorem minusLE_imp_mitschLE {m₁ m₂ : M} (h : minusLE R m₁ m₂) : mitschLE R m₁ m₂ := by
  obtain ⟨φ, hm₁φ, hrank, hφeq⟩ := minusLE_iff.mp h
  refine mitschLE_iff.mpr ⟨rankOneEnd m₁ φ, φ m₁, ?_, ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hrank m₁
    rw [rankOneEnd_apply, rankOneEnd_apply] at h1
    exact hm₁φ.symm.trans h1
  · rw [rankOneEnd_apply, ← hφeq]
    exact hm₁φ.symm
  · rw [rankOneEnd_apply]
    exact hm₁φ.symm

/-- If $m_1 \in M$ is Zelmanowitz regular and $m_1 \le_M m_2$, then $m_1 \le^- m_2$. -/
theorem IsZelmanowitzRegular.minusLE_of_mitschLE {m₁ m₂ : M}
    (hm₁ : IsZelmanowitzRegular R m₁) (h : mitschLE R m₁ m₂) : minusLE R m₁ m₂ := by
  obtain ⟨ψ, hψ⟩ := isZelmanowitzRegular_iff.mp hm₁
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f, hm₁a⟩ := mitschLE_iff_both.mp h
  let φ : M →ₗ[Rᵐᵒᵖ] R := (a • ψ).comp f
  refine minusLE_iff.mpr ⟨φ, ?_, ?_, ?_⟩
  · change MulOpposite.op (a * ψ (f m₁)) • m₁ = m₁
    rw [← hm₁f, MulOpposite.op_mul, mul_smul, ← hm₁a, hψ]
  · ext x
    rw [rankOneEnd_apply, rankOneEnd_apply]
    change MulOpposite.op (a * ψ (f x)) • m₁ = MulOpposite.op (a * ψ (f x)) • m₂
    rw [MulOpposite.op_mul, mul_smul, mul_smul, ← hm₁a, ← hm₂a]
  · change a * ψ (f m₁) = a * ψ (f m₂)
    rw [← hm₁f, ← hm₂f]

/-- On a regular right $R$-module $M$, the Mitsch order implies the minus order. -/
theorem IsRegularModule.mitschLE_imp_minusLE {m₁ m₂ : M}
    (hM : IsRegularModule R M) (h : mitschLE R m₁ m₂) : minusLE R m₁ m₂ :=
  (isRegularModule_iff R M |>.mp hM m₁).minusLE_of_mitschLE h

/-- On a regular right $R$-module $M$, the minus order and the Mitsch order coincide. -/
theorem IsRegularModule.minusLE_iff_mitschLE {m₁ m₂ : M} (hM : IsRegularModule R M) :
    minusLE R m₁ m₂ ↔ mitschLE R m₁ m₂ :=
  ⟨minusLE_imp_mitschLE, hM.mitschLE_imp_minusLE⟩

end MinusVsMitsch

section MitschMinusCounterexample

/-- Scoped right $\mathbb{Z}$-scalar action on `ZMod n` defined via integer `zsmul`. -/
scoped instance instSMulIntOpZMod (n : ℕ) : SMul ℤᵐᵒᵖ (ZMod n) where
  smul k x := k.unop • x

/-- Scoped right $\mathbb{Z}$-module structure on `ZMod n`. -/
scoped instance instModuleIntOpZMod (n : ℕ) : Module ℤᵐᵒᵖ (ZMod n) where
  smul k x := k.unop • x
  one_smul x := one_smul ℤ x
  mul_smul r s x := by
    change (s.unop * r.unop) • x = r.unop • (s.unop • x)
    rw [mul_comm, mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r x y := smul_add r.unop x y
  add_smul r s x := add_smul r.unop s.unop x
  zero_smul x := zero_smul ℤ x

/-- Evaluation of the scoped right $\mathbb{Z}$-action on `ZMod n`. -/
@[simp]
theorem op_smul_zmod_eq (n : ℕ) (k : ℤ) (x : ZMod n) :
    MulOpposite.op k • x = k • x := rfl

/-- For every nonzero $n : \mathbb{N}$, the dual module
$(\mathbb{Z}_n)^* = \mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}_n, \mathbb{Z})$ is trivial. -/
theorem linearMap_zmod_int_eq_zero {n : ℕ} [NeZero n] (φ : ZMod n →ₗ[ℤᵐᵒᵖ] ℤ) : φ = 0 := by
  ext x
  have h1 : MulOpposite.op (n : ℤ) • x = 0 := by
    rw [op_smul_zmod_eq, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h2 : φ (MulOpposite.op (n : ℤ) • x) = MulOpposite.op (n : ℤ) • φ x :=
    map_smul φ (MulOpposite.op (n : ℤ)) x
  rw [h1, map_zero] at h2
  have hmul : φ x * (n : ℤ) = 0 := h2.symm
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
  exact (mul_eq_zero.mp hmul).resolve_right hn

/-- For every $n > 1$, the right $\mathbb{Z}$-module $\mathbb{Z}_n$ is not Zelmanowitz regular. -/
theorem not_isRegularModule_zmod {n : ℕ} [NeZero n] [Nontrivial (ZMod n)] :
    ¬ IsRegularModule ℤ (ZMod n) := by
  intro hM
  obtain ⟨φ, hφ⟩ := isZelmanowitzRegular_iff.mp (isRegularModule_iff ℤ (ZMod n) |>.mp hM 1)
  rw [linearMap_zmod_int_eq_zero φ, LinearMap.zero_apply, MulOpposite.op_zero, zero_smul] at hφ
  exact zero_ne_one hφ

/-- The right $\mathbb{Z}$-module $\mathbb{Z}_{12}$ is not Zelmanowitz regular. -/
theorem not_isRegularModule_zmod12 : ¬ IsRegularModule ℤ (ZMod 12) := by
  have : Nontrivial (ZMod 12) := ⟨⟨0, 1, by decide⟩⟩
  exact not_isRegularModule_zmod

/-- In $\mathbb{Z}_{12}$ as a right $\mathbb{Z}$-module, $\bar{6} \le_M \bar{2}$ via $a = 3$ and
$f(x) = 3 x$. -/
theorem mitschLE_zmod12_six_two : mitschLE ℤ (6 : ZMod 12) (2 : ZMod 12) := by
  refine mitschLE_iff.mpr ⟨(3 : ℤ) • LinearMap.id, 3, ?_, ?_, ?_⟩
  · rw [op_smul_zmod_eq]; decide
  · change (3 : ℤ) • (2 : ZMod 12) = 6; decide
  · change (3 : ℤ) • (6 : ZMod 12) = 6; decide

/-- In $\mathbb{Z}_{12}$ as a right $\mathbb{Z}$-module, $\bar{6} \not\le^- \bar{2}$. -/
theorem not_minusLE_zmod12_six_two : ¬ minusLE ℤ (6 : ZMod 12) (2 : ZMod 12) := by
  intro h
  obtain ⟨φ, hφ, _, _⟩ := minusLE_iff.mp h
  rw [linearMap_zmod_int_eq_zero φ, LinearMap.zero_apply, MulOpposite.op_zero, zero_smul] at hφ
  exact absurd hφ (by decide)

/-- Separation witness showing that `mitschLE` does not imply `minusLE` in general. -/
theorem exists_mitschLE_not_minusLE :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module Rᵐᵒᵖ M) (m₁ m₂ : M),
      mitschLE R m₁ m₂ ∧ ¬ minusLE R m₁ m₂ :=
  ⟨ℤ, ZMod 12, inferInstance, inferInstance, instModuleIntOpZMod 12, 6, 2,
    mitschLE_zmod12_six_two, not_minusLE_zmod12_six_two⟩

end MitschMinusCounterexample

section JonesVsMitsch

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The Jones order implies the Mitsch order on any right $R$-module $M$: if $m_1 \le_J m_2$,
then $m_1 \le_M m_2$. -/
theorem jonesLE_imp_mitschLE {m₁ m₂ : M} (h : jonesLE R m₁ m₂) : mitschLE R m₁ m₂ := by
  obtain ⟨f, a, hf, _, hm₂a, hm₂f⟩ := jonesLE_iff.mp h
  refine mitschLE_iff.mpr ⟨f, a, hm₂a, hm₂f, ?_⟩
  calc
    m₁ = f m₂ := hm₂f
    _ = (f * f) m₂ := by rw [hf.eq]
    _ = f (f m₂) := rfl
    _ = f m₁ := by rw [← hm₂f]

end JonesVsMitsch

section MitJonCounterexample

/-- In the regular right module over `MitJonRing`, the basis element $a$ lies below $b$ in the
Mitsch order: $a \le_M b$ witnessed by $c$. -/
theorem mitJonRing_mitschLE :
    mitschLE MitJonRing
      (MonoidAlgebra.single (mitJonA : WithOne MitJonSemigroup) (1 : ZMod 2))
      (MonoidAlgebra.single (mitJonB : WithOne MitJonSemigroup) (1 : ZMod 2)) := by
  let A : MitJonRing := MonoidAlgebra.single (mitJonA : WithOne MitJonSemigroup) (1 : ZMod 2)
  let B : MitJonRing := MonoidAlgebra.single (mitJonB : WithOne MitJonSemigroup) (1 : ZMod 2)
  let C : MitJonRing := MonoidAlgebra.single (mitJonC : WithOne MitJonSemigroup) (1 : ZMod 2)
  refine mitschLE_iff.mpr ⟨(endOpSelfRingEquiv MitJonRing).symm C, C, ?_, ?_, ?_⟩
  · change A = B * C
    rw [MonoidAlgebra.single_mul_single, one_mul, ← WithOne.coe_mul, mul_comm mitJonB mitJonC,
      mitJonC_mul_mitJonB]
  · rw [endOpSelfRingEquiv_symm_apply]
    change A = C * B
    rw [MonoidAlgebra.single_mul_single, one_mul, ← WithOne.coe_mul, mitJonC_mul_mitJonB]
  · rw [endOpSelfRingEquiv_symm_apply]
    change A = C * A
    rw [MonoidAlgebra.single_mul_single, one_mul, ← WithOne.coe_mul, mul_comm mitJonC mitJonA,
      mitJonA_mul_mitJonC]

/-- In the regular right module over `MitJonRing`, $a \not\le_J b$ because `MitJonRing` has only
the trivial idempotents $0$ and $1$. -/
theorem mitJonRing_not_jonesLE :
    ¬ jonesLE MitJonRing
      (MonoidAlgebra.single (mitJonA : WithOne MitJonSemigroup) (1 : ZMod 2))
      (MonoidAlgebra.single (mitJonB : WithOne MitJonSemigroup) (1 : ZMod 2)) := by
  intro h
  obtain ⟨_, r, _, hr, hm₂r, _⟩ := jonesLE_iff.mp h
  change MonoidAlgebra.single (mitJonA : WithOne MitJonSemigroup) (1 : ZMod 2) =
    MonoidAlgebra.single (mitJonB : WithOne MitJonSemigroup) (1 : ZMod 2) * r at hm₂r
  rcases mitJonRing_isIdempotentElem_iff.mp hr with rfl | rfl
  · rw [mul_zero] at hm₂r
    have hcoeff := congrArg (fun x : MitJonRing ↦ x.coeff (mitJonA : WithOne MitJonSemigroup)) hm₂r
    simp at hcoeff
  · rw [mul_one] at hm₂r
    have hcoeff := congrArg (fun x : MitJonRing ↦ x.coeff (mitJonA : WithOne MitJonSemigroup)) hm₂r
    simp [MonoidAlgebra.coeff_single] at hcoeff

/-- Separation witness showing that `mitschLE` does not imply `jonesLE` in general. -/
theorem exists_mitschLE_not_jonesLE :
    ∃ (R : Type) (_ : Ring R) (m₁ m₂ : R), mitschLE R m₁ m₂ ∧ ¬ jonesLE R m₁ m₂ :=
  ⟨MitJonRing, inferInstance,
    MonoidAlgebra.single (mitJonA : WithOne MitJonSemigroup) (1 : ZMod 2),
    MonoidAlgebra.single (mitJonB : WithOne MitJonSemigroup) (1 : ZMod 2),
    mitJonRing_mitschLE, mitJonRing_not_jonesLE⟩

end MitJonCounterexample

section MitschToJones

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- If $m_1 \le_M m_2$ and $r_R(m_2) = 0$ and $l_S(m_2) = 0$, then $m_1 \le_J m_2$. -/
theorem mitschLE_imp_jonesLE_of_annihilators {m₁ m₂ : M} (h : mitschLE R m₁ m₂)
    (hr : rightAnnihilator R m₂ = ⊥) (hl : leftAnnihilator R m₂ = ⊥) :
    jonesLE R m₁ m₂ := by
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f, hm₁a⟩ := mitschLE_iff_both.mp h
  have hf_mem : f - f * f ∈ leftAnnihilator R m₂ := by
    rw [mem_leftAnnihilator_iff, LinearMap.sub_apply, _root_.mul_apply_eq_comp, ← hm₂f, ← hm₁f,
      sub_self]
  rw [hl, Submodule.mem_bot, sub_eq_zero] at hf_mem
  have ha_mem : a - a * a ∈ rightAnnihilator R m₂ := by
    rw [mem_rightAnnihilator_iff, MulOpposite.op_sub, sub_smul, MulOpposite.op_mul, mul_smul,
      ← hm₂a, ← hm₁a, sub_self]
  rw [hr, Submodule.mem_bot, sub_eq_zero] at ha_mem
  exact jonesLE_iff.mpr ⟨f, a, hf_mem.symm, ha_mem.symm, hm₂a, hm₂f⟩

/-- If $m_1 \le_M m_2$ and $m_1$ is Zelmanowitz regular, then $m_1 \le_J m_2$. -/
theorem IsZelmanowitzRegular.mitschLE_imp_jonesLE {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂) (hm₁ : IsZelmanowitzRegular R m₁) : jonesLE R m₁ m₂ := by
  obtain ⟨s, r, hm₂r, hm₂s, hm₁s, hm₁r⟩ := mitschLE_iff_both.mp h
  obtain ⟨φ, hφ⟩ := isZelmanowitzRegular_iff.mp hm₁
  let e : R := r * φ m₁
  let f : Module.End Rᵐᵒᵖ M := rankOneEnd m₁ φ * s
  have hφm₁_r : φ m₁ * r = φ m₁ := by
    calc
      φ m₁ * r = MulOpposite.op r • φ m₁ := rfl
      _ = φ (MulOpposite.op r • m₁) := (map_smul φ (MulOpposite.op r) m₁).symm
      _ = φ m₁ := by rw [← hm₁r]
  have hφm₁_sq : φ m₁ * φ m₁ = φ m₁ := by
    calc
      φ m₁ * φ m₁ = MulOpposite.op (φ m₁) • φ m₁ := rfl
      _ = φ (MulOpposite.op (φ m₁) • m₁) := (map_smul φ (MulOpposite.op (φ m₁)) m₁).symm
      _ = φ m₁ := by rw [hφ]
  have he : IsIdempotentElem e := by
    change (r * φ m₁) * (r * φ m₁) = r * φ m₁
    calc
      (r * φ m₁) * (r * φ m₁) = r * (φ m₁ * r) * φ m₁ := by simp only [mul_assoc]
      _ = r * φ m₁ * φ m₁ := by rw [hφm₁_r]
      _ = r * (φ m₁ * φ m₁) := mul_assoc _ _ _
      _ = r * φ m₁ := by rw [hφm₁_sq]
  have hf : IsIdempotentElem f := by
    ext x
    change (rankOneEnd m₁ φ * s) ((rankOneEnd m₁ φ * s) x) = (rankOneEnd m₁ φ * s) x
    simp only [_root_.mul_apply_eq_comp, rankOneEnd_apply]
    rw [map_smul, ← hm₁s, map_smul]
    change MulOpposite.op (MulOpposite.op (φ (s x)) • φ m₁) • m₁ =
      MulOpposite.op (φ (s x)) • m₁
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, MulOpposite.op_mul, mul_smul, hφ]
  refine jonesLE_iff.mpr ⟨f, e, hf, he, ?_, ?_⟩
  · change m₁ = MulOpposite.op (r * φ m₁) • m₂
    rw [MulOpposite.op_mul, mul_smul, ← hm₂r, hφ]
  · change m₁ = rankOneEnd m₁ φ (s m₂)
    rw [← hm₂s, rankOneEnd_apply, hφ]

end MitschToJones

section MitschVsDirectSum

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The Mitsch order implies the direct sum order on any right $R$-module $M$: if
$m_1 \le_M m_2$, then $m_1 \le^\oplus m_2$. -/
theorem mitschLE_imp_directSumLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) : directSumLE R m₁ m₂ := by
  obtain ⟨f, _, _, hm₂f, hm₁f⟩ := mitschLE_iff.mp h
  rw [directSumLE_iff]
  constructor
  · apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      have hm₁ : m₁ ∈ Submodule.span Rᵐᵒᵖ ({m₁} : Set M) := Submodule.subset_span rfl
      have hdiff : m₂ - m₁ ∈ Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M) := Submodule.subset_span rfl
      simpa only [add_sub_cancel] using Submodule.add_mem_sup hm₁ hdiff
    · refine sup_le (span_right_le_of_mitschLE h) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.sub_mem _ (Submodule.subset_span rfl)
        (span_right_le_of_mitschLE h (Submodule.subset_span rfl))
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx₂
    have hfx₁ : f (b • m₁) = b • m₁ := by rw [map_smul, ← hm₁f]
    have hfx₂ : f (b • m₁) = 0 := by
      rw [← hc, map_smul, map_sub, ← hm₂f, ← hm₁f, sub_self, smul_zero]
    exact hfx₁.symm.trans hfx₂

/-- If $m_2 \in M$ is Zelmanowitz regular and $m_1 \le^\oplus m_2$, then $m_1 \le_M m_2$. -/
theorem directSumLE_imp_mitschLE_of_regular {m₁ m₂ : M}
    (hm₂ : IsZelmanowitzRegular R m₂) (h : directSumLE R m₁ m₂) : mitschLE R m₁ m₂ := by
  obtain ⟨χ, hχ⟩ := isZelmanowitzRegular_iff.mp hm₂
  obtain ⟨hspan, hdisj⟩ := directSumLE_iff.mp h
  let C : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ ({m₂} : Set M)
  let A' : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ ({m₁} : Set M)
  let B' : Submodule Rᵐᵒᵖ M := Submodule.span Rᵐᵒᵖ ({m₂ - m₁} : Set M)
  have hAC : A' ≤ C := by dsimp only [A', C]; rw [hspan]; exact le_sup_left
  have hBC : B' ≤ C := by dsimp only [B', C]; rw [hspan]; exact le_sup_right
  have hm₁C : m₁ ∈ C := hAC (Submodule.subset_span rfl)
  have hm₂C : m₂ ∈ C := Submodule.subset_span rfl
  have hdiffC : m₂ - m₁ ∈ C := hBC (Submodule.subset_span rfl)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm₁C
  let e₂ : Module.End Rᵐᵒᵖ M := rankOneEnd m₂ χ
  have he₂_mem : ∀ x : M, e₂ x ∈ C := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    exact ⟨MulOpposite.op (χ x), rfl⟩
  let e₂C : M →ₗ[Rᵐᵒᵖ] C := LinearMap.codRestrict C e₂ he₂_mem
  have he₂_m₂ : e₂ m₂ = m₂ := by rw [rankOneEnd_apply]; exact hχ
  have he₂C_m₂ : e₂C m₂ = ⟨m₂, hm₂C⟩ := Subtype.ext he₂_m₂
  have he₂_m₁ : e₂ m₁ = m₁ := by
    calc
      e₂ m₁ = e₂ (a • m₂) := by rw [ha]
      _ = a • e₂ m₂ := map_smul e₂ a m₂
      _ = a • m₂ := by rw [he₂_m₂]
      _ = m₁ := ha
  have he₂C_m₁ : e₂C m₁ = ⟨m₁, hm₁C⟩ := Subtype.ext he₂_m₁
  let A₀ : Submodule Rᵐᵒᵖ C := A'.comap C.subtype
  let B₀ : Submodule Rᵐᵒᵖ C := B'.comap C.subtype
  have hAB : IsCompl A₀ B₀ := by
    constructor
    · rw [disjoint_iff_inf_le]
      rintro ⟨x, hxC⟩ ⟨hxA, hxB⟩
      change x ∈ A' at hxA
      change x ∈ B' at hxB
      have hbot : x ∈ (⊥ : Submodule Rᵐᵒᵖ M) := hdisj.le_bot ⟨hxA, hxB⟩
      rw [Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    · rw [codisjoint_iff_le_sup]
      rintro ⟨x, hxC⟩ _
      have hx_sup : x ∈ A' ⊔ B' := hspan ▸ hxC
      obtain ⟨u, huA, v, hvB, huv⟩ := Submodule.mem_sup.mp hx_sup
      rw [Submodule.mem_sup]
      refine ⟨⟨u, hAC huA⟩, huA, ⟨v, hBC hvB⟩, hvB, Subtype.ext huv⟩
  let p : Module.End Rᵐᵒᵖ C := A₀.subtype ∘ₗ A₀.projectionOnto B₀ hAB
  have hp_m₁ : p ⟨m₁, hm₁C⟩ = ⟨m₁, hm₁C⟩ := by
    have hm₁A : (⟨m₁, hm₁C⟩ : C) ∈ A₀ := Submodule.subset_span rfl
    change (A₀.projectionOnto B₀ hAB ⟨m₁, hm₁C⟩ : C) = ⟨m₁, hm₁C⟩
    rw [Submodule.projectionOnto_apply_of_mem_left hAB hm₁A]
  have hp_diff : p ⟨m₂ - m₁, hdiffC⟩ = 0 := by
    have hdiffB : (⟨m₂ - m₁, hdiffC⟩ : C) ∈ B₀ := Submodule.subset_span rfl
    change (A₀.projectionOnto B₀ hAB ⟨m₂ - m₁, hdiffC⟩ : C) = 0
    rw [Submodule.projectionOnto_apply_of_mem_right hAB hdiffB, ZeroMemClass.coe_zero]
  have hm₂_split : (⟨m₂, hm₂C⟩ : C) = ⟨m₁, hm₁C⟩ + ⟨m₂ - m₁, hdiffC⟩ :=
    Subtype.ext (add_sub_cancel m₁ m₂).symm
  let f : Module.End Rᵐᵒᵖ M := C.subtype ∘ₗ p ∘ₗ e₂C
  refine mitschLE_iff.mpr ⟨f, a.unop, ?_, ?_, ?_⟩
  · simpa only [MulOpposite.op_unop] using ha.symm
  · change m₁ = C.subtype (p (e₂C m₂))
    rw [he₂C_m₂, hm₂_split, map_add, hp_m₁, hp_diff, add_zero]
    rfl
  · change m₁ = C.subtype (p (e₂C m₁))
    rw [he₂C_m₁, hp_m₁]
    rfl

/-- On a regular right $R$-module $M$, the direct sum order implies the Mitsch order. -/
theorem IsRegularModule.directSumLE_imp_mitschLE {m₁ m₂ : M}
    (hM : IsRegularModule R M) (h : directSumLE R m₁ m₂) : mitschLE R m₁ m₂ :=
  directSumLE_imp_mitschLE_of_regular (isRegularModule_iff R M |>.mp hM m₂) h

/-- On a regular right $R$-module $M$, the Mitsch order and the direct sum order coincide. -/
theorem IsRegularModule.mitschLE_iff_directSumLE {m₁ m₂ : M} (hM : IsRegularModule R M) :
    mitschLE R m₁ m₂ ↔ directSumLE R m₁ m₂ :=
  ⟨mitschLE_imp_directSumLE, hM.directSumLE_imp_mitschLE⟩

end MitschVsDirectSum

section DirectSumCounterexample

/-- The subring of $3 \times 3$ upper triangular matrices over a field $F$ whose $(0, 1)$ entry
vanishes. -/
@[expose]
def subringU3 (F : Type*) [Field F] : Subring (Matrix (Fin 3) (Fin 3) F) where
  carrier := {A | A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
    by simp [ha.2.2.1, hb.2.2.1], by simp [ha.2.2.2, hb.2.2.2]⟩
  neg_mem' ha := ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2.1], by simp [ha.2.2.2]⟩
  mul_mem' ha hb := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
    · rw [hb.1, ha.1, hb.2.2.2]; ring
    · rw [ha.2.1, hb.2.1, hb.2.2.1]; ring
    · rw [ha.2.2.1, ha.2.2.2, hb.2.2.1]; ring
    · rw [ha.2.2.1, hb.1, ha.2.2.2, hb.2.2.2]; ring

/-- Membership characterization for `subringU3 F`. -/
@[simp]
theorem mem_subringU3_iff {F : Type*} [Field F] {A : Matrix (Fin 3) (Fin 3) F} :
    A ∈ subringU3 F ↔ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 2 1 = 0 := Iff.rfl

/-- The matrix $m_1 = E_{02} + E_{12} \in \mathrm{subringU3}(F)$. -/
@[expose]
def u3ExM₁ (F : Type*) [Field F] : subringU3 F :=
  ⟨Matrix.of (fun i j : Fin 3 ↦ match i, j with
    | 0, 2 => 1
    | 1, 2 => 1
    | _, _ => 0), ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The matrix $m_2 = E_{02} + E_{11} + E_{12} \in \mathrm{subringU3}(F)$. -/
@[expose]
def u3ExM₂ (F : Type*) [Field F] : subringU3 F :=
  ⟨Matrix.of (fun i j : Fin 3 ↦ match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0), ⟨rfl, rfl, rfl, rfl⟩⟩

private def u3ExE₃₃ (F : Type*) [Field F] : subringU3 F :=
  ⟨Matrix.of (fun i j : Fin 3 ↦ match i, j with
    | 2, 2 => 1
    | _, _ => 0), ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem u3ExM₂_mul_e₃₃ (F : Type*) [Field F] :
    u3ExM₂ F * u3ExE₃₃ F = u3ExM₁ F := by
  ext i j
  change ((u3ExM₂ F : Matrix (Fin 3) (Fin 3) F) * (u3ExE₃₃ F : Matrix (Fin 3) (Fin 3) F)) i j =
    (u3ExM₁ F : Matrix (Fin 3) (Fin 3) F) i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [u3ExM₁, u3ExM₂, u3ExE₃₃]

/-- In `subringU3 F`, $m_1 \le^\oplus m_2$. -/
theorem u3Ex_directSumLE (F : Type*) [Field F] :
    directSumLE (subringU3 F) (u3ExM₁ F) (u3ExM₂ F) := by
  rw [directSumLE_iff]
  have hm₁_mem :
      u3ExM₁ F ∈ Submodule.span (subringU3 F)ᵐᵒᵖ ({u3ExM₂ F} : Set (subringU3 F)) := by
    rw [Submodule.mem_span_singleton]
    refine ⟨MulOpposite.op (u3ExE₃₃ F), ?_⟩
    exact u3ExM₂_mul_e₃₃ F
  constructor
  · apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      have h1 :
          u3ExM₁ F ∈ Submodule.span (subringU3 F)ᵐᵒᵖ ({u3ExM₁ F} : Set (subringU3 F)) :=
        Submodule.subset_span rfl
      have h2 : u3ExM₂ F - u3ExM₁ F ∈
          Submodule.span (subringU3 F)ᵐᵒᵖ ({u3ExM₂ F - u3ExM₁ F} : Set (subringU3 F)) :=
        Submodule.subset_span rfl
      simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
    · refine sup_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hm₁_mem) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.sub_mem _ (Submodule.subset_span rfl) hm₁_mem
  · rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hx₂
    have hrow0 : ((MulOpposite.op r.unop • u3ExM₁ F : subringU3 F) :
        Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by
      have hs02 := congrArg (fun M : subringU3 F ↦ (M : Matrix (Fin 3) (Fin 3) F) 0 2) hs
      change ((u3ExM₂ F - u3ExM₁ F : subringU3 F) * s.unop : subringU3 F).1 0 2 = _ at hs02
      rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_three] at hs02
      have hz0 : ((u3ExM₂ F - u3ExM₁ F : subringU3 F) : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 := by
        simp [u3ExM₁, u3ExM₂]
      have hz1 : ((u3ExM₂ F - u3ExM₁ F : subringU3 F) : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 := by
        simp [u3ExM₁, u3ExM₂]
      have hz2 : ((u3ExM₂ F - u3ExM₁ F : subringU3 F) : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by
        simp [u3ExM₁, u3ExM₂]
      rw [hz0, hz1, hz2] at hs02
      simpa using hs02.symm
    have hr22 : (r.unop : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 := by
      change ((u3ExM₁ F * r.unop : subringU3 F) : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 at hrow0
      rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_three] at hrow0
      simpa [u3ExM₁] using hrow0
    have hr20 : (r.unop : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 := r.unop.2.2.2.1
    have hr21 : (r.unop : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 := r.unop.2.2.2.2
    ext i j
    change ((u3ExM₁ F * r.unop : subringU3 F) : Matrix (Fin 3) (Fin 3) F) i j = 0
    rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [u3ExM₁, hr20, hr21, hr22]

/-- In `subringU3 F`, $m_1 \not\le_M m_2$. -/
theorem u3Ex_not_mitschLE (F : Type*) [Field F] :
    ¬ mitschLE (subringU3 F) (u3ExM₁ F) (u3ExM₂ F) := by
  intro h
  obtain ⟨f, _, hfm₂, _, _⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  have e11 : (f * u3ExM₂ F : subringU3 F).1 1 1 = (u3ExM₁ F).1 1 1 :=
    congrArg (fun M : subringU3 F ↦ M.1 1 1) hfm₂.symm
  have e12 : (f * u3ExM₂ F : subringU3 F).1 1 2 = (u3ExM₁ F).1 1 2 :=
    congrArg (fun M : subringU3 F ↦ M.1 1 2) hfm₂.symm
  rw [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_three] at e11 e12
  have hf10 : f.1 1 0 = 0 := f.2.2.1
  have hf11 : f.1 1 1 = 0 := by
    simpa [u3ExM₁, u3ExM₂] using e11
  simp only [u3ExM₁, u3ExM₂, Matrix.of_apply, hf10, hf11, zero_mul, add_zero, mul_zero] at e12
  exact zero_ne_one e12

/-- Separation witness showing that `directSumLE` does not imply `mitschLE` in general. -/
theorem exists_directSumLE_not_mitschLE :
    ∃ (R : Type) (_ : Ring R) (m₁ m₂ : R), directSumLE R m₁ m₂ ∧ ¬ mitschLE R m₁ m₂ :=
  ⟨subringU3 ℚ, inferInstance, u3ExM₁ ℚ, u3ExM₂ ℚ,
    u3Ex_directSumLE ℚ, u3Ex_not_mitschLE ℚ⟩

end DirectSumCounterexample

section MitschVsSpace

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The Mitsch order implies the space pre-order on any right $R$-module $M$: if $m_1 \le_M m_2$,
then $m_1 \le_S m_2$. -/
theorem mitschLE_imp_spaceLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) : spaceLE R m₁ m₂ :=
  spaceLE_iff.mpr ⟨span_end_le_of_mitschLE h, span_right_le_of_mitschLE h⟩

end MitschVsSpace

section SpaceCounterexample

/-- The subring of $M_2(\mathbb{Z})$ consisting of $2 \times 2$ integer matrices with even
off-diagonal entries. -/
@[expose]
def evenOffDiagSubring : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | (2 : ℤ) ∣ A 0 1 ∧ (2 : ℤ) ∣ A 1 0}
  zero_mem' := ⟨dvd_zero 2, dvd_zero 2⟩
  one_mem' := ⟨dvd_zero 2, dvd_zero 2⟩
  add_mem' ha hb := ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  neg_mem' ha := ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩
  mul_mem' ha hb := by
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
    · exact dvd_add (dvd_mul_of_dvd_right hb.1 _) (dvd_mul_of_dvd_left ha.1 _)
    · exact dvd_add (dvd_mul_of_dvd_left ha.2 _) (dvd_mul_of_dvd_right hb.2 _)

/-- Membership characterization for `evenOffDiagSubring`. -/
@[simp]
theorem mem_evenOffDiagSubring_iff {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ evenOffDiagSubring ↔ (2 : ℤ) ∣ A 0 1 ∧ (2 : ℤ) ∣ A 1 0 := Iff.rfl

/-- The matrix $m_1 = \begin{pmatrix} 9 & 6 \\ 6 & 3 \end{pmatrix}$ in `evenOffDiagSubring`. -/
@[expose]
def evenOffDiagExM₁ : evenOffDiagSubring :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 9
    | 0, 1 => 6
    | 1, 0 => 6
    | 1, 1 => 3), ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩⟩

/-- The matrix $m_2 = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}$ in `evenOffDiagSubring`. -/
@[expose]
def evenOffDiagExM₂ : evenOffDiagSubring :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => 1), ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩⟩

/-- The matrix $a = \begin{pmatrix} 1 & 0 \\ 4 & 3 \end{pmatrix}$ in `evenOffDiagSubring`. -/
@[expose]
def evenOffDiagExA : evenOffDiagSubring :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 4
    | 1, 1 => 3), ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩⟩

/-- The matrix $f = \begin{pmatrix} 1 & 4 \\ 0 & 3 \end{pmatrix}$ in `evenOffDiagSubring`. -/
@[expose]
def evenOffDiagExF : evenOffDiagSubring :=
  ⟨Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 4
    | 1, 0 => 0
    | 1, 1 => 3), ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩⟩

private theorem evenOffDiagEx_mul_right :
    evenOffDiagExM₂ * evenOffDiagExA = evenOffDiagExM₁ := by
  ext i j
  change ((evenOffDiagExM₂ : Matrix (Fin 2) (Fin 2) ℤ) *
    (evenOffDiagExA : Matrix (Fin 2) (Fin 2) ℤ)) i j =
    (evenOffDiagExM₁ : Matrix (Fin 2) (Fin 2) ℤ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

private theorem evenOffDiagEx_mul_left :
    evenOffDiagExF * evenOffDiagExM₂ = evenOffDiagExM₁ := by
  ext i j
  change ((evenOffDiagExF : Matrix (Fin 2) (Fin 2) ℤ) *
    (evenOffDiagExM₂ : Matrix (Fin 2) (Fin 2) ℤ)) i j =
    (evenOffDiagExM₁ : Matrix (Fin 2) (Fin 2) ℤ) i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

/-- In `evenOffDiagSubring`, $m_1 \le_S m_2$ witnessed by $m_1 = m_2 a = f m_2$. -/
theorem evenOffDiagEx_spaceLE :
    spaceLE evenOffDiagSubring evenOffDiagExM₁ evenOffDiagExM₂ := by
  rw [spaceLE_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  refine ⟨⟨(endOpSelfRingEquiv evenOffDiagSubring).symm evenOffDiagExF, ?_⟩,
    ⟨MulOpposite.op evenOffDiagExA, evenOffDiagEx_mul_right⟩⟩
  change (endOpSelfRingEquiv evenOffDiagSubring).symm evenOffDiagExF evenOffDiagExM₂ =
    evenOffDiagExM₁
  rw [endOpSelfRingEquiv_symm_apply]
  exact evenOffDiagEx_mul_left

/-- In `evenOffDiagSubring`, $m_1 \not\le_M m_2$: $x m_1 = m_1$ forces $x = I_2$, contradicting
$x m_2 = m_1$. -/
theorem evenOffDiagEx_not_mitschLE :
    ¬ mitschLE evenOffDiagSubring evenOffDiagExM₁ evenOffDiagExM₂ := by
  intro h
  obtain ⟨x, _, hxm₂, _, hxm₁⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  obtain ⟨hx100, hx101, _, _⟩ := Matrix.two_mul_expl x.1 evenOffDiagExM₁.1
  obtain ⟨hx200, _, _, _⟩ := Matrix.two_mul_expl x.1 evenOffDiagExM₂.1
  have e100 : (x.1 * evenOffDiagExM₁.1) 0 0 = evenOffDiagExM₁.1 0 0 :=
    congrArg (fun M : evenOffDiagSubring ↦ M.1 0 0) hxm₁.symm
  have e101 : (x.1 * evenOffDiagExM₁.1) 0 1 = evenOffDiagExM₁.1 0 1 :=
    congrArg (fun M : evenOffDiagSubring ↦ M.1 0 1) hxm₁.symm
  have e200 : (x.1 * evenOffDiagExM₂.1) 0 0 = evenOffDiagExM₁.1 0 0 :=
    congrArg (fun M : evenOffDiagSubring ↦ M.1 0 0) hxm₂.symm
  have hm100 : evenOffDiagExM₁.1 0 0 = 9 := rfl
  have hm101 : evenOffDiagExM₁.1 0 1 = 6 := rfl
  have hm110 : evenOffDiagExM₁.1 1 0 = 6 := rfl
  have hm111 : evenOffDiagExM₁.1 1 1 = 3 := rfl
  have hm200 : evenOffDiagExM₂.1 0 0 = 1 := rfl
  have hm210 : evenOffDiagExM₂.1 1 0 = 2 := rfl
  rw [hx100, hm100, hm110] at e100
  rw [hx101, hm101, hm111] at e101
  rw [hx200, hm200, hm210, hm100] at e200
  omega

/-- Separation witness showing that `spaceLE` does not imply `mitschLE` in general. -/
theorem exists_spaceLE_not_mitschLE :
    ∃ (R : Type) (_ : Ring R) (m₁ m₂ : R), spaceLE R m₁ m₂ ∧ ¬ mitschLE R m₁ m₂ :=
  ⟨evenOffDiagSubring, inferInstance, evenOffDiagExM₁, evenOffDiagExM₂,
    evenOffDiagEx_spaceLE, evenOffDiagEx_not_mitschLE⟩

end SpaceCounterexample

section MinusVsJones

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The minus order implies the Jones order on any right $R$-module $M$: if $m_1 \le^- m_2$,
then $m_1 \le_J m_2$. -/
theorem minusLE_imp_jonesLE {m₁ m₂ : M} (h : minusLE R m₁ m₂) : jonesLE R m₁ m₂ := by
  obtain ⟨φ, hm₁φ, hrank, hφeq⟩ := minusLE_iff.mp h
  let f : Module.End Rᵐᵒᵖ M := rankOneEnd m₁ φ
  let a : R := φ m₁
  have hf : IsIdempotentElem f := by
    ext x
    change rankOneEnd m₁ φ (MulOpposite.op (φ x) • m₁) = MulOpposite.op (φ x) • m₁
    rw [rankOneEnd_apply, map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      MulOpposite.op_mul, mul_smul, hm₁φ]
  have ha : IsIdempotentElem a := by
    change φ m₁ * φ m₁ = φ m₁
    calc
      φ m₁ * φ m₁ = MulOpposite.op (φ m₁) • φ m₁ := rfl
      _ = φ (MulOpposite.op (φ m₁) • m₁) := (map_smul φ (MulOpposite.op (φ m₁)) m₁).symm
      _ = φ m₁ := by rw [hm₁φ]
  refine jonesLE_iff.mpr ⟨f, a, hf, ha, ?_, ?_⟩
  · have h1 := LinearMap.congr_fun hrank m₁
    rw [rankOneEnd_apply, rankOneEnd_apply] at h1
    exact hm₁φ.symm.trans h1
  · change m₁ = rankOneEnd m₁ φ m₂
    rw [rankOneEnd_apply, ← hφeq]
    exact hm₁φ.symm

/-- Every element $m \in \mathbb{Z}_n$ satisfies $m \le_J m$ in the right $\mathbb{Z}$-module
$\mathbb{Z}_n$. -/
theorem jonesLE_zmod_self {n : ℕ} (m : ZMod n) : jonesLE ℤ m m := by
  refine jonesLE_iff.mpr ⟨1, 1, one_mul 1, one_mul 1, ?_, rfl⟩
  simp

/-- For nonzero $n : \mathbb{N}$, no nonzero element $m \in \mathbb{Z}_n$ satisfies
$m \le^- m$ in the right $\mathbb{Z}$-module $\mathbb{Z}_n$. -/
theorem not_minusLE_zmod_self {n : ℕ} [NeZero n] {m : ZMod n} (hm : m ≠ 0) :
    ¬ minusLE ℤ m m := by
  intro h
  obtain ⟨φ, hmφ, _, _⟩ := minusLE_iff.mp h
  rw [linearMap_zmod_int_eq_zero φ, LinearMap.zero_apply, MulOpposite.op_zero, zero_smul] at hmφ
  exact hm hmφ.symm

/-- Separation witness showing that `jonesLE` does not imply `minusLE` in general. -/
theorem exists_jonesLE_not_minusLE :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module Rᵐᵒᵖ M) (m₁ m₂ : M),
      jonesLE R m₁ m₂ ∧ ¬ minusLE R m₁ m₂ :=
  ⟨ℤ, ZMod 2, inferInstance, inferInstance, instModuleIntOpZMod 2, 1, 1,
    jonesLE_zmod_self (1 : ZMod 2), not_minusLE_zmod_self (one_ne_zero : (1 : ZMod 2) ≠ 0)⟩

end MinusVsJones

section DiagramImplications

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The Jones order implies the direct sum order on any right $R$-module $M$: if
$m_1 \le_J m_2$, then $m_1 \le^\oplus m_2$. -/
theorem jonesLE_imp_directSumLE {m₁ m₂ : M} (h : jonesLE R m₁ m₂) : directSumLE R m₁ m₂ :=
  mitschLE_imp_directSumLE (jonesLE_imp_mitschLE h)

/-- The Jones order implies the space pre-order on any right $R$-module $M$: if
$m_1 \le_J m_2$, then $m_1 \le_S m_2$. -/
theorem jonesLE_imp_spaceLE {m₁ m₂ : M} (h : jonesLE R m₁ m₂) : spaceLE R m₁ m₂ :=
  mitschLE_imp_spaceLE (jonesLE_imp_mitschLE h)

/-- The minus order implies the direct sum order on any right $R$-module $M$: if
$m_1 \le^- m_2$, then $m_1 \le^\oplus m_2$. -/
theorem minusLE_imp_directSumLE {m₁ m₂ : M} (h : minusLE R m₁ m₂) : directSumLE R m₁ m₂ :=
  mitschLE_imp_directSumLE (minusLE_imp_mitschLE h)

/-- The minus order implies the space pre-order on any right $R$-module $M$: if
$m_1 \le^- m_2$, then $m_1 \le_S m_2$. -/
theorem minusLE_imp_spaceLE {m₁ m₂ : M} (h : minusLE R m₁ m₂) : spaceLE R m₁ m₂ :=
  mitschLE_imp_spaceLE (minusLE_imp_mitschLE h)

end DiagramImplications

end Papers.arxiv_2210_00456
