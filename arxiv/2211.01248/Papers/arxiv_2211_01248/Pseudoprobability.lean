module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01248.Hierarchies

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Subspace Möbius Inversion and Pseudoprobability LP Formulations

This module formalizes the $\mathrm{GL}_\ell(F)$ orbit characterization and Reynolds
symmetrization, true-solution feasibility and Fourier pointwise upper bounds, subspace-poset
Möbius inversion and integrality characterization, subspace Fourier character sums, and the
equivalence and dimension relaxation of the Krawtchouk pseudoprobability linear programs from
Leonardo Nagami Coregliano, Fernando Granha Jeronimo, and Chris Jones, *Exact Completeness of LP
Hierarchies for Linear Codes* (`arXiv:2211.01248v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.exists_glAction_eq_iff_tupleSpan_eq`,
  `Papers.arxiv_2211_01248.isGLInvariant_iff_tupleSpan`,
  `Papers.arxiv_2211_01248.glSymmetrize`, `Papers.arxiv_2211_01248.exists_tupleSpan_eq`,
  `Papers.arxiv_2211_01248.subspaceValOfTuple`: $\mathrm{GL}_\ell(F)$ orbit characterization,
  Reynolds symmetrization, and span surjectivity for $\ell \ge n$.
- `Papers.arxiv_2211_01248.HasMinDistAtLeast.isKrawtchoukLPFeasible_trueSolution`,
  `Papers.arxiv_2211_01248.isKrawtchoukLPFeasible_trueSolution_iff`,
  `Papers.arxiv_2211_01248.IsKrawtchoukLPFeasible.le_one`: feasibility of true code indicators
  $a^{\mathcal{C}}$ and Fourier-inversion pointwise bound $a_y \le 1$.
- `Papers.arxiv_2211_01248.upperSubspaceSum`,
  `Papers.arxiv_2211_01248.moebiusSubspaceTransform`,
  `Papers.arxiv_2211_01248.mobius_subspace_iff`,
  `Papers.arxiv_2211_01248.isIntegralSubspaceSolution_iff_isSubspaceProbDist`,
  `Papers.arxiv_2211_01248.isIntegralTupleSolution_of_isSubspaceProbDist`: subspace Möbius
  inversion and characterization of integral solutions via probability distributions.
- `Papers.arxiv_2211_01248.sum_tupleFourierChar_subspace`,
  `Papers.arxiv_2211_01248.krawtchoukPseudoprobOrig_of_krawtchoukLP`,
  `Papers.arxiv_2211_01248.krawtchoukLP_of_krawtchoukPseudoprobOrig`,
  `Papers.arxiv_2211_01248.exists_origFeasible_of_krawtchoukLPFeasible`,
  `Papers.arxiv_2211_01248.IsKrawtchoukPseudoprobOrigFeasible.to_dimFeasible`,
  `Papers.arxiv_2211_01248.exists_dimFeasible_of_krawtchoukLPFeasible`: subspace character-sum
  orthogonality, pseudoprobability LP equivalence, and dimension relaxation.

## Source correspondence

- `kraw_completeness.tex` lines 50–66 and `\eqref{eq:aCcalt}` (`arXiv:2211.01248v1`): true
  solutions $a^{\mathcal{C}}$, $\mathrm{GL}_\ell(\mathbb{F}_q)$ symmetrization, and $a_S$.
- `kraw_completeness.tex` lines 77–155, Lemma 3.1: subspace Möbius
  inversion and characterization of integral solutions.
- `kraw_completeness.tex` lines 190–325, Lemma 3.2, Claim 3.3, and Lemma 3.4:
  character sum over $S^\ell$, pseudoprobability LP equivalence, and dimension relaxation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. $\mathrm{GL}_\ell(F)$ Action, Orbits, Symmetrization, and Subspace Spans -/

section GLActionAndSymmetrization

/-- The identity matrix acts trivially on $\ell$-tuples of words. -/
@[simp]
theorem glAction_one {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) :
    glAction 1 x = x := by
  funext i; simp [Matrix.one_apply]

/-- Compatibility of `glAction` with multiplication in $\mathrm{GL}_\ell(F)$. -/
theorem glAction_mul {F : Type*} [Field F] {n ℓ : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin ℓ) F) (x : Fin ℓ → Fin n → F) :
    glAction (g * h) x = glAction g (glAction h x) := by
  ext i
  simp only [glAction_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]

/-- Every $g \in \mathrm{GL}_\ell(F)$ fixes the zero tuple. -/
@[simp]
theorem glAction_zero {F : Type*} [Field F] {n ℓ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ℓ) F) :
    glAction g (0 : Fin ℓ → Fin n → F) = 0 := by
  ext i; simp

/-- Basis-change action commutes with negation of $\ell$-tuples. -/
@[simp]
theorem glAction_neg {F : Type*} [Field F] {n ℓ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ℓ) F) (x : Fin ℓ → Fin n → F) :
    glAction g (-x) = -glAction g x := by
  ext i; simp

/-- For each $g \in \mathrm{GL}_\ell(F)$, `glAction g` is bijective with inverse `glAction g⁻¹`. -/
theorem glAction_bijective {F : Type*} [Field F] {n ℓ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ℓ) F) :
    Function.Bijective (glAction g : (Fin ℓ → Fin n → F) → Fin ℓ → Fin n → F) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨glAction g⁻¹,
      fun x ↦ by rw [← glAction_mul, inv_mul_cancel, glAction_one],
      fun x ↦ by rw [← glAction_mul, mul_inv_cancel, glAction_one]⟩

private theorem mem_tupleSpan_self {F : Type*} [Field F] {n ℓ : ℕ}
    (x : Fin ℓ → Fin n → F) (j : Fin ℓ) : x j ∈ tupleSpan x :=
  tupleSpan_le_iff.mp (le_refl (tupleSpan x)) j

private theorem tupleSpan_glAction_le {F : Type*} [Field F] {n ℓ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ℓ) F) (x : Fin ℓ → Fin n → F) :
    tupleSpan (glAction g x) ≤ tupleSpan x :=
  tupleSpan_le_iff.mpr fun i ↦ by
    rw [glAction_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_tupleSpan_self x j)

/-- Acting by $g \in \mathrm{GL}_\ell(F)$ preserves the span of an $\ell$-tuple. -/
@[simp]
theorem tupleSpan_glAction {F : Type*} [Field F] {n ℓ : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ℓ) F) (x : Fin ℓ → Fin n → F) :
    tupleSpan (glAction g x) = tupleSpan x :=
  le_antisymm (tupleSpan_glAction_le g x) <| by
    simpa [← glAction_mul] using tupleSpan_glAction_le g⁻¹ (glAction g x)

private theorem tupleSpan_neg {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) :
    tupleSpan (-x) = tupleSpan x :=
  le_antisymm
    (tupleSpan_le_iff.mpr fun j ↦ by simpa using Submodule.neg_mem _ (mem_tupleSpan_self x j))
    (tupleSpan_le_iff.mpr fun j ↦ by simpa using Submodule.neg_mem _ (mem_tupleSpan_self (-x) j))

private def tupleCombLin {F : Type*} [Field F] {n ℓ : ℕ}
    (x : Fin ℓ → Fin n → F) : (Fin ℓ → F) →ₗ[F] (Fin n → F) where
  toFun c := ∑ j : Fin ℓ, c j • x j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

private theorem range_tupleCombLin {F : Type*} [Field F] {n ℓ : ℕ} (x : Fin ℓ → Fin n → F) :
    LinearMap.range (tupleCombLin x) = tupleSpan x := by
  refine le_antisymm ?_ (tupleSpan_le_iff.mpr fun j ↦ ⟨Pi.single j 1, ?_⟩)
  · rintro _ ⟨c, rfl⟩
    dsimp [tupleCombLin]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_tupleSpan_self x j)
  · simp [tupleCombLin, Pi.single_apply]

private theorem equivMat_mul_eq_one {F : Type*} [Field F] {ℓ : ℕ}
    (A B : (Fin ℓ → F) →ₗ[F] (Fin ℓ → F)) (hAB : ∀ v, B (A v) = v) :
    Matrix.of (fun i j ↦ A (Pi.single i 1) j) * Matrix.of (fun i j ↦ B (Pi.single i 1) j) = 1 := by
  ext i k
  have hv : A (Pi.single i 1) = ∑ j : Fin ℓ, A (Pi.single i 1) j • Pi.single j 1 := by
    ext j; simp [Pi.single_apply]
  have hcalc := congrFun (congrArg B hv) k
  rw [hAB, map_sum] at hcalc
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcalc
  simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using hcalc.symm

/-- Two $\ell$-tuples $x, y \in (F^n)^\ell$ lie in the same $\mathrm{GL}_\ell(F)$-orbit if and
only if they span the same subspace of $F^n$. -/
theorem exists_glAction_eq_iff_tupleSpan_eq {F : Type*} [Field F] {n ℓ : ℕ}
    {x y : Fin ℓ → Fin n → F} :
    (∃ g : Matrix.GeneralLinearGroup (Fin ℓ) F, glAction g x = y) ↔
      tupleSpan x = tupleSpan y := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ (tupleSpan_glAction g x).symm, fun hspan ↦ ?_⟩
  let Lx := tupleCombLin x
  let Ly := tupleCombLin y
  have hrange : LinearMap.range Lx = LinearMap.range Ly := by
    rw [range_tupleCombLin, range_tupleCombLin, hspan]
  obtain ⟨Cx, hCx⟩ := Submodule.exists_isCompl (LinearMap.ker Lx)
  obtain ⟨Cy, hCy⟩ := Submodule.exists_isCompl (LinearMap.ker Ly)
  have hker_dim : Module.finrank F (LinearMap.ker Ly) = Module.finrank F (LinearMap.ker Lx) := by
    have hx := LinearMap.finrank_range_add_finrank_ker Lx
    have hy := LinearMap.finrank_range_add_finrank_ker Ly
    rw [hrange] at hx; omega
  let φK := LinearEquiv.ofFinrankEq (LinearMap.ker Ly) (LinearMap.ker Lx) hker_dim
  let eQuot := Ly.quotKerEquivRange.trans
    ((LinearEquiv.ofEq _ _ hrange.symm).trans Lx.quotKerEquivRange.symm)
  let φC := (Submodule.quotientEquivOfIsCompl _ Cy hCy).symm.trans
    (eQuot.trans (Submodule.quotientEquivOfIsCompl _ Cx hCx))
  let Φ : (Fin ℓ → F) ≃ₗ[F] (Fin ℓ → F) :=
    (Submodule.prodEquivOfIsCompl _ Cy hCy).symm.trans
      ((φK.prodCongr φC).trans (Submodule.prodEquivOfIsCompl _ Cx hCx))
  have hΦ : ∀ v : Fin ℓ → F, Lx (Φ v) = Ly v := by
    intro v
    obtain ⟨⟨k, c⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ Cy hCy).surjective v
    have hq : Submodule.Quotient.mk (p := LinearMap.ker Lx) (φC c : Fin ℓ → F) =
        eQuot (Submodule.Quotient.mk (p := LinearMap.ker Ly) (c : Fin ℓ → F)) := by
      simp [φC]
    have hc := congrArg (Subtype.val : LinearMap.range Lx → Fin n → F)
      (congrArg Lx.quotKerEquivRange hq)
    simpa [Φ, eQuot, Submodule.coe_prodEquivOfIsCompl] using hc
  refine ⟨⟨Matrix.of (fun i j ↦ Φ (Pi.single i 1) j),
    Matrix.of (fun i j ↦ Φ.symm (Pi.single i 1) j),
    equivMat_mul_eq_one Φ.toLinearMap Φ.symm.toLinearMap Φ.symm_apply_apply,
    equivMat_mul_eq_one Φ.symm.toLinearMap Φ.toLinearMap Φ.apply_symm_apply⟩, ?_⟩
  funext i
  simpa [glAction_apply, Lx, Ly, tupleCombLin, Pi.single_apply, Finset.sum_ite_eq']
    using hΦ (Pi.single i 1)

/-- A function $a : (F^n)^\ell \to \mathbb{R}$ is $\mathrm{GL}_\ell(F)$-invariant if and only if
$a(x) = a(y)$ whenever $\mathrm{span}(x) = \mathrm{span}(y)$. -/
theorem isGLInvariant_iff_tupleSpan {F : Type*} [Field F] {n ℓ : ℕ}
    {a : (Fin ℓ → Fin n → F) → ℝ} :
    IsGLInvariant a ↔ ∀ x y : Fin ℓ → Fin n → F, tupleSpan x = tupleSpan y → a x = a y := by
  rw [isGLInvariant_iff]
  refine ⟨fun ha x y hxy ↦ ?_, fun ha g x ↦ ha _ _ (tupleSpan_glAction g x)⟩
  obtain ⟨g, rfl⟩ := exists_glAction_eq_iff_tupleSpan_eq.mpr hxy
  exact (ha g x).symm

/-- Reynolds average of $a : (F^n)^\ell \to \mathbb{R}$ over $\mathrm{GL}_\ell(F)$. -/
noncomputable def glSymmetrize {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) (x : Fin ℓ → Fin n → F) : ℝ := by
  classical
  exact (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ)⁻¹ *
    ∑ g : Matrix.GeneralLinearGroup (Fin ℓ) F, a (glAction g x)

theorem glSymmetrize_def {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    glSymmetrize a = fun x ↦ by
      classical
      exact (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ)⁻¹ *
        ∑ g : Matrix.GeneralLinearGroup (Fin ℓ) F, a (glAction g x) := by rfl

@[simp]
theorem glSymmetrize_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) (x : Fin ℓ → Fin n → F) :
    glSymmetrize a x =
      (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ)⁻¹ *
        ∑ g : Matrix.GeneralLinearGroup (Fin ℓ) F, a (glAction g x) := by
  rw [glSymmetrize_def]
  exact congrArg (_ * ·)
    (congrFun (congrArg Finset.sum
      (congrArg (@Finset.univ (Matrix.GeneralLinearGroup (Fin ℓ) F)) (Subsingleton.elim _ _))) _)

private theorem glAvg_const {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ℓ : ℕ) (c : ℝ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ)⁻¹ *
      ∑ _g : Matrix.GeneralLinearGroup (Fin ℓ) F, c = c := by
  have hpos : (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpos, one_mul]

/-- The Reynolds average `glSymmetrize a` is $\mathrm{GL}_\ell(F)$-invariant. -/
theorem isGLInvariant_glSymmetrize {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    IsGLInvariant (glSymmetrize a) := by
  classical
  rw [isGLInvariant_iff]
  intro h x
  rw [glSymmetrize_apply, glSymmetrize_apply]
  congr 1
  simp_rw [← glAction_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl

/-- Reynolds symmetrization fixes every $\mathrm{GL}_\ell(F)$-invariant function. -/
theorem glSymmetrize_eq_self {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsGLInvariant a) :
    glSymmetrize a = a := by
  classical
  rw [isGLInvariant_iff] at ha
  ext x
  rw [glSymmetrize_apply]
  simp_rw [ha _ x]
  exact glAvg_const ℓ (a x)

/-- Reynolds symmetrization preserves the unsymmetrized Krawtchouk LP objective value. -/
@[simp]
theorem krawtchoukLPObj_glSymmetrize {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    krawtchoukLPObj (glSymmetrize a) = krawtchoukLPObj a := by
  classical
  rw [krawtchoukLPObj_def, krawtchoukLPObj_def]
  simp_rw [glSymmetrize_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hbij : ∀ g : Matrix.GeneralLinearGroup (Fin ℓ) F,
      ∑ x : Fin ℓ → Fin n → F, a (glAction g x) = ∑ x : Fin ℓ → Fin n → F, a x :=
    fun g ↦ Fintype.sum_bijective _ (glAction_bijective g) _ _ fun _ ↦ rfl
  simp_rw [hbij]
  exact glAvg_const ℓ _

private theorem addChar_map_sum {F : Type*} [AddCommMonoid F] {R : Type*} [CommMonoid R]
    {ι : Type*} (ψ : AddChar F R) (s : Finset ι) (f : ι → F) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]

private theorem tupleFourierChar_glAction_right {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (α : Fin ℓ → Fin n → F) (g : Matrix.GeneralLinearGroup (Fin ℓ) F)
    (y : Fin ℓ → Fin n → F) :
    tupleFourierChar α (glAction g y) =
      tupleFourierChar (fun j ↦ ∑ i : Fin ℓ, g.val i j • α i) y := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex F
  simp only [tupleFourierChar_def, fourierChar_def, glAction_apply]
  rw [← addChar_map_sum ψ, ← addChar_map_sum ψ]
  congr 1
  simp_rw [dotProduct_sum, dotProduct_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  exact Finset.sum_comm

/-- Reynolds symmetrization preserves feasibility for the unsymmetrized Krawtchouk LP. -/
theorem IsKrawtchoukLPFeasible.glSymmetrize {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsKrawtchoukLPFeasible d a) :
    IsKrawtchoukLPFeasible d (Papers.arxiv_2211_01248.glSymmetrize a) := by
  rw [isKrawtchoukLPFeasible_def] at ha ⊢
  rcases ha with ⟨ha0, hdist, hfour, hrefl, hnonneg⟩
  have hcard_pos : (0 : ℝ) ≤ (Nat.card (Matrix.GeneralLinearGroup (Fin ℓ) F) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [glSymmetrize_apply]
    simp_rw [glAction_zero, ha0]
    exact glAvg_const ℓ 1
  · intro x hx
    rw [glSymmetrize_apply]
    have hg0 : ∀ g : Matrix.GeneralLinearGroup (Fin ℓ) F, a (glAction g x) = 0 :=
      fun g ↦ hdist _ (by rwa [tupleSpan_glAction])
    simp [hg0]
  · intro α
    simp_rw [glSymmetrize_apply, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc,
      ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Complex.re_ofReal_mul]
    refine mul_nonneg hcard_pos ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    have hbij : ∑ x : Fin ℓ → Fin n → F, (a (glAction g x) : ℂ) * tupleFourierChar α x =
        ∑ y : Fin ℓ → Fin n → F, (a y : ℂ) * tupleFourierChar α (glAction g⁻¹ y) :=
      Fintype.sum_bijective (glAction g) (glAction_bijective g) _ _ fun x ↦ by
        rw [← glAction_mul, inv_mul_cancel, glAction_one]
    rw [hbij]
    simp_rw [tupleFourierChar_glAction_right]
    exact hfour _
  · intro x; simp_rw [glSymmetrize_apply, glAction_neg, ← hrefl]
  · intro x; rw [glSymmetrize_apply]
    exact mul_nonneg hcard_pos (Finset.sum_nonneg fun _ _ ↦ hnonneg _)

/-- When $\ell \ge n$, every linear subspace $S \le F^n$ is the span of some $x \in (F^n)^\ell$. -/
theorem exists_tupleSpan_eq {F : Type*} [Field F] {n ℓ : ℕ} (hℓ : n ≤ ℓ)
    (S : LinearCode F (Fin n)) :
    ∃ x : Fin ℓ → Fin n → F, tupleSpan x = S := by
  let b := Module.finBasis F S
  have hdim : Module.finrank F S ≤ ℓ :=
    (Submodule.finrank_le S).trans (by simpa [Module.finrank_fin_fun] using hℓ)
  let x : Fin ℓ → Fin n → F :=
    fun j ↦ if hj : (j : ℕ) < Module.finrank F S then (b ⟨j, hj⟩ : Fin n → F) else 0
  refine ⟨x, le_antisymm (tupleSpan_le_iff.mpr fun j ↦ ?_) fun v hv ↦ ?_⟩
  · dsimp only [x]; split_ifs with hj
    · exact (b ⟨j, hj⟩).2
    · exact S.zero_mem
  · have hval := congrArg S.subtype (b.sum_repr ⟨v, hv⟩).symm
    rw [map_sum] at hval
    rw [show v = S.subtype ⟨v, hv⟩ from rfl, hval]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    let j : Fin ℓ := ⟨i.1, i.2.trans_le hdim⟩
    have hj : x j = (b i : Fin n → F) := by simp [x, j, i.2]
    rw [Submodule.coe_subtype, ← hj]
    exact mem_tupleSpan_self x j

/-- Subspace-indexed parameterization $a_S$ induced by $a : (F^n)^\ell \to \mathbb{R}$ when
$\ell \ge n$. -/
noncomputable def subspaceValOfTuple {F : Type*} [Field F] {n ℓ : ℕ} (hℓ : n ≤ ℓ)
    (a : (Fin ℓ → Fin n → F) → ℝ) (S : LinearCode F (Fin n)) : ℝ :=
  a (exists_tupleSpan_eq hℓ S).choose

theorem subspaceValOfTuple_def {F : Type*} [Field F] {n ℓ : ℕ} (hℓ : n ≤ ℓ)
    (a : (Fin ℓ → Fin n → F) → ℝ) :
    subspaceValOfTuple hℓ a = fun S ↦ a (exists_tupleSpan_eq hℓ S).choose := by rfl

/-- Evaluating `subspaceValOfTuple hℓ a` on $\mathrm{span}(x)$ recovers $a(x)$ for
$\mathrm{GL}_\ell(F)$-invariant $a$. -/
theorem subspaceValOfTuple_tupleSpan {F : Type*} [Field F] {n ℓ : ℕ}
    {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsGLInvariant a) (hℓ : n ≤ ℓ)
    (x : Fin ℓ → Fin n → F) :
    subspaceValOfTuple hℓ a (tupleSpan x) = a x :=
  isGLInvariant_iff_tupleSpan.mp ha _ _ (exists_tupleSpan_eq hℓ (tupleSpan x)).choose_spec

end GLActionAndSymmetrization

/-! ### 2. Subspace Character Sums, True Solutions, and Pointwise Bounds -/

section TrueSolutionsAndBounds

/-- Summing the additive Fourier character $\chi_\alpha$ over all $\ell$-tuples in $S^\ell$ gives
$|S|^\ell$ if $S \le \mathrm{span}(\alpha)^\perp$ and $0$ otherwise. -/
theorem sum_tupleFourierChar_subspace {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (α : Fin ℓ → Fin n → F) (S : LinearCode F (Fin n)) :
    ∑ x ∈ (by classical exact Finset.univ.filter (fun x : Fin ℓ → Fin n → F ↦ tupleSpan x ≤ S)),
      tupleFourierChar α x =
      by classical exact if S ≤ (tupleSpan α).euclideanDual then (Nat.card S : ℂ) ^ ℓ else 0 := by
  classical
  let e : (Fin ℓ → S) ≃ {x : Fin ℓ → Fin n → F // tupleSpan x ≤ S} :=
    { toFun := fun y ↦ ⟨fun j ↦ (y j : Fin n → F), tupleSpan_le_iff.mpr fun j ↦ (y j).2⟩
      invFun := fun x j ↦ ⟨x.1 j, tupleSpan_le_iff.mp x.2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.sum_subtype (p := fun x ↦ tupleSpan x ≤ S) _ (fun _ ↦ Finset.mem_filter_univ _),
    ← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, tupleFourierChar_def]
  rw [← Fintype.prod_sum (fun j (c : S) ↦ fourierChar (α j) (c : Fin n → F))]
  have hchar : ∀ j : Fin ℓ, ∑ c : S, fourierChar (α j) (c : Fin n → F) =
      if α j ∈ S.euclideanDual then (Nat.card S : ℂ) else 0 := by
    intro j
    simp_rw [fourierChar_def, dotProduct_comm (α j)]
    rw [Submodule.sum_addChar_dotProduct
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) (α j), Nat.card_eq_fintype_card]
  simp_rw [hchar]
  have hdual : S ≤ (tupleSpan α).euclideanDual ↔ ∀ j : Fin ℓ, α j ∈ S.euclideanDual := by
    rw [Submodule.le_euclideanDual_comm, tupleSpan_le_iff]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h' ↦ absurd (hdual.mp h j) h']
    simp
  · rw [hdual] at h; push Not at h; obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h' ↦ absurd h' hj)

private theorem sum_tupleFourierChar_univ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ : ℕ} (z : Fin ℓ → Fin n → F) :
    ∑ α : Fin ℓ → Fin n → F, tupleFourierChar α z =
      if z = 0 then (Fintype.card (Fin ℓ → Fin n → F) : ℂ) else 0 := by
  have hsymm : ∀ α : Fin ℓ → Fin n → F, tupleFourierChar α z = tupleFourierChar z α :=
    fun α ↦ by simp_rw [tupleFourierChar_def, fourierChar_def, dotProduct_comm]
  simp_rw [hsymm]
  have htop := sum_tupleFourierChar_subspace z (⊤ : LinearCode F (Fin n))
  have hcond : ((⊤ : LinearCode F (Fin n)) ≤ (tupleSpan z).euclideanDual) ↔ z = 0 := by
    rw [Submodule.le_euclideanDual_comm, Submodule.euclideanDual_top_eq_bot, tupleSpan_le_iff]
    simp [funext_iff]
  have hcard : (Nat.card (⊤ : LinearCode F (Fin n)) : ℂ) ^ ℓ =
      (Fintype.card (Fin ℓ → Fin n → F) : ℂ) := by
    simp [Fintype.card_pi]
  have hfilt : (by classical
      exact Finset.univ.filter (fun α : Fin ℓ → Fin n → F ↦ tupleSpan α ≤ ⊤)) = Finset.univ := by
    classical ext α; simp
  rw [hfilt, hcard] at htop
  by_cases hz : z = 0
  · simpa [hz, hcond.mpr hz] using htop
  · have hz' : ¬((⊤ : LinearCode F (Fin n)) ≤ (tupleSpan z).euclideanDual) :=
      fun h ↦ hz (hcond.mp h)
    simpa [hz, hz'] using htop

private theorem norm_fourierChar {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (α x : Fin n → F) : ‖fourierChar α x‖ = 1 := by
  rw [fourierChar_def]
  set z := AddChar.FiniteField.primitiveChar_to_Complex F (α ⬝ᵥ x)
  have hpow : ‖z‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) Fintype.card_ne_zero).mp hpow

private theorem star_fourierChar {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (α x : Fin n → F) : starRingEnd ℂ (fourierChar α x) = fourierChar α (-x) := by
  have hnorm := norm_fourierChar α x
  have hne : fourierChar α x ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have h1 : fourierChar α x * starRingEnd ℂ (fourierChar α x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have h2 : fourierChar α x * fourierChar α (-x) = 1 := by
    rw [fourierChar_def, fourierChar_def, dotProduct_neg, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem tupleFourierChar_mul_star {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (α x y : Fin ℓ → Fin n → F) :
    tupleFourierChar α x * starRingEnd ℂ (tupleFourierChar α y) =
      tupleFourierChar α (x - y) := by
  simp only [tupleFourierChar_def, map_prod, star_fourierChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourierChar_def, fourierChar_def, fourierChar_def, ← AddChar.map_add_eq_mul,
    ← dotProduct_add, Pi.sub_apply, sub_eq_add_neg]

private theorem sum_ite_mem_code {F : Type*} [Field F] [Fintype F] {n : ℕ} {M : Type*}
    [AddCommMonoid M] (C : LinearCode F (Fin n)) [Fintype C] (g : (Fin n → F) → M) :
    (∑ v : Fin n → F, by classical exact if v ∈ C then g v else 0) = ∑ c : C, g c.1 := by
  classical
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := (· ∈ C)) _ (fun _ ↦ Finset.mem_filter_univ _)]

/-- True tuple solutions $a^{\mathcal{C}}$ of linear codes are $\mathrm{GL}_\ell(F)$-invariant. -/
theorem isGLInvariant_trueSolution {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) (ℓ : ℕ) :
    IsGLInvariant (trueSolution C ℓ) := by
  rw [isGLInvariant_iff_tupleSpan]
  intro x y hxy
  rw [trueSolution_eq_ite_span, trueSolution_eq_ite_span, hxy]

/-- The unsymmetrized Krawtchouk LP objective value of $a^{\mathcal{C}}$ is $|\mathcal{C}|^\ell$. -/
@[simp]
theorem krawtchoukLPObj_trueSolution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) (ℓ : ℕ) :
    krawtchoukLPObj (trueSolution C ℓ) = (Nat.card C : ℝ) ^ ℓ := by
  classical
  rw [krawtchoukLPObj_def]
  have hprod : ∀ x : Fin ℓ → Fin n → F,
      trueSolution C ℓ x = ∏ j : Fin ℓ, (if x j ∈ C then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : ∀ j : Fin ℓ, x j ∈ C
    · simp [hx]
    · rw [trueSolution_of_not_forall_mem hx]
      push Not at hx; obtain ⟨j, hj⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hj)).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun _j (v : Fin n → F) ↦ if v ∈ C then (1 : ℝ) else 0)]
  have hc := sum_ite_mem_code C (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    mul_one] at hc
  simp [hc]

/-- When $\ell \ge 1$, the first-coordinate objective value of $a^{\mathcal{C}}$ is
$|\mathcal{C}|$. -/
theorem partialKrawtchoukLPObj_trueSolution {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    {C : LinearCode F (Fin n)} (hℓ : 1 ≤ ℓ) :
    partialKrawtchoukLPObj (trueSolution C ℓ) = Nat.card C := by
  classical
  rw [partialKrawtchoukLPObj_def]
  have hterm : ∀ x₁ : Fin n → F,
      trueSolution C ℓ (firstCoordWord ℓ x₁) = if x₁ ∈ C then (1 : ℝ) else 0 := by
    intro x₁
    by_cases hx₁ : x₁ ∈ C <;> simp only [hx₁, ↓reduceIte]
    · refine trueSolution_of_forall_mem fun j ↦ ?_
      rw [firstCoordWord_apply]; split_ifs
      · exact hx₁
      · exact C.zero_mem
    · exact trueSolution_of_not_forall_mem fun hall ↦ hx₁ (by simpa using hall ⟨0, hℓ⟩)
  simp_rw [hterm]
  simpa [Nat.card_eq_fintype_card] using sum_ite_mem_code C (fun _ ↦ (1 : ℝ))

private theorem partialToFull {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ d : ℕ}
    {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsPartialKrawtchoukLPFeasible d a) :
    IsFullKrawtchoukLPFeasible d a := by
  rw [isPartialKrawtchoukLPFeasible_def] at ha
  rw [isFullKrawtchoukLPFeasible_def]
  rcases ha with ⟨ha0, hdist, hpart, hspan, hnonneg⟩
  refine ⟨ha0, hdist, fun α ↦ ?_, hspan, hnonneg⟩
  have hb : ∀ x, partialFourierBasis Finset.univ α x = tupleFourierChar α x :=
    fun x ↦ by simp [partialFourierBasis_def, tupleFourierChar_def]
  simpa [hb] using hpart Finset.univ α

private theorem fullToKrawtchouk {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ d : ℕ}
    {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsFullKrawtchoukLPFeasible d a) :
    IsKrawtchoukLPFeasible d a := by
  rw [isFullKrawtchoukLPFeasible_def] at ha
  rw [isKrawtchoukLPFeasible_def]
  rcases ha with ⟨ha0, hdist, hfour, hspan, hnonneg⟩
  exact ⟨ha0, hdist, hfour, fun x ↦ hspan x (-x) (tupleSpan_neg x).symm, hnonneg⟩

/-- If $\mathcal{C} \le F^n$ has minimum distance at least $d$, then $a^{\mathcal{C}}$ is feasible
for $\mathrm{PartialKrawtchoukLP}$. -/
theorem HasMinDistAtLeast.isPartialKrawtchoukLPFeasible_trueSolution {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {C : LinearCode F (Fin n)}
    (hC : HasMinDistAtLeast d C) :
    IsPartialKrawtchoukLPFeasible d (trueSolution C ℓ) := by
  let _ : DecidablePred (· ∈ C) := Classical.decPred _
  let _ : DecidablePred (· ∈ C.euclideanDual) := Classical.decPred _
  rw [isPartialKrawtchoukLPFeasible_def]
  refine ⟨trueSolution_of_forall_mem fun _ ↦ C.zero_mem, ?_, ?_,
    isGLInvariant_iff_tupleSpan.mp (isGLInvariant_trueSolution C ℓ),
    fun x ↦ by by_cases hx : ∀ j, x j ∈ C <;> simp [hx]⟩
  · intro x ⟨w, hw, hw1, hwd⟩
    refine trueSolution_of_not_forall_mem fun hall ↦ ?_
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hw1; omega
    exact not_lt_of_ge
      (hasMinDistAtLeast_iff_hammingNorm.mp hC w (tupleSpan_le_iff.mpr hall hw) hw0) hwd
  · intro I α
    have hprod : ∀ x : Fin ℓ → Fin n → F,
        (trueSolution C ℓ x : ℂ) * partialFourierBasis I α x =
          ∏ i : Fin ℓ, (if x i ∈ C then (1 : ℂ) else 0) * partialFourierFactor I α i (x i) := by
      intro x
      rw [partialFourierBasis_def, Finset.prod_mul_distrib]
      congr 1
      by_cases hx : ∀ i : Fin ℓ, x i ∈ C
      · simp [hx]
      · rw [trueSolution_of_not_forall_mem hx]
        push Not at hx; obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_iff.mpr fun h ↦ absurd h hi)).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun i (v : Fin n → F) ↦ (if v ∈ C then (1 : ℂ) else 0) * partialFourierFactor I α i v)]
    let factorReal : Fin ℓ → ℝ := fun i ↦
      if i ∈ I then (if α i ∈ C.euclideanDual then (Nat.card C : ℝ) else 0)
      else (if α i ∈ C then 1 else 0)
    have hfac : ∀ i : Fin ℓ,
        ∑ v : Fin n → F, (if v ∈ C then (1 : ℂ) else 0) * partialFourierFactor I α i v =
          (factorReal i : ℂ) := by
      intro i
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte, partialFourierFactor_of_mem, factorReal, ite_mul, one_mul,
          zero_mul]
        rw [sum_ite_mem_code C (fourierChar (α i))]
        simp_rw [fourierChar_def, dotProduct_comm (α i)]
        rw [Submodule.sum_addChar_dotProduct
          (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) (α i),
          Nat.card_eq_fintype_card]
        split_ifs <;> simp
      · simp only [hi, ↓reduceIte, partialFourierFactor_of_notMem hi, factorReal, wordIndicator_def]
        by_cases hα : α i ∈ C
        · rw [Finset.sum_eq_single (α i)]
          · simp [hα]
          · intro v _ hv; simp [hv]
          · simp
        · refine (Finset.sum_eq_zero fun v _ ↦ ?_).trans (by simp [hα])
          by_cases hv : v = α i <;> simp [hv, hα]
    simp_rw [hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
    refine Finset.prod_nonneg fun i _ ↦ ?_
    dsimp only [factorReal]; split_ifs <;> positivity

/-- If $\mathcal{C} \le F^n$ has minimum distance at least $d$, then $a^{\mathcal{C}}$ is feasible
for $\mathrm{FullKrawtchoukLP}$. -/
theorem HasMinDistAtLeast.isFullKrawtchoukLPFeasible_trueSolution {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n d ℓ : ℕ} {C : LinearCode F (Fin n)}
    (hC : HasMinDistAtLeast d C) :
    IsFullKrawtchoukLPFeasible d (trueSolution C ℓ) :=
  partialToFull hC.isPartialKrawtchoukLPFeasible_trueSolution

/-- If $\mathcal{C} \le F^n$ has minimum distance at least $d$, then $a^{\mathcal{C}}$ is feasible
for the unsymmetrized Krawtchouk LP. -/
theorem HasMinDistAtLeast.isKrawtchoukLPFeasible_trueSolution {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {C : LinearCode F (Fin n)} (hC : HasMinDistAtLeast d C) :
    IsKrawtchoukLPFeasible d (trueSolution C ℓ) :=
  fullToKrawtchouk hC.isFullKrawtchoukLPFeasible_trueSolution

/-- For $\ell \ge 1$, $a^{\mathcal{C}}$ is feasible for the unsymmetrized Krawtchouk LP if and
only if $\mathcal{C}$ has minimum distance at least $d$. -/
theorem isKrawtchoukLPFeasible_trueSolution_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {C : LinearCode F (Fin n)} (hℓ : 1 ≤ ℓ) :
    IsKrawtchoukLPFeasible d (trueSolution C ℓ) ↔ HasMinDistAtLeast d C := by
  refine ⟨fun ha ↦ ?_, fun hC ↦ hC.isKrawtchoukLPFeasible_trueSolution⟩
  rw [isKrawtchoukLPFeasible_def] at ha
  rw [hasMinDistAtLeast_iff_hammingNorm]
  intro w hw hw0
  by_contra hlt; push Not at hlt
  have hw1 : 1 ≤ hammingNorm w := Nat.one_le_iff_ne_zero.mpr (hammingNorm_eq_zero.not.mpr hw0)
  have hmem : w ∈ tupleSpan (firstCoordWord ℓ w) := by
    simpa using mem_tupleSpan_self (firstCoordWord ℓ w) ⟨0, hℓ⟩
  have hzero := ha.2.1 (firstCoordWord ℓ w) ⟨w, hmem, hw1, hlt⟩
  have hone : trueSolution C ℓ (firstCoordWord ℓ w) = 1 :=
    trueSolution_of_forall_mem fun j ↦ by
      rw [firstCoordWord_apply]; split_ifs
      · exact hw
      · exact C.zero_mem
  linarith

/-- Every feasible solution $a$ of the unsymmetrized Krawtchouk LP satisfies $a(y) \le 1$. -/
theorem IsKrawtchoukLPFeasible.le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsKrawtchoukLPFeasible d a)
    (y : Fin ℓ → Fin n → F) :
    a y ≤ 1 := by
  rw [isKrawtchoukLPFeasible_def] at ha
  rcases ha with ⟨ha0, -, hfour, hrefl, -⟩
  let fHat : (Fin ℓ → Fin n → F) → ℂ :=
    fun α ↦ ∑ x : Fin ℓ → Fin n → F, (a x : ℂ) * tupleFourierChar α x
  have hfHat_real : ∀ α, fHat α = ((fHat α).re : ℂ) := by
    intro α
    have hconj : starRingEnd ℂ (fHat α) = fHat α := by
      simp only [fHat, map_sum, map_mul, Complex.conj_ofReal, tupleFourierChar_def, map_prod,
        star_fourierChar]
      exact Fintype.sum_equiv (Equiv.neg (Fin ℓ → Fin n → F)) _ _ fun x ↦ by
        simp [← hrefl x]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hinv : ∀ z : Fin ℓ → Fin n → F,
      (∑ α : Fin ℓ → Fin n → F, fHat α * starRingEnd ℂ (tupleFourierChar α z)).re =
        (Fintype.card (Fin ℓ → Fin n → F) : ℝ) * a z := by
    intro z
    have hsum : ∑ α : Fin ℓ → Fin n → F, fHat α * starRingEnd ℂ (tupleFourierChar α z) =
        ((Fintype.card (Fin ℓ → Fin n → F) : ℝ) * a z : ℝ) := by
      simp only [fHat, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, tupleFourierChar_mul_star, sum_tupleFourierChar_univ]
      rw [Finset.sum_eq_single z]
      · simp [mul_comm]
      · intro x _ hxz; simp [sub_eq_zero, hxz]
      · simp
    rw [hsum, Complex.ofReal_re]
  have hbound : (∑ α : Fin ℓ → Fin n → F, fHat α * starRingEnd ℂ (tupleFourierChar α y)).re ≤
      (∑ α : Fin ℓ → Fin n → F, fHat α * starRingEnd ℂ (tupleFourierChar α 0)).re := by
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [hfHat_real α, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hre1 : (starRingEnd ℂ (tupleFourierChar α y)).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq <| by
        rw [RCLike.norm_conj, tupleFourierChar_def, norm_prod]; simp [norm_fourierChar]
    have h0 : (starRingEnd ℂ (tupleFourierChar α 0)).re = 1 := by
      simp [tupleFourierChar_def, fourierChar_def]
    rw [h0, mul_one]
    exact mul_le_of_le_one_right (hfour α) hre1
  rw [hinv y, hinv 0, ha0] at hbound
  have hpos : (0 : ℝ) < Fintype.card (Fin ℓ → Fin n → F) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left hbound hpos

/-- Every feasible solution $a$ of $\mathrm{FullKrawtchoukLP}$ satisfies $a(y) \le 1$. -/
theorem IsFullKrawtchoukLPFeasible.le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsFullKrawtchoukLPFeasible d a)
    (y : Fin ℓ → Fin n → F) :
    a y ≤ 1 :=
  (fullToKrawtchouk ha).le_one y

/-- Every feasible solution $a$ of $\mathrm{PartialKrawtchoukLP}$ satisfies $a(y) \le 1$. -/
theorem IsPartialKrawtchoukLPFeasible.le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n ℓ d : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (ha : IsPartialKrawtchoukLPFeasible d a)
    (y : Fin ℓ → Fin n → F) :
    a y ≤ 1 :=
  (partialToFull ha).le_one y

/-- Objective values of feasible solutions to $\mathrm{KrawtchoukLP}$ are bounded above. -/
theorem bddAbove_krawtchoukLP (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d ℓ : ℕ) :
    BddAbove {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsKrawtchoukLPFeasible d a ∧ krawtchoukLPObj a = v} := by
  refine ⟨Fintype.card (Fin ℓ → Fin n → F), ?_⟩
  rintro v ⟨a, ha, rfl⟩
  rw [krawtchoukLPObj_def]
  exact (Finset.sum_le_sum fun x _ ↦ ha.le_one x).trans_eq (by simp)

/-- Objective values of feasible solutions to $\mathrm{FullKrawtchoukLP}$ are bounded above. -/
theorem bddAbove_fullKrawtchoukLP (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d ℓ : ℕ) :
    BddAbove {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsFullKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v} := by
  refine ⟨Fintype.card (Fin n → F), ?_⟩
  rintro v ⟨a, ha, rfl⟩
  rw [partialKrawtchoukLPObj_def]
  exact (Finset.sum_le_sum fun x₁ _ ↦ ha.le_one _).trans_eq (by simp)

/-- Objective values of feasible solutions to $\mathrm{PartialKrawtchoukLP}$ are bounded above. -/
theorem bddAbove_partialKrawtchoukLP (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d ℓ : ℕ) :
    BddAbove {v : ℝ | ∃ a : (Fin ℓ → Fin n → F) → ℝ,
      IsPartialKrawtchoukLPFeasible d a ∧ partialKrawtchoukLPObj a = v} := by
  refine ⟨Fintype.card (Fin n → F), ?_⟩
  rintro v ⟨a, ha, rfl⟩
  rw [partialKrawtchoukLPObj_def]
  exact (Finset.sum_le_sum fun x₁ _ ↦ ha.le_one _).trans_eq (by simp)

end TrueSolutionsAndBounds

/-! ### 3. Subspace Poset Möbius Inversion and Integral Solutions -/

section SubspaceMobiusInversion

private theorem sum_subspacesGe_eq {F : Type*} [Field F] [Fintype F] {n : ℕ} {M : Type*}
    [AddCommMonoid M] (S : LinearCode F (Fin n)) (g : LinearCode F (Fin n) → M) :
    ∑ T ∈ subspacesGe S, g T =
      ∑ T : LinearCode F (Fin n), by classical exact if S ≤ T then g T else 0 := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (subspacesGe S))]
  · exact Finset.sum_congr rfl fun T hT ↦ by simp [mem_subspacesGe.mp hT]
  · intro T _ hT; simp [mem_subspacesGe.not.mp hT]

private theorem sum_subspacesIcc_eq {F : Type*} [Field F] [Fintype F] {n : ℕ} {M : Type*}
    [AddCommMonoid M] (S U : LinearCode F (Fin n)) (g : LinearCode F (Fin n) → M) :
    ∑ T ∈ subspacesIcc S U, g T =
      ∑ T : LinearCode F (Fin n), by classical exact if S ≤ T ∧ T ≤ U then g T else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext T; simp) fun _ _ ↦ rfl

/-- Upper-set sum $S \mapsto \sum_{S \le T \le F^n} p(T)$ on linear subspaces of $F^n$. -/
noncomputable def upperSubspaceSum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) : ℝ :=
  ∑ T ∈ subspacesGe S, p T

theorem upperSubspaceSum_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    upperSubspaceSum p = fun S ↦ ∑ T ∈ subspacesGe S, p T := by rfl

@[simp]
theorem upperSubspaceSum_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) :
    upperSubspaceSum p S = ∑ T ∈ subspacesGe S, p T := by rfl

/-- Upper Möbius transform $S \mapsto \sum_{S \le T \le F^n} \mu(S, T) f(T)$ on subspaces of
$F^n$. -/
noncomputable def moebiusSubspaceTransform {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) : ℝ :=
  ∑ T ∈ subspacesGe S, subspaceMu S T * f T

theorem moebiusSubspaceTransform_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) :
    moebiusSubspaceTransform f = fun S ↦ ∑ T ∈ subspacesGe S, subspaceMu S T * f T := by rfl

@[simp]
theorem moebiusSubspaceTransform_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) :
    moebiusSubspaceTransform f S = ∑ T ∈ subspacesGe S, subspaceMu S T * f T := by rfl

/-- Left inverse identity for upper Möbius inversion on subspaces of $F^n$. -/
@[simp]
theorem moebiusSubspaceTransform_upperSubspaceSum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    moebiusSubspaceTransform (upperSubspaceSum p) = p := by
  classical
  ext S
  rw [moebiusSubspaceTransform_apply]
  simp_rw [upperSubspaceSum_apply, Finset.mul_sum, sum_subspacesGe_eq]
  have h1 : ∀ T : LinearCode F (Fin n),
      (if S ≤ T then ∑ U : LinearCode F (Fin n), (if T ≤ U then subspaceMu S T * p U else 0)
        else 0) =
      ∑ U : LinearCode F (Fin n), if S ≤ T ∧ T ≤ U then subspaceMu S T * p U else 0 := by
    intro T; by_cases hST : S ≤ T <;> simp [hST]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ U : LinearCode F (Fin n),
      (∑ T : LinearCode F (Fin n), if S ≤ T ∧ T ≤ U then subspaceMu S T * p U else 0) =
        (∑ T ∈ subspacesIcc S U, subspaceMu S T) * p U := by
    intro U; rw [sum_subspacesIcc_eq, Finset.sum_mul]; simp [ite_mul]
  simp_rw [h2, sum_subspaceMu_Icc_left]
  simp

/-- Right inverse identity for upper Möbius inversion on subspaces of $F^n$. -/
@[simp]
theorem upperSubspaceSum_moebiusSubspaceTransform {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (f : LinearCode F (Fin n) → ℝ) :
    upperSubspaceSum (moebiusSubspaceTransform f) = f := by
  classical
  ext S
  rw [upperSubspaceSum_apply]
  simp_rw [moebiusSubspaceTransform_apply, sum_subspacesGe_eq]
  have h1 : ∀ T : LinearCode F (Fin n),
      (if S ≤ T then ∑ U : LinearCode F (Fin n), (if T ≤ U then subspaceMu T U * f U else 0)
        else 0) =
      ∑ U : LinearCode F (Fin n), if S ≤ T ∧ T ≤ U then subspaceMu T U * f U else 0 := by
    intro T; by_cases hST : S ≤ T <;> simp [hST]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ U : LinearCode F (Fin n),
      (∑ T : LinearCode F (Fin n), if S ≤ T ∧ T ≤ U then subspaceMu T U * f U else 0) =
        (∑ T ∈ subspacesIcc S U, subspaceMu T U) * f U := by
    intro U; rw [sum_subspacesIcc_eq, Finset.sum_mul]; simp [ite_mul]
  simp_rw [h2, sum_subspaceMu_Icc_right]
  simp

/-- Equivalence between upper-set summation and Möbius inversion on subspaces of $F^n$. -/
theorem mobius_subspace_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f p : LinearCode F (Fin n) → ℝ} :
    (∀ S, f S = ∑ T ∈ subspacesGe S, p T) ↔
      (∀ S, p S = ∑ T ∈ subspacesGe S, subspaceMu S T * f T) := by
  refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩
  · have hf : f = upperSubspaceSum p := funext fun T ↦ (h T).trans (upperSubspaceSum_apply p T).symm
    simpa [hf] using congrFun (moebiusSubspaceTransform_upperSubspaceSum p).symm S
  · have hp : p = moebiusSubspaceTransform f :=
      funext fun T ↦ (h T).trans (moebiusSubspaceTransform_apply f T).symm
    simpa [hp] using congrFun (upperSubspaceSum_moebiusSubspaceTransform f).symm S

/-- The upper-set sum expands as $\sum_{T \le F^n} p(T) a^T_S$ against subspace true solutions. -/
theorem upperSubspaceSum_eq_sum_subspaceTrueSolution {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S : LinearCode F (Fin n)) :
    upperSubspaceSum p S = ∑ T : LinearCode F (Fin n), p T * subspaceTrueSolution T S := by
  rw [upperSubspaceSum_apply, ← Finset.sum_subset (Finset.subset_univ (subspacesGe S))]
  · exact Finset.sum_congr rfl fun T hT ↦ by
      rw [subspaceTrueSolution_of_le (mem_subspacesGe.mp hT), mul_one]
  · intro T _ hT; rw [subspaceTrueSolution_of_not_le (mem_subspacesGe.not.mp hT), mul_zero]

/-- When $f(S) = \sum_{S \le T} p(T)$ for all $S$, $f$ is an integral subspace solution if and
only if $p$ is a probability distribution over subspaces of $F^n$. -/
theorem isIntegralSubspaceSolution_iff_isSubspaceProbDist {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {f p : LinearCode F (Fin n) → ℝ}
    (hfp : ∀ S, f S = ∑ T ∈ subspacesGe S, p T) :
    IsIntegralSubspaceSolution f ↔ IsSubspaceProbDist p := by
  rw [isIntegralSubspaceSolution_def]
  refine ⟨?_, fun hp ↦ ⟨p, hp, fun S ↦ ?_⟩⟩
  · rintro ⟨w, hw, hfw⟩
    have heq : upperSubspaceSum w = upperSubspaceSum p :=
      funext fun S ↦ by
        rw [upperSubspaceSum_eq_sum_subspaceTrueSolution, ← hfw S, hfp S, upperSubspaceSum_apply]
    have hwp : w = p := by simpa using congrArg moebiusSubspaceTransform heq
    rwa [← hwp]
  · rw [hfp S, ← upperSubspaceSum_apply, upperSubspaceSum_eq_sum_subspaceTrueSolution]

/-- Probability distributions supported on linear codes of minimum distance $\ge d$ induce
integral tuple solutions via upper-set summation. -/
theorem isIntegralTupleSolution_of_isSubspaceProbDist {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    {a : (Fin ℓ → Fin n → F) → ℝ} (hp : IsSubspaceProbDist p)
    (hdist : ∀ S : LinearCode F (Fin n),
      (∃ w ∈ S, 1 ≤ hammingNorm w ∧ hammingNorm w < d) → p S = 0)
    (ha : ∀ x : Fin ℓ → Fin n → F, a x = upperSubspaceSum p (tupleSpan x)) :
    IsIntegralTupleSolution d a := by
  rw [isIntegralTupleSolution_def]
  refine ⟨p, hp, fun C hC ↦ ?_, fun x ↦ ?_⟩
  · by_contra hnot; exact hC (hdist C (not_hasMinDistAtLeast_iff.mp hnot))
  · rw [ha x, upperSubspaceSum_eq_sum_subspaceTrueSolution]
    simp_rw [subspaceTrueSolution_tupleSpan]

end SubspaceMobiusInversion

/-! ### 4. Pseudoprobability LP Equivalence and Dimension Relaxation -/

section PseudoprobabilityLP

private theorem krawtchoukLPObj_upperSubspaceSum {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (p : LinearCode F (Fin n) → ℝ) :
    krawtchoukLPObj (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      krawtchoukPseudoprobObj ℓ p := by
  classical
  rw [krawtchoukLPObj_def, krawtchoukPseudoprobObj_def]
  simp_rw [upperSubspaceSum_apply, sum_subspacesGe_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let e : (Fin ℓ → S) ≃ {x : Fin ℓ → Fin n → F // tupleSpan x ≤ S} :=
    { toFun := fun y ↦ ⟨fun j ↦ (y j : Fin n → F), tupleSpan_le_iff.mpr fun j ↦ (y j).2⟩
      invFun := fun x j ↦ ⟨x.1 j, tupleSpan_le_iff.mp x.2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun x : Fin ℓ → Fin n → F ↦ tupleSpan x ≤ S)).card =
      Nat.card S ^ ℓ := by
    rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _), ← Fintype.card_congr e,
      Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  exact_mod_cast hcard

private theorem fourierSum_upperSubspaceSum {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (α : Fin ℓ → Fin n → F) :
    ∑ x : Fin ℓ → Fin n → F,
      (upperSubspaceSum p (tupleSpan x) : ℂ) * tupleFourierChar α x =
      ((∑ S ∈ subspacesLe (tupleSpan α).euclideanDual, (Nat.card S : ℝ) ^ ℓ * p S : ℝ) : ℂ) := by
  classical
  simp_rw [upperSubspaceSum_apply, Complex.ofReal_sum, Finset.sum_mul, sum_subspacesGe_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ S : LinearCode F (Fin n),
      (∑ x : Fin ℓ → Fin n → F,
        if tupleSpan x ≤ S then (p S : ℂ) * tupleFourierChar α x else 0) =
      if S ≤ (tupleSpan α).euclideanDual then (((Nat.card S : ℝ) ^ ℓ * p S : ℝ) : ℂ) else 0 := by
    intro S
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_tupleFourierChar_subspace]
    split_ifs <;> simp [mul_comm]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp [mem_subspacesLe]) fun _ _ ↦ rfl

/-- For $\ell \ge n$, every $\mathrm{GL}_\ell(F)$-invariant feasible solution $a$ of
$\mathrm{KrawtchoukLP}$ induces via Möbius inversion a feasible solution of the
distance-constrained Krawtchouk pseudoprobability LP with identical objective value. -/
theorem krawtchoukPseudoprobOrig_of_krawtchoukLP {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsKrawtchoukLPFeasible d a) (hinv : IsGLInvariant a) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) ∧
    krawtchoukPseudoprobObj ℓ
      (moebiusSubspaceTransform (subspaceValOfTuple hℓ a)) = krawtchoukLPObj a ∧
    ∀ x : Fin ℓ → Fin n → F,
      a x = upperSubspaceSum (moebiusSubspaceTransform (subspaceValOfTuple hℓ a))
        (tupleSpan x) := by
  let f := subspaceValOfTuple hℓ a
  let p := moebiusSubspaceTransform f
  have hup : upperSubspaceSum p = f := upperSubspaceSum_moebiusSubspaceTransform f
  have hax : ∀ x : Fin ℓ → Fin n → F, a x = upperSubspaceSum p (tupleSpan x) :=
    fun x ↦ by rw [hup]; exact (subspaceValOfTuple_tupleSpan hinv hℓ x).symm
  rw [isKrawtchoukLPFeasible_def] at ha
  rcases ha with ⟨ha0, hdist, hfour, -, hnonneg⟩
  refine ⟨?_, ?_, hax⟩
  · rw [isKrawtchoukPseudoprobOrigFeasible_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hbot : subspacesGe (⊥ : LinearCode F (Fin n)) = Finset.univ := by ext S; simp
      rw [← hbot, ← upperSubspaceSum_apply, ← tupleSpan_zero (F := F) (n := n) (ℓ := ℓ), ← hax 0,
        ha0]
    · intro S ⟨w, hwS, hw1, hwd⟩
      change moebiusSubspaceTransform f S = 0
      rw [moebiusSubspaceTransform_apply]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hfT : f T = 0 := by
        dsimp only [f]; rw [subspaceValOfTuple_def]
        apply hdist
        rw [(exists_tupleSpan_eq hℓ T).choose_spec]
        exact ⟨w, mem_subspacesGe.mp hT hwS, hw1, hwd⟩
      rw [hfT, mul_zero]
    · intro U
      obtain ⟨α, hα⟩ := exists_tupleSpan_eq hℓ U.euclideanDual
      have hdual : (tupleSpan α).euclideanDual = U := by
        rw [hα, Submodule.euclideanDual_euclideanDual]
      have hre := congrArg Complex.re (fourierSum_upperSubspaceSum p α)
      rw [Complex.ofReal_re, hdual] at hre
      simp_rw [← hax] at hre
      exact hre ▸ hfour α
    · intro U
      rw [← upperSubspaceSum_apply, hup]
      dsimp only [f]; rw [subspaceValOfTuple_def]
      exact hnonneg _
  · rw [← krawtchoukLPObj_upperSubspaceSum]
    congr 1; ext x; exact (hax x).symm

/-- Every feasible solution $p$ of the distance-constrained Krawtchouk pseudoprobability LP
induces via upper-set summation a $\mathrm{GL}_\ell(F)$-invariant feasible solution of
$\mathrm{KrawtchoukLP}$ with identical objective value. -/
theorem krawtchoukLP_of_krawtchoukPseudoprobOrig {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsKrawtchoukLPFeasible d (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    IsGLInvariant (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) ∧
    krawtchoukLPObj (fun x : Fin ℓ → Fin n → F ↦ upperSubspaceSum p (tupleSpan x)) =
      krawtchoukPseudoprobObj ℓ p := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  rcases hp with ⟨hsum1, hdist, hfour, hnonneg⟩
  refine ⟨?_, ?_, krawtchoukLPObj_upperSubspaceSum p⟩
  · rw [isKrawtchoukLPFeasible_def]
    refine ⟨?_, ?_, ?_, fun x ↦ by rw [tupleSpan_neg], fun x ↦ hnonneg (tupleSpan x)⟩
    · have hbot : subspacesGe (⊥ : LinearCode F (Fin n)) = Finset.univ := by ext S; simp
      rw [tupleSpan_zero, upperSubspaceSum_apply, hbot, hsum1]
    · intro x ⟨w, hw, hw1, hwd⟩
      rw [upperSubspaceSum_apply]
      exact Finset.sum_eq_zero fun T hT ↦ hdist T ⟨w, mem_subspacesGe.mp hT hw, hw1, hwd⟩
    · intro α
      have hre := congrArg Complex.re (fourierSum_upperSubspaceSum p α)
      rw [Complex.ofReal_re] at hre
      exact hre.symm ▸ hfour _
  · rw [isGLInvariant_iff_tupleSpan]; intro x y hxy; rw [hxy]

/-- For $\ell \ge n$, every feasible solution $a$ of $\mathrm{KrawtchoukLP}$ yields a feasible
solution $p$ of the distance-constrained Krawtchouk pseudoprobability LP with identical objective
value. -/
theorem exists_origFeasible_of_krawtchoukLPFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsKrawtchoukLPFeasible d a) :
    ∃ p : LinearCode F (Fin n) → ℝ,
      IsKrawtchoukPseudoprobOrigFeasible d ℓ p ∧
      krawtchoukPseudoprobObj ℓ p = krawtchoukLPObj a := by
  obtain ⟨hp, hobj, -⟩ :=
    krawtchoukPseudoprobOrig_of_krawtchoukLP hℓ ha.glSymmetrize (isGLInvariant_glSymmetrize a)
  rw [krawtchoukLPObj_glSymmetrize] at hobj
  exact ⟨_, hp, hobj⟩

/-- Every feasible solution of the distance-constrained Krawtchouk pseudoprobability LP is also
feasible for its dimension-weakened relaxation. -/
theorem IsKrawtchoukPseudoprobOrigFeasible.to_dimFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ p := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  rw [isKrawtchoukPseudoprobDimFeasible_def]
  rcases hp with ⟨hsum1, hdist, hfour, hnonneg⟩
  refine ⟨hsum1, fun S hdim ↦ ?_, hfour, hnonneg⟩
  have hnot : ¬ HasMinDistAtLeast d S := fun hS ↦
    not_lt_of_ge hS.finrank_le_maxLinearCodeDim hdim
  exact hdist S (not_hasMinDistAtLeast_iff.mp hnot)

/-- For $\ell \ge n$, every feasible solution $a$ of $\mathrm{KrawtchoukLP}$ yields a feasible
solution $p$ of the dimension-weakened Krawtchouk pseudoprobability LP with identical objective
value. -/
theorem exists_dimFeasible_of_krawtchoukLPFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {a : (Fin ℓ → Fin n → F) → ℝ} (hℓ : n ≤ ℓ)
    (ha : IsKrawtchoukLPFeasible d a) :
    ∃ p : LinearCode F (Fin n) → ℝ,
      IsKrawtchoukPseudoprobDimFeasible d ℓ p ∧
      krawtchoukPseudoprobObj ℓ p = krawtchoukLPObj a := by
  obtain ⟨p, hp, hobj⟩ := exists_origFeasible_of_krawtchoukLPFeasible hℓ ha
  exact ⟨p, hp.to_dimFeasible, hobj⟩

end PseudoprobabilityLP

end Papers.arxiv_2211_01248
