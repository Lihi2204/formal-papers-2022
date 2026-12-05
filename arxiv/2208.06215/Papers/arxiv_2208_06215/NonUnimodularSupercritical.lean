module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactAbelianHankel
public import Papers.arxiv_2208_06215.NonUnimodularSubcritical
public import TauCeti.Analysis.Normed.Operator.Nuclear

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Papers.arxiv_2208_06215.Boundedness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Section 3.3 (Supercritical Case): $\mu$-Hankel Operators with $|\mu(\chi_1)| > 1$

This module formalizes the supercritical part of Section 3.3 (`lemeq2` and `thm4`) of
`arXiv:2208.06215v1` (`main.tex:397-518`) under standard Lean axioms, when the ordered dual
$\widehat{G}$ possesses a least strictly positive character $\chi_1$:

1. **Strict positive power indexing and negative cyclic subspace $H^2(\overline{\chi_1})$**:
   `strictPosPow`, `negHardySpanLeast`, and its Fourier characterization
   `mem_negHardySpanLeast_iff`.
2. **Supercritical intertwining equation (`lemeq2`)**: `lemeq2`, `lemeq2_summable`, and
   `lemeq2_psi1`, characterizing bounded solutions of $R Y = Y S_{\overline{\chi_1}}$ for
   $\|R\| < 1$ as norm-convergent rank-one series
   $\sum_{n=0}^\infty (R^n\psi_1) \otimes \overline{\chi_1}^{n+1}$ with
   $\psi_1 = Y\overline{\chi_1}$.
3. **Supercritical $\mu$-Hankel structure theorem (`thm4`)**: `supercriticalOperator`,
   `thm4_necessity`, `thm4_sufficiency_of_hasSum`, and `thm4_sufficiency`, establishing the
   rank-one series representation, uniform bound, Fourier relation, range inclusion in
   `negHardySpanLeast`, support of $a$ in $X_+^i \setminus \{\chi_0\}$, nuclearity in
   `TauCeti.nuclearOperators`, and the bound $\|A\| \le |\mu(\chi_1)| M / (|\mu(\chi_1)| - 1)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Strict Positive Power Indexing and $H^2(\overline{\chi_1})$ -/

section NegCyclicHardy

section OrderIndexing

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- Strict positive powers `χ₁ ^ (n + 1)` packaged in `{ξ : PontryaginDual G // 1 < ξ}` when
`χ₁` is the least strictly positive character. -/
def strictPosPow {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) :
    {ξ : PontryaginDual G // 1 < ξ} :=
  ⟨χ₁ ^ (n + 1), by simpa only [pow_zero] using pow_strictMono_of_isLeast hχ₁ (Nat.succ_pos n)⟩

/-- Definitional unfolding of `strictPosPow`. -/
theorem strictPosPow_def {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (n : ℕ) :
    strictPosPow hχ₁ n =
      ⟨χ₁ ^ (n + 1), by
        simpa only [pow_zero] using pow_strictMono_of_isLeast hχ₁ (Nat.succ_pos n)⟩ := by
  rfl

/-- Coercion of `strictPosPow hχ₁ n` to `PontryaginDual G` recovers `χ₁ ^ (n + 1)`. -/
@[simp]
theorem coe_strictPosPow {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (n : ℕ) :
    (strictPosPow hχ₁ n : PontryaginDual G) = χ₁ ^ (n + 1) := by
  rfl

/-- At `n = 0`, `strictPosPow hχ₁ 0` is `χ₁`. -/
theorem strictPosPow_zero {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    strictPosPow hχ₁ 0 = ⟨χ₁, (mem_strictPosCone_iff G _).mp hχ₁.1⟩ := by
  ext
  simp

/-- The map `n ↦ strictPosPow hχ₁ n` is injective. -/
theorem strictPosPow_injective {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    Function.Injective (strictPosPow hχ₁) := by
  intro m n hmn
  have hcoe : χ₁ ^ (m + 1) = χ₁ ^ (n + 1) := by
    simpa only [coe_strictPosPow] using congrArg Subtype.val hmn
  exact Nat.succ_injective ((pow_strictMono_of_isLeast hχ₁).injective hcoe)

/-- Membership of `ξ.1` in `{χ₁ ^ n | n : ℕ}` for `ξ : {ξ : PontryaginDual G // 1 < ξ}` is
equivalent to `ξ ∈ Set.range (strictPosPow hχ₁)`. -/
theorem mem_range_pow_iff_strictPosPow {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (ξ : {ξ : PontryaginDual G // 1 < ξ}) :
    ξ.1 ∈ Set.range (fun n : ℕ ↦ χ₁ ^ n) ↔ ∃ n : ℕ, strictPosPow hχ₁ n = ξ := by
  constructor
  · rintro ⟨m, hm⟩
    rcases m with _ | n
    · dsimp only at hm
      rw [pow_zero] at hm
      exact absurd hm.symm ξ.2.ne'
    · exact ⟨n, Subtype.ext hm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩

/-- Left multiplication of `strictPosPow hχ₁ n` by `posCharOfLeast hχ₁` shifts the index by
one. -/
theorem posConeMulStrict_least_strictPosPow {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) :
    posConeMulStrict (posCharOfLeast hχ₁) (strictPosPow hχ₁ n) = strictPosPow hχ₁ (n + 1) := by
  ext
  simp [← pow_succ']

/-- Left multiplication of `strictPosPow hχ₁ 0` by `posCharOfLeast hχ₁ ^ n * χ` equals
`posConeMulStrict χ (strictPosPow hχ₁ n)`. -/
theorem posConeMulStrict_pow_mul_zero {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) (χ : positiveCone G) :
    posConeMulStrict (posCharOfLeast hχ₁ ^ n * χ) (strictPosPow hχ₁ 0) =
      posConeMulStrict χ (strictPosPow hχ₁ n) := by
  ext
  simp only [coe_posConeMulStrict, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    coe_posCharOfLeast, coe_strictPosPow, zero_add, pow_succ]
  ac_rfl

end OrderIndexing

section SubspaceAndShifts

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- `negShift (posCharOfLeast hχ₁)` advances `negHardyBasis G (strictPosPow hχ₁ n)` to
`negHardyBasis G (strictPosPow hχ₁ (n + 1))`. -/
theorem negShift_negHardyBasis_strictPosPow {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) :
    negShift (posCharOfLeast hχ₁) (negHardyBasis G (strictPosPow hχ₁ n)) =
      negHardyBasis G (strictPosPow hχ₁ (n + 1)) := by
  rw [negShift_negHardyBasis]
  congr 1
  exact Subtype.ext (by simp [← pow_succ'])

/-- `(negShift (posCharOfLeast hχ₁)).adjoint` annihilates
`negHardyBasis G (strictPosPow hχ₁ 0)`. -/
theorem adjoint_negShift_negHardyBasis_strictPosPow_zero {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁))
        (negHardyBasis G (strictPosPow hχ₁ 0)) =
      0 := by
  rw [strictPosPow_zero hχ₁, posCharOfLeast_def]
  exact adjoint_negShift_negHardyBasis_least hχ₁

/-- `(negShift (posCharOfLeast hχ₁)).adjoint` maps
`negHardyBasis G (strictPosPow hχ₁ (n + 1))` back to
`negHardyBasis G (strictPosPow hχ₁ n)`. -/
theorem adjoint_negShift_negHardyBasis_strictPosPow_succ {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) :
    ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁))
        (negHardyBasis G (strictPosPow hχ₁ (n + 1))) =
      negHardyBasis G (strictPosPow hχ₁ n) := by
  rw [← negShift_negHardyBasis_strictPosPow hχ₁ n, ← ContinuousLinearMap.comp_apply,
    adjoint_negShift_comp_negShift, ContinuousLinearMap.id_apply]

/-- The closed negative cyclic Hardy subspace $H^2(\overline{\chi_1}) \le H^2_-(G)$ generated by
$\{\overline{\chi_1}^{n+1} : n \in \mathbb{N}\}$. -/
def negHardySpanLeast {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    Submodule ℂ (NegHardySpace G) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ negHardyBasis G (strictPosPow hχ₁ n)))

/-- Definitional unfolding of `negHardySpanLeast`. -/
theorem negHardySpanLeast_def {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    negHardySpanLeast hχ₁ =
      Submodule.topologicalClosure
        (Submodule.span ℂ (Set.range fun n : ℕ ↦ negHardyBasis G (strictPosPow hχ₁ n))) := by
  rfl

/-- Each basis vector `negHardyBasis G (strictPosPow hχ₁ n)` lies in `negHardySpanLeast hχ₁`. -/
theorem negHardyBasis_strictPosPow_mem {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (n : ℕ) :
    negHardyBasis G (strictPosPow hχ₁ n) ∈ negHardySpanLeast hχ₁ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The sequence `n ↦ negHardyBasis G (strictPosPow hχ₁ n)` is orthonormal in
`NegHardySpace G`. -/
theorem orthonormal_negHardyBasis_strictPosPow {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    Orthonormal ℂ (fun n : ℕ ↦ negHardyBasis G (strictPosPow hχ₁ n)) :=
  (negHardyBasis G).orthonormal.comp _ (strictPosPow_injective hχ₁)

/-- A vector `g : NegHardySpace G` lies in `(negHardySpanLeast hχ₁)ᗮ` iff it is orthogonal to
every `negHardyBasis G (strictPosPow hχ₁ n)`. -/
theorem mem_negHardySpanLeast_orthogonal_iff {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (g : NegHardySpace G) :
    g ∈ (negHardySpanLeast hχ₁)ᗮ ↔
      ∀ n : ℕ, ⟪negHardyBasis G (strictPosPow hχ₁ n), g⟫_ℂ = 0 := by
  constructor
  · intro hg n
    exact (negHardySpanLeast hχ₁).inner_right_of_mem_orthogonal
      (negHardyBasis_strictPosPow_mem hχ₁ n) hg
  · intro hg
    have hle : negHardySpanLeast hχ₁ ≤ (innerSL ℂ g).ker := by
      rw [negHardySpanLeast_def]
      refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ g).isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_eq_zero_symm]
      exact hg n
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact inner_eq_zero_symm.mp (hle hu)

/-- Characterization of $H^2(\overline{\chi_1})$: a function `g : NegHardySpace G` belongs to
`negHardySpanLeast hχ₁` iff all Fourier coefficients outside `{χ₁ ^ n | n : ℕ}` vanish. -/
theorem mem_negHardySpanLeast_iff {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (g : NegHardySpace G) :
    g ∈ negHardySpanLeast hχ₁ ↔
      ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
        ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → ⟪negHardyBasis G ξ, g⟫_ℂ = 0 := by
  constructor
  · intro hg ξ hξ
    have hne : ∀ n : ℕ, strictPosPow hχ₁ n ≠ ξ := fun n h ↦
      hξ ((mem_range_pow_iff_strictPosPow hχ₁ ξ).mpr ⟨n, h⟩)
    have hle : negHardySpanLeast hχ₁ ≤ (innerSL ℂ (negHardyBasis G ξ)).ker := by
      rw [negHardySpanLeast_def]
      refine Submodule.topologicalClosure_minimal _ ?_
        (innerSL ℂ (negHardyBasis G ξ)).isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      exact (negHardyBasis G).orthonormal.inner_eq_zero (hne n).symm
    simpa [innerSL_apply_apply] using hle hg
  · intro hzero
    have hfull := (negHardyBasis G).hasSum_repr g
    simp_rw [HilbertBasis.repr_apply_apply] at hfull
    have hcomp : HasSum
        (fun n : ℕ ↦
          ⟪negHardyBasis G (strictPosPow hχ₁ n), g⟫_ℂ •
            negHardyBasis G (strictPosPow hχ₁ n))
        g := by
      refine (strictPosPow_injective hχ₁).hasSum_iff ?_ |>.mpr hfull
      intro ξ hξ
      have hξ' : ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) := by
        intro hmem
        exact hξ ((mem_range_pow_iff_strictPosPow hχ₁ ξ).mp hmem)
      rw [hzero ξ hξ', zero_smul]
    rw [negHardySpanLeast_def]
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hcomp ?_
    refine Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_
    exact Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))

end SubspaceAndShifts

end NegCyclicHardy

/-! ### 2. Operator Equation $R Y = Y S_{\overline{\chi_1}}$ (Lemma `lemeq2`) -/

section LemmaEq2

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private def supercriticalIntertwiner {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (R : HardySpace G →L[ℂ] HardySpace G) :
    (NegHardySpace G →L[ℂ] HardySpace G) →L[ℂ] (NegHardySpace G →L[ℂ] HardySpace G) :=
  ContinuousLinearMap.postcomp (NegHardySpace G) R ∘L
    ContinuousLinearMap.precomp (HardySpace G)
      (ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁)))

private lemma supercriticalIntertwiner_apply {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (R : HardySpace G →L[ℂ] HardySpace G)
    (Y : NegHardySpace G →L[ℂ] HardySpace G) :
    supercriticalIntertwiner hχ₁ R Y =
      R ∘L Y ∘L ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁)) :=
  rfl

private def precompNegShift (T : NegHardySpace G →L[ℂ] NegHardySpace G) :
    (NegHardySpace G →L[ℂ] HardySpace G) →L[ℂ] (NegHardySpace G →L[ℂ] HardySpace G) :=
  ContinuousLinearMap.precomp (HardySpace G) T

omit [IsOrderedMonoid (PontryaginDual G)] in
private lemma precompNegShift_apply (T : NegHardySpace G →L[ℂ] NegHardySpace G)
    (Y : NegHardySpace G →L[ℂ] HardySpace G) :
    precompNegShift T Y = Y ∘L T :=
  rfl

private lemma opNorm_posShift_adjoint_le (χ : positiveCone G) :
    ‖ContinuousLinearMap.adjoint (posShift χ)‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (isometry_posShift χ).norm_map_of_map_zero (map_zero _)]

private lemma opNorm_negShift_adjoint_le (χ : positiveCone G) :
    ‖ContinuousLinearMap.adjoint (negShift χ)‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (isometry_negShift χ).norm_map_of_map_zero (map_zero _)]

private lemma norm_supercriticalIntertwiner_apply_le {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (R : HardySpace G →L[ℂ] HardySpace G)
    (Y : NegHardySpace G →L[ℂ] HardySpace G) :
    ‖supercriticalIntertwiner hχ₁ R Y‖ ≤ ‖R‖ * ‖Y‖ := by
  rw [supercriticalIntertwiner_apply]
  calc ‖R ∘L Y ∘L ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁))‖
      ≤ ‖R‖ * ‖Y ∘L ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖Y‖ * ‖ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁))‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖Y‖ * 1) := by
        gcongr
        exact opNorm_negShift_adjoint_le (posCharOfLeast hχ₁)
    _ = ‖R‖ * ‖Y‖ := by rw [mul_one]

private lemma supercriticalIntertwiner_pow_rankOne {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (R : HardySpace G →L[ℂ] HardySpace G)
    (ψ₁ : HardySpace G) (n : ℕ) :
    ((supercriticalIntertwiner hχ₁ R ^ n)
        (InnerProductSpace.rankOne ℂ ψ₁ (negHardyBasis G (strictPosPow hχ₁ 0)))) =
      InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁) (negHardyBasis G (strictPosPow hχ₁ n)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, supercriticalIntertwiner_apply,
      comp_rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
      negShift_negHardyBasis_strictPosPow]
    conv_rhs => rw [pow_succ', mul_apply_eq_comp]

private lemma norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : E →L[ℂ] E) (x : E) (n : ℕ) :
    ‖(R ^ n) x‖ ≤ ‖R‖ ^ n * ‖x‖ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖R ((R ^ n) x)‖ ≤ ‖R‖ * ‖(R ^ n) x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖R‖ ^ n * ‖x‖) := by gcongr
      _ = ‖R‖ * ‖R‖ ^ n * ‖x‖ := by ring

/-- Operator-norm summability of the rank-one series in `lemeq2` when `‖R‖ < 1`. -/
theorem lemeq2_summable {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {R : HardySpace G →L[ℂ] HardySpace G} (hR : ‖R‖ < 1) (ψ₁ : HardySpace G) :
    Summable (fun n : ℕ ↦
      ‖InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
        (negHardyBasis G (strictPosPow hχ₁ n))‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖R‖ ^ n * ‖ψ₁‖) :=
    (summable_geometric_of_lt_one (norm_nonneg R) hR).mul_right ‖ψ₁‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_rankOne_eq, (negHardyBasis G).orthonormal.norm_eq_one _, mul_one]
  exact norm_pow_apply_le R ψ₁ n

/-- Identification of the leading vector `ψ₁ = Y (negHardyBasis G (strictPosPow hχ₁ 0))` from
the rank-one series expansion in `lemeq2`. -/
theorem lemeq2_psi1 {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {R : HardySpace G →L[ℂ] HardySpace G} {ψ₁ : HardySpace G}
    {Y : NegHardySpace G →L[ℂ] HardySpace G}
    (hY : HasSum (fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
        (negHardyBasis G (strictPosPow hχ₁ n))) Y) :
    ψ₁ = Y (negHardyBasis G (strictPosPow hχ₁ 0)) := by
  have heval := hY.mapL
    (ContinuousLinearMap.apply ℂ (HardySpace G) (negHardyBasis G (strictPosPow hχ₁ 0)))
  let f : ℕ → HardySpace G := fun n ↦
    InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
      (negHardyBasis G (strictPosPow hχ₁ n)) (negHardyBasis G (strictPosPow hχ₁ 0))
  have hf0 : f 0 = ψ₁ := by
    dsimp only [f]
    rw [pow_zero R, one_apply_eq_self, rankOne_eq_smul_apply]
    have h00 :
        ⟪negHardyBasis G (strictPosPow hχ₁ 0), negHardyBasis G (strictPosPow hχ₁ 0)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (negHardyBasis G).orthonormal.norm_eq_one _]
      norm_num
    rw [h00, one_smul]
  have hsingle : HasSum f ψ₁ := by
    rw [← hf0]
    refine hasSum_single 0 fun n hn ↦ ?_
    dsimp only [f]
    rw [rankOne_eq_smul_apply]
    have hne : strictPosPow hχ₁ n ≠ strictPosPow hχ₁ 0 :=
      fun h ↦ hn (strictPosPow_injective hχ₁ h)
    rw [(negHardyBasis G).orthonormal.inner_eq_zero hne, zero_smul]
  exact hsingle.unique heval

private lemma lemeq2_mp {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {R : HardySpace G →L[ℂ] HardySpace G} (hR : ‖R‖ < 1)
    {Y : NegHardySpace G →L[ℂ] HardySpace G}
    (hRY : R ∘L Y = Y ∘L negShift (posCharOfLeast hχ₁)) :
    ∃ ψ₁ : HardySpace G,
      HasSum (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
          (negHardyBasis G (strictPosPow hχ₁ n))) Y := by
  let χ₁Pos := posCharOfLeast hχ₁
  let ψ₁ : HardySpace G := Y (negHardyBasis G (strictPosPow hχ₁ 0))
  refine ⟨ψ₁, ?_⟩
  have hnorm_sum := lemeq2_summable hχ₁ hR ψ₁
  obtain ⟨S, hS⟩ := Summable.of_norm hnorm_sum
  let 𝒯 := supercriticalIntertwiner hχ₁ R
  let R₀ : NegHardySpace G →L[ℂ] HardySpace G :=
    InnerProductSpace.rankOne ℂ ψ₁ (negHardyBasis G (strictPosPow hχ₁ 0))
  have hS_shift : HasSum (fun n : ℕ ↦ (𝒯 ^ (n + 1)) R₀) (𝒯 S) := by
    have hmap := hS.mapL 𝒯
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [𝒯, R₀]
    rw [← supercriticalIntertwiner_pow_rankOne hχ₁ R ψ₁ n, pow_succ', mul_apply_eq_comp]
  have hS_full : HasSum (fun n : ℕ ↦ (𝒯 ^ n) R₀) (R₀ + 𝒯 S) := by
    have h0 : (𝒯 ^ 0) R₀ = R₀ := by rw [pow_zero, one_apply_eq_self]
    have hz := HasSum.zero_add (f := fun n : ℕ ↦ (𝒯 ^ n) R₀) hS_shift
    rwa [h0] at hz
  have hS_orig : HasSum (fun n : ℕ ↦ (𝒯 ^ n) R₀) S := by
    refine hS.congr_fun fun n ↦ ?_
    dsimp only [𝒯, R₀]
    exact supercriticalIntertwiner_pow_rankOne hχ₁ R ψ₁ n
  have hS_eq : S - 𝒯 S = R₀ := sub_eq_iff_eq_add.mpr (hS_orig.unique hS_full)
  have hY_eq : Y - 𝒯 Y = R₀ := by
    have hcomm :
        𝒯 Y = Y ∘L (negShift χ₁Pos ∘L ContinuousLinearMap.adjoint (negShift χ₁Pos)) := by
      dsimp only [𝒯]
      rw [supercriticalIntertwiner_apply, ← ContinuousLinearMap.comp_assoc, hRY,
        ContinuousLinearMap.comp_assoc]
    have hneg_comp : negShift χ₁Pos ∘L ContinuousLinearMap.adjoint (negShift χ₁Pos) =
        ContinuousLinearMap.id ℂ (NegHardySpace G) -
          InnerProductSpace.rankOne ℂ
            (negHardyBasis G (strictPosPow hχ₁ 0))
            (negHardyBasis G (strictPosPow hχ₁ 0)) := by
      rw [strictPosPow_zero hχ₁]
      simpa only [χ₁Pos, posCharOfLeast_def] using negShift_comp_adjoint_least hχ₁
    rw [hcomm, hneg_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
    have hcomp_r1 :
        Y ∘L InnerProductSpace.rankOne ℂ
            (negHardyBasis G (strictPosPow hχ₁ 0))
            (negHardyBasis G (strictPosPow hχ₁ 0)) =
          R₀ := by
      rw [InnerProductSpace.comp_rankOne]
    rw [hcomp_r1, sub_sub_cancel]
  have hdiff : Y - S = 𝒯 (Y - S) := by
    rw [map_sub]
    calc Y - S = (Y - 𝒯 Y) + 𝒯 Y - ((S - 𝒯 S) + 𝒯 S) := by abel
      _ = R₀ + 𝒯 Y - (R₀ + 𝒯 S) := by rw [hY_eq, hS_eq]
      _ = 𝒯 Y - 𝒯 S := by abel
  have hnorm_zero : ‖Y - S‖ = 0 := by
    have hle : ‖Y - S‖ ≤ ‖R‖ * ‖Y - S‖ := by
      calc ‖Y - S‖ = ‖𝒯 (Y - S)‖ := congrArg norm hdiff
        _ ≤ ‖R‖ * ‖Y - S‖ := norm_supercriticalIntertwiner_apply_le hχ₁ R (Y - S)
    have h1R : 0 < 1 - ‖R‖ := sub_pos.mpr hR
    have hprod : (1 - ‖R‖) * ‖Y - S‖ ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod h1R) (norm_nonneg (Y - S))
  have hYS : Y = S := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  rwa [hYS]

private lemma lemeq2_mpr {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {R : HardySpace G →L[ℂ] HardySpace G}
    {Y : NegHardySpace G →L[ℂ] HardySpace G} {ψ₁ : HardySpace G}
    (hY : HasSum (fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
        (negHardyBasis G (strictPosPow hχ₁ n))) Y) :
    R ∘L Y = Y ∘L negShift (posCharOfLeast hχ₁) := by
  let χ₁Pos := posCharOfLeast hχ₁
  have hL : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((R ^ (n + 1)) ψ₁)
          (negHardyBasis G (strictPosPow hχ₁ n)))
      (R ∘L Y) := by
    have hmap := hY.mapL (ContinuousLinearMap.postcomp (NegHardySpace G) R)
    refine hmap.congr_fun fun n ↦ ?_
    rw [ContinuousLinearMap.postcomp_apply, InnerProductSpace.comp_rankOne, pow_succ',
      mul_apply_eq_comp]
  have hR : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁) (negHardyBasis G (strictPosPow hχ₁ n)) ∘L
          negShift χ₁Pos)
      (Y ∘L negShift χ₁Pos) := by
    have hmap := hY.mapL (precompNegShift (negShift χ₁Pos))
    rw [precompNegShift_apply] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    rw [precompNegShift_apply]
  have hg0 :
      InnerProductSpace.rankOne ℂ ((R ^ 0) ψ₁) (negHardyBasis G (strictPosPow hχ₁ 0)) ∘L
        negShift χ₁Pos = 0 := by
    rw [pow_zero R, one_apply_eq_self, InnerProductSpace.rankOne_comp,
      adjoint_negShift_negHardyBasis_strictPosPow_zero hχ₁, map_zero]
  have hg_succ (n : ℕ) :
      InnerProductSpace.rankOne ℂ ((R ^ (n + 1)) ψ₁)
          (negHardyBasis G (strictPosPow hχ₁ (n + 1))) ∘L
          negShift χ₁Pos =
        InnerProductSpace.rankOne ℂ ((R ^ (n + 1)) ψ₁)
          (negHardyBasis G (strictPosPow hχ₁ n)) := by
    rw [InnerProductSpace.rankOne_comp, adjoint_negShift_negHardyBasis_strictPosPow_succ hχ₁ n]
  have h0 : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((R ^ (n + 1)) ψ₁)
          (negHardyBasis G (strictPosPow hχ₁ (n + 1))) ∘L
          negShift χ₁Pos)
      (R ∘L Y) :=
    hL.congr_fun fun n ↦ hg_succ n
  have hz := HasSum.zero_add
    (f := fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
        (negHardyBasis G (strictPosPow hχ₁ n)) ∘L negShift χ₁Pos)
    h0
  rw [hg0, zero_add] at hz
  exact hz.unique hR

/-- **Lemma `lemeq2`**: for `‖R‖ < 1`, an operator `Y : NegHardySpace G →L[ℂ] HardySpace G`
satisfies `R ∘L Y = Y ∘L negShift (posCharOfLeast hχ₁)` iff it is the operator-norm sum
`∑' n, rankOne ℂ ((R ^ n) ψ₁) (negHardyBasis G (strictPosPow hχ₁ n))` for some `ψ₁`. -/
theorem lemeq2 {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {R : HardySpace G →L[ℂ] HardySpace G} (hR : ‖R‖ < 1)
    (Y : NegHardySpace G →L[ℂ] HardySpace G) :
    R ∘L Y = Y ∘L negShift (posCharOfLeast hχ₁) ↔
      ∃ ψ₁ : HardySpace G,
        HasSum (fun n : ℕ ↦
          InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
            (negHardyBasis G (strictPosPow hχ₁ n))) Y :=
  ⟨lemeq2_mp hχ₁ hR, fun ⟨_, hY⟩ ↦ lemeq2_mpr hχ₁ hY⟩

end LemmaEq2

/-! ### 3. Supercritical Series Operator and Theorem `thm4` -/

section Theorem4

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- The rank-one series operator
`∑' n, q⁻¹ ^ n • rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n)`. -/
def supercriticalOperator {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (q : ℂ) (ψ : ℕ → HardySpace G) : HardySpace G →L[ℂ] NegHardySpace G :=
  ∑' n : ℕ,
    q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n)

/-- Definitional unfolding of `supercriticalOperator`. -/
theorem supercriticalOperator_def {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (q : ℂ) (ψ : ℕ → HardySpace G) :
    supercriticalOperator hχ₁ q ψ =
      ∑' n : ℕ,
        q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n) := by
  rfl

/-- Norm summability of the series defining `supercriticalOperator` when `1 < ‖q‖` and `ψ` is
uniformly bounded. -/
theorem summable_norm_supercriticalOperator {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {q : ℂ} (hq1 : 1 < ‖q‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M) :
    Summable (fun n : ℕ ↦
      ‖q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n)‖) := by
  have hinv_lt : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hgeom : Summable (fun n : ℕ ↦ ‖q‖⁻¹ ^ n * M) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg q)) hinv_lt).mul_right M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_smul, norm_pow, norm_inv, norm_rankOne_eq,
    (negHardyBasis G).orthonormal.norm_eq_one _, one_mul]
  exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (inv_nonneg.mpr (norm_nonneg q)) n)

/-- Operator-norm `HasSum` for `supercriticalOperator` when `1 < ‖q‖` and `ψ` is uniformly
bounded. -/
theorem hasSum_supercriticalOperator {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {q : ℂ} (hq1 : 1 < ‖q‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M) :
    HasSum
      (fun n : ℕ ↦
        q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
      (supercriticalOperator hχ₁ q ψ) :=
  (Summable.of_norm (summable_norm_supercriticalOperator hχ₁ hq1 hM)).hasSum

private lemma thm4_common_of_hasSum {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {q : ℂ} (hq1 : 1 < ‖q‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M)
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : HasSum
      (fun n : ℕ ↦
        q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
      A) :
    (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ ‖q‖ * M / (‖q‖ - 1) := by
  have hinv_lt : ‖q‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  refine ⟨?_, ?_, ?_⟩
  · intro f
    have heval := hA.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) f)
    rw [negHardySpanLeast_def]
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto heval ?_
    refine Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_
    rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_eq_smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)))
  · rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨fun n ↦ innerSL ℂ (ψ n),
      fun n ↦ q⁻¹ ^ n • negHardyBasis G (strictPosPow hχ₁ n), ?_, fun x ↦ ?_⟩
    · have hgeom : Summable (fun n : ℕ ↦ M * ‖q‖⁻¹ ^ n) :=
        (summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg q)) hinv_lt).mul_left M
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
      rw [innerSL_apply_norm, norm_smul, norm_pow, norm_inv,
        (negHardyBasis G).orthonormal.norm_eq_one _, mul_one]
      exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (inv_nonneg.mpr (norm_nonneg q)) n)
    · have heval := hA.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) x)
      refine heval.congr_fun fun n ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_eq_smul_apply,
        coe_innerSL_apply]
      rw [smul_comm]
  · have hnorm_sum := summable_norm_supercriticalOperator hχ₁ hq1 hM
    rw [← hA.tsum_eq]
    have hgeo : (1 - ‖q‖⁻¹)⁻¹ * M = ‖q‖ * M / (‖q‖ - 1) := by
      have hq0 : ‖q‖ ≠ 0 := by linarith
      have hqsub : ‖q‖ - 1 ≠ 0 := by linarith
      field_simp [hq0, hqsub]
    calc ‖∑' n : ℕ, q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n)‖
        ≤ ∑' n : ℕ, ‖q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖q‖⁻¹ ^ n * M := by
          refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_)
            ((summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg q)) hinv_lt).mul_right M)
          rw [norm_smul, norm_pow, norm_inv, norm_rankOne_eq,
            (negHardyBasis G).orthonormal.norm_eq_one _, one_mul]
          exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (inv_nonneg.mpr (norm_nonneg q)) n)
      _ = (∑' n : ℕ, ‖q‖⁻¹ ^ n) * M := tsum_mul_right
      _ = (1 - ‖q‖⁻¹)⁻¹ * M := by
          rw [tsum_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg q)) hinv_lt]
      _ = ‖q‖ * M / (‖q‖ - 1) := hgeo

private lemma thm4_necessity_hasSum {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) (hq1 : 1 < ‖μ (posCharOfLeast hχ₁)‖) :
    HasSum
      (fun n : ℕ ↦
        (μ (posCharOfLeast hχ₁))⁻¹ ^ n •
          InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n))
            ((ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
              (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))))
      A := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let q : ℂ := μ χ₁Pos
  let T : HardySpace G →L[ℂ] HardySpace G := ContinuousLinearMap.adjoint (posShift χ₁Pos)
  let ψ : ℕ → HardySpace G :=
    fun n ↦ (T ^ n) (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq1)
  have hsq0 : star q ≠ 0 := star_ne_zero.mpr hq0
  let R : HardySpace G →L[ℂ] HardySpace G := (star q)⁻¹ • T
  have hR_norm : ‖R‖ < 1 := by
    calc ‖R‖ = ‖(star q)⁻¹‖ * ‖T‖ := norm_smul ((star q)⁻¹) T
      _ ≤ ‖(star q)⁻¹‖ * 1 := by gcongr; exact opNorm_posShift_adjoint_le χ₁Pos
      _ = ‖q‖⁻¹ := by rw [mul_one, norm_inv, norm_star]
      _ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hRY : R ∘L ContinuousLinearMap.adjoint A =
      ContinuousLinearMap.adjoint A ∘L negShift χ₁Pos := by
    have hEq := (isMuHankelEq_iff μ A).mp (isMuHankelEq_of_isMuHankel hμ hA) χ₁Pos
    have hadj := congrArg ContinuousLinearMap.adjoint hEq
    rw [ContinuousLinearMap.adjoint_comp, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, starRingEnd_apply] at hadj
    have hadj' := congrArg (fun S ↦ (star q)⁻¹ • S) hadj
    rw [← ContinuousLinearMap.smul_comp, smul_smul] at hadj'
    change R ∘L ContinuousLinearMap.adjoint A =
      ((star q)⁻¹ * star q) • (ContinuousLinearMap.adjoint A ∘L negShift χ₁Pos) at hadj'
    rwa [inv_mul_cancel₀ hsq0, one_smul] at hadj'
  obtain ⟨ψ₁, hsum₁⟩ := (lemeq2 hχ₁ hR_norm (ContinuousLinearMap.adjoint A)).mp hRY
  have hψ₁ : ψ₁ = ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)) :=
    lemeq2_psi1 hχ₁ hsum₁
  have hRpow (n : ℕ) : (R ^ n) ψ₁ = (star q)⁻¹ ^ n • ψ n := by
    induction n with
    | zero =>
      simp [ψ, hψ₁]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change ((star q)⁻¹ • T) ((star q)⁻¹ ^ n • ψ n) =
        (star q)⁻¹ ^ (n + 1) • (T ^ (n + 1)) _
      rw [smul_apply, map_smul, smul_smul, ← pow_succ' (star q)⁻¹ n,
        ← mul_apply_eq_comp T (T ^ n), ← pow_succ' T n]
  have hadj_sum : HasSum
      (fun n : ℕ ↦
        ContinuousLinearMap.adjoint
          (InnerProductSpace.rankOne ℂ ((R ^ n) ψ₁)
            (negHardyBasis G (strictPosPow hχ₁ n))))
      (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint A)) :=
    hsum₁.map ContinuousLinearMap.adjoint.toAddMonoidHom ContinuousLinearMap.adjoint.continuous
  rw [ContinuousLinearMap.adjoint_adjoint] at hadj_sum
  change HasSum
    (fun n : ℕ ↦
      q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
    A
  refine hadj_sum.congr_fun fun n ↦ ?_
  rw [hRpow n]
  have hsm : InnerProductSpace.rankOne ℂ ((star q)⁻¹ ^ n • ψ n)
        (negHardyBasis G (strictPosPow hχ₁ n)) =
      (star q)⁻¹ ^ n •
        InnerProductSpace.rankOne ℂ (ψ n) (negHardyBasis G (strictPosPow hχ₁ n)) := by
    ext v
    simp only [rankOne_apply, smul_apply]
    rw [smul_comm]
  rw [hsm, map_smulₛₗ, starRingEnd_apply, adjoint_rankOne, star_pow, star_inv₀, star_star]

private lemma thm4_necessity_norm {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (A : HardySpace G →L[ℂ] NegHardySpace G) (n : ℕ) :
    let ψ : ℕ → HardySpace G :=
      fun k ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ k)
        (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
    ‖ψ n‖ ≤ ‖ψ 0‖ := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let T : HardySpace G →L[ℂ] HardySpace G := ContinuousLinearMap.adjoint (posShift χ₁Pos)
  let ψ : ℕ → HardySpace G :=
    fun k ↦ (T ^ k) (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
  have h0 : ψ 0 = ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)) := by
    simp [ψ]
  change ‖ψ n‖ ≤ ‖ψ 0‖
  rw [h0]
  induction n with
  | zero =>
    simp [ψ]
  | succ n ih =>
    have hsucc : ψ (n + 1) = T (ψ n) := by
      dsimp [ψ]
      rw [pow_succ', mul_apply_eq_comp]
    rw [hsucc]
    calc ‖T (ψ n)‖ ≤ ‖T‖ * ‖ψ n‖ := T.le_opNorm _
      _ ≤ 1 * ‖ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0))‖ :=
          mul_le_mul (opNorm_posShift_adjoint_le χ₁Pos) ih (norm_nonneg _) zero_le_one
      _ = ‖ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0))‖ := one_mul _

private lemma thm4_necessity_coeff {μ : positiveCone G → ℂ} {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    {A : HardySpace G →L[ℂ] NegHardySpace G} (hA : IsMuHankel μ a A)
    (n : ℕ) (χ : positiveCone G) :
    let ψ : ℕ → HardySpace G :=
      fun k ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ k)
        (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
    ⟪hardyBasis G χ, ψ n⟫_ℂ =
      star (μ (posCharOfLeast hχ₁ ^ n * χ) * a (posConeMulStrict χ (strictPosPow hχ₁ n))) := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let T : HardySpace G →L[ℂ] HardySpace G := ContinuousLinearMap.adjoint (posShift χ₁Pos)
  let ψ : ℕ → HardySpace G :=
    fun k ↦ (T ^ k) (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
  change ⟪hardyBasis G χ, ψ n⟫_ℂ =
    star (μ (χ₁Pos ^ n * χ) * a (posConeMulStrict χ (strictPosPow hχ₁ n)))
  induction n generalizing χ with
  | zero =>
    have h0 : ψ 0 = ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)) := by
      simp [ψ]
    rw [h0, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, Complex.star_def,
      (isMuHankel_iff μ a A).mp hA χ (strictPosPow hχ₁ 0), pow_zero, one_mul]
  | succ n ih =>
    have hsucc : ψ (n + 1) = T (ψ n) := by
      dsimp [ψ]
      rw [pow_succ', mul_apply_eq_comp]
    rw [hsucc, show T = ContinuousLinearMap.adjoint (posShift χ₁Pos) from rfl,
      ContinuousLinearMap.adjoint_inner_right, posShift_hardyBasis, ih (χ₁Pos * χ)]
    congr 2
    · rw [← mul_assoc, ← pow_succ]
    · congr 1
      refine Subtype.ext ?_
      simp only [coe_posConeMulStrict, Submonoid.coe_mul, coe_strictPosPow]
      rw [coe_posCharOfLeast, pow_succ' χ₁ (n + 1), pow_succ' χ₁ n]
      ac_rfl

/-- **Theorem `thm4` (necessity)**: if `A` is a bounded `μ`-Hankel operator with
`IsSemiCharacter μ` and `q := μ (posCharOfLeast hχ₁)` satisfies `1 < ‖q‖`, then setting
`ψ n := ((posShift (posCharOfLeast hχ₁)).adjoint ^ n) (A.adjoint (negHardyBasis G ...))`
(at `strictPosPow hχ₁ 0`) yields a norm-convergent rank-one series for `A` with `‖ψ n‖ ≤ ‖ψ 0‖`,
the Fourier coefficient relation, range inside `negHardySpanLeast hχ₁`, support of `a` inside
`{χ₁ ^ n | n : ℕ}`, nuclearity, and `‖A‖ ≤ ‖q‖ * ‖ψ 0‖ / (‖q‖ - 1)`. -/
theorem thm4_necessity {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A) (hq1 : 1 < ‖μ (posCharOfLeast hχ₁)‖) :
    let q : ℂ := μ (posCharOfLeast hχ₁)
    let ψ : ℕ → HardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
        (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
    HasSum
        (fun n : ℕ ↦
          q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        A ∧
      (∀ n : ℕ, ‖ψ n‖ ≤ ‖ψ 0‖) ∧
      (∀ (n : ℕ) (χ : positiveCone G),
        ⟪hardyBasis G χ, ψ n⟫_ℂ =
          star (μ (posCharOfLeast hχ₁ ^ n * χ) *
            a (posConeMulStrict χ (strictPosPow hχ₁ n)))) ∧
      (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      (∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
        ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ ‖q‖ * ‖ψ 0‖ / (‖q‖ - 1) := by
  let q : ℂ := μ (posCharOfLeast hχ₁)
  let ψ : ℕ → HardySpace G :=
    fun n ↦ (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) ^ n)
      (ContinuousLinearMap.adjoint A (negHardyBasis G (strictPosPow hχ₁ 0)))
  have hsum : HasSum
      (fun n : ℕ ↦
        q⁻¹ ^ n • InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
      A := thm4_necessity_hasSum hμ hχ₁ hA hq1
  have hnorm : ∀ n : ℕ, ‖ψ n‖ ≤ ‖ψ 0‖ := thm4_necessity_norm hχ₁ A
  have hcoeff : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star (μ (posCharOfLeast hχ₁ ^ n * χ) *
          a (posConeMulStrict χ (strictPosPow hχ₁ n))) :=
    thm4_necessity_coeff hχ₁ hA
  obtain ⟨hmem, hnuc, hbd⟩ :=
    thm4_common_of_hasSum hχ₁ (q := q) hq1 (ψ := ψ) (M := ‖ψ 0‖) hnorm hsum
  have hsupp : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0 := by
    intro ξ hξ
    have h0 := (isMuHankel_iff μ a A).mp hA 1 ξ
    rw [hμ.map_one, one_mul, posConeMulStrict_one] at h0
    rw [← h0]
    exact (mem_negHardySpanLeast_iff hχ₁ (A (hardyBasis G 1))).mp (hmem (hardyBasis G 1)) ξ hξ
  exact ⟨hsum, hnorm, hcoeff, hmem, hsupp, hnuc, hbd⟩

/-- **Theorem `thm4` (sufficiency for any series sum)**: given any `A` represented by the
supercritical rank-one series with `1 < ‖μ (posCharOfLeast hχ₁)‖`, uniform bound `‖ψ n‖ ≤ M`,
support condition `ha_supp`, and Fourier relation `h21`, `A` is a nuclear `μ`-Hankel operator with
symbol `a`, maps `HardySpace G` into `negHardySpanLeast hχ₁`, and satisfies
`‖A‖ ≤ ‖μ (posCharOfLeast hχ₁)‖ * M / (‖μ (posCharOfLeast hχ₁)‖ - 1)`. -/
theorem thm4_sufficiency_of_hasSum {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hq1 : 1 < ‖μ (posCharOfLeast hχ₁)‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha_supp : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0)
    (h21 : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star (μ (posCharOfLeast hχ₁ ^ n * χ) *
          a (posConeMulStrict χ (strictPosPow hχ₁ n))))
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : HasSum
      (fun n : ℕ ↦
        (μ (posCharOfLeast hχ₁))⁻¹ ^ n •
          InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
      A) :
    A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      IsMuHankel μ a A ∧
      (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      ‖A‖ ≤ ‖μ (posCharOfLeast hχ₁)‖ * M / (‖μ (posCharOfLeast hχ₁)‖ - 1) := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let q : ℂ := μ χ₁Pos
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq1)
  obtain ⟨hmem, hnuc, hbd⟩ := thm4_common_of_hasSum hχ₁ hq1 hM hA
  have hhank : IsMuHankel μ a A := by
    rw [isMuHankel_iff]
    intro χ ξ
    have heval := hA.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G χ))
    have hinner := heval.mapL (innerSL ℂ (negHardyBasis G ξ))
    by_cases hξ : ξ.1 ∈ Set.range (fun n : ℕ ↦ χ₁ ^ n)
    · obtain ⟨k, hk⟩ := (mem_range_pow_iff_strictPosPow hχ₁ ξ).mp hξ
      have hsingle : HasSum
          (fun n ↦
            (innerSL ℂ (negHardyBasis G ξ))
              ((ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G χ))
                (q⁻¹ ^ n •
                  InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))))
          (μ χ * a (posConeMulStrict χ ξ)) := by
        have hkk :
            (innerSL ℂ (negHardyBasis G ξ))
              ((ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G χ))
                (q⁻¹ ^ k •
                  InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ k)) (ψ k))) =
              μ χ * a (posConeMulStrict χ ξ) := by
          simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_apply,
            rankOne_eq_smul_apply, hk]
          have h11 : ⟪negHardyBasis G ξ, negHardyBasis G ξ⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, (negHardyBasis G).orthonormal.norm_eq_one _]
            norm_num
          have hψk : ⟪ψ k, hardyBasis G χ⟫_ℂ =
              μ (χ₁Pos ^ k * χ) * a (posConeMulStrict χ ξ) := by
            rw [← inner_conj_symm, h21 k χ, hk, starRingEnd_apply, star_star]
          have hμpow : μ (χ₁Pos ^ k) = q ^ k := by
            simpa [q] using hμ.toMonoidHom.map_pow χ₁Pos k
          rw [inner_smul_right (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), h11, mul_one, hψk,
            hμ.map_mul, hμpow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0,
            one_pow, one_mul]
        rw [← hkk]
        refine hasSum_single k fun n hn ↦ ?_
        simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_apply,
          rankOne_eq_smul_apply]
        have hne : ξ ≠ strictPosPow hχ₁ n := by
          intro heq
          rw [← hk] at heq
          exact hn (strictPosPow_injective hχ₁ heq.symm)
        rw [inner_smul_right (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
          (negHardyBasis G).orthonormal.inner_eq_zero hne, mul_zero, mul_zero]
      exact hinner.unique hsingle
    · have horth : ⟪negHardyBasis G ξ, A (hardyBasis G χ)⟫_ℂ = 0 :=
        (mem_negHardySpanLeast_iff hχ₁ (A (hardyBasis G χ))).mp (hmem (hardyBasis G χ)) ξ hξ
      have hid : (posConeMulStrict χ ξ).1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) := by
        have hξ' : (posConeStrictToPos ξ).1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) := by
          simpa only [coe_posConeStrictToPos] using hξ
        have hid' := (positiveCone_sdiff_powers_isIdeal hχ₁ hξ').2 χ
        simpa only [coe_posConeMulStrict, Submonoid.coe_mul, coe_posConeStrictToPos] using
          hid'
      rw [horth, ha_supp (posConeMulStrict χ ξ) hid, mul_zero]
  exact ⟨hnuc, hhank, hmem, hbd⟩

/-- **Theorem `thm4` (sufficiency)**: given `IsSemiCharacter μ`,
`1 < ‖μ (posCharOfLeast hχ₁)‖`, uniformly bounded `ψ : ℕ → HardySpace G`, `a` supported in
`{χ₁ ^ n | n : ℕ}`, and the Fourier relation `h21`, the series operator
`supercriticalOperator hχ₁ (μ (posCharOfLeast hχ₁)) ψ` converges in operator norm, defines a
nuclear `μ`-Hankel operator with symbol `a`, maps `HardySpace G` into `negHardySpanLeast hχ₁`,
and satisfies `‖A‖ ≤ ‖μ (posCharOfLeast hχ₁)‖ * M / (‖μ (posCharOfLeast hχ₁)‖ - 1)`. -/
theorem thm4_sufficiency {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    (hq1 : 1 < ‖μ (posCharOfLeast hχ₁)‖)
    {ψ : ℕ → HardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖ψ n‖ ≤ M)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha_supp : ∀ ξ : {ξ : PontryaginDual G // 1 < ξ},
      ξ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) → a ξ = 0)
    (h21 : ∀ (n : ℕ) (χ : positiveCone G),
      ⟪hardyBasis G χ, ψ n⟫_ℂ =
        star (μ (posCharOfLeast hχ₁ ^ n * χ) *
          a (posConeMulStrict χ (strictPosPow hχ₁ n)))) :
    let q : ℂ := μ (posCharOfLeast hχ₁)
    let A : HardySpace G →L[ℂ] NegHardySpace G := supercriticalOperator hχ₁ q ψ
    HasSum
        (fun n : ℕ ↦
          q⁻¹ ^ n •
            InnerProductSpace.rankOne ℂ (negHardyBasis G (strictPosPow hχ₁ n)) (ψ n))
        A ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      IsMuHankel μ a A ∧
      (∀ f : HardySpace G, A f ∈ negHardySpanLeast hχ₁) ∧
      ‖A‖ ≤ ‖q‖ * M / (‖q‖ - 1) := by
  have hsum := hasSum_supercriticalOperator hχ₁ hq1 hM
  obtain ⟨hnuc, hhank, hmem, hbd⟩ :=
    thm4_sufficiency_of_hasSum hμ hχ₁ hq1 hM ha_supp h21 hsum
  exact ⟨hsum, hnuc, hhank, hmem, hbd⟩

end Theorem4

end Papers.arxiv_2208_06215
