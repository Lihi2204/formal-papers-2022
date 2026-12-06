

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayden Julius, "Fixed product preserving
   mappings on Banach algebras", arXiv:2201.12912v2, https://arxiv.org/abs/2201.12912. Original
   paper copyright (c) 2022 Hayden Julius, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.DenseUnits
public import PaperLib.Analysis.BanachAlgebra.DiscreteConvolution
public import PaperLib.RingTheory.SimpleRing.JordanPrime
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import PaperLib.Analysis.BanachAlgebra.ConvolutionUltrapower
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Papers.arxiv_2201_12912.FiniteRank
import Papers.arxiv_2201_12912.Invertible

/-!
# Connections Between Fixed Elements and Dense-Unit Banach Algebras

This module formalizes Section 3 ("Connections between the fixed elements of Problem P") of Hayden
Julius, *Fixed product preserving mappings on Banach algebras* (`arXiv:2201.12912v2`), together
with a full diagnosis and repair of Proposition 3.1(2)–(3) in infinite dimensions, the open
operator- and invertibility-preserver problems, an infinite-dimensional non-dense unit operator
algebra remark, the replacement of real `C([0, 1], ℝ)` by complex `C([0, 1], ℂ)` in the
non-injective surjective counterexample, and an intended-domain joint witness on `C([0, 1], ℂ)`.

1. **Annihilator inclusion, regularity, and repaired invertibility**:
   `prop_three_one_part1` shows that any linear fixed-product preserver `φ : A →ₗ[𝕜] B` at
   `(c, d)` maps `Ring.leftAnnihilatorSubmodule 𝕜 c` into `Ring.leftAnnihilatorSubmodule 𝕜 d` and
   `Ring.rightAnnihilatorSubmodule 𝕜 c` into `Ring.rightAnnihilatorSubmodule 𝕜 d`. Under
   injectivity, left- or right-invertibility of `d` implies left- or right-regularity (trivial
   annihilators) of `c` (`prop_three_one_isRegular`), and strengthens to one- and two-sided
   invertibility when `FiniteDimensional 𝕜 A` holds (`prop_three_one_finiteDim`), or to `IsUnit c`
   when `A` is a complex Banach algebra and `φ` is bijective (`prop_three_one_banach_bijective`).
   Three counterexamples (under standard Lean axioms) refute the unrepaired claim that trivial
   annihilators or injective fixed-product preservation at a unit force invertibility in infinite
   dimensions, even inside commutative complex Banach algebras
   (`erratum_prop_three_one_regular_not_unit_counterexample`,
   `erratum_prop_three_one_alg_counterexample`, `erratum_prop_three_one_banach_counterexample`).
2. **Dense-unit Banach algebras**:
   Rieffel's criterion (`rieffel_dedekindFinite_of_dense_isUnit`) and simultaneous unit lifting
   on open balls (`lemma_three_two`) yield both parts of the dense-unit fixed-product theorem:
   for a bijective bounded `ℂ`-linear fixed-product preserver `φ : A →L[ℂ] A` on a complex Banach
   algebra with norm-dense unit group, `c = 0 ↔ d = 0` (`thm_three_three_part1`),
   `IsUnit c → IsUnit d` already holds assuming only surjectivity (`thm_three_three_part2_mp`),
   and `IsUnit c ↔ IsUnit d` holds under bijectivity (`thm_three_three_part2`, combined in
   `thm_three_three`).
3. **Open problems, operator algebra obstruction, and non-injective `C([0, 1], ℂ)` sharpness**:
   `remark_operatorAlgebra_lp_two_not_dense_isUnit` exhibits `B(ℓ²(ℕ, ℂ))` as a
   non-Dedekind-finite operator algebra without dense units; `ProblemThreeFour` and
   `ProblemThreeFive` formalize the two open problems of Section 3 alongside their
   partial/conditional reductions (`problemThreeFour_iff`,
   `thm_three_three_part1_finiteRank_operator`, `problemThreeFive_implies_thm_three_three_part2`);
   `map_ne_zero_of_isUnit_of_ne_zero` notes nonvanishing on units when `d ≠ 0`;
   `erratum_continuousMap_real_not_dense_isUnit` refutes unit-group density for real
   `C([0, 1], ℝ)`; `c01_complex_half_shift_counterexample` constructs Julius's half-shift
   endomorphism `f(x) ↦ f(x / 2)` on complex `C([0, 1], ℂ)` to witness the indispensability of
   injectivity in both parts; and `c01_complex_section3_joint_witness` jointly realizes all
   hypotheses and conclusions of the dense-unit theorem on `C([0, 1], ℂ)`.

## Main declarations

* `Papers.arxiv_2201_12912.prop_three_one_part1`,
  `Papers.arxiv_2201_12912.prop_three_one_isRegular`,
  `Papers.arxiv_2201_12912.prop_three_one_finiteDim`,
  `Papers.arxiv_2201_12912.prop_three_one_banach_bijective`: annihilator containment,
  unconditional regularity, and finite-dimensional / bijective-Banach repairs of invertibility.
* `Papers.arxiv_2201_12912.erratum_prop_three_one_regular_not_unit_counterexample`,
  `Papers.arxiv_2201_12912.erratum_prop_three_one_alg_counterexample`,
  `Papers.arxiv_2201_12912.erratum_prop_three_one_banach_counterexample`: counterexamples
  refuting the un-repaired infinite-dimensional invertibility claim.
* `Papers.arxiv_2201_12912.rieffel_dedekindFinite_of_dense_isUnit`,
  `Papers.arxiv_2201_12912.lemma_three_two`: Rieffel's direct-finiteness remark and
  simultaneous unit lifting on open balls.
* `Papers.arxiv_2201_12912.thm_three_three_part1`,
  `Papers.arxiv_2201_12912.thm_three_three_part2_mp`,
  `Papers.arxiv_2201_12912.thm_three_three_part2`,
  `Papers.arxiv_2201_12912.thm_three_three`: zero and unit equivalence in dense-unit Banach
  algebras (plus the surjective-only forward unit implication).
* `Papers.arxiv_2201_12912.remark_operatorAlgebra_lp_two_not_dense_isUnit`,
  `Papers.arxiv_2201_12912.ProblemThreeFour`,
  `Papers.arxiv_2201_12912.problemThreeFour_iff`,
  `Papers.arxiv_2201_12912.thm_three_three_part1_finiteRank_operator`,
  `Papers.arxiv_2201_12912.ProblemThreeFive`,
  `Papers.arxiv_2201_12912.problemThreeFive_def`,
  `Papers.arxiv_2201_12912.problemThreeFive_implies_thm_three_three_part2`: operator-algebra
  failure of dense units and the two open problems of Section 3.
* `Papers.arxiv_2201_12912.map_ne_zero_of_isUnit_of_ne_zero`,
  `Papers.arxiv_2201_12912.erratum_continuousMap_real_not_dense_isUnit`,
  `Papers.arxiv_2201_12912.c01_complex_half_shift_counterexample`,
  `Papers.arxiv_2201_12912.c01_complex_section3_joint_witness`: nonvanishing on units,
  refutation of real `C([0, 1], ℝ)` density, complex half-shift sharpness example, and joint
  intended-domain witness on `C([0, 1], ℂ)`.

## Source correspondence

* `main2.tex`:
  * Section 3, Proposition 3.1 (lines 123–142) —
    `Papers.arxiv_2201_12912.prop_three_one_part1`,
    `Papers.arxiv_2201_12912.prop_three_one_isRegular`,
    `Papers.arxiv_2201_12912.prop_three_one_finiteDim`,
    `Papers.arxiv_2201_12912.prop_three_one_banach_bijective`, and counterexamples
    `Papers.arxiv_2201_12912.erratum_prop_three_one_regular_not_unit_counterexample`,
    `Papers.arxiv_2201_12912.erratum_prop_three_one_alg_counterexample`,
    `Papers.arxiv_2201_12912.erratum_prop_three_one_banach_counterexample`.
  * Section 3, Rieffel remark (`main2.tex`, line 144) —
    `Papers.arxiv_2201_12912.rieffel_dedekindFinite_of_dense_isUnit`.
  * Section 3, Lemma 3.2 (lines 147–149) —
    `Papers.arxiv_2201_12912.lemma_three_two`.
  * Section 3, Theorem 3.3 (lines 156–162; injectivity remark, line 174) and
    `intro.tex` (Theorem 3.3, lines 37–43) —
    `Papers.arxiv_2201_12912.thm_three_three_part1`,
    `Papers.arxiv_2201_12912.thm_three_three_part2_mp`,
    `Papers.arxiv_2201_12912.thm_three_three_part2`,
    `Papers.arxiv_2201_12912.thm_three_three`.
  * Section 3, non-density remark for `B(X)` (`main2.tex`, line 201) —
    `Papers.arxiv_2201_12912.remark_operatorAlgebra_lp_two_not_dense_isUnit`.
  * Section 3, Problem 3.4 (`main2.tex`, lines 203–205) —
    `Papers.arxiv_2201_12912.ProblemThreeFour`,
    `Papers.arxiv_2201_12912.problemThreeFour_iff`,
    `Papers.arxiv_2201_12912.thm_three_three_part1_finiteRank_operator`.
  * Section 3, Problem 3.5 (`main2.tex`, lines 207–211) —
    `Papers.arxiv_2201_12912.ProblemThreeFive`,
    `Papers.arxiv_2201_12912.problemThreeFive_def`,
    `Papers.arxiv_2201_12912.problemThreeFive_implies_thm_three_three_part2`.
  * Section 3, bijectivity exploration and `C[0, 1]` example (`main2.tex`, lines 213–214) —
    `Papers.arxiv_2201_12912.map_ne_zero_of_isUnit_of_ne_zero`,
    `Papers.arxiv_2201_12912.erratum_continuousMap_real_not_dense_isUnit`,
    `Papers.arxiv_2201_12912.c01_complex_half_shift_counterexample`,
    `Papers.arxiv_2201_12912.c01_complex_section3_joint_witness`.
-/

public section

namespace Papers.arxiv_2201_12912

/-! ### 1. Annihilators, regularity, repairs, and infinite-dimensional counterexamples -/

section Annihilators

/-- A `𝕜`-linear fixed-product preserver `φ : A →ₗ[𝕜] B` at `(c, d)` sends the left and right
annihilator submodules of `c` into the corresponding annihilator submodules of `d`. -/
theorem prop_three_one_part1 {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₗ[𝕜] B) {c : A} {d : B}
    (hφ : IsFixedProductPreserving φ c d) :
    (Ring.leftAnnihilatorSubmodule 𝕜 c).map φ ≤ Ring.leftAnnihilatorSubmodule 𝕜 d ∧
      (Ring.rightAnnihilatorSubmodule 𝕜 c).map φ ≤ Ring.rightAnnihilatorSubmodule 𝕜 d :=
  ⟨φ.map_leftAnnihilatorSubmodule_le hφ, φ.map_rightAnnihilatorSubmodule_le hφ⟩

/-- Unconditional faithful replacement for the one- and two-sided invertibility claims in infinite
dimensions: if `φ : A →ₗ[𝕜] B` is injective and preserves fixed products at `(c, d)`, then left
(resp. right, resp. two-sided) invertibility of `d` forces `c` to be left-regular (resp.
right-regular, resp. both), equivalently trivializing its right (resp. left) annihilator. -/
theorem prop_three_one_isRegular {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₗ[𝕜] B) (hinj : Function.Injective φ) {c : A} {d : B}
    (hφ : IsFixedProductPreserving φ c d) :
    ((∃ y : B, y * d = 1) → IsLeftRegular c ∧ Ring.rightAnnihilatorSubmodule 𝕜 c = ⊥) ∧
      ((∃ y : B, d * y = 1) → IsRightRegular c ∧ Ring.leftAnnihilatorSubmodule 𝕜 c = ⊥) ∧
      (IsUnit d → IsLeftRegular c ∧ IsRightRegular c) := by
  have hleft : (∃ y : B, y * d = 1) →
      IsLeftRegular c ∧ Ring.rightAnnihilatorSubmodule 𝕜 c = ⊥ := fun hy ↦ by
    have hreg :=
      φ.toAddMonoidHom.isLeftRegular_of_isFixedProductPreserving_of_isLeftUnit hinj hφ hy
    exact ⟨hreg, (Ring.rightAnnihilatorSubmodule_eq_bot_iff 𝕜).mpr hreg⟩
  have hright : (∃ y : B, d * y = 1) →
      IsRightRegular c ∧ Ring.leftAnnihilatorSubmodule 𝕜 c = ⊥ := fun hy ↦ by
    have hreg :=
      φ.toAddMonoidHom.isRightRegular_of_isFixedProductPreserving_of_isRightUnit hinj hφ hy
    exact ⟨hreg, (Ring.leftAnnihilatorSubmodule_eq_bot_iff 𝕜).mpr hreg⟩
  refine ⟨hleft, hright, fun ⟨u, hu⟩ ↦ ?_⟩
  exact ⟨(hleft ⟨(u⁻¹ : Bˣ), hu ▸ u.inv_mul⟩).1, (hright ⟨(u⁻¹ : Bˣ), hu ▸ u.mul_inv⟩).1⟩

/-- Finite-dimensional repair of the annihilator invertibility conclusions: when
`FiniteDimensional 𝕜 A` holds, any injective `𝕜`-linear fixed-product preserver `φ : A →ₗ[𝕜] B`
at `(c, d)` lifts left, right, or two-sided invertibility of `d` to `c`. -/
theorem prop_three_one_finiteDim {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    [FiniteDimensional 𝕜 A] [Ring B] [Algebra 𝕜 B] (φ : A →ₗ[𝕜] B)
    (hinj : Function.Injective φ) {c : A} {d : B}
    (hφ : IsFixedProductPreserving φ c d) :
    ((∃ y : B, y * d = 1) → ∃ x : A, x * c = 1) ∧
      ((∃ y : B, d * y = 1) → ∃ x : A, c * x = 1) ∧
      (IsUnit d → IsUnit c) := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨u, hu⟩ :=
      φ.toAddMonoidHom.isUnit_of_isFixedProductPreserving_of_isLeftUnit 𝕜 hinj hφ hy
    exact ⟨(↑u⁻¹ : A), hu ▸ u.inv_mul⟩
  · obtain ⟨u, hu⟩ :=
      φ.toAddMonoidHom.isUnit_of_isFixedProductPreserving_of_isRightUnit 𝕜 hinj hφ hy
    exact ⟨(↑u⁻¹ : A), hu ▸ u.mul_inv⟩
  · exact φ.toAddMonoidHom.isUnit_of_isFixedProductPreserving_of_isUnit 𝕜 hinj hφ hd

/-- Banach-domain bijective repair of unit lifting: if `A` is a complete normed unital
`ℂ`-algebra and `φ : A →ₗ[ℂ] B` is a bijective `ℂ`-linear fixed-product preserver at `(c, d)`
with `IsUnit d`, then `IsUnit c`. -/
theorem prop_three_one_banach_bijective {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Ring B] [Algebra ℂ B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) : IsUnit c :=
  isUnit_of_bijective_isFixedProductPreserving_isUnit φ hbij hd hφ

/-- Counterexample in a commutative complex Banach algebra with dense unit group: even in
`C(Set.Icc (0 : ℝ) 1, ℂ)`, triviality of both left and right annihilators (`⊥`) does not imply
left, right, or two-sided invertibility. -/
theorem erratum_prop_three_one_regular_not_unit_counterexample :
    let A := C(Set.Icc (0 : ℝ) 1, ℂ)
    Dense {u : A | IsUnit u} ∧
      ∃ c : A, Ring.leftAnnihilatorSubmodule ℂ c = ⊥ ∧
        Ring.rightAnnihilatorSubmodule ℂ c = ⊥ ∧
        ¬ (∃ x : A, x * c = 1) ∧ ¬ (∃ x : A, c * x = 1) ∧ ¬ IsUnit c := by
  intro A
  obtain ⟨_, hdense, _, c, _, hc_not_unit, hc_lreg, hc_rreg, _, _⟩ :=
    ContinuousMap.witness_dense_isUnit_Icc_complex
  refine ⟨hdense, c, (Ring.leftAnnihilatorSubmodule_eq_bot_iff ℂ).mpr hc_rreg,
    (Ring.rightAnnihilatorSubmodule_eq_bot_iff ℂ).mpr hc_lreg, ?_, ?_, hc_not_unit⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, by rwa [mul_comm], hx⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, hx, by rwa [mul_comm]⟩, rfl⟩

/-- Purely algebraic counterexample to infinite-dimensional invertibility lifting: the canonical
embedding `Polynomial ℂ →ₗ[ℂ] RatFunc ℂ` is an injective unital `ℂ`-algebra homomorphism preserving
fixed products at `(X, algebraMap X)` where the target is a unit, yet `X` is neither left-,
right-, nor two-sided invertible in `Polynomial ℂ`. -/
theorem erratum_prop_three_one_alg_counterexample :
    let φ : Polynomial ℂ →ₗ[ℂ] RatFunc ℂ :=
      (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)).toLinearMap
    let c : Polynomial ℂ := Polynomial.X
    let d : RatFunc ℂ := φ c
    Function.Injective φ ∧ IsFixedProductPreserving φ c d ∧
      (∃ y : RatFunc ℂ, y * d = 1) ∧ (∃ y : RatFunc ℂ, d * y = 1) ∧ IsUnit d ∧
      ¬ (∃ x : Polynomial ℂ, x * c = 1) ∧ ¬ (∃ x : Polynomial ℂ, c * x = 1) ∧ ¬ IsUnit c := by
  intro φ c d
  have hinj : Function.Injective φ := RatFunc.algebraMap_injective ℂ
  have hfp : IsFixedProductPreserving φ c d :=
    IsFixedProductPreserving.of_ringHom (algebraMap (Polynomial ℂ) (RatFunc ℂ)) c
  have hd_ne : d ≠ 0 := fun h0 ↦
    Polynomial.X_ne_zero (hinj (h0.trans (map_zero φ).symm))
  have hd_unit : IsUnit d := isUnit_iff_ne_zero.mpr hd_ne
  obtain ⟨u, hu⟩ := hd_unit
  have hc_not_unit : ¬ IsUnit c := Polynomial.not_isUnit_X
  refine ⟨hinj, hfp, ⟨(↑u⁻¹ : RatFunc ℂ), hu ▸ u.inv_mul⟩,
    ⟨(↑u⁻¹ : RatFunc ℂ), hu ▸ u.mul_inv⟩, ⟨u, hu⟩, ?_, ?_, hc_not_unit⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, by rwa [mul_comm], hx⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, hx, by rwa [mul_comm]⟩, rfl⟩

/-- Unital complex Banach algebra counterexample to infinite-dimensional invertibility lifting:
embedding `ℓ¹(Multiplicative ℕ, ℂ)` isometrically into `ℓ¹(Multiplicative ℤ, ℂ)` yields an
injective continuous `ℂ`-linear fixed-product preserver at `(δ₁, δ₁)` with `δ₁` invertible in
`ℓ¹(Multiplicative ℤ, ℂ)`, yet neither left-, right-, nor two-sided invertible in
`ℓ¹(Multiplicative ℕ, ℂ)`. -/
theorem erratum_prop_three_one_banach_counterexample :
    let A := DiscreteConvolution.MonoidLpOneAlgebra ℂ (Multiplicative ℕ)
    let B := DiscreteConvolution.MonoidLpOneAlgebra ℂ (Multiplicative ℤ)
    ∃ (φ : A →L[ℂ] B) (c : A) (d : B),
      CompleteSpace A ∧ CompleteSpace B ∧
      Function.Injective φ ∧ IsFixedProductPreserving φ c d ∧
      (∃ y : B, y * d = 1) ∧ (∃ y : B, d * y = 1) ∧ IsUnit d ∧
      ¬ (∃ x : A, x * c = 1) ∧ ¬ (∃ x : A, c * x = 1) ∧ ¬ IsUnit c := by
  intro A B
  let ι : Multiplicative ℕ →* Multiplicative ℤ :=
    { toFun := fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℕ) : ℤ)
      map_one' := rfl
      map_mul' := fun x y ↦ by rw [toAdd_mul, Nat.cast_add, ofAdd_add] }
  have hinj_ι : Function.Injective ι := fun x y h ↦
    Multiplicative.toAdd.injective (Int.natCast_inj.mp (Multiplicative.ofAdd.injective h))
  let ψ : A →ₐ[ℂ] B := DiscreteConvolution.MonoidLpOneAlgebra.mapDomain ι
  let φ : A →L[ℂ] B :=
    { ψ.toLinearMap with
      cont := (DiscreteConvolution.MonoidLpOneAlgebra.isometry_mapDomain
        (𝕜 := ℂ) hinj_ι).continuous }
  have hinj : Function.Injective φ :=
    (DiscreteConvolution.MonoidLpOneAlgebra.isometry_mapDomain (𝕜 := ℂ) hinj_ι).injective
  let c : A := DiscreteConvolution.MonoidLpOneAlgebra.single (Multiplicative.ofAdd (1 : ℕ)) 1
  let d : B := φ c
  have hfp : IsFixedProductPreserving φ c d := fun a b hab ↦ by
    change ψ a * ψ b = ψ c
    rw [← map_mul, hab]
  have hd_eq : d =
      DiscreteConvolution.MonoidLpOneAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1 :=
    DiscreteConvolution.MonoidLpOneAlgebra.mapDomain_single ι (Multiplicative.ofAdd (1 : ℕ)) 1
  have hd_unit : IsUnit d := by
    rw [hd_eq]
    exact DiscreteConvolution.MonoidLpOneAlgebra.isUnit_single_of_isUnit
      (Group.isUnit (Multiplicative.ofAdd (1 : ℤ))) one_ne_zero
  obtain ⟨u, hu⟩ := hd_unit
  have hc_not_unit : ¬ IsUnit c :=
    DiscreteConvolution.MonoidLpOneAlgebra.not_isUnit_single_multiplicative_one
  refine ⟨φ, c, d, inferInstance, inferInstance, hinj, hfp,
    ⟨(↑u⁻¹ : B), hu ▸ u.inv_mul⟩, ⟨(↑u⁻¹ : B), hu ▸ u.mul_inv⟩, ⟨u, hu⟩,
    ?_, ?_, hc_not_unit⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, by rwa [mul_comm], hx⟩, rfl⟩
  · rintro ⟨x, hx⟩
    exact hc_not_unit ⟨⟨c, x, hx, by rwa [mul_comm]⟩, rfl⟩

end Annihilators

/-! ### 2. Dense-unit Banach algebras: Rieffel, open balls, and fixed-element equivalence -/

section DenseUnitTheorems

/-- A complete unital normed ring (in particular, a unital complex Banach algebra) whose group of
invertible elements is norm-dense is Dedekind-finite (`a * b = 1 → b * a = 1`). -/
theorem rieffel_dedekindFinite_of_dense_isUnit {A : Type*} [NormedRing A] [CompleteSpace A]
    (hdense : Dense {u : A | IsUnit u}) : IsDedekindFiniteMonoid A :=
  NormedRing.isDedekindFiniteMonoid_of_dense_isUnit hdense

/-- For any surjective continuous `ℂ`-linear endomorphism `φ : A →L[ℂ] A` of a unital complex
Banach algebra with norm-dense unit group, every open ball `Metric.ball a ε` (`0 < ε`) contains
a unit `s` whose image `φ s` is also a unit. -/
theorem lemma_three_two {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hdense : Dense {u : A | IsUnit u}) (φ : A →L[ℂ] A)
    (hsurj : Function.Surjective φ) (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Metric.ball a ε, IsUnit s ∧ IsUnit (φ s) :=
  ContinuousLinearMap.exists_mem_ball_isUnit_map hsurj hdense hdense a hε

/-- First conclusion of the dense-unit Banach algebra theorem: if `φ : A →L[ℂ] A` is a
bijective continuous `ℂ`-linear fixed-product preserver at `(c, d)` and the unit group of `A` is
norm-dense, then `c = 0 ↔ d = 0`. -/
theorem thm_three_three_part1 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hdense : Dense {u : A | IsUnit u}) {c d : A} (φ : A →L[ℂ] A)
    (hbij : Function.Bijective φ) (hφ : IsFixedProductPreserving φ c d) :
    c = 0 ↔ d = 0 := by
  refine ⟨fun hc ↦ ?_, fun hd ↦ ?_⟩
  · have h0 := hφ.apply (show (0 : A) * 0 = c by rw [mul_zero, hc])
    rw [map_zero, mul_zero] at h0
    exact h0.symm
  · obtain ⟨s, -, hs_unit, hφs_unit⟩ :=
      ContinuousLinearMap.exists_mem_open_isUnit_map hbij.surjective hdense hdense
        Units.isOpen ⟨1, isUnit_one⟩
    obtain ⟨us, rfl⟩ := hs_unit
    obtain ⟨vs, hvs⟩ := hφs_unit
    have hprod : φ (us : A) * φ ((↑us⁻¹ : A) * c) = 0 := by
      rw [← hd]
      exact hφ.apply (by rw [← mul_assoc, us.mul_inv, one_mul])
    have hinv_c : φ ((↑us⁻¹ : A) * c) = 0 := by
      have hmul := congrArg ((↑vs⁻¹ : A) * ·) hprod
      rwa [← mul_assoc, ← hvs, vs.inv_mul, one_mul, mul_zero] at hmul
    have hzero : (↑us⁻¹ : A) * c = 0 := hbij.injective (hinv_c.trans (map_zero φ).symm)
    have hmul := congrArg ((us : A) * ·) hzero
    rwa [← mul_assoc, us.mul_inv, one_mul, mul_zero] at hmul

/-- Forward unit implication without injectivity: if `φ : A →L[ℂ] A` is a surjective continuous
`ℂ`-linear fixed-product preserver at `(c, d)` on a unital complex Banach algebra with dense unit
group and `IsUnit c`, then `IsUnit d`. -/
theorem thm_three_three_part2_mp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (hdense : Dense {u : A | IsUnit u}) {c d : A} (φ : A →L[ℂ] A)
    (hsurj : Function.Surjective φ) (hφ : IsFixedProductPreserving φ c d)
    (hc : IsUnit c) : IsUnit d := by
  obtain ⟨uc, rfl⟩ := hc
  let U₀ : Set A := {u : A | IsUnit u} ∩ φ ⁻¹' {v : A | IsUnit v}
  have hU₀_open : IsOpen U₀ := Units.isOpen.inter (Units.isOpen.preimage φ.continuous)
  obtain ⟨s, -, hs_unit, hφs_unit⟩ :=
    ContinuousLinearMap.exists_mem_open_isUnit_map hsurj hdense hdense
      Units.isOpen ⟨1, isUnit_one⟩
  obtain ⟨us, rfl⟩ := hs_unit
  let V₀ : Set Aˣ := Units.val ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := hU₀_open.preimage Units.isOpenEmbedding_val.continuous
  have hV₀_ne : V₀.Nonempty := ⟨us, us.isUnit, hφs_unit⟩
  let g : Aˣ ≃ₜ Aˣ := (Homeomorph.inv Aˣ).trans (Homeomorph.mulRight uc)
  let W : Set A := Units.val '' (g '' V₀)
  have hW_open : IsOpen W := Units.isOpenMap_val _ (g.isOpenMap _ hV₀_open)
  have hW_ne : W.Nonempty := (hV₀_ne.image g).image Units.val
  obtain ⟨_, ⟨⟨_, ⟨_, ⟨t, htV₀, rfl⟩, rfl⟩, rfl⟩, hφg_unit⟩⟩ :=
    hdense.inter_open_nonempty (φ '' W) (φ.isOpenMap hsurj _ hW_open) (hW_ne.image φ)
  have hφt_unit : IsUnit (φ (t : A)) := htV₀.2
  have hg_val : ((g t : Aˣ) : A) = (↑t⁻¹ : A) * (uc : A) := by
    simp [g, Homeomorph.trans_apply, Homeomorph.coe_inv, Homeomorph.coe_mulRight]
  have hφg_unit' : IsUnit (φ ((↑t⁻¹ : A) * (uc : A))) := hg_val ▸ hφg_unit
  have hprod : φ (t : A) * φ ((↑t⁻¹ : A) * (uc : A)) = d :=
    hφ.apply (by rw [← mul_assoc, t.mul_inv, one_mul])
  rw [← hprod]
  exact hφt_unit.mul hφg_unit'

/-- Second conclusion of the dense-unit Banach algebra theorem: for a bijective continuous
`ℂ`-linear fixed-product preserver `φ : A →L[ℂ] A` at `(c, d)` on a unital complex Banach
algebra with norm-dense unit group, `IsUnit c ↔ IsUnit d`. -/
theorem thm_three_three_part2 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hdense : Dense {u : A | IsUnit u}) {c d : A} (φ : A →L[ℂ] A)
    (hbij : Function.Bijective φ) (hφ : IsFixedProductPreserving φ c d) :
    IsUnit c ↔ IsUnit d :=
  ⟨thm_three_three_part2_mp hdense φ hbij.surjective hφ,
    fun hd ↦ isUnit_of_bijective_isFixedProductPreserving_isUnit φ.toLinearMap hbij hd hφ⟩

/-- Main dense-unit fixed-product equivalence: for a bijective continuous `ℂ`-linear fixed-product
preserver `φ : A →L[ℂ] A` at `(c, d)` on a unital complex Banach algebra with norm-dense unit
group, both `c = 0 ↔ d = 0` and `IsUnit c ↔ IsUnit d` hold. -/
theorem thm_three_three {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (hdense : Dense {u : A | IsUnit u}) {c d : A} (φ : A →L[ℂ] A)
    (hbij : Function.Bijective φ) (hφ : IsFixedProductPreserving φ c d) :
    (c = 0 ↔ d = 0) ∧ (IsUnit c ↔ IsUnit d) :=
  ⟨thm_three_three_part1 hdense φ hbij hφ, thm_three_three_part2 hdense φ hbij hφ⟩

end DenseUnitTheorems

/-! ### 3. Operator algebra obstruction and open problems of Section 3 -/

section OpenProblems

universe u

/-- Infinite-dimensional operator algebras do not in general have norm-dense unit groups or
Dedekind-finiteness: realized on `H = lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem remark_operatorAlgebra_lp_two_not_dense_isUnit :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ¬ FiniteDimensional ℂ H ∧
      ¬ Dense {T : H →L[ℂ] H | IsUnit T} ∧
      ¬ IsDedekindFiniteMonoid (H →L[ℂ] H) :=
  ⟨lp.not_finiteDimensional_l2_nat_complex,
    ContinuousLinearMap.not_dense_isUnit_lp_two_nat,
    ContinuousLinearMap.not_isDedekindFiniteMonoid_lp_two_nat⟩

/-- **Problem 3.4** (`arXiv:2201.12912`): does the conclusion `(c = 0 ↔ d = 0) ∧
(IsUnit c ↔ IsUnit d)` of the dense-unit theorem remain valid on `X →L[ℂ] X` for every
infinite-dimensional complex Banach space `X` and every bijective continuous `ℂ`-linear
fixed-product preserver? -/
@[expose]
def ProblemThreeFour : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ¬ FiniteDimensional ℂ X →
    ∀ (c d : X →L[ℂ] X) (φ : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)),
      Function.Bijective φ → IsFixedProductPreserving φ c d →
      (c = 0 ↔ d = 0) ∧ (IsUnit c ↔ IsUnit d)

/-- Unconditionally, the directions `c = 0 → d = 0` and `IsUnit d → IsUnit c` already hold in
Problem 3.4, so `ProblemThreeFour` reduces to `d = 0 → c = 0` and `IsUnit c → IsUnit d`. -/
theorem problemThreeFour_iff :
    ProblemThreeFour.{u} ↔
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
        ¬ FiniteDimensional ℂ X →
        ∀ (c d : X →L[ℂ] X) (φ : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)),
          Function.Bijective φ → IsFixedProductPreserving φ c d →
          (d = 0 → c = 0) ∧ (IsUnit c → IsUnit d) := by
  refine ⟨fun h X _ _ _ hinf c d φ hbij hφ ↦ ?_, fun h X _ _ _ hinf c d φ hbij hφ ↦ ?_⟩
  · obtain ⟨h0, hu⟩ := h X hinf c d φ hbij hφ
    exact ⟨h0.mpr, hu.mp⟩
  · obtain ⟨hd0, huc⟩ := h X hinf c d φ hbij hφ
    refine ⟨⟨fun hc ↦ ?_, hd0⟩, ⟨huc, fun hd ↦ ?_⟩⟩
    · have h0 := hφ.apply (show (0 : X →L[ℂ] X) * 0 = c by rw [mul_zero, hc])
      rw [map_zero, mul_zero] at h0
      exact h0.symm
    · exact isUnit_of_bijective_isFixedProductPreserving_isUnit φ.toLinearMap hbij hd hφ

/-- Partial unconditional case of Problem 3.4 from Section 2: if `c : X →L[ℂ] X` has finite rank
on an infinite-dimensional complex Banach space `X` and `φ : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)` is a
bijective `ℂ`-linear fixed-product preserver at `(c, d)`, then `c = 0 ↔ d = 0`. -/
theorem thm_three_three_part1_finiteRank_operator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (hinf : ¬ FiniteDimensional ℂ X)
    {c d : X →L[ℂ] X} (hc : (c : X →ₗ[ℂ] X).HasFiniteRange)
    (φ : (X →L[ℂ] X) →L[ℂ] (X →L[ℂ] X)) (hbij : Function.Bijective φ)
    (hφ : IsFixedProductPreserving φ c d) : c = 0 ↔ d = 0 := by
  have hnt : Nontrivial X := by
    by_contra hnot
    have hss := not_nontrivial_iff_subsingleton.mp hnot
    exact hinf inferInstance
  let _ := ContinuousLinearMap.isPrimeRing ℂ X
  obtain ⟨α, _, _, _, hD⟩ := thm_two_two_fixedTarget hinf φ.toLinearMap hbij hc hφ
  refine ⟨fun hc0 ↦ ?_, fun hd0 ↦ ?_⟩
  · rw [hD, hc0, map_zero, smul_zero]
  · rw [hd0] at hD
    have hD' := hD.symm
    rw [smul_eq_zero] at hD'
    rcases hD' with hα0 | hφc0
    · exact False.elim (α.ne_zero hα0)
    · exact hbij.injective (hφc0.trans (map_zero φ.toLinearMap).symm)

/-- **Problem 3.5** (`arXiv:2201.12912`): under the dense-unit Banach algebra hypotheses, does
`d ≠ 0` already imply that `φ` preserves invertibility (`∀ x : A, IsUnit x → IsUnit (φ x)`)? -/
@[expose]
def ProblemThreeFive : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Dense {u : A | IsUnit u} →
    ∀ (c d : A) (φ : A →L[ℂ] A),
      Function.Bijective φ → IsFixedProductPreserving φ c d → d ≠ 0 →
      ∀ x : A, IsUnit x → IsUnit (φ x)

/-- Definitional equality for `ProblemThreeFive`. -/
theorem problemThreeFive_def :
    ProblemThreeFive.{u} =
      (∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
        Dense {u : A | IsUnit u} →
        ∀ (c d : A) (φ : A →L[ℂ] A),
          Function.Bijective φ → IsFixedProductPreserving φ c d → d ≠ 0 →
          ∀ x : A, IsUnit x → IsUnit (φ x)) :=
  rfl

/-- Conditional consequence justifying the suspicion preceding Problem 3.5: assuming
`ProblemThreeFive`, whenever `IsUnit c` in a dense-unit Banach algebra, `d` must be a unit. -/
theorem problemThreeFive_implies_thm_three_three_part2 {A : Type u} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (hP : ProblemThreeFive.{u})
    (hdense : Dense {u : A | IsUnit u}) {c d : A} (φ : A →L[ℂ] A)
    (hbij : Function.Bijective φ) (hφ : IsFixedProductPreserving φ c d)
    (hc : IsUnit c) : IsUnit d := by
  by_cases hnt : Nontrivial A
  · have hc_ne : c ≠ 0 := hc.ne_zero
    have hd_ne : d ≠ 0 := mt (thm_three_three_part1 hdense φ hbij hφ).mpr hc_ne
    have hpres := hP A hdense c d φ hbij hφ hd_ne
    have hprod : φ c * φ 1 = d := hφ.apply (mul_one c)
    rw [← hprod]
    exact (hpres c hc).mul (hpres 1 isUnit_one)
  · have hss : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact (Subsingleton.elim d 1).symm ▸ isUnit_one

end OpenProblems

/-! ### 4. Surjectivity without injectivity, real vs. complex `C([0, 1])`, and joint witness -/

section CounterexamplesAndWitness

/-- If an additive map `φ : A →+ B` between unital rings preserves fixed products at `(c, d)` with
`d ≠ 0`, then `φ t ≠ 0` for every unit `t : A`. -/
theorem map_ne_zero_of_isUnit_of_ne_zero {A B : Type*} [Ring A] [Ring B] (φ : A →+ B)
    {c : A} {d : B} (hφ : IsFixedProductPreserving φ c d) (hd : d ≠ 0) {t : A}
    (ht : IsUnit t) : φ t ≠ 0 := by
  intro h0
  obtain ⟨u, rfl⟩ := ht
  have hprod := hφ.apply (show (u : A) * ((↑u⁻¹ : A) * c) = c by
    rw [← mul_assoc, u.mul_inv, one_mul])
  rw [h0, zero_mul] at hprod
  exact hd hprod.symm

/-- Counterexample showing non-density of units in real `C(Set.Icc (0 : ℝ) 1, ℝ)`: the group
of invertible elements is not norm-dense and the topological stable rank equals `2`. -/
theorem erratum_continuousMap_real_not_dense_isUnit :
    ¬ Dense {f : C(Set.Icc (0 : ℝ) 1, ℝ) | IsUnit f} ∧
      Ring.topologicalStableRank C(Set.Icc (0 : ℝ) 1, ℝ) = 2 :=
  ⟨ContinuousMap.not_dense_isUnit_Icc_real zero_lt_one,
    Ring.topologicalStableRank_continuousMap_Icc_of_lt zero_lt_one⟩

private noncomputable def halfIntervalMap : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩,
    (continuous_subtype_val.div_const 2).subtype_mk
      fun x ↦ by constructor <;> linarith [x.2.1, x.2.2]⟩

private noncomputable def doubleClampIntervalMap : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨min 1 (2 * x.1), by
      constructor
      · exact le_min zero_le_one (by linarith [x.2.1])
      · exact min_le_left _ _⟩,
    (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk
      fun x ↦ ⟨le_min zero_le_one (by dsimp; linarith [x.2.1]), min_le_left _ _⟩⟩

private noncomputable def halfShiftCLM :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  { (ContinuousMap.compRightAlgHom ℂ ℂ halfIntervalMap).toLinearMap with
    cont := ContinuousMap.compRightAlgHom_continuous ℂ ℂ halfIntervalMap }

/-- Repaired complex half-shift counterexample on `A = C(Set.Icc (0 : ℝ) 1, ℂ)`: the unit group
of `A` is norm-dense, and `φ(f)(x) = f(x / 2)` is a surjective continuous unital `ℂ`-algebra
endomorphism whose kernel consists precisely of all continuous functions vanishing on `[0, 1 / 2]`.
In particular, injectivity is indispensable both for `d = 0 → c = 0` and for `IsUnit d → IsUnit c`
(contrasting with `thm_three_three_part2_mp`). -/
theorem c01_complex_half_shift_counterexample :
    let A := C(Set.Icc (0 : ℝ) 1, ℂ)
    CompleteSpace A ∧
      Dense {u : A | IsUnit u} ∧
      ∃ φ : A →L[ℂ] A,
        (∀ (f : A) (x : Set.Icc (0 : ℝ) 1),
          φ f x = f ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩) ∧
        φ 1 = 1 ∧
        (∀ f g : A, φ (f * g) = φ f * φ g) ∧
        Function.Surjective φ ∧
        (∀ f : A, IsUnit f → IsUnit (φ f)) ∧
        (∀ f : A, φ f = 0 ↔ ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 2 → f x = 0) ∧
        (∃ c₁ : A, c₁ ≠ 0 ∧ IsFixedProductPreserving φ c₁ 0) ∧
        (∃ c₂ : A, ¬ IsUnit c₂ ∧ IsFixedProductPreserving φ c₂ 1 ∧ IsUnit (1 : A)) := by
  intro A
  let φ : A →L[ℂ] A := halfShiftCLM
  have hφ_apply : ∀ (f : A) (x : Set.Icc (0 : ℝ) 1),
      φ f x = f ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩ :=
    fun _ _ ↦ rfl
  have hφ_one : φ 1 = 1 :=
    (ContinuousMap.compRightAlgHom ℂ ℂ halfIntervalMap).map_one
  have hφ_mul : ∀ f g : A, φ (f * g) = φ f * φ g := fun f g ↦
    (ContinuousMap.compRightAlgHom ℂ ℂ halfIntervalMap).map_mul f g
  have hsurj : Function.Surjective φ := fun g ↦ by
    refine ⟨ContinuousMap.compRightAlgHom ℂ ℂ doubleClampIntervalMap g, ?_⟩
    ext x
    rw [hφ_apply]
    exact congrArg g (Subtype.ext (show min 1 (2 * (x.1 / 2)) = x.1 by
      rw [mul_div_cancel₀ _ (by norm_num), min_eq_right x.2.2]))
  have hpres_unit : ∀ f : A, IsUnit f → IsUnit (φ f) := fun f ⟨u, hu⟩ ↦ by
    subst hu
    refine ⟨⟨φ (u : A), φ (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
    · rw [← hφ_mul, u.mul_inv, hφ_one]
    · rw [← hφ_mul, u.inv_mul, hφ_one]
  have hker : ∀ f : A, φ f = 0 ↔ ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 2 → f x = 0 := fun f ↦ by
    refine ⟨fun hf x hx ↦ ?_, fun hvan ↦ ?_⟩
    · let y : Set.Icc (0 : ℝ) 1 := ⟨2 * x.1, by linarith [x.2.1], by linarith⟩
      have hhy : halfIntervalMap y = x := Subtype.ext (by
        change (2 * x.1) / 2 = x.1; ring)
      have h0 := congrArg (fun g : A ↦ g y) hf
      change φ f y = 0 at h0
      rw [← h0, hφ_apply]
      congr 1
      exact hhy.symm
    · ext x
      rw [hφ_apply]
      exact hvan _ (by change x.1 / 2 ≤ 1 / 2; linarith [x.2.2])
  let c₁ : A :=
    ⟨fun x ↦ ((max 0 (x.1 - 1 / 2) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_subtype_val.sub continuous_const))⟩
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun g : A ↦ g ⟨1, by norm_num, by norm_num⟩) h
    have heval : c₁ ⟨1, by norm_num, by norm_num⟩ = ((1 / 2 : ℝ) : ℂ) := by
      change ((max (0 : ℝ) (1 - 1 / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ)
      norm_num
    rw [heval, ContinuousMap.zero_apply] at h1
    have hre := congrArg Complex.re h1
    norm_num at hre
  have hφc₁ : φ c₁ = 0 := (hker c₁).mpr fun x hx ↦ by
    change ((max (0 : ℝ) (x.1 - 1 / 2) : ℝ) : ℂ) = 0
    have hmax : max (0 : ℝ) (x.1 - 1 / 2) = 0 := max_eq_left (by linarith)
    rw [hmax]
    simp
  have hc₁_fp : IsFixedProductPreserving φ c₁ 0 := fun a b hab ↦ by
    rw [← hφ_mul, hab, hφc₁]
  let c₂ : A :=
    ⟨fun x ↦ ((min 1 (2 * (1 - x.1)) : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_subtype_val)))⟩
  have hc₂_not_unit : ¬ IsUnit c₂ := fun hu ↦ by
    have h1 : c₂ ⟨1, by norm_num, by norm_num⟩ = 0 := by
      change ((min (1 : ℝ) (2 * (1 - 1)) : ℝ) : ℂ) = 0
      norm_num
    exact (ContinuousMap.isUnit_iff_forall_ne_zero c₂).mp hu
      ⟨1, by norm_num, by norm_num⟩ h1
  have hφc₂ : φ c₂ = 1 := by
    ext x
    rw [hφ_apply]
    change ((min (1 : ℝ) (2 * (1 - x.1 / 2)) : ℝ) : ℂ) = 1
    have hmin : min (1 : ℝ) (2 * (1 - x.1 / 2)) = 1 :=
      min_eq_left (by linarith [x.2.2])
    rw [hmin]
    simp
  have hc₂_fp : IsFixedProductPreserving φ c₂ 1 := fun a b hab ↦ by
    rw [← hφ_mul, hab, hφc₂]
  exact ⟨inferInstance, ContinuousMap.dense_isUnit_Icc_complex 0 1, φ, hφ_apply, hφ_one,
    hφ_mul, hsurj, hpres_unit, hker, ⟨c₁, hc₁_ne, hc₁_fp⟩,
    ⟨c₂, hc₂_not_unit, hc₂_fp, isUnit_one⟩⟩

private noncomputable def hatBumpC01 (k : ℕ) (i : Fin k) :
    C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ ((max 0 (1 - (k : ℝ) * |x.1 - (i.1 : ℝ) / (k : ℝ)|) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.max
      (continuous_const.sub (continuous_const.mul
        ((continuous_subtype_val.sub continuous_const).abs))))⟩

private lemma not_finiteDimensional_c01_complex :
    ¬ FiniteDimensional ℂ C(Set.Icc (0 : ℝ) 1, ℂ) := by
  intro hfd
  let N := Module.finrank ℂ C(Set.Icc (0 : ℝ) 1, ℂ)
  let k : ℕ := N + 1
  have hk_pos : 0 < k := Nat.succ_pos N
  have hkR_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let pts : Fin k → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨(i.1 : ℝ) / (k : ℝ),
      div_nonneg (Nat.cast_nonneg _) hkR_pos.le,
      (div_le_one hkR_pos).mpr (by exact_mod_cast i.isLt.le)⟩
  have heval : ∀ i j : Fin k,
      hatBumpC01 k i (pts j) = if i = j then (1 : ℂ) else 0 := fun i j ↦ by
    change ((max (0 : ℝ) (1 - (k : ℝ) * |(j.1 : ℝ) / (k : ℝ) - (i.1 : ℝ) / (k : ℝ)|) : ℝ) : ℂ) =
      if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
      have hne : (j.1 : ℝ) ≠ (i.1 : ℝ) := fun h ↦ hij (Fin.ext (by exact_mod_cast h.symm))
      have hdiff_ge : (1 : ℝ) ≤ |(j.1 : ℝ) - (i.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hji : j.1 + 1 ≤ i.1 := by exact_mod_cast hlt
          have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hji
          push_cast at h1
          rw [abs_of_neg (by linarith)]
          linarith
        · have hij' : i.1 + 1 ≤ j.1 := by exact_mod_cast hgt
          have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij'
          push_cast at h1
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hscaled : (1 : ℝ) ≤ (k : ℝ) * |(j.1 : ℝ) / (k : ℝ) - (i.1 : ℝ) / (k : ℝ)| := by
        have heq : |(j.1 : ℝ) / (k : ℝ) - (i.1 : ℝ) / (k : ℝ)| =
            |(j.1 : ℝ) - (i.1 : ℝ)| / (k : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hkR_pos]
        rw [heq, mul_div_cancel₀ _ hkR_pos.ne']
        exact hdiff_ge
      have hmax : max (0 : ℝ) (1 - (k : ℝ) * |(j.1 : ℝ) / (k : ℝ) - (i.1 : ℝ) / (k : ℝ)|) = 0 :=
        max_eq_left (by linarith)
      rw [hmax]
      simp
  have hli : LinearIndependent ℂ (hatBumpC01 k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℂ) ↦ f (pts j)) hc
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hj
    have hsum : (∑ i : Fin k, c i * hatBumpC01 k i (pts j)) = c j := by
      simp [heval]
    exact hsum.symm.trans hj
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  change N + 1 ≤ N at hle
  omega

private noncomputable def revIntervalMap : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨1 - x.1, by constructor <;> linarith [x.2.1, x.2.2]⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk
      fun x ↦ by dsimp; constructor <;> linarith [x.2.1, x.2.2]⟩

private noncomputable def scaledRevCLM :
    C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Set.Icc (0 : ℝ) 1, ℂ) :=
  (2 : ℂ) •
    { (ContinuousMap.compRightAlgHom ℂ ℂ revIntervalMap).toLinearMap with
      cont := ContinuousMap.compRightAlgHom_continuous ℂ ℂ revIntervalMap }

/-- Intended-domain joint witness for Section 3 on the infinite-dimensional complex Banach
algebra `A = C(Set.Icc (0 : ℝ) 1, ℂ)`: the unit group is norm-dense, `A` is Dedekind-finite, and
the non-multiplicative, non-scalar-identity bijective continuous `ℂ`-linear map
`φ(f)(x) = 2 * f(1 - x)` jointly realizes `thm_three_three` across a nonzero regular non-unit
fixed pair `(c₀, d₀)` and a non-constant unit pair `(c₁, d₁)`. -/
theorem c01_complex_section3_joint_witness :
    let A := C(Set.Icc (0 : ℝ) 1, ℂ)
    ¬ FiniteDimensional ℂ A ∧
      CompleteSpace A ∧
      Dense {u : A | IsUnit u} ∧
      IsDedekindFiniteMonoid A ∧
      ∃ (φ : A →L[ℂ] A) (c₀ d₀ c₁ d₁ : A),
        Function.Bijective φ ∧ φ 1 ≠ 1 ∧
        (¬ ∃ α : ℂ, φ = α • ContinuousLinearMap.id ℂ A) ∧
        c₀ ≠ 0 ∧ ¬ IsUnit c₀ ∧ IsLeftRegular c₀ ∧ IsRightRegular c₀ ∧
        IsFixedProductPreserving φ c₀ d₀ ∧ d₀ ≠ 0 ∧ ¬ IsUnit d₀ ∧
        IsUnit c₁ ∧ IsFixedProductPreserving φ c₁ d₁ ∧ IsUnit d₁ := by
  intro A
  let φ : A →L[ℂ] A := scaledRevCLM
  let flip : A →ₐ[ℂ] A := ContinuousMap.compRightAlgHom ℂ ℂ revIntervalMap
  have hφ_eq : ∀ f : A, φ f = (2 : ℂ) • flip f := fun _ ↦ rfl
  have hflip_invol : ∀ f : A, flip (flip f) = f := fun f ↦ by
    ext x
    change f ⟨1 - (1 - x.1), _⟩ = f x
    congr 1
    exact Subtype.ext (by ring)
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ (2 : ℂ)⁻¹ • flip g, fun f ↦ ?_,
        fun g ↦ ?_⟩
    · dsimp only
      rw [hφ_eq f, map_smul, hflip_invol f, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num,
        one_smul]
    · dsimp only
      rw [hφ_eq ((2 : ℂ)⁻¹ • flip g), map_smul, hflip_invol g, smul_smul,
        show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  have hφ1_ne : φ 1 ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun g : A ↦ g ⟨0, by norm_num, by norm_num⟩) h
    have hval : φ 1 ⟨0, by norm_num, by norm_num⟩ = 2 := by
      rw [hφ_eq 1, map_one, ContinuousMap.coe_smul, Pi.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
    rw [hval, ContinuousMap.one_apply] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  have hnot_scalar : ¬ ∃ α : ℂ, φ = α • ContinuousLinearMap.id ℂ A := by
    rintro ⟨α, hα⟩
    let gId : A := ⟨fun x ↦ (x.1 : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    have h0 := congrArg (fun L : A →L[ℂ] A ↦ L gId ⟨0, by norm_num, by norm_num⟩) hα
    have hL0 : φ gId ⟨0, by norm_num, by norm_num⟩ = 2 := by
      rw [hφ_eq gId, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      change (2 : ℂ) * ((1 - (0 : ℝ) : ℝ) : ℂ) = 2
      norm_num
    have hR0 : (α • ContinuousLinearMap.id ℂ A) gId ⟨0, by norm_num, by norm_num⟩ = 0 := by
      change α * ((0 : ℝ) : ℂ) = 0
      simp
    rw [hL0, hR0] at h0
    norm_num at h0
  obtain ⟨_, hdense, hdf, c₀, _, hc₀_not_unit, hc₀_lreg, hc₀_rreg, _, _⟩ :=
    ContinuousMap.witness_dense_isUnit_Icc_complex
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ by
    have hreg := hc₀_lreg (a₁ := (1 : A)) (a₂ := (0 : A)) (by
      dsimp only
      rw [h, zero_mul, zero_mul])
    have h0 := congrArg (fun g : A ↦ g ⟨0, by norm_num, by norm_num⟩) hreg
    change (1 : ℂ) = 0 at h0
    exact one_ne_zero h0
  let d₀ : A := (4 : ℂ) • flip c₀
  have hc₀_fp : IsFixedProductPreserving φ c₀ d₀ := fun a b hab ↦ by
    rw [hφ_eq a, hφ_eq b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← map_mul,
      hab]
    norm_num [d₀]
  have hd₀_ne : d₀ ≠ 0 := mt (thm_three_three_part1 hdense φ hbij hc₀_fp).mpr hc₀_ne
  have hd₀_not_unit : ¬ IsUnit d₀ := fun hd₀ ↦
    hc₀_not_unit ((thm_three_three_part2 hdense φ hbij hc₀_fp).mpr hd₀)
  let c₁ : A := ⟨fun x ↦ ((1 + x.1 : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_const.add continuous_subtype_val)⟩
  have hc₁_unit : IsUnit c₁ := (ContinuousMap.isUnit_iff_forall_ne_zero c₁).mpr fun x h0 ↦ by
    have hre := congrArg Complex.re h0
    change 1 + x.1 = 0 at hre
    linarith [x.2.1]
  let d₁ : A := (4 : ℂ) • flip c₁
  have hc₁_fp : IsFixedProductPreserving φ c₁ d₁ := fun a b hab ↦ by
    rw [hφ_eq a, hφ_eq b, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← map_mul,
      hab]
    norm_num [d₁]
  have hd₁_unit : IsUnit d₁ := (thm_three_three_part2 hdense φ hbij hc₁_fp).mp hc₁_unit
  exact ⟨not_finiteDimensional_c01_complex, inferInstance, hdense, hdf,
    φ, c₀, d₀, c₁, d₁, hbij, hφ1_ne, hnot_scalar, hc₀_ne, hc₀_not_unit, hc₀_lreg, hc₀_rreg,
    hc₀_fp, hd₀_ne, hd₀_not_unit, hc₁_unit, hc₁_fp, hd₁_unit⟩

end CounterexamplesAndWitness

end Papers.arxiv_2201_12912
