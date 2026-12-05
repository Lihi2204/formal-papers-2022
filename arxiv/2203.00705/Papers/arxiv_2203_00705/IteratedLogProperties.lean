module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.WreathCoordinateAlgebra
public import Mathlib.Topology.Algebra.FilterBasis

import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Stepwise Galois Properties, Topologies, and Counterexamples for Iterated Logarithms

Formalization of the auxiliary coefficient differential equations for $y$ and $z_a$, the stepwise
Picard--Vessiot and locally Picard--Vessiot structure of $E = F(y, \{z_a \mid a \in C\})$ over
$F(y)$ with Galois groups $G(E_a / F(y)) \simeq C$ and $G(E / F(y)) \simeq \mathrm{Map}(C, C)$,
the Krull and IPV-stabilizer group topologies on differential Galois groups `Derivation.diffGal`,
Zariski-closed sets in the wreath coordinate ring $C[\{X_c \mid c \in C\}, Y]$, and the
counterexample showing that `shiftDiffGalSubgroup` is proper, Krull-closed, IPV-stabilizer-closed,
and Zariski-closed with trivial fixed field `⊥`, formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».diffEq_ratFunc_X`,
  `Papers.«arxiv-2203.00705».diffEq_y_add_C_add_one`,
  `Papers.«arxiv-2203.00705».diffEq_leading_coeff_iteratedLog`: auxiliary linear differential
  equations satisfied by the coefficients $t$, $y + a + 1$, and $(y + a)t$.
- `Papers.«arxiv-2203.00705».isPicardVessiotExt_iteratedLogSubfieldAt_over_logSubfield`,
  `Papers.«arxiv-2203.00705».diffGalIteratedLogAtEquiv`,
  `Papers.«arxiv-2203.00705».exists_isPVSubfield_finset_iteratedLog_over_logSubfield`,
  `Papers.«arxiv-2203.00705».diffGalIteratedLogOverFyEquiv`: stepwise Picard--Vessiot and
  locally Picard--Vessiot properties over $F(y)$ and Galois group isomorphisms $G(E_a/F(y)) \simeq
  C$ and $G(E/F(y)) \simeq \mathrm{Map}(C, C)$.
- `Papers.«arxiv-2203.00705».diffGalKrullTopology`,
  `Papers.«arxiv-2203.00705».isTopologicalGroup_diffGalKrull`,
  `Papers.«arxiv-2203.00705».diffGalIPVTopology`,
  `Papers.«arxiv-2203.00705».isTopologicalGroup_diffGalIPV`: Krull and IPV-stabilizer
  topologies on `Derivation.diffGal`.
- `Papers.«arxiv-2203.00705».isClosed_shiftDiffGalSubgroup_krull`,
  `Papers.«arxiv-2203.00705».isClosed_shiftDiffGalSubgroup_ipv`,
  `Papers.«arxiv-2203.00705».IsWreathZariskiClosed`,
  `Papers.«arxiv-2203.00705».isWreathZariskiClosed_shiftSubgroup`,
  `Papers.«arxiv-2203.00705».shiftDiffGalSubgroup_ne_top`,
  `Papers.«arxiv-2203.00705».shiftDiffGalSubgroup_counterexample_to_topological_fundamental`:
  closure properties of `shiftDiffGalSubgroup` and counterexample to the unrestricted topological
  fundamental theorem for normal LIPV extensions.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 4 (`\label{S:example}`, lines 293--303): auxiliary differential equations satisfied by the
  coefficients $t$, $y + a + 1$, and $(y + a)t$.
- Section 4 (`\label{S:example}`, lines 325--341): locally Picard--Vessiot structure of $E/F(y)$
  and the differential Galois groups $G(E_a/F(y)) \simeq \mathbb{G}_a(C)$ and
  $G(E/F(y)) \simeq \mathrm{Map}(C, C)$.
- Section 4 (`\label{S:example}`, lines 353--385) and Section 5 (`\label{T:Fundamental}`,
  lines 623--636): Krull-closed, IPV-stabilizer-closed, and Zariski-closed counterexample witness
  via `shiftDiffGalSubgroup` (see `README.md#formalization-notes`).
-/

public section

open scoped IntermediateField MvPolynomial Topology

namespace Papers.arxiv_2203_00705

attribute [local instance 2000] Ring.toIntAlgebra

/-! ### Part 1: Auxiliary coefficient differential equations -/

section CoefficientDiffEqs

/-- The rational-function indeterminate `t = RatFunc.X` satisfies `Y'' = 0`. -/
theorem diffEq_ratFunc_X {C Ω : Type*} [Field C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω} (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω) :
    D_Ω (D_Ω (algebraMap (RatFunc C) Ω RatFunc.X)) = 0 := by
  rw [h_ext, ratFuncDeriv_X, map_one, D_Ω.map_one_eq_zero]

/-- For `y' = t⁻¹` and `a : C`, the element `y + a + 1` satisfies `t Y'' + Y' = 0`. -/
theorem diffEq_y_add_C_add_one {C Ω : Type*} [Field C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω} (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) (a : C) :
    algebraMap (RatFunc C) Ω RatFunc.X *
        D_Ω (D_Ω (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1)) +
      D_Ω (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) = 0 := by
  have hderiv : D_Ω (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) = D_Ω y := by
    rw [map_add, map_add, h_ext, ratFuncDeriv_C, map_zero, D_Ω.map_one_eq_zero, add_zero, add_zero]
  rw [hderiv]
  exact diffEq_log h_ext hy

/-- For `y' = t⁻¹` and `a : C`, the leading coefficient `(y + a) * t` satisfies
`t Y''' + Y'' = 0`. -/
theorem diffEq_leading_coeff_iteratedLog {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) (a : C) :
    algebraMap (RatFunc C) Ω RatFunc.X *
        D_Ω (D_Ω (D_Ω ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
          algebraMap (RatFunc C) Ω RatFunc.X))) +
      D_Ω (D_Ω ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)) = 0 := by
  have ht_ne : algebraMap (RatFunc C) Ω RatFunc.X ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc C) Ω) (algebraMap (RatFunc C) Ω).injective).mpr
      RatFunc.X_ne_zero
  have hDC : D_Ω (algebraMap (RatFunc C) Ω (RatFunc.C a)) = 0 := by
    rw [h_ext, ratFuncDeriv_C, map_zero]
  have hDu : D_Ω ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1 := by
    rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul, map_add, hDC, add_zero, hy, h_ext, ratFuncDeriv_X,
      map_one, mul_one, mul_inv_cancel₀ ht_ne]
  rw [hDu]
  exact diffEq_y_add_C_add_one h_ext hy a

end CoefficientDiffEqs

/-! ### Part 2: Stepwise Galois groups and locally PV property of `E / F(y)` -/

section StepwiseGaloisOverFy

/-- `logSubfield C y` is contained in `iteratedLogSubfieldAt C y z a`. -/
theorem logSubfield_le_iteratedLogSubfieldAt (C : Type*) [Field C] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) (a : C) :
    logSubfield C y ≤ iteratedLogSubfieldAt C y z a :=
  IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl))

/-- `iteratedLogSubfieldAt C y z a` is contained in `iteratedLogSubfield C y z`. -/
theorem iteratedLogSubfieldAt_le_iteratedLogSubfield (C : Type*) [Field C] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) (a : C) :
    iteratedLogSubfieldAt C y z a ≤ iteratedLogSubfield C y z := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  intro w hw
  rcases hw with hw | hw
  · rw [hw]
    exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)
  · rw [hw]
    exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)

/-- `logSubfield C y` is contained in `iteratedLogSubfield C y z`. -/
theorem logSubfield_le_iteratedLogSubfield (C : Type*) [Field C] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) :
    logSubfield C y ≤ iteratedLogSubfield C y z :=
  IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl))

/-- `logSubfield C y` is a differential intermediate field when `y' = t⁻¹`. -/
theorem isDifferentialIntermediateField_logSubfield {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    (logSubfield C y).IsDifferentialIntermediateField D_Ω := by
  rw [logSubfield_eq_diffAdjoin h_ext hy]
  exact isDifferentialIntermediateField_diffAdjoin h_ext {y}

/-- `iteratedLogSubfieldAt C y z a` is a differential intermediate field. -/
theorem isDifferentialIntermediateField_iteratedLogSubfieldAt {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C) :
    (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω := by
  have hFy_diff := isDifferentialIntermediateField_logSubfield h_ext hy
  have hle := logSubfield_le_iteratedLogSubfieldAt C y z a
  have hEa_eq : iteratedLogSubfieldAt C y z a =
      IntermediateField.adjoin (RatFunc C)
        (((logSubfield C y : IntermediateField (RatFunc C) Ω) : Set Ω) ∪ {z a}) := by
    refine le_antisymm ?_ ?_
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      intro w hw
      rcases hw with hw | hw
      · rw [hw]
        exact IntermediateField.subset_adjoin (RatFunc C) _
          (Or.inl (IntermediateField.mem_adjoin_simple_self (RatFunc C) y))
      · rw [hw]
        exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
    · rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · exact hle hw
      · rw [hw]
        exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
  have hdz : D_Ω (z a) ∈ logSubfield C y := by
    rw [hz a]
    exact (logSubfield C y).inv_mem ((logSubfield C y).mul_mem
      ((logSubfield C y).add_mem (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)
        ((logSubfield C y).algebraMap_mem _))
      ((logSubfield C y).algebraMap_mem _))
  rw [hEa_eq]
  exact Derivation.isDifferential_adjoin_of_isPrimitive hFy_diff ⟨⟨D_Ω (z a), hdz⟩, rfl⟩

/-- `iteratedLogSubfieldAt C y z a` (`E_a = F(y, z_a)`) is a Picard--Vessiot extension of
`logSubfield C y` (`F(y)`). -/
theorem isPicardVessiotExt_iteratedLogSubfieldAt_over_logSubfield {C Ω : Type*}
    [Field C] [CharZero C] [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C)
    (hFy_diff : (logSubfield C y).IsDifferentialIntermediateField D_Ω)
    (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
    IsPicardVessiotExt hFy_diff.restrictDerivation hEa_diff.restrictDerivation := by
  obtain ⟨_, _, _, hPV⟩ := isPVSubfieldStep_logSubfield_iteratedLogSubfieldAt h_ext h_nnc hy hz a
  exact hPV

private lemma diffGalIteratedLogEquiv_spec {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (σ : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :
    (((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω
        (RatFunc.C (wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op σ))))) ∧
    (∀ a : C,
      ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z (a + wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
        (MulOpposite.op σ))) +
        algebraMap (RatFunc C) Ω
          (RatFunc.C (wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
            (MulOpposite.op σ)) a))) := by
  classical
  have hact := diffGal_log_iterated_action h_nnc hy hz hE_diff σ
  let b : C := hact.1.choose
  have hb : ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) =
      y + algebraMap (RatFunc C) Ω (RatFunc.C b) := hact.1.choose_spec
  let f : C → C := fun a => (hact.2 b hb a).choose
  have hf : ∀ a : C,
      ((σ : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z (a + b) + algebraMap (RatFunc C) Ω (RatFunc.C (f a)) := fun a =>
    (hact.2 b hb a).choose_spec
  have heq := diffGalIteratedLogEquiv_op_eq_mkWreath h_ext h_nnc hy hz hE_diff σ f b hb hf
  rw [heq, wreathShift_mkWreath, wreathMap_mkWreath]
  exact ⟨hb, hf⟩

private lemma exists_diffGalAt_shift {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    (y : Ω) {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {a : C} (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
      Derivation.diffGal (logSubfield C y) hEa_diff.restrictDerivation) :
    ∃ c : C,
      let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
        (IntermediateField.inclusion
          (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra
      ((σ : iteratedLogSubfieldAt C y z a ≃ₐ[logSubfield C y] iteratedLogSubfieldAt C y z a)
        ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩ : Ω) =
      z a + algebraMap (RatFunc C) Ω (RatFunc.C c) := by
  let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra
  let Ea := iteratedLogSubfieldAt C y z a
  let Fy := logSubfield C y
  let zEa : Ea := ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩
  have hdz_mem : D_Ω (z a) ∈ Fy := by
    rw [hz a]
    exact Fy.inv_mem (Fy.mul_mem
      (Fy.add_mem (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)
        (Fy.algebraMap_mem _))
      (Fy.algebraMap_mem _))
  let dzFy : Fy := ⟨D_Ω (z a), hdz_mem⟩
  have hdz_eq : hEa_diff.restrictDerivation zEa = algebraMap Fy Ea dzFy :=
    Subtype.ext rfl
  have hD_σz : D_Ω (((σ : Ea ≃ₐ[Fy] Ea) zEa : Ea) : Ω) = D_Ω (z a) := by
    have h1 : (hEa_diff.restrictDerivation ((σ : Ea ≃ₐ[Fy] Ea) zEa) : Ω) =
        (((σ : Ea ≃ₐ[Fy] Ea) (hEa_diff.restrictDerivation zEa) : Ea) : Ω) :=
      congrArg Subtype.val (σ.2 zEa).symm
    change D_Ω (((σ : Ea ≃ₐ[Fy] Ea) zEa : Ea) : Ω) = _ at h1
    rw [h1, hdz_eq, (σ : Ea ≃ₐ[Fy] Ea).commutes]
    rfl
  have hz_const : (((σ : Ea ≃ₐ[Fy] Ea) zEa : Ea) : Ω) - z a ∈ D_Ω.constantSubring := by
    rw [Derivation.mem_constantSubring_iff, map_sub, hD_σz, sub_self]
  obtain ⟨c_rf, hc_rf, hc_rf_eq⟩ := h_nnc _ hz_const
  obtain ⟨c, rfl⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hc_rf
  exact ⟨c, by linear_combination -hc_rf_eq⟩

private noncomputable def diffGalAtShift {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    (y : Ω) {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {a : C} (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
      Derivation.diffGal (logSubfield C y) hEa_diff.restrictDerivation) : C :=
  (exists_diffGalAt_shift h_nnc y hz hEa_diff σ).choose

private lemma diffGalAtShift_spec {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    (y : Ω) {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {a : C} (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
      Derivation.diffGal (logSubfield C y) hEa_diff.restrictDerivation) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
    ((σ : iteratedLogSubfieldAt C y z a ≃ₐ[logSubfield C y] iteratedLogSubfieldAt C y z a)
      ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩ : Ω) =
      z a + algebraMap (RatFunc C) Ω (RatFunc.C (diffGalAtShift h_nnc y hz hEa_diff σ)) :=
  (exists_diffGalAt_shift h_nnc y hz hEa_diff σ).choose_spec

private lemma adjoin_pair_iteratedLogSubfieldAt_eq_top {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) (a : C) :
    let Ea := iteratedLogSubfieldAt C y z a
    let yEa : Ea := ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
    let zEa : Ea := ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩
    IntermediateField.adjoin (RatFunc C) ({yEa, zEa} : Set Ea) = ⊤ := by
  intro Ea yEa zEa
  rw [eq_top_iff]
  intro w _
  let L : IntermediateField (RatFunc C) Ω :=
    { carrier := {x : Ω | ∃ hx : x ∈ Ea,
        (⟨x, hx⟩ : Ea) ∈ IntermediateField.adjoin (RatFunc C) ({yEa, zEa} : Set Ea)}
      zero_mem' := ⟨Ea.zero_mem, zero_mem _⟩
      one_mem' := ⟨Ea.one_mem, one_mem _⟩
      add_mem' := fun {x₁ x₂} ⟨hx₁, hx₁'⟩ ⟨hx₂, hx₂'⟩ =>
        ⟨Ea.add_mem hx₁ hx₂, add_mem hx₁' hx₂'⟩
      mul_mem' := fun {x₁ x₂} ⟨hx₁, hx₁'⟩ ⟨hx₂, hx₂'⟩ =>
        ⟨Ea.mul_mem hx₁ hx₂, mul_mem hx₁' hx₂'⟩
      inv_mem' := fun _ ⟨hx, hx'⟩ => ⟨Ea.inv_mem hx, inv_mem hx'⟩
      algebraMap_mem' := fun f => ⟨Ea.algebraMap_mem f, algebraMap_mem _ f⟩ }
  have hEa_le : Ea ≤ L := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro v hv
    rcases hv with hv | hv
    · rw [hv]; exact ⟨yEa.2, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
    · rw [hv]; exact ⟨zEa.2, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩
  exact (hEa_le w.2).2

private lemma mem_iteratedLogSubfieldAt_of_map_generators {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {y : Ω} {z : C → Ω} {a : C}
    (φ : iteratedLogSubfield C y z →ₐ[RatFunc C] iteratedLogSubfield C y z)
    (hφy : (φ ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ : Ω) ∈
      iteratedLogSubfieldAt C y z a)
    (hφz : (φ ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) ∈
      iteratedLogSubfieldAt C y z a) :
    ∀ u : iteratedLogSubfieldAt C y z a,
      (φ ⟨u.1, iteratedLogSubfieldAt_le_iteratedLogSubfield C y z a u.2⟩ : Ω) ∈
        iteratedLogSubfieldAt C y z a := by
  let F := RatFunc C
  let Ea := iteratedLogSubfieldAt C y z a
  let E := iteratedLogSubfield C y z
  have hEaE := iteratedLogSubfieldAt_le_iteratedLogSubfield C y z a
  let yEa : Ea := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
  let zEa : Ea := ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr rfl)⟩
  let subEa : IntermediateField F Ea :=
    { carrier := {w : Ea | (φ ⟨w.1, hEaE w.2⟩ : Ω) ∈ Ea}
      zero_mem' := by change (φ 0 : Ω) ∈ Ea; rw [map_zero]; exact Ea.zero_mem
      one_mem' := by change (φ 1 : Ω) ∈ Ea; rw [map_one]; exact Ea.one_mem
      add_mem' := fun {u₁ u₂} h₁ h₂ => by
        change (φ (⟨u₁.1, hEaE u₁.2⟩ + ⟨u₂.1, hEaE u₂.2⟩) : Ω) ∈ Ea
        rw [map_add]; exact Ea.add_mem h₁ h₂
      mul_mem' := fun {u₁ u₂} h₁ h₂ => by
        change (φ (⟨u₁.1, hEaE u₁.2⟩ * ⟨u₂.1, hEaE u₂.2⟩) : Ω) ∈ Ea
        rw [map_mul]; exact Ea.mul_mem h₁ h₂
      inv_mem' := fun {u₁} h₁ => by
        change (φ (⟨u₁.1, hEaE u₁.2⟩)⁻¹ : Ω) ∈ Ea
        rw [map_inv₀]; exact Ea.inv_mem h₁
      algebraMap_mem' := fun f => by
        change (φ (algebraMap F E f) : Ω) ∈ Ea
        rw [φ.commutes]; exact Ea.algebraMap_mem f }
  have htop : IntermediateField.adjoin F ({yEa, zEa} : Set Ea) ≤ subEa := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with hw | hw
    · rw [hw]; exact hφy
    · rw [hw]; exact hφz
  rw [adjoin_pair_iteratedLogSubfieldAt_eq_top y z a] at htop
  exact fun u => htop IntermediateField.mem_top

/-- **Stepwise Differential Galois Group `G(E_a / F(y)) ≃ C`**: for every `a : C`, the
differential Galois group of `E_a = F(y, z_a)` over `F(y)` is canonically isomorphic to the
additive group `Multiplicative C`, sending `σ` to `c` where `σ(z_a) = z_a + c`. -/
noncomputable def diffGalIteratedLogAtEquiv {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {a : C} (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
    Derivation.diffGal (logSubfield C y) hEa_diff.restrictDerivation ≃* Multiplicative C := by
  classical
  let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
    (IntermediateField.inclusion
      (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra
  let _ : IsScalarTower (RatFunc C) (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := RatFunc C
  let Fy := logSubfield C y
  let Ea := iteratedLogSubfieldAt C y z a
  let E := iteratedLogSubfield C y z
  let yEa : Ea := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
  let zEa : Ea := ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr rfl)⟩
  have hyEa_alg : yEa = algebraMap Fy Ea ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ := rfl
  let c_of := diffGalAtShift h_nnc y hz hEa_diff
  have hc_spec := diffGalAtShift_spec h_nnc y hz hEa_diff
  let toFun : Derivation.diffGal Fy hEa_diff.restrictDerivation → Multiplicative C := fun σ =>
    Multiplicative.ofAdd (c_of σ)
  have h_inj : Function.Injective toFun := by
    intro σ₁ σ₂ h12
    have hc_eq : c_of σ₁ = c_of σ₂ := congrArg Multiplicative.toAdd h12
    apply Subtype.ext
    let σ₁F : Ea →ₐ[F] Ea := ((σ₁ : Ea ≃ₐ[Fy] Ea).toAlgHom).restrictScalars F
    let σ₂F : Ea →ₐ[F] Ea := ((σ₂ : Ea ≃ₐ[Fy] Ea).toAlgHom).restrictScalars F
    have hF : σ₁F = σ₂F := by
      have hEa_eq : Ea = IntermediateField.adjoin F ({y, z a} : Set Ω) := rfl
      apply IntermediateField.algHom_ext_of_eq_adjoin F hEa_eq
      intro u hu
      rcases hu with rfl | hu
      · change (σ₁ : Ea ≃ₐ[Fy] Ea) yEa = (σ₂ : Ea ≃ₐ[Fy] Ea) yEa
        rw [hyEa_alg, (σ₁ : Ea ≃ₐ[Fy] Ea).commutes, (σ₂ : Ea ≃ₐ[Fy] Ea).commutes]
      · have hu_eq : ∀ h, (⟨u, h⟩ : Ea) = zEa :=
          fun _ => Subtype.ext (Set.mem_singleton_iff.mp hu)
        rw [hu_eq]
        exact Subtype.ext ((hc_spec σ₁).trans (by
          change z a + algebraMap F Ω (RatFunc.C (c_of σ₁)) = _
          rw [hc_eq]
          exact (hc_spec σ₂).symm))
    exact AlgEquiv.ext fun x => AlgHom.congr_fun hF x
  have h_mul : ∀ σ τ : Derivation.diffGal Fy hEa_diff.restrictDerivation,
      toFun (σ * τ) = toFun σ * toFun τ := by
    intro σ τ
    change Multiplicative.ofAdd (c_of (σ * τ)) = Multiplicative.ofAdd (c_of σ + c_of τ)
    congr 1
    have h1 : ((σ : Ea ≃ₐ[Fy] Ea) ((τ : Ea ≃ₐ[Fy] Ea) zEa) : Ω) =
        z a + algebraMap F Ω (RatFunc.C (c_of (σ * τ))) := hc_spec (σ * τ)
    have hτ_sub : (τ : Ea ≃ₐ[Fy] Ea) zEa = zEa + algebraMap F Ea (RatFunc.C (c_of τ)) :=
      Subtype.ext (hc_spec τ)
    have hcomm : ∀ r : F, (σ : Ea ≃ₐ[Fy] Ea) (algebraMap F Ea r) = algebraMap F Ea r := fun r =>
      ((σ : Ea ≃ₐ[Fy] Ea).restrictScalars F).commutes r
    rw [hτ_sub, map_add, hcomm, Ea.coe_add, hc_spec σ] at h1
    change z a + algebraMap F Ω (RatFunc.C (c_of σ)) + algebraMap F Ω (RatFunc.C (c_of τ)) =
      z a + algebraMap F Ω (RatFunc.C (c_of (σ * τ))) at h1
    have hC : algebraMap F Ω (RatFunc.C (c_of (σ * τ))) =
        algebraMap F Ω (RatFunc.C (c_of σ + c_of τ)) := by
      rw [map_add, map_add]
      linear_combination -h1
    exact RatFunc.C_injective ((algebraMap F Ω).injective hC)
  have h_surj : Function.Surjective toFun := by
    intro c
    let c₀ := Multiplicative.toAdd c
    have hE_diff := isDifferentialIntermediateField_iteratedLogSubfield h_ext hy hz
    have h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
    obtain ⟨σE, hσE_y, hσE_z⟩ :=
      exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep (fun _ => c₀) 0
    let yE : E := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
    let zEa_E : E := ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩
    have hσEy_eq : (σE : E ≃ₐ[F] E) yE = yE := Subtype.ext (by
      rw [hσE_y, map_zero, map_zero, add_zero])
    have hσEz_eq : (σE : E ≃ₐ[F] E) zEa_E = zEa_E + algebraMap F E (RatFunc.C c₀) :=
      Subtype.ext (by
        have hza := hσE_z a
        rwa [add_zero] at hza)
    have hσE_inv_y : ((σE : E ≃ₐ[F] E).symm yE : Ω) = y := by
      have h1 := congrArg (σE : E ≃ₐ[F] E).symm hσEy_eq
      rw [(σE : E ≃ₐ[F] E).symm_apply_apply] at h1
      exact (congrArg Subtype.val h1).symm
    have hσE_inv_z : ((σE : E ≃ₐ[F] E).symm zEa_E : Ω) =
        z a - algebraMap F Ω (RatFunc.C c₀) := by
      have h1 := congrArg (σE : E ≃ₐ[F] E).symm hσEz_eq
      rw [(σE : E ≃ₐ[F] E).symm_apply_apply, map_add,
        (σE : E ≃ₐ[F] E).symm.commutes] at h1
      have h2 := congrArg Subtype.val h1
      change z a = ((σE : E ≃ₐ[F] E).symm zEa_E : Ω) + algebraMap F Ω (RatFunc.C c₀) at h2
      linear_combination -h2
    have hEaE : Ea ≤ E := iteratedLogSubfieldAt_le_iteratedLogSubfield C y z a
    have hpres : ∀ u : Ea, ((σE : E ≃ₐ[F] E) ⟨u.1, hEaE u.2⟩ : Ω) ∈ Ea :=
      mem_iteratedLogSubfieldAt_of_map_generators (σE : E ≃ₐ[F] E).toAlgHom
        (by change ((σE : E ≃ₐ[F] E) yE : Ω) ∈ Ea; rw [hσEy_eq]; exact yEa.2)
        (by
          change ((σE : E ≃ₐ[F] E) zEa_E : Ω) ∈ Ea
          rw [hσEz_eq]
          exact Ea.add_mem zEa.2 (Ea.algebraMap_mem (RatFunc.C c₀)))
    have hpres_inv : ∀ u : Ea, ((σE : E ≃ₐ[F] E).symm ⟨u.1, hEaE u.2⟩ : Ω) ∈ Ea :=
      mem_iteratedLogSubfieldAt_of_map_generators (σE : E ≃ₐ[F] E).symm.toAlgHom
        (by change ((σE : E ≃ₐ[F] E).symm yE : Ω) ∈ Ea; rw [hσE_inv_y]; exact yEa.2)
        (by
          change ((σE : E ≃ₐ[F] E).symm zEa_E : Ω) ∈ Ea
          rw [hσE_inv_z]
          exact Ea.sub_mem zEa.2 (Ea.algebraMap_mem (RatFunc.C c₀)))
    let τF : Ea ≃ₐ[F] Ea :=
      { toFun := fun u => ⟨((σE : E ≃ₐ[F] E) ⟨u.1, hEaE u.2⟩ : Ω), hpres u⟩
        invFun := fun u => ⟨((σE : E ≃ₐ[F] E).symm ⟨u.1, hEaE u.2⟩ : Ω), hpres_inv u⟩
        left_inv := fun u => Subtype.ext (by
          exact congrArg (Subtype.val : E → Ω)
            ((σE : E ≃ₐ[F] E).symm_apply_apply ⟨u.1, hEaE u.2⟩))
        right_inv := fun u => Subtype.ext (by
          exact congrArg (Subtype.val : E → Ω)
            ((σE : E ≃ₐ[F] E).apply_symm_apply ⟨u.1, hEaE u.2⟩))
        map_mul' := fun u v => Subtype.ext (by
          exact congrArg (Subtype.val : E → Ω)
            (map_mul (σE : E ≃ₐ[F] E) ⟨u.1, hEaE u.2⟩ ⟨v.1, hEaE v.2⟩))
        map_add' := fun u v => Subtype.ext (by
          exact congrArg (Subtype.val : E → Ω)
            (map_add (σE : E ≃ₐ[F] E) ⟨u.1, hEaE u.2⟩ ⟨v.1, hEaE v.2⟩))
        commutes' := fun f => Subtype.ext (by
          exact congrArg (Subtype.val : E → Ω)
            ((σE : E ≃ₐ[F] E).commutes f)) }
    have hτF_comm_Fy : ∀ w : Fy, τF (algebraMap Fy Ea w) = algebraMap Fy Ea w := fun w => by
      let f₁ : Fy →ₐ[F] Ea := IsScalarTower.toAlgHom F Fy Ea
      let f₂ : Fy →ₐ[F] Ea := τF.toAlgHom.comp (IsScalarTower.toAlgHom F Fy Ea)
      have h12 : f₁ = f₂ := by
        have hFy_eq : Fy = IntermediateField.adjoin F ({y} : Set Ω) := rfl
        apply IntermediateField.algHom_ext_of_eq_adjoin F hFy_eq
        intro v hv
        have hv_eq : ∀ h, (⟨v, h⟩ : Fy) = ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ :=
          fun _ => Subtype.ext (Set.mem_singleton_iff.mp hv)
        rw [hv_eq]
        change yEa = τF yEa
        exact Subtype.ext (congrArg Subtype.val hσEy_eq).symm
      exact (AlgHom.congr_fun h12 w).symm
    let τ : Ea ≃ₐ[Fy] Ea :=
      { τF with commutes' := hτF_comm_Fy }
    have hτ_diff : τ ∈ Derivation.diffGal Fy hEa_diff.restrictDerivation := fun u => by
      apply Subtype.ext
      change ((σE : E ≃ₐ[F] E) ⟨D_Ω u.1, hEaE (hEa_diff u.2)⟩ : Ω) =
        D_Ω ((σE : E ≃ₐ[F] E) ⟨u.1, hEaE u.2⟩ : Ω)
      exact congrArg Subtype.val (σE.2 ⟨u.1, hEaE u.2⟩)
    refine ⟨⟨τ, hτ_diff⟩, ?_⟩
    change Multiplicative.ofAdd (c_of ⟨τ, hτ_diff⟩) = c
    have hspec := hc_spec ⟨τ, hτ_diff⟩
    have hτz : ((τ zEa : Ea) : Ω) = z a + algebraMap F Ω (RatFunc.C c₀) := by
      change ((σE : E ≃ₐ[F] E) zEa_E : Ω) = _
      rw [hσEz_eq]; rfl
    rw [hτz] at hspec
    have hC : algebraMap F Ω (RatFunc.C (c_of ⟨τ, hτ_diff⟩)) =
        algebraMap F Ω (RatFunc.C c₀) := by
      linear_combination -hspec
    have hc_eq : c_of ⟨τ, hτ_diff⟩ = c₀ :=
      RatFunc.C_injective ((algebraMap F Ω).injective hC)
    rw [hc_eq]
    rfl
  exact MulEquiv.ofBijective
    ({ toFun := toFun
       map_one' := mul_left_cancel (a := toFun 1) (by rw [← h_mul 1 1, mul_one, mul_one])
       map_mul' := h_mul } :
      Derivation.diffGal Fy hEa_diff.restrictDerivation →* Multiplicative C)
    ⟨h_inj, h_surj⟩

/-- Evaluation formula for `diffGalIteratedLogAtEquiv` on the generator `z a`. -/
theorem diffGalIteratedLogAtEquiv_apply_z {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {a : C} (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
      Derivation.diffGal (logSubfield C y) hEa_diff.restrictDerivation) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra;
    ((σ : iteratedLogSubfieldAt C y z a ≃ₐ[logSubfield C y] iteratedLogSubfieldAt C y z a)
      ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩ : Ω) =
      z a + algebraMap (RatFunc C) Ω (RatFunc.C
        (Multiplicative.toAdd (diffGalIteratedLogAtEquiv h_ext h_nnc hy hz hEa_diff σ))) := by
  let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfieldAt C y z a)).toRingHom.toAlgebra
  exact diffGalAtShift_spec h_nnc y hz hEa_diff σ

/-- **Locally Picard--Vessiot property of `E` over `F(y)`**: every finite subset of
`iteratedLogSubfield C y z` is contained in a differential intermediate field `M` between
`logSubfield C y` and `iteratedLogSubfield C y z` that is a Picard--Vessiot extension of
`logSubfield C y`. -/
theorem exists_isPVSubfield_finset_iteratedLog_over_logSubfield {C Ω : Type*}
    [Field C] [CharZero C] [IsAlgClosed C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (S : Finset Ω) (hSE : (S : Set Ω) ⊆ (iteratedLogSubfield C y z : Set Ω)) :
    ∃ M : IntermediateField (RatFunc C) Ω,
      logSubfield C y ≤ M ∧ M ≤ iteratedLogSubfield C y z ∧
        IsPVSubfieldStep D_Ω (logSubfield C y) M ∧ (S : Set Ω) ⊆ (M : Set Ω) := by
  classical
  let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  let Mof : Finset C → IntermediateField (RatFunc C) Ω := fun s =>
    logSubfield C y ⊔ s.sup (iteratedLogSubfieldAt C y z)
  have hMof_mono : ∀ {s t : Finset C}, s ⊆ t → Mof s ≤ Mof t := fun hst =>
    sup_le_sup_left (Finset.sup_mono hst) _
  let U : IntermediateField (RatFunc C) Ω :=
    { carrier := {w : Ω | ∃ s : Finset C, w ∈ Mof s}
      zero_mem' := ⟨∅, (Mof ∅).zero_mem⟩
      one_mem' := ⟨∅, (Mof ∅).one_mem⟩
      add_mem' := fun {_ _} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ =>
        ⟨s₁ ∪ s₂, (Mof (s₁ ∪ s₂)).add_mem
          (hMof_mono Finset.subset_union_left hs₁)
          (hMof_mono Finset.subset_union_right hs₂)⟩
      mul_mem' := fun {_ _} ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ =>
        ⟨s₁ ∪ s₂, (Mof (s₁ ∪ s₂)).mul_mem
          (hMof_mono Finset.subset_union_left hs₁)
          (hMof_mono Finset.subset_union_right hs₂)⟩
      inv_mem' := fun {_} ⟨s, hs⟩ => ⟨s, (Mof s).inv_mem hs⟩
      algebraMap_mem' := fun f => ⟨∅, (Mof ∅).algebraMap_mem f⟩ }
  have hE_le_U : iteratedLogSubfield C y z ≤ U := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    intro w hw
    rcases hw with hw | ⟨a, hw⟩
    · rw [hw]
      exact ⟨∅, (le_sup_left : logSubfield C y ≤ Mof ∅)
        (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)⟩
    · rw [← hw]
      refine ⟨{a}, (le_sup_right : ({a} : Finset C).sup (iteratedLogSubfieldAt C y z) ≤ Mof {a}) ?_⟩
      rw [Finset.sup_singleton]
      exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
  have h_fin_mem : ∀ T : Finset Ω, (T : Set Ω) ⊆ (U : Set Ω) →
      ∃ s : Finset C, (T : Set Ω) ⊆ (Mof s : Set Ω) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simp⟩
    | insert x t _ ih =>
      intro hsub
      obtain ⟨sx, hsx⟩ := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x t))
      obtain ⟨st, hst⟩ := ih fun w hw =>
        hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hw)))
      refine ⟨sx ∪ st, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwt
      · exact hMof_mono Finset.subset_union_left hsx
      · exact hMof_mono Finset.subset_union_right (hst hwt)
  obtain ⟨sC, hsC⟩ := h_fin_mem S (hSE.trans hE_le_U)
  have hMof_step : ∀ s : Finset C, IsPVSubfieldStep D_Ω (logSubfield C y) (Mof s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      change IsPVSubfieldStep D_Ω (logSubfield C y)
        (logSubfield C y ⊔ (∅ : Finset C).sup (iteratedLogSubfieldAt C y z))
      rw [Finset.sup_empty, sup_bot_eq]
      exact IsPVSubfieldStep.refl (isDifferentialIntermediateField_logSubfield h_ext hy)
    | insert a t _ ih =>
      change IsPVSubfieldStep D_Ω (logSubfield C y)
        (logSubfield C y ⊔ (insert a t).sup (iteratedLogSubfieldAt C y z))
      rw [Finset.sup_insert, sup_comm (iteratedLogSubfieldAt C y z a), ← sup_assoc]
      exact isPVStep_sup h_ext h_nnc ih
        (isPVSubfieldStep_logSubfield_iteratedLogSubfieldAt h_ext h_nnc hy hz a)
  have hMof_le : Mof sC ≤ iteratedLogSubfield C y z :=
    sup_le (logSubfield_le_iteratedLogSubfield C y z)
      (Finset.sup_le fun a _ => iteratedLogSubfieldAt_le_iteratedLogSubfield C y z a)
  exact ⟨Mof sC, le_sup_left, hMof_le, hMof_step sC, hsC⟩

private noncomputable def restrictFyToF {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    {y : Ω} {z : C → Ω}
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    (let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
      (IntermediateField.inclusion
        (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra;
    Derivation.diffGal (logSubfield C y) hE_diff.restrictDerivation) →*
      Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation :=
  let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
  let _ : IsScalarTower (RatFunc C) (logSubfield C y) (iteratedLogSubfield C y z) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  { toFun := fun σ => ⟨(σ : iteratedLogSubfield C y z ≃ₐ[logSubfield C y]
        iteratedLogSubfield C y z).restrictScalars (RatFunc C), σ.2⟩
    map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }

private lemma restrictFyToF_injective {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    {y : Ω} {z : C → Ω}
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    Function.Injective (restrictFyToF hE_diff) := by
  let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
  intro σ₁ σ₂ h
  exact Subtype.ext (AlgEquiv.ext fun x => AlgEquiv.congr_fun (congrArg Subtype.val h) x)

private lemma wreathShift_restrictFyToF_eq_zero {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
      (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
      Derivation.diffGal (logSubfield C y) hE_diff.restrictDerivation) :
    wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op (restrictFyToF hE_diff σ))) = 0 := by
  let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
  let F := RatFunc C
  let Fy := logSubfield C y
  let E := iteratedLogSubfield C y z
  let yE : E := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
  have hyE_alg : yE = algebraMap Fy E ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ := rfl
  have hspec := (diffGalIteratedLogEquiv_spec h_ext h_nnc hy hz hE_diff (restrictFyToF hE_diff σ)).1
  have hy_fix : ((restrictFyToF hE_diff σ : E ≃ₐ[F] E) yE : Ω) = y := by
    change ((σ : E ≃ₐ[Fy] E) yE : Ω) = y
    rw [hyE_alg, (σ : E ≃ₐ[Fy] E).commutes]
    rfl
  rw [hy_fix] at hspec
  have hC : algebraMap F Ω (RatFunc.C (wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz
      hE_diff (MulOpposite.op (restrictFyToF hE_diff σ))))) =
      algebraMap F Ω (RatFunc.C (0 : C)) := by
    rw [map_zero, map_zero]
    linear_combination -hspec
  exact RatFunc.C_injective ((algebraMap F Ω).injective hC)

/-- **Differential Galois Group `G(E / F(y)) ≃ Map(C, C)`**: the differential Galois group
of `E = F(y, {z_a | a ∈ C})` over `F(y)` is canonically isomorphic to the abelian group
`Multiplicative (C → C)`, sending `σ` to `a ↦ σ(z_a) - z_a`. -/
noncomputable def diffGalIteratedLogOverFyEquiv {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
      (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
    Derivation.diffGal (logSubfield C y) hE_diff.restrictDerivation ≃* Multiplicative (C → C) := by
  classical
  let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
  let _ : IsScalarTower (RatFunc C) (logSubfield C y) (iteratedLogSubfield C y z) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F := RatFunc C
  let Fy := logSubfield C y
  let E := iteratedLogSubfield C y z
  let yE : E := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
  let toFun : Derivation.diffGal Fy hE_diff.restrictDerivation → Multiplicative (C → C) :=
    fun σ => Multiplicative.ofAdd (wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op (restrictFyToF hE_diff σ))))
  have h_mul : ∀ σ τ : Derivation.diffGal Fy hE_diff.restrictDerivation,
      toFun (σ * τ) = toFun σ * toFun τ := fun σ τ => by
    change Multiplicative.ofAdd (wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
        (MulOpposite.op (restrictFyToF hE_diff (σ * τ))))) =
      Multiplicative.ofAdd (wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op (restrictFyToF hE_diff σ))) +
        wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op (restrictFyToF hE_diff τ))))
    congr 1
    rw [map_mul, MulOpposite.op_mul, map_mul]
    let gσ := diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op (restrictFyToF hE_diff σ))
    let gτ := diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op (restrictFyToF hE_diff τ))
    have hgσ : gσ = mkWreath (wreathMap gσ) (wreathShift gσ) := wreath_ext rfl rfl
    have hgτ : gτ = mkWreath (wreathMap gτ) (wreathShift gτ) := wreath_ext rfl rfl
    change wreathMap (gτ * gσ) = wreathMap gσ + wreathMap gτ
    rw [hgσ, hgτ, mkWreath_mul, wreathMap_mkWreath,
      wreathShift_restrictFyToF_eq_zero h_ext h_nnc hy hz hE_diff τ]
    ext a
    rw [Pi.add_apply, wreathMap_mkWreath, wreathMap_mkWreath, add_zero]
    exact add_comm (wreathMap gτ a) (wreathMap gσ a)
  have h_inj : Function.Injective toFun := by
    intro σ₁ σ₂ h12
    have hmap : wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
        (MulOpposite.op (restrictFyToF hE_diff σ₁))) =
        wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op (restrictFyToF hE_diff σ₂))) := congrArg Multiplicative.toAdd h12
    have hshift : wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
        (MulOpposite.op (restrictFyToF hE_diff σ₁))) =
        wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op (restrictFyToF hE_diff σ₂))) :=
      (wreathShift_restrictFyToF_eq_zero h_ext h_nnc hy hz hE_diff σ₁).trans
        (wreathShift_restrictFyToF_eq_zero h_ext h_nnc hy hz hE_diff σ₂).symm
    have hg : diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
        (MulOpposite.op (restrictFyToF hE_diff σ₁)) =
        diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
          (MulOpposite.op (restrictFyToF hE_diff σ₂)) := wreath_ext hmap hshift
    exact restrictFyToF_injective hE_diff (MulOpposite.op_injective
      ((diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff).injective hg))
  have h_surj : Function.Surjective toFun := by
    intro f
    let f₀ : C → C := Multiplicative.toAdd f
    have h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
    obtain ⟨σF, hσF_y, hσF_z⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep f₀ 0
    have hσF_y' : (σF : E ≃ₐ[F] E) yE = yE := Subtype.ext (by
      rw [hσF_y, map_zero, map_zero, add_zero])
    have hσF_comm_Fy : ∀ w : Fy, (σF : E ≃ₐ[F] E) (algebraMap Fy E w) = algebraMap Fy E w :=
      fun w => by
        let f₁ : Fy →ₐ[F] E := IsScalarTower.toAlgHom F Fy E
        let f₂ : Fy →ₐ[F] E := ((σF : E ≃ₐ[F] E).toAlgHom).comp (IsScalarTower.toAlgHom F Fy E)
        have h12 : f₁ = f₂ := by
          have hFy_eq : Fy = IntermediateField.adjoin F ({y} : Set Ω) := rfl
          apply IntermediateField.algHom_ext_of_eq_adjoin F hFy_eq
          intro v hv
          have hv_eq : ∀ h, (⟨v, h⟩ : Fy) = ⟨y, IntermediateField.mem_adjoin_simple_self F y⟩ :=
            fun _ => Subtype.ext (Set.mem_singleton_iff.mp hv)
          rw [hv_eq]
          exact hσF_y'.symm
        exact (AlgHom.congr_fun h12 w).symm
    let σFy_alg : E ≃ₐ[Fy] E :=
      { (σF : E ≃ₐ[F] E) with commutes' := hσF_comm_Fy }
    let σFy : Derivation.diffGal Fy hE_diff.restrictDerivation := ⟨σFy_alg, σF.2⟩
    have hrf : restrictFyToF hE_diff σFy = σF := Subtype.ext (AlgEquiv.ext fun _ => rfl)
    refine ⟨σFy, ?_⟩
    change Multiplicative.ofAdd (wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op (restrictFyToF hE_diff σFy)))) = f
    rw [hrf, diffGalIteratedLogEquiv_op_eq_mkWreath h_ext h_nnc hy hz hE_diff σF f₀ 0 hσF_y hσF_z,
      wreathMap_mkWreath]
    rfl
  exact MulEquiv.ofBijective
    ({ toFun := toFun
       map_one' := mul_left_cancel (a := toFun 1) (by rw [← h_mul 1 1, mul_one, mul_one])
       map_mul' := h_mul } :
      Derivation.diffGal Fy hE_diff.restrictDerivation →* Multiplicative (C → C))
    ⟨h_inj, h_surj⟩

/-- Evaluation formula for `diffGalIteratedLogOverFyEquiv` on the generator `z a`. -/
theorem diffGalIteratedLogOverFyEquiv_apply_z {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    (σ : let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
      (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
      Derivation.diffGal (logSubfield C y) hE_diff.restrictDerivation)
    (a : C) :
    let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
      (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
    ((σ : iteratedLogSubfield C y z ≃ₐ[logSubfield C y] iteratedLogSubfield C y z)
      ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ : Ω) =
      z a + algebraMap (RatFunc C) Ω (RatFunc.C
        (Multiplicative.toAdd (diffGalIteratedLogOverFyEquiv h_ext h_nnc hy hz hE_diff σ) a)) := by
  let _ : Algebra (logSubfield C y) (iteratedLogSubfield C y z) :=
    (IntermediateField.inclusion (logSubfield_le_iteratedLogSubfield C y z)).toRingHom.toAlgebra
  have hspec :=
    (diffGalIteratedLogEquiv_spec h_ext h_nnc hy hz hE_diff (restrictFyToF hE_diff σ)).2 a
  rw [wreathShift_restrictFyToF_eq_zero h_ext h_nnc hy hz hE_diff σ, add_zero] at hspec
  exact hspec

end StepwiseGaloisOverFy

/-! ### Part 3: Krull topology, IPV-stabilizer topology, Zariski closure, and counterexample -/

section TopologiesAndCounterexample

/-- Subgroup of `Derivation.diffGal F D_E` fixing every element of a finite subset
`S : Finset E`. -/
def diffGalFinsetFixingSubgroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Finset E) : Subgroup (Derivation.diffGal F D_E) where
  carrier := {σ : Derivation.diffGal F D_E | ∀ x ∈ S, (σ : E ≃ₐ[F] E) x = x}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ x hx := by
    change (σ : E ≃ₐ[F] E) ((τ : E ≃ₐ[F] E) x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' {σ} hσ x hx := by
    change (σ : E ≃ₐ[F] E).symm x = x
    exact (σ : E ≃ₐ[F] E).symm_apply_eq.mpr (hσ x hx).symm

/-- Definitional formula for `diffGalFinsetFixingSubgroup`. -/
theorem diffGalFinsetFixingSubgroup_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Finset E) :
    (diffGalFinsetFixingSubgroup (F := F) D_E S : Set (Derivation.diffGal F D_E)) =
      {σ : Derivation.diffGal F D_E | ∀ x ∈ S, (σ : E ≃ₐ[F] E) x = x} := by
  ext σ; rfl

/-- Membership characterization for `diffGalFinsetFixingSubgroup`. -/
@[simp, grind =]
theorem mem_diffGalFinsetFixingSubgroup_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {S : Finset E} {σ : Derivation.diffGal F D_E} :
    σ ∈ diffGalFinsetFixingSubgroup (F := F) D_E S ↔
      ∀ x ∈ S, (σ : E ≃ₐ[F] E) x = x := by
  change (∀ x ∈ S, (σ : E ≃ₐ[F] E) x = x) ↔ _; rfl

/-- Subgroup of `Derivation.diffGal F D_E` fixing every element of an intermediate field
`M : IntermediateField F E`. -/
def diffGalIntermediateFixingSubgroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (M : IntermediateField F E) :
    Subgroup (Derivation.diffGal F D_E) where
  carrier := {σ : Derivation.diffGal F D_E | ∀ x ∈ M, (σ : E ≃ₐ[F] E) x = x}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ x hx := by
    change (σ : E ≃ₐ[F] E) ((τ : E ≃ₐ[F] E) x) = x
    rw [hτ x hx, hσ x hx]
  inv_mem' {σ} hσ x hx := by
    change (σ : E ≃ₐ[F] E).symm x = x
    exact (σ : E ≃ₐ[F] E).symm_apply_eq.mpr (hσ x hx).symm

/-- Definitional formula for `diffGalIntermediateFixingSubgroup`. -/
theorem diffGalIntermediateFixingSubgroup_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (M : IntermediateField F E) :
    (diffGalIntermediateFixingSubgroup D_E M : Set (Derivation.diffGal F D_E)) =
      {σ : Derivation.diffGal F D_E | ∀ x ∈ M, (σ : E ≃ₐ[F] E) x = x} := by
  ext σ; rfl

/-- Membership characterization for `diffGalIntermediateFixingSubgroup`. -/
@[simp, grind =]
theorem mem_diffGalIntermediateFixingSubgroup_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_E : Derivation ℤ E E} {M : IntermediateField F E} {σ : Derivation.diffGal F D_E} :
    σ ∈ diffGalIntermediateFixingSubgroup D_E M ↔
      ∀ x ∈ M, (σ : E ≃ₐ[F] E) x = x := by
  change (∀ x ∈ M, (σ : E ≃ₐ[F] E) x = x) ↔ _; rfl

/-- The fixing subgroup of the bottom intermediate field `⊥` is `⊤`. -/
@[simp]
theorem diffGalIntermediateFixingSubgroup_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) :
    diffGalIntermediateFixingSubgroup D_E (⊥ : IntermediateField F E) = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rw [mem_diffGalIntermediateFixingSubgroup_iff]
  intro x hx
  obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.mp hx
  exact (σ : E ≃ₐ[F] E).commutes f

/-- Group filter basis for the Krull topology on `Derivation.diffGal F D_E`, generated by
fixing subgroups of finite subsets `S : Finset E`. -/
@[instance_reducible]
def diffGalKrullFilterBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) : GroupFilterBasis (Derivation.diffGal F D_E) where
  sets := {U | ∃ S : Finset E, U = (diffGalFinsetFixingSubgroup (F := F) D_E S : Set _)}
  nonempty := ⟨Set.univ, ∅, by ext σ; simp⟩
  inter_sets := by
    classical
    rintro _ _ ⟨S₁, rfl⟩ ⟨S₂, rfl⟩
    refine ⟨_, ⟨S₁ ∪ S₂, rfl⟩, fun σ h => ⟨?_, ?_⟩⟩
    · intro x hx
      exact mem_diffGalFinsetFixingSubgroup_iff.mp h x (Finset.mem_union_left _ hx)
    · intro x hx
      exact mem_diffGalFinsetFixingSubgroup_iff.mp h x (Finset.mem_union_right _ hx)
  one' := by rintro _ ⟨S, rfl⟩; exact (diffGalFinsetFixingSubgroup (F := F) D_E S).one_mem
  mul' := by
    rintro _ ⟨S, rfl⟩
    refine ⟨_, ⟨S, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (diffGalFinsetFixingSubgroup (F := F) D_E S).mul_mem ha hb
  inv' := by
    rintro _ ⟨S, rfl⟩
    refine ⟨_, ⟨S, rfl⟩, fun σ hσ => (diffGalFinsetFixingSubgroup (F := F) D_E S).inv_mem hσ⟩
  conj' := by
    classical
    rintro σ₀ _ ⟨S, rfl⟩
    refine ⟨_, ⟨S.image (σ₀⁻¹ : E ≃ₐ[F] E), rfl⟩, fun g hg => ?_⟩
    rw [Set.mem_preimage, SetLike.mem_coe, mem_diffGalFinsetFixingSubgroup_iff]
    intro x hx
    change (σ₀ : E ≃ₐ[F] E) ((g : E ≃ₐ[F] E) ((σ₀ : E ≃ₐ[F] E).symm x)) = x
    have hfix : (g : E ≃ₐ[F] E) ((σ₀⁻¹ : E ≃ₐ[F] E) x) = (σ₀⁻¹ : E ≃ₐ[F] E) x :=
      mem_diffGalFinsetFixingSubgroup_iff.mp hg _ (Finset.mem_image_of_mem _ hx)
    change (g : E ≃ₐ[F] E) ((σ₀ : E ≃ₐ[F] E).symm x) = (σ₀ : E ≃ₐ[F] E).symm x at hfix
    rw [hfix, (σ₀ : E ≃ₐ[F] E).apply_symm_apply]

/-- Membership characterization for `diffGalKrullFilterBasis`. -/
theorem mem_diffGalKrullFilterBasis_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (U : Set (Derivation.diffGal F D_E)) :
    U ∈ (diffGalKrullFilterBasis D_E).sets ↔
      ∃ S : Finset E, U = (diffGalFinsetFixingSubgroup (F := F) D_E S : Set _) := by
  change (∃ S : Finset E, U = (diffGalFinsetFixingSubgroup (F := F) D_E S : Set _)) ↔ _
  rfl

/-- The Krull topology on `Derivation.diffGal F D_E`, whose basic neighborhoods of `1` are
fixing subgroups of finite subsets `S : Finset E`. -/
@[instance_reducible]
def diffGalKrullTopology {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) : TopologicalSpace (Derivation.diffGal F D_E) :=
  (diffGalKrullFilterBasis D_E).topology

/-- `diffGalKrullTopology` makes `Derivation.diffGal F D_E` a topological group. -/
theorem isTopologicalGroup_diffGalKrull {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) :
    @IsTopologicalGroup (Derivation.diffGal F D_E) (diffGalKrullTopology D_E) _ :=
  (diffGalKrullFilterBasis D_E).isTopologicalGroup

/-- Every finite-subset fixing subgroup is open in `diffGalKrullTopology`. -/
theorem isOpen_diffGalFinsetFixingSubgroup_krull {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_E : Derivation ℤ E E) (S : Finset E) :
    @IsOpen (Derivation.diffGal F D_E) (diffGalKrullTopology D_E)
      (diffGalFinsetFixingSubgroup (F := F) D_E S : Set _) := by
  let _ : TopologicalSpace (Derivation.diffGal F D_E) := diffGalKrullTopology D_E
  have _ : IsTopologicalGroup (Derivation.diffGal F D_E) := isTopologicalGroup_diffGalKrull D_E
  have hmem : (diffGalFinsetFixingSubgroup (F := F) D_E S : Set _) ∈
      𝓝 (1 : Derivation.diffGal F D_E) :=
    (diffGalKrullFilterBasis D_E).mem_nhds_one ⟨S, rfl⟩
  exact (diffGalFinsetFixingSubgroup (F := F) D_E S).isOpen_of_mem_nhds hmem

/-- Group filter basis for the IPV-stabilizer topology on `Derivation.diffGal F D_E`, generated
by finite intersections of fixing subgroups of `IsIPVSubfield D_F D_E` subfields `M ≤ E`. -/
@[instance_reducible]
def diffGalIPVFilterBasis {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    GroupFilterBasis (Derivation.diffGal F D_E) where
  sets := {U | ∃ s : Finset (IntermediateField F E), (∀ M ∈ s, IsIPVSubfield D_F D_E M) ∧
    U = {σ : Derivation.diffGal F D_E | ∀ M ∈ s, ∀ x ∈ M, (σ : E ≃ₐ[F] E) x = x}}
  nonempty := ⟨Set.univ, ∅, fun _ h => absurd h (Finset.notMem_empty _), by ext σ; simp⟩
  inter_sets := by
    classical
    rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    refine ⟨_, ⟨s₁ ∪ s₂, fun M hM => ?_, rfl⟩, fun σ h => ⟨fun M hM x hx =>
      h M (Finset.mem_union_left _ hM) x hx, fun M hM x hx =>
      h M (Finset.mem_union_right _ hM) x hx⟩⟩
    rcases Finset.mem_union.mp hM with h₁ | h₂
    · exact hs₁ M h₁
    · exact hs₂ M h₂
  one' := by rintro _ ⟨s, _, rfl⟩ _ _ _ _; rfl
  mul' := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩ M hM x hx
    change (a : E ≃ₐ[F] E) ((b : E ≃ₐ[F] E) x) = x
    rw [hb M hM x hx, ha M hM x hx]
  inv' := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨s, hs, rfl⟩, fun σ hσ M hM x hx => ?_⟩
    change (σ : E ≃ₐ[F] E).symm x = x
    exact (σ : E ≃ₐ[F] E).symm_apply_eq.mpr (hσ M hM x hx).symm
  conj' := by
    classical
    rintro σ₀ _ ⟨s, hs, rfl⟩
    let e : E ≃ₐ[F] E := (σ₀⁻¹ : Derivation.diffGal F D_E)
    have he : Derivation.IsDifferentialAlgEquiv D_E D_E e := (σ₀⁻¹).2
    let s' := s.image fun M => M.map e.toAlgHom
    refine ⟨_, ⟨s', ?_, rfl⟩, fun g hg M hM x hx => ?_⟩
    · intro M' hM'
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hM'
      obtain ⟨hM_diff, hM_IPV⟩ := hs M hM
      have hM'_diff := isDifferentialIntermediateField_map he.toAlgHom hM_diff
      let eM : M ≃ₐ[F] M.map e.toAlgHom := IntermediateField.intermediateFieldMap e M
      have heM : Derivation.IsDifferentialAlgEquiv
          hM_diff.restrictDerivation hM'_diff.restrictDerivation eM := fun u =>
        Subtype.ext (he u.1)
      exact ⟨hM'_diff, isIPV_of_diffAlgEquiv eM heM hM_IPV⟩
    · change (σ₀ : E ≃ₐ[F] E) ((g : E ≃ₐ[F] E) (e x)) = x
      have hex : e x ∈ M.map e.toAlgHom := ⟨x, hx, rfl⟩
      have hfix : (g : E ≃ₐ[F] E) (e x) = e x := hg _ (Finset.mem_image_of_mem _ hM) _ hex
      rw [hfix]
      change (σ₀ : E ≃ₐ[F] E) ((σ₀ : E ≃ₐ[F] E).symm x) = x
      exact (σ₀ : E ≃ₐ[F] E).apply_symm_apply x

/-- The IPV-stabilizer topology on `Derivation.diffGal F D_E`, generated by fixing subgroups of
`IsIPVSubfield D_F D_E` intermediate fields `M ≤ E`. -/
@[instance_reducible]
def diffGalIPVTopology {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    TopologicalSpace (Derivation.diffGal F D_E) :=
  (diffGalIPVFilterBasis D_F D_E).topology

/-- `diffGalIPVTopology` makes `Derivation.diffGal F D_E` a topological group. -/
theorem isTopologicalGroup_diffGalIPV {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    @IsTopologicalGroup (Derivation.diffGal F D_E) (diffGalIPVTopology D_F D_E) _ :=
  (diffGalIPVFilterBasis D_F D_E).isTopologicalGroup

/-- The fixing subgroup of any `IsIPVSubfield D_F D_E` subfield `M ≤ E` is open in
`diffGalIPVTopology`. -/
theorem isOpen_diffGalIntermediateFixingSubgroup_ipv {F E : Type*} [Field F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    {M : IntermediateField F E} (hM : IsIPVSubfield D_F D_E M) :
    @IsOpen (Derivation.diffGal F D_E) (diffGalIPVTopology D_F D_E)
      (diffGalIntermediateFixingSubgroup D_E M : Set _) := by
  let _ : TopologicalSpace (Derivation.diffGal F D_E) := diffGalIPVTopology D_F D_E
  have _ : IsTopologicalGroup (Derivation.diffGal F D_E) := isTopologicalGroup_diffGalIPV D_F D_E
  have hmem : (diffGalIntermediateFixingSubgroup D_E M : Set _) ∈
      𝓝 (1 : Derivation.diffGal F D_E) := by
    refine (diffGalIPVFilterBasis D_F D_E).mem_nhds_one ⟨{M}, fun N hN => ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hN]; exact hM
    · ext σ; simp
  exact (diffGalIntermediateFixingSubgroup D_E M).isOpen_of_mem_nhds hmem

/-- Under the standing hypotheses `[CharZero F] [IsAlgClosed D_F.constantSubfield]`, `h_ext`, and
`h_nnc`, neighborhoods of `1` in `diffGalIPVTopology` are precisely supersets of single IPV
fixing subgroups. -/
theorem mem_nhds_one_diffGalIPVTopology_iff {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_E : Derivation ℤ E E} (h_ext : IsDiffExtension D_F D_E)
    (h_nnc : Derivation.HasNoNewConstants D_F D_E) (s : Set (Derivation.diffGal F D_E)) :
    s ∈ @nhds _ (diffGalIPVTopology D_F D_E) 1 ↔
      ∃ M : IntermediateField F E, IsIPVSubfield D_F D_E M ∧
        (diffGalIntermediateFixingSubgroup D_E M : Set _) ⊆ s := by
  rw [diffGalIPVTopology, GroupFilterBasis.nhds_one_eq]
  constructor
  · rintro ⟨-, ⟨t, ht, rfl⟩, hts⟩
    refine ⟨t.sup id, isIPVSubfield_finset_sup h_ext h_nnc t id ht, fun σ hσ => hts ?_⟩
    intro M hM x hx
    exact mem_diffGalIntermediateFixingSubgroup_iff.mp hσ x (Finset.le_sup (f := id) hM hx)
  · rintro ⟨M, hM, hMs⟩
    refine ⟨_, ⟨{M}, fun N hN => Finset.mem_singleton.mp hN ▸ hM, rfl⟩, fun σ hσ => hMs ?_⟩
    rw [SetLike.mem_coe, mem_diffGalIntermediateFixingSubgroup_iff]
    intro x hx
    exact hσ M (Finset.mem_singleton_self M) x hx

private lemma mul_notMem_shiftDiffGalSubgroup_of_fix {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω)
    {σ u : Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation} {a : C}
    (hσ : wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) a ≠ 0)
    (huy : (u : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩ =
      ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩)
    (huz : (u : iteratedLogSubfield C y z ≃ₐ[RatFunc C] iteratedLogSubfield C y z)
      ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩ =
      ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩) :
    σ * u ∉ shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff := by
  let F := RatFunc C
  let E := iteratedLogSubfield C y z
  let yE : E := ⟨y, IntermediateField.subset_adjoin F _ (Or.inl rfl)⟩
  let zEa : E := ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩
  let b := wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ))
  let b' := wreathShift (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op (σ * u)))
  let f' := wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op (σ * u)))
  have hσ_spec := diffGalIteratedLogEquiv_spec h_ext h_nnc hy hz hE_diff σ
  have hσu_spec := diffGalIteratedLogEquiv_spec h_ext h_nnc hy hz hE_diff (σ * u)
  have hb_eq : b' = b := by
    have h1 : (((σ * u : Derivation.diffGal F hE_diff.restrictDerivation) : E ≃ₐ[F] E) yE : Ω) =
        ((σ : E ≃ₐ[F] E) yE : Ω) := by
      change ((σ : E ≃ₐ[F] E) ((u : E ≃ₐ[F] E) yE) : Ω) = _
      rw [huy]
    rw [hσu_spec.1, hσ_spec.1] at h1
    change y + algebraMap F Ω (RatFunc.C b') = y + algebraMap F Ω (RatFunc.C b) at h1
    have hC : algebraMap F Ω (RatFunc.C b') = algebraMap F Ω (RatFunc.C b) := by
      linear_combination h1
    exact RatFunc.C_injective ((algebraMap F Ω).injective hC)
  have hf_eq : f' a =
      wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) a := by
    have h1 : (((σ * u : Derivation.diffGal F hE_diff.restrictDerivation) : E ≃ₐ[F] E)
          zEa : Ω) = ((σ : E ≃ₐ[F] E) zEa : Ω) := by
      change ((σ : E ≃ₐ[F] E) ((u : E ≃ₐ[F] E) zEa) : Ω) = _
      rw [huz]
    rw [hσu_spec.2 a, hσ_spec.2 a] at h1
    change z (a + b') + algebraMap F Ω (RatFunc.C (f' a)) =
      z (a + b) + algebraMap F Ω (RatFunc.C (wreathMap
        (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) a)) at h1
    rw [hb_eq] at h1
    have hC : algebraMap F Ω (RatFunc.C (f' a)) = algebraMap F Ω (RatFunc.C (wreathMap
        (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) a)) := by
      linear_combination h1
    exact RatFunc.C_injective ((algebraMap F Ω).injective hC)
  intro hmem
  change diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op (σ * u)) ∈
    shiftSubgroup C at hmem
  rw [mem_shiftSubgroup_iff] at hmem
  exact hσ (hf_eq ▸ congrFun hmem a)

/-- `shiftDiffGalSubgroup` is closed in `diffGalKrullTopology`. -/
theorem isClosed_shiftDiffGalSubgroup_krull {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
      (diffGalKrullTopology hE_diff.restrictDerivation)
      (shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff : Set _) := by
  classical
  let _ : TopologicalSpace (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    diffGalKrullTopology hE_diff.restrictDerivation
  have _ : IsTopologicalGroup (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    isTopologicalGroup_diffGalKrull hE_diff.restrictDerivation
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hmap_ne : wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op σ)) ≠ 0 := fun h0 => hσ h0
  have ha : ∃ a : C, wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op σ)) a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmap_ne (funext hall)
  obtain ⟨a, ha⟩ := ha
  let yE : iteratedLogSubfield C y z :=
    ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
  let zEa : iteratedLogSubfield C y z :=
    ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩
  let U := diffGalFinsetFixingSubgroup (F := RatFunc C) hE_diff.restrictDerivation
    ({yE, zEa} : Finset _)
  let V : Set (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    (fun τ => σ⁻¹ * τ) ⁻¹' (U : Set _)
  refine ⟨V, ?_, (isOpen_diffGalFinsetFixingSubgroup_krull _ _).preimage
      (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hu := mem_diffGalFinsetFixingSubgroup_iff.mp hτ
    have hτ_eq : τ = σ * (σ⁻¹ * τ) := (mul_inv_cancel_left σ τ).symm
    rw [hτ_eq]
    exact mul_notMem_shiftDiffGalSubgroup_of_fix h_ext h_nnc hy hz hE_diff ha
      (hu yE (Finset.mem_insert_self _ _))
      (hu zEa (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · change σ⁻¹ * σ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem

/-- `shiftDiffGalSubgroup` is closed in `diffGalIPVTopology`. -/
theorem isClosed_shiftDiffGalSubgroup_ipv {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
      (diffGalIPVTopology (ratFuncDeriv C) hE_diff.restrictDerivation)
      (shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff : Set _) := by
  let _ : TopologicalSpace (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    diffGalIPVTopology (ratFuncDeriv C) hE_diff.restrictDerivation
  have _ : IsTopologicalGroup (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    isTopologicalGroup_diffGalIPV (ratFuncDeriv C) hE_diff.restrictDerivation
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  have hmap_ne : wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op σ)) ≠ 0 := fun h0 => hσ h0
  have ha : ∃ a : C, wreathMap (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
      (MulOpposite.op σ)) a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmap_ne (funext hall)
  obtain ⟨a, ha⟩ := ha
  let E := iteratedLogSubfield C y z
  let Ea := iteratedLogSubfieldAt C y z a
  let Ma : IntermediateField (RatFunc C) E := Ea.comap E.val
  have hMa_IPV : IsIPVSubfield (ratFuncDeriv C) hE_diff.restrictDerivation Ma := by
    obtain ⟨hEa_diff, hEa_IPV⟩ := isIPVSubfield_iteratedLogSubfieldAt h_ext h_nnc hy hz a
    have hMa_diff : Ma.IsDifferentialIntermediateField hE_diff.restrictDerivation :=
      isDifferentialIntermediateField_comap (fun _ => rfl) hEa_diff
    let e : Ea ≃ₐ[RatFunc C] Ma :=
      { toFun := fun x => ⟨⟨x.1, iteratedLogSubfieldAt_le_iteratedLogSubfield C y z a x.2⟩, x.2⟩
        invFun := fun w => ⟨w.1.1, w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact ⟨hMa_diff, isIPV_of_diffAlgEquiv e (fun _ => Subtype.ext rfl) hEa_IPV⟩
  let U := diffGalIntermediateFixingSubgroup hE_diff.restrictDerivation Ma
  let V : Set (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation) :=
    (fun τ => σ⁻¹ * τ) ⁻¹' (U : Set _)
  let yE : E := ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
  let zEa : E := ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)⟩
  have hy_Ma : yE ∈ Ma := IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)
  have hz_Ma : zEa ∈ Ma := IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
  refine ⟨V, ?_, (isOpen_diffGalIntermediateFixingSubgroup_ipv hMa_IPV).preimage
      (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hu := mem_diffGalIntermediateFixingSubgroup_iff.mp hτ
    have hτ_eq : τ = σ * (σ⁻¹ * τ) := (mul_inv_cancel_left σ τ).symm
    rw [hτ_eq]
    exact mul_notMem_shiftDiffGalSubgroup_of_fix h_ext h_nnc hy hz hE_diff ha
      (hu yE hy_Ma) (hu zEa hz_Ma)
  · change σ⁻¹ * σ ∈ U
    rw [inv_mul_cancel]
    exact U.one_mem

/-- Zariski-closed subsets of `IteratedLogWreathGroup C`, defined as common zero loci of sets of
polynomials in the proaffine coordinate ring `MvPolynomial (Option C) C`. -/
def IsWreathZariskiClosed {C : Type*} [CommRing C] (S : Set (IteratedLogWreathGroup C)) : Prop :=
  ∃ I : Set (MvPolynomial (Option C) C), S = {g | ∀ p ∈ I, evalWreathCoord p g = 0}

/-- Definitional formula for `IsWreathZariskiClosed`. -/
theorem isWreathZariskiClosed_def {C : Type*} [CommRing C]
    (S : Set (IteratedLogWreathGroup C)) :
    IsWreathZariskiClosed S =
      ∃ I : Set (MvPolynomial (Option C) C), S = {g | ∀ p ∈ I, evalWreathCoord p g = 0} := by
  rw [IsWreathZariskiClosed]

/-- Characterization of `IsWreathZariskiClosed`. -/
@[simp, grind =]
theorem isWreathZariskiClosed_iff {C : Type*} [CommRing C]
    {S : Set (IteratedLogWreathGroup C)} :
    IsWreathZariskiClosed S ↔
      ∃ I : Set (MvPolynomial (Option C) C), S = {g | ∀ p ∈ I, evalWreathCoord p g = 0} :=
  Iff.rfl

/-- `shiftSubgroup C = {(0, b) | b ∈ C}` is Zariski-closed in `IteratedLogWreathGroup C`, being
the zero locus of `{MvPolynomial.X (some c) | c : C}`. -/
theorem isWreathZariskiClosed_shiftSubgroup {C : Type*} [CommRing C] :
    IsWreathZariskiClosed (shiftSubgroup C : Set (IteratedLogWreathGroup C)) := by
  refine ⟨Set.range fun c : C => MvPolynomial.X (some c : Option C), ?_⟩
  ext g
  simp only [SetLike.mem_coe, mem_shiftSubgroup_iff, Set.mem_ofPred_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, evalWreathCoord_X_some]
  exact funext_iff

/-- `shiftDiffGalSubgroup` is a proper subgroup of `Derivation.diffGal (RatFunc C)
hE_diff.restrictDerivation`. -/
theorem shiftDiffGalSubgroup_ne_top {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff ≠ ⊤ := by
  intro htop
  let h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
  obtain ⟨σ, hσy, hσz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep (fun _ => 1) 0
  have hmem : σ ∈ shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff := htop.symm ▸ Subgroup.mem_top _
  change diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ) ∈
    shiftSubgroup C at hmem
  rw [diffGalIteratedLogEquiv_op_eq_mkWreath h_ext h_nnc hy hz hE_diff σ (fun _ => 1) 0 hσy hσz,
    mem_shiftSubgroup_iff, wreathMap_mkWreath] at hmem
  exact one_ne_zero (congrFun hmem 0)

/-- **Counterexample to the topological Fundamental Theorem for Normal LIPV Extensions**:
`shiftDiffGalSubgroup` is a proper (`≠ ⊤`), Krull-closed, IPV-stabilizer-closed subgroup whose
image in `IteratedLogWreathGroup C` is Zariski-closed, yet its fixed field collapses to `⊥`, so the
fixing subgroup of its fixed field is `⊤ ≠ H`. -/
theorem shiftDiffGalSubgroup_counterexample_to_topological_fundamental {C Ω : Type*}
    [Field C] [CharZero C] [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω) :
    let H := shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff
    H ≠ ⊤ ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalKrullTopology hE_diff.restrictDerivation) (H : Set _) ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalIPVTopology (ratFuncDeriv C) hE_diff.restrictDerivation) (H : Set _) ∧
      IsWreathZariskiClosed
        ((fun σ => diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) ''
          (H : Set _)) ∧
      diffFixedField H = ⊥ ∧
      diffGalIntermediateFixingSubgroup hE_diff.restrictDerivation (diffFixedField H) ≠ H := by
  intro H
  have hne : H ≠ ⊤ := shiftDiffGalSubgroup_ne_top h_ext h_nnc hy hz hE_diff
  have hkrull := isClosed_shiftDiffGalSubgroup_krull h_ext h_nnc hy hz hE_diff
  have hipv := isClosed_shiftDiffGalSubgroup_ipv h_ext h_nnc hy hz hE_diff
  have himg : ((fun σ => diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) ''
      (H : Set _)) = (shiftSubgroup C : Set (IteratedLogWreathGroup C)) := by
    ext g
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
    · intro hg
      obtain ⟨σop, hσop⟩ := (diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff).surjective g
      refine ⟨σop.unop, ?_, ?_⟩
      · change diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σop.unop) ∈
          shiftSubgroup C
        simpa [MulOpposite.op_unop] using hσop.symm ▸ hg
      · simpa [MulOpposite.op_unop] using hσop
  have hzar : IsWreathZariskiClosed
      ((fun σ => diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff (MulOpposite.op σ)) ''
        (H : Set _)) := by
    rw [himg]
    exact isWreathZariskiClosed_shiftSubgroup
  have hbot : diffFixedField H = ⊥ :=
    diffFixedField_shiftSubgroup_eq_bot h_ext h_nnc hy hz hE_diff
  have hfix_ne :
      diffGalIntermediateFixingSubgroup hE_diff.restrictDerivation (diffFixedField H) ≠ H := by
    rw [hbot, diffGalIntermediateFixingSubgroup_bot]
    exact hne.symm
  exact ⟨hne, hkrull, hipv, hzar, hbot, hfix_ne⟩

end TopologiesAndCounterexample

end Papers.arxiv_2203_00705
