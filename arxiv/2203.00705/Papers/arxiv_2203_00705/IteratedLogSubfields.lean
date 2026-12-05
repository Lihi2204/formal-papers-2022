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

public import Papers.arxiv_2203_00705.IteratedLogIndependence

/-!
# Iterated Logarithmic Equations and LIPV Subfields

Differential equations for $y$ ($y' = t^{-1}$) and $z_a$ ($z_a' = ((y+a)t)^{-1}$) over
$F = C(t)$ ($t' = 1$), the compiled-source sign discrepancy witness for `arXiv:2203.00705v1`
Section 4 (`\label{S:example}`), differential subfield closure of $E = F(y, \{z_a \mid a \in C\})$,
and realization of $F(y)$, $E_a = F(y, z_a)$, and $E$ as Picard--Vessiot, iterated
Picard--Vessiot, and locally iterated Picard--Vessiot subfields, formalized in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».diffEq_log`, `Papers.«arxiv-2203.00705».diffEq_iteratedLog_repaired`,
  `Papers.«arxiv-2203.00705».diffEq_iteratedLog_source_sign_ne_zero`: differential equations for
  `y` and `z_a`, repaired sign, and compiled-source sign discrepancy witness.
- `Papers.«arxiv-2203.00705».logSubfield`, `Papers.«arxiv-2203.00705».iteratedLogSubfieldAt`,
  `Papers.«arxiv-2203.00705».iteratedLogSubfield`,
  `Papers.«arxiv-2203.00705».isDifferentialIntermediateField_iteratedLogSubfield`,
  `Papers.«arxiv-2203.00705».isPicardVessiotSubfield_logSubfield`,
  `Papers.«arxiv-2203.00705».isPVSubfieldStep_logSubfield_iteratedLogSubfieldAt`,
  `Papers.«arxiv-2203.00705».isIPVSubfield_iteratedLogSubfieldAt`,
  `Papers.«arxiv-2203.00705».isLIPVSubfield_iteratedLogSubfield`: PV, IPV, and LIPV subfield
  realizations.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 4 (`\label{S:example}`, lines 274--335): differential equations and PV/IPV/LIPV
subfields for $F(y)$, $E_a = F(y, z_a)$, and $E = F(y, \{z_a \mid a \in C\})$.

## Formalization notes

- In `arXiv:2203.00705v1` (`\label{S:example}`), the differential equation displayed for `z_a`
  reads $(y+a)t Y'' - (y+a+1) Y' = 0$. Differentiating $z_a' = ((y+a)t)^{-1}$ yields
  $(y+a)t Y'' + (y+a+1) Y' = 0$ (`diffEq_iteratedLog_repaired`), whereas the minus sign
  evaluates to $-2(y+a+1)((y+a)t)^{-1} \ne 0$ (`diffEq_iteratedLog_source_sign_ne_zero`).
-/

@[expose] public section

open scoped IntermediateField

namespace Papers.arxiv_2203_00705

attribute [local instance 2000] Ring.toIntAlgebra

section DiffEqAndSubfields

private lemma deriv_inv_eq {Ω : Type*} [Field Ω] (D_Ω : Derivation ℤ Ω Ω) {u : Ω}
    (hu : u ≠ 0) : D_Ω u⁻¹ = -(D_Ω u * u⁻¹ ^ 2) := by
  have hmul : D_Ω (u * u⁻¹) = 0 := by rw [mul_inv_cancel₀ hu, D_Ω.map_one_eq_zero]
  rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul] at hmul
  have h1 : u * D_Ω u⁻¹ = -(u⁻¹ * D_Ω u) := eq_neg_of_add_eq_zero_left hmul
  calc D_Ω u⁻¹ = u⁻¹ * (u * D_Ω u⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    _ = -(D_Ω u * u⁻¹ ^ 2) := by rw [h1]; ring

private lemma ratFunc_X_algebraMap_ne_zero {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] : algebraMap (RatFunc C) Ω RatFunc.X ≠ 0 :=
  (map_ne_zero_iff (algebraMap (RatFunc C) Ω) (algebraMap (RatFunc C) Ω).injective).mpr
    RatFunc.X_ne_zero

private lemma y_add_C_ne_zero {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) (a : C) :
    y + algebraMap (RatFunc C) Ω (RatFunc.C a) ≠ 0 := by
  intro h0
  have hy_tr : Transcendental (RatFunc C) y := transcendental_of_deriv_eq_inv_X h_ext hy
  have heq : y = algebraMap (RatFunc C) Ω (-RatFunc.C a) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  exact hy_tr (heq ▸ isAlgebraic_algebraMap _)

/-- Differential equation for `y`: `t * y'' + y' = 0` when `y' = t⁻¹`. -/
theorem diffEq_log {C Ω : Type*} [Field C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω} (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    algebraMap (RatFunc C) Ω RatFunc.X * D_Ω (D_Ω y) + D_Ω y = 0 := by
  have ht_ne : algebraMap (RatFunc C) Ω RatFunc.X ≠ 0 := ratFunc_X_algebraMap_ne_zero
  have ht_der : D_Ω (algebraMap (RatFunc C) Ω RatFunc.X) = 1 := by
    rw [h_ext, ratFuncDeriv_X, map_one]
  rw [hy, deriv_inv_eq D_Ω ht_ne, ht_der, one_mul]
  field_simp [ht_ne]
  ring

/-- Repaired second-order differential equation for `z_a`: since `z_a' = ((y+a)t)⁻¹`,
we have `(y+a)t * z_a'' + (y+a+1) * z_a' = 0` (the compiled preprint displays a minus sign). -/
theorem diffEq_iteratedLog_repaired {C Ω : Type*} [Field C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω} (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C) :
    ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) * algebraMap (RatFunc C) Ω RatFunc.X) *
        D_Ω (D_Ω (z a)) +
      (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * D_Ω (z a) = 0 := by
  let t : Ω := algebraMap (RatFunc C) Ω RatFunc.X
  let u : Ω := (y + algebraMap (RatFunc C) Ω (RatFunc.C a)) * t
  by_cases hu : u = 0
  · rw [hz a]
    change u * D_Ω u⁻¹ + (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * u⁻¹ = 0
    rw [hu, zero_mul, inv_zero, mul_zero, add_zero]
  · have ht_ne : t ≠ 0 := by
      intro ht0; apply hu; simp [u, ht0]
    have hDC : D_Ω (algebraMap (RatFunc C) Ω (RatFunc.C a)) = 0 := by
      rw [h_ext, ratFuncDeriv_C, map_zero]
    have hDu : D_Ω u = y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1 := by
      dsimp only [u]
      rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul, map_add, hDC, add_zero, hy, h_ext, ratFuncDeriv_X,
        map_one, show t * (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹ = 1 from mul_inv_cancel₀ ht_ne]
      ring
    change u * D_Ω (D_Ω (z a)) + (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * D_Ω (z a) = 0
    rw [hz a]
    change u * D_Ω u⁻¹ + (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * u⁻¹ = 0
    rw [deriv_inv_eq D_Ω hu, hDu]
    field_simp [hu]
    ring

/-- Explicit compiled-source sign discrepancy witness for `arXiv:2203.00705v1`, Section 4
(`\label{S:example}`): with the minus sign displayed in the preprint, `(y+a)t * z_a'' - (y+a+1) *
z_a'` equals `-2 * (y+a+1) * ((y+a)t)⁻¹ ≠ 0`. -/
theorem diffEq_iteratedLog_source_sign_ne_zero {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C) :
    ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) * algebraMap (RatFunc C) Ω RatFunc.X) *
        D_Ω (D_Ω (z a)) -
      (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * D_Ω (z a) ≠ 0 := by
  have hrep := diffEq_iteratedLog_repaired h_ext hy hz a
  have hdiff : ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X) * D_Ω (D_Ω (z a)) -
      (y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * D_Ω (z a) =
      -(2 * ((y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1) * D_Ω (z a))) := by
    linear_combination hrep
  rw [hdiff, neg_ne_zero]
  have h2 : (2 : Ω) ≠ 0 := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap (RatFunc C) Ω).injective
    norm_num
  have hya1 : y + algebraMap (RatFunc C) Ω (RatFunc.C a) + 1 ≠ 0 := by
    have h1 : (1 : Ω) = algebraMap (RatFunc C) Ω (RatFunc.C 1) := by simp [map_one]
    rw [add_assoc, h1, ← map_add, ← map_add]
    exact y_add_C_ne_zero h_ext hy (a + 1)
  have hya0 : y + algebraMap (RatFunc C) Ω (RatFunc.C a) ≠ 0 := y_add_C_ne_zero h_ext hy a
  have ht_ne : algebraMap (RatFunc C) Ω RatFunc.X ≠ 0 := ratFunc_X_algebraMap_ne_zero
  have hdz_ne : D_Ω (z a) ≠ 0 := by
    rw [hz a]
    exact inv_ne_zero (mul_ne_zero hya0 ht_ne)
  exact mul_ne_zero h2 (mul_ne_zero hya1 hdz_ne)

/-- The first-step logarithmic subfield `F(y)` inside `Ω`. -/
noncomputable def logSubfield (C : Type*) [Field C] {Ω : Type*} [Field Ω] [Algebra (RatFunc C) Ω]
    (y : Ω) : IntermediateField (RatFunc C) Ω :=
  (RatFunc C)⟮y⟯

/-- The individual iterated logarithmic subfield `E_a = F(y, z_a)` inside `Ω`. -/
noncomputable def iteratedLogSubfieldAt (C : Type*) [Field C] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) (a : C) : IntermediateField (RatFunc C) Ω :=
  IntermediateField.adjoin (RatFunc C) {y, z a}

/-- The compositum `E = F(y, {z_a | a ∈ C})` inside `Ω`. -/
noncomputable def iteratedLogSubfield (C : Type*) [Field C] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc C) Ω] (y : Ω) (z : C → Ω) : IntermediateField (RatFunc C) Ω :=
  IntermediateField.adjoin (RatFunc C) ({y} ∪ Set.range z)

/-- `iteratedLogSubfield C y z` is always a differential intermediate field of `(Ω, D_Ω)`. -/
theorem isDifferentialIntermediateField_iteratedLogSubfield {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    (iteratedLogSubfield C y z).IsDifferentialIntermediateField D_Ω := by
  let E := iteratedLogSubfield C y z
  let core : IntermediateField (RatFunc C) Ω :=
    { carrier := {u : Ω | u ∈ E ∧ D_Ω u ∈ E}
      zero_mem' := ⟨E.zero_mem, by rw [map_zero]; exact E.zero_mem⟩
      one_mem' := ⟨E.one_mem, by rw [D_Ω.map_one_eq_zero]; exact E.zero_mem⟩
      add_mem' := fun ha hb => ⟨E.add_mem ha.1 hb.1, by rw [map_add]; exact E.add_mem ha.2 hb.2⟩
      mul_mem' := fun ha hb => ⟨E.mul_mem ha.1 hb.1, by
        rw [D_Ω.leibniz, smul_eq_mul, smul_eq_mul]
        exact E.add_mem (E.mul_mem ha.1 hb.2) (E.mul_mem hb.1 ha.2)⟩
      inv_mem' := fun {a} ha => ⟨E.inv_mem ha.1, by
        by_cases h0 : a = 0
        · rw [h0, inv_zero, map_zero]; exact E.zero_mem
        · rw [deriv_inv_eq D_Ω h0, sq]
          exact E.neg_mem (E.mul_mem ha.2 (E.mul_mem (E.inv_mem ha.1) (E.inv_mem ha.1)))⟩
      algebraMap_mem' := fun f => ⟨E.algebraMap_mem f, by
        rw [h_ext]; exact E.algebraMap_mem (ratFuncDeriv C f)⟩ }
  have hle : E ≤ core := by
    change iteratedLogSubfield C y z ≤ core
    rw [iteratedLogSubfield, IntermediateField.adjoin_le_iff]
    intro w hw
    refine ⟨IntermediateField.subset_adjoin (RatFunc C) _ hw, ?_⟩
    rcases hw with hw | ⟨a, hw⟩
    · rw [hw, hy]
      exact E.inv_mem (E.algebraMap_mem RatFunc.X)
    · rw [← hw, hz a]
      exact E.inv_mem (E.mul_mem
        (E.add_mem (IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl))
          (E.algebraMap_mem _))
        (E.algebraMap_mem _))
  exact fun _ hx => (hle hx).2

/-- `logSubfield C y` equals `diffAdjoin (RatFunc C) D_Ω {y}` when `y' = t⁻¹`. -/
theorem logSubfield_eq_diffAdjoin {C Ω : Type*} [Field C] [Field Ω] [Algebra (RatFunc C) Ω]
    {D_Ω : Derivation ℤ Ω Ω} (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    logSubfield C y = diffAdjoin (RatFunc C) D_Ω {y} := by
  have hbot : (⊥ : IntermediateField (RatFunc C) Ω).IsDifferentialIntermediateField D_Ω :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  have hFy_eq : logSubfield C y =
      IntermediateField.adjoin (RatFunc C)
        (((⊥ : IntermediateField (RatFunc C) Ω) : Set Ω) ∪ {y}) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · rw [logSubfield, IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
    · rintro w (hw | hwy)
      · obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hw
        exact (logSubfield C y).algebraMap_mem k
      · rw [hwy]; exact IntermediateField.mem_adjoin_simple_self (RatFunc C) y
  have hFy_diff : (logSubfield C y).IsDifferentialIntermediateField D_Ω := by
    rw [hFy_eq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hbot
      ⟨algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) (RatFunc.X : RatFunc C)⁻¹, by
        change algebraMap (⊥ : IntermediateField (RatFunc C) Ω) Ω
            (algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω)
              (RatFunc.X : RatFunc C)⁻¹) = D_Ω y
        rw [← IsScalarTower.algebraMap_apply (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) Ω,
          map_inv₀]
        exact hy.symm⟩
  refine le_antisymm ?_ ?_
  · rw [logSubfield, IntermediateField.adjoin_simple_le_iff]
    exact subset_diffAdjoin D_Ω {y} rfl
  · rw [diffAdjoin_le_iff hFy_diff, Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self (RatFunc C) y

/-- `logSubfield C y` is a Picard--Vessiot subfield of `Ω` over `(RatFunc C, ratFuncDeriv C)`
for `t Y'' + Y' = 0` (`IsPicardVessiotSubfield`). -/
theorem isPicardVessiotSubfield_logSubfield {C Ω : Type*} [Field C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    IsPicardVessiotSubfield (ratFuncDeriv C) D_Ω (logSubfield C y) := by
  have hFy_eq := logSubfield_eq_diffAdjoin h_ext hy
  have hFy_diff : (logSubfield C y).IsDifferentialIntermediateField D_Ω := by
    rw [hFy_eq]
    exact isDifferentialIntermediateField_diffAdjoin h_ext {y}
  have hbot_diff : (⊥ : IntermediateField (RatFunc C) Ω).IsDifferentialIntermediateField D_Ω :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  refine ⟨h_ext, bot_le, hbot_diff, hFy_diff, ?_⟩
  let _ : Algebra (⊥ : IntermediateField (RatFunc C) Ω) (logSubfield C y) :=
    (IntermediateField.inclusion bot_le).toRingHom.toAlgebra
  let M := logSubfield C y
  let a : Fin 2 → (⊥ : IntermediateField (RatFunc C) Ω) := fun j =>
    Fin.cases 0 (fun _ => algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω)
      (RatFunc.X : RatFunc C)⁻¹) j
  have hy_sol_eqn :
      D_Ω (D_Ω y) + (algebraMap (RatFunc C) Ω (RatFunc.X : RatFunc C)⁻¹) * D_Ω y = 0 := by
    have ht_ne : algebraMap (RatFunc C) Ω RatFunc.X ≠ 0 := ratFunc_X_algebraMap_ne_zero
    have hdeq := diffEq_log h_ext hy
    rw [map_inv₀]
    field_simp [ht_ne]
    linear_combination hdeq
  let yM : M := ⟨y, IntermediateField.mem_adjoin_simple_self (RatFunc C) y⟩
  have hyM_sol : yM ∈ solutionSpace hFy_diff.restrictDerivation a := by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    change D_Ω (D_Ω y) + (0 * y + (algebraMap (RatFunc C) Ω (RatFunc.X : RatFunc C)⁻¹) * D_Ω y) =
      0
    rw [zero_mul, zero_add]
    exact hy_sol_eqn
  have h1M_sol : (1 : M) ∈ solutionSpace hFy_diff.restrictDerivation a := by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    have h2_1 : ((hFy_diff.restrictDerivation : M → M)^[2] (1 : M) : Ω) = 0 := by
      change D_Ω (D_Ω 1) = 0; rw [D_Ω.map_one_eq_zero, map_zero]
    have h1_1 : ((hFy_diff.restrictDerivation : M → M)^[1] (1 : M) : Ω) = 0 := D_Ω.map_one_eq_zero
    change ((hFy_diff.restrictDerivation : M → M)^[2] (1 : M) : Ω) +
        (0 * ((hFy_diff.restrictDerivation : M → M)^[0] (1 : M) : Ω) +
          (algebraMap (RatFunc C) Ω (RatFunc.X : RatFunc C)⁻¹) *
            ((hFy_diff.restrictDerivation : M → M)^[1] (1 : M) : Ω)) = 0
    rw [h2_1, h1_1, zero_mul, mul_zero, add_zero, add_zero]
  refine ⟨2, a, fun _ => Subtype.ext rfl, ?_, ?_, ?_⟩
  · intro c hc
    have hc_om : (c : Ω) ∈ D_Ω.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      exact congrArg Subtype.val (Derivation.mem_constantSubring_iff.mp hc)
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc (c : Ω) hc_om
    refine ⟨algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) c₀, ?_, ?_⟩
    · rw [Derivation.mem_constantSubfield_iff]
      exact Subtype.ext (by
        change D_Ω (algebraMap (RatFunc C) Ω c₀) = 0
        rw [h_ext, Derivation.mem_constantSubfield_iff.mp hc₀, map_zero])
    · exact Subtype.ext hc₀_eq
  · rw [hasFullSolutionSet_iff]
    let fbasis : Fin 2 → M := Fin.cases (1 : M) (fun _ => yM)
    have hli : LinearIndependent hFy_diff.restrictDerivation.constantSubfield fbasis := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg0 : ((g 0 : hFy_diff.restrictDerivation.constantSubfield) : Ω) * 1 +
          ((g 1 : hFy_diff.restrictDerivation.constantSubfield) : Ω) * y = 0 := by
        rw [Fin.sum_univ_two] at hg
        exact congrArg (fun x : M => (x : Ω)) hg
      have hD0 := congrArg D_Ω hg0
      rw [D_Ω.map_add, D_Ω.leibniz, D_Ω.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_zero, D_Ω.map_one_eq_zero,
        show D_Ω ((g 0 : hFy_diff.restrictDerivation.constantSubfield) : Ω) = 0 from
          congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g 0).2),
        show D_Ω ((g 1 : hFy_diff.restrictDerivation.constantSubfield) : Ω) = 0 from
          congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g 1).2),
        hy] at hD0
      have hg1_zero : ((g 1 : hFy_diff.restrictDerivation.constantSubfield) : Ω) = 0 :=
        (mul_eq_zero.mp (by linear_combination hD0)).resolve_right
          (inv_ne_zero ratFunc_X_algebraMap_ne_zero)
      have hg0_zero : ((g 0 : hFy_diff.restrictDerivation.constantSubfield) : Ω) = 0 := by
        rw [hg1_zero, zero_mul, add_zero, mul_one] at hg0
        exact hg0
      cases i using Fin.cases with
      | zero => exact Subtype.ext (Subtype.ext hg0_zero)
      | succ j =>
        obtain rfl : j = 0 := Fin.eq_zero j
        exact Subtype.ext (Subtype.ext hg1_zero)
    let w : Fin 2 → solutionSpace hFy_diff.restrictDerivation a := fun i =>
      ⟨fbasis i, by
        cases i using Fin.cases with
        | zero => exact h1M_sol
        | succ _ => exact hyM_sol⟩
    have hli_w : LinearIndependent hFy_diff.restrictDerivation.constantSubfield w :=
      LinearIndependent.of_comp (solutionSpace hFy_diff.restrictDerivation a).subtype hli
    have : FiniteDimensional hFy_diff.restrictDerivation.constantSubfield
        (solutionSpace hFy_diff.restrictDerivation a) :=
      finiteDimensional_solutionSpace hFy_diff.restrictDerivation a
    have hle := finrank_solutionSpace_le hFy_diff.restrictDerivation a
    have hge : 2 ≤ Module.finrank hFy_diff.restrictDerivation.constantSubfield
        (solutionSpace hFy_diff.restrictDerivation a) := by
      have hcard := hli_w.fintype_card_le_finrank
      simpa using hcard
    omega
  · rw [eq_top_iff]
    intro w _
    let D_sub : IntermediateField (⊥ : IntermediateField (RatFunc C) Ω) M :=
      diffAdjoin (⊥ : IntermediateField (RatFunc C) Ω) hFy_diff.restrictDerivation
        (solutionSpace hFy_diff.restrictDerivation a : Set M)
    have hsub_y : yM ∈ D_sub := subset_diffAdjoin _ _ hyM_sol
    let D_sub_F : IntermediateField (RatFunc C) M :=
      { D_sub.toSubfield with
        algebraMap_mem' := fun f =>
          D_sub.algebraMap_mem (algebraMap (RatFunc C) (⊥ : IntermediateField (RatFunc C) Ω) f) }
    have hle_top : logSubfield C y ≤ (D_sub_F.map M.val) := by
      rw [logSubfield, IntermediateField.adjoin_simple_le_iff]
      exact ⟨yM, hsub_y, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := hle_top w.2
    exact Subtype.ext hu_eq ▸ hu

/-- `logSubfield C y ≤ iteratedLogSubfieldAt C y z a` is a Picard--Vessiot subfield step
inside `(Ω, D_Ω)`. -/
theorem isPVSubfieldStep_logSubfield_iteratedLogSubfieldAt {C Ω : Type*} [Field C] [CharZero C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C) :
    IsPVSubfieldStep D_Ω (logSubfield C y) (iteratedLogSubfieldAt C y z a) := by
  have hFy_diff : (logSubfield C y).IsDifferentialIntermediateField D_Ω := by
    rw [logSubfield_eq_diffAdjoin h_ext hy]
    exact isDifferentialIntermediateField_diffAdjoin h_ext {y}
  have hdz : D_Ω (z a) ∈ logSubfield C y := by
    rw [hz a]
    exact (logSubfield C y).inv_mem ((logSubfield C y).mul_mem
      ((logSubfield C y).add_mem (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)
        ((logSubfield C y).algebraMap_mem _))
      ((logSubfield C y).algebraMap_mem _))
  have hle : logSubfield C y ≤ iteratedLogSubfieldAt C y z a := by
    rw [logSubfield, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)
  have hEa_eq : iteratedLogSubfieldAt C y z a =
      IntermediateField.adjoin (RatFunc C) (((logSubfield C y : IntermediateField (RatFunc C) Ω) :
        Set Ω) ∪ {z a}) := by
    refine le_antisymm ?_ ?_
    · rw [iteratedLogSubfieldAt, IntermediateField.adjoin_le_iff]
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
  have hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField D_Ω := by
    rw [hEa_eq]
    exact Derivation.isDifferential_adjoin_of_isPrimitive hFy_diff ⟨⟨D_Ω (z a), hdz⟩, rfl⟩
  refine ⟨hle, hFy_diff, hEa_diff, ?_⟩
  let _ : Algebra (logSubfield C y) (iteratedLogSubfieldAt C y z a) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let M := logSubfield C y
  let N := iteratedLogSubfieldAt C y z a
  let β : M := ⟨D_Ω (z a), hdz⟩
  have hdz_ne : β ≠ 0 := by
    intro h0
    have h0' : D_Ω (z a) = 0 := congrArg Subtype.val h0
    rw [hz a] at h0'
    exact inv_ne_zero (mul_ne_zero (y_add_C_ne_zero h_ext hy a) ratFunc_X_algebraMap_ne_zero) h0'
  let α : M := -(hFy_diff.restrictDerivation β) / β
  let coeffs : Fin 2 → M := fun j => Fin.cases 0 (fun _ => α) j
  let zN : N := ⟨z a, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)⟩
  have hz_sol : zN ∈ solutionSpace hEa_diff.restrictDerivation coeffs := by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    change D_Ω (β : Ω) + (0 * z a + (α : Ω) * (β : Ω)) = 0
    have hα_val : (α : Ω) = -(D_Ω (β : Ω)) / (β : Ω) := rfl
    have hβ_ne : (β : Ω) ≠ 0 := fun h => hdz_ne (Subtype.ext h)
    rw [zero_mul, zero_add, hα_val]
    field_simp [hβ_ne]
    ring
  have h1_sol : (1 : N) ∈ solutionSpace hEa_diff.restrictDerivation coeffs := by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    have hd1 : ((hEa_diff.restrictDerivation : N → N)^[1] (1 : N) : Ω) = 0 := D_Ω.map_one_eq_zero
    have hd2 : ((hEa_diff.restrictDerivation : N → N)^[2] (1 : N) : Ω) = 0 := by
      change D_Ω (D_Ω 1) = 0; rw [D_Ω.map_one_eq_zero, map_zero]
    change ((hEa_diff.restrictDerivation : N → N)^[2] (1 : N) : Ω) +
        (0 * ((hEa_diff.restrictDerivation : N → N)^[0] (1 : N) : Ω) +
          (α : Ω) * ((hEa_diff.restrictDerivation : N → N)^[1] (1 : N) : Ω)) = 0
    rw [hd2, hd1, zero_mul, mul_zero, add_zero, add_zero]
  refine ⟨2, coeffs, fun _ => Subtype.ext rfl, ?_, ?_, ?_⟩
  · intro c hc
    have hc_om : (c : Ω) ∈ D_Ω.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      exact congrArg Subtype.val (Derivation.mem_constantSubring_iff.mp hc)
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc (c : Ω) hc_om
    refine ⟨algebraMap (RatFunc C) M c₀, ?_, ?_⟩
    · rw [Derivation.mem_constantSubfield_iff]
      exact Subtype.ext (by
        change D_Ω (algebraMap (RatFunc C) Ω c₀) = 0
        rw [h_ext, Derivation.mem_constantSubfield_iff.mp hc₀, map_zero])
    · exact Subtype.ext hc₀_eq
  · rw [hasFullSolutionSet_iff]
    let fbasis : Fin 2 → N := Fin.cases (1 : N) (fun _ => zN)
    have hli : LinearIndependent hEa_diff.restrictDerivation.constantSubfield fbasis := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg0 : ((g 0 : hEa_diff.restrictDerivation.constantSubfield) : Ω) * 1 +
          ((g 1 : hEa_diff.restrictDerivation.constantSubfield) : Ω) * z a = 0 := by
        rw [Fin.sum_univ_two] at hg
        exact congrArg (fun x : N => (x : Ω)) hg
      have hD0 := congrArg D_Ω hg0
      rw [D_Ω.map_add, D_Ω.leibniz, D_Ω.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_zero, D_Ω.map_one_eq_zero,
        show D_Ω ((g 0 : hEa_diff.restrictDerivation.constantSubfield) : Ω) = 0 from
          congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g 0).2),
        show D_Ω ((g 1 : hEa_diff.restrictDerivation.constantSubfield) : Ω) = 0 from
          congrArg Subtype.val (Derivation.mem_constantSubfield_iff.mp (g 1).2)] at hD0
      have hβ_ne : D_Ω (z a) ≠ 0 := fun h => hdz_ne (Subtype.ext h)
      have hg1_zero : ((g 1 : hEa_diff.restrictDerivation.constantSubfield) : Ω) = 0 :=
        (mul_eq_zero.mp (by linear_combination hD0)).resolve_right hβ_ne
      have hg0_zero : ((g 0 : hEa_diff.restrictDerivation.constantSubfield) : Ω) = 0 := by
        rw [hg1_zero, zero_mul, add_zero, mul_one] at hg0
        exact hg0
      cases i using Fin.cases with
      | zero => exact Subtype.ext (Subtype.ext hg0_zero)
      | succ j =>
        obtain rfl : j = 0 := Fin.eq_zero j
        exact Subtype.ext (Subtype.ext hg1_zero)
    let w : Fin 2 → solutionSpace hEa_diff.restrictDerivation coeffs := fun i =>
      ⟨fbasis i, by
        cases i using Fin.cases with
        | zero => exact h1_sol
        | succ _ => exact hz_sol⟩
    have hli_w : LinearIndependent hEa_diff.restrictDerivation.constantSubfield w :=
      LinearIndependent.of_comp (solutionSpace hEa_diff.restrictDerivation coeffs).subtype hli
    have : FiniteDimensional hEa_diff.restrictDerivation.constantSubfield
        (solutionSpace hEa_diff.restrictDerivation coeffs) :=
      finiteDimensional_solutionSpace hEa_diff.restrictDerivation coeffs
    have hle' := finrank_solutionSpace_le hEa_diff.restrictDerivation coeffs
    have hge := hli_w.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hge
    omega
  · rw [eq_top_iff]
    intro w _
    let D_sub : IntermediateField M N := diffAdjoin M hEa_diff.restrictDerivation
      (solutionSpace hEa_diff.restrictDerivation coeffs : Set N)
    have hz_in : zN ∈ D_sub := subset_diffAdjoin _ _ hz_sol
    let D_sub_F : IntermediateField (RatFunc C) N :=
      { D_sub.toSubfield with
        algebraMap_mem' := fun f => D_sub.algebraMap_mem (algebraMap (RatFunc C) M f) }
    have hN_le : N ≤ D_sub_F.map N.val := by
      change iteratedLogSubfieldAt C y z a ≤ D_sub_F.map N.val
      rw [iteratedLogSubfieldAt, IntermediateField.adjoin_le_iff]
      intro u hmem
      rcases hmem with hu | hu
      · rw [hu]
        let yN : N := ⟨y, IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)⟩
        let yM : M := ⟨y, IntermediateField.mem_adjoin_simple_self (RatFunc C) y⟩
        exact ⟨yN, D_sub.algebraMap_mem yM, rfl⟩
      · rw [hu]
        exact ⟨zN, hz_in, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := hN_le w.2
    exact Subtype.ext hu_eq ▸ hu

/-- Each `iteratedLogSubfieldAt C y z a` (`E_a = F(y, z_a)`) is an IPV subfield over
`(RatFunc C, ratFuncDeriv C)`. -/
theorem isIPVSubfield_iteratedLogSubfieldAt {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    (a : C) :
    IsIPVSubfield (ratFuncDeriv C) D_Ω (iteratedLogSubfieldAt C y z a) :=
  isIPVSubfield_of_isPVSubfieldStep h_ext
    (isIPVSubfield_of_isPVSubfieldStep h_ext (isIPVSubfield_bot h_ext)
      (isPicardVessiotSubfield_logSubfield h_ext h_nnc hy).2)
    (isPVSubfieldStep_logSubfield_iteratedLogSubfieldAt h_ext h_nnc hy hz a)

/-- The compositum `iteratedLogSubfield C y z` (`E = F(y, {z_a | a ∈ C})`) is a LIPV subfield
over `(RatFunc C, ratFuncDeriv C)` when `C` is algebraically closed of characteristic zero. -/
theorem isLIPVSubfield_iteratedLogSubfield {C Ω : Type*} [Field C] [CharZero C] [IsAlgClosed C]
    [Field Ω] [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹) :
    IsLIPVSubfield (ratFuncDeriv C) D_Ω (iteratedLogSubfield C y z) := by
  have : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  have hsup : iteratedLogSubfield C y z =
      (logSubfield C y) ⊔ (⨆ a : C, iteratedLogSubfieldAt C y z a) := by
    refine le_antisymm ?_ ?_
    · rw [iteratedLogSubfield, IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with hw | ⟨a, hw⟩
      · rw [hw]
        exact (@le_sup_left (IntermediateField (RatFunc C) Ω) _ _ _)
          (IntermediateField.mem_adjoin_simple_self (RatFunc C) y)
      · rw [← hw]
        refine (@le_sup_right (IntermediateField (RatFunc C) Ω) _ _ _) ?_
        refine (le_iSup (fun a => iteratedLogSubfieldAt C y z a) a) ?_
        exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr rfl)
    · refine sup_le ?_ (iSup_le fun a => ?_)
      · rw [logSubfield, IntermediateField.adjoin_simple_le_iff]
        exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)
      · rw [iteratedLogSubfieldAt, IntermediateField.adjoin_le_iff]
        intro w hmem
        rcases hmem with hw | hw
        · rw [hw]; exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inl rfl)
        · rw [hw]; exact IntermediateField.subset_adjoin (RatFunc C) _ (Or.inr ⟨a, rfl⟩)
  rw [hsup]
  exact isLIPVSubfield_sup h_ext h_nnc
    (isIPVSubfield_of_isPVSubfieldStep h_ext (isIPVSubfield_bot h_ext)
      (isPicardVessiotSubfield_logSubfield h_ext h_nnc hy).2).isLIPVSubfield
    (isLIPVSubfield_iSup h_ext h_nnc fun a =>
      (isIPVSubfield_iteratedLogSubfieldAt h_ext h_nnc hy hz a).isLIPVSubfield)

end DiffEqAndSubfields

end Papers.arxiv_2203_00705
