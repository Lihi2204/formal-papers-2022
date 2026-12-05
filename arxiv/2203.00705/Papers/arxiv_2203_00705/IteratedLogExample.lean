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

public import Papers.arxiv_2203_00705.IntermediateCharacterization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.FinTrdeg

/-!
# Instantiation of the Iterated Logarithmic Example in `CompletePVClosure`

Realization of the iterated logarithmic system $y' = t^{-1}$ and $z_a' = ((y + a) t)^{-1}$
($a \in C$) in stages $F_1$ and $F_2$ of `CompletePVClosure (ratFuncDeriv C)`, verification of
normality, minimality over $F(y, z_0)$, non-Picard--Vessiotness of
$E = F(y, \{z_a \mid a \in C\})$, non-normality of the IPV intermediate field $E_a = F(y, z_a)$,
unrestricted counterexample instantiation to the topological fundamental theorem for normal LIPV
extensions, concrete specializations over $\mathbb{C}$ (including non-polynomiality of right
translation by $(\exp, 0)$) and $\overline{\mathbb{Q}}$, and differential embedding of
$(C(t), d/dt)$ into stage $1$ of `CompletePVClosure (0 : Derivation ℤ C C)`, formalized in Lean
with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».exists_log_mem_pvTowerSubfield_one`,
  `Papers.«arxiv-2203.00705».exists_iteratedLog_mem_pvTowerSubfield_two`,
  `Papers.«arxiv-2203.00705».exists_iteratedLogSystem_in_completePVClosure`: realization of $y$ in
  `pvTowerSubfield (ratFuncDeriv C) 1`, $z_a$ in `pvTowerSubfield (ratFuncDeriv C) 2`, and the
  full system inside `CompletePVClosure (ratFuncDeriv C)`.
- `Papers.«arxiv-2203.00705».isNormalIntermediateField_iteratedLogSubfield`,
  `Papers.«arxiv-2203.00705».isNormalLIPV_iteratedLogSubfield`,
  `Papers.«arxiv-2203.00705».iteratedLogSubfield_le_of_isNormalIntermediateField`,
  `Papers.«arxiv-2203.00705».not_isPicardVessiotExt_iteratedLogSubfield`,
  `Papers.«arxiv-2203.00705».not_isNormalIntermediateField_iteratedLogSubfieldAt`,
  `Papers.«arxiv-2203.00705».not_isNormalLIPV_iteratedLogSubfieldAt`: normality, minimality over
  $E_a = F(y, z_a)$, failure to be Picard--Vessiot, and non-normality of the IPV subfield $E_a$.
- `Papers.«arxiv-2203.00705».exists_normalLIPV_counterexample_to_topological_fundamental`,
  `Papers.«arxiv-2203.00705».completePVClosure_ratFunc_complex_example`,
  `Papers.«arxiv-2203.00705».completePVClosure_ratFunc_algClosureRat_example`,
  `Papers.«arxiv-2203.00705».isAlgClosed_constantSubfield_zeroDeriv`,
  `Papers.«arxiv-2203.00705».exists_ratFunc_embed_pvTowerSubfield_one_of_zeroDeriv`: topological
  counterexample instantiation in `CompletePVClosure`, specializations over `ℂ` and
  `AlgebraicClosure ℚ`, and differential embedding of `RatFunc C` into `pvTowerSubfield 0 1`.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 1 (Introduction, lines 113--114): special case $F = C$ with zero derivation, where
  $C(t) \subseteq C_1 \subseteq C_\infty$ (`exists_ratFunc_embed_pvTowerSubfield_one_of_zeroDeriv`).
- Section 4 (`\label{S:example}`, lines 274--385): instantiation of $y \in F_1$ and $z_a \in F_2$
  inside $F_\infty$, normality and minimality of $E$ over $E_0$, non-PVness of $E$, non-normality
  of $E_0$, wreath-product Galois groups $G(E/F)^{\mathrm{op}} \simeq \mathrm{Map}(C, C) \rtimes C$
  and $G(E/F(y)) \simeq \mathrm{Map}(C, C)$, and right-translation non-polynomiality over
  $\mathbb{C}$ via $\exp$.
- Section 5 (`\label{S:intchar}`, lines 551--553 and 623--636): application of Theorem 4
  (`\label{T:normal=>normal}`) and counterexample witness showing Krull-closed,
  IPV-stabilizer-closed, and Zariski-closed subgroups need not be Galois-closed in
  Theorem 5 (`README.md#formalization-notes`).
-/

public section

open scoped Polynomial IntermediateField MvPolynomial Topology

namespace Papers.arxiv_2203_00705

universe u

attribute [local instance 2000] Ring.toIntAlgebra

/-! ### Private helpers -/

section Helpers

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

private lemma isAlgClosed_of_constantSubfield_ratFuncDeriv {C : Type*} [Field C] [CharZero C]
    [IsAlgClosed (ratFuncDeriv C).constantSubfield] : IsAlgClosed C := by
  let e := (ratFuncConstEquiv C).symm
  exact ⟨fun p => by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := e.toRingHom) (p.map e.symm.toRingHom)⟩

private lemma exists_prim_pvTowerSubfield_succ {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i : ℕ}
    {β : CompletePVClosure D_F} (hβ_mem : β ∈ pvTowerSubfield D_F i) (hβ_ne : β ≠ 0) :
    ∃ w : CompletePVClosure D_F,
      w ∈ pvTowerSubfield D_F (i + 1) ∧ completePVClosureDeriv D_F w = β := by
  let D := completePVClosureDeriv D_F
  let Fi := pvTowerSubfield D_F i
  let Fsucc := pvTowerSubfield D_F (i + 1)
  let hi := isDifferentialIntermediateField_pvTowerSubfield D_F i
  let hsucc := isDifferentialIntermediateField_pvTowerSubfield D_F (i + 1)
  let hle : Fi ≤ Fsucc := pvTowerSubfield_mono D_F (Nat.le_succ i)
  let _ : Algebra Fi Fsucc := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have hPV := isPVClosure_pvTowerSubfield_succ D_F i
  let βi : Fi := ⟨β, hβ_mem⟩
  let α : Fi := -(hi.restrictDerivation βi) / βi
  let coeffs : Fin 2 → Fi := Fin.cases 0 (fun _ => α)
  have hfull : HasFullSolutionSet hsucc.restrictDerivation coeffs :=
    (isPVClosure_iff.mp hPV).2.2.1 coeffs
  rw [hasFullSolutionSet_iff] at hfull
  let V := solutionSpace hsucc.restrictDerivation coeffs
  let K := hsucc.restrictDerivation.constantSubfield
  have h1_sol : (1 : Fsucc) ∈ V := by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply]
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    have hd1 : ((hsucc.restrictDerivation : Fsucc → Fsucc)^[1] (1 : Fsucc) :
        CompletePVClosure D_F) = 0 := D.map_one_eq_zero
    have hd2 : ((hsucc.restrictDerivation : Fsucc → Fsucc)^[2] (1 : Fsucc) :
        CompletePVClosure D_F) = 0 := by
      change D (D 1) = 0
      rw [D.map_one_eq_zero, map_zero]
    change ((hsucc.restrictDerivation : Fsucc → Fsucc)^[2] (1 : Fsucc) :
        CompletePVClosure D_F) +
      (0 * ((hsucc.restrictDerivation : Fsucc → Fsucc)^[0] (1 : Fsucc) :
        CompletePVClosure D_F) +
        (α : CompletePVClosure D_F) *
          ((hsucc.restrictDerivation : Fsucc → Fsucc)^[1] (1 : Fsucc) :
            CompletePVClosure D_F)) = 0
    rw [hd2, hd1, zero_mul, mul_zero, add_zero, add_zero]
  let v1 : V := ⟨1, h1_sol⟩
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : V => ((x : Fsucc) : CompletePVClosure D_F)) h0
    exact one_ne_zero h1
  have hex_nonconst : ∃ u : V, D (u : Fsucc).1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have htop_le : (⊤ : Submodule K V) ≤ K ∙ v1 := by
      intro u _
      have huK : (u : Fsucc) ∈ K := Derivation.mem_constantSubfield_iff.mpr (Subtype.ext (hall u))
      rw [Submodule.mem_span_singleton]
      exact ⟨⟨(u : Fsucc), huK⟩, Subtype.ext (Subtype.ext (mul_one _))⟩
    have hspan_top : K ∙ v1 = ⊤ := eq_top_iff.mpr htop_le
    have hdim1 : Module.finrank K ↥(K ∙ v1) = 1 := finrank_span_singleton hv1_ne
    have hdim2 : Module.finrank K ↥(K ∙ v1) = 2 := by
      rw [hspan_top, finrank_top]
      exact hfull
    omega
  obtain ⟨u, hu_deriv⟩ := hex_nonconst
  let y₀ : CompletePVClosure D_F := (u : Fsucc).1
  have hy₀_mem : y₀ ∈ Fsucc := (u : Fsucc).2
  have hu_sol := u.2
  rw [mem_solutionSpace_iff, monicLinearDiffOp_apply, Fin.sum_univ_two] at hu_sol
  have hdiff_eq : D (D y₀) + (-(D β) / β) * D y₀ = 0 := by
    have h0 := congrArg Subtype.val hu_sol
    change D (D y₀) + (0 * y₀ + (-(D β) / β) * D y₀) = 0 at h0
    rwa [zero_mul, zero_add] at h0
  let q : CompletePVClosure D_F := D y₀ / β
  have hq_mem : q ∈ Fsucc := Fsucc.div_mem (hsucc hy₀_mem) (hle hβ_mem)
  have hq_ne : q ≠ 0 := div_ne_zero hu_deriv hβ_ne
  have hq_mul : q * β = D y₀ := div_mul_cancel₀ (D y₀) hβ_ne
  have hDq_mul : D (q * β) = q * D β + β * D q := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  have hDDy : D (D y₀) = q * D β := by
    have h1 : D (D y₀) = (D β / β) * D y₀ := by linear_combination hdiff_eq
    rw [h1]
    dsimp only [q]
    field_simp [hβ_ne]
  have hDq : D q = 0 := by
    have hmul0 : β * D q = 0 := by
      have h1 : q * D β + β * D q = q * D β := by
        rw [← hDq_mul, hq_mul, hDDy]
      linear_combination h1
    exact (mul_eq_zero.mp hmul0).resolve_left hβ_ne
  refine ⟨q⁻¹ * y₀, Fsucc.mul_mem (Fsucc.inv_mem hq_mem) hy₀_mem, ?_⟩
  have hD_inv_mul : D (q * (q⁻¹ * y₀)) = q * D (q⁻¹ * y₀) := by
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hDq, mul_zero, add_zero]
  have hmul_cancel : q * (q⁻¹ * y₀) = y₀ := by
    rw [← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  have hqDw : q * D (q⁻¹ * y₀) = q * β := by
    rw [← hD_inv_mul, hmul_cancel, hq_mul]
  exact mul_left_cancel₀ hq_ne hqDw

private lemma not_le_of_fg_iteratedLog {C Ω : Type*} [Field C] [CharZero C] [Field Ω]
    [Algebra (RatFunc C) Ω] {D_Ω : Derivation ℤ Ω Ω}
    (h_ext : IsDiffExtension (ratFuncDeriv C) D_Ω)
    (h_nnc : Derivation.HasNoNewConstants (ratFuncDeriv C) D_Ω)
    {y : Ω} (hy : D_Ω y = (algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {z : C → Ω}
    (hz : ∀ a : C, D_Ω (z a) =
      ((y + algebraMap (RatFunc C) Ω (RatFunc.C a)) *
        algebraMap (RatFunc C) Ω RatFunc.X)⁻¹)
    {M : IntermediateField (RatFunc C) Ω} (hM_fg : M.FG)
    (h_le : iteratedLogSubfield C y z ≤ M) : False := by
  have h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
  have hz_indep : AlgebraicIndependent (RatFunc C)
      (fun a : C => (⟨z a, h_le (IntermediateField.subset_adjoin (RatFunc C) _
        (Or.inr ⟨a, rfl⟩))⟩ : M)) :=
    AlgebraicIndependent.of_comp M.val
      (h_indep.comp some fun _ _ h => Option.some_injective C h)
  have : Algebra.EssFiniteType (RatFunc C) M :=
    IntermediateField.essFiniteType_iff.mpr hM_fg
  have : Finite C := finite_of_algebraicIndependent hz_indep
  exact not_finite C

end Helpers

/-! ### Part 1: Realization of `(y, {z_a})` inside `CompletePVClosure (ratFuncDeriv C)` -/

section RealizationInCompletePVClosure

/-- Inside `CompletePVClosure (ratFuncDeriv C)`, stage `1` contains a logarithmic element `y`
satisfying `y' = t⁻¹`. -/
theorem exists_log_mem_pvTowerSubfield_one (C : Type u) [Field C] [CharZero C] [IsAlgClosed C] :
    let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
      isAlgClosed_constantSubfield_ratFuncDeriv C
    ∃ y : CompletePVClosure (ratFuncDeriv C),
      y ∈ pvTowerSubfield (ratFuncDeriv C) 1 ∧
        completePVClosureDeriv (ratFuncDeriv C) y =
          (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹ := by
  let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  let F0 := pvTowerSubfield (ratFuncDeriv C) 0
  let β : CompletePVClosure (ratFuncDeriv C) :=
    (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹
  have hβ_mem : β ∈ F0 := F0.inv_mem (F0.algebraMap_mem RatFunc.X)
  have hβ_ne : β ≠ 0 := inv_ne_zero ratFunc_X_algebraMap_ne_zero
  exact exists_prim_pvTowerSubfield_succ (ratFuncDeriv C) hβ_mem hβ_ne

/-- Given `y ∈ pvTowerSubfield (ratFuncDeriv C) 1` with `y' = t⁻¹`, stage `2` contains for
every `a : C` an iterated logarithmic element `z` satisfying `z' = ((y + a) * t)⁻¹`. -/
theorem exists_iteratedLog_mem_pvTowerSubfield_two {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy_mem : y ∈ pvTowerSubfield (ratFuncDeriv C) 1)
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    (a : C) :
    ∃ z : CompletePVClosure (ratFuncDeriv C),
      z ∈ pvTowerSubfield (ratFuncDeriv C) 2 ∧
        completePVClosureDeriv (ratFuncDeriv C) z =
          ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
            algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹ := by
  let F1 := pvTowerSubfield (ratFuncDeriv C) 1
  let β : CompletePVClosure (ratFuncDeriv C) :=
    ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
      algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹
  have hβ_mem : β ∈ F1 :=
    F1.inv_mem (F1.mul_mem (F1.add_mem hy_mem (F1.algebraMap_mem _)) (F1.algebraMap_mem _))
  have hβ_ne : β ≠ 0 :=
    inv_ne_zero (mul_ne_zero
      (y_add_C_ne_zero (isDiffExtension_completePVClosure (ratFuncDeriv C)) hy a)
      ratFunc_X_algebraMap_ne_zero)
  exact exists_prim_pvTowerSubfield_succ (ratFuncDeriv C) hβ_mem hβ_ne

/-- Combined realization of the iterated logarithmic system `(y, {z_a | a ∈ C})` inside
`CompletePVClosure (ratFuncDeriv C)` with `y ∈ F_1` and `z_a ∈ F_2`. -/
theorem exists_iteratedLogSystem_in_completePVClosure (C : Type u) [Field C] [CharZero C]
    [IsAlgClosed C] :
    let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
      isAlgClosed_constantSubfield_ratFuncDeriv C
    ∃ (y : CompletePVClosure (ratFuncDeriv C)) (z : C → CompletePVClosure (ratFuncDeriv C)),
      y ∈ pvTowerSubfield (ratFuncDeriv C) 1 ∧
      (∀ a : C, z a ∈ pvTowerSubfield (ratFuncDeriv C) 2) ∧
      completePVClosureDeriv (ratFuncDeriv C) y =
        (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹ ∧
      (∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
        ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
          algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹) := by
  let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  obtain ⟨y, hy_mem, hy⟩ := exists_log_mem_pvTowerSubfield_one C
  have hz_all : ∀ a : C, ∃ z : CompletePVClosure (ratFuncDeriv C),
      z ∈ pvTowerSubfield (ratFuncDeriv C) 2 ∧
        completePVClosureDeriv (ratFuncDeriv C) z =
          ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
            algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹ :=
    fun a => exists_iteratedLog_mem_pvTowerSubfield_two hy_mem hy a
  classical
  refine ⟨y, fun a => (hz_all a).choose, hy_mem, fun a => (hz_all a).choose_spec.1, hy,
    fun a => (hz_all a).choose_spec.2⟩

end RealizationInCompletePVClosure

/-! ### Part 2: Normality, minimality, non-PVness, and non-normal IPV witnesses -/

section NormalityAndMinimality

/-- The iterated logarithmic subfield `iteratedLogSubfield C y z` is a normal intermediate field
of `CompletePVClosure (ratFuncDeriv C)`. -/
theorem isNormalIntermediateField_iteratedLogSubfield {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹) :
    IsNormalIntermediateField (ratFuncDeriv C) (iteratedLogSubfield C y z) := by
  let D_F := ratFuncDeriv C
  let Ω := CompletePVClosure D_F
  let D := completePVClosureDeriv D_F
  let F := RatFunc C
  let E := iteratedLogSubfield C y z
  have h_ext : IsDiffExtension D_F D := isDiffExtension_completePVClosure D_F
  have h_nnc : Derivation.HasNoNewConstants D_F D := hasNoNewConstants_completePVClosure D_F
  have hE_diff : E.IsDifferentialIntermediateField D :=
    isDifferentialIntermediateField_iteratedLogSubfield h_ext hy hz
  rw [isNormalIntermediateField_mem_iff]
  refine ⟨hE_diff, fun σ _ hx => ?_⟩
  have hσ_y : ∃ b : C, (σ : Ω ≃ₐ[F] Ω) y = y + algebraMap F Ω (RatFunc.C b) := by
    have hD_σy : D ((σ : Ω ≃ₐ[F] Ω) y) = D y := by
      rw [← σ.2 y, hy, ← map_inv₀, (σ : Ω ≃ₐ[F] Ω).commutes, map_inv₀]
    have hconst : (σ : Ω ≃ₐ[F] Ω) y - y ∈ D.constantSubring := by
      rw [Derivation.mem_constantSubring_iff, map_sub, hD_σy, sub_self]
    obtain ⟨b_rf, hb_rf, hb_eq⟩ := h_nnc _ hconst
    obtain ⟨b, rfl⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hb_rf
    exact ⟨b, by linear_combination -hb_eq⟩
  obtain ⟨b, hb⟩ := hσ_y
  have hσ_mem : ∀ w ∈ ({y} ∪ Set.range z : Set Ω), (σ : Ω ≃ₐ[F] Ω) w ∈ E := by
    intro w hw
    rcases hw with rfl | ⟨a, rfl⟩
    · rw [hb]
      exact E.add_mem (IntermediateField.subset_adjoin F _ (Or.inl rfl)) (E.algebraMap_mem _)
    · have hD_σz : D ((σ : Ω ≃ₐ[F] Ω) (z a)) = D (z (a + b)) := by
        rw [← σ.2 (z a), hz a, map_inv₀, map_mul, map_add,
          (σ : Ω ≃ₐ[F] Ω).commutes, (σ : Ω ≃ₐ[F] Ω).commutes, hb, hz (a + b),
          map_add, map_add]
        dsimp only [F, Ω, D_F]
        congr 1
        ring
      have hconst : (σ : Ω ≃ₐ[F] Ω) (z a) - z (a + b) ∈ D.constantSubring := by
        rw [Derivation.mem_constantSubring_iff, map_sub, hD_σz, sub_self]
      obtain ⟨c_rf, hc_rf, hc_eq⟩ := h_nnc _ hconst
      obtain ⟨c, rfl⟩ := mem_constantSubfield_ratFuncDeriv_iff.mp hc_rf
      have hza_eq : (σ : Ω ≃ₐ[F] Ω) (z a) = z (a + b) + algebraMap F Ω (RatFunc.C c) := by
        linear_combination -hc_eq
      rw [hza_eq]
      exact E.add_mem (IntermediateField.subset_adjoin F _ (Or.inr ⟨a + b, rfl⟩))
        (E.algebraMap_mem _)
  have hle : E ≤ E.comap (σ : Ω ≃ₐ[F] Ω).toAlgHom :=
    IntermediateField.adjoin_le_iff.mpr hσ_mem
  exact hle hx

/-- By the equivalence of normality notions, `iteratedLogSubfield C y z` is a normal locally
iterated Picard--Vessiot extension of `(RatFunc C, ratFuncDeriv C)`. -/
theorem isNormalLIPV_iteratedLogSubfield {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField
      (completePVClosureDeriv (ratFuncDeriv C))) :
    IsNormalLIPV (ratFuncDeriv C) hE_diff.restrictDerivation := by
  have : IsAlgClosed C := isAlgClosed_of_constantSubfield_ratFuncDeriv
  have hLIPV := isLIPVSubfield_iteratedLogSubfield
    (isDiffExtension_completePVClosure (ratFuncDeriv C))
    (hasNoNewConstants_completePVClosure (ratFuncDeriv C)) hy hz
  exact (isNormalIntermediateField_iff_isNormalLIPV hLIPV).mp
    (isNormalIntermediateField_iteratedLogSubfield hy hz)

/-- Minimality of `iteratedLogSubfield C y z`: every normal intermediate field `K` of
`CompletePVClosure (ratFuncDeriv C)` containing `iteratedLogSubfieldAt C y z a` (in particular,
containing `E_0 = F(y, z_0)`) contains all of `iteratedLogSubfield C y z`. -/
theorem iteratedLogSubfield_le_of_isNormalIntermediateField {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {K : IntermediateField (RatFunc C) (CompletePVClosure (ratFuncDeriv C))}
    (hK_norm : IsNormalIntermediateField (ratFuncDeriv C) K)
    {a : C} (hEa_le : iteratedLogSubfieldAt C y z a ≤ K) :
    iteratedLogSubfield C y z ≤ K := by
  let D_F := ratFuncDeriv C
  let F := RatFunc C
  let E := iteratedLogSubfield C y z
  have h_ext := isDiffExtension_completePVClosure D_F
  have h_nnc := hasNoNewConstants_completePVClosure D_F
  have hE_diff := isDifferentialIntermediateField_iteratedLogSubfield h_ext hy hz
  have h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
  change IntermediateField.adjoin (RatFunc C) ({y} ∪ Set.range z) ≤ K
  rw [IntermediateField.adjoin_le_iff]
  intro w hw
  rcases hw with rfl | ⟨c, rfl⟩
  · exact hEa_le (IntermediateField.subset_adjoin F _ (Or.inl rfl))
  · obtain ⟨τ, _, hτz⟩ := exists_diffGal_of_wreath h_ext hy hz hE_diff h_indep 0 (c - a)
    obtain ⟨σ, hσ⟩ := exists_diffGal_extends_of_intermediateField hE_diff τ
    have hza_mem : z a ∈ K := hEa_le (IntermediateField.subset_adjoin F _ (Or.inr rfl))
    have hσ_mem : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (z a) ∈ K :=
      hK_norm.mem_of_mem σ hza_mem
    have hσ_eq : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (z a) = z c := by
      have h1 := hσ ⟨z a, IntermediateField.subset_adjoin F _ (Or.inr ⟨a, rfl⟩)⟩
      have h2 := hτz a
      rw [Pi.zero_apply, map_zero, map_zero, add_zero, add_sub_cancel] at h2
      exact h1.trans h2
    rwa [hσ_eq] at hσ_mem

/-- `iteratedLogSubfield C y z` is NOT a Picard--Vessiot extension of `(RatFunc C, ratFuncDeriv C)`
since it is not finitely generated as a field extension over `RatFunc C`. -/
theorem not_isPicardVessiotExt_iteratedLogSubfield {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    (hE_diff : (iteratedLogSubfield C y z).IsDifferentialIntermediateField
      (completePVClosureDeriv (ratFuncDeriv C))) :
    ¬ IsPicardVessiotExt (ratFuncDeriv C) hE_diff.restrictDerivation := by
  intro hPV
  let E := iteratedLogSubfield C y z
  have h_ext := isDiffExtension_completePVClosure (ratFuncDeriv C)
  have h_nnc := hasNoNewConstants_completePVClosure (ratFuncDeriv C)
  have h_indep := algebraicIndependent_log_iterated h_ext h_nnc hy hz
  have hz_indep : AlgebraicIndependent (RatFunc C)
      (fun a : C => (⟨z a, IntermediateField.subset_adjoin (RatFunc C) _
        (Or.inr ⟨a, rfl⟩)⟩ : E)) :=
    AlgebraicIndependent.of_comp E.val
      (h_indep.comp some fun _ _ h => Option.some_injective C h)
  have : Algebra.EssFiniteType (RatFunc C) E :=
    IntermediateField.fg_top_iff.mp (IsPicardVessiotExt.fg hPV)
  have : Finite C := finite_of_algebraicIndependent hz_indep
  exact not_finite C

/-- Each `iteratedLogSubfieldAt C y z a` (`E_a = F(y, z_a)`) fails to be a normal intermediate
field of `CompletePVClosure (ratFuncDeriv C)` (witnessing a non-normal IPV subfield). -/
theorem not_isNormalIntermediateField_iteratedLogSubfieldAt {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    (a : C) :
    ¬ IsNormalIntermediateField (ratFuncDeriv C) (iteratedLogSubfieldAt C y z a) := by
  intro hEa_norm
  have h_le : iteratedLogSubfield C y z ≤ iteratedLogSubfieldAt C y z a :=
    iteratedLogSubfield_le_of_isNormalIntermediateField hy hz hEa_norm le_rfl
  have hEa_fg : (iteratedLogSubfieldAt C y z a).FG :=
    IntermediateField.fg_adjoin_of_finite ((Set.finite_singleton (z a)).insert y)
  exact not_le_of_fg_iteratedLog (isDiffExtension_completePVClosure (ratFuncDeriv C))
    (hasNoNewConstants_completePVClosure (ratFuncDeriv C)) hy hz hEa_fg h_le

/-- Each `iteratedLogSubfieldAt C y z a` (`E_a = F(y, z_a)`) fails to be a normal LIPV extension
of `(RatFunc C, ratFuncDeriv C)` inside `CompletePVClosure (ratFuncDeriv C)`. -/
theorem not_isNormalLIPV_iteratedLogSubfieldAt {C : Type u} [Field C] [CharZero C]
    {_ : IsAlgClosed (ratFuncDeriv C).constantSubfield}
    {y : CompletePVClosure (ratFuncDeriv C)}
    (hy : completePVClosureDeriv (ratFuncDeriv C) y =
      (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    {z : C → CompletePVClosure (ratFuncDeriv C)}
    (hz : ∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
      ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
        algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)
    (a : C)
    (hEa_diff : (iteratedLogSubfieldAt C y z a).IsDifferentialIntermediateField
      (completePVClosureDeriv (ratFuncDeriv C))) :
    ¬ IsNormalLIPV (ratFuncDeriv C) hEa_diff.restrictDerivation := by
  have hEa_ipv := isIPVSubfield_iteratedLogSubfieldAt
    (isDiffExtension_completePVClosure (ratFuncDeriv C))
    (hasNoNewConstants_completePVClosure (ratFuncDeriv C)) hy hz a
  intro h_norm
  exact not_isNormalIntermediateField_iteratedLogSubfieldAt hy hz a
    ((isNormalIntermediateField_iff_isNormalLIPV hEa_ipv.isLIPVSubfield).mpr h_norm)

end NormalityAndMinimality

/-! ### Part 3: Topological counterexample witness and base specializations -/

section TopologicalCounterexampleAndSpecializations

/-- Inside `CompletePVClosure (ratFuncDeriv C)`, there exists a normal LIPV subfield `E` over
`F = RatFunc C` (with intermediate subfield `Fy ≤ E`) such that `G(E/F)^op ≃ IteratedLogWreathGroup
C`, `G(E/Fy) ≃ Multiplicative (C → C)`, and `Derivation.diffGal F hE_diff.restrictDerivation`
admits a proper (`≠ ⊤`) subgroup `H` that is closed in the Krull, IPV-stabilizer, and Zariski
topologies, yet `diffFixedField H = ⊥` and hence `H` is not Galois-closed. -/
theorem exists_normalLIPV_counterexample_to_topological_fundamental (C : Type u)
    [Field C] [CharZero C] [IsAlgClosed C] :
    let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
      isAlgClosed_constantSubfield_ratFuncDeriv C
    ∃ (E : IntermediateField (RatFunc C) (CompletePVClosure (ratFuncDeriv C)))
      (hE_diff : E.IsDifferentialIntermediateField (completePVClosureDeriv (ratFuncDeriv C)))
      (Fy : IntermediateField (RatFunc C) (CompletePVClosure (ratFuncDeriv C)))
      (hFyE : Fy ≤ E)
      (eW : (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ ≃*
        IteratedLogWreathGroup C)
      (H : Subgroup (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)),
      IsNormalLIPV (ratFuncDeriv C) hE_diff.restrictDerivation ∧
      (let _ : Algebra Fy E := (IntermediateField.inclusion hFyE).toRingHom.toAlgebra;
        Nonempty (Derivation.diffGal Fy hE_diff.restrictDerivation ≃*
          Multiplicative (C → C))) ∧
      H ≠ ⊤ ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalKrullTopology hE_diff.restrictDerivation) (H : Set _) ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalIPVTopology (ratFuncDeriv C) hE_diff.restrictDerivation) (H : Set _) ∧
      IsWreathZariskiClosed ((fun σ => eW (MulOpposite.op σ)) '' (H : Set _)) ∧
      diffFixedField H = ⊥ ∧
      ¬ IsGaloisClosedSubgroup hE_diff.restrictDerivation H := by
  let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  obtain ⟨y, z, -, -, hy, hz⟩ := exists_iteratedLogSystem_in_completePVClosure C
  have h_ext := isDiffExtension_completePVClosure (ratFuncDeriv C)
  have h_nnc := hasNoNewConstants_completePVClosure (ratFuncDeriv C)
  have hE_diff := isDifferentialIntermediateField_iteratedLogSubfield h_ext hy hz
  have hE_norm := isNormalLIPV_iteratedLogSubfield hy hz hE_diff
  let Fy := logSubfield C y
  have hFyE : Fy ≤ iteratedLogSubfield C y z := logSubfield_le_iteratedLogSubfield C y z
  let eW := diffGalIteratedLogEquiv h_ext h_nnc hy hz hE_diff
  let eFy := diffGalIteratedLogOverFyEquiv h_ext h_nnc hy hz hE_diff
  let H := shiftDiffGalSubgroup h_ext h_nnc hy hz hE_diff
  obtain ⟨hne, hkrull, hipv, hzar, hbot, hfix⟩ :=
    shiftDiffGalSubgroup_counterexample_to_topological_fundamental h_ext h_nnc hy hz hE_diff
  exact ⟨iteratedLogSubfield C y z, hE_diff, Fy, hFyE, eW, H, hE_norm, ⟨eFy⟩, hne, hkrull,
    hipv, hzar, hbot, isGaloisClosedSubgroup_iff.not.mpr hfix⟩

/-- Explicit specialization of the iterated logarithmic counterexample and proaffine coordinate
non-polynomiality over `ℂ`: `CompletePVClosure (ratFuncDeriv ℂ)` realizes the normal LIPV
counterexample, while right translation by `(Complex.exp, 0)` sends `X₀ ↦ (f, a) ↦ exp a`,
which does not lie in the polynomial coordinate ring `MvPolynomial (Option ℂ) ℂ`. -/
theorem completePVClosure_ratFunc_complex_example :
    let _ : IsAlgClosed (ratFuncDeriv ℂ).constantSubfield :=
      isAlgClosed_constantSubfield_ratFuncDeriv ℂ
    (∃ (E : IntermediateField (RatFunc ℂ) (CompletePVClosure (ratFuncDeriv ℂ)))
      (hE_diff : E.IsDifferentialIntermediateField (completePVClosureDeriv (ratFuncDeriv ℂ)))
      (eW : (Derivation.diffGal (RatFunc ℂ) hE_diff.restrictDerivation)ᵐᵒᵖ ≃*
        IteratedLogWreathGroup ℂ)
      (H : Subgroup (Derivation.diffGal (RatFunc ℂ) hE_diff.restrictDerivation)),
      IsNormalLIPV (ratFuncDeriv ℂ) hE_diff.restrictDerivation ∧
      H ≠ ⊤ ∧
      @IsClosed (Derivation.diffGal (RatFunc ℂ) hE_diff.restrictDerivation)
        (diffGalKrullTopology hE_diff.restrictDerivation) (H : Set _) ∧
      @IsClosed (Derivation.diffGal (RatFunc ℂ) hE_diff.restrictDerivation)
        (diffGalIPVTopology (ratFuncDeriv ℂ) hE_diff.restrictDerivation) (H : Set _) ∧
      IsWreathZariskiClosed ((fun σ => eW (MulOpposite.op σ)) '' (H : Set _)) ∧
      diffFixedField H = ⊥ ∧
      ¬ IsGaloisClosedSubgroup hE_diff.restrictDerivation H) ∧
    (∀ (f : ℂ → ℂ) (a : ℂ),
      evalWreathCoord (MvPolynomial.X (some (0 : ℂ) : Option ℂ))
          (mkWreath f a * mkWreath Complex.exp 0) -
        evalWreathCoord (MvPolynomial.X (some (0 : ℂ) : Option ℂ)) (mkWreath f a) =
        Complex.exp a) ∧
    (fun g : IteratedLogWreathGroup ℂ => Complex.exp (wreathShift g)) ∉
      Set.range (evalWreathCoord (C := ℂ)) := by
  let _ : IsAlgClosed (ratFuncDeriv ℂ).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv ℂ
  obtain ⟨E, hE_diff, _, _, eW, H, hnorm, -, hne, hkrull, hipv, hzar, hbot, hngc⟩ :=
    exists_normalLIPV_counterexample_to_topological_fundamental ℂ
  exact ⟨⟨E, hE_diff, eW, H, hnorm, hne, hkrull, hipv, hzar, hbot, hngc⟩,
    fun _ _ => evalWreathCoord_right_trans_exp, complex_exp_not_mem_range_evalWreathCoord⟩

/-- Explicit specialization over `AlgebraicClosure ℚ`: `CompletePVClosure (ratFuncDeriv
(AlgebraicClosure ℚ))` realizes the iterated logarithmic system `(y, {z_a})` in stages `1` and `2`
and furnishes the normal LIPV counterexample to the topological Galois correspondence. -/
theorem completePVClosure_ratFunc_algClosureRat_example :
    let C := AlgebraicClosure ℚ
    let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
      isAlgClosed_constantSubfield_ratFuncDeriv C
    (∃ (y : CompletePVClosure (ratFuncDeriv C)) (z : C → CompletePVClosure (ratFuncDeriv C)),
      y ∈ pvTowerSubfield (ratFuncDeriv C) 1 ∧
      (∀ a : C, z a ∈ pvTowerSubfield (ratFuncDeriv C) 2) ∧
      completePVClosureDeriv (ratFuncDeriv C) y =
        (algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹ ∧
      (∀ a : C, completePVClosureDeriv (ratFuncDeriv C) (z a) =
        ((y + algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) (RatFunc.C a)) *
          algebraMap (RatFunc C) (CompletePVClosure (ratFuncDeriv C)) RatFunc.X)⁻¹)) ∧
    (∃ (E : IntermediateField (RatFunc C) (CompletePVClosure (ratFuncDeriv C)))
      (hE_diff : E.IsDifferentialIntermediateField (completePVClosureDeriv (ratFuncDeriv C)))
      (eW : (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)ᵐᵒᵖ ≃*
        IteratedLogWreathGroup C)
      (H : Subgroup (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)),
      IsNormalLIPV (ratFuncDeriv C) hE_diff.restrictDerivation ∧
      H ≠ ⊤ ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalKrullTopology hE_diff.restrictDerivation) (H : Set _) ∧
      @IsClosed (Derivation.diffGal (RatFunc C) hE_diff.restrictDerivation)
        (diffGalIPVTopology (ratFuncDeriv C) hE_diff.restrictDerivation) (H : Set _) ∧
      IsWreathZariskiClosed ((fun σ => eW (MulOpposite.op σ)) '' (H : Set _)) ∧
      diffFixedField H = ⊥ ∧
      ¬ IsGaloisClosedSubgroup hE_diff.restrictDerivation H) := by
  let C := AlgebraicClosure ℚ
  let _ : IsAlgClosed (ratFuncDeriv C).constantSubfield :=
    isAlgClosed_constantSubfield_ratFuncDeriv C
  obtain ⟨E, hE_diff, _, _, eW, H, hnorm, -, hne, hkrull, hipv, hzar, hbot, hngc⟩ :=
    exists_normalLIPV_counterexample_to_topological_fundamental C
  exact ⟨exists_iteratedLogSystem_in_completePVClosure C,
    ⟨E, hE_diff, eW, H, hnorm, hne, hkrull, hipv, hzar, hbot, hngc⟩⟩

/-- When `C` is an algebraically closed field, the constant subfield of the zero derivation
`0 : Derivation ℤ C C` is algebraically closed. -/
theorem isAlgClosed_constantSubfield_zeroDeriv (C : Type u) [Field C] [IsAlgClosed C] :
    IsAlgClosed (0 : Derivation ℤ C C).constantSubfield := by
  let D₀ : Derivation ℤ C C := 0
  let e : C ≃+* D₀.constantSubfield :=
    RingEquiv.ofBijective
      ((RingHom.id C).codRestrict D₀.constantSubfield fun c =>
        Derivation.mem_constantSubfield_iff.mpr rfl)
      ⟨fun _ _ h => congrArg Subtype.val h, fun y => ⟨y.1, Subtype.ext rfl⟩⟩
  exact ⟨fun p => by
    simpa [Polynomial.map_map] using
      IsAlgClosed.splits_domain (f := e.toRingHom) (p.map e.symm.toRingHom)⟩

/-- Realization of the base case $F = C \subseteq C(t) \subseteq C_1 \subseteq C_\infty$: for any
algebraically closed characteristic-zero field `C` equipped with the zero derivation `D₀ = 0`,
`(RatFunc C, ratFuncDeriv C)` embeds as a differential `C`-subalgebra into stage `1`
(`pvTowerSubfield D₀ 1`) of `CompletePVClosure D₀`. -/
theorem exists_ratFunc_embed_pvTowerSubfield_one_of_zeroDeriv (C : Type u) [Field C] [CharZero C]
    [IsAlgClosed C] :
    let D₀ : Derivation ℤ C C := 0
    let _ : IsAlgClosed D₀.constantSubfield := isAlgClosed_constantSubfield_zeroDeriv C
    let h1 := isDifferentialIntermediateField_pvTowerSubfield D₀ 1
    ∃ φ : RatFunc C →ₐ[C] pvTowerSubfield D₀ 1,
      Derivation.IsDifferentialAlgHom (ratFuncDeriv C) h1.restrictDerivation φ := by
  let D₀ : Derivation ℤ C C := 0
  let _ : IsAlgClosed D₀.constantSubfield := isAlgClosed_constantSubfield_zeroDeriv C
  let h1 := isDifferentialIntermediateField_pvTowerSubfield D₀ 1
  let D := completePVClosureDeriv D₀
  obtain ⟨t, ht_mem, ht_deriv⟩ :=
    exists_prim_pvTowerSubfield_succ D₀ (i := 0) (β := 1)
      (pvTowerSubfield D₀ 0).one_mem one_ne_zero
  have ht_tr : Transcendental C t := by
    intro halg
    let p := minpoly C t
    have hp_ne : p ≠ 0 := minpoly.ne_zero halg.isIntegral
    have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos halg.isIntegral
    have hD_aeval := Derivation.apply_aeval_eq_polyMapCoeffs D₀ D
      (isDiffExtension_completePVClosure D₀) t p
    have hD0_poly : D₀.polyMapCoeffs p = 0 := by
      ext i
      rw [Derivation.coeff_polyMapCoeffs, Polynomial.coeff_zero]
      rfl
    rw [minpoly.aeval, map_zero, hD0_poly, map_zero, zero_add, ht_deriv, mul_one] at hD_aeval
    have hder_ne : Polynomial.derivative p ≠ 0 := by
      intro h0
      have hlead := congrArg (fun q : C[X] => q.coeff (p.natDegree - 1)) h0
      have hp_lc : p.coeff p.natDegree = 1 := (minpoly.monic halg.isIntegral).leadingCoeff
      have hdeg_cast : ((p.natDegree - 1 : ℕ) : C) + 1 = (p.natDegree : C) := by
        exact_mod_cast (by omega : p.natDegree - 1 + 1 = p.natDegree)
      rw [Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega,
        hp_lc, one_mul, hdeg_cast, Polynomial.coeff_zero] at hlead
      exact (Nat.cast_ne_zero.mpr hp_deg.ne') hlead
    have hdvd : p ∣ Polynomial.derivative p := minpoly.dvd C t hD_aeval.symm
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd hder_ne)
      (Polynomial.degree_derivative_lt hp_ne)
  let e : RatFunc C ≃ₐ[C] C⟮t⟯ := RatFunc.algEquivOfTranscendental t ht_tr
  have hle : C⟮t⟯ ≤ pvTowerSubfield D₀ 1 :=
    IntermediateField.adjoin_simple_le_iff.mpr ht_mem
  let φ : RatFunc C →ₐ[C] pvTowerSubfield D₀ 1 := (IntermediateField.inclusion hle).comp e.toAlgHom
  have hφ_X : (φ RatFunc.X : CompletePVClosure D₀) = t := by
    change ((e RatFunc.X : C⟮t⟯) : CompletePVClosure D₀) = t
    exact RatFunc.algEquivOfTranscendental_X t ht_tr
  have hφ_poly : ∀ p : C[X],
      φ (ratFuncDeriv C (algebraMap C[X] (RatFunc C) p)) =
        h1.restrictDerivation (φ (algebraMap C[X] (RatFunc C) p)) := by
    intro p
    induction p using Polynomial.induction_on with
    | C c =>
      rw [RatFunc.algebraMap_C, ratFuncDeriv_C, map_zero, ← RatFunc.algebraMap_eq_C, φ.commutes]
      apply Subtype.ext
      change (0 : CompletePVClosure D₀) = D (algebraMap C (CompletePVClosure D₀) c)
      rw [isDiffExtension_completePVClosure D₀ c]
      exact (map_zero (algebraMap C (CompletePVClosure D₀))).symm
    | add p q hp hq =>
      simp only [map_add] at hp hq ⊢
      rw [hp, hq]
    | monomial n c h =>
      have hx : φ (ratFuncDeriv C RatFunc.X) = h1.restrictDerivation (φ RatFunc.X) := by
        rw [ratFuncDeriv_X, map_one]
        apply Subtype.ext
        change (1 : CompletePVClosure D₀) = D (φ RatFunc.X : CompletePVClosure D₀)
        rw [hφ_X, ht_deriv]
      have hp_eq : (algebraMap C[X] (RatFunc C) (Polynomial.C c * Polynomial.X ^ (n + 1)) :
          RatFunc C) =
          algebraMap C[X] (RatFunc C) (Polynomial.C c * Polynomial.X ^ n) * RatFunc.X := by
        rw [pow_succ, ← mul_assoc, map_mul, RatFunc.algebraMap_X]
      rw [hp_eq, (ratFuncDeriv C).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul φ,
        map_mul φ, map_mul φ, h1.restrictDerivation.leibniz, smul_eq_mul, smul_eq_mul, h, hx]
  refine ⟨φ, fun f => ?_⟩
  let P : RatFunc C := algebraMap C[X] (RatFunc C) f.num
  let Q : RatFunc C := algebraMap C[X] (RatFunc C) f.denom
  have hQ_ne : Q ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hφQ_ne : φ Q ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hQ_ne
  have hfQ : f * Q = P := by
    conv_lhs => arg 1; rw [← f.num_div_denom]
    exact div_mul_cancel₀ _ hQ_ne
  have hD_lhs : φ (ratFuncDeriv C (f * Q)) =
      φ (ratFuncDeriv C f) * φ Q + φ f * φ (ratFuncDeriv C Q) := by
    rw [(ratFuncDeriv C).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hD_rhs : h1.restrictDerivation (φ (f * Q)) =
      h1.restrictDerivation (φ f) * φ Q + φ f * h1.restrictDerivation (φ Q) := by
    rw [map_mul, h1.restrictDerivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hdiff : (φ (ratFuncDeriv C f) - h1.restrictDerivation (φ f)) * φ Q = 0 := by
    have hP : φ (ratFuncDeriv C P) = h1.restrictDerivation (φ P) := hφ_poly f.num
    have hQ : φ (ratFuncDeriv C Q) = h1.restrictDerivation (φ Q) := hφ_poly f.denom
    rw [← hfQ] at hP
    rw [hD_lhs, hD_rhs, hQ] at hP
    linear_combination hP
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hφQ_ne)

end TopologicalCounterexampleAndSpecializations

end Papers.arxiv_2203_00705
