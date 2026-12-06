module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00234.InversesAndProducts
public import Papers.arxiv_2205_00234.InverseQuasigroups
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses and Source Discrepancy Counterexamples

Intended-domain non-vacuity witnesses and formal standard-Lean-axioms counterexamples for all
genuine source discrepancies in *Characteristic properties of $\sigma$-A-nuclei of a quasigroup*
(`arXiv:2205.00234`).

## Main declarations
- `zmod4_groupoid_witness`: non-quasigroup groupoid `(ZMod 4, *)` witness showing
  `groupoidIsotope` and `groupoidAutotopySubgroup` are non-trivial outside `Quasigroup`.
- `zmod5AddMul2`, `zmod5AddMul3`, `ZMod5TQuasigroup`, `zmod5Quasigroup`, `zmod5Mul2RPerm`:
  canonical non-associative, non-commutative, identity-free T-quasigroup `x * y = 2x + 3y` on
  `ZMod 5` (`PaperLib.Algebra.TQuasigroup.Basic`), which is WIP with respect to the
  non-involutive permutation `x ↦ 2x` and has nonempty $\sigma$-A-nuclei across all `(σ, u)`.
- `fin3AddQuasigroup_sigmaANucleus_nonempty`: non-vacuity across all `(σ, u)` on `(Fin 3, +)`.
- `fin3NegAddQuasigroup`, `fin3NegAddQuasigroup_not_assoc`, `fin3NegAddQuasigroup_no_left_id`,
  `fin3NegAddQuasigroup_inverse_properties`: non-associative, identity-free `(Fin 3, -x - y)`
  witness jointly inhabiting Section 4 inverse properties (`IsWIP`, `IsCI`, `IsRSTInverse`,
  `IsMInverse`, `IsLambdaInverse`, `IsLIP`, `IsRhoInverse`, `IsRIP`, `IsIP`, `IsWCIP`,
  `IsMuInverse`).
- `fin4AsymQuasigroup`, `swap12RPerm`, `fin4AsymQuasigroup_sigmaANucleus_perm12_left_eq_empty`,
  `fin4AsymQuasigroup_sigmaANucleus_perm13_right_eq_empty`, `fin4AsymQuasigroup_perm23_left_mem`,
  `fin4AsymQuasigroup_parastrophe_perm12_perm13_right_comp_nonempty`: order-4 asymmetric
  quasigroup separating empty and nonempty $\sigma$-A-nuclei under parastrophy.
- `erratum_lines_92_93_parastrophe_swap`, `erratum_line_142_eq1_left_vs_right`,
  `erratum_line_162_isostrophe_eq2_false`, `erratum_line_198_inv_third_coord_typo`,
  `erratum_line_281_trivial_comp_when_empty`, `erratum_line_285_remark1_inv_formula`,
  `erratum_lines_589_591_table4`, `erratum_theorem4_forward_false`,
  `erratum_corollary_not_subgroup_and_cross_u`, `erratum_line_1072_wip_not_j1j_inverse`:
  formal counterexamples for all genuine source discrepancies.

## Source correspondence
`main.tex` (`arXiv:2205.00234`):
- Definition 2 (lines 139–149): `zmod4_groupoid_witness`.
- Lines 92–93: `erratum_lines_92_93_parastrophe_swap`.
- Equation (1), line 142: `erratum_line_142_eq1_left_vs_right`.
- Equation (2), line 162: `erratum_line_162_isostrophe_eq2_false`.
- Line 198: `erratum_line_198_inv_third_coord_typo`.
- Line 281: `erratum_line_281_trivial_comp_when_empty`.
- Remark 1 (line 285): `erratum_line_285_remark1_inv_formula`.
- Table 4 (lines 589, 591): `erratum_lines_589_591_table4`.
- Theorem 4 (lines 669, 680, 690): `erratum_theorem4_forward_false`.
- Corollary (lines 799–801): `erratum_corollary_not_subgroup_and_cross_u`.
- Line 1072: `erratum_line_1072_wip_not_j1j_inverse`.
-/

public section

namespace Papers.arxiv_2205_00234

open scoped Pointwise

section Helpers

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private theorem mem_aus_triple3_iff {Q : Type*} (q : Quasigroup Q) (σ : Perm3)
    (α β γ : RPerm Q) (i₀ i₁ i₂ : Fin 3) (h0 : σ⁻¹.unop 0 = i₀)
    (h1 : σ⁻¹.unop 1 = i₁) (h2 : σ⁻¹.unop 2 = i₂) :
    (⟨σ, triple3 α β γ⟩ : Isostrophism Q) ∈ autostrophySubgroup q ↔
      ∀ a b : Q, qmul q (α.unop (![a, b, qmul q a b] i₀))
        (β.unop (![a, b, qmul q a b] i₁)) = γ.unop (![a, b, qmul q a b] i₂) := by
  rw [mem_autostrophySubgroup_iff]
  simp only [mulRel_iff, triple3_0, triple3_1, triple3_2, h0, h1, h2]
  refine ⟨fun h a b ↦ h ![a, b, qmul q a b] rfl, fun h x hx ↦ ?_⟩
  have hvec : ![x 0, x 1, qmul q (x 0) (x 1)] = x := funext fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl <;> first | rfl | exact hx
  simpa only [hvec] using h (x 0) (x 1)

end Helpers

/-! ### Canonical `TQuasigroup` on `ZMod 5` (`x * y = 2x + 3y`) -/

section ZMod5Witness

/-- Additive automorphism `x ↦ 2 * x` on `ZMod 5`, with inverse `x ↦ 3 * x`. -/
def zmod5AddMul2 : ZMod 5 ≃+ ZMod 5 where
  toFun x := 2 * x
  invFun x := 3 * x
  left_inv x := by dsimp only; rw [← mul_assoc, show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, show (2 * 3 : ZMod 5) = 1 by decide, one_mul]
  map_add' := mul_add 2

/-- Additive automorphism `x ↦ 3 * x` on `ZMod 5`, with inverse `x ↦ 2 * x`. -/
def zmod5AddMul3 : ZMod 5 ≃+ ZMod 5 where
  toFun x := 3 * x
  invFun x := 2 * x
  left_inv x := by dsimp only; rw [← mul_assoc, show (2 * 3 : ZMod 5) = 1 by decide, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, show (3 * 2 : ZMod 5) = 1 by decide, one_mul]
  map_add' := mul_add 3

@[simp] theorem zmod5AddMul2_apply (x : ZMod 5) : zmod5AddMul2 x = 2 * x := (rfl)
@[simp] theorem zmod5AddMul2_symm_apply (x : ZMod 5) : zmod5AddMul2.symm x = 3 * x := (rfl)
@[simp] theorem zmod5AddMul3_apply (x : ZMod 5) : zmod5AddMul3 x = 3 * x := (rfl)
@[simp] theorem zmod5AddMul3_symm_apply (x : ZMod 5) : zmod5AddMul3.symm x = 2 * x := (rfl)

/-- Canonical T-quasigroup carrier on `ZMod 5` with `x * y = 2x + 3y`. -/
abbrev ZMod5TQuasigroup : Type := TQuasigroup zmod5AddMul2 zmod5AddMul3 0

/-- The `Quasigroup` instance on `ZMod5TQuasigroup`. -/
@[instance_reducible]
def zmod5Quasigroup : Quasigroup ZMod5TQuasigroup := inferInstance

theorem qmul_zmod5Quasigroup (x y : ZMod5TQuasigroup) :
    qmul zmod5Quasigroup x y = TQuasigroup.of (2 * x.val + 3 * y.val) := by
  rw [qmul_def]
  apply TQuasigroup.ext
  change (x * y).val = 2 * x.val + 3 * y.val
  rw [TQuasigroup.val_mul, zmod5AddMul2_apply, zmod5AddMul3_apply, add_zero]

private def zmod5ScaleRPerm (k inv : ZMod 5) (h1 : inv * k = 1) (h2 : k * inv = 1) :
    RPerm ZMod5TQuasigroup :=
  MulOpposite.op
    { toFun := fun x ↦ TQuasigroup.of (k * x.val)
      invFun := fun x ↦ TQuasigroup.of (inv * x.val)
      left_inv := fun x ↦ TQuasigroup.ext <| by
        change inv * (k * x.val) = x.val
        rw [← mul_assoc, h1, one_mul]
      right_inv := fun x ↦ TQuasigroup.ext <| by
        change k * (inv * x.val) = x.val
        rw [← mul_assoc, h2, one_mul] }

/-- The non-involutive permutation `x ↦ 2x` on `ZMod5TQuasigroup`. -/
def zmod5Mul2RPerm : RPerm ZMod5TQuasigroup :=
  zmod5ScaleRPerm 2 3 (by decide) (by decide)

@[simp] theorem zmod5Mul2RPerm_apply (x : ZMod5TQuasigroup) :
    zmod5Mul2RPerm.unop x = TQuasigroup.of (2 * x.val) := (rfl)

@[simp] theorem zmod5Mul2RPerm_symm_apply (x : ZMod5TQuasigroup) :
    zmod5Mul2RPerm.unop.symm x = TQuasigroup.of (3 * x.val) := (rfl)

theorem zmod5Mul2RPerm_inv_apply (x : ZMod5TQuasigroup) :
    zmod5Mul2RPerm⁻¹.unop x = TQuasigroup.of (3 * x.val) := (rfl)

/-- The permutation `x ↦ 3x` on `ZMod5TQuasigroup`, inverse to `zmod5Mul2RPerm`. -/
def zmod5Mul3RPerm : RPerm ZMod5TQuasigroup :=
  zmod5ScaleRPerm 3 2 (by decide) (by decide)

private def zmod5Mul4RPerm : RPerm ZMod5TQuasigroup :=
  zmod5ScaleRPerm 4 4 (by decide) (by decide)

theorem zmod5Quasigroup_nontrivial : Nontrivial ZMod5TQuasigroup :=
  ⟨⟨TQuasigroup.of 0, TQuasigroup.of 1, fun h ↦ by
    have hv := congrArg TQuasigroup.val h
    revert hv
    decide⟩⟩

theorem zmod5Quasigroup_not_assoc :
    ∃ x y z : ZMod5TQuasigroup,
      qmul zmod5Quasigroup (qmul zmod5Quasigroup x y) z ≠
        qmul zmod5Quasigroup x (qmul zmod5Quasigroup y z) := by
  refine ⟨TQuasigroup.of 1, TQuasigroup.of 0, TQuasigroup.of 0, fun h ↦ ?_⟩
  have hv := congrArg TQuasigroup.val h
  simp only [qmul_zmod5Quasigroup, TQuasigroup.val_of] at hv
  revert hv
  decide

theorem zmod5Quasigroup_not_comm :
    ∃ x y : ZMod5TQuasigroup, qmul zmod5Quasigroup x y ≠ qmul zmod5Quasigroup y x := by
  refine ⟨TQuasigroup.of 1, TQuasigroup.of 0, fun h ↦ ?_⟩
  have hv := congrArg TQuasigroup.val h
  simp only [qmul_zmod5Quasigroup, TQuasigroup.val_of] at hv
  revert hv
  decide

theorem zmod5Quasigroup_no_left_id :
    ¬ ∃ e : ZMod5TQuasigroup, ∀ x : ZMod5TQuasigroup, qmul zmod5Quasigroup e x = x := by
  rintro ⟨e, he⟩
  have h0 := congrArg TQuasigroup.val (he (TQuasigroup.of 0))
  have h1 := congrArg TQuasigroup.val (he (TQuasigroup.of 1))
  simp only [qmul_zmod5Quasigroup, TQuasigroup.val_of] at h0 h1
  generalize e.val = v at h0 h1
  fin_cases v <;> revert h0 h1 <;> decide

theorem zmod5Quasigroup_no_right_id :
    ¬ ∃ e : ZMod5TQuasigroup, ∀ x : ZMod5TQuasigroup, qmul zmod5Quasigroup x e = x := by
  rintro ⟨e, he⟩
  have h0 := congrArg TQuasigroup.val (he (TQuasigroup.of 0))
  have h1 := congrArg TQuasigroup.val (he (TQuasigroup.of 1))
  simp only [qmul_zmod5Quasigroup, TQuasigroup.val_of] at h0 h1
  generalize e.val = v at h0 h1
  fin_cases v <;> revert h0 h1 <;> decide

theorem zmod5Quasigroup_isWIP :
    IsWIP zmod5Quasigroup zmod5Mul2RPerm ∧ zmod5Mul2RPerm ^ 2 ≠ 1 := by
  refine ⟨(isWIP_iff zmod5Quasigroup zmod5Mul2RPerm).mpr fun x y ↦ ?_, fun hsq ↦ ?_⟩
  · rw [qmul_zmod5Quasigroup]
    apply TQuasigroup.ext
    simp only [qmul_zmod5Quasigroup, zmod5Mul2RPerm_apply, TQuasigroup.val_of]
    generalize x.val = a
    generalize y.val = b
    fin_cases a <;> fin_cases b <;> decide
  · have h1 := congrArg (fun f : RPerm ZMod5TQuasigroup ↦ (f.unop (TQuasigroup.of 1)).val) hsq
    simp only [sq, rperm_mul_unop_apply, zmod5Mul2RPerm_apply, rperm_one_unop_apply,
      TQuasigroup.val_of] at h1
    revert h1
    decide

private theorem zmod5_mem_sigmaANucleus (σ : Perm3) (u : NucleusKind)
    (α β γ : RPerm ZMod5TQuasigroup) (c₀ c₁ c₂ : ZMod 5) (i₀ i₁ i₂ : Fin 3)
    (ha : ∀ x : ZMod5TQuasigroup, (α.unop x).val = c₀ * x.val)
    (hb : ∀ x : ZMod5TQuasigroup, (β.unop x).val = c₁ * x.val)
    (hc : ∀ x : ZMod5TQuasigroup, (γ.unop x).val = c₂ * x.val)
    (h0 : σ⁻¹.unop 0 = i₀ := by simp) (h1 : σ⁻¹.unop 1 = i₁ := by simp)
    (h2 : σ⁻¹.unop 2 = i₂ := by simp) (hfix : triple3 α β γ u.fixedIdx = 1 := by simp)
    (hlin : ∀ a b : ZMod 5,
      2 * (c₀ * ![a, b, 2 * a + 3 * b] i₀) + 3 * (c₁ * ![a, b, 2 * a + 3 * b] i₁) =
        c₂ * ![a, b, 2 * a + 3 * b] i₂ := by
      intro a b; fin_cases a <;> fin_cases b <;> decide) :
    (⟨σ, triple3 α β γ⟩ : Isostrophism ZMod5TQuasigroup) ∈
      sigmaANucleus zmod5Quasigroup σ u := by
  rw [mem_sigmaANucleus_iff, mem_aus_triple3_iff zmod5Quasigroup σ α β γ i₀ i₁ i₂ h0 h1 h2]
  refine ⟨fun x y ↦ ?_, rfl, hfix⟩
  rw [qmul_zmod5Quasigroup]
  apply TQuasigroup.ext
  simp only [TQuasigroup.val_of, ha, hb, hc]
  have hvec : ∀ k : Fin 3, (![x, y, qmul zmod5Quasigroup x y] k).val =
      ![x.val, y.val, 2 * x.val + 3 * y.val] k := fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl
    · rfl
    · rfl
    · change (qmul zmod5Quasigroup x y).val = 2 * x.val + 3 * y.val
      rw [qmul_zmod5Quasigroup, TQuasigroup.val_of]
  rw [hvec i₀, hvec i₁, hvec i₂]
  exact hlin x.val y.val

private theorem zmod5_perm123_left_mem :
    (⟨perm123, triple3 zmod5Mul3RPerm 1 zmod5Mul3RPerm⟩ : Isostrophism ZMod5TQuasigroup) ∈
      sigmaANucleus zmod5Quasigroup perm123 .left :=
  zmod5_mem_sigmaANucleus perm123 .left zmod5Mul3RPerm 1 zmod5Mul3RPerm 3 1 3 2 0 1
    (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ rfl)

theorem zmod5Quasigroup_sigmaANucleus_nonempty (σ : Perm3) (u : NucleusKind) :
    (sigmaANucleus zmod5Quasigroup σ u).Nonempty := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, (mem_sigmaANucleus_iff _ _ _ _).mpr ⟨(autostrophySubgroup _).one_mem, rfl, rfl⟩⟩
  all_goals cases u
  · exact ⟨_, zmod5_mem_sigmaANucleus perm12 .left 1 1 zmod5Mul4RPerm 1 1 4 1 0 2
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm12 .right 1 1 zmod5Mul4RPerm 1 1 4 1 0 2
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm12 .mid zmod5Mul4RPerm zmod5Mul4RPerm 1 4 4 1 1 0 2
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm13 .left zmod5Mul2RPerm 1 zmod5Mul3RPerm 2 1 3 2 1 0
      (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm13 .right 1 zmod5Mul3RPerm zmod5Mul4RPerm 1 3 4 2 1 0
      (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm13 .mid zmod5Mul4RPerm zmod5Mul2RPerm 1 4 2 1 2 1 0
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm23 .left zmod5Mul2RPerm 1 zmod5Mul4RPerm 2 1 4 0 2 1
      (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm23 .right 1 zmod5Mul3RPerm zmod5Mul2RPerm 1 3 2 0 2 1
      (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm23 .mid zmod5Mul3RPerm zmod5Mul4RPerm 1 3 4 1 0 2 1
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_perm123_left_mem⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm123 .right 1 zmod5Mul2RPerm 1 1 2 1 2 0 1
      (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm123 .mid 1 zmod5Mul2RPerm 1 1 2 1 2 0 1
      (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm132 .left zmod5Mul3RPerm 1 1 3 1 1 1 2 0
      (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm132 .right 1 zmod5Mul2RPerm zmod5Mul2RPerm 1 2 2 1 2 0
      (fun _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · exact ⟨_, zmod5_mem_sigmaANucleus perm132 .mid zmod5Mul3RPerm 1 1 3 1 1 1 2 0
      (fun _ ↦ rfl) (fun _ ↦ by simp) (fun _ ↦ by simp)⟩

end ZMod5Witness

/-! ### Non-Vacuity on `fin3AddQuasigroup` -/

section Fin3Witness

private def fin3NegRPerm : RPerm (Fin 3) :=
  MulOpposite.op ⟨fun x ↦ -x, fun x ↦ -x, fun x ↦ neg_neg x, fun x ↦ neg_neg x⟩

private theorem fin3NegRPerm_mul (x : Fin 3) : fin3NegRPerm.unop x = 2 * x := by
  fin_cases x <;> decide

private theorem fin3Add_mem_sigmaANucleus (σ : Perm3) (u : NucleusKind)
    (α β γ : RPerm (Fin 3)) (c₀ c₁ c₂ : Fin 3) (i₀ i₁ i₂ : Fin 3)
    (ha : ∀ x : Fin 3, α.unop x = c₀ * x) (hb : ∀ x : Fin 3, β.unop x = c₁ * x)
    (hc : ∀ x : Fin 3, γ.unop x = c₂ * x)
    (h0 : σ⁻¹.unop 0 = i₀ := by simp) (h1 : σ⁻¹.unop 1 = i₁ := by simp)
    (h2 : σ⁻¹.unop 2 = i₂ := by simp) (hfix : triple3 α β γ u.fixedIdx = 1 := by simp)
    (hlin : ∀ a b : Fin 3,
      c₀ * ![a, b, a + b] i₀ + c₁ * ![a, b, a + b] i₁ = c₂ * ![a, b, a + b] i₂ := by
      intro a b; fin_cases a <;> fin_cases b <;> decide) :
    (⟨σ, triple3 α β γ⟩ : Isostrophism (Fin 3)) ∈
      sigmaANucleus fin3AddQuasigroup σ u := by
  rw [mem_sigmaANucleus_iff, mem_aus_triple3_iff fin3AddQuasigroup σ α β γ i₀ i₁ i₂ h0 h1 h2]
  refine ⟨fun a b ↦ ?_, rfl, hfix⟩
  simp only [qmul_fin3AddQuasigroup, ha, hb, hc]
  exact hlin a b

private theorem fin3_perm13_left_mem :
    (⟨perm13, triple3 fin3NegRPerm 1 fin3NegRPerm⟩ : Isostrophism (Fin 3)) ∈
      sigmaANucleus fin3AddQuasigroup perm13 .left :=
  fin3Add_mem_sigmaANucleus perm13 .left fin3NegRPerm 1 fin3NegRPerm 2 1 2 2 1 0
    fin3NegRPerm_mul (fun _ ↦ by simp) fin3NegRPerm_mul

theorem fin3AddQuasigroup_sigmaANucleus_nonempty (σ : Perm3) (u : NucleusKind) :
    (sigmaANucleus fin3AddQuasigroup σ u).Nonempty := by
  rcases perm3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, (mem_sigmaANucleus_iff _ _ _ _).mpr ⟨(autostrophySubgroup _).one_mem, rfl, rfl⟩⟩
  all_goals cases u
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm12 .left 1 1 1 1 1 1 1 0 2
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm12 .right 1 1 1 1 1 1 1 0 2
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm12 .mid 1 1 1 1 1 1 1 0 2
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3_perm13_left_mem⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm13 .right 1 fin3NegRPerm 1 1 2 1 2 1 0
      (fun _ ↦ by simp) fin3NegRPerm_mul (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm13 .mid 1 fin3NegRPerm 1 1 2 1 2 1 0
      (fun _ ↦ by simp) fin3NegRPerm_mul (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm23 .left fin3NegRPerm 1 1 2 1 1 0 2 1
      fin3NegRPerm_mul (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm23 .right 1 fin3NegRPerm fin3NegRPerm 1 2 2 0 2 1
      (fun _ ↦ by simp) fin3NegRPerm_mul fin3NegRPerm_mul⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm23 .mid fin3NegRPerm 1 1 2 1 1 0 2 1
      fin3NegRPerm_mul (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm123 .left fin3NegRPerm 1 fin3NegRPerm 2 1 2 2 0 1
      fin3NegRPerm_mul (fun _ ↦ by simp) fin3NegRPerm_mul⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm123 .right 1 fin3NegRPerm 1 1 2 1 2 0 1
      (fun _ ↦ by simp) fin3NegRPerm_mul (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm123 .mid 1 fin3NegRPerm 1 1 2 1 2 0 1
      (fun _ ↦ by simp) fin3NegRPerm_mul (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm132 .left fin3NegRPerm 1 1 2 1 1 1 2 0
      fin3NegRPerm_mul (fun _ ↦ by simp) (fun _ ↦ by simp)⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm132 .right 1 fin3NegRPerm fin3NegRPerm 1 2 2 1 2 0
      (fun _ ↦ by simp) fin3NegRPerm_mul fin3NegRPerm_mul⟩
  · exact ⟨_, fin3Add_mem_sigmaANucleus perm132 .mid fin3NegRPerm 1 1 2 1 1 1 2 0
      fin3NegRPerm_mul (fun _ ↦ by simp) (fun _ ↦ by simp)⟩

end Fin3Witness

/-! ### Section 4 Inverse-Property Witness `(Fin 3, x * y = -x - y)` -/

section Fin3NegWitness

/-- Totally symmetric non-associative quasigroup `(Fin 3, x * y = -x - y)` jointly inhabiting all
Section 4 inverse properties. -/
@[instance_reducible]
def fin3NegAddQuasigroup : Quasigroup (Fin 3) where
  mul a b := -a - b
  ldiv a c := -a - c
  rdiv c b := -c - b
  mul_ldiv_cancel a c := by fin_cases a <;> fin_cases c <;> decide
  ldiv_mul_cancel a b := by fin_cases a <;> fin_cases b <;> decide
  rdiv_mul_cancel c b := by fin_cases c <;> fin_cases b <;> decide
  mul_rdiv_cancel a b := by fin_cases a <;> fin_cases b <;> decide

theorem qmul_fin3NegAddQuasigroup (a b : Fin 3) :
    qmul fin3NegAddQuasigroup a b = -a - b := by
  rw [qmul_def]
  rfl

theorem fin3NegAddQuasigroup_not_assoc :
    ∃ x y z : Fin 3,
      qmul fin3NegAddQuasigroup (qmul fin3NegAddQuasigroup x y) z ≠
        qmul fin3NegAddQuasigroup x (qmul fin3NegAddQuasigroup y z) := by
  refine ⟨0, 0, 1, ?_⟩
  simp only [qmul_fin3NegAddQuasigroup]
  decide

theorem fin3NegAddQuasigroup_no_left_id :
    ¬ ∃ e : Fin 3, ∀ x : Fin 3, qmul fin3NegAddQuasigroup e x = x := by
  rintro ⟨e, he⟩
  have h0 := he 0
  have h1 := he 1
  simp only [qmul_fin3NegAddQuasigroup] at h0 h1
  fin_cases e <;> revert h0 h1 <;> decide

theorem fin3NegAddQuasigroup_inverse_properties :
    IsWIP fin3NegAddQuasigroup 1 ∧
      IsCI fin3NegAddQuasigroup 1 ∧
      IsRSTInverse fin3NegAddQuasigroup 1 1 1 1 ∧
      IsMInverse fin3NegAddQuasigroup 1 1 ∧
      IsLambdaInverse fin3NegAddQuasigroup 1 1 1 ∧
      IsLIP fin3NegAddQuasigroup 1 ∧
      IsRhoInverse fin3NegAddQuasigroup 1 1 1 ∧
      IsRIP fin3NegAddQuasigroup 1 ∧
      IsIP fin3NegAddQuasigroup 1 1 ∧
      IsWCIP fin3NegAddQuasigroup 1 ∧
      IsMuInverse fin3NegAddQuasigroup 1 1 1 := by
  have hneg : ∀ x y : Fin 3, -(-x - y) - x = y := fun x y ↦ by
    fin_cases x <;> fin_cases y <;> decide
  have hwip : IsWIP fin3NegAddQuasigroup 1 := (isWIP_iff _ 1).mpr fun x y ↦ by
    simp only [rperm_one_unop_apply, qmul_fin3NegAddQuasigroup]
    fin_cases x <;> fin_cases y <;> decide
  have hci : IsCI fin3NegAddQuasigroup 1 := (isCI_iff _ 1).mpr fun x y ↦ by
    simpa only [rperm_one_unop_apply, qmul_fin3NegAddQuasigroup] using hneg x y
  have hrst : IsRSTInverse fin3NegAddQuasigroup 1 1 1 1 :=
    (isRSTInverse_iff _ 1 1 1 1).mpr fun x y ↦ by
      simpa only [zpow_one, rperm_one_unop_apply, qmul_fin3NegAddQuasigroup] using hneg x y
  have hm : IsMInverse fin3NegAddQuasigroup 1 1 := (isMInverse_iff _ 1 1).mpr fun x y ↦ by
    simpa only [one_zpow, rperm_one_unop_apply, qmul_fin3NegAddQuasigroup] using hneg x y
  have hlip : IsLIP fin3NegAddQuasigroup 1 := (isLIP_iff _ 1).mpr fun x y ↦ by
    simp only [rperm_one_unop_apply, qmul_fin3NegAddQuasigroup]
    fin_cases x <;> fin_cases y <;> decide
  have hrip : IsRIP fin3NegAddQuasigroup 1 := (isRIP_iff _ 1).mpr fun x y ↦ by
    simp only [rperm_one_unop_apply, qmul_fin3NegAddQuasigroup]
    fin_cases x <;> fin_cases y <;> decide
  have hmu : IsMuInverse fin3NegAddQuasigroup 1 1 1 :=
    (isMuInverse_iff _ 1 1 1).mpr fun x y ↦ by
      simp only [rperm_one_unop_apply, qmul_fin3NegAddQuasigroup]
      fin_cases x <;> fin_cases y <;> decide
  exact ⟨hwip, hci, hrst, hm, (isLIP_iff_lambdaInverse _ 1).mp hlip, hlip,
    (isRIP_iff_rhoInverse _ 1).mp hrip, hrip, (isIP_iff _ 1 1).mpr ⟨hlip, hrip⟩,
    (isWCIP_iff_rhoInverse _ 1).mpr ((isRIP_iff_rhoInverse _ 1).mp hrip), hmu⟩

end Fin3NegWitness

/-! ### Order-4 Asymmetric Quasigroup `fin4AsymQuasigroup` -/

section Fin4Witness

private def fin4AsymMul (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![3, 0, 1, 2], ![1, 2, 3, 0], ![2, 3, 0, 1]] a b

private def fin4AsymLDiv (a c : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 3, 0, 1]] a c

private def fin4AsymRDiv (c b : Fin 4) : Fin 4 :=
  ![![0, 1, 3, 2], ![2, 0, 1, 3], ![3, 2, 0, 1], ![1, 3, 2, 0]] c b

/-- Order-4 quasigroup with Latin square `[[0,1,2,3],[3,0,1,2],[1,2,3,0],[2,3,0,1]]`. -/
@[instance_reducible]
def fin4AsymQuasigroup : Quasigroup (Fin 4) where
  mul := fin4AsymMul
  ldiv := fin4AsymLDiv
  rdiv := fin4AsymRDiv
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

theorem qmul_fin4AsymQuasigroup (a b : Fin 4) :
    qmul fin4AsymQuasigroup a b =
      ![![0, 1, 2, 3], ![3, 0, 1, 2], ![1, 2, 3, 0], ![2, 3, 0, 1]] a b := by
  rw [qmul_def]
  rfl

/-- The transposition swapping `1` and `2` in `RPerm (Fin 4)`. -/
def swap12RPerm : RPerm (Fin 4) :=
  MulOpposite.op (Equiv.swap 1 2)

@[simp] theorem swap12RPerm_apply (x : Fin 4) :
    swap12RPerm.unop x = Equiv.swap (1 : Fin 4) 2 x := (rfl)

@[simp] theorem swap12RPerm_inv : swap12RPerm⁻¹ = swap12RPerm := by
  apply MulOpposite.unop_injective
  ext x
  fin_cases x <;> decide

theorem fin4AsymQuasigroup_sigmaANucleus_perm12_left_eq_empty :
    sigmaANucleus fin4AsymQuasigroup perm12 .left = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro θ hθ
  obtain ⟨hθ_aus, hθ_perm, hθ_fix⟩ := (mem_sigmaANucleus_iff _ _ _ _).mp hθ
  rw [mem_autostrophySubgroup_iff] at hθ_aus
  rw [NucleusKind.fixedIdx_left] at hθ_fix
  have step (a b : Fin 4) :
      qmul fin4AsymQuasigroup ((θ.triple 0).unop b) a =
        (θ.triple 2).unop (qmul fin4AsymQuasigroup a b) := by
    have hrel := hθ_aus ![a, b, qmul fin4AsymQuasigroup a b] ((mulRel_iff _ _).mpr rfl)
    rw [mulRel_iff] at hrel
    simpa only [hθ_perm, perm12_inv, perm12_unop_0, perm12_unop_1, perm12_unop_2, hθ_fix,
      rperm_one_unop_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hrel
  have h00 := step 0 0
  have h11 := step 1 1
  have h20 := step 2 0
  have h01 := step 0 1
  have hq00 : qmul fin4AsymQuasigroup 0 0 = qmul fin4AsymQuasigroup 1 1 := by
    rw [qmul_fin4AsymQuasigroup, qmul_fin4AsymQuasigroup]; decide
  have hq20 : qmul fin4AsymQuasigroup 2 0 = qmul fin4AsymQuasigroup 0 1 := by
    rw [qmul_fin4AsymQuasigroup, qmul_fin4AsymQuasigroup]; decide
  have eq1 : qmul fin4AsymQuasigroup ((θ.triple 0).unop 0) 0 =
      qmul fin4AsymQuasigroup ((θ.triple 0).unop 1) 1 := by rw [h00, h11, hq00]
  have eq2 : qmul fin4AsymQuasigroup ((θ.triple 0).unop 0) 2 =
      qmul fin4AsymQuasigroup ((θ.triple 0).unop 1) 0 := by rw [h20, h01, hq20]
  rw [qmul_fin4AsymQuasigroup, qmul_fin4AsymQuasigroup] at eq1 eq2
  generalize (θ.triple 0).unop 0 = c at eq1 eq2
  generalize (θ.triple 0).unop 1 = d at eq1 eq2
  fin_cases c <;> fin_cases d <;> revert eq1 eq2 <;> decide

theorem fin4AsymQuasigroup_sigmaANucleus_perm13_right_eq_empty :
    sigmaANucleus fin4AsymQuasigroup perm13 .right = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro θ hθ
  obtain ⟨hθ_aus, hθ_perm, hθ_fix⟩ := (mem_sigmaANucleus_iff _ _ _ _).mp hθ
  rw [mem_autostrophySubgroup_iff] at hθ_aus
  rw [NucleusKind.fixedIdx_right] at hθ_fix
  have step (a b : Fin 4) :
      qmul fin4AsymQuasigroup (qmul fin4AsymQuasigroup a b) ((θ.triple 1).unop b) =
        (θ.triple 2).unop a := by
    have hrel := hθ_aus ![a, b, qmul fin4AsymQuasigroup a b] ((mulRel_iff _ _).mpr rfl)
    rw [mulRel_iff] at hrel
    simpa only [hθ_perm, perm13_inv, perm13_unop_0, perm13_unop_1, perm13_unop_2, hθ_fix,
      rperm_one_unop_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hrel
  have eq0 : qmul fin4AsymQuasigroup (qmul fin4AsymQuasigroup 0 0) ((θ.triple 1).unop 0) =
      qmul fin4AsymQuasigroup (qmul fin4AsymQuasigroup 0 1) ((θ.triple 1).unop 1) := by
    rw [step 0 0, step 0 1]
  have eq1 : qmul fin4AsymQuasigroup (qmul fin4AsymQuasigroup 1 0) ((θ.triple 1).unop 0) =
      qmul fin4AsymQuasigroup (qmul fin4AsymQuasigroup 1 1) ((θ.triple 1).unop 1) := by
    rw [step 1 0, step 1 1]
  simp only [qmul_fin4AsymQuasigroup] at eq0 eq1
  generalize (θ.triple 1).unop 0 = x at eq0 eq1
  generalize (θ.triple 1).unop 1 = y at eq0 eq1
  fin_cases x <;> fin_cases y <;> revert eq0 eq1 <;> decide

theorem fin4AsymQuasigroup_perm23_left_mem :
    (⟨perm23, triple3 swap12RPerm 1 1⟩ : Isostrophism (Fin 4)) ∈
      sigmaANucleus fin4AsymQuasigroup perm23 .left := by
  rw [mem_sigmaANucleus_iff, mem_aus_triple3_iff fin4AsymQuasigroup perm23 swap12RPerm 1 1 0 2 1
    (by simp) (by simp) (by simp)]
  refine ⟨fun a b ↦ ?_, rfl, by simp⟩
  simp only [qmul_fin4AsymQuasigroup, swap12RPerm_apply, rperm_one_unop_apply]
  fin_cases a <;> fin_cases b <;> decide

theorem fin4AsymQuasigroup_parastrophe_perm12_perm13_right_comp_nonempty :
    (sigmaANucleusComp (parastrophe fin4AsymQuasigroup perm12) perm13 .right 1).Nonempty := by
  rw [sigmaANucleusComp_parastrophe]
  have hconj : perm12 * perm13 * perm12⁻¹ = perm23 := by
    apply perm3_ext <;> simp
  rw [hconj]
  simp only [perm12_inv, NucleusKind.fixedIdx_right, perm12_unop_0, perm12_unop_1,
    NucleusKind.ofFixedIdx_1]
  exact ⟨swap12RPerm, (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr
    ⟨_, fin4AsymQuasigroup_perm23_left_mem, triple3_0 _ _ _⟩⟩

end Fin4Witness

/-! ### Non-Quasigroup Groupoid Witness for Definition 2 (`[Mul Q]`) -/

section GroupoidWitness

/-- The negation permutation `x ↦ -x` on `ZMod 4`. -/
def zmod4NegRPerm : RPerm (ZMod 4) :=
  MulOpposite.op (Equiv.neg (ZMod 4))

private theorem zmod4NegRPerm_apply (x : ZMod 4) : zmod4NegRPerm.unop x = -x := (rfl)

/-- Non-quasigroup groupoid `(ZMod 4, *)` witness for Definition 2 (`[Mul Q]`): `(ZMod 4, *)`
does not have bijective left translations, yet admits a non-trivial autotopy
`(-id, -id, id) ∈ groupoidAutotopySubgroup` and a genuinely distinct isotope
`groupoidIsotope (triple3 zmod4NegRPerm 1 1)`. -/
theorem zmod4_groupoid_witness :
    ¬ Function.Bijective (fun x : ZMod 4 ↦ (0 : ZMod 4) * x) ∧
      let R := triple3 zmod4NegRPerm zmod4NegRPerm 1
      R ∈ groupoidAutotopySubgroup (Q := ZMod 4) ∧ R ≠ 1 ∧
      @Mul.mul (ZMod 4) (groupoidIsotope (triple3 zmod4NegRPerm 1 1)) 1 1 ≠ (1 : ZMod 4) * 1 := by
  refine ⟨fun hbij ↦ ?_, ?_, ?_, ?_⟩
  · have h01 : (0 : ZMod 4) = 1 := hbij.1 (by decide : (0 : ZMod 4) * 0 = 0 * 1)
    revert h01; decide
  · rw [mem_groupoidAutotopySubgroup_iff]
    intro x y
    simp only [triple3_0, triple3_1, triple3_2, zmod4NegRPerm_apply, rperm_one_unop_apply,
      neg_mul_neg]
  · intro h
    have h0 := congrArg (fun (T : Fin 3 → RPerm (ZMod 4)) ↦ (T 0).unop 1) h
    simp only [triple3_0, zmod4NegRPerm_apply, Pi.one_apply, rperm_one_unop_apply] at h0
    revert h0; decide
  · simp only [groupoidIsotope_mul, triple3_0, triple3_1, triple3_2, rperm_one_unop_apply]
    decide

end GroupoidWitness

/-! ### Formal Counterexamples for Source Discrepancies -/

section SourceErrata

/-- Lines 92–93: prose parastrophe definitions swap `(1 2 3)` and `(1 3 2)` relative to the
right-action convention used in Table 2 and Section 4. -/
theorem erratum_lines_92_93_parastrophe_swap :
    ∃ x y z : Fin 3,
      qmul fin3AddQuasigroup x y = z ∧
        qmul (parastrophe fin3AddQuasigroup perm123) y z ≠ x := by
  refine ⟨1, 0, 1, ?_, ?_⟩
  · rw [qmul_fin3AddQuasigroup]; decide
  · intro h
    have hm : mulRel (parastrophe fin3AddQuasigroup perm123) ![0, 1, 1] :=
      (mulRel_iff _ _).mpr h
    rw [mulRel_parastrophe, mulRel_iff, qmul_fin3AddQuasigroup] at hm
    simp only [perm123_unop_0, perm123_unop_1, perm123_unop_2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hm
    revert hm
    decide

/-- Literal left-action isotope formula `x ∘ y = α₃⁻¹(α₁ x * α₂ y)` corresponding to
`isotope q (fun i ↦ (R i)⁻¹)`. -/
@[instance_reducible]
def isotopeEq1 {Q : Type*} (q : Quasigroup Q) (R : Fin 3 → RPerm Q) : Quasigroup Q :=
  isotope q (fun i ↦ (R i)⁻¹)

private def zmod5C012Equiv : Equiv.Perm (ZMod 5) :=
  (Equiv.swap (1 : ZMod 5) 2).trans (Equiv.swap 0 1)

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `ZMod5TQuasigroup`. -/
def zmod5C012RPerm : RPerm ZMod5TQuasigroup :=
  MulOpposite.op
    { toFun := fun x ↦ TQuasigroup.of (zmod5C012Equiv x.val)
      invFun := fun x ↦ TQuasigroup.of (zmod5C012Equiv.symm x.val)
      left_inv := fun x ↦ TQuasigroup.ext <| zmod5C012Equiv.symm_apply_apply x.val
      right_inv := fun x ↦ TQuasigroup.ext <| zmod5C012Equiv.apply_symm_apply x.val }

private def zmod5AddRPerm (c : ZMod 5) : RPerm ZMod5TQuasigroup :=
  MulOpposite.op
    { toFun := fun x ↦ TQuasigroup.of (x.val + c)
      invFun := fun x ↦ TQuasigroup.of (x.val - c)
      left_inv := fun x ↦ TQuasigroup.ext <| by
        change (x.val + c) - c = x.val
        exact add_sub_cancel_right x.val c
      right_inv := fun x ↦ TQuasigroup.ext <| by
        change (x.val - c) + c = x.val
        exact sub_add_cancel x.val c }

/-- Using the literal left-action isotope formula `x ∘ y = α₃⁻¹(α₁ x * α₂ y)` breaks both the
`(α, β, γ)`-inverse autostrophism characterization and the Table 2 conjugation convention under
left-to-right `RPerm` composition. -/
theorem erratum_line_142_eq1_left_vs_right :
    (IsAlphaBetaGammaInverse zmod5Quasigroup zmod5Mul3RPerm 1 zmod5Mul3RPerm ∧
      isotopeEq1 (parastrophe zmod5Quasigroup perm123)
        (triple3 zmod5Mul3RPerm 1 zmod5Mul3RPerm) ≠ zmod5Quasigroup) ∧
    sigmaANucleusComp (isotopeEq1 zmod5Quasigroup (triple3 zmod5C012RPerm 1 1)) 1 .left 0 ≠
      {zmod5C012RPerm⁻¹} * sigmaANucleusComp zmod5Quasigroup 1 .left 0 * {zmod5C012RPerm} := by
  have habg : IsAlphaBetaGammaInverse zmod5Quasigroup zmod5Mul3RPerm 1 zmod5Mul3RPerm := by
    have hinv : zmod5Mul2RPerm⁻¹ = zmod5Mul3RPerm := by
      apply MulOpposite.unop_injective
      ext x
      rfl
    rw [← hinv]
    exact (isWIP_iff_alphaBetaGammaInverse zmod5Quasigroup zmod5Mul2RPerm).mp
      zmod5Quasigroup_isWIP.1
  refine ⟨⟨habg, fun heq ↦ ?_⟩, fun heq ↦ ?_⟩
  · have hm : mulRel zmod5Quasigroup
        ![TQuasigroup.of 0, TQuasigroup.of 1, TQuasigroup.of 3] := by
      rw [mulRel_iff, qmul_zmod5Quasigroup]
      apply TQuasigroup.ext
      decide
    rw [← heq, isotopeEq1, mulRel_isotope, mulRel_parastrophe, mulRel_iff,
      qmul_zmod5Quasigroup] at hm
    have hv := congrArg TQuasigroup.val hm
    simp only [perm123_unop_0, perm123_unop_1, perm123_unop_2, triple3_0, triple3_1, triple3_2,
      inv_one, rperm_one_unop_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hv
    have hs0 : (zmod5Mul3RPerm⁻¹.unop.symm (TQuasigroup.of 0)).val = (0 : ZMod 5) := by decide
    have hs3 : (zmod5Mul3RPerm⁻¹.unop.symm (TQuasigroup.of 3)).val = (4 : ZMod 5) := by decide
    rw [hs0, hs3, TQuasigroup.val_of] at hv
    revert hv
    decide
  · have hiso : isotopeEq1 zmod5Quasigroup (triple3 zmod5C012RPerm 1 1) =
        isostrophe zmod5Quasigroup
          (Isostrophism.ofTriple (fun i ↦ (triple3 zmod5C012RPerm 1 1 i)⁻¹)) := by
      rw [isotopeEq1, isostrophe_ofTriple]
    rw [hiso, sigmaANucleusComp_isostrophe_one] at heq
    simp only [Isostrophism.ofTriple_perm, Isostrophism.ofTriple_triple, inv_one,
      MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, NucleusKind.ofFixedIdx_fixedIdx,
      triple3_0, inv_inv] at heq
    have hadd_mem : (⟨1, triple3 (zmod5AddRPerm 1) 1 (zmod5AddRPerm 2)⟩ :
        Isostrophism ZMod5TQuasigroup) ∈ sigmaANucleus zmod5Quasigroup 1 .left := by
      rw [mem_sigmaANucleus_iff, mem_aus_triple3_iff zmod5Quasigroup 1 _ _ _ 0 1 2
        (by simp) (by simp) (by simp)]
      refine ⟨fun a b ↦ ?_, rfl, by simp only [NucleusKind.fixedIdx_left, triple3_1]⟩
      rw [qmul_zmod5Quasigroup]
      apply TQuasigroup.ext
      simp only [qmul_zmod5Quasigroup, rperm_one_unop_apply]
      change 2 * (a.val + 1) + 3 * b.val = (2 * a.val + 3 * b.val) + 2
      generalize a.val = av
      generalize b.val = bv
      fin_cases av <;> fin_cases bv <;> decide
    have hadd_comp : zmod5AddRPerm 1 ∈ sigmaANucleusComp zmod5Quasigroup 1 .left 0 :=
      (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, hadd_mem, triple3_0 _ _ _⟩
    have hlhs : zmod5C012RPerm * zmod5AddRPerm 1 * zmod5C012RPerm⁻¹ ∈
        {zmod5C012RPerm} * sigmaANucleusComp zmod5Quasigroup 1 .left 0 * {zmod5C012RPerm⁻¹} :=
      Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton _) hadd_comp) (Set.mem_singleton _)
    rw [heq, Set.mem_mul] at hlhs
    obtain ⟨u, hu, c, hc, huc⟩ := hlhs
    rw [Set.mem_singleton_iff] at hc
    rw [Set.mem_mul] at hu
    obtain ⟨c', hc', g, hg, hcg⟩ := hu
    rw [Set.mem_singleton_iff] at hc'
    subst hc hc'
    have hg_eq : g =
        zmod5C012RPerm * (zmod5C012RPerm * zmod5AddRPerm 1 * zmod5C012RPerm⁻¹) *
          zmod5C012RPerm⁻¹ := by
      have h1 := congrArg (fun k ↦ zmod5C012RPerm * k * zmod5C012RPerm⁻¹) huc.symm
      rw [← hcg] at h1
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
      exact h1.symm
    obtain ⟨θ, hθ, hθ0⟩ := (mem_sigmaANucleusComp_iff _ _ _ _ _).mp hg
    obtain ⟨hθ_aus, hθ_perm, hθ_fix⟩ := (mem_sigmaANucleus_iff _ _ _ _).mp hθ
    rw [mem_autostrophySubgroup_iff] at hθ_aus
    rw [NucleusKind.fixedIdx_left] at hθ_fix
    have h02 := hθ_aus ![TQuasigroup.of 0, TQuasigroup.of 2, TQuasigroup.of 1]
      (by rw [mulRel_iff, qmul_zmod5Quasigroup]; apply TQuasigroup.ext; decide)
    have h30 := hθ_aus ![TQuasigroup.of 3, TQuasigroup.of 0, TQuasigroup.of 1]
      (by rw [mulRel_iff, qmul_zmod5Quasigroup]; apply TQuasigroup.ext; decide)
    rw [mulRel_iff, qmul_zmod5Quasigroup] at h02 h30
    simp only [hθ_perm, inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq, hθ0, hθ_fix,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h02 h30
    have hval := congrArg TQuasigroup.val (h02.trans h30.symm)
    simp only [TQuasigroup.val_of] at hval
    have hc_apply (x : ZMod5TQuasigroup) :
        zmod5C012RPerm.unop x = TQuasigroup.of (zmod5C012Equiv x.val) := (rfl)
    have hc_inv (x : ZMod5TQuasigroup) :
        zmod5C012RPerm⁻¹.unop x = TQuasigroup.of (zmod5C012Equiv.symm x.val) := (rfl)
    have ha_apply (x : ZMod5TQuasigroup) :
        (zmod5AddRPerm 1).unop x = TQuasigroup.of (x.val + 1) := (rfl)
    have hg0 : (g.unop (TQuasigroup.of 0)).val = (3 : ZMod 5) := by
      rw [hg_eq]
      simp only [rperm_mul_unop_apply, hc_apply, hc_inv, ha_apply, TQuasigroup.val_of,
        zmod5C012Equiv, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.swap_apply_def]
      decide
    have hg3 : (g.unop (TQuasigroup.of 3)).val = (4 : ZMod 5) := by
      rw [hg_eq]
      simp only [rperm_mul_unop_apply, hc_apply, hc_inv, ha_apply, TQuasigroup.val_of,
        zmod5C012Equiv, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.swap_apply_def]
      decide
    rw [hg0, hg3] at hval
    revert hval
    decide

/-- Literal binary isostrophe formula fails both when `σ(3) ≠ 3` (leaving `x₃ = B(x₁, x₂)`
unpermuted) and when `σ(3) = 3` (under the right-action `R` vs. `R⁻¹` convention). -/
theorem erratum_line_162_isostrophe_eq2_false :
    (∃ x₁ x₂ : Fin 3,
      let x₃ := qmul (isostrophe fin3AddQuasigroup ⟨perm13, fun _ ↦ 1⟩) x₁ x₂
      x₃ ≠ qmul fin3AddQuasigroup x₃ x₂) ∧
    (∃ x₁ x₂ : ZMod5TQuasigroup,
      qmul (isostrophe zmod5Quasigroup ⟨1, triple3 zmod5Mul2RPerm 1 1⟩) x₁ x₂ ≠
        qmul zmod5Quasigroup (zmod5Mul2RPerm.unop x₁) x₂) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩, ⟨TQuasigroup.of 1, TQuasigroup.of 0, fun h ↦ ?_⟩⟩
  · have hm : mulRel (isostrophe fin3AddQuasigroup ⟨perm13, fun _ ↦ 1⟩)
        ![0, 1, qmul (isostrophe fin3AddQuasigroup ⟨perm13, fun _ ↦ 1⟩) 0 1] :=
      (mulRel_iff _ _).mpr rfl
    rw [mulRel_isostrophe, mulRel_iff, qmul_fin3AddQuasigroup] at hm
    simp only [perm13_unop_0, perm13_unop_1, perm13_unop_2, rperm_one_unop_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm
    rw [qmul_fin3AddQuasigroup] at h
    generalize qmul (isostrophe fin3AddQuasigroup ⟨perm13, fun _ ↦ 1⟩) 0 1 = x₃ at h hm
    fin_cases x₃ <;> revert hm h <;> decide
  · rw [isostrophe_def, parastrophe_one, qmul_isotope, qmul_zmod5Quasigroup,
      qmul_zmod5Quasigroup] at h
    have hv := congrArg TQuasigroup.val h
    simp only [triple3_0, triple3_1, triple3_2, rperm_one_unop_apply, rperm_one_unop_symm_apply,
      zmod5Mul2RPerm_apply, zmod5Mul2RPerm_symm_apply, TQuasigroup.val_of] at hv
    revert hv
    decide

private def fin3Swap01RPerm : RPerm (Fin 3) :=
  MulOpposite.op (Equiv.swap 0 1)

/-- Line 198: the inverse formula printed `\alpha_{\sigma 2}^{-1}` in the third coordinate
instead of `\alpha_{\sigma 3}^{-1}`. -/
theorem erratum_line_198_inv_third_coord_typo :
    ∃ θ : Isostrophism (Fin 3), θ⁻¹.triple 2 ≠ (θ.triple (θ.perm.unop 1))⁻¹ := by
  refine ⟨⟨perm13, triple3 1 fin3Swap01RPerm 1⟩, fun h ↦ ?_⟩
  simp only [Isostrophism.inv_triple, perm13_unop_2, perm13_unop_1, triple3_0, triple3_1,
    inv_one] at h
  have h0 := congrArg (fun f : RPerm (Fin 3) ↦ f.unop 0) h
  have hs0 : fin3Swap01RPerm⁻¹.unop 0 = 1 := by decide
  rw [rperm_one_unop_apply, hs0] at h0
  revert h0
  decide

/-- Line 281: a trivial component set is empty (not `{1}`) when its $\sigma$-A-nucleus is
empty. -/
theorem erratum_line_281_trivial_comp_when_empty :
    sigmaANucleusComp fin4AsymQuasigroup perm12 .left 1 ≠ {1} := by
  rw [sigmaANucleusComp_eq_empty_of_empty _ _ _ _
    fin4AsymQuasigroup_sigmaANucleus_perm12_left_eq_empty]
  exact Set.empty_ne_singleton 1

/-- Remark 1 (line 285): omits inverses and uses `\sigma^{-1}` instead of `\sigma`
when indexing `\alpha`. -/
theorem erratum_line_285_remark1_inv_formula :
    ∃ θ ∈ sigmaANucleus zmod5Quasigroup perm123 .left,
      (⟨perm123⁻¹, fun i ↦ θ.triple (perm123⁻¹.unop i)⟩ : Isostrophism ZMod5TQuasigroup) ∉
        sigmaANucleus zmod5Quasigroup perm123⁻¹ .right := by
  refine ⟨_, zmod5_perm123_left_mem, fun hmem ↦ ?_⟩
  have hfix := ((mem_sigmaANucleus_iff _ _ _ _).mp hmem).2.2
  simp only [NucleusKind.fixedIdx_right, perm123_inv, perm132_unop_0, triple3_2] at hfix
  have h1 := congrArg (fun f : RPerm ZMod5TQuasigroup ↦ (f.unop (TQuasigroup.of 1)).val) hfix
  have hm3 : (zmod5Mul3RPerm.unop (TQuasigroup.of 1)).val = (3 : ZMod 5) := by decide
  rw [hm3, rperm_one_unop_apply, TQuasigroup.val_of] at h1
  revert h1
  decide

/-- Table 4 (lines 589 and 591): printed $N_l^A$ RHS fails on `(Fin 3, +)` even
though both LHS $\sigma$-A-nucleus factors are nonempty. -/
theorem erratum_lines_589_591_table4 :
    (sigmaANucleus fin3AddQuasigroup perm12 .left).Nonempty ∧
      (sigmaANucleus fin3AddQuasigroup perm123 .mid).Nonempty ∧
      sigmaANucleusComp fin3AddQuasigroup perm12 .left 2 *
        sigmaANucleusComp fin3AddQuasigroup perm123 .mid 0 ≠
        sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 ∧
      sigmaANucleusComp fin3AddQuasigroup perm12 .left 0 *
        sigmaANucleusComp fin3AddQuasigroup perm123 .mid 1 ≠
        sigmaANucleusComp fin3AddQuasigroup perm13 .left 1 :=
  ⟨fin3AddQuasigroup_sigmaANucleus_nonempty perm12 .left,
   fin3AddQuasigroup_sigmaANucleus_nonempty perm123 .mid,
   table4_printed_line589_counterexample,
   table4_printed_line591_counterexample⟩

/-- Theorem 4 (lines 669, 680, 690): the forward implication `⇒` of each
`↔` fails when `θ.triple (σ⁻¹ u.fixedIdx) = θ.triple u.fixedIdx`. -/
theorem erratum_theorem4_forward_false :
    let θ : Isostrophism (Fin 3) := 1
    ((perm12 ≠ 1 ∧ perm12 ≠ perm13) ∧
      (sigmaANucleus fin3AddQuasigroup perm12 .left).Nonempty ∧
      sigmaANucleus (isostrophe fin3AddQuasigroup θ) perm12 .left =
        {θ⁻¹} * sigmaANucleus fin3AddQuasigroup (θ.perm * perm12 * θ.perm⁻¹) .left * {θ}) ∧
    ((perm12 ≠ 1 ∧ perm12 ≠ perm23) ∧
      (sigmaANucleus fin3AddQuasigroup perm12 .right).Nonempty ∧
      sigmaANucleus (isostrophe fin3AddQuasigroup θ) perm12 .right =
        {θ⁻¹} * sigmaANucleus fin3AddQuasigroup (θ.perm * perm12 * θ.perm⁻¹) .right * {θ}) ∧
    ((perm13 ≠ 1 ∧ perm13 ≠ perm12) ∧
      (sigmaANucleus fin3AddQuasigroup perm13 .mid).Nonempty ∧
      sigmaANucleus (isostrophe fin3AddQuasigroup θ) perm13 .mid =
        {θ⁻¹} * sigmaANucleus fin3AddQuasigroup (θ.perm * perm13 * θ.perm⁻¹) .mid * {θ}) := by
  dsimp only
  have h1 := (thm4_left fin3AddQuasigroup 1 perm12).2.1.mpr (Or.inl rfl)
  have h2 := (thm4_right fin3AddQuasigroup 1 perm12).2.1.mpr (Or.inl rfl)
  have h3 := (thm4_mid fin3AddQuasigroup 1 perm13).2.1.mpr (Or.inl rfl)
  simp only [Isostrophism.one_perm, inv_one, MulOpposite.unop_one, Equiv.Perm.coe_one, id_eq,
    NucleusKind.ofFixedIdx_1, NucleusKind.ofFixedIdx_0, NucleusKind.ofFixedIdx_2] at h1 h2 h3
  exact ⟨⟨⟨perm12_ne_one, perm13_ne_perm12.symm⟩,
      fin3AddQuasigroup_sigmaANucleus_nonempty perm12 .left, h1⟩,
    ⟨⟨perm12_ne_one, perm23_ne_perm12.symm⟩,
      fin3AddQuasigroup_sigmaANucleus_nonempty perm12 .right, h2⟩,
    ⟨⟨perm13_ne_one, perm13_ne_perm12⟩,
      fin3AddQuasigroup_sigmaANucleus_nonempty perm13 .mid, h3⟩⟩

/-- Corollary (lines 799–801): for `σ ≠ 1`, component sets need not be subgroups, and
components of isostrophic quasigroups do not match at the same `(σ, u, i)`. -/
theorem erratum_corollary_not_subgroup_and_cross_u :
    (1 ∉ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 ∧
      ∃ f ∈ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0,
        ∃ g ∈ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0,
          f * g ∉ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0) ∧
    (sigmaANucleusComp fin4AsymQuasigroup perm13 .right 1 = ∅ ∧
      (sigmaANucleusComp (parastrophe fin4AsymQuasigroup perm12) perm13 .right 1).Nonempty) := by
  have h1 : (1 : RPerm (Fin 3)) ∉ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 := by
    intro hmem
    obtain ⟨θ, hθ, hθ0⟩ := (mem_sigmaANucleusComp_iff _ _ _ _ _).mp hmem
    obtain ⟨hθ_aus, hθ_perm, hθ_fix⟩ := (mem_sigmaANucleus_iff _ _ _ _).mp hθ
    rw [mem_autostrophySubgroup_iff] at hθ_aus
    rw [NucleusKind.fixedIdx_left] at hθ_fix
    have h00 := hθ_aus ![0, 0, qmul fin3AddQuasigroup 0 0] ((mulRel_iff _ _).mpr rfl)
    have h01 := hθ_aus ![0, 1, qmul fin3AddQuasigroup 0 1] ((mulRel_iff _ _).mpr rfl)
    rw [mulRel_iff, qmul_fin3AddQuasigroup] at h00 h01
    simp only [hθ_perm, perm13_inv, perm13_unop_0, perm13_unop_1, perm13_unop_2, hθ0, hθ_fix,
      rperm_one_unop_apply, qmul_fin3AddQuasigroup, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h00 h01
    have hc : (0 + 0 : Fin 3) = (0 + 1 : Fin 3) + 1 := h00.trans h01.symm
    revert hc
    decide
  have hneg : fin3NegRPerm ∈ sigmaANucleusComp fin3AddQuasigroup perm13 .left 0 :=
    (mem_sigmaANucleusComp_iff _ _ _ _ _).mpr ⟨_, fin3_perm13_left_mem, triple3_0 _ _ _⟩
  have hmul : fin3NegRPerm * fin3NegRPerm = 1 := by
    apply MulOpposite.unop_injective
    ext x
    fin_cases x <;> decide
  have hcomp_empty : sigmaANucleusComp fin4AsymQuasigroup perm13 .right 1 = ∅ :=
    sigmaANucleusComp_eq_empty_of_empty _ _ _ _
      fin4AsymQuasigroup_sigmaANucleus_perm13_right_eq_empty
  exact ⟨⟨h1, fin3NegRPerm, hneg, fin3NegRPerm, hneg, by rwa [hmul]⟩,
    ⟨hcomp_empty, fin4AsymQuasigroup_parastrophe_perm12_perm13_right_comp_nonempty⟩⟩

/-- Line 1072: a WIP quasigroup with non-involutive `J` (`J^2 ≠ 1`) need not be
`(J, 1, J)`-inverse; the exact characterization is `(J⁻¹, 1, J⁻¹)`-inverse. -/
theorem erratum_line_1072_wip_not_j1j_inverse :
    IsWIP zmod5Quasigroup zmod5Mul2RPerm ∧
      ¬ IsAlphaBetaGammaInverse zmod5Quasigroup zmod5Mul2RPerm 1 zmod5Mul2RPerm := by
  refine ⟨zmod5Quasigroup_isWIP.1, fun h ↦ ?_⟩
  rw [isAlphaBetaGammaInverse_iff] at h
  have h10 := congrArg TQuasigroup.val (h (TQuasigroup.of 1) (TQuasigroup.of 0))
  simp only [qmul_zmod5Quasigroup, zmod5Mul2RPerm_apply, rperm_one_unop_apply,
    TQuasigroup.val_of] at h10
  revert h10
  decide

end SourceErrata

end Papers.arxiv_2205_00234

end
