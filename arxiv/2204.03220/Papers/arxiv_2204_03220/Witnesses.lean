module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikken Prima Puspita, Indah Emilia
   Wijayanti, Budi Surodjo, "Continuous Comodules", arXiv:2204.03220,
   https://arxiv.org/abs/2204.03220v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_03220.CleanContinuousComodules
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

import Mathlib.Data.Rat.Cast.CharZero
import Papers.arxiv_2204_03220.CleanCriteria
import Papers.arxiv_2204_03220.ContinuousComodules
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Intended-Domain Witnesses and Statement-Discrepancy Counterexamples (`arXiv:2204.03220v1`)

Non-degenerate intended-domain witnesses and compiling statement-discrepancy counterexamples for
Nikken Prima Puspita, Indah Emilia Wijayanti, and Budi Surodjo, *Continuous Comodules*
(`arXiv:2204.03220v1`, `Continuous_Comodules.tex`), strictly inside
`namespace Papers.arxiv_2204_03220`:

1. **Non-semisimple clean continuous `ℤ`-comodule `ℚ`** (`isCleanComodule_rat_int`) and zero-ideal
   annihilator witness (`exists_leftIdeal_annihilator_rat_int`) for the omission of `"essential"`
   on line 614.
2. **Non-semisimple rank-2 coalgebra witness `ℚ × ℚ` over `MonoidAlgebra ℤ Bool`**:
   `ratProdBoolComodule`, `not_isCompletelyReducible_rat_prod_bool`,
   `isContinuousComodule_rat_prod_bool`, `isConvNonsingular_rat_prod_bool`,
   `isCleanComodule_rat_prod_bool`, `exists_nonzero_leftIdeal_annihilator_rat_prod_bool`,
   `exists_isIdempotentElem_extension_witness_rat_prod_bool` (non-degenerate `W ≠ ⊥, W ≠ ⊤` and
   `e ≠ 0, e ≠ 1` idempotent-extension witness for Lemma 4),
   `exists_isIdempotentElem_extension_isEssentialMono_witness_rat_prod_bool` (non-surjective
   essential-monomorphism lifting witness for Proposition 2),
   `exists_clean_extension_nontrivial_pair_rat_prod_bool` (nontrivial clean-pair
   `p₀.subcomodule ≠ ⊥, p₀.subcomodule ≠ ⊤, p₀.idem ≠ 0` extension witness for Theorem 1(B)),
   and `exists_clean_decomposition_rat_prod_bool` (non-degenerate
   `W₁ ≠ ⊥, W₂ ≠ ⊥` witness for Theorem 1(C)).
3. **Theorem 1(C) unit-restriction counterexamples** (`\label{37}`, lines 620–621):
   `not_exists_clean_isUnit_zero_on_first_rat` and `not_exists_clean_isUnit_id_on_second_rat`.
4. **Quasi-continuous left `ℤ*`-nonsingular non-clean counterexample** (line 134):
   `isQuasiContinuousComodule_int_not_isCleanComodule` (`ℤ` over `ℤ`).
5. **Non-simple 2D completely-reducible witness over `MonoidAlgebra ℚ Bool`**:
   `ratProdBoolFieldComodule`, `coact_ratProdBoolFieldComodule_apply`,
   `isCompletelyReducible_rat_prod_bool_field`,
   `exists_proper_nontrivial_subcomodule_rat_prod_bool_field`, and
   `isCleanComodule_rat_prod_bool_field` (exercising the semisimple branch of Theorem 1 on a
   non-simple 2D carrier).
-/

public section

namespace Papers.arxiv_2204_03220

open TauCeti
open scoped TensorProduct

/-! ### 1. Non-Semisimple `ℤ`-Comodule `ℚ` and Zero-Ideal Annihilator Counterexample -/

section RatSelfCoalgWitness
attribute [local instance] Comodule.trivial

/-- `ℚ` as a right `ℤ`-comodule via `Comodule.trivial` is a clean comodule over `ℤ` (obtained from
`isCleanComodule_of_isContinuousComodule`, while `¬ Comodule.IsCompletelyReducible ℤ ℤ ℚ`). -/
theorem isCleanComodule_rat_int : IsCleanComodule ℤ ℤ ℚ := by
  let _ : Comodule.IsContinuousComodule ℤ ℤ ℚ := Comodule.isContinuousComodule_rat
  let _ : IsConvNonsingular ℤ ℤ ℚ := isConvNonsingular_self_of_isTorsionFree
  exact isCleanComodule_of_isContinuousComodule

/-- **Zero-ideal annihilator counterexample**: on the continuous clean `ℤ`-comodule `ℚ`, the
nonzero element `1 : ℚ` is annihilated by the zero left ideal `⊥` of `WithConv (ℤ →ₗ[ℤ] ℤ)`,
showing that `"essential"` cannot be omitted before `"left ideal of C*"` on line 614. -/
theorem exists_leftIdeal_annihilator_rat_int :
    ∃ (m : ℚ) (I : Submodule (WithConv (ℤ →ₗ[ℤ] ℤ)) (WithConv (ℤ →ₗ[ℤ] ℤ))),
      m ≠ 0 ∧ ∀ α ∈ I, Comodule.convolutionAction (R := ℤ) (C := ℤ) (M := ℚ) α m = 0 :=
  ⟨1, ⊥, one_ne_zero, fun α hα ↦ by
    rw [(Submodule.mem_bot (WithConv (ℤ →ₗ[ℤ] ℤ))).mp hα, map_zero, LinearMap.zero_apply]⟩

end RatSelfCoalgWitness

/-! ### 2. Continuous Non-Semisimple `MonoidAlgebra ℤ Bool`-Comodule `ℚ × ℚ` -/

section RatProdBoolWitness

/-- The `Bool`-graded right `MonoidAlgebra ℤ Bool`-comodule structure on `ℚ × ℚ`, with coaction
`(q₁, q₂) ↦ (q₁, 0) ⊗ₜ single false 1 + (0, q₂) ⊗ₜ single true 1`. -/
@[instance_reducible]
noncomputable def ratProdBoolComodule : Comodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) where
  coact :=
    ((TensorProduct.mk ℤ (ℚ × ℚ) (MonoidAlgebra ℤ Bool)).flip
        (MonoidAlgebra.single false 1)).comp
      ((LinearMap.inl ℤ ℚ ℚ).comp (LinearMap.fst ℤ ℚ ℚ)) +
    ((TensorProduct.mk ℤ (ℚ × ℚ) (MonoidAlgebra ℤ Bool)).flip
        (MonoidAlgebra.single true 1)).comp
      ((LinearMap.inr ℤ ℚ ℚ).comp (LinearMap.snd ℤ ℚ ℚ))
  coassoc := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [TensorProduct.assoc_tmul, Prod.mk_zero_zero]
  lTensor_counit_comp_coact := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [← TensorProduct.add_tmul]

attribute [local instance] ratProdBoolComodule

private theorem freeMonoidAlgebraIntBool : Module.Free ℤ (MonoidAlgebra ℤ Bool) :=
  Module.Free.of_equiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm

attribute [local instance] freeMonoidAlgebraIntBool

/-- Explicit coaction formula for `Papers.arxiv_2204_03220.ratProdBoolComodule`. -/
@[simp, grind =] theorem coact_ratProdBoolComodule_apply (x : ℚ × ℚ) :
    Comodule.coact (R := ℤ) (C := MonoidAlgebra ℤ Bool) x =
      (x.1, (0 : ℚ)) ⊗ₜ[ℤ] MonoidAlgebra.single false (1 : ℤ) +
        ((0 : ℚ), x.2) ⊗ₜ[ℤ] MonoidAlgebra.single true (1 : ℤ) := by rfl

private def boolIncl (b : Bool) : ℚ →ₗ[ℤ] ℚ × ℚ :=
  if b then LinearMap.inr ℤ ℚ ℚ else LinearMap.inl ℤ ℚ ℚ

private def boolProj (b : Bool) : ℚ × ℚ →ₗ[ℤ] ℚ :=
  if b then LinearMap.snd ℤ ℚ ℚ else LinearMap.fst ℤ ℚ ℚ

private theorem boolProj_boolIncl_self (b : Bool) (q : ℚ) : boolProj b (boolIncl b q) = q := by
  cases b <;> rfl

private theorem weightProj_ratProdBool (b : Bool) (x : ℚ × ℚ) :
    Comodule.weightProj ℤ Bool (ℚ × ℚ) b x = boolIncl b (boolProj b x) := by
  rw [Comodule.weightProj_apply, coact_ratProdBoolComodule_apply, map_add,
    LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul,
    Comodule.monoidCoeff_apply, Comodule.monoidCoeff_apply]
  cases b <;> simp [boolIncl, boolProj]

private noncomputable def prodSubcomodule (A₁ A₂ : Submodule ℤ ℚ) :
    Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) where
  carrier := A₁.prod A₂
  coact_mem' x hx := ⟨(⟨(x.1, 0), hx.1, zero_mem A₂⟩ : A₁.prod A₂) ⊗ₜ[ℤ]
      MonoidAlgebra.single false (1 : ℤ) +
    (⟨(0, x.2), zero_mem A₁, hx.2⟩ : A₁.prod A₂) ⊗ₜ[ℤ] MonoidAlgebra.single true (1 : ℤ), by
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, coact_ratProdBoolComodule_apply]
    rfl⟩

private noncomputable def boolComp (N : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)) (b : Bool) :
    Submodule ℤ ℚ := N.toSubmodule.comap (boolIncl b)

private theorem boolProj_mem_boolComp {N : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)}
    (b : Bool) {x : ℚ × ℚ} (hx : x ∈ N) : boolProj b x ∈ boolComp N b := by
  have hw := Comodule.weightProj_mem_subcomodule N b hx
  rwa [weightProj_ratProdBool b x] at hw

private theorem subcomodule_toSubmodule_eq_prod
    (N : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)) :
    N.toSubmodule = (boolComp N false).prod (boolComp N true) := by
  ext ⟨q₁, q₂⟩; rw [Submodule.mem_prod]
  refine ⟨fun h ↦ ⟨boolProj_mem_boolComp false h, boolProj_mem_boolComp true h⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hsum : boolIncl false q₁ + boolIncl true q₂ = (q₁, q₂) := by ext <;> simp [boolIncl]
  exact hsum ▸ add_mem h₁ h₂

private theorem rat_submodule_eq_bot_or_top_of_isCompl {A B : Submodule ℤ ℚ} (hAB : IsCompl A B) :
    A = ⊥ ∨ A = ⊤ := by
  let _ : Comodule ℤ ℤ ℚ := Comodule.trivial
  rcases Comodule.isUniformComodule_rat.eq_bot_or_eq_top_of_isSummand
      (Subcomodule.isSummand_selfCoalg_iff.mpr ⟨B, hAB⟩ :
        (Subcomodule.selfCoalgOrderIso.symm A).IsSummand) with h | h
  · exact Or.inl (by simpa using congrArg Subcomodule.selfCoalgOrderIso h)
  · exact Or.inr (by simpa using congrArg Subcomodule.selfCoalgOrderIso h)

private theorem rat_submodule_eq_top_of_equiv {A : Submodule ℤ ℚ} (f : ℚ ≃ₗ[ℤ] A) : A = ⊤ := by
  let _ : Comodule ℤ ℤ ℚ := Comodule.trivial
  set A' : Subcomodule ℤ ℤ ℚ := Subcomodule.selfCoalgOrderIso.symm A
  let eTop : Comodule.Equiv ℤ ℤ A' (⊤ : Subcomodule ℤ ℤ ℚ) :=
    Comodule.Equiv.ofSelfCoalg (f.symm.trans (LinearEquiv.ofTop (⊤ : Submodule ℤ ℚ) rfl).symm)
  rcases Comodule.isUniformComodule_rat.eq_bot_or_eq_top_of_isSummand
      (Comodule.isContinuousComodule_rat.hasCM2 A' ⊤ Subcomodule.isSummand_top ⟨eTop⟩) with
    hbot | htop
  · exfalso; have h1 : (f 1 : ℚ) ∈ A' := (f 1).2; rw [hbot, Subcomodule.mem_bot] at h1
    exact one_ne_zero (f.injective ((Subtype.ext h1).trans (map_zero f).symm))
  · have h := congrArg Subcomodule.selfCoalgOrderIso htop; dsimp only [A'] at h
    rwa [OrderIso.apply_symm_apply] at h

private theorem rat_submodule_inf_ne_bot {L A : Submodule ℤ ℚ} (hL : L ≠ ⊥) (hA : A ≠ ⊥) :
    L ⊓ A ≠ ⊥ := by
  let _ : Comodule ℤ ℤ ℚ := Comodule.trivial
  have hEss : TauCeti.IsEssential A := Subcomodule.isEssential_selfCoalg_iff.mp <|
    Comodule.isUniformComodule_rat.isEssential_of_ne_bot (Subcomodule.selfCoalgOrderIso.symm A)
      (fun h ↦ hA (by simpa using congrArg Subcomodule.selfCoalgOrderIso h))
  exact fun hLA ↦ hL ((TauCeti.isEssential_iff.mp hEss) L (inf_comm A L ▸ hLA))

private theorem isCompl_boolComp_of_isCompl {K K' : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)}
    (hKK' : IsCompl K.toSubmodule K'.toSubmodule) (b : Bool) :
    IsCompl (boolComp K b) (boolComp K' b) :=
  isCompl_iff.mpr
    ⟨Submodule.disjoint_def.mpr fun q hq hq' ↦ by
        have h0 : boolIncl b q = 0 := (Submodule.mem_bot ℤ).mp (hKK'.inf_eq_bot ▸ ⟨hq, hq'⟩)
        simpa only [boolProj_boolIncl_self, map_zero] using congrArg (boolProj b) h0,
      codisjoint_iff.mpr <| eq_top_iff.mpr fun q _ ↦ by
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
          (hKK'.sup_eq_top ▸ Submodule.mem_top : boolIncl b q ∈ K.toSubmodule ⊔ K'.toSubmodule)
        exact Submodule.mem_sup.mpr ⟨boolProj b u, boolProj_mem_boolComp b hu,
          boolProj b v, boolProj_mem_boolComp b hv,
          by simpa only [map_add, boolProj_boolIncl_self] using congrArg (boolProj b) huv⟩⟩

private noncomputable def mkBoolCompLin (P : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
    (b : Bool) : boolComp P b →ₗ[ℤ] P where
  toFun q := ⟨boolIncl b q.1, q.2⟩
  map_add' _ _ := Subtype.ext (map_add (boolIncl b) _ _)
  map_smul' r _ := Subtype.ext (map_smul (boolIncl b) r _)

private noncomputable def projBoolCompLin (P : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
    (b : Bool) : P →ₗ[ℤ] boolComp P b where
  toFun p := ⟨boolProj b p.1, boolProj_mem_boolComp b p.2⟩
  map_add' _ _ := Subtype.ext (map_add (boolProj b) _ _)
  map_smul' r _ := Subtype.ext (map_smul (boolProj b) r _)

private noncomputable def boolCompEquivOfEquiv
    {A K : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)}
    (eAK : Comodule.Equiv ℤ (MonoidAlgebra ℤ Bool) A K) (b : Bool) :
    boolComp A b ≃ₗ[ℤ] boolComp K b := by
  have hfix {P Q : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)}
      (g : Comodule.Hom ℤ (MonoidAlgebra ℤ Bool) P Q) (q : boolComp P b) :
      mkBoolCompLin Q b (projBoolCompLin Q b (g (mkBoolCompLin P b q))) =
        g (mkBoolCompLin P b q) := Subtype.ext <| by
    change boolIncl b (boolProj b (g (mkBoolCompLin P b q)).1) = (g (mkBoolCompLin P b q)).1
    have hp_wp : Comodule.weightProj ℤ Bool P b (mkBoolCompLin P b q) = mkBoolCompLin P b q :=
      Subtype.ext <| by
        have hwP := P.subtype.map_weightProj b (mkBoolCompLin P b q)
        rw [P.subtype_apply, weightProj_ratProdBool, P.subtype_apply] at hwP
        exact hwP.trans (congrArg (boolIncl b) (boolProj_boolIncl_self b q.1))
    have hw := (Q.subtype.comp g).map_weightProj b (mkBoolCompLin P b q)
    rw [Comodule.Hom.comp_apply, Q.subtype_apply, Comodule.Hom.comp_apply, Q.subtype_apply,
      weightProj_ratProdBool, hp_wp] at hw
    exact hw.symm
  exact
    { __ := (projBoolCompLin K b).comp (eAK.toLinearEquiv.toLinearMap.comp (mkBoolCompLin A b))
      invFun := (projBoolCompLin A b).comp
        (eAK.symm.toLinearEquiv.toLinearMap.comp (mkBoolCompLin K b))
      left_inv := fun a ↦ Subtype.ext <| by
        simp only [LinearMap.toFun_eq_coe, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Comodule.Equiv.coe_toLinearEquiv]
        have heq := hfix eAK.toHom a; rw [eAK.toHom_apply] at heq
        rw [heq, eAK.symm_apply_apply]; exact boolProj_boolIncl_self b a.1
      right_inv := fun k ↦ Subtype.ext <| by
        simp only [LinearMap.toFun_eq_coe, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Comodule.Equiv.coe_toLinearEquiv]
        have heq := hfix eAK.symm.toHom k; rw [eAK.symm.toHom_apply] at heq
        rw [heq, eAK.apply_symm_apply]; exact boolProj_boolIncl_self b k.1 }

private theorem isCompl_prod_submodules {A₁ B₁ A₂ B₂ : Submodule ℤ ℚ}
    (h₁ : IsCompl A₁ B₁) (h₂ : IsCompl A₂ B₂) : IsCompl (A₁.prod A₂) (B₁.prod B₂) := by
  refine isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun ⟨x₁, x₂⟩ hx hy ↦ Prod.ext
      (Submodule.disjoint_def.mp h₁.disjoint x₁ hx.1 hy.1)
      (Submodule.disjoint_def.mp h₂.disjoint x₂ hx.2 hy.2),
    codisjoint_iff.mpr <| eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ :=
    Submodule.mem_sup.mp (h₁.sup_eq_top ▸ Submodule.mem_top : x₁ ∈ A₁ ⊔ B₁)
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ :=
    Submodule.mem_sup.mp (h₂.sup_eq_top ▸ Submodule.mem_top : x₂ ∈ A₂ ⊔ B₂)
  exact Submodule.mem_sup.mpr ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩

/-- `ℚ × ℚ` over `MonoidAlgebra ℤ Bool` is **not** completely reducible (`ℤ × {0}` is a
subcomodule admitting no complement). -/
theorem not_isCompletelyReducible_rat_prod_bool :
    ¬ Comodule.IsCompletelyReducible ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) := by
  intro hCR; let W := prodSubcomodule (Submodule.span ℤ {(1 : ℚ)}) ⊥
  obtain ⟨Q, hWQ⟩ := hCR.exists_isCompl W
  obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.mp
    (hWQ.sup_eq_top ▸ Submodule.mem_top : ((1 / 2 : ℚ), (0 : ℚ)) ∈ W.toSubmodule ⊔ Q.toSubmodule)
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hw.1
  have hq2 : q.2 = 0 := by
    simpa only [Prod.snd_add, (show w.2 = 0 from hw.2), zero_add] using congrArg Prod.snd hwq
  have h2q_W : (2 : ℤ) • q ∈ W.toSubmodule := by
    have hwn : w.1 = (n : ℚ) := by simpa only [zsmul_eq_mul, mul_one] using hn.symm
    have hq1 : q.1 = 1 / 2 - (n : ℚ) := eq_sub_of_add_eq' (hwn ▸ congrArg Prod.fst hwq)
    have h2q1 : (2 : ℤ) • q.1 = (1 - 2 * n : ℤ) • (1 : ℚ) := by
      rw [hq1, zsmul_eq_mul, zsmul_eq_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one,
        Int.cast_mul, Int.cast_ofNat]; ring
    exact ⟨Submodule.mem_span_singleton.mpr ⟨1 - 2 * n, h2q1.symm⟩,
      by change (2 : ℤ) • q.2 = 0; rw [hq2, smul_zero]⟩
  have h2q_0 : (2 : ℤ) • q = 0 := (Submodule.mem_bot ℤ).mp
    (hWQ.inf_eq_bot ▸ ⟨h2q_W, Q.toSubmodule.smul_mem 2 hq⟩)
  have hq1_0 : q.1 = 0 := by
    have h : (2 : ℤ) • q.1 = 0 := congrArg Prod.fst h2q_0
    rw [zsmul_eq_mul] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hn_half : (n : ℚ) = 1 / 2 := by
    have h1 := congrArg Prod.fst hwq; rw [Prod.fst_add] at h1
    rwa [hq1_0, add_zero, ← hn, zsmul_eq_mul, mul_one] at h1
  have h2n : 2 * n = 1 := by
    exact_mod_cast (by rw [Int.cast_mul, Int.cast_ofNat, hn_half]; norm_num : ((2 * n : ℤ) : ℚ) = 1)
  omega

/-- `ℚ × ℚ` over `MonoidAlgebra ℤ Bool` is a **continuous** right comodule. -/
theorem isContinuousComodule_rat_prod_bool :
    Comodule.IsContinuousComodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) where
  hasCM1 N := by
    classical
    let K (b : Bool) : Submodule ℤ ℚ := if boolComp N b = ⊥ then ⊥ else ⊤
    let K' (b : Bool) : Submodule ℤ ℚ := if boolComp N b = ⊥ then ⊤ else ⊥
    have hK (b : Bool) : IsCompl (K b) (K' b) := by
      by_cases h : boolComp N b = ⊥ <;> simp [K, K', h, isCompl_bot_top, isCompl_top_bot]
    have hmemK (b : Bool) {q : ℚ} (hq : q ∈ boolComp N b) : q ∈ K b := by
      dsimp only [K]; split_ifs with h; exacts [h ▸ hq, Submodule.mem_top]
    refine ⟨prodSubcomodule (K false) (K true),
      ⟨prodSubcomodule (K' false) (K' true), isCompl_prod_submodules (hK false) (hK true)⟩,
      ?_, fun L hLK hL0 hLN ↦ hL0 ?_⟩
    · rw [← Subcomodule.toSubmodule_le_toSubmodule, subcomodule_toSubmodule_eq_prod N]
      exact fun ⟨_, _⟩ ⟨hx₁, hx₂⟩ ↦ ⟨hmemK false hx₁, hmemK true hx₂⟩
    · have hLb_bot (b : Bool) : boolComp L b = ⊥ := by_contra fun hLb ↦ by
        obtain ⟨u, huL, hu0⟩ := (Submodule.ne_bot_iff _).mp hLb
        have hNb : boolComp N b ≠ ⊥ := fun hNb0 ↦ hu0 <| by
          have huK : boolIncl b u ∈ (K false).prod (K true) := hLK huL
          cases b <;> simpa [boolIncl, K, hNb0] using huK
        obtain ⟨x, hxLN, hx0⟩ := (Submodule.ne_bot_iff _).mp (rat_submodule_inf_ne_bot hLb hNb)
        have hmem : boolIncl b x ∈ L.toSubmodule ⊓ N.toSubmodule := ⟨hxLN.1, hxLN.2⟩
        rw [hLN, Submodule.mem_bot] at hmem
        exact hx0 <| by
          simpa only [boolProj_boolIncl_self, map_zero] using congrArg (boolProj b) hmem
      apply Subcomodule.toSubmodule_eq_bot.mp
      rw [subcomodule_toSubmodule_eq_prod L, hLb_bot false, hLb_bot true]; ext ⟨_, _⟩; simp
  hasCM2 A K hK := fun ⟨eAK⟩ ↦ by
    obtain ⟨K', hKK'⟩ := hK
    have hAb_eq (b : Bool) : boolComp A b = boolComp K b := by
      let φ := boolCompEquivOfEquiv eAK b
      rcases rat_submodule_eq_bot_or_top_of_isCompl (isCompl_boolComp_of_isCompl hKK' b) with h | h
      · rw [h, eq_bot_iff]; intro q hq
        have h0 : φ ⟨q, hq⟩ = 0 := Subtype.ext (by simpa [h] using (φ ⟨q, hq⟩).2)
        exact congrArg Subtype.val (φ.injective (h0.trans (map_zero φ).symm))
      · rw [h]; exact rat_submodule_eq_top_of_equiv ((LinearEquiv.ofTop _ h).symm.trans φ.symm)
    have hAK_eq : A = K := Subcomodule.ext fun z ↦ by
      rw [← Subcomodule.mem_toSubmodule, ← Subcomodule.mem_toSubmodule,
        subcomodule_toSubmodule_eq_prod A, subcomodule_toSubmodule_eq_prod K,
        hAb_eq false, hAb_eq true]
    exact hAK_eq ▸ ⟨K', hKK'⟩

private noncomputable def boolDualIdem (b : Bool) : WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ) :=
  WithConv.toConv (Comodule.monoidCoeff ℤ Bool b)

private theorem ofConv_mul_boolDualIdem (γ : WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ)) (b : Bool)
    (c : MonoidAlgebra ℤ Bool) :
    (γ * boolDualIdem b).ofConv c = c.coeff b * γ.ofConv (MonoidAlgebra.single b 1) := by
  rw [LinearMap.convMul_eq_comp_tensorComponent, LinearMap.comp_apply, LinearMap.comp_apply,
    boolDualIdem, WithConv.ofConv_toConv, Comodule.tensorComponent_monoidCoeff_comul, map_smul,
    smul_eq_mul]

private theorem boolDualIdem_ne_zero (b : Bool) : boolDualIdem b ≠ 0 := fun h0 ↦ by
  have h := LinearMap.congr_fun (congrArg WithConv.ofConv h0) (MonoidAlgebra.single b 1)
  simp [boolDualIdem] at h

private theorem convolutionAction_mul_boolDualIdem (γ : WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ))
    (b : Bool) (x : ℚ × ℚ) :
    Comodule.convolutionAction (R := ℤ) (C := MonoidAlgebra ℤ Bool) (M := ℚ × ℚ)
        (γ * boolDualIdem b) x =
      γ.ofConv (MonoidAlgebra.single b 1) • boolIncl b (boolProj b x) := by
  rw [Comodule.convolutionAction_apply, coact_ratProdBoolComodule_apply, map_add,
    LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul,
    ofConv_mul_boolDualIdem, ofConv_mul_boolDualIdem]
  cases b <;> simp [boolIncl, boolProj]

/-- `ℚ × ℚ` over `MonoidAlgebra ℤ Bool` is **left `C*`-nonsingular** (`IsConvNonsingular`). -/
theorem isConvNonsingular_rat_prod_bool :
    IsConvNonsingular ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) where
  eq_zero_of_isEssential_annihilator x I hI hAnn := by
    have hcoord (b : Bool) : boolProj b x = 0 := by
      obtain ⟨γ, hγI, hγ0⟩ :=
        TauCeti.isEssential_iff_forall_exists_smul.mp hI (boolDualIdem b) (boolDualIdem_ne_zero b)
      have hn : γ.ofConv (MonoidAlgebra.single b 1) ≠ 0 := fun h0 ↦ hγ0 <|
        WithConv.ext <| LinearMap.ext fun c ↦ by
          rw [smul_eq_mul, ofConv_mul_boolDualIdem, h0, mul_zero, WithConv.ofConv_zero,
            LinearMap.zero_apply]
      have hproj := congrArg (boolProj b) (hAnn (γ • boolDualIdem b) hγI)
      rw [smul_eq_mul, convolutionAction_mul_boolDualIdem, map_smul, boolProj_boolIncl_self,
        map_zero] at hproj
      exact (smul_eq_zero.mp hproj).resolve_left hn
    exact Prod.ext (hcoord false) (hcoord true)

/-- **Non-degenerate intended-domain witness**: `ℚ × ℚ` over the rank-2 flat `ℤ`-coalgebra
`MonoidAlgebra ℤ Bool` is a clean right comodule via `isCleanComodule_of_isContinuousComodule`. -/
theorem isCleanComodule_rat_prod_bool : IsCleanComodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) := by
  let _ := isContinuousComodule_rat_prod_bool
  let _ := isConvNonsingular_rat_prod_bool
  exact isCleanComodule_of_isContinuousComodule

/-- **Nonzero left-ideal annihilator counterexample**: on the continuous, left `C*`-nonsingular,
clean comodule `ℚ × ℚ` over `MonoidAlgebra ℤ Bool`, the nonzero vector `(1, 0)` is annihilated by
the **nonzero** (non-essential) principal left ideal generated by `δ_true ∈ C*`. -/
theorem exists_nonzero_leftIdeal_annihilator_rat_prod_bool :
    ∃ (m : ℚ × ℚ) (I : Submodule (WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ))
        (WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ))),
      m ≠ 0 ∧ I ≠ ⊥ ∧
        ∀ α ∈ I, Comodule.convolutionAction
          (R := ℤ) (C := MonoidAlgebra ℤ Bool) (M := ℚ × ℚ) α m = 0 := by
  let I := Submodule.span (WithConv (MonoidAlgebra ℤ Bool →ₗ[ℤ] ℤ)) {boolDualIdem true}
  have hI_ne : I ≠ ⊥ := (Submodule.ne_bot_iff I).mpr
    ⟨boolDualIdem true, Submodule.subset_span (Set.mem_singleton _), boolDualIdem_ne_zero true⟩
  refine ⟨(1, 0), I, fun h ↦ one_ne_zero (congrArg Prod.fst h), hI_ne, fun α hα ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := Submodule.mem_span_singleton.mp hα
  rw [smul_eq_mul, convolutionAction_mul_boolDualIdem]
  simp only [boolProj, ↓reduceIte, LinearMap.snd_apply, map_zero, smul_zero]

/-- **Non-degenerate positive witness for Theorem 1(C)**: on the non-semisimple continuous
comodule `ℚ × ℚ` over `MonoidAlgebra ℤ Bool`, the coordinate subcomodules `W₁ = ℚ × {0}` and
`W₂ = {0} × ℚ` are nontrivial and disjoint, and `f(x, y) = (x, 0)` admits a clean decomposition
`f = u + e` with `e|_{W₁} = 0`, `e|_{W₂} = id`, `u|_{W₁} = f`, and `u|_{W₂} = -(1 - f)`. -/
theorem exists_clean_decomposition_rat_prod_bool :
    ∃ (W₁ W₂ : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
      (f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)),
      W₁ ≠ ⊥ ∧ W₂ ≠ ⊥ ∧ Disjoint W₁ W₂ ∧
        ∃ u e : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ),
          IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
          (∀ w₁ ∈ W₁, e w₁ = 0) ∧ (∀ w₂ ∈ W₂, e w₂ = w₂) ∧
          (∀ w₁ ∈ W₁, u w₁ = f w₁) ∧ (∀ w₂ ∈ W₂, u w₂ = -(1 - f) w₂) := by
  let W₁ := prodSubcomodule ⊤ ⊥
  let W₂ := prodSubcomodule ⊥ ⊤
  let f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) :=
    { toLinearMap := (LinearMap.inl ℤ ℚ ℚ).comp (LinearMap.fst ℤ ℚ ℚ)
      map_coact := LinearMap.ext fun ⟨x, y⟩ ↦ by
        simp [TensorProduct.map_tmul] }
  have hW₁_ne : W₁ ≠ ⊥ := Subcomodule.ne_bot_iff.mpr
    ⟨(1, 0), ⟨Submodule.mem_top, rfl⟩, fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩
  have hW₂_ne : W₂ ≠ ⊥ := Subcomodule.ne_bot_iff.mpr
    ⟨(0, 1), ⟨rfl, Submodule.mem_top⟩, fun h ↦ one_ne_zero (congrArg Prod.snd h)⟩
  have hDisj : Disjoint W₁ W₂ := disjoint_iff.mpr <| eq_bot_iff.mpr fun ⟨x, y⟩ hxy ↦ by
    obtain ⟨⟨_, hy0⟩, ⟨hx0, _⟩⟩ := Subcomodule.mem_inf.mp hxy
    exact Subcomodule.mem_bot.mpr (Prod.ext hx0 hy0)
  have hInv₁ : IsInvariant f W₁ := isInvariant_iff.mpr fun ⟨x, _⟩ _ ↦ ⟨Submodule.mem_top, rfl⟩
  have hInv₂ : IsInvariant (1 - f) W₂ := isInvariant_iff.mpr fun ⟨x, y⟩ ⟨hx, _⟩ ↦ by
    have hx0 : x = 0 := hx
    rw [Comodule.End.sub_apply, Comodule.End.one_apply]
    change (x - x, y - 0) ∈ W₂
    rw [hx0, sub_self, sub_zero]
    exact ⟨rfl, Submodule.mem_top⟩
  have hu₁ : IsUnit (restrict f hInv₁) := Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun ⟨⟨x₁, y₁⟩, _, hy₁⟩ ⟨⟨x₂, y₂⟩, _, hy₂⟩ h12 ↦ Subtype.ext <| by
        have hx12 : x₁ = x₂ := by
          have := congrArg (fun z : W₁ ↦ z.1.1) h12
          simpa [f] using this
        have hy10 : y₁ = 0 := hy₁; have hy20 : y₂ = 0 := hy₂
        exact Prod.ext hx12 (hy10.trans hy20.symm),
      fun ⟨⟨x, y⟩, _, hy⟩ ↦ ⟨⟨(x, 0), Submodule.mem_top, rfl⟩, Subtype.ext <| by
        have hy0 : y = 0 := hy
        ext <;> simp [f, hy0]⟩⟩
  have hu₂ : IsUnit (restrict (1 - f) hInv₂) := Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun ⟨⟨x₁, y₁⟩, hx₁, _⟩ ⟨⟨x₂, y₂⟩, hx₂, _⟩ h12 ↦ Subtype.ext <| by
        have hy12 : y₁ = y₂ := by
          have := congrArg (fun z : W₂ ↦ z.1.2) h12
          simpa [f] using this
        have hx10 : x₁ = 0 := hx₁; have hx20 : x₂ = 0 := hx₂
        exact Prod.ext (hx10.trans hx20.symm) hy12,
      fun ⟨⟨x, y⟩, hx, _⟩ ↦ ⟨⟨(0, y), rfl, Submodule.mem_top⟩, Subtype.ext <| by
        have hx0 : x = 0 := hx
        ext <;> simp [f, hx0]⟩⟩
  let _ := isContinuousComodule_rat_prod_bool
  let _ := isConvNonsingular_rat_prod_bool
  exact ⟨W₁, W₂, f, hW₁_ne, hW₂_ne, hDisj,
    exists_clean_decomposition_zero_on_id_on (Or.inr ⟨isContinuousComodule_rat_prod_bool,
      isConvNonsingular_rat_prod_bool⟩) f hDisj hInv₁ hu₁ hInv₂ hu₂⟩

private noncomputable def diagEnd (a b : ℚ) :
    Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) where
  toLinearMap :=
    { toFun := fun x ↦ (a * x.1, b * x.2)
      map_add' := fun x y ↦ by ext <;> simp [mul_add]
      map_smul' := fun r x ↦ by ext <;> (simp [zsmul_eq_mul]; ring) }
  map_coact := LinearMap.ext fun ⟨x, y⟩ ↦ by
    simp [TensorProduct.map_tmul]

@[simp] private theorem diagEnd_apply (a b : ℚ) (x : ℚ × ℚ) :
    diagEnd a b x = (a * x.1, b * x.2) := rfl

private noncomputable def intSubmoduleRat : Submodule ℤ ℚ :=
  Submodule.span ℤ {(1 : ℚ)}

private theorem mem_intSubmoduleRat_iff {q : ℚ} :
    q ∈ intSubmoduleRat ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [intSubmoduleRat, Submodule.mem_span_singleton]
  simp only [zsmul_eq_mul, mul_one]

private theorem one_half_notMem_intSubmoduleRat : (1 / 2 : ℚ) ∉ intSubmoduleRat := by
  intro h
  obtain ⟨n, hn⟩ := mem_intSubmoduleRat_iff.mp h
  have h2n : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_ofNat, hn]; norm_num
  have h2n1 : 2 * n = 1 := Int.cast_injective h2n
  omega

private noncomputable def intProdIntSubcomodule :
    Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) :=
  prodSubcomodule intSubmoduleRat intSubmoduleRat

private theorem mem_intProdIntSubcomodule_iff {x : ℚ × ℚ} :
    x ∈ intProdIntSubcomodule ↔ x.1 ∈ intSubmoduleRat ∧ x.2 ∈ intSubmoduleRat :=
  Iff.rfl

private theorem intProdIntSubcomodule_ne_bot : intProdIntSubcomodule ≠ ⊥ :=
  Subcomodule.ne_bot_iff.mpr ⟨(1, 1),
    ⟨mem_intSubmoduleRat_iff.mpr ⟨1, by norm_num⟩,
      mem_intSubmoduleRat_iff.mpr ⟨1, by norm_num⟩⟩,
    fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩

private theorem intProdIntSubcomodule_ne_top : intProdIntSubcomodule ≠ ⊤ := fun htop ↦
  one_half_notMem_intSubmoduleRat
    ((mem_intProdIntSubcomodule_iff.mp (htop ▸ Subcomodule.mem_top ((1 / 2 : ℚ), (0 : ℚ)))).1)

private theorem intProdIntSubcomodule_isEssential : intProdIntSubcomodule.IsEssential := by
  rw [Subcomodule.isEssential_iff_inf_eq_bot]
  intro L hLW
  by_contra hL0
  obtain ⟨⟨x, y⟩, hxyL, hxy0⟩ := Subcomodule.ne_bot_iff.mp hL0
  have hxy_split : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy0 (Prod.ext h.1 h.2)
  rcases hxy_split with hx0 | hy0
  · have hxL : (x, (0 : ℚ)) ∈ L := by
      simpa [weightProj_ratProdBool, boolIncl, boolProj] using
        Comodule.weightProj_mem_subcomodule L false hxyL
    have hnumL : ((x.num : ℚ), (0 : ℚ)) ∈ L := by
      have hsmul : (x.den : ℤ) • (x, (0 : ℚ)) = ((x.num : ℚ), (0 : ℚ)) := by
        ext
        · change (x.den : ℤ) • x = (x.num : ℚ)
          rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
        · simp
      exact hsmul ▸ L.toSubmodule.smul_mem (x.den : ℤ) hxL
    have hnumW : ((x.num : ℚ), (0 : ℚ)) ∈ intProdIntSubcomodule :=
      ⟨mem_intSubmoduleRat_iff.mpr ⟨x.num, rfl⟩, zero_mem _⟩
    have hbot : ((x.num : ℚ), (0 : ℚ)) = 0 :=
      Subcomodule.mem_bot.mp (hLW ▸ Subcomodule.mem_inf.mpr ⟨hnumL, hnumW⟩)
    exact (Rat.num_ne_zero.mpr hx0)
      (Int.cast_injective (α := ℚ) (congrArg Prod.fst hbot))
  · have hyL : ((0 : ℚ), y) ∈ L := by
      simpa [weightProj_ratProdBool, boolIncl, boolProj] using
        Comodule.weightProj_mem_subcomodule L true hxyL
    have hnumL : ((0 : ℚ), (y.num : ℚ)) ∈ L := by
      have hsmul : (y.den : ℤ) • ((0 : ℚ), y) = ((0 : ℚ), (y.num : ℚ)) := by
        ext
        · simp
        · change (y.den : ℤ) • y = (y.num : ℚ)
          rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
      exact hsmul ▸ L.toSubmodule.smul_mem (y.den : ℤ) hyL
    have hnumW : ((0 : ℚ), (y.num : ℚ)) ∈ intProdIntSubcomodule :=
      ⟨zero_mem _, mem_intSubmoduleRat_iff.mpr ⟨y.num, rfl⟩⟩
    have hbot : ((0 : ℚ), (y.num : ℚ)) = 0 :=
      Subcomodule.mem_bot.mp (hLW ▸ Subcomodule.mem_inf.mpr ⟨hnumL, hnumW⟩)
    exact (Rat.num_ne_zero.mpr hy0)
      (Int.cast_injective (α := ℚ) (congrArg Prod.snd hbot))

private theorem isInvariant_diagEnd_intProdInt (a b : ℤ) :
    IsInvariant (diagEnd (a : ℚ) (b : ℚ)) intProdIntSubcomodule := by
  rw [isInvariant_iff]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨m, rfl⟩ := mem_intSubmoduleRat_iff.mp hx
  obtain ⟨n, rfl⟩ := mem_intSubmoduleRat_iff.mp hy
  exact ⟨mem_intSubmoduleRat_iff.mpr ⟨a * m, by push_cast; rfl⟩,
    mem_intSubmoduleRat_iff.mpr ⟨b * n, by push_cast; rfl⟩⟩

private noncomputable def projSndIntProdInt :
    Comodule.End ℤ (MonoidAlgebra ℤ Bool) intProdIntSubcomodule :=
  restrict (diagEnd (0 : ℤ) (1 : ℤ)) (isInvariant_diagEnd_intProdInt 0 1)

private theorem isIdempotentElem_projSndIntProdInt : IsIdempotentElem projSndIntProdInt := by
  ext ⟨⟨x, y⟩, _⟩
  · simp [projSndIntProdInt, coe_restrict_apply]
  · simp [projSndIntProdInt, coe_restrict_apply]

private theorem projSndIntProdInt_ne_zero : projSndIntProdInt ≠ 0 := fun h0 ↦ by
  have hval := congrArg
    (fun g : Comodule.End ℤ (MonoidAlgebra ℤ Bool) intProdIntSubcomodule ↦
      (g ⟨(0, 1), zero_mem _, mem_intSubmoduleRat_iff.mpr ⟨1, by norm_num⟩⟩ : ℚ × ℚ).2) h0
  simp [projSndIntProdInt, coe_restrict_apply] at hval

private theorem projSndIntProdInt_ne_one : projSndIntProdInt ≠ 1 := fun h1 ↦ by
  have hval := congrArg
    (fun g : Comodule.End ℤ (MonoidAlgebra ℤ Bool) intProdIntSubcomodule ↦
      (g ⟨(1, 0), mem_intSubmoduleRat_iff.mpr ⟨1, by norm_num⟩, zero_mem _⟩ : ℚ × ℚ).1) h1
  simp [projSndIntProdInt, coe_restrict_apply] at hval

/-- **Non-degenerate idempotent-extension witness for Lemma 4**: on the
continuous comodule `ℚ × ℚ` over `MonoidAlgebra ℤ Bool`, `W = ℤ × ℤ` is a proper nontrivial
subcomodule (`W ≠ ⊥`, `W ≠ ⊤`) and `e(x, y) = (0, y)` is a nontrivial idempotent
(`e ≠ 0`, `e ≠ 1`) in `Comodule.End ℤ (MonoidAlgebra ℤ Bool) W` that extends to an idempotent
`e' : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)`. -/
theorem exists_isIdempotentElem_extension_witness_rat_prod_bool :
    ∃ (W : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
      (e : Comodule.End ℤ (MonoidAlgebra ℤ Bool) W),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧
        ∃ e' : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ),
          IsIdempotentElem e' ∧ e'.comp W.subtype = W.subtype.comp e ∧
          ∀ w : W, e' w.1 = (e w).1 := by
  let _ := isContinuousComodule_rat_prod_bool
  exact ⟨intProdIntSubcomodule, projSndIntProdInt, intProdIntSubcomodule_ne_bot,
    intProdIntSubcomodule_ne_top, isIdempotentElem_projSndIntProdInt,
    projSndIntProdInt_ne_zero, projSndIntProdInt_ne_one,
    exists_isIdempotentElem_extension intProdIntSubcomodule isIdempotentElem_projSndIntProdInt⟩

/-- **Essential-monomorphism lifting witness for Proposition 2**: on
`ℚ × ℚ` over `MonoidAlgebra ℤ Bool`, `W = ℤ × ℤ` is an essential proper subcomodule
(`W.IsEssential`, `W ≠ ⊤`), `f(x, y) = (2x, 3y)` preserves `W`, and for `e(x, y) = (0, y)` on `W`,
`restrict f hfW - e` is an essential monomorphism that is not surjective (`image = 2ℤ × 2ℤ ≠ W`),
yet `e` lifts to an idempotent `e'` on `ℚ × ℚ` with `IsUnit (f - e')`. -/
theorem exists_isIdempotentElem_extension_isEssentialMono_witness_rat_prod_bool :
    ∃ (W : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
      (f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ))
      (hfW : IsInvariant f W)
      (e : Comodule.End ℤ (MonoidAlgebra ℤ Bool) W),
      W.IsEssential ∧ W ≠ ⊤ ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 ∧
        IsEssentialMono (restrict f hfW - e) ∧ ¬ Function.Surjective (restrict f hfW - e) ∧
        ∃ e' : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ),
          IsIdempotentElem e' ∧ e'.comp W.subtype = W.subtype.comp e ∧
          (∀ w : W, e' w.1 = (e w).1) ∧ IsEssentialMono (f - e') ∧ IsUnit (f - e') := by
  let f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) := diagEnd (2 : ℤ) (3 : ℤ)
  have hfW : IsInvariant f intProdIntSubcomodule := isInvariant_diagEnd_intProdInt 2 3
  let g : Comodule.End ℤ (MonoidAlgebra ℤ Bool) intProdIntSubcomodule :=
    restrict f hfW - projSndIntProdInt
  have hg_apply : ∀ w : intProdIntSubcomodule, g w = (2 : ℤ) • w := fun w ↦ by
    apply Subtype.ext
    dsimp only [g]
    rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply]
    ext
    · change (f w.1).1 - (projSndIntProdInt w : ℚ × ℚ).1 = ((2 : ℤ) • w.1).1
      dsimp only [projSndIntProdInt]
      rw [coe_restrict_apply]
      simp [f, diagEnd_apply, zsmul_eq_mul]
    · change (f w.1).2 - (projSndIntProdInt w : ℚ × ℚ).2 = ((2 : ℤ) • w.1).2
      dsimp only [projSndIntProdInt]
      rw [coe_restrict_apply]
      simp [f, diagEnd_apply, zsmul_eq_mul]
      ring
  have hg_inj : Function.Injective g := fun w₁ w₂ h12 ↦ by
    rw [hg_apply w₁, hg_apply w₂] at h12
    apply Subtype.ext
    ext
    · have h1 := congrArg (fun z : intProdIntSubcomodule ↦ z.1.1) h12
      change (2 : ℤ) • w₁.1.1 = (2 : ℤ) • w₂.1.1 at h1
      rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_ofNat] at h1
      linarith
    · have h2 := congrArg (fun z : intProdIntSubcomodule ↦ z.1.2) h12
      change (2 : ℤ) • w₁.1.2 = (2 : ℤ) • w₂.1.2 at h2
      rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_ofNat] at h2
      linarith
  have hg_ess : g.range.IsEssential := by
    rw [Subcomodule.isEssential_iff_inf_eq_bot]
    intro L hLg
    by_contra hL0
    obtain ⟨w, hwL, hw0⟩ := Subcomodule.ne_bot_iff.mp hL0
    have h2wL : (2 : ℤ) • w ∈ L := L.toSubmodule.smul_mem 2 hwL
    have h2wR : (2 : ℤ) • w ∈ g.range :=
      Comodule.Hom.mem_range.mpr ⟨w, hg_apply w⟩
    have h2w0 : (2 : ℤ) • w = 0 :=
      Subcomodule.mem_bot.mp (hLg ▸ Subcomodule.mem_inf.mpr ⟨h2wL, h2wR⟩)
    exact hw0 (hg_inj ((hg_apply w).trans (h2w0.trans (map_zero g).symm)))
  have hg_nsurj : ¬ Function.Surjective g := fun hsurj ↦ by
    let w₀ : intProdIntSubcomodule :=
      ⟨(1, 0), mem_intSubmoduleRat_iff.mpr ⟨1, by norm_num⟩, zero_mem _⟩
    obtain ⟨w, hw⟩ := hsurj w₀
    obtain ⟨n, hn⟩ := mem_intSubmoduleRat_iff.mp w.2.1
    have h1 : (2 : ℤ) • w.1.1 = 1 :=
      congrArg (fun z : intProdIntSubcomodule ↦ z.1.1) ((hg_apply w).symm.trans hw)
    rw [zsmul_eq_mul, Int.cast_ofNat, ← hn] at h1
    have h2n : 2 * n = 1 := Int.cast_injective (α := ℚ) (by push_cast; exact h1)
    omega
  have hmono : IsEssentialMono g := isEssentialMono_iff.mpr ⟨hg_inj, hg_ess⟩
  let _ := isContinuousComodule_rat_prod_bool
  obtain ⟨e', he', hcomp, he'_apply, hmono'⟩ :=
    exists_isIdempotentElem_extension_isEssentialMono_sub
      intProdIntSubcomodule_isEssential hfW isIdempotentElem_projSndIntProdInt hmono
  have hu' : IsUnit (f - e') :=
    isUnit_iff_isEssentialMono_of_isEssentiallyCoHopfian.mpr hmono'
  exact ⟨intProdIntSubcomodule, f, hfW, projSndIntProdInt, intProdIntSubcomodule_isEssential,
    intProdIntSubcomodule_ne_top, isIdempotentElem_projSndIntProdInt,
    projSndIntProdInt_ne_zero, projSndIntProdInt_ne_one, hmono, hg_nsurj,
    ⟨e', he', hcomp, he'_apply, hmono', hu'⟩⟩

/-- **Non-degenerate clean-pair extension witness for Theorem 1(B)**: on the
continuous left `C*`-nonsingular comodule `ℚ × ℚ` over `MonoidAlgebra ℤ Bool`, for
`f(x, y) = (2x, 3y)` the clean pair `p₀ = (ℚ × {0}, id)` satisfies `p₀.subcomodule ≠ ⊥`,
`p₀.subcomodule ≠ ⊤`, and `p₀.idem ≠ 0` (since `f|_{ℚ × {0}} - id = id` is a unit), and
extends via `CleanPair.exists_clean_extension` to a clean decomposition `f = e + u`. -/
theorem exists_clean_extension_nontrivial_pair_rat_prod_bool :
    ∃ (f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ)) (p₀ : CleanPair f),
      p₀.subcomodule ≠ ⊥ ∧ p₀.subcomodule ≠ ⊤ ∧ p₀.idem ≠ 0 ∧
        ∃ e u : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ),
          IsIdempotentElem e ∧ IsUnit u ∧ f = e + u ∧
          ∀ w : p₀.subcomodule, e w.1 = (p₀.idem w).1 := by
  let f : Comodule.End ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) := diagEnd (2 : ℤ) (3 : ℤ)
  let W₁ : Subcomodule ℤ (MonoidAlgebra ℤ Bool) (ℚ × ℚ) := prodSubcomodule ⊤ ⊥
  have hW₁_ne_bot : W₁ ≠ ⊥ := Subcomodule.ne_bot_iff.mpr
    ⟨(1, 0), ⟨Submodule.mem_top, rfl⟩, fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩
  have hW₁_ne_top : W₁ ≠ ⊤ := fun htop ↦
    one_ne_zero ((htop ▸ Subcomodule.mem_top ((0 : ℚ), (1 : ℚ))).2)
  have hfW₁ : IsInvariant f W₁ := isInvariant_iff.mpr fun ⟨x, y⟩ ⟨_, hy⟩ ↦ by
    have hy0 : y = 0 := hy
    exact ⟨Submodule.mem_top, by simp [f, hy0]⟩
  have hsub_unit : IsUnit (restrict f hfW₁ - (1 : Comodule.End ℤ (MonoidAlgebra ℤ Bool) W₁)) := by
    have h1 : restrict f hfW₁ - (1 : Comodule.End ℤ (MonoidAlgebra ℤ Bool) W₁) = 1 := by
      ext ⟨⟨x, y⟩, _, hy⟩
      · rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
          Comodule.End.one_apply]
        change (f (x, y)).1 - (x, y).1 = x
        simp [f, diagEnd_apply]; ring
      · have hy0 : y = 0 := hy
        rw [Comodule.End.sub_apply, AddSubgroupClass.coe_sub, coe_restrict_apply,
          Comodule.End.one_apply]
        change (f (x, y)).2 - (x, y).2 = y
        simp [f, diagEnd_apply, hy0]
    rw [h1]
    exact isUnit_one
  let p₀ : CleanPair f :=
    { subcomodule := W₁
      idem := 1
      isInvariant := hfW₁
      isIdempotent := IsIdempotentElem.one
      isUnit_sub := hsub_unit }
  have hp₀_idem : p₀.idem ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun g : Comodule.End ℤ (MonoidAlgebra ℤ Bool) W₁ ↦
      (g ⟨(1, 0), Submodule.mem_top, rfl⟩ : ℚ × ℚ).1) h0
    simp [p₀] at hval
  exact ⟨f, p₀, hW₁_ne_bot, hW₁_ne_top, hp₀_idem,
    p₀.exists_clean_extension (Or.inr ⟨isContinuousComodule_rat_prod_bool,
      isConvNonsingular_rat_prod_bool⟩)⟩

end RatProdBoolWitness

/-! ### 3. Counterexamples to the Literal Unit-Restriction Clause in Theorem 1(C) -/

section TheoremOneCCounterexamples

private theorem isCompletelyReducible_rat_self : Comodule.IsCompletelyReducible ℚ ℚ ℚ :=
  Comodule.IsCompletelyReducible.of_exists_isCompl fun W ↦
    let ⟨Q, hQ⟩ := Submodule.exists_isCompl W.toSubmodule
    ⟨Subcomodule.selfCoalgOrderIso.symm Q, hQ⟩

private theorem isUnit_restrict_bot (g : Comodule.End ℚ ℚ ℚ) :
    IsUnit (restrict g (isInvariant_bot g)) :=
  Comodule.End.isUnit_iff_bijective.mpr
    ⟨fun x y _ ↦ Subtype.ext ((Subcomodule.mem_bot.mp x.2).trans (Subcomodule.mem_bot.mp y.2).symm),
      fun y ↦ ⟨0, Subtype.ext <| by
        rw [map_zero, ZeroMemClass.coe_zero, Subcomodule.mem_bot.mp y.2]⟩⟩

private theorem isUnit_one_restrict_top :
    IsUnit (restrict (1 : Comodule.End ℚ ℚ ℚ) (isInvariant_top 1)) := by
  have h1 : restrict (1 : Comodule.End ℚ ℚ ℚ) (isInvariant_top 1) = 1 := by
    ext x; rw [coe_restrict_apply, Comodule.End.one_apply, Comodule.End.one_apply]
  exact h1 ▸ isUnit_one

/-- **Counterexample to unit-zero restriction on `W₁`**: on the simple self-comodule `(ℚ, ℚ, ℚ)`
with `f = 1`, `W₁ = ⊤`, and `W₂ = ⊥`, all hypotheses hold, yet no clean decomposition `f = u + e`
in `Comodule.End ℚ ℚ ℚ` has the unit `u` restricting to `0` on `W₁`. -/
theorem not_exists_clean_isUnit_zero_on_first_rat :
    let f : Comodule.End ℚ ℚ ℚ := 1
    let W₁ : Subcomodule ℚ ℚ ℚ := ⊤
    let W₂ : Subcomodule ℚ ℚ ℚ := ⊥
    Comodule.IsCompletelyReducible ℚ ℚ ℚ ∧ Comodule.IsContinuousComodule ℚ ℚ ℚ ∧
      IsConvNonsingular ℚ ℚ ℚ ∧ Disjoint W₁ W₂ ∧
      IsUnit (restrict f (isInvariant_top f)) ∧
      IsUnit (restrict (1 - f) (isInvariant_bot (1 - f))) ∧
      ¬ ∃ u e : Comodule.End ℚ ℚ ℚ, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
        ∀ w₁ ∈ W₁, u w₁ = 0 := by
  refine ⟨isCompletelyReducible_rat_self, isCompletelyReducible_rat_self.isContinuousComodule,
    isConvNonsingular_self_of_isTorsionFree, disjoint_bot_right, isUnit_one_restrict_top,
    isUnit_restrict_bot _, ?_⟩
  rintro ⟨u, _, hu, _, _, hu0⟩
  exact one_ne_zero ((Comodule.End.isUnit_iff_bijective.mp hu).1
    ((hu0 1 (Subcomodule.mem_top 1)).trans (map_zero u).symm))

/-- **Counterexample to unit-identity restriction on `W₂`**: on the simple self-comodule
`(ℚ, ℚ, ℚ)` with `f = 0`, `W₁ = ⊥`, and `W₂ = ⊤`, all hypotheses hold, yet no clean decomposition
`f = u + e` in `Comodule.End ℚ ℚ ℚ` has the unit `u` restricting to the identity on `W₂`. -/
theorem not_exists_clean_isUnit_id_on_second_rat :
    let f : Comodule.End ℚ ℚ ℚ := 0
    let W₁ : Subcomodule ℚ ℚ ℚ := ⊥
    let W₂ : Subcomodule ℚ ℚ ℚ := ⊤
    Comodule.IsCompletelyReducible ℚ ℚ ℚ ∧ Comodule.IsContinuousComodule ℚ ℚ ℚ ∧
      IsConvNonsingular ℚ ℚ ℚ ∧ Disjoint W₁ W₂ ∧
      IsUnit (restrict f (isInvariant_bot f)) ∧
      IsUnit (restrict (1 - f) (isInvariant_top (1 - f))) ∧
      ¬ ∃ u e : Comodule.End ℚ ℚ ℚ, IsUnit u ∧ IsIdempotentElem e ∧ f = u + e ∧
        ∀ w₂ ∈ W₂, u w₂ = w₂ := by
  have h10 : restrict (1 - (0 : Comodule.End ℚ ℚ ℚ)) (isInvariant_top (1 - 0)) = 1 := by
    ext x; rw [coe_restrict_apply, sub_zero, Comodule.End.one_apply, Comodule.End.one_apply]
  refine ⟨isCompletelyReducible_rat_self, isCompletelyReducible_rat_self.isContinuousComodule,
    isConvNonsingular_self_of_isTorsionFree, disjoint_bot_left, isUnit_restrict_bot _,
    h10 ▸ isUnit_one, ?_⟩
  rintro ⟨u, e, _, he, hf, huid⟩
  have hu1 : u = 1 := Comodule.Hom.ext fun x ↦ huid x (Subcomodule.mem_top x)
  have he_neg1 : e = -1 := eq_neg_of_add_eq_zero_right (hu1 ▸ hf.symm)
  have heq := he.eq; rw [he_neg1, neg_mul_neg, one_mul] at heq
  have hval := Comodule.Hom.ext_iff.mp heq (1 : ℚ)
  rw [Comodule.End.one_apply, Comodule.End.neg_apply, Comodule.End.one_apply] at hval
  norm_num at hval

end TheoremOneCCounterexamples

/-! ### 4. Quasi-Continuous Left `ℤ*`-Nonsingular Non-Clean Counterexample -/

section QuasiContinuousCounterexample

/-- **Quasi-continuous non-clean counterexample**: `ℤ` as a regular right `ℤ`-comodule is
quasi-continuous and left `ℤ*`-nonsingular, yet not clean (`¬ IsCleanComodule ℤ ℤ ℤ`), showing
that continuousness cannot be weakened to quasi-continuousness in the cleanness criterion for
left `C*`-nonsingular comodules. -/
theorem isQuasiContinuousComodule_int_not_isCleanComodule :
    Comodule.IsQuasiContinuousComodule ℤ ℤ ℤ ∧ IsConvNonsingular ℤ ℤ ℤ ∧
      ¬ IsCleanComodule ℤ ℤ ℤ :=
  ⟨Comodule.isQuasiContinuousComodule_int, isConvNonsingular_int, not_isCleanComodule_int⟩

end QuasiContinuousCounterexample

/-! ### 5. Completely Reducible Non-Simple Witness over `MonoidAlgebra ℚ Bool` -/

section RatProdBoolFieldWitness

/-- The `Bool`-graded right `MonoidAlgebra ℚ Bool`-comodule structure on `ℚ × ℚ`, with coaction
`(q₁, q₂) ↦ (q₁, 0) ⊗ₜ single false 1 + (0, q₂) ⊗ₜ single true 1`. -/
@[instance_reducible]
noncomputable def ratProdBoolFieldComodule : Comodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ) where
  coact :=
    ((TensorProduct.mk ℚ (ℚ × ℚ) (MonoidAlgebra ℚ Bool)).flip
        (MonoidAlgebra.single false 1)).comp
      ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)) +
    ((TensorProduct.mk ℚ (ℚ × ℚ) (MonoidAlgebra ℚ Bool)).flip
        (MonoidAlgebra.single true 1)).comp
      ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ))
  coassoc := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [TensorProduct.assoc_tmul, Prod.mk_zero_zero]
  lTensor_counit_comp_coact := LinearMap.ext fun ⟨_, _⟩ ↦ by simp [← TensorProduct.add_tmul]

attribute [local instance] ratProdBoolFieldComodule

/-- Explicit coaction formula for `Papers.arxiv_2204_03220.ratProdBoolFieldComodule`. -/
@[simp, grind =] theorem coact_ratProdBoolFieldComodule_apply (x : ℚ × ℚ) :
    Comodule.coact (R := ℚ) (C := MonoidAlgebra ℚ Bool) x =
      (x.1, (0 : ℚ)) ⊗ₜ[ℚ] MonoidAlgebra.single false (1 : ℚ) +
        ((0 : ℚ), x.2) ⊗ₜ[ℚ] MonoidAlgebra.single true (1 : ℚ) := by rfl

private def boolFieldIncl (b : Bool) : ℚ →ₗ[ℚ] ℚ × ℚ :=
  if b then LinearMap.inr ℚ ℚ ℚ else LinearMap.inl ℚ ℚ ℚ

private def boolFieldProj (b : Bool) : ℚ × ℚ →ₗ[ℚ] ℚ :=
  if b then LinearMap.snd ℚ ℚ ℚ else LinearMap.fst ℚ ℚ ℚ

private theorem weightProj_ratProdBoolField (b : Bool) (x : ℚ × ℚ) :
    Comodule.weightProj ℚ Bool (ℚ × ℚ) b x = boolFieldIncl b (boolFieldProj b x) := by
  rw [Comodule.weightProj_apply, coact_ratProdBoolFieldComodule_apply, map_add,
    LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul,
    Comodule.monoidCoeff_apply, Comodule.monoidCoeff_apply]
  cases b <;> simp [boolFieldIncl, boolFieldProj]

private noncomputable def prodFieldSubcomodule (A₁ A₂ : Submodule ℚ ℚ) :
    Subcomodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ) where
  carrier := A₁.prod A₂
  coact_mem' x hx := ⟨(⟨(x.1, 0), hx.1, zero_mem A₂⟩ : A₁.prod A₂) ⊗ₜ[ℚ]
      MonoidAlgebra.single false (1 : ℚ) +
    (⟨(0, x.2), zero_mem A₁, hx.2⟩ : A₁.prod A₂) ⊗ₜ[ℚ] MonoidAlgebra.single true (1 : ℚ), by
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      coact_ratProdBoolFieldComodule_apply]
    rfl⟩

private noncomputable def boolFieldComp
    (N : Subcomodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ)) (b : Bool) : Submodule ℚ ℚ :=
  N.toSubmodule.comap (boolFieldIncl b)

private theorem boolFieldProj_mem_boolFieldComp
    {N : Subcomodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ)} (b : Bool) {x : ℚ × ℚ} (hx : x ∈ N) :
    boolFieldProj b x ∈ boolFieldComp N b := by
  have hw := Comodule.weightProj_mem_subcomodule N b hx
  rwa [weightProj_ratProdBoolField b x] at hw

private theorem subcomodule_field_toSubmodule_eq_prod
    (N : Subcomodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ)) :
    N.toSubmodule = (boolFieldComp N false).prod (boolFieldComp N true) := by
  ext ⟨q₁, q₂⟩; rw [Submodule.mem_prod]
  refine ⟨fun h ↦
      ⟨boolFieldProj_mem_boolFieldComp false h, boolFieldProj_mem_boolFieldComp true h⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hsum : boolFieldIncl false q₁ + boolFieldIncl true q₂ = (q₁, q₂) := by
    ext <;> simp [boolFieldIncl]
  exact hsum ▸ add_mem h₁ h₂

private theorem isCompl_prod_field_submodules {A₁ B₁ A₂ B₂ : Submodule ℚ ℚ}
    (h₁ : IsCompl A₁ B₁) (h₂ : IsCompl A₂ B₂) : IsCompl (A₁.prod A₂) (B₁.prod B₂) := by
  refine isCompl_iff.mpr ⟨Submodule.disjoint_def.mpr fun ⟨x₁, x₂⟩ hx hy ↦ Prod.ext
      (Submodule.disjoint_def.mp h₁.disjoint x₁ hx.1 hy.1)
      (Submodule.disjoint_def.mp h₂.disjoint x₂ hx.2 hy.2),
    codisjoint_iff.mpr <| eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ :=
    Submodule.mem_sup.mp (h₁.sup_eq_top ▸ Submodule.mem_top : x₁ ∈ A₁ ⊔ B₁)
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ :=
    Submodule.mem_sup.mp (h₂.sup_eq_top ▸ Submodule.mem_top : x₂ ∈ A₂ ⊔ B₂)
  exact Submodule.mem_sup.mpr ⟨(a₁, a₂), ⟨ha₁, ha₂⟩, (b₁, b₂), ⟨hb₁, hb₂⟩, rfl⟩

/-- `ℚ × ℚ` over `MonoidAlgebra ℚ Bool` is completely reducible: every subcomodule decomposes as
a product of `ℚ`-subspaces along the two `Bool` weights, each complemented over `ℚ`. -/
theorem isCompletelyReducible_rat_prod_bool_field :
    Comodule.IsCompletelyReducible ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ) :=
  Comodule.IsCompletelyReducible.of_exists_isCompl fun N ↦ by
    obtain ⟨B₁, hB₁⟩ := Submodule.exists_isCompl (boolFieldComp N false)
    obtain ⟨B₂, hB₂⟩ := Submodule.exists_isCompl (boolFieldComp N true)
    refine ⟨prodFieldSubcomodule B₁ B₂, ?_⟩
    rw [subcomodule_field_toSubmodule_eq_prod N]
    exact isCompl_prod_field_submodules hB₁ hB₂

/-- `ℚ × ℚ` over `MonoidAlgebra ℚ Bool` is non-simple: `ℚ × {0}` is a proper nontrivial
subcomodule (`W ≠ ⊥` and `W ≠ ⊤`). -/
theorem exists_proper_nontrivial_subcomodule_rat_prod_bool_field :
    ∃ W : Subcomodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ), W ≠ ⊥ ∧ W ≠ ⊤ :=
  ⟨prodFieldSubcomodule ⊤ ⊥,
    Subcomodule.ne_bot_iff.mpr
      ⟨(1, 0), ⟨Submodule.mem_top, rfl⟩, fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩,
    fun htop ↦ one_ne_zero ((htop ▸ Subcomodule.mem_top ((0 : ℚ), (1 : ℚ))).2)⟩

/-- **Non-simple 2D semisimple witness**: `ℚ × ℚ` over the rank-2 coalgebra
`MonoidAlgebra ℚ Bool` is a clean right comodule via
`isCleanComodule_of_isCompletelyReducible_of_field`. -/
theorem isCleanComodule_rat_prod_bool_field :
    IsCleanComodule ℚ (MonoidAlgebra ℚ Bool) (ℚ × ℚ) :=
  isCleanComodule_of_isCompletelyReducible_of_field isCompletelyReducible_rat_prod_bool_field

end RatProdBoolFieldWitness

end Papers.arxiv_2204_03220
