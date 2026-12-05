module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.PadicComparison

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Papers.arxiv_2204_00658.Defs
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Galois Groups and $p \to 1$ Limit for Tamely Ramified $p$-adic Extensions

Formalizes the Galois group isomorphisms, split short exact sequence, repaired subgroup
$\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1}))$ of order $[n]_p$, $p = 2, n = 2$
counterexample, $p \to 1$ limit, and $p = 3, n = 2$ non-vacuity witness from Appendix A.3 of
Caruso, David, and Mézard, *Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658`,
lines 1461--1512). Builds on `Papers.arxiv_2204_00658.PadicComparison`; see also
`Papers.arxiv_2204_00658.PadicTameTower` and `Papers/arxiv_2204_00658/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_00658

open scoped Papers.arxiv_2204_00658
open Polynomial IntermediateField ValuativeRel

/-! ### Helper lemmas -/

private lemma pow_sub_one_pos (p n : ℕ) [Fact p.Prime] [NeZero n] : 0 < p ^ n - 1 :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
    (Nat.le_self_pow (NeZero.ne n) p))

private lemma qInt_pos (p n : ℕ) [Fact p.Prime] [NeZero n] : 0 < QAnalogue.qInt p n := by
  have hmul := nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n
  have hpos := pow_sub_one_pos p n
  by_contra h; rw [show QAnalogue.qInt p n = 0 by omega, mul_zero] at hmul; omega

private lemma finite_padicTameSemidirect (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Finite (PadicTameSemidirect p n) :=
  let _ : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos p n).ne'⟩
  Finite.of_equiv (Multiplicative (ZMod (p ^ n - 1)) × Multiplicative (ZMod n))
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ (x.left, x.right), fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma mem_Kpn_self (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    α ∈ Kpn p n α := by
  rw [Kpn_def]
  exact (le_sup_right : IntermediateField.adjoin ℚ_[p] {α} ≤ _)
    (IntermediateField.subset_adjoin ℚ_[p] {α} rfl)

private lemma finiteDimensional_of_le_Kpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]} {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (hE : E ≤ Kpn p n α) : FiniteDimensional ℚ_[p] E :=
  let _ := Kpn_finiteDimensional p n α
  Module.Finite.of_injective (IntermediateField.inclusion hE).toLinearMap
    (IntermediateField.inclusion hE).injective

private lemma mem_Qpn_of_pow_eq_one (p n : ℕ) [Fact p.Prime] [NeZero n]
    {x : AlgebraicClosure ℚ_[p]} (hx : x ^ (p ^ n - 1) = 1) : x ∈ Qpn p n := by
  rw [Qpn_def, TauCeti.unramifiedExtension_eq_adjoin_setOf_pow_eq_one (NeZero.ne n)]
  exact IntermediateField.subset_adjoin _ _ (by simpa [Padic.natCard_residueField] using hx)

private lemma padicTameRoot_ne_zero (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) : α ≠ 0 := fun h0 ↦
  (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
      (by simpa using (by rw [← hα, h0, zero_pow (pow_sub_one_pos p n).ne'] :
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p = 0)))

private lemma adjoin_eq_top_of_eq_sup_adjoin {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E F : IntermediateField K Ω} [Algebra E F] [IsScalarTower K E F]
    (hAlg : ∀ x : E, (algebraMap E F x : Ω) = (x : Ω))
    {β : Ω} (hβmem : β ∈ F) (hF : F = E ⊔ IntermediateField.adjoin K {β}) :
    (E⟮(⟨β, hβmem⟩ : F)⟯ : IntermediateField E F) = ⊤ := by
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := K)]
  apply IntermediateField.lift_injective F; rw [IntermediateField.lift_top]
  refine le_antisymm (IntermediateField.lift_le _) (hF.le.trans (sup_le ?_ ?_))
  · exact fun z hz ↦ ⟨algebraMap E F ⟨z, hz⟩,
      (E⟮(⟨β, hβmem⟩ : F)⟯).algebraMap_mem ⟨z, hz⟩, hAlg ⟨z, hz⟩⟩
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨⟨β, hβmem⟩, IntermediateField.subset_adjoin E _ (Set.mem_singleton _), rfl⟩

section LocalFieldSetup

private noncomputable local instance instValRelIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeRel E := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] _ E

private noncomputable local instance instTopIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    TopologicalSpace E := TauCeti.finiteIntermediateFieldTopology ℚ_[p] _ E

private local instance instLocalFieldIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    IsNonarchimedeanLocalField E :=
      TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] _ E

private local instance instValExtIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeExtension ℚ_[p] E := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] _ E

private local instance instIsUnramifiedQpn (p n : ℕ) [Fact p.Prime] :
    TauCeti.IsUnramified ℚ_[p] (Qpn p n) := by
  have aux : ∀ E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      E = TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n →
      ∀ [Module.Finite ℚ_[p] E], let _ := instValRelIntField p E
      let _ := instTopIntField p E; let _ := instLocalFieldIntField p E
      TauCeti.IsUnramified ℚ_[p] E := by
        rintro E rfl _; exact TauCeti.isUnramified_unramifiedExtension
  exact aux (Qpn p n) (Qpn_def p n)

private lemma eisenstein_pure_radical_props {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {π : 𝒪[K]} (hπ : Irreducible π) {d : ℕ} (hd : 0 < d)
    {ξ : L} (hξ : ξ ^ d = algebraMap K L (π : K)) (hgen : K⟮ξ⟯ = ⊤) :
    TauCeti.IsTotallyRamified K L ∧ TauCeti.ramificationIndex K L = d ∧
      TauCeti.inertiaDegree K L = 1 ∧ Module.finrank K L = d := by
  let ξO : 𝒪[L] := ⟨ξ, (Valuation.mem_integer_iff (valuation L) ξ).2
    ((pow_le_one_iff_of_nonneg zero_le hd.ne').1 <| by
      rw [← map_pow, hξ]; exact (Valuation.mem_integer_iff (valuation L) _).1
        (algebraMap 𝒪[K] 𝒪[L] π).2)⟩
  let f : 𝒪[K][X] := X ^ d - C π
  have hf : f.IsEisensteinAt 𝓂[K] := TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible hπ hd
  have hroot : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot ξO := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (by simpa [ξO] using hξ)
  have hram : TauCeti.ramificationIndex K L = d := by
    simpa [show f.natDegree = d from Polynomial.natDegree_X_pow_sub_C π] using
      TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
  have hiner := TauCeti.inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
  exact ⟨TauCeti.isTotallyRamified_of_eisenstein_adjoin_eq_top hf hroot hgen, hram, hiner,
    by rw [← TauCeti.ramificationIndex_mul_inertiaDegree K L, hram, hiner, mul_one]⟩

private lemma eisenstein_over_Qpn {p n d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [Module.Finite ℚ_[p] F]
    (hQF : Qpn p n ≤ F) {β : AlgebraicClosure ℚ_[p]} (hβmem : β ∈ F)
    (hF : F = Qpn p n ⊔ IntermediateField.adjoin ℚ_[p] {β})
    (hβ : β ^ d = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let _ : Algebra (Qpn p n) F := (IntermediateField.inclusion hQF).toAlgebra
    TauCeti.IsTotallyRamified (Qpn p n) F ∧ TauCeti.ramificationIndex (Qpn p n) F = d ∧
      Module.finrank (Qpn p n) F = d := by
  let _ : Algebra (Qpn p n) F := (IntermediateField.inclusion hQF).toAlgebra
  have _ : IsScalarTower ℚ_[p] (Qpn p n) F := .of_algebraMap_eq fun _ ↦ rfl
  have _ : ValuativeExtension (Qpn p n) F := (IntermediateField.inclusion hQF).valuativeExtension
  have hπ := TauCeti.IsUnramified.irreducible_algebraMap (L := Qpn p n)
    (TauCeti.Padic.irreducible_natCast_self (p := p))
  have hξ : (⟨β, hβmem⟩ : F) ^ d = algebraMap (Qpn p n) F
      ((algebraMap 𝒪[ℚ_[p]] 𝒪[Qpn p n] (p : 𝒪[ℚ_[p]]) : 𝒪[Qpn p n]) : Qpn p n) :=
    Subtype.ext (by simpa using hβ)
  obtain ⟨htot, hram, _, hfin⟩ := eisenstein_pure_radical_props hπ hd hξ
    (adjoin_eq_top_of_eq_sup_adjoin (fun _ ↦ rfl) hβmem hF)
  exact ⟨htot, hram, hfin⟩

private lemma padicTameRoot_pow_qInt_pow_sub_one (p n : ℕ) [Fact p.Prime]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (α ^ QAnalogue.qInt p n) ^ (p - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p := by
  rw [← pow_mul, mul_comm, nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n, hα]

private lemma Kp1_eisenstein_props (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let _ : Module.Finite ℚ_[p] (Kp1 p n α) := finiteDimensional_of_le_Kpn p n (Kp1_le_Kpn p n α)
    TauCeti.inertiaDegree ℚ_[p] (Kp1 p n α) = 1 ∧ Module.finrank ℚ_[p] (Kp1 p n α) = p - 1 := by
  let _ := finiteDimensional_of_le_Kpn p n (Kp1_le_Kpn p n α)
  have hβmem : α ^ QAnalogue.qInt p n ∈ Kp1 p n α := by
    rw [Kp1_def]; exact IntermediateField.subset_adjoin ℚ_[p] {α ^ QAnalogue.qInt p n} rfl
  have hξ : (⟨α ^ QAnalogue.qInt p n, hβmem⟩ : Kp1 p n α) ^ (p - 1) =
      algebraMap ℚ_[p] (Kp1 p n α) ((p : 𝒪[ℚ_[p]]) : ℚ_[p]) :=
    Subtype.ext (by simpa using padicTameRoot_pow_qInt_pow_sub_one p n hα)
  have hgen : (ℚ_[p]⟮(⟨α ^ QAnalogue.qInt p n, hβmem⟩ : Kp1 p n α)⟯ :
      IntermediateField ℚ_[p] (Kp1 p n α)) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hsub : Kp1 p n α ≤
        (ℚ_[p]⟮(⟨α ^ QAnalogue.qInt p n, hβmem⟩ : Kp1 p n α)⟯).map (Kp1 p n α).val := by
      conv_lhs => rw [Kp1_def]
      rw [IntermediateField.adjoin_le_iff]; rintro z hz; rw [Set.mem_singleton_iff.mp hz]
      exact ⟨⟨α ^ QAnalogue.qInt p n, hβmem⟩, IntermediateField.subset_adjoin ℚ_[p] _ rfl, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub y.2; exact (Subtype.ext hzy : z = y) ▸ hz
  obtain ⟨_, _, hiner, hfin⟩ := eisenstein_pure_radical_props
    (TauCeti.Padic.irreducible_natCast_self (p := p))
    (by have := (Fact.out : p.Prime).two_le; omega) hξ hgen
  exact ⟨hiner, hfin⟩

private noncomputable def frobQpn (p n : ℕ) [Fact p.Prime] : Qpn p n ≃ₐ[ℚ_[p]] Qpn p n :=
  TauCeti.frobeniusAlgEquiv (K := ℚ_[p]) (L := Qpn p n)

private lemma orderOf_frobQpn (p n : ℕ) [Fact p.Prime] [NeZero n] : orderOf (frobQpn p n) = n := by
  change orderOf (TauCeti.frobeniusAlgEquiv (K := ℚ_[p]) (L := Qpn p n)) = n
  rw [TauCeti.orderOf_frobeniusAlgEquiv, TauCeti.IsUnramified.inertiaDegree_eq_finrank, finrank_Qpn]

private lemma frobQpn_pow_apply_of_pow_eq_one (p n : ℕ) [Fact p.Prime] [NeZero n]
    {ζ : Qpn p n} (hζ : ζ ^ (p ^ n - 1) = 1) (k : ℕ) : (frobQpn p n ^ k) ζ = ζ ^ (p ^ k) := by
  have h1 : frobQpn p n ζ = ζ ^ p := by
    have hself : ζ ^ Nat.card 𝓀[ℚ_[p]] ^ n = ζ := by
      rw [Padic.natCard_residueField, ← Nat.sub_add_cancel
        (Nat.one_le_pow n p (Fact.out : p.Prime).pos), pow_add, hζ, pow_one, one_mul]
    simpa [frobQpn, Padic.natCard_residueField] using
      TauCeti.frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self
        (K := ℚ_[p]) (L := Qpn p n) (NeZero.ne n) hself
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h1, ← pow_mul, pow_succ']

private lemma not_Qpn_le_Kp1_aux (p n : ℕ) [Fact p.Prime] [NeZero n] (hn : 2 ≤ n)
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    ¬ (Qpn p n ≤ Kp1 p n α) := by
  intro hle
  let _ := finiteDimensional_of_le_Kpn p n (Kp1_le_Kpn p n α)
  let _ : Algebra (Qpn p n) (Kp1 p n α) := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ_[p] (Qpn p n) (Kp1 p n α) := .of_algebraMap_eq fun _ ↦ rfl
  have _ : ValuativeExtension (Qpn p n) (Kp1 p n α) :=
    (IntermediateField.inclusion hle).valuativeExtension
  have hmul := TauCeti.inertiaDegree_tower (K := ℚ_[p]) (L := Qpn p n) (Kp1 p n α)
  rw [TauCeti.IsUnramified.inertiaDegree_eq_finrank (L := Qpn p n), finrank_Qpn p n,
    (Kp1_eisenstein_props p n hα).1] at hmul
  exact absurd (Nat.le_of_dvd Nat.one_pos ⟨_, hmul⟩) (by omega)

end LocalFieldSetup

/-! ### 1. Galois groups and split short exact sequence -/

/-- $\mathrm{Gal}(\mathbb{Q}_{p^n}/\mathbb{Q}_p) \simeq \mathbb{Z}/n\mathbb{Z}$, sending the
arithmetic Frobenius to $1$. -/
noncomputable def galQpn_mulEquiv_zmod (p n : ℕ) [Fact p.Prime] [NeZero n] :
    (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) ≃* Multiplicative (ZMod n) := by
  have hord := orderOf_frobQpn p n
  have hpow : (frobQpn p n) ^ n = 1 := by simpa [hord] using pow_orderOf_eq_one (frobQpn p n)
  let ψ : Multiplicative (ZMod n) →* (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) :=
    { toFun := fun a ↦ (frobQpn p n) ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a₁ a₂ ↦ by
        simp only [toAdd_mul, ZMod.val_add, ← pow_add]
        conv_rhs => rw [← Nat.div_add_mod
          ((Multiplicative.toAdd a₁).val + (Multiplicative.toAdd a₂).val) n,
          pow_add, pow_mul, hpow, one_pow, one_mul] }
  have hinj : Function.Injective ψ := (injective_iff_map_eq_one ψ).2 fun a ha ↦ by
    set k : ℕ := (Multiplicative.toAdd a).val
    have hdvd : n ∣ k := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one (by simpa [ψ, k] using ha)
    exact congrArg Multiplicative.ofAdd
      ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)))
  have hcard : Nat.card (Multiplicative (ZMod n)) = Nat.card (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      IsGalois.card_aut_eq_finrank ℚ_[p] (Qpn p n), finrank_Qpn p n]
  exact (MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).2 ⟨hinj, hcard⟩)).symm

private lemma algEquiv_Kpn_ext (p n : ℕ) [Fact p.Prime] {α : AlgebraicClosure ℚ_[p]}
    {g₁ g₂ : Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α}
    (hQ : ∀ x : Qpn p n, g₁ (algebraMap (Qpn p n) (Kpn p n α) x) =
      g₂ (algebraMap (Qpn p n) (Kpn p n α) x))
    (hα : g₁ ⟨α, mem_Kpn_self p n α⟩ = g₂ ⟨α, mem_Kpn_self p n α⟩) : g₁ = g₂ := by
  let E : IntermediateField ℚ_[p] (Kpn p n α) :=
    { carrier := {x | g₁ x = g₂ x}, mul_mem' := fun ha hb ↦ by simp_all, one_mem' := by simp
      add_mem' := fun ha hb ↦ by simp_all, zero_mem' := by simp
      inv_mem' := fun _ ha ↦ by simp_all, algebraMap_mem' := fun r ↦ by simp }
  have hsub : Kpn p n α ≤ E.map (Kpn p n α).val := by
    conv_lhs => rw [Kpn_def]
    refine sup_le (fun x hx ↦ ⟨algebraMap (Qpn p n) (Kpn p n α) ⟨x, hx⟩, hQ ⟨x, hx⟩, rfl⟩) ?_
    rw [IntermediateField.adjoin_le_iff]; rintro x hx; rw [Set.mem_singleton_iff.mp hx]
    exact ⟨⟨α, mem_Kpn_self p n α⟩, hα, rfl⟩
  exact AlgEquiv.ext fun x ↦ by
    obtain ⟨y, hy, hyx⟩ := hsub x.2; exact (Subtype.ext hyx : y = x) ▸ hy

private lemma existsUnique_zmod_pow_mul {F : Type*} [Field F] {m : ℕ} [NeZero m] {ω u v : F}
    (hω : IsPrimitiveRoot ω m) (hu : u ≠ 0) (hpow : (v / u) ^ m = 1) :
    ∃! c : ZMod m, v = ω ^ c.val * u := by
  obtain ⟨k, hk, hwk⟩ := hω.eq_pow_of_pow_eq_one hpow
  refine ⟨(k : ZMod m), by simp [ZMod.val_natCast_of_lt hk, hwk, hu], fun c hc ↦ ?_⟩
  have hval : c.val = k := hω.injOn_pow_mul hu (Finset.mem_coe.mpr
    (Finset.mem_range.mpr (ZMod.val_lt c))) (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
    (by simp [← hc, hwk, hu])
  exact (ZMod.val_injective m).eq_iff.1 (by rw [hval, ZMod.val_natCast_of_lt hk])

private lemma pow_zmod_congr {F : Type*} [CommMonoid F] {m : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω m) {a b : ℕ} (h : (a : ZMod m) = (b : ZMod m)) : ω ^ a = ω ^ b :=
  pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff a b m).1 h) hω.pow_eq_one

private noncomputable def chooseZeta (p n : ℕ) [Fact p.Prime] [NeZero n] :
    {ζ : AlgebraicClosure ℚ_[p] // IsPrimitiveRoot ζ (p ^ n - 1)} :=
  let h := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (NeZero.ne n)
  ⟨h.choose, by simpa [Padic.natCard_residueField] using h.choose_spec⟩

private lemma galKpn_kummer_existsUnique (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (g : Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) :
    let _ : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos p n).ne'⟩
    let ζK : Kpn p n α := ⟨(chooseZeta p n).1,
      Qpn_le_Kpn p n α (mem_Qpn_of_pow_eq_one p n (chooseZeta p n).2.pow_eq_one)⟩
    ∃! b : ZMod (p ^ n - 1),
      g ⟨α, mem_Kpn_self p n α⟩ = ζK ^ b.val * ⟨α, mem_Kpn_self p n α⟩ := by
  let _ : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos p n).ne'⟩
  let αK : Kpn p n α := ⟨α, mem_Kpn_self p n α⟩
  have hαK0 : αK ≠ 0 := fun h ↦ padicTameRoot_ne_zero p n hα (congrArg Subtype.val h)
  have hζKprim : IsPrimitiveRoot (⟨(chooseZeta p n).1, Qpn_le_Kpn p n α
      (mem_Qpn_of_pow_eq_one p n (chooseZeta p n).2.pow_eq_one)⟩ : Kpn p n α) (p ^ n - 1) :=
    (IsPrimitiveRoot.map_iff_of_injective
      (f := (Kpn p n α).val.toMonoidHom) Subtype.val_injective).1 (chooseZeta p n).2
  have hαKpow : αK ^ (p ^ n - 1) = algebraMap ℚ_[p] (Kpn p n α) p :=
    Subtype.ext (by simpa [αK] using hα)
  refine existsUnique_zmod_pow_mul hζKprim hαK0 ?_
  rw [div_pow, ← map_pow, hαKpow, AlgEquiv.commutes, div_self (hαKpow ▸ pow_ne_zero _ hαK0)]

private noncomputable def galKpnToSemidirect (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) →* PadicTameSemidirect p n where
  toFun g := ⟨Multiplicative.ofAdd (galKpn_kummer_existsUnique p n hα g).choose,
    galQpn_mulEquiv_zmod p n (AlgEquiv.restrictNormalHom (Qpn p n) g)⟩
  map_one' := by
    ext
    · simp only [SemidirectProduct.one_left, ← ofAdd_zero]
      exact congrArg Multiplicative.ofAdd
        ((galKpn_kummer_existsUnique p n hα 1).choose_spec.2 0 (by simp)).symm
    · simp
  map_mul' g₁ g₂ := by
    have _ : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos p n).ne'⟩
    have hζQ := mem_Qpn_of_pow_eq_one p n (chooseZeta p n).2.pow_eq_one
    let ζK : Kpn p n α := ⟨(chooseZeta p n).1, Qpn_le_Kpn p n α hζQ⟩
    have hζKprim : IsPrimitiveRoot ζK (p ^ n - 1) := (IsPrimitiveRoot.map_iff_of_injective
      (f := (Kpn p n α).val.toMonoidHom) Subtype.val_injective).1 (chooseZeta p n).2
    let a1 := (Multiplicative.toAdd
      (galQpn_mulEquiv_zmod p n (AlgEquiv.restrictNormalHom (Qpn p n) g₁))).val
    have hζact : g₁ ζK = ζK ^ (p ^ a1) := by
      have hcomm := (AlgEquiv.restrictNormal_commutes g₁ (Qpn p n) ⟨_, hζQ⟩).symm
      rw [show g₁.restrictNormal (Qpn p n) = (frobQpn p n) ^ a1 from
        ((galQpn_mulEquiv_zmod p n).symm_apply_apply _).symm,
        frobQpn_pow_apply_of_pow_eq_one p n (Subtype.ext (chooseZeta p n).2.pow_eq_one :
          (⟨_, hζQ⟩ : Qpn p n) ^ (p ^ n - 1) = 1) a1] at hcomm
      exact hcomm
    ext
    · simp only [SemidirectProduct.mul_left, padicFrobAct_apply, toAdd_ofAdd, ← ofAdd_add]
      refine congrArg Multiplicative.ofAdd
        ((galKpn_kummer_existsUnique p n hα (g₁ * g₂)).choose_spec.2 _ ?_).symm
      have hb1 := (galKpn_kummer_existsUnique p n hα g₁).choose_spec.1
      have hb2 := (galKpn_kummer_existsUnique p n hα g₂).choose_spec.1
      set b1 := (galKpn_kummer_existsUnique p n hα g₁).choose
      set b2 := (galKpn_kummer_existsUnique p n hα g₂).choose
      let αK : Kpn p n α := ⟨α, mem_Kpn_self p n α⟩
      calc
        (g₁ * g₂) αK = g₁ (g₂ αK) := AlgEquiv.mul_apply g₁ g₂ αK
        _ = g₁ (ζK ^ b2.val * αK) := congrArg g₁ hb2
        _ = (g₁ ζK) ^ b2.val * g₁ αK := by rw [map_mul, map_pow]
        _ = (ζK ^ (p ^ a1)) ^ b2.val * (ζK ^ b1.val * αK) := by rw [hζact, hb1]
        _ = ζK ^ (b1.val + p ^ a1 * b2.val) * αK := by
              rw [← pow_mul, ← mul_assoc, ← pow_add, add_comm (p ^ a1 * b2.val)]
        _ = ζK ^ (b1 + (p : ZMod (p ^ n - 1)) ^ a1 * b2).val * αK := by
              congr 1; refine pow_zmod_congr hζKprim ?_
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · simp

/-- $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_p) \simeq \mathbb{Z}/(p^n - 1)\mathbb{Z} \rtimes
\mathbb{Z}/n\mathbb{Z}$. -/
noncomputable def galKpn_mulEquiv_semidirect (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) ≃* PadicTameSemidirect p n := by
  have _ := Kpn_finiteDimensional p n α; have _ := Kpn_isGalois p n hα
  have _ := finite_padicTameSemidirect p n
  have hinj : Function.Injective (galKpnToSemidirect p n hα) := fun g₁ g₂ hΦ ↦ by
    have hright := (galQpn_mulEquiv_zmod p n).injective (congrArg SemidirectProduct.right hΦ)
    have hαeq : g₁ ⟨α, mem_Kpn_self p n α⟩ = g₂ ⟨α, mem_Kpn_self p n α⟩ := by
      have hb : (galKpn_kummer_existsUnique p n hα g₁).choose =
          (galKpn_kummer_existsUnique p n hα g₂).choose :=
        Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hΦ)
      rw [(galKpn_kummer_existsUnique p n hα g₁).choose_spec.1,
        (galKpn_kummer_existsUnique p n hα g₂).choose_spec.1, hb]
    refine algEquiv_Kpn_ext p n (fun x ↦ ?_) hαeq
    rw [← AlgEquiv.restrictNormal_commutes g₁ (Qpn p n) x,
      ← AlgEquiv.restrictNormal_commutes g₂ (Qpn p n) x]
    exact congrArg (algebraMap (Qpn p n) (Kpn p n α)) (DFunLike.congr_fun hright x)
  have hcard : Nat.card (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) = Nat.card (PadicTameSemidirect p n) := by
    rw [IsGalois.card_aut_eq_finrank ℚ_[p] (Kpn p n α), finrank_Kpn p n hα,
      card_padicTameSemidirect p n, mul_comm]
  exact MulEquiv.ofBijective (galKpnToSemidirect p n hα)
    ((Nat.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩)

private lemma galKpn_mulEquiv_semidirect_right (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
    (g : Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) : (galKpn_mulEquiv_semidirect p n hα g).right =
      galQpn_mulEquiv_zmod p n (AlgEquiv.restrictNormalHom (Qpn p n) g) := rfl

/-- $\mathrm{Gal}(K_{p,n}/\mathbb{Q}_{p^n}) \simeq \mathbb{Z}/(p^n - 1)\mathbb{Z}$. -/
noncomputable def galKpnOverQpn_mulEquiv_zmod (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (Kpn p n α ≃ₐ[Qpn p n] Kpn p n α) ≃* Multiplicative (ZMod (p ^ n - 1)) := by
  have _ : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos p n).ne'⟩
  have _ := Kpn_finiteDimensional p n α; have _ := Kpn_isGalois p n hα
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (Qpn p n) (Kpn p n α)
  have _ := IsGalois.tower_top_of_isGalois ℚ_[p] (Qpn p n) (Kpn p n α)
  let Φ := galKpn_mulEquiv_semidirect p n hα
  have hright_one : ∀ g : Kpn p n α ≃ₐ[Qpn p n] Kpn p n α,
      (Φ (g.restrictScalars ℚ_[p])).right = 1 := fun g ↦ by
    rw [galKpn_mulEquiv_semidirect_right, show AlgEquiv.restrictNormalHom (Qpn p n)
      (g.restrictScalars ℚ_[p]) = 1 from AlgEquiv.ext fun x ↦
        (algebraMap (Qpn p n) (Kpn p n α)).injective ((AlgEquiv.restrictNormal_commutes
          (g.restrictScalars ℚ_[p]) (Qpn p n) x).trans (g.commutes x)), map_one]
  let ψ : (Kpn p n α ≃ₐ[Qpn p n] Kpn p n α) →* Multiplicative (ZMod (p ^ n - 1)) :=
    { toFun := fun g ↦ (Φ (g.restrictScalars ℚ_[p])).left
      map_one' := by change (Φ 1).left = 1; simp
      map_mul' := fun g₁ g₂ ↦ by
        change (Φ (g₁.restrictScalars ℚ_[p] * g₂.restrictScalars ℚ_[p])).left = _
        rw [map_mul, SemidirectProduct.mul_left, hright_one g₁, map_one]; rfl }
  refine MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).2
    ⟨fun g₁ g₂ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun
      (Φ.injective (SemidirectProduct.ext h (by rw [hright_one g₁, hright_one g₂]))) x,
    by rw [IsGalois.card_aut_eq_finrank (Qpn p n) (Kpn p n α), finrank_Qpn_Kpn p n hα,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]⟩)

/-- Split short exact sequence
$1 \to \mathrm{Gal}(K_{p,n}/\mathbb{Q}_{p^n}) \to \mathrm{Gal}(K_{p,n}/\mathbb{Q}_p)
\to \mathrm{Gal}(\mathbb{Q}_{p^n}/\mathbb{Q}_p) \to 1$ with an explicit section. -/
theorem galKpn_shortExact_and_section (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let ι : (Kpn p n α ≃ₐ[Qpn p n] Kpn p n α) →* (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) :=
      AlgEquiv.restrictScalarsHom ℚ_[p]
    let π : (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) →* (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) :=
      AlgEquiv.restrictNormalHom (Qpn p n)
    Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧
      ∃ s : (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) →* (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α),
        ∀ σ, π (s σ) = σ := by
  intro ι π
  let Φ := galKpn_mulEquiv_semidirect p n hα
  let s : (Qpn p n ≃ₐ[ℚ_[p]] Qpn p n) →* (Kpn p n α ≃ₐ[ℚ_[p]] Kpn p n α) :=
    Φ.symm.toMonoidHom.comp (SemidirectProduct.inr.comp (galQpn_mulEquiv_zmod p n).toMonoidHom)
  have hsec : ∀ σ, π (s σ) = σ := fun σ ↦ (galQpn_mulEquiv_zmod p n).injective
    (by rw [← galKpn_mulEquiv_semidirect_right p n hα (s σ)]; simp [s, Φ])
  refine ⟨fun g₁ g₂ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x,
    fun σ ↦ ⟨s σ, hsec σ⟩, ?_, s, hsec⟩
  ext g; simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨h, rfl⟩
    exact AlgEquiv.ext fun x ↦ (algebraMap (Qpn p n) (Kpn p n α)).injective
      ((AlgEquiv.restrictNormal_commutes (h.restrictScalars ℚ_[p]) (Qpn p n) x).trans
        (h.commutes x))
  · intro hg
    refine ⟨{ toRingEquiv := g.toRingEquiv, commutes' := fun x ↦ ?_ }, AlgEquiv.ext fun _ ↦ rfl⟩
    change g ((algebraMap (Qpn p n) (Kpn p n α)) x) = (algebraMap (Qpn p n) (Kpn p n α)) x
    rw [← AlgEquiv.restrictNormal_commutes g (Qpn p n) x]
    exact congrArg (algebraMap (Qpn p n) (Kpn p n α)) (DFunLike.congr_fun hg x)

/-! ### 2. Repaired subgroup $\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1}))$ and
counterexample for $\mathrm{Gal}(K_{p,n}/K_{p,1})$ -/

/-- Relative degree $[K_{p,n} : \mathbb{Q}_{p^n} \cdot K_{p,1}] = [n]_p$. -/
theorem finrank_KpnMid_Kpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Module.finrank (KpnMid p n α) (Kpn p n α) = QAnalogue.qInt p n := by
  have _ := Kpn_finiteDimensional p n α
  have _ := finiteDimensional_of_le_Kpn p n (KpnMid_le_Kpn p n α)
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (Qpn p n) (KpnMid p n α)
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (KpnMid p n α) (Kpn p n α)
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hβmem : α ^ QAnalogue.qInt p n ∈ KpnMid p n α :=
    Kp1_le_KpnMid p n α (by rw [Kp1_def]; exact IntermediateField.subset_adjoin ℚ_[p] _ rfl)
  have hmid : Module.finrank (Qpn p n) (KpnMid p n α) = p - 1 :=
    (eisenstein_over_Qpn hp1 (Qpn_le_KpnMid p n α) hβmem
      (by rw [KpnMid_def, Kp1_def]) (padicTameRoot_pow_qInt_pow_sub_one p n hα)).2.2
  have hmul := Module.finrank_mul_finrank (Qpn p n) (KpnMid p n α) (Kpn p n α)
  rw [hmid, finrank_Qpn_Kpn p n hα, ← nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n] at hmul
  exact Nat.eq_of_mul_eq_mul_left hp1 hmul

/-- Order of the repaired subgroup:
$|\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1}))| = [n]_p$. -/
theorem card_galKpnOverMid (p n : ℕ) [Fact p.Prime] [NeZero n] {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Nat.card (Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α) = QAnalogue.qInt p n := by
  have _ := Kpn_finiteDimensional p n α; have _ := Kpn_isGalois p n hα
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (KpnMid p n α) (Kpn p n α)
  have _ := IsGalois.tower_top_of_isGalois ℚ_[p] (KpnMid p n α) (Kpn p n α)
  rw [IsGalois.card_aut_eq_finrank (KpnMid p n α) (Kpn p n α), finrank_KpnMid_Kpn p n hα]

/-- Repaired subgroup isomorphism:
$\mathrm{Gal}(K_{p,n}/(\mathbb{Q}_{p^n} \cdot K_{p,1})) \simeq \mathbb{Z}/[n]_p\mathbb{Z}$. -/
noncomputable def galKpnOverMid_mulEquiv_zmod (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    (Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α) ≃* Multiplicative (ZMod (QAnalogue.qInt p n)) := by
  have _ : NeZero (QAnalogue.qInt p n) := ⟨(qInt_pos p n).ne'⟩
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have _ := Kpn_finiteDimensional p n α; have _ := Kpn_isGalois p n hα
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (KpnMid p n α) (Kpn p n α)
  have _ := IsGalois.tower_top_of_isGalois ℚ_[p] (KpnMid p n α) (Kpn p n α)
  have hζQ := mem_Qpn_of_pow_eq_one p n (chooseZeta p n).2.pow_eq_one
  let αK : Kpn p n α := ⟨α, mem_Kpn_self p n α⟩
  let ζK : Kpn p n α := ⟨(chooseZeta p n).1, Qpn_le_Kpn p n α hζQ⟩
  let ωK : Kpn p n α := ζK ^ (p - 1)
  have hαK0 : αK ≠ 0 := fun h ↦ padicTameRoot_ne_zero p n hα (congrArg Subtype.val h)
  have hζKprim : IsPrimitiveRoot ζK (p ^ n - 1) := (IsPrimitiveRoot.map_iff_of_injective
    (f := (Kpn p n α).val.toMonoidHom) Subtype.val_injective).1 (chooseZeta p n).2
  have hωKprim : IsPrimitiveRoot ωK (QAnalogue.qInt p n) := by
    have hdiv : (p ^ n - 1) / (p - 1) = QAnalogue.qInt p n := by
      rw [← nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n,
        Nat.mul_div_right _ (Nat.pos_of_ne_zero hp1)]
    simpa [ωK, hdiv] using hζKprim.pow_of_dvd hp1
      ⟨QAnalogue.qInt p n, (nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n).symm⟩
  have hfixω : ∀ g : Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α, g ωK = ωK := fun g ↦
    (congrArg g (Subtype.ext rfl : ωK = algebraMap (KpnMid p n α) (Kpn p n α)
      ⟨(chooseZeta p n).1 ^ (p - 1), Qpn_le_KpnMid p n α (pow_mem hζQ (p -
        1))⟩)).trans (g.commutes _)
  have hex : ∀ g : Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α,
      ∃! c : ZMod (QAnalogue.qInt p n), g αK = ωK ^ c.val * αK := fun g ↦ by
    refine existsUnique_zmod_pow_mul hωKprim hαK0 ?_
    have hβM : α ^ QAnalogue.qInt p n ∈ KpnMid p n α :=
      Kp1_le_KpnMid p n α (by rw [Kp1_def]; exact IntermediateField.subset_adjoin ℚ_[p] _ rfl)
    have hfixβ : g (αK ^ QAnalogue.qInt p n) = αK ^ QAnalogue.qInt p n :=
      (congrArg g (Subtype.ext rfl : αK ^ QAnalogue.qInt p n = algebraMap (KpnMid p n α)
        (Kpn p n α) ⟨α ^ QAnalogue.qInt p n, hβM⟩)).trans (g.commutes _)
    rw [div_pow, ← map_pow, hfixβ, div_self (pow_ne_zero _ hαK0)]
  let ψ : (Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α) →* Multiplicative (ZMod (QAnalogue.qInt p n)) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (hex g).choose
      map_one' := by
        rw [← ofAdd_zero]
        exact congrArg Multiplicative.ofAdd ((hex 1).choose_spec.2 0 (by simp)).symm
      map_mul' := fun g₁ g₂ ↦ by
        rw [← ofAdd_add]
        refine congrArg Multiplicative.ofAdd ((hex (g₁ * g₂)).choose_spec.2 _ ?_).symm
        have hc1 := (hex g₁).choose_spec.1; have hc2 := (hex g₂).choose_spec.1
        set c1 := (hex g₁).choose; set c2 := (hex g₂).choose
        have hmul : (g₁ * g₂) αK = ωK ^ (c1 + c2).val * αK := by
          calc
            (g₁ * g₂) αK = g₁ (g₂ αK) := AlgEquiv.mul_apply g₁ g₂ αK
            _ = g₁ (ωK ^ c2.val * αK) := congrArg g₁ hc2
            _ = (g₁ ωK) ^ c2.val * g₁ αK := by rw [map_mul, map_pow]
            _ = ωK ^ c2.val * (ωK ^ c1.val * αK) := by rw [hfixω g₁, hc1]
            _ = ωK ^ (c1.val + c2.val) * αK := by rw [← mul_assoc, ← pow_add, add_comm c2.val]
            _ = ωK ^ (c1 + c2).val * αK := by
                  congr 1; refine pow_zmod_congr hωKprim ?_
                  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
                    ZMod.natCast_zmod_val]
        exact hmul }
  have hinj : Function.Injective ψ := fun g₁ g₂ h ↦ by
    have hres : g₁.restrictScalars ℚ_[p] = g₂.restrictScalars ℚ_[p] := algEquiv_Kpn_ext p n
      (fun y ↦ by
        have hy : algebraMap (Qpn p n) (Kpn p n α) y = algebraMap (KpnMid p n α) (Kpn p n α)
            (algebraMap (Qpn p n) (KpnMid p n α) y) := rfl
        change g₁ _ = g₂ _; rw [hy, g₁.commutes, g₂.commutes])
      (by
        change g₁ αK = g₂ αK
        rw [(hex g₁).choose_spec.1, (hex g₂).choose_spec.1, Multiplicative.ofAdd.injective h])
    exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun hres x
  have hcard : Nat.card (Kpn p n α ≃ₐ[KpnMid p n α] Kpn p n α) =
      Nat.card (Multiplicative (ZMod (QAnalogue.qInt p n))) := by
    rw [card_galKpnOverMid p n hα, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).2 ⟨hinj, hcard⟩)

/-- Order of $\mathrm{Gal}(K_{p,n}/K_{p,1})$ equals $n [n]_p$. -/
theorem card_galKpnOverKp1 (p n : ℕ) [Fact p.Prime] [NeZero n] {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Nat.card (Kpn p n α ≃ₐ[Kp1 p n α] Kpn p n α) = n * QAnalogue.qInt p n := by
  have _ := Kpn_finiteDimensional p n α; have _ := Kpn_isGalois p n hα
  have _ := finiteDimensional_of_le_Kpn p n (Kp1_le_Kpn p n α)
  have _ := Module.Finite.of_restrictScalars_finite ℚ_[p] (Kp1 p n α) (Kpn p n α)
  have _ := IsGalois.tower_top_of_isGalois ℚ_[p] (Kp1 p n α) (Kpn p n α)
  rw [IsGalois.card_aut_eq_finrank (Kp1 p n α) (Kpn p n α)]
  have hmul := Module.finrank_mul_finrank ℚ_[p] (Kp1 p n α) (Kpn p n α)
  rw [(Kp1_eisenstein_props p n hα).2, finrank_Kpn p n hα,
    ← nat_sub_one_mul_qInt (Fact.out : p.Prime).one_le n] at hmul
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hp1 (by simpa [mul_left_comm] using hmul)

/-- For every prime $p$ and every $n \ge 2$,
$|\mathrm{Gal}(K_{p,n}/K_{p,1})| = n [n]_p \ne [n]_p$. -/
theorem card_galKpnOverKp1_ne_qInt (p n : ℕ) [Fact p.Prime] [NeZero n] (hn : 2 ≤ n)
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Nat.card (Kpn p n α ≃ₐ[Kp1 p n α] Kpn p n α) ≠ QAnalogue.qInt p n := by
  rw [card_galKpnOverKp1 p n hα]
  have hq := qInt_pos p n
  have h2 : 2 * QAnalogue.qInt p n ≤ n * QAnalogue.qInt p n := Nat.mul_le_mul_right _ hn
  omega

/-- For every prime $p$ and every $n \ge 2$, $\mathbb{Q}_{p^n} \not\le K_{p,1}$: the unramified
extension $\mathbb{Q}_{p^n}$ has inertia degree $n \ge 2$, whereas $K_{p,1}/\mathbb{Q}_p$ is
totally ramified (inertia degree $1$). -/
theorem not_Qpn_le_Kp1 (p n : ℕ) [Fact p.Prime] [NeZero n] (hn : 2 ≤ n) {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    ¬ (Qpn p n ≤ Kp1 p n α) := not_Qpn_le_Kp1_aux p n hn hα

/-- Concrete counterexample for $p = 2, n = 2$: there exists $\alpha \in \overline{\mathbb{Q}}_2$
with $\alpha^3 = 2$ such that $\mathbb{Q}_{2^2} \not\le K_{2,1}$,
$|\mathrm{Gal}(K_{2,2}/K_{2,1})| = 6$, and $[2]_2 = 3 \ne 6$. -/
theorem padic_galKpnOverKp1_counterexample_p2_n2 :
    ∃ α : AlgebraicClosure ℚ_[2],
      α ^ 3 = algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) 2 ∧
      ¬ (Qpn 2 2 ≤ Kp1 2 2 α) ∧
      Nat.card (Kpn 2 2 α ≃ₐ[Kp1 2 2 α] Kpn 2 2 α) = 6 ∧
      QAnalogue.qInt 2 2 = 3 ∧
      Nat.card (Kpn 2 2 α ≃ₐ[Kp1 2 2 α] Kpn 2 2 α) ≠ QAnalogue.qInt 2 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := exists_padicTameRoot 2 2
  have hq : QAnalogue.qInt 2 2 = 3 := by rw [QAnalogue.qInt_def]; decide
  exact ⟨α, by simpa using hα, not_Qpn_le_Kp1 2 2 (le_refl 2) hα,
    by rw [card_galKpnOverKp1 2 2 hα, hq], hq, by rw [card_galKpnOverKp1 2 2 hα, hq]; decide⟩

/-! ### 3. Limit as $p \to 1$ -/

/-- As $q \to 1$ in $\mathbb{R}$, the $q$-analogue $[n]_q$ converges to $n$. -/
theorem tendsto_qInt_at_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q n) (nhds 1) (nhds (n : ℝ)) := by
  have hcont : Continuous (fun q : ℝ ↦ QAnalogue.qInt q n) := by
    induction n with
    | zero => simp only [QAnalogue.qInt_zero]; exact continuous_const
    | succ k ih => simp only [QAnalogue.qInt_succ]; exact ih.add (continuous_pow k)
  simpa [QAnalogue.qInt_one_left] using (hcont.continuousAt (x := (1 : ℝ))).tendsto

/-- When $p = 1$, the Frobenius action of $\mathbb{Z}/n\mathbb{Z}$ on $\mathbb{Z}/m\mathbb{Z}$ by
multiplication by $1^a$ is the trivial action `1`. -/
theorem frobAct_at_one_eq_one (m n : ℕ) :
    ({ toFun := fun a ↦
        { toFun := fun b ↦ Multiplicative.ofAdd
            ((1 : ZMod m) ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b)
          invFun := fun b ↦ Multiplicative.ofAdd
            ((1 : ZMod m) ^ (-(Multiplicative.toAdd a)).val * Multiplicative.toAdd b)
          left_inv := fun b ↦ by simp
          right_inv := fun b ↦ by simp
          map_mul' := fun b₁ b₂ ↦ by simp [mul_add, ofAdd_add] }
       map_one' := by ext b; simp
       map_mul' := fun a₁ a₂ ↦ by ext b; simp } :
      Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod m))) = 1 := by ext a b; simp

/-- When the Frobenius action becomes trivial at $p = 1$, the semidirect product reduces to the
direct product $(\mathbb{Z}/n\mathbb{Z})^2$. -/
def semidirect_at_one_mulEquiv_prod (n : ℕ) :
    Multiplicative (ZMod n) ⋊[(1 : Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod n)))]
        Multiplicative (ZMod n) ≃* Multiplicative (ZMod n) × Multiplicative (ZMod n) :=
  SemidirectProduct.mulEquivProd

/-! ### 4. Unconditional non-degenerate witness at $p = 3, n = 2$ -/

/-- Unconditional non-degenerate witness for odd prime $p = 3$ and $n = 2$: there exists
$\alpha \in \overline{\mathbb{Q}}_3$ with $\alpha^8 = 3$ such that
$[K_{3,2} : \mathbb{Q}_{3^2}] = 8$, $[K_{3,2} : \mathbb{Q}_3] = 16$,
$[K_{3,2} : \mathbb{Q}_{3^2} \cdot K_{3,1}] = 4$,
$|\mathbb{Z}/8\mathbb{Z} \rtimes \mathbb{Z}/2\mathbb{Z}| = 16$, and
$\varphi \tau \ne \tau \varphi$ in `PadicTameSemidirect 3 2`. -/
theorem padicComparison_nonvacuity_p3_n2 :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ α : AlgebraicClosure ℚ_[3],
      α ^ 8 = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) 3 ∧
      Module.finrank (Qpn 3 2) (Kpn 3 2 α) = 8 ∧
      Module.finrank ℚ_[3] (Kpn 3 2 α) = 16 ∧
      Module.finrank (KpnMid 3 2 α) (Kpn 3 2 α) = 4 ∧
      Nat.card (PadicTameSemidirect 3 2) = 16 ∧
      let φ : PadicTameSemidirect 3 2 := SemidirectProduct.inr (Multiplicative.ofAdd 1)
      let τ : PadicTameSemidirect 3 2 := SemidirectProduct.inl (Multiplicative.ofAdd 1)
      φ * τ ≠ τ * φ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨α, hα⟩ := exists_padicTameRoot 3 2
  have hq : QAnalogue.qInt 3 2 = 4 := by rw [QAnalogue.qInt_def]; decide
  refine ⟨α, by simpa using hα, by simpa using finrank_Qpn_Kpn 3 2 hα,
    by simpa using finrank_Kpn 3 2 hα, by rw [finrank_KpnMid_Kpn 3 2 hα, hq], by simp, ?_⟩
  intro φ τ hcomm
  have hleft := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) hcomm
  simp only [φ, τ, Function.comp_apply, SemidirectProduct.mul_left, padicFrobAct_apply] at hleft
  revert hleft; decide

end Papers.arxiv_2204_00658
