module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15498.FourNegacirculantEquivalence

import PaperLib.NumberTheory.Cyclotomic.FrobeniusRamanujan
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.GroupTheory.Sylow.Basic

/-!
# Order-29 Cyclotomic Invariant and Pairwise Inequivalence at Length 60

Formalizes the pairwise monomial inequivalence of the three ternary extremal self-dual codes of
length `60` with an automorphism of order `29` (`QR₆₀`, `NV₆₀ = NV^{(1)}(29)`, `P₆₀`) and the
corresponding four-negacirculant codes (`C₁, C₂, C₃`) from `arXiv:2205.15498v1` (Proposition in
Section 2.3 and Remark 9 in Section 5), under standard Lean axioms:

1. **Non-divisibility `29² ∤ |Aut(C)|`**: faithful embedding `monomialAut C →* GL(C)` and
   `GL(C) ≃* GL(30, 𝔽₃)` for any 30-dimensional self-dual ternary code with distance `≥ 3`.
2. **Sylow-29 conjugacy and orbit decomposition**: any monomial equivalence between two such
   codes intertwines their order-29 automorphisms up to a power `r ∈ {1, ..., 28}` and
   preserves the two-orbit `evenSubcode`.
3. **Cyclotomic invariant over `K₂₉ = 𝔽₃[X]/(Φ₂₉)`**: `evenSubcode` embeds into `K₂₉ × K₂₉` as
   a `1`-dimensional `K₂₉`-subspace, making the minimal polynomial of `γ = (β^29 + β^{-29})^2`
   over `𝔽₃` a complete monomial-equivalence invariant for these codes.
4. **Explicit witness separation**: computes `γ_{P₆₀} = 0`, `γ_{NV₆₀}² + γ_{NV₆₀} + 2 = 0` with
   `γ_{NV₆₀} ≠ 0`, and `γ_{QR₆₀} ≠ 0` with `γ_{QR₆₀}² + γ_{QR₆₀} + 2 ≠ 0`.
-/

public section

set_option linter.style.longFile 1700

namespace Papers.arxiv_2205_15498

open scoped BigOperators Matrix OnePoint

local instance instFactPrime59Inv : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance instFactPrime29Inv : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance instFactPrime3Inv : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Faithful Embedding `monomialAut C →* GL(C)` and `29² ∤ |monomialAut C|` -/

private def restrictAutLinearEquiv {ι : Type*} (C : TauCeti.LinearCode (ZMod 3) ι)
    (f : TauCeti.monomialAut C) : C ≃ₗ[ZMod 3] C where
  toFun x := ⟨f.1 x, TauCeti.apply_mem_of_mem_monomialAut f.2 x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun x := ⟨(f⁻¹ : TauCeti.monomialAut C).1 x,
    TauCeti.apply_mem_of_mem_monomialAut (f⁻¹).2 x.2⟩
  left_inv x := Subtype.ext <|
    congrArg (fun g : TauCeti.monomialAut C ↦ g.1 x.1) (inv_mul_cancel f)
  right_inv x := Subtype.ext <|
    congrArg (fun g : TauCeti.monomialAut C ↦ g.1 x.1) (mul_inv_cancel f)

private def restrictMonomialAut {ι : Type*} (C : TauCeti.LinearCode (ZMod 3) ι) :
    TauCeti.monomialAut C →* LinearMap.GeneralLinearGroup (ZMod 3) C where
  toFun f := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) C).symm
    (restrictAutLinearEquiv C f)
  map_one' := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) C).injective <| by
    rw [MulEquiv.apply_symm_apply, map_one]; ext; rfl
  map_mul' f g := (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) C).injective <| by
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]; ext; rfl

private lemma injective_restrictMonomialAut {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual)
    (hdist : ∀ c ∈ C, c ≠ 0 → 3 ≤ hammingNorm c) :
    Function.Injective (restrictMonomialAut C) := by
  classical
  rw [injective_iff_map_eq_one]; intro f hf
  have hfix : ∀ c ∈ C, f.1 c = c := fun c hc ↦ by
    have hf' := congrArg (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) C) hf
    rw [restrictMonomialAut, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply,
      map_one] at hf'
    exact congrArg (fun e : C ≃ₗ[ZMod 3] C ↦ (e ⟨c, hc⟩ : ι → ZMod 3)) hf'
  obtain ⟨u, σ, hM⟩ := TauCeti.mem_monomialGroup.mp (TauCeti.mem_monomialAut.mp f.2).1
  have hMfix : ∀ c ∈ C, ∀ j : ι, (u (σ.symm j) : ZMod 3) * c (σ.symm j) = c j := fun c hc j ↦ by
    have hj := congrFun (hfix c hc) j
    rwa [← hM, TauCeti.monomialEquiv_apply] at hj
  have hσsymm : ∀ j : ι, σ.symm j = j := fun j ↦ by
    by_contra hj
    let v : ι → ZMod 3 :=
      Pi.single j (1 : ZMod 3) - (u (σ.symm j) : ZMod 3) • Pi.single (σ.symm j) (1 : ZMod 3)
    have hvC : v ∈ C := by
      rw [← hsd.euclideanDual_eq, Submodule.mem_euclideanDual]; intro c hc
      simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_single, dotProduct_single, mul_one, mul_one, hMfix c hc j, sub_self]
    have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hvj := congrFun h0 j
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hj), mul_zero, sub_zero, Pi.zero_apply] at hvj; exact hvj
    have hsub : Finset.univ.filter (fun k : ι ↦ v k ≠ 0) ⊆ ({j, σ.symm j} : Finset ι) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_insert,
        Finset.mem_singleton] at hk ⊢
      by_contra hne; push Not at hne
      exact hk (by simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hne.1, Pi.single_eq_of_ne hne.2, mul_zero, sub_zero])
    have h2 : hammingNorm v ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    have := hdist v hvC hv0; omega
  have hσ : σ = 1 := Equiv.ext fun i ↦ by simpa using (congrArg σ (hσsymm (σ i))).symm
  have hu : u = 1 := funext fun j ↦ by
    by_contra huj
    have hu_ne : (u j : ZMod 3) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ huj (Units.ext h)
    have hcj : ∀ c ∈ C, c j = 0 := fun c hc ↦ by
      have hc' := hMfix c hc j
      rw [hσ, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply] at hc'
      exact (mul_eq_zero.mp (by linear_combination hc' :
        ((u j : ZMod 3) - 1) * c j = 0)).resolve_left hu_ne
    let p : ι → ZMod 3 := Pi.single j (1 : ZMod 3)
    have hpC : p ∈ C := by
      rw [← hsd.euclideanDual_eq, Submodule.mem_euclideanDual]; intro c hc
      rw [dotProduct_single, mul_one, hcj c hc]
    have hp0 : p ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have hpj := congrFun h0 j; simp only [p, Pi.single_eq_same, Pi.zero_apply] at hpj; exact hpj
    have h1 : hammingNorm p = 1 := by
      rw [hammingNorm, show Finset.univ.filter (fun k : ι ↦ p k ≠ 0) = {j} from by
        ext k; simp [p, Pi.single_apply, eq_comm]]; exact Finset.card_singleton j
    have := hdist p hpC hp0; omega
  apply Subtype.ext; ext x j
  rw [← hM, hσ, hu, TauCeti.monomialEquiv_apply, Subgroup.coe_one, FunLike.coe_one_eq_id,
    id_eq]
  simp only [Pi.one_apply, Units.val_one, one_mul, Equiv.Perm.one_def, Equiv.refl_symm,
    Equiv.refl_apply]

private def prodGL30ZMod841 : ℕ → ZMod 841
  | 0 => 1
  | n + 1 => prodGL30ZMod841 n * ((3 : ZMod 841) ^ 30 - (3 : ZMod 841) ^ n)

private lemma prod_fin_eq_prodGL30ZMod841 (n : ℕ) :
    ∏ i : Fin n, ((3 : ZMod 841) ^ 30 - (3 : ZMod 841) ^ (i : ℕ)) = prodGL30ZMod841 n := by
  induction n with
  | zero => simp [prodGL30ZMod841]
  | succ k ih => simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]; rfl

private lemma not_sq_dvd_card_GL30 :
    ¬ 29 ^ 2 ∣ Nat.card (Matrix.GeneralLinearGroup (Fin 30) (ZMod 3)) := by
  rw [Matrix.card_GL_field, ZMod.card 3]; intro hdvd
  have hz : ((∏ i : Fin 30, (3 ^ 30 - 3 ^ (i : ℕ)) : ℕ) : ZMod 841) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 841).mpr (by simpa using hdvd)
  have hcast : ((∏ i : Fin 30, (3 ^ 30 - 3 ^ (i : ℕ)) : ℕ) : ZMod 841) =
      ∏ i : Fin 30, ((3 : ZMod 841) ^ 30 - (3 : ZMod 841) ^ (i : ℕ)) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le)]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, prod_fin_eq_prodGL30ZMod841] at hz
  exact (by decide : prodGL30ZMod841 30 ≠ 0) hz

private lemma not_sq_dvd_card_monomialAut {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} (hsd : C.IsSelfDual)
    (hfin : Module.finrank (ZMod 3) C = 30) (hdist : ∀ c ∈ C, c ≠ 0 → 3 ≤ hammingNorm c) :
    ¬ 29 ^ 2 ∣ Nat.card (TauCeti.monomialAut C) := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 3) C hfin
  have hdvd1 := Subgroup.card_dvd_of_injective (restrictMonomialAut C)
    (injective_restrictMonomialAut hsd hdist)
  have hcard : Nat.card (LinearMap.GeneralLinearGroup (ZMod 3) C) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 30) (ZMod 3)) :=
    (Nat.card_congr (Matrix.GeneralLinearGroup.toLin' b).toEquiv).symm
  exact fun hdvd ↦ not_sq_dvd_card_GL30 (hdvd.trans (hcard ▸ hdvd1))

/-! ### 2. Sylow-29 Conjugacy and Intertwining Monomial Equivalence -/

private def conjMonomialEquiv {ι₁ ι₂ : Type*}
    (M₀ : (ι₁ → ZMod 3) ≃ₗ[ZMod 3] (ι₂ → ZMod 3)) :
    ((ι₁ → ZMod 3) ≃ₗ[ZMod 3] (ι₁ → ZMod 3)) ≃*
      ((ι₂ → ZMod 3) ≃ₗ[ZMod 3] (ι₂ → ZMod 3)) where
  toFun f := (M₀.symm.trans f).trans M₀
  invFun g := (M₀.trans g).trans M₀.symm
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' f₁ f₂ := by ext x; rw [LinearEquiv.mul_eq_trans, LinearEquiv.mul_eq_trans]; simp

private def conjMonomialAut {ι₁ ι₂ : Type*}
    {C₁ : TauCeti.LinearCode (ZMod 3) ι₁} {C₂ : TauCeti.LinearCode (ZMod 3) ι₂}
    (u₀ : ι₁ → (ZMod 3)ˣ) (e₀ : ι₁ ≃ ι₂)
    (he₀ : C₁.map (TauCeti.monomialEquiv u₀ e₀ : (ι₁ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂)
    (m₁ : TauCeti.monomialAut C₁) : TauCeti.monomialAut C₂ :=
  ⟨conjMonomialEquiv (TauCeti.monomialEquiv u₀ e₀) m₁.1, by
    have ⟨hm₁_grp, hm₁_map⟩ := TauCeti.mem_monomialAut.mp m₁.2
    refine TauCeti.mem_monomialAut.mpr ⟨?_, ?_⟩
    · obtain ⟨u₁, σ₁, h₁⟩ := TauCeti.mem_monomialGroup.mp hm₁_grp
      rw [← h₁, TauCeti.mem_monomialGroup]
      refine ⟨fun i ↦ (u₀ (e₀.symm i))⁻¹ * u₁ (e₀.symm i) * u₀ (σ₁ (e₀.symm i)),
        (e₀.symm.trans σ₁).trans e₀, ?_⟩
      symm
      change ((TauCeti.monomialEquiv u₀ e₀).symm.trans
        (TauCeti.monomialEquiv u₁ σ₁)).trans (TauCeti.monomialEquiv u₀ e₀) = _
      rw [TauCeti.monomialEquiv_symm, TauCeti.monomialEquiv_trans,
        TauCeti.monomialEquiv_trans]; rfl
    · change C₂.map (((TauCeti.monomialEquiv u₀ e₀).symm.trans m₁.1).trans
        (TauCeti.monomialEquiv u₀ e₀) : (ι₂ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂
      rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp, Submodule.map_comp,
        (Submodule.map_symm_eq_iff _).2 he₀, hm₁_map, he₀]⟩

private lemma orderOf_conjMonomialAut {ι₁ ι₂ : Type*}
    {C₁ : TauCeti.LinearCode (ZMod 3) ι₁} {C₂ : TauCeti.LinearCode (ZMod 3) ι₂}
    (u₀ : ι₁ → (ZMod 3)ˣ) (e₀ : ι₁ ≃ ι₂)
    (he₀ : C₁.map (TauCeti.monomialEquiv u₀ e₀ : (ι₁ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂)
    (m₁ : TauCeti.monomialAut C₁) :
    orderOf (conjMonomialAut u₀ e₀ he₀ m₁) = orderOf m₁ := by
  rw [← Subgroup.orderOf_coe, conjMonomialAut, MulEquiv.orderOf_eq, Subgroup.orderOf_coe]

private lemma exists_order29_monomialAut_of_equiv {ι₁ ι₂ : Type*}
    {C₁ : TauCeti.LinearCode (ZMod 3) ι₁} {C₂ : TauCeti.LinearCode (ZMod 3) ι₂}
    (hEq : TauCeti.IsMonomialEquivalent C₁ C₂)
    (m₁ : TauCeti.monomialAut C₁) (hm₁ : orderOf m₁ = 29) :
    ∃ g : TauCeti.monomialAut C₂, orderOf g = 29 := by
  obtain ⟨u₀, e₀, he₀⟩ := TauCeti.isMonomialEquivalent_iff.mp hEq
  exact ⟨conjMonomialAut u₀ e₀ he₀ m₁, (orderOf_conjMonomialAut u₀ e₀ he₀ m₁).trans hm₁⟩

private lemma funCongrLeft_symm_pow_local {R ι : Type*} [Semiring R] (σ : Equiv.Perm ι) (k : ℕ) :
    (LinearEquiv.funCongrLeft R R σ.symm) ^ k = LinearEquiv.funCongrLeft R R (σ ^ k).symm := by
  induction k with
  | zero => ext x i; simp [Equiv.Perm.one_def]
  | succ k ih => rw [pow_succ, ih, pow_succ]; ext x i; rw [LinearEquiv.mul_eq_trans]; rfl

private lemma exists_intertwining_monomialEquiv {ι₁ ι₂ : Type*}
    {C₁ : TauCeti.LinearCode (ZMod 3) ι₁} {C₂ : TauCeti.LinearCode (ZMod 3) ι₂}
    (hEq : TauCeti.IsMonomialEquivalent C₁ C₂)
    {σ₁ : Equiv.Perm ι₁} {m₁ : TauCeti.monomialAut C₁}
    (hm₁_coe : m₁.1 = LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ₁.symm)
    (hm₁_ord : orderOf m₁ = 29)
    {σ₂ : Equiv.Perm ι₂} {m₂ : TauCeti.monomialAut C₂}
    (hm₂_coe : m₂.1 = LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ₂.symm)
    (hm₂_ord : orderOf m₂ = 29)
    (hsq₂ : ¬ 29 ^ 2 ∣ Nat.card (TauCeti.monomialAut C₂)) :
    ∃ (u : ι₁ → (ZMod 3)ˣ) (τ : ι₁ ≃ ι₂) (r : ℕ), 1 ≤ r ∧ r < 29 ∧
      C₁.map (TauCeti.monomialEquiv u τ : (ι₁ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂ ∧
      (∀ i : ι₁, τ (σ₁ i) = (σ₂ ^ r) (τ i)) ∧ (∀ i : ι₁, u (σ₁ i) = u i) := by
  classical
  obtain ⟨u₀, e₀, he₀⟩ := TauCeti.isMonomialEquivalent_iff.mp hEq
  let M₀ := TauCeti.monomialEquiv u₀ e₀
  let g := conjMonomialAut u₀ e₀ he₀ m₁
  have hg_ord : orderOf g = 29 := (orderOf_conjMonomialAut u₀ e₀ he₀ m₁).trans hm₁_ord
  obtain ⟨y, hy⟩ := TauCeti.exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd hsq₂ hm₂_ord hg_ord
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  let r : ℕ := (k % 29).toNat
  have hr_lt : r < 29 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 29)
    have := Int.emod_nonneg k (by decide : (29 : ℤ) ≠ 0); omega
  have hr_eq : (r : ℤ) = k % 29 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hm₂_pow : m₂ ^ 29 = 1 := hm₂_ord ▸ pow_orderOf_eq_one m₂
  have hy_pow : y * g * y⁻¹ = m₂ ^ r := by
    have hk_split : m₂ ^ k = (m₂ ^ (29 : ℤ)) ^ (k / 29) * m₂ ^ (r : ℤ) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 29, ← hr_eq, zpow_add, zpow_mul]
    have h29_eq : m₂ ^ (29 : ℤ) = 1 := by simpa using hm₂_pow
    rw [← hk, hk_split, h29_eq, zpow_natCast, one_zpow, one_mul]
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr_zero : r = 0 := by omega
    rw [hr_zero, pow_zero] at hy_pow
    have hg1 : g = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ y⁻¹ * z * y) hy_pow
    rw [hg1, orderOf_one] at hg_ord; omega
  obtain ⟨u_y, τ_y, hy_eq⟩ := TauCeti.mem_monomialGroup.mp (TauCeti.mem_monomialAut.mp y.2).1
  let u : ι₁ → (ZMod 3)ˣ := fun i ↦ u₀ i * u_y (e₀ i)
  let τ : ι₁ ≃ ι₂ := e₀.trans τ_y
  have hM_eq : M₀.trans y.1 = TauCeti.monomialEquiv u τ := by
    rw [← hy_eq, TauCeti.monomialEquiv_trans]
  have hmap : C₁.map
      (TauCeti.monomialEquiv u τ : (ι₁ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂ := by
    rw [← hM_eq, LinearEquiv.coe_trans, Submodule.map_comp, he₀,
      (TauCeti.mem_monomialAut.mp y.2).2]
  have hintertwine : ∀ x : ι₁ → ZMod 3, TauCeti.monomialEquiv u τ (m₁.1 x) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (σ₂ ^ r).symm
        (TauCeti.monomialEquiv u τ x) := fun x ↦ by
    have hpow_coe : (m₂ ^ r : TauCeti.monomialAut C₂).1 =
        LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (σ₂ ^ r).symm := by
      rw [Subgroup.coe_pow, hm₂_coe, funCongrLeft_symm_pow_local]
    have hconj_eval : (y * g * y⁻¹ : TauCeti.monomialAut C₂).1 (y.1 (M₀ x)) =
        TauCeti.monomialEquiv u τ (m₁.1 x) := by
      have h1 : (y * g * y⁻¹ : TauCeti.monomialAut C₂).1 =
          y.1 * g.1 * (y⁻¹ : TauCeti.monomialAut C₂).1 := rfl
      rw [h1, mul_apply_eq_comp, mul_apply_eq_comp]
      have hyinv : (y⁻¹ : TauCeti.monomialAut C₂).1 (y.1 (M₀ x)) = M₀ x :=
        congrArg (fun z : TauCeti.monomialAut C₂ ↦ z.1 (M₀ x)) (inv_mul_cancel y)
      rw [hyinv]; change y.1 (M₀ (m₁.1 (M₀.symm (M₀ x)))) = _
      rw [M₀.symm_apply_apply, ← hM_eq, LinearEquiv.trans_apply]
    have hrhs : (m₂ ^ r : TauCeti.monomialAut C₂).1 (y.1 (M₀ x)) =
        LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (σ₂ ^ r).symm
          (TauCeti.monomialEquiv u τ x) := by
      rw [hpow_coe, ← hM_eq, LinearEquiv.trans_apply]
    rw [← hconj_eval, ← hrhs, hy_pow]
  have hpoint : ∀ i : ι₁, τ (σ₁ i) = (σ₂ ^ r) (τ i) ∧ u (σ₁ i) = u i := fun i ↦ by
    have hi := congrFun (hintertwine (Pi.single i (1 : ZMod 3))) (τ (σ₁ i))
    simp only [hm₁_coe, TauCeti.monomialEquiv_apply, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hi
    have heq : τ.symm ((σ₂ ^ r).symm (τ (σ₁ i))) = i := by
      by_contra hne; rw [Pi.single_eq_of_ne hne, mul_zero] at hi; exact (u (σ₁ i)).ne_zero hi
    exact ⟨(Equiv.symm_apply_eq (σ₂ ^ r)).mp <| by
      have h1 := congrArg τ heq; rwa [τ.apply_symm_apply] at h1,
      by rw [heq, Pi.single_eq_same, mul_one] at hi; exact Units.ext hi⟩
  exact ⟨u, τ, r, hr_pos, hr_lt, hmap, fun i ↦ (hpoint i).1, fun i ↦ (hpoint i).2⟩

/-! ### 3. Order-29 Orbit Decomposition and the Two-Orbit Even Subcode -/

private structure Orbit29Decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode (ZMod 3) ι) (σ : Equiv.Perm ι) where
  toEquiv : (Bool ⊕ (Bool × ZMod 29)) ≃ ι
  fix_eq : ∀ b : Bool, σ (toEquiv (Sum.inl b)) = toEquiv (Sum.inl b)
  orb_eq : ∀ (b : Bool) (j : ZMod 29),
    σ (toEquiv (Sum.inr (b, j))) = toEquiv (Sum.inr (b, j + 1))

private def Orbit29Decomp.fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    (b : Bool) : ι := d.toEquiv (Sum.inl b)

private def Orbit29Decomp.orb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    (b : Bool) (j : ZMod 29) : ι := d.toEquiv (Sum.inr (b, j))

private lemma perm_pow_orb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    (b : Bool) (j : ZMod 29) (k : ℕ) : (σ ^ k) (d.orb b j) = d.orb b (j + (k : ZMod 29)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Orbit29Decomp.orb, d.orb_eq, Nat.cast_succ]
    dsimp only [Orbit29Decomp.orb]; rw [add_assoc]

private lemma orbit_intertwine_structure {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {C₁ : TauCeti.LinearCode (ZMod 3) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 3) ι₂} {σ₁ : Equiv.Perm ι₁} {σ₂ : Equiv.Perm ι₂}
    (d₁ : Orbit29Decomp C₁ σ₁) (d₂ : Orbit29Decomp C₂ σ₂) {u : ι₁ → (ZMod 3)ˣ}
    {τ : ι₁ ≃ ι₂} {r : ℕ} (hr1 : 1 ≤ r) (hr29 : r < 29)
    (hτ : ∀ i : ι₁, τ (σ₁ i) = (σ₂ ^ r) (τ i)) (hu : ∀ i : ι₁, u (σ₁ i) = u i) :
    (∀ b₂ : Bool, ∃ b₁ : Bool, τ (d₁.fix b₁) = d₂.fix b₂) ∧
    (∃ (φ : Equiv.Perm Bool) (c : Bool → ZMod 29),
      ∀ (b : Bool) (j : ZMod 29), τ (d₁.orb b j) = d₂.orb (φ b) (c b + (r : ZMod 29) * j)) ∧
    (∀ (b : Bool) (j : ZMod 29), u (d₁.orb b j) = u (d₁.orb b 0)) := by
  have hr_ne0 : (r : ZMod 29) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hr1 ((ZMod.natCast_eq_zero_iff r 29).mp h0); omega
  have hτ_pow : ∀ (k : ℕ) (i : ι₁), τ ((σ₁ ^ k) i) = (σ₂ ^ (r * k)) (τ i) := fun k i ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hτ, ih, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.mul_succ, add_comm r]
  have hu_pow : ∀ (k : ℕ) (i : ι₁), u ((σ₁ ^ k) i) = u i := fun k i ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hu, ih]
  have hu_orb : ∀ (b : Bool) (j : ZMod 29), u (d₁.orb b j) = u (d₁.orb b 0) := fun b j ↦ by
    rw [show d₁.orb b j = (σ₁ ^ j.val) (d₁.orb b 0) from by
      rw [perm_pow_orb, zero_add, ZMod.natCast_zmod_val], hu_pow]
  have hfix_fwd : ∀ b₁ : Bool, ∃ b₂ : Bool, τ (d₁.fix b₁) = d₂.fix b₂ := fun b₁ ↦ by
    cases h : d₂.toEquiv.symm (τ (d₁.fix b₁)) with
    | inl b₂ => exact ⟨b₂, (d₂.toEquiv.apply_symm_apply _).symm.trans (congrArg d₂.toEquiv h)⟩
    | inr p =>
      exfalso
      have hp : τ (d₁.fix b₁) = d₂.orb p.1 p.2 :=
        (d₂.toEquiv.apply_symm_apply _).symm.trans (congrArg d₂.toEquiv h)
      have h1 := hτ (d₁.fix b₁)
      rw [Orbit29Decomp.fix, d₁.fix_eq, ← Orbit29Decomp.fix, hp, perm_pow_orb] at h1
      have h2 := d₂.toEquiv.injective h1; simp only [Sum.inr.injEq, Prod.mk.injEq] at h2
      exact hr_ne0 (by linear_combination -h2.2)
  have hfix_bij : ∀ b₂ : Bool, ∃ b₁ : Bool, τ (d₁.fix b₁) = d₂.fix b₂ := by
    let f : Bool → Bool := fun b₁ ↦ (hfix_fwd b₁).choose
    have hf_spec : ∀ b₁, τ (d₁.fix b₁) = d₂.fix (f b₁) := fun b₁ ↦ (hfix_fwd b₁).choose_spec
    have hf_inj : Function.Injective f := fun a b hab ↦ by
      have h1 : τ (d₁.fix a) = τ (d₁.fix b) := by rw [hf_spec a, hf_spec b, hab]
      exact Sum.inl.inj (d₁.toEquiv.injective (τ.injective h1))
    intro b₂; obtain ⟨b₁, hb₁⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 b₂
    exact ⟨b₁, by rw [hf_spec b₁, hb₁]⟩
  have horb0 : ∀ b : Bool,
      ∃ (b' : Bool) (c0 : ZMod 29), τ (d₁.orb b 0) = d₂.orb b' c0 := fun b ↦ by
    cases h : d₂.toEquiv.symm (τ (d₁.orb b 0)) with
    | inr p =>
      exact ⟨p.1, p.2, (d₂.toEquiv.apply_symm_apply _).symm.trans (congrArg d₂.toEquiv h)⟩
    | inl b₂ =>
      exfalso; obtain ⟨b₁, hb₁⟩ := hfix_bij b₂
      have h2 := d₁.toEquiv.injective (τ.injective
        (hb₁.trans ((congrArg d₂.toEquiv h).symm.trans (d₂.toEquiv.apply_symm_apply _))))
      simp at h2
  let φ0 : Bool → Bool := fun b ↦ (horb0 b).choose
  let c : Bool → ZMod 29 := fun b ↦ (horb0 b).choose_spec.choose
  have hφc : ∀ b : Bool, τ (d₁.orb b 0) = d₂.orb (φ0 b) (c b) :=
    fun b ↦ (horb0 b).choose_spec.choose_spec
  have hφ_inj : Function.Injective φ0 := fun b₁ b₂ h12 ↦ by
    by_contra hne
    let k : ℕ := ((c b₂ - c b₁) * (r : ZMod 29)⁻¹).val
    have hk_eq : (r : ZMod 29) * (k : ZMod 29) = c b₂ - c b₁ := by
      simp only [k, ZMod.natCast_zmod_val]
      rw [mul_comm (r : ZMod 29), mul_assoc, inv_mul_cancel₀ hr_ne0, mul_one]
    have hstep : τ (d₁.orb b₁ (k : ZMod 29)) = τ (d₁.orb b₂ 0) := by
      rw [show d₁.orb b₁ (k : ZMod 29) = (σ₁ ^ k) (d₁.orb b₁ 0) from by
        rw [perm_pow_orb, zero_add], hτ_pow k, hφc b₁, perm_pow_orb, Nat.cast_mul, hk_eq,
        add_sub_cancel, h12, hφc b₂]
    have h3 := d₁.toEquiv.injective (τ.injective hstep)
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h3; exact hne h3.1
  let φ : Equiv.Perm Bool := Equiv.ofBijective φ0 (Finite.injective_iff_bijective.mp hφ_inj)
  refine ⟨hfix_bij, ⟨φ, c, fun b j ↦ ?_⟩, hu_orb⟩
  rw [show d₁.orb b j = (σ₁ ^ j.val) (d₁.orb b 0) from by
    rw [perm_pow_orb, zero_add, ZMod.natCast_zmod_val],
    hτ_pow j.val, hφc b, perm_pow_orb, Nat.cast_mul, ZMod.natCast_zmod_val]; rfl

private def evenSubcode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ) :
    Submodule (ZMod 3) (ι → ZMod 3) where
  carrier := {x | x ∈ C ∧ (∀ b : Bool, x (d.fix b) = 0) ∧
    (∀ b : Bool, ∑ j : ZMod 29, x (d.orb b j) = 0)}
  zero_mem' := ⟨C.zero_mem, fun _ ↦ rfl, fun _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hxf, hxo⟩ ⟨hy, hyf, hyo⟩
    refine ⟨C.add_mem hx hy, fun b ↦ by simp [hxf b, hyf b], fun b ↦ ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hxo b, hyo b, add_zero]
  smul_mem' := by
    rintro a x ⟨hx, hxf, hxo⟩
    refine ⟨C.smul_mem a hx, fun b ↦ by simp [hxf b], fun b ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxo b, mul_zero]

private lemma evenSubcode_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ) :
    evenSubcode d ≤ C := fun _ hx ↦ hx.1

private lemma perm_apply_mem_evenSubcode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    {m : TauCeti.monomialAut C} (hm : m.1 = LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm)
    {x : ι → ZMod 3} (hx : x ∈ evenSubcode d) :
    LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm x ∈ evenSubcode d := by
  refine ⟨by rw [← hm]; exact TauCeti.apply_mem_of_mem_monomialAut m.2 hx.1,
    fun b ↦ ?_, fun b ↦ ?_⟩
  · have hfix : σ.symm (d.fix b) = d.fix b :=
      (Equiv.symm_apply_eq σ).mpr (by rw [Orbit29Decomp.fix, d.fix_eq])
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hfix, hx.2.1 b]
  · have horb : ∀ j : ZMod 29, σ.symm (d.orb b j) = d.orb b (j - 1) := fun j ↦
      (Equiv.symm_apply_eq σ).mpr (by
        change d.toEquiv (Sum.inr (b, j)) = σ (d.toEquiv (Sum.inr (b, j - 1)))
        rw [d.orb_eq, sub_add_cancel])
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, horb]
    exact (Equiv.sum_comp (Equiv.subRight (1 : ZMod 29)) (fun k ↦ x (d.orb b k))).trans (hx.2.2 b)

private lemma monomialEquiv_mem_evenSubcode {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {C₁ : TauCeti.LinearCode (ZMod 3) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 3) ι₂} {σ₁ : Equiv.Perm ι₁} {σ₂ : Equiv.Perm ι₂}
    (d₁ : Orbit29Decomp C₁ σ₁) (d₂ : Orbit29Decomp C₂ σ₂) {u : ι₁ → (ZMod 3)ˣ} {τ : ι₁ ≃ ι₂}
    {r : ℕ} (hr1 : 1 ≤ r) (hr29 : r < 29)
    (hmap : C₁.map (TauCeti.monomialEquiv u τ : (ι₁ → ZMod 3) →ₗ[ZMod 3] (ι₂ → ZMod 3)) = C₂)
    (hfix : ∀ b₂ : Bool, ∃ b₁ : Bool, τ (d₁.fix b₁) = d₂.fix b₂)
    {φ : Equiv.Perm Bool} {c : Bool → ZMod 29}
    (horb : ∀ (b : Bool) (j : ZMod 29), τ (d₁.orb b j) = d₂.orb (φ b) (c b + (r : ZMod 29) * j))
    (hu : ∀ (b : Bool) (j : ZMod 29), u (d₁.orb b j) = u (d₁.orb b 0))
    {x : ι₁ → ZMod 3} (hx : x ∈ evenSubcode d₁) :
    TauCeti.monomialEquiv u τ x ∈ evenSubcode d₂ := by
  have hr_ne0 : (r : ZMod 29) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hr1 ((ZMod.natCast_eq_zero_iff r 29).mp h0); omega
  refine ⟨by rw [← hmap]; exact Submodule.mem_map_of_mem hx.1, fun b₂ ↦ ?_, fun b₂ ↦ ?_⟩
  · obtain ⟨b₁, hb₁⟩ := hfix b₂
    rw [TauCeti.monomialEquiv_apply, (Equiv.symm_apply_eq τ).mpr hb₁.symm, hx.2.1 b₁, mul_zero]
  · let b₁ := φ.symm b₂
    let e : ZMod 29 ≃ ZMod 29 :=
      (Equiv.mulLeft₀ (r : ZMod 29) hr_ne0).trans (Equiv.addLeft (c b₁))
    have he_orb : ∀ j : ZMod 29, τ.symm (d₂.orb b₂ (e j)) = d₁.orb b₁ j := fun j ↦
      (Equiv.symm_apply_eq τ).mpr (by rw [horb b₁ j, φ.apply_symm_apply]; rfl)
    rw [← Equiv.sum_comp e (fun k ↦ (TauCeti.monomialEquiv u τ x) (d₂.orb b₂ k))]
    simp only [TauCeti.monomialEquiv_apply, he_orb, hu b₁, ← Finset.mul_sum, hx.2.2 b₁, mul_zero]

/-! ### 4. Cyclotomic Field `K29`, Rank-1 Theorem, and `γ`-Invariant -/

private lemma orderOf_three_zmod29 : orderOf (3 : ZMod 29) = 28 := by
  rw [orderOf_eq_iff (by decide : 0 < 28)]
  exact ⟨by decide, fun m hm28 hm0 ↦
    (by decide : ∀ k : Fin 28, 0 < k.1 → (3 : ZMod 29) ^ k.1 ≠ 1) ⟨m, hm28⟩ hm0⟩

private lemma irreducible_cyclotomic_29_zmod3 :
    Irreducible (Polynomial.cyclotomic 29 (ZMod 3)) := by
  set Φ : Polynomial (ZMod 3) := Polynomial.cyclotomic 29 (ZMod 3)
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic 29 (ZMod 3)
  have hΦ_deg : Φ.natDegree = 28 := by
    dsimp only [Φ]; rw [Polynomial.natDegree_cyclotomic]; decide
  have hΦ_nu : ¬ IsUnit Φ := fun ⟨u, hu⟩ ↦ by
    have hmul : Φ * (u⁻¹ : (Polynomial (ZMod 3))ˣ) = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hinv0 : ((u⁻¹ : (Polynomial (ZMod 3))ˣ) : Polynomial (ZMod 3)) ≠ 0 := Units.ne_zero _
    have hdeg := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul hΦ_monic.ne_zero hinv0, hΦ_deg, Polynomial.natDegree_one] at hdeg
    omega
  obtain ⟨P, hP_irr, hP_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hΦ_nu hΦ_monic.ne_zero
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  have : Module.Finite (ZMod 3) (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis hP_irr.ne_zero).finite
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  have : NeZero (29 : AdjoinRoot P) := ⟨by
    have h29 : (29 : AdjoinRoot P) = algebraMap (ZMod 3) (AdjoinRoot P) (29 : ZMod 3) :=
      (map_ofNat (algebraMap (ZMod 3) (AdjoinRoot P)) 29).symm
    rw [h29]
    exact (map_ne_zero _).mpr (by decide : (29 : ZMod 3) ≠ 0)⟩
  let ζ : AdjoinRoot P := AdjoinRoot.root P
  have hζ_P : Polynomial.aeval ζ P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hζ_Φ : Polynomial.aeval ζ Φ = 0 := by rw [hQ, map_mul, hζ_P, zero_mul]
  have hζ_root : (Polynomial.cyclotomic 29 (AdjoinRoot P)).IsRoot ζ := by
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic 29 (algebraMap (ZMod 3) (AdjoinRoot P)),
      ← Polynomial.eval₂_eq_eval_map]
    exact hζ_Φ
  have hζ : IsPrimitiveRoot ζ 29 := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
  have hdeg_min : (minpoly (ZMod 3) ζ).natDegree = 28 := by
    rw [PaperLib.FiniteField.natDegree_minpoly_of_isPrimitiveRoot (ZMod 3) hζ, ZMod.card]
    exact orderOf_three_zmod29
  have h28_le : 28 ≤ P.natDegree :=
    hdeg_min ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 3) ζ hζ_P) hP_irr.ne_zero
  have hP_le : P.natDegree ≤ 28 :=
    hΦ_deg ▸ Polynomial.natDegree_le_of_dvd ⟨Q, hQ⟩ hΦ_monic.ne_zero
  have hQ0 : Q ≠ 0 := fun h0 ↦ hΦ_monic.ne_zero (by rw [hQ, h0, mul_zero])
  have hQdeg : Q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hP_irr.ne_zero hQ0, hΦ_deg] at h1; omega
  have hQunit : IsUnit Q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg, Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hQ0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg, h0, map_zero])
  exact Associated.irreducible ⟨hQunit.unit, by rw [IsUnit.unit_spec, ← hQ]⟩ hP_irr

local instance instFactIrrCyclotomic29 :
    Fact (Irreducible (Polynomial.cyclotomic 29 (ZMod 3))) := ⟨irreducible_cyclotomic_29_zmod3⟩

private abbrev K29 : Type := AdjoinRoot (Polynomial.cyclotomic 29 (ZMod 3))

private noncomputable def alpha29 : K29 := AdjoinRoot.root (Polynomial.cyclotomic 29 (ZMod 3))

local instance instCharPK29 : CharP (AdjoinRoot (Polynomial.cyclotomic 29 (ZMod 3))) 3 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 3) _).injective 3

private lemma alpha29_sum_zmod : ∑ j : ZMod 29, alpha29 ^ j.val = 0 := by
  have h1 : Polynomial.aeval alpha29
      (∑ i ∈ Finset.range 29, (Polynomial.X : Polynomial (ZMod 3)) ^ i) = 0 := by
    rw [← Polynomial.cyclotomic_prime (ZMod 3) 29, alpha29, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self]
  change ∑ i : Fin 29, alpha29 ^ i.1 = 0
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [map_sum, map_pow, Polynomial.aeval_X] using h1

private lemma alpha29_pow_29 : alpha29 ^ 29 = 1 := by
  have h1 : Polynomial.aeval alpha29 ((Polynomial.X : Polynomial (ZMod 3)) ^ 29 - 1) = 0 := by
    rw [← Polynomial.cyclotomic_prime_mul_X_sub_one (ZMod 3) 29, map_mul, alpha29,
      AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one] at h1; exact sub_eq_zero.mp h1

private lemma alpha29_pow_zmod_natCast (n : ℕ) : alpha29 ^ ((n : ZMod 29).val) = alpha29 ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n 29, pow_add, pow_mul, alpha29_pow_29, one_pow, one_mul]

private lemma alpha29_pow_zmod_add (x y : ZMod 29) :
    alpha29 ^ (x + y).val = alpha29 ^ x.val * alpha29 ^ y.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_add,
    alpha29_pow_zmod_natCast, pow_add]

private lemma alpha29_pow_zmod_mul_nat (k : ℕ) (j : ZMod 29) :
    alpha29 ^ ((k : ZMod 29) * j).val = (alpha29 ^ j.val) ^ k := by
  conv_lhs => rw [← ZMod.natCast_zmod_val j, ← Nat.cast_mul, alpha29_pow_zmod_natCast,
    mul_comm k, pow_mul]

private lemma finrank_K29 : Module.finrank (ZMod 3) K29 = 28 := by
  rw [(AdjoinRoot.powerBasis' (Polynomial.cyclotomic.monic 29 (ZMod 3))).finrank]
  change (Polynomial.cyclotomic 29 (ZMod 3)).natDegree = 28
  rw [Polynomial.natDegree_cyclotomic]; decide

private lemma add_pow_three_pow (m : ℕ) (x y : K29) :
    (x + y) ^ 3 ^ m = x ^ 3 ^ m + y ^ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char (x ^ 3 ^ m) (y ^ 3 ^ m) 3]

private noncomputable def frobPowHom (m : ℕ) : K29 →+* K29 where
  toFun x := x ^ 3 ^ m
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero m (by decide))
  map_add' x y := add_pow_three_pow m x y

private lemma frobPowHom_algebraMap (m : ℕ) (c : ZMod 3) :
    frobPowHom m (algebraMap (ZMod 3) K29 c) = algebraMap (ZMod 3) K29 c := by
  change (algebraMap (ZMod 3) K29 c) ^ 3 ^ m = algebraMap (ZMod 3) K29 c
  have hc : c ^ 3 ^ m = c := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih]; exact (by decide : ∀ z : ZMod 3, z ^ 3 = z) c
  rw [← map_pow, hc]

private noncomputable def orbitEval (v : ZMod 29 → ZMod 3) : K29 :=
  ∑ j : ZMod 29, algebraMap (ZMod 3) K29 (v j) * alpha29 ^ j.val

private lemma orbitEval_add (u v : ZMod 29 → ZMod 3) :
    orbitEval (u + v) = orbitEval u + orbitEval v := by
  simp only [orbitEval, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma orbitEval_smul (c : ZMod 3) (v : ZMod 29 → ZMod 3) :
    orbitEval (c • v) = algebraMap (ZMod 3) K29 c * orbitEval v := by
  simp only [orbitEval, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma orbitEval_shift (v : ZMod 29 → ZMod 3) :
    orbitEval (fun j ↦ v (j - 1)) = alpha29 * orbitEval v := by
  rw [orbitEval, orbitEval, Finset.mul_sum, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod 29))
    (fun k : ZMod 29 ↦ alpha29 * (algebraMap (ZMod 3) K29 (v k) * alpha29 ^ k.val))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : alpha29 ^ j.val = alpha29 ^ (j - 1).val * alpha29 := calc
    alpha29 ^ j.val = alpha29 ^ ((j - 1) + 1).val := by rw [sub_add_cancel]
    _ = alpha29 ^ (j - 1).val * alpha29 ^ (1 : ZMod 29).val := alpha29_pow_zmod_add _ _
    _ = alpha29 ^ (j - 1).val * alpha29 := by rw [ZMod.val_one, pow_one]
  simp only [Equiv.subRight_apply]; rw [hpow]; ring

private lemma orbitEval_eq_zero_iff (v : ZMod 29 → ZMod 3) :
    orbitEval v = 0 ↔ ∀ j : ZMod 29, v j = v 0 := by
  constructor
  · intro hv
    let P : Polynomial (ZMod 3) := ∑ j : ZMod 29, Polynomial.C (v j - v 0) * Polynomial.X ^ j.val
    have haeval : Polynomial.aeval alpha29 P = 0 := by
      simp only [P, map_sum, map_mul, map_sub, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, alpha29_sum_zmod, mul_zero, sub_zero]
      exact hv
    rw [alpha29, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at haeval
    obtain ⟨Q, hPQ⟩ := haeval
    have hdegP : P.natDegree ≤ 28 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (ZMod.val_lt j))
    have hQ : ∃ c : ZMod 3, Q = Polynomial.C c := by
      by_cases hQ0 : Q = 0
      · exact ⟨0, by simp [hQ0]⟩
      · have hdeg : (Polynomial.cyclotomic 29 (ZMod 3) * Q).natDegree = 28 + Q.natDegree := by
          rw [Polynomial.natDegree_mul (Polynomial.cyclotomic.monic 29 (ZMod 3)).ne_zero hQ0,
            Polynomial.natDegree_cyclotomic]; rfl
        exact ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero
          (by rw [hPQ, hdeg] at hdegP; omega)⟩
    obtain ⟨c, rfl⟩ := hQ
    have hcoeff0 : P.coeff 0 = 0 := by
      change (Polynomial.lcoeff (ZMod 3) 0) P = 0
      rw [map_sum, Finset.sum_eq_single (0 : ZMod 29)]
      · rw [sub_self, map_zero, zero_mul, map_zero]
      · intro j _ hj0
        change (Polynomial.C (v j - v 0) * Polynomial.X ^ j.val).coeff 0 = 0
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
        exact fun h ↦ absurd h.symm ((ZMod.val_injective (n := 29)).ne hj0)
      · simp
    have hPhi0 : (Polynomial.cyclotomic 29 (ZMod 3)).coeff 0 = 1 := by
      change (Polynomial.lcoeff (ZMod 3) 0) (Polynomial.cyclotomic 29 (ZMod 3)) = 1
      rw [Polynomial.cyclotomic_prime (ZMod 3) 29, map_sum, Finset.sum_eq_single 0]
      · change (Polynomial.X ^ 0 : Polynomial (ZMod 3)).coeff 0 = 1; simp
      · intro j _ hj0
        change (Polynomial.X ^ j : Polynomial (ZMod 3)).coeff 0 = 0
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff]; exact fun h ↦ absurd h.symm hj0
      · simp
    have hc0 : c = 0 := by
      have h1 := congrArg (fun f : Polynomial (ZMod 3) ↦ f.coeff 0) hPQ
      rw [hcoeff0, Polynomial.coeff_mul_C, hPhi0, one_mul] at h1; exact h1.symm
    have hP0 : P = 0 := by rw [hPQ, hc0, map_zero, mul_zero]
    intro j; have hj := congrArg (fun f : Polynomial (ZMod 3) ↦ f.coeff j.val) hP0
    change (Polynomial.lcoeff (ZMod 3) j.val) P = 0 at hj
    rw [map_sum, Finset.sum_eq_single j] at hj
    · change (Polynomial.C (v j - v 0) * Polynomial.X ^ j.val).coeff j.val = 0 at hj
      simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hj; exact sub_eq_zero.mp hj
    · intro k _ hkj
      change (Polynomial.C (v k - v 0) * Polynomial.X ^ k.val).coeff j.val = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun h ↦ absurd h.symm ((ZMod.val_injective (n := 29)).ne hkj)
    · simp
  · intro hv; rw [orbitEval]
    calc ∑ j : ZMod 29, algebraMap (ZMod 3) K29 (v j) * alpha29 ^ j.val
        = algebraMap (ZMod 3) K29 (v 0) * ∑ j : ZMod 29, alpha29 ^ j.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [hv j]
      _ = 0 := by rw [alpha29_sum_zmod, mul_zero]

private noncomputable def orbitPsi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ) :
    evenSubcode d →ₗ[ZMod 3] K29 × K29 where
  toFun x := (orbitEval (fun j ↦ x.1 (d.orb false j)), orbitEval (fun j ↦ x.1 (d.orb true j)))
  map_add' x y := Prod.ext
    (orbitEval_add (fun j ↦ x.1 (d.orb false j)) (fun j ↦ y.1 (d.orb false j)))
    (orbitEval_add (fun j ↦ x.1 (d.orb true j)) (fun j ↦ y.1 (d.orb true j)))
  map_smul' c x := Prod.ext
    (by change orbitEval (c • fun j ↦ x.1 (d.orb false j)) = _
        rw [orbitEval_smul, Algebra.smul_def]; rfl)
    (by change orbitEval (c • fun j ↦ x.1 (d.orb true j)) = _
        rw [orbitEval_smul, Algebra.smul_def]; rfl)

private lemma injective_orbitPsi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ) :
    Function.Injective (orbitPsi d) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have horb0 : ∀ b : Bool, ∀ j : ZMod 29, x.1 (d.orb b j) = 0 := fun b ↦ by
    have hconst : ∀ j : ZMod 29, x.1 (d.orb b j) = x.1 (d.orb b 0) := by
      cases b
      · exact (orbitEval_eq_zero_iff _).mp (congrArg Prod.fst hx)
      · exact (orbitEval_eq_zero_iff _).mp (congrArg Prod.snd hx)
    have hmul : (29 : ZMod 3) * x.1 (d.orb b 0) = 0 := calc
      (29 : ZMod 3) * x.1 (d.orb b 0) = ∑ _ : ZMod 29, x.1 (d.orb b 0) := by
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
      _ = ∑ j : ZMod 29, x.1 (d.orb b j) := Finset.sum_congr rfl fun j _ ↦ (hconst j).symm
      _ = 0 := x.2.2.2 b
    exact fun j ↦ (hconst j).trans ((mul_eq_zero.mp hmul).resolve_left (by decide))
  ext i; obtain ⟨s, rfl⟩ := d.toEquiv.surjective i
  rcases s with b | ⟨b, j⟩; exacts [x.2.2.1 b, horb0 b j]

private noncomputable def orbitSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    {m : TauCeti.monomialAut C} (hm : m.1 = LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm) :
    Submodule K29 (K29 × K29) where
  carrier := Set.range (orbitPsi d)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  smul_mem' := by
    rintro k _ ⟨x, rfl⟩
    have halpha : ∀ z : evenSubcode d,
        alpha29 • orbitPsi d z ∈ Set.range (orbitPsi d) := fun z ↦ by
      let z' : evenSubcode d := ⟨LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm z.1,
        perm_apply_mem_evenSubcode d hm z.2⟩
      refine ⟨z', ?_⟩
      have horb : ∀ b (j : ZMod 29), z'.1 (d.orb b j) = z.1 (d.orb b (j - 1)) := fun b j ↦ by
        have h1 : σ.symm (d.orb b j) = d.orb b (j - 1) := (Equiv.symm_apply_eq σ).mpr (by
          change d.toEquiv (Sum.inr (b, j)) = σ (d.toEquiv (Sum.inr (b, j - 1)))
          rw [d.orb_eq, sub_add_cancel])
        simp only [z', LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, h1]
      apply Prod.ext
      · change orbitEval (fun j ↦ z'.1 (d.orb false j)) =
          alpha29 * orbitEval (fun j ↦ z.1 (d.orb false j))
        simp_rw [horb false]; exact orbitEval_shift (fun j ↦ z.1 (d.orb false j))
      · change orbitEval (fun j ↦ z'.1 (d.orb true j)) =
          alpha29 * orbitEval (fun j ↦ z.1 (d.orb true j))
        simp_rw [horb true]; exact orbitEval_shift (fun j ↦ z.1 (d.orb true j))
    induction k using AdjoinRoot.induction_on with
    | ih P =>
      rw [← AdjoinRoot.aeval_eq]
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, add_smul]; obtain ⟨xp, hxp⟩ := hp; obtain ⟨xq, hxq⟩ := hq
        exact ⟨xp + xq, by rw [map_add, hxp, hxq]⟩
      | monomial n a =>
        have hroot : AdjoinRoot.root (Polynomial.cyclotomic 29 (ZMod 3)) = alpha29 := rfl
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, hroot]
        have ha : (algebraMap (ZMod 3) K29 a) • orbitPsi d x ∈ Set.range (orbitPsi d) :=
          ⟨a • x, (map_smul (orbitPsi d) a x).trans (algebraMap_smul K29 a (orbitPsi d x)).symm⟩
        induction n with
        | zero => rw [pow_zero, mul_one]; exact ha
        | succ n ihn =>
          obtain ⟨y, hy⟩ := ihn
          rw [pow_succ, ← mul_assoc, mul_comm _ alpha29, mul_smul, ← hy]; exact halpha y

private lemma finrank_orbitSubmodule_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    {m : TauCeti.monomialAut C} (hm : m.1 = LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) σ.symm)
    (hfin : Module.finrank (ZMod 3) C = 30) (hne : ∃ w ∈ evenSubcode d, w ≠ 0) :
    Module.finrank K29 (orbitSubmodule d hm) = 1 := by
  let W := orbitSubmodule d hm
  let e : evenSubcode d ≃ₗ[ZMod 3] W.restrictScalars (ZMod 3) :=
    (LinearEquiv.ofInjective (orbitPsi d) (injective_orbitPsi d)).trans (LinearEquiv.ofEq _ _ rfl)
  have hle_30 : Module.finrank (ZMod 3) W ≤ 30 := by
    change Module.finrank (ZMod 3) (W.restrictScalars (ZMod 3)) ≤ 30
    rw [← e.finrank_eq, ← hfin]; exact Submodule.finrank_mono (evenSubcode_le d)
  have htower : 28 * Module.finrank K29 W = Module.finrank (ZMod 3) W := by
    rw [← finrank_K29]; exact Module.finrank_mul_finrank (ZMod 3) K29 W
  have hpos : 0 < Module.finrank K29 W := by
    rw [Module.finrank_pos_iff, nontrivial_iff_exists_ne (0 : W)]; obtain ⟨w, hw, hw0⟩ := hne
    refine ⟨⟨orbitPsi d ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩⟩, fun h0 ↦ hw0 ?_⟩
    exact congrArg Subtype.val ((injective_orbitPsi d)
      ((congrArg Subtype.val h0).trans (map_zero (orbitPsi d)).symm))
  change Module.finrank K29 W = 1; omega

private noncomputable def invariantGamma (β : K29) : K29 := (β ^ 29 + (β ^ 29)⁻¹) ^ 2

private lemma eval₂_invariantGamma_of_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {C₁ : TauCeti.LinearCode (ZMod 3) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 3) ι₂} (hsd₂ : C₂.IsSelfDual)
    (hfin₂ : Module.finrank (ZMod 3) C₂ = 30)
    (hdist₂ : ∀ c ∈ C₂, c ≠ 0 → 3 ≤ hammingNorm c) {σ₁ : Equiv.Perm ι₁}
    {m₁ : TauCeti.monomialAut C₁} (hm₁_coe : m₁.1 = LinearEquiv.funCongrLeft (ZMod 3) _ σ₁.symm)
    (hm₁_ord : orderOf m₁ = 29) {σ₂ : Equiv.Perm ι₂} {m₂ : TauCeti.monomialAut C₂}
    (hm₂_coe : m₂.1 = LinearEquiv.funCongrLeft (ZMod 3) _ σ₂.symm) (hm₂_ord : orderOf m₂ = 29)
    (d₁ : Orbit29Decomp C₁ σ₁) (d₂ : Orbit29Decomp C₂ σ₂) {w₁ : ι₁ → ZMod 3}
    (hw₁ : w₁ ∈ evenSubcode d₁) (ha₁ : orbitEval (fun j ↦ w₁ (d₁.orb false j)) ≠ 0)
    (hb₁ : orbitEval (fun j ↦ w₁ (d₁.orb true j)) ≠ 0) {w₂ : ι₂ → ZMod 3}
    (hw₂ : w₂ ∈ evenSubcode d₂) (ha₂ : orbitEval (fun j ↦ w₂ (d₂.orb false j)) ≠ 0)
    (hEq : TauCeti.IsMonomialEquivalent C₁ C₂) :
    ∃ m : Fin 28,
      invariantGamma (orbitEval (fun j ↦ w₂ (d₂.orb true j)) /
        orbitEval (fun j ↦ w₂ (d₂.orb false j))) =
      (invariantGamma (orbitEval (fun j ↦ w₁ (d₁.orb true j)) /
        orbitEval (fun j ↦ w₁ (d₁.orb false j)))) ^ 3 ^ m.1 := by
  obtain ⟨u, τ, r, hr1, hr29, hmap, hτ, hu⟩ := exists_intertwining_monomialEquiv
    hEq hm₁_coe hm₁_ord hm₂_coe hm₂_ord (not_sq_dvd_card_monomialAut hsd₂ hfin₂ hdist₂)
  obtain ⟨hfix, ⟨φ, c, horb⟩, hu_orb⟩ := orbit_intertwine_structure d₁ d₂ hr1 hr29 hτ hu
  obtain ⟨m, hm⟩ := (by decide : ∀ r' : Fin 29, 0 < r'.1 →
    ∃ m : Fin 28, (3 : ZMod 29) ^ m.1 = (r'.1 : ZMod 29)) ⟨r, hr29⟩ hr1
  have hr_mod29 : (r : ZMod 29) = ((3 ^ m.1 : ℕ) : ZMod 29) := by
    simpa [Nat.cast_pow] using hm.symm
  let w₁' : ι₂ → ZMod 3 := TauCeti.monomialEquiv u τ w₁
  have hw₁' : w₁' ∈ evenSubcode d₂ :=
    monomialEquiv_mem_evenSubcode d₁ d₂ hr1 hr29 hmap hfix horb hu_orb hw₁
  have heval_orb : ∀ b : Bool, orbitEval (fun k ↦ w₁' (d₂.orb (φ b) k)) =
      algebraMap (ZMod 3) K29 (u (d₁.orb b 0) : ZMod 3) * alpha29 ^ (c b).val *
        (orbitEval (fun j ↦ w₁ (d₁.orb b j))) ^ 3 ^ m.1 := fun b ↦ by
    have hr_ne0 : (r : ZMod 29) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd hr1 ((ZMod.natCast_eq_zero_iff r 29).mp h0); omega
    let e : ZMod 29 ≃ ZMod 29 := (Equiv.mulLeft₀ (r : ZMod 29) hr_ne0).trans (Equiv.addLeft (c b))
    rw [orbitEval, ← Equiv.sum_comp e (fun k ↦ algebraMap (ZMod 3) K29 (w₁' (d₂.orb (φ b) k)) *
      alpha29 ^ k.val)]
    have he_symm : ∀ j : ZMod 29, τ.symm (d₂.orb (φ b) (e j)) = d₁.orb b j := fun j ↦
      (Equiv.symm_apply_eq τ).mpr (by rw [horb b j]; rfl)
    have hterm : ∀ j : ZMod 29,
        algebraMap (ZMod 3) K29 (w₁' (d₂.orb (φ b) (e j))) * alpha29 ^ (e j).val =
          (algebraMap (ZMod 3) K29 (u (d₁.orb b 0) : ZMod 3) * alpha29 ^ (c b).val) *
            (algebraMap (ZMod 3) K29 (w₁ (d₁.orb b j)) *
              (alpha29 ^ j.val) ^ 3 ^ m.1) := fun j ↦ by
      simp only [w₁', TauCeti.monomialEquiv_apply, he_symm, hu_orb b j, map_mul]
      have hpow : alpha29 ^ (e j).val = alpha29 ^ (c b).val * (alpha29 ^ j.val) ^ 3 ^ m.1 := by
        change alpha29 ^ (c b + (r : ZMod 29) * j).val = _
        rw [alpha29_pow_zmod_add, hr_mod29, alpha29_pow_zmod_mul_nat]
      rw [hpow]; ring
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    change _ = frobPowHom m.1 (orbitEval (fun j ↦ w₁ (d₁.orb b j)))
    rw [orbitEval, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, frobPowHom_algebraMap]; rfl
  let a₁ := orbitEval (fun j ↦ w₁ (d₁.orb false j))
  let b₁ := orbitEval (fun j ↦ w₁ (d₁.orb true j))
  let a₂ := orbitEval (fun j ↦ w₂ (d₂.orb false j))
  let b₂ := orbitEval (fun j ↦ w₂ (d₂.orb true j))
  let xF := orbitEval (fun k ↦ w₁' (d₂.orb false k))
  let xT := orbitEval (fun k ↦ w₁' (d₂.orb true k))
  have hfinW₂ : Module.finrank K29 (orbitSubmodule d₂ hm₂_coe) = 1 :=
    finrank_orbitSubmodule_eq_one d₂ hm₂_coe hfin₂
      ⟨w₂, hw₂, fun h0 ↦ ha₂ (by simp [orbitEval, h0])⟩
  have hspan : Submodule.span K29 {orbitPsi d₂ ⟨w₂, hw₂⟩} = orbitSubmodule d₂ hm₂_coe := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact ⟨⟨w₂, hw₂⟩, rfl⟩
    · rw [finrank_span_singleton fun h0 ↦ ha₂ (congrArg Prod.fst h0), hfinW₂]
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hspan ▸ ⟨⟨w₁', hw₁'⟩, rfl⟩ :
    orbitPsi d₂ ⟨w₁', hw₁'⟩ ∈ Submodule.span K29 {orbitPsi d₂ ⟨w₂, hw₂⟩})
  have hxF_eq : xF = algebraMap (ZMod 3) K29 (u (d₁.orb (φ.symm false) 0) : ZMod 3) *
      alpha29 ^ (c (φ.symm false)).val *
        (orbitEval (fun j ↦ w₁ (d₁.orb (φ.symm false) j))) ^ 3 ^ m.1 := by
    have h := heval_orb (φ.symm false); rwa [φ.apply_symm_apply] at h
  have hxT_eq : xT = algebraMap (ZMod 3) K29 (u (d₁.orb (φ.symm true) 0) : ZMod 3) *
      alpha29 ^ (c (φ.symm true)).val *
        (orbitEval (fun j ↦ w₁ (d₁.orb (φ.symm true) j))) ^ 3 ^ m.1 := by
    have h := heval_orb (φ.symm true); rwa [φ.apply_symm_apply] at h
  have hz_nz : ∀ q : Bool, orbitEval (fun j ↦ w₁ (d₁.orb q j)) ≠ 0 := by
    rintro (_ | _) <;> [exact ha₁; exact hb₁]
  have hα_nz : alpha29 ≠ 0 := fun ha0 ↦ zero_ne_one <| by
    have h1 := alpha29_pow_29; rwa [ha0, zero_pow (by decide)] at h1
  have hxF_nz : xF ≠ 0 := hxF_eq ▸ mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (u _).ne_zero)
    (pow_ne_zero _ hα_nz)) (pow_ne_zero _ (hz_nz _))
  have hlamF : lam * a₂ = xF := congrArg Prod.fst hlam
  have hlamT : lam * b₂ = xT := congrArg Prod.snd hlam
  have hlam_nz : lam ≠ 0 := fun h0 ↦ hxF_nz (by rw [← hlamF, h0, zero_mul])
  have hratio : b₂ / a₂ = xT / xF := by
    rw [← hlamT, ← hlamF, mul_div_mul_left _ _ hlam_nz]
  have hunit_sq : ∀ v : (ZMod 3)ˣ,
      ((algebraMap (ZMod 3) K29 (v : ZMod 3)) ^ 29) ^ 2 = 1 := fun v ↦ by
    have hv : (v : ZMod 3) ^ 2 = 1 :=
      (by decide : ∀ z : ZMod 3, z ≠ 0 → z ^ 2 = 1) (v : ZMod 3) v.ne_zero
    rw [← pow_mul, mul_comm 29 2, pow_mul, ← map_pow, ← map_pow, hv, one_pow, map_one]
  let ε : K29 := (algebraMap (ZMod 3) K29 (u (d₁.orb (φ.symm true) 0) : ZMod 3) ^ 29) /
    (algebraMap (ZMod 3) K29 (u (d₁.orb (φ.symm false) 0) : ZMod 3) ^ 29)
  have hε : ε ^ 2 = 1 := by rw [div_pow, hunit_sq, hunit_sq, div_one]
  have hα29 : ∀ k : ℕ, (alpha29 ^ k) ^ 29 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm k 29, pow_mul, alpha29_pow_29, one_pow]
  have hs2_eq : (b₂ / a₂) ^ 29 = ε * ((orbitEval (fun j ↦ w₁ (d₁.orb (φ.symm true) j)) /
      orbitEval (fun j ↦ w₁ (d₁.orb (φ.symm false) j))) ^ 29) ^ 3 ^ m.1 := by
    rw [hratio, hxT_eq, hxF_eq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hα29, hα29,
      mul_one, mul_one, ← pow_mul, ← pow_mul, mul_comm (3 ^ m.1) 29, pow_mul, pow_mul,
      mul_div_mul_comm]; congr 1; rw [← div_pow, ← div_pow]
  have hε_inv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hε)
  refine ⟨m, ?_⟩
  change invariantGamma (b₂ / a₂) = (invariantGamma (b₁ / a₁)) ^ 3 ^ m.1
  simp only [invariantGamma]; set s₁ := (b₁ / a₁) ^ 29; set s₂ := (b₂ / a₂) ^ 29
  have hsum : s₂ + s₂⁻¹ = ε * (s₁ + s₁⁻¹) ^ 3 ^ m.1 := by
    cases hφs : φ.symm false
    · have hφt : φ.symm true = true := Bool.eq_true_of_not_eq_false fun h ↦
        Bool.false_ne_true (φ.symm.injective (hφs.trans h.symm))
      have hs2 : s₂ = ε * s₁ ^ 3 ^ m.1 := by simpa [s₂, s₁, a₁, b₁, hφs, hφt] using hs2_eq
      rw [hs2, mul_inv, hε_inv, ← inv_pow, ← mul_add, ← add_pow_three_pow]
    · have hφt : φ.symm true = false := Bool.eq_false_of_not_eq_true fun h ↦
        Bool.false_ne_true (φ.symm.injective (hφs.trans h.symm))
      have hs2 : s₂ = ε * (s₁⁻¹) ^ 3 ^ m.1 := by
        have h := hs2_eq; rw [hφs, hφt] at h
        change s₂ = ε * ((a₁ / b₁) ^ 29) ^ 3 ^ m.1 at h; rwa [← inv_div b₁ a₁, inv_pow] at h
      have hinv_s1 : (s₁⁻¹ ^ 3 ^ m.1)⁻¹ = s₁ ^ 3 ^ m.1 := by rw [← inv_pow, inv_inv]
      rw [hs2, mul_inv, hε_inv, hinv_s1, ← mul_add, add_comm (s₁⁻¹ ^ _), ← add_pow_three_pow]
  rw [hsum, mul_pow, hε, one_mul, ← pow_mul, mul_comm (3 ^ m.1) 2, pow_mul]

private lemma not_isMonomialEquivalent_of_poly_sep {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {C₁ : TauCeti.LinearCode (ZMod 3) ι₁}
    {C₂ : TauCeti.LinearCode (ZMod 3) ι₂} (hsd₂ : C₂.IsSelfDual)
    (hfin₂ : Module.finrank (ZMod 3) C₂ = 30)
    (hdist₂ : ∀ c ∈ C₂, c ≠ 0 → 3 ≤ hammingNorm c) {σ₁ : Equiv.Perm ι₁}
    {m₁ : TauCeti.monomialAut C₁} (hm₁_coe : m₁.1 = LinearEquiv.funCongrLeft (ZMod 3) _ σ₁.symm)
    (hm₁_ord : orderOf m₁ = 29) {σ₂ : Equiv.Perm ι₂} {m₂ : TauCeti.monomialAut C₂}
    (hm₂_coe : m₂.1 = LinearEquiv.funCongrLeft (ZMod 3) _ σ₂.symm) (hm₂_ord : orderOf m₂ = 29)
    (d₁ : Orbit29Decomp C₁ σ₁) (d₂ : Orbit29Decomp C₂ σ₂) {w₁ : ι₁ → ZMod 3}
    (hw₁ : w₁ ∈ evenSubcode d₁) (ha₁ : orbitEval (fun j ↦ w₁ (d₁.orb false j)) ≠ 0)
    (hb₁ : orbitEval (fun j ↦ w₁ (d₁.orb true j)) ≠ 0) {w₂ : ι₂ → ZMod 3}
    (hw₂ : w₂ ∈ evenSubcode d₂) (ha₂ : orbitEval (fun j ↦ w₂ (d₂.orb false j)) ≠ 0)
    (P : Polynomial (ZMod 3))
    (hP1 : Polynomial.eval₂ (algebraMap (ZMod 3) K29)
      (invariantGamma (orbitEval (fun j ↦ w₁ (d₁.orb true j)) /
        orbitEval (fun j ↦ w₁ (d₁.orb false j)))) P = 0)
    (hP2 : Polynomial.eval₂ (algebraMap (ZMod 3) K29)
      (invariantGamma (orbitEval (fun j ↦ w₂ (d₂.orb true j)) /
        orbitEval (fun j ↦ w₂ (d₂.orb false j)))) P ≠ 0) :
    ¬ TauCeti.IsMonomialEquivalent C₁ C₂ := by
  intro hEq
  obtain ⟨m, hm⟩ := eval₂_invariantGamma_of_equiv hsd₂ hfin₂ hdist₂ hm₁_coe hm₁_ord
    hm₂_coe hm₂_ord d₁ d₂ hw₁ ha₁ hb₁ hw₂ ha₂ hEq
  apply hP2; rw [hm]
  have hcomp : (frobPowHom m.1).comp (algebraMap (ZMod 3) K29) = algebraMap (ZMod 3) K29 :=
    RingHom.ext fun c ↦ frobPowHom_algebraMap m.1 c
  let γ₁ : K29 := invariantGamma
    (orbitEval (fun j ↦ w₁ (d₁.orb true j)) / orbitEval (fun j ↦ w₁ (d₁.orb false j)))
  change Polynomial.eval₂ (algebraMap (ZMod 3) K29) (frobPowHom m.1 γ₁) P = 0
  have hev : Polynomial.eval₂ (algebraMap (ZMod 3) K29) (frobPowHom m.1 γ₁) P =
      frobPowHom m.1 (Polynomial.eval₂ (algebraMap (ZMod 3) K29) γ₁ P) := by
    conv_lhs => rw [← hcomp]
    rw [Polynomial.hom_eval₂]
  rw [hev, hP1, map_zero]

/-! ### 5. Pure-List Ring29 Arithmetic, Verified Witnesses, and Public Inequivalence Theorems -/

private def dotConv29 (a b : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => dotConv29 a b k i + a.getD i 0 * b.getD ((k + 29 - i) % 29) 0

private lemma dotConv29_eq_sum (a b : List ℕ) (k n : ℕ) :
    dotConv29 a b k n = ∑ i ∈ Finset.range n, a.getD i 0 * b.getD ((k + 29 - i) % 29) 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [dotConv29, Finset.sum_range_succ, ih]

private def conv29 (a b : List ℕ) : List ℕ :=
  (List.range 29).map fun k ↦ dotConv29 a b k 29 % 3

private def add29 (a b : List ℕ) : List ℕ :=
  (List.range 29).map fun k ↦ (a.getD k 0 + b.getD k 0) % 3

private def sub29 (a b : List ℕ) : List ℕ :=
  (List.range 29).map fun k ↦ (a.getD k 0 + 3 - b.getD k 0 % 3) % 3

private def pow29List (a : List ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate 28 0
  | n + 1 =>
    let half := pow29List a ((n + 1) / 2)
    let sq := conv29 half half
    if (n + 1) % 2 = 0 then sq else conv29 sq a
  termination_by n => n

private def isConst29 (l : List ℕ) : Bool :=
  (List.range 29).all fun i ↦ l.getD i 0 % 3 == l.getD 0 0 % 3

private def eq29K (a b : List ℕ) : Bool := isConst29 (sub29 a b)

private noncomputable def listEvalK (l : List ℕ) : K29 :=
  ∑ j : ZMod 29, algebraMap (ZMod 3) K29 (l.getD j.val 0 : ZMod 3) * alpha29 ^ j.val

private lemma getD_map_range29 (f : ℕ → ℕ) {k : ℕ} (hk : k < 29) :
    ((List.range 29).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

private lemma listEvalK_const (c : ℕ) :
    listEvalK (c :: List.replicate 28 0) = algebraMap (ZMod 3) K29 (c : ZMod 3) := by
  change ∑ j : Fin 29, algebraMap (ZMod 3) K29
    ((c :: List.replicate 28 0).getD j.1 0 : ZMod 3) * alpha29 ^ j.1 = _
  rw [Fin.sum_univ_succ]
  have htail : ∑ j : Fin 28, algebraMap (ZMod 3) K29
      ((c :: List.replicate 28 0).getD j.succ.1 0 : ZMod 3) * alpha29 ^ j.succ.1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hget : (c :: List.replicate 28 0).getD j.succ.1 0 = 0 := by
        change (List.replicate 28 0).getD j.1 0 = 0
        exact (by decide : ∀ k : Fin 28, (List.replicate 28 0).getD k.1 0 = 0) j
      simp only [hget, Nat.cast_zero, map_zero, zero_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, htail, add_zero]; rfl

private lemma listEvalK_one : listEvalK (1 :: List.replicate 28 0) = 1 := by
  rw [listEvalK_const 1, Nat.cast_one, map_one]

private lemma listEvalK_two : listEvalK (2 :: List.replicate 28 0) = 2 := by
  rw [listEvalK_const 2, Nat.cast_ofNat, map_ofNat]

private lemma listEvalK_add29 (a b : List ℕ) :
    listEvalK (add29 a b) = listEvalK a + listEvalK b := by
  simp only [listEvalK, add29, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_map_range29 _ (ZMod.val_lt j), ZMod.natCast_mod, Nat.cast_add, map_add, add_mul]

private lemma listEvalK_sub29 (a b : List ℕ) :
    listEvalK (sub29 a b) = listEvalK a - listEvalK b := by
  simp only [listEvalK, sub29, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : b.getD j.val 0 % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [getD_map_range29 _ (ZMod.val_lt j), ZMod.natCast_mod, Nat.cast_sub (by omega),
    Nat.cast_add, show ((3 : ℕ) : ZMod 3) = 0 from rfl, add_zero, ZMod.natCast_mod,
    map_sub, sub_mul]

private lemma listEvalK_conv29 (a b : List ℕ) :
    listEvalK (conv29 a b) = listEvalK a * listEvalK b := by
  have hconv : listEvalK (conv29 a b) = ∑ k : ZMod 29, (∑ i : ZMod 29,
      algebraMap (ZMod 3) K29 (a.getD i.val 0 : ZMod 3) *
        algebraMap (ZMod 3) K29 (b.getD (k - i).val 0 : ZMod 3)) * alpha29 ^ k.val := by
    rw [listEvalK]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [conv29, getD_map_range29 _ (ZMod.val_lt k), ZMod.natCast_mod, dotConv29_eq_sum,
      Nat.cast_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
    let e : Fin 29 ≃ ZMod 29 := ⟨fun i ↦ (i.1 : ZMod 29), fun z ↦ ⟨z.val, ZMod.val_lt z⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun z ↦ ZMod.natCast_zmod_val z⟩
    congr 1; conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (k - e i : ZMod 29) = ((k.val + 29 - i.1 : ℕ) : ZMod 29) := by
      rw [Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add, ZMod.natCast_zmod_val,
        show ((29 : ℕ) : ZMod 29) = 0 from ZMod.natCast_self 29, add_zero]; rfl
    rw [Nat.cast_mul, map_mul, show (e i).val = i.1 from ZMod.val_natCast_of_lt i.isLt,
      show (k.val + 29 - i.1) % 29 = (k - e i).val from by rw [h1, ZMod.val_natCast]]
  have hprod : listEvalK a * listEvalK b = ∑ i : ZMod 29, ∑ j : ZMod 29,
      algebraMap (ZMod 3) K29 (a.getD i.val 0 : ZMod 3) *
        algebraMap (ZMod 3) K29 (b.getD j.val 0 : ZMod 3) *
          (alpha29 ^ i.val * alpha29 ^ j.val) := by
    rw [listEvalK, listEvalK, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hconv]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, hprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun k : ZMod 29 ↦
    algebraMap (ZMod 3) K29 (a.getD i.val 0 : ZMod 3) *
      algebraMap (ZMod 3) K29 (b.getD (k - i).val 0 : ZMod 3) * alpha29 ^ k.val)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]; rw [alpha29_pow_zmod_add]; ring

private lemma listEvalK_pow29List (a : List ℕ) (n : ℕ) :
    listEvalK (pow29List a n) = (listEvalK a) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [pow29List, pow_zero]; exact listEvalK_one
    | succ m =>
      have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
      rw [pow29List]
      split_ifs with hev
      · rw [listEvalK_conv29, hih, ← pow_add, ← two_mul]; congr 1; omega
      · rw [listEvalK_conv29, listEvalK_conv29, hih, ← pow_add, ← two_mul, ← pow_succ]
        congr 1; omega

private lemma listEvalK_eq_zero_iff_isConst29 (l : List ℕ) :
    listEvalK l = 0 ↔ isConst29 l = true := by
  change orbitEval (fun z ↦ (l.getD z.val 0 : ZMod 3)) = 0 ↔ _
  rw [orbitEval_eq_zero_iff, isConst29, List.all_eq_true]
  constructor
  · intro hv i hi; rw [List.mem_range] at hi; simp only [beq_iff_eq]
    have h1 := hv (i : ZMod 29)
    simp only [ZMod.val_natCast_of_lt hi, ZMod.val_zero] at h1
    simpa [ZMod.natCast_eq_natCast_iff'] using h1
  · intro hall z; have h1 := hall z.val (List.mem_range.mpr (ZMod.val_lt z))
    simp only [beq_iff_eq] at h1; simp only [ZMod.val_zero]
    rw [← ZMod.natCast_mod (l.getD z.val 0), ← ZMod.natCast_mod (l.getD 0 0), h1]

private lemma listEvalK_eq_of_eq29K {a b : List ℕ} (h : eq29K a b = true) :
    listEvalK a = listEvalK b := by
  have h0 := (listEvalK_eq_zero_iff_isConst29 (sub29 a b)).mpr h
  rw [listEvalK_sub29] at h0; exact sub_eq_zero.mp h0

private lemma listEvalK_nz_of_false {l : List ℕ} (h : isConst29 l = false) : listEvalK l ≠ 0 :=
  fun h0 ↦ Bool.false_ne_true (h ▸ (listEvalK_eq_zero_iff_isConst29 l).mp h0)

private lemma orbitEval_eq_listEvalK {f : ZMod 29 → ZMod 3} {l : List ℕ}
    (h : ∀ j : ZMod 29, f j = (l.getD j.val 0 : ZMod 3)) : orbitEval f = listEvalK l :=
  Finset.sum_congr rfl fun j _ ↦ by rw [h j]

private lemma orbitEval_nz_of_list {f : ZMod 29 → ZMod 3} {l : List ℕ}
    (h : ∀ j : ZMod 29, f j = (l.getD j.val 0 : ZMod 3)) (hc : isConst29 l = false) :
    orbitEval f ≠ 0 := orbitEval_eq_listEvalK h ▸ listEvalK_nz_of_false hc

private lemma evenSubcode_mem_of_lists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 3) ι} {σ : Equiv.Perm ι} (d : Orbit29Decomp C σ)
    {w : ι → ZMod 3} (hwC : w ∈ C) (hwfix : ∀ b : Bool, w (d.fix b) = 0) (l₁ l₂ : List ℕ)
    (horbF : ∀ j : ZMod 29, w (d.orb false j) = (l₁.getD j.val 0 : ZMod 3))
    (horbT : ∀ j : ZMod 29, w (d.orb true j) = (l₂.getD j.val 0 : ZMod 3))
    (hsumF : ∑ j : ZMod 29, (l₁.getD j.val 0 : ZMod 3) = 0)
    (hsumT : ∑ j : ZMod 29, (l₂.getD j.val 0 : ZMod 3) = 0) : w ∈ evenSubcode d := by
  refine ⟨hwC, hwfix, ?_⟩
  rintro (_ | _) <;>
    [exact (Finset.sum_congr rfl fun j _ ↦ horbF j).trans hsumF;
      exact (Finset.sum_congr rfl fun j _ ↦ horbT j).trans hsumT]

private lemma gamma_of_witness_lists (l₁ l₂ b s s_inv g : List ℕ)
    (hl₁ : isConst29 l₁ = false) (hb : eq29K (conv29 b l₁) l₂ = true)
    (hs : eq29K (pow29List b 29) s = true)
    (hinv : eq29K (conv29 s_inv s) (1 :: List.replicate 28 0) = true)
    (hg : eq29K (conv29 (add29 s s_inv) (add29 s s_inv)) g = true) :
    invariantGamma (listEvalK l₂ / listEvalK l₁) = listEvalK g := by
  have hmul : listEvalK b * listEvalK l₁ = listEvalK l₂ :=
    (listEvalK_conv29 b l₁).symm.trans (listEvalK_eq_of_eq29K hb)
  have hdiv := div_eq_of_eq_mul (listEvalK_nz_of_false hl₁) hmul.symm
  have hpow29 : listEvalK b ^ 29 = listEvalK s :=
    (listEvalK_pow29List b 29).symm.trans (listEvalK_eq_of_eq29K hs)
  have hinv_mul : listEvalK s_inv * listEvalK s = 1 := by
    rw [← listEvalK_conv29, ← listEvalK_one]; exact listEvalK_eq_of_eq29K hinv
  rw [hdiv, invariantGamma, hpow29, inv_eq_of_mul_eq_one_left hinv_mul, ← listEvalK_add29, sq,
    ← listEvalK_conv29]
  exact listEvalK_eq_of_eq29K hg

private lemma poly2_eval_eq (γ : K29) :
    Polynomial.eval₂ (algebraMap (ZMod 3) K29) γ
      (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ZMod 3)) = γ ^ 2 + γ + 2 := by
  simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, map_ofNat]

private lemma quadraticChar_zmod_prime_eq (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≠ 2) (x : ZMod p) :
    quadraticChar (ZMod p) x = if x = 0 then 0 else if x ^ (p / 2) = 1 then 1 else -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hpow := quadraticChar_eq_pow_of_char_ne_two' hchar x; rw [ZMod.card p] at hpow
    have hne : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
    rcases quadraticChar_dichotomy hx with h1 | hm1
    · rw [h1] at hpow ⊢; simp [← hpow]
    · rw [hm1] at hpow ⊢; simp [show x ^ (p / 2) ≠ 1 from by rw [← hpow]; simpa using hne]

/-! #### 5.1 Orbit Decomposition and Witness for `P₆₀` -/

private def toEquivP60 : (Bool ⊕ (Bool × ZMod 29)) ≃ OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) where
  toFun
    | Sum.inl false => Sum.inl ∞
    | Sum.inl true => Sum.inr ∞
    | Sum.inr (false, j) => Sum.inl (j : OnePoint (ZMod 29))
    | Sum.inr (true, j) => Sum.inr (j : OnePoint (ZMod 29))
  invFun
    | Sum.inl ∞ => Sum.inl false
    | Sum.inr ∞ => Sum.inl true
    | Sum.inl (j : ZMod 29) => Sum.inr (false, j)
    | Sum.inr (j : ZMod 29) => Sum.inr (true, j)
  left_inv x := by rcases x with b | ⟨b, j⟩ <;> cases b <;> rfl
  right_inv x := by rcases x with z | z <;> cases z using OnePoint.rec <;> rfl

private def decompP60 : Orbit29Decomp (CodingTheory.plessSymmetryCode (ZMod 29)) perm29P60 where
  toEquiv := toEquivP60
  fix_eq b := by cases b <;> rfl
  orb_eq b _j := by cases b <;> rfl

private noncomputable def wP60 : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3 :=
  (CodingTheory.plessSymmetryMatrix (ZMod 29)).row (0 : ZMod 29) -
    (CodingTheory.plessSymmetryMatrix (ZMod 29)).row (1 : ZMod 29)

private def wP₁ : List ℕ :=
  [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def wP₂ : List ℕ :=
  [2, 1, 1, 0, 2, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1, 2, 0, 0, 0, 1, 0, 2]

private def bP : List ℕ :=
  [2, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0]

private lemma wP60_orb_false (j : ZMod 29) :
    wP60 (decompP60.orb false j) = (wP₁.getD j.val 0 : ZMod 3) := by
  change wP60 (Sum.inl (j : OnePoint (ZMod 29))) = _
  simp only [wP60, Pi.sub_apply, Matrix.row_apply, CodingTheory.plessSymmetryMatrix_apply_inl,
    OnePoint.coe_injective.eq_iff]
  exact (by decide +kernel : ∀ k : ZMod 29,
    (if (0 : ZMod 29) = k then (1 : ZMod 3) else 0) -
      (if (1 : ZMod 29) = k then 1 else 0) = (wP₁.getD k.val 0 : ZMod 3)) j

private lemma wP60_orb_true (j : ZMod 29) :
    wP60 (decompP60.orb true j) = (wP₂.getD j.val 0 : ZMod 3) := by
  change wP60 (Sum.inr (j : OnePoint (ZMod 29))) = _
  simp only [wP60, Pi.sub_apply, Matrix.row_apply, CodingTheory.plessSymmetryMatrix_apply_inr,
    FiniteField.paleyConfMatrix_coe_coe, quadraticChar_zmod_prime_eq 29 (by decide)]
  exact (by decide +kernel : ∀ k : ZMod 29,
    ((if k - 0 = 0 then (0 : ℤ) else if (k - 0) ^ 14 = 1 then 1 else -1 : ℤ) : ZMod 3) -
    ((if k - 1 = 0 then (0 : ℤ) else if (k - 1) ^ 14 = 1 then 1 else -1 : ℤ) : ZMod 3) =
      (wP₂.getD k.val 0 : ZMod 3)) j

private lemma wP60_mem_evenSubcode : wP60 ∈ evenSubcode decompP60 := by
  refine evenSubcode_mem_of_lists decompP60 ?_ ?_ wP₁ wP₂ wP60_orb_false wP60_orb_true
    (by decide +kernel) (by decide +kernel)
  · rw [CodingTheory.plessSymmetryCode_def]
    exact Submodule.sub_mem _ (Matrix.row_mem_generatedBy _ _) (Matrix.row_mem_generatedBy _ _)
  · rintro (_ | _) <;> simp [wP60, decompP60, Orbit29Decomp.fix, toEquivP60]

private lemma gamma_P60_eq_zero :
    invariantGamma (orbitEval (fun j ↦ wP60 (decompP60.orb true j)) /
      orbitEval (fun j ↦ wP60 (decompP60.orb false j))) = 0 := by
  rw [orbitEval_eq_listEvalK wP60_orb_false, orbitEval_eq_listEvalK wP60_orb_true]
  have hmul : listEvalK bP * listEvalK wP₁ = listEvalK wP₂ := by
    rw [← listEvalK_conv29]
    exact listEvalK_eq_of_eq29K (by decide +kernel : eq29K (conv29 bP wP₁) wP₂ = true)
  have hdiv : listEvalK wP₂ / listEvalK wP₁ = listEvalK bP :=
    div_eq_of_eq_mul (listEvalK_nz_of_false (by decide)) hmul.symm
  have hsq : listEvalK bP ^ 2 = -1 := by
    have hadd : listEvalK (add29 (conv29 bP bP) (1 :: List.replicate 28 0)) = 0 :=
      (listEvalK_eq_zero_iff_isConst29 _).mpr
        (by decide +kernel : isConst29 (add29 (conv29 bP bP) (1 :: List.replicate 28 0)) = true)
    rw [listEvalK_add29, listEvalK_conv29, listEvalK_one, ← pow_two] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have h29 : listEvalK bP ^ 29 = listEvalK bP := calc
    listEvalK bP ^ 29 = listEvalK bP * (listEvalK bP ^ 2) ^ 14 := by ring
    _ = listEvalK bP * (-1) ^ 14 := by rw [hsq]
    _ = listEvalK bP := by norm_num
  have hinv : (listEvalK bP)⁻¹ = -listEvalK bP := inv_eq_of_mul_eq_one_left <| calc
    (-listEvalK bP) * listEvalK bP = -(listEvalK bP ^ 2) := by ring
    _ = 1 := by rw [hsq, neg_neg]
  rw [hdiv, invariantGamma, h29, hinv, add_neg_cancel, zero_pow (by decide)]

/-! #### 5.2 Orbit Decomposition and Witness for `NV₆₀` -/

private def toEquivNV60 : (Bool ⊕ (Bool × ZMod 29)) ≃ Bool × OnePoint (ZMod 29) where
  toFun
    | Sum.inl b => (b, ∞)
    | Sum.inr (b, j) => (b, (j : OnePoint (ZMod 29)))
  invFun
    | (b, ∞) => Sum.inl b
    | (b, (j : ZMod 29)) => Sum.inr (b, j)
  left_inv x := by rcases x with b | ⟨b, j⟩ <;> rfl
  right_inv x := by rcases x with ⟨b, z⟩; cases z using OnePoint.rec <;> rfl

private def decompNV60 : Orbit29Decomp nvCode60 perm29NV60 where
  toEquiv := toEquivNV60
  fix_eq _b := rfl
  orb_eq _b _j := rfl

private noncomputable def wNV60 : Bool × OnePoint (ZMod 29) → ZMod 3 :=
  (nvGenMatrix 29 1).row (false, (0 : ZMod 29)) - (nvGenMatrix 29 1).row (false, (1 : ZMod 29))

private def wNV₁ : List ℕ :=
  [2, 0, 2, 0, 2, 0, 0, 2, 2, 2, 1, 0, 0, 2, 1, 0, 1, 2, 0, 0, 1, 2, 2, 2, 0, 0, 2, 0, 2]

private def wNV₂ : List ℕ :=
  [0, 0, 2, 0, 1, 0, 0, 0, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 0, 0, 0, 1, 0, 2]

private def bNV : List ℕ :=
  [0, 2, 1, 1, 0, 0, 0, 2, 2, 0, 2, 1, 2, 0, 1, 2, 2, 1, 2, 1, 2, 1, 0, 2, 2, 2, 2, 2, 0]

private def sNV : List ℕ :=
  [1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 2, 1, 0, 2, 0, 1, 0, 0, 1, 1, 1, 2, 2, 0]

private def sNV_inv : List ℕ :=
  [0, 1, 2, 2, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 2, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 1, 0]

private def gNV : List ℕ :=
  [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0]

private lemma wNV60_orb_false (j : ZMod 29) :
    wNV60 (decompNV60.orb false j) = (wNV₁.getD j.val 0 : ZMod 3) := by
  change wNV60 (false, (j : OnePoint (ZMod 29))) = _
  simp only [wNV60, Pi.sub_apply, Matrix.row_apply, nvGenMatrix_apply,
    nvGenMatrixInt_of_mod_24_eq_five (by decide : 29 % 24 = 5), Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.one_apply, nvBlockW_false_false,
    nvMatrixX_coe_coe, rXMatrix_apply, quarticEntry_eq_ite_pow (by decide : 29 % 8 = 5),
    Prod.mk.injEq, true_and, OnePoint.coe_injective.eq_iff, Int.cast_add, Int.cast_ite,
    Int.cast_one, Int.cast_zero, Int.cast_neg]
  exact (by decide +kernel : ∀ k : ZMod 29,
    ((if (0 : ZMod 29) = k then (1 : ZMod 3) else 0) +
      if k - 0 = 0 then 0 else if (k - 0) ^ 7 = 1 then 1
        else if (k - 0) ^ 7 = -1 then -1 else 0) -
    ((if (1 : ZMod 29) = k then 1 else 0) +
      if k - 1 = 0 then 0 else if (k - 1) ^ 7 = 1 then 1
        else if (k - 1) ^ 7 = -1 then -1 else 0) = (wNV₁.getD k.val 0 : ZMod 3)) j

private lemma wNV60_orb_true (j : ZMod 29) :
    wNV60 (decompNV60.orb true j) = (wNV₂.getD j.val 0 : ZMod 3) := by
  change wNV60 (true, (j : OnePoint (ZMod 29))) = _
  simp only [wNV60, Pi.sub_apply, Matrix.row_apply, nvGenMatrix_apply,
    nvGenMatrixInt_of_mod_24_eq_five (by decide : 29 % 24 = 5), Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.one_apply, nvBlockW_false_true,
    nvMatrixY_coe_coe, rYMatrix_apply, quarticEntry_eq_ite_pow (by decide : 29 % 8 = 5),
    Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, zero_add, Int.cast_ite,
    Int.cast_one, Int.cast_zero, Int.cast_neg]
  exact (by decide +kernel : ∀ k : ZMod 29,
    (if (2 : ZMod 29) * (k - 0) = 0 then (0 : ZMod 3)
      else if (2 * (k - 0)) ^ 7 = 1 then 1 else if (2 * (k - 0)) ^ 7 = -1 then -1 else 0) -
    (if (2 : ZMod 29) * (k - 1) = 0 then (0 : ZMod 3)
      else if (2 * (k - 1)) ^ 7 = 1 then 1 else if (2 * (k - 1)) ^ 7 = -1 then -1 else 0) =
      (wNV₂.getD k.val 0 : ZMod 3)) j

private lemma wNV60_mem_evenSubcode : wNV60 ∈ evenSubcode decompNV60 := by
  refine evenSubcode_mem_of_lists decompNV60 ?_ ?_ wNV₁ wNV₂ wNV60_orb_false wNV60_orb_true
    (by decide +kernel) (by decide +kernel)
  · rw [nvCode60_def, nvCode_def]
    exact Submodule.sub_mem _ (Matrix.row_mem_generatedBy _ _) (Matrix.row_mem_generatedBy _ _)
  · rintro (_ | _) <;>
      simp [wNV60, decompNV60, Orbit29Decomp.fix, toEquivNV60, nvGenMatrixInt_of_mod_24_eq_five]

private lemma gamma_NV60_eq :
    invariantGamma (orbitEval (fun j ↦ wNV60 (decompNV60.orb true j)) /
      orbitEval (fun j ↦ wNV60 (decompNV60.orb false j))) = listEvalK gNV := by
  rw [orbitEval_eq_listEvalK wNV60_orb_false, orbitEval_eq_listEvalK wNV60_orb_true]
  exact gamma_of_witness_lists wNV₁ wNV₂ bNV sNV sNV_inv gNV (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! #### 5.3 Orbit Decomposition and Witness for `QR₆₀` -/

private def findPow4QR (x : ZMod 59) : Bool ⊕ (Bool × ZMod 29) :=
  match (List.finRange 29).find? (fun j ↦ (4 : ZMod 59) ^ j.1 == x) with
  | some j => Sum.inr (false, (j.1 : ZMod 29))
  | none =>
    match (List.finRange 29).find? (fun j ↦ -((4 : ZMod 59) ^ j.1) == x) with
    | some j => Sum.inr (true, (j.1 : ZMod 29))
    | none => Sum.inl true

private def toEquivQR60 : (Bool ⊕ (Bool × ZMod 29)) ≃ OnePoint (ZMod 59) where
  toFun
    | Sum.inl false => ∞
    | Sum.inl true => ((0 : ZMod 59) : OnePoint (ZMod 59))
    | Sum.inr (false, j) => (((4 : ZMod 59) ^ j.val : ZMod 59) : OnePoint (ZMod 59))
    | Sum.inr (true, j) => ((-((4 : ZMod 59) ^ j.val) : ZMod 59) : OnePoint (ZMod 59))
  invFun
    | ∞ => Sum.inl false
    | (x : ZMod 59) => if x = 0 then Sum.inl true else findPow4QR x
  left_inv x := by
    rcases x with b | ⟨b, j⟩
    · cases b <;> decide +kernel
    · cases b
      · exact (by decide +kernel : ∀ k : ZMod 29,
          (if ((4 : ZMod 59) ^ k.val : ZMod 59) = 0 then Sum.inl true
            else findPow4QR ((4 : ZMod 59) ^ k.val)) = Sum.inr (false, k)) j
      · exact (by decide +kernel : ∀ k : ZMod 29,
          (if (-((4 : ZMod 59) ^ k.val) : ZMod 59) = 0 then Sum.inl true
            else findPow4QR (-((4 : ZMod 59) ^ k.val))) = Sum.inr (true, k)) j
  right_inv z := by
    cases z using OnePoint.rec
    · rfl
    · rename_i x
      exact (by decide +kernel : ∀ y : ZMod 59,
        (match (if y = 0 then Sum.inl true else findPow4QR y) with
          | Sum.inl false => ∞
          | Sum.inl true => ((0 : ZMod 59) : OnePoint (ZMod 59))
          | Sum.inr (false, j) => (((4 : ZMod 59) ^ j.val : ZMod 59) : OnePoint (ZMod 59))
          | Sum.inr (true, j) => ((-((4 : ZMod 59) ^ j.val) : ZMod 59) : OnePoint (ZMod 59))) =
          (y : OnePoint (ZMod 59))) x

private def decompQR60 : Orbit29Decomp (CodingTheory.extendedQRCode (ZMod 59)) perm29QR60 where
  toEquiv := toEquivQR60
  fix_eq b := by cases b <;> decide +kernel
  orb_eq b j := by
    cases b
    · exact (by decide +kernel : ∀ k : ZMod 29, perm29QR60 (toEquivQR60 (Sum.inr (false, k))) =
        toEquivQR60 (Sum.inr (false, k + 1))) j
    · exact (by decide +kernel : ∀ k : ZMod 29, perm29QR60 (toEquivQR60 (Sum.inr (true, k))) =
        toEquivQR60 (Sum.inr (true, k + 1))) j

private noncomputable def wQR60 : OnePoint (ZMod 59) → ZMod 3 :=
  (CodingTheory.extendedQRMatrix (ZMod 59)).row (1 : ZMod 59) -
    (CodingTheory.extendedQRMatrix (ZMod 59)).row (4 : ZMod 59)

private def wQR₁ : List ℕ :=
  [2, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 1, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 2, 0, 1, 0, 0, 0, 0]

private def wQR₂ : List ℕ :=
  [2, 1, 0, 2, 1, 0, 0, 2, 0, 0, 1, 2, 1, 2, 0, 0, 0, 1, 2, 1, 2, 0, 0, 1, 0, 0, 2, 1, 0]

private def bQR : List ℕ :=
  [2, 0, 2, 1, 2, 2, 1, 0, 1, 0, 0, 2, 1, 1, 1, 2, 1, 2, 0, 2, 2, 1, 1, 0, 0, 1, 2, 1, 0]

private def sQR : List ℕ :=
  [2, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 0, 1, 1, 1, 2, 1, 2, 1, 0, 2, 1, 1, 1, 0, 0]

private def sQR_inv : List ℕ :=
  [2, 1, 1, 0, 0, 0, 2, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 2, 2, 0, 1, 2, 1, 2, 1, 1, 1, 1, 0]

private def gQR : List ℕ :=
  [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]

private lemma wQR60_orb_false (j : ZMod 29) :
    wQR60 (decompQR60.orb false j) = (wQR₁.getD j.val 0 : ZMod 3) := by
  change wQR60 (((4 : ZMod 59) ^ j.val : ZMod 59) : OnePoint (ZMod 59)) = _
  simp only [wQR60, Pi.sub_apply, Matrix.row_apply, CodingTheory.extendedQRMatrix_coe_coe,
    quadraticChar_zmod_prime_eq 59 (by decide)]
  exact (by decide +kernel : ∀ k : ZMod 29,
    (if (1 : ZMod 59) = (4 : ZMod 59) ^ k.val then (1 : ZMod 3)
      else ((if (4 : ZMod 59) ^ k.val - 1 = 0 then (0 : ℤ)
        else if ((4 : ZMod 59) ^ k.val - 1) ^ 29 = 1 then 1 else -1 : ℤ) : ZMod 3)) -
    (if (4 : ZMod 59) = (4 : ZMod 59) ^ k.val then (1 : ZMod 3)
      else ((if (4 : ZMod 59) ^ k.val - 4 = 0 then (0 : ℤ)
        else if ((4 : ZMod 59) ^ k.val - 4) ^ 29 = 1 then 1 else -1 : ℤ) : ZMod 3)) =
      (wQR₁.getD k.val 0 : ZMod 3)) j

private lemma wQR60_orb_true (j : ZMod 29) :
    wQR60 (decompQR60.orb true j) = (wQR₂.getD j.val 0 : ZMod 3) := by
  change wQR60 ((-((4 : ZMod 59) ^ j.val) : ZMod 59) : OnePoint (ZMod 59)) = _
  simp only [wQR60, Pi.sub_apply, Matrix.row_apply, CodingTheory.extendedQRMatrix_coe_coe,
    quadraticChar_zmod_prime_eq 59 (by decide)]
  exact (by decide +kernel : ∀ k : ZMod 29,
    (if (1 : ZMod 59) = -((4 : ZMod 59) ^ k.val) then (1 : ZMod 3)
      else ((if -((4 : ZMod 59) ^ k.val) - 1 = 0 then (0 : ℤ)
        else if (-((4 : ZMod 59) ^ k.val) - 1) ^ 29 = 1 then 1 else -1 : ℤ) : ZMod 3)) -
    (if (4 : ZMod 59) = -((4 : ZMod 59) ^ k.val) then (1 : ZMod 3)
      else ((if -((4 : ZMod 59) ^ k.val) - 4 = 0 then (0 : ℤ)
        else if (-((4 : ZMod 59) ^ k.val) - 4) ^ 29 = 1 then 1 else -1 : ℤ) : ZMod 3)) =
      (wQR₂.getD k.val 0 : ZMod 3)) j

private lemma wQR60_mem_evenSubcode : wQR60 ∈ evenSubcode decompQR60 := by
  refine evenSubcode_mem_of_lists decompQR60 ?_ ?_ wQR₁ wQR₂ wQR60_orb_false wQR60_orb_true
    (by decide +kernel) (by decide +kernel)
  · rw [CodingTheory.extendedQRCode_def]
    exact Submodule.sub_mem _ (Matrix.row_mem_generatedBy _ _) (Matrix.row_mem_generatedBy _ _)
  · rintro (_ | _)
    · change wQR60 ∞ = 0; simp [wQR60]
    · change wQR60 ((0 : ZMod 59) : OnePoint (ZMod 59)) = 0
      simp only [wQR60, Pi.sub_apply, Matrix.row_apply, CodingTheory.extendedQRMatrix_coe_coe,
        quadraticChar_zmod_prime_eq 59 (by decide)]
      decide +kernel

private lemma gamma_QR60_eq :
    invariantGamma (orbitEval (fun j ↦ wQR60 (decompQR60.orb true j)) /
      orbitEval (fun j ↦ wQR60 (decompQR60.orb false j))) = listEvalK gQR := by
  rw [orbitEval_eq_listEvalK wQR60_orb_false, orbitEval_eq_listEvalK wQR60_orb_true]
  exact gamma_of_witness_lists wQR₁ wQR₂ bQR sQR sQR_inv gQR (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! #### 5.4 Main Pairwise Monomial Inequivalence Theorems -/

/-- `QR₆₀ = extendedQRCode (ZMod 59)` is not monomially equivalent to `NV₆₀ = nvCode60`. -/
theorem not_isMonomialEquivalent_extendedQRCode59_nvCode60 :
    ¬ TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59)) nvCode60 := by
  have hNV_zero : listEvalK gNV ^ 2 + listEvalK gNV + 2 = 0 := by
    rw [sq, ← listEvalK_conv29, ← listEvalK_add29, ← listEvalK_two, ← listEvalK_add29]
    exact (listEvalK_eq_zero_iff_isConst29 _).mpr (by decide +kernel)
  have hQR_nz : listEvalK gQR ^ 2 + listEvalK gQR + 2 ≠ 0 := by
    rw [sq, ← listEvalK_conv29, ← listEvalK_add29, ← listEvalK_two, ← listEvalK_add29]
    exact listEvalK_nz_of_false (by decide +kernel)
  intro hEq
  exact not_isMonomialEquivalent_of_poly_sep isSelfDual_extendedQRCode59
    finrank_extendedQRCode59 extendedQRCode59_minDist_ge_three coe_monomialAut29NV60
    orderOf_monomialAut29NV60 coe_monomialAut29QR60 orderOf_monomialAut29QR60 decompNV60
    decompQR60 wNV60_mem_evenSubcode (orbitEval_nz_of_list wNV60_orb_false (by decide))
    (orbitEval_nz_of_list wNV60_orb_true (by decide)) wQR60_mem_evenSubcode
    (orbitEval_nz_of_list wQR60_orb_false (by decide))
    (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (2 : ZMod 3))
    (by rw [poly2_eval_eq, gamma_NV60_eq]; exact hNV_zero)
    (by rw [poly2_eval_eq, gamma_QR60_eq]; exact hQR_nz) hEq.symm

/-- `NV₆₀ = nvCode60` is not monomially equivalent to `P₆₀ = plessSymmetryCode (ZMod 29)`. -/
theorem not_isMonomialEquivalent_nvCode60_plessSymmetryCode29 :
    ¬ TauCeti.IsMonomialEquivalent nvCode60 (CodingTheory.plessSymmetryCode (ZMod 29)) := by
  have hNV_nz : listEvalK gNV ≠ 0 := listEvalK_nz_of_false (by decide +kernel)
  intro hEq
  exact not_isMonomialEquivalent_of_poly_sep isSelfDual_nvCode60
    finrank_nvCode60 nvCode60_minDist_ge_three coe_monomialAut29P60 orderOf_monomialAut29P60
    coe_monomialAut29NV60 orderOf_monomialAut29NV60 decompP60 decompNV60 wP60_mem_evenSubcode
    (orbitEval_nz_of_list wP60_orb_false (by decide))
    (orbitEval_nz_of_list wP60_orb_true (by decide)) wNV60_mem_evenSubcode
    (orbitEval_nz_of_list wNV60_orb_false (by decide)) Polynomial.X (by simp [gamma_P60_eq_zero])
    (by simp [gamma_NV60_eq, hNV_nz]) hEq.symm

/-- `QR₆₀ = extendedQRCode (ZMod 59)` is not monomially equivalent to
`P₆₀ = plessSymmetryCode (ZMod 29)`. -/
theorem not_isMonomialEquivalent_extendedQRCode59_plessSymmetryCode29 :
    ¬ TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59))
      (CodingTheory.plessSymmetryCode (ZMod 29)) := by
  have hQR_nz : listEvalK gQR ≠ 0 := listEvalK_nz_of_false (by decide +kernel)
  intro hEq
  exact not_isMonomialEquivalent_of_poly_sep isSelfDual_extendedQRCode59
    finrank_extendedQRCode59 extendedQRCode59_minDist_ge_three
    coe_monomialAut29P60 orderOf_monomialAut29P60 coe_monomialAut29QR60 orderOf_monomialAut29QR60
    decompP60 decompQR60 wP60_mem_evenSubcode (orbitEval_nz_of_list wP60_orb_false (by decide))
    (orbitEval_nz_of_list wP60_orb_true (by decide)) wQR60_mem_evenSubcode
    (orbitEval_nz_of_list wQR60_orb_false (by decide)) Polynomial.X (by simp [gamma_P60_eq_zero])
    (by simp [gamma_QR60_eq, hQR_nz]) hEq.symm

/-- **Proposition (Section 2.3 of `main.tex`, Nebe--Villar)**:
`NV^{(1)}(29) ≅ NV^{(-1)}(29)`, while `QR₆₀`, `NV_{60} = NV^{(1)}(29)`, and `P₆₀` are pairwise
monomially inequivalent. -/
theorem nebe_villar_length60_proposition :
    (have : Fact (Nat.Prime 29) := ⟨by decide⟩;
      TauCeti.IsMonomialEquivalent (nvCode 29 1) (nvCode 29 (-1))) ∧
    ¬ TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59)) nvCode60 ∧
    ¬ TauCeti.IsMonomialEquivalent nvCode60 (CodingTheory.plessSymmetryCode (ZMod 29)) ∧
    ¬ TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59))
      (CodingTheory.plessSymmetryCode (ZMod 29)) :=
  ⟨isMonomialEquivalent_nvCode29_one_neg_one,
    not_isMonomialEquivalent_extendedQRCode59_nvCode60,
    not_isMonomialEquivalent_nvCode60_plessSymmetryCode29,
    not_isMonomialEquivalent_extendedQRCode59_plessSymmetryCode29⟩

/-- The four-negacirculant codes `C₁` and `C₃` are not monomially equivalent. -/
theorem not_isMonomialEquivalent_codeC₁_codeC₃ :
    ¬ TauCeti.IsMonomialEquivalent codeC₁ codeC₃ := fun h ↦
  not_isMonomialEquivalent_extendedQRCode59_nvCode60
    (isMonomialEquivalent_extendedQRCode59_codeC₁.trans
      (h.trans isMonomialEquivalent_nvCode60_codeC₃.symm))

/-- The four-negacirculant codes `C₃` and `C₂` are not monomially equivalent. -/
theorem not_isMonomialEquivalent_codeC₃_codeC₂ :
    ¬ TauCeti.IsMonomialEquivalent codeC₃ codeC₂ := fun h ↦
  not_isMonomialEquivalent_nvCode60_plessSymmetryCode29
    (isMonomialEquivalent_nvCode60_codeC₃.trans
      (h.trans isMonomialEquivalent_plessSymmetryCode29_codeC₂.symm))

/-- The four-negacirculant codes `C₁` and `C₂` are not monomially equivalent. -/
theorem not_isMonomialEquivalent_codeC₁_codeC₂ :
    ¬ TauCeti.IsMonomialEquivalent codeC₁ codeC₂ := fun h ↦
  not_isMonomialEquivalent_extendedQRCode59_plessSymmetryCode29
    (isMonomialEquivalent_extendedQRCode59_codeC₁.trans
      (h.trans isMonomialEquivalent_plessSymmetryCode29_codeC₂.symm))

/-- **Section 5 / Remark 9 Corollary**: `C₁`, `C₂`, and `C₃` are three pairwise monomially
inequivalent self-dual `30`-dimensional ternary codes of length `60`, each admitting a monomial
automorphism of order `29`. -/
theorem three_inequivalent_length60_order29_codes :
    (codeC₁.IsSelfDual ∧ Module.finrank (ZMod 3) codeC₁ = 30 ∧
      (∃ g : TauCeti.monomialAut codeC₁, orderOf g = 29)) ∧
    (codeC₂.IsSelfDual ∧ Module.finrank (ZMod 3) codeC₂ = 30 ∧
      (∃ g : TauCeti.monomialAut codeC₂, orderOf g = 29)) ∧
    (codeC₃.IsSelfDual ∧ Module.finrank (ZMod 3) codeC₃ = 30 ∧
      (∃ g : TauCeti.monomialAut codeC₃, orderOf g = 29)) ∧
    ¬ TauCeti.IsMonomialEquivalent codeC₁ codeC₂ ∧
    ¬ TauCeti.IsMonomialEquivalent codeC₁ codeC₃ ∧
    ¬ TauCeti.IsMonomialEquivalent codeC₃ codeC₂ :=
  ⟨⟨isSelfDual_codeC₁, finrank_codeC₁,
      exists_order29_monomialAut_of_equiv isMonomialEquivalent_extendedQRCode59_codeC₁
        monomialAut29QR60 orderOf_monomialAut29QR60⟩,
    ⟨isSelfDual_codeC₂, finrank_codeC₂,
      exists_order29_monomialAut_of_equiv isMonomialEquivalent_plessSymmetryCode29_codeC₂
        monomialAut29P60 orderOf_monomialAut29P60⟩,
    ⟨isSelfDual_codeC₃, finrank_codeC₃,
      exists_order29_monomialAut_of_equiv isMonomialEquivalent_nvCode60_codeC₃
        monomialAut29NV60 orderOf_monomialAut29NV60⟩,
    not_isMonomialEquivalent_codeC₁_codeC₂,
    not_isMonomialEquivalent_codeC₁_codeC₃,
    not_isMonomialEquivalent_codeC₃_codeC₂⟩

end Papers.arxiv_2205_15498
