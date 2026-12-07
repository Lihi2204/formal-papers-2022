module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V Gorbatsevich, "On maximal
   extensions of nilpotent Lie algebras", arXiv:2203.10271, https://arxiv.org/abs/2203.10271.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2203_10271.Defs
public import Papers.arxiv_2203_10271.FavreN7
public import Papers.arxiv_2203_10271.ProductExtensions
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Papers.arxiv_2203_10271.Structure
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.Prod

/-!
# Dimension-Maximal Product Extensions $N_0 \times \mathfrak{n}_7$

This module establishes the sharp upper bound
`dim R' ≤ dim N₀ + 7 + semisimpleDerivRank K N₀` for solvable extensions of
$N_0 \times \mathfrak{n}_7$ over algebraically closed fields of characteristic zero, together
with the toric-parametrized family of extensions `ExtProdToric` and `ExtProdToricM2` realizing
both split and non-split dimension-maximal solvable extensions.

## Main definitions

* `Papers.arxiv_2203_10271.ExtProdToric`: semidirect product extension
  `(N₀ × FavreN7 K) ⋊ T₀` parameterized by an abelian subalgebra `T₀ ≤ LieDerivation K N₀ N₀`,
  linear functional `lam : T₀ →ₗ[K] K`, and derivation `D₇` of `FavreN7 K`.
* `Papers.arxiv_2203_10271.ExtProdToricM2` and `Papers.arxiv_2203_10271.extProdToricToM2`:
  `(dim R₂ + 1)`-dimensional Malcev-type splitting of the non-split extension `ExtProdToric` with
  `D₇ = favreOuterNonCentralDeriv K`.

## Main results

* `Papers.arxiv_2203_10271.semisimpleDerivRank_prod_favreN7_le` and
  `Papers.arxiv_2203_10271.finrank_le_add_semisimpleDerivRank_of_isSolvableExtension_prod_favreN7`:
  dimension bound `dim R' ≤ dim N₀ + 7 + semisimpleDerivRank K N₀` for solvable extensions of
  `N₀ × FavreN7 K` over algebraically closed fields of characteristic zero.
* `Papers.arxiv_2203_10271.isSolvableExtension_extProdToric`,
  `Papers.arxiv_2203_10271.isSplitLieAlgebra_extProdToric_zero`,
  `Papers.arxiv_2203_10271.not_isSplitLieAlgebra_extProdToric_outer`, and
  `Papers.arxiv_2203_10271.isMalcevTypeSplitting_extProdToric_outer`: structural properties of the
  toric product extensions.

## Source correspondence

* Section 3 of V. V. Gorbatsevich, *On maximal extensions of nilpotent Lie algebras*,
  `arXiv:2203.10271`, line 120: dimension-maximal non-isomorphic solvable extensions of direct
  products $N_0 \oplus \mathfrak{n}_7$.
-/

public section

namespace Papers.arxiv_2203_10271

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

local instance (priority := 100) instIsLieAbelianCommRingMpe {R : Type*} [CommRing R] :
    IsLieAbelian R :=
  ⟨fun x y ↦ by rw [Ring.lie_def, mul_comm, sub_self]⟩

private theorem isSemisimple_bot_mpe (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    LieAlgebra.IsSemisimple K (⊥ : LieSubalgebra K L) := by
  let _ : Subsingleton (⊥ : LieSubalgebra K L) := LieSubalgebra.subsingleton_bot
  exact ⟨Subsingleton.elim _ _, fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥)),
    fun I hI ↦ False.elim (hI.1 (Subsingleton.elim I ⊥))⟩

private theorem isSemisimple_zero_end_mpe (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.End.IsSemisimple (0 : Module.End K V) :=
  TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
    (eq_top_iff.mpr fun _ _ ↦ Submodule.mem_iSup_of_mem 0 (by simp))

private theorem eq_zero_of_isNilpotent_of_isSemisimple_mpe {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V}
    (hnil : IsNilpotent f) (hss : f.IsSemisimple) : f = 0 := by
  classical
  obtain ⟨n, hn⟩ := hnil
  have hker_inv : LinearMap.ker f ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker]; rw [LinearMap.mem_ker] at hx; rw [hx, map_zero]
  obtain ⟨W, hWinv, hWcompl⟩ := Module.End.isSemisimple_iff.mp hss (LinearMap.ker f) hker_inv
  have hWbot : W = ⊥ := by
    by_contra hne
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpow_mem : ∀ m : ℕ, (f ^ m) w ∈ W := fun m ↦ by
      induction m with
      | zero => exact hwW
      | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hWinv ih
    have hex : ∃ m : ℕ, (f ^ m) w = 0 := ⟨n, by simp [hn]⟩
    let m₀ := Nat.find hex
    have hm₀ : (f ^ m₀) w = 0 := Nat.find_spec hex
    cases hm₀_eq : m₀ with
    | zero => rw [hm₀_eq, pow_zero, one_apply_eq_self] at hm₀; exact hw0 hm₀
    | succ k =>
      have hk_ne : (f ^ k) w ≠ 0 := Nat.find_min hex (show k < m₀ by omega)
      have hk_ker : (f ^ k) w ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ', ← hm₀_eq]; exact hm₀
      exact hk_ne ((Submodule.mem_bot _).mp (hWcompl.disjoint.le_bot ⟨hk_ker, hpow_mem k⟩))
  have hker_top : LinearMap.ker f = ⊤ := by
    have h := hWcompl.codisjoint.eq_top; rwa [hWbot, sup_bot_eq] at h
  exact LinearMap.ker_eq_top.mp hker_top

private theorem isSemisimple_conj_end_mpe {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) {f : Module.End K V} (hf : f.IsSemisimple) : (e.conj f).IsSemisimple := by
  rw [Module.End.isSemisimple_iff] at hf ⊢
  intro U hU
  let U₀ : Submodule K V := U.comap e.toLinearMap
  have hU₀ : U₀ ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule] at hU ⊢
    intro v hv; rw [Submodule.mem_comap] at hv ⊢
    have h := hU hv
    simp only [Submodule.mem_comap, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.symm_apply_apply] at h
    exact h
  obtain ⟨V₀, hV₀, hcompl⟩ := hf U₀ hU₀
  refine ⟨V₀.map e.toLinearMap, ?_, ?_⟩
  · rw [Module.End.mem_invtSubmodule] at hV₀ ⊢
    rintro _ ⟨v, hv, rfl⟩; rw [Submodule.mem_comap]
    refine ⟨f v, hV₀ hv, ?_⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply]
  · have hU_eq : U₀.map e.toLinearMap = U := by
      ext w
      exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv,
        fun hw ↦ ⟨e.symm w, by simpa [U₀] using hw, e.apply_symm_apply w⟩⟩
    rw [← hU_eq]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨u, hu, hux⟩, v, hv, hvx⟩
      have huv : u = v := e.injective (hux.trans hvx.symm)
      subst huv
      have hu0 : u = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨hu, hv⟩)
      rw [hu0] at hux
      rw [← hux, map_zero]
      exact (Submodule.mem_bot K).mpr rfl
    · rw [codisjoint_iff, eq_top_iff]; intro w _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
        (hcompl.codisjoint.eq_top ▸ Submodule.mem_top : e.symm w ∈ U₀ ⊔ V₀)
      have hw : w = e u + e v := by rw [← map_add, huv, e.apply_symm_apply]
      rw [hw]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (by simpa [U₀] using hu))
        (Submodule.mem_sup_right ⟨v, hv, rfl⟩)

/-- For any finite-dimensional Lie algebra `N₀` over a field `K` of characteristic zero, the
semisimple derivation rank of `N₀ × FavreN7 K` is at most that of `N₀`. -/
theorem semisimpleDerivRank_prod_favreN7_le (K N₀ : Type*) [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] :
    semisimpleDerivRank K (N₀ × FavreN7 K) ≤ semisimpleDerivRank K N₀ := by
  let restrictFavre : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K) →
      LieDerivation K (FavreN7 K) (FavreN7 K) := fun D ↦
    { toLinearMap :=
        { toFun := fun y ↦ (D ((0 : N₀), y)).2
          map_add' := fun y₁ y₂ ↦ by
            have h : ((0 : N₀), y₁ + y₂) = (0, y₁) + (0, y₂) := Prod.ext (add_zero 0).symm rfl
            rw [h, map_add, Prod.snd_add]
          map_smul' := fun c y ↦ by
            have h : ((0 : N₀), c • y) = c • ((0 : N₀), y) := Prod.ext (smul_zero c).symm rfl
            rw [h, map_smul]; rfl }
      leibniz' := fun y₁ y₂ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hbr : ((0 : N₀), ⁅y₁, y₂⁆) = ⁅((0 : N₀), y₁), ((0 : N₀), y₂)⁆ :=
          Prod.ext (lie_zero (0 : N₀)).symm rfl
        rw [hbr, D.apply_lie_eq_sub]; rfl }
  have hD₇_ann_cent : ∀ (D : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K))
      (w : FavreN7 K), w ∈ LieAlgebra.center K (FavreN7 K) → restrictFavre D w = 0 := by
    intro D w hw; obtain ⟨c, rfl⟩ := (mem_center_favreN7_iff w).mp hw
    have he7 : restrictFavre D (e7 K) = 0 := by
      rw [← (favreDerivEquiv K).symm_apply_apply (restrictFavre D),
        favreDerivEquiv_symm_apply, favreDerivOfVec_e7]
    rw [map_smul, he7, smul_zero]
  have hD_cent_fst : ∀ (D : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K))
      (w : FavreN7 K), w ∈ LieAlgebra.center K (FavreN7 K) → (D ((0 : N₀), w)).1 = 0 := by
    intro D w hw; obtain ⟨c, rfl⟩ := (mem_center_favreN7_iff w).mp hw
    have h1 : ((0 : N₀), c • e7 K) = c • ⁅((0 : N₀), e1 K), ((0 : N₀), e6 K)⁆ :=
      Prod.ext (by simp) (by simp [lie_e1_e6])
    rw [h1, map_smul, D.apply_lie_eq_add]
    simp only [Prod.smul_fst, Prod.fst_add, LieAlgebra.Prod.bracket_apply,
      lie_zero, zero_lie, add_zero, smul_zero]
  have hsnd_cent : ∀ (D : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K)) (x : N₀),
      (D (x, (0 : FavreN7 K))).2 ∈ LieAlgebra.center K (FavreN7 K) := by
    intro D x; rw [LieModule.mem_maxTrivSubmodule]; intro y
    have h0 : ⁅(x, (0 : FavreN7 K)), ((0 : N₀), y)⁆ = 0 :=
      Prod.ext (lie_zero x) (zero_lie y)
    have hbr : D ⁅(x, (0 : FavreN7 K)), ((0 : N₀), y)⁆ = 0 := by rw [h0, map_zero]
    rw [D.apply_lie_eq_add] at hbr
    have hbr2 := congrArg Prod.snd hbr
    rw [Prod.snd_add, LieAlgebra.Prod.bracket_apply, LieAlgebra.Prod.bracket_apply] at hbr2
    rw [← lie_skew]; exact neg_eq_zero.mpr (by simpa using hbr2)
  let proj₁ : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K) →ₗ⁅K⁆
      LieDerivation K N₀ N₀ :=
    { toFun := fun D ↦
        { toLinearMap :=
            { toFun := fun x ↦ (D (x, (0 : FavreN7 K))).1
              map_add' := fun x₁ x₂ ↦ by
                have h : (x₁ + x₂, (0 : FavreN7 K)) = (x₁, 0) + (x₂, 0) :=
                  Prod.ext rfl (add_zero 0).symm
                rw [h, map_add, Prod.fst_add]
              map_smul' := fun c x ↦ by
                have h : (c • x, (0 : FavreN7 K)) = c • (x, (0 : FavreN7 K)) :=
                  Prod.ext rfl (smul_zero c).symm
                rw [h, map_smul]; rfl }
          leibniz' := fun x₁ x₂ ↦ by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hbr : (⁅x₁, x₂⁆, (0 : FavreN7 K)) =
                ⁅(x₁, (0 : FavreN7 K)), (x₂, (0 : FavreN7 K))⁆ :=
              Prod.ext rfl (lie_zero (0 : FavreN7 K)).symm
            rw [hbr, D.apply_lie_eq_sub]; rfl }
      map_add' := fun _ _ ↦ LieDerivation.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LieDerivation.ext fun _ ↦ rfl
      map_lie' := fun {D₁ D₂} ↦ LieDerivation.ext fun x ↦ by
        rw [LieDerivation.commutator_apply]
        change (D₁ (D₂ (x, 0)) - D₂ (D₁ (x, 0))).1 =
          (D₁ ((D₂ (x, 0)).1, 0)).1 - (D₂ ((D₁ (x, 0)).1, 0)).1
        have hstep : ∀ (A B : LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K)),
            (A (B (x, (0 : FavreN7 K)))).1 = (A ((B (x, 0)).1, 0)).1 := fun A B ↦ by
          have hsp : B (x, (0 : FavreN7 K)) =
              ((B (x, 0)).1, 0) + ((0 : N₀), (B (x, 0)).2) := Prod.ext (by simp) (by simp)
          conv_lhs => rw [hsp, map_add, Prod.fst_add, hD_cent_fst A _ (hsnd_cent B x), add_zero]
        rw [Prod.fst_sub, hstep D₁ D₂, hstep D₂ D₁] }
  obtain ⟨T, hT, hT_dim⟩ := exists_isSemisimpleDerivSubalgebra_finrank_eq K (N₀ × FavreN7 K)
  obtain ⟨hT_ab, hT_ss⟩ := isSemisimpleDerivSubalgebra_iff.mp hT
  let W : Submodule K (N₀ × FavreN7 K) :=
    { carrier := { p : N₀ × FavreN7 K | p.2 ∈ LieAlgebra.center K (FavreN7 K) }
      zero_mem' := (LieAlgebra.center K (FavreN7 K)).zero_mem
      add_mem' := fun ha hb ↦ (LieAlgebra.center K (FavreN7 K)).add_mem ha hb
      smul_mem' := fun c _ ha ↦ (LieAlgebra.center K (FavreN7 K)).smul_mem c ha }
  have hT₁_ab : IsLieAbelian (T.map proj₁) := by
    refine ⟨?_⟩
    rintro ⟨_, D₁, hD₁, rfl⟩ ⟨_, D₂, hD₂, rfl⟩
    ext1
    change ⁅proj₁ D₁, proj₁ D₂⁆ = 0
    rw [← proj₁.map_lie]
    have hcomm : ⁅D₁, D₂⁆ = 0 := congrArg Subtype.val (hT_ab.trivial ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩)
    rw [hcomm, map_zero]
  have hT₁_ss : ∀ D ∈ T.map proj₁, Module.End.IsSemisimple (D : Module.End K N₀) := by
    rintro _ ⟨D, hD, rfl⟩
    have hW_inv : W ∈ Module.End.invtSubmodule (D : Module.End K (N₀ × FavreN7 K)) := by
      rw [Module.End.mem_invtSubmodule]; intro p hp; rw [Submodule.mem_comap]
      change (D p).2 ∈ LieAlgebra.center K (FavreN7 K)
      have hp_sp : p = (p.1, (0 : FavreN7 K)) + ((0 : N₀), p.2) :=
        Prod.ext (by simp) (by simp)
      rw [hp_sp, map_add, Prod.snd_add]
      have h0 : ((D ((0 : N₀), p.2)).2) = 0 := hD₇_ann_cent D p.2 hp
      change (D (p.1, (0 : FavreN7 K))).2 + (D ((0 : N₀), p.2)).2 ∈ _
      rw [h0, add_zero]
      exact hsnd_cent D p.1
    let D_W : Module.End K W := (D : Module.End K (N₀ × FavreN7 K)).restrict hW_inv
    have hD_W_ss : D_W.IsSemisimple := (hT_ss D hD).restrict _
    let π : W →ₗ[K] N₀ :=
      { toFun := fun p ↦ p.1.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker_inv : LinearMap.ker π ∈ D_W.invtSubmodule := by
      rw [Module.End.mem_invtSubmodule]; intro p hp
      rw [Submodule.mem_comap, LinearMap.mem_ker]
      rw [LinearMap.mem_ker] at hp
      have hp_eq : p.1 = ((0 : N₀), p.1.2) := Prod.ext hp rfl
      change (D p.1).1 = 0
      rw [hp_eq]
      exact hD_cent_fst D p.1.2 p.2
    obtain ⟨V, hV_inv, hV_compl⟩ := Module.End.isSemisimple_iff.mp hD_W_ss
      (LinearMap.ker π) hker_inv
    let eV : V ≃ₗ[K] N₀ := LinearEquiv.ofBijective (π.comp V.subtype) ⟨?_, ?_⟩
    · have hV_inv' : ∀ v ∈ V, D_W v ∈ V := (Module.End.mem_invtSubmodule D_W).mp hV_inv
      have hconj : ((proj₁ D : LieDerivation K N₀ N₀) : Module.End K N₀) =
          eV.conj (D_W.restrict hV_inv') := by
        refine LinearMap.ext fun x ↦ ?_
        obtain ⟨v, rfl⟩ := eV.surjective x
        rw [LinearEquiv.conj_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eV.symm_apply_apply]
        change (D (v.1.1.1, (0 : FavreN7 K))).1 = (D v.1.1).1
        have hv : v.1.1 = (v.1.1.1, (0 : FavreN7 K)) + ((0 : N₀), v.1.1.2) :=
          Prod.ext (by simp) (by simp)
        conv_rhs => rw [hv, map_add, Prod.fst_add, hD_cent_fst D _ v.1.2, add_zero]
      exact (congrArg Module.End.IsSemisimple hconj).mpr
        (isSemisimple_conj_end_mpe eV (hD_W_ss.restrict hV_inv'))
    · intro v₁ v₂ hv; apply Subtype.ext
      have hsub : v₁.1 - v₂.1 ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hv
      exact sub_eq_zero.mp ((Submodule.mem_bot _).mp
        (hV_compl.disjoint.le_bot ⟨hsub, V.sub_mem v₁.2 v₂.2⟩))
    · intro x
      have hxW : (x, (0 : FavreN7 K)) ∈ W := (LieAlgebra.center K (FavreN7 K)).zero_mem
      obtain ⟨k, hk, v, hv, hkv⟩ := Submodule.mem_sup.mp
        (hV_compl.codisjoint.eq_top ▸ Submodule.mem_top :
          (⟨(x, 0), hxW⟩ : W) ∈ LinearMap.ker π ⊔ V)
      refine ⟨⟨v, hv⟩, ?_⟩
      change π v = x
      have h := congrArg π hkv
      rw [map_add, LinearMap.mem_ker.mp hk, zero_add] at h
      exact h
  have hT₁ : IsSemisimpleDerivSubalgebra K N₀ (T.map proj₁) :=
    isSemisimpleDerivSubalgebra_iff.mpr ⟨hT₁_ab, hT₁_ss⟩
  let φ : T →ₗ[K] (T.map proj₁) :=
    { toFun := fun D ↦ ⟨proj₁ D.1, (LieSubalgebra.mem_map proj₁ T (proj₁ D.1)).mpr ⟨D.1, D.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add proj₁ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul proj₁ _ _) }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨D, hDT⟩ hker; rw [Submodule.mem_bot]; apply Subtype.ext
    rw [LinearMap.mem_ker] at hker
    have hD1 : ∀ x : N₀, (D (x, (0 : FavreN7 K))).1 = 0 := fun x ↦
      DFunLike.congr_fun (congrArg Subtype.val hker) x
    let D₇ := restrictFavre D
    obtain ⟨k, hk⟩ := forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
      (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
      (by rw [finrank_favreN7]; omega) D₇
    have hD_split : ∀ p : N₀ × FavreN7 K,
        D p = ((D ((0 : N₀), p.2)).1, (D (p.1, (0 : FavreN7 K))).2 + D₇ p.2) := fun ⟨a, y⟩ ↦ by
      have hp : (a, y) = (a, (0 : FavreN7 K)) + ((0 : N₀), y) :=
        Prod.ext (add_zero a).symm (zero_add y).symm
      conv_lhs => rw [hp, map_add]
      exact Prod.ext (by simp [hD1 a]) rfl
    have hind : ∀ (m : ℕ) (p : N₀ × FavreN7 K),
        (((D : Module.End K (N₀ × FavreN7 K)) ^ m) p).2 -
          (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) ∈ LieAlgebra.center K (FavreN7 K) :=
      fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro p; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (D (((D : Module.End K (N₀ × FavreN7 K)) ^ m) p)).2 -
          D₇ (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) ∈ LieAlgebra.center K (FavreN7 K)
        rw [hD_split]
        have hrew : (D ((((D : Module.End K (N₀ × FavreN7 K)) ^ m) p).1, (0 : FavreN7 K))).2 +
            D₇ (((D : Module.End K (N₀ × FavreN7 K)) ^ m) p).2 -
            D₇ (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2) =
            (D ((((D : Module.End K (N₀ × FavreN7 K)) ^ m) p).1, (0 : FavreN7 K))).2 +
              D₇ ((((D : Module.End K (N₀ × FavreN7 K)) ^ m) p).2 -
                (((D₇ : Module.End K (FavreN7 K)) ^ m) p.2)) := by rw [map_sub]; abel
        rw [hrew, hD₇_ann_cent D _ (ih p), add_zero]
        exact hsnd_cent D _
    have hD_nil : IsNilpotent (D : Module.End K (N₀ × FavreN7 K)) := by
      refine ⟨k + 2, LinearMap.ext fun p ↦ ?_⟩
      have hk_cent : (((D : Module.End K (N₀ × FavreN7 K)) ^ k) p).2 ∈
          LieAlgebra.center K (FavreN7 K) := by
        have h := hind k p; rw [hk, LinearMap.zero_apply, sub_zero] at h; exact h
      have hstep1 : ((D : Module.End K (N₀ × FavreN7 K)) ^ (k + 1)) p =
          ((0 : N₀), (D ((((D : Module.End K (N₀ × FavreN7 K)) ^ k) p).1,
            (0 : FavreN7 K))).2) := by
        rw [pow_succ', mul_apply_eq_comp]
        change D (((D : Module.End K (N₀ × FavreN7 K)) ^ k) p) = _
        rw [hD_split, hD_cent_fst D _ hk_cent, hD₇_ann_cent D _ hk_cent, add_zero]
      rw [pow_succ', mul_apply_eq_comp, hstep1]
      change D ((0 : N₀), (D ((((D : Module.End K (N₀ × FavreN7 K)) ^ k) p).1,
        (0 : FavreN7 K))).2) = 0
      have hz_cent := hsnd_cent D (((D : Module.End K (N₀ × FavreN7 K)) ^ k) p).1
      rw [hD_split]; dsimp only
      rw [hD_cent_fst D _ hz_cent]
      change ((0 : N₀), (D (0 : N₀ × FavreN7 K)).2 +
        D₇ ((D ((((D : Module.End K (N₀ × FavreN7 K)) ^ k) p).1, (0 : FavreN7 K))).2)) = 0
      rw [map_zero, Prod.snd_zero, zero_add, hD₇_ann_cent D _ hz_cent]
      rfl
    exact LieDerivation.ext fun p ↦
      LinearMap.congr_fun (eq_zero_of_isNilpotent_of_isSemisimple_mpe hD_nil (hT_ss D hDT)) p
  have hfin_map : Module.finrank K T ≤ Module.finrank K (T.map proj₁) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [← hT_dim]
  exact hfin_map.trans (finrank_le_semisimpleDerivRank hT₁)

/-- Over an algebraically closed field of characteristic zero, every solvable extension `R'` of
`N₀ × FavreN7 K` has dimension at most `Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀`. -/
theorem finrank_le_add_semisimpleDerivRank_of_isSolvableExtension_prod_favreN7
    {K N₀ R' : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    [LieRing R'] [LieAlgebra K R'] (hExt : IsSolvableExtension K (N₀ × FavreN7 K) R') :
    Module.finrank K R' ≤ Module.finrank K N₀ + 7 + semisimpleDerivRank K N₀ := by
  have _ : LieRing.IsNilpotent (N₀ × FavreN7 K) := lieRing_isNilpotent_prod
  have h1 := finrank_le_add_semisimpleDerivRank_of_isSolvableExtension hExt
  have h2 := semisimpleDerivRank_prod_favreN7_le K N₀
  rw [Module.finrank_prod, finrank_favreN7 K] at h1
  omega

/-- Lie algebra homomorphism sending `t ∈ T₀` to the derivation `prodDeriv t (lam t • D₇)` on
`N₀ × FavreN7 K`, for an abelian subalgebra `T₀ ≤ LieDerivation K N₀ N₀`. -/
def extProdToricDerivHom {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    T₀ →ₗ⁅K⁆ LieDerivation K (N₀ × FavreN7 K) (N₀ × FavreN7 K) where
  toFun t := prodDeriv (t : LieDerivation K N₀ N₀) (lam t • D₇)
  map_add' t₁ t₂ := LieDerivation.ext fun p ↦ Prod.ext
    (by simp [prodDeriv_apply]) (by simp [prodDeriv_apply, map_add, add_smul])
  map_smul' c t := LieDerivation.ext fun p ↦ Prod.ext
    (by simp [prodDeriv_apply]) (by simp [prodDeriv_apply, map_smul, smul_smul])
  map_lie' {t₁ t₂} := by
    have hcomm : ⁅t₁, t₂⁆ = 0 := hT₀.trivial t₁ t₂
    rw [hcomm]
    refine LieDerivation.ext fun ⟨x, y⟩ ↦ ?_
    rw [LieDerivation.commutator_apply]
    have h0 : ⁅(t₁ : LieDerivation K N₀ N₀), (t₂ : LieDerivation K N₀ N₀)⁆ = 0 := by
      have h := congrArg Subtype.val hcomm
      simpa [LieSubalgebra.coe_bracket] using h
    have hx : t₁.1 (t₂.1 x) - t₂.1 (t₁.1 x) = 0 := by
      have h := DFunLike.congr_fun h0 x
      simpa [LieDerivation.commutator_apply] using h
    simp only [ZeroMemClass.coe_zero, map_zero, zero_smul, prodDeriv_apply,
      LieDerivation.coe_zero, Pi.zero_apply]
    refine Prod.ext hx.symm ?_
    change (0 : FavreN7 K) =
      (lam t₁ • D₇) ((lam t₂ • D₇) y) - (lam t₂ • D₇) ((lam t₁ • D₇) y)
    simp only [LieDerivation.smul_apply, map_smul, smul_smul,
      mul_comm (lam t₁) (lam t₂), sub_self]

/-- Evaluation of the derivation homomorphism defining `ExtProdToric`. -/
theorem extProdToricDerivHom_apply {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) (t : T₀) :
    extProdToricDerivHom hT₀ lam D₇ t =
      prodDeriv (t : LieDerivation K N₀ N₀) (lam t • D₇) := by
  rfl

private theorem finiteDimensional_derivSubalgebra {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀]
    (T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)) :
    FiniteDimensional K T₀ := by
  let _ : FiniteDimensional K (LieDerivation K N₀ N₀) := FiniteDimensional.of_injective
    { toFun := fun D : LieDerivation K N₀ N₀ ↦ (D : Module.End K N₀)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ LieDerivation.ext fun x ↦ LinearMap.congr_fun h x)
  exact inferInstance

/-- Toric-parametrized solvable product extension `(N₀ × FavreN7 K) ⋊ T₀`. -/
abbrev ExtProdToric {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :=
  (N₀ × FavreN7 K) ⋊⁅extProdToricDerivHom hT₀ lam D₇⁆ T₀

private def extProdToricKerEquiv {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    (LieAlgebra.SemiDirectSum.projr (extProdToricDerivHom hT₀ lam D₇)).ker ≃ₗ⁅K⁆
      (N₀ × FavreN7 K) :=
  let ψ := extProdToricDerivHom hT₀ lam D₇
  { toFun := fun z ↦ z.1.left
    invFun := fun x ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ x, rfl⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {z₁ z₂} ↦ by
      have hr₁ : z₁.1.right = 0 := z₁.2; have hr₂ : z₂.1.right = 0 := z₂.2
      change ⁅z₁.1.left, z₂.1.left⁆ + ψ z₁.1.right z₂.1.left - ψ z₂.1.right z₁.1.left = _
      simp [hr₁, hr₂]
    left_inv := fun ⟨⟨l, r⟩, hr⟩ ↦ by have hr0 : r = 0 := hr; subst hr0; rfl
    right_inv := fun _ ↦ rfl }

/-- Dimension of `ExtProdToric hT₀ lam D₇`. -/
theorem finrank_extProdToric {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    Module.finrank K (ExtProdToric hT₀ lam D₇) =
      Module.finrank K N₀ + 7 + Module.finrank K T₀ := by
  rw [(LieAlgebra.SemiDirectSum.toProdl _).finrank_eq, Module.finrank_prod,
    Module.finrank_prod, finrank_favreN7 K]

private theorem isSolvable_extProdToric {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K)
    (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    LieAlgebra.IsSolvable (ExtProdToric hT₀ lam D₇) := by
  have _ : LieRing.IsNilpotent (N₀ × FavreN7 K) := lieRing_isNilpotent_prod
  have _ : IsLieAbelian T₀ := hT₀
  have hker : LieAlgebra.IsSolvable
      (LieAlgebra.SemiDirectSum.projr (extProdToricDerivHom hT₀ lam D₇)).ker :=
    (LieAlgebra.solvable_iff_equiv_solvable (extProdToricKerEquiv hT₀ lam D₇)).mpr inferInstance
  exact LieAlgebra.isSolvable_of_isSolvable_ker hker (LieAlgebra.ofAbelianIsSolvable T₀)

private theorem nilradical_extProdToric {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    (lam : T₀ →ₗ[K] K) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    TauCeti.LieAlgebra.nilradical K (ExtProdToric hT₀_ab lam D₇) =
      (LieAlgebra.SemiDirectSum.projr (extProdToricDerivHom hT₀_ab lam D₇)).ker := by
  have _ : LieRing.IsNilpotent (N₀ × FavreN7 K) := lieRing_isNilpotent_prod
  let ψ := extProdToricDerivHom hT₀_ab lam D₇
  let I : LieIdeal K (ExtProdToric hT₀_ab lam D₇) := (LieAlgebra.SemiDirectSum.projr ψ).ker
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hz
    let f₀ : Module.End K N₀ :=
      (LieAlgebra.ad K N₀ z.left.1 : Module.End K N₀) + (z.right.1 : Module.End K N₀)
    have hf₀_pow : ∀ (m : ℕ) (w : N₀),
        (((LieAlgebra.ad K (ExtProdToric hT₀_ab lam D₇) z :
          Module.End K (ExtProdToric hT₀_ab lam D₇)) ^ m)
          (LieAlgebra.SemiDirectSum.inl ψ (w, 0))) =
          LieAlgebra.SemiDirectSum.inl ψ ((f₀ ^ m) w, 0) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro w; rw [pow_succ', mul_apply_eq_comp, ih w, LieAlgebra.ad_apply]
        refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
        · rw [pow_succ', mul_apply_eq_comp]
          change (⁅z.left, ((f₀ ^ m) w, (0 : FavreN7 K))⁆ +
            ψ z.right ((f₀ ^ m) w, (0 : FavreN7 K)) - ψ 0 z.left).1 = f₀ ((f₀ ^ m) w)
          simp [ψ, extProdToricDerivHom, prodDeriv_apply, f₀]
        · change (⁅z.left, ((f₀ ^ m) w, (0 : FavreN7 K))⁆ +
            ψ z.right ((f₀ ^ m) w, (0 : FavreN7 K)) - ψ 0 z.left).2 = 0
          simp [ψ, extProdToricDerivHom, prodDeriv_apply]
        · change ⁅z.right, (0 : T₀)⁆ = 0; rw [lie_zero]
    have hf₀_nil : IsNilpotent f₀ := ⟨k, LinearMap.ext fun w ↦ by
      have h0 := congrArg (fun p : ExtProdToric hT₀_ab lam D₇ ↦ p.left.1)
        (LinearMap.congr_fun hk (LieAlgebra.SemiDirectSum.inl ψ (w, 0)))
      rw [hf₀_pow k w, LinearMap.zero_apply] at h0; exact h0⟩
    change z.right = 0
    exact Subtype.ext (eq_zero_of_isNilpotent_ad_add_derivation z.right.1
      (hT₀_ss z.right.1 z.right.2) z.left.1 hf₀_nil)
  · exact LieIdeal.le_nilradical K (ExtProdToric hT₀_ab lam D₇) I
      (extProdToricKerEquiv hT₀_ab lam D₇).injective.lieAlgebra_isNilpotent

/-- Whenever `T₀` is a semisimple derivation subalgebra of `N₀`, `ExtProdToric hT₀_ab lam D₇` is a
solvable extension of `N₀ × FavreN7 K`. -/
theorem isSolvableExtension_extProdToric {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    (lam : T₀ →ₗ[K] K) (D₇ : LieDerivation K (FavreN7 K) (FavreN7 K)) :
    IsSolvableExtension K (N₀ × FavreN7 K) (ExtProdToric hT₀_ab lam D₇) := by
  have _ : FiniteDimensional K T₀ := finiteDimensional_derivSubalgebra T₀
  refine ⟨⟨inferInstance, ⟨?_⟩⟩, isSolvable_extProdToric hT₀_ab lam D₇⟩
  rw [nilradical_extProdToric hT₀_ab hT₀_ss lam D₇]
  exact extProdToricKerEquiv hT₀_ab lam D₇

/-- With zero derivation on `FavreN7 K`, `ExtProdToric hT₀_ab lam 0` is a split Lie algebra. -/
theorem isSplitLieAlgebra_extProdToric_zero {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    (lam : T₀ →ₗ[K] K) :
    IsSplitLieAlgebra K (ExtProdToric hT₀_ab lam 0) := by
  have _ : FiniteDimensional K T₀ := finiteDimensional_derivSubalgebra T₀
  let ψ := extProdToricDerivHom hT₀_ab lam (0 : LieDerivation K (FavreN7 K) (FavreN7 K))
  let T : LieSubalgebra K (ExtProdToric hT₀_ab lam 0) := (LieAlgebra.SemiDirectSum.inr ψ).range
  have _ : IsLieAbelian T₀ := hT₀_ab
  have hT_ab : IsLieAbelian T :=
    (lie_abelian_iff_equiv_lie_abelian
      (LieEquiv.ofInjective (LieAlgebra.SemiDirectSum.inr ψ)
        (fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.right h))).mp inferInstance
  refine ⟨inferInstance, ⊥, T, isSemisimple_bot_mpe K _, hT_ab, ?_, ?_, ?_⟩
  · rw [LieSubalgebra.bot_toSubmodule, bot_sup_eq, nilradical_extProdToric hT₀_ab hT₀_ss lam 0,
      sup_comm]
    exact (LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr (ψ := ψ)).codisjoint.eq_top
  · intro _ _ s hs; rw [LieSubalgebra.mem_bot] at hs; subst hs; exact lie_zero _
  · rintro _ ⟨b, rfl⟩
    let eProd := LieAlgebra.SemiDirectSum.toProdl ψ
    have had_eq : LieAlgebra.ad K (ExtProdToric hT₀_ab lam 0)
        (LieAlgebra.SemiDirectSum.inr ψ b) =
        eProd.symm.conj
          ((((b.1 : LieDerivation K N₀ N₀) : Module.End K N₀).prodMap
            (0 : Module.End K (FavreN7 K))).prodMap (0 : Module.End K T₀)) := by
      refine LinearMap.ext fun ⟨⟨x, y⟩, r⟩ ↦ ?_
      simp only [LinearEquiv.conj_apply]
      refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
      · change (⁅(0 : N₀ × FavreN7 K), (x, y)⁆ + ψ b (x, y) - ψ r 0).1 = b.1 x
        simp [ψ, extProdToricDerivHom, prodDeriv_apply]
      · change (⁅(0 : N₀ × FavreN7 K), (x, y)⁆ + ψ b (x, y) - ψ r 0).2 = 0
        simp [ψ, extProdToricDerivHom, prodDeriv_apply]
      · change ⁅b, r⁆ = 0; exact hT₀_ab.trivial b r
    refine ⟨had_eq ▸ isSemisimple_conj_end_mpe eProd.symm
      (((hT₀_ss b.1 b.2).prodMap (isSemisimple_zero_end_mpe K _)).prodMap
        (isSemisimple_zero_end_mpe K T₀)), fun hne had0 ↦ hne ?_⟩
    have hb0 : b = 0 := by
      apply Subtype.ext; refine LieDerivation.ext fun x ↦ ?_
      rw [ZeroMemClass.coe_zero, LieDerivation.coe_zero, Pi.zero_apply]
      have h0 := congrArg (fun p : ExtProdToric hT₀_ab lam 0 ↦ p.left.1)
        (LinearMap.congr_fun had0 (LieAlgebra.SemiDirectSum.inl ψ (x, 0)))
      change (⁅(0 : N₀ × FavreN7 K), (x, (0 : FavreN7 K))⁆ +
        ψ b (x, (0 : FavreN7 K)) - ψ 0 0).1 = 0 at h0
      simpa [ψ, extProdToricDerivHom, prodDeriv_apply] using h0
    subst hb0; exact map_zero _

/-- With `favreOuterNonCentralDeriv K` and `lam b₀ = 1`, `ExtProdToric` is not split. -/
theorem not_isSplitLieAlgebra_extProdToric_outer {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    {lam : T₀ →ₗ[K] K} {b₀ : T₀} (hb₀ : lam b₀ = 1) :
    ¬ IsSplitLieAlgebra K (ExtProdToric hT₀_ab lam (favreOuterNonCentralDeriv K)) := by
  intro hSplit
  let L := ExtProdToric hT₀_ab lam (favreOuterNonCentralDeriv K)
  let ψ := extProdToricDerivHom hT₀_ab lam (favreOuterNonCentralDeriv K)
  rcases hSplit with ⟨_, S, T, hS_ss, _, hsup, _, had⟩
  have hS_bot : S = ⊥ := by
    have _ : LieAlgebra.IsSolvable L :=
      isSolvable_extProdToric hT₀_ab lam (favreOuterNonCentralDeriv K)
    have hS_sol : LieAlgebra.IsSolvable S :=
      (show Function.Injective S.incl from Subtype.val_injective).lieAlgebra_isSolvable
    have htop_sol : LieAlgebra.IsSolvable (⊤ : LieIdeal K S) :=
      (LieAlgebra.solvable_iff_equiv_solvable (LieIdeal.topEquiv (R := K) (L := S))).mpr hS_sol
    have hrad_top : LieAlgebra.radical K S = ⊤ :=
      eq_top_iff.mpr fun s _ ↦
        (le_sSup htop_sol : (⊤ : LieIdeal K S) ≤ LieAlgebra.radical K S) (LieSubmodule.mem_top s)
    have hrad_bot : LieAlgebra.radical K S = ⊥ := by
      have _ : LieAlgebra.IsSemisimple K S := hS_ss
      exact LieAlgebra.HasTrivialRadical.radical_eq_bot
    rw [eq_bot_iff]; intro s hs
    have hs_mem : (⟨s, hs⟩ : S) ∈ (⊥ : LieIdeal K S) := by rw [← hrad_bot, hrad_top]; trivial
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hs_mem)
  rw [hS_bot, LieSubalgebra.bot_toSubmodule, bot_sup_eq,
    nilradical_extProdToric hT₀_ab hT₀_ss lam (favreOuterNonCentralDeriv K)] at hsup
  obtain ⟨t, htT, u, hu, htu⟩ := Submodule.mem_sup.mp
    (hsup ▸ Submodule.mem_top : LieAlgebra.SemiDirectSum.inr ψ b₀ ∈
      T.toSubmodule ⊔ (LieAlgebra.SemiDirectSum.projr ψ).ker.toSubmodule)
  have hu_r : u.right = 0 := hu
  have ht_r : t.right = b₀ := by
    have h := congrArg LieAlgebra.SemiDirectSum.right htu
    change t.right + u.right = b₀ at h
    rw [hu_r, add_zero] at h
    exact h
  let W₇ : Submodule K L :=
    { carrier := { p : L | p.left.1 = 0 ∧ p.right = 0 }, zero_mem' := ⟨rfl, rfl⟩,
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        exact ⟨by change (a.left + b.left).1 = 0; rw [Prod.fst_add, ha.1, hb.1, add_zero],
          by change a.right + b.right = 0; rw [ha.2, hb.2, add_zero]⟩,
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact ⟨by change (r • a.left).1 = 0; rw [Prod.smul_fst, ha.1, smul_zero],
          by change r • a.right = 0; rw [ha.2, smul_zero]⟩ }
  have hW₇_inv : W₇ ∈ (LieAlgebra.ad K L t).invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; intro p hp; rw [Submodule.mem_comap]
    refine ⟨?_, ?_⟩
    · change (⁅t.left, p.left⁆ + ψ t.right p.left - ψ p.right t.left).1 = 0
      rw [hp.2, map_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
        Prod.fst_add, LieAlgebra.Prod.bracket_apply, hp.1, lie_zero, zero_add]
      dsimp only [ψ]
      rw [extProdToricDerivHom_apply, prodDeriv_apply, hp.1, map_zero]
    · change ⁅t.right, p.right⁆ = 0; rw [hp.2, lie_zero]
  let eW₇ : FavreN7 K ≃ₗ[K] W₇ :=
    { toFun := fun y ↦ ⟨LieAlgebra.SemiDirectSum.inl ψ (0, y), ⟨rfl, rfl⟩⟩,
      invFun := fun p ↦ p.1.left.2,
      map_add' := fun _ _ ↦ Subtype.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext (add_zero 0).symm rfl) (add_zero 0).symm),
      map_smul' := fun c _ ↦ Subtype.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext (smul_zero c).symm rfl) (smul_zero c).symm),
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨⟨x₀, y⟩, r⟩, hx₀, hr⟩ ↦ by
        obtain rfl : x₀ = 0 := hx₀; obtain rfl : r = 0 := hr; rfl }
  let D₇ : LieDerivation K (FavreN7 K) (FavreN7 K) :=
    LieDerivation.ad K (FavreN7 K) t.left.2 + lam t.right • favreOuterNonCentralDeriv K
  have hD₇_conj : (D₇ : Module.End K (FavreN7 K)) =
      eW₇.symm.conj ((LieAlgebra.ad K L t).restrict
        ((Module.End.mem_invtSubmodule _).mp hW₇_inv)) := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm, LinearMap.restrict_apply]
    change D₇ y = ⁅t, LieAlgebra.SemiDirectSum.inl ψ (0, y)⁆.left.2
    rw [LieDerivation.add_apply, LieDerivation.smul_apply, LieAlgebra.SemiDirectSum.inl_eq_mk,
      LieAlgebra.SemiDirectSum.lie_eq_mk, Prod.snd_sub, Prod.snd_add, map_zero,
      LieDerivation.coe_zero, Pi.zero_apply, Prod.snd_zero, sub_zero,
      LieAlgebra.Prod.bracket_apply]
    dsimp only [ψ]
    rw [extProdToricDerivHom_apply, prodDeriv_apply]
    dsimp only
    rw [LieDerivation.ad_apply_apply]
    rfl
  have hD₇_ss : Module.End.IsSemisimple (D₇ : Module.End K (FavreN7 K)) :=
    hD₇_conj ▸ isSemisimple_conj_end_mpe eW₇.symm ((had t htT).1.restrict _)
  have hD₇_nil : IsNilpotent (D₇ : Module.End K (FavreN7 K)) :=
    forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
      (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
      (by rw [finrank_favreN7]; omega) D₇
  have hD₇_zero : D₇ = 0 := LieDerivation.ext fun y ↦
    LinearMap.congr_fun (eq_zero_of_isNilpotent_of_isSemisimple_mpe hD₇_nil hD₇_ss) y
  have hlam : lam t.right = 1 := by rw [ht_r, hb₀]
  have hout_in : favreOuterNonCentralDeriv K ∈ LieDerivation.innerIdeal K (FavreN7 K) := by
    have h1 : favreOuterNonCentralDeriv K = -LieDerivation.ad K (FavreN7 K) t.left.2 := by
      have h := hD₇_zero; dsimp only [D₇] at h; rw [hlam, one_smul] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, ← map_neg]
    exact LieDerivation.ad_mem_innerIdeal _
  exact favreOuterNonCentralDeriv_notMem_innerIdeal K hout_in

/-- Derivation on `ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)` acting as `b₀` on `N₀` and
`0` elsewhere, used to form `ExtProdToricM2`. -/
def extProdToricM2Deriv {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀) :
    LieDerivation K (ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K))
      (ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)) where
  toLinearMap :=
    { toFun := fun z ↦ ⟨(b₀.1 z.left.1, 0), 0⟩
      map_add' := fun _ _ ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext (map_add b₀.1 _ _) (add_zero 0).symm) (add_zero 0).symm
      map_smul' := fun c _ ↦ LieAlgebra.SemiDirectSum.ext
        (Prod.ext (map_smul b₀.1 _ _) (smul_zero c).symm) (smul_zero c).symm }
  leibniz' z₁ z₂ := by
    rcases z₁ with ⟨⟨x₁, y₁⟩, r₁⟩
    rcases z₂ with ⟨⟨x₂, y₂⟩, r₂⟩
    refine LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcomm1 : b₀.1 (r₁.1 x₂) = r₁.1 (b₀.1 x₂) := by
        have hc := congrArg (fun t : T₀ ↦ (t : LieDerivation K N₀ N₀) x₂)
          (hT₀.trivial b₀ r₁)
        exact sub_eq_zero.mp (by simpa [LieSubalgebra.coe_bracket, LieDerivation.commutator_apply]
          using hc)
      have hcomm2 : b₀.1 (r₂.1 x₁) = r₂.1 (b₀.1 x₁) := by
        have hc := congrArg (fun t : T₀ ↦ (t : LieDerivation K N₀ N₀) x₁)
          (hT₀.trivial b₀ r₂)
        exact sub_eq_zero.mp (by simpa [LieSubalgebra.coe_bracket, LieDerivation.commutator_apply]
          using hc)
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        extProdToricDerivHom_apply, prodDeriv_apply, LieAlgebra.Prod.bracket_apply,
        Prod.fst_sub, Prod.fst_add, map_zero, LieDerivation.coe_zero,
        Pi.zero_apply, sub_zero, map_sub, map_add, b₀.1.apply_lie_eq_sub, hcomm1, hcomm2]
      abel
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        extProdToricDerivHom_apply, prodDeriv_apply, LieAlgebra.Prod.bracket_apply,
        Prod.snd_sub, Prod.snd_add, lie_zero, map_zero,
        LieDerivation.coe_zero, Pi.zero_apply, add_zero, sub_zero]
    · dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        lie_zero, sub_self]

/-- Malcev-type splitting `(ExtProdToric hT₀ lam favreOuterNonCentralDeriv) ⋊ K` of dimension
`finrank K R₂ + 1`. -/
abbrev ExtProdToricM2 {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀) :=
  (ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)) ⋊⁅
    (extProdToricM2Deriv hT₀ lam b₀).lineHom⁆ K

/-- Canonical embedding into `ExtProdToricM2`. -/
def extProdToricToM2 {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀) :
    ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K) →ₗ⁅K⁆
      ExtProdToricM2 hT₀ lam b₀ :=
  LieAlgebra.SemiDirectSum.inl (extProdToricM2Deriv hT₀ lam b₀).lineHom

@[simp, grind =] theorem extProdToricToM2_apply {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀)
    (z : ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)) :
    extProdToricToM2 hT₀ lam b₀ z =
      LieAlgebra.SemiDirectSum.inl (extProdToricM2Deriv hT₀ lam b₀).lineHom z := by
  simp [extProdToricToM2]

/-- Dimension of `ExtProdToricM2`. -/
theorem finrank_extProdToricM2 {K N₀ : Type*} [Field K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀) :
    Module.finrank K (ExtProdToricM2 hT₀ lam b₀) =
      Module.finrank K (ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)) + 1 := by
  rw [(LieAlgebra.SemiDirectSum.toProdl _).finrank_eq, Module.finrank_prod,
    Module.finrank_self K]

private def extProdToricM2NilIdeal {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀) :
    LieIdeal K (ExtProdToricM2 hT₀ lam b₀) where
  carrier := { w : ExtProdToricM2 hT₀ lam b₀ | w.left.right + w.right • b₀ = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    calc (a.left.right + b.left.right) + (a.right + b.right) • b₀ =
        (a.left.right + a.right • b₀) + (b.left.right + b.right • b₀) := by rw [add_smul]; abel
      _ = 0 := by rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change c • a.left.right + (c • a.right) • b₀ = 0
    rw [smul_assoc, ← smul_add, ha, smul_zero]
  lie_mem {x m} _ := by
    change (⁅x, m⁆ : ExtProdToricM2 hT₀ lam b₀).left.right + ⁅x, m⁆.right • b₀ = 0
    have hr : ⁅x.left.right, m.left.right⁆ = 0 := hT₀.trivial _ _
    have h0 : (⁅x, m⁆ : ExtProdToricM2 hT₀ lam b₀).left.right = 0 := by
      simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk,
        LieAlgebra.SemiDirectSum.add_eq_mk, LieDerivation.lineHom_apply,
        LieDerivation.smul_apply, extProdToricM2Deriv]
      change ⁅x.left.right, m.left.right⁆ + x.right • (0 : T₀) - m.right • (0 : T₀) = 0
      rw [hr, smul_zero, smul_zero, add_zero, sub_zero]
    have h1 : (⁅x, m⁆ : ExtProdToricM2 hT₀ lam b₀).right = 0 := trivial_lie_zero K K _ _
    rw [h0, h1, zero_smul, add_zero]

/-- Evaluation of the outer derivation defining `ExtProdToricM2`. -/
theorem extProdToricM2Deriv_apply {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀)
    (z : ExtProdToric hT₀ lam (favreOuterNonCentralDeriv K)) :
    extProdToricM2Deriv hT₀ lam b₀ z = ⟨(b₀.1 z.left.1, 0), 0⟩ := by
  rfl

private theorem extProdToricM2_lie {K N₀ : Type*} [CommRing K]
    [LieRing N₀] [LieAlgebra K N₀] {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀ : IsLieAbelian T₀) (lam : T₀ →ₗ[K] K) (b₀ : T₀)
    (a b : ExtProdToricM2 hT₀ lam b₀) :
    ⁅a, b⁆ = ⟨⟨(⁅a.left.left.1, b.left.left.1⁆ +
        a.left.right.1 b.left.left.1 - b.left.right.1 a.left.left.1 +
        a.right • b₀.1 b.left.left.1 - b.right • b₀.1 a.left.left.1,
      ⁅a.left.left.2, b.left.left.2⁆ +
        lam a.left.right • favreOuterNonCentralDeriv K b.left.left.2 -
        lam b.left.right • favreOuterNonCentralDeriv K a.left.left.2),
      0⟩, 0⟩ := by
  rcases a with ⟨⟨⟨ax, ay⟩, ar⟩, ac⟩
  rcases b with ⟨⟨⟨bx, by_⟩, br⟩, bc⟩
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
  dsimp only
  rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
  simp only [LieDerivation.lineHom_apply, LieDerivation.smul_apply,
    extProdToricM2Deriv_apply, LieAlgebra.SemiDirectSum.smul_eq_mk]
  rw [LieAlgebra.SemiDirectSum.add_eq_mk, LieAlgebra.SemiDirectSum.sub_eq_mk]
  refine LieAlgebra.SemiDirectSum.ext
    (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) ?_) ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, LieAlgebra.Prod.bracket_apply,
      extProdToricDerivHom_apply, prodDeriv_apply]
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, LieAlgebra.Prod.bracket_apply,
      extProdToricDerivHom_apply, prodDeriv_apply, smul_zero, add_zero, sub_zero]
    rfl
  · dsimp only
    rw [hT₀.trivial, smul_zero, smul_zero, add_zero, sub_zero]
  · exact trivial_lie_zero K K ac bc

private theorem nilradical_extProdToricM2 {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    (lam : T₀ →ₗ[K] K) (b₀ : T₀) :
    TauCeti.LieAlgebra.nilradical K (ExtProdToricM2 hT₀_ab lam b₀) =
      extProdToricM2NilIdeal hT₀_ab lam b₀ := by
  let U := extProdToricM2NilIdeal hT₀_ab lam b₀
  let ψM := (extProdToricM2Deriv hT₀_ab lam b₀).lineHom
  let ψR := extProdToricDerivHom hT₀_ab lam (favreOuterNonCentralDeriv K)
  refine le_antisymm ?_ ?_
  · intro w hw
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hw
    let f₀ : Module.End K N₀ :=
      (LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) +
        ((w.left.right + w.right • b₀).1 : Module.End K N₀)
    have hf₀_pow : ∀ (m : ℕ) (u : N₀),
        (((LieAlgebra.ad K (ExtProdToricM2 hT₀_ab lam b₀) w :
          Module.End K (ExtProdToricM2 hT₀_ab lam b₀)) ^ m)
          (LieAlgebra.SemiDirectSum.inl ψM (LieAlgebra.SemiDirectSum.inl ψR (u, 0)))) =
          LieAlgebra.SemiDirectSum.inl ψM
            (LieAlgebra.SemiDirectSum.inl ψR ((f₀ ^ m) u, 0)) := fun m ↦ by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro u
        rw [pow_succ', mul_apply_eq_comp, ih u, LieAlgebra.ad_apply,
          LieAlgebra.SemiDirectSum.inl_eq_mk, LieAlgebra.SemiDirectSum.inl_eq_mk,
          extProdToricM2_lie]
        refine LieAlgebra.SemiDirectSum.ext
          (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) (by rfl)) (by rfl)
        · rw [pow_succ', mul_apply_eq_comp]
          dsimp only [f₀]
          rw [ZeroMemClass.coe_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
            zero_smul, sub_zero]
          simp [add_assoc]
        · dsimp only
          simp only [lie_zero, map_zero, smul_zero, zero_smul, add_zero, sub_zero]
          rfl
    have hf₀_nil : IsNilpotent f₀ := ⟨k, LinearMap.ext fun u ↦ by
      have h0 := congrArg (fun p : ExtProdToricM2 hT₀_ab lam b₀ ↦ p.left.left.1)
        (LinearMap.congr_fun hk
          (LieAlgebra.SemiDirectSum.inl ψM (LieAlgebra.SemiDirectSum.inl ψR (u, 0))))
      rw [hf₀_pow k u, LinearMap.zero_apply] at h0; exact h0⟩
    change w.left.right + w.right • b₀ = 0
    exact Subtype.ext (eq_zero_of_isNilpotent_ad_add_derivation (w.left.right + w.right • b₀).1
      (hT₀_ss _ (w.left.right + w.right • b₀).2) w.left.left.1 hf₀_nil)
  · refine LieIdeal.le_nilradical K (ExtProdToricM2 hT₀_ab lam b₀) U ?_
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]; rintro ⟨w, hwU⟩
    have hw_sum : w.left.right + w.right • b₀ = 0 := hwU
    have hw_sum_d : (w.left.right + w.right • b₀).1 = 0 := congrArg Subtype.val hw_sum
    let D₇ : LieDerivation K (FavreN7 K) (FavreN7 K) :=
      LieDerivation.ad K (FavreN7 K) w.left.left.2 +
        lam w.left.right • favreOuterNonCentralDeriv K
    have hD₇_nil : IsNilpotent (D₇ : Module.End K (FavreN7 K)) :=
      forall_isNilpotent_derivation_of_isCharacteristicallyNilpotent
        (by rw [isCharacteristicallyNilpotent_iff]; infer_instance)
        (by rw [finrank_favreN7]; omega) D₇
    obtain ⟨k₁, hk₁⟩ := (LieAlgebra.isNilpotent_iff_forall (R := K)).mp
      (inferInstance : LieRing.IsNilpotent N₀) w.left.left.1
    obtain ⟨k₂, hk₂⟩ := hD₇_nil
    refine ⟨max k₁ k₂ + 1, LinearMap.ext fun vSub ↦ ?_⟩
    obtain ⟨v, hvU⟩ := vSub
    have hbr_U : ∀ v₀ : ExtProdToricM2 hT₀_ab lam b₀, v₀.left.right = 0 → v₀.right = 0 →
        ⁅w, v₀⁆ = ⟨⟨(⁅w.left.left.1, v₀.left.left.1⁆, D₇ v₀.left.left.2), 0⟩, 0⟩ :=
      fun v₀ hv₀l hv₀r ↦ by
      rw [extProdToricM2_lie, hv₀l, hv₀r]
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) (by rfl)) (by rfl)
      · dsimp only
        rw [ZeroMemClass.coe_zero, LieDerivation.coe_zero, Pi.zero_apply, sub_zero,
          zero_smul, sub_zero]
        have hsum1 : w.left.right.1 v₀.left.left.1 + w.right • b₀.1 v₀.left.left.1 = 0 := by
          have h := DFunLike.congr_fun hw_sum_d v₀.left.left.1; simpa using h
        calc (⁅w.left.left.1, v₀.left.left.1⁆ + w.left.right.1 v₀.left.left.1) +
              w.right • b₀.1 v₀.left.left.1
            = ⁅w.left.left.1, v₀.left.left.1⁆ +
                (w.left.right.1 v₀.left.left.1 + w.right • b₀.1 v₀.left.left.1) := by abel
          _ = ⁅w.left.left.1, v₀.left.left.1⁆ := by rw [hsum1, add_zero]
      · dsimp only [D₇]
        rw [LieDerivation.add_apply, LieDerivation.smul_apply, LieDerivation.ad_apply_apply,
          map_zero, zero_smul, sub_zero]
    have hmem0 : ∀ (x : N₀) (y : FavreN7 K),
        (⟨⟨(x, y), 0⟩, 0⟩ : ExtProdToricM2 hT₀_ab lam b₀) ∈ U := fun _ _ ↦ by
      change (0 : T₀) + (0 : K) • b₀ = 0; simp
    have hiter : ∀ (m : ℕ) (x : N₀) (y : FavreN7 K),
        (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
          ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩ : ExtProdToricM2 hT₀_ab lam b₀) =
          ⟨⟨((((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x),
            (((D₇ : Module.End K (FavreN7 K)) ^ m) y)), 0⟩, 0⟩ := fun m ↦ by
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro x y; rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
        have hstep : (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
            ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩ : U) =
            ⟨⟨⟨(((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x,
              ((D₇ : Module.End K (FavreN7 K)) ^ m) y), 0⟩, 0⟩, hmem0 _ _⟩ :=
          Subtype.ext (ihm x y)
        change ((⁅(⟨w, hwU⟩ : U), (((LieAlgebra.ad K U ⟨w, hwU⟩ : Module.End K U) ^ m)
            ⟨⟨⟨(x, y), 0⟩, 0⟩, hmem0 x y⟩)⁆ : U) : ExtProdToricM2 hT₀_ab lam b₀) = _
        rw [hstep]
        change ⁅w, (⟨⟨(((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ m) x,
          ((D₇ : Module.End K (FavreN7 K)) ^ m) y), 0⟩, 0⟩ :
          ExtProdToricM2 hT₀_ab lam b₀)⁆ = _
        rw [hbr_U _ rfl rfl, pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; rfl
    apply Subtype.ext
    rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]
    let y₁ : FavreN7 K :=
      D₇ v.left.left.2 - lam v.left.right • favreOuterNonCentralDeriv K w.left.left.2
    have hstep1' : ⁅(⟨w, hwU⟩ : U), ⟨v, hvU⟩⁆ =
        (⟨⟨⟨(⁅w.left.left.1, v.left.left.1⁆, y₁), 0⟩, 0⟩, hmem0 _ _⟩ : U) := by
      apply Subtype.ext
      have hv_sum : v.left.right + v.right • b₀ = 0 := hvU
      have hv_sum_d : (v.left.right + v.right • b₀).1 = 0 := congrArg Subtype.val hv_sum
      change ⁅w, v⁆ = _
      rw [extProdToricM2_lie]
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) (by rfl)) (by rfl)
      · dsimp only
        have hsum1 : w.left.right.1 v.left.left.1 + w.right • b₀.1 v.left.left.1 = 0 := by
          have h := DFunLike.congr_fun hw_sum_d v.left.left.1; simpa using h
        have hsum2 : v.left.right.1 w.left.left.1 + v.right • b₀.1 w.left.left.1 = 0 := by
          have h := DFunLike.congr_fun hv_sum_d w.left.left.1; simpa using h
        calc ⁅w.left.left.1, v.left.left.1⁆ + w.left.right.1 v.left.left.1 -
              v.left.right.1 w.left.left.1 + w.right • b₀.1 v.left.left.1 -
              v.right • b₀.1 w.left.left.1
            = ⁅w.left.left.1, v.left.left.1⁆ +
                (w.left.right.1 v.left.left.1 + w.right • b₀.1 v.left.left.1) -
                (v.left.right.1 w.left.left.1 + v.right • b₀.1 w.left.left.1) := by abel
          _ = ⁅w.left.left.1, v.left.left.1⁆ := by rw [hsum1, hsum2, add_zero, sub_zero]
      · dsimp only [y₁, D₇]
        rw [LieDerivation.add_apply, LieDerivation.smul_apply, LieDerivation.ad_apply_apply]
    rw [hstep1', hiter]
    have h0_1 : (((LieAlgebra.ad K N₀ w.left.left.1 : Module.End K N₀) ^ max k₁ k₂)
        ⁅w.left.left.1, v.left.left.1⁆) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hk₁, LinearMap.zero_apply, map_zero]
    have h0_2 : (((D₇ : Module.End K (FavreN7 K)) ^ max k₁ k₂) y₁) = 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hk₂, LinearMap.zero_apply, map_zero]
    rw [h0_1, h0_2]; rfl

/-- `extProdToricToM2` is a Malcev-type splitting of `ExtProdToric` with
`favreOuterNonCentralDeriv K`. -/
theorem isMalcevTypeSplitting_extProdToric_outer {K N₀ : Type*} [Field K] [CharZero K]
    [LieRing N₀] [LieAlgebra K N₀] [FiniteDimensional K N₀] [LieRing.IsNilpotent N₀]
    {T₀ : LieSubalgebra K (LieDerivation K N₀ N₀)}
    (hT₀_ab : IsLieAbelian T₀)
    (hT₀_ss : ∀ D ∈ T₀, Module.End.IsSemisimple (D : Module.End K N₀))
    {lam : T₀ →ₗ[K] K} {b₀ : T₀} (hb₀ : lam b₀ = 1) :
    IsMalcevTypeSplitting K (ExtProdToric hT₀_ab lam (favreOuterNonCentralDeriv K))
      (ExtProdToricM2 hT₀_ab lam b₀) (extProdToricToM2 hT₀_ab lam b₀) := by
  have _ : FiniteDimensional K T₀ := finiteDimensional_derivSubalgebra T₀
  let R₂ := ExtProdToric hT₀_ab lam (favreOuterNonCentralDeriv K)
  let M₂ := ExtProdToricM2 hT₀_ab lam b₀
  let ψM := (extProdToricM2Deriv hT₀_ab lam b₀).lineHom
  let α := extProdToricToM2 hT₀_ab lam b₀
  have hinj : Function.Injective α := fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.left h
  let I : LieIdeal K M₂ := (LieAlgebra.SemiDirectSum.projr ψM).ker
  have hI_range : I.toLieSubalgebra = α.range := by
    ext ⟨l, r⟩
    exact ⟨fun hr ↦ by have hr0 : r = 0 := hr; subst hr0; exact ⟨l, rfl⟩,
      by rintro ⟨x, hx⟩
         have hr0 : r = 0 := (congrArg LieAlgebra.SemiDirectSum.right hx).symm; subst hr0; rfl⟩
  have hsup_U : α.range.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K M₂).toSubmodule = ⊤ := by
    rw [nilradical_extProdToricM2 hT₀_ab hT₀_ss lam b₀]
    refine le_antisymm le_top fun ⟨l, r⟩ _ ↦ ?_
    have hdecomp : (⟨l, r⟩ : M₂) =
        α ⟨l.left, l.right + r • b₀⟩ + ⟨⟨0, -(r • b₀)⟩, r⟩ := by
      simp only [α, extProdToricToM2, LieAlgebra.SemiDirectSum.add_eq_mk,
        LieAlgebra.SemiDirectSum.inl_eq_mk]
      exact LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (add_zero l.left).symm
          (by change l.right = (l.right + r • b₀) + -(r • b₀); abel))
        (zero_add r).symm
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨l.left, l.right + r • b₀⟩, rfl⟩)
      (Submodule.mem_sup_right (show (⟨⟨0, -(r • b₀)⟩, r⟩ : M₂) ∈
        extProdToricM2NilIdeal hT₀_ab lam b₀ by change -(r • b₀) + r • b₀ = 0; abel))
  let T_split : LieSubalgebra K M₂ :=
    { carrier := { w : M₂ | w.left.left = 0 ∧ lam w.left.right = 0 }
      zero_mem' := ⟨rfl, map_zero lam⟩
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        exact ⟨by change a.left.left + b.left.left = 0; rw [ha.1, hb.1, add_zero],
          by change lam (a.left.right + b.left.right) = 0; rw [map_add, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        exact ⟨by change c • a.left.left = 0; rw [ha.1, smul_zero],
          by change lam (c • a.left.right) = 0; rw [map_smul, ha.2, smul_zero]⟩
      lie_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        change (⁅a, b⁆ : M₂).left.left = 0 ∧ lam (⁅a, b⁆ : M₂).left.right = 0
        rw [extProdToricM2_lie, ha.1, hb.1]
        refine ⟨Prod.ext ?_ ?_, map_zero lam⟩
        · dsimp only
          simp only [Prod.fst_zero, zero_lie, map_zero, smul_zero, add_zero, sub_zero]
        · dsimp only
          simp only [Prod.snd_zero, zero_lie, map_zero, smul_zero, add_zero, sub_zero] }
  have hT_ab : IsLieAbelian T_split := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
    change (⁅a, b⁆ : M₂) = 0
    rw [extProdToricM2_lie, ha.1, hb.1]
    refine LieAlgebra.SemiDirectSum.ext (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) (by rfl))
      (by rfl)
    · dsimp only
      simp only [Prod.fst_zero, zero_lie, map_zero, smul_zero, add_zero, sub_zero]
      rfl
    · dsimp only
      simp only [Prod.snd_zero, zero_lie, map_zero, smul_zero, add_zero, sub_zero]
      rfl)⟩
  have had_T : ∀ t ∈ T_split,
      Module.End.IsSemisimple (LieAlgebra.ad K M₂ t) ∧ (t ≠ 0 → LieAlgebra.ad K M₂ t ≠ 0) := by
    intro t ⟨ht1, ht2⟩
    let ψR := extProdToricDerivHom hT₀_ab lam (favreOuterNonCentralDeriv K)
    let eProd : M₂ ≃ₗ[K] ((N₀ × FavreN7 K) × T₀) × K :=
      (LieAlgebra.SemiDirectSum.toProdl ψM).trans
        ((LieAlgebra.SemiDirectSum.toProdl ψR).prodCongr (LinearEquiv.refl K K))
    let tsum : T₀ := t.left.right + t.right • b₀
    have had_eq : LieAlgebra.ad K M₂ t = eProd.symm.conj
        ((((tsum.1 : Module.End K N₀).prodMap (0 : Module.End K (FavreN7 K))).prodMap
          (0 : Module.End K T₀)).prodMap (0 : Module.End K K)) := by
      refine LinearMap.ext fun z ↦ ?_
      have heProd_rhs : eProd.symm.conj
          ((((tsum.1 : Module.End K N₀).prodMap (0 : Module.End K (FavreN7 K))).prodMap
            (0 : Module.End K T₀)).prodMap (0 : Module.End K K)) z =
          ⟨⟨(tsum.1 z.left.left.1, 0), 0⟩, 0⟩ := by
        rw [LinearEquiv.conj_apply]
        exact eProd.symm_apply_eq.mpr rfl
      rw [heProd_rhs, LieAlgebra.ad_apply, extProdToricM2_lie, ht1]
      refine LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (Prod.ext ?_ ?_) rfl) rfl
      · dsimp only [tsum]
        rw [Prod.fst_zero, zero_lie, zero_add, map_zero, sub_zero, map_zero, smul_zero, sub_zero]
        simp
      · dsimp only
        rw [Prod.snd_zero, zero_lie, zero_add, map_zero, smul_zero, sub_zero, ht2, zero_smul]
    refine ⟨had_eq ▸ isSemisimple_conj_end_mpe eProd.symm
      ((((hT₀_ss tsum.1 tsum.2).prodMap (isSemisimple_zero_end_mpe K _)).prodMap
        (isSemisimple_zero_end_mpe K T₀)).prodMap (isSemisimple_zero_end_mpe K K)),
      fun hne had0 ↦ hne ?_⟩
    have htsum0 : tsum = 0 := by
      apply Subtype.ext; refine LieDerivation.ext fun x ↦ ?_
      have h0 := congrArg (fun p : M₂ ↦ p.left.left.1)
        (LinearMap.congr_fun had0 (α ⟨(x, 0), 0⟩))
      dsimp only [α] at h0
      rw [extProdToricToM2, LieAlgebra.SemiDirectSum.inl_eq_mk] at h0
      rw [LieAlgebra.ad_apply, extProdToricM2_lie, ht1] at h0
      dsimp only at h0
      rw [Prod.fst_zero, zero_lie, zero_add, ZeroMemClass.coe_zero, LieDerivation.coe_zero,
        Pi.zero_apply, sub_zero, zero_smul, sub_zero] at h0
      exact h0
    have hc0 : t.right = 0 := by
      have h := congrArg lam htsum0
      simp only [tsum, map_add, map_smul, smul_eq_mul, ht2, hb₀, mul_one, zero_add,
        map_zero] at h
      exact h
    have htr0 : t.left.right = 0 := by
      simpa [tsum, hc0] using htsum0
    exact LieAlgebra.SemiDirectSum.ext
      (LieAlgebra.SemiDirectSum.ext ht1 htr0) hc0
  have hsup_split : (⊥ : LieSubalgebra K M₂).toSubmodule ⊔ T_split.toSubmodule ⊔
      (TauCeti.LieAlgebra.nilradical K M₂).toSubmodule = ⊤ := by
    rw [LieSubalgebra.bot_toSubmodule, bot_sup_eq, nilradical_extProdToricM2 hT₀_ab hT₀_ss lam b₀]
    refine le_antisymm le_top fun ⟨⟨⟨x, y⟩, t'⟩, c'⟩ _ ↦ ?_
    let t_s : T₀ := t' - lam t' • b₀
    let c_s : K := c' + lam t'
    have hdecomp : (⟨⟨(x, y), t'⟩, c'⟩ : M₂) =
        ⟨⟨0, t_s⟩, c_s⟩ + ⟨⟨(x, y), lam t' • b₀⟩, -lam t'⟩ :=
      LieAlgebra.SemiDirectSum.ext
        (LieAlgebra.SemiDirectSum.ext (zero_add (x, y)).symm
          (by change t' = (t' - lam t' • b₀) + lam t' • b₀; abel))
        (by change c' = (c' + lam t') + -lam t'; ring)
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨rfl, ?_⟩)
      (Submodule.mem_sup_right (show (⟨⟨(x, y), lam t' • b₀⟩, -lam t'⟩ : M₂) ∈
        extProdToricM2NilIdeal hT₀_ab lam b₀ by
        change lam t' • b₀ + (-lam t') • b₀ = 0; rw [← add_smul, add_neg_cancel, zero_smul]))
    change lam (t' - lam t' • b₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, hb₀, mul_one, sub_self]
  have hSplit : IsSplitLieAlgebra K M₂ :=
    ⟨inferInstance, ⊥, T_split, isSemisimple_bot_mpe K _, hT_ab, hsup_split,
      fun _ _ s hs ↦ by rw [LieSubalgebra.mem_bot] at hs; subst hs; exact lie_zero _, had_T⟩
  have hnot : ¬ IsSplitLieAlgebra K R₂ :=
    not_isSplitLieAlgebra_extProdToric_outer hT₀_ab hT₀_ss hb₀
  refine ⟨hinj, hSplit, ⟨I, hI_range⟩, hsup_U, fun M' hle hM' ↦ ?_⟩
  let _ : FiniteDimensional K M' := hM'.1
  have hrange_eq : Module.finrank K α.range = Module.finrank K R₂ :=
    (LieEquiv.ofInjective α hinj).toLinearEquiv.finrank_eq.symm
  have hle_dim : Module.finrank K R₂ ≤ Module.finrank K M' := hrange_eq ▸ Submodule.finrank_mono hle
  have hne_dim : Module.finrank K R₂ ≠ Module.finrank K M' := fun heq ↦ by
    have hle_sub : Module.finrank K M'.toSubmodule ≤ Module.finrank K α.range.toSubmodule := by
      change Module.finrank K M' ≤ Module.finrank K α.range; omega
    have heq_sub : α.range = M' :=
      LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle hle_sub)
    exact hnot (isSplitLieAlgebra_of_equiv (LieEquiv.ofInjective α hinj).symm (heq_sub ▸ hM'))
  have hdimM₂ : Module.finrank K M₂ = Module.finrank K R₂ + 1 :=
    finrank_extProdToricM2 hT₀_ab lam b₀
  have hge_M : Module.finrank K (⊤ : Submodule K M₂) ≤ Module.finrank K M'.toSubmodule := by
    rw [finrank_top]; change Module.finrank K M₂ ≤ Module.finrank K M'; omega
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le le_top hge_M)

end Papers.arxiv_2203_10271

end
