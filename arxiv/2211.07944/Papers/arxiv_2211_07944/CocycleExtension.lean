module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.AbelianExtension

import Mathlib.Tactic.Module

/-!
# Canonical Split Cocycle Abelian Extensions of Modified Rota–Baxter Leibniz Algebras

This module constructs the canonical split abelian extension of a modified Rota–Baxter Leibniz
algebra `(𝔤, [·, ·], T)` of weight `lam` by `(V, 0, T_V)` associated to any `2`-cocycle
`(ω, χ) ∈ Z^2_{mRBLA}(𝔤, V)` (companion to Section 6 of Bibhash Mondal and Ripan Saha,
*"Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"*, `arXiv:2211.07944`),
and verifies that its canonical zero section recovers the representation `(V, l_V, r_V, T_V)` and
the cohomology class `[(ω, χ)] ∈ H^2_{mRBLA}(𝔤, V)`.

## Main declarations

- `Papers.arxiv_2211_07944.cocycleExtOp`,
  `Papers.arxiv_2211_07944.isModifiedRotaBaxterOp_cocycleExtOp`: the modified Rota–Baxter
  operator `T̂(a, u) = (T a, T_V u + χ(a))` of weight `lam` on `B.CocycleExt`.
- `Papers.arxiv_2211_07944.cocycleAbelianExtension`: the canonical split abelian extension
  built from a `2`-cocycle `(ω, χ) ∈ Z^2_{mRBLA}(𝔤, V)`.
- `Papers.arxiv_2211_07944.cocycleZeroSection`,
  `Papers.arxiv_2211_07944.cocycleAbelianExtension_inducedBimodule`,
  `Papers.arxiv_2211_07944.cocycleAbelianExtension_sectionCohomologyClass`: verification that
  the canonical zero section induces `B` and the cohomology class `[(ω, χ)]`.

## Source correspondence

- `main.tex`, Section 6 (`\label{sec6}`, lines 476–605):
  canonical split realization of elements of `Z^2_{mRBLA}(𝔤, V)` as abelian extensions.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

universe u v w

section CanonicalCocycleExtension

variable {K : Type u} {𝔤 : Type v} {V : Type w} [CommRing K]
variable [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] [AddCommGroup V] [Module K V]

/-- Pair constructor on `B.CocycleExt ω'`. -/
def cocycleExtMk (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (a : 𝔤) (u : V) : B.CocycleExt ω' := (a, u)

/-- First projection on `B.CocycleExt ω'`. -/
def cocycleExtFst (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (p : B.CocycleExt ω') : 𝔤 := p.1

/-- Second projection on `B.CocycleExt ω'`. -/
def cocycleExtSnd (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (p : B.CocycleExt ω') : V := p.2

/-- Extensionality for `B.CocycleExt ω'`. -/
theorem cocycleExt_ext (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    {p q : B.CocycleExt ω'}
    (h1 : cocycleExtFst B ω' p = cocycleExtFst B ω' q)
    (h2 : cocycleExtSnd B ω' p = cocycleExtSnd B ω' q) : p = q :=
  Prod.ext h1 h2

/-- First projection of `cocycleExtMk`. -/
theorem cocycleExtFst_mk (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (a : 𝔤) (u : V) :
    cocycleExtFst B ω' (cocycleExtMk B ω' a u) = a := rfl

/-- Second projection of `cocycleExtMk`. -/
theorem cocycleExtSnd_mk (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (a : 𝔤) (u : V) :
    cocycleExtSnd B ω' (cocycleExtMk B ω' a u) = u := rfl

private theorem cocycleExt_fst_lie
    (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (p q : B.CocycleExt ω') :
    cocycleExtFst B ω' ⁅p, q⁆ = ⁅cocycleExtFst B ω' p, cocycleExtFst B ω' q⁆ :=
  LeibnizBimodule.abelianExt_fst_lie B ω'.1 p q

private theorem cocycleExt_snd_lie
    (B : LeibnizBimodule K 𝔤 V) (ω' : LinearMap.ker B.d2)
    (p q : B.CocycleExt ω') :
    cocycleExtSnd B ω' ⁅p, q⁆ =
      B.lact (cocycleExtFst B ω' p) (cocycleExtSnd B ω' q) +
        B.ract (cocycleExtSnd B ω' p) (cocycleExtFst B ω' q) +
        ω'.1 (cocycleExtFst B ω' p) (cocycleExtFst B ω' q) :=
  LeibnizBimodule.abelianExt_snd_lie B ω'.1 p q

/-- Any `2`-cocycle `(ω, χ) ∈ MRBCocycle lam T B TV 2` yields a Loday–Pirashvili `2`-cocycle
`LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω ∈ LinearMap.ker B.d2`. -/
theorem cochainTwoEquiv_mem_ker_d2
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    {B : LeibnizBimodule K 𝔤 V} {TV : V →ₗ[K] V} [IsMRBLeibnizBimodule lam T B TV]
    {ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V}
    {χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V}
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω ∈ LinearMap.ker B.d2 := by
  have hω : B.coboundary 2 ω = 0 := ((mem_mrbCocycle_two_iff lam T B TV ω χ).mp hcoc).1
  rw [LinearMap.mem_ker, ← LeibnizBimodule.cochainThreeEquiv_coboundary_two, hω, map_zero]

/-- Linear operator `THat (a, u) = (T a, TV u + χ ![ofInduced lam T a])` on
`B.CocycleExt ω'`. -/
def cocycleExtOp
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V)
    (ω' : LinearMap.ker B.d2)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V) :
    B.CocycleExt ω' →ₗ[K] B.CocycleExt ω' where
  toFun p := cocycleExtMk B ω' (T (cocycleExtFst B ω' p))
    (TV (cocycleExtSnd B ω' p) +
      χ ![InducedMRBLeibniz.ofInduced lam T (cocycleExtFst B ω' p)])
  map_add' p q := cocycleExt_ext B ω'
    (map_add T (cocycleExtFst B ω' p) (cocycleExtFst B ω' q)) <| by
    let a := cocycleExtFst B ω' p
    let b := cocycleExtFst B ω' q
    have hupd : (![InducedMRBLeibniz.ofInduced lam T (a + b)] :
        Fin 1 → InducedMRBLeibniz lam T) =
        Function.update ![InducedMRBLeibniz.ofInduced lam T a] 0
          (InducedMRBLeibniz.ofInduced lam T a + InducedMRBLeibniz.ofInduced lam T b) :=
      funext fun i ↦ by fin_cases i; rfl
    have hself : Function.update ![InducedMRBLeibniz.ofInduced lam T a] 0
        (InducedMRBLeibniz.ofInduced lam T a) =
        ![InducedMRBLeibniz.ofInduced lam T a] :=
      funext fun i ↦ by fin_cases i; rfl
    have hupd_b : Function.update ![InducedMRBLeibniz.ofInduced lam T a] 0
        (InducedMRBLeibniz.ofInduced lam T b) =
        ![InducedMRBLeibniz.ofInduced lam T b] :=
      funext fun i ↦ by fin_cases i; rfl
    have hadd := χ.map_update_add ![InducedMRBLeibniz.ofInduced lam T a] 0
      (InducedMRBLeibniz.ofInduced lam T a) (InducedMRBLeibniz.ofInduced lam T b)
    rw [hself, hupd_b] at hadd
    change TV (cocycleExtSnd B ω' p + cocycleExtSnd B ω' q) +
        χ ![InducedMRBLeibniz.ofInduced lam T (a + b)] =
      (TV (cocycleExtSnd B ω' p) + χ ![InducedMRBLeibniz.ofInduced lam T a]) +
        (TV (cocycleExtSnd B ω' q) + χ ![InducedMRBLeibniz.ofInduced lam T b])
    rw [hupd, hadd, map_add]
    abel
  map_smul' r p := cocycleExt_ext B ω'
    (map_smul T r (cocycleExtFst B ω' p)) <| by
    let a := cocycleExtFst B ω' p
    have hupd : (![InducedMRBLeibniz.ofInduced lam T (r • a)] :
        Fin 1 → InducedMRBLeibniz lam T) =
        Function.update ![InducedMRBLeibniz.ofInduced lam T a] 0
          (r • InducedMRBLeibniz.ofInduced lam T a) :=
      funext fun i ↦ by fin_cases i; rfl
    have hself : Function.update ![InducedMRBLeibniz.ofInduced lam T a] 0
        (InducedMRBLeibniz.ofInduced lam T a) =
        ![InducedMRBLeibniz.ofInduced lam T a] :=
      funext fun i ↦ by fin_cases i; rfl
    have hsmul := χ.map_update_smul ![InducedMRBLeibniz.ofInduced lam T a] 0 r
      (InducedMRBLeibniz.ofInduced lam T a)
    rw [hself] at hsmul
    change TV (r • cocycleExtSnd B ω' p) +
        χ ![InducedMRBLeibniz.ofInduced lam T (r • a)] =
      r • (TV (cocycleExtSnd B ω' p) + χ ![InducedMRBLeibniz.ofInduced lam T a])
    rw [hupd, hsmul, RingHom.id_apply, map_smul, smul_add]

/-- First coordinate of `cocycleExtOp`. -/
@[simp] theorem cocycleExtOp_fst
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V)
    (ω' : LinearMap.ker B.d2)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (p : B.CocycleExt ω') :
    cocycleExtFst B ω' (cocycleExtOp B TV ω' χ p) = T (cocycleExtFst B ω' p) := rfl

/-- Second coordinate of `cocycleExtOp`. -/
@[simp] theorem cocycleExtOp_snd
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V)
    (ω' : LinearMap.ker B.d2)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (p : B.CocycleExt ω') :
    cocycleExtSnd B ω' (cocycleExtOp B TV ω' χ p) =
      TV (cocycleExtSnd B ω' p) +
        χ ![InducedMRBLeibniz.ofInduced lam T (cocycleExtFst B ω' p)] := rfl

/-- When `(ω, χ)` is a `2`-cocycle in `Z^2_{mRBLA}(𝔤, V)`, `cocycleExtOp` is a modified
Rota–Baxter operator of weight `lam` on `B.CocycleExt`. -/
theorem isModifiedRotaBaxterOp_cocycleExtOp
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [hT : IsModifiedRotaBaxterOp lam T]
    {B : LeibnizBimodule K 𝔤 V} {TV : V →ₗ[K] V} [hTV : IsMRBLeibnizBimodule lam T B TV]
    {ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V}
    {χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V}
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    IsModifiedRotaBaxterOp lam
      (cocycleExtOp B TV
        ⟨LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω, cochainTwoEquiv_mem_ker_d2 hcoc⟩ χ) where
  map_lie_mrb p q := by
    let ω' : LinearMap.ker B.d2 :=
      ⟨LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω, cochainTwoEquiv_mem_ker_d2 hcoc⟩
    let a : 𝔤 := cocycleExtFst B ω' p
    let u : V := cocycleExtSnd B ω' p
    let b : 𝔤 := cocycleExtFst B ω' q
    let v : V := cocycleExtSnd B ω' q
    apply cocycleExt_ext B ω'
    · exact hT.map_lie_mrb a b
    · have h2 : -(inducedLeibnizBimodule lam T B TV).coboundary 1 χ -
          mrbChainMap lam T TV 2 ω = 0 :=
        ((mem_mrbCocycle_two_iff lam T B TV ω χ).mp hcoc).2
      have h2xy : (inducedLeibnizBimodule lam T B TV).coboundary 1 χ
          ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] +
          mrbChainMap lam T TV 2 ω
          ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] = 0 := by
        have h := congrArg (fun f ↦
          f ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b]) h2
        simp only [sub_apply, neg_apply, zero_apply] at h
        exact neg_eq_zero.mp (by rw [← h]; abel)
      have h1 : (inducedLeibnizBimodule lam T B TV).coboundary 1 χ
          ![InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b] =
          (inducedLeibnizBimodule lam T B TV).d1
            (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) V χ)
            (InducedMRBLeibniz.ofInduced lam T a) (InducedMRBLeibniz.ofInduced lam T b) := by
        rw [← LeibnizBimodule.cochainTwoEquiv_apply,
          LeibnizBimodule.cochainTwoEquiv_coboundary_one]
      have hfab : (⁅InducedMRBLeibniz.ofInduced lam T a, InducedMRBLeibniz.ofInduced lam T b⁆ :
          InducedMRBLeibniz lam T) =
          InducedMRBLeibniz.ofInduced lam T (⁅a, T b⁆ + ⁅T a, b⁆) := rfl
      rw [h1, LeibnizBimodule.d1_apply, LeibnizBimodule.cochainOneEquiv_apply,
        LeibnizBimodule.cochainOneEquiv_apply, LeibnizBimodule.cochainOneEquiv_apply,
        hfab, inducedLeibnizBimodule_lact_apply, inducedLeibnizBimodule_ract_apply,
        mrbChainMap_two] at h2xy
      simp only [Equiv.symm_apply_apply] at h2xy
      have hsnd_add : ∀ x y : B.CocycleExt ω',
          cocycleExtSnd B ω' (x + y) = cocycleExtSnd B ω' x + cocycleExtSnd B ω' y :=
        fun _ _ ↦ rfl
      have hsnd_smul : ∀ (r : K) (x : B.CocycleExt ω'),
          cocycleExtSnd B ω' (r • x) = r • cocycleExtSnd B ω' x :=
        fun _ _ ↦ rfl
      change cocycleExtSnd B ω' ⁅cocycleExtOp B TV ω' χ p, cocycleExtOp B TV ω' χ q⁆ =
        cocycleExtSnd B ω'
          (cocycleExtOp B TV ω' χ
              (⁅p, cocycleExtOp B TV ω' χ q⁆ + ⁅cocycleExtOp B TV ω' χ p, q⁆) +
            lam • ⁅p, q⁆)
      simp only [hsnd_add, hsnd_smul, cocycleExt_snd_lie, cocycleExtOp_fst, cocycleExtOp_snd,
        cocycleExt_fst_lie, map_add, LinearMap.add_apply, smul_add]
      have hω' : ∀ x y : 𝔤, ω'.1 x y = ω ![x, y] :=
        fun x y ↦ LeibnizBimodule.cochainTwoEquiv_apply ω x y
      simp only [hω']
      have hlact := hTV.lact_op a v
      have hract := hTV.ract_op b u
      dsimp only [a, u, b, v] at hlact hract h2xy
      have hχ_add : ∀ x y : InducedMRBLeibniz lam T, χ ![x + y] = χ ![x] + χ ![y] := by
        intro x y
        have h := χ.map_update_add ![x] 0 x y
        have h0 :
            Function.update (![x] : Fin 1 → InducedMRBLeibniz lam T) 0 (x + y) = ![x + y] := by
          ext i; fin_cases i; rfl
        have h1 : Function.update (![x] : Fin 1 → InducedMRBLeibniz lam T) 0 x = ![x] := by
          ext i; fin_cases i; rfl
        have h2 : Function.update (![x] : Fin 1 → InducedMRBLeibniz lam T) 0 y = ![y] := by
          ext i; fin_cases i; rfl
        rw [h0, h1, h2] at h
        exact h
      have hof_add : ∀ u v : 𝔤,
          InducedMRBLeibniz.ofInduced lam T (u + v) =
            InducedMRBLeibniz.ofInduced lam T u + InducedMRBLeibniz.ofInduced lam T v :=
        fun _ _ ↦ rfl
      rw [hlact, hract, ← sub_eq_zero, ← h2xy, hof_add, hχ_add]
      simp only [map_add]
      abel

/-- Canonical split abelian extension of `(𝔤, [·, ·], T)` by `(V, 0, TV)` built from any
`2`-cocycle `(ω, χ) ∈ Z^2_{mRBLA}(𝔤, V)`. -/
def cocycleAbelianExtension
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    AbelianMRBExtension
      (B.CocycleExt
        ⟨LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω, cochainTwoEquiv_mem_ker_d2 hcoc⟩)
      lam T TV
      (cocycleExtOp B TV
        ⟨LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω, cochainTwoEquiv_mem_ker_d2 hcoc⟩ χ) where
  inj :=
    { toFun := fun u ↦ cocycleExtMk B _ 0 u
      map_add' := fun u v ↦ by
        apply cocycleExt_ext B _
        · exact (add_zero 0).symm
        · rfl
      map_smul' := fun r u ↦ by
        apply cocycleExt_ext B _
        · exact (smul_zero r).symm
        · rfl }
  proj :=
    { toFun := cocycleExtFst B _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  inj_injective _ _ h := congrArg (cocycleExtSnd B _) h
  proj_surjective a := ⟨cocycleExtMk B _ a 0, rfl⟩
  exact := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩; rfl
    · intro hp; exact ⟨cocycleExtSnd B _ p, cocycleExt_ext B _ hp.symm rfl⟩
  inj_lie u v := by
    apply cocycleExt_ext B _
    · change cocycleExtFst B _ ⁅cocycleExtMk B _ 0 u, cocycleExtMk B _ 0 v⁆ =
        cocycleExtFst B _ (cocycleExtMk B _ 0 0)
      rw [cocycleExt_fst_lie, cocycleExtFst_mk, cocycleExtFst_mk, cocycleExtFst_mk]
      exact LeftLeibnizRing.lie_zero (0 : 𝔤)
    · change cocycleExtSnd B _ ⁅cocycleExtMk B _ 0 u, cocycleExtMk B _ 0 v⁆ =
        cocycleExtSnd B _ (cocycleExtMk B _ 0 0)
      rw [cocycleExt_snd_lie, cocycleExtFst_mk, cocycleExtSnd_mk, cocycleExtFst_mk,
        cocycleExtSnd_mk, cocycleExtSnd_mk, LeibnizBimodule.cochainTwoEquiv_apply]
      simp only [map_zero, LinearMap.zero_apply, zero_add]
      exact ω.map_coord_zero (m := ![(0 : 𝔤), (0 : 𝔤)]) 0 rfl
  inj_op u := by
    apply cocycleExt_ext B _
    · change cocycleExtFst B _ (cocycleExtOp B TV _ χ (cocycleExtMk B _ 0 u)) =
        cocycleExtFst B _ (cocycleExtMk B _ 0 (TV u))
      rw [cocycleExtOp_fst, cocycleExtFst_mk, cocycleExtFst_mk]
      exact map_zero T
    · change cocycleExtSnd B _ (cocycleExtOp B TV _ χ (cocycleExtMk B _ 0 u)) =
        cocycleExtSnd B _ (cocycleExtMk B _ 0 (TV u))
      have h0 : (![InducedMRBLeibniz.ofInduced lam T 0] : Fin 1 → InducedMRBLeibniz lam T) = 0 :=
        funext fun i ↦ by fin_cases i; rfl
      rw [cocycleExtOp_snd, cocycleExtFst_mk, cocycleExtSnd_mk, cocycleExtSnd_mk, h0,
        χ.map_zero, add_zero]
  proj_lie _ _ := rfl
  proj_op _ := rfl

/-- Evaluation of `(cocycleAbelianExtension ...).inj`. -/
@[simp] theorem cocycleAbelianExtension_inj_apply
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) (u : V) :
    (cocycleAbelianExtension B TV ω χ hcoc).inj u = cocycleExtMk B _ 0 u := rfl

/-- Evaluation of `(cocycleAbelianExtension ...).proj`. -/
@[simp] theorem cocycleAbelianExtension_proj_apply
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2)
    (p : B.CocycleExt
      ⟨LeibnizBimodule.cochainTwoEquiv K 𝔤 V ω, cochainTwoEquiv_mem_ker_d2 hcoc⟩) :
    (cocycleAbelianExtension B TV ω χ hcoc).proj p = cocycleExtFst B _ p := rfl

/-- Canonical zero section `a ↦ (a, 0)` of `cocycleAbelianExtension`. -/
def cocycleZeroSection
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    AbelianMRBSection (cocycleAbelianExtension B TV ω χ hcoc) where
  toLinearMap :=
    { toFun := fun a ↦ cocycleExtMk B _ a 0
      map_add' := fun _ _ ↦ cocycleExt_ext B _ rfl (add_zero 0).symm
      map_smul' := fun _ _ ↦ cocycleExt_ext B _ rfl (smul_zero _).symm }
  right_inv _ := rfl

/-- Evaluation of `cocycleZeroSection`. -/
@[simp] theorem cocycleZeroSection_apply
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) (a : 𝔤) :
    cocycleZeroSection B TV ω χ hcoc a = cocycleExtMk B _ a 0 := rfl

/-- The canonical zero section of `cocycleAbelianExtension` recovers the original Leibniz
bimodule `B`. -/
theorem cocycleAbelianExtension_inducedBimodule
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    (cocycleAbelianExtension B TV ω χ hcoc).inducedBimodule
      (cocycleZeroSection B TV ω χ hcoc) = B := by
  ext a u
  · apply (cocycleAbelianExtension B TV ω χ hcoc).inj_injective
    simp only [AbelianMRBExtension.inducedBimodule_lact, AbelianMRBExtension.inj_inducedLact,
      cocycleZeroSection_apply, cocycleAbelianExtension_inj_apply]
    apply cocycleExt_ext B _
    · rw [cocycleExt_fst_lie, cocycleExtFst_mk, cocycleExtFst_mk, cocycleExtFst_mk]
      exact LeftLeibnizRing.lie_zero a
    · rw [cocycleExt_snd_lie, cocycleExtFst_mk, cocycleExtSnd_mk, cocycleExtFst_mk,
        cocycleExtSnd_mk, cocycleExtSnd_mk, LeibnizBimodule.cochainTwoEquiv_apply]
      simp only [map_zero, add_zero]
      rw [ω.map_coord_zero 1 rfl, add_zero]
  · apply (cocycleAbelianExtension B TV ω χ hcoc).inj_injective
    simp only [AbelianMRBExtension.inducedBimodule_ract, AbelianMRBExtension.inj_inducedRact,
      cocycleZeroSection_apply, cocycleAbelianExtension_inj_apply]
    apply cocycleExt_ext B _
    · rw [cocycleExt_fst_lie, cocycleExtFst_mk, cocycleExtFst_mk, cocycleExtFst_mk]
      exact LeftLeibnizRing.zero_lie u
    · rw [cocycleExt_snd_lie, cocycleExtFst_mk, cocycleExtSnd_mk, cocycleExtFst_mk,
        cocycleExtSnd_mk, cocycleExtSnd_mk, LeibnizBimodule.cochainTwoEquiv_apply]
      simp only [map_zero, zero_add]
      rw [ω.map_coord_zero 0 rfl, add_zero]

/-- The canonical zero section of `cocycleAbelianExtension` recovers the `2`-cochain `ω`. -/
theorem cocycleAbelianExtension_sectionCocycleTwo
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    (cocycleAbelianExtension B TV ω χ hcoc).sectionCocycleTwo
      (cocycleZeroSection B TV ω χ hcoc) = ω := by
  ext x
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b
  apply (cocycleAbelianExtension B TV ω χ hcoc).inj_injective
  simp only [AbelianMRBExtension.inj_sectionCocycleTwo, cocycleZeroSection_apply,
    cocycleAbelianExtension_inj_apply]
  apply cocycleExt_ext B _
  · change cocycleExtFst B _ ⁅cocycleExtMk B _ a 0, cocycleExtMk B _ b 0⁆ - ⁅a, b⁆ = 0
    rw [cocycleExt_fst_lie, cocycleExtFst_mk, cocycleExtFst_mk, sub_self]
  · change cocycleExtSnd B _ ⁅cocycleExtMk B _ a 0, cocycleExtMk B _ b 0⁆ - 0 = ω ![a, b]
    rw [cocycleExt_snd_lie, cocycleExtFst_mk, cocycleExtSnd_mk, cocycleExtFst_mk, cocycleExtSnd_mk]
    simp

/-- The canonical zero section of `cocycleAbelianExtension` recovers the `1`-cochain `χ`. -/
theorem cocycleAbelianExtension_sectionCocycleOne
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    (cocycleAbelianExtension B TV ω χ hcoc).sectionCocycleOne
      (cocycleZeroSection B TV ω χ hcoc) = χ := by
  ext y
  have hy : y = ![y 0] := funext fun i ↦ by fin_cases i; rfl
  set a : 𝔤 := (InducedMRBLeibniz.ofInduced lam T).symm (y 0)
  have hy0 : y 0 = InducedMRBLeibniz.ofInduced lam T a := rfl
  rw [hy, hy0]
  apply (cocycleAbelianExtension B TV ω χ hcoc).inj_injective
  simp only [AbelianMRBExtension.inj_sectionCocycleOne, cocycleZeroSection_apply,
    cocycleAbelianExtension_inj_apply]
  apply cocycleExt_ext B _
  · change T a - T a = 0
    exact sub_self (T a)
  · change (TV 0 + χ ![InducedMRBLeibniz.ofInduced lam T a]) - 0 =
      χ ![InducedMRBLeibniz.ofInduced lam T a]
    rw [map_zero, zero_add, sub_zero]

/-- The cohomology class of the canonical zero section of `cocycleAbelianExtension` recovers
`[(ω, χ)] ∈ H^2_{mRBLA}(𝔤, V)`. -/
theorem cocycleAbelianExtension_sectionCohomologyClass
    {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    (B : LeibnizBimodule K 𝔤 V) (TV : V →ₗ[K] V) [IsMRBLeibnizBimodule lam T B TV]
    (ω : MultilinearMap (RingHom.id K) (fun _ : Fin 2 ↦ 𝔤) V)
    (χ : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ InducedMRBLeibniz lam T) V)
    (hcoc : (ω, χ) ∈ MRBCocycle lam T B TV 2) :
    let _ := isModifiedRotaBaxterOp_cocycleExtOp hcoc
    (cocycleAbelianExtension B TV ω χ hcoc).sectionCohomologyClass
      (cocycleZeroSection B TV ω χ hcoc) =
      castMRBCohomology (cocycleAbelianExtension_inducedBimodule B TV ω χ hcoc)
        (Submodule.Quotient.mk ⟨(ω, χ), hcoc⟩ : MRBCohomology lam T B TV 2) := by
  let _ := isModifiedRotaBaxterOp_cocycleExtOp hcoc
  have hψ := cocycleAbelianExtension_sectionCocycleTwo B TV ω χ hcoc
  have hχ := cocycleAbelianExtension_sectionCocycleOne B TV ω χ hcoc
  refine castMRBCohomology_mk_eq (cocycleAbelianExtension_inducedBimodule B TV ω χ hcoc) _ _ ?_
  change ((cocycleAbelianExtension B TV ω χ hcoc).sectionCocycleTwo
      (cocycleZeroSection B TV ω χ hcoc),
    (cocycleAbelianExtension B TV ω χ hcoc).sectionCocycleOne
      (cocycleZeroSection B TV ω χ hcoc)) - (ω, χ) ∈
    MRBCoboundary lam T ((cocycleAbelianExtension B TV ω χ hcoc).inducedBimodule
      (cocycleZeroSection B TV ω χ hcoc)) TV 2
  rw [hψ, hχ, sub_self]
  exact Submodule.zero_mem _

end CanonicalCocycleExtension

end Papers.arxiv_2211_07944
