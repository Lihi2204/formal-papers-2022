module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09350.Defs

import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic

/-!
# Converse Commutativity and Square Root Bounds for `arxiv-2210.09350`

This module formalizes Section 3.1 (converse commutativity remark and Proposition 3.5
`(i)–(viii)`) of Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo MV-algebras with
square roots"* (`arXiv:2210.09350v1`), under standard Lean axioms.

## Main declarations

- `pMul_comm_of_squareRoot_pMul_comm`, `pMul_squareRoot_comm_of_pMul_comm`,
  `squareRoot_pMul_comm_iff`: equivalence between `r(x) ⊙ r(y) = r(y) ⊙ r(x)` and
  `x ⊙ y = y ⊙ x` when `r(0) ≤ r(x) ⊙ r(y)` and `r(0) ≤ r(y) ⊙ r(x)`. The converse is proved
  unconditionally via Dvurečenskij's universal unital $\ell$-group representation
  (`universalUnitIntervalEquiv`) and the Boolean/strict decomposition (`booleanSquareRootPart`),
  without invoking the refuted general multiplicativity claim.
- `isBooleanElement_iff_apply_eq_sup`, `prop_rmk_cor_i`, `prop_rmk_cor_ii`: bounds and Boolean
  characterization in `(i)` and `(ii)`.
- `dyadicUnitInterval`, `dyadicUnitIntervalRoot`, `isStrictSquareRoot_dyadicUnitIntervalRoot`,
  `rmk_cor_iii_dyadic_counterexample`, `rmk_cor_iii_pPow_six_witness`, `not_rmk_cor_iii_literal`,
  `prop_rmk_cor_iii`: counterexample on the dyadic MV-subalgebra of $\Gamma(\mathbb{Q}, 1)$ at
  $x = 1/2$ and $n = 3$ refuting the literal exponent $2n$ in `(iii)`, together with the sharp
  repair with exponent $2^n$.
- `prop_rmk_cor_iv`, `prop_rmk_cor_v`, `prop_rmk_cor_vi`, `prop_rmk_cor_vii`,
  `prop_rmk_cor_viii_eq`, `prop_rmk_cor_viii`: implication bounds, additive decompositions,
  centrality identities, extremal formulas for `r 0` and `pNegL (r 0)`, and the direct equality
  proof of `(viii)` via `booleanSquareRootPart`.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra

public section

section ConverseCommutativity

/-- Forward commutativity implication for any weak square root: if `r x` and `r y` commute under
`pMul`, then `x` and `y` commute under `pMul`. -/
theorem pMul_comm_of_squareRoot_pMul_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) {x y : M} (h : pMul (r x) (r y) = pMul (r y) (r x)) :
    pMul x y = pMul y x := by
  calc
    pMul x y = pMul (pMul (r x) (r x)) (pMul (r y) (r y)) := by rw [hr.pMul_self, hr.pMul_self]
    _ = pMul (r x) (pMul (pMul (r x) (r y)) (r y)) := by
      rw [pMul_assoc (r x), ← pMul_assoc (r x) (r y)]
    _ = pMul (r x) (pMul (pMul (r y) (r x)) (r y)) := by rw [h]
    _ = pMul (pMul (r x) (r y)) (pMul (r x) (r y)) := by
      rw [pMul_assoc (r y), ← pMul_assoc (r x) (r y)]
    _ = pMul (pMul (r y) (r x)) (pMul (r y) (r x)) := by rw [h]
    _ = pMul (r y) (pMul (pMul (r x) (r y)) (r x)) := by
      rw [pMul_assoc (r y), ← pMul_assoc (r x) (r y)]
    _ = pMul (r y) (pMul (pMul (r y) (r x)) (r x)) := by rw [h]
    _ = pMul (pMul (r y) (r y)) (pMul (r x) (r x)) := by rw [pMul_assoc (r y), ← pMul_assoc]
    _ = pMul y x := by rw [hr.pMul_self, hr.pMul_self]

private lemma pMul_shifted_self_eq {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] {c : G} (hc_add : c + c = u)
    (hneg_c_comm : ∀ g : G, g + -c = -c + g) {a b : G} (ha0 : 0 ≤ a) (hac : a ≤ c)
    (hb0 : 0 ≤ b) (hbc : b ≤ c) (hc0 : 0 ≤ c) :
    let x : UnitIntervalPseudoMV G u :=
      ⟨a + c, add_nonneg ha0 hc0, (add_le_add hac le_rfl).trans_eq hc_add⟩
    let y : UnitIntervalPseudoMV G u :=
      ⟨b + c, add_nonneg hb0 hc0, (add_le_add hbc le_rfl).trans_eq hc_add⟩
    (pMul x y).val = a + b := by
  intro x y
  rw [UnitIntervalPseudoMV.val_pMul]
  have hval : x.val - u + y.val = a + b := by
    change (a + c) - u + (b + c) = a + b
    rw [← hc_add, sub_eq_add_neg, neg_add_rev]
    calc
      a + c + (-c + -c) + (b + c) = a + (-c + b) + c := by
        simp only [add_assoc, add_neg_cancel_left]
      _ = a + (b + -c) + c := by rw [← hneg_c_comm b]
      _ = a + b := by simp only [add_assoc, neg_add_cancel, add_zero]
  rw [hval, sup_eq_left.mpr (add_nonneg ha0 hb0)]

private lemma conj_comm_of_isStrictSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    {s : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hs : IsStrictSquareRoot s)
    {c : G} (hc_add : c + c = u) (hc_comm : ∀ g : G, g + c = c + g)
    (hneg_c_comm : ∀ g : G, g + -c = -c + g) (hc0 : 0 ≤ c)
    {z : UnitIntervalPseudoMV G u} {γ d : G} (hγ0 : 0 ≤ γ) (hγc : γ ≤ c)
    (hγz : γ + γ = z.val) (hγs : (s z).val = γ + c) (hcomm : (γ + γ) + d = d + (γ + γ)) :
    γ + d = d + γ := by
  let γ₁ : G := -d + γ + d
  have hγ₁0 : 0 ≤ γ₁ := by
    simpa only [add_zero, neg_add_cancel] using
      add_le_add (add_le_add (le_refl (-d)) hγ0) (le_refl d)
  have hγ₁c : γ₁ ≤ c := (add_le_add (add_le_add (le_refl (-d)) hγc) (le_refl d)).trans_eq (by
    rw [add_assoc, ← hc_comm d, neg_add_cancel_left])
  let a₁ : UnitIntervalPseudoMV G u :=
    ⟨γ₁ + c, add_nonneg hγ₁0 hc0, (add_le_add hγ₁c le_rfl).trans_eq hc_add⟩
  have ha₁_sq : pMul a₁ a₁ = z := UnitIntervalPseudoMV.ext <| by
    rw [pMul_shifted_self_eq hc_add hneg_c_comm hγ₁0 hγ₁c hγ₁0 hγ₁c hc0]
    calc
      γ₁ + γ₁ = -d + ((γ + γ) + d) := by simp only [γ₁, add_assoc, add_neg_cancel_left]
      _ = -d + (d + (γ + γ)) := by rw [hcomm]
      _ = z.val := by rw [← add_assoc, neg_add_cancel, zero_add, hγz]
  have hle₁ : γ₁ ≤ γ := by
    have h := (UnitIntervalPseudoMV.le_def).mp (hs.isWeakSquareRoot.le_of_pMul_self_le ha₁_sq.le)
    rw [hγs] at h
    exact (add_le_add_iff_right c).mp h
  let γ₂ : G := d + γ + -d
  have hγ₂0 : 0 ≤ γ₂ := by
    simpa only [add_zero, add_neg_cancel] using
      add_le_add (add_le_add (le_refl d) hγ0) (le_refl (-d))
  have hγ₂c : γ₂ ≤ c := (add_le_add (add_le_add (le_refl d) hγc) (le_refl (-d))).trans_eq (by
    rw [hc_comm d, add_assoc, add_neg_cancel, add_zero])
  let a₂ : UnitIntervalPseudoMV G u :=
    ⟨γ₂ + c, add_nonneg hγ₂0 hc0, (add_le_add hγ₂c le_rfl).trans_eq hc_add⟩
  have ha₂_sq : pMul a₂ a₂ = z := UnitIntervalPseudoMV.ext <| by
    rw [pMul_shifted_self_eq hc_add hneg_c_comm hγ₂0 hγ₂c hγ₂0 hγ₂c hc0]
    calc
      γ₂ + γ₂ = d + (γ + γ) + -d := by simp only [γ₂, add_assoc, neg_add_cancel_left]
      _ = ((γ + γ) + d) + -d := by rw [← hcomm]
      _ = z.val := by rw [add_assoc, add_neg_cancel, add_zero, hγz]
  have hle₂ : γ₂ ≤ γ := by
    have h := (UnitIntervalPseudoMV.le_def).mp (hs.isWeakSquareRoot.le_of_pMul_self_le ha₂_sq.le)
    rw [hγs] at h
    exact (add_le_add_iff_right c).mp h
  have hge₁ : γ ≤ γ₁ := by
    have h := add_le_add (add_le_add (le_refl (-d)) hle₂) (le_refl d)
    have hlhs : -d + γ₂ + d = γ := by
      simp only [γ₂, add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left]
    exact hlhs.symm.trans_le h
  have heq : -d + γ + d = γ := le_antisymm hle₁ hge₁
  calc
    γ + d = d + (-d + γ + d) := by simp only [← add_assoc, add_neg_cancel, zero_add]
    _ = d + γ := by rw [heq]

private lemma pMul_squareRoot_comm_of_isStrictSquareRoot_unitInterval {G : Type*} [AddGroup G]
    [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u)
    {s : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hs : IsStrictSquareRoot s)
    {x y : UnitIntervalPseudoMV G u} (hxy_comm : pMul x y = pMul y x)
    (hsxy : s 0 ≤ pMul (s x) (s y)) (hsyx : s 0 ≤ pMul (s y) (s x)) :
    pMul (s x) (s y) = pMul (s y) (s x) := by
  let c : G := (s 0).val
  have hc0 : 0 ≤ c := (s 0).val_nonneg
  have hc_add : c + c = u := by
    rw [← two_nsmul]
    exact UnitIntervalPseudoMV.two_nsmul_val_apply_zero_of_isStrictSquareRoot hs
  have hc_center : c ∈ AddSubgroup.center G :=
    UnitIntervalPseudoMV.val_apply_zero_mem_center_of_isStrongOrderUnit hu hs.isSquareRoot
  have hc_comm : ∀ g : G, g + c = c + g := AddSubgroup.mem_center_iff.mp hc_center
  have hneg_c_comm : ∀ g : G, g + -c = -c + g :=
    AddSubgroup.mem_center_iff.mp (neg_mem hc_center)
  have hu_center : u ∈ AddSubgroup.center G :=
    UnitIntervalPseudoMV.unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot hu hs
  have hneg_u_comm : ∀ g : G, g + -u = -u + g :=
    AddSubgroup.mem_center_iff.mp (neg_mem hu_center)
  let α : G := (s x).val - c
  let β : G := (s y).val - c
  have hα0 : 0 ≤ α := sub_nonneg.mpr ((UnitIntervalPseudoMV.le_def).mp
    (hs.isWeakSquareRoot.apply_zero_le x))
  have hβ0 : 0 ≤ β := sub_nonneg.mpr ((UnitIntervalPseudoMV.le_def).mp
    (hs.isWeakSquareRoot.apply_zero_le y))
  have hαc : α ≤ c := (sub_le_sub_right (s x).val_le_unit c).trans_eq
    (by rw [← hc_add, add_sub_cancel_right])
  have hβc : β ≤ c := (sub_le_sub_right (s y).val_le_unit c).trans_eq
    (by rw [← hc_add, add_sub_cancel_right])
  have hsx_val : (s x).val = α + c := (sub_add_cancel (s x).val c).symm
  have hsy_val : (s y).val = β + c := (sub_add_cancel (s y).val c).symm
  have hsq_val {w : UnitIntervalPseudoMV G u} {γ : G} (hw : (s w).val = γ + c) :
      γ + γ = w.val := by
    have h2 := UnitIntervalPseudoMV.two_nsmul_val_apply_of_isStrictSquareRoot hs w
    have h3 : 2 • (s w).val = (γ + γ) + u := by
      calc
        2 • (s w).val = (γ + c) + (γ + c) := by rw [two_nsmul, hw]
        _ = γ + (c + γ) + c := by simp only [add_assoc]
        _ = γ + (γ + c) + c := by rw [hc_comm γ]
        _ = (γ + γ) + u := by simp only [add_assoc, hc_add]
    exact add_right_cancel (h3.symm.trans h2)
  have hx_val : α + α = x.val := hsq_val hsx_val
  have hy_val : β + β = y.val := hsq_val hsy_val
  have hsx_eq : s x = ⟨α + c, add_nonneg hα0 hc0, (add_le_add hαc le_rfl).trans_eq hc_add⟩ :=
    UnitIntervalPseudoMV.ext hsx_val
  have hsy_eq : s y = ⟨β + c, add_nonneg hβ0 hc0, (add_le_add hβc le_rfl).trans_eq hc_add⟩ :=
    UnitIntervalPseudoMV.ext hsy_val
  have hsxy_val : (pMul (s x) (s y)).val = α + β := by
    rw [hsx_eq, hsy_eq]
    exact pMul_shifted_self_eq hc_add hneg_c_comm hα0 hαc hβ0 hβc hc0
  have hsyx_val : (pMul (s y) (s x)).val = β + α := by
    rw [hsy_eq, hsx_eq]
    exact pMul_shifted_self_eq hc_add hneg_c_comm hβ0 hβc hα0 hαc hc0
  have hc_le_αβ : c ≤ α + β := by
    have h := (UnitIntervalPseudoMV.le_def).mp hsxy
    rwa [hsxy_val] at h
  have hc_le_βα : c ≤ β + α := by
    have h := (UnitIntervalPseudoMV.le_def).mp hsyx
    rwa [hsyx_val] at h
  have huxy : u ≤ x.val + y.val := calc
    u = c + c := hc_add.symm
    _ ≤ c + (α + β) := add_le_add le_rfl hc_le_αβ
    _ = (α + c) + β := by rw [← add_assoc, hc_comm α]
    _ ≤ (α + (α + β)) + β := add_le_add (add_le_add le_rfl hc_le_αβ) le_rfl
    _ = (α + α) + (β + β) := by simp only [add_assoc]
    _ = x.val + y.val := by rw [hx_val, hy_val]
  have huyx : u ≤ y.val + x.val := calc
    u = c + c := hc_add.symm
    _ ≤ c + (β + α) := add_le_add le_rfl hc_le_βα
    _ = (β + c) + α := by rw [← add_assoc, hc_comm β]
    _ ≤ (β + (β + α)) + α := add_le_add (add_le_add le_rfl hc_le_βα) le_rfl
    _ = (β + β) + (α + α) := by simp only [add_assoc]
    _ = y.val + x.val := by rw [hx_val, hy_val]
  have hxy_val : (pMul x y).val = -u + ((α + α) + (β + β)) := by
    rw [UnitIntervalPseudoMV.val_pMul, sub_eq_add_neg, hneg_u_comm x.val, add_assoc,
      sup_eq_left.mpr ((neg_add_cancel u).symm.trans_le (add_le_add le_rfl huxy)),
      hx_val, hy_val]
  have hyx_val : (pMul y x).val = -u + ((β + β) + (α + α)) := by
    rw [UnitIntervalPseudoMV.val_pMul, sub_eq_add_neg, hneg_u_comm y.val, add_assoc,
      sup_eq_left.mpr ((neg_add_cancel u).symm.trans_le (add_le_add le_rfl huyx)),
      hx_val, hy_val]
  have hcomm_2 : (α + α) + (β + β) = (β + β) + (α + α) :=
    add_left_cancel
      (hxy_val.symm.trans ((congr_arg UnitIntervalPseudoMV.val hxy_comm).trans hyx_val))
  have hcomm_α_2β : α + (β + β) = (β + β) + α :=
    conj_comm_of_isStrictSquareRoot hs hc_add hc_comm hneg_c_comm hc0 hα0 hαc hx_val hsx_val
      hcomm_2
  have hcomm_αβ : β + α = α + β :=
    conj_comm_of_isStrictSquareRoot hs hc_add hc_comm hneg_c_comm hc0 hβ0 hβc hy_val hsy_val
      hcomm_α_2β.symm
  exact UnitIntervalPseudoMV.ext (hsxy_val.trans (hcomm_αβ.symm.trans hsyx_val.symm))

private lemma pMul_squareRoot_comm_of_isStrictSquareRoot {N : Type*} [PseudoMVAlgebra N]
    {s : N → N} (hs : IsStrictSquareRoot s) {x y : N} (hxy_comm : pMul x y = pMul y x)
    (hsxy : s 0 ≤ pMul (s x) (s y)) (hsyx : s 0 ≤ pMul (s y) (s x)) :
    pMul (s x) (s y) = pMul (s y) (s x) := by
  let e := universalUnitIntervalEquiv N
  let s' := e.conjSquareRoot hs.isSquareRoot.toSquareRoot
  have hs'_strict : IsStrictSquareRoot s' := by
    refine ⟨s'.isSquareRoot, ?_⟩
    change e (s (e.symm 0)) = pNegL (e (s (e.symm 0)))
    rw [map_zero, ← map_pNegL e]
    exact congr_arg e hs.apply_zero_eq_pNegL
  have he_comm : pMul (e x) (e y) = pMul (e y) (e x) := by
    rw [← map_pMul, ← map_pMul, hxy_comm]
  have hesxy : s' 0 ≤ pMul (s' (e x)) (s' (e y)) := by
    change e (s (e.symm 0)) ≤ pMul (e (s (e.symm (e x)))) (e (s (e.symm (e y))))
    rw [map_zero, e.symm_apply_apply, e.symm_apply_apply, ← map_pMul]
    exact e.map_le_map_iff.mpr hsxy
  have hesyx : s' 0 ≤ pMul (s' (e y)) (s' (e x)) := by
    change e (s (e.symm 0)) ≤ pMul (e (s (e.symm (e y)))) (e (s (e.symm (e x))))
    rw [map_zero, e.symm_apply_apply, e.symm_apply_apply, ← map_pMul]
    exact e.map_le_map_iff.mpr hsyx
  have hres := pMul_squareRoot_comm_of_isStrictSquareRoot_unitInterval
    (isStrongOrderUnit_universalUnit N) hs'_strict he_comm hesxy hesyx
  apply EquivLike.injective e
  simpa only [s', PseudoMVEquiv.conjSquareRoot_apply, IsSquareRoot.toSquareRoot_apply,
    e.symm_apply_apply, map_pMul] using hres

/-- Converse commutativity remark (`main.tex:529–531`), proved unconditionally via the
Boolean/strict decomposition and universal $\ell$-group representation: if `r` is a square root
on `M`, `pMul x y = pMul y x`, `r 0 ≤ pMul (r x) (r y)`, and `r 0 ≤ pMul (r y) (r x)`, then
`pMul (r x) (r y) = pMul (r y) (r x)`. -/
theorem pMul_squareRoot_comm_of_pMul_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) {x y : M} (hxy_comm : pMul x y = pMul y x)
    (hrxy : r 0 ≤ pMul (r x) (r y)) (hryx : r 0 ≤ pMul (r y) (r x)) :
    pMul (r x) (r y) = pMul (r y) (r x) := by
  have hb := hr.isBooleanElement_booleanSquareRootPart
  let e := hb.prodIntervalZeroEquiv
  let sProd : SquareRoot
      (IntervalZero M (booleanSquareRootPart r) ×
        IntervalZero M (pNegL (booleanSquareRootPart r))) :=
    SquareRoot.prod hr.isSquareRoot_id_intervalZero_booleanSquareRootPart.toSquareRoot
      hr.isStrictSquareRoot_strictSquareRootIntervalMap.isSquareRoot.toSquareRoot
  have heq : hr.toSquareRoot = e.symm.conjSquareRoot sProd := Subsingleton.elim _ _
  have her (z : M) : e (r z) = sProd (e z) := by
    have hz := congr_arg e (DFunLike.congr_fun heq z)
    simpa only [IsSquareRoot.toSquareRoot_apply, PseudoMVEquiv.conjSquareRoot_apply,
      PseudoMVEquiv.symm_symm, e.apply_symm_apply] using hz
  apply EquivLike.injective e
  rw [map_pMul, map_pMul]
  apply Prod.ext
  · have hfst (z : M) : (e (r z)).1 = (e z).1 := by
      rw [her, SquareRoot.fst_prod_apply, IsSquareRoot.toSquareRoot_apply, id_eq]
    rw [Prod.fst_pMul, Prod.fst_pMul, hfst x, hfst y, ← Prod.fst_pMul, ← Prod.fst_pMul,
      ← map_pMul, ← map_pMul, hxy_comm]
  · let s := strictSquareRootIntervalMap r
    have hs : IsStrictSquareRoot s := hr.isStrictSquareRoot_strictSquareRootIntervalMap
    have h2r (z : M) : (e (r z)).2 = s (e z).2 := by
      rw [her z, SquareRoot.snd_prod_apply]
      rfl
    have h20 : s 0 = (e (r 0)).2 := by
      rw [h2r 0, map_zero, Prod.snd_zero]
    have h2comm : pMul (e x).2 (e y).2 = pMul (e y).2 (e x).2 := by
      simpa only [map_pMul, Prod.snd_pMul] using congr_arg Prod.snd (congr_arg e hxy_comm)
    have h2sxy : s 0 ≤ pMul (s (e x).2) (s (e y).2) := by
      rw [h20, ← h2r x, ← h2r y]
      have h := (e.map_le_map_iff).mpr hrxy
      rw [map_pMul] at h
      exact h.2
    have h2syx : s 0 ≤ pMul (s (e y).2) (s (e x).2) := by
      rw [h20, ← h2r x, ← h2r y]
      have h := (e.map_le_map_iff).mpr hryx
      rw [map_pMul] at h
      exact h.2
    rw [Prod.snd_pMul, Prod.snd_pMul, h2r x, h2r y]
    exact pMul_squareRoot_comm_of_isStrictSquareRoot hs h2comm h2sxy h2syx

/-- Equivalence between `r(x) ⊙ r(y) = r(y) ⊙ r(x)` and `x ⊙ y = y ⊙ x` whenever
`r(0) ≤ r(x) ⊙ r(y)` and `r(0) ≤ r(y) ⊙ r(x)`. -/
theorem squareRoot_pMul_comm_iff {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) {x y : M} (hrxy : r 0 ≤ pMul (r x) (r y))
    (hryx : r 0 ≤ pMul (r y) (r x)) :
    pMul (r x) (r y) = pMul (r y) (r x) ↔ pMul x y = pMul y x :=
  ⟨pMul_comm_of_squareRoot_pMul_comm hr.isWeakSquareRoot,
    fun h ↦ pMul_squareRoot_comm_of_pMul_comm hr h hrxy hryx⟩

end ConverseCommutativity

section PropositionRmkCor

/-- Characterization of Boolean elements as elements satisfying `r x = x ⊔ r 0`. -/
theorem isBooleanElement_iff_apply_eq_sup {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (x : M) :
    IsBooleanElement x ↔ r x = x ⊔ r 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
  · have hm : pMul x x = x := (isBooleanElement_iff_pMul_self x).mp hx
    calc
      r x = r (pMul x x) := by rw [hm]
      _ = x ⊔ r 0 := hr.apply_pMul_self_eq_sup x
  · rw [isBooleanElement_iff_pMul_self]
    apply hr.isWeakSquareRoot.injective
    rw [hr.apply_pMul_self_eq_sup x, h]

/-- Proposition 3.5(i): chain of square-root bounds and the Boolean characterization
`IsBooleanElement x ↔ r x = x ⊔ r 0`. -/
theorem prop_rmk_cor_i {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    (x ≤ x ⊔ r 0 ∧ x ⊔ r 0 = r (pMul x x) ∧ r (pMul x x) ≤ r x) ∧
    (pNegR (r (pNegL x)) ⊔ pNegL (r (pNegR x)) ≤
        pNegR (r (pNegL x)) + pNegR (r (pNegL x)) ∧
      pNegR (r (pNegL x)) + pNegR (r (pNegL x)) = x) ∧
    (pNegR (r (pNegL x)) + pNegR (r (pNegL x)) = x ∧
      x = pNegL (r (pNegR x)) + pNegL (r (pNegR x))) ∧
    (IsBooleanElement x ↔ r x = x ⊔ r 0) := by
  have h1 : x ≤ x ⊔ r 0 := le_sup_left
  have h2 : x ⊔ r 0 = r (pMul x x) := (hr.apply_pMul_self_eq_sup x).symm
  have h3 : r (pMul x x) ≤ r x := hr.isWeakSquareRoot.monotone (pMul_le_left x x)
  have h4 : pNegR (r (pNegL x)) ⊔ pNegL (r (pNegR x)) ≤
      pNegR (r (pNegL x)) + pNegR (r (pNegL x)) := by
    rw [← hr.pNegL_apply_pNegR_eq_pNegR_apply_pNegL x, sup_idem]
    exact le_add_right _ _
  have h5 : pNegR (r (pNegL x)) + pNegR (r (pNegL x)) = x := hr.add_self_pNegR_apply_pNegL x
  have h6 : x = pNegL (r (pNegR x)) + pNegL (r (pNegR x)) :=
    (hr.add_self_pNegL_apply_pNegR x).symm
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, ⟨h5, h6⟩, isBooleanElement_iff_apply_eq_sup hr x⟩

/-- Proposition 3.5(ii): upper bound `r x ≤ (x + r 0) ⊓ (r 0 + x)`. -/
theorem prop_rmk_cor_ii {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    r x ≤ (x + r 0) ⊓ (r 0 + x) :=
  le_inf (hr.apply_le_add_apply_zero x)
    ((hr.apply_le_add_apply_zero x).trans_eq (hr.add_apply_zero_comm x))

private lemma two_pow_mod_three (m : ℕ) : (2 ^ m : ℤ) % 3 = 1 ∨ (2 ^ m : ℤ) % 3 = 2 := by
  induction m with
  | zero => left; decide
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

/-- Arithmetic obstruction for the dyadic counterexample to literal `(iii)`: `6 * (k / 2^m) - 5`
never equals `1 / 2`. -/
theorem rmk_cor_iii_dyadic_counterexample :
    ¬ ∃ (m : ℕ) (k : ℤ), 6 * ((k : ℚ) / 2 ^ m) - 5 = 1 / 2 := by
  rintro ⟨m, k, h⟩
  have h1 : (12 * k : ℚ) = 11 * (2 ^ m : ℚ) := by
    have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
    field_simp at h
    linarith
  have h2 : (12 * k : ℤ) = 11 * 2 ^ m := by exact_mod_cast h1
  rcases two_pow_mod_three m with hm | hm <;> omega

/-- Witness in `UnitIntervalPseudoMV ℚ (1 : ℚ)` showing `(11 / 12)^6 = 1 / 2`. -/
theorem rmk_cor_iii_pPow_six_witness :
    let y : UnitIntervalPseudoMV ℚ (1 : ℚ) := ⟨11 / 12, by norm_num, by norm_num⟩
    pPow y 6 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  intro y
  apply UnitIntervalPseudoMV.ext
  have hy2 : (pPow y 2).val = 5 / 6 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pPow_succ, pPow_one, UnitIntervalPseudoMV.val_pMul]
    norm_num [y]
  let z := pPow y 2
  have hz2 : (pPow z 2).val = 2 / 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, pPow_succ, pPow_one, UnitIntervalPseudoMV.val_pMul, hy2]
    norm_num
  rw [show (6 : ℕ) = 2 * 3 from rfl, pPow_mul, show (3 : ℕ) = 2 + 1 from rfl, pPow_succ]
  change (pMul (pPow z 2) z).val = _
  rw [UnitIntervalPseudoMV.val_pMul, hz2, hy2]
  norm_num

/-- The dyadic MV-subalgebra of `UnitIntervalPseudoMV ℚ (1 : ℚ)` consisting of elements of the
form `k / 2^m ∈ [0, 1]`. -/
@[expose]
def dyadicUnitInterval : PseudoMVSubalgebra (UnitIntervalPseudoMV ℚ (1 : ℚ)) where
  carrier := {x | ∃ (m : ℕ) (k : ℤ), x.val = (k : ℚ) / 2 ^ m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨mx, kx, hx⟩ ⟨my, ky, hy⟩
    rw [Set.mem_ofPred_eq, UnitIntervalPseudoMV.val_add, min_def]
    split_ifs
    · refine ⟨mx + my, kx * 2 ^ my + ky * 2 ^ mx, ?_⟩
      rw [hx, hy]
      push_cast
      rw [pow_add]
      field_simp
    · exact ⟨0, 1, by simp⟩
  pNegL_mem' := by
    rintro x ⟨m, k, hx⟩
    refine ⟨m, 2 ^ m - k, ?_⟩
    rw [UnitIntervalPseudoMV.val_pNegL, hx]
    push_cast
    field_simp
  pNegR_mem' := by
    rintro x ⟨m, k, hx⟩
    refine ⟨m, 2 ^ m - k, ?_⟩
    rw [UnitIntervalPseudoMV.val_pNegR, hx]
    push_cast
    field_simp
    ring

/-- Membership characterization for `dyadicUnitInterval`. -/
@[simp]
lemma mem_dyadicUnitInterval {x : UnitIntervalPseudoMV ℚ (1 : ℚ)} :
    x ∈ dyadicUnitInterval ↔ ∃ (m : ℕ) (k : ℤ), x.val = (k : ℚ) / 2 ^ m :=
  Iff.rfl

/-- Carrier set equality for `dyadicUnitInterval`. -/
lemma dyadicUnitInterval_def :
    (dyadicUnitInterval : Set (UnitIntervalPseudoMV ℚ (1 : ℚ))) =
      {x | ∃ (m : ℕ) (k : ℤ), x.val = (k : ℚ) / 2 ^ m} :=
  rfl

/-- Canonical square root `x ↦ (x + 1) / 2` restricted to `dyadicUnitInterval`. -/
@[expose]
def dyadicUnitIntervalRoot (x : dyadicUnitInterval) : dyadicUnitInterval :=
  ⟨UnitIntervalPseudoMV.halfSquareRoot (fun g : ℚ ↦ g / 2) (fun g ↦ by ring)
    (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith) x.1, by
    rcases mem_dyadicUnitInterval.mp x.2 with ⟨m, k, hx⟩
    refine mem_dyadicUnitInterval.mpr ⟨m + 1, k + 2 ^ m, ?_⟩
    rw [UnitIntervalPseudoMV.val_halfSquareRoot, hx]
    push_cast
    rw [pow_succ]
    field_simp⟩

/-- Underlying element of `dyadicUnitIntervalRoot x` in `UnitIntervalPseudoMV ℚ (1 : ℚ)`. -/
@[simp]
lemma val_dyadicUnitIntervalRoot (x : dyadicUnitInterval) :
    (dyadicUnitIntervalRoot x).1 =
      UnitIntervalPseudoMV.halfSquareRoot (fun g : ℚ ↦ g / 2) (fun g ↦ by ring)
        (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith) x.1 :=
  rfl

/-- Rational value of `dyadicUnitIntervalRoot x` is `(x.1.val + 1) / 2`. -/
@[simp]
lemma val_val_dyadicUnitIntervalRoot (x : dyadicUnitInterval) :
    (dyadicUnitIntervalRoot x).1.val = (x.1.val + 1) / 2 :=
  rfl

/-- Definitional formula for `dyadicUnitIntervalRoot`. -/
lemma dyadicUnitIntervalRoot_def (x : dyadicUnitInterval) :
    dyadicUnitIntervalRoot x =
      ⟨UnitIntervalPseudoMV.halfSquareRoot (fun g : ℚ ↦ g / 2) (fun g ↦ by ring)
        (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith) x.1,
        (dyadicUnitIntervalRoot x).2⟩ :=
  rfl

/-- `dyadicUnitIntervalRoot` is a strict square root on `dyadicUnitInterval`. -/
theorem isStrictSquareRoot_dyadicUnitIntervalRoot :
    IsStrictSquareRoot dyadicUnitIntervalRoot := by
  have hq : IsStrictSquareRoot
      (UnitIntervalPseudoMV.halfSquareRoot (G := ℚ) (u := 1) (fun g : ℚ ↦ g / 2)
        (fun g ↦ by ring) (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith)) :=
    UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot _ (fun g ↦ by ring)
      (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith)
      (AddSubgroup.mem_center_iff.mpr fun g ↦ add_comm g _)
  have hsq : IsSquareRoot dyadicUnitIntervalRoot := by
    rw [isSquareRoot_iff, isWeakSquareRoot_iff]
    refine ⟨⟨fun x ↦ Subtype.ext ?_, fun {x y} h ↦ ?_⟩, fun x ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · rw [dyadicUnitInterval.coe_pMul, val_dyadicUnitIntervalRoot, hq.isSquareRoot.pMul_self]
    · exact hq.isWeakSquareRoot.le_of_pMul_self_le
        (by simpa only [dyadicUnitInterval.coe_pMul] using Subtype.coe_le_coe.mpr h)
    · rw [val_dyadicUnitIntervalRoot, dyadicUnitInterval.coe_pNegL, hq.isSquareRoot.apply_pNegL,
        pImpL_def, pImpL_def]
      rfl
    · rw [val_dyadicUnitIntervalRoot, dyadicUnitInterval.coe_pNegR, hq.isSquareRoot.apply_pNegR,
        pImpR_def, pImpR_def]
      rfl
  refine ⟨hsq, Subtype.ext ?_⟩
  rw [val_dyadicUnitIntervalRoot, dyadicUnitInterval.coe_pNegL, val_dyadicUnitIntervalRoot]
  exact hq.apply_zero_eq_pNegL

/-- `dyadicUnitIntervalRoot` is a square root on `dyadicUnitInterval`. -/
theorem isSquareRoot_dyadicUnitIntervalRoot :
    IsSquareRoot dyadicUnitIntervalRoot :=
  isStrictSquareRoot_dyadicUnitIntervalRoot.isSquareRoot

private lemma coe_pPow_dyadicUnitInterval (y : dyadicUnitInterval) (n : ℕ) :
    ((pPow y n : dyadicUnitInterval) : UnitIntervalPseudoMV ℚ (1 : ℚ)) = pPow y.1 n := by
  induction n with
  | zero => rw [pPow_zero, pPow_zero, dyadicUnitInterval.coe_one]
  | succ n ih => rw [pPow_succ, pPow_succ, dyadicUnitInterval.coe_pMul, ih]

/-- No element `y` of `dyadicUnitInterval` satisfies `pPow y 6 = 1 / 2`. -/
theorem not_exists_pPow_six_dyadicUnitInterval :
    let x₀ : dyadicUnitInterval :=
      ⟨⟨1 / 2, by norm_num, by norm_num⟩, mem_dyadicUnitInterval.mpr ⟨1, 1, by norm_num⟩⟩
    ¬ ∃ y : dyadicUnitInterval, pPow y 6 = x₀ := by
  intro x₀ ⟨y, hy⟩
  have hy_val : (pPow y.1 6).val = 1 / 2 := by
    have h := congr_arg UnitIntervalPseudoMV.val (congr_arg Subtype.val hy)
    simpa only [coe_pPow_dyadicUnitInterval, x₀] using h
  have hneg := congr_arg UnitIntervalPseudoMV.val (PseudoMVAlgebra.pNegL_pPow y.1 6)
  rw [UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_nsmul,
    UnitIntervalPseudoMV.val_pNegL, hy_val, nsmul_eq_mul, Nat.cast_ofNat] at hneg
  have h6 : 6 * y.1.val - 5 = 1 / 2 := by
    have hle : (6 : ℚ) * (1 - y.1.val) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      rw [min_eq_right hgt.le] at hneg
      linarith
    rw [min_eq_left hle] at hneg
    linarith
  rcases mem_dyadicUnitInterval.mp y.2 with ⟨m, k, hk⟩
  exact rmk_cor_iii_dyadic_counterexample ⟨m, k, by rwa [← hk]⟩

/-- Refutation of literal Proposition 3.5(iii) (`main.tex:556`, exponent `2 * n`), witnessed
on the dyadic MV-algebra `dyadicUnitInterval` at `x = 1 / 2` and `n = 3`. -/
theorem not_rmk_cor_iii_literal :
    ¬ ∀ (M : Type) [PseudoMVAlgebra M] [Nontrivial M], HasSquareRoot M →
      ∀ x : M, ∃ seq : ℕ → M, x ≤ seq 1 ∧
        (∀ m n : ℕ, 1 ≤ m → m ≤ n → seq m ≤ seq n) ∧
        ∀ n : ℕ, 1 ≤ n → pPow (seq n) (2 * n) = x := by
  intro h
  let x₀ : dyadicUnitInterval :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, mem_dyadicUnitInterval.mpr ⟨1, 1, by norm_num⟩⟩
  let _ : Nontrivial dyadicUnitInterval := ⟨⟨x₀, 0, fun heq ↦ by
    have hval := congrArg (fun z : dyadicUnitInterval ↦ z.1.val) heq
    norm_num [x₀] at hval⟩⟩
  obtain ⟨seq, _, _, hpow⟩ := h dyadicUnitInterval ⟨dyadicUnitIntervalRoot,
    isSquareRoot_dyadicUnitIntervalRoot⟩ x₀
  exact not_exists_pPow_six_dyadicUnitInterval ⟨seq 3, hpow 3 (by decide)⟩

/-- Sharp repair of Proposition 3.5(iii): taking `seq n = r^[n] x` yields `x ≤ seq 0`,
`Monotone seq`, and `pPow (seq n) (2 ^ n) = x` for all `n : ℕ`. -/
theorem prop_rmk_cor_iii {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    ∃ seq : ℕ → M, x ≤ seq 0 ∧ Monotone seq ∧ ∀ n : ℕ, pPow (seq n) (2 ^ n) = x := by
  refine ⟨fun n ↦ r^[n] x, le_rfl, monotone_nat_of_le_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · simpa only [Function.iterate_succ_apply'] using hr.isWeakSquareRoot.le_apply (r^[n] x)
  · induction n with
    | zero => simp [pPow_one]
    | succ n ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', pow_succ', pPow_mul, hr.isWeakSquareRoot.pPow_two, ih]

/-- Proposition 3.5(iv): implication upper bound `r x ≤ pImpL (r 0) x ⊓ pImpR (r 0) x`. -/
theorem prop_rmk_cor_iv {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    r x ≤ pImpL (r 0) x ⊓ pImpR (r 0) x :=
  le_inf ((pMul_le_iff_le_pImpL (r 0) (r x) x).mp (hr.isWeakSquareRoot.apply_zero_pMul_le x))
    ((pMul_le_iff_le_pImpR (r x) (r 0) x).mp (hr.isWeakSquareRoot.pMul_apply_zero_le x))

/-- Proposition 3.5(v): additive decomposition
`pNegL (r (pNegR x)) + r 0 = r x = r 0 + pNegR (r (pNegL x))`. -/
theorem prop_rmk_cor_v {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    pNegL (r (pNegR x)) + r 0 = r x ∧ r x = r 0 + pNegR (r (pNegL x)) :=
  ⟨hr.pNegL_apply_pNegR_add_apply_zero x, (hr.apply_zero_add_pNegR_apply_pNegL x).symm⟩

/-- Proposition 3.5(vi): every `x : M` commutes additively with both `r x` and `r 0`. -/
theorem prop_rmk_cor_vi {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (x : M) :
    x + r x = r x + x ∧ x + r 0 = r 0 + x := by
  refine ⟨?_, hr.add_apply_zero_comm x⟩
  let u : M := pNegL (r (pNegR x))
  have hx : u + u = x := hr.add_self_pNegL_apply_pNegR x
  have hrx : u + r 0 = r x := hr.pNegL_apply_pNegR_add_apply_zero x
  calc
    x + r x = ((u + u) + u) + r 0 := by rw [← hrx, ← add_assoc, ← hx]
    _ = u + (x + r 0) := by rw [add_assoc u u u, hx, add_assoc]
    _ = r x + x := by rw [hr.add_apply_zero_comm x, ← add_assoc, hrx]

/-- Proposition 3.5(vii): extremal characterizations of `r 0` and
`pNegL (r 0) = pNegR (r 0)`. -/
theorem prop_rmk_cor_vii {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    IsGreatest (Set.range fun x : M ↦ x ⊓ pNegL x) (r 0) ∧
    IsGreatest (Set.range fun x : M ↦ x ⊓ pNegR x) (r 0) ∧
    IsLeast (Set.range fun x : M ↦ x ⊔ pNegL x) (pNegL (r 0)) ∧
    IsLeast (Set.range fun x : M ↦ x ⊔ pNegR x) (pNegR (r 0)) ∧
    pNegL (r 0) = pNegR (r 0) := by
  have hw := hr.isWeakSquareRoot
  refine ⟨⟨⟨r 0, inf_eq_left.mpr hw.apply_zero_le_pNegL⟩, ?_⟩,
    ⟨⟨r 0, inf_eq_left.mpr hw.apply_zero_le_pNegR⟩, ?_⟩,
    ⟨⟨r 0, sup_eq_right.mpr hw.apply_zero_le_pNegL⟩, ?_⟩,
    ⟨⟨r 0, sup_eq_right.mpr hw.apply_zero_le_pNegR⟩, ?_⟩,
    hw.pNegL_apply_zero_eq_pNegR⟩
  · rintro _ ⟨x, rfl⟩; exact hw.inf_pNegL_le_apply_zero x
  · rintro _ ⟨x, rfl⟩; exact hw.inf_pNegR_le_apply_zero x
  · rintro _ ⟨x, rfl⟩
    have h : pNegR (x ⊔ pNegL x) ≤ r 0 := by
      rw [pNegR_sup, pNegR_pNegL_eq, inf_comm]; exact hw.inf_pNegR_le_apply_zero x
    have hp := (pNegL_le_pNegL_iff (pNegR (x ⊔ pNegL x)) (r 0)).mpr h
    rwa [pNegL_pNegR_eq] at hp
  · rintro _ ⟨x, rfl⟩
    have h : pNegL (x ⊔ pNegR x) ≤ r 0 := by
      rw [pNegL_sup, pNegL_pNegR_eq, inf_comm]; exact hw.inf_pNegL_le_apply_zero x
    have hp := (pNegR_le_pNegR_iff (pNegL (x ⊔ pNegR x)) (r 0)).mpr h
    rwa [pNegR_pNegL_eq] at hp

/-- Direct equality strengthening Proposition 3.5(viii) via `booleanSquareRootPart`:
`r (r 0 → 0) = (r 0 → 0) ⊔ r (r 0)`. -/
theorem prop_rmk_cor_viii_eq {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    r (pImpL (r 0) 0) = pImpL (r 0) 0 ⊔ r (r 0) := by
  have h1 : pImpL (r 0) 0 = booleanSquareRootPart r ⊔ r 0 := by
    rw [pImpL_zero, ← hr.booleanSquareRootPart_add_apply_zero,
      hr.isBooleanElement_booleanSquareRootPart.add_eq_sup_left]
  have h2 : r (booleanSquareRootPart r ⊔ r 0) = r (booleanSquareRootPart r) ⊔ r (r 0) :=
    hr.apply_sup _ _
  rw [h1, h2, hr.apply_booleanSquareRootPart, ← pImpL_zero, ← h1]

/-- Proposition 3.5(viii): `r (r 0 → 0) ≤ (r 0 → 0) ⊔ r (r 0)`. -/
theorem prop_rmk_cor_viii {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    r (pImpL (r 0) 0) ≤ pImpL (r 0) 0 ⊔ r (r 0) :=
  (prop_rmk_cor_viii_eq hr).le

end PropositionRmkCor

end

end Papers.arxiv_2210_09350
