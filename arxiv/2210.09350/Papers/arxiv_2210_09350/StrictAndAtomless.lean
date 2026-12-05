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

public import Papers.arxiv_2210_09350.AlgebraAndVarieties
public import Mathlib.SetTheory.Cardinal.Order

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Quotient
import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime

/-!
# Strict Square Roots, Theorem 4.3, Varieties, and Strong Atomlessness (`arxiv-2210.09350`)

Formalizes Remark 3.17 and Section 4 (`main.tex:942–1182`) of Dvurečenskij and Zahiri
(`arXiv:2210.09350v1`) using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
iterated image algebras (`rmk_intv5_*`, `IteratedSquareRootImage.pPow_iterate_apply`), strict
square roots (Definition 4.1 `defn_3_7`, `strictSquareRoot_iff_apply_zero_eq_pNegR`,
Proposition 4.2 `prop_strict_pro`), Theorem 4.3
(`thm_3_10_exhaustive`, `thm_3_10`), Corollary 4.4 (`cor_proper_pmv`), Corollary 4.5
(`cor_dipmvsq`), Remark 4.6 (`rmk_3_15`), Open Problem 4.7 (`pmvSubmulSQClass_ssubset_pmvSQClass`),
and strongly atomless algebras (`IsStronglyAtomless.isRepresentablePseudoMV`, Proposition 4.8
`prop_3_16`, Theorem 4.9 `thm_3_17`).
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra FirstOrder FirstOrder.Language CategoryTheory

attribute [local simp] SquareRootImage.apply_zero_le
public section

universe u w

section IteratedSquareRootHelpers

open UnitIntervalPseudoMV (val_add val_add_of_isPartialAddDefined isPartialAddDefined_iff_add_le
  val_pNegL val_pMul le_def unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot
  two_nsmul_val_apply_of_isStrictSquareRoot)

private lemma add_center_conj {G : Type*} [AddGroup G] {c g : G} (hc : c ∈ AddSubgroup.center G) :
    g + c + -g = c := by rw [AddSubgroup.mem_center_iff.mp hc g, add_neg_cancel_right]

private lemma strict_unitInterval_iterate_zero_mem_center {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    {s : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hs : IsStrictSquareRoot s) :
    ∀ n : ℕ, (s^[n] 0).val ∈ AddSubgroup.center G
  | 0 => zero_mem _
  | n + 1 => by
    have hc := strict_unitInterval_iterate_zero_mem_center hu hs n
    have hu_c := unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot hu hs
    have h2a : (s^[n + 1] 0).val + (s^[n + 1] 0).val = (s^[n] 0).val + u := by
      rw [Function.iterate_succ_apply', ← two_nsmul]
      exact two_nsmul_val_apply_of_isStrictSquareRoot hs _
    have hconj_le (g : G) : g + (s^[n + 1] 0).val + -g ≤ (s^[n + 1] 0).val := by
      let d : UnitIntervalPseudoMV G u := ⟨g + (s^[n + 1] 0).val + -g,
        (by simp : (0 : G) = g + 0 + -g) ▸
          add_le_add (add_le_add le_rfl (s^[n + 1] 0).val_nonneg) le_rfl,
        (add_le_add (add_le_add le_rfl (s^[n + 1] 0).val_le_unit) le_rfl).trans_eq
          (add_center_conj hu_c)⟩
      have hd2 : d.val + d.val = (s^[n] 0).val + u := by
        change (g + (s^[n + 1] 0).val + -g) + (g + (s^[n + 1] 0).val + -g) = _
        simp only [add_assoc, neg_add_cancel_left]
        rw [← add_assoc (s^[n + 1] 0).val, h2a, ← add_assoc, add_center_conj (add_mem hc hu_c)]
      have hmul : pMul d d = s^[n] 0 := UnitIntervalPseudoMV.ext <| by
        rw [val_pMul, sub_eq_add_neg, add_assoc,
          ← AddSubgroup.mem_center_iff.mp (neg_mem hu_c) d.val, ← add_assoc, hd2, add_assoc,
          add_neg_cancel, add_zero, sup_eq_left.mpr (s^[n] 0).val_nonneg]
      have hle := hs.isWeakSquareRoot.le_of_pMul_self_le
        (by simpa only [Function.iterate_succ_apply'] using hmul.le)
      rwa [le_def, ← Function.iterate_succ_apply' s n 0] at hle
    rw [AddSubgroup.mem_center_iff]; intro g
    exact add_neg_eq_iff_eq_add.mp (le_antisymm (hconj_le g) <| calc
      (s^[n + 1] 0).val = g + (-g + (s^[n + 1] 0).val + -(-g)) + -g := by simp [add_assoc]
      _ ≤ g + (s^[n + 1] 0).val + -g := add_le_add (add_le_add le_rfl (hconj_le (-g))) le_rfl)

private lemma strict_unitInterval_iterate_pNegL {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    {s : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hs : IsStrictSquareRoot s) :
    ∀ (n : ℕ) (x : UnitIntervalPseudoMV G u), s^[n] (pNegL x) = pNegL (s^[n] x) + s^[n] 0
  | 0, x => by simp
  | n + 1, x => by
    have ih := strict_unitInterval_iterate_pNegL hu hs n x
    have hcu (g : G) : g + u = u + g := AddSubgroup.mem_center_iff.mp
      (unit_mem_center_of_isStrongOrderUnit_of_isStrictSquareRoot hu hs) g
    have hc_c (k : ℕ) (g : G) : g + (s^[k] 0).val = (s^[k] 0).val + g :=
      AddSubgroup.mem_center_iff.mp (strict_unitInterval_iterate_zero_mem_center hu hs k) g
    have hsc_c (g : G) : g + (s (s^[n] 0)).val = (s (s^[n] 0)).val + g := by
      simpa only [Function.iterate_succ_apply'] using hc_c (n + 1) g
    let y := s^[n] x; let c := s^[n] 0; let a := pNegL (s y) + s c
    have hle_cy : c ≤ y := (hs.isWeakSquareRoot.monotone.iterate n) (zero_le x)
    have ha_def : IsPartialAddDefined (pNegL (s y)) (s c) := (isPartialAddDefined_iff_le_pNegL
      _ _).mpr ((pNegL_le_pNegL_iff _ _).mpr (hs.isWeakSquareRoot.monotone hle_cy))
    have h2 (w : UnitIntervalPseudoMV G u) : (s w).val + (s w).val = w.val + u := by
      rw [← two_nsmul]; exact two_nsmul_val_apply_of_isStrictSquareRoot hs w
    have hsq_val : a.val - u + a.val = (u - y.val) + c.val := by
      rw [val_add_of_isPartialAddDefined ha_def, val_pNegL, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc u, ← hcu (-(s y).val + (s c).val), add_neg_cancel_right]
      simp only [add_assoc]
      rw [← add_assoc (s c).val (-(s y).val), ← hsc_c (-(s y).val), add_assoc (-(s y).val),
        ← add_assoc (s c).val (s c).val, h2 c, ← hc_c n u]
      simp only [← add_assoc]
      rw [hcu (-(s y).val + -(s y).val), add_assoc u, ← neg_add_rev (s y).val, h2 y, neg_add_rev,
        add_assoc (-u), ← add_assoc u (-u), add_neg_cancel, zero_add, hcu (-y.val + c.val),
        ← add_assoc, ← sub_eq_add_neg]
    have hmul : pMul a a = pNegL y + c := UnitIntervalPseudoMV.ext <| by
      rw [val_pMul, hsq_val, val_add_of_isPartialAddDefined
          ((isPartialAddDefined_iff_le_pNegL _ _).mpr ((pNegL_le_pNegL_iff _ _).mpr hle_cy)),
        val_pNegL, sup_eq_left.mpr (add_nonneg (sub_nonneg.mpr y.val_le_unit) c.val_nonneg)]
    rw [Function.iterate_succ_apply', ih, ← hmul, hs.isSquareRoot.apply_pMul_self_of_apply_zero_le
      ((hs.isWeakSquareRoot.monotone (zero_le c)).trans (le_add_left _ _))]
    simp only [y, c, Function.iterate_succ_apply']

private lemma iterate_comp_equiv {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) (r : M → M) : ∀ n x, e (r^[n] x) = (e ∘ r ∘ e.symm)^[n] (e x)
  | 0, _ => rfl
  | n + 1, x => by simp [Function.iterate_succ_apply, iterate_comp_equiv e r n]

private lemma strict_iterate_pNegL_and_comm {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) (n : ℕ) (x : M) :
    s^[n] (pNegL x) = pNegL (s^[n] x) + s^[n] 0 ∧ x + s^[n] 0 = s^[n] 0 + x := by
  let e := universalUnitIntervalEquiv M; let s' : _ → _ := e ∘ s ∘ e.symm
  have hs' : IsStrictSquareRoot s' := ⟨thm_corHome_two hs.isSquareRoot e, by
    change e (s (e.symm 0)) = pNegL (e (s (e.symm 0)))
    rw [map_zero, ← map_pNegL e]; exact congrArg e hs.apply_zero_eq_pNegL⟩
  refine ⟨EquivLike.injective e ?_, EquivLike.injective e ?_⟩
  · rw [map_add, map_pNegL, iterate_comp_equiv e s n (pNegL x), map_pNegL,
      iterate_comp_equiv e s n x, iterate_comp_equiv e s n 0, map_zero]
    exact strict_unitInterval_iterate_pNegL (isStrongOrderUnit_universalUnit M) hs' n (e x)
  · rw [map_add, map_add, iterate_comp_equiv e s n 0, map_zero]
    exact UnitIntervalPseudoMV.ext <| by
      rw [val_add, val_add, AddSubgroup.mem_center_iff.mp
        (strict_unitInterval_iterate_zero_mem_center (isStrongOrderUnit_universalUnit M) hs' n) _]

private lemma iterate_prod_conj {M A B : Type*} (e : M → A × B) (r : M → M) (g : B → B)
    (h1 : ∀ y, e (r y) = ((e y).1, g (e y).2)) : ∀ k z, e (r^[k] z) = ((e z).1, g^[k] (e z).2)
  | 0, _ => rfl
  | k + 1, z => by simp [Function.iterate_succ_apply', h1, iterate_prod_conj e r g h1 k]

private lemma squareRoot_iterate_pNegL_and_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) (x : M) :
    r^[n] (pNegL x) = pNegL (r^[n] x) + r^[n] 0 ∧ x + r^[n] 0 = r^[n] 0 + x := by
  let e := hr.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv
  let s₂ := strictSquareRootIntervalMap r
  have hs₂ : IsStrictSquareRoot s₂ := hr.isStrictSquareRoot_strictSquareRootIntervalMap
  have hr_eq : r = e.symm ∘ Prod.map (id : IntervalZero M _ → _) s₂ ∘ e :=
    hr.eq_of_isSquareRoot (thm_corHome_two (Prod.isSquareRoot_prod_iff.mpr
      ⟨hr.isSquareRoot_id_intervalZero_booleanSquareRootPart, hs₂.isSquareRoot⟩) e.symm)
  have h1 (y : M) : e (r y) = ((e y).1, s₂ (e y).2) := by
    have h := congrArg e (congrFun hr_eq y); rwa [Function.comp_apply, e.apply_symm_apply] at h
  have her := iterate_prod_conj e r s₂ h1 n
  refine ⟨EquivLike.injective e ?_, EquivLike.injective e ?_⟩
  · rw [map_add, map_pNegL, her (pNegL x), her x, her 0, map_pNegL, map_zero]
    exact Prod.ext (by simp) (strict_iterate_pNegL_and_comm hs₂ n (e x).2).1
  · rw [map_add, map_add, her 0, map_zero]
    exact Prod.ext (by simp) (strict_iterate_pNegL_and_comm hs₂ n (e x).2).2

/-- For any square root `r` on `M` and `n : ℕ`, `r^[n] (pNegL x) = pNegL (r^[n] x) + r^[n] 0`. -/
theorem iterate_apply_pNegL {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (n : ℕ) (x : M) : r^[n] (pNegL x) = pNegL (r^[n] x) + r^[n] 0 :=
  (squareRoot_iterate_pNegL_and_comm hr n x).1

/-- For any square root `r` on `M` and `n : ℕ`, `x + r^[n] 0 = r^[n] 0 + x`. -/
theorem add_iterate_apply_zero_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) (x : M) : x + r^[n] 0 = r^[n] 0 + x :=
  (squareRoot_iterate_pNegL_and_comm hr n x).2

/-- For any square root `r` on `M` and `n : ℕ`, `r^[n] (pNegR x) = pNegR (r^[n] x) + r^[n] 0`. -/
theorem iterate_apply_pNegR {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (n : ℕ) (x : M) : r^[n] (pNegR x) = pNegR (r^[n] x) + r^[n] 0 := by
  have hsym := isSymmetricPseudoMV_iff.mp hr.isSymmetricPseudoMV
  rw [← hsym x, ← hsym (r^[n] x)]; exact iterate_apply_pNegL hr n x

end IteratedSquareRootHelpers

section RemarkIntv5

/-- Carrier for the iterated square-root image interval `[r^[n] 0, 1]` of Remark 3.17. -/
structure IteratedSquareRootImage (M : Type*) [PseudoMVAlgebra M] (r : M → M)
    (hr : IsSquareRoot r) (n : ℕ) where
  /-- Underlying element of `M`. -/
  val : M
  /-- Proof that `r^[n] 0 ≤ val`. -/
  iterate_apply_zero_le : r^[n] 0 ≤ val

namespace IteratedSquareRootImage

variable {M : Type*} [PseudoMVAlgebra M] {r : M → M} {n : ℕ}

/-- Inverse property `pPow (r^[n] x) (2 ^ n) = x` for a square root `r`. -/
lemma pPow_iterate_apply (hr : IsSquareRoot r) (k : ℕ) (x : M) :
    pPow (r^[k] x) (2 ^ k) = x := by
  simpa only [Nat.sub_self, Function.iterate_zero_apply] using prop_3_2_15 hr (le_refl k) x

/-- Left-inverse property `r^[k] (pPow z (2 ^ k)) = z` whenever `r^[k] 0 ≤ z`. -/
lemma iterate_apply_pPow_eq_self (hr : IsSquareRoot r) :
    ∀ (k : ℕ) {z : M}, r^[k] 0 ≤ z → r^[k] (pPow z (2 ^ k)) = z
  | 0, z, _ => by simp [pPow_one]
  | k + 1, z, hz => by
    have h0z : r 0 ≤ z := (hr.isWeakSquareRoot.monotone (zero_le (r^[k] 0))).trans
      (by simpa only [Function.iterate_succ_apply'] using hz)
    have hrk : r^[k] 0 ≤ pMul z z := (by rw [Function.iterate_succ_apply', hr.pMul_self] :
      pMul (r^[k + 1] 0) (r^[k + 1] 0) = r^[k] 0) ▸ pMul_mono hz hz
    rw [pow_succ', pPow_mul, pPow_two, Function.iterate_succ_apply',
      iterate_apply_pPow_eq_self hr k hrk, hr.apply_pMul_self_of_apply_zero_le h0z]

/-- Iterated preservation of the top element: `r^[k] 1 = 1`. -/
lemma iterate_apply_one (hr : IsSquareRoot r) : ∀ k : ℕ, r^[k] 1 = 1
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_apply_one hr k, hr.isWeakSquareRoot.apply_one]

variable {hr : IsSquareRoot r}
attribute [local simp] iterate_apply_zero_le

/-- Extensionality for `IteratedSquareRootImage M r hr n`. -/
@[ext] lemma ext {u v : IteratedSquareRootImage M r hr n} (h : u.val = v.val) : u = v := by
  cases u; cases v; subst h; rfl

/-- Distributive lattice structure on `IteratedSquareRootImage M r hr n` inherited from `M`. -/
instance instDistribLattice : DistribLattice (IteratedSquareRootImage M r hr n) where
  le u v := u.val ≤ v.val; le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  sup u v := ⟨u.val ⊔ v.val, le_sup_of_le_left u.iterate_apply_zero_le⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf u v := ⟨u.val ⊓ v.val, le_inf u.iterate_apply_zero_le v.iterate_apply_zero_le⟩
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  le_sup_inf u v w := le_sup_inf (x := u.val) (y := v.val) (z := w.val)

/-- Order comparison on `IteratedSquareRootImage M r hr n` is inherited from `M`. -/
@[simp, grind =] lemma le_def {u v : IteratedSquareRootImage M r hr n} :
    u ≤ v ↔ u.val ≤ v.val := Iff.rfl

/-- Underlying value of a join in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_sup (u v : IteratedSquareRootImage M r hr n) :
    (u ⊔ v).val = u.val ⊔ v.val := rfl

/-- Underlying value of a meet in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_inf (u v : IteratedSquareRootImage M r hr n) :
    (u ⊓ v).val = u.val ⊓ v.val := rfl

/-- Canonical `PseudoMVAlgebra` instance on `[r^[n] 0, 1]` from `hr : IsSquareRoot r`. -/
instance instPseudoMVAlgebra : PseudoMVAlgebra (IteratedSquareRootImage M r hr n) :=
  let zE : IteratedSquareRootImage M r hr n := ⟨r^[n] 0, le_rfl⟩
  let oE : IteratedSquareRootImage M r hr n := ⟨1, le_one _⟩
  let f (x : M) : IteratedSquareRootImage M r hr n :=
    ⟨r^[n] x, (hr.isWeakSquareRoot.monotone.iterate n) (zero_le x)⟩
  let g (u : IteratedSquareRootImage M r hr n) : M := pPow u.val (2 ^ n)
  let addFn (u v : IteratedSquareRootImage M r hr n) := f (g u + g v)
  let negLFn u : IteratedSquareRootImage M r hr n := ⟨pNegL u.val + r^[n] 0, le_add_left _ _⟩
  let negRFn u : IteratedSquareRootImage M r hr n := ⟨pNegR u.val + r^[n] 0, le_add_left _ _⟩
  have hgf x : g (f x) = x := pPow_iterate_apply hr n x
  have hfg u : f (g u) = u := ext (iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le)
  have hf1 : f 1 = oE := ext (iterate_apply_one hr n)
  have hnegL u : negLFn u = f (pNegL (g u)) := ext <| by
    change pNegL u.val + r^[n] 0 = r^[n] (pNegL (pPow u.val (2 ^ n)))
    rw [iterate_apply_pNegL hr n, iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le]
  have hnegR u : negRFn u = f (pNegR (g u)) := ext <| by
    change pNegR u.val + r^[n] 0 = r^[n] (pNegR (pPow u.val (2 ^ n)))
    rw [iterate_apply_pNegR hr n, iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le]
  have hf_inj : Function.Injective f := fun _ _ h ↦ by simpa only [hgf] using congr_arg g h
  let addMon : AddMonoid (IteratedSquareRootImage M r hr n) :=
    { add := addFn, zero := zE, nsmul := @nsmulRec _ ⟨zE⟩ ⟨addFn⟩
      nsmul_zero _ := rfl, nsmul_succ _ _ := rfl
      add_assoc u v w := by
        change f (g (f (g u + g v)) + g w) = f (g u + g (f (g v + g w)))
        rw [hgf, hgf, add_assoc]
      zero_add u := by change f (g (f 0) + g u) = u; rw [hgf, zero_add, hfg]
      add_zero u := by change f (g u + g (f 0)) = u; rw [hgf, add_zero, hfg] }
  let _ : AddMonoid (IteratedSquareRootImage M r hr n) := addMon
  have hadd' (u v : IteratedSquareRootImage M r hr n) : u + v = f (g u + g v) := rfl
  { toAddMonoid := addMon, toDistribLattice := inferInstance, one := oE, bot := zE, top := oE
    le_top u := le_one u.val, bot_le u := u.iterate_apply_zero_le
    pNegL := negLFn, pNegR := negRFn
    add_one u := by change f (g u + g oE) = oE; rw [← hf1, hgf, add_one_eq_one]
    one_add u := by change f (g oE + g u) = oE; rw [← hf1, hgf, one_add_eq_one]
    pNegL_one := by change negLFn oE = zE; rw [hnegL, ← hf1, hgf, pNegL_one_eq_zero]
    pNegR_one := by change negRFn oE = zE; rw [hnegR, ← hf1, hgf, pNegR_one_eq_zero]
    pNegR_pNegL_add u v := by simp only [hadd', hnegL, hnegR, hgf, pNegR_pNegL_add]
    lukasiewicz_sup_comm u v := by simp only [hadd', hnegL, hnegR, hgf, lukasiewicz_sup_comm]
    lukasiewicz_sup_bridge u v := by simp only [hadd', hnegL, hnegR, hgf, lukasiewicz_sup_bridge]
    lukasiewicz_inf u v := by simp only [hadd', hnegL, hnegR, hgf, lukasiewicz_inf]
    pNegR_pNegL u := by rw [hnegL, hnegR, hgf, pNegR_pNegL_eq, hfg]
    le_iff_pNegL_add_eq_one u v := by
      change u.val ≤ v.val ↔ f (g (negLFn u) + g v) = oE
      rw [hnegL, hgf, ← hf1, hf_inj.eq_iff, ← PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
      refine ⟨fun h ↦ pPow_mono h _, fun h ↦ ?_⟩
      simpa only [g, iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le,
        iterate_apply_pPow_eq_self hr n v.iterate_apply_zero_le] using
        (hr.isWeakSquareRoot.monotone.iterate n) h }

/-- Underlying value of `0` in `IteratedSquareRootImage M r hr n` is `r^[n] 0`. -/
@[simp, grind =] lemma val_zero : (0 : IteratedSquareRootImage M r hr n).val = r^[n] 0 := rfl

/-- Underlying value of `1` in `IteratedSquareRootImage M r hr n` is `1`. -/
@[simp, grind =] lemma val_one : (1 : IteratedSquareRootImage M r hr n).val = 1 := rfl

/-- Underlying value of `u + v` in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_add (u v : IteratedSquareRootImage M r hr n) :
    (u + v).val = r^[n] (pPow u.val (2 ^ n) + pPow v.val (2 ^ n)) := rfl

/-- Underlying value of left negation in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_pNegL (u : IteratedSquareRootImage M r hr n) :
    (pNegL u).val = pNegL u.val + r^[n] 0 := rfl

/-- Underlying value of right negation in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_pNegR (u : IteratedSquareRootImage M r hr n) :
    (pNegR u).val = pNegR u.val + r^[n] 0 := rfl

/-- Underlying value of strong conjunction `pMul u v` in `IteratedSquareRootImage M r hr n`. -/
@[simp, grind =] lemma val_pMul (u v : IteratedSquareRootImage M r hr n) :
    (pMul u v).val = r^[n] (pMul (pPow u.val (2 ^ n)) (pPow v.val (2 ^ n))) := by
  have hL (w : IteratedSquareRootImage M r hr n) :
      (pNegL w).val = r^[n] (pNegL (pPow w.val (2 ^ n))) := by
    rw [val_pNegL, iterate_apply_pNegL hr n,
      iterate_apply_pPow_eq_self hr n w.iterate_apply_zero_le]
  rw [PseudoMVAlgebra.pMul_def, val_pNegR, val_add, hL u, hL v, pPow_iterate_apply hr,
    pPow_iterate_apply hr, ← iterate_apply_pNegR hr n, ← PseudoMVAlgebra.pMul_def]

end IteratedSquareRootImage
attribute [local simp] IteratedSquareRootImage.iterate_apply_zero_le

/-- Canonical pseudo MV-algebra isomorphism `M ≃ IteratedSquareRootImage M r hr n`. -/
@[expose]
def iteratedSquareRootImageEquiv {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) : PseudoMVEquiv M (IteratedSquareRootImage M r hr n) where
  toFun x := ⟨r^[n] x, (hr.isWeakSquareRoot.monotone.iterate n) (zero_le x)⟩
  invFun u := pPow u.val (2 ^ n)
  left_inv x := IteratedSquareRootImage.pPow_iterate_apply hr n x
  right_inv u := IteratedSquareRootImage.ext
    (IteratedSquareRootImage.iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le)
  map_add' _ _ := IteratedSquareRootImage.ext <| by
    simp [IteratedSquareRootImage.pPow_iterate_apply hr]
  map_pNegL' x := IteratedSquareRootImage.ext (iterate_apply_pNegL hr n x)
  map_pNegR' x := IteratedSquareRootImage.ext (iterate_apply_pNegR hr n x)

/-- Underlying element of `iteratedSquareRootImageEquiv hr n x` is `r^[n] x`. -/
@[simp, grind =] lemma iteratedSquareRootImageEquiv_apply {M : Type*} [PseudoMVAlgebra M]
    {r : M → M} (hr : IsSquareRoot r) (n : ℕ) (x : M) :
    (iteratedSquareRootImageEquiv hr n x).val = r^[n] x := rfl

/-- Evaluation of `(iteratedSquareRootImageEquiv hr n).symm u` is `pPow u.val (2 ^ n)`. -/
@[simp, grind =] lemma iteratedSquareRootImageEquiv_symm_apply {M : Type*} [PseudoMVAlgebra M]
    {r : M → M} (hr : IsSquareRoot r) (n : ℕ) (u : IteratedSquareRootImage M r hr n) :
    (iteratedSquareRootImageEquiv hr n).symm u = pPow u.val (2 ^ n) := rfl

/-- One-step isomorphism
`IteratedSquareRootImage M r hr n ≃ IteratedSquareRootImage M r hr (n + 1)`. -/
@[expose]
def iteratedSquareRootImageStepEquiv {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) :
    PseudoMVEquiv (IteratedSquareRootImage M r hr n) (IteratedSquareRootImage M r hr (n + 1)) :=
  (iteratedSquareRootImageEquiv hr n).symm.trans (iteratedSquareRootImageEquiv hr (n + 1))

/-- Underlying element of `iteratedSquareRootImageStepEquiv hr n u` is `r u.val`. -/
@[simp, grind =] lemma iteratedSquareRootImageStepEquiv_apply {M : Type*} [PseudoMVAlgebra M]
    {r : M → M} (hr : IsSquareRoot r) (n : ℕ) (u : IteratedSquareRootImage M r hr n) :
    (iteratedSquareRootImageStepEquiv hr n u).val = r u.val := by
  rw [iteratedSquareRootImageStepEquiv, PseudoMVEquiv.trans_apply,
    iteratedSquareRootImageEquiv_apply, iteratedSquareRootImageEquiv_symm_apply,
    Function.iterate_succ_apply',
    IteratedSquareRootImage.iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le]

/-- Underlying element of `(iteratedSquareRootImageStepEquiv hr n).symm v` is `pMul v.val v.val`. -/
@[simp, grind =] lemma iteratedSquareRootImageStepEquiv_symm_apply {M : Type*} [PseudoMVAlgebra M]
    {r : M → M} (hr : IsSquareRoot r) (n : ℕ) (v : IteratedSquareRootImage M r hr (n + 1)) :
    ((iteratedSquareRootImageStepEquiv hr n).symm v).val = pMul v.val v.val := by
  apply hr.isWeakSquareRoot.injective
  have h1 : r ((iteratedSquareRootImageStepEquiv hr n).symm v).val = v.val :=
    (iteratedSquareRootImageStepEquiv_apply hr n _).symm.trans
      (congrArg IteratedSquareRootImage.val (PseudoMVEquiv.apply_symm_apply _ v))
  have h0v : r 0 ≤ v.val := (hr.isWeakSquareRoot.monotone (zero_le (r^[n] 0))).trans
    (by simpa only [Function.iterate_succ_apply'] using v.iterate_apply_zero_le)
  exact h1.trans (hr.apply_pMul_self_of_apply_zero_le h0v).symm

/-- Restriction of `r : M → M` onto `IteratedSquareRootImage M r hr n`. -/
@[expose]
def iteratedRestrictedSquareRoot {M : Type*} [PseudoMVAlgebra M] (r : M → M)
    (hr : IsSquareRoot r) (n : ℕ) (u : IteratedSquareRootImage M r hr n) :
    IteratedSquareRootImage M r hr n :=
  ⟨r u.val, u.iterate_apply_zero_le.trans (hr.isWeakSquareRoot.le_apply u.val)⟩

/-- Underlying element of `iteratedRestrictedSquareRoot r hr n u` is `r u.val`. -/
@[simp, grind =] lemma iteratedRestrictedSquareRoot_apply {M : Type*} [PseudoMVAlgebra M]
    (r : M → M) (hr : IsSquareRoot r) (n : ℕ) (u : IteratedSquareRootImage M r hr n) :
    (iteratedRestrictedSquareRoot r hr n u).val = r u.val := rfl

/-- Definitional formula for `iteratedRestrictedSquareRoot r hr n`. -/
lemma iteratedRestrictedSquareRoot_def {M : Type*} [PseudoMVAlgebra M] (r : M → M)
    (hr : IsSquareRoot r) (n : ℕ) :
    iteratedRestrictedSquareRoot r hr n = fun u ↦
      ⟨r u.val, u.iterate_apply_zero_le.trans (hr.isWeakSquareRoot.le_apply u.val)⟩ := rfl

private lemma iteratedRestrictedSquareRoot_eq_conj {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) :
    iteratedRestrictedSquareRoot r hr n = (iteratedSquareRootImageEquiv hr n) ∘
      r ∘ (iteratedSquareRootImageEquiv hr n).symm := funext fun u ↦
  IteratedSquareRootImage.ext <| by
    dsimp only [Function.comp_apply]
    rw [iteratedRestrictedSquareRoot_apply, iteratedSquareRootImageEquiv_apply,
      iteratedSquareRootImageEquiv_symm_apply, ← Function.iterate_succ_apply r n,
      Function.iterate_succ_apply',
      IteratedSquareRootImage.iterate_apply_pPow_eq_self hr n u.iterate_apply_zero_le]

/-- Range characterization `Set.range (r^[n]) = Set.Icc (r^[n] 0) 1` (Remark 3.17(i)). -/
theorem range_iterate_eq_icc {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (n : ℕ) : Set.range (r^[n]) = Set.Icc (r^[n] 0) 1 := by
  ext y; refine ⟨?_, fun ⟨hy0, _⟩ ↦
    ⟨pPow y (2 ^ n), IteratedSquareRootImage.iterate_apply_pPow_eq_self hr n hy0⟩⟩
  rintro ⟨x, rfl⟩; exact ⟨(hr.isWeakSquareRoot.monotone.iterate n) (zero_le x), le_one _⟩

/-- `iteratedRestrictedSquareRoot r hr n` is a square root on
`IteratedSquareRootImage M r hr n`. -/
theorem isSquareRoot_iteratedRestrictedSquareRoot {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (n : ℕ) :
    IsSquareRoot (iteratedRestrictedSquareRoot r hr n) := by
  rw [iteratedRestrictedSquareRoot_eq_conj hr n]; exact thm_corHome_two hr _

/-- **Remark 3.17(i)**: `M ≃ IteratedSquareRootImage M r hr n`, consecutive images are
isomorphic, `Set.range (r^[n]) = Set.Icc (r^[n] 0) 1`, and `iteratedRestrictedSquareRoot r hr n`
is a square root on `IteratedSquareRootImage M r hr n`. -/
theorem rmk_intv5_i {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) (n : ℕ) :
    Nonempty (PseudoMVEquiv M (IteratedSquareRootImage M r hr n)) ∧
      Nonempty (PseudoMVEquiv (IteratedSquareRootImage M r hr n)
        (IteratedSquareRootImage M r hr (n + 1))) ∧
      Set.range (r^[n]) = Set.Icc (r^[n] 0) 1 ∧
      IsSquareRoot (iteratedRestrictedSquareRoot r hr n) :=
  ⟨⟨iteratedSquareRootImageEquiv hr n⟩, ⟨iteratedSquareRootImageStepEquiv hr n⟩,
    range_iterate_eq_icc hr n, isSquareRoot_iteratedRestrictedSquareRoot hr n⟩

/-- **Remark 3.17(ii)(a)**: if `M` is Boolean, then `r = id` and `Set.range r = Set.univ`. -/
theorem rmk_intv5_ii_a {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (hbool : ∀ x : M, IsBooleanElement x) : r = id ∧ Set.range r = Set.univ :=
  have hid : r = id := (hr.boolean_tfae.out 3 2).mp hbool; ⟨hid, hid ▸ Set.range_id⟩

end RemarkIntv5
attribute [local simp] IteratedSquareRootImage.iterate_apply_zero_le

section StrictSquareRootsAndPropositionStrictPro

/-- **Definition 4.1**: a square root `r : M → M` is *strict* if `r 0 = pNegL (r 0)`. -/
theorem defn_3_7 {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    IsStrictSquareRoot r ↔ IsSquareRoot r ∧ r 0 = pNegL (r 0) := isStrictSquareRoot_iff r

/-- Right-negation characterization (`L975`): `r` is strict iff `r 0 = pNegR (r 0)`. -/
theorem strictSquareRoot_iff_apply_zero_eq_pNegR {M : Type*} [PseudoMVAlgebra M] (r : M → M) :
    IsStrictSquareRoot r ↔ IsSquareRoot r ∧ r 0 = pNegR (r 0) := isStrictSquareRoot_iff_pNegR r

/-- Homomorphism preservation (`L980–981`): if `f` preserves square roots from strict `r₁` to
a square root `r₂`, then `r₂` is strict. -/
theorem isStrictSquareRoot_of_preservesSquareRoots {M₁ M₂ : Type*} [PseudoMVAlgebra M₁]
    [PseudoMVAlgebra M₂] (f : PseudoMVHom M₁ M₂) {r₁ : M₁ → M₁} {r₂ : M₂ → M₂}
    (hf : PreservesSquareRoots f r₁ r₂) (hs₁ : IsStrictSquareRoot r₁) (hr₂ : IsSquareRoot r₂) :
    IsStrictSquareRoot r₂ := by
  have hpres := (preservesSquareRoots_iff f r₁ r₂).mp hf; refine ⟨hr₂, ?_⟩
  conv_lhs => rw [← map_zero f, ← hpres 0, hs₁.apply_zero_eq_pNegL, map_pNegL, hpres 0, map_zero]

/-- **Remark 3.17(ii)(b)**: if `s` is strict, then `restrictedSquareRoot s _` is strict. -/
theorem rmk_intv5_ii_b {M : Type*} [PseudoMVAlgebra M] {s : M → M} (hs : IsStrictSquareRoot s) :
    IsStrictSquareRoot (restrictedSquareRoot s hs.isSquareRoot) :=
  isStrictSquareRoot_of_preservesSquareRoots (squareRootImageEquiv hs.isSquareRoot).toPseudoMVHom
    ((preservesSquareRoots_iff _ _ _).mpr fun _ ↦ SquareRootImage.ext rfl)
    hs (thm_intv1 hs.isSquareRoot).2.2.2

/-- Iterated version of Remark 3.17(ii)(b): `iteratedRestrictedSquareRoot s _ n` is strict. -/
theorem isStrictSquareRoot_iteratedRestrictedSquareRoot {M : Type*} [PseudoMVAlgebra M]
    {s : M → M} (hs : IsStrictSquareRoot s) (n : ℕ) :
    IsStrictSquareRoot (iteratedRestrictedSquareRoot s hs.isSquareRoot n) :=
  isStrictSquareRoot_of_preservesSquareRoots
    (iteratedSquareRootImageEquiv hs.isSquareRoot n).toPseudoMVHom
    ((preservesSquareRoots_iff _ _ _).mpr fun x ↦ by
      dsimp; rw [iteratedRestrictedSquareRoot_eq_conj hs.isSquareRoot n]; simp)
    hs (isSquareRoot_iteratedRestrictedSquareRoot hs.isSquareRoot n)

/-- **Proposition 4.2(i)**: `(s x)^- ⊔ (s x)^~ ≤ s 0` and `s 0 + s x = 1 = s x + s 0`. -/
theorem prop_strict_pro_i {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) :
    ∀ x : M, pNegL (s x) ⊔ pNegR (s x) ≤ s 0 ∧ s 0 + s x = 1 ∧ s x + s 0 = 1 := fun x ↦ by
  have hle : s 0 ≤ s x := hs.isWeakSquareRoot.apply_zero_le x
  have h1 : s 0 + s x = 1 := le_antisymm (le_one _) <|
    (pNegL_add_self (s 0)).symm.trans_le <| hs.apply_zero_eq_pNegL ▸ add_mono le_rfl hle
  exact ⟨sup_le (((pNegL_le_pNegL_iff (s 0) (s x)).mpr hle).trans_eq hs.apply_zero_eq_pNegL.symm)
    (((pNegR_le_pNegR_iff (s 0) (s x)).mpr hle).trans_eq hs.apply_zero_eq_pNegR.symm),
    h1, (hs.isSquareRoot.add_apply_zero_comm (s x)).trans h1⟩

/-- **Proposition 4.2(ii)** (holding unconditionally): Boolean elements above `s 0` equal
`1`, `(↓ s 0 ∪ ↑ s 0) ∩ B(M) = {0, 1}`, and `B(M) ∩ Set.range s = {1}`. -/
theorem prop_strict_pro_ii {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) :
    (∀ b : M, IsBooleanElement b → s 0 ≤ b → b = 1) ∧
      {b : M | IsBooleanElement b ∧ (b ≤ s 0 ∨ s 0 ≤ b)} = {0, 1} ∧
      {b : M | IsBooleanElement b} ∩ Set.range s = {1} := by
  have htop (b : M) (hb : IsBooleanElement b) (hle : s 0 ≤ b) : b = 1 :=
    (pNegL_eq_zero_iff b).mp (hs.isWeakSquareRoot.eq_zero_of_isBooleanElement_of_le_apply_zero
      hb.pNegL (((pNegL_le_pNegL_iff (s 0) b).mpr hle).trans_eq hs.apply_zero_eq_pNegL.symm))
  refine ⟨htop, Set.ext fun b ↦ ⟨fun ⟨hb, hcmp⟩ ↦ hcmp.elim
      (fun hle ↦ Or.inl (hs.isWeakSquareRoot.eq_zero_of_isBooleanElement_of_le_apply_zero hb hle))
      (fun hge ↦ Or.inr (htop b hb hge)),
      by rintro (rfl | rfl) <;> [exact ⟨isBooleanElement_zero, Or.inl (zero_le _)⟩;
        exact ⟨isBooleanElement_one, Or.inr (le_one _)⟩]⟩,
    Set.ext fun b ↦
      ⟨by rintro ⟨hb, y, rfl⟩; exact htop (s y) hb (hs.isWeakSquareRoot.apply_zero_le y),
        by rintro rfl; exact ⟨isBooleanElement_one, 1, hs.isWeakSquareRoot.apply_one⟩⟩⟩

/-- **Proposition 4.2(iii)**: `s x → (s x ⊙ s y) = s y = s x ⇝ (s y ⊙ s x)`. -/
theorem prop_strict_pro_iii {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) :
    ∀ x y : M, pImpL (s x) (pMul (s x) (s y)) = s y ∧ pImpR (s x) (pMul (s y) (s x)) = s y := by
  intro x y; have hi := (prop_strict_pro_i hs x).1; refine ⟨?_, ?_⟩
  · conv_lhs => rw [pImpL_def]; rhs; lhs; rw [← pNegR_pNegL_eq (s x)]
    rw [← sup_eq_add_pMul_pNegR]
    exact sup_eq_right.mpr ((le_sup_left.trans hi).trans (hs.isWeakSquareRoot.apply_zero_le y))
  · conv_lhs => rw [pImpR_def]; lhs; rhs; rw [← pNegL_pNegR_eq (s x)]
    rw [← sup_eq_pMul_pNegL_add]
    exact sup_eq_left.mpr ((le_sup_right.trans hi).trans (hs.isWeakSquareRoot.apply_zero_le y))

/-- **Proposition 4.2(iv)**: `s` is standard (`(Sq4)`) and `s 0` commutes with `x`. -/
theorem prop_strict_pro_iv {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) :
    IsStandardSquareRoot s ∧ ∀ x : M, pMul (s 0) x = pMul x (s 0) :=
  ⟨(isStandardSquareRoot_iff s).mpr fun x ↦ (hs.pMul_apply_zero_comm (s x)).symm,
    hs.pMul_apply_zero_comm⟩

/-- **Proposition 4.2(v)–(vi)**: `z := pNegR (s (pNegL x))` satisfies
`IsPartialAddDefined z z`, `z + z = x`, `x ≤ s 0 + z`, and `pMul (s 0 + z) (s 0 + z) = x`. -/
theorem prop_strict_pro_v_vi {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) (x : M) :
    let z := pNegR (s (pNegL x))
    IsPartialAddDefined z z ∧ z + z = x ∧ x ≤ s 0 + z ∧ pMul (s 0 + z) (s 0 + z) = x := by
  intro z
  have hz_le : z ≤ s 0 := ((pNegR_le_pNegR_iff _ _).mpr
    (hs.isWeakSquareRoot.apply_zero_le (pNegL x))).trans_eq hs.apply_zero_eq_pNegR.symm
  have hsx : s 0 + z = s x := hs.isSquareRoot.apply_zero_add_pNegR_apply_pNegL x
  refine ⟨(isPartialAddDefined_iff_le_pNegL z z).mpr
      (hz_le.trans (hs.apply_zero_eq_pNegL.symm ▸ (pNegL_le_pNegL_iff _ _).mpr hz_le)),
    hs.isSquareRoot.add_self_pNegR_apply_pNegL x,
    hsx ▸ hs.isWeakSquareRoot.le_apply x, hsx ▸ hs.isWeakSquareRoot.pMul_self x⟩

/-- Combined statement of **Proposition 4.2 `(i)–(vi)`**. -/
theorem prop_strict_pro {M : Type*} [PseudoMVAlgebra M] {s : M → M} (hs : IsStrictSquareRoot s) :
    (∀ x : M, pNegL (s x) ⊔ pNegR (s x) ≤ s 0 ∧ s 0 + s x = 1 ∧ s x + s 0 = 1) ∧
      ((∀ b : M, IsBooleanElement b → s 0 ≤ b → b = 1) ∧
        {b : M | IsBooleanElement b ∧ (b ≤ s 0 ∨ s 0 ≤ b)} = {0, 1} ∧
        {b : M | IsBooleanElement b} ∩ Set.range s = {1}) ∧
      (∀ x y : M, pImpL (s x) (pMul (s x) (s y)) = s y ∧
        pImpR (s x) (pMul (s y) (s x)) = s y) ∧
      (IsStandardSquareRoot s ∧ ∀ x : M, pMul (s 0) x = pMul x (s 0)) ∧
      (∀ x : M, let z := pNegR (s (pNegL x))
        IsPartialAddDefined z z ∧ z + z = x ∧ x ≤ s 0 + z ∧ pMul (s 0 + z) (s 0 + z) = x) :=
  ⟨prop_strict_pro_i hs, prop_strict_pro_ii hs, prop_strict_pro_iii hs,
    prop_strict_pro_iv hs, prop_strict_pro_v_vi hs⟩

end StrictSquareRootsAndPropositionStrictPro

section Theorem310AndCorollaries

private def prodSwapEquiv {A B : Type*} [PseudoMVAlgebra A] [PseudoMVAlgebra B] :
    PseudoMVEquiv (A × B) (B × A) :=
  { toFun := Prod.swap, invFun := Prod.swap, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_pNegL' := fun _ ↦ rfl, map_pNegR' := fun _ ↦ rfl }

private def equivIntervalZeroOfProd {M M₁ M₂ : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra M₁]
    [PseudoMVAlgebra M₂] (e : PseudoMVEquiv M (M₁ × M₂)) (u : M) (hu : e u = (1, 0)) :
    PseudoMVEquiv (IntervalZero M u) M₁ where
  toFun x := (e x.val).1
  invFun a := ⟨e.symm (a, 0), e.map_le_map_iff.mp
    (by rw [e.apply_symm_apply, hu]; exact ⟨le_one a, le_rfl⟩)⟩
  left_inv x := IntervalZero.ext <| by
    have hp : ((e x.val).1, (0 : M₂)) = e x.val := Prod.ext rfl <|
      (le_antisymm (by simpa [hu] using (OrderHomClass.mono e x.val_le).2) (zero_le _)).symm
    dsimp only; rw [hp, e.symm_apply_apply]
  right_inv _ := by simp
  map_add' _ _ := by
    rw [IntervalZero.val_add, map_inf, map_add, hu]; exact inf_eq_left.mpr (le_one _)
  map_pNegL' _ := by rw [IntervalZero.val_pNegL, map_pMul, map_pNegL, hu]; simp [one_pMul]
  map_pNegR' _ := by rw [IntervalZero.val_pNegR, map_pMul, map_pNegR, hu]; simp [pMul_one]

private lemma prod_factor_boolean_part {M A B : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra A]
    [PseudoMVAlgebra B] {r : M → M} (hr : IsSquareRoot r) (hA : ∀ x : A, IsBooleanElement x)
    (hB : HasStrictSquareRoot B) (φ : PseudoMVEquiv M (A × B)) :
    φ (booleanSquareRootPart r) = (1, 0) := by
  obtain ⟨sB, hsB⟩ := hB
  have hconj : r = φ.symm ∘ Prod.map id sB ∘ φ := hr.eq_of_isSquareRoot (thm_corHome_two
    (Prod.isSquareRoot_prod_iff.mpr ⟨isSquareRoot_id_iff_forall_isBooleanElement.mpr hA,
      hsB.isSquareRoot⟩) φ.symm)
  have h0 : φ (r 0) = (0, sB 0) := by simp [hconj]; rfl
  rw [booleanSquareRootPart_def, map_pMul, map_pNegL, h0]
  exact Prod.ext (by simp) hsB.booleanSquareRootPart_eq_zero

/-- Factor uniqueness in **Theorem 4.3** up to `PseudoMVEquiv`. -/
theorem thm_3_10_uniqueness {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    {M₁ M₂ M₁' M₂' : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    [PseudoMVAlgebra M₁'] [PseudoMVAlgebra M₂'] (hb1 : ∀ x : M₁, IsBooleanElement x)
    (hs2 : HasStrictSquareRoot M₂) (e : PseudoMVEquiv M (M₁ × M₂))
    (hb1' : ∀ x : M₁', IsBooleanElement x) (hs2' : HasStrictSquareRoot M₂')
    (e' : PseudoMVEquiv M (M₁' × M₂')) :
    Nonempty (PseudoMVEquiv M₁ M₁') ∧ Nonempty (PseudoMVEquiv M₂ M₂') :=
  let u := booleanSquareRootPart r
  let hu := prod_factor_boolean_part hr hb1 hs2 e
  let hu' := prod_factor_boolean_part hr hb1' hs2' e'
  ⟨⟨(equivIntervalZeroOfProd e u hu).symm.trans (equivIntervalZeroOfProd e' u hu')⟩,
    ⟨(equivIntervalZeroOfProd (e.trans prodSwapEquiv) (pNegL u) (by
        change Prod.swap (e (pNegL u)) = (1, 0); rw [map_pNegL, hu]; ext <;> simp)).symm.trans
      (equivIntervalZeroOfProd (e'.trans prodSwapEquiv) (pNegL u) (by
        change Prod.swap (e' (pNegL u)) = (1, 0); rw [map_pNegL, hu']; ext <;> simp))⟩⟩

/-- **Theorem 4.3** (exhaustive form valid for all `M : Type u`): Boolean, strict, or unique
product `M₁ × M₂` with `M₁` nontrivial Boolean and `M₂` nontrivial strict. -/
theorem thm_3_10_exhaustive {M : Type u} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    ((∀ x : M, IsBooleanElement x) ∨ IsStrictSquareRoot r ∨
      ∃ (M₁ M₂ : Type u) (_ : PseudoMVAlgebra M₁) (_ : PseudoMVAlgebra M₂),
        Nontrivial M₁ ∧ Nontrivial M₂ ∧ (∀ x : M₁, IsBooleanElement x) ∧
          HasStrictSquareRoot M₂ ∧ Nonempty (PseudoMVEquiv M (M₁ × M₂))) ∧
      (∀ {M₁ M₂ M₁' M₂' : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
        [PseudoMVAlgebra M₁'] [PseudoMVAlgebra M₂'],
        (∀ x : M₁, IsBooleanElement x) → HasStrictSquareRoot M₂ →
        Nonempty (PseudoMVEquiv M (M₁ × M₂)) → (∀ x : M₁', IsBooleanElement x) →
        HasStrictSquareRoot M₂' → Nonempty (PseudoMVEquiv M (M₁' × M₂')) →
        Nonempty (PseudoMVEquiv M₁ M₁') ∧ Nonempty (PseudoMVEquiv M₂ M₂')) := by
  refine ⟨?_, fun hb1 hs2 ⟨e⟩ hb1' hs2' ⟨e'⟩ ↦ thm_3_10_uniqueness hr hb1 hs2 e hb1' hs2' e'⟩
  by_cases h1 : booleanSquareRootPart r = 1
  · exact Or.inl ((hr.boolean_tfae.out 4 3).mp h1)
  · by_cases h0 : booleanSquareRootPart r = 0
    · exact Or.inr (Or.inl (hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr h0))
    · let u := booleanSquareRootPart r
      exact Or.inr (Or.inr ⟨IntervalZero M u, IntervalZero M (pNegL u), inferInstance,
        inferInstance, ⟨⟨0, 1, fun h ↦ h0 (congrArg IntervalZero.val h).symm⟩⟩,
        ⟨⟨0, 1, fun h ↦ h1 ((pNegL_eq_zero_iff u).mp (congrArg IntervalZero.val h).symm)⟩⟩,
        hr.isBooleanElement_intervalZero_booleanSquareRootPart,
        ⟨strictSquareRootIntervalMap r, hr.isStrictSquareRoot_strictSquareRootIntervalMap⟩,
        ⟨hr.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv⟩⟩)

private lemma not_boolean_and_strict {N : Type*} [PseudoMVAlgebra N] [Nontrivial N] {s : N → N}
    (hb : ∀ z : N, IsBooleanElement z) (hs : IsStrictSquareRoot s) : False := by
  have hid : s = id := (hs.isSquareRoot.boolean_tfae.out 3 2).mp hb
  have h0 := hs.apply_zero_eq_pNegL; rw [hid, id_eq, pNegL_zero] at h0
  exact nontrivial_iff_one_ne_zero.mp inferInstance h0.symm

/-- **Theorem 4.3** (under `[Nontrivial M]`): *exactly one* of (i) Boolean, (ii) strict, or
(iii) unique nontrivial Boolean × strict product holds. -/
theorem thm_3_10 {M : Type u} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M}
    (hr : IsSquareRoot r) :
    let P1 := ∀ x : M, IsBooleanElement x
    let P2 := IsStrictSquareRoot r
    let P3 := ∃ (M₁ M₂ : Type u) (_ : PseudoMVAlgebra M₁) (_ : PseudoMVAlgebra M₂),
      Nontrivial M₁ ∧ Nontrivial M₂ ∧ (∀ x : M₁, IsBooleanElement x) ∧
        HasStrictSquareRoot M₂ ∧ Nonempty (PseudoMVEquiv M (M₁ × M₂))
    ((P1 ∧ ¬ P2 ∧ ¬ P3) ∨ (¬ P1 ∧ P2 ∧ ¬ P3) ∨ (¬ P1 ∧ ¬ P2 ∧ P3)) ∧
      (∀ {M₁ M₂ M₁' M₂' : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
        [PseudoMVAlgebra M₁'] [PseudoMVAlgebra M₂'],
        (∀ x : M₁, IsBooleanElement x) → HasStrictSquareRoot M₂ →
        Nonempty (PseudoMVEquiv M (M₁ × M₂)) → (∀ x : M₁', IsBooleanElement x) →
        HasStrictSquareRoot M₂' → Nonempty (PseudoMVEquiv M (M₁' × M₂')) →
        Nonempty (PseudoMVEquiv M₁ M₁') ∧ Nonempty (PseudoMVEquiv M₂ M₂')) := by
  intro P1 P2 P3; have hex := thm_3_10_exhaustive hr
  have h12 : ¬ (P1 ∧ P2) := fun ⟨h1, h2⟩ ↦ not_boolean_and_strict h1 h2
  have h13 : ¬ (P1 ∧ P3) := by
    rintro ⟨h1, M₁, M₂, _, _, _, hnt2, _, ⟨s₂, hs₂⟩, ⟨e⟩⟩
    exact @not_boolean_and_strict M₂ _ hnt2 s₂ (fun y ↦ (isBooleanElement_iff y).mpr <| by
      have hp := (h1 (e.symm (0, y))).map e; rw [e.apply_symm_apply, isBooleanElement_iff] at hp
      exact congrArg Prod.snd hp) hs₂
  have h23 : ¬ (P2 ∧ P3) := by
    rintro ⟨h2, _, _, _, _, hnt1, _, hb1, hs2, ⟨e⟩⟩
    have hu := prod_factor_boolean_part hr hb1 hs2 e
    rw [h2.booleanSquareRootPart_eq_zero, map_zero] at hu
    exact nontrivial_iff_one_ne_zero.mp hnt1 (congrArg Prod.fst hu).symm
  refine ⟨?_, hex.2⟩
  rcases hex.1 with h1 | h2 | h3
  · exact Or.inl ⟨h1, fun h2 ↦ h12 ⟨h1, h2⟩, fun h3 ↦ h13 ⟨h1, h3⟩⟩
  · exact Or.inr (Or.inl ⟨fun h1 ↦ h12 ⟨h1, h2⟩, h2, fun h3 ↦ h23 ⟨h2, h3⟩⟩)
  · exact Or.inr (Or.inr ⟨fun h1 ↦ h13 ⟨h1, h3⟩, fun h2 ↦ h23 ⟨h2, h3⟩, h3⟩)

/-- Exclusivity fails for subsingletons: on `PUnit`, `id` is both Boolean and strict. -/
theorem not_thm_3_10_exclusive_of_subsingleton :
    let _ : PseudoMVAlgebra PUnit.{1} := BooleanAlgebra.toPseudoMVAlgebra PUnit.{1}
    IsSquareRoot (id : PUnit.{1} → PUnit.{1}) ∧ (∀ x : PUnit.{1}, IsBooleanElement x) ∧
      IsStrictSquareRoot (id : PUnit.{1} → PUnit.{1}) := by
  let _ : PseudoMVAlgebra PUnit.{1} := BooleanAlgebra.toPseudoMVAlgebra PUnit.{1}
  have hid : IsSquareRoot (id : PUnit.{1} → PUnit.{1}) := BooleanAlgebra.isSquareRoot_id
  exact ⟨hid, isSquareRoot_id_iff_forall_isBooleanElement.mp hid, ⟨hid, Subsingleton.elim _ _⟩⟩

/-- Exclusivity fails without factor nontriviality in `(iii)`: `Bool ≃ Bool × PUnit`. -/
theorem not_thm_3_10_exclusive_without_nontrivial_factors :
    let _ : PseudoMVAlgebra Bool := BooleanAlgebra.toPseudoMVAlgebra Bool
    let _ : PseudoMVAlgebra PUnit.{1} := BooleanAlgebra.toPseudoMVAlgebra PUnit.{1}
    IsSquareRoot (id : Bool → Bool) ∧ (∀ x : Bool, IsBooleanElement x) ∧
      (∃ (M₁ M₂ : Type) (_ : PseudoMVAlgebra M₁) (_ : PseudoMVAlgebra M₂),
        (∀ x : M₁, IsBooleanElement x) ∧ HasStrictSquareRoot M₂ ∧
        Nonempty (PseudoMVEquiv Bool (M₁ × M₂))) := by
  let _ : PseudoMVAlgebra Bool := BooleanAlgebra.toPseudoMVAlgebra Bool
  let _ : PseudoMVAlgebra PUnit.{1} := BooleanAlgebra.toPseudoMVAlgebra PUnit.{1}
  have hidB : IsSquareRoot (id : Bool → Bool) := BooleanAlgebra.isSquareRoot_id (B := Bool)
  let e : PseudoMVEquiv Bool (Bool × PUnit.{1}) :=
    { toFun := fun b ↦ (b, PUnit.unit), invFun := Prod.fst, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_pNegL' := fun _ ↦ rfl, map_pNegR' := fun _ ↦ rfl }
  exact ⟨hidB, isSquareRoot_id_iff_forall_isBooleanElement.mp hidB,
    ⟨Bool, PUnit.{1}, _, _, isSquareRoot_id_iff_forall_isBooleanElement.mp hidB,
      ⟨id, ⟨BooleanAlgebra.isSquareRoot_id, Subsingleton.elim _ _⟩⟩, ⟨e⟩⟩⟩

/-- **Remark 3.17(ii)(c)** (factor-parameterized form): `IteratedSquareRootImage M r hr n`
decomposes as `M₁ₙ × M₂ₙ` isomorphic to the Theorem 4.3 factors `M₁, M₂` of `M`. -/
theorem rmk_intv5_ii_c_of_factors {M : Type u} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (hr0 : r 0 ≠ 0) (hns : ¬ IsStrictSquareRoot r)
    {M₁ M₂ : Type u} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    (hb1 : ∀ x : M₁, IsBooleanElement x) (hs2 : HasStrictSquareRoot M₂)
    (eM : PseudoMVEquiv M (M₁ × M₂)) (n : ℕ) :
    ∃ (M₁ₙ M₂ₙ : Type u) (_ : PseudoMVAlgebra M₁ₙ) (_ : PseudoMVAlgebra M₂ₙ),
      Nontrivial M₁ₙ ∧ Nontrivial M₂ₙ ∧ (∀ x : M₁ₙ, IsBooleanElement x) ∧
        HasStrictSquareRoot M₂ₙ ∧
        Nonempty (PseudoMVEquiv (IteratedSquareRootImage M r hr n) (M₁ₙ × M₂ₙ)) ∧
        Nonempty (PseudoMVEquiv M₁ M₁ₙ) ∧ Nonempty (PseudoMVEquiv M₂ M₂ₙ) := by
  let e_n : PseudoMVEquiv M (IteratedSquareRootImage M r hr n) := iteratedSquareRootImageEquiv hr n
  have hnt : Nontrivial (IteratedSquareRootImage M r hr n) :=
    ⟨⟨e_n (r 0), e_n 0, e_n.injective.ne hr0⟩⟩
  let r_n := iteratedRestrictedSquareRoot r hr n
  have hnb : ¬ ∀ u, IsBooleanElement u := fun h ↦ hr0 ((thm_3_5 hr).mp fun x ↦ by
    simpa only [e_n.symm_apply_apply] using (h (e_n x)).map e_n.symm)
  have hns_n : ¬ IsStrictSquareRoot r_n := fun hs_n ↦
    hns (isStrictSquareRoot_of_preservesSquareRoots e_n.symm.toPseudoMVHom
      ((preservesSquareRoots_iff _ _ _).mpr fun u ↦ by
        dsimp [r_n]; rw [iteratedRestrictedSquareRoot_eq_conj hr n]; simp [e_n]) hs_n hr)
  obtain ⟨hdisj, huniq⟩ :=
    @thm_3_10 _ _ hnt r_n (isSquareRoot_iteratedRestrictedSquareRoot hr n)
  rcases hdisj with ⟨hb, _⟩ | ⟨_, hs, _⟩ |
      ⟨_, _, ⟨M₁ₙ, M₂ₙ, i1, i2, nt1, nt2, hb1n, hs2n, ⟨e_prod⟩⟩⟩
  · exact absurd hb hnb
  · exact absurd hs hns_n
  · obtain ⟨⟨e1⟩, ⟨e2⟩⟩ :=
      huniq (M₁ := M₁) (M₂ := M₂) hb1 hs2 ⟨e_n.symm.trans eM⟩ hb1n hs2n ⟨e_prod⟩
    exact ⟨M₁ₙ, M₂ₙ, i1, i2, nt1, nt2, hb1n, hs2n, ⟨e_prod⟩, ⟨e1⟩, ⟨e2⟩⟩

/-- **Remark 3.17(ii)(c)**: if `r 0 ≠ 0` and `¬ IsStrictSquareRoot r`, `M` decomposes into
`M₁ × M₂` and every `IteratedSquareRootImage M r hr n` decomposes as `M₁ₙ × M₂ₙ`. -/
theorem rmk_intv5_ii_c {M : Type u} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (hr0 : r 0 ≠ 0) (hns : ¬ IsStrictSquareRoot r) :
    ∃ (M₁ M₂ : Type u) (_ : PseudoMVAlgebra M₁) (_ : PseudoMVAlgebra M₂),
      Nontrivial M₁ ∧ Nontrivial M₂ ∧ (∀ x : M₁, IsBooleanElement x) ∧
        HasStrictSquareRoot M₂ ∧ Nonempty (PseudoMVEquiv M (M₁ × M₂)) ∧
        ∀ n : ℕ, ∃ (M₁ₙ M₂ₙ : Type u) (_ : PseudoMVAlgebra M₁ₙ) (_ : PseudoMVAlgebra M₂ₙ),
          Nontrivial M₁ₙ ∧ Nontrivial M₂ₙ ∧ (∀ x : M₁ₙ, IsBooleanElement x) ∧
            HasStrictSquareRoot M₂ₙ ∧
            Nonempty (PseudoMVEquiv (IteratedSquareRootImage M r hr n) (M₁ₙ × M₂ₙ)) ∧
            Nonempty (PseudoMVEquiv M₁ M₁ₙ) ∧ Nonempty (PseudoMVEquiv M₂ M₂ₙ) := by
  have hnt : Nontrivial M := ⟨⟨r 0, 0, hr0⟩⟩
  rcases (@thm_3_10 M _ hnt r hr).1 with ⟨hb, _⟩ | ⟨_, hs, _⟩ |
      ⟨_, _, ⟨M₁, M₂, i1, i2, nt1, nt2, hb1, hs2, ⟨eM⟩⟩⟩
  · exact absurd ((thm_3_5 hr).mp hb) hr0
  · exact absurd hs hns
  · exact ⟨M₁, M₂, i1, i2, nt1, nt2, hb1, hs2, ⟨eM⟩,
      fun n ↦ rmk_intv5_ii_c_of_factors hr hr0 hns hb1 hs2 eM n⟩

/-- **Corollary 4.4(i)**: if `M` is neither Boolean nor strict, there exists a proper
normal ideal `I` of `M` such that `I.Quotient` admits a strict square root. -/
theorem cor_proper_pmv_i {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (hnb : ¬ ∀ x : M, IsBooleanElement x) (hns : ¬ IsStrictSquareRoot r) :
    ∃ (I : PseudoMVIdeal M) (_ : I.IsNormalClass),
      I.IsNormal ∧ I.IsProper ∧ HasStrictSquareRoot I.Quotient := by
  rcases (thm_3_10_exhaustive hr).1 with hb | hs | ⟨M₁, M₂, _, _, _, _, _, hs₂, ⟨e⟩⟩
  · exact absurd hb hnb
  · exact absurd hs hns
  · let φ : PseudoMVHom M M₂ := (PseudoMVHom.snd M₁ M₂).comp e.toPseudoMVHom
    let ψ : PseudoMVHom φ.ker.Quotient M₂ := φ.ker.quotientLift φ le_rfl
    have hψ : Function.Bijective ψ :=
      ⟨ψ.injective_iff_ker_eq_bot.mpr <| eq_bot_iff.mpr fun q hq ↦ by
        induction q using PseudoMVIdeal.quotient_induction_on with | _ x =>
          simpa [ψ, PseudoMVHom.mem_ker, PseudoMVIdeal.mem_bot,
            PseudoMVIdeal.quotientMk_eq_zero_iff] using hq,
       fun y ↦ let ⟨x, hx⟩ := (Prod.snd_surjective.comp e.surjective) y
         ⟨_, (φ.ker.quotientLift_quotientMk φ le_rfl x).trans hx⟩⟩
    let eqv := PseudoMVEquiv.ofBijective ψ hψ
    exact ⟨φ.ker, inferInstance, φ.isNormal_ker,
      φ.ker.nontrivial_quotient_iff_isProper.mp (Equiv.nontrivial eqv.toEquiv),
      eqv.hasStrictSquareRoot_iff.mpr hs₂⟩

/-- **Corollary 4.4(ii)**: for any normal ideal `I` with strict quotient `I.Quotient`,
`[0, (r 0)^- ⊙ (r 0)^-] ⊆ I`. -/
theorem cor_proper_pmv_ii {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (I : PseudoMVIdeal M) [I.IsNormalClass] (hI : HasStrictSquareRoot I.Quotient) :
    Set.Icc 0 (pMul (pNegL (r 0)) (pNegL (r 0))) ⊆ (I : Set M) := by
  let rI := descendSquareRootMap r I.quotientMkHom_surjective
  have hrI := cor_corHom_i I hr; obtain ⟨sI, hsI⟩ := hI
  have hsI_strict : IsStrictSquareRoot rI := by
    dsimp [rI]; rwa [hrI.1.eq_of_isSquareRoot hsI.isSquareRoot]
  have hu_mem : pMul (pNegL (r 0)) (pNegL (r 0)) ∈ I := by
    rw [← I.quotientMk_eq_zero_iff, I.quotientMk_pMul, I.quotientMk_pNegL,
      show I.quotientMk (r 0) = rI 0 from by dsimp only [rI]; rw [← I.quotientMk_zero, hrI.2 0],
      ← hsI_strict.apply_zero_eq_pNegL, hrI.1.pMul_self]
  exact fun x ⟨_, hx⟩ ↦ I.mem_of_le hx hu_mem

/-- Combined statement of **Corollary 4.4 `(i)–(ii)`**. -/
theorem cor_proper_pmv {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    ((¬ ∀ x : M, IsBooleanElement x) → ¬ IsStrictSquareRoot r →
      ∃ (I : PseudoMVIdeal M) (_ : I.IsNormalClass),
        I.IsNormal ∧ I.IsProper ∧ HasStrictSquareRoot I.Quotient) ∧
      (∀ (I : PseudoMVIdeal M) [I.IsNormalClass], HasStrictSquareRoot I.Quotient →
        Set.Icc 0 (pMul (pNegL (r 0)) (pNegL (r 0))) ⊆ (I : Set M)) :=
  ⟨fun hnb hns ↦ cor_proper_pmv_i hr hnb hns, fun I _ hI ↦ cor_proper_pmv_ii hr I hI⟩

/-- **Corollary 4.5**: any directly indecomposable pseudo MV-algebra `M` with a square root
`r` and `Cardinal.mk M ≠ 2` is strict. -/
theorem cor_dipmvsq {M : Type u} [PseudoMVAlgebra M] (hdi : IsDirectlyIndecomposable M)
    {r : M → M} (hr : IsSquareRoot r) (hcard : Cardinal.mk M ≠ 2) : IsStrictSquareRoot r := by
  have hbool01 := (isDirectlyIndecomposable_iff_forall_isBooleanElement M).mp hdi
  rcases hbool01 (booleanSquareRootPart r) hr.isBooleanElement_booleanSquareRootPart with h0 | h1
  · exact hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr h0
  · by_cases hnt : Nontrivial M
    · have h10 : (1 : M) ≠ 0 := nontrivial_iff_one_ne_zero.mp hnt
      have hall : ∀ x : M, IsBooleanElement x := (hr.boolean_tfae.out 4 3).mp h1
      have h01 : ∀ x : M, x = 0 ∨ x = 1 := fun x ↦ hbool01 x (hall x)
      classical
      let e : M ≃ Bool :=
        { toFun := fun x ↦ decide (x ≠ 0), invFun := fun b ↦ if b then 1 else 0
          left_inv := fun x ↦ by rcases h01 x with rfl | rfl <;> simp [h10]
          right_inv := fun b ↦ by cases b <;> simp [h10] }
      exact absurd ((Cardinal.mk_congr (e.trans Equiv.ulift.symm)).trans <| by simp) hcard
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact ⟨hr, Subsingleton.elim _ _⟩

end Theorem310AndCorollaries

section Remark315AndOpenProblem1

/-- **Remark 4.6** (part 1): `boolRootClass.{w}` is an equational variety. -/
theorem boolRootClass_isEquationalVariety : IsEquationalVariety boolRootClass.{w} :=
  isEquationalVariety_modelsFinEquations boolRootEquations

/-- **Remark 4.6** (part 2): `pmvStrictSQClass.{w}` is an equational variety. -/
theorem pmvStrictSQClass_isEquationalVariety : IsEquationalVariety pmvStrictSQClass.{w} :=
  isEquationalVariety_modelsFinEquations pmvRootStrictSQEquations

/-- **Remark 4.6** (part 3): `classHSP (boolRootClass.{w} ∪ pmvStrictSQClass.{w})` equals
`pmvSQClass.{w}`. -/
theorem classHSP_boolRootClass_union_pmvStrictSQClass :
    classHSP (boolRootClass.{w} ∪ pmvStrictSQClass.{w}) = pmvSQClass.{w} := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [pmvSQClass_def]; refine classHSP_subset_modelsFinEquations ?_
    rintro A (hA | hA) <;> exact modelsFinEquations_anti (Set.subset_insert _ _) hA
  · rintro ⟨M, str⟩ hA; obtain ⟨inst, r, hr, hstr⟩ := mem_pmvSQClass_iff.mp hA
    rw [← congrArg (fun s ↦ (⟨M, s⟩ : Bundled.{w} pmvRootLanguage.Structure)) hstr]
    rcases (thm_3_10_exhaustive (M := M) hr).1 with hbool | hstrict |
        ⟨M₁, M₂, inst₁, inst₂, _, _, hb1, ⟨s₂, hs₂⟩, ⟨e⟩⟩
    · have hid : r = id := (hr.boolean_tfae.out 3 2).mp hbool
      rw [hid]; exact subset_classHSP _ (Or.inl (mem_boolRootClass_iff.mpr ⟨inst, hbool, rfl⟩))
    · exact subset_classHSP _ (Or.inr (mem_pmvStrictSQClass_iff.mpr ⟨inst, r, hstrict, rfl⟩))
    · let fam : ULift.{w} Bool → Bundled.{w} pmvRootLanguage.Structure
        | ⟨true⟩ => @pmvRootBundledOfPseudoMV M₁ inst₁ id
        | ⟨false⟩ => @pmvRootBundledOfPseudoMV M₂ inst₂ s₂
      have hfam : ∀ i : ULift.{w} Bool, fam i ∈ boolRootClass.{w} ∪ pmvStrictSQClass.{w}
        | ⟨true⟩ => Or.inl (mem_boolRootClass_iff.mpr ⟨inst₁, hb1, rfl⟩)
        | ⟨false⟩ => Or.inr (mem_pmvStrictSQClass_iff.mpr ⟨inst₂, s₂, hs₂, rfl⟩)
      have hr_conj : r = e.symm ∘ Prod.map id s₂ ∘ e := hr.eq_of_isSquareRoot (thm_corHome_two
        (Prod.isSquareRoot_prod_iff.mpr
          ⟨isSquareRoot_id_iff_forall_isBooleanElement.mpr hb1, hs₂.isSquareRoot⟩) e.symm)
      let P : Bundled.{w} pmvRootLanguage.Structure :=
        Bundled.of (c := pmvRootLanguage.Structure) (∀ i : ULift.{w} Bool, fam i)
      let eP : P ≃[pmvRootLanguage] @pmvRootBundledOfPseudoMV M inst r :=
        { toFun := fun g ↦ e.symm (g ⟨true⟩, g ⟨false⟩)
          invFun := fun x i ↦ match i with | ⟨true⟩ => (e x).1 | ⟨false⟩ => (e x).2
          left_inv := fun g ↦ funext fun ⟨b⟩ ↦ by cases b <;> simp [e.apply_symm_apply]
          right_inv := fun x ↦ e.symm_apply_apply x
          map_fun' := fun {n} f v ↦ by
            let p (k : Fin n) : M₁ × M₂ := (v k ⟨true⟩, v k ⟨false⟩)
            cases f with
            | add => exact map_add e.symm (p 0) (p 1)
            | pNegL => exact map_pNegL e.symm (p 0)
            | pNegR => exact map_pNegR e.symm (p 0)
            | zero => exact map_zero e.symm
            | one => exact map_one e.symm
            | root =>
              change e.symm (id (p 0).1, s₂ (p 0).2) = r (e.symm (p 0))
              simpa [Prod.map, e.apply_symm_apply] using (congrFun hr_conj (e.symm (p 0))).symm
          map_rel' := fun {_} rel _ ↦ Empty.elim rel }
      exact mem_classHSP_of_equiv (subset_classH _ (subset_classS _ (pi_mem_classP hfam))) eP

/-- Combined statement of **Remark 4.6**. -/
theorem rmk_3_15 :
    IsEquationalVariety boolRootClass.{w} ∧ IsEquationalVariety pmvStrictSQClass.{w} ∧
      classHSP (boolRootClass.{w} ∪ pmvStrictSQClass.{w}) = pmvSQClass.{w} :=
  ⟨boolRootClass_isEquationalVariety, pmvStrictSQClass_isEquationalVariety,
    classHSP_boolRootClass_union_pmvStrictSQClass⟩

/-- `pmvSubmulSQClass.{w}` is an equational variety in `pmvRootLanguage`. -/
theorem pmvSubmulSQClass_isEquationalVariety : IsEquationalVariety pmvSubmulSQClass.{w} :=
  isEquationalVariety_modelsFinEquations pmvRootSubmulSQEquations

/-- **Open Problem 4.7**: `pmvSubmulSQClass.{w}` is strictly contained in `pmvSQClass.{w}`,
witnessed by `ULift.{w} (UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit)`. -/
theorem pmvSubmulSQClass_ssubset_pmvSQClass : pmvSubmulSQClass.{w} ⊂ pmvSQClass.{w} := by
  refine ⟨modelsFinEquations_anti (Set.subset_insert _ _), fun hsub ↦ ?_⟩
  let H := UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit
  let baseStr := pmvRootStructureOfPseudoMV H HeisenbergLex4Q.squareRoot
  let upStr : pmvRootLanguage.Structure (ULift.{w} H) :=
    { funMap := fun f v ↦ ULift.up (baseStr.funMap f fun i ↦ (v i).down)
      RelMap := fun rel _ ↦ Empty.elim rel }
  let e : @Language.Equiv pmvRootLanguage (ULift.{w} H) H upStr baseStr :=
    { __ := Equiv.ulift, map_fun' := fun {_} _ _ ↦ rfl, map_rel' := fun {_} r _ ↦ Empty.elim r }
  have hASQ : (⟨ULift.{w} H, upStr⟩ : Bundled.{w} pmvRootLanguage.Structure) ∈ pmvSQClass.{w} :=
    fun eq heq ↦ (@Language.Equiv.satisfiesEquation_iff pmvRootLanguage _ _ upStr baseStr e _
      eq.2.1 eq.2.2).mpr <|
      (mem_pmvSQClass_iff (A := pmvRootBundledOfPseudoMV H HeisenbergLex4Q.squareRoot)).mpr
        ⟨UnitIntervalPseudoMV.instPseudoMVAlgebraFact, HeisenbergLex4Q.squareRoot,
          HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot, rfl⟩ eq heq
  obtain ⟨inst', r', _, hsub', hstr'⟩ := mem_pmvSubmulSQClass_iff.mp (hsub hASQ)
  let fn {k} (f : pmvRootLanguage.Functions k) (v : Fin k → ULift.{w} H) :=
    congrArg (fun s : pmvRootLanguage.Structure _ ↦ (s.funMap f v).down) hstr'
  let eqv : @PseudoMVEquiv (ULift.{w} H) H inst' _ :=
    { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun x y ↦ fn PMVRootFunc.add ![x, y]
      map_pNegL' := fun x ↦ fn PMVRootFunc.pNegL ![x]
      map_pNegR' := fun x ↦ fn PMVRootFunc.pNegR ![x] }
  have hr' z : eqv (r' z) = HeisenbergLex4Q.squareRoot (eqv z) := fn PMVRootFunc.root ![z]
  have hmap (a b : ULift.{w} H) : eqv (@pMul _ inst' a b) = pMul (eqv a) (eqv b) :=
    @map_pMul _ _ _ inst' _ _ _ eqv a b
  refine HeisenbergLex4Q.not_forall_pMul_squareRoot_le fun x y ↦ ?_
  have hxy := eqv.map_le_map_iff.mpr (hsub' (ULift.up x) (ULift.up y))
  rwa [hmap, hr', hr', hr', hmap] at hxy

end Remark315AndOpenProblem1

section StronglyAtomless

/-- Every strongly atomless pseudo MV-algebra is representable (`main.tex:1151`). -/
theorem IsStronglyAtomless.isRepresentablePseudoMV {M : Type u} [PseudoMVAlgebra M]
    (h : IsStronglyAtomless M) : IsRepresentablePseudoMV M := by
  rw [isRepresentablePseudoMV_iff, eq_bot_iff]; intro x hx; by_contra hx0
  obtain ⟨P, hP, _⟩ := (isStronglyAtomless_iff M).mp h x hx0
  exact hP ((PseudoMVIdeal.mem_sInf.mp hx) P.1 P.2)

/-- **Proposition 4.8**: every strongly atomless pseudo MV-algebra is atomless. -/
theorem prop_3_16 {M : Type u} [PseudoMVAlgebra M] (h : IsStronglyAtomless M) : IsAtomless M := by
  rw [isAtomless_iff]; intro a ha
  have ha0 : a ≠ 0 := by simpa only [PseudoMVAlgebra.bot_eq_zero] using ha.1
  obtain ⟨P, hPa, hP_notAtom⟩ := (isStronglyAtomless_iff M).mp h a ha0
  refine hP_notAtom ⟨?_, fun q hqa ↦ ?_⟩
  · simpa only [PseudoMVAlgebra.bot_eq_zero] using mt P.1.quotientMk_eq_zero_iff.mp hPa
  · induction q using PseudoMVIdeal.quotient_induction_on with | _ y =>
    have hya : P.1.quotientMk (y ⊓ a) = P.1.quotientMk y := by
      rw [P.1.quotientMk_inf, inf_eq_left.mpr hqa.le]
    rcases lt_or_eq_of_le (inf_le_right : y ⊓ a ≤ a) with hlt | heq
    · have hy0 : y ⊓ a = 0 := by simpa only [PseudoMVAlgebra.bot_eq_zero] using ha.lt_iff.mp hlt
      rw [← hya, hy0, P.1.quotientMk_zero, PseudoMVAlgebra.bot_eq_zero]
    · exact absurd (hya.symm.trans (congrArg P.1.quotientMk heq)) hqa.ne

private lemma isBooleanElement_eq_zero_or_one_of_isPseudoMVChain {L : Type*} [PseudoMVAlgebra L]
    (hL : IsPseudoMVChain L) {b : L} (hb : IsBooleanElement b) : b = 0 ∨ b = 1 := by
  have h0 := (isBooleanElement_iff_inf_pNegL_eq_zero b).mp hb
  rcases (isPseudoMVChain_iff.mp hL).2 b (pNegL b) with h | h
  · exact Or.inl (by rwa [inf_eq_left.mpr h] at h0)
  · exact Or.inr ((pNegL_eq_zero_iff b).mp (by rwa [inf_eq_right.mpr h] at h0))

/-- **Theorem 4.9**: every square root on a strongly atomless pseudo MV-algebra is strict. -/
theorem thm_3_17 {M : Type u} [PseudoMVAlgebra M] (h : IsStronglyAtomless M) {r : M → M}
    (hr : IsSquareRoot r) : IsStrictSquareRoot r := by
  apply hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr; by_contra hu0
  obtain ⟨P, hPu, hP_notAtom⟩ := (isStronglyAtomless_iff M).mp h (booleanSquareRootPart r) hu0
  have hchain : IsPseudoMVChain P.1.Quotient := isPseudoMVChain_primeNormalQuotient P
  have hPu_ne0 : P.1.quotientMk (booleanSquareRootPart r) ≠ 0 :=
    mt P.1.quotientMk_eq_zero_iff.mp hPu
  have hPu_eq1 : P.1.quotientMk (booleanSquareRootPart r) = 1 :=
    (isBooleanElement_eq_zero_or_one_of_isPseudoMVChain hchain
      (hr.isBooleanElement_booleanSquareRootPart.map P.1.quotientMkHom)).resolve_left hPu_ne0
  refine hP_notAtom ⟨by simpa only [PseudoMVAlgebra.bot_eq_zero] using hPu_ne0, fun q hq ↦ ?_⟩
  induction q using PseudoMVIdeal.quotient_induction_on with | _ x =>
  have hq_bool : IsBooleanElement (P.1.quotientMk x) :=
    (by rw [P.1.quotientMk_inf, hPu_eq1, ← top_eq_one, inf_top_eq] :
      P.1.quotientMk (x ⊓ booleanSquareRootPart r) = P.1.quotientMk x) ▸
      (hr.isBooleanElement_of_le_booleanSquareRootPart inf_le_right).map P.1.quotientMkHom
  exact (isBooleanElement_eq_zero_or_one_of_isPseudoMVChain hchain hq_bool).elim
    (fun h0 ↦ h0.trans PseudoMVAlgebra.bot_eq_zero.symm)
    (fun h1 ↦ absurd (h1.trans hPu_eq1.symm) hq.ne)

end StronglyAtomless

end

end Papers.arxiv_2210_09350
