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
# Basic Properties of Square Roots on Pseudo MV-Algebras

Formalizes Section 3.1 of Dvurečenskij and Zahiri, *"Some results on pseudo MV-algebras with
square roots"* (`arXiv:2210.09350v1`), using only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): Definition 3.2 notes
(`isWeakSquareRoot_iff_isSquareRoot_of_add_comm`, `mv_isWeakSquareRoot_iff_isSquareRoot`,
`weakSquareRoot_iterate_monotone`, `weakSquareRoot_iterate_injective`,
`weakSquareRoot_le_iterate`, `weakSquareRoot_pMul_iterate_succ`, `weakSquareRoot_injective`,
`eq_of_isWeakSquareRoot`), all sound parts of Proposition 3.3 `(1)–(15)` (including weak square
root extensions of `(1)–(7)`, the "Moreover" clauses of `(8)` and `(14)`,
`apply_pImpL_of_add_comm`, `apply_pImpR_of_add_comm`, `prop_3_2_9`, `prop_3_2_10_second`,
`prop_3_2_10_third`, `apply_pMul_eq_sup_of_add_comm`, `prop_3_2_11_a`, `prop_3_2_11_a_tfae`,
`prop_3_2_11_b`, `prop_3_2_11_c_image_icc`, `prop_3_2_11_c_range`, `prop_3_2_11_c`),
Proposition 3.4 (`pr_equi_tfae`), the standing witness `heisenbergLex4Q_standing_witness`, and
literal refutations of the four false inequalities in `(8)`, `(10)`, and `(14)`.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra

public section

/-- On any MV-algebra, Höhle's square root axioms match `IsWeakSquareRoot`. -/
theorem mv_isWeakSquareRoot_iff {A : Type*} [MVAlgebra A] (s : A → A) :
    @IsWeakSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) s ↔
      (∀ x : A, MVAlgebra.mvMul (s x) (s x) = x) ∧
        ∀ ⦃x y : A⦄, MVAlgebra.mvLe (MVAlgebra.mvMul y y) x → MVAlgebra.mvLe y (s x) := by
  let _ : PseudoMVAlgebra A := MVAlgebra.toPseudoMVAlgebra A
  have hle (a b : A) : a ≤ b ↔ MVAlgebra.mvLe a b := by
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one, MVAlgebra.mvLe_def]; rfl
  simp [isWeakSquareRoot_iff, MVAlgebra.pMul_toPseudoMVAlgebra, hle]

/-- Coincidence of weak square roots and square roots on any MV-algebra. -/
theorem mv_isWeakSquareRoot_iff_isSquareRoot {A : Type*} [MVAlgebra A] (s : A → A) :
    @IsWeakSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) s ↔
      @IsSquareRoot A (MVAlgebra.toPseudoMVAlgebra A) s :=
  MVAlgebra.isWeakSquareRoot_iff_isSquareRoot s

/-- Coincidence of weak square roots and square roots on any commutative pseudo MV-algebra. -/
theorem isWeakSquareRoot_iff_isSquareRoot_of_add_comm {M : Type*} [PseudoMVAlgebra M]
    (hcomm : ∀ a b : M, a + b = b + a) (r : M → M) : IsWeakSquareRoot r ↔ IsSquareRoot r :=
  PseudoMVAlgebra.isWeakSquareRoot_iff_isSquareRoot_of_add_comm hcomm r

/-- On a degenerate pseudo MV-algebra, `id` is a weak square root. -/
theorem isWeakSquareRoot_id_of_subsingleton {M : Type*} [PseudoMVAlgebra M] [Subsingleton M] :
    IsWeakSquareRoot (id : M → M) :=
  ⟨fun x ↦ Subsingleton.elim _ x, fun {_ _} _ ↦ (Subsingleton.elim _ _).le⟩

/-- On a degenerate pseudo MV-algebra, `id` is a square root. -/
theorem isSquareRoot_id_of_subsingleton {M : Type*} [PseudoMVAlgebra M] [Subsingleton M] :
    IsSquareRoot (id : M → M) :=
  ⟨isWeakSquareRoot_id_of_subsingleton, fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- On a degenerate pseudo MV-algebra, `id` is a standard square root. -/
theorem isStandardSquareRoot_id_of_subsingleton {M : Type*} [PseudoMVAlgebra M] [Subsingleton M] :
    IsStandardSquareRoot (id : M → M) :=
  (isStandardSquareRoot_iff _).mpr fun _ ↦ Subsingleton.elim _ _

/-- On any pseudo MV-algebra satisfying `0 = 1`, `id` is a square root. -/
theorem isSquareRoot_id_of_zero_eq_one {M : Type*} [PseudoMVAlgebra M] (h01 : (0 : M) = 1) :
    IsSquareRoot (id : M → M) :=
  let _ : Subsingleton M := subsingleton_iff_one_eq_zero.mpr h01.symm
  isSquareRoot_id_of_subsingleton

/-- Each iterate `r^[n]` of a weak square root `r` is monotone. -/
theorem weakSquareRoot_iterate_monotone {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (n : ℕ) : Monotone (r^[n]) := hr.monotone.iterate n

/-- Each iterate `r^[n]` of a weak square root `r` is injective. -/
theorem weakSquareRoot_iterate_injective {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (n : ℕ) : Function.Injective (r^[n]) := hr.injective.iterate n

/-- Inflationarity along iterates of a weak square root: `x ≤ r^[n] x`. -/
theorem weakSquareRoot_le_iterate {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (n : ℕ) (x : M) : x ≤ r^[n] x :=
  Nat.rec le_rfl (fun _ ih ↦
    ih.trans (by rw [Function.iterate_succ_apply']; exact hr.le_apply _)) n

/-- Square relation between consecutive iterates: `r^[n + 1] x ⊙ r^[n + 1] x = r^[n] x`. -/
theorem weakSquareRoot_pMul_iterate_succ {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (n : ℕ) (x : M) : pMul (r^[n + 1] x) (r^[n + 1] x) = r^[n] x := by
  rw [Function.iterate_succ_apply', hr.pMul_self]

/-- Every weak square root is injective. -/
theorem weakSquareRoot_injective {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) : Function.Injective r := hr.injective

/-- Any two weak square roots on a pseudo MV-algebra coincide. -/
theorem eq_of_isWeakSquareRoot {M : Type*} [PseudoMVAlgebra M] {r₁ r₂ : M → M}
    (h₁ : IsWeakSquareRoot r₁) (h₂ : IsWeakSquareRoot r₂) : r₁ = r₂ :=
  h₁.eq_of_isWeakSquareRoot h₂

/-- Commutativity under `pMul` descends from weak square roots. -/
theorem pMul_comm_of_pMul_weakSquareRoot_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) {x y : M} (h : pMul (r x) (r y) = pMul (r y) (r x)) :
    pMul x y = pMul y x := by
  have helper (a b : M) (hab : pMul (r a) (r b) = pMul (r b) (r a)) :
      pMul a b = pMul (pMul (r a) (r b)) (pMul (r a) (r b)) := by
    nth_rw 1 [← hr.pMul_self a, ← hr.pMul_self b]
    rw [pMul_assoc (r a), ← pMul_assoc (r a) (r b)]; nth_rw 1 [hab]
    rw [pMul_assoc (r b), ← pMul_assoc (r a)]
  rw [helper x y h, h, ← helper y x h.symm]

section WeakSquareRootProps1To7

variable {M : Type*} [PseudoMVAlgebra M] {r : M → M}

/-- Weak square root basic ordering, unit preservation, and `r 0` bounds. -/
theorem weakSquareRoot_prop_3_2_1 (hr : IsWeakSquareRoot r) (x : M) :
    x ≤ x ⊔ r 0 ∧ x ⊔ r 0 ≤ r x ∧ r 1 = 1 ∧
      pMul (r x) (r 0) ⊔ pMul (r 0) (r x) ≤ x ∧ pMul (r x) x = pMul x (r x) :=
  ⟨le_sup_left, hr.sup_apply_zero_le x, hr.apply_one, hr.pMul_apply_zero_sup_le x,
    hr.pMul_self_comm x⟩

/-- Monotonicity of a weak square root. -/
theorem weakSquareRoot_prop_3_2_2 (hr : IsWeakSquareRoot r) {x y : M} (hxy : x ≤ y) :
    r x ≤ r y := hr.monotone hxy

/-- Meet lower bounds for `r x ⊙ r y` and triviality of Boolean elements below `r 0`. -/
theorem weakSquareRoot_prop_3_2_3 (hr : IsWeakSquareRoot r) (x y : M) :
    x ⊓ y ≤ pMul (r x) (r y) ∧ x ⊓ y ≤ pMul (r y) (r x) ∧
      ∀ a : M, IsBooleanElement a → a ≤ r 0 → a = 0 :=
  ⟨hr.inf_le_pMul x y, hr.inf_le_pMul_swap x y,
    fun _ ha hle ↦ hr.eq_zero_of_isBooleanElement_of_le_apply_zero ha hle⟩

/-- Fourth-power identity for `r (x ⊙ x)` under a weak square root. -/
theorem weakSquareRoot_prop_3_2_4 (hr : IsWeakSquareRoot r) (x : M) :
    x ≤ r (pMul x x) ∧
      pMul (r (pMul x x)) (r (pMul x x)) = pMul (pMul (pMul (r x) (r x)) (r x)) (r x) ∧
        pMul (pMul (pMul (r x) (r x)) (r x)) (r x) = pMul x x :=
  have h4 : pMul (pMul (pMul (r x) (r x)) (r x)) (r x) = pMul x x := by
    rw [pMul_assoc (pMul (r x) (r x)), hr.pMul_self x]
  ⟨hr.le_apply_pMul_self x, (hr.pMul_self (pMul x x)).trans h4.symm, h4⟩

/-- Upper bound `(x ⊓ x^-) ⊔ (x ⊓ x^~) ≤ r 0` for a weak square root. -/
theorem weakSquareRoot_prop_3_2_5 (hr : IsWeakSquareRoot r) (x : M) :
    (x ⊓ pNegL x) ⊔ (x ⊓ pNegR x) ≤ r 0 := hr.inf_pNegL_sup_inf_pNegR_le_apply_zero x

/-- Characterization of Boolean images of a weak square root as fixed points. -/
theorem weakSquareRoot_prop_3_2_6 (hr : IsWeakSquareRoot r) (x : M) :
    IsBooleanElement (r x) ↔ r x = x := hr.isBooleanElement_apply_iff x

/-- Meet preservation for any weak square root. -/
theorem weakSquareRoot_prop_3_2_7 (hr : IsWeakSquareRoot r) (x y : M) :
    r x ⊓ r y = r (x ⊓ y) := (hr.apply_inf x y).symm

/-- Square root basic ordering, unit preservation, and `r 0` bounds. -/
theorem prop_3_2_1 (hr : IsSquareRoot r) (x : M) :
    x ≤ x ⊔ r 0 ∧ x ⊔ r 0 ≤ r x ∧ r 1 = 1 ∧
      pMul (r x) (r 0) ⊔ pMul (r 0) (r x) ≤ x ∧ pMul (r x) x = pMul x (r x) :=
  weakSquareRoot_prop_3_2_1 hr.isWeakSquareRoot x

/-- Monotonicity of a square root. -/
theorem prop_3_2_2 (hr : IsSquareRoot r) {x y : M} (hxy : x ≤ y) : r x ≤ r y :=
  hr.isWeakSquareRoot.monotone hxy

/-- Meet lower bounds and triviality of Boolean elements below `r 0` for a square root. -/
theorem prop_3_2_3 (hr : IsSquareRoot r) (x y : M) :
    x ⊓ y ≤ pMul (r x) (r y) ∧ x ⊓ y ≤ pMul (r y) (r x) ∧
      ∀ a : M, IsBooleanElement a → a ≤ r 0 → a = 0 :=
  weakSquareRoot_prop_3_2_3 hr.isWeakSquareRoot x y

/-- Fourth-power identity for `r (x ⊙ x)` under a square root. -/
theorem prop_3_2_4 (hr : IsSquareRoot r) (x : M) :
    x ≤ r (pMul x x) ∧
      pMul (r (pMul x x)) (r (pMul x x)) = pMul (pMul (pMul (r x) (r x)) (r x)) (r x) ∧
        pMul (pMul (pMul (r x) (r x)) (r x)) (r x) = pMul x x :=
  weakSquareRoot_prop_3_2_4 hr.isWeakSquareRoot x

/-- Upper bound `(x ⊓ x^-) ⊔ (x ⊓ x^~) ≤ r 0` for a square root. -/
theorem prop_3_2_5 (hr : IsSquareRoot r) (x : M) :
    (x ⊓ pNegL x) ⊔ (x ⊓ pNegR x) ≤ r 0 := weakSquareRoot_prop_3_2_5 hr.isWeakSquareRoot x

/-- Characterization of Boolean images of a square root as fixed points. -/
theorem prop_3_2_6 (hr : IsSquareRoot r) (x : M) : IsBooleanElement (r x) ↔ r x = x :=
  weakSquareRoot_prop_3_2_6 hr.isWeakSquareRoot x

/-- Meet preservation for any square root. -/
theorem prop_3_2_7 (hr : IsSquareRoot r) (x y : M) : r x ⊓ r y = r (x ⊓ y) :=
  weakSquareRoot_prop_3_2_7 hr.isWeakSquareRoot x y

end WeakSquareRootProps1To7

section EquiAndSubmultiplicativity

private lemma le_of_add_le_add_right_pNegL {M : Type*} [PseudoMVAlgebra M] {a b c : M}
    (ha : a ≤ pNegL c) (hb : b ≤ pNegL c) (h : a + c ≤ b + c) : a ≤ b :=
  (pMul_add_pNegL_of_isPartialAddDefined
    ((isPartialAddDefined_iff_le_pNegL a c).mpr ha)).symm.trans_le ((pMul_mono h le_rfl).trans_eq
    (pMul_add_pNegL_of_isPartialAddDefined ((isPartialAddDefined_iff_le_pNegL b c).mpr hb)))

private lemma le_of_add_le_add_left_pNegR {M : Type*} [PseudoMVAlgebra M] {a b c : M}
    (ha : a ≤ pNegR c) (hb : b ≤ pNegR c) (h : c + a ≤ c + b) : a ≤ b :=
  (pMul_pNegR_add_of_isPartialAddDefined
    ((isPartialAddDefined_iff_le_pNegR c a).mpr ha)).symm.trans_le ((pMul_mono le_rfl h).trans_eq
    (pMul_pNegR_add_of_isPartialAddDefined ((isPartialAddDefined_iff_le_pNegR c b).mpr hb)))

private lemma half_cancel_strict {M : Type*} [PseudoMVAlgebra M] {c a d : M}
    (hcL : pNegL c = c) (ha : a ≤ c) (hd : d ≤ c) : pMul (a + c) (c + d) = a + d := by
  have hua : pNegL (a + c) + a = c := by
    rw [pNegL_add, hcL]; exact (sup_eq_pMul_pNegL_add c a).symm.trans (sup_eq_left.mpr ha)
  rw [← pNegR_pNegL_eq (a + c)]; nth_rw 2 [← hua]; rw [add_assoc]
  exact pMul_pNegR_add_of_isPartialAddDefined ((isPartialAddDefined_iff_le_pNegR _ _).mpr
    ((pNegR_pNegL_eq (a + c)).symm ▸ add_mono le_rfl hd))

private lemma isWeakSquareRoot_inf_boolean {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) {e : M} (he : IsBooleanElement e) :
    IsWeakSquareRoot (fun x : IntervalZero M e ↦ ⟨r x.val ⊓ e, inf_le_right⟩) := by
  refine ⟨fun x ↦ IntervalZero.ext ?_, fun {x y} hxy ↦ ?_⟩
  · rw [IntervalZero.val_pMul_of_isBooleanElement he]; dsimp only
    rw [← he.pMul_eq_inf_right, pMul_assoc, ← pMul_assoc e, he.pMul_comm (r x.val),
      pMul_assoc (r x.val), ← pMul_assoc, hr.pMul_self,
      (isBooleanElement_iff_pMul_self e).mp he, he.pMul_eq_inf_right, inf_eq_left.mpr x.val_le]
  · rw [IntervalZero.le_def, IntervalZero.val_pMul_of_isBooleanElement he] at hxy
    exact le_inf (hr.le_of_pMul_self_le hxy) y.val_le

private lemma pr_equi_strict {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (h2 : ∀ x : M, pMul (r x) (r (pNegL x)) ≤ r 0)
    (hstrict : r 0 = pNegL (r 0)) : IsSquareRoot r := by
  have h3 (x : M) : pMul (r (pNegR x)) (r x) ≤ r 0 := by
    simpa only [pNegL_pNegR_eq] using h2 (pNegR x)
  let c := r 0
  have hcL : pNegL c = c := hstrict.symm
  have hcR : pNegR c = c := hr.pNegL_apply_zero_eq_pNegR.symm.trans hstrict.symm
  let f : M → M := fun x ↦ pNegL (r (pNegR x))
  have hf_add (x : M) : f x + f x = x := by
    dsimp [f]; rw [← pNegL_pMul, hr.pMul_self, pNegL_pNegR_eq]
  have hf_eq (x : M) : f x = pNegR (r (pNegL x)) := le_antisymm
    (by have hm : pMul (pNegR (pNegR (r (pNegL x)))) (pNegR (pNegR (r (pNegL x)))) ≤ pNegR x := by
          rw [← pNegR_add, ← pNegR_pMul, hr.pMul_self, pNegR_pNegL_eq]
        simpa only [pNegL_pNegR_eq] using (pNegL_le_pNegL_iff _ _).mpr (hr.le_of_pMul_self_le hm))
    (by have hm : pMul (pNegL (f x)) (pNegL (f x)) ≤ pNegL x := by rw [← pNegL_add, hf_add]
        simpa only [f, pNegR_pNegL_eq] using
          (pNegR_le_pNegR_iff _ _).mpr (hr.le_of_pMul_self_le hm))
  have hf_le (x : M) : f x ≤ c :=
    ((pNegL_le_pNegL_iff _ _).mpr (hr.apply_zero_le (pNegR x))).trans_eq hcL
  have hle_negL {u v : M} (hu : u ≤ c) (hv : v ≤ c) : u ≤ pNegL v :=
    hu.trans (hcL.symm.trans_le ((pNegL_le_pNegL_iff v c).mpr hv))
  have hrx_eq (x : M) : r x = f x + c ∧ r x = c + f x := by
    let a := pMul (r x) (pNegL c)
    let d := pMul (pNegR c) (r x)
    have hac : a + c = r x :=
      (sup_eq_pMul_pNegL_add (r x) c).symm.trans (sup_eq_left.mpr (hr.apply_zero_le x))
    have hcd : c + d = r x :=
      (sup_eq_add_pMul_pNegR c (r x)).symm.trans (sup_eq_right.mpr (hr.apply_zero_le x))
    have ha_c : a ≤ c := (pMul_le_right (r x) (pNegL c)).trans_eq hcL
    have hd_c : d ≤ c := (pMul_le_left (pNegR c) (r x)).trans_eq hcR
    have ha_f : a ≤ f x := le_of_add_le_add_right_pNegL (ha_c.trans_eq hcL.symm)
      ((hf_le x).trans_eq hcL.symm) (hac.symm ▸ by
        rw [← pImpL_def]; exact (pMul_le_iff_le_pImpL (r (pNegR x)) (r x) c).mp (h3 x))
    have hd_f : d ≤ f x := le_of_add_le_add_left_pNegR (hd_c.trans_eq hcR.symm)
      ((hf_le x).trans_eq hcR.symm) (hcd.symm ▸ by
        rw [hf_eq x, ← pImpR_def]; exact (pMul_le_iff_le_pImpR (r x) (r (pNegL x)) c).mp (h2 x))
    have had_ff : a + d = f x + f x := by
      rw [← half_cancel_strict hcL ha_c hd_c, hac, hcd, hr.pMul_self, hf_add]
    have ha_eq : a = f x := le_antisymm ha_f (le_of_add_le_add_right_pNegL (hle_negL (hf_le x)
      hd_c) (hle_negL ha_c hd_c) ((add_mono le_rfl hd_f).trans_eq had_ff.symm))
    have hd_eq : d = f x := le_antisymm hd_f (partialAdd_left_cancel
      ((isPartialAddDefined_iff_le_pNegL _ _).mpr (hle_negL (hf_le x) (hf_le x)))
      ((isPartialAddDefined_iff_le_pNegL _ _).mpr (hle_negL (hf_le x) hd_c))
      (by rw [← had_ff, ha_eq])).le
    exact ⟨by rw [← hac, ha_eq], by rw [← hcd, hd_eq]⟩
  refine ⟨hr, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [pImpL_def, (hrx_eq (pNegL x)).1]; dsimp [f]; rw [pNegR_pNegL_eq]
  · rw [pImpR_def, (hrx_eq (pNegR x)).2, hf_eq, pNegL_pNegR_eq]

/-- Any weak square root satisfying `∀ x, r x ⊙ r (x^-) ≤ r 0` is a full square root (avoiding
the false first inequality of Proposition 3.3 `(8)`). -/
theorem pr_equi_two_implies_sq {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (h2 : ∀ x : M, pMul (r x) (r (pNegL x)) ≤ r 0) :
    IsSquareRoot r := by
  have h3 (x : M) : pMul (r (pNegR x)) (r x) ≤ r 0 := by
    simpa only [pNegL_pNegR_eq] using h2 (pNegR x)
  let f : M → M := fun x ↦ pNegL (r (pNegR x))
  have hr_right (x : M) : r x ≤ f x + r 0 := by
    rw [← pImpL_def]; exact (pMul_le_iff_le_pImpL (r (pNegR x)) (r x) (r 0)).mp (h3 x)
  let b : M := pMul (pNegL (r 0)) (pNegL (r 0))
  have hb_neg : pNegL b = r 0 + r 0 := by
    rw [pNegL_pMul, hr.pNegL_apply_zero_eq_pNegR, pNegL_pNegR_eq]
  have hrb : r b = pNegL (r 0) := by
    refine le_antisymm ?_ (hr.le_of_pMul_self_le le_rfl)
    have hsub1 : r 0 + r 0 ≤ pNegL (r b) + r 0 := by
      rw [← hb_neg]
      exact (hr.le_apply _).trans (by simpa [f, pNegR_pNegL_eq] using hr_right (pNegL b))
    have h0_le := le_of_add_le_add_right_pNegL hr.apply_zero_le_pNegL
      ((pNegL_le_pNegL_iff _ _).mpr (hr.apply_zero_le b)) hsub1
    exact ((le_pNegL_iff_le_pNegR (r 0) (r b)).mp h0_le).trans_eq
      hr.pNegL_apply_zero_eq_pNegR.symm
  have hb_bool : IsBooleanElement b := by
    rw [isBooleanElement_iff]
    let a := f b
    have haa : a + a = b := by dsimp [a, f]; rw [← pNegL_pMul, hr.pMul_self, pNegL_pNegR_eq]
    have hab : a ≤ b := (le_add_right a a).trans_eq haa
    have hbr0 : b + r 0 = pNegL (r 0) :=
      (sup_eq_pMul_pNegL_add (pNegL (r 0)) (r 0)).symm.trans
        (sup_eq_left.mpr hr.apply_zero_le_pNegL)
    have har0 : a = b := le_antisymm hab (le_of_add_le_add_right_pNegL (pMul_le_right _ _)
      (hab.trans (pMul_le_right _ _)) ((hbr0.trans hrb.symm).trans_le (hr_right b)))
    rw [← har0, haa, har0]
  let e := hb_bool.prodIntervalZeroEquiv
  let r₁ : IntervalZero M b → IntervalZero M b := fun x ↦ ⟨r x.val ⊓ b, inf_le_right⟩
  let r₂ : IntervalZero M (pNegL b) → IntervalZero M (pNegL b) :=
    fun y ↦ ⟨r y.val ⊓ pNegL b, inf_le_right⟩
  have hr1_c (x : M) : r₁ (e x).1 = (e (r x)).1 := IntervalZero.ext <| by
    dsimp [r₁]; rw [IsBooleanElement.fst_val_prodIntervalZeroEquiv,
      IsBooleanElement.fst_val_prodIntervalZeroEquiv, hr.apply_inf, inf_assoc,
      inf_eq_right.mpr (hr.le_apply b)]
  have hr2_c (x : M) : r₂ (e x).2 = (e (r x)).2 := IntervalZero.ext <| by
    dsimp [r₂]; rw [IsBooleanElement.snd_val_prodIntervalZeroEquiv,
      IsBooleanElement.snd_val_prodIntervalZeroEquiv, hr.apply_inf, inf_assoc,
      inf_eq_right.mpr (hr.le_apply (pNegL b))]
  have hw1 : IsWeakSquareRoot r₁ := isWeakSquareRoot_inf_boolean hr hb_bool
  have hw2 : IsWeakSquareRoot r₂ := isWeakSquareRoot_inf_boolean hr hb_bool.pNegL
  have hr1_0 : r₁ 0 = 0 := IntervalZero.ext <| le_antisymm (by
    dsimp [r₁]; exact (inf_le_inf_right b (le_add_right (r 0) (r 0))).trans_eq
      (by rw [← hb_neg, inf_comm, (isBooleanElement_iff_inf_pNegL_eq_zero b).mp hb_bool]))
    (zero_le _)
  have hbool1 : ∀ x : IntervalZero M b, IsBooleanElement x := fun x ↦
    (isBooleanElement_iff_inf_pNegL_eq_zero x).mpr
      (le_antisymm ((hw1.inf_pNegL_le_apply_zero x).trans_eq hr1_0) (zero_le _))
  have hsq1 : IsSquareRoot r₁ := by
    rw [hw1.eq_of_isWeakSquareRoot (isWeakSquareRoot_id_iff_forall_isBooleanElement.mpr hbool1)]
    exact isSquareRoot_id_iff_forall_isBooleanElement.mpr hbool1
  have h2_2 : ∀ y : IntervalZero M (pNegL b), pMul (r₂ y) (r₂ (pNegL y)) ≤ r₂ 0 := fun y ↦ by
    have hy : (e y.val).2 = y := IntervalZero.ext (inf_eq_left.mpr y.val_le)
    have h0 : (e 0).2 = 0 := IntervalZero.ext (by simp)
    have hle := (OrderHomClass.mono e (h2 y.val)).2
    rwa [map_pMul, Prod.snd_pMul, ← hr2_c, ← hr2_c, hy, ← hr2_c 0, h0,
      show (e (pNegL y.val)).2 = pNegL y by rw [map_pNegL, Prod.snd_pNegL, hy]] at hle
  have hr2_strict : r₂ 0 = pNegL (r₂ 0) := IntervalZero.ext <| by
    have hr0_le : r 0 ≤ pNegL b := hb_neg ▸ le_add_right _ _
    have hp0 : pNegL (r 0) = b ⊔ r 0 := by
      rw [← hb_bool.add_eq_sup_left, ← sup_eq_pMul_pNegL_add (pNegL (r 0)) (r 0),
        sup_eq_left.mpr hr.apply_zero_le_pNegL]
    change r 0 ⊓ pNegL b = pMul (pNegL b) (pNegL (r 0 ⊓ pNegL b))
    rw [inf_eq_left.mpr hr0_le, hb_bool.pNegL.pMul_eq_inf_left, inf_comm (pNegL b), hp0,
      inf_sup_right, (isBooleanElement_iff_inf_pNegL_eq_zero b).mp hb_bool,
      inf_eq_left.mpr hr0_le, sup_eq_right.mpr (zero_le _)]
  have hsq_prod := Prod.isSquareRoot_prod_iff.mpr ⟨hsq1, pr_equi_strict hw2 h2_2 hr2_strict⟩
  have hr_eq : r = fun x ↦ e.symm (Prod.map r₁ r₂ (e x)) := funext fun x ↦ e.injective <| by
    change e (r x) = e (e.symm (Prod.map r₁ r₂ (e x)))
    rw [PseudoMVEquiv.apply_symm_apply]; exact Prod.ext (hr1_c x).symm (hr2_c x).symm
  rw [hr_eq]; simpa using (e.symm.conjSquareRoot hsq_prod.toSquareRoot).isSquareRoot

/-- Five-way equivalence characterizing full square roots among weak square roots. -/
theorem pr_equi_tfae {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsWeakSquareRoot r) :
    List.TFAE
      [IsSquareRoot r,
       ∀ x : M, pMul (r x) (r (pNegL x)) ≤ r 0,
       ∀ x : M, pMul (r (pNegR x)) (r x) ≤ r 0,
       ∀ x : M, r (pNegL x) = pImpL (r x) (r 0),
       ∀ x : M, r (pNegR x) = pImpR (r x) (r 0)] := by
  tfae_have 1 → 4 := fun h x ↦ h.apply_pNegL x
  tfae_have 1 → 5 := fun h x ↦ h.apply_pNegR x
  tfae_have 4 → 2 := fun h x ↦ (pMul_le_iff_le_pImpL (r x) (r (pNegL x)) (r 0)).mpr (h x).le
  tfae_have 5 → 3 := fun h x ↦ (pMul_le_iff_le_pImpR (r (pNegR x)) (r x) (r 0)).mpr (h x).le
  tfae_have 2 → 1 := fun h ↦ pr_equi_two_implies_sq hr h
  tfae_have 3 → 2 := fun h x ↦ by simpa only [pNegR_pNegL_eq] using h (pNegL x)
  tfae_finish

private lemma submultiplicative_strict_add_comm {M : Type*} [PseudoMVAlgebra M] {s : M → M}
    (hs : IsStrictSquareRoot s) (hsub : ∀ x y : M, pMul (s x) (s y) ≤ s (pMul x y)) :
    ∀ x y : M, x + y = y + x := by
  have hss := hs.isSquareRoot
  let c := s 0
  have hcL : pNegL c = c := hs.apply_zero_eq_pNegL.symm
  have hcR : pNegR c = c := hs.apply_zero_eq_pNegR.symm
  have hcomm_c : ∀ x : M, x + c = c + x := hss.add_apply_zero_comm
  have hc_add (w : M) : c ≤ w + c := (PseudoMVAlgebra.le_add_right c w).trans_eq (hcomm_c w).symm
  let R : M → M := fun a ↦ pNegL (s (pNegR a))
  have hR_le (a : M) : R a ≤ c := (hss.pNegL_apply_pNegR_le_pNegL_apply_zero a).trans_eq hcL
  have hR_add (a : M) : R a + R a = a := hss.add_self_pNegL_apply_pNegR a
  have hR_s (a : M) : R a + c = s a := hss.pNegL_apply_pNegR_add_apply_zero a
  let d := R c
  have hd_le : d ≤ c := hR_le c
  have hdd : d + d = c := hR_add c
  have hd_negL : pNegL d = c + d := by
    have hc_le : c ≤ pNegL d := hcL.symm.trans_le ((pNegL_le_pNegL_iff _ _).mpr hd_le)
    have hmul : pMul c (pNegL d) = d := partialAdd_right_cancel
      ((isPartialAddDefined_iff_le_pNegL _ _).mpr (pMul_le_right _ _))
      ((isPartialAddDefined_iff_le_pNegL _ _).mpr (hd_le.trans hc_le))
      (by rw [hdd, ← sup_eq_pMul_pNegL_add, sup_eq_left.mpr hd_le])
    exact (add_pMul_pNegR_of_le hc_le).symm.trans (by rw [hcR, hmul])
  have hd_negR : pNegR d = c + d :=
    ((isSymmetricPseudoMV_iff.mp hss.isSymmetricPseudoMV) d).symm.trans hd_negL
  have hcancel {p q r₁ r₂ : M} (hp : p ≤ d) (hq : q ≤ d) (hr₁ : r₁ ≤ c) (hr₂ : r₂ ≤ c)
      (h : p + (r₁ + q) ≤ p + (r₂ + q)) : r₁ ≤ r₂ := by
    have hpr : c + d ≤ pNegR p := hd_negR.symm.trans_le ((pNegR_le_pNegR_iff p d).mpr hp)
    have hpl : c ≤ pNegL q := hcL.symm.trans_le ((pNegL_le_pNegL_iff q c).mpr (hq.trans hd_le))
    exact le_of_add_le_add_right_pNegL (hr₁.trans hpl) (hr₂.trans hpl)
      (le_of_add_le_add_left_pNegR ((add_mono hr₁ hq).trans hpr) ((add_mono hr₂ hq).trans hpr) h)
  have hsub_R {z w lhs rhs : M} (hz : c ≤ z) (hw : c ≤ w) (hzw : pMul z w = lhs + c)
      (hzz_ww : pMul (pMul z z) (pMul w w) = rhs) (hlhs : lhs ≤ c) : lhs ≤ R rhs := by
    have hsub_zw := hsub (pMul z z) (pMul w w)
    rw [hss.apply_pMul_self_of_apply_zero_le hz, hss.apply_pMul_self_of_apply_zero_le hw,
      hzw, hzz_ww, ← hR_s rhs] at hsub_zw
    exact le_of_add_le_add_right_pNegL (hlhs.trans_eq hcL.symm)
      ((hR_le rhs).trans_eq hcL.symm) hsub_zw
  have hu_le_du : ∀ u : M, u ≤ d → u + d ≤ d + u := fun u hu ↦ by
    have hud_le : u + d ≤ c := (add_mono hu le_rfl).trans_eq hdd
    let z := (u + d) + c
    have hzz : pMul z z = (u + d) + (u + d) := by
      dsimp [z]; nth_rw 2 [hcomm_c (u + d)]; exact half_cancel_strict hcL hud_le hud_le
    have hzw : pMul z (s c) = u + c := by
      dsimp [z]; rw [← hR_s c, hcomm_c d, half_cancel_strict hcL hud_le hd_le, add_assoc, hdd]
    have hu_R := hsub_R (hc_add _) (hs.isWeakSquareRoot.apply_zero_le c) hzw rfl (hu.trans hd_le)
    have ha₁ : pMul (pMul z z) (pMul (s c) (s c)) + c = (u + d) + (u + d) := by
      rw [hs.isWeakSquareRoot.pMul_self c]; nth_rw 1 [← hcL]; rw [← sup_eq_pMul_pNegL_add,
        sup_eq_left.mpr (hzz ▸ hdd ▸ add_mono (le_add_left u d) (le_add_left u d)), hzz]
    have h4 := add_mono ((add_mono hu_R hu_R).trans_eq (hR_add _)) (le_refl c)
    rw [ha₁, ← hdd] at h4
    exact hcancel hu le_rfl hud_le ((add_mono le_rfl hu).trans_eq hdd)
      (by simpa [add_assoc] using h4)
  have hu_comm_d : ∀ u : M, u ≤ d → u + d = d + u := fun u hu ↦ le_antisymm (hu_le_du u hu) <| by
    let y' := pMul d (pNegL u)
    have hy'u : y' + u = d := (sup_eq_pMul_pNegL_add d u).symm.trans (sup_eq_left.mpr hu)
    have hy' : y' ≤ d := (PseudoMVAlgebra.le_add_right y' u).trans_eq hy'u
    have hpr : c ≤ pNegR y' := (hd_negR.symm ▸ PseudoMVAlgebra.le_add_right c d).trans
      ((pNegR_le_pNegR_iff y' d).mpr hy')
    exact le_of_add_le_add_left_pNegR (((add_mono le_rfl hu).trans_eq hdd).trans hpr)
      (((add_mono hu le_rfl).trans_eq hdd).trans hpr) (calc
        y' + (d + u) = (y' + d) + u := (add_assoc _ _ _).symm
        _ ≤ (d + y') + u := add_mono (hu_le_du y' hy') le_rfl
        _ = y' + (u + d) := by rw [add_assoc, hy'u, ← hy'u, add_assoc])
  have hxy_comm_d : ∀ x y : M, x ≤ d → y ≤ d → x + y = y + x := by
    have hdiag (u : M) (hu : u ≤ d) : pMul ((d + u) + c) ((d + u) + c) = (u + u) + c := by
      have hdu : d + u ≤ c := (add_mono le_rfl hu).trans_eq hdd
      nth_rw 2 [hcomm_c (d + u)]; rw [half_cancel_strict hcL hdu hdu]
      nth_rw 1 [← hu_comm_d u hu]
      rw [add_assoc u d, ← add_assoc d d u, hdd, ← hcomm_c u, ← add_assoc]
    have hle : ∀ x y : M, x ≤ d → y ≤ d → y + x ≤ x + y := fun x y hx hy ↦ by
      have hzw : pMul ((d + x) + c) ((d + y) + c) = (x + y) + c := by
        rw [hcomm_c (d + y), half_cancel_strict hcL ((add_mono le_rfl hx).trans_eq hdd)
          ((add_mono le_rfl hy).trans_eq hdd), ← hu_comm_d x hx, add_assoc x d,
          ← add_assoc d d y, hdd, ← hcomm_c y, ← add_assoc]
      have hzz_ww : pMul (pMul ((d + x) + c) ((d + x) + c))
          (pMul ((d + y) + c) ((d + y) + c)) = (x + x) + (y + y) := by
        rw [hdiag x hx, hdiag y hy, hcomm_c (y + y)]
        exact half_cancel_strict hcL ((add_mono hx hx).trans_eq hdd)
          ((add_mono hy hy).trans_eq hdd)
      have hxy_le : x + y ≤ c := (add_mono hx hy).trans_eq hdd
      have hxy_R := hsub_R (hc_add _) (hc_add _) hzw hzz_ww hxy_le
      exact hcancel hx hy ((add_mono hy hx).trans_eq hdd) hxy_le (by
        simpa only [add_assoc, hR_add] using add_mono hxy_R hxy_R)
    exact fun x y hx hy ↦ le_antisymm (hle y x hy hx) (hle x y hx hy)
  have hR2_le (a : M) : R (R a) ≤ d := by
    have h1 := hcR ▸ hs.isWeakSquareRoot.monotone ((pNegR_le_pNegR_iff _ _).mpr (hR_le a))
    simpa only [R, d, hcR] using (pNegL_le_pNegL_iff _ _).mpr h1
  have h2_c {a b : M} (hab : a + b = b + a) : (a + a) + b = b + (a + a) := by
    rw [add_assoc, hab, ← add_assoc, hab, add_assoc]
  intro x y; rw [← hR_add x, ← hR_add (R x), ← hR_add y, ← hR_add (R y)]
  exact (h2_c (h2_c (h2_c (h2_c (hxy_comm_d _ _ (hR2_le x) (hR2_le y)))).symm)).symm

/-- Submultiplicativity `∀ x y, r x ⊙ r y ≤ r (x ⊙ y)` of any weak square root forces
commutativity of `M`. -/
theorem submultiplicative_add_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hweak : IsWeakSquareRoot r) (hsub : ∀ x y : M, pMul (r x) (r y) ≤ r (pMul x y)) :
    ∀ x y : M, x + y = y + x := by
  have hr := pr_equi_two_implies_sq hweak fun x ↦ by
    simpa only [pMul_pNegL_self] using hsub x (pNegL x)
  let v := booleanSquareRootPart r
  let e := hr.isBooleanElement_booleanSquareRootPart.prodIntervalZeroEquiv
  intro x y; apply e.injective; rw [map_add, map_add]; apply Prod.ext
  · exact (hr.isBooleanElement_intervalZero_booleanSquareRootPart (e x).1).add_comm (e y).1
  · have hcomm_pi (z : M) : strictSquareRootIntervalMap r (e z).2 = (e (r z)).2 :=
      IntervalZero.ext <| by
        rw [val_strictSquareRootIntervalMap, IsBooleanElement.snd_val_prodIntervalZeroEquiv,
          IsBooleanElement.snd_val_prodIntervalZeroEquiv, hr.isWeakSquareRoot.apply_inf,
          inf_assoc, inf_eq_right.mpr (hr.isWeakSquareRoot.le_apply (pNegL v))]
    have hsub2 (a b : IntervalZero M (pNegL v)) :
        pMul (strictSquareRootIntervalMap r a) (strictSquareRootIntervalMap r b) ≤
          strictSquareRootIntervalMap r (pMul a b) := by
      have ha : (e a.val).2 = a := IntervalZero.ext (inf_eq_left.mpr a.val_le)
      have hb : (e b.val).2 = b := IntervalZero.ext (inf_eq_left.mpr b.val_le)
      simpa only [map_pMul, Prod.snd_pMul, ← hcomm_pi, ha, hb] using
        (OrderHomClass.mono e (hsub a.val b.val)).2
    exact submultiplicative_strict_add_comm hr.isStrictSquareRoot_strictSquareRootIntervalMap
      hsub2 (e x).2 (e y).2

/-- "Moreover" clause of Proposition 3.3 `(8)` for any weak square root. -/
theorem prop_3_2_8_moreover_weak {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) :
    (∀ x y : M, pMul (r x) (r y) ≤ r (pMul x y)) ↔
      (∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) ∧ pImpR (r x) (r y) = r (pImpR x y)) := by
  refine ⟨fun hsub x y ↦ ?_, fun himp x y ↦ ?_⟩
  · have hcomm := submultiplicative_add_comm hr hsub
    exact ⟨(hr.apply_pImpL_of_add_comm hcomm x y).symm,
      (hr.apply_pImpR_of_add_comm hcomm x y).symm⟩
  · rw [pMul_le_iff_le_pImpL, (himp x (pMul x y)).1]
    exact hr.monotone ((pMul_le_iff_le_pImpL x y (pMul x y)).mp le_rfl)

/-- "Moreover" clause of Proposition 3.3 `(8)` for any square root. -/
theorem prop_3_2_8_moreover {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    (∀ x y : M, pMul (r x) (r y) ≤ r (pMul x y)) ↔
      (∀ x y : M, pImpL (r x) (r y) = r (pImpL x y) ∧ pImpR (r x) (r y) = r (pImpR x y)) :=
  prop_3_2_8_moreover_weak hr.isWeakSquareRoot

/-- On a commutative pseudo MV-algebra (MV-algebra case), weak square roots preserve `pImpL`. -/
theorem apply_pImpL_of_add_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pImpL x y) = pImpL (r x) (r y) := hr.apply_pImpL_of_add_comm hcomm x y

/-- On a commutative pseudo MV-algebra (MV-algebra case), weak square roots preserve `pImpR`. -/
theorem apply_pImpR_of_add_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pImpR x y) = pImpR (r x) (r y) := hr.apply_pImpR_of_add_comm hcomm x y

/-- "Moreover" equality of Proposition 3.3 `(14)` for any weak square root under
submultiplicativity. -/
theorem prop_3_2_14_moreover_weak {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b)) (x y : M) :
    pMul (r x) (pNegL (r 0)) + r y = r (x + y) := by
  have hsq := pr_equi_two_implies_sq hr fun z ↦
    by simpa only [pMul_pNegL_self] using hsub z (pNegL z)
  have himp := ((prop_3_2_8_moreover_weak hr).mp hsub (pNegR x) y).1
  rw [← hsq.pNegL_apply_pNegR_eq_pMul x, ← pImpL_def, himp, pImpL_def, pNegL_pNegR_eq]

/-- "Moreover" equality of Proposition 3.3 `(14)` for a square root under submultiplicativity. -/
theorem prop_3_2_14_moreover {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r)
    (hsub : ∀ a b : M, pMul (r a) (r b) ≤ r (pMul a b)) (x y : M) :
    pMul (r x) (pNegL (r 0)) + r y = r (x + y) :=
  prop_3_2_14_moreover_weak hr.isWeakSquareRoot hsub x y

/-- Commutative (MV-algebra) specialization of Proposition 3.3 `(14)`. -/
theorem prop_3_2_14_of_add_comm {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsWeakSquareRoot r) (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    pMul (r x) (pNegL (r 0)) + r y = r (x + y) :=
  prop_3_2_14_moreover_weak hr (hr.pMul_le_apply_pMul_of_add_comm hcomm) x y

end EquiAndSubmultiplicativity

section SquareRootProps9To15

variable {M : Type*} [PseudoMVAlgebra M] {r : M → M}

/-- Join preservation for square roots. -/
theorem prop_3_2_9 (hr : IsSquareRoot r) (x y : M) : r (x ⊔ y) = r x ⊔ r y := hr.apply_sup x y

/-- Diagonal conjunction formula `r (x ⊙ x) = (r x ⊙ r x) ⊔ r 0`. -/
theorem prop_3_2_10_second (hr : IsSquareRoot r) (x : M) :
    r (pMul x x) = pMul (r x) (r x) ⊔ r 0 := hr.apply_pMul_self x

/-- Fixed-point formula `r (x ⊙ x) = x` when `r 0 ≤ x`. -/
theorem prop_3_2_10_third (hr : IsSquareRoot r) {x : M} (hx : r 0 ≤ x) :
    r (pMul x x) = x := hr.apply_pMul_self_of_apply_zero_le hx

/-- Commutative (MV-algebra) conjunction formula `r (x ⊙ y) = (r x ⊙ r y) ⊔ r 0`. -/
theorem apply_pMul_eq_sup_of_add_comm (hr : IsSquareRoot r)
    (hcomm : ∀ a b : M, a + b = b + a) (x y : M) :
    r (pMul x y) = pMul (r x) (r y) ⊔ r 0 := hr.apply_pMul_eq_sup_of_add_comm hcomm x y

/-- Identity `r (y + y) = y + r 0 = r 0 + y` used in the Boolean characterization. -/
theorem prop_3_2_11_apply_add_self (hr : IsSquareRoot r) (y : M) :
    r (y + y) = y + r 0 ∧ y + r 0 = r 0 + y := ⟨by
  rw [show y + y = pNegL (pMul (pNegR y) (pNegR y)) by rw [pNegL_pMul, pNegL_pNegR_eq],
    hr.apply_pNegL, hr.apply_pMul_self_eq_sup, pImpL_def, pNegL_sup, pNegL_pNegR_eq, inf_add_pMV,
    pNegL_add_self, inf_eq_left.mpr (le_one _)], hr.add_apply_zero_comm y⟩

/-- Boolean characterization via square roots. -/
theorem prop_3_2_11_a (hr : IsSquareRoot r) (x : M) :
    (IsBooleanElement x ↔ r x = x + r 0) ∧ (IsBooleanElement x ↔ r x = r 0 + x) :=
  ⟨hr.isBooleanElement_iff_eq_add_apply_zero x, hr.isBooleanElement_iff_eq_apply_zero_add x⟩

/-- Three-way `List.TFAE` Boolean characterization via square roots. -/
theorem prop_3_2_11_a_tfae (hr : IsSquareRoot r) (x : M) :
    List.TFAE [IsBooleanElement x, r x = x + r 0, r x = r 0 + x] := hr.isBooleanElement_tfae x

/-- Boolean idempotence of `(r 0 → 0) ⊙ (r 0 → 0) = (r 0 ⇝ 0) ⊙ (r 0 ⇝ 0)`. -/
theorem prop_3_2_11_b (hr : IsSquareRoot r) :
    pMul (pImpL (r 0) 0) (pImpL (r 0) 0) = pMul (pImpR (r 0) 0) (pImpR (r 0) 0) ∧
      IsBooleanElement (pMul (pImpL (r 0) 0) (pImpL (r 0) 0)) :=
  ⟨hr.isWeakSquareRoot.pMul_pImpL_zero_eq_pMul_pImpR_zero,
    by simpa only [pImpL_zero] using hr.isBooleanElement_pMul_pNegL_apply_zero⟩

/-- Order-interval image property `r '' [a, b] = [r a, r b]` for `a ≤ b`. -/
theorem prop_3_2_11_c_image_icc (hr : IsSquareRoot r) {a b : M} (_hab : a ≤ b) :
    r '' Set.Icc a b = Set.Icc (r a) (r b) := hr.image_icc a b

/-- Range characterization `Set.range r = [r 0, 1]`. -/
theorem prop_3_2_11_c_range (hr : IsSquareRoot r) :
    Set.range r = Set.Icc (r 0) 1 := hr.range_eq_icc

/-- Combined interval-image and range property for a square root. -/
theorem prop_3_2_11_c (hr : IsSquareRoot r) :
    (∀ {a b : M}, a ≤ b → r '' Set.Icc a b = Set.Icc (r a) (r b)) ∧
      Set.range r = Set.Icc (r 0) 1 :=
  ⟨fun {_ _} _ ↦ hr.image_icc _ _, hr.range_eq_icc⟩

/-- Cancellation inequality `y ≤ (r x ⊙ r y) ⊓ (r y ⊙ r x) → y ≤ x` for a weak square root. -/
theorem weakSquareRoot_prop_3_2_12 (hr : IsWeakSquareRoot r) {x y : M}
    (hy : y ≤ pMul (r x) (r y) ⊓ pMul (r y) (r x)) : y ≤ x := by
  have hinf : pMul (r y) (r x ⊓ r y) = y := by
    rw [pMul_inf, hr.pMul_self y, inf_eq_right.mpr (hy.trans inf_le_right)]
  calc y = pMul (r y) (r x ⊓ r y) := hinf.symm
    _ = pMul (r y) (pMul (r y) (pNegL (r y) + r x)) := by
      rw [inf_comm, inf_eq_pMul_pNegL_add]
    _ = pMul y (pNegL (r y) + r x) := by rw [← pMul_assoc, hr.pMul_self]
    _ ≤ pMul (pMul (r x) (r y)) (pNegL (r y) + r x) := pMul_mono (hy.trans inf_le_left) le_rfl
    _ = pMul (r x) (r x ⊓ r y) := by rw [pMul_assoc, ← inf_eq_pMul_pNegL_add, inf_comm]
    _ ≤ x := (pMul_mono le_rfl inf_le_left).trans_eq (hr.pMul_self x)

/-- Cancellation inequality `y ≤ (r x ⊙ r y) ⊓ (r y ⊙ r x) → y ≤ x` for a square root. -/
theorem prop_3_2_12 (hr : IsSquareRoot r) {x y : M}
    (hy : y ≤ pMul (r x) (r y) ⊓ pMul (r y) (r x)) : y ≤ x :=
  weakSquareRoot_prop_3_2_12 hr.isWeakSquareRoot hy

/-- Induced map `r_a : [0, a] → [0, a]` given by `x ↦ r x ⊙ a` for `a ∈ M`. -/
@[expose]
def intervalSquareRoot (r : M → M) (a : M) (x : IntervalZero M a) : IntervalZero M a :=
  ⟨pMul (r x.val) a, pMul_le_right _ _⟩

/-- Underlying element of `intervalSquareRoot r a x` is `r x.val ⊙ a`. -/
@[simp]
lemma intervalSquareRoot_apply (r : M → M) (a : M) (x : IntervalZero M a) :
    (intervalSquareRoot r a x).val = pMul (r x.val) a := rfl

/-- Definitional equality for `intervalSquareRoot r a`. -/
lemma intervalSquareRoot_def (r : M → M) (a : M) :
    intervalSquareRoot r a = fun x ↦ ⟨pMul (r x.val) a, pMul_le_right _ _⟩ := rfl

private def intervalProj {a : M} (ha : IsBooleanElement a) : PseudoMVHom M (IntervalZero M a) :=
  (PseudoMVHom.fst (IntervalZero M a) (IntervalZero M (pNegL a))).comp
    ha.prodIntervalZeroEquiv.toPseudoMVHom

private lemma intervalProj_apply_r (r : M → M) {a : M} (ha : IsBooleanElement a)
    (x : IntervalZero M a) : intervalProj ha (r x.val) = intervalSquareRoot r a x :=
  IntervalZero.ext <| by
    rw [intervalProj, PseudoMVHom.comp_apply, PseudoMVHom.fst_apply,
      PseudoMVEquiv.toPseudoMVHom_apply, ha.fst_val_prodIntervalZeroEquiv,
      intervalSquareRoot_apply, ha.pMul_eq_inf_right]

/-- For every Boolean element `a`, `intervalSquareRoot r a` is a square root on `[0, a]`. -/
theorem prop_3_2_13 (hr : IsSquareRoot r) {a : M} (ha : IsBooleanElement a) :
    IsSquareRoot (intervalSquareRoot r a) := by
  have hsurj : Function.Surjective (intervalProj ha) :=
    Prod.fst_surjective.comp (EquivLike.surjective ha.prodIntervalZeroEquiv)
  have hdesc : intervalSquareRoot r a = descendSquareRootMap r hsurj := funext fun x ↦ by
    have hφ : intervalProj ha x.val = x := IntervalZero.ext <| by
      simp [intervalProj, ha.fst_val_prodIntervalZeroEquiv]
    rw [← intervalProj_apply_r r ha x, ← hr.descendSquareRootMap_apply_map hsurj x.val, hφ]
  rw [hdesc]; exact hr.isSquareRoot_descendSquareRootMap hsurj

/-- Restriction `intervalSquareRoot r a` to `[0, a]` preserves standardness (`(Sq4)`). -/
theorem prop_3_2_13_standard (hs : IsStandardSquareRoot r) {a : M} (ha : IsBooleanElement a) :
    IsStandardSquareRoot (intervalSquareRoot r a) := by
  have h0 : intervalProj ha (r 0) = intervalSquareRoot r a 0 := by
    simpa only [IntervalZero.val_zero] using intervalProj_apply_r r ha 0
  rw [isStandardSquareRoot_iff]; intro x
  rw [← intervalProj_apply_r r ha x, ← h0, ← map_pMul (intervalProj ha),
    (isStandardSquareRoot_iff r).mp hs x.val, map_pMul (intervalProj ha)]

/-- Iterated power identity `(r^[m] x)^(2^n) = r^[m - n] x` for `n ≤ m` and a weak square root. -/
theorem weakSquareRoot_prop_3_2_15 (hr : IsWeakSquareRoot r) {m n : ℕ} (hnm : n ≤ m) (x : M) :
    pPow (r^[m] x) (2 ^ n) = r^[m - n] x := by
  induction n with
  | zero => simp [pPow_one]
  | succ n ih =>
    rw [pow_succ, pPow_mul, ih (Nat.le_of_succ_le hnm), pPow_two,
      show m - n = m - (n + 1) + 1 by omega, Function.iterate_succ_apply', hr.pMul_self]

/-- Iterated power identity `(r^[m] x)^(2^n) = r^[m - n] x` for `n ≤ m` and a square root. -/
theorem prop_3_2_15 (hr : IsSquareRoot r) {m n : ℕ} (hnm : n ≤ m) (x : M) :
    pPow (r^[m] x) (2 ^ n) = r^[m - n] x :=
  weakSquareRoot_prop_3_2_15 hr.isWeakSquareRoot hnm x

end SquareRootProps9To15

/-- Standing non-vacuity witness on `Γ(HeisenbergLex4Q, u)`. -/
theorem heisenbergLex4Q_standing_witness :
    let M := UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit
    let r : M → M := HeisenbergLex4Q.squareRoot
    Nontrivial M ∧ IsSymmetricPseudoMV M ∧ IsRepresentablePseudoMV M ∧
      IsPseudoMVChain M ∧ IsStrictSquareRoot r ∧ IsSquareRoot r ∧ IsStandardSquareRoot r :=
  ⟨inferInstance,
    HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot.isSymmetricPseudoMV,
    HeisenbergLex4Q.isPseudoMVChain_unitInterval.isRepresentablePseudoMV,
    HeisenbergLex4Q.isPseudoMVChain_unitInterval,
    HeisenbergLex4Q.isStrictSquareRoot_squareRoot,
    HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot,
    (isStandardSquareRoot_iff _).mpr fun _ ↦
      (HeisenbergLex4Q.isStrictSquareRoot_squareRoot.pMul_apply_zero_comm _).symm⟩

/-- Refutation on `Γ(HeisenbergLex4Q, u)` of `r x → r y ≤ r (x → y)` for square roots. -/
theorem refute_prop_3_2_8_pImpL :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsSquareRoot r → ∀ x y : M, pImpL (r x) (r y) ≤ r (pImpL x y) := fun h ↦
  HeisenbergLex4Q.not_forall_pImpL_squareRoot_le
    (@h _ _ inferInstance _ HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot)

/-- Refutation on `Γ(HeisenbergLex4Q, u)` of `r x ⇝ r y ≤ r (x ⇝ y)` for square roots. -/
theorem refute_prop_3_2_8_pImpR :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsSquareRoot r → ∀ x y : M, pImpR (r x) (r y) ≤ r (pImpR x y) := fun h ↦
  HeisenbergLex4Q.not_forall_pImpR_squareRoot_le
    (@h _ _ inferInstance _ HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot)

/-- Literal refutation of the first part of Proposition 3.3 `(8)` for square roots. -/
theorem refute_prop_3_2_8_first_part :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsSquareRoot r →
        ∀ x y : M, pImpL (r x) (r y) ≤ r (pImpL x y) ∧ pImpR (r x) (r y) ≤ r (pImpR x y) :=
  fun h ↦ refute_prop_3_2_8_pImpL fun {_ _ _ _} hr x y ↦ (h hr x y).1

/-- Literal refutation of the weak square root extension of the first part of `(8)`. -/
theorem refute_prop_3_2_weak_extension_3_2_8 :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsWeakSquareRoot r →
        ∀ x y : M, pImpL (r x) (r y) ≤ r (pImpL x y) ∧ pImpR (r x) (r y) ≤ r (pImpR x y) :=
  fun h ↦ refute_prop_3_2_8_first_part fun {_ _ _ _} hr ↦ h hr.isWeakSquareRoot

/-- Literal refutation of the first inequality `r (x ⊙ y) ≤ (r x ⊙ r y) ⊔ r 0` of `(10)`. -/
theorem refute_prop_3_2_10_first_part :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsSquareRoot r → ∀ x y : M, r (pMul x y) ≤ pMul (r x) (r y) ⊔ r 0 := fun h ↦
  HeisenbergLex4Q.not_forall_squareRoot_pMul_le_sup
    (@h _ _ inferInstance _ HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot)

/-- Explicit counterexample on `Γ(HeisenbergLex4Q, u)` showing `(r x ⊙ r 0^-) ⊕ r y ≤ r (x ⊕ y)`
fails at `x = (0, 0, 1, 0)` and `y = (0, 1, -1, 0)`. -/
theorem heisenbergLex4Q_not_forall_prop_3_2_14 :
    ¬ ∀ x y : UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit,
      pMul (HeisenbergLex4Q.squareRoot x) (pNegL (HeisenbergLex4Q.squareRoot 0)) +
        HeisenbergLex4Q.squareRoot y ≤ HeisenbergLex4Q.squareRoot (x + y) := by
  intro h
  let x : UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit :=
    ⟨⟨0, 0, 1, 0⟩, Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by norm_num)⟩⟩, Or.inl (by norm_num)⟩
  let y : UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit :=
    ⟨⟨0, 1, -1, 0⟩, Or.inr ⟨rfl, Or.inl (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hxy := h x y
  simp only [UnitIntervalPseudoMV.le_def, UnitIntervalPseudoMV.val_add,
    UnitIntervalPseudoMV.val_pMul, UnitIntervalPseudoMV.val_pNegL,
    HeisenbergLex4Q.val_squareRoot, UnitIntervalPseudoMV.val_zero] at hxy
  have hx1 : HeisenbergLex4Q.half (x.val + HeisenbergLex4Q.unit) - HeisenbergLex4Q.unit +
      (HeisenbergLex4Q.unit - HeisenbergLex4Q.half ((0 : HeisenbergLex4Q) +
        HeisenbergLex4Q.unit)) = ⟨0, 0, 1 / 2, 0⟩ := by ext <;> simp [x]
  have hsum : x.val + y.val = ⟨0, 1, 0, 0⟩ := by ext <;> simp [x, y]
  have hlhs : (⟨0, 0, 1 / 2, 0⟩ : HeisenbergLex4Q) +
      HeisenbergLex4Q.half (y.val + HeisenbergLex4Q.unit) = ⟨1 / 2, 1 / 2, 0, 1 / 8⟩ := by
    ext <;> simp [y]; norm_num
  have hrhs : HeisenbergLex4Q.half (⟨0, 1, 0, 0⟩ + HeisenbergLex4Q.unit) =
      ⟨1 / 2, 1 / 2, 0, 0⟩ := by ext <;> simp
  rw [hx1, sup_eq_left.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl (by norm_num)⟩⟩),
    inf_eq_left.mpr (Or.inl (by norm_num)), hlhs, hsum,
    inf_eq_left.mpr (Or.inl (by norm_num)), hrhs, HeisenbergLex4Q.le_def] at hxy
  rcases hxy with hlt | ⟨_, hlt | ⟨_, hlt | ⟨_, hle⟩⟩⟩ <;> norm_num at *

/-- Literal refutation of the first inequality `(r x ⊙ r 0^-) ⊕ r y ≤ r (x ⊕ y)` of Proposition
3.3 `(14)`. -/
theorem refute_prop_3_2_14_first_part :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M},
      IsSquareRoot r → ∀ x y : M, pMul (r x) (pNegL (r 0)) + r y ≤ r (x + y) := fun h ↦
  heisenbergLex4Q_not_forall_prop_3_2_14
    (@h _ _ inferInstance _ HeisenbergLex4Q.isStrictSquareRoot_squareRoot.isSquareRoot)

end

end Papers.arxiv_2210_09350
