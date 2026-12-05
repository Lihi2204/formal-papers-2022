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
public import Papers.arxiv_2210_09350.SquareRootExamples
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime

/-!
# Representations of Square Roots on Representable Pseudo MV-Algebras (`arxiv-2210.09350`)

Formalizes Section 5 (`main.tex:1186–1395`) of Anatolij Dvurečenskij and Omid Zahiri, *"Some
results on pseudo MV-algebras with square roots"* (`arXiv:2210.09350`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `thm_7_1_unitInterval`, `thm_7_1`: group-addition characterization of square roots on totally
  ordered symmetric pseudo MV-algebras (both for unit intervals `UnitIntervalPseudoMV G u` and
  abstract totally ordered pseudo MV-algebras via `universalUnitIntervalEquiv`).
- `thm_7_2`, `thm_7_2_of_isStrictSquareRoot`: strict square roots on representable pseudo
  MV-algebras (`2 • (r x).val = x.val + u`).
- `thm_7_3`, `thm_7_3_of_isSquareRoot`: explicit decomposition
  `r x = (x ⊓ w) ⊔ h` with `2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val` on representable
  pseudo MV-algebras with `w = pMul (pNegL (r 0)) (pNegL (r 0))`.
- `thm_th_wsr_linear`, `descendStrictWeakSquareRoot_of_isPseudoMVChain`,
  `quotientMkHom_strictWeakSquareRoot_of_isPrimeLatticeIdeal`, `thm_th_wsr`: characterization of
  strict weak square roots on representable pseudo MV-algebras (`2 • ((r x).val - u) = x.val - u`)
  and `2`-divisibility via prime-ideal descent and `primeSubdirectPi_injective`.
- `thm_th_D_strictWeak`, `thm_th_D`, `not_thm_th_D_without_nontrivial`: embedding of
  `dyadicUnitInterval` and unique cyclic elements of order `2 ^ n` (`n ≥ 1`) under `[Nontrivial]`,
  together with the counterexample on `UnitIntervalPseudoMV PUnit 0` showing `[Nontrivial]` is
  necessary.
- `thm_th_sym`, `cor_co_strict_1`, `cor_co_strict_2`, `cor_co_strict_3`, `cor_co_strict_4`,
  `prop_pr_symm`: symmetry, `2`-divisibility, centrality of `u / 2`, range equality `[r 0, 1]`,
  coincidence of strict weak square roots with square roots, and symmetry from a monotone halving
  map.
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra

attribute [local simp] SquareRootImage.apply_zero_le
attribute [local instance] UnitalLGroupCat.addGroup UnitalLGroupCat.lattice
public section

section TotallyOrderedAndRepresentableSymmetric

private lemma two_nsmul_neg_eq {G : Type*} [AddGroup G] (a : G) :
    (2 : ℕ) • (-a) = -((2 : ℕ) • a) := by
  rw [two_nsmul, two_nsmul, neg_add_rev]

private lemma thm_7_1_of_total {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] (htotG : Std.Total (α := G) (· ≤ ·)) {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u)
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r) :
    (r 0 = 0 → r = id ∧ ∀ x : UnitIntervalPseudoMV G u, x = 0 ∨ x = 1) ∧
      (0 < r 0 → ∀ x : UnitIntervalPseudoMV G u,
        (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = x.val + u) ∧
        (∃! g : G, 2 • g = x.val + u) ∧
        2 • (r x).val = x.val + u) := by
  have hrepG : IsRepresentableLatticeGroup G := IsRepresentableLatticeGroup.of_isTotal
  refine ⟨fun h0 ↦ ⟨hr.eq_of_isSquareRoot (isSquareRoot_id_iff_forall_isBooleanElement.mpr
      (hr.apply_zero_eq_zero_iff_forall_isBooleanElement.mp h0)), fun x ↦ ?_⟩, fun hpos x ↦ ?_⟩
  · by_cases hnt : Nontrivial (UnitIntervalPseudoMV G u)
    · have hntG : Nontrivial G := (UnitIntervalPseudoMV.nontrivial_iff hu).mpr hnt
      exact ((UnitIntervalPseudoMV.total_iff_isPseudoMVChain hu).mp
        htotG).eq_zero_or_eq_one_of_apply_zero_eq_zero hr h0 x
    · exact Or.inl (@Subsingleton.elim _ (not_nontrivial_iff_subsingleton.mp hnt) x 0)
  · have hntG : Nontrivial G := (UnitIntervalPseudoMV.nontrivial_iff hu).mpr ⟨⟨0, r 0, hpos.ne⟩⟩
    have hrstrict : IsStrictSquareRoot r :=
      (((UnitIntervalPseudoMV.total_iff_isPseudoMVChain hu).mp
        htotG).apply_zero_eq_zero_or_isStrictSquareRoot hr).resolve_left hpos.ne'
    have h2 : 2 • (r x).val = x.val + u :=
      UnitIntervalPseudoMV.two_nsmul_val_apply_of_isStrictSquareRoot hrstrict x
    refine ⟨⟨r x, h2, fun y hy ↦ UnitIntervalPseudoMV.ext <|
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
        (hy.trans h2.symm)⟩,
      ⟨(r x).val, h2, fun g hg ↦
        (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
          (hg.trans h2.symm)⟩, h2⟩

/-- **Theorem 5.1 (unit-interval form)**: On a linearly ordered symmetric unit-interval pseudo
MV-algebra `UnitIntervalPseudoMV G u` with a square root `r`, either `r 0 = 0` (so `r = id` and
the algebra is `{0, 1}`), or `0 < r 0` and `2 • (r x).val = x.val + u` characterizes `r x` as
the unique `(x + u) / 2` in both `M` and `G`. -/
theorem thm_7_1_unitInterval {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (_hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r) :
    (r 0 = 0 → r = id ∧ ∀ x : UnitIntervalPseudoMV G u, x = 0 ∨ x = 1) ∧
      (0 < r 0 → ∀ x : UnitIntervalPseudoMV G u,
        (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = x.val + u) ∧
        (∃! g : G, 2 • g = x.val + u) ∧
        2 • (r x).val = x.val + u) :=
  thm_7_1_of_total ⟨le_total⟩ hu hr

/-- **Theorem 5.1 (abstract `M` form)**: On any totally ordered symmetric pseudo MV-algebra `M`
with a square root `r`, transported to `UnitIntervalPseudoMV (UniversalGroup M) (universalUnit M)`
via `universalUnitIntervalEquiv M`, either `r 0 = 0` (so `r = id` and `M = {0, 1}`), or
`0 < r 0` and `r x` is the unique element `(x + u) / 2`. -/
theorem thm_7_1 {M : Type*} [PseudoMVAlgebra M] (htot : Std.Total (α := M) (· ≤ ·))
    (_hsym : IsSymmetricPseudoMV M) {r : M → M} (hr : IsSquareRoot r) :
    (r 0 = 0 → r = id ∧ ∀ x : M, x = 0 ∨ x = 1) ∧
      (0 < r 0 → ∀ x : M,
        (∃! y : M, 2 • (universalUnitIntervalEquiv M y).val =
          (universalUnitIntervalEquiv M x).val + universalUnit M) ∧
        (∃! g : UniversalGroup M,
          2 • g = (universalUnitIntervalEquiv M x).val + universalUnit M) ∧
        2 • (universalUnitIntervalEquiv M (r x)).val =
          (universalUnitIntervalEquiv M x).val + universalUnit M) := by
  let e := universalUnitIntervalEquiv M
  let r' := e.conjSquareRoot hr.toSquareRoot
  have hr'_apply (z : M) : r' (e z) = e (r z) := by
    change e (r (e.symm (e z))) = e (r z); rw [e.symm_apply_apply]
  have htotG : Std.Total (α := UniversalGroup M) (· ≤ ·) :=
    (UnitIntervalPseudoMV.total_le_iff (isStrongOrderUnit_universalUnit M)).mpr ⟨fun a b ↦ by
      rcases htot.total (e.symm a) (e.symm b) with h | h
      · exact Or.inl (by simpa only [e.apply_symm_apply] using e.map_le_map_iff.mpr h)
      · exact Or.inr (by simpa only [e.apply_symm_apply] using e.map_le_map_iff.mpr h)⟩
  have hmain := thm_7_1_of_total htotG (isStrongOrderUnit_universalUnit M) r'.isSquareRoot
  refine ⟨fun h0 ↦ ?_, fun hpos x ↦ ?_⟩
  · obtain ⟨hid', h01'⟩ := hmain.1 (by rw [← map_zero e, hr'_apply, h0, map_zero])
    refine ⟨funext fun z ↦ e.injective ?_, fun z ↦ (h01' (e z)).elim
      (fun h ↦ Or.inl (e.injective (h.trans (map_zero e).symm)))
      (fun h ↦ Or.inr (e.injective (h.trans (map_one e).symm)))⟩
    have hz := congrFun hid' (e z); rwa [hr'_apply, id_eq] at hz
  · have hpos' : 0 < r' 0 := by
      rw [← map_zero e, hr'_apply]
      exact lt_of_le_of_ne (e.map_le_map_iff.mpr hpos.le) fun h ↦ hpos.ne (e.injective h)
    obtain ⟨⟨_, _, hy'uniq⟩, hG, hval⟩ := hmain.2 hpos' (e x)
    have hvalx : 2 • (e (r x)).val = (e x).val + universalUnit M := by
      simpa only [hr'_apply] using hval
    exact ⟨⟨r x, hvalx, fun y hy ↦ e.injective ((hy'uniq (e y) hy).trans
      (hy'uniq (e (r x)) hvalx).symm)⟩, hG, hvalx⟩

/-- **Theorem 5.2 (without symmetry)**: On a representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` with a strict square root `r`, `(x.val + u) / 2` exists uniquely in
both `G` and `M` for every `x`, and `2 • (r x).val = x.val + u`. -/
theorem thm_7_2_of_isStrictSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    (∃! y : G, 2 • y = x.val + u) ∧
      (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = x.val + u) ∧
      2 • (r x).val = x.val + u := by
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  have h2 : 2 • (r x).val = x.val + u :=
    UnitIntervalPseudoMV.two_nsmul_val_apply_of_isStrictSquareRoot hr x
  exact ⟨⟨(r x).val, h2, fun y hy ↦
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
        (hy.trans h2.symm)⟩,
    ⟨r x, h2, fun y hy ↦ UnitIntervalPseudoMV.ext <|
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
        (hy.trans h2.symm)⟩,
    h2⟩

/-- **Theorem 5.2**: On a representable symmetric unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` with a strict square root `r`, `(x.val + u) / 2` exists uniquely in
both `G` and `M` for every `x`, and `2 • (r x).val = x.val + u`. -/
theorem thm_7_2 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    (_hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    (∃! y : G, 2 • y = x.val + u) ∧
      (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = x.val + u) ∧
      2 • (r x).val = x.val + u :=
  thm_7_2_of_isStrictSquareRoot hu hrep hr x

private lemma strictSquareRootIntervalMap_two_nsmul_val {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r)
    (y : IntervalZero (UnitIntervalPseudoMV G u) (pNegL (booleanSquareRootPart r))) :
    2 • (strictSquareRootIntervalMap r y).val.val =
      y.val.val + (pNegL (booleanSquareRootPart r)).val := by
  let v := pNegL (booleanSquareRootPart r)
  have hv : IsBooleanElement v := hr.isBooleanElement_booleanSquareRootPart.pNegL
  let s := strictSquareRootIntervalMap r
  have hs : IsStrictSquareRoot s := hr.isStrictSquareRoot_strictSquareRootIntervalMap
  let s0 : IntervalZero (UnitIntervalPseudoMV G u) v := s 0
  let z : IntervalZero (UnitIntervalPseudoMV G u) v := pNegL (s (pNegR y))
  have hs0L : pNegL s0 = s0 := hs.apply_zero_eq_pNegL.symm
  have hs0R : pNegR s0 = s0 := hs.apply_zero_eq_pNegR.symm
  have hz_le : z ≤ pNegL s0 := hs.isSquareRoot.pNegL_apply_pNegR_le_pNegL_apply_zero y
  have hz_le_s0 : z ≤ s0 := hz_le.trans_eq hs0L
  have hdef {a b : IntervalZero (UnitIntervalPseudoMV G u) v} (hab : IsPartialAddDefined a b) :
      IsPartialAddDefined a.val b.val :=
    (PseudoMVAlgebra.isPartialAddDefined_iff a.val b.val).mpr <| by
      rw [← IntervalZero.val_pMul_of_isBooleanElement hv,
        (PseudoMVAlgebra.isPartialAddDefined_iff a b).mp hab, IntervalZero.val_zero]
  have hzz_def : IsPartialAddDefined z.val z.val :=
    hdef ((PseudoMVAlgebra.isPartialAddDefined_iff z z).mpr
      ((hs.isWeakSquareRoot.le_apply_zero_iff z).mp hz_le_s0))
  have hs0_def : IsPartialAddDefined s0.val s0.val :=
    hdef ((PseudoMVAlgebra.isPartialAddDefined_iff s0 s0).mpr
      hs.isWeakSquareRoot.pMul_apply_zero_self)
  have hzs0_def : IsPartialAddDefined z.val s0.val :=
    hdef ((PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegL z s0).mpr hz_le)
  have hs0z_def : IsPartialAddDefined s0.val z.val :=
    hdef ((PseudoMVAlgebra.isPartialAddDefined_iff_le_pNegR s0 z).mpr
      (hz_le_s0.trans_eq hs0R.symm))
  have hzz_G : 2 • z.val.val = y.val.val := by
    rw [two_nsmul, ← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hzz_def,
      ← IntervalZero.val_add_of_isBooleanElement hv, hs.isSquareRoot.add_self_pNegL_apply_pNegR y]
  have hs0_one : s0 + s0 = (1 : IntervalZero (UnitIntervalPseudoMV G u) v) := by
    nth_rw 1 [← hs0L]; exact PseudoMVAlgebra.pNegL_add_self s0
  have hs0_G : 2 • s0.val.val = v.val := by
    rw [two_nsmul, ← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hs0_def,
      ← IntervalZero.val_add_of_isBooleanElement hv, hs0_one, IntervalZero.val_one]
  have hsy_L : (s y).val.val = z.val.val + s0.val.val := by
    rw [← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hzs0_def,
      ← IntervalZero.val_add_of_isBooleanElement hv,
      hs.isSquareRoot.pNegL_apply_pNegR_add_apply_zero y]
  have hsy_R : (s y).val.val = s0.val.val + z.val.val := by
    have hz_eq : z = pNegR (s (pNegL y)) := hs.isSquareRoot.pNegL_apply_pNegR_eq_pNegR_apply_pNegL y
    rw [← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hs0z_def,
      ← IntervalZero.val_add_of_isBooleanElement hv, hz_eq,
      hs.isSquareRoot.apply_zero_add_pNegR_apply_pNegL y]
  calc
    2 • (s y).val.val
      = (z.val.val + s0.val.val) + (z.val.val + s0.val.val) := by rw [two_nsmul, hsy_L]
    _ = z.val.val + (s0.val.val + z.val.val) + s0.val.val := by simp only [add_assoc]
    _ = z.val.val + (z.val.val + s0.val.val) + s0.val.val := by rw [hsy_R.symm.trans hsy_L]
    _ = (2 • z.val.val) + (2 • s0.val.val) := by simp only [two_nsmul, add_assoc]
    _ = y.val.val + v.val := by rw [hzz_G, hs0_G]

/-- **Theorem 5.3 (without symmetry)**: On a representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` with a square root `r` and `w = pMul (pNegL (r 0)) (pNegL (r 0))`,
every `x : M` satisfies `r x = (x ⊓ w) ⊔ h` where `h = r (x ⊓ pNegL w) ⊓ pNegL w` is the
unique element of `M` (and of `G`) with `2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val`. -/
theorem thm_7_3_of_isSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    let w := pMul (pNegL (r 0)) (pNegL (r 0))
    let h := r (x ⊓ pNegL w) ⊓ pNegL w
    (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = (x ⊓ pNegL w).val + (pNegL w).val) ∧
      (∃! y : G, 2 • y = (x ⊓ pNegL w).val + (pNegL w).val) ∧
      2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val ∧
      r x = (x ⊓ w) ⊔ h := by
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  let w := pMul (pNegL (r 0)) (pNegL (r 0))
  have hw_eq : w = booleanSquareRootPart r := (booleanSquareRootPart_def r).symm
  let y : IntervalZero (UnitIntervalPseudoMV G u) (pNegL (booleanSquareRootPart r)) :=
    ⟨x ⊓ pNegL (booleanSquareRootPart r), inf_le_right⟩
  have h2 : 2 • (r (x ⊓ pNegL w) ⊓ pNegL w).val = (x ⊓ pNegL w).val + (pNegL w).val := by
    simpa only [hw_eq, val_strictSquareRootIntervalMap] using
      strictSquareRootIntervalMap_two_nsmul_val hr y
  let h := r (x ⊓ pNegL w) ⊓ pNegL w
  refine ⟨⟨h, h2, fun z hz ↦ UnitIntervalPseudoMV.ext <|
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
        (hz.trans h2.symm)⟩,
    ⟨h.val, h2, fun z hz ↦
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
        (hz.trans h2.symm)⟩,
    h2, ?_⟩
  have heq := hr.apply_eq_sup_booleanSquareRootPart x
  rwa [← hw_eq] at heq

/-- **Theorem 5.3**: On a representable symmetric unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` with a square root `r`, `r x = (x ⊓ w) ⊔ h` where
`w = pMul (pNegL (r 0)) (pNegL (r 0))` and `h` is the unique element with
`2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val`. -/
theorem thm_7_3 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    (_hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    let w := pMul (pNegL (r 0)) (pNegL (r 0))
    let h := r (x ⊓ pNegL w) ⊓ pNegL w
    (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = (x ⊓ pNegL w).val + (pNegL w).val) ∧
      (∃! y : G, 2 • y = (x ⊓ pNegL w).val + (pNegL w).val) ∧
      2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val ∧
      r x = (x ⊓ w) ⊔ h :=
  thm_7_3_of_isSquareRoot hu hrep hr x

end TotallyOrderedAndRepresentableSymmetric

section StrictWeakSquareRoots

private lemma half_cancel_strict_aux {M : Type*} [PseudoMVAlgebra M] {c a d : M}
    (hcL : pNegL c = c) (ha : a ≤ c) (hd : d ≤ c) : pMul (a + c) (c + d) = a + d := by
  have hua : pNegL (a + c) + a = c := by
    rw [pNegL_add, hcL]
    exact (sup_eq_pMul_pNegL_add c a).symm.trans (sup_eq_left.mpr ha)
  rw [← pNegR_pNegL_eq (a + c)]
  nth_rw 2 [← hua]
  rw [add_assoc]
  exact pMul_pNegR_add_of_isPartialAddDefined ((isPartialAddDefined_iff_le_pNegR _ _).mpr
    ((pNegR_pNegL_eq (a + c)).symm ▸ add_mono le_rfl hd))

/-- Strict squaring cancellation above a self-negating element `c = pNegL c = pNegR c`: if
`c ≤ a < b`, then `pMul a a < pMul b b`. -/
theorem pMul_self_lt_of_pNegL_eq_self {L : Type*} [PseudoMVAlgebra L] {c a b : L}
    (hcL : pNegL c = c) (hcR : pNegR c = c) (hca : c ≤ a) (hab : a < b) :
    pMul a a < pMul b b := by
  refine lt_of_le_of_ne (pMul_mono hab.le hab.le) fun hsq ↦ hab.ne ?_
  have hdc {x : L} (hcx : c ≤ x) : pMul x c + c = x := by
    nth_rw 1 [← hcL]; rw [← sup_eq_pMul_pNegL_add, sup_eq_left.mpr hcx]
  have hce {x : L} (hcx : c ≤ x) : c + pMul c x = x := by
    nth_rw 2 [← hcR]; rw [← sup_eq_add_pMul_pNegR, sup_eq_right.mpr hcx]
  have ha_sq : pMul a a = pMul a c + pMul c a := by
    calc pMul a a = pMul (pMul a c + c) (c + pMul c a) := by rw [hdc hca, hce hca]
      _ = pMul a c + pMul c a := half_cancel_strict_aux hcL (pMul_le_right a c) (pMul_le_left c a)
  have hb_sq : pMul b b = pMul b c + pMul c b := by
    calc pMul b b = pMul (pMul b c + c) (c + pMul c b) := by
          rw [hdc (hca.trans hab.le), hce (hca.trans hab.le)]
      _ = pMul b c + pMul c b := half_cancel_strict_aux hcL (pMul_le_right b c) (pMul_le_left c b)
  have h_mid : pMul b c + pMul c a = pMul b c + pMul c b := le_antisymm
    (add_mono le_rfl (pMul_mono le_rfl hab.le))
    ((ha_sq.symm.trans (hsq.trans hb_sq)).symm.trans_le (add_mono (pMul_mono hab.le le_rfl) le_rfl))
  have hdef {x : L} : IsPartialAddDefined (pMul b c) (pMul c x) :=
    (isPartialAddDefined_iff_le_pNegL _ _).mpr ((pMul_le_right b c).trans
      (hcL.symm.trans_le ((pNegL_le_pNegL_iff _ c).mpr (pMul_le_left c x))))
  exact (hce hca).symm.trans ((partialAdd_left_cancel hdef hdef h_mid) ▸ hce (hca.trans hab.le))

/-- Descent of a strict weak square root along any surjective homomorphism onto a pseudo
MV-chain `L`: `descendSquareRootMap r hf` is a strict weak square root on `L` intertwining
`f`. -/
theorem descendStrictWeakSquareRoot_of_isPseudoMVChain {M L : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra L] (hL : IsPseudoMVChain L) {f : PseudoMVHom M L}
    (hf : Function.Surjective f) {r : M → M} (hr : IsStrictWeakSquareRoot r) :
    IsStrictWeakSquareRoot (descendSquareRootMap r hf) ∧
      ∀ x : M, descendSquareRootMap r hf (f x) = f (r x) := by
  have hr_pair := (isStrictWeakSquareRoot_iff r).mp hr
  have hw := hr_pair.1
  have h0L := hr_pair.2
  have h0R := ((isStrictWeakSquareRoot_iff_pNegR r).mp hr).2
  have hcL : pNegL (f (r 0)) = f (r 0) := by rw [← map_pNegL, ← h0L]
  have hcR : pNegR (f (r 0)) = f (r 0) := by rw [← map_pNegR, ← h0R]
  have hinter : ∀ x : M, descendSquareRootMap r hf (f x) = f (r x) := fun x ↦ by
    rw [descendSquareRootMap_def]
    let x' := (hf (f x)).choose
    have hx' : f x' = f x := (hf (f x)).choose_spec
    have hsq : pMul (f (r x')) (f (r x')) = pMul (f (r x)) (f (r x)) := by
      rw [← map_pMul, ← map_pMul, hw.pMul_self, hw.pMul_self, hx']
    have h0x' : f (r 0) ≤ f (r x') := OrderHomClass.mono f (hw.apply_zero_le x')
    have h0x : f (r 0) ≤ f (r x) := OrderHomClass.mono f (hw.apply_zero_le x)
    rcases hL.le_total (f (r x')) (f (r x)) with hle | hle
    · by_contra hne
      exact (pMul_self_lt_of_pNegL_eq_self hcL hcR h0x' (lt_of_le_of_ne hle hne)).ne hsq
    · by_contra hne
      exact (pMul_self_lt_of_pNegL_eq_self hcL hcR h0x
        (lt_of_le_of_ne hle (Ne.symm hne))).ne hsq.symm
  refine ⟨(isStrictWeakSquareRoot_iff _).mpr ⟨(isWeakSquareRoot_iff _).mpr ⟨fun y ↦ ?_,
      fun {y z} hzy ↦ ?_⟩, ?_⟩, hinter⟩
  · obtain ⟨x, rfl⟩ := hf y
    rw [hinter x, ← map_pMul, hw.pMul_self]
  · obtain ⟨x, rfl⟩ := hf y
    rcases hL.le_total z (descendSquareRootMap r hf (f x)) with hle | hle
    · exact hle
    · by_contra hnot
      have hlt : descendSquareRootMap r hf (f x) < z :=
        lt_of_le_of_ne hle fun h ↦ hnot h.ge
      have h0y : f (r 0) ≤ descendSquareRootMap r hf (f x) := by
        rw [hinter x]
        exact OrderHomClass.mono f (hw.apply_zero_le x)
      have hlt_sq := pMul_self_lt_of_pNegL_eq_self hcL hcR h0y hlt
      rw [hinter x, ← map_pMul, hw.pMul_self] at hlt_sq
      exact hlt_sq.not_ge hzy
  · rw [← map_zero f, hinter 0, ← map_pNegL, ← h0L]

/-- Descent of a strict weak square root on `UnitIntervalPseudoMV G u` to the totally ordered
quotient modulo a prime $\ell$-ideal `Q`. -/
theorem quotientMkHom_strictWeakSquareRoot_of_isPrimeLatticeIdeal {G : Type*} [AddGroup G]
    [Lattice G] [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u) (Q : AddSubgroup G) [AddSubgroup.IsPrimeLatticeIdeal G Q]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r) :
    let hsurj := UnitIntervalPseudoMV.quotientMkHom_surjective (u := u) Q
    IsStrictWeakSquareRoot (descendSquareRootMap r hsurj) ∧
      ∀ x : UnitIntervalPseudoMV G u,
        descendSquareRootMap r hsurj (UnitIntervalPseudoMV.quotientMkHom Q x) =
          UnitIntervalPseudoMV.quotientMkHom Q (r x) :=
  descendStrictWeakSquareRoot_of_isPseudoMVChain
    ((UnitIntervalPseudoMV.isPrimeLatticeIdeal_iff_isPseudoMVChain_quotient hu Q).mp inferInstance)
    (UnitIntervalPseudoMV.quotientMkHom_surjective (u := u) Q) hr

/-- Descent of a strict weak square root on `M` to the linearly ordered quotient `P.Quotient`
modulo any normal prime ideal `P`. -/
theorem quotientMkHom_strictWeakSquareRoot_of_isPrime_ideal {M : Type*} [PseudoMVAlgebra M]
    (P : PseudoMVIdeal M) [P.IsNormalClass] (hP : P.IsPrime) {r : M → M}
    (hr : IsStrictWeakSquareRoot r) :
    IsStrictWeakSquareRoot (descendSquareRootMap r P.quotientMkHom_surjective) ∧
      ∀ x : M, descendSquareRootMap r P.quotientMkHom_surjective (P.quotientMk x) =
        P.quotientMk (r x) :=
  descendStrictWeakSquareRoot_of_isPseudoMVChain (P.isPseudoMVChain_quotient_iff_isPrime.mpr hP)
    P.quotientMkHom_surjective hr

private lemma unitInterval_two_nsmul_apply_zero {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r) :
    (2 : ℕ) • (r 0).val = u := by
  have hneg := congr_arg UnitIntervalPseudoMV.val ((isStrictWeakSquareRoot_iff r).mp hr).2
  rw [UnitIntervalPseudoMV.val_pNegL] at hneg
  exact (two_nsmul _).trans (eq_sub_iff_add_eq.mp hneg)

private lemma thm_th_wsr_total {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] (htot : Std.Total (α := G) (· ≤ ·)) {u : G} [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    2 • ((r x).val - u) = x.val - u := by
  have hsq : (2 • ((r x).val - u) + u) ⊔ 0 = x.val := by
    have hp := ((isStrictWeakSquareRoot_iff r).mp hr).1.pMul_self x
    simpa only [UnitIntervalPseudoMV.val_pMul, two_nsmul, add_assoc, sub_add_cancel] using
      congr_arg UnitIntervalPseudoMV.val hp
  rcases eq_or_lt_of_le x.val_nonneg with hx0 | hxpos
  · have hr0 : (r 0).val + (r 0).val = u := (two_nsmul _).symm.trans
      (unitInterval_two_nsmul_apply_zero hr)
    have hneg_u : -u = -((r 0).val + (r 0).val) := congrArg Neg.neg hr0.symm
    have hsub0 : (r 0).val - u = -(r 0).val := by
      rw [sub_eq_add_neg, hneg_u, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
    have hx_zero : x = 0 := UnitIntervalPseudoMV.ext hx0.symm
    rw [hx_zero, UnitIntervalPseudoMV.val_zero, zero_sub, hsub0, two_nsmul_neg_eq, two_nsmul, hr0]
  · have hpos : 0 < 2 • ((r x).val - u) + u := by
      by_contra hle
      have hle' : 2 • ((r x).val - u) + u ≤ 0 := (htot.total _ 0).resolve_right fun h0 ↦
        hle (lt_of_le_of_ne h0 fun h ↦ hxpos.ne (by rwa [← h, sup_idem] at hsq))
      exact hxpos.ne (by rwa [sup_eq_right.mpr hle'] at hsq)
    exact eq_sub_of_add_eq (by rwa [sup_eq_left.mpr hpos.le] at hsq)

/-- **Theorem 5.4 (linearly ordered case)**: On `UnitIntervalPseudoMV G u` for a linearly
ordered $\ell$-group `G` with a strict weak square root `r`, every `x` satisfies
`2 • ((r x).val - u) = x.val - u`. -/
theorem thm_th_wsr_linear {G : Type*} [AddGroup G] [LinearOrder G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r)
    (x : UnitIntervalPseudoMV G u) :
    2 • ((r x).val - u) = x.val - u :=
  thm_th_wsr_total ⟨le_total⟩ hr x

/-- **Theorem 5.4**: On a representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` with a strict weak square root `r`, every `x` satisfies
`2 • ((r x).val - u) = x.val - u` (so `((x - u) / 2) + u` exists uniquely and equals `r x`),
and `M` is two-divisible (`IsNDivisible 2 M`). -/
theorem thm_th_wsr {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r) :
    (∀ x : UnitIntervalPseudoMV G u,
      2 • ((r x).val - u) = x.val - u ∧
      (∃! y : G, 2 • y = x.val - u) ∧
      ∀ y : G, 2 • y = x.val - u →
        ∃ (h0 : 0 ≤ y + u) (hu' : y + u ≤ u), r x = ⟨y + u, h0, hu'⟩) ∧
    IsNDivisible 2 (UnitIntervalPseudoMV G u) := by
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  have hmain : ∀ x : UnitIntervalPseudoMV G u, 2 • ((r x).val - u) = x.val - u := fun x ↦ by
    apply IsRepresentableLatticeGroup.primeSubdirectPi_injective (G := G)
    ext Q
    rw [LatticeAddMonoidHom.primeSubdirectPi_apply, LatticeAddMonoidHom.primeSubdirectPi_apply]
    have hdesc := quotientMkHom_strictWeakSquareRoot_of_isPrimeLatticeIdeal hu Q.1 hr
    have htotQ : Std.Total (α := G ⧸ Q.1) (· ≤ ·) :=
      QuotientAddGroup.instIsTotalOfIsPrimeLatticeIdeal Q.1
    have hQ := thm_th_wsr_total htotQ hdesc.1 (UnitIntervalPseudoMV.quotientMkHom Q.1 x)
    rw [hdesc.2 x, UnitIntervalPseudoMV.val_quotientMkHom_apply,
      UnitIntervalPseudoMV.val_quotientMkHom_apply] at hQ
    simpa only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul] using hQ
  refine ⟨fun x ↦ ?_, (isNDivisible_iff 2).mpr fun x ↦ ?_⟩
  · have hx := hmain x
    refine ⟨hx, ⟨(r x).val - u, hx, fun y hy ↦
        (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp
          (hy.trans hx.symm)⟩,
      fun y hy ↦ ?_⟩
    have hy_eq : y = (r x).val - u :=
      (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp (hy.trans hx.symm)
    have hyu : y + u = (r x).val := by rw [hy_eq, sub_add_cancel]
    exact ⟨hyu.symm ▸ (r x).val_nonneg, hyu.symm ▸ (r x).val_le_unit,
      UnitIntervalPseudoMV.ext hyu.symm⟩
  · let y : UnitIntervalPseudoMV G u := pNegL (r (pNegR x))
    have hy2 : 2 • y.val = x.val := by
      have hneg := hmain (pNegR x)
      rw [UnitIntervalPseudoMV.val_pNegR, add_sub_cancel_right] at hneg
      have hyval : y.val = -((r (pNegR x)).val - u) := by
        rw [UnitIntervalPseudoMV.val_pNegL, neg_sub]
      rw [hyval, two_nsmul_neg_eq, hneg, neg_neg]
    have hdef : IsPartialNSMulDefined 2 y := by
      rw [show (2 : ℕ) = 1 + 1 from rfl,
        UnitIntervalPseudoMV.isPartialNSMulDefined_succ_iff_nsmul_le]
      exact hy2.symm ▸ x.val_le_unit
    exact ⟨y, hdef, UnitIntervalPseudoMV.ext <|
      (UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hdef).trans hy2⟩

end StrictWeakSquareRoots

section DyadicEmbeddingAndCyclicElements

private lemma exists_nat_dyadic (q : dyadicUnitInterval) :
    ∃ p : ℕ × ℕ, p.1 ≤ 2 ^ p.2 ∧ q.1.val = (p.1 : ℚ) / 2 ^ p.2 := by
  obtain ⟨m, k, hk⟩ := mem_dyadicUnitInterval.mp q.2
  have hk0 : 0 ≤ k := by
    have hq0 : (0 : ℚ) ≤ (k : ℚ) / 2 ^ m := hk ▸ q.1.val_nonneg
    exact_mod_cast (div_nonneg_iff.mp hq0).elim (·.1) fun h ↦
      absurd h.2 (not_le.mpr (by positivity : (0 : ℚ) < 2 ^ m))
  have hkn : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0
  have hk1 : k.toNat ≤ 2 ^ m := by
    have hq1 : ((k.toNat : ℕ) : ℚ) / 2 ^ m ≤ 1 := by
      rw [hkn, ← hk]
      exact q.1.val_le_unit
    exact_mod_cast (div_le_one (by positivity : (0 : ℚ) < 2 ^ m)).mp hq1
  exact ⟨(k.toNat, m), hk1, by rw [hk, hkn]⟩

private lemma nsmul_strictMono_of_pos {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    {g : G} (hg : 0 < g) : StrictMono fun n : ℕ ↦ n • g :=
  strictMono_nat_of_lt_succ fun n ↦ (succ_nsmul g n).symm ▸ lt_add_of_pos_right (n • g) hg

private noncomputable def dyadicPowHalfStep {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u))
    (x : UnitIntervalPseudoMV G u) : UnitIntervalPseudoMV G u :=
  ((isTwoDivisible_iff.mp hdiv) x).choose

private noncomputable def dyadicPowHalf {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u)) (n : ℕ) :
    UnitIntervalPseudoMV G u :=
  (dyadicPowHalfStep hdiv)^[n] 1

private lemma dyadicPowHalf_succ_val {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u)) (n : ℕ) :
    2 • (dyadicPowHalf hdiv (n + 1)).val = (dyadicPowHalf hdiv n).val := by
  have hspec := ((isTwoDivisible_iff.mp hdiv) (dyadicPowHalf hdiv n)).choose_spec
  rw [dyadicPowHalf, Function.iterate_succ_apply']
  change 2 • (dyadicPowHalfStep hdiv (dyadicPowHalf hdiv n)).val = (dyadicPowHalf hdiv n).val
  rw [two_nsmul]
  dsimp only [dyadicPowHalfStep]
  rw [← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hspec.1, hspec.2]

private lemma two_pow_nsmul_dyadicPowHalf_add {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u)) (n d : ℕ) :
    2 ^ d • (dyadicPowHalf hdiv (n + d)).val = (dyadicPowHalf hdiv n).val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_nsmul, show n + (d + 1) = (n + d) + 1 from by omega,
      dyadicPowHalf_succ_val, ih]

private lemma two_pow_nsmul_dyadicPowHalf {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u)) (n : ℕ) :
    2 ^ n • (dyadicPowHalf hdiv n).val = u := by
  simpa only [Nat.zero_add, dyadicPowHalf, Function.iterate_zero, id_eq,
    UnitIntervalPseudoMV.val_one] using two_pow_nsmul_dyadicPowHalf_add hdiv 0 n

private lemma dyadic_nsmul_eq {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u))
    {i₁ m₁ i₂ m₂ : ℕ} (h : (i₁ : ℚ) / 2 ^ m₁ = (i₂ : ℚ) / 2 ^ m₂) :
    i₁ • (dyadicPowHalf hdiv m₁).val = i₂ • (dyadicPowHalf hdiv m₂).val := by
  have h1 : (0 : ℚ) < 2 ^ m₁ := by positivity
  have h2 : (0 : ℚ) < 2 ^ m₂ := by positivity
  have hnat : i₁ * 2 ^ m₂ = i₂ * 2 ^ m₁ := by
    exact_mod_cast (by field_simp at h; linarith : (i₁ : ℚ) * 2 ^ m₂ = i₂ * 2 ^ m₁)
  calc
    i₁ • (dyadicPowHalf hdiv m₁).val
      = i₁ • (2 ^ m₂ • (dyadicPowHalf hdiv (m₁ + m₂)).val) := by
        rw [two_pow_nsmul_dyadicPowHalf_add]
    _ = (i₁ * 2 ^ m₂) • (dyadicPowHalf hdiv (m₁ + m₂)).val := (mul_nsmul' _ _ _).symm
    _ = (i₂ * 2 ^ m₁) • (dyadicPowHalf hdiv (m₂ + m₁)).val := by rw [hnat, Nat.add_comm]
    _ = i₂ • (2 ^ m₁ • (dyadicPowHalf hdiv (m₂ + m₁)).val) := mul_nsmul' _ _ _
    _ = i₂ • (dyadicPowHalf hdiv m₂).val := by rw [two_pow_nsmul_dyadicPowHalf_add]

private noncomputable def dyadicEmbedding {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u)) :
    PseudoMVHom dyadicUnitInterval (UnitIntervalPseudoMV G u) := by
  let a := dyadicPowHalf hdiv
  let denom (q : dyadicUnitInterval) : ℕ := (exists_nat_dyadic q).choose.2
  let numer (q : dyadicUnitInterval) : ℕ := (exists_nat_dyadic q).choose.1
  have hval_le (m i : ℕ) (hi : i ≤ 2 ^ m) : i • (a m).val ≤ u :=
    (nsmul_le_nsmul_left (a m).val_nonneg hi).trans_eq (two_pow_nsmul_dyadicPowHalf hdiv m)
  let fn (q : dyadicUnitInterval) : UnitIntervalPseudoMV G u :=
    ⟨numer q • (a (denom q)).val, nsmul_nonneg (a _).val_nonneg _,
      hval_le _ _ (exists_nat_dyadic q).choose_spec.1⟩
  have hfn (q : dyadicUnitInterval) {m i : ℕ} (hq : q.1.val = (i : ℚ) / 2 ^ m) :
      (fn q).val = i • (a m).val :=
    dyadic_nsmul_eq hdiv ((exists_nat_dyadic q).choose_spec.2.symm.trans hq)
  refine
    { toFun := fn
      map_zero' := UnitIntervalPseudoMV.ext <| by
        rw [hfn (0 : dyadicUnitInterval) (m := 0) (i := 0) (by simp), zero_nsmul,
          UnitIntervalPseudoMV.val_zero]
      map_add' := fun q₁ q₂ ↦ UnitIntervalPseudoMV.ext <| by
        let i₁ := numer q₁; let m₁ := denom q₁
        let i₂ := numer q₂; let m₂ := denom q₂
        have hq₁ : q₁.1.val = (i₁ : ℚ) / 2 ^ m₁ := (exists_nat_dyadic q₁).choose_spec.2
        have hq₂ : q₂.1.val = (i₂ : ℚ) / 2 ^ m₂ := (exists_nat_dyadic q₂).choose_spec.2
        let k := m₁ + m₂; let p₁ := i₁ * 2 ^ m₂; let p₂ := i₂ * 2 ^ m₁
        have hq₁k : q₁.1.val = (p₁ : ℚ) / 2 ^ k := by
          have h2 : (2 : ℚ) ^ m₂ ≠ 0 := by positivity
          rw [hq₁, pow_add]; dsimp only [p₁, k]; push_cast; field_simp
        have hq₂k : q₂.1.val = (p₂ : ℚ) / 2 ^ k := by
          have h1 : (2 : ℚ) ^ m₁ ≠ 0 := by positivity
          rw [hq₂, pow_add]; dsimp only [p₂, k]; push_cast; field_simp
        have hsum_q : (q₁ + q₂).1.val = ((min (p₁ + p₂) (2 ^ k) : ℕ) : ℚ) / 2 ^ k := by
          change min (q₁.1.val + q₂.1.val) 1 = _
          rw [hq₁k, hq₂k]
          have hk0 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
          rcases le_total (p₁ + p₂) (2 ^ k) with hle | hle
          · have hle_q : (p₁ : ℚ) / 2 ^ k + (p₂ : ℚ) / 2 ^ k ≤ 1 := by
              rw [← add_div, div_le_one hk0]; exact_mod_cast hle
            rw [min_eq_left hle_q, min_eq_left hle]; push_cast; rw [add_div]
          · have hle_q : (1 : ℚ) ≤ (p₁ : ℚ) / 2 ^ k + (p₂ : ℚ) / 2 ^ k := by
              rw [← add_div, one_le_div hk0]; exact_mod_cast hle
            rw [min_eq_right hle_q, min_eq_right hle]; push_cast; rw [div_self hk0.ne']
        rw [hfn _ hsum_q, UnitIntervalPseudoMV.val_add, hfn _ hq₁k, hfn _ hq₂k, ← add_nsmul]
        rcases le_total (p₁ + p₂) (2 ^ k) with hle | hle
        · rw [min_eq_left hle, inf_eq_left.mpr (hval_le k (p₁ + p₂) hle)]
        · rw [min_eq_right hle, two_pow_nsmul_dyadicPowHalf hdiv k,
            inf_eq_right.mpr ((two_pow_nsmul_dyadicPowHalf hdiv k).symm.trans_le
              (nsmul_le_nsmul_left (a k).val_nonneg hle))]
      map_pNegL' := fun q ↦ UnitIntervalPseudoMV.ext <| by
        let i := numer q; let m := denom q
        have hq : q.1.val = (i : ℚ) / 2 ^ m := (exists_nat_dyadic q).choose_spec.2
        have hi : i ≤ 2 ^ m := (exists_nat_dyadic q).choose_spec.1
        have hnq : (pNegL q).1.val = ((2 ^ m - i : ℕ) : ℚ) / 2 ^ m := by
          change 1 - q.1.val = _; have hm0 : (2 : ℚ) ^ m ≠ 0 := by positivity
          rw [hq, Nat.cast_sub hi]; push_cast; field_simp
        rw [hfn _ hnq, UnitIntervalPseudoMV.val_pNegL, hfn _ hq]
        exact eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hi,
          two_pow_nsmul_dyadicPowHalf hdiv m])
      map_pNegR' := fun q ↦ UnitIntervalPseudoMV.ext <| by
        let i := numer q; let m := denom q
        have hq : q.1.val = (i : ℚ) / 2 ^ m := (exists_nat_dyadic q).choose_spec.2
        have hi : i ≤ 2 ^ m := (exists_nat_dyadic q).choose_spec.1
        have hnq : (pNegR q).1.val = ((2 ^ m - i : ℕ) : ℚ) / 2 ^ m := by
          change -q.1.val + 1 = _; have hm0 : (2 : ℚ) ^ m ≠ 0 := by positivity
          rw [hq, Nat.cast_sub hi]; push_cast; field_simp; ring
        rw [hfn _ hnq, UnitIntervalPseudoMV.val_pNegR, hfn _ hq]
        have hadd : i • (a m).val + (2 ^ m - i) • (a m).val = u := by
          rw [← add_nsmul, Nat.add_sub_cancel' hi, two_pow_nsmul_dyadicPowHalf hdiv m]
        exact (neg_add_eq_of_eq_add hadd.symm).symm }

private lemma dyadicEmbedding_val_eq {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u))
    (q : dyadicUnitInterval) {m i : ℕ} (hq : q.1.val = (i : ℚ) / 2 ^ m) :
    (dyadicEmbedding hdiv q).val = i • (dyadicPowHalf hdiv m).val :=
  dyadic_nsmul_eq hdiv ((exists_nat_dyadic q).choose_spec.2.symm.trans hq)

private lemma dyadicEmbedding_injective {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u))
    [Nontrivial (UnitIntervalPseudoMV G u)] :
    Function.Injective (dyadicEmbedding hdiv) := by
  intro q₁ q₂ heq
  obtain ⟨⟨i₁, m₁⟩, _, hq₁⟩ := exists_nat_dyadic q₁
  obtain ⟨⟨i₂, m₂⟩, _, hq₂⟩ := exists_nat_dyadic q₂
  let k := m₁ + m₂; let p₁ := i₁ * 2 ^ m₂; let p₂ := i₂ * 2 ^ m₁
  have hq₁k : q₁.1.val = (p₁ : ℚ) / 2 ^ k := by
    have h2 : (2 : ℚ) ^ m₂ ≠ 0 := by positivity
    rw [hq₁, pow_add]; dsimp only [p₁, k]; push_cast; field_simp
  have hq₂k : q₂.1.val = (p₂ : ℚ) / 2 ^ k := by
    have h1 : (2 : ℚ) ^ m₁ ≠ 0 := by positivity
    rw [hq₂, pow_add]; dsimp only [p₂, k]; push_cast; field_simp
  have hns : p₁ • (dyadicPowHalf hdiv k).val = p₂ • (dyadicPowHalf hdiv k).val := by
    rw [← dyadicEmbedding_val_eq hdiv q₁ hq₁k, ← dyadicEmbedding_val_eq hdiv q₂ hq₂k, heq]
  have h01 : (0 : UnitIntervalPseudoMV G u) ≠ 1 := by
    rw [← PseudoMVAlgebra.bot_eq_zero, ← PseudoMVAlgebra.top_eq_one]; exact bot_ne_top
  have hu_pos : (0 : G) < u := lt_of_le_of_ne Fact.out fun h0u ↦
    h01 (UnitIntervalPseudoMV.ext <| by
      simpa only [UnitIntervalPseudoMV.val_zero, UnitIntervalPseudoMV.val_one] using h0u)
  have hak_pos : (0 : G) < (dyadicPowHalf hdiv k).val :=
    lt_of_le_of_ne (dyadicPowHalf hdiv k).val_nonneg fun h0 ↦ hu_pos.ne' <| by
      rw [← two_pow_nsmul_dyadicPowHalf hdiv k, ← h0, nsmul_zero]
  exact Subtype.ext (UnitIntervalPseudoMV.ext <| by
    rw [hq₁k, hq₂k, (nsmul_strictMono_of_pos hak_pos).injective hns])

/-- **Theorem 5.5 (strict weak square root version)**: If `M = UnitIntervalPseudoMV G u` is a
nontrivial representable pseudo MV-algebra with a strict weak square root `r`, then `M` admits an
injective embedding from `dyadicUnitInterval` and a unique cyclic element of order `2 ^ n` for
every `n ≥ 1`. -/
theorem thm_th_D_strictWeak {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    [Nontrivial (UnitIntervalPseudoMV G u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r) :
    (∃ φ : PseudoMVHom dyadicUnitInterval (UnitIntervalPseudoMV G u), Function.Injective φ) ∧
      ∀ n : ℕ, 1 ≤ n → ∃! a : UnitIntervalPseudoMV G u, IsCyclicOfOrder (2 ^ n) a := by
  have hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u) := (thm_th_wsr hu hrep hr).2
  have huniq : HasUniqueRoots (UnitIntervalPseudoMV G u) := hrep.hasUniqueRoots
  refine ⟨⟨dyadicEmbedding hdiv, dyadicEmbedding_injective hdiv⟩, fun n _ ↦ ?_⟩
  let a := dyadicPowHalf hdiv n
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hdef : IsPartialNSMulDefined (2 ^ n) a := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, Nat.succ_eq_add_one, UnitIntervalPseudoMV.isPartialNSMulDefined_succ_iff_nsmul_le,
      ← Nat.succ_eq_add_one, ← hm]
    exact (two_pow_nsmul_dyadicPowHalf hdiv n).le
  have hcyc1 : (2 ^ n) • a = 1 := UnitIntervalPseudoMV.ext <|
    (UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hdef).trans
      (two_pow_nsmul_dyadicPowHalf hdiv n)
  have hcyc : IsCyclicOfOrder (2 ^ n) a := (isCyclicOfOrder_iff (2 ^ n) a).mpr ⟨hpos, hdef, hcyc1⟩
  refine ⟨a, hcyc, fun b hb ↦ ?_⟩
  obtain ⟨_, hbdef, hb1⟩ := (isCyclicOfOrder_iff (2 ^ n) b).mp hb
  exact huniq hpos hbdef hdef (hb1.trans hcyc1.symm)

/-- **Theorem 5.5**: If `M = UnitIntervalPseudoMV G u` is a nontrivial symmetric representable
pseudo MV-algebra with a strict square root `r`, then `M` embeds `dyadicUnitInterval` and has a
unique cyclic element of order `2 ^ n` for every `n ≥ 1`. -/
theorem thm_th_D {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    (_hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u))
    [Nontrivial (UnitIntervalPseudoMV G u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r) :
    (∃ φ : PseudoMVHom dyadicUnitInterval (UnitIntervalPseudoMV G u), Function.Injective φ) ∧
      ∀ n : ℕ, 1 ≤ n → ∃! a : UnitIntervalPseudoMV G u, IsCyclicOfOrder (2 ^ n) a :=
  thm_th_D_strictWeak hu hrep (IsStrictSquareRoot.isStrictWeakSquareRoot hr)

/-- Counterexample showing `[Nontrivial M]` (`0 ≠ 1`) is necessary for embedding
`dyadicUnitInterval` in Theorem 5.5: `UnitIntervalPseudoMV PUnit 0` satisfies all hypotheses
except nontriviality, yet embeds no nontrivial algebra. -/
theorem not_thm_th_D_without_nontrivial :
    ¬ ∀ (G : Type) [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
      (u : G) [Fact (0 ≤ u)], Order.IsStrongOrderUnit u →
      IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) →
      IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) →
      HasStrictSquareRoot (UnitIntervalPseudoMV G u) →
      ∃ φ : PseudoMVHom dyadicUnitInterval (UnitIntervalPseudoMV G u),
        Function.Injective φ := by
  intro h
  let instAddLeft : AddLeftMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
  let instAddRight : AddRightMono PUnit.{1} := ⟨fun _ _ _ _ ↦ le_rfl⟩
  let instFact : Fact ((0 : PUnit.{1}) ≤ 0) := ⟨le_rfl⟩
  let M := UnitIntervalPseudoMV PUnit.{1} 0
  have hu : Order.IsStrongOrderUnit (0 : PUnit.{1}) := ⟨le_rfl, fun _ ↦ ⟨1, le_rfl⟩⟩
  have hsub : Subsingleton M := ⟨fun _ _ ↦ UnitIntervalPseudoMV.ext rfl⟩
  have hrep : IsRepresentablePseudoMV M :=
    isRepresentablePseudoMV_of_add_comm fun _ _ ↦ Subsingleton.elim _ _
  have hsym : IsSymmetricPseudoMV M :=
    isSymmetricPseudoMV_of_add_comm fun _ _ ↦ Subsingleton.elim _ _
  have hstrict : HasStrictSquareRoot M :=
    ⟨id, isSquareRoot_id_of_subsingleton, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := h PUnit.{1} 0 hu hrep hsym hstrict
  let x₀ : dyadicUnitInterval :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, mem_dyadicUnitInterval.mpr ⟨1, 1, by norm_num⟩⟩
  have heq : x₀ = 0 := hφ (Subsingleton.elim _ _)
  have hval := congrArg (fun z : dyadicUnitInterval ↦ z.1.val) heq
  norm_num [x₀] at hval

end DyadicEmbeddingAndCyclicElements

section SymmetryAndStrictCharacterization

/-- **Theorem 5.6**: If a representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` (`hu : Order.IsStrongOrderUnit u`) admits a strict square root `r`,
then `M` is symmetric, `2`-divisible, and `(r 0).val` is a central half of `u`. -/
theorem thm_th_sym {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (_hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictSquareRoot r) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ∧
      IsNDivisible 2 (UnitIntervalPseudoMV G u) ∧
      ∃ h : G, 2 • h = u ∧ h ∈ AddSubgroup.center G :=
  ⟨hr.isSymmetricPseudoMV,
    hr.isSquareRoot.isStrictSquareRoot_iff_isNDivisible_two.mp hr,
    ⟨(r 0).val,
      UnitIntervalPseudoMV.two_nsmul_val_apply_zero_of_isStrictSquareRoot hr,
      UnitIntervalPseudoMV.val_apply_zero_mem_center_of_isStrongOrderUnit hu hr.isSquareRoot⟩⟩

private lemma two_nsmul_eq_of_center {G : Type*} [AddGroup G] {a b : G}
    (hb : b ∈ AddSubgroup.center G) : 2 • (a + b) = 2 • a + 2 • b := by
  have hc := AddSubgroup.mem_center_iff.mp hb
  calc
    2 • (a + b) = (a + b) + (a + b) := two_nsmul _
    _ = a + (b + a) + b := by simp only [add_assoc]
    _ = a + (a + b) + b := by rw [hc a]
    _ = 2 • a + 2 • b := by simp only [two_nsmul, add_assoc]

/-- **Corollary 5.7 (4)**: If `M = UnitIntervalPseudoMV G u` is representable,
`2`-divisible, and admits a central element `h` with `2 • h = u`, then every strict weak square
root on `M` is a full square root (and hence a strict square root). -/
theorem cor_co_strict_4 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    (_hdiv : IsNDivisible 2 (UnitIntervalPseudoMV G u))
    (hcent : ∃ h : G, 2 • h = u ∧ h ∈ AddSubgroup.center G) :
    ∀ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u,
      IsStrictWeakSquareRoot r → IsSquareRoot r := by
  intro r hr
  have hw := ((isStrictWeakSquareRoot_iff r).mp hr).1
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  obtain ⟨h, hh2, hhcent⟩ := hcent
  have hu_cent : u ∈ AddSubgroup.center G := hh2 ▸ two_nsmul h ▸ add_mem hhcent hhcent
  have hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
    (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mp hu_cent
  have hwsr := (thm_th_wsr hu hrep hr).1
  have hr0_val : (r 0).val = h := (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff
    (by decide : 0 < 2)).mp ((unitInterval_two_nsmul_apply_zero hr).trans hh2.symm)
  have h2x (x : UnitIntervalPseudoMV G u) : 2 • (r x).val = x.val + u := by
    have hx := (hwsr x).1
    rw [sub_eq_add_neg, two_nsmul_eq_of_center (neg_mem hu_cent), two_nsmul_neg_eq,
      ← sub_eq_add_neg] at hx
    have hrhs : x.val - u = (x.val + u) - 2 • u := by
      rw [two_nsmul, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_neg_cancel_right]
    exact sub_left_inj.mp (hx.trans hrhs)
  have hL (x : UnitIntervalPseudoMV G u) : r (pNegL x) = pImpL (r x) (r 0) := by
    have hle_u : u - (r x).val + (r 0).val ≤ u :=
      (add_le_add (sub_le_sub_left (UnitIntervalPseudoMV.le_def.mp (hw.apply_zero_le x)) u)
        le_rfl).trans_eq (sub_add_cancel u (r 0).val)
    apply UnitIntervalPseudoMV.ext
    rw [UnitIntervalPseudoMV.val_pImpL, inf_eq_left.mpr hle_u, hr0_val]
    refine (IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp ?_
    rw [h2x (pNegL x), UnitIntervalPseudoMV.val_pNegL]
    have hcom : -(r x).val + u = u + -(r x).val := AddSubgroup.mem_center_iff.mp hu_cent _
    have hneg_2r : -(r x).val + -(r x).val = -u + -x.val := by
      rw [← neg_add_rev, ← two_nsmul, h2x x, neg_add_rev]
    symm; calc
      2 • (u - (r x).val + h)
        = ((u + -(r x).val) + (u + -(r x).val)) + u := by
          rw [two_nsmul_eq_of_center hhcent, hh2, two_nsmul, sub_eq_add_neg]
      _ = u + (-(r x).val + u) + -(r x).val + u := by simp only [add_assoc]
      _ = (u + u) + (-(r x).val + -(r x).val) + u := by rw [hcom]; simp only [add_assoc]
      _ = (u - x.val) + u := by
          rw [hneg_2r]; simp only [sub_eq_add_neg, add_assoc, add_neg_cancel_left]
  refine ⟨hw, fun x ↦ ⟨hL x, ?_⟩⟩
  have hsymL : pNegR x = pNegL x := (isSymmetricPseudoMV_iff.mp hsym x).symm
  have hsymR : pNegR (r x) = pNegL (r x) := (isSymmetricPseudoMV_iff.mp hsym (r x)).symm
  rw [hsymL, hL x, pImpR_def, pImpL_def, hsymR]
  exact UnitIntervalPseudoMV.ext <| by
    rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add,
      UnitIntervalPseudoMV.val_pNegL, hr0_val, ← AddSubgroup.mem_center_iff.mp hhcent _]

private lemma range_eq_icc_of_isStrictWeakSquareRoot {G : Type*} [AddGroup G] [Lattice G]
    [AddLeftMono G] [AddRightMono G] {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u))
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u} (hr : IsStrictWeakSquareRoot r) :
    2 • (r 0).val = u ∧ Set.range r = Set.Icc (r 0) 1 := by
  have hw := ((isStrictWeakSquareRoot_iff r).mp hr).1
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  have hr02 : 2 • (r 0).val = u := unitInterval_two_nsmul_apply_zero hr
  have hwsr := (thm_th_wsr hu hrep hr).1
  refine ⟨hr02, Set.Subset.antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨hw.apply_zero_le x, le_one (r x)⟩) ?_⟩
  intro y ⟨hy0, _⟩
  refine ⟨pMul y y, ?_⟩
  have hc_le : (r 0).val ≤ y.val := UnitIntervalPseudoMV.le_def.mp hy0
  have h0_le : 0 ≤ y.val - u + y.val := by
    have h1 : 0 ≤ y.val - (r 0).val := sub_nonneg.mpr hc_le
    have h2 : 0 ≤ -(r 0).val + y.val := by
      simpa only [neg_add_cancel] using add_le_add (le_refl (-(r 0).val)) hc_le
    have hneg_u : -u = -((r 0).val + (r 0).val) :=
      congrArg Neg.neg ((two_nsmul _).symm.trans hr02).symm
    have heq : y.val - u + y.val = (y.val - (r 0).val) + (-(r 0).val + y.val) := by
      rw [sub_eq_add_neg, hneg_u, neg_add_rev]
      simp only [add_assoc, sub_eq_add_neg]
    exact heq ▸ add_nonneg h1 h2
  have hyy_val : (pMul y y).val = 2 • (y.val - u) + u := by
    rw [UnitIntervalPseudoMV.val_pMul, sup_eq_left.mpr h0_le, two_nsmul, add_assoc, sub_add_cancel]
  have h2eq : 2 • ((r (pMul y y)).val - u) = 2 • (y.val - u) := by
    rw [(hwsr (pMul y y)).1, hyy_val, add_sub_cancel_right]
  exact UnitIntervalPseudoMV.ext (sub_left_inj.mp
    ((IsRepresentableLatticeGroup.nsmul_eq_nsmul_iff (by decide : 0 < 2)).mp h2eq))

/-- **Corollary 5.7 (2)**: A representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` admits a strict weak square root if and only if it is `2`-divisible,
and every strict weak square root `r` satisfies `2 • (r 0).val = u` and
`Set.range r = Set.Icc (r 0) 1`. -/
theorem cor_co_strict_2 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u)) :
    (HasStrictWeakSquareRoot (UnitIntervalPseudoMV G u) ↔
      IsNDivisible 2 (UnitIntervalPseudoMV G u)) ∧
      (∀ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u,
        IsStrictWeakSquareRoot r → 2 • (r 0).val = u ∧ Set.range r = Set.Icc (r 0) 1) := by
  have hrepG : IsRepresentableLatticeGroup G :=
    (UnitIntervalPseudoMV.isRepresentableLatticeGroup_iff_isRepresentablePseudoMV hu).mpr hrep
  refine ⟨⟨fun h ↦ let ⟨_, hr⟩ := (hasStrictWeakSquareRoot_iff).mp h; (thm_th_wsr hu hrep hr).2,
      fun hdiv ↦ ?_⟩, fun r hr ↦ range_eq_icc_of_isStrictWeakSquareRoot hu hrep hr⟩
  let halfM (x : UnitIntervalPseudoMV G u) := ((isTwoDivisible_iff.mp hdiv) x).choose
  have hhalfM (x : UnitIntervalPseudoMV G u) : 2 • (halfM x).val = x.val := by
    have hs := ((isTwoDivisible_iff.mp hdiv) x).choose_spec
    rw [two_nsmul, ← UnitIntervalPseudoMV.val_add_of_isPartialAddDefined hs.1, hs.2]
  let r (x : UnitIntervalPseudoMV G u) := pNegR (halfM (pNegL x))
  have hr_val (x : UnitIntervalPseudoMV G u) : 2 • ((r x).val - u) = x.val - u := by
    change 2 • ((-(halfM (pNegL x)).val + u) - u) = x.val - u
    rw [add_sub_cancel_right, two_nsmul_neg_eq, hhalfM, UnitIntervalPseudoMV.val_pNegL, neg_sub]
  refine (hasStrictWeakSquareRoot_iff).mpr ⟨r, (isStrictWeakSquareRoot_iff r).mpr
      ⟨(isWeakSquareRoot_iff r).mpr ⟨fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩, ?_⟩⟩
  · apply UnitIntervalPseudoMV.ext
    have hval : (r x).val - u + (r x).val = x.val := by
      rw [← sub_add_cancel x.val u, ← hr_val x, two_nsmul, add_assoc, sub_add_cancel]
    rw [UnitIntervalPseudoMV.val_pMul, hval, sup_eq_left.mpr x.val_nonneg]
  · rw [UnitIntervalPseudoMV.le_def]
    have hle : 2 • (y.val - u) ≤ 2 • ((r x).val - u) := by
      rw [hr_val x, two_nsmul, le_sub_iff_add_le, add_assoc, sub_add_cancel]
      exact le_sup_left.trans ((UnitIntervalPseudoMV.val_pMul y y).symm.trans_le
        (UnitIntervalPseudoMV.le_def.mp hxy))
    exact (sub_add_cancel y.val u ▸
      (add_le_add ((IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp hle)
        le_rfl : (y.val - u) + u ≤ ((r x).val - u) + u)).trans_eq (sub_add_cancel _ u)
  · apply UnitIntervalPseudoMV.ext
    have h0 : 2 • (halfM (pNegL (0 : UnitIntervalPseudoMV G u))).val = u := by
      rw [hhalfM, UnitIntervalPseudoMV.val_pNegL, UnitIntervalPseudoMV.val_zero, sub_zero]
    have h1 : -(halfM (pNegL 0)).val + u = (halfM (pNegL 0)).val := by
      rw [neg_add_eq_iff_eq_add, ← two_nsmul, h0]
    change -(halfM (pNegL (0 : UnitIntervalPseudoMV G u))).val + u =
      u - (-(halfM (pNegL (0 : UnitIntervalPseudoMV G u))).val + u)
    rw [h1, eq_sub_iff_add_eq, ← two_nsmul, h0]

/-- **Corollary 5.7 (1)**: A representable unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV G u` has a strict square root if and only if it is `2`-divisible and `u`
has a central half `h ∈ AddSubgroup.center G` with `2 • h = u`. Whenever `IsStrictSquareRoot r`,
`M` is symmetric, `2 • (r 0).val = u`, and `Set.range r = Set.Icc (r 0) 1`. -/
theorem cor_co_strict_1 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u)) :
    (HasStrictSquareRoot (UnitIntervalPseudoMV G u) ↔
      IsNDivisible 2 (UnitIntervalPseudoMV G u) ∧
        ∃ h : G, 2 • h = u ∧ h ∈ AddSubgroup.center G) ∧
      (∀ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u,
        IsStrictSquareRoot r →
        IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ∧
          2 • (r 0).val = u ∧ Set.range r = Set.Icc (r 0) 1) := by
  refine ⟨⟨fun ⟨r, hr⟩ ↦ ⟨(thm_th_sym hu hrep hr).2.1, (thm_th_sym hu hrep hr).2.2⟩,
      fun ⟨hdiv, hcent⟩ ↦ ?_⟩, fun r hr ↦ ?_⟩
  · obtain ⟨r, hrw⟩ := (hasStrictWeakSquareRoot_iff).mp ((cor_co_strict_2 hu hrep).1.mpr hdiv)
    exact ⟨r, cor_co_strict_4 hu hrep hdiv hcent r hrw, ((isStrictWeakSquareRoot_iff r).mp hrw).2⟩
  · exact ⟨hr.isSymmetricPseudoMV,
      UnitIntervalPseudoMV.two_nsmul_val_apply_zero_of_isStrictSquareRoot hr,
      hr.isSquareRoot.range_eq_icc⟩

/-- **Corollary 5.7 (3)**: In Theorems 5.2 and 5.3, the hypothesis
`IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)` is superfluous. -/
theorem cor_co_strict_3 {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hrep : IsRepresentablePseudoMV (UnitIntervalPseudoMV G u)) :
    (∀ {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u},
      IsStrictSquareRoot r → ∀ x : UnitIntervalPseudoMV G u,
        (∃! y : G, 2 • y = x.val + u) ∧
        (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = x.val + u) ∧
        2 • (r x).val = x.val + u) ∧
      (∀ {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u},
        IsSquareRoot r → ∀ x : UnitIntervalPseudoMV G u,
          let w := pMul (pNegL (r 0)) (pNegL (r 0))
          let h := r (x ⊓ pNegL w) ⊓ pNegL w
          (∃! y : UnitIntervalPseudoMV G u, 2 • y.val = (x ⊓ pNegL w).val + (pNegL w).val) ∧
            (∃! y : G, 2 • y = (x ⊓ pNegL w).val + (pNegL w).val) ∧
            2 • h.val = (x ⊓ pNegL w).val + (pNegL w).val ∧
            r x = (x ⊓ w) ⊔ h) :=
  ⟨fun hr x ↦ thm_7_2_of_isStrictSquareRoot hu hrep hr x,
    fun hr x ↦ thm_7_3_of_isSquareRoot hu hrep hr x⟩

/-- **Proposition 5.8**: For any unital $\ell$-group `(G, u)` with a `2`-divisible halving
map `half`, unique $n$-th roots (`1 ≤ n`), and `half x ≤ half u` on `[0, u]`, existence of a
strict square root on `UnitIntervalPseudoMV G u` implies `IsSymmetricPseudoMV` and
`half u ∈ AddSubgroup.center G`. -/
theorem prop_pr_symm {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) (half : G → G)
    (hhalf : ∀ g : G, 2 • half g = g)
    (huniq : ∀ {n : ℕ}, 1 ≤ n → Function.Injective (fun g : G ↦ n • g))
    (_hle : ∀ x : G, 0 ≤ x → x ≤ u → half x ≤ half u)
    (hstrict : HasStrictSquareRoot (UnitIntervalPseudoMV G u)) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) ∧ half u ∈ AddSubgroup.center G := by
  obtain ⟨r, hr⟩ := hstrict
  have hr0_eq : half u = (r 0).val := huniq (by decide : 1 ≤ 2) <|
    (hhalf u).trans (UnitIntervalPseudoMV.two_nsmul_val_apply_zero_of_isStrictSquareRoot hr).symm
  refine ⟨hr.isSymmetricPseudoMV, hr0_eq ▸
    UnitIntervalPseudoMV.val_apply_zero_mem_center_of_isStrongOrderUnit hu hr.isSquareRoot⟩

end SymmetryAndStrictCharacterization

end

end Papers.arxiv_2210_09350
