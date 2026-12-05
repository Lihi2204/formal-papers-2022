module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13040.BounceZeta
public import Papers.arxiv_2212_13040.LacToPoset
public import Papers.arxiv_2212_13040.PointDyck
public import Papers.arxiv_2212_13040.PosetToLac
public import Papers.arxiv_2212_13040.SteepBijection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2212_13040.TreePosetBijection

/-!
# The Area-Vector Poset Bijection and the Main Zeta Identity

Formalizes the area-vector poset construction $\Phi_{\mathrm{area}}$ (`LatDyckPoset`, `latdyck`),
its factorization $\Phi_{\mathrm{area}} = \Xi_{\mathrm{poset}} \circ \Lambda_{\mathrm{steep}}$ and
bijectivity, and the main theorem $\Psi_{\mathrm{point}} \circ \Phi_{\mathrm{area}} = \zeta$ from
Section 4 of Wenjie Fang, *Bijective proof of a conjecture on unit interval posets*
(`arXiv:2212.13040`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Area-vector poset**: `LatDyckPoset`, `LatDyckPoset.toPoset`, `LatDyckPoset.card`,
  `latDyckPoset_le_iff`, `latDyckPoset_lt_iff`, `LatDyckPoset.toPoset_le_iff`,
  `LatDyckPoset.toPoset_lt_iff`.
- **Order isomorphism and canonical unit interval poset**:
  `latdyckPosetOrderIsoLactoposetSteep`, `latdyckPosetOrderIsoLactoposetSteep_apply`,
  `latdyckPosetOrderIsoLactoposetSteep_symm_apply`, `isUnitIntervalOrder_latDyckPoset`,
  `existsUnique_unitIntervalPoset_orderIso_latDyckPoset`, `latdyck`, `latdyckPoset_orderIso`,
  `eq_latdyck_of_orderIso`, `latdyck_eq_iff_orderIso`, `latdyck_eq_lactoposet_steeptolac`,
  `latdyck_eq_lactoposet_comp_steeptolac`, `latdyckEquiv`, `latdyckEquiv_apply`,
  `latdyckEquiv_symm_apply`, `latdyck_bijective`.
- **Main zeta identity**: `pointdyck_latdyck`, `pointdyck_comp_latdyck`.
- **Concrete witnesses (`n = 3`)**: `dyckThreeUUDDUD`, `dyckThreeUUDDUD_toList`,
  `dyckThreeUUDDUD_areaVec`, `latdyck_dyckThreeUUDDUD`, `zetaMap_dyckThreeUUDDUD_toList`,
  `zetaMap_dyckThreeUUDDUD_ne_self`, `pointdyck_latdyck_dyckThreeUUDDUD`,
  `not_exists_strictMono_realization_id_dyckThreeUUDDUD`,
  `not_exists_unitIntervalPoset_id_dyckThreeUUDDUD`.

## Source correspondence

- `unit-interval-order.tex` (Section 4):
  - `\label{constr:latdyck}`: `LatDyckPoset`, `latdyck`, `latdyckPoset_orderIso`,
    `latdyck_eq_iff_orderIso`.
  - `\label{prop:latdyck}`: `isUnitIntervalOrder_latDyckPoset`,
    `existsUnique_unitIntervalPoset_orderIso_latDyckPoset`, `latdyckEquiv`, `latdyck_bijective`.
  - `\label{prop:latdyck-steep}`: `latdyckPosetOrderIsoLactoposetSteep`,
    `latdyck_eq_lactoposet_steeptolac`, `latdyck_eq_lactoposet_comp_steeptolac` (with the
    necessity of the implicit relabeling noted at `unit-interval-order.tex:216` witnessed by
    `not_exists_strictMono_realization_id_dyckThreeUUDDUD`).
  - `\label{thm:main-zeta}`: `pointdyck_latdyck`, `pointdyck_comp_latdyck`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

open PaperLib

/-! ### 1. The Area-Vector Poset on `Fin n` -/

section LatDyckPoset

/-- The poset on `Fin n` associated to a Dyck word `d` of semilength `n` via its area vector
`a = DyckWord.equivDyckAreaVec n d`, where `i < j` iff `a i + 2 ≤ a j` or
`(a i + 1 = a j ∧ i < j)`. -/
@[expose] def LatDyckPoset {n : ℕ} (_d : { d : DyckWord // d.semilength = n }) : Type := Fin n

/-- Canonical equivalence from `Fin n` to `LatDyckPoset d`. -/
@[expose] def LatDyckPoset.toPoset {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    Fin n ≃ LatDyckPoset d :=
  Equiv.refl _

/-- `Fintype` instance on `LatDyckPoset d` inherited from `Fin n`. -/
instance {n : ℕ} (d : { d : DyckWord // d.semilength = n }) : Fintype (LatDyckPoset d) :=
  inferInstanceAs (Fintype (Fin n))

/-- `DecidableEq` instance on `LatDyckPoset d` inherited from `Fin n`. -/
instance {n : ℕ} (d : { d : DyckWord // d.semilength = n }) : DecidableEq (LatDyckPoset d) :=
  inferInstanceAs (DecidableEq (Fin n))

/-- The ground set `LatDyckPoset d` has cardinality `n`. -/
@[simp]
lemma LatDyckPoset.card {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    Fintype.card (LatDyckPoset d) = n :=
  Fintype.card_fin n

/-- Partial order on `LatDyckPoset d` induced by the Dyck area vector `a` of `d`:
`x < y` iff `a x + 2 ≤ a y` or `(a x + 1 = a y ∧ x < y)`. -/
instance {n : ℕ} (d : { d : DyckWord // d.semilength = n }) : PartialOrder (LatDyckPoset d) where
  le x y :=
    x = y ∨
      (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 2 ≤
        (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∨
      ((DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 1 =
        (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∧
        (LatDyckPoset.toPoset d).symm x < (LatDyckPoset.toPoset d).symm y)
  lt x y :=
    (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 2 ≤
      (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∨
    ((DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 1 =
      (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∧
      (LatDyckPoset.toPoset d).symm x < (LatDyckPoset.toPoset d).symm y)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · refine Or.inr (Or.inl ?_)
        rcases hxy with h1 | ⟨h1, _⟩ <;> rcases hyz with h2 | ⟨h2, _⟩ <;> omega
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exfalso
        rcases hxy with h1 | ⟨h1, _⟩ <;> rcases hyx with h2 | ⟨h2, _⟩ <;> omega
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      refine ⟨Or.inr hxy, fun hyx ↦ ?_⟩
      rcases hyx with rfl | hyx
      · rcases hxy with h1 | ⟨h1, _⟩ <;> omega
      · rcases hxy with h1 | ⟨h1, _⟩ <;> rcases hyx with h2 | ⟨h2, _⟩ <;> omega
    · rintro ⟨rfl | hxy, hyx⟩
      · exact absurd (Or.inl rfl) hyx
      · exact hxy

/-- Characterization of `≤` in `LatDyckPoset d`. -/
lemma latDyckPoset_le_iff {n : ℕ} {d : { d : DyckWord // d.semilength = n }}
    {x y : LatDyckPoset d} :
    x ≤ y ↔
      x = y ∨
        (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 2 ≤
          (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∨
        ((DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 1 =
          (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∧
          (LatDyckPoset.toPoset d).symm x < (LatDyckPoset.toPoset d).symm y) :=
  Iff.rfl

/-- Characterization of `<` in `LatDyckPoset d`. -/
lemma latDyckPoset_lt_iff {n : ℕ} {d : { d : DyckWord // d.semilength = n }}
    {x y : LatDyckPoset d} :
    x < y ↔
      (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 2 ≤
        (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∨
      ((DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm x) + 1 =
        (DyckWord.equivDyckAreaVec n d).1 ((LatDyckPoset.toPoset d).symm y) ∧
        (LatDyckPoset.toPoset d).symm x < (LatDyckPoset.toPoset d).symm y) :=
  Iff.rfl

/-- Characterization of `≤` on `LatDyckPoset.toPoset d`. -/
@[simp]
lemma LatDyckPoset.toPoset_le_iff {n : ℕ} {d : { d : DyckWord // d.semilength = n }}
    (i j : Fin n) :
    LatDyckPoset.toPoset d i ≤ LatDyckPoset.toPoset d j ↔
      i = j ∨
        (DyckWord.equivDyckAreaVec n d).1 i + 2 ≤ (DyckWord.equivDyckAreaVec n d).1 j ∨
        ((DyckWord.equivDyckAreaVec n d).1 i + 1 = (DyckWord.equivDyckAreaVec n d).1 j ∧ i < j) :=
  Iff.rfl

/-- Characterization of `<` on `LatDyckPoset.toPoset d`. -/
@[simp]
lemma LatDyckPoset.toPoset_lt_iff {n : ℕ} {d : { d : DyckWord // d.semilength = n }}
    (i j : Fin n) :
    LatDyckPoset.toPoset d i < LatDyckPoset.toPoset d j ↔
      (DyckWord.equivDyckAreaVec n d).1 i + 2 ≤ (DyckWord.equivDyckAreaVec n d).1 j ∨
      ((DyckWord.equivDyckAreaVec n d).1 i + 1 = (DyckWord.equivDyckAreaVec n d).1 j ∧ i < j) :=
  Iff.rfl

end LatDyckPoset

/-! ### 2. Order Isomorphism with `lactoposet n (steeptolac n d)` and `latdyck` -/

section IsomorphismAndBijection

private lemma list_lex_lt_asymm {p q : List ℕ} (h1 : List.Lex (· < ·) p q)
    (h2 : List.Lex (· < ·) q p) : False := by
  induction h1 with
  | nil => cases h2
  | @rel a l₁ b l₂ hab =>
    cases h2 with
    | rel hba => exact Nat.lt_asymm hab hba
    | cons _ => exact Nat.lt_irrefl a hab
  | @cons a l₁ l₂ _ ih =>
    cases h2 with
    | rel hba => exact Nat.lt_irrefl a hba
    | cons h2' => exact ih h2'

private lemma bfsEquiv_symm_le_iff_eq_or_lex {n : ℕ} (t : PlaneTree n)
    {u w : NonRootNode t.val} (hlen : u.1.length = w.1.length) :
    (bfsEquiv t).symm u ≤ (bfsEquiv t).symm w ↔
      w.1 = u.1 ∨ List.Lex (· < ·) w.1 u.1 := by
  let ki : Fin n := (bfsEquiv t).symm u
  let p : Fin n := (bfsEquiv t).symm w
  have hu : bfsEquiv t ki = u := (bfsEquiv t).apply_symm_apply u
  have hw : bfsEquiv t p = w := (bfsEquiv t).apply_symm_apply w
  have hpw := List.pairwise_iff_getElem.mp (bfsList_pairwise_order t.val)
  have hbfs_len : (bfsList t.val).length = n := by
    rw [bfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left
      have huw : u = w := by
        rw [← hu, ← hw]
        exact congrArg (bfsEquiv t) heq
      exact congrArg Subtype.val huw.symm
    · right
      have hord := hpw ki.1 p.1 (by have := ki.2; omega) (by have := p.2; omega) hlt
      rw [← bfsEquiv_apply_val t ki, ← bfsEquiv_apply_val t p, hu, hw] at hord
      rcases hord with hlen_lt | ⟨_, hlex⟩
      · omega
      · exact hlex
  · rintro (heq | hlex)
    · have hwu : w = u := NonRootNode.ext heq
      have hpki : p = ki := congrArg (bfsEquiv t).symm hwu
      exact hpki.symm.le
    · by_contra hnot
      have hlt : p < ki := lt_of_not_ge hnot
      have hord := hpw p.1 ki.1 (by have := p.2; omega) (by have := ki.2; omega) hlt
      rw [← bfsEquiv_apply_val t p, ← bfsEquiv_apply_val t ki, hw, hu] at hord
      rcases hord with hlen_lt | ⟨_, hlex'⟩
      · omega
      · exact list_lex_lt_asymm hlex hlex'

/-- Explicit order isomorphism from `LatDyckPoset d` to `(lactoposet n (steeptolac n d)).Elem`,
transporting DFS indices on `steeptolac n d` to BFS indices on `lactoposet n (steeptolac n d)`. -/
noncomputable def latdyckPosetOrderIsoLactoposetSteep (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) :
    LatDyckPoset d ≃o (lactoposet n (steeptolac n d)).Elem where
  toEquiv :=
    (LatDyckPoset.toPoset d).symm.trans
      ((dfsEquiv (steeptolac n d)).trans
        ((bfsEquiv (steeptolac n d)).symm.trans (lactoposet n (steeptolac n d)).toElem))
  map_rel_iff' := by
    intro x y
    let t := steeptolac n d
    let i : Fin n := (LatDyckPoset.toPoset d).symm x
    let j : Fin n := (LatDyckPoset.toPoset d).symm y
    have hx : x = LatDyckPoset.toPoset d i := ((LatDyckPoset.toPoset d).apply_symm_apply x).symm
    have hy : y = LatDyckPoset.toPoset d j := ((LatDyckPoset.toPoset d).apply_symm_apply y).symm
    let u : NonRootNode t.val := dfsEquiv t i
    let v : NonRootNode t.val := dfsEquiv t j
    let ki : Fin n := (bfsEquiv t).symm u
    let kj : Fin n := (bfsEquiv t).symm v
    have hki_u : bfsEquiv t ki = u := (bfsEquiv t).apply_symm_apply u
    have hkj_v : bfsEquiv t kj = v := (bfsEquiv t).apply_symm_apply v
    change (lactoposet n t).toElem ki ≤ (lactoposet n t).toElem kj ↔ x ≤ y
    rw [hx, hy, UnitIntervalPoset.toElem_le_iff, LatDyckPoset.toPoset_le_iff]
    by_cases hij : i = j
    · subst hij
      exact iff_of_true (((lactoposet n t).toElem_le_iff ki ki).mp le_rfl) (Or.inl rfl)
    · have hkij : ki ≠ kj := fun heq ↦
        hij ((dfsEquiv t).injective ((bfsEquiv t).symm.injective heq))
      have hu_len : u.1.length = (DyckWord.equivDyckAreaVec n d).1 i + 1 :=
        depth_dfsEquiv_steeptolac n d i
      have hv_len : v.1.length = (DyckWord.equivDyckAreaVec n d).1 j + 1 :=
        depth_dfsEquiv_steeptolac n d j
      constructor
      · intro hrel
        right
        have hcoord : nodeCoord t u + 1 < nodeCoord t v := by
          have hr := ((lactoposet_realization_spec t ki kj).mp hrel).resolve_left hkij
          rwa [hki_u, hkj_v] at hr
        have hu_gt := nodeCoord_gt_depth t u
        have hv_lt := nodeCoord_lt_depth_add_one t v
        have hlen_lt : u.1.length < v.1.length := by
          by_contra hge
          have hle_r : (v.1.length : ℝ) ≤ (u.1.length : ℝ) := by
            exact_mod_cast Nat.not_lt.mp hge
          linarith
        have harea_le :
            (DyckWord.equivDyckAreaVec n d).1 i + 1 ≤ (DyckWord.equivDyckAreaVec n d).1 j := by
          omega
        rcases lt_or_eq_of_le harea_le with hgt2 | heq1
        · exact Or.inl (by omega)
        · right
          refine ⟨heq1, ?_⟩
          have hdepth : v.1.length = u.1.length + 1 := by omega
          obtain ⟨p, hp_eq, hkip⟩ :=
            (lactoposet_rel_iff_le_parent t ki kj).mp ⟨hrel, hkij⟩
          rw [hkj_v] at hp_eq
          let w : NonRootNode t.val := bfsEquiv t p
          have hw_len : u.1.length = w.1.length := by
            have hd := List.length_dropLast (xs := v.1)
            rw [← parentPath_val, hp_eq] at hd
            change w.1.length = v.1.length - 1 at hd
            omega
          have hkip' : (bfsEquiv t).symm u ≤ (bfsEquiv t).symm w := by
            simpa [ki, w] using hkip
          have hlex_or := (bfsEquiv_symm_le_iff_eq_or_lex t hw_len).mp hkip'
          rw [← hp_eq] at hlex_or
          exact (dfsEquiv_steeptolac_lt_iff n d hdepth).mpr hlex_or
      · rintro (rfl | hgap | ⟨hstep, hij_lt⟩)
        · exact absurd rfl hij
        · rw [lactoposet_realization_spec, hki_u, hkj_v]
          right
          have hu_lt := nodeCoord_lt_depth_add_one t u
          have hv_gt := nodeCoord_gt_depth t v
          have hlen_le : (u.1.length : ℝ) + 2 ≤ (v.1.length : ℝ) := by
            exact_mod_cast (show u.1.length + 2 ≤ v.1.length by omega)
          linarith
        · have hdepth : v.1.length = u.1.length + 1 := by omega
          have hu_pos : 1 ≤ u.1.length := List.length_pos_iff.mpr u.2.1
          have hpar_len : (parentPath v).1.length = u.1.length := by
            rw [parentPath_val, List.length_dropLast]
            omega
          have hpar_ne : (parentPath v).1 ≠ [] :=
            List.ne_nil_of_length_pos (by omega)
          let w : NonRootNode t.val := ⟨(parentPath v).1, hpar_ne, (parentPath v).2⟩
          let p : Fin n := (bfsEquiv t).symm w
          have hp_eq : (parentPath (bfsEquiv t kj)).1 = (bfsEquiv t p).1 := by
            rw [hkj_v]
            exact (congrArg Subtype.val ((bfsEquiv t).apply_symm_apply w)).symm
          have hlex_or : w.1 = u.1 ∨ List.Lex (· < ·) w.1 u.1 :=
            (dfsEquiv_steeptolac_lt_iff n d hdepth).mp hij_lt
          have hkip : ki ≤ p :=
            (bfsEquiv_symm_le_iff_eq_or_lex t hpar_len.symm).mpr hlex_or
          exact ((lactoposet_rel_iff_le_parent t ki kj).mpr ⟨p, hp_eq, hkip⟩).1

/-- Evaluation of `latdyckPosetOrderIsoLactoposetSteep` on `LatDyckPoset.toPoset d i`. -/
@[simp]
theorem latdyckPosetOrderIsoLactoposetSteep_apply (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) (i : Fin n) :
    latdyckPosetOrderIsoLactoposetSteep n d (LatDyckPoset.toPoset d i) =
      (lactoposet n (steeptolac n d)).toElem
        ((bfsEquiv (steeptolac n d)).symm (dfsEquiv (steeptolac n d) i)) := by
  rw [latdyckPosetOrderIsoLactoposetSteep]
  rfl

/-- Inverse evaluation of `latdyckPosetOrderIsoLactoposetSteep` on `(lactoposet ...).toElem k`. -/
@[simp]
theorem latdyckPosetOrderIsoLactoposetSteep_symm_apply (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) (k : Fin n) :
    (latdyckPosetOrderIsoLactoposetSteep n d).symm
        ((lactoposet n (steeptolac n d)).toElem k) =
      LatDyckPoset.toPoset d
        ((dfsEquiv (steeptolac n d)).symm (bfsEquiv (steeptolac n d) k)) := by
  rw [latdyckPosetOrderIsoLactoposetSteep]
  rfl

/-- For every Dyck word `d`, the induced poset `LatDyckPoset d` is a unit interval order. -/
theorem isUnitIntervalOrder_latDyckPoset {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    IsUnitIntervalOrder (LatDyckPoset d) :=
  isUnitIntervalOrder_iff_exists_unitIntervalPoset.mpr
    ⟨n, lactoposet n (steeptolac n d), ⟨latdyckPosetOrderIsoLactoposetSteep n d⟩⟩

/-- Existence and uniqueness of the canonical unit interval poset on `n` elements order-isomorphic
to `LatDyckPoset d`, deduced from `isUnitIntervalOrder_latDyckPoset` and poset rigidity. -/
theorem existsUnique_unitIntervalPoset_orderIso_latDyckPoset (n : ℕ)
    (d : { d : DyckWord // d.semilength = n }) :
    ∃! P : UnitIntervalPoset n, Nonempty (LatDyckPoset d ≃o P.Elem) := by
  have hex : ∃ P : UnitIntervalPoset (Fintype.card (LatDyckPoset d)),
      Nonempty (LatDyckPoset d ≃o P.Elem) :=
    isUnitIntervalOrder_iff_of_fintype.mp (isUnitIntervalOrder_latDyckPoset d)
  rw [LatDyckPoset.card d] at hex
  obtain ⟨P, hP⟩ := hex
  refine ⟨P, hP, fun Q ⟨eQ⟩ ↦ ?_⟩
  obtain ⟨eP⟩ := hP
  exact UnitIntervalPoset.orderIso_iff_eq.mp ⟨eQ.symm.trans eP⟩

/-- The canonical unit interval poset $\psi(d) \in \mathcal{P}_n$ associated to a
Dyck word `d` of semilength `n`, defined as the unique canonical `UnitIntervalPoset n`
order-isomorphic to `LatDyckPoset d`. -/
noncomputable def latdyck (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    UnitIntervalPoset n :=
  (existsUnique_unitIntervalPoset_orderIso_latDyckPoset n d).choose

/-- `LatDyckPoset d` is order-isomorphic to `(latdyck n d).Elem`. -/
theorem latdyckPoset_orderIso (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    Nonempty (LatDyckPoset d ≃o (latdyck n d).Elem) :=
  (existsUnique_unitIntervalPoset_orderIso_latDyckPoset n d).choose_spec.1

/-- Any canonical unit interval poset `P : UnitIntervalPoset n` order-isomorphic to `LatDyckPoset d`
equals `latdyck n d`. -/
theorem eq_latdyck_of_orderIso {n : ℕ} {d : { d : DyckWord // d.semilength = n }}
    {P : UnitIntervalPoset n} (h : Nonempty (LatDyckPoset d ≃o P.Elem)) :
    P = latdyck n d :=
  (existsUnique_unitIntervalPoset_orderIso_latDyckPoset n d).choose_spec.2 P h

/-- `latdyck n d = P` iff `LatDyckPoset d` is order-isomorphic to `P.Elem`. -/
theorem latdyck_eq_iff_orderIso {n : ℕ} (d : { d : DyckWord // d.semilength = n })
    (P : UnitIntervalPoset n) :
    latdyck n d = P ↔ Nonempty (LatDyckPoset d ≃o P.Elem) :=
  ⟨fun h ↦ h ▸ latdyckPoset_orderIso n d, fun h ↦ (eq_latdyck_of_orderIso h).symm⟩

/-- Factorization of `latdyck` through plane trees:
`latdyck n d = lactoposet n (steeptolac n d)`. -/
theorem latdyck_eq_lactoposet_steeptolac (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    latdyck n d = lactoposet n (steeptolac n d) :=
  (latdyck_eq_iff_orderIso d _).mpr ⟨latdyckPosetOrderIsoLactoposetSteep n d⟩

/-- Functional form of the tree factorization: `latdyck n = lactoposet n ∘ steeptolac n`. -/
theorem latdyck_eq_lactoposet_comp_steeptolac (n : ℕ) :
    latdyck n = lactoposet n ∘ steeptolac n :=
  funext (latdyck_eq_lactoposet_steeptolac n)

/-- Bijective equivalence `{ d : DyckWord // d.semilength = n } ≃ UnitIntervalPoset n` induced by
`latdyck n`. -/
noncomputable def latdyckEquiv (n : ℕ) :
    { d : DyckWord // d.semilength = n } ≃ UnitIntervalPoset n where
  toFun := latdyck n
  invFun P := lactosteep n (posettolac n P)
  left_inv d := by
    dsimp only
    rw [latdyck_eq_lactoposet_steeptolac, posettolac_lactoposet, lactosteep_steeptolac]
  right_inv P := by
    dsimp only
    rw [latdyck_eq_lactoposet_steeptolac, steeptolac_lactosteep, lactoposet_posettolac]

/-- Forward application of `latdyckEquiv n` coincides with `latdyck n`. -/
@[simp]
theorem latdyckEquiv_apply (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    latdyckEquiv n d = latdyck n d := by
  rw [latdyckEquiv]
  rfl

/-- Inverse application of `latdyckEquiv n` equals `lactosteep n (posettolac n P)`. -/
@[simp]
theorem latdyckEquiv_symm_apply (n : ℕ) (P : UnitIntervalPoset n) :
    (latdyckEquiv n).symm P = lactosteep n (posettolac n P) := by
  rw [latdyckEquiv]
  rfl

/-- `latdyck n` is a bijection from Dyck words of semilength `n` to canonical unit interval posets
of size `n`. -/
theorem latdyck_bijective (n : ℕ) : Function.Bijective (latdyck n) :=
  (latdyckEquiv n).bijective

end IsomorphismAndBijection

/-! ### 3. Main Theorem: $\varphi \circ \psi = \zeta$ -/

section MainZetaIdentity

/-- For every Dyck word `d` of semilength `n`, applying `pointdyck n` to `latdyck n d` yields
`zetaMap n d`. -/
theorem pointdyck_latdyck (n : ℕ) (d : { d : DyckWord // d.semilength = n }) :
    pointdyck n (latdyck n d) = zetaMap n d := by
  rw [latdyck_eq_lactoposet_steeptolac, pointdyck_comp_lactoposet,
    zetaMap_eq_lactobounce_comp_steeptolac]

/-- Functional form of the main zeta identity: `pointdyck n ∘ latdyck n = zetaMap n`. -/
theorem pointdyck_comp_latdyck (n : ℕ) : pointdyck n ∘ latdyck n = zetaMap n :=
  funext (pointdyck_latdyck n)

end MainZetaIdentity

/-! ### 4. Concrete `n = 3` Sanity Witness and Implicit-Relabeling Necessity -/

section Witnesses

private def treeThreeUUDDUD : PlaneTree 3 :=
  ⟨.node () [.node () [], .node () [.node () []]], by decide⟩

/-- The Dyck word `UUDDUD` of semilength `3`, given by `(0 : DyckWord).nest.nest + (0).nest`. -/
def dyckThreeUUDDUD : { d : DyckWord // d.semilength = 3 } :=
  ⟨(0 : DyckWord).nest.nest + (0 : DyckWord).nest, by
    rw [DyckWord.semilength_add, DyckWord.semilength_nest, DyckWord.semilength_nest,
      DyckWord.semilength_zero]⟩

/-- Step list of `dyckThreeUUDDUD` equals `[U, U, D, D, U, D]`. -/
@[simp]
theorem dyckThreeUUDDUD_toList :
    dyckThreeUUDDUD.1.toList =
      [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.D] := by
  rw [dyckThreeUUDDUD]
  decide

private lemma steeptolac_dyckThreeUUDDUD : steeptolac 3 dyckThreeUUDDUD = treeThreeUUDDUD := by
  have hlac : lactosteep 3 treeThreeUUDDUD = dyckThreeUUDDUD := by
    apply Subtype.ext
    apply DyckWord.ext
    rw [lactosteep_apply_val, dyckThreeUUDDUD_toList]
    simp only [treeThreeUUDDUD, toSteepDyck_node, toSteepDyckAux_cons, toSteepDyckAux_nil]
    decide
  rw [← hlac, steeptolac_lactosteep]

/-- Area vector of `dyckThreeUUDDUD` equals `(0, 1, 0)`. -/
theorem dyckThreeUUDDUD_areaVec (i : Fin 3) :
    (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 i = if i = 1 then 1 else 0 := by
  have hdepth := depth_dfsEquiv_steeptolac 3 dyckThreeUUDDUD i
  rw [steeptolac_dyckThreeUUDDUD, dfsEquiv_apply_val] at hdepth
  have hdfs : dfsList treeThreeUUDDUD.1 = [[1], [1, 0], [0]] := by
    simp [treeThreeUUDDUD, List.finRange_succ]
  have hlen : ((dfsList treeThreeUUDDUD.1)[i.1]'(by
      rw [dfsList_length treeThreeUUDDUD.1, treeThreeUUDDUD.2]; exact i.2)).length =
      if i = 1 then 2 else 1 := by
    fin_cases i <;> simp [hdfs]
  rw [hlen] at hdepth
  by_cases hi : i = 1 <;> simp [hi] at hdepth ⊢ <;> omega

/-- Under `zetaMap 3`, `dyckThreeUUDDUD` (`UUDDUD`) maps to `UUDUDD`. -/
theorem zetaMap_dyckThreeUUDDUD_toList :
    (zetaMap 3 dyckThreeUUDDUD).1.toList =
      [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] := by
  rw [zetaMap_apply_toList, zetaStepList_def]
  have h0 : ((List.finRange 3).flatMap fun i : Fin 3 ↦
      if (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 i = 0 then [DyckStep.U] else []) =
      ((List.finRange 3).flatMap fun i : Fin 3 ↦
        if (if i = 1 then 1 else 0) = 0 then [DyckStep.U] else []) :=
    List.flatMap_congr fun i _ ↦ by rw [dyckThreeUUDDUD_areaVec i]
  have hm : ((List.range 3).flatMap fun m ↦ (List.finRange 3).flatMap fun i : Fin 3 ↦
      if (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 i = m then [DyckStep.D]
      else if (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 i = m + 1 then [DyckStep.U]
      else []) =
      ((List.range 3).flatMap fun m ↦ (List.finRange 3).flatMap fun i : Fin 3 ↦
        if (if i = 1 then 1 else 0) = m then [DyckStep.D]
        else if (if i = 1 then 1 else 0) = m + 1 then [DyckStep.U]
        else []) :=
    List.flatMap_congr fun m _ ↦ List.flatMap_congr fun i _ ↦ by rw [dyckThreeUUDDUD_areaVec i]
  rw [h0, hm]
  decide

/-- `dyckThreeUUDDUD` is not a fixed point of `zetaMap 3`. -/
theorem zetaMap_dyckThreeUUDDUD_ne_self : zetaMap 3 dyckThreeUUDDUD ≠ dyckThreeUUDDUD := by
  intro heq
  have hlist := congrArg (fun x ↦ x.1.toList) heq
  rw [zetaMap_dyckThreeUUDDUD_toList, dyckThreeUUDDUD_toList] at hlist
  simp at hlist

/-- `latdyck 3 dyckThreeUUDDUD` equals the canonical one-edge poset `unitIntervalPosetThreeOneEdge`
(strict relation `0 < 2`, with `1` incomparable to both). -/
theorem latdyck_dyckThreeUUDDUD : latdyck 3 dyckThreeUUDDUD = unitIntervalPosetThreeOneEdge := by
  apply (pointdyck_bijective 3).1
  apply Subtype.ext
  apply DyckWord.ext
  rw [pointdyck_latdyck, zetaMap_dyckThreeUUDDUD_toList,
    pointdyck_unitIntervalPosetThreeOneEdge_toList]

/-- Concrete verification of `pointdyck 3 (latdyck 3 d) = zetaMap 3 d` at `d = dyckThreeUUDDUD`
with explicit output step list `UUDUDD`. -/
theorem pointdyck_latdyck_dyckThreeUUDDUD :
    pointdyck 3 (latdyck 3 dyckThreeUUDDUD) = zetaMap 3 dyckThreeUUDDUD ∧
      (pointdyck 3 (latdyck 3 dyckThreeUUDDUD)).1.toList =
        [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] :=
  ⟨pointdyck_latdyck 3 dyckThreeUUDDUD, by
    rw [pointdyck_latdyck, zetaMap_dyckThreeUUDDUD_toList]⟩

/-- Witness confirming why an implicit relabeling is mathematically required when passing from
`LatDyckPoset d` to a canonical `UnitIntervalPoset n`: on `dyckThreeUUDDUD`, `LatDyckPoset` has
`0 < 1` while `0` and `2` are incomparable, so no strictly increasing starting set `x : Fin 3 → ℝ`
can realize `LatDyckPoset dyckThreeUUDDUD` in the identity index order `0 < 1 < 2`. -/
theorem not_exists_strictMono_realization_id_dyckThreeUUDDUD :
    LatDyckPoset.toPoset dyckThreeUUDDUD 0 < LatDyckPoset.toPoset dyckThreeUUDDUD 1 ∧
      ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 0 ≤ LatDyckPoset.toPoset dyckThreeUUDDUD 2) ∧
      ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 2 ≤ LatDyckPoset.toPoset dyckThreeUUDDUD 0) ∧
      ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 1 ≤ LatDyckPoset.toPoset dyckThreeUUDDUD 2) ∧
      ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 2 ≤ LatDyckPoset.toPoset dyckThreeUUDDUD 1) ∧
      ¬ ∃ x : Fin 3 → ℝ, StrictMono x ∧
        ∀ i j : Fin 3,
          LatDyckPoset.toPoset dyckThreeUUDDUD i ≤ LatDyckPoset.toPoset dyckThreeUUDDUD j ↔
            i = j ∨ x i + 1 < x j := by
  have ha0 : (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 0 = 0 := by
    simpa using dyckThreeUUDDUD_areaVec 0
  have ha1 : (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 1 = 1 := by
    simpa using dyckThreeUUDDUD_areaVec 1
  have ha2 : (DyckWord.equivDyckAreaVec 3 dyckThreeUUDDUD).1 2 = 0 := by
    simpa using dyckThreeUUDDUD_areaVec 2
  have h01 : LatDyckPoset.toPoset dyckThreeUUDDUD 0 < LatDyckPoset.toPoset dyckThreeUUDDUD 1 := by
    rw [LatDyckPoset.toPoset_lt_iff, ha0, ha1]
    exact Or.inr ⟨rfl, by decide⟩
  have hn02 : ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 0 ≤
      LatDyckPoset.toPoset dyckThreeUUDDUD 2) := by
    rw [LatDyckPoset.toPoset_le_iff, ha0, ha2]
    decide
  have hn20 : ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 2 ≤
      LatDyckPoset.toPoset dyckThreeUUDDUD 0) := by
    rw [LatDyckPoset.toPoset_le_iff, ha2, ha0]
    decide
  have hn12 : ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 1 ≤
      LatDyckPoset.toPoset dyckThreeUUDDUD 2) := by
    rw [LatDyckPoset.toPoset_le_iff, ha1, ha2]
    decide
  have hn21 : ¬ (LatDyckPoset.toPoset dyckThreeUUDDUD 2 ≤
      LatDyckPoset.toPoset dyckThreeUUDDUD 1) := by
    rw [LatDyckPoset.toPoset_le_iff, ha2, ha1]
    decide
  refine ⟨h01, hn02, hn20, hn12, hn21, ?_⟩
  rintro ⟨x, hx, hrel⟩
  have hx01 : x 0 + 1 < x 1 := ((hrel 0 1).mp h01.le).resolve_left (by decide)
  have hx12 : x 1 < x 2 := hx (by decide : (1 : Fin 3) < 2)
  have hx02 : x 0 + 1 < x 2 := by linarith
  exact hn02 ((hrel 0 2).mpr (Or.inr hx02))

/-- Corollary: no canonical `P : UnitIntervalPoset 3` has `P.rel` identical to the order relation
of `LatDyckPoset dyckThreeUUDDUD` on `Fin 3` without relabeling. -/
theorem not_exists_unitIntervalPoset_id_dyckThreeUUDDUD :
    ¬ ∃ P : UnitIntervalPoset 3,
      ∀ i j : Fin 3,
        LatDyckPoset.toPoset dyckThreeUUDDUD i ≤ LatDyckPoset.toPoset dyckThreeUUDDUD j ↔
          P.rel i j := by
  rintro ⟨P, hP⟩
  obtain ⟨x, hx, hx_rel⟩ := P.exists_realization
  exact not_exists_strictMono_realization_id_dyckThreeUUDDUD.2.2.2.2.2
    ⟨x, hx, fun i j ↦ (hP i j).trans (hx_rel i j)⟩

end Witnesses

end

end Papers.arxiv_2212_13040
