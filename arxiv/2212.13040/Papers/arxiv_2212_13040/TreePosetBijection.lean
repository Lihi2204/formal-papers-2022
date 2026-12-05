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

public import Papers.arxiv_2212_13040.LacToPoset
public import Papers.arxiv_2212_13040.PosetToLac
public import Papers.arxiv_2212_13040.ScottSuppes
public import Papers.arxiv_2212_13040.SteepBijection

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bijection Between Unit Interval Posets and Plane Trees, Catalan Enumeration, and Scott--Suppes

Formalizes the mutual-inverse bijection between canonical unit interval posets
`UnitIntervalPoset n` and plane trees `PlaneTree n` (`prop:lac-poset-bij`), the resulting
Catalan enumeration (`prop:poset-cat`), and the complete Scott--Suppes forbidden-pattern
characterization of finite unit interval orders (`unit-interval-order-chara`) from Wenjie Fang,
*Bijective proof of a conjecture on unit interval posets* (`arXiv:2212.13040`), using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Mutual inverse bijection (`prop:lac-poset-bij`)**: `posettolac_lactoposet`,
  `lactoposet_posettolac`, `posetEquivPlaneTree`, `posetEquivPlaneTree_apply`,
  `posetEquivPlaneTree_symm_apply`.
- **Catalan enumeration (`prop:poset-cat`)**: `card_unitIntervalPoset`,
  `card_unitIntervalPoset_eq_choose_div`, `two_mul_add_one_mul_card_unitIntervalPoset`.
- **Scott--Suppes theorem (`unit-interval-order-chara`)**:
  `exists_realization_of_monotone_downCount`, `isUnitIntervalOrder_iff_patternFree`.

## Source correspondence

- `unit-interval-order.tex`:
  - Section 3: `posettolac_lactoposet`,
    `lactoposet_posettolac`, `posetEquivPlaneTree`.
  - Section 2: `card_unitIntervalPoset`,
    `card_unitIntervalPoset_eq_choose_div`, `two_mul_add_one_mul_card_unitIntervalPoset`.
  - Section 2: `exists_realization_of_monotone_downCount`,
    `isUnitIntervalOrder_iff_patternFree`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_13040

public section

/-! ### 1. Mutual Inverse Bijection (`prop:lac-poset-bij`) -/

section Bijection

private def treeParent {n : ℕ} (t : PlaneTree n) (j : Fin n) : Option (Fin n) :=
  let p := parentPath (bfsEquiv t j)
  if h : p.1 = [] then none else some ((bfsEquiv t).symm ⟨p.1, h, p.2⟩)

private lemma treeParent_lt {n : ℕ} (t : PlaneTree n) (j i : Fin n)
    (h : treeParent t j = some i) : i < j := by
  dsimp only [treeParent] at h
  split_ifs at h with hnil
  let v : NonRootNode t.val :=
    ⟨(parentPath (bfsEquiv t j)).1, hnil, (parentPath (bfsEquiv t j)).2⟩
  have hi_eq : (bfsEquiv t).symm v = i := Option.some.inj h
  have heq : (bfsEquiv t i).1 = (parentPath (bfsEquiv t j)).1 :=
    congrArg Subtype.val (hi_eq ▸ (bfsEquiv t).apply_symm_apply v)
  have hlen_lt : (bfsEquiv t i).1.length < (bfsEquiv t j).1.length := by
    rw [heq, parentPath_val, List.length_dropLast]
    have hpos : 0 < (bfsEquiv t j).1.length :=
      List.length_pos_iff.mpr (bfsEquiv t j).2.1
    omega
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hji
  · omega
  · have hpw := List.pairwise_iff_getElem.mp (bfsList_pairwise_order t.val)
    have hlen : (bfsList t.val).length = n := by
      rw [bfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]
    have hord := hpw j.1 i.1 (by have := j.2; omega) (by have := i.2; omega) hji
    rw [← bfsEquiv_apply_val t j, ← bfsEquiv_apply_val t i] at hord
    rcases hord with h | ⟨h, _⟩ <;> omega

private def treePath {n : ℕ} (t : PlaneTree n) : Option (Fin n) → List ℕ
  | none => []
  | some j => (bfsEquiv t j).1

private lemma validPath_treePath {n : ℕ} (t : PlaneTree n) (p : Option (Fin n)) :
    ValidPath t.val (treePath t p) := by
  cases p with
  | none => exact validPath_nil t.val
  | some j => exact (bfsEquiv t j).2.2

private lemma treeParent_eq_iff {n : ℕ} (t : PlaneTree n) (p : Option (Fin n)) (j : Fin n) :
    treeParent t j = p ↔ (parentPath (bfsEquiv t j)).1 = treePath t p := by
  dsimp only [treeParent]
  split_ifs with hnil
  · cases p with
    | none => exact iff_of_true rfl hnil
    | some i =>
      refine ⟨fun h ↦ by simp at h, fun heq ↦ ?_⟩
      rw [hnil] at heq
      exact absurd heq.symm (bfsEquiv t i).2.1
  · cases p with
    | none => exact ⟨fun h ↦ by simp at h, fun heq ↦ absurd heq hnil⟩
    | some i =>
      let v : NonRootNode t.val :=
        ⟨(parentPath (bfsEquiv t j)).1, hnil, (parentPath (bfsEquiv t j)).2⟩
      simp only [Option.some.injEq, treePath]
      exact ⟨fun h ↦ h ▸ (congrArg Subtype.val ((bfsEquiv t).apply_symm_apply v)).symm,
        fun heq ↦ (bfsEquiv t).symm_apply_eq.mpr (NonRootNode.ext heq)⟩

private lemma eq_treeFromParent_of_bfsEquiv {n : ℕ} (t : PlaneTree n) :
    t.val = treeFromParent (treeParent t) (treeParent_lt t) none := by
  have hsub : ∀ m : ℕ, ∀ p : Option (Fin n), n - optIdx p ≤ m →
      subtreeAt t.val (treePath t p) = treeFromParent (treeParent t) (treeParent_lt t) p := by
    intro m
    induction m with
    | zero =>
      intro p hm
      rw [treeFromParent_eq]
      have hcs : childIndices (treeParent t) p = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro j hj
        have hpj := (mem_childIndices_iff (treeParent t) p j).mp hj
        have hj_lt := j.2
        cases p with
        | none => rw [optIdx_none] at hm; omega
        | some i =>
          have hij : i.1 < j.1 := treeParent_lt t j i hpj
          rw [optIdx_some] at hm
          omega
      have ht_nil : (subtreeAt t.val (treePath t p)).children = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro c hc
        obtain ⟨k, hk, _⟩ := List.getElem_of_mem hc
        let u : NonRootNode t.val := ⟨treePath t p ++ [k],
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          (validPath_append_iff (validPath_treePath t p)).mpr
            (validPath_cons_iff.mpr ⟨hk, validPath_nil _⟩)⟩
        let j : Fin n := (bfsEquiv t).symm u
        have hj_par : treeParent t j = p := by
          rw [treeParent_eq_iff, parentPath_val,
            congrArg Subtype.val ((bfsEquiv t).apply_symm_apply u)]
          exact List.dropLast_concat
        have hj_mem := (mem_childIndices_iff (treeParent t) p j).mpr hj_par
        rw [hcs] at hj_mem
        simp at hj_mem
      rw [hcs, List.map_nil, ← OrderedTree.node_label_children (subtreeAt t.val (treePath t p)),
        ht_nil, Subsingleton.elim (subtreeAt t.val (treePath t p)).label ()]
    | succ m ih =>
      intro p hm
      rw [treeFromParent_eq, ← OrderedTree.node_label_children (subtreeAt t.val (treePath t p)),
        Subsingleton.elim (subtreeAt t.val (treePath t p)).label ()]
      congr 1
      set cs := (subtreeAt t.val (treePath t p)).children
      let childNode : Fin cs.length → NonRootNode t.val := fun k ↦
        ⟨treePath t p ++ [k.1], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          (validPath_append_iff (validPath_treePath t p)).mpr
            (validPath_cons_iff.mpr ⟨k.2, validPath_nil _⟩)⟩
      let childIdxOf : Fin cs.length → Fin n := fun k ↦ (bfsEquiv t).symm (childNode k)
      have hc_val : ∀ k : Fin cs.length,
          (bfsEquiv t (childIdxOf k)).1 = treePath t p ++ [k.1] := fun k ↦
        congrArg Subtype.val ((bfsEquiv t).apply_symm_apply (childNode k))
      have hchild_par : ∀ k : Fin cs.length, treeParent t (childIdxOf k) = p := fun k ↦ by
        rw [treeParent_eq_iff, parentPath_val, hc_val k]
        exact List.dropLast_concat
      have hchild_inj : Function.Injective childIdxOf := fun k₁ k₂ h ↦ by
        have hpath := congrArg Subtype.val ((bfsEquiv t).symm.injective h)
        simp only [childNode, List.append_cancel_left_eq, List.cons.injEq, and_true] at hpath
        exact Fin.ext hpath
      have hlist_eq :
          (List.finRange cs.length).map childIdxOf = childIndices (treeParent t) p := by
        refine eq_of_pairwise_of_mem_iff (fun _ _ h1 h2 ↦ lt_asymm h1 h2)
          ((List.nodup_finRange cs.length).map hchild_inj)
          (childIndices_nodup (treeParent t) p) ?_ (childIndices_pairwise_gt (treeParent t) p) ?_
        · rw [List.pairwise_map, List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.length_finRange] at ha hb
          simp only [List.getElem_finRange]
          let k₁ : Fin cs.length := ⟨a, ha⟩
          let k₂ : Fin cs.length := ⟨b, hb⟩
          change childIdxOf k₂ < childIdxOf k₁
          have hk : k₁.1 < k₂.1 := hab
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
          · exact hk.ne (congrArg Fin.val (hchild_inj heq))
          · have hpw := List.pairwise_iff_getElem.mp (bfsList_pairwise_order t.val)
            have hlen : (bfsList t.val).length = n := by
              rw [bfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]
            have hord := hpw (childIdxOf k₁).1 (childIdxOf k₂).1
              (by have := (childIdxOf k₁).2; omega) (by have := (childIdxOf k₂).2; omega) hlt
            rw [← bfsEquiv_apply_val, ← bfsEquiv_apply_val, hc_val k₁, hc_val k₂] at hord
            rcases hord with hlen_lt | ⟨_, hlex⟩
            · simp at hlen_lt
            · exact lex_nat_asymm hlex (lex_append_singleton_of_lt _ hk)
        · intro j
          rw [List.mem_map, mem_childIndices_iff]
          refine ⟨fun ⟨k, _, hk⟩ ↦ hk ▸ hchild_par k, fun hpj ↦ ?_⟩
          rw [treeParent_eq_iff] at hpj
          have hval_j : (bfsEquiv t j).1 = treePath t p ++
              [(bfsEquiv t j).1.getLast (bfsEquiv t j).2.1] := by
            rw [← hpj, parentPath_val]
            exact (List.dropLast_append_getLast _).symm
          have hvalid := (bfsEquiv t j).2.2
          rw [hval_j, validPath_append_iff (validPath_treePath t p), validPath_cons_iff] at hvalid
          refine ⟨⟨_, hvalid.1⟩, List.mem_finRange _,
            (bfsEquiv t).symm_apply_eq.mpr (NonRootNode.ext hval_j.symm)⟩
      have hcs_map : cs = (List.finRange cs.length).map fun k ↦
          subtreeAt t.val (treePath t (some (childIdxOf k))) := by
        refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
        rw [List.getElem_map, List.getElem_finRange]
        change cs[k] = subtreeAt t.val (bfsEquiv t (childIdxOf ⟨k, hk1⟩)).1
        rw [hc_val ⟨k, hk1⟩, subtreeAt_append (validPath_treePath t p)]
        have hnode : subtreeAt t.val (treePath t p) = .node () cs := by
          rw [← OrderedTree.node_label_children (subtreeAt t.val (treePath t p)),
            Subsingleton.elim (subtreeAt t.val (treePath t p)).label ()]
        conv_rhs => rw [hnode, subtreeAt_node_cons_of_lt _ _ hk1, subtreeAt_nil]
      rw [hcs_map, ← hlist_eq, List.map_map]
      refine List.map_congr_left fun k _ ↦ ih (some (childIdxOf k)) ?_
      have hj_par := hchild_par k
      have hck := (childIdxOf k).2
      cases p with
      | none => rw [optIdx_none] at hm; rw [optIdx_some]; omega
      | some i =>
        have hij : i.1 < (childIdxOf k).1 := treeParent_lt t (childIdxOf k) i hj_par
        rw [optIdx_some] at hm ⊢
        omega
  simpa [treePath] using hsub n none (by simp)

/-- Left inverse identity (`prop:lac-poset-bij`): `posettolac n (lactoposet n t) = t`. -/
theorem posettolac_lactoposet (n : ℕ) (t : PlaneTree n) :
    posettolac n (lactoposet n t) = t := by
  ext1
  have hpar_eq : downParent (lactoposet n t).downCount (lactoposet n t).downCount_le_val =
      treeParent t := by
    funext j
    have hiff : ∀ i : Fin n, i.1 < (lactoposet n t).downCount j ↔
        ∃ p : Fin n, (parentPath (bfsEquiv t j)).1 = (bfsEquiv t p).1 ∧ i ≤ p := fun i ↦
      ((lactoposet n t).lt_iff_lt_downCount).symm.trans (lactoposet_rel_iff_le_parent t i j)
    cases htp : treeParent t j with
    | none =>
      have hroot : (parentPath (bfsEquiv t j)).1 = [] := by
        simpa [treePath] using (treeParent_eq_iff t none j).mp htp
      have hdc0 : (lactoposet n t).downCount j = 0 := by
        by_contra hnz
        obtain ⟨p, hp, _⟩ := (hiff ⟨0, Nat.zero_lt_of_lt j.2⟩).mp (Nat.pos_of_ne_zero hnz)
        rw [hroot] at hp
        exact (bfsEquiv t p).2.1 hp.symm
      exact (downParent_eq_none_iff _ _ _).mpr hdc0
    | some p =>
      have hp_eq : (parentPath (bfsEquiv t j)).1 = (bfsEquiv t p).1 := by
        simpa [treePath] using (treeParent_eq_iff t (some p) j).mp htp
      have hdc_eq : (lactoposet n t).downCount j = p.1 + 1 := by
        have hle_dc : (lactoposet n t).downCount j ≤ p.1 + 1 := by
          by_contra hgt
          have hlt : p.1 + 1 < (lactoposet n t).downCount j := Nat.not_le.mp hgt
          have hle_n : (lactoposet n t).downCount j ≤ n :=
            (lactoposet n t).downCount_le_val j |>.trans j.2.le
          obtain ⟨q, hq, hle⟩ := (hiff ⟨p.1 + 1, by omega⟩).mp hlt
          rw [hp_eq] at hq
          have hqp : p = q := (bfsEquiv t).injective (NonRootNode.ext hq)
          subst hqp
          change p.1 + 1 ≤ p.1 at hle
          omega
        have hge_dc : p.1 + 1 ≤ (lactoposet n t).downCount j := (hiff p).mpr ⟨p, hp_eq, le_rfl⟩
        omega
      have hpos : 0 < (lactoposet n t).downCount j := by omega
      exact (downParent_eq_some_iff _ _ _ _).mpr ⟨hpos, by omega⟩
  rw [posettolac_def, treeFromDownCount_val,
    treeFromParent_congr hpar_eq
      (downParent_lt (lactoposet n t).downCount (lactoposet n t).downCount_le_val)
      (treeParent_lt t) none,
    ← eq_treeFromParent_of_bfsEquiv t]

/-- Right inverse identity (`prop:lac-poset-bij`): `lactoposet n (posettolac n P) = P`. -/
theorem lactoposet_posettolac (n : ℕ) (P : UnitIntervalPoset n) :
    lactoposet n (posettolac n P) = P := by
  ext i j
  by_cases hij : i = j
  · subst hij
    exact iff_of_true (((lactoposet n (posettolac n P)).toElem_le_iff i i).mp le_rfl)
      ((P.toElem_le_iff i i).mp le_rfl)
  · have h_lac : (lactoposet n (posettolac n P)).rel i j ↔
        (lactoposet n (posettolac n P)).rel i j ∧ i ≠ j := ⟨fun h ↦ ⟨h, hij⟩, fun h ↦ h.1⟩
    have h_p : P.rel i j ↔ P.rel i j ∧ i ≠ j := ⟨fun h ↦ ⟨h, hij⟩, fun h ↦ h.1⟩
    rw [h_lac, h_p, lactoposet_rel_iff_le_parent, P.lt_iff_lt_downCount]
    have hspec := posettolac_parent_spec P
    constructor
    · rintro ⟨p, hp_eq, hip⟩
      have hlt_p := P.lt_iff_lt_downCount.mp ((hspec.2.1 p j).mp hp_eq).1
      change i.1 ≤ p.1 at hip
      omega
    · intro hlt
      have hle := P.downCount_le_val j
      have hj := j.2
      let p : Fin n := ⟨P.downCount j - 1, by omega⟩
      have hp_lt : P.rel p j ∧ p ≠ j :=
        P.lt_iff_lt_downCount.mpr (show P.downCount j - 1 < P.downCount j by omega)
      refine ⟨p, (hspec.2.1 p j).mpr ⟨hp_lt, fun k hk ↦ ?_⟩, ?_⟩
      · have hk_lt := P.lt_iff_lt_downCount.mp hk
        change k.1 ≤ P.downCount j - 1
        omega
      · change i.1 ≤ P.downCount j - 1
        omega

/-- Mutual-inverse bijection `UnitIntervalPoset n ≃ PlaneTree n` (`prop:lac-poset-bij`). -/
noncomputable def posetEquivPlaneTree (n : ℕ) : UnitIntervalPoset n ≃ PlaneTree n where
  toFun := posettolac n
  invFun := lactoposet n
  left_inv := lactoposet_posettolac n
  right_inv := posettolac_lactoposet n

@[simp]
theorem posetEquivPlaneTree_apply (n : ℕ) (P : UnitIntervalPoset n) :
    posetEquivPlaneTree n P = posettolac n P := by
  rw [posetEquivPlaneTree]
  rfl

@[simp]
theorem posetEquivPlaneTree_symm_apply (n : ℕ) (t : PlaneTree n) :
    (posetEquivPlaneTree n).symm t = lactoposet n t := by
  rw [posetEquivPlaneTree]
  rfl

end Bijection

/-! ### 2. Catalan Enumeration (`prop:poset-cat`) -/

section CatalanEnumeration

private lemma two_mul_add_one_mul_catalan (n : ℕ) :
    (2 * n + 1) * catalan n = Nat.choose (2 * n + 1) n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc
    (n + 1) * ((2 * n + 1) * catalan n)
      = (2 * n + 1) * ((n + 1) * catalan n) := by ring
    _ = (2 * n + 1) * Nat.centralBinom n := by rw [succ_mul_catalan_eq_centralBinom]
    _ = (2 * n).choose n * (2 * n + 1) := by rw [Nat.centralBinom_eq_two_mul_choose, mul_comm]
    _ = (2 * n + 1).choose n * (2 * n + 1 - n) := Nat.choose_mul_succ_eq (2 * n) n
    _ = (n + 1) * (2 * n + 1).choose n := by
      rw [show 2 * n + 1 - n = n + 1 by omega, mul_comm]

private lemma catalan_eq_choose_div (n : ℕ) :
    catalan n = Nat.choose (2 * n + 1) n / (2 * n + 1) := by
  rw [← two_mul_add_one_mul_catalan n, Nat.mul_div_cancel_left _ (by omega)]

/-- The number of canonical unit interval posets on `n` elements is the `n`-th Catalan number
(`prop:poset-cat`). -/
theorem card_unitIntervalPoset (n : ℕ) :
    Fintype.card (UnitIntervalPoset n) = catalan n := by
  rw [Fintype.card_congr (posetEquivPlaneTree n), card_planeTree n]

/-- Explicit binomial-quotient formula for the number of unit interval posets on `n` elements. -/
theorem card_unitIntervalPoset_eq_choose_div (n : ℕ) :
    Fintype.card (UnitIntervalPoset n) = Nat.choose (2 * n + 1) n / (2 * n + 1) := by
  rw [card_unitIntervalPoset n, catalan_eq_choose_div n]

/-- Product identity `(2 * n + 1) * Fintype.card (UnitIntervalPoset n) = (2 * n + 1).choose n`. -/
theorem two_mul_add_one_mul_card_unitIntervalPoset (n : ℕ) :
    (2 * n + 1) * Fintype.card (UnitIntervalPoset n) = Nat.choose (2 * n + 1) n := by
  rw [card_unitIntervalPoset n, two_mul_add_one_mul_catalan n]

end CatalanEnumeration

/-! ### 3. Complete Scott--Suppes Theorem (`unit-interval-order-chara`) -/

section ScottSuppesTheorem

/-- Every monotone down-count function `d : Fin n → ℕ` with `d j ≤ j.1` arises from a strictly
increasing real starting set `x : Fin n → ℝ` with `x i + 1 < x j ↔ i.1 < d j`. -/
theorem exists_realization_of_monotone_downCount {n : ℕ} (d : Fin n → ℕ)
    (hd_mono : Monotone d) (hd_le : ∀ j, d j ≤ j.1) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i j : Fin n, x i + 1 < x j ↔ i.1 < d j := by
  let t : PlaneTree n := treeFromDownCount d hd_le hd_mono
  let x : Fin n → ℝ := fun i ↦ nodeCoord t (bfsEquiv t i)
  refine ⟨x, nodeCoord_strictMono_bfs t, fun i j ↦ ?_⟩
  have hrel : x i + 1 < x j ↔ (lactoposet n t).rel i j ∧ i ≠ j := by
    rw [lactoposet_realization_spec]
    exact ⟨fun h ↦ ⟨Or.inr h, fun heq ↦ by subst heq; linarith⟩,
      fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
  rw [hrel, lactoposet_rel_iff_le_parent]
  constructor
  · rintro ⟨p, hp_eq, hip⟩
    have hp := (bfsEquiv_treeFromDownCount_parentPath_eq_some_iff d hd_le hd_mono p j).mp hp_eq
    change i.1 ≤ p.1 at hip
    omega
  · intro hij
    have hpos : 0 < d j := by omega
    have hle := hd_le j
    have hj := j.2
    let p : Fin n := ⟨d j - 1, by omega⟩
    refine ⟨p, (bfsEquiv_treeFromDownCount_parentPath_eq_some_iff d hd_le hd_mono p j).mpr
      ⟨hpos, rfl⟩, ?_⟩
    change i.1 ≤ d j - 1
    omega

/-- Scott--Suppes theorem (`unit-interval-order-chara`): a finite partial order is a unit interval
order iff it avoids both `3 + 1` (`Fin 3 ⊕ Fin 1`) and `2 + 2` (`Fin 2 ⊕ Fin 2`). -/
theorem isUnitIntervalOrder_iff_patternFree {α : Type*} [PartialOrder α] [Finite α] :
    IsUnitIntervalOrder α ↔
      IsPosetPatternFree (Fin 3 ⊕ Fin 1) α ∧ IsPosetPatternFree (Fin 2 ⊕ Fin 2) α := by
  constructor
  · intro h
    exact ⟨h.isPosetPatternFree_three_add_one, h.isPosetPatternFree_two_add_two⟩
  · rintro ⟨h31, h22⟩
    let _ : Fintype α := Fintype.ofFinite α
    obtain ⟨e, d, hd_mono, hd_le, hrel⟩ := exists_monotone_downCount_of_patternFree h31 h22
    obtain ⟨x, hx, hx_lt⟩ := exists_realization_of_monotone_downCount d hd_mono hd_le
    let iso : StartingPoset x ≃o α :=
      { toEquiv := (StartingPoset.toPoset x).symm.trans e
        map_rel_iff' := by
          intro a b
          change e ((StartingPoset.toPoset x).symm a) ≤ e ((StartingPoset.toPoset x).symm b) ↔
            a ≤ b
          let i : Fin (Fintype.card α) := (StartingPoset.toPoset x).symm a
          let j : Fin (Fintype.card α) := (StartingPoset.toPoset x).symm b
          have ha : a = StartingPoset.toPoset x i :=
            ((StartingPoset.toPoset x).apply_symm_apply a).symm
          have hb : b = StartingPoset.toPoset x j :=
            ((StartingPoset.toPoset x).apply_symm_apply b).symm
          rw [ha, hb, StartingPoset.toPoset_le_iff]
          simp only [Equiv.symm_apply_apply]
          rw [le_iff_eq_or_lt, hrel i j, hx_lt i j]
          exact or_congr ⟨fun h ↦ e.injective h, fun h ↦ congrArg e h⟩ Iff.rfl }
    exact isUnitIntervalOrder_iff.mpr ⟨Fintype.card α, x, hx, ⟨iso.symm⟩⟩

end ScottSuppesTheorem

end

end Papers.arxiv_2212_13040
