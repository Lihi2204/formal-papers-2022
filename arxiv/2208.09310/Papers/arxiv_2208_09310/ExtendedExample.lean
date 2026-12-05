module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.ExtendedExampleCore

import Mathlib.Tactic.Linarith

/-!
# §6.3 Extended Example: Arrival Words, Involution Orbits, and All-Slope Equidistribution

Formalizes the second half of §6.3 (`L2541–2632`) of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `extEx_six_one_arrivalWords_and_irsc`: explicit `mrscArrivalWord 3 1 2` table for `(6, 1)` and
  `(4, 3)` up to `k = 12` (`k₁ = 4`), `boringArrivalWord` agreement for `w > 9` matching the
  four-branch formula (`L2553–2558`), and `irsc 3 1 2 extPart61 = extPart43`.
- `extEx_step_chain_identities`, `extEx_irsc_tables`, `extEx_composite_orbits`,
  `extEx_equidistribution_all_pos`: step-by-step slope-shift identities, full involution tables
  under $I_{3,1,2}$, $I_{1,1,2}$, $I_{1,3,2}$, composite orbits
  $I_{1,3,2} \circ I_{1,1,2} \circ I_{3,1,2}$, and direct equidistribution over
  $\mathrm{Par}^2_{(2,1)}(7)$ for all $x \in (0, \infty)$.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §6.3)

- `L2541–2620` & Fig. `multex1`: `extEx_six_one_arrivalWords_and_irsc`.
- `L2622–2631`: `extEx_step_chain_identities`, `extEx_irsc_tables`, `extEx_composite_orbits`,
  `extEx_equidistribution_all_pos`.

-/

public section
open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Computable arrival-word tables, BFS tree distances, and `irsc` verification -/

private theorem eq_of_perm_of_pairwise_lt_ext :
    ∀ {l₁ l₂ : List ℤ}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: _, b :: _, hp, h₁, h₂ => by
    obtain ⟨ha₁, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb₂, ht₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hb'; · rfl
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | ha'; · rfl
      exact absurd ((ha₁ b hb').trans (hb₂ a ha')) (lt_irrefl a)
    subst hab
    exact congrArg (a :: ·)
      (eq_of_perm_of_pairwise_lt_ext (by simpa using List.cons_perm_iff_perm_erase.mp hp) ht₁ ht₂)

private def extInsertPair (p : ℤ × SEDir) : List (ℤ × SEDir) → List (ℤ × SEDir)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: extInsertPair p qs

private def extSortPairs : List (ℤ × SEDir) → List (ℤ × SEDir)
  | [] => []
  | p :: ps => extInsertPair p (extSortPairs ps)

private theorem mem_extInsertPair {a p : ℤ × SEDir} :
    ∀ {l : List (ℤ × SEDir)}, a ∈ extInsertPair p l ↔ a = p ∨ a ∈ l
  | [] => by simp [extInsertPair]
  | q :: qs => by
    dsimp only [extInsertPair]; split_ifs
    · simp
    · simp [mem_extInsertPair, or_left_comm]

private theorem mem_extSortPairs {a : ℤ × SEDir} :
    ∀ {l : List (ℤ × SEDir)}, a ∈ extSortPairs l ↔ a ∈ l
  | [] => by simp [extSortPairs]
  | p :: ps => by simp [extSortPairs, mem_extInsertPair, mem_extSortPairs]

private def extPairsForNat (r s c : ℕ) (rowF colF : ℕ → ℕ) (By Bx : ℕ)
    (v : ℤ) (i : ℕ) : List (ℤ × SEDir) :=
  let southPairs := (List.range (By + 1)).filterMap fun y ↦
    let x := rowF y
    let v' : ℤ := (s : ℤ) * x + (r : ℤ) * y
    let j : ℤ := (x : ℤ) - y
    if v' = v ∧ j % (c : ℤ) = (i : ℤ) then some (j, .south) else none
  let eastPairs := (List.range (Bx + 1)).filterMap fun x ↦
    let y := colF x
    let v' : ℤ := (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y
    let j : ℤ := (x : ℤ) + 1 - y
    if v' = v ∧ j % (c : ℤ) = (i : ℤ) then some (j, .east) else none
  extSortPairs (southPairs ++ eastPairs)

private theorem emod_eq_zmod_val_iff_ext {c : ℕ} (hc : 0 < c) (j : ℤ) (i : ZMod c) :
    j % (c : ℤ) = (i.val : ℤ) ↔ ((j : ℤ) : ZMod c) = i := by
  have _ : NeZero c := ⟨hc.ne'⟩
  have hival_lt : (i.val : ℤ) < (c : ℤ) := Int.ofNat_lt.mpr i.val_lt
  have hcast_i : ((i.val : ℤ) : ZMod c) = i := by simp
  conv_rhs =>
    rw [← hcast_i, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hival_lt]

private theorem mrscArrivalWord_eq_of_bound_ext {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam : YoungDiagram} {rowF colF : ℕ → ℕ} (hrow : ∀ y, lam.rowLen y = rowF y)
    (hcol : ∀ x, lam.colLen x = colF x) {By Bx Vmax : ℕ}
    (hVy : (Vmax : ℤ) < (r : ℤ) * ((By : ℤ) + 1))
    (hVx : (Vmax : ℤ) < (s : ℤ) * ((Bx : ℤ) + 2))
    {u : ℤ × ZMod c} (huV : u.1 ≤ (Vmax : ℤ))
    (hpair : ((extPairsForNat r s c rowF colF By Bx u.1 u.2.val).map Prod.fst).Pairwise (· < ·)) :
    mrscArrivalWord r s c lam u =
      (extPairsForNat r s c rowF colF By Bx u.1 u.2.val).map Prod.snd := by
  set ps := extPairsForNat r s c rowF colF By Bx u.1 u.2.val
  have hps_spec : ∀ p ∈ ps,
      (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam p.1) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam p.1) = p.2 := by
    intro ⟨j, d⟩ hp
    rw [show ps = extPairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, extPairsForNat,
      mem_extSortPairs, List.mem_append] at hp
    rcases hp with hS | hE
    · rw [List.mem_filterMap] at hS
      obtain ⟨y, _, hsome⟩ := hS; dsimp only at hsome
      split_ifs at hsome with hcond
      obtain ⟨rfl⟩ := Option.some.inj hsome
      have hu_eq : mrscVertexMap r s c (rowF y, y) = u := by
        rw [mrscVertexMap_apply]
        exact Prod.ext hcond.1 ((emod_eq_zmod_val_iff_ext hc _ u.2).mp hcond.2)
      exact (isMrscArrival_south_iff).mpr
        ⟨rowF y, y, isBoundarySouthStep_iff.mpr (hrow y).symm, hu_eq, rfl⟩
    · rw [List.mem_filterMap] at hE
      obtain ⟨x, _, hsome⟩ := hE; dsimp only at hsome
      split_ifs at hsome with hcond
      obtain ⟨rfl⟩ := Option.some.inj hsome
      have hu_eq : mrscVertexMap r s c (x + 1, colF x) = u := by
        rw [mrscVertexMap_apply]
        refine Prod.ext hcond.1 ?_
        simpa [add_sub_assoc] using (emod_eq_zmod_val_iff_ext hc _ u.2).mp hcond.2
      exact (isMrscArrival_east_iff).mpr
        ⟨x, colF x, isBoundaryEastStep_iff.mpr (hcol x).symm, hu_eq, by dsimp only; ring⟩
  have hmem_idx : ∀ j : ℤ,
      j ∈ mrscArrivalIndices r s c lam u ↔ j ∈ ps.map Prod.fst := fun j ↦ by
    rw [mem_mrscArrivalIndices_iff hr hs]
    refine ⟨fun htgt ↦ ?_, fun hj ↦ ?_⟩
    · rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j))
          with hdir | hdir
      · obtain ⟨x, y, hS, hu_eq, hj_eq⟩ := isMrscArrival_south_iff.mp ⟨htgt, hdir⟩
        have hx_eq : x = rowF y := (isBoundarySouthStep_iff.mp hS).trans (hrow y)
        subst hx_eq hj_eq
        have hv_eq : (s : ℤ) * (rowF y : ℤ) + (r : ℤ) * (y : ℤ) = u.1 := by
          simpa [mrscVertexMap_apply] using congrArg Prod.fst hu_eq
        have hy_le : y ≤ By := by
          have : (r : ℤ) * (y : ℤ) < (r : ℤ) * ((By : ℤ) + 1) := by nlinarith
          exact_mod_cast (by linarith [lt_of_mul_lt_mul_left this (by positivity : (0 : ℤ) ≤ r)])
        have hmod : (((rowF y : ℤ) - y) % (c : ℤ)) = (u.2.val : ℤ) :=
          (emod_eq_zmod_val_iff_ext hc _ u.2).mpr
            (by simpa [mrscVertexMap_apply] using congrArg Prod.snd hu_eq)
        refine List.mem_map.mpr ⟨((rowF y : ℤ) - y, .south), ?_, rfl⟩
        rw [show ps = extPairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, extPairsForNat,
          mem_extSortPairs, List.mem_append]
        refine Or.inl (List.mem_filterMap.mpr ⟨y, List.mem_range.mpr (by omega), ?_⟩)
        dsimp only; rw [ite_eq_left ⟨hv_eq, hmod⟩]
      · obtain ⟨x, y, hE, hu_eq, hj_eq⟩ := isMrscArrival_east_iff.mp ⟨htgt, hdir⟩
        have hy_eq : y = colF x := (isBoundaryEastStep_iff.mp hE).trans (hcol x)
        subst hy_eq hj_eq
        have hv_eq : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * (colF x : ℤ) = u.1 := by
          simpa [mrscVertexMap_apply] using congrArg Prod.fst hu_eq
        have hx_le : x ≤ Bx := by
          have : (s : ℤ) * ((x : ℤ) + 1) < (s : ℤ) * ((Bx : ℤ) + 2) := by nlinarith
          have hlt := lt_of_mul_lt_mul_left this (by positivity : (0 : ℤ) ≤ s)
          omega
        have hmod : (((x : ℤ) + 1 - colF x) % (c : ℤ)) = (u.2.val : ℤ) :=
          (emod_eq_zmod_val_iff_ext hc _ u.2).mpr
            (by simpa [mrscVertexMap_apply, add_sub_assoc] using congrArg Prod.snd hu_eq)
        refine List.mem_map.mpr ⟨((x : ℤ) + 1 - colF x, .east), ?_, by dsimp only; ring⟩
        rw [show ps = extPairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, extPairsForNat,
          mem_extSortPairs, List.mem_append]
        refine Or.inr (List.mem_filterMap.mpr ⟨x, List.mem_range.mpr (by omega), ?_⟩)
        dsimp only; rw [ite_eq_left ⟨hv_eq, hmod⟩]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
      exact (hps_spec p hp).1
  have hperm := (List.perm_ext_iff_of_nodup (nodup_mrscArrivalIndices r s c lam u)
    (hpair.imp ne_of_lt)).mpr hmem_idx
  have hidx_eq : mrscArrivalIndices r s c lam u = ps.map Prod.fst :=
    eq_of_perm_of_pairwise_lt_ext hperm (pairwise_lt_mrscArrivalIndices r s c lam u) hpair
  rw [mrscArrivalWord_def, hidx_eq, List.map_map]
  exact List.map_congr_left fun p hp ↦ (hps_spec p hp).2

private def extMkWordTable (r s c k : ℕ) (rows : List ℕ) (By Bx : ℕ) :
    List (List (List SEDir)) :=
  (List.range (k + 1)).map fun v : ℕ ↦
    (List.range c).map fun j : ℕ ↦
      (extPairsForNat r s c (extRowF rows) (extColF rows) By Bx (v : ℤ) j).map Prod.snd

private def extWordAt (tbl : List (List (List SEDir))) (v j : ℕ) : List SEDir :=
  (tbl.getD v []).getD j []

private theorem extWordAt_eq (r s c k : ℕ) (rows : List ℕ) (By Bx : ℕ)
    {v j : ℕ} (hv : v ≤ k) (hj : j < c) :
    extWordAt (extMkWordTable r s c k rows By Bx) v j =
      (extPairsForNat r s c (extRowF rows) (extColF rows) By Bx v j).map Prod.snd := by
  dsimp only [extWordAt, extMkWordTable]
  have h1 : v < ((List.range (k + 1)).map fun v : ℕ ↦
      (List.range c).map fun j : ℕ ↦
        (extPairsForNat r s c (extRowF rows) (extColF rows) By Bx (v : ℤ) j).map
          Prod.snd).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ h1, List.getElem_map, List.getElem_range]
  have h2 : j < ((List.range c).map fun j : ℕ ↦
      (extPairsForNat r s c (extRowF rows) (extColF rows) By Bx (v : ℤ) j).map
        Prod.snd).length := by
    simp [hj]
  rw [List.getD_eq_getElem _ _ h2, List.getElem_map, List.getElem_range]

private def extDistLookup (tbl : List (ℕ × ℕ × ℕ)) (v j : ℕ) : ℕ :=
  match tbl.find? (fun p ↦ p.1 == v && p.2.1 == j) with
  | some p => p.2.2
  | none => 0

private def extBfsAux (r s c k : ℕ) (w : List (List (List SEDir))) :
    ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, (u, i, d) :: q, seen =>
      let candE :=
        let v := u + s; let j := (i + 1) % c
        if v ≤ k && !(v == k && j == 0) && (extWordAt w v j).head? == some .east &&
            !(seen.any fun p ↦ p.1 == v && p.2.1 == j)
          then [(v, j, d + 1)] else []
      let candS :=
        if r ≤ u then
          let v := u - r; let j := (i + 1) % c
          if !(v == k && j == 0) && (extWordAt w v j).head? == some .south &&
              !(seen.any fun p ↦ p.1 == v && p.2.1 == j)
            then [(v, j, d + 1)] else []
        else []
      let add := candE ++ candS
      extBfsAux r s c k w n (q ++ add) (seen ++ add)

private def extMkDistTable (r s c k : ℕ) (w : List (List (List SEDir))) : List (List ℕ) :=
  let bfs := extBfsAux r s c k w ((k + 1) * c + 1) [(k, 0, 0)] [(k, 0, 0)]
  (List.range (k + 1)).map fun v ↦
    (List.range c).map fun j ↦ extDistLookup bfs v j

private def extDistAt (dt : List (List ℕ)) (v j : ℕ) : ℕ :=
  (dt.getD v []).getD j 0

private def extIsSwBool (r s c k : ℕ) (wt : List (List (List SEDir))) (dt : List (List ℕ))
    (v j : ℕ) : Bool :=
  let jp := (c + j - 1) % c
  !(v == k && j == 0) &&
    (0 < (extWordAt wt v j).count .east) && (0 < (extWordAt wt v j).count .south) &&
    (s ≤ v) && ((extWordAt wt (v - s) jp) != []) &&
    (v + r ≤ k) && ((extWordAt wt (v + r) jp) != []) &&
    (extDistAt dt (v - s) jp == extDistAt dt (v + r) jp)

private theorem mrscArrivalWord_ofRowLens_le {r s c k : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {rows : List ℕ} (hsort : rows.SortedGE) {By Bx : ℕ}
    (hVy : (k : ℤ) < (r : ℤ) * ((By : ℤ) + 1))
    (hVx : (k : ℤ) < (s : ℤ) * ((Bx : ℤ) + 2))
    (hpair : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ((extPairsForNat r s c (extRowF rows) (extColF rows) By Bx v j).map Prod.fst).Pairwise
        (· < ·))
    {v j : ℕ} (hv : v ≤ k) (hj : j < c) :
    mrscArrivalWord r s c (ofRowLens rows hsort) ((v : ℤ), (j : ZMod c)) =
      extWordAt (extMkWordTable r s c k rows By Bx) v j := by
  have _ : NeZero c := ⟨hc.ne'⟩
  have hval : ((j : ZMod c)).val = j := ZMod.val_natCast_of_lt hj
  have hp := hpair v (List.mem_range.mpr (Nat.lt_succ_of_le hv)) j (List.mem_range.mpr hj)
  have hm := mrscArrivalWord_eq_of_bound_ext hr hs hc
    (fun y ↦ rowLen_ofRowLens_eq_ext y) (fun x ↦ colLen_ofRowLens_eq_ext hsort x)
    hVy hVx (u := ((v : ℤ), (j : ZMod c))) (by dsimp only; exact_mod_cast hv)
    (by dsimp only; rw [hval]; exact hp)
  dsimp only at hm
  rw [hm, hval, extWordAt_eq r s c k rows By Bx hv hj]

private theorem cutoffTreeDist_eq_of_table_ext {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram}
    (hle : lam ≤ rskDiagram r s k)
    (wt : List (List (List SEDir))) (dt : List (List ℕ))
    (hword : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      mrscArrivalWord r s c lam ((v : ℤ), (j : ZMod c)) = extWordAt wt v j)
    (hroot : extDistAt dt k 0 = 0)
    (hstep : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ¬ (v = k ∧ j = 0) →
        ((extWordAt wt v j).head? = some .east →
          s ≤ v ∧ extDistAt dt v j = extDistAt dt (v - s) ((c + j - 1) % c) + 1) ∧
        ((extWordAt wt v j).head? = some .south →
          v + r ≤ k ∧ extDistAt dt v j = extDistAt dt (v + r) ((c + j - 1) % c) + 1))
    (u : CutoffVert r s c lam k) :
    cutoffTreeDist hr hs hk hc_dvd hle u = extDistAt dt u.1.1.toNat u.1.2.val := by
  have _ : NeZero c := ⟨hc.ne'⟩
  have hword_u : ∀ w : CutoffVert r s c lam k,
      mrscArrivalWord r s c lam w.1 = extWordAt wt w.1.1.toNat w.1.2.val := fun w ↦ by
    have hw0 := w.2.1.fst_nonneg
    have hwk := w.2.2
    have h := hword w.1.1.toNat (List.mem_range.mpr (by omega)) w.1.2.val
      (List.mem_range.mpr w.1.2.val_lt)
    rwa [Int.toNat_of_nonneg hw0, ZMod.natCast_zmod_val] at h
  have hsub_val : ∀ z : ZMod c, (z - 1).val = (c + z.val - 1) % c := fun z ↦ by
    have hz : ((z.val : ℤ) - 1 : ℤ) % (c : ℤ) = (((c + z.val - 1) % c : ℕ) : ℤ) := by
      have hcz := Int.add_mul_emod_self_left ((z.val : ℤ) - 1) (c : ℤ) 1
      have : ((z.val : ℤ) - 1) + (c : ℤ) * 1 = ((c + z.val - 1 : ℕ) : ℤ) := by omega
      rw [← hcz, this, ← Int.natCast_emod]
    have h := (emod_eq_zmod_val_iff_ext hc ((z.val : ℤ) - 1) (z - 1)).mpr (by simp)
    rw [hz] at h
    exact (Int.ofNat.inj h).symm
  have hstep' : ∀ e ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      extDistAt dt ((cutoffGraph r s c lam k).tgt e).1.1.toNat
          ((cutoffGraph r s c lam k).tgt e).1.2.val =
        extDistAt dt ((cutoffGraph r s c lam k).src e).1.1.toNat
          ((cutoffGraph r s c lam k).src e).1.2.val + 1 := by
    intro e he
    obtain ⟨hv_ne, hhd⟩ := head?_mrscArrivalWord_eq_of_mem_cutoffTreeEdges hr hs hk hc_dvd hle he
    set v := (cutoffGraph r s c lam k).tgt e
    rw [hword_u v] at hhd
    have hv0 := v.2.1.fst_nonneg
    have hvk := v.2.2
    have hne' : ¬ (v.1.1.toNat = k ∧ v.1.2.val = 0) := fun ⟨h1, h2⟩ ↦ by
      apply hv_ne; apply Subtype.ext; rw [cutoffRoot_coe]; apply Prod.ext
      · omega
      · rw [← ZMod.natCast_zmod_val v.1.2, h2]; simp
    have hst := hstep v.1.1.toNat (List.mem_range.mpr (by omega)) v.1.2.val
      (List.mem_range.mpr v.1.2.val_lt) hne'
    rcases SEDir.eq_south_or_eq_east e.1.dir with hS | hE
    · rw [hS] at hhd
      have hsrc := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hS
      rw [← cutoffGraph_tgt_coe, ← cutoffGraph_src_coe] at hsrc
      rw [hsrc]; dsimp only
      have hto : (v.1.1 + (r : ℤ)).toNat = v.1.1.toNat + r := by omega
      rw [hto, hsub_val v.1.2]; exact (hst.2 hhd).2
    · rw [hE] at hhd
      have hsrc := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hE
      rw [← cutoffGraph_tgt_coe, ← cutoffGraph_src_coe] at hsrc
      rw [hsrc]; dsimp only
      have ⟨hs_le, hdist_eq⟩ := hst.1 hhd
      have hto : (v.1.1 - (s : ℤ)).toNat = v.1.1.toNat - s := by omega
      rw [hto, hsub_val v.1.2]; exact hdist_eq
  have hroot' : extDistAt dt (cutoffRoot hr hs hk hc_dvd hle).1.1.toNat
      (cutoffRoot hr hs hk hc_dvd hle).1.2.val = 0 := by
    rw [cutoffRoot_coe]; dsimp only; rwa [Int.toNat_natCast, ZMod.val_zero]
  rw [cutoffTreeDist_def]
  exact directedTreeDist_eq_of_step (d := fun w ↦ extDistAt dt w.1.1.toNat w.1.2.val)
    (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle) hstep' hroot' u

private theorem irsc_eq_of_table {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {rows₁ rows₂ : List ℕ} (hsort₁ : rows₁.SortedGE) (hsort₂ : rows₂.SortedGE)
    {By Bx : ℕ}
    (hVy : (k : ℤ) < (r : ℤ) * ((By : ℤ) + 1))
    (hVx : (k : ℤ) < (s : ℤ) * ((Bx : ℤ) + 2))
    (hle₁ : ofRowLens rows₁ hsort₁ ≤ rskDiagram r s k)
    (hle₂ : ofRowLens rows₂ hsort₂ ≤ rskDiagram r s k)
    (hpair₁ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ((extPairsForNat r s c (extRowF rows₁) (extColF rows₁) By Bx v j).map Prod.fst).Pairwise
        (· < ·))
    (hpair₂ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ((extPairsForNat r s c (extRowF rows₂) (extColF rows₂) By Bx v j).map Prod.fst).Pairwise
        (· < ·))
    (wt₁ wt₂ : List (List (List SEDir))) (dt : List (List ℕ))
    (hwt₁ : wt₁ = extMkWordTable r s c k rows₁ By Bx)
    (hwt₂ : wt₂ = extMkWordTable r s c k rows₂ By Bx)
    (hroot : extDistAt dt k 0 = 0)
    (hstep_ok : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ¬ (v = k ∧ j = 0) →
        ((extWordAt wt₁ v j).head? = some .east →
          s ≤ v ∧ extDistAt dt v j = extDistAt dt (v - s) ((c + j - 1) % c) + 1) ∧
        ((extWordAt wt₁ v j).head? = some .south →
          v + r ≤ k ∧ extDistAt dt v j = extDistAt dt (v + r) ((c + j - 1) % c) + 1))
    (hroot_eq : extWordAt wt₁ k 0 = extWordAt wt₂ k 0)
    (hrev_ok : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ¬ (v = k ∧ j = 0) →
        extWordAt wt₂ v j =
          if extIsSwBool r s c k wt₁ dt v j then (extWordAt wt₁ v j).reverse
          else match extWordAt wt₁ v j with | [] => [] | d :: tl => d :: tl.reverse) :
    irsc r s c (ofRowLens rows₁ hsort₁) = ofRowLens rows₂ hsort₂ := by
  have _ : NeZero c := ⟨hc.ne'⟩
  set lam₁ := ofRowLens rows₁ hsort₁
  set lam₂ := ofRowLens rows₂ hsort₂
  have hw₁ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      mrscArrivalWord r s c lam₁ ((v : ℤ), (j : ZMod c)) = extWordAt wt₁ v j := by
    intro v hv j hj
    rw [hwt₁]
    exact mrscArrivalWord_ofRowLens_le hr hs hc hsort₁ hVy hVx hpair₁
      (Nat.lt_succ_iff.mp (List.mem_range.mp hv)) (List.mem_range.mp hj)
  have hw₂ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      mrscArrivalWord r s c lam₂ ((v : ℤ), (j : ZMod c)) = extWordAt wt₂ v j := by
    intro v hv j hj
    rw [hwt₂]
    exact mrscArrivalWord_ofRowLens_le hr hs hc hsort₂ hVy hVx hpair₂
      (Nat.lt_succ_iff.mp (List.mem_range.mp hv)) (List.mem_range.mp hj)
  have hdist : ∀ u : CutoffVert r s c lam₁ k,
      cutoffTreeDist hr hs hk hc_dvd hle₁ u = extDistAt dt u.1.1.toNat u.1.2.val :=
    cutoffTreeDist_eq_of_table_ext hr hs hc hk hc_dvd hle₁ wt₁ dt hw₁ hroot hstep_ok
  refine mrscArrivalWord_injective (c := c) hr hs (funext fun u ↦ ?_)
  rw [mrscArrivalWord_irsc hr hs hc]
  rcases lt_or_ge (k : ℤ) u.1 with hgt | hle_k
  · rw [irscWord_eq_boringArrivalWord_of_gt_rskDiagram hr hs hle₁ hgt u.2,
      mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hle₂ hgt u.2]
  · rcases lt_or_ge u.1 0 with hneg | hnonneg
    · have hn₁ : ¬ IsMrscVert r s c lam₁ u := fun hm ↦ absurd hm.fst_nonneg (not_le.mpr hneg)
      have hn₂ : ¬ IsMrscVert r s c lam₂ u := fun hm ↦ absurd hm.fst_nonneg (not_le.mpr hneg)
      have hnw : ¬ IsMrscSwitch r s c lam₁ u := fun hsw ↦ hn₁ (isMrscVert_of_isMrscSwitch hsw)
      rw [irscWord_of_not_isMrscSwitch hnw, (mrscArrivalWord_eq_nil_iff hr hs).mpr hn₁,
        (mrscArrivalWord_eq_nil_iff hr hs).mpr hn₂]
    · set v := u.1.toNat
      set j := u.2.val
      have hvw : (v : ℤ) = u.1 := Int.toNat_of_nonneg hnonneg
      have hv_le : v ≤ k := by omega
      have hj_lt : j < c := u.2.val_lt
      have hu_eq : u = ((v : ℤ), (j : ZMod c)) :=
        Prod.ext hvw.symm (ZMod.natCast_zmod_val u.2).symm
      have hw₁_u : mrscArrivalWord r s c lam₁ u = extWordAt wt₁ v j := by
        rw [hu_eq]; exact hw₁ v (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj_lt)
      have hw₂_u : mrscArrivalWord r s c lam₂ u = extWordAt wt₂ v j := by
        rw [hu_eq]; exact hw₂ v (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj_lt)
      by_cases hkj : v = k ∧ j = 0
      · have hrt_u : u = ((k : ℤ), 0) := by
          rw [hu_eq, hkj.1, hkj.2, Nat.cast_zero]
        rw [hrt_u, irscWord_cutoffRoot hr hs hk hc_dvd hle₁, ← hrt_u, hw₁_u, hw₂_u, hkj.1, hkj.2,
          hroot_eq]
      · have hrev_vj := hrev_ok v (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj_lt) hkj
        by_cases hm₁ : IsMrscVert r s c lam₁ u
        · let cu : CutoffVert r s c lam₁ k := ⟨u, hm₁, hle_k⟩
          have hsw_iff : IsMrscSwitch r s c lam₁ u ↔ extIsSwBool r s c k wt₁ dt v j = true := by
            rw [isMrscSwitch_iff_isSwitchVert hr hs hk hc_dvd hle₁ cu, isSwitchVert_def]
            have hroot_iff : cu ≠ cutoffRoot hr hs hk hc_dvd hle₁ ↔ ¬ (v = k ∧ j = 0) := by
              rw [not_iff_not, Subtype.ext_iff, cutoffRoot_coe, Prod.ext_iff, ← hvw, Nat.cast_inj]
              refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by
                have hj0 : u.2.val = 0 := h
                rw [← ZMod.natCast_zmod_val u.2, hj0, Nat.cast_zero]⟩
              have hval := congrArg ZMod.val h
              change u.2.val = (0 : ZMod c).val at hval
              simpa [j] using hval
            have hsub_val : (u.2 - 1).val = (c + j - 1) % c := by
              have hz : ((j : ℤ) - 1 : ℤ) % (c : ℤ) = (((c + j - 1) % c : ℕ) : ℤ) := by
                have hcz := Int.add_mul_emod_self_left ((j : ℤ) - 1) (c : ℤ) 1
                have : ((j : ℤ) - 1) + (c : ℤ) * 1 = ((c + j - 1 : ℕ) : ℤ) := by omega
                rw [← hcz, this, ← Int.natCast_emod]
              have h := (emod_eq_zmod_val_iff_ext hc ((j : ℤ) - 1) (u.2 - 1)).mpr (by simp [j])
              rw [hz] at h; exact (Int.ofNat.inj h).symm
            have hcast_sub : (((c + j - 1) % c : ℕ) : ZMod c) = u.2 - 1 := by
              rw [← hsub_val, ZMod.natCast_zmod_val]
            have hlt_sub : (c + j - 1) % c < c := Nat.mod_lt _ hc
            have hE_cnt : mrscEin r s c lam₁ u = (extWordAt wt₁ v j).count .east := by
              rw [← count_east_mrscArrivalWord hr hs, hw₁_u]
            have hS_cnt : mrscSin r s c lam₁ u = (extWordAt wt₁ v j).count .south := by
              rw [← count_south_mrscArrivalWord hr hs, hw₁_u]
            have hE_ok : (IsMrscVert r s c lam₁ (u.1 - (s : ℤ), u.2 - 1) ∧
                  (u.1 - (s : ℤ), u.2 - 1).1 ≤ (k : ℤ)) ↔
                s ≤ v ∧ extWordAt wt₁ (v - s) ((c + j - 1) % c) ≠ [] := by
              constructor
              · rintro ⟨hmE, _⟩
                have h0 := hmE.fst_nonneg; dsimp only at h0
                have hsv : s ≤ v := by omega
                have hwE := hw₁ (v - s) (List.mem_range.mpr (by omega)) ((c + j - 1) % c)
                  (List.mem_range.mpr hlt_sub)
                rw [show ((v - s : ℕ) : ℤ) = u.1 - (s : ℤ) by omega, hcast_sub] at hwE
                exact ⟨hsv, by rw [← hwE]; exact (mrscArrivalWord_ne_nil_iff hr hs).mpr hmE⟩
              · rintro ⟨hsv, hneE⟩
                have hwE := hw₁ (v - s) (List.mem_range.mpr (by omega)) ((c + j - 1) % c)
                  (List.mem_range.mpr hlt_sub)
                rw [show ((v - s : ℕ) : ℤ) = u.1 - (s : ℤ) by omega, hcast_sub] at hwE
                exact ⟨(mrscArrivalWord_ne_nil_iff hr hs).mp (by rw [hwE]; exact hneE),
                  by dsimp only; omega⟩
            have hS_ok : (IsMrscVert r s c lam₁ (u.1 + (r : ℤ), u.2 - 1) ∧
                  (u.1 + (r : ℤ), u.2 - 1).1 ≤ (k : ℤ)) ↔
                v + r ≤ k ∧ extWordAt wt₁ (v + r) ((c + j - 1) % c) ≠ [] := by
              constructor
              · rintro ⟨hmS, hleS⟩
                dsimp only at hleS
                have hvr : v + r ≤ k := by omega
                have hwS := hw₁ (v + r) (List.mem_range.mpr (by omega)) ((c + j - 1) % c)
                  (List.mem_range.mpr hlt_sub)
                rw [show ((v + r : ℕ) : ℤ) = u.1 + (r : ℤ) by omega, hcast_sub] at hwS
                exact ⟨hvr, by rw [← hwS]; exact (mrscArrivalWord_ne_nil_iff hr hs).mpr hmS⟩
              · rintro ⟨hvr, hneS⟩
                have hwS := hw₁ (v + r) (List.mem_range.mpr (by omega)) ((c + j - 1) % c)
                  (List.mem_range.mpr hlt_sub)
                rw [show ((v + r : ℕ) : ℤ) = u.1 + (r : ℤ) by omega, hcast_sub] at hwS
                exact ⟨(mrscArrivalWord_ne_nil_iff hr hs).mp (by rw [hwS]; exact hneS),
                  by dsimp only; omega⟩
            have hdist_iff :
                (∀ (hE : IsMrscVert r s c lam₁ (u.1 - (s : ℤ), u.2 - 1) ∧
                    (u.1 - (s : ℤ), u.2 - 1).1 ≤ (k : ℤ))
                  (hS : IsMrscVert r s c lam₁ (u.1 + (r : ℤ), u.2 - 1) ∧
                    (u.1 + (r : ℤ), u.2 - 1).1 ≤ (k : ℤ)),
                  cutoffTreeDist hr hs hk hc_dvd hle₁ ⟨(u.1 - (s : ℤ), u.2 - 1), hE⟩ =
                    cutoffTreeDist hr hs hk hc_dvd hle₁ ⟨(u.1 + (r : ℤ), u.2 - 1), hS⟩) ↔
                (s ≤ v ∧ extWordAt wt₁ (v - s) ((c + j - 1) % c) ≠ [] →
                  v + r ≤ k ∧ extWordAt wt₁ (v + r) ((c + j - 1) % c) ≠ [] →
                  extDistAt dt (v - s) ((c + j - 1) % c) =
                    extDistAt dt (v + r) ((c + j - 1) % c)) := by
              refine ⟨fun hall hE' hS' ↦ ?_, fun hall hE' hS' ↦ ?_⟩
              · have hE'' := hE_ok.mpr hE'; have hS'' := hS_ok.mpr hS'
                have hdeq := hall hE'' hS''
                rw [hdist, hdist] at hdeq
                dsimp only at hdeq
                have hv1 : (u.1 - (s : ℤ)).toNat = v - s := by omega
                have hv2 : (u.1 + (r : ℤ)).toNat = v + r := by omega
                rwa [hv1, hv2, hsub_val] at hdeq
              · have hE'' := hE_ok.mp hE'; have hS'' := hS_ok.mp hS'
                have hdeq := hall hE'' hS''
                rw [hdist, hdist]
                dsimp only
                have hv1 : (u.1 - (s : ℤ)).toNat = v - s := by omega
                have hv2 : (u.1 + (r : ℤ)).toNat = v + r := by omega
                rwa [hv1, hv2, hsub_val]
            rw [hroot_iff, hE_cnt, hS_cnt, hdist_iff]
            by_cases hE_b : s ≤ v ∧ extWordAt wt₁ (v - s) ((c + j - 1) % c) ≠ []
            · by_cases hS_b : v + r ≤ k ∧ extWordAt wt₁ (v + r) ((c + j - 1) % c) ≠ []
              · have hkj_b : (!(v == k && j == 0)) = true := by simpa using not_and_or.mp hkj
                simp [extIsSwBool, hkj, hkj_b, hE_b.1, hE_b.2, hS_b.1, hS_b.2, and_assoc]
              · have hzero : (extWordAt wt₁ v j).count .south = 0 := by
                  by_contra hpos
                  have hpos' : 0 < mrscSin r s c lam₁ u := by rw [hS_cnt]; omega
                  obtain ⟨jS, hS_tgt, hS_dir⟩ := (mrscSin_pos_iff hr hs).mp hpos'
                  have hsrc : (mrscAmbientGraph r s c lam₁).src (mrscTour r s c lam₁ jS) =
                      (u.1 + (r : ℤ), u.2 - 1) := by
                    rw [mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hS_dir,
                      hS_tgt]
                  have hmS : IsMrscVert r s c lam₁ (u.1 + (r : ℤ), u.2 - 1) :=
                    ⟨(boundaryGraph lam₁).src (mrscTour r s c lam₁ jS), hsrc⟩
                  have hne_rt : u ≠ ((k : ℤ), 0) := fun heq ↦ hkj <| by
                    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
                    refine ⟨by dsimp only at h1; omega, ?_⟩
                    have h3 := congrArg ZMod.val h2; simpa [j] using h3
                  have hsrc_le := tgt_cutoff_src_le_of_ne_root hr hs hk hc_dvd hle₁
                    (hS_tgt ▸ hle_k) (hS_tgt ▸ hne_rt)
                  have hleS : (u.1 + (r : ℤ), u.2 - 1).1 ≤ (k : ℤ) := by
                    rw [← hsrc]; exact hsrc_le
                  exact hS_b (hS_ok.mp ⟨hmS, hleS⟩)
                simp [extIsSwBool, hkj, hzero, hS_b]
            · have hzero : (extWordAt wt₁ v j).count .east = 0 := by
                by_contra hpos
                have hpos' : 0 < mrscEin r s c lam₁ u := by rw [hE_cnt]; omega
                obtain ⟨jE, hE_tgt, hE_dir⟩ := (mrscEin_pos_iff hr hs).mp hpos'
                have hsrc : (mrscAmbientGraph r s c lam₁).src (mrscTour r s c lam₁ jE) =
                    (u.1 - (s : ℤ), u.2 - 1) := by
                  rw [mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hE_dir, hE_tgt]
                have hmE : IsMrscVert r s c lam₁ (u.1 - (s : ℤ), u.2 - 1) :=
                  ⟨(boundaryGraph lam₁).src (mrscTour r s c lam₁ jE), hsrc⟩
                have hleE : (u.1 - (s : ℤ), u.2 - 1).1 ≤ (k : ℤ) := by dsimp only; omega
                exact hE_b (hE_ok.mp ⟨hmE, hleE⟩)
              simp [extIsSwBool, hkj, hzero, hE_b]
          by_cases hsw : extIsSwBool r s c k wt₁ dt v j = true
          · rw [irscWord_of_isMrscSwitch (hsw_iff.mpr hsw), hw₁_u, hw₂_u, hrev_vj,
              ite_eq_left hsw]
          · rw [irscWord_of_not_isMrscSwitch (mt hsw_iff.mp hsw), hw₁_u, hw₂_u, hrev_vj,
              ite_eq_right hsw]
            rfl
        · have hnw : ¬ IsMrscSwitch r s c lam₁ u :=
            fun hsw ↦ hm₁ (isMrscVert_of_isMrscSwitch hsw)
          have hw1_nil : extWordAt wt₁ v j = [] := by
            rw [← hw₁_u]; exact (mrscArrivalWord_eq_nil_iff hr hs).mpr hm₁
          have hsw_f : extIsSwBool r s c k wt₁ dt v j = false := by
            simp [extIsSwBool, hw1_nil]
          rw [irscWord_of_not_isMrscSwitch hnw, hw₁_u, hw₂_u, hrev_vj, hsw_f, hw1_nil]
          rfl

private theorem extEx_irsc_check (r s c k k₁ By Bx : ℕ) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {rows₁ rows₂ : List ℕ} (hsort₁ : rows₁.SortedGE) (hsort₂ : rows₂.SortedGE)
    (hVy : (k : ℤ) < (r : ℤ) * ((By : ℤ) + 1)) (hVx : (k : ℤ) < (s : ℤ) * ((Bx : ℤ) + 2))
    (hb₁ : ∀ y ∈ List.range rows₁.length, ∀ x ∈ List.range (rows₁.getD y 0),
      s * (x + 1) + r * (y + 1) ≤ k)
    (hb₂ : ∀ y ∈ List.range rows₂.length, ∀ x ∈ List.range (rows₂.getD y 0),
      s * (x + 1) + r * (y + 1) ≤ k)
    (hp₁ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ((extPairsForNat r s c (extRowF rows₁) (extColF rows₁) By Bx v j).map Prod.fst).Pairwise
        (· < ·))
    (hp₂ : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ((extPairsForNat r s c (extRowF rows₂) (extColF rows₂) By Bx v j).map Prod.fst).Pairwise
        (· < ·))
    (hroot : extDistAt (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx)) k 0 = 0)
    (hstep : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c, ¬ (v = k ∧ j = 0) →
      ((extWordAt (extMkWordTable r s c k rows₁ By Bx) v j).head? = some .east →
        s ≤ v ∧
          extDistAt (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx)) v j =
            extDistAt (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx))
              (v - s) ((c + j - 1) % c) + 1) ∧
      ((extWordAt (extMkWordTable r s c k rows₁ By Bx) v j).head? = some .south →
        v + r ≤ k ∧
          extDistAt (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx)) v j =
            extDistAt (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx))
              (v + r) ((c + j - 1) % c) + 1))
    (hreq : extWordAt (extMkWordTable r s c k rows₁ By Bx) k 0 =
      extWordAt (extMkWordTable r s c k rows₂ By Bx) k 0)
    (hrev : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c, ¬ (v = k ∧ j = 0) →
      extWordAt (extMkWordTable r s c k rows₂ By Bx) v j =
        if extIsSwBool r s c k (extMkWordTable r s c k rows₁ By Bx)
            (extMkDistTable r s c k (extMkWordTable r s c k rows₁ By Bx)) v j
        then (extWordAt (extMkWordTable r s c k rows₁ By Bx) v j).reverse
        else match extWordAt (extMkWordTable r s c k rows₁ By Bx) v j with
          | [] => [] | d :: tl => d :: tl.reverse) :
    irsc r s c (ofRowLens rows₁ hsort₁) = ofRowLens rows₂ hsort₂ :=
  irsc_eq_of_table hr hs hc hk hc_dvd hsort₁ hsort₂ hVy hVx
    (le_rskDiagram_of_all hr hs hsort₁ hb₁) (le_rskDiagram_of_all hr hs hsort₂ hb₂) hp₁ hp₂
    _ _ _ rfl rfl hroot hstep hreq hrev

/-! ### 2. Explicit arrival words and $I_{3,1,2}((6, 1)) = (4, 3)$ (`L2541–2620`) -/

/-- Explicit §6.3 calculation (`L2541–2620`): `maxTopRightWeight 3 1 (6,1) = 9`, `k = 12`
(`k₁ = 4`), exact arrival words of `(6, 1)` and `(4, 3)` in $M_{3,1,2}$ up to weight `12`
(correcting `L2549–2550`'s pre-involution table at `(6, [0])` and `(8, [0])`), agreement with
the four-branch `w > 9` formula (`L2553–2558`), and `irsc 3 1 2 extPart61 = extPart43`. -/
theorem extEx_six_one_arrivalWords_and_irsc :
    maxTopRightWeight 3 1 extPart61 = 9 ∧
    extPart61 ≤ rskDiagram 3 1 12 ∧
    (mrscArrivalWord 3 1 2 extPart61 (4, 0) = [.south] ∧
      mrscArrivalWord 3 1 2 extPart61 (5, 1) = [.east] ∧
      mrscArrivalWord 3 1 2 extPart61 (6, 0) = [.south, .east, .south] ∧
      mrscArrivalWord 3 1 2 extPart61 (7, 1) = [.east, .east, .east] ∧
      mrscArrivalWord 3 1 2 extPart61 (8, 0) = [.east, .east] ∧
      mrscArrivalWord 3 1 2 extPart61 (9, 1) = [.south, .east, .east] ∧
      mrscArrivalWord 3 1 2 extPart61 (10, 0) = [.east] ∧
      mrscArrivalWord 3 1 2 extPart61 (11, 1) = [.east] ∧
      mrscArrivalWord 3 1 2 extPart61 (12, 0) = [.south, .east] ∧
      (∀ v : ℕ, v < 4 → ∀ i : ZMod 2, mrscArrivalWord 3 1 2 extPart61 ((v : ℤ), i) = []) ∧
      (∀ v ∈ ([4, 6, 8, 10, 12] : List ℕ),
        mrscArrivalWord 3 1 2 extPart61 ((v : ℤ), 1) = []) ∧
      (∀ v ∈ ([5, 7, 9, 11] : List ℕ),
        mrscArrivalWord 3 1 2 extPart61 ((v : ℤ), 0) = [])) ∧
    (∀ w : ℤ, 9 < w → ∀ i : ZMod 2,
      mrscArrivalWord 3 1 2 extPart61 (w, i) = boringArrivalWord 3 1 2 w i ∧
      boringArrivalWord 3 1 2 w i =
        if (3 : ℤ) ∣ w ∧ ((w : ZMod 2) = i) ∧ (((-(w / 3) : ℤ) : ZMod 2) = i)
        then [.south, .east]
        else if (w : ZMod 2) = i ∧ (¬ (3 : ℤ) ∣ w ∨ (((-(w / 3) : ℤ) : ZMod 2) ≠ i))
        then [.east]
        else if (3 : ℤ) ∣ w ∧ (((-(w / 3) : ℤ) : ZMod 2) = i) ∧ (w : ZMod 2) ≠ i
        then [.south]
        else []) ∧
    (mrscArrivalWord 3 1 2 extPart43 (4, 0) = [.south] ∧
      mrscArrivalWord 3 1 2 extPart43 (5, 1) = [.east] ∧
      mrscArrivalWord 3 1 2 extPart43 (6, 0) = [.south, .south, .east] ∧
      mrscArrivalWord 3 1 2 extPart43 (7, 1) = [.east, .east, .east] ∧
      mrscArrivalWord 3 1 2 extPart43 (8, 0) = [.east, .east] ∧
      mrscArrivalWord 3 1 2 extPart43 (9, 1) = [.south, .east, .east]) ∧
    irsc 3 1 2 extPart61 = extPart43 := by
  have hle9 : extPart61 ≤ rskDiagram 3 1 9 := by
    rw [extPart61_def]; exact le_rskDiagram_of_all (by decide) (by decide) (by decide) (by decide)
  have hwt9 : maxTopRightWeight 3 1 extPart61 = 9 := by
    have hle := (maxTopRightWeight_le_iff (by decide) (by decide)).mpr hle9
    have hge : 9 ≤ maxTopRightWeight 3 1 extPart61 :=
      topRight_weight_le_maxTopRightWeight 3 1 extPart61 (0, 5)
        (by rw [extPart61_def, mem_ofRowLens]; decide)
    omega
  have hle12 : extPart61 ≤ rskDiagram 3 1 12 := by
    rw [extPart61_def]; exact le_rskDiagram_of_all (by decide) (by decide) (by decide) (by decide)
  have hle43 : extPart43 ≤ rskDiagram 3 1 12 := by
    rw [extPart43_def]; exact le_rskDiagram_of_all (by decide) (by decide) (by decide) (by decide)
  have hpair1 : ∀ v ∈ List.range 13, ∀ j ∈ List.range 2,
      ((extPairsForNat 3 1 2 (extRowF [6, 1]) (extColF [6, 1]) 6 14 v j).map
        Prod.fst).Pairwise (· < ·) := by decide
  have hpair2 : ∀ v ∈ List.range 13, ∀ j ∈ List.range 2,
      ((extPairsForNat 3 1 2 (extRowF [4, 3]) (extColF [4, 3]) 6 14 v j).map
        Prod.fst).Pairwise (· < ·) := by decide
  let wt₁ := extMkWordTable 3 1 2 12 [6, 1] 6 14
  let wt₂ := extMkWordTable 3 1 2 12 [4, 3] 6 14
  let dt₁ := extMkDistTable 3 1 2 12 wt₁
  have hw61 : ∀ (v j : ℕ), v ≤ 12 → j < 2 →
      mrscArrivalWord 3 1 2 extPart61 ((v : ℤ), (j : ZMod 2)) = extWordAt wt₁ v j := by
    intro v j hv hj
    rw [extPart61_def]
    exact mrscArrivalWord_ofRowLens_le (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpair1 hv hj
  have hw43 : ∀ (v j : ℕ), v ≤ 12 → j < 2 →
      mrscArrivalWord 3 1 2 extPart43 ((v : ℤ), (j : ZMod 2)) = extWordAt wt₂ v j := by
    intro v j hv hj
    rw [extPart43_def]
    exact mrscArrivalWord_ofRowLens_le (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpair2 hv hj
  have hpt1 : ∀ (v j : ℕ), v ≤ 12 → j < 2 →
      ∀ (p : ℤ × ZMod 2), p = ((v : ℤ), (j : ZMod 2)) →
      ∀ (w : List SEDir), extWordAt wt₁ v j = w → mrscArrivalWord 3 1 2 extPart61 p = w :=
    fun v j hv hj _ hp _ hw ↦ hp ▸ (hw61 v j hv hj).trans hw
  have hpt2 : ∀ (v j : ℕ), v ≤ 12 → j < 2 →
      ∀ (p : ℤ × ZMod 2), p = ((v : ℤ), (j : ZMod 2)) →
      ∀ (w : List SEDir), extWordAt wt₂ v j = w → mrscArrivalWord 3 1 2 extPart43 p = w :=
    fun v j hv hj _ hp _ hw ↦ hp ▸ (hw43 v j hv hj).trans hw
  have hirsc_eq : irsc 3 1 2 extPart61 = extPart43 := by
    rw [extPart61_def, extPart43_def]
    exact irsc_eq_of_table (r := 3) (s := 1) (c := 2) (k := 12) (k₁ := 4)
      (by decide) (by decide) (by decide) rfl ⟨2, rfl⟩ (by decide) (by decide)
      (By := 6) (Bx := 14) (by decide) (by decide) (by rw [← extPart61_def]; exact hle12)
      (by rw [← extPart43_def]; exact hle43) hpair1 hpair2 wt₁ wt₂ dt₁ rfl rfl
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨hwt9, hle12, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hirsc_eq⟩
  · exact hpt1 4 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 5 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 6 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 7 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 8 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 9 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 10 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 11 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt1 12 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · intro v hv i
    rw [← ZMod.natCast_zmod_val i, hw61 v i.val (by omega) i.val_lt]
    have h0 : ∀ v' ∈ List.range 4, extWordAt wt₁ v' 0 = [] := by decide
    have h1 : ∀ v' ∈ List.range 4, extWordAt wt₁ v' 1 = [] := by decide
    fin_cases i
    · exact h0 v (List.mem_range.mpr hv)
    · exact h1 v (List.mem_range.mpr hv)
  · intro v hv
    have hnil1 : ∀ v' ∈ ([4, 6, 8, 10, 12] : List ℕ), extWordAt wt₁ v' 1 = [] := by decide
    have hle_v : v ≤ 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    exact (hw61 v 1 hle_v (by decide)).trans (hnil1 v hv)
  · intro v hv
    have hnil0 : ∀ v' ∈ ([5, 7, 9, 11] : List ℕ), extWordAt wt₁ v' 0 = [] := by decide
    have hle_v : v ≤ 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    exact (hw61 v 0 hle_v (by decide)).trans (hnil0 v hv)
  · intro w hw i
    refine ⟨mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram (by decide) (by decide) hle9 hw i,
      ?_⟩
    rw [boringArrivalWord_def]
    simp only [Nat.cast_ofNat, Nat.cast_one, Int.one_dvd, Int.ediv_one, true_and]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · exact hpt2 4 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt2 5 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt2 6 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt2 7 1 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt2 8 0 (by omega) (by decide) _ (by decide) _ (by decide)
  · exact hpt2 9 1 (by omega) (by decide) _ (by decide) _ (by decide)

/-! ### 3. Full involution tables, composite orbits, and equidistribution (`L2622–2631`) -/

/-- Step-by-step slope-shift identities in §6.3 (`L2622–2624`), together with the counterexample
witness to the literal `L2622` $h^+_{1,2}$ / $h^-_{1,2}$ typo. -/
theorem extEx_step_chain_identities :
    (∀ lam ∈ parCoreFinset 2 extMu 7, hMinus 3 2 lam = hPlus 1 2 lam) ∧
    (∀ lam ∈ parCoreFinset 2 extMu 7, hMinus 1 2 lam = hPlus ((1 : ℝ≥0∞) / 3) 2 lam) ∧
    (∀ lam ∈ parCoreFinset 2 extMu 7, hMinus ((1 : ℝ≥0∞) / 3) 2 lam = hPlus 0 2 lam) ∧
    hPlus 4 2 extPart61 = hPlus 0 2 extPart211111 ∧
    (hPlus 1 2 extPart2221 ≠ hPlus 4 2 extPart61 ∧
      hPlus 1 2 extPart43 ≠ hMinus ((1 : ℝ≥0∞) / 3) 2 extPart43) := by
  classical
  obtain ⟨_, hv4, hvm3, hv1, hvm1, hv13, hvm13, hvd⟩ := extEx_values_and_distribution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    rw [parCoreFinset_two_extMu_seven] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro lam hlam
    rw [parCoreFinset_two_extMu_seven] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro lam hlam
    rw [parCoreFinset_two_extMu_seven] at hlam
    rcases hlam with rfl | rfl | rfl | rfl | rfl <;>
      rw [hPlus_zero_eq_divCParts] <;> omega
  · rw [hPlus_zero_eq_divCParts]; omega
  · exact ⟨by omega, by omega⟩

/-- Complete action of $I_{3,1,2}$, $I_{1,1,2}$, and $I_{1,3,2}$ on all five partitions of
$\mathrm{Par}^2_{(2,1)}(7)$ (`L2620–2629`). -/
theorem extEx_irsc_tables :
    (irsc 3 1 2 extPart61 = extPart43 ∧
      irsc 3 1 2 extPart43 = extPart61 ∧
      irsc 3 1 2 extPart4111 = extPart4111 ∧
      irsc 3 1 2 extPart2221 = extPart2221 ∧
      irsc 3 1 2 extPart211111 = extPart211111) ∧
    (irsc 1 1 2 extPart61 = extPart211111 ∧
      irsc 1 1 2 extPart211111 = extPart61 ∧
      irsc 1 1 2 extPart43 = extPart2221 ∧
      irsc 1 1 2 extPart2221 = extPart43 ∧
      irsc 1 1 2 extPart4111 = extPart4111) ∧
    (irsc 1 3 2 extPart61 = extPart61 ∧
      irsc 1 3 2 extPart43 = extPart43 ∧
      irsc 1 3 2 extPart4111 = extPart4111 ∧
      irsc 1 3 2 extPart2221 = extPart211111 ∧
      irsc 1 3 2 extPart211111 = extPart2221) := by
  have h312_61 : irsc 3 1 2 extPart61 = extPart43 :=
    extEx_six_one_arrivalWords_and_irsc.2.2.2.2.2
  have h312_43 : irsc 3 1 2 extPart43 = extPart61 := by
    rw [← h312_61, irsc_involutive]
  have h312_4111 : irsc 3 1 2 extPart4111 = extPart4111 := by
    rw [extPart4111_def]
    exact extEx_irsc_check 3 1 2 18 6 6 20 rfl ⟨3, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h312_2221 : irsc 3 1 2 extPart2221 = extPart2221 := by
    rw [extPart2221_def]
    exact extEx_irsc_check 3 1 2 18 6 6 20 rfl ⟨3, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h312_211111 : irsc 3 1 2 extPart211111 = extPart211111 := by
    rw [extPart211111_def]
    exact extEx_irsc_check 3 1 2 24 8 8 26 rfl ⟨4, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h112_61 : irsc 1 1 2 extPart61 = extPart211111 := by
    rw [extPart61_def, extPart211111_def]
    exact extEx_irsc_check 1 1 2 8 8 8 8 rfl ⟨4, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h112_211111 : irsc 1 1 2 extPart211111 = extPart61 := by
    rw [← h112_61, irsc_involutive]
  have h112_43 : irsc 1 1 2 extPart43 = extPart2221 := by
    rw [extPart43_def, extPart2221_def]
    exact extEx_irsc_check 1 1 2 8 8 8 8 rfl ⟨4, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h112_2221 : irsc 1 1 2 extPart2221 = extPart43 := by
    rw [← h112_43, irsc_involutive]
  have h112_4111 : irsc 1 1 2 extPart4111 = extPart4111 := by
    rw [extPart4111_def]
    exact extEx_irsc_check 1 1 2 8 8 8 8 rfl ⟨4, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132_61 : irsc 1 3 2 extPart61 = extPart61 := by
    rw [extPart61_def]
    exact extEx_irsc_check 1 3 2 24 8 26 8 rfl ⟨4, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132_43 : irsc 1 3 2 extPart43 = extPart43 := by
    rw [extPart43_def]
    exact extEx_irsc_check 1 3 2 18 6 20 6 rfl ⟨3, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132_4111 : irsc 1 3 2 extPart4111 = extPart4111 := by
    rw [extPart4111_def]
    exact extEx_irsc_check 1 3 2 18 6 20 6 rfl ⟨3, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132_2221 : irsc 1 3 2 extPart2221 = extPart211111 := by
    rw [extPart2221_def, extPart211111_def]
    exact extEx_irsc_check 1 3 2 12 4 14 4 rfl ⟨2, rfl⟩ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132_211111 : irsc 1 3 2 extPart211111 = extPart2221 := by
    rw [← h132_2221, irsc_involutive]
  exact ⟨⟨h312_61, h312_43, h312_4111, h312_2221, h312_211111⟩,
    ⟨h112_61, h112_211111, h112_43, h112_2221, h112_4111⟩,
    ⟨h132_61, h132_43, h132_4111, h132_2221, h132_211111⟩⟩

/-- Composite orbits $I_{1,3,2} \circ I_{1,1,2} \circ I_{3,1,2}$ across all five partitions in
$\mathrm{Par}^2_{(2,1)}(7)$ (`L2624–2629`). -/
theorem extEx_composite_orbits :
    irsc 1 3 2 (irsc 1 1 2 (irsc 3 1 2 extPart61)) = extPart211111 ∧
    irsc 1 3 2 (irsc 1 1 2 (irsc 3 1 2 extPart43)) = extPart2221 ∧
    irsc 1 3 2 (irsc 1 1 2 (irsc 3 1 2 extPart4111)) = extPart4111 ∧
    irsc 1 3 2 (irsc 1 1 2 (irsc 3 1 2 extPart2221)) = extPart43 ∧
    irsc 1 3 2 (irsc 1 1 2 (irsc 3 1 2 extPart211111)) = extPart61 := by
  obtain ⟨⟨h31, h32, h33, h34, h35⟩, ⟨h11, h12, h13, h14, h15⟩,
    ⟨h21, h22, h23, h24, h25⟩⟩ := extEx_irsc_tables
  refine ⟨by rw [h31, h13, h24], by rw [h32, h11, h25], by rw [h33, h15, h23],
    by rw [h34, h14, h22], by rw [h35, h12, h21]⟩

private theorem extEx_interval_const {r₁ r₂ x : ℝ≥0∞} (hx : x ∈ Set.Ioo r₁ r₂)
    (hdisj : (0 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (1 : ℝ≥0∞) / 3 ∉ Set.Ioo r₁ r₂ ∧
      (1 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (3 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ ⊤ ∉ Set.Ioo r₁ r₂)
    {lam : YoungDiagram} (hlam : lam ∈ parCoreFinset 2 extMu 7) :
    hPlus x 2 lam = hPlus r₁ 2 lam ∧ hMinus x 2 lam = hPlus r₁ 2 lam := by
  have ⟨hcritL, hcritU⟩ := extEx_critical_rationals
  have hL : ∀ b ∈ lam.cells, 2 ∣ lam.hookLength b →
      ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ :=
    fun b hb hdvd ↦ by
      rcases (hcritL _).mp ⟨lam, hlam, b, hb, hdvd, rfl⟩ with h | h | h | h <;> rw [h]
      · exact hdisj.1
      · exact hdisj.2.1
      · exact hdisj.2.2.1
      · exact hdisj.2.2.2.1
  have hU : ∀ b ∈ lam.cells, 2 ∣ lam.hookLength b →
      ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ :=
    fun b hb hdvd ↦ by
      rcases (hcritU _).mp ⟨lam, hlam, b, hb, hdvd, rfl⟩ with h | h | h | h <;> rw [h]
      · exact hdisj.2.1
      · exact hdisj.2.2.1
      · exact hdisj.2.2.2.1
      · exact hdisj.2.2.2.2
  rw [Set.mem_Ioo] at hx
  constructor
  · rw [hPlus_def, hPlus_def]; congr 1; ext b; rw [mem_hPlusCells_iff, mem_hPlusCells_iff]
    refine and_congr_right fun hb ↦ and_congr_right fun hdvd ↦ ?_
    have hl := hL b ((mem_cells _).mp hb) hdvd; have hu := hU b ((mem_cells _).mp hb) hdvd
    rw [Set.mem_Ioo] at hl hu
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun hgt ↦ hl ⟨hgt, h1.trans_lt hx.2⟩, hx.1.trans h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.trans hx.1.le, hx.2.trans_le (le_of_not_gt fun hgt ↦ hu ⟨h2, hgt⟩)⟩⟩
  · rw [hMinus_def, hPlus_def]; congr 1; ext b; rw [mem_hMinusCells_iff, mem_hPlusCells_iff]
    refine and_congr_right fun hb ↦ and_congr_right fun hdvd ↦ ?_
    have hl := hL b ((mem_cells _).mp hb) hdvd; have hu := hU b ((mem_cells _).mp hb) hdvd
    rw [Set.mem_Ioo] at hl hu
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun hgt ↦ hl ⟨hgt, h1.trans hx.2⟩, hx.1.trans_le h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.trans_lt hx.1, (hx.2.trans_le (le_of_not_gt fun hgt ↦ hu ⟨h2, hgt⟩)).le⟩⟩

/-- Direct verification of equidistribution of $h^+_{x,2}$ and $h^-_{x,2}$ over
$\mathrm{Par}^2_{(2,1)}(7)$ for all $x \in (0, \infty)$ (`L2631`). -/
theorem extEx_equidistribution_all_pos {S : Type*} [CommSemiring S] (t : S)
    {x : ℝ≥0∞} (hx0 : 0 < x) (hxtop : x ≠ ⊤) :
    ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus x 2 lam =
      ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hMinus x 2 lam := by
  classical
  have h13_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / 3 := by norm_num
  have h13_lt_1 : (1 : ℝ≥0∞) / 3 < 1 := by norm_num
  have h1_lt_3 : (1 : ℝ≥0∞) < 3 := by norm_num
  have h3_lt_top : (3 : ℝ≥0∞) < ⊤ := by norm_num
  have hdisj_of : ∀ {r₁ r₂ : ℝ≥0∞},
      (¬ r₁ < 0 ∨ ¬ 0 < r₂) → (¬ r₁ < 1 / 3 ∨ ¬ 1 / 3 < r₂) →
      (¬ r₁ < 1 ∨ ¬ 1 < r₂) → (¬ r₁ < 3 ∨ ¬ 3 < r₂) → (¬ r₁ < ⊤ ∨ ¬ (⊤ : ℝ≥0∞) < r₂) →
      (0 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (1 : ℝ≥0∞) / 3 ∉ Set.Ioo r₁ r₂ ∧
        (1 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (3 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ ⊤ ∉ Set.Ioo r₁ r₂ := by
    intro r₁ r₂ h0 h13 h1 h3 ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Set.mem_Ioo] <;> tauto
  obtain ⟨_, _, hvm3, hv1, hvm1, hv13, hvm13, _⟩ := extEx_values_and_distribution
  have hsum := extEx_distribution_four_three t
  have heq_point : ∀ (r₁ : ℝ≥0∞) (r₂ : ℝ≥0∞), x ∈ Set.Ioo r₁ r₂ →
      ((0 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (1 : ℝ≥0∞) / 3 ∉ Set.Ioo r₁ r₂ ∧
        (1 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ (3 : ℝ≥0∞) ∉ Set.Ioo r₁ r₂ ∧ ⊤ ∉ Set.Ioo r₁ r₂) →
      ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hPlus x 2 lam =
        ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ hMinus x 2 lam := by
    intro r₁ r₂ hxIoo hdisj
    have hL := Finset.sum_congr rfl fun lam hlam ↦
      congrArg (t ^ ·) (extEx_interval_const hxIoo hdisj hlam).1
    have hR := Finset.sum_congr rfl fun lam hlam ↦
      congrArg (t ^ ·) (extEx_interval_const hxIoo hdisj hlam).2
    exact hL.trans hR.symm
  have hsum_fn : ∀ g : YoungDiagram → ℕ,
      ∑ lam ∈ parCoreFinset 2 extMu 7, t ^ g lam =
        t ^ g extPart61 + t ^ g extPart43 + t ^ g extPart4111 +
          t ^ g extPart2221 + t ^ g extPart211111 := by
    intro g
    rw [show parCoreFinset 2 extMu 7 =
        {extPart61, extPart43, extPart4111, extPart2221, extPart211111} from
      Finset.ext fun ξ ↦ by simpa using parCoreFinset_two_extMu_seven ξ]
    have hnd : ∀ {w₁ w₂ : List ℕ} {hw₁ : w₁.SortedGE} {hw₂ : w₂.SortedGE} (y : ℕ),
        w₁.getD y 0 ≠ w₂.getD y 0 → ofRowLens w₁ hw₁ ≠ ofRowLens w₂ hw₂ := by
      intro w₁ w₂ hw₁ hw₂ y hne h
      have := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen y) h
      rw [rowLen_ofRowLens_eq_ext, rowLen_ofRowLens_eq_ext, extRowF_def, extRowF_def] at this
      exact hne this
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · ring
    · rw [extPart2221_def, extPart211111_def]
      exact fun h ↦ hnd 2 (by decide) (Finset.mem_singleton.mp h)
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h <;> exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h | h
      · exact hnd 1 (by decide) h
      · exact hnd 0 (by decide) h
      · exact hnd 0 (by decide) h
    · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rw [extPart61_def, extPart43_def, extPart4111_def, extPart2221_def, extPart211111_def] at h
      rcases h with h | h | h | h <;> exact hnd 0 (by decide) h
  rcases lt_trichotomy x ((1 : ℝ≥0∞) / 3) with h_lt | rfl | h_gt
  · exact heq_point 0 (1 / 3) ⟨hx0, h_lt⟩ (hdisj_of (Or.inl (by simp))
      (Or.inr (lt_irrefl _)) (Or.inr (not_lt_of_ge h13_lt_1.le))
      (Or.inr (not_lt_of_ge (h13_lt_1.trans h1_lt_3).le)) (Or.inr (by simp)))
  · rw [hsum_fn (hPlus ((1 : ℝ≥0∞) / 3) 2), hsum_fn (hMinus ((1 : ℝ≥0∞) / 3) 2),
      hv13.1, hv13.2.1, hv13.2.2.1, hv13.2.2.2.1, hv13.2.2.2.2,
      hvm13.1, hvm13.2.1, hvm13.2.2.1, hvm13.2.2.2.1, hvm13.2.2.2.2]
    ring
  · rcases lt_trichotomy x 1 with h_lt1 | rfl | h_gt1
    · exact heq_point (1 / 3) 1 ⟨h_gt, h_lt1⟩ (hdisj_of (Or.inl (not_lt_of_ge h13_pos.le))
        (Or.inl (lt_irrefl _)) (Or.inr (lt_irrefl _)) (Or.inr (not_lt_of_ge h1_lt_3.le))
        (Or.inr (by simp)))
    · rw [hsum_fn (hPlus 1 2), hsum_fn (hMinus 1 2),
        hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2,
        hvm1.1, hvm1.2.1, hvm1.2.2.1, hvm1.2.2.2.1, hvm1.2.2.2.2]
      ring
    · rcases lt_trichotomy x 3 with h_lt3 | rfl | h_gt3
      · exact heq_point 1 3 ⟨h_gt1, h_lt3⟩
          (hdisj_of (Or.inl (not_lt_of_ge (h13_pos.trans h13_lt_1).le))
            (Or.inl (not_lt_of_ge h13_lt_1.le)) (Or.inl (lt_irrefl _)) (Or.inr (lt_irrefl _))
            (Or.inr (by simp)))
      · exact hsum.2
      · exact heq_point 3 ⊤ ⟨h_gt3, lt_top_iff_ne_top.mpr hxtop⟩
          (hdisj_of (Or.inl (not_lt_of_ge (by positivity : (0 : ℝ≥0∞) ≤ 3)))
            (Or.inl (not_lt_of_ge (h13_lt_1.trans h1_lt_3).le))
            (Or.inl (not_lt_of_ge h1_lt_3.le)) (Or.inl (lt_irrefl _)) (Or.inr (lt_irrefl _)))

end Papers.arxiv_2208_09310
end
