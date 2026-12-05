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

public import Papers.arxiv_2208_09310.Involution

import Mathlib.Tactic.Linarith

/-!
# Examples and Counterexamples for Arrival Words, First-Arrival Trees, and Switch Vertices

Formalizes three concrete examples from §5 of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard Lean axioms:

1. `switchVertLiteral_counterexample`: counterexample to the literal vertex-only wording of
   Definition 5.6 (`L1921`), showing that `(3, [2])` in $M^{\le 6}_{1,1,3}((1,1))$ has both
   potential predecessors `(2, [1])` and `(4, [1])` at equal tree distance `4`
   (`IsSwitchVertLiteral`), yet has no incoming south edge (`mrscSin = 0`), so it is not a switch
   (`¬ IsSwitchVert`).
2. `example_five_one_fillinaxes`: Example 5.1 (`fillinaxes`, `L1692–1821`) for
   `(r, s, c) = (3, 2, 2)` and `μ = (12, 12, 10, 8, 7, 4, 1, 1, 1)`, verifying
   `maxTopRightWeight 3 2 μ = 30`, every arrival word up to weight `30`, and `boringArrivalWord`
   above weight `30`, while recording the exact corrected arrival words at `(26, [0])`,
   `(27, [1])`, and `(29, [0])`.
3. `example_five_seven_big_tree`: Example 5.7 (`Big tree 1`, `L1928–2045`) for the same `μ` in
   $M^{\le 36}_{3,2,2}(\mu)$ (`k₁ = 6`, `n = -12`, `L = 10`), classifying all 22 cutoff vertices
   into the 2 switches `(26, [0])` and `(26, [1])`, 11 eastern vertices, and 9 southern vertices,
   and proving the exact cylindrical winding numbers (`1` at `(26, [0])`, `(23, [1])`, `(28, [1])`,
   `(25, [0])` and `0` at the remaining 18 cutoff vertices).

## Main declarations

- `mrscWalkOfCutoffWalk`, `length_mrscWalkOfCutoffWalk`: lifts a `DirectedWalk` in `cutoffGraph` to
  a `MrscDirectedWalk` of the same length.
- `switchVertLiteral_counterexample`: `IsSwitchVertLiteral ∧ ¬ IsSwitchVert` witness at `(3, [2])`
  in $M^{\le 6}_{1,1,3}((1,1))$.
- `example_five_one_fillinaxes`: full verification of Example 5.1 (`fillinaxes`).
- `example_five_seven_big_tree`: full verification of Example 5.7 (`Big tree 1`), including
  switches, eastern/southern partition, and cylindrical winding numbers.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §5)

- Def. 5.6 (`L1921`): `switchVertLiteral_counterexample`.
- Ex. 5.1 (`fillinaxes`, `L1692–1821`): `example_five_one_fillinaxes`.
- Ex. 5.7 (`L1928–2045`, Fig. `Big tree 1`): `example_five_seven_big_tree`.

## Formalization notes

- Def. 5.6 (`L1921`) omits the requirement that `(v, [i])` actually receive both an east edge and
  a south edge (`0 < mrscEin` and `0 < mrscSin`), giving `IsSwitchVertLiteral`
  (`switchVertLiteral_counterexample`).
- Ex. 5.1 (`L1697–1698`, `L1772`, `L1784`, `L1810`): the table in `L1697–1698` writes
  `(26,[0]) ↦ SE` (actual `[.east, .south]`, matching `L1744`), `(27,[1]) ↦ SSE` (actual
  `[.south, .east, .south]`, matching `L1731`), and `(29,[0]) ↦ SS` (actual `[.east, .east]`,
  matching `L1768`/`L1808`); conversely `L1784` writes `SE` at `(26,[0])` and `L1772`/`L1810`
  write `SSE` at `(27,[1])`.
- Ex. 5.1 (`L1708`): the $S$-branch prints `either 3 ∤ w or 2 ∤ (w/2 - j)` with `3 ∤ w` instead of
  `2 ∤ w` (`s ∤ w` from `L1685`).
-/

public section
open scoped BigOperators Graph

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Lifted cutoff walks and computable arrival-word recovery -/

/-- Embeds a `DirectedWalk` in `cutoffGraph r s c lam k` into `MrscDirectedWalk r s c lam`. -/
def mrscWalkOfCutoffWalk {r s c : ℕ} {lam : YoungDiagram} {k : ℤ}
    {T : Finset (CutoffEdge r s c lam k)} {u w : CutoffVert r s c lam k} :
    (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T u w →
      MrscDirectedWalk r s c lam u.1 w.1
  | .nil _ => .nil _
  | .cons e _ hs ht rest =>
      .cons e.1 ((cutoffGraph_src_coe r s c lam k e).symm.trans (congrArg Subtype.val hs))
        ((cutoffGraph_tgt_coe r s c lam k e).symm.trans (congrArg Subtype.val ht))
        (mrscWalkOfCutoffWalk rest)

@[simp, grind =]
theorem length_mrscWalkOfCutoffWalk {r s c : ℕ} {lam : YoungDiagram} {k : ℤ}
    {T : Finset (CutoffEdge r s c lam k)} {u w : CutoffVert r s c lam k}
    (p : (cutoffGraph r s c lam k).toDirectedMultigraph.DirectedWalk T u w) :
    (mrscWalkOfCutoffWalk p).length = p.length := by
  induction p with
  | nil _ => unfold mrscWalkOfCutoffWalk; simp
  | cons _ _ _ _ _ ih =>
    unfold mrscWalkOfCutoffWalk; rw [MrscDirectedWalk.length_cons, ih]; rfl

private theorem eq_of_perm_of_pairwise_lt_ex :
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
      (eq_of_perm_of_pairwise_lt_ex (by simpa using List.cons_perm_iff_perm_erase.mp hp) ht₁ ht₂)

private theorem rowLen_ofRowLens_eq {w : List ℕ} {hw : w.SortedGE} (y : ℕ) :
    (ofRowLens w hw).rowLen y = w.getD y 0 := by
  by_cases hy : y < w.length
  · rw [List.getD_eq_getElem _ _ hy]; exact rowLen_ofRowLens ⟨y, hy⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hy)]
    by_contra h0
    have hm : (y, 0) ∈ ofRowLens w hw := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
    rw [mem_ofRowLens] at hm; exact hy hm.1

private theorem mem_ofRowLens_iff_lt_countP :
    ∀ (w : List ℕ) (_ : w.SortedGE) (x y : ℕ),
      (y, x) ∈ ofRowLens w ‹_› ↔ y < w.countP (fun r ↦ decide (x < r))
  | [], _, x, y => by simp [mem_ofRowLens]
  | a :: ws, hw, x, y => by
    obtain ⟨ha_ge, hws_pw⟩ := List.pairwise_cons.mp hw.pairwise
    have hws_sorted : ws.SortedGE := List.sortedGE_iff_pairwise.mpr hws_pw
    rw [mem_ofRowLens, List.countP_cons]
    by_cases hxa : x < a
    · simp only [decide_eq_true hxa, ite_true]
      cases y with
      | zero => simp [hxa]
      | succ y' =>
        have ih := mem_ofRowLens_iff_lt_countP ws hws_sorted x y'
        rw [mem_ofRowLens] at ih
        simp only [List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
        simpa [Nat.add_comm] using ih
    · have hno : ws.countP (fun r ↦ decide (x < r)) = 0 :=
        List.countP_eq_zero.mpr fun r hr ↦ by
          have hra : r ≤ a := ha_ge r hr
          simp [show ¬ x < r by omega]
      simp only [decide_eq_false hxa, hno]
      refine ⟨fun ⟨hy, hlt⟩ ↦ ?_, fun hlt ↦ absurd hlt (by simp)⟩
      cases y with
      | zero => exact absurd hlt hxa
      | succ y' =>
        have hmem : (a :: ws)[y' + 1] ∈ ws := List.getElem_mem _
        have hra : (a :: ws)[y' + 1] ≤ a := ha_ge _ hmem
        omega

private theorem colLen_ofRowLens_eq {w : List ℕ} (hw : w.SortedGE) (x : ℕ) :
    (ofRowLens w hw).colLen x = w.countP (fun r ↦ decide (x < r)) := by
  have hiff : ∀ y, y < (ofRowLens w hw).colLen x ↔ y < w.countP (fun r ↦ decide (x < r)) :=
    fun y ↦ mem_iff_lt_colLen.symm.trans (mem_ofRowLens_iff_lt_countP w hw x y)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact lt_irrefl _ ((hiff _).mpr h1)
  · exact lt_irrefl _ ((hiff _).mp h2)

private def insertPair (p : ℤ × SEDir) : List (ℤ × SEDir) → List (ℤ × SEDir)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertPair p qs

private def sortPairs : List (ℤ × SEDir) → List (ℤ × SEDir)
  | [] => []
  | p :: ps => insertPair p (sortPairs ps)

private theorem mem_insertPair {a p : ℤ × SEDir} :
    ∀ {l : List (ℤ × SEDir)}, a ∈ insertPair p l ↔ a = p ∨ a ∈ l
  | [] => by simp [insertPair]
  | q :: qs => by
    dsimp only [insertPair]
    split_ifs
    · simp
    · simp [mem_insertPair, or_left_comm]

private theorem mem_sortPairs {a : ℤ × SEDir} :
    ∀ {l : List (ℤ × SEDir)}, a ∈ sortPairs l ↔ a ∈ l
  | [] => by simp [sortPairs]
  | p :: ps => by simp [sortPairs, mem_insertPair, mem_sortPairs]

private def pairsForNat (r s c : ℕ) (rowF colF : ℕ → ℕ) (By Bx : ℕ)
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
  sortPairs (southPairs ++ eastPairs)

private theorem emod_eq_zmod_val_iff {c : ℕ} (hc : 0 < c) (j : ℤ) (i : ZMod c) :
    j % (c : ℤ) = (i.val : ℤ) ↔ ((j : ℤ) : ZMod c) = i := by
  have _ : NeZero c := ⟨hc.ne'⟩
  have hival_lt : (i.val : ℤ) < (c : ℤ) := Int.ofNat_lt.mpr i.val_lt
  have hcast_i : ((i.val : ℤ) : ZMod c) = i := by simp
  conv_rhs =>
    rw [← hcast_i, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hival_lt]

private theorem mrscArrivalWord_eq_of_bound {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam : YoungDiagram} {rowF colF : ℕ → ℕ} (hrow : ∀ y, lam.rowLen y = rowF y)
    (hcol : ∀ x, lam.colLen x = colF x) {By Bx Vmax : ℕ}
    (hVy : (Vmax : ℤ) < (r : ℤ) * ((By : ℤ) + 1))
    (hVx : (Vmax : ℤ) < (s : ℤ) * ((Bx : ℤ) + 2))
    {u : ℤ × ZMod c} (huV : u.1 ≤ (Vmax : ℤ))
    (hpair : ((pairsForNat r s c rowF colF By Bx u.1 u.2.val).map Prod.fst).Pairwise (· < ·)) :
    mrscArrivalWord r s c lam u =
      (pairsForNat r s c rowF colF By Bx u.1 u.2.val).map Prod.snd := by
  set ps := pairsForNat r s c rowF colF By Bx u.1 u.2.val
  have hps_spec : ∀ p ∈ ps,
      (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam p.1) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam p.1) = p.2 := by
    intro ⟨j, d⟩ hp
    rw [show ps = pairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, pairsForNat,
      mem_sortPairs, List.mem_append] at hp
    rcases hp with hS | hE
    · rw [List.mem_filterMap] at hS
      obtain ⟨y, _, hsome⟩ := hS
      dsimp only at hsome
      split_ifs at hsome with hcond
      obtain ⟨rfl⟩ := Option.some.inj hsome
      have hu_eq : mrscVertexMap r s c (rowF y, y) = u := by
        rw [mrscVertexMap_apply]
        exact Prod.ext hcond.1 ((emod_eq_zmod_val_iff hc _ u.2).mp hcond.2)
      exact (isMrscArrival_south_iff).mpr
        ⟨rowF y, y, isBoundarySouthStep_iff.mpr (hrow y).symm, hu_eq, rfl⟩
    · rw [List.mem_filterMap] at hE
      obtain ⟨x, _, hsome⟩ := hE
      dsimp only at hsome
      split_ifs at hsome with hcond
      obtain ⟨rfl⟩ := Option.some.inj hsome
      have hu_eq : mrscVertexMap r s c (x + 1, colF x) = u := by
        rw [mrscVertexMap_apply]
        refine Prod.ext hcond.1 ?_
        simpa [add_sub_assoc] using (emod_eq_zmod_val_iff hc _ u.2).mp hcond.2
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
          (emod_eq_zmod_val_iff hc _ u.2).mpr
            (by simpa [mrscVertexMap_apply] using congrArg Prod.snd hu_eq)
        refine List.mem_map.mpr ⟨((rowF y : ℤ) - y, .south), ?_, rfl⟩
        rw [show ps = pairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, pairsForNat,
          mem_sortPairs, List.mem_append]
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
          (emod_eq_zmod_val_iff hc _ u.2).mpr
            (by simpa [mrscVertexMap_apply, add_sub_assoc] using congrArg Prod.snd hu_eq)
        refine List.mem_map.mpr ⟨((x : ℤ) + 1 - colF x, .east), ?_, by dsimp only; ring⟩
        rw [show ps = pairsForNat r s c rowF colF By Bx u.1 u.2.val from rfl, pairsForNat,
          mem_sortPairs, List.mem_append]
        refine Or.inr (List.mem_filterMap.mpr ⟨x, List.mem_range.mpr (by omega), ?_⟩)
        dsimp only; rw [ite_eq_left ⟨hv_eq, hmod⟩]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
      exact (hps_spec p hp).1
  have hperm := (List.perm_ext_iff_of_nodup (nodup_mrscArrivalIndices r s c lam u)
    (hpair.imp ne_of_lt)).mpr hmem_idx
  have hidx_eq : mrscArrivalIndices r s c lam u = ps.map Prod.fst :=
    eq_of_perm_of_pairwise_lt_ex hperm (pairwise_lt_mrscArrivalIndices r s c lam u) hpair
  rw [mrscArrivalWord_def, hidx_eq, List.map_map]
  exact List.map_congr_left fun p hp ↦ (hps_spec p hp).2

private theorem cutoffTreeDist_eq_of_table {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    (wordF : ℤ × ℕ → List SEDir) (distF : ℤ × ℕ → ℕ)
    (hword : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      mrscArrivalWord r s c lam ((v : ℤ), (j : ZMod c)) = wordF ((v : ℤ), j))
    (hroot : distF ((k : ℤ), 0) = 0)
    (hstep : ∀ v ∈ List.range (k + 1), ∀ j ∈ List.range c,
      ¬ (v = k ∧ j = 0) →
        ((wordF ((v : ℤ), j)).head? = some .east →
          distF ((v : ℤ), j) = distF ((v : ℤ) - s, (((j : ℤ) - 1) % c).toNat) + 1) ∧
        ((wordF ((v : ℤ), j)).head? = some .south →
          distF ((v : ℤ), j) = distF ((v : ℤ) + r, (((j : ℤ) - 1) % c).toNat) + 1))
    (u : CutoffVert r s c lam k) :
    cutoffTreeDist hr hs hk hc_dvd hle u = distF (u.1.1, u.1.2.val) := by
  have _ : NeZero c := ⟨hc.ne'⟩
  have hword_u : ∀ w : CutoffVert r s c lam k,
      mrscArrivalWord r s c lam w.1 = wordF (w.1.1, w.1.2.val) := fun w ↦ by
    have hw0 := w.2.1.fst_nonneg
    have hwk := w.2.2
    have h := hword w.1.1.toNat (List.mem_range.mpr (by omega)) w.1.2.val
      (List.mem_range.mpr w.1.2.val_lt)
    rwa [Int.toNat_of_nonneg hw0, ZMod.natCast_zmod_val] at h
  have hstep' : ∀ e ∈ cutoffTreeEdges hr hs hk hc_dvd hle,
      distF (((cutoffGraph r s c lam k).tgt e).1.1, ((cutoffGraph r s c lam k).tgt e).1.2.val) =
        distF (((cutoffGraph r s c lam k).src e).1.1, ((cutoffGraph r s c lam k).src e).1.2.val) +
          1 := by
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
    rw [Int.toNat_of_nonneg hv0] at hst
    have hsub_val : ∀ z : ZMod c, (z - 1).val = (((z.val : ℤ) - 1) % c).toNat := fun z ↦ by
      have h := (emod_eq_zmod_val_iff hc ((z.val : ℤ) - 1) (z - 1)).mpr (by simp)
      exact (congrArg Int.toNat h).symm
    rcases SEDir.eq_south_or_eq_east e.1.dir with hS | hE
    · rw [hS] at hhd
      have hsrc := mrscAmbientGraph_src_of_dir_south (r := r) (s := s) (c := c) hS
      rw [← cutoffGraph_tgt_coe, ← cutoffGraph_src_coe] at hsrc
      rw [hsrc]; dsimp only; rw [hsub_val v.1.2]; exact hst.2 hhd
    · rw [hE] at hhd
      have hsrc := mrscAmbientGraph_src_of_dir_east (r := r) (s := s) (c := c) hE
      rw [← cutoffGraph_tgt_coe, ← cutoffGraph_src_coe] at hsrc
      rw [hsrc]; dsimp only; rw [hsub_val v.1.2]; exact hst.1 hhd
  have hroot' : distF ((cutoffRoot hr hs hk hc_dvd hle).1.1,
      (cutoffRoot hr hs hk hc_dvd hle).1.2.val) = 0 := by
    rw [cutoffRoot_coe]; dsimp only; rwa [ZMod.val_zero]
  rw [cutoffTreeDist_def]
  exact directedTreeDist_eq_of_step (d := fun w ↦ distF (w.1.1, w.1.2.val))
    (isOutArborescence_cutoffTreeEdges hr hs hk hc_dvd hle) hstep' hroot' u

/-! ### 2. Counterexample to literal Definition 5.6 (`L1921`) -/

private def exLitRow (y : ℕ) : ℕ := ([1, 1] : List ℕ).getD y 0
private def exLitCol (x : ℕ) : ℕ := ([1, 1] : List ℕ).countP (fun r ↦ decide (x < r))

private def exLitWord : ℤ × ℕ → List SEDir
  | (1, 1) => [.south]
  | (2, 0) => [.south]
  | (2, 1) => [.south]
  | (2, 2) => [.east]
  | (3, 0) => [.south, .east]
  | (3, 2) => [.east]
  | (4, 1) => [.east]
  | (4, 2) => [.south]
  | (5, 1) => [.south]
  | (5, 2) => [.east]
  | (6, 0) => [.south, .east]
  | _ => []

private def exLitDist : ℤ × ℕ → ℕ
  | (6, 0) => 0
  | (5, 1) => 1
  | (4, 2) => 2
  | (3, 0) => 3
  | (2, 1) => 4
  | (4, 1) => 4
  | (3, 2) => 5
  | (5, 2) => 5
  | (2, 0) => 6
  | (1, 1) => 7
  | (2, 2) => 8
  | _ => 0

/-- Counterexample to the literal vertex-only wording of Definition 5.6 (`L1921`): in
$M^{\le 6}_{1,1,3}((1,1))$, the vertex `(3, [2])` satisfies `IsSwitchVertLiteral` because both
`(2, [1])` and `(4, [1])` are vertices at tree distance `4`, yet `mrscSin 1 1 3 (1,1) (3, [2]) = 0`,
so `(3, [2])` has no incoming south edge and fails `IsSwitchVert`. -/
theorem switchVertLiteral_counterexample :
    let lam := ofRowLens [1, 1] (by decide)
    ∃ (hle : lam ≤ rskDiagram 1 1 6)
      (hu : IsMrscVert 1 1 3 lam (3, (2 : ZMod 3)) ∧ ((3 : ℤ), (2 : ZMod 3)).1 ≤ (6 : ℤ)),
      IsSwitchVertLiteral (k := 6) (k₁ := 6) Nat.one_pos Nat.one_pos rfl ⟨2, rfl⟩ hle
          ⟨((3 : ℤ), 2), hu⟩ ∧
        ¬ IsSwitchVert (k := 6) (k₁ := 6) Nat.one_pos Nat.one_pos rfl ⟨2, rfl⟩ hle
          ⟨((3 : ℤ), 2), hu⟩ ∧
        mrscSin 1 1 3 lam (3, (2 : ZMod 3)) = 0 := by
  extract_lets lam
  have hrow : ∀ y, lam.rowLen y = exLitRow y := fun y ↦ rowLen_ofRowLens_eq y
  have hcol : ∀ x, lam.colLen x = exLitCol x := fun x ↦ colLen_ofRowLens_eq (by decide) x
  have hle : lam ≤ rskDiagram 1 1 6 := fun ⟨y, x⟩ hmem ↦ by
    rw [mem_rskDiagram_iff Nat.one_pos Nat.one_pos]
    rw [mem_ofRowLens] at hmem
    obtain ⟨hy, hx⟩ := hmem
    rcases y with _ | _ | _ <;> simp at hy hx ⊢ <;> omega
  have hpair_ok : ∀ v ∈ List.range 7, ∀ j ∈ List.range 3,
      ((pairsForNat 1 1 3 exLitRow exLitCol 7 7 (v : ℤ) j).map Prod.fst).Pairwise (· < ·) ∧
        (pairsForNat 1 1 3 exLitRow exLitCol 7 7 (v : ℤ) j).map Prod.snd =
          exLitWord ((v : ℤ), j) := by decide
  have hword : ∀ v ∈ List.range 7, ∀ j ∈ List.range 3,
      mrscArrivalWord 1 1 3 lam ((v : ℤ), (j : ZMod 3)) = exLitWord ((v : ℤ), j) := by
    intro v hv j hj
    have hj_lt : j < 3 := List.mem_range.mp hj
    have hval : ((j : ZMod 3)).val = j := ZMod.val_natCast_of_lt hj_lt
    have hp := hpair_ok v hv j hj
    have hv_lt : v < 7 := List.mem_range.mp hv
    have hm := mrscArrivalWord_eq_of_bound (r := 1) (s := 1) (c := 3) (By := 7) (Bx := 7)
      (Vmax := 6) Nat.one_pos Nat.one_pos (by decide) hrow hcol (by omega) (by omega)
      (u := ((v : ℤ), (j : ZMod 3))) (by dsimp only; exact_mod_cast (by omega : v ≤ 6))
      (by dsimp only; rw [hval]; exact hp.1)
    dsimp only at hm; rw [hm, hval, hp.2]
  have hstep_ok : ∀ v ∈ List.range 7, ∀ j ∈ List.range 3,
      ¬ (v = 6 ∧ j = 0) →
        ((exLitWord ((v : ℤ), j)).head? = some .east →
          exLitDist ((v : ℤ), j) = exLitDist ((v : ℤ) - 1, (((j : ℤ) - 1) % 3).toNat) + 1) ∧
        ((exLitWord ((v : ℤ), j)).head? = some .south →
          exLitDist ((v : ℤ), j) =
            exLitDist ((v : ℤ) + 1, (((j : ℤ) - 1) % 3).toNat) + 1) := by decide
  have hdist : ∀ w : CutoffVert 1 1 3 lam 6,
      cutoffTreeDist (k := 6) (k₁ := 6) Nat.one_pos Nat.one_pos rfl ⟨2, rfl⟩ hle w =
        exLitDist (w.1.1, w.1.2.val) :=
    cutoffTreeDist_eq_of_table (r := 1) (s := 1) (c := 3) (k := 6) (k₁ := 6)
      Nat.one_pos Nat.one_pos (by decide) rfl ⟨2, rfl⟩ hle exLitWord exLitDist hword rfl hstep_ok
  have hm32 : IsMrscVert 1 1 3 lam ((3 : ℤ), (2 : ZMod 3)) :=
    (mrscArrivalWord_ne_nil_iff Nat.one_pos Nat.one_pos).mp <| by
      have h := hword 3 (by decide) 2 (by decide)
      simp only [Nat.cast_ofNat] at h; rw [h]; decide
  have hm21 : IsMrscVert 1 1 3 lam ((2 : ℤ), (1 : ZMod 3)) :=
    (mrscArrivalWord_ne_nil_iff Nat.one_pos Nat.one_pos).mp <| by
      have h := hword 2 (by decide) 1 (by decide)
      simp only [Nat.cast_ofNat, Nat.cast_one] at h; rw [h]; decide
  have hm41 : IsMrscVert 1 1 3 lam ((4 : ℤ), (1 : ZMod 3)) :=
    (mrscArrivalWord_ne_nil_iff Nat.one_pos Nat.one_pos).mp <| by
      have h := hword 4 (by decide) 1 (by decide)
      simp only [Nat.cast_ofNat, Nat.cast_one] at h; rw [h]; decide
  have hSin0 : mrscSin 1 1 3 lam ((3 : ℤ), (2 : ZMod 3)) = 0 := by
    rw [← count_south_mrscArrivalWord Nat.one_pos Nat.one_pos]
    have h := hword 3 (by decide) 2 (by decide)
    simpa [exLitWord] using congrArg (List.count SEDir.south) h
  refine ⟨hle, ⟨hm32, by decide⟩, ?_, ?_, hSin0⟩
  · refine (isSwitchVertLiteral_def (k := 6) (k₁ := 6) Nat.one_pos Nat.one_pos rfl ⟨2, rfl⟩
        hle _).mpr ⟨?_, ?_⟩
    · intro h
      exact absurd (congrArg (fun z : CutoffVert 1 1 3 lam 6 ↦ z.1.1) h)
        (by rw [cutoffRoot_coe]; dsimp only; decide)
    · have hE : IsMrscVert 1 1 3 lam ((3 : ℤ) - ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1) ∧
          ((3 : ℤ) - ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1).1 ≤ (6 : ℤ) :=
        ⟨by
          rw [show (3 : ℤ) - ((1 : ℕ) : ℤ) = (2 : ℤ) by decide,
            show (2 : ZMod 3) - 1 = (1 : ZMod 3) by decide]
          exact hm21, by decide⟩
      have hS : IsMrscVert 1 1 3 lam ((3 : ℤ) + ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1) ∧
          ((3 : ℤ) + ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1).1 ≤ (6 : ℤ) :=
        ⟨by
          rw [show (3 : ℤ) + ((1 : ℕ) : ℤ) = (4 : ℤ) by decide,
            show (2 : ZMod 3) - 1 = (1 : ZMod 3) by decide]
          exact hm41, by decide⟩
      refine ⟨hE, hS, ?_⟩
      have hl := hdist ⟨((3 : ℤ) - ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1), hE⟩
      have hr := hdist ⟨((3 : ℤ) + ((1 : ℕ) : ℤ), (2 : ZMod 3) - 1), hS⟩
      rw [hl, hr]
      dsimp only
      rw [show (3 : ℤ) - ((1 : ℕ) : ℤ) = (2 : ℤ) by decide,
        show (3 : ℤ) + ((1 : ℕ) : ℤ) = (4 : ℤ) by decide,
        show ((2 : ZMod 3) - 1).val = 1 by decide]
      decide
  · intro hsw
    have hpos := ((isSwitchVert_def (k := 6) (k₁ := 6) Nat.one_pos Nat.one_pos rfl ⟨2, rfl⟩
      hle _).mp hsw).2.2.1
    dsimp only at hpos; omega

/-! ### 3. Shared data for Example 5.1 (`fillinaxes`) and Example 5.7 (`Big tree 1`) -/

private abbrev exMuList : List ℕ := [12, 12, 10, 8, 7, 4, 1, 1, 1]
private def exMuRow (y : ℕ) : ℕ := exMuList.getD y 0
private def exMuCol (x : ℕ) : ℕ := exMuList.countP (fun r ↦ decide (x < r))

private def ex57Word : ℤ × ℕ → List SEDir
  | (20, 1) => [.south]
  | (22, 0) => [.east]
  | (23, 0) => [.south]
  | (23, 1) => [.south]
  | (24, 0) => [.south]
  | (24, 1) => [.east]
  | (25, 0) => [.east]
  | (25, 1) => [.south]
  | (26, 0) => [.east, .south]
  | (26, 1) => [.south, .south, .east]
  | (27, 0) => [.east]
  | (27, 1) => [.south, .east, .south]
  | (28, 0) => [.east, .east]
  | (28, 1) => [.east]
  | (29, 0) => [.east, .east]
  | (29, 1) => [.east]
  | (30, 0) => [.south, .east]
  | (30, 1) => [.east]
  | (32, 0) => [.east]
  | (33, 1) => [.south]
  | (34, 1) => [.east]
  | (36, 0) => [.south, .east]
  | _ => []

private def ex57Dist : ℤ × ℕ → ℕ
  | (36, 0) => 0
  | (33, 1) => 1
  | (30, 0) => 2
  | (27, 1) => 3
  | (24, 0) => 4
  | (29, 0) => 4
  | (26, 1) => 5
  | (23, 0) => 6
  | (28, 0) => 6
  | (20, 1) => 7
  | (25, 1) => 7
  | (30, 1) => 7
  | (22, 0) => 8
  | (27, 0) => 8
  | (32, 0) => 8
  | (24, 1) => 9
  | (29, 1) => 9
  | (34, 1) => 9
  | (26, 0) => 10
  | (23, 1) => 11
  | (28, 1) => 11
  | (25, 0) => 12
  | _ => 0

private theorem exMu_word_le_36 (hw : exMuList.SortedGE) (v : ℕ) (hv : v ≤ 36) (j : ℕ)
    (hj : j < 2) :
    mrscArrivalWord 3 2 2 (ofRowLens exMuList hw) ((v : ℤ), (j : ZMod 2)) =
      ex57Word ((v : ℤ), j) := by
  set μ := ofRowLens exMuList hw
  have hrow : ∀ y, μ.rowLen y = exMuRow y := fun y ↦ rowLen_ofRowLens_eq y
  have hcol : ∀ x, μ.colLen x = exMuCol x := fun x ↦ colLen_ofRowLens_eq hw x
  have hpair_ok : ∀ v' ∈ List.range 37, ∀ j' ∈ List.range 2,
      ((pairsForNat 3 2 2 exMuRow exMuCol 13 19 (v' : ℤ) j').map Prod.fst).Pairwise (· < ·) ∧
        (pairsForNat 3 2 2 exMuRow exMuCol 13 19 (v' : ℤ) j').map Prod.snd =
          ex57Word ((v' : ℤ), j') := by decide
  have hval : ((j : ZMod 2)).val = j := ZMod.val_natCast_of_lt hj
  have hp := hpair_ok v (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj)
  have hm := mrscArrivalWord_eq_of_bound (r := 3) (s := 2) (c := 2) (By := 13) (Bx := 19)
    (Vmax := 36) (by decide) (by decide) (by decide) hrow hcol (by omega) (by omega)
    (u := ((v : ℤ), (j : ZMod 2))) (by dsimp only; exact_mod_cast hv)
    (by dsimp only; rw [hval]; exact hp.1)
  dsimp only at hm; rw [hm, hval, hp.2]

private theorem exMu_maxTopRightWeight (hw : exMuList.SortedGE) :
    maxTopRightWeight 3 2 (ofRowLens exMuList hw) = 30 := by
  set μ := ofRowLens exMuList hw
  have h30 : (1, 11) ∈ μ := by rw [mem_ofRowLens]; decide
  have hge : 30 ≤ maxTopRightWeight 3 2 μ :=
    topRight_weight_le_maxTopRightWeight 3 2 μ (1, 11) h30
  have hle : maxTopRightWeight 3 2 μ ≤ 30 := by
    refine (maxTopRightWeight_le_iff (by decide) (by decide)).mpr fun ⟨y, x⟩ hmem ↦ ?_
    rw [mem_rskDiagram_iff (by decide) (by decide)]
    rw [mem_ofRowLens] at hmem
    obtain ⟨hy, hx⟩ := hmem
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp [exMuList] at hy hx ⊢ <;> omega
  omega

/-! ### 4. Example 5.1 (`fillinaxes`, `L1692–1821`) -/

/-- Verification of Example 5.1 (`fillinaxes`, `L1692–1821`) for `r = 3`, `s = 2`, `c = 2` and
`μ = (12, 12, 10, 8, 7, 4, 1, 1, 1)`: confirms `maxTopRightWeight 3 2 μ = 30`, gives the exact
arrival words at all vertices up to weight `30` (correcting table/figure typos at `(26, [0])`,
`(27, [1])`, and `(29, [0])`), confirms `boringArrivalWord` for all `w > 30`, and verifies that
`(30, [0])` violates `boringArrivalWord`. -/
theorem example_five_one_fillinaxes :
    let μ := ofRowLens [12, 12, 10, 8, 7, 4, 1, 1, 1] (by decide)
    maxTopRightWeight 3 2 μ = 30 ∧
      mrscArrivalWord 3 2 2 μ (20, 1) = [.south] ∧
      mrscArrivalWord 3 2 2 μ (22, 0) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (23, 0) = [.south] ∧
      mrscArrivalWord 3 2 2 μ (23, 1) = [.south] ∧
      mrscArrivalWord 3 2 2 μ (24, 0) = [.south] ∧
      mrscArrivalWord 3 2 2 μ (24, 1) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (25, 0) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (25, 1) = [.south] ∧
      mrscArrivalWord 3 2 2 μ (26, 0) = [.east, .south] ∧
      mrscArrivalWord 3 2 2 μ (26, 1) = [.south, .south, .east] ∧
      mrscArrivalWord 3 2 2 μ (27, 0) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (27, 1) = [.south, .east, .south] ∧
      mrscArrivalWord 3 2 2 μ (28, 0) = [.east, .east] ∧
      mrscArrivalWord 3 2 2 μ (28, 1) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (29, 0) = [.east, .east] ∧
      mrscArrivalWord 3 2 2 μ (29, 1) = [.east] ∧
      mrscArrivalWord 3 2 2 μ (30, 0) = [.south, .east] ∧
      mrscArrivalWord 3 2 2 μ (30, 1) = [.east] ∧
      (∀ v : ℕ, v < 20 → ∀ i : ZMod 2, mrscArrivalWord 3 2 2 μ ((v : ℤ), i) = []) ∧
      mrscArrivalWord 3 2 2 μ (20, 0) = [] ∧
      mrscArrivalWord 3 2 2 μ (21, 0) = [] ∧
      mrscArrivalWord 3 2 2 μ (21, 1) = [] ∧
      mrscArrivalWord 3 2 2 μ (22, 1) = [] ∧
      (∀ w : ℤ, 30 < w → ∀ i : ZMod 2,
        mrscArrivalWord 3 2 2 μ (w, i) = boringArrivalWord 3 2 2 w i) ∧
      mrscArrivalWord 3 2 2 μ (30, 0) ≠ boringArrivalWord 3 2 2 30 0 := by
  extract_lets μ
  have hwt : maxTopRightWeight 3 2 μ = 30 := exMu_maxTopRightWeight _
  have hle30 : μ ≤ rskDiagram 3 2 30 :=
    (maxTopRightWeight_le_iff (by decide) (by decide)).mp hwt.le
  have hword : ∀ (v : ℕ), v ≤ 36 → ∀ (j : ℕ), j < 2 →
      mrscArrivalWord 3 2 2 μ ((v : ℤ), (j : ZMod 2)) = ex57Word ((v : ℤ), j) :=
    exMu_word_le_36 _
  have hpt : ∀ (v : ℕ) (j : ℕ), v ≤ 36 → j < 2 →
      ∀ (p : ℤ × ZMod 2), p = ((v : ℤ), (j : ZMod 2)) →
      ∀ (w : List SEDir), ex57Word ((v : ℤ), j) = w →
      mrscArrivalWord 3 2 2 μ p = w :=
    fun v j hv hj _ hp _ hw ↦ hp ▸ (hword v hv j hj).trans hw
  refine ⟨hwt,
    hpt 20 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 22 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 23 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 23 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 24 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 24 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 25 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 25 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 26 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 26 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 27 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 27 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 28 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 28 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 29 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 29 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 30 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 30 1 (by omega) (by decide) _ (by decide) _ (by decide),
    fun v hv i ↦ ?_,
    hpt 20 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 21 0 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 21 1 (by omega) (by decide) _ (by decide) _ (by decide),
    hpt 22 1 (by omega) (by decide) _ (by decide) _ (by decide),
    fun w hw i ↦ mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram
      (by decide) (by decide) hle30 hw i, ?_⟩
  · rw [← ZMod.natCast_zmod_val i, hword v (by omega) i.val i.val_lt]
    have h0 : ∀ v' ∈ List.range 20, ex57Word ((v' : ℤ), 0) = [] := by decide
    have h1 : ∀ v' ∈ List.range 20, ex57Word ((v' : ℤ), 1) = [] := by decide
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.val_lt with hlt | heq
    · rw [Nat.lt_one_iff.mp hlt]; exact h0 v (List.mem_range.mpr hv)
    · rw [heq]; exact h1 v (List.mem_range.mpr hv)
  · have h30 : mrscArrivalWord 3 2 2 μ (30, 0) = [.south, .east] :=
      hpt 30 0 (by omega) (by decide) _ (by decide) _ (by decide)
    rw [h30, boringArrivalWord_def]
    decide

/-! ### 5. Example 5.7 (`Big tree 1`, `L1928–2045`) -/

/-- Verification of Example 5.7 (`Big tree 1`, `L1928–2045`) for `r = 3`, `s = 2`, `c = 2`,
`μ = (12, 12, 10, 8, 7, 4, 1, 1, 1)`, and cutoff `k = 36` (`k₁ = 6`, `n = -12`, `L = 10`):
verifies that the exact switch vertices are `(26, [0])` and `(26, [1])`, verifies the exact
`IsCutoffEastern` / `IsCutoffSouthern` partition of all 22 vertices of `M^{\le 36}(\mu)`, and proves
that the cylindrical winding number from `(36, [0])` along the first-arrival tree equals `1` at
`(26, [0])`, `(23, [1])`, `(28, [1])`, and `(25, [0])` and `0` on the remaining 18 vertices. -/
theorem example_five_seven_big_tree :
    let μ := ofRowLens [12, 12, 10, 8, 7, 4, 1, 1, 1] (by decide)
    ∃ hle : μ ≤ rskDiagram 3 2 36,
      (∀ u : CutoffVert 3 2 2 μ 36,
        (IsSwitchVert (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
          u.1 = (26, 0) ∨ u.1 = (26, 1)) ∧
        (IsCutoffEastern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
          u.1 ∈ ([(22, 0), (24, 1), (25, 0), (27, 0), (28, 0), (28, 1),
            (29, 0), (29, 1), (30, 1), (32, 0), (34, 1)] : List (ℤ × ZMod 2))) ∧
        (IsCutoffSouthern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
          u.1 ∈ ([(20, 1), (23, 0), (23, 1), (24, 0), (25, 1), (27, 1),
            (30, 0), (33, 1), (36, 0)] : List (ℤ × ZMod 2)))) ∧
      (∀ u : CutoffVert 3 2 2 μ 36, ∃ w :
          (cutoffGraph 3 2 2 μ 36).toDirectedMultigraph.DirectedWalk
            (cutoffTreeEdges (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle)
            (cutoffRoot (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle) u,
          cylWindingNumber 3 2 2 (-12) (mrscWalkOfCutoffWalk w) =
            if u.1 = (26, 0) ∨ u.1 = (23, 1) ∨ u.1 = (28, 1) ∨ u.1 = (25, 0) then 1 else 0) ∧
      (∀ (u : CutoffVert 3 2 2 μ 36)
          (w : (cutoffGraph 3 2 2 μ 36).toDirectedMultigraph.DirectedWalk
            (cutoffTreeEdges (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle)
            (cutoffRoot (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle) u),
          cylWindingNumber 3 2 2 (-12) (mrscWalkOfCutoffWalk w) =
            if u.1 = (26, 0) ∨ u.1 = (23, 1) ∨ u.1 = (28, 1) ∨ u.1 = (25, 0) then 1 else 0) := by
  extract_lets μ
  have hle : μ ≤ rskDiagram 3 2 36 :=
    ((maxTopRightWeight_le_iff (by decide) (by decide)).mp
      (by rw [exMu_maxTopRightWeight _]; decide))
  have hword' : ∀ (v : ℕ), v ≤ 36 → ∀ (j : ℕ), j < 2 →
      mrscArrivalWord 3 2 2 μ ((v : ℤ), (j : ZMod 2)) = ex57Word ((v : ℤ), j) :=
    exMu_word_le_36 _
  have hword : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2,
      mrscArrivalWord 3 2 2 μ ((v : ℤ), (j : ZMod 2)) = ex57Word ((v : ℤ), j) :=
    fun v hv j hj ↦
      hword' v (Nat.lt_succ_iff.mp (List.mem_range.mp hv)) j (List.mem_range.mp hj)
  have hstep_ok : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2,
      ¬ (v = 36 ∧ j = 0) →
        ((ex57Word ((v : ℤ), j)).head? = some .east →
          ex57Dist ((v : ℤ), j) = ex57Dist ((v : ℤ) - 2, (((j : ℤ) - 1) % 2).toNat) + 1) ∧
        ((ex57Word ((v : ℤ), j)).head? = some .south →
          ex57Dist ((v : ℤ), j) =
            ex57Dist ((v : ℤ) + 3, (((j : ℤ) - 1) % 2).toNat) + 1) := by decide
  have hdist : ∀ u : CutoffVert 3 2 2 μ 36,
      cutoffTreeDist (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u =
        ex57Dist (u.1.1, u.1.2.val) :=
    cutoffTreeDist_eq_of_table (k := 36) (k₁ := 6) (by decide) (by decide) (by decide)
      rfl ⟨3, rfl⟩ hle ex57Word ex57Dist hword rfl hstep_ok
  have hsw_check : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2, ex57Word ((v : ℤ), j) ≠ [] →
      ((¬ (v = 36 ∧ j = 0) ∧
          0 < (ex57Word ((v : ℤ), j)).count .east ∧
          0 < (ex57Word ((v : ℤ), j)).count .south ∧
          (∀ (hE : 0 ≤ (v : ℤ) - 2 ∧ (v : ℤ) - 2 ≤ 36 ∧
              ex57Word ((v : ℤ) - 2, (((j : ℤ) - 1) % 2).toNat) ≠ [])
            (hS : 0 ≤ (v : ℤ) + 3 ∧ (v : ℤ) + 3 ≤ 36 ∧
              ex57Word ((v : ℤ) + 3, (((j : ℤ) - 1) % 2).toNat) ≠ []),
            ex57Dist ((v : ℤ) - 2, (((j : ℤ) - 1) % 2).toNat) =
              ex57Dist ((v : ℤ) + 3, (((j : ℤ) - 1) % 2).toNat))) ↔
        ((v = 26 ∧ j = 0) ∨ (v = 26 ∧ j = 1))) := by decide
  have hE_check : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2, ex57Word ((v : ℤ), j) ≠ [] →
      ((¬ ((v = 26 ∧ j = 0) ∨ (v = 26 ∧ j = 1)) ∧
          (ex57Word ((v : ℤ), j)).head? = some .east) ↔
        (v, j) ∈ [(22, 0), (24, 1), (25, 0), (27, 0), (28, 0), (28, 1),
          (29, 0), (29, 1), (30, 1), (32, 0), (34, 1)]) := by decide
  have hS_check : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2, ex57Word ((v : ℤ), j) ≠ [] →
      ((¬ ((v = 26 ∧ j = 0) ∨ (v = 26 ∧ j = 1)) ∧
          (ex57Word ((v : ℤ), j)).head? = some .south) ↔
        (v, j) ∈ [(20, 1), (23, 0), (23, 1), (24, 0), (25, 1), (27, 1),
          (30, 0), (33, 1), (36, 0)]) := by decide
  have hwind_check : ∀ v ∈ List.range 37, ∀ j ∈ List.range 2, ex57Word ((v : ℤ), j) ≠ [] →
      ex57Dist ((v : ℤ), j) / 10 =
        if (v = 26 ∧ j = 0) ∨ (v = 23 ∧ j = 1) ∨ (v = 28 ∧ j = 1) ∨ (v = 25 ∧ j = 0)
        then 1 else 0 := by decide
  have hcoord : ∀ u : CutoffVert 3 2 2 μ 36,
      let v := u.1.1.toNat
      let j := u.1.2.val
      (v : ℤ) = u.1.1 ∧ v ∈ List.range 37 ∧ j ∈ List.range 2 ∧
        mrscArrivalWord 3 2 2 μ u.1 = ex57Word ((v : ℤ), j) ∧
        ex57Word ((v : ℤ), j) ≠ [] ∧
        (∀ a b : ℕ, b < 2 → (u.1 = ((a : ℤ), (b : ZMod 2)) ↔ v = a ∧ j = b)) := by
    intro u
    have hu0 := u.2.1.fst_nonneg
    have huk := u.2.2
    let v := u.1.1.toNat
    have hv_eq : (v : ℤ) = u.1.1 := Int.toNat_of_nonneg hu0
    have hv_mem : v ∈ List.range 37 := List.mem_range.mpr (by omega)
    let j := u.1.2.val
    have hj_mem : j ∈ List.range 2 := List.mem_range.mpr u.1.2.val_lt
    have hu_word : mrscArrivalWord 3 2 2 μ u.1 = ex57Word ((v : ℤ), j) := by
      have h := hword v hv_mem j hj_mem
      conv_lhs at h => rw [hv_eq, ZMod.natCast_zmod_val, Prod.mk.eta]
      exact h
    have hne_nil : ex57Word ((v : ℤ), j) ≠ [] := by
      rw [← hu_word]; exact (mrscArrivalWord_ne_nil_iff (by decide) (by decide)).mpr u.2.1
    refine ⟨hv_eq, hv_mem, hj_mem, hu_word, hne_nil, fun a b hb ↦ ?_⟩
    rw [Prod.ext_iff, ← hv_eq, Nat.cast_inj]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [← ZMod.natCast_zmod_val u.1.2, h]⟩
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hb] at hval
  have hpart : ∀ u : CutoffVert 3 2 2 μ 36,
      (IsSwitchVert (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 = (26, 0) ∨ u.1 = (26, 1)) ∧
      (IsCutoffEastern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 ∈ ([(22, 0), (24, 1), (25, 0), (27, 0), (28, 0), (28, 1),
          (29, 0), (29, 1), (30, 1), (32, 0), (34, 1)] : List (ℤ × ZMod 2))) ∧
      (IsCutoffSouthern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 ∈ ([(20, 1), (23, 0), (23, 1), (24, 0), (25, 1), (27, 1),
          (30, 0), (33, 1), (36, 0)] : List (ℤ × ZMod 2))) := by
    intro u
    obtain ⟨hv_eq, hv_mem, hj_mem, hu_word, hne_nil, hpair_eq⟩ := hcoord u
    set v := u.1.1.toNat
    set j := u.1.2.val
    have hpair_mem : ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, p.2 < 2) →
        ((v, j) ∈ L ↔ u.1 ∈ L.map fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ZMod 2))) := fun L hL ↦ by
      rw [List.mem_map]
      refine ⟨fun hvj ↦ ⟨(v, j), hvj, Prod.ext hv_eq (ZMod.natCast_zmod_val u.1.2)⟩,
        fun ⟨⟨a, b⟩, hab, heq⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := (hpair_eq a b (hL _ hab)).mp heq.symm
      exact hab
    have hsw : IsSwitchVert (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 = (26, 0) ∨ u.1 = (26, 1) := by
      have hsw_v := hsw_check v hv_mem j hj_mem hne_nil
      have hroot_iff :
          u ≠ cutoffRoot (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle ↔
            ¬ (v = 36 ∧ j = 0) := by
        rw [not_iff_not, Subtype.ext_iff, cutoffRoot_coe]
        simpa only [Nat.cast_ofNat, Nat.cast_zero] using hpair_eq 36 0 (by decide)
      have hE_cnt : mrscEin 3 2 2 μ u.1 = (ex57Word ((v : ℤ), j)).count .east := by
        rw [← count_east_mrscArrivalWord (by decide) (by decide), hu_word]
      have hS_cnt : mrscSin 3 2 2 μ u.1 = (ex57Word ((v : ℤ), j)).count .south := by
        rw [← count_south_mrscArrivalWord (by decide) (by decide), hu_word]
      have hsub1 : (u.1.2 - 1).val = (((j : ℤ) - 1) % 2).toNat := by
        have h := (emod_eq_zmod_val_iff (by decide : 0 < 2) ((j : ℤ) - 1) (u.1.2 - 1)).mpr
          (by simp [j])
        exact (congrArg Int.toNat h).symm
      have hcast_sub : ((((j : ℤ) - 1) % 2).toNat : ZMod 2) = u.1.2 - 1 := by
        rw [← hsub1, ZMod.natCast_zmod_val]
      have hlt_sub : (((j : ℤ) - 1) % 2).toNat < 2 := by
        have := Int.emod_lt_of_pos ((j : ℤ) - 1) (by decide : (0 : ℤ) < 2); omega
      have hE_ok : (IsMrscVert 3 2 2 μ (u.1.1 - ((2 : ℕ) : ℤ), u.1.2 - 1) ∧
            (u.1.1 - ((2 : ℕ) : ℤ), u.1.2 - 1).1 ≤ (36 : ℤ)) ↔
          (0 ≤ (v : ℤ) - 2 ∧ (v : ℤ) - 2 ≤ 36 ∧
            ex57Word ((v : ℤ) - 2, (((j : ℤ) - 1) % 2).toNat) ≠ []) := by
        constructor
        · rintro ⟨hm, hle'⟩
          have hm0 := hm.fst_nonneg
          dsimp only at hm0 hle'
          have hv2 : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := by omega
          have hw2 := hword' (v - 2) (by omega) _ hlt_sub
          rw [hv2, hcast_sub] at hw2
          have hne2 := (mrscArrivalWord_ne_nil_iff (by decide) (by decide)).mpr hm
          refine ⟨by omega, by omega, ?_⟩
          rw [← hw2, hv_eq]; simpa using hne2
        · rintro ⟨_, hle', hne2⟩
          have hv2 : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := by omega
          have hw2 := hword' (v - 2) (by omega) _ hlt_sub
          rw [hv2, hcast_sub] at hw2
          refine ⟨(mrscArrivalWord_ne_nil_iff (by decide) (by decide)).mp ?_,
            by dsimp only; omega⟩
          rw [← hv_eq]; simpa [hw2] using hne2
      have hS_ok : (IsMrscVert 3 2 2 μ (u.1.1 + ((3 : ℕ) : ℤ), u.1.2 - 1) ∧
            (u.1.1 + ((3 : ℕ) : ℤ), u.1.2 - 1).1 ≤ (36 : ℤ)) ↔
          (0 ≤ (v : ℤ) + 3 ∧ (v : ℤ) + 3 ≤ 36 ∧
            ex57Word ((v : ℤ) + 3, (((j : ℤ) - 1) % 2).toNat) ≠ []) := by
        constructor
        · rintro ⟨hm, hle'⟩
          have hv3 : ((v + 3 : ℕ) : ℤ) = (v : ℤ) + 3 := by omega
          have hw3 := hword' (v + 3) (by omega) _ hlt_sub
          rw [hv3, hcast_sub] at hw3
          have hne3 := (mrscArrivalWord_ne_nil_iff (by decide) (by decide)).mpr hm
          dsimp only at hle'
          refine ⟨by omega, by omega, ?_⟩
          rw [← hw3, hv_eq]; simpa using hne3
        · rintro ⟨_, hle', hne3⟩
          have hv3 : ((v + 3 : ℕ) : ℤ) = (v : ℤ) + 3 := by omega
          have hw3 := hword' (v + 3) (by omega) _ hlt_sub
          rw [hv3, hcast_sub] at hw3
          refine ⟨(mrscArrivalWord_ne_nil_iff (by decide) (by decide)).mp ?_,
            by dsimp only; omega⟩
          rw [← hv_eq]; simpa [hw3] using hne3
      rw [isSwitchVert_def]
      have hiff_pair : ((v = 26 ∧ j = 0) ∨ (v = 26 ∧ j = 1)) ↔
          u.1 = (26, 0) ∨ u.1 = (26, 1) := by
        simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
          or_congr (hpair_eq 26 0 (by decide)).symm (hpair_eq 26 1 (by decide)).symm
      refine Iff.trans ?_ (hsw_v.trans hiff_pair)
      rw [hroot_iff, hE_cnt, hS_cnt]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      refine ⟨fun hall hE' hS' ↦ ?_, fun hall hE' hS' ↦ ?_⟩
      · have hdist_eq := hall (hE_ok.mpr hE') (hS_ok.mpr hS')
        rw [hdist, hdist] at hdist_eq
        simpa [hv_eq, hsub1] using hdist_eq
      · have hdist_eq := hall (hE_ok.mp hE') (hS_ok.mp hS')
        rw [hdist, hdist]
        simpa [hv_eq, hsub1] using hdist_eq
    have hsw' : ¬ IsSwitchVert (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        ¬ ((v = 26 ∧ j = 0) ∨ (v = 26 ∧ j = 1)) := by
      rw [hsw]
      simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using
        not_congr (or_congr (hpair_eq 26 0 (by decide)) (hpair_eq 26 1 (by decide)))
    have hE : IsCutoffEastern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 ∈ ([(22, 0), (24, 1), (25, 0), (27, 0), (28, 0), (28, 1),
          (29, 0), (29, 1), (30, 1), (32, 0), (34, 1)] : List (ℤ × ZMod 2)) := by
      rw [isCutoffEastern_def, hsw', hu_word]
      have hiff := hpair_mem [(22, 0), (24, 1), (25, 0), (27, 0), (28, 0), (28, 1),
        (29, 0), (29, 1), (30, 1), (32, 0), (34, 1)] (by decide)
      simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hiff
      exact (hE_check v hv_mem j hj_mem hne_nil).trans hiff
    have hS : IsCutoffSouthern (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle u ↔
        u.1 ∈ ([(20, 1), (23, 0), (23, 1), (24, 0), (25, 1), (27, 1),
          (30, 0), (33, 1), (36, 0)] : List (ℤ × ZMod 2)) := by
      rw [isCutoffSouthern_def, hsw', hu_word]
      have hiff := hpair_mem [(20, 1), (23, 0), (23, 1), (24, 0), (25, 1), (27, 1),
        (30, 0), (33, 1), (36, 0)] (by decide)
      simp only [List.map_cons, List.map_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hiff
      exact (hS_check v hv_mem j hj_mem hne_nil).trans hiff
    exact ⟨hsw, hE, hS⟩
  have hwind_all : ∀ (u : CutoffVert 3 2 2 μ 36)
      (w : (cutoffGraph 3 2 2 μ 36).toDirectedMultigraph.DirectedWalk
        (cutoffTreeEdges (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle)
        (cutoffRoot (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle) u),
      cylWindingNumber 3 2 2 (-12) (mrscWalkOfCutoffWalk w) =
        if u.1 = (26, 0) ∨ u.1 = (23, 1) ∨ u.1 = (28, 1) ∨ u.1 = (25, 0) then 1 else 0 := by
    intro u w
    have hp₀ : mrscIntVertexMap 3 2 2 (0, 12) =
        (cutoffRoot (k := 36) (k₁ := 6) (by decide) (by decide) rfl ⟨3, rfl⟩ hle).1 := by
      rw [cutoffRoot_coe, mrscIntVertexMap_apply]; decide
    have hdiv := cylWindingNumber_eq_div (by decide : 0 < 3) (by decide : 0 < 2)
      (by decide : 0 < 2) (by decide : Nat.Coprime 3 2) hp₀ (n := -12) (by decide)
      (by decide) (mrscWalkOfCutoffWalk w)
    rw [hdiv, show ((0 : ℤ) - 12 - (-12)).toNat = 0 by decide, zero_add,
      length_mrscWalkOfCutoffWalk,
      ← directedTreeDist_eq_length
        (isOutArborescence_cutoffTreeEdges (k := 36) (k₁ := 6) _ _ _ _ _) w,
      ← cutoffTreeDist_def, hdist, show Nat.lcm 2 (3 + 2) = 10 by decide]
    obtain ⟨hv_eq, hv_mem, hj_mem, _, hne_nil, hpair_eq⟩ := hcoord u
    set v := u.1.1.toNat
    set j := u.1.2.val
    rw [← hv_eq, hwind_check v hv_mem j hj_mem hne_nil]
    have h26 : (v = 26 ∧ j = 0) ↔ u.1 = (26, 0) := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero] using (hpair_eq 26 0 (by decide)).symm
    have h23 : (v = 23 ∧ j = 1) ↔ u.1 = (23, 1) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using (hpair_eq 23 1 (by decide)).symm
    have h28 : (v = 28 ∧ j = 1) ↔ u.1 = (28, 1) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using (hpair_eq 28 1 (by decide)).symm
    have h25 : (v = 25 ∧ j = 0) ↔ u.1 = (25, 0) := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero] using (hpair_eq 25 0 (by decide)).symm
    congr 1; exact propext (by rw [h26, h23, h28, h25])
  refine ⟨hle, hpart, fun u ↦ ?_, hwind_all⟩
  obtain ⟨w⟩ := ((cutoffGraph 3 2 2 μ 36).toDirectedMultigraph.reachesIn_iff_nonempty_directedWalk
    _ _ u).mp ((isOutArborescence_cutoffTreeEdges (k := 36) (k₁ := 6) _ _ _ _ _).2.2 u)
  exact ⟨w, hwind_all u w⟩

end Papers.arxiv_2208_09310
end
