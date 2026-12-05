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

public import Papers.arxiv_2208_09310.AccumulationSuccessors

import Mathlib.Tactic.Linarith

/-!
# Explicit Arrival Words and the Above-Diagonal Axis Characterization

Formalizes explicit finite-list arrival words `mrscArrivalWord r s c lam u`, their agreement
with `SEDir.invCount` of the tour arrival sequences, and Eq. `rscboringvertex` (§5.1) of Eve
Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`), under standard
Lean axioms.

## Main declarations

- `mrscArrivalIndices`, `mrscArrivalWord`, `listInvCount_mrscArrivalWord_eq_invCount`: ordered
  boundary tour arrival indices and finite arrival word $u_a$ at `(v, i)` in $M_{r,s,c}(\lambda)$.
- `boringArrivalWord`, `mrscArrivalWord_eq_boringArrivalWord_of_gt_bound`,
  `mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram`: explicit axis arrival words
  (`Eq. rscboringvertex`) above any top-right weight bound `v`.
- `maxTopRightWeight`, `maxTopRightWeight_le_iff`,
  `exists_mrscArrivalWord_ne_boringArrivalWord_at_maxTopRightWeight`,
  `le_rskDiagram_iff_forall_mrscArrivalWord_eq_boringArrivalWord`: sharp minimal weight bound
  above which Eq. `rscboringvertex` holds.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §5.1)

- Eq. `rscboringvertex` (1682–1689): `mrscArrivalWord`, `boringArrivalWord`,
  `mrscArrivalWord_eq_boringArrivalWord_of_gt_bound`, `maxTopRightWeight`,
  `le_rskDiagram_iff_forall_mrscArrivalWord_eq_boringArrivalWord`.

-/

public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

private theorem finite_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private theorem filter_map_eq {α β : Type*} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).filter p = (l.filter (fun a ↦ p (f a))).map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.filter_cons, ih]; split_ifs <;> rfl

private theorem eq_of_perm_of_pairwise_lt :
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
    subst hab; exact congrArg (a :: ·)
      (eq_of_perm_of_pairwise_lt (by simpa using List.cons_perm_iff_perm_erase.mp hp) ht₁ ht₂)

/-! ### Explicit arrival words and the axis characterization (Eq. `rscboringvertex`) -/

/-- Ordered list of boundary tour indices `j : ℤ` arriving at `u` in `M_{r,s,c}(lam)`. -/
noncomputable def mrscArrivalIndices (r s c : ℕ) (lam : YoungDiagram)
    (u : ℤ × ZMod c) : List ℤ :=
  ((List.range (2 * u.1 + 1).toNat).map (fun n : ℕ ↦ -u.1 + (n : ℤ))).filter fun j ↦
    @decide ((mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u)
      (Classical.propDecidable _)

theorem mrscArrivalIndices_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscArrivalIndices r s c lam u =
      ((List.range (2 * u.1 + 1).toNat).map (fun n : ℕ ↦ -u.1 + (n : ℤ))).filter fun j ↦
        @decide ((mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u)
          (Classical.propDecidable _) := by rw [mrscArrivalIndices]

private theorem abs_sub_le_of_tgt_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} {j : ℤ}
    (htgt : (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u) :
    -u.1 ≤ j ∧ j ≤ u.1 := by
  have hj := boundaryEdgeIndex_boundaryTour lam j
  rw [mrscTour_apply, mrscAmbientGraph_tgt, mrscVertexMap_apply] at htgt
  have hv := congrArg Prod.fst htgt; dsimp only at hv
  have : ((boundaryTour lam j).tgtPt.1 : ℤ) ≤ (s : ℤ) * (boundaryTour lam j).tgtPt.1 := by
    nlinarith
  have : ((boundaryTour lam j).tgtPt.2 : ℤ) ≤ (r : ℤ) * (boundaryTour lam j).tgtPt.2 := by
    nlinarith
  rw [← hj, boundaryEdgeIndex_def]; omega

theorem pairwise_lt_mrscArrivalIndices (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (mrscArrivalIndices r s c lam u).Pairwise (· < ·) :=
  mrscArrivalIndices_def r s c lam u ▸
    (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ by omega)).filter _

theorem nodup_mrscArrivalIndices (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (mrscArrivalIndices r s c lam u).Nodup :=
  (pairwise_lt_mrscArrivalIndices r s c lam u).imp ne_of_lt

@[simp, grind =]
theorem mem_mrscArrivalIndices_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} {j : ℤ} :
    j ∈ mrscArrivalIndices r s c lam u ↔
      (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u := by
  simp only [mrscArrivalIndices_def, List.mem_filter, List.mem_map, List.mem_range,
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  have := abs_sub_le_of_tgt_eq hr hs h; exact ⟨(j + u.1).toNat, by omega, by omega⟩

/-- The arrival word $u_a$ at vertex `u` along `mrscTour r s c lam`, ordered by increasing `j`. -/
noncomputable def mrscArrivalWord (r s c : ℕ) (lam : YoungDiagram)
    (u : ℤ × ZMod c) : List SEDir :=
  (mrscArrivalIndices r s c lam u).map fun j ↦
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j)

theorem mrscArrivalWord_def (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) :
    mrscArrivalWord r s c lam u = (mrscArrivalIndices r s c lam u).map fun j ↦
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) := by rw [mrscArrivalWord]

private theorem count_dir_mrscArrivalWord {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) (d : SEDir) :
    (mrscArrivalWord r s c lam u).count d = Nat.card {j : ℤ //
      (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = d} := by
  classical
  have _ := finite_arrivalIndexSet_mrscTour hr hs lam u
  have _ : Finite {j : ℤ // (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
      (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = d} := finite_of_imp fun _ h ↦ h.1
  rw [mrscArrivalWord_def, List.count_eq_length_filter, filter_map_eq, List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_mrscArrivalIndices r s c lam u).filter _),
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x ↦ let hx := List.mem_filter.mp (List.mem_toFinset.mp x.2)
        ⟨x.1, (mem_mrscArrivalIndices_iff hr hs).mp hx.1, beq_iff_eq.mp hx.2⟩
      invFun := fun x ↦ ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_mrscArrivalIndices_iff hr hs).mpr x.2.1, beq_iff_eq.mpr x.2.2⟩)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

@[simp, grind =] theorem count_east_mrscArrivalWord {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (mrscArrivalWord r s c lam u).count .east = mrscEin r s c lam u :=
  (count_dir_mrscArrivalWord hr hs lam u .east).trans (mrscEin_def r s c lam u).symm

@[simp, grind =] theorem count_south_mrscArrivalWord {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (mrscArrivalWord r s c lam u).count .south = mrscSin r s c lam u :=
  (count_dir_mrscArrivalWord hr hs lam u .south).trans (mrscSin_def r s c lam u).symm

@[simp, grind =] theorem length_mrscArrivalWord {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    (mrscArrivalWord r s c lam u).length = mrscEin r s c lam u + mrscSin r s c lam u := by
  have hsum : ∀ l : List SEDir, l.length = l.count .east + l.count .south := fun l ↦ by
    induction l with | nil => simp | cons d _ ih => cases d <;> simp [ih] <;> omega
  rw [hsum, count_east_mrscArrivalWord hr hs, count_south_mrscArrivalWord hr hs]

theorem sameMrscGraph_of_mrscArrivalWord_perm {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam μ : YoungDiagram}
    (h : ∀ u, (mrscArrivalWord r s c lam u).Perm (mrscArrivalWord r s c μ u)) :
    SameMrscGraph r s c lam μ :=
  (sameMrscGraph_iff_mrscEin_mrscSin hr hs).mpr fun u ↦
    ⟨by simpa [count_east_mrscArrivalWord hr hs] using (h u).count_eq .east,
     by simpa [count_south_mrscArrivalWord hr hs] using (h u).count_eq .south⟩

theorem mrscArrivalWord_eq_nil_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} :
    mrscArrivalWord r s c lam u = [] ↔ ¬ IsMrscVert r s c lam u := by
  rw [← List.length_eq_zero_iff, length_mrscArrivalWord hr hs, Nat.add_eq_zero_iff,
    isMrscVert_iff_exists_tgt, not_exists]
  refine ⟨fun ⟨hE, hS⟩ e he ↦ ?_, fun hno ↦ ⟨Nat.eq_zero_of_not_pos fun h ↦ ?_,
    Nat.eq_zero_of_not_pos fun h ↦ ?_⟩⟩
  · have ha : ∀ d, (mrscAmbientGraph r s c lam).dir e = d →
        IsMrscArrival r s c lam u d (boundaryEdgeIndex e) := fun _ hd ↦
      ⟨by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact he,
        by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact hd⟩
    rcases SEDir.eq_south_or_eq_east ((mrscAmbientGraph r s c lam).dir e) with hd | hd
    · exact absurd ((mrscSin_pos_iff (c := c) hr hs).mpr ⟨_, ha .south hd⟩) (by omega)
    · exact absurd ((mrscEin_pos_iff (c := c) hr hs).mpr ⟨_, ha .east hd⟩) (by omega)
  · obtain ⟨_, hj⟩ := (mrscEin_pos_iff hr hs).mp h; exact hno _ hj.1
  · obtain ⟨_, hj⟩ := (mrscSin_pos_iff hr hs).mp h; exact hno _ hj.1

theorem mrscArrivalWord_ne_nil_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} :
    mrscArrivalWord r s c lam u ≠ [] ↔ IsMrscVert r s c lam u :=
  (mrscArrivalWord_eq_nil_iff hr hs).not.trans not_not

theorem mrscArrivalWord_head?_isSome_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} :
    (mrscArrivalWord r s c lam u).head?.isSome ↔ IsMrscVert r s c lam u := by
  rw [List.isSome_head?, mrscArrivalWord_ne_nil_iff hr hs]

theorem listInvCount_mrscArrivalWord_eq_invCount {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) (u : ℤ × ZMod c) :
    SEDir.listInvCount (mrscArrivalWord r s c lam u) =
      SEDir.invCount ((mrscAmbientGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u) := by
  classical
  set idx := mrscArrivalIndices r s c lam u
  have hlen : (mrscArrivalWord r s c lam u).length = idx.length := by
    simp [mrscArrivalWord_def, idx]
  have hmono : StrictMono (fun i : Fin idx.length ↦ idx[i.1]) := fun i j hij ↦
    List.pairwise_iff_getElem.mp (pairwise_lt_mrscArrivalIndices r s c lam u) i.1 j.1 i.2 j.2 hij
  let eqv := Equiv.ofBijective (fun i : Fin idx.length ↦
      (⟨idx[i.1], (mem_mrscArrivalIndices_iff hr hs).mp (List.getElem_mem i.2)⟩ :
        (mrscAmbientGraph r s c lam).arrivalIndexSet (mrscTour r s c lam) u))
    ⟨fun _ _ hij ↦ hmono.injective (Subtype.mk.inj hij), fun ⟨j, hj⟩ ↦
      let ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((mem_mrscArrivalIndices_iff hr hs).mpr hj)
      ⟨⟨k, hk⟩, Subtype.ext hget⟩⟩
  let e := (Fin.castOrderIso hlen).trans ⟨eqv, fun {i j} ↦ hmono.le_iff_le⟩
  have hcomp : ((mrscAmbientGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u) ∘ e =
      fun i : Fin (mrscArrivalWord r s c lam u).length ↦ (mrscArrivalWord r s c lam u)[i.1] :=
    funext fun i ↦ by
      change (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam idx[(Fin.cast hlen i).1]) = _
      simp [mrscArrivalWord_def, idx]
  rw [← SEDir.invCount_getElem_fin (mrscArrivalWord r s c lam u), ← hcomp]
  exact SEDir.invCount_comp_orderIso e _

/-- Explicit arrival word given by Eq. `rscboringvertex` at `(w, i)` above the weight bound. -/
def boringArrivalWord (r s c : ℕ) (w : ℤ) (i : ZMod c) : List SEDir :=
  if (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i then
    if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then [.south, .east] else [.south]
  else if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then [.east] else []

theorem boringArrivalWord_def (r s c : ℕ) (w : ℤ) (i : ZMod c) :
    boringArrivalWord r s c w i =
      if (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i then
        if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then [.south, .east] else [.south]
      else if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then [.east] else [] := by
  rw [boringArrivalWord]

@[simp, grind =] theorem count_east_boringArrivalWord (r s c : ℕ) (w : ℤ) (i : ZMod c) :
    (boringArrivalWord r s c w i).count .east =
      if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then 1 else 0 := by
  rw [boringArrivalWord_def]; split_ifs <;> simp

@[simp, grind =] theorem count_south_boringArrivalWord (r s c : ℕ) (w : ℤ) (i : ZMod c) :
    (boringArrivalWord r s c w i).count .south =
      if (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i then 1 else 0 := by
  rw [boringArrivalWord_def]; split_ifs <;> simp

private theorem mrscArrivalWord_eq_of_indices {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} {js : List ℤ} (hpair : js.Pairwise (· < ·))
    (hmem : ∀ j : ℤ, (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ↔ j ∈ js) :
    mrscArrivalWord r s c lam u =
      js.map fun j ↦ (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) := by
  rw [mrscArrivalWord_def]
  have hperm := (List.perm_ext_iff_of_nodup (nodup_mrscArrivalIndices r s c lam u)
    (hpair.imp ne_of_lt)).mpr fun j ↦ (mem_mrscArrivalIndices_iff hr hs).trans (hmem j)
  rw [eq_of_perm_of_pairwise_lt hperm (pairwise_lt_mrscArrivalIndices r s c lam u) hpair]

/-- Eq. `rscboringvertex`: above any top-right weight bound `v` for `lam` (`0 < r`, `0 < s`),
every arrival word `mrscArrivalWord r s c lam (w, i)` (`w > v`) equals `boringArrivalWord`. -/
theorem mrscArrivalWord_eq_boringArrivalWord_of_gt_bound {r s c v : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v)
    {w : ℤ} (hw : (v : ℤ) < w) (i : ZMod c) :
    mrscArrivalWord r s c lam (w, i) = boringArrivalWord r s c w i := by
  classical
  have hS := fun j ↦ mem_south_arrival_iff_of_gt_sub_bound (c := c) hr hs hbdd
    (by omega : (v : ℤ) - r < w) (i := i) (j := j)
  have hE := fun j ↦ mem_east_arrival_iff_of_gt_bound (r := r) (c := c) hs hbdd hw (i := i)
    (j := j)
  have hpos : 0 < w := lt_of_le_of_lt (Nat.cast_nonneg v) hw
  let jsS : List ℤ :=
    if (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i then [-(w / (r : ℤ))] else []
  let jsE : List ℤ :=
    if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then [w / (s : ℤ)] else []
  have hpair : (jsS ++ jsE).Pairwise (· < ·) := by
    dsimp only [jsS, jsE]; split_ifs with h1 h2
    · have := Int.ediv_pos_of_pos_of_dvd hpos (by positivity) h1.1
      have := Int.ediv_pos_of_pos_of_dvd hpos (by positivity) h2.1
      simp; omega
    all_goals simp
  have heq := mrscArrivalWord_eq_of_indices hr hs (lam := lam) (u := (w, i))
    (js := jsS ++ jsE) hpair fun j ↦ by
      have hsp : (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = (w, i) ↔
          IsMrscArrival r s c lam (w, i) .south j ∨ IsMrscArrival r s c lam (w, i) .east j :=
        ⟨fun ht ↦ (SEDir.eq_south_or_eq_east _).imp (⟨ht, ·⟩) (⟨ht, ·⟩),
          fun h ↦ h.elim And.left And.left⟩
      rw [hsp, hS, hE, List.mem_append]; dsimp only [jsS, jsE]; split_ifs <;> simp_all
  rw [heq, boringArrivalWord_def]; dsimp only [jsS, jsE]; split_ifs with h1 h2 h2'
  · have hdS := ((hS (-(w / (r : ℤ)))).mpr ⟨h1.1, h1.2, rfl⟩).2
    have hdE := ((hE (w / (s : ℤ))).mpr ⟨h2.1, h2.2, rfl⟩).2
    rw [mrscAmbientGraph_dir, mrscTour_apply] at hdS hdE
    simp [hdS, hdE]
  · have hdS := ((hS (-(w / (r : ℤ)))).mpr ⟨h1.1, h1.2, rfl⟩).2
    rw [mrscAmbientGraph_dir, mrscTour_apply] at hdS
    simp [hdS]
  · have hdE := ((hE (w / (s : ℤ))).mpr ⟨h2'.1, h2'.2, rfl⟩).2
    rw [mrscAmbientGraph_dir, mrscTour_apply] at hdE
    simp [hdE]
  · rfl

theorem mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram {r s c k : ℕ}
    (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k)
    {w : ℤ} (hw : (k : ℤ) < w) (i : ZMod c) :
    mrscArrivalWord r s c lam (w, i) = boringArrivalWord r s c w i :=
  mrscArrivalWord_eq_boringArrivalWord_of_gt_bound hr hs
    (topRight_weight_le_of_le_rskDiagram hr hs hle) hw i

/-- Minimal bound `v` such that every `(y, x) ∈ lam` satisfies `s * (x + 1) + r * (y + 1) ≤ v`. -/
def maxTopRightWeight (r s : ℕ) (lam : YoungDiagram) : ℕ :=
  if h : lam.cells.Nonempty then
    (lam.cells.image fun b : ℕ × ℕ ↦ s * (b.2 + 1) + r * (b.1 + 1)).max' (h.image _)
  else 0

theorem maxTopRightWeight_def (r s : ℕ) (lam : YoungDiagram) :
    maxTopRightWeight r s lam = if h : lam.cells.Nonempty then
      (lam.cells.image fun b : ℕ × ℕ ↦ s * (b.2 + 1) + r * (b.1 + 1)).max' (h.image _)
    else 0 := by rw [maxTopRightWeight]

theorem topRight_weight_le_maxTopRightWeight (r s : ℕ) (lam : YoungDiagram) :
    ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ maxTopRightWeight r s lam := fun b hb ↦ by
  rw [maxTopRightWeight_def]; split_ifs with h
  · exact Finset.le_max' (lam.cells.image fun p : ℕ × ℕ ↦ s * (p.2 + 1) + r * (p.1 + 1)) _
      (Finset.mem_image_of_mem _ ((mem_cells _).mpr hb))
  · exact absurd ⟨b, (mem_cells _).mpr hb⟩ h

theorem le_rskDiagram_maxTopRightWeight {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (lam : YoungDiagram) : lam ≤ rskDiagram r s (maxTopRightWeight r s lam) := fun _ hb ↦
  (mem_rskDiagram_iff hr hs).mpr (topRight_weight_le_maxTopRightWeight r s lam _ hb)

theorem maxTopRightWeight_le_iff {r s v : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} : maxTopRightWeight r s lam ≤ v ↔ lam ≤ rskDiagram r s v := by
  refine ⟨fun hle b hb ↦ (mem_rskDiagram_iff hr hs).mpr
    ((topRight_weight_le_maxTopRightWeight r s lam b hb).trans hle), fun hle ↦ ?_⟩
  rw [maxTopRightWeight_def]; split_ifs with hne
  · exact Finset.max'_le _ _ _ fun w hw ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact topRight_weight_le_of_le_rskDiagram hr hs hle b ((mem_cells _).mp hb)
  · exact Nat.zero_le v

/-- At `v = maxTopRightWeight r s lam`, Eq. `rscboringvertex` fails at some residue `i`. -/
theorem exists_mrscArrivalWord_ne_boringArrivalWord_at_maxTopRightWeight {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram) :
    ∃ i : ZMod c, mrscArrivalWord r s c lam (maxTopRightWeight r s lam, i) ≠
      boringArrivalWord r s c (maxTopRightWeight r s lam) i := by
  classical
  set v := maxTopRightWeight r s lam
  by_cases hne : lam.cells.Nonempty
  · have hv_mem : v ∈ lam.cells.image fun b : ℕ × ℕ ↦ s * (b.2 + 1) + r * (b.1 + 1) := by
      dsimp only [v]; rw [maxTopRightWeight_def]; split_ifs; exact Finset.max'_mem _ _
    obtain ⟨⟨y₀, x₀⟩, hb₀_mem, hb₀_wt⟩ := Finset.mem_image.mp hv_mem
    have hcol : lam.colLen x₀ = y₀ + 1 := le_antisymm (not_lt.mp fun hlt ↦ by
      have := topRight_weight_le_maxTopRightWeight r s lam (y₀ + 1, x₀)
        (mem_iff_lt_colLen.mpr hlt)
      dsimp only at this hb₀_wt; nlinarith) (mem_iff_lt_colLen.mp ((mem_cells _).mp hb₀_mem))
    let e₀ := BoundaryEdge.east x₀ (y₀ + 1) (isBoundaryEastStep_iff.mpr hcol.symm)
    let i₀ : ZMod c := (((x₀ : ℤ) + 1 - (y₀ + 1 : ℤ) : ℤ) : ZMod c)
    have htgt₀ : (mrscAmbientGraph r s c lam).tgt e₀ = ((v : ℤ), i₀) :=
      Prod.ext (by simp [e₀, ← hb₀_wt]) rfl
    have he₀_in : 1 ≤ mrscEin r s c lam ((v : ℤ), i₀) := (mrscEin_pos_iff hr hs).mpr
      ⟨boundaryEdgeIndex e₀,
        ⟨by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; exact htgt₀,
         by rw [mrscTour_apply, boundaryTour_boundaryEdgeIndex]; rfl⟩⟩
    refine ⟨i₀, fun heq ↦ ?_⟩
    have hcnt := congrArg (List.count SEDir.east) heq
    rw [count_east_mrscArrivalWord hr hs, count_east_boringArrivalWord] at hcnt
    split_ifs at hcnt with hcond
    · obtain ⟨⟨q, hq⟩, hmod⟩ := hcond
      have : 2 ≤ q := by have : s * (x₀ + 1) + r * (y₀ + 1) = v := hb₀_wt; nlinarith
      let x₁ : ℕ := (q - 1).toNat; have hx₁ : (x₁ : ℤ) + 1 = q := by omega
      have hE₁ : IsBoundaryEastStep lam x₁ 0 := isBoundaryEastStep_iff.mpr (Nat.eq_zero_of_not_pos
        fun hc ↦ by
          have := topRight_weight_le_maxTopRightWeight r s lam (0, x₁)
            (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩)
              (mem_iff_lt_colLen.mpr hc))
          have : (s : ℤ) * ((x₁ : ℤ) + 1) + (r : ℤ) * 1 ≤ v := by exact_mod_cast this
          nlinarith [show (s : ℤ) * q = v by linarith]).symm
      let e₁ := BoundaryEdge.east x₁ 0 hE₁
      have hne_e : e₀ ≠ e₁ := fun h ↦ by
        have := congrArg (fun e : BoundaryEdge lam ↦ e.tgtPt.2) h; simp [e₀, e₁] at this
      have hdiv_eq : (v : ℤ) / s = q := by rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
      have htgt₁ : (mrscAmbientGraph r s c lam).tgt e₁ = ((v : ℤ), i₀) :=
        Prod.ext (by simp [e₁, hx₁, ← hq]) (by simpa [e₁, hx₁, hdiv_eq] using hmod)
      have _ := finite_tgt_mrscAmbientGraph hr hs lam ((v : ℤ), i₀)
      have _ : Finite {e : BoundaryEdge lam // (mrscAmbientGraph r s c lam).tgt e = ((v : ℤ), i₀) ∧
          (mrscAmbientGraph r s c lam).dir e = .east} := finite_of_imp fun _ h ↦ h.1
      let _ := Fintype.ofFinite {e : BoundaryEdge lam //
        (mrscAmbientGraph r s c lam).tgt e = ((v : ℤ), i₀) ∧
          (mrscAmbientGraph r s c lam).dir e = .east}
      have hcard_ge : 2 ≤ mrscEin r s c lam ((v : ℤ), i₀) := by
        rw [mrscEin_eq_card_edges, Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card_iff.mpr
          ⟨⟨e₀, htgt₀, rfl⟩, ⟨e₁, htgt₁, rfl⟩, fun h ↦ hne_e (Subtype.mk.inj h)⟩
      omega
    · omega
  · have hv0 : v = 0 := by simp [v, maxTopRightWeight_def, hne]
    refine ⟨0, fun heq ↦ ?_⟩
    have hcnt := congrArg (List.count SEDir.east) heq
    rw [hv0, Nat.cast_zero, count_east_mrscArrivalWord hr hs, count_east_boringArrivalWord,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨dvd_zero _, by simp⟩ h)] at hcnt
    have hE0 : mrscEin r s c lam (0, 0) = 0 := by
      rw [mrscEin_eq_card_edges]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨e, htgt, hdir⟩ ↦ ?_⟩)
      cases e with | south _ _ _ => cases hdir | east x y _ =>
        have : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y = 0 := by
          simpa [mrscAmbientGraph_tgt, mrscVertexMap_apply] using congrArg Prod.fst htgt
        nlinarith
    omega

/-- `lam ≤ rskDiagram r s v` (`0 < r`, `0 < s`) iff `mrscArrivalWord r s c lam (w, i)` agrees
with `boringArrivalWord r s c w i` for all `w > v` and all `i : ZMod c`. -/
theorem le_rskDiagram_iff_forall_mrscArrivalWord_eq_boringArrivalWord {r s c v : ℕ}
    (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram) :
    lam ≤ rskDiagram r s v ↔
      ∀ w : ℤ, (v : ℤ) < w → ∀ i : ZMod c,
        mrscArrivalWord r s c lam (w, i) = boringArrivalWord r s c w i := by
  refine ⟨fun hle w hw i ↦ mrscArrivalWord_eq_boringArrivalWord_of_le_rskDiagram hr hs hle hw i,
    fun hall ↦ ?_⟩
  by_contra hnot
  have hgt : v < maxTopRightWeight r s lam :=
    not_le.mp (mt (maxTopRightWeight_le_iff hr hs).mp hnot)
  obtain ⟨i, hi⟩ := exists_mrscArrivalWord_ne_boringArrivalWord_at_maxTopRightWeight (c := c)
    hr hs lam
  exact hi (hall _ (by exact_mod_cast hgt) i)

end Papers.arxiv_2208_09310
end
