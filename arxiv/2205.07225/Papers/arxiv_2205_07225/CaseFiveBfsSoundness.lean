module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveSoundness

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# BFS Minimality Pruning and Overlap Adjacency Soundness

This module proves soundness of the breadth-first closed-subfamily minimality check
`hasProperClosedStart` and interval-overlap adjacency builders `buildQOverlaps` and `buildInvPi`
in `CaseFiveChecker` (`arXiv:2205.07225v1`, Section 2, Remark 2.5 & Remark 2.9), formalized under
standard Lean axioms:

1. **BFS closure invariants**: `appendNew_spec` and `bfsClose_closed_of_length_lt` prove that
   whenever `bfsClose` terminates within `k` steps with strictly fewer than `k` seen vertices, the
   resulting vertex set is closed under adjacency.
2. **Permutation inverse & overlap tables**: `buildInvPi_spec`, `computeQOverFor_spec`, and
   `buildQOverlaps_spec` relate the checker's flat adjacency tables to strict interval overlap.
3. **Minimality contradiction**: `hasProperClosedStart_false_of_minimal` proves that any proper
   nonempty closed subfamily discovered by `hasProperClosedStart` contradicts
   `IsMinimalOrderedCovering`.

## Main declarations

- `Papers.arxiv_2205_07225.nthList_nil`, `Papers.arxiv_2205_07225.nthList_cons_zero`,
  `Papers.arxiv_2205_07225.nthList_cons_succ`: equation lemmas for `nthList`.
- `Papers.arxiv_2205_07225.buildQOverlaps_spec`: soundness of overlap table construction.
- `Papers.arxiv_2205_07225.hasProperClosedStart_false_of_minimal`: BFS minimality contradiction.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 2, Remark 2.5 & Remark 2.9: closed-subfamily minimality contradiction via strict
    interval-overlap adjacency.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Equation lemmas for overlap and BFS helpers -/

private lemma natBeq_false_iff {x y : ℕ} : Nat.beq x y = false ↔ x ≠ y := by
  constructor
  · exact Nat.ne_of_beq_eq_false
  · intro h; by_contra htrue
    exact h (Nat.eq_of_beq_eq_true (Bool.eq_true_of_not_eq_false htrue))

/-- Equation lemma for `nthList` on `[]`. -/
lemma nthList_nil (n : ℕ) : nthList [] n = [] := rfl

/-- Equation lemma for `nthList` at index `0`. -/
lemma nthList_cons_zero (x : List ℕ) (xs : List (List ℕ)) :
    nthList (x :: xs) 0 = x :=
  rfl

/-- Equation lemma for `nthList` at index `n + 1`. -/
lemma nthList_cons_succ (x : List ℕ) (xs : List (List ℕ)) (n : ℕ) :
    nthList (x :: xs) (n + 1) = nthList xs n :=
  rfl

private lemma findIdxEq_cons (q i x : ℕ) (xs : List ℕ) :
    findIdxEq q i (x :: xs) =
      (match Nat.beq x q with | true => i | false => findIdxEq q (i + 1) xs) :=
  rfl

private lemma buildInvPi_nil (pi : List ℕ) : buildInvPi pi [] = [] := rfl

private lemma buildInvPi_cons (pi : List ℕ) (q : ℕ) (qs : List ℕ) :
    buildInvPi pi (q :: qs) = findIdxEq q 0 pi :: buildInvPi pi qs :=
  rfl

private lemma computeQOverFor_nil_left (aj bj q : ℕ) (ds : List ℕ) :
    computeQOverFor aj bj q [] ds = [] :=
  rfl

private lemma computeQOverFor_nil_right (aj bj q c : ℕ) (cs : List ℕ) :
    computeQOverFor aj bj q (c :: cs) [] = [] :=
  rfl

private lemma computeQOverFor_cons (aj bj q c : ℕ) (cs : List ℕ) (d : ℕ) (ds : List ℕ) :
    computeQOverFor aj bj q (c :: cs) (d :: ds) =
      (let rest := computeQOverFor aj bj (q + 1) cs ds
      match Nat.ble (c + 1) bj && Nat.ble (aj + 1) d with
      | true => q :: rest
      | false => rest) :=
  rfl

private lemma buildQOverlaps_nil_left (cRaws dRaws bs : List ℕ) :
    buildQOverlaps cRaws dRaws [] bs = [] :=
  rfl

private lemma buildQOverlaps_cons (cRaws dRaws : List ℕ) (a : ℕ) (as_ : List ℕ)
    (b : ℕ) (bs : List ℕ) :
    buildQOverlaps cRaws dRaws (a :: as_) (b :: bs) =
      computeQOverFor a b 0 cRaws dRaws :: buildQOverlaps cRaws dRaws as_ bs :=
  rfl

private lemma mapInvPi_nil (invPi : List ℕ) : mapInvPi invPi [] = [] := rfl

private lemma mapInvPi_cons (invPi : List ℕ) (q : ℕ) (qs : List ℕ) :
    mapInvPi invPi (q :: qs) = nthZero invPi q :: mapInvPi invPi qs :=
  rfl

private lemma appendNew_nil (seen : List ℕ) : appendNew seen [] = (seen, []) := rfl

private lemma appendNew_cons (seen : List ℕ) (v : ℕ) (vs : List ℕ) :
    appendNew seen (v :: vs) =
      (match appendNew seen vs with
      | (seen1, added1) =>
        match memNat v seen1 with
        | true => (seen1, added1)
        | false => (v :: seen1, v :: added1)) :=
  rfl

private lemma mapOverlaps_nil (invPi : List ℕ) : mapOverlaps invPi [] = [] := rfl

private lemma mapOverlaps_cons (invPi : List ℕ) (qs : List ℕ) (rest : List (List ℕ)) :
    mapOverlaps invPi (qs :: rest) = mapInvPi invPi qs :: mapOverlaps invPi rest :=
  rfl

private lemma bfsClose_zero (adj : List (List ℕ)) (q seen : List ℕ) :
    bfsClose adj 0 q seen = seen :=
  rfl

private lemma bfsClose_nil (adj : List (List ℕ)) (fuel : ℕ) (seen : List ℕ) :
    bfsClose adj (fuel + 1) [] seen = seen :=
  rfl

private lemma bfsClose_succ (adj : List (List ℕ)) (fuel : ℕ) (u : ℕ) (q seen : List ℕ) :
    bfsClose adj (fuel + 1) (u :: q) seen =
      (match appendNew seen (nthList adj u) with
      | (seen', added) => bfsClose adj fuel (q ++ added) seen') :=
  rfl

private lemma hasProperClosedStart_zero (k : ℕ) (adj : List (List ℕ)) :
    hasProperClosedStart k adj 0 = false :=
  rfl

private lemma hasProperClosedStart_succ (k : ℕ) (adj : List (List ℕ)) (v : ℕ) :
    hasProperClosedStart k adj (v + 1) =
      (match Nat.ble ((bfsClose adj k [v] [v]).length + 1) k with
      | true => true
      | false => hasProperClosedStart k adj v) :=
  rfl

/-! ### 2. BFS closure and overlap-table soundness -/

private lemma appendNew_spec (seen vs : List ℕ) (hseen : seen.Nodup) :
    let res := appendNew seen vs
    res.1.Nodup ∧ (∀ x, x ∈ res.1 ↔ x ∈ seen ∨ x ∈ vs) ∧
      (∀ x, x ∈ res.2 ↔ x ∈ vs ∧ x ∉ seen) ∧ res.2.Nodup ∧
      res.1.length = seen.length + res.2.length := by
  induction vs with
  | nil => rw [appendNew_nil]; simp [hseen]
  | cons v vs ih =>
    rw [appendNew_cons]
    cases hrec : appendNew seen vs with
    | mk seen1 added1 =>
      simp only [hrec] at ih
      rcases ih with ⟨hnd1, hmem1, hadd1, hnd_add1, hlen1⟩
      dsimp only
      cases hmemv : memNat v seen1
      · have hv_not1 : v ∉ seen1 := by
          intro h; rw [← memNat_eq_true_iff, hmemv] at h; cases h
        have hv_not_seen : v ∉ seen := fun h ↦ hv_not1 ((hmem1 v).mpr (Or.inl h))
        have hv_not_vs : v ∉ vs := fun h ↦ hv_not1 ((hmem1 v).mpr (Or.inr h))
        have hv_not_add : v ∉ added1 := fun h ↦ hv_not_vs ((hadd1 v).mp h).1
        refine ⟨List.nodup_cons.mpr ⟨hv_not1, hnd1⟩, fun x ↦ ?_, fun x ↦ ?_,
          List.nodup_cons.mpr ⟨hv_not_add, hnd_add1⟩, ?_⟩
        · rw [List.mem_cons, List.mem_cons, hmem1 x]; tauto
        · rw [List.mem_cons, List.mem_cons, hadd1 x]
          constructor
          · rintro (rfl | ⟨h1, h2⟩); exacts [⟨Or.inl rfl, hv_not_seen⟩, ⟨Or.inr h1, h2⟩]
          · rintro ⟨rfl | h1, h2⟩; exacts [Or.inl rfl, Or.inr ⟨h1, h2⟩]
        · rw [List.length_cons, List.length_cons, hlen1]; omega
      · rw [memNat_eq_true_iff] at hmemv
        refine ⟨hnd1, fun x ↦ ?_, fun x ↦ ?_, hnd_add1, hlen1⟩
        · rw [List.mem_cons, hmem1 x]
          constructor
          · intro h; rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inr h)]
          · rintro (h | hxv | h)
            · exact Or.inl h
            · exact hxv ▸ ((hmem1 v).mp hmemv)
            · exact Or.inr h
        · rw [List.mem_cons, hadd1 x]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
          · rintro ⟨hxv | h1, h2⟩
            · exact ⟨(hxv ▸ (hmem1 v).mp hmemv).resolve_left h2, h2⟩
            · exact ⟨h1, h2⟩

private lemma bfsClose_closed_of_length_lt {k : ℕ} (adj : List (List ℕ))
    (hadj : ∀ u y, u < k → y ∈ nthList adj u → y < k) :
    ∀ (fuel : ℕ) (closed queue seen : List ℕ),
      seen.Nodup → (∀ x ∈ seen, x < k) → (closed ++ queue).Nodup →
      (∀ x, x ∈ seen ↔ x ∈ closed ∨ x ∈ queue) →
      (∀ x ∈ closed, ∀ y ∈ nthList adj x, y ∈ seen) →
      (bfsClose adj fuel queue seen).length < closed.length + fuel →
      let res := bfsClose adj fuel queue seen
      res.Nodup ∧ (∀ x ∈ res, x < k) ∧ (∀ x ∈ closed, x ∈ res) ∧
        (∀ x ∈ queue, x ∈ res) ∧ (∀ x ∈ res, ∀ y ∈ nthList adj x, y ∈ res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro closed queue seen hnd _ hcq hmem _ hlt
    rw [bfsClose_zero] at hlt
    have hperm : seen.Perm (closed ++ queue) :=
      (List.perm_ext_iff_of_nodup hnd hcq).mpr fun x ↦
        (hmem x).trans List.mem_append.symm
    have hlen : seen.length = closed.length + queue.length := by
      rw [hperm.length_eq, List.length_append]
    omega
  | succ fuel ih =>
    intro closed queue seen hnd hlt_k hcq hmem hclosed hlt
    cases queue with
    | nil =>
      rw [bfsClose_nil]
      refine ⟨hnd, hlt_k, fun x hx ↦ (hmem x).mpr (Or.inl hx),
        fun _ h ↦ False.elim (List.not_mem_nil h), fun x hx y hy ↦ ?_⟩
      rcases (hmem x).mp hx with hx_cl | hx_nil
      · exact hclosed x hx_cl y hy
      · exact False.elim (List.not_mem_nil hx_nil)
    | cons u q =>
      rw [bfsClose_succ] at hlt ⊢
      cases hres : appendNew seen (nthList adj u) with
      | mk seen' added =>
        have hspec := appendNew_spec seen (nthList adj u) hnd
        rw [hres] at hspec hlt
        dsimp only at hlt ⊢
        rcases hspec with ⟨hnd', hmem', hadd', hnd_add, _⟩
        have hcq_parts := List.nodup_append.mp hcq
        have hu_mem : u ∈ seen := (hmem u).mpr (Or.inr List.mem_cons_self)
        have hu_k : u < k := hlt_k u hu_mem
        have hnd_u_q := List.nodup_cons.mp hcq_parts.2.1
        have hu_not_cl : u ∉ closed := fun h ↦ hcq_parts.2.2 u h u List.mem_cons_self rfl
        have hclosed'_nd : (u :: closed).Nodup := List.nodup_cons.mpr ⟨hu_not_cl, hcq_parts.1⟩
        have hq_disj_cl : ∀ x ∈ u :: closed, ∀ y ∈ q, x ≠ y := fun x hx1 y hx2 hxy ↦ by
          subst hxy
          rcases List.mem_cons.mp hx1 with rfl | hx1'
          · exact hnd_u_q.1 hx2
          · exact hcq_parts.2.2 _ hx1' _ (List.mem_cons_of_mem u hx2) rfl
        have hadd_disj_seen : ∀ x ∈ added, x ∉ seen := fun x hx ↦ ((hadd' x).mp hx).2
        have hq_add_nd : (q ++ added).Nodup := List.nodup_append.mpr
          ⟨hnd_u_q.2, hnd_add, fun x hxq y hxa hxy ↦ by
            subst hxy
            exact hadd_disj_seen _ hxa ((hmem _).mpr (Or.inr (List.mem_cons_of_mem u hxq)))⟩
        have hcq'_nd : ((u :: closed) ++ (q ++ added)).Nodup := List.nodup_append.mpr
          ⟨hclosed'_nd, hq_add_nd, fun x hx1 y hx2 hxy ↦ by
            subst hxy
            rcases List.mem_append.mp hx2 with hxq | hxa
            · exact hq_disj_cl _ hx1 _ hxq rfl
            · refine hadd_disj_seen _ hxa ((hmem _).mpr ?_)
              rcases List.mem_cons.mp hx1 with rfl | hx1'
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hx1'⟩
        have hlt_k' : ∀ x ∈ seen', x < k := fun x hx ↦ by
          rcases (hmem' x).mp hx with hx_s | hx_n
          · exact hlt_k x hx_s
          · exact hadj u x hu_k hx_n
        have hmem_equiv' : ∀ x, x ∈ seen' ↔ x ∈ u :: closed ∨ x ∈ q ++ added := fun x ↦ by
          rw [hmem' x, List.mem_cons, List.mem_append, hadd' x, hmem x, List.mem_cons]
          by_cases hx_s : x ∈ closed ∨ (x = u ∨ x ∈ q)
          · have hx_seen : x ∈ seen := (hmem x).mpr (hx_s.imp_right List.mem_cons.mpr)
            tauto
          · have hx_nseen : x ∉ seen := fun h ↦ hx_s (((hmem x).mp h).imp_right List.mem_cons.mp)
            tauto
        have hclosed' : ∀ x ∈ u :: closed, ∀ y ∈ nthList adj x, y ∈ seen' := fun x hx y hy ↦ by
          rw [hmem' y]
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr hy
          · exact Or.inl (hclosed x hx' y hy)
        have hlt' : (bfsClose adj fuel (q ++ added) seen').length <
            (u :: closed).length + fuel := by
          rw [List.length_cons]; omega
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih (u :: closed) (q ++ added) seen' hnd' hlt_k' hcq'_nd hmem_equiv' hclosed' hlt'
        refine ⟨r1, r2, fun x hx ↦ r3 x (List.mem_cons_of_mem u hx), fun x hx ↦ ?_, r5⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact r3 x List.mem_cons_self
        · exact r4 x (List.mem_append_left added hx')

private lemma hasProperClosedStart_extract {k n : ℕ} (hn : n ≤ k) (adj : List (List ℕ))
    (hadj : ∀ u y, u < k → y ∈ nthList adj u → y < k)
    (h : hasProperClosedStart k adj n = true) :
    ∃ res : List ℕ, res.Nodup ∧ res ≠ [] ∧ (∀ x ∈ res, x < k) ∧
      (∀ x ∈ res, ∀ y ∈ nthList adj x, y ∈ res) ∧ res.length < k := by
  induction n with
  | zero => rw [hasProperClosedStart_zero] at h; simp at h
  | succ v ih =>
    rw [hasProperClosedStart_succ] at h
    cases hble : Nat.ble ((bfsClose adj k [v] [v]).length + 1) k
    · rw [hble] at h; dsimp only at h
      exact ih (Nat.le_of_succ_le hn) h
    · simp only [Nat.ble_eq] at hble
      obtain ⟨r1, r2, _, r4, r5⟩ := bfsClose_closed_of_length_lt adj hadj k [] [v] [v]
        (List.nodup_singleton v) (fun x hx ↦ by
          rcases List.mem_singleton.mp hx with rfl; omega)
        (List.nodup_singleton v)
        (fun x ↦ by simp) (fun _ hx ↦ False.elim (List.not_mem_nil hx)) (by simpa using hble)
      exact ⟨bfsClose adj k [v] [v], r1,
        List.ne_nil_of_mem (r4 v List.mem_cons_self), r2, r5, by omega⟩

private lemma findIdxEq_spec (q : ℕ) : ∀ (i : ℕ) (pi : List ℕ), q ∈ pi →
    i ≤ findIdxEq q i pi ∧ findIdxEq q i pi < i + pi.length ∧
      nthZero pi (findIdxEq q i pi - i) = q
  | _, [], hq => False.elim (List.not_mem_nil hq)
  | i, x :: xs, hq => by
    rw [findIdxEq_cons]
    cases hbeq : Nat.beq x q
    · dsimp only
      simp only [natBeq_false_iff] at hbeq
      have hq' : q ∈ xs := (List.mem_cons.mp hq).resolve_left (Ne.symm hbeq)
      obtain ⟨h1, h2, h3⟩ := findIdxEq_spec q (i + 1) xs hq'
      have hsub : findIdxEq q (i + 1) xs - i = (findIdxEq q (i + 1) xs - (i + 1)) + 1 := by omega
      rw [hsub, nthZero_cons_succ, List.length_cons]
      exact ⟨by omega, by omega, h3⟩
    · dsimp only
      simp only [Nat.beq_eq] at hbeq
      subst hbeq
      rw [Nat.sub_self, nthZero_cons_zero]
      exact ⟨le_rfl, by simp, rfl⟩

private lemma getElem_eq_nthZero : ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
    xs[i] = nthZero xs i
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: ys, i + 1, hi => getElem_eq_nthZero ys i (Nat.lt_of_succ_lt_succ hi)

private lemma buildInvPi_spec {k : ℕ} {π : Equiv.Perm (Fin k)} {pi ks : List ℕ}
    (hpi_len : pi.length = k) (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    (hks_len : ks.length = k) (hks_val : ∀ q : Fin k, nthZero ks q.1 = q.1) :
    (buildInvPi pi ks).length = k ∧
      ∀ q : Fin k, nthZero (buildInvPi pi ks) q.1 = (π.symm q).1 := by
  have hgen : ∀ (l : List ℕ), (∀ x ∈ l, x < k) →
      (buildInvPi pi l).length = l.length ∧
        ∀ i (hi : i < l.length) (hxi : nthZero l i < k),
          nthZero (buildInvPi pi l) i = (π.symm ⟨nthZero l i, hxi⟩).1 := fun l hl ↦ by
    induction l with
    | nil => rw [buildInvPi_nil]; exact ⟨rfl, fun i hi ↦ by simp at hi⟩
    | cons x xs ih =>
      rw [buildInvPi_cons, List.length_cons]
      obtain ⟨hlen, hnth⟩ := ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
      refine ⟨congrArg (· + 1) hlen, fun i hi hxi ↦ ?_⟩
      cases i with
      | zero =>
        rw [nthZero_cons_zero] at hxi ⊢
        let m₀ : Fin k := π.symm ⟨x, hxi⟩
        have hx_in : x ∈ pi := by
          have hm₀ : nthZero pi m₀.1 = x := by
            rw [hpi_val m₀]; exact congrArg Fin.val (π.apply_symm_apply ⟨x, hxi⟩)
          exact hm₀ ▸ nthZero_mem_of_nonempty (hpi_len ▸ m₀.isLt)
        obtain ⟨_, h2, h3⟩ := findIdxEq_spec x 0 pi hx_in
        rw [Nat.sub_zero] at h3
        rw [Nat.zero_add, hpi_len] at h2
        have hπ_eq : π ⟨findIdxEq x 0 pi, h2⟩ = ⟨x, hxi⟩ := by
          ext; rw [← hpi_val ⟨findIdxEq x 0 pi, h2⟩]; exact h3
        exact congrArg Fin.val ((Equiv.eq_symm_apply π).mpr hπ_eq)
      | succ i =>
        rw [nthZero_cons_succ] at hxi ⊢
        exact hnth i (Nat.lt_of_succ_lt_succ hi) hxi
  obtain ⟨hlen, hnth⟩ := hgen ks (fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < k := hks_len ▸ hi
    rw [getElem_eq_nthZero ks i hi, hks_val ⟨i, hi'⟩]; exact hi')
  refine ⟨hlen.trans hks_len, fun q ↦ ?_⟩
  have hq' := hnth q.1 (hks_len ▸ q.isLt) (by rw [hks_val q]; exact q.isLt)
  simpa only [hks_val q, Fin.eta] using hq'

private lemma nthList_mapOverlaps (invPi : List ℕ) (xss : List (List ℕ)) (j : ℕ) :
    nthList (mapOverlaps invPi xss) j = mapInvPi invPi (nthList xss j) := by
  induction xss generalizing j with
  | nil => rw [mapOverlaps_nil, nthList_nil, mapInvPi_nil]
  | cons xs rest ih =>
    rw [mapOverlaps_cons]
    cases j with
    | zero => rw [nthList_cons_zero, nthList_cons_zero]
    | succ j => rw [nthList_cons_succ, nthList_cons_succ, ih j]

private lemma mem_mapInvPi_iff {invPi qs : List ℕ} {x : ℕ} :
    x ∈ mapInvPi invPi qs ↔ ∃ q ∈ qs, nthZero invPi q = x := by
  induction qs with
  | nil => rw [mapInvPi_nil]; simp
  | cons q qs ih =>
    rw [mapInvPi_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩); exacts [⟨q, List.mem_cons_self, rfl⟩,
        ⟨r, List.mem_cons_of_mem q hr, rfl⟩]
    · rintro ⟨r, hr, rfl⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Or.inl rfl
      · exact Or.inr ⟨r, hr', rfl⟩

private lemma computeQOverFor_spec (aj bj : ℕ) :
    ∀ (s : ℕ) (cs ds : List ℕ),
      (∀ r ∈ computeQOverFor aj bj s cs ds, s ≤ r ∧ r < s + min cs.length ds.length) ∧
      (∀ t, t < min cs.length ds.length →
        nthZero cs t < bj → aj < nthZero ds t →
        s + t ∈ computeQOverFor aj bj s cs ds)
  | s, [], ds => by
    rw [computeQOverFor_nil_left]
    exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun t ht ↦ by simp at ht⟩
  | s, c :: cs, [] => by
    rw [computeQOverFor_nil_right]
    exact ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun t ht ↦ by simp at ht⟩
  | s, c :: cs, d :: ds => by
    rw [computeQOverFor_cons]
    obtain ⟨ih1, ih2⟩ := computeQOverFor_spec aj bj (s + 1) cs ds
    dsimp only
    constructor
    · intro r hr
      cases hmatch : (Nat.ble (c + 1) bj && Nat.ble (aj + 1) d)
      · rw [hmatch] at hr; dsimp only at hr
        obtain ⟨h1, h2⟩ := ih1 r hr
        simp only [List.length_cons]; omega
      · rw [hmatch] at hr; dsimp only at hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · simp only [List.length_cons]; omega
        · obtain ⟨h1, h2⟩ := ih1 r hr'
          simp only [List.length_cons]; omega
    · intro t ht hcb had
      cases t with
      | zero =>
        rw [nthZero_cons_zero] at hcb had
        have hmatch : (Nat.ble (c + 1) bj && Nat.ble (aj + 1) d) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq]; omega
        rw [hmatch]; simp
      | succ t =>
        rw [nthZero_cons_succ] at hcb had
        have ht' : t < min cs.length ds.length := by
          simp only [List.length_cons] at ht; omega
        have hrec := ih2 t ht' hcb had
        have heq : s + (t + 1) = (s + 1) + t := by omega
        rw [heq]
        cases (Nat.ble (c + 1) bj && Nat.ble (aj + 1) d)
        · exact hrec
        · exact List.mem_cons_of_mem s hrec

/-- Membership characterization for `buildQOverlaps`: every index lies below `k`, and any
strictly overlapping pair `(a_j, b_j)` vs `(c_q, d_q)` is included. -/
theorem buildQOverlaps_spec {k : ℕ} (cRaws dRaws : List ℕ)
    (hc_len : cRaws.length = k) (hd_len : dRaws.length = k) :
    ∀ (as_ bs : List ℕ), as_.length = bs.length →
      (∀ j r, r ∈ nthList (buildQOverlaps cRaws dRaws as_ bs) j → r < k) ∧
      (∀ j (_hj : j < as_.length) (q : Fin k),
        nthZero cRaws q.1 < nthZero bs j → nthZero as_ j < nthZero dRaws q.1 →
        q.1 ∈ nthList (buildQOverlaps cRaws dRaws as_ bs) j) := by
  intro as_
  induction as_ with
  | nil =>
    intro bs _
    rw [buildQOverlaps_nil_left]
    exact ⟨fun j r hr ↦ False.elim (by rw [nthList_nil] at hr; exact List.not_mem_nil hr),
      fun j hj ↦ by simp at hj⟩
  | cons a0 as' ih =>
    intro bs hbs
    cases bs with
    | nil => simp at hbs
    | cons b0 bs' =>
      rw [buildQOverlaps_cons]
      obtain ⟨ih1, ih2⟩ := ih bs' (by simpa using hbs)
      obtain ⟨hcq1, hcq2⟩ := computeQOverFor_spec a0 b0 0 cRaws dRaws
      constructor
      · intro j r hr
        cases j with
        | zero =>
          rw [nthList_cons_zero] at hr
          have := (hcq1 r hr).2; omega
        | succ j =>
          rw [nthList_cons_succ] at hr; exact ih1 j r hr
      · intro j hj q hcb had
        cases j with
        | zero =>
          rw [nthList_cons_zero]
          rw [nthZero_cons_zero] at hcb had
          simpa using hcq2 q.1 (by omega) hcb had
        | succ j =>
          rw [nthList_cons_succ]
          rw [nthZero_cons_succ] at hcb had
          exact ih2 j (Nat.lt_of_succ_lt_succ hj) q hcb had

/-! ### 3. Minimal ordered covering BFS contradiction -/

private lemma isMinimalOrderedCovering_union_subset {k : ℕ} {a b c d : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f) :
    ⋃ r, Set.Icc (a r) (b r) ⊆ ⋃ q, Set.Icc (c q) (d q) := by
  rcases isMinimalOrderedCovering_iff.mp hmin with
    ⟨_, hab_lt, hab_sep, _, _, _, hbdry, hdich, _⟩
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨r₀, hyr₀⟩
  have hk0 : 0 < k := r₀.pos
  have hab_le_mono : ∀ ⦃i j : Fin k⦄, i ≤ j → a i ≤ a j ∧ b i ≤ b j := fun i j hij ↦ by
    rcases hij.eq_or_lt with rfl | hlt; exacts [⟨le_rfl, le_rfl⟩,
      ⟨(hab_lt i).le.trans (hab_sep hlt).le, (hab_sep hlt).le.trans (hab_lt j).le⟩]
  have hy_bounds : c ⟨0, hk0⟩ ≤ y ∧ y ≤ d ⟨k - 1, by omega⟩ := by
    rw [(hbdry hk0).1, (hbdry hk0).2]
    exact ⟨(hab_le_mono (Fin.le_def.mpr (Nat.zero_le r₀.1))).1.trans hyr₀.1,
      hyr₀.2.trans (hab_le_mono (Fin.le_def.mpr (Nat.le_pred_of_lt r₀.isLt))).2⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun q : Fin k ↦ c q ≤ y)
  have hS_ne : S.Nonempty := ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_bounds.1⟩⟩
  let q := S.max' hS_ne
  have hcq_le : c q ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  rcases le_or_gt y (d q) with hydq | hdqy
  · exact Set.mem_iUnion.mpr ⟨q, hcq_le, hydq⟩
  · have hq_lt : q.1 < k - 1 := by
      by_contra! hge
      have hq_last : q = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; have := q.isLt; omega)
      linarith [hy_bounds.2, hq_last ▸ hdqy]
    let q' : Fin (k - 1) := ⟨q.1, hq_lt⟩
    let q1 : Fin k := ⟨q.1 + 1, by omega⟩
    have hy_lt_c1 : y < c q1 := by
      by_contra! hle
      have hq1_le : q1 ≤ q := Finset.le_max' S q1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact absurd (Fin.le_def.mp hq1_le) (by simp [q1])
    rcases hdich q' with ⟨heq, _⟩ | ⟨_, m, hdm, hcm⟩
    · linarith [hdqy, hy_lt_c1, heq]
    · have hbm_lt : b ⟨m.1, by omega⟩ < y := hdm ▸ hdqy
      have hy_lt_a : y < a ⟨m.1 + 1, by omega⟩ := hcm ▸ hy_lt_c1
      rcases le_or_gt r₀ ⟨m.1, by omega⟩ with hr_le | hr_gt
      · linarith [hyr₀.2, (hab_le_mono hr_le).2, hbm_lt]
      · have hm1_le : (⟨m.1 + 1, by omega⟩ : Fin k) ≤ r₀ :=
          Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hr_gt))
        linarith [hyr₀.1, (hab_le_mono hm1_le).1, hy_lt_a]

/-- Soundness of BFS minimality pruning: if `hasProperClosedStart` returns `true` for a valid
minimal ordered covering, it yields a contradiction (`False`). -/
theorem hasProperClosedStart_false_of_minimal {k : ℕ}
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hmin : IsMinimalOrderedCovering a b c d π ori f)
    {pi ks : List ℕ} (hpi_len : pi.length = k) (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    (hks_len : ks.length = k) (hks_val : ∀ q : Fin k, nthZero ks q.1 = q.1)
    {qOverlaps : List (List ℕ)}
    (hqOver_lt : ∀ j r, r ∈ nthList qOverlaps j → r < k)
    (hqOver_cov : ∀ j q : Fin k, c q < b j → a j < d q → q.1 ∈ nthList qOverlaps j.1)
    (hbfs : hasProperClosedStart k (mapOverlaps (buildInvPi pi ks) qOverlaps) k = true) :
    False := by
  obtain ⟨_, hinv_val⟩ := buildInvPi_spec hpi_len hpi_val hks_len hks_val
  let invPi := buildInvPi pi ks
  let adj := mapOverlaps invPi qOverlaps
  have hadj_lt : ∀ u y, u < k → y ∈ nthList adj u → y < k := fun u y _ hy ↦ by
    rw [nthList_mapOverlaps, mem_mapInvPi_iff] at hy
    rcases hy with ⟨q, hq, rfl⟩
    have hq_k : q < k := hqOver_lt u q hq
    rw [hinv_val ⟨q, hq_k⟩]; exact (π.symm ⟨q, hq_k⟩).isLt
  obtain ⟨res, _, hne, hres_k, hres_closed, hres_len⟩ :=
    hasProperClosedStart_extract le_rfl adj hadj_lt hbfs
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 ∈ res)
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil res hne
    exact ⟨⟨v, hres_k v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hS_univ : S ≠ Finset.univ := by
    intro hEq
    have hcard_lt : (S.image Fin.val).card < k := by
      have hsub : S.image Fin.val ⊆ res.toFinset := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
      exact (Finset.card_le_card hsub).trans_lt ((List.toFinset_card_le res).trans_lt hres_len)
    rw [Finset.card_image_of_injective S Fin.val_injective, hEq, Finset.card_fin] at hcard_lt
    exact lt_irrefl k hcard_lt
  have hmin_fields := isMinimalOrderedCovering_iff.mp hmin
  refine hmin_fields.2.2.2.1 S hS_ne hS_univ ?_
  intro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨j, hjS, hxj⟩
  have hj_res : j.1 ∈ res := (Finset.mem_filter.mp hjS).2
  have hcl_eq : closure (Set.Ioo (a j) (b j)) = Set.Icc (a j) (b j) :=
    closure_Ioo (hmin_fields.2.1 j).ne
  have hcl_sub : closure (Set.Ioo (a j) (b j)) ⊆ ⋃ i ∈ S, Set.Icc (c (π i)) (d (π i)) := by
    refine IsClosed.closure_subset_iff (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc) |>.mpr ?_
    intro y hy_oo
    have hyU : y ∈ ⋃ r, Set.Icc (a r) (b r) := Set.mem_iUnion.mpr ⟨j, Set.Ioo_subset_Icc_self hy_oo⟩
    obtain ⟨q, hyq⟩ := Set.mem_iUnion.mp (isMinimalOrderedCovering_union_subset hmin hyU)
    have hqm_q : c q ≤ y ∧ y ≤ d q := hyq
    let m : Fin k := π.symm q
    have hqm : c (π m) ≤ y ∧ y ≤ d (π m) := by simpa [m] using hyq
    have hcov_q : q.1 ∈ nthList qOverlaps j.1 :=
      hqOver_cov j q (hqm_q.1.trans_lt hy_oo.2) (hy_oo.1.trans_le hqm_q.2)
    have hm_adj : m.1 ∈ nthList adj j.1 := by
      rw [nthList_mapOverlaps, mem_mapInvPi_iff]
      exact ⟨q.1, hcov_q, hinv_val q⟩
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres_closed j.1 hj_res m.1 hm_adj⟩
    exact Set.mem_iUnion₂.mpr ⟨m, hmS, hqm⟩
  exact hcl_sub (hcl_eq ▸ hxj)

end Papers.arxiv_2205_07225
