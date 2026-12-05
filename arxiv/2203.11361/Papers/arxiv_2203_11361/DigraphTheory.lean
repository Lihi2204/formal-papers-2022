module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Lattice.Nat

/-!
# Digraph Cyclicity, Cyclic Partiteness, Topological Order, and Reverse Digraphs

Digraph-theoretic foundations for `arXiv:2203.11361`:

## Main definitions

* `Papers.arxiv_2203_11361.WalkLen`: directed walks of exact length `k`.
* `Papers.arxiv_2203_11361.shortestDist`: shortest-path distance inside a subset `H`.

## Main results

* `Papers.arxiv_2203_11361.dvd_length_of_isClosedWalk`,
  `Papers.arxiv_2203_11361.dvd_posArcCount_of_isClosedWalk`: closed-walk decomposition into
  simple cycles.
* `Papers.arxiv_2203_11361.dvd_cyclicity_iff`, `cyclicity_pos`, `cyclicity_le_girth`,
  `girth_le_card`: universal property and bounds for the index of cyclicity `c(H)`.
* `Papers.arxiv_2203_11361.lemma_partite`, `isCyclicallyPartite_of_dvd_cyclicity`:
  Brualdi–Ryser Lemma 3.4.1 (`lem:partite`).
* `Papers.arxiv_2203_11361.cyclicity_eq_gcd_dist_edges`: BFS/shortest-path formula for `c(H)`.
* `Papers.arxiv_2203_11361.exists_topoRank_of_isAcyclic`: topological ranking of finite DAGs.
* `Papers.arxiv_2203_11361.lemma_car_updateDigraph`,
  `Papers.arxiv_2203_11361.lemma_car_sequentialUpdateDigraph`: Aracena et al. (2011)
  reverse-digraph characterization (`lem:car`), plus the 1-vertex loop witness
  `counterexample_car_sequential_loop`.
-/

public section

namespace Papers.arxiv_2203_11361

/-! ### Exact-length directed walks -/

/-- A directed walk of exact length `k` from `u` to `v` under relation `R`. -/
inductive WalkLen {V : Type*} (R : V → V → Prop) : V → V → ℕ → Prop where
  | nil (u : V) : WalkLen R u u 0
  | cons {u w v : V} {k : ℕ} (h : R u w) (hw : WalkLen R w v k) : WalkLen R u v (k + 1)

theorem WalkLen.trans {V : Type*} {R : V → V → Prop} {u v w : V} {a b : ℕ}
    (h1 : WalkLen R u v a) (h2 : WalkLen R v w b) : WalkLen R u w (a + b) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih h2)

theorem WalkLen.snoc {V : Type*} {R : V → V → Prop} {u v w : V} {k : ℕ}
    (h1 : WalkLen R u v k) (h2 : R v w) : WalkLen R u w (k + 1) :=
  h1.trans (.cons h2 (.nil w))

theorem WalkLen.mono {V : Type*} {R S : V → V → Prop} (hRS : ∀ a b, R a b → S a b)
    {u v : V} {k : ℕ} (hw : WalkLen R u v k) : WalkLen S u v k := by
  induction hw with
  | nil u => exact .nil u
  | cons h _ ih => exact .cons (hRS _ _ h) ih

theorem reflTransGen_iff_exists_walkLen {V : Type*} {R : V → V → Prop} {u v : V} :
    Relation.ReflTransGen R u v ↔ ∃ k, WalkLen R u v k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .nil u⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, hk.snoc hstep⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | nil _ => exact .refl
    | cons h _ ih => exact .head h ih

theorem transGen_iff_exists_walkLen_pos {V : Type*} {R : V → V → Prop} {u v : V} :
    Relation.TransGen R u v ↔ ∃ k > 0, WalkLen R u v k := by
  constructor
  · intro h
    induction h with
    | single hstep => exact ⟨1, Nat.one_pos, .cons hstep (.nil _)⟩
    | tail _ hstep ih =>
      obtain ⟨k, hkpos, hk⟩ := ih
      exact ⟨k + 1, Nat.succ_pos k, hk.snoc hstep⟩
  · rintro ⟨k, hkpos, hk⟩
    induction hk with
    | nil _ => omega
    | @cons a b c m hab hbc ih =>
      cases m with
      | zero =>
        cases hbc
        exact .single hab
      | succ m' =>
        exact .head hab (ih (Nat.succ_pos m'))

private theorem list_getElem_eq {α : Type*} {l : List α} {i j : ℕ}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i] = l[j] := by
  subst h; rfl

/-- Build a closed walk list of length `k` from a positive-length closed walk `WalkLen D.Adj u u k`.
-/
theorem exists_isClosedWalk_of_walkLen {V : Type*} {D : Digraph V} {u : V} {k : ℕ}
    (hk : 0 < k) (hw : WalkLen D.Adj u u k) :
    ∃ c : List V, IsClosedWalk D c ∧ c.length = k ∧ c.head? = some u ∧
      (∀ v ∈ c, SameSCC D u v) := by
  suffices ∀ {a b : V} {m : ℕ} (hm : 0 < m), WalkLen D.Adj a b m →
      ∃ c : List V, ∃ hlen : c.length = m, (∀ h : c ≠ [], c.head h = a) ∧
        (∀ i : ℕ, (hi : i + 1 < c.length) → D.Adj c[i] c[i + 1]) ∧
        D.Adj (c[c.length - 1]'(by omega)) b ∧
        (∀ v ∈ c, Relation.ReflTransGen D.Adj a v ∧ Relation.ReflTransGen D.Adj v b) by
    obtain ⟨c, hlen, hhead, hadj, hlast, hscc⟩ := this hk hw
    have hne : c ≠ [] := by intro h; simp [h] at hlen; omega
    have hhead? : c.head? = some u := by
      rw [List.head?_eq_some_head hne, hhead hne]
    refine ⟨c, ⟨hne, ?_⟩, hlen, hhead?, fun v hv => hscc v hv⟩
    intro ⟨i, hi⟩
    simp only [Fin.getElem_fin]
    by_cases hi1 : i + 1 < c.length
    · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hi1
      exact (congrArg (D.Adj c[i]) (list_getElem_eq hmod)).mpr (hadj i hi1)
    · have hieq : i = c.length - 1 := by omega
      have hmod : (i + 1) % c.length = 0 := by
        rw [show i + 1 = c.length by omega, Nat.mod_self]
      have h0 : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = u := by
        rw [list_getElem_eq (hj := List.length_pos_of_ne_nil hne) hmod, ← List.head_eq_getElem hne]
        exact hhead hne
      rw [h0]
      exact (congrArg (fun a => D.Adj a u) (list_getElem_eq hieq)).mpr hlast
  intro a b m hm hwalk
  induction hwalk with
  | nil _ => omega
  | @cons x y z n hxy hyz ih =>
    cases n with
    | zero =>
      cases hyz
      refine ⟨[x], rfl, fun _ => rfl, fun i hi => by simp at hi, by simpa using hxy, ?_⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      exact ⟨.refl, .single hxy⟩
    | succ n' =>
      obtain ⟨c, hlen, hhead, hadj, hlast, hscc⟩ := ih (Nat.succ_pos n')
      have hcne : c ≠ [] := by intro h; simp [h] at hlen
      refine ⟨x :: c, by simp [hlen], fun _ => rfl, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [← List.head_eq_getElem hcne, hhead hcne]
          exact hxy
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hadj i' (by simp only [List.length_cons] at hi; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hpos : 0 < c.length := by omega
        have hget : (x :: c)[c.length]'(by simp) = c[c.length - 1]'(by omega) := by
          cases c with
          | nil => simp at hpos
          | cons hd tl => simp
        rw [hget]
        exact hlast
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨.refl, .head hxy (reflTransGen_iff_exists_walkLen.mpr ⟨_, hyz⟩)⟩
        · obtain ⟨h1, h2⟩ := hscc v hv
          exact ⟨.head hxy h1, h2⟩

theorem walkLen_of_isClosedWalk_getElem {V : Type*} {D : Digraph V} {c : List V}
    (hc : IsClosedWalk D c) (i : Fin c.length) :
    WalkLen D.Adj c[i] c[i] c.length := by
  have hstep : ∀ k ≤ c.length,
      WalkLen D.Adj c[i] (c[(i.val + k) % c.length]'(Nat.mod_lt _ (Fin.pos i))) k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      exact .nil _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let j : Fin c.length := ⟨(i.val + k) % c.length, Nat.mod_lt _ (Fin.pos i)⟩
      have hadj : D.Adj c[j] (c[(j.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos j))) := hc.2 j
      have hmod : (j.val + 1) % c.length = (i.val + (k + 1)) % c.length := by
        simp only [j, Nat.mod_add_mod, Nat.add_assoc]
      have hstep' : D.Adj c[j] (c[(i.val + (k + 1)) % c.length]'(Nat.mod_lt _ (Fin.pos i))) := by
        convert hadj using 2
        exact hmod.symm
      exact hprev.snoc hstep'
  have h := hstep c.length le_rfl
  simpa [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] using h

/-! ### Closed-walk decomposition into simple cycles -/

/-- Rotate a list left by `r` positions. -/
private def rotateLeft {V : Type*} (c : List V) (r : ℕ) : List V :=
  c.drop r ++ c.take r

private theorem rotateLeft_length {V : Type*} (c : List V) (r : ℕ) :
    (rotateLeft c r).length = c.length := by
  simp only [rotateLeft, List.length_append, List.length_drop, List.length_take]
  omega

private theorem rotateLeft_getElem {V : Type*} {c : List V} {r i : ℕ} (hr : r ≤ c.length)
    (hi : i < c.length) :
    (rotateLeft c r)[i]'(by rw [rotateLeft_length]; exact hi) =
      c[(i + r) % c.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [rotateLeft]
  by_cases h : i < c.length - r
  · rw [List.getElem_append_left (by simp [h])]
    rw [List.getElem_drop]
    congr 1
    rw [Nat.add_comm r i, Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    rw [List.getElem_take]
    congr 1
    simp only [List.length_drop]
    have h1 : i + r = c.length + (i - (c.length - r)) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem isClosedWalk_rotateLeft {V : Type*} {D : Digraph V} {c : List V}
    (hc : IsClosedWalk D c) {r : ℕ} (hr : r ≤ c.length) :
    IsClosedWalk D (rotateLeft c r) := by
  have hne : rotateLeft c r ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [rotateLeft_length] at this
    exact hc.1 (List.eq_nil_of_length_eq_zero this)
  refine ⟨hne, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < c.length := by rwa [rotateLeft_length] at hi
  have hmodlt : (i + 1) % (rotateLeft c r).length < c.length := by
    rw [rotateLeft_length]; exact Nat.mod_lt _ (by omega)
  simp only [Fin.getElem_fin]
  rw [rotateLeft_getElem hr hi', rotateLeft_getElem hr hmodlt]
  have h1 : ((i + 1) % (rotateLeft c r).length + r) % c.length =
      (((i + r) % c.length) + 1) % c.length := by
    rw [rotateLeft_length, Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  have hadj := hc.2 ⟨(i + r) % c.length, Nat.mod_lt _ (by omega)⟩
  simp only [Fin.getElem_fin] at hadj
  exact (congrArg (D.Adj _) (list_getElem_eq h1)).mpr hadj

private theorem mem_rotateLeft_iff {V : Type*} {c : List V} {r : ℕ} {v : V} :
    v ∈ rotateLeft c r ↔ v ∈ c := by
  simp only [rotateLeft, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro hv
    have := List.take_append_drop r c
    rw [← this, List.mem_append] at hv
    exact hv.symm

private theorem posArcCount_rotateLeft {V : Type*} (lab : V → V → Bool) {c : List V} {r : ℕ}
    (hr : r ≤ c.length) :
    posArcCount lab (rotateLeft c r) = posArcCount lab c := by
  classical
  rcases Nat.eq_zero_or_pos c.length with hlen0 | hpos
  · obtain rfl := List.eq_nil_of_length_eq_zero hlen0
    simp [rotateLeft]
  · have hcount : ∀ (l : List V), posArcCount lab l =
        (Finset.univ.filter (fun i : Fin l.length =>
          lab l[i] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) = true)).card := by
      intro l
      rw [posArcCount_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange l.length).filter _)]
      congr 1; ext i; simp
    rw [hcount, hcount]
    let e : Fin (rotateLeft c r).length → Fin c.length :=
      fun i => ⟨(i.val + r) % c.length, Nat.mod_lt _ hpos⟩
    let eInv : Fin c.length → Fin (rotateLeft c r).length :=
      fun j => ⟨(j.val + (c.length - r % c.length)) % c.length, by
        rw [rotateLeft_length]; exact Nat.mod_lt _ hpos⟩
    have hleft : ∀ i, eInv (e i) = i := by
      intro ⟨i, hi⟩
      have hi' : i < c.length := by rwa [rotateLeft_length] at hi
      apply Fin.ext
      simp only [e, eInv, Nat.mod_add_mod]
      have hr' : r % c.length < c.length := Nat.mod_lt _ hpos
      have hdiv := Nat.div_add_mod r c.length
      have hsub := Nat.sub_add_cancel hr'.le
      have hsum : i + r + (c.length - r % c.length) = i + (r / c.length + 1) * c.length := by
        calc i + r + (c.length - r % c.length)
            = i + (c.length * (r / c.length) + r % c.length) + (c.length - r % c.length) := by
              rw [hdiv]
          _ = i + (r % c.length + (c.length - r % c.length)) + c.length * (r / c.length) := by
              omega
          _ = i + c.length + c.length * (r / c.length) := by rw [Nat.add_comm (r % c.length), hsub]
          _ = i + (c.length * (r / c.length) + c.length) := by omega
          _ = i + (r / c.length + 1) * c.length := by
              rw [Nat.mul_comm c.length (r / c.length), ← Nat.succ_mul]
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
    have hright : ∀ j, e (eInv j) = j := by
      intro ⟨j, hj⟩
      apply Fin.ext
      simp only [e, eInv, Nat.mod_add_mod]
      have hr' : r % c.length < c.length := Nat.mod_lt _ hpos
      have hdiv := Nat.div_add_mod r c.length
      have hsub := Nat.sub_add_cancel hr'.le
      have hsum : j + (c.length - r % c.length) + r = j + (r / c.length + 1) * c.length := by
        calc j + (c.length - r % c.length) + r
            = j + (c.length - r % c.length) + (c.length * (r / c.length) + r % c.length) := by
              rw [hdiv]
          _ = j + ((c.length - r % c.length) + r % c.length) + c.length * (r / c.length) := by
              omega
          _ = j + c.length + c.length * (r / c.length) := by rw [hsub]
          _ = j + (c.length * (r / c.length) + c.length) := by omega
          _ = j + (r / c.length + 1) * c.length := by
              rw [Nat.mul_comm c.length (r / c.length), ← Nat.succ_mul]
      rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hlab : ∀ i : Fin (rotateLeft c r).length,
        lab (rotateLeft c r)[i]
          ((rotateLeft c r)[(i.val + 1) % (rotateLeft c r).length]'(Nat.mod_lt _ (Fin.pos i))) =
        lab c[e i] (c[((e i).val + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
      intro ⟨i, hi⟩
      have hi' : i < c.length := by rwa [rotateLeft_length] at hi
      have hmodlt : (i + 1) % (rotateLeft c r).length < c.length := by
        rw [rotateLeft_length]; exact Nat.mod_lt _ hpos
      simp only [Fin.getElem_fin, e]
      rw [rotateLeft_getElem hr hi', rotateLeft_getElem hr hmodlt]
      have h1 : ((i + 1) % (rotateLeft c r).length + r) % c.length =
          (((i + r) % c.length) + 1) % c.length := by
        rw [rotateLeft_length, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      exact congrArg (lab _) (list_getElem_eq h1)
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hlab i]; exact hi
    · intro i _ j _ hij
      have := congrArg eInv hij
      rwa [hleft, hleft] at this
    · intro j hj
      refine ⟨eInv j, ?_, hright j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hlab (eInv j), hright j]; exact hj

/-- Splitting a closed walk at a repeated vertex: if `0 < m < c.length` and `c[0] = c[m]`,
then `c.take m` and `c.drop m` are both closed walks inside the same vertex set, with lengths
summing to `c.length` and `posArcCount` summing to `posArcCount lab c`. -/
private theorem split_closedWalk_at_zero {V : Type*} {D : Digraph V} (lab : V → V → Bool)
    {c : List V} (hc : IsClosedWalk D c) {m : ℕ} (hm0 : 0 < m) (hmlt : m < c.length)
    (heq : c[0]'(by omega) = c[m]'hmlt) :
    IsClosedWalk D (c.take m) ∧ IsClosedWalk D (c.drop m) ∧
      (c.take m).length + (c.drop m).length = c.length ∧
      posArcCount lab (c.take m) + posArcCount lab (c.drop m) = posArcCount lab c := by
  have htlen : (c.take m).length = m := List.length_take_of_le hmlt.le
  have hdlen : (c.drop m).length = c.length - m := List.length_drop
  have htne : c.take m ≠ [] := by intro h; simp [h] at htlen; omega
  have hdne : c.drop m ≠ [] := by intro h; simp [h] at hdlen; omega
  have htake : IsClosedWalk D (c.take m) := by
    refine ⟨htne, fun ⟨i, hi⟩ => ?_⟩
    rw [htlen] at hi
    simp only [Fin.getElem_fin, List.getElem_take]
    by_cases hi1 : i + 1 < m
    · have hmod1 : (i + 1) % (c.take m).length = i + 1 := by
        rw [htlen]; exact Nat.mod_eq_of_lt hi1
      have hmod2 : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h := hc.2 ⟨i, by omega⟩
      simp only [Fin.getElem_fin] at h
      exact (congrArg (D.Adj c[i]) (list_getElem_eq (hmod1.trans hmod2.symm))).mpr h
    · have hieq : i = m - 1 := by omega
      have hmod : (i + 1) % (c.take m).length = 0 := by
        rw [htlen, show i + 1 = m by omega, Nat.mod_self]
      have h := hc.2 ⟨m - 1, by omega⟩
      have hm1 : (m - 1 + 1) % c.length = m := by
        rw [Nat.sub_add_cancel hm0, Nat.mod_eq_of_lt hmlt]
      simp only [Fin.getElem_fin] at h
      have h' : D.Adj (c[i]'(by omega)) (c[m]'hmlt) :=
        (congrArg (fun a => D.Adj a _) (list_getElem_eq hieq.symm)).mp
          ((congrArg (D.Adj _) (list_getElem_eq hm1)).mp h)
      exact (congrArg (D.Adj _) ((list_getElem_eq hmod).trans heq)).mpr h'
  have hdrop : IsClosedWalk D (c.drop m) := by
    refine ⟨hdne, fun ⟨i, hi⟩ => ?_⟩
    rw [hdlen] at hi
    simp only [Fin.getElem_fin, List.getElem_drop]
    by_cases hi1 : i + 1 < c.length - m
    · have hmod1 : (i + 1) % (c.drop m).length = i + 1 := by
        rw [hdlen]; exact Nat.mod_eq_of_lt hi1
      have h := hc.2 ⟨m + i, by omega⟩
      have hm1 : (m + i + 1) % c.length = m + (i + 1) := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.getElem_fin] at h
      have h' : D.Adj (c[m + i]'(by omega)) (c[m + (i + 1)]'(by omega)) :=
        (congrArg (D.Adj _) (list_getElem_eq hm1)).mp h
      exact (congrArg (D.Adj _)
        (list_getElem_eq (congrArg (m + ·) hmod1))).mpr h'
    · have hmod : (i + 1) % (c.drop m).length = 0 := by
        rw [hdlen, show i + 1 = c.length - m by omega, Nat.mod_self]
      have h := hc.2 ⟨c.length - 1, by omega⟩
      have hm1 : (c.length - 1 + 1) % c.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [Fin.getElem_fin] at h
      have h' : D.Adj (c[m + i]'(by omega)) (c[0]'(by omega)) :=
        (congrArg (fun a => D.Adj a _)
          (list_getElem_eq (show c.length - 1 = m + i by omega))).mp
          ((congrArg (D.Adj _) (list_getElem_eq hm1)).mp h)
      have hidx : m + (i + 1) % (c.drop m).length = m := by rw [hmod, Nat.add_zero]
      exact (congrArg (D.Adj _) ((list_getElem_eq hidx).trans heq.symm)).mpr h'
  refine ⟨htake, hdrop, by omega, ?_⟩
  -- Compare `posArcCount` via splitting `List.finRange c.length` at `m`
  have hsplit : (List.finRange c.length).map (fun i =>
      lab c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)))) =
      (List.finRange (c.take m).length).map (fun i =>
        lab (c.take m)[i]
          ((c.take m)[(i.val + 1) % (c.take m).length]'(Nat.mod_lt _ (Fin.pos i)))) ++
      (List.finRange (c.drop m).length).map (fun i =>
        lab (c.drop m)[i]
          ((c.drop m)[(i.val + 1) % (c.drop m).length]'(Nat.mod_lt _ (Fin.pos i)))) := by
    apply List.ext_getElem
    · simp [htlen, hdlen]; omega
    · intro k hk1 hk2
      simp only [List.length_map, List.length_finRange] at hk1
      rw [List.getElem_map]
      by_cases hkm : k < m
      · rw [List.getElem_append_left (by simp [htlen, hkm]), List.getElem_map]
        simp only [List.getElem_finRange, Fin.getElem_fin, List.getElem_take]
        by_cases hk1m : k + 1 < m
        · have hm1 : (k + 1) % (c.take m).length = k + 1 := by
            rw [htlen]; exact Nat.mod_eq_of_lt hk1m
          have hm2 : (k + 1) % c.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          exact congrArg (lab c[k]) (list_getElem_eq (hm2.trans hm1.symm))
        · have hm1 : (k + 1) % (c.take m).length = 0 := by
            rw [htlen, show k + 1 = m by omega, Nat.mod_self]
          have hm2 : (k + 1) % c.length = m := by
            rw [show k + 1 = m by omega, Nat.mod_eq_of_lt hmlt]
          exact congrArg (lab c[k])
            ((list_getElem_eq hm2).trans (heq.symm.trans (list_getElem_eq hm1).symm))
      · rw [List.getElem_append_right (by simp [htlen]; omega), List.getElem_map]
        simp only [List.length_map, List.length_finRange, htlen, List.getElem_finRange,
          Fin.getElem_fin, Fin.val_cast, List.getElem_drop]
        have hkm' : k - m < c.length - m := by omega
        by_cases hk1' : k - m + 1 < c.length - m
        · have hm1 : (k - m + 1) % (c.drop m).length = k - m + 1 := by
            rw [hdlen]; exact Nat.mod_eq_of_lt hk1'
          have hm2 : (k + 1) % c.length = k + 1 := Nat.mod_eq_of_lt (by omega)
          exact congrArg₂ lab (list_getElem_eq (by omega))
            (list_getElem_eq (by rw [hm1, hm2]; omega))
        · have hm1 : (k - m + 1) % (c.drop m).length = 0 := by
            rw [hdlen, show k - m + 1 = c.length - m by omega, Nat.mod_self]
          have hm2 : (k + 1) % c.length = 0 := by
            rw [show k + 1 = c.length by omega, Nat.mod_self]
          exact congrArg₂ lab (list_getElem_eq (by omega))
            ((list_getElem_eq hm2).trans
              (heq.trans (list_getElem_eq (by rw [hm1, Nat.add_zero])).symm))
  rw [posArcCount_eq_countP_map lab c, posArcCount_eq_countP_map lab (c.take m),
    posArcCount_eq_countP_map lab (c.drop m), hsplit, List.countP_append]

/-- Every non-simple closed walk splits into two strictly shorter closed walks preserving
membership, total length, and total `⊕`-arc count. -/
private theorem split_non_nodup_closedWalk {V : Type*} {D : Digraph V} (lab : V → V → Bool)
    {c : List V} (hc : IsClosedWalk D c) (hnd : ¬c.Nodup) :
    ∃ c₁ c₂ : List V, IsClosedWalk D c₁ ∧ IsClosedWalk D c₂ ∧
      c₁.length < c.length ∧ c₂.length < c.length ∧
      c₁.length + c₂.length = c.length ∧
      posArcCount lab c₁ + posArcCount lab c₂ = posArcCount lab c ∧
      (∀ v, v ∈ c₁ ∨ v ∈ c₂ ↔ v ∈ c) := by
  rw [List.nodup_iff_injective_getElem] at hnd
  have hex : ∃ i j : Fin c.length, i < j ∧ c[i] = c[j] := by
    by_contra h
    push Not at h
    apply hnd
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij (h i j hlt)
    · exact heq
    · exact absurd hij.symm (h j i hgt)
  obtain ⟨i, j, hij, hcij⟩ := hex
  let c' := rotateLeft c i.val
  have hc' : IsClosedWalk D c' := isClosedWalk_rotateLeft hc (le_of_lt i.isLt)
  have hc'len : c'.length = c.length := rotateLeft_length c i.val
  have hm0 : 0 < j.val - i.val := by omega
  have hmlt : j.val - i.val < c'.length := by rw [hc'len]; omega
  have heq0 : c'[0]'(by omega) = c'[j.val - i.val]'hmlt := by
    have h0 : 0 < c.length := by omega
    rw [rotateLeft_getElem (le_of_lt i.isLt) h0, rotateLeft_getElem (le_of_lt i.isLt) (by omega)]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    have hjmod : (j.val - i.val + i.val) % c.length = j.val := by
      rw [Nat.sub_add_cancel (le_of_lt hij), Nat.mod_eq_of_lt j.isLt]
    simpa [hjmod] using hcij
  obtain ⟨ht, hdr, hsum, hposSum⟩ := split_closedWalk_at_zero lab hc' hm0 hmlt heq0
  refine ⟨c'.take (j.val - i.val), c'.drop (j.val - i.val), ht, hdr, ?_, ?_,
    by rw [hsum, hc'len], by rw [hposSum, posArcCount_rotateLeft lab (le_of_lt i.isLt)], ?_⟩
  · rw [List.length_take_of_le hmlt.le]; omega
  · rw [List.length_drop, hc'len]; omega
  · intro v
    rw [← List.mem_append, List.take_append_drop]
    exact mem_rotateLeft_iff

/-- **Closed-walk decomposition**: any integer `d` dividing every simple-cycle length in `H`
divides the length of every closed directed walk in `H`. -/
theorem dvd_length_of_isClosedWalk {V : Type*} {D : Digraph V} {H : Set V} {d : ℕ}
    (hd : ∀ c : List V, IsCycleIn D H c → d ∣ c.length) :
    ∀ c : List V, IsClosedWalkIn D H c → d ∣ c.length := by
  intro c
  induction hn : c.length using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    intro ⟨hc, hcH⟩
    by_cases hnd : c.Nodup
    · rw [← hn]; exact hd c ⟨⟨hc, hnd⟩, hcH⟩
    · obtain ⟨c₁, c₂, hc₁, hc₂, hl₁, hl₂, hsum, -, hmem⟩ :=
        split_non_nodup_closedWalk (fun _ _ => true) hc hnd
      have hd1 := ih _ (hn ▸ hl₁) _ rfl ⟨hc₁, fun v hv => hcH v ((hmem v).mp (Or.inl hv))⟩
      have hd2 := ih _ (hn ▸ hl₂) _ rfl ⟨hc₂, fun v hv => hcH v ((hmem v).mp (Or.inr hv))⟩
      rw [← hn, ← hsum]
      exact Nat.dvd_add hd1 hd2

/-- **Closed-walk `k`-labeling**: a `k`-labeling (defined on simple cycles) automatically divides
the `⊕`-arc count of every closed directed walk. -/
theorem dvd_posArcCount_of_isClosedWalk {V : Type*} {D : Digraph V} {lab : V → V → Bool} {k : ℕ}
    (hlab : IsKLabeling D lab k) :
    ∀ c : List V, IsClosedWalk D c → k ∣ posArcCount lab c := by
  intro c
  induction hn : c.length using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    intro hc
    by_cases hnd : c.Nodup
    · exact hlab c ⟨hc, hnd⟩
    · obtain ⟨c₁, c₂, hc₁, hc₂, hl₁, hl₂, -, hposSum, -⟩ :=
        split_non_nodup_closedWalk lab hc hnd
      rw [← hposSum]
      exact Nat.dvd_add (ih _ (hn ▸ hl₁) _ rfl hc₁) (ih _ (hn ▸ hl₂) _ rfl hc₂)

/-- Every vertex `u` with `TransGen D.Adj u u` lies on a simple cycle inside its SCC. -/
theorem exists_cycle_mem_of_transGen {V : Type*} {D : Digraph V} {u : V}
    (hu : Relation.TransGen D.Adj u u) :
    ∃ c : List V, IsCycleIn D {v | SameSCC D u v} c ∧ u ∈ c := by
  obtain ⟨k, hk, hw⟩ := transGen_iff_exists_walkLen_pos.mp hu
  have hex : ∃ m : ℕ, ∃ c : List V, IsClosedWalkIn D {v | SameSCC D u v} c ∧
      u ∈ c ∧ c.length = m := by
    obtain ⟨c, hc, hlen, hhead?, hscc⟩ := exists_isClosedWalk_of_walkLen hk hw
    have hu_in : u ∈ c := List.mem_of_head? hhead?
    exact ⟨k, c, ⟨hc, hscc⟩, hu_in, hlen⟩
  classical
  let m₀ := Nat.find hex
  obtain ⟨c, ⟨hc, hcH⟩, huc, hlen⟩ := Nat.find_spec hex
  refine ⟨c, ⟨⟨hc, ?_⟩, hcH⟩, huc⟩
  by_contra hnd
  obtain ⟨c₁, c₂, hc₁, hc₂, hl₁, hl₂, -, -, hmem⟩ :=
    split_non_nodup_closedWalk (fun _ _ => true) hc hnd
  rcases (hmem u).mpr huc with hu1 | hu2
  · exact Nat.find_min hex (hlen ▸ hl₁) ⟨c₁, ⟨hc₁, fun v hv => hcH v ((hmem v).mp (Or.inl hv))⟩,
      hu1, rfl⟩
  · exact Nat.find_min hex (hlen ▸ hl₂) ⟨c₂, ⟨hc₂, fun v hv => hcH v ((hmem v).mp (Or.inr hv))⟩,
      hu2, rfl⟩

/-! ### Universal property and bounds for `cyclicity` -/

/-- When `H` contains at least one cycle, `cyclicity D H` is positive, divides every cycle length
in `H`, and is divided by every common divisor of all cycle lengths in `H`. -/
theorem cyclicity_spec {V : Type*} {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) :
    0 < cyclicity D H ∧
      (∀ c : List V, IsCycleIn D H c → cyclicity D H ∣ c.length) ∧
      (∀ d : ℕ, (∀ c : List V, IsCycleIn D H c → d ∣ c.length) → d ∣ cyclicity D H) := by
  obtain ⟨c₀, hc₀⟩ := hcyc
  have hc₀pos : 0 < c₀.length := List.length_pos_of_ne_nil hc₀.1.1.1
  let S : Set ℕ := {d : ℕ | ∀ c : List V, IsCycleIn D H c → d ∣ c.length}
  have hne : S.Nonempty := ⟨1, fun _ _ => one_dvd _⟩
  have hbdd : BddAbove S := ⟨c₀.length, fun d hd => Nat.le_of_dvd hc₀pos (hd c₀ hc₀)⟩
  have hmem : cyclicity D H ∈ S := Nat.sSup_mem hne hbdd
  have hpos : 0 < cyclicity D H := by
    have h1le : 1 ≤ cyclicity D H := le_csSup hbdd (show 1 ∈ S from fun _ _ => one_dvd _)
    omega
  refine ⟨hpos, hmem, fun d hd => ?_⟩
  have hlcm : Nat.lcm d (cyclicity D H) ∈ S := fun c hc => Nat.lcm_dvd (hd c hc) (hmem c hc)
  have hle : Nat.lcm d (cyclicity D H) ≤ cyclicity D H := le_csSup hbdd hlcm
  have hge : cyclicity D H ≤ Nat.lcm d (cyclicity D H) :=
    Nat.le_of_dvd (by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have := hd c₀ hc₀; rw [zero_dvd_iff] at this; omega
      · exact Nat.lcm_pos hdpos hpos) (Nat.dvd_lcm_right d (cyclicity D H))
  have heq : Nat.lcm d (cyclicity D H) = cyclicity D H := le_antisymm hle hge
  rw [← heq]
  exact Nat.dvd_lcm_left d (cyclicity D H)

theorem dvd_cyclicity_iff {V : Type*} {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) (d : ℕ) :
    d ∣ cyclicity D H ↔ ∀ c : List V, IsCycleIn D H c → d ∣ c.length := by
  obtain ⟨_, hmem, hmax⟩ := cyclicity_spec hcyc
  exact ⟨fun hd c hc => dvd_trans hd (hmem c hc), hmax d⟩

theorem cyclicity_pos_of_isNonTrivialSCC {V : Type*} {D : Digraph V} {H : Set V}
    (hH : IsNonTrivialSCC D H) : 0 < cyclicity D H := by
  obtain ⟨u, _, hu, rfl⟩ := hH
  obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen hu
  exact (cyclicity_spec ⟨c, hc⟩).1

theorem cyclicity_dvd_closedWalk_length {V : Type*} {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) {c : List V} (hc : IsClosedWalkIn D H c) :
    cyclicity D H ∣ c.length :=
  dvd_length_of_isClosedWalk (cyclicity_spec hcyc).2.1 c hc

theorem cyclicity_le_girth {V : Type*} {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) :
    cyclicity D H ≤ girth D H := by
  obtain ⟨c, hc, hlen⟩ := exists_isCycleIn_length_eq_girth hcyc
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1.1.1
  rw [← hlen]
  exact Nat.le_of_dvd hpos ((cyclicity_spec hcyc).2.1 c hc)

theorem girth_le_card {V : Type*} [Fintype V] {D : Digraph V} {H : Set V}
    (hcyc : ∃ c : List V, IsCycleIn D H c) :
    girth D H ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := hcyc
  have hle : girth D H ≤ c.length := Nat.sInf_le ⟨c, hc, rfl⟩
  have hcard : c.length ≤ Fintype.card V := hc.1.2.length_le_card
  exact hle.trans hcard

/-! ### Brualdi–Ryser Lemma 3.4.1 (`lem:partite`) -/

/-- Any non-trivial SCC `H` is cyclically `d`-partite for every positive divisor `d` of `c(H)`. -/
theorem isCyclicallyPartite_of_dvd_cyclicity {V : Type*} {D : Digraph V} {H : Set V}
    (hH : IsNonTrivialSCC D H) {d : ℕ} (hdpos : 0 < d) (hd : d ∣ cyclicity D H) :
    IsCyclicallyPartite D H d := by
  classical
  obtain ⟨u₀, hu₀, htrans, hHeq⟩ := hH
  have hcyc : ∃ c : List V, IsCycleIn D H c := by
    obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen htrans
    exact ⟨c, hHeq ▸ hc⟩
  have hwalk_len : ∀ v ∈ H, ∃ m, WalkLen D.Adj u₀ v m := fun v hv => by
    have hs : SameSCC D u₀ v := by rwa [hHeq] at hv
    exact reflTransGen_iff_exists_walkLen.mp hs.1
  -- All walks from `u₀` to `v` have the same length modulo `d`.
  have hmod_eq : ∀ {v : V} {m₁ m₂ : ℕ}, v ∈ H → WalkLen D.Adj u₀ v m₁ → WalkLen D.Adj u₀ v m₂ →
      m₁ % d = m₂ % d := by
    intro v m₁ m₂ hv h1 h2
    have hvu : Relation.ReflTransGen D.Adj v u₀ := (by rwa [hHeq] at hv : SameSCC D u₀ v).2
    obtain ⟨q, hq⟩ := reflTransGen_iff_exists_walkLen.mp hvu
    have hdvd_closed : ∀ m, 0 < m → WalkLen D.Adj u₀ u₀ m → d ∣ m := fun m hm hwm => by
      obtain ⟨c, hc, hlen, -, hscc⟩ := exists_isClosedWalk_of_walkLen hm hwm
      rw [← hlen]
      have hcH : IsClosedWalkIn D H c := ⟨hc, fun w hw => by rw [hHeq]; exact hscc w hw⟩
      exact dvd_trans hd (cyclicity_dvd_closedWalk_length hcyc hcH)
    have h1q : WalkLen D.Adj u₀ u₀ (m₁ + q) := h1.trans hq
    have h2q : WalkLen D.Adj u₀ u₀ (m₂ + q) := h2.trans hq
    have hd1 : d ∣ m₁ + q := by
      rcases Nat.eq_zero_or_pos (m₁ + q) with h0 | hpos
      · simp [h0]
      · exact hdvd_closed _ hpos h1q
    have hd2 : d ∣ m₂ + q := by
      rcases Nat.eq_zero_or_pos (m₂ + q) with h0 | hpos
      · simp [h0]
      · exact hdvd_closed _ hpos h2q
    have hmod1 : (m₁ + q) % d = 0 := Nat.mod_eq_zero_of_dvd hd1
    have hmod2 : (m₂ + q) % d = 0 := Nat.mod_eq_zero_of_dvd hd2
    -- Since `(m₁ + q) ≡ 0 ≡ (m₂ + q) (mod d)`, we get `m₁ % d = m₂ % d`.
    have : (m₁ % d + q % d) % d = (m₂ % d + q % d) % d := by
      rw [← Nat.add_mod, ← Nat.add_mod, hmod1, hmod2]
    have hm1lt : m₁ % d < d := Nat.mod_lt _ hdpos
    have hm2lt : m₂ % d < d := Nat.mod_lt _ hdpos
    have hqlt : q % d < d := Nat.mod_lt _ hdpos
    by_cases h1lt : m₁ % d + q % d < d <;> by_cases h2lt : m₂ % d + q % d < d
    · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at this; omega
    · rw [Nat.mod_eq_of_lt h1lt,
          show (m₂ % d + q % d) % d = m₂ % d + q % d - d by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at this
      omega
    · rw [Nat.mod_eq_of_lt h2lt,
          show (m₁ % d + q % d) % d = m₁ % d + q % d - d by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at this
      omega
    · rw [show (m₁ % d + q % d) % d = m₁ % d + q % d - d by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (m₂ % d + q % d) % d = m₂ % d + q % d - d by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at this
      omega
  let P : V → Fin d := fun v =>
    if hv : v ∈ H then ⟨(Nat.find (hwalk_len v hv)) % d, Nat.mod_lt _ hdpos⟩
    else ⟨0, hdpos⟩
  refine ⟨P, ?_, ?_⟩
  · -- Surjectivity onto `Fin d`
    intro ⟨i, hi⟩
    -- Take a closed walk from `u₀` of positive length; walk `i` steps along a positive cycle
    obtain ⟨m, hm, hwm⟩ := transGen_iff_exists_walkLen_pos.mp htrans
    -- Build a walk of length `i` starting at `u₀` inside `H`
    have hwalk_i : ∀ r : ℕ, ∃ v ∈ H, WalkLen D.Adj u₀ v r := by
      intro r
      induction r with
      | zero => exact ⟨u₀, hu₀, .nil u₀⟩
      | succ r ih =>
        obtain ⟨v, hv, hrv⟩ := ih
        have hvv : Relation.TransGen D.Adj v v := by
          have hs : SameSCC D u₀ v := by rwa [hHeq] at hv
          exact (Relation.TransGen.trans_right hs.2 htrans).trans_left hs.1
        have hfirst : ∀ {x y : V}, Relation.TransGen D.Adj x y →
            ∃ w, D.Adj x w ∧ Relation.ReflTransGen D.Adj w y := by
          intro x y h
          induction h with
          | single h1 => exact ⟨_, h1, .refl⟩
          | tail _ h2 ih' =>
            obtain ⟨w, h1, hw⟩ := ih'
            exact ⟨w, h1, hw.tail h2⟩
        obtain ⟨w, hvw, hwv⟩ := hfirst hvv
        have hwH : w ∈ H := by
          rw [hHeq]
          have hs : SameSCC D u₀ v := by rwa [hHeq] at hv
          exact ⟨hs.1.tail hvw, hwv.trans hs.2⟩
        exact ⟨w, hwH, hrv.snoc hvw⟩
    obtain ⟨v, hv, hvi⟩ := hwalk_i i
    refine ⟨v, hv, Fin.ext ?_⟩
    simp only [P, hv, ↓reduceDIte]
    rw [hmod_eq hv (Nat.find_spec (hwalk_len v hv)) hvi, Nat.mod_eq_of_lt hi]
  · intro u hu v hv huv
    simp only [P, hu, hv, ↓reduceDIte]
    rw [Nat.mod_add_mod]
    exact hmod_eq hv (Nat.find_spec (hwalk_len v hv)) ((Nat.find_spec (hwalk_len u hu)).snoc huv)

/-- **Lemma (`lem:partite`, Brualdi–Ryser 1991, Lemma 3.4.1)**: every strongly connected
non-trivial digraph `D` with index of cyclicity `k` is cyclically `k`-partite. -/
theorem lemma_partite {V : Type*} {D : Digraph V} (hSC : IsStronglyConnected D)
    (hNT : IsNonTrivial D) :
    IsCyclicallyPartite D Set.univ (cyclicity D Set.univ) := by
  obtain ⟨u, v, huv⟩ := hNT
  have htrans : Relation.TransGen D.Adj u u :=
    Relation.TransGen.head' huv (hSC v u)
  have hH : IsNonTrivialSCC D Set.univ :=
    ⟨u, Set.mem_univ u, htrans, Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩
  exact isCyclicallyPartite_of_dvd_cyclicity hH (cyclicity_pos_of_isNonTrivialSCC hH) dvd_rfl

/-! ### Shortest-path (BFS) characterization of `cyclicity` -/

/-- Shortest-path distance from root `r` to `v` in `D` (0 if unreachable). -/
noncomputable def shortestDist {V : Type*} (D : Digraph V) (r v : V) : ℕ :=
  sInf {m : ℕ | WalkLen D.Adj r v m}

theorem shortestDist_le_of_walkLen {V : Type*} {D : Digraph V} {r v : V} {m : ℕ}
    (hw : WalkLen D.Adj r v m) : shortestDist D r v ≤ m :=
  Nat.sInf_le hw

theorem walkLen_shortestDist {V : Type*} {D : Digraph V} {r v : V}
    (hreach : Relation.ReflTransGen D.Adj r v) :
    WalkLen D.Adj r v (shortestDist D r v) :=
  Nat.sInf_mem (show {m : ℕ | WalkLen D.Adj r v m}.Nonempty from
    reflTransGen_iff_exists_walkLen.mp hreach)

/-- **BFS cyclicity formula**: for a non-trivial SCC `H` and root `r ∈ H`, `c(H)` equals the
greatest common divisor of `shortestDist D r u + 1 - shortestDist D r v` over all arcs `(u, v)`
inside `H`. -/
theorem cyclicity_eq_gcd_dist_edges {V : Type*} {D : Digraph V} {H : Set V} {r : V}
    (hH : IsNonTrivialSCC D H) (hr : r ∈ H) :
    ∀ d : ℕ, d ∣ cyclicity D H ↔
      ∀ u ∈ H, ∀ v ∈ H, D.Adj u v →
        d ∣ shortestDist D r u + 1 - shortestDist D r v := by
  obtain ⟨u₀, _, htrans, hHeq⟩ := hH
  have hcyc : ∃ c : List V, IsCycleIn D H c := by
    obtain ⟨c, hc, -⟩ := exists_cycle_mem_of_transGen htrans
    exact ⟨c, hHeq ▸ hc⟩
  have hreach : ∀ v ∈ H, Relation.ReflTransGen D.Adj r v ∧ Relation.ReflTransGen D.Adj v r := by
    intro v hv
    have hr' : SameSCC D u₀ r := by rwa [hHeq] at hr
    have hv' : SameSCC D u₀ v := by rwa [hHeq] at hv
    exact ⟨hr'.2.trans hv'.1, hv'.2.trans hr'.1⟩
  have hdist_le : ∀ u ∈ H, ∀ v ∈ H, D.Adj u v →
      shortestDist D r v ≤ shortestDist D r u + 1 := fun u hu v _ huv =>
    shortestDist_le_of_walkLen ((walkLen_shortestDist (hreach u hu).1).snoc huv)
  intro d
  rw [dvd_cyclicity_iff hcyc]
  constructor
  · intro hd u hu v hv huv
    have hd_closed : ∀ c, IsClosedWalkIn D H c → d ∣ c.length := dvd_length_of_isClosedWalk hd
    obtain ⟨q, hq⟩ := reflTransGen_iff_exists_walkLen.mp (hreach v hv).2
    have hw1 : WalkLen D.Adj r r (shortestDist D r u + 1 + q) :=
      ((walkLen_shortestDist (hreach u hu).1).snoc huv).trans hq
    have hw2 : WalkLen D.Adj r r (shortestDist D r v + q) :=
      (walkLen_shortestDist (hreach v hv).1).trans hq
    have h1 : d ∣ shortestDist D r u + 1 + q := by
      obtain ⟨c, hc, hlen, -, hscc⟩ := exists_isClosedWalk_of_walkLen (by omega) hw1
      rw [← hlen]
      have hsr : SameSCC D u₀ r := by rwa [hHeq] at hr
      exact hd_closed c ⟨hc, fun w hw => by
        rw [hHeq]; exact ⟨hsr.1.trans (hscc w hw).1, (hscc w hw).2.trans hsr.2⟩⟩
    have h2 : d ∣ shortestDist D r v + q := by
      rcases Nat.eq_zero_or_pos (shortestDist D r v + q) with h0 | hpos
      · simp [h0]
      · obtain ⟨c, hc, hlen, -, hscc⟩ := exists_isClosedWalk_of_walkLen hpos hw2
        rw [← hlen]
        have hsr : SameSCC D u₀ r := by rwa [hHeq] at hr
        exact hd_closed c ⟨hc, fun w hw => by
          rw [hHeq]; exact ⟨hsr.1.trans (hscc w hw).1, (hscc w hw).2.trans hsr.2⟩⟩
    have hle := hdist_le u hu v hv huv
    have hsub : shortestDist D r u + 1 + q =
        (shortestDist D r u + 1 - shortestDist D r v) + (shortestDist D r v + q) := by omega
    rw [hsub] at h1
    exact (Nat.dvd_add_left h2).mp h1
  · intro hedge c ⟨⟨hc, _⟩, hcH⟩
    -- Telescope `shortestDist D r c[i] + 1 - shortestDist D r c[(i+1) mod m]` around `c`.
    have htele : ∀ k ≤ c.length,
        d ∣ k + shortestDist D r (c[0]'(List.length_pos_of_ne_nil hc.1)) -
          shortestDist D r (c[k % c.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc.1))) ∧
        shortestDist D r (c[k % c.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc.1))) ≤
          k + shortestDist D r (c[0]'(List.length_pos_of_ne_nil hc.1)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.zero_add, Nat.zero_mod, Nat.sub_self, dvd_zero, le_refl, and_self]
      | succ k ih =>
        intro hk
        obtain ⟨hd_prev, hle_prev⟩ := ih (by omega)
        have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
        let j : Fin c.length := ⟨k % c.length, Nat.mod_lt _ hpos⟩
        have hadj : D.Adj c[j] (c[(j.val + 1) % c.length]'(Nat.mod_lt _ hpos)) := hc.2 j
        have hmod : (j.val + 1) % c.length = (k + 1) % c.length := by
          simp only [j, Nat.mod_add_mod]
        have hadj' : D.Adj (c[k % c.length]'(Nat.mod_lt _ hpos))
            (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
          simp only [Fin.getElem_fin] at hadj
          exact (congrArg (D.Adj _) (list_getElem_eq hmod)).mp hadj
        have hjH : c[k % c.length]'(Nat.mod_lt _ hpos) ∈ H := hcH _ (List.getElem_mem _)
        have hj1H : c[(k + 1) % c.length]'(Nat.mod_lt _ hpos) ∈ H :=
          hcH _ (List.getElem_mem _)
        have hstep_dvd := hedge _ hjH _ hj1H hadj'
        have hstep_le := hdist_le _ hjH _ hj1H hadj'
        refine ⟨?_, by omega⟩
        have heq : k + 1 + shortestDist D r (c[0]'hpos) -
              shortestDist D r (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos)) =
            (k + shortestDist D r (c[0]'hpos) -
              shortestDist D r (c[k % c.length]'(Nat.mod_lt _ hpos))) +
              (shortestDist D r (c[k % c.length]'(Nat.mod_lt _ hpos)) + 1 -
                shortestDist D r (c[(k + 1) % c.length]'(Nat.mod_lt _ hpos))) := by
          omega
        rw [heq]
        exact Nat.dvd_add hd_prev hstep_dvd
    obtain ⟨hd_all, _⟩ := htele c.length le_rfl
    have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
    simp only [Nat.mod_self, Nat.add_sub_cancel] at hd_all
    exact hd_all

/-! ### Topological ranking of finite DAGs -/

/-- Every nonempty finite acyclic digraph has a sink (a vertex with no outgoing arcs). -/
theorem exists_sink_of_isAcyclic {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (hA : IsAcyclic D) : ∃ u : V, ∀ v : V, ¬D.Adj u v := by
  have := Fintype.ofFinite V
  by_contra h
  push Not at h
  choose nxt hnxt using h
  let v0 : V := Classical.arbitrary V
  let seq : ℕ → V := fun k => nxt^[k] v0
  have hreach : ∀ a b, a < b → Relation.TransGen D.Adj (seq a) (seq b) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero =>
      simp only [Nat.add_zero, seq, Function.iterate_succ_apply']
      exact .single (hnxt _)
    | succ d ih =>
      have h1 : Relation.TransGen D.Adj (seq a) (seq (a + d + 1)) := ih (by omega)
      have h2 : D.Adj (seq (a + d + 1)) (seq (a + (d + 1) + 1)) := by
        simp only [seq, show a + (d + 1) + 1 = (a + d + 1) + 1 by omega,
          Function.iterate_succ_apply']
        exact hnxt _
      exact h1.tail h2
  have hnotinj : ¬Function.Injective (fun i : Fin (Fintype.card V + 1) => seq i.val) :=
    fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hA (seq i.val) (hij ▸ hreach i.val j.val hlt)
  · exact hA (seq j.val) (hij.symm ▸ hreach j.val i.val hgt)

universe u in
/-- A finite digraph is acyclic iff it admits an injective strictly-decreasing topological rank
`rank : V → Fin |V|` along every arc (`u → v` implies `rank v < rank u`). -/
theorem exists_topoRank_of_isAcyclic {V : Type u} [Fintype V] {D : Digraph V}
    (hA : IsAcyclic D) :
    ∃ rank : V → Fin (Fintype.card V), Function.Injective rank ∧
      ∀ u v : V, D.Adj u v → rank v < rank u := by
  classical
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] (G : Digraph W),
      Fintype.card W = n → IsAcyclic G →
      ∃ rank : W → Fin n, Function.Injective rank ∧
        ∀ u v : W, G.Adj u v → rank v < rank u from
    this (Fintype.card V) V D rfl hA
  intro n
  induction n with
  | zero =>
    intro W _ G hcard _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun u => isEmptyElim u, fun u => isEmptyElim u⟩
  | succ n ih =>
    intro W _ G hcard hAG
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨sink, hsink⟩ := exists_sink_of_isAcyclic hAG
    let W' := {w : W // w ≠ sink}
    have hcard' : Fintype.card W' = n := by
      have := Fintype.card_subtype_compl (p := (· = sink))
      simp only [Fintype.card_subtype_eq] at this
      dsimp only [W']
      rw [this, hcard]
      omega
    let G' : Digraph W' := ⟨fun a b => G.Adj a.1 b.1⟩
    have hAG' : IsAcyclic G' := by
      have hlift : ∀ {x y : W'}, Relation.TransGen G'.Adj x y →
          Relation.TransGen G.Adj x.1 y.1 := by
        intro x y h
        induction h with
        | single h1 => exact .single h1
        | tail _ h2 ih' => exact ih'.tail h2
      exact fun a ha => hAG a.1 (hlift ha)
    obtain ⟨rank', hinj', hdec'⟩ := ih W' G' hcard' hAG'
    let rank : W → Fin (n + 1) := fun w =>
      if h : w = sink then ⟨0, Nat.succ_pos n⟩
      else ⟨(rank' ⟨w, h⟩).val + 1, Nat.succ_lt_succ (rank' ⟨w, h⟩).isLt⟩
    refine ⟨rank, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = sink <;> by_cases hb : b = sink
      · exact ha.trans hb.symm
      · simp only [rank, ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val hab; simp at this
      · simp only [rank, ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val hab; simp at this
      · simp only [rank, ha, hb, ↓reduceDIte] at hab
        have hval := congrArg Fin.val hab
        simp only at hval
        have heq := hinj' (Fin.ext (by omega : (rank' ⟨a, ha⟩).val = (rank' ⟨b, hb⟩).val))
        exact congrArg Subtype.val heq
    · intro u v huv
      by_cases hu : u = sink
      · exact absurd (hu ▸ huv) (hsink v)
      · by_cases hv : v = sink
        · simp only [rank, hu, hv, ↓reduceDIte, Fin.lt_def]
          exact Nat.succ_pos _
        · simp only [rank, hu, hv, ↓reduceDIte, Fin.lt_def]
          exact Nat.succ_lt_succ (hdec' ⟨u, hu⟩ ⟨v, hv⟩ huv)

/-! ### Aracena–Fanchon–Montalva–Noual (2011) characterization (`lem:car`) -/

/-- Construct a surjective `BlockSchedule V` from any score function `score : V → ℕ` on a finite
type `V`, preserving all strict and non-strict order comparisons `score u ≤ score v`. -/
theorem exists_blockSchedule_of_score {V : Type*} [Finite V] (score : V → ℕ) :
    ∃ s : BlockSchedule V,
      (∀ u v : V, s.block u ≤ s.block v ↔ score u ≤ score v) ∧
      (∀ u v : V, s.block u = s.block v ↔ score u = score v) := by
  classical
  have := Fintype.ofFinite V
  let img : Finset ℕ := Finset.univ.image score
  let iso := img.orderIsoOfFin rfl
  let s : BlockSchedule V :=
    { numBlocks := img.card
      block := fun v => iso.symm ⟨score v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
      surjective := fun i => by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (iso i).2
        refine ⟨v, ?_⟩
        apply iso.injective
        simp only [OrderIso.apply_symm_apply]
        exact Subtype.ext hv }
  refine ⟨s, ?_, ?_⟩
  · intro u v
    constructor
    · intro h
      have h' := iso.monotone h
      simp only [s, OrderIso.apply_symm_apply] at h'
      exact h'
    · intro h
      have h' : (⟨score u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩ : {x // x ∈ img}) ≤
          ⟨score v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩ := h
      exact (iso.symm.le_iff_le).mpr h'
  · intro u v
    constructor
    · intro h
      have h' := congrArg (fun i => (iso i).val) h
      simp only [s, OrderIso.apply_symm_apply] at h'
      exact h'
    · intro h
      apply iso.injective
      simp only [s, OrderIso.apply_symm_apply]
      exact Subtype.ext h

/-- **Stronger SCC-refining form of `lem:car`**: if `D^R_lab` has no forbidden cycle, there exists
a block-sequential schedule `s` realizing `lab` whose blocks are EXACTLY the strongly connected
components of `D^R_lab` (in particular, any singleton SCC in `D^R_lab` forms a singleton block). -/
theorem exists_blockSchedule_scc_of_no_forbidden {V : Type*} [Finite V]
    {D : Digraph V} {lab : V → V → Bool}
    (hnf : ¬HasForbiddenCycle D lab) :
    ∃ s : BlockSchedule V,
      (∀ u v : V, D.Adj u v → updateLabel s u v = lab u v) ∧
      (∀ u v : V, s.block u = s.block v ↔ SameSCC (reverseDigraph D lab) u v) := by
  classical
  have := Fintype.ofFinite V
  let R := reverseDigraph D lab
  let setoid : Setoid V :=
    { r := SameSCC R
      iseqv :=
        { refl := fun u => ⟨.refl, .refl⟩
          symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
          trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨h1.trans h3, h4.trans h2⟩ } }
  let Q := Quotient setoid
  -- Condensation digraph on `Q`
  let GQ : Digraph Q :=
    ⟨fun a b => a ≠ b ∧ ∃ u v : V, Quotient.mk setoid u = a ∧ Quotient.mk setoid v = b ∧ R.Adj u v⟩
  have hlift : ∀ {x y : Q}, Relation.ReflTransGen GQ.Adj x y →
      ∀ u v : V, Quotient.mk setoid u = x → Quotient.mk setoid v = y →
        Relation.ReflTransGen R.Adj u v := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro u v hu hv
      have : SameSCC R u v := Quotient.exact (hu.trans hv.symm)
      exact this.1
    | @tail y z _ hyz ih =>
      intro u w hu hw
      obtain ⟨-, v1, v2, hv1, hv2, hv12⟩ := hyz
      have huv1 := ih u v1 hu hv1
      have hv2w : SameSCC R v2 w := Quotient.exact (hv2.trans hw.symm)
      exact (huv1.tail hv12).trans hv2w.1
  have hQacyc : IsAcyclic GQ := by
    intro a ha
    cases ha with
    | single h => exact h.1 rfl
    | @tail b _ h1 h2 =>
      obtain ⟨hab, u, v, hu, hv, huv⟩ := h2
      have hvu := hlift h1.to_reflTransGen v u hv hu
      have hscc : SameSCC R u v := ⟨.single huv, hvu⟩
      exact hab (hu.symm.trans ((Quotient.sound hscc).trans hv))
  have : Fintype Q := Quotient.fintype setoid
  obtain ⟨rank, hrank_inj, hrank_dec⟩ := exists_topoRank_of_isAcyclic hQacyc
  let score : V → ℕ := fun v => (rank (Quotient.mk setoid v)).val
  obtain ⟨s, hs_le, hs_eq⟩ := exists_blockSchedule_of_score score
  refine ⟨s, ?_, ?_⟩
  · intro u v huv
    cases hlab : lab u v with
    | true =>
      have hRuv : R.Adj u v := Or.inl ⟨huv, hlab⟩
      have hle : score v ≤ score u := by
        by_cases hq : Quotient.mk setoid u = Quotient.mk setoid v
        · simp [score, hq]
        · exact le_of_lt (hrank_dec _ _ ⟨hq, u, v, rfl, rfl, hRuv⟩)
      exact (updateLabel_eq_true_iff s u v).mpr ((hs_le v u).mpr hle)
    | false =>
      have hRvu : R.Adj v u := Or.inr ⟨huv, hlab⟩
      have hqne : Quotient.mk setoid v ≠ Quotient.mk setoid u := by
        intro hq
        have hscc : SameSCC R v u := Quotient.exact hq
        exact hnf ⟨v, u, huv, hlab, hscc.2⟩
      have hlt : score u < score v := hrank_dec _ _ ⟨hqne, v, u, rfl, rfl, hRvu⟩
      exact (updateLabel_eq_false_iff s u v).mpr
        (lt_of_le_of_ne ((hs_le u v).mpr hlt.le) (fun h => by
          have := (hs_eq u v).mp h; omega))
  · intro u v
    rw [hs_eq]
    constructor
    · intro h
      have hq : Quotient.mk setoid u = Quotient.mk setoid v :=
        hrank_inj (Fin.ext h)
      exact Quotient.exact hq
    · intro h
      have hq : Quotient.mk setoid u = Quotient.mk setoid v := Quotient.sound h
      simp [score, hq]

/-- **Lemma (`lem:car`, part 1 — Aracena et al. 2011)**: `(D, lab)` is an update digraph if and
only if its reverse digraph `D^R_lab` contains no forbidden cycle. -/
theorem lemma_car_updateDigraph {V : Type*} [Finite V] (D : Digraph V)
    (lab : V → V → Bool) :
    IsUpdateDigraph D lab ↔ ¬HasForbiddenCycle D lab := by
  constructor
  · rintro ⟨s, hs⟩ ⟨u, v, hvu, hlab, hpath⟩
    have hmono : ∀ {a b : V}, Relation.ReflTransGen (reverseDigraph D lab).Adj a b →
        s.block b ≤ s.block a := by
      intro a b h
      induction h with
      | refl => exact le_rfl
      | @tail x y _ hxy ih =>
        have hstep : s.block y ≤ s.block x := by
          rcases hxy with ⟨hxy', hlab'⟩ | ⟨hyx', hlab'⟩
          · have := hs x y hxy'
            rw [hlab'] at this
            exact (updateLabel_eq_true_iff s x y).mp this
          · have := hs y x hyx'
            rw [hlab'] at this
            exact le_of_lt ((updateLabel_eq_false_iff s y x).mp this)
        exact hstep.trans ih
    have hle : s.block u ≤ s.block v := hmono hpath
    have hlt : s.block v < s.block u := by
      have := hs v u hvu
      rw [hlab] at this
      exact (updateLabel_eq_false_iff s v u).mp this
    exact not_lt_of_ge hle hlt
  · intro hnf
    obtain ⟨s, hs, -⟩ := exists_blockSchedule_scc_of_no_forbidden hnf
    exact ⟨s, hs⟩

/-- **Lemma (`lem:car`, part 2 — general digraphs with loops)**: `(D, lab)` is a sequential update
digraph iff every loop is labeled `⊕` and the loopless part of `D^R_lab` is acyclic. -/
theorem lemma_car_sequentialUpdateDigraph_general {V : Type*} [Finite V] (D : Digraph V)
    (lab : V → V → Bool) :
    IsSequentialUpdateDigraph D lab ↔
      (∀ v : V, D.Adj v v → lab v v = true) ∧
      IsAcyclic (Digraph.mk (fun u v => u ≠ v ∧ (reverseDigraph D lab).Adj u v)) := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨s, hseq, hs⟩
    refine ⟨fun v hvv => ?_, ?_⟩
    · have := hs v v hvv
      rw [updateLabel_self] at this
      exact this.symm
    · have hlt_of_adj : ∀ {a b : V}, a ≠ b → (reverseDigraph D lab).Adj a b →
          s.block b < s.block a := by
        intro a b hab hR
        rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hs a b h1; rw [h2] at this
          exact lt_of_le_of_ne ((updateLabel_eq_true_iff s a b).mp this)
            (fun heq => hab (hseq heq.symm))
        · have := hs b a h1; rw [h2] at this
          exact (updateLabel_eq_false_iff s b a).mp this
      intro u hu
      have hstrict : ∀ {a b : V},
          Relation.TransGen (fun x y => x ≠ y ∧ (reverseDigraph D lab).Adj x y) a b →
          s.block b < s.block a := by
        intro a b h
        induction h with
        | single hstep => exact hlt_of_adj hstep.1 hstep.2
        | tail _ hstep ih => exact (hlt_of_adj hstep.1 hstep.2).trans ih
      exact lt_irrefl _ (hstrict hu)
  · rintro ⟨hloops, hacyc⟩
    obtain ⟨rank, hrank_inj, hrank_dec⟩ := exists_topoRank_of_isAcyclic hacyc
    have hbij : Function.Bijective rank :=
      (Fintype.bijective_iff_injective_and_card rank).mpr ⟨hrank_inj, by simp⟩
    let s : BlockSchedule V :=
      { numBlocks := Fintype.card V
        block := rank
        surjective := hbij.2 }
    refine ⟨s, hrank_inj, fun u v huv => ?_⟩
    by_cases heq : u = v
    · subst heq
      rw [hloops u huv]
      exact updateLabel_self s u
    · cases hlab : lab u v with
      | true =>
        have hlt : rank v < rank u := hrank_dec u v ⟨heq, Or.inl ⟨huv, hlab⟩⟩
        exact (updateLabel_eq_true_iff s u v).mpr (le_of_lt hlt)
      | false =>
        have hlt : rank u < rank v :=
          hrank_dec v u ⟨Ne.symm heq, Or.inr ⟨huv, hlab⟩⟩
        exact (updateLabel_eq_false_iff s u v).mpr hlt

/-- **Lemma (`lem:car`, part 2 — Aracena et al. 2011, loopless digraphs)**: for a loopless
digraph `D`, `(D, lab)` is a sequential update digraph iff `D^R_lab` is acyclic. -/
theorem lemma_car_sequentialUpdateDigraph {V : Type*} [Finite V] (D : Digraph V)
    (hloopless : ∀ v : V, ¬D.Adj v v) (lab : V → V → Bool) :
    IsSequentialUpdateDigraph D lab ↔ IsAcyclic (reverseDigraph D lab) := by
  rw [lemma_car_sequentialUpdateDigraph_general]
  constructor
  · rintro ⟨-, hacyc⟩ u hu
    apply hacyc u
    have hneq : ∀ {a b : V}, (reverseDigraph D lab).Adj a b → a ≠ b := by
      intro a b hab heq
      subst heq
      rcases hab with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hloopless a h
    have hmono : ∀ {a b : V}, Relation.TransGen (reverseDigraph D lab).Adj a b →
        Relation.TransGen (fun x y => x ≠ y ∧ (reverseDigraph D lab).Adj x y) a b := by
      intro a b h
      induction h with
      | single hab => exact .single ⟨hneq hab, hab⟩
      | tail _ hab ih => exact ih.tail ⟨hneq hab, hab⟩
    exact hmono hu
  · intro hacyc
    have hdrop : ∀ {x y : V},
        Relation.TransGen (fun a b => a ≠ b ∧ (reverseDigraph D lab).Adj a b) x y →
        Relation.TransGen (reverseDigraph D lab).Adj x y := by
      intro x y h
      induction h with
      | single hab => exact .single hab.2
      | tail _ hab ih => exact ih.tail hab.2
    exact ⟨fun v hv => absurd hv (hloopless v), fun u hu => hacyc u (hdrop hu)⟩

/-- **Formalization note witness for `lem:car`**: on the 1-vertex digraph with a self-loop labeled
`⊕`, `(D, lab)` IS a sequential update digraph (the unique sequential schedule realizes it), yet
`D^R_lab` contains the self-loop `(0, 0)` and is therefore not literally acyclic. -/
theorem counterexample_car_sequential_loop :
    let D : Digraph (Fin 1) := ⟨fun _ _ => True⟩
    let lab : Fin 1 → Fin 1 → Bool := fun _ _ => true
    IsSequentialUpdateDigraph D lab ∧ ¬IsAcyclic (reverseDigraph D lab) := by
  refine ⟨?_, ?_⟩
  · refine ⟨BlockSchedule.parallel (Fin 1), fun a b _ => Subsingleton.elim a b, ?_⟩
    intro u v _
    exact updateLabel_parallel u v
  · intro hacyc
    exact hacyc 0 (.single (Or.inl ⟨trivial, rfl⟩))

end Papers.arxiv_2203_11361
