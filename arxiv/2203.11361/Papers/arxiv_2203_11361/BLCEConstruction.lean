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

public import Papers.arxiv_2203_11361.ScheduleTheorems
public import Papers.arxiv_2203_11361.ComplexityMembership
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Construction and Polynomial-Time Computability for `D^{ψ, k}`

Unified digraph construction `D^{ψ, k}` (`k ≥ 2`) for the polynomial-time many-one reduction from
`ExactThreeSAT` to `k-SLCE` and `k-BLCE`, together with its polynomial-time computability and
structural helper lemmas (`blceYesInst`, `blceNoInst`, `subPathArc_iff`,
`isKLabeling_of_potential`) used in `BLCEHardness.lean`.

## Main definitions

* `Papers.arxiv_2203_11361.blceNumVerts`, `subPathArc`, `blceAdj`, `blceReduction`:
  unified `D^{ψ, k}` digraph construction (`k = 2` is verbatim `D^ψ`).
* `Papers.arxiv_2203_11361.blceYesInst`, `blceNoInst`: fixed YES/NO boundary instances.

## Main results

* `Papers.arxiv_2203_11361.computableInPolyTime_blceReduction`: polynomial-time computability.
* `Papers.arxiv_2203_11361.blceYesInst_mem_kSLCE`, `blceNoInst_not_mem_kBLCE`:
  boundary correctness for empty and malformed formulas.
* `Papers.arxiv_2203_11361.isKLabeling_of_potential`: modulo-`k` vertex potential lemma.
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

/-! ### Unified `D^{ψ, k}` construction (`k ≥ 2`) -/

/-- Number of vertices in `D^{ψ, k}` for `n` variables and `m` clauses. -/
@[expose] def blceNumVerts (k n m : ℕ) : ℕ :=
  (2 + 4 * n + 7 * m) + (1 + 3 * n + 6 * m) * (k - 2)

/-- Directed path of length `d + 1` from `src` to `dst` using internal vertices
`base + e * d, …, base + e * d + (d - 1)` (reduces to `(src, dst)` when `d = 0`). -/
@[expose] def subPathArc (base e d src dst u v : ℕ) : Bool :=
  if d == 0 then (u == src) && (v == dst)
  else
    ((u == src) && (v == base + e * d)) ||
    (decide (base + e * d ≤ u) && decide (u + 1 < base + e * d + d) && (v == u + 1)) ||
    ((u == base + e * d + (d - 1)) && (v == dst))

/-- Adjacency predicate of `D^{ψ, k}` on vertex indices `u, v < blceNumVerts k n ψ.length`. -/
@[expose] def blceAdj (k n : ℕ) (ψ : CNF ℕ) (u v : ℕ) : Bool :=
  let m := ψ.length
  let base := 2 + 4 * n + 7 * m
  let d := k - 2
  let isXC : ℕ → Bool := fun w =>
    (List.range n).any (fun i => (w == 2 + 4 * i) || (w == 2 + 4 * i + 1)) ||
    (List.range m).any (fun j =>
      (List.range 4).any (fun p => w == 2 + 4 * n + 7 * j + p))
  -- Subdivided arc 0: `(a_1, a_k)`
  subPathArc base 0 d 0 1 u v ||
  -- Arcs `(v, a_1)` and `(a_k, v)` for `v ∈ X ∪ C`
  (isXC u && (v == 0)) ||
  ((u == 1) && isXC v) ||
  -- Variable gadgets
  (List.range n).any (fun i =>
    let xi := 2 + 4 * i
    let xbi := 2 + 4 * i + 1
    let ti := 2 + 4 * i + 2
    let fi := 2 + 4 * i + 3
    ((u == xi) && (v == ti)) ||
    ((u == xbi) && (v == fi)) ||
    subPathArc base (1 + 3 * i) d ti xbi u v ||
    subPathArc base (1 + 3 * i + 1) d ti fi u v ||
    subPathArc base (1 + 3 * i + 2) d fi xi u v) ||
  -- Clause gadgets and literal-variable connections
  (List.range m).any (fun j =>
    let c0 := 2 + 4 * n + 7 * j
    let c3 := 2 + 4 * n + 7 * j + 3
    let cl := ψ.getD j []
    ((u == c3) && (v == c0)) ||
    (List.range 3).any (fun p =>
      let cp := c0 + p
      let cp1 := c0 + p + 1
      let lp := c0 + 4 + p
      let lit := cl.getD p (0, true)
      let xIn := if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1
      let xOut := if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1
      ((u == cp) && (v == lp)) ||
      ((u == xIn) && (v == lp)) ||
      subPathArc base (1 + 3 * n + 6 * j + 2 * p) d lp cp1 u v ||
      subPathArc base (1 + 3 * n + 6 * j + 2 * p + 1) d lp xOut u v))

/-- Fixed YES instance for `k-SLCE` and `k-BLCE`: a directed `(k + 1)`-cycle. -/
@[expose] def blceYesInst (k : ℕ) : DigraphInstance :=
  { n := k + 1
    adj := fun i j => decide ((i.val + 1) % (k + 1) = j.val) }

/-- Fixed NO instance for `k-SLCE` and `k-BLCE` (`k ≥ 2`): 1-vertex empty digraph. -/
@[expose] def blceNoInst : DigraphInstance :=
  { n := 1, adj := fun _ _ => false }

/-- Unified polynomial-time reduction `ExactThreeSAT → k-SLCE / k-BLCE`. -/
@[expose] def blceReduction (k : ℕ) (φ : CNF ℕ) : DigraphInstance :=
  if !(φ.all fun c => c.length == 3) then blceNoInst
  else if φ.length == 0 then blceYesInst k
  else
    let ψ := CNF.compact φ
    let n := φ.vars.length
    let m := φ.length
    { n := blceNumVerts k n m
      adj := fun u v => blceAdj k n ψ u.val v.val }

theorem blceAdj_eq_true_iff (k n : ℕ) (ψ : CNF ℕ) (u v : ℕ) :
    blceAdj k n ψ u v = true ↔
      ((((subPathArc (2 + 4 * n + 7 * ψ.length) 0 (k - 2) 0 1 u v = true ∨
        (((∃ i < n, u = 2 + 4 * i ∨ u = 2 + 4 * i + 1) ∨
          (∃ j < ψ.length, ∃ p < 4, u = 2 + 4 * n + 7 * j + p)) ∧ v = 0)) ∨
        (u = 1 ∧ ((∃ i < n, v = 2 + 4 * i ∨ v = 2 + 4 * i + 1) ∨
          (∃ j < ψ.length, ∃ p < 4, v = 2 + 4 * n + 7 * j + p)))) ∨
        (∃ i < n,
          ((((u = 2 + 4 * i ∧ v = 2 + 4 * i + 2) ∨
            (u = 2 + 4 * i + 1 ∧ v = 2 + 4 * i + 3)) ∨
            subPathArc (2 + 4 * n + 7 * ψ.length) (1 + 3 * i) (k - 2)
              (2 + 4 * i + 2) (2 + 4 * i + 1) u v = true) ∨
            subPathArc (2 + 4 * n + 7 * ψ.length) (1 + 3 * i + 1) (k - 2)
              (2 + 4 * i + 2) (2 + 4 * i + 3) u v = true) ∨
            subPathArc (2 + 4 * n + 7 * ψ.length) (1 + 3 * i + 2) (k - 2)
              (2 + 4 * i + 3) (2 + 4 * i) u v = true)) ∨
        (∃ j < ψ.length,
          (u = 2 + 4 * n + 7 * j + 3 ∧ v = 2 + 4 * n + 7 * j) ∨
          ∃ p < 3,
            let lit := (ψ.getD j []).getD p (0, true)
            (((u = 2 + 4 * n + 7 * j + p ∧ v = 2 + 4 * n + 7 * j + 4 + p) ∨
              (u = (if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1) ∧
                v = 2 + 4 * n + 7 * j + 4 + p)) ∨
              subPathArc (2 + 4 * n + 7 * ψ.length) (1 + 3 * n + 6 * j + 2 * p) (k - 2)
                (2 + 4 * n + 7 * j + 4 + p) (2 + 4 * n + 7 * j + p + 1) u v = true) ∨
            subPathArc (2 + 4 * n + 7 * ψ.length) (1 + 3 * n + 6 * j + 2 * p + 1) (k - 2)
              (2 + 4 * n + 7 * j + 4 + p)
              (if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1) u v = true)) := by
  simp only [blceAdj, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq]

theorem blceReduction_of_not_valid (k : ℕ) {φ : CNF ℕ} (h : ¬∀ c ∈ φ, c.length = 3) :
    blceReduction k φ = blceNoInst := by
  have hb : (φ.all fun c => c.length == 3) = false := by
    rw [Bool.eq_false_iff]; intro ht
    exact h (by simpa [List.all_eq_true, beq_iff_eq] using ht)
  simp only [blceReduction, hb, Bool.not_false, ↓reduceIte]

theorem blceReduction_of_empty (k : ℕ) {φ : CNF ℕ} (hvalid : ∀ c ∈ φ, c.length = 3)
    (hempty : φ.length = 0) : blceReduction k φ = blceYesInst k := by
  have hvb : (φ.all fun c => c.length == 3) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hvalid
  have heb : (φ.length == 0) = true := beq_iff_eq.mpr hempty
  simp only [blceReduction, hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heb]

theorem blceReduction_of_valid_nonempty (k : ℕ) {φ : CNF ℕ} (hvalid : ∀ c ∈ φ, c.length = 3)
    (hne : φ.length ≠ 0) :
    blceReduction k φ =
      let ψ := CNF.compact φ
      let n := φ.vars.length
      let m := φ.length
      { n := blceNumVerts k n m
        adj := fun u v => blceAdj k n ψ u.val v.val } := by
  have hvb : (φ.all fun c => c.length == 3) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hvalid
  have heb : (φ.length == 0) = false := beq_false_of_ne hne
  simp only [blceReduction, hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heb]

theorem blceYesInst_mem_kSLCE {k : ℕ} (hk : 2 ≤ k) : blceYesInst k ∈ kSLCE k := by
  let D : Digraph (Fin (k + 1)) := toDigraph (blceYesInst k)
  have hSC : IsStronglyConnected D := by
    have hstep : ∀ (a : Fin (k + 1)) (r : ℕ),
        Relation.ReflTransGen D.Adj a ⟨(a.val + r) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
      intro a r
      induction r with
      | zero =>
        have h0 : (⟨(a.val + 0) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = a :=
          Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
        rw [h0]
      | succ r ih =>
        refine ih.tail ?_
        change decide ((((a.val + r) % (k + 1)) + 1) % (k + 1) =
          (a.val + (r + 1)) % (k + 1)) = true
        simp [Nat.mod_add_mod, Nat.add_assoc]
    intro u v
    let r := (v.val + (k + 1) - u.val) % (k + 1)
    have hmod : (u.val + r) % (k + 1) = v.val := by
      have hu := u.isLt; have hv := v.isLt
      by_cases hle : u.val ≤ v.val
      · have hr : r = v.val - u.val := by
          dsimp only [r]
          rw [show v.val + (k + 1) - u.val = (v.val - u.val) + (k + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hr, show u.val + (v.val - u.val) = v.val by omega, Nat.mod_eq_of_lt hv]
      · have hr : r = v.val + (k + 1) - u.val := Nat.mod_eq_of_lt (by omega)
        rw [hr, show u.val + (v.val + (k + 1) - u.val) = v.val + (k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    have h := hstep u r
    have hfin : (⟨(u.val + r) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = v :=
      Fin.ext hmod
    rwa [hfin] at h
  have hNT : IsNonTrivial D :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
      change decide ((0 + 1) % (k + 1) = 1) = true
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 1)]⟩
  let s : BlockSchedule (Fin (k + 1)) :=
    { numBlocks := k + 1
      block := fun i => ⟨k - i.val, by omega⟩
      surjective := fun b =>
        ⟨⟨k - b.val, by omega⟩, Fin.ext (by have := b.isLt; dsimp; omega)⟩ }
  have hseq : s.IsSequential := fun u v h => by
    have hv := congrArg Fin.val h; dsimp [s] at hv
    have := u.isLt; have := v.isLt; exact Fin.ext (by omega)
  refine ⟨s, hseq, ?_⟩
  change (limitCycleSet (applySchedule (conjunctiveFun (toDigraph (blceYesInst k))) s) k).Nonempty
  refine (prop_klab (toDigraph (blceYesInst k)) hSC hNT s (by omega)).mpr ?_
  change IsKLabeling D (updateLabel s) k
  -- Every simple cycle in a `(k + 1)`-cycle has length `k + 1` and `k` `⊕`-arcs.
  intro c ⟨hc, hnd⟩
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  have hadj_step : ∀ i : Fin c.length,
      (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)).val = (c[i].val + 1) % (k + 1) := by
    intro i
    have h := hc.2 i
    change decide ((c[i].val + 1) % (k + 1) =
      (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)).val) = true at h
    exact (decide_eq_true_eq.mp h).symm
  have htele : ∀ r ≤ c.length,
      (c[r % c.length]'(Nat.mod_lt _ hpos)).val = ((c[0]'hpos).val + r) % (k + 1) := by
    intro r
    induction r with
    | zero => intro _; simp [Nat.mod_eq_of_lt (c[0]'hpos).isLt]
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      let j : Fin c.length := ⟨r % c.length, Nat.mod_lt _ hpos⟩
      have hj := hadj_step j
      have hmod : (j.val + 1) % c.length = (r + 1) % c.length := by simp [j, Nat.mod_add_mod]
      have hcj : c[(j.val + 1) % c.length]'(Nat.mod_lt _ hpos) =
          c[(r + 1) % c.length]'(Nat.mod_lt _ hpos) := getElem_eq hmod
      have hcj0 : c[j] = c[r % c.length]'(Nat.mod_lt _ hpos) := rfl
      rw [← hcj, hj, hcj0, hprev, Nat.mod_add_mod, Nat.add_assoc]
  have hc_len : c.length = k + 1 := by
    have h0 := htele c.length le_rfl
    simp only [Nat.mod_self] at h0
    have hdvd : (k + 1) ∣ c.length := by
      have h1 : ((c[0]'hpos).val + c.length % (k + 1)) % (k + 1) = (c[0]'hpos).val := by
        rw [Nat.add_mod_mod]; exact h0.symm
      have ha := (c[0]'hpos).isLt
      have hb := Nat.mod_lt c.length (by omega : 0 < k + 1)
      set a := (c[0]'hpos).val
      set b := c.length % (k + 1)
      by_cases hsum : a + b < k + 1
      · rw [Nat.mod_eq_of_lt hsum] at h1; exact Nat.dvd_of_mod_eq_zero (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        exact Nat.dvd_of_mod_eq_zero (by omega)
    have hle : c.length ≤ k + 1 := by
      have := List.Nodup.length_le_card hnd
      simpa using this
    exact le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  -- Since `c` is a `Nodup` list of length `k + 1` in `Fin (k + 1)`, every `v` appears once.
  have hmem_all : ∀ v : Fin (k + 1), v ∈ c := by
    have hcard : c.toFinset.card = Fintype.card (Fin (k + 1)) := by
      rw [List.toFinset_card_of_nodup hnd, hc_len, Fintype.card_fin]
    have htop : c.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro v
    exact List.mem_toFinset.mp (htop ▸ Finset.mem_univ v)
  -- Exactly one index `i` has `c[i] = ⟨k, _⟩` (the unique `⊖`-arc), so `posArcCount = k`.
  have hcnt : posArcCount (updateLabel s) c = k := by
    have hlab_iff : ∀ i : Fin c.length,
        updateLabel s c[i] (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)) =
          decide (c[i].val ≠ k) := by
      intro i
      have hsucc := hadj_step i
      refine updateLabel_eq_decide s _ _ ?_
      change (s.block _).val ≤ (s.block _).val ↔ _
      dsimp only [s]
      rw [hsucc]
      have hi := c[i].isLt
      by_cases hik : c[i].val = k
      · simp only [hik, Nat.mod_self, Nat.sub_self, ne_eq, not_true_eq_false, iff_false]
        omega
      · have hlt : c[i].val + 1 < k + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        simp only [hik, ne_eq, not_false_eq_true, iff_true]
        omega
    have hcnt' : posArcCount (updateLabel s) c =
        (List.finRange c.length).countP (fun i => decide (c[i].val ≠ k)) :=
      posArcCount_eq_countP_of_eq _ hlab_iff
    rw [hcnt']
    have hbij : (List.finRange c.length).countP (fun i => decide (c[i].val ≠ k)) =
        c.countP (fun v => decide (v.val ≠ k)) := by
      have hmap : c = (List.finRange c.length).map (fun i => c[i]) := by
        apply List.ext_getElem <;> simp
      conv_rhs => rw [hmap, List.countP_map]
      rfl
    rw [hbij]
    have hperm : c.Perm (List.finRange (k + 1)) := by
      refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun v => ?_
      simp [hmem_all v]
    rw [hperm.countP_eq]
    have hsplit : List.finRange (k + 1) =
        (List.finRange k).map (fun i => ⟨i.val, by omega⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_finRange] at hi1
        rw [List.getElem_finRange]
        by_cases hit : i < k
        · rw [List.getElem_append_left (by simp [hit]), List.getElem_map, List.getElem_finRange]
          rfl
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, show i - k = 0 by omega,
            List.getElem_singleton]
          apply Fin.ext; dsimp; omega
    rw [hsplit, List.countP_append, List.countP_map, List.countP_singleton]
    have hleft : (List.finRange k).countP
        ((fun v : Fin (k + 1) => decide (v.val ≠ k)) ∘ fun i => ⟨i.val, by omega⟩) = k := by
      have hall : ∀ i ∈ List.finRange k,
          ((fun v : Fin (k + 1) => decide (v.val ≠ k)) ∘
            fun i => ⟨i.val, by omega⟩) i = true := by
        intro i _; simp only [Function.comp_def, decide_eq_true_eq]; exact Nat.ne_of_lt i.isLt
      rw [List.countP_eq_length.mpr hall, List.length_finRange]
    rw [hleft]; simp
  rw [hcnt]

theorem blceNoInst_not_mem_kBLCE {k : ℕ} (hk : 2 ≤ k) : blceNoInst ∉ kBLCE k := by
  rintro ⟨s, x, hx⟩
  obtain ⟨_, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx
  have h1 : ∀ y : Fin blceNoInst.n → Bool, applySchedule (instanceConjunctiveFun blceNoInst) s y =
      fun _ => true := by
    intro y
    have := Classical.decRel (parallelDigraph (toDigraph blceNoInst) (updateLabel s)).Adj
    change applySchedule (conjunctiveFun (toDigraph blceNoInst)) s y = _
    rw [applySchedule_conjunctiveFun]
    funext v
    rw [conjunctiveFun_eq_true]
    intro u ⟨w, huw, _⟩
    exact absurd huw (by change ¬false = true; decide)
  have h2 : (applySchedule (instanceConjunctiveFun blceNoInst) s)^[k] x = fun _ => true := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + m = (m + 1) + 1 by omega, Function.iterate_succ_apply', h1]
  have hx_eq : x = fun _ => true := by rw [← hfk, h2]
  exact hmin 1 Nat.one_pos (by omega) (by rw [Function.iterate_one, hx_eq, h1])

/-! ### Polynomial-time computability of `blceReduction k` -/

theorem computableInPolyTime_blceReduction (k : ℕ) :
    ComputableInPolyTime (blceReduction k) encCNF encDigraph := by
  unfold blceReduction
  have hvalid : ComputableInPolyTime (fun φ : CNF ℕ => !(φ.all fun c => c.length == 3))
      encCNF encBool := by
    refine bool_not.comp (allWithInput id' ?_)
    exact unary_beq ((length_list (encPair encNat encBool)).comp (snd encCNF _)) (const 3)
  have hzero : ComputableInPolyTime (fun φ : CNF ℕ => φ.length == 0) encCNF encBool :=
    unary_beq (CNF.computableInPolyTime_length id') (const 0)
  have hψ : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    CNF.computableInPolyTime_vars_length id'
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length id'
  have hsub : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        subPathArc p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary)
        encUnary) encUnary) (encPair encUnary encUnary)) encBool := by
    unfold subPathArc
    let e1 := encPair encUnary encUnary
    let e2 := encPair e1 encUnary
    let e3 := encPair e2 encUnary
    let e4 := encPair e3 encUnary
    let eAll := encPair e4 (encPair encUnary encUnary)
    let p4 : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => p.1)
        eAll e4 := fst e4 (encPair encUnary encUnary)
    let p3 := (fst e3 encUnary).comp p4
    let p2 := (fst e2 encUnary).comp p3
    let p1 := (fst e1 encUnary).comp p2
    let pBase : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.1.1.1.1) eAll encUnary := (fst encUnary encUnary).comp p1
    let pE : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.1.1.1.2) eAll encUnary := (snd encUnary encUnary).comp p1
    let pD : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.1.1.2) eAll encUnary := (snd e1 encUnary).comp p2
    let pSrc : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.1.2) eAll encUnary := (snd e2 encUnary).comp p3
    let pDst : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.1.2) eAll encUnary := (snd e3 encUnary).comp p4
    let pU : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.2.1) eAll encUnary := (fst encUnary encUnary).comp (snd e4 (encPair encUnary encUnary))
    let pV : ComputableInPolyTime (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
        p.2.2) eAll encUnary := (snd encUnary encUnary).comp (snd e4 (encPair encUnary encUnary))
    let pBE := unary_add' pBase (unary_mul' pE pD)
    let c0 := bool_and' (unary_beq pU pSrc) (unary_beq pV pDst)
    let c1 := bool_and' (unary_beq pU pSrc) (unary_beq pV pBE)
    let c2 := bool_and'
      (bool_and' (unary_le' pBE pU) (unary_lt' (unary_add' pU (const 1)) (unary_add' pBE pD)))
      (unary_beq pV (unary_add' pU (const 1)))
    let c3 := bool_and' (unary_beq pU (unary_add' pBE (unary_sub' pD (const 1))))
      (unary_beq pV pDst)
    exact (unary_beq pD (const 0)).ite' c0 (bool_or' (bool_or' c1 c2) c3)
  have hV : ComputableInPolyTime
      (fun φ : CNF ℕ => blceNumVerts k φ.vars.length φ.length) encCNF encUnary := by
    unfold blceNumVerts
    exact unary_add'
      (unary_add' (unary_add' (const 2) (unary_mul' (const 4) hn)) (unary_mul' (const 7) hm))
      (unary_mul'
        (unary_add' (unary_add' (const 1) (unary_mul' (const 3) hn)) (unary_mul' (const 6) hm))
        (const (k - 2)))
  have hG : ComputableInPolyTime
      (fun φ : CNF ℕ => ({
        n := blceNumVerts k φ.vars.length φ.length
        adj := fun u v => blceAdj k φ.vars.length (CNF.compact φ) u.val v.val } : DigraphInstance))
      encCNF encDigraph := by
    refine computableInPolyTime_encDigraph_mk hV ?_
    unfold blceAdj
    let eUV := encPair (encPair encCNF encUnary) encUnary
    let pφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1) eUV encCNF :=
      (fst encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
    let pU : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2) eUV encUnary :=
      (snd encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
    let pV : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2) eUV encUnary :=
      snd (encPair encCNF encUnary) encUnary
    let hn' := hn.comp pφ
    let hm' := hm.comp pφ
    let hψ' := hψ.comp pφ
    let hbase : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ => 2 + 4 * p.1.1.vars.length + 7 * p.1.1.length) eUV encUnary :=
      unary_add' (unary_add' (const 2) (unary_mul' (const 4) hn')) (unary_mul' (const 7) hm')
    have hisXC : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
          (List.range p.1.1.1.vars.length).any (fun i =>
            (p.2 == 2 + 4 * i) || (p.2 == 2 + 4 * i + 1)) ||
          (List.range p.1.1.1.length).any (fun j =>
            (List.range 4).any (fun q => p.2 == 2 + 4 * p.1.1.1.vars.length + 7 * j + q)))
        (encPair eUV encUnary) encBool := by
      have ha : ComputableInPolyTime
          (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
            (List.range p.1.1.1.vars.length).any fun i =>
              (p.2 == 2 + 4 * i) || (p.2 == 2 + 4 * i + 1))
          (encPair eUV encUnary) encBool := by
        refine anyWithInput (range.comp (hn'.comp (fst eUV encUnary))) ?_
        let qW := (snd eUV encUnary).comp (fst (encPair eUV encUnary) encUnary)
        let qI := snd (encPair eUV encUnary) encUnary
        exact bool_or' (unary_beq qW (unary_add' (const 2) (unary_mul' (const 4) qI)))
          (unary_beq qW
            (unary_add' (unary_add' (const 2) (unary_mul' (const 4) qI)) (const 1)))
      have hb : ComputableInPolyTime
          (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
            (List.range p.1.1.1.length).any fun j =>
              (List.range 4).any fun q => p.2 == 2 + 4 * p.1.1.1.vars.length + 7 * j + q)
          (encPair eUV encUnary) encBool := by
        refine anyWithInput (range.comp (hm'.comp (fst eUV encUnary))) ?_
        let eJ := encPair (encPair eUV encUnary) encUnary
        refine anyWithInput (range.comp (const 4)) ?_
        let rJ := fst eJ encUnary
        let rQ := snd eJ encUnary
        let rP := (fst eUV encUnary).comp (fst (encPair eUV encUnary) encUnary |>.comp rJ)
        let rW := (snd eUV encUnary).comp (fst (encPair eUV encUnary) encUnary |>.comp rJ)
        let rJidx := (snd (encPair eUV encUnary) encUnary).comp rJ
        let rN := hn'.comp rP
        exact unary_beq rW
          (unary_add' (unary_add' (unary_add' (const 2) (unary_mul' (const 4) rN))
            (unary_mul' (const 7) rJidx)) rQ)
      exact bool_or' ha hb
    have hsub0 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length) 0 (k - 2) 0 1 p.1.2 p.2)
        eUV encBool :=
      hsub.comp ((((((hbase.prod (const 0)).prod (const (k - 2))).prod (const 0)).prod
        (const 1))).prod (pU.prod pV))
    have hxc1 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (((List.range p.1.1.vars.length).any fun i =>
              (p.1.2 == 2 + 4 * i) || (p.1.2 == 2 + 4 * i + 1)) ||
            (List.range p.1.1.length).any fun j =>
              (List.range 4).any fun q =>
                p.1.2 == 2 + 4 * p.1.1.vars.length + 7 * j + q) && (p.2 == 0))
        eUV encBool :=
      bool_and' (hisXC.comp (id'.prod pU)) (unary_beq pV (const 0))
    have hxc2 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (p.1.2 == 1) &&
          (((List.range p.1.1.vars.length).any fun i =>
              (p.2 == 2 + 4 * i) || (p.2 == 2 + 4 * i + 1)) ||
            (List.range p.1.1.length).any fun j =>
              (List.range 4).any fun q =>
                p.2 == 2 + 4 * p.1.1.vars.length + 7 * j + q))
        eUV encBool :=
      bool_and' (unary_beq pU (const 1)) (hisXC.comp (id'.prod pV))
    have hvar : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (List.range p.1.1.vars.length).any fun i =>
            let xi := 2 + 4 * i
            let xbi := 2 + 4 * i + 1
            let ti := 2 + 4 * i + 2
            let fi := 2 + 4 * i + 3
            ((p.1.2 == xi) && (p.2 == ti)) ||
            ((p.1.2 == xbi) && (p.2 == fi)) ||
            subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length) (1 + 3 * i) (k - 2)
              ti xbi p.1.2 p.2 ||
            subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length) (1 + 3 * i + 1) (k - 2)
              ti fi p.1.2 p.2 ||
            subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length) (1 + 3 * i + 2) (k - 2)
              fi xi p.1.2 p.2)
        eUV encBool := by
      refine anyWithInput (range.comp hn') ?_
      let qP := fst eUV encUnary
      let qI := snd eUV encUnary
      let qB := hbase.comp qP
      let qU := pU.comp qP
      let qV := pV.comp qP
      let qXi := unary_add' (const 2) (unary_mul' (const 4) qI)
      let qXbi := unary_add' qXi (const 1)
      let qTi := unary_add' qXi (const 2)
      let qFi := unary_add' qXi (const 3)
      let qE0 := unary_add' (const 1) (unary_mul' (const 3) qI)
      let qE1 := unary_add' qE0 (const 1)
      let qE2 := unary_add' qE0 (const 2)
      let a1 := bool_and' (unary_beq qU qXi) (unary_beq qV qTi)
      let a2 := bool_and' (unary_beq qU qXbi) (unary_beq qV qFi)
      let a3 := hsub.comp ((((((qB.prod qE0).prod (const (k - 2))).prod qTi).prod qXbi)).prod
        (qU.prod qV))
      let a4 := hsub.comp ((((((qB.prod qE1).prod (const (k - 2))).prod qTi).prod qFi)).prod
        (qU.prod qV))
      let a5 := hsub.comp ((((((qB.prod qE2).prod (const (k - 2))).prod qFi).prod qXi)).prod
        (qU.prod qV))
      exact bool_or' (bool_or' (bool_or' (bool_or' a1 a2) a3) a4) a5
    have hcl : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (List.range (CNF.compact p.1.1).length).any fun j =>
            let c0 := 2 + 4 * p.1.1.vars.length + 7 * j
            let c3 := 2 + 4 * p.1.1.vars.length + 7 * j + 3
            let cl := (CNF.compact p.1.1).getD j []
            ((p.1.2 == c3) && (p.2 == c0)) ||
            (List.range 3).any fun q =>
              let cp := c0 + q
              let cp1 := c0 + q + 1
              let lp := c0 + 4 + q
              let lit := cl.getD q (0, true)
              let xIn := if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1
              let xOut := if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1
              ((p.1.2 == cp) && (p.2 == lp)) ||
              ((p.1.2 == xIn) && (p.2 == lp)) ||
              subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length)
                (1 + 3 * p.1.1.vars.length + 6 * j + 2 * q) (k - 2) lp cp1 p.1.2 p.2 ||
              subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length)
                (1 + 3 * p.1.1.vars.length + 6 * j + 2 * q + 1) (k - 2) lp xOut p.1.2 p.2)
        eUV encBool := by
      refine anyWithInput (range.comp (CNF.computableInPolyTime_length hψ')) ?_
      let eJ := encPair eUV encUnary
      let qP := fst eUV encUnary
      let qJ := snd eUV encUnary
      let qN := hn'.comp qP
      let qC0 := unary_add' (unary_add' (const 2) (unary_mul' (const 4) qN))
        (unary_mul' (const 7) qJ)
      let qC3 := unary_add' qC0 (const 3)
      let qU := pU.comp qP
      let qV := pV.comp qP
      have hback : ComputableInPolyTime
          (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
            (p.1.1.2 == 2 + 4 * p.1.1.1.vars.length + 7 * p.2 + 3) &&
            (p.1.2 == 2 + 4 * p.1.1.1.vars.length + 7 * p.2)) eJ encBool :=
        bool_and' (unary_beq qU qC3) (unary_beq qV qC0)
      have hlit : ComputableInPolyTime
          (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
            (List.range 3).any fun q =>
              let c0 := 2 + 4 * p.1.1.1.vars.length + 7 * p.2
              let cp := c0 + q
              let cp1 := c0 + q + 1
              let lp := c0 + 4 + q
              let lit := ((CNF.compact p.1.1.1).getD p.2 []).getD q (0, true)
              let xIn := if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1
              let xOut := if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1
              ((p.1.1.2 == cp) && (p.1.2 == lp)) ||
              ((p.1.1.2 == xIn) && (p.1.2 == lp)) ||
              subPathArc (2 + 4 * p.1.1.1.vars.length + 7 * p.1.1.1.length)
                (1 + 3 * p.1.1.1.vars.length + 6 * p.2 + 2 * q) (k - 2) lp cp1 p.1.1.2 p.1.2 ||
              subPathArc (2 + 4 * p.1.1.1.vars.length + 7 * p.1.1.1.length)
                (1 + 3 * p.1.1.1.vars.length + 6 * p.2 + 2 * q + 1) (k - 2) lp xOut
                p.1.1.2 p.1.2) eJ encBool := by
        refine anyWithInput (range.comp (const 3)) ?_
        let rJ := fst eJ encUnary
        let rQ := snd eJ encUnary
        let rP := qP.comp rJ
        let rJidx := qJ.comp rJ
        let rN := hn'.comp rP
        let rB := hbase.comp rP
        let rU := pU.comp rP
        let rV := pV.comp rP
        let rC0 := qC0.comp rJ
        let rCp := unary_add' rC0 rQ
        let rCp1 := unary_add' rCp (const 1)
        let rLp := unary_add' (unary_add' rC0 (const 4)) rQ
        let rCl := listGetDWithInput (hψ'.comp rP) rJidx []
        let rLit := listGetDWithInput rCl rQ (0, true)
        let rL1 := (fst encUnary encBool).comp rLit
        let rL2 := (snd encUnary encBool).comp rLit
        let rBaseX := unary_add' (const 2) (unary_mul' (const 4) rL1)
        let rXIn := rL2.ite' rBaseX (unary_add' rBaseX (const 1))
        let rXOut := rL2.ite' (unary_add' rBaseX (const 1)) rBaseX
        let rE0 := unary_add'
          (unary_add' (unary_add' (const 1) (unary_mul' (const 3) rN))
            (unary_mul' (const 6) rJidx))
          (unary_mul' (const 2) rQ)
        let rE1 := unary_add' rE0 (const 1)
        let b1 := bool_and' (unary_beq rU rCp) (unary_beq rV rLp)
        let b2 := bool_and' (unary_beq rU rXIn) (unary_beq rV rLp)
        let b3 := hsub.comp ((((((rB.prod rE0).prod (const (k - 2))).prod rLp).prod rCp1)).prod
          (rU.prod rV))
        let b4 := hsub.comp ((((((rB.prod rE1).prod (const (k - 2))).prod rLp).prod rXOut)).prod
          (rU.prod rV))
        exact bool_or' (bool_or' (bool_or' b1 b2) b3) b4
      exact bool_or' hback hlit
    have hψ_len_eq : ∀ p : (CNF ℕ × ℕ) × ℕ,
        (CNF.compact p.1.1).length = p.1.1.length := fun p => CNF.length_compact p.1.1
    have hcl' : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (List.range p.1.1.length).any fun j =>
            let c0 := 2 + 4 * p.1.1.vars.length + 7 * j
            let c3 := 2 + 4 * p.1.1.vars.length + 7 * j + 3
            let cl := (CNF.compact p.1.1).getD j []
            ((p.1.2 == c3) && (p.2 == c0)) ||
            (List.range 3).any fun q =>
              let cp := c0 + q
              let cp1 := c0 + q + 1
              let lp := c0 + 4 + q
              let lit := cl.getD q (0, true)
              let xIn := if lit.2 then 2 + 4 * lit.1 else 2 + 4 * lit.1 + 1
              let xOut := if lit.2 then 2 + 4 * lit.1 + 1 else 2 + 4 * lit.1
              ((p.1.2 == cp) && (p.2 == lp)) ||
              ((p.1.2 == xIn) && (p.2 == lp)) ||
              subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length)
                (1 + 3 * p.1.1.vars.length + 6 * j + 2 * q) (k - 2) lp cp1 p.1.2 p.2 ||
              subPathArc (2 + 4 * p.1.1.vars.length + 7 * p.1.1.length)
                (1 + 3 * p.1.1.vars.length + 6 * j + 2 * q + 1) (k - 2) lp xOut p.1.2 p.2)
        eUV encBool := by
      simpa only [hψ_len_eq] using hcl
    have hcomb := bool_or' (bool_or' (bool_or' (bool_or' hsub0 hxc1) hxc2) hvar) hcl'
    simpa only [hψ_len_eq] using hcomb
  exact hvalid.ite' (const blceNoInst) (hzero.ite' (const (blceYesInst k)) hG)

/-! ### Structural helper lemmas for `D^{ψ, k}` -/

/-- Exact characterization of `subPathArc`: a path of length `d + 1` from `src` to `dst`. -/
theorem subPathArc_iff {base e d src dst u v : ℕ} :
    subPathArc base e d src dst u v = true ↔
      (d = 0 ∧ u = src ∧ v = dst) ∨
      (0 < d ∧ ((u = src ∧ v = base + e * d) ∨
        (base + e * d ≤ u ∧ u + 1 < base + e * d + d ∧ v = u + 1) ∨
        (u = base + e * d + (d - 1) ∧ v = dst))) := by
  unfold subPathArc
  cases d with
  | zero => simp
  | succ d' =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, false_and, false_or, ↓reduceIte,
      Nat.succ_pos, true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    tauto

/-- A modulo-`k` vertex potential `h : V → Fin k` forces `IsKLabeling D lab k`. -/
theorem isKLabeling_of_potential {V : Type*} {D : Digraph V} {lab : V → V → Bool}
    {k : ℕ} (hk : 0 < k) (h : V → Fin k)
    (harc : ∀ u v : V, D.Adj u v → (h v).val = ((h u).val + if lab u v then 1 else 0) % k) :
    IsKLabeling D lab k := by
  intro c ⟨hc, _⟩
  have hpos : 0 < c.length := List.length_pos_of_ne_nil hc.1
  have htele : ∀ t ≤ c.length,
      (h (c[t % c.length]'(Nat.mod_lt _ hpos))).val =
        ((h (c[0]'hpos)).val + (List.finRange t).countP (fun i =>
          lab (c[i.val % c.length]'(Nat.mod_lt _ hpos))
            (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos)))) % k := by
    intro t
    induction t with
    | zero =>
      intro _; simp only [Nat.zero_mod, List.finRange_zero, List.countP_nil, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (h _).isLt).symm
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let j : Fin c.length := ⟨t % c.length, Nat.mod_lt _ hpos⟩
      have hadj := hc.2 j
      have hmod : (j.val + 1) % c.length = (t + 1) % c.length := by simp [j, Nat.mod_add_mod]
      have hadj' : D.Adj (c[t % c.length]'(Nat.mod_lt _ hpos))
          (c[(t + 1) % c.length]'(Nat.mod_lt _ hpos)) := by
        simp only [Fin.getElem_fin] at hadj
        exact (congrArg (D.Adj _) (getElem_eq hmod)).mp hadj
      rw [harc _ _ hadj', hprev, Nat.mod_add_mod]
      have hfr : List.finRange (t + 1) =
          (List.finRange t).map (fun i => ⟨i.val, by omega⟩) ++ [⟨t, Nat.lt_succ_self t⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_finRange] at hi1
          rw [List.getElem_finRange]
          by_cases hit : i < t
          · rw [List.getElem_append_left (by simp [hit]), List.getElem_map, List.getElem_finRange]
            rfl
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, show i - t = 0 by omega,
              List.getElem_singleton]
            apply Fin.ext; dsimp; omega
      rw [hfr, List.countP_append, List.countP_map, List.countP_singleton]
      congr 1
      have hcomp : (List.finRange t).countP ((fun i : Fin (t + 1) =>
          lab (c[i.val % c.length]'(Nat.mod_lt _ hpos))
            (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) ∘ fun i => ⟨i.val, by omega⟩) =
          (List.finRange t).countP (fun i =>
            lab (c[i.val % c.length]'(Nat.mod_lt _ hpos))
              (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) := rfl
      rw [hcomp]
      cases lab _ _ <;> simp [Nat.add_assoc]
  have hfull := htele c.length le_rfl
  simp only [Nat.mod_self] at hfull
  have hcnt_eq : (List.finRange c.length).countP (fun i =>
      lab (c[i.val % c.length]'(Nat.mod_lt _ hpos))
        (c[(i.val + 1) % c.length]'(Nat.mod_lt _ hpos))) = posArcCount lab c :=
    (posArcCount_eq_countP_of_eq _ fun ⟨i, hi⟩ => by
      simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hi]).symm
  rw [hcnt_eq] at hfull
  have ha_lt : (h (c[0]'hpos)).val < k := (h _).isLt
  have h1 : ((h (c[0]'hpos)).val + posArcCount lab c % k) % k = (h (c[0]'hpos)).val := by
    rw [Nat.add_mod_mod]; exact hfull.symm
  have h2 := Nat.mod_lt (posArcCount lab c) hk
  set a := (h (c[0]'hpos)).val
  set b := posArcCount lab c % k
  by_cases hsum : a + b < k
  · rw [Nat.mod_eq_of_lt hsum] at h1; exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact Nat.dvd_of_mod_eq_zero (by omega)

end Papers.arxiv_2203_11361
