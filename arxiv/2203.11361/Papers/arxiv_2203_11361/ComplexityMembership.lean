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

public import Papers.arxiv_2203_11361.BlockSequential
public import Papers.arxiv_2203_11361.PolyTimeDigraph
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# P and NP Membership Results

Polynomial-time decision procedures and NP verifiers for `arXiv:2203.11361`:

## Main definitions

* `Papers.arxiv_2203_11361.decidePLCEStronglyConnected`, `checkUpdateDigraph`,
  `checkSequentialUpdateDigraph`, `checkXinPhiK`, `parallelDigraphInstance`.

## Main results

* `Papers.arxiv_2203_11361.thm_PLCE_s_P`: Theorem `thm:PLCE_s_P` (`PLCE` and `k-PLCE` on
  strongly connected digraphs are in `P`).
* `Papers.arxiv_2203_11361.prop_power_of_prime_mem_P`: `k-PLCE` is in `P` for every prime power.
* `Papers.arxiv_2203_11361.lemma_car_polyTime`: polynomial-time test for Lemma `lem:car`.
* `Papers.arxiv_2203_11361.lemma_xinPhiK_polyTime`: Lemma `lem:xinPhiK`.
* `Papers.arxiv_2203_11361.lemma_NP`: Lemma `lem:NP` (`PLCE`, `BLCE`, `SLCE`, `k-PLCE`,
  `k-BLCE`, `k-SLCE` are in `NP`).
-/

public section

namespace Papers.arxiv_2203_11361

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem `thm:PLCE_s_P` and prime-power P membership -/

/-- Decider for `PLCE_stronglyConnected` (Theorem `thm:PLCE_s_P`). -/
@[expose] def decidePLCEStronglyConnected (x : DigraphInstance × ℕ) : Bool :=
  let G := x.1
  let k := x.2
  let A := adjacencyMatrix G.adj
  let R := reachMat G.n A
  decide (2 ≤ k) &&
  decide (1 ≤ G.n) &&
  ((List.range G.n).all fun i => (List.range G.n).all fun j => boolMatGet G.n R i j) &&
  ((List.range G.n).any fun i => (List.range G.n).any fun j => boolMatGet G.n A i j) &&
  (sccCyclicity G.n A R 0 % k == 0)

theorem decidePLCEStronglyConnected_eq_true_iff (x : DigraphInstance × ℕ) :
    decidePLCEStronglyConnected x = true ↔ x ∈ PLCE_stronglyConnected := by
  rcases x with ⟨G, k⟩
  simp only [decidePLCEStronglyConnected, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hk2, hn1⟩, hsc⟩, ⟨i, hi, j, hj, hij⟩⟩, hmod⟩
    have hSC : IsStronglyConnected (toDigraph G) := fun a b =>
      (boolMatGet_reachMat G a b).mp (hsc a.val a.isLt b.val b.isLt)
    have hNT : IsNonTrivial (toDigraph G) := ⟨⟨i, hi⟩, ⟨j, hj⟩,
      (boolMatGet_adjacencyMatrix G.adj ⟨i, hi⟩ ⟨j, hj⟩).symm.trans hij⟩
    have htr0 : Relation.TransGen (toDigraph G).Adj ⟨0, hn1⟩ ⟨0, hn1⟩ := by
      obtain ⟨u, v, huv⟩ := hNT
      exact Relation.TransGen.trans_left
        (Relation.TransGen.trans_right (hSC ⟨0, hn1⟩ u) (Relation.TransGen.head' huv (hSC v u)))
        (hSC u ⟨0, hn1⟩)
    have hcyc_eq : sccCyclicity G.n (adjacencyMatrix G.adj)
        (reachMat G.n (adjacencyMatrix G.adj)) 0 = cyclicity (toDigraph G) Set.univ := by
      have h := sccCyclicity_eq G ⟨0, hn1⟩ htr0
      have hset : {v | SameSCC (toDigraph G) ⟨0, hn1⟩ v} = Set.univ :=
        Set.ext fun w => ⟨fun _ => trivial, fun _ => ⟨hSC _ _, hSC _ _⟩⟩
      rwa [hset] at h
    have hkdvd : k ∣ cyclicity (toDigraph G) Set.univ := by
      rw [← hcyc_eq]; exact Nat.dvd_of_mod_eq_zero hmod
    exact ⟨fun a b => hSC a b, hk2, (lemma_plce (toDigraph G) hSC hNT (by omega)).mpr hkdvd⟩
  · rintro ⟨hSC_raw, hk2, hne⟩
    have hSC : IsStronglyConnected (toDigraph G) := fun a b => hSC_raw a b
    have hNT : IsNonTrivial (toDigraph G) := by
      by_contra hno
      rw [not_isNonTrivial_iff] at hno
      obtain ⟨x, hx⟩ := hne
      obtain ⟨_, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx
      have h1 : instanceConjunctiveFun G x = fun _ => true := by
        funext v; rw [instanceConjunctiveFun_apply, conjunctiveFun_eq_true]
        intro u huv; exact absurd huv (hno u v)
      have hconst : ∀ t ≥ 1, (instanceConjunctiveFun G)^[t] x = fun _ => true := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt
          · simpa using h1
          · rw [Function.iterate_succ_apply', ih (by omega)]
            exact conjunctiveFun_all_true (toDigraph G)
      have hx_true : x = fun _ => true := by rw [← hfk]; exact hconst k (by omega)
      exact hmin 1 Nat.one_pos (by omega) (by
        rw [Function.iterate_one, hx_true]
        exact conjunctiveFun_all_true (toDigraph G))
    obtain ⟨u, v, huv⟩ := hNT
    have hn1 : 1 ≤ G.n := Fin.pos u
    have htr0 : Relation.TransGen (toDigraph G).Adj ⟨0, hn1⟩ ⟨0, hn1⟩ :=
      Relation.TransGen.trans_left
        (Relation.TransGen.trans_right (hSC ⟨0, hn1⟩ u) (Relation.TransGen.head' huv (hSC v u)))
        (hSC u ⟨0, hn1⟩)
    have hcyc_eq : sccCyclicity G.n (adjacencyMatrix G.adj)
        (reachMat G.n (adjacencyMatrix G.adj)) 0 = cyclicity (toDigraph G) Set.univ := by
      have h := sccCyclicity_eq G ⟨0, hn1⟩ htr0
      have hset : {v | SameSCC (toDigraph G) ⟨0, hn1⟩ v} = Set.univ :=
        Set.ext fun w => ⟨fun _ => trivial, fun _ => ⟨hSC _ _, hSC _ _⟩⟩
      rwa [hset] at h
    have hkdvd : k ∣ cyclicity (toDigraph G) Set.univ :=
      (lemma_plce (toDigraph G) hSC ⟨u, v, huv⟩ (by omega)).mp hne
    refine ⟨⟨⟨⟨hk2, hn1⟩, fun i hi j hj =>
      (boolMatGet_reachMat G ⟨i, hi⟩ ⟨j, hj⟩).mpr (hSC _ _)⟩,
      ⟨u.val, u.isLt, v.val, v.isLt, by rw [boolMatGet_adjacencyMatrix]; exact huv⟩⟩, ?_⟩
    rw [hcyc_eq]
    exact Nat.mod_eq_zero_of_dvd hkdvd

/-- **Theorem (`thm:PLCE_s_P`)**: `PLCE` restricted to strongly connected conjunctive networks is in
`P`, and for every `k ≥ 2`, `k`-`PLCE` on strongly connected conjunctive networks is in `P`. -/
theorem thm_PLCE_s_P :
    PLCE_stronglyConnected ∈ P (encPair encDigraph encNat) ∧
      ∀ k : ℕ, kPLCE_stronglyConnected k ∈ P encDigraph := by
  have hdec : ComputableInPolyTime decidePLCEStronglyConnected
      (encPair encDigraph encNat) encBool := by
    unfold decidePLCEStronglyConnected
    have hn := computableInPolyTime_encDigraph_n.comp (fst encDigraph encNat)
    have hA := computableInPolyTime_encDigraph_matrix.comp (fst encDigraph encNat)
    have hR := computableInPolyTime_reachMat hn hA
    have hk := snd encDigraph encNat
    have hc1 : ComputableInPolyTime (fun x : DigraphInstance × ℕ => decide (2 ≤ x.2))
        (encPair encDigraph encNat) encBool := binary_le' (const 2) hk
    have hc2 : ComputableInPolyTime (fun x : DigraphInstance × ℕ => decide (1 ≤ x.1.n))
        (encPair encDigraph encNat) encBool := unary_le' (const 1) hn
    have hc3 : ComputableInPolyTime
        (fun x : DigraphInstance × ℕ =>
          (List.range x.1.n).all fun i => (List.range x.1.n).all fun j =>
            boolMatGet x.1.n (reachMat x.1.n (adjacencyMatrix x.1.adj)) i j)
        (encPair encDigraph encNat) encBool := by
      refine allWithInput (range.comp hn) ?_
      refine allWithInput (range.comp (hn.comp (fst _ _))) ?_
      exact computableInPolyTime_boolMatGet (hn.comp ((fst _ _).comp (fst _ _)))
        (hR.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
    have hc4 : ComputableInPolyTime
        (fun x : DigraphInstance × ℕ =>
          (List.range x.1.n).any fun i => (List.range x.1.n).any fun j =>
            boolMatGet x.1.n (adjacencyMatrix x.1.adj) i j)
        (encPair encDigraph encNat) encBool := by
      refine anyWithInput (range.comp hn) ?_
      refine anyWithInput (range.comp (hn.comp (fst _ _))) ?_
      exact computableInPolyTime_boolMatGet (hn.comp ((fst _ _).comp (fst _ _)))
        (hA.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
    have hc5 : ComputableInPolyTime
        (fun x : DigraphInstance × ℕ =>
          sccCyclicity x.1.n (adjacencyMatrix x.1.adj)
            (reachMat x.1.n (adjacencyMatrix x.1.adj)) 0 % x.2 == 0)
        (encPair encDigraph encNat) encBool :=
      ComputableInPolyTime.beq
        (binary_mod' (lemma_poly_cicli hn hA hR (const 0)) hk) (const 0)
    exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5
  refine ⟨⟨decidePLCEStronglyConnected, hdec, fun x =>
    (decidePLCEStronglyConnected_eq_true_iff x).symm⟩, fun k => ?_⟩
  rcases k with _ | _ | k'
  · -- `k = 0`: empty set
    refine ⟨fun _ => false, const false, fun G => ?_⟩
    rw [mem_kPLCE_stronglyConnected_iff, mem_kPLCE_iff]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨_, x, hx⟩
    exact absurd (mem_limitCycleSet_iff.mp hx).1 (by omega)
  · -- `k = 1`: `G ∈ StronglyConnected` (since all-`true` is always a fixed point!)
    have hsc_dec : ComputableInPolyTime
        (fun G : DigraphInstance =>
          (List.range G.n).all fun i => (List.range G.n).all fun j =>
            boolMatGet G.n (reachMat G.n (adjacencyMatrix G.adj)) i j)
        encDigraph encBool := by
      have hn := computableInPolyTime_encDigraph_n
      have hA := computableInPolyTime_encDigraph_matrix
      have hR := computableInPolyTime_reachMat hn hA
      refine allWithInput (range.comp hn) ?_
      refine allWithInput (range.comp (hn.comp (fst _ _))) ?_
      exact computableInPolyTime_boolMatGet (hn.comp ((fst _ _).comp (fst _ _)))
        (hR.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) (snd _ _)
    refine ⟨_, hsc_dec, fun G => ?_⟩
    rw [mem_kPLCE_stronglyConnected_iff, mem_kPLCE_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨hSC, _⟩ i hi j hj
      exact (boolMatGet_reachMat G ⟨i, hi⟩ ⟨j, hj⟩).mpr (hSC _ _)
    · intro h
      refine ⟨fun a b => (boolMatGet_reachMat G a b).mp (h a.val a.isLt b.val b.isLt),
        fun _ => true, mem_limitCycleSet_iff.mpr ⟨Nat.one_pos, ?_, fun r hr hrl => by omega⟩⟩
      rw [Function.iterate_one, instanceConjunctiveFun_eq, conjunctiveFun_all_true]
  · -- `k = k' + 2 ≥ 2`: evaluate `decidePLCEStronglyConnected (G, k' + 2)`
    refine ⟨fun G => decidePLCEStronglyConnected (G, k' + 2),
      hdec.comp (id'.prod (const (k' + 2))), fun G => ?_⟩
    rw [decidePLCEStronglyConnected_eq_true_iff, mem_PLCE_stronglyConnected_iff, mem_PLCE_iff,
      mem_kPLCE_stronglyConnected_iff, mem_kPLCE_iff]
    exact ⟨fun ⟨hSC, hne⟩ => ⟨hSC, by omega, hne⟩, fun ⟨hSC, _, hne⟩ => ⟨hSC, hne⟩⟩

/-- **Prime-power `k-PLCE` is in `P`** (combining `prop:power_of_prime` and `lem:poly_cicli`). -/
theorem prop_power_of_prime_mem_P {k : ℕ} (hk : IsPrimePow k) :
    kPLCE k ∈ P encDigraph := by
  let dec : DigraphInstance → Bool := fun G =>
    let A := adjacencyMatrix G.adj
    let R := reachMat G.n A
    let Rp := reachMatPos G.n A
    (List.range G.n).any fun r => boolMatGet G.n Rp r r && (sccCyclicity G.n A R r % k == 0)
  have hdec : ComputableInPolyTime dec encDigraph encBool := by
    unfold dec
    have hn := computableInPolyTime_encDigraph_n
    have hA := computableInPolyTime_encDigraph_matrix
    have hR := computableInPolyTime_reachMat hn hA
    have hRp := computableInPolyTime_reachMatPos hn hA
    refine anyWithInput (range.comp hn) ?_
    have h1 := computableInPolyTime_boolMatGet (hn.comp (fst _ _)) (hRp.comp (fst _ _))
      (snd _ _) (snd _ _)
    have h2 := ComputableInPolyTime.beq
      (binary_mod' (lemma_poly_cicli (hn.comp (fst _ _)) (hA.comp (fst _ _))
        (hR.comp (fst _ _)) (snd _ _)) (const k)) (const 0)
    exact bool_and' h1 h2
  refine ⟨dec, hdec, fun G => ?_⟩
  rw [mem_kPLCE_iff, instanceConjunctiveFun_eq, prop_power_of_prime (toDigraph G) hk]
  simp only [dec, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨H, ⟨u, _, htr, hHeq⟩, hdvd⟩
    refine ⟨u.val, u.isLt, (boolMatGet_reachMatPos G u u).mpr htr, ?_⟩
    rw [sccCyclicity_eq G u htr, ← hHeq]
    exact Nat.mod_eq_zero_of_dvd hdvd
  · rintro ⟨r, hr, htr, hmod⟩
    have htr' := (boolMatGet_reachMatPos G ⟨r, hr⟩ ⟨r, hr⟩).mp htr
    refine ⟨{v | SameSCC (toDigraph G) ⟨r, hr⟩ v}, ⟨⟨r, hr⟩, ⟨.refl, .refl⟩, htr', rfl⟩, ?_⟩
    rw [← sccCyclicity_eq G ⟨r, hr⟩ htr']
    exact Nat.dvd_of_mod_eq_zero hmod

/-! ### Lemma `lem:car` polynomial-time test -/

/-- Reverse-digraph adjacency matrix `(D, L)^R`. -/
@[expose] def reverseMat (n : ℕ) (A L : List Bool) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v =>
    (boolMatGet n A u v && boolMatGet n L u v) ||
    (boolMatGet n A v u && !boolMatGet n L v u)

/-- Loopless reverse-digraph adjacency matrix. -/
@[expose] def looplessReverseMat (n : ℕ) (A L : List Bool) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v =>
    !(u == v) &&
    ((boolMatGet n A u v && boolMatGet n L u v) ||
     (boolMatGet n A v u && !boolMatGet n L v u))

/-- Polynomial-time tester for `IsUpdateDigraph` (`lem:car`, part 1). -/
@[expose] def checkUpdateDigraph (G : DigraphInstance) (L : List Bool) : Bool :=
  let A := adjacencyMatrix G.adj
  let R := reachMat G.n (reverseMat G.n A L)
  !((List.range G.n).any fun u => (List.range G.n).any fun v =>
    boolMatGet G.n A v u && !boolMatGet G.n L v u && boolMatGet G.n R v u)

/-- Polynomial-time tester for `IsSequentialUpdateDigraph` (`lem:car`, part 2). -/
@[expose] def checkSequentialUpdateDigraph (G : DigraphInstance) (L : List Bool) : Bool :=
  let A := adjacencyMatrix G.adj
  let Rp := reachMatPos G.n (looplessReverseMat G.n A L)
  ((List.range G.n).all fun v => !boolMatGet G.n A v v || boolMatGet G.n L v v) &&
  !((List.range G.n).any fun u => boolMatGet G.n Rp u u)

theorem checkUpdateDigraph_eq_true_iff (G : DigraphInstance) (L : List Bool) :
    checkUpdateDigraph G L = true ↔
      IsUpdateDigraph (toDigraph G) (fun u v => boolMatGet G.n L u.val v.val) := by
  let lab : Fin G.n → Fin G.n → Bool := fun u v => boolMatGet G.n L u.val v.val
  rw [lemma_car_updateDigraph (toDigraph G) lab]
  let Grev : DigraphInstance :=
    { n := G.n
      adj := fun u v =>
        (G.adj u v && lab u v) || (G.adj v u && !lab v u) }
  have hrev_mat : reverseMat G.n (adjacencyMatrix G.adj) L = adjacencyMatrix Grev.adj := by
    rw [adjacencyMatrix_eq_flatMap Grev.adj
      (fun u v => (boolMatGet G.n (adjacencyMatrix G.adj) u v && boolMatGet G.n L u v) ||
                  (boolMatGet G.n (adjacencyMatrix G.adj) v u && !boolMatGet G.n L v u))]
    · rfl
    · intro a b; simp only [Grev, lab, boolMatGet_adjacencyMatrix]
  have hrev_dig : toDigraph Grev = reverseDigraph (toDigraph G) lab := by
    ext u v
    change Grev.adj u v = true ↔ (G.adj u v = true ∧ lab u v = true) ∨
      (G.adj v u = true ∧ lab v u = false)
    simp [Grev]
  simp only [checkUpdateDigraph, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true]
  constructor
  · rintro h ⟨u, v, hvu, hlab, hpath⟩
    apply h
    refine ⟨u.val, u.isLt, v.val, v.isLt, ⟨?_, ?_⟩, ?_⟩
    · rw [boolMatGet_adjacencyMatrix]; exact hvu
    · exact Bool.eq_false_iff.mp hlab
    · rw [hrev_mat]
      exact (boolMatGet_reachMat Grev v u).mpr (hrev_dig ▸ hpath)
  · rintro hnf ⟨u, hu, v, hv, ⟨hvu, hlab⟩, hpath⟩
    apply hnf
    refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, Bool.eq_false_iff.mpr hlab, ?_⟩
    · exact (boolMatGet_adjacencyMatrix G.adj ⟨v, hv⟩ ⟨u, hu⟩).symm.trans hvu
    · rw [hrev_mat] at hpath
      exact hrev_dig ▸ (boolMatGet_reachMat Grev ⟨v, hv⟩ ⟨u, hu⟩).mp hpath

theorem checkSequentialUpdateDigraph_eq_true_iff (G : DigraphInstance) (L : List Bool) :
    checkSequentialUpdateDigraph G L = true ↔
      IsSequentialUpdateDigraph (toDigraph G) (fun u v => boolMatGet G.n L u.val v.val) := by
  let lab : Fin G.n → Fin G.n → Bool := fun u v => boolMatGet G.n L u.val v.val
  rw [lemma_car_sequentialUpdateDigraph_general (toDigraph G) lab]
  let Glr : DigraphInstance :=
    { n := G.n
      adj := fun u v => !(u.val == v.val) && ((G.adj u v && lab u v) || (G.adj v u && !lab v u)) }
  have hlr_mat : looplessReverseMat G.n (adjacencyMatrix G.adj) L = adjacencyMatrix Glr.adj := by
    rw [adjacencyMatrix_eq_flatMap Glr.adj
      (fun u v => !(u == v) &&
        ((boolMatGet G.n (adjacencyMatrix G.adj) u v && boolMatGet G.n L u v) ||
         (boolMatGet G.n (adjacencyMatrix G.adj) v u && !boolMatGet G.n L v u)))]
    · rfl
    · intro a b; simp only [Glr, lab, boolMatGet_adjacencyMatrix]
  have hlr_dig : toDigraph Glr =
      Digraph.mk (fun u v => u ≠ v ∧ (reverseDigraph (toDigraph G) lab).Adj u v) := by
    ext u v
    change Glr.adj u v = true ↔ u ≠ v ∧
      ((G.adj u v = true ∧ lab u v = true) ∨ (G.adj v u = true ∧ lab v u = false))
    simp [Glr, Fin.ext_iff]
  simp only [checkSequentialUpdateDigraph, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨hloops, hacyc⟩
    refine ⟨fun v hvv => ?_, fun u hu => ?_⟩
    · rcases hloops v.val v.isLt with hno | hyes
      · rw [boolMatGet_adjacencyMatrix] at hno
        exact absurd hvv hno
      · exact hyes
    · apply hacyc
      refine ⟨u.val, u.isLt, ?_⟩
      rw [hlr_mat]
      exact (boolMatGet_reachMatPos Glr u u).mpr (hlr_dig ▸ hu)
  · rintro ⟨hloops, hacyc⟩
    refine ⟨fun v hv => ?_, ?_⟩
    · cases hadj : G.adj ⟨v, hv⟩ ⟨v, hv⟩ with
      | false =>
        left
        rw [boolMatGet_adjacencyMatrix G.adj ⟨v, hv⟩ ⟨v, hv⟩, hadj]
        decide
      | true => right; exact hloops ⟨v, hv⟩ hadj
    · rintro ⟨u, hu, htr⟩
      rw [hlr_mat] at htr
      exact hacyc ⟨u, hu⟩ (hlr_dig ▸ (boolMatGet_reachMatPos Glr ⟨u, hu⟩ ⟨u, hu⟩).mp htr)

/-- **Lemma (`lem:car`, polynomial-time computability)**: testing whether a labeled digraph
`(G, L)` is an update digraph or a sequential update digraph takes polynomial time. -/
theorem lemma_car_polyTime :
    ComputableInPolyTime (fun p : DigraphInstance × List Bool => checkUpdateDigraph p.1 p.2)
      (encPair encDigraph encBits) encBool ∧
    ComputableInPolyTime
      (fun p : DigraphInstance × List Bool => checkSequentialUpdateDigraph p.1 p.2)
      (encPair encDigraph encBits) encBool := by
  have hn := computableInPolyTime_encDigraph_n.comp (fst encDigraph encBits)
  have hA := computableInPolyTime_encDigraph_matrix.comp (fst encDigraph encBits)
  have hL := snd encDigraph encBits
  have hrev : ComputableInPolyTime
      (fun p : DigraphInstance × List Bool => reverseMat p.1.n (adjacencyMatrix p.1.adj) p.2)
      (encPair encDigraph encBits) encBits := by
    unfold reverseMat
    let e0 := encPair encDigraph encBits
    let e1 := encPair e0 encUnary
    refine flatMapToBitsWithInput (range.comp hn) ?_
    refine mapToBitsWithInput (range.comp (hn.comp (fst e0 encUnary))) ?_
    have hn' := hn.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hA' := hA.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hL' := hL.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hu := (snd e0 encUnary).comp (fst e1 encUnary)
    have hv := snd e1 encUnary
    exact bool_or'
      (bool_and' (computableInPolyTime_boolMatGet hn' hA' hu hv)
        (computableInPolyTime_boolMatGet hn' hL' hu hv))
      (bool_and' (computableInPolyTime_boolMatGet hn' hA' hv hu)
        (bool_not.comp (computableInPolyTime_boolMatGet hn' hL' hv hu)))
  have hlr : ComputableInPolyTime
      (fun p : DigraphInstance × List Bool =>
        looplessReverseMat p.1.n (adjacencyMatrix p.1.adj) p.2)
      (encPair encDigraph encBits) encBits := by
    unfold looplessReverseMat
    let e0 := encPair encDigraph encBits
    let e1 := encPair e0 encUnary
    refine flatMapToBitsWithInput (range.comp hn) ?_
    refine mapToBitsWithInput (range.comp (hn.comp (fst e0 encUnary))) ?_
    have hn' := hn.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hA' := hA.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hL' := hL.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hu := (snd e0 encUnary).comp (fst e1 encUnary)
    have hv := snd e1 encUnary
    exact bool_and' (bool_not.comp (unary_beq hu hv))
      (bool_or'
        (bool_and' (computableInPolyTime_boolMatGet hn' hA' hu hv)
          (computableInPolyTime_boolMatGet hn' hL' hu hv))
        (bool_and' (computableInPolyTime_boolMatGet hn' hA' hv hu)
          (bool_not.comp (computableInPolyTime_boolMatGet hn' hL' hv hu))))
  constructor
  · unfold checkUpdateDigraph
    have hR := computableInPolyTime_reachMat hn hrev
    let e0 := encPair encDigraph encBits
    let e1 := encPair e0 encUnary
    refine bool_not.comp ?_
    refine anyWithInput (range.comp hn) ?_
    refine anyWithInput (range.comp (hn.comp (fst e0 encUnary))) ?_
    have hn' := hn.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hA' := hA.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hL' := hL.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hR' := hR.comp ((fst e0 encUnary).comp (fst e1 encUnary))
    have hu := (snd e0 encUnary).comp (fst e1 encUnary)
    have hv := snd e1 encUnary
    exact bool_and'
      (bool_and' (computableInPolyTime_boolMatGet hn' hA' hv hu)
        (bool_not.comp (computableInPolyTime_boolMatGet hn' hL' hv hu)))
      (computableInPolyTime_boolMatGet hn' hR' hv hu)
  · unfold checkSequentialUpdateDigraph
    have hRp := computableInPolyTime_reachMatPos hn hlr
    let e0 := encPair encDigraph encBits
    have h1 : ComputableInPolyTime
        (fun p : DigraphInstance × List Bool =>
          (List.range p.1.n).all fun v =>
            !boolMatGet p.1.n (adjacencyMatrix p.1.adj) v v || boolMatGet p.1.n p.2 v v)
        (encPair encDigraph encBits) encBool := by
      refine allWithInput (range.comp hn) ?_
      have hn' := hn.comp (fst e0 encUnary)
      have hA' := hA.comp (fst e0 encUnary)
      have hL' := hL.comp (fst e0 encUnary)
      have hv := snd e0 encUnary
      exact bool_or' (bool_not.comp (computableInPolyTime_boolMatGet hn' hA' hv hv))
        (computableInPolyTime_boolMatGet hn' hL' hv hv)
    have h2 : ComputableInPolyTime
        (fun p : DigraphInstance × List Bool =>
          !((List.range p.1.n).any fun u =>
            boolMatGet p.1.n (reachMatPos p.1.n
              (looplessReverseMat p.1.n (adjacencyMatrix p.1.adj) p.2)) u u))
        (encPair encDigraph encBits) encBool := by
      refine bool_not.comp ?_
      refine anyWithInput (range.comp hn) ?_
      exact computableInPolyTime_boolMatGet (hn.comp (fst e0 encUnary))
        (hRp.comp (fst e0 encUnary)) (snd e0 encUnary) (snd e0 encUnary)
    exact bool_and' h1 h2

/-! ### Lemma `lem:xinPhiK`: polynomial-time check of `x ∈ Φ_k(f)` -/

/-- One conjunctive step on raw configuration bit-strings of length `n`. -/
@[expose] def conjStep (n : ℕ) (A x : List Bool) : List Bool :=
  (List.range n).map fun v =>
    (List.range n).all fun w => !boolMatGet n A w v || x.getD w false

/-- Test whether `x` and `y` agree on the SCC of vertex `u`. -/
@[expose] def agreeOnSCC (n : ℕ) (R : List Bool) (u : ℕ) (x y : List Bool) : Bool :=
  (List.range n).all fun v =>
    !(boolMatGet n R u v && boolMatGet n R v u) || (y.getD v false == x.getD v false)

/-- One step of the period-finder loop `(t, y) ↦ if agree then (t, y) else (t + 1, f y)`. -/
@[expose] def periodStep (n : ℕ) (A R : List Bool) (u : ℕ) (x : List Bool)
    (st : ℕ × List Bool) : ℕ × List Bool :=
  if agreeOnSCC n R u x st.2 then st else (st.1 + 1, conjStep n A st.2)

/-- Compute the minimal period `t_u ≤ n` of `x` on the SCC of `u`. -/
@[expose] def subsetPeriod (n : ℕ) (A R : List Bool) (u : ℕ) (x : List Bool) : ℕ :=
  ((periodStep n A R u x)^[n] (1, conjStep n A x)).1

/-- Polynomial-time checker for `x ∈ Φ_k(f)` (`lem:xinPhiK`). -/
@[expose] def checkXinPhiK (G : DigraphInstance) (k : ℕ) (x : List Bool) : Bool :=
  let A := adjacencyMatrix G.adj
  let R := reachMat G.n A
  let Rp := reachMatPos G.n A
  decide (0 < k) &&
  checkFkEqX G k x &&
  (k == listLcm ((List.range G.n).map fun u =>
    if boolMatGet G.n Rp u u then subsetPeriod G.n A R u x else 1))

private theorem conjStep_getD (G : DigraphInstance) (x : List Bool) (t : ℕ) (v : Fin G.n) :
    ((conjStep G.n (adjacencyMatrix G.adj))^[t] x).getD v.val false =
      ((instanceConjunctiveFun G)^[t] (fun i => x.getD i.val false)) v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    cases hval : instanceConjunctiveFun G
        ((instanceConjunctiveFun G)^[t] (fun i => x.getD i.val false)) v with
    | true =>
      simp only [conjStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        v.isLt, Option.map_some, Option.getD_some, List.all_eq_true, List.mem_range]
      intro w hw
      cases hA : boolMatGet G.n (adjacencyMatrix G.adj) w v.val with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        rw [← List.getD_eq_getElem?_getD, ih ⟨w, hw⟩]
        have hadj : (toDigraph G).Adj ⟨w, hw⟩ v :=
          (boolMatGet_adjacencyMatrix G.adj ⟨w, hw⟩ v).symm.trans hA
        exact (conjunctiveFun_eq_true (toDigraph G) _ v).mp hval ⟨w, hw⟩ hadj
    | false =>
      simp only [conjStep, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
        v.isLt, Option.map_some, Option.getD_some, Bool.eq_false_iff, ne_eq, List.all_eq_true,
        List.mem_range]
      push Not
      obtain ⟨w, hwv, hfw⟩ := (conjunctiveFun_eq_false (toDigraph G) _ v).mp hval
      refine ⟨w.val, w.isLt, ?_⟩
      have hA : boolMatGet G.n (adjacencyMatrix G.adj) w.val v.val = true := by
        rw [boolMatGet_adjacencyMatrix]; exact hwv
      rw [hA, ← List.getD_eq_getElem?_getD, ih w, hfw]
      decide

private theorem subsetPeriod_eq (G : DigraphInstance) (x : List Bool) (u : Fin G.n)
    (hu : Relation.TransGen (toDigraph G).Adj u u)
    (hper : (fun i => x.getD i.val false) ∈ periodicSet (instanceConjunctiveFun G)) :
    subsetPeriod G.n (adjacencyMatrix G.adj) (reachMat G.n (adjacencyMatrix G.adj)) u.val x =
      subsetMinimalPeriod (instanceConjunctiveFun G)
        {v | SameSCC (toDigraph G) u v} (fun i => x.getD i.val false) := by
  classical
  let A := adjacencyMatrix G.adj
  let R := reachMat G.n A
  let x' : Fin G.n → Bool := fun i => x.getD i.val false
  let H : Set (Fin G.n) := {v | SameSCC (toDigraph G) u v}
  have hH : IsNonTrivialSCC (toDigraph G) H := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
  let tH := subsetMinimalPeriod (instanceConjunctiveFun G) H x'
  obtain ⟨htH_pos, htH_per, htH_min⟩ := subsetMinimalPeriod_spec (H := H) hper
  obtain ⟨-, -, htc, hcg, hgH, hHV⟩ := prop_ntscc_en9 hH hper
  have htH_le : tH ≤ G.n := by
    have : (Finset.univ.filter (fun v : Fin G.n => v ∈ H)).card ≤ Fintype.card (Fin G.n) := hHV
    rw [Fintype.card_fin] at this
    dsimp only [tH, x']
    exact htc.trans (hcg.trans (hgH.trans this))
  have hagree_iff : ∀ t,
      agreeOnSCC G.n R u.val x ((conjStep G.n A)^[t] x) = true ↔
        ∀ v ∈ H, ((instanceConjunctiveFun G)^[t] x') v = x' v := by
    intro t
    simp only [agreeOnSCC, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq]
    constructor
    · intro h v hv
      rw [← conjStep_getD G x t v]
      rcases h v.val v.isLt with (h1 | h2) | heq
      · exact absurd ((boolMatGet_reachMat G u v).mpr hv.1)
          (by dsimp only [R, A] at h1; rw [h1]; decide)
      · exact absurd ((boolMatGet_reachMat G v u).mpr hv.2)
          (by dsimp only [R, A] at h2; rw [h2]; decide)
      · exact heq
    · intro h v hv
      by_cases hvH : ⟨v, hv⟩ ∈ H
      · right; rw [conjStep_getD G x t ⟨v, hv⟩]; exact h ⟨v, hv⟩ hvH
      · left
        by_contra hboth
        push Not at hboth
        exact hvH ⟨(boolMatGet_reachMat G u ⟨v, hv⟩).mp (Bool.eq_true_of_not_eq_false hboth.1),
                   (boolMatGet_reachMat G ⟨v, hv⟩ u).mp (Bool.eq_true_of_not_eq_false hboth.2)⟩
  -- Trace `(periodStep)^[s] (1, conjStep x)`:
  -- for `s < tH`, it equals `(s + 1, (conjStep)^[s + 1] x)`;
  -- for `s ≥ tH - 1`, it equals `(tH, (conjStep)^[tH] x)`.
  have htrace1 : ∀ s < tH,
      (periodStep G.n A R u.val x)^[s] (1, conjStep G.n A x) =
        (s + 1, (conjStep G.n A)^[s + 1] x) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [periodStep]
      have hno : agreeOnSCC G.n R u.val x ((conjStep G.n A)^[s + 1] x) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        have hle := htH_min (s + 1) (Nat.succ_pos s) ((hagree_iff (s + 1)).mp htrue)
        dsimp only [tH, x'] at hs
        omega
      rw [hno]
      simp only [Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
  have htrace2 : ∀ m : ℕ,
      (periodStep G.n A R u.val x)^[tH - 1 + m] (1, conjStep G.n A x) =
        (tH, (conjStep G.n A)^[tH] x) := by
    intro m
    induction m with
    | zero =>
      have htH_pos' : 0 < tH := htH_pos
      rw [Nat.add_zero, htrace1 (tH - 1) (by omega), Nat.sub_add_cancel htH_pos']
    | succ m ih =>
      rw [show tH - 1 + (m + 1) = (tH - 1 + m) + 1 by omega, Function.iterate_succ_apply', ih]
      simp only [periodStep, (hagree_iff tH).mpr htH_per, ↓reduceIte]
  unfold subsetPeriod
  have htH_pos' : 0 < tH := htH_pos
  have hEq := htrace2 (G.n - (tH - 1))
  rw [Nat.add_sub_cancel' (by omega)] at hEq
  rw [hEq]

theorem checkXinPhiK_eq_true_iff (G : DigraphInstance) (k : ℕ) (x : List Bool) :
    checkXinPhiK G k x = true ↔
      (fun i => x.getD i.val false) ∈ limitCycleSet (instanceConjunctiveFun G) k := by
  classical
  let x' : Fin G.n → Bool := fun i => x.getD i.val false
  let A := adjacencyMatrix G.adj
  let R := reachMat G.n A
  let Rp := reachMatPos G.n A
  simp only [checkXinPhiK, Bool.and_eq_true, decide_eq_true_eq, checkFkEqX_eq_true_iff, beq_iff_eq]
  have hlcm_eq : x' ∈ periodicSet (instanceConjunctiveFun G) →
      listLcm ((List.range G.n).map fun u =>
        if boolMatGet G.n Rp u u then subsetPeriod G.n A R u x else 1) =
        (Finset.univ.filter (fun u : Fin G.n => Relation.TransGen (toDigraph G).Adj u u)).lcm
          (fun u => subsetMinimalPeriod (instanceConjunctiveFun G)
            {v | SameSCC (toDigraph G) u v} x') := by
    intro hper
    refine Nat.dvd_antisymm ?_ ?_
    · rw [listLcm_dvd_iff]
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      split_ifs with htr
      · have htr' := (boolMatGet_reachMatPos G ⟨u, hu⟩ ⟨u, hu⟩).mp htr
        rw [subsetPeriod_eq G x ⟨u, hu⟩ htr' hper]
        exact Finset.dvd_lcm (by simp [htr'])
      · exact one_dvd _
    · refine Finset.lcm_dvd fun u hu => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [← subsetPeriod_eq G x u hu hper]
      have hmem : subsetPeriod G.n A R u.val x ∈
          (List.range G.n).map (fun u =>
            if boolMatGet G.n Rp u u then subsetPeriod G.n A R u x else 1) := by
        simp only [List.mem_map, List.mem_range]
        refine ⟨u.val, u.isLt, ?_⟩
        have hRp : boolMatGet G.n Rp u.val u.val = true := (boolMatGet_reachMatPos G u u).mpr hu
        simp [hRp]
      have hfold_dvd : ∀ (l : List ℕ) (a : ℕ), a ∈ l → ∀ acc, a ∣ l.foldl Nat.lcm acc := by
        intro l a
        induction l with
        | nil => intro ha; simp at ha
        | cons b l ih =>
          intro ha acc
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp ha with rfl | hal
          · have hbase : ∀ (m : List ℕ) (c : ℕ), c ∣ m.foldl Nat.lcm c := by
              intro m; induction m with
              | nil => intro _; exact dvd_rfl
              | cons c' m ihm =>
                intro c; simp only [List.foldl_cons]
                exact dvd_trans (Nat.dvd_lcm_left c c') (ihm _)
            exact dvd_trans (Nat.dvd_lcm_right acc a) (hbase l _)
          · exact ih hal _
      exact hfold_dvd _ _ hmem 1
  constructor
  · rintro ⟨⟨hkpos, hfk⟩, hkeq⟩
    have hper : x' ∈ periodicSet (instanceConjunctiveFun G) := ⟨k, hkpos, hfk⟩
    have hmp_pos : 0 < Function.minimalPeriod (instanceConjunctiveFun G) x' :=
      Function.IsPeriodicPt.minimalPeriod_pos hkpos hfk
    have hx_mp : x' ∈ limitCycleSet (instanceConjunctiveFun G)
        (Function.minimalPeriod (instanceConjunctiveFun G) x') := ⟨hmp_pos, rfl⟩
    have hloc : (Finset.univ.filter
        (fun u : Fin G.n => Relation.TransGen (toDigraph G).Adj u u)).lcm
          (fun u => subsetMinimalPeriod (instanceConjunctiveFun G)
            {v | SameSCC (toDigraph G) u v} x') =
        Function.minimalPeriod (instanceConjunctiveFun G) x' :=
      (lemma_local_period (toDigraph G) hx_mp).symm
    rw [hlcm_eq hper, hloc] at hkeq
    exact ⟨hkpos, hkeq.symm⟩
  · intro hx
    have hper : x' ∈ periodicSet (instanceConjunctiveFun G) :=
      mem_periodicSet_of_mem_limitCycleSet hx
    obtain ⟨hkpos, hfk, -⟩ := mem_limitCycleSet_iff.mp hx
    refine ⟨⟨hkpos, hfk⟩, ?_⟩
    rw [hlcm_eq hper]
    exact lemma_local_period (toDigraph G) hx

/-- **Lemma (`lem:xinPhiK`)**: checking `x ∈ Φ_k(f)` for a conjunctive network `G`, binary `k`,
and configuration `x` is computable in polynomial time. -/
theorem lemma_xinPhiK_polyTime :
    ComputableInPolyTime (fun q : (DigraphInstance × ℕ) × List Bool => checkXinPhiK q.1.1 q.1.2 q.2)
      (encPair (encPair encDigraph encNat) encBits) encBool := by
  unfold checkXinPhiK
  have hG : ComputableInPolyTime (fun q : (DigraphInstance × ℕ) × List Bool => q.1.1)
      (encPair (encPair encDigraph encNat) encBits) encDigraph := (fst _ _).fst'
  have hk : ComputableInPolyTime (fun q : (DigraphInstance × ℕ) × List Bool => q.1.2)
      (encPair (encPair encDigraph encNat) encBits) encNat := (fst _ _).snd'
  have hx : ComputableInPolyTime (fun q : (DigraphInstance × ℕ) × List Bool => q.2)
      (encPair (encPair encDigraph encNat) encBits) encBits := snd _ _
  have hn := computableInPolyTime_encDigraph_n.comp hG
  have hA := computableInPolyTime_encDigraph_matrix.comp hG
  have hR := computableInPolyTime_reachMat hn hA
  have hRp := computableInPolyTime_reachMatPos hn hA
  -- `conjStep` is polynomial-time
  have hconjStep : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => conjStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits := by
    unfold conjStep
    let e0 := encPair (encPair encUnary encBits) encBits
    let e1 := encPair e0 encUnary
    refine mapToBitsWithInput (range.comp (fst (encPair encUnary encBits) encBits).fst') ?_
    refine allWithInput
      (range.comp ((fst (encPair encUnary encBits) encBits).fst'.comp (fst e0 encUnary))) ?_
    have hn' := ((fst (encPair encUnary encBits) encBits).fst').comp
      ((fst e0 encUnary).comp (fst e1 encUnary))
    have hA' := ((fst (encPair encUnary encBits) encBits).snd').comp
      ((fst e0 encUnary).comp (fst e1 encUnary))
    have hy' := (snd (encPair encUnary encBits) encBits).comp
      ((fst e0 encUnary).comp (fst e1 encUnary))
    have hv' := (snd e0 encUnary).comp (fst e1 encUnary)
    have hw' := snd e1 encUnary
    exact bool_or' (bool_not.comp (computableInPolyTime_boolMatGet hn' hA' hw' hv'))
      (bitsGetDWithInput hy' hw' false)
  -- `subsetPeriod` is polynomial-time via `iterateWith`
  have hsubsetPeriod : ComputableInPolyTime
      (fun p : ((DigraphInstance × ℕ) × List Bool) × ℕ =>
        subsetPeriod p.1.1.1.n (adjacencyMatrix p.1.1.1.adj)
          (reachMat p.1.1.1.n (adjacencyMatrix p.1.1.1.adj)) p.2 p.1.2)
      (encPair (encPair (encPair encDigraph encNat) encBits) encUnary) encUnary := by
    unfold subsetPeriod
    let eIn := encPair (encPair encDigraph encNat) encBits
    let eP := encPair eIn encUnary
    let ePar := encPair (encPair (encPair encUnary encBits) (encPair encBits encUnary)) encBits
    let eSt := encPair encUnary encBits
    let eS := encPair ePar eSt
    let parFn := fun p : ((DigraphInstance × ℕ) × List Bool) × ℕ =>
      (((p.1.1.1.n, adjacencyMatrix p.1.1.1.adj),
        (reachMat p.1.1.1.n (adjacencyMatrix p.1.1.1.adj), p.2)), p.1.2)
    have hpar : ComputableInPolyTime parFn eP ePar :=
      ((((hn.comp (fst eIn encUnary)).prod (hA.comp (fst eIn encUnary))).prod
        ((hR.comp (fst eIn encUnary)).prod (snd eIn encUnary))).prod (hx.comp (fst eIn encUnary)))
    have hinit : ComputableInPolyTime
        (fun p : ((DigraphInstance × ℕ) × List Bool) × ℕ =>
          (1, conjStep p.1.1.1.n (adjacencyMatrix p.1.1.1.adj) p.1.2)) eP eSt :=
      (const 1).prod (hconjStep.comp (((hn.comp (fst eIn encUnary)).prod
        (hA.comp (fst eIn encUnary))).prod (hx.comp (fst eIn encUnary))))
    have hstep : ComputableInPolyTime
        (fun s : ((((ℕ × List Bool) × (List Bool × ℕ)) × List Bool)) × (ℕ × List Bool) =>
          periodStep s.1.1.1.1 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2) eS eSt := by
      unfold periodStep
      have hagree : ComputableInPolyTime
          (fun s : ((((ℕ × List Bool) × (List Bool × ℕ)) × List Bool)) × (ℕ × List Bool) =>
            agreeOnSCC s.1.1.1.1 s.1.1.2.1 s.1.1.2.2 s.1.2 s.2.2) eS encBool := by
        unfold agreeOnSCC
        refine allWithInput (range.comp ((fst ePar eSt).fst'.fst'.fst')) ?_
        have hn' := ((fst ePar eSt).fst'.fst'.fst').comp (fst eS encUnary)
        have hR' := ((fst ePar eSt).fst'.snd'.fst').comp (fst eS encUnary)
        have hu' := ((fst ePar eSt).fst'.snd'.snd').comp (fst eS encUnary)
        have hx' := ((fst ePar eSt).snd').comp (fst eS encUnary)
        have hy' := ((snd ePar eSt).snd').comp (fst eS encUnary)
        have hv' := snd eS encUnary
        exact bool_or'
          (bool_not.comp (bool_and' (computableInPolyTime_boolMatGet hn' hR' hu' hv')
            (computableInPolyTime_boolMatGet hn' hR' hv' hu')))
          (ComputableInPolyTime.beq (bitsGetDWithInput hy' hv' false)
            (bitsGetDWithInput hx' hv' false))
      have hnext : ComputableInPolyTime
          (fun s : ((((ℕ × List Bool) × (List Bool × ℕ)) × List Bool)) × (ℕ × List Bool) =>
            (s.2.1 + 1, conjStep s.1.1.1.1 s.1.1.1.2 s.2.2)) eS eSt :=
        (unary_add' (snd ePar eSt).fst' (const 1)).prod
          (hconjStep.comp ((((fst ePar eSt).fst'.fst').prod (snd ePar eSt).snd')))
      exact hagree.ite' (snd ePar eSt) hnext
    -- State size bound: at iteration `i ≤ n`, `t ≤ i + 1 ≤ n + 1` and `y.length = n`
    have hinv : ∀ (p : ((DigraphInstance × ℕ) × List Bool) × ℕ) (i : ℕ), i ≤ p.1.1.1.n →
        let st := (periodStep p.1.1.1.n (adjacencyMatrix p.1.1.1.adj)
          (reachMat p.1.1.1.n (adjacencyMatrix p.1.1.1.adj)) p.2 p.1.2)^[i]
          (1, conjStep p.1.1.1.n (adjacencyMatrix p.1.1.1.adj) p.1.2)
        st.1 ≤ i + 1 ∧ st.2.length = p.1.1.1.n := by
      intro p i
      induction i with
      | zero => intro _; exact ⟨le_rfl, by simp [conjStep]⟩
      | succ i ih =>
        intro hi
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rw [Function.iterate_succ_apply']
        simp only [periodStep]
        split_ifs
        · exact ⟨ih1.trans (by omega), ih2⟩
        · exact ⟨by omega, by simp [conjStep]⟩
    have hB : PolyBounded
        (fun p : ((DigraphInstance × ℕ) × List Bool) × ℕ => (eP p).length)
        (fun p => 2 * (p.1.1.1.n + 1) + 1 + p.1.1.1.n) := by
      have hp : ComputableInPolyTime
          (fun p : ((DigraphInstance × ℕ) × List Bool) × ℕ => 2 * (p.1.1.1.n + 1) + 1 + p.1.1.1.n)
          eP encUnary :=
        unary_add' (unary_add' (unary_mul' (const 2)
          (unary_add' (hn.comp (fst eIn encUnary)) (const 1))) (const 1))
          (hn.comp (fst eIn encUnary))
      exact hp.polyBounded
    have hiter := iterateWith (par := parFn) (count := fun p => p.1.1.1.n)
      (init := fun p => (1, conjStep p.1.1.1.n (adjacencyMatrix p.1.1.1.adj) p.1.2))
      (step := fun s => periodStep s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 s.2)
      hpar (hn.comp (fst eIn encUnary)) hinit hstep hB (fun p i hi => by
        obtain ⟨h1, h2⟩ := hinv p i hi
        dsimp only [parFn]
        change (encPair encUnary encBits _).length ≤ _
        rw [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, h2]
        omega)
    exact hiter.fst'
  have hlcm : ComputableInPolyTime
      (fun q : (DigraphInstance × ℕ) × List Bool =>
        listLcm ((List.range q.1.1.n).map fun u =>
          if boolMatGet q.1.1.n (reachMatPos q.1.1.n (adjacencyMatrix q.1.1.adj)) u u then
            subsetPeriod q.1.1.n (adjacencyMatrix q.1.1.adj)
              (reachMat q.1.1.n (adjacencyMatrix q.1.1.adj)) u q.2
          else 1))
      (encPair (encPair encDigraph encNat) encBits) encNat := by
    refine computableInPolyTime_listLcm.comp ?_
    let eIn := encPair (encPair encDigraph encNat) encBits
    refine mapWithInput (range.comp hn) ?_
    have hcond := computableInPolyTime_boolMatGet (hn.comp (fst eIn encUnary))
      (hRp.comp (fst eIn encUnary)) (snd eIn encUnary) (snd eIn encUnary)
    exact hcond.ite' (unary_to_binary.comp hsubsetPeriod) (const 1)
  exact bool_and' (bool_and' (binary_lt' (const 0) hk) lemma_fk_eq_x_polyTime)
    (ComputableInPolyTime.beq hk hlcm)

/-! ### Lemma `lem:NP`: NP membership of `PLCE`, `BLCE`, `SLCE`, and fixed-`k` variants -/

/-- Parallel-digraph adjacency matrix `𝒫(G_s)` computed from a score list `sList : List ℕ`. -/
@[expose] def parallelMat (n : ℕ) (A : List Bool) (sList : List ℕ) : List Bool :=
  let Apos := (List.range n).flatMap fun u => (List.range n).map fun v =>
    boolMatGet n A u v && decide (sList.getD v 0 ≤ sList.getD u 0)
  let Aneg := (List.range n).flatMap fun u => (List.range n).map fun v =>
    boolMatGet n A u v && decide (sList.getD u 0 < sList.getD v 0)
  boolMatMul n Apos (reachMat n Aneg)

/-- Check that `sList` assigns pairwise distinct scores on `0, …, n - 1` (sequential witness). -/
@[expose] def checkSeqScore (n : ℕ) (sList : List ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    (u == v) || (sList.getD u 0 != sList.getD v 0)

/-- Construct the `DigraphInstance` of `parallelMat` from `(G, sList)`. -/
@[expose] def parallelDigraphInstance (G : DigraphInstance) (sList : List ℕ) : DigraphInstance :=
  let P := parallelMat G.n (adjacencyMatrix G.adj) sList
  { n := G.n, adj := fun i j => boolMatGet G.n P i.val j.val }

private theorem computableInPolyTime_parallelDigraphInstance {α : Type}
    {encIn : α ↪ List Bool} {G : α → DigraphInstance} {sList : α → List ℕ}
    (hG : ComputableInPolyTime G encIn encDigraph)
    (hs : ComputableInPolyTime sList encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => parallelDigraphInstance (G a) (sList a)) encIn encDigraph := by
  have hn := computableInPolyTime_encDigraph_n.comp hG
  have hA := computableInPolyTime_encDigraph_matrix.comp hG
  have hP : ComputableInPolyTime
      (fun a => parallelMat (G a).n (adjacencyMatrix (G a).adj) (sList a)) encIn encBits := by
    unfold parallelMat
    have hApos : ComputableInPolyTime
        (fun a => (List.range (G a).n).flatMap fun u => (List.range (G a).n).map fun v =>
          boolMatGet (G a).n (adjacencyMatrix (G a).adj) u v &&
            decide ((sList a).getD v 0 ≤ (sList a).getD u 0)) encIn encBits := by
      let e1 := encPair encIn encUnary
      refine flatMapToBitsWithInput (range.comp hn) ?_
      refine mapToBitsWithInput (range.comp (hn.comp (fst encIn encUnary))) ?_
      have hn' := hn.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hA' := hA.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hs' := hs.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hu := (snd encIn encUnary).comp (fst e1 encUnary)
      have hv := snd e1 encUnary
      exact bool_and' (computableInPolyTime_boolMatGet hn' hA' hu hv)
        (unary_le' (listGetDWithInput hs' hv 0) (listGetDWithInput hs' hu 0))
    have hAneg : ComputableInPolyTime
        (fun a => (List.range (G a).n).flatMap fun u => (List.range (G a).n).map fun v =>
          boolMatGet (G a).n (adjacencyMatrix (G a).adj) u v &&
            decide ((sList a).getD u 0 < (sList a).getD v 0)) encIn encBits := by
      let e1 := encPair encIn encUnary
      refine flatMapToBitsWithInput (range.comp hn) ?_
      refine mapToBitsWithInput (range.comp (hn.comp (fst encIn encUnary))) ?_
      have hn' := hn.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hA' := hA.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hs' := hs.comp ((fst encIn encUnary).comp (fst e1 encUnary))
      have hu := (snd encIn encUnary).comp (fst e1 encUnary)
      have hv := snd e1 encUnary
      exact bool_and' (computableInPolyTime_boolMatGet hn' hA' hu hv)
        (unary_lt' (listGetDWithInput hs' hu 0) (listGetDWithInput hs' hv 0))
    exact computableInPolyTime_boolMatMul.comp
      (hn.prod (hApos.prod (computableInPolyTime_reachMat hn hAneg)))
  refine computableInPolyTime_encDigraph_mk hn ?_
  let e1 := encPair encIn encUnary
  exact computableInPolyTime_boolMatGet
    (hn.comp ((fst encIn encUnary).comp (fst e1 encUnary)))
    (hP.comp ((fst encIn encUnary).comp (fst e1 encUnary)))
    ((snd encIn encUnary).comp (fst e1 encUnary)) (snd e1 encUnary)

private theorem toDigraph_parallelDigraphInstance (G : DigraphInstance) (sList : List ℕ) :
    ∃ s : BlockSchedule (Fin G.n),
      (∀ u v : Fin G.n, s.block u ≤ s.block v ↔ sList.getD u.val 0 ≤ sList.getD v.val 0) ∧
      (∀ u v : Fin G.n, s.block u = s.block v ↔ sList.getD u.val 0 = sList.getD v.val 0) ∧
      toDigraph (parallelDigraphInstance G sList) =
        parallelDigraph (toDigraph G) (updateLabel s) := by
  obtain ⟨s, hs_le, hs_eq⟩ :=
    exists_blockSchedule_of_score (fun i : Fin G.n => sList.getD i.val 0)
  refine ⟨s, hs_le, hs_eq, ?_⟩
  let A := adjacencyMatrix G.adj
  let Gneg : DigraphInstance :=
    { n := G.n, adj := fun u v => G.adj u v && decide (sList.getD u.val 0 < sList.getD v.val 0) }
  have hAneg : ((List.range G.n).flatMap fun u => (List.range G.n).map fun v =>
      boolMatGet G.n A u v && decide (sList.getD u 0 < sList.getD v 0)) =
      adjacencyMatrix Gneg.adj :=
    (adjacencyMatrix_eq_flatMap Gneg.adj
      (fun u v => boolMatGet G.n A u v && decide (sList.getD u 0 < sList.getD v 0))
      (fun a b => by simp only [Gneg, A, boolMatGet_adjacencyMatrix])).symm
  have hneg_dig : toDigraph Gneg =
      Digraph.mk (fun a b => (toDigraph G).Adj a b ∧ updateLabel s a b = false) := by
    ext a b
    change Gneg.adj a b = true ↔ G.adj a b = true ∧ updateLabel s a b = false
    simp only [Gneg, Bool.and_eq_true, decide_eq_true_eq, updateLabel_eq_false_iff]
    exact and_congr_right fun _ => ⟨fun hlt => lt_of_le_of_ne
      ((hs_le a b).mpr hlt.le) (fun heq => by have := (hs_eq a b).mp heq; omega),
      fun hlt => lt_of_le_of_ne ((hs_le a b).mp hlt.le)
        (fun heq => ne_of_lt hlt ((hs_eq a b).mpr heq))⟩
  ext u v
  dsimp only [parallelDigraphInstance] at u v
  change boolMatGet G.n (parallelMat G.n (adjacencyMatrix G.adj) sList) u.val v.val = true ↔
    (parallelDigraph (toDigraph G) (updateLabel s)).Adj u v
  rw [parallelDigraph_adj_iff]
  dsimp only [parallelMat]
  rw [boolMatGet_boolMatMul (n := G.n) _ _ u.isLt v.isLt, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hboth⟩
    rw [List.mem_range] at hw; rw [Bool.and_eq_true] at hboth
    have h1 : boolMatGet G.n A u.val w && decide (sList.getD w 0 ≤ sList.getD u.val 0) = true := by
      have hb1 := hboth.1
      rwa [boolMatGet_flatMap_range_map G.n _ u.isLt hw] at hb1
    rw [Bool.and_eq_true] at h1
    have huw : (toDigraph G).Adj u ⟨w, hw⟩ :=
      (boolMatGet_adjacencyMatrix G.adj u ⟨w, hw⟩).symm.trans h1.1
    have hlab : updateLabel s u ⟨w, hw⟩ = true :=
      (updateLabel_eq_true_iff s u ⟨w, hw⟩).mpr ((hs_le ⟨w, hw⟩ u).mpr (decide_eq_true_eq.mp h1.2))
    have hpath : Relation.ReflTransGen (fun a b => (toDigraph G).Adj a b ∧
      updateLabel s a b = false)
        ⟨w, hw⟩ v := by
      have hp := hboth.2
      rw [hAneg] at hp
      exact (congrArg (fun D : Digraph (Fin G.n) =>
        Relation.ReflTransGen D.Adj ⟨w, hw⟩ v) hneg_dig).mp
        ((boolMatGet_reachMat Gneg ⟨w, hw⟩ v).mp hp)
    exact ⟨⟨w, hw⟩, huw, hlab, hpath⟩
  · rintro ⟨w, huw, hlab, hpath⟩
    refine ⟨w.val, List.mem_range.mpr w.isLt, (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
    · rw [boolMatGet_flatMap_range_map G.n _ u.isLt w.isLt, Bool.and_eq_true, decide_eq_true_eq]
      rw [updateLabel_eq_true_iff] at hlab
      refine ⟨?_, (hs_le w u).mp hlab⟩
      rw [boolMatGet_adjacencyMatrix]; exact huw
    · rw [hAneg]
      exact (boolMatGet_reachMat Gneg w v).mpr
        ((congrArg (fun D : Digraph (Fin G.n) => Relation.ReflTransGen D.Adj w v) hneg_dig).mpr
          hpath)

/-- **Lemma (`lem:NP`)**: `PLCE`, `BLCE`, `SLCE`, and for every `k`, `k-PLCE`, `k-BLCE`, `k-SLCE`
belong to `NP`. -/
theorem lemma_NP :
    PLCE ∈ NP (encPair encDigraph encNat) ∧
    BLCE ∈ NP (encPair encDigraph encNat) ∧
    SLCE ∈ NP (encPair encDigraph encNat) ∧
    (∀ k : ℕ, kPLCE k ∈ NP encDigraph) ∧
    (∀ k : ℕ, kBLCE k ∈ NP encDigraph) ∧
    (∀ k : ℕ, kSLCE k ∈ NP encDigraph) := by
  have hP_eq : ∀ (G : DigraphInstance) (sL : List ℕ) (s : BlockSchedule (Fin G.n)) (k : ℕ)
      (x : Fin G.n → Bool),
      toDigraph (parallelDigraphInstance G sL) = parallelDigraph (toDigraph G) (updateLabel s) →
      (x ∈ limitCycleSet (instanceConjunctiveFun (parallelDigraphInstance G sL)) k ↔
        x ∈ limitCycleSet (applySchedule (instanceConjunctiveFun G) s) k) := by
    intro G sL s k x hdig
    have := Classical.decRel (parallelDigraph (toDigraph G) (updateLabel s)).Adj
    have hf : instanceConjunctiveFun (parallelDigraphInstance G sL) =
        applySchedule (instanceConjunctiveFun G) s := by
      change conjunctiveFun (toDigraph (parallelDigraphInstance G sL)) =
        applySchedule (conjunctiveFun (toDigraph G)) s
      rw [applySchedule_conjunctiveFun]
      funext (y : Fin G.n → Bool) (v : Fin G.n)
      apply Bool.eq_iff_iff.mpr
      have h1 := conjunctiveFun_eq_true (toDigraph (parallelDigraphInstance G sL)) y v
      have h2 := conjunctiveFun_eq_true (parallelDigraph (toDigraph G) (updateLabel s)) y v
      rw [h1, h2, hdig]; rfl
    rw [hf]; rfl
  have hPLCE_check : ∀ (p : DigraphInstance × ℕ) (x : List Bool),
      (decide (2 ≤ p.2) && checkXinPhiK p.1 p.2 x) = true ↔
        p ∈ PLCE ∧ (fun i => x.getD i.val false) ∈
          limitCycleSet (instanceConjunctiveFun p.1) p.2 := by
    intro ⟨G, k⟩ x
    rw [mem_PLCE_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, checkXinPhiK_eq_true_iff]
    exact ⟨fun ⟨h2, hx⟩ => ⟨⟨h2, _, hx⟩, hx⟩, fun ⟨⟨h2, _⟩, hx⟩ => ⟨h2, hx⟩⟩
  let eDN := encPair encDigraph encNat
  let eSB := encPair (encList encUnary) encBits
  let eDNSB := encPair eDN eSB
  let eDSB := encPair encDigraph eSB
  have hPLCE_poly : ComputableInPolyTime
      (fun q : (DigraphInstance × ℕ) × List Bool => decide (2 ≤
        q.1.2) && checkXinPhiK q.1.1 q.1.2 q.2)
      (encPair eDN encBits) encBool :=
    bool_and' (binary_le' (const 2) (fst eDN encBits).snd') lemma_xinPhiK_polyTime
  have hBLCE_poly : ComputableInPolyTime
      (fun q : (DigraphInstance × ℕ) × (List ℕ × List Bool) =>
        decide (2 ≤ q.1.2) &&
          checkXinPhiK (parallelDigraphInstance q.1.1 q.2.1) q.1.2 q.2.2)
      eDNSB encBool :=
    bool_and' (binary_le' (const 2) (fst eDN eSB).snd')
      (lemma_xinPhiK_polyTime.comp
        (((computableInPolyTime_parallelDigraphInstance (fst eDN eSB).fst'
            (snd eDN eSB).fst').prod
          (fst eDN eSB).snd').prod (snd eDN eSB).snd'))
  have hseq_poly : ComputableInPolyTime
      (fun q : (DigraphInstance × ℕ) × (List ℕ × List Bool) => checkSeqScore q.1.1.n q.2.1)
      eDNSB encBool := by
    unfold checkSeqScore
    have hn := computableInPolyTime_encDigraph_n.comp (fst eDN eSB).fst'
    have hs := (snd eDN eSB).fst'
    refine allWithInput (range.comp hn) ?_
    refine allWithInput (range.comp (hn.comp (fst eDNSB encUnary))) ?_
    have hu := (snd eDNSB encUnary).comp (fst (encPair eDNSB encUnary) encUnary)
    have hv := snd (encPair eDNSB encUnary) encUnary
    have hs' := hs.comp ((fst eDNSB encUnary).comp (fst (encPair eDNSB encUnary) encUnary))
    exact bool_or' (unary_beq hu hv)
      (bool_not.comp (unary_beq (listGetDWithInput hs' hu 0) (listGetDWithInput hs' hv 0)))
  have hSLCE_poly : ComputableInPolyTime
      (fun q : (DigraphInstance × ℕ) × (List ℕ × List Bool) =>
        checkSeqScore q.1.1.n q.2.1 &&
          (decide (2 ≤ q.1.2) &&
            checkXinPhiK (parallelDigraphInstance q.1.1 q.2.1) q.1.2 q.2.2))
      eDNSB encBool :=
    bool_and' hseq_poly hBLCE_poly
  have hlen_x : ∀ (G : DigraphInstance) (x : Fin G.n → Bool),
      let xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      (∀ i : Fin G.n, xb.getD i.val false = x i) ∧ (encBits xb).length ≤ (encDigraph G).length := by
    intro G x
    refine ⟨fun i => by simp [i.isLt], ?_⟩
    simp only [encBits_apply, List.length_map, List.length_range, encDigraph_apply,
      DigraphInstance.length_encode]
    omega
  have hlen_sx : ∀ (G : DigraphInstance) (s : BlockSchedule (Fin G.n)) (x : Fin G.n → Bool),
      let sL := (List.range G.n).map fun i => if h : i < G.n then (s.block ⟨i, h⟩).val else 0
      let xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      (∀ i : Fin G.n, sL.getD i.val 0 = (s.block i).val) ∧
      (∀ i : Fin G.n, xb.getD i.val false = x i) ∧
      (encPair (encList encUnary) encBits (sL, xb)).length ≤
        6 * (encDigraph G).length ^ 2 + 10 := by
    intro G s x
    have hnum_le : s.numBlocks ≤ G.n := by
      have hcard := Fintype.card_le_of_surjective s.block s.surjective
      simpa using hcard
    have hsL_len : (encList encUnary ((List.range G.n).map fun i =>
        if h : i < G.n then (s.block ⟨i, h⟩).val else 0)).length ≤ G.n * (2 * G.n + 1) := by
      refine (length_encList_le encUnary (b := G.n) _ (fun a ha => ?_)).trans (by simp)
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [hi, ↓reduceDIte, encUnary_apply, List.length_replicate]
      exact (s.block ⟨i, hi⟩).isLt.le.trans hnum_le
    refine ⟨fun i => by simp [i.isLt], fun i => by simp [i.isLt], ?_⟩
    have hGn : G.n ≤ (encDigraph G).length := by
      simp only [encDigraph_apply, DigraphInstance.length_encode]; omega
    have hsq : G.n * G.n ≤ (encDigraph G).length * (encDigraph G).length :=
      Nat.mul_le_mul hGn hGn
    simp only [length_encPair, encBits_apply, List.length_map, List.length_range]
    nlinarith
  have hpoly_pair : ∀ (G : DigraphInstance) (k : ℕ),
      (encDigraph G).length ≤ (encPair encDigraph encNat (G, k)).length :=
    fun G k => length_le_encPair_left encDigraph encNat (G, k)
  let pPair : Polynomial ℕ := 6 * Polynomial.X ^ 2 + 10
  have hpPair : ∀ n, pPair.eval n = 6 * n ^ 2 + 10 := fun n => by
    simp [pPair]
  refine ⟨?_, ?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · -- `PLCE ∈ NP (encPair encDigraph encNat)`
    refine mem_NP_of_check (p := Polynomial.X) Decoder.bits hPLCE_poly ?_ ?_
    · intro p x h; exact ((hPLCE_check p x).mp h).1
    · rintro ⟨G, k⟩ ⟨hk2, x, hx⟩
      obtain ⟨hget, hlen⟩ := hlen_x G x
      refine ⟨(List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false, ?_, ?_⟩
      · exact (hPLCE_check (G, k) _).mpr ⟨⟨hk2, x, hx⟩, by simpa [funext hget] using hx⟩
      · simpa using hlen.trans (hpoly_pair G k)
  · -- `BLCE ∈ NP (encPair encDigraph encNat)`
    refine mem_NP_of_check (p := pPair) (Decoder.pair (Decoder.list Decoder.unary) Decoder.bits)
      hBLCE_poly ?_ ?_
    · rintro ⟨G, k⟩ ⟨sL, xb⟩ h
      simp only [Bool.and_eq_true, decide_eq_true_eq, checkXinPhiK_eq_true_iff] at h
      obtain ⟨s, -, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
      refine ⟨h.1, s, ?_⟩
      exact ⟨_, (hP_eq G sL s k _ hdig).mp h.2⟩
    · rintro ⟨G, k⟩ ⟨hk2, s, x, hx⟩
      obtain ⟨hsL, hxb, hlen⟩ := hlen_sx G s x
      set sL := (List.range G.n).map fun i => if h : i < G.n then (s.block ⟨i, h⟩).val else 0
      set xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      refine ⟨(sL, xb), ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, checkXinPhiK_eq_true_iff]
        refine ⟨hk2, ?_⟩
        obtain ⟨s', hs'_le, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
        have hlab : ∀ u v : Fin G.n, (toDigraph G).Adj u v →
          updateLabel s' u v = updateLabel s u v := fun u v _ =>
            Bool.eq_iff_iff.mpr ((updateLabel_eq_true_iff s' u v).trans
              (((hs'_le v u).trans (by rw [hsL, hsL]; rfl)).trans
                (updateLabel_eq_true_iff s u v).symm))
        have hfeq := applySchedule_eq_of_updateLabel_eq (toDigraph G) s' s hlab
        refine (hP_eq G sL s' k _ hdig).mpr ?_
        change (fun i : Fin G.n => xb.getD i.val false) ∈
          limitCycleSet (applySchedule (conjunctiveFun (toDigraph G)) s') k
        rw [hfeq, show (fun i => xb.getD i.val false) = x from funext hxb]
        exact hx
      · rw [hpPair]
        have hle := hpoly_pair G k
        nlinarith
  · -- `SLCE ∈ NP (encPair encDigraph encNat)`
    refine mem_NP_of_check (p := pPair) (Decoder.pair (Decoder.list Decoder.unary) Decoder.bits)
      hSLCE_poly ?_ ?_
    · rintro ⟨G, k⟩ ⟨sL, xb⟩ h
      simp only [Bool.and_eq_true, decide_eq_true_eq, checkXinPhiK_eq_true_iff] at h
      obtain ⟨hseq_b, hk2, hphi⟩ := h
      obtain ⟨s, -, hs_eq, hdig⟩ := toDigraph_parallelDigraphInstance G sL
      have hseq : s.IsSequential := by
        intro u v huv
        have heq := (hs_eq u v).mp huv
        simp only [checkSeqScore, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne] at hseq_b
        rcases hseq_b u.val u.isLt v.val v.isLt with hval | hne
        · exact Fin.ext hval
        · exact absurd heq hne
      refine ⟨hk2, s, hseq, ?_⟩
      exact ⟨_, (hP_eq G sL s k _ hdig).mp hphi⟩
    · rintro ⟨G, k⟩ ⟨hk2, s, hseq, x, hx⟩
      obtain ⟨hsL, hxb, hlen⟩ := hlen_sx G s x
      set sL := (List.range G.n).map fun i => if h : i < G.n then (s.block ⟨i, h⟩).val else 0
      set xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      refine ⟨(sL, xb), ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, checkXinPhiK_eq_true_iff]
        refine ⟨?_, hk2, ?_⟩
        · simp only [checkSeqScore, List.all_eq_true, List.mem_range, Bool.or_eq_true,
            beq_iff_eq, bne_iff_ne]
          intro u hu v hv
          by_cases huv : u = v
          · exact Or.inl huv
          · right
            rw [hsL ⟨u, hu⟩, hsL ⟨v, hv⟩]
            intro heq
            exact huv (congrArg Fin.val (hseq (Fin.ext heq)))
        · obtain ⟨s', hs'_le, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
          have hlab : ∀ u v : Fin G.n, (toDigraph G).Adj u v →
            updateLabel s' u v = updateLabel s u v := fun u v _ =>
              Bool.eq_iff_iff.mpr ((updateLabel_eq_true_iff s' u v).trans
                (((hs'_le v u).trans (by rw [hsL, hsL]; rfl)).trans
                  (updateLabel_eq_true_iff s u v).symm))
          have hfeq := applySchedule_eq_of_updateLabel_eq (toDigraph G) s' s hlab
          refine (hP_eq G sL s' k _ hdig).mpr ?_
          change (fun i : Fin G.n => xb.getD i.val false) ∈
          limitCycleSet (applySchedule (conjunctiveFun (toDigraph G)) s') k
          rw [hfeq, show (fun i => xb.getD i.val false) = x from funext hxb]
          exact hx
      · rw [hpPair]; have hle := hpoly_pair G k; nlinarith
  · -- `kPLCE k ∈ NP encDigraph`
    have hk_poly : ComputableInPolyTime
        (fun q : DigraphInstance × List Bool => checkXinPhiK q.1 k q.2)
        (encPair encDigraph encBits) encBool :=
      lemma_xinPhiK_polyTime.comp (((fst encDigraph encBits).prod (const k)).prod
        (snd encDigraph encBits))
    refine mem_NP_of_check (p := Polynomial.X) Decoder.bits hk_poly ?_ ?_
    · intro G x h; exact ⟨_, (checkXinPhiK_eq_true_iff G k x).mp h⟩
    · rintro G ⟨x, hx⟩
      obtain ⟨hget, hlen⟩ := hlen_x G x
      refine ⟨(List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false,
        (checkXinPhiK_eq_true_iff G k _).mpr (by simpa [funext hget] using hx),
        by simpa using hlen⟩
  · -- `kBLCE k ∈ NP encDigraph`
    have hk_poly : ComputableInPolyTime
        (fun q : DigraphInstance × (List ℕ × List Bool) =>
          checkXinPhiK (parallelDigraphInstance q.1 q.2.1) k q.2.2)
        eDSB encBool :=
      lemma_xinPhiK_polyTime.comp
        (((computableInPolyTime_parallelDigraphInstance (fst encDigraph eSB)
            (snd encDigraph eSB).fst').prod
          (const k)).prod (snd encDigraph eSB).snd')
    refine mem_NP_of_check (p := pPair) (Decoder.pair (Decoder.list Decoder.unary) Decoder.bits)
      hk_poly ?_ ?_
    · rintro G ⟨sL, xb⟩ h
      rw [checkXinPhiK_eq_true_iff] at h
      obtain ⟨s, -, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
      refine ⟨s, ?_⟩
      exact ⟨_, (hP_eq G sL s k _ hdig).mp h⟩
    · rintro G ⟨s, x, hx⟩
      obtain ⟨hsL, hxb, hlen⟩ := hlen_sx G s x
      set sL := (List.range G.n).map fun i => if h : i < G.n then (s.block ⟨i, h⟩).val else 0
      set xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      refine ⟨(sL, xb), ?_, by rw [hpPair]; exact hlen⟩
      rw [checkXinPhiK_eq_true_iff]
      obtain ⟨s', hs'_le, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
      have hlab : ∀ u v : Fin G.n, (toDigraph G).Adj u v →
        updateLabel s' u v = updateLabel s u v := fun u v _ =>
          Bool.eq_iff_iff.mpr ((updateLabel_eq_true_iff s' u v).trans
            (((hs'_le v u).trans (by rw [hsL, hsL]; rfl)).trans
              (updateLabel_eq_true_iff s u v).symm))
      have hfeq := applySchedule_eq_of_updateLabel_eq (toDigraph G) s' s hlab
      refine (hP_eq G sL s' k _ hdig).mpr ?_
      change (fun i : Fin G.n => xb.getD i.val false) ∈
        limitCycleSet (applySchedule (conjunctiveFun (toDigraph G)) s') k
      rw [hfeq, show (fun i => xb.getD i.val false) = x from funext hxb]
      exact hx
  · -- `kSLCE k ∈ NP encDigraph`
    have hk_poly : ComputableInPolyTime
        (fun q : DigraphInstance × (List ℕ × List Bool) =>
          checkSeqScore q.1.n q.2.1 &&
            checkXinPhiK (parallelDigraphInstance q.1 q.2.1) k q.2.2)
        eDSB encBool := by
      have hseq : ComputableInPolyTime
          (fun q : DigraphInstance × (List ℕ × List Bool) => checkSeqScore q.1.n q.2.1)
          eDSB encBool := by
        unfold checkSeqScore
        have hn := computableInPolyTime_encDigraph_n.comp (fst encDigraph eSB)
        have hs := (snd encDigraph eSB).fst'
        refine allWithInput (range.comp hn) ?_
        refine allWithInput (range.comp (hn.comp (fst eDSB encUnary))) ?_
        have hu := (snd eDSB encUnary).comp (fst (encPair eDSB encUnary) encUnary)
        have hv := snd (encPair eDSB encUnary) encUnary
        have hs' := hs.comp ((fst eDSB encUnary).comp (fst (encPair eDSB encUnary) encUnary))
        exact bool_or' (unary_beq hu hv)
          (bool_not.comp (unary_beq (listGetDWithInput hs' hu 0) (listGetDWithInput hs' hv 0)))
      have hchk : ComputableInPolyTime
          (fun q : DigraphInstance × (List ℕ × List Bool) =>
            checkXinPhiK (parallelDigraphInstance q.1 q.2.1) k q.2.2)
          eDSB encBool :=
        lemma_xinPhiK_polyTime.comp
          (((computableInPolyTime_parallelDigraphInstance (fst encDigraph eSB)
              (snd encDigraph eSB).fst').prod
            (const k)).prod (snd encDigraph eSB).snd')
      exact bool_and' hseq hchk
    refine mem_NP_of_check (p := pPair) (Decoder.pair (Decoder.list Decoder.unary) Decoder.bits)
      hk_poly ?_ ?_
    · rintro G ⟨sL, xb⟩ h
      simp only [Bool.and_eq_true, checkXinPhiK_eq_true_iff] at h
      obtain ⟨hseq_b, hphi⟩ := h
      obtain ⟨s, -, hs_eq, hdig⟩ := toDigraph_parallelDigraphInstance G sL
      have hseq : s.IsSequential := by
        intro u v huv
        have heq := (hs_eq u v).mp huv
        simp only [checkSeqScore, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne] at hseq_b
        rcases hseq_b u.val u.isLt v.val v.isLt with hval | hne
        · exact Fin.ext hval
        · exact absurd heq hne
      refine ⟨s, hseq, ?_⟩
      exact ⟨_, (hP_eq G sL s k _ hdig).mp hphi⟩
    · rintro G ⟨s, hseq, x, hx⟩
      obtain ⟨hsL, hxb, hlen⟩ := hlen_sx G s x
      set sL := (List.range G.n).map fun i => if h : i < G.n then (s.block ⟨i, h⟩).val else 0
      set xb := (List.range G.n).map fun i => if h : i < G.n then x ⟨i, h⟩ else false
      refine ⟨(sL, xb), ?_, by rw [hpPair]; exact hlen⟩
      simp only [Bool.and_eq_true, checkXinPhiK_eq_true_iff]
      refine ⟨?_, ?_⟩
      · simp only [checkSeqScore, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne]
        intro u hu v hv
        by_cases huv : u = v
        · exact Or.inl huv
        · right; rw [hsL ⟨u, hu⟩, hsL ⟨v, hv⟩]
          exact fun heq => huv (congrArg Fin.val (hseq (Fin.ext heq)))
      · obtain ⟨s', hs'_le, -, hdig⟩ := toDigraph_parallelDigraphInstance G sL
        have hlab : ∀ u v : Fin G.n, (toDigraph G).Adj u v →
          updateLabel s' u v = updateLabel s u v := fun u v _ =>
            Bool.eq_iff_iff.mpr ((updateLabel_eq_true_iff s' u v).trans
              (((hs'_le v u).trans (by rw [hsL, hsL]; rfl)).trans
                (updateLabel_eq_true_iff s u v).symm))
        have hfeq := applySchedule_eq_of_updateLabel_eq (toDigraph G) s' s hlab
        refine (hP_eq G sL s' k _ hdig).mpr ?_
        change (fun i : Fin G.n => xb.getD i.val false) ∈
          limitCycleSet (applySchedule (conjunctiveFun (toDigraph G)) s') k
        rw [hfeq, show (fun i => xb.getD i.val false) = x from funext hxb]
        exact hx

end Papers.arxiv_2203_11361
