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

public import Papers.arxiv_2203_11361.ComplexityMembership
public import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
public import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary


/-!
# Construction and Polynomial-Time Computability for PLCE Reduction

Polynomial-time prime generation (`isPrimeBool`, `firstNPrimes`), unary/binary list arithmetic
(`listSumUnary`, `listProd`), and the `ExactThreeSAT → PLCE` reduction `plceReduction` for
Theorem `thm:SLCE-NP` of `arXiv:2203.11361`.

## Main definitions

* `Papers.arxiv_2203_11361.isPrimeBool`, `firstNPrimes`, `listSumUnary`, `listProd`:
  polynomial-time prime generation, unary list summation, and binary list product.
* `Papers.arxiv_2203_11361.plceReduction`: polynomial-time reduction from `ExactThreeSAT` to
  `PLCE`.

## Main results

* `Papers.arxiv_2203_11361.computableInPolyTime_plceReduction`: `plceReduction` is computable in
  polynomial time.
* `Papers.arxiv_2203_11361.plce_intervals`, `plce_partition`, `listProd_primes_dvd_iff`:
  structural interval and divisibility helpers for `mem_PLCE_plceReduction_iff`.
-/

public section

namespace Papers.arxiv_2203_11361

private theorem getElem_eq {α : Type*} {l : List α} {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time prime generation, unary sum, and binary product -/

/-- Unary trial-division primality test (via multiplication, avoiding division). -/
@[expose] def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
  (List.range p).all fun d =>
    decide (d < 2) || (List.range p).all fun q => !(d * q == p)

theorem isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ Nat.Prime p := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨hp2, h⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun d hd2 hdp hdvd => ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have hqp : q < p := by
      by_contra hge
      have : 2 * p ≤ d * q := Nat.mul_le_mul hd2 (Nat.le_of_not_lt hge)
      omega
    rcases h d hdp with hlt | hne
    · omega
    · exact hne q hqp hq.symm
  · intro hp
    refine ⟨hp.two_le, fun d hdp => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro q _ hmul
      have hdvd : d ∣ p := ⟨q, hmul.symm⟩
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

@[fun_prop]
theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  unfold isPrimeBool
  have h1 : ComputableInPolyTime (fun p : ℕ => decide (2 ≤ p)) encUnary encBool :=
    unary_le' (const 2) id'
  have h2 : ComputableInPolyTime
      (fun p : ℕ => (List.range p).all fun d =>
        decide (d < 2) || (List.range p).all fun q => !(d * q == p))
      encUnary encBool := by
    refine allWithInput (range.comp id') ?_
    have hlt : ComputableInPolyTime (fun x : ℕ × ℕ => decide (x.2 < 2))
        (encPair encUnary encUnary) encBool :=
      unary_lt' (snd encUnary encUnary) (const 2)
    have hinner : ComputableInPolyTime
        (fun x : ℕ × ℕ => (List.range x.1).all fun q => !(x.2 * q == x.1))
        (encPair encUnary encUnary) encBool := by
      refine allWithInput (range.comp (fst encUnary encUnary)) ?_
      let e := encPair encUnary encUnary
      let pP := (fst encUnary encUnary).comp (fst e encUnary)
      let pD := (snd encUnary encUnary).comp (fst e encUnary)
      let pQ := snd e encUnary
      exact bool_not.comp (unary_beq (unary_mul' pD pQ) pP)
    exact bool_or' hlt hinner
  exact bool_and' h1 h2

/-- Generate the first `N` primes in unary. -/
def firstNPrimes (N : ℕ) : List ℕ :=
  let allP := (List.range ((N + 1) * (2 * N + 4) + 1)).filter isPrimeBool
  (List.range N).map fun i => allP.getD i 2

theorem firstNPrimes_spec (N : ℕ) :
    (firstNPrimes N).length = N ∧
    (∀ i : ℕ, i < N → Nat.Prime ((firstNPrimes N).getD i 2)) ∧
    (firstNPrimes N).Nodup := by
  let M := (N + 1) * (2 * N + 4)
  let allP := (List.range (M + 1)).filter isPrimeBool
  have hallP_nodup : allP.Nodup := (List.nodup_range).filter _
  have hcard_le : N ≤ allP.length := by
    have h1 := Nat.le_card_primesLE_mul_log N
    have hlog : Nat.log 2 (N + 1) ≤ N := by
      have := Nat.log_lt_of_lt_pow (by omega : N + 1 ≠ 0) (Nat.lt_two_pow_self (n := N + 1))
      omega
    have hm_le : (N + 1) * (2 * Nat.log 2 (N + 1) + 4) ≤ M :=
      Nat.mul_le_mul_left (N + 1) (by omega)
    have hsub : Nat.primesLE ((N + 1) * (2 * Nat.log 2 (N + 1) + 4)) ⊆ Nat.primesLE M :=
      Nat.primesLE_mono hm_le
    have h2 : N ≤ (Nat.primesLE M).card := h1.trans (Finset.card_le_card hsub)
    have hset : allP.toFinset = Nat.primesLE M := by
      rw [Nat.primesLE_eq_filter_range]
      ext x
      simp only [allP, List.mem_toFinset, List.mem_filter, List.mem_range,
        isPrimeBool_eq_true_iff, Finset.mem_filter, Finset.mem_range]
    rw [← List.toFinset_card_of_nodup hallP_nodup, hset]
    exact h2
  have hget : ∀ (i : ℕ) (hi : i < N), allP.getD i 2 = allP[i]'(lt_of_lt_of_le hi hcard_le) :=
    fun i hi => List.getD_eq_getElem allP 2 (lt_of_lt_of_le hi hcard_le)
  have hlen : (firstNPrimes N).length = N := by simp [firstNPrimes]
  refine ⟨hlen, fun i hi => ?_, ?_⟩
  · have hEq : (firstNPrimes N).getD i 2 = allP[i]'(lt_of_lt_of_le hi hcard_le) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp only [firstNPrimes, List.getElem_map, List.getElem_range]
      exact hget i hi
    rw [hEq]
    have hmem : allP[i]'(lt_of_lt_of_le hi hcard_le) ∈ allP := List.getElem_mem _
    simp only [allP, List.mem_filter, isPrimeBool_eq_true_iff] at hmem
    exact hmem.2
  · rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [firstNPrimes, List.getElem_map, List.getElem_range] at hab
    have ha : a.val < N := by simpa [firstNPrimes] using a.isLt
    have hb : b.val < N := by simpa [firstNPrimes] using b.isLt
    rw [hget a.val ha, hget b.val hb] at hab
    have heq : (⟨a.val, lt_of_lt_of_le ha hcard_le⟩ : Fin allP.length) =
        ⟨b.val, lt_of_lt_of_le hb hcard_le⟩ :=
      (List.nodup_iff_injective_getElem.mp hallP_nodup) hab
    exact Fin.ext (congrArg (Fin.val : Fin allP.length → ℕ) heq)

@[fun_prop]
theorem computableInPolyTime_firstNPrimes :
    ComputableInPolyTime firstNPrimes encUnary (encList encUnary) := by
  unfold firstNPrimes
  have hbound : ComputableInPolyTime (fun N : ℕ => (N + 1) * (2 * N + 4) + 1) encUnary encUnary :=
    unary_add' (unary_mul' (unary_add' id' (const 1))
      (unary_add' (unary_mul' (const 2) id') (const 4))) (const 1)
  have hallP : ComputableInPolyTime
      (fun N : ℕ => (List.range ((N + 1) * (2 * N + 4) + 1)).filter isPrimeBool)
      encUnary (encList encUnary) :=
    (filter computableInPolyTime_isPrimeBool).comp (range.comp hbound)
  refine mapWithInput (range.comp id') ?_
  exact listGetDWithInput (hallP.comp (fst encUnary encUnary)) (snd encUnary encUnary) 2

/-- Sum of a list of unary naturals. -/
@[expose] def listSumUnary (l : List ℕ) : ℕ :=
  l.foldl (· + ·) 0

theorem listSumUnary_append (l₁ l₂ : List ℕ) :
    listSumUnary (l₁ ++ l₂) = listSumUnary l₁ + listSumUnary l₂ := by
  unfold listSumUnary
  suffices ∀ (m : List ℕ) (acc : ℕ), m.foldl (· + ·) acc = acc + m.foldl (· + ·) 0 by
    rw [List.foldl_append, this l₂ (l₁.foldl (· + ·) 0)]
  intro m
  induction m with
  | nil => intro acc; simp
  | cons a m ih =>
    intro acc
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + a), ih a]
    omega

@[fun_prop]
theorem computableInPolyTime_listSumUnary :
    ComputableInPolyTime listSumUnary (encList encUnary) encUnary := by
  unfold listSumUnary
  have hbound : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (· + ·) acc ≤ acc + (encList encUnary l).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append, length_frame,
        encUnary_apply, List.length_replicate]
      have := ih (acc + a)
      omega
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    id' (const 0) unary_add (B := fun l => (encList encUnary l).length) PolyBounded.self ?_
  intro l i _
  simp only [encUnary_apply, List.length_replicate]
  have h1 := hbound (l.take i) 0
  rw [Nat.zero_add] at h1
  refine h1.trans ?_
  conv_rhs => rw [← List.take_append_drop i l, encList_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Product of a list of binary naturals. -/
@[expose] def listProd (l : List ℕ) : ℕ :=
  l.foldl (· * ·) 1

theorem listProd_eq_prod (l : List ℕ) : listProd l = l.prod := by
  unfold listProd
  suffices ∀ (m : List ℕ) (acc : ℕ), m.foldl (· * ·) acc = acc * m.prod by
    simpa using this l 1
  intro m
  induction m with
  | nil => intro acc; simp
  | cons a m ih =>
    intro acc
    simp only [List.foldl_cons, List.prod_cons]
    rw [ih (acc * a), mul_assoc]

@[fun_prop]
theorem computableInPolyTime_listProd :
    ComputableInPolyTime listProd (encList encNat) encNat := by
  unfold listProd
  have hbound : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (· * ·) acc).size ≤ acc.size + (encList encNat l).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons, encList_cons, List.length_append, length_frame,
        encNat_apply, Nat.size_eq_bits_len]
      have h1 := ih (acc * a)
      have h2 := Nat.size_mul_le acc a
      omega
  refine foldl' (encA := encNat) (encL := encList encNat) (encB := encNat)
    id' (const 1) binary_mul (B := fun l => 1 + (encList encNat l).length)
    ((PolyBounded.const 1).add .self) ?_
  intro l i _
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have h1 := hbound (l.take i) 1
  have hsz1 : (1 : ℕ).size = 1 := by decide
  rw [hsz1] at h1
  refine h1.trans ?_
  have htake : (encList encNat (l.take i)).length ≤ (encList encNat l).length := by
    conv_rhs => rw [← List.take_append_drop i l, encList_append, List.length_append]
    exact Nat.le_add_right _ _
  omega

/-! ### Prime-cycle reduction from `ExactThreeSAT` to `PLCE` -/

/-- Prefix sum of the first `k` entries of `ps` (fallback `2`). -/
@[expose] def primePrefixSum (ps : List ℕ) (k : ℕ) : ℕ :=
  listSumUnary ((List.range k).map fun r => ps.getD r 2)

theorem primePrefixSum_zero (ps : List ℕ) : primePrefixSum ps 0 = 0 := rfl

theorem primePrefixSum_succ (ps : List ℕ) (k : ℕ) :
    primePrefixSum ps (k + 1) = primePrefixSum ps k + ps.getD k 2 := by
  simp only [primePrefixSum, List.range_succ, List.map_append, List.map_singleton,
    listSumUnary_append]
  simp [listSumUnary]

theorem primePrefixSum_mono (ps : List ℕ) {a b : ℕ} (h : a ≤ b) :
    primePrefixSum ps a ≤ primePrefixSum ps b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, primePrefixSum_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- Start index of variable cycle `Λ_{i, b}`. -/
@[expose] def varStart (ps : List ℕ) (i : ℕ) (b : Bool) : ℕ :=
  2 * primePrefixSum ps i + if b then 0 else ps.getD i 2

/-- Start index of clause-literal cycle `M_{j, ℓ}`. -/
@[expose] def clStart (n : ℕ) (ps : List ℕ) (j ℓ : ℕ) : ℕ :=
  2 * primePrefixSum ps n + 3 * (primePrefixSum ps (n + j) - primePrefixSum ps n) +
    ℓ * ps.getD (n + j) 2

/-- Total number of vertices in `D^ψ`. -/
@[expose] def plceTotalVerts (n m : ℕ) (ps : List ℕ) : ℕ :=
  clStart n ps m 0

/-- Directed cycle arc predicate on the interval `[s, s + L)`. -/
@[expose] def cycleArc (s L u v : ℕ) : Bool :=
  decide (s ≤ u) && decide (u < s + L) &&
  ((decide (u + 1 < s + L) && (v == u + 1)) || ((u + 1 == s + L) && (v == s)))

theorem cycleArc_eq_true_iff {s L u v : ℕ} (hL : 0 < L) :
    cycleArc s L u v = true ↔ ∃ t < L, u = s + t ∧ v = s + (t + 1) % L := by
  simp only [cycleArc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hsu, huL⟩, ⟨h1, rfl⟩ | ⟨h1, hv⟩⟩
    · refine ⟨u - s, by omega, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨u - s, by omega, by omega, ?_⟩
      rw [show u - s + 1 = L by omega, Nat.mod_self]; omega
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h1 : t + 1 < L
    · left; refine ⟨by omega, ?_⟩; rw [Nat.mod_eq_of_lt h1]; omega
    · right; refine ⟨by omega, ?_⟩; rw [show t + 1 = L by omega, Nat.mod_self]; omega

/-- Adjacency predicate for the PLCE reduction digraph `D^ψ`. -/
@[expose] def plceAdj (n : ℕ) (ψ : CNF ℕ) (ps : List ℕ) (u v : ℕ) : Bool :=
  ((List.range n).any fun i =>
    cycleArc (varStart ps i true) (ps.getD i 2) u v ||
    cycleArc (varStart ps i false) (ps.getD i 2) u v) ||
  ((List.range ψ.length).any fun j =>
    let c := ψ.getD j []
    (List.range 3).any fun ℓ =>
      let lit := c.getD ℓ (0, true)
      let sM := clStart n ps j ℓ
      let sL := varStart ps lit.1 lit.2
      cycleArc sM (ps.getD (n + j) 2) u v || (u == sL && v == sM))

theorem plceAdj_eq_true_iff (n : ℕ) (ψ : CNF ℕ) (ps : List ℕ) (u v : ℕ) :
    plceAdj n ψ ps u v = true ↔
      (∃ i < n,
        cycleArc (varStart ps i true) (ps.getD i 2) u v = true ∨
        cycleArc (varStart ps i false) (ps.getD i 2) u v = true) ∨
      (∃ j < ψ.length, ∃ ℓ < 3,
        let lit := (ψ.getD j []).getD ℓ (0, true)
        cycleArc (clStart n ps j ℓ) (ps.getD (n + j) 2) u v = true ∨
        (u == varStart ps lit.1 lit.2 && v == clStart n ps j ℓ) = true) := by
  simp only [plceAdj, Bool.or_eq_true, List.any_eq_true, List.mem_range]

/-- Fixed YES instance for `PLCE` (directed 2-cycle, `k = 2`). -/
@[expose] def plceYesInst : DigraphInstance × ℕ :=
  ({ n := 2, adj := fun i j => decide (i ≠ j) }, 2)

/-- Fixed NO instance for `PLCE` (1-vertex empty digraph, `k = 2`). -/
@[expose] def plceNoInst : DigraphInstance × ℕ :=
  ({ n := 1, adj := fun _ _ => false }, 2)

/-- The polynomial-time reduction `plceReduction : CNF ℕ → DigraphInstance × ℕ` (`thm:SLCE-NP`). -/
@[expose] def plceReduction (φ : CNF ℕ) : DigraphInstance × ℕ :=
  if !(φ.all fun c => c.length == 3) then plceNoInst
  else if φ.length == 0 then plceYesInst
  else
    let ψ := CNF.compact φ
    let n := φ.vars.length
    let m := φ.length
    let ps := firstNPrimes (n + m)
    ({ n := plceTotalVerts n m ps
       adj := fun u v => plceAdj n ψ ps u.val v.val },
     listProd ps)

theorem plceReduction_of_not_valid {φ : CNF ℕ} (h : ¬∀ c ∈ φ, c.length = 3) :
    plceReduction φ = plceNoInst := by
  have hb : (φ.all fun c => c.length == 3) = false := by
    rw [Bool.eq_false_iff]; intro ht
    exact h (by simpa [List.all_eq_true, beq_iff_eq] using ht)
  simp only [plceReduction, hb, Bool.not_false, ↓reduceIte]

theorem plceReduction_of_empty {φ : CNF ℕ} (hvalid : ∀ c ∈ φ, c.length = 3)
    (hempty : φ.length = 0) : plceReduction φ = plceYesInst := by
  have hvb : (φ.all fun c => c.length == 3) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hvalid
  have heb : (φ.length == 0) = true := beq_iff_eq.mpr hempty
  simp only [plceReduction, hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heb]

theorem plceReduction_of_valid_nonempty {φ : CNF ℕ} (hvalid : ∀ c ∈ φ, c.length = 3)
    (hne : φ.length ≠ 0) :
    plceReduction φ =
      let ψ := CNF.compact φ
      let n := φ.vars.length
      let m := φ.length
      let ps := firstNPrimes (n + m)
      ({ n := plceTotalVerts n m ps
         adj := fun u v => plceAdj n ψ ps u.val v.val },
       listProd ps) := by
  have hvb : (φ.all fun c => c.length == 3) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hvalid
  have heb : (φ.length == 0) = false := beq_false_of_ne hne
  simp only [plceReduction, hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heb]

theorem plceYesInst_mem : plceYesInst ∈ PLCE := by
  rw [show plceYesInst = (plceYesInst.1, plceYesInst.2) from rfl, mem_PLCE_iff]
  dsimp only [plceYesInst]
  refine ⟨le_rfl, fun i => decide (i.val = 0), mem_limitCycleSet_iff.mpr ⟨by omega, ?_, ?_⟩⟩
  · funext i
    fin_cases i <;> decide
  · intro r hr hrl hfr
    have hr1 : r = 1 := by omega
    subst hr1
    have h0 := congrFun hfr ⟨0, by omega⟩
    revert h0; decide

theorem plceNoInst_not_mem : plceNoInst ∉ PLCE := by
  rintro ⟨_, x, hx⟩
  obtain ⟨_, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx
  have h1 : ∀ y : Fin plceNoInst.1.n → Bool,
      instanceConjunctiveFun plceNoInst.1 y = fun _ => true := by
    intro y
    funext i
    change conjunctiveFun (toDigraph plceNoInst.1) y i = true
    rw [conjunctiveFun_eq_true]
    intro u huv
    exact absurd huv (by change ¬false = true; decide)
  have h2 : (instanceConjunctiveFun plceNoInst.1)^[2] x = fun _ => true := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1]
  have hx_eq : x = fun _ => true := by
    change (instanceConjunctiveFun plceNoInst.1)^[2] x = x at hfk
    rw [← hfk, h2]
  exact hmin 1 Nat.one_pos (by dsimp only [plceNoInst]; omega)
    (by rw [Function.iterate_one, hx_eq, h1])

/-! ### Polynomial-time computability of `plceReduction` -/

private theorem computableInPolyTime_primePrefixSum :
    ComputableInPolyTime (fun p : List ℕ × ℕ => primePrefixSum p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold primePrefixSum
  refine computableInPolyTime_listSumUnary.comp ?_
  refine mapWithInput (range.comp (snd (encList encUnary) encUnary)) ?_
  exact listGetDWithInput
    ((fst (encList encUnary) encUnary).comp (fst (encPair (encList encUnary) encUnary) encUnary))
    (snd (encPair (encList encUnary) encUnary) encUnary) 2

private theorem computableInPolyTime_varStart :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × Bool => varStart p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encBool) encUnary := by
  unfold varStart
  let e := encPair (encList encUnary) encUnary
  have hps' := (fst (encList encUnary) encUnary).comp (fst e encBool)
  have hi' := (snd (encList encUnary) encUnary).comp (fst e encBool)
  have hb' := snd e encBool
  exact unary_add' (unary_mul' (const 2) (computableInPolyTime_primePrefixSum.comp (hps'.prod hi')))
    (hb'.ite' (const 0) (listGetDWithInput hps' hi' 2))

private theorem computableInPolyTime_clStart :
    ComputableInPolyTime (fun p : ((ℕ × List ℕ) × ℕ) × ℕ => clStart p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encUnary := by
  unfold clStart
  let e1 := encPair encUnary (encList encUnary)
  let e2 := encPair e1 encUnary
  have pN := (fst encUnary (encList encUnary)).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have pPs := (snd encUnary (encList encUnary)).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have pJ := (snd e1 encUnary).comp (fst e2 encUnary)
  have pL := snd e2 encUnary
  have hpn := computableInPolyTime_primePrefixSum.comp (pPs.prod pN)
  have hpnj := computableInPolyTime_primePrefixSum.comp (pPs.prod (unary_add' pN pJ))
  exact unary_add'
    (unary_add' (unary_mul' (const 2) hpn) (unary_mul' (const 3) (unary_sub' hpnj hpn)))
    (unary_mul' pL (listGetDWithInput pPs (unary_add' pN pJ) 2))

private theorem computableInPolyTime_cycleArc :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => cycleArc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by
  unfold cycleArc
  let e1 := encPair encUnary encUnary
  let e2 := encPair e1 encUnary
  have pS := (fst encUnary encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have pL := (snd encUnary encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have pU := (snd e1 encUnary).comp (fst e2 encUnary)
  have pV := snd e2 encUnary
  have pSL := unary_add' pS pL
  have pU1 := unary_add' pU (const 1)
  exact bool_and' (bool_and' (unary_le' pS pU) (unary_lt' pU pSL))
    (bool_or' (bool_and' (unary_lt' pU1 pSL) (unary_beq pV pU1))
      (bool_and' (unary_beq pU1 pSL) (unary_beq pV pS)))

theorem computableInPolyTime_plceReduction :
    ComputableInPolyTime plceReduction encCNF (encPair encDigraph encNat) := by
  unfold plceReduction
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
  have hps : ComputableInPolyTime (fun φ : CNF ℕ => firstNPrimes (φ.vars.length + φ.length))
      encCNF (encList encUnary) :=
    computableInPolyTime_firstNPrimes.comp (unary_add' hn hm)
  have hV : ComputableInPolyTime
      (fun φ : CNF ℕ => plceTotalVerts φ.vars.length φ.length
        (firstNPrimes (φ.vars.length + φ.length))) encCNF encUnary := by
    have heq : (fun φ : CNF ℕ => plceTotalVerts φ.vars.length φ.length
        (firstNPrimes (φ.vars.length + φ.length))) =
        fun φ => 2 * primePrefixSum (firstNPrimes (φ.vars.length + φ.length)) φ.vars.length +
          3 * (primePrefixSum (firstNPrimes (φ.vars.length + φ.length))
            (φ.vars.length + φ.length) -
            primePrefixSum (firstNPrimes (φ.vars.length + φ.length)) φ.vars.length) +
          0 * (firstNPrimes (φ.vars.length + φ.length)).getD (φ.vars.length + φ.length) 2 := by
      funext φ; rfl
    rw [heq]
    have hpn := computableInPolyTime_primePrefixSum.comp (hps.prod hn)
    have hpnj := computableInPolyTime_primePrefixSum.comp (hps.prod (unary_add' hn hm))
    exact unary_add'
      (unary_add' (unary_mul' (const 2) hpn) (unary_mul' (const 3) (unary_sub' hpnj hpn)))
      (unary_mul' (const 0) (listGetDWithInput hps (unary_add' hn hm) 2))
  have hG : ComputableInPolyTime
      (fun φ : CNF ℕ => ({
        n := plceTotalVerts φ.vars.length φ.length (firstNPrimes (φ.vars.length + φ.length))
        adj := fun u v => plceAdj φ.vars.length (CNF.compact φ)
          (firstNPrimes (φ.vars.length + φ.length)) u.val v.val } : DigraphInstance))
      encCNF encDigraph := by
    refine computableInPolyTime_encDigraph_mk hV ?_
    unfold plceAdj
    let eUV := encPair (encPair encCNF encUnary) encUnary
    have pφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.1) eUV encCNF :=
      (fst encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
    have pU : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2) eUV encUnary :=
      (snd encCNF encUnary).comp (fst (encPair encCNF encUnary) encUnary)
    have pV : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.2) eUV encUnary :=
      snd (encPair encCNF encUnary) encUnary
    have hn' := hn.comp pφ
    have hψ' := hψ.comp pφ
    have hps' := hps.comp pφ
    have hpart1 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (List.range p.1.1.vars.length).any fun i =>
            cycleArc (varStart (firstNPrimes (p.1.1.vars.length + p.1.1.length)) i true)
              ((firstNPrimes (p.1.1.vars.length + p.1.1.length)).getD i 2) p.1.2 p.2 ||
            cycleArc (varStart (firstNPrimes (p.1.1.vars.length + p.1.1.length)) i false)
              ((firstNPrimes (p.1.1.vars.length + p.1.1.length)).getD i 2) p.1.2 p.2)
        eUV encBool := by
      refine anyWithInput (range.comp hn') ?_
      have qP := fst eUV encUnary
      have qI := snd eUV encUnary
      have qPs := hps'.comp qP
      have qU := pU.comp qP
      have qV := pV.comp qP
      have qLen := listGetDWithInput qPs qI 2
      have qST := computableInPolyTime_varStart.comp ((qPs.prod qI).prod (const true))
      have qSF := computableInPolyTime_varStart.comp ((qPs.prod qI).prod (const false))
      exact bool_or'
        (computableInPolyTime_cycleArc.comp (((qST.prod qLen).prod qU).prod qV))
        (computableInPolyTime_cycleArc.comp (((qSF.prod qLen).prod qU).prod qV))
    have hpart2 : ComputableInPolyTime
        (fun p : (CNF ℕ × ℕ) × ℕ =>
          (List.range (CNF.compact p.1.1).length).any fun j =>
            let c := (CNF.compact p.1.1).getD j []
            (List.range 3).any fun ℓ =>
              let lit := c.getD ℓ (0, true)
              let sM := clStart p.1.1.vars.length
                (firstNPrimes (p.1.1.vars.length + p.1.1.length)) j ℓ
              let sL := varStart (firstNPrimes (p.1.1.vars.length + p.1.1.length)) lit.1 lit.2
              cycleArc sM ((firstNPrimes (p.1.1.vars.length + p.1.1.length)).getD
                (p.1.1.vars.length + j) 2) p.1.2 p.2 || (p.1.2 == sL && p.2 == sM))
        eUV encBool := by
      refine anyWithInput (range.comp ((length_list (encClause encUnary)).comp hψ')) ?_
      let eJ := encPair eUV encUnary
      refine anyWithInput (range.comp (const 3)) ?_
      have rJ := fst eJ encUnary
      have rL := snd eJ encUnary
      have rP := (fst eUV encUnary).comp rJ
      have rJidx := (snd eUV encUnary).comp rJ
      have rN := hn'.comp rP
      have rPs := hps'.comp rP
      have rΨ := hψ'.comp rP
      have rU := pU.comp rP
      have rV := pV.comp rP
      have rC := listGetDWithInput rΨ rJidx []
      have rLit := listGetDWithInput rC rL (0, true)
      have rLit1 := (fst encUnary encBool).comp rLit
      have rLit2 := (snd encUnary encBool).comp rLit
      have rSM := computableInPolyTime_clStart.comp (((rN.prod rPs).prod rJidx).prod rL)
      have rSL := computableInPolyTime_varStart.comp ((rPs.prod rLit1).prod rLit2)
      have rLen := listGetDWithInput rPs (unary_add' rN rJidx) 2
      exact bool_or' (computableInPolyTime_cycleArc.comp (((rSM.prod rLen).prod rU).prod rV))
        (bool_and' (unary_beq rU rSL) (unary_beq rV rSM))
    exact bool_or' hpart1 hpart2
  have hk : ComputableInPolyTime
      (fun φ : CNF ℕ => listProd (firstNPrimes (φ.vars.length + φ.length))) encCNF encNat :=
    computableInPolyTime_listProd.comp
      (((map unary_to_binary).comp hps).of_enc_eq (fun _ => by simp))
  exact hvalid.ite' (const plceNoInst) (hzero.ite' (const plceYesInst) (hG.prod hk))

/-! ### Correctness of `plceReduction` -/

/-- Exact disjointness and partition structure of the prime-cycle intervals. -/
theorem plce_intervals {n m : ℕ} {ps : List ℕ} :
    (∀ i < n, varStart ps i true + ps.getD i 2 = varStart ps i false ∧
      varStart ps i false + ps.getD i 2 = varStart ps (i + 1) true) ∧
    (∀ j < m, clStart n ps j 0 + ps.getD (n + j) 2 = clStart n ps j 1 ∧
      clStart n ps j 1 + ps.getD (n + j) 2 = clStart n ps j 2 ∧
      clStart n ps j 2 + ps.getD (n + j) 2 = clStart n ps (j + 1) 0) ∧
    (∀ i < n, ∀ b : Bool, varStart ps i b + ps.getD i 2 ≤ 2 * primePrefixSum ps n) ∧
    (∀ j < m, ∀ ℓ < 3, 2 * primePrefixSum ps n ≤ clStart n ps j ℓ ∧
      clStart n ps j ℓ + ps.getD (n + j) 2 ≤ plceTotalVerts n m ps) ∧
    (∀ i₁ < n, ∀ b₁ : Bool, ∀ i₂ < n, ∀ b₂ : Bool, (i₁, b₁) ≠ (i₂, b₂) →
      varStart ps i₁ b₁ + ps.getD i₁ 2 ≤ varStart ps i₂ b₂ ∨
      varStart ps i₂ b₂ + ps.getD i₂ 2 ≤ varStart ps i₁ b₁) ∧
    (∀ j₁ < m, ∀ ℓ₁ < 3, ∀ j₂ < m, ∀ ℓ₂ < 3, (j₁, ℓ₁) ≠ (j₂, ℓ₂) →
      clStart n ps j₁ ℓ₁ + ps.getD (n + j₁) 2 ≤ clStart n ps j₂ ℓ₂ ∨
      clStart n ps j₂ ℓ₂ + ps.getD (n + j₂) 2 ≤ clStart n ps j₁ ℓ₁) := by
  have hvar : ∀ i < n, varStart ps i true + ps.getD i 2 = varStart ps i false ∧
      varStart ps i false + ps.getD i 2 = varStart ps (i + 1) true := fun i _ => by
    simp only [varStart, ↓reduceIte, Bool.false_eq_true, primePrefixSum_succ]; omega
  have hcl : ∀ j < m, clStart n ps j 0 + ps.getD (n + j) 2 = clStart n ps j 1 ∧
      clStart n ps j 1 + ps.getD (n + j) 2 = clStart n ps j 2 ∧
      clStart n ps j 2 + ps.getD (n + j) 2 = clStart n ps (j + 1) 0 := by
    intro j _
    have hmon := primePrefixSum_mono ps (Nat.le_add_right n j)
    have hsucc : primePrefixSum ps (n + (j + 1)) = primePrefixSum ps (n + j) + ps.getD (n + j) 2 :=
      by rw [show n + (j + 1) = (n + j) + 1 by omega, primePrefixSum_succ]
    simp only [clStart, hsucc]
    omega
  have hvar_le : ∀ i < n, ∀ b : Bool, varStart ps i b + ps.getD i 2 ≤ 2 * primePrefixSum ps n := by
    intro i hi b
    have h1 := primePrefixSum_mono ps (show i + 1 ≤ n by omega)
    rw [primePrefixSum_succ] at h1
    cases b <;> simp only [varStart, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hcl_bounds : ∀ j < m, ∀ ℓ < 3, 2 * primePrefixSum ps n ≤ clStart n ps j ℓ ∧
      clStart n ps j ℓ + ps.getD (n + j) 2 ≤ plceTotalVerts n m ps := by
    intro j hj ℓ hℓ
    have h1 := primePrefixSum_mono ps (Nat.le_add_right n j)
    have h2 := primePrefixSum_mono ps (show n + j + 1 ≤ n + m by omega)
    rw [primePrefixSum_succ] at h2
    simp only [clStart, plceTotalVerts]
    have h3 : ℓ * ps.getD (n + j) 2 + ps.getD (n + j) 2 ≤ 3 * ps.getD (n + j) 2 := by
      have : (ℓ + 1) * ps.getD (n + j) 2 ≤ 3 * ps.getD (n + j) 2 :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  have hvar_disj : ∀ i₁ < n, ∀ b₁ : Bool, ∀ i₂ < n, ∀ b₂ : Bool, (i₁, b₁) ≠ (i₂, b₂) →
      varStart ps i₁ b₁ + ps.getD i₁ 2 ≤ varStart ps i₂ b₂ ∨
      varStart ps i₂ b₂ + ps.getD i₂ 2 ≤ varStart ps i₁ b₁ := by
    intro i₁ _ b₁ i₂ _ b₂ hne
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · left
      have h1 := primePrefixSum_mono ps (show i₁ + 1 ≤ i₂ by omega)
      rw [primePrefixSum_succ] at h1
      cases b₁ <;> cases b₂ <;> simp only [varStart, ↓reduceIte, Bool.false_eq_true] <;> omega
    · have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
      cases b₁ <;> cases b₂
      · exact absurd rfl hb
      · right; simp only [varStart, ↓reduceIte, Bool.false_eq_true]; omega
      · left; simp only [varStart, ↓reduceIte, Bool.false_eq_true]; omega
      · exact absurd rfl hb
    · right
      have h1 := primePrefixSum_mono ps (show i₂ + 1 ≤ i₁ by omega)
      rw [primePrefixSum_succ] at h1
      cases b₁ <;> cases b₂ <;> simp only [varStart, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hcl_disj : ∀ j₁ < m, ∀ ℓ₁ < 3, ∀ j₂ < m, ∀ ℓ₂ < 3, (j₁, ℓ₁) ≠ (j₂, ℓ₂) →
      clStart n ps j₁ ℓ₁ + ps.getD (n + j₁) 2 ≤ clStart n ps j₂ ℓ₂ ∨
      clStart n ps j₂ ℓ₂ + ps.getD (n + j₂) 2 ≤ clStart n ps j₁ ℓ₁ := by
    intro j₁ _ ℓ₁ hℓ₁ j₂ _ ℓ₂ hℓ₂ hne
    have hm1 := primePrefixSum_mono ps (Nat.le_add_right n j₁)
    have hm2 := primePrefixSum_mono ps (Nat.le_add_right n j₂)
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · left
      have h1 := primePrefixSum_mono ps (show n + j₁ + 1 ≤ n + j₂ by omega)
      rw [primePrefixSum_succ] at h1
      have h3 : ℓ₁ * ps.getD (n + j₁) 2 + ps.getD (n + j₁) 2 ≤ 3 * ps.getD (n + j₁) 2 := by
        have := Nat.mul_le_mul_right (ps.getD (n + j₁) 2) (show ℓ₁ + 1 ≤ 3 by omega)
        linarith
      simp only [clStart]; omega
    · have hℓne : ℓ₁ ≠ ℓ₂ := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hℓne with hlt | hgt
      · left
        have := Nat.mul_le_mul_right (ps.getD (n + j₁) 2) (show ℓ₁ + 1 ≤ ℓ₂ by omega)
        simp only [clStart]; linarith
      · right
        have := Nat.mul_le_mul_right (ps.getD (n + j₁) 2) (show ℓ₂ + 1 ≤ ℓ₁ by omega)
        simp only [clStart]; linarith
    · right
      have h1 := primePrefixSum_mono ps (show n + j₂ + 1 ≤ n + j₁ by omega)
      rw [primePrefixSum_succ] at h1
      have h3 : ℓ₂ * ps.getD (n + j₂) 2 + ps.getD (n + j₂) 2 ≤ 3 * ps.getD (n + j₂) 2 := by
        have := Nat.mul_le_mul_right (ps.getD (n + j₂) 2) (show ℓ₂ + 1 ≤ 3 by omega)
        linarith
      simp only [clStart]; omega
  exact ⟨hvar, hcl, hvar_le, hcl_bounds, hvar_disj, hcl_disj⟩

theorem plce_partition {n m : ℕ} {ps : List ℕ} {u : ℕ}
    (hu : u < plceTotalVerts n m ps) :
    (∃ i < n, ∃ b : Bool, varStart ps i b ≤ u ∧ u < varStart ps i b + ps.getD i 2) ∨
    (∃ j < m, ∃ ℓ < 3, clStart n ps j ℓ ≤ u ∧ u < clStart n ps j ℓ + ps.getD (n + j) 2) := by
  by_cases hvar : u < 2 * primePrefixSum ps n
  · left
    have hstep : ∀ k : ℕ, u < 2 * primePrefixSum ps k →
        ∃ i < k, ∃ b : Bool, varStart ps i b ≤ u ∧ u < varStart ps i b + ps.getD i 2 := by
      intro k
      induction k with
      | zero => simp [primePrefixSum_zero]
      | succ k ih =>
        intro hk
        by_cases hprev : u < 2 * primePrefixSum ps k
        · obtain ⟨i, hi, b, h1, h2⟩ := ih hprev
          exact ⟨i, by omega, b, h1, h2⟩
        · rw [primePrefixSum_succ] at hk
          by_cases hmid : u < varStart ps k false
          · exact ⟨k, Nat.lt_succ_self k, true, by simp only [varStart, ↓reduceIte]; omega,
              by simp only [varStart, ↓reduceIte, Bool.false_eq_true] at hmid ⊢; omega⟩
          · exact ⟨k, Nat.lt_succ_self k, false, by omega,
              by simp only [varStart, Bool.false_eq_true, ↓reduceIte] at hmid ⊢; omega⟩
    exact hstep n hvar
  · right
    have hstep : ∀ k : ℕ, u < clStart n ps k 0 →
        ∃ j < k, ∃ ℓ < 3, clStart n ps j ℓ ≤ u ∧ u < clStart n ps j ℓ + ps.getD (n + j) 2 := by
      intro k
      induction k with
      | zero => simp [clStart]; omega
      | succ k ih =>
        intro hk
        by_cases hprev : u < clStart n ps k 0
        · obtain ⟨j, hj, ℓ, hℓ, h1, h2⟩ := ih hprev
          exact ⟨j, by omega, ℓ, hℓ, h1, h2⟩
        · have hmon := primePrefixSum_mono ps (Nat.le_add_right n k)
          have hsucc : primePrefixSum ps (n + (k + 1)) =
              primePrefixSum ps (n + k) + ps.getD (n + k) 2 := by
            rw [show n + (k + 1) = (n + k) + 1 by omega, primePrefixSum_succ]
          simp only [clStart, hsucc] at hk hprev
          by_cases h1 : u < clStart n ps k 1
          · exact ⟨k, Nat.lt_succ_self k, 0, by omega, by simp only [clStart]; omega,
              by simp only [clStart] at h1 ⊢; omega⟩
          · by_cases h2 : u < clStart n ps k 2
            · exact ⟨k, Nat.lt_succ_self k, 1, by omega, by simp only [clStart] at h1 ⊢; omega,
                by simp only [clStart] at h2 ⊢; omega⟩
            · exact ⟨k, Nat.lt_succ_self k, 2, by omega, by simp only [clStart] at h2 ⊢; omega,
                by simp only [clStart]; omega⟩
    exact hstep m hu

/-- Helper: product of pairwise distinct primes divides `t` iff each prime divides `t`. -/
theorem listProd_primes_dvd_iff {ps : List ℕ} (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p) (t : ℕ) :
    listProd ps ∣ t ↔ ∀ p ∈ ps, p ∣ t := by
  rw [listProd_eq_prod]
  induction ps with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    have ha : Nat.Prime a := hp a (List.mem_cons_self ..)
    have hl : ∀ p ∈ l, Nat.Prime p := fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    have hcop : Nat.Coprime a l.prod := by
      have haux : ∀ m : List ℕ, (∀ p ∈ m, Nat.Prime p) → a ∉ m → Nat.Coprime a m.prod := by
        intro m
        induction m with
        | nil => intro _ _; exact Nat.coprime_one_right a
        | cons b m' ihm =>
          intro hm hnot
          rw [List.prod_cons]
          have hb : Nat.Prime b := hm b (List.mem_cons_self ..)
          have hne : a ≠ b := fun heq => hnot (heq ▸ List.mem_cons_self ..)
          have hcb : Nat.Coprime a b := (ha.coprime_iff_not_dvd).mpr fun hdvd =>
            hne ((hb.dvd_iff_eq ha.ne_one).mp hdvd).symm
          exact hcb.mul_right (ihm (fun p hp' => hm p (List.mem_cons_of_mem _ hp'))
            fun hm' => hnot (List.mem_cons_of_mem _ hm'))
      exact haux l hl hnd.1
    simp only [List.prod_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih hnd.2 hl]
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩


end Papers.arxiv_2203_11361
