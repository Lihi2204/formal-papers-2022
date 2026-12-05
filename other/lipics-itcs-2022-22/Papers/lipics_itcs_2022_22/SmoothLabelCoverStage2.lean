module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.SmoothLabelCoverStage1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Label Cover Reduction Pipeline — Stage 4 (Section 2.4)

Implements the bi-regular incidence Label Cover (`biregIncidence`), its gap-free mixed-radix
`k`-fold parallel repetition (`radixPow`), and the combined Stage 1–4 pipeline `baseBipartite`
with polynomial-time certificate and Holenstein parallel repetition soundness bound.
-/

public section

namespace Papers.lipics_itcs_2022_22

namespace SLCStage

open Finset Cslib Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Stage 4a: Bi-regular incidence Label Cover -/

/-- Stage 4a: incidence Label Cover `I = incidence allAlpPairs (a0, a0) h`. -/
noncomputable def biregIncidence (h : Graph (Alp → Alp → Bool)) : Graph (Alp × Alp → Alp) :=
  LabelCoverIncidence.incidence allAlpPairs (a0, a0) h

/-- Stage 4a is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_biregIncidence :
    ComputableInPolyTime biregIncidence
      (Graph.encoding encAlpTable) (Graph.encoding (encPi encAlp)) := by
  have hred := LabelCoverIncidence.isPolyTime_reduce allAlpPairs a0 a1 encAlp
  -- Prove directly using `incidence`'s definition:
  have hrep1 : ComputableInPolyTime
      (fun c : Alp → Alp → Bool => fun p : Alp × Alp =>
        (LabelCoverIncidence.repair allAlpPairs (a0, a0) c p).1)
      encAlpTable (encPi encAlp) := .of_finite _
  have hrep2 : ComputableInPolyTime
      (fun c : Alp → Alp → Bool => fun p : Alp × Alp =>
        (LabelCoverIncidence.repair allAlpPairs (a0, a0) c p).2)
      encAlpTable (encPi encAlp) := .of_finite _
  have hblk : ComputableInPolyTime
      (fun p : Edge (Alp → Alp → Bool) × ℕ =>
        LabelCoverIncidence.block allAlpPairs (a0, a0) p.1 p.2)
      (encPair (Edge.encoding encAlpTable) encUnary)
      (encList (Edge.encoding (encPi encAlp))) := by
    unfold LabelCoverIncidence.block
    have hi := ComputableInPolyTime.snd (Edge.encoding encAlpTable) encUnary
    have hd := ComputableInPolyTime.fst (Edge.encoding encAlpTable) encUnary
    have he1 := Edge.isPolyTime_mk hi (Edge.isPolyTime_src hd)
      (hrep1.comp (Edge.isPolyTime_constraint hd))
    have he2 := Edge.isPolyTime_mk hi (Edge.isPolyTime_dst hd)
      (hrep2.comp (Edge.isPolyTime_constraint hd))
    exact ComputableInPolyTime.cons' he1 (ComputableInPolyTime.cons' he2 (.const []))
  unfold biregIncidence LabelCoverIncidence.incidence
  refine Graph.isPolyTime_mk
    (ComputableInPolyTime.unary_add' (Graph.isPolyTime_vertices .id')
      ((ComputableInPolyTime.length_list (Edge.encoding encAlpTable)).comp
        (Graph.isPolyTime_edges .id')))
    (ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx (Edge.encoding encAlpTable)).comp
        (Graph.isPolyTime_edges .id'))
      (hblk.comp (.snd _ _)))

/-- Endpoints of `biregIncidence h` satisfy `src < h.edges.length` and `dst < h.vertices`. -/
theorem endpoints_biregIncidence {h : Graph (Alp → Alp → Bool)} (hwf : h.WellFormed) :
    ∀ e ∈ (biregIncidence h).edges, e.src < h.edges.length ∧ e.dst < h.vertices := by
  intro e he
  simp only [biregIncidence, LabelCoverIncidence.incidence, List.mem_flatMap,
    LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨⟨d, idx⟩, hmem, hcase⟩ := he
  have hidx : idx < h.edges.length := by
    have := List.mem_zipIdx hmem; omega
  have hd : d ∈ h.edges := List.fst_mem_of_mem_zipIdx hmem
  obtain ⟨hs, ht⟩ := hwf d hd
  rcases hcase with rfl | rfl <;> exact ⟨hidx, by assumption⟩

/-- Every left vertex `u < h.edges.length` has out-degree exactly `2` in `biregIncidence h`. -/
theorem leftDeg_biregIncidence (h : Graph (Alp → Alp → Bool)) (u : Fin h.edges.length) :
    (biregIncidence h).edges.countP (fun e => decide (e.src = u.val)) = 2 := by
  unfold biregIncidence LabelCoverIncidence.incidence
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  have hpt (p : Edge (Alp → Alp → Bool) × ℕ) :
      (LabelCoverIncidence.block allAlpPairs (a0, a0) p.1 p.2).countP
        (fun e => decide (e.src = u.val)) = if p.2 = u.val then 2 else 0 := by
    simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil]
    by_cases hEq : p.2 = u.val <;> simp [hEq]
  simp_rw [hpt]
  have hgen : ∀ (l : List (Edge (Alp → Alp → Bool))) (k : ℕ),
      (l.zipIdx k |>.map fun p => if p.2 = u.val then 2 else 0).sum =
        if k ≤ u.val ∧ u.val < k + l.length then 2 else 0 := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons a as ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), List.length_cons]
      by_cases hk : k = u.val
      · subst hk; simp
      · split_ifs <;> omega
  have := hgen h.edges 0
  simpa [u.2] using this

private lemma list_map_add_sum' {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Every right vertex `w < h.vertices` has in-degree `2 * deg` in `biregIncidence h` when `h`
is `deg`-regular (in and out). -/
theorem rightDeg_biregIncidence {h : Graph (Alp → Alp → Bool)} {deg : ℕ}
    (hreg : ∀ v : Fin h.vertices,
      h.edges.countP (fun d => decide (d.src = v.val)) = deg ∧
      h.edges.countP (fun d => decide (d.dst = v.val)) = deg)
    (w : Fin h.vertices) :
    (biregIncidence h).edges.countP (fun e => decide (e.dst = w.val)) = 2 * deg := by
  unfold biregIncidence LabelCoverIncidence.incidence
  rw [List.countP_flatMap]
  simp only [Function.comp_def]
  have hpt (p : Edge (Alp → Alp → Bool) × ℕ) :
      (LabelCoverIncidence.block allAlpPairs (a0, a0) p.1 p.2).countP
        (fun e => decide (e.dst = w.val)) =
        (if decide (p.1.src = w.val) then 1 else 0) +
          (if decide (p.1.dst = w.val) then 1 else 0) := by
    simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil]
    split_ifs <;> omega
  simp_rw [hpt]
  have hmap_fst : ∀ (l : List (Edge (Alp → Alp → Bool))) (k : ℕ)
      (f : Edge (Alp → Alp → Bool) → ℕ),
      ((l.zipIdx k).map fun p => f p.1).sum = (l.map f).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih => intro k f; simp [List.zipIdx_cons, ih]
  rw [hmap_fst h.edges 0 (fun d =>
    (if decide (d.src = w.val) then 1 else 0) + (if decide (d.dst = w.val) then 1 else 0)),
    list_map_add_sum']
  have hsum_ind (q : Edge (Alp → Alp → Bool) → Bool) :
      (h.edges.map fun d => if q d then 1 else 0).sum = h.edges.countP q := by
    induction h.edges with
    | nil => simp
    | cons a as ih => cases q a <;> simp [List.countP_cons, ih, Nat.add_comm]
  rw [hsum_ind, hsum_ind, (hreg w).1, (hreg w).2]; omega

/-- The 2-step relation on left vertices of `biregIncidence h` is connected when `h` is
connected. -/
theorem twoStepConnected_biregIncidence {h : Graph (Alp → Alp → Bool)} (hwf : h.WellFormed)
    (hconn : ∀ x y : Fin h.vertices,
      Relation.ReflTransGen (fun u v : Fin h.vertices =>
        ∃ d ∈ h.edges, (d.src = u.val ∧ d.dst = v.val) ∨ (d.src = v.val ∧ d.dst = u.val)) x y) :
    ∀ u v : Fin h.edges.length,
      Relation.ReflTransGen (fun a b : Fin h.edges.length =>
        ∃ e₁ ∈ (biregIncidence h).edges, ∃ e₂ ∈ (biregIncidence h).edges,
          e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst) u v := by
  let TwoStep : Fin h.edges.length → Fin h.edges.length → Prop := fun a b =>
    ∃ e₁ ∈ (biregIncidence h).edges, ∃ e₂ ∈ (biregIncidence h).edges,
      e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst
  have hmem_zip (idx : Fin h.edges.length) : (h.edges.get idx, idx.val) ∈ h.edges.zipIdx := by
    have hlt : idx.val < h.edges.zipIdx.length := by simp [idx.2]
    have hget : h.edges.zipIdx[idx.val]'hlt = (h.edges[idx.val]'idx.2, 0 + idx.val) :=
      List.getElem_zipIdx hlt
    have hm := List.getElem_mem hlt
    rw [hget, zero_add] at hm
    simpa only [List.get_eq_getElem] using hm
  have hinc_src (idx : Fin h.edges.length) :
      ∃ e ∈ (biregIncidence h).edges, e.src = idx.val ∧ e.dst = (h.edges.get idx).src := by
    refine ⟨⟨idx.val, (h.edges.get idx).src,
      fun p => (LabelCoverIncidence.repair allAlpPairs (a0, a0)
        (h.edges.get idx).constraint p).1⟩, ?_, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨_, hmem_zip idx, by simp [LabelCoverIncidence.block]⟩
  have hinc_dst (idx : Fin h.edges.length) :
      ∃ e ∈ (biregIncidence h).edges, e.src = idx.val ∧ e.dst = (h.edges.get idx).dst := by
    refine ⟨⟨idx.val, (h.edges.get idx).dst,
      fun p => (LabelCoverIncidence.repair allAlpPairs (a0, a0)
        (h.edges.get idx).constraint p).2⟩, ?_, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨_, hmem_zip idx, by simp [LabelCoverIncidence.block]⟩
  -- Any two edges incident to the same vertex w are 2-step adjacent
  have hshare (a b : Fin h.edges.length) (w : ℕ)
      (ha : (h.edges.get a).src = w ∨ (h.edges.get a).dst = w)
      (hb : (h.edges.get b).src = w ∨ (h.edges.get b).dst = w) : TwoStep a b := by
    obtain ⟨e₁, he₁, hs₁, hd₁⟩ : ∃ e ∈ (biregIncidence h).edges, e.src = a.val ∧ e.dst = w := by
      rcases ha with rfl | rfl
      · exact hinc_src a
      · exact hinc_dst a
    obtain ⟨e₂, he₂, hs₂, hd₂⟩ : ∃ e ∈ (biregIncidence h).edges, e.src = b.val ∧ e.dst = w := by
      rcases hb with rfl | rfl
      · exact hinc_src b
      · exact hinc_dst b
    exact ⟨e₁, he₁, e₂, he₂, hs₁, hs₂, hd₁.trans hd₂.symm⟩
  -- Path on vertices of h lifts to a chain of edges in TwoStep
  have hlift : ∀ x y : Fin h.vertices,
      Relation.ReflTransGen (fun u v : Fin h.vertices =>
        ∃ d ∈ h.edges, (d.src = u.val ∧ d.dst = v.val) ∨ (d.src = v.val ∧ d.dst = u.val)) x y →
      ∀ (a b : Fin h.edges.length),
        ((h.edges.get a).src = x.val ∨ (h.edges.get a).dst = x.val) →
        ((h.edges.get b).src = y.val ∨ (h.edges.get b).dst = y.val) →
        Relation.ReflTransGen TwoStep a b := by
    intro x y hpath
    induction hpath with
    | refl =>
      intro a b ha hb
      exact Relation.ReflTransGen.single (hshare a b x.val ha hb)
    | @tail y z _ hstep ih =>
      intro a b ha hb
      obtain ⟨d, hd, hdir⟩ := hstep
      obtain ⟨c, rfl⟩ := List.get_of_mem hd
      have hcy : (h.edges.get c).src = y.val ∨ (h.edges.get c).dst = y.val := by
        rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hcz : (h.edges.get c).src = z.val ∨ (h.edges.get c).dst = z.val := by
        rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inr h2
        · exact Or.inl h1
      exact (ih a c ha hcy).tail (hshare c b z.val hcz hb)
  intro u v
  have hu := hwf _ (List.get_mem h.edges u)
  have hv := hwf _ (List.get_mem h.edges v)
  exact hlift ⟨(h.edges.get u).src, hu.1⟩ ⟨(h.edges.get v).src, hv.1⟩
    (hconn _ _) u v (Or.inl rfl) (Or.inl rfl)

/-- When every constraint of `h` is nonempty, `biregIncidence h` equals
`LabelCoverIncidence.reduce`. -/
theorem biregIncidence_eq_reduce {h : Graph (Alp → Alp → Bool)}
    (hne : ∀ d ∈ h.edges, ∃ a b : Alp, d.constraint a b = true) :
    biregIncidence h = LabelCoverIncidence.reduce allAlpPairs a0 a1 h := by
  unfold biregIncidence LabelCoverIncidence.reduce
  have hcond : h.edges.any (fun d => !(allAlpPairs.any fun p => d.constraint p.1 p.2)) = false := by
    rw [List.any_eq_false]
    intro d hd
    obtain ⟨a, b, hab⟩ := hne d hd
    have hany : (allAlpPairs.any fun p => d.constraint p.1 p.2) = true :=
      List.any_eq_true.mpr ⟨(a, b), mem_allAlpPairs (a, b), hab⟩
    simp [hany]
  simp [hcond]

/-! ### Stage 4b: Mixed-radix `k`-fold parallel repetition `radixPow` -/

/-- Mixed-radix base-`M` encoding of a `k`-tuple of natural numbers. -/
def radixCode (M : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, t => t 0 + M * radixCode M (Fin.tail t)

/-- Mixed-radix base-`M` decoding of a natural number into a `k`-tuple. -/
def radixDecode (M : ℕ) : (k : ℕ) → ℕ → Fin k → ℕ
  | 0, _ => Fin.elim0
  | k + 1, x => Fin.cons (x % M) (radixDecode M k (x / M))

/-- `radixCode M t < M ^ k` when all entries are `< M` and `0 < M`. -/
theorem radixCode_lt_pow {M : ℕ} (hM : 0 < M) :
    ∀ {k : ℕ} {t : Fin k → ℕ}, (∀ i, t i < M) → radixCode M t < M ^ k
  | 0, _, _ => by simp [radixCode]
  | k + 1, t, ht => by
    have h0 : t 0 < M := ht 0
    have htail : radixCode M (Fin.tail t) < M ^ k := radixCode_lt_pow hM fun i => ht i.succ
    simp only [radixCode, pow_succ']
    nlinarith

/-- Every decoded digit is `< M` when `0 < M`. -/
theorem radixDecode_lt {M : ℕ} (hM : 0 < M) :
    ∀ (k : ℕ) (x : ℕ) (i : Fin k), radixDecode M k x i < M
  | 0, _, i => i.elim0
  | k + 1, x, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [radixDecode] using Nat.mod_lt x hM
    · simpa [radixDecode] using radixDecode_lt hM k (x / M) j

/-- `radixDecode` is a left inverse to `radixCode` on digits `< M`. -/
theorem radixDecode_radixCode {M : ℕ} (hM : 0 < M) :
    ∀ {k : ℕ} {t : Fin k → ℕ}, (∀ i, t i < M) → radixDecode M k (radixCode M t) = t
  | 0, t, _ => funext fun i => i.elim0
  | k + 1, t, ht => by
    have h0 : t 0 < M := ht 0
    have hmod : (t 0 + M * radixCode M (Fin.tail t)) % M = t 0 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (t 0 + M * radixCode M (Fin.tail t)) / M = radixCode M (Fin.tail t) := by
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt h0, zero_add]
    simp only [radixCode, radixDecode, hmod, hdiv]
    rw [show Fin.tail t = fun i => t i.succ from rfl,
      radixDecode_radixCode hM (fun i => ht i.succ)]
    exact Fin.cons_self_tail t

/-- `radixCode` is a left inverse to `radixDecode` on numbers `< M ^ k`. -/
theorem radixCode_radixDecode {M : ℕ} (hM : 0 < M) :
    ∀ {k : ℕ} {x : ℕ}, x < M ^ k → radixCode M (radixDecode M k x) = x
  | 0, x, hx => by simp only [pow_zero] at hx; simp [radixCode]; omega
  | k + 1, x, hx => by
    have hdiv_lt : x / M < M ^ k := by
      rw [pow_succ'] at hx; exact Nat.div_lt_of_lt_mul hx
    simp only [radixCode, radixDecode, Fin.cons_zero, Fin.tail_cons,
      radixCode_radixDecode hM hdiv_lt]
    rw [mul_comm, Nat.mod_add_div']

/-- `radixCode M` is injective on tuples with entries `< M`. -/
theorem radixCode_injective {M : ℕ} (hM : 0 < M) {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, s i < M) (ht : ∀ i, t i < M) (heq : radixCode M s = radixCode M t) : s = t := by
  have := congrArg (radixDecode M k) heq
  rwa [radixDecode_radixCode hM hs, radixDecode_radixCode hM ht] at this

/-- Prepending an edge in the mixed-radix `k`-fold repetition. -/
def radixConsEdge {k : ℕ} (leftN rightN : ℕ) (d : Edge (Alp × Alp → Alp))
    (e : Edge ((Fin k → Alp × Alp) → Fin k → Alp)) :
    Edge ((Fin (k + 1) → Alp × Alp) → Fin (k + 1) → Alp) :=
  ⟨d.src + leftN * e.src, d.dst + rightN * e.dst,
    fun a => Fin.cons (d.constraint (a 0)) (e.constraint (Fin.tail a))⟩

/-- Edge list of the mixed-radix `k`-fold parallel repetition of `g`. -/
def radixPowEdges : (k : ℕ) → ℕ → ℕ → Graph (Alp × Alp → Alp) →
    List (Edge ((Fin k → Alp × Alp) → Fin k → Alp))
  | 0, _, _, _ => [⟨0, 0, fun _ => Fin.elim0⟩]
  | k + 1, leftN, rightN, g =>
    g.edges.flatMap fun d => (radixPowEdges k leftN rightN g).map (radixConsEdge leftN rightN d)

/-- Mixed-radix `k`-fold parallel repetition `B_0` with gap-free vertex ranges `Fin (leftN ^ k)`
and `Fin (rightN ^ k)`. -/
def radixPow (k leftN rightN : ℕ) (g : Graph (Alp × Alp → Alp)) :
    Graph ((Fin k → Alp × Alp) → Fin k → Alp) :=
  ⟨leftN ^ k + rightN ^ k, radixPowEdges k leftN rightN g⟩

/-- Closed-form edge list of `radixPow` via `LabelCoverRepetition.tuples`. -/
theorem radixPowEdges_eq_tuples (leftN rightN : ℕ) (g : Graph (Alp × Alp → Alp)) :
    ∀ k : ℕ, radixPowEdges k leftN rightN g =
      (LabelCoverRepetition.tuples k g.edges).map fun e =>
        ⟨radixCode leftN (fun i => (e i).src), radixCode rightN (fun i => (e i).dst),
          fun a i => (e i).constraint (a i)⟩
  | 0 => by
    simp only [radixPowEdges, LabelCoverRepetition.tuples, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    ext1 <;> [rfl; rfl; (funext a i; exact i.elim0)]
  | k + 1 => by
    simp only [radixPowEdges, LabelCoverRepetition.tuples, List.map_flatMap, List.map_map,
      radixPowEdges_eq_tuples leftN rightN g k]
    refine List.flatMap_congr fun d _ => ?_
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_def, radixConsEdge, radixCode]
    congr 1 with a i : 2
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

/-- Polynomial-time computability of `radixPowEdges k` for fixed `k`. -/
theorem isPolyTime_radixPowEdges (k : ℕ) :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × Graph (Alp × Alp → Alp) => radixPowEdges k x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) (Graph.encoding (encPi encAlp)))
      (encList (Edge.encoding (encPi (encPi encAlp)))) := by
  induction k with
  | zero => exact .const _
  | succ k ih =>
    have hc : ComputableInPolyTime
        (fun p : (Alp × Alp → Alp) × ((Fin k → Alp × Alp) → Fin k → Alp) =>
          fun a : Fin (k + 1) → Alp × Alp => Fin.cons (p.1 (a 0)) (p.2 (Fin.tail a)))
        (encPair (encPi encAlp) (encPi (encPi encAlp))) (encPi (encPi encAlp)) := .of_finite _
    let encL : ((ℕ × ℕ) × Edge (Alp × Alp → Alp)) ↪ List Bool :=
      encPair (encPair encUnary encUnary) (Edge.encoding (encPi encAlp))
    let encRk : Edge ((Fin k → Alp × Alp) → Fin k → Alp) ↪ List Bool :=
      Edge.encoding (encPi (encPi encAlp))
    let encRs : Edge ((Fin (k + 1) → Alp × Alp) → Fin (k + 1) → Alp) ↪ List Bool :=
      Edge.encoding (encPi (encPi encAlp))
    have hcons : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × Edge (Alp × Alp → Alp)) ×
            Edge ((Fin k → Alp × Alp) → Fin k → Alp) =>
          radixConsEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
        (encPair encL encRk) encRs := by
      unfold radixConsEdge
      have h1 := ComputableInPolyTime.fst encL encRk
      have hln := h1.fst'.fst'
      have hrn := h1.fst'.snd'
      have hd := h1.snd'
      have he := ComputableInPolyTime.snd encL encRk
      exact Edge.isPolyTime_mk
        (ComputableInPolyTime.unary_add' (Edge.isPolyTime_src hd)
          (ComputableInPolyTime.unary_mul.comp (hln.prod (Edge.isPolyTime_src he))))
        (ComputableInPolyTime.unary_add' (Edge.isPolyTime_dst hd)
          (ComputableInPolyTime.unary_mul.comp (hrn.prod (Edge.isPolyTime_dst he))))
        (hc.comp ((Edge.isPolyTime_constraint hd).prod (Edge.isPolyTime_constraint he)))
    let encG : ((ℕ × ℕ) × Graph (Alp × Alp → Alp)) ↪ List Bool :=
      encPair (encPair encUnary encUnary) (Graph.encoding (encPi encAlp))
    let encE : Edge (Alp × Alp → Alp) ↪ List Bool := Edge.encoding (encPi encAlp)
    have hinner : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × Graph (Alp × Alp → Alp)) × Edge (Alp × Alp → Alp) =>
          (radixPowEdges k p.1.1.1 p.1.1.2 p.1.2).map (radixConsEdge p.1.1.1 p.1.1.2 p.2))
        (encPair encG encE) (encList encRs) := by
      refine ComputableInPolyTime.mapWithInput (ih.comp (ComputableInPolyTime.fst encG encE)) ?_
      have hp := ComputableInPolyTime.fst (encPair encG encE) encRk
      exact hcons.comp (((hp.fst'.fst'.prod hp.snd').prod
        (ComputableInPolyTime.snd (encPair encG encE) encRk)))
    exact ComputableInPolyTime.flatMapWithInput
      (Graph.isPolyTime_edges (ComputableInPolyTime.snd (encPair encUnary encUnary)
        (Graph.encoding (encPi encAlp)))) hinner

/-- Endpoints of `radixPowEdges` lie in `< leftN ^ k` and `< rightN ^ k`. -/
theorem endpoints_radixPowEdges {k leftN rightN : ℕ} (hl : 0 < leftN) (hr : 0 < rightN)
    {g : Graph (Alp × Alp → Alp)} (hg : ∀ d ∈ g.edges, d.src < leftN ∧ d.dst < rightN) :
    ∀ e ∈ radixPowEdges k leftN rightN g, e.src < leftN ^ k ∧ e.dst < rightN ^ k := by
  intro e he
  rw [radixPowEdges_eq_tuples] at he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have hmem := LabelCoverRepetition.mem_tuples.mp ht
  exact ⟨radixCode_lt_pow hl fun i => (hg _ (hmem i)).1,
    radixCode_lt_pow hr fun i => (hg _ (hmem i)).2⟩

/-- `radixPow` has no parallel edges when `g` has no parallel edges. -/
theorem noParallelEdges_radixPow {k leftN rightN : ℕ} (hl : 0 < leftN) (hr : 0 < rightN)
    {g : Graph (Alp × Alp → Alp)} (hg : ∀ d ∈ g.edges, d.src < leftN ∧ d.dst < rightN)
    (hpar : g.NoParallelEdges) :
    (radixPow k leftN rightN g).NoParallelEdges := by
  induction k with
  | zero => simp [radixPow, radixPowEdges, Graph.NoParallelEdges]
  | succ k ih =>
    unfold Graph.NoParallelEdges radixPow radixPowEdges
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun d _ => ?_, ?_⟩
    · have hfn : ((fun e : Edge ((Fin (k + 1) → Alp × Alp) → Fin (k + 1) → Alp) => (e.src, e.dst)) ∘
          radixConsEdge leftN rightN d) =
          (fun p : ℕ × ℕ => (d.src + leftN * p.1, d.dst + rightN * p.2)) ∘
            (fun e : Edge ((Fin k → Alp × Alp) → Fin k → Alp) => (e.src, e.dst)) := rfl
      rw [List.map_map, hfn, ← List.map_map]
      refine ih.map fun p₁ p₂ heq => ?_
      have hs : d.src + leftN * p₁.1 = d.src + leftN * p₂.1 := congrArg Prod.fst heq
      have ht : d.dst + rightN * p₁.2 = d.dst + rightN * p₂.2 := congrArg Prod.snd heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hl (Nat.add_left_cancel hs))
        (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel ht))
    · have hnodup_g : (g.edges.map fun d => (d.src, d.dst)).Nodup := hpar
      have hpw : g.edges.Pairwise fun d₁ d₂ => (d₁.src, d₁.dst) ≠ (d₂.src, d₂.dst) :=
        List.pairwise_map.mp hnodup_g
      refine hpw.imp_of_mem fun {d₁ d₂} hd₁ hd₂ hne => ?_
      intro p hp₁ hp₂
      dsimp only at hp₁ hp₂
      rw [List.map_map] at hp₁ hp₂
      obtain ⟨f₁, _, h1⟩ := List.mem_map.mp hp₁
      obtain ⟨f₂, _, h2⟩ := List.mem_map.mp hp₂
      have hpair := h1.trans h2.symm
      have hs : d₁.src + leftN * f₁.src = d₂.src + leftN * f₂.src := congrArg Prod.fst hpair
      have ht : d₁.dst + rightN * f₁.dst = d₂.dst + rightN * f₂.dst := congrArg Prod.snd hpair
      have hs1 := (hg d₁ hd₁).1
      have hs2 := (hg d₂ hd₂).1
      have ht1 := (hg d₁ hd₁).2
      have ht2 := (hg d₂ hd₂).2
      have hds : d₁.src = d₂.src := by
        have hm := congrArg (· % leftN) hs
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hm
      have hdt : d₁.dst = d₂.dst := by
        have hm := congrArg (· % rightN) ht
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hm
      exact hne (Prod.ext hds hdt)

/-- Bi-regularity of `radixPowEdges`: left degree `dL ^ k` and right degree `dR ^ k`. -/
theorem biRegular_radixPowEdges {leftN rightN dL dR : ℕ} (hl : 0 < leftN) (hr : 0 < rightN)
    {g : Graph (Alp × Alp → Alp)} (hg : ∀ d ∈ g.edges, d.src < leftN ∧ d.dst < rightN)
    (hL : ∀ u : Fin leftN, g.edges.countP (fun d => decide (d.src = u.val)) = dL)
    (hR : ∀ w : Fin rightN, g.edges.countP (fun d => decide (d.dst = w.val)) = dR) :
    ∀ k : ℕ,
      (∀ u : Fin (leftN ^ k),
        (radixPowEdges k leftN rightN g).countP (fun e => decide (e.src = u.val)) = dL ^ k) ∧
      (∀ w : Fin (rightN ^ k),
        (radixPowEdges k leftN rightN g).countP (fun e => decide (e.dst = w.val)) = dR ^ k) := by
  intro k
  induction k with
  | zero =>
    constructor <;> (intro x; have hx : x.val = 0 := by have := x.2; simp at this; omega
                     simp [radixPowEdges, hx])
  | succ k ih =>
    constructor
    · intro u
      have hu_mod : u.val % leftN < leftN := Nat.mod_lt _ hl
      have hu_div : u.val / leftN < leftN ^ k :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact u.2)
      rw [radixPowEdges, List.countP_flatMap]
      simp only [Function.comp_def]
      have hpt (d : Edge (Alp × Alp → Alp)) (hd : d ∈ g.edges) :
          ((radixPowEdges k leftN rightN g).map (radixConsEdge leftN rightN d)).countP
            (fun e => decide (e.src = u.val)) =
          if d.src = u.val % leftN then dL ^ k else 0 := by
        rw [List.countP_map]
        have hd_lt : d.src < leftN := (hg d hd).1
        have hcond (e : Edge ((Fin k → Alp × Alp) → Fin k → Alp)) :
            decide (d.src + leftN * e.src = u.val) =
              (decide (d.src = u.val % leftN) && decide (e.src = u.val / leftN)) := by
          by_cases h1 : d.src = u.val % leftN
          · by_cases h2 : e.src = u.val / leftN
            · have heq : d.src + leftN * e.src = u.val := by
                rw [h1, h2, Nat.mod_add_div]
              rw [decide_eq_true heq, decide_eq_true h1, decide_eq_true h2]; rfl
            · have hne : d.src + leftN * e.src ≠ u.val := by
                intro heq
                have hdiv := congrArg (· / leftN) heq
                rw [Nat.add_mul_div_left _ _ hl, Nat.div_eq_of_lt hd_lt, zero_add] at hdiv
                exact h2 hdiv
              rw [decide_eq_false hne, decide_eq_true h1, decide_eq_false h2]; rfl
          · have hne : d.src + leftN * e.src ≠ u.val := by
              intro heq
              have hmod := congrArg (· % leftN) heq
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt] at hmod
              exact h1 hmod
            simp only [hne, h1, decide_false, Bool.false_and]
        have hfn : ((fun e : Edge ((Fin (k + 1) → Alp × Alp) → Fin (k + 1) → Alp) =>
            decide (e.src = u.val)) ∘ radixConsEdge leftN rightN d) =
            fun e => decide (d.src = u.val % leftN) && decide (e.src = u.val / leftN) :=
          funext fun e => hcond e
        rw [hfn]
        by_cases h1 : d.src = u.val % leftN
        · simp only [h1, decide_true, Bool.true_and, ↓reduceIte]
          exact ih.1 ⟨u.val / leftN, hu_div⟩
        · simp [h1]
      have hsum : (g.edges.map fun d =>
            ((radixPowEdges k leftN rightN g).map (radixConsEdge leftN rightN d)).countP
              (fun e => decide (e.src = u.val))).sum =
          (g.edges.map fun d => if decide (d.src = u.val % leftN) then dL ^ k else 0).sum := by
        congr 1
        refine List.map_congr_left fun d hd => ?_
        simpa [decide_eq_true_eq] using hpt d hd
      rw [hsum]
      have hmul : ∀ (l : List (Edge (Alp × Alp → Alp))) (q : Edge (Alp × Alp → Alp) → Bool)
          (c : ℕ), (l.map fun d => if q d then c else 0).sum = l.countP q * c := by
        intro l q c
        induction l with
        | nil => simp
        | cons a as iha => cases q a <;> simp [List.countP_cons, iha, Nat.add_mul, Nat.add_comm]
      rw [hmul, hL ⟨u.val % leftN, hu_mod⟩, pow_succ']
    · intro w
      have hw_mod : w.val % rightN < rightN := Nat.mod_lt _ hr
      have hw_div : w.val / rightN < rightN ^ k :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact w.2)
      rw [radixPowEdges, List.countP_flatMap]
      simp only [Function.comp_def]
      have hpt (d : Edge (Alp × Alp → Alp)) (hd : d ∈ g.edges) :
          ((radixPowEdges k leftN rightN g).map (radixConsEdge leftN rightN d)).countP
            (fun e => decide (e.dst = w.val)) =
          if d.dst = w.val % rightN then dR ^ k else 0 := by
        rw [List.countP_map]
        have hd_lt : d.dst < rightN := (hg d hd).2
        have hcond (e : Edge ((Fin k → Alp × Alp) → Fin k → Alp)) :
            decide (d.dst + rightN * e.dst = w.val) =
              (decide (d.dst = w.val % rightN) && decide (e.dst = w.val / rightN)) := by
          by_cases h1 : d.dst = w.val % rightN
          · by_cases h2 : e.dst = w.val / rightN
            · have heq : d.dst + rightN * e.dst = w.val := by
                rw [h1, h2, Nat.mod_add_div]
              rw [decide_eq_true heq, decide_eq_true h1, decide_eq_true h2]; rfl
            · have hne : d.dst + rightN * e.dst ≠ w.val := by
                intro heq
                have hdiv := congrArg (· / rightN) heq
                rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hd_lt, zero_add] at hdiv
                exact h2 hdiv
              rw [decide_eq_false hne, decide_eq_true h1, decide_eq_false h2]; rfl
          · have hne : d.dst + rightN * e.dst ≠ w.val := by
              intro heq
              have hmod := congrArg (· % rightN) heq
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt] at hmod
              exact h1 hmod
            simp only [hne, h1, decide_false, Bool.false_and]
        have hfn : ((fun e : Edge ((Fin (k + 1) → Alp × Alp) → Fin (k + 1) → Alp) =>
            decide (e.dst = w.val)) ∘ radixConsEdge leftN rightN d) =
            fun e => decide (d.dst = w.val % rightN) && decide (e.dst = w.val / rightN) :=
          funext fun e => hcond e
        rw [hfn]
        by_cases h1 : d.dst = w.val % rightN
        · simp only [h1, decide_true, Bool.true_and, ↓reduceIte]
          exact ih.2 ⟨w.val / rightN, hw_div⟩
        · simp [h1]
      have hsum : (g.edges.map fun d =>
            ((radixPowEdges k leftN rightN g).map (radixConsEdge leftN rightN d)).countP
              (fun e => decide (e.dst = w.val))).sum =
          (g.edges.map fun d => if decide (d.dst = w.val % rightN) then dR ^ k else 0).sum := by
        congr 1
        refine List.map_congr_left fun d hd => ?_
        simpa [decide_eq_true_eq] using hpt d hd
      rw [hsum]
      have hmul : ∀ (l : List (Edge (Alp × Alp → Alp))) (q : Edge (Alp × Alp → Alp) → Bool)
          (c : ℕ), (l.map fun d => if q d then c else 0).sum = l.countP q * c := by
        intro l q c
        induction l with
        | nil => simp
        | cons a as iha => cases q a <;> simp [List.countP_cons, iha, Nat.add_mul, Nat.add_comm]
      rw [hmul, hR ⟨w.val % rightN, hw_mod⟩, pow_succ']

/-- The 2-step relation on `Fin (leftN ^ k)` for `radixPowEdges k` is connected when `g`'s
2-step relation on `Fin leftN` is connected and every left vertex has at least one edge. -/
theorem twoStepConnected_radixPowEdges {leftN rightN : ℕ} (hl : 0 < leftN)
    {g : Graph (Alp × Alp → Alp)}
    (hdeg : ∀ u : Fin leftN, ∃ d ∈ g.edges, d.src = u.val)
    (hconn : ∀ u v : Fin leftN,
      Relation.ReflTransGen (fun a b : Fin leftN =>
        ∃ e₁ ∈ g.edges, ∃ e₂ ∈ g.edges, e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst) u v) :
    ∀ k : ℕ, ∀ u v : Fin (leftN ^ k),
      Relation.ReflTransGen (fun a b : Fin (leftN ^ k) =>
        ∃ e₁ ∈ radixPowEdges k leftN rightN g, ∃ e₂ ∈ radixPowEdges k leftN rightN g,
          e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst) u v := by
  intro k
  induction k with
  | zero =>
    intro u v
    have hu : u.val < 1 := by simpa using u.2
    have hv : v.val < 1 := by simpa using v.2
    have : u = v := Fin.ext (by omega)
    rw [this]
  | succ k ih =>
    have hdeg_k : ∀ x : Fin (leftN ^ k), ∃ e ∈ radixPowEdges k leftN rightN g, e.src = x.val := by
      clear ih
      induction k with
      | zero =>
        intro x
        have hx : x.val < 1 := by simpa using x.2
        exact ⟨⟨0, 0, fun _ => Fin.elim0⟩, by simp [radixPowEdges], by dsimp; omega⟩
      | succ m ihm =>
        intro x
        obtain ⟨d, hd, hds⟩ := hdeg ⟨x.val % leftN, Nat.mod_lt _ hl⟩
        have hxdiv : x.val / leftN < leftN ^ m :=
          Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.2)
        obtain ⟨e, he, hes⟩ := ihm ⟨x.val / leftN, hxdiv⟩
        refine ⟨radixConsEdge leftN rightN d e,
          List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨e, he, rfl⟩⟩, ?_⟩
        simp only [radixConsEdge, hds, hes, Nat.mod_add_div]
    let RelS : Fin (leftN ^ (k + 1)) → Fin (leftN ^ (k + 1)) → Prop := fun a b =>
      ∃ e₁ ∈ radixPowEdges (k + 1) leftN rightN g, ∃ e₂ ∈ radixPowEdges (k + 1) leftN rightN g,
        e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst
    have hmk (a : Fin leftN) (b : Fin (leftN ^ k)) : a.val + leftN * b.val < leftN ^ (k + 1) := by
      rw [pow_succ']; nlinarith [a.2, b.2]
    have hhead (a₁ a₂ : Fin leftN) (b : Fin (leftN ^ k)) :
        Relation.ReflTransGen RelS ⟨a₁.val + leftN * b.val, hmk a₁ b⟩
          ⟨a₂.val + leftN * b.val, hmk a₂ b⟩ := by
      obtain ⟨e, he, hes⟩ := hdeg_k b
      induction hconn a₁ a₂ with
      | refl => exact .refl
      | @tail c c' _ hstep ihh =>
        obtain ⟨d₁, hd₁, d₂, hd₂, hs₁, hs₂, hdst⟩ := hstep
        refine ihh.tail ⟨radixConsEdge leftN rightN d₁ e,
          List.mem_flatMap.mpr ⟨d₁, hd₁, List.mem_map.mpr ⟨e, he, rfl⟩⟩,
          radixConsEdge leftN rightN d₂ e,
          List.mem_flatMap.mpr ⟨d₂, hd₂, List.mem_map.mpr ⟨e, he, rfl⟩⟩, ?_, ?_, ?_⟩
        · simp [radixConsEdge, hs₁, hes]
        · simp [radixConsEdge, hs₂, hes]
        · simp [radixConsEdge, hdst]
    have htail (a : Fin leftN) (b₁ b₂ : Fin (leftN ^ k)) :
        Relation.ReflTransGen RelS ⟨a.val + leftN * b₁.val, hmk a b₁⟩
          ⟨a.val + leftN * b₂.val, hmk a b₂⟩ := by
      obtain ⟨d, hd, hds⟩ := hdeg a
      induction ih b₁ b₂ with
      | refl => exact .refl
      | @tail c c' _ hstep iht =>
        obtain ⟨e₁, he₁, e₂, he₂, hs₁, hs₂, hdst⟩ := hstep
        refine iht.tail ⟨radixConsEdge leftN rightN d e₁,
          List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨e₁, he₁, rfl⟩⟩,
          radixConsEdge leftN rightN d e₂,
          List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨e₂, he₂, rfl⟩⟩, ?_, ?_, ?_⟩
        · simp [radixConsEdge, hds, hs₁]
        · simp [radixConsEdge, hds, hs₂]
        · simp [radixConsEdge, hdst]
    intro u v
    have hu1 : u.val % leftN < leftN := Nat.mod_lt _ hl
    have hu2 : u.val / leftN < leftN ^ k :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact u.2)
    have hv1 : v.val % leftN < leftN := Nat.mod_lt _ hl
    have hv2 : v.val / leftN < leftN ^ k :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact v.2)
    have hu_eq : u = ⟨u.val % leftN + leftN * (u.val / leftN), hmk ⟨_, hu1⟩ ⟨_, hu2⟩⟩ :=
      Fin.ext (Nat.mod_add_div u.val leftN).symm
    have hv_eq : v = ⟨v.val % leftN + leftN * (v.val / leftN), hmk ⟨_, hv1⟩ ⟨_, hv2⟩⟩ :=
      Fin.ext (Nat.mod_add_div v.val leftN).symm
    rw [hu_eq, hv_eq]
    exact (hhead ⟨_, hu1⟩ ⟨_, hv1⟩ ⟨_, hu2⟩).trans (htail ⟨_, hv1⟩ ⟨_, hu2⟩ ⟨_, hv2⟩)

/-- Completeness of `radixPowEdges`: a satisfying labeling of `g` lifts to `radixPowEdges`. -/
theorem satisfiable_radixPowEdges {k leftN rightN : ℕ} (hl : 0 < leftN) (hr : 0 < rightN)
    {g : Graph (Alp × Alp → Alp)} (hg : ∀ d ∈ g.edges, d.src < leftN ∧ d.dst < rightN)
    (hsat : (g.toGraph projectionEval).Satisfiable) :
    ∃ (ℓ : Fin (leftN ^ k) → Fin k → Alp × Alp) (r : Fin (rightN ^ k) → Fin k → Alp),
      ∀ e ∈ radixPowEdges k leftN rightN g,
        ∀ (hu : e.src < leftN ^ k) (hv : e.dst < rightN ^ k),
          e.constraint (ℓ ⟨e.src, hu⟩) = r ⟨e.dst, hv⟩ := by
  obtain ⟨ℓ₀, r₀, h₀⟩ := (satisfiable_toGraph_projectionEval_iff g).mp hsat
  refine ⟨fun u i => ℓ₀ (radixDecode leftN k u.val i),
    fun w i => r₀ (radixDecode rightN k w.val i), fun e he hu hv => ?_⟩
  rw [radixPowEdges_eq_tuples] at he
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
  have hmem := LabelCoverRepetition.mem_tuples.mp ht
  funext i
  have h1 : radixDecode leftN k (radixCode leftN fun j => (t j).src) i = (t i).src :=
    congrFun (radixDecode_radixCode hl fun j => (hg _ (hmem j)).1) i
  have h2 : radixDecode rightN k (radixCode rightN fun j => (t j).dst) i = (t i).dst :=
    congrFun (radixDecode_radixCode hr fun j => (hg _ (hmem j)).2) i
  simp only [h1, h2]
  exact h₀ _ (hmem i)

/-- Soundness of `radixPowEdges` directly inherits Holenstein's parallel repetition bound
from `LabelCoverRepetition.one_sub_unsatVal_pow_le`. -/
theorem soundness_radixPowEdges {k leftN rightN : ℕ} (hl : 0 < leftN) (hr : 0 < rightN)
    {g : Graph (Alp × Alp → Alp)} (hg : ∀ d ∈ g.edges, d.src < leftN ∧ d.dst < rightN)
    (hpar : g.NoParallelEdges) {ε : ℝ} (hε : ε ≤ (g.toGraph projectionEval).unsatVal)
    (ℓ : Fin (leftN ^ k) → Fin k → Alp × Alp) (r : Fin (rightN ^ k) → Fin k → Alp) :
    ((radixPowEdges k leftN rightN g).countP (fun e =>
        if h : e.src < leftN ^ k ∧ e.dst < rightN ^ k then
          decide (e.constraint (ℓ ⟨e.src, h.1⟩) = r ⟨e.dst, h.2⟩)
        else false) : ℝ) / (radixPowEdges k leftN rightN g).length ≤
      (1 - ε ^ 3 / 6000) ^ ((k : ℝ) / 21) := by
  have hcard21 : Real.logb 2 (Fintype.card (Alp × Alp) * Fintype.card Alp) = 21 := by
    rw [show (Fintype.card (Alp × Alp) * Fintype.card Alp : ℝ) = 2 ^ (21 : ℝ) by
      rw [Fintype.card_prod, card_Alp]
      norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hcard2 : 2 ≤ Fintype.card (Alp × Alp) * Fintype.card Alp := by
    rw [Fintype.card_prod, card_Alp]
    norm_num
  have hhol := LabelCoverRepetition.one_sub_unsatVal_pow_le hpar hcard2 hε k
  rw [hcard21] at hhol
  refine le_trans ?_ hhol
  -- Build a labeling σ of `LabelCoverRepetition.pow k g` with the exact same satisfaction fraction
  let σ : ℕ → (Fin k → Alp × Alp) × (Fin k → Alp) := fun x =>
    let u := radixCode leftN (LabelCoverRepetition.tupleDecode k x)
    let w := radixCode rightN (LabelCoverRepetition.tupleDecode k x)
    (if hu : u < leftN ^ k then ℓ ⟨u, hu⟩ else fun _ => (a0, a0),
     if hw : w < rightN ^ k then r ⟨w, hw⟩ else fun _ => a0)
  have hpow_le : 1 - ((LabelCoverRepetition.pow k g).toGraph projectionEval).unsatFrac σ ≤
      1 - ((LabelCoverRepetition.pow k g).toGraph projectionEval).unsatVal :=
    sub_le_sub_left (((LabelCoverRepetition.pow k g).toGraph projectionEval).unsatVal_le σ) 1
  refine le_trans ?_ hpow_le
  rcases Nat.eq_zero_or_pos (radixPowEdges k leftN rightN g).length with hlen0 | hlen_pos
  · rw [hlen0, Nat.cast_zero, div_zero]
    linarith [((LabelCoverRepetition.pow k g).toGraph projectionEval).unsatFrac_le_one σ]
  have hlen_eq : (radixPowEdges k leftN rightN g).length =
      (LabelCoverRepetition.pow k g).edges.length := by
    rw [radixPowEdges_eq_tuples, List.length_map, LabelCoverRepetition.length_tuples,
      LabelCoverRepetition.length_edges_pow]
  have hsat_eq :
      (radixPowEdges k leftN rightN g).countP (fun e =>
        if h : e.src < leftN ^ k ∧ e.dst < rightN ^ k then
          decide (e.constraint (ℓ ⟨e.src, h.1⟩) = r ⟨e.dst, h.2⟩)
        else false) =
      (LabelCoverRepetition.pow k g).edges.countP (fun e =>
        projectionEval e.constraint (σ e.src) (σ e.dst)) := by
    rw [radixPowEdges_eq_tuples, LabelCoverRepetition.edges_pow, List.countP_map, List.countP_map]
    refine List.countP_congr fun t ht => ?_
    have hmem := LabelCoverRepetition.mem_tuples.mp ht
    have hu : radixCode leftN (fun i => (t i).src) < leftN ^ k :=
      radixCode_lt_pow hl fun i => (hg _ (hmem i)).1
    have hv : radixCode rightN (fun i => (t i).dst) < rightN ^ k :=
      radixCode_lt_pow hr fun i => (hg _ (hmem i)).2
    simp only [Function.comp_apply, hu, hv, and_self, ↓reduceDIte, LabelCoverRepetition.repEdge,
      projectionEval, σ, LabelCoverRepetition.tupleDecode_tupleCode]
  have hunsat_add := List.length_eq_countP_add_countP
    (fun e : Edge ((Fin k → Alp × Alp) → Fin k → Alp) =>
      projectionEval e.constraint (σ e.src) (σ e.dst))
    (l := (LabelCoverRepetition.pow k g).edges)
  have hneg : (fun e : Edge ((Fin k → Alp × Alp) → Fin k → Alp) =>
      decide ¬projectionEval e.constraint (σ e.src) (σ e.dst) = true) =
      (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst)) := funext fun _ => by simp
  rw [hneg] at hunsat_add
  rw [Graph.unsatFrac_toGraph, hsat_eq, ← hlen_eq]
  have hm : (0 : ℝ) < (radixPowEdges k leftN rightN g).length := by exact_mod_cast hlen_pos
  have haddR : ((LabelCoverRepetition.pow k g).edges.countP
        (fun e => projectionEval e.constraint (σ e.src) (σ e.dst)) : ℝ) +
      ((LabelCoverRepetition.pow k g).edges.countP
        (fun e => !projectionEval e.constraint (σ e.src) (σ e.dst)) : ℝ) =
      ((radixPowEdges k leftN rightN g).length : ℝ) := by
    rw [hlen_eq]; exact_mod_cast hunsat_add.symm
  refine le_of_eq ?_
  field_simp [hm.ne']
  linarith

/-! ### Combined Stage 1–4 pipeline `baseBipartite` -/

/-- The composed Stages 1–4 executable pipeline producing `(leftN, rightN, B_0)` from
`φ : CNF ℕ`. -/
noncomputable def baseBipartite (k : ℕ) (φ : CNF ℕ) :
    (ℕ × ℕ) × Graph ((Fin k → Alp × Alp) → Fin k → Alp) :=
  let h := doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))
  let inc := biregIncidence h
  ((h.edges.length ^ k, h.vertices ^ k), radixPow k h.edges.length h.vertices inc)

/-- Combined explicit base soundness gap `εBase > 0` before parallel repetition. -/
noncomputable def εBase : ℝ :=
  cPre * ConstraintGraph.Amplification.Arithmetic.gap / 8

/-- `εBase` lies in `(0, 1]`. -/
theorem εBase_mem_Ioc : 0 < εBase ∧ εBase ≤ 1 := by
  unfold εBase
  have h1 := cPre_le_one
  have h2 := cPre_pos
  have h4 := ConstraintGraph.Amplification.Arithmetic.gap_le_one
  have h5 := ConstraintGraph.Amplification.Arithmetic.gap_pos
  exact ⟨div_pos (mul_pos h2 h5) (by norm_num), by nlinarith⟩

/-- For each fixed `k`, `baseBipartite k` is polynomial-time from `CNF ℕ` under any variable
encoding `enc : ℕ ↪ List Bool` (in particular `encNat`, matching `Cslib.Complexity.encCNF`). -/
@[fun_prop]
theorem isPolyTime_baseBipartite (k : ℕ) (enc : ℕ ↪ List Bool) :
    ComputableInPolyTime (baseBipartite k)
      (encCNFOver enc)
      (encPair (encPair encUnary encUnary) (Graph.encoding (encPi (encPi encAlp)))) := by
  have hh : ComputableInPolyTime
      (fun φ : CNF ℕ => doubleEq (regularConnectedGraph (guardGraph (gapGraph φ))))
      (encCNFOver enc) (Graph.encoding encAlpTable) :=
    isPolyTime_doubleEq.comp
      (isPolyTime_regularConnectedGraph.comp
        (isPolyTime_guardGraph.comp (isPolyTime_gapGraph .id')))
  have hln : ComputableInPolyTime
      (fun φ : CNF ℕ => (doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))).edges.length)
      (encCNFOver enc) encUnary :=
    (ComputableInPolyTime.length_list (Edge.encoding encAlpTable)).comp (Graph.isPolyTime_edges hh)
  have hrn : ComputableInPolyTime
      (fun φ : CNF ℕ => (doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))).vertices)
      (encCNFOver enc) encUnary :=
    Graph.isPolyTime_vertices hh
  have hinc : ComputableInPolyTime
      (fun φ : CNF ℕ => biregIncidence (doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))))
      (encCNFOver enc) (Graph.encoding (encPi encAlp)) :=
    isPolyTime_biregIncidence.comp hh
  have hln_k : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))).edges.length ^ k)
      (encCNFOver enc) encUnary :=
    (ComputableInPolyTime.unary_pow k).comp hln
  have hrn_k : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))).vertices ^ k)
      (encCNFOver enc) encUnary :=
    (ComputableInPolyTime.unary_pow k).comp hrn
  have hedges : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let h := doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))
        radixPowEdges k h.edges.length h.vertices (biregIncidence h))
      (encCNFOver enc) (encList (Edge.encoding (encPi (encPi encAlp)))) :=
    (isPolyTime_radixPowEdges k).comp ((hln.prod hrn).prod hinc)
  have hgraph : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let h := doubleEq (regularConnectedGraph (guardGraph (gapGraph φ)))
        radixPow k h.edges.length h.vertices (biregIncidence h))
      (encCNFOver enc) (Graph.encoding (encPi (encPi encAlp))) :=
    Graph.isPolyTime_mk (ComputableInPolyTime.unary_add' hln_k hrn_k) hedges
  exact (hln_k.prod hrn_k).prod hgraph

/-- Full structural, completeness, and Holenstein soundness specification of `baseBipartite k φ`. -/
theorem baseBipartite_spec (k : ℕ) (φ : CNF ℕ) :
    let out := baseBipartite k φ
    let U := out.1.1
    let W := out.1.2
    let B := out.2
    0 < U ∧ 0 < W ∧
    (∀ e ∈ B.edges, e.src < U ∧ e.dst < W) ∧
    B.NoParallelEdges ∧
    (∀ u : Fin U, B.edges.countP (fun e => decide (e.src = u.val)) = 2 ^ k) ∧
    (∀ w : Fin W, B.edges.countP (fun e => decide (e.dst = w.val)) = (4 * d0) ^ k) ∧
    (∀ u v : Fin U, Relation.ReflTransGen (fun a b : Fin U =>
      ∃ e₁ ∈ B.edges, ∃ e₂ ∈ B.edges, e₁.src = a.val ∧ e₂.src = b.val ∧ e₁.dst = e₂.dst) u v) ∧
    (φ.Satisfiable →
      ∃ (ℓ : Fin U → Fin k → Alp × Alp) (r : Fin W → Fin k → Alp),
        ∀ e ∈ B.edges, ∀ (hu : e.src < U) (hw : e.dst < W),
          e.constraint (ℓ ⟨e.src, hu⟩) = r ⟨e.dst, hw⟩) ∧
    (¬ φ.Satisfiable →
      ∀ (ℓ : Fin U → Fin k → Alp × Alp) (r : Fin W → Fin k → Alp),
        (B.edges.countP (fun e =>
          if h : e.src < U ∧ e.dst < W then
            decide (e.constraint (ℓ ⟨e.src, h.1⟩) = r ⟨e.dst, h.2⟩)
          else false) : ℝ) / B.edges.length ≤
        (1 - εBase ^ 3 / 6000) ^ ((k : ℝ) / 21)) := by
  set g₀ := gapGraph φ
  set g₁ := guardGraph g₀
  set g₂ := regularConnectedGraph g₁
  set h := doubleEq g₂
  set inc := biregIncidence h
  have hg₁_wf : g₁.WellFormed := wellFormed_guardGraph (wellFormed_gapGraph φ)
  have hg₁_epos : 0 < g₁.edges.length := edges_pos_guardGraph g₀
  have hg₁_ne : ∀ d ∈ g₁.edges, ∃ a b : Alp, d.constraint a b = true :=
    nonempty_constraint_guardGraph g₀
  have hg₂_wf : g₂.WellFormed := wellFormed_regularConnectedGraph g₁
  have hg₂_ne : ∀ d ∈ g₂.edges, ∃ a b : Alp, d.constraint a b = true :=
    nonempty_constraint_regularConnectedGraph hg₁_ne
  obtain ⟨hg₂_reg, hg₂_conn⟩ := regular_and_connected_regularConnectedGraph g₁
  have hh_wf : h.WellFormed := wellFormed_doubleEq hg₂_wf
  have hh_loop : h.IsLoopless := isLoopless_doubleEq g₂
  have hh_ne : ∀ d ∈ h.edges, ∃ a b : Alp, d.constraint a b = true :=
    nonempty_constraint_doubleEq hg₂_ne
  have hh_reg : ∀ v : Fin h.vertices,
      h.edges.countP (fun d => decide (d.src = v.val)) = 2 * d0 ∧
      h.edges.countP (fun d => decide (d.dst = v.val)) = 2 * d0 :=
    regular_doubleEq hg₂_reg
  have hh_conn := connected_doubleEq d0_pos hg₂_reg hg₂_conn
  have hh_vpos : 0 < h.vertices := by
    rw [show h.vertices = 2 * g₂.vertices from vertices_doubleEq g₂,
      vertices_regularConnectedGraph g₁]
    omega
  have hh_epos : 0 < h.edges.length := by
    let hv0 : Fin h.vertices := ⟨0, hh_vpos⟩
    have hcnt : h.edges.countP (fun d => decide (d.src = 0)) = 2 * d0 := (hh_reg hv0).1
    have hle := List.countP_le_length (p := fun d : Edge (Alp → Alp → Bool) => decide (d.src = 0))
      (l := h.edges)
    have hd0 := d0_pos
    omega
  have hinc_ep := endpoints_biregIncidence hh_wf
  have hinc_par : inc.NoParallelEdges :=
    LabelCoverIncidence.noParallelEdges_incidence allAlpPairs (a0, a0) hh_loop
  have hinc_L : ∀ u : Fin h.edges.length, inc.edges.countP (fun e => decide (e.src = u.val)) = 2 :=
    leftDeg_biregIncidence h
  have hinc_R : ∀ w : Fin h.vertices,
      inc.edges.countP (fun e => decide (e.dst = w.val)) = 4 * d0 := by
    intro w
    have hdeg := rightDeg_biregIncidence hh_reg w
    change (biregIncidence h).edges.countP (fun e => decide (e.dst = w.val)) = 4 * d0
    omega
  have hinc_deg : ∀ u : Fin h.edges.length, ∃ e ∈ inc.edges, e.src = u.val := by
    intro u
    have hc : 0 < inc.edges.countP (fun e => decide (e.src = u.val)) := by rw [hinc_L u]; omega
    obtain ⟨e, he, hs⟩ := List.countP_pos_iff.mp hc
    exact ⟨e, he, of_decide_eq_true hs⟩
  have hinc_conn := twoStepConnected_biregIncidence hh_wf hh_conn
  have hbireg := biRegular_radixPowEdges hh_epos hh_vpos hinc_ep hinc_L hinc_R k
  refine ⟨Nat.pow_pos hh_epos, Nat.pow_pos hh_vpos,
    endpoints_radixPowEdges hh_epos hh_vpos hinc_ep,
    noParallelEdges_radixPow hh_epos hh_vpos hinc_ep hinc_par,
    hbireg.1, hbireg.2,
    twoStepConnected_radixPowEdges hh_epos hinc_deg hinc_conn k,
    ?_, ?_⟩
  · intro hφ
    have hg₀_sat : (g₀.toGraph id).Satisfiable := (satisfiable_gapGraph_iff φ).mpr hφ
    have hg₁_sat : (g₁.toGraph id).Satisfiable := (satisfiable_guardGraph_iff g₀).mpr hg₀_sat
    have hg₂_sat : (g₂.toGraph id).Satisfiable :=
      (satisfiable_regularConnectedGraph_iff g₁).mpr hg₁_sat
    have hh_sat : (h.toGraph id).Satisfiable := satisfiable_doubleEq_of_satisfiable hg₂_sat
    have hinc_sat : (inc.toGraph projectionEval).Satisfiable := by
      change ((biregIncidence h).toGraph projectionEval).Satisfiable
      rw [biregIncidence_eq_reduce hh_ne]
      exact LabelCoverIncidence.satisfiable_reduce allAlpPairs mem_allAlpPairs a0 a1 hh_sat
    exact satisfiable_radixPowEdges hh_epos hh_vpos hinc_ep hinc_sat
  · intro hφ ℓ r
    have hg₀_unsat : ¬ (g₀.toGraph id).Satisfiable := fun hs =>
      hφ ((satisfiable_gapGraph_iff φ).mp hs)
    have hg₁_gap : ConstraintGraph.Amplification.Arithmetic.gap ≤ (g₁.toGraph id).unsatVal :=
      gap_le_unsatVal_guardGraph hg₀_unsat (gap_le_unsatVal_gapGraph φ hφ)
    have hg₂_gap : cPre * ConstraintGraph.Amplification.Arithmetic.gap ≤ (g₂.toGraph id).unsatVal :=
      (mul_le_mul_of_nonneg_left hg₁_gap cPre_pos.le).trans
        (cPre_mul_unsatVal_le_regularConnectedGraph g₁)
    have hh_gap :
        cPre * ConstraintGraph.Amplification.Arithmetic.gap / 4 ≤ (h.toGraph id).unsatVal :=
      (div_le_div_of_nonneg_right hg₂_gap (by norm_num)).trans (quarter_unsatVal_le_doubleEq g₂)
    have hinc_gap : εBase ≤ (inc.toGraph projectionEval).unsatVal := by
      change εBase ≤ ((biregIncidence h).toGraph projectionEval).unsatVal
      rw [biregIncidence_eq_reduce hh_ne]
      have hred := LabelCoverIncidence.half_unsatVal_le_reduce allAlpPairs a0 a1 a0_ne_a1 h
      have : εBase = (cPre * ConstraintGraph.Amplification.Arithmetic.gap / 4) / 2 := by
        unfold εBase; ring
      rw [this]
      exact (div_le_div_of_nonneg_right hh_gap (by norm_num)).trans hred
    exact soundness_radixPowEdges hh_epos hh_vpos hinc_ep hinc_par hinc_gap ℓ r

end SLCStage

end Papers.lipics_itcs_2022_22
