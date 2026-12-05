module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.Prelims
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From Box-Dags to OBDD Refutations (Section 5)

This module formalizes Section 5 of Itsykson and Riazanov (MFCS 2022):
- `k`-party number-in-hand (NIH) deterministic communication protocols (`NIHProtocol`);
- **Lemma 18**: converting an `ℱ`-dag of size `|D|` over functions of `k`-party NIH cost `≤ c`
  into a `k`-dimensional box dag of size `O(|D| · 2 ^ (3 * c))`;
- **Lemma 20**: computing a `π`-OBDD of size `|D|` with an agreeing `k`-partition by a `k`-party
  NIH protocol of cost `≤ k * ⌈log₂ |D|⌉`;
- **Theorem 19**: converting a `π`-OBDD(`∧`, weakening) refutation of size `S` into a
  `k`-dimensional box dag for `Search_φ` of size `S ^ O(k)`.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms

/-! ### `k`-party number-in-hand communication protocols -/

section NIH

/-- A deterministic `k`-party number-in-hand communication protocol over inputs `∀ i : Fin k, X i`
with outputs in `O`. -/
inductive NIHProtocol {k : ℕ} (X : Fin k → Type*) (O : Type*) : Type _
  | output (o : O) : NIHProtocol X O
  | speak (p : Fin k) (msg : X p → Bool) (lo hi : NIHProtocol X O) : NIHProtocol X O

namespace NIHProtocol

variable {k : ℕ} {X : Fin k → Type*} {O : Type*}

/-- Evaluate a `k`-party NIH protocol on input `x`. -/
@[expose] def eval : NIHProtocol X O → ((i : Fin k) → X i) → O
  | .output o, _ => o
  | .speak p msg lo hi, x => if msg (x p) then hi.eval x else lo.eval x

/-- Communication cost (depth, in bits) of a `k`-party NIH protocol. -/
@[expose] def cost : NIHProtocol X O → ℕ
  | .output _ => 0
  | .speak _ _ lo hi => 1 + max lo.cost hi.cost

/-- Party `p` sends `d` bits encoding a number `< 2 ^ d` and continues with `cont`. -/
def sendBits (p : Fin k) : (d : ℕ) → (X p → Fin (2 ^ d)) →
    (Fin (2 ^ d) → NIHProtocol X O) → NIHProtocol X O
  | 0, _, cont => cont ⟨0, by norm_num⟩
  | d + 1, f, cont =>
    .speak p (fun xp => (f xp).val % 2 == 1)
      (sendBits p d
        (fun xp => ⟨(f xp).val / 2, by have := (f xp).isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun q => cont ⟨2 * q.val, by have := q.isLt; have := Nat.pow_succ 2 d; omega⟩))
      (sendBits p d
        (fun xp => ⟨(f xp).val / 2, by have := (f xp).isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun q => cont ⟨2 * q.val + 1, by have := q.isLt; have := Nat.pow_succ 2 d; omega⟩))

theorem eval_sendBits (p : Fin k) (d : ℕ) (f : X p → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → NIHProtocol X O) (x : (i : Fin k) → X i) :
    (sendBits p d f cont).eval x = (cont (f (x p))).eval x := by
  induction d with
  | zero =>
    have hf : f (x p) = ⟨0, by norm_num⟩ := Fin.ext (by have := (f (x p)).isLt; omega)
    simp [sendBits, hf]
  | succ d ih =>
    simp only [sendBits, eval]
    by_cases hmod : (f (x p)).val % 2 = 1
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      rw [ih]
      congr 2
      apply Fin.ext
      dsimp only
      omega
    · have hmod0 : (f (x p)).val % 2 = 0 := by omega
      simp only [hmod0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      congr 2
      apply Fin.ext
      dsimp only
      omega

theorem cost_sendBits_le (p : Fin k) (d : ℕ) (f : X p → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → NIHProtocol X O) (c : ℕ) (hc : ∀ q, (cont q).cost ≤ c) :
    (sendBits p d f cont).cost ≤ d + c := by
  induction d with
  | zero => simpa [sendBits] using hc ⟨0, by norm_num⟩
  | succ d ih =>
    simp only [sendBits, cost]
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    have h1 := ih
      (fun xp => ⟨(f xp).val / 2, by have := (f xp).isLt; omega⟩)
      (fun q => cont ⟨2 * q.val, by have := q.isLt; omega⟩) (fun _ => hc _)
    have h2 := ih
      (fun xp => ⟨(f xp).val / 2, by have := (f xp).isLt; omega⟩)
      (fun q => cont ⟨2 * q.val + 1, by have := q.isLt; omega⟩) (fun _ => hc _)
    omega

/-- Party `p` sends an element of `Fin m` using `⌈log₂ m⌉` bits. -/
def sendFin (p : Fin k) {m : ℕ} (hm : 0 < m) (f : X p → Fin m)
    (cont : Fin m → NIHProtocol X O) : NIHProtocol X O :=
  let d := Nat.clog 2 m
  have hle : m ≤ 2 ^ d := Nat.le_pow_clog (by omega) m
  sendBits p d (fun xp => ⟨(f xp).val, (f xp).isLt.trans_le hle⟩)
    (fun q => if hq : q.val < m then cont ⟨q.val, hq⟩ else cont ⟨0, hm⟩)

theorem eval_sendFin (p : Fin k) {m : ℕ} (hm : 0 < m) (f : X p → Fin m)
    (cont : Fin m → NIHProtocol X O) (x : (i : Fin k) → X i) :
    (sendFin p hm f cont).eval x = (cont (f (x p))).eval x := by
  unfold sendFin
  rw [eval_sendBits]
  simp [(f (x p)).isLt]

theorem cost_sendFin_le (p : Fin k) {m : ℕ} (hm : 0 < m) (f : X p → Fin m)
    (cont : Fin m → NIHProtocol X O) (c : ℕ) (hc : ∀ q, (cont q).cost ≤ c) :
    (sendFin p hm f cont).cost ≤ Nat.clog 2 m + c := by
  unfold sendFin
  refine cost_sendBits_le p (Nat.clog 2 m) _ _ c fun q => ?_
  split_ifs with hq
  · exact hc ⟨q.val, hq⟩
  · exact hc ⟨0, hm⟩

/-- The list of boxes corresponding to leaves of `P` with output `b`. -/
def leafBoxes : NIHProtocol X Bool → Bool → List (Set ((i : Fin k) → X i))
  | .output o, b => if o == b then [Set.univ] else []
  | .speak p msg lo hi, b =>
    (lo.leafBoxes b).map (fun B => B ∩ {x | msg (x p) = false}) ++
    (hi.leafBoxes b).map (fun B => B ∩ {x | msg (x p) = true})

theorem isBox_inter_coord {B : Set ((i : Fin k) → X i)} (hB : IsBox B)
    (p : Fin k) (S : Set (X p)) :
    IsBox (B ∩ {x | x p ∈ S}) := by
  classical
  obtain ⟨A, rfl⟩ := hB
  refine ⟨fun i => if h : i = p then A i ∩ (h ▸ S) else A i, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hxp⟩ i
    split_ifs with h
    · subst h; exact ⟨hx i, hxp⟩
    · exact hx i
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i
      split_ifs at hi with heq
      · exact hi.1
      · exact hi
    · have hp := h p
      simp only [↓reduceDIte] at hp
      exact hp.2

theorem isBox_univ : IsBox (Set.univ : Set ((i : Fin k) → X i)) :=
  ⟨fun _ => Set.univ, by ext x; simp⟩

theorem isBox_empty (h : 0 < k) : IsBox (∅ : Set ((i : Fin k) → X i)) := by
  refine ⟨fun _ => ∅, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_forall]
  exact ⟨⟨0, h⟩, id⟩

theorem isBox_of_mem_leafBoxes (P : NIHProtocol X Bool) (b : Bool)
    {B : Set ((i : Fin k) → X i)} (hB : B ∈ P.leafBoxes b) : IsBox B := by
  induction P generalizing B with
  | output o =>
    simp only [leafBoxes] at hB
    split_ifs at hB
    · simp only [List.mem_singleton] at hB
      exact hB ▸ isBox_univ
    · exact (List.not_mem_nil hB).elim
  | speak p msg lo hi ihlo ihhi =>
    simp only [leafBoxes, List.mem_append, List.mem_map] at hB
    rcases hB with ⟨B', hB', rfl⟩ | ⟨B', hB', rfl⟩
    · exact isBox_inter_coord (ihlo hB') p {xp | msg xp = false}
    · exact isBox_inter_coord (ihhi hB') p {xp | msg xp = true}

theorem length_leafBoxes_le (P : NIHProtocol X Bool) (b : Bool) :
    (P.leafBoxes b).length ≤ 2 ^ P.cost := by
  induction P with
  | output o =>
    simp only [leafBoxes, cost, pow_zero]
    split_ifs <;> simp
  | speak p msg lo hi ihlo ihhi =>
    simp only [leafBoxes, cost, List.length_append, List.length_map]
    have h1 : 2 ^ lo.cost ≤ 2 ^ max lo.cost hi.cost :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have h2 : 2 ^ hi.cost ≤ 2 ^ max lo.cost hi.cost :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpow : 2 ^ (1 + max lo.cost hi.cost) =
        2 ^ max lo.cost hi.cost + 2 ^ max lo.cost hi.cost := by
      rw [Nat.add_comm, pow_succ, mul_two]
    omega

theorem mem_leafBoxes_iff (P : NIHProtocol X Bool) (b : Bool) (x : (i : Fin k) → X i) :
    (∃ B ∈ P.leafBoxes b, x ∈ B) ↔ P.eval x = b := by
  induction P with
  | output o =>
    simp only [leafBoxes, eval]
    by_cases hob : o = b
    · subst hob; simp
    · have hbeq : (o == b) = false := beq_false_of_ne hob
      simp [hbeq, hob]
  | speak p msg lo hi ihlo ihhi =>
    simp only [leafBoxes, eval, List.mem_append, List.mem_map]
    cases hxp : msg (x p) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← ihlo]
      constructor
      · rintro ⟨_, (⟨B', hB', rfl⟩ | ⟨B', _, rfl⟩), hx⟩
        · exact ⟨B', hB', hx.1⟩
        · exact (Bool.false_ne_true (hxp.symm.trans hx.2)).elim
      · rintro ⟨B', hB', hx⟩
        exact ⟨B' ∩ {y | msg (y p) = false}, Or.inl ⟨B', hB', rfl⟩, hx, hxp⟩
    | true =>
      simp only [↓reduceIte]
      rw [← ihhi]
      constructor
      · rintro ⟨_, (⟨B', _, rfl⟩ | ⟨B', hB', rfl⟩), hx⟩
        · exact Bool.noConfusion (hxp.symm.trans hx.2)
        · exact ⟨B', hB', hx.1⟩
      · rintro ⟨B', hB', hx⟩
        exact ⟨B' ∩ {y | msg (y p) = true}, Or.inr ⟨B', hB', rfl⟩, hx, hxp⟩

end NIHProtocol

/-! ### Lemma 18: `ℱ`-dag over NIH protocols to box-dag -/

/-- Family of zero-sets of `k`-party NIH protocols of cost at most `c`. -/
@[expose] def nihZeroSetFamily {k : ℕ} (X : Fin k → Type*) (c : ℕ) :
    Set (Set ((i : Fin k) → X i)) :=
  {A | ∃ P : NIHProtocol X Bool, P.cost ≤ c ∧ A = {x | P.eval x = false}}

private theorem lastCases_castLE_box {α : Type*} {n : ℕ} (a : α) (f : Fin n → α)
    {m : ℕ} (hm : m ≤ n) (v : Fin m) :
    Fin.lastCases a f (v.castLE (Nat.le_succ_of_le hm)) = f (v.castLE hm) := by
  have hcast : v.castLE (Nat.le_succ_of_le hm) = (v.castLE hm).castSucc := Fin.ext rfl
  rw [hcast, Fin.lastCases_castSucc]

/-- A partial box-dag buffer (a list of nodes in topological order without designated root). -/
private structure BoxBuf {k : ℕ} (X : Fin k → Type*) (𝒪 : Type*)
    (S : ((i : Fin k) → X i) → 𝒪 → Prop) where
  size : ℕ
  label : Fin size → Set ((i : Fin k) → X i)
  label_box : ∀ u, IsBox (label u)
  step : (u : Fin size) → 𝒪 ⊕ (Fin u.val × Fin u.val)
  leaf_ok : ∀ u o, step u = .inl o → ∀ x ∈ label u, S x o
  inner_ok : ∀ u v w, step u = .inr (v, w) →
    label u ⊆ label (v.castLE (Nat.le_of_lt u.isLt)) ∪ label (w.castLE (Nat.le_of_lt u.isLt))

private def BoxBuf.pushLeaf {k : ℕ} {X : Fin k → Type*} {𝒪 : Type*}
    {S : ((i : Fin k) → X i) → 𝒪 → Prop} (buf : BoxBuf X 𝒪 S)
    (B : Set ((i : Fin k) → X i)) (hB : IsBox B) (o : 𝒪) (hok : ∀ x ∈ B, S x o) :
    BoxBuf X 𝒪 S where
  size := buf.size + 1
  label := Fin.lastCases B buf.label
  label_box u := by
    induction u using Fin.lastCases with
    | last => simpa using hB
    | cast u => simpa using buf.label_box u
  step u := Fin.lastCases (.inl o) (fun u => buf.step u) u
  leaf_ok u o' ho' x hx := by
    induction u using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Sum.inl.injEq] at ho' hx
      subst ho'
      exact hok x hx
    | cast u =>
      simp only [Fin.lastCases_castSucc] at ho' hx
      exact buf.leaf_ok u o' ho' x hx
  inner_ok u v w hvw := by
    induction u using Fin.lastCases with
    | last => simp at hvw
    | cast u =>
      simp only [Fin.lastCases_castSucc] at hvw
      have hv := lastCases_castLE_box B buf.label (Nat.le_of_lt u.isLt) v
      have hw := lastCases_castLE_box B buf.label (Nat.le_of_lt u.isLt) w
      simpa only [Fin.lastCases_castSucc, hv, hw] using buf.inner_ok u v w hvw

private def BoxBuf.pushInner {k : ℕ} {X : Fin k → Type*} {𝒪 : Type*}
    {S : ((i : Fin k) → X i) → 𝒪 → Prop} (buf : BoxBuf X 𝒪 S)
    (B : Set ((i : Fin k) → X i)) (hB : IsBox B) (v w : Fin buf.size)
    (hcov : B ⊆ buf.label v ∪ buf.label w) :
    BoxBuf X 𝒪 S where
  size := buf.size + 1
  label := Fin.lastCases B buf.label
  label_box u := by
    induction u using Fin.lastCases with
    | last => simpa using hB
    | cast u => simpa using buf.label_box u
  step u := Fin.lastCases (.inr (v, w)) (fun u => buf.step u) u
  leaf_ok u o' ho' x hx := by
    induction u using Fin.lastCases with
    | last => simp at ho'
    | cast u =>
      simp only [Fin.lastCases_castSucc] at ho' hx
      exact buf.leaf_ok u o' ho' x hx
  inner_ok u v' w' hvw := by
    induction u using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Sum.inr.injEq, Prod.mk.injEq] at hvw
      obtain ⟨rfl, rfl⟩ := hvw
      have hv := lastCases_castLE_box B buf.label le_rfl v
      have hw := lastCases_castLE_box B buf.label le_rfl w
      simpa only [Fin.lastCases_last, hv, hw, Fin.castLE_rfl, id_eq] using hcov
    | cast u =>
      simp only [Fin.lastCases_castSucc] at hvw
      have hv := lastCases_castLE_box B buf.label (Nat.le_of_lt u.isLt) v'
      have hw := lastCases_castLE_box B buf.label (Nat.le_of_lt u.isLt) w'
      simpa only [Fin.lastCases_castSucc, hv, hw] using buf.inner_ok u v' w' hvw

/-- Grow a box-dag buffer along a protocol tree `P` starting at box `B`, delegating each leaf
`(o, B_leaf)` to a continuation builder `onLeaf`. Each leaf additionally carries the exact leaf
box `L ∈ P.leafBoxes o` containing `B_leaf`. -/
private theorem BoxBuf.attachProtocol {k : ℕ} {X : Fin k → Type*} {𝒪 : Type*}
    {S : ((i : Fin k) → X i) → 𝒪 → Prop}
    (P : NIHProtocol X Bool)
    (buf : BoxBuf X 𝒪 S)
    (B : Set ((i : Fin k) → X i)) (hB : IsBox B)
    (M : ℕ)
    (onLeaf : ∀ (buf' : BoxBuf X 𝒪 S) (B' L : Set ((i : Fin k) → X i)),
      IsBox B' → B' ⊆ B → ∀ (o : Bool), L ∈ P.leafBoxes o → B' ⊆ L →
      (∀ u : Fin buf.size, ∃ u' : Fin buf'.size, buf'.label u' = buf.label u) →
      ∃ (buf'' : BoxBuf X 𝒪 S) (r : Fin buf''.size),
        buf''.size ≤ buf'.size + M ∧
        (∀ u : Fin buf'.size, ∃ u' : Fin buf''.size, buf''.label u' = buf'.label u) ∧
        B' ⊆ buf''.label r) :
    ∃ (buf' : BoxBuf X 𝒪 S) (r : Fin buf'.size),
      buf'.size + 1 ≤ buf.size + 2 ^ P.cost * (M + 1) ∧
      (∀ u : Fin buf.size, ∃ u' : Fin buf'.size, buf'.label u' = buf.label u) ∧
      B ⊆ buf'.label r := by
  induction P generalizing buf B with
  | output o =>
    have hL : Set.univ ∈ (NIHProtocol.output (X := X) o).leafBoxes o := by
      simp [NIHProtocol.leafBoxes]
    obtain ⟨buf', r, hsz, hpres, hcov⟩ :=
      onLeaf buf B Set.univ hB Set.Subset.rfl o hL (Set.subset_univ B) (fun u => ⟨u, rfl⟩)
    refine ⟨buf', r, ?_, hpres, hcov⟩
    simp only [NIHProtocol.cost, pow_zero, one_mul]
    omega
  | speak p msg lo hi ihlo ihhi =>
    set B₀ := B ∩ {x | msg (x p) = false}
    set B₁ := B ∩ {x | msg (x p) = true}
    have hB₀ : IsBox B₀ := NIHProtocol.isBox_inter_coord hB p {xp | msg xp = false}
    have hB₁ : IsBox B₁ := NIHProtocol.isBox_inter_coord hB p {xp | msg xp = true}
    have honLo : ∀ (buf' : BoxBuf X 𝒪 S) (B' L : Set ((i : Fin k) → X i)),
        IsBox B' → B' ⊆ B₀ → ∀ (o : Bool), L ∈ lo.leafBoxes o → B' ⊆ L →
        (∀ u : Fin buf.size, ∃ u' : Fin buf'.size, buf'.label u' = buf.label u) →
        ∃ (buf'' : BoxBuf X 𝒪 S) (r : Fin buf''.size),
          buf''.size ≤ buf'.size + M ∧
          (∀ u : Fin buf'.size, ∃ u' : Fin buf''.size, buf''.label u' = buf'.label u) ∧
          B' ⊆ buf''.label r := by
      intro buf' B' L hB' hsub o hL hB'L hpres
      refine onLeaf buf' B' (L ∩ {x | msg (x p) = false}) hB'
        (hsub.trans Set.inter_subset_left) o ?_ (fun x hx => ⟨hB'L hx, (hsub hx).2⟩) hpres
      exact List.mem_append_left _ (List.mem_map.2 ⟨L, hL, rfl⟩)
    obtain ⟨buf1, r₀, hsz1, hpres1, hcov₀⟩ := ihlo buf B₀ hB₀ honLo
    have honHi : ∀ (buf' : BoxBuf X 𝒪 S) (B' L : Set ((i : Fin k) → X i)),
        IsBox B' → B' ⊆ B₁ → ∀ (o : Bool), L ∈ hi.leafBoxes o → B' ⊆ L →
        (∀ u : Fin buf1.size, ∃ u' : Fin buf'.size, buf'.label u' = buf1.label u) →
        ∃ (buf'' : BoxBuf X 𝒪 S) (r : Fin buf''.size),
          buf''.size ≤ buf'.size + M ∧
          (∀ u : Fin buf'.size, ∃ u' : Fin buf''.size, buf''.label u' = buf'.label u) ∧
          B' ⊆ buf''.label r := by
      intro buf' B' L hB' hsub o hL hB'L hpres
      refine onLeaf buf' B' (L ∩ {x | msg (x p) = true}) hB'
        (hsub.trans Set.inter_subset_left) o ?_ (fun x hx => ⟨hB'L hx, (hsub hx).2⟩)
        (fun u => by
          obtain ⟨u1, hu1⟩ := hpres1 u
          obtain ⟨u', hu'⟩ := hpres u1
          exact ⟨u', hu'.trans hu1⟩)
      exact List.mem_append_right _ (List.mem_map.2 ⟨L, hL, rfl⟩)
    obtain ⟨buf2, r₁, hsz2, hpres2, hcov₁⟩ := ihhi buf1 B₁ hB₁ honHi
    obtain ⟨r₀', hr₀'⟩ := hpres2 r₀
    have hcov : B ⊆ buf2.label r₀' ∪ buf2.label r₁ := by
      intro x hx
      cases hxp : msg (x p) with
      | false => left; rw [hr₀']; exact hcov₀ ⟨hx, hxp⟩
      | true => right; exact hcov₁ ⟨hx, hxp⟩
    let buf3 := buf2.pushInner B hB r₀' r₁ hcov
    refine ⟨buf3, Fin.last buf2.size, ?_, ?_, ?_⟩
    · change (buf2.size + 1) + 1 ≤ _
      have h1 : 2 ^ lo.cost ≤ 2 ^ max lo.cost hi.cost :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ hi.cost ≤ 2 ^ max lo.cost hi.cost :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hpow : 2 ^ (1 + max lo.cost hi.cost) =
          2 ^ max lo.cost hi.cost + 2 ^ max lo.cost hi.cost := by
        rw [Nat.add_comm, pow_succ, mul_two]
      simp only [NIHProtocol.cost]
      rw [hpow]
      have hm1 : 2 ^ lo.cost * (M + 1) ≤ 2 ^ max lo.cost hi.cost * (M + 1) :=
        Nat.mul_le_mul_right _ h1
      have hm2 : 2 ^ hi.cost * (M + 1) ≤ 2 ^ max lo.cost hi.cost * (M + 1) :=
        Nat.mul_le_mul_right _ h2
      nlinarith
    · intro u
      obtain ⟨u1, hu1⟩ := hpres1 u
      obtain ⟨u2, hu2⟩ := hpres2 u1
      exact ⟨u2.castSucc, by simpa [buf3, BoxBuf.pushInner] using hu2.trans hu1⟩
    · simp [buf3, BoxBuf.pushInner]

/-- **Lemma 18 ([25])**: Any `ℱ`-dag `D` solving `S` where `ℱ` consists of zero-sets of `k`-party
NIH protocols of cost at most `c` can be converted into a `k`-dimensional box dag solving `S` of
size at most `12 * D.size * 2 ^ (3 * c)`. -/
theorem lemma18_fDag_to_boxDag {k : ℕ} {X : Fin k → Type*} {𝒪 : Type*}
    {S : ((i : Fin k) → X i) → 𝒪 → Prop} {c : ℕ}
    (D : FDag ((i : Fin k) → X i) 𝒪 (nihZeroSetFamily X c) S) :
    ∃ B : BoxDag X 𝒪 S, B.size ≤ 12 * D.size * 2 ^ (3 * c) := by
  classical
  have hDpos : 0 < D.size := Nat.lt_of_le_of_lt (Nat.zero_le _) D.root.isLt
  -- Node `0` of `D` must be a leaf, giving a fallback output `o₀ : 𝒪`
  have ho₀ : ∃ o₀ : 𝒪, D.step ⟨0, hDpos⟩ = .inl o₀ := by
    cases h0 : D.step ⟨0, hDpos⟩ with
    | inl o => exact ⟨o, rfl⟩
    | inr vw => exact vw.1.elim0
  obtain ⟨o₀, ho₀⟩ := ho₀
  -- Handle `k = 0` separately (domain is a subsingleton, walk `D` from `D.root` to a leaf)
  by_cases hk : k = 0
  · subst hk
    let x₀ : (i : Fin 0) → X i := fun i => i.elim0
    have hwalk : ∀ (n : ℕ) (u : Fin D.size), u.val ≤ n → x₀ ∈ D.label u → ∃ o : 𝒪, S x₀ o := by
      intro n
      induction n with
      | zero =>
        intro u hu hx
        cases hs : D.step u with
        | inl o => exact ⟨o, D.leaf_ok u o hs x₀ hx⟩
        | inr vw => exact absurd vw.1.isLt (by omega)
      | succ n ih =>
        intro u hu hx
        cases hs : D.step u with
        | inl o => exact ⟨o, D.leaf_ok u o hs x₀ hx⟩
        | inr vw =>
          rcases D.inner_ok u vw.1 vw.2 hs hx with h1 | h2
          · exact ih (vw.1.castLE (Nat.le_of_lt u.isLt)) (by simp; omega) h1
          · exact ih (vw.2.castLE (Nat.le_of_lt u.isLt)) (by simp; omega) h2
    obtain ⟨o, ho⟩ := hwalk D.size D.root (Nat.le_of_lt D.root.isLt) (by rw [D.root_eq]; trivial)
    refine ⟨{
      size := 1
      root := ⟨0, Nat.zero_lt_one⟩
      label := fun _ => Set.univ
      label_mem := fun _ => NIHProtocol.isBox_univ
      root_eq := rfl
      step := fun _ => .inl o
      leaf_ok := fun _ o' ho' x _ => by
        simp only [Sum.inl.injEq] at ho'
        subst ho'
        have hxx : x = x₀ := funext fun i => i.elim0
        exact hxx ▸ ho
      inner_ok := fun _ _ _ h => by simp at h }, ?_⟩
    have h1 : 1 ≤ 2 ^ (3 * c) := Nat.one_le_two_pow
    nlinarith
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  -- Choose a cost-`≤ c` NIH protocol `prot u` for each node `u` of `D`
  have hprot : ∀ u : Fin D.size, ∃ P : NIHProtocol X Bool,
      P.cost ≤ c ∧ D.label u = {x | P.eval x = false} := fun u => D.label_mem u
  choose prot hcost hlabel using hprot
  -- Initial buffer has 1 dummy node `0` with empty box `∅` (valid leaf with `o₀`)
  let initBuf : BoxBuf X 𝒪 S :=
    { size := 1
      label := fun _ => ∅
      label_box := fun _ => NIHProtocol.isBox_empty hkpos
      step := fun _ => .inl o₀
      leaf_ok := fun _ _ _ _ hx => hx.elim
      inner_ok := fun _ _ _ h => by simp at h }
  let StepCost := 4 * 2 ^ (3 * c)
  suffices hbuild : ∀ t (_ : t ≤ D.size),
      ∃ buf : BoxBuf X 𝒪 S,
        buf.size ≤ 1 + t * StepCost ∧
        (0 < buf.size) ∧
        (∀ (u : Fin D.size), u.val < t →
          ∀ B ∈ (prot u).leafBoxes false, ∃ w : Fin buf.size, B ⊆ buf.label w) by
    obtain ⟨buf, hbufsz, hbufpos, hcover⟩ := hbuild D.size le_rfl
    have hrootAll : ∀ x, (prot D.root).eval x = false := by
      intro x
      have hx : x ∈ D.label D.root := by rw [D.root_eq]; trivial
      rw [hlabel D.root] at hx
      exact hx
    obtain ⟨buf', r, hsz', _, hrcov⟩ :=
      BoxBuf.attachProtocol (prot D.root) buf Set.univ NIHProtocol.isBox_univ 0
        (fun buf1 B' L _ _ o hL hB'L hpres => by
          cases o with
          | true =>
            have hBe : B' = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
              have h1 : (prot D.root).eval x = true :=
                (NIHProtocol.mem_leafBoxes_iff _ true x).1 ⟨L, hL, hB'L hx⟩
              have h2 := hrootAll x
              rw [h2] at h1; cases h1
            obtain ⟨u', _⟩ := hpres ⟨0, hbufpos⟩
            exact ⟨buf1, u', le_rfl, fun u => ⟨u, rfl⟩, hBe ▸ Set.empty_subset _⟩
          | false =>
            obtain ⟨w, hw⟩ := hcover D.root D.root.isLt L hL
            obtain ⟨w', hw'⟩ := hpres w
            exact ⟨buf1, w', le_rfl, fun u => ⟨u, rfl⟩,
              hB'L.trans (hw.trans (hw' ▸ Set.Subset.rfl))⟩)
    -- Push a final root node with label `Set.univ` pointing to `(r, r)`
    let finalBuf := buf'.pushInner Set.univ NIHProtocol.isBox_univ r r (by
      rw [Set.union_self]; exact hrcov)
    refine ⟨{
      size := finalBuf.size
      root := Fin.last buf'.size
      label := finalBuf.label
      label_mem := finalBuf.label_box
      root_eq := by simp [finalBuf, BoxBuf.pushInner]
      step := finalBuf.step
      leaf_ok := finalBuf.leaf_ok
      inner_ok := finalBuf.inner_ok }, ?_⟩
    change buf'.size + 1 ≤ 12 * D.size * 2 ^ (3 * c)
    have hpow1 : 2 ^ (prot D.root).cost ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (hcost D.root)
    have hpow2 : 2 ^ c ≤ 2 ^ (3 * c) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpowPos : 1 ≤ 2 ^ (3 * c) := Nat.one_le_two_pow
    have hstep : StepCost = 4 * 2 ^ (3 * c) := rfl
    nlinarith
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨initBuf, by simp [initBuf], by simp [initBuf], fun u hu => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨buf, hbufsz, hbufpos, hcover⟩ := ih (Nat.le_of_lt ht)
    let u : Fin D.size := ⟨t, ht⟩
    cases hsu : D.step u with
    | inl o =>
      -- Leaf node `u`: push each box `B ∈ (prot u).leafBoxes false` as a leaf with output `o`
      suffices hpush : ∀ (bs : List (Set ((i : Fin k) → X i))),
          (∀ B ∈ bs, IsBox B ∧ B ⊆ D.label u) →
          ∃ buf' : BoxBuf X 𝒪 S,
            buf'.size ≤ buf.size + bs.length ∧
            (∀ w : Fin buf.size, ∃ w' : Fin buf'.size, buf'.label w' = buf.label w) ∧
            (∀ B ∈ bs, ∃ w : Fin buf'.size, B ⊆ buf'.label w) by
        obtain ⟨buf', hsz', hpres', hcov'⟩ := hpush ((prot u).leafBoxes false) fun B hB =>
          ⟨NIHProtocol.isBox_of_mem_leafBoxes _ false hB, fun x hx => by
            rw [hlabel u]
            exact (NIHProtocol.mem_leafBoxes_iff _ false x).1 ⟨B, hB, hx⟩⟩
        refine ⟨buf', ?_, ?_, fun v hv B hB => ?_⟩
        · have hblen : ((prot u).leafBoxes false).length ≤ 2 ^ c :=
            (NIHProtocol.length_leafBoxes_le _ false).trans
              (Nat.pow_le_pow_right (by omega) (hcost u))
          have hpow : 2 ^ c ≤ 2 ^ (3 * c) := Nat.pow_le_pow_right (by omega) (by omega)
          have hstep : StepCost = 4 * 2 ^ (3 * c) := rfl
          nlinarith
        · obtain ⟨w', _⟩ := hpres' ⟨0, hbufpos⟩
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) w'.isLt
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hlt | heq
          · obtain ⟨w, hw⟩ := hcover v hlt B hB
            obtain ⟨w', hw'⟩ := hpres' w
            exact ⟨w', hw.trans (hw' ▸ Set.Subset.rfl)⟩
          · have hvu : v = u := Fin.ext heq
            subst hvu
            exact hcov' B hB
      intro bs
      induction bs with
      | nil => intro _; exact ⟨buf, le_rfl, fun w => ⟨w, rfl⟩, fun _ h => (List.not_mem_nil h).elim⟩
      | cons B bs ihb =>
        intro hbs
        obtain ⟨buf1, hsz1, hpres1, hcov1⟩ := ihb fun B' hB' => hbs B' (List.mem_cons_of_mem _ hB')
        obtain ⟨hBbox, hBsub⟩ := hbs B List.mem_cons_self
        let buf2 := buf1.pushLeaf B hBbox o (fun x hx => D.leaf_ok u o hsu x (hBsub hx))
        refine ⟨buf2, ?_, ?_, ?_⟩
        · change buf1.size + 1 ≤ _; simp only [List.length_cons]; omega
        · intro w
          obtain ⟨w1, hw1⟩ := hpres1 w
          exact ⟨w1.castSucc, by simpa [buf2, BoxBuf.pushLeaf] using hw1⟩
        · intro B' hB'
          rcases List.mem_cons.1 hB' with rfl | hB'
          · exact ⟨Fin.last buf1.size, by simp [buf2, BoxBuf.pushLeaf]⟩
          · obtain ⟨w1, hw1⟩ := hcov1 B' hB'
            exact ⟨w1.castSucc, by simpa [buf2, BoxBuf.pushLeaf] using hw1⟩
    | inr vw =>
      rcases vw with ⟨v₁, v₂⟩
      let w₁ : Fin D.size := v₁.castLE (Nat.le_of_lt u.isLt)
      let w₂ : Fin D.size := v₂.castLE (Nat.le_of_lt u.isLt)
      have hcov_u : D.label u ⊆ D.label w₁ ∪ D.label w₂ := D.inner_ok u v₁ v₂ hsu
      -- For each `B ∈ (prot u).leafBoxes false`, attach `prot w₁`, and at every `true`-leaf
      -- of `prot w₁`, attach `prot w₂`!
      let M₂ := 2 ^ c
      have hstepOne : ∀ (buf0 : BoxBuf X 𝒪 S) (B : Set ((i : Fin k) → X i)),
          IsBox B → B ⊆ D.label u →
          (∀ w : Fin buf.size, ∃ w' : Fin buf0.size, buf0.label w' = buf.label w) →
          ∃ (buf1 : BoxBuf X 𝒪 S) (r : Fin buf1.size),
            buf1.size ≤ buf0.size + 4 * 2 ^ (2 * c) ∧
            (∀ w : Fin buf0.size, ∃ w' : Fin buf1.size, buf1.label w' = buf0.label w) ∧
            B ⊆ buf1.label r := by
        intro buf0 B hB hBsub hpres0
        obtain ⟨buf1, r, hsz1, hpres1, hrcov⟩ :=
          BoxBuf.attachProtocol (prot w₁) buf0 B hB M₂
            (fun bufA BA L₁ hBA hBAsub o₁ hL₁ hBAL₁ hpresA => by
              cases o₁ with
              | false =>
                obtain ⟨z, hz⟩ := hcover w₁ v₁.isLt L₁ hL₁
                obtain ⟨z0, hz0⟩ := hpres0 z
                obtain ⟨zA, hzA⟩ := hpresA z0
                exact ⟨bufA, zA, Nat.le_add_right _ _, fun w => ⟨w, rfl⟩,
                  hBAL₁.trans (hz.trans (by rw [hzA, hz0]))⟩
              | true =>
                -- Every `x ∈ BA` has `prot w₁ x = true`, hence `x ∈ D.label w₂`
                have hBAw₂ : BA ⊆ D.label w₂ := by
                  intro x hx
                  have h1 : (prot w₁).eval x = true :=
                    (NIHProtocol.mem_leafBoxes_iff _ true x).1 ⟨L₁, hL₁, hBAL₁ hx⟩
                  rcases hcov_u (hBsub (hBAsub hx)) with hw1 | hw2
                  · rw [hlabel w₁] at hw1; rw [hw1] at h1; cases h1
                  · exact hw2
                obtain ⟨bufB, r₂, hszB, hpresB, hr₂cov⟩ :=
                  BoxBuf.attachProtocol (prot w₂) bufA BA hBA 0
                    (fun bufC BC L₂ _ hBCsub o₂ hL₂ hBCL₂ hpresC => by
                      cases o₂ with
                      | false =>
                        obtain ⟨z, hz⟩ := hcover w₂ v₂.isLt L₂ hL₂
                        obtain ⟨z0, hz0⟩ := hpres0 z
                        obtain ⟨zA, hzA⟩ := hpresA z0
                        obtain ⟨zC, hzC⟩ := hpresC zA
                        exact ⟨bufC, zC, le_rfl, fun w => ⟨w, rfl⟩,
                          hBCL₂.trans (hz.trans (by rw [hzC, hzA, hz0]))⟩
                      | true =>
                        have hBCe : BC = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => by
                          have h2 : (prot w₂).eval x = true :=
                            (NIHProtocol.mem_leafBoxes_iff _ true x).1 ⟨L₂, hL₂, hBCL₂ hx⟩
                          have h2' := hBAw₂ (hBCsub hx)
                          rw [hlabel w₂] at h2'; rw [h2'] at h2; cases h2
                        obtain ⟨z0, _⟩ := hpres0 ⟨0, hbufpos⟩
                        obtain ⟨zA, _⟩ := hpresA z0
                        obtain ⟨zC, _⟩ := hpresC zA
                        exact ⟨bufC, zC, le_rfl, fun w => ⟨w, rfl⟩, hBCe ▸ Set.empty_subset _⟩)
                refine ⟨bufB, r₂, ?_, hpresB, hr₂cov⟩
                have hpow2 : 2 ^ (prot w₂).cost ≤ 2 ^ c :=
                  Nat.pow_le_pow_right (by omega) (hcost w₂)
                have hM₂ : M₂ = 2 ^ c := rfl
                omega)
        refine ⟨buf1, r, ?_, hpres1, hrcov⟩
        have hpow1 : 2 ^ (prot w₁).cost ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (hcost w₁)
        have hpowPos : 1 ≤ 2 ^ c := Nat.one_le_two_pow
        have hmul : 2 ^ c * 2 ^ c = 2 ^ (2 * c) := by rw [← pow_add, two_mul]
        have h1 : 2 ^ (prot w₁).cost * (M₂ + 1) ≤ 2 ^ c * (2 ^ c + 1) :=
          Nat.mul_le_mul_right _ hpow1
        have h2 : 2 ^ c * (2 ^ c + 1) ≤ 4 * 2 ^ (2 * c) := by
          rw [mul_add, mul_one, hmul]
          have : 2 ^ c ≤ 2 ^ (2 * c) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega
      -- Process all boxes in `(prot u).leafBoxes false`
      suffices hloop : ∀ (bs : List (Set ((i : Fin k) → X i))),
          (∀ B ∈ bs, IsBox B ∧ B ⊆ D.label u) →
          ∃ buf' : BoxBuf X 𝒪 S,
            buf'.size ≤ buf.size + bs.length * (4 * 2 ^ (2 * c)) ∧
            (∀ w : Fin buf.size, ∃ w' : Fin buf'.size, buf'.label w' = buf.label w) ∧
            (∀ B ∈ bs, ∃ w : Fin buf'.size, B ⊆ buf'.label w) by
        obtain ⟨buf', hsz', hpres', hcov'⟩ := hloop ((prot u).leafBoxes false) fun B hB =>
          ⟨NIHProtocol.isBox_of_mem_leafBoxes _ false hB, fun x hx => by
            rw [hlabel u]
            exact (NIHProtocol.mem_leafBoxes_iff _ false x).1 ⟨B, hB, hx⟩⟩
        refine ⟨buf', ?_, ?_, fun v hv B hB => ?_⟩
        · have hblen : ((prot u).leafBoxes false).length ≤ 2 ^ c :=
            (NIHProtocol.length_leafBoxes_le _ false).trans
              (Nat.pow_le_pow_right (by omega) (hcost u))
          have hmul : 2 ^ c * (4 * 2 ^ (2 * c)) = 4 * 2 ^ (3 * c) := by
            have : 2 ^ c * 2 ^ (2 * c) = 2 ^ (3 * c) := by
              rw [← pow_add]; congr 1; omega
            linarith
          have h1 : ((prot u).leafBoxes false).length * (4 * 2 ^ (2 * c)) ≤ 4 * 2 ^ (3 * c) :=
            (Nat.mul_le_mul_right _ hblen).trans hmul.le
          have hstep : StepCost = 4 * 2 ^ (3 * c) := rfl
          nlinarith
        · obtain ⟨w', _⟩ := hpres' ⟨0, hbufpos⟩
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) w'.isLt
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hlt | heq
          · obtain ⟨w, hw⟩ := hcover v hlt B hB
            obtain ⟨w', hw'⟩ := hpres' w
            exact ⟨w', hw.trans (hw' ▸ Set.Subset.rfl)⟩
          · have hvu : v = u := Fin.ext heq
            subst hvu
            exact hcov' B hB
      intro bs
      induction bs with
      | nil =>
        intro _
        exact ⟨buf, by simp, fun w => ⟨w, rfl⟩, fun _ h => (List.not_mem_nil h).elim⟩
      | cons B bs ihb =>
        intro hbs
        obtain ⟨buf1, hsz1, hpres1, hcov1⟩ := ihb fun B' hB' => hbs B' (List.mem_cons_of_mem _ hB')
        obtain ⟨hBbox, hBsub⟩ := hbs B List.mem_cons_self
        obtain ⟨buf2, r, hsz2, hpres2, hrcov⟩ := hstepOne buf1 B hBbox hBsub hpres1
        refine ⟨buf2, ?_, ?_, ?_⟩
        · have hmul : (bs.length + 1) * (4 * 2 ^ (2 * c)) =
              bs.length * (4 * 2 ^ (2 * c)) + 4 * 2 ^ (2 * c) := Nat.succ_mul _ _
          simp only [List.length_cons]
          omega
        · intro w
          obtain ⟨w1, hw1⟩ := hpres1 w
          obtain ⟨w2, hw2⟩ := hpres2 w1
          exact ⟨w2, hw2.trans hw1⟩
        · intro B' hB'
          rcases List.mem_cons.1 hB' with rfl | hB'
          · exact ⟨r, hrcov⟩
          · obtain ⟨w1, hw1⟩ := hcov1 B' hB'
            obtain ⟨w2, hw2⟩ := hpres2 w1
            exact ⟨w2, hw1.trans (hw2 ▸ Set.Subset.rfl)⟩

end NIH

/-! ### Lemma 20 and Theorem 19: OBDD refutations to box-dags -/

section OBDDToBoxDag

variable {V : Type*} {k : ℕ}

/-- A partition `part : V → Fin k` agrees with a variable ordering `rank : V → ℕ` if variables
in earlier blocks always precede variables in later blocks. -/
@[expose] def PartitionAgreesWithOrder (rank : V → ℕ) (part : V → Fin k) : Prop :=
  ∀ u v : V, part u < part v → rank u < rank v

/-- Assemble a full assignment `V → Bool` from the `k` party inputs
`x : ∀ i : Fin k, {v : V // part v = i} → Bool`. -/
@[expose] def assembleInput (part : V → Fin k)
    (x : (i : Fin k) → ({v : V // part v = i} → Bool)) : V → Bool :=
  fun v => x (part v) ⟨v, rfl⟩

@[simp] theorem assembleInput_apply (part : V → Fin k)
    (x : (i : Fin k) → ({v : V // part v = i} → Bool)) (v : V) :
    assembleInput part x v = x (part v) ⟨v, rfl⟩ := rfl

/-- Local walk of party `p` inside `D.nodes`: follows branch edges whose variable belongs to
block `p` until reaching either a sink or a node querying a variable outside block `p`. -/
private def partyWalk (part : V → Fin k) (p : Fin k)
    (xp : {v : V // part v = p} → Bool) :
    {n : ℕ} → BranchingProgram.Nodes V Bool n → Fin n → Fin n
  | _, .empty, u => u.elim0
  | _, P@(.node _ _), u =>
    match nodesStep P u with
    | .sink _ => u
    | .branch v next =>
      if hv : part v = p then
        let u' := (next (xp ⟨v, hv⟩)).castLE (Nat.le_of_lt u.isLt)
        partyWalk part p xp P u'
      else
        u
termination_by _ _ u => u.val
decreasing_by
  exact (next (xp ⟨v, hv⟩)).isLt

private theorem eval_partyWalk (part : V → Fin k) (p : Fin k)
    (x : (i : Fin k) → ({v : V // part v = i} → Bool))
    {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (u : Fin n) :
    P.eval (assembleInput part x) (partyWalk part p (x p) P u) =
      P.eval (assembleInput part x) u := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    cases P with
    | empty => exact u.elim0
    | node P' step =>
      rw [partyWalk]
      cases hs : nodesStep (P'.node step) u with
      | sink b => rfl
      | branch v next =>
        dsimp only
        split_ifs with hv
        · have hlt : ((next (x p ⟨v, hv⟩)).castLE (Nat.le_of_lt u.isLt)).val < m := by
            rw [← hu]; exact (next _).isLt
          rw [ih _ hlt _ rfl]
          have hxv : assembleInput part x v = x p ⟨v, hv⟩ := by
            unfold assembleInput; subst hv; rfl
          rw [eval_eq_of_nodesStep_branch (P'.node step) (assembleInput part x) u hs, hxv]
        · rfl

private theorem partyWalk_post {rank : V → ℕ} {part : V → Fin k}
    (hagree : PartitionAgreesWithOrder rank part)
    (p : Fin k) (xp : {v : V // part v = p} → Bool)
    {n : ℕ} {P : BranchingProgram.Nodes V Bool n} (hord : NodesOrdered rank P)
    (u : Fin n)
    (hge : ∀ v next, nodesStep P u = .branch v next → p.val ≤ (part v).val) :
    ∀ v next, nodesStep P (partyWalk part p xp P u) = .branch v next →
      p.val + 1 ≤ (part v).val := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    cases P with
    | empty => exact u.elim0
    | node P' step =>
      generalize hw : partyWalk part p xp (P'.node step) u = w
      have hwalk : w = match nodesStep (P'.node step) u with
          | .sink _ => u
          | .branch v next =>
            if hv : part v = p then
              partyWalk part p xp (P'.node step) ((next (xp ⟨v, hv⟩)).castLE (Nat.le_of_lt u.isLt))
            else u := by
        rw [← hw, partyWalk]
      cases hs : nodesStep (P'.node step) u with
      | sink b =>
        rw [hs] at hwalk; subst hwalk
        intro v next hbr
        rw [hs] at hbr; cases hbr
      | branch v₀ next₀ =>
        rw [hs] at hwalk
        by_cases hv : part v₀ = p
        · simp only [hv, ↓reduceDIte] at hwalk
          subst hwalk
          set u' := (next₀ (xp ⟨v₀, hv⟩)).castLE (Nat.le_of_lt u.isLt)
          have hlt : u'.val < m := by rw [← hu]; exact (next₀ _).isLt
          refine ih u'.val hlt u' ?_ rfl
          intro w nextw hsw
          have hrlt := nodesOrdered_step hord u hs (xp ⟨v₀, hv⟩)
          rw [nodeRank_eq, hsw] at hrlt
          have hranklt : rank v₀ < rank w := WithTop.coe_lt_coe.1 hrlt
          by_contra hnot
          have hpartlt : part w < part v₀ := by rw [hv]; exact Fin.lt_def.2 (by omega)
          have hcontra := hagree w v₀ hpartlt
          omega
        · simp only [hv, ↓reduceDIte] at hwalk
          subst hwalk
          intro v next hbr
          rw [hs] at hbr
          cases hbr
          have hle := hge v₀ next₀ hs
          have hne : (part v₀).val ≠ p.val := fun h => hv (Fin.ext h)
          omega

private def stepSinkVal {n : ℕ} : BranchingProgram.Step V Bool (Fin n) → Bool
  | .sink b => b
  | .branch _ _ => false

/-- Build the `k`-party NIH protocol computing a `rank`-OBDD `D` starting from party `i` and
current node `u`. -/
private def obddToNIHAux (part : V → Fin k) (D : BranchingProgram V Bool) :
    (rem : ℕ) → (i : ℕ) → (i + rem = k) → Fin D.size →
    NIHProtocol (fun j : Fin k => {v : V // part v = j} → Bool) Bool
  | 0, _, _, u => .output (stepSinkVal (nodesStep D.nodes u))
  | 1, i, hi, u =>
    let p : Fin k := ⟨i, by omega⟩
    .speak p
      (fun xp => stepSinkVal (nodesStep D.nodes (partyWalk part p xp D.nodes u)))
      (.output false) (.output true)
  | rem + 2, i, hi, u =>
    let p : Fin k := ⟨i, by omega⟩
    have hpos : 0 < D.size := Nat.lt_of_le_of_lt (Nat.zero_le _) D.start.isLt
    NIHProtocol.sendFin p hpos (fun xp => partyWalk part p xp D.nodes u)
      (fun u' => obddToNIHAux part D (rem + 1) (i + 1) (by omega) u')

private theorem cost_obddToNIHAux_le (part : V → Fin k) (D : BranchingProgram V Bool)
    (h2 : 2 ≤ D.size) :
    ∀ (rem i : ℕ) (hi : i + rem = k) (u : Fin D.size),
      (obddToNIHAux part D rem i hi u).cost ≤ rem * Nat.clog 2 D.size
  | 0, _, _, _ => by simp [obddToNIHAux, NIHProtocol.cost]
  | 1, i, hi, u => by
    simp only [obddToNIHAux, NIHProtocol.cost, max_self, one_mul]
    have hclog : 1 ≤ Nat.clog 2 D.size := by
      have hne : Nat.clog 2 D.size ≠ 0 := by
        intro h0
        have hle := Nat.le_pow_clog (by omega : 1 < 2) D.size
        rw [h0, pow_zero] at hle
        omega
      omega
    omega
  | rem + 2, i, hi, u => by
    unfold obddToNIHAux
    refine (NIHProtocol.cost_sendFin_le _ _ _ _ ((rem + 1) * Nat.clog 2 D.size)
      (fun u' => cost_obddToNIHAux_le part D h2 (rem + 1) (i + 1) (by omega) u')).trans ?_
    ring_nf
    omega

private theorem eval_obddToNIHAux {rank : V → ℕ} {part : V → Fin k}
    (hagree : PartitionAgreesWithOrder rank part)
    {D : BranchingProgram V Bool} (hord : IsOBDD rank D)
    (x : (j : Fin k) → {v : V // part v = j} → Bool) :
    ∀ (rem i : ℕ) (hi : i + rem = k) (u : Fin D.size),
      (∀ v next, nodesStep D.nodes u = .branch v next → i ≤ (part v).val) →
      (obddToNIHAux part D rem i hi u).eval x = D.nodes.eval (assembleInput part x) u
  | 0, i, hi, u, hge => by
    unfold obddToNIHAux
    simp only [NIHProtocol.eval]
    cases hs : nodesStep D.nodes u with
    | sink b =>
      rw [stepSinkVal]
      exact (eval_eq_of_nodesStep_sink D.nodes (assembleInput part x) u hs).symm
    | branch v next =>
      have := hge v next hs
      have := (part v).isLt
      omega
  | 1, i, hi, u, hge => by
    unfold obddToNIHAux
    simp only [NIHProtocol.eval]
    let p : Fin k := ⟨i, by omega⟩
    let u' := partyWalk part p (x p) D.nodes u
    have hpost := partyWalk_post hagree p (x p) hord u hge
    have hcases : ∃ b, nodesStep D.nodes u' = .sink b := by
      cases hs : nodesStep D.nodes u' with
      | sink b => exact ⟨b, rfl⟩
      | branch v next =>
        have hpv : p.val = i := rfl
        have := hpost v next hs
        have := (part v).isLt
        omega
    obtain ⟨b, hb⟩ := hcases
    have hev : D.nodes.eval (assembleInput part x) u = b := by
      rw [← eval_partyWalk part p x D.nodes u]
      exact eval_eq_of_nodesStep_sink D.nodes (assembleInput part x) u' hb
    rw [hev]
    change (if stepSinkVal (nodesStep D.nodes u') = true then true else false) = b
    rw [hb, stepSinkVal]
    cases b <;> rfl
  | rem + 2, i, hi, u, hge => by
    unfold obddToNIHAux
    rw [NIHProtocol.eval_sendFin]
    let p : Fin k := ⟨i, by omega⟩
    have hpost := partyWalk_post hagree p (x p) hord u hge
    rw [eval_obddToNIHAux hagree hord x (rem + 1) (i + 1) (by omega) _ hpost]
    exact eval_partyWalk part p x D.nodes u

/-- **Lemma 20**: Let `D` be a `rank`-OBDD over variables `V` and `part : V → Fin k` be a
`k`-partition agreeing with `rank`. Then `D` can be computed by a `k`-party NIH communication
protocol of cost at most `k * ⌈log₂ |D|⌉`. -/
theorem lemma20_obdd_to_nihProtocol {rank : V → ℕ} {part : V → Fin k}
    (hagree : PartitionAgreesWithOrder rank part)
    {D : BranchingProgram V Bool} (hord : IsOBDD rank D) :
    ∃ P : NIHProtocol (fun j : Fin k => {v : V // part v = j} → Bool) Bool,
      P.cost ≤ k * Nat.clog 2 D.size ∧
      ∀ x, P.eval x = D.eval (assembleInput part x) := by
  by_cases h1 : D.size ≤ 1
  · refine ⟨.output (D.eval (fun _ => false)), by simp [NIHProtocol.cost], fun x => ?_⟩
    simp only [NIHProtocol.eval]
    exact BranchingProgram.eval_eq_of_size_le_one D h1 _ _
  · refine ⟨obddToNIHAux part D k 0 (Nat.zero_add k) D.start,
      cost_obddToNIHAux_le part D (by omega) k 0 (Nat.zero_add k) D.start, fun x => ?_⟩
    exact eval_obddToNIHAux hagree hord x k 0 (Nat.zero_add k) D.start (fun _ _ _ => Nat.zero_le _)

/-- **Theorem 19**: Let `φ` be an unsatisfiable CNF over `V`, `rank` an ordering of `V`, and
`part : V → Fin k` a `k`-partition agreeing with `rank`. If `φ` has a `rank`-OBDD(`∧`, weakening)
refutation of size `S`, then `Search_φ` (viewed over the `k`-party input partition) has a
`k`-dimensional box dag of size at most `12 * S * 2 ^ (3 * k * ⌈log₂ S⌉)` (which is `S ^ O(k)`). -/
theorem theorem19_obddRefutation_to_boxDag {rank : V → ℕ} {part : V → Fin k}
    (hagree : PartitionAgreesWithOrder rank part) {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (href : IsOBDDRefutation rank φ ds) :
    ∃ B : BoxDag (fun j : Fin k => {v : V // part v = j} → Bool) (Clause V)
        (fun x c => searchRel φ (assembleInput part x) c),
      B.size ≤ 12 * obddProofSize ds * 2 ^ (3 * k * Nat.clog 2 (obddProofSize ds)) := by
  set S := obddProofSize ds
  obtain ⟨G, -, hGsz⟩ := remark5_obddRefutation_to_fDag href
  -- Pull `G` back along `assembleInput part` to obtain an `ℱ`-dag over NIH protocols
  let G' : FDag ((j : Fin k) → {v : V // part v = j} → Bool) (Clause V)
      (nihZeroSetFamily (fun j : Fin k => {v : V // part v = j} → Bool) (k * Nat.clog 2 S))
      (fun x c => searchRel φ (assembleInput part x) c) :=
    { size := G.size
      root := G.root
      label := fun u => {x | assembleInput part x ∈ G.label u}
      label_mem := fun u => by
        obtain ⟨D, hDord, hDsz, hDlab⟩ := G.label_mem u
        obtain ⟨P, hPcost, hPeval⟩ := lemma20_obdd_to_nihProtocol hagree hDord
        refine ⟨P, hPcost.trans (Nat.mul_le_mul_left k (Nat.clog_mono_right 2 hDsz)), ?_⟩
        ext x
        simp only [Set.mem_ofPred_eq, hDlab, hPeval x]
      root_eq := by ext x; simp [G.root_eq]
      step := G.step
      leaf_ok := fun u o ho x hx => G.leaf_ok u o ho (assembleInput part x) hx
      inner_ok := fun u v w hvw x hx => G.inner_ok u v w hvw hx }
  obtain ⟨B, hBsz⟩ := lemma18_fDag_to_boxDag G'
  refine ⟨B, hBsz.trans ?_⟩
  have h1 : 12 * G'.size ≤ 12 * S := Nat.mul_le_mul_left 12 hGsz
  have h2 : 3 * (k * Nat.clog 2 S) = 3 * k * Nat.clog 2 S := by ring
  rw [h2] at hBsz ⊢
  exact Nat.mul_le_mul_right _ h1

/-- Clean `S ^ O(k)` corollary of Theorem 19: for `S ≥ 2`, the box dag has size at most
`S ^ (6 * k + 5)`. -/
theorem theorem19_obddRefutation_to_boxDag_pow {rank : V → ℕ} {part : V → Fin k}
    (hagree : PartitionAgreesWithOrder rank part) {φ : CNF V}
    {ds : List (BranchingProgram V Bool)} (href : IsOBDDRefutation rank φ ds)
    (hS : 2 ≤ obddProofSize ds) :
    ∃ B : BoxDag (fun j : Fin k => {v : V // part v = j} → Bool) (Clause V)
        (fun x c => searchRel φ (assembleInput part x) c),
      B.size ≤ obddProofSize ds ^ (6 * k + 5) := by
  set S := obddProofSize ds
  obtain ⟨B, hBsz⟩ := theorem19_obddRefutation_to_boxDag hagree href
  refine ⟨B, hBsz.trans ?_⟩
  -- Bound `2 ^ Nat.clog 2 S ≤ 2 * S ≤ S ^ 2` (since `S ≥ 2`)
  have hclog_pow : 2 ^ Nat.clog 2 S ≤ S ^ 2 := by
    have hlt : Nat.clog 2 S ≤ Nat.log 2 S + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).2 (le_of_lt (Nat.lt_pow_succ_log_self (by omega) S))
    calc 2 ^ Nat.clog 2 S
        ≤ 2 ^ (Nat.log 2 S + 1) := Nat.pow_le_pow_right (by omega) hlt
      _ = 2 * 2 ^ Nat.log 2 S := by rw [pow_succ, mul_comm]
      _ ≤ 2 * S := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      _ ≤ S * S := Nat.mul_le_mul_right S hS
      _ = S ^ 2 := (sq S).symm
  have hpow : 2 ^ (3 * k * Nat.clog 2 S) ≤ S ^ (6 * k) := by
    calc 2 ^ (3 * k * Nat.clog 2 S)
        = (2 ^ Nat.clog 2 S) ^ (3 * k) := by rw [mul_comm, pow_mul]
      _ ≤ (S ^ 2) ^ (3 * k) := Nat.pow_le_pow_left hclog_pow _
      _ = S ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
  have h12 : 12 * S ≤ S ^ 5 := by
    have h1 : 12 ≤ 2 ^ 4 := by norm_num
    have h2 : 2 ^ 4 ≤ S ^ 4 := Nat.pow_le_pow_left hS 4
    calc 12 * S ≤ S ^ 4 * S := Nat.mul_le_mul_right S (h1.trans h2)
      _ = S ^ 5 := by rw [← pow_succ]
  calc 12 * S * 2 ^ (3 * k * Nat.clog 2 S)
      ≤ S ^ 5 * S ^ (6 * k) := Nat.mul_le_mul h12 hpow
    _ = S ^ (6 * k + 5) := by rw [← pow_add, Nat.add_comm]

end OBDDToBoxDag

end Papers.lipics_mfcs_2022_59

end
