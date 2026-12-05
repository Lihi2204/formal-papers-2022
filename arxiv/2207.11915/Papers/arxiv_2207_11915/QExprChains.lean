module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina N. Aleeva, Rifkhat Zh. Aleev,
   "Parallelism Resource of Numerical Algorithms. Version 1", arXiv:2207.11915 (v1),
   https://arxiv.org/abs/2207.11915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11915.QExpressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain Typing Closure, Sequential Evaluation, and Round-Level Doubling Counts

This module extends `Papers.«arxiv-2207.11915».QExpressions` with syntactic typing closure for
doubling and sequential chains, real-valued evaluation of `seqChain .add`, exact round-$q$
operation counts and distinctness of level-$r$ operation subexpressions for `doublingChain`, and
leftmost/rightmost variable preservation along chains.

## Main declarations

* `Papers.«arxiv-2207.11915».doublingChain_of_closed`,
  `Papers.«arxiv-2207.11915».seqChain_of_closed`,
  `Papers.«arxiv-2207.11915».isRealExpr_doublingChain_add`,
  `Papers.«arxiv-2207.11915».isRealExpr_seqChain_add`,
  `Papers.«arxiv-2207.11915».isBoolExpr_doublingChain_and`: typing closure of chains.
* `Papers.«arxiv-2207.11915».evalReal_seqChain_add`: semantic evaluation of `seqChain .add`.
* `Papers.«arxiv-2207.11915».opsAtLevel_doublingChain_of_uniform_add`,
  `Papers.«arxiv-2207.11915».opsAtLevel_doublingChain_of_uniform_pow_two`,
  `Papers.«arxiv-2207.11915».nodup_opSubexprsAtLevel_doublingChain_of_uniform_add`:
  exact round-level operation counts and distinctness for balanced doubling chains.
* `Papers.«arxiv-2207.11915».leftmostVar`, `Papers.«arxiv-2207.11915».rightmostVar`,
  `Papers.«arxiv-2207.11915».leftmostVar_doublingChain`,
  `Papers.«arxiv-2207.11915».rightmostVar_seqChain`: leftmost/rightmost variables in chains.

## Source correspondence

* Section 2, Subsection 2.1 (`\label{s:Qdet}`, lines 165–224 and 425–446 of
  `AleevaAleevV1.tex`), supporting Sections 3.3, 3.4, and 4.3.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

private theorem doublingStep_pair_length_le {B : Type*} (g : BinaryOp) (x y : QExpr B)
    (rest : List (QExpr B)) {fuel : ℕ} (hfuel : (x :: y :: rest).length ≤ fuel + 1) :
    (doublingStep g (x :: y :: rest)).length ≤ fuel := by
  have hlen := doublingStep_length g (x :: y :: rest)
  simp only [List.length_cons] at hfuel hlen; omega

theorem mem_doublingStep_of_closed {B : Type*} (g : BinaryOp) (P : QExpr B → Prop)
    (hbin : ∀ {x y : QExpr B}, P x → P y → P (.binary g x y)) :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, P z) → ∀ w ∈ doublingStep g xs, P w
  | [], _, _, hw => by simp at hw
  | [_], hxs, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      exact hw ▸ hxs _ List.mem_cons_self
  | x :: y :: rest, hxs, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hbin (hxs x List.mem_cons_self)
          (hxs y (List.mem_cons_of_mem x List.mem_cons_self))
      · exact mem_doublingStep_of_closed g P hbin
          (fun z hz ↦ hxs z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) w hw'

private theorem doublingChainAux_of_closed {B : Type*} (g : BinaryOp) (default : QExpr B)
    (P : QExpr B → Prop) (hdef : P default)
    (hbin : ∀ {x y : QExpr B}, P x → P y → P (.binary g x y)) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, (∀ z ∈ xs, P z) →
      P (doublingChainAux g default fuel xs)
  | 0, [], _ => hdef
  | _ + 1, [], _ => hdef
  | 0, x :: tail, hxs => by cases tail <;> exact hxs x List.mem_cons_self
  | _ + 1, [x], hxs => hxs x List.mem_cons_self
  | fuel + 1, x :: y :: rest, hxs =>
      doublingChainAux_of_closed g default P hdef hbin fuel
        (mem_doublingStep_of_closed g P hbin hxs)

theorem doublingChain_of_closed {B : Type*} (g : BinaryOp) (default : QExpr B)
    (P : QExpr B → Prop) (hdef : P default)
    (hbin : ∀ {x y : QExpr B}, P x → P y → P (.binary g x y))
    {xs : List (QExpr B)} (hxs : ∀ z ∈ xs, P z) : P (doublingChain g default xs) :=
  doublingChainAux_of_closed g default P hdef hbin xs.length hxs

theorem seqChain_of_closed {B : Type*} (g : BinaryOp) (default : QExpr B)
    (P : QExpr B → Prop) (hdef : P default)
    (hbin : ∀ {x y : QExpr B}, P x → P y → P (.binary g x y)) :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, P z) → P (seqChain g default xs)
  | [], _ => hdef
  | x :: xs, hxs => by
      have hfold : ∀ (ys : List (QExpr B)) (acc : QExpr B), P acc → (∀ z ∈ ys, P z) →
          P (ys.foldl (fun a y ↦ .binary g a y) acc) := by
        intro ys
        induction ys with
        | nil => intro acc ha _; exact ha
        | cons y ys ih =>
            intro acc ha hys
            exact ih (.binary g acc y) (hbin ha (hys y List.mem_cons_self))
              (fun z hz ↦ hys z (List.mem_cons_of_mem y hz))
      exact hfold xs x (hxs x List.mem_cons_self)
        (fun z hz ↦ hxs z (List.mem_cons_of_mem x hz))

theorem isRealExpr_doublingChain_add {B : Type*} {default : QExpr B}
    (hdef : default.IsRealExpr) {xs : List (QExpr B)} (hxs : ∀ z ∈ xs, z.IsRealExpr) :
    (doublingChain .add default xs).IsRealExpr :=
  doublingChain_of_closed .add default QExpr.IsRealExpr hdef
    (fun hx hy ↦ .add hx hy) hxs

theorem isRealExpr_seqChain_add {B : Type*} {default : QExpr B}
    (hdef : default.IsRealExpr) {xs : List (QExpr B)} (hxs : ∀ z ∈ xs, z.IsRealExpr) :
    (seqChain .add default xs).IsRealExpr :=
  seqChain_of_closed .add default QExpr.IsRealExpr hdef
    (fun hx hy ↦ .add hx hy) hxs

theorem isBoolExpr_doublingStep_and {B : Type*} {xs : List (QExpr B)}
    (hxs : ∀ z ∈ xs, z.IsBoolExpr) : ∀ w ∈ doublingStep .and xs, w.IsBoolExpr :=
  mem_doublingStep_of_closed .and QExpr.IsBoolExpr (fun hx hy ↦ .and hx hy) hxs

theorem isBoolExpr_doublingChain_and {B : Type*} {default : QExpr B}
    (hdef : default.IsBoolExpr) {xs : List (QExpr B)} (hxs : ∀ z ∈ xs, z.IsBoolExpr) :
    (doublingChain .and default xs).IsBoolExpr :=
  doublingChain_of_closed .and default QExpr.IsBoolExpr hdef
    (fun hx hy ↦ .and hx hy) hxs

private theorem seqChain_foldl_evalReal_add {B : Type*} (σ : Interp B) :
    ∀ (ys : List (QExpr B)) (vs : List ℝ) (acc : QExpr B) (a : ℝ),
      evalReal σ acc = some a →
      List.Forall₂ (fun e v ↦ evalReal σ e = some v) ys vs →
      evalReal σ (ys.foldl (fun x y ↦ .binary .add x y) acc) = some (a + vs.sum)
  | [], [], acc, a, hacc, .nil => by simp [hacc]
  | y :: ys, v :: vs, acc, a, hacc, .cons hy hrel => by
      simp only [List.foldl_cons, List.sum_cons]
      have hstep : evalReal σ (.binary .add acc y) = some (a + v) := by
        rw [evalReal_binary_add, hacc, hy]
      rw [seqChain_foldl_evalReal_add σ ys vs (.binary .add acc y) (a + v) hstep hrel, add_assoc]

/-- Semantic evaluation of `seqChain .add (.const 0)` on a mapped list of real-valued
expressions equals `some` of the sum of their values. -/
theorem evalReal_seqChain_add {α B : Type*} (σ : Interp B) (as : List α)
    (f : α → QExpr B) (v : α → ℝ) (h : ∀ a ∈ as, evalReal σ (f a) = some (v a)) :
    evalReal σ (seqChain .add (.const 0) (as.map f)) = some ((as.map v).sum) := by
  cases as with
  | nil => simp
  | cons a rest =>
      have ha : evalReal σ (f a) = some (v a) := h a List.mem_cons_self
      have hrel : List.Forall₂ (fun e val ↦ evalReal σ e = some val)
          (rest.map f) (rest.map v) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
      exact seqChain_foldl_evalReal_add σ (rest.map f) (rest.map v) (f a) (v a) ha hrel

private def IsUniformDropLast {B : Type*} (c : ℕ) (xs : List (QExpr B)) : Prop :=
  (∀ i : ℕ, (hi : i + 1 < xs.length) → nestingLevel xs[i] = c) ∧
    (∀ z ∈ xs, nestingLevel z ≤ c)

private theorem isUniformDropLast_of_uniform {B : Type*} {c : ℕ} {xs : List (QExpr B)}
    (hb : ∀ z ∈ xs, nestingLevel z = c) : IsUniformDropLast c xs :=
  ⟨fun _ _ ↦ hb _ (List.getElem_mem _), fun z hz ↦ le_of_eq (hb z hz)⟩

private theorem isUniformDropLast_doublingStep {B : Type*} (g : BinaryOp) {c : ℕ} :
    ∀ {xs : List (QExpr B)}, IsUniformDropLast c xs → IsUniformDropLast (c + 1) (doublingStep g xs)
  | [], _ => ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | [x], h =>
      ⟨fun _ hi ↦ by simp at hi,
       fun z hz ↦ by
         simp only [doublingStep_singleton, List.mem_singleton] at hz
         exact le_trans (hz ▸ h.2 x List.mem_cons_self) (Nat.le_succ c)⟩
  | x :: y :: rest, h => by
      have hx : nestingLevel x = c := h.1 0 (by simp)
      have hy : nestingLevel y ≤ c := h.2 y (List.mem_cons_of_mem x List.mem_cons_self)
      have hbin : nestingLevel (.binary g x y) = c + 1 := by
        simp only [nestingLevel_binary]; omega
      have hrest : IsUniformDropLast c rest :=
        ⟨fun i hi ↦ h.1 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega),
         fun z hz ↦ h.2 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))⟩
      have ih := isUniformDropLast_doublingStep g hrest
      refine ⟨fun i hi ↦ ?_, fun z hz ↦ ?_⟩
      · cases i with
        | zero => exact hbin
        | succ i =>
            exact ih.1 i (by simp only [doublingStep_pair_cons, List.length_cons] at hi; omega)
      · simp only [doublingStep_pair_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_of_eq hbin
        · exact ih.2 z hz'

private theorem doublingStep_opsAtLevel_sum_of_dropLast_le {B : Type*} (g : BinaryOp) {c r : ℕ}
    (hrc : r ≤ c) :
    ∀ {xs : List (QExpr B)}, IsUniformDropLast c xs →
      ((doublingStep g xs).map (opsAtLevel r)).sum = (xs.map (opsAtLevel r)).sum
  | [], _ | [_], _ => rfl
  | x :: y :: rest, h => by
      have hx : nestingLevel x = c := h.1 0 (by simp)
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have hrest : IsUniformDropLast c rest :=
        ⟨fun i hi ↦ h.1 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega),
         fun z hz ↦ h.2 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))⟩
      have ih := doublingStep_opsAtLevel_sum_of_dropLast_le g hrc hrest
      simp only [doublingStep_pair_cons, List.map_cons, List.sum_cons, opsAtLevel_binary, hne,
        ↓reduceIte, add_zero, ih, add_assoc]

private theorem doublingChainAux_opsAtLevel_of_dropLast_le {B : Type*} (g : BinaryOp)
    (default : QExpr B) :
    ∀ (fuel : ℕ) {c r : ℕ} {xs : List (QExpr B)},
      xs ≠ [] → xs.length ≤ fuel → IsUniformDropLast c xs → r ≤ c →
      opsAtLevel r (doublingChainAux g default fuel xs) = (xs.map (opsAtLevel r)).sum
  | 0, _, _, xs, hne, hfuel, _, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, _, _, [_], _, _, _, _ => by simp [doublingChainAux_singleton]
  | fuel + 1, c, r, x :: y :: rest, _, hfuel, hxs, hrc => by
      have ih := doublingChainAux_opsAtLevel_of_dropLast_le g default fuel (c := c + 1) (r := r)
        (by simp) (doublingStep_pair_length_le g x y rest hfuel)
        (isUniformDropLast_doublingStep g hxs) (Nat.le_succ_of_le hrc)
      change opsAtLevel r (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [ih, doublingStep_opsAtLevel_sum_of_dropLast_le g hrc hxs]

private theorem doublingStep_opsAtLevel_succ_sum {B : Type*} (g : BinaryOp) {c : ℕ} :
    ∀ {xs : List (QExpr B)}, IsUniformDropLast c xs →
      ((doublingStep g xs).map (opsAtLevel (c + 1))).sum = xs.length / 2
  | [], _ => by simp
  | [x], h => by
      have hx : nestingLevel x < c + 1 := Nat.lt_succ_of_le (h.2 x List.mem_cons_self)
      simp [opsAtLevel_eq_zero_of_gt hx]
  | x :: y :: rest, h => by
      have hx_le : nestingLevel x ≤ c := h.2 x List.mem_cons_self
      have hx_eq : nestingLevel x = c := h.1 0 (by simp)
      have hy_le : nestingLevel y ≤ c := h.2 y (List.mem_cons_of_mem x List.mem_cons_self)
      have hox : opsAtLevel (c + 1) x = 0 := opsAtLevel_eq_zero_of_gt (by omega)
      have hoy : opsAtLevel (c + 1) y = 0 := opsAtLevel_eq_zero_of_gt (by omega)
      have hmax : c + 1 = max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have hrest : IsUniformDropLast c rest :=
        ⟨fun i hi ↦ h.1 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega),
         fun z hz ↦ h.2 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))⟩
      have ih := doublingStep_opsAtLevel_succ_sum g hrest
      have hite : (if c + 1 = max (nestingLevel x) (nestingLevel y) + 1 then 1 else 0) = 1 := by
        simp [hmax]
      simp only [doublingStep_pair_cons, List.map_cons, List.sum_cons, opsAtLevel_binary,
        List.length_cons]
      rw [hox, hoy, hite, ih]
      omega

private theorem div_two_add_sub_div_pow (m q : ℕ) :
    ((m + 1) / 2 + 2 ^ q - 1) / 2 ^ (q + 1) = (m + 2 ^ (q + 1) - 1) / 2 ^ (q + 2) := by
  have hpowPos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have h1 : (m + 1) / 2 + (2 ^ q - 1) = (m + 1 + 2 * (2 ^ q - 1)) / 2 := by
    rw [mul_comm, ← Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  have h2 : m + 1 + 2 * (2 ^ q - 1) = m + 2 ^ (q + 1) - 1 := by
    rw [pow_succ]; omega
  rw [show (m + 1) / 2 + 2 ^ q - 1 = (m + 1) / 2 + (2 ^ q - 1) by omega, h1, h2,
    Nat.div_div_eq_div_mul, show 2 * 2 ^ (q + 1) = 2 ^ (q + 2) by ring]

private theorem doublingChainAux_opsAtLevel_add {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ {fuel c : ℕ} {xs : List (QExpr B)},
      xs ≠ [] → xs.length ≤ fuel → IsUniformDropLast c xs →
      opsAtLevel (c + q) (doublingChainAux g default fuel xs) =
        (xs.length + 2 ^ (q - 1) - 1) / 2 ^ q
  | 0, hq, _, _, _, _, _, _ => absurd hq (by decide)
  | 1, _, 0, _, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | 1, _, _ + 1, c, [x], _, _, hxs => by
      have hx : nestingLevel x < c + 1 := Nat.lt_succ_of_le (hxs.2 x List.mem_cons_self)
      simp [doublingChainAux_singleton, opsAtLevel_eq_zero_of_gt hx]
  | 1, _, fuel + 1, c, x :: y :: rest, _, hfuel, hxs => by
      change opsAtLevel (c + 1)
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [doublingChainAux_opsAtLevel_of_dropLast_le g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel)
        (isUniformDropLast_doublingStep g hxs) le_rfl,
        doublingStep_opsAtLevel_succ_sum g hxs]
      simp
  | q + 2, _, 0, _, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | q + 2, _, _ + 1, c, [x], _, _, hxs => by
      have hx : nestingLevel x < c + (q + 2) :=
        lt_of_le_of_lt (hxs.2 x List.mem_cons_self) (by omega)
      have hdiv : ([x].length + 2 ^ (q + 2 - 1) - 1) / 2 ^ (q + 2) = 0 := by
        refine Nat.div_eq_of_lt ?_
        have h1 : 1 ≤ 2 ^ (q + 2 - 1) := Nat.one_le_pow _ 2 (by decide)
        have hlt : 2 ^ (q + 2 - 1) < 2 ^ (q + 2) :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        simp only [List.length_cons, List.length_nil, zero_add]; omega
      rw [doublingChainAux_singleton, opsAtLevel_eq_zero_of_gt hx, hdiv]
  | q + 2, _, fuel + 1, c, x :: y :: rest, _, hfuel, hxs => by
      have ih := doublingChainAux_opsAtLevel_add g default (q := q + 1) (by omega)
        (fuel := fuel) (c := c + 1) (xs := doublingStep g (x :: y :: rest))
        (by simp) (doublingStep_pair_length_le g x y rest hfuel)
        (isUniformDropLast_doublingStep g hxs)
      change opsAtLevel (c + (q + 2))
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [show c + (q + 2) = c + 1 + (q + 1) by omega, ih,
        doublingStep_length, show q + 1 - 1 = q by omega, div_two_add_sub_div_pow]
      rfl

/-- Exact round-$q$ ($q \ge 1$) operation count $\lfloor (|xs| + 2^{q-1} - 1) / 2^q \rfloor$ of
`doublingChain` on a nonempty list of operands of uniform nesting level `b`. -/
theorem opsAtLevel_doublingChain_of_uniform_add {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b q : ℕ} (hq : 1 ≤ q)
    (hb : ∀ z ∈ xs, nestingLevel z = b) :
    opsAtLevel (b + q) (doublingChain g default xs) =
      (xs.length + 2 ^ (q - 1) - 1) / 2 ^ q :=
  doublingChainAux_opsAtLevel_add g default hq hne le_rfl (isUniformDropLast_of_uniform hb)

/-- Exact round-$q$ ($q \ge 1$) operation count of `doublingChain` when `xs.length = 2 ^ s`:
equals `2 ^ (s - q)` for `q ≤ s` and `0` for `s < q`. -/
theorem opsAtLevel_doublingChain_of_uniform_pow_two {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b s q : ℕ} (hlen : xs.length = 2 ^ s) (hq : 1 ≤ q)
    (hb : ∀ z ∈ xs, nestingLevel z = b) :
    opsAtLevel (b + q) (doublingChain g default xs) = if q ≤ s then 2 ^ (s - q) else 0 := by
  rw [opsAtLevel_doublingChain_of_uniform_add g default hne hq hb, hlen]
  have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
  split_ifs with hqs
  · have hq1 : q - 1 ≤ s := by omega
    have hpow : 2 ^ s = 2 ^ q * 2 ^ (s - q) := by rw [← pow_add, Nat.add_sub_of_le hqs]
    have hlt : 2 ^ (q - 1) - 1 < 2 ^ q := by
      rw [show 2 ^ q = 2 * 2 ^ (q - 1) by rw [← pow_succ']; congr 1; omega]; omega
    rw [hpow, show 2 ^ q * 2 ^ (s - q) + 2 ^ (q - 1) - 1 =
        (2 ^ (q - 1) - 1) + 2 ^ (s - q) * 2 ^ q by ring_nf; omega,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ q),
      Nat.div_eq_of_lt hlt, zero_add]
  · rw [Nat.div_eq_of_lt]
    have hpow1 : 2 ^ s ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-- Descends through left children of top-level `.binary g` nodes. -/
def leftmostOfBinary {B : Type*} (g : BinaryOp) : QExpr B → QExpr B
  | .binary g' l r => if g' = g then leftmostOfBinary g l else .binary g' l r
  | e => e

private theorem mem_map_leftmostOfBinary_doublingStep {B : Type*} (g : BinaryOp) :
    ∀ {xs : List (QExpr B)} {w : QExpr B}, w ∈ doublingStep g xs →
      leftmostOfBinary g w ∈ xs.map (leftmostOfBinary g)
  | [], _, hw => by simp at hw
  | [x], w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      exact hw ▸ List.mem_map_of_mem List.mem_cons_self
  | x :: y :: rest, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · simp [leftmostOfBinary]
      · have ih := mem_map_leftmostOfBinary_doublingStep g hw'
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

private theorem nodup_map_leftmostOfBinary_doublingStep {B : Type*} (g : BinaryOp) :
    ∀ {xs : List (QExpr B)}, (xs.map (leftmostOfBinary g)).Nodup →
      ((doublingStep g xs).map (leftmostOfBinary g)).Nodup
  | [], _ => List.nodup_nil
  | [x], _ => List.nodup_singleton _
  | x :: y :: rest, hnd => by
      simp only [doublingStep_pair_cons, List.map_cons, leftmostOfBinary, ↓reduceIte,
        List.nodup_cons] at hnd ⊢
      refine ⟨fun hmem ↦ ?_, nodup_map_leftmostOfBinary_doublingStep g hnd.2.2⟩
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
      have hsub := mem_map_leftmostOfBinary_doublingStep g hw
      rw [heq] at hsub
      exact hnd.1 (List.mem_cons_of_mem _ hsub)

private theorem doublingStep_flatMap_opSubexprsAtLevel_of_dropLast_le {B : Type*}
    (g : BinaryOp) {c r : ℕ} (hrc : r ≤ c) :
    ∀ {xs : List (QExpr B)}, IsUniformDropLast c xs →
      (doublingStep g xs).flatMap (opSubexprsAtLevel r) = xs.flatMap (opSubexprsAtLevel r)
  | [], _ | [_], _ => rfl
  | x :: y :: rest, hxs => by
      have hx : nestingLevel x = c := hxs.1 0 (by simp)
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have hrest : IsUniformDropLast c rest :=
        ⟨fun i hi ↦ hxs.1 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega),
         fun z hz ↦ hxs.2 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))⟩
      have ih := doublingStep_flatMap_opSubexprsAtLevel_of_dropLast_le g hrc hrest
      simp only [doublingStep_pair_cons, List.flatMap_cons, opSubexprsAtLevel_binary, hne,
        ↓reduceIte, List.append_nil, List.append_assoc, ih]

private theorem doublingChainAux_opSubexprsAtLevel_eq_flatMap_of_dropLast_le {B : Type*}
    (g : BinaryOp) (default : QExpr B) :
    ∀ (fuel : ℕ) {c r : ℕ} {xs : List (QExpr B)},
      xs ≠ [] → xs.length ≤ fuel → IsUniformDropLast c xs → r ≤ c →
      opSubexprsAtLevel r (doublingChainAux g default fuel xs) =
        xs.flatMap (opSubexprsAtLevel r)
  | 0, _, _, xs, hne, hfuel, _, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, _, _, [x], _, _, _, _ => by simp [doublingChainAux_singleton]
  | fuel + 1, c, r, x :: y :: rest, _, hfuel, hxs, hrc => by
      have ih := doublingChainAux_opSubexprsAtLevel_eq_flatMap_of_dropLast_le g default fuel
        (c := c + 1) (r := r) (by simp) (doublingStep_pair_length_le g x y rest hfuel)
        (isUniformDropLast_doublingStep g hxs) (Nat.le_succ_of_le hrc)
      change opSubexprsAtLevel r
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [ih, doublingStep_flatMap_opSubexprsAtLevel_of_dropLast_le g hrc hxs]

private theorem opSubexprsAtLevel_succ_of_dropLast {B : Type*} (g : BinaryOp) {c : ℕ} :
    ∀ {xs : List (QExpr B)}, IsUniformDropLast c xs →
      ∀ w ∈ doublingStep g xs,
        (opSubexprsAtLevel (c + 1) w = [w] ∧ ∃ l r, w = .binary g l r) ∨
          opSubexprsAtLevel (c + 1) w = []
  | [], _, _, hw => by simp at hw
  | [x], hxs, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      subst hw
      exact Or.inr (opSubexprsAtLevel_eq_nil_of_gt (Nat.lt_succ_of_le (hxs.2 w List.mem_cons_self)))
  | x :: y :: rest, hxs, w, hw => by
      have hrest : IsUniformDropLast c rest :=
        ⟨fun i hi ↦ hxs.1 (i + 2) (by simp only [List.length_cons] at hi ⊢; omega),
         fun z hz ↦ hxs.2 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))⟩
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx : nestingLevel x = c := hxs.1 0 (by simp)
        have hy : nestingLevel y ≤ c := hxs.2 y (List.mem_cons_of_mem x List.mem_cons_self)
        have hox : opSubexprsAtLevel (c + 1) x = [] := opSubexprsAtLevel_eq_nil_of_gt (by omega)
        have hoy : opSubexprsAtLevel (c + 1) y = [] := opSubexprsAtLevel_eq_nil_of_gt (by omega)
        have hmax : c + 1 = max (nestingLevel x) (nestingLevel y) + 1 := by omega
        left
        refine ⟨?_, x, y, rfl⟩
        simp only [opSubexprsAtLevel_binary]
        rw [hox, hoy]
        simp [hmax]
      · exact opSubexprsAtLevel_succ_of_dropLast g hrest w hw'

private theorem nodup_map_flatMap_of_singleton_or_nil {B : Type*} (r : ℕ) (f : QExpr B → QExpr B) :
    ∀ {ys : List (QExpr B)}, (ys.map f).Nodup →
      (∀ w ∈ ys, opSubexprsAtLevel r w = [w] ∨ opSubexprsAtLevel r w = []) →
      ((ys.flatMap (opSubexprsAtLevel r)).map f).Nodup
  | [], _, _ => List.nodup_nil
  | w :: ws, hnd, hw => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := nodup_map_flatMap_of_singleton_or_nil r f hnd.2
        (fun z hz ↦ hw z (List.mem_cons_of_mem w hz))
      rcases hw w List.mem_cons_self with h1 | h0
      · simp only [List.flatMap_cons, h1, List.singleton_append, List.map_cons, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, ih⟩
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
        rw [List.mem_flatMap] at he
        obtain ⟨z, hz, hez⟩ := he
        rcases hw z (List.mem_cons_of_mem w hz) with hz1 | hz0
        · rw [hz1, List.mem_singleton] at hez
          rw [hez] at heq
          exact hnd.1 (heq ▸ List.mem_map_of_mem hz)
        · rw [hz0] at hez; simp at hez
      · simpa only [List.flatMap_cons, h0, List.nil_append] using ih

private theorem doublingChainAux_opSubexprsAtLevel_add_props {B : Type*} (g : BinaryOp)
    (default : QExpr B) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ {fuel c : ℕ} {xs : List (QExpr B)},
      xs ≠ [] → xs.length ≤ fuel → IsUniformDropLast c xs →
      (∀ {e : QExpr B}, e ∈ opSubexprsAtLevel (c + q) (doublingChainAux g default fuel xs) →
        (∃ l r, e = .binary g l r) ∧ leftmostOfBinary g e ∈ xs.map (leftmostOfBinary g)) ∧
      ((xs.map (leftmostOfBinary g)).Nodup →
        (opSubexprsAtLevel (c + q) (doublingChainAux g default fuel xs)).Nodup)
  | 0, hq, _, _, _, _, _, _ => absurd hq (by decide)
  | 1, _, 0, _, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | 1, _, _ + 1, c, [x], _, _, hxs => by
      have hx : opSubexprsAtLevel (c + 1) x = [] :=
        opSubexprsAtLevel_eq_nil_of_gt (Nat.lt_succ_of_le (hxs.2 x List.mem_cons_self))
      simp [doublingChainAux_singleton, hx]
  | 1, _, fuel + 1, c, x :: y :: rest, _, hfuel, hxs => by
      have hflat : opSubexprsAtLevel (c + 1)
          (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) =
          (doublingStep g (x :: y :: rest)).flatMap (opSubexprsAtLevel (c + 1)) :=
        doublingChainAux_opSubexprsAtLevel_eq_flatMap_of_dropLast_le g default fuel
          (by simp) (doublingStep_pair_length_le g x y rest hfuel)
          (isUniformDropLast_doublingStep g hxs) le_rfl
      refine ⟨fun he ↦ ?_, fun hnd ↦ ?_⟩
      · change _ ∈ opSubexprsAtLevel (c + 1)
          (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) at he
        rw [hflat, List.mem_flatMap] at he
        obtain ⟨w, hw, hew⟩ := he
        rcases opSubexprsAtLevel_succ_of_dropLast g hxs w hw with ⟨h1, hbin⟩ | h0
        · rw [h1, List.mem_singleton] at hew
          subst hew
          exact ⟨hbin, mem_map_leftmostOfBinary_doublingStep g hw⟩
        · rw [h0] at hew; simp at hew
      · change (opSubexprsAtLevel (c + 1)
          (doublingChainAux g default fuel (doublingStep g (x :: y :: rest)))).Nodup
        rw [hflat]
        have hSub := nodup_map_flatMap_of_singleton_or_nil (c + 1) (leftmostOfBinary g)
          (nodup_map_leftmostOfBinary_doublingStep g hnd)
          (fun w hw ↦ (opSubexprsAtLevel_succ_of_dropLast g hxs w hw).imp And.left id)
        exact hSub.of_map
  | q + 2, _, 0, _, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | q + 2, _, _ + 1, c, [x], _, _, hxs => by
      have hx : opSubexprsAtLevel (c + (q + 2)) x = [] :=
        opSubexprsAtLevel_eq_nil_of_gt (lt_of_le_of_lt (hxs.2 x List.mem_cons_self) (by omega))
      simp [doublingChainAux_singleton, hx]
  | q + 2, _, fuel + 1, c, x :: y :: rest, _, hfuel, hxs => by
      have ih := doublingChainAux_opSubexprsAtLevel_add_props g default (q := q + 1) (by omega)
        (fuel := fuel) (c := c + 1) (xs := doublingStep g (x :: y :: rest))
        (by simp) (doublingStep_pair_length_le g x y rest hfuel)
        (isUniformDropLast_doublingStep g hxs)
      refine ⟨fun he ↦ ?_, fun hnd ↦ ?_⟩
      · change _ ∈ opSubexprsAtLevel (c + (q + 2))
          (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) at he
        rw [show c + (q + 2) = c + 1 + (q + 1) by omega] at he
        obtain ⟨hbin, hmem⟩ := ih.1 he
        refine ⟨hbin, ?_⟩
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
        rw [← heq]
        exact mem_map_leftmostOfBinary_doublingStep g hw
      · change (opSubexprsAtLevel (c + (q + 2))
          (doublingChainAux g default fuel (doublingStep g (x :: y :: rest)))).Nodup
        rw [show c + (q + 2) = c + 1 + (q + 1) by omega]
        exact ih.2 (nodup_map_leftmostOfBinary_doublingStep g hnd)

/-- Every operation subexpression at round level `b + q` ($q \ge 1$) of `doublingChain` over
uniform level-`b` operands is a `.binary g` node whose leftmost non-`g` leaf lies in
`xs.map (leftmostOfBinary g)`. -/
theorem mem_opSubexprsAtLevel_doublingChain_of_uniform_add {B : Type*} (g : BinaryOp)
    (default : QExpr B) {xs : List (QExpr B)} (hne : xs ≠ []) {b q : ℕ} (hq : 1 ≤ q)
    (hb : ∀ z ∈ xs, nestingLevel z = b)
    {e : QExpr B} (he : e ∈ opSubexprsAtLevel (b + q) (doublingChain g default xs)) :
    (∃ l r, e = .binary g l r) ∧ leftmostOfBinary g e ∈ xs.map (leftmostOfBinary g) :=
  (doublingChainAux_opSubexprsAtLevel_add_props g default hq hne le_rfl
    (isUniformDropLast_of_uniform hb)).1 he

/-- When `(xs.map (leftmostOfBinary g)).Nodup`, all operation subexpressions at round level `b + q`
($q \ge 1$) of `doublingChain` over uniform level-`b` operands are pairwise distinct. -/
theorem nodup_opSubexprsAtLevel_doublingChain_of_uniform_add {B : Type*} (g : BinaryOp)
    (default : QExpr B) {xs : List (QExpr B)} (hne : xs ≠ []) {b q : ℕ} (hq : 1 ≤ q)
    (hb : ∀ z ∈ xs, nestingLevel z = b) (hnd : (xs.map (leftmostOfBinary g)).Nodup) :
    (opSubexprsAtLevel (b + q) (doublingChain g default xs)).Nodup :=
  (doublingChainAux_opSubexprsAtLevel_add_props g default hq hne le_rfl
    (isUniformDropLast_of_uniform hb)).2 hnd

/-- Leftmost variable occurring in a `QExpr`. -/
def leftmostVar {B : Type*} : QExpr B → Option B
  | .const _ | .boolConst _ => none
  | .var b => some b
  | .paren w | .unary _ w => leftmostVar w
  | .binary _ w _ => leftmostVar w

/-- Rightmost variable occurring in a `QExpr`. -/
def rightmostVar {B : Type*} : QExpr B → Option B
  | .const _ | .boolConst _ => none
  | .var b => some b
  | .paren w | .unary _ w => rightmostVar w
  | .binary _ _ v => rightmostVar v

private theorem doublingStep_head_leftmostVar {B : Type*} (g : BinaryOp)
    {xs : List (QExpr B)} (hne : xs ≠ []) :
    leftmostVar ((doublingStep g xs).head (doublingStep_ne_nil g hne)) =
      leftmostVar (xs.head hne) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest => cases rest <;> rfl

private theorem doublingChainAux_leftmostVar {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)} (hne : xs ≠ []), xs.length ≤ fuel →
      leftmostVar (doublingChainAux g default fuel xs) = leftmostVar (xs.head hne)
  | 0, xs, hne, hfuel => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], _, _ => rfl
  | fuel + 1, x :: y :: rest, _, hfuel => by
      change leftmostVar
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [doublingChainAux_leftmostVar g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel), doublingStep_head_leftmostVar]

/-- The leftmost variable of `doublingChain g default xs` equals the leftmost variable of
`xs.head hne` when `xs` is nonempty. -/
theorem leftmostVar_doublingChain {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) :
    leftmostVar (doublingChain g default xs) = leftmostVar (xs.head hne) :=
  doublingChainAux_leftmostVar g default xs.length hne le_rfl

private theorem doublingStep_getLast_rightmostVar {B : Type*} (g : BinaryOp) :
    ∀ {xs : List (QExpr B)} (hne : xs ≠ []),
      rightmostVar ((doublingStep g xs).getLast (doublingStep_ne_nil g hne)) =
        rightmostVar (xs.getLast hne)
  | [], hne => (hne rfl).elim
  | [x], _ => rfl
  | [x, y], _ => rfl
  | x :: y :: z :: rest, _ => by
      have ih := doublingStep_getLast_rightmostVar g (xs := z :: rest) (by simp)
      have hL : (x :: y :: z :: rest).getLast (by simp) = (z :: rest).getLast (by simp) := by
        rw [List.getLast_cons (by simp), List.getLast_cons (by simp)]
      change rightmostVar ((.binary g x y :: doublingStep g (z :: rest)).getLast _) = _
      rw [List.getLast_cons (doublingStep_ne_nil g (by simp)), ih, hL]

private theorem doublingChainAux_rightmostVar {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)} (hne : xs ≠ []), xs.length ≤ fuel →
      rightmostVar (doublingChainAux g default fuel xs) = rightmostVar (xs.getLast hne)
  | 0, xs, hne, hfuel => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], _, _ => rfl
  | fuel + 1, x :: y :: rest, _, hfuel => by
      change rightmostVar
        (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [doublingChainAux_rightmostVar g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel), doublingStep_getLast_rightmostVar]

/-- The rightmost variable of `doublingChain g default xs` equals the rightmost variable of
`xs.getLast hne` when `xs` is nonempty. -/
theorem rightmostVar_doublingChain {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) :
    rightmostVar (doublingChain g default xs) = rightmostVar (xs.getLast hne) :=
  doublingChainAux_rightmostVar g default xs.length hne le_rfl

/-- The leftmost variable of `seqChain g default xs` equals the leftmost variable of
`xs.head hne` when `xs` is nonempty. -/
theorem leftmostVar_seqChain {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) :
    leftmostVar (seqChain g default xs) = leftmostVar (xs.head hne) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x ys =>
      change leftmostVar (ys.foldl (fun a y ↦ .binary g a y) x) = leftmostVar x
      induction ys generalizing x with
      | nil => rfl
      | cons y ys ih => simpa [List.foldl_cons, leftmostVar] using ih (.binary g x y)

/-- The rightmost variable of `seqChain g default xs` equals the rightmost variable of
`xs.getLast hne` when `xs` is nonempty. -/
theorem rightmostVar_seqChain {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) :
    rightmostVar (seqChain g default xs) = rightmostVar (xs.getLast hne) := by
  have hfold : ∀ (ys : List (QExpr B)) (x : QExpr B),
      rightmostVar (ys.foldl (fun a y ↦ .binary g a y) x) =
        match ys.getLast? with
        | some y => rightmostVar y
        | none => rightmostVar x := by
    intro ys
    induction ys with
    | nil => intro x; rfl
    | cons y ys ih =>
        intro x
        rw [List.foldl_cons, ih (.binary g x y)]
        cases ys <;> rfl
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x ys =>
      rw [seqChain_cons, hfold ys x]
      cases ys with
      | nil => rfl
      | cons y zs => simp [List.getLast?_eq_some_getLast]

end Papers.arxiv_2207_11915

end
