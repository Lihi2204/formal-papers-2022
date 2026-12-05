module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.NotPositional

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card

/-!
# Lemma 1 and the Five-Color Alphabet (`arXiv:2208.02691`, Section 5)

Defines the drop function `dropFun` (`h`, `main.tex:535-564`), `Q`-indistinguishability of binary
words w.r.t. `Cslib.Automata.DA` (`main.tex:572`), the XOR evaluation `xorPrefix`, proves Lemma 1
(`main.tex:574-598`), and constructs the incremental maps `stepFun` (`p^0, p^1`, `main.tex:599-602`)
and the 5-color alphabet `fiveColorSet` (`C = {f_0, f_1, h, p^0, p^1}`, `main.tex:162, 603`).

## Main definitions

- `dropFun`: monotone function `h : Ω →o Ω` (`main.tex:535`).
- `Indistinguishable`: `Q`-indistinguishability of binary words (`main.tex:572`).
- `xorPrefix`: cumulative XOR `I_0^{x_0} ⊕ ... ⊕ I_{t-1}^{x_{t-1}}` (`main.tex:577`).
- `stepFun`: incremental monotone maps `p^0, p^1 : Ω →o Ω` (`main.tex:601`).
- `fiveColorSet`: the 5-element color subset `C ⊆ 𝕄` (`main.tex:603`).

## Main results

- `exists_xor_distinguishing_sequences`: Lemma 1 (, `main.tex:574-579`).
- `antPos_map_stepFun`: action of `p^{x_0}, ..., p^{x_{t-1}}` on `0̄` (`main.tex:676-677`).
- `foldl_dropFun_replicate`: action of `t - 1` applications of `h` (`main.tex:678`).
- `ncard_fiveColorSet`: `fiveColorSet.ncard = 5` (`main.tex:162`).
-/

public section

namespace Papers.arxiv_2208_02691

/-! ### The Drop Function `h` (`main.tex:535-564`) -/

private def dropFunRaw (x : Omega) : Omega :=
  if 1 < x.layer then ⟨x.layer - 1, x.side⟩ else Omega.zero

private theorem dropFunRaw_monotone : Monotone dropFunRaw := by
  intro x y hxy
  rw [Omega.le_iff] at hxy
  rcases hxy with rfl | hlt
  · exact le_rfl
  · by_cases hy1 : 1 < y.layer
    · have hfy : dropFunRaw y = ⟨y.layer - 1, y.side⟩ := by simp [dropFunRaw, hy1]
      by_cases hx1 : 1 < x.layer
      · have hfx : dropFunRaw x = ⟨x.layer - 1, x.side⟩ := by simp [dropFunRaw, hx1]
        exact Omega.le_of_layer_lt (by rw [hfx, hfy]; dsimp only; omega)
      · have hfx : dropFunRaw x = Omega.zero := by simp [dropFunRaw, hx1]
        exact Omega.le_of_layer_lt (by rw [hfx, hfy]; dsimp only; simp; omega)
    · have hx1 : ¬ 1 < x.layer := by omega
      simp [dropFunRaw, hx1, hy1]

/-- The monotone map `h : Ω →o Ω` (`main.tex:535`): maps `(n, a)` to `(n - 1, a)` for `n > 1`
and to `(0, 0)` for `n ≤ 1`. -/
def dropFun : MonotoneMap where
  toFun := dropFunRaw
  monotone' := dropFunRaw_monotone

/-- Action of `dropFun` when `1 < x.layer`. -/
theorem dropFun_of_one_lt {x : Omega} (hx : 1 < x.layer) :
    dropFun x = ⟨x.layer - 1, x.side⟩ := by
  simp [dropFun, dropFunRaw, hx]

/-- Action of `dropFun` when `x.layer ≤ 1`. -/
theorem dropFun_of_le_one {x : Omega} (hx : x.layer ≤ 1) :
    dropFun x = Omega.zero := by
  have hnot : ¬ 1 < x.layer := by omega
  simp [dropFun, dropFunRaw, hnot]

/-- Applying `h` `k` times to `(n + k, a)` (with `1 ≤ n`) returns `(n, a)` (`main.tex:678`). -/
theorem foldl_dropFun_replicate (k n : ℕ) (hn : 1 ≤ n) (a : Bool) :
    (List.replicate k dropFun).foldl (fun x f ↦ f x) ⟨n + k, a⟩ = ⟨n, a⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hgt : 1 < (⟨n + (k + 1), a⟩ : Omega).layer := by dsimp only; omega
    rw [dropFun_of_one_lt hgt]
    have hsub : n + (k + 1) - 1 = n + k := by omega
    simpa [hsub] using ih

/-! ### `Q`-Indistinguishability (`main.tex:572`) -/

/-- Two binary words `x, y : List Bool` are `Q`-indistinguishable (`main.tex:572`) if no
deterministic finite automaton over `Bool` with at most `Q` states reaches different states on
`x` and `y`. -/
def Indistinguishable (Q : ℕ) (x y : List Bool) : Prop :=
  ∀ (M : Type) [Fintype M] (A : Cslib.Automata.DA M Bool),
    Fintype.card M ≤ Q → A.mtr A.start x = A.mtr A.start y

/-- Characterization of `Indistinguishable`. -/
theorem indistinguishable_iff (Q : ℕ) (x y : List Bool) :
    Indistinguishable Q x y ↔
      ∀ (M : Type) [Fintype M] (A : Cslib.Automata.DA M Bool),
        Fintype.card M ≤ Q → A.mtr A.start x = A.mtr A.start y := by rfl

/-- `Q`-indistinguishability applies to deterministic finite automata on finite state types in
arbitrary universes. -/
theorem Indistinguishable.mtr_eq {Q : ℕ} {x y : List Bool} (h : Indistinguishable Q x y)
    {M : Type*} [Fintype M] (A : Cslib.Automata.DA M Bool) (hcard : Fintype.card M ≤ Q) :
    A.mtr A.start x = A.mtr A.start y := by
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let A' : Cslib.Automata.DA (Fin (Fintype.card M)) Bool :=
    { tr := fun s b ↦ e (A.tr (e.symm s) b)
      start := e A.start }
  have htr : ∀ (s : M) (w : List Bool), A'.mtr (e s) w = e (A.mtr s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons b bs ih =>
      change A'.mtr (A'.tr (e s) b) bs = e (A.mtr (A.tr s b) bs)
      have hstep : A'.tr (e s) b = e (A.tr s b) := by simp [A']
      rw [hstep]
      exact ih (A.tr s b)
  have heq : A'.mtr A'.start x = A'.mtr A'.start y :=
    h (Fin (Fintype.card M)) A' (by simpa [Fintype.card_fin] using hcard)
  change A'.mtr (e A.start) x = A'.mtr (e A.start) y at heq
  rw [htr, htr] at heq
  exact e.injective heq

/-- Prepending a common prefix preserves `Q`-indistinguishability (`main.tex:591`). -/
theorem Indistinguishable.append_left {Q : ℕ} {x y : List Bool} (p : List Bool)
    (h : Indistinguishable Q x y) : Indistinguishable Q (p ++ x) (p ++ y) := by
  intro M _ A hcard
  rw [Cslib.FLTS.mtr_append_eq, Cslib.FLTS.mtr_append_eq]
  let A' : Cslib.Automata.DA M Bool := { tr := A.tr, start := A.mtr A.start p }
  exact h M A' hcard

/-- Monotonicity of `Q`-indistinguishability in `Q`. -/
theorem Indistinguishable.mono {Q₁ Q₂ : ℕ} {x y : List Bool} (hQ : Q₁ ≤ Q₂)
    (h : Indistinguishable Q₂ x y) : Indistinguishable Q₁ x y :=
  fun M _ A hcard ↦ h M A (le_trans hcard hQ)

/-! ### XOR Evaluation and Lemma 1 (`main.tex:574-598`) -/

private def xorPrefixAux (I₀ I₁ : ℕ → Bool) : ℕ → Bool → List Bool → Bool
  | _, acc, [] => acc
  | k, acc, b :: bs => xorPrefixAux I₀ I₁ (k + 1) (xor acc (if b then I₁ k else I₀ k)) bs

/-- Cumulative XOR `I_0^{x_0} ⊕ ... ⊕ I_{t-1}^{x_{t-1}}` (`main.tex:577`). -/
def xorPrefix (I₀ I₁ : ℕ → Bool) (x : List Bool) : Bool :=
  xorPrefixAux I₀ I₁ 0 false x

private theorem xorPrefixAux_append (I₀ I₁ : ℕ → Bool) (k : ℕ) (acc : Bool)
    (xs ys : List Bool) :
    xorPrefixAux I₀ I₁ k acc (xs ++ ys) =
      xorPrefixAux I₀ I₁ (k + xs.length) (xorPrefixAux I₀ I₁ k acc xs) ys := by
  induction xs generalizing k acc with
  | nil => simp [xorPrefixAux]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, xorPrefixAux]
    rw [ih]
    congr 1
    omega

/-- `xorPrefix` on the empty word is `false`. -/
@[simp]
theorem xorPrefix_nil (I₀ I₁ : ℕ → Bool) : xorPrefix I₀ I₁ [] = false := by rfl

/-- One-step `snoc` equation for `xorPrefix`. -/
@[simp]
theorem xorPrefix_snoc (I₀ I₁ : ℕ → Bool) (x : List Bool) (b : Bool) :
    xorPrefix I₀ I₁ (x ++ [b]) =
      xor (xorPrefix I₀ I₁ x) (if b then I₁ x.length else I₀ x.length) := by
  unfold xorPrefix
  rw [xorPrefixAux_append, Nat.zero_add]
  rfl

private theorem xorPrefixAux_zero_of_all_false (I₁ : ℕ → Bool) (k : ℕ) (acc : Bool)
    (xs : List Bool) (h : ∀ i < xs.length, I₁ (k + i) = false) :
    xorPrefixAux (fun _ ↦ false) I₁ k acc xs = acc := by
  induction xs generalizing k acc with
  | nil => rfl
  | cons b bs ih =>
    have h0 : I₁ k = false := by simpa using h 0 (Nat.zero_lt_succ _)
    have htail : ∀ i < bs.length, I₁ (k + 1 + i) = false := fun i hi ↦ by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    simp only [xorPrefixAux, h0, ite_self, Bool.xor_false]
    exact ih (k + 1) acc htail

private theorem xorPrefixAux_replicate_false (I₁ : ℕ → Bool) (k : ℕ) (acc : Bool) (m : ℕ) :
    xorPrefixAux (fun _ ↦ false) I₁ k acc (List.replicate m false) = acc := by
  induction m generalizing k acc with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, xorPrefixAux, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    exact ih (k + 1) acc

private theorem xorPrefixAux_single_true (I₁ : ℕ → Bool) (k : ℕ) (acc : Bool)
    (xs : List Bool) {j : ℕ} (hj : j < xs.length)
    (h1 : I₁ (k + j) = true)
    (h0 : ∀ i < xs.length, i ≠ j → I₁ (k + i) = false) :
    xorPrefixAux (fun _ ↦ false) I₁ k acc xs = xor acc xs[j] := by
  have hsplit : xs = xs.take j ++ [xs[j]] ++ xs.drop (j + 1) := by
    calc xs = xs.take j ++ xs.drop j := (List.take_append_drop j xs).symm
      _ = xs.take j ++ (xs[j] :: xs.drop (j + 1)) := by rw [List.drop_eq_getElem_cons hj]
      _ = xs.take j ++ [xs[j]] ++ xs.drop (j + 1) := by simp
  have htake_len : (xs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  conv_lhs => rw [hsplit]
  rw [xorPrefixAux_append, xorPrefixAux_append]
  have hpre : xorPrefixAux (fun _ ↦ false) I₁ k acc (xs.take j) = acc := by
    refine xorPrefixAux_zero_of_all_false I₁ k acc (xs.take j) fun i hi ↦ ?_
    rw [htake_len] at hi
    exact h0 i (Nat.lt_trans hi hj) (Nat.ne_of_lt hi)
  rw [hpre, htake_len]
  have hmid : xorPrefixAux (fun _ ↦ false) I₁ (k + j) acc [xs[j]] = xor acc xs[j] := by
    simp only [xorPrefixAux, h1]
    cases xs[j] <;> rfl
  rw [hmid]
  refine xorPrefixAux_zero_of_all_false I₁ _ _ (xs.drop (j + 1)) fun i hi ↦ ?_
  have hi' : j + 1 + i < xs.length := by
    rw [List.length_drop] at hi
    omega
  have hne : j + 1 + i ≠ j := by omega
  have hidx : k + (xs.take j ++ [xs[j]]).length + i = k + (j + 1 + i) := by
    simp only [List.length_append, htake_len, List.length_singleton]
    omega
  rw [hidx]
  exact h0 (j + 1 + i) hi' hne

private abbrev SmallDA (Q : ℕ) : Type :=
  Σ q : Fin (Q + 1), (Fin (q.1 + 1) → Bool → Fin (q.1 + 1)) × Fin (q.1 + 1)

private def evalSmallDA {Q : ℕ} (d : SmallDA Q) (w : List Bool) : Fin (d.1.1 + 1) :=
  w.foldl d.2.1 d.2.2

private def daProfile (Q : ℕ) (w : List Bool) : (d : SmallDA Q) → Fin (d.1.1 + 1) :=
  fun d ↦ evalSmallDA d w

private noncomputable def blockLen (Q : ℕ) : ℕ :=
  Fintype.card ((d : SmallDA Q) → Fin (d.1.1 + 1)) + 1

private theorem exists_distinct_indistinguishable_block (Q : ℕ) :
    ∃ a b : Fin (blockLen Q) → Bool,
      a ≠ b ∧ Indistinguishable (Q + 1) (List.ofFn a) (List.ofFn b) := by
  have hcard_lt : Fintype.card ((d : SmallDA Q) → Fin (d.1.1 + 1)) <
      Fintype.card (Fin (blockLen Q) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : Fintype.card ((d : SmallDA Q) → Fin (d.1.1 + 1)) < blockLen Q :=
      Nat.lt_succ_self _
    exact lt_trans h1 Nat.lt_two_pow_self
  obtain ⟨a, b, hne, hprof⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin (blockLen Q) → Bool ↦ daProfile Q (List.ofFn v)) hcard_lt
  refine ⟨a, b, hne, ?_⟩
  intro M _ A hcard
  have hpos : 0 < Fintype.card M := @Fintype.card_pos M _ ⟨A.start⟩
  let q : Fin (Q + 1) := ⟨Fintype.card M - 1, by omega⟩
  have hdim : Fintype.card M = q.1 + 1 := by dsimp only [q]; omega
  let e : M ≃ Fin (q.1 + 1) := (Fintype.equivFin M).trans (finCongr hdim)
  let d : SmallDA Q := ⟨q, (fun s c ↦ e (A.tr (e.symm s) c), e A.start)⟩
  have heval : ∀ (s : M) (w : List Bool), w.foldl d.2.1 (e s) = e (A.mtr s w) := by
    intro s w
    induction w generalizing s with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.foldl_cons]
      have hstep : d.2.1 (e s) c = e (A.tr s c) := by simp [d]
      rw [hstep]
      exact ih (A.tr s c)
  have hd : evalSmallDA d (List.ofFn a) = evalSmallDA d (List.ofFn b) := congrFun hprof d
  change (List.ofFn a).foldl d.2.1 (e A.start) = (List.ofFn b).foldl d.2.1 (e A.start) at hd
  rw [heval, heval] at hd
  exact e.injective hd

/-- Lemma 1 (, `main.tex:574-579`): there exist two infinite bit sequences
`I₀, I₁ : ℕ → Bool` such that for every `Q : ℕ` there exist `t : ℕ` and two `Q`-indistinguishable
binary words `x, y` of length `t` with `xorPrefix I₀ I₁ x ≠ xorPrefix I₀ I₁ y`. -/
theorem exists_xor_distinguishing_sequences :
    ∃ I₀ I₁ : ℕ → Bool, ∀ Q : ℕ,
      ∃ (t : ℕ) (x y : List Bool),
        x.length = t ∧ y.length = t ∧ Indistinguishable Q x y ∧
          xorPrefix I₀ I₁ x ≠ xorPrefix I₀ I₁ y := by
  classical
  let blockStart : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, blockLen i
  have hstart_succ : ∀ k, blockStart (k + 1) = blockStart k + blockLen k :=
    fun k ↦ Finset.sum_range_succ _ k
  have hstart_mono : Monotone blockStart := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let blockA : ∀ k : ℕ, Fin (blockLen k) → Bool :=
    fun k ↦ (exists_distinct_indistinguishable_block k).choose
  let blockB : ∀ k : ℕ, Fin (blockLen k) → Bool :=
    fun k ↦ (exists_distinct_indistinguishable_block k).choose_spec.choose
  have hblock_ne : ∀ k : ℕ, blockA k ≠ blockB k :=
    fun k ↦ (exists_distinct_indistinguishable_block k).choose_spec.choose_spec.1
  have hblock_ind : ∀ k : ℕ, Indistinguishable (k + 1) (List.ofFn (blockA k))
      (List.ofFn (blockB k)) :=
    fun k ↦ (exists_distinct_indistinguishable_block k).choose_spec.choose_spec.2
  have hdiff_ex : ∀ k : ℕ, ∃ j : Fin (blockLen k), blockA k j ≠ blockB k j := by
    intro k
    by_contra hall
    push Not at hall
    exact hblock_ne k (funext hall)
  let diffIdx : ∀ k : ℕ, Fin (blockLen k) := fun k ↦ (hdiff_ex k).choose
  have hdiff_ne : ∀ k : ℕ, blockA k (diffIdx k) ≠ blockB k (diffIdx k) :=
    fun k ↦ (hdiff_ex k).choose_spec
  let I₀ : ℕ → Bool := fun _ ↦ false
  let I₁ : ℕ → Bool := fun n ↦ decide (∃ k : ℕ, n = blockStart k + (diffIdx k).1)
  have hI₁_eq : ∀ (k : ℕ) (i : ℕ), i < blockLen k →
      (I₁ (blockStart k + i) = true ↔ i = (diffIdx k).1) := by
    intro k i hi
    simp only [I₁, decide_eq_true_eq]
    constructor
    · rintro ⟨k', hk'⟩
      have hkk' : k = k' := by
        rcases lt_trichotomy k k' with hlt | heq | hgt
        · have hle : blockStart (k + 1) ≤ blockStart k' := hstart_mono (Nat.succ_le_of_lt hlt)
          rw [hstart_succ] at hle
          omega
        · exact heq
        · have hle : blockStart (k' + 1) ≤ blockStart k := hstart_mono (Nat.succ_le_of_lt hgt)
          rw [hstart_succ] at hle
          have hdj : (diffIdx k').1 < blockLen k' := (diffIdx k').2
          omega
      subst hkk'
      omega
    · rintro rfl
      exact ⟨k, rfl⟩
  refine ⟨I₀, I₁, fun Q ↦ ?_⟩
  let x : List Bool := List.replicate (blockStart Q) false ++ List.ofFn (blockA Q)
  let y : List Bool := List.replicate (blockStart Q) false ++ List.ofFn (blockB Q)
  refine ⟨blockStart Q + blockLen Q, x, y, ?_, ?_, ?_, ?_⟩
  · simp [x]
  · simp [y]
  · exact (Indistinguishable.append_left (List.replicate (blockStart Q) false) (hblock_ind Q)).mono
      (Nat.le_succ Q)
  · have hxor_x : xorPrefix I₀ I₁ x = blockA Q (diffIdx Q) := by
      unfold xorPrefix
      rw [xorPrefixAux_append, List.length_replicate, Nat.zero_add,
        xorPrefixAux_replicate_false]
      have h1 : I₁ (blockStart Q + (diffIdx Q).1) = true :=
        (hI₁_eq Q (diffIdx Q).1 (diffIdx Q).2).mpr rfl
      have h0 : ∀ i < (List.ofFn (blockA Q)).length, i ≠ (diffIdx Q).1 →
          I₁ (blockStart Q + i) = false := by
        intro i hi hne
        rw [List.length_ofFn] at hi
        exact Bool.eq_false_iff.mpr fun ht ↦ hne ((hI₁_eq Q i hi).mp ht)
      have hj : (diffIdx Q).1 < (List.ofFn (blockA Q)).length := by
        rw [List.length_ofFn]; exact (diffIdx Q).2
      rw [xorPrefixAux_single_true I₁ (blockStart Q) false (List.ofFn (blockA Q)) hj h1 h0]
      simp
    have hxor_y : xorPrefix I₀ I₁ y = blockB Q (diffIdx Q) := by
      unfold xorPrefix
      rw [xorPrefixAux_append, List.length_replicate, Nat.zero_add,
        xorPrefixAux_replicate_false]
      have h1 : I₁ (blockStart Q + (diffIdx Q).1) = true :=
        (hI₁_eq Q (diffIdx Q).1 (diffIdx Q).2).mpr rfl
      have h0 : ∀ i < (List.ofFn (blockB Q)).length, i ≠ (diffIdx Q).1 →
          I₁ (blockStart Q + i) = false := by
        intro i hi hne
        rw [List.length_ofFn] at hi
        exact Bool.eq_false_iff.mpr fun ht ↦ hne ((hI₁_eq Q i hi).mp ht)
      have hj : (diffIdx Q).1 < (List.ofFn (blockB Q)).length := by
        rw [List.length_ofFn]; exact (diffIdx Q).2
      rw [xorPrefixAux_single_true I₁ (blockStart Q) false (List.ofFn (blockB Q)) hj h1 h0]
      simp
    rw [hxor_x, hxor_y]
    exact hdiff_ne Q

/-! ### Incremental Step Maps `p^0, p^1` and the 5-Color Alphabet `C` (`main.tex:599-603`) -/

/-- The incremental monotone maps `p^0, p^1 : Ω →o Ω` (`main.tex:601`):
`p^b((n, a)) = (n + 1, a ⊕ I_n^b)`. -/
def stepFun (I₀ I₁ : ℕ → Bool) (b : Bool) : MonotoneMap :=
  IsIncremental.toMonotoneMap
    (f := fun x ↦ ⟨x.layer + 1, xor x.side (if b then I₁ x.layer else I₀ x.layer)⟩)
    (isIncremental_iff.mpr fun _ ↦ rfl)

/-- Action of `stepFun I₀ I₁ b` on a point of `Ω`. -/
theorem stepFun_apply (I₀ I₁ : ℕ → Bool) (b : Bool) (x : Omega) :
    stepFun I₀ I₁ b x = ⟨x.layer + 1, xor x.side (if b then I₁ x.layer else I₀ x.layer)⟩ :=
  IsIncremental.toMonotoneMap_apply _ x

/-- Feeding a binary word `x` through `stepFun I₀ I₁` moves the ant from `0̄` to
`(|x|, xorPrefix I₀ I₁ x)` (`main.tex:676-677`). -/
theorem antPos_map_stepFun (I₀ I₁ : ℕ → Bool) (x : List Bool) :
    antPos (x.map (stepFun I₀ I₁)) = ⟨x.length, xorPrefix I₀ I₁ x⟩ := by
  induction x using List.reverseRecOn with
  | nil => simp [Omega.zero_eq]
  | append_singleton xs b ih =>
    rw [List.map_append, List.map_singleton, antPos_snoc, ih, stepFun_apply, xorPrefix_snoc,
      List.length_append, List.length_singleton]

/-- Fixed first distinguishing bit sequence `{I_n^0}` from Lemma 1. -/
noncomputable def seqI₀ : ℕ → Bool :=
  exists_xor_distinguishing_sequences.choose

/-- Fixed second distinguishing bit sequence `{I_n^1}` from Lemma 1. -/
noncomputable def seqI₁ : ℕ → Bool :=
  exists_xor_distinguishing_sequences.choose_spec.choose

/-- Lemma 1 specification for `seqI₀` and `seqI₁`. -/
theorem seqI_spec (Q : ℕ) :
    ∃ (t : ℕ) (x y : List Bool),
      x.length = t ∧ y.length = t ∧ Indistinguishable Q x y ∧
        xorPrefix seqI₀ seqI₁ x ≠ xorPrefix seqI₀ seqI₁ y :=
  exists_xor_distinguishing_sequences.choose_spec.choose_spec Q

/-- The 5-element finite subset `C = {f_0, f_1, h, p^0, p^1} ⊆ 𝕄` (`main.tex:162, 603`). -/
noncomputable def fiveColorSet : Set MonotoneMap :=
  { trapFun false, trapFun true, dropFun, stepFun seqI₀ seqI₁ false, stepFun seqI₀ seqI₁ true }

/-- `trapFun b ∈ fiveColorSet`. -/
theorem trapFun_mem_fiveColorSet (b : Bool) : trapFun b ∈ fiveColorSet := by
  cases b <;> simp [fiveColorSet]

/-- `dropFun ∈ fiveColorSet`. -/
theorem dropFun_mem_fiveColorSet : dropFun ∈ fiveColorSet := by
  simp [fiveColorSet]

/-- `stepFun seqI₀ seqI₁ b ∈ fiveColorSet`. -/
theorem stepFun_mem_fiveColorSet (b : Bool) : stepFun seqI₀ seqI₁ b ∈ fiveColorSet := by
  cases b <;> simp [fiveColorSet]

/-- `fiveColorSet` is finite. -/
theorem finite_fiveColorSet : fiveColorSet.Finite :=
  Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
    (Set.Finite.insert _ (Set.finite_singleton _))))

/-- `Fintype` instance on `fiveColorSet`. -/
noncomputable instance instFintypeFiveColorSet : Fintype fiveColorSet :=
  finite_fiveColorSet.fintype

/-- `stepFun seqI₀ seqI₁ false ≠ stepFun seqI₀ seqI₁ true`. -/
theorem stepFun_false_ne_true : stepFun seqI₀ seqI₁ false ≠ stepFun seqI₀ seqI₁ true := by
  intro heq
  have hseq : ∀ n : ℕ, seqI₀ n = seqI₁ n := by
    intro n
    have hpt := congrFun (congrArg DFunLike.coe heq) ⟨n, false⟩
    have hside := congrArg Omega.side hpt
    simpa [stepFun_apply] using hside
  have hxor_eq : ∀ (x y : List Bool), x.length = y.length →
      xorPrefix seqI₀ seqI₁ x = xorPrefix seqI₀ seqI₁ y := by
    intro x
    induction x using List.reverseRecOn with
    | nil =>
      intro y hy
      have hy0 : y = [] := List.eq_nil_of_length_eq_zero hy.symm
      rw [hy0]
    | append_singleton xs a ih =>
      intro y hy
      cases y using List.reverseRecOn with
      | nil => simp at hy
      | append_singleton ys b =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hy
        rw [xorPrefix_snoc, xorPrefix_snoc, ih ys hy, hy]
        have hbit : (if a = true then seqI₁ ys.length else seqI₀ ys.length) =
            (if b = true then seqI₁ ys.length else seqI₀ ys.length) := by
          cases a <;> cases b <;> simp [hseq]
        rw [hbit]
  obtain ⟨t, x, y, hx, hy, _, hne⟩ := seqI_spec 0
  exact hne (hxor_eq x y (hx.trans hy.symm))

/-- The five colors in `fiveColorSet` are pairwise distinct, so `|C| = 5` (`main.tex:162`). -/
theorem ncard_fiveColorSet : fiveColorSet.ncard = 5 := by
  have hf1_eval : trapFun true ⟨1, false⟩ = ⟨2, false⟩ := by
    simpa using trapFun_layer_one_not true
  have hf0_f1 : trapFun false ≠ trapFun true := by
    intro h
    have hpt := congrArg (fun f : MonotoneMap ↦ (f ⟨1, false⟩).layer) h
    rw [trapFun_layer_one_self false, hf1_eval] at hpt
    simp at hpt
  have hf0_h : trapFun false ≠ dropFun := by
    intro h
    have hpt := congrArg (fun f : MonotoneMap ↦ (f ⟨1, false⟩).layer) h
    rw [trapFun_layer_one_self false, dropFun_of_le_one le_rfl] at hpt
    simp at hpt
  have hf1_h : trapFun true ≠ dropFun := by
    intro h
    have hpt := congrArg (fun f : MonotoneMap ↦ (f ⟨1, false⟩).layer) h
    rw [hf1_eval, dropFun_of_le_one le_rfl] at hpt
    simp at hpt
  have h0_ne_p : ∀ (f : MonotoneMap) (b : Bool), (f Omega.zero).layer = 0 →
      f ≠ stepFun seqI₀ seqI₁ b := by
    intro f b hf h
    have hpt := congrArg (fun g : MonotoneMap ↦ (g Omega.zero).layer) h
    rw [hf, stepFun_apply] at hpt
    simp at hpt
  have hf0_p0 : trapFun false ≠ stepFun seqI₀ seqI₁ false :=
    h0_ne_p _ _ (by rw [trapFun_zero]; simp)
  have hf0_p1 : trapFun false ≠ stepFun seqI₀ seqI₁ true :=
    h0_ne_p _ _ (by rw [trapFun_zero]; simp)
  have hf1_p0 : trapFun true ≠ stepFun seqI₀ seqI₁ false :=
    h0_ne_p _ _ (by rw [trapFun_zero]; simp)
  have hf1_p1 : trapFun true ≠ stepFun seqI₀ seqI₁ true :=
    h0_ne_p _ _ (by rw [trapFun_zero]; simp)
  have hh_p0 : dropFun ≠ stepFun seqI₀ seqI₁ false :=
    h0_ne_p _ _ (by rw [dropFun_of_le_one (by simp)]; simp)
  have hh_p1 : dropFun ≠ stepFun seqI₀ seqI₁ true :=
    h0_ne_p _ _ (by rw [dropFun_of_le_one (by simp)]; simp)
  unfold fiveColorSet
  rw [Set.ncard_insert_of_notMem (by simp [hf0_f1, hf0_h, hf0_p0, hf0_p1]),
    Set.ncard_insert_of_notMem (by simp [hf1_h, hf1_p0, hf1_p1]),
    Set.ncard_insert_of_notMem (by simp [hh_p0, hh_p1]),
    Set.ncard_insert_of_notMem (by simp [stepFun_false_ne_true]),
    Set.ncard_singleton]

/-- `Fintype.card fiveColorSet = 5` (`main.tex:162`). -/
theorem card_fiveColorSet : Fintype.card fiveColorSet = 5 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ncard_fiveColorSet

end Papers.arxiv_2208_02691
