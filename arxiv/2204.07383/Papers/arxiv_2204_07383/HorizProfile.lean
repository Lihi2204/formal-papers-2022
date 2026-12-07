module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v2),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07383.StandardWords

import Mathlib.Tactic.Ring

/-!
# Horizontal Profile Decomposition of Geodesic Words in `cK`

This module formalizes the horizontal profile representation $b^{r_0} a b^{r_1} a \dots a b^{r_n}$
of geodesic words representing $(k, m, n) \in cK$ with $1 \le n$, together with alternating
even/odd column-exponent sums and uniqueness of the parity-sign decomposition, following Oleg
Chistov and Ruslan Magdiev (`arXiv:2204.07383v2`) under standard Lean axioms.

## Main declarations

* `horizProfileWord`, `isReduced_horizProfileWord`, `ckNormalFormEquiv_ckEval_horizProfileWord`,
  `horizProfileWord_injective`, `horizProfileWord_stdProfile`: horizontal profile words
  $b^{r_0} a b^{r_1} a \dots a b^{r_n}$, free reduction, normal-form evaluation, and injectivity.
* `evenIndexSum`, `oddIndexSum`, `evenIndexSum_cons`, `oddIndexSum_cons`: alternating even- and
  odd-indexed column sums of an integer profile list `r : List ℤ`.
* `existsUnique_horizProfileWord_of_isGeodesic`: unique parity-sign profile decomposition of every
  geodesic signed word representing $(k, m, n)$ with $1 \le n$.

## Source correspondence

Corresponds to `main.tex`, Subsections 5.1–5.2 (lines 328–332 and
463–683): parametrization of geodesic representatives of $(k, m, n)$ ($1 \le n$) by their
horizontal profile vector $(r_0, r_1, \dots, r_n)$ satisfying $\sum_{i} r_{2i} = k + m$ and
$\sum_i r_{2i+1} = k$ with uniform column signs.
-/

@[expose] public section

namespace Papers.arxiv_2204_07383

/-! ### 1. Horizontal Profile Words and Alternating Column Sums -/

/-- Horizontal profile word $b^{r_0} a b^{r_1} a \dots a b^{r_n}$ associated to a list of vertical
column exponents `r = [r_0, r_1, ..., r_n] : List ℤ`. -/
def horizProfileWord : List ℤ → List (Gen × Bool)
  | [] => []
  | [r₀] => genPowWord .b r₀
  | r₀ :: r₁ :: rs => genPowWord .b r₀ ++ [(.a, true)] ++ horizProfileWord (r₁ :: rs)

theorem horizProfileWord_def (r : List ℤ) :
    horizProfileWord r = match r with
      | [] => []
      | [r₀] => genPowWord .b r₀
      | r₀ :: r₁ :: rs => genPowWord .b r₀ ++ [(.a, true)] ++ horizProfileWord (r₁ :: rs) := by
  cases r with
  | nil => rfl
  | cons r₀ tl => cases tl <;> rfl

@[simp, grind =] theorem horizProfileWord_nil : horizProfileWord [] = [] := rfl
@[simp, grind =] theorem horizProfileWord_singleton (r₀ : ℤ) :
    horizProfileWord [r₀] = genPowWord .b r₀ := rfl
@[simp, grind =] theorem horizProfileWord_cons_cons (r₀ r₁ : ℤ) (rs : List ℤ) :
    horizProfileWord (r₀ :: r₁ :: rs) =
      genPowWord .b r₀ ++ [(.a, true)] ++ horizProfileWord (r₁ :: rs) := rfl

theorem horizProfileWord_cons_of_ne_nil (r₀ : ℤ) {rs : List ℤ} (hrs : rs ≠ []) :
    horizProfileWord (r₀ :: rs) = genPowWord .b r₀ ++ [(.a, true)] ++ horizProfileWord rs := by
  rcases rs with _ | ⟨r₁, tl⟩
  · exact absurd rfl hrs
  · rfl

/-- Sum of even-indexed entries $r_0 + r_2 + \dots$ of an integer list `r`. -/
def evenIndexSum : List ℤ → ℤ
  | [] => 0
  | [r₀] => r₀
  | r₀ :: _ :: rs => r₀ + evenIndexSum rs

/-- Sum of odd-indexed entries $r_1 + r_3 + \dots$ of an integer list `r`. -/
def oddIndexSum : List ℤ → ℤ
  | [] => 0
  | [_] => 0
  | _ :: r₁ :: rs => r₁ + oddIndexSum rs

theorem evenIndexSum_def (r : List ℤ) :
    evenIndexSum r = match r with
      | [] => 0
      | [r₀] => r₀
      | r₀ :: _ :: rs => r₀ + evenIndexSum rs := by
  cases r with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

theorem oddIndexSum_def (r : List ℤ) :
    oddIndexSum r = match r with
      | [] => 0
      | [_] => 0
      | _ :: r₁ :: rs => r₁ + oddIndexSum rs := by
  cases r with
  | nil => rfl
  | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem evenIndexSum_cons_cons (r₀ r₁ : ℤ) (rs : List ℤ) :
    evenIndexSum (r₀ :: r₁ :: rs) = r₀ + evenIndexSum rs := rfl
@[simp, grind =] theorem oddIndexSum_cons_cons (r₀ r₁ : ℤ) (rs : List ℤ) :
    oddIndexSum (r₀ :: r₁ :: rs) = r₁ + oddIndexSum rs := rfl

@[simp, grind =] theorem evenIndexSum_nil : evenIndexSum [] = 0 := rfl
@[simp, grind =] theorem evenIndexSum_singleton (r₀ : ℤ) : evenIndexSum [r₀] = r₀ := rfl
@[simp, grind =] theorem oddIndexSum_nil : oddIndexSum [] = 0 := rfl
@[simp, grind =] theorem oddIndexSum_singleton (r₀ : ℤ) : oddIndexSum [r₀] = 0 := rfl

theorem evenIndexSum_cons (r₀ : ℤ) (rs : List ℤ) :
    evenIndexSum (r₀ :: rs) = r₀ + oddIndexSum rs := by
  match rs with
  | [] => simp
  | [r₁] => simp [evenIndexSum, oddIndexSum]
  | _ :: r₂ :: tl =>
    change r₀ + evenIndexSum (r₂ :: tl) = r₀ + (r₂ + oddIndexSum tl)
    rw [evenIndexSum_cons r₂ tl]

theorem oddIndexSum_cons (r₀ : ℤ) (rs : List ℤ) :
    oddIndexSum (r₀ :: rs) = evenIndexSum rs := by
  cases rs with
  | nil => rfl
  | cons r₁ tl =>
    change r₁ + oddIndexSum tl = evenIndexSum (r₁ :: tl)
    exact (evenIndexSum_cons r₁ tl).symm

/-- Length of `horizProfileWord r` for any nonempty profile `r` equals
`∑ |r_j| + (r.length - 1)`. -/
theorem length_horizProfileWord :
    ∀ {r : List ℤ}, r ≠ [] →
      (horizProfileWord r).length = (r.map Int.natAbs).sum + (r.length - 1)
  | [], h => absurd rfl h
  | [r₀], _ => by simp
  | r₀ :: r₁ :: rs, _ => by
    have ih := length_horizProfileWord (r := r₁ :: rs) (List.cons_ne_nil _ _)
    simp only [horizProfileWord_cons_cons, List.length_append, length_genPowWord,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    change r₀.natAbs + 1 + (horizProfileWord (r₁ :: rs)).length =
      r₀.natAbs + (r₁.natAbs + (rs.map Int.natAbs).sum) + (rs.length + 1)
    omega

/-- `horizProfileWord r` contains zero inverse horizontal letters `(.a, false)`. -/
theorem a_false_notMem_horizProfileWord :
    ∀ r : List ℤ, (.a, false) ∉ horizProfileWord r
  | [] => by simp
  | [r₀] => by
    rw [horizProfileWord_singleton, genPowWord_def]
    split_ifs <;> simp
  | r₀ :: r₁ :: rs => by
    have ih := a_false_notMem_horizProfileWord (r₁ :: rs)
    rw [horizProfileWord_cons_cons]
    simp only [List.mem_append, List.mem_singleton, ih, or_false]
    rw [genPowWord_def]; split_ifs <;> simp

/-- Every letter in `horizProfileWord r` with generator `.a` has sign `true`. -/
theorem snd_eq_true_of_mem_horizProfileWord {r : List ℤ} {c : Gen × Bool}
    (hc : c ∈ horizProfileWord r) (ha : c.1 = .a) : c.2 = true := by
  rcases c with ⟨_ | _, _ | _⟩
  · exact absurd hc (a_false_notMem_horizProfileWord r)
  · rfl
  · cases ha
  · cases ha

/-- Count of `(.a, true)` in `horizProfileWord r` equals `r.length - 1`. -/
@[simp, grind =] theorem count_a_true_horizProfileWord :
    ∀ r : List ℤ, (horizProfileWord r).count (.a, true) = r.length - 1
  | [] => rfl
  | [r₀] => by
    have hnot : (.a, true) ∉ genPowWord .b r₀ := by
      rw [genPowWord_def]; split_ifs <;> simp
    simp [List.count_eq_zero_of_not_mem hnot]
  | r₀ :: r₁ :: rs => by
    have hnot : (.a, true) ∉ genPowWord .b r₀ := by
      rw [genPowWord_def]; split_ifs <;> simp
    have ih := count_a_true_horizProfileWord (r₁ :: rs)
    rw [horizProfileWord_cons_cons, List.count_append, List.count_append,
      List.count_eq_zero_of_not_mem hnot, List.count_singleton_self, ih]
    simp only [List.length_cons]
    omega

/-- Every horizontal profile word `horizProfileWord r` is freely reduced in `F(Gen)`, without any
sign restrictions on the integer entries of `r`. -/
theorem isReduced_horizProfileWord (r : List ℤ) : FreeGroup.IsReduced (horizProfileWord r) := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  induction r with
  | nil => rfl
  | cons r₀ rs ih =>
    rcases rs with _ | ⟨r₁, tl⟩
    · rw [horizProfileWord_singleton, genPowWord_def]
      split_ifs <;> exact FreeGroup.reduce_replicate _ _
    · rw [horizProfileWord_cons_cons, List.append_assoc]
      have hred_tail : FreeGroup.reduce ([(.a, true)] ++ horizProfileWord (r₁ :: tl)) =
          [(.a, true)] ++ horizProfileWord (r₁ :: tl) := by
        rw [List.singleton_append, FreeGroup.reduce.cons, ih]
        cases hhd : horizProfileWord (r₁ :: tl) with
        | nil => rfl
        | cons hd tl' =>
          have hne : ¬ (Gen.a = hd.1 ∧ true = !hd.2) := by
            rintro ⟨ha_eq, hbool⟩
            have hmem : hd ∈ horizProfileWord (r₁ :: tl) := by rw [hhd]; exact List.mem_cons_self
            rcases hd with ⟨g, b⟩
            dsimp only at ha_eq hbool
            subst ha_eq
            have hb_false : b = false := by revert hbool; cases b <;> simp
            subst hb_false
            exact a_false_notMem_horizProfileWord (r₁ :: tl) hmem
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hred_b : ∀ (k : ℕ) (sb : Bool),
          FreeGroup.reduce (List.replicate k (.b, sb) ++ [(.a, true)] ++
            horizProfileWord (r₁ :: tl)) =
            List.replicate k (.b, sb) ++ [(.a, true)] ++ horizProfileWord (r₁ :: tl) := by
        intro k sb
        induction k with
        | zero => simpa using hred_tail
        | succ k ihk =>
          rw [List.replicate_succ, List.cons_append, List.cons_append, FreeGroup.reduce.cons]
          have ihk' : FreeGroup.reduce (List.replicate k (.b, sb) ++ [(.a, true)] ++
              horizProfileWord (r₁ :: tl)) =
              List.replicate k (.b, sb) ++ [(.a, true)] ++ horizProfileWord (r₁ :: tl) := ihk
          rw [ihk']
          cases k with
          | zero => simp
          | succ k => simp [List.replicate_succ]
      rw [genPowWord_def]
      split_ifs <;> simpa [List.append_assoc] using hred_b _ _

/-- Normal-form coordinates of `ckEval (horizProfileWord r)` for any nonempty `r : List ℤ`. -/
theorem ckNormalFormEquiv_ckEval_horizProfileWord :
    ∀ {r : List ℤ}, r ≠ [] →
      ckNormalFormEquiv (ckEval (horizProfileWord r)) =
        ⟨oddIndexSum r, evenIndexSum r - oddIndexSum r, (r.length : ℤ) - 1⟩
  | [], h => absurd rfl h
  | [r₀], _ => by simp
  | r₀ :: r₁ :: rs, _ => by
    have ih := ckNormalFormEquiv_ckEval_horizProfileWord (r := r₁ :: rs) (List.cons_ne_nil _ _)
    have hca : ckEval [(.a, true)] = ckA := ckEval_singleton (.a, true)
    rw [horizProfileWord_cons_cons, ckEval_append, ckEval_append, ckEval_genPowWord_b,
      hca, map_mul, map_mul, ckNormalFormEquiv_ckB_zpow,
      ckNormalFormEquiv_ckA, ih]
    have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
    have hodd1 : ¬ Even (1 : ℤ) := by decide
    ext
    · simp only [CKNormalForm.mul_k_eq_ite, CKNormalForm.mul_n, hev0, hodd1,
        ↓reduceIte, add_zero, zero_add, evenIndexSum_cons, oddIndexSum_cons]
      ring
    · simp only [CKNormalForm.mul_m, CKNormalForm.mul_n, hev0, hodd1, ↓reduceIte, add_zero,
        zero_add, evenIndexSum_cons, oddIndexSum_cons]
      ring
    · simp only [CKNormalForm.mul_n, zero_add, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      ring

private lemma genPowWord_injective (g : Gen) : Function.Injective (genPowWord g) := by
  intro x y hxy
  have hlen : x.natAbs = y.natAbs := by
    have := congrArg List.length hxy; simpa using this
  by_cases hx0 : x = 0
  · subst hx0; simp only [Int.natAbs_zero] at hlen; exact (Int.natAbs_eq_zero.mp hlen.symm).symm
  · have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
    rw [genPowWord_def, genPowWord_def] at hxy
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · omega
    · simp only [hx, hy, ↓reduceIte] at hxy
      have hmem : (g, true) ∈ List.replicate y.natAbs (g, false) := by
        rw [← hxy]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      simp at hmem
    · simp only [hx, hy, ↓reduceIte] at hxy
      have hmem : (g, false) ∈ List.replicate y.natAbs (g, true) := by
        rw [← hxy]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      simp at hmem
    · omega

private lemma append_a_eq_append_a_of_b_words {u₁ u₂ v₁ v₂ : List (Gen × Bool)}
    (hu₁ : (.a, true) ∉ u₁) (hu₂ : (.a, true) ∉ u₂)
    (heq : u₁ ++ [(.a, true)] ++ v₁ = u₂ ++ [(.a, true)] ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simpa using heq
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hu₂
  | cons x xs ih =>
    cases u₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) hu₁
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htl⟩ := heq
      obtain ⟨hxs, hv⟩ := ih (fun h ↦ hu₁ (List.mem_cons_of_mem _ h))
        (fun h ↦ hu₂ (List.mem_cons_of_mem _ h)) htl
      exact ⟨congrArg (x :: ·) hxs, hv⟩

/-- `horizProfileWord` is injective on nonempty integer lists (`r ≠ []`). -/
theorem horizProfileWord_injective {r₁ r₂ : List ℤ} (hr₁ : r₁ ≠ []) (hr₂ : r₂ ≠ [])
    (heq : horizProfileWord r₁ = horizProfileWord r₂) : r₁ = r₂ := by
  induction r₁ generalizing r₂ with
  | nil => exact absurd rfl hr₁
  | cons x₁ tl₁ ih =>
    rcases r₂ with _ | ⟨x₂, tl₂⟩
    · exact absurd rfl hr₂
    rcases tl₁ with _ | ⟨y₁, rs₁⟩ <;> rcases tl₂ with _ | ⟨y₂, rs₂⟩
    · simp only [horizProfileWord_singleton] at heq
      exact congrArg (· :: []) (genPowWord_injective .b heq)
    · have hc := congrArg (List.count (.a, true)) heq
      have hnot : (.a, true) ∉ genPowWord .b x₁ := by rw [genPowWord_def]; split_ifs <;> simp
      have hc0 : (genPowWord .b x₁).count (.a, true) = 0 := List.count_eq_zero_of_not_mem hnot
      have hnot2 : (.a, true) ∉ genPowWord .b x₂ := by rw [genPowWord_def]; split_ifs <;> simp
      rw [horizProfileWord_singleton, horizProfileWord_cons_cons, List.count_append,
        List.count_append, hc0, List.count_eq_zero_of_not_mem hnot2, List.count_singleton_self,
        count_a_true_horizProfileWord] at hc
      omega
    · have hc := congrArg (List.count (.a, true)) heq
      have hnot : (.a, true) ∉ genPowWord .b x₂ := by rw [genPowWord_def]; split_ifs <;> simp
      have hc0 : (genPowWord .b x₂).count (.a, true) = 0 := List.count_eq_zero_of_not_mem hnot
      have hnot1 : (.a, true) ∉ genPowWord .b x₁ := by rw [genPowWord_def]; split_ifs <;> simp
      rw [horizProfileWord_singleton, horizProfileWord_cons_cons, List.count_append,
        List.count_append, hc0, List.count_eq_zero_of_not_mem hnot1, List.count_singleton_self,
        count_a_true_horizProfileWord] at hc
      omega
    · rw [horizProfileWord_cons_cons, horizProfileWord_cons_cons] at heq
      have hnot₁ : (.a, true) ∉ genPowWord .b x₁ := by rw [genPowWord_def]; split_ifs <;> simp
      have hnot₂ : (.a, true) ∉ genPowWord .b x₂ := by rw [genPowWord_def]; split_ifs <;> simp
      obtain ⟨hb, hrest⟩ := append_a_eq_append_a_of_b_words hnot₁ hnot₂ heq
      rw [genPowWord_injective .b hb,
        ih (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hrest]

/-- The standard profile `[k + m, k, 0, ..., 0]` of length `n.natAbs + 1` maps under
`horizProfileWord` to `b^{k+m} a b^k a^{n-1}` whenever `1 ≤ n`. -/
theorem horizProfileWord_stdProfile (k m : ℤ) {n : ℤ} (hn : 1 ≤ n) :
    horizProfileWord ((k + m) :: k :: List.replicate (n.natAbs - 1) 0) =
      genPowWord .b (k + m) ++ [(.a, true)] ++ genPowWord .b k ++ genPowWord .a (n - 1) := by
  have hzeros : ∀ d : ℕ, horizProfileWord (0 :: List.replicate d 0) =
      List.replicate d (.a, true) := by
    intro d
    induction d with
    | zero => simp [genPowWord_def]
    | succ d ih =>
      rw [List.replicate_succ, horizProfileWord_cons_cons, ih,
        show genPowWord .b 0 = [] by simp [genPowWord_def], List.nil_append,
        List.singleton_append, ← List.replicate_succ]
  have hrep : genPowWord .a (n - 1) = List.replicate (n.natAbs - 1) (.a, true) := by
    have hn' : 0 ≤ n - 1 := by omega
    have hna : (n - 1).natAbs = n.natAbs - 1 := by omega
    rw [genPowWord_def, ite_eq_left_iff.mpr (fun h ↦ (h hn').elim), hna]
  rw [hrep]
  cases hd : n.natAbs - 1 with
  | zero => simp [List.append_assoc]
  | succ d =>
    rw [List.replicate_succ, horizProfileWord_cons_cons, horizProfileWord_cons_cons, hzeros d]
    simp [List.replicate_succ, List.append_assoc]

lemma split_b_only_word {w : List (Gen × Bool)} (hnoA : ∀ x ∈ w, x.1 = .b)
    (hred : FreeGroup.IsReduced w) :
    ∃ z : ℤ, w = genPowWord .b z ∧ z.natAbs = w.length ∧
      (∀ sb : Bool, (.b, sb) ∈ w → (0 < z ↔ sb = true) ∧ (z < 0 ↔ sb = false)) := by
  induction w with
  | nil =>
    exact ⟨0, by simp [genPowWord_def], by simp, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    rcases x with ⟨g, sb⟩
    have hg : g = .b := hnoA (g, sb) List.mem_cons_self
    subst hg
    have hred_xs : FreeGroup.IsReduced xs := by
      rw [FreeGroup.isReduced_iff_not_step] at hred ⊢
      intro u hstep
      exact hred ((.b, sb) :: u) (FreeGroup.Red.Step.cons hstep)
    obtain ⟨z₀, hxs_eq, hz₀_len, hz₀_sign⟩ :=
      ih (fun y hy ↦ hnoA y (List.mem_cons_of_mem _ hy)) hred_xs
    cases sb
    · have hno_true : (.b, true) ∉ xs := by
        intro hmem
        rcases xs with _ | ⟨y, tl⟩
        · simp at hmem
        · cases hmem with
          | head =>
            have hstep : FreeGroup.Red.Step ([] ++ (.b, false) :: (.b, !false) :: tl) ([] ++ tl) :=
              FreeGroup.Red.Step.not
            exact FreeGroup.isReduced_iff_not_step.mp hred tl hstep
          | tail _ htl =>
            have hz := (hz₀_sign true (List.mem_cons_of_mem _ htl)).1.mpr rfl
            have h1 : y = (.b, true) := by
              have hy_mem : y ∈ genPowWord .b z₀ := by rw [← hxs_eq]; exact List.mem_cons_self
              rw [genPowWord_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hy_mem
              exact (List.mem_replicate.mp hy_mem).2
            subst h1
            have hstep : FreeGroup.Red.Step ([] ++ (.b, false) :: (.b, !false) :: tl) ([] ++ tl) :=
              FreeGroup.Red.Step.not
            exact FreeGroup.isReduced_iff_not_step.mp hred tl hstep
      have hz₀_le : z₀ ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hmem : (.b, true) ∈ xs := by
          rw [hxs_eq, genPowWord_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
          exact List.mem_replicate.mpr ⟨by omega, rfl⟩
        exact hno_true hmem
      refine ⟨z₀ - 1, ?_, by simp; omega, ?_⟩
      · have hnot1 : ¬ (0 ≤ z₀ - 1) := by omega
        rw [hxs_eq, genPowWord_def, genPowWord_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
        by_cases hz0 : z₀ = 0
        · subst hz0; simp
        · have hnot0 : ¬ (0 ≤ z₀) := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
            show (z₀ - 1).natAbs = z₀.natAbs + 1 by omega, List.replicate_succ]
      · intro s hs
        rcases List.mem_cons.mp hs with hhead | htail
        · injection hhead with _ hs_eq; subst hs_eq
          exact ⟨⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by decide)⟩,
            ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩⟩
        · cases s
          · exact ⟨⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by decide)⟩,
              ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩⟩
          · exact absurd htail hno_true
    · have hno_false : (.b, false) ∉ xs := by
        intro hmem
        rcases xs with _ | ⟨y, tl⟩
        · simp at hmem
        · cases hmem with
          | head =>
            have hstep : FreeGroup.Red.Step ([] ++ (.b, true) :: (.b, !true) :: tl) ([] ++ tl) :=
              FreeGroup.Red.Step.not
            exact FreeGroup.isReduced_iff_not_step.mp hred tl hstep
          | tail _ htl =>
            have hz := (hz₀_sign false (List.mem_cons_of_mem _ htl)).2.mpr rfl
            have hy_mem : y ∈ genPowWord .b z₀ := by rw [← hxs_eq]; exact List.mem_cons_self
            rw [genPowWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hy_mem
            have h1 : y = (.b, false) := (List.mem_replicate.mp hy_mem).2
            subst h1
            have hstep : FreeGroup.Red.Step ([] ++ (.b, true) :: (.b, !true) :: tl) ([] ++ tl) :=
              FreeGroup.Red.Step.not
            exact FreeGroup.isReduced_iff_not_step.mp hred tl hstep
      have hz₀_ge : 0 ≤ z₀ := by
        by_contra hneg; push Not at hneg
        have hmem : (.b, false) ∈ xs := by
          rw [hxs_eq, genPowWord_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          exact List.mem_replicate.mpr ⟨by omega, rfl⟩
        exact hno_false hmem
      refine ⟨z₀ + 1, ?_, by simp; omega, ?_⟩
      · have hge1 : 0 ≤ z₀ + 1 := by omega
        rw [hxs_eq, genPowWord_def, ite_eq_left_iff.mpr fun h ↦ absurd hz₀_ge h,
          genPowWord_def, ite_eq_left_iff.mpr fun h ↦ absurd hge1 h,
          show (z₀ + 1).natAbs = z₀.natAbs + 1 by omega, List.replicate_succ]
      · intro s hs
        rcases List.mem_cons.mp hs with hhead | htail
        · injection hhead with _ hs_eq; subst hs_eq
          exact ⟨⟨fun _ ↦ rfl, fun _ ↦ by omega⟩,
            ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by decide)⟩⟩
        · cases s
          · exact absurd htail hno_false
          · exact ⟨⟨fun _ ↦ rfl, fun _ ↦ by omega⟩,
              ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by decide)⟩⟩

private lemma exists_horizProfileWord_of_no_a_false :
    ∀ (c : ℕ) (w : List (Gen × Bool)),
      w.count (.a, true) = c →
      (.a, false) ∉ w →
      FreeGroup.IsReduced w →
      ∃ r : List ℤ, r.length = c + 1 ∧ w = horizProfileWord r
  | 0, w, hc, hnoF, hred => by
    have hnoA : ∀ x ∈ w, x.1 = .b := by
      intro ⟨g, s⟩ hx
      cases g
      · cases s
        · exact absurd hx hnoF
        · have hpos : 0 < w.count (.a, true) := List.count_pos_iff.mpr hx
          omega
      · rfl
    obtain ⟨z, rfl, _, _⟩ := split_b_only_word hnoA hred
    exact ⟨[z], rfl, rfl⟩
  | c + 1, w, hc, hnoF, hred => by
    have hmemA : (.a, true) ∈ w := List.count_pos_iff.mp (by omega)
    obtain ⟨u, v, rfl, hu_noA⟩ : ∃ u v, w = u ++ (.a, true) :: v ∧ (.a, true) ∉ u := by
      clear hc hnoF hred
      induction w with
      | nil => simp at hmemA
      | cons x xs ih =>
        by_cases hx : x = (.a, true)
        · subst hx; exact ⟨[], xs, rfl, by simp⟩
        · have hmem_xs : (.a, true) ∈ xs := (List.mem_cons.mp hmemA).resolve_left (Ne.symm hx)
          obtain ⟨u, v, rfl, hu⟩ := ih hmem_xs
          exact ⟨x :: u, v, rfl, fun h ↦ (List.mem_cons.mp h).elim (fun h' ↦ hx h'.symm) hu⟩
    have hu_b : ∀ x ∈ u, x.1 = .b := by
      intro ⟨g, s⟩ hx
      cases g
      · cases s
        · exact absurd (List.mem_append_left _ hx) hnoF
        · exact absurd hx hu_noA
      · rfl
    have hred_u : FreeGroup.IsReduced u := by
      rw [FreeGroup.isReduced_iff_not_step] at hred ⊢
      intro u' hs
      exact hred (u' ++ (.a, true) :: v) (FreeGroup.Red.Step.append_right hs)
    have hred_v : FreeGroup.IsReduced v := by
      rw [FreeGroup.isReduced_iff_not_step] at hred ⊢
      intro v' hs
      exact hred (u ++ (.a, true) :: v')
        (FreeGroup.Red.Step.append_left (FreeGroup.Red.Step.cons hs))
    obtain ⟨r₀, rfl, _, _⟩ := split_b_only_word hu_b hred_u
    have hv_count : v.count (.a, true) = c := by
      rw [List.count_append, List.count_eq_zero_of_not_mem hu_noA, List.count_cons_self] at hc
      omega
    have hv_noF : (.a, false) ∉ v := fun h ↦
      hnoF (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    obtain ⟨rs, hrs_len, rfl⟩ := exists_horizProfileWord_of_no_a_false c v hv_count hv_noF hred_v
    have hrs_ne : rs ≠ [] := by intro h; simp [h] at hrs_len
    refine ⟨r₀ :: rs, by simp [hrs_len], ?_⟩
    rw [horizProfileWord_cons_of_ne_nil r₀ hrs_ne, List.append_assoc, List.singleton_append]

private lemma sum_natAbs_eq_even_add_odd :
    ∀ r : List ℤ,
      ((r.map Int.natAbs).sum : ℤ) =
        evenIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) +
          oddIndexSum (r.map (fun x ↦ (x.natAbs : ℤ)))
  | [] => rfl
  | [r₀] => by simp
  | r₀ :: r₁ :: rs => by
    have ih := sum_natAbs_eq_even_add_odd (r₁ :: rs)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, evenIndexSum_cons, oddIndexSum_cons]
      at ih ⊢
    omega

private lemma natAbs_evenIndexSum_le :
    ∀ L : List ℤ, ((evenIndexSum L).natAbs : ℤ) ≤ evenIndexSum (L.map (fun x ↦ (x.natAbs : ℤ)))
  | [] => by simp
  | [a] => by simp
  | a :: b :: tl => by
    have ih := natAbs_evenIndexSum_le tl
    simp only [List.map_cons, evenIndexSum]
    have htri : ((a + evenIndexSum tl).natAbs : ℤ) ≤
        (a.natAbs : ℤ) + ((evenIndexSum tl).natAbs : ℤ) := by
      exact_mod_cast Int.natAbs_add_le a (evenIndexSum tl)
    have ha : (a.natAbs : ℤ) = (Int.natAbs a : ℤ) := rfl
    omega

private lemma sign_and_sum_of_abs_sum_eq_even :
    ∀ {r : List ℤ},
      evenIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) = (evenIndexSum r).natAbs →
      (∀ i : ℕ, (h : 2 * i < r.length) →
        (0 ≤ evenIndexSum r → 0 ≤ r[2 * i]) ∧ (evenIndexSum r ≤ 0 → r[2 * i] ≤ 0))
  | [], _ => fun i h ↦ by simp at h
  | [r₀], _ => fun i h ↦ by
    have hi : i = 0 := by simp at h; omega
    subst hi; simp
  | r₀ :: r₁ :: rs, heq => by
    simp only [List.map_cons, evenIndexSum] at heq
    have htri : (r₀ + evenIndexSum rs).natAbs ≤ r₀.natAbs + (evenIndexSum rs).natAbs :=
      Int.natAbs_add_le r₀ (evenIndexSum rs)
    have hge := natAbs_evenIndexSum_le rs
    have hrs_eq : evenIndexSum (rs.map (fun x ↦ (x.natAbs : ℤ))) = (evenIndexSum rs).natAbs := by
      have htz : ((r₀ + evenIndexSum rs).natAbs : ℤ) ≤
          (r₀.natAbs : ℤ) + ((evenIndexSum rs).natAbs : ℤ) := by exact_mod_cast htri
      omega
    have ih := sign_and_sum_of_abs_sum_eq_even hrs_eq
    intro i hi
    have hsum_abs : (r₀ + evenIndexSum rs).natAbs = r₀.natAbs + (evenIndexSum rs).natAbs := by
      have htz : ((r₀ + evenIndexSum rs).natAbs : ℤ) ≤
          (r₀.natAbs : ℤ) + ((evenIndexSum rs).natAbs : ℤ) := by exact_mod_cast htri
      omega
    have hsgn0 : (0 ≤ r₀ + evenIndexSum rs → 0 ≤ r₀ ∧ 0 ≤ evenIndexSum rs) ∧
        (r₀ + evenIndexSum rs ≤ 0 → r₀ ≤ 0 ∧ evenIndexSum rs ≤ 0) := by
      have h_lt : ∀ x y : ℤ, (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y) →
          (x + y).natAbs < x.natAbs + y.natAbs := fun x y h ↦ by
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          [rw [← Int.ofNat_lt, Nat.cast_add]; rw [← Int.ofNat_lt, Nat.cast_add]] <;>
          omega
      refine ⟨fun hsum ↦ ⟨?_, ?_⟩, fun hsum ↦ ⟨?_, ?_⟩⟩ <;> by_contra hbad
      · have h1 := h_lt r₀ (evenIndexSum rs) (Or.inr ⟨by omega, by omega⟩); omega
      · have h1 := h_lt r₀ (evenIndexSum rs) (Or.inl ⟨by omega, by omega⟩); omega
      · have h1 := h_lt r₀ (evenIndexSum rs) (Or.inl ⟨by omega, by omega⟩); omega
      · have h1 := h_lt r₀ (evenIndexSum rs) (Or.inr ⟨by omega, by omega⟩); omega
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.getElem_cons_zero]
      exact ⟨fun hsum ↦ (hsgn0.1 hsum).1, fun hsum ↦ (hsgn0.2 hsum).1⟩
    | succ i' =>
      have hi' : 2 * i' < rs.length := by simp at hi; omega
      have hget : (r₀ :: r₁ :: rs)[2 * (i' + 1)] = rs[2 * i'] := by
        change (r₀ :: r₁ :: rs)[2 * i' + 2] = rs[2 * i']; rfl
      rw [hget]
      obtain ⟨ih_pos, ih_neg⟩ := ih i' hi'
      exact ⟨fun hsum ↦ ih_pos (hsgn0.1 hsum).2, fun hsum ↦ ih_neg (hsgn0.2 hsum).2⟩

/-- Every geodesic signed word `w` representing `(k, m, n)` with `1 ≤ n` has exact length
`(k + m).natAbs + k.natAbs + n.natAbs`, contains zero `(.a, false)` letters and `n.natAbs` letters
`(.a, true)`, and decomposes uniquely as `horizProfileWord r` with `r.length = n.natAbs + 1`, where
even-indexed entries have the sign of `k + m` with sum `k + m` (and `∑ |r_{2i}| = |k + m|`) and
odd-indexed entries have the sign of `k` with sum `k` (and `∑ |r_{2i+1}| = |k|`). -/
theorem existsUnique_horizProfileWord_of_isGeodesic (k m : ℤ) {n : ℤ} (hn : 1 ≤ n)
    {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (heval : ckEval w = ckNormalFormEquiv.symm ⟨k, m, n⟩) :
    w.length = (k + m).natAbs + k.natAbs + n.natAbs ∧
      (.a, false) ∉ w ∧
      w.count (.a, true) = n.natAbs ∧
      ∃! r : List ℤ, r.length = n.natAbs + 1 ∧ w = horizProfileWord r ∧
        evenIndexSum r = k + m ∧ oddIndexSum r = k ∧
        evenIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) = (k + m).natAbs ∧
        oddIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) = k.natAbs ∧
        (∀ i : ℕ, (h : 2 * i < r.length) →
          (0 ≤ k + m → 0 ≤ r[2 * i]) ∧ (k + m ≤ 0 → r[2 * i] ≤ 0)) ∧
        (∀ i : ℕ, (h : 2 * i + 1 < r.length) →
          (0 ≤ k → 0 ≤ r[2 * i + 1]) ∧ (k ≤ 0 → r[2 * i + 1] ≤ 0)) := by
  have hw_len : w.length = (k + m).natAbs + k.natAbs + n.natAbs := by
    rw [← (ckGenerators_isGeodesic_iff w).mp hw, heval, wordLength_ckSymmGenSet_eq,
      ckNormalFormEquiv.apply_symm_apply, ckWordLengthFormula_of_n_ne_zero k m (by omega)]
  have hpar := (ckGenerators_isGeodesic_iff_parityDecomposition w).mp hw
  rw [heval, ckNormalFormEquiv.apply_symm_apply] at hpar
  have hn0 : n ≠ 0 := by omega
  have hdec : decide (0 ≤ n) = true := decide_eq_true (by omega)
  dsimp only at hpar
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hdec] at hpar
  have hhoriz : horizLetters w = List.replicate n.natAbs true := hpar.2.2
  have hno_afalse : (.a, false) ∉ w := by
    intro hmem
    have hfalse_in : false ∈ horizLetters w := by
      clear hw hw_len heval hpar hhoriz
      induction w with
      | nil => simp at hmem
      | cons x xs ih =>
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact List.mem_cons_self
        · rcases x with ⟨_ | _, sa⟩
          · exact List.mem_cons_of_mem sa (ih htl)
          · exact ih htl
    rw [hhoriz] at hfalse_in
    exact Bool.false_ne_true (List.eq_of_mem_replicate hfalse_in)
  have hcount_a : w.count (.a, true) = n.natAbs := by
    have hcount_eq : w.count (.a, true) = (horizLetters w).length := by
      clear hw hw_len heval hpar hhoriz
      induction w with
      | nil => rfl
      | cons x xs ih =>
        have hxs_no : (.a, false) ∉ xs := fun h ↦ hno_afalse (List.mem_cons_of_mem _ h)
        rcases x with ⟨_ | _, _ | _⟩
        · exact absurd List.mem_cons_self hno_afalse
        · change ((.a, true) :: xs).count (.a, true) = (true :: horizLetters xs).length
          simp [ih hxs_no]
        · change ((.b, false) :: xs).count (.a, true) = (horizLetters xs).length
          simp [ih hxs_no]
        · change ((.b, true) :: xs).count (.a, true) = (horizLetters xs).length
          simp [ih hxs_no]
    rw [hcount_eq, hhoriz, List.length_replicate]
  obtain ⟨r, hr_len, hr_eq⟩ :=
    exists_horizProfileWord_of_no_a_false n.natAbs w hcount_a hno_afalse
      (isReduced_of_isGeodesic hw)
  have hr_ne : r ≠ [] := by intro h; simp [h] at hr_len
  have hnf := ckNormalFormEquiv_ckEval_horizProfileWord hr_ne
  rw [← hr_eq, heval, ckNormalFormEquiv.apply_symm_apply] at hnf
  have hodd_sum : oddIndexSum r = k := (congrArg CKNormalForm.k hnf).symm
  have heven_sum : evenIndexSum r = k + m := by
    have hm_eq := congrArg CKNormalForm.m hnf
    simp only at hm_eq; omega
  have hlen_prof := length_horizProfileWord hr_ne
  rw [← hr_eq, hw_len, hr_len] at hlen_prof
  have hsum_abs : (r.map Int.natAbs).sum = (k + m).natAbs + k.natAbs := by omega
  have hsplit_abs := sum_natAbs_eq_even_add_odd r
  have hev_ge : ((k + m).natAbs : ℤ) ≤ evenIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) := by
    rw [← heven_sum]; exact natAbs_evenIndexSum_le r
  have hodd_ge : (k.natAbs : ℤ) ≤ oddIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) := by
    rw [← hodd_sum]
    rcases r with _ | ⟨a, tl⟩
    · simp
    · simp only [List.map_cons, oddIndexSum_cons]; exact natAbs_evenIndexSum_le tl
  have hev_abs : evenIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) = (k + m).natAbs := by omega
  have hodd_abs : oddIndexSum (r.map (fun x ↦ (x.natAbs : ℤ))) = k.natAbs := by omega
  have hev_signs : ∀ i : ℕ, (h : 2 * i < r.length) →
      (0 ≤ k + m → 0 ≤ r[2 * i]) ∧ (k + m ≤ 0 → r[2 * i] ≤ 0) := by
    have hs := sign_and_sum_of_abs_sum_eq_even (r := r) (by rw [hev_abs, heven_sum])
    simpa [heven_sum] using hs
  have hodd_signs : ∀ i : ℕ, (h : 2 * i + 1 < r.length) →
      (0 ≤ k → 0 ≤ r[2 * i + 1]) ∧ (k ≤ 0 → r[2 * i + 1] ≤ 0) := by
    rcases r with _ | ⟨r₀, tl⟩
    · exact absurd rfl hr_ne
    · have htl_abs : evenIndexSum (tl.map (fun x ↦ (x.natAbs : ℤ))) = (evenIndexSum tl).natAbs := by
        simp only [List.map_cons, oddIndexSum_cons] at hodd_abs hodd_sum
        rw [hodd_abs, hodd_sum]
      have hs := sign_and_sum_of_abs_sum_eq_even htl_abs
      simp only [oddIndexSum_cons] at hodd_sum
      intro i hi
      have hi' : 2 * i < tl.length := by simp at hi; omega
      simpa [hodd_sum] using hs i hi'
  refine ⟨hw_len, hno_afalse, hcount_a, ⟨r, ⟨hr_len, hr_eq, heven_sum, hodd_sum, hev_abs,
    hodd_abs, hev_signs, hodd_signs⟩, ?_⟩⟩
  rintro r' ⟨hr'_len, hr'_eq, _⟩
  have hr'_ne : r' ≠ [] := by intro h; simp [h] at hr'_len
  exact horizProfileWord_injective hr'_ne hr_ne (hr'_eq.symm.trans hr_eq)

end Papers.arxiv_2204_07383

end
