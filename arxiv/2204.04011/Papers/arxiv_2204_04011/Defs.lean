module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Meta-Fibonacci Recurrences (`arXiv:2204.04011`)

This module introduces the foundational sequence definitions and recurrence APIs for
Bartosz Sobolewski and Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*
(`arXiv:2204.04011`, DOI `10.4064/aa220613-19-1`, *Acta Arithmetica*, 2023), all inside
`namespace Papers.arxiv_2204_04011`.

## Main declarations

- `Papers.arxiv_2204_04011.metaH`: the meta-Fibonacci sequence `h_{a,b} : ℤ → ℕ` with
  `h_{a,b}(n) = a` for `n ≤ 0`, `h_{a,b}(1) = b`, and
  `h_{a,b}(n) = h_{a,b}(n - h_{a,b}(n - 1)) + h_{a,b}(n - 2)` for `n > 1` (for `a, b ≥ 1`),
  along with positivity and exact recurrence lemmas.
- `Papers.arxiv_2204_04011.metaG`: the variant `g_{a,b} : ℤ → ℕ` with `g_{a,b}(n) = 0` for
  `n < 0`, `g_{a,b}(0) = a`, `g_{a,b}(1) = b`, and the same recurrence for `n > 1`.
- `Papers.arxiv_2204_04011.metaUV` and `Papers.arxiv_2204_04011.metaUVLeZero`: general
  `(u, v)` meta-Fibonacci recurrences `f(n) = f(n - f(n - u)) + f(n - v)` for Sections 1 and 7.
- `Papers.arxiv_2204_04011.ptmF`: the Prouhet–Thue–Morse weighted sum `F(k, n)` of Section 3.
- `Papers.arxiv_2204_04011.rSeq` and `Papers.arxiv_2204_04011.rMod2`: the parity sequence
  `r(n) = h_{1,1}(n) mod 2` valued in `ℕ` (`{0, 1}`) and in `ZMod 2`.

## Source correspondence

- Section 1 (`main.tex:96-135`): `metaH`, `metaG`, `metaUV`.
- Section 3 (, `main.tex:252-255`): `ptmF`.
- Section 3 (`main.tex:390-408`): `rSeq`, `rMod2`.
- Section 7 (`main.tex:900-916`): `metaUVLeZero`.

## Formalization notes

None in the definitions themselves (see `Papers/arxiv_2204_04011/README.md#formalization-notes`
for compiled downstream statement discrepancies in Figure 2 and Section 7).
-/

public section

namespace Papers.arxiv_2204_04011

/-! ### The sequence `h_{a,b}` -/

section MetaH

/-- The meta-Fibonacci sequence `h_{a,b} : ℤ → ℕ`, defined by `h_{a,b}(n) = a` for `n ≤ 0`,
`h_{a,b}(1) = b`, and `h_{a,b}(n) = h_{a,b}(n - max 1 (h_{a,b}(n - 1))) + h_{a,b}(n - 2)` for
`n > 1`. Whenever `a ≥ 1` and `b ≥ 1`, we prove `h_{a,b}(n) ≥ 1` for all `n : ℤ`, so the
`max 1` guard disappears (`metaH_rec`). -/
def metaH (a b : ℕ) (n : ℤ) : ℕ :=
  if n ≤ 0 then a
  else if n = 1 then b
  else
    metaH a b (n - (max 1 (metaH a b (n - 1)) : ℕ)) + metaH a b (n - 2)
termination_by n.toNat
decreasing_by
  all_goals (try simp only [max_def])
  all_goals (try split_ifs) <;> omega

/-- Unfolding identity for `metaH`. -/
theorem metaH_def (a b : ℕ) (n : ℤ) :
    metaH a b n =
      if n ≤ 0 then a
      else if n = 1 then b
      else metaH a b (n - max 1 (metaH a b (n - 1))) + metaH a b (n - 2) := by
  rw [metaH]

/-- For `n ≤ 0`, `metaH a b n = a`. -/
@[simp, grind =]
theorem metaH_of_le_zero (a b : ℕ) {n : ℤ} (hn : n ≤ 0) : metaH a b n = a := by
  rw [metaH_def, ite_eq_left hn]

/-- At `n = 0`, `metaH a b 0 = a`. -/
@[grind =]
theorem metaH_zero (a b : ℕ) : metaH a b 0 = a :=
  metaH_of_le_zero a b le_rfl

/-- At `n = 1`, `metaH a b 1 = b`. -/
@[simp, grind =]
theorem metaH_one (a b : ℕ) : metaH a b 1 = b := by
  rw [metaH_def]
  simp

/-- Guarded recurrence for `metaH a b n` when `1 < n`. -/
theorem metaH_gt_one (a b : ℕ) {n : ℤ} (hn : 1 < n) :
    metaH a b n = metaH a b (n - max 1 (metaH a b (n - 1))) + metaH a b (n - 2) := by
  rw [metaH_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Whenever `1 ≤ a` and `1 ≤ b`, `metaH a b n ≥ 1` for every `n : ℤ`. -/
theorem metaH_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℤ) : 1 ≤ metaH a b n := by
  rcases le_or_gt n 0 with hn0 | hn0
  · rw [metaH_of_le_zero a b hn0]
    exact ha
  · have hk : ∀ k : ℕ, 1 ≤ metaH a b (k : ℤ) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | k
        · simpa using ha
        · simpa using hb
        · have hgt : (1 : ℤ) < ((k + 2 : ℕ) : ℤ) := by omega
          rw [metaH_gt_one a b hgt]
          have hsub : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
          rw [hsub]
          have ihk := ih k (by omega)
          omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    exact hk k

/-- Exact meta-Fibonacci recurrence for `metaH a b n` when `1 ≤ a`, `1 ≤ b`, and `1 < n`. -/
theorem metaH_rec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℤ} (hn : 1 < n) :
    metaH a b n = metaH a b (n - metaH a b (n - 1)) + metaH a b (n - 2) := by
  rw [metaH_gt_one a b hn, max_eq_right (metaH_pos ha hb (n - 1))]

/-- Exact recurrence for `metaH a b` at natural index `n + 2` when `1 ≤ a` and `1 ≤ b`. -/
theorem metaH_add_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    metaH a b (n + 2 : ℤ) =
      metaH a b ((n + 2 : ℤ) - metaH a b (n + 1 : ℤ)) + metaH a b (n : ℤ) := by
  have h := metaH_rec ha hb (n := (n + 2 : ℤ)) (by omega)
  have h1 : (n + 2 : ℤ) - 1 = (n + 1 : ℤ) := by omega
  have h2 : (n + 2 : ℤ) - 2 = (n : ℤ) := by omega
  rwa [h1, h2] at h

end MetaH

/-! ### The sequence `g_{a,b}` -/

section MetaG

/-- The variant meta-Fibonacci sequence `g_{a,b} : ℤ → ℕ`, defined by `g_{a,b}(n) = 0` for
`n < 0`, `g_{a,b}(0) = a`, `g_{a,b}(1) = b`, and
`g_{a,b}(n) = g_{a,b}(n - max 1 (g_{a,b}(n - 1))) + g_{a,b}(n - 2)` for `n > 1`. -/
def metaG (a b : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0
  else if n = 0 then a
  else if n = 1 then b
  else
    metaG a b (n - (max 1 (metaG a b (n - 1)) : ℕ)) + metaG a b (n - 2)
termination_by n.toNat
decreasing_by
  all_goals (try simp only [max_def])
  all_goals (try split_ifs) <;> omega

/-- Unfolding identity for `metaG`. -/
theorem metaG_def (a b : ℕ) (n : ℤ) :
    metaG a b n =
      if n < 0 then 0
      else if n = 0 then a
      else if n = 1 then b
      else metaG a b (n - max 1 (metaG a b (n - 1))) + metaG a b (n - 2) := by
  rw [metaG]

/-- For `n < 0`, `metaG a b n = 0`. -/
@[simp, grind =]
theorem metaG_of_neg (a b : ℕ) {n : ℤ} (hn : n < 0) : metaG a b n = 0 := by
  rw [metaG_def, ite_eq_left hn]

/-- At `n = 0`, `metaG a b 0 = a`. -/
@[simp, grind =]
theorem metaG_zero (a b : ℕ) : metaG a b 0 = a := by
  rw [metaG_def]
  simp

/-- At `n = 1`, `metaG a b 1 = b`. -/
@[simp, grind =]
theorem metaG_one (a b : ℕ) : metaG a b 1 = b := by
  rw [metaG_def]
  simp

/-- Guarded recurrence for `metaG a b n` when `1 < n`. -/
theorem metaG_gt_one (a b : ℕ) {n : ℤ} (hn : 1 < n) :
    metaG a b n = metaG a b (n - max 1 (metaG a b (n - 1))) + metaG a b (n - 2) := by
  rw [metaG_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Whenever `1 ≤ a` and `1 ≤ b`, `metaG a b n ≥ 1` for every `0 ≤ n`. -/
theorem metaG_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℤ} (hn : 0 ≤ n) :
    1 ≤ metaG a b n := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using ha
    · simpa using hb
    · rw [metaG_gt_one a b (by omega)]
      have hsub : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
      rw [hsub]
      have ihk := ih k (by omega)
      omega

/-- Exact meta-Fibonacci recurrence for `metaG a b n` when `1 ≤ a`, `1 ≤ b`, and `1 < n`. -/
theorem metaG_rec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℤ} (hn : 1 < n) :
    metaG a b n = metaG a b (n - metaG a b (n - 1)) + metaG a b (n - 2) := by
  rw [metaG_gt_one a b hn, max_eq_right (metaG_pos ha hb (by omega))]

/-- Exact recurrence for `metaG a b` at natural index `n + 2` when `1 ≤ a` and `1 ≤ b`. -/
theorem metaG_add_two {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    metaG a b (n + 2 : ℤ) =
      metaG a b ((n + 2 : ℤ) - metaG a b (n + 1 : ℤ)) + metaG a b (n : ℤ) := by
  have h := metaG_rec ha hb (n := (n + 2 : ℤ)) (by omega)
  have h1 : (n + 2 : ℤ) - 1 = (n + 1 : ℤ) := by omega
  have h2 : (n + 2 : ℤ) - 2 = (n : ℤ) := by omega
  rwa [h1, h2] at h

end MetaG

/-! ### General `(u, v)` meta-Fibonacci recurrences -/

section MetaUV

private def metaUVNat (u v c : ℕ) (init : ℕ → ℕ) (k m : ℕ) : ℕ :=
  if m < max 1 k then init m
  else
    let prevU := if m < max 1 u then c else metaUVNat u v c init k (m - max 1 u)
    let step := max 1 prevU
    let t1 := if m < step then c else metaUVNat u v c init k (m - step)
    let t2 := if m < max 1 v then c else metaUVNat u v c init k (m - max 1 v)
    t1 + t2
termination_by m
decreasing_by
  · have : 1 ≤ max 1 u := le_max_left 1 u
    omega
  · have : 1 ≤ max 1 prevU := le_max_left 1 prevU
    omega
  · have : 1 ≤ max 1 v := le_max_left 1 v
    omega

private lemma metaUVNat_ge (u v c : ℕ) (init : ℕ → ℕ) (k m : ℕ) (hm : max 1 k ≤ m) :
    metaUVNat u v c init k m =
      (let prevU := if m < max 1 u then c else metaUVNat u v c init k (m - max 1 u)
       let step := max 1 prevU
       (if m < step then c else metaUVNat u v c init k (m - step)) +
         (if m < max 1 v then c else metaUVNat u v c init k (m - max 1 v))) := by
  conv_lhs => rw [metaUVNat]
  exact ite_eq_right (Nat.not_lt.mpr hm)

private lemma metaUVNat_lt (u v c : ℕ) (init : ℕ → ℕ) (k m : ℕ) (hm : m < max 1 k) :
    metaUVNat u v c init k m = init m := by
  conv_lhs => rw [metaUVNat]
  exact ite_eq_left hm

/-- General `(u, v)` meta-Fibonacci sequence `f : ℤ → ℕ` with negative-index constant `c`,
initial values `init n` for `0 ≤ n < max 1 k`, and recurrence
`f(n) = f(n - max 1 (f(n - u))) + f(n - v)` for `n ≥ max 1 k` (with `u, v, k ≥ 1` guarded by
`max 1`). -/
def metaUV (u v c : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then c else metaUVNat u v c init k n.toNat

private lemma metaUV_sub_nat (u v c : ℕ) (init : ℕ → ℕ) (k m d : ℕ) :
    metaUV u v c init k ((m : ℤ) - d) =
      if m < d then c else metaUVNat u v c init k (m - d) := by
  by_cases h : m < d
  · have hlt : (m : ℤ) - d < 0 := by omega
    rw [ite_eq_left h, metaUV, ite_eq_left hlt]
  · have hge : ¬ (m : ℤ) - d < 0 := by omega
    have hto : ((m : ℤ) - d).toNat = m - d := by omega
    rw [ite_eq_right h, metaUV, ite_eq_right hge, hto]

/-- Unfolding identity for `metaUV`. -/
theorem metaUV_def (u v c : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) :
    metaUV u v c init k n =
      if n < 0 then c
      else if n < ((max 1 k : ℕ) : ℤ) then init n.toNat
      else
        metaUV u v c init k (n - max 1 (metaUV u v c init k (n - max 1 u))) +
          metaUV u v c init k (n - max 1 v) := by
  by_cases hn0 : n < 0
  · rw [ite_eq_left hn0, metaUV, ite_eq_left hn0]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp hn0)
    rw [ite_eq_right hn0]
    by_cases hmk : (m : ℤ) < ((max 1 k : ℕ) : ℤ)
    · have hm : m < max 1 k := by omega
      rw [ite_eq_left hmk, metaUV, ite_eq_right hn0, Int.toNat_natCast,
        metaUVNat_lt u v c init k m hm]
    · have hm : max 1 k ≤ m := by omega
      rw [ite_eq_right hmk]
      conv_lhs =>
        rw [metaUV, ite_eq_right hn0, Int.toNat_natCast, metaUVNat_ge u v c init k m hm]
      simp only [metaUV_sub_nat]

/-- For `n < 0`, `metaUV u v c init k n = c`. -/
@[simp, grind =]
theorem metaUV_of_neg (u v c : ℕ) (init : ℕ → ℕ) (k : ℕ) {n : ℤ} (hn : n < 0) :
    metaUV u v c init k n = c := by
  rw [metaUV_def, ite_eq_left hn]

/-- For `0 ≤ n < k`, `metaUV u v c init k n = init n.toNat`. -/
@[simp, grind =]
theorem metaUV_of_nonneg_lt (u v c : ℕ) (init : ℕ → ℕ) (k : ℕ) {n : ℤ}
    (hn0 : 0 ≤ n) (hnk : n < (k : ℤ)) :
    metaUV u v c init k n = init n.toNat := by
  have hmax : n < ((max 1 k : ℕ) : ℤ) := lt_of_lt_of_le hnk (by exact_mod_cast le_max_right 1 k)
  rw [metaUV_def, ite_eq_right (by omega), ite_eq_left hmax]

/-- Guarded recurrence for `metaUV u v c init k n` when `1 ≤ k`, `0 ≤ n`, and `(k : ℤ) ≤ n`. -/
theorem metaUV_ge {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (c : ℕ) (init : ℕ → ℕ) {k : ℕ}
    (hk : 1 ≤ k) {n : ℤ} (hn0 : 0 ≤ n) (hnk : (k : ℤ) ≤ n) :
    metaUV u v c init k n =
      metaUV u v c init k (n - max 1 (metaUV u v c init k (n - u))) +
        metaUV u v c init k (n - v) := by
  rw [metaUV_def, ite_eq_right (by omega), max_eq_right hk, max_eq_right hu, max_eq_right hv,
    ite_eq_right (by omega)]

/-- For Section 1 (`v = 1`, `k = u`, positive initial terms `init i` for `i < u`),
`metaUV u 1 c init u n ≥ 1` for every `n ≥ 0`, even when `c = 0`. -/
theorem metaUV_one_pos {u : ℕ} (hu : 1 ≤ u) (c : ℕ) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) {n : ℤ} (hn : 0 ≤ n) :
    1 ≤ metaUV u 1 c init u n := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction m with
  | zero =>
    rw [Int.ofNat_zero, metaUV_of_nonneg_lt u 1 c init u le_rfl (by omega)]
    exact hinit 0 hu
  | succ m ih =>
    by_cases hm : m + 1 < u
    · rw [metaUV_of_nonneg_lt u 1 c init u (by omega) (by omega)]
      simpa using hinit (m + 1) hm
    · rw [metaUV_ge hu le_rfl c init hu (by omega) (by omega)]
      have hsub : ((m + 1 : ℕ) : ℤ) - (1 : ℕ) = (m : ℤ) := by omega
      rw [hsub]
      omega

/-- Exact recurrence for Section 1's `v = 1`, `k = u` family when `n ≥ u` (including `c = 0`). -/
theorem metaUV_one_rec {u : ℕ} (hu : 1 ≤ u) (c : ℕ) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) {n : ℤ} (hn : (u : ℤ) ≤ n) :
    metaUV u 1 c init u n =
      metaUV u 1 c init u (n - metaUV u 1 c init u (n - u)) + metaUV u 1 c init u (n - 1) := by
  rw [metaUV_ge hu le_rfl c init hu (by omega) hn]
  have h1 : 1 ≤ metaUV u 1 c init u (n - u) := metaUV_one_pos hu c init hinit (by omega)
  rw [max_eq_right h1]
  rfl

/-- General `(u, v)` recurrence with `f(n) = a₀` for `n ≤ 0`, `f(n) = init n.toNat` for
`1 ≤ n < k`, and `f(n) = f(n - f(n - u)) + f(n - v)` for `n ≥ k` (Section 7). -/
def metaUVLeZero (u v a₀ : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) : ℕ :=
  metaUV u v a₀ (fun i ↦ if i = 0 then a₀ else init i) k n

/-- Unfolding identity for `metaUVLeZero`. -/
theorem metaUVLeZero_def (u v a₀ : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) :
    metaUVLeZero u v a₀ init k n =
      metaUV u v a₀ (fun i ↦ if i = 0 then a₀ else init i) k n := by
  unfold metaUVLeZero
  rfl

/-- For `n ≤ 0` and `k ≥ 1`, `metaUVLeZero u v a₀ init k n = a₀`. -/
@[simp, grind =]
theorem metaUVLeZero_of_le_zero (u v a₀ : ℕ) (init : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    {n : ℤ} (hn : n ≤ 0) : metaUVLeZero u v a₀ init k n = a₀ := by
  rcases lt_or_eq_of_le hn with hn' | rfl
  · simp [metaUVLeZero_def, hn']
  · rw [metaUVLeZero_def, metaUV_of_nonneg_lt u v a₀ _ k le_rfl (by omega)]
    simp

/-- For `1 ≤ n < k`, `metaUVLeZero u v a₀ init k n = init n.toNat`. -/
@[simp, grind =]
theorem metaUVLeZero_of_one_le_lt (u v a₀ : ℕ) (init : ℕ → ℕ) (k : ℕ)
    {n : ℤ} (hn1 : 1 ≤ n) (hnk : n < (k : ℤ)) :
    metaUVLeZero u v a₀ init k n = init n.toNat := by
  rw [metaUVLeZero_def, metaUV_of_nonneg_lt u v a₀ _ k (by omega) hnk]
  have hne : n.toNat ≠ 0 := by omega
  simp [hne]

/-- Whenever `1 ≤ a₀`, `1 ≤ k`, and `1 ≤ init i` for `1 ≤ i < k`, `metaUVLeZero` is everywhere
positive (`≥ 1`). -/
theorem metaUVLeZero_pos {u v a₀ : ℕ} (ha₀ : 1 ≤ a₀) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (init : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (hinit : ∀ i, 1 ≤ i → i < k → 1 ≤ init i)
    (n : ℤ) : 1 ≤ metaUVLeZero u v a₀ init k n := by
  rcases le_or_gt n 0 with hn | hn
  · rw [metaUVLeZero_of_le_zero u v a₀ init hk hn]
    exact ha₀
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [metaUVLeZero_of_le_zero u v a₀ init hk le_rfl, ha₀]
      · by_cases hmk : m < k
        · rw [metaUVLeZero_of_one_le_lt u v a₀ init k (by omega) (by omega)]
          simpa using hinit m (by omega) hmk
        · rw [metaUVLeZero_def, metaUV_ge hu hv a₀ _ hk (by omega) (by omega)]
          have hmv : (m : ℤ) - (v : ℤ) ≤ 0 ∨ 0 < (m : ℤ) - (v : ℤ) := le_or_gt _ 0
          rcases hmv with hle | hgt
          · have : 1 ≤ metaUVLeZero u v a₀ init k ((m : ℤ) - (v : ℤ)) := by
              rw [metaUVLeZero_of_le_zero u v a₀ init hk hle]
              exact ha₀
            rw [metaUVLeZero_def] at this
            omega
          · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hgt.le
            have hr_lt : r < m := by omega
            have ihr := ih r hr_lt
            rw [← hr, metaUVLeZero_def] at ihr
            omega

/-- Exact recurrence for `metaUVLeZero` when `1 ≤ a₀`, `1 ≤ u, v`, `1 ≤ k`, positive initial
terms, and `(k : ℤ) ≤ n`. -/
theorem metaUVLeZero_rec {u v a₀ : ℕ} (ha₀ : 1 ≤ a₀) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (init : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (hinit : ∀ i, 1 ≤ i → i < k → 1 ≤ init i)
    {n : ℤ} (hn : (k : ℤ) ≤ n) :
    metaUVLeZero u v a₀ init k n =
      metaUVLeZero u v a₀ init k (n - metaUVLeZero u v a₀ init k (n - u)) +
        metaUVLeZero u v a₀ init k (n - v) := by
  rw [metaUVLeZero_def, metaUV_ge hu hv a₀ _ hk (by omega) hn]
  have h1 : 1 ≤ metaUVLeZero u v a₀ init k (n - u) :=
    metaUVLeZero_pos ha₀ hu hv init hk hinit (n - u)
  rw [metaUVLeZero_def] at h1
  rw [max_eq_right h1]
  rfl

end MetaUV

/-! ### Auxiliary sequences for Section 3 (`F(k, n)` and `r(n)`) -/

section PtmAndMod2

/-- The Prouhet–Thue–Morse weighted sum `F(k, n) = ∑_{i=0}^{2^k - 1} t_i h_{1,1}(n - 2i)`. -/
def ptmF (k : ℕ) (n : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (2 ^ k), TauCeti.thueMorseSign i * (metaH 1 1 (n - 2 * (i : ℤ)) : ℤ)

/-- Unfolding identity for `ptmF`. -/
theorem ptmF_def (k : ℕ) (n : ℤ) :
    ptmF k n =
      ∑ i ∈ Finset.range (2 ^ k), TauCeti.thueMorseSign i * (metaH 1 1 (n - 2 * (i : ℤ)) : ℤ) := by
  unfold ptmF
  rfl

/-- At `k = 0`, `ptmF 0 n = h_{1,1}(n)`. -/
@[simp, grind =]
theorem ptmF_zero (n : ℤ) : ptmF 0 n = (metaH 1 1 n : ℤ) := by
  simp [ptmF_def]

/-- The parity sequence `r(n) = h_{1,1}(n) mod 2` valued in `ℕ` (`0` or `1`). -/
def rSeq (n : ℕ) : ℕ :=
  metaH 1 1 n % 2

/-- Unfolding identity for `rSeq`. -/
theorem rSeq_def (n : ℕ) : rSeq n = metaH 1 1 n % 2 := by
  unfold rSeq
  rfl

/-- Every value of `rSeq` is strictly less than `2`. -/
theorem rSeq_lt_two (n : ℕ) : rSeq n < 2 :=
  Nat.mod_lt _ (by omega)

/-- Every value of `rSeq` is either `0` or `1`. -/
theorem rSeq_eq_zero_or_one (n : ℕ) : rSeq n = 0 ∨ rSeq n = 1 :=
  Nat.mod_two_eq_zero_or_one (metaH 1 1 n)

/-- Reducing `rSeq n` modulo `2` leaves `rSeq n` unchanged. -/
@[simp, grind =]
theorem rSeq_mod_two (n : ℕ) : rSeq n % 2 = rSeq n :=
  Nat.mod_eq_of_lt (rSeq_lt_two n)

/-- Initial value `rSeq 0 = 1`. -/
@[simp, grind =]
theorem rSeq_zero : rSeq 0 = 1 := by
  simp [rSeq_def]

/-- Initial value `rSeq 1 = 1`. -/
@[simp, grind =]
theorem rSeq_one : rSeq 1 = 1 := by
  simp [rSeq_def]

/-- The parity sequence `r(n) = h_{1,1}(n) mod 2` valued in `ZMod 2`. -/
def rMod2 (n : ℕ) : ZMod 2 :=
  (metaH 1 1 n : ZMod 2)

/-- Unfolding identity for `rMod2`. -/
theorem rMod2_def (n : ℕ) : rMod2 n = (metaH 1 1 n : ZMod 2) := by
  unfold rMod2
  rfl

/-- Converting `rMod2 n : ZMod 2` to `ℕ` via `ZMod.val` recovers `rSeq n`. -/
@[simp, grind =]
theorem val_rMod2 (n : ℕ) : (rMod2 n).val = rSeq n := by
  rw [rMod2_def, rSeq_def]
  exact ZMod.val_natCast (n := 2) (metaH 1 1 n)

/-- Coercing `rSeq n` into `ZMod 2` recovers `rMod2 n`. -/
@[simp, grind =]
theorem natCast_rSeq (n : ℕ) : (rSeq n : ZMod 2) = rMod2 n := by
  rw [rSeq_def, rMod2_def, ZMod.natCast_mod]

/-- Initial value `rMod2 0 = 1`. -/
@[simp, grind =]
theorem rMod2_zero : rMod2 0 = 1 := by
  simp [rMod2_def]

/-- Initial value `rMod2 1 = 1`. -/
@[simp, grind =]
theorem rMod2_one : rMod2 1 = 1 := by
  simp [rMod2_def]

end PtmAndMod2

end Papers.arxiv_2204_04011
