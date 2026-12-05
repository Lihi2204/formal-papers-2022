module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01010.DominationBase

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness of the Domination Hypergraph Ramsey Bound

This module formalizes Section 3.3, Claim 16 of Zhihan Jin and István Tomon, *Ramsey numbers of
semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`), under standard Lean axioms.

For every `k ≥ 1` and every `k`-tuple of positive integers `r : Fin k → ℕ` with `R = ∑ ℓ, r ℓ`,
setting `N = n ^ (R - k + 1)` and defining the `k` row-increasing integer matrices
`P ℓ i q = q - n ^ (τ ℓ + i)` (where `τ ℓ = ∑ t < ℓ, (r t - 1)`) with uniform threshold
`h = -N - 4`, every subset `C ⊆ Fin N` that is simultaneously a monochromatic clique in the
domination hypergraph of `(P ℓ, h)` for all `ℓ : Fin k` satisfies
`C.card < R * n + 2 * R = R * N ^ (1 / (R - k + 1)) + 2 * R`.

## Main declarations

- `Papers.arxiv_2208_01010.sharpnessOffset`, `sharpnessOffset_def`
- `Papers.arxiv_2208_01010.sharpnessMatrix`, `sharpnessMatrix_def`, `sharpnessMatrix_apply`,
  `isRowIncreasing_sharpnessMatrix`
- `Papers.arxiv_2208_01010.sharpnessThreshold`, `sharpnessThreshold_def`
- `Papers.arxiv_2208_01010.sharpnessMatrix_card_lt`
- `Papers.arxiv_2208_01010.domination_ramsey_sharpness`
- `Papers.arxiv_2208_01010.sharpness_witness_two_two`

## Source correspondence

Source file: `main.tex` (`arXiv:2208.01010v2`).

- Section 3.3, Claim 16: `sharpnessMatrix_card_lt`, `domination_ramsey_sharpness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01010

open Finset

/-! ### Construction of the sharpness matrices and thresholds -/

section SharpnessDef

/-- The zero-indexed cumulative row-excess offset `τ(ℓ) = ∑_{t < ℓ} (r t - 1)` used as the
exponent shift for the `ℓ`-th matrix in the sharpness construction. -/
def sharpnessOffset {k : ℕ} (r : Fin k → ℕ) (ℓ : Fin k) : ℕ :=
  ∑ t ∈ univ.filter (· < ℓ), (r t - 1)

/-- Definitional unfolding of `sharpnessOffset`. -/
lemma sharpnessOffset_def {k : ℕ} (r : Fin k → ℕ) (ℓ : Fin k) :
    sharpnessOffset r ℓ = ∑ t ∈ univ.filter (· < ℓ), (r t - 1) := by
  rfl

/-- The `ℓ`-th row-increasing integer matrix `P_ℓ(i, q) = q - n ^ (τ(ℓ) + i)` on
`N = n ^ (R - k + 1)` columns in the sharpness construction. -/
def sharpnessMatrix {k : ℕ} (r : Fin k → ℕ) (n : ℕ) (ℓ : Fin k) :
    Matrix (Fin (r ℓ)) (Fin (n ^ (∑ t : Fin k, r t - k + 1))) ℤ :=
  Matrix.of fun i q ↦ (q.1 : ℤ) - (n : ℤ) ^ (sharpnessOffset r ℓ + i.1)

/-- Definitional unfolding of `sharpnessMatrix`. -/
lemma sharpnessMatrix_def {k : ℕ} (r : Fin k → ℕ) (n : ℕ) (ℓ : Fin k) :
    sharpnessMatrix r n ℓ =
      Matrix.of fun i q ↦ (q.1 : ℤ) - (n : ℤ) ^ (sharpnessOffset r ℓ + i.1) := by
  rfl

/-- Entry formula for `sharpnessMatrix`. -/
@[simp]
lemma sharpnessMatrix_apply {k : ℕ} (r : Fin k → ℕ) (n : ℕ) (ℓ : Fin k)
    (i : Fin (r ℓ)) (q : Fin (n ^ (∑ t : Fin k, r t - k + 1))) :
    sharpnessMatrix r n ℓ i q = (q.1 : ℤ) - (n : ℤ) ^ (sharpnessOffset r ℓ + i.1) := by
  rfl

/-- Every matrix `sharpnessMatrix r n ℓ` is strictly row-increasing. -/
lemma isRowIncreasing_sharpnessMatrix {k : ℕ} (r : Fin k → ℕ) (n : ℕ) (ℓ : Fin k) :
    (sharpnessMatrix r n ℓ).IsRowIncreasing := by
  rw [Matrix.isRowIncreasing_iff]
  intro i a b hab
  simp only [sharpnessMatrix_apply]
  have hlt : (a.1 : ℤ) < (b.1 : ℤ) := Int.ofNat_lt.mpr hab
  linarith

/-- The uniform integer threshold `-N - 4` for `N = n ^ (R - k + 1)`, ensuring that no edge
receives color `0` in any domination hypergraph of the sharpness construction. -/
def sharpnessThreshold {k : ℕ} (r : Fin k → ℕ) (n : ℕ) : ℤ :=
  -((n ^ (∑ t : Fin k, r t - k + 1) : ℕ) : ℤ) - 4

/-- Definitional unfolding of `sharpnessThreshold`. -/
lemma sharpnessThreshold_def {k : ℕ} (r : Fin k → ℕ) (n : ℕ) :
    sharpnessThreshold r n = -((n ^ (∑ t : Fin k, r t - k + 1) : ℕ) : ℤ) - 4 := by
  rfl

end SharpnessDef

/-! ### Offset identities and telescoping helpers -/

section SharpnessHelpers

/-- Sum of `r ℓ - 1` equals `(∑ ℓ, r ℓ) - k` when every `r ℓ ≥ 1`. -/
private lemma sum_sub_one_eq {k : ℕ} (r : Fin k → ℕ) (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) :
    ∑ ℓ : Fin k, (r ℓ - 1) = ∑ ℓ : Fin k, r ℓ - k := by
  have hadd : ∑ ℓ : Fin k, (r ℓ - 1) + k = ∑ ℓ : Fin k, r ℓ := by
    have h1 : ∑ ℓ : Fin k, (r ℓ - 1 + 1) = ∑ ℓ : Fin k, r ℓ :=
      sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (hr ℓ)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    exact h1
  omega

/-- Every offset `sharpnessOffset r ℓ + i.1` is at most `∑ t, r t - k`. -/
private lemma sharpnessOffset_add_le {k : ℕ} (r : Fin k → ℕ) (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ)
    (ℓ : Fin k) (i : Fin (r ℓ)) :
    sharpnessOffset r ℓ + i.1 ≤ ∑ t : Fin k, r t - k := by
  rw [sharpnessOffset_def, ← sum_sub_one_eq r hr]
  have hnotmem : ℓ ∉ univ.filter (· < ℓ) := by simp
  have hsub : insert ℓ (univ.filter (· < ℓ)) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset (f := fun t ↦ r t - 1) hsub
  rw [sum_insert hnotmem] at hle
  have hi : i.1 ≤ r ℓ - 1 := by omega
  omega

/-- Every entry of `sharpnessMatrix r n ℓ` is at least `sharpnessThreshold r n + 4`. -/
private lemma sharpnessThreshold_add_four_le {k : ℕ} (r : Fin k → ℕ) (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ)
    {n : ℕ} (hn : 1 ≤ n) (ℓ : Fin k) (i : Fin (r ℓ))
    (q : Fin (n ^ (∑ t : Fin k, r t - k + 1))) :
    sharpnessThreshold r n + 4 ≤ sharpnessMatrix r n ℓ i q := by
  rw [sharpnessThreshold_def, sharpnessMatrix_apply]
  have hexp : sharpnessOffset r ℓ + i.1 ≤ ∑ t : Fin k, r t - k + 1 :=
    (sharpnessOffset_add_le r hr ℓ i).trans (Nat.le_succ _)
  have hpow : n ^ (sharpnessOffset r ℓ + i.1) ≤ n ^ (∑ t : Fin k, r t - k + 1) :=
    Nat.pow_le_pow_right hn hexp
  have hpowZ : (n : ℤ) ^ (sharpnessOffset r ℓ + i.1) ≤
      ((n ^ (∑ t : Fin k, r t - k + 1) : ℕ) : ℤ) := by
    exact_mod_cast hpow
  have hq : (0 : ℤ) ≤ (q.1 : ℤ) := Int.natCast_nonneg q.1
  linarith

/-- If every index `t < j` has `r t = 1`, then `sharpnessOffset r j = 0`. -/
private lemma sharpnessOffset_eq_zero_of_forall_lt {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) {j : Fin k} (hprev : ∀ t : Fin k, t < j → ¬ 2 ≤ r t) :
    sharpnessOffset r j = 0 := by
  rw [sharpnessOffset_def]
  refine sum_eq_zero fun t ht ↦ ?_
  have hlt : t < j := (mem_filter.mp ht).2
  have hnot : ¬ 2 ≤ r t := hprev t hlt
  have h1 : 1 ≤ r t := hr t
  omega

/-- If every index strictly between `j'` and `j` has `r t = 1`, then
`sharpnessOffset r j = sharpnessOffset r j' + (r j' - 1)`. -/
private lemma sharpnessOffset_eq_add_of_between {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) {j' j : Fin k} (hlt : j' < j)
    (hmid : ∀ t : Fin k, j' < t → t < j → ¬ 2 ≤ r t) :
    sharpnessOffset r j = sharpnessOffset r j' + (r j' - 1) := by
  rw [sharpnessOffset_def, sharpnessOffset_def]
  have hnotmem : j' ∉ univ.filter (· < j') := by simp
  have hsub : insert j' (univ.filter (· < j')) ⊆ univ.filter (· < j) := by
    intro t ht
    simp only [mem_insert, mem_filter, mem_univ, true_and] at ht ⊢
    rcases ht with rfl | htj'
    · exact hlt
    · exact htj'.trans hlt
  have hsum_eq : ∑ t ∈ insert j' (univ.filter (· < j')), (r t - 1) =
      ∑ t ∈ univ.filter (· < j), (r t - 1) := by
    refine sum_subset hsub fun t ht hnot ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
    have hgt : j' < t := lt_of_le_of_ne hnot.2 (Ne.symm hnot.1)
    have h2 : ¬ 2 ≤ r t := hmid t hgt ht
    have h1 : 1 ≤ r t := hr t
    omega
  rw [sum_insert hnotmem] at hsum_eq
  omega

/-- If every index `t > last` has `r t = 1`, then
`sharpnessOffset r last + (r last - 1) = ∑ t, r t - k`. -/
private lemma sharpnessOffset_add_eq_total_of_last {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) {last : Fin k} (hafter : ∀ t : Fin k, last < t → ¬ 2 ≤ r t) :
    sharpnessOffset r last + (r last - 1) = ∑ t : Fin k, r t - k := by
  rw [sharpnessOffset_def, ← sum_sub_one_eq r hr]
  have hnotmem : last ∉ univ.filter (· < last) := by simp
  have hsum_eq : ∑ t ∈ insert last (univ.filter (· < last)), (r t - 1) =
      ∑ t : Fin k, (r t - 1) := by
    refine sum_subset (subset_univ _) fun t _ hnot ↦ ?_
    simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_lt] at hnot
    have hgt : last < t := lt_of_le_of_ne hnot.2 (Ne.symm hnot.1)
    have h2 : ¬ 2 ≤ r t := hafter t hgt
    have h1 : 1 ≤ r t := hr t
    omega
  rw [sum_insert hnotmem] at hsum_eq
  omega

/-- Telescoping lower bound for a sequence `f : Fin m → ℕ` whose consecutive steps on `[s, e]`
increase by at least `step`. -/
private lemma fin_telescope_step {m : ℕ} (f : Fin m → ℕ) {s e step : ℕ} (hse : s ≤ e)
    (hem : e < m)
    (hstep : ∀ t : ℕ, s ≤ t → ∀ ht : t < e,
      f ⟨t, by omega⟩ + step ≤ f ⟨t + 1, by omega⟩) :
    f ⟨s, by omega⟩ + (e - s) * step ≤ f ⟨e, hem⟩ := by
  have haux : ∀ (d : ℕ) (hd : s + d ≤ e),
      f ⟨s, by omega⟩ + d * step ≤ f ⟨s + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hstep (s + d) (by omega) (by omega)
      have h3 : (d + 1) * step = d * step + step := Nat.add_one_mul d step
      have h4 : (⟨s + d + 1, by omega⟩ : Fin m) = ⟨s + (d + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc s d 1)
      rw [h4] at h2
      omega
  have h := haux (e - s) (by omega)
  have heq : (⟨s + (e - s), by omega⟩ : Fin m) = ⟨e, hem⟩ := Fin.ext (Nat.add_sub_of_le hse)
  rwa [heq] at h

/-- Key property (a): when `c' ℓ` has positive index `d = (c' ℓ).1 > 0`, every consecutive gap
`(a t, a (t + 1))` with `d - 1 ≤ t` and `t + 1 + (r ℓ - 1 - d) < m` jumps by at least
`(n - 1) * n ^ (τ ℓ + d - 1) + 2`. -/
private lemma sharpness_gap_lower_bound {k n : ℕ} (r : Fin k → ℕ) (hn : 2 ≤ n)
    {C : Finset (Fin (n ^ (∑ t : Fin k, r t - k + 1)))}
    {ℓ : Fin k} {c' : Fin (r ℓ)} (hcpos : 0 < c'.1)
    (hC : IsDominationMonoClique (sharpnessMatrix r n ℓ) (sharpnessThreshold r n) C c'.succ)
    {t : ℕ} (ht1 : c'.1 - 1 ≤ t) (ht2 : t + 1 + (r ℓ - 1 - c'.1) < C.card) :
    ((C.orderEmbOfFin rfl) ⟨t, by omega⟩).1 +
        ((n - 1) * n ^ (sharpnessOffset r ℓ + (c'.1 - 1)) + 2) ≤
      ((C.orderEmbOfFin rfl) ⟨t + 1, by omega⟩).1 := by
  let a := C.orderEmbOfFin rfl
  let d := c'.1
  let idx (i : Fin (r ℓ)) : ℕ :=
    if i.1 < d - 1 then i.1
    else if i.1 = d - 1 then t
    else if i.1 = d then t + 1
    else C.card - (r ℓ - i.1)
  have hidx_lt : ∀ i : Fin (r ℓ), idx i < C.card := by
    intro i
    dsimp only [idx, d]
    split_ifs <;> omega
  have hidx_mono : StrictMono (fun i : Fin (r ℓ) ↦ (⟨idx i, hidx_lt i⟩ : Fin C.card)) := by
    intro i j hij
    rw [Fin.lt_def]
    dsimp only [idx, d]
    split_ifs <;> omega
  let q : Fin (r ℓ) → Fin (n ^ (∑ u : Fin k, r u - k + 1)) := fun i ↦ a ⟨idx i, hidx_lt i⟩
  have hqmono : StrictMono q := a.strictMono.comp hidx_mono
  have hqmem : ∀ i : Fin (r ℓ), q i ∈ C := fun i ↦ orderEmbOfFin_mem C rfl ⟨idx i, hidx_lt i⟩
  have hcol := (isDominationMonoClique_iff_strictMono.mp hC) q hqmono hqmem
  have hdom := (dominationColor_eq_some_succ_iff.mp hcol).2
  let i₀ : Fin (r ℓ) := ⟨d - 1, by omega⟩
  have hine : i₀ ≠ c' := by
    intro heq
    have : d - 1 = d := congrArg Fin.val heq
    omega
  have hstep := hdom i₀ hine
  simp only [sharpnessMatrix_apply] at hstep
  have hq0 : q i₀ = a ⟨t, by omega⟩ := by
    dsimp only [q]
    congr 1
    apply Fin.ext
    dsimp only [idx, i₀, d]
    split_ifs <;> omega
  have hq1 : q c' = a ⟨t + 1, by omega⟩ := by
    dsimp only [q]
    congr 1
    apply Fin.ext
    dsimp only [idx, d]
    split_ifs <;> omega
  rw [hq0, hq1] at hstep
  let e := sharpnessOffset r ℓ + (c'.1 - 1)
  have he1 : sharpnessOffset r ℓ + c'.1 = e + 1 := by
    dsimp only [e]
    omega
  have he0 : sharpnessOffset r ℓ + i₀.1 = e := rfl
  rw [he0, he1] at hstep
  have hpow : ((n - 1 : ℕ) : ℤ) * (n : ℤ) ^ e + (n : ℤ) ^ e = (n : ℤ) ^ (e + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), pow_succ']
    ring
  have hnatZ : ((a ⟨t, by omega⟩).1 : ℤ) +
      (((n - 1) * n ^ e + 2 : ℕ) : ℤ) ≤ ((a ⟨t + 1, by omega⟩).1 : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hnatZ

/-- Key property (b): when `c' ℓ` satisfies `(c' ℓ).1 + 1 < r ℓ` and `2 * R ≤ C.card`, the span
between `a (R - 1)` and `a (m - R)` satisfies
`(a (m - R)).1 + 2 ≤ (a (R - 1)).1 + (n - 1) * n ^ (τ ℓ + (c' ℓ).1)`. -/
private lemma sharpness_span_upper_bound {k n : ℕ} (r : Fin k → ℕ) (hn : 2 ≤ n)
    {C : Finset (Fin (n ^ (∑ t : Fin k, r t - k + 1)))}
    {ℓ : Fin k} {c' : Fin (r ℓ)} (hclt : c'.1 + 1 < r ℓ)
    (hcard : 2 * ∑ t : Fin k, r t ≤ C.card)
    (hC : IsDominationMonoClique (sharpnessMatrix r n ℓ) (sharpnessThreshold r n) C c'.succ) :
    ((C.orderEmbOfFin rfl) ⟨C.card - ∑ t : Fin k, r t, by
      have hrR : r ℓ ≤ ∑ t : Fin k, r t := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
      omega⟩).1 + 2 ≤
      ((C.orderEmbOfFin rfl) ⟨∑ t : Fin k, r t - 1, by
        have hrR : r ℓ ≤ ∑ t : Fin k, r t := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
        omega⟩).1 + (n - 1) * n ^ (sharpnessOffset r ℓ + c'.1) := by
  let R := ∑ t : Fin k, r t
  let a := C.orderEmbOfFin rfl
  let d := c'.1
  have hrR : r ℓ ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
  let idx (i : Fin (r ℓ)) : ℕ :=
    if i.1 ≤ d then i.1 else C.card - (r ℓ - i.1)
  have hidx_lt : ∀ i : Fin (r ℓ), idx i < C.card := by
    intro i
    dsimp only [idx, d]
    split_ifs <;> omega
  have hidx_mono : StrictMono (fun i : Fin (r ℓ) ↦ (⟨idx i, hidx_lt i⟩ : Fin C.card)) := by
    intro i j hij
    rw [Fin.lt_def]
    dsimp only [idx, d]
    split_ifs <;> omega
  let q : Fin (r ℓ) → Fin (n ^ (∑ t : Fin k, r t - k + 1)) := fun i ↦ a ⟨idx i, hidx_lt i⟩
  have hqmono : StrictMono q := a.strictMono.comp hidx_mono
  have hqmem : ∀ i : Fin (r ℓ), q i ∈ C := fun i ↦ orderEmbOfFin_mem C rfl ⟨idx i, hidx_lt i⟩
  have hcol := (isDominationMonoClique_iff_strictMono.mp hC) q hqmono hqmem
  have hdom := (dominationColor_eq_some_succ_iff.mp hcol).2
  let i₁ : Fin (r ℓ) := ⟨d + 1, hclt⟩
  have hine : i₁ ≠ c' := by
    intro heq
    have : d + 1 = d := congrArg Fin.val heq
    omega
  have hstep := hdom i₁ hine
  simp only [sharpnessMatrix_apply] at hstep
  have hq_lo : (q c').1 ≤ (a ⟨R - 1, by omega⟩).1 := by
    have hle : (⟨idx c', hidx_lt c'⟩ : Fin C.card) ≤ ⟨R - 1, by omega⟩ := by
      rw [Fin.le_def]
      dsimp only [idx, d]
      split_ifs <;> omega
    exact a.monotone hle
  have hq_hi : (a ⟨C.card - R, by omega⟩).1 ≤ (q i₁).1 := by
    have hle : (⟨C.card - R, by omega⟩ : Fin C.card) ≤ ⟨idx i₁, hidx_lt i₁⟩ := by
      rw [Fin.le_def]
      dsimp only [idx, i₁, d]
      split_ifs <;> omega
    exact a.monotone hle
  let e := sharpnessOffset r ℓ + c'.1
  have he1 : sharpnessOffset r ℓ + i₁.1 = e + 1 := by
    dsimp only [e, i₁, d]
    omega
  rw [he1] at hstep
  have hpow : ((n - 1 : ℕ) : ℤ) * (n : ℤ) ^ e + (n : ℤ) ^ e = (n : ℤ) ^ (e + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), pow_succ']
    ring
  have hloZ : ((q c').1 : ℤ) ≤ ((a ⟨R - 1, by omega⟩).1 : ℤ) := by exact_mod_cast hq_lo
  have hhiZ : ((a ⟨C.card - R, by omega⟩).1 : ℤ) ≤ ((q i₁).1 : ℤ) := by exact_mod_cast hq_hi
  have hnatZ : ((a ⟨C.card - R, by omega⟩).1 : ℤ) + 2 ≤
      ((a ⟨R - 1, by omega⟩).1 : ℤ) + (((n - 1) * n ^ e : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hnatZ

/-- Combining a consecutive gap lower bound `(n - 1) * n ^ e + 2` with a span upper bound
`(n - 1) * n ^ (e + 1) - 2` forces `m < R * n + 2 * R`. -/
private lemma card_lt_of_gap_and_span {m R n e lo hi : ℕ} (hR : 2 ≤ R) (hn : 2 ≤ n)
    (hm : 2 * R ≤ m)
    (hgap : lo + (m - 2 * R + 1) * ((n - 1) * n ^ e + 2) ≤ hi)
    (hspan : hi + 2 ≤ lo + (n - 1) * n ^ (e + 1)) :
    m < R * n + 2 * R := by
  have hcomb : (m - 2 * R + 1) * ((n - 1) * n ^ e + 2) + 2 ≤ (n - 1) * n ^ (e + 1) := by omega
  have hfactor : (n - 1) * n ^ (e + 1) = n * ((n - 1) * n ^ e) := by
    rw [pow_succ']
    ring
  have hlt : m - 2 * R + 1 < n := by
    by_contra hge
    push Not at hge
    have hmul : n * ((n - 1) * n ^ e + 2) ≤ (m - 2 * R + 1) * ((n - 1) * n ^ e + 2) :=
      Nat.mul_le_mul_right _ hge
    have hdist : n * ((n - 1) * n ^ e + 2) = n * ((n - 1) * n ^ e) + 2 * n := by ring
    omega
  have hRn : n ≤ R * n := by nlinarith
  omega

end SharpnessHelpers

/-! ### Main sharpness theorem (Claim 16) -/

section MainTheorem

/-- Quantitative sharpness bound: for `k ≥ 1`, `r : Fin k → ℕ` with `∀ ℓ, 1 ≤ r ℓ`, and `n ≥ 2`,
every simultaneous monochromatic clique `C` of `(sharpnessMatrix r n, sharpnessThreshold r n)`
satisfies `C.card < R * n + 2 * R` where `R = ∑ ℓ, r ℓ`. -/
theorem sharpnessMatrix_card_lt {k n : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ)
    (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) (hn : 2 ≤ n)
    (C : Finset (Fin (n ^ (∑ t : Fin k, r t - k + 1))))
    (c : ∀ ℓ : Fin k, Fin (r ℓ + 1))
    (hC : ∀ ℓ : Fin k,
      IsDominationMonoClique (sharpnessMatrix r n ℓ) (sharpnessThreshold r n) C (c ℓ)) :
    C.card < (∑ ℓ : Fin k, r ℓ) * n + 2 * ∑ ℓ : Fin k, r ℓ := by
  let R := ∑ ℓ : Fin k, r ℓ
  let N := n ^ (R - k + 1)
  let S : Finset (Fin k) := univ.filter (fun ℓ ↦ 2 ≤ r ℓ)
  have hkR : k ≤ R := by
    calc k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ ℓ : Fin k, r ℓ := sum_le_sum fun ℓ _ ↦ hr ℓ
  by_cases hS : S.Nonempty
  · have hR2 : 2 ≤ R := by
      rcases hS with ⟨ℓ₀, hℓ₀⟩
      have h2 : 2 ≤ r ℓ₀ := (mem_filter.mp hℓ₀).2
      have hle : r ℓ₀ ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ₀)
      omega
    by_cases hcard : 2 * R ≤ C.card
    · let m := C.card
      let a : Fin m ↪o Fin N := C.orderEmbOfFin rfl
      have hne0 : ∀ ℓ : Fin k, c ℓ ≠ 0 := by
        intro ℓ hc0
        have hr1 : 1 ≤ r ℓ := hr ℓ
        have hrR : r ℓ ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
        have hCℓ := hC ℓ
        rw [hc0] at hCℓ
        exact not_isDominationMonoClique_zero_of_star hr1
          (Or.inl (isRowIncreasing_sharpnessMatrix r n ℓ))
          (fun q ↦ ⟨⟨0, by omega⟩,
            sharpnessThreshold_add_four_le r hr (by omega) ℓ ⟨0, by omega⟩ q⟩)
          (by omega) hCℓ
      let c' : ∀ ℓ : Fin k, Fin (r ℓ) := fun ℓ ↦ (c ℓ).pred (hne0 ℓ)
      have hC' : ∀ ℓ : Fin k,
          IsDominationMonoClique (sharpnessMatrix r n ℓ) (sharpnessThreshold r n) C (c' ℓ).succ :=
        fun ℓ ↦ by simpa only [c', Fin.succ_pred] using hC ℓ
      -- Case 1: some `ℓ ∈ S` has an interior color `0 < (c' ℓ).1` and `(c' ℓ).1 + 1 < r ℓ`.
      by_cases hmid : ∃ ℓ ∈ S, 0 < (c' ℓ).1 ∧ (c' ℓ).1 + 1 < r ℓ
      · rcases hmid with ⟨ℓ, _, hpos, hlt⟩
        have hrR : r ℓ ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ ℓ)
        let e := sharpnessOffset r ℓ + ((c' ℓ).1 - 1)
        have hgap := fin_telescope_step (fun i : Fin m ↦ (a i).1)
          (s := R - 1) (e := m - R) (step := (n - 1) * n ^ e + 2)
          (by omega) (by omega) fun t ht1 ht2 ↦
            sharpness_gap_lower_bound r hn hpos (hC' ℓ) (by omega) (by omega)
        have hspan := sharpness_span_upper_bound r hn hlt hcard (hC' ℓ)
        have he1 : sharpnessOffset r ℓ + (c' ℓ).1 = e + 1 := by
          dsimp only [e]
          omega
        rw [he1] at hspan
        have hlen : m - R - (R - 1) = m - 2 * R + 1 := by omega
        rw [hlen] at hgap
        exact card_lt_of_gap_and_span hR2 hn hcard hgap hspan
      · -- Case 2: every `ℓ ∈ S` has `(c' ℓ).1 = 0` or `(c' ℓ).1 = r ℓ - 1`.
        have hext : ∀ ℓ ∈ S, (c' ℓ).1 = 0 ∨ (c' ℓ).1 = r ℓ - 1 := by
          intro ℓ hℓ
          have hnot : ¬ (0 < (c' ℓ).1 ∧ (c' ℓ).1 + 1 < r ℓ) := fun h ↦ hmid ⟨ℓ, hℓ, h⟩
          have hlt : (c' ℓ).1 < r ℓ := (c' ℓ).2
          omega
        let S₀ : Finset (Fin k) := S.filter (fun ℓ ↦ (c' ℓ).1 = 0)
        by_cases hS₀ : S₀.Nonempty
        · let j : Fin k := S₀.min' hS₀
          have hj_mem : j ∈ S₀ := min'_mem S₀ hS₀
          have hjS : j ∈ S := (mem_filter.mp hj_mem).1
          have hj2 : 2 ≤ r j := (mem_filter.mp hjS).2
          have hjc0 : (c' j).1 = 0 := (mem_filter.mp hj_mem).2
          have hjlt : (c' j).1 + 1 < r j := by omega
          let Sprev : Finset (Fin k) := S.filter (· < j)
          by_cases hprev : Sprev.Nonempty
          · -- Subcase 2a-ii: `j` has a predecessor `j'` in `S`, which has color `r j' - 1`.
            let j' : Fin k := Sprev.max' hprev
            have hj'_mem : j' ∈ Sprev := max'_mem Sprev hprev
            have hj'S : j' ∈ S := (mem_filter.mp hj'_mem).1
            have hj'lt : j' < j := (mem_filter.mp hj'_mem).2
            have hj'2 : 2 ≤ r j' := (mem_filter.mp hj'S).2
            have hj'ne0 : (c' j').1 ≠ 0 := by
              intro h0
              have : j' ∈ S₀ := mem_filter.mpr ⟨hj'S, h0⟩
              have hle : j ≤ j' := min'_le S₀ j' this
              exact absurd hle (not_le_of_gt hj'lt)
            have hj'top : (c' j').1 = r j' - 1 := (hext j' hj'S).resolve_left hj'ne0
            have hmid_empty : ∀ t : Fin k, j' < t → t < j → ¬ 2 ≤ r t := by
              intro t ht1 ht2 h2
              have htS : t ∈ S := mem_filter.mpr ⟨mem_univ t, h2⟩
              have htprev : t ∈ Sprev := mem_filter.mpr ⟨htS, ht2⟩
              have hle : t ≤ j' := le_max' Sprev t htprev
              exact absurd hle (not_le_of_gt ht1)
            have hoff : sharpnessOffset r j = sharpnessOffset r j' + (r j' - 1) :=
              sharpnessOffset_eq_add_of_between r hr hj'lt hmid_empty
            have hr'R : r j' ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j')
            let e := sharpnessOffset r j' + ((c' j').1 - 1)
            have hgap := fin_telescope_step (fun i : Fin m ↦ (a i).1)
              (s := R - 1) (e := m - R) (step := (n - 1) * n ^ e + 2)
              (by omega) (by omega) fun t ht1 ht2 ↦
                sharpness_gap_lower_bound r hn (by omega) (hC' j') (by omega) (by omega)
            have hspan := sharpness_span_upper_bound r hn hjlt hcard (hC' j)
            have he1 : sharpnessOffset r j + (c' j).1 = e + 1 := by
              dsimp only [e]
              omega
            rw [he1] at hspan
            have hlen : m - R - (R - 1) = m - 2 * R + 1 := by omega
            rw [hlen] at hgap
            exact card_lt_of_gap_and_span hR2 hn hcard hgap hspan
          · -- Subcase 2a-i: `j` is the smallest index in `S`, so `sharpnessOffset r j = 0`.
            have hno_prev : ∀ t : Fin k, t < j → ¬ 2 ≤ r t := by
              intro t htj h2
              exact hprev ⟨t, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ t, h2⟩, htj⟩⟩
            have hoff0 : sharpnessOffset r j = 0 :=
              sharpnessOffset_eq_zero_of_forall_lt r hr hno_prev
            have hspan := sharpness_span_upper_bound r hn hjlt hcard (hC' j)
            rw [hoff0, hjc0, add_zero, pow_zero, mul_one] at hspan
            have hgap := fin_telescope_step (fun i : Fin m ↦ (a i).1)
              (s := R - 1) (e := m - R) (step := 1)
              (by omega) (by omega) fun t ht1 ht2 ↦ by
                have hlt : a ⟨t, by omega⟩ < a ⟨t + 1, by omega⟩ :=
                  a.strictMono (Fin.mk_lt_mk.mpr (by omega))
                exact Nat.succ_le_of_lt hlt
            have hlen : (m - R - (R - 1)) * 1 = m - 2 * R + 1 := by omega
            rw [hlen] at hgap
            have hRn : n ≤ R * n := by nlinarith
            dsimp only [R, m, a] at hgap hRn
            omega
        · -- Subcase 2b: every `ℓ ∈ S` has `(c' ℓ).1 = r ℓ - 1`; apply (a) to the last `ℓ ∈ S`.
          let last : Fin k := S.max' hS
          have hlastS : last ∈ S := max'_mem S hS
          have hlast2 : 2 ≤ r last := (mem_filter.mp hlastS).2
          have hlast_ne0 : (c' last).1 ≠ 0 := fun h0 ↦ hS₀ ⟨last, mem_filter.mpr ⟨hlastS, h0⟩⟩
          have hlast_top : (c' last).1 = r last - 1 := (hext last hlastS).resolve_left hlast_ne0
          have hafter : ∀ t : Fin k, last < t → ¬ 2 ≤ r t := by
            intro t hlt h2
            have htS : t ∈ S := mem_filter.mpr ⟨mem_univ t, h2⟩
            have hle : t ≤ last := le_max' S t htS
            exact absurd hle (not_le_of_gt hlt)
          have htot : sharpnessOffset r last + (r last - 1) = R - k :=
            sharpnessOffset_add_eq_total_of_last r hr hafter
          have hrlR : r last ≤ R := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ last)
          let e := sharpnessOffset r last + ((c' last).1 - 1)
          have he2 : R - k + 1 = e + 2 := by
            dsimp only [e]
            omega
          have hgap := fin_telescope_step (fun i : Fin m ↦ (a i).1)
            (s := r last - 2) (e := m - 1) (step := (n - 1) * n ^ e + 2)
            (by omega) (by omega) fun t ht1 ht2 ↦
              sharpness_gap_lower_bound r hn (by omega) (hC' last) (by omega) (by omega)
          have hltN : (a ⟨m - 1, by omega⟩).1 < N := (a ⟨m - 1, by omega⟩).2
          have hbound : (m - r last + 1) * ((n - 1) * n ^ e + 2) < n ^ (e + 2) := by
            have hlen : m - 1 - (r last - 2) = m - r last + 1 := by omega
            rw [hlen] at hgap
            have hNe : N = n ^ (e + 2) := by dsimp only [N]; rw [he2]
            omega
          by_contra hge
          push Not at hge
          have h2n : 2 * n ≤ m - r last + 1 := by
            have hRn : 2 * n ≤ R * n := Nat.mul_le_mul_right n hR2
            dsimp only [R, m] at hRn hrlR ⊢
            omega
          have hnsq : n * n ≤ 2 * n * (n - 1) := by
            have : n ≤ 2 * (n - 1) := by omega
            calc n * n = n * n := rfl
              _ ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n this
              _ = 2 * n * (n - 1) := by ring
          have hcontra : n ^ (e + 2) ≤ (m - r last + 1) * ((n - 1) * n ^ e + 2) := by
            calc n ^ (e + 2) = n * n * n ^ e := by rw [pow_succ, pow_succ]; ring
              _ ≤ 2 * n * (n - 1) * n ^ e := Nat.mul_le_mul_right _ hnsq
              _ = (2 * n) * ((n - 1) * n ^ e) := by ring
              _ ≤ (m - r last + 1) * ((n - 1) * n ^ e) := Nat.mul_le_mul_right _ h2n
              _ ≤ (m - r last + 1) * ((n - 1) * n ^ e + 2) :=
                Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)
          omega
    · have hRnpos : 0 < R * n := Nat.mul_pos (by omega) (by omega)
      dsimp only [R] at hRnpos
      omega
  · -- Degenerate case `S = ∅`: every `r ℓ = 1`, so `R = k` and `N = n`.
    have hall1 : ∀ ℓ : Fin k, r ℓ = 1 := by
      intro ℓ
      have hnot : ¬ 2 ≤ r ℓ := fun h2 ↦ hS ⟨ℓ, mem_filter.mpr ⟨mem_univ ℓ, h2⟩⟩
      have h1 := hr ℓ
      omega
    have hRk : R = k := by
      calc R = ∑ _ : Fin k, 1 := sum_congr rfl fun ℓ _ ↦ hall1 ℓ
        _ = k := by simp
    have hNn : N = n := by
      dsimp only [N]
      rw [hRk, Nat.sub_self, zero_add, pow_one]
    have hC_le : C.card ≤ N := by
      calc C.card ≤ (univ : Finset (Fin N)).card := card_le_univ C
        _ = N := by simp
    have hR1 : 1 ≤ R := by omega
    have hRn : n ≤ R * n := Nat.le_mul_of_pos_left n hR1
    dsimp only [R] at hRn
    omega

/-- Sharpness of the domination hypergraph Ramsey bound: for every `k ≥ 1`, every `k`-tuple of
positive integers `r : Fin k → ℕ`, and every `N₀ : ℕ`, there exist `N ≥ N₀`, row-increasing integer
matrices `P ℓ : Matrix (Fin (r ℓ)) (Fin N) ℤ`, and integer thresholds `h : Fin k → ℤ` such that
every simultaneous monochromatic clique `C` in the domination hypergraphs of `(P ℓ, h ℓ)` satisfies
`C.card < R * N ^ (1 / (R - k + 1)) + 2 * R` where `R = ∑ ℓ, r ℓ`. -/
theorem domination_ramsey_sharpness {k : ℕ} (hk : 1 ≤ k) (r : Fin k → ℕ)
    (hr : ∀ ℓ : Fin k, 1 ≤ r ℓ) (N₀ : ℕ) :
    ∃ (N : ℕ) (P : ∀ ℓ : Fin k, Matrix (Fin (r ℓ)) (Fin N) ℤ) (h : Fin k → ℤ),
      N₀ ≤ N ∧
      (∀ ℓ : Fin k, (P ℓ).IsRowIncreasing) ∧
      ∀ (C : Finset (Fin N)) (c : ∀ ℓ : Fin k, Fin (r ℓ + 1)),
        (∀ ℓ : Fin k, IsDominationMonoClique (P ℓ) (h ℓ) C (c ℓ)) →
        (C.card : ℝ) <
          ((∑ ℓ : Fin k, r ℓ : ℕ) : ℝ) *
            (N : ℝ) ^ (1 / (((∑ ℓ : Fin k, r ℓ) - k + 1 : ℕ) : ℝ)) +
          2 * ((∑ ℓ : Fin k, r ℓ : ℕ) : ℝ) := by
  let n : ℕ := max N₀ 2
  have hn2 : 2 ≤ n := le_max_right N₀ 2
  have hnN0 : N₀ ≤ n := le_max_left N₀ 2
  let R : ℕ := ∑ ℓ : Fin k, r ℓ
  let D : ℕ := R - k + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨n ^ D, sharpnessMatrix r n, fun _ ↦ sharpnessThreshold r n, ?_, ?_, ?_⟩
  · calc N₀ ≤ n := hnN0
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ D := Nat.pow_le_pow_right (by omega) hDpos
  · exact isRowIncreasing_sharpnessMatrix r n
  · intro C c hC
    have hlt := sharpnessMatrix_card_lt hk r hr hn2 C c hC
    have hDreal : ((D : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hrpow : ((n ^ D : ℕ) : ℝ) ^ (1 / ((D : ℕ) : ℝ)) = (n : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        mul_one_div_cancel hDreal, Real.rpow_one]
    have hltR : (C.card : ℝ) < (R : ℝ) * (n : ℝ) + 2 * (R : ℝ) := by exact_mod_cast hlt
    rwa [hrpow]

end MainTheorem

/-! ### Concrete non-degenerate witness (`k = 2`, `r = ![2, 2]`, `n = 4`, `N = 64`) -/

section ConcreteWitness

/-- Concrete verification of the sharpness construction for `k = 2`, `r = ![2, 2]`, `n = 4`
(`R = 4`, `N = 64`, threshold `-68`): the two `2 × 64` matrices are row-increasing with offsets
`0` and `1`, the 5-element set `{0, 14, 28, 42, 56}` is a simultaneous monochromatic clique of
colors `(2, 2)`, and every simultaneous monochromatic clique has size strictly less than `24`
(which is strictly smaller than `N = 64`). -/
theorem sharpness_witness_two_two :
    let r : Fin 2 → ℕ := ![2, 2]
    let C₀ : Finset (Fin (4 ^ (∑ t : Fin 2, r t - 2 + 1))) :=
      {⟨0, by decide⟩, ⟨14, by decide⟩, ⟨28, by decide⟩, ⟨42, by decide⟩, ⟨56, by decide⟩}
    sharpnessOffset r 0 = 0 ∧
    sharpnessOffset r 1 = 1 ∧
    sharpnessThreshold r 4 = -68 ∧
    (∀ ℓ : Fin 2, (sharpnessMatrix r 4 ℓ).IsRowIncreasing) ∧
    C₀.card = 5 ∧
    (∀ ℓ : Fin 2,
      IsDominationMonoClique (sharpnessMatrix r 4 ℓ) (sharpnessThreshold r 4) C₀
        (⟨2, by fin_cases ℓ <;> decide⟩)) ∧
    ∀ (C : Finset (Fin (4 ^ (∑ t : Fin 2, r t - 2 + 1)))) (c : ∀ ℓ : Fin 2, Fin (r ℓ + 1)),
      (∀ ℓ : Fin 2,
        IsDominationMonoClique (sharpnessMatrix r 4 ℓ) (sharpnessThreshold r 4) C (c ℓ)) →
      C.card < 24 := by
  intro r C₀
  have hoff0 : sharpnessOffset r 0 = 0 := by
    rw [sharpnessOffset_def]
    decide
  have hoff1 : sharpnessOffset r 1 = 1 := by
    rw [sharpnessOffset_def]
    decide
  have hthr : sharpnessThreshold r 4 = -68 := by
    rw [sharpnessThreshold_def]
    decide
  have hcard : C₀.card = 5 := by decide
  have hgap14 : ∀ a b : Fin (4 ^ (∑ t : Fin 2, r t - 2 + 1)),
      a ∈ C₀ → b ∈ C₀ → a < b → a.1 + 14 ≤ b.1 := by
    intro a b ha hb hab
    have hlt : a.1 < b.1 := hab
    simp only [C₀, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  refine ⟨hoff0, hoff1, hthr, isRowIncreasing_sharpnessMatrix r 4, hcard, ?_, ?_⟩
  · intro ℓ
    fin_cases ℓ
    · change IsDominationMonoClique (sharpnessMatrix r 4 0) (sharpnessThreshold r 4) C₀
        ((⟨1, by decide⟩ : Fin (r 0)).succ)
      rw [isDominationMonoClique_iff_strictMono]
      intro q hq hmem
      rw [dominationColor_eq_some_succ_iff]
      have h01 : (q ⟨0, by decide⟩).1 + 14 ≤ (q ⟨1, by decide⟩).1 :=
        hgap14 (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) (hmem ⟨0, by decide⟩) (hmem ⟨1, by decide⟩)
          (hq (by decide))
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp only [sharpnessMatrix_apply, hoff0, hthr]
        omega
      · have hi0 : i = ⟨0, by decide⟩ := by
          apply Fin.ext
          have h1 : i.1 < 2 := i.2
          have h2 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
          change i.1 = 0
          omega
        subst hi0
        simp only [sharpnessMatrix_apply, hoff0]
        omega
    · change IsDominationMonoClique (sharpnessMatrix r 4 1) (sharpnessThreshold r 4) C₀
        ((⟨1, by decide⟩ : Fin (r 1)).succ)
      rw [isDominationMonoClique_iff_strictMono]
      intro q hq hmem
      rw [dominationColor_eq_some_succ_iff]
      have h01 : (q ⟨0, by decide⟩).1 + 14 ≤ (q ⟨1, by decide⟩).1 :=
        hgap14 (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) (hmem ⟨0, by decide⟩) (hmem ⟨1, by decide⟩)
          (hq (by decide))
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp only [sharpnessMatrix_apply, hoff1, hthr]
        omega
      · have hi0 : i = ⟨0, by decide⟩ := by
          apply Fin.ext
          have h1 : i.1 < 2 := i.2
          have h2 : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h)
          change i.1 = 0
          omega
        subst hi0
        simp only [sharpnessMatrix_apply, hoff1]
        omega
  · intro C c hC
    have hr : ∀ ℓ : Fin 2, 1 ≤ r ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
    have hlt := sharpnessMatrix_card_lt (k := 2) (n := 4) (by decide) r hr (by decide) C c hC
    have hR : ∑ ℓ : Fin 2, r ℓ = 4 := by decide
    omega

end ConcreteWitness

end Papers.arxiv_2208_01010
