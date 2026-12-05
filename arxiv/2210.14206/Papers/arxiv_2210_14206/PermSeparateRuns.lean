module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat
public import Papers.arxiv_2210_14206.FlattenedPerms
public import Papers.arxiv_2210_14206.InsertionDefs

/-!
# Flattened Permutations with Leading Entries in Separate Runs

This module defines falling multinomial coefficients, bounded positive-part tuples, the
separate-run permutation and $\mathbf{1}_r$-insertion families, and proves the recursion of
Nabawanda, Rakotondrajao, and Bamunoba cited in Section 6 of Elder, Harris, Markman, Tahir, and
Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`), under standard Lean axioms.

## Main declarations

* `fallingMultinomial`, `fallingMultinomial_eq_zero_of_lt`, `fallingMultinomial_mul_factorial`,
  `fallingMultinomial_eq_multinomial`, `posTuplesLe`,
  `tsum_fallingMultinomial_mul_eq_sum_posTuplesLe`.
* `flattenedPermsSepRuns`, `flattenedPermSepCount`, `flatInsSepRuns`, `flatInsSepCount`,
  `flatInsSepRunsSameOne`, `flatInsSepSameOneCount`, `flatInsSepRunsDistinctOnes`,
  `flatInsSepDistinctOnesCount`, `oneRunIndices`, `oneRunCount`.
* `flattenedPermsSepRuns_one`, `flattenedPermSepCount_one`, `flattenedPermSepCount_succ_zero`.
* `flattenedPermSepCount_rec`, `flattenedPermSepCount_rec_tsum`.
* Concrete witness: `flattenedPermSepCount_five_two_two`.

## Source correspondence

* `main.tex`, Section 6 (`\label{sec:flattened_s_in_dif_runs}`,
  lines 1276–1288): `\label{thm:Olivia_rec}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Falling multinomial coefficients and positive-part tuples -/

/-- The falling multinomial coefficient $\prod_{j < m} \binom{n - \sum_{t < j} v_t}{v_j}$, which
vanishes when $\sum_j v_j > n$ and agrees with `Nat.multinomial` when $\sum_j v_j \le n$. -/
def fallingMultinomial (n : ℕ) {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  ∏ j : Fin m, (n - ∑ t ∈ Finset.Iio j, v t).choose (v j)

/-- Definitional expansion of `fallingMultinomial`. -/
theorem fallingMultinomial_def (n : ℕ) {m : ℕ} (v : Fin m → ℕ) :
    fallingMultinomial n v = ∏ j : Fin m, (n - ∑ t ∈ Finset.Iio j, v t).choose (v j) := by rfl

/-- On `Fin 0`, `fallingMultinomial n v = 1`. -/
@[simp, grind =]
theorem fallingMultinomial_zero (n : ℕ) (v : Fin 0 → ℕ) : fallingMultinomial n v = 1 := by
  simp [fallingMultinomial_def]

private lemma sum_Iio_succ_cons {m : ℕ} (a : ℕ) (v : Fin m → ℕ) (k : Fin m) :
    ∑ t ∈ Finset.Iio k.succ, Fin.cons a v t = a + ∑ u ∈ Finset.Iio k, v u := by
  have hIio : (Finset.Iio k.succ : Finset (Fin (m + 1))) =
      insert 0 ((Finset.Iio k).map (Fin.succEmb m)) := by
    ext t; refine Fin.cases ?_ (fun u ↦ ?_) t <;> simp [Fin.succ_lt_succ_iff]
  rw [hIio, Finset.sum_insert (by simp), Finset.sum_map]; rfl

/-- Prepending `a` via `Fin.cons` peels off the leading factor `n.choose a`. -/
@[simp, grind =]
theorem fallingMultinomial_cons (n a : ℕ) {m : ℕ} (v : Fin m → ℕ) :
    fallingMultinomial n (Fin.cons a v) = n.choose a * fallingMultinomial (n - a) v := by
  rw [fallingMultinomial_def, fallingMultinomial_def, Fin.prod_univ_succ]
  have h0 : (Finset.Iio (0 : Fin (m + 1))) = ∅ := by ext t; simp
  rw [h0, Finset.sum_empty, Nat.sub_zero, Fin.cons_zero]
  exact congrArg (n.choose a * ·) (Finset.prod_congr rfl fun k _ ↦ by
    rw [sum_Iio_succ_cons, Fin.cons_succ, Nat.sub_add_eq])

private lemma sum_Iio_castSucc_snoc {m : ℕ} (v : Fin m → ℕ) (a : ℕ) (k : Fin m) :
    ∑ t ∈ Finset.Iio k.castSucc, Fin.snoc v a t = ∑ u ∈ Finset.Iio k, v u := by
  have hIio : (Finset.Iio k.castSucc : Finset (Fin (m + 1))) =
      (Finset.Iio k).map Fin.castSuccEmb := by
    ext t; refine Fin.lastCases (by simp [not_lt_of_ge (Fin.le_last _)]) (by simp) t
  rw [hIio, Finset.sum_map]; exact Finset.sum_congr rfl fun u _ ↦ by simp

private lemma sum_Iio_last_snoc {m : ℕ} (v : Fin m → ℕ) (a : ℕ) :
    ∑ t ∈ Finset.Iio (Fin.last m), Fin.snoc v a t = ∑ u : Fin m, v u := by
  have hIio : (Finset.Iio (Fin.last m) : Finset (Fin (m + 1))) =
      Finset.univ.map Fin.castSuccEmb := by ext t; refine Fin.lastCases (by simp) (by simp) t
  rw [hIio, Finset.sum_map]; exact Finset.sum_congr rfl fun u _ ↦ by simp

/-- Appending `a` via `Fin.snoc` peels off the trailing factor `(n - ∑ j, v j).choose a`. -/
@[simp, grind =]
theorem fallingMultinomial_snoc (n : ℕ) {m : ℕ} (v : Fin m → ℕ) (a : ℕ) :
    fallingMultinomial n (Fin.snoc v a) = fallingMultinomial n v * (n - ∑ j, v j).choose a := by
  rw [fallingMultinomial_def, fallingMultinomial_def, Fin.prod_univ_castSucc,
    sum_Iio_last_snoc, Fin.snoc_last]
  exact congrArg (· * _) (Finset.prod_congr rfl fun k _ ↦ by
    rw [sum_Iio_castSucc_snoc, Fin.snoc_castSucc])

/-- When `n < ∑ j, v j`, the falling multinomial coefficient vanishes. -/
theorem fallingMultinomial_eq_zero_of_lt {n m : ℕ} {v : Fin m → ℕ} (h : n < ∑ j, v j) :
    fallingMultinomial n v = 0 := by
  induction m generalizing n with
  | zero => simp at h
  | succ m ih =>
    rw [← Fin.cons_self_tail v, fallingMultinomial_cons]
    have hv : ∑ j, v j = v 0 + ∑ j, Fin.tail v j := Fin.sum_univ_succ v
    by_cases h0 : n < v 0
    · rw [Nat.choose_eq_zero_of_lt h0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Factorial identity `(∏ j, (v j)!) * (n - ∑ j, v j)! * fallingMultinomial n v = n!` for
`∑ j, v j ≤ n`. -/
theorem fallingMultinomial_mul_factorial {n m : ℕ} {v : Fin m → ℕ} (h : ∑ j, v j ≤ n) :
    (∏ j, (v j).factorial) * (n - ∑ j, v j).factorial * fallingMultinomial n v = n.factorial := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ j, v j = v 0 + ∑ j, Fin.tail v j := Fin.sum_univ_succ v
    have hsub : n - ∑ j, v j = n - v 0 - ∑ j, Fin.tail v j := by rw [hsum, Nat.sub_add_eq]
    conv_lhs => rw [Fin.prod_univ_succ fun j ↦ (v j).factorial, hsub, ← Fin.cons_self_tail v,
      fallingMultinomial_cons]
    calc ((v 0).factorial * ∏ i, (Fin.tail v i).factorial) *
          (n - v 0 - ∑ j, Fin.tail v j).factorial *
          (n.choose (v 0) * fallingMultinomial (n - v 0) (Fin.tail v))
      _ = n.choose (v 0) * (v 0).factorial * ((∏ i, (Fin.tail v i).factorial) *
            (n - v 0 - ∑ j, Fin.tail v j).factorial *
            fallingMultinomial (n - v 0) (Fin.tail v)) := by ring
      _ = n.choose (v 0) * (v 0).factorial * (n - v 0).factorial := by
            rw [ih (v := Fin.tail v) (by omega)]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)

/-- When `∑ j, v j ≤ n`, `fallingMultinomial n v` equals `Nat.multinomial` on
`Fin.snoc v (n - ∑ j, v j)`. -/
theorem fallingMultinomial_eq_multinomial {n m : ℕ} {v : Fin m → ℕ} (h : ∑ j, v j ≤ n) :
    fallingMultinomial n v = Nat.multinomial Finset.univ (Fin.snoc v (n - ∑ j, v j)) := by
  let w : Fin (m + 1) → ℕ := Fin.snoc v (n - ∑ j, v j)
  have hprod : ∏ i, (w i).factorial = (∏ j, (v j).factorial) * (n - ∑ j, v j).factorial := by
    rw [Fin.prod_univ_castSucc]; simp [w]
  have hsum : ∑ i, w i = n := by
    rw [Fin.sum_univ_castSucc]; simp only [w, Fin.snoc_castSucc, Fin.snoc_last]; omega
  have hspec := Nat.multinomial_spec Finset.univ w; rw [hprod, hsum] at hspec
  have hpos : 0 < (∏ j, (v j).factorial) * (n - ∑ j, v j).factorial :=
    Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) (Nat.factorial_pos _)
  exact Nat.mul_left_cancel hpos ((fallingMultinomial_mul_factorial h).trans hspec.symm)

/-- The finite set of `m`-tuples of positive integers (`1 ≤ v j`) whose sum is at most `n`. -/
def posTuplesLe (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun v ↦ ∑ j, v j ≤ n

/-- Definitional expansion of `posTuplesLe`. -/
theorem posTuplesLe_def (m n : ℕ) : posTuplesLe m n =
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun v ↦ ∑ j, v j ≤ n := by rfl

/-- Membership characterization for `posTuplesLe`. -/
@[simp, grind =]
theorem mem_posTuplesLe {m n : ℕ} {v : Fin m → ℕ} :
    v ∈ posTuplesLe m n ↔ (∀ j, 1 ≤ v j) ∧ ∑ j, v j ≤ n := by
  rw [posTuplesLe_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨fun j ↦ (Finset.mem_Icc.mp (hm j)).1, hs⟩,
    fun ⟨hp, hs⟩ ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨hp j, ?_⟩, hs⟩⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hs

/-- On `Fin 0`, `posTuplesLe 0 n` is `{Fin.elim0}`. -/
@[simp]
theorem posTuplesLe_zero (n : ℕ) : posTuplesLe 0 n = {Fin.elim0} := by
  ext v; rw [mem_posTuplesLe, Finset.mem_singleton, Subsingleton.elim v Fin.elim0]; simp

/-- Summing over `posTuplesLe 0 n` evaluates at `Fin.elim0`. -/
theorem sum_posTuplesLe_zero (n : ℕ) (G : (Fin 0 → ℕ) → ℕ) :
    ∑ v ∈ posTuplesLe 0 n, G v = G Fin.elim0 := by rw [posTuplesLe_zero, Finset.sum_singleton]

/-- Summing over `posTuplesLe (s + 1) n` peels off `i ∈ Finset.Icc 1 n` and
`posTuplesLe s (n - i)`. -/
theorem sum_posTuplesLe_succ (s n : ℕ) (G : (Fin (s + 1) → ℕ) → ℕ) :
    ∑ v ∈ posTuplesLe (s + 1) n, G v =
      ∑ i ∈ Finset.Icc 1 n, ∑ tail ∈ posTuplesLe s (n - i), G (Fin.cons i tail) := by
  rw [Finset.sum_sigma']; symm
  refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
    (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨hi, htail⟩ := Finset.mem_sigma.mp hp; obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    obtain ⟨htpos, htsum⟩ := mem_posTuplesLe.mp htail
    exact mem_posTuplesLe.mpr ⟨fun j ↦ Fin.cases hi1 htpos j, by rw [Fin.sum_cons]; omega⟩
  · rcases p₁ with ⟨i₁, t₁⟩; rcases p₂ with ⟨i₂, t₂⟩
    have hhead : i₁ = i₂ := by simpa using congrFun heq 0
    have htail : t₁ = t₂ := funext fun j ↦ by simpa using congrFun heq j.succ
    subst hhead htail; rfl
  · obtain ⟨hvpos, hvsum⟩ := mem_posTuplesLe.mp hv
    have hvsum' : v 0 + ∑ j, Fin.tail v j ≤ n := (Fin.sum_univ_succ v).symm.trans_le hvsum
    refine ⟨⟨v 0, Fin.tail v⟩, Finset.mem_sigma.mpr ?_, Fin.cons_self_tail v⟩; dsimp only
    exact ⟨Finset.mem_Icc.mpr ⟨hvpos 0, by omega⟩,
      mem_posTuplesLe.mpr ⟨fun j ↦ hvpos j.succ, by omega⟩⟩

/-- Unrestricted `∑'` bridge: summing `fallingMultinomial n v.1 * F v.1` over all positive tuples
equals the finite sum over `posTuplesLe m n`. -/
theorem tsum_fallingMultinomial_mul_eq_sum_posTuplesLe {m : ℕ} (n : ℕ) (F : (Fin m → ℕ) → ℕ) :
    (∑' v : {v : Fin m → ℕ // ∀ j, 1 ≤ v j}, fallingMultinomial n v.1 * F v.1) =
      ∑ v ∈ posTuplesLe m n, fallingMultinomial n v * F v := by
  let S : Finset {v : Fin m → ℕ // ∀ j, 1 ≤ v j} := (posTuplesLe m n).subtype fun v ↦ ∀ j, 1 ≤ v j
  have hzero : ∀ x ∉ S, fallingMultinomial n x.1 * F x.1 = 0 := fun x hx ↦ by
    have hnot : ¬ ∑ j, x.1 j ≤ n := fun hle ↦
      hx (Finset.mem_subtype.mpr (mem_posTuplesLe.mpr ⟨x.2, hle⟩))
    rw [fallingMultinomial_eq_zero_of_lt (not_le.mp hnot), zero_mul]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (mem_posTuplesLe.mp hv).1⟩, Finset.mem_subtype.mpr hv, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Flattened permutations with leading entries in separate runs -/

/-- Flattened permutations on `Fin M` with `k` runs whose first `s` entries lie in separate runs.
-/
def flattenedPermsSepRuns (M k s : ℕ) : Finset (Equiv.Perm (Fin M)) :=
  (flattenedPermsOfRuns M k).filter fun σ : Equiv.Perm (Fin M) ↦
    ∀ i j : Fin M, (σ i).1 < s → (σ j).1 < s → i ≠ j →
      runIndex (σ : Fin M → Fin M) i ≠ runIndex (σ : Fin M → Fin M) j

/-- Definitional expansion of `flattenedPermsSepRuns`. -/
theorem flattenedPermsSepRuns_def (M k s : ℕ) : flattenedPermsSepRuns M k s =
    (flattenedPermsOfRuns M k).filter fun σ : Equiv.Perm (Fin M) ↦
      ∀ i j : Fin M, (σ i).1 < s → (σ j).1 < s → i ≠ j →
        runIndex (σ : Fin M → Fin M) i ≠ runIndex (σ : Fin M → Fin M) j := by rfl

/-- Membership characterization for `flattenedPermsSepRuns`. -/
@[simp, grind =]
theorem mem_flattenedPermsSepRuns {M k s : ℕ} {σ : Equiv.Perm (Fin M)} :
    σ ∈ flattenedPermsSepRuns M k s ↔ σ ∈ flattenedPermsOfRuns M k ∧
      ∀ i j : Fin M, (σ i).1 < s → (σ j).1 < s → i ≠ j →
        runIndex (σ : Fin M → Fin M) i ≠ runIndex (σ : Fin M → Fin M) j := by
  rw [flattenedPermsSepRuns_def, Finset.mem_filter]

/-- The count $f^{(s)}(M, k)$ of flattened permutations with first `s` entries in separate
runs. -/
def flattenedPermSepCount (M k s : ℕ) : ℕ := (flattenedPermsSepRuns M k s).card

/-- Definitional expansion of `flattenedPermSepCount`. -/
theorem flattenedPermSepCount_def (M k s : ℕ) :
    flattenedPermSepCount M k s = (flattenedPermsSepRuns M k s).card := by rfl

/-- $\mathbf{1}_r$-insertion flattened parking functions on `[M]` with `k` runs in which no two
distinct values in `{1, …, s}` share a run. -/
def flatInsSepRuns (M r k s : ℕ) : Finset (Fin (M + (oneMultiset r).card) → ℕ) :=
  (flatInsertionPFOfRuns M (oneMultiset r) k).filter fun w ↦
    ∀ i j, w i ≤ s → w j ≤ s → runIndex w i = runIndex w j → w i = w j

/-- Definitional expansion of `flatInsSepRuns`. -/
theorem flatInsSepRuns_def (M r k s : ℕ) : flatInsSepRuns M r k s =
    (flatInsertionPFOfRuns M (oneMultiset r) k).filter fun w ↦
      ∀ i j, w i ≤ s → w j ≤ s → runIndex w i = runIndex w j → w i = w j := by rfl

/-- Membership characterization for `flatInsSepRuns`. -/
@[simp, grind =]
theorem mem_flatInsSepRuns {M r k s : ℕ} {w : Fin (M + (oneMultiset r).card) → ℕ} :
    w ∈ flatInsSepRuns M r k s ↔ w ∈ flatInsertionPFOfRuns M (oneMultiset r) k ∧
      ∀ i j, w i ≤ s → w j ≤ s → runIndex w i = runIndex w j → w i = w j := by
  rw [flatInsSepRuns_def, Finset.mem_filter]

/-- The count $f^{(s)}(\mathbf{1}_r; M, k)$ of `flatInsSepRuns M r k s`. -/
def flatInsSepCount (r M k s : ℕ) : ℕ := (flatInsSepRuns M r k s).card

/-- Definitional expansion of `flatInsSepCount`. -/
theorem flatInsSepCount_def (r M k s : ℕ) :
    flatInsSepCount r M k s = (flatInsSepRuns M r k s).card := by rfl

/-- Subfamily of `flatInsSepRuns M r k s` in which all occurrences of `1` lie in the same run. -/
def flatInsSepRunsSameOne (M r k s : ℕ) : Finset (Fin (M + (oneMultiset r).card) → ℕ) :=
  (flatInsSepRuns M r k s).filter fun w ↦ ∀ i j, w i = 1 → w j = 1 → runIndex w i = runIndex w j

/-- Definitional expansion of `flatInsSepRunsSameOne`. -/
theorem flatInsSepRunsSameOne_def (M r k s : ℕ) : flatInsSepRunsSameOne M r k s =
    (flatInsSepRuns M r k s).filter fun w ↦
      ∀ i j, w i = 1 → w j = 1 → runIndex w i = runIndex w j := by rfl

/-- Membership characterization for `flatInsSepRunsSameOne`. -/
@[simp, grind =]
theorem mem_flatInsSepRunsSameOne {M r k s : ℕ} {w : Fin (M + (oneMultiset r).card) → ℕ} :
    w ∈ flatInsSepRunsSameOne M r k s ↔
      w ∈ flatInsSepRuns M r k s ∧ ∀ i j, w i = 1 → w j = 1 → runIndex w i = runIndex w j := by
  rw [flatInsSepRunsSameOne_def, Finset.mem_filter]

/-- The count $g^{(s)}(\mathbf{1}_r; M, k)$ of `flatInsSepRunsSameOne M r k s`. -/
def flatInsSepSameOneCount (r M k s : ℕ) : ℕ := (flatInsSepRunsSameOne M r k s).card

/-- Definitional expansion of `flatInsSepSameOneCount`. -/
theorem flatInsSepSameOneCount_def (r M k s : ℕ) :
    flatInsSepSameOneCount r M k s = (flatInsSepRunsSameOne M r k s).card := by rfl

/-- Subfamily of `flatInsSepRuns M r k s` with all `r + 1` ones in pairwise distinct runs. -/
def flatInsSepRunsDistinctOnes (M r k s : ℕ) : Finset (Fin (M + (oneMultiset r).card) → ℕ) :=
  (flatInsSepRuns M r k s).filter fun w ↦
    ∀ i j, w i = 1 → w j = 1 → i ≠ j → runIndex w i ≠ runIndex w j

/-- Definitional expansion of `flatInsSepRunsDistinctOnes`. -/
theorem flatInsSepRunsDistinctOnes_def (M r k s : ℕ) : flatInsSepRunsDistinctOnes M r k s =
    (flatInsSepRuns M r k s).filter fun w ↦
      ∀ i j, w i = 1 → w j = 1 → i ≠ j → runIndex w i ≠ runIndex w j := by rfl

/-- Membership characterization for `flatInsSepRunsDistinctOnes`. -/
@[simp, grind =]
theorem mem_flatInsSepRunsDistinctOnes {M r k s : ℕ} {w : Fin (M + (oneMultiset r).card) → ℕ} :
    w ∈ flatInsSepRunsDistinctOnes M r k s ↔ w ∈ flatInsSepRuns M r k s ∧
      ∀ i j, w i = 1 → w j = 1 → i ≠ j → runIndex w i ≠ runIndex w j := by
  rw [flatInsSepRunsDistinctOnes_def, Finset.mem_filter]

/-- The count $h^{(s)}(\mathbf{1}_r; M, k)$ of `flatInsSepRunsDistinctOnes M r k s`. -/
def flatInsSepDistinctOnesCount (r M k s : ℕ) : ℕ := (flatInsSepRunsDistinctOnes M r k s).card

/-- Definitional expansion of `flatInsSepDistinctOnesCount`. -/
theorem flatInsSepDistinctOnesCount_def (r M k s : ℕ) :
    flatInsSepDistinctOnesCount r M k s = (flatInsSepRunsDistinctOnes M r k s).card := by rfl

/-- The finset of 1-based run indices of `w` that contain at least one occurrence of `1`. -/
def oneRunIndices {L : ℕ} (w : Fin L → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ w i = 1).image (runIndex w)

/-- Definitional expansion of `oneRunIndices`. -/
theorem oneRunIndices_def {L : ℕ} (w : Fin L → ℕ) :
    oneRunIndices w = (Finset.univ.filter fun i : Fin L ↦ w i = 1).image (runIndex w) := by rfl

/-- Membership characterization for `oneRunIndices`. -/
@[simp, grind =]
theorem mem_oneRunIndices {L : ℕ} {w : Fin L → ℕ} {a : ℕ} :
    a ∈ oneRunIndices w ↔ ∃ i : Fin L, w i = 1 ∧ runIndex w i = a := by simp [oneRunIndices_def]

/-- The number of distinct runs of `w` containing at least one occurrence of `1`. -/
def oneRunCount {L : ℕ} (w : Fin L → ℕ) : ℕ := (oneRunIndices w).card

/-- Definitional expansion of `oneRunCount`. -/
theorem oneRunCount_def {L : ℕ} (w : Fin L → ℕ) : oneRunCount w = (oneRunIndices w).card := by rfl

/-- Requiring only the single smallest entry `0` to be in its own run among `{0}` is vacuous. -/
@[simp, grind =]
theorem flattenedPermsSepRuns_one (M k : ℕ) :
    flattenedPermsSepRuns M k 1 = flattenedPermsOfRuns M k := by
  ext σ; rw [mem_flattenedPermsSepRuns, and_iff_left_iff_imp]
  exact fun _ _ _ hi hj hij ↦ False.elim (hij (σ.injective (Fin.ext (by omega))))

/-- Base `s = 1`: `flattenedPermSepCount M k 1 = flattenedPermCount M k`. -/
@[simp, grind =]
theorem flattenedPermSepCount_one (M k : ℕ) :
    flattenedPermSepCount M k 1 = flattenedPermCount M k := by
  rw [flattenedPermSepCount_def, flattenedPermsSepRuns_one, flattenedPermCount_def]

/-- When `M ≥ 1` and `k = 0`, `flattenedPermSepCount (M + 1) 0 s = 0`. -/
@[simp]
theorem flattenedPermSepCount_succ_zero (M s : ℕ) : flattenedPermSepCount (M + 1) 0 s = 0 := by
  rw [flattenedPermSepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ; have hzero := flattenedPermCount_succ_zero M
  rw [flattenedPermCount_def, Finset.card_eq_zero] at hzero
  exact Finset.notMem_empty σ (hzero ▸ (mem_flattenedPermsSepRuns.mp hσ).1)

private lemma card_insert_zero_sep {N a : ℕ} {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) :
    (insert (0 : Fin (N + 1)) S).card = a + 1 := by
  rw [Finset.card_insert_of_notMem h0, hS]

private lemma card_compl_insert_zero_sep {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    {S : Finset (Fin (N + 1))} (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) :
    (insert (0 : Fin (N + 1)) S)ᶜ.card = b + 1 := by
  rw [Finset.card_compl, Fintype.card_fin, card_insert_zero_sep h0 hS]; omega

private lemma compl_orderEmb_apply_lt {N a b s : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (hsb : s < b + 1) (hsN : s + 1 < N + 1) {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) (hU : ∀ x ∈ S, s + 2 ≤ x.1) :
    ∀ (t : ℕ) (ht : t < s + 1), (((insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin
      (card_compl_insert_zero_sep hLM h0 hS)) ⟨t, lt_of_lt_of_le ht hsb⟩).1 = t + 1 := by
  set hAc := card_compl_insert_zero_sep hLM h0 hS
  set e := (insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc
  have hmem_c : ∀ (m : ℕ) (hm : m < s + 1), (⟨m + 1, by omega⟩ : Fin (N + 1)) ∈ Set.range e :=
    fun m hm ↦ by
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_compl, Finset.mem_insert, not_or]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; simp at this,
        fun hS' ↦ by have := hU _ hS'; dsimp at this; omega⟩
  intro t ht; induction t with
  | zero =>
    obtain ⟨k, hk⟩ := hmem_c 0 ht
    have hle : (e ⟨0, lt_of_lt_of_le ht hsb⟩).1 ≤ 1 := by
      simpa [hk] using Fin.le_def.mp (e.monotone (Fin.zero_le k))
    have hmem0 := Finset.orderEmbOfFin_mem (insert (0 : Fin (N + 1)) S)ᶜ hAc
      ⟨0, lt_of_lt_of_le ht hsb⟩
    have hne0 : (e ⟨0, lt_of_lt_of_le ht hsb⟩).1 ≠ 0 := fun hv ↦
      (Finset.mem_compl.mp hmem0) ((Fin.ext hv : e _ = 0).symm ▸ Finset.mem_insert_self 0 S)
    omega
  | succ t ih =>
    have ht' : t < s + 1 := Nat.lt_of_succ_lt ht; have hprev := ih ht'
    have hlt_step := Fin.lt_def.mp (e.strictMono
      (show (⟨t, lt_of_lt_of_le ht' hsb⟩ : Fin (b + 1)) < ⟨t + 1, lt_of_lt_of_le ht hsb⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self t)))
    obtain ⟨k, hk⟩ := hmem_c (t + 1) ht
    have htk : t < k.1 := Fin.lt_def.mp (show (⟨t, lt_of_lt_of_le ht' hsb⟩ : Fin (b + 1)) < k from
      e.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [hprev, hk]; simp)))
    have hle : (e ⟨t + 1, lt_of_lt_of_le ht hsb⟩).1 ≤ t + 2 := by
      simpa [hk] using Fin.le_def.mp (e.monotone
        (show (⟨t + 1, lt_of_lt_of_le ht hsb⟩ : Fin (b + 1)) ≤ k from Fin.le_def.mpr htk))
    omega

private lemma compl_orderEmb_val_lt_iff {N a b s : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (hsb : s < b + 1) (hsN : s + 1 < N + 1) {S : Finset (Fin (N + 1))}
    (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a) (hU : ∀ x ∈ S, s + 2 ≤ x.1) (j : Fin (b + 1)) :
    (((insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin
      (card_compl_insert_zero_sep hLM h0 hS)) j).1 < s + 2 ↔ j.1 < s + 1 := by
  have happly := compl_orderEmb_apply_lt hLM hsb hsN h0 hS hU
  set hAc := card_compl_insert_zero_sep hLM h0 hS
  set e := (insert (0 : Fin (N + 1)) S)ᶜ.orderEmbOfFin hAc
  by_cases hj : j.1 < s + 1
  · have heq : (e ⟨j.1, lt_of_lt_of_le hj hsb⟩).1 = j.1 + 1 := happly j.1 hj
    rw [show (⟨j.1, lt_of_lt_of_le hj hsb⟩ : Fin (b + 1)) = j from Fin.ext rfl] at heq
    exact ⟨fun _ ↦ hj, fun _ ↦ by omega⟩
  · have hs_eq := happly s (Nat.lt_succ_self s)
    have he_lt : (e ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) hsb⟩).1 < (e j).1 :=
      Fin.lt_def.mp (e.strictMono (Fin.mk_lt_mk.mpr (by omega)))
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h hj⟩

private noncomputable def glueSepPerm {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (S : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
    (π : Equiv.Perm (Fin (b + 1))) : Equiv.Perm (Fin (N + 1)) :=
  let hA := card_insert_zero_sep h0 hS; let hAc := card_compl_insert_zero_sep hLM h0 hS
  let u := (insert (0 : Fin (N + 1)) S).orderEmbOfFin hA
  let v := destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π
  have hinj : Function.Injective (Fin.append u v ∘ Fin.cast hLM.symm) := by
    refine Function.Injective.comp (fun x y hxy ↦ ?_) (Fin.cast_injective hLM.symm)
    cases x using Fin.addCases <;> cases y using Fin.addCases
    · exact congrArg (Fin.castAdd (b + 1))
        (u.injective (by simpa only [Fin.append_left] using hxy))
    · simp only [Fin.append_left, Fin.append_right, u, v] at hxy
      exact False.elim ((Finset.mem_compl.mp (destandardizePerm_mem _ hAc π _))
        (hxy ▸ Finset.orderEmbOfFin_mem _ hA _))
    · simp only [Fin.append_left, Fin.append_right, u, v] at hxy
      exact False.elim ((Finset.mem_compl.mp (destandardizePerm_mem _ hAc π _))
        (hxy.symm ▸ Finset.orderEmbOfFin_mem _ hA _))
    · exact congrArg (Fin.natAdd (a + 1)) (destandardizePerm_injective_word _ hAc π
        (by simpa only [Fin.append_right] using hxy))
  Equiv.ofBijective (Fin.append u v ∘ Fin.cast hLM.symm) (Finite.injective_iff_bijective.mp hinj)

private lemma glueSepPerm_apply_cast {N a b : ℕ} (hLM : (a + 1) + (b + 1) = N + 1)
    (S : Finset (Fin (N + 1))) (h0 : (0 : Fin (N + 1)) ∉ S) (hS : S.card = a)
    (π : Equiv.Perm (Fin (b + 1))) (x : Fin ((a + 1) + (b + 1))) :
    glueSepPerm hLM S h0 hS π (Fin.cast hLM x) =
      Fin.append ((insert (0 : Fin (N + 1)) S).orderEmbOfFin (card_insert_zero_sep h0 hS))
        (destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ
          (card_compl_insert_zero_sep hLM h0 hS) π) x := by
  change (Fin.append _ _) (Fin.cast hLM.symm (Fin.cast hLM x)) = _; simp

private lemma flattenedPermSepCount_step (s k n : ℕ) :
    flattenedPermSepCount (n + (s + 1) + 1) k (s + 2) =
      ∑ i ∈ Finset.Icc 1 n,
        n.choose i * flattenedPermSepCount ((n - i) + s + 1) (k - 1) (s + 1) := by
  by_cases hk : k ≤ 1
  · have hzero : flattenedPermSepCount (n + (s + 1) + 1) k (s + 2) = 0 := by
      rw [flattenedPermSepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ; obtain ⟨hruns, hsep⟩ := mem_flattenedPermsSepRuns.mp hσ
      have hrc := (mem_flattenedPermsOfRuns.mp hruns).2
      let p₀ := σ.symm ⟨0, by omega⟩; let p₁ := σ.symm ⟨1, by omega⟩
      have hp0 : (σ p₀).1 = 0 := by simp [p₀]
      have hp1 : (σ p₁).1 = 1 := by simp [p₁]
      have := hsep p₀ p₁ (by omega) (by omega) fun h ↦ by rw [h] at hp0; omega
      have := one_le_runIndex (σ : Fin _ → Fin _) p₀
      have := (runIndex_le_runCount (σ : Fin _ → Fin _) p₀).trans_eq hrc
      have := one_le_runIndex (σ : Fin _ → Fin _) p₁
      have := (runIndex_le_runCount (σ : Fin _ → Fin _) p₁).trans_eq hrc; omega
    rw [hzero]; symm; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show k - 1 = 0 by omega, flattenedPermSepCount_succ_zero, mul_zero]
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.zero_add, Finset.Icc_eq_empty (show ¬ 1 ≤ 0 by decide), Finset.sum_empty]
      rw [flattenedPermSepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ; obtain ⟨hruns, hsep⟩ := mem_flattenedPermsSepRuns.mp hσ
      have hlen2 := two_le_firstRunLen_of_isFlattened (mem_flattenedPermsOfRuns.mp hruns).1
      let z1 : Fin (s + 2) := ⟨1, by omega⟩
      have hr1 := (runIndex_eq_one_iff_lt_firstRunLen (σ : Fin _ → Fin _) z1).mpr
        (show 1 < firstRunLen _ by omega)
      exact hsep 0 z1 (σ 0).isLt (σ z1).isLt
        (fun h ↦ by have := congrArg Fin.val h; simp [z1] at this)
        ((runIndex_zero _).trans hr1.symm)
    · let N := n + s + 1
      rw [show n + (s + 1) + 1 = N + 1 by omega, flattenedPermSepCount_def]
      let U : Finset (Fin (N + 1)) := Finset.univ.filter fun x : Fin (N + 1) ↦ s + 2 ≤ x.1
      have hU_card : U.card = n := by
        let f : Fin n → Fin (N + 1) := fun t ↦ ⟨t.1 + (s + 2), by have := t.isLt; omega⟩
        have heqU : U = Finset.univ.image f := by
          ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          exact ⟨fun hx ↦ ⟨⟨x.1 - (s + 2), by have := x.isLt; omega⟩, Fin.ext (by dsimp; omega)⟩,
            fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp; omega⟩
        rw [heqU, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ Fin.ext
          (by have := congrArg Fin.val h; dsimp [f] at this; omega)),
          Finset.card_univ, Fintype.card_fin]
      have hpart : (flattenedPermsSepRuns (N + 1) k (s + 2)).card =
          ∑ i ∈ Finset.Icc 1 n, ((flattenedPermsSepRuns (N + 1) k (s + 2)).filter
            fun σ : Equiv.Perm (Fin (N + 1)) ↦
              firstRunLen (σ : Fin _ → Fin _) = i + 1).card := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun σ : Equiv.Perm (Fin (N + 1)) ↦ firstRunLen (σ : Fin _ → Fin _) - 1)
          (s := flattenedPermsSepRuns (N + 1) k (s + 2)) (t := Finset.Icc 1 n) (fun σ hσ ↦ by
            obtain ⟨hruns, hsep⟩ := mem_flattenedPermsSepRuns.mp hσ
            have hflat := (mem_flattenedPermsOfRuns.mp hruns).1
            have hσ0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
            have hge2 := two_le_firstRunLen_of_isFlattened hflat
            let R₁ := Finset.univ.filter fun idx : Fin (N + 1) ↦
              runIndex (σ : Fin _ → Fin _) idx = 1
            have himg_sub : (R₁.erase 0).image σ ⊆ U := fun y hy ↦ by
              obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hne0, hidx_R⟩ := Finset.mem_erase.mp hidx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp fun hlt ↦ ?_⟩
              exact hsep idx 0 hlt (by rw [hσ0]; simp) hne0
                ((Finset.mem_filter.mp hidx_R).2.trans (runIndex_zero _).symm)
            have hc1 := Finset.card_le_card himg_sub
            rw [Finset.card_image_of_injective _ σ.injective, Finset.card_erase_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, runIndex_zero _⟩),
              hU_card, ← firstRunLen_def] at hc1
            rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only; omega)]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
        ext σ; simp only [Finset.mem_filter]; refine and_congr_right fun hσ ↦ ?_
        have := two_le_firstRunLen_of_isFlattened
          (mem_flattenedPermsOfRuns.mp (mem_flattenedPermsSepRuns.mp hσ).1).1; omega
      rw [hpart]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi; let b := (n - i) + s
      have hLM : (i + 1) + (b + 1) = N + 1 := by omega
      have hsb : s < b + 1 := by omega
      have hsN : s + 1 < N + 1 := by omega
      have h0_pow : ∀ {T}, T ∈ U.powersetCard i → (0 : Fin (N + 1)) ∉ T := fun hT h0m ↦ by
        have := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 h0m)).2; simp at this
      rw [show (n - i) + s + 1 = b + 1 from rfl, flattenedPermSepCount_def, ← hU_card,
        ← Finset.card_powersetCard, ← Finset.card_product]; symm
      refine Finset.card_bij
        (fun p hp ↦ glueSepPerm hLM p.1 (h0_pow (Finset.mem_product.mp hp).1)
          (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 p.2)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun σ hσ ↦ ?_)
      · obtain ⟨hSpow, hπ_sep⟩ := Finset.mem_product.mp hp
        obtain ⟨hsubU, hS⟩ := Finset.mem_powersetCard.mp hSpow
        have hU_mem : ∀ x ∈ p.1, s + 2 ≤ x.1 := fun x hx ↦ (Finset.mem_filter.mp (hsubU hx)).2
        have h0 := h0_pow hSpow
        obtain ⟨hπ_runs, hπ_s⟩ := mem_flattenedPermsSepRuns.mp hπ_sep
        obtain ⟨hπ_flat, hπ_rc⟩ := mem_flattenedPermsOfRuns.mp hπ_runs
        have hπ0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hπ_flat)
        let hA := card_insert_zero_sep h0 hS; let hAc := card_compl_insert_zero_sep hLM h0 hS
        let u := (insert (0 : Fin (N + 1)) p.1).orderEmbOfFin hA
        let v := destandardizePerm (insert (0 : Fin (N + 1)) p.1)ᶜ hAc p.2
        have hu0 : u 0 = 0 := by
          obtain ⟨j, hj⟩ : (0 : Fin (N + 1)) ∈ Set.range u := by
            rw [Finset.range_orderEmbOfFin]; simp
          exact le_antisymm (hj ▸ u.monotone (Fin.zero_le j)) (Fin.zero_le _)
        have hv0_val : (v 0).1 = 1 := by
          dsimp only [v]; rw [destandardizePerm_apply, hπ0]
          exact compl_orderEmb_apply_lt hLM hsb hsN h0 hS hU_mem 0 (Nat.succ_pos s)
        obtain ⟨x₀, hx₀⟩ : p.1.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨jx₀, rfl⟩ : x₀ ∈ Set.range u := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hx₀
        have hulast := (hU_mem _ hx₀).trans (Fin.le_def.mp (u.monotone (Fin.le_last jx₀)))
        have hlt_uv : v 0 < u (Fin.last i) := Fin.lt_def.mpr (by omega)
        have hcomp : ((glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) ∘ Fin.cast hLM) =
            Fin.append u v := funext (glueSepPerm_apply_cast hLM p.1 h0 hS p.2)
        have hu_ru : runCount u = 1 :=
          (runCount_eq_one_iff_monotone (Nat.succ_pos i) u).mpr u.monotone
        have hflat : IsFlattened (glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) := by
          rw [← isFlattened_comp_cast hLM, hcomp]
          exact isFlattened_append_of_monotone u.monotone (hu0.symm ▸ Fin.zero_le _) hlt_uv
            ((isFlattened_destandardizePerm _ hAc p.2).mpr hπ_flat)
        have hrc : runCount (glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) = k := by
          rw [← runCount_comp_cast hLM, hcomp, runCount_append_of_lt hlt_uv, hu_ru,
            runCount_destandardizePerm _ hAc p.2, hπ_rc]; omega
        have hfrl : firstRunLen (glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) = i + 1 := by
          rw [← firstRunLen_comp_cast hLM, hcomp]
          exact firstRunLen_append_of_monotone_of_lt u.monotone hlt_uv
        refine Finset.mem_filter.mpr ⟨mem_flattenedPermsSepRuns.mpr
          ⟨mem_flattenedPermsOfRuns.mpr ⟨hflat, hrc⟩, fun q₁ q₂ hq₁ hq₂ hne_q ↦ ?_⟩, hfrl⟩
        let x₁ := Fin.cast hLM.symm q₁; let x₂ := Fin.cast hLM.symm q₂
        have hx1 : q₁ = Fin.cast hLM x₁ := Fin.ext rfl
        have hx2 : q₂ = Fin.cast hLM x₂ := Fin.ext rfl
        have hne_x : x₁ ≠ x₂ := fun h ↦ hne_q (by rw [hx1, hx2, h])
        rw [hx1] at hq₁ ⊢; rw [hx2] at hq₂ ⊢; rw [glueSepPerm_apply_cast] at hq₁ hq₂
        rw [show runIndex (glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) (Fin.cast hLM x₁) =
              runIndex (Fin.append u v) x₁ by rw [← hcomp, runIndex_comp_cast],
            show runIndex (glueSepPerm hLM p.1 h0 hS p.2 : Fin _ → Fin _) (Fin.cast hLM x₂) =
              runIndex (Fin.append u v) x₂ by rw [← hcomp, runIndex_comp_cast]]
        revert hq₁ hq₂ hne_x
        refine Fin.addCases (fun ix₁ ↦ Fin.addCases (fun ix₂ ↦ ?_) (fun jx₂ ↦ ?_) x₂)
          (fun jx₁ ↦ Fin.addCases (fun ix₂ ↦ ?_) (fun jx₂ ↦ ?_) x₂) x₁
        · intro hq₁ hq₂ hne_x; simp only [Fin.append_left] at hq₁ hq₂
          change (u ix₁).1 < s + 2 at hq₁; change (u ix₂).1 < s + 2 at hq₂
          have hix : ∀ idx : Fin (i + 1), (u idx).1 < s + 2 → idx = 0 := fun idx hlt ↦ by
            rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem _ hA idx) with h0eq | hSm
            · exact u.injective (h0eq.trans hu0.symm)
            · have := hU_mem (u idx) hSm; omega
          exact False.elim (hne_x (by rw [hix ix₁ hq₁, hix ix₂ hq₂]))
        · intro _ _ _; rw [runIndex_append_castAdd_of_lt hlt_uv,
            runIndex_append_natAdd_of_lt hlt_uv, hu_ru]
          have := (runIndex_le_runCount u ix₁).trans_eq hu_ru
          have := one_le_runIndex v jx₂; omega
        · intro _ _ _; rw [runIndex_append_natAdd_of_lt hlt_uv,
            runIndex_append_castAdd_of_lt hlt_uv, hu_ru]
          have := (runIndex_le_runCount u ix₂).trans_eq hu_ru
          have := one_le_runIndex v jx₁; omega
        · intro hq₁ hq₂ hne_x; simp only [Fin.append_right, destandardizePerm_apply] at hq₁ hq₂
          rw [compl_orderEmb_val_lt_iff hLM hsb hsN h0 hS hU_mem] at hq₁ hq₂
          rw [runIndex_append_natAdd_of_lt hlt_uv, runIndex_append_natAdd_of_lt hlt_uv,
            runIndex_destandardizePerm, runIndex_destandardizePerm]
          have := hπ_s jx₁ jx₂ hq₁ hq₂ fun h ↦ hne_x (congrArg (Fin.natAdd (i + 1)) h); omega
      · have h0_1 := h0_pow (Finset.mem_product.mp hp₁).1
        have hS_1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
        have h0_2 := h0_pow (Finset.mem_product.mp hp₂).1
        have hS_2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
        have hmem_ins : ∀ (T : Finset (Fin (N + 1))) (h0T : 0 ∉ T) (hST : T.card = i)
            (π : Equiv.Perm (Fin (b + 1))) (x : Fin (N + 1)),
            x ∈ insert (0 : Fin (N + 1)) T ↔ ∃ idx : Fin (i + 1),
              glueSepPerm hLM T h0T hST π (Fin.cast hLM (Fin.castAdd (b + 1) idx)) = x := by
          intro T h0T hST π x; simp only [glueSepPerm_apply_cast, Fin.append_left]
          change x ∈ insert 0 T ↔ x ∈ Set.range ((insert 0 T).orderEmbOfFin _)
          rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
        have hins_eq : insert (0 : Fin (N + 1)) p₁.1 = insert (0 : Fin (N + 1)) p₂.1 := by
          ext x; rw [hmem_ins p₁.1 h0_1 hS_1 p₁.2, hmem_ins p₂.1 h0_2 hS_2 p₂.2, heq]
        have hp12 : p₁.1 = p₂.1 := by
          simpa only [Finset.erase_insert h0_1, Finset.erase_insert h0_2] using
            congrArg (fun T : Finset (Fin (N + 1)) ↦ T.erase 0) hins_eq
        rcases p₁ with ⟨S₁, π₁⟩; rcases p₂ with ⟨S₂, π₂⟩; dsimp only at hp12; subst hp12
        refine Prod.ext rfl (destandardizePerm_injective (insert (0 : Fin (N + 1)) S₁)ᶜ
          (card_compl_insert_zero_sep hLM h0_1 hS_1) (funext fun j ↦ ?_))
        simpa only [glueSepPerm_apply_cast, Fin.append_right] using
          DFunLike.congr_fun heq (Fin.cast hLM (Fin.natAdd (i + 1) j))
      · obtain ⟨hσ_sep, hfrl⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hσ_runs, hsep⟩ := mem_flattenedPermsSepRuns.mp hσ_sep
        obtain ⟨hflat, hrc⟩ := mem_flattenedPermsOfRuns.mp hσ_runs
        have hσ0 := apply_zero_eq_zero_of_mem_flattenedPerms (mem_flattenedPerms.mpr hflat)
        let u : Fin (i + 1) → Fin (N + 1) := fun idx ↦ σ (Fin.cast hLM (Fin.castAdd (b + 1) idx))
        let v : Fin (b + 1) → Fin (N + 1) := fun j ↦ σ (Fin.cast hLM (Fin.natAdd (i + 1) j))
        have happ : Fin.append u v = (σ : Fin (N + 1) → Fin (N + 1)) ∘ Fin.cast hLM := by
          funext x; cases x using Fin.addCases <;> simp [u, v]
        obtain ⟨hu_mono, hlt_uv⟩ := monotone_and_lt_of_firstRunLen_append_eq
          (by rw [happ, firstRunLen_comp_cast]; exact hfrl)
        have hu_inj : Function.Injective u := fun i₁ i₂ h ↦
          Fin.ext (by simpa using congrArg Fin.val (σ.injective h))
        have hv_inj : Function.Injective v := fun j₁ j₂ h ↦
          Fin.ext (by have hv := congrArg Fin.val (σ.injective h); simp at hv; omega)
        have hu0 : u 0 = 0 := by
          change σ (Fin.cast hLM (Fin.castAdd (b + 1) 0)) = 0
          rw [show Fin.cast hLM (Fin.castAdd (b + 1) (0 : Fin (i + 1))) = 0 from Fin.ext rfl, hσ0]
        let A : Finset (Fin (N + 1)) := Finset.univ.image u; let S := A.erase 0
        have h0_mem_A : (0 : Fin (N + 1)) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hu0⟩
        have hins_S : insert (0 : Fin (N + 1)) S = A := Finset.insert_erase h0_mem_A
        have h0_not_S : (0 : Fin (N + 1)) ∉ S := Finset.notMem_erase 0 A
        have hS_card : S.card = i := by
          rw [Finset.card_erase_of_mem h0_mem_A, Finset.card_image_of_injective _ hu_inj,
            Finset.card_univ, Fintype.card_fin]; rfl
        have hS_sub_U : S ⊆ U := fun y hy ↦ by
          obtain ⟨hne0, hyA⟩ := Finset.mem_erase.mp hy
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hyA
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp fun hlt ↦ ?_⟩
          have hp_ne : Fin.cast hLM (Fin.castAdd (b + 1) idx) ≠ 0 := fun h ↦
            hne0 (by change σ _ = 0; rw [h, hσ0])
          have hri_p :
              runIndex (σ : Fin _ → Fin _) (Fin.cast hLM (Fin.castAdd (b + 1) idx)) = 1 :=
            (runIndex_eq_one_iff_lt_firstRunLen _ _).mpr (by rw [hfrl]; exact idx.isLt)
          exact hsep _ 0 hlt (by rw [hσ0]; simp) hp_ne (hri_p.trans (runIndex_zero _).symm)
        have hU_mem : ∀ x ∈ S, s + 2 ≤ x.1 := fun x hx ↦ (Finset.mem_filter.mp (hS_sub_U hx)).2
        have hu_strict : StrictMono u := hu_mono.strictMono_of_injective hu_inj
        have hu_eq_emb : u = (insert (0 : Fin (N + 1)) S).orderEmbOfFin
            (card_insert_zero_sep h0_not_S hS_card) := by
          have hrange : Set.range (OrderEmbedding.ofStrictMono u hu_strict) =
              Set.range ((insert (0 : Fin (N + 1)) S).orderEmbOfFin
                (card_insert_zero_sep h0_not_S hS_card)) := by
            rw [Finset.range_orderEmbOfFin, hins_S]; ext x; simp [A]
          exact funext fun idx ↦ DFunLike.congr_fun
            ((OrderEmbedding.ofStrictMono u hu_strict).eq_of_range_eq hrange) idx
        have hv_mem : ∀ j, v j ∈ (insert (0 : Fin (N + 1)) S)ᶜ := fun j ↦ by
          rw [hins_S, Finset.mem_compl]; intro hm
          obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hm
          have := congrArg Fin.val (Fin.cast_injective hLM (σ.injective hidx))
          simp at this; omega
        let hAc := card_compl_insert_zero_sep hLM h0_not_S hS_card
        let π : Equiv.Perm (Fin (b + 1)) :=
          standardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc v hv_inj hv_mem
        have hv_eq_dest : destandardizePerm (insert (0 : Fin (N + 1)) S)ᶜ hAc π = v :=
          destandardizePerm_standardizePerm _ hAc v hv_inj hv_mem
        have hv_flat : IsFlattened v := isFlattened_right_of_append_of_lt hlt_uv
          (by rw [happ, isFlattened_comp_cast]; exact hflat)
        have hu_ru : runCount u = 1 :=
          (runCount_eq_one_iff_monotone (Nat.succ_pos i) u).mpr hu_mono
        have hv_rc : runCount v = k - 1 := by
          have hrc_app := runCount_append_of_lt hlt_uv
          rw [happ, runCount_comp_cast, hrc, hu_ru] at hrc_app; omega
        have hπ_runs : π ∈ flattenedPermsOfRuns (b + 1) (k - 1) := mem_flattenedPermsOfRuns.mpr
          ⟨(isFlattened_standardizePerm _ hAc v hv_inj hv_mem).mpr hv_flat,
           (runCount_standardizePerm _ hAc v hv_inj hv_mem).trans hv_rc⟩
        have hπ_sep : π ∈ flattenedPermsSepRuns (b + 1) (k - 1) (s + 1) := by
          refine mem_flattenedPermsSepRuns.mpr ⟨hπ_runs, fun j₁ j₂ hj₁ hj₂ hne_j ↦ ?_⟩
          have hvj : ∀ j, (π j).1 < s + 1 → (v j).1 < s + 2 := fun j hj ↦ by
            rw [← hv_eq_dest, destandardizePerm_apply]
            exact (compl_orderEmb_val_lt_iff hLM hsb hsN h0_not_S hS_card hU_mem (π j)).mpr hj
          have hne_ri := hsep _ _ (hvj j₁ hj₁) (hvj j₂ hj₂) fun h ↦
            hne_j (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          have hri : ∀ j, runIndex (σ : Fin _ → Fin _) (Fin.cast hLM (Fin.natAdd (i + 1) j)) =
              1 + runIndex v j := fun j ↦ by
            rw [← runIndex_comp_cast hLM, ← happ, runIndex_append_natAdd_of_lt hlt_uv, hu_ru]
          rw [hri j₁, hri j₂, ← hv_eq_dest, runIndex_destandardizePerm,
            runIndex_destandardizePerm] at hne_ri; omega
        refine ⟨(S, π), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS_sub_U, hS_card⟩,
          hπ_sep⟩, Equiv.ext fun idx ↦ ?_⟩
        conv_lhs => rw [show idx = Fin.cast hLM (Fin.cast hLM.symm idx) from Fin.ext rfl]
        rw [glueSepPerm_apply_cast, ← hu_eq_emb, hv_eq_dest, happ]; simp

/-- **Recursion for flattened permutations with the first `s + 1` entries in separate runs**:
$f^{(s + 1)}(n + s + 1, k) = \sum_{v \in \mathrm{posTuplesLe}(s, n)}
\binom{n}{v_0, \dots, v_{s - 1}} f(n + 1 - \sum_j v_j, k - s)$. -/
theorem flattenedPermSepCount_rec (s k n : ℕ) :
    flattenedPermSepCount (n + s + 1) k (s + 1) =
      ∑ v ∈ posTuplesLe s n,
        fallingMultinomial n v * flattenedPermCount (n + 1 - ∑ j, v j) (k - s) := by
  induction s generalizing k n with
  | zero => simp
  | succ s ih =>
    rw [flattenedPermSepCount_step, sum_posTuplesLe_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    rw [ih (k - 1) (n - i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    rw [fallingMultinomial_cons, Fin.sum_cons,
      show n + 1 - (i + ∑ j, tail j) = n - i + 1 - ∑ j, tail j by omega,
      show k - (s + 1) = k - 1 - s by omega, mul_assoc]

/-- Unrestricted `∑'` form of `flattenedPermSepCount_rec` over all positive `s`-tuples. -/
theorem flattenedPermSepCount_rec_tsum (s k n : ℕ) :
    flattenedPermSepCount (n + s + 1) k (s + 1) =
      ∑' v : {v : Fin s → ℕ // ∀ j, 1 ≤ v j},
        fallingMultinomial n v.1 * flattenedPermCount (n + 1 - ∑ j, v.1 j) (k - s) := by
  rw [tsum_fallingMultinomial_mul_eq_sum_posTuplesLe n
      (fun u ↦ flattenedPermCount (n + 1 - ∑ j, u j) (k - s)), flattenedPermSepCount_rec]

/-- Concrete evaluation $f^{(2)}(5, 2) = 7$. -/
theorem flattenedPermSepCount_five_two_two : flattenedPermSepCount 5 2 2 = 7 := by
  rw [show (5 : ℕ) = 3 + 1 + 1 from rfl, flattenedPermSepCount_rec 1 2 3, sum_posTuplesLe_succ]
  simp [Finset.sum_Icc_succ_top, flattenedPermCount_succ_one]

end
end Papers.arxiv_2210_14206
