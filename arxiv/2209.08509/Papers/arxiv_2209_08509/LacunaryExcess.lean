module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang and Csaba Sándor,
"Additive completition of thin sets", arXiv:2209.08509 (v1), https://arxiv.org/abs/2209.08509.
Original paper copyright (c) 2022 Jin-Hui Fang, Csaba Sándor, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2209_08509.Defs

/-!
# Positive-Integer Bridges, Super-Lacunary Asymptotics, and Truncated Excess

This module develops the foundational bridges and asymptotic lemmas for Jin-Hui Fang and
Csaba Sándor, *"Additive completition of thin sets"* (`arXiv:2209.08509v1`), inside
`Papers.arxiv_2209_08509`:

1. **Positive-integer counting and prefix-maximum bridges**: equivalence between `Set.natCount`,
   `Set.realCount`, `Set.natMaxLe`, `Set.maxLe` and `[1, n]` / `[1, x]` formulations for
   `A ⊆ Set.Ici 1`.
2. **Super-lacunary asymptotics**: doubling regularity `A(2x) / A(x) → 1`, quadratic prefix-max
   growth `a^*(x) / A(x)^2 → +∞`, penultimate counting identity `A(c a^*(x) / A(x)) = A(x) - 1`,
   and the concrete super-lacunary witness `{2 ^ (n ^ 2) | n : ℕ}`.
3. **Truncated representation excess inequalities**: pair-counting formulas for `truncSumRep` and
   `truncDiffRep`, interval-filtered `Finset.sumExcess` / `Finset.diffExcess` identities, and
   Ruzsa's sum-difference excess inequality.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2209_08509

/-! ### 1. Positive-integer counting and prefix-maximum bridges -/

section PositiveIntegerBridges

/-- If `A ⊆ Set.Ici 1` consists of positive integers, then `A.natCount 0 = 0`. -/
theorem natCount_zero_of_subset_Ici_one {A : Set ℕ} (hA : A ⊆ Set.Ici 1) :
    A.natCount 0 = 0 := by
  classical
  rw [A.natCount_zero]
  have h0 : 0 ∉ A := fun h ↦ by
    have h1 : 1 ≤ 0 := hA h
    omega
  simp [h0]

/-- For `A ⊆ Set.Ici 1`, `A.natCount n` equals `#(A ∩ [1, n])`. -/
theorem natCount_eq_ncard_Icc {A : Set ℕ} (hA : A ⊆ Set.Ici 1) (n : ℕ) :
    A.natCount n = (A ∩ Set.Icc 1 n).ncard := by
  rw [A.natCount_def]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
  exact ⟨fun ⟨ha, han⟩ ↦ ⟨ha, hA ha, han⟩, fun ⟨ha, _, han⟩ ↦ ⟨ha, han⟩⟩

/-- For `A ⊆ Set.Ici 1`, `A.realCount x` equals `#{a ∈ A | 1 ≤ (a : ℝ) ≤ x}`. -/
theorem realCount_eq_ncard_Icc_real {A : Set ℕ} (hA : A ⊆ Set.Ici 1) (x : ℝ) :
    A.realCount x = {a : ℕ | a ∈ A ∧ 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ x}.ncard := by
  rw [A.realCount_def]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha, hax⟩ ↦ ⟨ha, ?_, hax⟩, fun ⟨ha, _, hax⟩ ↦ ⟨ha, hax⟩⟩
  exact_mod_cast hA ha

/-- For `A ⊆ Set.Ici 1`, `A.natMaxLe n` equals `sSup (A ∩ [1, n])`. -/
theorem natMaxLe_eq_sSup_Icc {A : Set ℕ} (hA : A ⊆ Set.Ici 1) (n : ℕ) :
    A.natMaxLe n = sSup (A ∩ Set.Icc 1 n) := by
  rw [A.natMaxLe_def]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
  exact ⟨fun ⟨ha, han⟩ ↦ ⟨ha, hA ha, han⟩, fun ⟨ha, _, han⟩ ↦ ⟨ha, han⟩⟩

/-- For `A ⊆ Set.Ici 1`, `A.maxLe x` equals `sSup {a ∈ A | 1 ≤ (a : ℝ) ≤ x}`. -/
theorem maxLe_eq_sSup_Icc_real {A : Set ℕ} (hA : A ⊆ Set.Ici 1) (x : ℝ) :
    A.maxLe x = sSup {a : ℕ | a ∈ A ∧ 1 ≤ (a : ℝ) ∧ (a : ℝ) ≤ x} := by
  rw [A.maxLe_def]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨ha, hax⟩ ↦ ⟨ha, ?_, hax⟩, fun ⟨ha, _, hax⟩ ↦ ⟨ha, hax⟩⟩
  exact_mod_cast hA ha

/-- Whenever `A ⊆ Set.Ici 1` and `0 < A.natCount n`, `1 ≤ A.natMaxLe n`. -/
theorem one_le_natMaxLe_of_natCount_pos {A : Set ℕ} (hA : A ⊆ Set.Ici 1) {n : ℕ}
    (h : 0 < A.natCount n) : 1 ≤ A.natMaxLe n := by
  rw [A.natCount_def] at h
  exact hA (Set.natMaxLe_mem (Set.nonempty_of_ncard_ne_zero h.ne'))

private lemma nonneg_of_realCount_pos {A : Set ℕ} {x : ℝ} (h : 0 < A.realCount x) : 0 ≤ x := by
  by_contra hneg
  have h0 := A.realCount_of_neg (lt_of_not_ge hneg)
  omega

/-- Whenever `0 < A.realCount x`, `A.maxLe x ∈ A`. -/
theorem maxLe_mem_of_realCount_pos {A : Set ℕ} {x : ℝ} (h : 0 < A.realCount x) :
    A.maxLe x ∈ A := by
  have hx : 0 ≤ x := nonneg_of_realCount_pos h
  rw [A.maxLe_eq_natMaxLe_floor hx]
  rw [A.realCount_eq_natCount_floor hx, A.natCount_def] at h
  exact Set.natMaxLe_mem (Set.nonempty_of_ncard_ne_zero h.ne')

/-- For `0 ≤ x`, `(A.maxLe x : ℝ) ≤ x`. -/
theorem maxLe_le_of_nonneg (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) : (A.maxLe x : ℝ) ≤ x := by
  rw [A.maxLe_eq_natMaxLe_floor hx]
  exact (Nat.cast_le.mpr (A.natMaxLe_le ⌊x⌋₊)).trans (Nat.floor_le hx)

/-- Whenever `A ⊆ Set.Ici 1` and `0 < A.realCount x`, `1 ≤ A.maxLe x`. -/
theorem one_le_maxLe_of_realCount_pos {A : Set ℕ} (hA : A ⊆ Set.Ici 1) {x : ℝ}
    (h : 0 < A.realCount x) : 1 ≤ A.maxLe x :=
  hA (maxLe_mem_of_realCount_pos h)

/-- If `(A.maxLe x : ℝ) ≤ y ≤ x`, then `A.realCount y = A.realCount x`. -/
theorem realCount_eq_of_maxLe_le {A : Set ℕ} {x y : ℝ} (hy : (A.maxLe x : ℝ) ≤ y) (hyx : y ≤ x) :
    A.realCount y = A.realCount x := by
  have hy0 : 0 ≤ y := (Nat.cast_nonneg _).trans hy
  have hx0 : 0 ≤ x := hy0.trans hyx
  rw [A.realCount_eq_natCount_floor hy0, A.realCount_eq_natCount_floor hx0]
  rw [A.maxLe_eq_natMaxLe_floor hx0] at hy
  exact Set.natCount_eq_of_natMaxLe_le (Nat.le_floor hy) (Nat.floor_mono hyx)

end PositiveIntegerBridges

/-! ### 2. Super-lacunary asymptotics -/

section SuperLacunaryAsymptotics

private lemma le_natCount_iff_nth_le {A : Set ℕ} (hA : A.Infinite) (k n : ℕ) :
    k + 1 ≤ A.natCount n ↔ Nat.nth (· ∈ A) k ≤ n := by
  classical
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    set ak := Nat.nth (· ∈ A) k
    have hak_mem : ak ∈ A := Nat.nth_mem_of_infinite hA k
    have hak_pos : 1 ≤ ak := by omega
    have hsucc : A.natCount ak = A.natCount (ak - 1) + 1 := by
      have hs := A.natCount_succ (ak - 1)
      rw [Nat.sub_add_cancel hak_pos] at hs
      simpa only [hak_mem, ↓reduceIte] using hs
    have hcnt : A.natCount ak = k + 1 := Set.natCount_nth_of_infinite hA k
    have hmono : A.natCount n ≤ A.natCount (ak - 1) := A.natCount_mono (by omega)
    omega
  · intro hle
    exact (Set.natCount_nth_of_infinite hA k).symm.le.trans (A.natCount_mono hle)

private lemma natCount_le_iff_lt_nth {A : Set ℕ} (hA : A.Infinite) (k n : ℕ) :
    A.natCount n ≤ k ↔ n < Nat.nth (· ∈ A) k := by
  rw [← not_iff_not]
  push Not
  exact le_natCount_iff_nth_le hA k n

private lemma le_realCount_iff_nth_le {A : Set ℕ} (hA : A.Infinite) {x : ℝ} (hx : 0 ≤ x)
    (k : ℕ) : k + 1 ≤ A.realCount x ↔ (Nat.nth (· ∈ A) k : ℝ) ≤ x := by
  rw [A.realCount_eq_natCount_floor hx, le_natCount_iff_nth_le hA k ⌊x⌋₊, Nat.le_floor_iff hx]

private lemma realCount_le_iff_lt_nth {A : Set ℕ} (hA : A.Infinite) {x : ℝ} (hx : 0 ≤ x)
    (k : ℕ) : A.realCount x ≤ k ↔ x < (Nat.nth (· ∈ A) k : ℝ) := by
  rw [← not_iff_not]
  push Not
  exact le_realCount_iff_nth_le hA hx k

private lemma add_one_le_nth_of_subset_Ici_one {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1)
    (hA : A.Infinite) (k : ℕ) : k + 1 ≤ Nat.nth (· ∈ A) k := by
  induction k with
  | zero => exact hA_pos (Nat.nth_mem_of_infinite hA 0)
  | succ k ih =>
    have hlt : Nat.nth (· ∈ A) k < Nat.nth (· ∈ A) (k + 1) :=
      Nat.nth_strictMono hA (Nat.lt_succ_self k)
    omega

/-- Ruzsa's existence theorem expressed via `IsSuperLacunary`: every super-lacunary subset
`A ⊆ Set.Ici 1` of positive integers admits an exact additive complement `B ⊆ Set.Ici 1`. -/
theorem IsSuperLacunary.exists_isExactAdditiveComplement {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1)
    (hlac : IsSuperLacunary A) : ∃ B ⊆ Set.Ici 1, A.IsExactAdditiveComplement B := by
  obtain ⟨B, hB_pos, hAB⟩ := Set.exists_isExactAdditiveComplement_of_superLacunary
    (fun a ha ↦ hA_pos ha) hlac.1 hlac.2
  exact ⟨B, fun b hb ↦ hB_pos b hb, hAB⟩

/-- Doubling regularity of super-lacunary positive-integer sets: if `A ⊆ Set.Ici 1` and
`IsSuperLacunary A`, then `(A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ) → 1` as `x → +∞`. -/
theorem IsSuperLacunary.tendsto_realCount_two_mul {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1)
    (hlac : IsSuperLacunary A) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount (2 * x) : ℝ) / (A.realCount x : ℝ))
      Filter.atTop (nhds 1) := by
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_pos : ∀ k, 1 ≤ a k := fun k ↦ add_one_le_nth_of_subset_Ici_one hA_pos hlac.1 k |>
    le_trans (Nat.le_add_left 1 k)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlac.2 (Filter.Ici_mem_atTop 3))
  have hgap : ∀ k ≥ K₀, 2 * (a k : ℝ) < (a (k + 1) : ℝ) := fun k hk ↦ by
    have h := (le_div_iff₀ (mul_pos (by positivity) (by exact_mod_cast ha_pos k))).mp (hK₀ k hk)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hak_r : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha_pos k
    nlinarith
  have hrc_top := Set.tendsto_realCount_atTop_iff_infinite.mpr hlac.1
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hrc_top (Filter.Ici_mem_atTop 1)] with x hx1 hrc1
    have hle : (A.realCount x : ℝ) ≤ (A.realCount (2 * x) : ℝ) :=
      Nat.cast_le.mpr (A.realCount_mono (by linarith))
    have hpos : (0 : ℝ) < (A.realCount x : ℝ) := by exact_mod_cast hrc1
    exact hc.trans_le ((le_div_iff₀ hpos).mpr (by linarith))
  · set N₁ := max (K₀ + 1) (⌈1 / (c - 1)⌉₊ + 1)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      hrc_top (Filter.Ici_mem_atTop N₁)] with x hx1 hrc
    set m := A.realCount x
    have hm_K : K₀ + 1 ≤ m := (le_max_left _ _).trans hrc
    have hm_c : ⌈1 / (c - 1)⌉₊ + 1 ≤ m := (le_max_right _ _).trans hrc
    have hx_lt_am : x < (a m : ℝ) := (realCount_le_iff_lt_nth hlac.1 (by linarith) m).mp le_rfl
    have h2x_lt : 2 * x < (a (m + 1) : ℝ) := by linarith [hgap m (by omega)]
    have hrc2_le : A.realCount (2 * x) ≤ m + 1 :=
      (realCount_le_iff_lt_nth hlac.1 (by linarith) (m + 1)).mpr h2x_lt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [div_lt_iff₀ hm_pos]
    have h1 : 1 / (c - 1) < (m : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_succ_self _).trans_le hm_c)
    have hc_mul := (div_lt_iff₀ (sub_pos.mpr hc)).mp h1
    have hrc2_r : (A.realCount (2 * x) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hrc2_le
    linarith

/-- Discrete super-quadratic growth of prefix maxima for super-lacunary sets: if `A ⊆ Set.Ici 1`
and `IsSuperLacunary A`, then `(A.natMaxLe n : ℝ) / (A.natCount n : ℝ) ^ 2 → +∞` as `n → ∞`. -/
theorem IsSuperLacunary.tendsto_natMaxLe_div_sq_natCount {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1)
    (hlac : IsSuperLacunary A) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natMaxLe n : ℝ) / (A.natCount n : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlac.2 (Filter.Ici_mem_atTop (4 * M)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Set.tendsto_natCount_atTop_iff_infinite.mpr hlac.1) (Filter.Ici_mem_atTop (K₀ + 2)))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set m := A.natCount n
  have hm_ge : K₀ + 2 ≤ m := hN₀ n hn
  set k := m - 2
  have hk_ge : K₀ ≤ k := by omega
  have hm_eq : m = k + 2 := by omega
  have hmax_eq : A.natMaxLe n = a (k + 1) := by
    rw [Set.natMaxLe_eq_nth hlac.1 (by omega : 1 ≤ m)]
    congr 1
    omega
  have hak_ge : ((k + 1 : ℕ) : ℝ) ≤ (a k : ℝ) := by
    exact_mod_cast add_one_le_nth_of_subset_Ici_one hA_pos hlac.1 k
  have hak_pos : (0 : ℝ) < (a k : ℝ) := lt_of_lt_of_le (by positivity) hak_ge
  have hgap := (le_div_iff₀ (mul_pos (by positivity) hak_pos)).mp (hK₀ k hk_ge)
  have hsq_le : (m : ℝ) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
    rw [hm_eq]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod_le : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * (a k : ℝ) := by
    push_cast at hak_ge
    nlinarith
  have hm_sq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  refine (le_max_left B 1).trans ((le_div_iff₀ hm_sq_pos).mpr ?_)
  rw [hmax_eq]
  nlinarith

/-- Real-threshold super-quadratic growth of prefix maxima for super-lacunary sets: if
`A ⊆ Set.Ici 1` and `IsSuperLacunary A`, then
`(A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2 → +∞` as `x → +∞`. -/
theorem IsSuperLacunary.tendsto_maxLe_div_sq_realCount {A : Set ℕ} (hA_pos : A ⊆ Set.Ici 1)
    (hlac : IsSuperLacunary A) :
    Filter.Tendsto (fun x : ℝ ↦ (A.maxLe x : ℝ) / (A.realCount x : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
  have hfl : Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  refine ((hlac.tendsto_natMaxLe_div_sq_natCount hA_pos).comp hfl).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  rw [A.maxLe_eq_natMaxLe_floor hx, A.realCount_eq_natCount_floor hx]

/-- For `A ⊆ Set.Ici 1`, `IsSuperLacunary A`, and `c ∈ Set.Ioo (0 : ℝ) 1`, eventually
`c * a^*(n) / A(n)` lies strictly between the penultimate and last elements of `A ∩ [1, n]`. -/
theorem IsSuperLacunary.eventually_nth_lt_const_mul_natMaxLe_div_natCount {A : Set ℕ}
    (hA_pos : A ⊆ Set.Ici 1) (hlac : IsSuperLacunary A) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.nth (· ∈ A) (A.natCount n - 2) : ℝ) < c * (A.natMaxLe n : ℝ) / (A.natCount n : ℝ) ∧
        c * (A.natMaxLe n : ℝ) / (A.natCount n : ℝ) < (A.natMaxLe n : ℝ) := by
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  obtain ⟨hc_pos, hc_lt1⟩ := hc
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hlac.2 (Filter.Ici_mem_atTop (3 / c)))
  filter_upwards [(Set.tendsto_natCount_atTop_iff_infinite.mpr hlac.1)
    (Filter.Ici_mem_atTop (K₀ + 2))] with n hn
  set m := A.natCount n
  have hm_ge : K₀ + 2 ≤ m := hn
  set k := m - 2
  have hk_ge : K₀ ≤ k := by omega
  have hm_eq : m = k + 2 := by omega
  have hmax_eq : A.natMaxLe n = a (k + 1) := by
    rw [Set.natMaxLe_eq_nth hlac.1 (by omega : 1 ≤ m)]
    congr 1
    omega
  have hak_pos : (0 : ℝ) < (a k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ k)
      (add_one_le_nth_of_subset_Ici_one hA_pos hlac.1 k)
  have hak1_pos : (0 : ℝ) < (a (k + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ (k + 1))
      (add_one_le_nth_of_subset_Ici_one hA_pos hlac.1 (k + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hgap := (le_div_iff₀ (mul_pos (by positivity) hak_pos)).mp (hK₀ k hk_ge)
  rw [hmax_eq]
  constructor
  · rw [lt_div_iff₀ hm_pos]
    have hmul := mul_le_mul_of_nonneg_left hgap hc_pos.le
    have hc_ne : c ≠ 0 := hc_pos.ne'
    rw [show c * (3 / c * (((k : ℝ) + 1) * (a k : ℝ))) = 3 * ((k : ℝ) + 1) * (a k : ℝ) by
      field_simp] at hmul
    have hm_lt : (m : ℝ) < 3 * ((k : ℝ) + 1) := by
      rw [hm_eq]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  · rw [div_lt_iff₀ hm_pos]
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    nlinarith

/-- Discrete-threshold penultimate-counting identity for super-lacunary sets: if `A ⊆ Set.Ici 1`,
`IsSuperLacunary A`, and `c ∈ Set.Ioo (0 : ℝ) 1`, then eventually
`A.realCount (c * (A.natMaxLe n : ℝ) / (A.natCount n : ℝ)) = A.natCount n - 1`. -/
theorem IsSuperLacunary.eventually_realCount_const_mul_natMaxLe_div_natCount {A : Set ℕ}
    (hA_pos : A ⊆ Set.Ici 1) (hlac : IsSuperLacunary A) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      A.realCount (c * (A.natMaxLe n : ℝ) / (A.natCount n : ℝ)) = A.natCount n - 1 := by
  filter_upwards [hlac.eventually_nth_lt_const_mul_natMaxLe_div_natCount hA_pos hc,
    (Set.tendsto_natCount_atTop_iff_infinite.mpr hlac.1) (Filter.Ici_mem_atTop 2)] with
    n ⟨hlo, hhi⟩ hm2
  set m := A.natCount n
  have hm_ge2 : 2 ≤ m := hm2
  set y : ℝ := c * (A.natMaxLe n : ℝ) / (m : ℝ)
  have hy_nonneg : 0 ≤ y := (Nat.cast_nonneg _).trans hlo.le
  have hge : m - 1 ≤ A.realCount y := by
    have h1 : (m - 2) + 1 ≤ A.realCount y :=
      (le_realCount_iff_nth_le hlac.1 hy_nonneg (m - 2)).mpr hlo.le
    omega
  have hle : A.realCount y ≤ m - 1 := by
    rw [Set.natMaxLe_eq_nth hlac.1 (by omega : 1 ≤ m)] at hhi
    exact (realCount_le_iff_lt_nth hlac.1 hy_nonneg (m - 1)).mpr hhi
  omega

/-- Real-threshold penultimate-counting identity for super-lacunary sets: if `A ⊆ Set.Ici 1`,
`IsSuperLacunary A`, and `c ∈ Set.Ioo (0 : ℝ) 1`, then eventually
`A.realCount (c * (A.maxLe x : ℝ) / (A.realCount x : ℝ)) = A.realCount x - 1`. -/
theorem IsSuperLacunary.eventually_realCount_const_mul_maxLe_div_realCount {A : Set ℕ}
    (hA_pos : A ⊆ Set.Ici 1) (hlac : IsSuperLacunary A) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ x : ℝ in Filter.atTop,
      A.realCount (c * (A.maxLe x : ℝ) / (A.realCount x : ℝ)) = A.realCount x - 1 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlac.eventually_realCount_const_mul_natMaxLe_div_natCount hA_pos hc)
  refine Filter.eventually_atTop.mpr ⟨(N₀ : ℝ), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N₀).trans hx
  rw [A.maxLe_eq_natMaxLe_floor hx0, A.realCount_eq_natCount_floor hx0]
  exact hN₀ ⌊x⌋₊ (Nat.le_floor hx)

private lemma strictMono_two_pow_sq : StrictMono (fun n : ℕ ↦ 2 ^ (n ^ 2)) :=
  strictMono_nat_of_lt_succ fun n ↦
    Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega))

private lemma natCount_range_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (n : ℕ) :
    (Set.range g).natCount (g n) = n + 1 := by
  rw [(Set.range g).natCount_def]
  have hset : Set.range g ∩ Set.Iic (g n) = g '' Set.Iic n := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iic, Set.mem_image]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, hg.le_iff_le.mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, hg.monotone hk⟩
  have hcoe : ((Finset.Iic n : Finset ℕ) : Set ℕ) = Set.Iic n := by ext k; simp
  rw [hset, Set.ncard_image_of_injective _ hg.injective, ← hcoe, Set.ncard_coe_finset,
    Nat.card_Iic]

private lemma nth_range_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (n : ℕ) :
    Nat.nth (· ∈ Set.range g) n = g n := by
  have hinf : (Set.range g).Infinite := Set.infinite_range_of_injective hg.injective
  have hmem : Nat.nth (· ∈ Set.range g) n ∈ Set.range g := Nat.nth_mem_of_infinite hinf n
  obtain ⟨m, hm⟩ := hmem
  have hcnt1 : (Set.range g).natCount (g m) = m + 1 := natCount_range_of_strictMono hg m
  have hcnt2 : (Set.range g).natCount (g m) = n + 1 := by
    rw [hm]
    exact Set.natCount_nth_of_infinite hinf n
  have hmn : m = n := by omega
  rw [← hm, hmn]

/-- Concrete non-vacuity witness: `{2 ^ (n ^ 2) | n : ℕ}` consists of positive integers and
satisfies `IsSuperLacunary`. -/
theorem isSuperLacunary_range_two_pow_sq :
    Set.range (fun n : ℕ ↦ 2 ^ (n ^ 2)) ⊆ Set.Ici 1 ∧
      IsSuperLacunary (Set.range (fun n : ℕ ↦ 2 ^ (n ^ 2))) := by
  let g : ℕ → ℕ := fun n ↦ 2 ^ (n ^ 2)
  have hg_mono : StrictMono g := strictMono_two_pow_sq
  refine ⟨?_, Set.infinite_range_of_injective hg_mono.injective, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Set.mem_Ici.mpr Nat.one_le_two_pow
  · have hsq_bound : ∀ n : ℕ, (n + 1) ^ 2 ≤ 2 ^ (2 * n + 1) := fun n ↦ by
      induction n with
      | zero => decide
      | succ k ih =>
        have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]
          norm_num
        rw [hpow]
        simp only [sq] at ih ⊢
        nlinarith
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨⌈max B 0⌉₊, fun n hn ↦ ?_⟩
    rw [nth_range_of_strictMono hg_mono (n + 1), nth_range_of_strictMono hg_mono n]
    have hgn_eq : g (n + 1) = 2 ^ (2 * n + 1) * g n := by
      dsimp only [g]
      rw [show (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 by ring, pow_add]
    have hgn_pos : (0 : ℝ) < (g n : ℝ) := by
      dsimp only [g]
      positivity
    rw [le_div_iff₀ (mul_pos (by positivity) hgn_pos), hgn_eq]
    have hnat : (n + 1) * ((n + 1) * g n) ≤ 2 ^ (2 * n + 1) * g n := by
      have := hsq_bound n
      nlinarith
    have hcast : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (g n : ℝ)) ≤
        ((2 ^ (2 * n + 1) * g n : ℕ) : ℝ) := by exact_mod_cast hnat
    have hB_le : B ≤ (n : ℝ) + 1 := by
      have h1 : max B 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      linarith [le_max_left B 0]
    exact (mul_le_mul_of_nonneg_right hB_le (by positivity)).trans hcast

end SuperLacunaryAsymptotics

/-! ### 3. Truncated representation excess inequalities -/

section TruncatedExcess

private lemma ncard_nat_prod_eq_ncard_truncFinsetInt {A B : Set ℕ} {x : ℝ} (P : ℤ → ℤ → Prop) :
    {q : ℤ × ℤ | q ∈ truncFinsetInt A x ×ˢ truncFinsetInt B x ∧ P q.1 q.2}.ncard =
      {p : ℕ × ℕ | P (p.1 : ℤ) (p.2 : ℤ) ∧ (p.1 : ℝ) ≤ x ∧ (p.2 : ℝ) ≤ x ∧
        p.1 ∈ A ∧ p.2 ∈ B}.ncard := by
  symm
  refine Set.ncard_congr (fun p _ ↦ ((p.1 : ℤ), (p.2 : ℤ))) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Set.mem_ofPred_eq, Finset.mem_product, natCast_mem_truncFinsetInt] at hp ⊢
    exact ⟨⟨⟨hp.2.2.2.1, hp.2.1⟩, ⟨hp.2.2.2.2, hp.2.2.1⟩⟩, hp.1⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    exact Prod.ext (Nat.cast_inj.mp (Prod.mk.inj h).1) (Nat.cast_inj.mp (Prod.mk.inj h).2)
  · rintro ⟨u, v⟩ hq
    simp only [Set.mem_ofPred_eq, Finset.mem_product, mem_truncFinsetInt] at hq
    obtain ⟨⟨⟨a, ha, hax, rfl⟩, ⟨b, hb, hbx, rfl⟩⟩, hP⟩ := hq
    exact ⟨(a, b), ⟨hP, hax, hbx, ha, hb⟩, rfl⟩

/-- Explicit pair-set cardinality formula for `truncSumRep`. -/
theorem truncSumRep_eq_ncard (A B : Set ℕ) (x : ℝ) (n : ℕ) :
    truncSumRep A B x n =
      {p : ℕ × ℕ | p.1 + p.2 = n ∧ (p.1 : ℝ) ≤ x ∧ (p.2 : ℝ) ≤ x ∧ p.1 ∈ A ∧ p.2 ∈ B}.ncard := by
  rw [truncSumRep_def, Finset.sumRepCard_def,
    ncard_nat_prod_eq_ncard_truncFinsetInt (fun u v ↦ u + v = (n : ℤ))]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq]
  rw [show ((a : ℤ) + (b : ℤ) = (n : ℤ)) ↔ a + b = n by exact_mod_cast Iff.rfl]

/-- Explicit pair-set cardinality formula for `truncDiffRep`. -/
theorem truncDiffRep_eq_ncard (A B : Set ℕ) (x : ℝ) (n : ℤ) :
    truncDiffRep A B x n =
      {p : ℕ × ℕ | (p.2 : ℤ) - (p.1 : ℤ) = n ∧ (p.1 : ℝ) ≤ x ∧ (p.2 : ℝ) ≤ x ∧
        p.1 ∈ A ∧ p.2 ∈ B}.ncard := by
  rw [truncDiffRep_def, Finset.diffRepCard_def,
    ncard_nat_prod_eq_ncard_truncFinsetInt (fun u v ↦ v - u = n)]

private lemma add_mem_image_Icc_of_subset_Ici_one {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) {x : ℝ} (hx : 0 ≤ x) :
    ∀ u ∈ truncFinsetInt A x, ∀ v ∈ truncFinsetInt B x,
      u + v ∈ (Finset.Icc 1 (2 * ⌊x⌋₊)).image (Nat.cast : ℕ → ℤ) := by
  intro u hu v hv
  obtain ⟨a, ha, hax, rfl⟩ := mem_truncFinsetInt.mp hu
  obtain ⟨b, hb, hbx, rfl⟩ := mem_truncFinsetInt.mp hv
  have ha1 : 1 ≤ a := hA ha
  have hb1 : 1 ≤ b := hB hb
  have ha_fl : a ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hax
  have hb_fl : b ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hbx
  exact Finset.mem_image.mpr ⟨a + b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by push_cast; rfl⟩

private lemma sub_mem_Icc_neg_floor_floor (A B : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ u ∈ truncFinsetInt A x, ∀ v ∈ truncFinsetInt B x,
      v - u ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ := by
  intro u hu v hv
  obtain ⟨a, _, hax, rfl⟩ := mem_truncFinsetInt.mp hu
  obtain ⟨b, _, hbx, rfl⟩ := mem_truncFinsetInt.mp hv
  have ha_fl : a ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hax
  have hb_fl : b ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hbx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For subsets `A, B ⊆ Set.Ici 1` and `0 ≤ x`, summing `truncSumRep A B x n`
over `n ∈ [1, 2 * ⌊x⌋₊]` recovers `A.realCount x * B.realCount x`. -/
theorem sum_Icc_truncSumRep {A B : Set ℕ} (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊), truncSumRep A B x n = A.realCount x * B.realCount x := by
  let U := truncFinsetInt A x
  let V := truncFinsetInt B x
  let S : Finset ℤ := (Finset.Icc 1 (2 * ⌊x⌋₊)).image (Nat.cast : ℕ → ℤ)
  have hsum_img : ∑ s ∈ S, Finset.sumRepCard U V s =
      ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊), truncSumRep A B x n :=
    Finset.sum_image (f := fun s ↦ Finset.sumRepCard U V s)
      (fun _ _ _ _ h ↦ Nat.cast_inj.mp h)
  rw [← hsum_img, ← card_truncFinsetInt A x, ← card_truncFinsetInt B x, ← Finset.sum_sumRepCard U V]
  symm
  refine Finset.sum_subset (fun s hs ↦ ?_) (fun s _ hs_not ↦ ?_)
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hs
    exact add_mem_image_Icc_of_subset_Ici_one hA hB hx u hu v hv
  · exact Finset.sumRepCard_eq_zero_iff.mpr fun u hu v hv huv ↦
      hs_not (huv ▸ Finset.add_mem_add hu hv)

private lemma sum_Icc_filter_truncSumRep_eq_image {M : Type*} [AddCommMonoid M]
    (A B : Set ℕ) (x : ℝ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → M) :
    (∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊) with P (truncSumRep A B x n), f (truncSumRep A B x n)) =
      ∑ s ∈ (Finset.Icc 1 (2 * ⌊x⌋₊)).image (Nat.cast : ℕ → ℤ) with
        P (Finset.sumRepCard (truncFinsetInt A x) (truncFinsetInt B x) s),
        f (Finset.sumRepCard (truncFinsetInt A x) (truncFinsetInt B x) s) := by
  rw [Finset.filter_image]
  exact (Finset.sum_image
    (f := fun s : ℤ ↦ f (Finset.sumRepCard (truncFinsetInt A x) (truncFinsetInt B x) s))
    (fun _ _ _ _ h ↦ (Nat.cast_inj (R := ℤ)).mp h)).symm

/-- For `A, B ⊆ Set.Ici 1` and `0 ≤ x`, summing `truncSumRep A B x n - 1` over `n ∈ [1, 2 * ⌊x⌋₊]`
with `0 < truncSumRep A B x n` equals `Finset.sumExcess (truncFinsetInt A x)
  (truncFinsetInt B x)`. -/
theorem sum_Icc_filter_pos_truncSumRep_eq_sumExcess {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊) with 0 < truncSumRep A B x n, (truncSumRep A B x n - 1) =
      Finset.sumExcess (truncFinsetInt A x) (truncFinsetInt B x) := by
  rw [sum_Icc_filter_truncSumRep_eq_image A B x (0 < ·) (· - 1)]
  exact Finset.sum_filter_pos_sumRepCard_eq_sumExcess _ _ _
    (add_mem_image_Icc_of_subset_Ici_one hA hB hx)

/-- For `A, B ⊆ Set.Ici 1` and `0 ≤ x`, summing `truncSumRep A B x n - 1` over `n ∈ [1, 2 * ⌊x⌋₊]`
with `1 < truncSumRep A B x n` equals `Finset.sumExcess (truncFinsetInt A x)
  (truncFinsetInt B x)`. -/
theorem sum_Icc_filter_gt_one_truncSumRep_eq_sumExcess {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊) with 1 < truncSumRep A B x n, (truncSumRep A B x n - 1) =
      Finset.sumExcess (truncFinsetInt A x) (truncFinsetInt B x) := by
  rw [sum_Icc_filter_truncSumRep_eq_image A B x (1 < ·) (· - 1)]
  exact Finset.sum_filter_gt_one_sumRepCard_eq_sumExcess _ _ _
    (add_mem_image_Icc_of_subset_Ici_one hA hB hx)

/-- Real-cast form of `sum_Icc_filter_gt_one_truncSumRep_eq_sumExcess`. -/
theorem sum_Icc_filter_gt_one_truncSumRep_real_eq_sumExcess {A B : Set ℕ} (hA : A ⊆ Set.Ici 1)
    (hB : B ⊆ Set.Ici 1) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊) with 1 < truncSumRep A B x n,
        ((truncSumRep A B x n : ℝ) - 1) =
      (Finset.sumExcess (truncFinsetInt A x) (truncFinsetInt B x) : ℝ) := by
  rw [sum_Icc_filter_truncSumRep_eq_image A B x (1 < ·) (fun k : ℕ ↦ (k : ℝ) - 1)]
  exact Finset.sum_filter_gt_one_sumRepCard_real_eq_sumExcess _ _ _
    (add_mem_image_Icc_of_subset_Ici_one hA hB hx)

/-- For `A, B : Set ℕ` and `0 ≤ x`, summing `truncDiffRep A B x n - 1` over
`n ∈ [-⌊x⌋₊, ⌊x⌋₊]` with `0 < truncDiffRep A B x n` equals
`Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x)`. -/
theorem sum_Icc_filter_pos_truncDiffRep_eq_diffExcess (A B : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ with 0 < truncDiffRep A B x n,
        (truncDiffRep A B x n - 1) =
      Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x) :=
  Finset.sum_filter_pos_diffRepCard_eq_diffExcess _ _ _ (sub_mem_Icc_neg_floor_floor A B hx)

/-- For `A, B : Set ℕ` and `0 ≤ x`, summing `truncDiffRep A B x n - 1` over
`n ∈ [-⌊x⌋₊, ⌊x⌋₊]` with `1 < truncDiffRep A B x n` equals
`Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x)`. -/
theorem sum_Icc_filter_gt_one_truncDiffRep_eq_diffExcess (A B : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ with 1 < truncDiffRep A B x n,
        (truncDiffRep A B x n - 1) =
      Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x) :=
  Finset.sum_filter_gt_one_diffRepCard_eq_diffExcess _ _ _ (sub_mem_Icc_neg_floor_floor A B hx)

/-- Real-cast form of `sum_Icc_filter_gt_one_truncDiffRep_eq_diffExcess`. -/
theorem sum_Icc_filter_gt_one_truncDiffRep_real_eq_diffExcess (A B : Set ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ with 1 < truncDiffRep A B x n,
        ((truncDiffRep A B x n : ℝ) - 1) =
      (Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x) : ℝ) :=
  Finset.sum_filter_gt_one_diffRepCard_real_eq_diffExcess _ _ _
    (sub_mem_Icc_neg_floor_floor A B hx)

/-- Ruzsa's sum-difference excess inequality for finite sets of integers `U, V : Finset ℤ`
(`\cite[Lemma 2.1]{Ruzsa2}`). -/
theorem ruzsa_sum_diff_excess_int (U V : Finset ℤ) :
    (∑ n ∈ V - U with 1 < Finset.diffRepCard U V n, ((Finset.diffRepCard U V n : ℝ) - 1)) /
        (#U : ℝ) ≤
      ∑ n ∈ U + V with 1 < Finset.sumRepCard U V n, ((Finset.sumRepCard U V n : ℝ) - 1) :=
  Finset.div_card_sum_filter_diffRepCard_le_sum_filter_sumRepCard U V (V - U) (U + V)
    (fun _ hu _ hv ↦ Finset.sub_mem_sub hv hu) (fun _ hu _ hv ↦ Finset.add_mem_add hu hv)

/-- Ruzsa's sum-difference excess inequality for truncated subsets `truncFinsetInt A x` and
`truncFinsetInt B x`. -/
theorem div_realCount_diffExcess_le_sumExcess (A B : Set ℕ) (x : ℝ) :
    (Finset.diffExcess (truncFinsetInt A x) (truncFinsetInt B x) : ℝ) / (A.realCount x : ℝ) ≤
      (Finset.sumExcess (truncFinsetInt A x) (truncFinsetInt B x) : ℝ) := by
  rw [← card_truncFinsetInt A x]
  exact Finset.div_card_diffExcess_le_sumExcess (truncFinsetInt A x) (truncFinsetInt B x)

/-- Interval-filtered Ruzsa sum-difference excess inequality for truncated subsets of positive
integers `A, B ⊆ Set.Ici 1` and `0 ≤ x`. -/
theorem div_realCount_sum_Icc_truncDiffRep_le_sum_Icc_truncSumRep {A B : Set ℕ}
    (hA : A ⊆ Set.Ici 1) (hB : B ⊆ Set.Ici 1) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ Finset.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ with 1 < truncDiffRep A B x n,
        ((truncDiffRep A B x n : ℝ) - 1)) / (A.realCount x : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 (2 * ⌊x⌋₊) with 1 < truncSumRep A B x n,
        ((truncSumRep A B x n : ℝ) - 1) := by
  rw [sum_Icc_filter_gt_one_truncDiffRep_real_eq_diffExcess A B hx,
    sum_Icc_filter_gt_one_truncSumRep_real_eq_sumExcess hA hB hx]
  exact div_realCount_diffExcess_le_sumExcess A B x

end TruncatedExcess

end Papers.arxiv_2209_08509
