module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a problem of Romanoff
   type", arXiv:2201.12783, https://arxiv.org/abs/2201.12783, DOI:
   https://doi.org/10.4064/aa220207-14-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Schnirelmann

/-!
# Schnirelmann Basis Theorems and Asymptotic Density Bridges

Proves under standard Lean axioms Schnirelmann's sumset density inequality, iterated sumset deficit
bounds, Schnirelmann's additive basis theorem on `ℕ`, the shifted eventual additive basis theorem
for subsets containing two consecutive integers and having linear counting growth, and bridges
between linear or sublinear counting bounds on `[1, ⌊x⌋₊]` and
`ProbabilityTheory.lowerAsymptoticDensity` and `Dynamics.upperNaturalDensity`.

## Main declarations

* Schnirelmann sumset & basis theory: `schnirelmannDensity_add_ge`,
  `one_sub_schnirelmannDensity_add_le`, `zero_mem_nsmul`,
  `one_sub_schnirelmannDensity_nsmul_le`,
  `exists_nsmul_eq_univ_of_schnirelmannDensity_pos`.
* Iterated sumsets & shifted eventual basis: `mem_nsmul_iff_exists_fin`,
  `eventually_mem_nsmul_of_mem_succ_of_linear_count`,
  `eventually_mem_nsmul_of_mem_succ_of_linear_ncard`,
  `eventually_mem_nsmul_of_mem_succ_of_lowerAsymptoticDensity_pos`.
* Asymptotic density bridges: `lowerAsymptoticDensity_pos_iff_exists_linear_lower`,
  `lowerAsymptoticDensity_pos_iff_exists_linear_card_filter`,
  `upperNaturalDensity_eq_zero_of_le_div_sqrt_log`,
  `lowerAsymptoticDensity_eq_zero_of_le_div_sqrt_log`,
  `hasAsymptoticDensity_zero_of_le_div_sqrt_log`.

## Source correspondence

Supports `main.tex` (`arXiv:2201.12783v3`):
* : `lowerAsymptoticDensity_pos_iff_exists_linear_lower`,
  `upperNaturalDensity_eq_zero_of_le_div_sqrt_log`,
  `lowerAsymptoticDensity_eq_zero_of_le_div_sqrt_log`.
* : `lowerAsymptoticDensity_pos_iff_exists_linear_lower`,
  `lowerAsymptoticDensity_pos_iff_exists_linear_card_filter`.
* : `schnirelmannDensity_add_ge`, `exists_nsmul_eq_univ_of_schnirelmannDensity_pos`,
  `mem_nsmul_iff_exists_fin`, `eventually_mem_nsmul_of_mem_succ_of_linear_count`,
  `eventually_mem_nsmul_of_mem_succ_of_linear_ncard`,
  `eventually_mem_nsmul_of_mem_succ_of_lowerAsymptoticDensity_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12783

open Finset Filter
open scoped Pointwise

/-! ### Schnirelmann's sumset inequality -/

private lemma card_filter_add_ge_of_zero_mem {A B : Set ℕ}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : 0 ∈ A) (hB : 0 ∈ B) (n : ℕ) :
    (((Ioc 0 n).filter (· ∈ A)).card : ℝ) +
        schnirelmannDensity B * ((n : ℝ) - ((Ioc 0 n).filter (· ∈ A)).card) ≤
      ((Ioc 0 n).filter (· ∈ A + B)).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    let SA := (Ioc 0 n).filter (· ∈ A)
    rcases SA.eq_empty_or_nonempty with hSA | hSA
    · have hsub : (Ioc 0 n).filter (· ∈ B) ⊆ (Ioc 0 n).filter (· ∈ A + B) := fun x hx ↦ by
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, 0, hA, x, hx.2, zero_add x⟩
      calc (SA.card : ℝ) + schnirelmannDensity B * ((n : ℝ) - SA.card)
          = schnirelmannDensity B * n := by simp [hSA]
        _ ≤ ((Ioc 0 n).filter (· ∈ B)).card := schnirelmannDensity_mul_le_card_filter
        _ ≤ ((Ioc 0 n).filter (· ∈ A + B)).card := by exact_mod_cast card_le_card hsub
    · let m := SA.max' hSA
      have hm_mem : m ∈ SA := max'_mem SA hSA
      have hmA : m ∈ A := (mem_filter.mp hm_mem).2
      obtain ⟨hm_pos, hm_le⟩ := mem_Ioc.mp (mem_filter.mp hm_mem).1
      have hSA_eq : SA = insert m ((Ioc 0 (m - 1)).filter (· ∈ A)) := by
        ext x
        simp only [SA, mem_filter, mem_Ioc, mem_insert]
        refine ⟨fun ⟨⟨hx0, hxn⟩, hxA⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le (le_max' SA x (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx0, hxn⟩, hxA⟩)) with
            heq | hlt
          · exact Or.inl heq
          · exact Or.inr ⟨⟨hx0, by omega⟩, hxA⟩
        · rintro (rfl | ⟨⟨hx0, _⟩, hxA⟩)
          · exact ⟨⟨hm_pos, hm_le⟩, hmA⟩
          · exact ⟨⟨hx0, by omega⟩, hxA⟩
      have hm_notMem : m ∉ (Ioc 0 (m - 1)).filter (· ∈ A) := by
        simp only [mem_filter, mem_Ioc]; omega
      have hSA_card : SA.card = ((Ioc 0 (m - 1)).filter (· ∈ A)).card + 1 := by
        rw [hSA_eq, card_insert_of_notMem hm_notMem]
      let S₁ := (Ioc 0 (m - 1)).filter (· ∈ A + B)
      let S₃ := ((Ioc 0 (n - m)).filter (· ∈ B)).image (m + ·)
      have hm_not_S₃ : m ∉ S₃ := by
        simp only [S₃, mem_image, mem_filter, mem_Ioc]
        rintro ⟨b, ⟨⟨hb0, _⟩, _⟩, _⟩; omega
      have hdisj : Disjoint S₁ (insert m S₃) := by
        rw [disjoint_left]
        intro x hx₁ hx₂
        have hxm : x ≤ m - 1 := (mem_Ioc.mp (mem_filter.mp hx₁).1).2
        rcases mem_insert.mp hx₂ with rfl | hx₃
        · omega
        · rcases mem_image.mp hx₃ with ⟨b, hb, rfl⟩
          have hb0 : 0 < b := (mem_Ioc.mp (mem_filter.mp hb).1).1
          omega
      have hsub : S₁ ∪ insert m S₃ ⊆ (Ioc 0 n).filter (· ∈ A + B) := fun x hx ↦ by
        rw [mem_filter, mem_Ioc]
        rcases mem_union.mp hx with hx₁ | hx₂
        · obtain ⟨hxI, hxAB⟩ := mem_filter.mp hx₁
          obtain ⟨hx0, _⟩ := mem_Ioc.mp hxI
          exact ⟨⟨hx0, by omega⟩, hxAB⟩
        · rcases mem_insert.mp hx₂ with rfl | hx₃
          · exact ⟨⟨hm_pos, hm_le⟩, m, hmA, 0, hB, add_zero m⟩
          · rcases mem_image.mp hx₃ with ⟨b, hb, rfl⟩
            obtain ⟨hbI, hbB⟩ := mem_filter.mp hb
            obtain ⟨_, _⟩ := mem_Ioc.mp hbI
            exact ⟨⟨by omega, by omega⟩, m, hmA, b, hbB, rfl⟩
      have hcard_ge :
          S₁.card + 1 + ((Ioc 0 (n - m)).filter (· ∈ B)).card ≤
            ((Ioc 0 n).filter (· ∈ A + B)).card := by
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj, card_insert_of_notMem hm_not_S₃,
          card_image_of_injective _ (add_right_injective m)] at hle
        omega
      have hih := ih (m - 1) (by omega)
      rw [Nat.cast_pred hm_pos] at hih
      have hB_tail :
          schnirelmannDensity B * ((n : ℝ) - (m : ℝ)) ≤ ((Ioc 0 (n - m)).filter (· ∈ B)).card := by
        simpa [Nat.cast_sub hm_le] using
          schnirelmannDensity_mul_le_card_filter (A := B) (n := n - m)
      have hSA_cast : (SA.card : ℝ) = (((Ioc 0 (m - 1)).filter (· ∈ A)).card : ℝ) + 1 := by
        exact_mod_cast hSA_card
      have halg :
          (SA.card : ℝ) + schnirelmannDensity B * ((n : ℝ) - SA.card) =
            (((Ioc 0 (m - 1)).filter (· ∈ A)).card : ℝ) +
              schnirelmannDensity B * (((m : ℝ) - 1) - ((Ioc 0 (m - 1)).filter (· ∈ A)).card) + 1 +
              schnirelmannDensity B * ((n : ℝ) - (m : ℝ)) := by
        rw [hSA_cast]; ring
      have hcard_cast :
          (S₁.card : ℝ) + 1 + (((Ioc 0 (n - m)).filter (· ∈ B)).card : ℝ) ≤
            ((Ioc 0 n).filter (· ∈ A + B)).card := by exact_mod_cast hcard_ge
      change (SA.card : ℝ) + schnirelmannDensity B * ((n : ℝ) - SA.card) ≤
        ((Ioc 0 n).filter (· ∈ A + B)).card
      linarith

/-- Schnirelmann's sumset inequality: if $0 \in A$ and $0 \in B$, then
$\sigma(A + B) \ge \sigma(A) + \sigma(B)(1 - \sigma(A))$. -/
theorem schnirelmannDensity_add_ge {A B : Set ℕ}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : 0 ∈ A) (hB : 0 ∈ B) :
    schnirelmannDensity A + schnirelmannDensity B * (1 - schnirelmannDensity A) ≤
      schnirelmannDensity (A + B) := by
  rw [le_schnirelmannDensity_iff]
  intro n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  have h1 : 0 ≤ 1 - schnirelmannDensity B := sub_nonneg.mpr schnirelmannDensity_le_one
  have h2 := mul_le_mul_of_nonneg_left (schnirelmannDensity_mul_le_card_filter (A := A) (n := n)) h1
  linarith [card_filter_add_ge_of_zero_mem hA hB n]

/-- Multiplicative deficit form of Schnirelmann's sumset inequality: for $0 \in A$ and $0 \in B$,
$1 - \sigma(A + B) \le (1 - \sigma(A))(1 - \sigma(B))$. -/
theorem one_sub_schnirelmannDensity_add_le {A B : Set ℕ}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)]
    (hA : 0 ∈ A) (hB : 0 ∈ B) :
    1 - schnirelmannDensity (A + B) ≤
      (1 - schnirelmannDensity A) * (1 - schnirelmannDensity B) := by
  linarith [schnirelmannDensity_add_ge hA hB]

/-! ### Iterated sumsets and Schnirelmann's basis theorem -/

/-- If $0 \in A$, then $0 \in k \cdot A$ for every $k \in \mathbb{N}$. -/
theorem zero_mem_nsmul {A : Set ℕ} (hA : 0 ∈ A) (k : ℕ) : 0 ∈ k • A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    exact ⟨0, ih, 0, hA, rfl⟩

/-- Iterated deficit bound for Schnirelmann density: if $0 \in A$, then
$1 - \sigma(k \cdot A) \le (1 - \sigma(A))^k$ for every $k \in \mathbb{N}$. -/
theorem one_sub_schnirelmannDensity_nsmul_le {A : Set ℕ} (k : ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ k • A)] (hA : 0 ∈ A) :
    1 - schnirelmannDensity (k • A) ≤ (1 - schnirelmannDensity A) ^ k := by
  suffices ∀ m : ℕ, ∀ [DecidablePred (· ∈ m • A)],
      1 - schnirelmannDensity (m • A) ≤ (1 - schnirelmannDensity A) ^ m from this k
  intro m
  induction m with
  | zero =>
    intro inst0
    simpa using schnirelmannDensity_nonneg (A := (0 : ℕ) • A)
  | succ m ih =>
    intro inst1
    let instm : DecidablePred (· ∈ m • A) := Classical.decPred _
    let instadd : DecidablePred (· ∈ m • A + A) := Classical.decPred _
    have hm0 : 0 ∈ m • A := zero_mem_nsmul hA m
    have hcongr :
        @schnirelmannDensity ((m + 1) • A) inst1 =
          @schnirelmannDensity (m • A + A) instadd :=
      @schnirelmannDensity_congr ((m + 1) • A) inst1 (m • A + A) instadd (succ_nsmul A m)
    have hadd := @one_sub_schnirelmannDensity_add_le (m • A) A instm _ instadd hm0 hA
    have hnonneg : 0 ≤ 1 - schnirelmannDensity A := sub_nonneg.mpr schnirelmannDensity_le_one
    calc 1 - @schnirelmannDensity ((m + 1) • A) inst1
        = 1 - @schnirelmannDensity (m • A + A) instadd := by rw [hcongr]
      _ ≤ (1 - @schnirelmannDensity (m • A) instm) * (1 - schnirelmannDensity A) := hadd
      _ ≤ (1 - schnirelmannDensity A) ^ m * (1 - schnirelmannDensity A) :=
          mul_le_mul_of_nonneg_right (@ih instm) hnonneg
      _ = (1 - schnirelmannDensity A) ^ (m + 1) := (pow_succ _ _).symm

/-- Schnirelmann's additive basis theorem: every subset $A \subseteq \mathbb{N}$ with $0 \in A$ and
$\sigma(A) > 0$ is an additive basis of finite order, i.e., $s \cdot A = \mathbb{N}$ for some
$s \ge 1$. -/
theorem exists_nsmul_eq_univ_of_schnirelmannDensity_pos {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA : 0 ∈ A) (hpos : 0 < schnirelmannDensity A) :
    ∃ s : ℕ, 1 ≤ s ∧ s • A = Set.univ := by
  classical
  obtain ⟨m, hm_lt⟩ :=
    exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / 2) (sub_lt_self 1 hpos)
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num at hm_lt
    · omega
  have hm0 : 0 ∈ m • A := zero_mem_nsmul hA m
  have hnsmul := one_sub_schnirelmannDensity_nsmul_le m hA
  have huniv : m • A + m • A = Set.univ :=
    add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity hm0 hm0 (by linarith)
  refine ⟨2 * m, by omega, ?_⟩
  rw [two_mul, add_nsmul, huniv]

/-! ### Finite-tuple representation and shifted eventual basis theorem -/

/-- An integer $n \in \mathbb{N}$ belongs to the $s$-fold sumset $s \cdot B$ if and only if $n$ is
the sum of $s$ elements of $B$ indexed by `Fin s`. -/
theorem mem_nsmul_iff_exists_fin {B : Set ℕ} {s n : ℕ} :
    n ∈ s • B ↔ ∃ f : Fin s → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n := by
  induction s generalizing n with
  | zero =>
    simp only [zero_nsmul, Set.mem_zero, univ_eq_empty, sum_empty]
    exact ⟨fun hn ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hn.symm⟩, fun ⟨_, _, hn⟩ ↦ hn.symm⟩
  | succ s ih =>
    rw [succ_nsmul, Set.mem_add]
    constructor
    · rintro ⟨m, hm, b, hb, rfl⟩
      obtain ⟨g, hgB, rfl⟩ := ih.mp hm
      refine ⟨Fin.snoc g b, fun i ↦ i.lastCases (by simpa using hb) (fun j ↦ by simpa using hgB j),
        (Fin.sum_univ_castSucc (Fin.snoc g b)).trans (by simp)⟩
    · rintro ⟨f, hfB, rfl⟩
      exact ⟨∑ j : Fin s, f j.castSucc, ih.mpr ⟨fun j ↦ f j.castSucc, fun j ↦ hfB _, rfl⟩,
        f (Fin.last s), hfB _, (Fin.sum_univ_castSucc f).symm⟩

/-- Shifted eventual Schnirelmann basis theorem (`Finset.filter` formulation): if $B \subseteq
\mathbb{N}$ contains two consecutive integers $b_0, b_0 + 1 \in B$ and its counting function on
$[1, \lfloor x \rfloor]$ grows linearly for large $x$, then $s \cdot B$ contains all sufficiently
large natural numbers for some $s \ge 1$. -/
theorem eventually_mem_nsmul_of_mem_succ_of_linear_count {B : Set ℕ} [DecidablePred (· ∈ B)]
    {b₀ : ℕ} (hb₀ : b₀ ∈ B) (hb₁ : b₀ + 1 ∈ B)
    (hlin : ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B)).card : ℝ)) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, n ∈ s • B := by
  classical
  let A : Set ℕ := {k : ℕ | k + b₀ ∈ B}
  have h0A : 0 ∈ A := by simpa [A] using hb₀
  have h1A : 1 ∈ A := by simpa [A, add_comm] using hb₁
  obtain ⟨c, hc, hev⟩ := hlin
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  let N₁ : ℕ := max 1 (max ⌈X₀⌉₊ (⌈(2 * (b₀ : ℝ)) / c⌉₊ + 1))
  have hN₁_pos : (0 : ℝ) < N₁ :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
  have hposA : 0 < schnirelmannDensity A := by
    let δ : ℝ := min (c / 2) (1 / (N₁ : ℝ))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    refine hδ_pos.trans_le (le_schnirelmannDensity_iff.mpr fun n hn ↦ ?_)
    by_cases hnN : n < N₁
    · have h1_mem : 1 ∈ (Ioc 0 n).filter (· ∈ A) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨zero_lt_one, hn⟩, h1A⟩
      have hcard_ge_one : (1 : ℝ) ≤ ((Ioc 0 n).filter (· ∈ A)).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
      calc δ ≤ 1 / (N₁ : ℝ) := min_le_right _ _
        _ ≤ 1 / (n : ℝ) :=
            one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by exact_mod_cast hnN.le)
        _ ≤ ((Ioc 0 n).filter (· ∈ A)).card / (n : ℝ) :=
            div_le_div_of_nonneg_right hcard_ge_one (Nat.cast_nonneg n)
    · have hN₁_le : N₁ ≤ n := le_of_not_gt hnN
      have hX₀_le : X₀ ≤ ((n + b₀ : ℕ) : ℝ) := by
        have hceil : ⌈X₀⌉₊ ≤ N₁ := (le_max_left _ _).trans (le_max_right _ _)
        calc X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
          _ ≤ (N₁ : ℝ) := by exact_mod_cast hceil
          _ ≤ ((n + b₀ : ℕ) : ℝ) := by exact_mod_cast hN₁_le.trans (Nat.le_add_right n b₀)
      have hB_count := hX₀ ((n + b₀ : ℕ) : ℝ) hX₀_le
      rw [Nat.floor_natCast, Nat.cast_add, mul_add] at hB_count
      have hsub_B :
          (Icc 1 (n + b₀)).filter (· ∈ B) ⊆
            Icc 1 b₀ ∪ ((Ioc 0 n).filter (· ∈ A)).image (· + b₀) := fun y hy ↦ by
        obtain ⟨hyI, hyB⟩ := mem_filter.mp hy
        obtain ⟨hy1, hynb⟩ := mem_Icc.mp hyI
        by_cases hyb : y ≤ b₀
        · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨hy1, hyb⟩))
        · refine mem_union.mpr (Or.inr (mem_image.mpr ⟨y - b₀, ?_, by omega⟩))
          refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
          change (y - b₀) + b₀ ∈ B
          rwa [Nat.sub_add_cancel (by omega)]
      have hcard_B_le :
          ((Icc 1 (n + b₀)).filter (· ∈ B)).card ≤ b₀ + ((Ioc 0 n).filter (· ∈ A)).card :=
        (card_le_card hsub_B).trans <| (card_union_le _ _).trans <| by
          simpa using card_image_le (s := (Ioc 0 n).filter (· ∈ A)) (f := (· + b₀))
      have hcard_B_real :
          (((Icc 1 (n + b₀)).filter (· ∈ B)).card : ℝ) ≤
            (b₀ : ℝ) + ((Ioc 0 n).filter (· ∈ A)).card := by exact_mod_cast hcard_B_le
      have hn_large : 2 * (b₀ : ℝ) ≤ c * (n : ℝ) := by
        have hceil : ⌈(2 * (b₀ : ℝ)) / c⌉₊ + 1 ≤ n :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hN₁_le
        have hdiv : (2 * (b₀ : ℝ)) / c ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hceil)
        exact mul_comm (n : ℝ) c ▸ (div_le_iff₀ hc).mp hdiv
      have hc_nonneg : 0 ≤ c * (b₀ : ℝ) := by positivity
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
      calc δ * (n : ℝ) ≤ (c / 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)
        _ ≤ ((Ioc 0 n).filter (· ∈ A)).card := by linarith
  obtain ⟨s, hs, hsuniv⟩ := exists_nsmul_eq_univ_of_schnirelmannDensity_pos h0A hposA
  refine ⟨s, hs, s * b₀, fun n hn ↦ ?_⟩
  have hmemA : n - s * b₀ ∈ s • A := by rw [hsuniv]; trivial
  obtain ⟨f, hfA, hfsum⟩ := mem_nsmul_iff_exists_fin.mp hmemA
  refine mem_nsmul_iff_exists_fin.mpr ⟨fun i ↦ f i + b₀, fun i ↦ hfA i, ?_⟩
  rw [sum_add_distrib, hfsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.sub_add_cancel hn]

/-- Shifted eventual Schnirelmann basis theorem (`Set.ncard` formulation without decidability
assumptions): if $B \subseteq \mathbb{N}$ contains $b_0, b_0 + 1 \in B$ and
$|(B \cap [1, \lfloor x \rfloor])| \ge c x$ eventually for some $c > 0$, then $s \cdot B$ contains
all sufficiently large natural numbers for some $s \ge 1$. -/
theorem eventually_mem_nsmul_of_mem_succ_of_linear_ncard {B : Set ℕ} {b₀ : ℕ}
    (hb₀ : b₀ ∈ B) (hb₁ : b₀ + 1 ∈ B)
    (hlin : ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
      c * x ≤ ((B ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ)) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, n ∈ s • B := by
  classical
  obtain ⟨c, hc, hev⟩ := hlin
  refine eventually_mem_nsmul_of_mem_succ_of_linear_count hb₀ hb₁ ⟨c, hc, hev.mono fun x hx ↦ ?_⟩
  rwa [← Dynamics.prefixCardIcc_eq_card_filter, Dynamics.prefixCardIcc_def]

/-! ### Asymptotic density bridges -/

private lemma natInitialCount_eq_dynamicsPrefixCard (B : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialCount B n = Dynamics.prefixCard B n := by
  classical
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, Dynamics.prefixCard_eq_card_filter]

/-- Lower asymptotic density is strictly positive if and only if the counting function
$|(B \cap [1, \lfloor x \rfloor])|$ admits a positive linear lower bound for large $x$. -/
theorem lowerAsymptoticDensity_pos_iff_exists_linear_lower {B : Set ℕ} :
    0 < ProbabilityTheory.lowerAsymptoticDensity B ↔
      ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop, c * x ≤ ((B ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) := by
  constructor
  · intro hd
    let d := ProbabilityTheory.lowerAsymptoticDensity B
    have hd_pos : 0 < d := hd
    have hlt : d / 2 < Filter.liminf (ProbabilityTheory.natInitialDensity B) Filter.atTop := by
      rw [← ProbabilityTheory.lowerAsymptoticDensity_def]; linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
      Filter.eventually_lt_of_lt_liminf hlt
        (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity B)
    refine ⟨d / 8, by positivity,
      eventually_atTop.mpr ⟨max (N₀ : ℝ) (max 2 (8 / d)), fun x hx ↦ ?_⟩⟩
    have hxN₀ : (N₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hx2 : (2 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx8 : 8 / d ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    let n := ⌊x⌋₊
    have hnN₀ : N₀ ≤ n := Nat.le_floor hxN₀
    have hlt_add : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hn_pos : (0 : ℝ) < n := by linarith
    have hdens := hN₀ n hnN₀
    rw [ProbabilityTheory.natInitialDensity_def, lt_div_iff₀ hn_pos] at hdens
    have habs := (abs_le.mp (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one B n)).2
    rw [← natInitialCount_eq_dynamicsPrefixCard, Dynamics.prefixCardIcc_def] at habs
    have hdx : 8 ≤ x * d := (div_le_iff₀ hd_pos).mp hx8
    have hmul : (d / 2) * (x / 2) ≤ (d / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · rintro ⟨c, hc, hev⟩
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
    have hev_nat : ∀ᶠ n : ℕ in Filter.atTop, c / 2 ≤ ProbabilityTheory.natInitialDensity B n := by
      refine eventually_atTop.mpr ⟨max 1 (max ⌈X₀⌉₊ (⌈2 / c⌉₊ + 1)), fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_left _ _).trans hn)
      have hX₀_le : X₀ ≤ (n : ℝ) :=
        (Nat.le_ceil X₀).trans
          (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
      have hB_count := hX₀ (n : ℝ) hX₀_le
      rw [Nat.floor_natCast] at hB_count
      have habs := (abs_le.mp (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one B n)).1
      rw [← natInitialCount_eq_dynamicsPrefixCard, Dynamics.prefixCardIcc_def] at habs
      have hcn : 2 ≤ c * (n : ℝ) := by
        have hceil : ⌈2 / c⌉₊ + 1 ≤ n :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hdiv : 2 / c ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hceil)
        exact mul_comm (n : ℝ) c ▸ (div_le_iff₀ hc).mp hdiv
      rw [ProbabilityTheory.natInitialDensity_def, le_div_iff₀ hn_pos]
      linarith
    have hle : c / 2 ≤ ProbabilityTheory.lowerAsymptoticDensity B := by
      rw [ProbabilityTheory.lowerAsymptoticDensity_def]
      exact Filter.le_liminf_of_le (ProbabilityTheory.isCoboundedUnder_ge_natInitialDensity B)
        hev_nat
    linarith

/-- Filter-cardinality variant of `lowerAsymptoticDensity_pos_iff_exists_linear_lower`. -/
theorem lowerAsymptoticDensity_pos_iff_exists_linear_card_filter {B : Set ℕ}
    [DecidablePred (· ∈ B)] :
    0 < ProbabilityTheory.lowerAsymptoticDensity B ↔
      ∃ c > 0, ∀ᶠ x : ℝ in Filter.atTop,
        c * x ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B)).card : ℝ) := by
  rw [lowerAsymptoticDensity_pos_iff_exists_linear_lower]
  constructor <;> rintro ⟨c, hc, hev⟩ <;> refine ⟨c, hc, hev.mono fun x hx ↦ ?_⟩
  · rwa [← Dynamics.prefixCardIcc_eq_card_filter, Dynamics.prefixCardIcc_def]
  · rwa [← Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_eq_card_filter]

/-- Shifted eventual Schnirelmann basis theorem under positive lower asymptotic density: if
$B \subseteq \mathbb{N}$ contains two consecutive integers $b_0, b_0 + 1 \in B$ and satisfies
$\underline{d}(B) > 0$, then $s \cdot B$ contains all sufficiently large natural numbers for some
$s \ge 1$. -/
theorem eventually_mem_nsmul_of_mem_succ_of_lowerAsymptoticDensity_pos {B : Set ℕ} {b₀ : ℕ}
    (hb₀ : b₀ ∈ B) (hb₁ : b₀ + 1 ∈ B)
    (hd : 0 < ProbabilityTheory.lowerAsymptoticDensity B) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, n ∈ s • B :=
  eventually_mem_nsmul_of_mem_succ_of_linear_ncard hb₀ hb₁
    (lowerAsymptoticDensity_pos_iff_exists_linear_lower.mp hd)

/-- If $|(B \cap [1, \lfloor x \rfloor])| \le C \cdot x / \sqrt{\log x}$ eventually as
$x \to \infty$ for some $C > 0$, then $\overline{d}(B) = 0$. -/
theorem upperNaturalDensity_eq_zero_of_le_div_sqrt_log {B : Set ℕ}
    (hB : ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ((B ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) ≤ C * (x / Real.sqrt (Real.log x))) :
    Dynamics.upperNaturalDensity B = 0 := by
  obtain ⟨C, hC, hev⟩ := hB
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  have hle_eps : ∀ ε > 0, Dynamics.upperNaturalDensity B ≤ ε := fun ε hε ↦ by
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    let M : ℝ := max X₀ (max 2 (Real.exp ((C / ε) ^ 2)))
    refine eventually_atTop.mpr ⟨⌈M⌉₊ + 1, fun N hN ↦ ?_⟩
    have hM_le : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast Nat.le_of_succ_le hN)
    have hX₀_le : X₀ ≤ (N : ℝ) := (le_max_left _ _).trans hM_le
    have h2_le : (2 : ℝ) ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hM_le
    have hexp_le : Real.exp ((C / ε) ^ 2) ≤ (N : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le
    have hN_pos : (0 : ℝ) < N := by linarith
    have hcount := hX₀ (N : ℝ) hX₀_le
    rw [Nat.floor_natCast, ← Dynamics.prefixCardIcc_def] at hcount
    have hsq_le_log : (C / ε) ^ 2 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp ((C / ε) ^ 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hdiv_le_sqrt : C / ε ≤ Real.sqrt (Real.log (N : ℝ)) :=
      Real.le_sqrt_of_sq_le hsq_le_log
    have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
      lt_of_lt_of_le (div_pos hC hε) hdiv_le_sqrt
    have hratio :
        (Dynamics.prefixCardIcc B N : ℝ) / (N : ℝ) ≤ C / Real.sqrt (Real.log (N : ℝ)) := by
      rw [div_le_iff₀ hN_pos]
      calc (Dynamics.prefixCardIcc B N : ℝ)
          ≤ C * ((N : ℝ) / Real.sqrt (Real.log (N : ℝ))) := hcount
        _ = C / Real.sqrt (Real.log (N : ℝ)) * (N : ℝ) := by ring
    refine hratio.trans ((div_le_iff₀ hsqrt_pos).mpr ?_)
    calc C = ε * (C / ε) := (mul_div_cancel₀ C hε.ne').symm
      _ ≤ ε * Real.sqrt (Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le_sqrt hε.le
  refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg B)
  by_contra! hpos
  linarith [hle_eps (Dynamics.upperNaturalDensity B / 2) (by linarith)]

/-- If $|(B \cap [1, \lfloor x \rfloor])| \le C \cdot x / \sqrt{\log x}$ eventually as
$x \to \infty$ for some $C > 0$, then $B$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_zero_of_le_div_sqrt_log {B : Set ℕ}
    (hB : ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ((B ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) ≤ C * (x / Real.sqrt (Real.log x))) :
    ProbabilityTheory.HasAsymptoticDensity B 0 :=
  ProbabilityTheory.hasAsymptoticDensity_zero_of_upper_eq_zero
    (upperNaturalDensity_eq_zero_of_le_div_sqrt_log hB)

/-- If $|(B \cap [1, \lfloor x \rfloor])| \le C \cdot x / \sqrt{\log x}$ eventually as
$x \to \infty$ for some $C > 0$, then $\underline{d}(B) = 0$. -/
theorem lowerAsymptoticDensity_eq_zero_of_le_div_sqrt_log {B : Set ℕ}
    (hB : ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ((B ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) ≤ C * (x / Real.sqrt (Real.log x))) :
    ProbabilityTheory.lowerAsymptoticDensity B = 0 :=
  (hasAsymptoticDensity_zero_of_le_div_sqrt_log hB).lowerAsymptoticDensity_eq

end Papers.arxiv_2201_12783
