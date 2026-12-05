module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Underapproximation by
   Egyptian fractions", arXiv:2202.00191, https://arxiv.org/abs/2202.00191, DOI:
   https://doi.org/10.1016/j.jnt.2022.07.005. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00191.Greedy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Best $n$-Term Egyptian Underapproximations

Formalization of Section 3 (`Egyptian:section:BestApproximation`, lines 501–664) of Melvyn B.
Nathanson, *Underapproximation by Egyptian fractions* (`arXiv:2202.00191`): the set
`underapproxSet n θ` (`U_n(θ)`), the supremum `bestUnderapprox n θ` (`u_n(θ)`), the predicates
`IsBestUnderapproxSeq` and `IsUniqueBestUnderapproxSeq`, and Theorem 3
(`Egyptian:theorem:BestUnderapproximation`) proving attainment, strict inequality `u_n(θ) < θ`,
and rationality of `u_n(θ)` for every `n ≥ 1` and `θ ∈ (0, 1]`.

## Main declarations

* `Papers.arxiv_2202_00191.underapproxSet`
* `Papers.arxiv_2202_00191.underapproxSet_nonempty`
* `Papers.arxiv_2202_00191.bestUnderapprox`
* `Papers.arxiv_2202_00191.bestUnderapprox_le`
* `Papers.arxiv_2202_00191.sum_le_bestUnderapprox`
* `Papers.arxiv_2202_00191.IsBestUnderapproxSeq`
* `Papers.arxiv_2202_00191.isBestUnderapproxSeq_iff_forall_le`
* `Papers.arxiv_2202_00191.IsUniqueBestUnderapproxSeq`
* `Papers.arxiv_2202_00191.isUniqueBestUnderapproxSeq_iff_forall_imp_eq`
* `Papers.arxiv_2202_00191.exists_bestUnderapproxSeq`
* `Papers.arxiv_2202_00191.bestUnderapprox_lt`
* `Papers.arxiv_2202_00191.bestUnderapprox_isRat`

## Source correspondence

* Section 3 (`Egyptian:section:BestApproximation`, lines 501–664): `underapproxSet`,
  `bestUnderapprox`, `IsBestUnderapproxSeq`, `IsUniqueBestUnderapproxSeq`.
* Theorem 3 (`Egyptian:theorem:BestUnderapproximation`, lines 533–664):
  `exists_bestUnderapproxSeq`, `bestUnderapprox_lt`, `bestUnderapprox_isRat`.

## Proof notes

The inductive prefix-bounding construction (`exists_prefixBounds_cofinal`) uses the non-strict
bound `x_{k+1} ≤ (n - k) c_{k+1}^{(y)}` (equivalently `x_{k+1} < (n - k) c_{k+1}^{(y)} + 1`) so
that each branch witness `c^{(y)}` remains inside the bounded subset at every step, including
`k = n - 1`.
-/

public section

namespace Papers.arxiv_2202_00191

/-! ### The set of `n`-term underapproximations and `u_n(θ)` -/

/-- The set `{x | IsUnderapproxSeq θ x}` of all `n`-term Egyptian underapproximation sequences of
`θ`. -/
def underapproxSet (n : ℕ) (θ : ℝ) : Set (Fin n → ℕ) := {x | IsUnderapproxSeq θ x}

/-- Definitional unfolding lemma for `underapproxSet`. -/
theorem underapproxSet_def (n : ℕ) (θ : ℝ) :
    underapproxSet n θ = {x | IsUnderapproxSeq θ x} := by rfl

/-- Membership characterization of `underapproxSet`. -/
@[simp, grind =] theorem mem_underapproxSet_iff {n : ℕ} {θ : ℝ} {x : Fin n → ℕ} :
    x ∈ underapproxSet n θ ↔ IsUnderapproxSeq θ x := Iff.rfl

/-- For `n ≥ 1` and `θ ∈ (0, 1]`, the set `underapproxSet n θ` is nonempty. -/
theorem underapproxSet_nonempty {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    (underapproxSet n θ).Nonempty :=
  ⟨greedySeqFin n θ, isUnderapproxSeq_greedySeqFin hn hθ⟩

/-- The supremum of `∑ i, 1 / (x i : ℝ)` over all `x ∈ underapproxSet n θ`, i.e., the best
`n`-term Egyptian underapproximation of `θ`. -/
noncomputable def bestUnderapprox (n : ℕ) (θ : ℝ) : ℝ :=
  sSup ((fun x : Fin n → ℕ ↦ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) '' underapproxSet n θ)

/-- Definitional unfolding lemma for `bestUnderapprox`. -/
theorem bestUnderapprox_def (n : ℕ) (θ : ℝ) :
    bestUnderapprox n θ =
      sSup ((fun x : Fin n → ℕ ↦ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ)) '' underapproxSet n θ) := by
  rfl

/-- For `n ≥ 1` and `θ ∈ (0, 1]`, `bestUnderapprox n θ ≤ θ`. -/
theorem bestUnderapprox_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    bestUnderapprox n θ ≤ θ := by
  obtain ⟨x₀, hx₀⟩ := underapproxSet_nonempty hn hθ
  rw [bestUnderapprox_def]
  refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  rw [mem_underapproxSet_iff] at hx
  exact hx.sum_lt.le

/-! ### Prefix-bounding induction for attainment of `bestUnderapprox` -/

private def prefixBoundedSet (n k : ℕ) (θ : ℝ) (B : ℕ → ℕ) : Set (Fin n → ℕ) :=
  {x ∈ underapproxSet n θ | ∀ i : Fin n, i.1 < k → x i < B i.1}

private lemma finite_bounded_pi (k : ℕ) (B : ℕ → ℕ) :
    ({x : Fin k → ℕ | ∀ i : Fin k, x i < B i.1}).Finite := by
  let M : ℕ := Finset.univ.sup (fun i : Fin k ↦ B i.1)
  refine (Set.finite_range (fun (f : Fin k → Fin M) (i : Fin k) ↦ (f i).1)).subset ?_
  intro x hx
  exact ⟨fun i ↦ ⟨x i, lt_of_lt_of_le (hx i)
    (Finset.le_sup (f := fun i : Fin k ↦ B i.1) (Finset.mem_univ i))⟩, rfl⟩

private lemma sum_inv_le_of_prefix_eq {n k : ℕ} (hk : k < n) {x c : Fin n → ℕ}
    (hx : IsEgyptianSeq x) (hc : IsEgyptianSeq c)
    (hpre : ∀ i : Fin n, i.1 < k → x i = c i)
    (hbound : (n - k) * c ⟨k, hk⟩ ≤ x ⟨k, hk⟩) :
    ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (c i : ℝ) := by
  let s₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < k)
  have hsplit_x :
      ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) =
        ∑ i ∈ s₁, (1 : ℝ) / (x i : ℝ) + ∑ i ∈ s₁ᶜ, (1 : ℝ) / (x i : ℝ) :=
    (Finset.sum_add_sum_compl s₁ (fun i : Fin n ↦ (1 : ℝ) / (x i : ℝ))).symm
  have hsplit_c :
      ∑ i : Fin n, (1 : ℝ) / (c i : ℝ) =
        ∑ i ∈ s₁, (1 : ℝ) / (c i : ℝ) + ∑ i ∈ s₁ᶜ, (1 : ℝ) / (c i : ℝ) :=
    (Finset.sum_add_sum_compl s₁ (fun i : Fin n ↦ (1 : ℝ) / (c i : ℝ))).symm
  have hpre_sum : ∑ i ∈ s₁, (1 : ℝ) / (x i : ℝ) = ∑ i ∈ s₁, (1 : ℝ) / (c i : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_filter.mp hi).2]
  have hs₁_eq : s₁ = Finset.map ⟨Fin.castLE hk.le, Fin.castLE_injective hk.le⟩ Finset.univ := by
    ext i
    simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.2
  have hs₁_card : s₁.card = k := by rw [hs₁_eq, Finset.card_map, Finset.card_fin]
  have hs₂_card : s₁ᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hs₁_card]
  have hxk_pos : (0 : ℝ) < (x ⟨k, hk⟩ : ℝ) := Nat.cast_pos.mpr (hx.pos ⟨k, hk⟩)
  have hck_pos : (0 : ℝ) < (c ⟨k, hk⟩ : ℝ) := Nat.cast_pos.mpr (hc.pos ⟨k, hk⟩)
  have htail_x :
      ∑ i ∈ s₁ᶜ, (1 : ℝ) / (x i : ℝ) ≤ ((n - k : ℕ) : ℝ) / (x ⟨k, hk⟩ : ℝ) := by
    have hle : ∑ i ∈ s₁ᶜ, (1 : ℝ) / (x i : ℝ) ≤ ∑ _i ∈ s₁ᶜ, (1 : ℝ) / (x ⟨k, hk⟩ : ℝ) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik_not : ¬ i.1 < k := by
        simpa [s₁, Finset.mem_compl, Finset.mem_filter] using hi
      have hik : (⟨k, hk⟩ : Fin n) ≤ i := Fin.le_def.mpr (Nat.not_lt.mp hik_not)
      exact one_div_le_one_div_of_le hxk_pos (Nat.cast_le.mpr (hx.monotone hik))
    refine hle.trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hs₂_card, mul_one_div]
  have hmid : ((n - k : ℕ) : ℝ) / (x ⟨k, hk⟩ : ℝ) ≤ (1 : ℝ) / (c ⟨k, hk⟩ : ℝ) := by
    have hcast : ((n - k : ℕ) : ℝ) * (c ⟨k, hk⟩ : ℝ) ≤ (x ⟨k, hk⟩ : ℝ) := by exact_mod_cast hbound
    exact (div_le_div_iff₀ hxk_pos hck_pos).mpr (by linarith)
  have htail_c : (1 : ℝ) / (c ⟨k, hk⟩ : ℝ) ≤ ∑ i ∈ s₁ᶜ, (1 : ℝ) / (c i : ℝ) := by
    refine Finset.single_le_sum (f := fun i : Fin n ↦ (1 : ℝ) / (c i : ℝ))
      (fun i _ ↦ by positivity) ?_
    simp [s₁]
  linarith

private lemma exists_prefixBounds_cofinal {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    ∀ k ≤ n, ∃ B : ℕ → ℕ,
      (prefixBoundedSet n k θ B).Nonempty ∧
      ∀ x ∈ underapproxSet n θ, ∃ z ∈ prefixBoundedSet n k θ B,
        ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (z i : ℝ) := by
  classical
  intro k hk_le
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := underapproxSet_nonempty hn hθ
      exact ⟨x₀, hx₀, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · intro x hx
      exact ⟨x, ⟨hx, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩, le_rfl⟩
  | succ k ih =>
    have hk : k < n := hk_le
    obtain ⟨B, hne, hcof⟩ := ih (Nat.le_of_succ_le hk_le)
    let Y : Set (Fin k → ℕ) :=
      {y | ∃ x ∈ prefixBoundedSet n k θ B, ∀ j : Fin k, x ⟨j.1, lt_trans j.2 hk⟩ = y j}
    have hY_bound : ∀ y ∈ Y, ∀ j : Fin k, y j < B j.1 := by
      rintro y ⟨x, hx, hxy⟩ j
      rw [← hxy j]
      exact hx.2 ⟨j.1, lt_trans j.2 hk⟩ j.2
    have hY_fin : Y.Finite := (finite_bounded_pi k B).subset fun y hy j ↦ hY_bound y hy j
    let c : (Fin k → ℕ) → (Fin n → ℕ) :=
      fun y ↦ if hy : y ∈ Y then Classical.choose hy else fun _ ↦ 0
    have hc_mem : ∀ {y : Fin k → ℕ}, y ∈ Y → c y ∈ prefixBoundedSet n k θ B := by
      intro y hy
      simp only [c, hy, ↓reduceDIte]
      exact (Classical.choose_spec hy).1
    have hc_eq : ∀ {y : Fin k → ℕ}, y ∈ Y →
        ∀ j : Fin k, c y ⟨j.1, lt_trans j.2 hk⟩ = y j := by
      intro y hy
      simp only [c, hy, ↓reduceDIte]
      exact (Classical.choose_spec hy).2
    let xStar : ℕ := hY_fin.toFinset.sup (fun y ↦ (n - k) * c y ⟨k, hk⟩ + 1)
    let B' : ℕ → ℕ := fun i ↦ if i = k then xStar else B i
    have hc_next : ∀ {y : Fin k → ℕ}, y ∈ Y → c y ∈ prefixBoundedSet n (k + 1) θ B' := by
      intro y hy
      refine ⟨(hc_mem hy).1, fun i hi ↦ ?_⟩
      by_cases hik : i.1 = k
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
        have hle_sup : (n - k) * c y ⟨k, hk⟩ + 1 ≤ xStar :=
          Finset.le_sup (f := fun y ↦ (n - k) * c y ⟨k, hk⟩ + 1) (hY_fin.mem_toFinset.mpr hy)
        have hself : c y ⟨k, hk⟩ < (n - k) * c y ⟨k, hk⟩ + 1 :=
          Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hk))
        simpa [B', hik, hi_eq] using lt_of_lt_of_le hself hle_sup
      · have hik_lt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
        simpa [B', hik] using (hc_mem hy).2 i hik_lt
    refine ⟨B', ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hne
      let y₀ : Fin k → ℕ := fun j ↦ x₀ ⟨j.1, lt_trans j.2 hk⟩
      have hy₀ : y₀ ∈ Y := ⟨x₀, hx₀, fun _ ↦ rfl⟩
      exact ⟨c y₀, hc_next hy₀⟩
    · intro x hx
      obtain ⟨w, hw, hxw⟩ := hcof x hx
      let y : Fin k → ℕ := fun j ↦ w ⟨j.1, lt_trans j.2 hk⟩
      have hy : y ∈ Y := ⟨w, hw, fun _ ↦ rfl⟩
      by_cases hwk : w ⟨k, hk⟩ < (n - k) * c y ⟨k, hk⟩ + 1
      · refine ⟨w, ⟨hw.1, fun i hi ↦ ?_⟩, hxw⟩
        by_cases hik : i.1 = k
        · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
          have hle_sup : (n - k) * c y ⟨k, hk⟩ + 1 ≤ xStar :=
            Finset.le_sup (f := fun y ↦ (n - k) * c y ⟨k, hk⟩ + 1) (hY_fin.mem_toFinset.mpr hy)
          simpa [B', hik, hi_eq] using lt_of_lt_of_le hwk hle_sup
        · have hik_lt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik
          simpa [B', hik] using hw.2 i hik_lt
      · have hbound : (n - k) * c y ⟨k, hk⟩ ≤ w ⟨k, hk⟩ := by omega
        have hpre : ∀ i : Fin n, i.1 < k → w i = c y i := fun i hi ↦ by
          have := hc_eq hy ⟨i.1, hi⟩
          simpa [y] using this.symm
        have hw_eg : IsEgyptianSeq w := (mem_underapproxSet_iff.mp hw.1).isEgyptianSeq
        have hc_eg : IsEgyptianSeq (c y) := (mem_underapproxSet_iff.mp (hc_mem hy).1).isEgyptianSeq
        exact ⟨c y, hc_next hy, hxw.trans (sum_inv_le_of_prefix_eq hk hw_eg hc_eg hpre hbound)⟩

private lemma exists_max_underapproxSeq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    ∃ b ∈ underapproxSet n θ, ∀ x ∈ underapproxSet n θ,
      ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) := by
  classical
  obtain ⟨B, hne, hcof⟩ := exists_prefixBounds_cofinal hn hθ n le_rfl
  have hfin : (prefixBoundedSet n n θ B).Finite :=
    (finite_bounded_pi n B).subset fun _ hx i ↦ hx.2 i i.isLt
  have hne_fs : hfin.toFinset.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, hfin.mem_toFinset.mpr hx₀⟩
  obtain ⟨b, hb_fs, hb_max⟩ :=
    Finset.exists_max_image hfin.toFinset (fun x : Fin n → ℕ ↦ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ))
      hne_fs
  refine ⟨b, (hfin.mem_toFinset.mp hb_fs).1, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := hcof x hx
  exact hxz.trans (hb_max z (hfin.mem_toFinset.mpr hz))

/-- Every `n`-term underapproximation of `θ` has reciprocal sum at most `bestUnderapprox n θ`. -/
theorem sum_le_bestUnderapprox {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1)
    {x : Fin n → ℕ} (hx : x ∈ underapproxSet n θ) :
    ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ bestUnderapprox n θ := by
  obtain ⟨b, -, hb_max⟩ := exists_max_underapproxSeq hn hθ
  rw [bestUnderapprox_def]
  refine le_csSup ⟨∑ i : Fin n, (1 : ℝ) / (b i : ℝ), ?_⟩ ⟨x, hx, rfl⟩
  rintro r ⟨y, hy, rfl⟩
  exact hb_max y hy

/-! ### Best and uniquely best underapproximation sequences -/

/-- A tuple `b : Fin n → ℕ` is a best `n`-term Egyptian underapproximation sequence of `θ` if
`b ∈ underapproxSet n θ` and `bestUnderapprox n θ = ∑ i : Fin n, 1 / (b i : ℝ)`. -/
def IsBestUnderapproxSeq {n : ℕ} (θ : ℝ) (b : Fin n → ℕ) : Prop :=
  b ∈ underapproxSet n θ ∧ bestUnderapprox n θ = ∑ i : Fin n, (1 : ℝ) / (b i : ℝ)

/-- Definitional unfolding lemma for `IsBestUnderapproxSeq`. -/
theorem isBestUnderapproxSeq_def {n : ℕ} {θ : ℝ} {b : Fin n → ℕ} :
    IsBestUnderapproxSeq θ b ↔
      b ∈ underapproxSet n θ ∧ bestUnderapprox n θ = ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) :=
  Iff.rfl

/-- Simplification characterization of `IsBestUnderapproxSeq`. -/
@[simp, grind =] theorem isBestUnderapproxSeq_iff {n : ℕ} {θ : ℝ} {b : Fin n → ℕ} :
    IsBestUnderapproxSeq θ b ↔
      b ∈ underapproxSet n θ ∧ bestUnderapprox n θ = ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) :=
  Iff.rfl

/-- Characterization of `IsBestUnderapproxSeq` as a maximizer over `underapproxSet n θ`. -/
theorem isBestUnderapproxSeq_iff_forall_le {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 1) {b : Fin n → ℕ} :
    IsBestUnderapproxSeq θ b ↔
      b ∈ underapproxSet n θ ∧
        ∀ x ∈ underapproxSet n θ,
          ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) := by
  rw [isBestUnderapproxSeq_iff]
  constructor
  · rintro ⟨hb, heq⟩
    exact ⟨hb, fun x hx ↦ (sum_le_bestUnderapprox hn hθ hx).trans_eq heq⟩
  · rintro ⟨hb, hmax⟩
    refine ⟨hb, le_antisymm ?_ (sum_le_bestUnderapprox hn hθ hb)⟩
    rw [bestUnderapprox_def]
    refine csSup_le ⟨_, ⟨b, hb, rfl⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact hmax x hx

/-- A tuple `b : Fin n → ℕ` is the unique best `n`-term Egyptian underapproximation sequence of `θ`
if it satisfies `IsBestUnderapproxSeq θ b` and equals every other best sequence. -/
def IsUniqueBestUnderapproxSeq {n : ℕ} (θ : ℝ) (b : Fin n → ℕ) : Prop :=
  IsBestUnderapproxSeq θ b ∧ ∀ x, IsBestUnderapproxSeq θ x → x = b

/-- Definitional unfolding lemma for `IsUniqueBestUnderapproxSeq`. -/
theorem isUniqueBestUnderapproxSeq_def {n : ℕ} {θ : ℝ} {b : Fin n → ℕ} :
    IsUniqueBestUnderapproxSeq θ b ↔
      IsBestUnderapproxSeq θ b ∧ ∀ x, IsBestUnderapproxSeq θ x → x = b :=
  Iff.rfl

/-- Simplification characterization of `IsUniqueBestUnderapproxSeq`. -/
@[simp, grind =] theorem isUniqueBestUnderapproxSeq_iff {n : ℕ} {θ : ℝ} {b : Fin n → ℕ} :
    IsUniqueBestUnderapproxSeq θ b ↔
      IsBestUnderapproxSeq θ b ∧ ∀ x, IsBestUnderapproxSeq θ x → x = b :=
  Iff.rfl

/-- Characterization of `IsUniqueBestUnderapproxSeq` by uniqueness among sequences achieving at
least the reciprocal sum of `b`. -/
theorem isUniqueBestUnderapproxSeq_iff_forall_imp_eq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc 0 1) {b : Fin n → ℕ} :
    IsUniqueBestUnderapproxSeq θ b ↔
      b ∈ underapproxSet n θ ∧
        ∀ x ∈ underapproxSet n θ,
          ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) → x = b := by
  rw [isUniqueBestUnderapproxSeq_iff, isBestUnderapproxSeq_iff_forall_le hn hθ]
  constructor
  · rintro ⟨⟨hb, hmax⟩, huniq⟩
    refine ⟨hb, fun x hx hle ↦ huniq x ?_⟩
    exact (isBestUnderapproxSeq_iff_forall_le hn hθ).mpr ⟨hx, fun y hy ↦ (hmax y hy).trans hle⟩
  · rintro ⟨hb, himp⟩
    have hmax : ∀ x ∈ underapproxSet n θ,
        ∑ i : Fin n, (1 : ℝ) / (x i : ℝ) ≤ ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) := by
      intro x hx
      by_contra! hlt
      have hxb : x = b := himp x hx hlt.le
      subst hxb
      exact lt_irrefl _ hlt
    refine ⟨⟨hb, hmax⟩, fun x hx_best ↦ ?_⟩
    obtain ⟨hx_mem, hx_max⟩ := (isBestUnderapproxSeq_iff_forall_le hn hθ).mp hx_best
    exact himp x hx_mem (hx_max b hb)

/-! ### Attainment, strict inequality, and rationality of `bestUnderapprox` -/

/-- For all `n ≥ 1` and `θ ∈ (0, 1]`, there exists a sequence `b ∈ underapproxSet n θ` attaining
`bestUnderapprox n θ = ∑ i : Fin n, 1 / (b i : ℝ) < θ`. -/
theorem exists_bestUnderapproxSeq {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    ∃ b ∈ underapproxSet n θ,
      bestUnderapprox n θ = ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) ∧
        ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) < θ := by
  obtain ⟨b, hb_mem, hb_max⟩ := exists_max_underapproxSeq hn hθ
  have hsup_le : bestUnderapprox n θ ≤ ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) := by
    rw [bestUnderapprox_def]
    refine csSup_le ⟨_, ⟨b, hb_mem, rfl⟩⟩ ?_
    rintro r ⟨x, hx, rfl⟩
    exact hb_max x hx
  have hle_sup : ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) ≤ bestUnderapprox n θ :=
    sum_le_bestUnderapprox hn hθ hb_mem
  have hlt : ∑ i : Fin n, (1 : ℝ) / (b i : ℝ) < θ :=
    (mem_underapproxSet_iff.mp hb_mem).sum_lt
  exact ⟨b, hb_mem, le_antisymm hsup_le hle_sup, hlt⟩

/-- For all `n ≥ 1` and `θ ∈ (0, 1]`, `bestUnderapprox n θ < θ`. -/
theorem bestUnderapprox_lt {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    bestUnderapprox n θ < θ := by
  obtain ⟨b, -, h_eq, h_lt⟩ := exists_bestUnderapproxSeq hn hθ
  simpa [h_eq] using h_lt

/-- For all `n ≥ 1` and `θ ∈ (0, 1]`, `bestUnderapprox n θ` is a rational number. -/
theorem bestUnderapprox_isRat {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 1) :
    ∃ q : ℚ, (q : ℝ) = bestUnderapprox n θ := by
  obtain ⟨b, -, h_eq, -⟩ := exists_bestUnderapproxSeq hn hθ
  refine ⟨∑ i : Fin n, (1 : ℚ) / (b i : ℚ), ?_⟩
  rw [h_eq]
  change (Rat.castHom ℝ) (∑ i : Fin n, (1 : ℚ) / (b i : ℚ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Rat.coe_castHom]
  push_cast
  rfl

end Papers.arxiv_2202_00191
