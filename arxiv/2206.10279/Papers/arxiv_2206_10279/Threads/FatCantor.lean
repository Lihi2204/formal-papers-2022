module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Hájek, Andrés Quilis, "A complete
   metric space without non-trivial separable Lipschitz retracts", arXiv:2206.10279,
   https://arxiv.org/abs/2206.10279, DOI: https://doi.org/10.1016/j.jfa.2023.109941. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2206_10279.Threads.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Fat Cantor Threads with Infinitely Many Gaps

This module formalizes the construction and properties of the fat Cantor $\mathbb{R}$-threads
$T_\gamma(1, a)$ from Section 2.3 (excluding `\label{changingextremes}`) of Petr Hájek and Andrés
Quilis, *A complete metric space without non-trivial separable Lipschitz retracts*
(`arXiv:2206.10279`
`A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`, `arXiv:2206.10279`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_10279`:

- `ratEnum`, `ratPos`, `exists_ratPos_mem_Ioo`: fixed enumeration of $\mathbb{Q} \cap (0, 1)$ and
  density in nontrivial subintervals of $[0, 1]$.
- `DeltaSeq`, `DeltaSeq.exists_le_and_lt`, `DeltaSeq.exists_lt`, `card_deltaSeq`: the
  continuum-sized family $\Delta$ of fast-decaying positive antitone sequences
  $\gamma = (\gamma_i)_{i \in \mathbb{N}}$.
- `gapIdx`, `gapInterval`, `fatThreadSet`, `fatThread`: inductive gap indices, open gap intervals,
  the fat Cantor subset $T_\gamma \subseteq [0, 1]$, and the thread $T_\gamma(1, a)$ of length $1$
  and width $a$.
- `isClosed_fatThreadSet`, `isCompact_fatThreadSet`, `one_half_lt_volume_fatThreadSet`,
  `one_half_le_volume_fatThreadSet`, `zero_mem_fatThreadSet`, `one_mem_fatThreadSet`,
  `isGap_fatThread_iff`, `gapLength_fatThread_eq`, `interior_fatThreadSet_eq_empty`,
  `infinite_gaps_in_Ioo_of_pos_volume`, `exists_deltaSeq_Ioo_nonempty_no_gaps`: compactness,
  measure, and gap properties of $T_\gamma(1, a)$, plus a counterexample and positive-measure
  repair for the open-interval claim.
- `instTotallySeparatedSpace_fatThread`, `exists_isClopen_mem_diam_lt`: total separatedness of
  $T_\gamma(1, a)$ and small clopen neighborhoods.

## Source correspondence

- `arXiv:2206.10279`
  `A_complete_metric_space_with_no_non-trivial_separable_Lipschitz_retracts.tex`:
  - Section 2.3 (lines 614–638): `ratEnum`, `ratPos`, `DeltaSeq`, `gapIdx`, `gapInterval`,
    `fatThreadSet`.
  - Section 2.3 (`\label{propertieslgamma}`, lines 640–665): `isClosed_fatThreadSet`,
    `isCompact_fatThreadSet`, `one_half_lt_volume_fatThreadSet`, `one_half_le_volume_fatThreadSet`,
    `zero_mem_fatThreadSet`, `one_mem_fatThreadSet`, `isGap_fatThread_iff`,
    `gapLength_fatThread_eq`, `interior_fatThreadSet_eq_empty`,
    `infinite_gaps_in_Ioo_of_pos_volume`, `exists_deltaSeq_Ioo_nonempty_no_gaps`, `fatThread`,
    `DeltaSeq.exists_le_and_lt`, `DeltaSeq.exists_lt`.
  - Section 2.3 (`\label{totallyseparated}`, lines 667–676):
    `instTotallySeparatedSpace_fatThread`, `exists_isClopen_mem_diam_lt`.

## Formalization Notes

- Statement discrepancy in the second clause of `\label{propertieslgamma}` (Section 2.3, line 648
  of `arXiv:2206.10279`): the literal claim that $(x, x + \delta) \cap T_\gamma \neq \emptyset$
  implies infinitely many gaps in $(x, x + \delta)$ fails when two gaps share an endpoint
  $q_m \in T_\gamma$, as a small open interval around $q_m$ meets $T_\gamma$ only at $\{q_m\}$ and
  contains no gaps (`exists_deltaSeq_Ioo_nonempty_no_gaps`). Requiring positive measure
  `0 < volume (fatThreadSet γ ∩ Set.Ioo x y)` restores the conclusion
  (`infinite_gaps_in_Ioo_of_pos_volume`).
-/

@[expose] public section

namespace Papers.arxiv_2206_10279

open Filter Function MeasureTheory Metric Set
open scoped Cardinal NNReal Topology

/-! ### Enumeration of `ℚ ∩ (0, 1)` -/

/-- A fixed enumeration of the rational numbers in `(0, 1)`. -/
noncomputable def ratEnum : ℕ ≃ {q : ℚ // (0 : ℚ) < q ∧ q < 1} := by
  have hinf : Infinite {q : ℚ // (0 : ℚ) < q ∧ q < 1} :=
    Infinite.of_injective
      (fun n : ℕ ↦ ⟨1 / ((n : ℚ) + 2), by positivity, by
        rw [div_lt_one (by positivity)]; linarith⟩)
      fun m n h ↦ by
        have hval : (1 : ℚ) / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) := congrArg Subtype.val h
        have hm : (0 : ℚ) < (m : ℚ) + 2 := by positivity
        have hn : (0 : ℚ) < (n : ℚ) + 2 := by positivity
        rw [div_eq_div_iff hm.ne' hn.ne', one_mul, one_mul] at hval
        exact Nat.cast_injective (by linarith : (m : ℚ) = n)
  exact Classical.choice nonempty_equiv_of_countable

/-- The `n`-th rational number in `(0, 1)` viewed as a real number. -/
noncomputable def ratPos (n : ℕ) : ℝ := ((ratEnum n).1 : ℝ)

theorem ratPos_def (n : ℕ) : ratPos n = ((ratEnum n).1 : ℝ) := rfl

/-- Every `ratPos n` is strictly positive. -/
theorem ratPos_pos (n : ℕ) : 0 < ratPos n := by rw [ratPos_def]; exact_mod_cast (ratEnum n).2.1

/-- Every `ratPos n` is strictly less than `1`. -/
theorem ratPos_lt_one (n : ℕ) : ratPos n < 1 := by rw [ratPos_def]; exact_mod_cast (ratEnum n).2.2

/-- The enumeration `ratPos : ℕ → ℝ` is injective. -/
theorem ratPos_injective : Function.Injective ratPos := fun m n h ↦ by
  rw [ratPos_def, ratPos_def] at h
  exact ratEnum.injective (Subtype.ext (Rat.cast_injective h))

/-- Every nonempty open subinterval `(a, b) ⊆ (0, 1)` contains `ratPos n` for some `n`. -/
theorem exists_ratPos_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ n : ℕ, ratPos n ∈ Set.Ioo a b := by
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  refine ⟨ratEnum.symm ⟨q, by exact_mod_cast ha.trans_lt hqa,
    by exact_mod_cast hqb.trans_le hb⟩, ?_⟩
  rw [ratPos_def, ratEnum.apply_symm_apply]; exact ⟨hqa, hqb⟩

/-! ### The Sequence Family `DeltaSeq` -/

/-- A 0-indexed sequence `γ : ℕ → ℝ` in the family `Δ`: decreasing, strictly positive,
bounded above by `2 ^ (-(i + 2 : ℤ))`, and satisfying `ratPos 0 + γ 0 < 1`. -/
@[ext]
structure DeltaSeq where
  /-- The underlying sequence of gap lengths. -/
  toFun : ℕ → ℝ
  /-- The sequence is antitone (non-increasing). -/
  antitone : Antitone toFun
  /-- Every entry is strictly positive. -/
  pos : ∀ i, 0 < toFun i
  /-- Every entry satisfies `toFun i < 2 ^ (-(i + 2 : ℤ))`. -/
  lt_pow : ∀ i, toFun i < (2 : ℝ) ^ (-(i + 2 : ℤ))
  /-- The zeroth gap stays strictly inside `(0, 1)`. -/
  first_lt : ratPos 0 + toFun 0 < 1

namespace DeltaSeq

/-- Coercion from `DeltaSeq` to `ℕ → ℝ`. -/
instance instCoeFun : CoeFun DeltaSeq (fun _ ↦ ℕ → ℝ) where
  coe := DeltaSeq.toFun

private lemma two_zpow_neg_eq (i : ℕ) :
    (2 : ℝ) ^ (-(i + 2 : ℤ)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
  rw [show (-(i + 2 : ℤ)) = -((i : ℤ) + 2) by ring, zpow_neg, zpow_add₀ (by norm_num),
    zpow_natCast, mul_inv_rev, ← inv_pow]
  norm_num

/-- Every term of `γ : DeltaSeq` is strictly less than `1 / 4`. -/
theorem lt_one_quarter (γ : DeltaSeq) (i : ℕ) : γ.toFun i < 1 / 4 :=
  (γ.lt_pow i).trans_le ((zpow_le_zpow_right₀ (by norm_num) (by omega : -(i + 2 : ℤ) ≤ -2)).trans_eq
    (by norm_num))

/-- For every `i`, `ratPos 0 + γ.toFun i < 1`. -/
theorem first_add_lt_one (γ : DeltaSeq) (i : ℕ) : ratPos 0 + γ.toFun i < 1 :=
  (add_le_add_right (γ.antitone (Nat.zero_le i)) (ratPos 0)).trans_lt γ.first_lt

/-- Any `γ : DeltaSeq` eventually drops below any prescribed `r > 0`. -/
theorem exists_lt_at (γ : DeltaSeq) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ i, N ≤ i → γ.toFun i < r := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun i hi ↦ (γ.lt_pow i).trans_le (?_ : (2 : ℝ) ^ (-(i + 2 : ℤ)) ≤ r)⟩
  calc (2 : ℝ) ^ (-(i + 2 : ℤ))
      ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (1 / 2 : ℝ) ^ N := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ ≤ r := hN.le

/-- The sequence `γ.toFun` is summable. -/
theorem summable (γ : DeltaSeq) : Summable γ.toFun :=
  Summable.of_nonneg_of_le (fun i ↦ (γ.pos i).le)
    (fun i ↦ (γ.lt_pow i).le.trans_eq (two_zpow_neg_eq i))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- The sum `∑' i, γ.toFun i` is strictly less than `1 / 2`. -/
theorem tsum_lt_one_half (γ : DeltaSeq) : ∑' i, γ.toFun i < 1 / 2 := by
  have hgeom : Summable (fun i : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hlt : ∑' i, γ.toFun i < ∑' i : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i :=
    Summable.tsum_lt_tsum_of_nonneg (fun i ↦ (γ.pos i).le)
      (fun i ↦ (γ.lt_pow i).le.trans_eq (two_zpow_neg_eq i))
      ((γ.lt_pow 0).trans_eq (two_zpow_neg_eq 0)) hgeom
  have hsum : ∑' i : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i = 1 / 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  exact hlt.trans_eq hsum

/-- Given any positive antitone sequence `f : ℕ → ℝ` and `c > 0`, there exists `γ : DeltaSeq`
bounded above pointwise by `f` and strictly below `c`. -/
theorem exists_le_and_lt (f : ℕ → ℝ) (hf_anti : Antitone f) (hf_pos : ∀ i, 0 < f i)
    {c : ℝ} (hc : 0 < c) :
    ∃ γ : DeltaSeq, (∀ i, γ.toFun i ≤ f i) ∧ (∀ i, γ.toFun i < c) := by
  have h0_lt : 0 < (1 - ratPos 0) / 2 := by linarith [ratPos_lt_one 0]
  let g : ℕ → ℝ :=
    fun i ↦ min (f i) (min (c / 2) (min ((1 - ratPos 0) / 2) ((2 : ℝ) ^ (-(i + 3 : ℤ)))))
  have hg_anti : Antitone g :=
    hf_anti.min (Antitone.min antitone_const (Antitone.min antitone_const fun _ _ hij ↦
      zpow_le_zpow_right₀ (by norm_num) (by omega)))
  have hg_pos : ∀ i, 0 < g i := fun i ↦
    lt_min (hf_pos i) (lt_min (by positivity) (lt_min h0_lt (zpow_pos (by norm_num) _)))
  have hg_pow : ∀ i, g i < (2 : ℝ) ^ (-(i + 2 : ℤ)) := fun i ↦
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  have hg_first : ratPos 0 + g 0 < 1 := by
    have hle : g 0 ≤ (1 - ratPos 0) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [ratPos_lt_one 0]
  exact ⟨⟨g, hg_anti, hg_pos, hg_pow, hg_first⟩, fun _ ↦ min_le_left _ _,
    fun _ ↦ ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)⟩

/-- Given `c > 0`, there exists `γ : DeltaSeq` with all terms strictly less than `c`. -/
theorem exists_lt {c : ℝ} (hc : 0 < c) : ∃ γ : DeltaSeq, ∀ i, γ.toFun i < c := by
  obtain ⟨γ, -, hlt⟩ := exists_le_and_lt (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl) (fun _ ↦ one_pos) hc
  exact ⟨γ, hlt⟩

end DeltaSeq

/-- The family `DeltaSeq` has cardinality equal to the continuum. -/
theorem card_deltaSeq : Cardinal.mk DeltaSeq = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun γ : DeltaSeq ↦ γ.toFun) := fun _ _ h ↦ DeltaSeq.ext h
    calc Cardinal.mk DeltaSeq
        ≤ Cardinal.mk (ℕ → ℝ) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.continuum ^ Cardinal.aleph0 := by simp [Cardinal.mk_real]
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · let m₀ : ℝ := min (1 - ratPos 0) (1 / 2)
    have hm₀_pos : 0 < m₀ := lt_min (by linarith [ratPos_lt_one 0]) (by norm_num)
    have hm₀_le1 : m₀ ≤ 1 - ratPos 0 := min_le_left _ _
    have hm₀_le2 : m₀ ≤ 1 / 2 := min_le_right _ _
    let mkSeq : (ℕ → Bool) → DeltaSeq := fun b ↦
      { toFun := fun i ↦ (if b i then (3 / 4 : ℝ) else 1 / 2) * m₀ * (4 : ℝ) ^ (-(i + 2 : ℤ))
        antitone := fun i j hij ↦ by
          rcases eq_or_lt_of_le hij with rfl | hij_lt
          · exact le_rfl
          · have hcj : (if b j then (3 / 4 : ℝ) else 1 / 2) ≤ 3 / 4 := by cases b j <;> norm_num
            have hci : (1 / 2 : ℝ) ≤ if b i then (3 / 4 : ℝ) else 1 / 2 := by
              cases b i <;> norm_num
            have hpow : (4 : ℝ) ^ (-(j + 2 : ℤ)) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ (-(i + 2 : ℤ)) :=
              (zpow_le_zpow_right₀ (by norm_num)
                (by omega : -(j + 2 : ℤ) ≤ -(i + 2 : ℤ) - 1)).trans_eq
                (by rw [zpow_sub₀ (by norm_num), zpow_one, div_eq_inv_mul]; norm_num)
            have hpos4 : 0 < (4 : ℝ) ^ (-(i + 2 : ℤ)) := zpow_pos (by norm_num) _
            calc (if b j then (3 / 4 : ℝ) else 1 / 2) * m₀ * (4 : ℝ) ^ (-(j + 2 : ℤ))
                ≤ (3 / 4 : ℝ) * m₀ * ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(i + 2 : ℤ))) := by gcongr
              _ ≤ (1 / 2 : ℝ) * m₀ * (4 : ℝ) ^ (-(i + 2 : ℤ)) := by nlinarith
              _ ≤ (if b i then (3 / 4 : ℝ) else 1 / 2) * m₀ * (4 : ℝ) ^ (-(i + 2 : ℤ)) := by
                  gcongr
        pos := fun i ↦ mul_pos (mul_pos (by cases b i <;> norm_num) hm₀_pos)
          (zpow_pos (by norm_num) _)
        lt_pow := fun i ↦ by
          have hc : (if b i then (3 / 4 : ℝ) else 1 / 2) * m₀ < 1 := by
            have h1 : (if b i then (3 / 4 : ℝ) else 1 / 2) ≤ 3 / 4 := by cases b i <;> norm_num
            nlinarith
          have hpow_le : (4 : ℝ) ^ (-(i + 2 : ℤ)) ≤ (2 : ℝ) ^ (-(i + 2 : ℤ)) := by
            rw [show (-(i + 2 : ℤ)) = -((i + 2 : ℕ) : ℤ) by push_cast; ring,
              zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (pow_pos (by norm_num) _)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 4) (-(i + 2 : ℤ))]
        first_lt := by
          have hc : (if b 0 then (3 / 4 : ℝ) else 1 / 2) ≤ 3 / 4 := by cases b 0 <;> norm_num
          have hpow0 : (4 : ℝ) ^ (-((0 : ℕ) + 2 : ℤ)) = 1 / 16 := by norm_num
          linarith [ratPos_lt_one 0, show (if b 0 then (3 / 4 : ℝ) else 1 / 2) * m₀ *
            (4 : ℝ) ^ (-((0 : ℕ) + 2 : ℤ)) ≤ (3 / 64 : ℝ) * (1 - ratPos 0) by
              rw [hpow0]; nlinarith] }
    have hinj : Function.Injective mkSeq := fun b₁ b₂ h ↦ by
      ext i; have hi : (mkSeq b₁).toFun i = (mkSeq b₂).toFun i := congrArg (fun γ ↦ γ.toFun i) h
      have hm_ne : m₀ * (4 : ℝ) ^ (-(i + 2 : ℤ)) ≠ 0 :=
        mul_ne_zero hm₀_pos.ne' (zpow_ne_zero _ (by norm_num))
      have hcoef : (if b₁ i then (3 / 4 : ℝ) else 1 / 2) = (if b₂ i then (3 / 4 : ℝ) else 1 / 2) :=
        mul_right_cancel₀ hm_ne (by simpa [mkSeq, mul_assoc] using hi)
      cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all <;> norm_num at hcoef
    exact (by simp [← Cardinal.two_power_aleph0] :
      Cardinal.continuum = Cardinal.mk (ℕ → Bool)).trans_le (Cardinal.mk_le_of_injective hinj)

/-! ### Inductive Gap Construction and `fatThread` -/

private lemma card_two_mul_add_three_mul_zpow_le (i : ℕ) :
    ((2 * i + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(i + 3 : ℤ)) ≤ 1 / 2 := by
  have hnat : 2 * i + 3 ≤ 2 ^ (i + 2) := by
    induction i with
    | zero => norm_num
    | succ k ih =>
      have hpos : 2 ≤ 2 ^ (k + 2) :=
        (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      calc 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
        _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := Nat.add_le_add ih hpos
        _ = 2 ^ (k + 1 + 2) := by ring
  have hreal : ((2 * i + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (i + 2 : ℤ) := by exact_mod_cast hnat
  calc ((2 * i + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(i + 3 : ℤ))
      ≤ (2 : ℝ) ^ (i + 2 : ℤ) * (2 : ℝ) ^ (-(i + 3 : ℤ)) := by gcongr
    _ = (2 : ℝ) ^ (-1 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    _ = 1 / 2 := by norm_num

private lemma exists_rat_gap_disjoint (γ : DeltaSeq) (i : ℕ) (f : ℕ → ℕ) :
    ∃ n : ℕ, Set.Ioo (ratPos n) (ratPos n + γ.toFun (i + 1)) ⊆ Set.Ioo 0 1 ∧
      ∀ j ≤ i, Disjoint (Set.Ioo (ratPos n) (ratPos n + γ.toFun (i + 1)))
        (Set.Ioo (ratPos (f j)) (ratPos (f j) + γ.toFun j)) := by
  classical
  let a : ℕ → ℝ := fun j ↦ ratPos (f j)
  let b : ℕ → ℝ := fun j ↦ ratPos (f j) + γ.toFun j
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  let S : Finset ℕ := Finset.range (i + 1)
  let U_pts : Finset ℝ := (S.image fun j ↦ clamp (a j)) ∪ (S.image fun j ↦ clamp (b j))
  let P : Finset ℝ := insert 0 (insert 1 U_pts)
  have h0P : (0 : ℝ) ∈ P := Finset.mem_insert_self _ _
  have h1P : (1 : ℝ) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_bounds : ∀ x ∈ P, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    simp only [P, U_pts, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩]
  have hP_card_le : P.card ≤ 2 * i + 4 := by
    have h1 : P.card ≤ (insert 1 U_pts).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert 1 U_pts).card ≤ U_pts.card + 1 := Finset.card_insert_le _ _
    have h3 : U_pts.card ≤ (S.image fun j ↦ clamp (a j)).card +
        (S.image fun j ↦ clamp (b j)).card := Finset.card_union_le _ _
    have h4 : (S.image fun j ↦ clamp (a j)).card ≤ i + 1 := Finset.card_image_le.trans (by simp [S])
    have h5 : (S.image fun j ↦ clamp (b j)).card ≤ i + 1 := Finset.card_image_le.trans (by simp [S])
    omega
  have hP_card_ge : 2 ≤ P.card := by
    have h01 : ({0, 1} : Finset ℝ) ⊆ P := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simpa using Finset.card_le_card h01
  let m : ℕ := P.card - 1
  let emb : Fin P.card ↪o ℝ := P.orderEmbOfFin rfl
  let q : ℕ → ℝ := fun k ↦ emb ⟨min k m, by omega⟩
  have hq0 : q 0 = 0 := by
    rw [show q 0 = emb ⟨0, by omega⟩ from congrArg emb (Fin.ext (Nat.zero_min m)),
      Finset.orderEmbOfFin_zero rfl (by omega)]
    exact le_antisymm (Finset.min'_le _ _ h0P) ((hP_bounds _ (Finset.min'_mem P _)).1)
  have hqm : q m = 1 := by
    rw [show q m = emb ⟨P.card - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ from
      congrArg emb (Fin.ext (min_self m)), Finset.orderEmbOfFin_last rfl (by omega)]
    exact le_antisymm ((hP_bounds _ (Finset.max'_mem P _)).2) (Finset.le_max' _ _ h1P)
  have hq_bounds : ∀ k, 0 ≤ q k ∧ q k ≤ 1 := fun k ↦ hP_bounds _ (Finset.orderEmbOfFin_mem P rfl _)
  have hq_lt : ∀ k < m, q k < q (k + 1) := fun k hk ↦
    emb.strictMono (show min k m < min (k + 1) m by omega)
  have hq_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → q k₁ ≤ q k₂ := fun hk ↦
    emb.monotone (show min _ m ≤ min _ m by omega)
  have hno_P_between : ∀ k < m, ∀ x ∈ P, ¬ (q k < x ∧ x < q (k + 1)) :=
    fun k _ x hx ⟨hkx, hxk⟩ ↦ by
      obtain ⟨r, rfl⟩ : x ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
      rcases le_or_gt r.1 k with hrk | hkr
      · exact not_lt_of_ge (emb.monotone (show r.1 ≤ min k m by omega)) hkx
      · exact not_lt_of_ge (emb.monotone (show min (k + 1) m ≤ r.1 by omega)) hxk
  have hcell_dichotomy : ∀ k ∈ Finset.range m,
      (∀ j ∈ S, Disjoint (Set.Ioo (q k) (q (k + 1))) (Set.Icc (a j) (b j))) ∨
      (∃ j ∈ S, Set.Ioo (q k) (q (k + 1)) ⊆ Set.Icc (a j) (b j)) := fun k hk ↦ by
    have hkm : k < m := Finset.mem_range.mp hk
    by_cases hex : ∃ j ∈ S, ∃ x ∈ Set.Ioo (q k) (q (k + 1)), x ∈ Set.Icc (a j) (b j)
    · obtain ⟨j, hjS, x, ⟨hx1, hx2⟩, hxa, hxb⟩ := hex
      right; refine ⟨j, hjS, fun y ⟨hy1, hy2⟩ ↦ ⟨?_, ?_⟩⟩
      · by_contra hlt; push Not at hlt
        have hin : clamp (a j) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hjS)))
        have hlt_a := hy1.trans hlt; have ha_lt := hxa.trans_lt hx2
        have heq_c : clamp (a j) = a j := by
          simp only [clamp, min_eq_right (ha_lt.le.trans (hq_bounds (k + 1)).2),
            max_eq_right ((hq_bounds k).1.trans hlt_a.le)]
        exact hno_P_between k hkm (clamp (a j)) hin (by rw [heq_c]; exact ⟨hlt_a, ha_lt⟩)
      · by_contra hgt; push Not at hgt
        have hin : clamp (b j) ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjS)))
        have hb_gt := hx1.trans_le hxb; have hb_lt := hgt.trans hy2
        have heq_c : clamp (b j) = b j := by
          simp only [clamp, min_eq_right (hb_lt.le.trans (hq_bounds (k + 1)).2),
            max_eq_right ((hq_bounds k).1.trans hb_gt.le)]
        exact hno_P_between k hkm (clamp (b j)) hin (by rw [heq_c]; exact ⟨hb_gt, hb_lt⟩)
    · left; push Not at hex
      exact fun j hjS ↦ Set.disjoint_left.mpr fun x hx hx_ab ↦ hex j hjS x hx hx_ab
  let K_bad : Finset ℕ := (Finset.range m).filter
    fun k ↦ ∃ j ∈ S, Set.Ioo (q k) (q (k + 1)) ⊆ Set.Icc (a j) (b j)
  have hK_bad_sub : (⋃ k ∈ K_bad, Set.Ioo (q k) (q (k + 1))) ⊆ ⋃ j ∈ S, Set.Icc (a j) (b j) := by
    intro x hx; simp only [Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx; obtain ⟨j, hjS, hsub⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨j, hjS, hsub hxk⟩
  have hdisj_Ioo : Set.PairwiseDisjoint (K_bad : Set ℕ) (fun k ↦ Set.Ioo (q k) (q (k + 1))) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Set.Ioo (q k₁) (q (k₁ + 1))) (Set.Ioo (q k₂) (q (k₂ + 1)))
    rw [Set.Ioo_disjoint_Ioo]
    exact (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ (min_le_left _ _).trans ((hq_le hlt).trans (le_max_right _ _)))
      (fun hlt ↦ (min_le_right _ _).trans ((hq_le hlt).trans (le_max_left _ _)))
  have hvol_bad : (∑ k ∈ K_bad, ENNReal.ofReal (q (k + 1) - q k)) < ENNReal.ofReal (1 / 2) := by
    have hvol_lhs : (∑ k ∈ K_bad, ENNReal.ofReal (q (k + 1) - q k)) =
        MeasureTheory.volume (⋃ k ∈ K_bad, Set.Ioo (q k) (q (k + 1))) := by
      rw [MeasureTheory.measure_biUnion_finset hdisj_Ioo (fun _ _ ↦ measurableSet_Ioo)]
      exact Finset.sum_congr rfl fun k _ ↦ Real.volume_Ioo.symm
    have hvol_rhs : MeasureTheory.volume (⋃ j ∈ S, Set.Icc (a j) (b j)) ≤
        ∑ j ∈ S, ENNReal.ofReal (γ.toFun j) :=
      (MeasureTheory.measure_biUnion_finset_le _ _).trans_eq <|
        Finset.sum_congr rfl fun j _ ↦ by rw [Real.volume_Icc]; congr 1; simp only [a, b]; ring
    have hsum_γ : ∑ j ∈ S, ENNReal.ofReal (γ.toFun j) < ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (γ.pos j).le)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
        ((γ.summable.sum_le_tsum S fun j _ ↦ (γ.pos j).le).trans_lt γ.tsum_lt_one_half)
    exact hvol_lhs ▸ ((MeasureTheory.measure_mono hK_bad_sub).trans hvol_rhs).trans_lt hsum_γ
  have hbad_real : ∑ k ∈ K_bad, (q (k + 1) - q k) < 1 / 2 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k hk ↦
      sub_nonneg.mpr (hq_lt k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)).le] at hvol_bad
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hvol_bad
  let K_good : Finset ℕ := Finset.range m \ K_bad
  have hgood_real : 1 / 2 < ∑ k ∈ K_good, (q (k + 1) - q k) := by
    have htot : ∑ k ∈ Finset.range m, (q (k + 1) - q k) = 1 := by
      rw [Finset.sum_range_sub q m, hqm, hq0, sub_zero]
    have hsplit := Finset.sum_sdiff (s₁ := K_bad) (s₂ := Finset.range m)
      (Finset.filter_subset _ _) (f := fun k ↦ q (k + 1) - q k)
    linarith
  have hex_good : ∃ k ∈ K_good, γ.toFun (i + 1) < q (k + 1) - q k := by
    by_contra hno; push Not at hno
    have hsum_le : ∑ k ∈ K_good, (q (k + 1) - q k) ≤ (K_good.card : ℝ) * γ.toFun (i + 1) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hno
    have hcard_r : (K_good.card : ℝ) ≤ ((2 * i + 3 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (by simp [m]; omega)
    have hpow_le : γ.toFun (i + 1) ≤ (2 : ℝ) ^ (-(i + 3 : ℤ)) :=
      (γ.lt_pow (i + 1)).le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hbound : (K_good.card : ℝ) * γ.toFun (i + 1) ≤
        ((2 * i + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-(i + 3 : ℤ)) := by
      gcongr; exact (γ.pos (i + 1)).le
    linarith [card_two_mul_add_three_mul_zpow_le i]
  obtain ⟨k, hk_good, hk_len⟩ := hex_good
  have hkm : k < m := Finset.mem_range.mp (Finset.sdiff_subset hk_good)
  have hk_disj : ∀ j ∈ S, Disjoint (Set.Ioo (q k) (q (k + 1))) (Set.Icc (a j) (b j)) :=
    (hcell_dichotomy k (Finset.mem_range.mpr hkm)).resolve_right fun hbad ↦
      (Finset.mem_sdiff.mp hk_good).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hbad⟩)
  obtain ⟨n, hn1, hn2⟩ := exists_ratPos_mem_Ioo (hq_bounds k).1
    (by linarith [(hq_bounds (k + 1)).2, γ.pos (i + 1)] : q (k + 1) - γ.toFun (i + 1) ≤ 1)
    (by linarith)
  have hsub_cell : Set.Ioo (ratPos n) (ratPos n + γ.toFun (i + 1)) ⊆ Set.Ioo (q k) (q (k + 1)) :=
    Set.Ioo_subset_Ioo hn1.le (by linarith)
  exact ⟨n, hsub_cell.trans (Set.Ioo_subset_Ioo (hq_bounds k).1 (hq_bounds (k + 1)).2),
    fun j hj ↦ ((hk_disj j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).mono_left
      hsub_cell).mono_right Set.Ioo_subset_Icc_self⟩

private noncomputable def nextGapIdx (γ : DeltaSeq) (i : ℕ) (f : ℕ → ℕ) : ℕ := by
  classical exact Nat.find (exists_rat_gap_disjoint γ i f)

private lemma nextGapIdx_spec (γ : DeltaSeq) (i : ℕ) (f : ℕ → ℕ) :
    Set.Ioo (ratPos (nextGapIdx γ i f)) (ratPos (nextGapIdx γ i f) + γ.toFun (i + 1)) ⊆
      Set.Ioo 0 1 ∧
    ∀ j ≤ i, Disjoint
      (Set.Ioo (ratPos (nextGapIdx γ i f)) (ratPos (nextGapIdx γ i f) + γ.toFun (i + 1)))
      (Set.Ioo (ratPos (f j)) (ratPos (f j) + γ.toFun j)) := by
  classical exact Nat.find_spec (exists_rat_gap_disjoint γ i f)

private lemma nextGapIdx_min (γ : DeltaSeq) (i : ℕ) (f : ℕ → ℕ) {n : ℕ}
    (hsub : Set.Ioo (ratPos n) (ratPos n + γ.toFun (i + 1)) ⊆ Set.Ioo 0 1)
    (hdisj : ∀ j ≤ i, Disjoint (Set.Ioo (ratPos n) (ratPos n + γ.toFun (i + 1)))
      (Set.Ioo (ratPos (f j)) (ratPos (f j) + γ.toFun j))) :
    nextGapIdx γ i f ≤ n := by
  classical exact Nat.find_min' (exists_rat_gap_disjoint γ i f) ⟨hsub, hdisj⟩

/-- The sequence of rational starting indices `(n_i)` defining the gaps of `T_γ`. -/
@[no_expose]
noncomputable def gapIdx (γ : DeltaSeq) : ℕ → ℕ
  | 0 => 0
  | i + 1 => nextGapIdx γ i (fun j ↦ if _ : j ≤ i then gapIdx γ j else 0)

@[simp]
theorem gapIdx_zero (γ : DeltaSeq) : gapIdx γ 0 = 0 := by rw [gapIdx]

/-- The `i`-th open gap interval `G^γ_i = (q_{n_i}, q_{n_i} + γ_i)` of `T_γ`. -/
noncomputable def gapInterval (γ : DeltaSeq) (i : ℕ) : Set ℝ :=
  Set.Ioo (ratPos (gapIdx γ i)) (ratPos (gapIdx γ i) + γ.toFun i)

theorem gapInterval_def (γ : DeltaSeq) (i : ℕ) :
    gapInterval γ i = Set.Ioo (ratPos (gapIdx γ i)) (ratPos (gapIdx γ i) + γ.toFun i) := rfl

/-- Every gap interval `gapInterval γ i` is nonempty. -/
theorem gapInterval_nonempty (γ : DeltaSeq) (i : ℕ) : (gapInterval γ i).Nonempty :=
  ⟨ratPos (gapIdx γ i) + γ.toFun i / 2, by linarith [γ.pos i], by linarith [γ.pos i]⟩

/-- Every gap interval `gapInterval γ i` is contained in `(0, 1)`. -/
theorem gapInterval_subset_Ioo (γ : DeltaSeq) (i : ℕ) : gapInterval γ i ⊆ Set.Ioo 0 1 := by
  cases i with
  | zero =>
    rw [gapInterval_def, gapIdx_zero]
    exact Set.Ioo_subset_Ioo (ratPos_pos 0).le γ.first_lt.le
  | succ k => rw [gapInterval_def, gapIdx]; exact (nextGapIdx_spec γ k _).1

private theorem disjoint_gapInterval_of_lt (γ : DeltaSeq) {j i : ℕ} (hji : j < i) :
    Disjoint (gapInterval γ i) (gapInterval γ j) := by
  cases i with
  | zero => exact (Nat.not_lt_zero j hji).elim
  | succ k =>
    have hjk : j ≤ k := Nat.lt_succ_iff.mp hji
    have hspec := (nextGapIdx_spec γ k (fun m ↦ if _ : m ≤ k then gapIdx γ m else 0)).2 j hjk
    simpa only [gapInterval_def, gapIdx, dite_eq_left hjk] using hspec

/-- The gap intervals `{gapInterval γ i}` are pairwise disjoint. -/
theorem pairwise_disjoint_gapInterval (γ : DeltaSeq) : Pairwise (Disjoint on gapInterval γ) :=
  fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ (disjoint_gapInterval_of_lt γ h).symm)
    (disjoint_gapInterval_of_lt γ)

/-- The gap index sequence `gapIdx γ : ℕ → ℕ` is injective. -/
theorem gapIdx_injective (γ : DeltaSeq) : Function.Injective (gapIdx γ) := fun i j hij ↦ by
  by_contra hne
  let d : ℝ := min (γ.toFun i) (γ.toFun j)
  have hd : 0 < d := lt_min (γ.pos i) (γ.pos j)
  let t : ℝ := ratPos (gapIdx γ i) + d / 2
  have hti : t ∈ gapInterval γ i := ⟨by dsimp only [t]; linarith,
    by dsimp only [t, d]; linarith [min_le_left (γ.toFun i) (γ.toFun j)]⟩
  have htj : t ∈ gapInterval γ j := by
    rw [gapInterval_def, ← hij]
    exact ⟨by dsimp only [t]; linarith,
      by dsimp only [t, d]; linarith [min_le_right (γ.toFun i) (γ.toFun j)]⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_gapInterval γ hne) hti htj

private lemma gapIdx_succ_le_of_valid (γ : DeltaSeq) {k n : ℕ}
    (hsub : Set.Ioo (ratPos n) (ratPos n + γ.toFun (k + 1)) ⊆ Set.Ioo 0 1)
    (hdisj : ∀ j ≤ k,
      Disjoint (Set.Ioo (ratPos n) (ratPos n + γ.toFun (k + 1))) (gapInterval γ j)) :
    gapIdx γ (k + 1) ≤ n := by
  rw [gapIdx]
  refine nextGapIdx_min γ k _ hsub fun j hj ↦ ?_
  simpa only [dite_eq_left hj, ← gapInterval_def] using hdisj j hj

/-- The fat Cantor set `T_γ = [0, 1] \ ⋃ i, gapInterval γ i`. -/
noncomputable def fatThreadSet (γ : DeltaSeq) : Set ℝ := Set.Icc 0 1 \ ⋃ i : ℕ, gapInterval γ i

theorem fatThreadSet_def (γ : DeltaSeq) :
    fatThreadSet γ = Set.Icc 0 1 \ ⋃ i : ℕ, gapInterval γ i := rfl

/-- The fat Cantor set `fatThreadSet γ` is a subset of `[0, 1]`. -/
theorem fatThreadSet_subset_Icc (γ : DeltaSeq) : fatThreadSet γ ⊆ Set.Icc 0 1 := Set.sdiff_subset

/-- The left endpoint `ratPos (gapIdx γ i)` of each gap belongs to `fatThreadSet γ`. -/
theorem left_mem_fatThreadSet (γ : DeltaSeq) (i : ℕ) :
    ratPos (gapIdx γ i) ∈ fatThreadSet γ := by
  have hIoo := (Set.Ioo_subset_Ioo_iff (by linarith [γ.pos i])).mp (gapInterval_subset_Ioo γ i)
  refine ⟨⟨hIoo.1, by linarith [γ.pos i, hIoo.2]⟩, fun hu ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
  rcases eq_or_ne i j with rfl | hne
  · exact lt_irrefl _ hj.1
  · have hdisj := Set.Ioo_disjoint_Ioo.mp (pairwise_disjoint_gapInterval γ hne)
    rcases min_cases (ratPos (gapIdx γ i) + γ.toFun i) (ratPos (gapIdx γ j) + γ.toFun j) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
      rcases max_cases (ratPos (gapIdx γ i)) (ratPos (gapIdx γ j)) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
      rw [hmin, hmax] at hdisj <;> linarith [γ.pos i, hj.1, hj.2]

/-- The right endpoint `ratPos (gapIdx γ i) + γ.toFun i` of each gap belongs to
`fatThreadSet γ`. -/
theorem right_mem_fatThreadSet (γ : DeltaSeq) (i : ℕ) :
    ratPos (gapIdx γ i) + γ.toFun i ∈ fatThreadSet γ := by
  have hIoo := (Set.Ioo_subset_Ioo_iff (by linarith [γ.pos i])).mp (gapInterval_subset_Ioo γ i)
  refine ⟨⟨by linarith [γ.pos i, hIoo.1], hIoo.2⟩, fun hu ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
  rcases eq_or_ne i j with rfl | hne
  · exact lt_irrefl _ hj.2
  · have hdisj := Set.Ioo_disjoint_Ioo.mp (pairwise_disjoint_gapInterval γ hne)
    rcases min_cases (ratPos (gapIdx γ i) + γ.toFun i) (ratPos (gapIdx γ j) + γ.toFun j) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
      rcases max_cases (ratPos (gapIdx γ i)) (ratPos (gapIdx γ j)) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
      rw [hmin, hmax] at hdisj <;> linarith [γ.pos i, hj.1, hj.2]

/-! ### Properties of `fatThreadSet γ` and `fatThread` -/

/-- The fat Cantor set `fatThreadSet γ` is closed in `ℝ`. -/
theorem isClosed_fatThreadSet (γ : DeltaSeq) : IsClosed (fatThreadSet γ) :=
  isClosed_Icc.sdiff (isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-- The fat Cantor set `fatThreadSet γ` is compact in `ℝ`. -/
theorem isCompact_fatThreadSet (γ : DeltaSeq) : IsCompact (fatThreadSet γ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_fatThreadSet γ) (fatThreadSet_subset_Icc γ)

/-- The Lebesgue measure of `fatThreadSet γ` is strictly greater than `1 / 2`. -/
theorem one_half_lt_volume_fatThreadSet (γ : DeltaSeq) :
    ENNReal.ofReal (1 / 2) < MeasureTheory.volume (fatThreadSet γ) := by
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ fatThreadSet γ ∪ ⋃ i : ℕ, gapInterval γ i := by
    intro x hx; by_cases h : x ∈ ⋃ i : ℕ, gapInterval γ i
    exacts [Or.inr h, Or.inl ⟨hx, h⟩]
  have hIcc_vol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hgap_vol : MeasureTheory.volume (⋃ i : ℕ, gapInterval γ i) < ENNReal.ofReal (1 / 2) := by
    calc MeasureTheory.volume (⋃ i : ℕ, gapInterval γ i)
        ≤ ∑' i : ℕ, MeasureTheory.volume (gapInterval γ i) := MeasureTheory.measure_iUnion_le _
      _ = ∑' i : ℕ, ENNReal.ofReal (γ.toFun i) :=
          tsum_congr fun i ↦ by rw [gapInterval_def, Real.volume_Ioo]; congr 1; ring
      _ = ENNReal.ofReal (∑' i, γ.toFun i) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (γ.pos i).le) γ.summable).symm
      _ < ENNReal.ofReal (1 / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr γ.tsum_lt_one_half
  by_contra! hle
  have hsum_le : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≤
      MeasureTheory.volume (fatThreadSet γ) + MeasureTheory.volume (⋃ i : ℕ, gapInterval γ i) :=
    (MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_union_le _ _)
  have hstrict := ENNReal.add_lt_add_of_le_of_lt (hle.trans_lt ENNReal.ofReal_lt_top).ne hle
    hgap_vol
  have hone : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [hIcc_vol] at hsum_le; rw [hone] at hstrict
  exact (lt_of_le_of_lt hsum_le hstrict).false

/-- The Lebesgue measure of `fatThreadSet γ` is at least `1 / 2`. -/
theorem one_half_le_volume_fatThreadSet (γ : DeltaSeq) :
    ENNReal.ofReal (1 / 2) ≤ MeasureTheory.volume (fatThreadSet γ) :=
  (one_half_lt_volume_fatThreadSet γ).le

/-- The point `0` belongs to `fatThreadSet γ`. -/
theorem zero_mem_fatThreadSet (γ : DeltaSeq) : (0 : ℝ) ∈ fatThreadSet γ :=
  ⟨⟨le_rfl, zero_le_one⟩, fun h ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact lt_irrefl (0 : ℝ) (gapInterval_subset_Ioo γ i hi).1⟩

/-- The point `1` belongs to `fatThreadSet γ`. -/
theorem one_mem_fatThreadSet (γ : DeltaSeq) : (1 : ℝ) ∈ fatThreadSet γ :=
  ⟨⟨zero_le_one, le_rfl⟩, fun h ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact lt_irrefl (1 : ℝ) (gapInterval_subset_Ioo γ i hi).2⟩

/-- The fat Cantor thread `T_γ(1, a)` of length `1` and width `a` (`0 < a ≤ 1`). -/
noncomputable def fatThread (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : RThread where
  len := 1
  width := a
  width_pos := ha
  width_le_len := ha1
  carrier := fatThreadSet γ
  isClosed_carrier := isClosed_fatThreadSet γ
  subset_Icc := fatThreadSet_subset_Icc γ
  zero_mem := zero_mem_fatThreadSet γ
  len_mem := one_mem_fatThreadSet γ

@[simp, grind =] theorem fatThread_len (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (fatThread γ a ha ha1).len = 1 := rfl

@[simp, grind =] theorem fatThread_width (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (fatThread γ a ha ha1).width = a := rfl

@[simp, grind =] theorem fatThread_carrier (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (fatThread γ a ha ha1).carrier = fatThreadSet γ := rfl

/-- The gaps of `fatThread γ a ha ha1` are precisely the pairs `(q_{n_i}, q_{n_i} + γ_i)`. -/
theorem isGap_fatThread_iff {γ : DeltaSeq} {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}
    (p q : (fatThread γ a ha ha1).Point) :
    (fatThread γ a ha ha1).IsGap p q ↔
      ∃ i : ℕ, p.val = ratPos (gapIdx γ i) ∧ q.val = ratPos (gapIdx γ i) + γ.toFun i := by
  rw [RThread.isGap_iff_disjoint, fatThread_carrier]
  refine ⟨fun ⟨hpq, hdisj⟩ ↦ ?_, fun ⟨i, hp, hq⟩ ↦ ⟨by rw [hp, hq]; linarith [γ.pos i],
    by rw [hp, hq, Set.disjoint_left]; exact fun x hx hxf ↦ hxf.2 (Set.mem_iUnion.mpr ⟨i, hx⟩)⟩⟩
  let m : ℝ := (p.val + q.val) / 2
  have hm_Ioo : m ∈ Set.Ioo p.val q.val := ⟨by dsimp only [m]; linarith,
    by dsimp only [m]; linarith⟩
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := by
    have hp_Icc := fatThreadSet_subset_Icc γ p.mem
    have hq_Icc := fatThreadSet_subset_Icc γ q.mem
    exact ⟨by dsimp only [m]; linarith [hp_Icc.1, hq_Icc.1],
      by dsimp only [m]; linarith [hp_Icc.2, hq_Icc.2]⟩
  have hm_union : m ∈ ⋃ i : ℕ, gapInterval γ i := by
    by_contra h; exact Set.disjoint_left.mp hdisj hm_Ioo ⟨hm_Icc, h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm_union
  rw [gapInterval_def] at hi
  have hl_not := Set.disjoint_right.mp hdisj (left_mem_fatThreadSet γ i)
  have hr_not := Set.disjoint_right.mp hdisj (right_mem_fatThreadSet γ i)
  have hp_not : p.val ∉ gapInterval γ i := fun h ↦ p.mem.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
  have hq_not : q.val ∉ gapInterval γ i := fun h ↦ q.mem.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [gapInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp_not hq_not
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hl_not hr_not
  exact ⟨i,
    le_antisymm (hp_not.resolve_right (not_le_of_gt (hm_Ioo.1.trans hi.2)))
      (hl_not.resolve_right (not_le_of_gt (hi.1.trans hm_Ioo.2))),
    le_antisymm (hr_not.resolve_left (not_le_of_gt (hm_Ioo.1.trans hi.2)))
      (hq_not.resolve_left (not_le_of_gt (hi.1.trans hm_Ioo.2)))⟩

/-- The metric length `dist p q` of the `i`-th gap of `fatThread γ a ha ha1` equals `γ.toFun i`
for every width `0 < a ≤ 1`. -/
theorem gapLength_fatThread_eq {γ : DeltaSeq} {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}
    {p q : (fatThread γ a ha ha1).Point} {i : ℕ}
    (hp : p.val = ratPos (gapIdx γ i)) (hq : q.val = ratPos (gapIdx γ i) + γ.toFun i) :
    dist p q = γ.toFun i := by
  rw [RThread.Point.dist_eq, threadDist_def, fatThread_len, fatThread_width, hp, hq]
  have habs : |ratPos (gapIdx γ i) - (ratPos (gapIdx γ i) + γ.toFun i)| = γ.toFun i := by
    rw [show ratPos (gapIdx γ i) - (ratPos (gapIdx γ i) + γ.toFun i) = -γ.toFun i by ring,
      abs_neg, abs_of_pos (γ.pos i)]
  have hlt := γ.lt_one_quarter i
  rw [habs, min_eq_left (le_min (by linarith) (by linarith))]

/-- The fat Cantor set `fatThreadSet γ` has empty interior (contains no nontrivial open
interval). -/
theorem interior_fatThreadSet_eq_empty (γ : DeltaSeq) : interior (fatThreadSet γ) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hx_Icc := fatThreadSet_subset_Icc γ (interior_subset hx)
  let u : ℝ := max 0 (x - δ)
  let v : ℝ := min 1 (x + δ)
  have huv : u < v := max_lt (lt_min one_pos (by linarith [hx_Icc.1]))
    (lt_min (by linarith [hx_Icc.2]) (by linarith))
  have hsub : Set.Ioo u v ⊆ fatThreadSet γ := fun y hy ↦
    interior_subset <| hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2, min_le_right 1 (x + δ)],
        by linarith [hy.1, le_max_right 0 (x - δ)]⟩
  have hu_ge : 0 ≤ u := le_max_left _ _
  have hv_le : v ≤ 1 := min_le_left _ _
  obtain ⟨n₀, hn₀1, hn₀2⟩ := exists_ratPos_mem_Ioo hu_ge (by linarith : (u + v) / 2 ≤ 1)
    (by linarith)
  obtain ⟨N, hN⟩ := γ.exists_lt_at (r := (v - u) / 2) (by linarith)
  let M : ℕ := max N 1
  have hle_n₀ : ∀ i, M ≤ i → gapIdx γ i ≤ n₀ := fun i hi ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hIoo_uv : Set.Ioo (ratPos n₀) (ratPos n₀ + γ.toFun (k + 1)) ⊆ Set.Ioo u v :=
      Set.Ioo_subset_Ioo hn₀1.le (by linarith [hN (k + 1) ((le_max_left N 1).trans hi)])
    exact gapIdx_succ_le_of_valid γ (hIoo_uv.trans (Set.Ioo_subset_Ioo hu_ge hv_le)) fun j _ ↦
      Set.disjoint_left.mpr fun y hy hy_gap ↦
        (hsub (hIoo_uv hy)).2 (Set.mem_iUnion.mpr ⟨j, hy_gap⟩)
  have hmaps : Set.MapsTo (gapIdx γ) (Finset.Ico M (M + n₀ + 2)) (Finset.range (n₀ + 1)) :=
    fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <| Nat.lt_succ_iff.mpr <|
      hle_n₀ i (Finset.mem_Ico.mp (Finset.mem_coe.mp hi)).1
  have hcard := Finset.card_le_card_of_injOn (gapIdx γ) hmaps (gapIdx_injective γ).injOn
  simp only [Nat.card_Ico, Finset.card_range] at hcard; omega

/-- Repaired second clause of `\label{propertieslgamma}`: if `fatThreadSet γ ∩ Set.Ioo x y` has
strictly positive Lebesgue measure, then `Set.Ioo x y` contains infinitely many gap intervals of
`fatThreadSet γ`. -/
theorem infinite_gaps_in_Ioo_of_pos_volume (γ : DeltaSeq) {x y : ℝ}
    (hvol : 0 < MeasureTheory.volume (fatThreadSet γ ∩ Set.Ioo x y)) :
    {i : ℕ | gapInterval γ i ⊆ Set.Ioo x y}.Infinite := by
  by_contra hnot
  have hS_fin : {i : ℕ | gapInterval γ i ⊆ Set.Ioo x y}.Finite := Set.not_infinite.mp hnot
  let T : Set ℕ := {i : ℕ | (gapInterval γ i ∩ Set.Ioo x y).Nonempty}
  have hsub_pt : ∀ z : ℝ, {i : ℕ | z ∈ gapInterval γ i}.Subsingleton := fun z i hi j hj ↦ by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_gapInterval γ hne) hi hj
  have hT_sub : T ⊆ {i : ℕ | gapInterval γ i ⊆ Set.Ioo x y} ∪
      {i : ℕ | x ∈ gapInterval γ i} ∪ {i : ℕ | y ∈ gapInterval γ i} := fun i ⟨t, hti, htx⟩ ↦ by
    by_cases hsub : gapInterval γ i ⊆ Set.Ioo x y
    · exact Or.inl (Or.inl hsub)
    · by_cases hx : x ∈ gapInterval γ i
      · exact Or.inl (Or.inr hx)
      · right; by_contra hy; change ¬ (y ∈ gapInterval γ i) at hy
        rw [gapInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx hy
        exact hsub (Set.Ioo_subset_Ioo (hx.resolve_right (not_le_of_gt (htx.1.trans hti.2)))
          (hy.resolve_left (not_le_of_gt (hti.1.trans htx.2))))
  have hT_fin : T.Finite :=
    ((hS_fin.union (hsub_pt x).finite).union (hsub_pt y).finite).subset hT_sub
  let Tfin : Finset ℕ := hT_fin.toFinset
  let U : Set ℝ := (Set.Ioo x y ∩ Set.Ioo 0 1) \
    ⋃ i ∈ Tfin, Set.Icc (ratPos (gapIdx γ i)) (ratPos (gapIdx γ i) + γ.toFun i)
  have hU_open : IsOpen U :=
    (isOpen_Ioo.inter isOpen_Ioo).sdiff (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc)
  have hU_sub : U ⊆ fatThreadSet γ := fun z ⟨⟨hzxy, hz01⟩, hz_not⟩ ↦
    ⟨Set.Ioo_subset_Icc_self hz01, fun hz_u ↦ by
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz_u
      exact hz_not (Set.mem_biUnion (hT_fin.mem_toFinset.mpr ⟨z, hzi, hzxy⟩)
        (Set.Ioo_subset_Icc_self hzi))⟩
  have hU_empty : U = ∅ := Set.subset_empty_iff.mp <|
    interior_fatThreadSet_eq_empty γ ▸ interior_maximal hU_sub hU_open
  let E : Set ℝ := insert (1 : ℝ) {(0 : ℝ)} ∪
    ⋃ i ∈ Tfin, insert (ratPos (gapIdx γ i) + γ.toFun i) {ratPos (gapIdx γ i)}
  have hE_fin : E.Finite :=
    ((Set.finite_singleton (0 : ℝ)).insert 1).union
      (Tfin.finite_toSet.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _)
  have hcover : fatThreadSet γ ∩ Set.Ioo x y ⊆ E := fun z ⟨hz_fat, hzxy⟩ ↦ by
    by_cases hz0 : z = 0
    · exact Or.inl (hz0 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · by_cases hz1 : z = 1
      · exact Or.inl (hz1 ▸ Set.mem_insert _ _)
      · right
        have hz_Ioo01 : z ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne (fatThreadSet_subset_Icc γ hz_fat).1 (Ne.symm hz0),
            lt_of_le_of_ne (fatThreadSet_subset_Icc γ hz_fat).2 hz1⟩
        have hz_not_U : z ∉ U := by rw [hU_empty]; exact Set.notMem_empty z
        simp only [U, Set.mem_sdiff, Set.mem_inter_iff, not_and, not_not] at hz_not_U
        obtain ⟨i, hiT, hzi_Icc⟩ := Set.mem_iUnion₂.mp (hz_not_U ⟨hzxy, hz_Ioo01⟩)
        refine Set.mem_biUnion hiT ?_
        rcases eq_or_lt_of_le hzi_Icc.1 with hzl | hzl
        · exact hzl ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · have hzr : z = ratPos (gapIdx γ i) + γ.toFun i := by
            by_contra hne
            exact hz_fat.2 (Set.mem_iUnion.mpr ⟨i, hzl, lt_of_le_of_ne hzi_Icc.2 hne⟩)
          exact hzr ▸ Set.mem_insert _ _
  exact hvol.ne' ((hE_fin.subset hcover).measure_zero MeasureTheory.volume)

/-- Counterexample to the literal second clause of `\label{propertieslgamma}`: there exist
`γ : DeltaSeq`, `x ∈ [0, 1]`, and `δ > 0` such that `(x, x + δ) ∩ fatThreadSet γ` is nonempty
(at a shared endpoint of two adjacent gaps), yet `(x, x + δ)` contains no gap intervals of
`fatThreadSet γ`. -/
theorem exists_deltaSeq_Ioo_nonempty_no_gaps :
    ∃ (γ : DeltaSeq) (x δ : ℝ),
      x ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < δ ∧
      (Set.Ioo x (x + δ) ∩ fatThreadSet γ).Nonempty ∧
      ∀ i : ℕ, ¬ (gapInterval γ i ⊆ Set.Ioo x (x + δ)) := by
  classical
  obtain ⟨m, hm1, hm2⟩ := exists_ratPos_mem_Ioo (ratPos_pos 0).le (min_le_left _ _)
    (lt_min (ratPos_lt_one 0) (by linarith) : ratPos 0 < min 1 (ratPos 0 + 1 / 4))
  have hm_ne_0 : m ≠ 0 := fun h ↦ (hm1.ne' (congrArg ratPos h)).elim
  have hm_lt1 : ratPos m < 1 := lt_of_lt_of_le hm2 (min_le_left _ _)
  let c₀ : ℝ := ratPos m - ratPos 0
  have hc₀_pos : 0 < c₀ := sub_pos.mpr hm1
  have hc₀_lt : c₀ < 1 / 4 := by
    have h := lt_of_lt_of_le hm2 (min_le_right _ _); dsimp only [c₀]; linarith
  let D : Finset ℝ := insert (1 - ratPos m) ((Finset.range m).image fun n ↦ |ratPos n - ratPos m|)
  let d_m : ℝ := D.min' (Finset.insert_nonempty _ _)
  have hd_m_pos : 0 < d_m := by
    rw [Finset.lt_min'_iff]; intro y hy
    simp only [D, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with rfl | ⟨n, hn, rfl⟩
    exacts [by linarith, abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hn.ne (ratPos_injective h))]
  have hd_m_le_sub : d_m ≤ 1 - ratPos m := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hd_m_le_abs : ∀ n < m, d_m ≤ |ratPos n - ratPos m| := fun n hn ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
  let e : ℝ := min c₀ d_m / 2
  have he_pos : 0 < e := by positivity
  have he_lt_c₀ : e < c₀ := by dsimp only [e]; linarith [min_le_left c₀ d_m]
  have he_lt_dm : e < d_m := by dsimp only [e]; linarith [min_le_right c₀ d_m]
  let seq : ℕ → ℝ | 0 => c₀ | k + 1 => min e ((2 : ℝ) ^ (-(k + 4 : ℤ)))
  have hseq_anti : Antitone seq := fun i j hij ↦ by
    cases i with
    | zero => cases j with
      | zero => exact le_rfl | succ k => exact (min_le_left _ _).trans he_lt_c₀.le
    | succ a => cases j with
      | zero => exact (Nat.not_succ_le_zero a hij).elim
      | succ b =>
        refine min_le_min le_rfl (zpow_le_zpow_right₀ (by norm_num) ?_)
        have hab : a ≤ b := Nat.succ_le_succ_iff.mp hij; omega
  have hseq_pos : ∀ i, 0 < seq i := fun i ↦ by
    cases i with | zero => exact hc₀_pos | succ k => exact lt_min he_pos (zpow_pos (by norm_num) _)
  have hseq_pow : ∀ i, seq i < (2 : ℝ) ^ (-(i + 2 : ℤ)) := fun i ↦ by
    cases i with
    | zero => rw [show (2 : ℝ) ^ (-((0 : ℕ) + 2 : ℤ)) = 1 / 4 by norm_num]; exact hc₀_lt
    | succ k => exact (min_le_right _ _).trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by omega))
  let γ : DeltaSeq := ⟨seq, hseq_anti, hseq_pos, hseq_pow, by dsimp only [seq, c₀]; linarith⟩
  have hγ0_eq : γ.toFun 0 = ratPos m - ratPos 0 := rfl
  have hγ_succ_lt_dm : ∀ j, 1 ≤ j → γ.toFun j < d_m := fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact (min_le_left _ _).trans_lt he_lt_dm
  have hm_valid : ∀ i : ℕ, 1 ≤ i → (∀ j < i, gapIdx γ j < m) → gapIdx γ i ≤ m := fun i hi hlt_m ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hγi_dm : γ.toFun (k + 1) < d_m := hγ_succ_lt_dm (k + 1) (Nat.le_add_left 1 k)
    refine gapIdx_succ_le_of_valid γ (Set.Ioo_subset_Ioo (ratPos_pos m).le (by linarith))
      fun j hj ↦ ?_
    have hj_lt_m : gapIdx γ j < m := hlt_m j (Nat.lt_succ_of_le hj)
    rw [gapInterval_def, Set.Ioo_disjoint_Ioo]
    rcases eq_or_ne j 0 with rfl | hj_ne0
    · rw [gapIdx_zero, hγ0_eq]
      exact (min_le_right _ _).trans (by linarith [le_max_left (ratPos m) (ratPos 0)])
    · have hγj_dm : γ.toFun j < d_m := hγ_succ_lt_dm j (Nat.pos_of_ne_zero hj_ne0)
      have hdist : d_m ≤ |ratPos (gapIdx γ j) - ratPos m| := hd_m_le_abs (gapIdx γ j) hj_lt_m
      rcases lt_or_gt_of_ne (ratPos_injective.ne hj_lt_m.ne) with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hdist
        exact (min_le_right _ _).trans (by linarith [le_max_left (ratPos m) (ratPos (gapIdx γ j))])
      · rw [abs_of_pos (sub_pos.mpr hgt)] at hdist
        exact (min_le_left _ _).trans (by linarith [le_max_right (ratPos m) (ratPos (gapIdx γ j))])
  have hstep_le : ∀ i : ℕ, 1 ≤ i → (∀ j < i, gapIdx γ j ≠ m) → gapIdx γ i ≤ m := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hne; refine hm_valid i hi fun j hj ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [gapIdx_zero]; exact Nat.pos_of_ne_zero hm_ne_0
      · exact lt_of_le_of_ne
          (ih j hj (Nat.pos_of_ne_zero hj0) fun l hl ↦ hne l (hl.trans hj)) (hne j hj)
  have hex_i₀ : ∃ i₀ ≤ m, gapIdx γ i₀ = m := by
    by_contra hno; push Not at hno
    have hmaps : Set.MapsTo (gapIdx γ) (Finset.range (m + 1)) (Finset.range m) := fun i hi ↦ by
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Finset.mem_coe, Finset.mem_range]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [gapIdx_zero]; exact Nat.pos_of_ne_zero hm_ne_0
      · exact lt_of_le_of_ne (hstep_le i (Nat.pos_of_ne_zero hi0)
          fun j hj ↦ hno j (hj.le.trans him)) (hno i him)
    have hcard := Finset.card_le_card_of_injOn (gapIdx γ) hmaps (gapIdx_injective γ).injOn
    simp only [Finset.card_range] at hcard; omega
  obtain ⟨i₀, -, hi₀_eq⟩ := hex_i₀
  let δ : ℝ := min (γ.toFun 0) (γ.toFun i₀)
  have hδ_pos : 0 < δ := lt_min (γ.pos 0) (γ.pos i₀)
  have hδ_le0 : δ ≤ γ.toFun 0 := min_le_left _ _
  have hδ_lei₀ : δ ≤ γ.toFun i₀ := min_le_right _ _
  let x : ℝ := ratPos m - δ / 2
  refine ⟨γ, x, δ, ⟨by dsimp only [x]; linarith [ratPos_pos 0], by dsimp only [x]; linarith⟩,
    hδ_pos, ⟨ratPos m, ⟨⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩,
      hi₀_eq ▸ left_mem_fatThreadSet γ i₀⟩⟩, fun i hsub ↦ ?_⟩
  obtain ⟨t, ht⟩ := gapInterval_nonempty γ i
  have ht_Ioo : t ∈ Set.Ioo x (x + δ) := hsub ht
  have ht_ne_qm : t ≠ ratPos m := fun heq ↦
    (hi₀_eq ▸ left_mem_fatThreadSet γ i₀).2 (Set.mem_iUnion.mpr ⟨i, heq ▸ ht⟩)
  rcases lt_or_gt_of_ne ht_ne_qm with hlt | hgt
  · have ht0 : t ∈ gapInterval γ 0 := by
      rw [gapInterval_def, gapIdx_zero, hγ0_eq]
      exact ⟨by dsimp only [x] at ht_Ioo; linarith [ht_Ioo.1], by linarith⟩
    have hi_eq : i = 0 := by
      by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_gapInterval γ hne) ht ht0
    have hbounds := (Set.Ioo_subset_Ioo_iff (by linarith [γ.pos 0])).mp
      (show Set.Ioo (ratPos 0) (ratPos 0 + γ.toFun 0) ⊆ Set.Ioo x (x + δ) by
        simpa only [gapInterval_def, hi_eq, gapIdx_zero] using hsub)
    dsimp only [x] at hbounds; linarith
  · have hti₀ : t ∈ gapInterval γ i₀ := by
      rw [gapInterval_def, hi₀_eq]
      exact ⟨hgt, by dsimp only [x] at ht_Ioo; linarith [ht_Ioo.2]⟩
    have hi_eq : i = i₀ := by
      by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_gapInterval γ hne) ht hti₀
    have hbounds := (Set.Ioo_subset_Ioo_iff (by linarith [γ.pos i₀])).mp
      (show Set.Ioo (ratPos m) (ratPos m + γ.toFun i₀) ⊆ Set.Ioo x (x + δ) by
        simpa only [gapInterval_def, hi_eq, hi₀_eq] using hsub)
    dsimp only [x] at hbounds; linarith

/-! ### Total Separatedness of `fatThread` -/

private lemma compl_Iic_gapLeft_eq_Ici_gapRight (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (i : ℕ) : (Set.Iic (⟨ratPos (gapIdx γ i), left_mem_fatThreadSet γ i⟩ :
      (fatThread γ a ha ha1).Point))ᶜ =
    Set.Ici ⟨ratPos (gapIdx γ i) + γ.toFun i, right_mem_fatThreadSet γ i⟩ := by
  let x : (fatThread γ a ha ha1).Point := ⟨ratPos (gapIdx γ i), left_mem_fatThreadSet γ i⟩
  let y : (fatThread γ a ha ha1).Point :=
    ⟨ratPos (gapIdx γ i) + γ.toFun i, right_mem_fatThreadSet γ i⟩
  have hgap : (fatThread γ a ha ha1).IsGap x y := (isGap_fatThread_iff x y).mpr ⟨i, rfl, rfl⟩
  ext z; simp only [Set.mem_compl_iff, Set.mem_Iic, Set.mem_Ici, not_le]
  exact ⟨fun hxz ↦ ((RThread.isGap_iff _ x y).mp hgap).2 z |>.resolve_left (not_le_of_gt hxz),
    fun hyz ↦ hgap.1.trans_le hyz⟩

private lemma isClopen_Iic_gapLeft (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    IsClopen (Set.Iic (⟨ratPos (gapIdx γ i), left_mem_fatThreadSet γ i⟩ :
      (fatThread γ a ha ha1).Point)) :=
  ⟨isClosed_Iic, isClosed_compl_iff.mp (compl_Iic_gapLeft_eq_Ici_gapRight γ a ha ha1 i ▸
    isClosed_Ici)⟩

private lemma isClopen_Ici_gapRight (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    IsClopen (Set.Ici (⟨ratPos (gapIdx γ i) + γ.toFun i, right_mem_fatThreadSet γ i⟩ :
      (fatThread γ a ha ha1).Point)) :=
  compl_Iic_gapLeft_eq_Ici_gapRight γ a ha ha1 i ▸ (isClopen_Iic_gapLeft γ a ha ha1 i).compl

private lemma exists_gapIdx_between {γ : DeltaSeq} {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (huv : u < v) : ∃ (i : ℕ) (w : ℝ), w ∈ Set.Ioo u v ∧ w ∈ gapInterval γ i := by
  have hnot : ¬ Set.Ioo u v ⊆ fatThreadSet γ := fun hsub ↦ by
    have hmem : (u + v) / 2 ∈ interior (fatThreadSet γ) :=
      interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [interior_fatThreadSet_eq_empty] at hmem; exact hmem
  obtain ⟨w, hw_Ioo, hw_not⟩ := Set.not_subset.mp hnot
  have hw_union : w ∈ ⋃ i : ℕ, gapInterval γ i := by
    by_contra h; exact hw_not ⟨⟨hu.trans hw_Ioo.1.le, hw_Ioo.2.le.trans hv⟩, h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw_union; exact ⟨i, w, hw_Ioo, hi⟩

/-- Every fat Cantor thread `(fatThread γ a ha ha1).Point` is a totally separated space. -/
instance instTotallySeparatedSpace_fatThread (γ : DeltaSeq) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    TotallySeparatedSpace (fatThread γ a ha ha1).Point := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  have hsep : ∀ p q : (fatThread γ a ha ha1).Point, p < q →
      ∃ U : Set (fatThread γ a ha ha1).Point, IsClopen U ∧ p ∈ U ∧ q ∈ Uᶜ := fun p q hpq ↦ by
    obtain ⟨i, w, hw_Ioo, hw_gap⟩ := exists_gapIdx_between p.val_nonneg
      (by simpa using q.val_le_len) hpq
    have hp_not : p.val ∉ gapInterval γ i := fun h ↦ p.mem.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
    have hq_not : q.val ∉ gapInterval γ i := fun h ↦ q.mem.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
    rw [gapInterval_def] at hw_gap hp_not hq_not
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp_not hq_not
    have hp_le := hp_not.resolve_right (not_le_of_gt (hw_Ioo.1.trans hw_gap.2))
    have hq_ge := hq_not.resolve_left (not_le_of_gt (hw_gap.1.trans hw_Ioo.2))
    refine ⟨Set.Iic ⟨ratPos (gapIdx γ i), left_mem_fatThreadSet γ i⟩,
      isClopen_Iic_gapLeft γ a ha ha1 i, hp_le, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    exact RThread.Point.lt_iff.mpr (by linarith [γ.pos i])
  intro p q hpq; rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hsep p q hlt
  · obtain ⟨U, hU, hqU, hpU⟩ := hsep q p hgt; exact ⟨Uᶜ, hU.compl, hpU, by simpa using hqU⟩

/-- Around any point `p` of `fatThread γ a ha ha1` and for any `ε > 0`, there is a clopen
neighborhood `S` containing `p` of diameter strictly less than `ε`. -/
theorem exists_isClopen_mem_diam_lt {γ : DeltaSeq} {a : ℝ} {ha : 0 < a} {ha1 : a ≤ 1}
    (p : (fatThread γ a ha ha1).Point) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (fatThread γ a ha ha1).Point,
      IsClopen S ∧ p ∈ S ∧ Metric.diam S < ε ∧ ∀ x ∈ S, ∀ y ∈ S, dist x y < ε := by
  have hleft : ∃ S_L : Set (fatThread γ a ha ha1).Point,
      IsClopen S_L ∧ p ∈ S_L ∧ ∀ z ∈ S_L, p.val - ε / 3 ≤ z.val := by
    by_cases hp : p.val ≤ ε / 3
    · exact ⟨Set.univ, isClopen_univ, Set.mem_univ p, fun z _ ↦ by linarith [z.val_nonneg]⟩
    · obtain ⟨i, w, hw_Ioo, hw_gap⟩ := exists_gapIdx_between (u := p.val - ε / 3) (v := p.val)
        (by linarith) (by simpa using p.val_le_len) (by linarith)
      have hp_not : p.val ∉ gapInterval γ i := fun h ↦ p.mem.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
      rw [gapInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp_not
      rw [gapInterval_def] at hw_gap
      refine ⟨Set.Ici ⟨ratPos (gapIdx γ i) + γ.toFun i, right_mem_fatThreadSet γ i⟩,
        isClopen_Ici_gapRight γ a ha ha1 i,
        hp_not.resolve_left (not_le_of_gt (hw_gap.1.trans hw_Ioo.2)), fun z hz ↦ ?_⟩
      linarith [show ratPos (gapIdx γ i) + γ.toFun i ≤ z.val from hz, hw_Ioo.1, hw_gap.2]
  have hright : ∃ S_R : Set (fatThread γ a ha ha1).Point,
      IsClopen S_R ∧ p ∈ S_R ∧ ∀ z ∈ S_R, z.val ≤ p.val + ε / 3 := by
    by_cases hp : 1 ≤ p.val + ε / 3
    · exact ⟨Set.univ, isClopen_univ, Set.mem_univ p,
        fun z _ ↦ by linarith [show z.val ≤ 1 from z.val_le_len]⟩
    · obtain ⟨j, w, hw_Ioo, hw_gap⟩ := exists_gapIdx_between (u := p.val) (v := p.val + ε / 3)
        p.val_nonneg (lt_of_not_ge hp).le (by linarith)
      have hp_not : p.val ∉ gapInterval γ j := fun h ↦ p.mem.2 (Set.mem_iUnion.mpr ⟨j, h⟩)
      rw [gapInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at hp_not
      rw [gapInterval_def] at hw_gap
      refine ⟨Set.Iic ⟨ratPos (gapIdx γ j), left_mem_fatThreadSet γ j⟩,
        isClopen_Iic_gapLeft γ a ha ha1 j,
        hp_not.resolve_right (not_le_of_gt (hw_Ioo.1.trans hw_gap.2)), fun z hz ↦ ?_⟩
      linarith [show z.val ≤ ratPos (gapIdx γ j) from hz, hw_gap.1, hw_Ioo.2]
  obtain ⟨S_L, hL_clopen, hpL, hL_bound⟩ := hleft
  obtain ⟨S_R, hR_clopen, hpR, hR_bound⟩ := hright
  have hdist_le : ∀ x ∈ S_L ∩ S_R, ∀ y ∈ S_L ∩ S_R, dist x y ≤ 2 / 3 * ε := fun x hx y hy ↦
    (RThread.Point.dist_le_abs x y).trans <| abs_sub_le_iff.mpr
      ⟨by linarith [hR_bound x hx.2, hL_bound y hy.1],
        by linarith [hR_bound y hy.2, hL_bound x hx.1]⟩
  exact ⟨S_L ∩ S_R, hL_clopen.inter hR_clopen, ⟨hpL, hpR⟩,
    (Metric.diam_le_of_forall_dist_le (by positivity) hdist_le).trans_lt (by linarith),
    fun x hx y hy ↦ (hdist_le x hx y hy).trans_lt (by linarith)⟩

end Papers.arxiv_2206_10279
