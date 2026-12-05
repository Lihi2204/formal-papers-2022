module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Cristina Ballantine, "Refinements of Beck-type partition identities", arXiv:2204.00105,
   https://arxiv.org/abs/2204.00105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2204_00105.PerimeterPartition

/-!
# Fixed-Perimeter Modular and Multiplicity-Restricted Partitions

This module develops fixed-perimeter modular and multiplicity-restricted integer partition sets on
`Nat.Partition.withPerimeter M`:

- **Modular and multiplicity-restricted perimeter sets (`Nat.Partition`)**:
  Defines `Nat.Partition.regularWithPerimeter` ($\mathcal{G}_r(M)$),
  `Nat.Partition.countRestrictedWithPerimeter` ($\mathcal{H}_r(M)$), and
  `Nat.Partition.modEqWithPerimeter` ($\mathcal{G}_r^{(d)}(M)$) with `_def`, `_zero`, and
  membership APIs.
- **Failure of Glaisher's identity at fixed perimeter ($r \ge 3$)**:
  Proves `#(regularWithPerimeter r (r + 1)) = 2 ^ r - r` and
  `#(countRestrictedWithPerimeter r (r + 1)) = 2 ^ r - 2` for `2 ≤ r`, deducing strict separation
  `#(regularWithPerimeter r (r + 1)) < #(countRestrictedWithPerimeter r (r + 1))` for `3 ≤ r`.
- **Generating function for $h_r(M)$**:
  Decomposes border bit strings avoiding `r` consecutive `false` steps to establish both the
  cleared-denominator and `PowerSeries.invOfUnit` generating series identities for
  `#(countRestrictedWithPerimeter r M)` over any commutative ring `R`.
- **Finite-state border-walk generating functions for $g_r(M)$ and $g_r^{(d)}(M)$**:
  Models border bit strings constrained by a periodic part predicate via finite-state column
  automata, proving the rational generating functions for `#(regularWithPerimeter r M)` and
  `#(modEqWithPerimeter r d M)` (`1 ≤ d < r` and `d = 0`), refuting the claimed $d = 1$ shift
  identity, and proving the sharp shift relation for `2 ≤ d < r` and `d = 0`.
- **Euler specialization ($r = 2$) and concrete witnesses**:
  Deduces `#(modEqWithPerimeter 2 1 M) = #(countRestrictedWithPerimeter 2 M)` and verifies
  nontrivial evaluations at `r = 3, d = 2, M = 5` and `M = 4`.

## Main declarations

- `Nat.Partition.regularWithPerimeter`, `Nat.Partition.regularWithPerimeter_def`,
  `Nat.Partition.regularWithPerimeter_zero`, `Nat.Partition.mem_regularWithPerimeter`,
  `Nat.Partition.countRestrictedWithPerimeter`, `Nat.Partition.countRestrictedWithPerimeter_def`,
  `Nat.Partition.countRestrictedWithPerimeter_zero`,
  `Nat.Partition.mem_countRestrictedWithPerimeter`, `Nat.Partition.modEqWithPerimeter`,
  `Nat.Partition.modEqWithPerimeter_def`, `Nat.Partition.modEqWithPerimeter_zero`,
  `Nat.Partition.mem_modEqWithPerimeter`:
  fixed-perimeter modular and multiplicity-restricted partition sets.
- `Nat.Partition.card_regularWithPerimeter_succ`,
  `Nat.Partition.card_countRestrictedWithPerimeter_succ`,
  `Nat.Partition.card_regularWithPerimeter_succ_lt`,
  `Nat.Partition.card_regularWithPerimeter_succ_ne`,
  `Nat.Partition.card_regularWithPerimeter_three_four`:
  failure of the fixed-perimeter Glaisher identity for `3 ≤ r` and the `r = 3, M = 4` values.
- `Nat.Partition.powerSeries_countRestrictedWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_countRestrictedWithPerimeter_eq`:
  generating function for $h_r(M)$.
- `Nat.Partition.powerSeries_regularWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_regularWithPerimeter_eq`:
  generating function for $g_r(M)$.
- `Nat.Partition.powerSeries_modEqWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_eq`,
  `Nat.Partition.card_modEqWithPerimeter_one_one`,
  `Nat.Partition.card_modEqWithPerimeter_one_two`,
  `Nat.Partition.not_forall_card_modEqWithPerimeter_eq_pred`,
  `Nat.Partition.card_modEqWithPerimeter_eq_pred`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_zero_mul_eq`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_zero_eq`,
  `Nat.Partition.card_modEqWithPerimeter_zero_eq_pred`:
  generating function for $g_r^{(d)}(M)$, $d = 1$ disproofs, and sharp shift relations.
- `Nat.Partition.card_modEqWithPerimeter_two_one_eq_countRestrictedWithPerimeter`,
  `Nat.Partition.modular_perimeter_witnesses`:
  fixed-perimeter Euler specialization at `r = 2` and explicit non-vacuity witnesses.

## Source correspondence

Source file: `main.tex`, Section 7 (lines 446–509):
- Section 7 ($\mathcal{G}_r(M)$, $\mathcal{H}_r(M)$, failure of fixed-perimeter Glaisher
  identity for $r \ge 3$): `Nat.Partition.regularWithPerimeter`,
  `Nat.Partition.countRestrictedWithPerimeter`,
  `Nat.Partition.card_regularWithPerimeter_succ_lt`,
  `Nat.Partition.card_regularWithPerimeter_succ_ne`,
  `Nat.Partition.card_regularWithPerimeter_three_four`.
- Theorem `\label{T7a}`: `Nat.Partition.powerSeries_countRestrictedWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_countRestrictedWithPerimeter_eq`.
- Theorem `\label{T7b}`: `Nat.Partition.powerSeries_regularWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_regularWithPerimeter_eq`.
- Theorem `\label{T8}`: `Nat.Partition.modEqWithPerimeter`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_mul_eq`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_eq`,
  `Nat.Partition.card_modEqWithPerimeter_eq_pred`,
  `Nat.Partition.powerSeries_modEqWithPerimeter_zero_eq`,
  `Nat.Partition.card_modEqWithPerimeter_zero_eq_pred`, and `d = 1` disproofs
  `Nat.Partition.card_modEqWithPerimeter_one_one`, `Nat.Partition.card_modEqWithPerimeter_one_two`,
  `Nat.Partition.not_forall_card_modEqWithPerimeter_eq_pred`.
- Remark after `\label{T8}`:
  `Nat.Partition.card_modEqWithPerimeter_two_one_eq_countRestrictedWithPerimeter`,
  `Nat.Partition.modular_perimeter_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00105

namespace Nat.Partition

open _root_.Nat.Partition
open scoped Finset

/-! ### Section 7: Fixed-Perimeter Modular and Multiplicity-Restricted Sets -/

/-- The finset of positive partitions of perimeter `M` whose parts are all indivisible by `r`
($r$-regular partitions of perimeter `M`). -/
def regularWithPerimeter (r M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, ¬ r ∣ a

/-- Definitional unfolding of `Nat.Partition.regularWithPerimeter`. -/
theorem regularWithPerimeter_def (r M : ℕ) :
    regularWithPerimeter r M =
      (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, ¬ r ∣ a :=
  rfl

/-- No positive `r`-regular partition has perimeter `0`. -/
@[simp]
theorem regularWithPerimeter_zero (r : ℕ) : regularWithPerimeter r 0 = ∅ := by
  rw [regularWithPerimeter_def, withPerimeter_zero, Finset.filter_empty]

/-- Membership characterization for `Nat.Partition.regularWithPerimeter`. -/
@[simp, grind =]
theorem mem_regularWithPerimeter {r M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ regularWithPerimeter r M ↔
      0 < p.1 ∧ perimeter p.2 = M ∧ ∀ a ∈ p.2.parts, ¬ r ∣ a := by
  rw [regularWithPerimeter_def, Finset.mem_filter, mem_withPerimeter, and_assoc]

/-- The finset of positive partitions of perimeter `M` in which every part occurs strictly fewer
than `r` times. -/
def countRestrictedWithPerimeter (r M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, p.2.parts.count a < r

/-- Definitional unfolding of `Nat.Partition.countRestrictedWithPerimeter`. -/
theorem countRestrictedWithPerimeter_def (r M : ℕ) :
    countRestrictedWithPerimeter r M =
      (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, p.2.parts.count a < r :=
  rfl

/-- No positive multiplicity-restricted partition has perimeter `0`. -/
@[simp]
theorem countRestrictedWithPerimeter_zero (r : ℕ) :
    countRestrictedWithPerimeter r 0 = ∅ := by
  rw [countRestrictedWithPerimeter_def, withPerimeter_zero, Finset.filter_empty]

/-- Membership characterization for `Nat.Partition.countRestrictedWithPerimeter`. -/
@[simp, grind =]
theorem mem_countRestrictedWithPerimeter {r M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ countRestrictedWithPerimeter r M ↔
      0 < p.1 ∧ perimeter p.2 = M ∧ ∀ a ∈ p.2.parts, p.2.parts.count a < r := by
  rw [countRestrictedWithPerimeter_def, Finset.mem_filter, mem_withPerimeter, and_assoc]

/-- The finset of positive partitions of perimeter `M` whose parts are all congruent to `d` modulo
`r`. -/
def modEqWithPerimeter (r d M : ℕ) : Finset (Σ n : ℕ, n.Partition) :=
  (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, a ≡ d [MOD r]

/-- Definitional unfolding of `Nat.Partition.modEqWithPerimeter`. -/
theorem modEqWithPerimeter_def (r d M : ℕ) :
    modEqWithPerimeter r d M =
      (withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, a ≡ d [MOD r] :=
  rfl

/-- No positive modular-congruent partition has perimeter `0`. -/
@[simp]
theorem modEqWithPerimeter_zero (r d : ℕ) : modEqWithPerimeter r d 0 = ∅ := by
  rw [modEqWithPerimeter_def, withPerimeter_zero, Finset.filter_empty]

/-- Membership characterization for `Nat.Partition.modEqWithPerimeter`. -/
@[simp, grind =]
theorem mem_modEqWithPerimeter {r d M : ℕ} {p : Σ n : ℕ, n.Partition} :
    p ∈ modEqWithPerimeter r d M ↔
      0 < p.1 ∧ perimeter p.2 = M ∧ ∀ a ∈ p.2.parts, a ≡ d [MOD r] := by
  rw [modEqWithPerimeter_def, Finset.mem_filter, mem_withPerimeter, and_assoc]

/-! ### Failure of Glaisher's Identity for Fixed Perimeter ($r \ge 3$) -/

private def twoPartPartition {r b : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) : (r + b).Partition where
  parts := {r, b}
  parts_pos ha := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  parts_sum := by simp

private lemma twoPartPartition_perimeter {r b : ℕ} (hr : 2 ≤ r) (hb1 : 1 ≤ b) (hbr : b ≤ r) :
    perimeter (twoPartPartition hr hb1) = r + 1 := by
  have hmax : (twoPartPartition hr hb1).largestPart = r := by
    rw [largestPart_eq_iff (by omega)]
    refine ⟨by simp [twoPartPartition], fun a ha ↦ ?_⟩
    simp only [twoPartPartition, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> omega
  rw [perimeter_def, hmax, show (twoPartPartition hr hb1).parts.card = 2 by
    simp [twoPartPartition]]
  omega

private def replicatePartition {k a : ℕ} (ha : 0 < a) : (k * a).Partition where
  parts := Multiset.replicate k a
  parts_pos hx := by rw [(Multiset.mem_replicate.mp hx).2]; exact ha
  parts_sum := by simp

private lemma replicatePartition_perimeter {k a : ℕ} (hk : 0 < k) (ha : 0 < a) :
    perimeter (replicatePartition (k := k) ha) = a + k - 1 := by
  have hmax : (replicatePartition (k := k) ha).largestPart = a := by
    rw [largestPart_eq_iff ha]
    refine ⟨Multiset.mem_replicate.mpr ⟨hk.ne', rfl⟩, fun x hx ↦ ?_⟩
    rw [(Multiset.mem_replicate.mp hx).2]
  rw [perimeter_def, hmax]
  simp [replicatePartition]

private lemma mem_compl_regularWithPerimeter_succ {r : ℕ} (hr : 2 ≤ r)
    {p : Σ n : ℕ, n.Partition}
    (hp : p ∈ (withPerimeter (r + 1)).filter fun p ↦ ¬ ∀ a ∈ p.2.parts, ¬ r ∣ a) :
    r ∈ p.2.parts ∧ p.2.parts.card = 2 ∧ p.2.largestPart = r := by
  rw [Finset.mem_filter, mem_withPerimeter] at hp
  push Not at hp
  obtain ⟨⟨hppos, hperim⟩, a, hamem, k, rfl⟩ := hp
  have hapos : 0 < r * k := p.2.parts_pos hamem
  have hale : r * k ≤ r + 1 :=
    (le_largestPart_of_mem hamem).trans ((largestPart_le_perimeter p.2).trans_eq hperim)
  have hk1 : k = 1 := by
    rcases lt_trichotomy k 1 with hk | rfl | hk
    · have hk0 : k = 0 := by omega
      subst hk0; simp at hapos
    · rfl
    · have h2r : 2 * r ≤ r * k := by nlinarith
      omega
  rw [hk1, mul_one] at hamem
  have hadd : p.2.largestPart + p.2.parts.card = r + 2 := by
    have := perimeter_add_one hppos p.2; rw [hperim] at this; exact this.symm
  have hr_le : r ≤ p.2.largestPart := le_largestPart_of_mem hamem
  have hcard_pos : 1 ≤ p.2.parts.card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨_, largestPart_mem_parts hppos p.2⟩
  have hmax_eq : p.2.largestPart = r := by
    by_contra hne
    have hmax1 : p.2.largestPart = r + 1 := by omega
    have hcard1 : p.2.parts.card = 1 := by omega
    have hmem_max : r + 1 ∈ p.2.parts := hmax1 ▸ largestPart_mem_parts hppos p.2
    have hzero : p.2.parts.erase (r + 1) = 0 := by
      rw [← Multiset.card_eq_zero, Multiset.card_erase_of_mem hmem_max, hcard1]; rfl
    have hparts_sing : p.2.parts = {r + 1} := by
      simpa [hzero] using (Multiset.cons_erase hmem_max).symm
    rw [hparts_sing, Multiset.mem_singleton] at hamem
    omega
  exact ⟨hamem, by omega, hmax_eq⟩

/-- Exact count of `r`-regular partitions of perimeter `r + 1` for `2 ≤ r`: `2 ^ r - r`. -/
theorem card_regularWithPerimeter_succ {r : ℕ} (hr : 2 ≤ r) :
    #(regularWithPerimeter r (r + 1)) = 2 ^ r - r := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := withPerimeter (r + 1))
    (fun p : Σ n : ℕ, n.Partition ↦ ∀ a ∈ p.2.parts, ¬ r ∣ a)
  rw [← regularWithPerimeter_def, card_withPerimeter (by omega),
    show r + 1 - 1 = r by omega] at hsplit
  have hcompl :
      #((withPerimeter (r + 1)).filter fun p ↦ ¬ ∀ a ∈ p.2.parts, ¬ r ∣ a) = r := by
    have hbij :
        #((withPerimeter (r + 1)).filter fun p ↦ ¬ ∀ a ∈ p.2.parts, ¬ r ∣ a) =
          #(Finset.Icc 1 r) := by
      refine Finset.card_bij (fun p _ ↦ (p.2.parts.erase r).sum) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hm, hc, hmax⟩ := mem_compl_regularWithPerimeter_succ hr hp
        obtain ⟨b, hb⟩ :=
          Multiset.card_eq_one.mp (by rw [Multiset.card_erase_of_mem hm, hc]; rfl)
        have hbmem : b ∈ p.2.parts := by
          have hce := (Multiset.cons_erase hm).symm
          rw [hb] at hce
          simp [hce]
        rw [hb, Multiset.sum_singleton]
        exact Finset.mem_Icc.mpr ⟨p.2.parts_pos hbmem, hmax ▸ le_largestPart_of_mem hbmem⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨hm₁, hc₁, _⟩ := mem_compl_regularWithPerimeter_succ hr hp₁
        obtain ⟨hm₂, hc₂, _⟩ := mem_compl_regularWithPerimeter_succ hr hp₂
        obtain ⟨b₁, hb₁⟩ :=
          Multiset.card_eq_one.mp (by rw [Multiset.card_erase_of_mem hm₁, hc₁]; rfl)
        obtain ⟨b₂, hb₂⟩ :=
          Multiset.card_eq_one.mp (by rw [Multiset.card_erase_of_mem hm₂, hc₂]; rfl)
        have hb_eq : b₁ = b₂ := by
          have h1 : (p₁.2.parts.erase r).sum = b₁ := by rw [hb₁, Multiset.sum_singleton]
          have h2 : (p₂.2.parts.erase r).sum = b₂ := by rw [hb₂, Multiset.sum_singleton]
          omega
        have hparts_eq : p₁.2.parts = p₂.2.parts := by
          rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hb₁, hb₂, hb_eq]
        have hfst_eq : p₁.1 = p₂.1 := by
          rw [← p₁.2.parts_sum, ← p₂.2.parts_sum, hparts_eq]
        rcases p₁ with ⟨n₁, q₁⟩; rcases p₂ with ⟨n₂, q₂⟩
        dsimp only at hfst_eq hparts_eq; subst hfst_eq
        congr 1; exact _root_.Nat.Partition.ext hparts_eq
      · intro b hb
        obtain ⟨hb1, hbr⟩ := Finset.mem_Icc.mp hb
        let q := twoPartPartition hr hb1
        refine ⟨⟨r + b, q⟩, Finset.mem_filter.mpr ⟨mem_withPerimeter.mpr
          ⟨Nat.add_pos_left (by omega) b, twoPartPartition_perimeter hr hb1 hbr⟩,
          by push Not; exact ⟨r, by simp [q, twoPartPartition], dvd_refl r⟩⟩, ?_⟩
        change (({r, b} : Multiset ℕ).erase r).sum = b
        rw [Multiset.insert_eq_cons, Multiset.erase_cons_head, Multiset.sum_singleton]
    rw [hbij, Nat.card_Icc]; omega
  omega

/-- Exact count of `r`-multiplicity-restricted partitions of perimeter `r + 1` for `2 ≤ r`:
`2 ^ r - 2`. -/
theorem card_countRestrictedWithPerimeter_succ {r : ℕ} (hr : 2 ≤ r) :
    #(countRestrictedWithPerimeter r (r + 1)) = 2 ^ r - 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := withPerimeter (r + 1))
    (fun p : Σ n : ℕ, n.Partition ↦ ∀ a ∈ p.2.parts, p.2.parts.count a < r)
  rw [← countRestrictedWithPerimeter_def, card_withPerimeter (by omega),
    show r + 1 - 1 = r by omega] at hsplit
  let p₁ : Σ n : ℕ, n.Partition := ⟨(r + 1) * 1, replicatePartition (k := r + 1) Nat.one_pos⟩
  let p₂ : Σ n : ℕ, n.Partition := ⟨r * 2, replicatePartition (k := r) (by omega)⟩
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    have h1 := congrArg Sigma.fst heq; dsimp only [p₁, p₂] at h1; omega
  have hcompl_eq :
      (withPerimeter (r + 1)).filter (fun p ↦ ¬ ∀ a ∈ p.2.parts, p.2.parts.count a < r) =
        {p₁, p₂} := by
    ext p
    simp only [Finset.mem_filter, mem_withPerimeter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hppos, hperim⟩, hnot⟩
      push Not at hnot
      obtain ⟨a, _, hcnt⟩ := hnot
      have hrep_le : Multiset.replicate r a ≤ p.2.parts := by
        rw [Multiset.le_iff_count]
        intro x
        rw [Multiset.count_replicate]
        split_ifs with hxa
        · subst hxa; exact hcnt
        · exact Nat.zero_le _
      have hcard_ge : r ≤ p.2.parts.card := by simpa using Multiset.card_le_card hrep_le
      have hadd : p.2.largestPart + p.2.parts.card = r + 2 := by
        have := perimeter_add_one hppos p.2; rw [hperim] at this; exact this.symm
      have hmax_pos : 1 ≤ p.2.largestPart := largestPart_pos hppos p.2
      rcases (by omega : p.2.parts.card = r + 1 ∨ p.2.parts.card = r) with hcard1 | hcardr
      · left
        have hmax1 : p.2.largestPart = 1 := by omega
        have hparts1 : p.2.parts = Multiset.replicate (r + 1) 1 :=
          Multiset.eq_replicate.mpr ⟨hcard1, fun x hx ↦ by
            have := p.2.parts_pos hx; have := hmax1 ▸ le_largestPart_of_mem hx; omega⟩
        have hfst : p.1 = (r + 1) * 1 := by
          rw [← p.2.parts_sum, hparts1, Multiset.sum_replicate, smul_eq_mul]
        rcases p with ⟨n, q⟩; dsimp only at hfst hparts1; dsimp only [p₁]; subst hfst
        congr 1; exact _root_.Nat.Partition.ext hparts1
      · right
        have hmax2 : p.2.largestPart = 2 := by omega
        have hparts_eq : Multiset.replicate r a = p.2.parts := by
          have hzero : p.2.parts - Multiset.replicate r a = 0 := by
            rw [← Multiset.card_eq_zero, Multiset.card_sub hrep_le, hcardr,
              Multiset.card_replicate, Nat.sub_self]
          have := tsub_add_cancel_of_le hrep_le
          rwa [hzero, zero_add] at this
        have ha2 : a = 2 := by
          have hmem2 : 2 ∈ Multiset.replicate r a := by
            rw [hparts_eq, ← hmax2]; exact largestPart_mem_parts hppos p.2
          exact (Multiset.mem_replicate.mp hmem2).2.symm
        subst ha2
        have hfst : p.1 = r * 2 := by
          rw [← p.2.parts_sum, ← hparts_eq, Multiset.sum_replicate, smul_eq_mul]
        rcases p with ⟨n, q⟩; dsimp only at hfst hparts_eq; dsimp only [p₂]; subst hfst
        congr 1; exact _root_.Nat.Partition.ext hparts_eq.symm
    · rintro (rfl | rfl)
      · refine ⟨⟨by dsimp only [p₁]; omega, ?_⟩, ?_⟩
        · dsimp only [p₁]; rw [replicatePartition_perimeter (by omega) Nat.one_pos]; omega
        · push Not; exact ⟨1, by simp [p₁, replicatePartition], by simp [p₁, replicatePartition]⟩
      · refine ⟨⟨by dsimp only [p₂]; nlinarith, ?_⟩, ?_⟩
        · dsimp only [p₂]
          rw [replicatePartition_perimeter (k := r) (a := 2) (by omega) (by omega)]; omega
        · push Not
          exact ⟨2, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩, by simp [p₂, replicatePartition]⟩
  have hcompl :
      #((withPerimeter (r + 1)).filter fun p ↦ ¬ ∀ a ∈ p.2.parts, p.2.parts.count a < r) = 2 := by
    rw [hcompl_eq, Finset.card_pair hp_ne]
  omega

private lemma add_one_le_two_pow {r : ℕ} (hr : 2 ≤ r) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hr with h2 | hk
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · have := ih (by omega); rw [pow_succ]; omega

/-- Failure of the fixed-perimeter analogue of Glaisher's identity for all `3 ≤ r`:
`#(regularWithPerimeter r (r + 1)) < #(countRestrictedWithPerimeter r (r + 1))`. -/
theorem card_regularWithPerimeter_succ_lt {r : ℕ} (hr : 3 ≤ r) :
    #(regularWithPerimeter r (r + 1)) < #(countRestrictedWithPerimeter r (r + 1)) := by
  rw [card_regularWithPerimeter_succ (by omega),
    card_countRestrictedWithPerimeter_succ (by omega)]
  have hpow := add_one_le_two_pow (by omega : 2 ≤ r)
  omega

/-- Strict inequality of fixed-perimeter `r`-regular and `r`-multiplicity-restricted counts at
perimeter `r + 1` for all `3 ≤ r`. -/
theorem card_regularWithPerimeter_succ_ne {r : ℕ} (hr : 3 ≤ r) :
    #(regularWithPerimeter r (r + 1)) ≠ #(countRestrictedWithPerimeter r (r + 1)) :=
  (card_regularWithPerimeter_succ_lt hr).ne

/-- Concrete separation of `regularWithPerimeter` and `countRestrictedWithPerimeter` at `r = 3`
and perimeter `M = 4`. -/
theorem card_regularWithPerimeter_three_four :
    #(regularWithPerimeter 3 4) = 5 ∧ #(countRestrictedWithPerimeter 3 4) = 6 := by
  have h1 := card_regularWithPerimeter_succ (r := 3) (by decide)
  have h2 := card_countRestrictedWithPerimeter_succ (r := 3) (by decide)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! ### Border-Bit Encoding Bridge -/

private lemma partsOfBitsFrom_add (x y : ℕ) (bs : List Bool) :
    partsOfBitsFrom (x + y) bs = (partsOfBitsFrom x bs).map (· + y) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [show x + y + 1 = (x + 1) + y by omega, ih (x + 1)]
    | false => simp [ih x]

private lemma partsOfBitsFrom_replicate_false_append (k x : ℕ) (bs : List Bool) :
    partsOfBitsFrom x (List.replicate k false ++ bs) =
      List.replicate k x ++ partsOfBitsFrom x bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, partsOfBitsFrom_cons_false, ih,
      List.replicate_succ, List.cons_append]

private lemma card_filter_withPerimeter_eq_borderBitStrings (P : Multiset ℕ → Prop)
    [DecidablePred P] (M : ℕ) :
    #((withPerimeter M).filter fun p ↦ P p.2.parts) =
      #((borderBitStrings M).filter fun bs ↦ P ↑(partsOfBitsFrom 0 bs)) := by
  refine Finset.card_bij
    (fun p hp ↦ (withPerimeterEquivBorderBits M ⟨p, (Finset.mem_filter.mp hp).1⟩).1) ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    let ep : withPerimeter M := ⟨p, hp'.1⟩
    let b := withPerimeterEquivBorderBits M ep
    have hparts : p.2.parts = ↑(partsOfBitsFrom 0 b.1) := by
      have hinv := congrArg (fun x : withPerimeter M ↦ x.1.2.parts)
        ((withPerimeterEquivBorderBits M).left_inv ep)
      simpa [b, withPerimeterEquivBorderBits_symm_apply_parts] using hinv.symm
    exact Finset.mem_filter.mpr ⟨b.2, hparts ▸ hp'.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsub : (withPerimeterEquivBorderBits M ⟨p₁, (Finset.mem_filter.mp hp₁).1⟩ :
          borderBitStrings M) =
        withPerimeterEquivBorderBits M ⟨p₂, (Finset.mem_filter.mp hp₂).1⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((withPerimeterEquivBorderBits M).injective hsub)
  · intro bs hbs
    have hbs' := Finset.mem_filter.mp hbs
    let ep := (withPerimeterEquivBorderBits M).symm ⟨bs, hbs'.1⟩
    have hparts : ep.1.2.parts = ↑(partsOfBitsFrom 0 bs) :=
      withPerimeterEquivBorderBits_symm_apply_parts M ⟨bs, hbs'.1⟩
    have hmem : ep.1 ∈ (withPerimeter M).filter (fun p ↦ P p.2.parts) :=
      Finset.mem_filter.mpr ⟨ep.2, hparts.symm ▸ hbs'.2⟩
    have hval : (withPerimeterEquivBorderBits M ep).1 = bs :=
      congrArg Subtype.val ((withPerimeterEquivBorderBits M).right_inv ⟨bs, hbs'.1⟩)
    exact ⟨ep.1, hmem, hval⟩

private lemma eq_mul_invOfUnit_one {R : Type*} [Ring R] {F P Q : PowerSeries R}
    (hmul : F * Q = P) (hQ0 : PowerSeries.constantCoeff Q = (1 : Rˣ)) :
    F = P * PowerSeries.invOfUnit Q 1 := by
  calc F = F * (Q * PowerSeries.invOfUnit Q 1) := by
        rw [PowerSeries.mul_invOfUnit Q 1 hQ0, mul_one]
    _ = (F * Q) * PowerSeries.invOfUnit Q 1 := by rw [mul_assoc]
    _ = P * PowerSeries.invOfUnit Q 1 := by rw [hmul]

private lemma X_mul_X_pow {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.X : PowerSeries R) * PowerSeries.X ^ (k - 1) = PowerSeries.X ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change (PowerSeries.X : PowerSeries R) * PowerSeries.X ^ m = PowerSeries.X ^ (m + 1)
  ring

/-! ### Generating Function for $h_r(M)$ -/

private def noRuns (r : ℕ) (bs : List Bool) : Prop :=
  ∀ a ∈ partsOfBitsFrom 0 bs, (partsOfBitsFrom 0 bs).count a < r

private instance decidableNoRuns (r : ℕ) (bs : List Bool) : Decidable (noRuns r bs) :=
  inferInstanceAs <| Decidable (∀ a ∈ partsOfBitsFrom 0 bs, (partsOfBitsFrom 0 bs).count a < r)

private lemma count_map_add_eq (l : List ℕ) (c x : ℕ) :
    (l.map (· + c)).count (x + c) = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    simp [Nat.add_right_cancel_iff]

private lemma noRuns_replicate_false_cons_true_iff {r k : ℕ} (hr : 1 ≤ r) (rest : List Bool) :
    noRuns r (true :: List.replicate k false ++ true :: rest) ↔
      k < r ∧ noRuns r (true :: rest) := by
  have hparts : partsOfBitsFrom 0 (true :: List.replicate k false ++ true :: rest) =
      List.replicate k 1 ++ (partsOfBitsFrom 0 (true :: rest)).map (· + 1) := by
    rw [List.cons_append, partsOfBitsFrom_cons_true, partsOfBitsFrom_replicate_false_append,
      partsOfBitsFrom_cons_true, partsOfBitsFrom_cons_true]
    congr 1; simpa using partsOfBitsFrom_add 1 1 rest
  have hge2 : ∀ x ∈ (partsOfBitsFrom 0 (true :: rest)).map (· + 1), 2 ≤ x := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    rw [partsOfBitsFrom_cons_true] at hy; have := mem_partsOfBitsFrom_ge hy; omega
  have hnot1 : 1 ∉ (partsOfBitsFrom 0 (true :: rest)).map (· + 1) := fun h ↦ by
    have := hge2 1 h; omega
  have hcnt1 :
      (partsOfBitsFrom 0 (true :: List.replicate k false ++ true :: rest)).count 1 = k := by
    rw [hparts, List.count_append, List.count_eq_zero.mpr hnot1, add_zero]; simp
  have hcnt_succ : ∀ {a : ℕ}, 1 ≤ a →
      (partsOfBitsFrom 0 (true :: List.replicate k false ++ true :: rest)).count (a + 1) =
        (partsOfBitsFrom 0 (true :: rest)).count a := fun {a} ha ↦ by
    rw [hparts, List.count_append, List.count_replicate]
    simp [count_map_add_eq]; omega
  rw [noRuns]
  constructor
  · intro h
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · omega
      · have h1 : 1 ∈ partsOfBitsFrom 0 (true :: List.replicate k false ++ true :: rest) := by
          rw [hparts, List.mem_append, List.mem_replicate]; exact Or.inl ⟨hk.ne', rfl⟩
        have hlt := h 1 h1; rwa [hcnt1] at hlt
    · have ha1 : 1 ≤ a := by
        rw [partsOfBitsFrom_cons_true] at ha; exact mem_partsOfBitsFrom_ge ha
      rw [← hcnt_succ ha1]
      exact h (a + 1) (by rw [hparts, List.mem_append, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
  · rintro ⟨hk, hrest⟩ a ha
    rw [hparts, List.mem_append] at ha
    rcases ha with ha_rep | ha_tail
    · rw [(List.mem_replicate.mp ha_rep).2, hcnt1]; exact hk
    · rw [List.mem_map] at ha_tail; obtain ⟨y, hy, rfl⟩ := ha_tail
      have hy1 : 1 ≤ y := by
        rw [partsOfBitsFrom_cons_true] at hy; exact mem_partsOfBitsFrom_ge hy
      rw [hcnt_succ hy1]; exact hrest y hy

private lemma noRuns_true_replicate_false_iff {r M : ℕ} (hM : 1 ≤ M) :
    noRuns r (true :: List.replicate M false) ↔ M < r := by
  have hparts : partsOfBitsFrom 0 (true :: List.replicate M false) = List.replicate M 1 := by
    rw [partsOfBitsFrom_cons_true]; simpa using partsOfBitsFrom_replicate_false_append M 1 []
  rw [noRuns, hparts]
  constructor
  · intro h; simpa [List.count_replicate] using h 1 (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · intro h a ha; rw [(List.mem_replicate.mp ha).2]; simpa [List.count_replicate] using h

private lemma eq_replicate_or_exists_replicate_append_true (l : List Bool) :
    l = List.replicate l.length false ∨
      ∃ k rest, l = List.replicate k false ++ true :: rest := by
  induction l with
  | nil => exact Or.inl rfl
  | cons b l ih =>
    cases b with
    | true => exact Or.inr ⟨0, l, rfl⟩
    | false =>
      rcases ih with h | ⟨k, rest, h⟩
      · left; simp only [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) h
      · right; exact ⟨k + 1, rest, by rw [h, List.replicate_succ, List.cons_append]⟩

private def firstFalseRun : List Bool → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: l => firstFalseRun l + 1

private lemma firstFalseRun_replicate_append_true (k : ℕ) (rest : List Bool) :
    firstFalseRun (List.replicate k false ++ true :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, firstFalseRun, ih]

private lemma getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons b t => exact List.getLast?_cons_cons

private lemma getLast?_replicate_false {m : ℕ} (hm : 0 < m) :
    (List.replicate m false).getLast? = some false := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, getLast?_cons_of_ne_nil _ (by simp)]
      exact ih (Nat.succ_pos k)

private lemma tail_borderBitStrings {M : ℕ} {bs : List Bool} (hbs : bs ∈ borderBitStrings M) :
    1 ≤ M ∧ bs.head? = some true ∧ bs.tail.length = M ∧ bs.tail.getLast? = some false := by
  rw [mem_borderBitStrings] at hbs
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · cases bs with
    | nil => simp at hbs
    | cons b t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hbs
        exact absurd (hbs.2.2.symm.trans hbs.2.1) Bool.false_ne_true
      | cons _ _ => simp at hbs
  · cases bs with
    | nil => simp at hbs
    | cons b t =>
      simp only [List.head?_cons, Option.some.injEq, List.length_cons] at hbs
      have htlen : t.length = M := by omega
      have ht_ne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
      exact ⟨hM, by simp [hbs.2.1], by simp [htlen],
        by simpa [getLast?_cons_of_ne_nil b ht_ne] using hbs.2.2⟩

private lemma card_countRestrictedWithPerimeter_rec {r : ℕ} (hr : 2 ≤ r) (M : ℕ) :
    #(countRestrictedWithPerimeter r M) =
      (if M ∈ Finset.Ico 1 r then 1 else 0) +
        ∑ j ∈ Finset.Icc 1 r,
          if j ≤ M then #(countRestrictedWithPerimeter r (M - j)) else 0 := by
  have hbridge : ∀ m, #(countRestrictedWithPerimeter r m) =
      #((borderBitStrings m).filter (noRuns r)) := fun m ↦ by
    rw [countRestrictedWithPerimeter_def,
      card_filter_withPerimeter_eq_borderBitStrings
        (fun s : Multiset ℕ ↦ ∀ a ∈ s, s.count a < r) m]
    congr 1; ext bs; simp [noRuns]
  rw [hbridge M]
  simp_rw [hbridge]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [borderBitStrings_zero]
  · set S := (borderBitStrings M).filter (noRuns r)
    set allF := true :: List.replicate M false
    have hallF_mem : allF ∈ borderBitStrings M := by
      rw [mem_borderBitStrings]
      refine ⟨by simp [allF], rfl, ?_⟩
      rw [show allF = true :: List.replicate M false from rfl,
        getLast?_cons_of_ne_nil _ (by simp [hM.ne']), getLast?_replicate_false hM]
    rw [← Finset.card_filter_add_card_filter_not (s := S) (· = allF)]
    congr 1
    · by_cases hMr : M < r
      · have heq : S.filter (· = allF) = {allF} := by
          ext bs; simp only [Finset.mem_filter, Finset.mem_singleton, S]
          exact ⟨fun h ↦ h.2, fun h ↦ by
            subst h; exact ⟨⟨hallF_mem, (noRuns_true_replicate_false_iff hM).mpr hMr⟩, rfl⟩⟩
        rw [heq, Finset.card_singleton, ite_eq_left (Finset.mem_Ico.mpr ⟨hM, hMr⟩)]
      · have hemp : S.filter (· = allF) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro bs hbs; rw [Finset.mem_filter, Finset.mem_filter] at hbs; rw [hbs.2] at hbs
          exact hMr ((noRuns_true_replicate_false_iff hM).mp hbs.1.2)
        rw [hemp, Finset.card_empty, ite_eq_right (fun h ↦ hMr (Finset.mem_Ico.mp h).2)]
    · set S₂ := S.filter (· ≠ allF)
      have hdecomp : ∀ bs ∈ S₂, ∃ k rest,
          bs = true :: List.replicate k false ++ true :: rest ∧
            k < r ∧ rest ≠ [] ∧ rest.getLast? = some false ∧
            bs.tail = List.replicate k false ++ true :: rest ∧
            k + 1 + rest.length = M ∧ noRuns r (true :: rest) := by
        intro bs hbs
        rw [Finset.mem_filter, Finset.mem_filter] at hbs
        obtain ⟨⟨hbs_mem, hbs_run⟩, hbs_ne⟩ := hbs
        obtain ⟨_, hhead, htlen, htlast⟩ := tail_borderBitStrings hbs_mem
        have hbs_cons : bs = true :: bs.tail := by
          cases bs with
          | nil => simp at hhead
          | cons b t => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
        rcases eq_replicate_or_exists_replicate_append_true bs.tail with hrep | ⟨k, rest, htail⟩
        · exfalso; apply hbs_ne; rw [hbs_cons, hrep, htlen]
        · have hbs_eq : bs = true :: List.replicate k false ++ true :: rest := by
            rw [hbs_cons, htail]; rfl
          have hk_run := (noRuns_replicate_false_cons_true_iff (by omega : 1 ≤ r) rest).mp
            (hbs_eq ▸ hbs_run)
          have hrest_ne : rest ≠ [] := by
            intro hnil; rw [htail, hnil,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at htlast
            simp at htlast
          have hrest_last : rest.getLast? = some false := by
            rw [htail, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              getLast?_cons_of_ne_nil _ hrest_ne] at htlast
            exact htlast
          have hlen_sum : k + 1 + rest.length = M := by
            have := congrArg List.length htail
            simp only [List.length_append, List.length_replicate, List.length_cons] at this; omega
          exact ⟨k, rest, hbs_eq, hk_run.1, hrest_ne, hrest_last, htail, hlen_sum, hk_run.2⟩
      rw [Finset.card_eq_sum_card_fiberwise (s := S₂) (t := Finset.Icc 1 r)
        (f := fun bs ↦ firstFalseRun bs.tail + 1) (fun bs hbs ↦ by
          obtain ⟨k, _, _, hk_lt, _, _, htail, _, _⟩ := hdecomp bs (Finset.mem_coe.mp hbs)
          dsimp only; rw [htail, firstFalseRun_replicate_append_true]
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
      by_cases hjM : j < M
      · rw [ite_eq_left hjM.le]
        let g : List Bool → List Bool := fun w ↦ true :: List.replicate (j - 1) false ++ w
        have hfib_eq : S₂.filter (fun bs ↦ firstFalseRun bs.tail + 1 = j) =
            ((borderBitStrings (M - j)).filter (noRuns r)).image g := by
          ext bs
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hbs, hf⟩
            obtain ⟨k, rest, hbs_eq, _, _, hrest_last, htail, hlen_sum, hrest_run⟩ :=
              hdecomp bs hbs
            have hkj : k + 1 = j := by
              rw [htail, firstFalseRun_replicate_append_true] at hf; exact hf
            refine ⟨true :: rest, ⟨mem_borderBitStrings.mpr ⟨by simp; omega, rfl, ?_⟩,
              hrest_run⟩, ?_⟩
            · rw [getLast?_cons_of_ne_nil _ (by intro h; rw [h] at hrest_last; simp at hrest_last)]
              exact hrest_last
            · simp [g, hbs_eq, show j - 1 = k by omega]
          · rintro ⟨w, ⟨hw_mem, hw_run⟩, rfl⟩
            rw [mem_borderBitStrings] at hw_mem
            obtain ⟨hwlen, hwhead, hwlast⟩ := hw_mem
            obtain ⟨rest, hw_eq⟩ : ∃ rest, w = true :: rest := by
              cases w with
              | nil => simp at hwhead
              | cons b t =>
                simp only [List.head?_cons, Option.some.injEq] at hwhead
                exact ⟨t, by rw [hwhead]⟩
            have hmem_b : g w ∈ borderBitStrings M := by
              rw [mem_borderBitStrings]
              refine ⟨by simp [g, hwlen]; omega, rfl, ?_⟩
              dsimp only [g]
              rw [List.getLast?_append_of_ne_nil _ (by rw [hw_eq]; simp)]
              exact hwlast
            have hrun_b : noRuns r (g w) := by
              dsimp only [g]
              rw [hw_eq, noRuns_replicate_false_cons_true_iff (by omega : 1 ≤ r)]
              exact ⟨by omega, hw_eq ▸ hw_run⟩
            have hne_b : g w ≠ allF := by
              intro h
              have hmem_true : true ∈ (g w).tail := by simp [g, hw_eq]
              rw [h] at hmem_true
              simp [allF] at hmem_true
            have hf_b : firstFalseRun (g w).tail + 1 = j := by
              dsimp only [g]
              rw [List.cons_append, List.tail_cons, hw_eq, firstFalseRun_replicate_append_true]
              omega
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem_b, hrun_b⟩, hne_b⟩, hf_b⟩
        rw [hfib_eq, Finset.card_image_of_injective _ (fun _ _ heq ↦ by simpa [g] using heq)]
      · have hemp : S₂.filter (fun bs ↦ firstFalseRun bs.tail + 1 = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro bs hbs; rw [Finset.mem_filter] at hbs
          obtain ⟨k, rest, _, _, hrest_ne, _, htail, hlen_sum, _⟩ := hdecomp bs hbs.1
          have hrest_pos : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
          have hf := hbs.2
          rw [htail, firstFalseRun_replicate_append_true] at hf; omega
        rw [hemp, Finset.card_empty]
        split_ifs with hle
        · simp [show M - j = 0 by omega, borderBitStrings_zero]
        · rfl

/-- **Generating function for $h_r(M)$ (cleared-denominator form)**: for `2 ≤ r` and any
commutative ring `R`, the generating series for `#(countRestrictedWithPerimeter r M)` satisfies
`F * (1 - ∑ k ∈ Icc 1 r, X ^ k) = ∑ k ∈ Ico 1 r, X ^ k`. -/
theorem powerSeries_countRestrictedWithPerimeter_mul_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(countRestrictedWithPerimeter r M) : R)) *
        (1 - ∑ k ∈ Finset.Icc 1 r, (PowerSeries.X : PowerSeries R) ^ k) =
      ∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : PowerSeries R) ^ k := by
  ext M
  set H : PowerSeries R := PowerSeries.mk fun m ↦ (#(countRestrictedWithPerimeter r m) : R)
  rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 r,
      PowerSeries.coeff M (H * (PowerSeries.X : PowerSeries R) ^ k) =
        if k ≤ M then (#(countRestrictedWithPerimeter r (M - k)) : R) else 0 := fun k _ ↦ by
    rw [PowerSeries.coeff_mul_X_pow']; split_ifs <;> simp [H]
  rw [Finset.sum_congr rfl hterm]
  have hrec := congrArg (Nat.cast (R := R)) (card_countRestrictedWithPerimeter_rec hr M)
  push_cast at hrec
  have hcoeffH : PowerSeries.coeff M H = (#(countRestrictedWithPerimeter r M) : R) := by simp [H]
  rw [hcoeffH, hrec]
  have hrhs : PowerSeries.coeff M (∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : PowerSeries R) ^ k) =
      if M ∈ Finset.Ico 1 r then (1 : R) else 0 := by
    rw [map_sum]; simp only [PowerSeries.coeff_X_pow, eq_comm (a := M), Finset.sum_ite_eq']
  rw [hrhs]
  have hsum_eq :
      (∑ k ∈ Finset.Icc 1 r, if k ≤ M then (#(countRestrictedWithPerimeter r (M - k)) : R) else 0) =
        ∑ x ∈ Finset.Icc 1 r,
          ((if x ≤ M then #(countRestrictedWithPerimeter r (M - x)) else 0 : ℕ) : R) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  rw [hsum_eq]; ring

/-- **Generating function for $h_r(M)$ (`PowerSeries.invOfUnit` form)**: for `2 ≤ r` and any
commutative ring `R`, the generating series for `#(countRestrictedWithPerimeter r M)` equals
`(∑ k ∈ Ico 1 r, X ^ k) * invOfUnit (1 - ∑ k ∈ Icc 1 r, X ^ k) 1`. -/
theorem powerSeries_countRestrictedWithPerimeter_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(countRestrictedWithPerimeter r M) : R)) =
      (∑ k ∈ Finset.Ico 1 r, (PowerSeries.X : PowerSeries R) ^ k) *
        PowerSeries.invOfUnit
          (1 - ∑ k ∈ Finset.Icc 1 r, (PowerSeries.X : PowerSeries R) ^ k) 1 := by
  refine eq_mul_invOfUnit_one (powerSeries_countRestrictedWithPerimeter_mul_eq hr R) ?_
  have h0 : PowerSeries.constantCoeff
      (∑ k ∈ Finset.Icc 1 r, (PowerSeries.X : PowerSeries R) ^ k) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hk0]
  simp [h0]

/-! ### Finite-State Border-Walk Generating Functions for $g_r(M)$ and $g_r^{(d)}(M)$ -/

private def bitStringsOfLen (L : ℕ) : Finset (List Bool) :=
  (Fintype.piFinset fun _ : Fin L ↦ (Finset.univ : Finset Bool)).image List.ofFn

private lemma mem_bitStringsOfLen {L : ℕ} {bs : List Bool} :
    bs ∈ bitStringsOfLen L ↔ bs.length = L := by
  rw [bitStringsOfLen, Finset.mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩; simp
  · intro hlen
    exact ⟨fun i : Fin L ↦ bs[i.1]'(by omega),
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _,
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp⟩

private def validWalks (Q : ℕ → Prop) [DecidablePred Q] (c L : ℕ) : Finset (List Bool) :=
  (bitStringsOfLen L).filter fun bs ↦ bs.getLast? = some false ∧ ∀ a ∈ partsOfBitsFrom c bs, Q a

private lemma validWalks_zero (Q : ℕ → Prop) [DecidablePred Q] (c : ℕ) :
    validWalks Q c 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro bs hbs
  rw [validWalks, Finset.mem_filter, mem_bitStringsOfLen, List.length_eq_zero_iff] at hbs
  rw [hbs.1] at hbs; simp at hbs

private lemma cons_mem_validWalks_iff (Q : ℕ → Prop) [DecidablePred Q] {c m : ℕ} (hm : 0 < m)
    (b : Bool) (t : List Bool) :
    (b :: t) ∈ validWalks Q c (m + 1) ↔
      (if b then t ∈ validWalks Q (c + 1) m else Q c ∧ t ∈ validWalks Q c m) := by
  simp only [validWalks, Finset.mem_filter, mem_bitStringsOfLen, List.length_cons,
    Nat.add_right_cancel_iff]
  cases b with
  | true =>
    simp only [↓reduceIte]
    constructor
    · rintro ⟨htlen, hlast, hQ⟩
      have htne : t ≠ [] := List.ne_nil_of_length_pos (htlen ▸ hm)
      exact ⟨htlen, by rwa [getLast?_cons_of_ne_nil true htne] at hlast,
        by simpa [partsOfBitsFrom_cons_true] using hQ⟩
    · rintro ⟨htlen, htlast, htQ⟩
      have htne : t ≠ [] := List.ne_nil_of_length_pos (htlen ▸ hm)
      exact ⟨htlen, by rwa [getLast?_cons_of_ne_nil true htne],
        by simpa [partsOfBitsFrom_cons_true] using htQ⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨htlen, hlast, hQ⟩
      have htne : t ≠ [] := List.ne_nil_of_length_pos (htlen ▸ hm)
      refine ⟨hQ c (by simp), htlen, by rwa [getLast?_cons_of_ne_nil false htne] at hlast,
        fun a ha ↦ hQ a (by rw [partsOfBitsFrom_cons_false]; exact List.mem_cons_of_mem c ha)⟩
    · rintro ⟨hQc, htlen, htlast, htQ⟩
      have htne : t ≠ [] := List.ne_nil_of_length_pos (htlen ▸ hm)
      refine ⟨htlen, by rwa [getLast?_cons_of_ne_nil false htne], fun a ha ↦ ?_⟩
      rw [partsOfBitsFrom_cons_false, List.mem_cons] at ha
      exact ha.elim (fun h ↦ h ▸ hQc) (htQ a)

private lemma validWalks_succ_card (Q : ℕ → Prop) [DecidablePred Q] (c m : ℕ) :
    #(validWalks Q c (m + 1)) =
      #(validWalks Q (c + 1) m) +
        if Q c then (if m = 0 then 1 else #(validWalks Q c m)) else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := validWalks Q c (m + 1))
    (fun bs ↦ bs.head? = some true)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : (validWalks Q c 1).filter (fun bs ↦ bs.head? = some true) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro bs hbs
      rw [Finset.mem_filter, validWalks, Finset.mem_filter, mem_bitStringsOfLen] at hbs
      cases bs with
      | nil => simp at hbs
      | cons b t =>
        cases t with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hbs
          exact Bool.false_ne_true (hbs.1.2.1.symm.trans hbs.2)
        | cons _ _ => simp at hbs
    have h2 : (validWalks Q c 1).filter (fun bs ↦ ¬ bs.head? = some true) =
        if Q c then {[false]} else ∅ := by
      ext bs
      simp only [Finset.mem_filter, validWalks, mem_bitStringsOfLen]
      split_ifs with hQc
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hlen, hlast, _⟩, _⟩
          cases bs with
          | nil => simp at hlen
          | cons b t =>
            cases t with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast; rw [hlast]
            | cons _ _ => simp at hlen
        · rintro rfl
          refine ⟨⟨rfl, rfl, fun a ha ↦ ?_⟩, by decide⟩
          simp only [partsOfBitsFrom_cons_false, partsOfBitsFrom_nil, List.mem_cons,
            List.not_mem_nil, or_false] at ha
          exact ha ▸ hQc
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro ⟨hlen, _, hQ⟩ _
        cases bs with
        | nil => simp at hlen
        | cons b t =>
          have hb : b = false := by cases b <;> simp_all
          subst hb; exact hQc (hQ c (by simp))
    rw [h1, h2, validWalks_zero, Finset.card_empty, zero_add]
    simp only [↓reduceIte]; split_ifs <;> simp
  · have htrue : (validWalks Q c (m + 1)).filter (fun bs ↦ bs.head? = some true) =
        (validWalks Q (c + 1) m).image (true :: ·) := by
      ext bs
      cases bs with
      | nil => simp [validWalks, mem_bitStringsOfLen]
      | cons b t =>
        simp only [Finset.mem_filter, Finset.mem_image, List.head?_cons, Option.some.injEq]
        cases b <;> simp [cons_mem_validWalks_iff Q hm]
    have hfalse : (validWalks Q c (m + 1)).filter (fun bs ↦ ¬ bs.head? = some true) =
        if Q c then (validWalks Q c m).image (false :: ·) else ∅ := by
      ext bs
      cases bs with
      | nil => split_ifs <;> simp [validWalks, mem_bitStringsOfLen]
      | cons b t =>
        split_ifs with hQc
        · simp only [Finset.mem_filter, Finset.mem_image, List.head?_cons, Option.some.injEq]
          cases b <;> simp [cons_mem_validWalks_iff Q hm, hQc]
        · simp only [Finset.mem_filter, Finset.notMem_empty, List.head?_cons, Option.some.injEq,
            iff_false, not_and]
          intro h hb
          have hbf : b = false := by cases b <;> simp_all
          subst hbf
          exact hQc ((cons_mem_validWalks_iff Q hm false t).mp h).1
    rw [htrue, hfalse, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
    by_cases hQc : Q c
    · simp [hQc, hm.ne', Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
    · simp [hQc]

private noncomputable def walkSeries (R : Type*) [CommRing R] (Q : ℕ → Prop)
    [DecidablePred Q] (c : ℕ) : PowerSeries R :=
  PowerSeries.mk fun L ↦ (#(validWalks Q c L) : R)

private lemma walkSeries_eq (R : Type*) [CommRing R] (Q : ℕ → Prop) [DecidablePred Q] (c : ℕ) :
    walkSeries R Q c =
      PowerSeries.X * walkSeries R Q (c + 1) +
        if Q c then PowerSeries.X * (1 + walkSeries R Q c) else 0 := by
  ext L
  cases L with
  | zero =>
    simp only [walkSeries, PowerSeries.coeff_mk, validWalks_zero, Finset.card_empty, Nat.cast_zero,
      map_add, PowerSeries.coeff_zero_X_mul]
    split_ifs <;> simp
  | succ m =>
    simp only [walkSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul]
    rw [validWalks_succ_card]
    by_cases hQc : Q c
    · simp only [hQc, ↓reduceIte, Nat.cast_add]
      congr 1
      cases m with
      | zero => simp [validWalks_zero]
      | succ k => simp
    · simp [hQc]

private lemma walkSeries_eq_of_not (R : Type*) [CommRing R] (Q : ℕ → Prop)
    [DecidablePred Q] {c : ℕ} (hQc : ¬ Q c) :
    walkSeries R Q c = PowerSeries.X * walkSeries R Q (c + 1) := by
  have h := walkSeries_eq R Q c
  simpa [hQc] using h

private lemma one_sub_X_mul_walkSeries_of (R : Type*) [CommRing R] (Q : ℕ → Prop)
    [DecidablePred Q] {c : ℕ} (hQc : Q c) :
    (1 - PowerSeries.X) * walkSeries R Q c =
      PowerSeries.X + PowerSeries.X * walkSeries R Q (c + 1) := by
  have h := walkSeries_eq R Q c
  simp only [hQc, ↓reduceIte, mul_add, mul_one] at h
  calc (1 - PowerSeries.X) * walkSeries R Q c
      = walkSeries R Q c - PowerSeries.X * walkSeries R Q c := by ring
    _ = (PowerSeries.X * walkSeries R Q (c + 1) +
          (PowerSeries.X + PowerSeries.X * walkSeries R Q c)) -
          PowerSeries.X * walkSeries R Q c := by conv_lhs => lhs; rw [h]
    _ = PowerSeries.X + PowerSeries.X * walkSeries R Q (c + 1) := by ring

private lemma walkSeries_add (R : Type*) [CommRing R] (Q : ℕ → Prop) [DecidablePred Q]
    {r : ℕ} (hQ : ∀ a, Q (a + r) ↔ Q a) (c : ℕ) :
    walkSeries R Q (c + r) = walkSeries R Q c := by
  have hwalk : ∀ L, validWalks Q (c + r) L = validWalks Q c L := fun L ↦ by
    ext bs
    simp only [validWalks, Finset.mem_filter, partsOfBitsFrom_add]
    constructor
    · rintro ⟨hlen, hlast, h⟩
      exact ⟨hlen, hlast, fun a ha ↦ (hQ a).mp (h (a + r) (List.mem_map.mpr ⟨a, ha, rfl⟩))⟩
    · rintro ⟨hlen, hlast, h⟩
      refine ⟨hlen, hlast, fun a ha ↦ ?_⟩
      rw [List.mem_map] at ha; obtain ⟨x, hx, rfl⟩ := ha
      exact (hQ x).mpr (h x hx)
  ext L; simp [walkSeries, hwalk L]

private lemma powerSeries_filter_withPerimeter_eq_walkSeries (R : Type*) [CommRing R]
    (Q : ℕ → Prop) [DecidablePred Q] :
    PowerSeries.mk (fun M ↦ (#((withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, Q a) : R)) =
      walkSeries R Q 1 := by
  ext M
  simp only [PowerSeries.coeff_mk, walkSeries]
  congr 1
  have h1 : #((withPerimeter M).filter fun p ↦ ∀ a ∈ p.2.parts, Q a) =
      #((borderBitStrings M).filter fun bs ↦ ∀ a ∈ partsOfBitsFrom 0 bs, Q a) := by
    rw [card_filter_withPerimeter_eq_borderBitStrings (fun s : Multiset ℕ ↦ ∀ a ∈ s, Q a) M]
    congr 1; ext bs; simp
  rw [h1]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [borderBitStrings_zero, validWalks_zero]
  · have himg : (borderBitStrings M).filter (fun bs ↦ ∀ a ∈ partsOfBitsFrom 0 bs, Q a) =
        (validWalks Q 1 M).image (true :: ·) := by
      ext bs
      simp only [Finset.mem_filter, validWalks, mem_bitStringsOfLen, Finset.mem_image]
      constructor
      · rintro ⟨hbs_mem, hQ⟩
        obtain ⟨_, hhead, htlen, htlast⟩ := tail_borderBitStrings hbs_mem
        cases bs with
        | nil => simp at hhead
        | cons b t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          exact ⟨t, ⟨by simpa using htlen, by simpa using htlast,
            by simpa [partsOfBitsFrom_cons_true] using hQ⟩, rfl⟩
      · rintro ⟨t, ⟨htlen, htlast, htQ⟩, rfl⟩
        have htne : t ≠ [] := List.ne_nil_of_length_pos (htlen ▸ hM)
        exact ⟨mem_borderBitStrings.mpr ⟨by simp [htlen], rfl,
          by rwa [getLast?_cons_of_ne_nil true htne]⟩,
          by simpa [partsOfBitsFrom_cons_true] using htQ⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]

/-! ### Generating Function for $g_r(M)$ -/

private lemma geom_sum_sub_mul {R : Type*} [CommRing R] (A X : R) (m : ℕ) :
    (∑ j ∈ Finset.range m, X ^ j * A ^ (m - 1 - j)) * (A - X) = A ^ m - X ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hpull :
        ∑ j ∈ Finset.range m, X ^ j * A ^ (m - j) =
          A * ∑ j ∈ Finset.range m, X ^ j * A ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
    rw [hpull, add_mul, mul_assoc, ih]; ring

private lemma regular_walkSeries_step {r : ℕ} (hr : 2 ≤ r) (R : Type*) [CommRing R]
    (k : ℕ) (hk : k ≤ r - 1) :
    let Q : ℕ → Prop := fun a ↦ ¬ r ∣ a
    let A : PowerSeries R := 1 - PowerSeries.X
    A ^ k * walkSeries R Q (r - k) =
      (∑ j ∈ Finset.range k, PowerSeries.X ^ (j + 1) * A ^ (k - 1 - j)) +
        PowerSeries.X ^ k * walkSeries R Q r := by
  intro Q A
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    set c := r - (k + 1)
    have hQc : Q c := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hstep := one_sub_X_mul_walkSeries_of R Q hQc
    rw [show c + 1 = r - k by omega] at hstep
    calc A ^ (k + 1) * walkSeries R Q c
        = A ^ k * (A * walkSeries R Q c) := by ring
      _ = A ^ k * (PowerSeries.X + PowerSeries.X * walkSeries R Q (r - k)) := by rw [hstep]
      _ = PowerSeries.X * A ^ k + PowerSeries.X * (A ^ k * walkSeries R Q (r - k)) := by ring
      _ = PowerSeries.X * A ^ k +
            PowerSeries.X *
              ((∑ j ∈ Finset.range k, PowerSeries.X ^ (j + 1) * A ^ (k - 1 - j)) +
                PowerSeries.X ^ k * walkSeries R Q r) := by rw [ih']
      _ = (∑ j ∈ Finset.range (k + 1), PowerSeries.X ^ (j + 1) * A ^ (k - j)) +
            PowerSeries.X ^ (k + 1) * walkSeries R Q r := by
          rw [mul_add, Finset.mul_sum, Finset.sum_range_succ']
          simp only [zero_add, pow_one, Nat.sub_zero]
          have hshift :
              ∑ j ∈ Finset.range k, PowerSeries.X ^ (j + 1 + 1) * A ^ (k - (j + 1)) =
                ∑ j ∈ Finset.range k,
                  PowerSeries.X * (PowerSeries.X ^ (j + 1) * A ^ (k - 1 - j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show k - (j + 1) = k - 1 - j by omega]; ring
          rw [hshift, show PowerSeries.X * (PowerSeries.X ^ k * walkSeries R Q r) =
              PowerSeries.X ^ (k + 1) * walkSeries R Q r by ring]; ring

/-- **Generating function for $g_r(M)$ (cleared-denominator form)**: for `2 ≤ r` and any
commutative ring `R`, the generating series for `#(regularWithPerimeter r M)` satisfies
`F * (1 - 2 * X) * ((1 - X) ^ (r - 1) - X ^ r) = X * ((1 - X) ^ (r - 1) - X ^ (r - 1))`. -/
theorem powerSeries_regularWithPerimeter_mul_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(regularWithPerimeter r M) : R)) * (1 - 2 * PowerSeries.X) *
        ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) =
      PowerSeries.X * ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ (r - 1)) := by
  let Q : ℕ → Prop := fun a ↦ ¬ r ∣ a
  have hper : ∀ a, Q (a + r) ↔ Q a := fun a ↦ by simp [Q, Nat.dvd_add_self_right]
  have hgf : PowerSeries.mk (fun M ↦ (#(regularWithPerimeter r M) : R)) = walkSeries R Q 1 := by
    simpa [regularWithPerimeter_def, Q] using
      powerSeries_filter_withPerimeter_eq_walkSeries R Q
  have h0 : walkSeries R Q 0 = PowerSeries.X * walkSeries R Q 1 :=
    walkSeries_eq_of_not R Q (by simp [Q])
  have hr_eq : walkSeries R Q r = PowerSeries.X * walkSeries R Q 1 := by
    simpa using (walkSeries_add R Q hper 0).trans h0
  have hstep := regular_walkSeries_step hr R (r - 1) le_rfl
  dsimp only at hstep
  rw [show r - (r - 1) = 1 by omega, hr_eq] at hstep
  have hXr :
      PowerSeries.X ^ (r - 1) * (PowerSeries.X * walkSeries R Q 1) =
        PowerSeries.X ^ r * walkSeries R Q 1 := by
    rw [← mul_assoc, mul_comm (PowerSeries.X ^ (r - 1)) PowerSeries.X, X_mul_X_pow (by omega)]
  rw [hXr] at hstep
  have hF :
      ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) * walkSeries R Q 1 =
        PowerSeries.X *
          ∑ j ∈ Finset.range (r - 1),
            (PowerSeries.X : PowerSeries R) ^ j * (1 - PowerSeries.X) ^ (r - 1 - 1 - j) := by
    have hsum :
        ∑ j ∈ Finset.range (r - 1),
            (PowerSeries.X : PowerSeries R) ^ (j + 1) * (1 - PowerSeries.X) ^ (r - 1 - 1 - j) =
          PowerSeries.X *
            ∑ j ∈ Finset.range (r - 1),
              (PowerSeries.X : PowerSeries R) ^ j * (1 - PowerSeries.X) ^ (r - 1 - 1 - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [← hsum]
    calc ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) * walkSeries R Q 1
        = (1 - PowerSeries.X) ^ (r - 1) * walkSeries R Q 1 -
            PowerSeries.X ^ r * walkSeries R Q 1 := by ring
      _ = _ := by rw [hstep]; ring
  rw [hgf, show (1 - 2 * PowerSeries.X : PowerSeries R) = (1 - PowerSeries.X) - PowerSeries.X by
    ring]
  calc walkSeries R Q 1 * ((1 - PowerSeries.X) - PowerSeries.X) *
          ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r)
      = ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) * walkSeries R Q 1 *
          ((1 - PowerSeries.X) - PowerSeries.X) := by ring
    _ = PowerSeries.X *
          ((∑ j ∈ Finset.range (r - 1),
              (PowerSeries.X : PowerSeries R) ^ j * (1 - PowerSeries.X) ^ (r - 1 - 1 - j)) *
            ((1 - PowerSeries.X) - PowerSeries.X)) := by rw [hF, mul_assoc]
    _ = PowerSeries.X * ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ (r - 1)) := by
        rw [geom_sum_sub_mul]

/-- **Generating function for $g_r(M)$ (`PowerSeries.invOfUnit` form)**: for `2 ≤ r` and any
commutative ring `R`, the generating series for `#(regularWithPerimeter r M)` equals
`X * invOfUnit (1 - 2 * X) 1 * ((1 - X) ^ (r - 1) - X ^ (r - 1)) * invOfUnit ((1 - X) ^ (r - 1)
- X ^ r) 1`. -/
theorem powerSeries_regularWithPerimeter_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(regularWithPerimeter r M) : R)) =
      PowerSeries.X * PowerSeries.invOfUnit (1 - 2 * PowerSeries.X) 1 *
        ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ (r - 1)) *
        PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) 1 := by
  have h1 :
      PowerSeries.mk (fun M ↦ (#(regularWithPerimeter r M) : R)) * (1 - 2 * PowerSeries.X) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ (r - 1)) *
          PowerSeries.invOfUnit ((1 - PowerSeries.X) ^ (r - 1) - PowerSeries.X ^ r) 1 :=
    eq_mul_invOfUnit_one (powerSeries_regularWithPerimeter_mul_eq hr R) <| by
      have hr0 : r ≠ 0 := by omega
      simp [hr0]
  rw [eq_mul_invOfUnit_one h1 (by simp)]
  ring

/-! ### Generating Function for $g_r^{(d)}(M)$ and Sharp Shift Repair -/

private lemma walkSeries_modEq_chain {r d : ℕ} (R : Type*) [CommRing R] (c k : ℕ)
    (hnot : ∀ i, i < k → ¬ (c + i) ≡ d [MOD r]) :
    walkSeries R (fun a ↦ a ≡ d [MOD r]) c =
      PowerSeries.X ^ k * walkSeries R (fun a ↦ a ≡ d [MOD r]) (c + k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    have h0 : ¬ c ≡ d [MOD r] := by simpa using hnot 0 (Nat.zero_lt_succ k)
    have hstep := walkSeries_eq_of_not R (fun a ↦ a ≡ d [MOD r]) h0
    have hih := ih (c + 1) fun i hi ↦ by
      rw [show c + 1 + i = c + (i + 1) by omega]; exact hnot (i + 1) (by omega)
    rw [hstep, hih, show c + 1 + k = c + (k + 1) by omega]; ring

private lemma powerSeries_modEqWithPerimeter_mul_eq_aux {r d : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d)
    (hdr : d ≤ r) (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ r) =
      PowerSeries.X ^ d := by
  let Q : ℕ → Prop := fun a ↦ a ≡ d [MOD r]
  have hper : ∀ a, Q (a + r) ↔ Q a := fun a ↦ by simp [Q, Nat.ModEq, Nat.add_mod_right]
  have hgf : PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) = walkSeries R Q 1 := by
    simpa [modEqWithPerimeter_def, Q] using
      powerSeries_filter_withPerimeter_eq_walkSeries R Q
  have hchain1 : walkSeries R Q 1 = PowerSeries.X ^ (d - 1) * walkSeries R Q d := by
    have hc := walkSeries_modEq_chain (r := r) (d := d) R 1 (d - 1) fun i hi heq ↦ by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega)] at heq
      rcases eq_or_lt_of_le hdr with rfl | hlt
      · rw [Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    rwa [show 1 + (d - 1) = d by omega] at hc
  have hchain2 : walkSeries R Q (d + 1) = PowerSeries.X ^ (r - 1) * walkSeries R Q (d + r) := by
    have hc := walkSeries_modEq_chain (r := r) (d := d) R (d + 1) (r - 1) fun i hi heq ↦ by
      have hmod := Nat.ModEq.dvd heq.symm
      rw [show ((d + 1 + i : ℕ) : ℤ) - (d : ℤ) = ((i + 1 : ℕ) : ℤ) by omega,
        Int.natCast_dvd_natCast] at hmod
      have hle := Nat.le_of_dvd (by omega) hmod
      omega
    rwa [show d + 1 + (r - 1) = d + r by omega] at hc
  have hper_d : walkSeries R Q (d + r) = walkSeries R Q d := walkSeries_add R Q hper d
  have hQd : (1 - PowerSeries.X) * walkSeries R Q d =
      PowerSeries.X + PowerSeries.X * walkSeries R Q (d + 1) :=
    one_sub_X_mul_walkSeries_of R Q (by simp [Q, Nat.ModEq.rfl])
  rw [hchain2, hper_d, ← mul_assoc, X_mul_X_pow (by omega)] at hQd
  have hFd : (1 - PowerSeries.X - PowerSeries.X ^ r) * walkSeries R Q d = PowerSeries.X := by
    calc (1 - PowerSeries.X - PowerSeries.X ^ r) * walkSeries R Q d
        = (1 - PowerSeries.X) * walkSeries R Q d - PowerSeries.X ^ r * walkSeries R Q d := by
          ring
      _ = PowerSeries.X := by rw [hQd]; ring
  rw [hgf, hchain1]
  calc PowerSeries.X ^ (d - 1) * walkSeries R Q d * (1 - PowerSeries.X - PowerSeries.X ^ r)
      = PowerSeries.X ^ (d - 1) * ((1 - PowerSeries.X - PowerSeries.X ^ r) * walkSeries R Q d) := by
        ring
    _ = PowerSeries.X ^ (d - 1) * PowerSeries.X := by rw [hFd]
    _ = PowerSeries.X ^ d := by rw [mul_comm, X_mul_X_pow hd1]

/-- **Generating function for $g_r^{(d)}(M)$ (cleared-denominator form)**: for `2 ≤ r`,
`1 ≤ d < r`, and any commutative ring `R`,
`PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) * (1 - X - X ^ r) = X ^ d`. -/
theorem powerSeries_modEqWithPerimeter_mul_eq {r d : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hdr : d < r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ r) =
      PowerSeries.X ^ d :=
  powerSeries_modEqWithPerimeter_mul_eq_aux hr hd1 hdr.le R

/-- **Generating function for $g_r^{(d)}(M)$ (`PowerSeries.invOfUnit` form)**: for `2 ≤ r`,
`1 ≤ d < r`, and any commutative ring `R`,
`PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) = X ^ d * invOfUnit (1 - X - X ^ r) 1`.
-/
theorem powerSeries_modEqWithPerimeter_eq {r d : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hdr : d < r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r d M) : R)) =
      PowerSeries.X ^ d * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ r) 1 := by
  refine eq_mul_invOfUnit_one (powerSeries_modEqWithPerimeter_mul_eq hr hd1 hdr R) ?_
  have hr0 : r ≠ 0 := by omega
  simp [hr0]

/-- Counterexample evaluation at `d = 1, M = 1`: `#(modEqWithPerimeter r 1 1) = 1` while
`#(modEqWithPerimeter r 0 0) = 0` for all `2 ≤ r`. -/
theorem card_modEqWithPerimeter_one_one {r : ℕ} (hr : 2 ≤ r) :
    #(modEqWithPerimeter r 1 1) = 1 ∧ #(modEqWithPerimeter r 0 0) = 0 := by
  have hmul := powerSeries_modEqWithPerimeter_mul_eq hr le_rfl (by omega : 1 < r) ℤ
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  simp only [mul_sub, map_sub, mul_one, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_X_pow', pow_one, PowerSeries.coeff_one_X] at hc1
  have h1 : ¬ r ≤ 1 := by omega
  simp only [h1, ↓reduceIte, modEqWithPerimeter_zero, Finset.card_empty, Nat.cast_zero, sub_zero]
    at hc1
  exact ⟨Int.ofNat.inj hc1, by simp⟩

/-- Counterexample evaluation at `d = 1, M = 2`: `#(modEqWithPerimeter r 1 2) = 1` while
`#(modEqWithPerimeter r 0 1) = 0` for all `2 ≤ r`. -/
theorem card_modEqWithPerimeter_one_two {r : ℕ} (hr : 2 ≤ r) :
    #(modEqWithPerimeter r 1 2) = 1 ∧ #(modEqWithPerimeter r 0 1) = 0 := by
  have hmul := powerSeries_modEqWithPerimeter_mul_eq hr le_rfl (by omega : 1 < r) ℤ
  have hc2 := congrArg (PowerSeries.coeff 2) hmul
  simp only [mul_sub, map_sub, mul_one, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_X_pow', pow_one, PowerSeries.coeff_X] at hc2
  have h1 := (card_modEqWithPerimeter_one_one hr).1
  have h0_left :
      (if r ≤ 2 then (#(modEqWithPerimeter r 1 (2 - r)) : ℤ) else 0) = 0 := by
    split_ifs with hr2
    · simp [show 2 - r = 0 by omega]
    · rfl
  rw [h0_left, h1] at hc2
  have hc2_nat : #(modEqWithPerimeter r 1 2) = 1 := by omega
  have hemp : modEqWithPerimeter r 0 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_modEqWithPerimeter] at hp
    have hmem := largestPart_mem_parts hp.1 p.2
    have hmax1 : p.2.largestPart = 1 := by
      have hpos := largestPart_pos hp.1 p.2
      have hle := hp.2.1 ▸ largestPart_le_perimeter p.2
      omega
    have hmod := hp.2.2 _ hmem
    rw [hmax1, Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  exact ⟨hc2_nat, by rw [hemp, Finset.card_empty]⟩

/-- Disproof of the unguarded shift identity at `d = 1`: `g_r^{(d)}(M) = g_r^{(d - 1)}(M - 1)`
fails even for `1 ≤ d < r` and `2 ≤ M` (witnessed at `r = 2, d = 1, M = 2`). -/
theorem not_forall_card_modEqWithPerimeter_eq_pred :
    ¬ ∀ (r d M : ℕ), 2 ≤ r → 1 ≤ d → d < r → 1 ≤ M →
      #(modEqWithPerimeter r d M) = #(modEqWithPerimeter r (d - 1) (M - 1)) := by
  intro h
  have h12 := h 2 1 2 (by decide) (by decide) (by decide) (by decide)
  rw [show (1 - 1 : ℕ) = 0 by rfl, show (2 - 1 : ℕ) = 1 by rfl] at h12
  have hvals := card_modEqWithPerimeter_one_two (r := 2) (by decide)
  omega

private lemma card_modEq_shift_of_pow {r a b M : ℕ} (hM : 1 ≤ M) (ha : a = b + 1)
    (ha_eq : PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r a m) : ℤ)) =
      PowerSeries.X ^ a * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ r) 1)
    (hb_eq : PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r b m) : ℤ)) =
      PowerSeries.X ^ b * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ r) 1) :
    #(modEqWithPerimeter r a M) = #(modEqWithPerimeter r b (M - 1)) := by
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ a = PowerSeries.X * PowerSeries.X ^ b := by
    rw [ha]; ring
  have hmul :
      PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r a m) : ℤ)) =
        PowerSeries.X * PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r b m) : ℤ)) := by
    rw [ha_eq, hb_eq, hpow, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff M) hmul
  rw [show M = (M - 1) + 1 by omega, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk, show M - 1 + 1 = M by omega] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Sharp shift identity for `modEqWithPerimeter`: for `2 ≤ r`, `2 ≤ d < r`, and `1 ≤ M`,
`#(modEqWithPerimeter r d M) = #(modEqWithPerimeter r (d - 1) (M - 1))`. -/
theorem card_modEqWithPerimeter_eq_pred {r d M : ℕ} (hr : 2 ≤ r) (hd2 : 2 ≤ d) (hdr : d < r)
    (hM : 1 ≤ M) :
    #(modEqWithPerimeter r d M) = #(modEqWithPerimeter r (d - 1) (M - 1)) :=
  card_modEq_shift_of_pow hM (by omega)
    (powerSeries_modEqWithPerimeter_eq hr (by omega) hdr ℤ)
    (powerSeries_modEqWithPerimeter_eq hr (by omega) (by omega) ℤ)

private lemma modEqWithPerimeter_zero_eq_modEqWithPerimeter_self (r M : ℕ) :
    modEqWithPerimeter r 0 M = modEqWithPerimeter r r M := by
  ext p; simp [mem_modEqWithPerimeter, Nat.ModEq, Nat.mod_self]

/-- **Generating function for $g_r^{(0)}(M)$ (cleared-denominator form)**: for `2 ≤ r` and any
commutative ring `R`,
`PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r 0 M) : R)) * (1 - X - X ^ r) = X ^ r`. -/
theorem powerSeries_modEqWithPerimeter_zero_mul_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r 0 M) : R)) *
        (1 - PowerSeries.X - PowerSeries.X ^ r) =
      PowerSeries.X ^ r := by
  simp_rw [modEqWithPerimeter_zero_eq_modEqWithPerimeter_self]
  exact powerSeries_modEqWithPerimeter_mul_eq_aux hr (by omega) le_rfl R

/-- **Generating function for $g_r^{(0)}(M)$ (`PowerSeries.invOfUnit` form)**: for `2 ≤ r` and any
commutative ring `R`, the generating series for `#(modEqWithPerimeter r 0 M)` equals
`X ^ r * invOfUnit (1 - X - X ^ r) 1`. -/
theorem powerSeries_modEqWithPerimeter_zero_eq {r : ℕ} (hr : 2 ≤ r)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun M ↦ (#(modEqWithPerimeter r 0 M) : R)) =
      PowerSeries.X ^ r * PowerSeries.invOfUnit (1 - PowerSeries.X - PowerSeries.X ^ r) 1 := by
  refine eq_mul_invOfUnit_one (powerSeries_modEqWithPerimeter_zero_mul_eq hr R) ?_
  have hr0 : r ≠ 0 := by omega
  simp [hr0]

/-- Companion shift identity at `d = 0`: for `2 ≤ r` and `1 ≤ M`,
`#(modEqWithPerimeter r 0 M) = #(modEqWithPerimeter r (r - 1) (M - 1))`. -/
theorem card_modEqWithPerimeter_zero_eq_pred {r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M) :
    #(modEqWithPerimeter r 0 M) = #(modEqWithPerimeter r (r - 1) (M - 1)) := by
  have hg0 := powerSeries_modEqWithPerimeter_zero_eq hr ℤ
  have hgpred :=
    powerSeries_modEqWithPerimeter_eq hr (by omega : 1 ≤ r - 1) (by omega : r - 1 < r) ℤ
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ r = PowerSeries.X * PowerSeries.X ^ (r - 1) :=
    (X_mul_X_pow (by omega : 1 ≤ r)).symm
  have hmul :
      PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r 0 m) : ℤ)) =
        PowerSeries.X * PowerSeries.mk (fun m ↦ (#(modEqWithPerimeter r (r - 1) m) : ℤ)) := by
    rw [hg0, hgpred, hpow, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff M) hmul
  rw [show M = (M - 1) + 1 by omega, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk, show M - 1 + 1 = M by omega] at hcoeff
  exact Int.ofNat.inj hcoeff

/-! ### Euler Specialization at $r = 2$ and Concrete Witnesses -/

/-- Fixed-perimeter Euler identity deduced from the generating functions at `r = 2`: for every
`M : ℕ`, `#(modEqWithPerimeter 2 1 M) = #(countRestrictedWithPerimeter 2 M)`. -/
theorem card_modEqWithPerimeter_two_one_eq_countRestrictedWithPerimeter (M : ℕ) :
    #(modEqWithPerimeter 2 1 M) = #(countRestrictedWithPerimeter 2 M) := by
  have hg := powerSeries_modEqWithPerimeter_eq (r := 2) (d := 1) (by decide) (by decide)
    (by decide) ℤ
  have hh := powerSeries_countRestrictedWithPerimeter_eq (r := 2) (by decide) ℤ
  have hnum : (∑ k ∈ Finset.Ico 1 2, (PowerSeries.X : PowerSeries ℤ) ^ k) =
      PowerSeries.X ^ 1 := by
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  have hden : (1 - ∑ k ∈ Finset.Icc 1 2, (PowerSeries.X : PowerSeries ℤ) ^ k) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), pow_one]
    ring
  rw [hnum, hden] at hh
  have hcoeff := congrArg (PowerSeries.coeff M) (hg.trans hh.symm)
  simpa using Int.ofNat.inj hcoeff

/-- Concrete intended-domain witnesses at `r = 3, d = 2, M = 5` and `M = 4`:
`#(modEqWithPerimeter 3 2 5) = 2`, `#(modEqWithPerimeter 3 1 4) = 2`,
`#(regularWithPerimeter 3 4) = 5`, and `#(countRestrictedWithPerimeter 3 4) = 6`. -/
theorem modular_perimeter_witnesses :
    #(modEqWithPerimeter 3 2 5) = 2 ∧
    #(modEqWithPerimeter 3 1 4) = 2 ∧
    #(regularWithPerimeter 3 4) = 5 ∧
    #(countRestrictedWithPerimeter 3 4) = 6 := by
  have hmul := powerSeries_modEqWithPerimeter_mul_eq (r := 3) (d := 1)
    (by decide) (by decide) (by decide) ℤ
  have h0 : (#(modEqWithPerimeter 3 1 0) : ℤ) = 0 := by simp
  have h1 : (#(modEqWithPerimeter 3 1 1) : ℤ) = 1 := by
    exact_mod_cast (card_modEqWithPerimeter_one_one (r := 3) (by decide)).1
  have h2 : (#(modEqWithPerimeter 3 1 2) : ℤ) = 1 := by
    exact_mod_cast (card_modEqWithPerimeter_one_two (r := 3) (by decide)).1
  have hc3 := congrArg (PowerSeries.coeff 3) hmul
  simp only [mul_sub, map_sub, mul_one, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_X_pow', pow_one, PowerSeries.coeff_X,
    show (3 : ℕ) ≤ 3 by decide, ↓reduceIte, Nat.sub_self, h0, h2] at hc3
  have h3 : (#(modEqWithPerimeter 3 1 3) : ℤ) = 1 := by omega
  have hc4 := congrArg (PowerSeries.coeff 4) hmul
  simp only [mul_sub, map_sub, mul_one, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_X_pow', pow_one, PowerSeries.coeff_X,
    show (3 : ℕ) ≤ 4 by decide, ↓reduceIte, h1, h3] at hc4
  have h314 : #(modEqWithPerimeter 3 1 4) = 2 := by omega
  have h325 : #(modEqWithPerimeter 3 2 5) = 2 := by
    rw [card_modEqWithPerimeter_eq_pred (r := 3) (d := 2) (M := 5)
      (by decide) (by decide) (by decide) (by decide), h314]
  exact ⟨h325, h314, card_regularWithPerimeter_three_four.1,
    card_regularWithPerimeter_three_four.2⟩

end Nat.Partition

end Papers.arxiv_2204_00105
