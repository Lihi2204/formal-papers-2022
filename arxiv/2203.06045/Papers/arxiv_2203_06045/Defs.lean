module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Walker, "Integer Sets of Large
   Harmonic Sum Which Avoid Long Arithmetic Progressions", arXiv:2203.06045v2,
   https://arxiv.org/abs/2203.06045v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Definitions and Basic API for Progression-Free Kempner Sets and Harmonic Sums

Defines the core concepts of Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid
Long Arithmetic Progressions* (`arXiv:2203.06045v2`):

* `IsAPFree k S`: `S : Set ℕ` contains no non-trivial `k`-term arithmetic progression.
* `posAPFreeCollection k`: the family $\mathcal{S}_k$ of `k`-free subsets of positive integers.
* `IsAPModFree k b S`: `S : Set ℕ` contains no `k`-term arithmetic progression modulo `b` with
  common difference not divisible by `b`.
* `kempnerSet S b`: the Kempner set $\mathcal{K}(S, b)$ of natural numbers whose base-`b`
  digits all belong to `S`.
* `shiftSet c S`: the upward-translated set $S + c = \{s + c \mid s \in S\}$.
* `harmonicSum S`: the harmonic sum $\mathcal{H}(S) = \sum_{s \in S,\, s > 0} 1 / s$.
* `maxAPFreeHarmonicSum k`: $M_k = \sup_{T \in \mathcal{S}_k} \mathcal{H}(T)$.
* `kempnerApproxHarmonicSum S b`: the first-order approximation
  $(1 - \#S / b)^{-1} \sum_{s \in S} 1 / (s + 1)$.
* `branchExtensions k b S`: valid one-digit extensions $t \in [0, b - 2]$ with $t > \max(S)$
  such that $S \cup \{t\}$ remains `k`-free modulo `b`.
* `kempnerLogDensity S b`: the logarithmic density $\delta(\mathcal{K}(S, b)) = \log \#S / \log b$.

## Main declarations

* `IsAPFree`, `isAPFree_def`, `isAPFree_iff`, `isAPFree_three_iff_threeAPFree`, `IsAPFree.mono`,
  `IsAPFree.of_le`, `isAPFree_shiftSet`.
* `posAPFreeCollection`, `mem_posAPFreeCollection_iff`.
* `IsAPModFree`, `isAPModFree_def`, `isAPModFree_iff`, `isAPModFree_iff_zmod`,
  `not_isAPModFree_odd_six`.
* `kempnerSet`, `mem_kempnerSet_iff`, `zero_mem_kempnerSet`, `mem_kempnerSet_of_lt`,
  `mul_add_mem_kempnerSet_iff`, `kempnerSet_inter_Iio_pow_ncard`.
* `shiftSet`, `mem_shiftSet_iff`, `shiftSet_zero`, `shiftSet_add`, `harmonicSum`,
  `harmonicSum_def`, `harmonicSum_coe_finset`, `maxAPFreeHarmonicSum`,
  `maxAPFreeHarmonicSum_def`.
* `kempnerApproxHarmonicSum`, `kempnerApproxHarmonicSum_def`, `branchExtensions`,
  `mem_branchExtensions_iff`, `kempnerLogDensity`, `kempnerLogDensity_def`,
  `log_kempnerSet_inter_Iio_pow_div`.

## Source correspondence

Compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex`:
* Introduction: `IsAPFree`, `posAPFreeCollection`, `harmonicSum`, `maxAPFreeHarmonicSum`,
  `kempnerSet`, `shiftSet`.
* Section 1: `IsAPModFree`, `not_isAPModFree_odd_six`.
* Section 3: `branchExtensions`, `kempnerApproxHarmonicSum` (the single-digit heuristic
  approximation $h_1 / (1 - \#S / b)$ preceding `\label{eq:kempner_sum_approximation}`).

Additional declarations retained from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`):
* Logarithmic density (`\label{tab:density}`): `kempnerLogDensity`,
  `kempnerSet_inter_Iio_pow_ncard`, `log_kempnerSet_inter_Iio_pow_div`.
-/

@[expose] public section

namespace Papers.arxiv_2203_06045

open Finset Set
open scoped BigOperators

section APFree

/-- A set `S : Set ℕ` is **`k`-free** if it contains no non-trivial `k`-term arithmetic
progression `{a + j * d | j < k}` with positive common difference `0 < d`. -/
def IsAPFree (k : ℕ) (S : Set ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ j < k, a + j * d ∈ S

theorem isAPFree_def (k : ℕ) (S : Set ℕ) :
    IsAPFree k S ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ j < k, a + j * d ∈ S :=
  Iff.rfl

@[simp, grind =]
theorem isAPFree_iff {k : ℕ} {S : Set ℕ} :
    IsAPFree k S ↔ ∀ a d : ℕ, 0 < d → ∃ j < k, a + j * d ∉ S := by
  simp only [isAPFree_def, not_forall, exists_prop]

/-- Monotonicity of `IsAPFree` under subset inclusion. -/
theorem IsAPFree.mono {k : ℕ} {S T : Set ℕ} (hTS : T ⊆ S) (hS : IsAPFree k S) :
    IsAPFree k T :=
  fun a d hd hap ↦ hS a d hd fun j hj ↦ hTS (hap j hj)

/-- If `S` avoids `k₁`-term arithmetic progressions and `k₁ ≤ k₂`, then `S` avoids
`k₂`-term arithmetic progressions. -/
theorem IsAPFree.of_le {k₁ k₂ : ℕ} {S : Set ℕ} (hk : k₁ ≤ k₂) (hS : IsAPFree k₁ S) :
    IsAPFree k₂ S :=
  fun a d hd hap ↦ hS a d hd fun j hj ↦ hap j (lt_of_lt_of_le hj hk)

theorem isAPFree_empty (k : ℕ) (hk : 1 ≤ k) : IsAPFree k (∅ : Set ℕ) :=
  fun _ _ _ hap ↦ hap 0 hk

/-- Equivalence between `IsAPFree 3 S` and Mathlib's `ThreeAPFree S` on `ℕ`. -/
theorem isAPFree_three_iff_threeAPFree {S : Set ℕ} :
    IsAPFree 3 S ↔ ThreeAPFree S := by
  rw [isAPFree_def, threeAPFree_iff_eq_right]
  refine ⟨fun h3 a ha b hb c hc habc ↦ ?_, fun h3 a d hd hap ↦ ?_⟩
  · by_contra hne
    rcases lt_trichotomy a c with hlt | rfl | hgt
    · have h2b : 2 * b = a + c := by omega
      have hsub : 2 ∣ (c - a) := ⟨b - a, by omega⟩
      obtain ⟨d, hd_eq⟩ := hsub
      have hd_pos : 0 < d := by omega
      refine h3 a d hd_pos fun j hj ↦ ?_
      interval_cases j
      · simpa using ha
      · have : a + 1 * d = b := by omega
        rwa [this]
      · have : a + 2 * d = c := by omega
        rwa [this]
    · exact hne rfl
    · have h2b : 2 * b = a + c := by omega
      have hsub : 2 ∣ (a - c) := ⟨b - c, by omega⟩
      obtain ⟨d, hd_eq⟩ := hsub
      have hd_pos : 0 < d := by omega
      refine h3 c d hd_pos fun j hj ↦ ?_
      interval_cases j
      · simpa using hc
      · have : c + 1 * d = b := by omega
        rwa [this]
      · have : c + 2 * d = a := by omega
        rwa [this]
  · have h0 : a ∈ S := by simpa using hap 0 (by decide)
    have h1 : a + d ∈ S := by simpa using hap 1 (by decide)
    have h2 : a + 2 * d ∈ S := by simpa using hap 2 (by decide)
    have heq : a + (a + 2 * d) = (a + d) + (a + d) := by omega
    have h02 := h3 h0 h1 h2 heq
    omega

/-- The collection $\mathcal{S}_k$ of `k`-free sets of positive integers. -/
def posAPFreeCollection (k : ℕ) : Set (Set ℕ) :=
  {S : Set ℕ | (∀ x ∈ S, 0 < x) ∧ IsAPFree k S}

@[simp, grind =]
theorem mem_posAPFreeCollection_iff {k : ℕ} {S : Set ℕ} :
    S ∈ posAPFreeCollection k ↔ (∀ x ∈ S, 0 < x) ∧ IsAPFree k S :=
  Iff.rfl

end APFree

section ModularAPFree

/-- A set `S : Set ℕ` is **`k`-free modulo `b`** if there is no ordinary arithmetic progression
`{c + j * Δ | j < k}` with `¬ (b ∣ Δ)` whose residues modulo `b` all lie in `S`. -/
def IsAPModFree (k b : ℕ) (S : Set ℕ) : Prop :=
  ∀ c Δ : ℕ, ¬ (b ∣ Δ) → ¬ ∀ j < k, (c + j * Δ) % b ∈ S

theorem isAPModFree_def (k b : ℕ) (S : Set ℕ) :
    IsAPModFree k b S ↔ ∀ c Δ : ℕ, ¬ (b ∣ Δ) → ¬ ∀ j < k, (c + j * Δ) % b ∈ S :=
  Iff.rfl

@[simp, grind =]
theorem isAPModFree_iff {k b : ℕ} {S : Set ℕ} :
    IsAPModFree k b S ↔ ∀ c Δ : ℕ, ¬ (b ∣ Δ) → ∃ j < k, (c + j * Δ) % b ∉ S := by
  simp only [isAPModFree_def, not_forall, exists_prop]

/-- Equivalence between `IsAPModFree k b S` and avoiding arithmetic progressions in `ZMod b`
with nonzero step `(Δ : ZMod b) ≠ 0`, when `S ⊆ Set.Iio b`. -/
theorem isAPModFree_iff_zmod {k b : ℕ} [NeZero b] {S : Set ℕ} (hS : S ⊆ Set.Iio b) :
    IsAPModFree k b S ↔
      ∀ c Δ : ZMod b, Δ ≠ 0 →
        ¬ ∀ j < k, c + (j : ZMod b) * Δ ∈ (Nat.cast '' S : Set (ZMod b)) := by
  rw [isAPModFree_def]
  have hb_pos : 0 < b := NeZero.pos b
  refine ⟨fun h c Δ hΔ hap ↦ ?_, fun h c Δ hΔ hap ↦ ?_⟩
  · have hndvd : ¬ (b ∣ Δ.val) := by
      intro hdvd
      apply hΔ
      rw [← ZMod.natCast_zmod_val Δ, ZMod.natCast_eq_zero_iff]
      exact hdvd
    refine h c.val Δ.val hndvd fun j hj ↦ ?_
    obtain ⟨s, hsS, hs_eq⟩ := hap j hj
    have hsb : s < b := hS hsS
    have hval : ((c.val + j * Δ.val) % b : ℕ) = s := by
      have hcast : (((c.val + j * Δ.val) % b : ℕ) : ZMod b) = (s : ZMod b) := by
        rw [ZMod.natCast_mod]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hs_eq.symm
      have hlt : (c.val + j * Δ.val) % b < b := Nat.mod_lt _ hb_pos
      have hval_eq := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsb]
        at hval_eq
    rwa [hval]
  · have hΔ_ne : (Δ : ZMod b) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    refine h (c : ZMod b) (Δ : ZMod b) hΔ_ne fun j hj ↦ ?_
    refine ⟨(c + j * Δ) % b, hap j hj, ?_⟩
    rw [ZMod.natCast_mod]
    push_cast
    rfl

/-- Example from Section 1: `{1, 3, 5}` contains an arithmetic progression modulo `6` of
arbitrary length (with `c = 1` and `Δ = 2`, `6 ∤ 2`), so it is not `k`-free modulo `6` for any
`k : ℕ`. -/
theorem not_isAPModFree_odd_six (k : ℕ) :
    ¬ IsAPModFree k 6 ({1, 3, 5} : Set ℕ) := by
  intro h
  refine h 1 2 (by decide) fun j _ ↦ ?_
  have hmod : (1 + j * 2) % 6 = 1 ∨ (1 + j * 2) % 6 = 3 ∨ (1 + j * 2) % 6 = 5 := by
    omega
  rcases hmod with h1 | h3 | h5
  · simp [h1]
  · simp [h3]
  · simp [h5]

end ModularAPFree

section KempnerAndShift

/-- The **Kempner set** $\mathcal{K}(S, b)$ of natural numbers whose base-`b` digits all lie in
`S`. Note that `0 ∈ kempnerSet S b` unconditionally since `Nat.digits b 0 = []`. -/
def kempnerSet (S : Set ℕ) (b : ℕ) : Set ℕ :=
  {n : ℕ | ∀ d ∈ Nat.digits b n, d ∈ S}

@[simp, grind =]
theorem mem_kempnerSet_iff {S : Set ℕ} {b n : ℕ} :
    n ∈ kempnerSet S b ↔ ∀ d ∈ Nat.digits b n, d ∈ S :=
  Iff.rfl

theorem zero_mem_kempnerSet (S : Set ℕ) (b : ℕ) : 0 ∈ kempnerSet S b := by
  simp [kempnerSet]

/-- Any single digit `d < b` with `d ∈ S` belongs to `kempnerSet S b`. -/
theorem mem_kempnerSet_of_lt {S : Set ℕ} {b d : ℕ} (hd : d < b) (hdS : d ∈ S) :
    d ∈ kempnerSet S b := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact zero_mem_kempnerSet S b
  · simp [kempnerSet, Nat.digits_of_lt b d hd0 hd, hdS]

/-- Base-`b` decomposition characterization of `kempnerSet S b`: for `1 < b`, `d < b`, and
`0 ∈ S`, `b * m + d ∈ kempnerSet S b` if and only if `m ∈ kempnerSet S b` and `d ∈ S`. -/
theorem mul_add_mem_kempnerSet_iff {S : Set ℕ} {b m d : ℕ} (hb : 1 < b) (hd : d < b)
    (h0 : 0 ∈ S) :
    b * m + d ∈ kempnerSet S b ↔ m ∈ kempnerSet S b ∧ d ∈ S := by
  by_cases hmd : d = 0 ∧ m = 0
  · rcases hmd with ⟨rfl, rfl⟩
    simp [h0]
  · have hor : d ≠ 0 ∨ m ≠ 0 := by tauto
    have hdig : Nat.digits b (b * m + d) = d :: Nat.digits b m := by
      rw [Nat.add_comm]
      exact Nat.digits_add b hb d m hd hor
    simp only [mem_kempnerSet_iff, hdig, List.mem_cons, forall_eq_or_imp, and_comm]

/-- Digit-tuple bijection: for `1 < b` and `0 ∈ S` with `S ⊆ Finset.range b`, the elements of
`kempnerSet S b` strictly below `b ^ n` have cardinality `S.card ^ n`. -/
theorem kempnerSet_inter_Iio_pow_ncard {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) (n : ℕ) :
    (Set.Iio (b ^ n) ∩ kempnerSet (S : Set ℕ) b).ncard = S.card ^ n := by
  classical
  have hcard_eq : ∀ m : ℕ,
      (Set.Iio (b ^ m) ∩ kempnerSet (S : Set ℕ) b).ncard =
        ((Finset.range (b ^ m)).filter fun x ↦ x ∈ kempnerSet (S : Set ℕ) b).card := by
    intro m
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hcard_eq]
  induction n with
  | zero =>
    have heq :
        (Finset.range (b ^ 0)).filter (fun m ↦ m ∈ kempnerSet (S : Set ℕ) b) = {0} := by
      ext m
      simp only [pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun ⟨hm, _⟩ ↦ hm, fun hm ↦ ⟨hm, hm ▸ zero_mem_kempnerSet _ _⟩⟩
    rw [heq, Finset.card_singleton, pow_zero]
  | succ n ih =>
    let prev := (Finset.range (b ^ n)).filter fun m ↦ m ∈ kempnerSet (S : Set ℕ) b
    let curr := (Finset.range (b ^ (n + 1))).filter fun m ↦ m ∈ kempnerSet (S : Set ℕ) b
    have hbij : curr.card = (prev ×ˢ S).card := by
      refine Finset.card_bij (fun m _ ↦ (m / b, m % b)) ?_ ?_ ?_
      · intro m hm
        have hm' : m < b ^ (n + 1) ∧ m ∈ kempnerSet (S : Set ℕ) b := by
          simpa [curr] using hm
        have hm_div : m / b < b ^ n := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          simpa [pow_succ] using hm'.1
        have hm_mod_lt : m % b < b := Nat.mod_lt m (by omega)
        have hdecomp : b * (m / b) + m % b = m := Nat.div_add_mod m b
        have hmem := (mul_add_mem_kempnerSet_iff hb hm_mod_lt h0).mp (hdecomp.symm ▸ hm'.2)
        exact Finset.mem_product.mpr
          ⟨by simpa [prev] using ⟨hm_div, hmem.1⟩, hmem.2⟩
      · intro m₁ _ m₂ _ h
        have hd : m₁ / b = m₂ / b := congrArg Prod.fst h
        have hr : m₁ % b = m₂ % b := congrArg Prod.snd h
        have h1 := Nat.div_add_mod m₁ b
        have h2 := Nat.div_add_mod m₂ b
        rw [← h1, ← h2, hd, hr]
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hp1' : p.1 < b ^ n ∧ p.1 ∈ kempnerSet (S : Set ℕ) b := by
          simpa [prev] using hp1
        have hd_lt : p.2 < b := hSb p.2 hp2
        refine ⟨b * p.1 + p.2, ?_, ?_⟩
        · have hlt : b * p.1 + p.2 < b ^ (n + 1) := by
            have h2 : b * (p.1 + 1) ≤ b * b ^ n := Nat.mul_le_mul_left b hp1'.1
            have h3 : b * (p.1 + 1) = b * p.1 + b := by ring
            rw [pow_succ']
            omega
          have hmem := (mul_add_mem_kempnerSet_iff hb hd_lt h0).mpr ⟨hp1'.2, hp2⟩
          simpa [curr] using ⟨hlt, hmem⟩
        · ext
          · simp [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd_lt]
          · simp [Nat.add_mod, Nat.mod_eq_of_lt hd_lt]
    rw [hbij, Finset.card_product, ih, pow_succ]

/-- Upward additive shift `S + c = {s + c | s ∈ S}` of a subset `S : Set ℕ`. -/
def shiftSet (c : ℕ) (S : Set ℕ) : Set ℕ :=
  (fun n ↦ n + c) '' S

@[simp, grind =]
theorem mem_shiftSet_iff {c n : ℕ} {S : Set ℕ} :
    n ∈ shiftSet c S ↔ ∃ s ∈ S, s + c = n :=
  Iff.rfl

@[simp]
theorem shiftSet_zero (S : Set ℕ) : shiftSet 0 S = S := by
  ext n
  simp [shiftSet]

theorem shiftSet_add (c₁ c₂ : ℕ) (S : Set ℕ) :
    shiftSet c₁ (shiftSet c₂ S) = shiftSet (c₂ + c₁) S := by
  ext n
  simp only [mem_shiftSet_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by omega⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s + c₂, ⟨s, hs, rfl⟩, by omega⟩

/-- Shifting a set `S : Set ℕ` by `c : ℕ` preserves `IsAPFree k`. -/
theorem isAPFree_shiftSet {k c : ℕ} {S : Set ℕ} :
    IsAPFree k (shiftSet c S) ↔ IsAPFree k S := by
  rw [isAPFree_def, isAPFree_def]
  refine ⟨fun h a d hd hap ↦ h (a + c) d hd fun j hj ↦ ?_, fun h a d hd hap ↦ ?_⟩
  · refine ⟨a + j * d, hap j hj, ?_⟩
    dsimp only
    omega
  · have h0 : c ≤ a := by
      obtain ⟨s, _, hs⟩ := hap 0 (by
        by_cases hk : k = 0
        · subst hk; exact (h a d hd fun j hj ↦ by omega).elim
        · omega)
      dsimp only at hs
      omega
    refine h (a - c) d hd fun j hj ↦ ?_
    obtain ⟨s, hsS, hs_eq⟩ := hap j hj
    dsimp only at hs_eq
    have : a - c + j * d = s := by omega
    rwa [this]

/-- The **harmonic sum** $\mathcal{H}(S) = \sum_{s \in S,\, s > 0} 1 / s$ of a set `S : Set ℕ`.
Uses `Set.indicator` on `S ∩ Set.Ioi 0` so `0` is explicitly excluded. -/
noncomputable def harmonicSum (S : Set ℕ) : ℝ :=
  ∑' n : ℕ, (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n

theorem harmonicSum_def (S : Set ℕ) :
    harmonicSum S = ∑' n : ℕ, (S ∩ Set.Ioi 0).indicator (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) n :=
  rfl

/-- For a finite set `F : Finset ℕ`, `harmonicSum (F : Set ℕ)` is the finite sum over positive
elements of `F`. -/
theorem harmonicSum_coe_finset (F : Finset ℕ) :
    harmonicSum (F : Set ℕ) = ∑ n ∈ F with 0 < n, (1 : ℝ) / (n : ℝ) := by
  rw [harmonicSum_def, tsum_eq_sum (s := F)]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    by_cases hn0 : 0 < n <;> simp [hn, hn0]
  · intro n hnF
    exact Set.indicator_of_notMem
      (fun h ↦ hnF (Finset.mem_coe.mp ((Set.mem_inter_iff _ _ _).mp h).1)) _

/-- Supremum harmonic sum $M_k = \sup_{T \in \mathcal{S}_k} \mathcal{H}(T)$ over `k`-free sets of
positive integers. -/
noncomputable def maxAPFreeHarmonicSum (k : ℕ) : ℝ :=
  sSup (harmonicSum '' posAPFreeCollection k)

theorem maxAPFreeHarmonicSum_def (k : ℕ) :
    maxAPFreeHarmonicSum k = sSup (harmonicSum '' posAPFreeCollection k) :=
  rfl

/-- First-order heuristic approximation `(1 - #S / b)⁻¹ * ∑ s ∈ S, 1 / (s + 1)` to
$\mathcal{H}(\mathcal{K}(S, b) + 1)$ (Section 3 of `arXiv:2203.06045v2`). -/
noncomputable def kempnerApproxHarmonicSum (S : Finset ℕ) (b : ℕ) : ℝ :=
  (1 / (1 - (S.card : ℝ) / (b : ℝ))) * ∑ s ∈ S, (1 : ℝ) / ((s : ℝ) + 1)

theorem kempnerApproxHarmonicSum_def (S : Finset ℕ) (b : ℕ) :
    kempnerApproxHarmonicSum S b =
      (1 / (1 - (S.card : ℝ) / (b : ℝ))) * ∑ s ∈ S, (1 : ℝ) / ((s : ℝ) + 1) :=
  rfl

/-- Candidate one-digit extensions $T = \{t \in [0, b - 2] : t > \max(S) \text{ and } S \cup \{t\}
\text{ is } k\text{-free mod } b\}$ in the branch-and-bound search of Section 3. -/
noncomputable def branchExtensions (k b : ℕ) (S : Finset ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 0 (b - 2)).filter fun t ↦
      (∀ s ∈ S, s < t) ∧ IsAPModFree k b ((insert t S : Finset ℕ) : Set ℕ)

theorem mem_branchExtensions_iff {k b t : ℕ} {S : Finset ℕ} :
    t ∈ branchExtensions k b S ↔
      t ≤ b - 2 ∧ (∀ s ∈ S, s < t) ∧ IsAPModFree k b ((insert t S : Finset ℕ) : Set ℕ) := by
  classical
  simp [branchExtensions]

/-- The **logarithmic density** $\delta(\mathcal{K}(S, b)) = \log \#S / \log b$ of the Kempner
set $\mathcal{K}(S, b)$ (retained from `arXiv:2203.06045v1`). -/
noncomputable def kempnerLogDensity (S : Finset ℕ) (b : ℕ) : ℝ :=
  Real.log (S.card : ℝ) / Real.log (b : ℝ)

theorem kempnerLogDensity_def (S : Finset ℕ) (b : ℕ) :
    kempnerLogDensity S b = Real.log (S.card : ℝ) / Real.log (b : ℝ) :=
  rfl

/-- Exact scaling identity: for `1 < b`, `0 ∈ S ⊆ [0, b - 1]`, and `1 ≤ n`,
$\log |\mathcal{K}(S, b) \cap [0, b^n)| / \log(b^n) = \delta(\mathcal{K}(S, b))$. -/
theorem log_kempnerSet_inter_Iio_pow_div {S : Finset ℕ} {b : ℕ} (hb : 1 < b) (h0 : 0 ∈ S)
    (hSb : ∀ d ∈ S, d < b) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((Set.Iio (b ^ n) ∩ kempnerSet (S : Set ℕ) b).ncard : ℝ) /
        Real.log ((b ^ n : ℕ) : ℝ) =
      kempnerLogDensity S b := by
  rw [kempnerSet_inter_Iio_pow_ncard hb h0 hSb n, kempnerLogDensity_def]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_left _ _ hn0

end KempnerAndShift

end Papers.arxiv_2203_06045
