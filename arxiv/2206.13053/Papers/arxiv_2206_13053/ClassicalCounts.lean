module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v6. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Composition
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2206_13053.CellSums

/-!
# Classical $q = 1$ Composition Enumerations and Continuity Limits

This module establishes the classical ($q = 1$) composition-counting formulas and continuity
properties for the $q$-weighted composition and cell sums in Jungtaek Oh,
*"Run and Frequency quotas for $q$-binary trials"* (`arXiv:2206.13053v6`):

- `unrestrictedPosCount` ($M(a, b)$): exact count of positive compositions of $b$ of length $a$,
  with binomial closed form $\binom{b - 1}{a - 1}$ for $1 \le a \le b$.
- `boundedWeakCount` ($C(a, b, c)$): exact count of weak compositions of $a$ into $b$ parts at
  most $c$, with head recurrence and formal power series inclusion-exclusion binomial expansion.
- `boundedPosCount` ($S(a, b, c)$): exact count of positive compositions of $c$ of length $a$ with
  parts strictly below $b$, reduced bijectively to `boundedWeakCount` and expanded as an
  alternating binomial sum.
- `exceedsPosCount` ($R(a, b, c)$): exact count of positive compositions of $c$ of length $a$ with
  at least one part at least $b$, linked to `boundedPosCount` and `unrestrictedPosCount` by set
  partition and expanded as an alternating binomial sum starting at $j = 1$.
- `runPairQSum_one`, `continuous_runPairQSum`, `V_q_one`, `U_q_one`, `continuous_U_q`,
  `continuous_V_q`, and $q \to 1^-$ left-limit theorems along `𝓝[<] 1`.

## Main declarations

- `unrestrictedPosCount`, `unrestrictedPosCount_eq_choose`, `unrestrictedPosCount_eq_choose_of_le`
- `boundedWeakCount`, `boundedWeakCount_eq_alternating_sum`,
  `boundedWeakCount_eq_alternating_sum_Icc_zero`
- `boundedPosCount`, `boundedPosCount_eq_boundedWeakCount`, `boundedPosCount_eq_alternating_sum`
- `exceedsPosCount`, `boundedPosCount_add_exceedsPosCount`, `exceedsPosCount_eq_alternating_sum`
- `runPairQSum_one`, `continuous_runPairQSum`, `tendsto_runPairQSum_nhdsLT_one`
- `continuous_U_q`, `continuous_V_q`, `V_q_one`, `U_q_one`, `tendsto_U_q_nhdsLT_one`,
  `tendsto_V_q_nhdsLT_one`

## Source correspondence

Staged source: `q-sooner_and_laterf_combine_2022-12-03.tex`
(`arXiv:2206.13053v6`):
- Classical positive composition count $M(a, b)$ (Remarks 6, 8, 16, lines 1756–1760, 3978–3982):
  `unrestrictedPosCount`, `unrestrictedPosCount_eq_choose`, `unrestrictedPosCount_eq_choose_of_le`.
- Classical bounded weak composition count $C(a, b, c)$ (Remarks 30–33, lines 7155–7163,
  7396–7404): `boundedWeakCount`, `boundedWeakCount_eq_alternating_sum`,
  `boundedWeakCount_eq_alternating_sum_Icc_zero`.
- Classical bounded positive composition count $S(a, b, c)$ (Remark 1, lines 553–561):
  `boundedPosCount`, `boundedPosCount_eq_boundedWeakCount`, `boundedPosCount_eq_alternating_sum`.
- Classical threshold-exceeding positive composition count $R(a, b, c)$ (Remark 7,
  lines 1974–1982): `exceedsPosCount`, `boundedPosCount_add_exceedsPosCount`,
  `exceedsPosCount_eq_alternating_sum`.
- Section 6 $q = 1$ specializations and $q \to 1^-$ limits of $U_q$ and $V_q$ (Remarks 30 and 32,
  lines 7149, 7392): `V_q_one`, `U_q_one`, `continuous_U_q`, `continuous_V_q`,
  `tendsto_U_q_nhdsLT_one`, `tendsto_V_q_nhdsLT_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Topology

namespace Papers.arxiv_2206_13053

open Combinatorics Filter

/-! ### Unrestricted positive composition counts $M(a, b)$ -/

/-- The number $M(a, b)$ of positive integer compositions of $b \in \mathbb{Z}$ into $a$ parts. -/
def unrestrictedPosCount (a : ℕ) (b : ℤ) : ℕ := #(posCompositionsOfLengthInt a b)

/-- Definitional unfolding of `unrestrictedPosCount`. -/
theorem unrestrictedPosCount_def (a : ℕ) (b : ℤ) :
    unrestrictedPosCount a b = #(posCompositionsOfLengthInt a b) := rfl

/-- Cardinality bridge from `posCompositionsOfLengthInt` to `unrestrictedPosCount`. -/
theorem card_posCompositionsOfLengthInt (a : ℕ) (b : ℤ) :
    #(posCompositionsOfLengthInt a b) = unrestrictedPosCount a b := rfl

@[simp] theorem unrestrictedPosCount_of_neg (a : ℕ) {b : ℤ} (hb : b < 0) :
    unrestrictedPosCount a b = 0 := by
  rw [unrestrictedPosCount_def, posCompositionsOfLengthInt_def, liftInt_of_lt_zero _ hb,
    Finset.card_empty]

@[simp] theorem unrestrictedPosCount_zero_left (b : ℤ) :
    unrestrictedPosCount 0 b = if b = 0 then 1 else 0 := by
  rw [unrestrictedPosCount_def, posCompositionsOfLengthInt_zero_left]; split_ifs <;> simp

/-- Exact binomial formula for `unrestrictedPosCount a b` across all $a \in \mathbb{N}$ and
$b \in \mathbb{Z}$. -/
theorem unrestrictedPosCount_eq_choose (a : ℕ) (b : ℤ) :
    unrestrictedPosCount a b =
      if a = 0 ∧ b = 0 then 1
      else if 1 ≤ a ∧ (a : ℤ) ≤ b then (b.toNat - 1).choose (a - 1)
      else 0 := by
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h0]
    by_cases hpos : 1 ≤ a ∧ (a : ℤ) ≤ b
    · rw [ite_eq_left hpos, unrestrictedPosCount_def, posCompositionsOfLengthInt_def,
        liftInt_of_nonneg _ (by omega : 0 ≤ b), posCompositionsOfLength_def, posCompositions_def]
      let emb : Composition b.toNat ↪ List ℕ := ⟨Composition.blocks, fun _ _ h ↦ Composition.ext h⟩
      have hfilt :
          ((Finset.univ : Finset (Composition b.toNat)).map emb).filter (fun K ↦ K.length = a) =
            ({c : Composition b.toNat | c.length = a} : Finset (Composition b.toNat)).map emb := by
        ext K; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and, emb]
        exact ⟨fun ⟨⟨c, hc⟩, h⟩ ↦ ⟨c, by rw [← hc] at h; exact h, hc⟩,
          fun ⟨c, h, hc⟩ ↦ ⟨⟨c, hc⟩, by rw [← hc]; exact h⟩⟩
      rw [hfilt, Finset.card_map]
      exact Composition.card_filter_length_eq_choose (by omega) hpos.1
    · rw [ite_eq_right hpos, unrestrictedPosCount_def]
      refine Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ?_)
      rw [posCompositionsOfLengthInt_nonempty_iff]; tauto

/-- For $1 \le a$ and $a \le b$, `unrestrictedPosCount a b` equals $\binom{b - 1}{a - 1}$. -/
theorem unrestrictedPosCount_eq_choose_of_le {a : ℕ} {b : ℤ} (ha : 1 ≤ a) (hb : (a : ℤ) ≤ b) :
    unrestrictedPosCount a b = (b.toNat - 1).choose (a - 1) := by
  rw [unrestrictedPosCount_eq_choose, ite_eq_right (by omega), ite_eq_left ⟨ha, hb⟩]

/-! ### Bounded weak composition counts $C(a, b, c)$ -/

/-- The number $C(a, b, c)$ of weak compositions of $a \in \mathbb{Z}$ into $b$ nonnegative parts
each at most $c$. -/
def boundedWeakCount (a : ℤ) (b c : ℕ) : ℕ :=
  if 0 ≤ a then #((weakCompositions b a.toNat).filter fun x ↦ ∀ v ∈ x, v ≤ c) else 0

/-- Definitional unfolding of `boundedWeakCount`. -/
theorem boundedWeakCount_def (a : ℤ) (b c : ℕ) :
    boundedWeakCount a b c =
      if 0 ≤ a then #((weakCompositions b a.toNat).filter fun x ↦ ∀ v ∈ x, v ≤ c) else 0 := rfl

@[simp] theorem boundedWeakCount_of_neg {a : ℤ} (ha : a < 0) (b c : ℕ) :
    boundedWeakCount a b c = 0 := by
  rw [boundedWeakCount, ite_eq_right (not_le.mpr ha)]

@[simp] theorem boundedWeakCount_zero_left {b c : ℕ} : boundedWeakCount 0 b c = 1 := by
  rw [boundedWeakCount, ite_eq_left (le_refl 0), Int.toNat_zero, weakCompositions_zero_right,
    Finset.filter_singleton, ite_eq_left, Finset.card_singleton]
  intro v hv; rw [(List.mem_replicate.mp hv).2]; exact Nat.zero_le c

/-- Evaluation of `boundedWeakCount a 0 c` at length $b = 0$. -/
theorem boundedWeakCount_zero_mid (a : ℤ) (c : ℕ) :
    boundedWeakCount a 0 c = if a = 0 then 1 else 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [boundedWeakCount_of_neg ha, ite_eq_right (ne_of_lt ha)]
  · simp
  · rw [ite_eq_right (ne_of_gt ha), boundedWeakCount, ite_eq_left ha.le,
      weakCompositions_zero_left, ite_eq_right (by omega : a.toNat ≠ 0), Finset.filter_empty,
      Finset.card_empty]

/-- Evaluation of `boundedWeakCount a 1 c` at length $b = 1$. -/
theorem boundedWeakCount_one_mid (a : ℤ) (c : ℕ) :
    boundedWeakCount a 1 c = if 0 ≤ a ∧ a ≤ c then 1 else 0 := by
  by_cases hac : 0 ≤ a ∧ a ≤ c
  · rw [ite_eq_left hac, boundedWeakCount, ite_eq_left hac.1, weakCompositions_one_left,
      Finset.filter_singleton, ite_eq_left (fun v hv ↦ by rw [List.mem_singleton.mp hv]; omega),
      Finset.card_singleton]
  · rw [ite_eq_right hac, boundedWeakCount]
    split_ifs with ha0
    · rw [weakCompositions_one_left, Finset.filter_singleton, ite_eq_right, Finset.card_empty]
      intro hle; have := hle a.toNat (List.mem_singleton_self _); omega
    · rfl

private lemma sum_le_length_mul_of_forall_le {x : List ℕ} {c : ℕ} (hle : ∀ v ∈ x, v ≤ c) :
    x.sum ≤ x.length * c := by
  induction x with
  | nil => simp
  | cons a u ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hle a List.mem_cons_self
    have hu := ih fun v hv ↦ hle v (List.mem_cons_of_mem a hv)
    omega

/-- `boundedWeakCount a b c` vanishes whenever $b \cdot c < a$. -/
theorem boundedWeakCount_eq_zero_of_gt {a : ℤ} {b c : ℕ} (hgt : (b : ℤ) * c < a) :
    boundedWeakCount a b c = 0 := by
  rw [boundedWeakCount]; split_ifs with ha0
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx hle ↦ ?_)
    rcases mem_weakCompositions_iff.mp hx with ⟨hlen, hsum⟩
    have hbound := sum_le_length_mul_of_forall_le hle; rw [hlen, hsum] at hbound; omega
  · rfl

/-- Head-splitting recurrence for `boundedWeakCount a (b + 1) c`. -/
theorem boundedWeakCount_succ_mid (a : ℤ) (b c : ℕ) :
    boundedWeakCount a (b + 1) c =
      ∑ u ∈ Finset.range (c + 1), boundedWeakCount (a - u) b c := by
  by_cases ha0 : 0 ≤ a
  · rw [boundedWeakCount, ite_eq_left ha0, weakCompositions_succ_left]
    have hfilt :
        ((Finset.range (a.toNat + 1)).biUnion fun u ↦
            (weakCompositions b (a.toNat - u)).image (List.cons u)).filter
          (fun x ↦ ∀ v ∈ x, v ≤ c) =
        ((Finset.range (c + 1)).filter (· ≤ a.toNat)).biUnion fun u ↦
          ((weakCompositions b (a.toNat - u)).filter (fun y ↦ ∀ v ∈ y, v ≤ c)).image
            (List.cons u) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, y, hy, rfl⟩, hle⟩
        exact ⟨u, ⟨Nat.lt_succ_of_le (hle u List.mem_cons_self), Nat.lt_succ_iff.mp hu⟩, y,
          ⟨hy, fun v hv ↦ hle v (List.mem_cons_of_mem u hv)⟩, rfl⟩
      · rintro ⟨u, ⟨huc, hua⟩, y, ⟨hy, hle⟩, rfl⟩
        exact ⟨⟨u, Nat.lt_succ_of_le hua, y, hy, rfl⟩,
          fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ by omega) (hle v)⟩
    rw [hfilt, Finset.card_biUnion]
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (c + 1)) (· ≤ a.toNat)]
      have hzero : ∑ u ∈ (Finset.range (c + 1)).filter (fun u ↦ ¬ u ≤ a.toNat),
          boundedWeakCount (a - u) b c = 0 := Finset.sum_eq_zero fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; exact boundedWeakCount_of_neg (by omega) b c
      rw [hzero, add_zero]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hua := (Finset.mem_filter.mp hu).2
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), boundedWeakCount,
        ite_eq_left (by omega : 0 ≤ a - u), show (a - u).toNat = a.toNat - u by omega]
    · intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr fun x h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; exact hne (List.cons.inj h).1.symm
  · rw [boundedWeakCount_of_neg (lt_of_not_ge ha0)]
    exact (Finset.sum_eq_zero fun u _ ↦ boundedWeakCount_of_neg (by omega) b c).symm

private def negBinomSeries (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k ↦ ((k + d).choose d : ℤ)

private lemma one_sub_X_mul_negBinomSeries_zero :
    (1 - PowerSeries.X) * negBinomSeries 0 = 1 := by
  ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n <;> simp [negBinomSeries, PowerSeries.coeff_succ_X_mul]

private lemma one_sub_X_mul_negBinomSeries_succ (d : ℕ) :
    (1 - PowerSeries.X) * negBinomSeries (d + 1) = negBinomSeries d := by
  ext n; rw [sub_mul, one_mul, map_sub]; cases n with
  | zero => simp [negBinomSeries]
  | succ n =>
    simp only [negBinomSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hch : (n + 1 + (d + 1)).choose (d + 1) =
        (n + 1 + d).choose d + (n + (d + 1)).choose (d + 1) := by
      rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega,
        show n + (d + 1) = n + 1 + d by omega, Nat.choose_succ_succ]
    omega

private lemma one_sub_X_pow_mul_negBinomSeries (d : ℕ) :
    (1 - PowerSeries.X) ^ (d + 1) * negBinomSeries d = 1 := by
  induction d with
  | zero => simpa using one_sub_X_mul_negBinomSeries_zero
  | succ d ih =>
    rw [pow_succ, mul_assoc, one_sub_X_mul_negBinomSeries_succ, ih]

private lemma one_sub_X_mul_geomSum (c : ℕ) :
    (1 - PowerSeries.X) * (∑ k ∈ Finset.range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ k) =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ (c + 1) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma coeff_geomSum (c n : ℕ) :
    PowerSeries.coeff n (∑ k ∈ Finset.range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ k) =
      if n ≤ c then 1 else 0 := by
  rw [map_sum]; simp only [PowerSeries.coeff_X_pow]
  by_cases hnc : n ≤ c
  · rw [ite_eq_left hnc, Finset.sum_eq_single n (fun k _ hkn ↦ ite_eq_right hkn.symm)
      (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnc)) hn)]; simp
  · rw [ite_eq_right hnc]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)

private lemma prod_map_coeff_geomSum (c : ℕ) (x : List ℕ) :
    (x.map fun k ↦
        PowerSeries.coeff k (∑ j ∈ Finset.range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ j)).prod
      = if ∀ v ∈ x, v ≤ c then 1 else 0 := by
  induction x with
  | nil => simp
  | cons a u ih =>
    rw [List.map_cons, List.prod_cons, ih, coeff_geomSum]
    simp only [List.mem_cons, forall_eq_or_imp]; split_ifs with ha hu <;> simp_all

/-- Alternating binomial expansion of `boundedWeakCount a b c` over `j ∈ Finset.Icc 0 b`, guarded
by `(c + 1) * j ≤ a.toNat` so truncated natural subtraction is never invoked out of range. -/
theorem boundedWeakCount_eq_alternating_sum_Icc_zero {a : ℤ} {b c : ℕ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    (boundedWeakCount a b c : ℤ) =
      ∑ j ∈ Finset.Icc 0 b,
        if (c + 1) * j ≤ a.toNat then
          (-1 : ℤ) ^ j * (b.choose j : ℤ) *
            ((a.toNat - (c + 1) * j + b - 1).choose (b - 1) : ℤ)
        else 0 := by
  let P : PowerSeries ℤ := ∑ k ∈ Finset.range (c + 1), PowerSeries.X ^ k
  have hcount : (boundedWeakCount a b c : ℤ) = PowerSeries.coeff a.toNat (P ^ b) := by
    rw [coeff_pow_powerSeries_eq_sum_weakCompositions, boundedWeakCount, ite_eq_left ha,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [prod_map_coeff_geomSum]; split_ifs <;> simp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hpow : P ^ (d + 1) =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c + 1)) ^ (d + 1) * negBinomSeries d := by
    calc P ^ (d + 1)
      _ = P ^ (d + 1) * ((1 - PowerSeries.X) ^ (d + 1) * negBinomSeries d) := by
          rw [one_sub_X_pow_mul_negBinomSeries, mul_one]
      _ = ((1 - PowerSeries.X) * P) ^ (d + 1) * negBinomSeries d := by rw [mul_pow]; ring
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c + 1)) ^ (d + 1) * negBinomSeries d := by
          rw [one_sub_X_mul_geomSum]
  have hexp : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c + 1)) ^ (d + 1) =
      ∑ j ∈ Finset.range (d + 1 + 1),
        ((-1 : PowerSeries ℤ) ^ j * ((d + 1).choose j : PowerSeries ℤ)) *
          (PowerSeries.X : PowerSeries ℤ) ^ ((c + 1) * j) := by
    rw [show (1 : PowerSeries ℤ) - PowerSeries.X ^ (c + 1) =
        -(PowerSeries.X : PowerSeries ℤ) ^ (c + 1) + 1 by ring, (Commute.one_right _).add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]; ring
  rw [hcount, hpow, hexp, Finset.sum_mul, map_sum, Nat.range_succ_eq_Icc_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hscalar :
      ((-1 : PowerSeries ℤ) ^ j * ((d + 1).choose j : PowerSeries ℤ)) *
          (PowerSeries.X : PowerSeries ℤ) ^ ((c + 1) * j) * negBinomSeries d =
        PowerSeries.C ((-1 : ℤ) ^ j * ((d + 1).choose j : ℤ)) *
          ((PowerSeries.X : PowerSeries ℤ) ^ ((c + 1) * j) * negBinomSeries d) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
  rw [hscalar, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · simp only [negBinomSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel]
    rw [show a.toNat - (c + 1) * j + d = a.toNat - (c + 1) * j + (d + 1) - 1 by omega]
  · simp

/-- Classical inclusion-exclusion binomial formula for $C(a, b, c)$ (`boundedWeakCount a b c`)
for $0 \le a$ and $1 \le b$. -/
theorem boundedWeakCount_eq_alternating_sum {a : ℤ} {b c : ℕ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    (boundedWeakCount a b c : ℤ) =
      ∑ j ∈ Finset.Icc 0 (min b (a.toNat / (c + 1))),
        (-1 : ℤ) ^ j * (b.choose j : ℤ) *
          ((a.toNat - (c + 1) * j + b - 1).choose (b - 1) : ℤ) := by
  rw [boundedWeakCount_eq_alternating_sum_Icc_zero ha hb, ← Finset.sum_filter]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and, le_min_iff]
  exact and_congr_right fun _ ↦ by rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (Nat.succ_pos c)]

/-! ### Bounded positive composition counts $S(a, b, c)$ -/

/-- The number $S(a, b, c)$ of positive integer compositions of $c \in \mathbb{Z}$ of length $a$
whose parts are all strictly less than $b$. -/
def boundedPosCount (a b : ℕ) (c : ℤ) : ℕ := #(boundedPosCompositionsInt a c b)

/-- Definitional unfolding of `boundedPosCount`. -/
theorem boundedPosCount_def (a b : ℕ) (c : ℤ) :
    boundedPosCount a b c = #(boundedPosCompositionsInt a c b) := rfl

/-- Cardinality bridge from `boundedPosCompositionsInt` to `boundedPosCount`. -/
theorem card_boundedPosCompositionsInt (a b : ℕ) (c : ℤ) :
    #(boundedPosCompositionsInt a c b) = boundedPosCount a b c := rfl

@[simp] theorem boundedPosCount_of_neg (a b : ℕ) {c : ℤ} (hc : c < 0) :
    boundedPosCount a b c = 0 := by
  rw [boundedPosCount_def, boundedPosCompositionsInt_def, liftInt_of_lt_zero _ hc,
    Finset.card_empty]

@[simp] theorem boundedPosCount_zero_left (b : ℕ) (c : ℤ) :
    boundedPosCount 0 b c = if c = 0 then 1 else 0 := by
  rw [boundedPosCount_def, boundedPosCompositionsInt_zero_left]; split_ifs <;> simp

private lemma sum_map_sub_one {x : List ℕ} (hpos : ∀ v ∈ x, 1 ≤ v) :
    (x.map (· - 1)).sum + x.length = x.sum := by
  induction x with
  | nil => simp
  | cons v xs ih =>
    have hv := hpos v List.mem_cons_self
    have hxs := ih fun w hw ↦ hpos w (List.mem_cons_of_mem v hw)
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private lemma sum_map_add_one (y : List ℕ) : (y.map (· + 1)).sum = y.sum + y.length := by
  induction y with
  | nil => simp
  | cons w ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private lemma map_add_one_map_sub_one {x : List ℕ} (hpos : ∀ v ∈ x, 1 ≤ v) :
    (x.map (· - 1)).map (· + 1) = x := by
  induction x with
  | nil => rfl
  | cons v xs ih =>
    simp only [List.map_cons, Nat.sub_add_cancel (hpos v List.mem_cons_self),
      ih fun w hw ↦ hpos w (List.mem_cons_of_mem v hw)]

private lemma map_sub_one_map_add_one (y : List ℕ) : (y.map (· + 1)).map (· - 1) = y := by
  induction y with
  | nil => rfl
  | cons w ys ih => rw [List.map_cons, List.map_cons, Nat.add_sub_cancel, ih]

/-- Bijective reduction of `boundedPosCount a b c` to `boundedWeakCount (c - a) a (b - 2)` for
$2 \le b$, subtracting $1$ from each positive part. -/
theorem boundedPosCount_eq_boundedWeakCount {a b : ℕ} (hb : 2 ≤ b) (c : ℤ) :
    boundedPosCount a b c = boundedWeakCount (c - a) a (b - 2) := by
  by_cases hac : (a : ℤ) ≤ c
  · rw [boundedPosCount_def, boundedPosCompositionsInt_def,
      liftInt_of_nonneg _ (by omega : 0 ≤ c), boundedWeakCount,
      ite_eq_left (by omega : 0 ≤ c - a)]
    refine Finset.card_bij' (fun x _ ↦ x.map (· - 1)) (fun y _ ↦ y.map (· + 1))
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y _ ↦ map_sub_one_map_add_one y)
    · rcases mem_boundedPosCompositions_iff.mp hx with ⟨hlen, hpos, hlt, hsum⟩
      refine Finset.mem_filter.mpr ⟨mem_weakCompositions_iff.mpr ⟨by simp [hlen], ?_⟩, ?_⟩
      · have := sum_map_sub_one hpos; omega
      · intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; have := hlt v hv; omega
    · rcases Finset.mem_filter.mp hy with ⟨hyw, hle⟩
      rcases mem_weakCompositions_iff.mp hyw with ⟨hlen, hsum⟩
      refine mem_boundedPosCompositions_iff.mpr ⟨by simp [hlen], ?_, ?_, ?_⟩
      · intro v hv; rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; omega
      · intro v hv; rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩; have := hle w hw; omega
      · rw [sum_map_add_one, hsum, hlen]; omega
    · exact map_add_one_map_sub_one (mem_boundedPosCompositions_iff.mp hx).2.1
  · rw [boundedWeakCount_of_neg (by omega : c - a < 0), boundedPosCount_def]
    refine Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ?_)
    rw [boundedPosCompositionsInt_nonempty_iff]; omega

/-- Alternating inclusion-exclusion binomial formula for $S(a, b, c)$ (`boundedPosCount a b c`)
for $1 \le a$, $2 \le b$, and $a \le c$. -/
theorem boundedPosCount_eq_alternating_sum {a b : ℕ} {c : ℤ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : (a : ℤ) ≤ c) :
    (boundedPosCount a b c : ℤ) =
      ∑ j ∈ Finset.Icc 0 (min a ((c.toNat - a) / (b - 1))),
        (-1 : ℤ) ^ j * (a.choose j : ℤ) *
          ((c.toNat - j * (b - 1) - 1).choose (a - 1) : ℤ) := by
  rw [boundedPosCount_eq_boundedWeakCount hb c,
    boundedWeakCount_eq_alternating_sum (by omega : 0 ≤ c - a) ha,
    show (c - a).toNat = c.toNat - a by omega, show b - 2 + 1 = b - 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmul : j * (b - 1) ≤ c.toNat - a := (Nat.le_div_iff_mul_le (by omega)).mp
    (le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _))
  rw [show c.toNat - a - (b - 1) * j + a - 1 = c.toNat - j * (b - 1) - 1 by
    rw [Nat.mul_comm (b - 1) j]; omega]

/-! ### Threshold-exceeding positive composition counts $R(a, b, c)$ -/

/-- The number $R(a, b, c)$ of positive integer compositions of $c \in \mathbb{Z}$ of length $a$
having at least one part greater than or equal to $b$ (for $1 \le b$). -/
def exceedsPosCount (a b : ℕ) (c : ℤ) : ℕ :=
  if 1 ≤ b then #(exceedsCompositionsInt c a (b - 1)) else 0

/-- Definitional unfolding of `exceedsPosCount`. -/
theorem exceedsPosCount_def (a b : ℕ) (c : ℤ) :
    exceedsPosCount a b c = if 1 ≤ b then #(exceedsCompositionsInt c a (b - 1)) else 0 := rfl

/-- Cardinality bridge from `exceedsCompositionsInt` to `exceedsPosCount` when $1 \le b$. -/
theorem card_exceedsCompositionsInt {b : ℕ} (hb : 1 ≤ b) (a : ℕ) (c : ℤ) :
    #(exceedsCompositionsInt c a (b - 1)) = exceedsPosCount a b c := by
  rw [exceedsPosCount_def, ite_eq_left hb]

@[simp] theorem exceedsPosCount_zero_left (b : ℕ) (c : ℤ) : exceedsPosCount 0 b c = 0 := by
  rw [exceedsPosCount_def]; split_ifs <;> simp

@[simp] theorem exceedsPosCount_of_neg (a b : ℕ) {c : ℤ} (hc : c < 0) :
    exceedsPosCount a b c = 0 := by
  rw [exceedsPosCount_def]; split_ifs with hb
  · rw [exceedsCompositionsInt_def, liftInt_of_lt_zero _ hc, Finset.card_empty]
  · rfl

/-- Complementary partition identity: for $1 \le b$, positive compositions of $c$ into $a$ parts
split disjointly into `boundedPosCount a b c` and `exceedsPosCount a b c`. -/
theorem boundedPosCount_add_exceedsPosCount {a b : ℕ} (hb : 1 ≤ b) (c : ℤ) :
    boundedPosCount a b c + exceedsPosCount a b c = unrestrictedPosCount a c := by
  rw [boundedPosCount_def, exceedsPosCount_def, ite_eq_left hb, unrestrictedPosCount_def,
    posCompositionsOfLengthInt_eq_union_bounded_exceeds a c (b - 1),
    Finset.card_union_of_disjoint (disjoint_boundedPosCompositionsInt_exceedsCompositionsInt a c
      (b - 1)),
    Nat.sub_add_cancel hb]

/-- Alternating inclusion-exclusion binomial formula for $R(a, b, c)$ (`exceedsPosCount a b c`)
for $1 \le a$, $2 \le b$, and $a \le c$. -/
theorem exceedsPosCount_eq_alternating_sum {a b : ℕ} {c : ℤ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : (a : ℤ) ≤ c) :
    (exceedsPosCount a b c : ℤ) =
      ∑ j ∈ Finset.Icc 1 (min a ((c.toNat - a) / (b - 1))),
        (-1 : ℤ) ^ (j + 1) * (a.choose j : ℤ) *
          ((c.toNat - j * (b - 1) - 1).choose (a - 1) : ℤ) := by
  have hpart : (exceedsPosCount a b c : ℤ) =
      (unrestrictedPosCount a c : ℤ) - (boundedPosCount a b c : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ))
      (boundedPosCount_add_exceedsPosCount (a := a) (by omega : 1 ≤ b) c)
    push_cast at h; linarith
  have hsplit (N : ℕ) : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hpart, unrestrictedPosCount_eq_choose_of_le ha hc,
    boundedPosCount_eq_alternating_sum ha hb hc, hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_mul, Nat.sub_zero]
  rw [sub_add_cancel_left, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Classical $q = 1$ specializations and continuity of `runPairQSum`, `U_q`, and `V_q` -/

/-- At $q = 1$, the bilinear $q$-sum `runPairQSum 1 expFn X Y` reduces to `#X * #Y`. -/
@[simp]
theorem runPairQSum_one (expFn : List ℕ → List ℕ → ℕ) (X Y : Finset (List ℕ)) :
    runPairQSum 1 expFn X Y = (#X : ℝ) * (#Y : ℝ) := by
  simp [runPairQSum_def]

/-- `q ↦ runPairQSum q expFn X Y` is a finite polynomial in `q`, hence continuous on `ℝ`. -/
theorem continuous_runPairQSum (expFn : List ℕ → List ℕ → ℕ) (X Y : Finset (List ℕ)) :
    Continuous fun q : ℝ ↦ runPairQSum q expFn X Y := by
  simp only [runPairQSum_def]; fun_prop

/-- Left-hand classical limit of `runPairQSum q expFn X Y` as $q \to 1^-$. -/
theorem tendsto_runPairQSum_nhdsLT_one (expFn : List ℕ → List ℕ → ℕ) (X Y : Finset (List ℕ)) :
    Tendsto (fun q : ℝ ↦ runPairQSum q expFn X Y) (𝓝[<] 1) (𝓝 ((#X : ℝ) * (#Y : ℝ))) := by
  rw [← runPairQSum_one expFn X Y]
  exact ((continuous_runPairQSum expFn X Y).tendsto 1).mono_left nhdsWithin_le_nhds

private lemma continuous_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous fun q : ℝ ↦ ∑ i ∈ S, f i q := by
  induction S using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a S _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- `q ↦ U_q q k r s t` is a polynomial in `q`, hence continuous on `ℝ`. -/
theorem continuous_U_q (k r : ℕ) (s t : ℤ) : Continuous fun q : ℝ ↦ U_q q k r s t := by
  induction r generalizing s t with
  | zero => simp only [U_q_zero_r]; exact continuous_const
  | succ r ih =>
    have hfun : (fun q : ℝ ↦ U_q q k (r + 1) s t) = fun q : ℝ ↦
        if 1 < r + 1 ∧ t ≤ (r + 1 : ℕ) ∧ t * k ≤ s ∧ s ≤ (r + 1 : ℕ) * k then
          (∑ a ∈ Finset.range k, q ^ (a * r) * U_q q k r (s - a) t) +
            q ^ (k * r) * U_q q k r (s - k) (t - 1)
        else if r + 1 = 1 ∧ ((s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0)) then 1 else 0 := by
      ext q; rw [U_q_rec, Nat.add_sub_cancel]
    rw [hfun]
    by_cases h1 : 1 < r + 1 ∧ t ≤ (r + 1 : ℕ) ∧ t * k ≤ s ∧ s ≤ (r + 1 : ℕ) * k
    · simp only [ite_eq_left h1]
      exact (continuous_sum _ fun a _ ↦ (continuous_pow (a * r)).mul (ih (s - a) t)).add
        ((continuous_pow (k * r)).mul (ih (s - k) (t - 1)))
    · simp only [ite_eq_right h1]
      by_cases h2 : r + 1 = 1 ∧ ((s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0))
      · simp only [ite_eq_left h2]; exact continuous_const
      · simp only [ite_eq_right h2]; exact continuous_const

/-- `q ↦ V_q q r s k` is a polynomial in `q`, hence continuous on `ℝ`. -/
theorem continuous_V_q (r : ℕ) (s : ℤ) (k : ℕ) : Continuous fun q : ℝ ↦ V_q q r s k := by
  induction r generalizing s with
  | zero => simp only [V_q_zero_r]; exact continuous_const
  | succ r ih =>
    have hfun : (fun q : ℝ ↦ V_q q (r + 1) s k) = fun q : ℝ ↦
        if 1 < r + 1 ∧ 0 ≤ s ∧ s ≤ (r + 1 : ℕ) * k then
          ∑ a ∈ Finset.range (k + 1), q ^ (a * r) * V_q q r (s - a) k
        else if r + 1 = 1 ∧ 0 ≤ s ∧ s ≤ k then 1 else 0 := by
      ext q; rw [V_q_rec, Nat.add_sub_cancel]
    rw [hfun]
    by_cases h1 : 1 < r + 1 ∧ 0 ≤ s ∧ s ≤ (r + 1 : ℕ) * k
    · simp only [ite_eq_left h1]
      exact continuous_sum _ fun a _ ↦ (continuous_pow (a * r)).mul (ih (s - a))
    · simp only [ite_eq_right h1]
      by_cases h2 : r + 1 = 1 ∧ 0 ≤ s ∧ s ≤ k
      · simp only [ite_eq_left h2]; exact continuous_const
      · simp only [ite_eq_right h2]; exact continuous_const

/-- For $1 \le r$, `V_q 1 r s k` equals `boundedWeakCount s r k` ($V_1(r, s, k) = C(s, r, k)$). -/
theorem V_q_one {r : ℕ} (hr : 1 ≤ r) (s : ℤ) (k : ℕ) :
    V_q 1 r s k = (boundedWeakCount s r k : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d generalizing s with
  | zero => rw [zero_add, V_q_one_r, boundedWeakCount_one_mid]; split_ifs <;> simp
  | succ d ih =>
    rw [V_q_rec, ite_eq_right (by omega : ¬ (d + 1 + 1 = 1 ∧ 0 ≤ s ∧ s ≤ k))]
    by_cases hcond : 1 < d + 1 + 1 ∧ 0 ≤ s ∧ s ≤ (d + 1 + 1 : ℕ) * k
    · rw [ite_eq_left hcond, Nat.add_sub_cancel, boundedWeakCount_succ_mid, Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [one_pow, one_mul, ih (s - a)]
    · rw [ite_eq_right hcond]
      rcases lt_or_ge s 0 with hs | hs
      · rw [boundedWeakCount_of_neg hs, Nat.cast_zero]
      · rw [boundedWeakCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- Left-hand classical limit of `V_q q r s k` as $q \to 1^-$ for $1 \le r$. -/
theorem tendsto_V_q_nhdsLT_one {r : ℕ} (hr : 1 ≤ r) (s : ℤ) (k : ℕ) :
    Tendsto (fun q : ℝ ↦ V_q q r s k) (𝓝[<] 1) (𝓝 (boundedWeakCount s r k : ℝ)) := by
  rw [← V_q_one hr s k]
  exact ((continuous_V_q r s k).tendsto 1).mono_left nhdsWithin_le_nhds

/-- For $1 \le k$, $1 \le r$, and $t \le r$, `U_q 1 k r s t` factors as
$\binom{r}{t} C(s - t k, r - t, k - 1)$, choosing the $t$ cells of size $k$ and filling the
remaining $r - t$ cells with parts at most $k - 1$. -/
theorem U_q_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (s : ℤ) {t : ℕ} (ht : t ≤ r) :
    U_q 1 k r s (t : ℤ) =
      (r.choose t : ℝ) * (boundedWeakCount (s - (t : ℤ) * k) (r - t) (k - 1) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d generalizing s t with
  | zero =>
    rw [zero_add, U_q_one_r]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, boundedWeakCount_one_mid]
      by_cases hs : 0 ≤ s ∧ s < k
      · rw [ite_eq_left (Or.inr ⟨hs.1, hs.2, trivial⟩), ite_eq_left ⟨hs.1, by omega⟩, Nat.cast_one]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_zero]
    · simp only [Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_self, boundedWeakCount_zero_mid]
      by_cases hs : s = k
      · rw [ite_eq_left (Or.inl ⟨hs, trivial⟩), ite_eq_left (sub_eq_zero.mpr hs), Nat.cast_one]
      · rw [ite_eq_right (by omega), ite_eq_right (sub_ne_zero.mpr hs), Nat.cast_zero]
  | succ d ih =>
    rw [U_q_rec, ite_eq_right (by omega :
      ¬ (d + 1 + 1 = 1 ∧ ((s = k ∧ (t : ℤ) = 1) ∨ (0 ≤ s ∧ s < k ∧ (t : ℤ) = 0))))]
    by_cases hcond :
        1 < d + 1 + 1 ∧ (t : ℤ) ≤ (d + 1 + 1 : ℕ) ∧ (t : ℤ) * k ≤ s ∧ s ≤ (d + 1 + 1 : ℕ) * k
    · rw [ite_eq_left hcond, Nat.add_sub_cancel]; simp only [one_pow, one_mul]
      rcases t with _ | t'
      · rw [Nat.cast_zero, zero_sub, U_q_of_neg _ _ _ (Or.inr (by omega)), add_zero,
          zero_mul, sub_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          show Finset.range k = Finset.range ((k - 1) + 1) by rw [Nat.sub_add_cancel hk],
          boundedWeakCount_succ_mid, Nat.cast_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simpa using ih (s - a) (Nat.zero_le (d + 1))
      · rcases eq_or_lt_of_le ht with heq | hlt
        · obtain rfl : t' = d + 1 := by omega
          have hsum_eq : s = ((d + 1 + 1 : ℕ) : ℤ) * k := by linarith [hcond.2.2.1, hcond.2.2.2]
          have hzero :
              ∑ a ∈ Finset.range k, U_q 1 k (d + 1) (s - a) ((d + 1 + 1 : ℕ) : ℤ) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              rw [U_q_rec, ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hzero, zero_add, show ((d + 1 + 1 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) by omega,
            ih (s - k) le_rfl, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul,
            Nat.choose_self, Nat.cast_one, one_mul]
          have h0 : s - (k : ℤ) - (d + 1 : ℕ) * (k : ℤ) = 0 := by push_cast at hsum_eq ⊢; linarith
          have h0' : s - (d + 1 + 1 : ℕ) * (k : ℤ) = 0 := by linarith [hsum_eq]
          rw [h0, h0', Nat.sub_self]
        · have ht'_le : t' + 1 ≤ d + 1 := by omega
          have hfirst :
              (∑ a ∈ Finset.range k, U_q 1 k (d + 1) (s - a) ((t' + 1 : ℕ) : ℤ)) =
                ((d + 1).choose (t' + 1) : ℝ) *
                  (boundedWeakCount (s - (t' + 1 : ℕ) * k) (d + 1 + 1 - (t' + 1)) (k - 1) : ℝ) := by
            have hstep : ∀ a ∈ Finset.range k,
                U_q 1 k (d + 1) (s - a) ((t' + 1 : ℕ) : ℤ) =
                  ((d + 1).choose (t' + 1) : ℝ) *
                    (boundedWeakCount (s - (t' + 1 : ℕ) * k - a) (d + 1 - (t' + 1)) (k - 1) : ℝ) :=
              fun a _ ↦ by
                rw [ih (s - a) ht'_le,
                  show s - (a : ℤ) - (t' + 1 : ℕ) * k = s - (t' + 1 : ℕ) * k - a by ring]
            rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]; congr 1
            rw [show d + 1 + 1 - (t' + 1) = (d + 1 - (t' + 1)) + 1 by omega,
              boundedWeakCount_succ_mid, show (k - 1) + 1 = k by omega, Nat.cast_sum]
          have hsecond :
              U_q 1 k (d + 1) (s - k) (((t' + 1 : ℕ) : ℤ) - 1) =
                ((d + 1).choose t' : ℝ) *
                  (boundedWeakCount (s - (t' + 1 : ℕ) * k) (d + 1 + 1 - (t' + 1)) (k - 1) : ℝ) := by
            rw [show ((t' + 1 : ℕ) : ℤ) - 1 = (t' : ℤ) by omega,
              ih (s - k) (by omega : t' ≤ d + 1),
              show s - (k : ℤ) - (t' : ℤ) * k = s - (t' + 1 : ℕ) * k by push_cast; ring,
              show d + 1 - t' = d + 1 + 1 - (t' + 1) by omega]
          rw [hfirst, hsecond, ← add_mul, ← Nat.cast_add, Nat.add_comm ((d + 1).choose _),
            ← Nat.choose_succ_succ (d + 1) t']
    · rw [ite_eq_right hcond]; symm
      rcases lt_or_ge s ((t : ℤ) * k) with hlt | hge
      · rw [boundedWeakCount_of_neg (by linarith : s - (t : ℤ) * k < 0), Nat.cast_zero, mul_zero]
      · have hs_gt : ((d + 1 + 1 : ℕ) : ℤ) * k < s := by
          by_contra hle; exact hcond ⟨by omega, by exact_mod_cast ht, hge, not_lt.mp hle⟩
        have hgt_rem : ((d + 1 + 1 - t : ℕ) : ℤ) * (k - 1 : ℕ) < s - (t : ℤ) * k := by
          have := Int.ofNat_sub ht
          have : ((k - 1 : ℕ) : ℤ) ≤ k := by omega
          have : (0 : ℤ) ≤ ((d + 1 + 1 - t : ℕ) : ℤ) := Nat.cast_nonneg _
          nlinarith
        rw [boundedWeakCount_eq_zero_of_gt hgt_rem, Nat.cast_zero, mul_zero]

/-- Left-hand classical limit of `U_q q k r s t` as $q \to 1^-$ for $1 \le k$, $1 \le r$, and
$t \le r$. -/
theorem tendsto_U_q_nhdsLT_one {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (s : ℤ) {t : ℕ} (ht : t ≤ r) :
    Tendsto (fun q : ℝ ↦ U_q q k r s (t : ℤ)) (𝓝[<] 1)
      (𝓝 ((r.choose t : ℝ) * (boundedWeakCount (s - (t : ℤ) * k) (r - t) (k - 1) : ℝ))) := by
  rw [← U_q_one hk hr s ht]
  exact ((continuous_U_q k r s (t : ℤ)).tendsto 1).mono_left nhdsWithin_le_nhds

/-- Non-degenerate intended-domain sanity check on compositions of $5$ into $3$ positive parts with
threshold $b = 3$ and cell sums $V_1(3, 4, 2)$ and $U_1^2(3, 4, 1)$. -/
theorem classicalCounts_benchmark_three_five :
    unrestrictedPosCount 3 5 = 6 ∧ boundedPosCount 3 3 5 = 3 ∧ exceedsPosCount 3 3 5 = 3 ∧
      V_q 1 3 4 2 = 6 ∧ U_q 1 2 3 4 1 = 3 := by
  have hS : (boundedPosCount 3 3 5 : ℤ) = 3 := by
    rw [boundedPosCount_eq_alternating_sum (by decide) (by decide) (by decide)]; decide
  have hR : (exceedsPosCount 3 3 5 : ℤ) = 3 := by
    rw [exceedsPosCount_eq_alternating_sum (by decide) (by decide) (by decide)]; decide
  have hC4 : (boundedWeakCount 4 3 2 : ℤ) = 6 := by
    rw [boundedWeakCount_eq_alternating_sum (by decide) (by decide)]; decide
  have hC2 : (boundedWeakCount 2 2 1 : ℤ) = 1 := by
    rw [boundedWeakCount_eq_alternating_sum (by decide) (by decide)]; decide
  refine ⟨?_, by exact_mod_cast hS, by exact_mod_cast hR, ?_, ?_⟩
  · rw [unrestrictedPosCount_eq_choose_of_le (by decide) (by decide)]; decide
  · rw [V_q_one (by decide) 4 2]
    have h6 : boundedWeakCount 4 3 2 = 6 := by exact_mod_cast hC4
    simp [h6]
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, U_q_one (by decide) (by decide) 4 (by decide)]
    have h1 : boundedWeakCount (4 - ((1 : ℕ) : ℤ) * (2 : ℕ)) (3 - 1) (2 - 1) = 1 := by
      simpa using hC2
    rw [h1]; norm_num

end Papers.arxiv_2206_13053
