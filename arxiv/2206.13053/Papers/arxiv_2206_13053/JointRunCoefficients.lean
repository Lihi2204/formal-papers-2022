module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.ClassicalCounts
public import Papers.arxiv_2206_13053.CoefficientDefs

/-!
# Joint Longest-Run $q$-Coefficient Recurrences and Classical Specializations

Proves the two-step recurrence relations, $q = 1$ composition-counting specializations, and
boundary-case counterexamples for all 16 joint longest-run bilinear $q$-coefficients
(`coeffMBar`..`coeffT`) in Sections 7.2–7.4 of Jungtaek Oh, *"Run and Frequency quotas for
$q$-binary trials"* (`arXiv:2206.13053v1`).

## Main declarations

* Section 7.2: `coeffMBar_rec`..`coeffN_rec`, `coeffMBar_counterexample_printed_lemma_7_1`,
  `coeffM_counterexample_printed_lemma_7_2`, `coeffMBar_one`..`coeffN_one`.
* Section 7.3: `coeffOBar_rec`..`coeffP_rec`, `coeffO_counterexample_printed_lemma_7_6`,
  `coeffP_counterexample_printed_lemma_7_8`, `coeffOBar_one`..`coeffP_one`.
* Section 7.4: `coeffQBar_rec`..`coeffT_rec`, `coeffQBar_counterexample_printed_lemma_7_9`,
  `coeffQ_counterexample_printed_lemma_7_10`, `coeffS_counterexample_printed_lemma_7_14`,
  `coeffQBar_one`..`coeffT_one`.

## Source correspondence

Staged source: `q-sooner_and_laterf_combine_2022-12-03.tex`
(`arXiv:2206.13053v1`): Section 7.2 (`\label{lemma:6.1}`–`\label{lemma:6.4}`, Remarks 35–38,
lines 7890–8440), Section 7.3 (`\label{lemma:6.5}`–`\label{lemma:6.8}`, Remarks 40–43,
lines 8736–9308), and Section 7.4 (`\label{lemma:6.9}`–`\label{lemma:6.16}`, Remarks 45–52,
lines 9604–10787).

## Formalization Notes

* In `\label{lemma:6.1}` (line 7934), `\label{lemma:6.2}` (line 8064), `\label{lemma:6.9}`
  (line 9643), and `\label{lemma:6.10}` (line 9810), the $(0, 1)$-type base case $s = 1$ prints $1$
  rather than $q^{u v}$ / $q^{m r}$.
* In `\label{lemma:6.6}` (line 8913) and `\label{lemma:6.14}` (line 10389), the base case $s = 1$
  prints $1$ whereas $S_{m, 0}^{k_1 - 1}$ and $S_{r, 0}^{k_2 - 1}$ are empty (`0`);
  `\label{lemma:6.14}` (lines 10384–10387) also prints $u - a, v - b$ for $m - a, r - b$.
* In `\label{lemma:6.8}` (line 9221), the second double sum prints $b \in [k_2, r - (s - 1)]$ and
  $a \in [1, k_1 - 1]$ instead of $b \in [1, k_2 - 1]$ and $a \in [k_1, m - (s - 1)]$ (line 9248).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

/-! ### Reusable Two-Step Recurrence and Classical Specialization Helpers -/

private lemma qsum_eq_zero_of_not_nonempty (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    {X Y : Finset (List ℕ)} {P : Prop} (himp : X.Nonempty → Y.Nonempty → P) (hnot : ¬ P) :
    runPairQSum q expFn X Y = 0 := by
  by_cases hX : X.Nonempty
  · rw [Finset.not_nonempty_iff_eq_empty.mp (fun hY ↦ hnot (himp hX hY)), runPairQSum_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, runPairQSum_empty_left]

private lemma rec_three_qsum {q : ℝ} {expFn : List ℕ → List ℕ → ℕ}
    {X Y : ℕ → Finset (List ℕ)} {G : Prop} [Decidable G] {C : ℕ → ℝ}
    {P₂ : ℕ → Prop} [DecidablePred P₂] {E₂ : ℕ → ℝ} {P₁ : Prop} [Decidable P₁] {E₁ : ℝ}
    (hdef : ∀ s, C s = if 1 ≤ s ∧ G then runPairQSum q expFn (X s) (Y s) else 0) (hG : G)
    (h1 : runPairQSum q expFn (X 1) (Y 1) = if P₁ then E₁ else 0)
    (hstep : ∀ ℓ : ℕ, runPairQSum q expFn (X (ℓ + 2)) (Y (ℓ + 2)) = E₂ (ℓ + 2))
    (hdom : ∀ ℓ : ℕ, (X (ℓ + 2)).Nonempty → (Y (ℓ + 2)).Nonempty → P₂ (ℓ + 2)) :
    ∀ s : ℕ, C s = if 1 < s ∧ P₂ s then E₂ s else if s = 1 ∧ P₁ then E₁ else 0 := by
  rintro (_ | _ | ℓ)
  · rw [hdef 0]; simp
  · rw [hdef 1, ite_eq_left ⟨le_rfl, hG⟩, h1]; simp
  · rw [hdef (ℓ + 2), ite_eq_left ⟨by omega, hG⟩]
    simp only [show 1 < ℓ + 2 by omega, true_and, show ℓ + 2 ≠ 1 by omega, false_and, ↓reduceIte]
    by_cases hp : P₂ (ℓ + 2)
    · rw [ite_eq_left hp, hstep ℓ]
    · rw [ite_eq_right hp]; exact qsum_eq_zero_of_not_nonempty q expFn (hdom ℓ) hp

private lemma rec_two_qsum {q : ℝ} {expFn : List ℕ → List ℕ → ℕ}
    {X Y : ℕ → Finset (List ℕ)} {G : Prop} [Decidable G] {C : ℕ → ℝ}
    {P₂ : ℕ → Prop} [DecidablePred P₂] {E₂ : ℕ → ℝ}
    (hdef : ∀ s, C s = if 1 ≤ s ∧ G then runPairQSum q expFn (X s) (Y s) else 0) (hG : G)
    (h1 : runPairQSum q expFn (X 1) (Y 1) = 0)
    (hstep : ∀ ℓ : ℕ, runPairQSum q expFn (X (ℓ + 2)) (Y (ℓ + 2)) = E₂ (ℓ + 2))
    (hdom : ∀ ℓ : ℕ, (X (ℓ + 2)).Nonempty → (Y (ℓ + 2)).Nonempty → P₂ (ℓ + 2)) :
    ∀ s : ℕ, C s = if 1 < s ∧ P₂ s then E₂ s else 0 := fun s ↦ by
  simpa using rec_three_qsum (P₁ := False) (E₁ := 0) hdef hG (by simpa using h1) hstep hdom s

private lemma rec_three_uncond {q : ℝ} {expFn : List ℕ → List ℕ → ℕ}
    {X Y : ℕ → Finset (List ℕ)} {C : ℕ → ℝ}
    {P₂ : ℕ → Prop} [DecidablePred P₂] {E₂ : ℕ → ℝ} {P₁ : Prop} [Decidable P₁] {E₁ : ℝ}
    (hdef : ∀ s, C s = if 1 ≤ s then runPairQSum q expFn (X s) (Y s) else 0)
    (h1 : runPairQSum q expFn (X 1) (Y 1) = if P₁ then E₁ else 0)
    (hstep : ∀ ℓ : ℕ, runPairQSum q expFn (X (ℓ + 2)) (Y (ℓ + 2)) = E₂ (ℓ + 2))
    (hdom : ∀ ℓ : ℕ, (X (ℓ + 2)).Nonempty → (Y (ℓ + 2)).Nonempty → P₂ (ℓ + 2)) :
    ∀ s : ℕ, C s = if 1 < s ∧ P₂ s then E₂ s else if s = 1 ∧ P₁ then E₁ else 0 :=
  rec_three_qsum (G := True) (fun s ↦ by rw [hdef s]; simp) trivial h1 hstep hdom

private lemma bounded_nonempty_bounds {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {m : ℤ}
    (h : (boundedPosCompositionsInt n m k).Nonempty) :
    (n : ℤ) ≤ m ∧ m ≤ (n : ℤ) * ((k : ℤ) - 1) := by
  rwa [boundedPosCompositionsInt_nonempty_iff, Nat.cast_sub hk, Nat.cast_one] at h

private lemma pos_succ_nonempty_bound {n : ℕ} {m : ℤ}
    (h : (posCompositionsOfLengthInt (n + 1) m).Nonempty) : ((n + 1 : ℕ) : ℤ) ≤ m :=
  ((posCompositionsOfLengthInt_nonempty_iff (n + 1) m).mp h).resolve_left (by simp) |>.2

private lemma pos_succ_two_bound {ℓ : ℕ} {u : ℤ}
    (h : (posCompositionsOfLengthInt (ℓ + 1) u).Nonempty) : ((ℓ + 2 : ℕ) : ℤ) - 1 ≤ u := by
  have := pos_succ_nonempty_bound h; omega

private lemma exceeds_succ_one_bound {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ} {r : ℤ}
    (h : (exceedsCompositionsInt r (ℓ + 2) (k - 1)).Nonempty) :
    ((ℓ + 2 : ℕ) : ℤ) - 1 + k ≤ r := by
  have := (exceedsCompositionsInt_nonempty_iff r (ℓ + 2) (k - 1)).mp h
  have := Nat.cast_sub (R := ℤ) hk; omega

private lemma exceeds_succ_two_bound {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ} {r : ℤ}
    (h : (exceedsCompositionsInt r (ℓ + 1) (k - 1)).Nonempty) :
    ((ℓ + 2 : ℕ) : ℤ) - 2 + k ≤ r := by
  have := (exceedsCompositionsInt_nonempty_iff r (ℓ + 1) (k - 1)).mp h
  have := Nat.cast_sub (R := ℤ) hk; omega

private lemma qsum_ite_singleton (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    (PX PY : Prop) [Decidable PX] [Decidable PY] (x₀ y₀ : List ℕ) :
    runPairQSum q expFn (if PX then {x₀} else ∅) (if PY then {y₀} else ∅) =
      if PX ∧ PY then q ^ expFn x₀ y₀ else 0 := by split_ifs <;> simp_all

private lemma bounded_one_eq_ite (m : ℤ) (k : ℕ) :
    boundedPosCompositionsInt 1 m k = if 1 ≤ m ∧ m ≤ (k : ℤ) - 1 then {[m.toNat]} else ∅ := by
  rw [boundedPosCompositionsInt_one_left]; exact if_congr (and_congr_right fun _ ↦ by omega) rfl rfl

private lemma exceeds_one_eq_ite {k : ℕ} (hk : 1 ≤ k) (r : ℤ) :
    exceedsCompositionsInt r 1 (k - 1) = if (k : ℤ) ≤ r then {[r.toNat]} else ∅ := by
  rw [exceedsCompositionsInt_one_mid]; have := Nat.cast_sub (R := ℤ) hk
  exact if_congr (by omega) rfl rfl

private lemma sub_succ_one (ℓ : ℕ) (v : ℤ) :
    (v - ((ℓ + 2 : ℕ) - 1)).toNat = (v - (ℓ + 1 : ℕ)).toNat := by congr 1; push_cast; ring

private lemma sub_succ_two (ℓ : ℕ) (v : ℤ) :
    (v - ((ℓ + 2 : ℕ) - 2)).toNat = (v - (ℓ : ℕ)).toNat := by congr 1; push_cast; ring

private lemma one_exceeds_raw (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂)
    (ℓ_x ℓ_y : ℕ) (m r : ℤ) (X : Finset (List ℕ)) (A : Finset ℕ) (U : ℕ → Finset (List ℕ))
    (w : ℕ → ℕ → ℝ)
    (hX : runPairQSum q expFn X (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)) =
      ∑ a ∈ A, runPairStepX q expFn a (U a) (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)))
    (hU : ∀ a, U a ⊆ posCompositionsOfLengthInt ℓ_x (m - a))
    (hY : ∀ (a : ℕ) (W : Finset (List ℕ)), W ⊆ posCompositionsOfLengthInt ℓ_x (m - a) →
      runPairStepX q expFn a W (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)) =
        (∑ b ∈ Finset.Icc 1 (k₂ - 1),
          w a b * runPairQSum q expFn W (exceedsCompositionsInt (r - b) ℓ_y (k₂ - 1))) +
        (∑ b ∈ Finset.Icc (k₂ - 1 + 1) (r - (ℓ_y : ℕ)).toNat,
          w a b * runPairQSum q expFn W (posCompositionsOfLengthInt ℓ_y (r - b)))) :
    runPairQSum q expFn X (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)) =
      (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ A,
        w a b * runPairQSum q expFn (U a) (exceedsCompositionsInt (r - b) ℓ_y (k₂ - 1))) +
      (∑ b ∈ Finset.Icc k₂ (r - (ℓ_y : ℕ)).toNat, ∑ a ∈ A,
        w a b * runPairQSum q expFn (U a) (posCompositionsOfLengthInt ℓ_y (r - b))) := by
  rw [hX, Finset.sum_congr rfl fun a _ ↦ hY a (U a) (hU a), Nat.sub_add_cancel hk₂,
    Finset.sum_add_distrib, Finset.sum_comm (s := A), Finset.sum_comm (s := A)]

private lemma exceeds_one_raw (q : ℝ) (expFn : List ℕ → List ℕ → ℕ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁)
    (ℓ_x : ℕ) (m : ℤ) (Y : Finset (List ℕ)) (B : Finset ℕ) (V : ℕ → Finset (List ℕ))
    (w : ℕ → ℕ → ℝ)
    (hY : ∀ (a : ℕ) (W : Finset (List ℕ)), W ⊆ posCompositionsOfLengthInt ℓ_x (m - a) →
      runPairStepX q expFn a W Y = ∑ b ∈ B, w a b * runPairQSum q expFn W (V b)) :
    runPairQSum q expFn (exceedsCompositionsInt m (ℓ_x + 1) (k₁ - 1)) Y =
      (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ B,
        w a b * runPairQSum q expFn (exceedsCompositionsInt (m - a) ℓ_x (k₁ - 1)) (V b)) +
      (∑ a ∈ Finset.Icc k₁ (m - (ℓ_x : ℕ)).toNat, ∑ b ∈ B,
        w a b * runPairQSum q expFn (posCompositionsOfLengthInt ℓ_x (m - a)) (V b)) := by
  rw [runPairQSum_exceeds_left, Nat.sub_add_cancel hk₁,
    Finset.sum_congr rfl fun a _ ↦ hY a _ (exceedsCompositionsInt_subset_pos _ _ _),
    Finset.sum_congr rfl fun a _ ↦ hY a _ Finset.Subset.rfl]

private lemma exceeds_exceeds_raw (q : ℝ) (expFn : List ℕ → List ℕ → ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (ℓ_x ℓ_y : ℕ) (m r : ℤ) (w : ℕ → ℕ → ℝ)
    (hY : ∀ (a : ℕ) (W : Finset (List ℕ)), W ⊆ posCompositionsOfLengthInt ℓ_x (m - a) →
      runPairStepX q expFn a W (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)) =
        (∑ b ∈ Finset.Icc 1 (k₂ - 1),
          w a b * runPairQSum q expFn W (exceedsCompositionsInt (r - b) ℓ_y (k₂ - 1))) +
        (∑ b ∈ Finset.Icc (k₂ - 1 + 1) (r - (ℓ_y : ℕ)).toNat,
          w a b * runPairQSum q expFn W (posCompositionsOfLengthInt ℓ_y (r - b)))) :
    runPairQSum q expFn (exceedsCompositionsInt m (ℓ_x + 1) (k₁ - 1))
        (exceedsCompositionsInt r (ℓ_y + 1) (k₂ - 1)) =
      (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
        w a b * runPairQSum q expFn (exceedsCompositionsInt (m - a) ℓ_x (k₁ - 1))
          (exceedsCompositionsInt (r - b) ℓ_y (k₂ - 1))) +
      (∑ b ∈ Finset.Icc k₂ (r - (ℓ_y : ℕ)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
        w a b * runPairQSum q expFn (exceedsCompositionsInt (m - a) ℓ_x (k₁ - 1))
          (posCompositionsOfLengthInt ℓ_y (r - b))) +
      (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (ℓ_x : ℕ)).toNat,
        w a b * runPairQSum q expFn (posCompositionsOfLengthInt ℓ_x (m - a))
          (exceedsCompositionsInt (r - b) ℓ_y (k₂ - 1))) +
      (∑ b ∈ Finset.Icc k₂ (r - (ℓ_y : ℕ)).toNat, ∑ a ∈ Finset.Icc k₁ (m - (ℓ_x : ℕ)).toNat,
        w a b * runPairQSum q expFn (posCompositionsOfLengthInt ℓ_x (m - a))
          (posCompositionsOfLengthInt ℓ_y (r - b))) := by
  rw [runPairQSum_exceeds_left, Nat.sub_add_cancel hk₁,
    Finset.sum_congr rfl fun a _ ↦ hY a _ (exceedsCompositionsInt_subset_pos _ _ _),
    Finset.sum_congr rfl fun a _ ↦ hY a _ Finset.Subset.rfl, Nat.sub_add_cancel hk₂,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.Icc 1 (k₁ - 1)), Finset.sum_comm (s := Finset.Icc 1 (k₁ - 1)),
    Finset.sum_comm (s := Finset.Icc k₁ _), Finset.sum_comm (s := Finset.Icc k₁ _)]
  ring

private lemma qsum_one_of_pos {s : ℕ} (hs : 1 ≤ s) (expFn : List ℕ → List ℕ → ℕ)
    (X Y : Finset (List ℕ)) :
    (if 1 ≤ s then runPairQSum 1 expFn X Y else 0) = (#X : ℝ) * (#Y : ℝ) := by
  rw [ite_eq_left hs, runPairQSum_one]

private lemma qsum_one_exceeds_left {s : ℕ} (hs : 1 ≤ s) (k a : ℕ) (c : ℤ)
    (expFn : List ℕ → List ℕ → ℕ) (Y : Finset (List ℕ)) :
    (if 1 ≤ s ∧ 1 ≤ k then runPairQSum 1 expFn (exceedsCompositionsInt c a (k - 1)) Y else 0) =
      (exceedsPosCount a k c : ℝ) * (#Y : ℝ) := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left ⟨hs, hk⟩, runPairQSum_one, card_exceedsCompositionsInt hk]
  · simp [hk, exceedsPosCount_def]

private lemma qsum_one_exceeds_right {s : ℕ} (hs : 1 ≤ s) (k a : ℕ) (c : ℤ)
    (expFn : List ℕ → List ℕ → ℕ) (X : Finset (List ℕ)) :
    (if 1 ≤ s ∧ 1 ≤ k then runPairQSum 1 expFn X (exceedsCompositionsInt c a (k - 1)) else 0) =
      (#X : ℝ) * (exceedsPosCount a k c : ℝ) := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left ⟨hs, hk⟩, runPairQSum_one, card_exceedsCompositionsInt hk]
  · simp [hk, exceedsPosCount_def]

private lemma qsum_one_exceeds_both {s : ℕ} (hs : 1 ≤ s) (k₁ k₂ a₁ a₂ : ℕ) (c₁ c₂ : ℤ)
    (expFn : List ℕ → List ℕ → ℕ) :
    (if 1 ≤ s ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ then
       runPairQSum 1 expFn (exceedsCompositionsInt c₁ a₁ (k₁ - 1))
         (exceedsCompositionsInt c₂ a₂ (k₂ - 1))
     else 0) = (exceedsPosCount a₁ k₁ c₁ : ℝ) * (exceedsPosCount a₂ k₂ c₂ : ℝ) := by
  by_cases hk₁ : 1 ≤ k₁ <;> by_cases hk₂ : 1 ≤ k₂
  · rw [ite_eq_left ⟨hs, hk₁, hk₂⟩, runPairQSum_one,
      card_exceedsCompositionsInt hk₁, card_exceedsCompositionsInt hk₂]
  all_goals simp [hk₁, hk₂, exceedsPosCount_def]

private lemma and3_of_and {A B C : Prop} (h : A ∧ B) (hc : C) : A ∧ B ∧ C := ⟨h.1, h.2, hc⟩

private lemma qsum_one_bp {s : ℕ} (hs : 1 ≤ s) (k a b : ℕ) (u v : ℤ)
    (expFn : List ℕ → List ℕ → ℕ) :
    (if 1 ≤ s then
       runPairQSum 1 expFn (boundedPosCompositionsInt a u k) (posCompositionsOfLengthInt b v)
     else 0) = (boundedPosCount a k u : ℝ) * (unrestrictedPosCount b v : ℝ) := by
  rw [qsum_one_of_pos hs, card_boundedPosCompositionsInt, card_posCompositionsOfLengthInt]

private lemma qsum_one_pb {s : ℕ} (hs : 1 ≤ s) (a k b : ℕ) (u v : ℤ)
    (expFn : List ℕ → List ℕ → ℕ) :
    (if 1 ≤ s then
       runPairQSum 1 expFn (posCompositionsOfLengthInt a u) (boundedPosCompositionsInt b v k)
     else 0) = (unrestrictedPosCount a u : ℝ) * (boundedPosCount b k v : ℝ) := by
  rw [qsum_one_of_pos hs, card_posCompositionsOfLengthInt, card_boundedPosCompositionsInt]

/-! ### Section 7.2: Recurrences, Counterexamples, and $q = 1$ Counts (`coeffMBar`..`coeffN`) -/

/-- Two-step recurrence for $\overline{M}_{q, 0, 0}^{k_1, \infty}(u, v, s)$ (`1 ≤ k₁`), with $s = 1$
base value $q^{u v}$. -/
theorem coeffMBar_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (u v : ℤ) (s : ℕ) :
    coeffMBar q k₁ u v s =
      if 1 < s ∧ (s : ℤ) ≤ u ∧ u ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ (s : ℤ) ≤ v then
        ∑ b ∈ Finset.Icc 1 (v - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (v * (a : ℤ)) * coeffMBar q k₁ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ 1 ≤ u ∧ u ≤ (k₁ : ℤ) - 1 ∧ 1 ≤ v then q ^ (u.toNat * v.toNat) else 0 := by
  revert s; refine rec_three_uncond (coeffMBar_def q k₁ u v) ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    and3_of_and (bounded_nonempty_bounds hk₁ hX) (pos_succ_nonempty_bound hY)
  · rw [bounded_one_eq_ite, posCompositionsOfLengthInt_one_left, qsum_ite_singleton]
    simp [Nat.mul_comm, and_assoc]
  · rw [sub_succ_one, runPairQSum_bounded_left, Finset.sum_congr rfl fun a _ ↦
        runPairStepX_exp01_pos q (boundedPosCompositionsInt_subset_pos _ _ _) a v, Finset.sum_comm]
    simp only [show ℓ + 2 - 1 = ℓ + 1 from rfl, coeffMBar_def, Nat.le_add_left, ↓reduceIte]

/-- Two-step recurrence for $M_{q, 0, k_2}^{k_1, \infty}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`), with
$s = 1$ base value $q^{m r}$. -/
theorem coeffM_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffM q k₁ k₂ m r s =
      if 1 < s ∧ (s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ ((s : ℤ) - 1) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffM q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffMBar q k₁ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ 1 ≤ m ∧ m ≤ (k₁ : ℤ) - 1 ∧ (k₂ : ℤ) ≤ r then q ^ (m.toNat * r.toNat)
      else 0 := by
  revert s; refine rec_three_qsum (coeffM_def q k₁ k₂ m r) hk₂ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    and3_of_and (bounded_nonempty_bounds hk₁ hX) (exceeds_succ_one_bound hk₂ hY)
  · rw [bounded_one_eq_ite, exceeds_one_eq_ite hk₂, qsum_ite_singleton]
    simp [Nat.mul_comm, and_assoc]
  · rw [sub_succ_one, one_exceeds_raw q exp01 hk₂ (ℓ + 1) (ℓ + 1) m r _ _ _ _
      (runPairQSum_bounded_left q exp01 (ℓ + 1) m k₁ _)
      (fun _ ↦ boundedPosCompositionsInt_subset_pos _ _ _)
      (fun a _ hW ↦ runPairStepX_exp01_exceeds q hW a r (k₂ - 1))]
    simp only [show ℓ + 2 - 1 = ℓ + 1 from rfl, coeffM_def, coeffMBar_def, Nat.le_add_left, hk₂,
      and_self, ↓reduceIte]

/-- Two-step recurrence for $\overline{N}_{q, 0, 0}^{k_1, \infty}(u, v, s)$ (`1 ≤ k₁`). -/
theorem coeffNBar_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (u v : ℤ) (s : ℕ) :
    coeffNBar q k₁ u v s =
      if 1 < s ∧ (s : ℤ) ≤ u ∧ u ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ (s : ℤ) - 1 ≤ v then
        ∑ b ∈ Finset.Icc 1 (v - (s - 2)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (v * (a : ℤ)) * coeffNBar q k₁ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ 1 ≤ u ∧ u ≤ (k₁ : ℤ) - 1 ∧ v = 0 then 1 else 0 := by
  revert s; refine rec_three_uncond (coeffNBar_def q k₁ u v) ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    and3_of_and (bounded_nonempty_bounds hk₁ hX) (pos_succ_two_bound hY)
  · rw [bounded_one_eq_ite, posCompositionsOfLengthInt_zero_left, qsum_ite_singleton]
    simp [and_assoc]
  · rw [sub_succ_two, show ℓ + 2 - 1 = ℓ + 1 from rfl, runPairQSum_bounded_left,
      Finset.sum_congr rfl fun a _ ↦
        runPairStepX_exp11_pos q (boundedPosCompositionsInt_subset_pos _ _ _) a v, Finset.sum_comm]
    simp only [coeffNBar_def, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]

/-- Two-step recurrence for $N_{q, 0, k_2}^{k_1, \infty}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`). -/
theorem coeffN_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffN q k₁ k₂ m r s =
      if 1 < s ∧ (s : ℤ) ≤ m ∧ m ≤ (s : ℤ) * ((k₁ : ℤ) - 1) ∧ ((s : ℤ) - 2) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffN q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 2)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffNBar q k₁ (m - a) (r - b) (s - 1))
      else 0 := by
  revert s; refine rec_two_qsum (coeffN_def q k₁ k₂ m r) hk₂ (by simp) (fun ℓ ↦ ?_) fun _ hX hY ↦
    and3_of_and (bounded_nonempty_bounds hk₁ hX) (exceeds_succ_two_bound hk₂ hY)
  rw [sub_succ_two, show ℓ + 2 - 1 = ℓ + 1 from rfl,
    one_exceeds_raw q exp11 hk₂ (ℓ + 1) ℓ m r _ _ _ _
      (runPairQSum_bounded_left q exp11 (ℓ + 1) m k₁ _)
      (fun _ ↦ boundedPosCompositionsInt_subset_pos _ _ _)
      (fun a _ hW ↦ runPairStepX_exp11_exceeds q hW a r (k₂ - 1))]
  simp only [coeffN_def, coeffNBar_def, Nat.le_add_left, hk₂, and_self, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Counterexample to the printed $s = 1$ value $1$ for $\overline{M}_{q, 0, 0}^{k_1, \infty}$. -/
theorem coeffMBar_counterexample_printed_lemma_7_1 :
    coeffMBar (1 / 2) 2 1 1 1 = 1 / 2 ∧ coeffMBar (1 / 2) 2 1 1 1 ≠ 1 := by
  rw [coeffMBar_rec _ (by decide)]; norm_num

/-- Counterexample to the printed $s = 1$ value $1$ for $M_{q, 0, k_2}^{k_1, \infty}$. -/
theorem coeffM_counterexample_printed_lemma_7_2 :
    coeffM (1 / 2) 2 1 1 1 1 = 1 / 2 ∧ coeffM (1 / 2) 2 1 1 1 1 ≠ 1 := by
  rw [coeffM_rec _ (by decide) (by decide)]; norm_num

/-- Classical $q = 1$ specialization of `coeffMBar` (`1 ≤ s`). -/
theorem coeffMBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffMBar 1 k₁ u v s = (boundedPosCount s k₁ u : ℝ) * (unrestrictedPosCount s v : ℝ) :=
  (coeffMBar_def ..).trans (qsum_one_bp hs ..)
/-- Classical $q = 1$ specialization of `coeffM` (`1 ≤ s`). -/
theorem coeffM_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffM 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) := by
  rw [coeffM_def, qsum_one_exceeds_right hs, card_boundedPosCompositionsInt]
/-- Classical $q = 1$ specialization of `coeffNBar` (`1 ≤ s`). -/
theorem coeffNBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffNBar 1 k₁ u v s =
      (boundedPosCount s k₁ u : ℝ) * (unrestrictedPosCount (s - 1) v : ℝ) :=
  (coeffNBar_def ..).trans (qsum_one_bp hs ..)
/-- Classical $q = 1$ specialization of `coeffN` (`1 ≤ s`). -/
theorem coeffN_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffN 1 k₁ k₂ m r s = (boundedPosCount s k₁ m : ℝ) * (exceedsPosCount (s - 1) k₂ r : ℝ) := by
  rw [coeffN_def, qsum_one_exceeds_right hs, card_boundedPosCompositionsInt]

/-! ### Section 7.3: Recurrences, Counterexamples, and $q = 1$ Counts (`coeffOBar`..`coeffP`) -/

/-- Two-step recurrence for $\overline{O}_{q, 0, 0}^{\infty, k_2}(u, v, s)$ (`1 ≤ k₂`). -/
theorem coeffOBar_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (u v : ℤ) (s : ℕ) :
    coeffOBar q k₂ u v s =
      if 1 < s ∧ (s : ℤ) - 1 ≤ u ∧ (s : ℤ) ≤ v ∧ v ≤ (s : ℤ) * ((k₂ : ℤ) - 1) then
        ∑ a ∈ Finset.Icc 1 (u - (s - 2)).toNat, ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (v - b)) * coeffOBar q k₂ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ u = 0 ∧ 1 ≤ v ∧ v ≤ (k₂ : ℤ) - 1 then 1 else 0 := by
  revert s; refine rec_three_uncond (coeffOBar_def q k₂ u v) ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨pos_succ_two_bound hX, bounded_nonempty_bounds hk₂ hY⟩
  · rw [posCompositionsOfLengthInt_zero_left, bounded_one_eq_ite, qsum_ite_singleton]; simp
  · rw [sub_succ_two, show ℓ + 2 - 1 = ℓ + 1 from rfl, runPairQSum_pos_left,
      Finset.sum_congr rfl fun a _ ↦ runPairStepX_exp00_bounded q Finset.Subset.rfl a v k₂]
    simp only [coeffOBar_def, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]

/-- Two-step recurrence for $O_{q, k_1, 0}^{\infty, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`), vanishing
at $s = 1$. -/
theorem coeffO_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffO q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 2) + k₁ ≤ m ∧ (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1) then
        (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffO q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ a ∈ Finset.Icc k₁ (m - (s - 2)).toNat, ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffOBar q k₂ (m - a) (r - b) (s - 1))
      else 0 := by
  revert s; refine rec_two_qsum (coeffO_def q k₁ k₂ m r) hk₁ (by simp) (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_two_bound hk₁ hX, bounded_nonempty_bounds hk₂ hY⟩
  rw [sub_succ_two, show ℓ + 2 - 1 = ℓ + 1 from rfl,
    exceeds_one_raw q exp00 hk₁ ℓ m _ (Finset.Icc 1 (k₂ - 1))
      (fun b ↦ boundedPosCompositionsInt (ℓ + 1) (r - b) k₂) (fun a b ↦ q ^ ((a : ℤ) * (r - b)))
      (fun a _ hW ↦ runPairStepX_exp00_bounded q hW a r k₂)]
  simp only [coeffO_def, coeffOBar_def, Nat.le_add_left, hk₁, and_self, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Two-step recurrence for $\overline{P}_{q, 0, 0}^{\infty, k_2}(u, v, s)$ (`1 ≤ k₂`). -/
theorem coeffPBar_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (u v : ℤ) (s : ℕ) :
    coeffPBar q k₂ u v s =
      if 1 < s ∧ (s : ℤ) ≤ u ∧ (s : ℤ) ≤ v ∧ v ≤ (s : ℤ) * ((k₂ : ℤ) - 1) then
        ∑ a ∈ Finset.Icc 1 (u - (s - 1)).toNat, ∑ b ∈ Finset.Icc 1 (k₂ - 1),
          q ^ ((a : ℤ) * (v - b)) * coeffPBar q k₂ (u - a) (v - b) (s - 1)
      else if s = 1 ∧ 1 ≤ u ∧ 1 ≤ v ∧ v ≤ (k₂ : ℤ) - 1 then 1 else 0 := by
  revert s; refine rec_three_uncond (coeffPBar_def q k₂ u v) ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨pos_succ_nonempty_bound hX, bounded_nonempty_bounds hk₂ hY⟩
  · rw [posCompositionsOfLengthInt_one_left, bounded_one_eq_ite, qsum_ite_singleton]; simp
  · rw [sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl, runPairQSum_pos_left,
      Finset.sum_congr rfl fun a _ ↦ runPairStepX_exp10_bounded q Finset.Subset.rfl a v k₂]
    simp only [coeffPBar_def, Nat.le_add_left, ↓reduceIte]

/-- Two-step recurrence for $P_{q, k_1, 0}^{\infty, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`), with the
second double sum over `b ∈ Finset.Icc 1 (k₂ - 1)` and `a ∈ Finset.Icc k₁ (m - (s - 1)).toNat`. -/
theorem coeffP_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffP q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ m ∧ (s : ℤ) ≤ r ∧ r ≤ (s : ℤ) * ((k₂ : ℤ) - 1) then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffP q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffPBar q k₂ (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (k₁ : ℤ) ≤ m ∧ 1 ≤ r ∧ r ≤ (k₂ : ℤ) - 1 then 1 else 0 := by
  revert s; refine rec_three_qsum (coeffP_def q k₁ k₂ m r) hk₁ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_one_bound hk₁ hX, bounded_nonempty_bounds hk₂ hY⟩
  · rw [exceeds_one_eq_ite hk₁, bounded_one_eq_ite, qsum_ite_singleton]; simp
  · rw [sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      exceeds_one_raw q exp10 hk₁ (ℓ + 1) m _ (Finset.Icc 1 (k₂ - 1))
        (fun b ↦ boundedPosCompositionsInt (ℓ + 1) (r - b) k₂) (fun a b ↦ q ^ ((a : ℤ) * (r - b)))
        (fun a _ hW ↦ runPairStepX_exp10_bounded q hW a r k₂),
      Finset.sum_comm (s := Finset.Icc 1 (k₁ - 1)), Finset.sum_comm (s := Finset.Icc k₁ _)]
    simp only [coeffP_def, coeffPBar_def, Nat.le_add_left, hk₁, and_self, ↓reduceIte]

/-- Counterexample to the printed $s = 1$ value $1$ for $O_{q, k_1, 0}^{\infty, k_2}$. -/
theorem coeffO_counterexample_printed_lemma_7_6 :
    coeffO (1 / 2) 1 2 0 1 1 = 0 ∧ coeffO (1 / 2) 1 2 0 1 1 ≠ 1 := by
  rw [coeffO_rec _ (by decide) (by decide)]; norm_num

/-- Counterexample to the printed summation bounds for $P_{q, k_1, 0}^{\infty, k_2}$ at $k_1 = 1$,
$k_2 = m = r = s = 2$: `coeffP` equals $1 / 2$ whereas the printed double sum vanishes. -/
theorem coeffP_counterexample_printed_lemma_7_8 :
    coeffP (1 / 2) 1 2 2 2 2 = 1 / 2 ∧
      (∑ b ∈ Finset.Icc 1 (2 - 1), ∑ a ∈ Finset.Icc 1 (1 - 1),
          (1 / 2 : ℝ) ^ ((a : ℤ) * (2 - b)) * coeffP (1 / 2) 1 2 (2 - a) (2 - b) (2 - 1)) +
        (∑ b ∈ Finset.Icc 2 (2 - (2 - 1)), ∑ a ∈ Finset.Icc 1 (1 - 1),
          (1 / 2 : ℝ) ^ ((a : ℤ) * (2 - b)) * coeffPBar (1 / 2) 2 (2 - a) (2 - b) (2 - 1)) = 0 ∧
      coeffP (1 / 2) 1 2 2 2 2 ≠ 0 := by
  have hp : coeffP (1 / 2) 1 2 2 2 2 = 1 / 2 := by
    rw [coeffP_rec _ (by decide) (by decide), ite_eq_left (by decide)]
    simp [coeffPBar_rec _ (by decide : 1 ≤ 2)]
  refine ⟨hp, by simp, by rw [hp]; norm_num⟩

/-- Classical $q = 1$ specialization of `coeffOBar` (`1 ≤ s`). -/
theorem coeffOBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffOBar 1 k₂ u v s =
      (unrestrictedPosCount (s - 1) u : ℝ) * (boundedPosCount s k₂ v : ℝ) :=
  (coeffOBar_def ..).trans (qsum_one_pb hs ..)
/-- Classical $q = 1$ specialization of `coeffO` (`1 ≤ s`). -/
theorem coeffO_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffO 1 k₁ k₂ m r s = (exceedsPosCount (s - 1) k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) := by
  rw [coeffO_def, qsum_one_exceeds_left hs, card_boundedPosCompositionsInt]
/-- Classical $q = 1$ specialization of `coeffPBar` (`1 ≤ s`). -/
theorem coeffPBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffPBar 1 k₂ u v s = (unrestrictedPosCount s u : ℝ) * (boundedPosCount s k₂ v : ℝ) :=
  (coeffPBar_def ..).trans (qsum_one_pb hs ..)
/-- Classical $q = 1$ specialization of `coeffP` (`1 ≤ s`). -/
theorem coeffP_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffP 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (boundedPosCount s k₂ r : ℝ) := by
  rw [coeffP_def, qsum_one_exceeds_left hs, card_boundedPosCompositionsInt]

/-! ### Section 7.4: Recurrences, Counterexamples, and $q = 1$ Counts (`coeffQBar`..`coeffT`) -/

/-- Two-step recurrence for $\overline{Q}_{q, k_1, 0}(u, v, s)$ (`1 ≤ k₁`), calling `coeffJBar`
with $s = 1$ base value $q^{u v}$. -/
theorem coeffQBar_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (u v : ℤ) (s : ℕ) :
    coeffQBar q k₁ u v s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ u ∧ (s : ℤ) ≤ v then
        (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (v - (s - 1)).toNat,
          q ^ (v * (a : ℤ)) * coeffQBar q k₁ (u - a) (v - b) (s - 1)) +
        (∑ a ∈ Finset.Icc k₁ (u - (s - 1)).toNat, ∑ b ∈ Finset.Icc 1 (v - (s - 1)).toNat,
          q ^ (v * (a : ℤ)) * coeffJBar q (u - a) (v - b) (s - 1))
      else if s = 1 ∧ (k₁ : ℤ) ≤ u ∧ 1 ≤ v then q ^ (u.toNat * v.toNat) else 0 := by
  revert s; refine rec_three_qsum (coeffQBar_def q k₁ u v) hk₁ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_one_bound hk₁ hX, pos_succ_nonempty_bound hY⟩
  · rw [exceeds_one_eq_ite hk₁, posCompositionsOfLengthInt_one_left, qsum_ite_singleton]
    simp [Nat.mul_comm]
  · rw [sub_succ_one, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      exceeds_one_raw q exp01 hk₁ (ℓ + 1) u _ (Finset.Icc 1 (v - (ℓ + 1 : ℕ)).toNat)
        (fun b ↦ posCompositionsOfLengthInt (ℓ + 1) (v - b)) (fun a _ ↦ q ^ (v * (a : ℤ)))
        (fun a _ hW ↦ runPairStepX_exp01_pos q hW a v)]
    simp only [coeffQBar_def, coeffJBar_def, Nat.le_add_left, hk₁, and_self, ↓reduceIte]

/-- Two-step four-branch recurrence for $Q_{q, k_1, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`), with
$s = 1$ base value $q^{m r}$. -/
theorem coeffQ_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffQ q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ m ∧ ((s : ℤ) - 1) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffQ q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffQBar q k₁ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffJ q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffJBar q (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (k₁ : ℤ) ≤ m ∧ (k₂ : ℤ) ≤ r then q ^ (m.toNat * r.toNat) else 0 := by
  revert s; refine rec_three_qsum (coeffQ_def q k₁ k₂ m r) ⟨hk₁, hk₂⟩ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_one_bound hk₁ hX, exceeds_succ_one_bound hk₂ hY⟩
  · rw [exceeds_one_eq_ite hk₁, exceeds_one_eq_ite hk₂, qsum_ite_singleton]; simp [Nat.mul_comm]
  · rw [sub_succ_one, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      exceeds_exceeds_raw q exp01 hk₁ hk₂ (ℓ + 1) (ℓ + 1) m r _
        (fun a _ hW ↦ runPairStepX_exp01_exceeds q hW a r (k₂ - 1))]
    simp only [coeffQ_def, coeffQBar_def, coeffJ_def, coeffJBar_def, Nat.le_add_left, hk₁, hk₂,
      and_self, ↓reduceIte]

/-- Two-step recurrence for $\overline{R}_{q, 0, k_2}(u, v, s)$ (`1 ≤ k₂`), calling `coeffKBar`. -/
theorem coeffRBar_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (u v : ℤ) (s : ℕ) :
    coeffRBar q k₂ u v s =
      if 1 < s ∧ (s : ℤ) - 1 ≤ u ∧ ((s : ℤ) - 1) + k₂ ≤ v then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (u - (s - 2)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffRBar q k₂ (u - a) (v - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (v - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (u - (s - 2)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffKBar q (u - a) (v - b) (s - 1))
      else if s = 1 ∧ u = 0 ∧ (k₂ : ℤ) ≤ v then 1 else 0 := by
  revert s; refine rec_three_qsum (coeffRBar_def q k₂ u v) hk₂ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨pos_succ_two_bound hX, exceeds_succ_one_bound hk₂ hY⟩
  · rw [posCompositionsOfLengthInt_zero_left, exceeds_one_eq_ite hk₂, qsum_ite_singleton]; simp
  · rw [sub_succ_two, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      one_exceeds_raw q exp00 hk₂ ℓ (ℓ + 1) u v _ _ _ _
        (runPairQSum_pos_left q exp00 ℓ u _) (fun _ ↦ Finset.Subset.rfl)
        (fun a _ hW ↦ runPairStepX_exp00_exceeds q hW a v (k₂ - 1))]
    simp only [coeffRBar_def, coeffKBar_def, Nat.le_add_left, hk₂, and_self, ↓reduceIte,
      Nat.add_sub_cancel]

/-- Two-step four-branch recurrence for $R_{q, k_1, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`). -/
theorem coeffR_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffR q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 2) + k₁ ≤ m ∧ ((s : ℤ) - 1) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffR q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffK q k₁ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (s - 2)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffRBar q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc k₁ (m - (s - 2)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffKBar q (m - a) (r - b) (s - 1))
      else 0 := by
  revert s; refine rec_two_qsum (coeffR_def q k₁ k₂ m r) ⟨hk₁, hk₂⟩ (by simp) (fun ℓ ↦ ?_)
    fun _ hX hY ↦ ⟨exceeds_succ_two_bound hk₁ hX, exceeds_succ_one_bound hk₂ hY⟩
  rw [sub_succ_two, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
    exceeds_exceeds_raw q exp00 hk₁ hk₂ ℓ (ℓ + 1) m r _
      (fun a _ hW ↦ runPairStepX_exp00_exceeds q hW a r (k₂ - 1))]
  simp only [coeffR_def, coeffK_def, coeffRBar_def, coeffKBar_def, Nat.le_add_left, hk₁, hk₂,
    and_self, ↓reduceIte, Nat.add_sub_cancel]

/-- Two-step recurrence for $\overline{S}_{q, k_1, 0}(u, v, s)$ (`1 ≤ k₁`), calling `coeffIBar`. -/
theorem coeffSBar_rec (q : ℝ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (u v : ℤ) (s : ℕ) :
    coeffSBar q k₁ u v s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ u ∧ (s : ℤ) - 1 ≤ v then
        (∑ a ∈ Finset.Icc 1 (k₁ - 1), ∑ b ∈ Finset.Icc 1 (v - (s - 2)).toNat,
          q ^ (v * (a : ℤ)) * coeffSBar q k₁ (u - a) (v - b) (s - 1)) +
        (∑ a ∈ Finset.Icc k₁ (u - (s - 1)).toNat, ∑ b ∈ Finset.Icc 1 (v - (s - 2)).toNat,
          q ^ (v * (a : ℤ)) * coeffIBar q (u - a) (v - b) (s - 1))
      else if s = 1 ∧ (k₁ : ℤ) ≤ u ∧ v = 0 then 1 else 0 := by
  revert s; refine rec_three_qsum (coeffSBar_def q k₁ u v) hk₁ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_one_bound hk₁ hX, pos_succ_two_bound hY⟩
  · rw [exceeds_one_eq_ite hk₁, posCompositionsOfLengthInt_zero_left, qsum_ite_singleton]; simp
  · rw [sub_succ_one, sub_succ_two, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      exceeds_one_raw q exp11 hk₁ (ℓ + 1) u _ (Finset.Icc 1 (v - (ℓ : ℕ)).toNat)
        (fun b ↦ posCompositionsOfLengthInt ℓ (v - b)) (fun a _ ↦ q ^ (v * (a : ℤ)))
        (fun a _ hW ↦ runPairStepX_exp11_pos q hW a v)]
    simp only [coeffSBar_def, coeffIBar_def, Nat.le_add_left, hk₁, and_self, ↓reduceIte,
      Nat.add_sub_cancel]

/-- Two-step four-branch recurrence for $S_{q, k_1, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`), vanishing
at $s = 1$. -/
theorem coeffS_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffS q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ m ∧ ((s : ℤ) - 2) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffS q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 2)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ (r * (a : ℤ)) * coeffSBar q k₁ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffI q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 2)).toNat, ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ (r * (a : ℤ)) * coeffIBar q (m - a) (r - b) (s - 1))
      else 0 := by
  revert s; refine rec_two_qsum (coeffS_def q k₁ k₂ m r) ⟨hk₁, hk₂⟩ (by simp) (fun ℓ ↦ ?_)
    fun _ hX hY ↦ ⟨exceeds_succ_one_bound hk₁ hX, exceeds_succ_two_bound hk₂ hY⟩
  rw [sub_succ_two, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
    exceeds_exceeds_raw q exp11 hk₁ hk₂ (ℓ + 1) ℓ m r _
      (fun a _ hW ↦ runPairStepX_exp11_exceeds q hW a r (k₂ - 1))]
  simp only [coeffS_def, coeffSBar_def, coeffI_def, coeffIBar_def, Nat.le_add_left, hk₁, hk₂,
    and_self, ↓reduceIte, Nat.add_sub_cancel]

/-- Two-step recurrence for $\overline{T}_{q, 0, k_2}(u, v, s)$ (`1 ≤ k₂`), calling `coeffLBar`. -/
theorem coeffTBar_rec (q : ℝ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) (u v : ℤ) (s : ℕ) :
    coeffTBar q k₂ u v s =
      if 1 < s ∧ (s : ℤ) ≤ u ∧ ((s : ℤ) - 1) + k₂ ≤ v then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (u - (s - 1)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffTBar q k₂ (u - a) (v - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (v - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (u - (s - 1)).toNat,
          q ^ ((a : ℤ) * (v - b)) * coeffLBar q (u - a) (v - b) (s - 1))
      else if s = 1 ∧ 1 ≤ u ∧ (k₂ : ℤ) ≤ v then 1 else 0 := by
  revert s; refine rec_three_qsum (coeffTBar_def q k₂ u v) hk₂ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨pos_succ_nonempty_bound hX, exceeds_succ_one_bound hk₂ hY⟩
  · rw [posCompositionsOfLengthInt_one_left, exceeds_one_eq_ite hk₂, qsum_ite_singleton]; simp
  · rw [sub_succ_one, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      one_exceeds_raw q exp10 hk₂ (ℓ + 1) (ℓ + 1) u v _ _ _ _
        (runPairQSum_pos_left q exp10 (ℓ + 1) u _) (fun _ ↦ Finset.Subset.rfl)
        (fun a _ hW ↦ runPairStepX_exp10_exceeds q hW a v (k₂ - 1))]
    simp only [coeffTBar_def, coeffLBar_def, Nat.le_add_left, hk₂, and_self, ↓reduceIte]

/-- Two-step four-branch recurrence for $T_{q, k_1, k_2}(m, r, s)$ (`1 ≤ k₁`, `1 ≤ k₂`). -/
theorem coeffT_rec (q : ℝ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (m r : ℤ) (s : ℕ) :
    coeffT q k₁ k₂ m r s =
      if 1 < s ∧ ((s : ℤ) - 1) + k₁ ≤ m ∧ ((s : ℤ) - 1) + k₂ ≤ r then
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffT q k₁ k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc 1 (k₁ - 1),
          q ^ ((a : ℤ) * (r - b)) * coeffL q k₁ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc 1 (k₂ - 1), ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffTBar q k₂ (m - a) (r - b) (s - 1)) +
        (∑ b ∈ Finset.Icc k₂ (r - (s - 1)).toNat, ∑ a ∈ Finset.Icc k₁ (m - (s - 1)).toNat,
          q ^ ((a : ℤ) * (r - b)) * coeffLBar q (m - a) (r - b) (s - 1))
      else if s = 1 ∧ (k₁ : ℤ) ≤ m ∧ (k₂ : ℤ) ≤ r then 1 else 0 := by
  revert s; refine rec_three_qsum (coeffT_def q k₁ k₂ m r) ⟨hk₁, hk₂⟩ ?_ (fun ℓ ↦ ?_) fun _ hX hY ↦
    ⟨exceeds_succ_one_bound hk₁ hX, exceeds_succ_one_bound hk₂ hY⟩
  · rw [exceeds_one_eq_ite hk₁, exceeds_one_eq_ite hk₂, qsum_ite_singleton]; simp
  · rw [sub_succ_one, sub_succ_one, show ℓ + 2 - 1 = ℓ + 1 from rfl,
      exceeds_exceeds_raw q exp10 hk₁ hk₂ (ℓ + 1) (ℓ + 1) m r _
        (fun a _ hW ↦ runPairStepX_exp10_exceeds q hW a r (k₂ - 1))]
    simp only [coeffT_def, coeffL_def, coeffTBar_def, coeffLBar_def, Nat.le_add_left, hk₁, hk₂,
      and_self, ↓reduceIte]

/-- Counterexample to the printed $s = 1$ value $1$ for $\overline{Q}_{q, k_1, 0}$. -/
theorem coeffQBar_counterexample_printed_lemma_7_9 :
    coeffQBar (1 / 2) 1 1 1 1 = 1 / 2 ∧ coeffQBar (1 / 2) 1 1 1 1 ≠ 1 := by
  rw [coeffQBar_rec _ (by decide)]; norm_num

/-- Counterexample to the printed $s = 1$ value $1$ for $Q_{q, k_1, k_2}$. -/
theorem coeffQ_counterexample_printed_lemma_7_10 :
    coeffQ (1 / 2) 1 1 1 1 1 = 1 / 2 ∧ coeffQ (1 / 2) 1 1 1 1 1 ≠ 1 := by
  rw [coeffQ_rec _ (by decide) (by decide)]; norm_num

/-- Counterexample to the printed $s = 1$ value $1$ for $S_{q, k_1, k_2}$. -/
theorem coeffS_counterexample_printed_lemma_7_14 :
    coeffS (1 / 2) 1 1 1 0 1 = 0 ∧ coeffS (1 / 2) 1 1 1 0 1 ≠ 1 := by
  rw [coeffS_rec _ (by decide) (by decide)]; norm_num

/-- Classical $q = 1$ specialization of `coeffQBar` (`1 ≤ s`). -/
theorem coeffQBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffQBar 1 k₁ u v s = (exceedsPosCount s k₁ u : ℝ) * (unrestrictedPosCount s v : ℝ) := by
  rw [coeffQBar_def, qsum_one_exceeds_left hs, card_posCompositionsOfLengthInt]
/-- Classical $q = 1$ specialization of `coeffQ` (`1 ≤ s`). -/
theorem coeffQ_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffQ 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffQ_def ..).trans (qsum_one_exceeds_both hs ..)
/-- Classical $q = 1$ specialization of `coeffRBar` (`1 ≤ s`). -/
theorem coeffRBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffRBar 1 k₂ u v s =
      (unrestrictedPosCount (s - 1) u : ℝ) * (exceedsPosCount s k₂ v : ℝ) := by
  rw [coeffRBar_def, qsum_one_exceeds_right hs, card_posCompositionsOfLengthInt]
/-- Classical $q = 1$ specialization of `coeffR` (`1 ≤ s`). -/
theorem coeffR_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffR 1 k₁ k₂ m r s = (exceedsPosCount (s - 1) k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffR_def ..).trans (qsum_one_exceeds_both hs ..)
/-- Classical $q = 1$ specialization of `coeffSBar` (`1 ≤ s`). -/
theorem coeffSBar_one (k₁ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffSBar 1 k₁ u v s =
      (exceedsPosCount s k₁ u : ℝ) * (unrestrictedPosCount (s - 1) v : ℝ) := by
  rw [coeffSBar_def, qsum_one_exceeds_left hs, card_posCompositionsOfLengthInt]
/-- Classical $q = 1$ specialization of `coeffS` (`1 ≤ s`). -/
theorem coeffS_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffS 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (exceedsPosCount (s - 1) k₂ r : ℝ) :=
  (coeffS_def ..).trans (qsum_one_exceeds_both hs ..)
/-- Classical $q = 1$ specialization of `coeffTBar` (`1 ≤ s`). -/
theorem coeffTBar_one (k₂ : ℕ) (u v : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffTBar 1 k₂ u v s = (unrestrictedPosCount s u : ℝ) * (exceedsPosCount s k₂ v : ℝ) := by
  rw [coeffTBar_def, qsum_one_exceeds_right hs, card_posCompositionsOfLengthInt]
/-- Classical $q = 1$ specialization of `coeffT` (`1 ≤ s`). -/
theorem coeffT_one (k₁ k₂ : ℕ) (m r : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    coeffT 1 k₁ k₂ m r s = (exceedsPosCount s k₁ m : ℝ) * (exceedsPosCount s k₂ r : ℝ) :=
  (coeffT_def ..).trans (qsum_one_exceeds_both hs ..)

end Papers.arxiv_2206_13053
