module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.ReducedConstruction
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Fast Reduced CBC-DBD Implementation and Cost Analysis (`arXiv:2211.12237`, Subsect. 4.1)

Formalization of Subsection 4.1 (`\label{eq:fast-eval-h_sw}`, Algorithm 2
`\label{alg:fast-redcbcdbd}`, and Theorem 5 `\label{thm:cost-redcbcdbd}`) of Peter Kritzer and
Onyekachi Osisiogu, *"On a reduced digit-by-digit component-by-component construction of lattice
point sets"* (`arXiv:2211.12237`, `v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- `fastKernelR`, `fastKernelR_zero`, `fastKernelR_succ`, `qualityFunc_eq_fastEval`: cached
  product kernel `r(s, t, k)`, its one-coordinate recurrence, and the fast evaluation identity.
- `fastRead`, `fastWrite`, `fastUpdateOddSlice`, `fastEvalQuality`, `fastInitLoop`,
  `fastInnerLoop`, `fastRedCBCDBDVec`, `fastRedCBCDBD`: repaired Algorithm 2 storing `r(s, t,
  k)` in a single length-`2^m` vector `u`.
- `fastRedCBCDBD_eq_redCBCDBD`: proof that Algorithm 2 constructs the exact same generating
  vector as Algorithm 1.
- `fastRedCBCDBDOps`, `fastRedCBCDBDMem`, `fastRedCBCDBDOps_le`, `thm_cost_redcbcdbd`:
  Theorem 5, establishing exact operation and memory counts
  together with the asymptotic bound `O(min{d, d*} 2^m + ∑_{s=1}^{min{d, d*}} (m - w_s) 2^m)`.

## Source correspondence

- `arXiv:2211.12237` `\label{eq:fast-eval-h_sw}` (Subsection 4.1): `fastKernelR`,
  `fastKernelR_succ`, and `qualityFunc_eq_fastEval`.
- `arXiv:2211.12237` `\label{alg:fast-redcbcdbd}` (Algorithm 2): `fastRedCBCDBD` and
  `fastRedCBCDBD_eq_redCBCDBD`.
- `arXiv:2211.12237` `\label{thm:cost-redcbcdbd}` (Theorem 5): `fastRedCBCDBDOps_le`,
  `thm_cost_redcbcdbd`, and `fastRedCBCDBDMem_eq`.

## Formalization Notes

- In Algorithm 2 (lines 1506–1521 of `Manuscript_Kritzer_Osisiogu.tex`), the printed pseudocode
  starts the `while` loop at `s = 1` without incrementing `s ← s + 1` (failing to terminate when
  `1 ≤ min{d, d*}` and referencing `w_0` outside 1-based `[1..d]`), and writes
  `u(k 2^{m - w_{s-1} - v})` on the right-hand side of the update (line 1516) instead of
  `u(k 2^{m - w_s - v})`, which both reads out of bounds (`≥ 2^m`) when `w_s > w_{s-1}` and
  violates the `r(s-1, v - w_{s-1} + w_s, k)` index shift. `fastRedCBCDBD` implements the
  repaired indexing and loop advancement (compiling counterexamples to the literal pseudocode
  appear in `ErrataCounterexamples.lean`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Product Kernel `r(s, t, k)` and Fast Evaluation -/

/-- Cached product kernel `r(s, t, k)` from Subsection 4.1 (0-based coordinate `s`
corresponding to 1-based `s + 1`). -/
noncomputable def fastKernelR (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : ℕ → ℤ)
    (s t k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (s + 1),
    (1 + γ j * Real.log ((Real.sin (Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)))) ^ 2)⁻¹)

lemma fastKernelR_def (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : ℕ → ℤ) (s t k : ℕ) :
    fastKernelR m γ w z s t k =
      ∏ j ∈ Finset.range (s + 1),
        (1 + γ j * Real.log ((Real.sin (Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
          ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)))) ^ 2)⁻¹) :=
  rfl

lemma fastKernelR_zero (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) {z : ℕ → ℤ} (hz0 : z 0 = 1)
    (t k : ℕ) :
    fastKernelR m γ w z 0 t k =
      1 + γ 0 * Real.log ((Real.sin (Real.pi * (k : ℝ) / (2 ^ t : ℝ))) ^ 2)⁻¹ := by
  rw [fastKernelR_def, Finset.range_one, Finset.prod_singleton, hz0]
  have hne : (2 ^ (m - w 0) : ℝ) ≠ 0 := by positivity
  rw [div_self hne]
  have harg :
      Real.pi * ((1 : ℤ) : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) * 1 =
        Real.pi * (k : ℝ) / (2 ^ t : ℝ) := by
    simp; ring
  rw [harg]

private lemma two_pow_shift_div_eq {m w₁ w₂ t : ℕ} (hw : w₁ ≤ w₂) (hm : w₂ ≤ m) :
    (2 ^ (m - w₁) : ℝ) / (2 ^ (t + w₂ - w₁) : ℝ) = (2 ^ (m - w₂) : ℝ) / (2 ^ t : ℝ) := by
  have h1 : (2 ^ (t + w₂ - w₁) : ℝ) ≠ 0 := by positivity
  have h2 : (2 ^ t : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  norm_cast
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- Recurrence relation for `r(s, t, k)` in Subsection 4.1. -/
theorem fastKernelR_succ (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w) (z : ℕ → ℤ)
    {s : ℕ} (hws : w (s + 1) ≤ m) (t k : ℕ) :
    fastKernelR m γ w z (s + 1) t k =
      fastKernelR m γ w z s (t + w (s + 1) - w s) k *
        (1 + γ (s + 1) * Real.log ((Real.sin (Real.pi * (z (s + 1) : ℝ) * (k : ℝ) /
          (2 ^ t : ℝ))) ^ 2)⁻¹) := by
  rw [fastKernelR_def, fastKernelR_def, Finset.prod_range_succ]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpow := two_pow_shift_div_eq (t := t) (hw (Nat.le_succ s)) hws
    have harg :
        Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
            ((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ (m - w j) : ℝ)) =
          Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) *
            ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)) := by
      calc Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
            ((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ (m - w j) : ℝ))
          = Real.pi * (z j : ℝ) * (k : ℝ) *
              (((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ t : ℝ)) / (2 ^ (m - w j) : ℝ)) := by ring
        _ = Real.pi * (z j : ℝ) * (k : ℝ) *
              (((2 ^ (m - w s) : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) /
                (2 ^ (m - w j) : ℝ)) := by rw [← hpow]
        _ = Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) *
              ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)) := by ring
    rw [harg]
  · have hne : (2 ^ (m - w (s + 1)) : ℝ) ≠ 0 := by positivity
    rw [div_self hne]
    have harg :
        Real.pi * (z (s + 1) : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) * 1 =
          Real.pi * (z (s + 1) : ℝ) * (k : ℝ) / (2 ^ t : ℝ) := by ring
    rw [harg]

/-- **Fast quality-function representation**: expresses
`qualityFunc m γ w (s + 1) v z x` directly in terms of `fastKernelR m γ w z s`. -/
theorem qualityFunc_eq_fastEval (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w) (s v : ℕ)
    (hws : w (s + 1) ≤ m) (z : ℕ → ℤ) (x : ℤ) :
    qualityFunc m γ w (s + 1) v z x =
      ∑ t ∈ Finset.Icc v (m - w (s + 1)),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w (s + 1)),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              fastKernelR m γ w z s (t + w (s + 1) - w s) k *
                (1 + γ (s + 1) * Real.log ((Real.sin (Real.pi * (k : ℝ) * (x : ℝ) /
                  (2 ^ v : ℝ))) ^ 2)⁻¹) := by
  rw [qualityFunc_eq_prod]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  congr 1
  rw [fastKernelR_def, Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦ 1 + γ j * Real.log ((Real.sin (Real.pi * (z j : ℝ) *
      ((k : ℝ) / (2 ^ t : ℝ)) * ((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ (m - w j) : ℝ)))) ^ 2)⁻¹)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow := two_pow_shift_div_eq (t := t) (hw (Nat.le_succ s)) hws
  have harg :
      Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
          ((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ (m - w j) : ℝ)) =
        Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) *
          ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)) := by
    calc Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
          ((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ (m - w j) : ℝ))
        = Real.pi * (z j : ℝ) * (k : ℝ) *
            (((2 ^ (m - w (s + 1)) : ℝ) / (2 ^ t : ℝ)) / (2 ^ (m - w j) : ℝ)) := by ring
      _ = Real.pi * (z j : ℝ) * (k : ℝ) *
            (((2 ^ (m - w s) : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) /
              (2 ^ (m - w j) : ℝ)) := by rw [← hpow]
      _ = Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ (t + w (s + 1) - w s) : ℝ)) *
            ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)) := by ring
  rw [harg]

/-! ### 2. Repaired Algorithm 2 and Equivalence to Algorithm 1 -/

/-- Bounds-checked array read from the length-`2^m` workspace vector `u`. -/
def fastRead (m : ℕ) (u : Fin (2 ^ m) → ℝ) (idx : ℕ) : ℝ :=
  if h : idx < 2 ^ m then u ⟨idx, h⟩ else 0

/-- Bounds-checked array write into the length-`2^m` workspace vector `u`. -/
def fastWrite (m : ℕ) (u : Fin (2 ^ m) → ℝ) (idx : ℕ) (val : ℝ) : Fin (2 ^ m) → ℝ :=
  if h : idx < 2 ^ m then Function.update u ⟨idx, h⟩ val else u

private lemma fastRead_lt {m : ℕ} (u : Fin (2 ^ m) → ℝ) {idx : ℕ} (h : idx < 2 ^ m) :
    fastRead m u idx = u ⟨idx, h⟩ := by simp [fastRead, h]

private lemma fastRead_fastWrite_self {m : ℕ} (u : Fin (2 ^ m) → ℝ) {idx : ℕ}
    (h : idx < 2 ^ m) (val : ℝ) :
    fastRead m (fastWrite m u idx val) idx = val := by
  simp [fastRead, fastWrite, h]

private lemma fastWrite_apply_ne {m : ℕ} (u : Fin (2 ^ m) → ℝ) {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < 2 ^ m) (h₂ : idx₂ < 2 ^ m) (hne : idx₁ ≠ idx₂) (val : ℝ) :
    fastWrite m u idx₁ val ⟨idx₂, h₂⟩ = u ⟨idx₂, h₂⟩ := by
  simp only [fastWrite, h₁, ↓reduceDIte]
  have hne_fin : (⟨idx₂, h₂⟩ : Fin (2 ^ m)) ≠ ⟨idx₁, h₁⟩ := Fin.ne_of_val_ne hne.symm
  exact Function.update_of_ne hne_fin val u

/-- Single-slice update for fixed `(s, v)` across all odd `k < 2 ^ (w_s + v)` in Algorithm 2. -/
noncomputable def fastUpdateOddSlice (m : ℕ) (γ_s : ℝ) (w_s v : ℕ) (z_sv : ℤ) :
    ℕ → (Fin (2 ^ m) → ℝ) → (Fin (2 ^ m) → ℝ)
  | 0, u => u
  | k + 1, u =>
    let u' := fastUpdateOddSlice m γ_s w_s v z_sv k u
    if Odd k ∧ k < 2 ^ (w_s + v) then
      let idx := k * 2 ^ (m - w_s - v)
      let factor := 1 + γ_s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_sv : ℝ) /
        (2 ^ v : ℝ))) ^ 2)⁻¹
      fastWrite m u' idx (fastRead m u' idx * factor)
    else u'

private lemma eq_of_odd_mul_two_pow {k₁ k₂ a b : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂)
    (heq : k₁ * 2 ^ a = k₂ * 2 ^ b) : a = b ∧ k₁ = k₂ := by
  wlog hab : a ≤ b generalizing k₁ k₂ a b
  · obtain ⟨h1, h2⟩ := this hk₂ hk₁ heq.symm (le_of_not_ge hab)
    exact ⟨h1.symm, h2.symm⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨rfl, mul_right_cancel₀ (Nat.two_pow_pos a).ne' heq⟩
  · have heq' : k₁ * 2 ^ a = (k₂ * 2 ^ (b - a)) * 2 ^ a := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hab, heq]
    have h1 : k₁ = k₂ * 2 ^ (b - a) := mul_right_cancel₀ (Nat.two_pow_pos a).ne' heq'
    have h2dvd : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
    have hk₁_even : Even k₁ := even_iff_two_dvd.mpr (h1 ▸ dvd_mul_of_dvd_right h2dvd k₂)
    exact False.elim ((Nat.not_even_iff_odd.mpr hk₁) hk₁_even)

private lemma fastVecIdx_lt {m w_s t k : ℕ} (hwt : w_s + t ≤ m) (hk : k < 2 ^ (w_s + t)) :
    k * 2 ^ (m - w_s - t) < 2 ^ m := by
  calc k * 2 ^ (m - w_s - t)
      < 2 ^ (w_s + t) * 2 ^ (m - w_s - t) :=
        Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)
    _ = 2 ^ m := by rw [← pow_add, show w_s + t + (m - w_s - t) = m by omega]

private lemma fastUpdateOddSlice_apply_ne {m : ℕ} (γ_s : ℝ) (w_s v : ℕ) (z_sv : ℤ)
    (n : ℕ) (u : Fin (2 ^ m) → ℝ) {k' a' : ℕ} (hk' : Odd k') (ha' : a' ≠ m - w_s - v)
    (hlt : k' * 2 ^ a' < 2 ^ m) :
    fastUpdateOddSlice m γ_s w_s v z_sv n u ⟨k' * 2 ^ a', hlt⟩ = u ⟨k' * 2 ^ a', hlt⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [fastUpdateOddSlice]
    split_ifs with hcond
    · by_cases hidx : k * 2 ^ (m - w_s - v) < 2 ^ m
      · have hne : k * 2 ^ (m - w_s - v) ≠ k' * 2 ^ a' := fun heq ↦
          ha' (eq_of_odd_mul_two_pow hcond.1 hk' heq).1.symm
        rw [fastWrite_apply_ne _ hidx hlt hne, ih]
      · simp only [fastWrite, hidx, ↓reduceDIte, ih]
    · exact ih

private lemma fastUpdateOddSlice_apply_of_le {m : ℕ} (γ_s : ℝ) (w_s v : ℕ) (z_sv : ℤ)
    (n : ℕ) (u : Fin (2 ^ m) → ℝ) {k : ℕ} (hnk : n ≤ k)
    (hlt : k * 2 ^ (m - w_s - v) < 2 ^ m) :
    fastUpdateOddSlice m γ_s w_s v z_sv n u ⟨k * 2 ^ (m - w_s - v), hlt⟩ =
      u ⟨k * 2 ^ (m - w_s - v), hlt⟩ := by
  induction n with
  | zero => rfl
  | succ n₀ ih =>
    dsimp only [fastUpdateOddSlice]
    split_ifs with hcond
    · by_cases hidx : n₀ * 2 ^ (m - w_s - v) < 2 ^ m
      · have hne : n₀ * 2 ^ (m - w_s - v) ≠ k * 2 ^ (m - w_s - v) := fun heq ↦
          (by omega : n₀ ≠ k) (mul_right_cancel₀ (Nat.two_pow_pos _).ne' heq)
        rw [fastWrite_apply_ne _ hidx hlt hne, ih (by omega)]
      · simp only [fastWrite, hidx, ↓reduceDIte, ih (by omega)]
    · exact ih (by omega)

private lemma fastUpdateOddSlice_apply_self {m : ℕ} (γ_s : ℝ) (w_s v : ℕ) (z_sv : ℤ)
    (u : Fin (2 ^ m) → ℝ) {n k : ℕ} (hkn : k < n) (hk_odd : Odd k) (hk_lt : k < 2 ^ (w_s + v))
    (hv : w_s + v ≤ m) :
    fastUpdateOddSlice m γ_s w_s v z_sv n u ⟨k * 2 ^ (m - w_s - v), fastVecIdx_lt hv hk_lt⟩ =
      u ⟨k * 2 ^ (m - w_s - v), fastVecIdx_lt hv hk_lt⟩ *
        (1 + γ_s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_sv : ℝ) /
          (2 ^ v : ℝ))) ^ 2)⁻¹) := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [fastUpdateOddSlice]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
    · split_ifs with hcond
      · have hidx_n : n * 2 ^ (m - w_s - v) < 2 ^ m := fastVecIdx_lt hv hcond.2
        have hidx_k : k * 2 ^ (m - w_s - v) < 2 ^ m := fastVecIdx_lt hv hk_lt
        have hne : n * 2 ^ (m - w_s - v) ≠ k * 2 ^ (m - w_s - v) := fun heq ↦
          hlt.ne' (mul_right_cancel₀ (Nat.two_pow_pos _).ne' heq)
        rw [fastWrite_apply_ne _ hidx_n hidx_k hne, ih hlt]
      · exact ih hlt
    · have hcond : Odd k ∧ k < 2 ^ (w_s + v) := ⟨hk_odd, hk_lt⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have hidx : k * 2 ^ (m - w_s - v) < 2 ^ m := fastVecIdx_lt hv hk_lt
      have hprev := fastUpdateOddSlice_apply_of_le γ_s w_s v z_sv k u le_rfl hidx
      simp only [fastWrite, hidx, ↓reduceDIte, Function.update_self, fastRead_lt _ hidx, hprev]

/-- Fast quality-function evaluation reading cached products from workspace vector `u`. -/
noncomputable def fastEvalQuality (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ)
    (u : Fin (2 ^ m) → ℝ) (x : ℤ) : ℝ :=
  ∑ t ∈ Finset.Icc v (m - w s),
    (1 / (2 ^ (t - v) : ℝ)) *
      ∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          fastRead m u (k * 2 ^ (m - w s - t)) *
            (1 + γ s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (x : ℝ) /
              (2 ^ v : ℝ))) ^ 2)⁻¹)

/-- Initialization loop for `s = 0` over `t = 2 .. k_max` in Algorithm 2. -/
noncomputable def fastInitLoop (m : ℕ) (γ₀ : ℝ) (w₀ : ℕ) :
    ℕ → (Fin (2 ^ m) → ℝ) → (Fin (2 ^ m) → ℝ)
  | 0, u => u
  | 1, u => u
  | t + 2, u =>
    let u' := fastInitLoop m γ₀ w₀ (t + 1) u
    fastUpdateOddSlice m γ₀ w₀ (t + 2) 1 (2 ^ (w₀ + (t + 2))) u'

/-- Inner bit-selection and vector-update loop for coordinate `s` over `v = 2 .. k_max` in
Algorithm 2. -/
noncomputable def fastInnerLoop (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ)
    (u_init : Fin (2 ^ m) → ℝ) : ℕ → ℤ × (Fin (2 ^ m) → ℝ)
  | 0 => (1, u_init)
  | 1 => (1, u_init)
  | v + 2 =>
    let (z_prev, u_prev) := fastInnerLoop m γ w s u_init (v + 1)
    let bit : ℤ :=
      if fastEvalQuality m γ w s (v + 2) u_prev z_prev ≤
          fastEvalQuality m γ w s (v + 2) u_prev (z_prev + (2 : ℤ) ^ (v + 1)) then
        0
      else 1
    let z_new := z_prev + bit * (2 : ℤ) ^ (v + 1)
    let u_new := fastUpdateOddSlice m (γ s) (w s) (v + 2) z_new (2 ^ (w s + (v + 2))) u_prev
    (z_new, u_new)

/-- Prefix state `(z, u)` constructed by the repaired Algorithm 2
up to 0-based coordinate `s`. -/
noncomputable def fastRedCBCDBDVec (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) :
    ℕ → (ℕ → ℤ) × (Fin (2 ^ m) → ℝ)
  | 0 => (fun _ ↦ 1, fastInitLoop m (γ 0) (w 0) (m - w 0) (fun _ ↦ 1))
  | s + 1 =>
    let (z, u) := fastRedCBCDBDVec m γ w s
    if w (s + 1) < m then
      let (z_next, u_next) := fastInnerLoop m γ w (s + 1) u (m - w (s + 1))
      (Function.update z (s + 1) z_next, u_next)
    else
      (Function.update z (s + 1) 1, u)

/-- Generating vector `z = (2 ^ w_j * z_j)_{j : Fin d}` produced by the repaired Algorithm 2. -/
noncomputable def fastRedCBCDBD (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) : Fin d → ℤ :=
  fun j ↦ (2 ^ w j.1 : ℤ) * (fastRedCBCDBDVec m γ w j.1).1 j.1

private def FastVecInv (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : ℕ → ℤ) (s : ℕ)
    (u : Fin (2 ^ m) → ℝ) : Prop :=
  ∀ (t ℓ k : ℕ), 2 ≤ t → t ≤ m - w s → ℓ < 2 ^ w s →
    k ∈ Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1) → Odd k →
    fastRead m u (k * 2 ^ (m - w s - t)) = fastKernelR m γ w z s t k

private lemma fastInitLoop_apply_lt {m : ℕ} (γ₀ : ℝ) (w₀ : ℕ) (n : ℕ) (u : Fin (2 ^ m) → ℝ)
    {k' a' : ℕ} (hk' : Odd k') (ha' : a' < m - w₀ - n) (hlt : k' * 2 ^ a' < 2 ^ m) :
    fastInitLoop m γ₀ w₀ n u ⟨k' * 2 ^ a', hlt⟩ = u ⟨k' * 2 ^ a', hlt⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ t =>
      dsimp only [fastInitLoop]
      have hne : a' ≠ m - w₀ - (t + 2) := by omega
      rw [fastUpdateOddSlice_apply_ne _ _ _ _ _ _ hk' hne hlt]
      exact ih (by omega)

private lemma fastInitLoop_inv (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (n : ℕ) (hn : n ≤ m - w 0) :
    ∀ (t ℓ k : ℕ), 2 ≤ t → t ≤ n → ℓ < 2 ^ w 0 →
      k ∈ Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1) → Odd k →
      fastRead m (fastInitLoop m (γ 0) (w 0) n (fun _ ↦ 1)) (k * 2 ^ (m - w 0 - t)) =
        fastKernelR m γ w (redCBCDBDCoeff m γ w) 0 t k := by
  induction n with
  | zero => intro t _ _ ht2 ht_le; omega
  | succ n ih =>
    cases n with
    | zero => intro t _ _ ht2 ht_le; omega
    | succ t₀ =>
      intro t ℓ k ht2 ht_le hℓ hk_mem hk_odd
      have hk_lt : k < 2 ^ (w 0 + t) := by
        rw [Finset.mem_Icc] at hk_mem
        calc k ≤ (ℓ + 1) * 2 ^ t - 1 := hk_mem.2
          _ < (ℓ + 1) * 2 ^ t := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _)
              (Nat.two_pow_pos t)) zero_lt_one
          _ ≤ 2 ^ w 0 * 2 ^ t := Nat.mul_le_mul_right _ hℓ
          _ = 2 ^ (w 0 + t) := (pow_add 2 (w 0) t).symm
      have hidx : k * 2 ^ (m - w 0 - t) < 2 ^ m :=
        fastVecIdx_lt (by omega : w 0 + t ≤ m) hk_lt
      dsimp only [fastInitLoop]
      rcases lt_or_eq_of_le ht_le with hlt | rfl
      · have hne : m - w 0 - t ≠ m - w 0 - (t₀ + 2) := by omega
        rw [fastRead_lt _ hidx, fastUpdateOddSlice_apply_ne _ _ _ _ _ _ hk_odd hne hidx,
          ← fastRead_lt (fastInitLoop m (γ 0) (w 0) (t₀ + 1) (fun _ ↦ 1)) hidx]
        exact ih (by omega) t ℓ k ht2 (by omega) hℓ hk_mem hk_odd
      · rw [fastRead_lt _ hidx, fastUpdateOddSlice_apply_self _ _ _ _ _ hk_lt hk_odd hk_lt
          (by omega : w 0 + (t₀ + 2) ≤ m)]
        have hprev := fastInitLoop_apply_lt (γ 0) (w 0) (t₀ + 1) (fun _ ↦ 1) hk_odd
          (by omega : m - w 0 - (t₀ + 2) < m - w 0 - (t₀ + 1)) hidx
        rw [hprev, one_mul, fastKernelR_zero m γ w (redCBCDBDCoeff_zero m γ w)]
        simp only [Int.cast_one, mul_one]

private lemma redCBCDBDPartial_mod (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s : ℕ) (z : ℕ → ℤ)
    {v v' : ℕ} (hv : 1 ≤ v) (hvv' : v ≤ v') :
    ∃ q : ℤ, redCBCDBDPartial m γ w s z v' = redCBCDBDPartial m γ w s z v + q * (2 : ℤ) ^ v := by
  induction v', hvv' using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ k hvk ih =>
    rcases ih with ⟨q, hq⟩
    rw [redCBCDBDPartial_succ m γ w s z (by omega), hq]
    set bit : ℤ :=
      if qualityFunc m γ w s (k + 1) z (redCBCDBDPartial m γ w s z v + q * (2 : ℤ) ^ v) ≤
          qualityFunc m γ w s (k + 1) z
            (redCBCDBDPartial m γ w s z v + q * (2 : ℤ) ^ v + (2 : ℤ) ^ k) then
        0
      else 1
    refine ⟨q + bit * (2 : ℤ) ^ (k - v), ?_⟩
    have hpow : (2 : ℤ) ^ k = (2 : ℤ) ^ (k - v) * (2 : ℤ) ^ v := by
      rw [← pow_add, Nat.sub_add_cancel hvk]
    rw [hpow]; ring

private lemma sin_sq_pi_mul_eq_of_mod_two_pow {z₁ z₂ q : ℤ} {k v : ℕ}
    (hz : z₁ = z₂ + q * (2 : ℤ) ^ v) :
    (Real.sin (Real.pi * (k : ℝ) * (z₁ : ℝ) / (2 ^ v : ℝ))) ^ 2 =
      (Real.sin (Real.pi * (k : ℝ) * (z₂ : ℝ) / (2 ^ v : ℝ))) ^ 2 := by
  have h2v : (2 ^ v : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * (k : ℝ) * (z₁ : ℝ) / (2 ^ v : ℝ) =
      Real.pi * (k : ℝ) * (z₂ : ℝ) / (2 ^ v : ℝ) + ((k * q : ℤ) : ℝ) * Real.pi := by
    rw [hz]
    push_cast
    field_simp [h2v]
  rw [harg, Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd (k * q : ℤ) with h | h <;> simp [h.neg_one_zpow]

private lemma fastKernelR_congr_le {m : ℕ} (γ : ℕ → ℝ) (w : ℕ → ℕ) {z₁ z₂ : ℕ → ℤ}
    {s : ℕ} (hz : ∀ j ≤ s, z₁ j = z₂ j) (t k : ℕ) :
    fastKernelR m γ w z₁ s t k = fastKernelR m γ w z₂ s t k := by
  rw [fastKernelR_def, fastKernelR_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [hz j (by omega)]

private lemma fastInnerLoop_spec (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w)
    (s : ℕ) (hws : w (s + 1) < m) (u_init : Fin (2 ^ m) → ℝ)
    (hu : FastVecInv m γ w (redCBCDBDCoeff m γ w) s u_init)
    (v : ℕ) (hv : v ≤ m - w (s + 1)) :
    (fastInnerLoop m γ w (s + 1) u_init v).1 =
        redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) v ∧
      (∀ (t ℓ k : ℕ), 2 ≤ t → t ≤ v → ℓ < 2 ^ w (s + 1) →
        k ∈ Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1) → Odd k →
        fastRead m (fastInnerLoop m γ w (s + 1) u_init v).2 (k * 2 ^ (m - w (s + 1) - t)) =
          fastKernelR m γ w (redCBCDBDCoeff m γ w) (s + 1) t k) ∧
      (∀ (t ℓ k : ℕ), v < t → 2 ≤ t → t ≤ m - w (s + 1) → ℓ < 2 ^ w (s + 1) →
        k ∈ Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1) → Odd k →
        fastRead m (fastInnerLoop m γ w (s + 1) u_init v).2 (k * 2 ^ (m - w (s + 1) - t)) =
          fastKernelR m γ w (redCBCDBDCoeff m γ w) s (t + w (s + 1) - w s) k) := by
  have hws_le : w s ≤ w (s + 1) := hw (by omega)
  induction v with
  | zero =>
    refine ⟨rfl, fun _ _ _ ht2 ht_le _ _ _ ↦ by omega, fun t ℓ k _ ht2 htm hℓ hk_mem hk_odd ↦ ?_⟩
    dsimp only [fastInnerLoop]
    have ht_prev2 : 2 ≤ t + w (s + 1) - w s := by omega
    have ht_prev_le : t + w (s + 1) - w s ≤ m - w s := by omega
    have hk_lt : k < 2 ^ (w (s + 1) + t) := by
      rw [Finset.mem_Icc] at hk_mem
      calc k ≤ (ℓ + 1) * 2 ^ t - 1 := hk_mem.2
        _ < (ℓ + 1) * 2 ^ t := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _)
            (Nat.two_pow_pos t)) zero_lt_one
        _ ≤ 2 ^ w (s + 1) * 2 ^ t := Nat.mul_le_mul_right _ hℓ
        _ = 2 ^ (w (s + 1) + t) := (pow_add 2 (w (s + 1)) t).symm
    let t_prev := t + w (s + 1) - w s
    have hpow_eq : 2 ^ (w (s + 1) + t) = 2 ^ w s * 2 ^ t_prev := by
      rw [← pow_add]; congr 1; omega
    have hk_lt' : k < 2 ^ w s * 2 ^ t_prev := hpow_eq ▸ hk_lt
    let ℓ' := k / 2 ^ t_prev
    have hℓ' : ℓ' < 2 ^ w s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hk_mem' : k ∈ Finset.Icc (ℓ' * 2 ^ t_prev + 1) ((ℓ' + 1) * 2 ^ t_prev - 1) := by
      rw [Finset.mem_Icc]
      have hdiv : ℓ' * 2 ^ t_prev + k % 2 ^ t_prev = k := by
        rw [mul_comm]; exact Nat.div_add_mod k (2 ^ t_prev)
      have hmod_lt := Nat.mod_lt k (Nat.two_pow_pos t_prev)
      have hmod_ne : k % 2 ^ t_prev ≠ 0 := by
        intro h0
        have hdvd : 2 ^ t_prev ∣ k := Nat.dvd_of_mod_eq_zero h0
        have h2 : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega : t_prev ≠ 0)) hdvd
        exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2)
      have hlo : ℓ' * 2 ^ t_prev + 1 ≤ k := by omega
      have hhi : k ≤ (ℓ' + 1) * 2 ^ t_prev - 1 := by
        have : (ℓ' + 1) * 2 ^ t_prev = ℓ' * 2 ^ t_prev + 2 ^ t_prev := by ring
        omega
      exact ⟨hlo, hhi⟩
    have hsub_eq : m - w s - t_prev = m - w (s + 1) - t := by omega
    simpa only [← hsub_eq] using hu t_prev ℓ' k ht_prev2 ht_prev_le hℓ' hk_mem' hk_odd
  | succ v ih =>
    cases v with
    | zero =>
      refine ⟨rfl, fun _ _ _ ht2 ht_le _ _ _ ↦ by omega, fun t ℓ k _ ht2 htm hℓ hk_mem hk_odd ↦ ?_⟩
      dsimp only [fastInnerLoop]
      have ht_prev2 : 2 ≤ t + w (s + 1) - w s := by omega
      have ht_prev_le : t + w (s + 1) - w s ≤ m - w s := by omega
      have hk_lt : k < 2 ^ (w (s + 1) + t) := by
        rw [Finset.mem_Icc] at hk_mem
        calc k ≤ (ℓ + 1) * 2 ^ t - 1 := hk_mem.2
          _ < (ℓ + 1) * 2 ^ t := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _)
              (Nat.two_pow_pos t)) zero_lt_one
          _ ≤ 2 ^ w (s + 1) * 2 ^ t := Nat.mul_le_mul_right _ hℓ
          _ = 2 ^ (w (s + 1) + t) := (pow_add 2 (w (s + 1)) t).symm
      let t_prev := t + w (s + 1) - w s
      have hpow_eq : 2 ^ (w (s + 1) + t) = 2 ^ w s * 2 ^ t_prev := by
        rw [← pow_add]; congr 1; omega
      have hk_lt' : k < 2 ^ w s * 2 ^ t_prev := hpow_eq ▸ hk_lt
      let ℓ' := k / 2 ^ t_prev
      have hℓ' : ℓ' < 2 ^ w s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hk_mem' : k ∈ Finset.Icc (ℓ' * 2 ^ t_prev + 1) ((ℓ' + 1) * 2 ^ t_prev - 1) := by
        rw [Finset.mem_Icc]
        have hdiv : ℓ' * 2 ^ t_prev + k % 2 ^ t_prev = k := by
          rw [mul_comm]; exact Nat.div_add_mod k (2 ^ t_prev)
        have hmod_lt := Nat.mod_lt k (Nat.two_pow_pos t_prev)
        have hmod_ne : k % 2 ^ t_prev ≠ 0 := by
          intro h0
          have hdvd : 2 ^ t_prev ∣ k := Nat.dvd_of_mod_eq_zero h0
          have h2 : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega : t_prev ≠ 0)) hdvd
          exact (Nat.not_even_iff_odd.mpr hk_odd) (even_iff_two_dvd.mpr h2)
        have hlo : ℓ' * 2 ^ t_prev + 1 ≤ k := by omega
        have hhi : k ≤ (ℓ' + 1) * 2 ^ t_prev - 1 := by
          have : (ℓ' + 1) * 2 ^ t_prev = ℓ' * 2 ^ t_prev + 2 ^ t_prev := by ring
          omega
        exact ⟨hlo, hhi⟩
      have hsub_eq : m - w s - t_prev = m - w (s + 1) - t := by omega
      simpa only [← hsub_eq] using hu t_prev ℓ' k ht_prev2 ht_prev_le hℓ' hk_mem' hk_odd
    | succ v' =>
      obtain ⟨hz_ih, hlo_ih, hhi_ih⟩ := ih (by omega)
      set st := fastInnerLoop m γ w (s + 1) u_init (v' + 1)
      have heval_eq : ∀ x : ℤ,
          fastEvalQuality m γ w (s + 1) (v' + 2) st.2 x =
            qualityFunc m γ w (s + 1) (v' + 2) (redCBCDBDCoeff m γ w) x := by
        intro x
        rw [fastEvalQuality, qualityFunc_eq_fastEval m γ hw s (v' + 2) hws.le]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at ht
        rw [Finset.mem_range] at hℓ
        rw [Finset.mem_filter] at hk
        rw [hhi_ih t ℓ k (by omega) (by omega) ht.2 hℓ hk.1 hk.2]
      have hz_new : (fastInnerLoop m γ w (s + 1) u_init (v' + 2)).1 =
          redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) (v' + 2) := by
        change st.1 +
            (if fastEvalQuality m γ w (s + 1) (v' + 2) st.2 st.1 ≤
                fastEvalQuality m γ w (s + 1) (v' + 2) st.2 (st.1 + (2 : ℤ) ^ (v' + 1)) then
              (0 : ℤ)
            else 1) * (2 : ℤ) ^ (v' + 1) =
          redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) (v' + 2)
        rw [redCBCDBDPartial_succ m γ w (s + 1) _ (by omega : 1 ≤ v' + 1), hz_ih, heval_eq,
          heval_eq]
      refine ⟨hz_new, fun t ℓ k ht2 ht_le hℓ hk_mem hk_odd ↦ ?_,
        fun t ℓ k hgt ht2 htm hℓ hk_mem hk_odd ↦ ?_⟩
      · have hk_lt : k < 2 ^ (w (s + 1) + t) := by
          rw [Finset.mem_Icc] at hk_mem
          calc k ≤ (ℓ + 1) * 2 ^ t - 1 := hk_mem.2
            _ < (ℓ + 1) * 2 ^ t := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _)
                (Nat.two_pow_pos t)) zero_lt_one
            _ ≤ 2 ^ w (s + 1) * 2 ^ t := Nat.mul_le_mul_right _ hℓ
            _ = 2 ^ (w (s + 1) + t) := (pow_add 2 (w (s + 1)) t).symm
        have hidx : k * 2 ^ (m - w (s + 1) - t) < 2 ^ m :=
          fastVecIdx_lt (by omega : w (s + 1) + t ≤ m) hk_lt
        dsimp only [fastInnerLoop]
        rcases lt_or_eq_of_le ht_le with hlt | rfl
        · have hne : m - w (s + 1) - t ≠ m - w (s + 1) - (v' + 2) := by omega
          rw [fastRead_lt _ hidx, fastUpdateOddSlice_apply_ne _ _ _ _ _ _ hk_odd hne hidx,
            ← fastRead_lt st.2 hidx]
          exact hlo_ih t ℓ k ht2 (by omega) hℓ hk_mem hk_odd
        · rw [fastRead_lt _ hidx, fastUpdateOddSlice_apply_self _ _ _ _ _ hk_lt hk_odd hk_lt
            (by omega : w (s + 1) + (v' + 2) ≤ m), ← fastRead_lt st.2 hidx,
            hhi_ih (v' + 2) ℓ k (by omega) ht2 hv hℓ hk_mem hk_odd]
          have hcoeff_eq : redCBCDBDCoeff m γ w (s + 1) =
              redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) (m - w (s + 1)) := by
            rw [redCBCDBDCoeff_succ, ite_eq_left_iff.mpr fun h ↦ absurd hws h]
          obtain ⟨q, hq⟩ := redCBCDBDPartial_mod m γ w (s + 1) (redCBCDBDCoeff m γ w)
            (by omega : 1 ≤ v' + 2) hv
          have hsin := sin_sq_pi_mul_eq_of_mod_two_pow (k := k) (v := v' + 2) (hcoeff_eq.trans hq)
          have hz_step :
              (st.1 + (if fastEvalQuality m γ w (s + 1) (v' + 2) st.2 st.1 ≤
                  fastEvalQuality m γ w (s + 1) (v' + 2) st.2
                    (st.1 + (2 : ℤ) ^ (v' + 1)) then
                (0 : ℤ) else 1) * (2 : ℤ) ^ (v' + 1)) =
                redCBCDBDPartial m γ w (s + 1) (redCBCDBDCoeff m γ w) (v' + 2) := by
            simpa only [fastInnerLoop] using hz_new
          rw [hz_step, fastKernelR_succ m γ hw _ hws.le]
          rw [show Real.pi * ((redCBCDBDCoeff m γ w (s + 1) : ℤ) : ℝ) * (k : ℝ) /
              (2 ^ (v' + 2) : ℝ) =
              Real.pi * (k : ℝ) * ((redCBCDBDCoeff m γ w (s + 1) : ℤ) : ℝ) /
              (2 ^ (v' + 2) : ℝ) by ring, ← hsin]
      · have hk_lt : k < 2 ^ (w (s + 1) + t) := by
          rw [Finset.mem_Icc] at hk_mem
          calc k ≤ (ℓ + 1) * 2 ^ t - 1 := hk_mem.2
            _ < (ℓ + 1) * 2 ^ t := Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _)
                (Nat.two_pow_pos t)) zero_lt_one
            _ ≤ 2 ^ w (s + 1) * 2 ^ t := Nat.mul_le_mul_right _ hℓ
            _ = 2 ^ (w (s + 1) + t) := (pow_add 2 (w (s + 1)) t).symm
        have hidx : k * 2 ^ (m - w (s + 1) - t) < 2 ^ m :=
          fastVecIdx_lt (by omega : w (s + 1) + t ≤ m) hk_lt
        have hne : m - w (s + 1) - t ≠ m - w (s + 1) - (v' + 2) := by omega
        dsimp only [fastInnerLoop]
        rw [fastRead_lt _ hidx, fastUpdateOddSlice_apply_ne _ _ _ _ _ _ hk_odd hne hidx,
          ← fastRead_lt st.2 hidx]
        exact hhi_ih t ℓ k (by omega) ht2 htm hℓ hk_mem hk_odd

private lemma fastRedCBCDBDVec_inv (m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w) (s : ℕ) :
    (∀ j ≤ s, (fastRedCBCDBDVec m γ w s).1 j = redCBCDBDCoeff m γ w j) ∧
      FastVecInv m γ w (redCBCDBDCoeff m γ w) s (fastRedCBCDBDVec m γ w s).2 := by
  induction s with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fastInitLoop_inv m γ w (m - w 0) le_rfl⟩
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ s ih =>
    rcases ih with ⟨hz_ih, hu_ih⟩
    dsimp only [fastRedCBCDBDVec]
    split_ifs with hws
    · have hloop := fastInnerLoop_spec m γ hw s hws _ hu_ih (m - w (s + 1)) le_rfl
      refine ⟨fun j hj ↦ ?_, hloop.2.1⟩
      dsimp only
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [Function.update_self, hloop.1, redCBCDBDCoeff_succ,
          ite_eq_left_iff.mpr fun h ↦ absurd hws h]
      · rw [Function.update_of_ne (by omega : j ≠ s + 1)]
        exact hz_ih j (by omega)
    · refine ⟨fun j hj ↦ ?_, fun t _ _ ht2 ht_le ↦ by omega⟩
      dsimp only
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [Function.update_self, redCBCDBDCoeff_of_le m γ w (by omega)]
      · rw [Function.update_of_ne (by omega : j ≠ s + 1)]
        exact hz_ih j (by omega)

/-- **Equivalence of Algorithm 2 and Algorithm 1**: for every `d, m`, `γ`, and monotone `w`, the
repaired fast
algorithm produces the exact same generating vector `fastRedCBCDBD d m γ w = redCBCDBD d m γ w`. -/
theorem fastRedCBCDBD_eq_redCBCDBD (d m : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hw : Monotone w) :
    fastRedCBCDBD d m γ w = redCBCDBD d m γ w := by
  ext j
  rw [fastRedCBCDBD, redCBCDBD_apply, (fastRedCBCDBDVec_inv m γ hw j.1).1 j.1 le_rfl]

/-! ### 3. Computational Complexity Analysis -/

/-- Loop-evaluation operation count (up to an `O(1)` factor per inner step) of the inner loop
at 0-based coordinate `s` in Algorithm 2. -/
def fastInnerOps (m : ℕ) (w : ℕ → ℕ) (s : ℕ) : ℕ :=
  ∑ v ∈ Finset.Icc 2 (m - w s),
    (2 * ∑ t ∈ Finset.Icc v (m - w s), 2 ^ (w s + t - 1) + 2 ^ (w s + v - 1))

/-- Loop-evaluation operation count (up to an `O(1)` factor per inner step) of Algorithm 2 for
dimension `d` and `N = 2^m`. -/
def fastRedCBCDBDOps (d m : ℕ) (w : ℕ → ℕ) : ℕ :=
  if 0 < effectiveDim d m w then
    (∑ t ∈ Finset.Icc 2 (m - w 0), 2 ^ (w 0 + t - 1)) +
      ∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, fastInnerOps m w s
  else 0

/-- Workspace memory size `2^m` (storing `u(1), ..., u(2^m - 1)`) required by Algorithm 2. -/
def fastRedCBCDBDMem (m : ℕ) : ℕ :=
  Fintype.card (Fin (2 ^ m))

lemma fastRedCBCDBDMem_eq (m : ℕ) : fastRedCBCDBDMem m = 2 ^ m :=
  Fintype.card_fin (2 ^ m)

private lemma sum_Icc_two_pow_le {w_s : ℕ} (a b m : ℕ) (ha : 1 ≤ a) (hm : w_s + b ≤ m) :
    (∑ t ∈ Finset.Icc a b, 2 ^ (w_s + t - 1)) ≤ 2 ^ m := by
  have hsub : Finset.image (fun t ↦ w_s + t - 1) (Finset.Icc a b) ⊆ Finset.range m := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun t ↦ w_s + t - 1) (Finset.Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    dsimp only at heq
    omega
  calc (∑ t ∈ Finset.Icc a b, 2 ^ (w_s + t - 1))
      = ∑ k ∈ Finset.image (fun t ↦ w_s + t - 1) (Finset.Icc a b), 2 ^ k := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
          Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ m - 1 := by
          have := Nat.geomSum_eq (by norm_num : 2 ≤ 2) m
          simpa using this
    _ ≤ 2 ^ m := Nat.sub_le _ _

/-- Explicit linear upper bound on `fastRedCBCDBDOps d m w` matching Theorem 5. -/
theorem fastRedCBCDBDOps_le (d m : ℕ) {w : ℕ → ℕ} (hw : Monotone w) :
    fastRedCBCDBDOps d m w ≤
      2 * (effectiveDim d m w * 2 ^ m +
        ∑ s ∈ Finset.range (effectiveDim d m w), (m - w s) * 2 ^ m) := by
  rw [fastRedCBCDBDOps]
  split_ifs with hpos
  · have hlt_eff : ∀ s ∈ Finset.range (effectiveDim d m w), w s < m := fun s hs ↦
      (lt_effectiveDim_iff hw ⟨s, lt_of_lt_of_le (Finset.mem_range.mp hs)
        (effectiveDim_le d m w)⟩).mp (Finset.mem_range.mp hs)
    have h0_lt : w 0 < m := hlt_eff 0 (Finset.mem_range.mpr hpos)
    have hinit : (∑ t ∈ Finset.Icc 2 (m - w 0), 2 ^ (w 0 + t - 1)) ≤ 2 ^ m := by
      rcases le_or_gt 2 (m - w 0) with h2 | hlt2
      · exact sum_Icc_two_pow_le 2 (m - w 0) m (by norm_num) (by omega)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hinit_le : (∑ t ∈ Finset.Icc 2 (m - w 0), 2 ^ (w 0 + t - 1)) ≤
        effectiveDim d m w * 2 ^ m :=
      hinit.trans (Nat.le_mul_of_pos_left _ hpos)
    have hinner : ∀ s ∈ (Finset.range (effectiveDim d m w)).erase 0,
        fastInnerOps m w s ≤ 2 * ((m - w s) * 2 ^ m) + 2 ^ m := by
      intro s hs
      have hws : w s < m := hlt_eff s (Finset.mem_of_mem_erase hs)
      rw [fastInnerOps, Finset.sum_add_distrib]
      have hpart1 :
          (∑ v ∈ Finset.Icc 2 (m - w s),
            2 * ∑ t ∈ Finset.Icc v (m - w s), 2 ^ (w s + t - 1)) ≤
              2 * ((m - w s) * 2 ^ m) := by
        calc ∑ v ∈ Finset.Icc 2 (m - w s),
                2 * ∑ t ∈ Finset.Icc v (m - w s), 2 ^ (w s + t - 1)
            ≤ ∑ _v ∈ Finset.Icc 2 (m - w s), (2 * 2 ^ m) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                rw [Finset.mem_Icc] at hv
                exact Nat.mul_le_mul_left 2
                  (sum_Icc_two_pow_le v (m - w s) m (by omega) (by omega))
          _ = (Finset.Icc 2 (m - w s)).card * (2 * 2 ^ m) := by simp
          _ ≤ (m - w s) * (2 * 2 ^ m) := by
                refine Nat.mul_le_mul_right _ ?_
                rw [Nat.card_Icc]; omega
          _ = 2 * ((m - w s) * 2 ^ m) := by ring
      have hpart2 : (∑ v ∈ Finset.Icc 2 (m - w s), 2 ^ (w s + v - 1)) ≤ 2 ^ m := by
        rcases le_or_gt 2 (m - w s) with h2 | hlt2
        · exact sum_Icc_two_pow_le 2 (m - w s) m (by norm_num) (by omega)
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      exact Nat.add_le_add hpart1 hpart2
    have hsum_er1 :
        (∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, 2 ^ m) ≤
          effectiveDim d m w * 2 ^ m := by
      calc ∑ _s ∈ (Finset.range (effectiveDim d m w)).erase 0, 2 ^ m
          = ((Finset.range (effectiveDim d m w)).erase 0).card * 2 ^ m := by simp
        _ ≤ (Finset.range (effectiveDim d m w)).card * 2 ^ m :=
            Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
        _ = effectiveDim d m w * 2 ^ m := by rw [Finset.card_range]
    have hsum_er2 :
        (∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, (m - w s) * 2 ^ m) ≤
          ∑ s ∈ Finset.range (effectiveDim d m w), (m - w s) * 2 ^ m :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    calc (∑ t ∈ Finset.Icc 2 (m - w 0), 2 ^ (w 0 + t - 1)) +
            ∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, fastInnerOps m w s
        ≤ effectiveDim d m w * 2 ^ m +
            ∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0,
              (2 * ((m - w s) * 2 ^ m) + 2 ^ m) :=
            Nat.add_le_add hinit_le (Finset.sum_le_sum hinner)
      _ = effectiveDim d m w * 2 ^ m +
            ((2 * ∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, (m - w s) * 2 ^ m) +
              ∑ s ∈ (Finset.range (effectiveDim d m w)).erase 0, 2 ^ m) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * (effectiveDim d m w * 2 ^ m +
              ∑ s ∈ Finset.range (effectiveDim d m w), (m - w s) * 2 ^ m) := by
            omega
  · simp

/-- **Theorem 5**: computational cost and memory complexity of
Algorithm 2, expressed asymptotically across `(d, m) : ℕ × ℕ`
via `Asymptotics.IsBigO`. -/
theorem thm_cost_redcbcdbd {w : ℕ → ℕ} (hw : Monotone w) :
    Asymptotics.IsBigO Filter.atTop
      (fun p : ℕ × ℕ ↦ (fastRedCBCDBDOps p.1 p.2 w : ℝ))
      (fun p : ℕ × ℕ ↦
        (effectiveDim p.1 p.2 w : ℝ) * (2 : ℝ) ^ p.2 +
          ∑ s ∈ Finset.range (effectiveDim p.1 p.2 w), ((p.2 - w s : ℕ) : ℝ) * (2 : ℝ) ^ p.2) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun m : ℕ ↦ (fastRedCBCDBDMem m : ℝ)) (fun m : ℕ ↦ (2 : ℝ) ^ m) := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨2, Filter.Eventually.of_forall fun ⟨d, m⟩ ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun m ↦ ?_⟩⟩
  · have hle : (fastRedCBCDBDOps d m w : ℝ) ≤
        2 * ((effectiveDim d m w : ℝ) * (2 : ℝ) ^ m +
          ∑ s ∈ Finset.range (effectiveDim d m w), ((m - w s : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
      exact_mod_cast fastRedCBCDBDOps_le d m hw
    have hrhs_nn : 0 ≤ (effectiveDim d m w : ℝ) * (2 : ℝ) ^ m +
        ∑ s ∈ Finset.range (effectiveDim d m w), ((m - w s : ℕ) : ℝ) * (2 : ℝ) ^ m := by
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    exact hle
  · rw [fastRedCBCDBDMem_eq]
    simp [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]

end Papers.arxiv_2211_12237

