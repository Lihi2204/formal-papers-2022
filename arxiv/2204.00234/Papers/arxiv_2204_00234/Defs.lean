module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat and Joan-C. Lario,
   "Periodicity of power Fibonacci sequences modulus a Fibonacci number", arXiv:2204.00234 (v1),
   https://arxiv.org/abs/2204.00234v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Power Fibonacci Sequences Modulo a Fibonacci Number: Basic Definitions and Preliminaries

Formalization of Section 1 (Introduction) of Josep M. Brunat and Joan-C. Lario,
*Periodicity of power Fibonacci sequences modulus a Fibonacci number* (`arXiv:2204.00234v1`,
`main.tex`, lines 71–117).

## Main declarations

- **Normalized power Fibonacci residues**:
  - `fibPowMod`: the normalized residue $\rho_i(F_j, e) \in \{0, \dots, F_j - 1\}$ of $F_i^e$
    modulo $F_j$ (and $F_i^e$ when $j = 0$).
  - `fibPowMod_def`, `fibPowMod_zero_index`, `fibPowMod_zero_mod`,
    `fibPowMod_zero_exp`, `fibPowMod_lt`, `fibPowMod_le_pred`, `fibPowMod_modEq`,
    `fibPowMod_eq_iff`, `fibPowMod_add_exp`, `fibPowMod_mul_exp`,
    `fibPowMod_mul_exp_left`: basic bounds, modular characterization, and exponent arithmetic.
- **Minimum periods**:
  - `fibMinPeriod`: the minimum positive period $\pi(F_j, e)$ of `fibPowMod j e` (and `0`
    if no positive period exists).
  - `fibMinPeriod_def`, `fibMinPeriod_pos_of_exists`, `periodic_fibPowMod_of_exists`,
    `fibMinPeriod_le_of_periodic`, `periodic_fibPowMod_mul`,
    `fibMinPeriod_dvd_of_periodic`, `exists_pos_periodic_fibPowMod`, `fibMinPeriod_pos`,
    `periodic_fibPowMod`, `periodic_fibPowMod_iff`, `fibMinPeriod_eq_iff`,
    `fibMinPeriod_eq_of_periodic_of_forall_dvd`, `periodic_fibPowMod_mul_exp`,
    `fibMinPeriod_mul_exp_dvd`: unconditional periodicity for $j \ge 1$ and divisibility laws
    for $\pi(F_j, e)$.
- **Small-$j$ boundary cases ($j \in \{0, 1, 2, 3\}$)**:
  - `fib_pow_lt_fib_succ_pow`, `not_periodic_fibPowMod_zero`,
    `fibMinPeriod_zero_of_pos`: non-periodicity for $j = 0$ and $e \ge 1$.
  - `fibPowMod_one`, `fibPowMod_two`, `fibMinPeriod_one`, `fibMinPeriod_two`,
    `fibPowMod_three`, `fibMinPeriod_three`: explicit sequences and periods for $j = 1, 2,
    3$.
- **Fundamental Fibonacci identities and Binet's formula**:
  - `Nat.fib_gcd` (Mathlib): strong divisibility $\gcd(F_n, F_m) = F_{\gcd(n, m)}$.
  - `fib_add_eq_pred_mul_add_mul_succ`: addition identity $F_{n + m} = F_{n - 1} F_m +
    F_n F_{m + 1}$ for $n \ge 1$.
  - `fib_sq_sub_fib_sub_mul_fib_add`: Catalan's identity.
  - `fib_sq_sub_fib_pred_mul_fib_succ`: Cassini's identity.
  - `cast_fib_real_eq_binet`: Binet's formula over `ℝ`.

## Source correspondence

Corresponds to Section 1 (`\label{s introduction}`, lines 71–117) of
`main.tex`:
- Power Fibonacci sequence $\mathcal{F}^e(F_j)$ and normalized residues $\rho_i(F_j, e)$
  (lines 76–89): `fibPowMod`, `fibPowMod_lt`, `fibPowMod_le_pred`,
  `fibPowMod_modEq`, `fibPowMod_eq_iff`, `fibPowMod_add_exp`, `fibPowMod_mul_exp`,
  `fibPowMod_mul_exp_left`.
- Periodicity, minimum period $\pi(F_j, e)$, and divisibility (line 90): `fibMinPeriod`,
  `periodic_fibPowMod_mul`, `fibMinPeriod_dvd_of_periodic`,
  `exists_pos_periodic_fibPowMod`, `fibMinPeriod_pos`, `periodic_fibPowMod`,
  `periodic_fibPowMod_iff`, `fibMinPeriod_mul_exp_dvd`.
- Boundary cases $j = 0, 1, 2, 3$ (lines 92–98): `fib_pow_lt_fib_succ_pow`,
  `not_periodic_fibPowMod_zero`, `fibMinPeriod_zero_of_pos`, `fibPowMod_one`,
  `fibPowMod_two`, `fibMinPeriod_one`, `fibMinPeriod_two`, `fibPowMod_three`,
  `fibMinPeriod_three`.
- Equation `\eqref{gcd}` (`\label{gcd}`, line 105): Mathlib's `Nat.fib_gcd`.
- Equation `\eqref{m+n}` (`\label{m+n}`, line 106): `fib_add_eq_pred_mul_add_mul_succ`.
- Equation `\eqref{catalan}` (`\label{catalan}`, line 107): `fib_sq_sub_fib_sub_mul_fib_add`.
- Equation `\eqref{cassini}` (`\label{cassini}`, line 108): `fib_sq_sub_fib_pred_mul_fib_succ`.
- Binet's formula (lines 110–114): `cast_fib_real_eq_binet`.
-/

@[expose] public section

namespace Papers.arxiv_2204_00234

/-! ### Normalized power Fibonacci residues -/

/-- The normalized residue of `Nat.fib i ^ e` modulo `Nat.fib j` (equal to `Nat.fib i ^ e` when
`j = 0`). -/
def fibPowMod (j e i : ℕ) : ℕ :=
  (Nat.fib i ^ e) % Nat.fib j

/-- Definitional unfolding lemma for `fibPowMod`. -/
lemma fibPowMod_def (j e i : ℕ) : fibPowMod j e i = (Nat.fib i ^ e) % Nat.fib j :=
  rfl

/-- At index `0`, the power Fibonacci residue vanishes whenever `1 ≤ e`. -/
@[simp, grind =]
theorem fibPowMod_zero_index (j : ℕ) {e : ℕ} (he : 1 ≤ e) : fibPowMod j e 0 = 0 := by
  simp [fibPowMod, Nat.zero_pow he]

/-- Modulo `Nat.fib 0 = 0`, `fibPowMod 0 e i` equals `Nat.fib i ^ e`. -/
@[simp, grind =]
theorem fibPowMod_zero_mod (e i : ℕ) : fibPowMod 0 e i = Nat.fib i ^ e := by
  simp [fibPowMod]

/-- For exponent `0` and modulus index `3 ≤ j`, every residue equals `1`. -/
@[simp, grind =]
theorem fibPowMod_zero_exp {j : ℕ} (hj : 3 ≤ j) (i : ℕ) : fibPowMod j 0 i = 1 := by
  have hlt : 1 < Nat.fib j := by
    calc
      1 < Nat.fib 3 := by decide
      _ ≤ Nat.fib j := Nat.fib_mono hj
  simp [fibPowMod, Nat.mod_eq_of_lt hlt]

/-- For `1 ≤ j`, `fibPowMod j e i` lies strictly below `Nat.fib j`. -/
theorem fibPowMod_lt {j : ℕ} (hj : 1 ≤ j) (e i : ℕ) : fibPowMod j e i < Nat.fib j :=
  Nat.mod_lt _ (Nat.fib_pos.mpr hj)

/-- For `1 ≤ j`, `fibPowMod j e i` is at most `Nat.fib j - 1`. -/
theorem fibPowMod_le_pred {j : ℕ} (hj : 1 ≤ j) (e i : ℕ) : fibPowMod j e i ≤ Nat.fib j - 1 :=
  Nat.le_sub_one_of_lt (fibPowMod_lt hj e i)

/-- The residue `fibPowMod j e i` is congruent to `Nat.fib i ^ e` modulo `Nat.fib j`. -/
theorem fibPowMod_modEq (j e i : ℕ) : fibPowMod j e i ≡ Nat.fib i ^ e [MOD Nat.fib j] :=
  Nat.mod_modEq (Nat.fib i ^ e) (Nat.fib j)

/-- For `1 ≤ j`, `fibPowMod j e i = r` holds if and only if `r < Nat.fib j` and
`r ≡ Nat.fib i ^ e [MOD Nat.fib j]`. -/
theorem fibPowMod_eq_iff {j e i r : ℕ} (hj : 1 ≤ j) :
    fibPowMod j e i = r ↔ r < Nat.fib j ∧ r ≡ Nat.fib i ^ e [MOD Nat.fib j] := by
  constructor
  · rintro rfl
    exact ⟨fibPowMod_lt hj e i, fibPowMod_modEq j e i⟩
  · rintro ⟨hr, hmod⟩
    rw [fibPowMod, ← hmod, Nat.mod_eq_of_lt hr]

/-- Termwise product modulo `Nat.fib j` adds exponents:
`(fibPowMod j e₁ i * fibPowMod j e₂ i) % Nat.fib j = fibPowMod j (e₁ + e₂) i`. -/
theorem fibPowMod_add_exp (j e₁ e₂ i : ℕ) :
    (fibPowMod j e₁ i * fibPowMod j e₂ i) % Nat.fib j = fibPowMod j (e₁ + e₂) i := by
  simp only [fibPowMod, ← Nat.mul_mod, pow_add]

/-- Raising `fibPowMod j e i` to the `q`-th power modulo `Nat.fib j` multiplies the exponent by
`q` on the right. -/
theorem fibPowMod_mul_exp (j e q i : ℕ) :
    (fibPowMod j e i ^ q) % Nat.fib j = fibPowMod j (e * q) i := by
  simp only [fibPowMod, ← Nat.pow_mod, pow_mul]

/-- Raising `fibPowMod j e i` to the `q`-th power modulo `Nat.fib j` multiplies the exponent by
`q` on the left. -/
theorem fibPowMod_mul_exp_left (j q e i : ℕ) :
    (fibPowMod j e i ^ q) % Nat.fib j = fibPowMod j (q * e) i := by
  rw [Nat.mul_comm q e, fibPowMod_mul_exp]

/-! ### Periodicity and minimum period -/

/-- The minimum positive period of `fibPowMod j e`, or `0` if `fibPowMod j e` has no positive
period. -/
noncomputable def fibMinPeriod (j e : ℕ) : ℕ :=
  sInf {p : ℕ | 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p}

/-- Definitional unfolding lemma for `fibMinPeriod`. -/
lemma fibMinPeriod_def (j e : ℕ) :
    fibMinPeriod j e = sInf {p : ℕ | 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p} :=
  rfl

/-- If `fibPowMod j e` admits a positive period, then `1 ≤ fibMinPeriod j e`. -/
theorem fibMinPeriod_pos_of_exists {j e : ℕ}
    (hex : ∃ p, 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p) : 1 ≤ fibMinPeriod j e := by
  have hne : {p : ℕ | 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p}.Nonempty := by
    simpa [Set.Nonempty] using hex
  exact (Nat.sInf_mem hne).1

/-- If `fibPowMod j e` admits a positive period, then `fibMinPeriod j e` is a period of
`fibPowMod j e`. -/
theorem periodic_fibPowMod_of_exists {j e : ℕ}
    (hex : ∃ p, 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p) :
    Function.Periodic (fibPowMod j e) (fibMinPeriod j e) := by
  have hne : {p : ℕ | 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p}.Nonempty := by
    simpa [Set.Nonempty] using hex
  exact (Nat.sInf_mem hne).2

/-- Every positive period of `fibPowMod j e` is at least `fibMinPeriod j e`. -/
theorem fibMinPeriod_le_of_periodic {j e p : ℕ} (hp : 1 ≤ p)
    (hper : Function.Periodic (fibPowMod j e) p) : fibMinPeriod j e ≤ p :=
  Nat.sInf_le ⟨hp, hper⟩

/-- Any nonnegative integer multiple of a period of `fibPowMod j e` is also a period. -/
theorem periodic_fibPowMod_mul {j e p : ℕ} (hper : Function.Periodic (fibPowMod j e) p) (q : ℕ) :
    Function.Periodic (fibPowMod j e) (q * p) :=
  hper.nat_mul q

/-- The minimum period `fibMinPeriod j e` divides every period of `fibPowMod j e`. -/
theorem fibMinPeriod_dvd_of_periodic {j e p : ℕ}
    (hper : Function.Periodic (fibPowMod j e) p) : fibMinPeriod j e ∣ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact dvd_zero _
  · have hex : ∃ q, 1 ≤ q ∧ Function.Periodic (fibPowMod j e) q := ⟨p, hp, hper⟩
    set π := fibMinPeriod j e
    have hπ_pos : 1 ≤ π := fibMinPeriod_pos_of_exists hex
    have hπ_per : Function.Periodic (fibPowMod j e) π := periodic_fibPowMod_of_exists hex
    have hmod_per : Function.Periodic (fibPowMod j e) (p % π) := by
      intro i
      have hmul := (periodic_fibPowMod_mul hπ_per (p / π)) (i + p % π)
      rw [← hmul, add_assoc, Nat.mod_add_div' p π, hper i]
    have hmod_zero : p % π = 0 := by
      by_contra hne
      have hle : π ≤ p % π := fibMinPeriod_le_of_periodic (Nat.pos_of_ne_zero hne) hmod_per
      exact Nat.not_le_of_gt (Nat.mod_lt p hπ_pos) hle
    exact Nat.dvd_of_mod_eq_zero hmod_zero

/-- Forward propagation of Fibonacci congruences from two consecutive indices. -/
private lemma fib_modEq_add_of_step {a p m : ℕ} (h0 : Nat.fib a ≡ Nat.fib (a + p) [MOD m])
    (h1 : Nat.fib (a + 1) ≡ Nat.fib (a + 1 + p) [MOD m]) :
    ∀ k : ℕ, Nat.fib (a + k) ≡ Nat.fib (a + k + p) [MOD m] := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more k ih0 ih1 =>
    have ih1' : Nat.fib (a + k + 1) ≡ Nat.fib (a + k + p + 1) [MOD m] := by
      rwa [show a + k + 1 = a + (k + 1) by omega, show a + k + p + 1 = a + (k + 1) + p by omega]
    rw [show a + (k + 2) = a + k + 2 by omega, show a + k + 2 + p = a + k + p + 2 by omega,
      Nat.fib_add_two, Nat.fib_add_two]
    exact ih0.add ih1'

/-- Backward propagation of Fibonacci congruences from two consecutive indices. -/
private lemma fib_modEq_sub_of_step {a p m : ℕ} (h0 : Nat.fib a ≡ Nat.fib (a + p) [MOD m])
    (h1 : Nat.fib (a + 1) ≡ Nat.fib (a + 1 + p) [MOD m]) :
    ∀ d : ℕ, d ≤ a →
      Nat.fib (a - d) ≡ Nat.fib (a - d + p) [MOD m] ∧
        Nat.fib (a - d + 1) ≡ Nat.fib (a - d + 1 + p) [MOD m] := by
  intro d hd
  induction d with
  | zero => exact ⟨h0, h1⟩
  | succ d ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hd)
    have hsub1 : a - (d + 1) + 1 = a - d := by omega
    have hsub2 : a - (d + 1) + 2 = a - d + 1 := by omega
    have hsum :
        Nat.fib (a - (d + 1)) + Nat.fib (a - d) ≡
          Nat.fib (a - (d + 1) + p) + Nat.fib (a - d + p) [MOD m] := by
      have hl : Nat.fib (a - (d + 1)) + Nat.fib (a - d) = Nat.fib (a - d + 1) := by
        rw [← hsub1, ← Nat.fib_add_two, hsub2]
      have hr : Nat.fib (a - (d + 1) + p) + Nat.fib (a - d + p) = Nat.fib (a - d + 1 + p) := by
        rw [show a - d + p = a - (d + 1) + p + 1 by omega,
          show a - d + 1 + p = a - (d + 1) + p + 2 by omega, Nat.fib_add_two]
      rw [hl, hr]
      exact ih2
    exact ⟨Nat.ModEq.add_right_cancel ih1 hsum, by simpa [hsub1] using ih1⟩

/-- For every `1 ≤ j` and `e : ℕ`, the sequence `fibPowMod j e` admits a positive period. -/
theorem exists_pos_periodic_fibPowMod {j : ℕ} (hj : 1 ≤ j) (e : ℕ) :
    ∃ p, 1 ≤ p ∧ Function.Periodic (fibPowMod j e) p := by
  have hm : 0 < Nat.fib j := Nat.fib_pos.mpr hj
  let g : ℕ → Fin (Nat.fib j) × Fin (Nat.fib j) := fun i ↦
    (⟨Nat.fib i % Nat.fib j, Nat.mod_lt _ hm⟩,
      ⟨Nat.fib (i + 1) % Nat.fib j, Nat.mod_lt _ hm⟩)
  obtain ⟨x, y, hne, hxy⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hordered : ∃ a b, a < b ∧ g a = g b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, hlt, hxy⟩
    · exact ⟨y, x, hgt, hxy.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hordered
  have h0_val : Nat.fib a % Nat.fib j = Nat.fib b % Nat.fib j :=
    congrArg (fun z ↦ z.1.val) heq
  have h1_val : Nat.fib (a + 1) % Nat.fib j = Nat.fib (b + 1) % Nat.fib j :=
    congrArg (fun z ↦ z.2.val) heq
  refine ⟨b - a, Nat.sub_pos_of_lt hab, fun i ↦ ?_⟩
  have h0 : Nat.fib a ≡ Nat.fib (a + (b - a)) [MOD Nat.fib j] := by
    rw [Nat.add_sub_cancel' hab.le]
    exact h0_val
  have h1 : Nat.fib (a + 1) ≡ Nat.fib (a + 1 + (b - a)) [MOD Nat.fib j] := by
    rw [show a + 1 + (b - a) = b + 1 by omega]
    exact h1_val
  have hfib : Nat.fib i ≡ Nat.fib (i + (b - a)) [MOD Nat.fib j] := by
    rcases le_or_gt i a with hia | hai
    · have hback := (fib_modEq_sub_of_step h0 h1 (a - i) (Nat.sub_le a i)).1
      rwa [Nat.sub_sub_self hia] at hback
    · have hfwd := fib_modEq_add_of_step h0 h1 (i - a)
      rwa [Nat.add_sub_cancel' hai.le] at hfwd
  exact (hfib.pow e).symm

/-- For every `1 ≤ j` and `e : ℕ`, the minimum period `fibMinPeriod j e` is at least `1`. -/
theorem fibMinPeriod_pos {j : ℕ} (hj : 1 ≤ j) (e : ℕ) : 1 ≤ fibMinPeriod j e :=
  fibMinPeriod_pos_of_exists (exists_pos_periodic_fibPowMod hj e)

/-- For every `1 ≤ j` and `e : ℕ`, `fibPowMod j e` is periodic with period `fibMinPeriod j e`. -/
theorem periodic_fibPowMod {j : ℕ} (hj : 1 ≤ j) (e : ℕ) :
    Function.Periodic (fibPowMod j e) (fibMinPeriod j e) :=
  periodic_fibPowMod_of_exists (exists_pos_periodic_fibPowMod hj e)

/-- For `1 ≤ j`, `p` is a period of `fibPowMod j e` if and only if `fibMinPeriod j e ∣ p`. -/
theorem periodic_fibPowMod_iff {j : ℕ} (hj : 1 ≤ j) (e p : ℕ) :
    Function.Periodic (fibPowMod j e) p ↔ fibMinPeriod j e ∣ p := by
  constructor
  · exact fibMinPeriod_dvd_of_periodic
  · rintro ⟨q, rfl⟩
    rw [mul_comm]
    exact periodic_fibPowMod_mul (periodic_fibPowMod hj e) q

/-- Characterization of `fibMinPeriod j e = p` for `1 ≤ p`: `p` is a period and no integer `d`
with `1 ≤ d < p` is a period. -/
theorem fibMinPeriod_eq_iff {j e p : ℕ} (hp : 1 ≤ p) :
    fibMinPeriod j e = p ↔
      Function.Periodic (fibPowMod j e) p ∧
        ∀ d, 1 ≤ d → d < p → ¬ Function.Periodic (fibPowMod j e) d := by
  constructor
  · intro heq
    have hpos : 0 < fibMinPeriod j e := by omega
    have hne : ({q : ℕ | 1 ≤ q ∧ Function.Periodic (fibPowMod j e) q}).Nonempty :=
      Nat.nonempty_of_pos_sInf hpos
    have hper : Function.Periodic (fibPowMod j e) (fibMinPeriod j e) :=
      periodic_fibPowMod_of_exists hne
    refine ⟨heq ▸ hper, fun d hd hlt hdper ↦ ?_⟩
    have hle := fibMinPeriod_le_of_periodic hd hdper
    omega
  · rintro ⟨hper, hmin⟩
    have hle : fibMinPeriod j e ≤ p := fibMinPeriod_le_of_periodic hp hper
    have hex : ∃ q, 1 ≤ q ∧ Function.Periodic (fibPowMod j e) q := ⟨p, hp, hper⟩
    have hpos : 1 ≤ fibMinPeriod j e := fibMinPeriod_pos_of_exists hex
    have hper_min : Function.Periodic (fibPowMod j e) (fibMinPeriod j e) :=
      periodic_fibPowMod_of_exists hex
    apply le_antisymm hle
    by_contra hlt
    exact hmin (fibMinPeriod j e) hpos (Nat.lt_of_not_ge hlt) hper_min

/-- If `1 ≤ p` is a period of `fibPowMod j e` and no proper positive divisor `d ∣ p` (`1 ≤ d < p`)
is a period, then `fibMinPeriod j e = p`. -/
theorem fibMinPeriod_eq_of_periodic_of_forall_dvd {j e p : ℕ} (hp : 1 ≤ p)
    (hper : Function.Periodic (fibPowMod j e) p)
    (hmin : ∀ d, d ∣ p → 1 ≤ d → d < p → ¬ Function.Periodic (fibPowMod j e) d) :
    fibMinPeriod j e = p := by
  have hex : ∃ q, 1 ≤ q ∧ Function.Periodic (fibPowMod j e) q := ⟨p, hp, hper⟩
  have hle : fibMinPeriod j e ≤ p := fibMinPeriod_le_of_periodic hp hper
  have hdvd : fibMinPeriod j e ∣ p := fibMinPeriod_dvd_of_periodic hper
  have hpos : 1 ≤ fibMinPeriod j e := fibMinPeriod_pos_of_exists hex
  have hper_min : Function.Periodic (fibPowMod j e) (fibMinPeriod j e) :=
    periodic_fibPowMod_of_exists hex
  apply le_antisymm hle
  by_contra hlt
  exact hmin (fibMinPeriod j e) hdvd hpos (Nat.lt_of_not_ge hlt) hper_min

/-- Any period of `fibPowMod j e` is also a period of `fibPowMod j (q * e)`. -/
theorem periodic_fibPowMod_mul_exp {j e q p : ℕ}
    (hper : Function.Periodic (fibPowMod j e) p) :
    Function.Periodic (fibPowMod j (q * e)) p := by
  intro i
  rw [← fibPowMod_mul_exp_left j q e (i + p), hper i, fibPowMod_mul_exp_left]

/-! ### Small-`j` boundary cases (`j = 0, 1, 2, 3`) -/

/-- For `2 ≤ i` and `1 ≤ e`, `Nat.fib i ^ e < Nat.fib (i + 1) ^ e`. -/
theorem fib_pow_lt_fib_succ_pow {i e : ℕ} (hi : 2 ≤ i) (he : 1 ≤ e) :
    Nat.fib i ^ e < Nat.fib (i + 1) ^ e :=
  Nat.pow_lt_pow_left (Nat.fib_lt_fib_succ hi) (Nat.ne_of_gt he)

/-- For `1 ≤ e`, `fibPowMod 0 e` has no period `p ≥ 1`. -/
theorem not_periodic_fibPowMod_zero {e p : ℕ} (he : 1 ≤ e) (hp : 1 ≤ p) :
    ¬ Function.Periodic (fibPowMod 0 e) p := by
  intro hper
  have heq : fibPowMod 0 e (2 + p) = fibPowMod 0 e 2 := hper 2
  simp only [fibPowMod_zero_mod] at heq
  have hlt : Nat.fib 2 ^ e < Nat.fib 3 ^ e := fib_pow_lt_fib_succ_pow le_rfl he
  have hmono : Nat.fib 3 ^ e ≤ Nat.fib (2 + p) ^ e :=
    Nat.pow_le_pow_left (Nat.fib_mono (by omega)) e
  omega

/-- For `1 ≤ e`, `fibMinPeriod 0 e = 0`. -/
@[simp, grind =]
theorem fibMinPeriod_zero_of_pos {e : ℕ} (he : 1 ≤ e) : fibMinPeriod 0 e = 0 := by
  rw [fibMinPeriod_def]
  have hempty : {p : ℕ | 1 ≤ p ∧ Function.Periodic (fibPowMod 0 e) p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hp ↦ not_periodic_fibPowMod_zero he hp
  rw [hempty, Nat.sInf_empty]

/-- For all `j`, `e`, and `q`, the minimum period satisfies
`fibMinPeriod j (q * e) ∣ fibMinPeriod j e`. -/
theorem fibMinPeriod_mul_exp_dvd (j e q : ℕ) :
    fibMinPeriod j (q * e) ∣ fibMinPeriod j e := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · simp [fibMinPeriod_zero_of_pos he]
  · exact fibMinPeriod_dvd_of_periodic (periodic_fibPowMod_mul_exp (periodic_fibPowMod hj e))

/-- For `j = 1`, every term of `fibPowMod 1 e` equals `0`. -/
@[simp, grind =]
theorem fibPowMod_one (e i : ℕ) : fibPowMod 1 e i = 0 := by
  simp [fibPowMod, Nat.mod_one]

/-- For `j = 2`, every term of `fibPowMod 2 e` equals `0`. -/
@[simp, grind =]
theorem fibPowMod_two (e i : ℕ) : fibPowMod 2 e i = 0 := by
  simp [fibPowMod, Nat.mod_one]

/-- For `j = 1`, the minimum period equals `1`. -/
@[simp, grind =]
theorem fibMinPeriod_one (e : ℕ) : fibMinPeriod 1 e = 1 := by
  rw [fibMinPeriod_eq_iff le_rfl]
  refine ⟨fun i ↦ by simp, fun d hd hlt ↦ by omega⟩

/-- For `j = 2`, the minimum period equals `1`. -/
@[simp, grind =]
theorem fibMinPeriod_two (e : ℕ) : fibMinPeriod 2 e = 1 := by
  rw [fibMinPeriod_eq_iff le_rfl]
  refine ⟨fun i ↦ by simp, fun d hd hlt ↦ by omega⟩

private lemma fib_mod_two (i : ℕ) : Nat.fib i % 2 = if i % 3 = 0 then 0 else 1 := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i ih0 ih1 =>
    rw [Nat.fib_add_two, Nat.add_mod, ih0, ih1]
    split_ifs <;> omega

/-- For `j = 3` and `1 ≤ e`, `fibPowMod 3 e i` equals `0` when `3 ∣ i` and `1` otherwise. -/
theorem fibPowMod_three {e : ℕ} (he : 1 ≤ e) (i : ℕ) :
    fibPowMod 3 e i = if i % 3 = 0 then 0 else 1 := by
  have hfib3 : Nat.fib 3 = 2 := by decide
  rw [fibPowMod, hfib3, Nat.pow_mod, fib_mod_two]
  split_ifs with h
  · simp [Nat.zero_pow he]
  · simp

/-- For `j = 3` and `1 ≤ e`, the minimum period equals `3`. -/
@[simp, grind =]
theorem fibMinPeriod_three {e : ℕ} (he : 1 ≤ e) : fibMinPeriod 3 e = 3 := by
  rw [fibMinPeriod_eq_iff (by norm_num : 1 ≤ 3)]
  refine ⟨fun i ↦ ?_, fun d hd hlt hper ↦ ?_⟩
  · simp [fibPowMod_three he, Nat.add_mod_right]
  · interval_cases d
    · have h0 := hper 0
      simp [fibPowMod_three he] at h0
    · have h1 := hper 1
      simp [fibPowMod_three he] at h1

/-! ### Fundamental Fibonacci identities and Binet's formula -/

/-- Addition formula for Fibonacci numbers: for `1 ≤ n` and `m : ℕ`,
`Nat.fib (n + m) = Nat.fib (n - 1) * Nat.fib m + Nat.fib n * Nat.fib (m + 1)`. -/
theorem fib_add_eq_pred_mul_add_mul_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Nat.fib (n + m) = Nat.fib (n - 1) * Nat.fib m + Nat.fib n * Nat.fib (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.add_right_comm k 1 m]
  exact Nat.fib_add k m

/-- **Catalan's identity** for Fibonacci numbers: for `r ≤ n`,
`(Nat.fib n : ℤ) ^ 2 - (Nat.fib (n - r) : ℤ) * (Nat.fib (n + r) : ℤ) =
  (-1 : ℤ) ^ (n - r) * (Nat.fib r : ℤ) ^ 2`. -/
theorem fib_sq_sub_fib_sub_mul_fib_add {n r : ℕ} (hr : r ≤ n) :
    (Nat.fib n : ℤ) ^ 2 - (Nat.fib (n - r) : ℤ) * (Nat.fib (n + r) : ℤ) =
      (-1 : ℤ) ^ (n - r) * (Nat.fib r : ℤ) ^ 2 := by
  have hcat := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul ((n - r : ℕ) : ℤ) (r : ℤ)
  have h1 : ((n - r : ℕ) : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast Nat.sub_add_cancel hr
  have h2 : ((n - r : ℕ) : ℤ) + 2 * (r : ℤ) = ((n + r : ℕ) : ℤ) := by omega
  rw [h1, h2, Int.natAbs_natCast] at hcat
  simpa only [Int.fib_natCast] using hcat

/-- **Cassini's identity** for Fibonacci numbers: for `1 ≤ n`,
`(Nat.fib n : ℤ) ^ 2 - (Nat.fib (n - 1) : ℤ) * (Nat.fib (n + 1) : ℤ) = (-1 : ℤ) ^ (n - 1)`. -/
theorem fib_sq_sub_fib_pred_mul_fib_succ {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) ^ 2 - (Nat.fib (n - 1) : ℤ) * (Nat.fib (n + 1) : ℤ) = (-1 : ℤ) ^ (n - 1) := by
  simpa using fib_sq_sub_fib_sub_mul_fib_add hn

/-- **Binet's formula** for `Nat.fib` over `ℝ`. -/
theorem cast_fib_real_eq_binet (n : ℕ) :
    (Nat.fib n : ℝ) =
      (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 ∧
    (Nat.fib n : ℝ) =
      (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) /
        ((1 + Real.sqrt 5) / 2 - (1 - Real.sqrt 5) / 2) := by
  refine ⟨Real.coe_fib_eq n, ?_⟩
  have hdiff : (1 + Real.sqrt 5) / 2 - (1 - Real.sqrt 5) / 2 = Real.sqrt 5 := by ring
  rw [hdiff]
  exact Real.coe_fib_eq n

end Papers.arxiv_2204_00234
