module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Cardinality Estimate for Mutually Visible Lattice Pairs $\Omega$

This module formalizes Section 3 (`\label{SectionOmega}`) of *Visibility phenomena in hypercubes*
(`arXiv:2204.03147`), establishing the Möbius inversion formula for mutual visibility, the exact
congruent-pair formula and bounds in dimension $1$, the exact counting identity for `#Ω` (with the
diagonal $v = w$ subtracted explicitly), the Möbius Dirichlet series tail bound for
$\zeta(d)^{-1}$, the reusable binomial-harmonic error bound, and `LemmaEstimateOmega`.

## Main declarations

- `sum_moebius_dvd_eq_ite_isVisible`: Möbius indicator identity for mutual visibility (`eqMBS`).
- `congPairCount`, `congPairCount_eq`, `congPairCount_sub_bound`: 1D congruent-pair count $H_b$
  and sharp bounds $0 \le H_b - N^2 / b \le 3 N$.
- `card_visiblePairs_eq_sum_moebius`: exact Möbius sum formula for `#Ω` (`eqO2`).
- `realZeta_eq_tsum`, `one_lt_realZeta`, `realZeta_le_two`, `realZeta_sub_one_le`: basic
  estimates for $\zeta(d)$ ($d \ge 2$).
- `tsum_moebius_div_pow_eq_inv_realZeta`, `sum_moebius_div_pow_tail`: $\sum_{b \ge 1} \mu(b)
  b^{-d} = \zeta(d)^{-1}$ and its tail bound (`eqMTO4`).
- `sum_inv_nat_le_one_add_log`, `sum_inv_nat_pow_le_two`, `sum_binomial_harmonic_bound`:
  partial $p$-series bounds and reusable Möbius-binomial error estimate (`eqE11`, `eqE12`).
- `lemmaEstimateOmega`, `exists_card_visiblePairs_ge`: asymptotic formula for `#Ω`
  (`LemmaEstimateOmega`) and lower-bound corollary.

## Source correspondence

- `main.tex` (`arXiv:2204.03147`), Section 3 (`SectionOmega`,
  lines 1250–1370).
-/

@[expose] public section

namespace Papers.arxiv_2204_03147

/-! ### Möbius indicator formula (`eqMBS`) -/

/-- Möbius indicator formula for mutual visibility of distinct points $\mathbf{v}, \mathbf{w} \in
\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$: summing $\mu(b)$ over $1 \le b \le N$ dividing all
coordinates of $\mathbf{v} - \mathbf{w}$ yields $1$ if $\mathbf{v}, \mathbf{w}$ are mutually
visible and $0$ otherwise. -/
theorem sum_moebius_dvd_eq_ite_isVisible {d N : ℕ} {v w : Fin d → ℤ}
    (hv : v ∈ hypercubeLattice d N) (hw : w ∈ hypercubeLattice d N) (hne : v ≠ w) :
    ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ v i - w i),
        ArithmeticFunction.moebius b =
      if IsVisible v w then 1 else 0 := by
  let g : ℕ := (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - w i))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ w i₀ := by
    by_contra! hall
    exact hne (funext hall)
  have hi₀_pos : 0 < Int.natAbs (v i₀ - w i₀) :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr hi₀)
  have hg_dvd_i₀ : g ∣ Int.natAbs (v i₀ - w i₀) := Finset.gcd_dvd (Finset.mem_univ i₀)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    rw [hg0, zero_dvd_iff] at hg_dvd_i₀
    omega
  have hv0 : 0 ≤ v i₀ := ((mem_hypercubeLattice.mp hv) i₀).1
  have hvN : v i₀ ≤ N := ((mem_hypercubeLattice.mp hv) i₀).2
  have hw0 : 0 ≤ w i₀ := ((mem_hypercubeLattice.mp hw) i₀).1
  have hwN : w i₀ ≤ N := ((mem_hypercubeLattice.mp hw) i₀).2
  have hi₀_le : Int.natAbs (v i₀ - w i₀) ≤ N := by omega
  have hg_le : g ≤ N := (Nat.le_of_dvd hi₀_pos hg_dvd_i₀).trans hi₀_le
  have hfilter :
      (Finset.Icc 1 N).filter (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ v i - w i) = g.divisors := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdiv⟩
      refine ⟨Finset.dvd_gcd_iff.mpr fun i _ ↦ ?_, hg_ne⟩
      exact Int.natCast_dvd.mp (hdiv i)
    · rintro ⟨hbg, _⟩
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
        rw [hb0, zero_dvd_iff] at hbg
        exact hg_ne hbg
      have hb_le : b ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hbg).trans hg_le
      refine ⟨⟨hb_pos, hb_le⟩, fun i ↦ ?_⟩
      exact Int.natCast_dvd.mpr (hbg.trans (Finset.gcd_dvd (Finset.mem_univ i)))
  rw [hfilter, ← ArithmeticFunction.coe_mul_zeta_apply (R := ℤ),
    ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rfl

/-! ### 1D congruent-pair counts and exact Möbius sum for `#Ω` -/

/-- The 1D congruent-pair count $H_b(N) = \#\{(v, w) \in [0, N]^2 \cap \mathbb{Z}^2 :
b \mid v - w\}$. -/
def congPairCount (N b : ℕ) : ℕ :=
  ((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter fun p ↦ (b : ℤ) ∣ p.1 - p.2).card

theorem congPairCount_def (N b : ℕ) :
    congPairCount N b =
      ((Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter fun p ↦ (b : ℤ) ∣ p.1 - p.2).card :=
  rfl

private theorem nat_dvd_sub_iff_mod_eq {b v w : ℕ} :
    (b : ℤ) ∣ (v : ℤ) - (w : ℤ) ↔ v % b = w % b := by
  rw [dvd_sub_comm, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  rfl

private theorem card_filter_mod_eq_range (N b t : ℕ) (hb : 1 ≤ b) (ht : t < b) :
    ((Finset.range (N + 1)).filter fun a ↦ a % b = t).card =
      if t < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b := by
  let q : ℕ := (N + 1) / b
  let r : ℕ := (N + 1) % b
  let m : ℕ := if t < r then q + 1 else q
  have hdiv : N + 1 = q * b + r := (Nat.div_add_mod' (N + 1) b).symm
  have hlt : ∀ k : ℕ, k * b + t < N + 1 ↔ k < m := by
    intro k
    rw [hdiv]
    dsimp only [m]
    split_ifs with htr
    · constructor
      · intro hk
        by_contra! hge
        have : (q + 1) * b ≤ k * b := Nat.mul_le_mul_right b hge
        have : q * b + b ≤ k * b := by linarith
        have hrb : r < b := Nat.mod_lt (N + 1) hb
        omega
      · intro hk
        have : k ≤ q := by omega
        have : k * b ≤ q * b := Nat.mul_le_mul_right b this
        omega
    · constructor
      · intro hk
        by_contra! hge
        have : q * b ≤ k * b := Nat.mul_le_mul_right b hge
        omega
      · intro hk
        have : (k + 1) * b ≤ q * b := Nat.mul_le_mul_right b hk
        have : k * b + b ≤ q * b := by linarith
        omega
  have himg :
      (Finset.range (N + 1)).filter (fun a ↦ a % b = t) =
        (Finset.range m).image (fun k ↦ k * b + t) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, hat⟩
      refine ⟨a / b, ?_, ?_⟩
      · rw [← hlt (a / b)]
        have hmod : a / b * b + a % b = a := Nat.div_add_mod' a b
        omega
      · have hmod : a / b * b + a % b = a := Nat.div_add_mod' a b
        omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(hlt k).mpr hk, ?_⟩
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [himg, Finset.card_image_of_injective]
  · exact Finset.card_range m
  · intro k₁ k₂ h
    exact Nat.mul_right_cancel hb (Nat.add_right_cancel h)

private theorem congPairCount_eq_nat (N : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    congPairCount N b =
      ((N + 1) % b) * ((N + 1) / b + 1) ^ 2 + (b - (N + 1) % b) * ((N + 1) / b) ^ 2 := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 % b = p.2 % b
  have hS : congPairCount N b = S.card := by
    rw [congPairCount_def]
    refine Finset.card_bij (fun p _ ↦ (p.1.toNat, p.2.toNat)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨h10, h1N⟩, ⟨h20, h2N⟩⟩, hdiv⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← nat_dvd_sub_iff_mod_eq, Int.toNat_of_nonneg h10, Int.toNat_of_nonneg h20]
      exact hdiv
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have hp₁1 : (p₁.1.toNat : ℤ) = p₁.1 := Int.toNat_of_nonneg hp₁.1.1.1
      have hp₁2 : (p₁.2.toNat : ℤ) = p₁.2 := Int.toNat_of_nonneg hp₁.1.2.1
      have hp₂1 : (p₂.1.toNat : ℤ) = p₂.1 := Int.toNat_of_nonneg hp₂.1.1.1
      have hp₂2 : (p₂.2.toNat : ℤ) = p₂.2 := Int.toNat_of_nonneg hp₂.1.2.1
      have h1 : p₁.1.toNat = p₂.1.toNat := congrArg Prod.fst heq
      have h2 : p₁.2.toNat = p₂.2.toNat := congrArg Prod.snd heq
      ext <;> omega
    · rintro ⟨v, w⟩ hvw
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hvw
      refine ⟨((v : ℤ), (w : ℤ)), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, nat_dvd_sub_iff_mod_eq.mpr hvw.2⟩
  rw [hS]
  have hfib : S.card = ∑ t ∈ Finset.range b, (S.filter fun p ↦ p.1 % b = t).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ ↦ p.1 % b) ?_
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt p.1 hb)
  rw [hfib]
  have hfiber (t : ℕ) (ht : t ∈ Finset.range b) :
      (S.filter fun p ↦ p.1 % b = t).card =
        (if t < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b) ^ 2 := by
    let A := (Finset.range (N + 1)).filter fun a ↦ a % b = t
    have heq : S.filter (fun p ↦ p.1 % b = t) = A ×ˢ A := by
      ext ⟨v, w⟩
      simp only [S, A, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      aesop
    rw [heq, Finset.card_product, ← sq,
      card_filter_mod_eq_range N b t hb (Finset.mem_range.mp ht)]
  rw [Finset.sum_congr rfl hfiber]
  let q : ℕ := (N + 1) / b
  let r : ℕ := (N + 1) % b
  have hrb : r ≤ b := (Nat.mod_lt (N + 1) hb).le
  have hsplit : Finset.range b = Finset.range r ∪ Finset.Ico r b := by
    ext t
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ico r b) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ t ∈ Finset.range r, (if t < r then q + 1 else q) ^ 2 = r * (q + 1) ^ 2 := by
    calc ∑ t ∈ Finset.range r, (if t < r then q + 1 else q) ^ 2
        = ∑ _t ∈ Finset.range r, (q + 1) ^ 2 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp ht) h]
      _ = r * (q + 1) ^ 2 := by simp
  have h2 : ∑ t ∈ Finset.Ico r b, (if t < r then q + 1 else q) ^ 2 = (b - r) * q ^ 2 := by
    calc ∑ t ∈ Finset.Ico r b, (if t < r then q + 1 else q) ^ 2
        = ∑ _t ∈ Finset.Ico r b, q ^ 2 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp ht).1)]
      _ = (b - r) * q ^ 2 := by simp
  rw [h1, h2]

/-- Exact closed form for the 1D congruent-pair count $H_b(N)$ for $b \ge 1$, writing
$r = (N + 1) \bmod b$:
$H_b(N) = \frac{(N + 1)^2}{b} + \frac{r (b - r)}{b}$. -/
theorem congPairCount_eq (N : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (congPairCount N b : ℝ) =
      ((N + 1 : ℝ) ^ 2) / b +
        (((N + 1) % b : ℕ) : ℝ) * ((b : ℝ) - ((N + 1) % b : ℕ)) / b := by
  have hnat := congPairCount_eq_nat N hb
  let q : ℕ := (N + 1) / b
  let r : ℕ := (N + 1) % b
  have hrb : r ≤ b := (Nat.mod_lt (N + 1) hb).le
  have hdiv : N + 1 = q * b + r := (Nat.div_add_mod' (N + 1) b).symm
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← add_div, eq_div_iff hb_pos.ne']
  have hcast : (congPairCount N b : ℝ) =
      (r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((b : ℝ) - (r : ℝ)) * (q : ℝ) ^ 2 := by
    have hnat' : (congPairCount N b : ℝ) =
        ((r * (q + 1) ^ 2 + (b - r) * q ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hnat']
    push_cast [Nat.cast_sub hrb]
    ring
  have hN1 : (N + 1 : ℝ) = (q : ℝ) * (b : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
  rw [hcast, hN1]
  ring

/-- Sharp bounds on $H_b(N) - N^2 / b$ for $1 \le b \le N$:
$0 \le H_b(N) - N^2 / b \le 3 N$. -/
theorem congPairCount_sub_bound {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    0 ≤ (congPairCount N b : ℝ) - (N : ℝ) ^ 2 / b ∧
      (congPairCount N b : ℝ) - (N : ℝ) ^ 2 / b ≤ 3 * (N : ℝ) := by
  rw [congPairCount_eq N hb]
  let r : ℕ := (N + 1) % b
  have hr_lt : r < b := Nat.mod_lt (N + 1) hb
  have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbr_nonneg : (0 : ℝ) ≤ (b : ℝ) - r := by
    have : (r : ℝ) ≤ b := by exact_mod_cast hr_lt.le
    linarith
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (hb.trans hbN)
  have hdiff :
      ((N + 1 : ℝ) ^ 2) / b + (r : ℝ) * ((b : ℝ) - r) / b - (N : ℝ) ^ 2 / b =
        (2 * (N : ℝ) + 1 + (r : ℝ) * ((b : ℝ) - r)) / b := by
    ring
  rw [hdiff]
  refine ⟨div_nonneg (by positivity) hb_pos.le, ?_⟩
  rw [div_le_iff₀ hb_pos]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hr0 : r = 0 := Nat.mod_one _
    simp only [hr0, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one]
    linarith
  · have hb2R : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    have hbNR : (b : ℝ) ≤ N := by exact_mod_cast hbN
    have hquad : 4 * ((r : ℝ) * ((b : ℝ) - r)) ≤ (b : ℝ) ^ 2 := by
      have : 0 ≤ ((b : ℝ) - 2 * r) ^ 2 := sq_nonneg _
      linarith
    have hb_sq : (b : ℝ) ^ 2 ≤ (b : ℝ) * (N : ℝ) := by nlinarith
    have hN_le : (N : ℝ) ≤ (b : ℝ) * (N : ℝ) / 2 := by nlinarith
    nlinarith

theorem div_sq_le_congPairCount {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    (N : ℝ) ^ 2 / b ≤ (congPairCount N b : ℝ) :=
  sub_nonneg.mp (congPairCount_sub_bound hb hbN).1

theorem congPairCount_le {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    (congPairCount N b : ℝ) ≤ (N : ℝ) ^ 2 / b + 3 * (N : ℝ) :=
  sub_le_iff_le_add'.mp (congPairCount_sub_bound hb hbN).2

/-- Bounds on $H_b(N)^d - (N^2 / b)^d$ for $1 \le b \le N$ in terms of
$(1 + 3 b / N)^d - 1$. -/
theorem congPairCount_pow_sub_bound {d N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) (hbN : b ≤ N) :
    0 ≤ (congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d ∧
      (congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d ≤
        (N : ℝ) ^ (2 * d) / (b : ℝ) ^ d * ((1 + 3 * (b : ℝ) / N) ^ d - 1) := by
  have hlo := div_sq_le_congPairCount hb hbN
  have hhi := congPairCount_le hb hbN
  have hA_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ 2 / b := by positivity
  have hpow_lo : ((N : ℝ) ^ 2 / b) ^ d ≤ (congPairCount N b : ℝ) ^ d :=
    pow_le_pow_left₀ hA_nonneg hlo d
  have hpow_hi : (congPairCount N b : ℝ) ^ d ≤ ((N : ℝ) ^ 2 / b + 3 * (N : ℝ)) ^ d :=
    pow_le_pow_left₀ (hA_nonneg.trans hlo) hhi d
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfactor :
      ((N : ℝ) ^ 2 / b + 3 * (N : ℝ)) = ((N : ℝ) ^ 2 / b) * (1 + 3 * (b : ℝ) / N) := by
    field_simp
  have hpow_factor : ((N : ℝ) ^ 2 / b) ^ d = (N : ℝ) ^ (2 * d) / (b : ℝ) ^ d := by
    rw [div_pow, ← pow_mul, mul_comm 2 d]
  refine ⟨sub_nonneg.mpr hpow_lo, ?_⟩
  calc (congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d
      ≤ ((N : ℝ) ^ 2 / b + 3 * (N : ℝ)) ^ d - ((N : ℝ) ^ 2 / b) ^ d := by linarith
    _ = ((N : ℝ) ^ 2 / b) ^ d * ((1 + 3 * (b : ℝ) / N) ^ d - 1) := by
          rw [hfactor, mul_pow]; ring
    _ = (N : ℝ) ^ (2 * d) / (b : ℝ) ^ d * ((1 + 3 * (b : ℝ) / N) ^ d - 1) := by
          rw [hpow_factor]

/-- Number of pairs $(\mathbf{v}, \mathbf{w}) \in \mathcal{W} \times \mathcal{W}$ satisfying
$b \mid v_i - w_i$ for all coordinates $i$, expressed as $H_b(N)^d$. -/
theorem card_filter_dvd_hypercubeLattice (d N b : ℕ) :
    ((hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
        fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i).card =
      congPairCount N b ^ d := by
  let P₁ := (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter fun p : ℤ × ℤ ↦
    (b : ℤ) ∣ p.1 - p.2
  let S := (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
    fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i
  have hcard : S.card = (Fintype.piFinset fun _ : Fin d ↦ P₁).card := by
    refine Finset.card_bij (fun p _ i ↦ (p.1 i, p.2 i)) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice] at hp
      rw [Fintype.mem_piFinset]
      intro i
      simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp.1.1 i, hp.1.2 i⟩, hp.2 i⟩
    · intro p₁ _ p₂ _ heq
      ext i
      · exact congrArg (fun f : Fin d → ℤ × ℤ ↦ (f i).1) heq
      · exact congrArg (fun f : Fin d → ℤ × ℤ ↦ (f i).2) heq
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨(fun i ↦ (f i).1, fun i ↦ (f i).2), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice]
      refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).1 |> Finset.mem_Icc.mp
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hf i)).1).2 |> Finset.mem_Icc.mp
      · exact (Finset.mem_filter.mp (hf i)).2
  rw [hcard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Exact Möbius counting identity for $\#\Omega$ (`eqO2`), subtracting the $(N+1)^d$ diagonal
pairs $\mathbf{v} = \mathbf{w}$ explicitly:
$\#\Omega = \sum_{b=1}^N \mu(b) \left(H_b(N)^d - (N + 1)^d\right)$. -/
theorem card_visiblePairs_eq_sum_moebius (d N : ℕ) :
    ((visiblePairs d N).card : ℤ) =
      ∑ b ∈ Finset.Icc 1 N,
        ArithmeticFunction.moebius b * ((congPairCount N b : ℤ) ^ d - ((N + 1 : ℤ) ^ d)) := by
  let W2 := hypercubeLattice d N ×ˢ hypercubeLattice d N
  let offDiag := W2.filter fun p ↦ p.1 ≠ p.2
  have hdiag : (W2.filter fun p ↦ p.1 = p.2).card = (N + 1) ^ d := by
    have hbij : (W2.filter fun p ↦ p.1 = p.2).card = (hypercubeLattice d N).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> simp_all
      · intro v hv
        refine ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hv⟩, rfl⟩, rfl⟩
    rw [hbij, card_hypercubeLattice]
  have hsplit_b (b : ℕ) :
      ((congPairCount N b : ℤ) ^ d - ((N + 1 : ℤ) ^ d)) =
        ∑ p ∈ offDiag, if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i then (1 : ℤ) else 0 := by
    let Sb := W2.filter fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i
    have hSb : Sb.card = congPairCount N b ^ d := card_filter_dvd_hypercubeLattice d N b
    have hSb_split :
        Sb.card =
          (Sb.filter fun p ↦ p.1 = p.2).card + (Sb.filter fun p ↦ p.1 ≠ p.2).card :=
      (Finset.card_filter_add_card_filter_not (s := Sb) (p := fun p ↦ p.1 = p.2)).symm
    have hSb_diag : Sb.filter (fun p ↦ p.1 = p.2) = W2.filter fun p ↦ p.1 = p.2 := by
      ext p
      simp only [Sb, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hpW, _⟩, hpeq⟩; exact ⟨hpW, hpeq⟩
      · rintro ⟨hpW, hpeq⟩
        refine ⟨⟨hpW, fun i ↦ ?_⟩, hpeq⟩
        rw [hpeq, sub_self]
        exact dvd_zero _
    have hSb_off :
        Sb.filter (fun p ↦ p.1 ≠ p.2) =
          offDiag.filter fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i := by
      ext p
      simp only [Sb, offDiag, Finset.mem_filter]
      aesop
    rw [hSb_diag, hdiag, hSb_off] at hSb_split
    have hcast :
        (congPairCount N b : ℤ) ^ d =
          ((N + 1 : ℤ) ^ d) +
            ((offDiag.filter fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i).card : ℤ) := by
      exact_mod_cast hSb.symm.trans hSb_split
    rw [Finset.sum_boole]
    omega
  rw [eq_comm]
  calc
    ∑ b ∈ Finset.Icc 1 N,
        ArithmeticFunction.moebius b * ((congPairCount N b : ℤ) ^ d - ((N + 1 : ℤ) ^ d))
      = ∑ b ∈ Finset.Icc 1 N,
          ∑ p ∈ offDiag,
            if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i
              then ArithmeticFunction.moebius b else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hsplit_b b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ p ∈ offDiag,
          ∑ b ∈ Finset.Icc 1 N,
            if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i
              then ArithmeticFunction.moebius b else 0 := Finset.sum_comm
    _ = ∑ p ∈ offDiag,
          ∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
            ArithmeticFunction.moebius b := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter]
    _ = ∑ p ∈ offDiag, (if IsVisible p.1 p.2 then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [offDiag, W2, Finset.mem_filter, Finset.mem_product] at hp
          exact sum_moebius_dvd_eq_ite_isVisible hp.1.1 hp.1.2 hp.2
    _ = ((offDiag.filter fun p ↦ IsVisible p.1 p.2).card : ℤ) := by
          rw [Finset.sum_boole]
    _ = ((visiblePairs d N).card : ℤ) := by
          congr 2
          ext p
          simp only [offDiag, W2, Finset.mem_filter, Finset.mem_product, mem_visiblePairs]
          constructor
          · rintro ⟨⟨⟨hv, hw⟩, _⟩, hvis⟩; exact ⟨hv, hw, hvis⟩
          · rintro ⟨hv, hw, hvis⟩; exact ⟨⟨⟨hv, hw⟩, ne_of_isVisible hvis⟩, hvis⟩

/-! ### Real Riemann zeta and Möbius Dirichlet series tail (`eqMTO4`) -/

private theorem one_add_pow_sub_one_ge_succ_mul (a : ℝ) (ha : 0 ≤ a) :
    ∀ m : ℕ, ((m : ℝ) + 1) * a ^ m ≤ (a + 1) ^ (m + 1) - a ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_pow_sub_one_ge_succ_mul a ha m
      have hmul : (a + 1) * (((m : ℝ) + 1) * a ^ m) ≤
          (a + 1) * ((a + 1) ^ (m + 1) - a ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hexpand :
          (a + 1) ^ (m + 2) - a ^ (m + 2) =
            (a + 1) * ((a + 1) ^ (m + 1) - a ^ (m + 1)) + a ^ (m + 1) := by
        ring
      have h1 : ((m : ℝ) + 1) * a ^ (m + 1) + ((m : ℝ) + 1) * a ^ m =
          (a + 1) * (((m : ℝ) + 1) * a ^ m) := by ring
      have hnonneg : 0 ≤ ((m : ℝ) + 1) * a ^ m := by positivity
      rw [hexpand]
      push_cast
      linarith

private theorem tsum_one_div_nat_add_pow_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d ≤ 1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1)) := by
  let m : ℕ := d - 2
  have hd_eq : d = m + 2 := by omega
  have hm1 : d - 1 = m + 1 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hstep (n : ℕ) :
      ((m : ℝ) + 1) / ((n + N + 1 : ℕ) : ℝ) ^ d ≤
        1 / ((n + N : ℕ) : ℝ) ^ (m + 1) - 1 / ((n + N + 1 : ℕ) : ℝ) ^ (m + 1) := by
    have hk_pos : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + N)
    have hk1_pos : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := by positivity
    have hcast1 : ((n + N + 1 : ℕ) : ℝ) = ((n + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have hdiff :
        1 / ((n + N : ℕ) : ℝ) ^ (m + 1) - 1 / ((n + N + 1 : ℕ) : ℝ) ^ (m + 1) =
          (((n + N + 1 : ℕ) : ℝ) *
              (((n + N + 1 : ℕ) : ℝ) ^ (m + 1) - ((n + N : ℕ) : ℝ) ^ (m + 1))) /
            (((n + N : ℕ) : ℝ) ^ (m + 1) * ((n + N + 1 : ℕ) : ℝ) ^ (m + 2)) := by
      field_simp
      ring
    rw [hdiff, hd_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow_ge :
        ((m : ℝ) + 1) * ((n + N : ℕ) : ℝ) ^ m ≤
          ((n + N + 1 : ℕ) : ℝ) ^ (m + 1) - ((n + N : ℕ) : ℝ) ^ (m + 1) := by
      rw [hcast1]
      exact one_add_pow_sub_one_ge_succ_mul ((n + N : ℕ) : ℝ) hk_pos.le m
    have hmul :
        ((n + N : ℕ) : ℝ) * (((m : ℝ) + 1) * ((n + N : ℕ) : ℝ) ^ m) ≤
          ((n + N + 1 : ℕ) : ℝ) *
            (((n + N + 1 : ℕ) : ℝ) ^ (m + 1) - ((n + N : ℕ) : ℝ) ^ (m + 1)) :=
      mul_le_mul (by linarith) hpow_ge (by positivity) hk1_pos.le
    have hlhs :
        ((n + N : ℕ) : ℝ) * (((m : ℝ) + 1) * ((n + N : ℕ) : ℝ) ^ m) =
          ((m : ℝ) + 1) * ((n + N : ℕ) : ℝ) ^ (m + 1) := by
      ring
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlhs ▸ hmul) (by positivity)
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d := by
    have hbase : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact (hbase.comp_injective (add_left_injective (N + 1))).congr fun n ↦ by
      simp [add_assoc]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpartial (M : ℕ) :
      ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d ≤
        1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1)) := by
    have hm_eq : ((d : ℝ) - 1) = (m : ℝ) + 1 := by
      rw [hd_eq]; push_cast; ring
    have hmul_partial :
        ((m : ℝ) + 1) * ∑ n ∈ Finset.range M, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d ≤
          1 / (N : ℝ) ^ (m + 1) := by
      rw [Finset.mul_sum]
      calc
        ∑ n ∈ Finset.range M, ((m : ℝ) + 1) * ((1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d)
          = ∑ n ∈ Finset.range M, ((m : ℝ) + 1) / ((n + N + 1 : ℕ) : ℝ) ^ d := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
        _ ≤ ∑ n ∈ Finset.range M,
              (1 / ((n + N : ℕ) : ℝ) ^ (m + 1) - 1 / ((n + N + 1 : ℕ) : ℝ) ^ (m + 1)) :=
              Finset.sum_le_sum fun n _ ↦ hstep n
        _ = 1 / ((0 + N : ℕ) : ℝ) ^ (m + 1) - 1 / ((M + N : ℕ) : ℝ) ^ (m + 1) := by
              have htel := Finset.sum_range_sub'
                (fun n : ℕ ↦ (1 : ℝ) / ((n + N : ℕ) : ℝ) ^ (m + 1)) M
              simpa [add_right_comm] using htel
        _ ≤ 1 / (N : ℝ) ^ (m + 1) := by
              simp only [zero_add]
              have : 0 ≤ 1 / ((M + N : ℕ) : ℝ) ^ (m + 1) := by positivity
              linarith
    rw [← le_div_iff₀' hm_pos, div_div, mul_comm ((N : ℝ) ^ (m + 1)) _] at hmul_partial
    rw [hm_eq, hm1]
    exact hmul_partial
  exact hsum.tsum_le_of_sum_range_le hpartial

/-- Series representation of `realZeta d` for $d \ge 2$:
$\zeta(d) = \sum_{n=0}^{\infty} n^{-d}$ (with $0^{-d} = 0$). -/
theorem realZeta_eq_tsum {d : ℕ} (hd : 2 ≤ d) :
    realZeta d = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ d := by
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hC : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ d)
      ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ d : ℝ) : ℂ) := by
    simpa using Complex.hasSum_ofReal.mpr hsum.hasSum
  have hzeta : riemannZeta (d : ℂ) = ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ d : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < d)]
    exact hC.tsum_eq
  rw [realZeta_def, hzeta, Complex.ofReal_re]

/-- For $d \ge 2$, $\zeta(d) > 1$. -/
theorem one_lt_realZeta {d : ℕ} (hd : 2 ≤ d) : 1 < realZeta d := by
  rw [realZeta_eq_tsum hd]
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hge : ∑ n ∈ Finset.range 3, (1 : ℝ) / (n : ℝ) ^ d ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ d :=
    hsum.sum_le_tsum (Finset.range 3) fun _ _ ↦ by positivity
  have hd0 : d ≠ 0 := by omega
  have h3 : ∑ n ∈ Finset.range 3, (1 : ℝ) / (n : ℝ) ^ d = 1 + 1 / (2 : ℝ) ^ d := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hd0]
  have h2pos : (0 : ℝ) < 1 / (2 : ℝ) ^ d := by positivity
  linarith

private theorem realZeta_sub_one_eq_tsum {d : ℕ} (hd : 2 ≤ d) :
    realZeta d - 1 = 1 / (2 : ℝ) ^ d + ∑' n : ℕ, (1 : ℝ) / ((n + 2 + 1 : ℕ) : ℝ) ^ d := by
  rw [realZeta_eq_tsum hd]
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have hd0 : d ≠ 0 := by omega
  have h3 : ∑ n ∈ Finset.range 3, (1 : ℝ) / (n : ℝ) ^ d = 1 + 1 / (2 : ℝ) ^ d := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hd0]
  rw [h3] at hsplit
  linarith

/-- Tail bound for $\zeta(d) - 1$ for $d \ge 2$: $\zeta(d) - 1 \le 3 / 2^d$. (Note that at
$d = 2$, $\zeta(2) - 1 = \pi^2 / 6 - 1 \approx 0.645 > 2 / 2^2 = 0.5$.) -/
theorem realZeta_sub_one_le {d : ℕ} (hd : 2 ≤ d) :
    realZeta d - 1 ≤ 3 / (2 : ℝ) ^ d := by
  rw [realZeta_sub_one_eq_tsum hd]
  have htail :
      ∑' n : ℕ, (1 : ℝ) / ((n + 2 + 1 : ℕ) : ℝ) ^ d ≤
        1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) := by
    simpa only [Nat.cast_ofNat] using tsum_one_div_nat_add_pow_le hd (by omega : 1 ≤ 2)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcmp : 1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) ≤ 2 / (2 : ℝ) ^ d := by
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by positivity
    nlinarith
  calc
    1 / (2 : ℝ) ^ d + ∑' n : ℕ, (1 : ℝ) / ((n + 2 + 1 : ℕ) : ℝ) ^ d
      ≤ 1 / (2 : ℝ) ^ d + 1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) := by linarith
    _ ≤ 1 / (2 : ℝ) ^ d + 2 / (2 : ℝ) ^ d := by linarith
    _ = 3 / (2 : ℝ) ^ d := by ring

/-- Stronger tail bound $\zeta(d) - 1 \le 2 / 2^d$ valid for all $d \ge 3$. -/
theorem realZeta_sub_one_le_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    realZeta d - 1 ≤ 2 / (2 : ℝ) ^ d := by
  rw [realZeta_sub_one_eq_tsum (by omega)]
  have htail :
      ∑' n : ℕ, (1 : ℝ) / ((n + 2 + 1 : ℕ) : ℝ) ^ d ≤
        1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) := by
    simpa only [Nat.cast_ofNat] using
      tsum_one_div_nat_add_pow_le (by omega : 2 ≤ d) (by omega : 1 ≤ 2)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcmp : 1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) ≤ 1 / (2 : ℝ) ^ d := by
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      have : d = (d - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hpow]
    gcongr
  calc
    1 / (2 : ℝ) ^ d + ∑' n : ℕ, (1 : ℝ) / ((n + 2 + 1 : ℕ) : ℝ) ^ d
      ≤ 1 / (2 : ℝ) ^ d + 1 / (((d : ℝ) - 1) * (2 : ℝ) ^ (d - 1)) := by linarith
    _ ≤ 1 / (2 : ℝ) ^ d + 1 / (2 : ℝ) ^ d := by linarith
    _ = 2 / (2 : ℝ) ^ d := by ring

/-- For $d \ge 2$, $\zeta(d) \le 2$. -/
theorem realZeta_le_two {d : ℕ} (hd : 2 ≤ d) : realZeta d ≤ 2 := by
  have h := realZeta_sub_one_le hd
  have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ d := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  have hfrac : 3 / (2 : ℝ) ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith

private theorem summable_moebius_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Summable fun b : ℕ ↦ (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d := by
  have hbase : Summable fun b : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ d :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  refine Summable.of_norm_bounded hbase fun b ↦ ?_
  have hb_nonneg : 0 ≤ (b : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg b) d
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hb_nonneg]
  have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
  exact div_le_div_of_nonneg_right hmu hb_nonneg

/-- Möbius Dirichlet series evaluation at $d \ge 2$:
$\sum_{b=0}^{\infty} \mu(b) b^{-d} = \zeta(d)^{-1}$. -/
theorem tsum_moebius_div_pow_eq_inv_realZeta {d : ℕ} (hd : 2 ≤ d) :
    ∑' b : ℕ, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d = (realZeta d)⁻¹ := by
  have hs : 1 < (d : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < d)
  have hmul :
      LSeries 1 (d : ℂ) * LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (d : ℂ) = 1 :=
    LSeries_one_mul_Lseries_moebius hs
  have hL1 : LSeries 1 (d : ℂ) = (realZeta d : ℂ) := by
    rw [LSeries_one_eq_riemannZeta hs, realZeta_eq_tsum hd,
      zeta_nat_eq_tsum_of_gt_one (by omega : 1 < d)]
    have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    have hC : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ d)
        ((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ d : ℝ) : ℂ) := by
      simpa using Complex.hasSum_ofReal.mpr hsum.hasSum
    exact hC.tsum_eq
  have hmu0 : (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) 0 = 0 := by simp
  have hLmu :
      LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (d : ℂ) =
        ((∑' b : ℕ, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d : ℝ) : ℂ) := by
    rw [LSeries_def₀ hmu0 (d : ℂ)]
    have hsum := summable_moebius_div_pow hd
    have hC : HasSum (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (d : ℂ))
        ((∑' b : ℕ, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d : ℝ) : ℂ) := by
      simpa [Complex.cpow_natCast] using Complex.hasSum_ofReal.mpr hsum.hasSum
    exact hC.tsum_eq
  rw [hL1, hLmu] at hmul
  have hR : realZeta d * ∑' b : ℕ, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d = 1 := by
    exact_mod_cast hmul
  exact eq_inv_of_mul_eq_one_right hR

/-- Tail bound for the Möbius Dirichlet series at $d \ge 2$ and $N \ge 1$:
$\left|\sum_{b=1}^N \mu(b) b^{-d} - \zeta(d)^{-1}\right| \le \frac{1}{(d - 1) N^{d - 1}}$. -/
theorem sum_moebius_div_pow_tail {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    |∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d - (realZeta d)⁻¹| ≤
      1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1)) := by
  let f : ℕ → ℝ := fun b ↦ (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d
  have hf_sum : Summable f := summable_moebius_div_pow hd
  have htsum : ∑' b : ℕ, f b = (realZeta d)⁻¹ := tsum_moebius_div_pow_eq_inv_realZeta hd
  have hsplit := hf_sum.sum_add_tsum_nat_add (N + 1)
  have hrange : ∑ b ∈ Finset.range (N + 1), f b = ∑ b ∈ Finset.Icc 1 N, f b := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    simp [f, Finset.Ico_add_one_right_eq_Icc]
  rw [hrange, htsum] at hsplit
  have hdiff : ∑ b ∈ Finset.Icc 1 N, f b - (realZeta d)⁻¹ = - ∑' n : ℕ, f (n + (N + 1)) := by
    linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable fun n : ℕ ↦ f (n + (N + 1)) :=
    hf_sum.comp_injective (add_left_injective (N + 1))
  have hmaj_sum : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d := by
    have hbase : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ d :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    exact (hbase.comp_injective (add_left_injective (N + 1))).congr fun n ↦ by
      simp [add_assoc]
  calc
    |∑' n : ℕ, f (n + (N + 1))|
      ≤ ∑' n : ℕ, |f (n + (N + 1))| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ d := by
          refine htail_sum.abs.tsum_le_tsum (fun n ↦ ?_) hmaj_sum
          have hpow_nn : 0 ≤ ((n + (N + 1) : ℕ) : ℝ) ^ d :=
            pow_nonneg (Nat.cast_nonneg _) d
          simp only [f, abs_div, abs_of_nonneg hpow_nn]
          have hmu : |(ArithmeticFunction.moebius (n + (N + 1)) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + (N + 1))
          have hidx : n + (N + 1) = n + N + 1 := by omega
          rw [hidx]
          exact div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1)) := tsum_one_div_nat_add_pow_le hd hN

/-! ### Partial $p$-series and reusable binomial-harmonic error bounds -/

/-- Harmonic partial-sum bound: $\sum_{b=1}^N b^{-1} \le 1 + \log N$ for $N \ge 1$. -/
theorem sum_inv_nat_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / b ≤ 1 + Real.log N := by
  have _ := hN
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simpa [one_div] using hh

/-- Partial $p$-series bound: $\sum_{b=1}^N b^{-r} \le 2$ for $r \ge 2$. -/
theorem sum_inv_nat_pow_le_two {r : ℕ} (hr : 2 ≤ r) (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ r ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · calc
      ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ r
        ≤ ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.mp hb).1
            exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb1 hr)
      _ = 1 + ∑ b ∈ Finset.Ioc 1 N, ((b : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.sum_erase_add (Finset.Icc 1 N) _ (Finset.left_mem_Icc.mpr hN),
              Finset.Icc_erase_left]
            simp [add_comm, one_div]
      _ ≤ 1 + ((1 : ℝ)⁻¹ - (N : ℝ)⁻¹) := by
            have := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hN
            simpa using add_le_add_right this (1 : ℝ)
      _ ≤ 2 := by
            have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
            linarith

private theorem two_pow_pred_le_factorial :
    ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := two_pow_pred_le_factorial (k + 1) (by omega)
      rw [show k + 1 - 1 = k by omega] at ih
      rw [show k + 2 - 1 = k + 1 by omega]
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h2 : Nat.factorial (k + 2) = (k + 2) * Nat.factorial (k + 1) :=
        Nat.factorial_succ (k + 1)
      nlinarith

private theorem sum_geom_half_eq (d : ℕ) :
    ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem one_add_pow_sub_one_le (d : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hdx : (d : ℝ) * x ≤ 1) :
    (1 + x) ^ d - 1 ≤ 2 * (d : ℝ) * x := by
  rw [add_comm 1 x, add_pow]
  have hsplit :
      ∑ k ∈ Finset.range (d + 1), x ^ k * (1 : ℝ) ^ (d - k) * (d.choose k : ℝ) =
        1 + ∑ k ∈ Finset.Icc 1 d, (d.choose k : ℝ) * x ^ k := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit, add_sub_cancel_left]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 d) :
      (d.choose k : ℝ) * x ^ k ≤ (d : ℝ) * x * (1 / 2 : ℝ) ^ (k - 1) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hch : (d.choose k : ℝ) ≤ (d : ℝ) ^ k / (Nat.factorial k : ℝ) :=
      Nat.choose_le_pow_div k d
    have hfac : ((2 : ℝ) ^ (k - 1)) ≤ (Nat.factorial k : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial k hk1
    have hdx_pow : ((d : ℝ) * x) ^ k ≤ (d : ℝ) * x := by
      have hpow_eq : ((d : ℝ) * x) ^ k = ((d : ℝ) * x) ^ (k - 1 + 1) := by
        congr 1; omega
      rw [hpow_eq, pow_succ']
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hdx)
    calc
      (d.choose k : ℝ) * x ^ k
        ≤ ((d : ℝ) ^ k / (Nat.factorial k : ℝ)) * x ^ k := by gcongr
      _ ≤ ((d : ℝ) ^ k / (2 : ℝ) ^ (k - 1)) * x ^ k := by gcongr
      _ = ((d : ℝ) * x) ^ k * (1 / 2 : ℝ) ^ (k - 1) := by
            rw [mul_pow, one_div, inv_pow]; ring
      _ ≤ (d : ℝ) * x * (1 / 2 : ℝ) ^ (k - 1) := by gcongr
  calc
    ∑ k ∈ Finset.Icc 1 d, (d.choose k : ℝ) * x ^ k
      ≤ ∑ k ∈ Finset.Icc 1 d, (d : ℝ) * x * (1 / 2 : ℝ) ^ (k - 1) := Finset.sum_le_sum hterm
    _ = (d : ℝ) * x * ∑ k ∈ Finset.Icc 1 d, (1 / 2 : ℝ) ^ (k - 1) := by rw [← Finset.mul_sum]
    _ = (d : ℝ) * x * ∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j := by
          congr 1
          rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [add_comm]
    _ ≤ (d : ℝ) * x * 2 := by
          rw [sum_geom_half_eq d]
          have h2pos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ d := by positivity
          gcongr
          linarith
    _ = 2 * (d : ℝ) * x := by ring

private theorem one_le_log_six : 1 ≤ Real.log 6 := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (- (1 / 2 : ℝ))
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hexp
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by positivity) hpos] at hexp
    linarith
  have hexp1 : Real.exp 1 ≤ 6 := by
    have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp1
  rwa [Real.log_exp] at hlog

private theorem one_le_log_of_six_le {N : ℕ} (hN : 6 ≤ N) : 1 ≤ Real.log N :=
  one_le_log_six.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- Reusable Möbius-binomial harmonic error bound for Sections 3, 4, and 5:
for $d \ge 2$ and $N \ge 3 d$,
$\sum_{b=1}^N b^{-d} \left((1 + 3 b / N)^d - 1\right) \le \frac{30 \log N}{N}$ when $d = 2$ and
$\le \frac{100 d}{N}$ when $d \ge 3$. -/
theorem sum_binomial_harmonic_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 3 * d ≤ N) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) ≤
      if d = 2 then 30 * Real.log N / N else 100 * (d : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN6 : 6 ≤ N := by omega
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_six_le hN6
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hterm (b : ℕ) (hb : b ∈ Finset.Icc 1 N) :
        (1 : ℝ) / (b : ℝ) ^ 2 * (((1 + 3 * (b : ℝ) / N) ^ 2) - 1) =
          (6 / (N : ℝ)) * ((1 : ℝ) / b) + 9 / (N : ℝ) ^ 2 := by
      have hb_ne : (b : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hb).1; omega)
      field_simp [hb_ne, hN_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul]
    have hharm := sum_inv_nat_le_one_add_log N (by omega)
    have hN1 : (N + 1 - 1 : ℕ) = N := by omega
    rw [hN1]
    have h9 : (N : ℝ) * (9 / (N : ℝ) ^ 2) = 9 / (N : ℝ) := by field_simp [hN_pos.ne']
    rw [h9]
    calc
      (6 / (N : ℝ)) * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / b + 9 / (N : ℝ)
        ≤ (6 / (N : ℝ)) * (1 + Real.log N) + 9 / (N : ℝ) := by gcongr
      _ = (15 + 6 * Real.log N) / N := by ring
      _ ≤ 30 * Real.log N / N := by gcongr; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hexpand (b : ℕ) (hb : b ∈ Finset.Icc 1 N) :
        (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) =
          ∑ k ∈ Finset.Icc 1 d,
            (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k * ((1 : ℝ) / (b : ℝ) ^ (d - k)) := by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (Finset.mem_Icc.mp hb).1
      rw [add_comm 1 _, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
        Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        add_sub_cancel_left]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hpow_b : (b : ℝ) ^ d = (b : ℝ) ^ k * (b : ℝ) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkd]
      rw [hpow_b]
      field_simp [hb_pos.ne', hN_pos.ne']
      have h3b : 3 * (b : ℝ) / (N : ℝ) = (b : ℝ) * (3 / (N : ℝ)) := by ring
      rw [h3b, mul_pow]
      ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    have hfactor :
        ∑ k ∈ Finset.Icc 1 d,
            ∑ b ∈ Finset.Icc 1 N,
              (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k * ((1 : ℝ) / (b : ℝ) ^ (d - k)) =
          ∑ k ∈ Finset.Icc 1 d,
            (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k *
              ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]
    rw [hfactor]
    have hsplit_d : Finset.Icc 1 d = insert d (insert (d - 1) (Finset.Icc 1 (d - 2))) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit_d, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hkd_term :
        (d.choose d : ℝ) * (3 / (N : ℝ)) ^ d *
            ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - d) ≤
          9 * (d : ℝ) / N := by
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, div_one,
        Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hN1 : (N + 1 - 1 : ℕ) = N := by omega
      rw [hN1]
      have h3N : 3 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast (by omega : 3 ≤ N)
      have hpow_le : (3 / (N : ℝ)) ^ (d - 2) ≤ 1 := pow_le_one₀ (by positivity) h3N
      have hpow_eq : (3 / (N : ℝ)) ^ d = 9 * (3 / (N : ℝ)) ^ (d - 2) / (N : ℝ) ^ 2 := by
        have hd_eq : d = (d - 2) + 2 := by omega
        conv_lhs => rw [hd_eq, pow_add, div_pow]
        ring
      rw [hpow_eq]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      calc
        9 * (3 / (N : ℝ)) ^ (d - 2) / (N : ℝ) ^ 2 * (N : ℝ)
          = 9 * (3 / (N : ℝ)) ^ (d - 2) / N := by field_simp [hN_pos.ne']
        _ ≤ 9 * 1 / N := by gcongr
        _ ≤ 9 * (d : ℝ) / N := by gcongr
    have hkd1_term :
        (d.choose (d - 1) : ℝ) * (3 / (N : ℝ)) ^ (d - 1) *
            ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - (d - 1)) ≤
          9 * (d : ℝ) / N := by
      have hsub1 : d - (d - 1) = 1 := by omega
      rw [hsub1]
      simp only [pow_one]
      have hchoose : d.choose (d - 1) = d := by
        have hsucc : d = (d - 1) + 1 := by omega
        calc
          d.choose (d - 1) = ((d - 1) + 1).choose (d - 1) := by rw [← hsucc]
          _ = (d - 1) + 1 := Nat.choose_succ_self_right (d - 1)
          _ = d := hsucc.symm
      rw [hchoose]
      have hharm : ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / b ≤ N := by
        have h1 := sum_inv_nat_le_one_add_log N (by omega)
        have h2 := Real.log_le_sub_one_of_pos hN_pos
        linarith
      have h3N : 3 / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast (by omega : 3 ≤ N)
      have hpow_le : (3 / (N : ℝ)) ^ (d - 3) ≤ 1 := pow_le_one₀ (by positivity) h3N
      have hpow_eq : (3 / (N : ℝ)) ^ (d - 1) = 9 * (3 / (N : ℝ)) ^ (d - 3) / (N : ℝ) ^ 2 := by
        have hd_eq : d - 1 = (d - 3) + 2 := by omega
        conv_lhs => rw [hd_eq, pow_add, div_pow]
        ring
      calc
        (d : ℝ) * (3 / (N : ℝ)) ^ (d - 1) * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / b
          ≤ (d : ℝ) * (3 / (N : ℝ)) ^ (d - 1) * N := by gcongr
        _ = (d : ℝ) * (9 * (3 / (N : ℝ)) ^ (d - 3) / (N : ℝ) ^ 2) * N := by rw [hpow_eq]
        _ = 9 * (d : ℝ) * (3 / (N : ℝ)) ^ (d - 3) / N := by field_simp [hN_pos.ne']
        _ ≤ 9 * (d : ℝ) * 1 / N := by gcongr
        _ = 9 * (d : ℝ) / N := by ring
    have hrest_term :
        ∑ k ∈ Finset.Icc 1 (d - 2),
            (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k *
              ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - k) ≤
          12 * (d : ℝ) / N := by
      have hsub_le :
          ∑ k ∈ Finset.Icc 1 (d - 2),
              (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k *
                ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - k) ≤
            ∑ k ∈ Finset.Icc 1 (d - 2), (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k * 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hdk : 2 ≤ d - k := by
          have := (Finset.mem_Icc.mp hk).2
          omega
        gcongr
        exact sum_inv_nat_pow_le_two hdk N
      have hle_full :
          ∑ k ∈ Finset.Icc 1 (d - 2), (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k * 2 ≤
            2 * ((1 + 3 / (N : ℝ)) ^ d - 1) := by
        rw [← Finset.sum_mul, mul_comm _ 2]
        gcongr
        rw [add_comm 1 _, add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d),
          Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          add_sub_cancel_left]
        calc
          ∑ k ∈ Finset.Icc 1 (d - 2), (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k
            ≤ ∑ k ∈ Finset.Icc 1 d, (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
                  (fun _ _ _ ↦ by positivity)
          _ = ∑ k ∈ Finset.Icc 1 d, (3 / (N : ℝ)) ^ k * (d.choose k : ℝ) :=
                Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hdx : (d : ℝ) * (3 / (N : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hN_pos]
        exact_mod_cast (by linarith : d * 3 ≤ N)
      have hbin := one_add_pow_sub_one_le d (by positivity) hdx
      calc
        ∑ k ∈ Finset.Icc 1 (d - 2),
            (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k *
              ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - k)
          ≤ 2 * ((1 + 3 / (N : ℝ)) ^ d - 1) := hsub_le.trans hle_full
        _ ≤ 2 * (2 * (d : ℝ) * (3 / (N : ℝ))) := by gcongr
        _ = 12 * (d : ℝ) / N := by ring
    have hdN_nn : 0 ≤ (d : ℝ) / N := by positivity
    calc
      (d.choose d : ℝ) * (3 / (N : ℝ)) ^ d *
            ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - d) +
          ((d.choose (d - 1) : ℝ) * (3 / (N : ℝ)) ^ (d - 1) *
              ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - (d - 1)) +
            ∑ k ∈ Finset.Icc 1 (d - 2),
              (d.choose k : ℝ) * (3 / (N : ℝ)) ^ k *
                ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ (d - k))
        ≤ 9 * (d : ℝ) / N + (9 * (d : ℝ) / N + 12 * (d : ℝ) / N) :=
            add_le_add hkd_term (add_le_add hkd1_term hrest_term)
      _ = 30 * ((d : ℝ) / N) := by ring
      _ ≤ 100 * ((d : ℝ) / N) := by gcongr; norm_num
      _ = 100 * (d : ℝ) / N := by ring

/-! ### Lemma `LemmaEstimateOmega` (`eqEstimateOmega`) -/

/-- Asymptotic estimate for `#Ω` (`LemmaEstimateOmega`, `eqEstimateOmega`): there exists an
absolute constant $C_0 > 0$ such that for all $d \ge 2$ and $N \ge 3 d$,
$$\left|\#\Omega - \frac{N^{2d}}{\zeta(d)}\right| \le \begin{cases}
  C_0 N^3 \log N & \text{if } d = 2, \\
  C_0 d N^{2d-1} & \text{if } d \ge 3.
\end{cases}$$ -/
theorem lemmaEstimateOmega :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N →
      |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| ≤
        if d = 2 then C₀ * (N : ℝ) ^ 3 * Real.log N
        else C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by
  refine ⟨103, by norm_num, fun {d N} hd hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN6 : 6 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_six_le hN6
  have hcard :
      ((visiblePairs d N).card : ℝ) =
        ∑ b ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius b : ℝ) *
            ((congPairCount N b : ℝ) ^ d - ((N + 1 : ℝ) ^ d)) := by
    have hz := card_visiblePairs_eq_sum_moebius d N
    have hR : ((visiblePairs d N).card : ℝ) =
        (((∑ b ∈ Finset.Icc 1 N,
          ArithmeticFunction.moebius b *
            ((congPairCount N b : ℤ) ^ d - ((N + 1 : ℤ) ^ d)) : ℤ) : ℝ)) := by
      exact_mod_cast hz
    rw [hR]
    push_cast
    rfl
  let T₁ : ℝ :=
    (N : ℝ) ^ (2 * d) *
      (∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d - (realZeta d)⁻¹)
  let T₂ : ℝ :=
    ∑ b ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius b : ℝ) *
        ((congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d)
  let T₃ : ℝ :=
    - ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) * ((N + 1 : ℝ) ^ d)
  have hdecomp :
      ((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d = T₁ + T₂ + T₃ := by
    dsimp only [T₁, T₂, T₃]
    rw [hcard, div_eq_mul_inv, mul_sub, Finset.mul_sum]
    have hsum_combine :
        ∑ b ∈ Finset.Icc 1 N,
            (N : ℝ) ^ (2 * d) * ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d) +
          ∑ b ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius b : ℝ) *
              ((congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d) -
          ∑ b ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius b : ℝ) * ((N + 1 : ℝ) ^ d) =
        ∑ b ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius b : ℝ) *
            ((congPairCount N b : ℝ) ^ d - ((N + 1 : ℝ) ^ d)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hpow : ((N : ℝ) ^ 2 / (b : ℝ)) ^ d = (N : ℝ) ^ (2 * d) / (b : ℝ) ^ d := by
        rw [div_pow, ← pow_mul, mul_comm 2 d]
      rw [hpow]
      ring
    linarith
  have hT₁ : |T₁| ≤ (N : ℝ) ^ (d + 1) / ((d : ℝ) - 1) := by
    dsimp only [T₁]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hN_pos.le (2 * d))]
    have htail := sum_moebius_div_pow_tail hd hN1
    have hpow_eq : (N : ℝ) ^ (2 * d) / (N : ℝ) ^ (d - 1) = (N : ℝ) ^ (d + 1) := by
      have hexp : 2 * d = (d + 1) + (d - 1) := by omega
      conv_lhs => rw [hexp, pow_add]
      field_simp [hN_pos.ne']
    calc
      (N : ℝ) ^ (2 * d) *
          |∑ b ∈ Finset.Icc 1 N,
              (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d - (realZeta d)⁻¹|
        ≤ (N : ℝ) ^ (2 * d) * (1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1))) := by gcongr
      _ = ((N : ℝ) ^ (2 * d) / (N : ℝ) ^ (d - 1)) / ((d : ℝ) - 1) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
      _ = (N : ℝ) ^ (d + 1) / ((d : ℝ) - 1) := by rw [hpow_eq]
  have hT₂ :
      |T₂| ≤
        (N : ℝ) ^ (2 * d) *
          ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
    dsimp only [T₂]
    calc
      |∑ b ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius b : ℝ) *
            ((congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d)|
        ≤ ∑ b ∈ Finset.Icc 1 N,
            |(ArithmeticFunction.moebius b : ℝ) *
              ((congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 N,
            (N : ℝ) ^ (2 * d) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
            have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
            have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
            have hpow := congPairCount_pow_sub_bound (d := d) hN1 hb1 hbN
            rw [abs_mul, abs_of_nonneg hpow.1]
            calc
              |(ArithmeticFunction.moebius b : ℝ)| *
                  ((congPairCount N b : ℝ) ^ d - ((N : ℝ) ^ 2 / b) ^ d)
                ≤ 1 * ((N : ℝ) ^ (2 * d) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) :=
                    mul_le_mul hmu hpow.2 hpow.1 zero_le_one
              _ = (N : ℝ) ^ (2 * d) *
                    ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by ring
      _ = (N : ℝ) ^ (2 * d) *
            ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
            rw [Finset.mul_sum]
  have hT₃ : |T₃| ≤ 2 * (N : ℝ) ^ (d + 1) := by
    dsimp only [T₃]
    rw [abs_neg]
    have hN1_pow : ((N + 1 : ℝ) ^ d) ≤ 2 * (N : ℝ) ^ d := by
      have hfactor : (N + 1 : ℝ) = (N : ℝ) * (1 + 1 / (N : ℝ)) := by
        field_simp [hN_pos.ne']
      have hdx : (d : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hN_pos]
        exact_mod_cast (by omega : d * 1 ≤ N)
      have hbin := one_add_pow_sub_one_le d (by positivity) hdx
      have hle2 : (1 + 1 / (N : ℝ)) ^ d ≤ 2 := by
        have h2d : 2 * (d : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
          have : 2 * (d : ℝ) * (1 / (N : ℝ)) = (2 * d : ℝ) / N := by ring
          rw [this, div_le_one hN_pos]
          exact_mod_cast (by omega : 2 * d ≤ N)
        linarith
      rw [hfactor, mul_pow]
      calc
        (N : ℝ) ^ d * (1 + 1 / (N : ℝ)) ^ d ≤ (N : ℝ) ^ d * 2 := by gcongr
        _ = 2 * (N : ℝ) ^ d := by ring
    have hpow_nn : 0 ≤ ((N + 1 : ℝ) ^ d) := pow_nonneg (by linarith) d
    calc
      |∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) * ((N + 1 : ℝ) ^ d)|
        ≤ ∑ b ∈ Finset.Icc 1 N, |(ArithmeticFunction.moebius b : ℝ) * ((N + 1 : ℝ) ^ d)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ Finset.Icc 1 N, ((N + 1 : ℝ) ^ d) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [abs_mul, abs_of_nonneg hpow_nn]
            have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
            exact mul_le_of_le_one_left hpow_nn hmu
      _ = (N : ℝ) * ((N + 1 : ℝ) ^ d) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hNsub : (N + 1 - 1 : ℕ) = N := by omega
            rw [hNsub]
      _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ d) := by gcongr
      _ = 2 * (N : ℝ) ^ (d + 1) := by rw [pow_succ']; ring
  have htri : |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| ≤
      |T₁| + |T₂| + |T₃| := by
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hbin_sum := sum_binomial_harmonic_bound hd hN
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hbin_sum ⊢
    norm_num at hT₁
    have hT₁' : |T₁| ≤ (N : ℝ) ^ 3 * Real.log N :=
      hT₁.trans (le_mul_of_one_le_right (by positivity) hlog1)
    have hT₂' : |T₂| ≤ 30 * (N : ℝ) ^ 3 * Real.log N := by
      calc
        |T₂| ≤ (N : ℝ) ^ 4 * (30 * Real.log N / N) := hT₂.trans (by gcongr)
        _ = 30 * (N : ℝ) ^ 3 * Real.log N := by field_simp [hN_pos.ne']
    have hT₃' : |T₃| ≤ 2 * (N : ℝ) ^ 3 * Real.log N := by
      calc
        |T₃| ≤ 2 * (N : ℝ) ^ 3 := hT₃
        _ ≤ 2 * (N : ℝ) ^ 3 * Real.log N := le_mul_of_one_le_right (by positivity) hlog1
    have hlog_nn : 0 ≤ (N : ℝ) ^ 3 * Real.log N := by positivity
    calc
      |((visiblePairs 2 N).card : ℝ) - (N : ℝ) ^ (2 * 2) / realZeta 2|
        ≤ |T₁| + |T₂| + |T₃| := htri
      _ ≤ (N : ℝ) ^ 3 * Real.log N + 30 * (N : ℝ) ^ 3 * Real.log N +
            2 * (N : ℝ) ^ 3 * Real.log N := by linarith
      _ = 33 * ((N : ℝ) ^ 3 * Real.log N) := by ring
      _ ≤ 103 * ((N : ℝ) ^ 3 * Real.log N) := by gcongr; norm_num
      _ = 103 * (N : ℝ) ^ 3 * Real.log N := by ring
  · have hne2 : d ≠ 2 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hbin_sum ⊢
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpow_le : (N : ℝ) ^ (d + 1) ≤ (N : ℝ) ^ (2 * d - 1) :=
      pow_le_pow_right₀ hN1R (by omega)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    have hd_pos : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hT₁' : |T₁| ≤ (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by
      calc
        |T₁| ≤ (N : ℝ) ^ (d + 1) / ((d : ℝ) - 1) := hT₁
        _ ≤ (N : ℝ) ^ (d + 1) := div_le_self (by positivity) hd1
        _ ≤ (N : ℝ) ^ (2 * d - 1) := hpow_le
        _ ≤ (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := le_mul_of_one_le_left (by positivity) hd_pos
    have hT₂' : |T₂| ≤ 100 * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by
      have hpow_div : (N : ℝ) ^ (2 * d) / (N : ℝ) = (N : ℝ) ^ (2 * d - 1) := by
        have hexp : 2 * d = (2 * d - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
        field_simp [hN_pos.ne']
      calc
        |T₂| ≤ (N : ℝ) ^ (2 * d) * (100 * (d : ℝ) / N) := hT₂.trans (by gcongr)
        _ = 100 * (d : ℝ) * ((N : ℝ) ^ (2 * d) / N) := by ring
        _ = 100 * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by rw [hpow_div]
    have hT₃' : |T₃| ≤ 2 * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by
      calc
        |T₃| ≤ 2 * (N : ℝ) ^ (d + 1) := hT₃
        _ ≤ 2 * (N : ℝ) ^ (2 * d - 1) := by gcongr
        _ ≤ 2 * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := by
            have : (N : ℝ) ^ (2 * d - 1) ≤ (d : ℝ) * (N : ℝ) ^ (2 * d - 1) :=
              le_mul_of_one_le_left (by positivity) hd_pos
            linarith
    linarith

/-- Lower-bound corollary of `lemmaEstimateOmega`: for $d \ge 2$ and sufficiently large $N / d$,
$\#\Omega \ge \frac{N^{2d}}{2 \zeta(d)}$. -/
theorem exists_card_visiblePairs_ge :
    ∃ K₀ : ℕ, 3 ≤ K₀ ∧ ∀ {d N : ℕ}, 2 ≤ d → K₀ * d ≤ N →
      (N : ℝ) ^ (2 * d) / (2 * realZeta d) ≤ ((visiblePairs d N).card : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hEst⟩ := lemmaEstimateOmega
  let K₀ : ℕ := Nat.ceil (32 * C₀ ^ 2 + 4 * C₀) + 3
  refine ⟨K₀, by omega, fun {d N} hd hN ↦ ?_⟩
  have hK₀_ge : 32 * C₀ ^ 2 + 4 * C₀ ≤ (K₀ : ℝ) := by
    have h1 : 32 * C₀ ^ 2 + 4 * C₀ ≤ (Nat.ceil (32 * C₀ ^ 2 + 4 * C₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (32 * C₀ ^ 2 + 4 * C₀) : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (32 * C₀ ^ 2 + 4 * C₀) ≤ K₀)
    exact h1.trans h2
  have h3dN : 3 * d ≤ N := (Nat.mul_le_mul_right d (by omega : 3 ≤ K₀)).trans hN
  have hEst_dN := hEst hd h3dN
  have hz_le : realZeta d ≤ 2 := realZeta_le_two hd
  have hz_pos : 0 < realZeta d := lt_trans zero_lt_one (one_lt_realZeta hd)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hquarter : (N : ℝ) ^ (2 * d) / 4 ≤ (N : ℝ) ^ (2 * d) / (2 * realZeta d) := by
    gcongr
    linarith
  have herr_quarter : |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| ≤
      (N : ℝ) ^ (2 * d) / 4 := by
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hEst_dN
      have hK_sq : (64 * C₀ ^ 2 : ℝ) ≤ (N : ℝ) := by
        have h2K : (2 * K₀ : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * K₀ ≤ N)
        nlinarith [sq_nonneg C₀]
      have hsqrt : 8 * C₀ ≤ Real.sqrt N := by
        have hsq : (8 * C₀) ^ 2 ≤ (N : ℝ) := by linarith
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C₀)] using Real.sqrt_le_sqrt hsq
      have hlog : Real.log N ≤ 2 * Real.sqrt N := by
        have hsqN : (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hN_pos.le).symm
        have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        calc
          Real.log N = Real.log ((Real.sqrt N) ^ 2) := by rw [← hsqN]
          _ = 2 * Real.log (Real.sqrt N) := by rw [Real.log_pow]; norm_num
          _ ≤ 2 * (Real.sqrt N - 1) := by
                gcongr
                exact Real.log_le_sub_one_of_pos hsqrt_pos
          _ ≤ 2 * Real.sqrt N := by linarith
      have hdiv_sqrt : C₀ * Real.log N ≤ (N : ℝ) / 4 := by
        have h1 : C₀ * Real.log N ≤ 2 * C₀ * Real.sqrt N := by nlinarith [hC₀_pos]
        have h2 : 8 * C₀ * Real.sqrt N ≤ (Real.sqrt N) * (Real.sqrt N) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
        have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
        linarith
      calc
        |((visiblePairs 2 N).card : ℝ) - (N : ℝ) ^ (2 * 2) / realZeta 2|
          ≤ C₀ * (N : ℝ) ^ 3 * Real.log N := hEst_dN
        _ = (N : ℝ) ^ 3 * (C₀ * Real.log N) := by ring
        _ ≤ (N : ℝ) ^ 3 * ((N : ℝ) / 4) := by gcongr
        _ = (N : ℝ) ^ (2 * 2) / 4 := by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hEst_dN
      have h4C : 4 * C₀ * (d : ℝ) ≤ (N : ℝ) := by
        have hKd : (K₀ : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have h4CK : 4 * C₀ ≤ (K₀ : ℝ) := by linarith [sq_nonneg C₀]
        nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      have hpow_eq : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ (2 * d - 1) * (N : ℝ) := by
        have hexp : 2 * d = (2 * d - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
      calc
        |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d|
          ≤ C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1) := hEst_dN
        _ = ((4 * C₀ * (d : ℝ)) * (N : ℝ) ^ (2 * d - 1)) / 4 := by ring
        _ ≤ ((N : ℝ) * (N : ℝ) ^ (2 * d - 1)) / 4 := by gcongr
        _ = (N : ℝ) ^ (2 * d) / 4 := by rw [hpow_eq]; ring
  have hsub := (abs_le.mp herr_quarter).1
  have hhalf :
      (N : ℝ) ^ (2 * d) / realZeta d - (N : ℝ) ^ (2 * d) / (2 * realZeta d) =
        (N : ℝ) ^ (2 * d) / (2 * realZeta d) := by
    field_simp [hz_pos.ne']
    ring
  linarith

end Papers.arxiv_2204_03147

end
