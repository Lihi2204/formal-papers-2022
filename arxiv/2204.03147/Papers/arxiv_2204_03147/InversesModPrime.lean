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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_03147.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Kloosterman.Defs
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Distribution of Modular Inverses Modulo a Prime (`eqLehmer` and `LemmaCor2003`)

This module develops discrete Fourier analysis on `ZMod p` and applications of Weil's bound for
Kloosterman sums (`PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound`) used in Section 2
of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`), all proved under standard Lean
axioms:

1. **Lehmer's arithmetic progression bound (`eqLehmer`)**: for arithmetic progressions
   $I, J \subseteq \{1, \dots, p - 1\}$ with steps $d_1, d_2 \ge 1$, the number of pairs
   $(a, b) \in I \times J$ with $a b \equiv 1 \pmod p$ equals $\#I \cdot \#J / p + O(\sqrt{p}
   \log^2 p)$ (`lehmer_ap_count`), together with its specializations to intervals
   (`lehmer_interval_count`) and equal-residue modular-inverse pairs (`lehmer_residue_count`).
2. **Mean-square shifted-inverse differences (`LemmaCor2003` / `eqCor2003`)**: via the Möbius
   substitution $t = 1 + h x^{-1}$ reducing the exponential sum
   $\sum_{x \ne 0, -h} \psi(a (x + h)^{-1} + b x^{-1})$ to a single Kloosterman sum, we prove
   $\sum_{x \in \mathbb{F}_p \setminus \{0, -h\}} |(x + h)^{-1} - x^{-1}|^2 = p^3 / 6 +
   O(p^{5/2} \log^2 p)$ (`lemmaCor2003`).

## Main declarations

- `arithProg`, `arithProg_def`, `mem_arithProg`, `card_arithProg`: finite arithmetic progressions.
- `primeDimFilter`, `primeDimFilter_def`, `eventually_primeDimFilter`, `primeDimFilter_neBot`:
  filter of dimensions $d \ge 2$ with $d + 1$ prime tending to infinity.
- `lehmer_ap_count`, `lehmer_interval_count`, `lehmer_residue_count`: Lehmer's equidistribution
  bounds for modular inverses in arithmetic progressions, intervals, and residue classes.
- `lemmaCor2003`: Lemma `LemmaCor2003` (`eqCor2003`).

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 2.1.2 (`eqLehmer`): `arithProg`, `lehmer_ap_count`, `lehmer_interval_count`,
    `lehmer_residue_count`.
  - Section 2.2.2 (`LemmaCor2003`, `eqCor2003`): `lemmaCor2003`.
-/

public section

namespace Papers.arxiv_2204_03147

/-! ### Arithmetic progressions and prime-dimension filter -/

/-- The finite arithmetic progression $\{a_0 + k d : 0 \le k < m\} \subset \mathbb{N}$. -/
def arithProg (a₀ d m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun k ↦ a₀ + k * d

/-- Definitional expansion of `arithProg`. -/
theorem arithProg_def (a₀ d m : ℕ) :
    arithProg a₀ d m = (Finset.range m).image (fun k ↦ a₀ + k * d) := by rfl

/-- Membership characterization for `arithProg`. -/
@[simp]
theorem mem_arithProg {a₀ d m n : ℕ} :
    n ∈ arithProg a₀ d m ↔ ∃ k < m, a₀ + k * d = n := by
  simp [arithProg]

/-- Cardinality of a non-degenerate arithmetic progression ($d \ge 1$). -/
theorem card_arithProg {a₀ d m : ℕ} (hd : 1 ≤ d) : (arithProg a₀ d m).card = m := by
  rw [arithProg, Finset.card_image_of_injective, Finset.card_range]
  intro k₁ k₂ h
  dsimp only at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)

/-- Filter of dimensions $d \ge 2$ such that $p = d + 1$ is prime, as $d \to \infty$. -/
def primeDimFilter : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {d : ℕ | 2 ≤ d ∧ (d + 1).Prime}

/-- Definitional expansion of `primeDimFilter`. -/
theorem primeDimFilter_def :
    primeDimFilter = Filter.atTop ⊓ Filter.principal {d : ℕ | 2 ≤ d ∧ (d + 1).Prime} := by rfl

/-- Eventual quantification along `primeDimFilter`. -/
theorem eventually_primeDimFilter {P : ℕ → Prop} :
    (∀ᶠ d in primeDimFilter, P d) ↔ ∃ D : ℕ, ∀ d ≥ D, 2 ≤ d → (d + 1).Prime → P d := by
  simp [primeDimFilter, Filter.eventually_inf_principal, Filter.eventually_atTop]

/-- `primeDimFilter` is nontrivial (`NeBot`), by infinitude of primes. -/
theorem primeDimFilter_neBot : primeDimFilter.NeBot := by
  rw [primeDimFilter, Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N 2 + 1)
  refine ⟨p - 1, hN (p - 1) (by omega), ⟨by omega, ?_⟩⟩
  rwa [Nat.sub_add_cancel (by omega)]

/-! ### Elementary logarithm and `ZMod` summation helpers -/

private theorem half_le_log_of_prime {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ Real.log p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hlog2.le.trans (Real.log_le_log (by positivity) h2)

private theorem one_le_four_sqrt_log_sq {p : ℕ} (hp : p.Prime) :
    (1 : ℝ) ≤ 4 * Real.sqrt p * (Real.log p) ^ 2 := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le)
  have hlog := half_le_log_of_prime hp
  nlinarith [sq_nonneg (Real.log p)]

private theorem rpow_five_halves_pos {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_two,
    ← Real.sqrt_eq_rpow]

private theorem sum_zmod_eq_sum_range {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) : ∑ y : ZMod p, f y.val = ∑ u ∈ Finset.range p, f u := by
  refine Finset.sum_nbij (fun y : ZMod p ↦ y.val) ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_range.mpr (ZMod.val_lt y)
  · intro y₁ _ y₂ _ h; exact ZMod.val_injective p h
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_range] at hu
    exact ⟨(u : ZMod p), Finset.mem_coe.mpr (Finset.mem_univ _), ZMod.val_natCast_of_lt hu⟩
  · intro _ _; rfl

private theorem sum_ne_zero_eq_kloostermanSum {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ZMod.stdExpChar p (a * x + b * x⁻¹) =
      AddChar.kloostermanSum ZMod.stdAddChar a b := by
  rw [AddChar.kloostermanSum_def]
  symm
  refine Finset.sum_nbij (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩
  · intro u₁ _ u₂ _ h; exact Units.ext h
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact ⟨Units.mk0 x hx.2, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro u _; rw [← ZMod.stdExpChar_eq_stdAddChar, Units.val_inv_eq_inv_val]

private theorem stdAddChar_ne_one_of_prime {p : ℕ} [Fact p.Prime] :
    (ZMod.stdAddChar (N := p) : AddChar (ZMod p) ℂ) ≠ 1 := fun h ↦ by
  have h1 := ZMod.isPrimitive_stdAddChar p (one_ne_zero : (1 : ZMod p) ≠ 0)
  rw [h, AddChar.mulShift_one] at h1
  exact h1 rfl

/-! ### Discrete Fourier analysis on `ZMod p` -/

private noncomputable def zmodFourierCoeff {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (a : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ y : ZMod p, f y * star (ZMod.stdExpChar p (a * y))

private theorem zmod_fourier_inversion {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (x : ZMod p) :
    f x = ∑ a : ZMod p, zmodFourierCoeff f a * ZMod.stdExpChar p (a * x) := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [zmodFourierCoeff, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
  have hinner : ∀ y : ZMod p,
      ∑ a : ZMod p, f y * star (ZMod.stdExpChar p (a * y)) * ZMod.stdExpChar p (a * x) =
        f y * if x - y = 0 then (p : ℂ) else 0 := by
    intro y
    have hterm : ∀ a : ZMod p,
        f y * star (ZMod.stdExpChar p (a * y)) * ZMod.stdExpChar p (a * x) =
          f y * ZMod.stdExpChar p ((x - y) * a) := by
      intro a; rw [ZMod.star_stdExpChar, mul_assoc, ← ZMod.stdExpChar_add]; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, ZMod.sum_stdExpChar_mul]
  simp_rw [hinner]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [sub_ne_zero.mpr hyx.symm])
    (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
  simp only [sub_self, ↓reduceIte]
  field_simp [hpne]

private theorem fourier_bilinear_sum {p : ℕ} [NeZero p] {ι : Type*} (S : Finset ι)
    (u₁ u₂ : ι → ZMod p) (f₁ f₂ : ZMod p → ℂ) :
    ∑ x ∈ S, f₁ (u₁ x) * f₂ (u₂ x) =
      ∑ ab : ZMod p × ZMod p,
        zmodFourierCoeff f₁ ab.1 * zmodFourierCoeff f₂ ab.2 *
          ∑ x ∈ S, ZMod.stdExpChar p (ab.1 * u₁ x + ab.2 * u₂ x) := by
  calc ∑ x ∈ S, f₁ (u₁ x) * f₂ (u₂ x)
      = ∑ x ∈ S, (∑ a : ZMod p, zmodFourierCoeff f₁ a * ZMod.stdExpChar p (a * u₁ x)) *
          (∑ b : ZMod p, zmodFourierCoeff f₂ b * ZMod.stdExpChar p (b * u₂ x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← zmod_fourier_inversion f₁ (u₁ x), ← zmod_fourier_inversion f₂ (u₂ x)]
    _ = ∑ x ∈ S, ∑ a : ZMod p, ∑ b : ZMod p,
          zmodFourierCoeff f₁ a * zmodFourierCoeff f₂ b *
            ZMod.stdExpChar p (a * u₁ x + b * u₂ x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ZMod.stdExpChar_add]; ring
    _ = ∑ a : ZMod p, ∑ b : ZMod p,
          zmodFourierCoeff f₁ a * zmodFourierCoeff f₂ b *
            ∑ x ∈ S, ZMod.stdExpChar p (a * u₁ x + b * u₂ x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
    _ = ∑ ab : ZMod p × ZMod p,
          zmodFourierCoeff f₁ ab.1 * zmodFourierCoeff f₂ ab.2 *
            ∑ x ∈ S, ZMod.stdExpChar p (ab.1 * u₁ x + ab.2 * u₂ x) := by
        rw [Fintype.sum_prod_type]

private theorem norm_sum_erase_zero_prod_le {p : ℕ} [NeZero p]
    (c₁ c₂ : ZMod p → ℂ) (K : ZMod p → ZMod p → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ‖K a b‖ ≤ B) :
    ‖∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
        c₁ ab.1 * c₂ ab.2 * K ab.1 ab.2‖ ≤
      B * ((∑ a : ZMod p, ‖c₁ a‖) * (∑ b : ZMod p, ‖c₂ b‖)) := by
  have hpt : ∀ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
      ‖c₁ ab.1 * c₂ ab.2 * K ab.1 ab.2‖ ≤ B * (‖c₁ ab.1‖ * ‖c₂ ab.2‖) := by
    intro ab hab
    have hab0 : ab.1 ≠ 0 ∨ ab.2 ≠ 0 := by
      have hne := (Finset.mem_erase.mp hab).1
      by_contra! hboth; exact hne (Prod.ext hboth.1 hboth.2)
    rw [norm_mul, norm_mul]
    calc ‖c₁ ab.1‖ * ‖c₂ ab.2‖ * ‖K ab.1 ab.2‖
        ≤ ‖c₁ ab.1‖ * ‖c₂ ab.2‖ * B := mul_le_mul_of_nonneg_left (hK ab.1 ab.2 hab0) (by positivity)
      _ = B * (‖c₁ ab.1‖ * ‖c₂ ab.2‖) := by ring
  have hsub : ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0), ‖c₁ ab.1‖ * ‖c₂ ab.2‖ ≤
      (∑ a : ZMod p, ‖c₁ a‖) * (∑ b : ZMod p, ‖c₂ b‖) := by
    calc ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0), ‖c₁ ab.1‖ * ‖c₂ ab.2‖
        ≤ ∑ ab : ZMod p × ZMod p, ‖c₁ ab.1‖ * ‖c₂ ab.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = (∑ a : ZMod p, ‖c₁ a‖) * (∑ b : ZMod p, ‖c₂ b‖) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  calc ‖∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          c₁ ab.1 * c₂ ab.2 * K ab.1 ab.2‖
      ≤ ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          ‖c₁ ab.1 * c₂ ab.2 * K ab.1 ab.2‖ := norm_sum_le _ _
    _ ≤ ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          B * (‖c₁ ab.1‖ * ‖c₂ ab.2‖) := Finset.sum_le_sum hpt
    _ = B * ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          ‖c₁ ab.1‖ * ‖c₂ ab.2‖ := by rw [← Finset.mul_sum]
    _ ≤ B * ((∑ a : ZMod p, ‖c₁ a‖) * (∑ b : ZMod p, ‖c₂ b‖)) :=
        mul_le_mul_of_nonneg_left hsub hB

private theorem distInt_div_ge_min {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    (min (k : ℝ) ((p - k : ℕ) : ℝ)) / p ≤ Real.distInt ((k : ℝ) / p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((k : ℝ) / p)
  rw [hm]
  have hpk : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkp)
  by_cases hm0 : m ≤ 0
  · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hkp_nn : (0 : ℝ) ≤ (k : ℝ) / p := by positivity
    have hge : (k : ℝ) / p ≤ |(k : ℝ) / p - m| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hp_pos.le).trans hge
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
    have hlt1 : (k : ℝ) / p < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hkp)
    have hge : ((p - k : ℕ) : ℝ) / p ≤ |(k : ℝ) / p - m| := by
      rw [abs_of_nonpos (by linarith), neg_sub, hpk, sub_div, div_self hp_pos.ne']
      linarith
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hp_pos.le).trans hge

private theorem norm_stdExpChar_sub_one_ge {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r ≠ 0) :
    4 * (min (r.val : ℝ) ((p - r.val : ℕ) : ℝ)) / p ≤ ‖ZMod.stdExpChar p r - 1‖ := by
  have hr_pos : 1 ≤ r.val := by
    by_contra! h0; exact hr ((ZMod.val_eq_zero r).mp (by omega))
  rw [ZMod.stdExpChar_def]
  have h1 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((r.val : ℝ) / p)
  have h2 := distInt_div_ge_min hr_pos (ZMod.val_lt r)
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4),
    show 4 * (min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) / p) =
      4 * min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) / p by ring]

private theorem stdExpChar_ne_one_of_ne_zero {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r ≠ 0) :
    ZMod.stdExpChar p r ≠ 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hr_pos : 1 ≤ r.val := by
    by_contra! h0; exact hr ((ZMod.val_eq_zero r).mp (by omega))
  have hr_lt : r.val < p := ZMod.val_lt r
  have hmin_pos : (0 : ℝ) < min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) :=
    lt_min (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hlb := norm_stdExpChar_sub_one_ge hr
  intro heq
  rw [heq, sub_self, norm_zero] at hlb
  have : (0 : ℝ) < 4 * min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) / p := by positivity
  linarith

private theorem sum_inv_norm_stdExpChar_sub_one_le {p : ℕ} [Fact p.Prime] :
    ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ‖ZMod.stdExpChar p r - 1‖⁻¹ ≤ (3 / 2 : ℝ) * p * Real.log p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpt : ∀ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ‖ZMod.stdExpChar p r - 1‖⁻¹ ≤
        ((p : ℝ) / 4) * ((r.val : ℝ)⁻¹ + ((p - r.val : ℕ) : ℝ)⁻¹) := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hr_pos : 1 ≤ r.val := by
      by_contra! h0; exact hr0 ((ZMod.val_eq_zero r).mp (by omega))
    have hr_lt : r.val < p := ZMod.val_lt r
    have ha : (0 : ℝ) < r.val := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < (p - r.val : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmin_pos : (0 : ℝ) < min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) := lt_min ha hb
    have hinv_min : (min (r.val : ℝ) ((p - r.val : ℕ) : ℝ))⁻¹ ≤
        (r.val : ℝ)⁻¹ + ((p - r.val : ℕ) : ℝ)⁻¹ := by
      rcases le_total (r.val : ℝ) ((p - r.val : ℕ) : ℝ) with hle | hle
      · rw [min_eq_left hle]; linarith [inv_nonneg.mpr hb.le]
      · rw [min_eq_right hle]; linarith [inv_nonneg.mpr ha.le]
    calc ‖ZMod.stdExpChar p r - 1‖⁻¹
        ≤ (4 * min (r.val : ℝ) ((p - r.val : ℕ) : ℝ) / p)⁻¹ :=
          inv_anti₀ (by positivity) (norm_stdExpChar_sub_one_ge hr0)
      _ = ((p : ℝ) / 4) * (min (r.val : ℝ) ((p - r.val : ℕ) : ℝ))⁻¹ := by
          field_simp [hp_pos.ne', hmin_pos.ne']
      _ ≤ ((p : ℝ) / 4) * ((r.val : ℝ)⁻¹ + ((p - r.val : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_min (by positivity)
  have hbij : ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ((r.val : ℝ)⁻¹ + ((p - r.val : ℕ) : ℝ)⁻¹) =
      ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℝ)⁻¹ + ((p - k : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_nbij (fun r : ZMod p ↦ r.val) ?_ ?_ ?_ ?_
    · intro r hr
      have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
      have hr_pos : 1 ≤ r.val := by
        by_contra! h0; exact hr0 ((ZMod.val_eq_zero r).mp (by omega))
      exact Finset.mem_Icc.mpr ⟨hr_pos, by have := ZMod.val_lt r; omega⟩
    · intro r₁ _ r₂ _ h; exact ZMod.val_injective p h
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨(k : ZMod p), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
        ZMod.val_natCast_of_lt (by omega)⟩
      intro h0
      have hval := ZMod.val_natCast_of_lt (a := k) (n := p) (by omega)
      rw [h0, ZMod.val_zero] at hval; omega
    · intro _ _; rfl
  have hrev : ∑ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℝ)⁻¹ := by
    refine Finset.sum_nbij (fun k ↦ p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      dsimp only at h; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨p - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp only; omega⟩
    · intro _ _; rfl
  have hharm : ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℝ)⁻¹ ≤ 3 * Real.log p := by
    calc ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 p, (k : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            (fun _ _ _ ↦ by positivity)
      _ = (harmonic p : ℝ) := by simp [harmonic_eq_sum_Icc]
      _ ≤ 1 + Real.log p := harmonic_le_one_add_log p
      _ ≤ 3 * Real.log p := by linarith [half_le_log_of_prime hp]
  calc ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖ZMod.stdExpChar p r - 1‖⁻¹
      ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ((p : ℝ) / 4) * ((r.val : ℝ)⁻¹ + ((p - r.val : ℕ) : ℝ)⁻¹) := Finset.sum_le_sum hpt
    _ = ((p : ℝ) / 4) * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ℝ)⁻¹ + ((p - k : ℕ) : ℝ)⁻¹) := by
        rw [← Finset.mul_sum, hbij]
    _ = ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, hrev]; ring
    _ ≤ ((p : ℝ) / 2) * (3 * Real.log p) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (3 / 2 : ℝ) * p * Real.log p := by ring

private theorem sum_norm_fourierCoeff_arithProg_le {p a₀ d m : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hd_ndvd : ¬ p ∣ d)
    (hsub : ∀ k < m, 1 ≤ a₀ + k * d ∧ a₀ + k * d ≤ p - 1) :
    let S : Finset (ZMod p) := (arithProg a₀ d m).image (Nat.cast : ℕ → ZMod p)
    ∑ a : ZMod p, ‖zmodFourierCoeff (fun y ↦ if y ∈ S then (1 : ℂ) else 0) a‖ ≤
      5 * Real.log p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  intro S
  set f : ZMod p → ℂ := fun y ↦ if y ∈ S then (1 : ℂ) else 0
  have hcast_inj : Set.InjOn (Nat.cast : ℕ → ZMod p) (arithProg a₀ d m) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_coe, mem_arithProg] at hn₁ hn₂
    obtain ⟨k₁, hk₁, rfl⟩ := hn₁; obtain ⟨k₂, hk₂, rfl⟩ := hn₂
    have hlt₁ : a₀ + k₁ * d < p := by have := (hsub k₁ hk₁).2; have := hp.pos; omega
    have hlt₂ : a₀ + k₂ * d < p := by have := (hsub k₂ hk₂).2; have := hp.pos; omega
    have hval := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
  have hm_le : m ≤ p := by
    rw [← card_arithProg (a₀ := a₀) (m := m) hd, ← Finset.card_image_of_injOn hcast_inj]
    exact (Finset.card_le_univ S).trans_eq (ZMod.card p)
  have hf_sum : ∀ a : ZMod p,
      zmodFourierCoeff f a =
        (p : ℂ)⁻¹ * (ZMod.stdExpChar p (-(a * (a₀ : ZMod p))) *
          ∑ k ∈ Finset.range m, (ZMod.stdExpChar p (-(a * (d : ZMod p)))) ^ k) := by
    intro a
    simp only [zmodFourierCoeff, f, ite_mul, one_mul, zero_mul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show (Finset.univ : Finset (ZMod p)).filter (· ∈ S) = S by ext y; simp,
      Finset.sum_image hcast_inj]
    have hstep_inj : Set.InjOn (fun k ↦ a₀ + k * d) (Finset.range m) := fun k₁ _ k₂ _ heq ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by dsimp only at heq; omega)
    rw [arithProg, Finset.sum_image hstep_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ZMod.star_stdExpChar]
    have hpow : ∀ n : ℕ, (ZMod.stdExpChar p (-(a * (d : ZMod p)))) ^ n =
        ZMod.stdExpChar p (-((n : ZMod p) * (a * (d : ZMod p)))) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← ZMod.stdExpChar_add]; congr 1; push_cast; ring
    rw [hpow k, ← ZMod.stdExpChar_add]; congr 1; push_cast; ring
  have h0 : ‖zmodFourierCoeff f 0‖ ≤ 1 := by
    rw [hf_sum 0]
    simp only [zero_mul, neg_zero, ZMod.stdExpChar_zero, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, one_mul, norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hp_pos, mul_one]
    exact_mod_cast hm_le
  have hd_ne : (d : ZMod p) ≠ 0 := fun h0d ↦ hd_ndvd ((ZMod.natCast_eq_zero_iff d p).mp h0d)
  have hne_bound : ∀ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ‖zmodFourierCoeff f a‖ ≤ 2 / p * ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹ := by
    intro a ha
    have hr0 : -(a * (d : ZMod p)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (Finset.mem_filter.mp ha).2 hd_ne)
    rw [hf_sum a, geom_sum_eq (stdExpChar_ne_one_of_ne_zero hr0), norm_mul, norm_mul, norm_inv,
      Complex.norm_natCast, ZMod.norm_stdExpChar, one_mul, norm_div]
    have hnum : ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) ^ m - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow, ZMod.norm_stdExpChar, one_pow, norm_one]; norm_num)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc (p : ℝ)⁻¹ * (‖ZMod.stdExpChar p (-(a * (d : ZMod p))) ^ m - 1‖ *
            ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹)
        ≤ (p : ℝ)⁻¹ * (2 * ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹) := by gcongr
      _ = 2 * (p : ℝ)⁻¹ * ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹ := by ring
  have hbij : ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹ =
      ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ‖ZMod.stdExpChar p r - 1‖⁻¹ := by
    refine Finset.sum_nbij (fun a ↦ -(a * (d : ZMod p))) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, neg_ne_zero.mpr (mul_ne_zero ha.2 hd_ne)⟩
    · intro a₁ _ a₂ _ heq
      dsimp only at heq
      exact mul_right_cancel₀ hd_ne (neg_inj.mp heq)
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter] at hr
      refine ⟨-r * (d : ZMod p)⁻¹, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mul_ne_zero (neg_ne_zero.mpr hr.2) (inv_ne_zero hd_ne)⟩), ?_⟩
      dsimp only
      rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one, neg_neg]
    · intro _ _; rfl
  have hsplit : ∑ a : ZMod p, ‖zmodFourierCoeff f a‖ =
      ‖zmodFourierCoeff f 0‖ +
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff f a‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1; refine Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  rw [hsplit]
  have hrest : ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff f a‖ ≤
      3 * Real.log p := by
    calc ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff f a‖
        ≤ ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            2 / p * ‖ZMod.stdExpChar p (-(a * (d : ZMod p))) - 1‖⁻¹ := Finset.sum_le_sum hne_bound
      _ = 2 / p * ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            ‖ZMod.stdExpChar p r - 1‖⁻¹ := by rw [← Finset.mul_sum, hbij]
      _ ≤ 2 / p * ((3 / 2 : ℝ) * p * Real.log p) :=
          mul_le_mul_of_nonneg_left sum_inv_norm_stdExpChar_sub_one_le (by positivity)
      _ = 3 * Real.log p := by field_simp [hp_pos.ne']
  linarith [half_le_log_of_prime hp]

/-! ### Part 1: Lehmer's arithmetic progression, interval, and residue-class bounds -/

private theorem card_filter_mul_eq_one_le_left {p : ℕ} [Fact p.Prime] {I J : Finset ℕ}
    (hJ : ∀ b ∈ J, 1 ≤ b ∧ b ≤ p - 1) :
    ((I ×ˢ J).filter fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card ≤ I.card := by
  have hp : p.Prime := Fact.out
  let S := (I ×ˢ J).filter fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1
  calc S.card = (S.image Prod.fst).card := by
        symm
        refine Finset.card_image_of_injOn fun ab₁ h₁ ab₂ h₂ hfst ↦ ?_
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
        have ha1 : (ab₁.1 : ZMod p) ≠ 0 := fun h0 ↦ by
          have := h₁.2; rw [h0, zero_mul] at this; exact zero_ne_one this
        have hb_eq : (ab₁.2 : ZMod p) = (ab₂.2 : ZMod p) :=
          mul_left_cancel₀ ha1 (by rw [h₁.2, hfst, h₂.2])
        have hval := congrArg ZMod.val hb_eq
        rw [ZMod.val_natCast_of_lt (by have := (hJ ab₁.2 h₁.1.2).2; have := hp.pos; omega),
          ZMod.val_natCast_of_lt (by have := (hJ ab₂.2 h₂.1.2).2; have := hp.pos; omega)] at hval
        exact Prod.ext hfst hval
    _ ≤ I.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun ab hab ↦
        (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)

private theorem lehmer_ap_dvd_left {p a₀ d₁ m₁ b₀ d₂ m₂ : ℕ} [Fact p.Prime]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₁_dvd : p ∣ d₁)
    (hsub₁ : ∀ k < m₁, 1 ≤ a₀ + k * d₁ ∧ a₀ + k * d₁ ≤ p - 1)
    (hsub₂ : ∀ k < m₂, 1 ≤ b₀ + k * d₂ ∧ b₀ + k * d₂ ≤ p - 1) :
    |(((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
        fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
      (m₁ : ℝ) * (m₂ : ℝ) / p| ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hd₁_ge : p ≤ d₁ := Nat.le_of_dvd (by omega) hd₁_dvd
  have hm₁_le1 : m₁ ≤ 1 := by
    by_contra! hm1
    have h0 := (hsub₁ 0 (by omega)).1; have h1 := (hsub₁ 1 (by omega)).2; omega
  have hJsub : ∀ b ∈ arithProg b₀ d₂ m₂, 1 ≤ b ∧ b ≤ p - 1 := fun b hb ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_arithProg.mp hb; exact hsub₂ k hk
  have hm₂_le : m₂ ≤ p := by
    have hle : (arithProg b₀ d₂ m₂).card ≤ (Finset.Icc 1 (p - 1)).card :=
      Finset.card_le_card fun b hb ↦ Finset.mem_Icc.mpr (hJsub b hb)
    rw [card_arithProg hd₂, Nat.card_Icc] at hle; omega
  have hcard_le : ((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
      fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card ≤ 1 :=
    (card_filter_mul_eq_one_le_left hJsub).trans (by rw [card_arithProg hd₁]; exact hm₁_le1)
  have hcardR : (((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
      fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le
  have hmain_le : (m₁ : ℝ) * (m₂ : ℝ) / p ≤ 1 := by
    rw [div_le_one hp_pos]
    have h1 : (m₁ : ℝ) ≤ 1 := by exact_mod_cast hm₁_le1
    have h2 : (m₂ : ℝ) ≤ p := by exact_mod_cast hm₂_le
    nlinarith
  have hcard_nn : (0 : ℝ) ≤ (((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
      fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (m₁ : ℝ) * (m₂ : ℝ) / p by positivity]⟩

/-- **Lehmer's bound on modular inverses in arithmetic progressions** (`eqLehmer`, Section 2.1.2):
for arithmetic progressions $I, J \subseteq \{1, \dots, p - 1\}$ of lengths $m_1, m_2$ and steps
$d_1, d_2 \ge 1$, the number of pairs $(a, b) \in I \times J$ with $a b \equiv 1 \pmod p$ satisfies
$\#\{(a, b) \in I \times J : a b \equiv 1 \pmod p\} = m_1 m_2 / p + O(\sqrt{p} \log^2 p)$. -/
theorem lehmer_ap_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime → ∀ {a₀ d₁ m₁ b₀ d₂ m₂ : ℕ},
      1 ≤ d₁ → 1 ≤ d₂ →
      (∀ k < m₁, 1 ≤ a₀ + k * d₁ ∧ a₀ + k * d₁ ≤ p - 1) →
      (∀ k < m₂, 1 ≤ b₀ + k * d₂ ∧ b₀ + k * d₂ ≤ p - 1) →
      |(((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
        (m₁ : ℝ) * (m₂ : ℝ) / p| ≤ C * Real.sqrt p * (Real.log p) ^ 2 := by
  refine ⟨54, by norm_num, ?_⟩
  intro p hp a₀ d₁ m₁ b₀ d₂ m₂ hd₁ hd₂ hsub₁ hsub₂
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1_le_err := one_le_four_sqrt_log_sq hp
  by_cases hd₁_dvd : p ∣ d₁
  · exact (lehmer_ap_dvd_left hd₁ hd₂ hd₁_dvd hsub₁ hsub₂).trans (by linarith)
  · by_cases hd₂_dvd : p ∣ d₂
    · have hswap : ((arithProg a₀ d₁ m₁ ×ˢ arithProg b₀ d₂ m₂).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card =
          ((arithProg b₀ d₂ m₂ ×ˢ arithProg a₀ d₁ m₁).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card := by
        refine Finset.card_nbij (fun ab ↦ (ab.2, ab.1)) ?_ ?_ ?_
        · intro ab hab
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab ⊢
          exact ⟨⟨hab.1.2, hab.1.1⟩, by dsimp only; rw [mul_comm]; exact hab.2⟩
        · intro ab₁ _ ab₂ _ h; dsimp only at h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ab hab
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
          exact ⟨(ab.2, ab.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hab.1.2, hab.1.1⟩, by rw [mul_comm]; exact hab.2⟩), rfl⟩
      rw [hswap, mul_comm (m₁ : ℝ) (m₂ : ℝ)]
      exact (lehmer_ap_dvd_left hd₂ hd₁ hd₂_dvd hsub₂ hsub₁).trans (by linarith)
    · set I := arithProg a₀ d₁ m₁
      set J := arithProg b₀ d₂ m₂
      set S₁ : Finset (ZMod p) := I.image (Nat.cast : ℕ → ZMod p)
      set S₂ : Finset (ZMod p) := J.image (Nat.cast : ℕ → ZMod p)
      set f₁ : ZMod p → ℂ := fun y ↦ if y ∈ S₁ then 1 else 0
      set f₂ : ZMod p → ℂ := fun y ↦ if y ∈ S₂ then 1 else 0
      have hIsub : ∀ a ∈ I, 1 ≤ a ∧ a ≤ p - 1 := fun a ha ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_arithProg.mp ha; exact hsub₁ k hk
      have hJsub : ∀ b ∈ J, 1 ≤ b ∧ b ≤ p - 1 := fun b hb ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_arithProg.mp hb; exact hsub₂ k hk
      have hS₁card : S₁.card = m₁ := by
        rw [Finset.card_image_of_injOn, card_arithProg hd₁]
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ < p := by have := (hIsub n₁ hn₁).2; have := hp.pos; omega
        have h2 : n₂ < p := by have := (hIsub n₂ hn₂).2; have := hp.pos; omega
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      have hS₂card : S₂.card = m₂ := by
        rw [Finset.card_image_of_injOn, card_arithProg hd₂]
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : n₁ < p := by have := (hJsub n₁ hn₁).2; have := hp.pos; omega
        have h2 : n₂ < p := by have := (hJsub n₂ hn₂).2; have := hp.pos; omega
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      have hm₁_le : m₁ ≤ p := by
        rw [← hS₁card]; exact (Finset.card_le_univ S₁).trans_eq (ZMod.card p)
      have hm₂_le : m₂ ≤ p := by
        rw [← hS₂card]; exact (Finset.card_le_univ S₂).trans_eq (ZMod.card p)
      have hcard_eq : (((I ×ˢ J).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℂ) =
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), f₁ x * f₂ x⁻¹ := by
        have hbij : ((I ×ˢ J).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card =
            (((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).filter
              fun x ↦ x ∈ S₁ ∧ x⁻¹ ∈ S₂).card := by
          refine Finset.card_nbij (fun ab ↦ (ab.1 : ZMod p)) ?_ ?_ ?_
          · intro ab hab
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
            have ha0 : (ab.1 : ZMod p) ≠ 0 := fun h0 ↦ by
              have := hab.2; rw [h0, zero_mul] at this; exact zero_ne_one this
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, ha0⟩, Finset.mem_image_of_mem _ hab.1.1, ?_⟩
            rw [inv_eq_of_mul_eq_one_right hab.2]
            exact Finset.mem_image_of_mem _ hab.1.2
          · intro ab₁ h₁ ab₂ h₂ heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
            have ha₁ : (ab₁.1 : ZMod p) ≠ 0 := fun h0 ↦ by
              have := h₁.2; rw [h0, zero_mul] at this; exact zero_ne_one this
            have hb_eq : (ab₁.2 : ZMod p) = (ab₂.2 : ZMod p) :=
              mul_left_cancel₀ ha₁ (by rw [h₁.2, heq, h₂.2])
            have ha1 : ab₁.1 < p := by have := (hIsub ab₁.1 h₁.1.1).2; have := hp.pos; omega
            have ha2 : ab₂.1 < p := by have := (hIsub ab₂.1 h₂.1.1).2; have := hp.pos; omega
            have hb1 : ab₁.2 < p := by have := (hJsub ab₁.2 h₁.1.2).2; have := hp.pos; omega
            have hb2 : ab₂.2 < p := by have := (hJsub ab₂.2 h₂.1.2).2; have := hp.pos; omega
            have hv1 := congrArg ZMod.val heq
            have hv2 := congrArg ZMod.val hb_eq
            rw [ZMod.val_natCast_of_lt ha1, ZMod.val_natCast_of_lt ha2] at hv1
            rw [ZMod.val_natCast_of_lt hb1, ZMod.val_natCast_of_lt hb2] at hv2
            exact Prod.ext hv1 hv2
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx
            obtain ⟨a, haI, hax⟩ := Finset.mem_image.mp hx.2.1
            obtain ⟨b, hbJ, hbx⟩ := Finset.mem_image.mp hx.2.2
            refine ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨haI, hbJ⟩, by rw [hax, hbx, mul_inv_cancel₀ hx.1.2]⟩), hax⟩
        rw [hbij]
        have hite : ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), f₁ x * f₂ x⁻¹ =
            ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              if x ∈ S₁ ∧ x⁻¹ ∈ S₂ then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [f₁, f₂]; split_ifs <;> simp_all
        rw [hite, Finset.sum_boole]
      have hf0 : ∀ (S : Finset (ZMod p)),
          zmodFourierCoeff (fun y ↦ if y ∈ S then (1 : ℂ) else 0) 0 = (S.card : ℂ) / p := by
        intro S
        simp only [zmodFourierCoeff, zero_mul, ZMod.stdExpChar_zero, star_one, mul_one,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, div_eq_inv_mul]
      have h00 : zmodFourierCoeff f₁ 0 * zmodFourierCoeff f₂ 0 *
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            ZMod.stdExpChar p ((0 : ZMod p) * x + 0 * x⁻¹) =
          (m₁ : ℂ) * (m₂ : ℂ) / p - (m₁ : ℂ) * (m₂ : ℂ) / (p : ℂ) ^ 2 := by
        rw [hf0 S₁, hf0 S₂, hS₁card, hS₂card, sum_ne_zero_eq_kloostermanSum,
          AddChar.kloostermanSum_zero_zero_field, ZMod.card]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hpC]
      set R : ℝ := (((I ×ˢ J).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
        (m₁ : ℝ) * (m₂ : ℝ) / p
      have hR : (R : ℂ) = -((m₁ : ℂ) * (m₂ : ℂ) / (p : ℂ) ^ 2) +
          ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
            zmodFourierCoeff f₁ ab.1 * zmodFourierCoeff f₂ ab.2 *
              ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
                ZMod.stdExpChar p (ab.1 * x + ab.2 * x⁻¹) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun ab : ZMod p × ZMod p ↦
            zmodFourierCoeff f₁ ab.1 * zmodFourierCoeff f₂ ab.2 *
              ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
                ZMod.stdExpChar p (ab.1 * x + ab.2 * x⁻¹))
          (Finset.mem_univ ((0 : ZMod p), (0 : ZMod p)))
        have hcast : (R : ℂ) = (((I ×ˢ J).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℂ) -
            (m₁ : ℂ) * (m₂ : ℂ) / p := by simp [R]
        rw [hcast, hcard_eq, fourier_bilinear_sum, ← hsplit, h00]; ring
      have hterm1 : ‖-((m₁ : ℂ) * (m₂ : ℂ) / (p : ℂ) ^ 2)‖ ≤ 1 := by
        rw [norm_neg, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
          Complex.norm_natCast, div_le_one (by positivity)]
        have h1 : (m₁ : ℝ) ≤ p := by exact_mod_cast hm₁_le
        have h2 : (m₂ : ℝ) ≤ p := by exact_mod_cast hm₂_le
        nlinarith
      have hterm2 : ‖∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          zmodFourierCoeff f₁ ab.1 * zmodFourierCoeff f₂ ab.2 *
            ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              ZMod.stdExpChar p (ab.1 * x + ab.2 * x⁻¹)‖ ≤
          50 * Real.sqrt p * (Real.log p) ^ 2 := by
        have hK : ∀ a b : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
            ‖∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              ZMod.stdExpChar p (a * x + b * x⁻¹)‖ ≤ 2 * Real.sqrt p := by
          intro a b hab
          rw [sum_ne_zero_eq_kloostermanSum]
          simpa [ZMod.card] using AddChar.norm_kloostermanSum_le_two_mul_sqrt_card
            (F := ZMod p) stdAddChar_ne_one_of_prime hab
        have hL1₁ := sum_norm_fourierCoeff_arithProg_le (p := p) hd₁ hd₁_dvd hsub₁
        have hL1₂ := sum_norm_fourierCoeff_arithProg_le (p := p) hd₂ hd₂_dvd hsub₂
        have hlog_nn : 0 ≤ Real.log p := (half_le_log_of_prime hp).trans' (by norm_num)
        calc ‖_‖ ≤ (2 * Real.sqrt p) *
              ((∑ a : ZMod p, ‖zmodFourierCoeff f₁ a‖) *
                (∑ b : ZMod p, ‖zmodFourierCoeff f₂ b‖)) :=
              norm_sum_erase_zero_prod_le _ _ _ (by positivity) hK
          _ ≤ (2 * Real.sqrt p) * ((5 * Real.log p) * (5 * Real.log p)) := by
              have hnn : 0 ≤ ∑ b : ZMod p, ‖zmodFourierCoeff f₂ b‖ :=
                Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hL1₁ hL1₂ hnn (by positivity)) (by positivity)
          _ = 50 * Real.sqrt p * (Real.log p) ^ 2 := by ring
      have habsR : |R| = ‖(R : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      change |R| ≤ _
      rw [habsR, hR]
      exact (norm_add_le _ _).trans (by linarith [add_le_add hterm1 hterm2])

/-- Specialization of `lehmer_ap_count` to integer intervals $[a_1, a_2) \times [b_1, b_2)
\subseteq [0, p)^2$: the number of modular-inverse pairs in $[a_1, a_2) \times [b_1, b_2)$ equals
$(a_2 - a_1)(b_2 - b_1) / p + O(\sqrt{p} \log^2 p)$. -/
theorem lehmer_interval_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ}, p.Prime → ∀ {a₁ a₂ b₁ b₂ : ℕ},
      a₁ ≤ a₂ → a₂ ≤ p → b₁ ≤ b₂ → b₂ ≤ p →
      |(((Finset.Ico a₁ a₂ ×ˢ Finset.Ico b₁ b₂).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
        ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) / p| ≤
        C * Real.sqrt p * (Real.log p) ^ 2 := by
  obtain ⟨C₀, hC₀, hAP⟩ := lehmer_ap_count
  refine ⟨C₀ + 8, by positivity, ?_⟩
  intro p hp a₁ a₂ b₁ b₂ ha₁₂ ha₂p hb₁₂ hb₂p
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h1_le_err := one_le_four_sqrt_log_sq hp
  set a₁' := max 1 a₁
  set b₁' := max 1 b₁
  have hIco_eq : ∀ {x y : ℕ}, Finset.Ico x y = arithProg x 1 (y - x) := by
    intro x y; ext n; simp only [Finset.mem_Ico, mem_arithProg, mul_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - x, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
  have hfilt_eq :
      ((Finset.Ico a₁ a₂ ×ˢ Finset.Ico b₁ b₂).filter
        fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1) =
      ((arithProg a₁' 1 (a₂ - a₁') ×ˢ arithProg b₁' 1 (b₂ - b₁')).filter
        fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1) := by
    rw [← hIco_eq, ← hIco_eq]
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, a₁', b₁']
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmul⟩
      have ha0 : a ≠ 0 := by rintro rfl; simp at hmul
      have hb0 : b ≠ 0 := by rintro rfl; simp at hmul
      exact ⟨⟨⟨by omega, ha2⟩, ⟨by omega, hb2⟩⟩, hmul⟩
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmul⟩
      exact ⟨⟨⟨by omega, ha2⟩, ⟨by omega, hb2⟩⟩, hmul⟩
  have hmain_ap := hAP hp (a₀ := a₁') (d₁ := 1) (m₁ := a₂ - a₁')
    (b₀ := b₁') (d₂ := 1) (m₂ := b₂ - b₁') le_rfl le_rfl
    (fun k hk ↦ by omega) (fun k hk ↦ by omega)
  rw [← hfilt_eq] at hmain_ap
  have hdiff_main : |(((a₂ - a₁' : ℕ) : ℝ) * ((b₂ - b₁' : ℕ) : ℝ) / p) -
      (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) / p)| ≤ 2 := by
    have hA_bound : ((a₂ - a₁ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : a₂ - a₁ ≤ p)
    have hB_bound : ((b₂ - b₁ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : b₂ - b₁ ≤ p)
    have hAR : ((a₂ - a₁' : ℕ) : ℝ) ≤ ((a₂ - a₁ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a₂ - a₁' ≤ a₂ - a₁)
    have hAR' : ((a₂ - a₁ : ℕ) : ℝ) ≤ ((a₂ - a₁' : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : a₂ - a₁ ≤ (a₂ - a₁') + 1)
    have hBR : ((b₂ - b₁' : ℕ) : ℝ) ≤ ((b₂ - b₁ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : b₂ - b₁' ≤ b₂ - b₁)
    have hBR' : ((b₂ - b₁ : ℕ) : ℝ) ≤ ((b₂ - b₁' : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : b₂ - b₁ ≤ (b₂ - b₁') + 1)
    have hprod_ge : ((a₂ - a₁' : ℕ) : ℝ) * ((b₂ - b₁' : ℕ) : ℝ) ≤
        ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) :=
      mul_le_mul hAR hBR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← sub_div, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos, abs_of_nonpos (by linarith),
      neg_sub]
    nlinarith [Nat.cast_nonneg (α := ℝ) (a₂ - a₁'), Nat.cast_nonneg (α := ℝ) (b₂ - b₁')]
  have htri := abs_add_le
    ((((Finset.Ico a₁ a₂ ×ˢ Finset.Ico b₁ b₂).filter
        fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
      ((a₂ - a₁' : ℕ) : ℝ) * ((b₂ - b₁' : ℕ) : ℝ) / p)
    (((a₂ - a₁' : ℕ) : ℝ) * ((b₂ - b₁' : ℕ) : ℝ) / p -
      ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) / p)
  rw [sub_add_sub_cancel] at htri
  linarith [htri.trans (add_le_add hmain_ap hdiff_main)]

/-- Count of $n \in \{1, \dots, p - 1\}$ with $n \equiv n^{-1} \pmod q$: summing `lehmer_ap_count`
over the $q$ residue classes modulo $q$ gives $p / q + O(q \sqrt{p} \log^2 p)$ (used for
$q \in \{2, 3\}$ in Section 2.1.2). -/
theorem lehmer_residue_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {p q : ℕ}, p.Prime → 1 ≤ q →
      |(((Finset.Icc 1 (p - 1)).filter
          fun n ↦ n % q = modInvRep p n % q).card : ℝ) - (p : ℝ) / q| ≤
        C * (q : ℝ) * Real.sqrt p * (Real.log p) ^ 2 := by
  obtain ⟨C₀, hC₀, hAP⟩ := lehmer_ap_count
  refine ⟨C₀ + 12, by positivity, ?_⟩
  intro p q hp hq
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h1_le_err := one_le_four_sqrt_log_sq hp
  let a0 (r : ℕ) : ℕ := if r = 0 then q else r
  let len (r : ℕ) : ℕ := if r = 0 then (p - 1) / q else (p - 1 + q - r) / q
  have hcls : ∀ r ∈ Finset.range q,
      (Finset.Icc 1 (p - 1)).filter (fun n ↦ n % q = r) = arithProg (a0 r) q (len r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_arithProg, a0, len]
    by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte]
      constructor
      · rintro ⟨⟨hn1, hnp⟩, hmod⟩
        obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
        have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn1
        have hdiv : t ≤ (p - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        refine ⟨t - 1, by omega, ?_⟩
        calc q + (t - 1) * q = (1 + (t - 1)) * q := by ring
          _ = t * q := by rw [show 1 + (t - 1) = t by omega]
          _ = q * t := mul_comm t q
      · rintro ⟨k, hk, rfl⟩
        have hmul : (k + 1) * q ≤ p - 1 :=
          (Nat.le_div_iff_mul_le (by omega)).mp (by omega : k + 1 ≤ (p - 1) / q)
        refine ⟨⟨by nlinarith, by linarith⟩, ?_⟩
        rw [show q + k * q = (k + 1) * q by ring, Nat.mul_mod_left]
    · simp only [hr0, ↓reduceIte]
      constructor
      · rintro ⟨⟨hn1, hnp⟩, hmod⟩
        have hdecomp : r + (n / q) * q = n := by
          have := Nat.div_add_mod n q; rw [hmod] at this; linarith
        have hdiv : n / q ≤ (p - 1 - r) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hadd : (p - 1 + q - r) / q = (p - 1 - r) / q + 1 := by
          rw [show p - 1 + q - r = (p - 1 - r) + q by omega, Nat.add_div_right _ (by omega)]
        exact ⟨n / q, by omega, hdecomp⟩
      · rintro ⟨k, hk, rfl⟩
        have hle : r + k * q ≤ p - 1 := by
          by_cases hrp : r ≤ p - 1
          · have hadd : (p - 1 + q - r) / q = (p - 1 - r) / q + 1 := by
              rw [show p - 1 + q - r = (p - 1 - r) + q by omega, Nat.add_div_right _ (by omega)]
            have hmul : k * q ≤ p - 1 - r := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
            omega
          · have hzero : (p - 1 + q - r) / q = 0 := Nat.div_eq_of_lt (by omega); omega
        exact ⟨⟨by omega, hle⟩, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  have hcount_split :
      ((Finset.Icc 1 (p - 1)).filter fun n ↦ n % q = modInvRep p n % q).card =
      ∑ r ∈ Finset.range q,
        ((arithProg (a0 r) q (len r) ×ˢ arithProg (a0 r) q (len r)).filter
          fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card := by
    have hpart : ((Finset.Icc 1 (p - 1)).filter fun n ↦ n % q = modInvRep p n % q).card =
        ∑ r ∈ Finset.range q,
          ((Finset.Icc 1 (p - 1)).filter fun n ↦ n % q = r ∧ modInvRep p n % q = r).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext n
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨hn, hm⟩ ↦ ⟨n % q, Nat.mod_lt n (by omega), hn, rfl, hm.symm⟩,
          fun ⟨_, _, hn, h1, h2⟩ ↦ ⟨hn, h1.trans h2.symm⟩⟩
      · intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        exact hne ((Finset.mem_filter.mp hn₁).2.1.symm.trans (Finset.mem_filter.mp hn₂).2.1)
    rw [hpart]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← hcls r hr]
    refine Finset.card_nbij (fun n ↦ (n, modInvRep p n)) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦ by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0); omega
      have hinv_pos : 1 ≤ modInvRep p n := by
        rw [modInvRep_def]
        by_contra! h0; exact (inv_ne_zero hn0) ((ZMod.val_eq_zero _).mp (by omega))
      have hinv_le : modInvRep p n ≤ p - 1 := by have := modInvRep_lt (p := p) n; omega
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hn.1.1, hn.1.2⟩, hn.2.1⟩, ⟨⟨hinv_pos, hinv_le⟩, hn.2.2⟩⟩, ?_⟩
      dsimp only; simp only [modInvRep_def, ZMod.natCast_zmod_val, mul_inv_cancel₀ hn0]
    · intro n₁ _ n₂ _ h; exact congrArg Prod.fst h
    · intro ab hab
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_filter,
        Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hab
      have hb_eq : ab.2 = modInvRep p ab.1 := by
        rw [modInvRep_def, inv_eq_of_mul_eq_one_right hab.2,
          ZMod.val_natCast_of_lt (by have := hp.pos; omega)]
      exact ⟨ab.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hab.1.1.1, hab.1.1.2, hb_eq ▸ hab.1.2.2⟩), Prod.ext rfl hb_eq.symm⟩
  have hlen_close : ∀ r ∈ Finset.range q, |((len r : ℕ) : ℝ) - (p : ℝ) / q| ≤ 1 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hqlen : |((len r : ℕ) : ℝ) * q - p| ≤ q := by
      dsimp only [len]
      by_cases hr0 : r = 0
      · subst hr0; simp only [↓reduceIte]
        have hlo : p ≤ ((p - 1) / q) * q + q := by
          have h1 := Nat.div_add_mod (p - 1) q
          rw [mul_comm] at h1
          have h2 := Nat.mod_lt (p - 1) (by omega : 0 < q)
          have h3 := hp.one_le
          omega
        have hhi : ((p - 1) / q) * q ≤ p := (Nat.div_mul_le_self (p - 1) q).trans (Nat.sub_le p 1)
        have hloR : (p : ℝ) ≤ (((p - 1) / q : ℕ) : ℝ) * q + q := by exact_mod_cast hlo
        have hhiR : (((p - 1) / q : ℕ) : ℝ) * q ≤ p := by exact_mod_cast hhi
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      · simp only [hr0, ↓reduceIte]
        have hlo : p ≤ ((p - 1 + q - r) / q) * q + q := by
          have h1 := Nat.div_add_mod (p - 1 + q - r) q
          rw [mul_comm] at h1
          have h2 := Nat.mod_lt (p - 1 + q - r) (by omega : 0 < q)
          omega
        have hhi : ((p - 1 + q - r) / q) * q ≤ p + q :=
          (Nat.div_mul_le_self (p - 1 + q - r) q).trans (by omega)
        have hloR : (p : ℝ) ≤ (((p - 1 + q - r) / q : ℕ) : ℝ) * q + q := by exact_mod_cast hlo
        have hhiR : (((p - 1 + q - r) / q : ℕ) : ℝ) * q ≤ (p : ℝ) + q := by exact_mod_cast hhi
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [show ((len r : ℕ) : ℝ) - (p : ℝ) / q = (((len r : ℕ) : ℝ) * q - p) / q by
      field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
    exact hqlen
  have hmain_sum :
      |∑ r ∈ Finset.range q, (((len r : ℕ) : ℝ) * ((len r : ℕ) : ℝ) / p) - (p : ℝ) / q| ≤
        2 + q := by
    have hsplit_eq : (p : ℝ) / q = ∑ _r ∈ Finset.range q, ((p : ℝ) / q) ^ 2 / p := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hp_pos.ne', hq_pos.ne']
    rw [hsplit_eq, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range q, _|
        ≤ ∑ r ∈ Finset.range q, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range q, (2 / (q : ℝ) + 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hcl := hlen_close r hr
          have hle_sum : ((len r : ℕ) : ℝ) + (p : ℝ) / q ≤ 2 * ((p : ℝ) / q) + 1 := by
            linarith [(abs_le.mp hcl).2]
          have hfac : ((len r : ℕ) : ℝ) * ((len r : ℕ) : ℝ) / p - ((p : ℝ) / q) ^ 2 / p =
              (((len r : ℕ) : ℝ) - (p : ℝ) / q) * (((len r : ℕ) : ℝ) + (p : ℝ) / q) / p := by ring
          rw [hfac, abs_div, abs_mul, abs_of_pos hp_pos,
            abs_of_nonneg (by positivity : 0 ≤ ((len r : ℕ) : ℝ) + (p : ℝ) / q)]
          calc |((len r : ℕ) : ℝ) - (p : ℝ) / q| * (((len r : ℕ) : ℝ) + (p : ℝ) / q) / p
              ≤ 1 * (2 * ((p : ℝ) / q) + 1) / p := by gcongr
            _ = 2 / (q : ℝ) + 1 / (p : ℝ) := by field_simp [hp_pos.ne', hq_pos.ne']
      _ = 2 + (q : ℝ) / p := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hp_pos.ne', hq_pos.ne']
      _ ≤ 2 + q := by linarith [div_le_self hq_pos.le (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ p)]
  have hsum_ap :
      |∑ r ∈ Finset.range q,
          ((((arithProg (a0 r) q (len r) ×ˢ arithProg (a0 r) q (len r)).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
            ((len r : ℕ) : ℝ) * ((len r : ℕ) : ℝ) / p)| ≤
        (q : ℝ) * (C₀ * Real.sqrt p * (Real.log p) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r ∈ Finset.range q, |_|
        ≤ ∑ _r ∈ Finset.range q, (C₀ * Real.sqrt p * (Real.log p) ^ 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hsubr : ∀ k < len r, 1 ≤ a0 r + k * q ∧ a0 r + k * q ≤ p - 1 := fun k hk ↦ by
            have hmem : a0 r + k * q ∈ arithProg (a0 r) q (len r) := mem_arithProg.mpr ⟨k, hk, rfl⟩
            rw [← hcls r hr, Finset.mem_filter, Finset.mem_Icc] at hmem; exact hmem.1
          exact hAP hp hq hq hsubr hsubr
      _ = (q : ℝ) * (C₀ * Real.sqrt p * (Real.log p) ^ 2) := by simp
  rw [hcount_split, Nat.cast_sum]
  have hsplit_diff :
      (∑ r ∈ Finset.range q,
          (((arithProg (a0 r) q (len r) ×ˢ arithProg (a0 r) q (len r)).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ)) - (p : ℝ) / q =
      (∑ r ∈ Finset.range q,
          ((((arithProg (a0 r) q (len r) ×ˢ arithProg (a0 r) q (len r)).filter
            fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card : ℝ) -
            ((len r : ℕ) : ℝ) * ((len r : ℕ) : ℝ) / p)) +
      (∑ r ∈ Finset.range q, ((len r : ℕ) : ℝ) * ((len r : ℕ) : ℝ) / p - (p : ℝ) / q) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit_diff]
  have h2q : (2 : ℝ) + q ≤ 3 * q := by linarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (q : ℝ) * (C₀ * Real.sqrt p * (Real.log p) ^ 2) + (2 + q) :=
        add_le_add hsum_ap hmain_sum
    _ ≤ (C₀ + 12) * (q : ℝ) * Real.sqrt p * (Real.log p) ^ 2 := by nlinarith

/-! ### Part 2: Möbius reduction and `LemmaCor2003` (`eqCor2003`) -/

private theorem shifted_inv_expSum_eq_kloosterman {p : ℕ} [Fact p.Prime] {h : ZMod p}
    (hh : h ≠ 0) (a b : ZMod p) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ≠ 0 ∧ x ≠ -h),
        ZMod.stdExpChar p (a * (x + h)⁻¹ + b * x⁻¹) =
      ZMod.stdExpChar p ((a - b) * h⁻¹) *
        AddChar.kloostermanSum ZMod.stdAddChar (b * h⁻¹) (-a * h⁻¹) - 1 := by
  let S := (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ≠ 0 ∧ x ≠ -h)
  let T := (Finset.univ : Finset (ZMod p)).filter (fun t ↦ t ≠ 0 ∧ t ≠ 1)
  have hbij : ∑ x ∈ S, ZMod.stdExpChar p (a * (x + h)⁻¹ + b * x⁻¹) =
      ∑ t ∈ T, ZMod.stdExpChar p ((a - b) * h⁻¹) *
        ZMod.stdExpChar p ((b * h⁻¹) * t + (-a * h⁻¹) * t⁻¹) := by
    refine Finset.sum_nbij (fun x ↦ 1 + h * x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hxh : x + h ≠ 0 := fun heq ↦ hx.2.2 (eq_neg_of_add_eq_zero_left heq)
      refine ⟨Finset.mem_univ _, ?_, fun h1 ↦
        mul_ne_zero hh (inv_ne_zero hx.2.1) (by linear_combination h1)⟩
      rw [show 1 + h * x⁻¹ = (x + h) * x⁻¹ by field_simp [hx.2.1]]
      exact mul_ne_zero hxh (inv_ne_zero hx.2.1)
    · intro x₁ _ x₂ _ heq
      dsimp only at heq
      exact inv_injective (mul_left_cancel₀ hh (by linear_combination heq))
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.2
      refine ⟨h * (t - 1)⁻¹, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mul_ne_zero hh (inv_ne_zero ht1), ?_⟩), ?_⟩
      · intro heq
        have hsum : h * (t - 1)⁻¹ + h = 0 := by rw [heq, neg_add_cancel]
        rw [show h * (t - 1)⁻¹ + h = h * t * (t - 1)⁻¹ by field_simp [ht1]; ring] at hsum
        exact mul_ne_zero (mul_ne_zero hh ht.2.1) (inv_ne_zero ht1) hsum
      · dsimp only; rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]; ring
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hxh : x + h ≠ 0 := fun heq ↦ hx.2.2 (eq_neg_of_add_eq_zero_left heq)
      rw [← ZMod.stdExpChar_add]; congr 1
      rw [show (1 + h * x⁻¹)⁻¹ = x * (x + h)⁻¹ by
        rw [show 1 + h * x⁻¹ = (x + h) * x⁻¹ by field_simp [hx.2.1], mul_inv, inv_inv, mul_comm]]
      field_simp [hh, hx.2.1, hxh]; ring
  rw [hbij, ← Finset.mul_sum, ← sum_ne_zero_eq_kloostermanSum]
  have h1mem : (1 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero⟩
  rw [← Finset.add_sum_erase _ _ h1mem,
    show ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).erase 1 = T by ext t; simp [T, and_comm],
    mul_add, ← ZMod.stdExpChar_add]
  simp only [mul_one, inv_one]
  rw [show (a - b) * h⁻¹ + (b * h⁻¹ + -a * h⁻¹) = 0 by ring, ZMod.stdExpChar_zero]; ring

private theorem norm_shifted_inv_expSum_le {p : ℕ} [Fact p.Prime] {h : ZMod p} (hh : h ≠ 0)
    {a b : ZMod p} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ≠ 0 ∧ x ≠ -h),
        ZMod.stdExpChar p (a * (x + h)⁻¹ + b * x⁻¹)‖ ≤ 3 * Real.sqrt p := by
  have hp : p.Prime := Fact.out
  rw [shifted_inv_expSum_eq_kloosterman hh a b]
  have hab' : b * h⁻¹ ≠ 0 ∨ -a * h⁻¹ ≠ 0 := hab.elim
    (fun ha ↦ Or.inr (mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hh)))
    (fun hb ↦ Or.inl (mul_ne_zero hb (inv_ne_zero hh)))
  have hweil := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card
    (F := ZMod p) stdAddChar_ne_one_of_prime hab'
  rw [ZMod.card] at hweil
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le)
  calc ‖ZMod.stdExpChar p ((a - b) * h⁻¹) *
          AddChar.kloostermanSum ZMod.stdAddChar (b * h⁻¹) (-a * h⁻¹) - 1‖
      ≤ ‖ZMod.stdExpChar p ((a - b) * h⁻¹) *
          AddChar.kloostermanSum ZMod.stdAddChar (b * h⁻¹) (-a * h⁻¹)‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = ‖AddChar.kloostermanSum ZMod.stdAddChar (b * h⁻¹) (-a * h⁻¹)‖ + 1 := by
        rw [norm_mul, ZMod.norm_stdExpChar, one_mul, norm_one]
    _ ≤ 3 * Real.sqrt p := by linarith

private theorem sum_range_nat_mul_pow_succ (z : ℂ) (m : ℕ) :
    (z - 1) * ∑ u ∈ Finset.range (m + 1), (u : ℂ) * z ^ u =
      (m : ℂ) * z ^ (m + 1) + 1 - ∑ u ∈ Finset.range (m + 1), z ^ u := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [mul_add, ih]
    push_cast; ring

private theorem fourierCoeff_val_zero {p : ℕ} [Fact p.Prime] :
    zmodFourierCoeff (fun y : ZMod p ↦ (y.val : ℂ)) 0 = ((p - 1 : ℕ) : ℂ) / 2 := by
  have hp : p.Prime := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [zmodFourierCoeff, zero_mul, ZMod.stdExpChar_zero, star_one, mul_one]
  rw [sum_zmod_eq_sum_range (fun u : ℕ ↦ (u : ℂ))]
  have hsum_id : 2 * ∑ u ∈ Finset.range p, (u : ℂ) = (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    have hnat : 2 * ∑ u ∈ Finset.range p, u = p * (p - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two p
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℂ)) hnat
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h2; field_simp [hpC, h2]; linear_combination hsum_id

private theorem sum_norm_fourierCoeff_val_le {p : ℕ} [Fact p.Prime] :
    ∑ a : ZMod p, ‖zmodFourierCoeff (fun y : ZMod p ↦ (y.val : ℂ)) a‖ ≤
      3 * p * Real.log p := by
  have hp : p.Prime := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set g : ZMod p → ℂ := fun y ↦ (y.val : ℂ)
  have hg_ne : ∀ a : ZMod p, a ≠ 0 →
      zmodFourierCoeff g a = (ZMod.stdExpChar p (-a) - 1)⁻¹ := by
    intro a ha
    set ζ := ZMod.stdExpChar p (-a)
    have hζ_ne1 : ζ ≠ 1 := stdExpChar_ne_one_of_ne_zero (neg_ne_zero.mpr ha)
    have hpow : ∀ k : ℕ, ζ ^ k = ZMod.stdExpChar p ((k : ZMod p) * (-a)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← ZMod.stdExpChar_add]; congr 1; push_cast; ring
    have hζ_pow : ζ ^ p = 1 := by rw [hpow p, ZMod.natCast_self, zero_mul, ZMod.stdExpChar_zero]
    have hgeom0 : ∑ u ∈ Finset.range p, ζ ^ u = 0 := by
      rw [geom_sum_eq hζ_ne1, hζ_pow, sub_self, zero_div]
    have hident : (ζ - 1) * ∑ u ∈ Finset.range p, (u : ℂ) * ζ ^ u = (p : ℂ) := by
      have h1 := sum_range_nat_mul_pow_succ ζ (p - 1)
      rw [Nat.sub_add_cancel hp.one_le, hζ_pow, hgeom0, mul_one, sub_zero] at h1
      rw [h1]; exact_mod_cast Nat.sub_add_cancel hp.one_le
    have hbij : ∑ y : ZMod p, (y.val : ℂ) * star (ZMod.stdExpChar p (a * y)) =
        ∑ u ∈ Finset.range p, (u : ℂ) * ζ ^ u := by
      calc ∑ y : ZMod p, (y.val : ℂ) * star (ZMod.stdExpChar p (a * y))
          = ∑ y : ZMod p, (y.val : ℂ) * ζ ^ y.val := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [ZMod.star_stdExpChar, hpow y.val, ZMod.natCast_zmod_val]; congr 2; ring
        _ = ∑ u ∈ Finset.range p, (u : ℂ) * ζ ^ u :=
            sum_zmod_eq_sum_range (fun u : ℕ ↦ (u : ℂ) * ζ ^ u)
    simp only [zmodFourierCoeff, g]
    rw [hbij]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hζ_ne1)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hζ_ne1), mul_left_comm, hident, inv_mul_cancel₀ hpC]
  have hsplit : ∑ a : ZMod p, ‖zmodFourierCoeff g a‖ =
      ‖zmodFourierCoeff g 0‖ +
        ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff g a‖ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1; refine Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  rw [hsplit]
  have h0_le : ‖zmodFourierCoeff g 0‖ ≤ (p : ℝ) * Real.log p := by
    rw [fourierCoeff_val_zero, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    have hp1 : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    nlinarith [half_le_log_of_prime hp]
  have hrest : ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff g a‖ ≤
      (3 / 2 : ℝ) * p * Real.log p := by
    have hrew : ∑ a ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖zmodFourierCoeff g a‖ =
        ∑ r ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ‖ZMod.stdExpChar p r - 1‖⁻¹ := by
      refine Finset.sum_nbij (fun a ↦ -a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, neg_ne_zero.mpr ha.2⟩
      · intro a₁ _ a₂ _ h; exact neg_inj.mp h
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_filter] at hr
        exact ⟨-r, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, neg_ne_zero.mpr hr.2⟩), neg_neg r⟩
      · intro a ha; rw [hg_ne a (Finset.mem_filter.mp ha).2, norm_inv]
    rw [hrew]; exact sum_inv_norm_stdExpChar_sub_one_le
  have hlog_nn : 0 ≤ Real.log p := (half_le_log_of_prime hp).trans' (by norm_num)
  nlinarith

private theorem sum_range_sq_real (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Lemma `LemmaCor2003`** (`eqCor2003`, Section 2.2.2): for every prime $p$ and
$1 \le h \le p - 1$,
$\sum_{x \in \mathbb{F}_p \setminus \{0, -h\}} |(x + h)^{-1} - x^{-1}|^2 = p^3 / 6 +
O(p^{5/2} \log^2 p)$. -/
theorem lemmaCor2003 :
    ∃ C : ℝ, 0 < C ∧ ∀ {p : ℕ} [Fact p.Prime], ∀ {h : ℕ}, 1 ≤ h → h ≤ p - 1 →
      |∑ x ∈ (Finset.univ : Finset (ZMod p)).filter
          (fun x ↦ x ≠ 0 ∧ x ≠ -((h : ℕ) : ZMod p)),
          ((((x + ((h : ℕ) : ZMod p))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 -
        (p : ℝ) ^ 3 / 6| ≤ C * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
  refine ⟨86, by norm_num, ?_⟩
  intro p _ h hh1 hhp
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  set hZ : ZMod p := (h : ZMod p)
  have hhZ : hZ ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff h p).mp h0); omega
  set S := (Finset.univ : Finset (ZMod p)).filter (fun x ↦ x ≠ 0 ∧ x ≠ -hZ)
  have hScard : S.card = p - 2 := by
    have hdisj : (0 : ZMod p) ≠ -hZ := fun heq ↦ hhZ (neg_eq_zero.mp heq.symm)
    rw [show S = ((Finset.univ : Finset (ZMod p)).erase 0).erase (-hZ) by ext x; simp [S, and_comm],
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hdisj.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hsum_sq_miss : ∀ c : ZMod p, c ≠ 0 →
      |∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y ↦ y ≠ 0 ∧ y ≠ c),
          ((y.val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3| ≤ 2 * (p : ℝ) ^ 2 := by
    intro c hc
    have hsum_all : ∑ y : ZMod p, ((y.val : ℝ)) ^ 2 = (p : ℝ) * (p - 1) * (2 * p - 1) / 6 := by
      rw [sum_zmod_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2)]; linarith [sum_range_sq_real p]
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod p)).erase 0)
      (fun y : ZMod p ↦ ((y.val : ℝ)) ^ 2) (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun y : ZMod p ↦ ((y.val : ℝ)) ^ 2) (Finset.mem_univ (0 : ZMod p))
    rw [ZMod.val_zero, Nat.cast_zero, zero_pow two_ne_zero, zero_add] at h2
    rw [show (Finset.univ : Finset (ZMod p)).filter (fun y ↦ y ≠ 0 ∧ y ≠ c) =
        ((Finset.univ : Finset (ZMod p)).erase 0).erase c by ext y; simp [and_comm]]
    have hc_le : (c.val : ℝ) ≤ p := by exact_mod_cast (ZMod.val_lt c).le
    have hc_sq : ((c.val : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) c.val]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c.val : ℝ)]
  have hS1 : |∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3| ≤ 2 * (p : ℝ) ^ 2 := by
    have hbij : ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y ↦ y ≠ 0 ∧ y ≠ hZ⁻¹),
          ((y.val : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun x ↦ (x + hZ)⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        have hxh : x + hZ ≠ 0 := fun h0 ↦ hx.2.2 (eq_neg_of_add_eq_zero_left h0)
        refine ⟨Finset.mem_univ _, inv_ne_zero hxh, fun heq ↦
          hx.2.1 (by linear_combination inv_injective heq)⟩
      · intro x₁ _ x₂ _ heq; dsimp only at heq; linear_combination inv_injective heq
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        refine ⟨y⁻¹ - hZ, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h0 ↦ hy.2.2 (by rw [← sub_eq_zero.mp h0, inv_inv]),
            fun h0 ↦ inv_ne_zero hy.2.1 (by linear_combination h0)⟩),
          by dsimp only; rw [sub_add_cancel, inv_inv]⟩
      · intro _ _; rfl
    rw [hbij]; exact hsum_sq_miss hZ⁻¹ (inv_ne_zero hhZ)
  have hS2 : |∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3| ≤ 2 * (p : ℝ) ^ 2 := by
    have hbij : ∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).filter (fun y ↦ y ≠ 0 ∧ y ≠ (-hZ)⁻¹),
          ((y.val : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun x ↦ x⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, inv_ne_zero hx.2.1, fun heq ↦ hx.2.2 (inv_injective heq)⟩
      · intro x₁ _ x₂ _ heq; exact inv_injective heq
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy
        exact ⟨y⁻¹, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, inv_ne_zero hy.2.1,
            fun heq ↦ hy.2.2 (by rw [← heq, inv_inv])⟩), inv_inv y⟩
      · intro _ _; rfl
    rw [hbij]; exact hsum_sq_miss (-hZ)⁻¹ (inv_ne_zero (neg_ne_zero.mpr hhZ))
  set g : ZMod p → ℂ := fun y ↦ (y.val : ℂ)
  have hcross : |∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) * ((x⁻¹).val : ℝ)) - (p : ℝ) ^ 3 / 4| ≤
      2 * (p : ℝ) ^ 2 + 27 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
    set R : ℝ := ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) * ((x⁻¹).val : ℝ)) - (p : ℝ) ^ 3 / 4
    set M0 : ℝ := ((p - 1 : ℕ) : ℝ) / 2 * (((p - 1 : ℕ) : ℝ) / 2) * ((p - 2 : ℕ) : ℝ) -
        (p : ℝ) ^ 3 / 4
    have hR : (R : ℂ) = (M0 : ℂ) +
        ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          zmodFourierCoeff g ab.1 * zmodFourierCoeff g ab.2 *
            ∑ x ∈ S, ZMod.stdExpChar p (ab.1 * (x + hZ)⁻¹ + ab.2 * x⁻¹) := by
      have hcast : (R : ℂ) = (∑ x ∈ S, g ((x + hZ)⁻¹) * g (x⁻¹)) - (p : ℂ) ^ 3 / 4 := by
        simp only [R, g, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun ab : ZMod p × ZMod p ↦
          zmodFourierCoeff g ab.1 * zmodFourierCoeff g ab.2 *
            ∑ x ∈ S, ZMod.stdExpChar p (ab.1 * (x + hZ)⁻¹ + ab.2 * x⁻¹))
        (Finset.mem_univ ((0 : ZMod p), (0 : ZMod p)))
      have h00 : zmodFourierCoeff g 0 * zmodFourierCoeff g 0 *
          ∑ x ∈ S, ZMod.stdExpChar p ((0 : ZMod p) * (x + hZ)⁻¹ + 0 * x⁻¹) =
          (M0 : ℂ) + (p : ℂ) ^ 3 / 4 := by
        dsimp only [g]
        rw [fourierCoeff_val_zero]
        simp only [zero_mul, add_zero, ZMod.stdExpChar_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, hScard, M0]
        push_cast; ring
      rw [hcast, fourier_bilinear_sum, ← hsplit, h00]; ring
    have hM0 : ‖(M0 : ℂ)‖ ≤ 2 * (p : ℝ) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp only [M0]
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, Nat.cast_sub hp.two_le, Nat.cast_ofNat, abs_le]
      constructor <;> nlinarith
    have htail : ‖∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
        zmodFourierCoeff g ab.1 * zmodFourierCoeff g ab.2 *
          ∑ x ∈ S, ZMod.stdExpChar p (ab.1 * (x + hZ)⁻¹ + ab.2 * x⁻¹)‖ ≤
        27 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
      have hL1 := sum_norm_fourierCoeff_val_le (p := p)
      have hnn : 0 ≤ ∑ a : ZMod p, ‖zmodFourierCoeff g a‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hlog_nn : 0 ≤ Real.log p := (half_le_log_of_prime hp).trans' (by norm_num)
      calc ‖_‖ ≤ (3 * Real.sqrt p) *
            ((∑ a : ZMod p, ‖zmodFourierCoeff g a‖) * (∑ b : ZMod p, ‖zmodFourierCoeff g b‖)) :=
            norm_sum_erase_zero_prod_le _ _ _ (by positivity)
              (fun a b hab ↦ norm_shifted_inv_expSum_le hhZ hab)
        _ ≤ (3 * Real.sqrt p) * ((3 * p * Real.log p) * (3 * p * Real.log p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hL1 hL1 hnn (by positivity)) (by positivity)
        _ = 27 * ((p : ℝ) ^ 2 * Real.sqrt p) * (Real.log p) ^ 2 := by ring
        _ = 27 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by rw [rpow_five_halves_pos hp_pos]
    change |R| ≤ _
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hR]
    exact (norm_add_le _ _).trans (add_le_add hM0 htail)
  have hexpand :
      ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 6 =
      (∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3) +
      (∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3) -
      2 * (∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) * ((x⁻¹).val : ℝ)) - (p : ℝ) ^ 3 / 4) := by
    have hsq : ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 =
        ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 + ∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 -
        2 * ∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) * ((x⁻¹).val : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hp2_le : (p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
    rw [rpow_five_halves_pos hp_pos]
    nlinarith [one_le_four_sqrt_log_sq hp, sq_nonneg (p : ℝ)]
  rw [hexpand]
  have h1 := abs_sub
    ((∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3) +
      (∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3))
    (2 * (∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ) * ((x⁻¹).val : ℝ)) - (p : ℝ) ^ 3 / 4))
  have h2 := abs_add_le
    (∑ x ∈ S, ((((x + hZ)⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3)
    (∑ x ∈ S, (((x⁻¹).val : ℝ)) ^ 2 - (p : ℝ) ^ 3 / 3)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

end Papers.arxiv_2204_03147

end
