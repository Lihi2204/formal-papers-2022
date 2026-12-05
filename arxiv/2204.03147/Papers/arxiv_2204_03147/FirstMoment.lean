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
public import Papers.arxiv_2204_03147.OmegaCount
public import Mathlib.Data.Int.Interval

import Mathlib.Data.Fintype.Pi

/-!
# First Moment of Squared Distances Between Visible Lattice Points

This module formalizes Section 4 (`\label{SectionAv}`) of *Visibility phenomena in hypercubes*
(`arXiv:2204.03147`), establishing the asymptotic formulas for the average squared Euclidean
distance $A_{\mathrm{vis}}(d, N)$ (`LemmaAvisOmega` and `LemmaEstimateAvis`), together with
reusable Möbius-inversion and coordinate-factorization lemmas used in Section 5.

## Main declarations

- `congSqDiffSum`, `congSqDiffSum_def`, `congSqDiffSum_nonneg`, `congSqDiffSum_eq_sum_residue`,
  `congSqDiffSum_sub_bound`: 1D congruent squared-difference sum
  $\sum_{0 \le v, w \le N,\, b \mid v - w} (w - v)^2$, its exact residue-class evaluation
  (`eqAv14`–`eqAv15`), and the asymptotic estimate $N^4 / (6 b) + O(N^3)$ (`eqAv155`).
- `sum_visiblePairs_eq_sum_moebius`, `sum_filter_dvd_prod`: reusable Möbius inversion for
  diagonal-vanishing functions on $\mathcal{W} \times \mathcal{W}$ and coordinate product
  factorization.
- `sum_visiblePairs_eucDist_sq`, `avgSqDist_eq_sum_moebius`, `avgSqDist_nonneg`, `avgSqDist_le`:
  exact Möbius factorization (`eqAv33`–`eqAv13`) and elementary bounds for $A_{\mathrm{vis}}(d, N)$.
- `lemmaAvisOmega`: asymptotic relation between $A_{\mathrm{vis}}(d, N)$ and $\#\Omega$
  (`LemmaAvisOmega`, `eqAisEnd1`).
- `lemmaEstimateAvis`: effective estimate for $A_{\mathrm{vis}}(d, N) - d N^2 / 6$
  (`LemmaEstimateAvis`, `eqAvis`).

## Source correspondence

- `main.tex` (`arXiv:2204.03147`), Section 4 (`SectionAv`,
  lines 1372–1525).
-/

public section

namespace Papers.arxiv_2204_03147

/-! ### 1D congruent squared-difference sum (`eqAv14`–`eqAv155`) -/

/-- The 1D congruent squared-difference sum
$\sum_{0 \le v, w \le N,\, b \mid v - w} (w - v)^2$. -/
def congSqDiffSum (N b : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter (fun p ↦ (b : ℤ) ∣ p.1 - p.2),
    ((p.2 - p.1 : ℤ) : ℝ) ^ 2

theorem congSqDiffSum_def (N b : ℕ) :
    congSqDiffSum N b =
      ∑ p ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter (fun p ↦ (b : ℤ) ∣ p.1 - p.2),
        ((p.2 - p.1 : ℤ) : ℝ) ^ 2 := by
  rfl

theorem congSqDiffSum_nonneg (N b : ℕ) : 0 ≤ congSqDiffSum N b := by
  rw [congSqDiffSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem sum_range_cast (x : ℕ) :
    ∑ k ∈ Finset.range x, (k : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  induction x with
  | zero => simp
  | succ x ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_sq_cast (x : ℕ) :
    ∑ k ∈ Finset.range x, (k : ℝ) ^ 2 =
      (x : ℝ) * ((x : ℝ) - 1) * (2 * (x : ℝ) - 1) / 6 := by
  induction x with
  | zero => simp
  | succ x ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_sq_sub (x : ℕ) :
    ∑ m ∈ Finset.range x, ∑ n ∈ Finset.range x, ((n : ℝ) - (m : ℝ)) ^ 2 =
      ((x : ℝ) ^ 4 - (x : ℝ) ^ 2) / 6 := by
  have hinner (m : ℕ) :
      ∑ n ∈ Finset.range x, ((n : ℝ) - (m : ℝ)) ^ 2 =
        (∑ n ∈ Finset.range x, (n : ℝ) ^ 2) -
          2 * (m : ℝ) * (∑ n ∈ Finset.range x, (n : ℝ)) + (x : ℝ) * (m : ℝ) ^ 2 := by
    have hterm :
        ∑ n ∈ Finset.range x, ((n : ℝ) - (m : ℝ)) ^ 2 =
          ∑ n ∈ Finset.range x, ((n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) + (m : ℝ) ^ 2) :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hmid :
      ∑ m ∈ Finset.range x, 2 * (m : ℝ) * (∑ n ∈ Finset.range x, (n : ℝ)) =
        2 * (∑ k ∈ Finset.range x, (k : ℝ)) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
  rw [hmid, sum_range_sq_cast, sum_range_cast]
  ring

private theorem nat_dvd_sub_iff_mod_eq {b v w : ℕ} :
    (b : ℤ) ∣ (v : ℤ) - (w : ℤ) ↔ v % b = w % b := by
  rw [dvd_sub_comm, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  rfl

private theorem filter_mod_eq_range_eq_image (N b r : ℕ) (hb : 1 ≤ b) (hr : r < b) :
    (Finset.range (N + 1)).filter (fun a ↦ a % b = r) =
      (Finset.range (if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b)).image
        (fun k ↦ k * b + r) := by
  let q : ℕ := (N + 1) / b
  let rem : ℕ := (N + 1) % b
  let m : ℕ := if r < rem then q + 1 else q
  have hdiv : N + 1 = q * b + rem := (Nat.div_add_mod' (N + 1) b).symm
  have hlt : ∀ k : ℕ, k * b + r < N + 1 ↔ k < m := by
    intro k
    rw [hdiv]
    dsimp only [m]
    split_ifs with htr
    · refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · by_contra! hge
        have : (q + 1) * b ≤ k * b := Nat.mul_le_mul_right b hge
        have : q * b + b ≤ k * b := by linarith
        have hrb : rem < b := Nat.mod_lt (N + 1) hb
        omega
      · have : k * b ≤ q * b := Nat.mul_le_mul_right b (by omega)
        omega
    · refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · by_contra! hge
        have : q * b ≤ k * b := Nat.mul_le_mul_right b hge
        omega
      · have : (k + 1) * b ≤ q * b := Nat.mul_le_mul_right b hk
        have : k * b + b ≤ q * b := by linarith
        omega
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨ha, har⟩
    have hmod : a / b * b + a % b = a := Nat.div_add_mod' a b
    refine ⟨a / b, ?_, by omega⟩
    rw [← hlt (a / b)]; omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(hlt k).mpr hk, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩

/-- Exact residue-class evaluation of `congSqDiffSum N b` (`eqAv14`–`eqAv15`): for $b \ge 1$,
grouping pairs $(v, w) \in [0, N]^2$ with $b \mid v - w$ by residue class $r \bmod b$ yields
$\sum_{r=0}^{b-1} b^2 \frac{x_r^4 - x_r^2}{6}$ where $x_r$ is the count of elements in
$\{0, \dots, N\}$ congruent to $r \bmod b$. -/
theorem congSqDiffSum_eq_sum_residue (N : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    congSqDiffSum N b =
      ∑ r ∈ Finset.range b,
        (b : ℝ) ^ 2 *
          ((((if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b : ℕ) : ℝ) ^ 4 -
            ((if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b : ℕ) : ℝ) ^ 2) / 6) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 % b = p.2 % b
  have hS : congSqDiffSum N b = ∑ p ∈ S, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by
    rw [congSqDiffSum_def]
    refine Finset.sum_bij (fun p _ ↦ (p.1.toNat, p.2.toNat)) ?_ ?_ ?_ ?_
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
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have h1 : ((p.1.toNat : ℕ) : ℝ) = (p.1 : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hp.1.1.1
      have h2 : ((p.2.toNat : ℕ) : ℝ) = (p.2 : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hp.1.2.1
      rw [Int.cast_sub, h1, h2]
  rw [hS, ← Finset.sum_fiberwise_of_maps_to
    (fun p _ ↦ Finset.mem_range.mpr (Nat.mod_lt p.1 hb))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  let A := (Finset.range (N + 1)).filter fun a ↦ a % b = r
  have hprod : S.filter (fun p ↦ p.1 % b = r) = A ×ˢ A := by
    ext ⟨v, w⟩
    simp only [S, A, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    aesop
  rw [hprod, Finset.sum_product]
  let x : ℕ := if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b
  have hA : A = (Finset.range x).image (fun k ↦ k * b + r) :=
    filter_mod_eq_range_eq_image N b r hb (Finset.mem_range.mp hr)
  have hinj : Function.Injective (fun k : ℕ ↦ k * b + r) := fun _ _ h ↦
    Nat.mul_right_cancel hb (Nat.add_right_cancel h)
  rw [hA, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hinner (m : ℕ) :
      ∑ w ∈ (Finset.range x).image (fun k ↦ k * b + r),
          ((w : ℝ) - ((m * b + r : ℕ) : ℝ)) ^ 2 =
        (b : ℝ) ^ 2 * ∑ n ∈ Finset.range x, ((n : ℝ) - (m : ℝ)) ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  rw [Finset.sum_congr rfl fun m _ ↦ hinner m, ← Finset.mul_sum, sum_range_sq_sub]

/-- Asymptotic estimate for the 1D congruent squared-difference sum (`eqAv155`): for
$1 \le b \le N$, $\left|\sum_{0 \le v, w \le N,\, b \mid v - w} (w - v)^2 - \frac{N^4}{6 b}\right|
\le 4 N^3$. -/
theorem congSqDiffSum_sub_bound {N b : ℕ} (hb : 1 ≤ b) (hbN : b ≤ N) :
    |congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))| ≤ 4 * (N : ℝ) ^ 3 := by
  rw [congSqDiffSum_eq_sum_residue N hb]
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbNR : (b : ℝ) ≤ N := by exact_mod_cast hbN
  let term : ℕ → ℝ := fun r ↦
    let x : ℕ := if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b
    (b : ℝ) ^ 2 * (((x : ℝ) ^ 4 - (x : ℝ) ^ 2) / 6)
  have hmain : (N : ℝ) ^ 4 / (6 * (b : ℝ)) =
      ∑ _r ∈ Finset.range b, (N : ℝ) ^ 4 / (6 * (b : ℝ) ^ 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hb_pos.ne']
  change |∑ r ∈ Finset.range b, term r - (N : ℝ) ^ 4 / (6 * (b : ℝ))| ≤ 4 * (N : ℝ) ^ 3
  rw [hmain, ← Finset.sum_sub_distrib]
  have hq_div : N + 1 = (N + 1) / b * b + (N + 1) % b := (Nat.div_add_mod' (N + 1) b).symm
  have hrem_lt : (N + 1) % b < b := Nat.mod_lt (N + 1) hb
  have hterm (r : ℕ) (_hr : r ∈ Finset.range b) :
      |term r - (N : ℝ) ^ 4 / (6 * (b : ℝ) ^ 2)| ≤ 19 * (N : ℝ) ^ 3 / (6 * (b : ℝ)) := by
    set x : ℕ := if r < (N + 1) % b then (N + 1) / b + 1 else (N + 1) / b
    set y : ℝ := (b : ℝ) * (x : ℝ)
    have hrewrite :
        term r - (N : ℝ) ^ 4 / (6 * (b : ℝ) ^ 2) =
          ((y ^ 4 - (N : ℝ) ^ 4) - (b : ℝ) ^ 2 * y ^ 2) / (6 * (b : ℝ) ^ 2) := by
      dsimp only [term, y, x]; field_simp [hb_pos.ne']; ring
    rw [hrewrite, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 6 * (b : ℝ) ^ 2)]
    have hy_nonneg : 0 ≤ y := by positivity
    have hy_diff : |y - (N : ℝ)| ≤ (b : ℝ) := by
      have hdivR : (N : ℝ) + 1 = ((N + 1) / b : ℕ) * (b : ℝ) + ((N + 1) % b : ℕ) := by
        exact_mod_cast hq_div
      have hrem_nn : (0 : ℝ) ≤ ((N + 1) % b : ℕ) := Nat.cast_nonneg _
      have hrem_le : (((N + 1) % b : ℕ) : ℝ) ≤ (b : ℝ) - 1 := by
        have : (((N + 1) % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hrem_lt
        linarith
      rw [abs_le]
      dsimp only [y, x]
      split_ifs with hlt
      · have hrem1 : (1 : ℝ) ≤ ((N + 1) % b : ℕ) := by
          exact_mod_cast (by omega : 1 ≤ (N + 1) % b)
        push_cast; constructor <;> linarith
      · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
        constructor <;> linarith
    have hy_le : y ≤ 2 * (N : ℝ) := by linarith [(abs_le.mp hy_diff).2]
    have hpoly_nn : 0 ≤ y ^ 3 + y ^ 2 * (N : ℝ) + y * (N : ℝ) ^ 2 + (N : ℝ) ^ 3 := by positivity
    have hpoly : y ^ 3 + y ^ 2 * (N : ℝ) + y * (N : ℝ) ^ 2 + (N : ℝ) ^ 3 ≤ 15 * (N : ℝ) ^ 3 := by
      have h2 : y ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
      have h3 : y ^ 3 ≤ 8 * (N : ℝ) ^ 3 := by nlinarith
      nlinarith
    have h4 : |y ^ 4 - (N : ℝ) ^ 4| ≤ 15 * (b : ℝ) * (N : ℝ) ^ 3 := by
      have hfac : y ^ 4 - (N : ℝ) ^ 4 =
          (y - (N : ℝ)) * (y ^ 3 + y ^ 2 * (N : ℝ) + y * (N : ℝ) ^ 2 + (N : ℝ) ^ 3) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hpoly_nn]
      calc
        |y - (N : ℝ)| * (y ^ 3 + y ^ 2 * (N : ℝ) + y * (N : ℝ) ^ 2 + (N : ℝ) ^ 3)
          ≤ (b : ℝ) * (15 * (N : ℝ) ^ 3) := by gcongr
        _ = 15 * (b : ℝ) * (N : ℝ) ^ 3 := by ring
    have h2 : (b : ℝ) ^ 2 * y ^ 2 ≤ 4 * (b : ℝ) * (N : ℝ) ^ 3 := by
      have hy2 : y ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
      have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) * (N : ℝ) := by nlinarith
      nlinarith
    have hb2y2_nn : 0 ≤ (b : ℝ) ^ 2 * y ^ 2 := by positivity
    have hnum : |(y ^ 4 - (N : ℝ) ^ 4) - (b : ℝ) ^ 2 * y ^ 2| ≤ 19 * (b : ℝ) * (N : ℝ) ^ 3 := by
      calc
        |(y ^ 4 - (N : ℝ) ^ 4) - (b : ℝ) ^ 2 * y ^ 2|
          ≤ |y ^ 4 - (N : ℝ) ^ 4| + |(b : ℝ) ^ 2 * y ^ 2| := abs_sub _ _
        _ = |y ^ 4 - (N : ℝ) ^ 4| + (b : ℝ) ^ 2 * y ^ 2 := by rw [abs_of_nonneg hb2y2_nn]
        _ ≤ 15 * (b : ℝ) * (N : ℝ) ^ 3 + 4 * (b : ℝ) * (N : ℝ) ^ 3 := by linarith
        _ = 19 * (b : ℝ) * (N : ℝ) ^ 3 := by ring
    calc
      |(y ^ 4 - (N : ℝ) ^ 4) - (b : ℝ) ^ 2 * y ^ 2| / (6 * (b : ℝ) ^ 2)
        ≤ (19 * (b : ℝ) * (N : ℝ) ^ 3) / (6 * (b : ℝ) ^ 2) := by gcongr
      _ = 19 * (N : ℝ) ^ 3 / (6 * (b : ℝ)) := by field_simp [hb_pos.ne']
  calc
    |∑ r ∈ Finset.range b, (term r - (N : ℝ) ^ 4 / (6 * (b : ℝ) ^ 2))|
      ≤ ∑ r ∈ Finset.range b, |term r - (N : ℝ) ^ 4 / (6 * (b : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range b, 19 * (N : ℝ) ^ 3 / (6 * (b : ℝ)) := Finset.sum_le_sum hterm
    _ = (b : ℝ) * (19 * (N : ℝ) ^ 3 / (6 * (b : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 19 / 6 * (N : ℝ) ^ 3 := by field_simp [hb_pos.ne']
    _ ≤ 4 * (N : ℝ) ^ 3 := by nlinarith [pow_nonneg hN_nonneg 3]

/-! ### Reusable Möbius inversion and coordinate-product factorization -/

/-- Reusable Möbius inversion for any function $g : \mathbb{Z}^d \times \mathbb{Z}^d \to
\mathbb{R}$ vanishing on the diagonal $\mathbf{v} = \mathbf{w}$: summing $g$ over $\Omega$
equals $\sum_{b=1}^N \mu(b) \sum_{\mathbf{v}, \mathbf{w} \in \mathcal{W},\, b \mid \mathbf{v} -
\mathbf{w}} g(\mathbf{v}, \mathbf{w})$. -/
theorem sum_visiblePairs_eq_sum_moebius {d N : ℕ}
    (g : (Fin d → ℤ) × (Fin d → ℤ) → ℝ) (hdiag : ∀ v, g (v, v) = 0) :
    ∑ p ∈ visiblePairs d N, g p =
      ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
        ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
          (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i), g p := by
  let W2 := hypercubeLattice d N ×ˢ hypercubeLattice d N
  let offDiag := W2.filter fun p ↦ p.1 ≠ p.2
  have hoff_eq (b : ℕ) :
      ∑ p ∈ W2.filter (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i), g p =
        ∑ p ∈ offDiag, if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i then g p else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      simp only [offDiag, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
    · intro p hp hnot
      simp only [offDiag, Finset.mem_filter] at hp hnot
      have hpeq : p.1 = p.2 := by
        by_contra hne
        exact hnot ⟨⟨hp.1, hne⟩, hp.2⟩
      cases p with
      | mk v w => dsimp only at hpeq; subst hpeq; exact hdiag v
  rw [eq_comm]
  calc
    ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
        ∑ p ∈ W2.filter (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i), g p
      = ∑ b ∈ Finset.Icc 1 N, ∑ p ∈ offDiag,
          if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i then
            (ArithmeticFunction.moebius b : ℝ) * g p
          else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hoff_eq b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
    _ = ∑ p ∈ offDiag, ∑ b ∈ Finset.Icc 1 N,
          if ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i then
            (ArithmeticFunction.moebius b : ℝ) * g p
          else 0 := Finset.sum_comm
    _ = ∑ p ∈ offDiag,
          (∑ b ∈ (Finset.Icc 1 N).filter (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
            (ArithmeticFunction.moebius b : ℝ)) * g p := by
          refine Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_filter, ← Finset.sum_mul]
    _ = ∑ p ∈ offDiag, (if IsVisible p.1 p.2 then g p else 0) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          simp only [offDiag, W2, Finset.mem_filter, Finset.mem_product] at hp
          have hmuZ := sum_moebius_dvd_eq_ite_isVisible hp.1.1 hp.1.2 hp.2
          have hmuR :
              (∑ b ∈ (Finset.Icc 1 N).filter
                  (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
                  (ArithmeticFunction.moebius b : ℝ)) =
                if IsVisible p.1 p.2 then (1 : ℝ) else 0 := by
            have hcast :
                (((∑ b ∈ (Finset.Icc 1 N).filter
                    (fun b : ℕ ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
                    ArithmeticFunction.moebius b : ℤ) : ℝ)) =
                  ((if IsVisible p.1 p.2 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
              exact_mod_cast hmuZ
            push_cast at hcast
            simpa [apply_ite] using hcast
          rw [hmuR]; split_ifs <;> ring
    _ = ∑ p ∈ offDiag.filter (fun p ↦ IsVisible p.1 p.2), g p := by rw [← Finset.sum_filter]
    _ = ∑ p ∈ visiblePairs d N, g p := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p
          simp only [offDiag, W2, Finset.mem_filter, Finset.mem_product, mem_visiblePairs]
          exact ⟨fun ⟨⟨⟨hv, hw⟩, _⟩, hvis⟩ ↦ ⟨hv, hw, hvis⟩,
            fun ⟨hv, hw, hvis⟩ ↦ ⟨⟨⟨hv, hw⟩, ne_of_isVisible hvis⟩, hvis⟩⟩

/-- Coordinate product factorization over pairs in $\mathcal{W} \times \mathcal{W}$ congruent
modulo $b$ in every coordinate. -/
theorem sum_filter_dvd_prod {d N b : ℕ} (f : Fin d → ℤ × ℤ → ℝ) :
    ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
        (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
      ∏ i : Fin d, f i (p.1 i, p.2 i) =
    ∏ i : Fin d,
      ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
        (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2),
        f i q := by
  let P₁ := (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
    fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2
  let S := (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
    fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i
  have hbij :
      ∑ p ∈ S, ∏ i : Fin d, f i (p.1 i, p.2 i) =
        ∑ u ∈ Fintype.piFinset (fun _ : Fin d ↦ P₁), ∏ i : Fin d, f i (u i) := by
    refine Finset.sum_bij (fun p _ i ↦ (p.1 i, p.2 i)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice] at hp
      rw [Fintype.mem_piFinset]
      intro i
      simp only [P₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp.1.1 i, hp.1.2 i⟩, hp.2 i⟩
    · intro p₁ _ p₂ _ heq
      ext i
      · exact congrArg (fun u : Fin d → ℤ × ℤ ↦ (u i).1) heq
      · exact congrArg (fun u : Fin d → ℤ × ℤ ↦ (u i).2) heq
    · intro u hu
      rw [Fintype.mem_piFinset] at hu
      refine ⟨(fun i ↦ (u i).1, fun i ↦ (u i).2), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_hypercubeLattice]
      refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
      · exact Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hu i)).1).1
      · exact Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hu i)).1).2
      · exact (Finset.mem_filter.mp (hu i)).2
  rw [hbij, ← Finset.prod_univ_sum]

private theorem sum_filter_dvd_coord_sq {d N b : ℕ} (j : Fin d) :
    ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
        (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
      ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 =
    congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) := by
  let f : Fin d → ℤ × ℤ → ℝ := fun i q ↦ if i = j then ((q.2 - q.1 : ℤ) : ℝ) ^ 2 else 1
  have hlhs :
      ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
          (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
        ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 =
      ∑ p ∈ (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter
          (fun p ↦ ∀ i : Fin d, (b : ℤ) ∣ p.1 i - p.2 i),
        ∏ i : Fin d, f i (p.1 i, p.2 i) :=
    Finset.sum_congr rfl fun p _ ↦ by simp [f]
  rw [hlhs, sum_filter_dvd_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj :
      ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
          (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f j q =
        congSqDiffSum N b := by
    simp [f, congSqDiffSum_def]
  have hrest :
      ∏ i ∈ Finset.univ.erase j,
          ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
            (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f i q =
        (congPairCount N b : ℝ) ^ (d - 1) := by
    have hcongr :
        ∏ i ∈ Finset.univ.erase j,
            ∑ q ∈ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N).filter
              (fun q : ℤ × ℤ ↦ (b : ℤ) ∣ q.1 - q.2), f i q =
          ∏ _i ∈ Finset.univ.erase j, (congPairCount N b : ℝ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [f, hij, congPairCount_def]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hj, hrest]

/-! ### Exact Möbius factorization and elementary bounds for $A_{\mathrm{vis}}(d, N)$ -/

/-- Exact Möbius factorization of the sum of squared Euclidean distances over $\Omega$
(`eqAv33`–`eqAv13`). -/
theorem sum_visiblePairs_eucDist_sq (d N : ℕ) :
    ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 =
      (d : ℝ) * ∑ b ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b *
          (congPairCount N b : ℝ) ^ (d - 1) := by
  have hsq :
      ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 =
        ∑ j : Fin d, ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [eucDist_sq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_sub]
  rw [hsq]
  have hj (j : Fin d) :
      ∑ p ∈ visiblePairs d N, ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2 =
        ∑ b ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b *
            (congPairCount N b : ℝ) ^ (d - 1) := by
    rw [sum_visiblePairs_eq_sum_moebius (fun p ↦ ((p.2 j - p.1 j : ℤ) : ℝ) ^ 2)
      (fun v ↦ by simp)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [sum_filter_dvd_coord_sq j, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Exact Möbius factorization of $A_{\mathrm{vis}}(d, N)$ (`eqAv33`–`eqAv13`). -/
theorem avgSqDist_eq_sum_moebius (d N : ℕ) :
    avgSqDist d N =
      ((visiblePairs d N).card : ℝ)⁻¹ * (d : ℝ) *
        ∑ b ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b *
            (congPairCount N b : ℝ) ^ (d - 1) := by
  rw [avgSqDist_def, sum_visiblePairs_eucDist_sq, mul_assoc]

theorem avgSqDist_nonneg (d N : ℕ) : 0 ≤ avgSqDist d N := by
  rw [avgSqDist_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem avgSqDist_le (d N : ℕ) : avgSqDist d N ≤ (d : ℝ) * (N : ℝ) ^ 2 := by
  rw [avgSqDist_def]
  by_cases hcard : (visiblePairs d N).card = 0
  · rw [hcard]; simp only [Nat.cast_zero, inv_zero, zero_mul]; positivity
  · have hpos : (0 : ℝ) < (visiblePairs d N).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hsum :
        ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 ≤
          ((visiblePairs d N).card : ℝ) * ((d : ℝ) * (N : ℝ) ^ 2) := by
      calc
        ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2
          ≤ ∑ _p ∈ visiblePairs d N, (d : ℝ) * (N : ℝ) ^ 2 :=
              Finset.sum_le_sum fun p hp ↦
                eucDist_sq_le_of_mem_hypercubeLattice (mem_visiblePairs.mp hp).1
                  (mem_visiblePairs.mp hp).2.1
        _ = ((visiblePairs d N).card : ℝ) * ((d : ℝ) * (N : ℝ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ((visiblePairs d N).card : ℝ)⁻¹ * ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2
        ≤ ((visiblePairs d N).card : ℝ)⁻¹ *
            (((visiblePairs d N).card : ℝ) * ((d : ℝ) * (N : ℝ) ^ 2)) := by gcongr
      _ = (d : ℝ) * (N : ℝ) ^ 2 := by field_simp [hpos.ne']

/-! ### Reusable analytic error helpers -/

/-- Elementary binomial inequality: $u (1 + u)^{d - 1} \le (1 + u)^d - 1$ for $u \ge 0$ and
$d \ge 1$. -/
theorem mul_one_add_pow_pred_le {u : ℝ} (hu : 0 ≤ u) {d : ℕ} (hd : 1 ≤ d) :
    u * (1 + u) ^ (d - 1) ≤ (1 + u) ^ d - 1 := by
  have hd_eq : d = (d - 1) + 1 := by omega
  have hge1 : 1 ≤ (1 + u) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hexp : (1 + u) ^ d = (1 + u) ^ (d - 1) + u * (1 + u) ^ (d - 1) := by
    conv_lhs => rw [hd_eq, pow_succ]
    ring
  linarith

private theorem one_le_log_of_six_le {N : ℕ} (hN : 6 ≤ N) : 1 ≤ Real.log N := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at hexp
    linarith
  have hexp1 : Real.exp 1 ≤ 6 := by
    have h1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [h1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog6 : 1 ≤ Real.log 6 := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  exact hlog6.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))

/-- Comparison of the Möbius Dirichlet-series tail bound with $\frac{\log N}{N}$ ($d = 2$) and
$\frac{d}{N}$ ($d \ge 3$) for $N \ge 3 d$. -/
theorem inv_sub_one_mul_pow_le {d N : ℕ} (hd : 2 ≤ d) (hN : 3 * d ≤ N) :
    1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1)) ≤
      if d = 2 then Real.log N / N else (d : ℝ) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_six_le (by omega)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [show (((2 : ℕ) : ℝ) - 1) * (N : ℝ) ^ (2 - 1) = (N : ℝ) by norm_num]
    exact div_le_div_of_nonneg_right hlog1 hN_pos.le
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hNpow : (N : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ hN1 (by omega : 1 ≤ d - 1)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hden : (N : ℝ) ≤ ((d : ℝ) - 1) * (N : ℝ) ^ (d - 1) := by nlinarith
    calc
      1 / (((d : ℝ) - 1) * (N : ℝ) ^ (d - 1))
        ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN_pos hden
      _ ≤ (d : ℝ) / N := div_le_div_of_nonneg_right hd_ge1 hN_pos.le

private theorem congSqDiffSum_mul_pow_sub_bound {d N b : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hbN : b ≤ N) :
    |congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
        (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d)| ≤
      9 * ((N : ℝ) ^ (2 * d + 2) / 6) *
        ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by
  have hN1 : 1 ≤ N := hb.trans hbN
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  set u : ℝ := 3 * (b : ℝ) / N
  have hu_nn : 0 ≤ u := by positivity
  have hpow_b : (b : ℝ) ^ d = (b : ℝ) * (b : ℝ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ]
    ring
  have hpow_N : (N : ℝ) ^ (2 * d + 2) = (N : ℝ) ^ 4 * (N : ℝ) ^ (2 * (d - 1)) := by
    rw [← pow_add]; congr 1; omega
  have htarget :
      (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d) =
        ((N : ℝ) ^ 4 / (6 * (b : ℝ))) * ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 1) := by
    rw [div_pow, ← pow_mul, hpow_N, hpow_b]; ring
  have hsplit :
      congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
          (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d) =
        (congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))) * (congPairCount N b : ℝ) ^ (d - 1) +
          ((N : ℝ) ^ 4 / (6 * (b : ℝ))) *
            ((congPairCount N b : ℝ) ^ (d - 1) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 1)) := by
    rw [htarget]; ring
  have hH_le :
      (congPairCount N b : ℝ) ^ (d - 1) ≤
        ((N : ℝ) ^ (2 * (d - 1)) / (b : ℝ) ^ (d - 1)) * (1 + u) ^ (d - 1) := by
    have h1 := congPairCount_le hb hbN
    have hfac : (N : ℝ) ^ 2 / (b : ℝ) + 3 * (N : ℝ) = ((N : ℝ) ^ 2 / (b : ℝ)) * (1 + u) := by
      dsimp only [u]; field_simp [hb_pos.ne', hN_pos.ne']
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (d - 1)
    rw [hfac, mul_pow, div_pow, ← pow_mul] at hpow
    exact hpow
  have hH_nn : 0 ≤ (congPairCount N b : ℝ) ^ (d - 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hterm1 :
      |(congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))) * (congPairCount N b : ℝ) ^ (d - 1)| ≤
        8 * ((N : ℝ) ^ (2 * d + 2) / 6) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
    rw [abs_mul, abs_of_nonneg hH_nn]
    have hA := congSqDiffSum_sub_bound hb hbN
    have hu_le : u * (1 + u) ^ (d - 1) ≤ (1 + u) ^ d - 1 :=
      mul_one_add_pow_pred_le hu_nn (by omega)
    calc
      |congSqDiffSum N b - (N : ℝ) ^ 4 / (6 * (b : ℝ))| * (congPairCount N b : ℝ) ^ (d - 1)
        ≤ (4 * (N : ℝ) ^ 3) *
            (((N : ℝ) ^ (2 * (d - 1)) / (b : ℝ) ^ (d - 1)) * (1 + u) ^ (d - 1)) := by gcongr
      _ = 8 * ((N : ℝ) ^ (2 * d + 2) / 6) *
            ((1 : ℝ) / (b : ℝ) ^ d * (u * (1 + u) ^ (d - 1))) := by
              dsimp only [u]; rw [hpow_N, hpow_b]; field_simp [hb_pos.ne', hN_pos.ne']; ring
      _ ≤ 8 * ((N : ℝ) ^ (2 * d + 2) / 6) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
              gcongr
  have hterm2 :
      |((N : ℝ) ^ 4 / (6 * (b : ℝ))) *
          ((congPairCount N b : ℝ) ^ (d - 1) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 1))| ≤
        ((N : ℝ) ^ (2 * d + 2) / 6) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by
    have hpow := congPairCount_pow_sub_bound (d := d - 1) hN1 hb hbN
    have hA_nn : 0 ≤ (N : ℝ) ^ 4 / (6 * (b : ℝ)) := by positivity
    rw [abs_mul, abs_of_nonneg hA_nn, abs_of_nonneg hpow.1]
    have hpow_le : (1 + u) ^ (d - 1) - 1 ≤ (1 + u) ^ d - 1 := by
      linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + u) (by omega : d - 1 ≤ d)]
    calc
      ((N : ℝ) ^ 4 / (6 * (b : ℝ))) *
          ((congPairCount N b : ℝ) ^ (d - 1) - ((N : ℝ) ^ 2 / (b : ℝ)) ^ (d - 1))
        ≤ ((N : ℝ) ^ 4 / (6 * (b : ℝ))) *
            ((N : ℝ) ^ (2 * (d - 1)) / (b : ℝ) ^ (d - 1) * ((1 + u) ^ (d - 1) - 1)) := by
              gcongr; exact hpow.2
      _ = ((N : ℝ) ^ (2 * d + 2) / 6) * ((1 : ℝ) / (b : ℝ) ^ d * ((1 + u) ^ (d - 1) - 1)) := by
              rw [hpow_N, hpow_b]; field_simp [hb_pos.ne']
      _ ≤ ((N : ℝ) ^ (2 * d + 2) / 6) * ((1 : ℝ) / (b : ℝ) ^ d * (((1 + u) ^ d) - 1)) := by gcongr
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### `LemmaAvisOmega` and `LemmaEstimateAvis` (`eqAisEnd1`, `eqAvis`) -/

/-- Asymptotic formula for $A_{\mathrm{vis}}(d, N)$ in terms of $\#\Omega$ (`LemmaAvisOmega`,
`eqAisEnd1`, `main.tex` lines 1495–1506). -/
theorem lemmaAvisOmega :
    ∃ C : ℝ, 0 < C ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N →
      |avgSqDist d N -
          (d : ℝ) * (N : ℝ) ^ (2 * d + 2) / (6 * ((visiblePairs d N).card : ℝ) * realZeta d)| ≤
        ((d : ℝ) * (N : ℝ) ^ (2 * d + 2) / (6 * ((visiblePairs d N).card : ℝ) * realZeta d)) *
          (if d = 2 then C * Real.log N / N else C * (d : ℝ) / N) := by
  refine ⟨1802, by norm_num, fun {d N} hd hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hz_pos : 0 < realZeta d := lt_trans zero_lt_one (one_lt_realZeta hd)
  have hz_le : realZeta d ≤ 2 := realZeta_le_two hd
  have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
    Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) hN1)
  let S : ℝ := ∑ b ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b *
      (congPairCount N b : ℝ) ^ (d - 1)
  have hdiff_factor :
      avgSqDist d N -
          (d : ℝ) * (N : ℝ) ^ (2 * d + 2) / (6 * ((visiblePairs d N).card : ℝ) * realZeta d) =
        (((visiblePairs d N).card : ℝ)⁻¹ * (d : ℝ)) *
          (S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) := by
    rw [avgSqDist_eq_sum_moebius]
    dsimp only [S]
    field_simp [hcard_pos.ne', hz_pos.ne']
  let T₁ : ℝ :=
    ((N : ℝ) ^ (2 * d + 2) / 6) *
      (∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d - (realZeta d)⁻¹)
  let T₂ : ℝ :=
    ∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
      (congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
        (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d))
  have hdecomp : S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d) = T₁ + T₂ := by
    dsimp only [S, T₁, T₂]
    rw [mul_sub, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsum :
        ∑ b ∈ Finset.Icc 1 N,
            ((N : ℝ) ^ (2 * d + 2) / 6 * ((ArithmeticFunction.moebius b : ℝ) / (b : ℝ) ^ d) +
              (ArithmeticFunction.moebius b : ℝ) *
                (congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
                  (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d))) =
          ∑ b ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius b : ℝ) * congSqDiffSum N b *
              (congPairCount N b : ℝ) ^ (d - 1) :=
      Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum]; ring
  have hT₁ :
      |T₁| ≤ ((N : ℝ) ^ (2 * d + 2) / 6) * (if d = 2 then Real.log N / N else (d : ℝ) / N) := by
    dsimp only [T₁]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((sum_moebius_div_pow_tail hd hN1).trans (inv_sub_one_mul_pow_le hd hN)) (by positivity)
  have hT₂ :
      |T₂| ≤
        9 * ((N : ℝ) ^ (2 * d + 2) / 6) *
          (if d = 2 then 30 * Real.log N / N else 100 * (d : ℝ) / N) := by
    dsimp only [T₂]
    calc
      |∑ b ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius b : ℝ) *
            (congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
              (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d))|
        ≤ ∑ b ∈ Finset.Icc 1 N,
            |(ArithmeticFunction.moebius b : ℝ) *
              (congSqDiffSum N b * (congPairCount N b : ℝ) ^ (d - 1) -
                (N : ℝ) ^ (2 * d + 2) / (6 * (b : ℝ) ^ d))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.Icc 1 N,
            9 * ((N : ℝ) ^ (2 * d + 2) / 6) *
              ((1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1)) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            rw [abs_mul]
            have hmu : |(ArithmeticFunction.moebius b : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := b)
            have hterm := congSqDiffSum_mul_pow_sub_bound hd
              (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2
            simpa only [one_mul] using mul_le_mul hmu hterm (abs_nonneg _) zero_le_one
      _ = 9 * ((N : ℝ) ^ (2 * d + 2) / 6) *
            ∑ b ∈ Finset.Icc 1 N,
              (1 : ℝ) / (b : ℝ) ^ d * (((1 + 3 * (b : ℝ) / N) ^ d) - 1) := by
            rw [Finset.mul_sum]
      _ ≤ 9 * ((N : ℝ) ^ (2 * d + 2) / 6) *
            (if d = 2 then 30 * Real.log N / N else 100 * (d : ℝ) / N) :=
            mul_le_mul_of_nonneg_left (sum_binomial_harmonic_bound hd hN) (by positivity)
  have hS_bound :
      |S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)| ≤
        ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) *
          (if d = 2 then 1802 * Real.log N / N else 1802 * (d : ℝ) / N) := by
    have hhalf : (N : ℝ) ^ (2 * d + 2) / 6 ≤ 2 * ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) := by
      have h1 : 1 ≤ 2 / realZeta d := by rw [le_div_iff₀ hz_pos]; linarith
      calc
        (N : ℝ) ^ (2 * d + 2) / 6 = ((N : ℝ) ^ (2 * d + 2) / 6) * 1 := (mul_one _).symm
        _ ≤ ((N : ℝ) ^ (2 * d + 2) / 6) * (2 / realZeta d) := by gcongr
        _ = 2 * ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) := by ring
    have htri : |S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)| ≤ |T₁| + |T₂| := by
      rw [hdecomp]; exact abs_add_le T₁ T₂
    have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    split_ifs at hT₁ hT₂ ⊢ with hd2
    · calc
        |S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)|
          ≤ |T₁| + |T₂| := htri
        _ ≤ ((N : ℝ) ^ (2 * d + 2) / 6) * (Real.log N / N) +
              9 * ((N : ℝ) ^ (2 * d + 2) / 6) * (30 * Real.log N / N) := add_le_add hT₁ hT₂
        _ = 271 * ((N : ℝ) ^ (2 * d + 2) / 6) * (Real.log N / N) := by ring
        _ ≤ 271 * (2 * ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d))) * (Real.log N / N) := by
              gcongr
        _ = 542 * (((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) * (Real.log N / N)) := by ring
        _ ≤ 1802 * (((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) * (Real.log N / N)) := by
              gcongr; norm_num
        _ = ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) * (1802 * Real.log N / N) := by ring
    · calc
        |S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)|
          ≤ |T₁| + |T₂| := htri
        _ ≤ ((N : ℝ) ^ (2 * d + 2) / 6) * ((d : ℝ) / N) +
              9 * ((N : ℝ) ^ (2 * d + 2) / 6) * (100 * (d : ℝ) / N) := add_le_add hT₁ hT₂
        _ = 901 * ((N : ℝ) ^ (2 * d + 2) / 6) * ((d : ℝ) / N) := by ring
        _ ≤ 901 * (2 * ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d))) * ((d : ℝ) / N) := by gcongr
        _ = ((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) * (1802 * (d : ℝ) / N) := by ring
  rw [hdiff_factor, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (((visiblePairs d N).card : ℝ)⁻¹ * (d : ℝ)) *
        |S - (N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)|
      ≤ (((visiblePairs d N).card : ℝ)⁻¹ * (d : ℝ)) *
          (((N : ℝ) ^ (2 * d + 2) / (6 * realZeta d)) *
            (if d = 2 then 1802 * Real.log N / N else 1802 * (d : ℝ) / N)) :=
          mul_le_mul_of_nonneg_left hS_bound (by positivity)
    _ = ((d : ℝ) * (N : ℝ) ^ (2 * d + 2) / (6 * ((visiblePairs d N).card : ℝ) * realZeta d)) *
          (if d = 2 then 1802 * Real.log N / N else 1802 * (d : ℝ) / N) := by
          field_simp [hcard_pos.ne', hz_pos.ne']

/-- Effective asymptotic estimate for $A_{\mathrm{vis}}(d, N)$ (`LemmaEstimateAvis`, `eqAvis`,
`main.tex` lines 1513–1524): there exists an absolute constant $C_1 > 0$ such that for all
$d \ge 2$ and $N \ge 3 d$,
$$\left|A_{\mathrm{vis}}(d, N) - \frac{d N^2}{6}\right| \le \begin{cases}
  C_1 N \log N & \text{if } d = 2, \\
  C_1 d^2 N & \text{if } d \ge 3.
\end{cases}$$ -/
theorem lemmaEstimateAvis :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {d N : ℕ}, 2 ≤ d → 3 * d ≤ N →
      |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤
        if d = 2 then C₁ * (N : ℝ) * Real.log N else C₁ * (d : ℝ) ^ 2 * (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hOmega⟩ := lemmaEstimateOmega
  obtain ⟨K₀, _hK₀_ge, hOmega_lb⟩ := exists_card_visiblePairs_ge
  obtain ⟨Cₐ, hCₐ_pos, hAvis⟩ := lemmaAvisOmega
  let C₁ : ℝ := max (4 * (K₀ : ℝ)) (Cₐ + 2 * C₀) + 1
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ max (4 * (K₀ : ℝ)) (Cₐ + 2 * C₀) := le_max_of_le_left (by positivity)
    linarith
  have h4K₀ : 4 * (K₀ : ℝ) ≤ C₁ := by linarith [le_max_left (4 * (K₀ : ℝ)) (Cₐ + 2 * C₀)]
  have hCaC₀ : Cₐ + 2 * C₀ ≤ C₁ := by linarith [le_max_right (4 * (K₀ : ℝ)) (Cₐ + 2 * C₀)]
  refine ⟨C₁, hC₁_pos, fun {d N} hd hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog1 : 1 ≤ Real.log N := one_le_log_of_six_le (by omega)
  by_cases hsmall : N < K₀ * d
  · have htriv : |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤ (d : ℝ) * (N : ℝ) ^ 2 := by
      rw [abs_le]
      have hdN_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 := by positivity
      constructor <;> linarith [avgSqDist_nonneg d N, avgSqDist_le d N]
    have hNR : (N : ℝ) ≤ (K₀ : ℝ) * (d : ℝ) := by exact_mod_cast hsmall.le
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp only [Nat.cast_ofNat] at htriv hNR ⊢
      calc
        |avgSqDist 2 N - 2 * (N : ℝ) ^ 2 / 6| ≤ 2 * (N : ℝ) ^ 2 := htriv
        _ = 2 * (N : ℝ) * (N : ℝ) := by ring
        _ ≤ 2 * ((K₀ : ℝ) * 2) * (N : ℝ) := by gcongr
        _ = (4 * (K₀ : ℝ)) * (N : ℝ) * 1 := by ring
        _ ≤ C₁ * (N : ℝ) * Real.log N := by gcongr
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hK₀_le : (K₀ : ℝ) ≤ C₁ := by linarith [show (0 : ℝ) ≤ K₀ from Nat.cast_nonneg K₀]
      calc
        |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤ (d : ℝ) * (N : ℝ) ^ 2 := htriv
        _ = (d : ℝ) * (N : ℝ) * (N : ℝ) := by ring
        _ ≤ (d : ℝ) * ((K₀ : ℝ) * (d : ℝ)) * (N : ℝ) := by gcongr
        _ = (K₀ : ℝ) * (d : ℝ) ^ 2 * (N : ℝ) := by ring
        _ ≤ C₁ * (d : ℝ) ^ 2 * (N : ℝ) := by gcongr
  · push Not at hsmall
    have hz_pos : 0 < realZeta d := lt_trans zero_lt_one (one_lt_realZeta hd)
    have hz_le : realZeta d ≤ 2 := realZeta_le_two hd
    have hcard_pos : (0 : ℝ) < (visiblePairs d N).card :=
      Nat.cast_pos.mpr (card_visiblePairs_pos (by omega) hN1)
    have hlb : (N : ℝ) ^ (2 * d) / (2 * realZeta d) ≤ ((visiblePairs d N).card : ℝ) :=
      hOmega_lb hd hsmall
    have hlb4 : (N : ℝ) ^ (2 * d) / 4 ≤ ((visiblePairs d N).card : ℝ) :=
      (by gcongr; linarith : (N : ℝ) ^ (2 * d) / 4 ≤ (N : ℝ) ^ (2 * d) / (2 * realZeta d)).trans hlb
    let M : ℝ := (d : ℝ) * (N : ℝ) ^ (2 * d + 2) /
      (6 * ((visiblePairs d N).card : ℝ) * realZeta d)
    have hM_le : M ≤ (d : ℝ) * (N : ℝ) ^ 2 / 3 := by
      dsimp only [M]
      have hpow : (N : ℝ) ^ (2 * d + 2) = (N : ℝ) ^ (2 * d) * (N : ℝ) ^ 2 := by rw [pow_add]
      have hden : 3 * (N : ℝ) ^ (2 * d) ≤ 6 * ((visiblePairs d N).card : ℝ) * realZeta d := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * realZeta d)).mp hlb
        linarith
      rw [hpow, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      have hdN_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 := by positivity
      calc
        (d : ℝ) * ((N : ℝ) ^ (2 * d) * (N : ℝ) ^ 2) * 3
          = ((d : ℝ) * (N : ℝ) ^ 2) * (3 * (N : ℝ) ^ (2 * d)) := by ring
        _ ≤ ((d : ℝ) * (N : ℝ) ^ 2) * (6 * ((visiblePairs d N).card : ℝ) * realZeta d) := by gcongr
    have hpiece1 := hAvis hd hN
    have hpiece2_eq :
        M - (d : ℝ) * (N : ℝ) ^ 2 / 6 =
          -((d : ℝ) * (N : ℝ) ^ 2 / (6 * ((visiblePairs d N).card : ℝ))) *
            (((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d) := by
      dsimp only [M]
      rw [show (N : ℝ) ^ (2 * d + 2) = (N : ℝ) ^ (2 * d) * (N : ℝ) ^ 2 by rw [pow_add]]
      field_simp [hcard_pos.ne', hz_pos.ne']; ring
    have hpiece2_coeff :
        (d : ℝ) * (N : ℝ) ^ 2 / (6 * ((visiblePairs d N).card : ℝ)) ≤
          2 * (d : ℝ) * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * d)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdN_nn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 := by positivity
      nlinarith
    have hpiece2 :
        |M - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤
          (2 * (d : ℝ) * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * d))) *
            |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| := by
      have hnn : 0 ≤ (d : ℝ) * (N : ℝ) ^ 2 / (6 * ((visiblePairs d N).card : ℝ)) := by positivity
      rw [hpiece2_eq, abs_mul, abs_neg, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hpiece2_coeff (abs_nonneg _)
    have htri : |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤
        |avgSqDist d N - M| + |M - (d : ℝ) * (N : ℝ) ^ 2 / 6| := by
      rw [show avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6 =
          (avgSqDist d N - M) + (M - (d : ℝ) * (N : ℝ) ^ 2 / 6) by ring]
      exact abs_add_le _ _
    have hOm := hOmega hd hN
    rcases eq_or_lt_of_le hd with rfl | hd3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hpiece1 hOm ⊢
      simp only [Nat.cast_ofNat] at hM_le hpiece2 htri ⊢
      have h1 : |avgSqDist 2 N - M| ≤ (2 / 3 : ℝ) * Cₐ * (N : ℝ) * Real.log N := by
        have hlog_nn : 0 ≤ Real.log N := by linarith
        calc
          |avgSqDist 2 N - M| ≤ M * (Cₐ * Real.log N / N) := hpiece1
          _ ≤ (2 * (N : ℝ) ^ 2 / 3) * (Cₐ * Real.log N / N) := by gcongr
          _ = (2 / 3 : ℝ) * Cₐ * (N : ℝ) * Real.log N := by field_simp [hN_pos.ne']
      have h2 : |M - 2 * (N : ℝ) ^ 2 / 6| ≤ (4 / 3 : ℝ) * C₀ * (N : ℝ) * Real.log N := by
        calc
          |M - 2 * (N : ℝ) ^ 2 / 6|
            ≤ (2 * 2 * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * 2))) *
                |((visiblePairs 2 N).card : ℝ) - (N : ℝ) ^ (2 * 2) / realZeta 2| := hpiece2
          _ ≤ (2 * 2 * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * 2))) *
                (C₀ * (N : ℝ) ^ 3 * Real.log N) := by gcongr
          _ = (4 / 3 : ℝ) * C₀ * (N : ℝ) * Real.log N := by field_simp [hN_pos.ne']; ring
      have hNlog_nn : 0 ≤ (N : ℝ) * Real.log N := by positivity
      calc
        |avgSqDist 2 N - 2 * (N : ℝ) ^ 2 / 6|
          ≤ ((2 / 3 : ℝ) * Cₐ + (4 / 3 : ℝ) * C₀) * ((N : ℝ) * Real.log N) := by linarith
        _ ≤ C₁ * ((N : ℝ) * Real.log N) := by gcongr; linarith
        _ = C₁ * (N : ℝ) * Real.log N := by ring
    · have hne2 : d ≠ 2 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hpiece1 hOm ⊢
      have h1 : |avgSqDist d N - M| ≤ (1 / 3 : ℝ) * Cₐ * (d : ℝ) ^ 2 * (N : ℝ) := by
        calc
          |avgSqDist d N - M| ≤ M * (Cₐ * (d : ℝ) / N) := hpiece1
          _ ≤ ((d : ℝ) * (N : ℝ) ^ 2 / 3) * (Cₐ * (d : ℝ) / N) := by gcongr
          _ = (1 / 3 : ℝ) * Cₐ * (d : ℝ) ^ 2 * (N : ℝ) := by field_simp [hN_pos.ne']
      have h2 : |M - (d : ℝ) * (N : ℝ) ^ 2 / 6| ≤ (2 / 3 : ℝ) * C₀ * (d : ℝ) ^ 2 * (N : ℝ) := by
        have hpow_eq : (N : ℝ) ^ (2 * d) = (N : ℝ) ^ (2 * d - 1) * (N : ℝ) := by
          have hexp : 2 * d = (2 * d - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
        calc
          |M - (d : ℝ) * (N : ℝ) ^ 2 / 6|
            ≤ (2 * (d : ℝ) * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * d))) *
                |((visiblePairs d N).card : ℝ) - (N : ℝ) ^ (2 * d) / realZeta d| := hpiece2
          _ ≤ (2 * (d : ℝ) * (N : ℝ) ^ 2 / (3 * (N : ℝ) ^ (2 * d))) *
                (C₀ * (d : ℝ) * (N : ℝ) ^ (2 * d - 1)) := by gcongr
          _ = (2 / 3 : ℝ) * C₀ * (d : ℝ) ^ 2 * (N : ℝ) := by
                rw [hpow_eq]; field_simp [hN_pos.ne']
      have hd2N_nn : 0 ≤ (d : ℝ) ^ 2 * (N : ℝ) := by positivity
      calc
        |avgSqDist d N - (d : ℝ) * (N : ℝ) ^ 2 / 6|
          ≤ ((1 / 3 : ℝ) * Cₐ + (2 / 3 : ℝ) * C₀) * ((d : ℝ) ^ 2 * (N : ℝ)) := by linarith
        _ ≤ C₁ * ((d : ℝ) ^ 2 * (N : ℝ)) := by gcongr; linarith
        _ = C₁ * (d : ℝ) ^ 2 * (N : ℝ) := by ring

end Papers.arxiv_2204_03147

end
