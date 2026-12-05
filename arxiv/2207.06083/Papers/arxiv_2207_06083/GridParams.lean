module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partition sizing parameters and nested dyadic grid

Formalizes the partitioning parameters `f(p) = ⌈√(2p)⌉`, `θ(n, p) = ⌈(n + 1) / f(p)⌉`, and
`θ(n, p, l) = ⌈θ(n, p) / 2^l⌉` of Section 4.1 (`main.tex:271`) in Zeutouo, Kengne Tchendji, and
Myoupo (`arXiv:2207.06083`), together with the nested dyadic 1D partition grid `gridPt` and its
unique cell-index lookup `gridIndex`.

## Main definitions

* `Papers.«arxiv-2207.06083».ceilSqrt`, `Papers.«arxiv-2207.06083».divCeil`: computable ceiling
  square root and ceiling division on `ℕ`.
* `Papers.«arxiv-2207.06083».fParam`: `f(p) = ⌈√(2p)⌉`.
* `Papers.«arxiv-2207.06083».theta`: `θ(n, p) = ⌈(n + 1) / f(p)⌉`.
* `Papers.«arxiv-2207.06083».thetaLevel`: `θ(n, p, l) = ⌈θ(n, p) / 2^l⌉`.
* `Papers.«arxiv-2207.06083».gridPt`, `Papers.«arxiv-2207.06083».gridIndex`: nested dyadic 1D
  boundaries of `[0, n + 1]` at level `l` and unique interval lookup.

## Main results

* `Papers.«arxiv-2207.06083».fParam_eq_ceil_sqrt`, `Papers.«arxiv-2207.06083».theta_eq_natCeil`,
  `Papers.«arxiv-2207.06083».thetaLevel_eq_natCeil`: real ceiling characterizations.
* `Papers.«arxiv-2207.06083».gridPt_step_le`: every level-`l` interval has width `≤ θ(n, p, l)`.
* `Papers.«arxiv-2207.06083».gridPt_eq_mul_of_dvd`: exact uniform block sizes when
  `2^l · f(p) ∣ n + 1` (Remark 1 item 2).
* `Papers.«arxiv-2207.06083».gridIndex_spec`, `Papers.«arxiv-2207.06083».gridIndex_succ_div_two`:
  exactness and dyadic halving compatibility of `gridIndex`.
-/

public section

namespace Papers.arxiv_2207_06083

/-! ### Ceiling square root, ceiling division, and sizing parameters (`main.tex:271`) -/

/-- Computable ceiling square root `⌈√m⌉` on `ℕ`. -/
def ceilSqrt (m : ℕ) : ℕ :=
  if (Nat.sqrt m) ^ 2 = m then Nat.sqrt m else Nat.sqrt m + 1

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def divCeil (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Number of initial diagonal blocks `f(p) = ⌈√(2p)⌉` (`main.tex:271`). -/
def fParam (p : ℕ) : ℕ :=
  ceilSqrt (2 * p)

/-- Initial block side length `θ(n, p) = ⌈(n + 1) / f(p)⌉` (`main.tex:271`). -/
def theta (n p : ℕ) : ℕ :=
  divCeil (n + 1) (fParam p)

/-- Block side length at fragmentation level `l`: `θ(n, p, l) = ⌈θ(n, p) / 2^l⌉`
(`main.tex:271`). -/
def thetaLevel (n p l : ℕ) : ℕ :=
  divCeil (theta n p) (2 ^ l)

theorem ceilSqrt_sq_ge (m : ℕ) : m ≤ (ceilSqrt m) ^ 2 := by
  unfold ceilSqrt
  split_ifs with h
  · omega
  · have hlt := Nat.lt_succ_sqrt m
    nlinarith

theorem ceilSqrt_pred_sq_lt {m : ℕ} (hm : 0 < m) : (ceilSqrt m - 1) ^ 2 < m := by
  unfold ceilSqrt
  split_ifs with h
  · have hpos : 0 < Nat.sqrt m := Nat.sqrt_pos.2 hm
    have hlt : Nat.sqrt m - 1 < Nat.sqrt m := by omega
    nlinarith
  · rw [Nat.add_sub_cancel]
    have hle : Nat.sqrt m ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
    omega

/-- Uniqueness characterization of `fParam p` from integer square bounds. -/
theorem fParam_eq_of_bounds {p s : ℕ} (hp : 1 ≤ p) (hlo : (s - 1) ^ 2 < 2 * p)
    (hhi : 2 * p ≤ s ^ 2) : fParam p = s := by
  have h1 : 2 * p ≤ (fParam p) ^ 2 := ceilSqrt_sq_ge (2 * p)
  have h2 : (fParam p - 1) ^ 2 < 2 * p := ceilSqrt_pred_sq_lt (by omega)
  have hpos : 1 ≤ fParam p := by
    by_contra h0
    have : fParam p = 0 := by omega
    rw [this] at h1
    omega
  have hspos : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    rw [this] at hhi
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : fParam p ≤ s - 1 := by omega
    nlinarith
  · have : s ≤ fParam p - 1 := by omega
    nlinarith

/-- `ceilSqrt m` equals the real ceiling `⌈√m⌉₊`. -/
theorem ceilSqrt_eq_natCeil (m : ℕ) : ceilSqrt m = ⌈Real.sqrt (m : ℝ)⌉₊ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ceilSqrt]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hcspos : ceilSqrt m ≠ 0 := by
    intro h0
    have := ceilSqrt_sq_ge m
    rw [h0] at this
    omega
  symm
  rw [Nat.ceil_eq_iff hcspos]
  constructor
  · have hlt : ((ceilSqrt m - 1 : ℕ) : ℝ) ^ 2 < (m : ℝ) := by
      exact_mod_cast ceilSqrt_pred_sq_lt hmpos
    have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  · have hle : (m : ℝ) ≤ ((ceilSqrt m : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast ceilSqrt_sq_ge m
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, hle⟩

/-- `fParam p = ⌈√(2p)⌉₊` (`main.tex:271`). -/
theorem fParam_eq_ceil_sqrt (p : ℕ) : fParam p = ⌈Real.sqrt (2 * (p : ℝ))⌉₊ := by
  unfold fParam
  rw [ceilSqrt_eq_natCeil (2 * p)]
  push_cast
  rfl

/-- For `p ≥ 1`, `(f(p) - 1)² < 2p`. -/
theorem fParam_pred_sq_lt {p : ℕ} (hp : 1 ≤ p) : (fParam p - 1) ^ 2 < 2 * p :=
  ceilSqrt_pred_sq_lt (by omega)

/-- For `p ≥ 1`, `f(p) ≥ 2`. -/
theorem two_le_fParam {p : ℕ} (hp : 1 ≤ p) : 2 ≤ fParam p := by
  have h := ceilSqrt_sq_ge (2 * p)
  change 2 * p ≤ (fParam p) ^ 2 at h
  nlinarith

/-- Lower real bound `√(2p) ≤ f(p)`. -/
theorem sqrt_two_mul_le_fParam (p : ℕ) : Real.sqrt (2 * (p : ℝ)) ≤ (fParam p : ℝ) := by
  rw [fParam_eq_ceil_sqrt]
  exact Nat.le_ceil _

/-- Upper real bound `f(p) ≤ √(2p) + 1`. -/
theorem fParam_le_sqrt_add_one (p : ℕ) : (fParam p : ℝ) ≤ Real.sqrt (2 * (p : ℝ)) + 1 := by
  rw [fParam_eq_ceil_sqrt]
  exact (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le

/-- Upper real bound `f(p) ≤ 3 √p` for all `p ≥ 1`. -/
theorem fParam_le_three_sqrt {p : ℕ} (hp : 1 ≤ p) : (fParam p : ℝ) ≤ 3 * Real.sqrt (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp1
  have hsqrt2 : Real.sqrt (2 * (p : ℝ)) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hsq : Real.sqrt (2 * (p : ℝ)) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (2 * (p : ℝ)), Real.sqrt_nonneg (p : ℝ)]
  linarith [fParam_le_sqrt_add_one p]

theorem le_mul_divCeil {a b : ℕ} (hb : 0 < b) : a ≤ b * divCeil a b := by
  unfold divCeil
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  omega

theorem mul_divCeil_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b * (divCeil a b - 1) < a := by
  unfold divCeil
  have hpos : 1 ≤ (a + b - 1) / b := Nat.div_pos (by omega) hb
  have h := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hsub : b * ((a + b - 1) / b - 1) + b = b * ((a + b - 1) / b) := by
    calc b * ((a + b - 1) / b - 1) + b
        = b * (((a + b - 1) / b - 1) + 1) := by ring
      _ = b * ((a + b - 1) / b) := by rw [Nat.sub_add_cancel hpos]
  omega

theorem divCeil_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < divCeil a b :=
  Nat.div_pos (by omega) hb

theorem divCeil_eq_div_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : b ∣ a) : divCeil a b = a / b := by
  rcases hdvd with ⟨q, rfl⟩
  rcases eq_or_ne q 0 with rfl | hq
  · unfold divCeil
    simp only [mul_zero, zero_add, Nat.zero_div]
    exact Nat.div_eq_of_lt (by omega)
  · unfold divCeil
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have hbq : b * q = b * (q - 1) + b := by
      calc b * q = b * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1]
        _ = b * (q - 1) + b := by ring
    have h1 : b * q + b - 1 = b * (q - 1) + (2 * b - 1) := by omega
    have h2 : b * (q - 1) + (2 * b - 1) = b * q + (b - 1) := by omega
    rw [h1, h2, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega), add_zero,
      Nat.mul_div_cancel_left _ hb]

theorem divCeil_eq_natCeil {a b : ℕ} (hb : 0 < b) :
    divCeil a b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  rcases eq_or_ne a 0 with rfl | ha
  · unfold divCeil
    simp only [zero_add, Nat.cast_zero, zero_div, Nat.ceil_zero]
    exact Nat.div_eq_of_lt (by omega)
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  have hdpos : divCeil a b ≠ 0 := (divCeil_pos hapos hb).ne'
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  symm
  rw [Nat.ceil_eq_iff hdpos]
  constructor
  · rw [lt_div_iff₀ hbR]
    have hlt : ((b * (divCeil a b - 1) : ℕ) : ℝ) < (a : ℝ) := by
      exact_mod_cast mul_divCeil_lt hapos hb
    push_cast at hlt
    linarith
  · rw [div_le_iff₀ hbR]
    have hle : (a : ℝ) ≤ ((b * divCeil a b : ℕ) : ℝ) := by
      exact_mod_cast le_mul_divCeil hb
    push_cast at hle
    linarith

theorem divCeil_divCeil {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    divCeil (divCeil a b) c = divCeil a (b * c) := by
  have hbc : 0 < b * c := Nat.mul_pos hb hc
  rcases eq_or_ne a 0 with rfl | ha
  · unfold divCeil
    have h1 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + c - 1) / c = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + b * c - 1) / (b * c) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3]
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  apply le_antisymm
  · have h1 : a ≤ b * (c * divCeil a (b * c)) := by
      have := le_mul_divCeil (a := a) hbc
      linarith [mul_assoc b c (divCeil a (b * c))]
    have h2 : divCeil a b ≤ c * divCeil a (b * c) := by
      by_contra hgt
      push Not at hgt
      have h3 : c * divCeil a (b * c) ≤ divCeil a b - 1 := by omega
      have h4 := mul_divCeil_lt hapos hb
      have h5 : b * (c * divCeil a (b * c)) ≤ b * (divCeil a b - 1) :=
        Nat.mul_le_mul_left b h3
      omega
    have hpos_d : 0 < divCeil a b := divCeil_pos hapos hb
    by_contra hgt
    push Not at hgt
    have h3 : divCeil a (b * c) ≤ divCeil (divCeil a b) c - 1 := by omega
    have h4 := mul_divCeil_lt hpos_d hc
    have h5 : c * divCeil a (b * c) ≤ c * (divCeil (divCeil a b) c - 1) :=
      Nat.mul_le_mul_left c h3
    omega
  · have h1 : a ≤ (b * c) * divCeil (divCeil a b) c := by
      calc a ≤ b * divCeil a b := le_mul_divCeil hb
        _ ≤ b * (c * divCeil (divCeil a b) c) :=
            Nat.mul_le_mul_left b (le_mul_divCeil hc)
        _ = (b * c) * divCeil (divCeil a b) c := (mul_assoc _ _ _).symm
    by_contra hgt
    push Not at hgt
    have h2 : divCeil (divCeil a b) c ≤ divCeil a (b * c) - 1 := by omega
    have h3 := mul_divCeil_lt hapos hbc
    have h4 : (b * c) * divCeil (divCeil a b) c ≤ (b * c) * (divCeil a (b * c) - 1) :=
      Nat.mul_le_mul_left (b * c) h2
    omega

/-- `θ(n, p) = ⌈(n + 1) / f(p)⌉₊` (`main.tex:271`). -/
theorem theta_eq_natCeil (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    theta n p = ⌈((n + 1 : ℕ) : ℝ) / (fParam p : ℝ)⌉₊ :=
  divCeil_eq_natCeil (by have := two_le_fParam hp; omega)

/-- `θ(n, p, l) = ⌈θ(n, p) / 2^l⌉₊` (`main.tex:271`). -/
theorem thetaLevel_eq_natCeil (n p l : ℕ) :
    thetaLevel n p l = ⌈(theta n p : ℝ) / ((2 ^ l : ℕ) : ℝ)⌉₊ :=
  divCeil_eq_natCeil (Nat.two_pow_pos l)

/-- `θ(n, p, l) = ⌈(n + 1) / (2^l · f(p))⌉` for all `p ≥ 1`. -/
theorem thetaLevel_eq_divCeil (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    thetaLevel n p l = divCeil (n + 1) (2 ^ l * fParam p) := by
  unfold thetaLevel theta
  rw [divCeil_divCeil (by have := two_le_fParam hp; omega) (Nat.two_pow_pos l), mul_comm]

theorem thetaLevel_zero (n p : ℕ) : thetaLevel n p 0 = theta n p := by
  unfold thetaLevel divCeil
  simp

theorem thetaLevel_pos (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) : 0 < thetaLevel n p l := by
  rw [thetaLevel_eq_divCeil n hp l]
  exact divCeil_pos (Nat.succ_pos n) (Nat.mul_pos (Nat.two_pow_pos l)
    (by have := two_le_fParam hp; omega))

theorem thetaLevel_le_two_mul_succ (n p l : ℕ) :
    thetaLevel n p l ≤ 2 * thetaLevel n p (l + 1) := by
  have h1 : thetaLevel n p (l + 1) = divCeil (thetaLevel n p l) 2 := by
    unfold thetaLevel
    rw [divCeil_divCeil (Nat.two_pow_pos l) (by omega), pow_succ]
  rw [h1]
  exact le_mul_divCeil (by omega)

theorem thetaLevel_eq_div_of_dvd (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ)
    (hdvd : 2 ^ l * fParam p ∣ n + 1) :
    thetaLevel n p l = (n + 1) / (2 ^ l * fParam p) := by
  rw [thetaLevel_eq_divCeil n hp l]
  exact divCeil_eq_div_of_dvd
    (Nat.mul_pos (Nat.two_pow_pos l) (by have := two_le_fParam hp; omega)) hdvd

/-- Under the granularity bound `2^l * f(p) ≤ n + 1`, `θ(n, p, l) ≤ 2 (n + 1) / (2^l f(p))`. -/
theorem thetaLevel_le_real (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ)
    (hgran : 2 ^ l * fParam p ≤ n + 1) :
    (thetaLevel n p l : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ) := by
  have hden_pos : (0 : ℝ) < ((2 ^ l * fParam p : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.two_pow_pos l) (by have := two_le_fParam hp; omega)
  have hgranR : ((2 ^ l * fParam p : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hgran
  rw [thetaLevel_eq_divCeil n hp l, divCeil_eq_natCeil
    (Nat.mul_pos (Nat.two_pow_pos l) (by have := two_le_fParam hp; omega))]
  have hlt := Nat.ceil_lt_add_one (a := ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ))
    (by positivity)
  have hone : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ) := by
    rw [one_le_div hden_pos]; exact hgranR
  have hmul : 2 * (((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ)) =
      2 * ((n + 1 : ℕ) : ℝ) / ((2 ^ l * fParam p : ℕ) : ℝ) := by ring
  linarith

/-! ### Nested dyadic 1D grid points -/

/-- Nested dyadic 1D partition endpoints of `[0, n + 1]` at fragmentation level `l`. -/
def gridPt (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => min (a * theta n p) (n + 1)
  | l + 1, a =>
    if a % 2 = 0 then gridPt n p l (a / 2)
    else min (gridPt n p l (a / 2) + thetaLevel n p (l + 1)) (gridPt n p l (a / 2 + 1))

theorem gridPt_zero (n p : ℕ) : ∀ l, gridPt n p l 0 = 0
  | 0 => by simp [gridPt]
  | l + 1 => by simp [gridPt, gridPt_zero n p l]

theorem gridPt_succ_two_mul (n p l a : ℕ) :
    gridPt n p (l + 1) (2 * a) = gridPt n p l a := by
  simp [gridPt]

theorem gridPt_le_top (n p : ℕ) : ∀ l a, gridPt n p l a ≤ n + 1
  | 0, a => Nat.min_le_right _ _
  | l + 1, a => by
    unfold gridPt
    split_ifs
    · exact gridPt_le_top n p l (a / 2)
    · exact (Nat.min_le_right _ _).trans (gridPt_le_top n p l (a / 2 + 1))

theorem gridPt_top (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∀ l, gridPt n p l (2 ^ l * fParam p) = n + 1
  | 0 => by
    simp only [pow_zero, one_mul, gridPt]
    exact min_eq_right (le_mul_divCeil (by have := two_le_fParam hp; omega))
  | l + 1 => by
    have hmul : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
    rw [hmul, gridPt_succ_two_mul, gridPt_top n hp l]

theorem gridPt_step_mono (n p : ℕ) : ∀ l a, gridPt n p l a ≤ gridPt n p l (a + 1)
  | 0, a => by
    simp only [gridPt]
    exact min_le_min_right (n + 1) (Nat.mul_le_mul_right _ (Nat.le_succ a))
  | l + 1, a => by
    have ih := gridPt_step_mono n p l
    unfold gridPt
    by_cases h : a % 2 = 0
    · have h1 : (a + 1) % 2 ≠ 0 := by omega
      have h2 : (a + 1) / 2 = a / 2 := by omega
      simp only [h, ↓reduceIte, h1, h2]
      exact le_min (Nat.le_add_right _ _) (ih (a / 2))
    · have h1 : (a + 1) % 2 = 0 := by omega
      have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
      simp only [h, ↓reduceIte, h1, h2]
      exact Nat.min_le_right _ _

/-- `gridPt n p l` is monotone in its grid index. -/
theorem gridPt_mono (n p l : ℕ) : Monotone (gridPt n p l) :=
  monotone_nat_of_le_succ (gridPt_step_mono n p l)

/-- Every 1D block interval at level `l` has width at most `θ(n, p, l)`. -/
theorem gridPt_step_le (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∀ l a, gridPt n p l (a + 1) - gridPt n p l a ≤ thetaLevel n p l
  | 0, a => by
    simp only [gridPt, thetaLevel_zero]
    have : (a + 1) * theta n p = a * theta n p + theta n p := by ring
    omega
  | l + 1, a => by
    have ih := gridPt_step_le n hp l (a / 2)
    have hstep := thetaLevel_le_two_mul_succ n p l
    unfold gridPt
    by_cases h : a % 2 = 0
    · have h1 : (a + 1) % 2 ≠ 0 := by omega
      have h2 : (a + 1) / 2 = a / 2 := by omega
      simp only [h, ↓reduceIte, h1, h2]
      omega
    · have h1 : (a + 1) % 2 = 0 := by omega
      have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
      simp only [h, ↓reduceIte, h1, h2]
      omega

/-- For `p ≥ 1`, index `1` maps to at least `1` at every level `l`; hence row `0` always lies
strictly in grid row `0`. -/
theorem one_le_gridPt_one (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∀ l, 1 ≤ gridPt n p l 1
  | 0 => by
    simp only [gridPt, one_mul]
    have ht : 0 < theta n p := by
      simpa only [thetaLevel_zero] using thetaLevel_pos n hp 0
    omega
  | l + 1 => by
    have ih := one_le_gridPt_one n hp l
    have ht := thetaLevel_pos n hp (l + 1)
    have hdiv : (1 : ℕ) / 2 = 0 := by decide
    have hmod : (1 : ℕ) % 2 ≠ 0 := by decide
    unfold gridPt
    simp only [hmod, ↓reduceIte, hdiv, zero_add, gridPt_zero]
    omega

/-- Every grid index `a ≥ 1` has `1 ≤ gridPt n p l a`. -/
theorem one_le_gridPt_of_pos (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    1 ≤ gridPt n p l a :=
  (one_le_gridPt_one n hp l).trans (gridPt_mono n p l ha)

/-- When `2^l · f(p) ∣ (n + 1)`, every grid point is exact: `gridPt n p l a = a * θ(n, p, l)`. -/
theorem gridPt_eq_mul_of_dvd (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ∀ l, 2 ^ l * fParam p ∣ n + 1 → ∀ a ≤ 2 ^ l * fParam p,
      gridPt n p l a = a * thetaLevel n p l
  | 0, hdvd, a, ha => by
    simp only [pow_zero, one_mul] at hdvd ha
    have hth : theta n p = (n + 1) / fParam p := by
      simpa only [thetaLevel_zero, pow_zero, one_mul] using
        thetaLevel_eq_div_of_dvd n hp 0 (by simpa only [pow_zero, one_mul] using hdvd)
    have hmul : fParam p * theta n p = n + 1 := by
      rw [hth]; exact Nat.mul_div_cancel' hdvd
    simp only [gridPt, thetaLevel_zero]
    exact min_eq_left (by nlinarith)
  | l + 1, hdvd, a, ha => by
    have hdvd_prev : 2 ^ l * fParam p ∣ n + 1 :=
      dvd_trans (⟨2, by ring⟩ : 2 ^ l * fParam p ∣ 2 ^ (l + 1) * fParam p) hdvd
    have hth_eq : thetaLevel n p l = 2 * thetaLevel n p (l + 1) := by
      rw [thetaLevel_eq_div_of_dvd n hp l hdvd_prev,
        thetaLevel_eq_div_of_dvd n hp (l + 1) hdvd]
      rcases hdvd with ⟨q, hq⟩
      have hpos1 : 0 < 2 ^ l * fParam p :=
        Nat.mul_pos (Nat.two_pow_pos l) (by have := two_le_fParam hp; omega)
      have hpos2 : 0 < 2 ^ (l + 1) * fParam p :=
        Nat.mul_pos (Nat.two_pow_pos (l + 1)) (by have := two_le_fParam hp; omega)
      have hq1 : n + 1 = 2 ^ l * fParam p * (2 * q) := by rw [hq]; ring
      have hl1 : (n + 1) / (2 ^ l * fParam p) = 2 * q := by
        rw [hq1, Nat.mul_div_cancel_left _ hpos1]
      have hl2 : (n + 1) / (2 ^ (l + 1) * fParam p) = q := by
        rw [hq, Nat.mul_div_cancel_left _ hpos2]
      rw [hl1, hl2]
    unfold gridPt
    by_cases heven : a % 2 = 0
    · simp only [heven, ↓reduceIte]
      have ha' : a / 2 ≤ 2 ^ l * fParam p := by
        have : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
        omega
      rw [gridPt_eq_mul_of_dvd n hp l hdvd_prev (a / 2) ha', hth_eq]
      have : a = 2 * (a / 2) := by omega
      nlinarith
    · simp only [heven, ↓reduceIte]
      have ha' : a / 2 + 1 ≤ 2 ^ l * fParam p := by
        have : 2 ^ (l + 1) * fParam p = 2 * (2 ^ l * fParam p) := by ring
        omega
      rw [gridPt_eq_mul_of_dvd n hp l hdvd_prev (a / 2) (by omega),
        gridPt_eq_mul_of_dvd n hp l hdvd_prev (a / 2 + 1) ha', hth_eq]
      have hodd : a = 2 * (a / 2) + 1 := by omega
      have hle : a / 2 * (2 * thetaLevel n p (l + 1)) + thetaLevel n p (l + 1) ≤
          (a / 2 + 1) * (2 * thetaLevel n p (l + 1)) := by nlinarith
      rw [min_eq_left hle]
      nlinarith

/-- Helper computing the largest index `a ≤ m` with `gridPt n p l a ≤ x`. -/
def gridIndexAux (n p l x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if gridPt n p l (m + 1) ≤ x then m + 1 else gridIndexAux n p l x m

/-- The unique level-`l` grid index `a < 2^l · f(p)` with
`gridPt n p l a ≤ x < gridPt n p l (a + 1)` for `x ≤ n`. -/
def gridIndex (n p l x : ℕ) : ℕ :=
  gridIndexAux n p l x (2 ^ l * fParam p)

private theorem gridIndexAux_spec (n p l x : ℕ) :
    ∀ m, x < gridPt n p l (m + 1) →
      gridIndexAux n p l x m ≤ m ∧
        gridPt n p l (gridIndexAux n p l x m) ≤ x ∧
        x < gridPt n p l (gridIndexAux n p l x m + 1)
  | 0, hx => by
    simp only [gridIndexAux, gridPt_zero]
    exact ⟨le_rfl, Nat.zero_le x, hx⟩
  | m + 1, hx => by
    unfold gridIndexAux
    split_ifs with h
    · exact ⟨le_rfl, h, hx⟩
    · have ih := gridIndexAux_spec n p l x m (by omega)
      exact ⟨ih.1.trans (Nat.le_succ m), ih.2.1, ih.2.2⟩

theorem gridIndex_spec (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) {x : ℕ} (hx : x ≤ n) :
    gridIndex n p l x < 2 ^ l * fParam p ∧
      gridPt n p l (gridIndex n p l x) ≤ x ∧
      x < gridPt n p l (gridIndex n p l x + 1) := by
  have hS : 0 < 2 ^ l * fParam p :=
    Nat.mul_pos (Nat.two_pow_pos l) (by have := two_le_fParam hp; omega)
  have htop : x < gridPt n p l (2 ^ l * fParam p) := by
    rw [gridPt_top n hp l]; omega
  have haux := gridIndexAux_spec n p l x (2 ^ l * fParam p - 1)
    (by rwa [Nat.sub_add_cancel hS])
  have heq : gridIndex n p l x = gridIndexAux n p l x (2 ^ l * fParam p - 1) := by
    unfold gridIndex
    conv_lhs =>
      rw [show 2 ^ l * fParam p = (2 ^ l * fParam p - 1) + 1 by omega]
      unfold gridIndexAux
    rw [Nat.sub_add_cancel hS]
    exact ite_eq_right (not_le_of_gt htop)
  rw [heq]
  exact ⟨by omega, haux.2.1, haux.2.2⟩

theorem gridIndex_unique (n p l x a : ℕ)
    (h1 : gridPt n p l a ≤ x) (h2 : x < gridPt n p l (a + 1))
    {b : ℕ} (h3 : gridPt n p l b ≤ x) (h4 : x < gridPt n p l (b + 1)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : a + 1 ≤ b := hlt
    have := gridPt_mono n p l hle
    omega
  · have hle : b + 1 ≤ a := hgt
    have := gridPt_mono n p l hle
    omega

theorem gridIndex_mono (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) {x y : ℕ}
    (hxy : x ≤ y) (hy : y ≤ n) : gridIndex n p l x ≤ gridIndex n p l y := by
  have hx := gridIndex_spec n hp l (hxy.trans hy)
  have hy' := gridIndex_spec n hp l hy
  by_contra hgt
  push Not at hgt
  have hle : gridIndex n p l y + 1 ≤ gridIndex n p l x := hgt
  have := gridPt_mono n p l hle
  omega

theorem gridIndex_succ_div_two (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) {x : ℕ} (hx : x ≤ n) :
    gridIndex n p (l + 1) x / 2 = gridIndex n p l x := by
  have h1 := gridIndex_spec n hp (l + 1) hx
  have h2 := gridIndex_spec n hp l hx
  have ha1 : gridPt n p l (gridIndex n p (l + 1) x / 2) ≤ x := by
    rw [← gridPt_succ_two_mul]
    exact (gridPt_mono n p (l + 1) (by omega)).trans h1.2.1
  have ha2 : x < gridPt n p l (gridIndex n p (l + 1) x / 2 + 1) := by
    rw [← gridPt_succ_two_mul]
    exact lt_of_lt_of_le h1.2.2 (gridPt_mono n p (l + 1) (by omega))
  exact gridIndex_unique n p l x _ ha1 ha2 h2.2.1 h2.2.2

theorem gridIndex_zero_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (l : ℕ) :
    gridIndex n p l 0 = 0 := by
  have h := gridIndex_spec n hp l (Nat.zero_le n)
  by_contra hne
  have := one_le_gridPt_of_pos n hp l (Nat.pos_of_ne_zero hne)
  omega

end Papers.arxiv_2207_06083
