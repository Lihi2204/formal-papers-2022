module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawad Ahmed, Muneeb Ur Rehman, Jawad Ahmad,
   Muhammad Shahbaz Khan, Wadii Boulila, Gautam Srivastava, Jerry Chun-Wei Lin, William J.
   Buchanan, "A DNA Based Colour Image Encryption Scheme Using A Convolutional Autoencoder",
   arXiv:2211.03662, https://arxiv.org/abs/2211.03662, DOI: https://doi.org/10.1145/3570165.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Maps Used in the Encryption Scheme

Formalization of the four chaotic maps stated in Section 3.1 (*Utilized Chaotic Maps*,
`main.tex:291-388`) of arXiv:2211.03662, together with their exact geometric invariants,
domain/range properties, invertibility analysis, and byte-scaling map (`main.tex:724, 732`).

## Main definitions

- `Papers.arxiv_2211_03662.TdErcsParams`, `tdErcsStep`, `tdErcsOrbit`: the 2D Tangent-Delay
  Ellipse Reflecting Cavity-Map System (TD-ERCS, Eq. (1), `main.tex:303-342`).
- `Papers.arxiv_2211_03662.IntertwiningParams`, `intertwiningStep`: the 3D Intertwining
  chaotic map (Eq. (2), `main.tex:349-356`).
- `Papers.arxiv_2211_03662.realMod`, `chirikovPaperStep`, `chirikovStandardStep`: the
  Chirikov map as printed in Eqs. (3)–(4) (`main.tex:360-364`) and the classical
  area-preserving Chirikov standard map on `[0, N) × [0, N)`.
- `Papers.arxiv_2211_03662.NcaValidParams`, `ncaStep`: the Nonlinear Chaotic Algorithm (NCA)
  map and its three seed-parameter regimes (Eq. (5), `main.tex:368-387`).
- `Papers.arxiv_2211_03662.scaleChaoticToByte`: byte scaling `⌊x · 10¹⁴⌋ mod 256` used in
  Steps 5 and 9 (`main.tex:724, 732`).

## Main results

- `Papers.arxiv_2211_03662.tdErcsStep_ellipse_invariant` and `tdErcsOrbit_on_ellipse`:
  every TD-ERCS iterate preserves the ellipse `x² + y² / μ² = 1` and satisfies `|xₙ| ≤ 1`,
  `|yₙ| ≤ μ`.
- `Papers.arxiv_2211_03662.tdErcsStep_involutive`: the fixed-slope TD-ERCS chord reflection
  is an involution on `ℝ × ℝ`.
- `Papers.arxiv_2211_03662.tdErcsReflectSlope_eq_tan`: exact trigonometric reflection
  identity `tan (2 φ - θ) = (2 k' - k + k k'²) / (1 + 2 k k' - k'²)`, establishing why the
  extra factor `k` in `- k(k'_{n-m})²` at `main.tex:314` is a typographical slip.
- `Papers.arxiv_2211_03662.intertwiningStep_mem_Ico`: every Intertwining iterate lies in
  `[0, 1)³` (and `intertwiningStep_zero_hit_witness` exhibits a valid parameter choice landing
  on `0 ∉ (0, 1)`).
- `Papers.arxiv_2211_03662.chirikovPaperStep_not_injective_on_Ico` vs.
  `chirikovStandardStep_leftInv` / `chirikovStandardStep_rightInv`: the printed Eq. (3)–(4)
  map with `Aₙ` in `Bₙ₊₁` fails injectivity on `[0, N)²` for `η = 3 N / 4 > 0`, whereas the
  classical Chirikov standard map is a bijection on `[0, N)²` for all `N > 0, η ∈ ℝ`.
- `Papers.arxiv_2211_03662.ncaStep_pos`: for all valid `(χ, ξ)` in the three regimes of
  Eq. (5) and all `c ∈ (0, 1)`, the NCA iterate is strictly positive and well-defined.
-/

public section

namespace Papers.arxiv_2211_03662

/-! ### 1. TD-ERCS Chaotic Map (`main.tex:297-343`, Eq. (1)) -/

/-- Parameter record for the TD-ERCS chaotic map (`main.tex:335-342`): `μ ∈ (0, 1)`,
`x₀ ∈ [-1, 1]`, `α ∈ (0, π)`, and integer delay `m ≥ 2`. -/
@[ext]
structure TdErcsParams where
  /-- Minor semi-axis ratio `μ ∈ (0, 1)`. -/
  μ : ℝ
  /-- Initial horizontal coordinate `x₀ ∈ [-1, 1]`. -/
  x0 : ℝ
  /-- Initial launch angle `α ∈ (0, π)`. -/
  α : ℝ
  /-- Tangent-delay parameter `m ≥ 2`. -/
  m : ℕ
  /-- Positivity of `μ`. -/
  hμ_pos : 0 < μ
  /-- Upper bound `μ < 1`. -/
  hμ_lt_one : μ < 1
  /-- Lower bound `-1 ≤ x₀`. -/
  hx0_ge : -1 ≤ x0
  /-- Upper bound `x₀ ≤ 1`. -/
  hx0_le : x0 ≤ 1
  /-- Positivity of `α`. -/
  hα_pos : 0 < α
  /-- Upper bound `α < π`. -/
  hα_lt_pi : α < Real.pi
  /-- Delay bound `2 ≤ m`. -/
  hm_ge : 2 ≤ m

/-- Initial vertical coordinate `y₀ = μ √(1 - x₀²)` of the TD-ERCS map (`main.tex:326`). -/
noncomputable def tdErcsY0 (μ x0 : ℝ) : ℝ :=
  μ * Real.sqrt (1 - x0 ^ 2)

/-- Tangent slope `k' = -(x / y) μ²` of the ellipse `x² + y² / μ² = 1` at `(x, y)`
(`main.tex:318-322, 329`). -/
noncomputable def tdErcsTangentSlope (μ x y : ℝ) : ℝ :=
  -(x / y) * μ ^ 2

/-- Initial chord slope `k₀ = -(tan α + k'₀) / (1 - k'₀ tan α)` (`main.tex:333`). -/
noncomputable def tdErcsK0 (μ x0 α : ℝ) : ℝ :=
  let k0' := tdErcsTangentSlope μ x0 (tdErcsY0 μ x0);
  -(Real.tan α + k0') / (1 - k0' * Real.tan α)

/-- Geometric reflection slope `kₙ = (2 k' - k + k k'²) / (1 + 2 k k' - k'²)` obtained by
reflecting a chord of slope `k` across a tangent of slope `k'` (compare `main.tex:314`). -/
noncomputable def tdErcsReflectSlope (k k' : ℝ) : ℝ :=
  (2 * k' - k + k * k' ^ 2) / (1 + 2 * k * k' - k' ^ 2)

/-- Single coordinate update of the TD-ERCS map (Eq. (1), `main.tex:303-309`):
`xₙ = -(2 k y + x (μ² - k²)) / (μ² + k²)` and `yₙ = k (xₙ - x) + y`. -/
noncomputable def tdErcsStep (μ k : ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  let x' := -(2 * k * pt.2 + pt.1 * (μ ^ 2 - k ^ 2)) / (μ ^ 2 + k ^ 2)
  let y' := k * (x' - pt.1) + pt.2
  (x', y')

/-- The denominator `μ² + k²` in Eq. (1) is strictly positive whenever `μ ≠ 0`. -/
theorem tdErcsStep_denom_pos {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) : 0 < μ ^ 2 + k ^ 2 := by
  have h1 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  have h2 : 0 ≤ k ^ 2 := sq_nonneg k
  linarith

/-- The initial point `(x₀, y₀)` lies on the ellipse `μ² x² + y² = μ²` (`main.tex:326`). -/
theorem tdErcsY0_on_ellipse (μ x0 : ℝ) (hx0 : -1 ≤ x0) (hx1 : x0 ≤ 1) :
    μ ^ 2 * x0 ^ 2 + (tdErcsY0 μ x0) ^ 2 = μ ^ 2 := by
  have hsub : 0 ≤ 1 - x0 ^ 2 := by nlinarith
  unfold tdErcsY0
  rw [mul_pow, Real.sq_sqrt hsub]
  ring

/-- Exact quadratic invariant of Eq. (1): for every `μ ≠ 0` and every slope `k ∈ ℝ`,
`tdErcsStep μ k` preserves `μ² x² + y²`. -/
theorem tdErcsStep_ellipse_invariant {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) (pt : ℝ × ℝ) :
    μ ^ 2 * (tdErcsStep μ k pt).1 ^ 2 + (tdErcsStep μ k pt).2 ^ 2 =
      μ ^ 2 * pt.1 ^ 2 + pt.2 ^ 2 := by
  have hden : μ ^ 2 + k ^ 2 ≠ 0 := (tdErcsStep_denom_pos hμ k).ne'
  unfold tdErcsStep
  dsimp only
  field_simp [hden]
  ring

/-- Normalized ellipse invariance: if `x² + y² / μ² = 1`, then `tdErcsStep μ k (x, y)` also
lies on `x² + y² / μ² = 1`. -/
theorem tdErcsStep_on_ellipse {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) {pt : ℝ × ℝ}
    (hp : pt.1 ^ 2 + pt.2 ^ 2 / μ ^ 2 = 1) :
    (tdErcsStep μ k pt).1 ^ 2 + (tdErcsStep μ k pt).2 ^ 2 / μ ^ 2 = 1 := by
  have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  have hinv := tdErcsStep_ellipse_invariant hμ k pt
  have hp' : μ ^ 2 * pt.1 ^ 2 + pt.2 ^ 2 = μ ^ 2 := by
    have := congrArg (μ ^ 2 * ·) hp
    field_simp [hμ2] at this
    linarith
  have hq : μ ^ 2 * (tdErcsStep μ k pt).1 ^ 2 + (tdErcsStep μ k pt).2 ^ 2 = μ ^ 2 :=
    hinv.trans hp'
  field_simp [hμ2]
  linarith

/-- Boundedness on the invariant ellipse: any point with `μ² x² + y² = μ²` (`μ > 0`) has
`|x| ≤ 1` and `|y| ≤ μ`. -/
theorem ellipse_point_bounds {μ : ℝ} (hμ : 0 < μ) {pt : ℝ × ℝ}
    (hp : μ ^ 2 * pt.1 ^ 2 + pt.2 ^ 2 = μ ^ 2) :
    |pt.1| ≤ 1 ∧ |pt.2| ≤ μ := by
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  constructor
  · have hx2 : pt.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg pt.2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have hy2 : pt.2 ^ 2 ≤ μ ^ 2 := by nlinarith [sq_nonneg pt.1]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Fixed-slope chord reflection `tdErcsStep μ k` is an involution on `ℝ × ℝ`. -/
theorem tdErcsStep_involutive {μ : ℝ} (hμ : μ ≠ 0) (k : ℝ) :
    Function.Involutive (tdErcsStep μ k) := by
  intro pt
  have hden : μ ^ 2 + k ^ 2 ≠ 0 := (tdErcsStep_denom_pos hμ k).ne'
  unfold tdErcsStep
  ext <;> dsimp only <;> field_simp [hden] <;> ring

/-- Exact trigonometric angle-reflection identity justifying `tdErcsReflectSlope`:
`tan (2 φ - θ) = (2 tan φ - tan θ + tan θ (tan φ)²) / (1 + 2 tan θ tan φ - (tan φ)²)`.
This shows the coefficient of `(k'_{n-m})²` in the denominator is `1`, confirming that the
unbound factor `k` in `1 + 2 k_{n-1} k'_{n-m} - k (k'_{n-m})²` at `main.tex:314` is a typo. -/
theorem tdErcsReflectSlope_eq_tan {φ θ : ℝ}
    (hφ : Real.cos φ ≠ 0) (hθ : Real.cos θ ≠ 0) (hden : Real.cos (2 * φ - θ) ≠ 0) :
    Real.tan (2 * φ - θ) = tdErcsReflectSlope (Real.tan θ) (Real.tan φ) := by
  unfold tdErcsReflectSlope
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hcos2 : 2 * Real.cos φ ^ 2 - 1 = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by linarith [hsc]
  have hsin : Real.sin (2 * φ - θ) =
      2 * Real.sin φ * Real.cos φ * Real.cos θ -
        (Real.cos φ ^ 2 - Real.sin φ ^ 2) * Real.sin θ := by
    rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, hcos2]
  have hcos : Real.cos (2 * φ - θ) =
      (Real.cos φ ^ 2 - Real.sin φ ^ 2) * Real.cos θ +
        2 * Real.sin φ * Real.cos φ * Real.sin θ := by
    rw [Real.cos_sub, Real.sin_two_mul, Real.cos_two_mul, hcos2]
  have hden' :
      (Real.cos φ ^ 2 - Real.sin φ ^ 2) * Real.cos θ +
        2 * Real.sin φ * Real.cos φ * Real.sin θ ≠ 0 := by
    rwa [← hcos]
  have hd : 1 + 2 * (Real.sin θ / Real.cos θ) * (Real.sin φ / Real.cos φ) -
      (Real.sin φ / Real.cos φ) ^ 2 ≠ 0 := by
    intro h0
    apply hden'
    have hmul : (1 + 2 * (Real.sin θ / Real.cos θ) * (Real.sin φ / Real.cos φ) -
        (Real.sin φ / Real.cos φ) ^ 2) * (Real.cos φ ^ 2 * Real.cos θ) = 0 := by
      rw [h0, zero_mul]
    have hsimp : (1 + 2 * (Real.sin θ / Real.cos θ) * (Real.sin φ / Real.cos φ) -
        (Real.sin φ / Real.cos φ) ^ 2) * (Real.cos φ ^ 2 * Real.cos θ) =
        (Real.cos φ ^ 2 - Real.sin φ ^ 2) * Real.cos θ +
          2 * Real.sin φ * Real.cos φ * Real.sin θ := by
      field_simp [hφ, hθ]
      ring
    linarith
  rw [hsin, hcos]
  field_simp [hφ, hθ, hden', hd]
  ring

/-- Boundary singularity witness for TD-ERCS (`main.tex:326-329, 338`): at the allowed endpoints
`x₀ = ±1 ∈ [-1, 1]`, `y₀ = μ √(1 - x₀²) = 0`, making `k'₀ = -(x₀ / y₀) μ²` divide by zero. -/
theorem tdErcsY0_eq_zero_at_boundary (μ : ℝ) :
    tdErcsY0 μ 1 = 0 ∧ tdErcsY0 μ (-1) = 0 := by
  unfold tdErcsY0
  constructor <;> norm_num

/-- History-carrying state `(points 0..n, slope kₙ)` for the coupled TD-ERCS orbit
(Eq. (1), `main.tex:303-334`). -/
noncomputable def tdErcsHistory (p : TdErcsParams) :
    (n : ℕ) → (Fin (n + 1) → ℝ × ℝ) × ℝ
  | 0 => (fun _ => (p.x0, tdErcsY0 p.μ p.x0), tdErcsK0 p.μ p.x0 p.α)
  | n + 1 =>
    let prev := tdErcsHistory p n
    let ptNext := tdErcsStep p.μ prev.2 (prev.1 (Fin.last n))
    let pts : Fin (n + 2) → ℝ × ℝ := Fin.snoc prev.1 ptNext
    let refPt : ℝ × ℝ :=
      if h : n + 1 < p.m then prev.1 (Fin.last n)
      else prev.1 ⟨n + 1 - p.m, by have := p.hm_ge; omega⟩
    let k' := tdErcsTangentSlope p.μ refPt.1 refPt.2
    let kNext := tdErcsReflectSlope prev.2 k'
    (pts, kNext)

/-- The `n`-th point `(xₙ, yₙ)` of the coupled TD-ERCS chaotic orbit (`main.tex:303-334`). -/
noncomputable def tdErcsOrbit (p : TdErcsParams) (n : ℕ) : ℝ × ℝ :=
  (tdErcsHistory p n).1 (Fin.last n)

/-- Every recorded point in `tdErcsHistory p n` lies on the ellipse `μ² x² + y² = μ²`. -/
private theorem tdErcsHistory_on_ellipse (p : TdErcsParams) :
    ∀ (n : ℕ) (i : Fin (n + 1)),
      p.μ ^ 2 * ((tdErcsHistory p n).1 i).1 ^ 2 + ((tdErcsHistory p n).1 i).2 ^ 2 = p.μ ^ 2
  | 0, _ => tdErcsY0_on_ellipse p.μ p.x0 p.hx0_ge p.hx0_le
  | n + 1, i => by
    have ih := tdErcsHistory_on_ellipse p n
    let ptNext := tdErcsStep p.μ (tdErcsHistory p n).2 ((tdErcsHistory p n).1 (Fin.last n))
    change p.μ ^ 2 * (Fin.snoc (α := fun _ => ℝ × ℝ) (tdErcsHistory p n).1 ptNext i).1 ^ 2 +
      (Fin.snoc (α := fun _ => ℝ × ℝ) (tdErcsHistory p n).1 ptNext i).2 ^ 2 = p.μ ^ 2
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      rw [tdErcsStep_ellipse_invariant p.hμ_pos.ne']
      exact ih (Fin.last n)
    · intro j
      simp only [Fin.snoc_castSucc]
      exact ih j

/-- Every point `(xₙ, yₙ)` of the coupled TD-ERCS orbit lies on the ellipse
`μ² xₙ² + yₙ² = μ²` and satisfies `|xₙ| ≤ 1` and `|yₙ| ≤ μ`. -/
theorem tdErcsOrbit_on_ellipse (p : TdErcsParams) (n : ℕ) :
    p.μ ^ 2 * (tdErcsOrbit p n).1 ^ 2 + (tdErcsOrbit p n).2 ^ 2 = p.μ ^ 2 ∧
      |(tdErcsOrbit p n).1| ≤ 1 ∧ |(tdErcsOrbit p n).2| ≤ p.μ := by
  have hon := tdErcsHistory_on_ellipse p n (Fin.last n)
  exact ⟨hon, ellipse_point_bounds p.hμ_pos hon⟩

/-! ### 2. Intertwining Chaotic Map (`main.tex:346-356`, Eq. (2)) -/

/-- Parameter record for the 3D Intertwining chaotic map (`main.tex:356`):
`0 ≤ λ ≤ 3.999`, `|A₁| > 33.5`, `|A₂| > 37.9`, `|A₃| > 35.7`. -/
@[ext]
structure IntertwiningParams where
  /-- Coupling parameter `λ ∈ [0, 3.999]`. -/
  lam : ℝ
  /-- First amplitude parameter `|A₁| > 33.5`. -/
  A1 : ℝ
  /-- Second amplitude parameter `|A₂| > 37.9`. -/
  A2 : ℝ
  /-- Third amplitude parameter `|A₃| > 35.7`. -/
  A3 : ℝ
  /-- Nonnegativity of `λ`. -/
  hlam_nonneg : 0 ≤ lam
  /-- Upper bound `λ ≤ 3.999`. -/
  hlam_le : lam ≤ 3.999
  /-- Magnitude bound `33.5 < |A₁|`. -/
  hA1 : 33.5 < |A1|
  /-- Magnitude bound `37.9 < |A₂|`. -/
  hA2 : 37.9 < |A2|
  /-- Magnitude bound `35.7 < |A₃|`. -/
  hA3 : 35.7 < |A3|

/-- One iteration of the 3D Intertwining map (Eq. (2), `main.tex:349-355`), using canonical
fractional part `Int.fract` for `mod 1`. -/
noncomputable def intertwiningStep (p : IntertwiningParams) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x' := Int.fract (p.lam * p.A1 * s.2.1 * (1 - s.1) + s.2.2)
  let y' := Int.fract ((p.lam * p.A2 * s.2.1 + s.2.2) / (1 + x' ^ 2))
  let z' := Int.fract (p.lam * (x' + y' + p.A3) * Real.sin s.2.2)
  (x', y', z')

/-- Every coordinate of an Intertwining map iterate lies in `[0, 1)`. -/
theorem intertwiningStep_mem_Ico (p : IntertwiningParams) (s : ℝ × ℝ × ℝ) :
    (intertwiningStep p s).1 ∈ Set.Ico (0 : ℝ) 1 ∧
      (intertwiningStep p s).2.1 ∈ Set.Ico (0 : ℝ) 1 ∧
      (intertwiningStep p s).2.2 ∈ Set.Ico (0 : ℝ) 1 := by
  unfold intertwiningStep
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- Boundary witness for `main.tex:356`: although the paper writes `Xₙ, Yₙ, Zₙ ∈ (0, 1)` with
`0 ≤ λ ≤ 3.999`, valid parameters with `λ = 0` and an interior seed `(1/2, 1/2, 1/2) ∈ (0, 1)³`
produce `Z₁ = 0 ∉ (0, 1)`. -/
theorem intertwiningStep_zero_hit_witness :
    ∃ (p : IntertwiningParams) (s : ℝ × ℝ × ℝ),
      s.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ s.2.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ s.2.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        (intertwiningStep p s).2.2 = 0 := by
  refine ⟨⟨0, 34, 38, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    (1 / 2, 1 / 2, 1 / 2), ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · unfold intertwiningStep
    simp

/-- Byte-scaling map from Steps 5 and 9 (`main.tex:724, 732`): scale a real chaotic output by
`10¹⁴` and reduce modulo `256` to an 8-bit grayscale pixel value in `0..255`. -/
noncomputable def scaleChaoticToByte (x : ℝ) : BitVec 8 :=
  BitVec.ofNat 8 (Int.floor (x * (10 : ℝ) ^ 14)).toNat

/-- Every scaled chaotic byte has natural value strictly below `256`. -/
theorem scaleChaoticToByte_toNat_lt (x : ℝ) : (scaleChaoticToByte x).toNat < 256 :=
  (scaleChaoticToByte x).isLt

/-! ### 3. Chirikov Map (`main.tex:358-364`, Eqs. (3)–(4)) -/

/-- Real modulo-`N` reduction `x mod N := N · fract (x / N)` mapping `ℝ` into `[0, N)` for
`N > 0`. -/
noncomputable def realMod (N x : ℝ) : ℝ :=
  N * Int.fract (x / N)

/-- `realMod N x` is nonnegative whenever `0 < N`. -/
theorem realMod_nonneg {N : ℝ} (hN : 0 < N) (x : ℝ) : 0 ≤ realMod N x :=
  mul_nonneg hN.le (Int.fract_nonneg _)

/-- `realMod N x < N` whenever `0 < N`. -/
theorem realMod_lt {N : ℝ} (hN : 0 < N) (x : ℝ) : realMod N x < N := by
  unfold realMod
  nlinarith [Int.fract_lt_one (x / N)]

/-- `realMod N x ∈ [0, N)` whenever `0 < N`. -/
theorem realMod_mem_Ico {N : ℝ} (hN : 0 < N) (x : ℝ) : realMod N x ∈ Set.Ico 0 N :=
  ⟨realMod_nonneg hN x, realMod_lt hN x⟩

/-- `realMod N` fixes every `x ∈ [0, N)`. -/
theorem realMod_eq_self {N x : ℝ} (hN : 0 < N) (hx0 : 0 ≤ x) (hxN : x < N) :
    realMod N x = x := by
  unfold realMod
  have h0 : 0 ≤ x / N := div_nonneg hx0 hN.le
  have h1 : x / N < 1 := (div_lt_one hN).mpr hxN
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩, mul_div_cancel₀ x hN.ne']

/-- Shifting by an integer multiple of `N` does not change `realMod N`. -/
theorem realMod_add_int_mul {N : ℝ} (hN : 0 < N) (x : ℝ) (k : ℤ) :
    realMod N (x + k * N) = realMod N x := by
  unfold realMod
  have hdiv : (x + k * N) / N = x / N + (k : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ _ hN.ne']
  rw [hdiv, Int.fract_add_intCast]

/-- `realMod N x` differs from `x` by an integer multiple of `N`. -/
theorem realMod_eq_sub_int_mul {N : ℝ} (hN : 0 < N) (x : ℝ) :
    ∃ k : ℤ, realMod N x = x - k * N := by
  refine ⟨⌊x / N⌋, ?_⟩
  unfold realMod
  rw [Int.fract, mul_sub, mul_div_cancel₀ x hN.ne', mul_comm]

/-- Adding inside `realMod N` respects an inner `realMod N` on the left. -/
theorem realMod_add_left {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    realMod N (realMod N x + y) = realMod N (x + y) := by
  obtain ⟨k, hk⟩ := realMod_eq_sub_int_mul hN x
  rw [hk]
  have hrew : x - k * N + y = (x + y) + (-k : ℤ) * N := by push_cast; ring
  rw [hrew, realMod_add_int_mul hN]

/-- Subtracting inside `realMod N` respects an inner `realMod N` on the left. -/
theorem realMod_sub_left {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    realMod N (realMod N x - y) = realMod N (x - y) := by
  simpa only [sub_eq_add_neg] using realMod_add_left hN x (-y)

/-- Subtracting inside `realMod N` respects an inner `realMod N` on the right. -/
theorem realMod_sub_right {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    realMod N (x - realMod N y) = realMod N (x - y) := by
  obtain ⟨k, hk⟩ := realMod_eq_sub_int_mul hN y
  rw [hk]
  have hrew : x - (y - k * N) = (x - y) + (k : ℤ) * N := by ring
  rw [hrew, realMod_add_int_mul hN]

/-- Chirikov map exactly as printed in Eqs. (3)–(4) (`main.tex:360-364`):
`Aₙ₊₁ = (Aₙ + Bₙ) mod N` and `Bₙ₊₁ = (Aₙ + η sin (2 π Aₙ / N)) mod N`. -/
noncomputable def chirikovPaperStep (N η : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (realMod N (s.1 + s.2), realMod N (s.1 + η * Real.sin (2 * Real.pi * s.1 / N)))

/-- Every iterate of `chirikovPaperStep` lies in `[0, N) × [0, N)` for `N > 0`. -/
theorem chirikovPaperStep_mem_Ico {N : ℝ} (hN : 0 < N) (η : ℝ) (s : ℝ × ℝ) :
    (chirikovPaperStep N η s).1 ∈ Set.Ico 0 N ∧ (chirikovPaperStep N η s).2 ∈ Set.Ico 0 N :=
  ⟨realMod_mem_Ico hN _, realMod_mem_Ico hN _⟩

/-- `chirikovPaperStep` is `N`-periodic in both coordinates. -/
theorem chirikovPaperStep_periodic {N : ℝ} (hN : 0 < N) (η : ℝ) (s : ℝ × ℝ) (k l : ℤ) :
    chirikovPaperStep N η (s.1 + k * N, s.2 + l * N) = chirikovPaperStep N η s := by
  unfold chirikovPaperStep
  ext
  · dsimp only
    have h1 : s.1 + k * N + (s.2 + l * N) = (s.1 + s.2) + ((k + l : ℤ) : ℝ) * N := by
      push_cast; ring
    rw [h1, realMod_add_int_mul hN]
  · dsimp only
    have harg : 2 * Real.pi * (s.1 + k * N) / N =
        2 * Real.pi * s.1 / N + (k : ℤ) * (2 * Real.pi) := by
      field_simp [hN.ne']
    rw [harg, Real.sin_add_int_mul_two_pi]
    have h2 : s.1 + k * N + η * Real.sin (2 * Real.pi * s.1 / N) =
        (s.1 + η * Real.sin (2 * Real.pi * s.1 / N)) + k * N := by ring
    rw [h2, realMod_add_int_mul hN]

/-- Non-injectivity witness for the printed Eq. (3)–(4) Chirikov formula (`main.tex:361-362`):
for any `N > 0`, there exist `η > 0` (namely `η = 3 N / 4`) and two distinct points
`(0, 3 N / 4)` and `(3 N / 4, 0)` in `[0, N) × [0, N)` with the same image under
`chirikovPaperStep N η`. -/
theorem chirikovPaperStep_not_injective_on_Ico {N : ℝ} (hN : 0 < N) :
    ∃ η > 0, ∃ s₁ s₂ : ℝ × ℝ,
      s₁.1 ∈ Set.Ico 0 N ∧ s₁.2 ∈ Set.Ico 0 N ∧
      s₂.1 ∈ Set.Ico 0 N ∧ s₂.2 ∈ Set.Ico 0 N ∧
      s₁ ≠ s₂ ∧ chirikovPaperStep N η s₁ = chirikovPaperStep N η s₂ := by
  refine ⟨3 * N / 4, by linarith, (0, 3 * N / 4), (3 * N / 4, 0),
    ⟨le_rfl, hN⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨le_rfl, hN⟩, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    linarith
  · unfold chirikovPaperStep
    ext
    · simp only [zero_add, add_zero]
    · dsimp only
      have harg0 : 2 * Real.pi * 0 / N = 0 := by ring
      have harg3 : 2 * Real.pi * (3 * N / 4) / N = 3 * Real.pi / 2 := by
        field_simp [hN.ne']
        ring
      have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
      rw [harg0, harg3, Real.sin_zero, hsin3]
      have hzero : 3 * N / 4 + 3 * N / 4 * -1 = 0 := by ring
      rw [mul_zero, add_zero, hzero]

/-- Classical area-preserving Chirikov standard map on `[0, N) × [0, N)`:
`A' = (A + B) mod N` and `B' = (B + η sin (2 π A' / N)) mod N`. -/
noncomputable def chirikovStandardStep (N η : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let a' := realMod N (s.1 + s.2)
  (a', realMod N (s.2 + η * Real.sin (2 * Real.pi * a' / N)))

/-- Explicit inverse of the classical Chirikov standard map on `[0, N) × [0, N)`. -/
noncomputable def chirikovStandardInv (N η : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let b := realMod N (s.2 - η * Real.sin (2 * Real.pi * s.1 / N))
  (realMod N (s.1 - b), b)

/-- Left invertibility of the classical Chirikov standard map on `[0, N) × [0, N)` for all
`N > 0` and all `η ∈ ℝ`. -/
theorem chirikovStandardStep_leftInv {N : ℝ} (hN : 0 < N) (η : ℝ) {s : ℝ × ℝ}
    (hs1 : s.1 ∈ Set.Ico 0 N) (hs2 : s.2 ∈ Set.Ico 0 N) :
    chirikovStandardInv N η (chirikovStandardStep N η s) = s := by
  unfold chirikovStandardInv chirikovStandardStep
  have hb : realMod N (realMod N (s.2 + η * Real.sin (2 * Real.pi * realMod N (s.1 + s.2) / N)) -
      η * Real.sin (2 * Real.pi * realMod N (s.1 + s.2) / N)) = s.2 := by
    rw [realMod_sub_left hN, add_sub_cancel_right, realMod_eq_self hN hs2.1 hs2.2]
  ext
  · dsimp only
    rw [hb, realMod_sub_left hN, add_sub_cancel_right, realMod_eq_self hN hs1.1 hs1.2]
  · exact hb

/-- Right invertibility of the classical Chirikov standard map on `[0, N) × [0, N)` for all
`N > 0` and all `η ∈ ℝ`. -/
theorem chirikovStandardStep_rightInv {N : ℝ} (hN : 0 < N) (η : ℝ) {s : ℝ × ℝ}
    (hs1 : s.1 ∈ Set.Ico 0 N) (hs2 : s.2 ∈ Set.Ico 0 N) :
    chirikovStandardStep N η (chirikovStandardInv N η s) = s := by
  unfold chirikovStandardStep chirikovStandardInv
  set b := realMod N (s.2 - η * Real.sin (2 * Real.pi * s.1 / N))
  have ha : realMod N (realMod N (s.1 - b) + b) = s.1 := by
    rw [realMod_add_left hN, sub_add_cancel, realMod_eq_self hN hs1.1 hs1.2]
  ext
  · exact ha
  · dsimp only
    rw [ha]
    change realMod N (realMod N (s.2 - η * Real.sin (2 * Real.pi * s.1 / N)) +
      η * Real.sin (2 * Real.pi * s.1 / N)) = s.2
    rw [realMod_add_left hN, sub_add_cancel, realMod_eq_self hN hs2.1 hs2.2]

/-! ### 4. Nonlinear Chaotic Algorithm (NCA) Map (`main.tex:366-388`, Eq. (5)) -/

/-- Valid seed-parameter regimes for the NCA chaotic map (`main.tex:373-387`):
- Regime 1: `χ ∈ (0, 1.4]` and `ξ ∈ [5, 43]`
- Regime 2: `χ ∈ (1.4, 1.5]` and `ξ ∈ [9, 38]`
- Regime 3: `χ ∈ (1.5, 1.57]` and `ξ ∈ [3, 15]` -/
def NcaValidParams (χ ξ : ℝ) : Prop :=
  (0 < χ ∧ χ ≤ 1.4 ∧ 5 ≤ ξ ∧ ξ ≤ 43) ∨
    (1.4 < χ ∧ χ ≤ 1.5 ∧ 9 ≤ ξ ∧ ξ ≤ 38) ∨
    (1.5 < χ ∧ χ ≤ 1.57 ∧ 3 ≤ ξ ∧ ξ ≤ 15)

/-- One iteration of the Nonlinear Chaotic Algorithm (NCA) map (Eq. (5), `main.tex:368-370`):
`Cₙ₊₁ = (1 - ξ⁻⁴) · cot(χ / (1 + ξ)) · (1 + 1 / ξ)^ξ · tan(χ Cₙ) · (1 - Cₙ)^ξ`. -/
noncomputable def ncaStep (χ ξ c : ℝ) : ℝ :=
  (1 - ξ ^ (-4 : ℤ)) * (Real.tan (χ / (1 + ξ)))⁻¹ * (1 + 1 / ξ) ^ ξ *
    Real.tan (χ * c) * (1 - c) ^ ξ

/-- Every valid `(χ, ξ)` in the three NCA regimes satisfies `0 < χ < π / 2` and `3 ≤ ξ`. -/
theorem ncaValidParams_bounds {χ ξ : ℝ} (h : NcaValidParams χ ξ) :
    0 < χ ∧ χ < Real.pi / 2 ∧ 3 ≤ ξ := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity and well-definedness of the NCA map on `c ∈ (0, 1)` across all three
seed-parameter regimes of Eq. (5) (`main.tex:368-387`). -/
theorem ncaStep_pos {χ ξ c : ℝ} (h : NcaValidParams χ ξ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ncaStep χ ξ c := by
  obtain ⟨hχ0, hχpi, hξ3⟩ := ncaValidParams_bounds h
  have hξ_pos : 0 < ξ := by linarith
  have h1 : 0 < 1 - ξ ^ (-4 : ℤ) := by
    have hpow : (1 : ℝ) < ξ ^ (4 : ℕ) := one_lt_pow₀ (by linarith) (by decide)
    have hinv : ξ ^ (-4 : ℤ) < 1 := by
      rw [zpow_neg]
      exact inv_lt_one_of_one_lt₀ hpow
    linarith
  have h2 : 0 < (Real.tan (χ / (1 + ξ)))⁻¹ := by
    refine inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two ?_ ?_)
    · exact div_pos hχ0 (by linarith)
    · have hlt : χ / (1 + ξ) < χ := div_lt_self hχ0 (by linarith)
      linarith
  have h3 : 0 < (1 + 1 / ξ) ^ ξ :=
    Real.rpow_pos_of_pos (by positivity) ξ
  have h4 : 0 < Real.tan (χ * c) := by
    refine Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos hχ0 hc.1) ?_
    have hlt : χ * c < χ := mul_lt_of_lt_one_right hχ0 hc.2
    linarith
  have h5 : 0 < (1 - c) ^ ξ :=
    Real.rpow_pos_of_pos (by linarith [hc.2]) ξ
  unfold ncaStep
  positivity

/-- The NCA map vanishes at the left endpoint `c = 0`. -/
@[simp]
theorem ncaStep_zero (χ ξ : ℝ) : ncaStep χ ξ 0 = 0 := by
  unfold ncaStep
  simp

/-- The NCA map vanishes at the right endpoint `c = 1` whenever `0 < ξ`. -/
theorem ncaStep_one (χ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : ncaStep χ ξ 1 = 0 := by
  unfold ncaStep
  rw [sub_self, Real.zero_rpow hξ.ne', mul_zero]

/-- Unconditional non-vacuity witness jointly inhabiting the parameter domains of all four
chaotic maps in Section 3.1 (`TdErcsParams`, `IntertwiningParams`, `Chirikov`, `NcaValidParams`).
-/
theorem chaoticMaps_nonvacuity :
    Nonempty TdErcsParams ∧ Nonempty IntertwiningParams ∧
      ∃ χ ξ c : ℝ, NcaValidParams χ ξ ∧ c ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ncaStep χ ξ c := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hnca : NcaValidParams 1 5 := Or.inl ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hc : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨⟨1 / 2, 1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by linarith, le_rfl⟩⟩,
    ⟨⟨2, 34, 38, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩,
    1, 5, 1 / 2, hnca, hc, ncaStep_pos hnca hc⟩

end Papers.arxiv_2211_03662
