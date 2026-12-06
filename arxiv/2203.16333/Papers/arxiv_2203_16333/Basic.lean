module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On some nested floor functions
   and their jump discontinuities", arXiv:2203.16333 (v1), https://arxiv.org/abs/2203.16333.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightLim

/-!
# Nested Floor Functions and Left-Hand Limits

Formalization of Sections 1, 2, and 4 of Luca Onnis,
*"On some nested floor functions and their jump discontinuities"* (`arXiv:2203.16333v1`).

## Main declarations

- `Papers.arxiv_2203_16333.nestedFloor`: the $n$-fold nested floor function
  $f_n(x) = \lfloor x \lfloor x \cdots \lfloor x \rfloor \cdots \rfloor \rfloor$ ($n \ge 1$,
  with $f_0(x) = 1$).
- `Papers.arxiv_2203_16333.nestedFloorReal`: real-valued coercion of `nestedFloor`.
- `Papers.arxiv_2203_16333.nestedPowFloor`: the $m$-power $n$-fold nested floor function
  $f_{n,m}(x) = \lfloor x^m \lfloor x^m \cdots \lfloor x^m \rfloor \cdots \rfloor \rfloor$.
- `Papers.arxiv_2203_16333.discontSet`: the set $P(f_n)$ of discontinuity points of $f_n$
  in $[1, \infty)$.
- `Papers.arxiv_2203_16333.discontSetIco`: the restricted discontinuity set
  $P(a, b, f_n) = P(f_n) \cap [a, b)$.
- `Papers.arxiv_2203_16333.jump` and `Papers.arxiv_2203_16333.jumpLength`: signed jump and
  jump length at a point via one-sided limits.
- `Papers.arxiv_2203_16333.tendsto_nestedFloor_two_nhdsLT_three`: Example `ex1`, showing
  $\lim_{x \to 3^-} f_2(x) = 5$.
- `Papers.arxiv_2203_16333.divisibility_aux`: Section 2 Lemma showing $(k - 1)$ divides
  $(k - 2)k^{n+1} + 1$ and $k^{n+2} - 2k^{n+1} + 1$, so $n_1, n_2 \in \mathbb{Z}^+$.
- `Papers.arxiv_2203_16333.tendsto_nestedFloor_nhdsLT_nat`: Theorem `t1`, establishing
  $\lim_{x \to k^-} f_n(x) = \frac{1}{k-1}[(k-2)k^n + 1]$ for $k \ge 2$ and $n \ge 1$.
- `Papers.arxiv_2203_16333.tendsto_nestedPowFloor_nhdsLT_nat`: Section 4 generalization to
  $x^m$ for $k \ge 2$, $n \ge 1$, and $m \ge 1$.

## Source correspondence

- `main.tex` lines 50–65, 189–232: definitions of $f_n$, $P(f_n)$, $P(a, b, f_n)$, and $J(c, f_n)$.
- `main.tex` lines 66–95: `tendsto_nestedFloor_two_nhdsLT_three`.
- `main.tex` lines 98–169: `nestedFloor_eq_on_Ioo_left` and
  `tendsto_nestedFloor_nhdsLT_nat`.
- `main.tex` lines 170–187 (Lemma): `divisibility_aux`.
- `main.tex` lines 593–603 (Section 4): `tendsto_nestedPowFloor_nhdsLT_nat` and
  `tendsto_nestedPowFloor_example`.

## Formalization Notes

None for the statements formalized in this module (Theorem `t1` and Section 4 assume
$k \in \mathbb{Z}^+ \setminus \{1\}$). See `README.md#formalization-notes` for boundary
cases at $k = 1$ in Section 3.
-/

public section

namespace Papers.arxiv_2203_16333

open Filter Topology

/-! ### Core definitions -/

/-- The $n$-fold nested floor function
$f_n(x) = \lfloor x \lfloor x \cdots \lfloor x \rfloor \cdots \rfloor \rfloor$
for $n \ge 1$, with base value $f_0(x) = 1$ so that
$f_{n+1}(x) = \lfloor x \cdot f_n(x) \rfloor$ holds for every $n \in \mathbb{N}$. -/
@[nolint defsWithUnderscore]
noncomputable def nestedFloor : ℕ → ℝ → ℤ
  | 0, _ => 1
  | n + 1, x => ⌊x * (nestedFloor n x : ℝ)⌋

/-- Real-valued coercion $x \mapsto (f_n(x) : \mathbb{R})$ of the $n$-fold nested floor
function. -/
@[nolint defsWithUnderscore]
noncomputable def nestedFloorReal (n : ℕ) (x : ℝ) : ℝ :=
  (nestedFloor n x : ℝ)

/-- The $m$-power $n$-fold nested floor function
$f_{n,m}(x) = \lfloor x^m \lfloor x^m \cdots \lfloor x^m \rfloor \cdots \rfloor \rfloor$
for $n \ge 1$, with base value $f_{0,m}(x) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def nestedPowFloor (m : ℕ) : ℕ → ℝ → ℤ
  | 0, _ => 1
  | n + 1, x => ⌊x ^ m * (nestedPowFloor m n x : ℝ)⌋

/-- Real-valued coercion of the $m$-power $n$-fold nested floor function. -/
@[nolint defsWithUnderscore]
noncomputable def nestedPowFloorReal (m n : ℕ) (x : ℝ) : ℝ :=
  (nestedPowFloor m n x : ℝ)

/-- The set $P(f_n)$ of discontinuity points of $f_n$ over the domain $x \ge 1$. -/
@[nolint defsWithUnderscore]
def discontSet (n : ℕ) : Set ℝ :=
  {x : ℝ | 1 ≤ x ∧ ¬ ContinuousAt (nestedFloorReal n) x}

/-- The set $P(a, b, f_n) = P(f_n) \cap [a, b)$ of discontinuity points of $f_n$ in $[a, b)$
over the domain $x \ge 1$. -/
@[nolint defsWithUnderscore]
def discontSetIco (a b : ℝ) (n : ℕ) : Set ℝ :=
  discontSet n ∩ Set.Ico a b

/-- The signed jump $J(c, f) = \lim_{x \to c^+} f(x) - \lim_{x \to c^-} f(x)$ of a function
$f : \mathbb{R} \to \mathbb{R}$ at $c$. -/
@[nolint defsWithUnderscore]
noncomputable def jump (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  limUnder (𝓝[>] c) f - limUnder (𝓝[<] c) f

/-- The jump length $|J(c, f)| = |\lim_{x \to c^+} f(x) - \lim_{x \to c^-} f(x)|$ at $c$. -/
@[nolint defsWithUnderscore]
noncomputable def jumpLength (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  |jump f c|

/-! ### Basic unfolding and API lemmas -/

theorem nestedFloor_zero_def (x : ℝ) : nestedFloor 0 x = 1 := by rfl

theorem nestedFloor_succ_def (n : ℕ) (x : ℝ) :
    nestedFloor (n + 1) x = ⌊x * (nestedFloor n x : ℝ)⌋ := by rfl

@[simp]
theorem nestedFloor_zero (x : ℝ) : nestedFloor 0 x = 1 :=
  nestedFloor_zero_def x

@[simp]
theorem nestedFloor_succ (n : ℕ) (x : ℝ) :
    nestedFloor (n + 1) x = ⌊x * (nestedFloor n x : ℝ)⌋ :=
  nestedFloor_succ_def n x

theorem nestedFloor_one (x : ℝ) : nestedFloor 1 x = ⌊x⌋ := by
  simp [nestedFloor_succ]

theorem nestedFloorReal_def (n : ℕ) (x : ℝ) : nestedFloorReal n x = (nestedFloor n x : ℝ) := by rfl

@[simp]
theorem nestedFloorReal_zero (x : ℝ) : nestedFloorReal 0 x = 1 := by
  simp [nestedFloorReal_def]

theorem nestedFloorReal_one (x : ℝ) : nestedFloorReal 1 x = (⌊x⌋ : ℝ) := by
  simp [nestedFloorReal_def]

@[simp]
theorem nestedFloorReal_succ (n : ℕ) (x : ℝ) :
    nestedFloorReal (n + 1) x = (⌊x * nestedFloorReal n x⌋ : ℝ) := by
  simp [nestedFloorReal_def, nestedFloor_succ]

theorem nestedPowFloor_zero (m : ℕ) (x : ℝ) : nestedPowFloor m 0 x = 1 := by rfl

@[simp]
theorem nestedPowFloor_succ (m n : ℕ) (x : ℝ) :
    nestedPowFloor m (n + 1) x = ⌊x ^ m * (nestedPowFloor m n x : ℝ)⌋ := by rfl

theorem nestedPowFloorReal_def (m n : ℕ) (x : ℝ) :
    nestedPowFloorReal m n x = (nestedPowFloor m n x : ℝ) := by rfl

@[simp]
theorem nestedPowFloor_eq_nestedFloor_pow (m n : ℕ) (x : ℝ) :
    nestedPowFloor m n x = nestedFloor n (x ^ m) := by
  induction n with
  | zero => simp [nestedPowFloor_zero]
  | succ n ih => simp [ih]

@[simp]
theorem nestedPowFloorReal_eq_nestedFloorReal_pow (m n : ℕ) (x : ℝ) :
    nestedPowFloorReal m n x = nestedFloorReal n (x ^ m) := by
  simp [nestedPowFloorReal_def, nestedFloorReal_def]

theorem mem_discontSet_iff {n : ℕ} {x : ℝ} :
    x ∈ discontSet n ↔ 1 ≤ x ∧ ¬ ContinuousAt (nestedFloorReal n) x := by rfl

theorem mem_discontSetIco_iff {a b : ℝ} {n : ℕ} {x : ℝ} :
    x ∈ discontSetIco a b n ↔ x ∈ discontSet n ∧ a ≤ x ∧ x < b := by rfl

theorem discontSetIco_eq_inter (a b : ℝ) (n : ℕ) :
    discontSetIco a b n = discontSet n ∩ Set.Ico a b := by rfl

/-- Compute `jump` from explicit left-hand and right-hand limits. -/
theorem jump_eq_of_tendsto {f : ℝ → ℝ} {c L₁ L₂ : ℝ}
    (h₁ : Tendsto f (𝓝[<] c) (nhds L₁))
    (h₂ : Tendsto f (𝓝[>] c) (nhds L₂)) :
    jump f c = L₂ - L₁ := by
  simp [jump, h₁.limUnder_eq, h₂.limUnder_eq]

/-- Compute `jumpLength` from explicit left-hand and right-hand limits. -/
theorem jumpLength_eq_of_tendsto {f : ℝ → ℝ} {c L₁ L₂ : ℝ}
    (h₁ : Tendsto f (𝓝[<] c) (nhds L₁))
    (h₂ : Tendsto f (𝓝[>] c) (nhds L₂)) :
    jumpLength f c = |L₂ - L₁| := by
  simp [jumpLength, jump_eq_of_tendsto h₁ h₂]

/-- A point `c ≥ 1` where the left and right limits of `nestedFloorReal n` exist and differ
belongs to `discontSet n`. -/
theorem mem_discontSet_of_tendsto_ne {n : ℕ} {c L₁ L₂ : ℝ} (hc : 1 ≤ c)
    (h₁ : Tendsto (nestedFloorReal n) (𝓝[<] c) (nhds L₁))
    (h₂ : Tendsto (nestedFloorReal n) (𝓝[>] c) (nhds L₂))
    (hne : L₁ ≠ L₂) :
    c ∈ discontSet n := by
  refine ⟨hc, fun hcont => hne ?_⟩
  have h₁' : Tendsto (nestedFloorReal n) (𝓝[<] c) (nhds (nestedFloorReal n c)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h₂' : Tendsto (nestedFloorReal n) (𝓝[>] c) (nhds (nestedFloorReal n c)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_nhds_unique h₁ h₁').trans (tendsto_nhds_unique h₂ h₂').symm

/-- If `nestedFloor n` is constant on an open interval `(a, b)` containing `c`, then `c` is not
a discontinuity point of `nestedFloorReal n`. -/
theorem not_mem_discontSet_of_const_on_Ioo {n : ℕ} {a b c : ℝ} {z : ℤ}
    (hc : c ∈ Set.Ioo a b) (hconst : ∀ x ∈ Set.Ioo a b, nestedFloor n x = z) :
    c ∉ discontSet n := by
  rintro ⟨_, hnotcont⟩
  apply hnotcont
  have heq : nestedFloorReal n =ᶠ[nhds c] fun _ => (z : ℝ) := by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    simp [nestedFloorReal_def, hconst x hx]
  exact continuousAt_const.congr heq.symm

/-- Monotonicity and nonnegativity of `nestedFloor n` on `[0, ∞)`. -/
theorem nestedFloor_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ nestedFloor n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [nestedFloor_succ]
    exact Int.floor_nonneg.mpr (mul_nonneg hx (Int.cast_nonneg ih))

/-- `nestedFloor n` is monotone increasing on `[0, ∞)`. -/
theorem nestedFloor_mono_on_nonneg (n : ℕ) : MonotoneOn (nestedFloor n) (Set.Ici 0) := by
  intro x hx y hy hxy
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [nestedFloor_succ]
    apply Int.floor_mono
    have hfx_nonneg : (0 : ℝ) ≤ (nestedFloor n x : ℝ) :=
      Int.cast_nonneg (nestedFloor_nonneg hx)
    have hfx_le : (nestedFloor n x : ℝ) ≤ (nestedFloor n y : ℝ) :=
      Int.cast_le.mpr ih
    exact mul_le_mul hxy hfx_le hfx_nonneg hy

/-- On `(0, 1)`, `nestedFloor n x = 0` for every `n ≥ 1`. -/
theorem nestedFloor_eq_zero_of_Ioo_zero_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    nestedFloor n x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    simp only [nestedFloor_one]
    exact Int.floor_eq_zero_iff.mpr ⟨hx.1.le, hx.2⟩
  | succ m ih =>
    have hprev : nestedFloor (m + 1) x = 0 := ih (Nat.succ_pos m)
    rw [nestedFloor_succ, hprev, Int.cast_zero, mul_zero, Int.floor_zero]

/-- On `[1, 2)`, `nestedFloor n x = 1` for every `n : ℕ`. -/
theorem nestedFloor_eq_one_of_Ico_one_two (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 1 2) :
    nestedFloor n x = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [nestedFloor_succ, ih, Int.cast_one, mul_one]
    exact Int.floor_eq_iff.mpr ⟨by norm_num; exact hx.1, by norm_num; exact hx.2⟩

/-! ### Section 1.2: Example `ex1` -/

/-- Example `ex1` (`main.tex` lines 66–95):
$\lim_{x \to 3^-} \lfloor x \lfloor x \rfloor \rfloor = 5$. -/
theorem tendsto_nestedFloor_two_nhdsLT_three :
    Tendsto (nestedFloorReal 2) (𝓝[<] 3) (nhds 5) := by
  have hev : ∀ᶠ x in 𝓝[<] (3 : ℝ), nestedFloorReal 2 x = 5 := by
    filter_upwards [Ioo_mem_nhdsLT (show (5 / 2 : ℝ) < 3 by norm_num)] with x hx
    have h1 : ⌊x⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    have h2 : ⌊x * 2⌋ = 5 :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    simp [nestedFloorReal_def, h1, h2]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-! ### Section 2: Lemma and Theorem `t1` -/

private lemma nat_dvd_branch_num (k n : ℕ) (hk : 2 ≤ k) :
    (k - 1) ∣ ((k - 2) * k ^ n + 1) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    have : k - 2 + 1 = k - 1 := by omega
    rw [this]
  | succ n ih =>
    have h1 : 1 ≤ k := by omega
    have hle : k - 1 ≤ k * ((k - 2) * k ^ n + 1) := by
      have : 1 ≤ (k - 2) * k ^ n + 1 := Nat.succ_pos _
      calc k - 1 ≤ k * 1 := by omega
        _ ≤ k * ((k - 2) * k ^ n + 1) := Nat.mul_le_mul_left k this
    have hdecomp : (k - 2) * k ^ (n + 1) + 1 = k * ((k - 2) * k ^ n + 1) - (k - 1) := by
      zify [hk, h1, hle]
      ring
    rw [hdecomp]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right ih k) (dvd_refl _)

/-- Section 2 Lemma (`main.tex` lines 170–187): for every integer $k \ge 2$ and $n \ge 1$,
$k - 1$ divides $(k - 2)k^{n+1} + 1 = k^{n+2} - 2k^{n+1} + 1$, and the quotients
$n_1 = \frac{(k-2)k^{n+1}+1}{k-1}$ and $n_2 = \frac{(k-2)k^{n+1}+k}{k-1}$ are positive integers
with $n_2 - n_1 = 1$. -/
theorem divisibility_aux {k n : ℕ} (hk : 2 ≤ k) (_hn : 1 ≤ n) :
    (k - 1) ∣ ((k - 2) * k ^ (n + 1) + 1) ∧
    (k - 1) ∣ ((k ^ (n + 2) + 1) - 2 * k ^ (n + 1)) ∧
    1 ≤ ((k - 2) * k ^ (n + 1) + 1) / (k - 1) ∧
    ((k - 2) * k ^ (n + 1) + k) / (k - 1) = ((k - 2) * k ^ (n + 1) + 1) / (k - 1) + 1 := by
  have hdvd1 : (k - 1) ∣ ((k - 2) * k ^ (n + 1) + 1) := nat_dvd_branch_num k (n + 1) hk
  have hle_pow : 2 * k ^ (n + 1) ≤ k ^ (n + 2) + 1 := by
    have : 2 * k ^ (n + 1) ≤ k * k ^ (n + 1) := Nat.mul_le_mul_right _ hk
    have : k ^ (n + 2) = k * k ^ (n + 1) := by ring
    omega
  have heq : (k ^ (n + 2) + 1) - 2 * k ^ (n + 1) = (k - 2) * k ^ (n + 1) + 1 := by
    zify [hk, hle_pow]
    ring
  have hdvd2 : (k - 1) ∣ ((k ^ (n + 2) + 1) - 2 * k ^ (n + 1)) := by
    rw [heq]; exact hdvd1
  have hpos : 1 ≤ ((k - 2) * k ^ (n + 1) + 1) / (k - 1) := by
    apply Nat.div_pos _ (by omega)
    have hp : 1 ≤ k ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have hmul : (k - 2) * 1 ≤ (k - 2) * k ^ (n + 1) := Nat.mul_le_mul_left _ hp
    omega
  have hdiff : ((k - 2) * k ^ (n + 1) + k) / (k - 1) =
      ((k - 2) * k ^ (n + 1) + 1) / (k - 1) + 1 := by
    have : (k - 2) * k ^ (n + 1) + k = ((k - 2) * k ^ (n + 1) + 1) + (k - 1) := by omega
    rw [this, Nat.add_div_right _ (by omega)]
  exact ⟨hdvd1, hdvd2, hpos, hdiff⟩

private lemma branch_quotient_cast {k n : ℕ} (hk : 2 ≤ k) :
    ((((k - 2) * k ^ n + 1) / (k - 1) : ℕ) : ℝ) =
      (((k : ℝ) - 2) * (k : ℝ) ^ n + 1) / ((k : ℝ) - 1) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hdvd := nat_dvd_branch_num k n hk
  have hmul : (((k - 2) * k ^ n + 1) / (k - 1)) * (k - 1) = (k - 2) * k ^ n + 1 :=
    Nat.div_mul_cancel hdvd
  have hmul_real : ((((k - 2) * k ^ n + 1) / (k - 1) : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ)) =
      (((k - 2 : ℕ) : ℝ)) * (k : ℝ) ^ n + 1 := by
    exact_mod_cast hmul
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub hk] at hmul_real
  push_cast at hmul_real
  exact (eq_div_iff hk1_pos.ne').mpr hmul_real

/-- Constant value of `nestedFloor n` on `(k - δ_n, k)` from the proof of Theorem `t1`
(`main.tex` lines 105–108), where $\delta_n = \frac{k - 1}{(k - 2)k^{n-1} + 1}$. -/
theorem nestedFloor_eq_on_Ioo_left {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let δ : ℝ := ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ (n - 1) + 1)
    0 < δ ∧ ∀ x ∈ Set.Ioo ((k : ℝ) - δ) (k : ℝ),
      nestedFloor n x = (((k - 2) * k ^ n + 1) / (k - 1) : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero =>
    have hk_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk
      linarith
    have hδ : ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ (1 - 1) + 1) = 1 := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      have : ((k : ℝ) - 2) + 1 = (k : ℝ) - 1 := by ring
      rw [this, div_self hk_ne]
    refine ⟨by rw [hδ]; norm_num, fun x hx => ?_⟩
    rw [hδ] at hx
    have hquot : ((k - 2) * k ^ 1 + 1) / (k - 1) = k - 1 := by
      have hnum : (k - 2) * k ^ 1 + 1 = (k - 1) * (k - 1) := by
        zify [hk, show 1 ≤ k by omega]
        ring
      rw [hnum, Nat.mul_div_cancel_left _ (by omega)]
    rw [hquot, nestedFloor_one, Nat.cast_sub (by omega), Nat.cast_one]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  | succ m ih =>
    obtain ⟨_, hprev⟩ := ih (Nat.succ_pos m)
    set n' := m + 1
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hden_prev_pos : (0 : ℝ) < ((k : ℝ) - 2) * (k : ℝ) ^ (n' - 1) + 1 := by positivity
    have hden_curr_pos : (0 : ℝ) < ((k : ℝ) - 2) * (k : ℝ) ^ n' + 1 := by positivity
    have hden_le : ((k : ℝ) - 2) * (k : ℝ) ^ (n' - 1) + 1 ≤
        ((k : ℝ) - 2) * (k : ℝ) ^ n' + 1 := by
      have hpow_le : (k : ℝ) ^ (n' - 1) ≤ (k : ℝ) ^ n' :=
        pow_le_pow_right₀ (by linarith) (Nat.sub_le n' 1)
      nlinarith
    have hδ_pos : 0 < ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) :=
      div_pos hk1_pos hden_curr_pos
    have hδ_le : ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) ≤
        ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ (n' - 1) + 1) :=
      div_le_div_of_nonneg_left hk1_pos.le hden_prev_pos hden_le
    refine ⟨hδ_pos, fun x hx => ?_⟩
    have hx1_curr : (k : ℝ) - ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) < x := by
      simpa using hx.1
    have hx_prev : x ∈ Set.Ioo
        ((k : ℝ) - ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ (n' - 1) + 1)) (k : ℝ) :=
      ⟨by linarith, hx.2⟩
    have hfn : nestedFloor n' x = (((k - 2) * k ^ n' + 1) / (k - 1) : ℕ) := hprev x hx_prev
    set q_prev : ℕ := ((k - 2) * k ^ n' + 1) / (k - 1)
    set q_curr : ℕ := ((k - 2) * k ^ (n' + 1) + 1) / (k - 1)
    have hq_prev_cast : (q_prev : ℝ) = (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) / ((k : ℝ) - 1) :=
      branch_quotient_cast hk
    have hq_curr_cast : (q_curr : ℝ) =
        (((k : ℝ) - 2) * (k : ℝ) ^ (n' + 1) + 1) / ((k : ℝ) - 1) :=
      branch_quotient_cast hk
    have hq_prev_pos : (0 : ℝ) < (q_prev : ℝ) := by
      rw [hq_prev_cast]; exact div_pos hden_curr_pos hk1_pos
    have hlower : (q_curr : ℝ) ≤ x * (q_prev : ℝ) := by
      have hx1 : (k : ℝ) - ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) < x := hx.1
      have hmul1 : (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) *
          ((k : ℝ) - ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1)) <
          (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) * x :=
        mul_lt_mul_of_pos_left hx1 hden_curr_pos
      have hsimp : (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) *
          ((k : ℝ) - ((k : ℝ) - 1) / (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1)) =
          ((k : ℝ) - 2) * (k : ℝ) ^ (n' + 1) + 1 := by
        field_simp [hden_curr_pos.ne']
        ring
      rw [hsimp] at hmul1
      rw [hq_curr_cast, hq_prev_cast, div_le_iff₀ hk1_pos]
      have : x * ((((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) / ((k : ℝ) - 1)) * ((k : ℝ) - 1) =
          (((k : ℝ) - 2) * (k : ℝ) ^ n' + 1) * x := by
        field_simp [hk1_pos.ne']
      linarith
    have hupper : x * (q_prev : ℝ) < (q_curr : ℝ) + 1 := by
      have hmul2 : x * (q_prev : ℝ) < (k : ℝ) * (q_prev : ℝ) :=
        mul_lt_mul_of_pos_right hx.2 hq_prev_pos
      have hident : (k : ℝ) * (q_prev : ℝ) = (q_curr : ℝ) + 1 := by
        rw [hq_prev_cast, hq_curr_cast]
        field_simp [hk1_pos.ne']
        ring
      linarith
    simp only [nestedFloor_succ, hfn]
    exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlower, by exact_mod_cast hupper⟩

/-- Theorem `t1` (`main.tex` lines 98–103): for every integer $k \ge 2$ and $n \ge 1$,
$$\lim_{x \to k^-} f_n(x) = \frac{1}{k - 1}\bigl[(k - 2)k^n + 1\bigr].$$ -/
theorem tendsto_nestedFloor_nhdsLT_nat {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Tendsto (nestedFloorReal n) (𝓝[<] (k : ℝ))
      (nhds ((((k : ℝ) - 2) * (k : ℝ) ^ n + 1) / ((k : ℝ) - 1))) := by
  obtain ⟨hδ_pos, hconst⟩ := nestedFloor_eq_on_Ioo_left hk hn
  set q : ℕ := ((k - 2) * k ^ n + 1) / (k - 1)
  have hq_cast : (q : ℝ) = (((k : ℝ) - 2) * (k : ℝ) ^ n + 1) / ((k : ℝ) - 1) :=
    branch_quotient_cast hk
  rw [← hq_cast]
  have hev : ∀ᶠ x in 𝓝[<] (k : ℝ), nestedFloorReal n x = (q : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (k : ℝ) hδ_pos)] with x hx
    simp [nestedFloorReal_def, hconst x hx]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-! ### Section 4: Generalization to $x^m$ -/

/-- Section 4 Generalization (`main.tex` lines 593–598): for integers $k \ge 2$, $n \ge 1$, and
$m \ge 1$,
$$\lim_{x \to k^-} f_{n,m}(x) = \frac{1}{k^m - 1}\bigl[(k^m - 2)k^{mn} + 1\bigr].$$ -/
theorem tendsto_nestedPowFloor_nhdsLT_nat {k n m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Tendsto (nestedPowFloorReal m n) (𝓝[<] (k : ℝ))
      (nhds ((((k : ℝ) ^ m - 2) * (k : ℝ) ^ (m * n) + 1) / ((k : ℝ) ^ m - 1))) := by
  have hkm : 2 ≤ k ^ m := by
    calc 2 ≤ k ^ 1 := by simpa using hk
      _ ≤ k ^ m := Nat.pow_le_pow_right (by omega) hm
  have hlim := tendsto_nestedFloor_nhdsLT_nat hkm hn
  have hpow_rewrite :
      ((((k ^ m : ℕ) : ℝ) - 2) * ((k ^ m : ℕ) : ℝ) ^ n + 1) / (((k ^ m : ℕ) : ℝ) - 1) =
      (((k : ℝ) ^ m - 2) * (k : ℝ) ^ (m * n) + 1) / ((k : ℝ) ^ m - 1) := by
    push_cast
    rw [← pow_mul]
  rw [hpow_rewrite] at hlim
  have htendsto_pow : Tendsto (fun x : ℝ => x ^ m) (𝓝[<] (k : ℝ)) (𝓝[<] ((k ^ m : ℕ) : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [Nat.cast_pow] using
        (continuous_pow m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < (k : ℝ) by positivity)] with x hx
      rw [Nat.cast_pow]
      exact pow_lt_pow_left₀ hx.2 hx.1.le (Nat.one_le_iff_ne_zero.mp hm)
  have hcomp := hlim.comp htendsto_pow
  refine hcomp.congr fun x => ?_
  simp [Function.comp_apply]

/-- Section 4 Numerical Example (`main.tex` lines 600–603): for $k = 4, n = 3, m = 2$,
$\lim_{x \to 4^-} f_{3,2}(x) = 3823$. -/
theorem tendsto_nestedPowFloor_example :
    Tendsto (nestedPowFloorReal 2 3) (𝓝[<] 4) (nhds 3823) := by
  have h := tendsto_nestedPowFloor_nhdsLT_nat (k := 4) (n := 3) (m := 2)
    (by omega) (by omega) (by omega)
  norm_num at h
  exact h

end Papers.arxiv_2203_16333

end
