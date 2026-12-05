module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Space
public import Papers.arxiv_2204_04331.Exponent

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Variable Exponent Sequence Spaces `ℓ^{p(·)}(ℤ)`, Modular Properties, and Luxemburg Norm

Formalization of the variable-exponent Musielak–Orlicz sequence spaces `ℓ^{p(·)}(ℤ)`,
modular functional `ρ_{p(·)}`, and Luxemburg norm `‖·‖_{ℓ^{p(·)}(ℤ)}` from
`arXiv:2204.04331` (`CC0 1.0`, `main.tex`, Sections 2–3).

## Main declarations

* Variable-exponent Orlicz family, modular, and Luxemburg norm (`main.tex` lines 347–363):
  `Papers.arxiv_2204_04331.varExpOrlicz`, `Papers.arxiv_2204_04331.varSeqModular`,
  `Papers.arxiv_2204_04331.MemVarSeqSpace`, `Papers.arxiv_2204_04331.varSeqNorm`,
  `Papers.arxiv_2204_04331.VarSeqSpace`, with `_def`/`_apply` unfolding, `@[simp]` zero/neg/abs
  identities, `tsum` and summability characterizations, triangle inequality, homogeneity, and
  norm-modular gauge equivalence.
* Modular properties (Lemma 3.1, , `main.tex` lines 481–492):
  `Papers.arxiv_2204_04331.varSeqModular_nonneg`,
  `Papers.arxiv_2204_04331.varSeqModular_abs`,
  `Papers.arxiv_2204_04331.varSeqModular_eq_zero_iff`,
  `Papers.arxiv_2204_04331.tsum_ennreal_rpow_lt_top_coord_lt_top`,
  `Papers.arxiv_2204_04331.varSeqModular_lt_top_coord_lt_top`,
  `Papers.arxiv_2204_04331.varSeqModular_convex_comb_le`,
  `Papers.arxiv_2204_04331.varSeqModular_mono_abs`,
  `Papers.arxiv_2204_04331.antitoneOn_varSeqModular_div_ennreal`,
  `Papers.arxiv_2204_04331.antitoneOn_varSeqModular_div`,
  `Papers.arxiv_2204_04331.continuousOn_varSeqModular_div`,
  `Papers.arxiv_2204_04331.tendsto_varSeqModular_div_atTop`, and
  `Papers.arxiv_2204_04331.tendsto_varSeqModular_div_atTop_ennreal`.
* Modular–space equivalence (Lemma 3.2, `main.tex` lines 500–510):
  `Papers.arxiv_2204_04331.memVarSeqSpace_iff_varSeqModular_lt_top` and
  `Papers.arxiv_2204_04331.memVarSeqSpace_iff_summable_rpow`.
* Scaling bounds (Lemma 3.3, , `main.tex` lines 514–522):
  `Papers.arxiv_2204_04331.varSeqModular_smul_of_one_le`,
  `Papers.arxiv_2204_04331.varSeqModular_smul_of_le_one`, and
  `Papers.arxiv_2204_04331.varSeqModular_smul_of_lt_one`.
* Monotone convergence and Fatou's lemma for the norm (Lemmas 3.4–3.5, ,
  , `main.tex` lines 536–604):
  `Papers.arxiv_2204_04331.tendsto_varSeqNorm_of_monotone`,
  `Papers.arxiv_2204_04331.memVarSeqSpace_and_varSeqNorm_le_liminf`, and
  `Papers.arxiv_2204_04331.varSeqNorm_le_liminf`.
* Unit-sphere modular attainment and norm–modular comparison (Lemmas 3.6–3.8,
  , , `main.tex` lines 608–656):
  `Papers.arxiv_2204_04331.varSeqModular_div_varSeqNorm_le_one`,
  `Papers.arxiv_2204_04331.varSeqModular_div_varSeqNorm_eq_one`,
  `Papers.arxiv_2204_04331.varSeqModular_le_varSeqNorm_of_le_one`,
  `Papers.arxiv_2204_04331.varSeqNorm_le_varSeqModular_of_one_le`,
  `Papers.arxiv_2204_04331.varSeqNorm_rpow_bounds_of_one_lt`,
  `Papers.arxiv_2204_04331.varSeqNorm_rpow_bounds_of_le_one`, coordinate and `p_+`-summability
  helpers (`Papers.arxiv_2204_04331.abs_le_varSeqNorm`,
  `Papers.arxiv_2204_04331.abs_le_one_of_varSeqNorm_le_one`,
  `Papers.arxiv_2204_04331.summable_rpow_sup_of_memVarSeqSpace`,
  `Papers.arxiv_2204_04331.memVarSeqSpace_indicator_finset`,
  `Papers.arxiv_2204_04331.memVarSeqSpace_of_abs_le`), and intended-domain witnesses
  (`Papers.arxiv_2204_04331.isBoundedExponent_two_add_inv_log`,
  `Papers.arxiv_2204_04331.isLogHolderInfty_two_add_inv_log`,
  `Papers.arxiv_2204_04331.memVarSeqSpace_inv_one_add_abs`,
  `Papers.arxiv_2204_04331.not_memVarSeqSpace_const_one`).

## Source correspondence

* S. S. S. Anupindi and A. M. Alphonse, *The boundedness of Fractional Hardy-Littlewood maximal
  operator on variable `lp(Z)` spaces using Calderon-Zygmund decomposition*, `arXiv:2204.04331`
  (`CC0 1.0`, `main.tex`, up to `\end{document}` at line 1150):
  - Section 2 (lines 347–363): `varExpOrlicz`, `varSeqModular`, `MemVarSeqSpace`, `varSeqNorm`,
    `VarSeqSpace`.
  - Lemma 3.1 (, lines 481–492): `varSeqModular_nonneg`, `varSeqModular_abs`,
    `varSeqModular_eq_zero_iff`, `tsum_ennreal_rpow_lt_top_coord_lt_top`,
    `varSeqModular_lt_top_coord_lt_top`, `varSeqModular_convex_comb_le`, `varSeqModular_mono_abs`,
    `continuousOn_varSeqModular_div`, `antitoneOn_varSeqModular_div`,
    `tendsto_varSeqModular_div_atTop`, `tendsto_varSeqModular_div_atTop_ennreal`.
  - Lemma 3.2 (lines 500–510): `memVarSeqSpace_iff_varSeqModular_lt_top`,
    `memVarSeqSpace_iff_summable_rpow`.
  - Lemma 3.3 (, lines 514–522): `varSeqModular_smul_of_one_le`,
    `varSeqModular_smul_of_lt_one`.
  - Lemma 3.4 (, lines 536–543): `tendsto_varSeqNorm_of_monotone`.
  - Lemma 3.5 (, lines 582–588): `memVarSeqSpace_and_varSeqNorm_le_liminf`,
    `varSeqNorm_le_liminf`.
  - Lemma 3.6 (lines 608–614): `varSeqModular_div_varSeqNorm_le_one`,
    `varSeqModular_div_varSeqNorm_eq_one`.
  - Lemma 3.7 (, lines 636–642):
    `varSeqModular_le_varSeqNorm_of_le_one`, `varSeqNorm_le_varSeqModular_of_one_le`.
  - Lemma 3.8 (, lines 650–656): `varSeqNorm_rpow_bounds_of_one_lt`,
    `varSeqNorm_rpow_bounds_of_le_one`.

## Formalization Notes

* Sections 2–3 of `main.tex` state Lemmas 3.1–3.8 in prose for non-negative sequences
  `{u(n)}` while using `|u|` in formulas such as Lemma 3.1(1),(5) and Lemma 3.2. We formalize
  `varSeqModular`, `MemVarSeqSpace`, and `varSeqNorm` on arbitrary real sequences `ℤ → ℝ`
  using `|a k|`.
* In the proof of Lemma 3.3 (`main.tex` lines 526–531), the index range is misprinted as
  `\sum_{n=1}^\infty` instead of `\sum_{n \in \mathbb{Z}}`; the statement holds over all of
  `ℤ` and even without assuming `a ∈ ℓ^{p(·)}(ℤ)`.
* In Lemma 3.4 (, `main.tex` lines 537–539), membership `u_k ∈ ℓ^{p(·)}(ℤ)`
  follows automatically from `0 ≤ u_k ≤ u` and `u ∈ ℓ^{p(·)}(ℤ)` via monotonicity, so it is
  proved as part of the conclusion in `tendsto_varSeqNorm_of_monotone`.
-/

public section

namespace Papers.arxiv_2204_04331

open PaperLib MeasureTheory Filter Finset Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Variable Exponent Orlicz Family, Modular, and Luxemburg Norm -/

/-- The Musielak–Orlicz power family `k ↦ (t ↦ t ^ p k)` associated with a variable exponent
`p : ℤ → ℝ` satisfying `1 ≤ p n` for all `n ∈ ℤ`. -/
noncomputable def varExpOrlicz (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :
    ℤ → MusielakOrliczSeq.OrliczFun :=
  fun n ↦ MusielakOrliczSeq.OrliczFun.power (p n) (hp n)

theorem varExpOrlicz_def (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :
    varExpOrlicz p hp = fun n ↦ MusielakOrliczSeq.OrliczFun.power (p n) (hp n) := by
  rfl

@[simp, grind =] theorem varExpOrlicz_apply (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (n : ℤ) :
    varExpOrlicz p hp n = MusielakOrliczSeq.OrliczFun.power (p n) (hp n) := by
  rfl

/-- The variable-exponent sequence modular `ρ_{p(·)}(a) = ∑' k, ENNReal.ofReal (|a k| ^ p k)` on
`ℤ → ℝ`. -/
noncomputable def varSeqModular (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) : ℝ≥0∞ :=
  MusielakOrliczSeq.seqModular (varExpOrlicz p hp) a

theorem varSeqModular_def (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp a = MusielakOrliczSeq.seqModular (varExpOrlicz p hp) a := by
  rfl

/-- Explicit `ℝ≥0∞` series formula for `varSeqModular`:
`varSeqModular p hp a = ∑' k : ℤ, ENNReal.ofReal (|a k| ^ p k)`. -/
theorem varSeqModular_eq_tsum (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp a = ∑' k : ℤ, ENNReal.ofReal (|a k| ^ p k) := by
  rw [varSeqModular_def, MusielakOrliczSeq.seqModular_def]
  simp only [varExpOrlicz_apply, MusielakOrliczSeq.OrliczFun.power_apply, Real.norm_eq_abs]

/-- `varSeqModular p hp a` is finite if and only if `k ↦ |a k| ^ p k` is summable in `ℝ`. -/
theorem varSeqModular_lt_top_iff_summable (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp a < ⊤ ↔ Summable (fun k : ℤ ↦ |a k| ^ p k) := by
  rw [varSeqModular_def, MusielakOrliczSeq.seqModular_lt_top_iff]
  simp only [varExpOrlicz_apply, MusielakOrliczSeq.OrliczFun.power_apply, Real.norm_eq_abs]

/-- When `k ↦ |a k| ^ p k` is summable, `varSeqModular p hp a` equals `ENNReal.ofReal` of the real
sum. -/
theorem varSeqModular_eq_ofReal_tsum {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p k)) :
    varSeqModular p hp a = ENNReal.ofReal (∑' k : ℤ, |a k| ^ p k) := by
  rw [varSeqModular_eq_tsum,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (abs_nonneg (a k)) (p k)) ha]

/-- Real-valued modular formula when `k ↦ |a k| ^ p k` is summable. -/
theorem varSeqModular_toReal_eq_tsum {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : Summable (fun k : ℤ ↦ |a k| ^ p k)) :
    (varSeqModular p hp a).toReal = ∑' k : ℤ, |a k| ^ p k := by
  rw [varSeqModular_eq_ofReal_tsum ha,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ Real.rpow_nonneg (abs_nonneg (a k)) (p k))]

/-- `varSeqModular p hp a ≤ 1` iff `k ↦ |a k| ^ p k` is summable with sum at most `1`. -/
theorem varSeqModular_le_one_iff (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp a ≤ 1 ↔
      Summable (fun k : ℤ ↦ |a k| ^ p k) ∧ ∑' k : ℤ, |a k| ^ p k ≤ 1 := by
  rw [varSeqModular_def, MusielakOrliczSeq.seqModular_le_one_iff]
  simp only [varExpOrlicz_apply, MusielakOrliczSeq.OrliczFun.power_apply, Real.norm_eq_abs]

@[simp] theorem varSeqModular_zero (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :
    varSeqModular p hp 0 = 0 := by
  rw [varSeqModular_def, MusielakOrliczSeq.seqModular_zero]

@[simp] theorem varSeqModular_neg (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp (-a) = varSeqModular p hp a := by
  rw [varSeqModular_def, MusielakOrliczSeq.seqModular_neg, varSeqModular_def]

@[simp] theorem varSeqModular_abs (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqModular p hp (fun k ↦ |a k|) = varSeqModular p hp a := by
  simp only [varSeqModular_eq_tsum, abs_abs]

/-- Membership predicate for the variable-exponent sequence space `ℓ^{p(·)}(ℤ)`. -/
def MemVarSeqSpace (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) : Prop :=
  MusielakOrliczSeq.MemLargeModularSeq (varExpOrlicz p hp) a

theorem memVarSeqSpace_def (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    MemVarSeqSpace p hp a ↔ MusielakOrliczSeq.MemLargeModularSeq (varExpOrlicz p hp) a := by
  exact Iff.rfl

private lemma inv_smul_eq_div (ρ : ℝ) (a : ℤ → ℝ) :
    (fun k : ℤ ↦ (ρ⁻¹ : ℝ) • a k) = fun k : ℤ ↦ a k / ρ := by
  ext k
  rw [smul_eq_mul, inv_mul_eq_div]

/-- Modular characterization of `MemVarSeqSpace p hp a`. -/
theorem memVarSeqSpace_iff (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    MemVarSeqSpace p hp a ↔ ∃ ρ > (0 : ℝ), varSeqModular p hp (fun k ↦ a k / ρ) < ⊤ := by
  rw [memVarSeqSpace_def, MusielakOrliczSeq.memLargeModularSeq_iff]
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ?_
  rw [varSeqModular_def, inv_smul_eq_div]

/-- Unit-ball scaling characterization of `MemVarSeqSpace p hp a`. -/
theorem memVarSeqSpace_iff_exists_le_one (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    MemVarSeqSpace p hp a ↔ ∃ ρ > (0 : ℝ), varSeqModular p hp (fun k ↦ a k / ρ) ≤ 1 := by
  rw [memVarSeqSpace_def, MusielakOrliczSeq.memLargeModularSeq_iff_exists_le_one]
  refine exists_congr fun ρ ↦ and_congr_right fun _ ↦ ?_
  rw [varSeqModular_def, inv_smul_eq_div]

@[simp] theorem memVarSeqSpace_zero (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :
    MemVarSeqSpace p hp 0 := by
  rw [memVarSeqSpace_def]
  exact MusielakOrliczSeq.MemLargeModularSeq.zero (varExpOrlicz p hp)

/-- Closure of `MemVarSeqSpace p hp` under addition. -/
theorem MemVarSeqSpace.add {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a b : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) (hb : MemVarSeqSpace p hp b) :
    MemVarSeqSpace p hp (a + b) := by
  rw [memVarSeqSpace_def] at ha hb ⊢
  exact ha.add hb

/-- Closure of `MemVarSeqSpace p hp` under negation. -/
theorem MemVarSeqSpace.neg {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) : MemVarSeqSpace p hp (-a) := by
  rw [memVarSeqSpace_def] at ha ⊢
  exact ha.neg

@[simp] theorem memVarSeqSpace_neg_iff (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    MemVarSeqSpace p hp (-a) ↔ MemVarSeqSpace p hp a :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Closure of `MemVarSeqSpace p hp` under subtraction. -/
theorem MemVarSeqSpace.sub {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a b : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) (hb : MemVarSeqSpace p hp b) :
    MemVarSeqSpace p hp (a - b) := by
  rw [memVarSeqSpace_def] at ha hb ⊢
  exact ha.sub hb

/-- Closure of `MemVarSeqSpace p hp` under scalar multiplication. -/
theorem MemVarSeqSpace.smul {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ} (c : ℝ)
    (ha : MemVarSeqSpace p hp a) : MemVarSeqSpace p hp (c • a) := by
  rw [memVarSeqSpace_def] at ha ⊢
  exact ha.smul c

/-- Closure of `MemVarSeqSpace p hp` under coordinatewise absolute-value domination. -/
theorem MemVarSeqSpace.mono_abs {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a b : ℤ → ℝ}
    (hab : ∀ k : ℤ, |a k| ≤ |b k|) (hb : MemVarSeqSpace p hp b) :
    MemVarSeqSpace p hp a := by
  rw [memVarSeqSpace_iff] at hb ⊢
  rcases hb with ⟨ρ, hρ, hmod⟩
  refine ⟨ρ, hρ, lt_of_le_of_lt ?_ hmod⟩
  rw [varSeqModular_def, varSeqModular_def]
  refine MusielakOrliczSeq.seqModular_mono fun k ↦ ?_
  simp only [Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_right (hab k) (abs_nonneg ρ)

@[simp] theorem memVarSeqSpace_abs_iff (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    MemVarSeqSpace p hp (fun k ↦ |a k|) ↔ MemVarSeqSpace p hp a :=
  ⟨fun h ↦ h.mono_abs fun k ↦ by rw [abs_abs], fun h ↦ h.mono_abs fun k ↦ by rw [abs_abs]⟩

/-- The Luxemburg norm `‖a‖_{ℓ^{p(·)}(ℤ)} = inf {λ > 0 | ρ_{p(·)}(a / λ) ≤ 1}` on `ℤ → ℝ`. -/
noncomputable def varSeqNorm (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) : ℝ :=
  MusielakOrliczSeq.luxemburgNorm (varExpOrlicz p hp) a

theorem varSeqNorm_def (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqNorm p hp a = MusielakOrliczSeq.luxemburgNorm (varExpOrlicz p hp) a := by
  rfl

/-- The bundled Banach sequence space `ℓ^{p(·)}(ℤ)` realized as
`MusielakOrliczSeq.LargeModularSeq (varExpOrlicz p hp) ℝ`. -/
abbrev VarSeqSpace (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :=
  MusielakOrliczSeq.LargeModularSeq (varExpOrlicz p hp) ℝ

/-- Nonnegativity of `varSeqNorm`. -/
theorem varSeqNorm_nonneg (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    0 ≤ varSeqNorm p hp a := by
  rw [varSeqNorm_def]
  exact MusielakOrliczSeq.luxemburgNorm_nonneg (varExpOrlicz p hp) a

@[simp] theorem varSeqNorm_zero (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) :
    varSeqNorm p hp 0 = 0 := by
  rw [varSeqNorm_def, MusielakOrliczSeq.luxemburgNorm_zero]

/-- Absolute homogeneity of `varSeqNorm`: `varSeqNorm p hp (c • a) = |c| * varSeqNorm p hp a`. -/
theorem varSeqNorm_smul (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (c : ℝ) (a : ℤ → ℝ) :
    varSeqNorm p hp (c • a) = |c| * varSeqNorm p hp a := by
  rw [varSeqNorm_def, MusielakOrliczSeq.luxemburgNorm_smul, Real.norm_eq_abs, varSeqNorm_def]

@[simp] theorem varSeqNorm_neg (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqNorm p hp (-a) = varSeqNorm p hp a := by
  rw [show -a = (-1 : ℝ) • a by ext k; simp, varSeqNorm_smul, abs_neg, abs_one, one_mul]

/-- Triangle inequality for `varSeqNorm` on `MemVarSeqSpace p hp`. -/
theorem varSeqNorm_add_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a b : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) (hb : MemVarSeqSpace p hp b) :
    varSeqNorm p hp (a + b) ≤ varSeqNorm p hp a + varSeqNorm p hp b := by
  rw [varSeqNorm_def, varSeqNorm_def, varSeqNorm_def]
  rw [memVarSeqSpace_def] at ha hb
  exact MusielakOrliczSeq.luxemburgNorm_add_le ha hb

/-- Any `κ > 0` with `varSeqModular p hp (fun k ↦ a k / κ) ≤ 1` bounds `varSeqNorm p hp a`
above. -/
theorem varSeqNorm_le_of_varSeqModular_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {a : ℤ → ℝ} {κ : ℝ} (hκ : 0 < κ) (h : varSeqModular p hp (fun k ↦ a k / κ) ≤ 1) :
    varSeqNorm p hp a ≤ κ := by
  rw [varSeqNorm_def]
  refine MusielakOrliczSeq.luxemburgNorm_le_of_seqModular_le_one hκ ?_
  rwa [inv_smul_eq_div, ← varSeqModular_def]

/-- Norm–modular equivalence on `MemVarSeqSpace p hp`: for `κ > 0`,
`varSeqNorm p hp a ≤ κ ↔ varSeqModular p hp (fun k ↦ a k / κ) ≤ 1`. -/
theorem varSeqNorm_le_iff {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) {κ : ℝ} (hκ : 0 < κ) :
    varSeqNorm p hp a ≤ κ ↔ varSeqModular p hp (fun k ↦ a k / κ) ≤ 1 := by
  rw [varSeqNorm_def, varSeqModular_def, ← inv_smul_eq_div]
  rw [memVarSeqSpace_def] at ha
  exact MusielakOrliczSeq.luxemburgNorm_le_iff ha hκ

/-- Definiteness of `varSeqNorm` on `MemVarSeqSpace p hp`: `varSeqNorm p hp a = 0 ↔ a = 0`. -/
theorem varSeqNorm_eq_zero_iff {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) : varSeqNorm p hp a = 0 ↔ a = 0 := by
  rw [varSeqNorm_def]
  rw [memVarSeqSpace_def] at ha
  exact MusielakOrliczSeq.luxemburgNorm_eq_zero_iff ha

/-- Positivity characterization of `varSeqNorm` on `MemVarSeqSpace p hp`:
`0 < varSeqNorm p hp a ↔ a ≠ 0`. -/
theorem varSeqNorm_pos_iff {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) : 0 < varSeqNorm p hp a ↔ a ≠ 0 := by
  have h0 := varSeqNorm_nonneg p hp a
  rw [lt_iff_le_and_ne, and_iff_right h0, ne_comm, ne_eq, ne_eq, varSeqNorm_eq_zero_iff ha]

/-- Strictly positive `varSeqNorm` implies membership in `MemVarSeqSpace`. -/
theorem memVarSeqSpace_of_varSeqNorm_pos {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (hpos : 0 < varSeqNorm p hp a) : MemVarSeqSpace p hp a := by
  rw [varSeqNorm_def] at hpos
  have hle := MusielakOrliczSeq.seqModular_div_luxemburgNorm_le_one hpos
  rw [memVarSeqSpace_def, MusielakOrliczSeq.memLargeModularSeq_iff]
  exact ⟨_, hpos, hle.trans_lt ENNReal.one_lt_top⟩

private lemma varSeqNorm_eq_zero_of_not_mem {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : ¬ MemVarSeqSpace p hp a) : varSeqNorm p hp a = 0 := by
  refine le_antisymm ?_ (varSeqNorm_nonneg p hp a)
  by_contra hlt
  push Not at hlt
  exact ha (memVarSeqSpace_of_varSeqNorm_pos hlt)

/-! ### 2. Modular Properties (Lemma 3.1, ) -/

/-- Nonnegativity of `varSeqModular`. -/
theorem varSeqModular_nonneg (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (u : ℤ → ℝ) :
    0 ≤ varSeqModular p hp u :=
  bot_le

/-- Definiteness of the modular: `varSeqModular p hp u = 0` if and only if `u k = 0` for all
`k : ℤ`. -/
theorem varSeqModular_eq_zero_iff {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} :
    varSeqModular p hp u = 0 ↔ ∀ k : ℤ, u k = 0 := by
  rw [varSeqModular_eq_tsum, tsum_eq_zero_iff]
  refine forall_congr' fun k ↦ ?_
  have hnonneg : 0 ≤ |u k| ^ p k := Real.rpow_nonneg (abs_nonneg (u k)) (p k)
  have hpk : p k ≠ 0 := (zero_lt_one.trans_le (hp k)).ne'
  rw [ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    have h0 : |u k| ^ p k = 0 := le_antisymm h hnonneg
    exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg (u k)) hpk).1 h0)
  · intro h
    rw [h, abs_zero, Real.zero_rpow hpk]

/-- Coordinatewise finiteness (`ℝ≥0∞`-valued): if `∑' k : ℤ, u k ^ p k < ⊤` with
`∀ n, 0 < p n`, then `u k < ⊤` for all `k : ℤ`. -/
theorem tsum_ennreal_rpow_lt_top_coord_lt_top {p : ℤ → ℝ} (hp : ∀ n : ℤ, 0 < p n)
    {u : ℤ → ℝ≥0∞} (hu : (∑' k : ℤ, u k ^ p k) < ⊤) (k : ℤ) : u k < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hterm : u k ^ p k = ⊤ := by
    rw [htop]
    exact ENNReal.top_rpow_of_pos (hp k)
  have hle : ⊤ ≤ ∑' m : ℤ, u m ^ p m := hterm ▸ le_tsum (fun m : ℤ ↦ u m ^ p m) k
  exact (not_le_of_gt hu) hle

/-- Coordinatewise finiteness for real sequences: if `varSeqModular p hp u < ⊤`, then
`ENNReal.ofReal |u k| < ⊤` for all `k : ℤ`. -/
theorem varSeqModular_lt_top_coord_lt_top {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ}
    (hu : varSeqModular p hp u < ⊤) (k : ℤ) : ENNReal.ofReal |u k| < ⊤ := by
  rw [varSeqModular_eq_tsum] at hu
  have hcongr :
      (∑' m : ℤ, ENNReal.ofReal (|u m| ^ p m)) = ∑' m : ℤ, (ENNReal.ofReal |u m|) ^ p m := by
    refine tsum_congr fun m ↦ ?_
    exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (u m)) (zero_le_one.trans (hp m))).symm
  rw [hcongr] at hu
  exact tsum_ennreal_rpow_lt_top_coord_lt_top (fun n ↦ zero_lt_one.trans_le (hp n)) hu k

/-- Convexity of `varSeqModular` on `ℤ → ℝ`. -/
theorem varSeqModular_convex_comb_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (u v : ℤ → ℝ) :
    varSeqModular p hp (α • u + β • v) ≤
      ENNReal.ofReal α * varSeqModular p hp u + ENNReal.ofReal β * varSeqModular p hp v := by
  rw [varSeqModular_eq_tsum, varSeqModular_eq_tsum, varSeqModular_eq_tsum,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_
  have htri : |(α • u + β • v) k| ≤ α * |u k| + β * |v k| := by
    calc
      |(α • u + β • v) k|
        = |α * u k + β * v k| := by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ |α * u k| + |β * v k| := abs_add_le _ _
      _ = α * |u k| + β * |v k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  have hmono :
      |(α • u + β • v) k| ^ p k ≤ (α * |u k| + β * |v k|) ^ p k :=
    Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans (hp k))
  have hconv :
      (α * |u k| + β * |v k|) ^ p k ≤ α * |u k| ^ p k + β * |v k| ^ p k := by
    simpa only [varExpOrlicz_apply, MusielakOrliczSeq.OrliczFun.power_apply] using
      (varExpOrlicz p hp k).convex_comb_le hα hβ hαβ (abs_nonneg (u k)) (abs_nonneg (v k))
  have h1 : 0 ≤ α * |u k| ^ p k :=
    mul_nonneg hα (Real.rpow_nonneg (abs_nonneg (u k)) (p k))
  have h2 : 0 ≤ β * |v k| ^ p k :=
    mul_nonneg hβ (Real.rpow_nonneg (abs_nonneg (v k)) (p k))
  calc
    ENNReal.ofReal (|(α • u + β • v) k| ^ p k)
      ≤ ENNReal.ofReal (α * |u k| ^ p k + β * |v k| ^ p k) :=
        ENNReal.ofReal_le_ofReal (hmono.trans hconv)
    _ = ENNReal.ofReal α * ENNReal.ofReal (|u k| ^ p k) +
          ENNReal.ofReal β * ENNReal.ofReal (|v k| ^ p k) := by
        rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul hα, ENNReal.ofReal_mul hβ]

/-- Monotonicity of `varSeqModular` under coordinatewise absolute-value domination. -/
theorem varSeqModular_mono_abs {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {v u : ℤ → ℝ}
    (h : ∀ k : ℤ, |v k| ≤ |u k|) : varSeqModular p hp v ≤ varSeqModular p hp u := by
  rw [varSeqModular_def, varSeqModular_def]
  exact MusielakOrliczSeq.seqModular_mono fun k ↦ by
    simpa only [Real.norm_eq_abs] using h k

/-- Monotonicity of `varSeqNorm` under coordinatewise absolute-value domination, assuming the
dominating sequence lies in `MemVarSeqSpace p hp`. -/
theorem varSeqNorm_mono_abs {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {v u : ℤ → ℝ}
    (h : ∀ k : ℤ, |v k| ≤ |u k|) (hu : MemVarSeqSpace p hp u) :
    varSeqNorm p hp v ≤ varSeqNorm p hp u := by
  have hv : MemVarSeqSpace p hp v := hu.mono_abs h
  rcases eq_or_lt_of_le (varSeqNorm_nonneg p hp u) with hu0 | hupos
  · have hu_zero : u = 0 := (varSeqNorm_eq_zero_iff hu).1 hu0.symm
    have hv_zero : v = 0 := funext fun k ↦ abs_nonpos_iff.1 <| by
      have hk := h k
      rwa [hu_zero, Pi.zero_apply, abs_zero] at hk
    rw [hv_zero, varSeqNorm_zero, ← hu0]
  · refine (varSeqNorm_le_iff hv hupos).2 ?_
    refine (varSeqModular_mono_abs fun k ↦ ?_).trans
      ((varSeqNorm_le_iff hu hupos).1 le_rfl)
    simp only [abs_div]
    exact div_le_div_of_nonneg_right (h k) (abs_nonneg (varSeqNorm p hp u))

@[simp] theorem varSeqNorm_abs (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (a : ℤ → ℝ) :
    varSeqNorm p hp (fun k ↦ |a k|) = varSeqNorm p hp a := by
  by_cases ha : MemVarSeqSpace p hp a
  · have habs : MemVarSeqSpace p hp (fun k ↦ |a k|) := (memVarSeqSpace_abs_iff p hp a).2 ha
    exact le_antisymm
      (varSeqNorm_mono_abs (fun k ↦ by rw [abs_abs]) ha)
      (varSeqNorm_mono_abs (fun k ↦ by rw [abs_abs]) habs)
  · have hnabs : ¬ MemVarSeqSpace p hp (fun k ↦ |a k|) := by
      rwa [memVarSeqSpace_abs_iff]
    rw [varSeqNorm_eq_zero_of_not_mem ha, varSeqNorm_eq_zero_of_not_mem hnabs]

private lemma abs_div_le_abs_div {u : ℤ → ℝ} {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁)
    (h12 : lam₁ ≤ lam₂) (k : ℤ) : |u k / lam₂| ≤ |u k / lam₁| := by
  rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos (h1.trans_le h12)]
  exact div_le_div_of_nonneg_left (abs_nonneg (u k)) h1 h12

/-- `ℝ≥0∞`-valued antitonicity of scaling: `λ ↦ varSeqModular p hp (u / λ)` is antitone on
`(0, ∞)`. -/
theorem antitoneOn_varSeqModular_div_ennreal (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (u : ℤ → ℝ) :
    AntitoneOn (fun lam : ℝ ↦ varSeqModular p hp (fun k ↦ u k / lam)) (Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ h12
  exact varSeqModular_mono_abs (abs_div_le_abs_div hlam₁ h12)

private lemma summable_rpow_div_of_ge {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hmod : varSeqModular p hp (fun k ↦ u k / δ) < ⊤) {lam : ℝ} (hlam : δ ≤ lam) :
    Summable (fun k : ℤ ↦ |u k / lam| ^ p k) := by
  have hsumδ : Summable (fun k : ℤ ↦ |u k / δ| ^ p k) :=
    (varSeqModular_lt_top_iff_summable p hp _).1 hmod
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) (p k))
    (fun k ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_div_le_abs_div hδ hlam k)
      (zero_le_one.trans (hp k))) hsumδ

/-- Antitonicity of the real-valued scaled modular: if `0 < δ` and
`varSeqModular p hp (fun k ↦ u k / δ) < ⊤`, then `λ ↦ (varSeqModular p hp (u / λ)).toReal` is
antitone on `[δ, ∞)`. -/
theorem antitoneOn_varSeqModular_div {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hmod : varSeqModular p hp (fun k ↦ u k / δ) < ⊤) :
    AntitoneOn (fun lam : ℝ ↦ (varSeqModular p hp (fun k ↦ u k / lam)).toReal) (Ici δ) := by
  intro lam₁ hlam₁ lam₂ hlam₂ h12
  have hfin₁ : varSeqModular p hp (fun k ↦ u k / lam₁) ≠ ⊤ :=
    ((varSeqModular_lt_top_iff_summable p hp _).2
      (summable_rpow_div_of_ge hδ hmod hlam₁)).ne
  refine ENNReal.toReal_mono hfin₁ ?_
  exact antitoneOn_varSeqModular_div_ennreal p hp u (hδ.trans_le hlam₁)
    (hδ.trans_le hlam₂) h12

/-- Continuity of the real-valued scaled modular: if `0 < δ` and
`varSeqModular p hp (fun k ↦ u k / δ) < ⊤`, then `λ ↦ (varSeqModular p hp (u / λ)).toReal` is
continuous on `[δ, ∞)`. -/
theorem continuousOn_varSeqModular_div {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hmod : varSeqModular p hp (fun k ↦ u k / δ) < ⊤) :
    ContinuousOn (fun lam : ℝ ↦ (varSeqModular p hp (fun k ↦ u k / lam)).toReal) (Ici δ) := by
  have hsumδ : Summable (fun k : ℤ ↦ |u k / δ| ^ p k) :=
    (varSeqModular_lt_top_iff_summable p hp _).1 hmod
  have hcont_tsum : ContinuousOn (fun lam : ℝ ↦ ∑' k : ℤ, |u k / lam| ^ p k) (Ici δ) := by
    refine continuousOn_tsum (u := fun k ↦ |u k / δ| ^ p k) (fun k ↦ ?_) hsumδ (fun k lam hlam ↦ ?_)
    · have hdiv : ContinuousOn (fun lam : ℝ ↦ |u k / lam|) (Ici δ) :=
        (continuousOn_const.div continuousOn_id fun lam hlam ↦ (hδ.trans_le hlam).ne').abs
      exact (Real.continuous_rpow_const (zero_le_one.trans (hp k))).comp_continuousOn hdiv
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (p k))]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_div_le_abs_div hδ hlam k)
        (zero_le_one.trans (hp k))
  refine hcont_tsum.congr fun lam hlam ↦ ?_
  exact varSeqModular_toReal_eq_tsum (summable_rpow_div_of_ge hδ hmod hlam)

/-- Vanishing at infinity of the real-valued scaled modular: if `0 < δ` and
`varSeqModular p hp (fun k ↦ u k / δ) < ⊤`, then
`(varSeqModular p hp (fun k ↦ u k / λ)).toReal → 0` as `λ → ∞`. -/
theorem tendsto_varSeqModular_div_atTop {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {u : ℤ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hmod : varSeqModular p hp (fun k ↦ u k / δ) < ⊤) :
    Tendsto (fun lam : ℝ ↦ (varSeqModular p hp (fun k ↦ u k / lam)).toReal) atTop (𝓝 0) := by
  have hsumδ : Summable (fun k : ℤ ↦ |u k / δ| ^ p k) :=
    (varSeqModular_lt_top_iff_summable p hp _).1 hmod
  have htend_tsum : Tendsto (fun lam : ℝ ↦ ∑' k : ℤ, |u k / lam| ^ p k) atTop (𝓝 0) := by
    have hzero : (∑' _ : ℤ, (0 : ℝ)) = 0 := tsum_zero
    rw [← hzero]
    refine tendsto_tsum_of_dominated_convergence hsumδ (fun k ↦ ?_) ?_
    · have hdiv : Tendsto (fun lam : ℝ ↦ |u k / lam|) atTop (𝓝 (0 : ℝ)) := by
        simpa only [abs_zero, id_eq] using
          ((tendsto_const_nhds (x := u k)).div_atTop tendsto_id).abs
      have hrpow : Tendsto (fun x : ℝ ↦ x ^ p k) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h0 : (0 : ℝ) ^ p k = 0 := Real.zero_rpow (zero_lt_one.trans_le (hp k)).ne'
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p k) 0 :=
          (Real.continuous_rpow_const (zero_le_one.trans (hp k))).continuousAt
        simpa only [h0] using hcont.tendsto
      exact hrpow.comp hdiv
    · filter_upwards [eventually_ge_atTop δ] with lam hlam k
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (p k))]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_div_le_abs_div hδ hlam k)
        (zero_le_one.trans (hp k))
  refine htend_tsum.congr' ?_
  filter_upwards [eventually_ge_atTop δ] with lam hlam
  exact (varSeqModular_toReal_eq_tsum (summable_rpow_div_of_ge hδ hmod hlam)).symm

/-- Vanishing at infinity of the `ℝ≥0∞`-valued scaled modular: if `0 < δ` and
`varSeqModular p hp (fun k ↦ u k / δ) < ⊤`, then
`varSeqModular p hp (fun k ↦ u k / λ) → 0` in `ℝ≥0∞` as `λ → ∞`. -/
theorem tendsto_varSeqModular_div_atTop_ennreal {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {u : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hmod : varSeqModular p hp (fun k ↦ u k / δ) < ⊤) :
    Tendsto (fun lam : ℝ ↦ varSeqModular p hp (fun k ↦ u k / lam)) atTop (𝓝 0) := by
  have hcomp : Tendsto
      (fun lam : ℝ ↦ ENNReal.ofReal (varSeqModular p hp (fun k ↦ u k / lam)).toReal)
      atTop (𝓝 0) := by
    have hcont : Tendsto (fun x : ℝ ↦ ENNReal.ofReal x) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    exact hcont.comp (tendsto_varSeqModular_div_atTop hδ hmod)
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop δ] with lam hlam
  have hfin : varSeqModular p hp (fun k ↦ u k / lam) ≠ ⊤ :=
    ((varSeqModular_lt_top_iff_summable p hp _).2
      (summable_rpow_div_of_ge hδ hmod hlam)).ne
  exact ENNReal.ofReal_toReal hfin

/-! ### 3. Modular Characterization of `ℓ^{p(·)}(ℤ)` (Lemma 3.2) -/

/-- Modular–space equivalence for bounded variable exponents: for `p ∈ 𝒮`
(`IsBoundedExponent p`), `u` belongs to `MemVarSeqSpace p hp` if and only if
`varSeqModular p hp u < ⊤`. -/
theorem memVarSeqSpace_iff_varSeqModular_lt_top {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) (u : ℤ → ℝ) :
    MemVarSeqSpace p hp u ↔ varSeqModular p hp u < ⊤ := by
  constructor
  · intro hu
    rw [memVarSeqSpace_iff] at hu
    rcases hu with ⟨ρ, hρ, hmod⟩
    set c : ℝ := max 1 ρ
    have hc1 : 1 ≤ c := le_max_left 1 ρ
    have hcρ : ρ ≤ c := le_max_right 1 ρ
    have hc0 : 0 < c := zero_lt_one.trans_le hc1
    have hsum_c : Summable (fun k : ℤ ↦ |u k / c| ^ p k) :=
      summable_rpow_div_of_ge hρ hmod hcρ
    rw [varSeqModular_lt_top_iff_summable]
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg (u k)) (p k))
      (fun k ↦ ?_) (hsum_c.mul_left (c ^ varExpSup p))
    have hmul : |u k| = c * |u k / c| := by
      rw [abs_div, abs_of_pos hc0, mul_div_cancel₀ _ hc0.ne']
    rw [hmul, Real.mul_rpow hc0.le (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hc1 (le_varExpSup hp_bdd k))
      (Real.rpow_nonneg (abs_nonneg _) (p k))
  · intro hmod
    rw [memVarSeqSpace_iff]
    exact ⟨1, zero_lt_one, by simpa only [div_one] using hmod⟩

/-- Summability equivalence for bounded variable exponents: for `p ∈ 𝒮`,
`MemVarSeqSpace p hp u ↔ Summable (fun k : ℤ ↦ |u k| ^ p k)`. -/
theorem memVarSeqSpace_iff_summable_rpow {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) (u : ℤ → ℝ) :
    MemVarSeqSpace p hp u ↔ Summable (fun k : ℤ ↦ |u k| ^ p k) :=
  (memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd u).trans
    (varSeqModular_lt_top_iff_summable p hp u)

/-! ### 4. Modular Scaling Estimates (Lemma 3.3, ) -/

/-- Modular scaling bounds for large scalars: for `p ∈ 𝒮` and `1 ≤ c`,
`c^{p_-} ρ_{p(·)}(a) ≤ ρ_{p(·)}(c • a) ≤ c^{p_+} ρ_{p(·)}(a)` in `ℝ≥0∞`. -/
theorem varSeqModular_smul_of_one_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {c : ℝ} (hc : 1 ≤ c) (a : ℤ → ℝ) :
    ENNReal.ofReal (c ^ varExpInf p) * varSeqModular p hp a ≤ varSeqModular p hp (c • a) ∧
      varSeqModular p hp (c • a) ≤ ENNReal.ofReal (c ^ varExpSup p) * varSeqModular p hp a := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hinf0 : 0 ≤ c ^ varExpInf p := Real.rpow_nonneg hc0 _
  have hsup0 : 0 ≤ c ^ varExpSup p := Real.rpow_nonneg hc0 _
  rw [varSeqModular_eq_tsum, varSeqModular_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ⟨tsum_le_tsum fun k ↦ ?_, tsum_le_tsum fun k ↦ ?_⟩
  · have hpow : c ^ varExpInf p ≤ c ^ p k :=
      Real.rpow_le_rpow_of_exponent_le hc (varExpInf_le hp_bdd k)
    have hmul : |(c • a) k| ^ p k = c ^ p k * |a k| ^ p k := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0,
        Real.mul_rpow hc0 (abs_nonneg (a k))]
    rw [← ENNReal.ofReal_mul hinf0, hmul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (a k)) (p k)))
  · have hpow : c ^ p k ≤ c ^ varExpSup p :=
      Real.rpow_le_rpow_of_exponent_le hc (le_varExpSup hp_bdd k)
    have hmul : |(c • a) k| ^ p k = c ^ p k * |a k| ^ p k := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0,
        Real.mul_rpow hc0 (abs_nonneg (a k))]
    rw [← ENNReal.ofReal_mul hsup0, hmul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (a k)) (p k)))

/-- Modular scaling bounds for scalars in `(0, 1]`: for `p ∈ 𝒮` and `0 < c ≤ 1`,
`c^{p_+} ρ_{p(·)}(a) ≤ ρ_{p(·)}(c • a) ≤ c^{p_-} ρ_{p(·)}(a)` in `ℝ≥0∞`. -/
theorem varSeqModular_smul_of_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (a : ℤ → ℝ) :
    ENNReal.ofReal (c ^ varExpSup p) * varSeqModular p hp a ≤ varSeqModular p hp (c • a) ∧
      varSeqModular p hp (c • a) ≤ ENNReal.ofReal (c ^ varExpInf p) * varSeqModular p hp a := by
  have hinf0 : 0 ≤ c ^ varExpInf p := Real.rpow_nonneg hc0.le _
  have hsup0 : 0 ≤ c ^ varExpSup p := Real.rpow_nonneg hc0.le _
  rw [varSeqModular_eq_tsum, varSeqModular_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left]
  refine ⟨tsum_le_tsum fun k ↦ ?_, tsum_le_tsum fun k ↦ ?_⟩
  · have hpow : c ^ varExpSup p ≤ c ^ p k :=
      Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (le_varExpSup hp_bdd k)
    have hmul : |(c • a) k| ^ p k = c ^ p k * |a k| ^ p k := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0,
        Real.mul_rpow hc0.le (abs_nonneg (a k))]
    rw [← ENNReal.ofReal_mul hsup0, hmul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (a k)) (p k)))
  · have hpow : c ^ p k ≤ c ^ varExpInf p :=
      Real.rpow_le_rpow_of_exponent_ge hc0 hc1 (varExpInf_le hp_bdd k)
    have hmul : |(c • a) k| ^ p k = c ^ p k * |a k| ^ p k := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0,
        Real.mul_rpow hc0.le (abs_nonneg (a k))]
    rw [← ENNReal.ofReal_mul hinf0, hmul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg (a k)) (p k)))

/-- Modular scaling bounds for scalars in `(0, 1)`: for `p ∈ 𝒮` and `0 < c < 1`,
`c^{p_+} ρ_{p(·)}(a) ≤ ρ_{p(·)}(c • a) ≤ c^{p_-} ρ_{p(·)}(a)` in `ℝ≥0∞`. -/
theorem varSeqModular_smul_of_lt_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (a : ℤ → ℝ) :
    ENNReal.ofReal (c ^ varExpSup p) * varSeqModular p hp a ≤ varSeqModular p hp (c • a) ∧
      varSeqModular p hp (c • a) ≤ ENNReal.ofReal (c ^ varExpInf p) * varSeqModular p hp a :=
  varSeqModular_smul_of_le_one hp_bdd hc0 hc1.le a

/-! ### 5. Fatou Property of the Norm and Fatou's Lemma (Lemmas 3.4–3.5) -/

private lemma tsum_iSup_eq_iSup_tsum_of_monotone {F : ℕ → ℤ → ℝ≥0∞}
    (hmono : ∀ n : ℤ, Monotone (fun k ↦ F k n)) :
    (∑' n : ℤ, ⨆ k : ℕ, F k n) = ⨆ k : ℕ, ∑' n : ℤ, F k n := by
  refine le_antisymm ?_ (iSup_le fun k ↦ tsum_le_tsum fun n ↦ le_iSup (fun j ↦ F j n) k)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsum : ∑ n ∈ s, (⨆ k : ℕ, F k n) ≤ ⨆ k : ℕ, ∑ n ∈ s, F k n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      refine (add_le_add_right ih _).trans ?_
      rw [ENNReal.iSup_add, iSup_le_iff]
      intro k₁
      rw [ENNReal.add_iSup, iSup_le_iff]
      intro k₂
      refine le_iSup_of_le (max k₁ k₂) ?_
      rw [Finset.sum_insert hat]
      exact add_le_add (hmono a (le_max_left k₁ k₂))
        (Finset.sum_le_sum fun b _ ↦ hmono b (le_max_right k₁ k₂))
  exact hsum.trans (iSup_mono fun k ↦ sum_le_tsum s)

private lemma varSeqModular_div_eq_iSup_of_monotone {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {uSeq : ℕ → ℤ → ℝ} {u : ℤ → ℝ} (hu_nonneg : ∀ k n, 0 ≤ uSeq k n)
    (hu_mono : ∀ n, Monotone (fun k ↦ uSeq k n))
    (hu_tendsto : ∀ n, Tendsto (fun k ↦ uSeq k n) atTop (𝓝 (u n))) {lam : ℝ} (hlam : 0 < lam) :
    varSeqModular p hp (fun n ↦ u n / lam) =
      ⨆ k : ℕ, varSeqModular p hp (fun n ↦ uSeq k n / lam) := by
  have hu_ge : ∀ n : ℤ, 0 ≤ u n := fun n ↦
    ge_of_tendsto (hu_tendsto n) (Eventually.of_forall fun k ↦ hu_nonneg k n)
  let F : ℕ → ℤ → ℝ≥0∞ := fun k n ↦ ENNReal.ofReal (|uSeq k n / lam| ^ p n)
  have hF_mono : ∀ n : ℤ, Monotone (fun k ↦ F k n) := fun n k₁ k₂ hk ↦ by
    dsimp only [F]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_
      (zero_le_one.trans (hp n)))
    rw [abs_div, abs_div, abs_of_pos hlam,
      abs_of_nonneg (hu_nonneg k₁ n), abs_of_nonneg (hu_nonneg k₂ n)]
    exact div_le_div_of_nonneg_right (hu_mono n hk) hlam.le
  have hF_iSup : ∀ n : ℤ, ENNReal.ofReal (|u n / lam| ^ p n) = ⨆ k : ℕ, F k n := fun n ↦ by
    have ht : Tendsto (fun k ↦ F k n) atTop (𝓝 (ENNReal.ofReal (|u n / lam| ^ p n))) := by
      have hdiv : Tendsto (fun k ↦ |uSeq k n / lam|) atTop (𝓝 |u n / lam|) :=
        ((hu_tendsto n).div_const lam).abs
      have hrpow : Tendsto (fun k ↦ |uSeq k n / lam| ^ p n) atTop (𝓝 (|u n / lam| ^ p n)) :=
        ((Real.continuous_rpow_const (zero_le_one.trans (hp n))).continuousAt.tendsto).comp hdiv
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrpow
    exact (iSup_eq_of_tendsto (hF_mono n) ht).symm
  rw [varSeqModular_eq_tsum]
  calc
    ∑' n : ℤ, ENNReal.ofReal (|u n / lam| ^ p n)
      = ∑' n : ℤ, ⨆ k : ℕ, F k n := tsum_congr hF_iSup
    _ = ⨆ k : ℕ, ∑' n : ℤ, F k n := tsum_iSup_eq_iSup_tsum_of_monotone hF_mono
    _ = ⨆ k : ℕ, varSeqModular p hp (fun n ↦ uSeq k n / lam) := by
        refine iSup_congr fun k ↦ ?_
        exact (varSeqModular_eq_tsum p hp (fun n ↦ uSeq k n / lam)).symm

/-- Fatou property of the Luxemburg norm: if `∀ n : ℤ, 1 ≤ p n`, `u ∈ ℓ^{p(·)}(ℤ)`, and
nonnegative sequences `uSeq k` increase pointwise to `u`, then every `uSeq k ∈ ℓ^{p(·)}(ℤ)` and
`varSeqNorm p hp (uSeq k) → varSeqNorm p hp u`. -/
theorem tendsto_varSeqNorm_of_monotone {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {u : ℤ → ℝ} (hu : MemVarSeqSpace p hp u) {uSeq : ℕ → ℤ → ℝ}
    (hu_nonneg : ∀ k n, 0 ≤ uSeq k n) (hu_mono : ∀ n, Monotone (fun k ↦ uSeq k n))
    (hu_tendsto : ∀ n, Tendsto (fun k ↦ uSeq k n) atTop (𝓝 (u n))) :
    (∀ k, MemVarSeqSpace p hp (uSeq k)) ∧
      Tendsto (fun k ↦ varSeqNorm p hp (uSeq k)) atTop (𝓝 (varSeqNorm p hp u)) := by
  have hu_le : ∀ k n, uSeq k n ≤ u n := fun k n ↦
    ge_of_tendsto (hu_tendsto n) (eventually_atTop.2 ⟨k, fun _ hm ↦ hu_mono n hm⟩)
  have hu_ge0 : ∀ n, 0 ≤ u n := fun n ↦
    (hu_nonneg 0 n).trans (hu_le 0 n)
  have huSeq_mem : ∀ k, MemVarSeqSpace p hp (uSeq k) := fun k ↦
    hu.mono_abs fun n ↦ by
      rw [abs_of_nonneg (hu_nonneg k n), abs_of_nonneg (hu_ge0 n)]
      exact hu_le k n
  refine ⟨huSeq_mem, ?_⟩
  have hnorm_le : ∀ k, varSeqNorm p hp (uSeq k) ≤ varSeqNorm p hp u := fun k ↦
    varSeqNorm_mono_abs (fun n ↦ by
      rw [abs_of_nonneg (hu_nonneg k n), abs_of_nonneg (hu_ge0 n)]
      exact hu_le k n) hu
  rcases eq_or_lt_of_le (varSeqNorm_nonneg p hp u) with hu0 | hupos
  · have hconst : (fun k ↦ varSeqNorm p hp (uSeq k)) = fun _ ↦ 0 := funext fun k ↦
      le_antisymm ((hnorm_le k).trans hu0.symm.le) (varSeqNorm_nonneg p hp (uSeq k))
    rw [hconst, ← hu0]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set lam : ℝ := max (varSeqNorm p hp u / 2) (varSeqNorm p hp u - ε / 2)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (half_pos hupos) (le_max_left _ _)
    have hlam_lt : lam < varSeqNorm p hp u :=
      max_lt (half_lt_self hupos) (sub_lt_self _ (half_pos hε))
    have hmod_gt : 1 < varSeqModular p hp (fun n ↦ u n / lam) := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hlam_lt ((varSeqNorm_le_iff hu hlam_pos).2 hle)
    rw [varSeqModular_div_eq_iSup_of_monotone hu_nonneg hu_mono hu_tendsto hlam_pos,
      lt_iSup_iff] at hmod_gt
    rcases hmod_gt with ⟨K, hK⟩
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk_mod : 1 < varSeqModular p hp (fun n ↦ uSeq k n / lam) := by
      refine hK.trans_le (varSeqModular_mono_abs fun n ↦ ?_)
      rw [abs_div, abs_div, abs_of_pos hlam_pos,
        abs_of_nonneg (hu_nonneg K n), abs_of_nonneg (hu_nonneg k n)]
      exact div_le_div_of_nonneg_right (hu_mono n hk) hlam_pos.le
    have hlam_lt_k : lam < varSeqNorm p hp (uSeq k) := by
      by_contra hle
      push Not at hle
      exact not_le_of_gt hk_mod ((varSeqNorm_le_iff (huSeq_mem k) hlam_pos).1 hle)
    have hsub_lt : varSeqNorm p hp u - ε < varSeqNorm p hp (uSeq k) := by
      have hmax : varSeqNorm p hp u - ε / 2 ≤ lam := le_max_right _ _
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hnorm_le k]⟩

private lemma tendsto_iInf_shift_of_tendsto {uSeq : ℕ → ℤ → ℝ} {u : ℤ → ℝ}
    (hu_nonneg : ∀ k n, 0 ≤ uSeq k n)
    (hu_tendsto : ∀ n, Tendsto (fun k ↦ uSeq k n) atTop (𝓝 (u n))) (n : ℤ) :
    Tendsto (fun k : ℕ ↦ ⨅ m : ℕ, uSeq (k + m) n) atTop (𝓝 (u n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (hu_tendsto n) (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ uSeq (k + m) n) :=
    ⟨0, fun _ ⟨m, hm⟩ ↦ hm ▸ hu_nonneg (k + m) n⟩
  have hlo : u n - ε / 2 ≤ ⨅ m : ℕ, uSeq (k + m) n := by
    refine le_ciInf fun m ↦ ?_
    have hdist := (Real.dist_eq _ _).symm ▸ hK (k + m) (hk.trans (Nat.le_add_right k m))
    linarith [(abs_lt.mp hdist).1]
  have hhi : (⨅ m : ℕ, uSeq (k + m) n) ≤ uSeq k n := by
    simpa only [add_zero] using ciInf_le hbdd 0
  have hdist0 := (Real.dist_eq _ _).symm ▸ hK k hk
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [(abs_lt.mp hdist0).2]⟩

/-- `ℝ≥0∞`-valued Fatou's lemma for the Luxemburg norm: if `∀ n : ℤ, 1 ≤ p n`, `uSeq k` are
nonnegative in `ℓ^{p(·)}(ℤ)` converging pointwise to `u`, and
`liminf_{k → ∞} ENNReal.ofReal (varSeqNorm p hp (uSeq k)) < ⊤`, then `u ∈ ℓ^{p(·)}(ℤ)` and
`ENNReal.ofReal (varSeqNorm p hp u) ≤ liminf_{k → ∞} ENNReal.ofReal (varSeqNorm p hp (uSeq k))`. -/
theorem memVarSeqSpace_and_varSeqNorm_le_liminf {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {uSeq : ℕ → ℤ → ℝ} {u : ℤ → ℝ}
    (hu_nonneg : ∀ k n, 0 ≤ uSeq k n) (hu_mem : ∀ k, MemVarSeqSpace p hp (uSeq k))
    (hu_tendsto : ∀ n, Tendsto (fun k ↦ uSeq k n) atTop (𝓝 (u n)))
    (hlim : Filter.liminf (fun k ↦ ENNReal.ofReal (varSeqNorm p hp (uSeq k))) atTop < ⊤) :
    MemVarSeqSpace p hp u ∧
      ENNReal.ofReal (varSeqNorm p hp u) ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (varSeqNorm p hp (uSeq k))) atTop := by
  let v : ℕ → ℤ → ℝ := fun k n ↦ ⨅ m : ℕ, uSeq (k + m) n
  have hv_nonneg : ∀ k n, 0 ≤ v k n := fun k n ↦ le_ciInf fun m ↦ hu_nonneg (k + m) n
  have hv_le : ∀ k n m, v k n ≤ uSeq (k + m) n := fun k n m ↦
    ciInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ hu_nonneg (k + j) n⟩ m
  have hv_mono : ∀ n, Monotone (fun k ↦ v k n) := fun n k₁ k₂ hk ↦
    le_ciInf fun m ↦ (hv_le k₁ n (k₂ - k₁ + m)).trans_eq (by
      rw [← add_assoc, Nat.add_sub_cancel' hk])
  have hv_tendsto : ∀ n, Tendsto (fun k ↦ v k n) atTop (𝓝 (u n)) := fun n ↦
    tendsto_iInf_shift_of_tendsto hu_nonneg hu_tendsto n
  have hv_mem : ∀ k, MemVarSeqSpace p hp (v k) := fun k ↦
    (hu_mem k).mono_abs fun n ↦ by
      rw [abs_of_nonneg (hv_nonneg k n), abs_of_nonneg (hu_nonneg k n)]
      simpa only [add_zero] using hv_le k n 0
  set L_enn : ℝ≥0∞ := Filter.liminf (fun k ↦ ENNReal.ofReal (varSeqNorm p hp (uSeq k))) atTop
  set L : ℝ := L_enn.toReal
  have hL_eq : ENNReal.ofReal L = L_enn := ENNReal.ofReal_toReal hlim.ne
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hv_norm_enn : ∀ k, ENNReal.ofReal (varSeqNorm p hp (v k)) ≤ L_enn := fun k ↦ by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact varSeqNorm_mono_abs (fun n ↦ by
      rw [abs_of_nonneg (hv_nonneg k n), abs_of_nonneg (hu_nonneg (k + m) n)]
      exact hv_le k n m) (hu_mem (k + m))
  have hv_norm_le : ∀ k, varSeqNorm p hp (v k) ≤ L := fun k ↦
    (ENNReal.ofReal_le_ofReal_iff hL0).1 ((hv_norm_enn k).trans_eq hL_eq.symm)
  set κ : ℝ := L + 1
  have hκ : 0 < κ := by linarith
  have hv_mod_le : ∀ k, varSeqModular p hp (fun n ↦ v k n / κ) ≤ 1 := fun k ↦
    (varSeqNorm_le_iff (hv_mem k) hκ).1 ((hv_norm_le k).trans (by linarith))
  have hu_mod_le : varSeqModular p hp (fun n ↦ u n / κ) ≤ 1 := by
    rw [varSeqModular_div_eq_iSup_of_monotone hv_nonneg hv_mono hv_tendsto hκ]
    exact iSup_le hv_mod_le
  have hu_mem : MemVarSeqSpace p hp u :=
    (memVarSeqSpace_iff_exists_le_one p hp u).2 ⟨κ, hκ, hu_mod_le⟩
  have htend := (tendsto_varSeqNorm_of_monotone hu_mem hv_nonneg hv_mono hv_tendsto).2
  have hu_norm_le : varSeqNorm p hp u ≤ L :=
    le_of_tendsto htend (Eventually.of_forall hv_norm_le)
  exact ⟨hu_mem, (ENNReal.ofReal_le_ofReal hu_norm_le).trans_eq hL_eq⟩

/-- Real-valued Fatou's lemma for the Luxemburg norm: if `∀ n : ℤ, 1 ≤ p n`, `uSeq k` are
nonnegative in `ℓ^{p(·)}(ℤ)` converging pointwise to `u`, and
`∃ M, ∀ k, varSeqNorm p hp (uSeq k) ≤ M`, then `u ∈ ℓ^{p(·)}(ℤ)` and
`varSeqNorm p hp u ≤ Filter.liminf (fun k ↦ varSeqNorm p hp (uSeq k)) atTop`. -/
theorem varSeqNorm_le_liminf {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {uSeq : ℕ → ℤ → ℝ} {u : ℤ → ℝ}
    (hu_nonneg : ∀ k n, 0 ≤ uSeq k n) (hu_mem : ∀ k, MemVarSeqSpace p hp (uSeq k))
    (hu_tendsto : ∀ n, Tendsto (fun k ↦ uSeq k n) atTop (𝓝 (u n)))
    (hbdd : ∃ M : ℝ, ∀ k, varSeqNorm p hp (uSeq k) ≤ M) :
    MemVarSeqSpace p hp u ∧
      varSeqNorm p hp u ≤ Filter.liminf (fun k ↦ varSeqNorm p hp (uSeq k)) atTop := by
  rcases hbdd with ⟨M, hM⟩
  have hlim_le :
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (varSeqNorm p hp (uSeq k))) atTop ≤
        ENNReal.ofReal M :=
    Filter.liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hM k))
      (by isBoundedDefault)
  have hlim_lt :
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (varSeqNorm p hp (uSeq k))) atTop < ⊤ :=
    hlim_le.trans_lt ENNReal.ofReal_lt_top
  have hpair := memVarSeqSpace_and_varSeqNorm_le_liminf hu_nonneg hu_mem hu_tendsto hlim_lt
  refine ⟨hpair.1, ?_⟩
  let f : ℕ → ℝ := fun k ↦ varSeqNorm p hp (uSeq k)
  set L : ℝ := Filter.liminf f atTop
  have hS_bdd : BddAbove {a : ℝ | ∀ᶠ k : ℕ in atTop, a ≤ f k} := by
    refine ⟨M, fun a ha ↦ ?_⟩
    obtain ⟨k, hk⟩ := ha.exists
    exact hk.trans (hM k)
  have hL0 : 0 ≤ L := by
    rw [show L = sSup {a : ℝ | ∀ᶠ k : ℕ in atTop, a ≤ f k} from Filter.liminf_eq]
    exact le_csSup hS_bdd (Eventually.of_forall fun k ↦ varSeqNorm_nonneg p hp (uSeq k))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq : ∃ᶠ k : ℕ in atTop, f k < L + ε := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : ∀ᶠ k : ℕ in atTop, L + ε ≤ f k := hnot.mono fun _ hk ↦ not_lt.1 hk
    have hle : L + ε ≤ L := by
      rw [show L = sSup {a : ℝ | ∀ᶠ k : ℕ in atTop, a ≤ f k} from Filter.liminf_eq]
      exact le_csSup hS_bdd hev
    linarith
  have hlim_enn :
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (f k)) atTop ≤ ENNReal.ofReal (L + ε) :=
    Filter.liminf_le_of_frequently_le
      (hfreq.mono fun _ hk ↦ ENNReal.ofReal_le_ofReal hk.le) (by isBoundedDefault)
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hL0 hε.le)).1 (hpair.2.trans hlim_enn)

/-! ### 6. Unit-Sphere Attainment, Norm–Modular Comparisons, and Helpers (Lemmas 3.6–3.8) -/

/-- Unit-ball modular bound at the Luxemburg norm: if `0 < varSeqNorm p hp a`, then
`varSeqModular p hp (fun k ↦ a k / varSeqNorm p hp a) ≤ 1`. -/
theorem varSeqModular_div_varSeqNorm_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {a : ℤ → ℝ} (hpos : 0 < varSeqNorm p hp a) :
    varSeqModular p hp (fun k ↦ a k / varSeqNorm p hp a) ≤ 1 := by
  rw [varSeqNorm_def] at hpos ⊢
  rw [varSeqModular_def, ← inv_smul_eq_div]
  exact MusielakOrliczSeq.seqModular_div_luxemburgNorm_le_one hpos

/-- Unit-sphere modular attainment: if `p ∈ 𝒮`, `a ∈ ℓ^{p(·)}(ℤ)`, and `a ≠ 0`, then
`varSeqModular p hp (fun k ↦ a k / varSeqNorm p hp a) = 1`. -/
theorem varSeqModular_div_varSeqNorm_eq_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a) (hne : a ≠ 0) :
    varSeqModular p hp (fun k ↦ a k / varSeqNorm p hp a) = 1 := by
  have hNpos : 0 < varSeqNorm p hp a := (varSeqNorm_pos_iff ha).2 hne
  set N : ℝ := varSeqNorm p hp a
  have hle : varSeqModular p hp (fun k ↦ a k / N) ≤ 1 :=
    varSeqModular_div_varSeqNorm_le_one hNpos
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hfin : varSeqModular p hp (fun k ↦ a k / N) ≠ ⊤ :=
    (hlt.trans ENNReal.one_lt_top).ne
  set r : ℝ := (varSeqModular p hp (fun k ↦ a k / N)).toReal
  have hr_eq : ENNReal.ofReal r = varSeqModular p hp (fun k ↦ a k / N) :=
    ENNReal.ofReal_toReal hfin
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr0 fun hr_zero ↦ hne ?_
    have hmod0 : varSeqModular p hp (fun k ↦ a k / N) = 0 := by
      rw [← hr_eq, ← hr_zero, ENNReal.ofReal_zero]
    have hdiv0 := varSeqModular_eq_zero_iff.1 hmod0
    exact funext fun k ↦ div_eq_zero_iff.1 (hdiv0 k) |>.resolve_right hNpos.ne'
  have hr1 : r < 1 := by
    have hlt_real : ENNReal.ofReal r < ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one, hr_eq] using hlt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hlt_real
  have hsup_pos : 0 < varExpSup p :=
    zero_lt_one.trans_le ((one_le_varExpInf hp_bdd).trans (varExpInf_le_varExpSup hp_bdd))
  set c : ℝ := r⁻¹ ^ (1 / varExpSup p)
  have hc1 : 1 < c :=
    Real.one_lt_rpow ((one_lt_inv₀ hr_pos).2 hr1) (one_div_pos.2 hsup_pos)
  have hcpow : c ^ varExpSup p = r⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_mul (inv_nonneg.2 hr0), one_div_mul_cancel hsup_pos.ne', Real.rpow_one]
  set lam : ℝ := N / c
  have hlam_pos : 0 < lam := div_pos hNpos (zero_lt_one.trans hc1)
  have hlam_lt : lam < N := div_lt_self hNpos hc1
  have hscale : (fun k ↦ a k / lam) = c • (fun k ↦ a k / N) := by
    ext k
    simp only [lam, Pi.smul_apply, smul_eq_mul, div_div_eq_mul_div, mul_comm c (a k),
      ← mul_div_assoc]
  have hmod_lam : varSeqModular p hp (fun k ↦ a k / lam) ≤ 1 := by
    rw [hscale]
    refine (varSeqModular_smul_of_one_le hp_bdd hc1.le _).2.trans ?_
    rw [← hr_eq, hcpow, ← ENNReal.ofReal_mul (inv_nonneg.2 hr0), inv_mul_cancel₀ hr_pos.ne',
      ENNReal.ofReal_one]
  exact not_le_of_gt hlam_lt ((varSeqNorm_le_iff ha hlam_pos).2 hmod_lam)

/-- Modular–norm comparison on the unit ball (`ℝ≥0∞`-valued): if `a ∈ ℓ^{p(·)}(ℤ)` and
`varSeqNorm p hp a ≤ 1`, then `varSeqModular p hp a ≤ ENNReal.ofReal (varSeqNorm p hp a)`. -/
theorem varSeqModular_le_varSeqNorm_of_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a) (hle : varSeqNorm p hp a ≤ 1) :
    varSeqModular p hp a ≤ ENNReal.ofReal (varSeqNorm p hp a) := by
  rw [varSeqModular_def, varSeqNorm_def]
  rw [memVarSeqSpace_def] at ha
  rw [varSeqNorm_def] at hle
  exact MusielakOrliczSeq.seqModular_le_luxemburgNorm ha hle

/-- Real-valued modular–norm comparison on the unit ball: if `a ∈ ℓ^{p(·)}(ℤ)` and
`varSeqNorm p hp a ≤ 1`, then `(varSeqModular p hp a).toReal ≤ varSeqNorm p hp a`. -/
theorem varSeqModular_toReal_le_varSeqNorm_of_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a) (hle : varSeqNorm p hp a ≤ 1) :
    (varSeqModular p hp a).toReal ≤ varSeqNorm p hp a := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (varSeqModular_le_varSeqNorm_of_le_one ha hle)
  rwa [ENNReal.toReal_ofReal (varSeqNorm_nonneg p hp a)] at h

/-- Norm–modular comparison outside the open unit ball (`ℝ≥0∞`-valued): if `p ∈ 𝒮` and
`1 ≤ varSeqNorm p hp a`, then `ENNReal.ofReal (varSeqNorm p hp a) ≤ varSeqModular p hp a`. -/
theorem varSeqNorm_le_varSeqModular_of_one_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hge : 1 ≤ varSeqNorm p hp a) :
    ENNReal.ofReal (varSeqNorm p hp a) ≤ varSeqModular p hp a := by
  set N : ℝ := varSeqNorm p hp a
  have hNpos : 0 < N := zero_lt_one.trans_le hge
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos hNpos
  have hne : a ≠ 0 := (varSeqNorm_pos_iff ha).1 hNpos
  have hunit : varSeqModular p hp (fun k ↦ a k / N) = 1 :=
    varSeqModular_div_varSeqNorm_eq_one hp_bdd ha hne
  have ha_eq : a = N • (fun k ↦ a k / N) := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  have h1 : ENNReal.ofReal (N ^ varExpInf p) ≤ varSeqModular p hp a := by
    have hsmul := (varSeqModular_smul_of_one_le (hp := hp) hp_bdd hge (fun k ↦ a k / N)).1
    rwa [← ha_eq, hunit, mul_one] at hsmul
  have hpow : N ≤ N ^ varExpInf p := by
    calc
      N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ varExpInf p := Real.rpow_le_rpow_of_exponent_le hge (one_le_varExpInf hp_bdd)
  exact (ENNReal.ofReal_le_ofReal hpow).trans h1

/-- Real-valued norm–modular comparison outside the open unit ball: if `p ∈ 𝒮` and
`1 ≤ varSeqNorm p hp a`, then `varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal`. -/
theorem varSeqNorm_le_varSeqModular_toReal_of_one_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hge : 1 ≤ varSeqNorm p hp a) :
    varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal := by
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos (zero_lt_one.trans_le hge)
  have hfin : varSeqModular p hp a ≠ ⊤ :=
    ((memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd a).1 ha).ne
  have h := ENNReal.toReal_mono hfin (varSeqNorm_le_varSeqModular_of_one_le hp_bdd hge)
  rwa [ENNReal.toReal_ofReal (varSeqNorm_nonneg p hp a)] at h

private lemma modular_rpow_sandwich {N e₁ e₂ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    {M : ℝ≥0∞} (hM_fin : M ≠ ⊤) (hN0 : 0 ≤ N)
    (h1 : ENNReal.ofReal (N ^ e₁) ≤ M) (h2 : M ≤ ENNReal.ofReal (N ^ e₂)) :
    M.toReal ^ (1 / e₂) ≤ N ∧ N ≤ M.toReal ^ (1 / e₁) := by
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hMeq : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hM_fin
  have h1' : N ^ e₁ ≤ M.toReal := (ENNReal.ofReal_le_ofReal_iff hM0).1 (h1.trans_eq hMeq.symm)
  have h2' : M.toReal ≤ N ^ e₂ :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hN0 e₂)).1 (hMeq.trans_le h2)
  constructor
  · exact (Real.rpow_le_rpow hM0 h2' (one_div_nonneg.2 he₂.le)).trans_eq
      (by rw [← Real.rpow_mul hN0, mul_one_div_cancel he₂.ne', Real.rpow_one])
  · exact le_trans
      (by rw [← Real.rpow_mul hN0, mul_one_div_cancel he₁.ne', Real.rpow_one])
      (Real.rpow_le_rpow (Real.rpow_nonneg hN0 e₁) h1' (one_div_nonneg.2 he₁.le))

/-- `ℝ≥0∞`-valued power comparison between norm and modular outside the closed unit ball: if
`p ∈ 𝒮` and `1 < varSeqNorm p hp a`, then
`ρ_{p(·)}(a)^{1/p_+} ≤ ENNReal.ofReal (‖a‖) ≤ ρ_{p(·)}(a)^{1/p_-}`. -/
theorem varSeqNorm_rpow_bounds_of_one_lt_ennreal {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hgt : 1 < varSeqNorm p hp a) :
    varSeqModular p hp a ^ (1 / varExpSup p) ≤ ENNReal.ofReal (varSeqNorm p hp a) ∧
      ENNReal.ofReal (varSeqNorm p hp a) ≤ varSeqModular p hp a ^ (1 / varExpInf p) := by
  set N : ℝ := varSeqNorm p hp a
  have hNpos : 0 < N := zero_lt_one.trans hgt
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos hNpos
  have hne : a ≠ 0 := (varSeqNorm_pos_iff ha).1 hNpos
  have hunit : varSeqModular p hp (fun k ↦ a k / N) = 1 :=
    varSeqModular_div_varSeqNorm_eq_one hp_bdd ha hne
  have ha_eq : a = N • (fun k ↦ a k / N) := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hNpos.ne']
  have hsmul := varSeqModular_smul_of_one_le (hp := hp) hp_bdd hgt.le (fun k ↦ a k / N)
  simp_rw [← ha_eq, hunit, mul_one] at hsmul
  have hinf_pos : 0 < varExpInf p := zero_lt_one.trans_le (one_le_varExpInf hp_bdd)
  have hsup_pos : 0 < varExpSup p := hinf_pos.trans_le (varExpInf_le_varExpSup hp_bdd)
  have hfin : varSeqModular p hp a ≠ ⊤ :=
    ((memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd a).1 ha).ne
  have hreal := modular_rpow_sandwich hinf_pos hsup_pos hfin hNpos.le hsmul.1 hsmul.2
  have h1 := ENNReal.ofReal_le_ofReal hreal.1
  have h2 := ENNReal.ofReal_le_ofReal hreal.2
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hsup_pos.le),
    ENNReal.ofReal_toReal hfin] at h1
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hinf_pos.le),
    ENNReal.ofReal_toReal hfin] at h2
  exact ⟨h1, h2⟩

/-- Power comparison between norm and modular outside the closed unit ball: if `p ∈ 𝒮` and
`1 < varSeqNorm p hp a`, then
`(varSeqModular p hp a).toReal ^ (1 / varExpSup p) ≤ varSeqNorm p hp a` and
`varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal ^ (1 / varExpInf p)`. -/
theorem varSeqNorm_rpow_bounds_of_one_lt {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hgt : 1 < varSeqNorm p hp a) :
    (varSeqModular p hp a).toReal ^ (1 / varExpSup p) ≤ varSeqNorm p hp a ∧
      varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal ^ (1 / varExpInf p) := by
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos (zero_lt_one.trans hgt)
  have hfin : varSeqModular p hp a ≠ ⊤ :=
    ((memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd a).1 ha).ne
  have hinf_pos : 0 < varExpInf p := zero_lt_one.trans_le (one_le_varExpInf hp_bdd)
  have hsup_pos : 0 < varExpSup p := hinf_pos.trans_le (varExpInf_le_varExpSup hp_bdd)
  obtain ⟨h1, h2⟩ := varSeqNorm_rpow_bounds_of_one_lt_ennreal hp_bdd hgt
  have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have h2' :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hinf_pos.le) hfin) h2
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (varSeqNorm_nonneg p hp a)] at h1' h2'
  exact ⟨h1', h2'⟩

/-- `ℝ≥0∞`-valued power comparison between norm and modular inside the unit ball: if `p ∈ 𝒮` and
`0 < varSeqNorm p hp a ≤ 1`, then
`ρ_{p(·)}(a)^{1/p_-} ≤ ENNReal.ofReal (‖a‖) ≤ ρ_{p(·)}(a)^{1/p_+}`. -/
theorem varSeqNorm_rpow_bounds_of_le_one_ennreal {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hpos : 0 < varSeqNorm p hp a)
    (hle : varSeqNorm p hp a ≤ 1) :
    varSeqModular p hp a ^ (1 / varExpInf p) ≤ ENNReal.ofReal (varSeqNorm p hp a) ∧
      ENNReal.ofReal (varSeqNorm p hp a) ≤ varSeqModular p hp a ^ (1 / varExpSup p) := by
  set N : ℝ := varSeqNorm p hp a
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos hpos
  have hne : a ≠ 0 := (varSeqNorm_pos_iff ha).1 hpos
  have hunit : varSeqModular p hp (fun k ↦ a k / N) = 1 :=
    varSeqModular_div_varSeqNorm_eq_one hp_bdd ha hne
  have ha_eq : a = N • (fun k ↦ a k / N) := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  have hsmul := varSeqModular_smul_of_le_one (hp := hp) hp_bdd hpos hle (fun k ↦ a k / N)
  simp_rw [← ha_eq, hunit, mul_one] at hsmul
  have hinf_pos : 0 < varExpInf p := zero_lt_one.trans_le (one_le_varExpInf hp_bdd)
  have hsup_pos : 0 < varExpSup p := hinf_pos.trans_le (varExpInf_le_varExpSup hp_bdd)
  have hfin : varSeqModular p hp a ≠ ⊤ :=
    ((memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd a).1 ha).ne
  have hreal := modular_rpow_sandwich hsup_pos hinf_pos hfin hpos.le hsmul.1 hsmul.2
  have h1 := ENNReal.ofReal_le_ofReal hreal.1
  have h2 := ENNReal.ofReal_le_ofReal hreal.2
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hinf_pos.le),
    ENNReal.ofReal_toReal hfin] at h1
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.2 hsup_pos.le),
    ENNReal.ofReal_toReal hfin] at h2
  exact ⟨h1, h2⟩

/-- Power comparison between norm and modular inside the unit ball: if `p ∈ 𝒮` and
`0 < varSeqNorm p hp a ≤ 1`, then
`(varSeqModular p hp a).toReal ^ (1 / varExpInf p) ≤ varSeqNorm p hp a` and
`varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal ^ (1 / varExpSup p)`. -/
theorem varSeqNorm_rpow_bounds_of_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (hpos : 0 < varSeqNorm p hp a)
    (hle : varSeqNorm p hp a ≤ 1) :
    (varSeqModular p hp a).toReal ^ (1 / varExpInf p) ≤ varSeqNorm p hp a ∧
      varSeqNorm p hp a ≤ (varSeqModular p hp a).toReal ^ (1 / varExpSup p) := by
  have ha : MemVarSeqSpace p hp a := memVarSeqSpace_of_varSeqNorm_pos hpos
  have hfin : varSeqModular p hp a ≠ ⊤ :=
    ((memVarSeqSpace_iff_varSeqModular_lt_top hp_bdd a).1 ha).ne
  have hinf_pos : 0 < varExpInf p := zero_lt_one.trans_le (one_le_varExpInf hp_bdd)
  have hsup_pos : 0 < varExpSup p := hinf_pos.trans_le (varExpInf_le_varExpSup hp_bdd)
  obtain ⟨h1, h2⟩ := varSeqNorm_rpow_bounds_of_le_one_ennreal hp_bdd hpos hle
  have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have h2' :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hsup_pos.le) hfin) h2
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (varSeqNorm_nonneg p hp a)] at h1' h2'
  exact ⟨h1', h2'⟩

/-! ### 7. Coordinate Bounds, `p_+`-Summability, and Helpers -/

/-- Coordinatewise bound: for `a ∈ MemVarSeqSpace p hp`, `|a k| ≤ varSeqNorm p hp a` for all
`k : ℤ`. -/
theorem abs_le_varSeqNorm {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) (k : ℤ) : |a k| ≤ varSeqNorm p hp a := by
  rw [memVarSeqSpace_def] at ha
  have h := MusielakOrliczSeq.norm_coord_le_inv_one_mul_luxemburgNorm ha k
  rw [Real.norm_eq_abs, varExpOrlicz_apply, MusielakOrliczSeq.OrliczFun.inv_power_one, one_mul]
    at h
  exact h

/-- Unit-ball coordinate bound: if `a ∈ MemVarSeqSpace p hp` and `varSeqNorm p hp a ≤ 1`, then
`|a k| ≤ 1` for all `k : ℤ`. -/
theorem abs_le_one_of_varSeqNorm_le_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a : ℤ → ℝ}
    (ha : MemVarSeqSpace p hp a) (hle : varSeqNorm p hp a ≤ 1) (k : ℤ) : |a k| ≤ 1 :=
  (abs_le_varSeqNorm ha k).trans hle

/-- Downstream `ℓ^{p_+}(ℤ)` summability helper: if `p ∈ 𝒮` and `a ∈ ℓ^{p(·)}(ℤ)`, then
`k ↦ |a k| ^ varExpSup p` is summable over `ℤ`. -/
theorem summable_rpow_sup_of_memVarSeqSpace {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) {a : ℤ → ℝ} (ha : MemVarSeqSpace p hp a) :
    Summable (fun k : ℤ ↦ |a k| ^ varExpSup p) := by
  set M : ℝ := max 1 (varSeqNorm p hp a)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hb_mem : MemVarSeqSpace p hp (M⁻¹ • a) := ha.smul M⁻¹
  have hb_sum : Summable (fun k : ℤ ↦ |(M⁻¹ • a) k| ^ p k) :=
    (memVarSeqSpace_iff_summable_rpow hp_bdd (M⁻¹ • a)).1 hb_mem
  have hb_rpow_sum : Summable (fun k : ℤ ↦ |(M⁻¹ • a) k| ^ varExpSup p) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun k ↦ ?_) hb_sum
    have hk_le1 : |(M⁻¹ • a) k| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hM0), inv_mul_eq_div]
      exact (div_le_one hM0).2 ((abs_le_varSeqNorm ha k).trans (le_max_right 1 _))
    rcases eq_or_lt_of_le (abs_nonneg ((M⁻¹ • a) k)) with hk0 | hkpos
    · have hsup_ne : varExpSup p ≠ 0 :=
        (zero_lt_one.trans_le ((one_le_varExpInf hp_bdd).trans (varExpInf_le_varExpSup hp_bdd))).ne'
      have hpk_ne : p k ≠ 0 := (zero_lt_one.trans_le (hp k)).ne'
      rw [← hk0, Real.zero_rpow hsup_ne, Real.zero_rpow hpk_ne]
    · exact Real.rpow_le_rpow_of_exponent_ge hkpos hk_le1 (le_varExpSup hp_bdd k)
  refine (hb_rpow_sum.mul_left (M ^ varExpSup p)).congr fun k ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hM0),
    Real.mul_rpow (inv_nonneg.2 hM0.le) (abs_nonneg (a k)), ← mul_assoc,
    ← Real.mul_rpow hM0.le (inv_nonneg.2 hM0.le), mul_inv_cancel₀ hM0.ne', Real.one_rpow, one_mul]

/-- Every finite-support indicator `(s : Set ℤ).indicator a` belongs to `MemVarSeqSpace p hp`. -/
theorem memVarSeqSpace_indicator_finset (p : ℤ → ℝ) (hp : ∀ n : ℤ, 1 ≤ p n) (s : Finset ℤ)
    (a : ℤ → ℝ) : MemVarSeqSpace p hp ((s : Set ℤ).indicator a) := by
  rw [memVarSeqSpace_iff]
  refine ⟨1, zero_lt_one, ?_⟩
  rw [varSeqModular_eq_tsum]
  have hsupport : ∀ k ∉ s, ENNReal.ofReal (|((s : Set ℤ).indicator a) k / 1| ^ p k) = 0 := by
    intro k hk
    rw [Set.indicator_of_notMem (by simpa only [Finset.mem_coe] using hk), zero_div, abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le (hp k)).ne', ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupport]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Membership transfer under pointwise bound `|a k| ≤ b k`. -/
theorem memVarSeqSpace_of_abs_le {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n} {a b : ℤ → ℝ}
    (hab : ∀ k : ℤ, |a k| ≤ b k) (hb : MemVarSeqSpace p hp b) :
    MemVarSeqSpace p hp a :=
  hb.mono_abs fun k ↦ (hab k).trans (le_abs_self (b k))

/-- Membership transfer under scaled pointwise bound `|a k| ≤ C * |b k|`. -/
theorem memVarSeqSpace_of_abs_le_const_mul {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    {a b : ℤ → ℝ} {C : ℝ} (hab : ∀ k : ℤ, |a k| ≤ C * |b k|)
    (hb : MemVarSeqSpace p hp b) : MemVarSeqSpace p hp a := by
  refine (hb.smul C).mono_abs fun k ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (hab k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg (b k)))

/-! ### 8. Intended-Domain Non-Vacuity Witnesses -/

private lemma one_le_log_exp_add_abs_var (n : ℤ) :
    1 ≤ Real.log (Real.exp 1 + |(n : ℝ)|) := by
  nth_rw 1 [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg _))

/-- Positive exponent witness: `n ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹` belongs to
`IsBoundedExponent`. -/
theorem isBoundedExponent_two_add_inv_log :
    IsBoundedExponent (fun n : ℤ ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹) := by
  rw [isBoundedExponent_iff]
  refine ⟨fun n ↦ ?_, ⟨3, fun _ ⟨n, hn⟩ ↦ ?_⟩⟩
  · have hpos : 0 ≤ (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_abs_var n))
    linarith
  · rw [← hn]
    have hinv : (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_log_exp_add_abs_var n)
    linarith

/-- Positive `LH_∞(ℤ)` witness: `n ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹` satisfies
`IsLogHolderInfty`. -/
theorem isLogHolderInfty_two_add_inv_log :
    IsLogHolderInfty (fun n : ℤ ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹) := by
  rw [isLogHolderInfty_iff]
  refine ⟨1, 2, isLogHolderInftyWith_iff.2 ⟨zero_lt_one, zero_lt_two, fun n ↦ ?_⟩⟩
  have hlog : 0 < Real.log (Real.exp 1 + |(n : ℝ)|) :=
    zero_lt_one.trans_le (one_le_log_exp_add_abs_var n)
  rw [add_sub_cancel_left, abs_of_pos (inv_pos.mpr hlog), one_div]

/-- General positive membership witness: when `p ∈ 𝒮` and `1 < varExpInf p`, the sequence
`n ↦ (1 + |(n : ℝ)|)⁻¹` belongs to `MemVarSeqSpace p hp`. -/
theorem memVarSeqSpace_inv_one_add_abs_of_one_lt_varExpInf {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) (hinf : 1 < varExpInf p) :
    MemVarSeqSpace p hp (fun n : ℤ ↦ (1 + |(n : ℝ)|)⁻¹) := by
  rw [memVarSeqSpace_iff_summable_rpow hp_bdd]
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow hinf) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hpos : 0 < 1 + |(n : ℝ)| := by positivity
  have hle1 : |(1 + |(n : ℝ)|)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hpos_abs : 0 < |(1 + |(n : ℝ)|)⁻¹| := abs_pos.mpr (inv_ne_zero hpos.ne')
  have h1 : |(1 + |(n : ℝ)|)⁻¹| ^ p n ≤ |(1 + |(n : ℝ)|)⁻¹| ^ varExpInf p :=
    Real.rpow_le_rpow_of_exponent_ge hpos_abs hle1 (varExpInf_le hp_bdd n)
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2 : |(1 + |(n : ℝ)|)⁻¹| ^ varExpInf p ≤ |(n : ℝ)| ^ (-varExpInf p) := by
    rw [abs_of_pos (inv_pos.mpr hpos), Real.inv_rpow hpos.le,
      Real.rpow_neg hn_pos.le, inv_le_inv₀ (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.rpow_le_rpow hn_pos.le (by linarith) (zero_le_one.trans (one_le_varExpInf hp_bdd))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) (p n))]
  exact h1.trans h2

/-- Intended-domain sequence witness: `n ↦ (1 + |(n : ℝ)|)⁻¹` belongs to `ℓ^{p(·)}(ℤ)` for the
non-constant `LH_∞(ℤ)` exponent `p n = 2 + (log (e + |n|))⁻¹`. -/
theorem memVarSeqSpace_inv_one_add_abs :
    MemVarSeqSpace
      (fun n : ℤ ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹)
      (one_le_p_of_isBoundedExponent isBoundedExponent_two_add_inv_log)
      (fun n : ℤ ↦ (1 + |(n : ℝ)|)⁻¹) := by
  have hinf : 1 < varExpInf (fun n : ℤ ↦ 2 + (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹) := by
    rw [varExpInf_def]
    refine lt_of_lt_of_le one_lt_two ?_
    refine le_csInf (Set.range_nonempty _) fun _ ⟨n, hn⟩ ↦ ?_
    rw [← hn]
    have hpos : 0 ≤ (Real.log (Real.exp 1 + |(n : ℝ)|))⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans (one_le_log_exp_add_abs_var n))
    linarith
  exact memVarSeqSpace_inv_one_add_abs_of_one_lt_varExpInf isBoundedExponent_two_add_inv_log hinf

/-- Negative witness: for any `p ∈ 𝒮`, the constant sequence `1` does not belong to
`MemVarSeqSpace p hp`. -/
theorem not_memVarSeqSpace_const_one {p : ℤ → ℝ} {hp : ∀ n : ℤ, 1 ≤ p n}
    (hp_bdd : IsBoundedExponent p) : ¬ MemVarSeqSpace p hp (fun _ : ℤ ↦ (1 : ℝ)) := by
  intro hmem
  rw [memVarSeqSpace_iff] at hmem
  rcases hmem with ⟨ρ, hρ, hmod⟩
  rw [varSeqModular_lt_top_iff_summable] at hmod
  set c : ℝ := min (1 / ρ) 1
  have hc_pos : 0 < c := lt_min (one_div_pos.2 hρ) zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_le_inv : c ≤ |(1 : ℝ) / ρ| := by
    rw [abs_of_pos (one_div_pos.2 hρ)]
    exact min_le_left _ _
  have hconst_sum : Summable (fun _ : ℤ ↦ c ^ varExpSup p) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg hc_pos.le _) (fun n ↦ ?_) hmod
    have h1 : c ^ varExpSup p ≤ c ^ p n :=
      Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le1 (le_varExpSup hp_bdd n)
    have h2 : c ^ p n ≤ |(1 : ℝ) / ρ| ^ p n :=
      Real.rpow_le_rpow hc_pos.le hc_le_inv (zero_le_one.trans (hp n))
    exact h1.trans h2
  exact (Real.rpow_pos_of_pos hc_pos (varExpSup p)).ne' ((summable_const_iff _).1 hconst_sum)

end Papers.arxiv_2204_04331
