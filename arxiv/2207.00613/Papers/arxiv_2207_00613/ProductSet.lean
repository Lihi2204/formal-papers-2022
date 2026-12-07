module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Anshelevich, Austin Pritchett,
   "Product of exponentials concentrates around the exponential of the sum", arXiv:2207.00613v2,
   https://arxiv.org/abs/2207.00613. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2207_00613.MainResult
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous Extension to Monotone Functions and the Closure Set of Exponential Products

Formalization of `Remark:Increasing` and Appendix Section A (`Sec:Set`: `The set of products`)
of Michael Anshelevich and Austin Pritchett, *Product of exponentials concentrates around the
exponential of the sum* (`arXiv:2207.00613v2`, `Revision3-arXiv.tex`, lines 474–481 and 715–811).

## Main declarations & source correspondence

* `Revision3-arXiv.tex:475-479` (`Remark:Increasing`): `MonotoneUnitFun`, `l1Dist`,
  `wordStepUnitFun`, `subdivideWord2`, `wordExpProd_subdivideWord2`,
  `norm_wordExpProd_sub_le_l1Dist`, `discretizeMonotone`, `l1Dist_discretizeMonotone_le`,
  `extendedWordExpProd`, `extendedWordExpProd_wordStepUnitFun`,
  `norm_extendedWordExpProd_sub_le`, `tendsto_wordExpProd_of_tendsto_l1Dist`.
* `Revision3-arXiv.tex:719-723` (`Sec:Set`): `productClosureSet`, `isClosed_productClosureSet`,
  `isBounded_productClosureSet`, `isCompact_productClosureSet`, `isConnected_productClosureSet`,
  `isConnected_matrix_productClosureSet`, `det_eq_on_productClosureSet`.
* `Revision3-arXiv.tex:740-742`: `erratum_remark_stepFun_value_counterexample` (`L_w` prose value
  `h_i(w)` vs `h_i(w) / n`; see `README.md#formalization-notes`).
* `Revision3-arXiv.tex:745-798`: `matE12`, `matE11`, `wordExpProd_matE12_matE11`,
  `extendedWordExpProd_matE12_matE11`, `exp_matE12_mul_exp_matE11`, `exp_matE11_mul_exp_matE12`,
  `productClosureSet_matE12_matE11`.
* `Revision3-arXiv.tex:797-810`: `exp_mul_exp_of_commute_commutator`,
  `wordExpProd_of_commute_commutator`, `extendedWordExpProd_of_commute_commutator`,
  `productClosureSet_of_commute_commutator`, `exp_conj_of_commutator_smul`,
  `exp_conj_of_commutator_smul_complex`, `commutator_upperTriangular_diagonal`.
-/

public section

namespace Papers.arxiv_2207_00613

open Finset Filter MeasureTheory Topology

/-! ### Monotone unit functions, `L¹` distance, and word embedding -/

/-- A non-decreasing function on `[0, 1]` valued in `[0, 1]`. -/
@[ext]
structure MonotoneUnitFun : Type where
  /-- Underlying function on `Set.Icc (0 : ℝ) 1`. -/
  toFun : Set.Icc (0 : ℝ) 1 → ℝ
  /-- All values lie in `[0, 1]`. -/
  mem_Icc : ∀ x : Set.Icc (0 : ℝ) 1, toFun x ∈ Set.Icc (0 : ℝ) 1
  /-- Monotonicity on `[0, 1]`. -/
  monotone' : Monotone toFun

namespace MonotoneUnitFun

/-- Canonical monotone extension of `L : MonotoneUnitFun` to `ℝ`, equal to `0` on `(-∞, 0)` and
`1` on `(1, ∞)`. -/
noncomputable def extend (L : MonotoneUnitFun) (x : ℝ) : ℝ :=
  if hx0 : x < 0 then 0
  else if hx1 : 1 < x then 1 else L.toFun ⟨x, not_lt.mp hx0, not_lt.mp hx1⟩

theorem extend_def (L : MonotoneUnitFun) (x : ℝ) : L.extend x = if hx0 : x < 0 then 0
    else if hx1 : 1 < x then 1 else L.toFun ⟨x, not_lt.mp hx0, not_lt.mp hx1⟩ := by rfl

@[simp] theorem extend_of_mem_Icc (L : MonotoneUnitFun) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    L.extend x = L.toFun ⟨x, hx⟩ := by simp [extend, not_lt.mpr hx.1, not_lt.mpr hx.2]

@[simp] theorem extend_of_lt_zero (L : MonotoneUnitFun) {x : ℝ} (hx : x < 0) : L.extend x = 0 := by
  simp [extend, hx]

@[simp] theorem extend_of_one_lt (L : MonotoneUnitFun) {x : ℝ} (hx : 1 < x) : L.extend x = 1 := by
  simp [extend, not_lt.mpr (by linarith : 0 ≤ x), hx]

theorem extend_nonneg (L : MonotoneUnitFun) (x : ℝ) : 0 ≤ L.extend x := by
  rw [extend_def]; split_ifs <;> [exact le_rfl; exact zero_le_one; exact (L.mem_Icc _).1]

theorem extend_le_one (L : MonotoneUnitFun) (x : ℝ) : L.extend x ≤ 1 := by
  rw [extend_def]; split_ifs <;> [exact zero_le_one; exact le_rfl; exact (L.mem_Icc _).2]

theorem extend_monotone (L : MonotoneUnitFun) : Monotone L.extend := fun _ _ hxy ↦ by
  rw [extend_def, extend_def]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | exact (L.mem_Icc _).1 |
    exact (L.mem_Icc _).2 | exact L.monotone' hxy | (exfalso; linarith)

theorem extend_measurable (L : MonotoneUnitFun) : Measurable L.extend :=
  L.extend_monotone.measurable

/-- Constant function in `MonotoneUnitFun` with value `c ∈ [0, 1]`. -/
def const (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : MonotoneUnitFun where
  toFun _ := c; mem_Icc _ := hc; monotone' _ _ _ := le_rfl

@[simp] theorem const_toFun (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (x : Set.Icc (0 : ℝ) 1) :
    (const c hc).toFun x = c := by rfl

/-- Default element of `MonotoneUnitFun` given by the constant zero function. -/
instance instInhabitedMonotoneUnitFun : Inhabited MonotoneUnitFun :=
  ⟨const 0 ⟨le_rfl, zero_le_one⟩⟩

/-- Convex combination `(1 - t) • L₀ + t • L₁` in `MonotoneUnitFun` for `t ∈ [0, 1]`. -/
def convexCombo (L₀ L₁ : MonotoneUnitFun) (t : Set.Icc (0 : ℝ) 1) : MonotoneUnitFun where
  toFun x := (1 - t.1) * L₀.toFun x + t.1 * L₁.toFun x
  mem_Icc x := by
    have h0 := L₀.mem_Icc x; have h1 := L₁.mem_Icc x
    constructor <;> nlinarith [t.2.1, t.2.2, h0.1, h0.2, h1.1, h1.2]
  monotone' _ _ hxy := add_le_add
    (mul_le_mul_of_nonneg_left (L₀.monotone' hxy) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left (L₁.monotone' hxy) t.2.1)

@[simp] theorem convexCombo_toFun (L₀ L₁ : MonotoneUnitFun) (t x : Set.Icc (0 : ℝ) 1) :
    (convexCombo L₀ L₁ t).toFun x = (1 - t.1) * L₀.toFun x + t.1 * L₁.toFun x := by rfl

theorem convexCombo_zero (L₀ L₁ : MonotoneUnitFun) :
    convexCombo L₀ L₁ ⟨0, le_rfl, zero_le_one⟩ = L₀ := by ext x; simp

theorem convexCombo_one (L₀ L₁ : MonotoneUnitFun) :
    convexCombo L₀ L₁ ⟨1, zero_le_one, le_rfl⟩ = L₁ := by ext x; simp

end MonotoneUnitFun

private lemma intervalIntegrable_abs_extend_sub (L₁ L₂ : MonotoneUnitFun) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x ↦ |L₁.extend x - L₂.extend x|) volume a b := by
  have hint : IntegrableOn (fun x ↦ |L₁.extend x - L₂.extend x|) (Set.Icc (0 : ℝ) 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
      (L₁.extend_measurable.sub L₂.extend_measurable).norm.aestronglyMeasurable ?_
    filter_upwards with x; rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> linarith [L₁.extend_nonneg x, L₁.extend_le_one x,
      L₂.extend_nonneg x, L₂.extend_le_one x]
  exact intervalIntegrable_iff.mpr (hint.mono_set
    fun _ hx ↦ ⟨le_trans (le_min ha.1 hb.1) hx.1.le, le_trans hx.2 (max_le ha.2 hb.2)⟩)

private lemma intervalIntegrable_abs_extend_sub_unit (L₁ L₂ : MonotoneUnitFun) :
    IntervalIntegrable (fun x ↦ |L₁.extend x - L₂.extend x|) volume 0 1 :=
  intervalIntegrable_abs_extend_sub L₁ L₂ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

private lemma integral_unit_const_ae (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, g ((MonotoneUnitFun.const c hc).extend x) = g c := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
      g ((MonotoneUnitFun.const c hc).extend x) = g c := by
    filter_upwards with x hx; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    rw [MonotoneUnitFun.extend_of_mem_Icc _ ⟨hx.1.le, hx.2⟩, MonotoneUnitFun.const_toFun]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; simp

/-- `L¹` distance `∫ x in 0..1, |L₁(x) - L₂(x)|` between two functions in `MonotoneUnitFun`. -/
noncomputable def l1Dist (L₁ L₂ : MonotoneUnitFun) : ℝ :=
  ∫ x in (0 : ℝ)..1, |L₁.extend x - L₂.extend x|

theorem l1Dist_def (L₁ L₂ : MonotoneUnitFun) :
    l1Dist L₁ L₂ = ∫ x in (0 : ℝ)..1, |L₁.extend x - L₂.extend x| := by rfl

@[simp] theorem l1Dist_self (L : MonotoneUnitFun) : l1Dist L L = 0 := by simp [l1Dist]

theorem l1Dist_comm (L₁ L₂ : MonotoneUnitFun) : l1Dist L₁ L₂ = l1Dist L₂ L₁ := by
  simp only [l1Dist]; congr 2; ext x; exact abs_sub_comm _ _

theorem l1Dist_nonneg (L₁ L₂ : MonotoneUnitFun) : 0 ≤ l1Dist L₁ L₂ :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _

theorem l1Dist_le_one (L₁ L₂ : MonotoneUnitFun) : l1Dist L₁ L₂ ≤ 1 := by
  simpa [l1Dist] using intervalIntegral.integral_mono (by norm_num)
    (intervalIntegrable_abs_extend_sub_unit L₁ L₂) intervalIntegrable_const fun x ↦ abs_le.mpr
      ⟨by linarith [L₁.extend_nonneg x, L₂.extend_le_one x],
       by linarith [L₁.extend_le_one x, L₂.extend_nonneg x]⟩

theorem l1Dist_triangle (L₁ L₂ L₃ : MonotoneUnitFun) :
    l1Dist L₁ L₃ ≤ l1Dist L₁ L₂ + l1Dist L₂ L₃ := by
  have h12 := intervalIntegrable_abs_extend_sub_unit L₁ L₂
  have h23 := intervalIntegrable_abs_extend_sub_unit L₂ L₃
  rw [l1Dist_def, l1Dist_def, l1Dist_def, ← intervalIntegral.integral_add h12 h23]
  exact intervalIntegral.integral_mono (by norm_num) (intervalIntegrable_abs_extend_sub_unit L₁ L₃)
    (h12.add h23) fun x ↦ by
      simpa [sub_add_sub_cancel] using abs_add_le (L₁.extend x - L₂.extend x)
        (L₂.extend x - L₃.extend x)

theorem l1Dist_convexCombo_le (L₀ L₁ : MonotoneUnitFun) (t₁ t₂ : Set.Icc (0 : ℝ) 1) :
    l1Dist (MonotoneUnitFun.convexCombo L₀ L₁ t₁) (MonotoneUnitFun.convexCombo L₀ L₁ t₂) ≤
      |t₁.1 - t₂.1| := by
  refine (intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_abs_extend_sub_unit _ _) intervalIntegrable_const
    (g := fun _ ↦ |t₁.1 - t₂.1|) fun x hx ↦ ?_).trans_eq (by simp)
  rw [MonotoneUnitFun.extend_of_mem_Icc _ hx, MonotoneUnitFun.extend_of_mem_Icc _ hx]
  simp only [MonotoneUnitFun.convexCombo_toFun]
  have hdiff : ((1 - t₁.1) * L₀.toFun ⟨x, hx⟩ + t₁.1 * L₁.toFun ⟨x, hx⟩) -
      ((1 - t₂.1) * L₀.toFun ⟨x, hx⟩ + t₂.1 * L₁.toFun ⟨x, hx⟩) =
      (t₁.1 - t₂.1) * (L₁.toFun ⟨x, hx⟩ - L₀.toFun ⟨x, hx⟩) := by ring
  have hbd : |L₁.toFun ⟨x, hx⟩ - L₀.toFun ⟨x, hx⟩| ≤ 1 := abs_le.mpr
    ⟨by linarith [(L₀.mem_Icc ⟨x, hx⟩).2, (L₁.mem_Icc ⟨x, hx⟩).1],
     by linarith [(L₀.mem_Icc ⟨x, hx⟩).1, (L₁.mem_Icc ⟨x, hx⟩).2]⟩
  rw [hdiff, abs_mul]; exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (mul_one _)

/-- Embeds a balanced word `w : BalancedWord2 n` into `MonotoneUnitFun` via `stepFun w`. -/
noncomputable def wordStepUnitFun {n : ℕ} (w : BalancedWord2 n) : MonotoneUnitFun where
  toFun x := stepFun w x.1
  mem_Icc x := ⟨stepFun_nonneg w x.1, stepFun_le_one w x.1⟩
  monotone' _ _ hxy := stepFun_monotone w hxy

@[simp] theorem wordStepUnitFun_toFun {n : ℕ} (w : BalancedWord2 n) (x : Set.Icc (0 : ℝ) 1) :
    (wordStepUnitFun w).toFun x = stepFun w x.1 := by rfl

theorem wordStepUnitFun_extend_of_mem_Icc {n : ℕ} (w : BalancedWord2 n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : (wordStepUnitFun w).extend x = stepFun w x := by
  rw [MonotoneUnitFun.extend_of_mem_Icc _ hx, wordStepUnitFun_toFun]

theorem wordStepUnitFun_extend_eq_stepFun {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) (x : ℝ) :
    (wordStepUnitFun w).extend x = stepFun w x := by
  by_cases hx0 : x < 0
  · rw [MonotoneUnitFun.extend_of_lt_zero _ hx0, stepFun_def]; simp [hn.ne', hx0]
  · by_cases hx1 : 1 < x
    · rw [MonotoneUnitFun.extend_of_one_lt _ hx1, stepFun_def]; simp [hn.ne', hx0, hx1.le]
    · exact wordStepUnitFun_extend_of_mem_Icc w ⟨not_lt.mp hx0, not_lt.mp hx1⟩

/-- The `L¹` distance between `wordStepUnitFun w` and `wordStepUnitFun v` equals `rho1 w v`. -/
theorem l1Dist_wordStepUnitFun {n : ℕ} (w v : BalancedWord2 n) :
    l1Dist (wordStepUnitFun w) (wordStepUnitFun v) = rho1 w v := by
  rw [l1Dist_def, rho1_eq_integral_abs_stepFun]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  rw [wordStepUnitFun_extend_of_mem_Icc w hx, wordStepUnitFun_extend_of_mem_Icc v hx]

/-! ### Word subdivision (`m`-fold repetition) and cross-level `L¹` Lipschitz continuity -/

/-- Transports a balanced word across an equality of length parameters. -/
def castWord2 {a b : ℕ} (h : a = b) (w : BalancedWord2 a) : BalancedWord2 b where
  letter i := w.letter (i.cast (by rw [h]))
  card_A := by subst h; simpa using w.card_A

@[simp] theorem castWord2_rfl {a : ℕ} (w : BalancedWord2 a) : castWord2 rfl w = w := by ext i; rfl

theorem wordExpProd_castWord2 {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) {a b : ℕ} (h : a = b) (w : BalancedWord2 a) :
    wordExpProd A B (castWord2 h w) = wordExpProd A B w := by subst h; simp

theorem wordStepUnitFun_castWord2 {a b : ℕ} (h : a = b) (w : BalancedWord2 a) :
    wordStepUnitFun (castWord2 h w) = wordStepUnitFun w := by subst h; simp

private lemma div_lt_two_mul_of_lt {k m n : ℕ} (hm : 0 < m) (hk : k < 2 * (m * n)) :
    k / m < 2 * n := (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)

private lemma div_lt_of_lt_mul_left' {k m n : ℕ} (hm : 0 < m) (hk : k < m * n) :
    k / m < n := (Nat.div_lt_iff_lt_mul hm).mpr (by nlinarith)

/-- `m`-fold subdivision of a balanced word `w : BalancedWord2 n`, repeating each letter `m`
consecutive times to form a word in `BalancedWord2 (m * n)`. -/
def subdivideWord2 {n : ℕ} (m : ℕ) (w : BalancedWord2 n) : BalancedWord2 (m * n) where
  letter k :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by have hk := k.isLt; simp [h0] at hk
    w.letter ⟨k.val / m, div_lt_two_mul_of_lt hm k.isLt⟩
  card_A := by
    by_cases hm : m = 0; · subst hm; simp
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hbij : (Finset.univ.filter fun k : Fin (2 * (m * n)) ↦
        w.letter ⟨k.val / m, div_lt_two_mul_of_lt hmpos k.isLt⟩ = .A).card =
        ((Finset.univ.filter fun j : Fin (2 * n) ↦ w.letter j = .A) ×ˢ
          (Finset.univ : Finset (Fin m))).card := by
      apply Finset.card_bij (fun k _ ↦ (⟨k.val / m, div_lt_two_mul_of_lt hmpos k.isLt⟩,
          ⟨k.val % m, Nat.mod_lt _ hmpos⟩))
      · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hk⟩, mem_univ _⟩
      · intro k₁ _ k₂ _ he; simp only [Prod.mk.injEq, Fin.ext_iff] at he
        exact Fin.ext (by rw [← Nat.div_add_mod k₁.val m, ← Nat.div_add_mod k₂.val m, he.1, he.2])
      · rintro ⟨j, r⟩ hp; rw [mem_product, mem_filter] at hp
        have hlt : m * j.val + r.val < 2 * (m * n) := by nlinarith [j.isLt, r.isLt]
        have hfin : (⟨(m * j.val + r.val) / m, div_lt_two_mul_of_lt hmpos hlt⟩ : Fin (2 * n)) = j :=
          Fin.ext (by dsimp; rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt r.isLt, add_zero])
        exact ⟨⟨m * j.val + r.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, by rw [hfin]; exact hp.1.2⟩,
          Prod.ext hfin (Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt]))⟩
    rw [hbij, card_product, w.card_A, card_univ, Fintype.card_fin]; ring

theorem subdivideWord2_letter {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) (k : Fin (2 * (m * n))) :
    (subdivideWord2 m w).letter k =
      w.letter ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by have hk := k.isLt; nlinarith)⟩ := by
  rfl

private lemma list_ofFn_div_prod {𝔸 : Type*} [Monoid 𝔸] (m a : ℕ) (hm : 0 < m) (f : Fin a → 𝔸) :
    (List.ofFn (fun k : Fin (a * m) ↦
      f ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩)).prod =
      (List.ofFn (fun j : Fin a ↦ (f j) ^ m)).prod := by
  induction a with
  | zero => simp
  | succ r ih =>
    let L := List.ofFn fun k : Fin ((r + 1) * m) ↦
      f ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩
    have htake : L.take (r * m) = List.ofFn (fun k : Fin (r * m) ↦
        f (Fin.castSucc ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩)) :=
      List.ext_getElem (by simp [L, Nat.add_mul]) fun k hk1 _ ↦ by
        simp only [L, List.length_take, List.length_ofFn] at hk1
        rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]; rfl
    have hdrop : L.drop (r * m) = List.replicate m (f ⟨r, Nat.lt_succ_self r⟩) :=
      List.ext_getElem (by simp [L, Nat.add_mul]) fun k hk1 _ ↦ by
        simp only [L, List.length_drop, List.length_ofFn, Nat.add_mul] at hk1
        rw [List.getElem_drop, List.getElem_ofFn, List.getElem_replicate]
        exact congrArg f (Fin.ext (by
          dsimp; rw [mul_comm r m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]))
    change L.prod = _; rw [← List.take_append_drop (r * m) L, List.prod_append, htake, hdrop,
      List.prod_replicate, ih (fun j : Fin r ↦ f j.castSucc), List.ofFn_succ', List.prod_concat]
    rfl

/-- `m`-fold subdivision (`0 < m`) preserves `wordExpProd A B w`. -/
theorem wordExpProd_subdivideWord2 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B : 𝔸) {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) :
    wordExpProd A B (subdivideWord2 m w) = wordExpProd A B w := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [wordExpProd_def, wordExpProd_def]
  let g : Fin (2 * n) → 𝔸 :=
    fun j ↦ NormedSpace.exp (((m * n : ℕ) : ℝ)⁻¹ • (w.letter j).select A B)
  have hcast_eq : (List.ofFn fun k : Fin (2 * (m * n)) ↦
        NormedSpace.exp (((m * n : ℕ) : ℝ)⁻¹ • ((subdivideWord2 m w).letter k).select A B)) =
      List.ofFn fun k : Fin ((2 * n) * m) ↦
        g ⟨k.val / m, (Nat.div_lt_iff_lt_mul hm).mpr k.isLt⟩ :=
    List.ext_getElem (by simp; ring) fun k _ _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn, subdivideWord2_letter hm]
  rw [hcast_eq, list_ofFn_div_prod m (2 * n) hm g]; congr 1
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]; dsimp [g]
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 2; rw [Nat.cast_mul]
  by_cases hn0 : (n : ℝ) = 0 <;> [simp [hn0]; field_simp [hmne, hn0]]

private lemma strictMono_fin_self_eq_id {M : ℕ} (q : Fin M → Fin M) (hq : StrictMono q) :
    ∀ i : Fin M, q i = i := fun i ↦ by
  have hge (g : Fin M → Fin M) (hg : StrictMono g) : ∀ j : Fin M, j.val ≤ (g j).val :=
    fun ⟨k, hk⟩ ↦ by
    induction k with | zero => exact Nat.zero_le _ | succ r ih =>
      have hlt := hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r) : ⟨r, by omega⟩ < ⟨r + 1, hk⟩)
      have ihr : r ≤ (g ⟨r, by omega⟩).val := ih (by omega)
      change r + 1 ≤ (g ⟨r + 1, hk⟩).val; omega
  have h1 := hge q hq i
  have h2 := hge (fun j ↦ (q j.rev).rev)
    (fun _ _ hab ↦ Fin.rev_lt_rev.mpr (hq (Fin.rev_lt_rev.mpr hab))) i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at h2; ext; omega

private lemma posA_eq_of_strictMono_letter_A {M : ℕ} (v : BalancedWord2 M)
    (f : Fin M → Fin (2 * M)) (hf : StrictMono f) (hA : ∀ i : Fin M, v.letter (f i) = .A)
    (i : Fin M) : posA v i = f i := by
  choose q hq using fun r : Fin M ↦ (mem_range_posA_iff v (f r)).mpr (hA r)
  have hq_mono : StrictMono q := fun _ _ hr ↦
    (posA v).lt_iff_lt.mp (by rw [hq _, hq _]; exact hf hr)
  rw [← hq i, strictMono_fin_self_eq_id q hq_mono i]

/-- Exact height formula for `m`-fold subdivided words:
`heightB (subdivideWord2 m w) q = m * heightB w ⟨q.val / m, ...⟩`. -/
theorem heightB_subdivideWord2 {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) (q : Fin (m * n)) :
    heightB (subdivideWord2 m w) q =
      m * heightB w ⟨q.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by
        have hq := q.isLt; nlinarith)⟩ := by
  let idx (r : Fin (m * n)) : Fin n := ⟨r.val / m, div_lt_of_lt_mul_left' hm r.isLt⟩
  let f : Fin (m * n) → Fin (2 * (m * n)) := fun r ↦ ⟨m * (posA w (idx r)).val + r.val % m,
    by have hp := (posA w (idx r)).isLt; have := Nat.mod_lt r.val hm; nlinarith⟩
  have hf_mono : StrictMono f := fun r₁ r₂ hr ↦ by
    change (f r₁).val < (f r₂).val; dsimp only [f]
    by_cases hdiv : r₁.val / m = r₂.val / m
    · have hlt : m * (r₁.val / m) + r₁.val % m < m * (r₂.val / m) + r₂.val % m := by
        simpa [Nat.div_add_mod] using hr
      rw [hdiv] at hlt; rw [(Fin.ext hdiv : idx r₁ = idx r₂)]; omega
    · have hidx : idx r₁ < idx r₂ := Fin.mk_lt_mk.mpr
        (lt_of_le_of_ne (Nat.div_le_div_right (Fin.lt_def.mp hr).le) hdiv)
      have hm_le := Nat.mul_le_mul_left m ((posA w).strictMono hidx)
      rw [Nat.mul_succ] at hm_le; have hmod := Nat.mod_lt r₁.val hm; omega
  have hfA : ∀ r : Fin (m * n), (subdivideWord2 m w).letter (f r) = .A := fun r ↦ by
    rw [subdivideWord2_letter hm, (Fin.ext (by
      dsimp [f]; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]) :
        (⟨(f r).val / m, div_lt_two_mul_of_lt hm (f r).isLt⟩ : Fin (2 * n)) = posA w (idx r)),
      letter_posA]
  have hq_val : (posA (subdivideWord2 m w) q).val = (f q).val :=
    congrArg Fin.val (posA_eq_of_strictMono_letter_A (subdivideWord2 m w) f hf_mono hfA q)
  have h1 := posA_val_eq_add_heightB (subdivideWord2 m w) q
  have h2 := posA_val_eq_add_heightB w (idx q)
  dsimp only [f, idx] at hq_val h2
  have hmod := Nat.div_add_mod q.val m; rw [h1, h2] at hq_val; nlinarith

theorem stepFun_subdivideWord2 {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) (x : ℝ) :
    stepFun (subdivideWord2 m w) x = stepFun w x := by
  by_cases hn : n = 0; · subst hn; simp [stepFun_zero_word]
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn; have hmnpos : 0 < m * n := Nat.mul_pos hm hnpos
  by_cases hx0 : x < 0; · rw [stepFun_def, stepFun_def]; simp [hn, hmnpos.ne', hx0]
  by_cases hx1 : 1 ≤ x; · rw [stepFun_def, stepFun_def]; simp [hn, hmnpos.ne', hx0, hx1]
  have hnpos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
  have hmpos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmnpos_r : (0 : ℝ) < ((m * n : ℕ) : ℝ) := Nat.cast_pos.mpr hmnpos
  have hmul_nn : 0 ≤ (n : ℝ) * x := mul_nonneg hnpos_r.le (not_lt.mp hx0)
  have hmn_nn : 0 ≤ ((m * n : ℕ) : ℝ) * x := mul_nonneg hmnpos_r.le (not_lt.mp hx0)
  have hk_n : ⌊(n : ℝ) * x⌋₊ < n :=
    (Nat.floor_lt hmul_nn).mpr (by simpa using mul_lt_mul_of_pos_left (not_le.mp hx1) hnpos_r)
  have hk_mn : ⌊((m * n : ℕ) : ℝ) * x⌋₊ < m * n :=
    (Nat.floor_lt hmn_nn).mpr (by simpa using mul_lt_mul_of_pos_left (not_le.mp hx1) hmnpos_r)
  rw [stepFun_apply_subinterval (subdivideWord2 m w) ⟨⌊((m * n : ℕ) : ℝ) * x⌋₊, hk_mn⟩
      ((div_le_iff₀' hmnpos_r).mpr (Nat.floor_le hmn_nn))
      (by rw [lt_div_iff₀' hmnpos_r]; push_cast; exact Nat.lt_floor_add_one _),
    stepFun_apply_subinterval w ⟨⌊(n : ℝ) * x⌋₊, hk_n⟩
      ((div_le_iff₀' hnpos_r).mpr (Nat.floor_le hmul_nn))
      (by rw [lt_div_iff₀' hnpos_r]; push_cast; exact Nat.lt_floor_add_one _),
    heightB_subdivideWord2 hm, (Fin.ext (by
      dsimp only; rw [Nat.cast_mul, mul_assoc, Nat.cast_mul_floor_div_cancel hm.ne']) :
        (⟨⌊((m * n : ℕ) : ℝ) * x⌋₊ / m, div_lt_of_lt_mul_left' hm hk_mn⟩ : Fin n) =
          ⟨⌊(n : ℝ) * x⌋₊, hk_n⟩)]
  push_cast; field_simp [hmpos_r.ne', hnpos_r.ne']

@[simp] theorem wordStepUnitFun_subdivideWord2 {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) :
    wordStepUnitFun (subdivideWord2 m w) = wordStepUnitFun w := by
  ext x; simp [stepFun_subdivideWord2 hm w x.1]

/-- Subdividing a word does not change its `MonotoneUnitFun` under `l1Dist`. -/
theorem l1Dist_wordStepUnitFun_subdivideWord2 {n m : ℕ} (hm : 0 < m) (w : BalancedWord2 n) :
    l1Dist (wordStepUnitFun (subdivideWord2 m w)) (wordStepUnitFun w) = 0 := by
  rw [wordStepUnitFun_subdivideWord2 hm w, l1Dist_self]

/-- **Cross-level `L¹` Lipschitz continuity (`Remark:Increasing`)**:
for all `n, m > 0`, `w : BalancedWord2 n`, and `v : BalancedWord2 m`,
`‖wordExpProd A B w - wordExpProd A B v‖ ≤ 2 * ‖A * B - B * A‖ * exp (‖A‖ + ‖B‖) * l1Dist`. -/
theorem norm_wordExpProd_sub_le_l1Dist {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (w : BalancedWord2 n) (v : BalancedWord2 m) :
    ‖wordExpProd A B w - wordExpProd A B v‖ ≤
      2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) *
        l1Dist (wordStepUnitFun w) (wordStepUnitFun v) := by
  let w' := subdivideWord2 m w; let v' := castWord2 (Nat.mul_comm n m) (subdivideWord2 n v)
  have hrho : rho1 w' v' = l1Dist (wordStepUnitFun w) (wordStepUnitFun v) := by
    rw [← l1Dist_wordStepUnitFun w' v']; simp [w', v', hm, hn, wordStepUnitFun_castWord2]
  rw [← wordExpProd_subdivideWord2 A B hm w, ← wordExpProd_subdivideWord2 A B hn v,
    ← wordExpProd_castWord2 A B (Nat.mul_comm n m), ← hrho]
  exact norm_wordExpProd_sub_le_rho1 A B w' v'

/-! ### Discretization, step-function density, and continuous extension -/

/-- Constructs the unique `BalancedWord2 n` whose `B`-heights equal a given monotone function
`h : Fin n → ℕ` bounded by `n`. -/
def wordOfHeights {n : ℕ} (h : Fin n → ℕ) (hmono : Monotone h) (hle : ∀ i, h i ≤ n) :
    BalancedWord2 n :=
  let f : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val + h i, by have := i.isLt; have := hle i; omega⟩
  have hf : StrictMono f := fun _ _ hij ↦ Nat.add_lt_add_of_lt_of_le hij (hmono hij.le)
  { letter := fun k ↦ if k ∈ Finset.univ.image f then .A else .B
    card_A := by
      have hflt : (Finset.univ.filter fun k : Fin (2 * n) ↦
          (if k ∈ Finset.univ.image f then Letter2.A else .B) = .A) = Finset.univ.image f := by
        ext k; simp
      rw [hflt, Finset.card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin] }

theorem heightB_wordOfHeights {n : ℕ} (h : Fin n → ℕ) (hmono : Monotone h) (hle : ∀ i, h i ≤ n)
    (i : Fin n) : heightB (wordOfHeights h hmono hle) i = h i := by
  let f : Fin n → Fin (2 * n) := fun j ↦ ⟨j.val + h j, by have := j.isLt; have := hle j; omega⟩
  have hf : StrictMono f := fun _ _ hab ↦ Nat.add_lt_add_of_lt_of_le hab (hmono hab.le)
  have hfA : ∀ j : Fin n, (wordOfHeights h hmono hle).letter (f j) = .A := fun j ↦ by
    change (if f j ∈ Finset.univ.image f then Letter2.A else .B) = .A; simp
  have hval : (posA (wordOfHeights h hmono hle) i).val = (f i).val :=
    congrArg Fin.val (posA_eq_of_strictMono_letter_A _ f hf hfA i)
  have hpos_val := posA_val_eq_add_heightB (wordOfHeights h hmono hle) i
  dsimp only [f] at hval; omega

/-- Discretizes `L : MonotoneUnitFun` to a balanced word in `BalancedWord2 n` (`0 < n`) by
rounding `L` at subinterval midpoints `(2 * i + 1) / (2 * n)` to the nearest `1 / n` multiple. -/
noncomputable def discretizeMonotone (L : MonotoneUnitFun) (n : ℕ) (hn : 0 < n) :
    BalancedWord2 n :=
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let h : Fin n → ℕ := fun i ↦
    ⌊(n : ℝ) * L.extend ((2 * (i.val : ℝ) + 1) / (2 * (n : ℝ))) + 1 / 2⌋₊
  wordOfHeights h (fun _ _ hij ↦ Nat.floor_mono
      (by gcongr; exact L.extend_monotone (by gcongr; exact_mod_cast hij)))
    fun i ↦ Nat.lt_succ_iff.mp ((Nat.floor_lt (add_nonneg (mul_nonneg hnpos.le
      (L.extend_nonneg _)) (by norm_num))).mpr (by
        have := L.extend_le_one ((2 * (i.val : ℝ) + 1) / (2 * (n : ℝ))); push_cast; nlinarith))

theorem heightB_discretizeMonotone (L : MonotoneUnitFun) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    heightB (discretizeMonotone L n hn) i =
      ⌊(n : ℝ) * L.extend ((2 * (i.val : ℝ) + 1) / (2 * (n : ℝ))) + 1 / 2⌋₊ := by
  dsimp [discretizeMonotone]; exact heightB_wordOfHeights _ _ _ i

private lemma l1Dist_discretizeMonotone_piece (L : MonotoneUnitFun) {n : ℕ} (hn : 0 < n)
    (i : Fin n) :
    ∫ x in ((i.val : ℝ) / (n : ℝ))..(((i.val + 1 : ℕ) : ℝ) / (n : ℝ)),
        |(wordStepUnitFun (discretizeMonotone L n hn)).extend x - L.extend x| ≤
      1 / (2 * (n : ℝ) ^ 2) + (1 / (2 * (n : ℝ))) *
        (L.extend (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) - L.extend ((i.val : ℝ) / (n : ℝ))) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; let w := discretizeMonotone L n hn
  let aL : ℝ := (i.val : ℝ) / (n : ℝ); let aR : ℝ := ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)
  let b_i : ℝ := (heightB w i : ℝ) / (n : ℝ); let m_i : ℝ := (2 * (i.val : ℝ) + 1) / (2 * (n : ℝ))
  have hmid_lo : aL ≤ m_i := by
    dsimp [aL, m_i]; rw [div_le_div_iff₀ hnpos (by positivity)]; linarith
  have hmid_hi : m_i ≤ aR := by
    dsimp [aR, m_i]; push_cast; rw [div_le_div_iff₀ (by positivity) hnpos]; linarith
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc aL aR →
      |(wordStepUnitFun w).extend x - L.extend x| = |b_i - L.extend x| := by
    have hne : ∀ᵐ x ∂volume, x ≠ aR := by rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
    filter_upwards [hne] with x hxne hxmem
    rw [Set.uIoc_of_le (hmid_lo.trans hmid_hi)] at hxmem
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by dsimp [aL]; positivity) hxmem.1.le,
      le_trans hxmem.2 (by dsimp [aR]; rw [div_le_one hnpos]; exact_mod_cast i.isLt)⟩
    rw [wordStepUnitFun_extend_of_mem_Icc w hxIcc,
      stepFun_apply_subinterval w i hxmem.1.le (lt_of_le_of_ne hxmem.2 hxne)]
  have hbm : |b_i - L.extend m_i| ≤ 1 / (2 * (n : ℝ)) := by
    have hh : (heightB w i : ℝ) = (⌊(n : ℝ) * L.extend m_i + 1 / 2⌋₊ : ℝ) := by
      dsimp only [w, m_i]; exact_mod_cast heightB_discretizeMonotone L hn i
    have hfl1 := hh ▸ Nat.floor_le (add_nonneg (mul_nonneg hnpos.le (L.extend_nonneg _))
      (by norm_num))
    have hfl2 := hh ▸ Nat.lt_floor_add_one ((n : ℝ) * L.extend m_i + 1 / 2)
    have hhalf : (1 / (2 * (n : ℝ))) * (n : ℝ) = 1 / 2 := by field_simp [hnpos.ne']
    rw [abs_le]; dsimp [b_i]; constructor <;>
      [rw [le_sub_iff_add_le, le_div_iff₀ hnpos]; rw [sub_le_iff_le_add, div_le_iff₀ hnpos]] <;>
      nlinarith
  have hint_f (u v : ℝ) : IntervalIntegrable (fun x ↦ |b_i - L.extend x|) volume u v :=
    (intervalIntegrable_const.sub ((L.extend_monotone.monotoneOn _).intervalIntegrable)).abs
  have hhalf_bd (u v : ℝ) (huv : u ≤ v) (hL_bd : ∀ x ∈ Set.Icc u v,
      |L.extend m_i - L.extend x| ≤ L.extend v - L.extend u) :
      ∫ x in u..v, |b_i - L.extend x| ≤ (v - u) * (1 / (2 * (n : ℝ)) + (L.extend v - L.extend u)) :=
    (intervalIntegral.integral_mono_on huv (hint_f u v) intervalIntegrable_const
      (g := fun _ ↦ 1 / (2 * (n : ℝ)) + (L.extend v - L.extend u)) fun x hx ↦ by
        have htri : |b_i - L.extend x| ≤ |b_i - L.extend m_i| + |L.extend m_i - L.extend x| := by
          simpa [sub_add_sub_cancel] using abs_add_le (b_i - L.extend m_i)
            (L.extend m_i - L.extend x)
        linarith [hbm, hL_bd x hx]).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hleft := hhalf_bd aL m_i hmid_lo fun x hx ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (L.extend_monotone hx.2))]; linarith [L.extend_monotone hx.1]
  have hright := hhalf_bd m_i aR hmid_hi fun x hx ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (L.extend_monotone hx.1))]
    linarith [L.extend_monotone hx.2]
  rw [(by dsimp [aL, m_i]; field_simp [hnpos.ne']; ring : m_i - aL = 1 / (2 * (n : ℝ)))] at hleft
  rw [(by dsimp [aR, m_i]; push_cast; field_simp [hnpos.ne']; ring :
    aR - m_i = 1 / (2 * (n : ℝ)))] at hright
  rw [intervalIntegral.integral_congr_ae hae,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_f aL m_i) (hint_f m_i aR)]
  exact (add_le_add hleft hright).trans_eq (by ring)

/-- `discretizeMonotone L n hn` approximates `L` within `1 / n` in `l1Dist`. -/
theorem l1Dist_discretizeMonotone_le (L : MonotoneUnitFun) {n : ℕ} (hn : 0 < n) :
    l1Dist (wordStepUnitFun (discretizeMonotone L n hn)) L ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w := discretizeMonotone L n hn; let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have ha0 : a 0 = 0 := (by simp [a]); have han : a n = 1 := (by simp [a, div_self hnpos.ne'])
  have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    fun k hk ↦ intervalIntegrable_abs_extend_sub (wordStepUnitFun w) L
      ⟨by dsimp [a]; positivity, by dsimp [a]; rw [div_le_one hnpos]; exact_mod_cast hk.le⟩
      ⟨by dsimp [a]; positivity, by dsimp [a]; rw [div_le_one hnpos]; exact_mod_cast hk⟩
  rw [ha0, han] at hsum_int; rw [l1Dist_def, ← hsum_int, ← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_le_sum fun i _ ↦ l1Dist_discretizeMonotone_piece L hn i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ L.extend (a (k + 1)) - L.extend (a k)),
    Finset.sum_range_sub (fun k ↦ L.extend (a k)) n, ha0, han,
    (by field_simp [hnpos.ne'] : (n : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) = 1 / (2 * (n : ℝ)))]
  have hL : L.extend 1 - L.extend 0 ≤ 1 := by linarith [L.extend_le_one 1, L.extend_nonneg 0]
  have hmul := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 1 / (2 * (n : ℝ)))
  linarith [(by ring : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ))]

/-- Density of word step functions in `(MonotoneUnitFun, l1Dist)`. -/
theorem exists_wordStepUnitFun_l1Dist_lt (L : MonotoneUnitFun) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (w : BalancedWord2 n), 0 < n ∧ l1Dist (wordStepUnitFun w) L < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n + 1, discretizeMonotone L (n + 1) (Nat.succ_pos n), Nat.succ_pos n,
    lt_of_le_of_lt (l1Dist_discretizeMonotone_le L (Nat.succ_pos n)) (by simpa using hn)⟩

/-- Continuous extension of `wordExpProd A B` from balanced words to `MonotoneUnitFun`. -/
noncomputable def extendedWordExpProd {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [Module ℝ 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) : 𝔸 :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ if hn : 0 < n then wordExpProd A B (discretizeMonotone L n hn) else 1)

theorem extendedWordExpProd_def {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) : extendedWordExpProd A B L =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ if hn : 0 < n then wordExpProd A B (discretizeMonotone L n hn) else 1) := by
  rfl

private lemma cauchySeq_wordExpProd_discretizeMonotone {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) :
    CauchySeq
      (fun n : ℕ ↦ if hn : 0 < n then wordExpProd A B (discretizeMonotone L n hn) else 1) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  let K : ℝ := 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / (2 * (K + 1)))
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  have ⟨hm_pos, hn_pos⟩ : 0 < m ∧ 0 < n := ⟨by omega, by omega⟩
  simp only [hm_pos, hn_pos, ↓reduceDIte, dist_eq_norm]
  have htri : l1Dist (wordStepUnitFun (discretizeMonotone L m hm_pos))
      (wordStepUnitFun (discretizeMonotone L n hn_pos)) ≤ 1 / (m : ℝ) + 1 / (n : ℝ) :=
    (l1Dist_triangle _ L _).trans (by
      rw [l1Dist_comm L]; exact add_le_add (l1Dist_discretizeMonotone_le L hm_pos)
        (l1Dist_discretizeMonotone_le L hn_pos))
  have hinv_le : ∀ {k : ℕ}, N + 1 ≤ k → 1 / (k : ℝ) < ε / (2 * (K + 1)) := fun {k} hk ↦
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hk : ((N + 1 : ℕ) : ℝ) ≤ k)).trans_lt (by simpa using hN)
  have hKpos : 0 < K + 1 := by positivity
  exact ((norm_wordExpProd_sub_le_l1Dist A B hm_pos hn_pos _ _).trans
    (mul_le_mul (by linarith) htri (l1Dist_nonneg _ _) hKpos.le)).trans_lt <|
    (mul_lt_mul_of_pos_left (add_lt_add (hinv_le hm) (hinv_le hn)) hKpos).trans_eq
      (by field_simp [hKpos.ne']; ring)

theorem tendsto_wordExpProd_discretizeMonotone {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then wordExpProd A B (discretizeMonotone L n hn) else 1)
      Filter.atTop (nhds (extendedWordExpProd A B L)) := by
  rw [extendedWordExpProd_def]
  exact (cauchySeq_wordExpProd_discretizeMonotone A B L).tendsto_limUnder

/-- Exact agreement of `extendedWordExpProd A B` with `wordExpProd A B` on word step functions
for `0 < n`. -/
theorem extendedWordExpProd_wordStepUnitFun {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    extendedWordExpProd A B (wordStepUnitFun w) = wordExpProd A B w := by
  let K : ℝ := 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
  refine tendsto_nhds_unique (tendsto_wordExpProd_discretizeMonotone A B (wordStepUnitFun w)) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkpos : 0 < k := Nat.succ_le_iff.mp hk; simp only [hkpos, ↓reduceDIte]
    exact (norm_wordExpProd_sub_le_l1Dist A B hkpos hn _ _).trans ((mul_le_mul_of_nonneg_left
      (l1Dist_discretizeMonotone_le (wordStepUnitFun w) hkpos) (by positivity)).trans_eq
        (by rw [one_div]))) (by simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat.const_mul K)

/-- Global `L¹` Lipschitz continuity of `extendedWordExpProd A B` on `MonotoneUnitFun`. -/
theorem norm_extendedWordExpProd_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (L₁ L₂ : MonotoneUnitFun) :
    ‖extendedWordExpProd A B L₁ - extendedWordExpProd A B L₂‖ ≤
      2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖) * l1Dist L₁ L₂ := by
  let K : ℝ := 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
  refine le_of_tendsto_of_tendsto ((tendsto_wordExpProd_discretizeMonotone A B L₁).sub
      (tendsto_wordExpProd_discretizeMonotone A B L₂)).norm (by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    simpa using (tendsto_const_nhds.add hinv).const_mul K) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : 0 < n := Nat.succ_le_iff.mp hn; simp only [hnpos, ↓reduceDIte]
  have h2 := l1Dist_discretizeMonotone_le L₂ hnpos; rw [l1Dist_comm] at h2
  have hdist : l1Dist (wordStepUnitFun (discretizeMonotone L₁ n hnpos))
      (wordStepUnitFun (discretizeMonotone L₂ n hnpos)) ≤ l1Dist L₁ L₂ + 2 / (n : ℝ) :=
    ((l1Dist_triangle _ L₁ _).trans (add_le_add (l1Dist_discretizeMonotone_le L₁ hnpos)
      ((l1Dist_triangle L₁ L₂ _).trans (add_le_add le_rfl h2)))).trans_eq (by ring)
  exact (norm_wordExpProd_sub_le_l1Dist A B hnpos hnpos _ _).trans (by gcongr)

/-- Any sequence of balanced words `w n : BalancedWord2 n` whose step functions converge to `L`
in `l1Dist` satisfies `wordExpProd A B (w n) → extendedWordExpProd A B L`. -/
theorem tendsto_wordExpProd_of_tendsto_l1Dist {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) (w : WordSeq2)
    (hw : Filter.Tendsto (fun n : ℕ ↦ l1Dist (wordStepUnitFun (w n)) L)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ wordExpProd A B (w n))
      Filter.atTop (nhds (extendedWordExpProd A B L)) := by
  let K : ℝ := 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hw.const_mul K)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [← extendedWordExpProd_wordStepUnitFun A B (Nat.succ_le_iff.mp hn) (w n)]
  exact norm_extendedWordExpProd_sub_le A B _ _

/-! ### Properties of the closure `\mathcal{S}` (`Revision3-arXiv.tex:719-723`) -/

/-- Closure `\mathcal{S} = \overline{\bigcup_{n \ge 1} F(\mathcal{W}_n)}` of all finite-`n`
exponential word products (`Revision3-arXiv.tex:721`). -/
noncomputable def productClosureSet {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) : Set 𝔸 :=
  closure (⋃ n : {k : ℕ // 0 < k}, Set.range (wordExpProd A B (n := n.1)))

theorem productClosureSet_def {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) : productClosureSet A B =
      closure (⋃ n : {k : ℕ // 0 < k}, Set.range (wordExpProd A B (n := n.1))) := by rfl

theorem isClosed_productClosureSet {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
    [Module ℝ 𝔸] (A B : 𝔸) : IsClosed (productClosureSet A B) := isClosed_closure

theorem wordExpProd_mem_productClosureSet {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [Module ℝ 𝔸] (A B : 𝔸) {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    wordExpProd A B w ∈ productClosureSet A B :=
  subset_closure (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, Set.mem_range_self w⟩)

/-- Boundedness of `\mathcal{S}` in any complete real normed algebra (`Revision3-arXiv.tex:722`). -/
theorem isBounded_productClosureSet {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) : Bornology.IsBounded (productClosureSet A B) := by
  refine (Metric.isBounded_closedBall (x := (0 : 𝔸))
      (r := max 1 ‖(1 : 𝔸)‖ * Real.exp (‖A‖ + ‖B‖))).subset
    (closure_minimal (fun M hM ↦ ?_) Metric.isClosed_closedBall)
  rw [Set.mem_iUnion] at hM; rcases hM with ⟨⟨n, _⟩, w, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_wordExpProd_le_max_one_norm_one_mul_exp A B w

/-- Compactness of `\mathcal{S}` for complex square matrices (`Revision3-arXiv.tex:722`). -/
theorem isCompact_productClosureSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : IsCompact (productClosureSet A B) := by
  open scoped Matrix.Norms.Operator in
  exact Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_productClosureSet A B, isBounded_productClosureSet A B⟩

theorem productClosureSet_eq_closure_range_extendedWordExpProd {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) :
    productClosureSet A B = closure (Set.range (extendedWordExpProd A B)) := by
  refine le_antisymm (closure_minimal (fun M hM ↦ ?_) isClosed_closure)
      (closure_minimal ?_ (isClosed_productClosureSet A B))
  · rw [Set.mem_iUnion] at hM; rcases hM with ⟨⟨n, hn⟩, w, rfl⟩
    exact subset_closure ⟨wordStepUnitFun w, extendedWordExpProd_wordStepUnitFun A B hn w⟩
  · rintro _ ⟨L, rfl⟩
    refine mem_closure_of_tendsto (tendsto_wordExpProd_discretizeMonotone A B L) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnpos : 0 < n := Nat.succ_le_iff.mp hn
    simp only [hnpos, ↓reduceDIte]; exact Set.mem_iUnion.mpr ⟨⟨n, hnpos⟩, Set.mem_range_self _⟩

theorem extendedWordExpProd_mem_productClosureSet {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸) (L : MonotoneUnitFun) :
    extendedWordExpProd A B L ∈ productClosureSet A B := by
  rw [productClosureSet_eq_closure_range_extendedWordExpProd]
  exact subset_closure (Set.mem_range_self L)

theorem matrix_extendedWordExpProd_mem_productClosureSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (L : MonotoneUnitFun) :
    extendedWordExpProd A B L ∈ productClosureSet A B := by
  open scoped Matrix.Norms.Operator in
  exact extendedWordExpProd_mem_productClosureSet A B L

/-- Connectedness of `\mathcal{S}` in a complete real normed algebra
(`Revision3-arXiv.tex:722`). -/
theorem isConnected_productClosureSet {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A B : 𝔸) : IsConnected (productClosureSet A B) := by
  rw [productClosureSet_eq_closure_range_extendedWordExpProd]
  let L₀ : MonotoneUnitFun := default
  let γ : MonotoneUnitFun → Set.Icc (0 : ℝ) 1 → 𝔸 :=
    fun L t ↦ extendedWordExpProd A B (MonotoneUnitFun.convexCombo L₀ L t)
  have hcont (L : MonotoneUnitFun) : Continuous (γ L) := by
    rw [Metric.continuous_iff]; intro t ε hε
    let K : ℝ := 2 * ‖A * B - B * A‖ * Real.exp (‖A‖ + ‖B‖)
    refine ⟨ε / (K + 1), by positivity, fun s hs ↦ ?_⟩; rw [dist_eq_norm]
    have hbd : ‖γ L s - γ L t‖ ≤ (K + 1) * |s.1 - t.1| :=
      (norm_extendedWordExpProd_sub_le A B _ _).trans (mul_le_mul (by dsimp [K]; linarith)
        (l1Dist_convexCombo_le L₀ L s t) (l1Dist_nonneg _ _) (by positivity))
    exact hbd.trans_lt <| (mul_lt_mul_of_pos_left (by simpa [Subtype.dist_eq, Real.dist_eq]
      using hs) (by positivity)).trans_eq (by field_simp [(by positivity : 0 < K + 1).ne'])
  have hrange : Set.range (extendedWordExpProd A B) = ⋃ L : MonotoneUnitFun, Set.range (γ L) := by
    ext M; simp only [Set.mem_range, Set.mem_iUnion]
    exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, ⟨1, zero_le_one, le_rfl⟩, by
        dsimp [γ]; rw [← hL]; congr 1; ext x
        change (1 - (1 : ℝ)) * L₀.toFun x + (1 : ℝ) * L.toFun x = L.toFun x; ring⟩,
      fun ⟨L, t, ht⟩ ↦ ⟨MonotoneUnitFun.convexCombo L₀ L t, ht⟩⟩
  refine IsConnected.closure ?_; rw [hrange]
  exact ⟨⟨extendedWordExpProd A B L₀, Set.mem_iUnion.mpr ⟨L₀, ⟨0, le_rfl, zero_le_one⟩, by
      dsimp [γ]; congr 1; ext x
      change (1 - (0 : ℝ)) * L₀.toFun x + (0 : ℝ) * L₀.toFun x = L₀.toFun x; ring⟩⟩,
    isPreconnected_iUnion ⟨extendedWordExpProd A B L₀, Set.mem_iInter.mpr fun L ↦
      ⟨⟨0, le_rfl, zero_le_one⟩, by
        dsimp [γ]; congr 1; ext x
        change (1 - (0 : ℝ)) * L₀.toFun x + (0 : ℝ) * L.toFun x = L₀.toFun x; ring⟩⟩ fun L ↦ by
      rw [← Set.image_univ]; exact isPreconnected_univ.image (γ L) (hcont L).continuousOn⟩

/-- Connectedness of `\mathcal{S}` for complex square matrices (`Revision3-arXiv.tex:722`). -/
theorem isConnected_matrix_productClosureSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : IsConnected (productClosureSet A B) := by
  open scoped Matrix.Norms.Operator in
  exact isConnected_productClosureSet A B

private lemma det_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (L : List (Matrix ι ι R)) : L.prod.det = (L.map Matrix.det).prod := by
  induction L with | nil => simp | cons _ _ ih => simp [Matrix.det_mul, ih]

/-- Every matrix in `\mathcal{S}` has the same determinant `exp (trace (A + B)) = det (exp (A + B))`
(`Revision3-arXiv.tex:722-723`). -/
theorem det_eq_on_productClosureSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) {M : Matrix ι ι ℂ} (hM : M ∈ productClosureSet A B) :
    M.det = (NormedSpace.exp (A + B)).det ∧ M.det = Complex.exp (A + B).trace := by
  have hword : ∀ {n : ℕ}, 0 < n → ∀ w : BalancedWord2 n,
      (wordExpProd A B w).det = Complex.exp (A + B).trace := fun {n} hn w ↦ by
    have hne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
    rw [wordExpProd_def, det_list_prod, List.map_ofFn, Function.comp_def]
    have hfac (i : Fin (2 * n)) : (NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)).det =
        Complex.exp (((n : ℝ)⁻¹ : ℂ) * ((w.letter i).select A B).trace) := by
      change (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • (w.letter i).select A B)).det = _
      rw [Matrix.det_exp, Complex.exp_eq_exp_ℂ, Matrix.trace_smul, smul_eq_mul]; simp
    simp_rw [hfac, List.prod_ofFn, ← Complex.exp_sum, ← Finset.mul_sum]
    have hsum : (∑ i : Fin (2 * n), ((w.letter i).select A B).trace) =
        ((n : ℝ) : ℂ) * (A + B).trace := by
      have hsplit (i : Fin (2 * n)) : ((w.letter i).select A B).trace = (if w.letter i = .A then
          A.trace else 0) + (if w.letter i = .B then B.trace else 0) := by cases w.letter i <;> simp
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, w.card_A, w.card_B, nsmul_eq_mul, Matrix.trace_add]; push_cast; ring
    rw [hsum, ← mul_assoc, (by push_cast; exact inv_mul_cancel₀ hne :
      (((n : ℝ) : ℂ)⁻¹) * ((n : ℝ) : ℂ) = 1), one_mul]
  have hmem : M.det = Complex.exp (A + B).trace := closure_minimal (fun X hX ↦ by
    rw [Set.mem_iUnion] at hX; rcases hX with ⟨⟨n, hn⟩, w, rfl⟩; exact hword hn w)
    (isClosed_eq continuous_id.matrix_det continuous_const) hM
  exact ⟨hmem.trans (by rw [Matrix.det_exp, Complex.exp_eq_exp_ℂ] :
    (NormedSpace.exp (A + B)).det = _).symm, hmem⟩

/-! ### Explicit `2 × 2` evaluation (`A = E_{12}`, `B = E_{11}`) and step-value remark -/

/-- Upper-right elementary `2 × 2` matrix unit `E_{12}`. -/
def matE12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- Upper-left elementary `2 × 2` matrix unit `E_{11}`. -/
def matE11 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1

theorem matE12_eq_of : matE12 = Matrix.of ![![0, (1 : ℂ)], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matE12, Matrix.single]

theorem matE11_eq_of : matE11 = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matE11, Matrix.single]

private lemma matE12_sq : matE12 ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, matE12_eq_of]

private lemma exp_smul_matE12 (t : ℝ) :
    NormedSpace.exp (t • matE12) = Matrix.of ![![(1 : ℂ), (t : ℂ)], ![0, 1]] := by
  open scoped Matrix.Norms.Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  have htsum : NormedSpace.exp (t • matE12) = 1 + t • matE12 := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    change (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • (t • matE12) ^ k) = 1 + t • matE12
    rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
        (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
      rw [pow_add, (by rw [sq, smul_mul_smul_comm, ← sq matE12, matE12_sq, smul_zero] :
        (t • matE12) ^ 2 = 0), mul_zero, smul_zero], Finset.sum_range_succ]
    simp
  rw [htsum]; ext i j; fin_cases i <;> fin_cases j <;> simp [matE12_eq_of, Complex.real_smul]

private lemma exp_smul_matE11 (t : ℝ) :
    NormedSpace.exp (t • matE11) = Matrix.of ![![(Real.exp t : ℂ), 0], ![0, 1]] := by
  have hdiag : t • matE11 = Matrix.diagonal ![(t : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE11_eq_of, Complex.real_smul]
  rw [hdiag, Matrix.exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private lemma posA_prefixCountA_eq_of_letter_A {n : ℕ} (w : BalancedWord2 n) {j : ℕ}
    (hj : j < 2 * n) (hA : w.letter ⟨j, hj⟩ = .A) :
    ∃ hlt : prefixCountA w j < n, posA w ⟨prefixCountA w j, hlt⟩ = ⟨j, hj⟩ := by
  obtain ⟨i, hi⟩ := (mem_range_posA_iff w ⟨j, hj⟩).mpr hA
  have hcnt := prefixCountA_posA_val w i; rw [hi] at hcnt
  exact ⟨lt_of_eq_of_lt (by simpa using hcnt) i.isLt,
    (congrArg (posA w) (Fin.ext (by simpa using hcnt))).trans hi⟩

private lemma upperMat_mul (a b c d : ℂ) :
    Matrix.of ![![a, b], ![0, 1]] * Matrix.of ![![c, d], ![0, 1]] =
      Matrix.of ![![a * c, a * d + b], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Theorem (`Revision3-arXiv.tex:745-752`, part (a))**:
for `0 < n` and `w : BalancedWord2 n`,
`wordExpProd matE12 matE11 w =`
`Matrix.of ![![exp 1, (1 / n) * ∑ i, exp (heightB w i / n)], ![0, 1]]`. -/
theorem wordExpProd_matE12_matE11 {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    wordExpProd matE12 matE11 w =
      Matrix.of
        ![![(Real.exp 1 : ℂ),
            (((1 / (n : ℝ)) * ∑ i : Fin n, Real.exp ((heightB w i : ℝ) / (n : ℝ)) : ℝ) : ℂ)],
          ![0, 1]] := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let L : List (Matrix (Fin 2) (Fin 2) ℂ) := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select matE12 matE11)
  have hpref : ∀ j ≤ 2 * n, (L.take j).prod = Matrix.of
      ![![(Real.exp ((prefixCountB w j : ℝ) / (n : ℝ)) : ℂ),
          (((1 / (n : ℝ)) * ∑ i ∈ Finset.range (prefixCountA w j),
            Real.exp (if hi : i < n then (heightB w ⟨i, hi⟩ : ℝ) / (n : ℝ) else 0) : ℝ) : ℂ)],
        ![0, 1]] := fun j hj ↦ by
    induction j with
    | zero =>
      ext r c; fin_cases r <;> fin_cases c <;> simp [prefixCountB_zero, prefixCountA_zero]
    | succ k ih =>
      have hk : k < 2 * n := Nat.lt_of_succ_le hj
      rw [List.take_succ_eq_append_getElem (by simp [L, hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, ih hk.le, (by simp [L] : L[k]'(by simp [L, hk]) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select matE12 matE11))]
      cases hlet : w.letter ⟨k, hk⟩
      · rw [Letter2.select_A, exp_smul_matE12, upperMat_mul, prefixCountA_succ w hk,
          prefixCountB_succ w hk, hlet]
        obtain ⟨hlt, hpos⟩ := posA_prefixCountA_eq_of_letter_A w hk hlet
        have hh : heightB w ⟨prefixCountA w k, hlt⟩ = prefixCountB w k := by rw [heightB_def, hpos]
        simp only [↓reduceIte, reduceCtorEq, add_zero, Finset.sum_range_succ, hlt, ↓reduceDIte, hh]
        congr 1; ext r c; fin_cases r <;> fin_cases c <;> simp [mul_add, one_div]; ring
      · rw [Letter2.select_B, exp_smul_matE11, upperMat_mul, prefixCountA_succ w hk,
          prefixCountB_succ w hk, hlet]
        simp only [reduceCtorEq, ↓reduceIte, add_zero]
        congr 1; ext r c; fin_cases r <;> fin_cases c
        · dsimp only; rw [← Complex.ofReal_mul, ← Real.exp_add]
          exact congrArg Complex.ofReal (congrArg Real.exp (by push_cast; ring))
        all_goals simp
  have hfull := hpref (2 * n) le_rfl; rw [List.take_of_length_le (by simp [L])] at hfull
  rw [wordExpProd_def]; change L.prod = _
  rw [hfull, prefixCountB_two_mul, prefixCountA_two_mul, div_self hnpos.ne', (by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt] :
    (∑ i ∈ Finset.range n, Real.exp (if hi : i < n then (heightB w ⟨i, hi⟩ : ℝ) / (n : ℝ)
      else 0)) = ∑ i : Fin n, Real.exp ((heightB w i : ℝ) / (n : ℝ)))]

private lemma integral_stepFun_piece {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) (f : ℝ → ℝ)
    (hf : ∀ k < n, IntervalIntegrable (fun x ↦ f (stepFun w x)) volume
      ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ))) :
    ∫ x in (0 : ℝ)..1, f (stepFun w x) =
      (1 / (n : ℝ)) * ∑ i : Fin n, f ((heightB w i : ℝ) / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_int := intervalIntegral.sum_integral_adjacent_intervals hf
  rw [Nat.cast_zero, zero_div, div_self hnpos.ne'] at hsum_int
  rw [← hsum_int, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc ((i.val : ℝ) / (n : ℝ))
      (((i.val + 1 : ℕ) : ℝ) / (n : ℝ)) → f (stepFun w x) = f ((heightB w i : ℝ) / (n : ℝ)) := by
    filter_upwards [ae_iff.mpr (by simp [Set.ofPred_eq_eq_singleton] :
      volume {x : ℝ | ¬x ≠ ((i.val + 1 : ℕ) : ℝ) / (n : ℝ)} = 0)] with x hxne hxmem
    rw [Set.uIoc_of_le (by gcongr; exact_mod_cast Nat.le_succ i.val)] at hxmem
    rw [stepFun_apply_subinterval w i hxmem.1.le (lt_of_le_of_ne hxmem.2 hxne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    (by push_cast; ring : ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) - (i.val : ℝ) / (n : ℝ) = 1 / (n : ℝ))]

private lemma tendsto_avg_apply_discretize (L : MonotoneUnitFun) (g : ℝ → ℝ)
    (hg_cont : Continuous g) {M K : ℝ} (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M)
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |g u - g v| ≤ K * |u - v|) :
    Filter.Tendsto (fun n : ℕ ↦ if hn : 0 < n then (1 / (n : ℝ)) *
        ∑ i : Fin n, g ((heightB (discretizeMonotone L n hn) i : ℝ) / (n : ℝ)) else 0)
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, g (L.extend x))) := by
  have hK : 0 ≤ K := by
    have h := (abs_nonneg (g 0 - g 1)).trans
      (hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩)
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [one_div] using tendsto_inv_atTop_nhds_zero_nat.const_mul K)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : 0 < n := Nat.succ_le_iff.mp hn
  simp only [hnpos, ↓reduceDIte, Real.norm_eq_abs]; let w := discretizeMonotone L n hnpos
  have hi_fn (f : ℝ → ℝ) (hm : Measurable f) (hbd : ∀ x, |f x| ≤ M) (a b : ℝ) :
      IntervalIntegrable f volume a b := IntervalIntegrable.mono_fun
    (intervalIntegrable_const (μ := volume) (c := M)) hm.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact (hbd x).trans (le_abs_self M))
  have hint_w := hi_fn (fun x ↦ g (stepFun w x))
    (hg_cont.measurable.comp (stepFun_monotone w).measurable)
    (fun x ↦ hM _ ⟨stepFun_nonneg w x, stepFun_le_one w x⟩)
  have hint_L := hi_fn (fun x ↦ g (L.extend x)) (hg_cont.measurable.comp L.extend_measurable)
    (fun x ↦ hM _ ⟨L.extend_nonneg x, L.extend_le_one x⟩)
  rw [← integral_stepFun_piece hnpos w g (fun k _ ↦ hint_w _ _),
    ← intervalIntegral.integral_sub (hint_w 0 1) (hint_L 0 1)]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans <|
    (intervalIntegral.integral_mono_on (by norm_num) ((hint_w 0 1).sub (hint_L 0 1)).abs
      ((intervalIntegrable_abs_extend_sub_unit (wordStepUnitFun w) L).const_mul K) fun x hx ↦ by
        rw [wordStepUnitFun_extend_of_mem_Icc w hx]
        exact hLip _ ⟨stepFun_nonneg w x, stepFun_le_one w x⟩ _
          ⟨L.extend_nonneg x, L.extend_le_one x⟩).trans ?_
  rw [intervalIntegral.integral_const_mul, ← l1Dist_def]
  exact (mul_le_mul_of_nonneg_left (l1Dist_discretizeMonotone_le L hnpos) hK).trans_eq
    (by rw [one_div])

private noncomputable def upperExp1Mat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Real.exp 1 : ℂ), (t : ℂ)], ![0, 1]]

private lemma continuous_upperExp1Mat : Continuous upperExp1Mat :=
  continuous_matrix fun r c ↦ by
    fin_cases r <;> fin_cases c <;> simp only [upperExp1Mat, Matrix.of_apply] <;>
      first | exact continuous_const | exact Complex.continuous_ofReal

/-- **Theorem (`Revision3-arXiv.tex:754-758`, part (b))**:
for every `L : MonotoneUnitFun`,
`extendedWordExpProd matE12 matE11 L = Matrix.of ![![exp 1, ∫ x in 0..1, exp (L x)], ![0, 1]]`. -/
theorem extendedWordExpProd_matE12_matE11 (L : MonotoneUnitFun) :
    extendedWordExpProd matE12 matE11 L =
      Matrix.of ![![(Real.exp 1 : ℂ), ((∫ x in (0 : ℝ)..1, Real.exp (L.extend x) : ℝ) : ℂ)],
        ![0, 1]] := by
  have abs_exp_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |Real.exp u - Real.exp v| ≤ Real.exp 1 * |u - v| := by
    intro u hu v hv; wlog huv : u ≤ v generalizing u v
    · simpa only [abs_sub_comm] using this v hv u hu (le_of_not_ge huv)
    have hm := intervalIntegral.integral_mono_on huv
      (Real.continuous_exp.intervalIntegrable (μ := volume) u v) intervalIntegrable_const
      fun t ht ↦ Real.exp_le_exp.mpr (ht.2.trans hv.2)
    rw [integral_exp, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
    rwa [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
  have hentry := tendsto_avg_apply_discretize L Real.exp Real.continuous_exp (M := Real.exp 1)
    (fun u hu ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr hu.2) abs_exp_le
  have ht : Filter.Tendsto (fun n : ℕ ↦
      if hn : 0 < n then wordExpProd matE12 matE11 (discretizeMonotone L n hn) else 1)
      Filter.atTop (nhds (upperExp1Mat (∫ x in (0 : ℝ)..1, Real.exp (L.extend x)))) :=
    ((continuous_upperExp1Mat.tendsto _).comp hentry).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp hn
      simp only [hnpos, ↓reduceDIte, Function.comp_apply, upperExp1Mat,
        wordExpProd_matE12_matE11 hnpos])
  open scoped Matrix.Norms.Operator in
  exact tendsto_nhds_unique (tendsto_wordExpProd_discretizeMonotone matE12 matE11 L) ht

theorem exp_matE12_mul_exp_matE11 :
    NormedSpace.exp matE12 * NormedSpace.exp matE11 =
      Matrix.of ![![(Real.exp 1 : ℂ), (1 : ℂ)], ![0, 1]] := by
  rw [← one_smul ℝ matE12, ← one_smul ℝ matE11, exp_smul_matE12, exp_smul_matE11, upperMat_mul]
  simp

theorem exp_matE11_mul_exp_matE12 :
    NormedSpace.exp matE11 * NormedSpace.exp matE12 =
      Matrix.of ![![(Real.exp 1 : ℂ), (Real.exp 1 : ℂ)], ![0, 1]] := by
  rw [← one_smul ℝ matE12, ← one_smul ℝ matE11, exp_smul_matE11, exp_smul_matE12, upperMat_mul]
  simp

/-- **Remark (`Revision3-arXiv.tex:797-798`)**:
for `A = E_{12}` and `B = E_{11}`, `\mathcal{S}` is exactly the compact one-dimensional segment
connecting `exp matE12 * exp matE11` to `exp matE11 * exp matE12`. -/
theorem productClosureSet_matE12_matE11 :
    productClosureSet matE12 matE11 =
      {M : Matrix (Fin 2) (Fin 2) ℂ |
        ∃ t ∈ Set.Icc (1 : ℝ) (Real.exp 1),
          M = Matrix.of ![![(Real.exp 1 : ℂ), (t : ℂ)], ![0, 1]]} := by
  have hseg_eq : {M : Matrix (Fin 2) (Fin 2) ℂ | ∃ t ∈ Set.Icc (1 : ℝ) (Real.exp 1),
      M = upperExp1Mat t} = upperExp1Mat '' Set.Icc (1 : ℝ) (Real.exp 1) := by
    ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm]
  apply le_antisymm
  · refine closure_minimal ?_ (by
      simp only [upperExp1Mat] at hseg_eq; rw [hseg_eq]
      exact (isCompact_Icc.image continuous_upperExp1Mat).isClosed)
    intro M hM; rw [Set.mem_iUnion] at hM; rcases hM with ⟨⟨n, hn⟩, w, rfl⟩
    rw [wordExpProd_matE12_matE11 hn]; have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hge : (n : ℝ) ≤ ∑ i : Fin n, Real.exp ((heightB w i : ℝ) / (n : ℝ)) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Real.one_le_exp (by positivity : 0 ≤ (heightB w i : ℝ) / n)
    have hle : ∑ i : Fin n, Real.exp ((heightB w i : ℝ) / (n : ℝ)) ≤ (n : ℝ) * Real.exp 1 :=
      (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ((div_le_one hnpos).mpr
        (by exact_mod_cast heightB_le w i))).trans_eq
        (by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine ⟨(1 / (n : ℝ)) * ∑ i : Fin n, Real.exp ((heightB w i : ℝ) / (n : ℝ)),
      ⟨(one_div_mul_cancel hnpos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hge (by positivity)),
       (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp [hnpos.ne'])⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    have hlog_mem : Real.log t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.log_nonneg ht.1, (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one ht.1)).mpr ht.2⟩
    have hext : extendedWordExpProd matE12 matE11 (MonotoneUnitFun.const _ hlog_mem) =
        Matrix.of ![![(Real.exp 1 : ℂ), (t : ℂ)], ![0, 1]] := by
      rw [extendedWordExpProd_matE12_matE11,
        integral_unit_const_ae (Real.log t) hlog_mem Real.exp,
        Real.exp_log (lt_of_lt_of_le zero_lt_one ht.1)]
    exact hext ▸ matrix_extendedWordExpProd_mem_productClosureSet matE12 matE11 _

/-- **Discrepancy note for `Revision3-arXiv.tex:741`**:
the prose writes that `L_w` takes value `h_i(w)` rather than `h_i(w) / n` on `((i - 1) / n, i / n)`.
There exists a balanced word `w : BalancedWord2 2` (representing `BBAA`) with
`heightB w 0 = 2 ∉ Set.Icc 0 1`, whereas `stepFun w` takes values `heightB w i / 2 ∈ Set.Icc 0 1`.
-/
theorem erratum_remark_stepFun_value_counterexample :
    ∃ w : BalancedWord2 2,
      heightB w ⟨0, by decide⟩ = 2 ∧ (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∧
        stepFun w (1 / 4) = 1 ∧ stepFun w (1 / 4) ∈ Set.Icc (0 : ℝ) 1 := by
  let w : BalancedWord2 2 := wordOfHeights (fun _ ↦ 2) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hht : heightB w ⟨0, by decide⟩ = 2 := heightB_wordOfHeights _ _ _ ⟨0, by decide⟩
  have hstep : stepFun w (1 / 4) = (heightB w ⟨0, by decide⟩ : ℝ) / (2 : ℝ) :=
    stepFun_apply_subinterval w ⟨0, by decide⟩ (by norm_num) (by norm_num)
  rw [hht] at hstep; exact ⟨w, hht, by norm_num, by norm_num [hstep], by norm_num [hstep]⟩

/-! ### Quasi-commuting and commutator-eigenmatrix remarks (`Revision3-arXiv.tex:797-810`) -/

section CommutatorRemarks

private lemma hasDerivAt_exp_neg_smul_mul_const_mul_exp {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X Y : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • Y) * X * NormedSpace.exp (u • Y))
      (NormedSpace.exp ((-t) • Y) * (X * Y - Y * X) * NormedSpace.exp (t • Y)) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h1 := ((hasDerivAt_exp_smul_const' Y (-t)).scomp t (hasDerivAt_id t).neg).mul_const X
  refine (h1.mul (hasDerivAt_exp_smul_const Y t)).congr_deriv ?_
  rw [neg_smul, one_smul, neg_mul, (Commute.smul_right (Commute.refl Y) (-t)).exp_right.eq,
    (Commute.smul_right (Commute.refl Y) t).exp_right.symm.eq]; noncomm_ring

private lemma mul_exp_eq_exp_mul_add_of_commute {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {X Y : 𝔸} (hCY : Commute (X * Y - Y * X) Y)
    (t : ℝ) :
    X * NormedSpace.exp (t • Y) = NormedSpace.exp (t • Y) * (X + t • (X * Y - Y * X)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let C : 𝔸 := X * Y - Y * X
  let φ : ℝ → 𝔸 := fun u ↦ NormedSpace.exp ((-u) • Y) * X * NormedSpace.exp (u • Y) - u • C
  have hderiv : ∀ u : ℝ, HasDerivAt φ 0 u := fun u ↦ by
    have hmul : NormedSpace.exp ((-u) • Y) * C * NormedSpace.exp (u • Y) = C := by
      rw [mul_assoc, ((hCY.smul_right u).exp_right).eq, ← mul_assoc,
        ← NormedSpace.exp_add_of_commute ((Commute.refl Y).smul_left (-u) |>.smul_right u),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
    refine ((hasDerivAt_exp_neg_smul_mul_const_mul_exp X Y u).sub
      ((hasDerivAt_id u).smul_const C)).congr_deriv ?_
    change NormedSpace.exp ((-u) • Y) * C * NormedSpace.exp (u • Y) - (1 : ℝ) • C = 0
    rw [hmul, one_smul, sub_self]
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) t 0
  simp only [φ, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, sub_zero] at hconst
  have hexp_mul : NormedSpace.exp (t • Y) * NormedSpace.exp ((-t) • Y) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl Y).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [← one_mul (X * _), ← hexp_mul, mul_assoc (NormedSpace.exp (t • Y)),
    ← mul_assoc (NormedSpace.exp ((-t) • Y)) X, eq_add_of_sub_eq hconst]

/-- **Glauber / BCH identity (`[McCoy-Quasi-commutative]`, `Revision3-arXiv.tex:800-801`)**:
if `X * Y - Y * X` commutes with both `X` and `Y`, then
`exp X * exp Y = exp (X + Y + (1 / 2) • (X * Y - Y * X))`. -/
theorem exp_mul_exp_of_commute_commutator {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {X Y : 𝔸} (hCX : Commute (X * Y - Y * X) X)
    (hCY : Commute (X * Y - Y * X) Y) :
    NormedSpace.exp X * NormedSpace.exp Y =
      NormedSpace.exp (X + Y + (1 / 2 : ℝ) • (X * Y - Y * X)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let C : 𝔸 := X * Y - Y * X; have hcomm_CXY : Commute C (X + Y) := hCX.add_right hCY
  let E : ℝ → 𝔸 :=
    fun u ↦ NormedSpace.exp ((-u) • (X + Y)) * NormedSpace.exp ((-(u ^ 2 / 2 : ℝ)) • C)
  let Φ : ℝ → 𝔸 := fun u ↦ NormedSpace.exp (u • X) * NormedSpace.exp (u • Y) * E u
  have hderiv : ∀ u : ℝ, HasDerivAt Φ 0 u := fun u ↦ by
    have h1 := (hasDerivAt_exp_smul_const X u).mul (hasDerivAt_exp_smul_const Y u)
    have hE1 := (hasDerivAt_exp_smul_const' (X + Y) (-u)).scomp u (hasDerivAt_id u).neg
    have hE2 := (hasDerivAt_exp_smul_const' C (-(u ^ 2 / 2 : ℝ))).scomp u
      (by convert ((hasDerivAt_pow 2 u).div_const 2).neg using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2 : ℝ)) (-u) u)
    have hcomm_EC : NormedSpace.exp (-(u • (X + Y))) * C = C * NormedSpace.exp (-(u • (X + Y))) :=
      by rw [← neg_smul]; exact ((hcomm_CXY.symm.smul_left (-u)).exp_left).eq
    have hE : HasDerivAt E (-(X + Y + u • C) * E u) u := by
      refine (hE1.mul hE2).congr_deriv ?_; dsimp [E]
      have hterm : NormedSpace.exp (-(u • (X + Y))) *
            (-(u • (C * NormedSpace.exp (-((u ^ 2 / 2) • C))))) = -(u • C *
            (NormedSpace.exp (-(u • (X + Y))) * NormedSpace.exp (-((u ^ 2 / 2) • C)))) := by
        rw [mul_neg, mul_smul_comm, ← mul_assoc, hcomm_EC, mul_assoc, ← smul_mul_assoc]
      simp only [neg_smul, one_smul, hterm, neg_mul, neg_add, add_mul, mul_assoc]
    refine (h1.mul hE).congr_deriv ?_; dsimp only [Pi.mul_apply]
    have halg : (NormedSpace.exp (u • X) * X * NormedSpace.exp (u • Y) +
          NormedSpace.exp (u • X) * (NormedSpace.exp (u • Y) * Y)) * E u +
        NormedSpace.exp (u • X) * NormedSpace.exp (u • Y) * (-(X + Y + u • C) * E u) =
      NormedSpace.exp (u • X) * ((X * NormedSpace.exp (u • Y) + NormedSpace.exp (u • Y) * Y) -
        NormedSpace.exp (u • Y) * (X + Y + u • C)) * E u := by noncomm_ring
    rw [halg, mul_exp_eq_exp_mul_add_of_commute hCY u, ← mul_add, add_assoc X (u • C) Y,
      add_comm (u • C) Y, ← add_assoc, sub_self, mul_zero, zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    (fun u ↦ (hderiv u).deriv) 1 0
  simp only [Φ, E, one_smul, neg_zero, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, NormedSpace.exp_zero, mul_one, one_pow, neg_smul] at hconst
  have hinv : E 1 * NormedSpace.exp (X + Y + (1 / 2 : ℝ) • C) = 1 := by
    have hE1_eq : E 1 = NormedSpace.exp (-(X + Y + (1 / 2 : ℝ) • C)) := by
      dsimp [E]; rw [← NormedSpace.exp_add_of_commute
        ((hcomm_CXY.symm.smul_left (-1 : ℝ)).smul_right (-(1 ^ 2 / 2 : ℝ)))]
      congr 1; simp only [neg_smul, one_smul, one_pow]; abel
    rw [hE1_eq, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  rw [← mul_one (NormedSpace.exp X * NormedSpace.exp Y), ← hinv, ← mul_assoc,
    (by simpa [E, neg_smul, add_comm] using hconst :
      NormedSpace.exp X * NormedSpace.exp Y * E 1 = 1), one_mul]

private lemma sum_heightB_eq_sum_prefixCountB_at_A {n : ℕ} (w : BalancedWord2 n) :
    (∑ i : Fin n, (heightB w i : ℝ)) =
      ∑ j : Fin (2 * n), if w.letter j = .A then (prefixCountB w j.val : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun i _ ↦ posA w i)
    (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, letter_posA w i⟩) (fun _ _ _ _ h ↦ (posA w).injective h)
    (fun j hj ↦ by obtain ⟨i, hi⟩ := (mem_range_posA_iff w j).mpr (mem_filter.mp hj).2
                   exact ⟨i, mem_univ _, hi⟩) fun i _ ↦ by rw [heightB_def]

/-- **Quasi-commuting formula (`Revision3-arXiv.tex:800-801`)**:
when `[A, B]` commutes with both `A` and `B`, for `0 < n` and `w : BalancedWord2 n`,
`wordExpProd A B w = exp (A + B + (1 / 2 - (1 / n ^ 2) * ∑ i, heightB w i) • (A * B - B * A))`.
-/
theorem wordExpProd_of_commute_commutator {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} (hCA : Commute (A * B - B * A) A)
    (hCB : Commute (A * B - B * A) B) {n : ℕ} (hn : 0 < n) (w : BalancedWord2 n) :
    wordExpProd A B w = NormedSpace.exp (A + B +
        (1 / 2 - (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (heightB w i : ℝ)) • (A * B - B * A)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let C : 𝔸 := A * B - B * A; have hCA' : Commute C A := hCA; have hCB' : Commute C B := hCB
  let L : List 𝔸 := List.ofFn fun i : Fin (2 * n) ↦
    NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter i).select A B)
  let prefSum : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.range j,
    if hm : m < 2 * n then if w.letter ⟨m, hm⟩ = .A then (prefixCountB w m : ℝ) else 0 else 0
  have hpref : ∀ j ≤ 2 * n, (L.take j).prod = NormedSpace.exp (((prefixCountA w j : ℝ) / n) • A +
      ((prefixCountB w j : ℝ) / n) • B + ((1 / (2 * (n : ℝ) ^ 2)) *
        ((prefixCountA w j : ℝ) * (prefixCountB w j : ℝ) - 2 * prefSum j)) • C) := by
    intro j hj; induction j with
    | zero => simp [prefSum, prefixCountA_zero, prefixCountB_zero]
    | succ k ih =>
      have hk : k < 2 * n := Nat.lt_of_succ_le hj
      rw [List.take_succ_eq_append_getElem (by simp [L, hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, ih hk.le, (by simp [L] : L[k]'(by simp [L, hk]) =
          NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select A B))]
      let a : ℝ := (prefixCountA w k : ℝ) / n; let b : ℝ := (prefixCountB w k : ℝ) / n
      let α : ℝ := (1 / (2 * (n : ℝ) ^ 2)) *
        ((prefixCountA w k : ℝ) * (prefixCountB w k : ℝ) - 2 * prefSum k)
      let X : 𝔸 := a • A + b • B + α • C
      have hcomm_CX : Commute C X := ((hCA'.smul_right a).add_right
        (hCB'.smul_right b)).add_right ((Commute.refl C).smul_right α)
      have hps : prefSum (k + 1) = prefSum k +
          if w.letter ⟨k, hk⟩ = .A then (prefixCountB w k : ℝ) else 0 := by
        dsimp [prefSum]; rw [Finset.sum_range_succ]; simp [hk]
      rw [prefixCountA_succ w hk, prefixCountB_succ w hk, hps]
      change NormedSpace.exp X * NormedSpace.exp (((n : ℝ)⁻¹) • (w.letter ⟨k, hk⟩).select A B) = _
      cases hlet : w.letter ⟨k, hk⟩
      · simp only [Letter2.select_A, ↓reduceIte, reduceCtorEq, add_zero]
        have hcomm_XY : X * ((n : ℝ)⁻¹ • A) - ((n : ℝ)⁻¹ • A) * X = (-(b * (n : ℝ)⁻¹)) • C := by
          simp only [X, add_mul, mul_add, smul_mul_smul_comm, hCA'.eq, mul_comm (n : ℝ)⁻¹]
          dsimp only [C]; rw [neg_smul, smul_sub]; abel
        rw [exp_mul_exp_of_commute_commutator (by rw [hcomm_XY]; exact hcomm_CX.smul_left _)
          (by rw [hcomm_XY]; exact (hCA'.smul_right _).smul_left _), hcomm_XY, smul_smul]; congr 1
        rw [(by dsimp [a]; push_cast; field_simp [hnpos.ne'] :
            ((prefixCountA w k + 1 : ℕ) : ℝ) / n = a + (n : ℝ)⁻¹),
          (by dsimp [α, b]; push_cast; field_simp [hnpos.ne']; ring : (1 / (2 * (n : ℝ) ^ 2)) *
            (((prefixCountA w k + 1 : ℕ) : ℝ) * (prefixCountB w k : ℝ) -
              2 * (prefSum k + (prefixCountB w k : ℝ))) = α + (1 / 2 : ℝ) * -(b * (n : ℝ)⁻¹)),
          add_smul, add_smul]; dsimp only [X, b]; abel
      · simp only [Letter2.select_B, reduceCtorEq, ↓reduceIte, add_zero]
        have hcomm_XY : X * ((n : ℝ)⁻¹ • B) - ((n : ℝ)⁻¹ • B) * X = (a * (n : ℝ)⁻¹) • C := by
          simp only [X, add_mul, mul_add, smul_mul_smul_comm, hCB'.eq, mul_comm (n : ℝ)⁻¹]
          dsimp only [C]; rw [smul_sub]; abel
        rw [exp_mul_exp_of_commute_commutator (by rw [hcomm_XY]; exact hcomm_CX.smul_left _)
          (by rw [hcomm_XY]; exact (hCB'.smul_right _).smul_left _), hcomm_XY, smul_smul]; congr 1
        rw [(by dsimp [b]; push_cast; field_simp [hnpos.ne'] :
            ((prefixCountB w k + 1 : ℕ) : ℝ) / n = b + (n : ℝ)⁻¹),
          (by dsimp [α, a]; push_cast; field_simp [hnpos.ne']; ring : (1 / (2 * (n : ℝ) ^ 2)) *
            ((prefixCountA w k : ℝ) * ((prefixCountB w k + 1 : ℕ) : ℝ) - 2 * prefSum k) =
            α + (1 / 2 : ℝ) * (a * (n : ℝ)⁻¹)), add_smul, add_smul]; dsimp only [X, a]; abel
  have hfull := hpref (2 * n) le_rfl; rw [List.take_of_length_le (by simp [L])] at hfull
  rw [wordExpProd_def]; change L.prod = _
  rw [hfull, prefixCountA_two_mul, prefixCountB_two_mul, div_self hnpos.ne', one_smul, one_smul,
    (by dsimp [prefSum]; rw [sum_heightB_eq_sum_prefixCountB_at_A, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt] :
      prefSum (2 * n) = ∑ i : Fin n, (heightB w i : ℝ))]
  dsimp only [C]; congr 2; field_simp [hnpos.ne']

/-- Continuous extension of the quasi-commuting formula:
when `[A, B]` commutes with both `A` and `B`,
`extendedWordExpProd A B L = exp (A + B + (1 / 2 - ∫ x in 0..1, L.extend x) • (A * B - B * A))`.
-/
theorem extendedWordExpProd_of_commute_commutator {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} (hCA : Commute (A * B - B * A) A)
    (hCB : Commute (A * B - B * A) B) (L : MonotoneUnitFun) :
    extendedWordExpProd A B L =
      NormedSpace.exp (A + B + (1 / 2 - ∫ x in (0 : ℝ)..1, L.extend x) • (A * B - B * A)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hint_tend := tendsto_avg_apply_discretize L id continuous_id (M := 1) (K := 1)
    (fun u hu ↦ by rw [id, abs_of_nonneg hu.1]; exact hu.2) (fun u _ v _ ↦ by simp)
  have hcoeff : Filter.Tendsto (fun n : ℕ ↦ if hn : 0 < n then 1 / 2 - (1 / (n : ℝ) ^ 2) *
      ∑ i : Fin n, (heightB (discretizeMonotone L n hn) i : ℝ) else 0)
      Filter.atTop (nhds (1 / 2 - ∫ x in (0 : ℝ)..1, L.extend x)) :=
    (tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.sub hint_tend).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp hn
      simp only [hnpos, ↓reduceDIte, id_eq, div_eq_mul_inv]; rw [← Finset.sum_mul]; ring)
  have hg : Continuous fun α : ℝ ↦ NormedSpace.exp (A + B + α • (A * B - B * A)) :=
    NormedSpace.exp_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  refine tendsto_nhds_unique (tendsto_wordExpProd_discretizeMonotone A B L)
    (((hg.tendsto _).comp hcoeff).congr' (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : 0 < n := Nat.succ_le_iff.mp hn
      simp only [hnpos, ↓reduceDIte, Function.comp_apply]
      exact (wordExpProd_of_commute_commutator hCA hCB hnpos _).symm))

/-- **Curve description for quasi-commuting operators (`Revision3-arXiv.tex:800-801`)**:
when `[A, B]` commutes with both `A` and `B`, `\mathcal{S}` is the one-dimensional curve
`{exp (A + B + α • [A, B]) | α ∈ [-1/2, 1/2]}` joining `exp A * exp B` to `exp B * exp A`. -/
theorem productClosureSet_of_commute_commutator {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} (hCA : Commute (A * B - B * A) A)
    (hCB : Commute (A * B - B * A) B) :
    productClosureSet A B = {M : 𝔸 | ∃ α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        M = NormedSpace.exp (A + B + α • (A * B - B * A))} := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let γ : ℝ → 𝔸 := fun α ↦ NormedSpace.exp (A + B + α • (A * B - B * A))
  have hcont : Continuous γ :=
    NormedSpace.exp_continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have himg : {M : 𝔸 | ∃ α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), M = γ α} =
      γ '' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, eq_comm]
  apply le_antisymm
  · refine closure_minimal ?_ (by rw [himg]; exact (isCompact_Icc.image hcont).isClosed)
    intro M hM; rw [Set.mem_iUnion] at hM; rcases hM with ⟨⟨n, hn⟩, w, rfl⟩
    rw [wordExpProd_of_commute_commutator hCA hCB hn w]
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_le : (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (heightB w i : ℝ) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (c := (n : ℝ) ^ 2) ?_ (by positivity)).trans_eq
        (by field_simp [hnpos.ne'])
      simpa [sq] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (by exact_mod_cast heightB_le w i : (heightB w i : ℝ) ≤ n)
    have hnn : 0 ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (heightB w i : ℝ) := by positivity
    exact ⟨1 / 2 - (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, (heightB w i : ℝ),
      ⟨by linarith, by linarith⟩, rfl⟩
  · rintro _ ⟨α, hα, rfl⟩
    have hc : 1 / 2 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hext := extendedWordExpProd_of_commute_commutator hCA hCB (MonotoneUnitFun.const _ hc)
    rw [(by simpa using integral_unit_const_ae (1 / 2 - α) hc id :
      (∫ x in (0 : ℝ)..1, (MonotoneUnitFun.const (1 / 2 - α) hc).extend x) = 1 / 2 - α),
      sub_sub_cancel] at hext
    exact hext ▸ extendedWordExpProd_mem_productClosureSet A B _

/-- **Commutator eigenvector relation (`Revision3-arXiv.tex:803`)**:
if `A * B - B * A = s • B`, then `exp (u • A) * B * exp (-u • A) = exp (u * s) • B`, and
`exp (u • A) * exp (v • B) * exp (-u • A) = exp ((exp (u * s) * v) • B)`. -/
theorem exp_conj_of_commutator_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} {s : ℝ} (hs : A * B - B * A = s • B) (u v : ℝ) :
    NormedSpace.exp (u • A) * B * NormedSpace.exp (-(u • A)) = Real.exp (u * s) • B ∧
      NormedSpace.exp (u • A) * NormedSpace.exp (v • B) * NormedSpace.exp (-(u • A)) =
        NormedSpace.exp ((Real.exp (u * s) * v) • B) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let ψ : ℝ → 𝔸 := fun t ↦
    Real.exp (t * s) • (NormedSpace.exp ((-t) • A) * B * NormedSpace.exp (t • A))
  have hderiv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    have he := (Real.hasDerivAt_exp (t * s)).comp t ((hasDerivAt_id t).mul_const s)
    have hBA : B * A - A * B = (-s) • B := by rw [← neg_sub, hs, neg_smul]
    have hc : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-x) • A) * B * NormedSpace.exp (x • A))
        ((-s) • (NormedSpace.exp ((-t) • A) * B * NormedSpace.exp (t • A))) t := by
      simpa [hBA, smul_mul_assoc, mul_smul_comm] using
        hasDerivAt_exp_neg_smul_mul_const_mul_exp B A t
    refine (he.smul hc).congr_deriv ?_; simp only [Function.comp_def, id_eq, smul_smul, ← add_smul]
    rw [(by ring : Real.exp (t * s) * (-s) + Real.exp (t * s) * (1 * s) = 0), zero_smul]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) (-u) 0
  simp only [ψ, neg_neg, zero_mul, Real.exp_zero, neg_zero, zero_smul, NormedSpace.exp_zero,
    one_mul, mul_one] at hconst
  have hconj : NormedSpace.exp (u • A) * B * NormedSpace.exp (-(u • A)) = Real.exp (u * s) • B :=
    by simpa [neg_smul, smul_smul, ← Real.exp_add] using congrArg (Real.exp (u * s) • ·) hconst
  refine ⟨hconj, ?_⟩
  let y : 𝔸ˣ := ⟨NormedSpace.exp (u • A), NormedSpace.exp (-(u • A)),
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero],
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]⟩
  have hy := (NormedSpace.exp_units_conj y (v • B)).symm
  change NormedSpace.exp (u • A) * NormedSpace.exp (v • B) * NormedSpace.exp (-(u • A)) =
      NormedSpace.exp (NormedSpace.exp (u • A) * (v • B) * NormedSpace.exp (-(u • A))) at hy
  rw [hy, mul_smul_comm, smul_mul_assoc, hconj, smul_smul, mul_comm v]

/-- **Complex commutator eigenvector relation (`Revision3-arXiv.tex:803`)**:
for any complex complete normed algebra `𝔸` and `s u v : ℂ`, if `A * B - B * A = s • B`, then
`exp (u • A) * B * exp (-u • A) = Complex.exp (u * s) • B` and
`exp (u • A) * exp (v • B) * exp (-u • A) = exp ((Complex.exp (u * s) * v) • B)`. -/
theorem exp_conj_of_commutator_smul_complex {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {A B : 𝔸} {s : ℂ} (hs : A * B - B * A = s • B) (u v : ℂ) :
    NormedSpace.exp (u • A) * B * NormedSpace.exp (-(u • A)) = Complex.exp (u * s) • B ∧
      NormedSpace.exp (u • A) * NormedSpace.exp (v • B) * NormedSpace.exp (-(u • A)) =
        NormedSpace.exp ((Complex.exp (u * s) * v) • B) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let A' : 𝔸 := u • A
  let z : 𝔸 := (u * s) • (1 : 𝔸)
  have hBA' : B * A' - A' * B = -(z * B) := by
    dsimp [A', z]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← neg_sub, hs, smul_neg, smul_smul,
      smul_mul_assoc, one_mul]
  let ψ : ℝ → 𝔸 := fun t ↦
    NormedSpace.exp (t • z) * (NormedSpace.exp ((-t) • A') * B * NormedSpace.exp (t • A'))
  have hderiv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    have he := hasDerivAt_exp_smul_const z t
    have hc : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-x) • A') * B * NormedSpace.exp (x • A'))
        (-(NormedSpace.exp ((-t) • A') * (z * B) * NormedSpace.exp (t • A'))) t := by
      simpa [hBA'] using hasDerivAt_exp_neg_smul_mul_const_mul_exp B A' t
    have hcomm_exp : Commute (NormedSpace.exp ((-t) • A')) z :=
      ((Commute.one_right (-t • A')).smul_right (u * s)).exp_left
    refine (he.mul hc).congr_deriv ?_
    rw [← mul_assoc (NormedSpace.exp ((-t) • A')) z B, hcomm_exp.eq, mul_assoc z, mul_neg]
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) (-1) 0
  simp only [ψ, neg_neg, one_smul, neg_one_smul, neg_zero, zero_smul, NormedSpace.exp_zero,
    one_mul, mul_one] at hconst
  have hmul_z : NormedSpace.exp z * NormedSpace.exp (-z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl z).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hexp_z : NormedSpace.exp z = Complex.exp (u * s) • (1 : 𝔸) := by
    dsimp [z]
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.map_exp (algebraMap ℂ 𝔸) (continuous_algebraMap ℂ 𝔸) (u * s)).symm
  have hconj : NormedSpace.exp A' * B * NormedSpace.exp (-A') = Complex.exp (u * s) • B := by
    have h := congrArg (NormedSpace.exp z * ·) hconst
    rw [← mul_assoc, hmul_z, one_mul, hexp_z, smul_mul_assoc, one_mul] at h
    exact h
  refine ⟨hconj, ?_⟩
  let y : 𝔸ˣ := ⟨NormedSpace.exp (u • A), NormedSpace.exp (-(u • A)),
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero],
    by rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]⟩
  have hy := (NormedSpace.exp_units_conj y (v • B)).symm
  change NormedSpace.exp (u • A) * NormedSpace.exp (v • B) * NormedSpace.exp (-(u • A)) =
      NormedSpace.exp (NormedSpace.exp (u • A) * (v • B) * NormedSpace.exp (-(u • A))) at hy
  rw [hy, mul_smul_comm, smul_mul_assoc, hconj, smul_smul, mul_comm v]

/-- **Upper-triangular / diagonal commutator identity (`Revision3-arXiv.tex:805-808`)**:
for `A = Matrix.of ![![x, 1], ![0, x]]` and `B = Matrix.of ![![a, 0], ![0, b]]`,
`A = x • 1 + matE12` and `[A, B] = (b - a) • (A - x • 1)`
(with `B * matE12 - matE12 * B = (a - b) • matE12`). -/
theorem commutator_upperTriangular_diagonal (x a b : ℂ) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![x, 1], ![0, x]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![a, 0], ![0, b]]
    A = x • (1 : Matrix (Fin 2) (Fin 2) ℂ) + matE12 ∧
      A * B - B * A = (b - a) • (A - x • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      B * matE12 - matE12 * B = (a - b) • matE12 := by
  intro A B; refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, matE12_eq_of] <;> ring

end CommutatorRemarks

end Papers.arxiv_2207_00613
