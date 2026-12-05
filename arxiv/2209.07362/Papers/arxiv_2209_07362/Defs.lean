module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Petrov, "Asymptotics of Landau--Okhotin
   function", arXiv:2209.07362 (v1), https://arxiv.org/abs/2209.07362. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.MinMax
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Lattice.Nat
public import TauCeti.NumberTheory.LcmUpto
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Structural Properties of the Landau--Okhotin Function

This module formalizes the foundational definitions, structural reductions, and small-value
benchmarks from F. Petrov, *Asymptotics of Landau--Okhotin function* (`arXiv:2209.07362v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_07362.AsymptoticallyLE`, `Papers.arxiv_2209_07362.AsymptoticallyGE`:
  the asymptotic preorder relations $X \preccurlyeq Y$ ($X \le (1 + o(1)) Y$) and
  $X \succcurlyeq Y$ ($X \ge (1 + o(1)) Y$), with $\varepsilon$-characterizations, equivalence
  bridges, little-$o$ perturbation rules, constant-scaling lemmas, and power / real-power laws.
- `Papers.arxiv_2209_07362.arithProg`: infinite two-sided arithmetic progressions
  $f + d\mathbb{Z} \subseteq \mathbb{Z}$, congruence characterization of disjointness modulo
  $\mathrm{gcd}(d_1, d_2)$, and the integer density inequality
  `sum_inv_le_one_of_pairwise_disjoint_arithProg`.
- `Papers.arxiv_2209_07362.landauOkhotin`, `Papers.arxiv_2209_07362.landau`: the
  Landau--Okhotin function $\tilde{g}(n)$ and classical Landau function $g(n)$
  (`Equiv.Perm.landau`), their attainability (`isGreatest_landauOkhotin`, `isGreatest_landau`),
  symmetric group element-order characterization (`isGreatest_orderOf_perm_landau`),
  monotonicity, and exact values witnessing the strict separation $\tilde{g}(5) = 5 < 6 = g(5)$.
- `Papers.arxiv_2209_07362.sharedFactor`, `Papers.arxiv_2209_07362.coprimeQuotient`:
  Petrov's decomposition $\pi_i = q_i w_i$ with $w_i = \mathrm{gcd}(\pi_i, \mathrm{lcm}_{j \ne i}
  \pi_j)$, the least common multiple identity
  `lcm_eq_prod_coprimeQuotient_mul_lcm_sharedFactor`, pairwise coprimality
  `pairwise_coprime_coprimeQuotient`, density bound `sum_inv_sharedFactor_le_one`, and reduction
  to $q_i > 1$ (`exists_reduced_isLandauOkhotinTuple`).

## Source correspondence

- Asymptotic notations $X \sim Y$, $X \preccurlyeq Y$, $X \succcurlyeq Y$ (`main.tex`,
  lines 30--36): `AsymptoticallyLE`, `AsymptoticallyGE`,
  `isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE`.
- Definitions of $\tilde{g}(n)$, $g(n)$, and maximal element order in $S_n$ (`main.tex`,
  lines 43--63): `IsLandauTuple`, `HasDisjointArithProgs`, `IsLandauOkhotinTuple`,
  `landauOkhotin`, `landau`, `isGreatest_orderOf_perm_landau`.
- Factorization $\pi_i = q_i w_i$, equation `\eqref{lcm-above}`, pairwise coprimality of $q_i$,
  disjointness of $f_i + w_i\mathbb{Z}$, density bound $\sum 1/w_i \le 1$, and removal of indices
  with $q_i = 1$ (`main.tex`, lines 192--225): `sharedFactor`, `coprimeQuotient`,
  `lcm_eq_prod_coprimeQuotient_mul_lcm_sharedFactor`, `pairwise_coprime_coprimeQuotient`,
  `gcd_sharedFactor_eq_gcd`, `hasDisjointArithProgs_sharedFactor`, `sum_inv_sharedFactor_le_one`,
  `exists_reduced_isLandauOkhotinTuple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07362

/-! ### Asymptotic preorder relations -/

/-- The asymptotic upper bound relation $X \preccurlyeq Y$ along a filter `l`, meaning that
$X(x) \le (1 + \varphi(x)) Y(x)$ eventually along `l` for some function $\varphi \to 0$. -/
def AsymptoticallyLE {α : Type*} (l : Filter α) (X Y : α → ℝ) : Prop :=
  ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, X x ≤ (1 + φ x) * Y x

/-- Definitional unfolding of `AsymptoticallyLE`. -/
theorem asymptoticallyLE_def {α : Type*} (l : Filter α) (X Y : α → ℝ) :
    AsymptoticallyLE l X Y =
      ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, X x ≤ (1 + φ x) * Y x := by
  rfl

/-- Characterization of `AsymptoticallyLE` in terms of an error function tending to `0`. -/
@[simp, grind =]
theorem asymptoticallyLE_iff {α : Type*} {l : Filter α} {X Y : α → ℝ} :
    AsymptoticallyLE l X Y ↔
      ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, X x ≤ (1 + φ x) * Y x :=
  Iff.rfl

/-- The asymptotic lower bound relation $X \succcurlyeq Y$ along a filter `l`, meaning that
$(1 + \varphi(x)) Y(x) \le X(x)$ eventually along `l` for some function $\varphi \to 0$. -/
def AsymptoticallyGE {α : Type*} (l : Filter α) (X Y : α → ℝ) : Prop :=
  ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, (1 + φ x) * Y x ≤ X x

/-- Definitional unfolding of `AsymptoticallyGE`. -/
theorem asymptoticallyGE_def {α : Type*} (l : Filter α) (X Y : α → ℝ) :
    AsymptoticallyGE l X Y =
      ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, (1 + φ x) * Y x ≤ X x := by
  rfl

/-- Characterization of `AsymptoticallyGE` in terms of an error function tending to `0`. -/
@[simp, grind =]
theorem asymptoticallyGE_iff {α : Type*} {l : Filter α} {X Y : α → ℝ} :
    AsymptoticallyGE l X Y ↔
      ∃ φ : α → ℝ, Filter.Tendsto φ l (nhds 0) ∧ ∀ᶠ x in l, (1 + φ x) * Y x ≤ X x :=
  Iff.rfl

/-- When $Y \ge 0$ eventually, $X \preccurlyeq Y$ holds if and only if $X \le (1 + \varepsilon) Y$
eventually for every $\varepsilon > 0$. -/
theorem asymptoticallyLE_iff_forall_pos {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hY : ∀ᶠ x in l, 0 ≤ Y x) :
    AsymptoticallyLE l X Y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, X x ≤ (1 + ε) * Y x := by
  constructor
  · rintro ⟨φ, hφ, hXY⟩ ε hε
    filter_upwards [hY, hXY, (tendsto_order.mp hφ).2 ε hε] with x hxY hxXY hxφ
    exact hxXY.trans (mul_le_mul_of_nonneg_right (by linarith) hxY)
  · intro h
    classical
    let φ : α → ℝ := fun x ↦ if Y x = 0 then 0 else max 0 (X x / Y x - 1)
    refine ⟨φ, tendsto_order.mpr ⟨fun a ha ↦ Filter.Eventually.of_forall fun x ↦ ?_,
      fun b hb ↦ ?_⟩, ?_⟩
    · dsimp only [φ]
      split_ifs
      · exact ha
      · exact ha.trans_le (le_max_left 0 _)
    · filter_upwards [hY, h (b / 2) (half_pos hb)] with x hxY hx
      dsimp only [φ]
      split_ifs with h0
      · exact hb
      · have hypos : 0 < Y x := lt_of_le_of_ne hxY (Ne.symm h0)
        have hdiv : X x / Y x - 1 ≤ b / 2 := by linarith [(div_le_iff₀ hypos).mpr hx]
        exact (max_le_iff.mpr ⟨(half_pos hb).le, hdiv⟩).trans_lt (half_lt_self hb)
    · filter_upwards [hY, h 1 zero_lt_one] with x hxY hx1
      dsimp only [φ]
      split_ifs with h0
      · rw [h0] at hx1 ⊢
        linarith
      · have hle : 1 + (X x / Y x - 1) ≤ 1 + max 0 (X x / Y x - 1) :=
          add_le_add_right (le_max_right _ _) 1
        have hmul := mul_le_mul_of_nonneg_right hle hxY
        have hident : (1 + (X x / Y x - 1)) * Y x = X x := by
          rw [add_sub_cancel, div_mul_cancel₀ (X x) h0]
        linarith

/-- When $Y \ge 0$ eventually, $X \succcurlyeq Y$ holds if and only if $(1 - \varepsilon) Y \le X$
eventually for every $\varepsilon > 0$. -/
theorem asymptoticallyGE_iff_forall_pos {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hY : ∀ᶠ x in l, 0 ≤ Y x) :
    AsymptoticallyGE l X Y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, (1 - ε) * Y x ≤ X x := by
  constructor
  · rintro ⟨φ, hφ, hXY⟩ ε hε
    filter_upwards [hY, hXY, (tendsto_order.mp hφ).1 (-ε) (neg_lt_zero.mpr hε)] with x hxY hxXY hxφ
    exact (mul_le_mul_of_nonneg_right (by linarith) hxY).trans hxXY
  · intro h
    classical
    let φ : α → ℝ := fun x ↦ if Y x = 0 then 0 else min 0 (X x / Y x - 1)
    refine ⟨φ, tendsto_order.mpr ⟨fun a ha ↦ ?_,
      fun b hb ↦ Filter.Eventually.of_forall fun x ↦ ?_⟩, ?_⟩
    · filter_upwards [hY, h (-a / 2) (half_pos (neg_pos.mpr ha))] with x hxY hx
      dsimp only [φ]
      split_ifs with h0
      · exact ha
      · have hypos : 0 < Y x := lt_of_le_of_ne hxY (Ne.symm h0)
        have hdiv : a / 2 ≤ X x / Y x - 1 := by linarith [(le_div_iff₀ hypos).mpr hx]
        exact lt_min ha ((by linarith : a < a / 2).trans_le hdiv)
    · dsimp only [φ]
      split_ifs
      · exact hb
      · exact (min_le_left 0 _).trans_lt hb
    · filter_upwards [hY, h 1 zero_lt_one] with x hxY hx1
      dsimp only [φ]
      split_ifs with h0
      · rw [h0] at hx1 ⊢
        linarith
      · have hle : 1 + min 0 (X x / Y x - 1) ≤ 1 + (X x / Y x - 1) :=
          add_le_add_right (min_le_right _ _) 1
        have hmul := mul_le_mul_of_nonneg_right hle hxY
        have hident : (1 + (X x / Y x - 1)) * Y x = X x := by
          rw [add_sub_cancel, div_mul_cancel₀ (X x) h0]
        linarith

/-- Asymptotic equivalence $X \sim Y$ implies $X \preccurlyeq Y$. -/
theorem AsymptoticallyLE.of_isEquivalent {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (h : Asymptotics.IsEquivalent l X Y) : AsymptoticallyLE l X Y := by
  obtain ⟨φ, hφ, hXY⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp h
  refine ⟨fun x ↦ φ x - 1, ?_, ?_⟩
  · simpa using hφ.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hXY] with x hx
    have hxeq : X x = φ x * Y x := hx
    linarith

/-- Asymptotic equivalence $X \sim Y$ implies $X \succcurlyeq Y$. -/
theorem AsymptoticallyGE.of_isEquivalent {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (h : Asymptotics.IsEquivalent l X Y) : AsymptoticallyGE l X Y := by
  obtain ⟨φ, hφ, hXY⟩ := Asymptotics.isEquivalent_iff_exists_eq_mul.mp h
  refine ⟨fun x ↦ φ x - 1, ?_, ?_⟩
  · simpa using hφ.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hXY] with x hx
    have hxeq : X x = φ x * Y x := hx
    linarith

/-- When $Y > 0$ eventually, asymptotic equivalence $X \sim Y$ holds if and only if both
$X \preccurlyeq Y$ and $X \succcurlyeq Y$ hold. -/
theorem isEquivalent_iff_asymptoticallyLE_and_asymptoticallyGE {α : Type*} {l : Filter α}
    {X Y : α → ℝ} (hY : ∀ᶠ x in l, 0 < Y x) :
    Asymptotics.IsEquivalent l X Y ↔ AsymptoticallyLE l X Y ∧ AsymptoticallyGE l X Y := by
  refine ⟨fun h ↦ ⟨AsymptoticallyLE.of_isEquivalent h, AsymptoticallyGE.of_isEquivalent h⟩, ?_⟩
  rintro ⟨⟨φ₁, hφ₁, hle⟩, ⟨φ₂, hφ₂, hge⟩⟩
  rw [Asymptotics.isEquivalent_iff_exists_eq_mul]
  classical
  let ψ : α → ℝ := fun x ↦ if 0 < Y x then X x / Y x else 1
  refine ⟨ψ, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun x ↦ 1 + φ₂ x) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hφ₂
    have h2 : Filter.Tendsto (fun x ↦ 1 + φ₁ x) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hφ₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hY, hge] with x hxY hxge
      simp only [ψ, hxY, ↓reduceIte]
      exact (le_div_iff₀ hxY).mpr hxge
    · filter_upwards [hY, hle] with x hxY hxle
      simp only [ψ, hxY, ↓reduceIte]
      exact (div_le_iff₀ hxY).mpr hxle
  · filter_upwards [hY] with x hxY
    simp only [ψ, hxY, ↓reduceIte, Pi.mul_apply]
    exact (div_mul_cancel₀ (X x) hxY.ne').symm

/-- Reflexivity of `AsymptoticallyLE`. -/
theorem AsymptoticallyLE.refl {α : Type*} (l : Filter α) (X : α → ℝ) :
    AsymptoticallyLE l X X :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun _ ↦ by linarith⟩

/-- Reflexivity of `AsymptoticallyGE`. -/
theorem AsymptoticallyGE.refl {α : Type*} (l : Filter α) (X : α → ℝ) :
    AsymptoticallyGE l X X :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun _ ↦ by linarith⟩

/-- Eventual pointwise inequality implies `AsymptoticallyLE`. -/
theorem AsymptoticallyLE.of_eventually_le {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (h : ∀ᶠ x in l, X x ≤ Y x) : AsymptoticallyLE l X Y :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, h.mono fun _ hx ↦ by linarith⟩

/-- Eventual pointwise inequality implies `AsymptoticallyGE`. -/
theorem AsymptoticallyGE.of_eventually_ge {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (h : ∀ᶠ x in l, Y x ≤ X x) : AsymptoticallyGE l X Y :=
  ⟨fun _ ↦ 0, tendsto_const_nhds, h.mono fun _ hx ↦ by linarith⟩

/-- Transitivity of `AsymptoticallyLE` when the final function is eventually nonnegative. -/
theorem AsymptoticallyLE.trans {α : Type*} {l : Filter α} {X Y Z : α → ℝ}
    (hXY : AsymptoticallyLE l X Y) (hYZ : AsymptoticallyLE l Y Z)
    (hZ : ∀ᶠ x in l, 0 ≤ Z x) : AsymptoticallyLE l X Z := by
  obtain ⟨φ₁, hφ₁, h₁⟩ := hXY
  obtain ⟨φ₂, hφ₂, h₂⟩ := hYZ
  refine ⟨fun x ↦ φ₁ x + φ₂ x + φ₁ x * φ₂ x, ?_, ?_⟩
  · have hprod : Filter.Tendsto (fun x ↦ φ₁ x * φ₂ x) l (nhds 0) := by simpa using hφ₁.mul hφ₂
    have hsum : Filter.Tendsto (fun x ↦ φ₁ x + φ₂ x) l (nhds 0) := by simpa using hφ₁.add hφ₂
    simpa using hsum.add hprod
  · have hφ₁' : ∀ᶠ x in l, 0 ≤ 1 + φ₁ x :=
      (tendsto_order.mp hφ₁).1 (-1) (by norm_num) |>.mono fun _ hx ↦ by linarith
    filter_upwards [h₁, h₂, hZ, hφ₁'] with x hx₁ hx₂ _ hxφ₁
    calc
      X x ≤ (1 + φ₁ x) * Y x := hx₁
      _ ≤ (1 + φ₁ x) * ((1 + φ₂ x) * Z x) := mul_le_mul_of_nonneg_left hx₂ hxφ₁
      _ = (1 + (φ₁ x + φ₂ x + φ₁ x * φ₂ x)) * Z x := by ring

/-- Transitivity of `AsymptoticallyGE` when the final function is eventually nonnegative. -/
theorem AsymptoticallyGE.trans {α : Type*} {l : Filter α} {X Y Z : α → ℝ}
    (hXY : AsymptoticallyGE l X Y) (hYZ : AsymptoticallyGE l Y Z)
    (hZ : ∀ᶠ x in l, 0 ≤ Z x) : AsymptoticallyGE l X Z := by
  obtain ⟨φ₁, hφ₁, h₁⟩ := hXY
  obtain ⟨φ₂, hφ₂, h₂⟩ := hYZ
  refine ⟨fun x ↦ φ₁ x + φ₂ x + φ₁ x * φ₂ x, ?_, ?_⟩
  · have hprod : Filter.Tendsto (fun x ↦ φ₁ x * φ₂ x) l (nhds 0) := by simpa using hφ₁.mul hφ₂
    have hsum : Filter.Tendsto (fun x ↦ φ₁ x + φ₂ x) l (nhds 0) := by simpa using hφ₁.add hφ₂
    simpa using hsum.add hprod
  · have hφ₁' : ∀ᶠ x in l, 0 ≤ 1 + φ₁ x :=
      (tendsto_order.mp hφ₁).1 (-1) (by norm_num) |>.mono fun _ hx ↦ by linarith
    filter_upwards [h₁, h₂, hZ, hφ₁'] with x hx₁ hx₂ _ hxφ₁
    calc
      (1 + (φ₁ x + φ₂ x + φ₁ x * φ₂ x)) * Z x = (1 + φ₁ x) * ((1 + φ₂ x) * Z x) := by ring
      _ ≤ (1 + φ₁ x) * Y x := mul_le_mul_of_nonneg_left hx₂ hxφ₁
      _ ≤ X x := hx₁

/-- Duality between `AsymptoticallyLE` and `AsymptoticallyGE` for eventually nonnegative
functions. -/
theorem asymptoticallyLE_iff_asymptoticallyGE {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hX : ∀ᶠ x in l, 0 ≤ X x) (hY : ∀ᶠ x in l, 0 ≤ Y x) :
    AsymptoticallyLE l X Y ↔ AsymptoticallyGE l Y X := by
  rw [asymptoticallyLE_iff_forall_pos hY, asymptoticallyGE_iff_forall_pos hX]
  constructor
  · intro h ε hε
    let η : ℝ := min ε (1 / 2)
    have hη : 0 < η := lt_min hε (by norm_num)
    have hden : 0 < 1 - η := by linarith [min_le_right ε (1 / 2)]
    filter_upwards [hX, h (η / (1 - η)) (div_pos hη hden)] with x hxX hx
    have h1δ : 1 + η / (1 - η) = 1 / (1 - η) := by field_simp; ring
    rw [h1δ] at hx
    have hmul := mul_le_mul_of_nonneg_left hx hden.le
    have hcancel : (1 - η) * (1 / (1 - η) * Y x) = Y x := by field_simp
    rw [hcancel] at hmul
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) hxX).trans hmul
  · intro h ε hε
    have h1ε : 0 < 1 + ε := by linarith
    filter_upwards [hY, h (ε / (1 + ε)) (div_pos hε h1ε)] with x _ hx
    have h1δ : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp; ring
    rw [h1δ] at hx
    have hmul := mul_le_mul_of_nonneg_left hx h1ε.le
    have hcancel : (1 + ε) * (1 / (1 + ε) * X x) = X x := by field_simp
    linarith

/-- Scaling the right-hand side of `AsymptoticallyLE` by a constant factor $c \ge 1$ when the
right-hand side is eventually nonnegative. -/
theorem AsymptoticallyLE.trans_const_mul {α : Type*} {l : Filter α} {X Y : α → ℝ} {c : ℝ}
    (h : AsymptoticallyLE l X Y) (hc : 1 ≤ c) (hY : ∀ᶠ x in l, 0 ≤ Y x) :
    AsymptoticallyLE l X (fun x ↦ c * Y x) := by
  have hcY : ∀ᶠ x in l, 0 ≤ c * Y x := hY.mono fun _ hx ↦ mul_nonneg (by linarith) hx
  rw [asymptoticallyLE_iff_forall_pos hcY]
  intro ε hε
  filter_upwards [hY, (asymptoticallyLE_iff_forall_pos hY).mp h ε hε] with x hxY hx
  have hcy : Y x ≤ c * Y x := le_mul_of_one_le_left hxY hc
  exact hx.trans (mul_le_mul_of_nonneg_left hcy (by linarith))

/-- Increasing a nonnegative constant factor on the right-hand side preserves
`AsymptoticallyLE`. -/
theorem AsymptoticallyLE.of_const_le {α : Type*} {l : Filter α} {X Y : α → ℝ} {c₁ c₂ : ℝ}
    (h : AsymptoticallyLE l X (fun x ↦ c₁ * Y x)) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hY : ∀ᶠ x in l, 0 ≤ Y x) : AsymptoticallyLE l X (fun x ↦ c₂ * Y x) := by
  have hc₁Y : ∀ᶠ x in l, 0 ≤ c₁ * Y x := hY.mono fun _ hx ↦ mul_nonneg hc₁ hx
  have hc₂Y : ∀ᶠ x in l, 0 ≤ c₂ * Y x := hY.mono fun _ hx ↦ mul_nonneg (hc₁.trans hc) hx
  rw [asymptoticallyLE_iff_forall_pos hc₂Y]
  intro ε hε
  filter_upwards [hY, (asymptoticallyLE_iff_forall_pos hc₁Y).mp h ε hε] with x hxY hx
  exact hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hxY) (by linarith))

/-- Decreasing a constant factor on the right-hand side preserves `AsymptoticallyGE` when the
base function is eventually nonnegative. -/
theorem AsymptoticallyGE.of_const_le {α : Type*} {l : Filter α} {X Y : α → ℝ} {c₁ c₂ : ℝ}
    (h : AsymptoticallyGE l X (fun x ↦ c₂ * Y x)) (hc₂ : 0 ≤ c₂) (hc : c₁ ≤ c₂)
    (hY : ∀ᶠ x in l, 0 ≤ Y x) : AsymptoticallyGE l X (fun x ↦ c₁ * Y x) := by
  by_cases hc₁ : 0 ≤ c₁
  · have hc₁Y : ∀ᶠ x in l, 0 ≤ c₁ * Y x := hY.mono fun _ hx ↦ mul_nonneg hc₁ hx
    have hc₂Y : ∀ᶠ x in l, 0 ≤ c₂ * Y x := hY.mono fun _ hx ↦ mul_nonneg hc₂ hx
    rw [asymptoticallyGE_iff_forall_pos hc₁Y]
    intro ε hε
    let ε' : ℝ := min ε (1 / 2)
    have hε' : 0 < ε' := lt_min hε (by norm_num)
    have h1ε' : 0 ≤ 1 - ε' := by linarith [min_le_right ε (1 / 2)]
    filter_upwards [hY, (asymptoticallyGE_iff_forall_pos hc₂Y).mp h ε' hε'] with x hxY hx
    have hstep1 : (1 - ε) * (c₁ * Y x) ≤ (1 - ε') * (c₁ * Y x) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) 1) (mul_nonneg hc₁ hxY)
    have hstep2 : (1 - ε') * (c₁ * Y x) ≤ (1 - ε') * (c₂ * Y x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hxY) h1ε'
    exact (hstep1.trans hstep2).trans hx
  · push Not at hc₁
    obtain ⟨φ, hφ, hge⟩ := h
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    have hφ' : ∀ᶠ x in l, 0 ≤ 1 + φ x :=
      (tendsto_order.mp hφ).1 (-1) (by norm_num) |>.mono fun _ hx ↦ by linarith
    filter_upwards [hY, hge, hφ'] with x hxY hxge hxφ
    have hneg : (1 + (0 : ℝ)) * (c₁ * Y x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg hc₁.le hxY)
    exact (hneg.trans (mul_nonneg hxφ (mul_nonneg hc₂ hxY))).trans hxge

/-- Strict constant-lowering rule for `AsymptoticallyGE`. -/
theorem AsymptoticallyGE.of_const_lt {α : Type*} {l : Filter α} {X Y : α → ℝ} {c₁ c₂ : ℝ}
    (h : AsymptoticallyGE l X (fun x ↦ c₂ * Y x)) (hc₂ : 0 ≤ c₂) (hc : c₁ < c₂)
    (hY : ∀ᶠ x in l, 0 ≤ Y x) : AsymptoticallyGE l X (fun x ↦ c₁ * Y x) :=
  h.of_const_le hc₂ hc.le hY

/-- Passage to the supremum of constants in `AsymptoticallyGE`: if $X \succcurlyeq c' Y$ holds
for every $c' \in (0, c)$, where $c > 0$ and $Y \ge 0$ eventually, then $X \succcurlyeq c Y$. -/
theorem AsymptoticallyGE.of_forall_pos_lt {α : Type*} {l : Filter α} {X Y : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hY : ∀ᶠ x in l, 0 ≤ Y x)
    (h : ∀ c' : ℝ, 0 < c' → c' < c → AsymptoticallyGE l X (fun x ↦ c' * Y x)) :
    AsymptoticallyGE l X (fun x ↦ c * Y x) := by
  have hcY : ∀ᶠ x in l, 0 ≤ c * Y x := hY.mono fun _ hx ↦ mul_nonneg hc.le hx
  rw [asymptoticallyGE_iff_forall_pos hcY]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδlt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let c' : ℝ := (1 - δ) * c
  have hc'pos : 0 < c' := mul_pos (by linarith) hc
  have hc'lt : c' < c := by
    calc
      (1 - δ) * c < 1 * c := mul_lt_mul_of_pos_right (by linarith) hc
      _ = c := one_mul c
  have hc'Y : ∀ᶠ x in l, 0 ≤ c' * Y x := hY.mono fun _ hx ↦ mul_nonneg hc'pos.le hx
  filter_upwards [hY, (asymptoticallyGE_iff_forall_pos hc'Y).mp (h c' hc'pos hc'lt) δ hδpos] with
    x hxY hx
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hcoef : 1 - ε ≤ (1 - δ) * (1 - δ) := by
    have hsq : 0 ≤ δ * δ := mul_self_nonneg δ
    linarith
  have hmul : (1 - ε) * (c * Y x) ≤ (1 - δ) * (c' * Y x) := by
    dsimp only [c']
    have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hc.le hxY)
    linarith [show (1 - δ) * (1 - δ) * (c * Y x) = (1 - δ) * ((1 - δ) * c * Y x) by ring]
  exact hmul.trans hx

/-- Adding a little-$o$ perturbation preserves `AsymptoticallyLE` when the right-hand side is
eventually nonnegative. -/
theorem AsymptoticallyLE.add_isLittleO {α : Type*} {l : Filter α} {X Y Z : α → ℝ}
    (hXY : AsymptoticallyLE l X Y) (hY : ∀ᶠ x in l, 0 ≤ Y x)
    (hZY : Asymptotics.IsLittleO l Z Y) :
    AsymptoticallyLE l (fun x ↦ X x + Z x) Y := by
  rw [asymptoticallyLE_iff_forall_pos hY] at hXY ⊢
  intro ε hε
  filter_upwards [hY, hXY (ε / 2) (half_pos hε), hZY.bound (half_pos hε)] with x hxY hx1 hx2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hxY] at hx2
  linarith [(le_abs_self (Z x)).trans hx2]

/-- Adding a little-$o$ perturbation preserves `AsymptoticallyGE` when the right-hand side is
eventually nonnegative. -/
theorem AsymptoticallyGE.add_isLittleO {α : Type*} {l : Filter α} {X Y Z : α → ℝ}
    (hXY : AsymptoticallyGE l X Y) (hY : ∀ᶠ x in l, 0 ≤ Y x)
    (hZY : Asymptotics.IsLittleO l Z Y) :
    AsymptoticallyGE l (fun x ↦ X x + Z x) Y := by
  rw [asymptoticallyGE_iff_forall_pos hY] at hXY ⊢
  intro ε hε
  filter_upwards [hY, hXY (ε / 2) (half_pos hε), hZY.bound (half_pos hε)] with x hxY hx1 hx2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hxY] at hx2
  linarith [neg_le_of_abs_le hx2]

/-- Raising eventually nonnegative functions to a natural power `m` preserves
`AsymptoticallyLE`. -/
theorem AsymptoticallyLE.pow {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hXY : AsymptoticallyLE l X Y) (hX : ∀ᶠ x in l, 0 ≤ X x) (hY : ∀ᶠ x in l, 0 ≤ Y x)
    (m : ℕ) :
    AsymptoticallyLE l (fun x ↦ X x ^ m) (fun x ↦ Y x ^ m) := by
  obtain ⟨φ, hφ, hle⟩ := hXY
  refine ⟨fun x ↦ (1 + max 0 (φ x)) ^ m - 1, ?_, ?_⟩
  · have hmax0 : Filter.Tendsto (fun x ↦ max (0 : ℝ) (φ x)) l (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hφ
    have hm : Filter.Tendsto (fun x ↦ 1 + max (0 : ℝ) (φ x)) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hmax0
    have hp : Filter.Tendsto (fun x ↦ (1 + max (0 : ℝ) (φ x)) ^ m) l (nhds 1) := by
      simpa using hm.pow m
    simpa using hp.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hX, hY, hle] with x hxX hxY hxle
    have hmax : X x ≤ (1 + max 0 (φ x)) * Y x :=
      hxle.trans (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right _ _) 1) hxY)
    have hpow := pow_le_pow_left₀ hxX hmax m
    rw [mul_pow, ← add_sub_cancel 1 ((1 + max 0 (φ x)) ^ m)] at hpow
    simpa [add_sub_assoc] using hpow

/-- Raising eventually nonnegative functions to a natural power `m` preserves
`AsymptoticallyGE`. -/
theorem AsymptoticallyGE.pow {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hXY : AsymptoticallyGE l X Y) (hY : ∀ᶠ x in l, 0 ≤ Y x) (m : ℕ) :
    AsymptoticallyGE l (fun x ↦ X x ^ m) (fun x ↦ Y x ^ m) := by
  obtain ⟨φ, hφ, hge⟩ := hXY
  refine ⟨fun x ↦ (1 + φ x) ^ m - 1, ?_, ?_⟩
  · have hm : Filter.Tendsto (fun x ↦ 1 + φ x) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hφ
    have hp : Filter.Tendsto (fun x ↦ (1 + φ x) ^ m) l (nhds 1) := by simpa using hm.pow m
    simpa using hp.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · have hφ' : ∀ᶠ x in l, 0 ≤ 1 + φ x :=
      (tendsto_order.mp hφ).1 (-1) (by norm_num) |>.mono fun _ hx ↦ by linarith
    filter_upwards [hY, hge, hφ'] with x hxY hxge hxφ
    have hpow := pow_le_pow_left₀ (mul_nonneg hxφ hxY) hxge m
    rw [mul_pow] at hpow
    simpa [add_sub_cancel] using hpow

/-- Raising eventually nonnegative functions to a positive real power `r > 0` preserves
`AsymptoticallyLE`. -/
theorem AsymptoticallyLE.rpow {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hXY : AsymptoticallyLE l X Y) (hX : ∀ᶠ x in l, 0 ≤ X x) (hY : ∀ᶠ x in l, 0 ≤ Y x)
    {r : ℝ} (hr : 0 < r) :
    AsymptoticallyLE l (fun x ↦ Real.rpow (X x) r) (fun x ↦ Real.rpow (Y x) r) := by
  obtain ⟨φ, hφ, hle⟩ := hXY
  refine ⟨fun x ↦ Real.rpow (1 + max 0 (φ x)) r - 1, ?_, ?_⟩
  · have hmax0 : Filter.Tendsto (fun x ↦ max (0 : ℝ) (φ x)) l (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hφ
    have hm : Filter.Tendsto (fun x ↦ 1 + max (0 : ℝ) (φ x)) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hmax0
    have hp : Filter.Tendsto (fun x ↦ Real.rpow (1 + max (0 : ℝ) (φ x)) r) l (nhds 1) := by
      have hcont := (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hcont
      exact hcont.comp hm
    simpa using hp.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · filter_upwards [hX, hY, hle] with x hxX hxY hxle
    have hpos : 0 ≤ 1 + max 0 (φ x) := by linarith [le_max_left (0 : ℝ) (φ x)]
    have hmax : X x ≤ (1 + max 0 (φ x)) * Y x :=
      hxle.trans (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right _ _) 1) hxY)
    have hrpow := Real.rpow_le_rpow hxX hmax hr.le
    rw [Real.mul_rpow hpos hxY] at hrpow
    simpa [add_sub_cancel] using hrpow

/-- Raising eventually nonnegative functions to a positive real power `r > 0` preserves
`AsymptoticallyGE`. -/
theorem AsymptoticallyGE.rpow {α : Type*} {l : Filter α} {X Y : α → ℝ}
    (hXY : AsymptoticallyGE l X Y) (hY : ∀ᶠ x in l, 0 ≤ Y x) {r : ℝ} (hr : 0 < r) :
    AsymptoticallyGE l (fun x ↦ Real.rpow (X x) r) (fun x ↦ Real.rpow (Y x) r) := by
  obtain ⟨φ, hφ, hge⟩ := hXY
  refine ⟨fun x ↦ Real.rpow (1 + φ x) r - 1, ?_, ?_⟩
  · have hm : Filter.Tendsto (fun x ↦ 1 + φ x) l (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hφ
    have hp : Filter.Tendsto (fun x ↦ Real.rpow (1 + φ x) r) l (nhds 1) := by
      have hcont := (Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hcont
      exact hcont.comp hm
    simpa using hp.sub (tendsto_const_nhds (x := (1 : ℝ)))
  · have hφ' : ∀ᶠ x in l, 0 ≤ 1 + φ x :=
      (tendsto_order.mp hφ).1 (-1) (by norm_num) |>.mono fun _ hx ↦ by linarith
    filter_upwards [hY, hge, hφ'] with x hxY hxge hxφ
    have hrpow := Real.rpow_le_rpow (mul_nonneg hxφ hxY) hxge hr.le
    rw [Real.mul_rpow hxφ hxY] at hrpow
    simpa [add_sub_cancel] using hrpow

/-! ### Infinite arithmetic progressions and integer density -/

/-- The two-sided infinite arithmetic progression $f + d\mathbb{Z} \subseteq \mathbb{Z}$ with
initial residue `f` and common difference `d`. -/
def arithProg (f : ℤ) (d : ℕ) : Set ℤ :=
  {x : ℤ | ∃ z : ℤ, x = f + (d : ℤ) * z}

/-- Definitional unfolding of `arithProg`. -/
theorem arithProg_def (f : ℤ) (d : ℕ) :
    arithProg f d = {x : ℤ | ∃ z : ℤ, x = f + (d : ℤ) * z} := by
  rfl

/-- Membership in `arithProg f d` holds if and only if the integer has the form `f + d * z`. -/
@[simp, grind =]
theorem mem_arithProg_iff {f x : ℤ} {d : ℕ} :
    x ∈ arithProg f d ↔ ∃ z : ℤ, x = f + (d : ℤ) * z :=
  Iff.rfl

/-- Membership in `arithProg f d` is equivalent to congruence to `f` modulo `d`. -/
theorem mem_arithProg_iff_modEq {f x : ℤ} {d : ℕ} :
    x ∈ arithProg f d ↔ x ≡ f [ZMOD (d : ℤ)] := by
  rw [mem_arithProg_iff, Int.modEq_iff_add_fac]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨-z, by linarith⟩, fun ⟨z, hz⟩ ↦ ⟨-z, by linarith⟩⟩

/-- If `d₁ ∣ d₂`, then the progression `arithProg f d₂` is contained in `arithProg f d₁`. -/
theorem arithProg_subset_of_dvd {f : ℤ} {d₁ d₂ : ℕ} (h : d₁ ∣ d₂) :
    arithProg f d₂ ⊆ arithProg f d₁ := by
  obtain ⟨k, rfl⟩ := h
  rintro x ⟨z, rfl⟩
  exact ⟨(k : ℤ) * z, by push_cast; ring⟩

/-- Two arithmetic progressions $f_1 + d_1\mathbb{Z}$ and $f_2 + d_2\mathbb{Z}$ are disjoint if
and only if $f_1 \not\equiv f_2 \pmod{\mathrm{gcd}(d_1, d_2)}$. -/
theorem disjoint_arithProg_iff_not_modEq_gcd {f₁ f₂ : ℤ} {d₁ d₂ : ℕ} :
    Disjoint (arithProg f₁ d₁) (arithProg f₂ d₂) ↔
      ¬ (f₁ ≡ f₂ [ZMOD (Nat.gcd d₁ d₂ : ℤ)]) := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj hmod
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod
    have hbez : (Nat.gcd d₁ d₂ : ℤ) =
        (d₁ : ℤ) * Int.gcdA (d₁ : ℤ) (d₂ : ℤ) + (d₂ : ℤ) * Int.gcdB (d₁ : ℤ) (d₂ : ℤ) := by
      simpa [Int.gcd_natCast_natCast] using Int.gcd_eq_gcd_ab (d₁ : ℤ) (d₂ : ℤ)
    let x : ℤ := f₁ + (d₁ : ℤ) * (Int.gcdA (d₁ : ℤ) (d₂ : ℤ) * c)
    refine hdisj ⟨Int.gcdA (d₁ : ℤ) (d₂ : ℤ) * c, rfl⟩ ⟨-(Int.gcdB (d₁ : ℤ) (d₂ : ℤ) * c), ?_⟩
    have hlin : f₂ - f₁ =
        ((d₁ : ℤ) * Int.gcdA (d₁ : ℤ) (d₂ : ℤ) + (d₂ : ℤ) * Int.gcdB (d₁ : ℤ) (d₂ : ℤ)) * c := by
      rw [← hbez, hc]
    linarith
  · intro hnot x ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    apply hnot
    rw [Int.modEq_iff_dvd]
    have hd1 : (Nat.gcd d₁ d₂ : ℤ) ∣ (d₁ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d₁ d₂)
    have hd2 : (Nat.gcd d₁ d₂ : ℤ) ∣ (d₂ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d₁ d₂)
    have heq : f₂ - f₁ = (d₁ : ℤ) * z₁ - (d₂ : ℤ) * z₂ := by linarith
    rw [heq]
    exact dvd_sub (hd1.mul_right z₁) (hd2.mul_right z₂)

private def progSlice (W w : ℕ) (f : ℤ) : Finset ℕ :=
  (Finset.range (W / w)).image (fun t ↦ (f % (w : ℤ)).toNat + w * t)

private lemma mem_progSlice_subset_range {W w : ℕ} {f : ℤ} (hw : 0 < w) (hdvd : w ∣ W) :
    progSlice W w f ⊆ Finset.range W := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [progSlice, Nat.mul_div_cancel_left m hw]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at ht ⊢
  have hwZ : (0 : ℤ) < (w : ℤ) := Nat.cast_pos.mpr hw
  have hr_lt : (f % (w : ℤ)).toNat < w := by
    have hr_cast : ((f % (w : ℤ)).toNat : ℤ) = f % (w : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg f hwZ.ne')
    exact_mod_cast hr_cast.trans_lt (Int.emod_lt_of_pos f hwZ)
  calc
    (f % (w : ℤ)).toNat + w * t < w + w * t := Nat.add_lt_add_right hr_lt (w * t)
    _ = w * (t + 1) := by ring
    _ ≤ w * m := Nat.mul_le_mul_left w (Nat.succ_le_of_lt ht)

private lemma mem_arithProg_of_mem_progSlice {W w x : ℕ} {f : ℤ} (hw : 0 < w)
    (hx : x ∈ progSlice W w f) : (x : ℤ) ∈ arithProg f w := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
  rw [mem_arithProg_iff_modEq, Int.ModEq]
  have hwZ : (0 : ℤ) < (w : ℤ) := Nat.cast_pos.mpr hw
  have hr_cast : ((f % (w : ℤ)).toNat : ℤ) = f % (w : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg f hwZ.ne')
  push_cast
  rw [hr_cast, Int.add_mul_emod_self_left, Int.emod_emod]

private lemma card_progSlice (W : ℕ) {w : ℕ} (f : ℤ) (hw : 0 < w) :
    (progSlice W w f).card = W / w := by
  rw [progSlice, Finset.card_image_of_injective]
  · exact Finset.card_range (W / w)
  · intro t₁ t₂ ht
    exact Nat.eq_of_mul_eq_mul_left hw (Nat.add_left_cancel ht)

/-- If $f_i + w_i\mathbb{Z}$ ($i \in \mathrm{Fin}\ k$) are pairwise disjoint infinite arithmetic
progressions with positive differences $w_i > 0$, then the sum of their reciprocals satisfies
$\sum_{i=1}^k 1 / w_i \le 1$. -/
theorem sum_inv_le_one_of_pairwise_disjoint_arithProg {k : ℕ} {w : Fin k → ℕ} {f : Fin k → ℤ}
    (hw : ∀ i, 0 < w i)
    (hdisj : Pairwise (Function.onFun Disjoint fun i ↦ arithProg (f i) (w i))) :
    ∑ i : Fin k, (1 : ℝ) / (w i : ℝ) ≤ 1 := by
  let W : ℕ := Finset.univ.lcm w
  have hW_pos : 0 < W :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hw i).ne')
  let S : Fin k → Finset ℕ := fun i ↦ progSlice W (w i) (f i)
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj hij)
      (mem_arithProg_of_mem_progSlice (hw i) hxi)
      (mem_arithProg_of_mem_progSlice (hw j) hxj)
  have hS_sub : (Finset.univ : Finset (Fin k)).biUnion S ⊆ Finset.range W := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact mem_progSlice_subset_range (hw i) (Finset.dvd_lcm (Finset.mem_univ i)) hxi
  have hsum_nat : ∑ i : Fin k, W / w i ≤ W := by
    calc
      ∑ i : Fin k, W / w i = ∑ i : Fin k, (S i).card :=
        Finset.sum_congr rfl fun i _ ↦ (card_progSlice W (f i) (hw i)).symm
      _ = ((Finset.univ : Finset (Fin k)).biUnion S).card := (Finset.card_biUnion hS_disj).symm
      _ ≤ (Finset.range W).card := Finset.card_le_card hS_sub
      _ = W := Finset.card_range W
  have hW_real_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hterm : ∀ i : Fin k, (W : ℝ) * ((1 : ℝ) / (w i : ℝ)) = ((W / w i : ℕ) : ℝ) := by
    intro i
    have hdvd : w i ∣ W := Finset.dvd_lcm (Finset.mem_univ i)
    have hwi_ne : (w i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hw i).ne'
    rw [Nat.cast_div hdvd hwi_ne]
    ring
  have hmul_le : (W : ℝ) * ∑ i : Fin k, (1 : ℝ) / (w i : ℝ) ≤ (W : ℝ) * 1 := by
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Nat.cast_sum, mul_one]
    exact Nat.cast_le.mpr hsum_nat
  exact le_of_mul_le_mul_left hmul_le hW_real_pos

/-! ### Landau--Okhotin function $\tilde{g}(n)$ and Landau function $g(n)$ -/

/-- A tuple $\pi : \mathrm{Fin}\ k \to \mathbb{N}$ is an admissible Landau tuple for `n` if all
entries are positive and their sum is at most `n`. -/
def IsLandauTuple (n : ℕ) {k : ℕ} (π : Fin k → ℕ) : Prop :=
  (∀ i, 0 < π i) ∧ ∑ i, π i ≤ n

/-- Definitional unfolding of `IsLandauTuple`. -/
theorem isLandauTuple_def (n : ℕ) {k : ℕ} (π : Fin k → ℕ) :
    IsLandauTuple n π = ((∀ i, 0 < π i) ∧ ∑ i, π i ≤ n) := by
  rfl

/-- Characterization of `IsLandauTuple`. -/
@[simp, grind =]
theorem isLandauTuple_iff {n k : ℕ} {π : Fin k → ℕ} :
    IsLandauTuple n π ↔ (∀ i, 0 < π i) ∧ ∑ i, π i ≤ n :=
  Iff.rfl

/-- A tuple $\pi : \mathrm{Fin}\ k \to \mathbb{N}$ admits pairwise disjoint infinite arithmetic
progressions if there exist initial residues $f_i \in \mathbb{Z}$ such that the progressions
$f_i + \pi_i\mathbb{Z}$ are pairwise disjoint. -/
def HasDisjointArithProgs {k : ℕ} (π : Fin k → ℕ) : Prop :=
  ∃ f : Fin k → ℤ, Pairwise (Function.onFun Disjoint fun i ↦ arithProg (f i) (π i))

/-- Definitional unfolding of `HasDisjointArithProgs`. -/
theorem hasDisjointArithProgs_def {k : ℕ} (π : Fin k → ℕ) :
    HasDisjointArithProgs π =
      ∃ f : Fin k → ℤ, Pairwise (Function.onFun Disjoint fun i ↦ arithProg (f i) (π i)) := by
  rfl

/-- Characterization of `HasDisjointArithProgs`. -/
@[simp, grind =]
theorem hasDisjointArithProgs_iff {k : ℕ} {π : Fin k → ℕ} :
    HasDisjointArithProgs π ↔
      ∃ f : Fin k → ℤ, Pairwise (Function.onFun Disjoint fun i ↦ arithProg (f i) (π i)) :=
  Iff.rfl

/-- A tuple $\pi : \mathrm{Fin}\ k \to \mathbb{N}$ is an admissible Landau--Okhotin tuple for `n`
if it is a Landau tuple for `n` and admits pairwise disjoint arithmetic progressions. -/
def IsLandauOkhotinTuple (n : ℕ) {k : ℕ} (π : Fin k → ℕ) : Prop :=
  IsLandauTuple n π ∧ HasDisjointArithProgs π

/-- Definitional unfolding of `IsLandauOkhotinTuple`. -/
theorem isLandauOkhotinTuple_def (n : ℕ) {k : ℕ} (π : Fin k → ℕ) :
    IsLandauOkhotinTuple n π = (IsLandauTuple n π ∧ HasDisjointArithProgs π) := by
  rfl

/-- Characterization of `IsLandauOkhotinTuple`. -/
@[simp, grind =]
theorem isLandauOkhotinTuple_iff {n k : ℕ} {π : Fin k → ℕ} :
    IsLandauOkhotinTuple n π ↔ IsLandauTuple n π ∧ HasDisjointArithProgs π :=
  Iff.rfl

/-- The set of least common multiples achieved by admissible Landau--Okhotin tuples for `n`. -/
def landauOkhotinSet (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauOkhotinTuple n π ∧ Finset.univ.lcm π = m}

/-- Definitional unfolding of `landauOkhotinSet`. -/
theorem landauOkhotinSet_def (n : ℕ) :
    landauOkhotinSet n =
      {m : ℕ | ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauOkhotinTuple n π ∧ Finset.univ.lcm π = m} := by
  rfl

/-- Membership characterization for `landauOkhotinSet`. -/
@[simp, grind =]
theorem mem_landauOkhotinSet_iff {n m : ℕ} :
    m ∈ landauOkhotinSet n ↔
      ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauOkhotinTuple n π ∧ Finset.univ.lcm π = m :=
  Iff.rfl

/-- The set of least common multiples achieved by admissible Landau tuples for `n`. -/
def landauSet (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauTuple n π ∧ Finset.univ.lcm π = m}

/-- Definitional unfolding of `landauSet`. -/
theorem landauSet_def (n : ℕ) :
    landauSet n =
      {m : ℕ | ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauTuple n π ∧ Finset.univ.lcm π = m} := by
  rfl

/-- Membership characterization for `landauSet`. -/
@[simp, grind =]
theorem mem_landauSet_iff {n m : ℕ} :
    m ∈ landauSet n ↔
      ∃ (k : ℕ) (π : Fin k → ℕ), IsLandauTuple n π ∧ Finset.univ.lcm π = m :=
  Iff.rfl

/-- The Landau--Okhotin function $\tilde{g}(n)$, defined as the maximum least common multiple of
positive integers summing to at most `n` that form differences of pairwise disjoint arithmetic
progressions. -/
noncomputable def landauOkhotin (n : ℕ) : ℕ :=
  sSup (landauOkhotinSet n)

/-- Definitional unfolding of `landauOkhotin`. -/
theorem landauOkhotin_def (n : ℕ) :
    landauOkhotin n = sSup (landauOkhotinSet n) := by
  rfl

/-- The classical Landau function $g(n)$, defined via the canonical symmetric-group maximal
element order `Equiv.Perm.landau n`. -/
noncomputable abbrev landau (n : ℕ) : ℕ :=
  Equiv.Perm.landau n

/-- The set of element orders in the symmetric group `Equiv.Perm (Fin n)` coincides with
`landauSet n`. -/
private theorem range_orderOf_perm_eq_landauSet (n : ℕ) :
    Set.range (orderOf : Equiv.Perm (Fin n) → ℕ) = landauSet n := by
  ext d
  simp only [Set.mem_range, mem_landauSet_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    classical
    let L : List ℕ := σ.cycleType.toList
    let π : Fin L.length → ℕ := fun i ↦ L[i.val]
    refine ⟨L.length, π, ⟨?_, ?_⟩, ?_⟩
    · intro i
      have hmem : L[i.val] ∈ σ.cycleType :=
        Multiset.mem_toList.mp (List.getElem_mem i.isLt)
      exact zero_lt_two.trans_le (Equiv.Perm.two_le_of_mem_cycleType hmem)
    · have hsum_eq : ∑ i : Fin L.length, π i = L.sum := by simp [π]
      rw [hsum_eq, Multiset.sum_toList]
      exact (Equiv.Perm.sum_cycleType_le σ).trans_eq (Fintype.card_fin n)
    · have hlcm_eq : Finset.univ.lcm π = σ.cycleType.lcm := by
        apply Nat.dvd_antisymm
        · exact Finset.lcm_dvd fun i _ ↦
            Multiset.dvd_lcm (Multiset.mem_toList.mp (List.getElem_mem i.isLt))
        · rw [← Multiset.coe_toList σ.cycleType, Multiset.lcm_dvd]
          intro a ha
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp ha)
          exact Finset.dvd_lcm (Finset.mem_univ (⟨idx, hidx⟩ : Fin L.length))
      rw [hlcm_eq, Equiv.Perm.lcm_cycleType]
  · rintro ⟨k, π, ⟨hpos, hsum⟩, rfl⟩
    classical
    let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ 2 ≤ π i)
    let m : Multiset ℕ := S.val.map π
    have hm_sum : m.sum ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      change (∑ i ∈ S, π i) ≤ n
      exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ Nat.zero_le (π i)).trans hsum
    have hm_two : ∀ a ∈ m, 2 ≤ a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp ha
      exact (Finset.mem_filter.mp (Finset.mem_def.mpr hi)).2
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr ⟨hm_sum, hm_two⟩
    refine ⟨σ, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hσ]
    apply Nat.dvd_antisymm
    · rw [Multiset.lcm_dvd]
      intro a ha
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact Finset.dvd_lcm (Finset.mem_univ i)
    · refine Finset.lcm_dvd fun i _ ↦ ?_
      by_cases hi2 : 2 ≤ π i
      · refine Multiset.dvd_lcm (Multiset.mem_map.mpr ⟨i, ?_, rfl⟩)
        exact Finset.mem_def.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩)
      · have hpi1 : π i = 1 := by have := hpos i; omega
        rw [hpi1]
        exact one_dvd _

/-- The classical Landau function `landau n` is the greatest element order in the symmetric group
`Equiv.Perm (Fin n)`. -/
theorem isGreatest_orderOf_perm_landau (n : ℕ) :
    IsGreatest (Set.range (orderOf : Equiv.Perm (Fin n) → ℕ)) (landau n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_orderOf_eq_landau n
    exact ⟨σ, hσ⟩
  · rintro _ ⟨σ, rfl⟩
    exact Equiv.Perm.orderOf_le_landau σ

/-- `landau n` is the greatest element of `landauSet n`. -/
theorem isGreatest_landau (n : ℕ) :
    IsGreatest (landauSet n) (landau n) :=
  range_orderOf_perm_eq_landauSet n ▸ isGreatest_orderOf_perm_landau n

/-- Characterization of `landau` as the supremum of `landauSet n`. -/
theorem landau_def (n : ℕ) :
    landau n = sSup (landauSet n) :=
  (isGreatest_landau n).csSup_eq.symm

/-- Every admissible Landau tuple for `n` has least common multiple at most `Nat.lcmUpto n`. -/
theorem lcm_le_lcmUpto_of_isLandauTuple {n k : ℕ} {π : Fin k → ℕ} (h : IsLandauTuple n π) :
    Finset.univ.lcm π ≤ Nat.lcmUpto n := by
  have hdvd : Finset.univ.lcm π ∣ Nat.lcmUpto n :=
    Finset.lcm_dvd fun i _ ↦ Nat.dvd_lcmUpto (h.1 i)
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (π j)) (Finset.mem_univ i)).trans h.2)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)) hdvd

/-- `1` belongs to `landauOkhotinSet n` for every `n`, witnessed by the empty tuple. -/
theorem one_mem_landauOkhotinSet (n : ℕ) : 1 ∈ landauOkhotinSet n :=
  ⟨0, Fin.elim0, ⟨⟨fun i ↦ i.elim0, by simp⟩, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩, by simp⟩

/-- `1` belongs to `landauSet n` for every `n`, witnessed by the empty tuple. -/
theorem one_mem_landauSet (n : ℕ) : 1 ∈ landauSet n :=
  ⟨0, Fin.elim0, ⟨fun i ↦ i.elim0, by simp⟩, by simp⟩

/-- `landauOkhotinSet n` is nonempty for every `n`. -/
theorem landauOkhotinSet_nonempty (n : ℕ) : (landauOkhotinSet n).Nonempty :=
  ⟨1, one_mem_landauOkhotinSet n⟩

/-- `landauSet n` is nonempty for every `n`. -/
theorem landauSet_nonempty (n : ℕ) : (landauSet n).Nonempty :=
  ⟨1, one_mem_landauSet n⟩

/-- `landauOkhotinSet n` is bounded above by `Nat.lcmUpto n`. -/
theorem landauOkhotinSet_bddAbove (n : ℕ) : BddAbove (landauOkhotinSet n) :=
  ⟨Nat.lcmUpto n, fun _ ⟨_, _, hπ, hm⟩ ↦ hm ▸ lcm_le_lcmUpto_of_isLandauTuple hπ.1⟩

/-- `landauSet n` is bounded above by `Nat.lcmUpto n`. -/
theorem landauSet_bddAbove (n : ℕ) : BddAbove (landauSet n) :=
  ⟨Nat.lcmUpto n, fun _ ⟨_, _, hπ, hm⟩ ↦ hm ▸ lcm_le_lcmUpto_of_isLandauTuple hπ⟩

/-- `landauOkhotin n` is the greatest element of `landauOkhotinSet n`. -/
theorem isGreatest_landauOkhotin (n : ℕ) :
    IsGreatest (landauOkhotinSet n) (landauOkhotin n) :=
  ⟨Nat.sSup_mem (landauOkhotinSet_nonempty n) (landauOkhotinSet_bddAbove n),
    fun _ hm ↦ le_csSup (landauOkhotinSet_bddAbove n) hm⟩

/-- If `π` is an admissible Landau--Okhotin tuple for `n`, its least common multiple is at most
`landauOkhotin n`. -/
theorem lcm_le_landauOkhotin {n k : ℕ} {π : Fin k → ℕ} (h : IsLandauOkhotinTuple n π) :
    Finset.univ.lcm π ≤ landauOkhotin n :=
  (isGreatest_landauOkhotin n).2 ⟨k, π, h, rfl⟩

/-- If `π` is an admissible Landau tuple for `n`, its least common multiple is at most
`landau n`. -/
theorem lcm_le_landau {n k : ℕ} {π : Fin k → ℕ} (h : IsLandauTuple n π) :
    Finset.univ.lcm π ≤ landau n :=
  (isGreatest_landau n).2 ⟨k, π, h, rfl⟩

/-- `landauOkhotin n` is always at least `1`. -/
theorem one_le_landauOkhotin (n : ℕ) : 1 ≤ landauOkhotin n :=
  (isGreatest_landauOkhotin n).2 (one_mem_landauOkhotinSet n)

/-- `landau n` is always at least `1`. -/
theorem one_le_landau (n : ℕ) : 1 ≤ landau n :=
  Equiv.Perm.one_le_landau n

/-- For every positive integer `n ≥ 1`, `n ≤ landauOkhotin n` (witnessed by the singleton tuple
`![n]`). -/
theorem self_le_landauOkhotin {n : ℕ} (hn : 1 ≤ n) : n ≤ landauOkhotin n := by
  let π : Fin 1 → ℕ := fun _ ↦ n
  have hπ : IsLandauOkhotinTuple n π :=
    ⟨⟨fun _ ↦ hn, by simp [π]⟩, ⟨fun _ ↦ 0, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩
  have hle : Finset.univ.lcm π ≤ landauOkhotin n := lcm_le_landauOkhotin hπ
  have hlcm : Finset.univ.lcm π = n := by simp [π]
  rwa [hlcm] at hle

/-- `landauOkhotin` is monotone with respect to `n`. -/
theorem landauOkhotin_mono : Monotone landauOkhotin := by
  intro m n hmn
  refine csSup_le_csSup (landauOkhotinSet_bddAbove n) (landauOkhotinSet_nonempty m) ?_
  rintro x ⟨k, π, ⟨⟨hpos, hsum⟩, hdisj⟩, rfl⟩
  exact ⟨k, π, ⟨⟨hpos, hsum.trans hmn⟩, hdisj⟩, rfl⟩

/-- `landau` is monotone with respect to `n`. -/
theorem landau_mono : Monotone landau :=
  fun _ _ hmn ↦ Equiv.Perm.landau_mono hmn

/-- For every `n`, the Landau--Okhotin function is bounded above by the Landau function:
$\tilde{g}(n) \le g(n)$. -/
theorem landauOkhotin_le_landau (n : ℕ) : landauOkhotin n ≤ landau n := by
  rw [landauOkhotin_def, landau_def]
  refine csSup_le_csSup (landauSet_bddAbove n) (landauOkhotinSet_nonempty n) ?_
  rintro x ⟨k, π, ⟨hL, _⟩, rfl⟩
  exact ⟨k, π, hL, rfl⟩

/-! ### Small values and strict separation $\tilde{g}(5) < g(5)$ -/

/-- At `n = 0`, the Landau--Okhotin function equals `1`. -/
@[simp]
theorem landauOkhotin_zero : landauOkhotin 0 = 1 := by
  apply le_antisymm _ (one_le_landauOkhotin 0)
  obtain ⟨⟨k, π, hπ, heq⟩, _⟩ := isGreatest_landauOkhotin 0
  exact heq ▸ (lcm_le_lcmUpto_of_isLandauTuple hπ.1).trans_eq Nat.lcmUpto_zero

/-- At `n = 1`, the Landau--Okhotin function equals `1`. -/
theorem landauOkhotin_one : landauOkhotin 1 = 1 := by
  apply le_antisymm _ (one_le_landauOkhotin 1)
  obtain ⟨⟨k, π, hπ, heq⟩, _⟩ := isGreatest_landauOkhotin 1
  exact heq ▸ (lcm_le_lcmUpto_of_isLandauTuple hπ.1).trans_eq Nat.lcmUpto_one

private lemma pair_sum_le {k n : ℕ} {π : Fin k → ℕ} (hsum : ∑ i, π i ≤ n) {i j : Fin k}
    (hij : i ≠ j) : π i + π j ≤ n := by
  calc
    π i + π j = ∑ x ∈ ({i, j} : Finset (Fin k)), π x := (Finset.sum_pair hij).symm
    _ ≤ ∑ x, π x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ n := hsum

private lemma lcm_le_five_of_isLandauOkhotinTuple_five {k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple 5 π) : Finset.univ.lcm π ≤ 5 := by
  obtain ⟨⟨hpos, hsum⟩, ⟨f, hdisj⟩⟩ := h
  have hle5 : ∀ i, π i ≤ 5 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (π j)) (Finset.mem_univ i)).trans hsum
  have hnot_coprime : ∀ i j, i ≠ j → Nat.gcd (π i) (π j) ≠ 1 := by
    intro i j hij hgcd
    refine disjoint_arithProg_iff_not_modEq_gcd.mp (hdisj hij) ?_
    rw [hgcd, Nat.cast_one]
    exact Int.modEq_one
  by_cases hex5 : ∃ i, π i = 5
  · obtain ⟨i₀, hi₀⟩ := hex5
    have hdvd : Finset.univ.lcm π ∣ 5 := Finset.lcm_dvd fun j _ ↦ by
      by_cases hj : j = i₀
      · rw [hj, hi₀]
      · have := pair_sum_le hsum (Ne.symm hj)
        have := hpos j
        omega
    exact Nat.le_of_dvd (by decide) hdvd
  · by_cases hex3 : ∃ i, π i = 3
    · obtain ⟨i₀, hi₀⟩ := hex3
      have hdvd : Finset.univ.lcm π ∣ 3 := Finset.lcm_dvd fun j _ ↦ by
        by_cases hj : j = i₀
        · rw [hj, hi₀]
        · have := pair_sum_le hsum (Ne.symm hj)
          have hpj := hpos j
          have hgcd_ne : Nat.gcd 3 (π j) ≠ 1 := hi₀ ▸ hnot_coprime i₀ j (Ne.symm hj)
          have hcases : π j = 1 ∨ π j = 2 := by omega
          rcases hcases with h1 | h2 <;> [rw [h1] at hgcd_ne; rw [h2] at hgcd_ne] <;>
            exact absurd (by decide) hgcd_ne
      exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
    · have hdvd : Finset.univ.lcm π ∣ 4 := Finset.lcm_dvd fun j _ ↦ by
        have hpj := hpos j
        have hlej := hle5 j
        have hne5 : π j ≠ 5 := fun h5 ↦ hex5 ⟨j, h5⟩
        have hne3 : π j ≠ 3 := fun h3 ↦ hex3 ⟨j, h3⟩
        rcases (by omega : π j = 1 ∨ π j = 2 ∨ π j = 4) with h1 | h2 | h4 <;>
          [rw [h1]; rw [h2]; rw [h4]] <;> decide
      exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)

/-- At `n = 5`, the Landau--Okhotin function equals `5`, because `(2, 3)` cannot form differences
of disjoint arithmetic progressions. -/
theorem landauOkhotin_five : landauOkhotin 5 = 5 := by
  apply le_antisymm
  · obtain ⟨⟨k, π, hπ, heq⟩, _⟩ := isGreatest_landauOkhotin 5
    exact heq ▸ lcm_le_five_of_isLandauOkhotinTuple_five hπ
  · exact self_le_landauOkhotin (by decide)

/-- At `n = 5`, the classical Landau function equals `6`, achieved by `(2, 3)`. -/
theorem landau_five : landau 5 = 6 :=
  Equiv.Perm.landau_five

/-- Strict separation at `n = 5`: $\tilde{g}(5) = 5 < 6 = g(5)$. -/
theorem landauOkhotin_five_lt_landau_five : landauOkhotin 5 < landau 5 := by
  rw [landauOkhotin_five, landau_five]
  decide

/-- At `n = 10`, the pair $\pi = (4, 6)$ with disjoint progressions $4\mathbb{Z}$ and
$1 + 6\mathbb{Z}$ yields $\mathrm{lcm}(4, 6) = 12 \le \tilde{g}(10)$. -/
theorem twelve_le_landauOkhotin_ten : 12 ≤ landauOkhotin 10 := by
  let π : Fin 2 → ℕ := ![4, 6]
  let f : Fin 2 → ℤ := ![0, 1]
  have hπ : IsLandauOkhotinTuple 10 π := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, ⟨f, fun i j hij ↦ ?_⟩⟩
    rw [Function.onFun, disjoint_arithProg_iff_not_modEq_gcd]
    fin_cases i <;> fin_cases j <;> [exact absurd rfl hij; decide; decide; exact absurd rfl hij]
  have hle : Finset.univ.lcm π ≤ landauOkhotin 10 := lcm_le_landauOkhotin hπ
  have hlcm : Finset.univ.lcm π = 12 := by decide
  rwa [hlcm] at hle

/-! ### Factorization $\pi_i = q_i w_i$, coprimality, and reduction to $q_i > 1$ -/

/-- The shared factor $w_i = \mathrm{gcd}(\pi_i, \mathrm{lcm}_{j \ne i} \pi_j)$ of the $i$-th
entry with the least common multiple of all other entries. -/
def sharedFactor {k : ℕ} (π : Fin k → ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (π i) ((Finset.univ.erase i).lcm π)

/-- Definitional unfolding of `sharedFactor`. -/
theorem sharedFactor_def {k : ℕ} (π : Fin k → ℕ) :
    sharedFactor π = fun i ↦ Nat.gcd (π i) ((Finset.univ.erase i).lcm π) := by
  rfl

/-- Evaluation formula for `sharedFactor`. -/
@[simp, grind =]
theorem sharedFactor_apply {k : ℕ} (π : Fin k → ℕ) (i : Fin k) :
    sharedFactor π i = Nat.gcd (π i) ((Finset.univ.erase i).lcm π) := by
  rfl

/-- The coprime quotient $q_i = \pi_i / w_i$, capturing prime-power factors uniquely maximal at
index `i`. -/
def coprimeQuotient {k : ℕ} (π : Fin k → ℕ) (i : Fin k) : ℕ :=
  π i / sharedFactor π i

/-- Definitional unfolding of `coprimeQuotient`. -/
theorem coprimeQuotient_def {k : ℕ} (π : Fin k → ℕ) :
    coprimeQuotient π = fun i ↦ π i / sharedFactor π i := by
  rfl

/-- Evaluation formula for `coprimeQuotient`. -/
@[simp, grind =]
theorem coprimeQuotient_apply {k : ℕ} (π : Fin k → ℕ) (i : Fin k) :
    coprimeQuotient π i = π i / sharedFactor π i := by
  rfl

/-- `sharedFactor π i` divides `π i`. -/
theorem sharedFactor_dvd_self {k : ℕ} (π : Fin k → ℕ) (i : Fin k) :
    sharedFactor π i ∣ π i :=
  Nat.gcd_dvd_left _ _

/-- `sharedFactor π i` divides the least common multiple of the remaining entries. -/
theorem sharedFactor_dvd_lcm_erase {k : ℕ} (π : Fin k → ℕ) (i : Fin k) :
    sharedFactor π i ∣ (Finset.univ.erase i).lcm π :=
  Nat.gcd_dvd_right _ _

/-- If every entry of `π` is positive, then every `sharedFactor π i` is positive. -/
theorem sharedFactor_pos {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i) (i : Fin k) :
    0 < sharedFactor π i :=
  Nat.gcd_pos_of_pos_left _ (hπ i)

/-- If every entry of `π` is positive, then `sharedFactor π i ≤ π i`. -/
theorem sharedFactor_le_self {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i) (i : Fin k) :
    sharedFactor π i ≤ π i :=
  Nat.le_of_dvd (hπ i) (sharedFactor_dvd_self π i)

/-- If every entry of `π` is positive, then every `coprimeQuotient π i` is positive. -/
theorem coprimeQuotient_pos {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i) (i : Fin k) :
    0 < coprimeQuotient π i :=
  Nat.div_pos (sharedFactor_le_self hπ i) (sharedFactor_pos hπ i)

private lemma factorization_finset_lcm {ι : Type*} (s : Finset ι) {g : ι → ℕ}
    (hg : ∀ i ∈ s, g i ≠ 0) (p : ℕ) :
    (s.lcm g).factorization p = s.sup (fun i ↦ (g i).factorization p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, g i ≠ 0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hlcm_s : s.lcm g ≠ 0 := Finset.lcm_ne_zero_iff.mpr hgs
    rw [Finset.lcm_insert, Finset.sup_insert]
    change (Nat.lcm (g a) (s.lcm g)).factorization p = _
    rw [Nat.factorization_lcm hga hlcm_s, Finsupp.sup_apply, ih hgs]

private lemma factorization_sharedFactor {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i)
    (i : Fin k) (p : ℕ) :
    (sharedFactor π i).factorization p =
      min ((π i).factorization p) ((Finset.univ.erase i).sup fun j ↦ (π j).factorization p) := by
  have hpi_ne : π i ≠ 0 := (hπ i).ne'
  have hlcm_ne : (Finset.univ.erase i).lcm π ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hπ j).ne'
  rw [sharedFactor_apply, Nat.factorization_gcd hpi_ne hlcm_ne, Finsupp.inf_apply,
    factorization_finset_lcm (Finset.univ.erase i) (fun j _ ↦ (hπ j).ne') p]

private lemma factorization_coprimeQuotient {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i)
    (i : Fin k) (p : ℕ) :
    (coprimeQuotient π i).factorization p =
      (π i).factorization p - ((Finset.univ.erase i).sup fun j ↦ (π j).factorization p) := by
  rw [coprimeQuotient_apply, Nat.factorization_div (sharedFactor_dvd_self π i),
    Finsupp.tsub_apply, factorization_sharedFactor hπ i p]
  omega

/-- Exact product decomposition $\pi_i = q_i w_i$ for positive entries $\pi_i > 0$. -/
theorem coprimeQuotient_mul_sharedFactor {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i)
    (i : Fin k) :
    coprimeQuotient π i * sharedFactor π i = π i := by
  have hq_ne : coprimeQuotient π i ≠ 0 := (coprimeQuotient_pos hπ i).ne'
  have hw_ne : sharedFactor π i ≠ 0 := (sharedFactor_pos hπ i).ne'
  apply Nat.factorization_inj (mul_ne_zero hq_ne hw_ne) (hπ i).ne'
  ext p
  rw [Nat.factorization_mul hq_ne hw_ne, Finsupp.add_apply,
    factorization_coprimeQuotient hπ i p, factorization_sharedFactor hπ i p]
  omega

/-- Prime-exponent decomposition of the least common multiple: for positive integers
$\pi_1, \dots, \pi_k$, $\mathrm{lcm}(\pi_1, \dots, \pi_k) = (\prod_i q_i) \cdot
\mathrm{lcm}(w_1, \dots, w_k)$. -/
theorem lcm_eq_prod_coprimeQuotient_mul_lcm_sharedFactor {k : ℕ} {π : Fin k → ℕ}
    (hπ : ∀ i, 0 < π i) :
    Finset.univ.lcm π = (∏ i, coprimeQuotient π i) * Finset.univ.lcm (sharedFactor π) := by
  have hlhs_ne : Finset.univ.lcm π ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (hπ i).ne'
  have hprod_ne : (∏ i, coprimeQuotient π i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (coprimeQuotient_pos hπ i).ne'
  have hlcm_w_ne : Finset.univ.lcm (sharedFactor π) ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun i _ ↦ (sharedFactor_pos hπ i).ne'
  apply Nat.factorization_inj hlhs_ne (mul_ne_zero hprod_ne hlcm_w_ne)
  ext p
  rw [Nat.factorization_mul hprod_ne hlcm_w_ne, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun i _ ↦ (coprimeQuotient_pos hπ i).ne'),
    factorization_finset_lcm Finset.univ (fun i _ ↦ (hπ i).ne') p,
    factorization_finset_lcm Finset.univ (fun i _ ↦ (sharedFactor_pos hπ i).ne') p]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i ↦ (π i).factorization p)
    let M₁ : ℕ := Finset.univ.sup (fun i ↦ (π i).factorization p)
    change M₁ = _
    have hi₀_eq : (π i₀).factorization p = M₁ := hi₀_max.symm
    let M₂ : ℕ := (Finset.univ.erase i₀).sup (fun j ↦ (π j).factorization p)
    have hM₂_le_M₁ : M₂ ≤ M₁ := Finset.sup_mono (Finset.erase_subset i₀ Finset.univ)
    have hq_i₀ : (coprimeQuotient π i₀).factorization p = M₁ - M₂ := by
      rw [factorization_coprimeQuotient hπ i₀ p, hi₀_eq]
    have hq_other : ∀ j : Fin k, j ≠ i₀ → (coprimeQuotient π j).factorization p = 0 := by
      intro j hj
      rw [factorization_coprimeQuotient hπ j p]
      have hi₀_mem : i₀ ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ i₀⟩
      have hsup_ge : M₁ ≤ (Finset.univ.erase j).sup (fun x ↦ (π x).factorization p) :=
        hi₀_eq ▸ Finset.le_sup (f := fun x ↦ (π x).factorization p) hi₀_mem
      have hj_le : (π j).factorization p ≤ M₁ :=
        Finset.le_sup (f := fun x ↦ (π x).factorization p) (Finset.mem_univ j)
      omega
    have hsum_q : (∑ i : Fin k, (coprimeQuotient π i).factorization p) = M₁ - M₂ := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hq_other j hj)
        (fun hnot ↦ absurd (Finset.mem_univ i₀) hnot), hq_i₀]
    have hsup_w : (Finset.univ.sup fun i ↦ (sharedFactor π i).factorization p) = M₂ := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        rw [factorization_sharedFactor hπ i p]
        by_cases hi : i = i₀
        · subst hi; exact min_le_right _ _
        · exact (min_le_left _ _).trans (Finset.le_sup (f := fun j ↦ (π j).factorization p)
            (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
      · rcases (Finset.univ.erase i₀).eq_empty_or_nonempty with hemp | hne
        · simp [M₂, hemp]
        · obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ :=
            Finset.exists_mem_eq_sup (Finset.univ.erase i₀) hne (fun j ↦ (π j).factorization p)
          have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀_mem).1
          have hw_j₀ : (sharedFactor π j₀).factorization p = M₂ := by
            rw [factorization_sharedFactor hπ j₀ p, hj₀_eq.symm]
            have h2 : M₁ ≤ (Finset.univ.erase j₀).sup (fun x ↦ (π x).factorization p) :=
              hi₀_eq ▸ Finset.le_sup (f := fun x ↦ (π x).factorization p)
                (Finset.mem_erase.mpr ⟨hj₀_ne.symm, Finset.mem_univ i₀⟩)
            exact min_eq_left (hM₂_le_M₁.trans h2)
          exact hw_j₀ ▸ Finset.le_sup (f := fun i ↦ (sharedFactor π i).factorization p)
            (Finset.mem_univ j₀)
    rw [hsum_q, hsup_w]
    omega

/-- The quotients `coprimeQuotient π i` ($q_i = \pi_i / w_i$) of positive integers are pairwise
coprime. -/
theorem pairwise_coprime_coprimeQuotient {k : ℕ} {π : Fin k → ℕ} (hπ : ∀ i, 0 < π i) :
    Pairwise (Function.onFun Nat.Coprime (coprimeQuotient π)) := by
  intro i j hij
  rw [Function.onFun, Nat.Coprime]
  have hgcd_ne : Nat.gcd (coprimeQuotient π i) (coprimeQuotient π j) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (coprimeQuotient_pos hπ i)).ne'
  apply Nat.factorization_inj hgcd_ne one_ne_zero
  ext p
  rw [Nat.factorization_gcd (coprimeQuotient_pos hπ i).ne' (coprimeQuotient_pos hπ j).ne',
    Finsupp.inf_apply, Nat.factorization_one, Finsupp.zero_apply]
  change min ((coprimeQuotient π i).factorization p) ((coprimeQuotient π j).factorization p) = 0
  rw [factorization_coprimeQuotient hπ i p, factorization_coprimeQuotient hπ j p]
  have h1 : (π j).factorization p ≤ (Finset.univ.erase i).sup (fun x ↦ (π x).factorization p) :=
    Finset.le_sup (f := fun x ↦ (π x).factorization p)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have h2 : (π i).factorization p ≤ (Finset.univ.erase j).sup (fun x ↦ (π x).factorization p) :=
    Finset.le_sup (f := fun x ↦ (π x).factorization p)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  omega

/-- For distinct indices $i \ne j$, replacing $\pi$ by `sharedFactor π` preserves pairwise
greatest common divisors: $\mathrm{gcd}(w_i, w_j) = \mathrm{gcd}(\pi_i, \pi_j)$. -/
theorem gcd_sharedFactor_eq_gcd {k : ℕ} (π : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    Nat.gcd (sharedFactor π i) (sharedFactor π j) = Nat.gcd (π i) (π j) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (sharedFactor_dvd_self π i))
      ((Nat.gcd_dvd_right _ _).trans (sharedFactor_dvd_self π j))
  · refine Nat.dvd_gcd ?_ ?_
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans
          (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
        ((Nat.gcd_dvd_left _ _).trans
          (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)))

/-- If $\pi$ admits pairwise disjoint arithmetic progressions, then so does `sharedFactor π`
(using the same initial residues $f_i$). -/
theorem hasDisjointArithProgs_sharedFactor {k : ℕ} {π : Fin k → ℕ}
    (h : HasDisjointArithProgs π) :
    HasDisjointArithProgs (sharedFactor π) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun i j hij ↦ ?_⟩
  rw [Function.onFun, disjoint_arithProg_iff_not_modEq_gcd, gcd_sharedFactor_eq_gcd π hij]
  exact disjoint_arithProg_iff_not_modEq_gcd.mp (hf hij)

/-- For any admissible Landau--Okhotin tuple $\pi$, the reciprocals of its shared factors satisfy
$\sum_{i=1}^k 1 / w_i \le 1$. -/
theorem sum_inv_sharedFactor_le_one {n k : ℕ} {π : Fin k → ℕ} (h : IsLandauOkhotinTuple n π) :
    ∑ i : Fin k, (1 : ℝ) / (sharedFactor π i : ℝ) ≤ 1 := by
  obtain ⟨f, hf⟩ := hasDisjointArithProgs_sharedFactor h.2
  exact sum_inv_le_one_of_pairwise_disjoint_arithProg (sharedFactor_pos h.1.1) hf

/-- Removing redundant entries with $q_i = 1$: every admissible Landau--Okhotin tuple $\pi$ can be
reduced to an admissible Landau--Okhotin tuple $\pi'$ for the same `n` having the same least common
multiple and satisfying `1 < coprimeQuotient π' i` for every index `i`. -/
theorem exists_reduced_isLandauOkhotinTuple {n k : ℕ} {π : Fin k → ℕ}
    (h : IsLandauOkhotinTuple n π) :
    ∃ (k' : ℕ) (π' : Fin k' → ℕ),
      IsLandauOkhotinTuple n π' ∧
        Finset.univ.lcm π' = Finset.univ.lcm π ∧
        ∀ i : Fin k', 1 < coprimeQuotient π' i := by
  induction k with
  | zero => exact ⟨0, π, h, rfl, fun i ↦ i.elim0⟩
  | succ m ih =>
    classical
    by_cases hall : ∀ i : Fin (m + 1), 1 < coprimeQuotient π i
    · exact ⟨m + 1, π, h, rfl, hall⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hq_pos : 0 < coprimeQuotient π i₀ := coprimeQuotient_pos h.1.1 i₀
      have hq_eq_one : coprimeQuotient π i₀ = 1 := by omega
      have hpi_eq_w : π i₀ = sharedFactor π i₀ := by
        have := coprimeQuotient_mul_sharedFactor h.1.1 i₀
        rw [hq_eq_one, one_mul] at this
        exact this.symm
      have hpi_dvd_erase : π i₀ ∣ (Finset.univ.erase i₀).lcm π :=
        hpi_eq_w ▸ sharedFactor_dvd_lcm_erase π i₀
      let π₁ : Fin m → ℕ := fun j ↦ π (i₀.succAbove j)
      have hπ₁_adm : IsLandauOkhotinTuple n π₁ := by
        obtain ⟨⟨hpos, hsum⟩, ⟨f, hf⟩⟩ := h
        refine ⟨⟨fun j ↦ hpos (i₀.succAbove j), ?_⟩,
          ⟨fun j ↦ f (i₀.succAbove j), fun j₁ j₂ hj ↦ hf (Fin.succAbove_right_injective.ne hj)⟩⟩
        have : π i₀ + ∑ j : Fin m, π₁ j ≤ n := (Fin.sum_univ_succAbove π i₀) ▸ hsum
        omega
      have hlcm_eq : Finset.univ.lcm π₁ = Finset.univ.lcm π := by
        have herase_eq : (Finset.univ.erase i₀).lcm π = Finset.univ.lcm π₁ := by
          have himg : Finset.univ.erase i₀ = Finset.univ.image i₀.succAbove := by
            ext x
            simp
          rw [himg, Finset.lcm_image]
          rfl
        apply Nat.dvd_antisymm
        · exact Finset.lcm_dvd fun j _ ↦ Finset.dvd_lcm (Finset.mem_univ (i₀.succAbove j))
        · refine Finset.lcm_dvd fun x _ ↦ ?_
          by_cases hx : x = i₀
          · subst hx; exact herase_eq ▸ hpi_dvd_erase
          · exact herase_eq ▸ Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      obtain ⟨k', π', hπ', hlcm', hgt'⟩ := ih hπ₁_adm
      exact ⟨k', π', hπ', hlcm'.trans hlcm_eq, hgt'⟩

end Papers.arxiv_2209_07362
