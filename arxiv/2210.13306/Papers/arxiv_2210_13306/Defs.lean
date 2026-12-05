module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "Locally almost square
   Banach lattices", arXiv:2210.13306, https://arxiv.org/abs/2210.13306. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.DiameterTwo.AlmostSquare
public import PaperLib.Analysis.Normed.BanachLattice.ALSpace
public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuityExamples
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Positive Almost Square Banach Lattices, Norming Constants, and Canonical Witnesses

This module formalizes the definitions, foundational equivalences, and separating examples from
Stefano Ciaci, *"Locally almost square Banach lattices"* (`arXiv:2210.13306`), under standard Lean
axioms:

1. **Positive local and strong almost squareness**:
   - `IsPositiveLASQ`: every unit vector admits almost-M-orthogonal
     unit vectors in the positive cone; implies `NormedSpace.IsLASQ` (`IsPositiveLASQ.isLASQ`),
     is equivalent to restricting `y` to the positive unit sphere and checking `‖y + x‖ ≤ 1 + ε`
     (`isPositiveLASQ_iff_nonneg`, ), holds for
     every `LASQ` AM-space (`IsPositiveLASQ.of_hasAMNorm_of_isLASQ`,
     ), and fails for every nontrivial AL-space
     (`not_isPositiveLASQ_of_hasALNorm`).
   - `IsPositiveASQ`: finite-tuple positive almost squareness, implying `IsPositiveLASQ`
     (`IsPositiveASQ.isPositiveLASQ`).
2. **Norming constant and AL-dual realization**:
   - `normingConst`: the norming constant `n(E, y)` of a unit vector `y ∈ S_E`, and
     `HasALNorm.exists_normingConst_eq_one` showing every nontrivial AL-space has a dual unit
     vector `yStar` with `normingConst (StrongDual ℝ Y) yStar = 1` (witnessed by the canonical
     additive norm functional `NormedSpace.alNormFunctional`).
3. **Open question without lattice structure**:
   - `mainResultWithoutLatticeQuestion`.
4. **Canonical sequence and function space witnesses**:
   - `hasAMNorm_c0`, `isPositiveASQ_c0`, `isPositiveLASQ_c0`, `separableSpace_strongDual_c0`:
     `c₀ = C₀(ℕ, ℝ)` is an AM-space that is `positive ASQ`, `positive LASQ`, and has separable
     strong dual.
   - `hasALNorm_L1_Icc`, `isLASQ_L1_Icc`, `not_isPositiveLASQ_L1_Icc`: `L₁([0, 1])` is an
     AL-space that is `LASQ` but not `positive LASQ`.

## Main declarations

- `Papers.arxiv_2210_13306.IsPositiveLASQ`, `isPositiveLASQ_def`, `isPositiveLASQ_iff`,
  `IsPositiveLASQ.isLASQ`
- `Papers.arxiv_2210_13306.IsPositiveASQ`, `isPositiveASQ_def`, `isPositiveASQ_iff`,
  `IsPositiveASQ.isPositiveLASQ`, `IsPositiveASQ.isASQ`
- `Papers.arxiv_2210_13306.normingConst`, `normingConst_def`,
  `HasALNorm.exists_normingConst_eq_one`
- `Papers.arxiv_2210_13306.not_isPositiveLASQ_of_hasALNorm`
- `Papers.arxiv_2210_13306.isPositiveLASQ_iff_nonneg`
- `Papers.arxiv_2210_13306.IsPositiveLASQ.of_hasAMNorm_of_isLASQ`
- `Papers.arxiv_2210_13306.mainResultWithoutLatticeQuestion`,
  `mainResultWithoutLatticeQuestion_def`
- `Papers.arxiv_2210_13306.hasAMNorm_c0`, `isPositiveASQ_c0`, `isPositiveLASQ_c0`,
  `separableSpace_strongDual_c0`
- `Papers.arxiv_2210_13306.hasALNorm_L1_Icc`, `isLASQ_L1_Icc`, `not_isPositiveLASQ_L1_Icc`

## Source correspondence

-  (`main.tex:92-94`):
  `IsPositiveLASQ`.
- `main.tex:96`: `IsPositiveLASQ.isLASQ`,
  `not_isPositiveLASQ_of_hasALNorm`, `not_isPositiveLASQ_L1_Icc`.
-  (`main.tex:98-103`):
  `isPositiveLASQ_iff_nonneg`.
-  (`main.tex:107-119`):
  `IsPositiveLASQ.of_hasAMNorm_of_isLASQ`.
-  (`main.tex:177-179`):
  `mainResultWithoutLatticeQuestion`.
- `main.tex:212`: `isLASQ_L1_Icc`, `not_isPositiveLASQ_L1_Icc`.
- `main.tex:237-240`: `normingConst`, `HasALNorm.exists_normingConst_eq_one`.
-  (`main.tex:243`): `IsPositiveASQ`.

## Formalization Notes

In `main.tex:237-240`, the display defining the norming constant
prints `n(X, u)` for `n(X, y)`, `rx` for `r ‖x‖`, and `x^* ∈ S_X` for `x^* ∈ S_{X^*}`. Here
`normingConst` formalizes the intended dual-sphere norming constant from Langemets–Lima–Rueda
Zoca (2017) used in .
-/

public section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2210_13306

/-! ### Positive Almost Squareness Definitions -/

section PositiveAlmostSquareDefs

/-- An ordered seminormed additive group (in particular, a real Banach lattice) `X` is *positively
locally almost square* (`positive LASQ`) if for every unit vector `y ∈ Metric.sphere (0 : X) 1`
and every `ε > 0`, there exists a nonnegative unit vector `x ∈ Metric.sphere (0 : X) 1`
(`0 ≤ x`) such that `‖y + x‖ ≤ 1 + ε` and `‖y - x‖ ≤ 1 + ε`. -/
def IsPositiveLASQ (X : Type*) [SeminormedAddCommGroup X] [LE X] : Prop :=
  ∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
    ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧ ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε

/-- Definitional equality for `IsPositiveLASQ`. -/
theorem isPositiveLASQ_def (X : Type*) [SeminormedAddCommGroup X] [LE X] :
    IsPositiveLASQ X =
      (∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧ ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε) := by
  rfl

/-- Unfolding characterization of `IsPositiveLASQ`. -/
@[simp, grind =]
theorem isPositiveLASQ_iff (X : Type*) [SeminormedAddCommGroup X] [LE X] :
    IsPositiveLASQ X ↔
      ∀ y ∈ Metric.sphere (0 : X) 1, ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧ ‖y + x‖ ≤ 1 + ε ∧ ‖y - x‖ ≤ 1 + ε := by
  rfl

/-- Every `positive LASQ` space is locally almost square (`LASQ`). -/
theorem IsPositiveLASQ.isLASQ {X : Type*} [SeminormedAddCommGroup X] [LE X]
    (h : IsPositiveLASQ X) : NormedSpace.IsLASQ X := by
  rw [NormedSpace.isLASQ_iff]
  intro y hy ε hε
  obtain ⟨x, hx, -, hadd, hsub⟩ := (isPositiveLASQ_iff X).mp h y hy ε hε
  exact ⟨x, hx, hadd, hsub⟩

/-- An ordered seminormed additive group (in particular, a real Banach lattice) `X` is *positively
almost square* (`positive ASQ`) if for every nonempty finite tuple of unit vectors `y : Fin n → X`
and every `ε > 0`, there exists a nonnegative unit vector `x ∈ Metric.sphere (0 : X) 1` (`0 ≤ x`)
such that `‖y i + x‖ ≤ 1 + ε` and `‖y i - x‖ ≤ 1 + ε` for every index `i`. -/
def IsPositiveASQ (X : Type*) [SeminormedAddCommGroup X] [LE X] : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (y : Fin n → X) (_ : ∀ i, y i ∈ Metric.sphere (0 : X) 1)
    (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧
      ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε

/-- Definitional equality for `IsPositiveASQ`. -/
theorem isPositiveASQ_def (X : Type*) [SeminormedAddCommGroup X] [LE X] :
    IsPositiveASQ X =
      (∀ (n : ℕ) (_ : 0 < n) (y : Fin n → X) (_ : ∀ i, y i ∈ Metric.sphere (0 : X) 1)
        (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧
          ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε) := by
  rfl

/-- Unfolding characterization of `IsPositiveASQ`. -/
@[simp, grind =]
theorem isPositiveASQ_iff (X : Type*) [SeminormedAddCommGroup X] [LE X] :
    IsPositiveASQ X ↔
      ∀ (n : ℕ) (_ : 0 < n) (y : Fin n → X) (_ : ∀ i, y i ∈ Metric.sphere (0 : X) 1)
        (ε : ℝ) (_ : 0 < ε), ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧
          ∀ i, ‖y i + x‖ ≤ 1 + ε ∧ ‖y i - x‖ ≤ 1 + ε := by
  rfl

/-- Every `positive ASQ` space is `positive LASQ` (taking `n = 1`). -/
theorem IsPositiveASQ.isPositiveLASQ {X : Type*} [SeminormedAddCommGroup X] [LE X]
    (h : IsPositiveASQ X) : IsPositiveLASQ X := by
  rw [isPositiveLASQ_iff]
  intro y hy ε hε
  obtain ⟨x, hx, hx0, hxy⟩ := (isPositiveASQ_iff X).mp h 1 one_pos (fun _ ↦ y) (fun _ ↦ hy) ε hε
  exact ⟨x, hx, hx0, (hxy 0).1, (hxy 0).2⟩

/-- Every `positive ASQ` space is almost square (`ASQ`). -/
theorem IsPositiveASQ.isASQ {X : Type*} [SeminormedAddCommGroup X] [LE X]
    (h : IsPositiveASQ X) : NormedSpace.IsASQ X := by
  rw [NormedSpace.isASQ_iff]
  intro n hn y hy ε hε
  obtain ⟨x, hx, -, hxy⟩ := (isPositiveASQ_iff X).mp h n hn y hy ε hε
  exact ⟨x, hx, hxy⟩

end PositiveAlmostSquareDefs

/-! ### Internal Scalar-Positivity Helper for Solid Normed Lattices -/

section SolidNormPosSMul

private lemma inf_add_le_add_inf_local {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b c : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c := by
  have h1 : a ⊓ (b + c) - a ⊓ b ≤ a ⊓ c := by
    refine le_inf ((sub_le_self (a ⊓ (b + c)) (le_inf ha hb)).trans inf_le_left) ?_
    rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact sup_le ((sub_nonpos.mpr inf_le_left).trans hc)
      (sub_le_iff_le_add'.mpr (inf_le_right.trans (add_comm b c ▸ le_rfl)))
  exact le_add_of_sub_left_le h1

private lemma inf_nsmul_eq_zero_local {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    ∀ n : ℕ, a ⊓ n • b = 0 := fun n ↦ by
  induction n with
  | zero => simp [inf_eq_right.mpr ha]
  | succ n ih =>
    refine le_antisymm ?_ (le_inf ha (nsmul_nonneg hb (n + 1)))
    rw [succ_nsmul]
    calc a ⊓ (n • b + b) ≤ a ⊓ (n • b) + a ⊓ b :=
          inf_add_le_add_inf_local ha (nsmul_nonneg hb n) hb
      _ = 0 := by rw [ih, hab, add_zero]

private lemma nonneg_of_nsmul_nonneg_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] {n : ℕ} (hn : n ≠ 0) {u : X} (hnu : 0 ≤ n • u) :
    0 ≤ u := by
  have hsub : n • u⁺ - n • u⁻ = n • u := by
    rw [← nsmul_sub, posPart_sub_negPart]
  have hle : n • u⁻ ≤ n • u⁺ := sub_nonneg.mp (hsub.symm ▸ hnu)
  have h1 : u⁺ ⊓ n • u⁻ = 0 :=
    inf_nsmul_eq_zero_local (posPart_nonneg u) (negPart_nonneg u)
      (posPart_inf_negPart_eq_zero u) n
  have h2 : n • u⁻ ⊓ n • u⁺ = 0 :=
    inf_nsmul_eq_zero_local (nsmul_nonneg (negPart_nonneg u) n) (posPart_nonneg u)
      (inf_comm (n • u⁻) u⁺ ▸ h1) n
  have hzero : n • u⁻ = 0 := by rwa [inf_eq_left.mpr hle] at h2
  have hrzero : (n : ℝ) • u⁻ = 0 := by rwa [Nat.cast_smul_eq_nsmul ℝ]
  have hneg0 : u⁻ = 0 := (smul_eq_zero.mp hrzero).resolve_left (Nat.cast_ne_zero.mpr hn)
  exact negPart_eq_zero.mp hneg0

private lemma smul_nonneg_of_hasSolidNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] {c : ℝ} (hc : 0 ≤ c) {w : X}
    (hw : 0 ≤ w) : 0 ≤ c • w := by
  have hrat : ∀ q : ℚ, 0 ≤ q → 0 ≤ (q : ℝ) • w := fun q hq ↦ by
    have hm : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hq_eq : (q : ℝ) * (q.den : ℝ) = (q.num.toNat : ℝ) := by
      have hrat_eq : q * (q.den : ℚ) = (q.num.toNat : ℚ) := by
        rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hm]
      exact_mod_cast hrat_eq
    have hmul : q.den • ((q : ℝ) • w) = q.num.toNat • w := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (q.den : ℝ) (q : ℝ), hq_eq,
        Nat.cast_smul_eq_nsmul ℝ]
    exact nonneg_of_nsmul_nonneg_local q.den_nz (hmul.symm ▸ nsmul_nonneg hw q.num.toNat)
  have hq_exists : ∀ k : ℕ, ∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < c + 1 / (k + 1 : ℝ) := fun k ↦
    exists_rat_btwn (lt_add_of_pos_right c (by positivity))
  choose q hq_lo hq_hi using hq_exists
  have hq_lim : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ (hq_lo k).le) (fun k ↦ (hq_hi k).le)
  have hsmul_lim : Tendsto (fun k : ℕ ↦ (q k : ℝ) • w) atTop (𝓝 (c • w)) :=
    ((continuous_id.smul continuous_const).tendsto c).comp hq_lim
  exact isClosed_nonneg.mem_of_tendsto hsmul_lim
    (Filter.Eventually.of_forall fun k ↦ hrat (q k) (Rat.cast_nonneg.mp (hc.trans (hq_lo k).le)))

private lemma posSMulMono_of_hasSolidNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] : PosSMulMono ℝ X where
  smul_le_smul_of_nonneg_left _ hc _ _ hab :=
    sub_nonneg.mp (by rw [← smul_sub]; exact smul_nonneg_of_hasSolidNorm hc (sub_nonneg.mpr hab))

end SolidNormPosSMul

/-! ### Equivalences, AM-Spaces, and AL-Space Obstruction -/

section PositiveLASQProps

/-- No nontrivial real AL-space can be `positive LASQ`. -/
theorem not_isPositiveLASQ_of_hasALNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] [Nontrivial X] [HasALNorm X] :
    ¬ IsPositiveLASQ X := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : X)
  have hpos : 0 < ‖|z|‖ := by rw [norm_abs_eq_norm]; exact norm_pos_iff.mpr hz
  let y : X := ‖|z|‖⁻¹ • |z|
  have hy0 : 0 ≤ y := smul_nonneg_of_hasSolidNorm (inv_nonneg.mpr hpos.le) (abs_nonneg z)
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hy_sphere : y ∈ Metric.sphere (0 : X) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hy_norm
  obtain ⟨x, hx_sphere, hx0, hadd, -⟩ :=
    (isPositiveLASQ_iff X).mp h y hy_sphere (1 / 2) (by norm_num)
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx_sphere
  have hsum : ‖y + x‖ = ‖y‖ + ‖x‖ := norm_add_eq_add_of_nonneg hy0 hx0
  linarith

/-- A real Banach lattice `X` is `positive LASQ` if and only if for every nonnegative unit vector
`y ∈ Metric.sphere (0 : X) 1` (`0 ≤ y`) and every `ε > 0`, there exists a nonnegative unit vector
`x ∈ Metric.sphere (0 : X) 1` (`0 ≤ x`) with `‖y + x‖ ≤ 1 + ε`. -/
theorem isPositiveLASQ_iff_nonneg {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] :
    IsPositiveLASQ X ↔
      ∀ y ∈ Metric.sphere (0 : X) 1, 0 ≤ y → ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ Metric.sphere (0 : X) 1, 0 ≤ x ∧ ‖y + x‖ ≤ 1 + ε := by
  rw [isPositiveLASQ_iff]
  refine ⟨fun h y hy _ ε hε ↦ ?_, fun h y hy ε hε ↦ ?_⟩
  · obtain ⟨x, hx, hx0, hadd, -⟩ := h y hy ε hε
    exact ⟨x, hx, hx0, hadd⟩
  · have hy_abs : |y| ∈ Metric.sphere (0 : X) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, norm_abs_eq_norm] using hy
    obtain ⟨x, hx, hx0, hadd⟩ := h |y| hy_abs (abs_nonneg y) ε hε
    have habs_eq : |(|y| + x)| = |y| + x := abs_of_nonneg (add_nonneg (abs_nonneg y) hx0)
    have hle_add : |y + x| ≤ |(|y| + x)| := by
      rw [habs_eq]
      exact (abs_add_le y x).trans_eq (by rw [abs_of_nonneg hx0])
    have hle_sub : |y - x| ≤ |(|y| + x)| := by
      rw [habs_eq, sub_eq_add_neg]
      exact (abs_add_le y (-x)).trans_eq (by rw [abs_neg, abs_of_nonneg hx0])
    exact ⟨x, hx, hx0, (HasSolidNorm.solid hle_add).trans hadd,
      (HasSolidNorm.solid hle_sub).trans hadd⟩

private lemma norm_add_abs_le_max_of_hasAMNorm {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [HasAMNorm X] (y x : X) :
    ‖y + |x|‖ ≤ max ‖y + x‖ ‖y - x‖ := by
  have hsup : y + |x| = (y + x) ⊔ (y - x) := by
    change y + (x ⊔ -x) = (y + x) ⊔ (y - x)
    rw [add_sup, sub_eq_add_neg]
  have habs_sup : |y + (|x|)| ≤ |(|y + x| ⊔ |y - x|)| := by
    rw [abs_of_nonneg (le_sup_of_le_left (abs_nonneg (y + x))), hsup]
    refine abs_le'.mpr ⟨sup_le ((le_abs_self _).trans le_sup_left)
      ((le_abs_self _).trans le_sup_right), ?_⟩
    rw [neg_sup]
    exact inf_le_of_left_le ((neg_le_abs _).trans le_sup_left)
  calc ‖y + |x|‖ ≤ ‖|y + x| ⊔ |y - x|‖ := HasSolidNorm.solid habs_sup
    _ = max ‖|y + x|‖ ‖|y - x|‖ :=
      HasAMNorm.norm_sup_eq_max (abs_nonneg (y + x)) (abs_nonneg (y - x))
    _ = max ‖y + x‖ ‖y - x‖ := by rw [norm_abs_eq_norm, norm_abs_eq_norm]

/-- Every locally almost square AM-space is `positive LASQ`. -/
theorem IsPositiveLASQ.of_hasAMNorm_of_isLASQ {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [HasAMNorm X] (h : NormedSpace.IsLASQ X) :
    IsPositiveLASQ X := by
  rw [isPositiveLASQ_iff]
  intro y hy ε hε
  obtain ⟨x, hx, hadd, hsub⟩ := NormedSpace.isLASQ_iff.mp h y hy ε hε
  have hx_abs : |x| ∈ Metric.sphere (0 : X) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, norm_abs_eq_norm] using hx
  refine ⟨|x|, hx_abs, abs_nonneg x, ?_, ?_⟩
  · exact (norm_add_abs_le_max_of_hasAMNorm y x).trans (max_le hadd hsub)
  · have hsub_eq : ‖y - |x|‖ = ‖(-y) + |x|‖ := by
      rw [← norm_neg (y - |x|), neg_sub, sub_eq_add_neg, add_comm]
    have hny_add : ‖(-y) + x‖ ≤ 1 + ε := by
      rw [show (-y) + x = -(y - x) by abel, norm_neg]
      exact hsub
    have hny_sub : ‖(-y) - x‖ ≤ 1 + ε := by
      rw [show (-y) - x = -(y + x) by abel, norm_neg]
      exact hadd
    exact hsub_eq ▸ (norm_add_abs_le_max_of_hasAMNorm (-y) x).trans (max_le hny_add hny_sub)

private lemma isPositiveASQ_of_hasAMNorm_of_isASQ {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [HasAMNorm X] (h : NormedSpace.IsASQ X) :
    IsPositiveASQ X := by
  rw [isPositiveASQ_iff]
  intro n hn y hy ε hε
  obtain ⟨x, hx, hxy⟩ := NormedSpace.isASQ_iff.mp h n hn y hy ε hε
  have hx_abs : |x| ∈ Metric.sphere (0 : X) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, norm_abs_eq_norm] using hx
  refine ⟨|x|, hx_abs, abs_nonneg x, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (norm_add_abs_le_max_of_hasAMNorm (y i) x).trans (max_le (hxy i).1 (hxy i).2)
  · have hsub_eq : ‖y i - |x|‖ = ‖(-y i) + |x|‖ := by
      rw [← norm_neg (y i - |x|), neg_sub, sub_eq_add_neg, add_comm]
    have hny_add : ‖(-y i) + x‖ ≤ 1 + ε := by
      rw [show (-y i) + x = -(y i - x) by abel, norm_neg]
      exact (hxy i).2
    have hny_sub : ‖(-y i) - x‖ ≤ 1 + ε := by
      rw [show (-y i) - x = -(y i + x) by abel, norm_neg]
      exact (hxy i).1
    exact hsub_eq ▸ (norm_add_abs_le_max_of_hasAMNorm (-y i) x).trans (max_le hny_add hny_sub)

end PositiveLASQProps

/-! ### Norming Constant and AL-Dual Witness -/

section NormingConstant

/-- The norming constant `n(E, y)` of a vector `y` in a real seminormed space `E`, defined as the
supremum of all `r ≥ 0` satisfying `r * ‖x‖ ≤ sup { |f x| : f ∈ S_{E^*}, f y = 1 }` for every
`x : E`. -/
noncomputable def normingConst (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (y : E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∀ x : E,
    r * ‖x‖ ≤ sSup {t : ℝ | ∃ f ∈ Metric.sphere (0 : StrongDual ℝ E) 1, f y = 1 ∧ t = |f x|}}

/-- Definitional equality for `normingConst`. -/
theorem normingConst_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    normingConst E y =
      sSup {r : ℝ | 0 ≤ r ∧ ∀ x : E,
        r * ‖x‖ ≤ sSup {t : ℝ | ∃ f ∈ Metric.sphere (0 : StrongDual ℝ E) 1,
          f y = 1 ∧ t = |f x|}} := by
  rfl

private lemma exists_nonneg_unit_almost_norming {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y] [HasALNorm Y]
    {ψ : StrongDual ℝ Y} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : Y, 0 ≤ w ∧ ‖w‖ = 1 ∧ 1 - ε < |ψ w| := by
  have hz_ex : ∃ z : Y, ‖z‖ ≤ 1 ∧ 1 - ε < |ψ z| := by
    by_contra hnone
    push Not at hnone
    have hbound : ∀ z : Y, ‖ψ z‖ ≤ (1 - ε) * ‖z‖ := fun z ↦ by
      by_cases hz : z = 0
      · simp [hz]
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        have hunit : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le), inv_mul_cancel₀ hzpos.ne']
        have hle := hnone (‖z‖⁻¹ • z) hunit
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hzpos),
          inv_mul_le_iff₀ hzpos, mul_comm] at hle
        simpa [Real.norm_eq_abs] using hle
    have hop := ContinuousLinearMap.opNorm_le_bound ψ (sub_nonneg.mpr hε1.le) hbound
    linarith [hψ]
  obtain ⟨z, hz1, hψz⟩ := hz_ex
  let A : ℝ := ‖z⁺‖
  let B : ℝ := ‖z⁻‖
  have hAB : A + B ≤ 1 := by
    dsimp [A, B]
    rw [← HasALNorm.norm_add_eq_add (posPart_nonneg z) (negPart_nonneg z),
      posPart_add_negPart, norm_abs_eq_norm]
    exact hz1
  have hψ_split : 1 - ε < |ψ z⁺| + |ψ z⁻| := by
    have hz_eq : ψ z = ψ z⁺ - ψ z⁻ := by rw [← map_sub, posPart_sub_negPart]
    exact hψz.trans_le (by rw [hz_eq]; exact abs_sub _ _)
  have hψA : |ψ z⁺| ≤ A := by
    simpa [A, hψ, Real.norm_eq_abs] using ψ.le_opNorm z⁺
  have hψB : |ψ z⁻| ≤ B := by
    simpa [B, hψ, Real.norm_eq_abs] using ψ.le_opNorm z⁻
  have hbranch : (1 - ε) * A < |ψ z⁺| ∨ (1 - ε) * B < |ψ z⁻| := by
    by_contra hboth
    push Not at hboth
    have hsum : |ψ z⁺| + |ψ z⁻| ≤ (1 - ε) * (A + B) := by linarith [hboth.1, hboth.2]
    have hmul : (1 - ε) * (A + B) ≤ 1 - ε := by
      simpa using mul_le_mul_of_nonneg_left hAB (sub_nonneg.mpr hε1.le)
    linarith
  have normalize_of_lt : ∀ {u : Y}, 0 ≤ u → (1 - ε) * ‖u‖ < |ψ u| →
      ∃ w : Y, 0 ≤ w ∧ ‖w‖ = 1 ∧ 1 - ε < |ψ w| := fun {u} hu0 hu_lt ↦ by
    have hu_pos : 0 < ‖u‖ := by
      by_contra hle
      have hu0_norm : ‖u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg u)
      have hu_eq : u = 0 := norm_eq_zero.mp hu0_norm
      rw [hu_eq, norm_zero, mul_zero, map_zero, abs_zero] at hu_lt
      exact lt_irrefl 0 hu_lt
    let w : Y := ‖u‖⁻¹ • u
    refine ⟨w, smul_nonneg_of_hasSolidNorm (inv_nonneg.mpr hu_pos.le) hu0, ?_, ?_⟩
    · dsimp [w]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    · dsimp [w]
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos),
        lt_inv_mul_iff₀ hu_pos, mul_comm _ (1 - ε)]
      exact hu_lt
  rcases hbranch with hlt | hlt
  · exact normalize_of_lt (posPart_nonneg z) hlt
  · exact normalize_of_lt (negPart_nonneg z) hlt

/-- Every nontrivial real AL-space `Y` admits a dual unit vector `yStar ∈ S_{Y^*}` whose norming
constant equals `1` (witnessed by the canonical additive norm functional
`NormedSpace.alNormFunctional`). -/
theorem HasALNorm.exists_normingConst_eq_one {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Lattice Y] [IsOrderedAddMonoid Y] [HasSolidNorm Y] [HasALNorm Y] [Nontrivial Y] :
    ∃ yStar ∈ Metric.sphere (0 : StrongDual ℝ Y) 1,
      normingConst (StrongDual ℝ Y) yStar = 1 := by
  have hPosSMul : PosSMulMono ℝ Y := posSMulMono_of_hasSolidNorm
  let yStar : StrongDual ℝ Y := NormedSpace.alNormFunctional
  have hyStar_norm : ‖yStar‖ = 1 := NormedSpace.norm_alNormFunctional
  have hyStar_sphere : yStar ∈ Metric.sphere (0 : StrongDual ℝ Y) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hyStar_norm
  have hattain : ∀ x : StrongDual ℝ Y,
      ∃ f ∈ Metric.sphere (0 : StrongDual ℝ (StrongDual ℝ Y)) 1,
        f yStar = 1 ∧ |f x| = ‖x‖ := fun x ↦ by
    by_cases hx : x = 0
    · obtain ⟨f, hf_norm, hf_val⟩ :=
        exists_dual_vector ℝ yStar (by rw [hyStar_norm]; exact one_ne_zero)
      refine ⟨f, by simpa [Metric.mem_sphere, dist_zero_right] using hf_norm, ?_, ?_⟩
      · simpa [hyStar_norm] using hf_val
      · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let ψ : StrongDual ℝ Y := ‖x‖⁻¹ • x
      have hψ_norm : ‖ψ‖ = 1 := by
        dsimp [ψ]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hstep : ∀ n : ℕ,
          2 - 1 / (n + 2 : ℝ) ≤ max ‖yStar + ψ‖ ‖yStar - ψ‖ := fun n ↦ by
        have hε0 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
        have hε1 : (1 : ℝ) / (n + 2 : ℝ) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        obtain ⟨w, hw0, hw1, hψw⟩ := exists_nonneg_unit_almost_norming hψ_norm hε0 hε1
        have hyw : yStar w = 1 := by
          simpa [yStar, hw1] using NormedSpace.alNormFunctional_apply_of_nonneg hw0
        rcases lt_abs.mp hψw with hpos | hneg
        · refine le_max_of_le_left ?_
          calc 2 - 1 / (n + 2 : ℝ) ≤ yStar w + ψ w := by linarith
            _ = (yStar + ψ) w := rfl
            _ ≤ ‖(yStar + ψ) w‖ := Real.le_norm_self _
            _ ≤ ‖yStar + ψ‖ * ‖w‖ := (yStar + ψ).le_opNorm w
            _ = ‖yStar + ψ‖ := by rw [hw1, mul_one]
        · refine le_max_of_le_right ?_
          calc 2 - 1 / (n + 2 : ℝ) ≤ yStar w - ψ w := by linarith
            _ = (yStar - ψ) w := rfl
            _ ≤ ‖(yStar - ψ) w‖ := Real.le_norm_self _
            _ ≤ ‖yStar - ψ‖ * ‖w‖ := (yStar - ψ).le_opNorm w
            _ = ‖yStar - ψ‖ := by rw [hw1, mul_one]
      have hlim : Tendsto (fun n : ℕ ↦ 2 - 1 / (n + 2 : ℝ)) atTop (𝓝 2) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          exact hcomp.congr fun n ↦ by dsimp; push_cast; ring
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
      have hmax : (2 : ℝ) ≤ max ‖yStar + ψ‖ ‖yStar - ψ‖ :=
        le_of_tendsto hlim (Filter.Eventually.of_forall hstep)
      rcases le_max_iff.mp hmax with hadd_ge | hsub_ge
      · have hadd_le : ‖yStar + ψ‖ ≤ 2 :=
          (norm_add_le yStar ψ).trans (by rw [hyStar_norm, hψ_norm]; norm_num)
        have hadd_eq : ‖yStar + ψ‖ = 2 := le_antisymm hadd_le hadd_ge
        obtain ⟨f, hf_norm, hf_val⟩ :=
          exists_dual_vector ℝ (yStar + ψ) (by rw [hadd_eq]; norm_num)
        have hf_sum : f yStar + f ψ = 2 := by
          simpa [map_add, hadd_eq] using hf_val
        have hf_y_le : f yStar ≤ 1 :=
          (Real.le_norm_self _).trans
            ((f.le_opNorm yStar).trans (by rw [hf_norm, hyStar_norm, mul_one]))
        have hf_ψ_le : f ψ ≤ 1 :=
          (Real.le_norm_self _).trans
            ((f.le_opNorm ψ).trans (by rw [hf_norm, hψ_norm, mul_one]))
        have hf_y : f yStar = 1 := by linarith
        have hf_ψ : f ψ = 1 := by linarith
        have hf_x : f x = ‖x‖ := by
          calc f x = f (‖x‖ • ψ) := by simp [ψ, smul_smul, hx_pos.ne']
            _ = ‖x‖ * f ψ := by rw [map_smul, smul_eq_mul]
            _ = ‖x‖ := by rw [hf_ψ, mul_one]
        refine ⟨f, by simpa [Metric.mem_sphere, dist_zero_right] using hf_norm, hf_y, ?_⟩
        rw [hf_x, abs_of_pos hx_pos]
      · have hsub_le : ‖yStar - ψ‖ ≤ 2 :=
          (norm_sub_le yStar ψ).trans (by rw [hyStar_norm, hψ_norm]; norm_num)
        have hsub_eq : ‖yStar - ψ‖ = 2 := le_antisymm hsub_le hsub_ge
        obtain ⟨f, hf_norm, hf_val⟩ :=
          exists_dual_vector ℝ (yStar - ψ) (by rw [hsub_eq]; norm_num)
        have hf_diff : f yStar - f ψ = 2 := by
          simpa [map_sub, hsub_eq] using hf_val
        have hf_y_le : f yStar ≤ 1 :=
          (Real.le_norm_self _).trans
            ((f.le_opNorm yStar).trans (by rw [hf_norm, hyStar_norm, mul_one]))
        have hf_neg_ψ_le : -(f ψ) ≤ 1 :=
          (neg_le_abs _).trans
            (by simpa [Real.norm_eq_abs, hf_norm, hψ_norm] using f.le_opNorm ψ)
        have hf_y : f yStar = 1 := by linarith
        have hf_ψ : f ψ = -1 := by linarith
        have hf_x : f x = -‖x‖ := by
          calc f x = f (‖x‖ • ψ) := by simp [ψ, smul_smul, hx_pos.ne']
            _ = ‖x‖ * f ψ := by rw [map_smul, smul_eq_mul]
            _ = -‖x‖ := by rw [hf_ψ, mul_neg_one]
        refine ⟨f, by simpa [Metric.mem_sphere, dist_zero_right] using hf_norm, hf_y, ?_⟩
        rw [hf_x, abs_neg, abs_of_pos hx_pos]
  refine ⟨yStar, hyStar_sphere, ?_⟩
  rw [normingConst_def]
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ x : StrongDual ℝ Y,
    r * ‖x‖ ≤ sSup {t : ℝ | ∃ f ∈ Metric.sphere (0 : StrongDual ℝ (StrongDual ℝ Y)) 1,
      f yStar = 1 ∧ t = |f x|}}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    obtain ⟨f, hf_sphere, hfy, hfx⟩ := hattain x
    have hbdd : BddAbove {t : ℝ | ∃ g ∈ Metric.sphere (0 : StrongDual ℝ (StrongDual ℝ Y)) 1,
        g yStar = 1 ∧ t = |g x|} := ⟨‖x‖, by
      rintro _ ⟨g, hg_sphere, -, rfl⟩
      have hg_norm : ‖g‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hg_sphere
      calc |g x| = ‖g x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ = ‖x‖ := by rw [hg_norm, one_mul]⟩
    rw [one_mul]
    exact le_csSup hbdd ⟨f, hf_sphere, hfy, hfx.symm⟩
  have h_upper : ∀ r ∈ S, r ≤ 1 := fun r hr ↦ by
    have hry := hr.2 yStar
    rw [hyStar_norm, mul_one] at hry
    obtain ⟨f₀, hf₀_sphere, hf₀y, -⟩ := hattain yStar
    have hsup_le : sSup {t : ℝ | ∃ f ∈ Metric.sphere (0 : StrongDual ℝ (StrongDual ℝ Y)) 1,
        f yStar = 1 ∧ t = |f yStar|} ≤ 1 := by
      refine csSup_le ⟨1, f₀, hf₀_sphere, hf₀y, by rw [hf₀y, abs_one]⟩ ?_
      rintro _ ⟨f, -, hfy, rfl⟩
      rw [hfy, abs_one]
    exact hry.trans hsup_le
  exact le_antisymm (csSup_le ⟨1, h1_mem⟩ h_upper) (le_csSup ⟨1, h_upper⟩ h1_mem)

end NormingConstant

/-! ### Open Question Without Lattice Structure -/

section OpenQuestion

/-- Open question on locally almost square Banach spaces: does every locally almost square real
Banach space `X` satisfy that for every `y ∈ Metric.sphere (0 : X) 1` there exists a weakly null
net `(x α)` in `X` with `‖x α‖ → 1` and `‖y ± x α‖ → 1`? -/
def mainResultWithoutLatticeQuestion.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    NormedSpace.IsLASQ X → ∀ y ∈ Metric.sphere (0 : X) 1,
      ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (x : I → X),
        Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) ∧
        Tendsto (fun α ↦ ‖x α‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ ‖y + x α‖) atTop (𝓝 1) ∧
        Tendsto (fun α ↦ ‖y - x α‖) atTop (𝓝 1)

/-- Definitional equality for `mainResultWithoutLatticeQuestion`. -/
theorem mainResultWithoutLatticeQuestion_def.{u} :
    mainResultWithoutLatticeQuestion.{u} =
      (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
        NormedSpace.IsLASQ X → ∀ y ∈ Metric.sphere (0 : X) 1,
          ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (x : I → X),
            Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) ∧
            Tendsto (fun α ↦ ‖x α‖) atTop (𝓝 1) ∧
            Tendsto (fun α ↦ ‖y + x α‖) atTop (𝓝 1) ∧
            Tendsto (fun α ↦ ‖y - x α‖) atTop (𝓝 1)) := by
  rfl

end OpenQuestion

/-! ### Concrete Witnesses on `c₀ = C₀(ℕ, ℝ)` and `L₁([0, 1])` -/

section ConcreteWitnesses

/-- The sequence space `c₀ = C₀(ℕ, ℝ)` carries an abstract `M`-norm. -/
theorem hasAMNorm_c0 : HasAMNorm C₀(ℕ, ℝ) := by
  refine ⟨fun {f g} hf hg ↦ le_antisymm ?_
    (max_le (norm_le_norm_of_nonneg_of_le hf le_sup_left)
      (norm_le_norm_of_nonneg_of_le hg le_sup_right))⟩
  refine (ZeroAtInftyContinuousMap.norm_le (le_max_of_le_left (norm_nonneg f))).mpr fun x ↦ ?_
  rw [ZeroAtInftyContinuousMap.sup_apply, Real.norm_eq_abs,
    abs_of_nonneg (le_max_of_le_left (ZeroAtInftyContinuousMap.le_def.mp hf x))]
  have hfx : f x ≤ ‖f‖ := by
    simpa [Real.norm_of_nonneg (ZeroAtInftyContinuousMap.le_def.mp hf x)] using
      f.norm_coe_le_norm x
  have hgx : g x ≤ ‖g‖ := by
    simpa [Real.norm_of_nonneg (ZeroAtInftyContinuousMap.le_def.mp hg x)] using
      g.norm_coe_le_norm x
  exact max_le (hfx.trans (le_max_left _ _)) (hgx.trans (le_max_right _ _))

/-- The sequence space `c₀ = C₀(ℕ, ℝ)` is `positive ASQ`. -/
theorem isPositiveASQ_c0 : IsPositiveASQ C₀(ℕ, ℝ) := by
  have : HasAMNorm C₀(ℕ, ℝ) := hasAMNorm_c0
  exact isPositiveASQ_of_hasAMNorm_of_isASQ ZeroAtInftyContinuousMap.isASQ_nat

/-- The sequence space `c₀ = C₀(ℕ, ℝ)` is `positive LASQ`. -/
theorem isPositiveLASQ_c0 : IsPositiveLASQ C₀(ℕ, ℝ) := by
  have : HasAMNorm C₀(ℕ, ℝ) := hasAMNorm_c0
  exact IsPositiveLASQ.of_hasAMNorm_of_isLASQ ZeroAtInftyContinuousMap.isLASQ_nat

/-- The strong dual of `c₀ = C₀(ℕ, ℝ)` is separable (via `ℓ¹(ℕ, ℝ) ≃ₗᵢ C₀(ℕ, ℝ)*`). -/
theorem separableSpace_strongDual_c0 :
    TopologicalSpace.SeparableSpace (StrongDual ℝ C₀(ℕ, ℝ)) := by
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace ENNReal.one_ne_top
  let e := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  exact e.surjective.denseRange.separableSpace e.continuous

/-- The space `L₁([0, 1])` carries an abstract `L`-norm (`HasALNorm`). -/
theorem hasALNorm_L1_Icc :
    HasALNorm (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  refine ⟨fun f g hf hg ↦ ?_⟩
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hf_ae : 0 ≤ᵐ[μ] (f : ℝ → ℝ) := (Lp.coeFn_nonneg f).mpr hf
  have hg_ae : 0 ≤ᵐ[μ] (g : ℝ → ℝ) := (Lp.coeFn_nonneg g).mpr hg
  have hfg_ae : (⇑(f + g) : ℝ → ℝ) =ᵐ[μ] fun t ↦ (f : ℝ → ℝ) t + (g : ℝ → ℝ) t :=
    Lp.coeFn_add f g
  have hf_int : eLpNorm (f : ℝ → ℝ) 1 μ = ∫⁻ t, ‖(f : ℝ → ℝ) t‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)
  have hg_int : eLpNorm (g : ℝ → ℝ) 1 μ = ∫⁻ t, ‖(g : ℝ → ℝ) t‖ₑ ∂μ :=
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)
  have hfg_int : eLpNorm (⇑(f + g) : ℝ → ℝ) 1 μ =
      (∫⁻ t, ‖(f : ℝ → ℝ) t‖ₑ ∂μ) + (∫⁻ t, ‖(g : ℝ → ℝ) t‖ₑ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (f + g))]
    have hcongr : (fun t ↦ ‖(⇑(f + g) : ℝ → ℝ) t‖ₑ) =ᵐ[μ]
        (fun t ↦ ‖(f : ℝ → ℝ) t‖ₑ + ‖(g : ℝ → ℝ) t‖ₑ) := by
      filter_upwards [hfg_ae, hf_ae, hg_ae] with t ht hft hgt
      rw [ht, Real.eNorm_eq_ofReal hft, Real.eNorm_eq_ofReal hgt,
        Real.eNorm_eq_ofReal (add_nonneg hft hgt), ENNReal.ofReal_add hft hgt]
    rw [lintegral_congr_ae hcongr, lintegral_add_left']
    exact (Lp.aestronglyMeasurable f).eNorm
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, hfg_int, ← hf_int, ← hg_int,
    ENNReal.toReal_add (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top g)]

private lemma Lp_one_norm_eq_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : MeasureTheory.Lp ℝ 1 μ) :
    ‖u‖ = ∫ t, |(u : α → ℝ) t| ∂μ := by
  have hu_int : Integrable (u : α → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp u)
  have habs_int : Integrable (fun t ↦ |(u : α → ℝ) t|) μ := hu_int.abs
  have hlin : ∫ t, |(u : α → ℝ) t| ∂μ = (∫⁻ t, ENNReal.ofReal |(u : α → ℝ) t| ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ abs_nonneg _)
      habs_int.aestronglyMeasurable
  rw [hlin, Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  exact Real.eNorm_eq_ofReal_abs ((u : α → ℝ) t)

/-- The space `L₁([0, 1])` is locally almost square (`LASQ`). -/
theorem isLASQ_L1_Icc :
    NormedSpace.IsLASQ
      (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  rw [NormedSpace.isLASQ_iff]
  intro y hy ε hε
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
  let f : ℝ → ℝ := fun t ↦ |(y : ℝ → ℝ) t|
  have hy_int : Integrable (y : ℝ → ℝ) μ := memLp_one_iff_integrable.mp (Lp.memLp y)
  have hf_intU : IntegrableOn f (Set.uIcc (0 : ℝ) 1) MeasureTheory.volume := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hy_int.abs
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval hf_intU
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = 1 := by
    have h1 : F 1 = ∫ s in Set.Ioc (0 : ℝ) 1, f s := intervalIntegral.integral_of_le zero_le_one
    have h2 : ∫ s in Set.Ioc (0 : ℝ) 1, f s = ∫ s in Set.Icc (0 : ℝ) 1, f s :=
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc
    have h3 : ∫ s, f s ∂μ = 1 := by rw [← Lp_one_norm_eq_integral_abs y, hy_norm]
    exact h1.trans (h2.trans h3)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (F 0) (F 1) := by rw [hF0, hF1]; norm_num
  obtain ⟨c, hc_mem, hc_val⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hF_cont hhalf_mem
  let g : ℝ → ℝ := (Set.Iic c).indicator (y : ℝ → ℝ) - (Set.Iic c)ᶜ.indicator (y : ℝ → ℝ)
  have hg_meas : AEStronglyMeasurable g μ :=
    ((Lp.aestronglyMeasurable y).indicator measurableSet_Iic).sub
      ((Lp.aestronglyMeasurable y).indicator measurableSet_Iic.compl)
  have hg_abs : ∀ t : ℝ, |g t| = |(y : ℝ → ℝ) t| := fun t ↦ by
    by_cases htc : t ≤ c
    · simp [g, htc, not_lt_of_ge htc]
    · simp [g, htc, lt_of_not_ge htc]
  have hg_memLp : MemLp g 1 μ := by
    refine (Lp.memLp y).mono hg_meas (Filter.Eventually.of_forall fun t ↦ ?_)
    simpa [Real.norm_eq_abs] using (hg_abs t).le
  let x : MeasureTheory.Lp ℝ 1 μ := hg_memLp.toLp g
  have hx_coe : (x : ℝ → ℝ) =ᵐ[μ] g := hg_memLp.coeFn_toLp
  have hx_norm : ‖x‖ = 1 := by
    rw [← hy_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable x) (Lp.aestronglyMeasurable y) ?_
    filter_upwards [hx_coe] with t ht
    rw [ht, Real.norm_eq_abs, Real.norm_eq_abs, hg_abs t]
  have hFc_int : ∫ s in Set.Iic c, f s ∂μ = 1 / 2 := by
    have hsub : Set.Icc (0 : ℝ) 1 ∩ Set.Iic c = Set.Icc (0 : ℝ) c := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hsc⟩ ↦ ⟨h0, hsc⟩, fun ⟨h0, hsc⟩ ↦ ⟨⟨h0, hsc.trans hc_mem.2⟩, hsc⟩⟩
    have h1 : ∫ s in Set.Iic c, f s ∂μ = ∫ s in Set.Icc (0 : ℝ) c, f s := by
      rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, hsub]
    have h2 : ∫ s in Set.Icc (0 : ℝ) c, f s = ∫ s in Set.Ioc (0 : ℝ) c, f s :=
      (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc).symm
    have h3 : ∫ s in Set.Ioc (0 : ℝ) c, f s = F c :=
      (intervalIntegral.integral_of_le hc_mem.1).symm
    exact h1.trans (h2.trans (h3.trans hc_val))
  have hadd_norm : ‖y + x‖ = 1 := by
    rw [Lp_one_norm_eq_integral_abs (y + x)]
    have hcongr : (fun t ↦ |(⇑(y + x) : ℝ → ℝ) t|) =ᵐ[μ]
        (Set.Iic c).indicator (fun t ↦ 2 * f t) := by
      filter_upwards [Lp.coeFn_add y x, hx_coe] with t hadd ht
      rw [hadd, Pi.add_apply, ht]
      by_cases htc : t ≤ c
      · simp only [Set.compl_Iic, Pi.sub_apply, Set.mem_Iic, htc, Set.indicator_of_mem,
          Set.mem_Ioi, not_lt_of_ge htc, not_false_eq_true, Set.indicator_of_notMem,
          sub_zero, g, f]
        rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      · simp [g, htc, lt_of_not_ge htc]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Iic,
      integral_const_mul, hFc_int]; norm_num
  have hsub_norm : ‖y - x‖ = 1 := by
    rw [Lp_one_norm_eq_integral_abs (y - x)]
    have hcongr : (fun t ↦ |(⇑(y - x) : ℝ → ℝ) t|) =ᵐ[μ]
        (Set.Iic c)ᶜ.indicator (fun t ↦ 2 * f t) := by
      filter_upwards [Lp.coeFn_sub y x, hx_coe] with t hsub ht
      rw [hsub, Pi.sub_apply, ht]
      by_cases htc : t ≤ c
      · simp [g, htc, not_lt_of_ge htc]
      · simp only [Set.compl_Iic, Pi.sub_apply, Set.mem_Iic, htc, not_false_eq_true,
          Set.indicator_of_notMem, Set.mem_Ioi, lt_of_not_ge htc, Set.indicator_of_mem,
          zero_sub, sub_neg_eq_add, g, f]
        rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcompl : ∫ s in (Set.Iic c)ᶜ, f s ∂μ = 1 / 2 := by
      have hsplit := integral_add_compl (measurableSet_Iic (a := c)) hy_int.abs
      have htot : ∫ s, f s ∂μ = 1 := by rw [← Lp_one_norm_eq_integral_abs y, hy_norm]
      linarith [hFc_int, htot, hsplit]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Iic.compl,
      integral_const_mul, hcompl]; norm_num
  exact ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx_norm,
    by linarith [hadd_norm], by linarith [hsub_norm]⟩

/-- The space `L₁([0, 1])` is not `positive LASQ` (since it is a nontrivial AL-space). -/
theorem not_isPositiveLASQ_L1_Icc :
    ¬ IsPositiveLASQ
      (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_val : μ Set.univ = 1 := by simp [μ]
  have hμ_finite : IsFiniteMeasure μ := ⟨by rw [hμ_val]; exact ENNReal.one_lt_top⟩
  let oneLp : MeasureTheory.Lp ℝ 1 μ := (memLp_const (1 : ℝ)).toLp _
  have hone_ne : oneLp ≠ 0 := fun h0 ↦ by
    have hae : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
      ((memLp_const (1 : ℝ)).coeFn_toLp).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 1 μ)
    have hnull : μ Set.univ = 0 := by simpa using ae_iff.mp hae
    exact one_ne_zero (hμ_val.symm.trans hnull)
  exact @not_isPositiveLASQ_of_hasALNorm (MeasureTheory.Lp ℝ 1 μ) _ _ _ _ _
    (nontrivial_of_ne oneLp 0 hone_ne) hasALNorm_L1_Icc

end ConcreteWitnesses

end Papers.arxiv_2210_13306
