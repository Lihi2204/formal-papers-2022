module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei, "Interval valued
   $(\alpha,\beta)$-fuzzy hyperideals in Krasner $(m,n)$-hyperrings", arXiv:2208.14190,
   https://arxiv.org/abs/2208.14190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyImplication
public import Papers.arxiv_2208_14190.InOrQHyperideals

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Implication-Based Interval-Valued Fuzzy Hyperideals in Krasner $(m, n)$-Hyperrings

Formalization of Section 5 of Anbarloei (`arXiv:2208.14190v1`, lines 592–722) on canonical
`Hyperstructure.KrasnerMNHyperring`, `FuzzySet.UnitIntervalTruth`,
`FuzzySet.IntervalValuedFuzzySet`, and `PaperLib.Logic.ManyValued.FuzzyImplication`:

- **Interval implication operators (lines 615–670)**: `IntervalImpOp`, `liftUnitImpOp`,
  `earlyZadehImp` ($I_m$), `lukasiewiczImp` ($I_a$) / `lukasiewiczResiduumImp`, `godelResiduumImp`
  ($I_g$) / `piecewiseGodelImp`, `contraGodelResiduumImp` ($I_{cg}$) / `piecewiseContraGodelImp`,
  `gainesRescherImp` ($I_{gr}$) / `piecewiseGainesRescherImp`, `kleeneDienesImp` ($I_b$), and
  `goguenImp` ($I_{gg}$).
- **Fuzzifying & $\tilde{t}$-implication hyperideals (Def. 5.1–5.2, Cor. 5.3)**:
  `IsFuzzifyingHyperideal`, `IsFuzzifyingHyperideal.toIsIntervalFuzzyHyperideal`,
  `IsGeneralTImplicationHyperideal`, `IsTImplicationHyperideal`,
  `isFuzzifyingHyperideal_iff_isTImplication_top`, and `isTImplicationHyperideal_iff`.
- **Threshold characterizations at $[0.5, 0.5]$ (Thm. 5.4, Cor. 5.5, witnesses)**:
  `half_implication_gainesRescher_iff`, `half_implication_godelResiduum_iff`,
  `half_implication_contraGodelResiduum_iff`, `half_implication_gainesRescher_iff_ordinary`,
  `half_implication_godelResiduum_iff_inOrQ_of_comparable`,
  `half_implication_contraGodelResiduum_iff_upperHalf_of_comparable`, the four `Ex44Elem`
  counterexamples (`not_half_implication_piecewiseGodel_iff`,
  `not_half_implication_piecewiseContraGodel_iff`, `not_half_implication_godelResiduum_iff_inOrQ`,
  `not_half_implication_contraGodelResiduum_iff_notMemOrQ`), and
  `exists_implication_hyperideal_witness`.

See `Papers/arxiv_2208_14190/README.md` (`## Formalization Notes`) for notes on line 696
(`rinf`), Heyting residua vs. piecewise `if x ≤ y` on $D[0, 1]$, and Corollary 5.5(2)–(3).
-/

public section

namespace Papers.arxiv_2208_14190

open Hyperstructure

/-! ### Section 1: Interval-Valued Multi-Valued Implication Operators -/

/-- A binary implication operator on interval truth values `D[0, 1]`. -/
abbrev IntervalImpOp := IntervalNumber → IntervalNumber → IntervalNumber

/-- Lift a scalar implication `J : unitInterval → unitInterval → unitInterval` that is antitone
in its first argument and monotone in its second argument componentwise to `D[0, 1]`, yielding
`[J x.upper y.lower, J x.lower y.upper]`. -/
def liftUnitImpOp (J : unitInterval → unitInterval → unitInterval)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : unitInterval}, a₁ ≤ a₂ → b₁ ≤ b₂ → J a₂ b₁ ≤ J a₁ b₂)
    (x y : IntervalNumber) : IntervalNumber where
  lower := J x.upper y.lower
  upper := J x.lower y.upper
  lower_le_upper := hmono x.lower_le_upper y.lower_le_upper

/-- Lower endpoint of `liftUnitImpOp`. -/
@[simp] lemma liftUnitImpOp_lower (J : unitInterval → unitInterval → unitInterval)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : unitInterval}, a₁ ≤ a₂ → b₁ ≤ b₂ → J a₂ b₁ ≤ J a₁ b₂)
    (x y : IntervalNumber) : (liftUnitImpOp J hmono x y).lower = J x.upper y.lower := by rfl
/-- Upper endpoint of `liftUnitImpOp`. -/
@[simp] lemma liftUnitImpOp_upper (J : unitInterval → unitInterval → unitInterval)
    (hmono : ∀ {a₁ a₂ b₁ b₂ : unitInterval}, a₁ ≤ a₂ → b₁ ≤ b₂ → J a₂ b₁ ≤ J a₁ b₂)
    (x y : IntervalNumber) : (liftUnitImpOp J hmono x y).upper = J x.lower y.upper := by rfl

private lemma mono_of_isFuzzyImplication {J : unitInterval → unitInterval → unitInterval}
    (hJ : IsFuzzyImplication J) {a₁ a₂ b₁ b₂ : unitInterval} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    J a₂ b₁ ≤ J a₁ b₂ := (hJ.anti_left b₁ ha).trans (hJ.mono_right a₁ hb)

/-- Early Zadeh implication `I_m(α, β) = max{1 - α, min{α, β}}` on `D[0, 1]`. -/
noncomputable def earlyZadehImp (x y : IntervalNumber) : IntervalNumber := intervalNeg x ⊔ (x ⊓ y)

/-- Lower real endpoint of `earlyZadehImp`. -/
@[simp] lemma earlyZadehImp_lower_coe (x y : IntervalNumber) : ((earlyZadehImp x y).lower : ℝ) =
    max (1 - (x.upper : ℝ)) (min (x.lower : ℝ) (y.lower : ℝ)) := by
  change ((intervalNeg x ⊔ (x ⊓ y)).lower : ℝ) = _
  rw [FuzzySet.IntervalTruth.lower_sup, FuzzySet.IntervalTruth.lower_inf]; rfl
/-- Upper real endpoint of `earlyZadehImp`. -/
@[simp] lemma earlyZadehImp_upper_coe (x y : IntervalNumber) : ((earlyZadehImp x y).upper : ℝ) =
    max (1 - (x.lower : ℝ)) (min (x.upper : ℝ) (y.upper : ℝ)) := by
  change ((intervalNeg x ⊔ (x ⊓ y)).upper : ℝ) = _
  rw [FuzzySet.IntervalTruth.upper_sup, FuzzySet.IntervalTruth.upper_inf]; rfl

/-- Interval-valued Łukasiewicz implication `I_a(α, β)` lifted from `lukasiewiczImplication`. -/
noncomputable def lukasiewiczImp : IntervalImpOp :=
  liftUnitImpOp lukasiewiczImplication
    (mono_of_isFuzzyImplication isFuzzyImplication_lukasiewiczImplication)

/-- Lower real endpoint of `lukasiewiczImp`. -/
@[simp] lemma lukasiewiczImp_lower_coe (x y : IntervalNumber) :
    ((lukasiewiczImp x y).lower : ℝ) = min 1 (1 - (x.upper : ℝ) + (y.lower : ℝ)) :=
  coe_lukasiewiczImplication x.upper y.lower
/-- Upper real endpoint of `lukasiewiczImp`. -/
@[simp] lemma lukasiewiczImp_upper_coe (x y : IntervalNumber) :
    ((lukasiewiczImp x y).upper : ℝ) = min 1 (1 - (x.lower : ℝ) + (y.upper : ℝ)) :=
  coe_lukasiewiczImplication x.lower y.upper

/-- `lukasiewiczImp x y = ⊤` holds if and only if `x.upper ≤ y.lower`. -/
theorem lukasiewiczImp_eq_top_iff (x y : IntervalNumber) :
    lukasiewiczImp x y = ⊤ ↔ x.upper ≤ y.lower := by
  constructor
  · intro heq
    have hlow : ((lukasiewiczImp x y).lower : ℝ) = 1 :=
      congrArg (fun z : IntervalNumber ↦ (z.lower : ℝ)) heq
    rw [lukasiewiczImp_lower_coe, min_eq_left_iff] at hlow; exact Subtype.mk_le_mk.mpr (by linarith)
  · intro hle
    have hlow : (x.lower : ℝ) ≤ (y.upper : ℝ) := (Subtype.coe_le_coe.mpr x.lower_le_upper).trans
      ((hle : (x.upper : ℝ) ≤ y.lower).trans (Subtype.coe_le_coe.mpr y.lower_le_upper))
    apply FuzzySet.IntervalTruth.ext <;> apply Subtype.ext <;>
      simp only [lukasiewiczImp_lower_coe, lukasiewiczImp_upper_coe,
        FuzzySet.IntervalTruth.lower_top, FuzzySet.IntervalTruth.upper_top,
        Set.Icc.coe_top, min_eq_left_iff] <;> linarith [show (x.upper : ℝ) ≤ y.lower from hle]

/-- `lukasiewiczImp x y = ⊤` implies `x ≤ y`. -/
theorem lukasiewiczImp_eq_top_imp_le {x y : IntervalNumber} (h : lukasiewiczImp x y = ⊤) :
    x ≤ y := by
  have hle : x.upper ≤ y.lower := (lukasiewiczImp_eq_top_iff x y).mp h
  exact FuzzySet.IntervalTruth.le_iff.mpr ⟨x.lower_le_upper.trans hle, hle.trans y.lower_le_upper⟩

/-- Endpointwise Łukasiewicz residuum on `D[0, 1]` built from `lukasiewiczImplication`. -/
noncomputable def lukasiewiczResiduumImp (x y : IntervalNumber) : IntervalNumber where
  lower := lukasiewiczImplication x.lower y.lower ⊓ lukasiewiczImplication x.upper y.upper
  upper := lukasiewiczImplication x.upper y.upper
  lower_le_upper := inf_le_right

/-- `lukasiewiczResiduumImp x y = ⊤` holds if and only if `x ≤ y`. -/
theorem lukasiewiczResiduumImp_eq_top_iff (x y : IntervalNumber) :
    lukasiewiczResiduumImp x y = ⊤ ↔ x ≤ y := by
  have hunit := hasOrderingProperty_lukasiewiczImplication
  rw [FuzzySet.IntervalTruth.ext_iff, FuzzySet.IntervalTruth.lower_top,
    FuzzySet.IntervalTruth.upper_top]
  change (lukasiewiczImplication x.lower y.lower ⊓ lukasiewiczImplication x.upper y.upper = 1 ∧
    lukasiewiczImplication x.upper y.upper = 1) ↔ x ≤ y
  refine ⟨fun ⟨hl, hu⟩ ↦ FuzzySet.IntervalTruth.le_iff.mpr
    ⟨(hunit _ _).mp (le_antisymm (unitInterval.le_one _) (hl ▸ inf_le_left)), (hunit _ _).mp hu⟩,
    fun hxy ↦ ?_⟩
  rcases FuzzySet.IntervalTruth.le_iff.mp hxy with ⟨h1, h2⟩
  rw [(hunit _ _).mpr h1, (hunit _ _).mpr h2, inf_idem]; exact ⟨rfl, rfl⟩

private lemma le_godelImplication_iff (u v w : unitInterval) :
    w ≤ godelImplication u v ↔ u ⊓ w ≤ v := by
  classical rw [godelImplication_apply]; split_ifs with huv
  · exact ⟨fun _ ↦ inf_le_left.trans huv, fun _ ↦ unitInterval.le_one w⟩
  · exact ⟨fun hw ↦ inf_le_right.trans hw, fun hinf ↦ (min_le_iff.mp hinf).resolve_left huv⟩

/-- Interval-valued Gödel residuum `I_g(α, β)` on `D[0, 1]`, realizing the complete Heyting
implication residual to `⊓` via `godelImplication`. -/
noncomputable def godelResiduumImp (x y : IntervalNumber) : IntervalNumber where
  lower := godelImplication x.lower y.lower ⊓ godelImplication x.upper y.upper
  upper := godelImplication x.upper y.upper
  lower_le_upper := inf_le_right

/-- Universal Heyting residuation law `z ≤ godelResiduumImp x y ↔ x ⊓ z ≤ y` on `D[0, 1]`. -/
theorem le_godelResiduumImp_iff (x y z : IntervalNumber) :
    z ≤ godelResiduumImp x y ↔ x ⊓ z ≤ y := by
  simp only [FuzzySet.IntervalTruth.le_iff, godelResiduumImp, le_inf_iff, le_godelImplication_iff,
    FuzzySet.IntervalTruth.lower_inf, FuzzySet.IntervalTruth.upper_inf]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (inf_le_inf_left x.upper z.lower_le_upper).trans h2⟩, h2⟩⟩

/-- Specialization of `le_godelResiduumImp_iff` at `z = halfInterval`. -/
theorem half_le_godelResiduumImp_iff (x y : IntervalNumber) :
    halfInterval ≤ godelResiduumImp x y ↔ x ⊓ halfInterval ≤ y :=
  le_godelResiduumImp_iff x y halfInterval

/-- Literal interval-piecewise Gödel implication `if x ≤ y then ⊤ else y` on `D[0, 1]`. -/
noncomputable def piecewiseGodelImp (x y : IntervalNumber) : IntervalNumber := by
  classical exact if x ≤ y then ⊤ else y

/-- Characterization of `halfInterval ≤ piecewiseGodelImp x y`. -/
theorem half_le_piecewiseGodelImp_iff (x y : IntervalNumber) :
    halfInterval ≤ piecewiseGodelImp x y ↔ x ≤ y ∨ halfInterval ≤ y := by
  classical simp only [piecewiseGodelImp]; split_ifs with hxy
  · exact ⟨fun _ ↦ Or.inl hxy, fun _ ↦ le_top⟩
  · exact ⟨fun hy ↦ Or.inr hy, fun h ↦ h.resolve_left hxy⟩

/-- Interval-valued contraposition of Gödel implication `I_{cg}(α, β) = I_g(1 - β, 1 - α)` on
`D[0, 1]`. -/
noncomputable def contraGodelResiduumImp (x y : IntervalNumber) : IntervalNumber :=
  godelResiduumImp (intervalNeg y) (intervalNeg x)

/-- Universal characterization `z ≤ contraGodelResiduumImp x y ↔ x ≤ y ⊔ intervalNeg z`. -/
theorem le_contraGodelResiduumImp_iff (x y z : IntervalNumber) :
    z ≤ contraGodelResiduumImp x y ↔ x ≤ y ⊔ intervalNeg z := by
  rw [contraGodelResiduumImp, le_godelResiduumImp_iff,
    ← FuzzySet.IntervalTruth.unitCompl_le_unitCompl (x := y ⊔ intervalNeg z) (y := x),
    FuzzySet.IntervalTruth.unitCompl_sup, FuzzySet.IntervalTruth.unitCompl_unitCompl]

/-- Specialization of `le_contraGodelResiduumImp_iff` at `z = halfInterval`. -/
theorem half_le_contraGodelResiduumImp_iff (x y : IntervalNumber) :
    halfInterval ≤ contraGodelResiduumImp x y ↔ x ≤ y ⊔ halfInterval := by
  rw [le_contraGodelResiduumImp_iff, intervalNeg_halfInterval]

/-- Literal interval-piecewise contrapositive Gödel implication
`if x ≤ y then ⊤ else intervalNeg x` on `D[0, 1]`. -/
noncomputable def piecewiseContraGodelImp (x y : IntervalNumber) : IntervalNumber := by
  classical exact if x ≤ y then ⊤ else intervalNeg x

/-- Characterization of `halfInterval ≤ piecewiseContraGodelImp x y`. -/
theorem half_le_piecewiseContraGodelImp_iff (x y : IntervalNumber) :
    halfInterval ≤ piecewiseContraGodelImp x y ↔ x ≤ y ∨ x ≤ halfInterval := by
  classical simp only [piecewiseContraGodelImp]; split_ifs with hxy
  · exact ⟨fun _ ↦ Or.inl hxy, fun _ ↦ le_top⟩
  · conv_lhs => rw [← intervalNeg_halfInterval]
    rw [FuzzySet.IntervalTruth.unitCompl_le_unitCompl]
    exact ⟨fun hx ↦ Or.inr hx, fun h ↦ h.resolve_left hxy⟩

/-- Interval-valued Gaines–Rescher implication `I_{gr}(α, β) = ⊤` if `α ≤ β` else `⊥` on
`D[0, 1]`, corresponding to `rescherImplication` on `unitInterval`. -/
noncomputable def gainesRescherImp (x y : IntervalNumber) : IntervalNumber := by
  classical exact if x ≤ y then ⊤ else ⊥

/-- Literal interval-piecewise Gaines–Rescher implication `if x ≤ y then ⊤ else ⊥` on
`D[0, 1]`. -/
noncomputable def piecewiseGainesRescherImp (x y : IntervalNumber) : IntervalNumber := by
  classical exact if x ≤ y then ⊤ else ⊥

/-- `gainesRescherImp` coincides definitionally with `piecewiseGainesRescherImp`. -/
theorem gainesRescherImp_eq_piecewise : gainesRescherImp = piecewiseGainesRescherImp := by rfl

/-- Characterization of `z ≤ gainesRescherImp x y` for any `⊥ < z`. -/
theorem le_gainesRescherImp_iff_of_bot_lt {z : IntervalNumber} (hz : ⊥ < z)
    (x y : IntervalNumber) : z ≤ gainesRescherImp x y ↔ x ≤ y := by
  classical simp only [gainesRescherImp]; split_ifs with hxy
  · exact ⟨fun _ ↦ hxy, fun _ ↦ le_top⟩
  · exact ⟨fun hle ↦ absurd (hle.trans bot_le) (not_le_of_gt hz), fun h ↦ absurd h hxy⟩

/-- Specialization of `le_gainesRescherImp_iff_of_bot_lt` at `z = halfInterval`. -/
theorem half_le_gainesRescherImp_iff (x y : IntervalNumber) :
    halfInterval ≤ gainesRescherImp x y ↔ x ≤ y :=
  le_gainesRescherImp_iff_of_bot_lt bot_lt_halfInterval x y

/-- Interval-valued Kleene–Dienes implication `I_b(α, β)` lifted from `kleeneDienesImplication`. -/
noncomputable def kleeneDienesImp : IntervalImpOp :=
  liftUnitImpOp kleeneDienesImplication
    (mono_of_isFuzzyImplication isFuzzyImplication_kleeneDienesImplication)

/-- `kleeneDienesImp x y = intervalNeg x ⊔ y` on `D[0, 1]`. -/
theorem kleeneDienesImp_eq_sup (x y : IntervalNumber) :
    kleeneDienesImp x y = intervalNeg x ⊔ y := by
  apply FuzzySet.IntervalTruth.ext <;> apply Subtype.ext <;>
    simp only [kleeneDienesImp, liftUnitImpOp_lower, liftUnitImpOp_upper,
      kleeneDienesImplication_apply, FuzzySet.IntervalTruth.lower_sup,
      FuzzySet.IntervalTruth.upper_sup, FuzzySet.IntervalTruth.lower_unitCompl,
      FuzzySet.IntervalTruth.upper_unitCompl]

/-- Interval-valued Goguen implication `I_{gg}(α, β)` lifted from `goguenImplication`. -/
noncomputable def goguenImp : IntervalImpOp :=
  liftUnitImpOp goguenImplication (mono_of_isFuzzyImplication isFuzzyImplication_goguenImplication)

/-! ### Section 2: Interval-Valued Fuzzifying Hyperideals (Definition 5.1 and Remark) -/

/-- Definition 5.1 (`\label{16}`, lines 673–680): an interval-valued fuzzy set `A` on a Krasner
`(m, n)`-hyperring `R` is an $n$-ary interval-valued fuzzifying hyperideal if all three hyperideal
implications evaluate to `⊤ = [1, 1]` under the Łukasiewicz implication `lukasiewiczImp`. -/
def IsFuzzifyingHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : Prop :=
  (∀ a : Fin m → R, lukasiewiczImp (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
    (fun i ↦ A (a i))) (sInf (A '' CanonicalMAryHypergroup.hadd a)) = ⊤) ∧
  (∀ b : R, lukasiewiczImp (A b) (A (-b)) = ⊤) ∧
  (∀ b : Fin n → R, lukasiewiczImp (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
    (fun j ↦ A (b j))) (A (KrasnerMNHyperring.hmul m b)) = ⊤)

/-- Definitional unfolding of `IsFuzzifyingHyperideal`. -/
lemma isFuzzifyingHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (A : IntervalFuzzySet R) : IsFuzzifyingHyperideal (m := m) (n := n) A =
      ((∀ a : Fin m → R, lukasiewiczImp (Finset.univ.inf'
        (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)))
        (sInf (A '' CanonicalMAryHypergroup.hadd a)) = ⊤) ∧
      (∀ b : R, lukasiewiczImp (A b) (A (-b)) = ⊤) ∧
      (∀ b : Fin n → R, lukasiewiczImp (Finset.univ.sup'
        (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)))
        (A (KrasnerMNHyperring.hmul m b)) = ⊤)) := by rfl

/-- Characterization of `IsFuzzifyingHyperideal`. -/
@[grind =] lemma isFuzzifyingHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} : IsFuzzifyingHyperideal (m := m) (n := n) A ↔
      (∀ a : Fin m → R, lukasiewiczImp (Finset.univ.inf'
        (finAddNonempty (m := m) (n := n) (R := R)) (fun i ↦ A (a i)))
        (sInf (A '' CanonicalMAryHypergroup.hadd a)) = ⊤) ∧
      (∀ b : R, lukasiewiczImp (A b) (A (-b)) = ⊤) ∧
      (∀ b : Fin n → R, lukasiewiczImp (Finset.univ.sup'
        (finMulNonempty (m := m) (n := n) (R := R)) (fun j ↦ A (b j)))
        (A (KrasnerMNHyperring.hmul m b)) = ⊤) := Iff.rfl

/-- Remark (line 681): every interval-valued fuzzifying hyperideal is an ordinary interval-valued
fuzzy hyperideal. -/
theorem IsFuzzifyingHyperideal.toIsIntervalFuzzyHyperideal {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (hA : IsFuzzifyingHyperideal (m := m) (n := n) A) :
    IsIntervalFuzzyHyperideal (m := m) (n := n) A := by
  rw [isFuzzifyingHyperideal_iff] at hA; rw [isIntervalFuzzyHyperideal_iff]
  exact ⟨fun a y hy ↦ (lukasiewiczImp_eq_top_imp_le (hA.1 a)).trans (sInf_le ⟨y, hy, rfl⟩),
   fun b ↦ lukasiewiczImp_eq_top_imp_le (hA.2.1 b), fun b ↦ lukasiewiczImp_eq_top_imp_le (hA.2.2 b)⟩

/-! ### Section 3: $\tilde{t}$-Implication-Based Fuzzy Hyperideals (Def. 5.2 & Cor. 5.3) -/

/-- Parameterized $\tilde{t}$-implication-based interval-valued fuzzy hyperideal with respect
to an arbitrary interval implication operator `I : IntervalImpOp` (Corollary 5.3). -/
def IsGeneralTImplicationHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (I : IntervalImpOp) (t : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  (∀ a : Fin m → R, t ≤ I (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
    (fun i ↦ A (a i))) (sInf (A '' CanonicalMAryHypergroup.hadd a))) ∧
  (∀ b : R, t ≤ I (A b) (A (-b))) ∧
  (∀ b : Fin n → R, t ≤ I (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
    (fun j ↦ A (b j))) (A (KrasnerMNHyperring.hmul m b)))

/-- Definitional unfolding of `IsGeneralTImplicationHyperideal`. -/
lemma isGeneralTImplicationHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (I : IntervalImpOp) (t : IntervalNumber) (A : IntervalFuzzySet R) :
    IsGeneralTImplicationHyperideal (m := m) (n := n) I t A =
      ((∀ a : Fin m → R, t ≤ I (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
        (fun i ↦ A (a i))) (sInf (A '' CanonicalMAryHypergroup.hadd a))) ∧
      (∀ b : R, t ≤ I (A b) (A (-b))) ∧
      (∀ b : Fin n → R, t ≤ I (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
        (fun j ↦ A (b j))) (A (KrasnerMNHyperring.hmul m b)))) := by rfl

/-- Characterization of `IsGeneralTImplicationHyperideal`. -/
@[grind =] lemma isGeneralTImplicationHyperideal_iff {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {I : IntervalImpOp} {t : IntervalNumber} {A : IntervalFuzzySet R} :
    IsGeneralTImplicationHyperideal (m := m) (n := n) I t A ↔
      (∀ a : Fin m → R, t ≤ I (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
        (fun i ↦ A (a i))) (sInf (A '' CanonicalMAryHypergroup.hadd a))) ∧
      (∀ b : R, t ≤ I (A b) (A (-b))) ∧
      (∀ b : Fin n → R, t ≤ I (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
        (fun j ↦ A (b j))) (A (KrasnerMNHyperring.hmul m b))) := Iff.rfl

/-- Definition 5.2 (lines 684–692): `A` is a $\tilde{t}$-implication-based interval-valued
fuzzy hyperideal under `lukasiewiczImp`. -/
def IsTImplicationHyperideal {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (t : IntervalNumber) (A : IntervalFuzzySet R) : Prop :=
  IsGeneralTImplicationHyperideal (m := m) (n := n) lukasiewiczImp t A

/-- Definitional unfolding of `IsTImplicationHyperideal`. -/
lemma isTImplicationHyperideal_def {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (t : IntervalNumber) (A : IntervalFuzzySet R) : IsTImplicationHyperideal (m := m) (n := n) t A
      = IsGeneralTImplicationHyperideal (m := m) (n := n) lukasiewiczImp t A := by rfl

/-- Characterization of `IsTImplicationHyperideal`. -/
@[grind =] lemma isTImplicationHyperideal_iff_general {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {t : IntervalNumber} {A : IntervalFuzzySet R} :
    IsTImplicationHyperideal (m := m) (n := n) t A ↔
      IsGeneralTImplicationHyperideal (m := m) (n := n) lukasiewiczImp t A := Iff.rfl

/-- `IsFuzzifyingHyperideal A` coincides with `IsTImplicationHyperideal ⊤ A`. -/
theorem isFuzzifyingHyperideal_iff_isTImplication_top {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} :
    IsFuzzifyingHyperideal (m := m) (n := n) A ↔
      IsTImplicationHyperideal (m := m) (n := n) ⊤ A := by
  simp only [isFuzzifyingHyperideal_iff, isTImplicationHyperideal_iff_general,
    isGeneralTImplicationHyperideal_iff, top_le_iff]

/-- Corollary 5.3 (lines 693–700): characterization of `IsGeneralTImplicationHyperideal I t A`. -/
theorem isTImplicationHyperideal_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    (I : IntervalImpOp) (t : IntervalNumber) (A : IntervalFuzzySet R) :
    IsGeneralTImplicationHyperideal (m := m) (n := n) I t A ↔
      (∀ a : Fin m → R, t ≤ I (Finset.univ.inf' (finAddNonempty (m := m) (n := n) (R := R))
        (fun i ↦ A (a i))) (sInf (A '' CanonicalMAryHypergroup.hadd a))) ∧
      (∀ b : R, t ≤ I (A b) (A (-b))) ∧
      (∀ b : Fin n → R, t ≤ I (Finset.univ.sup' (finMulNonempty (m := m) (n := n) (R := R))
        (fun j ↦ A (b j))) (A (KrasnerMNHyperring.hmul m b))) := Iff.rfl

/-! ### Section 4: Threshold Characterizations at $[0.5, 0.5]$ (Thm. 5.4 & Cor. 5.5) -/

private lemma le_sInf_image_iff {α : Type*} {S : Set α} {f : α → IntervalNumber}
    {x : IntervalNumber} : x ≤ sInf (f '' S) ↔ ∀ y ∈ S, x ≤ f y :=
  ⟨fun h y hy ↦ h.trans (sInf_le ⟨y, hy, rfl⟩), fun h ↦ le_sInf fun _ ⟨y, hy, hyz⟩ ↦ hyz ▸ h y hy⟩

private lemma sInf_image_sup_right {α : Type*} (S : Set α) (f : α → IntervalNumber)
    (c : IntervalNumber) : sInf ((fun y ↦ f y ⊔ c) '' S) = sInf (f '' S) ⊔ c := by
  rw [FuzzySet.IntervalTruth.sInf_sup_eq]
  refine le_antisymm (le_iInf₂ fun _ ⟨y, hy, hyb⟩ ↦ hyb ▸ sInf_le ⟨y, hy, rfl⟩)
    (le_sInf fun _ ⟨y, hy, hyb⟩ ↦ hyb ▸ iInf₂_le (f y) ⟨y, hy, rfl⟩)

/-- Theorem 5.4(1) (lines 702–703): `gainesRescherImp` characterization at `halfInterval`. -/
theorem half_implication_gainesRescher_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsGeneralTImplicationHyperideal (m := m) (n := n) gainesRescherImp halfInterval A ↔
      IsThresholdFuzzyHyperideal (m := m) (n := n) ⊥ ⊤ A := by
  simp only [isGeneralTImplicationHyperideal_iff, half_le_gainesRescherImp_iff, le_sInf_image_iff,
    isThresholdFuzzyHyperideal_iff_clauses, inf_top_eq, sup_bot_eq]

/-- Theorem 5.4(2) (lines 705–706): `godelResiduumImp` characterization at `halfInterval`. -/
theorem half_implication_godelResiduum_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsGeneralTImplicationHyperideal (m := m) (n := n) godelResiduumImp halfInterval A ↔
      IsThresholdFuzzyHyperideal (m := m) (n := n) ⊥ halfInterval A := by
  simp only [isGeneralTImplicationHyperideal_iff, half_le_godelResiduumImp_iff, le_sInf_image_iff,
    isThresholdFuzzyHyperideal_iff_clauses, sup_bot_eq]

/-- Theorem 5.4(3) (lines 708–709): `contraGodelResiduumImp` characterization at `halfInterval`. -/
theorem half_implication_contraGodelResiduum_iff {m n : ℕ} {R : Type*} [KrasnerMNHyperring m n R]
    {A : IntervalFuzzySet R} :
    IsGeneralTImplicationHyperideal (m := m) (n := n) contraGodelResiduumImp halfInterval A ↔
      IsThresholdFuzzyHyperideal (m := m) (n := n) halfInterval ⊤ A := by
  simp only [isGeneralTImplicationHyperideal_iff, half_le_contraGodelResiduumImp_iff,
    ← sInf_image_sup_right, le_sInf_image_iff, isThresholdFuzzyHyperideal_iff_clauses, inf_top_eq]

/-- Corollary 5.5(1) (lines 715–716): `gainesRescherImp` at `halfInterval` equals ordinary. -/
theorem half_implication_gainesRescher_iff_ordinary {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} :
    IsGeneralTImplicationHyperideal (m := m) (n := n) gainesRescherImp halfInterval A ↔
      IsIntervalFuzzyHyperideal (m := m) (n := n) A := by
  rw [half_implication_gainesRescher_iff, isThresholdFuzzyHyperideal_bot_top_iff]

/-- Corollary 5.5(2) (lines 717–718): `godelResiduumImp` at `halfInterval` equals
`IsInOrQFuzzyHyperidealComparable` when `∀ x, A x ≠ ⊥`. -/
theorem half_implication_godelResiduum_iff_inOrQ_of_comparable {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R} (hne : ∀ x : R, A x ≠ ⊥) :
    IsGeneralTImplicationHyperideal (m := m) (n := n) godelResiduumImp halfInterval A ↔
      IsInOrQFuzzyHyperidealComparable (m := m) (n := n) A := by
  rw [half_implication_godelResiduum_iff, isThresholdFuzzyHyperideal_bot_half_iff,
    isInOrQFuzzyHyperideal_iff_isInOrQHalfBounded_of_comparable hne]

/-- Non-vanishing `(∈, ∈ ∨ q)`-fuzzy hyperideals satisfy `godelResiduumImp` at `halfInterval`. -/
theorem IsInOrQFuzzyHyperideal.toHalfImplicationGodelResiduum {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (h : IsInOrQFuzzyHyperideal (m := m) (n := n) A) (hne : ∀ x : R, A x ≠ ⊥) :
    IsGeneralTImplicationHyperideal (m := m) (n := n) godelResiduumImp halfInterval A :=
  (half_implication_godelResiduum_iff_inOrQ_of_comparable hne).mpr
    h.toIsInOrQFuzzyHyperidealComparable

/-- Corollary 5.5(3), upper-half level characterization under comparability with `halfInterval`. -/
theorem half_implication_contraGodelResiduum_iff_upperHalf_of_comparable {m n : ℕ} {R : Type*}
    [KrasnerMNHyperring m n R] {A : IntervalFuzzySet R}
    (hcomp : ∀ x : R, A x ≤ halfInterval ∨ halfInterval ≤ A x) :
    IsGeneralTImplicationHyperideal (m := m) (n := n) contraGodelResiduumImp halfInterval A ↔
      ∀ s : IntervalNumber, halfInterval < s → (levelSubset A s).Nonempty →
        IsHyperidealMN (m := m) (n := n) (levelSubset A s) := by
  rw [half_implication_contraGodelResiduum_iff, isThresholdFuzzyHyperideal_iff_clauses,
    upperHalf_levelSubset_iff hcomp]; simp only [inf_top_eq]

/-! ### Section 5: Concrete Counterexamples & Non-Vacuity Witness on `Ex44Elem` -/

private def mkI (a b : ℝ) (ha : 0 ≤ a := by norm_num) (hab : a ≤ b := by norm_num)
    (hb : b ≤ 1 := by norm_num) : IntervalNumber := IntervalNumber.ofReal a b ha hab hb
private noncomputable def interval04_05 : IntervalNumber := mkI (2 / 5) (1 / 2)
private noncomputable def interval04_06 : IntervalNumber := mkI (2 / 5) (3 / 5)
private noncomputable def interval05_06 : IntervalNumber := mkI (1 / 2) (3 / 5)
private noncomputable def interval04_04 : IntervalNumber := mkI (2 / 5) (2 / 5)
private noncomputable def interval08_08 : IntervalNumber := mkI (4 / 5) (4 / 5)
private noncomputable def ex44PiecewiseGodelWitness : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 => interval04_05 | _ => interval04_06⟩
private noncomputable def ex44PiecewiseContraGodelWitness : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 => interval04_06 | _ => interval05_06⟩
private noncomputable def ex44Const04 : IntervalFuzzySet Ex44Elem := ⟨fun _ ↦ interval04_04⟩
private noncomputable def ex44PointIdealWitness : IntervalFuzzySet Ex44Elem :=
  ⟨fun | .e0 | .e1 => interval08_08 | .e2 | .e3 => interval04_04⟩

private lemma ex44_hadd_one_one_sInf_le (B : IntervalFuzzySet Ex44Elem) :
    sInf (B '' CanonicalMAryHypergroup.hadd (fun _ : Fin 2 ↦ Ex44Elem.e1)) ≤ B .e0 :=
  sInf_le ⟨.e0, by rw [Ex44Elem.hadd_eq, Ex44Elem.ex44Add_one_one]; exact Set.mem_insert _ _, rfl⟩

/-- Counterexample showing Theorem 5.4(2) fails for `piecewiseGodelImp` on `Ex44Elem`. -/
theorem not_half_implication_piecewiseGodel_iff :
    ¬ (∀ A : IntervalFuzzySet Ex44Elem,
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) piecewiseGodelImp halfInterval A ↔
        IsThresholdFuzzyHyperideal (m := 2) (n := 4) ⊥ halfInterval A) := by
  intro hall
  have hthresh : IsThresholdFuzzyHyperideal (m := 2) (n := 4) ⊥ halfInterval
      ex44PiecewiseGodelWitness := by
    rw [isThresholdFuzzyHyperideal_iff_clauses]
    have hlow : ∀ z : Ex44Elem, interval04_05 ≤ ex44PiecewiseGodelWitness z := fun z ↦ by
      rw [IntervalNumber.le_iff_coe]
      cases z <;> simp [ex44PiecewiseGodelWitness, interval04_05, interval04_06, mkI] <;> norm_num
    have hup : ∀ z : Ex44Elem, ex44PiecewiseGodelWitness z ≤ interval04_06 := fun z ↦ by
      rw [IntervalNumber.le_iff_coe]
      (cases z <;> simp [ex44PiecewiseGodelWitness, interval04_05, interval04_06, mkI]); norm_num
    have hmeet : interval04_06 ⊓ halfInterval ≤ interval04_05 := by
      rw [IntervalNumber.le_iff_coe, FuzzySet.IntervalTruth.lower_inf,
        FuzzySet.IntervalTruth.upper_inf]; simp [interval04_06, interval04_05, mkI]
    refine ⟨fun a y _ ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · simp only [sup_bot_eq]
      exact (inf_le_inf_right _ ((Finset.inf'_le (fun i ↦ ex44PiecewiseGodelWitness (a i))
        (Finset.mem_univ (0 : Fin 2))).trans (hup (a 0)))).trans (hmeet.trans (hlow y))
    · simp only [sup_bot_eq]; exact (inf_le_inf_right _ (hup b)).trans (hmeet.trans (hlow (-b)))
    · simp only [sup_bot_eq]
      exact (inf_le_inf_right _ (Finset.sup'_le (finMulNonempty (R := Ex44Elem) (m := 2) (n := 4))
        (fun j ↦ ex44PiecewiseGodelWitness (b j)) fun j _ ↦ hup (b j))).trans (hmeet.trans (hlow _))
  have himp := ((hall ex44PiecewiseGodelWitness).mpr hthresh).1 (fun _ : Fin 2 ↦ .e1)
  rw [half_le_piecewiseGodelImp_iff, Finset.inf'_const] at himp
  have hsInf := ex44_hadd_one_one_sInf_le ex44PiecewiseGodelWitness
  rcases himp with hle | hhalf
  · have hnum := (IntervalNumber.le_iff_coe.mp (hle.trans hsInf)).2
    simp [ex44PiecewiseGodelWitness, interval04_06, interval04_05, mkI] at hnum; norm_num at hnum
  · have hnum := (IntervalNumber.le_iff_coe.mp (hhalf.trans hsInf)).1
    simp [ex44PiecewiseGodelWitness, interval04_05, mkI] at hnum; norm_num at hnum

/-- Counterexample showing Theorem 5.4(3) fails for `piecewiseContraGodelImp` on `Ex44Elem`. -/
theorem not_half_implication_piecewiseContraGodel_iff :
    ¬ (∀ A : IntervalFuzzySet Ex44Elem,
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) piecewiseContraGodelImp halfInterval A ↔
        IsThresholdFuzzyHyperideal (m := 2) (n := 4) halfInterval ⊤ A) := by
  intro hall
  have hthresh : IsThresholdFuzzyHyperideal (m := 2) (n := 4) halfInterval ⊤
      ex44PiecewiseContraGodelWitness := by
    rw [isThresholdFuzzyHyperideal_iff_clauses]
    have hle_sup : ∀ r z : Ex44Elem, ex44PiecewiseContraGodelWitness r ≤
        ex44PiecewiseContraGodelWitness z ⊔ halfInterval := fun r z ↦ by
      rw [IntervalNumber.le_iff_coe, FuzzySet.IntervalTruth.lower_sup,
        FuzzySet.IntervalTruth.upper_sup]
      cases r <;> cases z <;> simp [ex44PiecewiseContraGodelWitness, interval04_06,
        interval05_06, mkI] <;> norm_num
    refine ⟨fun a y _ ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · simp only [inf_top_eq]
      exact (Finset.inf'_le (fun i ↦ ex44PiecewiseContraGodelWitness (a i))
        (Finset.mem_univ (0 : Fin 2))).trans (hle_sup (a 0) y)
    · simp only [inf_top_eq]; exact hle_sup b (-b)
    · simp only [inf_top_eq]; exact Finset.sup'_le _ _ fun j _ ↦ hle_sup (b j) _
  have himp := ((hall ex44PiecewiseContraGodelWitness).mpr hthresh).1 (fun _ : Fin 2 ↦ .e1)
  rw [half_le_piecewiseContraGodelImp_iff, Finset.inf'_const] at himp
  have hsInf := ex44_hadd_one_one_sInf_le ex44PiecewiseContraGodelWitness
  rcases himp with hle | hhalf
  · have hnum := (IntervalNumber.le_iff_coe.mp (hle.trans hsInf)).1
    simp [ex44PiecewiseContraGodelWitness, interval05_06, interval04_06, mkI] at hnum
    norm_num at hnum
  · have hnum := (IntervalNumber.le_iff_coe.mp hhalf).2
    simp [ex44PiecewiseContraGodelWitness, interval05_06, mkI] at hnum; norm_num at hnum

/-- Counterexample showing Corollary 5.5(2) requires comparable thresholds (`ex44FuzzySet`). -/
theorem not_half_implication_godelResiduum_iff_inOrQ :
    ¬ (∀ A : IntervalFuzzySet Ex44Elem,
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) godelResiduumImp halfInterval A ↔
        IsInOrQFuzzyHyperideal (m := 2) (n := 4) A) := fun hall ↦
  not_isInOrQFuzzyHyperideal_ex44FuzzySet_incomparable <| (hall ex44FuzzySet).mp <|
    half_implication_godelResiduum_iff.mpr
      (isThresholdFuzzyHyperideal_bot_half_iff.mpr ex44FuzzySet_satisfies_half_thresholds)

/-- Counterexample showing Corollary 5.5(3) characterizes upper-half level hyperideals rather than
$(\overline{\in}, \overline{\in \vee q})$-fuzzy hyperideals (`A(x) = [0.4, 0.4]`). -/
theorem not_half_implication_contraGodelResiduum_iff_notMemOrQ :
    ¬ (∀ A : IntervalFuzzySet Ex44Elem,
      (∀ x : Ex44Elem, A x ≤ halfInterval ∨ halfInterval ≤ A x) →
      (IsGeneralTImplicationHyperideal (m := 2) (n := 4) contraGodelResiduumImp halfInterval A ↔
        IsAlphaBetaHyperideal (m := 2) (n := 4) .notInRel .notInOrQRel A)) := by
  intro hall
  have hcomp : ∀ x : Ex44Elem, ex44Const04 x ≤ halfInterval ∨ halfInterval ≤ ex44Const04 x :=
    fun _ ↦ Or.inl (IntervalNumber.le_iff_coe.mpr
      ⟨by simp [ex44Const04, interval04_04, mkI]; norm_num,
       by simp [ex44Const04, interval04_04, mkI]; norm_num⟩)
  have hcontra : IsGeneralTImplicationHyperideal (m := 2) (n := 4) contraGodelResiduumImp
      halfInterval ex44Const04 := by
    rw [half_implication_contraGodelResiduum_iff, isThresholdFuzzyHyperideal_iff_clauses]
    have hle_half : interval04_04 ≤ interval04_04 ⊔ halfInterval := le_sup_left
    refine ⟨fun a _ _ ↦ ?_, fun _ ↦ inf_le_left.trans hle_half, fun _ ↦ ?_⟩
    · simp only [inf_top_eq]
      exact (Finset.inf'_le (fun i ↦ ex44Const04 (a i))
        (Finset.mem_univ (0 : Fin 2))).trans hle_half
    · simp only [inf_top_eq]; exact Finset.sup'_le _ _ fun _ _ ↦ hle_half
  have hnot := (isAlphaBetaHyperideal_iff.mp ((hall ex44Const04 hcomp).mp hcontra)).2.1
    .e0 interval08_08
  have hr_ne : interval08_08 ≠ ⊥ := by
    rw [IntervalNumber.ne_bot_iff]; norm_num [interval08_08, mkI]
  have hnotMem : evalFuzzyRel .notInRel Ex44Elem.e0 interval08_08 ex44Const04 := by
    simp only [evalFuzzyRel_notInRel, notMemIntervalFuzzy_iff, memIntervalFuzzy_iff]
    intro hle; have hnum := (IntervalNumber.le_iff_coe.mp hle).1
    simp [ex44Const04, interval08_08, interval04_04, mkI] at hnum; norm_num at hnum
  have hres := hnot hr_ne hnotMem
  simp only [evalFuzzyRel_notInOrQRel, notMemOrQ_iff, memOrQ_iff, qCoincident_iff,
    intervalAddGtOne_def] at hres
  exact hres (Or.inr ⟨by norm_num [ex44Const04, interval04_04, interval08_08, mkI],
    by norm_num [ex44Const04, interval04_04, interval08_08, mkI]⟩)

/-- Unconditional non-vacuity witness: `Ex44Elem` is a nontrivial Krasner `(2, 4)`-hyperring
admitting a proper, non-vanishing, `halfInterval`-comparable point-interval fuzzy set satisfying
`IsFuzzifyingHyperideal` as well as `IsGeneralTImplicationHyperideal` for `gainesRescherImp`,
`godelResiduumImp`, and `contraGodelResiduumImp` at `halfInterval`. -/
theorem exists_implication_hyperideal_witness :
    ∃ (R : Type) (_ : Nontrivial R) (_ : KrasnerMNHyperring 2 4 R) (A : IntervalFuzzySet R),
      IsProperIntervalFuzzySet A ∧ (∀ x : R, A x ≠ ⊥) ∧
      (∀ x : R, A x ≤ halfInterval ∨ halfInterval ≤ A x) ∧
      IsFuzzifyingHyperideal (m := 2) (n := 4) A ∧
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) gainesRescherImp halfInterval A ∧
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) godelResiduumImp halfInterval A ∧
      IsGeneralTImplicationHyperideal (m := 2) (n := 4) contraGodelResiduumImp halfInterval A := by
  have hbot : ∀ x : Ex44Elem, ex44PointIdealWitness x ≠ ⊥ := fun x ↦ IntervalNumber.ne_bot_iff.mpr
    (by cases x <;> simp [ex44PointIdealWitness, interval08_08, interval04_04, mkI])
  have hcomp : ∀ x : Ex44Elem,
      ex44PointIdealWitness x ≤ halfInterval ∨ halfInterval ≤ ex44PointIdealWitness x := fun x ↦ by
    cases x <;> [right; right; left; left] <;> exact IntervalNumber.le_iff_coe.mpr
      ⟨by norm_num [ex44PointIdealWitness, interval08_08, interval04_04, mkI],
       by norm_num [ex44PointIdealWitness, interval08_08, interval04_04, mkI]⟩
  have hle : interval04_04 ≤ interval08_08 := IntervalNumber.le_iff_coe.mpr
    ⟨by norm_num [interval04_04, interval08_08, mkI], by norm_num [interval04_04, interval08_08,
      mkI]⟩
  have hInt : IsIntervalFuzzyHyperideal (m := 2) (n := 4) ex44PointIdealWitness := by
    rw [isIntervalFuzzyHyperideal_iff_levelSubset]; intro s _ ⟨w,
      hw⟩; rw [mem_levelSubset_iff] at hw
    by_cases hs : s ≤ interval04_04
    · rw [show levelSubset ex44PointIdealWitness s = Set.univ from Set.eq_univ_iff_forall.mpr
        fun x ↦ mem_levelSubset_iff.mpr (by cases x <;> first | exact hs | exact hs.trans hle)]
      exact isHyperidealMN_top
    · have hs1 : s ≤ interval08_08 := by cases w <;> first | exact hw | exact absurd hw hs
      rw [show levelSubset ex44PointIdealWitness s = {.e0, .e1} from by
        ext x; cases x <;> simp [mem_levelSubset_iff, ex44PointIdealWitness, hs, hs1]]
      exact Ex44Elem.isHyperidealMN_ex44_pair
  have hpoint : ∀ x : Ex44Elem, (ex44PointIdealWitness x).upper =
      (ex44PointIdealWitness x).lower := fun x ↦ by
    cases x <;> apply Subtype.ext <;> simp [ex44PointIdealWitness, interval08_08, interval04_04,
      mkI]
  have hInt' := isIntervalFuzzyHyperideal_iff.mp hInt
  have hFuzz : IsFuzzifyingHyperideal (m := 2) (n := 4) ex44PointIdealWitness := by
    rw [isFuzzifyingHyperideal_iff]
    refine ⟨fun a ↦ (lukasiewiczImp_eq_top_iff _ _).mpr ?_,
      fun b ↦ (lukasiewiczImp_eq_top_iff _ _).mpr ?_,
      fun b ↦ (lukasiewiczImp_eq_top_iff _ _).mpr ?_⟩
    · have hle_sInf : Finset.univ.inf' (finAddNonempty (m := 2) (n := 4) (R := Ex44Elem))
          (fun i ↦ ex44PointIdealWitness (a i)) ≤
          sInf (ex44PointIdealWitness '' CanonicalMAryHypergroup.hadd a) :=
        le_sInf fun _ ⟨y, hy, hyx⟩ ↦ hyx ▸ hInt'.1 a y hy
      have hsInf_eq : (sInf (ex44PointIdealWitness '' CanonicalMAryHypergroup.hadd a)).upper =
          (sInf (ex44PointIdealWitness '' CanonicalMAryHypergroup.hadd a)).lower := by
        rw [FuzzySet.IntervalTruth.upper_sInf, FuzzySet.IntervalTruth.lower_sInf,
          Set.image_image, Set.image_image]; simp only [hpoint]
      exact (FuzzySet.IntervalTruth.le_iff.mp hle_sInf).2.trans_eq hsInf_eq
    · exact (FuzzySet.IntervalTruth.le_iff.mp (hInt'.2.1 b)).2.trans_eq (hpoint (-b))
    · exact (FuzzySet.IntervalTruth.le_iff.mp (hInt'.2.2 b)).2.trans_eq
        (hpoint (KrasnerMNHyperring.hmul 2 b))
  have hContra : IsGeneralTImplicationHyperideal (m := 2) (n := 4) contraGodelResiduumImp
      halfInterval ex44PointIdealWitness := by
    rw [half_implication_contraGodelResiduum_iff, isThresholdFuzzyHyperideal_iff_clauses]
    exact ⟨fun a y hy ↦ inf_le_left.trans ((hInt'.1 a y hy).trans le_sup_left),
      fun b ↦ inf_le_left.trans ((hInt'.2.1 b).trans le_sup_left),
      fun b ↦ inf_le_left.trans ((hInt'.2.2 b).trans le_sup_left)⟩
  exact ⟨Ex44Elem, ⟨.e0, .e1, by decide⟩, inferInstance, ex44PointIdealWitness,
    isProperIntervalFuzzySet_iff.mpr ⟨.e0, .e2, fun heq ↦ by
      simpa [ex44PointIdealWitness, interval08_08, interval04_04, mkI] using
        congrArg (fun z : IntervalNumber ↦ (z.lower : ℝ)) heq⟩,
    hbot, hcomp, hFuzz, half_implication_gainesRescher_iff_ordinary.mpr hInt,
    hInt.toIsInOrQFuzzyHyperideal.toHalfImplicationGodelResiduum hbot, hContra⟩

end Papers.arxiv_2208_14190

end
