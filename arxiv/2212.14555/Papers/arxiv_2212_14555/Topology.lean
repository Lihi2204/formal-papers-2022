module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v3),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topology and Limits in Relative Probability Space (`arXiv:2212.14555v3`)

Formalization of Section 9 (`\section{Topology and Limits in Relative Probability Space}`) and the
topological limit-preservation counterpart of `\label{ex:abs_lose_info}` from Max Sklar,
*Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization,
Properties, and Applications* (`main.tex`, `arXiv:2212.14555v3`).

## Main declarations

- `invOdds`, `odds`, `invOddsEquiv`, `invOddsHomeomorph`: the inverse odds homeomorphism
  $\text{odds}^{-1} : \mathbb{M} \to [0, 1]$ (`main.tex:1297–1303`), mapping $0 \mapsto 0$,
  $\infty \mapsto 1$, and $x \mapsto x / (x + 1)$ for $x < \infty$, with `invOdds_inv` relating
  inversion on $\mathbb{M}$ to `unitInterval.symm`.
- `RPFSpace`, `TotalRPF`: the space $\text{RPF}^*(K)$ of all relative probability functions on
  `Fin K` and the subspace $\text{RPF}(K)$ of totally comparable RPFs (`main.tex:1279–1281`).
- `totalRPFToEuclidean`, `totalRPFImage`, `mem_totalRPFImage_iff`: injective embedding of
  `TotalRPF K` into `EuclideanSpace ℝ (Fin K × Fin K)` via `invOdds` and the exact algebraic
  characterization of its image (`main.tex:1287–1303`).
- `isClosed_totalRPFImage`, `mem_totalRPFImage_of_mem_closure`, `isBounded_totalRPFImage`,
  `isCompact_totalRPFImage`, `instTopologicalSpaceTotalRPF`, `instCompactSpaceTotalRPF`:
  topological closedness, boundedness, and Heine–Borel compactness of
  $\text{RPF}(K)$ (`main.tex:1308–1341`).
- `loseInfoTotalRPF`, `loseInfoLimitTotalRPF`, `tendsto_loseInfoTotalRPF`: limit preservation for
  `\label{ex:abs_lose_info}` (`main.tex:333–343, 1273`), showing that the relative probability
  family converges in `TotalRPF 3` as $\varepsilon \to 0^+$ to a boundary point whose $(1, 2)$
  ratio remains $2$.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v3`, Section 9, lines 1270–1342):
  - Section 9.1 (`main.tex:1277–1303`): `RPFSpace`, `TotalRPF`, `invOdds`, `odds`,
    `invOddsHomeomorph`, `totalRPFToEuclidean`, `totalRPFImage`.
  - Section 9.2 (`main.tex:1304–1342`): `mem_totalRPFImage_iff`,
    `isClosed_totalRPFImage`, `mem_totalRPFImage_of_mem_closure`,
    `mem_totalRPFImage_of_forall_ball_inter`, `isBounded_totalRPFImage`, `isCompact_totalRPFImage`,
    `instCompactSpaceTotalRPF`.
  - Limit preservation for `\label{ex:abs_lose_info}` (`main.tex:333–343, 1273–1275`):
    `loseInfoTotalRPF`, `loseInfoLimitTotalRPF`, `tendsto_loseInfoTotalRPF`,
    `tendsto_loseInfoFamily`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal Topology

/-! ### The Inverse Odds Transform (`main.tex:1297–1303`) -/

section InverseOdds

/-- For every `x : ℝ≥0∞`, the quotient `x.toReal / (x.toReal + 1)` lies in `unitInterval`. -/
theorem invOdds_mem_unitInterval (x : ℝ≥0∞) :
    x.toReal / (x.toReal + 1) ∈ unitInterval :=
  ⟨div_nonneg ENNReal.toReal_nonneg
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one)
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one).le⟩

/-- The inverse odds transform $\text{odds}^{-1} : \mathbb{M} \to [0, 1]$, sending
$\infty \mapsto 1$ and finite $x \in [0, \infty)$ to $x / (x + 1)$. -/
noncomputable def invOdds (x : ℝ≥0∞) : unitInterval :=
  @ite unitInterval (x = ⊤) (Classical.propDecidable _) 1
    ⟨x.toReal / (x.toReal + 1), invOdds_mem_unitInterval x⟩

/-- Unfolding formula for `invOdds`. -/
theorem invOdds_def (x : ℝ≥0∞) :
    invOdds x = @ite unitInterval (x = ⊤) (Classical.propDecidable _) 1
      ⟨x.toReal / (x.toReal + 1), invOdds_mem_unitInterval x⟩ := rfl

/-- The inverse odds transform sends `⊤` to `1`. -/
@[simp, grind =] theorem invOdds_top : invOdds ⊤ = 1 :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd rfl h

/-- For finite $x \ne \infty$, `invOdds x` has real value $x / (x + 1)$. -/
theorem coe_invOdds_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    (invOdds x : ℝ) = x.toReal / (x.toReal + 1) := by
  rw [invOdds_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hx]

/-- The inverse odds transform sends `0` to `0`. -/
@[simp, grind =] theorem invOdds_zero : invOdds 0 = 0 := by
  ext; rw [coe_invOdds_of_ne_top ENNReal.zero_ne_top]; simp

/-- The inverse odds transform sends `1` to `1 / 2`. -/
@[simp, grind =] theorem coe_invOdds_one : (invOdds 1 : ℝ) = 1 / 2 := by
  rw [coe_invOdds_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]; norm_num

/-- As a point in `unitInterval`, `invOdds 1` equals `⟨1 / 2, _⟩`. -/
theorem invOdds_one : invOdds 1 = ⟨1 / 2, by norm_num, by norm_num⟩ :=
  Subtype.ext coe_invOdds_one

/-- `invOdds x = 1` if and only if `x = ⊤`. -/
@[simp] theorem invOdds_eq_one_iff {x : ℝ≥0∞} : invOdds x = 1 ↔ x = ⊤ := by
  constructor
  · intro h
    by_contra hx
    have hcoe := congrArg (Subtype.val : unitInterval → ℝ) h
    rw [coe_invOdds_of_ne_top hx, Set.Icc.coe_one] at hcoe
    have hpos : 0 < x.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    rw [div_eq_one_iff_eq hpos.ne'] at hcoe
    linarith
  · rintro rfl; exact invOdds_top

/-- `invOdds x < 1` if and only if `x < ⊤`. -/
theorem invOdds_lt_one_iff {x : ℝ≥0∞} : invOdds x < 1 ↔ x < ⊤ := by
  rw [lt_top_iff_ne_top, unitInterval.lt_one_iff_ne_one, ne_eq, ne_eq, invOdds_eq_one_iff]

/-- `invOdds x = 0` if and only if `x = 0`. -/
@[simp] theorem invOdds_eq_zero_iff {x : ℝ≥0∞} : invOdds x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases htop : x = ⊤
    · subst htop; simp at h
    · have hcoe := congrArg (Subtype.val : unitInterval → ℝ) h
      rw [coe_invOdds_of_ne_top htop, Set.Icc.coe_zero] at hcoe
      have hpos : 0 < x.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
      rw [div_eq_zero_iff] at hcoe
      rcases hcoe with hz | h0
      · exact (ENNReal.toReal_eq_zero_iff x).mp hz |>.resolve_right htop
      · linarith
  · rintro rfl; exact invOdds_zero

/-- Inversion on $\mathbb{M}$ corresponds under `invOdds` to reflection `unitInterval.symm`
($t \mapsto 1 - t$) on $[0, 1]$. -/
theorem invOdds_inv (x : ℝ≥0∞) : invOdds x⁻¹ = unitInterval.symm (invOdds x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · rcases eq_or_ne x ⊤ with rfl | hxtop
    · simp
    · have hinv : x⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hx0
      ext
      rw [coe_invOdds_of_ne_top hinv, unitInterval.coe_symm_eq, coe_invOdds_of_ne_top hxtop,
        ENNReal.toReal_inv]
      have hxpos : 0 < x.toReal := ENNReal.toReal_pos hx0 hxtop
      have hxinv : 0 < (x.toReal)⁻¹ + 1 := add_pos (inv_pos.mpr hxpos) zero_lt_one
      have hx1 : 0 < x.toReal + 1 := add_pos hxpos zero_lt_one
      field_simp
      ring

/-- `invOdds` is strictly monotone on `ℝ≥0∞`. -/
theorem invOdds_strictMono : StrictMono invOdds := by
  intro x y hxy
  have hxtop : x ≠ ⊤ := hxy.ne_top
  rcases eq_or_ne y ⊤ with rfl | hytop
  · rw [invOdds_top]; exact invOdds_lt_one_iff.mpr hxy
  · rw [← Subtype.coe_lt_coe, coe_invOdds_of_ne_top hxtop, coe_invOdds_of_ne_top hytop]
    have hx1 : 0 < x.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    have hy1 : 0 < y.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    rw [div_lt_div_iff₀ hx1 hy1]
    have hlt : x.toReal < y.toReal := ENNReal.toReal_strict_mono hytop hxy
    linarith

/-- The odds transform $\text{odds} : [0, 1] \to \mathbb{M}$, inverse to `invOdds`, sending
$1 \mapsto \infty$ and $t < 1$ to $t / (1 - t)$. -/
noncomputable def odds (t : unitInterval) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (t = 1) (Classical.propDecidable _) ⊤
    (ENNReal.ofReal ((t : ℝ) / (1 - (t : ℝ))))

/-- Unfolding formula for `odds`. -/
theorem odds_def (t : unitInterval) :
    odds t = @ite ℝ≥0∞ (t = 1) (Classical.propDecidable _) ⊤
      (ENNReal.ofReal ((t : ℝ) / (1 - (t : ℝ)))) := rfl

/-- The odds transform sends `1` to `⊤`. -/
@[simp, grind =] theorem odds_one : odds 1 = ⊤ :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd rfl h

/-- For $t \ne 1$, `odds t` equals `ENNReal.ofReal (t / (1 - t))`. -/
theorem odds_of_ne_one {t : unitInterval} (ht : t ≠ 1) :
    odds t = ENNReal.ofReal ((t : ℝ) / (1 - (t : ℝ))) :=
  odds_def t ▸
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h ht

/-- The odds transform sends `0` to `0`. -/
@[simp, grind =] theorem odds_zero : odds 0 = 0 := by
  rw [odds_of_ne_one zero_ne_one]; simp

/-- Alternative quotient form `odds t = ENNReal.ofReal t / ENNReal.ofReal (1 - t)` valid on the
entire unit interval including `t = 1`. -/
theorem odds_eq_ofReal_div (t : unitInterval) :
    odds t = ENNReal.ofReal (t : ℝ) / ENNReal.ofReal (1 - (t : ℝ)) := by
  by_cases ht : t = 1
  · subst ht; simp
  · have hpos : 0 < 1 - (t : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr ht)
    rw [odds_of_ne_one ht, ENNReal.ofReal_div_of_pos hpos]

/-- `odds` is left inverse to `invOdds`. -/
theorem leftInverse_odds_invOdds : Function.LeftInverse odds invOdds := by
  intro x
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · simp
  · have hlt : invOdds x ≠ 1 := (invOdds_eq_one_iff.not).mpr hxtop
    rw [odds_of_ne_one hlt, coe_invOdds_of_ne_top hxtop]
    have hpos : 0 < x.toReal + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    have heq : x.toReal / (x.toReal + 1) / (1 - x.toReal / (x.toReal + 1)) = x.toReal := by
      field_simp; ring
    rw [heq, ENNReal.ofReal_toReal hxtop]

/-- `odds (invOdds x) = x` for every `x : ℝ≥0∞`. -/
@[simp] theorem odds_invOdds (x : ℝ≥0∞) : odds (invOdds x) = x :=
  leftInverse_odds_invOdds x

/-- `odds` is right inverse to `invOdds`. -/
theorem rightInverse_invOdds_odds : Function.RightInverse odds invOdds := by
  intro t
  by_cases ht : t = 1
  · subst ht; simp
  · rw [odds_of_ne_one ht]
    ext
    rw [coe_invOdds_of_ne_top ENNReal.ofReal_ne_top]
    have h1sub : 0 < 1 - (t : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr ht)
    have hr : 0 ≤ (t : ℝ) / (1 - (t : ℝ)) := div_nonneg (unitInterval.nonneg t) h1sub.le
    rw [ENNReal.toReal_ofReal hr]
    have hden : (t : ℝ) / (1 - (t : ℝ)) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos hr zero_lt_one).ne'
    field_simp
    ring

/-- `invOdds (odds t) = t` for every `t : unitInterval`. -/
@[simp] theorem invOdds_odds (t : unitInterval) : invOdds (odds t) = t :=
  rightInverse_invOdds_odds t

/-- Reflection `unitInterval.symm` corresponds under `odds` to inversion on $\mathbb{M}$. -/
theorem odds_symm (t : unitInterval) : odds (unitInterval.symm t) = (odds t)⁻¹ := by
  calc odds (unitInterval.symm t) = odds (unitInterval.symm (invOdds (odds t))) := by
        rw [invOdds_odds]
    _ = odds (invOdds (odds t)⁻¹) := by rw [invOdds_inv]
    _ = (odds t)⁻¹ := odds_invOdds _

/-- Equivalence `ℝ≥0∞ ≃ unitInterval` given by `invOdds` and `odds`. -/
noncomputable def invOddsEquiv : ℝ≥0∞ ≃ unitInterval where
  toFun := invOdds
  invFun := odds
  left_inv := leftInverse_odds_invOdds
  right_inv := rightInverse_invOdds_odds

/-- Forward evaluation of `invOddsEquiv`. -/
@[simp] theorem invOddsEquiv_apply (x : ℝ≥0∞) : invOddsEquiv x = invOdds x := rfl

/-- Inverse evaluation of `invOddsEquiv`. -/
@[simp] theorem invOddsEquiv_symm_apply (t : unitInterval) : invOddsEquiv.symm t = odds t := rfl

/-- Order isomorphism `ℝ≥0∞ ≃o unitInterval` given by `invOdds`. -/
noncomputable def invOddsOrderIso : ℝ≥0∞ ≃o unitInterval where
  toEquiv := invOddsEquiv
  map_rel_iff' := invOdds_strictMono.le_iff_le

/-- `invOdds` is continuous. -/
@[continuity, fun_prop]
theorem continuous_invOdds : Continuous invOdds :=
  OrderIso.continuous invOddsOrderIso

/-- `odds` is continuous. -/
@[continuity, fun_prop]
theorem continuous_odds : Continuous odds :=
  OrderIso.continuous invOddsOrderIso.symm

/-- Homeomorphism `ℝ≥0∞ ≃ₜ unitInterval` establishing $\mathbb{M} \cong [0, 1]$. -/
noncomputable def invOddsHomeomorph : ℝ≥0∞ ≃ₜ unitInterval where
  toEquiv := invOddsEquiv
  continuous_toFun := continuous_invOdds
  continuous_invFun := continuous_odds

/-- Forward evaluation of `invOddsHomeomorph`. -/
@[simp] theorem invOddsHomeomorph_apply (x : ℝ≥0∞) : invOddsHomeomorph x = invOdds x := rfl

/-- Inverse evaluation of `invOddsHomeomorph`. -/
@[simp] theorem invOddsHomeomorph_symm_apply (t : unitInterval) :
    invOddsHomeomorph.symm t = odds t := rfl

end InverseOdds

/-! ### Relative Probability Spaces and Euclidean Embedding (`main.tex:1277–1303`) -/

section Embedding

/-- $\text{RPF}^*(K)$: the space of all relative probability functions on `Fin K`. -/
abbrev RPFSpace (K : ℕ) : Type := RelProbFun (Fin K)

/-- $\text{RPF}(K)$: the space of totally comparable relative probability functions on `Fin K`,
where `P h₁ h₂ ≠ .wildcard` for all `h₁, h₂ : Fin K`. -/
def TotalRPF (K : ℕ) : Type :=
  {P : RelProbFun (Fin K) // ∀ h₁ h₂ : Fin K, P.Comparable h₁ h₂}

namespace TotalRPF

/-- Extensionality for `TotalRPF K`: two totally comparable RPFs are equal iff they agree
pointwise. -/
@[ext]
theorem ext {K : ℕ} {P Q : TotalRPF K} (h : ∀ h₁ h₂ : Fin K, P.1 h₁ h₂ = Q.1 h₁ h₂) : P = Q :=
  Subtype.ext (RelProbFun.ext (funext fun h₁ ↦ funext fun h₂ ↦ h h₁ h₂))

/-- Every pair of outcomes in a `TotalRPF K` is comparable. -/
theorem comparable {K : ℕ} (P : TotalRPF K) (h₁ h₂ : Fin K) : P.1.Comparable h₁ h₂ := P.2 h₁ h₂

/-- No entry of a `TotalRPF K` equals `.wildcard`. -/
theorem ne_wildcard {K : ℕ} (P : TotalRPF K) (h₁ h₂ : Fin K) : P.1 h₁ h₂ ≠ .wildcard :=
  P.2 h₁ h₂

/-- Embedding the projected `ℝ≥0∞` value `(P.1 h₁ h₂).toENNReal` recovers `P.1 h₁ h₂`. -/
@[simp] theorem val_toENNReal {K : ℕ} (P : TotalRPF K) (h₁ h₂ : Fin K) :
    WildcardMagnitude.val (P.1 h₁ h₂).toENNReal = P.1 h₁ h₂ :=
  WildcardMagnitude.val_toENNReal_of_ne_wildcard (P.ne_wildcard h₁ h₂)

/-- On the diagonal, `(P.1 i i).toENNReal = 1`. -/
theorem toENNReal_self {K : ℕ} (P : TotalRPF K) (i : Fin K) :
    (P.1 i i).toENNReal = 1 := by
  rw [P.1.apply_self i, WildcardMagnitude.toENNReal_one]

/-- Reversing arguments inverts the projected `ℝ≥0∞` value. -/
theorem toENNReal_inv {K : ℕ} (P : TotalRPF K) (i j : Fin K) :
    (P.1 i j).toENNReal = ((P.1 j i).toENNReal)⁻¹ := by
  apply WildcardMagnitude.val_injective
  rw [P.val_toENNReal i j, ← WildcardMagnitude.inv_val, P.val_toENNReal j i, P.1.apply_inv i j]

/-- Whenever the product of `(P.1 a b).toENNReal` and `(P.1 b c).toENNReal` is not `0 * ⊤` or
`⊤ * 0`, composition holds as strict equality in `ℝ≥0∞`. -/
theorem toENNReal_comp_of_ne {K : ℕ} (P : TotalRPF K) {a b c : Fin K}
    (h : ¬(((P.1 a b).toENNReal = 0 ∧ (P.1 b c).toENNReal = ⊤) ∨
      ((P.1 a b).toENNReal = ⊤ ∧ (P.1 b c).toENNReal = 0))) :
    (P.1 a c).toENNReal = (P.1 a b).toENNReal * (P.1 b c).toENNReal := by
  apply WildcardMagnitude.val_injective
  rw [P.val_toENNReal a c, ← WildcardMagnitude.val_mul_val_of_ne h, P.val_toENNReal a b,
    P.val_toENNReal b c]
  exact P.1.eq_mul_of_ne_wildcard (by
    rw [← P.val_toENNReal a b, ← P.val_toENNReal b c, WildcardMagnitude.val_mul_val_of_ne h]
    exact WildcardMagnitude.val_ne_wildcard _)

end TotalRPF

/-- Embedding of `TotalRPF K` into `EuclideanSpace ℝ (Fin K × Fin K)` obtained by applying
`invOdds` to each projected entry `(P.1 i j).toENNReal`. -/
noncomputable def totalRPFToEuclidean (K : ℕ) (P : TotalRPF K) :
    EuclideanSpace ℝ (Fin K × Fin K) :=
  (WithLp.equiv 2 (Fin K × Fin K → ℝ)).symm fun ij ↦
    (invOdds (P.1 ij.1 ij.2).toENNReal : ℝ)

/-- Coordinate evaluation of `totalRPFToEuclidean`. -/
theorem totalRPFToEuclidean_apply (K : ℕ) (P : TotalRPF K) (ij : Fin K × Fin K) :
    totalRPFToEuclidean K P ij = (invOdds (P.1 ij.1 ij.2).toENNReal : ℝ) := rfl

/-- Evaluating `totalRPFToEuclidean` given an explicit entry `P.1 i j = m`. -/
theorem totalRPFToEuclidean_apply_eq {K : ℕ} {P : TotalRPF K} {i j : Fin K}
    {m : WildcardMagnitude} (hm : P.1 i j = m) :
    totalRPFToEuclidean K P (i, j) = (invOdds m.toENNReal : ℝ) := by
  rw [totalRPFToEuclidean_apply, hm]

/-- Swapping `(i, j)` to `(j, i)` reflects the Euclidean coordinate across `1 / 2`:
`f (i, j) = 1 - f (j, i)`. -/
theorem totalRPFToEuclidean_swap (K : ℕ) (P : TotalRPF K) (i j : Fin K) :
    totalRPFToEuclidean K P (i, j) = 1 - totalRPFToEuclidean K P (j, i) := by
  rw [totalRPFToEuclidean_apply, totalRPFToEuclidean_apply, P.toENNReal_inv i j, invOdds_inv,
    unitInterval.coe_symm_eq]

/-- `totalRPFToEuclidean` is injective on `TotalRPF K`. -/
theorem totalRPFToEuclidean_injective (K : ℕ) :
    Function.Injective (totalRPFToEuclidean K) := by
  intro P Q hPQ
  ext i j
  have hcoord : (invOdds (P.1 i j).toENNReal : ℝ) = (invOdds (Q.1 i j).toENNReal : ℝ) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin K × Fin K) ↦ v (i, j)) hPQ
    simpa [totalRPFToEuclidean_apply] using h
  have hinv : invOdds (P.1 i j).toENNReal = invOdds (Q.1 i j).toENNReal := Subtype.ext hcoord
  have henn : (P.1 i j).toENNReal = (Q.1 i j).toENNReal := invOddsEquiv.injective hinv
  rw [← P.val_toENNReal i j, ← Q.val_toENNReal i j, henn]

/-- The embedded image of `TotalRPF K` inside `EuclideanSpace ℝ (Fin K × Fin K)`. -/
noncomputable def totalRPFImage (K : ℕ) : Set (EuclideanSpace ℝ (Fin K × Fin K)) :=
  Set.range (totalRPFToEuclidean K)

/-- Unfolding formula for `totalRPFImage`. -/
theorem totalRPFImage_def (K : ℕ) :
    totalRPFImage K = Set.range (totalRPFToEuclidean K) := rfl

end Embedding

/-! ### Closedness and Heine–Borel Compactness (`main.tex:1304–1342`) -/

section Compactness

private theorem odds_pos_of_ne_zero {x : unitInterval} (hx : x ≠ 0) : (0 : ℝ≥0∞) < odds x := by
  rw [odds_eq_ofReal_div]
  exact ENNReal.div_pos
    (ENNReal.ofReal_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hx)).ne' ENNReal.ofReal_ne_top

private theorem totalRPFToEuclidean_comp_eq {u v w : unitInterval}
    (hcomp : WildcardMagnitude.val (odds w) :≅
      WildcardMagnitude.val (odds u) * WildcardMagnitude.val (odds v)) :
    (w : ℝ) * ((u : ℝ) * (v : ℝ) + (1 - (u : ℝ)) * (1 - (v : ℝ))) = (u : ℝ) * (v : ℝ) := by
  by_cases huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hnot : ¬((odds u = 0 ∧ odds v = ⊤) ∨ (odds u = ⊤ ∧ odds v = 0)) := by
      rintro (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩)
      · exact huv (Or.inl ⟨by simpa using congrArg invOdds hu0,
          by simpa using congrArg invOdds hv1⟩)
      · exact huv (Or.inr ⟨by simpa using congrArg invOdds hu1,
          by simpa using congrArg invOdds hv0⟩)
    have hmul : WildcardMagnitude.val (odds u) * WildcardMagnitude.val (odds v) =
        WildcardMagnitude.val (odds u * odds v) :=
      WildcardMagnitude.val_mul_val_of_ne hnot
    rw [hmul] at hcomp
    have hodd : odds w = odds u * odds v :=
      WildcardMagnitude.val_injective
        (WildcardMagnitude.eq_of_matchedBy_of_ne_wildcard hcomp
          (WildcardMagnitude.val_ne_wildcard _))
    by_cases hu0 : u = 0
    · subst hu0
      have hv1 : v ≠ 1 := fun hv ↦ huv (Or.inl ⟨rfl, hv⟩)
      have hw0 : w = 0 := by simpa using congrArg invOdds hodd
      subst hw0; simp
    · by_cases hv0 : v = 0
      · subst hv0
        have hu1 : u ≠ 1 := fun hu ↦ huv (Or.inr ⟨hu, rfl⟩)
        have hw0 : w = 0 := by simpa using congrArg invOdds hodd
        subst hw0; simp
      · by_cases hu1 : u = 1
        · subst hu1
          have hw1 : odds w = ⊤ := by
            rw [hodd, odds_one, ENNReal.top_mul (odds_pos_of_ne_zero hv0).ne']
          have hw1' : w = 1 := by simpa using congrArg invOdds hw1
          subst hw1'; simp
        · by_cases hv1 : v = 1
          · subst hv1
            have hw1 : odds w = ⊤ := by
              rw [hodd, odds_one, ENNReal.mul_top (odds_pos_of_ne_zero hu0).ne']
            have hw1' : w = 1 := by simpa using congrArg invOdds hw1
            subst hw1'; simp
          · have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hu1)
            have h1v : 0 < 1 - (v : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hv1)
            have hw1 : w ≠ 1 := by
              intro hw
              subst hw
              rw [odds_one] at hodd
              have hne : odds u * odds v ≠ ⊤ :=
                ENNReal.mul_ne_top (by rw [odds_of_ne_one hu1]; exact ENNReal.ofReal_ne_top)
                  (by rw [odds_of_ne_one hv1]; exact ENNReal.ofReal_ne_top)
              exact hne hodd.symm
            have h1w : 0 < 1 - (w : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hw1)
            rw [odds_of_ne_one hw1, odds_of_ne_one hu1, odds_of_ne_one hv1] at hodd
            have hur : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg (unitInterval.nonneg u) h1u.le
            have hvr : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) := div_nonneg (unitInterval.nonneg v) h1v.le
            rw [← ENNReal.ofReal_mul hur] at hodd
            have hreal := congrArg ENNReal.toReal hodd
            rw [ENNReal.toReal_ofReal (div_nonneg (unitInterval.nonneg w) h1w.le),
              ENNReal.toReal_ofReal (mul_nonneg hur hvr)] at hreal
            have hden : (u : ℝ) * (v : ℝ) + (1 - (u : ℝ)) * (1 - (v : ℝ)) ≠ 0 := by
              nlinarith [unitInterval.nonneg u, unitInterval.nonneg v]
            field_simp at hreal ⊢
            linarith

private theorem comp_matchedBy_of_euclidean_eq {u v w : unitInterval}
    (heq : (w : ℝ) * ((u : ℝ) * (v : ℝ) + (1 - (u : ℝ)) * (1 - (v : ℝ))) = (u : ℝ) * (v : ℝ)) :
    WildcardMagnitude.val (odds w) :≅
      WildcardMagnitude.val (odds u) * WildcardMagnitude.val (odds v) := by
  by_cases huv : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [odds_zero, odds_one, WildcardMagnitude.val_zero, WildcardMagnitude.val_top,
        WildcardMagnitude.zero_mul_top]
      exact WildcardMagnitude.matchedBy_wildcard _
    · rw [odds_one, odds_zero, WildcardMagnitude.val_top, WildcardMagnitude.val_zero,
        WildcardMagnitude.top_mul_zero]
      exact WildcardMagnitude.matchedBy_wildcard _
  · have hnot : ¬((odds u = 0 ∧ odds v = ⊤) ∨ (odds u = ⊤ ∧ odds v = 0)) := by
      rintro (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩)
      · exact huv (Or.inl ⟨by simpa using congrArg invOdds hu0,
          by simpa using congrArg invOdds hv1⟩)
      · exact huv (Or.inr ⟨by simpa using congrArg invOdds hu1,
          by simpa using congrArg invOdds hv0⟩)
    rw [WildcardMagnitude.val_mul_val_of_ne hnot]
    suffices h : odds w = odds u * odds v by rw [h]
    by_cases hu0 : u = 0
    · subst hu0
      have hv1 : v ≠ 1 := fun hv ↦ huv (Or.inl ⟨rfl, hv⟩)
      have h1v : 0 < 1 - (v : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hv1)
      simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_add] at heq
      have hw0 : (w : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right h1v.ne'
      have hw : w = 0 := Subtype.ext hw0
      subst hw; simp
    · by_cases hv0 : v = 0
      · subst hv0
        have hu1 : u ≠ 1 := fun hu ↦ huv (Or.inr ⟨hu, rfl⟩)
        have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hu1)
        simp only [Set.Icc.coe_zero, mul_zero, sub_zero, mul_one, zero_add] at heq
        have hw0 : (w : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right h1u.ne'
        have hw : w = 0 := Subtype.ext hw0
        subst hw; simp
      · by_cases hu1 : u = 1
        · subst hu1
          have hvpos : (0 : ℝ) < (v : ℝ) := unitInterval.pos_iff_ne_zero.mpr hv0
          simp only [Set.Icc.coe_one, one_mul, sub_self, zero_mul, add_zero] at heq
          have hw1 : (w : ℝ) = 1 := mul_right_cancel₀ hvpos.ne' (by simpa using heq)
          have hw : w = 1 := Subtype.ext hw1
          subst hw
          rw [odds_one, ENNReal.top_mul (odds_pos_of_ne_zero hv0).ne']
        · by_cases hv1 : v = 1
          · subst hv1
            have hupos : (0 : ℝ) < (u : ℝ) := unitInterval.pos_iff_ne_zero.mpr hu0
            simp only [Set.Icc.coe_one, mul_one, sub_self, mul_zero, add_zero] at heq
            have hw1 : (w : ℝ) = 1 := mul_right_cancel₀ hupos.ne' (by simpa using heq)
            have hw : w = 1 := Subtype.ext hw1
            subst hw
            rw [odds_one, ENNReal.mul_top (odds_pos_of_ne_zero hu0).ne']
          · have h1u : 0 < 1 - (u : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hu1)
            have h1v : 0 < 1 - (v : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hv1)
            have hupos : (0 : ℝ) < (u : ℝ) := unitInterval.pos_iff_ne_zero.mpr hu0
            have hvpos : (0 : ℝ) < (v : ℝ) := unitInterval.pos_iff_ne_zero.mpr hv0
            have hw1 : w ≠ 1 := by
              intro hw; subst hw; simp only [Set.Icc.coe_one, one_mul] at heq
              nlinarith
            have h1w : 0 < 1 - (w : ℝ) := sub_pos.mpr (unitInterval.lt_one_iff_ne_one.mpr hw1)
            rw [odds_of_ne_one hw1, odds_of_ne_one hu1, odds_of_ne_one hv1,
              ← ENNReal.ofReal_mul (div_nonneg (unitInterval.nonneg u) h1u.le)]
            congr 1
            field_simp
            linarith

/-- Characterization of the image `totalRPFImage K` inside `EuclideanSpace ℝ (Fin K × Fin K)` by
explicit algebraic constraints on the coordinates `f (i, j)`. -/
theorem mem_totalRPFImage_iff (K : ℕ) (f : EuclideanSpace ℝ (Fin K × Fin K)) :
    f ∈ totalRPFImage K ↔
      (∀ i j : Fin K, f (i, j) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin K, f (i, i) = 1 / 2) ∧
      (∀ i j : Fin K, f (i, j) + f (j, i) = 1) ∧
      (∀ a b c : Fin K,
        f (a, c) * (f (a, b) * f (b, c) + (1 - f (a, b)) * (1 - f (b, c))) =
          f (a, b) * f (b, c)) := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun a b c ↦ ?_⟩
    · rw [totalRPFToEuclidean_apply]; exact (invOdds (P.1 i j).toENNReal).2
    · rw [totalRPFToEuclidean_apply, P.toENNReal_self, coe_invOdds_one]
    · simp only [totalRPFToEuclidean_apply]
      rw [P.toENNReal_inv j i, invOdds_inv, unitInterval.coe_symm_eq]
      ring
    · simp only [totalRPFToEuclidean_apply]
      have hcomp := P.1.apply_comp a b c
      rw [← P.val_toENNReal a c, ← P.val_toENNReal a b, ← P.val_toENNReal b c,
        ← odds_invOdds (P.1 a c).toENNReal, ← odds_invOdds (P.1 a b).toENNReal,
        ← odds_invOdds (P.1 b c).toENNReal] at hcomp
      exact totalRPFToEuclidean_comp_eq hcomp
  · rintro ⟨hIcc, hdiag, hsymm, hcomp⟩
    let u : Fin K → Fin K → unitInterval := fun i j ↦ ⟨f (i, j), hIcc i j⟩
    let P₀ : RelProbFun (Fin K) :=
      { toFun := fun i j ↦ WildcardMagnitude.val (odds (u i j))
        id_axiom := fun i ↦ by
          have hi : u i i = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (hdiag i)
          have h12 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = invOdds 1 := by
            ext; exact coe_invOdds_one.symm
          rw [hi, h12, odds_invOdds, WildcardMagnitude.val_one]
        inv_axiom := fun i j ↦ by
          have hji : u j i = unitInterval.symm (u i j) := by
            ext; simp only [unitInterval.coe_symm_eq, u]; linarith [hsymm i j]
          rw [hji, odds_symm, WildcardMagnitude.inv_val, inv_inv]
        comp_axiom := fun a b c ↦ comp_matchedBy_of_euclidean_eq (hcomp a b c) }
    let P : TotalRPF K := ⟨P₀, fun h₁ h₂ ↦ WildcardMagnitude.val_ne_wildcard _⟩
    refine ⟨P, ?_⟩
    ext ⟨i, j⟩
    rw [totalRPFToEuclidean_apply]
    change (invOdds (WildcardMagnitude.val (odds (u i j))).toENNReal : ℝ) = f (i, j)
    rw [WildcardMagnitude.toENNReal_val, invOdds_odds]

/-- `totalRPFImage K` is a closed subset of `EuclideanSpace ℝ (Fin K × Fin K)`. -/
theorem isClosed_totalRPFImage (K : ℕ) : IsClosed (totalRPFImage K) := by
  have heq : totalRPFImage K =
      (⋂ (i : Fin K) (j : Fin K),
        {f : EuclideanSpace ℝ (Fin K × Fin K) | f (i, j) ∈ Set.Icc 0 1}) ∩
      (⋂ i : Fin K, {f : EuclideanSpace ℝ (Fin K × Fin K) | f (i, i) = 1 / 2}) ∩
      (⋂ (i : Fin K) (j : Fin K),
        {f : EuclideanSpace ℝ (Fin K × Fin K) | f (i, j) + f (j, i) = 1}) ∩
      (⋂ (a : Fin K) (b : Fin K) (c : Fin K),
        {f : EuclideanSpace ℝ (Fin K × Fin K) |
          f (a, c) * (f (a, b) * f (b, c) + (1 - f (a, b)) * (1 - f (b, c))) =
            f (a, b) * f (b, c)}) := by
    ext f
    simp only [mem_totalRPFImage_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  have hcoord : ∀ ij : Fin K × Fin K,
      Continuous (fun f : EuclideanSpace ℝ (Fin K × Fin K) ↦ f ij) :=
    fun ij ↦ (PiLp.continuous_apply 2 (fun _ : Fin K × Fin K ↦ ℝ) ij)
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_Icc.preimage (hcoord (i, j))
  · exact isClosed_iInter fun i ↦ isClosed_eq (hcoord (i, i)) continuous_const
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((hcoord (i, j)).add (hcoord (j, i))) continuous_const
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun c ↦
      isClosed_eq ?_ ((hcoord (a, b)).mul (hcoord (b, c)))
    exact (hcoord (a, c)).mul (((hcoord (a, b)).mul (hcoord (b, c))).add
      ((continuous_const.sub (hcoord (a, b))).mul (continuous_const.sub (hcoord (b, c)))))

/-- Limit-point closure: every point in the closure of
`totalRPFImage K` belongs to `totalRPFImage K`. -/
theorem mem_totalRPFImage_of_mem_closure {K : ℕ} {f : EuclideanSpace ℝ (Fin K × Fin K)}
    (hf : f ∈ closure (totalRPFImage K)) : f ∈ totalRPFImage K :=
  (isClosed_totalRPFImage K).closure_subset hf

/-- Explicit open-ball formulation of `\label{thm:rpf_closed}` (`main.tex:1309–1315`): if every
open ball around `f` intersects `totalRPFImage K`, then `f ∈ totalRPFImage K`. -/
theorem mem_totalRPFImage_of_forall_ball_inter {K : ℕ} {f : EuclideanSpace ℝ (Fin K × Fin K)}
    (hf : ∀ ε : ℝ, 0 < ε → (Metric.ball f ε ∩ totalRPFImage K).Nonempty) :
    f ∈ totalRPFImage K :=
  mem_totalRPFImage_of_mem_closure (Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨g, hgb, hgt⟩ := hf ε hε
    exact ⟨g, hgt, Metric.mem_ball'.mp hgb⟩)

/-- Every point of `totalRPFImage K` lies in the closed ball of radius `K` around `0`. -/
theorem totalRPFImage_subset_closedBall (K : ℕ) :
    totalRPFImage K ⊆ Metric.closedBall 0 (K : ℝ) := by
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right]
  have hIcc := ((mem_totalRPFImage_iff K f).mp hf).1
  have hsq : ‖f‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ ij : Fin K × Fin K, (f ij) ^ 2
        ≤ ∑ _ : Fin K × Fin K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun ij _ ↦ ?_
          have h01 := hIcc ij.1 ij.2
          nlinarith [h01.1, h01.2]
      _ = (K : ℝ) ^ 2 := by simp [sq]
  nlinarith [norm_nonneg f, Nat.cast_nonneg (α := ℝ) K]

/-- `totalRPFImage K` is bounded in `EuclideanSpace ℝ (Fin K × Fin K)`. -/
theorem isBounded_totalRPFImage (K : ℕ) : Bornology.IsBounded (totalRPFImage K) :=
  (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin K × Fin K)))
    (r := (K : ℝ))).subset (totalRPFImage_subset_closedBall K)

/-- `totalRPFImage K` is compact by the Heine–Borel theorem (`main.tex:1331–1341`). -/
theorem isCompact_totalRPFImage (K : ℕ) : IsCompact (totalRPFImage K) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_totalRPFImage K, isBounded_totalRPFImage K⟩

/-- Topology on `TotalRPF K` induced by the Euclidean embedding `totalRPFToEuclidean K`. -/
noncomputable instance instTopologicalSpaceTotalRPF (K : ℕ) : TopologicalSpace (TotalRPF K) :=
  TopologicalSpace.induced (totalRPFToEuclidean K) inferInstance

/-- `totalRPFToEuclidean K` is a topological inducing map. -/
theorem isInducing_totalRPFToEuclidean (K : ℕ) :
    Topology.IsInducing (totalRPFToEuclidean K) := ⟨rfl⟩

/-- `totalRPFToEuclidean K` is a topological embedding. -/
theorem isEmbedding_totalRPFToEuclidean (K : ℕ) :
    Topology.IsEmbedding (totalRPFToEuclidean K) :=
  ⟨isInducing_totalRPFToEuclidean K, totalRPFToEuclidean_injective K⟩

/-- `totalRPFToEuclidean K` is a closed topological embedding. -/
theorem isClosedEmbedding_totalRPFToEuclidean (K : ℕ) :
    Topology.IsClosedEmbedding (totalRPFToEuclidean K) :=
  ⟨isEmbedding_totalRPFToEuclidean K, isClosed_totalRPFImage K⟩

/-- `totalRPFToEuclidean K` is continuous. -/
@[continuity, fun_prop]
theorem continuous_totalRPFToEuclidean (K : ℕ) : Continuous (totalRPFToEuclidean K) :=
  (isInducing_totalRPFToEuclidean K).continuous

/-- `TotalRPF K` is a Hausdorff (`T2Space`) space. -/
instance instT2SpaceTotalRPF (K : ℕ) : T2Space (TotalRPF K) :=
  (isEmbedding_totalRPFToEuclidean K).t2Space

/-- `TotalRPF K` is compact (`main.tex:1335–1341`). -/
instance instCompactSpaceTotalRPF (K : ℕ) : CompactSpace (TotalRPF K) := by
  refine ⟨?_⟩
  rw [(isEmbedding_totalRPFToEuclidean K).isCompact_iff, Set.image_univ]
  exact isCompact_totalRPFImage K

end Compactness

/-! ### Limit Preservation for `ex:abs_lose_info` (`main.tex:333–343, 1273`) -/

section LoseInfoLimit

/-- For `0 < ε ≤ 1`, `RelProbFun.ofPMF (loseInfoPMF hε0.le hε1)` is totally comparable. -/
theorem comparable_ofPMF_loseInfoPMF {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h₁ h₂ : Fin 3) :
    (RelProbFun.ofPMF (loseInfoPMF hε0.le hε1)).Comparable h₁ h₂ := by
  rw [RelProbFun.comparable_iff]
  by_cases h : h₁ = h₂
  · subst h; simp
  · rw [RelProbFun.ofPMF_apply_of_ne _ h, ne_eq, WildcardMagnitude.div_eq_wildcard_iff]
    rintro (h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact WildcardMagnitude.val_ne_wildcard _ h1
    · exact WildcardMagnitude.val_ne_wildcard _ h2
    · have hp1 : loseInfoPMF hε0.le hε1 1 ≠ 0 := by
        rw [loseInfoPMF_one]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hp2 : loseInfoPMF hε0.le hε1 2 ≠ 0 := by
        rw [loseInfoPMF_two]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hz1 := WildcardMagnitude.val_eq_zero.mp h1
      have hz2 := WildcardMagnitude.val_eq_zero.mp h2
      fin_cases h₁ <;> fin_cases h₂ <;> simp_all <;> linarith
    · exact (loseInfoPMF hε0.le hε1).apply_ne_top h₁ (WildcardMagnitude.val_eq_top.mp h1)

/-- The family of totally comparable RPFs on `Fin 3` corresponding to `\label{ex:abs_lose_info}`
for `0 < ε ≤ 1`. -/
noncomputable def loseInfoTotalRPF {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : TotalRPF 3 :=
  ⟨RelProbFun.ofPMF (loseInfoPMF hε0.le hε1), comparable_ofPMF_loseInfoPMF hε0 hε1⟩

/-- Unfolding the underlying `RelProbFun` of `loseInfoTotalRPF`. -/
theorem loseInfoTotalRPF_val {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (loseInfoTotalRPF hε0 hε1).1 = RelProbFun.ofPMF (loseInfoPMF hε0.le hε1) := rfl

/-- For every `0 < ε ≤ 1`, `(loseInfoTotalRPF hε0 hε1).1 1 2 = .val 2`. -/
theorem loseInfoTotalRPF_one_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (loseInfoTotalRPF hε0 hε1).1 1 2 = .val 2 :=
  ofPMF_loseInfoPMF_one_two hε0 hε1

/-- Underlying RPF of the boundary limit of `loseInfoTotalRPF` as `ε → 0⁺`, assigning `0` infinite
relative probability over `{1, 2}` while preserving `P(1, 2) = 2`. -/
noncomputable def loseInfoLimitRPF : RelProbFun (Fin 3) :=
  RelProbFun.extendCertain (0 : Fin 3)
    { toFun := fun a b ↦
        if a.1 = b.1 then 1 else if a.1 = 1 then .val 2 else .val (2 : ℝ≥0∞)⁻¹
      id_axiom := fun a ↦ by simp
      inv_axiom := fun a b ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        fin_cases a <;> fin_cases b <;> simp at ha hb ⊢
      comp_axiom := fun a b c ↦ by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp only [Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
            WildcardMagnitude.matchedBy_iff, ne_eq, not_true_eq_false, not_false_eq_true]
            at ha hb hc ⊢
        all_goals left
        all_goals first
          | exact (mul_one _).symm
          | exact (one_mul _).symm
          | (rw [WildcardMagnitude.val_mul_val_of_ne (by simp),
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), WildcardMagnitude.val_one])
          | (rw [WildcardMagnitude.val_mul_val_of_ne (by simp),
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num), WildcardMagnitude.val_one]) }

/-- `loseInfoLimitRPF` is totally comparable on `Fin 3`. -/
theorem comparable_loseInfoLimitRPF (h₁ h₂ : Fin 3) : loseInfoLimitRPF.Comparable h₁ h₂ := by
  rw [RelProbFun.comparable_iff]
  fin_cases h₁ <;> fin_cases h₂ <;> simp [loseInfoLimitRPF]

/-- The boundary limit of `loseInfoTotalRPF` in `TotalRPF 3` as `ε → 0⁺`. -/
noncomputable def loseInfoLimitTotalRPF : TotalRPF 3 :=
  ⟨loseInfoLimitRPF, comparable_loseInfoLimitRPF⟩

/-- At the boundary limit, `(0, 1)` has relative probability `⊤`. -/
@[simp] theorem loseInfoLimitTotalRPF_zero_one : loseInfoLimitTotalRPF.1 0 1 = ⊤ := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

/-- At the boundary limit, `(0, 2)` has relative probability `⊤`. -/
@[simp] theorem loseInfoLimitTotalRPF_zero_two : loseInfoLimitTotalRPF.1 0 2 = ⊤ := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

/-- At the boundary limit, `(1, 0)` has relative probability `0`. -/
@[simp] theorem loseInfoLimitTotalRPF_one_zero : loseInfoLimitTotalRPF.1 1 0 = 0 := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

/-- At the boundary limit, `(2, 0)` has relative probability `0`. -/
@[simp] theorem loseInfoLimitTotalRPF_two_zero : loseInfoLimitTotalRPF.1 2 0 = 0 := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

/-- At the boundary limit, `(1, 2)` preserves the relative probability `.val 2`! -/
@[simp] theorem loseInfoLimitTotalRPF_one_two : loseInfoLimitTotalRPF.1 1 2 = .val 2 := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

/-- At the boundary limit, `(2, 1)` preserves the relative probability `.val 2⁻¹`. -/
@[simp] theorem loseInfoLimitTotalRPF_two_one :
    loseInfoLimitTotalRPF.1 2 1 = .val (2 : ℝ≥0∞)⁻¹ := by
  simp [loseInfoLimitTotalRPF, loseInfoLimitRPF]

private theorem invOdds_div_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (invOdds (WildcardMagnitude.val (ENNReal.ofReal a) /
      WildcardMagnitude.val (ENNReal.ofReal b)).toENNReal : ℝ) = a / (a + b) := by
  rw [WildcardMagnitude.div_val, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact (ENNReal.ofReal_pos.mpr hb).ne' h
      · exact ENNReal.ofReal_ne_top h)),
    WildcardMagnitude.toENNReal_val, ← ENNReal.ofReal_div_of_pos hb,
    coe_invOdds_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (div_nonneg ha hb.le)]
  have h1 : b ≠ 0 := hb.ne'
  have h2 : a + b ≠ 0 := (add_pos_of_nonneg_of_pos ha hb).ne'
  have h3 : a / b + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (div_nonneg ha hb.le) zero_lt_one).ne'
  field_simp

private theorem loseInfoTotalRPF_one_zero_real {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    totalRPFToEuclidean 3 (loseInfoTotalRPF hε0 hε1.le) (1, 0) =
      ((2 / 3 : ℝ) * ε) / (1 - (1 / 3 : ℝ) * ε) := by
  rw [totalRPFToEuclidean_apply, loseInfoTotalRPF_val,
    RelProbFun.ofPMF_apply_of_ne _ (by decide), loseInfoPMF_one, loseInfoPMF_zero,
    invOdds_div_ofReal (by positivity) (sub_pos.mpr hε1)]
  ring_nf

private theorem loseInfoTotalRPF_two_zero_real {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    totalRPFToEuclidean 3 (loseInfoTotalRPF hε0 hε1.le) (2, 0) =
      ((1 / 3 : ℝ) * ε) / (1 - (2 / 3 : ℝ) * ε) := by
  rw [totalRPFToEuclidean_apply, loseInfoTotalRPF_val,
    RelProbFun.ofPMF_apply_of_ne _ (by decide), loseInfoPMF_two, loseInfoPMF_zero,
    invOdds_div_ofReal (by positivity) (sub_pos.mpr hε1)]
  ring_nf

/-- Any family `f : ℝ → TotalRPF 3` agreeing with `loseInfoTotalRPF` on `(0, 1]` converges in
`TotalRPF 3` as `ε → 0⁺` to `loseInfoLimitTotalRPF` (whose `(1, 2)` value remains `.val 2`). -/
theorem tendsto_loseInfoTotalRPF {f : ℝ → TotalRPF 3}
    (hf : ∀ (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1), f ε = loseInfoTotalRPF h0 h1) :
    Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 loseInfoLimitTotalRPF) := by
  suffices hcoord : ∀ ij : Fin 3 × Fin 3,
      Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) ij) (𝓝[>] (0 : ℝ))
        (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF ij)) by
    rw [(isInducing_totalRPFToEuclidean 3).tendsto_nhds_iff,
      (PiLp.homeomorph 2 (fun _ : Fin 3 × Fin 3 ↦ ℝ)).isInducing.tendsto_nhds_iff,
      tendsto_pi_nhds]
    exact hcoord
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 := Filter.eventually_and.mpr
    ⟨self_mem_nhdsWithin, Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ h.2⟩
  have h10 : Filter.Tendsto (fun ε ↦ ((2 / 3 : ℝ) * ε) / (1 - (1 / 3 : ℝ) * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ((2 / 3 : ℝ) * ε) / (1 - (1 / 3 : ℝ) * ε)) 0 :=
      ContinuousAt.div (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
    simpa using hc.continuousWithinAt.tendsto
  have h20 : Filter.Tendsto (fun ε ↦ ((1 / 3 : ℝ) * ε) / (1 - (2 / 3 : ℝ) * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ ((1 / 3 : ℝ) * ε) / (1 - (2 / 3 : ℝ) * ε)) 0 :=
      ContinuousAt.div (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
    simpa using hc.continuousWithinAt.tendsto
  have hc10 : Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (1, 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (1, 0))) := by
    rw [totalRPFToEuclidean_apply_eq loseInfoLimitTotalRPF_one_zero,
      WildcardMagnitude.toENNReal_zero, invOdds_zero, Set.Icc.coe_zero]
    refine h10.congr' (hev.mono fun ε hε ↦ ?_)
    dsimp only; rw [hf ε hε.1 hε.2.le, loseInfoTotalRPF_one_zero_real hε.1 hε.2]
  have hc20 : Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (2, 0)) (𝓝[>] (0 : ℝ))
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (2, 0))) := by
    rw [totalRPFToEuclidean_apply_eq loseInfoLimitTotalRPF_two_zero,
      WildcardMagnitude.toENNReal_zero, invOdds_zero, Set.Icc.coe_zero]
    refine h20.congr' (hev.mono fun ε hε ↦ ?_)
    dsimp only; rw [hf ε hε.1 hε.2.le, loseInfoTotalRPF_two_zero_real hε.1 hε.2]
  have hc12 : Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (1, 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (1, 2))) := by
    rw [totalRPFToEuclidean_apply_eq loseInfoLimitTotalRPF_one_two]
    refine tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ ?_)
    dsimp only; rw [hf ε hε.1 hε.2.le]
    exact (totalRPFToEuclidean_apply_eq (loseInfoTotalRPF_one_two hε.1 hε.2.le)).symm
  have hdiag : ∀ k : Fin 3, Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (k, k))
      (𝓝[>] (0 : ℝ)) (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (k, k))) := fun k ↦ by
    refine tendsto_const_nhds.congr' (hev.mono fun ε hε ↦ ?_)
    dsimp only; rw [hf ε hε.1 hε.2.le, totalRPFToEuclidean_apply, TotalRPF.toENNReal_self,
      totalRPFToEuclidean_apply, TotalRPF.toENNReal_self]
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · change Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (0, 1)) (𝓝[>] 0)
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (0, 1)))
    simp_rw [totalRPFToEuclidean_swap 3 _ 0 1]; exact tendsto_const_nhds.sub hc10
  · change Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (0, 2)) (𝓝[>] 0)
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (0, 2)))
    simp_rw [totalRPFToEuclidean_swap 3 _ 0 2]; exact tendsto_const_nhds.sub hc20
  · exact hc10
  · exact hdiag 1
  · exact hc12
  · exact hc20
  · change Filter.Tendsto (fun ε ↦ totalRPFToEuclidean 3 (f ε) (2, 1)) (𝓝[>] 0)
      (𝓝 (totalRPFToEuclidean 3 loseInfoLimitTotalRPF (2, 1)))
    simp_rw [totalRPFToEuclidean_swap 3 _ 2 1]; exact tendsto_const_nhds.sub hc12
  · exact hdiag 2

/-- Canonical `ℝ → TotalRPF 3` family extending `loseInfoTotalRPF` outside `(0, 1]` by
`loseInfoLimitTotalRPF`. -/
noncomputable def loseInfoFamily (ε : ℝ) : TotalRPF 3 :=
  @dite (TotalRPF 3) (0 < ε ∧ ε ≤ 1) (Classical.propDecidable _)
    (fun h ↦ loseInfoTotalRPF h.1 h.2) (fun _ ↦ loseInfoLimitTotalRPF)

/-- On `(0, 1]`, `loseInfoFamily ε` agrees with `loseInfoTotalRPF`. -/
theorem loseInfoFamily_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    loseInfoFamily ε = loseInfoTotalRPF hε0 hε1 :=
  dite_eq_left_of_eq_true (eq_true ⟨hε0, hε1⟩)

/-- `loseInfoFamily` converges in `TotalRPF 3` to `loseInfoLimitTotalRPF` as `ε → 0⁺`,
preserving `(1, 2)` relative probability `.val 2`. -/
theorem tendsto_loseInfoFamily :
    Filter.Tendsto loseInfoFamily (𝓝[>] (0 : ℝ)) (𝓝 loseInfoLimitTotalRPF) :=
  tendsto_loseInfoTotalRPF fun _ h0 h1 ↦ loseInfoFamily_eq h0 h1

end LoseInfoLimit

end Papers.arxiv_2212_14555
