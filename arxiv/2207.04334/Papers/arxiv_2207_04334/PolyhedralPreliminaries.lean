module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Body
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Polyhedral Preliminaries for Incremental Gain Estimation

Formalization of Section 3.1 ("Polyhedral Preliminaries") and the redundant-vertex criterion of
Kousoulidis and Forni (`paper.tex`, `arXiv:2207.04334v1`) inside
`Papers.arxiv_2207_04334`:
1. C-sets (`IsCSet`), `ConvexBody` bridge, Minkowski gauge duality, and converse.
2. V-rep (`vRepSet`) and H-rep (`hRepSet`) polyhedra, interior formulas, conic spanning, and polar
   C-set equivalence (`isCSet_hRepSet_transpose_iff`).
3. V-rep gauge (`vRepGauge`), primal/dual LP formulas, and `IsRedundantVertex`.
4. Subdifferential (`euclideanSubdiff`) and Prop. 1 (`euclideanSubdiff_vRepGauge`).
5. Directional derivative (`vRepDirDeriv`) LP duality, chain rule, and trajectory integral.

## Main declarations

- `IsCSet`, `IsCSet.toConvexBody`, `IsCSet.isGauge_gauge`, `IsCSet.setOf_gauge_le_one`,
  `IsCSet.gauge_lt_one_iff_mem_interior`, `IsCSet.gauge_pos_iff`, `IsGauge.isCSet_setOf_le_one`,
  `IsGauge.gauge_setOf_le_one`.
- `vRepSet`, `vRepSet_eq_convexHull_cols`, `interior_vRepSet`, `exists_pos_vRep_zero`,
  `exists_nonneg_mulVec_eq`, `hRepSet`, `interior_hRepSet`, `isCSet_hRepSet_transpose_iff`.
- `vRepGauge`, `isLeast_vRepGauge_primal`, `isGreatest_vRepGauge_dual`, `IsRedundantVertex`,
  `isRedundantVertex_iff_mem_interior`, `convexHull_cols_ne_eq_vRepSet`.
- `euclideanSubdiff`, `subdifferential_dotProductBilin_coe`, `euclideanSubdiff_vRepGauge`.
- `vRepDirDeriv`, `isGreatest_vRepDirDeriv_subdiff`, `isGreatest_vRepDirDeriv_primal`,
  `isLeast_vRepDirDeriv_dual`, `hasDerivWithinAt_vRepGauge_Ioi`,
  `intervalIntegrable_vRepDirDeriv_of_bdd`, `vRepGauge_sub_eq_integral_vRepDirDeriv_of_bdd`,
  `intervalIntegrable_vRepDirDeriv`, `vRepGauge_sub_eq_integral_vRepDirDeriv`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), lines 379–536, 1145–1146:
lines 383–388 (`IsCSet`); `\eqref{eq:V-rep}`–`\eqref{eq:V-rep_int}` (`vRepSet`, `interior_vRepSet`);
`\eqref{eq:psiV_primal}`–`\eqref{eq:psiV_dual}` (`vRepGauge`, `isLeast_vRepGauge_primal`,
`isGreatest_vRepGauge_dual`); `\eqref{eq:H-rep}`–`\eqref{eq:H-rep_int}` (`hRepSet`,
`interior_hRepSet`); lines 489–493 (`isCSet_hRepSet_transpose_iff`); `\eqref{eq:subdiff}`, Prop. 1
(`\label{prop:subdiff-v}`, `euclideanSubdiff_vRepGauge`);
`\eqref{eq:derivative_v}`–`\eqref{eq:derivative_v_dual}` (`isGreatest_vRepDirDeriv_primal`,
`isLeast_vRepDirDeriv_dual`); `\eqref{eq:integral_general}`
(`vRepGauge_sub_eq_integral_vRepDirDeriv`); lines 1145–1146 (`IsRedundantVertex`,
`convexHull_cols_ne_eq_vRepSet`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_04334

open Convex Filter Matrix Set Topology
open scoped Matrix NNReal Pointwise

/-! ### 1. C-sets and Minkowski gauge duality -/

section CSetTVS
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `C` of a real topological vector space is a *C-set* if it is compact, convex, and
contains `0` in its interior. -/
def IsCSet (C : Set E) : Prop := IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C

theorem isCSet_def (C : Set E) :
    IsCSet C = (IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C) := rfl
@[simp, grind =] theorem isCSet_iff {C : Set E} :
    IsCSet C ↔ IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C := Iff.rfl
theorem IsCSet.isCompact {C : Set E} (hC : IsCSet C) : IsCompact C := hC.1
theorem IsCSet.convex {C : Set E} (hC : IsCSet C) : Convex ℝ C := hC.2.1
theorem IsCSet.zero_mem_interior {C : Set E} (hC : IsCSet C) : (0 : E) ∈ interior C := hC.2.2
theorem IsCSet.zero_mem {C : Set E} (hC : IsCSet C) : (0 : E) ∈ C := interior_subset hC.2.2
theorem IsCSet.nonempty {C : Set E} (hC : IsCSet C) : C.Nonempty := ⟨0, hC.zero_mem⟩
theorem IsCSet.absorbent [ContinuousSMul ℝ E] {C : Set E} (hC : IsCSet C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hC.zero_mem_interior)

/-- The Minkowski functional `gauge C` of a C-set is a gauge in the sense of `Convex.IsGauge`. -/
theorem IsCSet.isGauge_gauge [ContinuousSMul ℝ E] {C : Set E} (hC : IsCSet C) :
    IsGauge (gauge C) :=
  ⟨⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (gauge_add_le hC.convex hC.absorbent _ _).trans_eq
    (by rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb])⟩, gauge_nonneg,
    fun _ _ ht ↦ by rw [gauge_smul_of_nonneg ht, smul_eq_mul]⟩

/-- The open unit sublevel set of `gauge C` coincides with `interior C`. -/
theorem IsCSet.gauge_lt_one_iff_mem_interior [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {C : Set E} (hC : IsCSet C) {x : E} : gauge C x < 1 ↔ x ∈ interior C :=
  _root_.gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp hC.zero_mem_interior)

/-- In a Hausdorff real topological vector space, `{x | gauge C x ≤ 1} = C` for every C-set `C`. -/
theorem IsCSet.setOf_gauge_le_one [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {C : Set E} (hC : IsCSet C) : {x : E | gauge C x ≤ 1} = C := by
  ext x; rw [Set.mem_ofPred_eq, gauge_le_one_iff_mem_closure hC.convex
    (mem_interior_iff_mem_nhds.mp hC.zero_mem_interior), hC.isCompact.isClosed.closure_eq]

end CSetTVS

section CSetNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convert a C-set `C` in a real normed space into a `ConvexBody E`. -/
def IsCSet.toConvexBody {C : Set E} (hC : IsCSet C) : ConvexBody E where
  carrier := C; convex' := hC.convex; isCompact' := hC.isCompact; nonempty' := hC.nonempty

@[simp] theorem IsCSet.coe_toConvexBody {C : Set E} (hC : IsCSet C) :
    (hC.toConvexBody : Set E) = C := rfl
/-- Any real normed space containing a C-set is finite-dimensional. -/
theorem IsCSet.finiteDimensional {C : Set E} (hC : IsCSet C) : FiniteDimensional ℝ E :=
  hC.toConvexBody.finiteDimensional_of_zero_mem_interior hC.zero_mem_interior
/-- For a C-set `C` in a real normed space, `0 < gauge C x ↔ x ≠ 0`. -/
theorem IsCSet.gauge_pos_iff {C : Set E} (hC : IsCSet C) {x : E} : 0 < gauge C x ↔ x ≠ 0 :=
  hC.toConvexBody.gauge_pos_iff hC.zero_mem_interior

end CSetNormed

section CSetConverse

/-- For any `ψ` satisfying `Convex.IsGauge`, `gauge {x | ψ x ≤ 1} = ψ`. -/
theorem IsGauge.gauge_setOf_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ψ : E → ℝ} (hψ : IsGauge ψ) : gauge {x : E | ψ x ≤ 1} = ψ := by
  ext x; rw [gauge_def']
  change sInf {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • x ∈ {y : E | ψ y ≤ 1}} = ψ x
  simp only [Set.mem_Ioi, Set.mem_ofPred_eq]
  rcases (hψ.nonneg x).eq_or_lt with h0 | hpos
  · rw [show {r : ℝ | 0 < r ∧ ψ (r⁻¹ • x) ≤ 1} = Set.Ioi 0 from Set.ext fun r ↦ ⟨fun h ↦ h.1,
      fun hr ↦ ⟨hr, by rw [hψ.posHom x (inv_nonneg.mpr hr.le), ← h0, mul_zero]; exact zero_le_one⟩⟩,
      csInf_Ioi, ← h0]
  · rw [show {r : ℝ | 0 < r ∧ ψ (r⁻¹ • x) ≤ 1} = Set.Ici (ψ x) from Set.ext fun r ↦
      ⟨fun ⟨hr, hle⟩ ↦ ((inv_mul_le_iff₀ hr).mp (by rwa [hψ.posHom x (inv_nonneg.mpr hr.le)] at hle)
        ).trans_eq (mul_one r),
       fun hr ↦ ⟨hpos.trans_le hr, by have hrp : 0 < r := hpos.trans_le hr; rw [hψ.posHom x
         (inv_nonneg.mpr hrp.le), inv_mul_le_iff₀ hrp, mul_one]; exact hr⟩⟩, csInf_Ici]

/-- Converse to Minkowski gauge duality: on finite-dimensional `E`, `{x | ψ x ≤ 1}` is a C-set
for any positive-definite gauge `ψ`. -/
theorem IsGauge.isCSet_setOf_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} (hψ : IsGauge ψ) (hpos : ∀ x ≠ 0, 0 < ψ x) :
    IsCSet {x : E | ψ x ≤ 1} := by
  have hcont : Continuous ψ := hψ.continuous_of_finiteDimensional
  have hbdd : Bornology.IsBounded {x : E | ψ x ≤ 1} := by
    by_cases hs : (Metric.sphere (0 : E) 1).Nonempty
    · obtain ⟨u, huS, huMin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hcont.continuousOn
      have hc : 0 < ψ u := hpos u fun h ↦ by
        rw [Metric.mem_sphere, dist_zero_right, h, norm_zero] at huS; exact zero_ne_one huS
      refine isBounded_iff_forall_norm_le.mpr ⟨(ψ u)⁻¹, fun x hx ↦ ?_⟩
      rcases eq_or_ne x 0 with rfl | hx_ne
      · rw [norm_zero]; exact inv_nonneg.mpr hc.le
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        have hmin : ψ u ≤ ψ (‖x‖⁻¹ • x) := huMin (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
        rw [hψ.posHom x (inv_nonneg.mpr hnx.le)] at hmin
        exact (le_inv_comm₀ hc hnx).mp
          (hmin.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (mul_one _)))
    · refine isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact hs ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hlt.ne']⟩
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le hcont continuous_const, hbdd⟩,
    by simpa only [Set.mem_univ, true_and] using hψ.convexOn.convex_le 1,
    mem_interior.mpr ⟨{x : E | ψ x < 1}, fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx),
      isOpen_lt hcont continuous_const, by simp [hψ.map_zero]⟩⟩

end CSetConverse

/-! ### 2. V-rep and H-rep polyhedral sets -/

section VRepSet
variable {n m : Type*} [Fintype m]

/-- The V-representation polyhedral set `{x | ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ 1 ⬝ᵥ p = 1}`. -/
def vRepSet (V : Matrix n m ℝ) : Set (n → ℝ) :=
  {x | ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p = 1}

theorem vRepSet_def (V : Matrix n m ℝ) :
    vRepSet V = {x | ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p = 1} := rfl
@[simp, grind =] theorem mem_vRepSet_iff {V : Matrix n m ℝ} {x : n → ℝ} :
    x ∈ vRepSet V ↔ ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p = 1 := Iff.rfl

private lemma mulVec_eq_sum_smul_cols (V : Matrix n m ℝ) (p : m → ℝ) :
    V *ᵥ p = ∑ j : m, p j • Vᵀ j := by ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma mulVec_dotProduct_eq (V : Matrix n m ℝ) (p : m → ℝ) (h : n → ℝ) [Fintype n] :
    (V *ᵥ p) ⬝ᵥ h = p ⬝ᵥ (Vᵀ *ᵥ h) := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

/-- `vRepSet V` equals the convex hull of the columns `Vᵀ j` of `V`. -/
theorem vRepSet_eq_convexHull_cols (V : Matrix n m ℝ) :
    vRepSet V = convexHull ℝ (Set.range Vᵀ) := by
  classical
  rw [show (Set.range Vᵀ : Set (n → ℝ)) = Set.range (fun j ↦ Vᵀ j) from rfl,
    convexHull_range_eq_exists_affineCombination]
  ext x; simp only [mem_vRepSet_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨p, rfl, hp, hsum⟩
    have h1 : ∑ j : m, p j = 1 := by simpa [one_dotProduct] using hsum
    exact ⟨Finset.univ, p, fun j _ ↦ hp j, h1, by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ h1, mulVec_eq_sum_smul_cols]⟩
  · rintro ⟨s, w, hw, hsum, rfl⟩
    refine ⟨fun j ↦ if j ∈ s then w j else 0, ?_, fun j ↦ by
        dsimp only; split_ifs with h <;> [exact hw _ h; exact le_rfl],
      by simp [one_dotProduct, Finset.sum_ite_mem, hsum]⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, mulVec_eq_sum_smul_cols]
    simp [Finset.sum_ite_mem]

theorem convex_vRepSet (V : Matrix n m ℝ) : Convex ℝ (vRepSet V) := by
  rw [vRepSet_eq_convexHull_cols]; exact convex_convexHull ℝ (Set.range Vᵀ)
theorem isCompact_vRepSet (V : Matrix n m ℝ) : IsCompact (vRepSet V) := by
  rw [vRepSet_eq_convexHull_cols]; exact (Set.finite_range Vᵀ).isCompact_convexHull ℝ
theorem isCSet_vRepSet_iff (V : Matrix n m ℝ) :
    IsCSet (vRepSet V) ↔ (0 : n → ℝ) ∈ interior (vRepSet V) :=
  ⟨fun h ↦ h.zero_mem_interior, fun h ↦ ⟨isCompact_vRepSet V, convex_vRepSet V, h⟩⟩

/-- Interior characterization of a V-rep polyhedral set (`\eqref{eq:V-rep_int}`). -/
theorem interior_vRepSet {V : Matrix n m ℝ} (hV : (interior (vRepSet V)).Nonempty) :
    interior (vRepSet V) =
      {x | ∃ p : m → ℝ, x = V *ᵥ p ∧ (∀ j, 0 < p j) ∧ (1 : m → ℝ) ⬝ᵥ p = 1} := by
  obtain ⟨x₀, hx₀⟩ := hV; obtain ⟨q, hxq, hq0, hq1⟩ := mem_vRepSet_iff.mp (interior_subset hx₀)
  have hm : Nonempty m := by
    by_contra hempty; have : IsEmpty m := not_nonempty_iff.mp hempty; simp at hq1
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx; let b : n → ℝ := V *ᵥ fun _ ↦ (Fintype.card m : ℝ)⁻¹
    have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨δ, hδ, hmem⟩ := TauCeti.radially_internal_of_mem_interior (E := n → ℝ) hx (x - b)
    obtain ⟨r, hr_eq, hr0, hr1⟩ := mem_vRepSet_iff.mp (hmem δ (abs_of_pos hδ).le)
    have h1δ : 0 < 1 + δ := by positivity
    refine ⟨fun j ↦ (1 + δ)⁻¹ * r j + (δ / (1 + δ)) * (Fintype.card m : ℝ)⁻¹, ?_, fun j ↦
      add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.mpr h1δ.le) (hr0 j))
        (mul_pos (div_pos hδ h1δ) (inv_pos.mpr hm_pos)), ?_⟩
    · rw [show x = (1 + δ)⁻¹ • (x + δ • (x - b)) + (δ / (1 + δ)) • b by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp [h1δ.ne']; ring, hr_eq, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]; congr 1
    · simp only [one_dotProduct, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show ∑ j : m, r j = 1 by simpa [one_dotProduct] using hr1, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']; field_simp [h1δ.ne']
  · rintro ⟨p, rfl, hp_pos, hp1⟩
    set pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hp_pos j
    set θ : ℝ := min (1 / 2) (pMin / 2)
    have h1θ : 0 < 1 - θ := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
    let r : m → ℝ := fun j ↦ (p j - θ * q j) / (1 - θ)
    have hr0 : 0 ≤ r := fun j ↦ div_nonneg (by
      have hpj : pMin ≤ p j := Finset.inf'_le p (Finset.mem_univ j)
      have hq1_le : q j ≤ 1 := (Finset.single_le_sum (fun k _ ↦ hq0 k)
        (Finset.mem_univ j)).trans_eq (by simpa [one_dotProduct] using hq1)
      linarith [(mul_le_mul_of_nonneg_right (min_le_right (1 / 2) _) (hq0 j)).trans
        ((mul_le_mul_of_nonneg_left hq1_le (half_pos hpMin_pos).le).trans_eq (mul_one _))]) h1θ.le
    have hr1 : (1 : m → ℝ) ⬝ᵥ r = 1 := by
      simp only [r, one_dotProduct, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ j : m, p j = 1 by simpa [one_dotProduct] using hp1,
        show ∑ j : m, q j = 1 by simpa [one_dotProduct] using hq1, mul_one, div_self h1θ.ne']
    exact (show V *ᵥ p = θ • x₀ + (1 - θ) • (V *ᵥ r) by
      rw [hxq, ← mulVec_smul, ← mulVec_smul, ← mulVec_add]; congr 1; ext j
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [h1θ.ne']; ring) ▸
      (convex_vRepSet V).combo_interior_self_mem_interior hx₀ ⟨r, rfl, hr0, hr1⟩
        (lt_min (by norm_num) (half_pos hpMin_pos)) h1θ.le (add_sub_cancel θ 1)

theorem exists_pos_vRep_zero {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) :
    ∃ q : m → ℝ, (∀ j, 0 < q j) ∧ V *ᵥ q = 0 ∧ (1 : m → ℝ) ⬝ᵥ q = 1 :=
  let ⟨q, hq_eq, hq_pos, hq1⟩ := (interior_vRepSet ⟨0, hV⟩).subset hV; ⟨q, hq_pos, hq_eq.symm, hq1⟩

theorem exists_nonneg_mulVec_eq {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (x : n → ℝ) : ∃ p : m → ℝ, 0 ≤ p ∧ V *ᵥ p = x := by
  obtain ⟨t, ht, hxt⟩ :=
    (absorbent_nhds_zero (𝕜 := ℝ) (mem_interior_iff_mem_nhds.mp hV) x).exists_pos
  obtain ⟨q, hq_eq, hq0, _⟩ := mem_vRepSet_iff.mp ((Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne' _ _
    ).mp (hxt t (Real.norm_of_nonneg ht.le).ge rfl))
  exact ⟨t • q, fun j ↦ mul_nonneg ht.le (hq0 j),
    by rw [mulVec_smul, ← hq_eq, smul_inv_smul₀ ht.ne']⟩

end VRepSet

section HRepSet

/-- The H-representation polyhedral set `{x : n → ℝ | H *ᵥ x ≤ 1}` defined by `H : Matrix m n ℝ`.
-/
def hRepSet {m n : Type*} [Fintype n] (H : Matrix m n ℝ) : Set (n → ℝ) := {x | H *ᵥ x ≤ 1}

theorem hRepSet_def {m n : Type*} [Fintype n] (H : Matrix m n ℝ) :
    hRepSet H = {x | H *ᵥ x ≤ 1} := rfl
@[simp, grind =] theorem mem_hRepSet_iff {m n : Type*} [Fintype n] {H : Matrix m n ℝ}
    {x : n → ℝ} : x ∈ hRepSet H ↔ H *ᵥ x ≤ 1 := Iff.rfl
theorem hRepSet_eq_matrixPolyhedron {m n : Type*} [Fintype n] (H : Matrix m n ℝ) :
    hRepSet H = matrixPolyhedron H 1 := by ext x; simp
theorem convex_hRepSet {m n : Type*} [Fintype n] (H : Matrix m n ℝ) : Convex ℝ (hRepSet H) := by
  rw [hRepSet_eq_matrixPolyhedron]; exact convex_matrixPolyhedron H 1
theorem isClosed_hRepSet {m n : Type*} [Fintype n] (H : Matrix m n ℝ) : IsClosed (hRepSet H) := by
  rw [hRepSet_eq_matrixPolyhedron]; exact isClosed_matrixPolyhedron H 1

/-- Every finite H-rep set `hRepSet H` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_hRepSet {m n : Type*} [Finite m] [Fintype n] (H : Matrix m n ℝ) :
    TauCeti.IsConvexPolyhedron (hRepSet H) := by
  let g (j : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ (H *ᵥ x) j - 1, linear := LinearMap.proj j ∘ₗ H.mulVecLin,
      map_vadd' := fun x v ↦ by simp [Matrix.mulVec_add]; ring,
      cont := by change Continuous fun x : n → ℝ ↦ (∑ i : n, H j i * x i) - 1; fun_prop }
  rw [show hRepSet H = {x : n → ℝ | ∀ j : m, g j x ≤ 0} by ext x; simp [g, Pi.le_def]]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Unconditional interior formula for H-rep polyhedral sets (`\eqref{eq:H-rep_int}`):
`interior (hRepSet H) = {x | ∀ j, (H *ᵥ x) j < 1}`. -/
theorem interior_hRepSet {m n : Type*} [Finite m] [Fintype n] (H : Matrix m n ℝ) :
    interior (hRepSet H) = {x | ∀ j, (H *ᵥ x) j < 1} := by
  have hopen : IsOpen {x : n → ℝ | ∀ j : m, (H *ᵥ x) j < 1} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (by
      change Continuous fun x : n → ℝ ↦ ∑ i : n, H j i * x i; fun_prop) continuous_const
  refine Subset.antisymm ?_ (interior_maximal (fun x hx j ↦ (hx j).le) hopen)
  intro x hx j; refine lt_of_le_of_ne (interior_subset hx j) fun heq ↦ ?_
  have hHj_ne : H j ≠ 0 := fun h0 ↦ by
    have hmul : (H *ᵥ x) j = H j ⬝ᵥ x := rfl; rw [h0, zero_dotProduct] at hmul; linarith
  have hpos : 0 < (H *ᵥ H j) j := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hHj_ne))
  obtain ⟨r, hr, hmem⟩ := TauCeti.radially_internal_of_mem_interior (E := n → ℝ) hx (H j)
  have hle : (H *ᵥ (x + r • H j)) j ≤ 1 := hmem r (abs_of_pos hr).le j
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq] at hle; nlinarith

theorem zero_mem_interior_hRepSet {m n : Type*} [Finite m] [Fintype n] (H : Matrix m n ℝ) :
    (0 : n → ℝ) ∈ interior (hRepSet H) := by rw [interior_hRepSet]; intro j; simp [zero_lt_one]

end HRepSet

section PolarCSet
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma dotProduct_le_one_of_mem_hRepSet {V : Matrix n m ℝ} {h x : n → ℝ}
    (hh : h ∈ hRepSet Vᵀ) (hx : x ∈ vRepSet V) : h ⬝ᵥ x ≤ 1 := by
  obtain ⟨p, hxp, hp0, hp1⟩ := mem_vRepSet_iff.mp hx
  rw [hxp, dotProduct_comm, mulVec_dotProduct_eq]
  exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hh j) (hp0 j)).trans_eq
    (by rw [dotProduct_comm] at hp1; exact hp1)

/-- If `0 ∈ interior (vRepSet V)`, then the polar H-rep polyhedron `hRepSet Vᵀ` is a C-set. -/
theorem isCSet_hRepSet_transpose_of_zero_mem_interior {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) : IsCSet (hRepSet Vᵀ) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hV)
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_hRepSet Vᵀ,
    isBounded_iff_forall_norm_le.mpr ⟨2 / r, fun h hh ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩⟩,
    convex_hRepSet Vᵀ, zero_mem_interior_hRepSet Vᵀ⟩
  have hsgn (s : ℝ) (hs : |s| = 1) : s * h i ≤ 2 / r := by
    let x : n → ℝ := (s * (r / 2)) • Pi.single i (1 : ℝ)
    have hdot := dotProduct_le_one_of_mem_hRepSet hh (hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul (s * (r / 2)) (Pi.single i (1 : ℝ)),
        Real.norm_eq_abs, abs_mul, hs, one_mul, abs_of_pos (half_pos hr), Pi.norm_single,
        norm_one, mul_one]; exact half_lt_self hr))
    rw [show h ⬝ᵥ x = (r / 2) * (s * h i) by
      simp [x, dotProduct_smul, dotProduct_single]; ring] at hdot
    exact (le_div_iff₀ hr).mpr (by linarith)
  exact abs_le.mpr ⟨neg_le.mp (by simpa using hsgn (-1) (by norm_num)),
    by simpa using hsgn 1 (by norm_num)⟩

private lemma zero_mem_vRepSet_of_isBounded_hRepSet_transpose [Nonempty m] {V : Matrix n m ℝ}
    (hbdd : Bornology.IsBounded (hRepSet Vᵀ)) : (0 : n → ℝ) ∈ vRepSet V := by
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le; by_contra h0
  let M : Matrix m (n ⊕ Unit) ℝ := Matrix.of fun j q ↦ match q with | .inl i => V i j | .inr () => 1
  let c : n ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hno : ¬ ∃ p : m → ℝ, 0 ≤ p ∧ Mᵀ *ᵥ p = c := by
    rintro ⟨p, hp0, hMp⟩; apply h0; refine ⟨p, funext fun i ↦ ?_, hp0, ?_⟩
    · simpa [M, c, Matrix.mulVec, dotProduct] using (congrFun hMp (.inl i)).symm
    · simpa [M, c, Matrix.mulVec, dotProduct, one_dotProduct] using congrFun hMp (.inr ())
  obtain ⟨z, hMz, hcz⟩ := by simpa only [M.farkas_homogeneous c, not_forall, not_le] using hno
  let h : n → ℝ := fun i ↦ z (.inl i); set β : ℝ := z (.inr ())
  have hβ : 0 < β := by simpa [c, β, dotProduct, Fintype.sum_sum_type] using hcz
  have hVh : ∀ j : m, (Vᵀ *ᵥ h) j ≤ -β := fun j ↦ by
    have hj := hMz j; simp only [M, Matrix.mulVec, dotProduct, of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, one_mul, Pi.zero_apply] at hj
    change (∑ i : n, V i j * h i) + β ≤ 0 at hj; change ∑ i : n, V i j * h i ≤ -β; linarith
  have hh_ne : h ≠ 0 := fun hz ↦ by
    obtain ⟨j₀⟩ := ‹Nonempty m›; have hle := hVh j₀
    rw [hz, mulVec_zero, Pi.zero_apply] at hle; linarith
  have hnorm := hR (((R + 1) / ‖h‖) • h) fun j ↦ by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (R + 1) / ‖h‖)
      ((hVh j).trans (neg_nonpos.mpr hβ.le))]
  rw [norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_pos_iff.mpr hh_ne).ne'] at hnorm; linarith

/-- If `[Nonempty m]` and `hRepSet Vᵀ` is a C-set, then `0 ∈ interior (vRepSet V)`. -/
theorem zero_mem_interior_vRepSet_of_isCSet_hRepSet_transpose_of_nonempty_cols
    [Nonempty m] {V : Matrix n m ℝ} (hC : IsCSet (hRepSet Vᵀ)) :
    (0 : n → ℝ) ∈ interior (vRepSet V) := by
  have hbdd : Bornology.IsBounded (hRepSet Vᵀ) := hC.isCompact.isBounded
  obtain ⟨R, _, hR⟩ := hbdd.exists_pos_norm_le
  obtain ⟨q, hq0_eq, hq0, hq1⟩ :=
    mem_vRepSet_iff.mp (zero_mem_vRepSet_of_isBounded_hRepSet_transpose hbdd)
  set r : ℝ := 1 / ((Fintype.card n : ℝ) * R + 1); have hr : 0 < r := by positivity
  refine mem_interior.mpr ⟨Metric.ball (0 : n → ℝ) r, fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  have hx_le : ∀ h : n → ℝ, Vᵀ *ᵥ h ≤ 1 → x ⬝ᵥ h ≤ 1 := fun h hh ↦ calc
    x ⬝ᵥ h ≤ ∑ _i : n, r * R := Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq
      (abs_mul _ _) |>.trans <| mul_le_mul ((norm_le_pi_norm x i).trans
        (mem_ball_zero_iff.mp hx).le) ((norm_le_pi_norm h i).trans (hR h hh)) (abs_nonneg _) hr.le
    _ = ((Fintype.card n : ℝ) * R) / ((Fintype.card n : ℝ) * R + 1) := by simp [r]; ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨p, hp0, hVp, _⟩ := (Vᵀ.farkas_affine ⟨0, fun j ↦ by simp⟩ x 1).mp hx_le
  rw [transpose_transpose] at hVp
  have hp_sum_le : (1 : m → ℝ) ⬝ᵥ p ≤ 1 := by rwa [one_dotProduct, ← dotProduct_one]
  exact ⟨p + (1 - (1 : m → ℝ) ⬝ᵥ p) • q,
    by rw [mulVec_add, mulVec_smul, ← hq0_eq, smul_zero, add_zero, hVp],
    fun j ↦ add_nonneg (hp0 j) (mul_nonneg (sub_nonneg.mpr hp_sum_le) (hq0 j)),
    by rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hq1, mul_one, add_sub_cancel]⟩

theorem isCSet_hRepSet_transpose_iff_of_nonempty [Nonempty m] {V : Matrix n m ℝ} :
    IsCSet (hRepSet Vᵀ) ↔ (0 : n → ℝ) ∈ interior (vRepSet V) :=
  ⟨zero_mem_interior_vRepSet_of_isCSet_hRepSet_transpose_of_nonempty_cols,
    isCSet_hRepSet_transpose_of_zero_mem_interior⟩

/-- Polar C-set equivalence (Rockafellar Cor. 14.5.1): for nonempty `n`, `hRepSet Vᵀ` is a C-set
iff `0 ∈ interior (vRepSet V)`. -/
theorem isCSet_hRepSet_transpose_iff [Nonempty n] {V : Matrix n m ℝ} :
    IsCSet (hRepSet Vᵀ) ↔ (0 : n → ℝ) ∈ interior (vRepSet V) := by
  classical
  refine ⟨fun hC ↦ ?_, isCSet_hRepSet_transpose_of_zero_mem_interior⟩
  have : Nonempty m := by
    by_contra hempty; have : IsEmpty m := not_nonempty_iff.mp hempty
    obtain ⟨R, _, hR⟩ := hC.isCompact.isBounded.exists_pos_norm_le; obtain ⟨i₀⟩ := ‹Nonempty n›
    have hnorm := hR ((R + 1) • Pi.single i₀ (1 : ℝ)) fun j ↦ (IsEmpty.false j).elim
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Pi.norm_single, norm_one, mul_one] at hnorm
    linarith
  exact zero_mem_interior_vRepSet_of_isCSet_hRepSet_transpose_of_nonempty_cols hC

end PolarCSet

/-! ### 3. V-rep gauge function, LP duality, and redundant vertices -/

section VRepGauge
variable {n m : Type*} [Fintype m]

/-- The Minkowski gauge function `ψ_V(x) = gauge (vRepSet V) x` associated with `V`. -/
noncomputable def vRepGauge (V : Matrix n m ℝ) (x : n → ℝ) : ℝ := gauge (vRepSet V) x

theorem vRepGauge_def (V : Matrix n m ℝ) (x : n → ℝ) :
    vRepGauge V x = gauge (vRepSet V) x := rfl
@[simp] theorem vRepGauge_zero (V : Matrix n m ℝ) : vRepGauge V 0 = 0 := gauge_zero
theorem vRepGauge_nonneg (V : Matrix n m ℝ) (x : n → ℝ) : 0 ≤ vRepGauge V x := gauge_nonneg x
theorem vRepGauge_smul_of_nonneg (V : Matrix n m ℝ) (x : n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    vRepGauge V (c • x) = c * vRepGauge V x := gauge_smul_of_nonneg hc x
theorem isGauge_vRepGauge {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) :
    Convex.IsGauge (vRepGauge V) := ((isCSet_vRepSet_iff V).mpr hV).isGauge_gauge
theorem vRepGauge_add_le {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (x y : n → ℝ) : vRepGauge V (x + y) ≤ vRepGauge V x + vRepGauge V y :=
  (isGauge_vRepGauge hV).add_le x y
theorem vRepGauge_le_one_iff {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    {x : n → ℝ} : vRepGauge V x ≤ 1 ↔ x ∈ vRepSet V := by
  have hset := ((isCSet_vRepSet_iff V).mpr hV).setOf_gauge_le_one
  have hx : x ∈ {y | gauge (vRepSet V) y ≤ 1} ↔ x ∈ vRepSet V := by rw [hset]
  exact hx
theorem vRepGauge_lt_one_iff {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    {x : n → ℝ} : vRepGauge V x < 1 ↔ x ∈ interior (vRepSet V) :=
  ((isCSet_vRepSet_iff V).mpr hV).gauge_lt_one_iff_mem_interior

/-- Upper bound on `vRepGauge V x` from any primal representation `x = V *ᵥ p` with `p ≥ 0`. -/
theorem vRepGauge_le_of_primal {V : Matrix n m ℝ} {x : n → ℝ} {p : m → ℝ}
    (hx : x = V *ᵥ p) (hp : 0 ≤ p) : vRepGauge V x ≤ (1 : m → ℝ) ⬝ᵥ p := by
  have hr_nn : 0 ≤ (1 : m → ℝ) ⬝ᵥ p := by
    rw [one_dotProduct]; exact Finset.sum_nonneg fun j _ ↦ hp j
  rcases hr_nn.eq_or_lt with h0 | hpos
  · have hp0 : ∀ j ∈ Finset.univ, p j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp j).mp (by simpa [one_dotProduct] using h0.symm)
    rw [show x = 0 by rw [hx]; ext i; simp [Matrix.mulVec, dotProduct, fun j ↦ hp0 j
      (Finset.mem_univ j)], vRepGauge_zero, ← h0]
  · set r : ℝ := (1 : m → ℝ) ⬝ᵥ p
    exact gauge_le_of_mem hpos.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _).mpr
      ⟨r⁻¹ • p, by rw [mulVec_smul, ← hx], fun j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hp j),
        by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']⟩)

theorem vRepGauge_pos_iff [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x : n → ℝ} : 0 < vRepGauge V x ↔ x ≠ 0 := by
  let _ := Fintype.ofFinite n; exact ((isCSet_vRepSet_iff V).mpr hV).gauge_pos_iff
theorem lipschitz_vRepGauge [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) : ∃ K : ℝ≥0, LipschitzWith K (vRepGauge V) :=
  (isGauge_vRepGauge hV).lipschitzWith_of_finiteDimensional
theorem continuous_vRepGauge [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) : Continuous (vRepGauge V) := by
  let _ := Fintype.ofFinite n; exact (isGauge_vRepGauge hV).continuous_of_finiteDimensional

/-- Primal LP attainment for `vRepGauge V x`. -/
theorem exists_vRepGauge_primal_eq [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x : n → ℝ) :
    ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p = vRepGauge V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp, le_rfl, by simp⟩
  · have hpos : 0 < vRepGauge V x := (vRepGauge_pos_iff hV).mpr hx; set r : ℝ := vRepGauge V x
    obtain ⟨q, hq_eq, hq0, hq1⟩ := mem_vRepSet_iff.mp ((vRepGauge_le_one_iff hV).mp
      (by rw [vRepGauge_smul_of_nonneg V x (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']))
    exact ⟨r • q, by rw [mulVec_smul, ← hq_eq, smul_inv_smul₀ hpos.ne'],
      fun j ↦ mul_nonneg hpos.le (hq0 j), by rw [dotProduct_smul, smul_eq_mul, hq1, mul_one]⟩

/-- Primal LP formula for the V-rep gauge (`\eqref{eq:psiV_primal}`). -/
theorem isLeast_vRepGauge_primal [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x : n → ℝ) :
    IsLeast {r : ℝ | ∃ p : m → ℝ, x = V *ᵥ p ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p = r} (vRepGauge V x) :=
  ⟨let ⟨p, hx, hp, hsum⟩ := exists_vRepGauge_primal_eq hV x; ⟨p, hx, hp, hsum⟩,
    fun _ ⟨_, hx, hp, hr⟩ ↦ hr ▸ vRepGauge_le_of_primal hx hp⟩

/-- Dual LP formula for the V-rep gauge (`\eqref{eq:psiV_dual}`). -/
theorem isGreatest_vRepGauge_dual [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x : n → ℝ) :
    IsGreatest {r : ℝ | ∃ h : n → ℝ, Vᵀ *ᵥ h ≤ 1 ∧ h ⬝ᵥ x = r} (vRepGauge V x) := by
  obtain ⟨p₀, hx₀, hp₀, hsum₀⟩ := exists_vRepGauge_primal_eq hV x
  obtain ⟨h₀, hh₀, hEq⟩ := LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal
    ((LinearProgramming.isPrimalOptimal_iff).mpr ⟨⟨hx₀.symm, hp₀⟩, fun _ hp' ↦
      hsum₀.symm ▸ vRepGauge_le_of_primal hp'.mulVec_eq.symm hp'.nonneg⟩)
  rw [hsum₀, dotProduct_comm] at hEq
  refine ⟨⟨h₀, fun j ↦ hh₀.isDualFeasible.le j, hEq⟩, fun _ ⟨h, hh, hr⟩ ↦ ?_⟩
  rw [← hr, dotProduct_comm, ← hEq, dotProduct_comm h₀ x]; exact hh₀.dotProduct_le fun j ↦ hh j

end VRepGauge

section RedundantVertex
variable {n m : Type*} [Fintype m]

/-- Column `j` of `V` is a *redundant vertex* if `vRepGauge V (Vᵀ j) < 1`. -/
def IsRedundantVertex (V : Matrix n m ℝ) (j : m) : Prop := vRepGauge V (Vᵀ j) < 1

theorem isRedundantVertex_def (V : Matrix n m ℝ) (j : m) :
    IsRedundantVertex V j = (vRepGauge V (Vᵀ j) < 1) := rfl
@[simp, grind =] theorem isRedundantVertex_iff {V : Matrix n m ℝ} {j : m} :
    IsRedundantVertex V j ↔ vRepGauge V (Vᵀ j) < 1 := Iff.rfl
theorem vRepGauge_col_le_one (V : Matrix n m ℝ) (j : m) : vRepGauge V (Vᵀ j) ≤ 1 := by
  classical
  exact gauge_le_one_of_mem ⟨Pi.single j 1,
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply],
    fun k ↦ by by_cases hk : k = j <;> simp [hk], by simp⟩
theorem isRedundantVertex_iff_mem_interior {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (j : m) :
    IsRedundantVertex V j ↔ Vᵀ j ∈ interior (vRepSet V) := vRepGauge_lt_one_iff hV

private lemma mem_convexHull_ne_of_vRep {V : Matrix n m ℝ} {j : m} {x : n → ℝ}
    (hx : x ∈ vRepSet V) (hdiff : x ≠ Vᵀ j) :
    ∃ p : m → ℝ, p j < 1 ∧ 0 ≤ p j ∧
      (1 - p j)⁻¹ • (x - p j • Vᵀ j) ∈ convexHull ℝ (Vᵀ '' {k : m | k ≠ j}) := by
  classical
  obtain ⟨p, hxp, hp0, hp1⟩ := mem_vRepSet_iff.mp hx
  have hp_sum : ∑ k : m, p k = 1 := by simpa [one_dotProduct] using hp1
  have hpj_ne : p j ≠ 1 := fun heq ↦ hdiff (by
    have hzero : ∀ k ∈ Finset.univ.erase j, p k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp0 k).mp (by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j); linarith)
    rw [hxp, mulVec_eq_sum_smul_cols, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      heq, one_smul, Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, zero_smul]), add_zero])
  have hpj_lt : p j < 1 := lt_of_le_of_ne
    ((Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)).trans_eq hp_sum) hpj_ne
  have h1p : 0 < 1 - p j := sub_pos.mpr hpj_lt
  refine ⟨p, hpj_lt, hp0 j, ?_⟩
  rw [show (1 - p j)⁻¹ • (x - p j • Vᵀ j) = ∑ k ∈ Finset.univ.erase j, (p k / (1 - p j)) • Vᵀ k by
    rw [hxp, mulVec_eq_sum_smul_cols, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      add_sub_cancel_left, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, div_eq_inv_mul]]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ div_nonneg (hp0 k) h1p.le) ?_
    fun k hk ↦ subset_convexHull ℝ _ ⟨k, Finset.ne_of_mem_erase hk, rfl⟩
  rw [← Finset.sum_div, show ∑ k ∈ Finset.univ.erase j, p k = 1 - p j by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j); linarith, div_self h1p.ne']

private lemma exists_smul_col_mem_convexHull_ne {V : Matrix n m ℝ} {k : m} (hkne : Vᵀ k ≠ 0)
    {s : ℝ} (hs : s ≠ 1) (hmem : s • Vᵀ k ∈ vRepSet V) :
    ∃ p : m → ℝ, p k < 1 ∧ 0 ≤ p k ∧
      ((s - p k) / (1 - p k)) • Vᵀ k ∈ convexHull ℝ (Vᵀ '' {k' : m | k' ≠ k}) := by
  have hne : s • Vᵀ k ≠ Vᵀ k := fun h ↦
    (smul_eq_zero.mp (by rw [sub_smul, one_smul, h, sub_self])).elim (sub_ne_zero.mpr hs) hkne
  obtain ⟨p, hp_lt, hp0, hs_mem⟩ := mem_convexHull_ne_of_vRep hmem hne
  exact ⟨p, hp_lt, hp0, by
    rwa [← show (1 - p k)⁻¹ • (s • Vᵀ k - p k • Vᵀ k) = ((s - p k) / (1 - p k)) • Vᵀ k by
      rw [← sub_smul, smul_smul, div_eq_inv_mul, mul_comm]]⟩

/-- Removing a redundant vertex `j` preserves the V-rep convex hull when `n` is nonempty. -/
theorem convexHull_cols_ne_eq_vRepSet [Nonempty n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {j : m} (hj : IsRedundantVertex V j) :
    convexHull ℝ (Vᵀ '' {k : m | k ≠ j}) = vRepSet V := by
  classical
  refine Subset.antisymm ?_ ?_
  · rw [vRepSet_eq_convexHull_cols]; exact convexHull_mono (Set.image_subset_range _ _)
  rw [vRepSet_eq_convexHull_cols]; refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨k, rfl⟩; by_cases hkj : k = j
  · subst hkj; let S : Set (n → ℝ) := convexHull ℝ (Vᵀ '' {k' : m | k' ≠ k})
    have hS : Convex ℝ S := convex_convexHull ℝ _
    rcases eq_or_ne (Vᵀ k) 0 with hk0 | hkne
    · obtain ⟨i₀⟩ := ‹Nonempty n›; let w : n → ℝ := Pi.single i₀ 1
      have hw : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h i₀
      obtain ⟨δ, hδ, hmem⟩ := TauCeti.radially_internal_of_mem_interior (E := n → ℝ) hV w
      obtain ⟨p₁, hp₁_lt, _, hs₁⟩ := mem_convexHull_ne_of_vRep
        (by simpa using hmem δ (abs_of_pos hδ).le) (by rw [hk0]; exact smul_ne_zero hδ.ne' hw)
      obtain ⟨p₂, hp₂_lt, _, hs₂⟩ := mem_convexHull_ne_of_vRep
        (by simpa [neg_smul] using hmem (-δ) (by rw [abs_neg, abs_of_pos hδ]))
        (by rw [hk0]; exact neg_ne_zero.mpr (smul_ne_zero hδ.ne' hw))
      set c₁ : ℝ := δ / (1 - p₁ k); set c₂ : ℝ := δ / (1 - p₂ k)
      have hc₁ : 0 < c₁ := div_pos hδ (sub_pos.mpr hp₁_lt)
      have hc₂ : 0 < c₂ := div_pos hδ (sub_pos.mpr hp₂_lt)
      have hc12 : 0 < c₁ + c₂ := add_pos hc₁ hc₂
      rw [← show (c₂ / (c₁ + c₂)) • (c₁ • w) + (c₁ / (c₁ + c₂)) • ((-c₂) • w) = Vᵀ k by
        rw [hk0, smul_smul, smul_smul, ← add_smul,
          show c₂ / (c₁ + c₂) * c₁ + c₁ / (c₁ + c₂) * -c₂ = 0 by ring, zero_smul]]
      exact hS (by simpa [hk0, smul_smul, c₁, div_eq_inv_mul] using hs₁)
        (by simpa [hk0, smul_smul, c₂, div_eq_inv_mul, mul_neg] using hs₂)
        (div_nonneg hc₂.le hc12.le) (div_nonneg hc₁.le hc12.le) (by field_simp [hc12.ne']; ring)
    · obtain ⟨t, ht, hr1⟩ := TauCeti.radially_internal_of_mem_interior (E := n → ℝ)
        ((isRedundantVertex_iff_mem_interior hV k).mp hj) (Vᵀ k)
      obtain ⟨p, hp_lt, _, hs₁⟩ := exists_smul_col_mem_convexHull_ne hkne (s := 1 + t) (by linarith)
        (by simpa [add_smul, one_smul] using hr1 t (abs_of_pos ht).le)
      obtain ⟨ε, hε, hr2⟩ := TauCeti.radially_internal_of_mem_interior (E := n → ℝ) hV (Vᵀ k)
      obtain ⟨q, hq_lt, hqk0, hs₂⟩ := exists_smul_col_mem_convexHull_ne hkne (s := -ε) (by linarith)
        (by simpa [neg_smul] using hr2 (-ε) (by rw [abs_neg, abs_of_pos hε]))
      set α : ℝ := (1 + t - p k) / (1 - p k); set β : ℝ := (ε + q k) / (1 - q k)
      have hα : 1 < α := (one_lt_div (sub_pos.mpr hp_lt)).mpr (by linarith)
      have hβ : 0 < β := div_pos (add_pos_of_pos_of_nonneg hε hqk0) (sub_pos.mpr hq_lt)
      have hαβ : 0 < α + β := by linarith
      set θ : ℝ := (1 + β) / (α + β)
      rw [← show θ • (α • Vᵀ k) + (1 - θ) • ((-β) • Vᵀ k) = Vᵀ k by
        rw [smul_smul, smul_smul, ← add_smul,
          show θ * α + (1 - θ) * -β = 1 by simp only [θ]; field_simp [hαβ.ne']; ring, one_smul]]
      exact hS hs₁ (by convert hs₂ using 2; simp only [β]; ring)
        (div_nonneg (by linarith) hαβ.le) (sub_nonneg.mpr ((div_le_one hαβ).mpr (by linarith)))
        (add_sub_cancel θ 1)
  · exact subset_convexHull ℝ _ ⟨k, hkj, rfl⟩

end RedundantVertex

/-! ### 4. Subdifferential of the V-rep gauge (Proposition 1) -/

section Subdifferential
variable {n m : Type*} [Fintype n]

/-- The Euclidean subdifferential `\partial \psi(x)` (`\eqref{eq:subdiff}`) of `ψ : (n → ℝ) → ℝ`.
-/
def euclideanSubdiff (ψ : (n → ℝ) → ℝ) (x : n → ℝ) : Set (n → ℝ) :=
  {h | ∀ v : n → ℝ, h ⬝ᵥ (v - x) ≤ ψ v - ψ x}

theorem euclideanSubdiff_def (ψ : (n → ℝ) → ℝ) (x : n → ℝ) :
    euclideanSubdiff ψ x = {h | ∀ v : n → ℝ, h ⬝ᵥ (v - x) ≤ ψ v - ψ x} := rfl
@[simp, grind =] theorem mem_euclideanSubdiff_iff {ψ : (n → ℝ) → ℝ} {x h : n → ℝ} :
    h ∈ euclideanSubdiff ψ x ↔ ∀ v : n → ℝ, h ⬝ᵥ (v - x) ≤ ψ v - ψ x := Iff.rfl

@[simp] theorem subdifferential_dotProductBilin_coe (ψ : (n → ℝ) → ℝ) (x : n → ℝ) :
    TauCeti.subdifferential (dotProductBilin ℝ ℝ) (fun v ↦ (ψ v : EReal)) x =
      euclideanSubdiff ψ x := by
  ext h; rw [TauCeti.mem_subdifferential_coe_iff, mem_euclideanSubdiff_iff]
  refine forall_congr' fun v ↦ ?_; rw [dotProductBilin_apply_apply, dotProduct_comm]
  exact ⟨fun hv ↦ le_sub_iff_add_le'.mpr hv, fun hv ↦ le_sub_iff_add_le'.mp hv⟩

theorem convex_euclideanSubdiff (ψ : (n → ℝ) → ℝ) (x : n → ℝ) : Convex ℝ (euclideanSubdiff ψ x) :=
  by rw [← subdifferential_dotProductBilin_coe]; exact TauCeti.convex_subdifferential _ _ _

theorem isClosed_euclideanSubdiff (ψ : (n → ℝ) → ℝ) (x : n → ℝ) :
    IsClosed (euclideanSubdiff ψ x) := by
  rw [← subdifferential_dotProductBilin_coe]
  refine TauCeti.isClosed_subdifferential (B := dotProductBilin ℝ ℝ) (fun v ↦ ?_) _ _
  change Continuous fun h : n → ℝ ↦ v ⬝ᵥ h; simp only [dotProduct]; fun_prop

/-- **Proposition 1 (`\label{prop:subdiff-v}`, `\eqref{eq:subdiff-v}`):**
when `0 ∈ interior (vRepSet V)`, `euclideanSubdiff (vRepGauge V) x` equals
`{h : n → ℝ | h ⬝ᵥ x = vRepGauge V x ∧ Vᵀ *ᵥ h ≤ 1}`. -/
theorem euclideanSubdiff_vRepGauge [Fintype m] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x : n → ℝ) :
    euclideanSubdiff (vRepGauge V) x =
      {h : n → ℝ | h ⬝ᵥ x = vRepGauge V x ∧ Vᵀ *ᵥ h ≤ 1} := by
  ext h; rw [mem_euclideanSubdiff_iff, Set.mem_ofPred_eq]; constructor
  · intro hh
    have h0 := hh 0; rw [zero_sub, dotProduct_neg, vRepGauge_zero, zero_sub] at h0
    have h2 := hh ((2 : ℝ) • x)
    rw [vRepGauge_smul_of_nonneg V x (by norm_num : (0 : ℝ) ≤ 2), two_smul,
      add_sub_cancel_right] at h2
    have hdot : h ⬝ᵥ x = vRepGauge V x := by linarith
    refine ⟨hdot, fun j ↦ ?_⟩
    have hj := hh (Vᵀ j); rw [dotProduct_sub, hdot] at hj
    rw [show (Vᵀ *ᵥ h) j = h ⬝ᵥ Vᵀ j by simp [Matrix.mulVec, dotProduct, mul_comm]]
    change h ⬝ᵥ Vᵀ j ≤ 1; linarith [vRepGauge_col_le_one V j]
  · rintro ⟨hdot, hle⟩ v
    have hv : h ⬝ᵥ v ≤ vRepGauge V v := (isGreatest_vRepGauge_dual hV v).2 ⟨h, hle, rfl⟩
    rw [dotProduct_sub, hdot]; linarith

end Subdifferential

/-! ### 5. Directional derivative LP duality and trajectory integration -/

section DirDeriv
variable {n m : Type*} [Fintype m]

/-- The right directional derivative `\psi'_V(x; z)` of `vRepGauge V` at `x` in direction `z`.
-/
noncomputable def vRepDirDeriv (V : Matrix n m ℝ) (x z : n → ℝ) : ℝ :=
  TauCeti.rightDirDeriv (vRepGauge V) x z

theorem vRepDirDeriv_def (V : Matrix n m ℝ) (x z : n → ℝ) :
    vRepDirDeriv V x z = TauCeti.rightDirDeriv (vRepGauge V) x z := rfl
@[simp] theorem vRepDirDeriv_zero_right (V : Matrix n m ℝ) (x : n → ℝ) :
    vRepDirDeriv V x 0 = 0 := TauCeti.rightDirDeriv_zero_right (vRepGauge V) x
theorem vRepDirDeriv_smul_of_nonneg (V : Matrix n m ℝ) (x z : n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    vRepDirDeriv V x (c • z) = c * vRepDirDeriv V x z :=
  TauCeti.rightDirDeriv_smul_of_nonneg (vRepGauge V) x z hc
theorem vRepDirDeriv_add_le {V : Matrix n m ℝ} (hV : (0 : n → ℝ) ∈ interior (vRepSet V))
    (x z₁ z₂ : n → ℝ) : vRepDirDeriv V x (z₁ + z₂) ≤ vRepDirDeriv V x z₁ + vRepDirDeriv V x z₂ := by
  simp_rw [vRepDirDeriv_def, TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
  exact TauCeti.rightDirDerivOn_add_le (x := x) (isGauge_vRepGauge hV).convexOn
    (fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ Set.mem_univ _⟩) z₁ z₂

private noncomputable def strongDualOfVec [Fintype n] (h : n → ℝ) : StrongDual ℝ (n → ℝ) :=
  ⟨dotProductBilin ℝ ℝ h, LinearMap.continuous_of_finiteDimensional _⟩

private lemma exists_vec_eq_strongDual [Fintype n] (ℓ : StrongDual ℝ (n → ℝ)) :
    ∃ h : n → ℝ, ∀ v : n → ℝ, ℓ v = h ⬝ᵥ v := by
  classical
  refine ⟨fun i ↦ ℓ (Pi.single i 1), fun v ↦ ?_⟩
  conv_lhs => rw [show v = ∑ i : n, v i • Pi.single i (1 : ℝ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Moreau–Rockafellar max-formula for `vRepDirDeriv`. -/
theorem isGreatest_vRepDirDeriv_subdiff [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x z : n → ℝ) :
    IsGreatest ((fun h : n → ℝ ↦ h ⬝ᵥ z) '' euclideanSubdiff (vRepGauge V) x)
      (vRepDirDeriv V x z) := by
  have himg : (fun ℓ : StrongDual ℝ (n → ℝ) ↦ ℓ z) ''
        TauCeti.subdifferential (topDualPairing ℝ (n → ℝ)).flip
          (fun v ↦ (vRepGauge V v : EReal)) x =
      (fun h : n → ℝ ↦ h ⬝ᵥ z) '' euclideanSubdiff (vRepGauge V) x := by
    ext r; simp only [Set.mem_image, TauCeti.mem_subdifferential_coe_iff,
      LinearMap.flip_apply, topDualPairing_apply, mem_euclideanSubdiff_iff]; constructor
    · rintro ⟨ℓ, hℓ, rfl⟩; obtain ⟨h, hh⟩ := exists_vec_eq_strongDual ℓ
      exact ⟨h, fun v ↦ by have hv := hℓ v; rw [hh (v - x)] at hv; linarith, (hh z).symm⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨strongDualOfVec h, fun v ↦ by
        rw [show (strongDualOfVec h) (v - x) = h ⬝ᵥ (v - x) from rfl]; linarith [hh v], rfl⟩
  rw [← himg]
  exact TauCeti.isGreatest_eval_subdifferential_coe (isGauge_vRepGauge hV).convexOn
    ((continuous_vRepGauge hV).continuousAt (x := x)) z

/-- Primal LP max-formula (`\eqref{eq:derivative_v}`). -/
theorem isGreatest_vRepDirDeriv_primal [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x z : n → ℝ) :
    IsGreatest {r : ℝ | ∃ h : n → ℝ, h ⬝ᵥ x = vRepGauge V x ∧ Vᵀ *ᵥ h ≤ 1 ∧ h ⬝ᵥ z = r}
      (vRepDirDeriv V x z) := by
  have hmax := isGreatest_vRepDirDeriv_subdiff hV x z
  rw [euclideanSubdiff_vRepGauge hV x] at hmax
  simpa only [Set.image, Set.mem_ofPred_eq, and_assoc] using hmax

/-- Weak upper bound for `\eqref{eq:derivative_v_dual}`. -/
theorem vRepDirDeriv_le_of_decomp [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x z : n → ℝ} {p : m → ℝ} {k : ℝ}
    (hz : z = V *ᵥ p + k • x) (hp : 0 ≤ p) :
    vRepDirDeriv V x z ≤ (1 : m → ℝ) ⬝ᵥ p + vRepGauge V x * k := by
  let _ := Fintype.ofFinite n
  obtain ⟨⟨h, hhx, hhV, hhz⟩, _⟩ := isGreatest_vRepDirDeriv_primal hV x z
  have h1 : p ⬝ᵥ (Vᵀ *ᵥ h) ≤ (1 : m → ℝ) ⬝ᵥ p := by
    rw [dotProduct_comm 1 p]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hhV j) (hp j)
  rw [← hhz, hz, dotProduct_add, dotProduct_smul, smul_eq_mul, hhx, dotProduct_comm h (V *ᵥ p),
    mulVec_dotProduct_eq, mul_comm k (vRepGauge V x)]; linarith [h1]

/-- Dual LP min-formula (`\eqref{eq:derivative_v_dual}`). -/
theorem isLeast_vRepDirDeriv_dual [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) (x z : n → ℝ) :
    IsLeast {r : ℝ | ∃ (p : m → ℝ) (k : ℝ),
        z = V *ᵥ p + k • x ∧ 0 ≤ p ∧ (1 : m → ℝ) ⬝ᵥ p + vRepGauge V x * k = r}
      (vRepDirDeriv V x z) := by
  let _ := Fintype.ofFinite n
  let A : Matrix n (m ⊕ Bool) ℝ := Matrix.of fun i q ↦
    match q with | .inl j => V i j | .inr true => x i | .inr false => -x i
  let c : (m ⊕ Bool) → ℝ := Sum.elim 1 (fun b ↦ if b then vRepGauge V x else -vRepGauge V x)
  have hmulVec_eq (y : m ⊕ Bool → ℝ) :
      A *ᵥ y = V *ᵥ (fun j ↦ y (.inl j)) + (y (.inr true) - y (.inr false)) • x := by
    ext i; simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]; ring
  have hdot_eq (y : m ⊕ Bool → ℝ) : c ⬝ᵥ y =
      (1 : m → ℝ) ⬝ᵥ (fun j ↦ y (.inl j)) + vRepGauge V x * (y (.inr true) - y (.inr false)) := by
    simp [c, dotProduct, Fintype.sum_sum_type]; ring
  have hdual_iff (h : n → ℝ) :
      LinearProgramming.IsDualFeasible A c h ↔ h ⬝ᵥ x = vRepGauge V x ∧ Vᵀ *ᵥ h ≤ 1 := by
    rw [LinearProgramming.isDualFeasible_iff, Sum.forall, Bool.forall_bool]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, show ∀ j,
      (Aᵀ *ᵥ h) (.inl j) = (Vᵀ *ᵥ h) j from fun j ↦ by simp [A, Matrix.mulVec, dotProduct],
      show (Aᵀ *ᵥ h) (.inr true) = h ⬝ᵥ x by simp [A, Matrix.mulVec, dotProduct, mul_comm],
      show (Aᵀ *ᵥ h) (.inr false) = -(h ⬝ᵥ x) by simp [A, Matrix.mulVec, dotProduct, mul_comm]]
    exact ⟨fun ⟨hV_le, hle, hge⟩ ↦ ⟨by linarith, hV_le⟩,
      fun ⟨heq, hV_le⟩ ↦ ⟨hV_le, by linarith, by linarith⟩⟩
  obtain ⟨⟨h₀, hh₀x, hh₀V, hh₀z⟩, hh₀_max⟩ := isGreatest_vRepDirDeriv_primal hV x z
  obtain ⟨y₀, hy₀, hEq⟩ := LinearProgramming.exists_isPrimalOptimal_of_isDualOptimal
    ((LinearProgramming.isDualOptimal_iff).mpr ⟨(hdual_iff h₀).mpr ⟨hh₀x, hh₀V⟩, fun h' hh' ↦ by
      obtain ⟨hh'x, hh'V⟩ := (hdual_iff h').mp hh'
      rw [dotProduct_comm z h', dotProduct_comm z h₀, hh₀z]; exact hh₀_max ⟨h', hh'x, hh'V, rfl⟩⟩)
  rw [hdot_eq, dotProduct_comm z h₀, hh₀z] at hEq
  refine ⟨⟨fun j ↦ y₀ (.inl j), y₀ (.inr true) - y₀ (.inr false),
      by rw [← hmulVec_eq, hy₀.isPrimalFeasible.mulVec_eq],
      fun j ↦ hy₀.isPrimalFeasible.nonneg (.inl j), by simpa [dotProduct_comm] using hEq⟩,
    fun _ ⟨_, _, hz, hp, hr⟩ ↦ hr ▸ vRepDirDeriv_le_of_decomp hV hz hp⟩

end DirDeriv

section TrajectoryIntegration
variable {n m : Type*} [Fintype m]

private lemma abs_vRepDirDeriv_le_mul_norm [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {K : ℝ≥0} (hK : LipschitzWith K (vRepGauge V))
    (x z : n → ℝ) : |vRepDirDeriv V x z| ≤ (K : ℝ) * ‖z‖ := by
  have hlim := TauCeti.tendsto_rightDirDerivOn (isGauge_vRepGauge hV).convexOn (Set.mem_univ x)
    (u := z) ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
  simp only [TauCeti.rightDirDerivOn_univ, ← vRepDirDeriv_def] at hlim
  refine le_of_tendsto hlim.abs ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hdist : |vRepGauge V (x + t • z) - vRepGauge V x| ≤ (K : ℝ) * (t * ‖z‖) := by
    simpa [Real.dist_eq, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le] using
      hK.dist_le_mul (x + t • z) x
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; linarith

/-- Right-derivative chain rule along a trajectory: if `x` has right derivative `z` at `τ`
within `Set.Ioi τ`, then `t ↦ vRepGauge V (x t)` has right derivative `vRepDirDeriv V (x τ) z`. -/
theorem hasDerivWithinAt_vRepGauge_Ioi [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x : ℝ → n → ℝ} {z : n → ℝ} {τ : ℝ}
    (hx : HasDerivWithinAt x z (Set.Ioi τ) τ) :
    HasDerivWithinAt (fun t ↦ vRepGauge V (x t)) (vRepDirDeriv V (x τ) z) (Set.Ioi τ) τ := by
  let _ := Fintype.ofFinite n; obtain ⟨K, hK⟩ := lipschitz_vRepGauge hV
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl τ)] at hx ⊢
  have hsub : ContinuousAt (fun t : ℝ ↦ t - τ) τ := by fun_prop
  have hshift : Tendsto (fun t : ℝ ↦ t - τ) (𝓝[>] τ) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using hsub.tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t (ht : τ < t); exact sub_pos.mpr ht⟩
  have hdir : Tendsto (fun t : ℝ ↦ (vRepGauge V (x τ + (t - τ) • z) - vRepGauge V (x τ)) / (t - τ))
      (𝓝[>] τ) (𝓝 (vRepDirDeriv V (x τ) z)) := by
    rw [vRepDirDeriv_def, TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
    exact (TauCeti.tendsto_rightDirDerivOn (isGauge_vRepGauge hV).convexOn
      (Set.mem_univ (x τ)) (u := z) ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩).comp hshift
  have herr : Tendsto (fun t : ℝ ↦
      (vRepGauge V (x t) - vRepGauge V (x τ + (t - τ) • z)) / (t - τ)) (𝓝[>] τ) (𝓝 0) := by
    have hnl : Tendsto (fun t : ℝ ↦ (K : ℝ) * ‖slope x τ t - z‖) (𝓝[>] τ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (K : ℝ))).mul
        (hx.sub (tendsto_const_nhds (x := z))).norm
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hnl (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : τ < t)
    have hpos : 0 < t - τ := sub_pos.mpr ht
    have hlip : |vRepGauge V (x t) - vRepGauge V (x τ + (t - τ) • z)| ≤
        (K : ℝ) * ‖x t - (x τ + (t - τ) • z)‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (x t) (x τ + (t - τ) • z)
    have hsn : (t - τ)⁻¹ * ‖x t - (x τ + (t - τ) • z)‖ = ‖slope x τ t - z‖ := by
      rw [← Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← norm_smul, sub_add_eq_sub_sub,
        smul_sub, inv_smul_smul₀ hpos.ne', ← vsub_eq_sub, ← slope_def_module, vsub_eq_sub]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_inv_mul, ← hsn]
    exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hpos.le)).trans_eq (by ring)
  refine (hdir.add herr).congr' ?_ |>.trans (by rw [add_zero])
  filter_upwards [self_mem_nhdsWithin] with t (ht : τ < t); rw [slope_def_field]; ring

theorem hasDerivWithinAt_vRepGauge_Ici [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x : ℝ → n → ℝ} {z : n → ℝ} {τ : ℝ}
    (hx : HasDerivWithinAt x z (Set.Ici τ) τ) :
    HasDerivWithinAt (fun t ↦ vRepGauge V (x t)) (vRepDirDeriv V (x τ) z) (Set.Ici τ) τ :=
  (hasDerivWithinAt_vRepGauge_Ioi hV (HasFDerivAtFilter.mono hx
    (Filter.prod_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self) le_rfl))).Ici_of_Ioi

theorem hasDerivWithinAt_vRepGauge_Ici_zero [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x : ℝ → n → ℝ} {z : n → ℝ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hx : HasDerivWithinAt x z (Set.Ici 0) τ) :
    HasDerivWithinAt (fun t ↦ vRepGauge V (x t)) (vRepDirDeriv V (x τ) z) (Set.Ioi τ) τ :=
  hasDerivWithinAt_vRepGauge_Ioi hV (HasFDerivAtFilter.mono hx
    (Filter.prod_mono (nhdsWithin_mono _ fun _ ht ↦ hτ.trans (le_of_lt ht)) le_rfl))

/-- Interval integrability of `τ ↦ vRepDirDeriv V (x τ) (x' τ)` along any continuous trajectory
with right derivative `x'` bounded on `(min 0 t, max 0 t)`. -/
theorem intervalIntegrable_vRepDirDeriv_of_bdd [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x x' : ℝ → n → ℝ} {t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc 0 t))
    (hx_deriv : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt x (x' τ) (Set.Ioi τ) τ)
    (hx'_bdd : ∃ M : ℝ, ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), ‖x' τ‖ ≤ M) :
    IntervalIntegrable (fun τ ↦ vRepDirDeriv V (x τ) (x' τ)) MeasureTheory.volume 0 t := by
  obtain ⟨K, hK⟩ := lipschitz_vRepGauge hV; obtain ⟨M, hM⟩ := hx'_bdd
  set C : ℝ := (K : ℝ) * max M 0
  have hd : MeasureTheory.IntegrableOn (fun τ ↦ vRepDirDeriv V (x τ) (x' τ))
      (Set.Ioc (min 0 t) (max 0 t)) :=
    ((intervalIntegral.integrableOn_deriv_right_of_nonneg
      (ContinuousOn.add ((continuous_vRepGauge hV).comp_continuousOn hx_cont)
        (continuousOn_const.mul continuousOn_id))
      (fun τ hτ ↦ (hasDerivWithinAt_vRepGauge_Ioi hV (hx_deriv τ hτ)).add
        (((hasDerivAt_id τ).const_mul C).hasDerivWithinAt.congr_deriv (mul_one C)))
      fun τ hτ ↦ by
        have hnorm := (abs_vRepDirDeriv_le_mul_norm hV hK (x τ) (x' τ)).trans
          (mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) K.coe_nonneg)
        linarith [(abs_le.mp hnorm).1]).sub
      (MeasureTheory.integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne))).congr_fun
      (fun τ _ ↦ by simp) measurableSet_Ioc
  rcases le_total 0 t with ht | ht
  · simp only [min_eq_left ht, max_eq_right ht] at hd
    exact ⟨hd, by simp [Set.Ioc_eq_empty_of_le ht]⟩
  · simp only [min_eq_right ht, max_eq_left ht] at hd
    exact ⟨by simp [Set.Ioc_eq_empty_of_le ht], hd⟩

/-- General trajectory integration identity (`\eqref{eq:integral_general}`) for any continuous
trajectory with bounded right derivative `x'` on `(min 0 t, max 0 t)`. -/
theorem vRepGauge_sub_eq_integral_vRepDirDeriv_of_bdd [Fintype n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {x x' : ℝ → n → ℝ} {t : ℝ}
    (hx_cont : ContinuousOn x (Set.uIcc 0 t))
    (hx_deriv : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt x (x' τ) (Set.Ioi τ) τ)
    (hx'_bdd : ∃ M : ℝ, ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), ‖x' τ‖ ≤ M) :
    vRepGauge V (x t) - vRepGauge V (x 0) = ∫ τ in (0 : ℝ)..t, vRepDirDeriv V (x τ) (x' τ) :=
  (intervalIntegral.integral_eq_sub_of_hasDeriv_right ((continuous_vRepGauge hV).comp_continuousOn
    hx_cont) (fun τ hτ ↦ hasDerivWithinAt_vRepGauge_Ioi hV (hx_deriv τ hτ))
    (intervalIntegrable_vRepDirDeriv_of_bdd hV hx_cont hx_deriv hx'_bdd)).symm

private lemma exists_norm_comp_le_on_uIcc [Fintype n] {f : (n → ℝ) → (n → ℝ)} (hf : Continuous f)
    {x : ℝ → n → ℝ} {t : ℝ} (hx_cont : ContinuousOn x (Set.uIcc 0 t)) :
    ∃ M : ℝ, ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), ‖f (x τ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc.image_of_continuousOn
    (hf.norm.comp_continuousOn hx_cont)).bddAbove
  exact ⟨M, fun τ hτ ↦ hM ⟨τ, Set.Ioo_subset_Icc_self (by simpa [Set.uIcc] using hτ), rfl⟩⟩

/-- Interval integrability of `τ ↦ vRepDirDeriv V (x τ) (f (x τ))` along trajectories of
`ẋ = f (x)` with `Continuous f`. -/
theorem intervalIntegrable_vRepDirDeriv [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {f : (n → ℝ) → (n → ℝ)} (hf : Continuous f)
    {x : ℝ → n → ℝ} {t : ℝ} (hx_cont : ContinuousOn x (Set.uIcc 0 t))
    (hx_deriv : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt x (f (x τ)) (Set.Ioi τ) τ) :
    IntervalIntegrable (fun τ ↦ vRepDirDeriv V (x τ) (f (x τ))) MeasureTheory.volume 0 t := by
  let _ := Fintype.ofFinite n
  exact intervalIntegrable_vRepDirDeriv_of_bdd hV hx_cont hx_deriv
    (exists_norm_comp_le_on_uIcc hf hx_cont)

/-- Trajectory integration formula (`\eqref{eq:integral_general}`): for a continuous vector field
`f` and a trajectory `x` solving `ẋ = f (x)` on the right,
`vRepGauge V (x t) - vRepGauge V (x 0) = ∫ τ in 0..t, vRepDirDeriv V (x τ) (f (x τ))`. -/
theorem vRepGauge_sub_eq_integral_vRepDirDeriv [Finite n] {V : Matrix n m ℝ}
    (hV : (0 : n → ℝ) ∈ interior (vRepSet V)) {f : (n → ℝ) → (n → ℝ)} (hf : Continuous f)
    {x : ℝ → n → ℝ} {t : ℝ} (hx_cont : ContinuousOn x (Set.uIcc 0 t))
    (hx_deriv : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt x (f (x τ)) (Set.Ioi τ) τ) :
    vRepGauge V (x t) - vRepGauge V (x 0) = ∫ τ in (0 : ℝ)..t, vRepDirDeriv V (x τ) (f (x τ)) := by
  let _ := Fintype.ofFinite n
  exact vRepGauge_sub_eq_integral_vRepDirDeriv_of_bdd hV hx_cont hx_deriv
    (exists_norm_comp_le_on_uIcc hf hx_cont)

end TrajectoryIntegration
end Papers.arxiv_2207_04334
