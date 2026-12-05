module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.SemidirectStructure
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normal Subgroup $H$ and Non-Simplicity of $\mathrm{QI}^+(\mathbb{R})$

This module constructs the normal subgroup $H \trianglelefteq \mathrm{QI}([0, \infty))$ consisting
of classes $[f]$ with $\lim_{x \to \infty} \frac{f(x) - x}{x} = 0$, verifies that $H$ is proper
and nontrivial via $x \mapsto x + \ln(x + 1)$ and $x \mapsto 2x$, and deduces that neither
$\mathrm{QI}([0, \infty))$ nor $\mathrm{QI}^+(\mathbb{R})$ is a simple group, under standard Lean
axioms.

## Main declarations

- `sublinearQISubgroup`: the normal subgroup $H \le \mathrm{QI}([0, \infty))$ of sublinear
  perturbations of the identity.
- `posLogPerturb`, `posScaleTwo`: explicit witnesses $[x + \ln(x + 1)] \in H \setminus \{1\}$
  and $[2x] \notin H$.
- `theorem_2_2`: $H$ is a proper nontrivial normal subgroup of $\mathrm{QI}([0, \infty))$, and
  $\mathrm{QI}([0, \infty))$ is not simple.
- `theorem_1_1`: neither $\mathrm{QI}^+(\mathbb{R})$ nor $\mathrm{QI}([0, \infty))$ is simple.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{th0}`): `theorem_1_1`.
  - Section 2.1 (Theorem 2.2, lines 155–206): `sublinearQISubgroup`, `theorem_2_2`.

-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace Papers.arxiv_2202_04911

/-! ### Sublinear Perturbation Subgroup $H \trianglelefteq \mathrm{QI}(\mathbb{R}_+)$ -/

section SublinearSubgroup

private noncomputable def evalIci
    (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) (x : ℝ) : ℝ :=
  (f ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ)

private lemma evalIci_of_nonneg (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)))
    {x : ℝ} (hx : 0 ≤ x) :
    evalIci f x = (f ⟨x, Set.mem_Ici.mpr hx⟩ : ℝ) :=
  congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (max_eq_left hx))

private lemma evalIci_nonneg (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) (x : ℝ) :
    0 ≤ evalIci f x :=
  Set.mem_Ici.mp (f ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩).2

private lemma evalIci_comp (f g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) (x : ℝ) :
    evalIci (f.comp g) x = evalIci f (evalIci g x) := by
  dsimp only [evalIci]; rw [Metric.SelfQuasiIsometry.comp_apply]
  exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ))
    (Subtype.ext (max_eq_left (evalIci_nonneg g x)).symm)

private lemma hasSublinearGrowth_iff_of_boundedDist
    {f₁ f₂ : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))} (h : Metric.BoundedDist f₁ f₂) :
    Tendsto (fun x : ℝ ↦ (evalIci f₁ x - x) / x) atTop (𝓝 0) ↔
      Tendsto (fun x : ℝ ↦ (evalIci f₂ x - x) / x) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := h
  have hdiff : Tendsto (fun x : ℝ ↦
      (evalIci f₁ x - x) / x - (evalIci f₂ x - x) / x) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩)
      (tendsto_const_nhds (x := |B|) |>.div_atTop tendsto_id))
    have hx_pos : 0 < x := by linarith
    have heq : (evalIci f₁ x - x) / x - (evalIci f₂ x - x) / x =
        (evalIci f₁ x - evalIci f₂ x) / x := by
      field_simp; ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hx_pos]
    have hbx := hB ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hbx
    exact div_le_div_of_nonneg_right (hbx.trans (le_abs_self B)) hx_pos.le
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · simpa using h1.sub hdiff
  · simpa using h2.add hdiff

private lemma tendsto_atTop_of_selfQI_pos (g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    Tendsto (evalIci g) atTop atTop := by
  obtain ⟨L, C, hg⟩ := g.isQuasiIsometry
  let g0 : ℝ := (g ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ)
  have hg0 : 0 ≤ g0 := Set.mem_Ici.mp (g ⟨0, Set.mem_Ici.mpr le_rfl⟩).2
  rw [tendsto_atTop_atTop]
  intro M; refine ⟨max 0 (L * (M + C + g0)), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  rw [evalIci_of_nonneg g hx0]
  have hlo := hg.1.le_dist ⟨x, Set.mem_Ici.mpr hx0⟩ ⟨0, Set.mem_Ici.mpr le_rfl⟩
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg hx0] at hlo
  have hgx : 0 ≤ (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) :=
    Set.mem_Ici.mp (g ⟨x, Set.mem_Ici.mpr hx0⟩).2
  have habs : |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - g0| ≤
      (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) + g0 := by
    rcases le_total g0 (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (inv_nonneg.mpr hg.1.pos.le)
  have heq : L⁻¹ * (L * (M + C + g0)) - C = M + g0 := by
    have := hg.1.pos; field_simp; ring
  change L⁻¹ * x - C ≤ |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - g0| at hlo
  linarith

private lemma div_x_bounded_of_selfQI_pos (g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |evalIci g x / x| ≤ K := by
  obtain ⟨L, C, hg⟩ := g.isQuasiIsometry
  let g0 : ℝ := (g ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ)
  have hg0 : 0 ≤ g0 := Set.mem_Ici.mp (g ⟨0, Set.mem_Ici.mpr le_rfl⟩).2
  refine ⟨L + C + g0 + 1, by have := hg.1.pos; have := hg.1.nonneg; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  rw [evalIci_of_nonneg g hx0]
  have hhi := hg.1.dist_le ⟨x, Set.mem_Ici.mpr hx0⟩ ⟨0, Set.mem_Ici.mpr le_rfl⟩
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg hx0] at hhi
  have hgx : 0 ≤ (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) :=
    Set.mem_Ici.mp (g ⟨x, Set.mem_Ici.mpr hx0⟩).2
  have hle : (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) ≤ L * x + C + g0 := by
    change |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - g0| ≤ L * x + C at hhi
    linarith [(abs_sub_le_iff.mp hhi).1]
  rw [abs_of_nonneg (div_nonneg hgx hx0), div_le_iff₀ (by linarith)]
  nlinarith [hg.1.nonneg]

private lemma comp_hasSublinearGrowth
    {f g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))}
    (hf : Tendsto (fun x : ℝ ↦ (evalIci f x - x) / x) atTop (𝓝 0))
    (hg : Tendsto (fun x : ℝ ↦ (evalIci g x - x) / x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ (evalIci (f.comp g) x - x) / x) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := div_x_bounded_of_selfQI_pos g
  have hcomp_tend : Tendsto (fun x : ℝ ↦ (evalIci f (evalIci g x) - evalIci g x) / evalIci g x)
      atTop (𝓝 0) :=
    hf.comp (tendsto_atTop_of_selfQI_pos g)
  have hprod : Tendsto (fun x : ℝ ↦
      ((evalIci f (evalIci g x) - evalIci g x) / evalIci g x) * (evalIci g x / x))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hcomp_tend.abs.mul_const K))
    filter_upwards [hK] with x hxK
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hxK (abs_nonneg _)
  have hsum := hprod.add hg; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_atTop_of_selfQI_pos g).eventually_ge_atTop (1 : ℝ)] with x hx1 hgx1
  rw [evalIci_comp]
  field_simp [show (x : ℝ) ≠ 0 by linarith, show evalIci g x ≠ 0 by linarith]
  ring

private lemma inv_hasSublinearGrowth {f g : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))}
    (hf : Tendsto (fun x : ℝ ↦ (evalIci f x - x) / x) atTop (𝓝 0))
    (hinv2 : Metric.BoundedDist (g.comp f) (Metric.SelfQuasiIsometry.id _)) :
    Tendsto (fun x : ℝ ↦ (evalIci g x - x) / x) atTop (𝓝 0) := by
  obtain ⟨L, C, hg⟩ := g.isQuasiIsometry
  obtain ⟨B, hB⟩ := hinv2
  have hbound : Tendsto (fun x : ℝ ↦
      L * |(evalIci f x - x) / x| + (C + B) / x) atTop (𝓝 0) := by
    simpa using (hf.abs.const_mul L).add
      (tendsto_const_nhds (x := C + B) |>.div_atTop tendsto_id)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx0 : 0 ≤ x := by linarith
  have hdist_g := hg.1.dist_le ⟨x, Set.mem_Ici.mpr hx0⟩ (f ⟨x, Set.mem_Ici.mpr hx0⟩)
  have hB_x := hB ⟨x, Set.mem_Ici.mpr hx0⟩
  rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.id_apply, Subtype.dist_eq,
    Real.dist_eq] at hB_x
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist_g
  have htri : |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - x| ≤
      L * |(f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - x| + (C + B) := by
    have h1 := abs_add_le ((g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - (g (f ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ))
      ((g (f ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) - x)
    rw [sub_add_sub_cancel] at h1
    change |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - (g (f ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ)| ≤
      L * |x - (f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)| + C at hdist_g
    rw [abs_sub_comm x (f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)] at hdist_g
    linarith
  rw [Real.norm_eq_abs, evalIci_of_nonneg g hx0, abs_div, abs_of_pos (by linarith : 0 < x),
    evalIci_of_nonneg f hx0, abs_div, abs_of_pos (by linarith : 0 < x)]
  have hdiv := div_le_div_of_nonneg_right htri (by linarith : 0 ≤ x)
  rwa [add_div, mul_div_assoc] at hdiv

private lemma conj_hasSublinearGrowth
    {f g g_inv : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))}
    (hf : Tendsto (fun x : ℝ ↦ (evalIci f x - x) / x) atTop (𝓝 0))
    (hinv2 : Metric.BoundedDist (g_inv.comp g) (Metric.SelfQuasiIsometry.id _)) :
    Tendsto (fun x : ℝ ↦ (evalIci ((g_inv.comp f).comp g) x - x) / x) atTop (𝓝 0) := by
  obtain ⟨L, C, hg_inv⟩ := g_inv.isQuasiIsometry
  obtain ⟨B, hB⟩ := hinv2
  obtain ⟨K, _, hK⟩ := div_x_bounded_of_selfQI_pos g
  have hfg_tend : Tendsto (fun x : ℝ ↦
      (evalIci f (evalIci g x) - evalIci g x) / evalIci g x) atTop (𝓝 0) :=
    hf.comp (tendsto_atTop_of_selfQI_pos g)
  have hprod : Tendsto (fun x : ℝ ↦
      |(evalIci f (evalIci g x) - evalIci g x) / evalIci g x| * |evalIci g x / x|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (by simpa using hfg_tend.abs.mul_const K)
    filter_upwards [hK] with x hxK
    exact mul_le_mul_of_nonneg_left hxK (abs_nonneg _)
  have hmain_tend : Tendsto (fun x : ℝ ↦
      L * (|(evalIci f (evalIci g x) - evalIci g x) / evalIci g x| * |evalIci g x / x|) +
        (C + B) / x) atTop (𝓝 0) := by
    simpa using (hprod.const_mul L).add
      (tendsto_const_nhds (x := C + B) |>.div_atTop tendsto_id)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmain_tend)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_atTop_of_selfQI_pos g).eventually_ge_atTop (1 : ℝ)] with x hx1 hgx1
  have hx0 : 0 ≤ x := by linarith
  have hB_x := hB ⟨x, Set.mem_Ici.mpr hx0⟩
  rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.id_apply, Subtype.dist_eq,
    Real.dist_eq] at hB_x
  have hdist := hg_inv.1.dist_le (f (g ⟨x, Set.mem_Ici.mpr hx0⟩)) (g ⟨x, Set.mem_Ici.mpr hx0⟩)
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
  have htri : |(g_inv (f (g ⟨x, Set.mem_Ici.mpr hx0⟩)) : ℝ) - x| ≤
      L * |(f (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) - (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)| +
        (C + B) := by
    have h1 := abs_add_le
      ((g_inv (f (g ⟨x, Set.mem_Ici.mpr hx0⟩)) : ℝ) - (g_inv (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ))
      ((g_inv (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) - x)
    rw [sub_add_sub_cancel] at h1
    change |(g_inv (f (g ⟨x, Set.mem_Ici.mpr hx0⟩)) : ℝ) -
        (g_inv (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ)| ≤
      L * |(f (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) - (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)| + C at hdist
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < x), evalIci_comp, evalIci_comp,
    evalIci_of_nonneg g hx0]
  have hdiv := div_le_div_of_nonneg_right htri (by linarith : 0 ≤ x)
  have hg_nn : 0 ≤ (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) :=
    Set.mem_Ici.mp (g ⟨x, Set.mem_Ici.mpr hx0⟩).2
  have hg_ne : (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) ≠ 0 := by
    rw [← evalIci_of_nonneg g hx0]; linarith
  have hev_f : evalIci f (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) =
      (f (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) :=
    evalIci_of_nonneg f hg_nn
  have hf_nn : 0 ≤ evalIci f (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) := evalIci_nonneg f _
  have hev_lhs : evalIci g_inv (evalIci f (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)) =
      (g_inv (f (g ⟨x, Set.mem_Ici.mpr hx0⟩)) : ℝ) := by
    rw [evalIci_of_nonneg g_inv hf_nn]
    exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (g_inv z : ℝ)) (Subtype.ext hev_f)
  have hrhs : (L * |(f (g ⟨x, Set.mem_Ici.mpr hx0⟩) : ℝ) -
      (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)| + (C + B)) / x =
      L * (|(evalIci f (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)) /
        (g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ)| * |(g ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) / x|) +
        (C + B) / x := by
    rw [hev_f, ← abs_mul, div_mul_div_cancel₀ hg_ne, abs_div, abs_of_pos (by linarith : 0 < x)]
    ring
  rw [hev_lhs, ← hrhs]
  exact hdiv

private def sublinearSet : Set (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :=
  {q | ∀ f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)),
    Metric.QuasiIsometryGroup.mk f = q →
      Tendsto (fun x : ℝ ↦ (evalIci f x - x) / x) atTop (𝓝 0)}

private lemma one_mem_sublinearSet : (1 : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) ∈
    sublinearSet := by
  intro f hf
  have hbd := Metric.QuasiIsometryGroup.mk_eq_one_iff.mp hf
  have hid : Tendsto (fun x : ℝ ↦
      (evalIci (Metric.SelfQuasiIsometry.id (Set.Ici (0 : ℝ))) x - x) / x) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    rw [evalIci_of_nonneg _ hx0, Metric.SelfQuasiIsometry.id_apply]; simp
  exact (hasSublinearGrowth_iff_of_boundedDist (by
    obtain ⟨B, hB⟩ := hbd; exact ⟨B, fun x ↦ hB x⟩)).mpr hid

private lemma mul_mem_sublinearSet {a b : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))}
    (ha : a ∈ sublinearSet) (hb : b ∈ sublinearSet) : a * b ∈ sublinearSet := by
  intro f hf
  obtain ⟨fa, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep a
  obtain ⟨fb, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep b
  rw [Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff] at hf
  exact (hasSublinearGrowth_iff_of_boundedDist hf).mpr
    (comp_hasSublinearGrowth (ha fa rfl) (hb fb rfl))

private lemma inv_mem_sublinearSet {a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))}
    (ha : a ∈ sublinearSet) : a⁻¹ ∈ sublinearSet := by
  intro f hf
  obtain ⟨fa, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep a
  obtain ⟨ga, hga1, hga2⟩ := fa.exists_quasiInverse
  have hga_inv : Metric.QuasiIsometryGroup.mk ga = (Metric.QuasiIsometryGroup.mk fa)⁻¹ :=
    (Metric.QuasiIsometryGroup.mk_inv_eq_iff.mpr hga1).symm
  rw [← hga_inv, Metric.QuasiIsometryGroup.mk_eq_iff] at hf
  exact (hasSublinearGrowth_iff_of_boundedDist hf).mpr
    (inv_hasSublinearGrowth (ha fa rfl) hga2)

/-- The subgroup $H \le \mathrm{QI}([0, \infty))$ consisting of classes $[f]$ with
$\lim_{x \to \infty} \frac{f(x) - x}{x} = 0$. -/
noncomputable def sublinearQISubgroup : Subgroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) where
  carrier := sublinearSet
  one_mem' := one_mem_sublinearSet
  mul_mem' := mul_mem_sublinearSet
  inv_mem' := inv_mem_sublinearSet

/-- Definitional unfolding of `sublinearQISubgroup`. -/
theorem sublinearQISubgroup_def :
    (sublinearQISubgroup : Set (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))) =
      {q | ∀ f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)),
        Metric.QuasiIsometryGroup.mk f = q →
          Tendsto (fun x : ℝ ↦ ((f ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x)
            atTop (𝓝 0)} := by
  rfl

/-- Membership characterization for `sublinearQISubgroup`. -/
theorem mem_sublinearQISubgroup_iff {q : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))} :
    q ∈ sublinearQISubgroup ↔
      ∀ f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)),
        Metric.QuasiIsometryGroup.mk f = q →
          Tendsto (fun x : ℝ ↦ ((f ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x)
            atTop (𝓝 0) := by
  rfl

/-- Representative characterization of membership in `sublinearQISubgroup`. -/
@[simp, grind =]
theorem mem_sublinearQISubgroup_mk_iff {f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))} :
    Metric.QuasiIsometryGroup.mk f ∈ sublinearQISubgroup ↔
      Tendsto (fun x : ℝ ↦ ((f ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x)
        atTop (𝓝 0) := by
  refine ⟨fun h ↦ h f rfl, fun hf g hg ↦ ?_⟩
  rw [Metric.QuasiIsometryGroup.mk_eq_iff] at hg
  exact (hasSublinearGrowth_iff_of_boundedDist hg).mpr hf

/-- `sublinearQISubgroup` is a normal subgroup of $\mathrm{QI}([0, \infty))$. -/
instance sublinearQISubgroup_normal : sublinearQISubgroup.Normal where
  conj_mem a ha g := by
    obtain ⟨fa, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep a
    obtain ⟨fg, rfl⟩ := Metric.QuasiIsometryGroup.exists_rep g
    obtain ⟨fg_inv, hfg1, _⟩ := fg.exists_quasiInverse
    have hginv : (Metric.QuasiIsometryGroup.mk fg)⁻¹ = Metric.QuasiIsometryGroup.mk fg_inv :=
      Metric.QuasiIsometryGroup.mk_inv_eq_iff.mpr hfg1
    rw [hginv, Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_mul_mk,
      mem_sublinearQISubgroup_mk_iff]
    rw [mem_sublinearQISubgroup_mk_iff] at ha
    have hc := conj_hasSublinearGrowth (f := fa) (g := fg_inv) (g_inv := fg) ha hfg1
    dsimp only [evalIci] at hc
    exact hc

end SublinearSubgroup

/-! ### Properness, Nontriviality, and Non-Simplicity Witnesses -/

section NonSimplicityProofs

private lemma log_add_one_sub_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ Real.log (y + 1) - Real.log (x + 1) ∧ Real.log (y + 1) - Real.log (x + 1) ≤ y - x := by
  have hx1 : 0 < x + 1 := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hdiv : 1 ≤ (y + 1) / (x + 1) := (one_le_div hx1).mpr (by linarith)
  rw [← Real.log_div hy1.ne' hx1.ne']
  refine ⟨Real.log_nonneg hdiv, ?_⟩
  have hle := Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
  have hsub : (y + 1) / (x + 1) - 1 = (y - x) / (x + 1) := by field_simp; ring
  have hdiv2 : (y - x) / (x + 1) ≤ y - x :=
    div_le_self (sub_nonneg.mpr hxy) (by linarith)
  linarith

/-- Self-map $x \mapsto x + \ln(x + 1)$ on $[0, \infty)$. -/
noncomputable def posLogPerturbFun (x : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨x.1 + Real.log (x.1 + 1),
    Set.mem_Ici.mpr (add_nonneg (Set.mem_Ici.mp x.2)
      (Real.log_nonneg (by linarith [Set.mem_Ici.mp x.2])))⟩

private lemma posLogPerturbFun_bilip : BiLipschitzWith 1 2 posLogPerturbFun := by
  have hstep : ∀ ⦃x y : Set.Ici (0 : ℝ)⦄, x ≤ y →
      dist x y ≤ (1 : ℝ) * dist (posLogPerturbFun x) (posLogPerturbFun y) ∧
        dist (posLogPerturbFun x) (posLogPerturbFun y) ≤ (2 : ℝ) * dist x y := by
    intro x y hxy
    have hx : 0 ≤ x.1 := Set.mem_Ici.mp x.2
    have hxy' : x.1 ≤ y.1 := hxy
    obtain ⟨hlog0, hlog_le⟩ := log_add_one_sub_bounds hx hxy'
    have hdiff_nn : 0 ≤ (posLogPerturbFun y : ℝ) - (posLogPerturbFun x : ℝ) := by
      change 0 ≤ (y.1 + Real.log (y.1 + 1)) - (x.1 + Real.log (x.1 + 1))
      linarith
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_sub_comm x.1 y.1, abs_of_nonneg (sub_nonneg.mpr hxy'),
      abs_sub_comm (posLogPerturbFun x : ℝ) (posLogPerturbFun y : ℝ), abs_of_nonneg hdiff_nn]
    change y.1 - x.1 ≤ 1 * ((y.1 + Real.log (y.1 + 1)) - (x.1 + Real.log (x.1 + 1))) ∧
      (y.1 + Real.log (y.1 + 1)) - (x.1 + Real.log (x.1 + 1)) ≤ 2 * (y.1 - x.1)
    constructor <;> linarith
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ (le_total x y).elim (fun h ↦ hstep h) fun h ↦ ?_
  obtain ⟨h1, h2⟩ := hstep h
  rw [dist_comm y x, dist_comm (posLogPerturbFun y) (posLogPerturbFun x)] at h1 h2
  exact ⟨h1, h2⟩

/-- Homeomorphism $x \mapsto x + \ln(x + 1)$ of $[0, \infty)$. -/
noncomputable def posLogPerturbHomeo : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) :=
  have hmono : StrictMono posLogPerturbFun := fun x y hxy ↦ by
    obtain ⟨hlog0, _⟩ := log_add_one_sub_bounds (Set.mem_Ici.mp x.2) hxy.le
    change x.1 + Real.log (x.1 + 1) < y.1 + Real.log (y.1 + 1)
    linarith [show x.1 < y.1 from hxy]
  have hsurj : Surjective posLogPerturbFun := fun y ↦ by
    have hy0 : 0 ≤ y.1 := Set.mem_Ici.mp y.2
    have hcont : ContinuousOn (fun t : ℝ ↦ t + Real.log (t + 1)) (Set.Icc 0 y.1) :=
      continuousOn_id.add (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const)
        fun t ht ↦ Set.mem_compl_singleton_iff.mpr (by linarith [ht.1]))
    have h0 : (0 : ℝ) + Real.log ((0 : ℝ) + 1) ≤ y.1 := by simpa using hy0
    have hy : y.1 ≤ y.1 + Real.log (y.1 + 1) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ y.1 + 1)]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hy0 hcont ⟨h0, hy⟩
    exact ⟨⟨t, Set.mem_Ici.mpr ht.1⟩, Subtype.ext hft⟩
  let e : Set.Ici (0 : ℝ) ≃ Set.Ici (0 : ℝ) :=
    Equiv.ofBijective posLogPerturbFun ⟨hmono.injective, hsurj⟩
  have he_bilip : BiLipschitzWith 1 2 e := posLogPerturbFun_bilip
  { toEquiv := e
    continuous_toFun := he_bilip.continuous
    continuous_invFun := (Equiv.biLipschitzWith_symm he_bilip).continuous }

/-- Pointwise evaluation of `posLogPerturbHomeo`. -/
@[simp, grind =]
theorem posLogPerturbHomeo_apply (x : Set.Ici (0 : ℝ)) :
    posLogPerturbHomeo x = posLogPerturbFun x := by
  rfl

/-- `posLogPerturbHomeo` is $(1, 2)$-bi-Lipschitz. -/
lemma posLogPerturbHomeo_bilip : BiLipschitzWith 1 2 posLogPerturbHomeo :=
  posLogPerturbFun_bilip

/-- The nontrivial sublinear-growth class $[x \mapsto x + \ln(x + 1)]$ in
$\mathrm{QI}([0, \infty))$. -/
noncomputable def posLogPerturb : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  Metric.QuasiIsometryGroup.mk
    (SelfQuasiIsometry.ofBiLipschitzHomeomorph posLogPerturbHomeo posLogPerturbHomeo_bilip)

/-- Definitional unfolding of `posLogPerturb`. -/
theorem posLogPerturb_def :
    posLogPerturb = Metric.QuasiIsometryGroup.mk
      (SelfQuasiIsometry.ofBiLipschitzHomeomorph posLogPerturbHomeo posLogPerturbHomeo_bilip) := by
  rfl

/-- `posLogPerturb` is nontrivial in $\mathrm{QI}([0, \infty))$. -/
theorem posLogPerturb_ne_one : posLogPerturb ≠ 1 := by
  intro h1
  rw [posLogPerturb_def, Metric.QuasiIsometryGroup.mk_eq_one_iff] at h1
  obtain ⟨B, hB⟩ := h1
  let x : ℝ := Real.exp (max B 0 + 1) - 1
  have hx0 : 0 ≤ x := by
    have : 1 ≤ Real.exp (max B 0 + 1) := Real.one_le_exp (by linarith [le_max_right B 0])
    linarith
  have hx := hB ⟨x, Set.mem_Ici.mpr hx0⟩
  rw [SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, _root_.id_eq, Subtype.dist_eq,
    Real.dist_eq, posLogPerturbHomeo_apply] at hx
  change |x + Real.log (x + 1) - x| ≤ B at hx
  have hx1 : x + 1 = Real.exp (max B 0 + 1) := by ring
  rw [add_sub_cancel_left, hx1, Real.log_exp, abs_of_pos (by linarith [le_max_right B 0])] at hx
  linarith [le_max_left B 0]

/-- `posLogPerturb` belongs to `sublinearQISubgroup`. -/
theorem posLogPerturb_mem_sublinearQISubgroup : posLogPerturb ∈ sublinearQISubgroup := by
  rw [posLogPerturb_def, mem_sublinearQISubgroup_mk_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (g := fun x : ℝ ↦ 2 * Real.sqrt (x + 1) / x)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 ≤ x := by linarith
    have hlog_pos : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have hsq : Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
      have h1 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
        rw [Real.log_sqrt (by linarith : 0 ≤ x + 1)]; ring
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x + 1))
      linarith
    have hcoe : (SelfQuasiIsometry.ofBiLipschitzHomeomorph posLogPerturbHomeo
        posLogPerturbHomeo_bilip ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) =
        x + Real.log (x + 1) := by
      rw [SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, posLogPerturbHomeo_apply]
      change max x 0 + Real.log (max x 0 + 1) = x + Real.log (x + 1)
      rw [max_eq_left hx0]
    rw [hcoe, add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_nonneg hlog_pos,
      abs_of_pos (by linarith : 0 < x)]
    exact div_le_div_of_nonneg_right hsq hx0
  · have hdiv_sq : Tendsto (fun x : ℝ ↦ (2 * Real.sqrt (x + 1) / x) ^ 2) atTop (𝓝 0) := by
      have heq : ∀ᶠ x : ℝ in atTop, (2 * Real.sqrt (x + 1) / x) ^ 2 = 4 / x + 4 / (x ^ 2) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
        have hx0 : x ≠ 0 := by linarith
        field_simp; ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have h1 : Tendsto (fun x : ℝ ↦ 4 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun x : ℝ ↦ 4 / x ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using h1.add h2
    have hsqrt := hdiv_sq.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    exact Real.sqrt_sq (by positivity)

/-- `sublinearQISubgroup` is nontrivial. -/
theorem sublinearQISubgroup_ne_bot : sublinearQISubgroup ≠ ⊥ := by
  intro hbot
  exact posLogPerturb_ne_one (Subgroup.mem_bot.mp (hbot ▸ posLogPerturb_mem_sublinearQISubgroup))

/-- Self-homeomorphism $x \mapsto 2x$ on $[0, \infty)$. -/
noncomputable def posScaleTwoHomeo : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ) where
  toFun x := ⟨2 * x.1, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp x.2])⟩
  invFun y := ⟨y.1 / 2, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp y.2])⟩
  left_inv x := Subtype.ext (by ring)
  right_inv y := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const 2).subtype_mk _

/-- `posScaleTwoHomeo` is $(2, 2)$-bi-Lipschitz. -/
lemma posScaleTwoHomeo_bilip : BiLipschitzWith 2 2 posScaleTwoHomeo := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  simp only [posScaleTwoHomeo, Subtype.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  change |x.1 - y.1| ≤ 2 * |2 * x.1 - 2 * y.1| ∧ |2 * x.1 - 2 * y.1| ≤ 2 * |x.1 - y.1|
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  constructor <;> nlinarith [abs_nonneg (x.1 - y.1)]

/-- The scaling class $[x \mapsto 2x]$ in $\mathrm{QI}([0, \infty))$. -/
noncomputable def posScaleTwo : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
  Metric.QuasiIsometryGroup.mk
    (SelfQuasiIsometry.ofBiLipschitzHomeomorph posScaleTwoHomeo posScaleTwoHomeo_bilip)

/-- Definitional unfolding of `posScaleTwo`. -/
theorem posScaleTwo_def :
    posScaleTwo = Metric.QuasiIsometryGroup.mk
      (SelfQuasiIsometry.ofBiLipschitzHomeomorph posScaleTwoHomeo posScaleTwoHomeo_bilip) := by
  rfl

/-- `posScaleTwo` does not belong to `sublinearQISubgroup`. -/
theorem posScaleTwo_notMem_sublinearQISubgroup : posScaleTwo ∉ sublinearQISubgroup := by
  rw [posScaleTwo_def, mem_sublinearQISubgroup_mk_iff]
  intro htend
  have heq : ∀ᶠ x : ℝ in atTop,
      ((SelfQuasiIsometry.ofBiLipschitzHomeomorph posScaleTwoHomeo posScaleTwoHomeo_bilip
        ⟨max x 0, Set.mem_Ici.mpr (le_max_right x 0)⟩ : ℝ) - x) / x = 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 ≤ x := by linarith
    rw [SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply]
    change (2 * max x 0 - x) / x = 1
    rw [max_eq_left hx0]
    field_simp [show x ≠ 0 by linarith]; ring
  have h1 : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 0) := htend.congr' heq
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- `sublinearQISubgroup` is a proper subgroup of $\mathrm{QI}([0, \infty))$. -/
theorem sublinearQISubgroup_ne_top : sublinearQISubgroup ≠ ⊤ := fun htop ↦
  posScaleTwo_notMem_sublinearQISubgroup (htop ▸ Subgroup.mem_top posScaleTwo)

/-- `sublinearQISubgroup` is a proper nontrivial normal subgroup of
$\mathrm{QI}([0, \infty))$, and in particular $\mathrm{QI}([0, \infty))$ is not simple. -/
theorem theorem_2_2 :
    sublinearQISubgroup.Normal ∧ sublinearQISubgroup ≠ ⊥ ∧ sublinearQISubgroup ≠ ⊤ ∧
      ¬ IsSimpleGroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) := by
  refine ⟨sublinearQISubgroup_normal, sublinearQISubgroup_ne_bot, sublinearQISubgroup_ne_top, ?_⟩
  intro hsimple
  rcases hsimple.eq_bot_or_eq_top_of_normal sublinearQISubgroup with hbot | htop
  · exact sublinearQISubgroup_ne_bot hbot
  · exact sublinearQISubgroup_ne_top htop

/-- Neither $\mathrm{QI}^+(\mathbb{R})$ nor $\mathrm{QI}([0, \infty))$ is a simple group. -/
theorem theorem_1_1 :
    ¬ IsSimpleGroup orientationPreservingQI ∧
      ¬ IsSimpleGroup (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) := by
  refine ⟨fun hsimple ↦ ?_, theorem_2_2.2.2.2⟩
  let π₁ : orientationPreservingQI →* Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) :=
    (MonoidHom.fst (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
      (Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ)))).comp
      orientationPreservingQIMulEquivProd.toMonoidHom
  let N : Subgroup orientationPreservingQI := sublinearQISubgroup.comap π₁
  have _ : N.Normal := Subgroup.Normal.comap sublinearQISubgroup_normal π₁
  rcases hsimple.eq_bot_or_eq_top_of_normal N with hbot | htop
  · have hmem : (⟨extPosHom posLogPerturb,
        extPosHom_mem_orientationPreservingQI posLogPerturb⟩ : orientationPreservingQI) ∈ N := by
      change π₁ ⟨extPosHom posLogPerturb, _⟩ ∈ sublinearQISubgroup
      have hval : (⟨extPosHom posLogPerturb,
          extPosHom_mem_orientationPreservingQI posLogPerturb⟩ : orientationPreservingQI) =
          ⟨extPosHom posLogPerturb * extNegHom 1,
            extPosHom_mul_extNegHom_mem_orientationPreservingQI posLogPerturb 1⟩ :=
        Subtype.ext (by simp)
      dsimp only [π₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [hval, orientationPreservingQIMulEquivProd_apply_extPosHom_mul_extNegHom]
      exact posLogPerturb_mem_sublinearQISubgroup
    rw [hbot, Subgroup.mem_bot] at hmem
    have h1 : extPosHom posLogPerturb = 1 := congrArg Subtype.val hmem
    exact posLogPerturb_ne_one (injective_extPosHom (h1.trans extPosHom.map_one.symm))
  · have hmem : (⟨extPosHom posScaleTwo,
        extPosHom_mem_orientationPreservingQI posScaleTwo⟩ : orientationPreservingQI) ∈ N := by
      rw [htop]; exact Subgroup.mem_top _
    change π₁ ⟨extPosHom posScaleTwo, _⟩ ∈ sublinearQISubgroup at hmem
    have hval : (⟨extPosHom posScaleTwo,
        extPosHom_mem_orientationPreservingQI posScaleTwo⟩ : orientationPreservingQI) =
        ⟨extPosHom posScaleTwo * extNegHom 1,
          extPosHom_mul_extNegHom_mem_orientationPreservingQI posScaleTwo 1⟩ :=
      Subtype.ext (by simp)
    dsimp only [π₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hmem
    rw [hval, orientationPreservingQIMulEquivProd_apply_extPosHom_mul_extNegHom] at hmem
    exact posScaleTwo_notMem_sublinearQISubgroup hmem

end NonSimplicityProofs

end Papers.arxiv_2202_04911

end
