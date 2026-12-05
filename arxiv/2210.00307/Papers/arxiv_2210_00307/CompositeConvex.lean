module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Primal Characterizations of Error Bounds for Composite-convex Inequalities",
   arXiv:2210.00307, https://arxiv.org/abs/2210.00307. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_00307.ErrorBoundModulus
public import Papers.arxiv_2210_00307.SmoothPreimageShapiro
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Continuous

/-!
# Primal Error Bound Characterizations for Composite-Convex Inequalities

This module formalizes Section 4.2 (lines 1113–1280) of Wei, Théra, and Yao,
*Primal Characterizations of Error Bounds for Composite-convex Inequalities* (`arXiv:2210.00307v1`),
under standard Lean axioms.

## Main declarations

- **Right-hand lower Dini directional derivative and Hadamard comparison**:
  `rightDirDeriv`, `rightDirDeriv_def`, `hadamardLowerDeriv_le_rightDirDeriv`,
  `rightDirDeriv_eq_hadamardLowerDeriv_of_locallyLipschitzOn`.
- **Phelps Proposition 1.6 on Banach spaces**:
  `locallyLipschitzOn_toReal_interior_effDom`,
  `exists_ball_lipschitz_toReal_of_mem_interior_effDom`.
- **Composite lower Hadamard directional derivative identity (Lemma 4.1)**:
  `eventually_hadamardLowerDeriv_comp_eq_rightDirDeriv`.
- **Composite primal excess and error bound modulus formulas (Theorems 4.4 and 4.5)**:
  `compositePrimalExcessAt`, `compositePrimalExcessAt_def`,
  `eventually_primalExcessAt_comp_eq_compositePrimalExcessAt`,
  `localErrorBoundModulus_comp_eq_limsup`,
  `hasLocalErrorBoundAt_comp_iff_limsup_lt_top`,
  `localErrorBoundModulus_comp_eq_limsup_of_continuous`,
  `hasLocalErrorBoundAt_comp_iff_limsup_lt_top_of_continuous`.
- **Worked examples and multidimensional witness**:
  `example_four_one`, `example_four_two`, `theorem_four_five_nonvacuous_witness_fin2`.

## Source correspondence

- Directional derivative $\mathbf{d}^+ f(y, v)$ and Phelps Proposition 1.6
  (`\cite[Proposition 1.6]{Ph}`, lines 1132, 1154–1157): `rightDirDeriv`,
  `hadamardLowerDeriv_le_rightDirDeriv`,
  `rightDirDeriv_eq_hadamardLowerDeriv_of_locallyLipschitzOn`,
  `locallyLipschitzOn_toReal_interior_effDom`,
  `exists_ball_lipschitz_toReal_of_mem_interior_effDom`.
- Lemma 4.1 (`\label{lemma:lem10}`, Equation `\label{3.17}`, lines 1146–1179):
  `eventually_hadamardLowerDeriv_comp_eq_rightDirDeriv`.
- Theorem 4.4 (`\label{theorem:th4}`, lines 1128–1226):
  `compositePrimalExcessAt`, `eventually_primalExcessAt_comp_eq_compositePrimalExcessAt`,
  `localErrorBoundModulus_comp_eq_limsup`, `hasLocalErrorBoundAt_comp_iff_limsup_lt_top`.
- Theorem 4.5 (`\label{th5}`, lines 1236–1249):
  `localErrorBoundModulus_comp_eq_limsup_of_continuous`,
  `hasLocalErrorBoundAt_comp_iff_limsup_lt_top_of_continuous`.
- Example 4.1 (lines 1254–1266): `example_four_one`.
- Example 4.2 (lines 1271–1279): `example_four_two`.
-/

public section

open Filter Function Metric Set
open scoped Topology Pointwise ENNReal NNReal

namespace Papers.arxiv_2210_00307

/-! ### Section 4.2a: Right-hand directional derivative and Hadamard comparison -/

section RightDirDeriv

/-- Right-hand lower Dini directional derivative
$\mathbf{d}^+ f(y, v) = \liminf_{t \to 0^+} t^{-1}(f(y + t v) - f(y))$
of $f : Y \to \overline{\mathbb{R}}$ at $y$ along direction $v$. -/
@[expose] noncomputable def rightDirDeriv {Y : Type*} [Add Y] [SMul ℝ Y]
    (f : Y → EReal) (y v : Y) : EReal :=
  Filter.liminf (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (y + t • v) - f y)) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `rightDirDeriv`. -/
theorem rightDirDeriv_def {Y : Type*} [Add Y] [SMul ℝ Y]
    (f : Y → EReal) (y v : Y) :
    rightDirDeriv f y v =
      Filter.liminf (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (y + t • v) - f y))
        (𝓝[>] (0 : ℝ)) := rfl

/-- The lower Hadamard directional derivative never exceeds the right-hand lower Dini
directional derivative: $\varphi'_H(y; v) \le \mathbf{d}^+ \varphi(y, v)$. -/
theorem hadamardLowerDeriv_le_rightDirDeriv {Y : Type*} [TopologicalSpace Y] [Add Y] [SMul ℝ Y]
    (f : Y → EReal) (y v : Y) :
    hadamardLowerDeriv f y v ≤ rightDirDeriv f y v := by
  have htend : Tendsto (fun t : ℝ ↦ (t, v)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v) :=
    tendsto_id.prodMk (tendsto_const_nhds (x := v))
  exact htend.liminf_le_liminf_comp

private theorem ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε > (0 : ℝ), a ≤ b + (ε : EReal)) : a ≤ b := by
  rcases eq_top_or_lt_top b with rfl | hb_top
  · exact le_top
  rcases eq_or_ne b ⊥ with rfl | hb_bot
  · have h1 := h 1 zero_lt_one
    rwa [EReal.bot_add] at h1
  lift b to ℝ using ⟨hb_top.ne, hb_bot⟩
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact bot_le
  rcases eq_top_or_lt_top a with rfl | ha_top
  · have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add] at h1
    exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
  lift a to ℝ using ⟨ha_top.ne, ha_bot⟩
  exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
    have hε' := h ε hε
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at hε'

private theorem ereal_add_coe_sub_coe (x : EReal) (c : ℝ) :
    (x + (c : EReal)) + ((-c : ℝ) : EReal) = x := by
  rcases eq_or_ne x ⊥ with rfl | hx_bot
  · simp
  rcases eq_top_or_lt_top x with rfl | hx_top
  · simp
  lift x to ℝ using ⟨hx_top.ne, hx_bot⟩
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

private theorem liminf_add_coe_le {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    Filter.liminf (fun a ↦ u a + (c : EReal)) l ≤ Filter.liminf u l + (c : EReal) := by
  rw [Filter.liminf_eq]
  refine sSup_le fun b hb ↦ ?_
  have hb' : ∀ᶠ a in l, b + ((-c : ℝ) : EReal) ≤ u a := by
    filter_upwards [hb] with a ha
    have h1 : b + ((-c : ℝ) : EReal) ≤ (u a + (c : EReal)) + ((-c : ℝ) : EReal) :=
      add_le_add_left ha _
    rwa [ereal_add_coe_sub_coe (u a) c] at h1
  have hle : b + ((-c : ℝ) : EReal) ≤ Filter.liminf u l := by
    rw [Filter.liminf_eq]
    exact le_sSup hb'
  have hle' : (b + ((-c : ℝ) : EReal)) + (c : EReal) ≤ Filter.liminf u l + (c : EReal) :=
    add_le_add_left hle _
  rw [add_assoc b, add_comm ((-c : ℝ) : EReal) (c : EReal), ← add_assoc b,
    ereal_add_coe_sub_coe b c] at hle'
  exact hle'

private theorem liminf_comp_fst_eq {α β : Type*} [TopologicalSpace β]
    (l₁ : Filter α) (y₀ : β) (u : α → EReal) :
    Filter.liminf (fun p : α × β ↦ u p.1) (l₁ ×ˢ 𝓝 y₀) = Filter.liminf u l₁ := by
  refine le_antisymm ?_ tendsto_fst.liminf_le_liminf_comp
  have htend : Tendsto (fun a : α ↦ (a, y₀)) l₁ (l₁ ×ˢ 𝓝 y₀) :=
    tendsto_id.prodMk (tendsto_const_nhds (x := y₀) (f := l₁))
  exact htend.liminf_le_liminf_comp

/-- When `y ∈ interior (effDom f)` and `z ↦ (f z).toReal` is locally Lipschitz on
`interior (effDom f)`, the right-hand lower Dini directional derivative and lower Hadamard
directional derivative agree: $\mathbf{d}^+ f(y, v) = f'_H(y; v)$. -/
theorem rightDirDeriv_eq_hadamardLowerDeriv_of_locallyLipschitzOn
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → EReal} (hbot : ∀ z, f z ≠ ⊥)
    {y : Y} (hy : y ∈ interior (effDom f))
    (hlip : LocallyLipschitzOn (interior (effDom f)) (fun z ↦ (f z).toReal)) (v : Y) :
    rightDirDeriv f y v = hadamardLowerDeriv f y v := by
  refine le_antisymm ?_ (hadamardLowerDeriv_le_rightDirDeriv f y v)
  obtain ⟨K, W, hW_within, hKW⟩ := hlip hy
  have hW_nhds : W ∈ 𝓝 y := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hy)] at hW_within
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hW_nhds (isOpen_interior.mem_nhds hy))
  have hy_ball : y ∈ Metric.ball y r := Metric.mem_ball_self hr
  have hf_coe : ∀ z ∈ Metric.ball y r, ((f z).toReal : EReal) = f z := fun z hz ↦
    EReal.coe_toReal ((interior_subset (hball hz).2 : z ∈ effDom f).ne) (hbot z)
  let L : ℝ := (K : ℝ) + 1
  have hL : 0 < L := by positivity
  have hlip_ball : ∀ z₁ ∈ Metric.ball y r, ∀ z₂ ∈ Metric.ball y r,
      |(f z₁).toReal - (f z₂).toReal| ≤ L * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hd : dist ((f z₁).toReal) ((f z₂).toReal) ≤ K * dist z₁ z₂ :=
      hKW.dist_le_mul z₁ (hball hz₁).1 z₂ (hball hz₂).1
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  let l : Filter (ℝ × Y) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v
  let Q₁ : ℝ × Y → EReal :=
    fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (y + p.1 • p.2) - f y)
  let Q₂ : ℝ × Y → EReal :=
    fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (y + p.1 • v) - f y)
  have ht_pos : ∀ᶠ p : ℝ × Y in l, 0 < p.1 :=
    tendsto_fst (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
  have ht_nhds : Tendsto (fun p : ℝ × Y ↦ p.1) l (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hv'_nhds : Tendsto (fun p : ℝ × Y ↦ p.2) l (𝓝 v) := tendsto_snd
  have hshift₁ : Tendsto (fun p : ℝ × Y ↦ y + p.1 • p.2) l (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (ht_nhds.smul hv'_nhds)
  have hshift₂ : Tendsto (fun p : ℝ × Y ↦ y + p.1 • v) l (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (ht_nhds.smul_const v)
  have hb₁ : ∀ᶠ p : ℝ × Y in l, y + p.1 • p.2 ∈ Metric.ball y r :=
    hshift₁.eventually (Metric.ball_mem_nhds y hr)
  have hb₂ : ∀ᶠ p : ℝ × Y in l, y + p.1 • v ∈ Metric.ball y r :=
    hshift₂.eventually (Metric.ball_mem_nhds y hr)
  have hv_close : ∀ᶠ p : ℝ × Y in l, ‖v - p.2‖ < ε / L := by
    have hnorm : Tendsto (fun p : ℝ × Y ↦ ‖v - p.2‖) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := v)).sub hv'_nhds).norm
    exact hnorm.eventually (Iio_mem_nhds (div_pos hε hL))
  have hpw : ∀ᶠ p : ℝ × Y in l, Q₂ p ≤ Q₁ p + (ε : EReal) := by
    filter_upwards [ht_pos, hb₁, hb₂, hv_close] with p hp_pos hp_b₁ hp_b₂ hp_v
    dsimp [Q₁, Q₂]
    rw [← hf_coe (y + p.1 • p.2) hp_b₁, ← hf_coe (y + p.1 • v) hp_b₂, ← hf_coe y hy_ball,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hdiff : |(f (y + p.1 • v)).toReal - (f (y + p.1 • p.2)).toReal| ≤
        L * (p.1 * ‖v - p.2‖) := by
      calc
        |(f (y + p.1 • v)).toReal - (f (y + p.1 • p.2)).toReal|
          ≤ L * ‖(y + p.1 • v) - (y + p.1 • p.2)‖ := hlip_ball _ hp_b₂ _ hp_b₁
        _ = L * (p.1 * ‖v - p.2‖) := by
            have hrew : (y + p.1 • v) - (y + p.1 • p.2) = p.1 • (v - p.2) := by
              rw [add_sub_add_left_eq_sub, ← smul_sub]
            rw [hrew, norm_smul, Real.norm_of_nonneg hp_pos.le]
    have hsec : p.1⁻¹ * ((f (y + p.1 • v)).toReal - (f y).toReal) -
        p.1⁻¹ * ((f (y + p.1 • p.2)).toReal - (f y).toReal) ≤ ε := by
      have hrew : p.1⁻¹ * ((f (y + p.1 • v)).toReal - (f y).toReal) -
          p.1⁻¹ * ((f (y + p.1 • p.2)).toReal - (f y).toReal) =
            p.1⁻¹ * ((f (y + p.1 • v)).toReal - (f (y + p.1 • p.2)).toReal) := by ring
      rw [hrew]
      calc
        p.1⁻¹ * ((f (y + p.1 • v)).toReal - (f (y + p.1 • p.2)).toReal)
          ≤ p.1⁻¹ * |(f (y + p.1 • v)).toReal - (f (y + p.1 • p.2)).toReal| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hp_pos.le)
        _ ≤ p.1⁻¹ * (L * (p.1 * ‖v - p.2‖)) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hp_pos.le)
        _ = L * ‖v - p.2‖ := by field_simp [hp_pos.ne']
        _ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left hp_v.le hL.le
        _ = ε := mul_div_cancel₀ ε hL.ne'
    linarith
  have hlim_le : Filter.liminf Q₂ l ≤ Filter.liminf (fun p ↦ Q₁ p + (ε : EReal)) l :=
    Filter.liminf_le_liminf hpw
  have hQ₂_eq : Filter.liminf Q₂ l = rightDirDeriv f y v :=
    liminf_comp_fst_eq (𝓝[>] (0 : ℝ)) v
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (y + t • v) - f y))
  rw [hQ₂_eq] at hlim_le
  exact hlim_le.trans (liminf_add_coe_le Q₁ ε)

end RightDirDeriv

/-! ### Section 4.2b: Phelps Proposition 1.6 on Banach spaces -/

section PhelpsLocalLipschitz

/-- **Phelps Proposition 1.6 (`\cite[Proposition 1.6]{Ph}`)**: If `Y` is a real Banach space and
`f : Y → EReal` is proper, lower semicontinuous, and convex, then `y ↦ (f y).toReal` is locally
Lipschitz continuous on `interior (effDom f)`. -/
theorem locallyLipschitzOn_toReal_interior_effDom
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f)) :
    LocallyLipschitzOn (interior (effDom f)) (fun y ↦ (f y).toReal) := by
  set U : Set Y := interior (effDom f)
  rcases U.eq_empty_or_nonempty with hemp | hU_ne
  · simp [hemp]
  let E : ℕ → Set Y := fun n ↦ {y : Y | f y ≤ (n : EReal)}
  have hE_cl : ∀ n : ℕ, IsClosed (E n) := fun n ↦ hlsc.isClosed_preimage (n : EReal)
  have hU_sub : U ⊆ ⋃ n : ℕ, E n := by
    intro y hy
    have hy_dom : y ∈ effDom f := interior_subset hy
    have hy_ne_bot : f y ≠ ⊥ := hprop.ne_bot y
    have hy_ne_top : f y ≠ ⊤ := hy_dom.ne
    set v : EReal := f y
    lift v to ℝ using ⟨hy_ne_top, hy_ne_bot⟩ with r hr
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change v ≤ (n : EReal)
    rw [← hr]
    exact EReal.coe_le_coe_iff.mpr hn
  have hex_int : ∃ n : ℕ, (interior (E n)).Nonempty := by
    by_contra hall
    push Not at hall
    have hdense_compl : ∀ n : ℕ, Dense (E n)ᶜ := fun n ↦ by
      rw [dense_iff_inter_open]
      intro W hW ⟨x, hxW⟩
      by_contra hdisj
      have hsub : W ⊆ E n := fun z hzW ↦ by
        by_contra hzE
        exact hdisj ⟨z, hzW, hzE⟩
      have hx_int : x ∈ interior (E n) := interior_maximal hsub hW hxW
      rw [hall n] at hx_int
      exact hx_int
    have hdense_iInter : Dense (⋂ n : ℕ, (E n)ᶜ) :=
      BaireSpace.baire_property (fun n : ℕ ↦ (E n)ᶜ) (fun n ↦ (hE_cl n).isOpen_compl) hdense_compl
    have hdense_U : Dense Uᶜ := by
      rw [← compl_iUnion] at hdense_iInter
      exact hdense_iInter.mono (compl_subset_compl.mpr hU_sub)
    obtain ⟨x, hxU⟩ := hU_ne
    obtain ⟨z, hz_U, hz_compl⟩ := hdense_U.inter_open_nonempty U isOpen_interior ⟨x, hxU⟩
    exact hz_compl hz_U
  obtain ⟨n, x₀, hx₀_int⟩ := hex_int
  have hEn_dom : E n ⊆ effDom f := fun y hy ↦
    lt_of_le_of_lt hy (EReal.coe_lt_top _)
  have hx₀_U : x₀ ∈ U := interior_mono hEn_dom hx₀_int
  have hbnd : (𝓝 x₀).IsBoundedUnder (· ≤ ·) (fun y ↦ (f y).toReal) := by
    refine ⟨(n : ℝ), Filter.eventually_map.mpr ?_⟩
    filter_upwards [(mem_interior_iff_mem_nhds (s := E n)).mp hx₀_int] with y hy
    change f y ≤ ((n : ℝ) : EReal) at hy
    have hle := EReal.toReal_le_toReal hy (hprop.ne_bot y) (EReal.coe_ne_top (n : ℝ))
    rwa [EReal.toReal_coe] at hle
  have hconv_dom : ConvexOn ℝ (effDom f) (fun y ↦ (f y).toReal) := by
    have hdom_eq : {y : Y | f y ≠ ⊤} = effDom f := by
      ext y; simp [lt_top_iff_ne_top]
    simpa [hdom_eq] using TauCeti.convexOn_toReal hconv hprop.ne_bot
  have hconv_U : ConvexOn ℝ U (fun y ↦ (f y).toReal) :=
    hconv_dom.subset interior_subset hconv_dom.1.interior
  have htfae := (hconv_U.continuousOn_tfae isOpen_interior hU_ne).out 4 1
  exact htfae.mp ⟨x₀, hx₀_U, hbnd⟩

/-- Ball-level corollary of Phelps Proposition 1.6: at every `yBar ∈ interior (effDom f)` in a
real Banach space, there exist `L > 0` and `r > 0` such that
`Metric.ball yBar r ⊆ interior (effDom f)` and `|(f y₁).toReal - (f y₂).toReal| ≤ L * ‖y₁ - y₂‖`
for all `y₁, y₂ ∈ Metric.ball yBar r`. -/
theorem exists_ball_lipschitz_toReal_of_mem_interior_effDom
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f))
    {yBar : Y} (hyBar : yBar ∈ interior (effDom f)) :
    ∃ L > (0 : ℝ), ∃ r > (0 : ℝ), Metric.ball yBar r ⊆ interior (effDom f) ∧
      ∀ y₁ ∈ Metric.ball yBar r, ∀ y₂ ∈ Metric.ball yBar r,
        |(f y₁).toReal - (f y₂).toReal| ≤ L * ‖y₁ - y₂‖ := by
  have hlip := locallyLipschitzOn_toReal_interior_effDom hprop hlsc hconv hyBar
  obtain ⟨K, W, hW_within, hKW⟩ := hlip
  have hW_nhds : W ∈ 𝓝 yBar := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hyBar)] at hW_within
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hW_nhds (isOpen_interior.mem_nhds hyBar))
  refine ⟨(K : ℝ) + 1, by positivity, r, hr, fun y hy ↦ (hball hy).2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hd : dist ((f y₁).toReal) ((f y₂).toReal) ≤ K * dist y₁ y₂ :=
    hKW.dist_le_mul y₁ (hball hy₁).1 y₂ (hball hy₂).1
  rw [Real.dist_eq, dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end PhelpsLocalLipschitz

/-! ### Section 4.2c: Lemma 4.1 (Composite lower Hadamard directional derivative) -/

section CompositeHadamardLemma

/-- **Lemma 4.1 (`\label{lemma:lem10}`, Equation `\label{3.17}`)**: If `Y` is a real Banach space,
`f : Y → EReal` is proper, lower semicontinuous, and convex, `g : X → Y` is continuously
differentiable (`ContDiff ℝ 1 g`), and `g xBar ∈ interior (effDom f)`, then there exists `δ > 0`
such that `(f ∘ g)'_H(x; h) = \mathbf{d}^+ f(g(x), \nabla g(x)(h))` for every
`x ∈ Metric.ball xBar δ` and every `h : X`. -/
theorem eventually_hadamardLowerDeriv_comp_eq_rightDirDeriv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    {xBar : X} (hg_xBar : g xBar ∈ interior (effDom f)) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ, ∀ h : X,
      hadamardLowerDeriv (f ∘ g) x h = rightDirDeriv f (g x) (fderiv ℝ g x h) := by
  obtain ⟨L, hL, r, hr, hball_dom, hlip⟩ :=
    exists_ball_lipschitz_toReal_of_mem_interior_effDom hprop hlsc hconv hg_xBar
  have hf_coe : ∀ y ∈ Metric.ball (g xBar) r, ((f y).toReal : EReal) = f y := fun y hy ↦
    EReal.coe_toReal ((interior_subset (hball_dom hy) : y ∈ effDom f).ne) (hprop.ne_bot y)
  obtain ⟨δ, hδ, hg_ball⟩ := (Metric.mem_nhds_iff (x := xBar)).mp
    (hg.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g xBar) hr))
  refine ⟨δ, hδ, fun x hx h ↦ ?_⟩
  have hgx_ball : g x ∈ Metric.ball (g xBar) r := hg_ball hx
  have hdiff_x : DifferentiableAt ℝ g x := hg.differentiable one_ne_zero x
  let l : Filter (ℝ × X) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 h
  let Q₁ : ℝ × X → EReal :=
    fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (g (x + p.1 • p.2)) - f (g x))
  let Q₂ : ℝ × X → EReal :=
    fun p ↦ ((p.1⁻¹ : ℝ) : EReal) * (f (g x + p.1 • fderiv ℝ g x h) - f (g x))
  have hQ₂_eq : Filter.liminf Q₂ l = rightDirDeriv f (g x) (fderiv ℝ g x h) :=
    liminf_comp_fst_eq (𝓝[>] (0 : ℝ)) h
      (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (f (g x + t • fderiv ℝ g x h) - f (g x)))
  have h_approx : ∀ ε > (0 : ℝ),
      (∀ᶠ p : ℝ × X in l, Q₁ p ≤ Q₂ p + (ε : EReal)) ∧
      (∀ᶠ p : ℝ × X in l, Q₂ p ≤ Q₁ p + (ε : EReal)) := by
    intro ε hε
    set η : ℝ := ε / (2 * L * (‖h‖ + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have h_littleo := hdiff_x.hasFDerivAt.isLittleO.bound hη
    have ht_pos : ∀ᶠ p : ℝ × X in l, 0 < p.1 :=
      tendsto_fst (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
    have ht_nhds : Tendsto (fun p : ℝ × X ↦ p.1) l (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hh'_nhds : Tendsto (fun p : ℝ × X ↦ p.2) l (𝓝 h) := tendsto_snd
    have hshift_x : Tendsto (fun p : ℝ × X ↦ x + p.1 • p.2) l (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (ht_nhds.smul hh'_nhds)
    have hshift_g₁ : Tendsto (fun p : ℝ × X ↦ g (x + p.1 • p.2)) l (𝓝 (g x)) :=
      (hdiff_x.continuousAt.tendsto).comp hshift_x
    have hshift_g₂ : Tendsto (fun p : ℝ × X ↦ g x + p.1 • fderiv ℝ g x h) l (𝓝 (g x)) := by
      simpa using (tendsto_const_nhds (x := g x)).add (ht_nhds.smul_const (fderiv ℝ g x h))
    have hb₁ : ∀ᶠ p : ℝ × X in l, g (x + p.1 • p.2) ∈ Metric.ball (g xBar) r :=
      hshift_g₁.eventually (Metric.isOpen_ball.mem_nhds hgx_ball)
    have hb₂ : ∀ᶠ p : ℝ × X in l, g x + p.1 • fderiv ℝ g x h ∈ Metric.ball (g xBar) r :=
      hshift_g₂.eventually (Metric.isOpen_ball.mem_nhds hgx_ball)
    have htaylor : ∀ᶠ p : ℝ × X in l,
        ‖g (x + p.1 • p.2) - g x - fderiv ℝ g x (p.1 • p.2)‖ ≤ η * ‖p.1 • p.2‖ := by
      filter_upwards [hshift_x.eventually h_littleo] with p hp
      simpa [add_sub_cancel_left] using hp
    have hh'_norm : ∀ᶠ p : ℝ × X in l, ‖p.2‖ < ‖h‖ + 1 :=
      hh'_nhds.norm.eventually (Iio_mem_nhds (lt_add_one ‖h‖))
    have hlin_close : ∀ᶠ p : ℝ × X in l, ‖fderiv ℝ g x (p.2 - h)‖ < ε / (2 * L) := by
      have hlim : Tendsto (fun p : ℝ × X ↦ ‖fderiv ℝ g x (p.2 - h)‖) l (𝓝 0) := by
        have hsub : Tendsto (fun p : ℝ × X ↦ p.2 - h) l (𝓝 0) := by
          simpa using hh'_nhds.sub (tendsto_const_nhds (x := h))
        simpa using ((fderiv ℝ g x).continuous.tendsto 0).comp hsub |>.norm
      exact hlim.eventually (Iio_mem_nhds (div_pos hε (by positivity)))
    have hbound_real : ∀ᶠ p : ℝ × X in l,
        |p.1⁻¹ * ((f (g (x + p.1 • p.2))).toReal - (f (g x)).toReal) -
          p.1⁻¹ * ((f (g x + p.1 • fderiv ℝ g x h)).toReal - (f (g x)).toReal)| ≤ ε := by
      filter_upwards [ht_pos, hb₁, hb₂, htaylor, hh'_norm, hlin_close] with
        p hp_pos hp_b₁ hp_b₂ hp_tay hp_hn hp_lin
      have hrew_g : g (x + p.1 • p.2) - (g x + p.1 • fderiv ℝ g x h) =
          (g (x + p.1 • p.2) - g x - fderiv ℝ g x (p.1 • p.2)) +
            p.1 • fderiv ℝ g x (p.2 - h) := by
        rw [map_smul, map_sub, smul_sub]
        abel
      have hnorm_g : ‖g (x + p.1 • p.2) - (g x + p.1 • fderiv ℝ g x h)‖ ≤ p.1 * (ε / L) := by
        calc
          ‖g (x + p.1 • p.2) - (g x + p.1 • fderiv ℝ g x h)‖
            ≤ ‖g (x + p.1 • p.2) - g x - fderiv ℝ g x (p.1 • p.2)‖ +
                ‖p.1 • fderiv ℝ g x (p.2 - h)‖ := by rw [hrew_g]; exact norm_add_le _ _
          _ ≤ η * ‖p.1 • p.2‖ + p.1 * ‖fderiv ℝ g x (p.2 - h)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hp_pos.le]
              exact add_le_add_left hp_tay _
          _ = p.1 * (η * ‖p.2‖ + ‖fderiv ℝ g x (p.2 - h)‖) := by
              rw [norm_smul, Real.norm_of_nonneg hp_pos.le]
              ring
          _ ≤ p.1 * (η * (‖h‖ + 1) + ε / (2 * L)) := by gcongr
          _ = p.1 * (ε / L) := by
              have hη_mul : η * (‖h‖ + 1) = ε / (2 * L) := by
                dsimp [η]
                field_simp [hL.ne', (show ‖h‖ + 1 ≠ 0 by positivity)]
              rw [hη_mul]
              ring
      have hrew_sec : p.1⁻¹ * ((f (g (x + p.1 • p.2))).toReal - (f (g x)).toReal) -
          p.1⁻¹ * ((f (g x + p.1 • fderiv ℝ g x h)).toReal - (f (g x)).toReal) =
            p.1⁻¹ * ((f (g (x + p.1 • p.2))).toReal -
              (f (g x + p.1 • fderiv ℝ g x h)).toReal) := by ring
      rw [hrew_sec, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp_pos.le)]
      calc
        p.1⁻¹ * |(f (g (x + p.1 • p.2))).toReal - (f (g x + p.1 • fderiv ℝ g x h)).toReal|
          ≤ p.1⁻¹ * (L * ‖g (x + p.1 • p.2) - (g x + p.1 • fderiv ℝ g x h)‖) :=
              mul_le_mul_of_nonneg_left (hlip _ hp_b₁ _ hp_b₂) (inv_nonneg.mpr hp_pos.le)
        _ ≤ p.1⁻¹ * (L * (p.1 * (ε / L))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnorm_g hL.le) (inv_nonneg.mpr hp_pos.le)
        _ = ε := by field_simp [hp_pos.ne', hL.ne']
    refine ⟨?_, ?_⟩
    · filter_upwards [hb₁, hb₂, hbound_real] with p hp_b₁ hp_b₂ hbr
      dsimp [Q₁, Q₂]
      rw [← hf_coe _ hp_b₁, ← hf_coe _ hp_b₂, ← hf_coe _ hgx_ball,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [(abs_le.mp hbr).2]
    · filter_upwards [hb₁, hb₂, hbound_real] with p hp_b₁ hp_b₂ hbr
      dsimp [Q₁, Q₂]
      rw [← hf_coe _ hp_b₁, ← hf_coe _ hp_b₂, ← hf_coe _ hgx_ball,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [(abs_le.mp hbr).1]
  refine le_antisymm ?_ ?_
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := Filter.liminf_le_liminf (h_approx ε hε).1
    exact h1.trans ((liminf_add_coe_le Q₂ ε).trans_eq (by rw [hQ₂_eq]))
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h2 := Filter.liminf_le_liminf (h_approx ε hε).2
    rw [hQ₂_eq] at h2
    exact h2.trans (liminf_add_coe_le Q₁ ε)

end CompositeHadamardLemma

/-! ### Section 4.2d: Composite primal excess and Theorems 4.4 and 4.5 -/

section CompositeErrorBounds

/-- Pointwise *composite primal excess*
$\mathbf{e}(\{h \in X \mid \mathbf{d}^+ f(g(x), \nabla g(x)(h)) \le 1\},
\nabla g(x)^{-1}(\mathbf{T}^B(S_f, g(x))))$ for the composite inequality $(f \circ g)(x) \le 0$. -/
@[expose] noncomputable def compositePrimalExcessAt {X Y : Type*}
    [PseudoEMetricSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (f : Y → EReal) (g : X → Y) (x : X) : ℝ≥0∞ :=
  excess {h : X | rightDirDeriv f (g x) (fderiv ℝ g x h) ≤ 1}
    ((fderiv ℝ g x) ⁻¹' posTangentConeAt (solSet f) (g x))

/-- Definitional unfolding of `compositePrimalExcessAt`. -/
theorem compositePrimalExcessAt_def {X Y : Type*}
    [PseudoEMetricSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (f : Y → EReal) (g : X → Y) (x : X) :
    compositePrimalExcessAt f g x =
      excess {h : X | rightDirDeriv f (g x) (fderiv ℝ g x h) ≤ 1}
        ((fderiv ℝ g x) ⁻¹' posTangentConeAt (solSet f) (g x)) := rfl

/-- Near `xBar` inside `solSet (f ∘ g)`, `primalExcessAt (f ∘ g) x` coincides with
`compositePrimalExcessAt f g x` under the standing composite-convex hypotheses. -/
theorem eventually_primalExcessAt_comp_eq_compositePrimalExcessAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    {xBar : X} (hg_xBar : g xBar ∈ interior (effDom f))
    (hreg : IsMetricallyRegularSingleAt g xBar) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Metric.ball xBar δ ∩ solSet (f ∘ g),
      primalExcessAt (f ∘ g) x = compositePrimalExcessAt f g x := by
  obtain ⟨δ₁, hδ₁, Hderiv⟩ :=
    eventually_hadamardLowerDeriv_comp_eq_rightDirDeriv hprop hlsc hconv hg hg_xBar
  have hdiff_nhds : ∀ᶠ x in 𝓝 xBar, DifferentiableAt ℝ g x :=
    Eventually.of_forall fun x ↦ hg.differentiable one_ne_zero x
  obtain ⟨δ₂, hδ₂, Htan⟩ :=
    eventually_posTangentConeAt_preimage_eq (solSet f) hdiff_nhds hreg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hx_ball, hx_sol⟩ ↦ ?_⟩
  have hx₁ : x ∈ Metric.ball xBar δ₁ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_ball).trans_le (min_le_left _ _))
  have hx₂ : x ∈ Metric.ball xBar δ₂ ∩ g ⁻¹' solSet f :=
    ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hx_ball).trans_le (min_le_right _ _)), hx_sol⟩
  have hsub_eq : hadamardSublevelOne (f ∘ g) x =
      {h : X | rightDirDeriv f (g x) (fderiv ℝ g x h) ≤ 1} := by
    ext h
    simp [mem_hadamardSublevelOne_iff, Hderiv x hx₁ h]
  have hsol_eq : solSet (f ∘ g) = g ⁻¹' solSet f := rfl
  rw [primalExcessAt_def, compositePrimalExcessAt_def, hsub_eq, hsol_eq, Htan x hx₂]

private theorem isConvex_solSet_of_convex_realEpigraph
    {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {f : Y → EReal} (hconv : Convex ℝ (realEpigraph f)) :
    Convex ℝ (solSet f) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have hp₁ : (y₁, (0 : ℝ)) ∈ realEpigraph f := by simpa [mem_realEpigraph_iff] using hy₁
  have hp₂ : (y₂, (0 : ℝ)) ∈ realEpigraph f := by simpa [mem_realEpigraph_iff] using hy₂
  have hp := hconv hp₁ hp₂ ha hb hab
  simpa [mem_realEpigraph_iff] using hp

/-- **Theorem 4.4 (`\label{theorem:th4}`, modulus formula)**: Let `X` and `Y` be real Banach spaces,
`f : Y → EReal` be proper, lower semicontinuous, and convex with `frontier (solSet f) ⊆ f ⁻¹' {0}`,
and `g : X → Y` be `C¹` and metrically regular at `xBar ∈ solSet (f ∘ g)` with
`g xBar ∈ interior (effDom f)`. Then the local error bound modulus of `(f ∘ g)(x) ≤ 0` at `xBar`
equals the boundary `limsup` of `compositePrimalExcessAt f g`. -/
theorem localErrorBoundModulus_comp_eq_limsup
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    (hbd : ∀ y ∈ frontier (solSet f), f y = 0)
    {xBar : X} (hxBar : xBar ∈ solSet (f ∘ g))
    (hg_xBar : g xBar ∈ interior (effDom f))
    (hreg : IsMetricallyRegularSingleAt g xBar) :
    localErrorBoundModulus (f ∘ g) xBar =
      Filter.limsup (compositePrimalExcessAt f g) (𝓝[frontier (solSet (f ∘ g))] xBar) := by
  have hprop_fg : VariationalAnalysis.IsProperPotential (f ∘ g) :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun x ↦ hprop.ne_bot (g x), ⟨xBar, (hxBar.trans_lt EReal.zero_lt_top).ne⟩⟩
  have hlsc_fg : LowerSemicontinuous (f ∘ g) := hlsc.comp hg.continuous
  have hbd_fg : ∀ x ∈ frontier (solSet (f ∘ g)), (f ∘ g) x = 0 := by
    intro x hx
    have hfr_sub : frontier (g ⁻¹' solSet f) ⊆ g ⁻¹' frontier (solSet f) := by
      intro z hz
      exact ⟨hg.continuous.closure_preimage_subset (solSet f) hz.1,
        fun h_int ↦ hz.2 (preimage_interior_subset_interior_preimage hg.continuous h_int)⟩
    exact hbd (g x) (hfr_sub hx)
  have hepi_fg : HasEpiShapiroContactAt (f ∘ g) xBar := by
    have hxBar_dom : xBar ∈ effDom (f ∘ g) := solSet_subset_effDom (f ∘ g) hxBar
    let Ψ : X × ℝ → Y × ℝ := fun p ↦ (g p.1, p.2)
    have hΨ_c1 : ContDiff ℝ 1 Ψ :=
      (hg.comp contDiff_fst).prodMk contDiff_snd
    have hepi_f_cl : IsClosed (realEpigraph f) :=
      isClosed_realEpigraph_of_lowerSemicontinuous hlsc
    have hxBar_pre : (xBar, ((f ∘ g) xBar).toReal) ∈ Ψ ⁻¹' realEpigraph f := by
      change f (g xBar) ≤ (((f (g xBar)).toReal : ℝ) : EReal)
      rw [EReal.coe_toReal hxBar_dom.ne (hprop.ne_bot (g xBar))]
    have hsh_f : HasFirstOrderShapiroContactAt (realEpigraph f)
        (Ψ (xBar, ((f ∘ g) xBar).toReal)) :=
      hasFirstOrderShapiroContactAt_of_convex hepi_f_cl hconv hxBar_pre
    have hreg_Ψ : IsMetricallyRegularSingleAt Ψ (xBar, ((f ∘ g) xBar).toReal) :=
      isMetricallyRegularSingleAt_prodMap_id hreg ((f ∘ g) xBar).toReal
    have hpre_sh := hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt
      hΨ_c1 hepi_f_cl hxBar_pre hsh_f hreg_Ψ
    exact ⟨hprop_fg, hxBar_dom, hpre_sh⟩
  have hsh_fg : HasFirstOrderShapiroContactAround (solSet (f ∘ g)) xBar := by
    have hSf_cl : IsClosed (solSet f) := isClosed_solSet_of_lowerSemicontinuous hlsc
    have hSf_conv : Convex ℝ (solSet f) := isConvex_solSet_of_convex_realEpigraph hconv
    obtain ⟨r, hr, hreg_ball⟩ :=
      eventually_isMetricallyRegularSingleAt_of_continuousAt hreg hg.continuous.continuousAt
    refine ⟨isClosed_solSet_of_lowerSemicontinuous hlsc_fg, r, hr, fun x ⟨hx_sol, hx_ball⟩ ↦ ?_⟩
    have hsh_gx : HasFirstOrderShapiroContactAt (solSet f) (g x) :=
      hasFirstOrderShapiroContactAt_of_convex hSf_cl hSf_conv hx_sol
    exact hasFirstOrderShapiroContactAt_preimage_of_isMetricallyRegularSingleAt
      hg hSf_cl hx_sol hsh_gx (hreg_ball x hx_ball)
  rw [localErrorBoundModulus_eq_limsup_primalExcessAt hprop_fg hlsc_fg hxBar hbd_fg hepi_fg hsh_fg]
  obtain ⟨δ, hδ, hex_eq⟩ :=
    eventually_primalExcessAt_comp_eq_compositePrimalExcessAt hprop hlsc hconv hg hg_xBar hreg
  have hSfg_cl : IsClosed (solSet (f ∘ g)) := isClosed_solSet_of_lowerSemicontinuous hlsc_fg
  have hcongr : ∀ᶠ x in 𝓝[frontier (solSet (f ∘ g))] xBar,
      primalExcessAt (f ∘ g) x = compositePrimalExcessAt f g x := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun x hx_ball hx_fr ↦ ?_⟩
    have hx_sol : x ∈ solSet (f ∘ g) := hSfg_cl.closure_eq ▸ hx_fr.1
    exact hex_eq x ⟨hx_ball, hx_sol⟩
  exact Filter.limsup_congr hcongr

/-- **Theorem 4.4 (`\label{theorem:th4}`, error bound characterization)**: Under the hypotheses of
`localErrorBoundModulus_comp_eq_limsup`, the composite-convex inequality `(f ∘ g)(x) ≤ 0` has a
local error bound at `xBar` if and only if the boundary `limsup` of `compositePrimalExcessAt f g`
is finite (`< ⊤`). -/
theorem hasLocalErrorBoundAt_comp_iff_limsup_lt_top
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    (hbd : ∀ y ∈ frontier (solSet f), f y = 0)
    {xBar : X} (hxBar : xBar ∈ solSet (f ∘ g))
    (hg_xBar : g xBar ∈ interior (effDom f))
    (hreg : IsMetricallyRegularSingleAt g xBar) :
    HasLocalErrorBoundAt (f ∘ g) xBar ↔
      Filter.limsup (compositePrimalExcessAt f g) (𝓝[frontier (solSet (f ∘ g))] xBar) < ⊤ := by
  rw [hasLocalErrorBoundAt_iff_localErrorBoundModulus_lt_top,
    localErrorBoundModulus_comp_eq_limsup hprop hlsc hconv hg hbd hxBar hg_xBar hreg]

private theorem frontier_solSet_eq_zero_of_continuous {Y : Type*} [TopologicalSpace Y]
    {f : Y → EReal} (hf : Continuous f) :
    ∀ y ∈ frontier (solSet f), f y = 0 := by
  intro y hy
  have hS_cl : IsClosed (solSet f) := isClosed_solSet_of_lowerSemicontinuous hf.lowerSemicontinuous
  have hle : f y ≤ 0 := by
    change y ∈ solSet f
    rw [← hS_cl.closure_eq]
    exact hy.1
  refine le_antisymm hle (not_lt.mp fun hlt ↦ hy.2 ?_)
  have hopen : IsOpen (f ⁻¹' Set.Iio (0 : EReal)) := isOpen_Iio.preimage hf
  have hsub : f ⁻¹' Set.Iio (0 : EReal) ⊆ solSet f := fun z hz ↦ le_of_lt (show f z < 0 from hz)
  exact interior_maximal hsub hopen hlt

private theorem mem_interior_effDom_of_continuous {Y : Type*} [TopologicalSpace Y]
    {f : Y → EReal} (hf : Continuous f) {y : Y} (hy : y ∈ effDom f) :
    y ∈ interior (effDom f) := by
  have hopen : IsOpen (effDom f) := isOpen_Iio.preimage hf
  rwa [hopen.interior_eq]

/-- **Theorem 4.5 (`\label{th5}`, modulus formula)**: When `f : Y → EReal` is continuous on the
Banach space `Y`, proper, and convex, `g : X → Y` is `C¹` and metrically regular at
`xBar ∈ solSet (f ∘ g)`, the local error bound modulus of `(f ∘ g)(x) ≤ 0` at `xBar` equals the
boundary `limsup` of `compositePrimalExcessAt f g`. -/
theorem localErrorBoundModulus_comp_eq_limsup_of_continuous
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hf_cont : Continuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    {xBar : X} (hxBar : xBar ∈ solSet (f ∘ g))
    (hreg : IsMetricallyRegularSingleAt g xBar) :
    localErrorBoundModulus (f ∘ g) xBar =
      Filter.limsup (compositePrimalExcessAt f g) (𝓝[frontier (solSet (f ∘ g))] xBar) :=
  localErrorBoundModulus_comp_eq_limsup hprop hf_cont.lowerSemicontinuous hconv hg
    (frontier_solSet_eq_zero_of_continuous hf_cont) hxBar
    (mem_interior_effDom_of_continuous hf_cont (solSet_subset_effDom f hxBar)) hreg

/-- **Theorem 4.5 (`\label{th5}`, error bound characterization)**: When `f : Y → EReal` is
continuous on the Banach space `Y`, proper, and convex, `g : X → Y` is `C¹` and metrically regular
at `xBar ∈ solSet (f ∘ g)`, `(f ∘ g)(x) ≤ 0` has a local error bound at `xBar` if and only if
the boundary `limsup` of `compositePrimalExcessAt f g` is finite (`< ⊤`). -/
theorem hasLocalErrorBoundAt_comp_iff_limsup_lt_top_of_continuous
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : Y → EReal} (hprop : VariationalAnalysis.IsProperPotential f)
    (hf_cont : Continuous f) (hconv : Convex ℝ (realEpigraph f))
    {g : X → Y} (hg : ContDiff ℝ 1 g)
    {xBar : X} (hxBar : xBar ∈ solSet (f ∘ g))
    (hreg : IsMetricallyRegularSingleAt g xBar) :
    HasLocalErrorBoundAt (f ∘ g) xBar ↔
      Filter.limsup (compositePrimalExcessAt f g) (𝓝[frontier (solSet (f ∘ g))] xBar) < ⊤ :=
  hasLocalErrorBoundAt_comp_iff_limsup_lt_top hprop hf_cont.lowerSemicontinuous hconv hg
    (frontier_solSet_eq_zero_of_continuous hf_cont) hxBar
    (mem_interior_effDom_of_continuous hf_cont (solSet_subset_effDom f hxBar)) hreg

end CompositeErrorBounds

/-! ### Section 4.2e: Examples 4.1–4.2 and multidimensional non-vacuity witness -/

section CompositeExamples

private theorem isProperPotential_coe_sub (c : ℝ) :
    VariationalAnalysis.IsProperPotential (fun y : ℝ ↦ ((y - c : ℝ) : EReal)) :=
  VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨c, EReal.coe_ne_top _⟩⟩

private theorem convex_realEpigraph_coe_sub (c : ℝ) :
    Convex ℝ (realEpigraph (fun y : ℝ ↦ ((y - c : ℝ) : EReal))) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_realEpigraph_iff, EReal.coe_le_coe_iff] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith [mul_nonneg ha (sub_nonneg.mpr hp), mul_nonneg hb (sub_nonneg.mpr hq)]

/-- **Example 4.1 (lines 1254–1266)**: For $f(y) = y - 1$ and $g(x) = x^3$ on $\mathbb{R}$ at
$\bar{x} = 1$, Theorem 4.5 yields a local error bound at $\bar{x} = 1$ with exact modulus
$\tau(\mathcal{S}, 1) = 1 / 3$. -/
theorem example_four_one :
    let f : ℝ → EReal := fun y ↦ ((y - 1 : ℝ) : EReal)
    let g : ℝ → ℝ := fun x ↦ x ^ 3
    HasLocalErrorBoundAt (f ∘ g) (1 : ℝ) ∧
      localErrorBoundModulus (f ∘ g) (1 : ℝ) = ENNReal.ofReal (1 / 3) := by
  intro f g
  have hprop : VariationalAnalysis.IsProperPotential f := isProperPotential_coe_sub 1
  have hf_cont : Continuous f :=
    EReal.continuous_coe_iff.mpr (continuous_id.sub continuous_const)
  have hconv : Convex ℝ (realEpigraph f) := convex_realEpigraph_coe_sub 1
  have hg : ContDiff ℝ 1 g := contDiff_id.pow 3
  have hxBar : (1 : ℝ) ∈ solSet (f ∘ g) := by
    simp only [mem_solSet_iff, Function.comp_apply, f, g, EReal.coe_nonpos]; norm_num
  have hreg : IsMetricallyRegularSingleAt g (1 : ℝ) := by
    refine isMetricallyRegularSingleAt_iff_ball.mpr
      ⟨4 / 3, by positivity, 1 / 2, by positivity, 1 / 8, by positivity, fun x hx y hy ↦ ?_⟩
    simp only [Metric.mem_ball, Real.dist_eq, g, one_pow] at hx hy
    have hy_mem : y ∈ Set.Icc (g (1 / 2)) (g (3 / 2)) := by
      dsimp [g]; constructor <;> linarith [(abs_lt.mp hy).1, (abs_lt.mp hy).2]
    obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      (continuous_pow 3).continuousOn hy_mem
    have hx_lo : 1 / 2 ≤ x := by linarith [(abs_lt.mp hx).1]
    have hquad : 3 / 4 ≤ z ^ 2 + z * x + x ^ 2 := by have := hz_mem.1; nlinarith
    have hfact : |y - g x| = |z - x| * (z ^ 2 + z * x + x ^ 2) := by
      rw [← hz_eq]; dsimp [g]
      have hpoly : z ^ 3 - x ^ 3 = (z - x) * (z ^ 2 + z * x + x ^ 2) := by ring
      rw [hpoly, abs_mul, abs_of_nonneg (by linarith : 0 ≤ z ^ 2 + z * x + x ^ 2)]
    have hdist_le : |z - x| ≤ (4 / 3) * |y - g x| := by
      rw [hfact]; nlinarith [abs_nonneg (z - x)]
    calc Metric.infEDist x (g ⁻¹' {y}) ≤ edist x z := Metric.infEDist_le_edist_of_mem hz_eq
      _ = ENNReal.ofReal |z - x| := by rw [edist_dist, dist_comm, Real.dist_eq]
      _ ≤ ENNReal.ofReal ((4 / 3) * |y - g x|) := ENNReal.ofReal_le_ofReal hdist_le
      _ = ENNReal.ofReal (4 / 3) * edist y (g x) := by
          rw [ENNReal.ofReal_mul (by positivity), edist_dist, Real.dist_eq]
  have hmod := localErrorBoundModulus_comp_eq_limsup_of_continuous hprop hf_cont hconv hg hxBar hreg
  have hSfg : solSet (f ∘ g) = Set.Iic (1 : ℝ) := by
    ext x
    simp only [mem_solSet_iff, Function.comp_apply, f, g, EReal.coe_nonpos, sub_nonpos, mem_Iic]
    have hpoly : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
    have hpos : 0 < x ^ 2 + x + 1 := by nlinarith
    constructor
    · intro hle; by_contra hgt; push Not at hgt
      have : 0 < (x - 1) * (x ^ 2 + x + 1) := mul_pos (sub_pos.mpr hgt) hpos
      linarith
    · intro hle
      have : (x - 1) * (x ^ 2 + x + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le
      linarith
  have hSf : solSet f = Set.Iic (1 : ℝ) := by
    ext y; simp only [mem_solSet_iff, f, EReal.coe_nonpos, sub_nonpos, mem_Iic]
  have htan : posTangentConeAt (solSet f) (1 : ℝ) = Set.Iic (0 : ℝ) := by
    rw [hSf]; ext v; simp only [mem_Iic]
    constructor
    · intro hv
      rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hv with
        ⟨t, vSeq, ht_pos, -, hv_lim, hmem⟩
      refine le_of_tendsto' hv_lim fun n ↦ ?_
      have hn : 1 + t n * vSeq n ≤ 1 := by simpa [smul_eq_mul] using hmem n
      exact nonpos_of_mul_nonpos_right (by linarith) (ht_pos n)
    · intro hv
      refine VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun _ ↦ v, fun _ ↦ by positivity,
          tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun n ↦ ?_⟩
      simp only [mem_Iic, smul_eq_mul]
      have : (1 / ((n : ℝ) + 1)) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
      linarith
  have hfd : fderiv ℝ g (1 : ℝ) = (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    have hd : HasDerivAt g 3 (1 : ℝ) := by simpa using (hasDerivAt_pow 3 (1 : ℝ))
    ext; simp [hd.hasFDerivAt.fderiv]
  have hdir : ∀ h : ℝ,
      rightDirDeriv f (g (1 : ℝ)) (fderiv ℝ g (1 : ℝ) h) = ((3 * h : ℝ) : EReal) := by
    intro h; rw [rightDirDeriv_def, hfd]
    have hcongr :
        (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) *
          (f (g 1 + t • ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h) - f (g 1))) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ ((3 * h : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t (ht : 0 < t)
      simp only [f, g]
      rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      field_simp [ht.ne']; ring
    rw [Filter.liminf_congr hcongr, liminf_const]
  have hex_one : compositePrimalExcessAt f g (1 : ℝ) = ENNReal.ofReal (1 / 3) := by
    rw [compositePrimalExcessAt_def, hfd]
    have hg1 : g (1 : ℝ) = 1 := by simp [g]
    rw [hg1, htan]
    have hleft : {h : ℝ | rightDirDeriv f 1 (((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h) ≤ 1} =
        Set.Iic (1 / 3 : ℝ) := by
      ext h; have h1 := hdir h; rw [hg1, hfd] at h1
      simp only [mem_ofPred_eq, h1, ← EReal.coe_one, EReal.coe_le_coe_iff, mem_Iic]
      constructor <;> intro hh <;> linarith
    have hright :
        (((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ⁻¹' Set.Iic (0 : ℝ)) = Set.Iic (0 : ℝ) := by
      ext h
      simp only [mem_preimage, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mem_Iic]
      constructor <;> intro hh <;> linarith
    rw [hleft, hright]
    refine le_antisymm ?_ ?_
    · rw [excess_le_iff (Or.inr ⟨0, Set.mem_Iic.mpr le_rfl⟩)]
      intro h hh; simp only [mem_Iic] at hh
      rcases le_or_gt h 0 with hle | hgt
      · rw [Metric.infEDist_zero_of_mem hle]; exact zero_le
      · calc Metric.infEDist h (Set.Iic (0 : ℝ)) ≤ edist h 0 :=
              Metric.infEDist_le_edist_of_mem (Set.mem_Iic.mpr le_rfl)
          _ = ENNReal.ofReal h := by rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos hgt]
          _ ≤ ENNReal.ofReal (1 / 3) := ENNReal.ofReal_le_ofReal hh
    · rw [excess_of_nonempty ⟨1 / 3, Set.mem_Iic.mpr le_rfl⟩]
      have hmem13 : (1 / 3 : ℝ) ∈ Set.Iic (1 / 3 : ℝ) := Set.mem_Iic.mpr le_rfl
      refine (le_iSup₂ (1 / 3 : ℝ) hmem13).trans' (le_iInf₂ fun y hy ↦ ?_)
      simp only [mem_Iic] at hy; rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal ((by linarith : 1 / 3 ≤ 1 / 3 - y).trans (le_abs_self _))
  have hlim_eq :
      Filter.limsup (compositePrimalExcessAt f g) (𝓝[frontier (solSet (f ∘ g))] (1 : ℝ)) =
        ENNReal.ofReal (1 / 3) := by
    rw [hSfg, frontier_Iic, nhdsWithin_singleton, limsup_pure, hex_one]
  rw [hlim_eq] at hmod
  exact ⟨hasLocalErrorBoundAt_iff_localErrorBoundModulus_lt_top.mpr
    (hmod.symm ▸ ENNReal.ofReal_lt_top), hmod⟩

/-- **Example 4.2 (lines 1271–1279)**: For $f(y) = y$ and $g(x) = x^3$ on $\mathbb{R}$ at
$\bar{x} = 0$, $g$ fails metric regularity at $0$ and $(f \circ g)(x) \le 0$ has no local error
bound at $0$. -/
theorem example_four_two :
    let f : ℝ → EReal := fun y ↦ (y : EReal)
    let g : ℝ → ℝ := fun x ↦ x ^ 3
    ¬ IsMetricallyRegularSingleAt g (0 : ℝ) ∧ ¬ HasLocalErrorBoundAt (f ∘ g) (0 : ℝ) := by
  intro f g
  refine ⟨?_, ?_⟩
  · intro hreg
    have hdiff : DifferentiableAt ℝ g (0 : ℝ) := (contDiff_id.pow 3).differentiable one_ne_zero 0
    have hsurj := surjective_fderiv_of_isMetricallyRegularSingleAt hdiff hreg
    obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
    have hd : HasDerivAt g 0 (0 : ℝ) := by simpa using (hasDerivAt_pow 3 (0 : ℝ))
    rw [hd.hasFDerivAt.fderiv] at hv; simp at hv
  · intro herr
    obtain ⟨τ, hτ, hwith⟩ := hasLocalErrorBoundAt_iff.mp herr
    obtain ⟨-, -, δ, hδ, hball⟩ := hasLocalErrorBoundWith_coe_iff.mp hwith
    set x : ℝ := min (δ / 2) (min 1 (1 / (τ + 1)))
    have hx_pos : 0 < x := lt_min (half_pos hδ) (lt_min zero_lt_one (by positivity))
    have hx_lt_δ : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_le_one : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hx_le_inv : x ≤ 1 / (τ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt_δ
    have hest := hball x hx_ball
    have hset_eq : {z : ℝ | g z ≤ 0} = Set.Iic (0 : ℝ) := by
      ext z; simp only [mem_ofPred_eq, g, mem_Iic]
      constructor
      · intro hz; by_contra hgt; push Not at hgt
        have : 0 < z ^ 3 := pow_pos hgt 3; linarith
      · intro hz
        have : z ^ 2 * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hz
        linarith [show z ^ 3 = z ^ 2 * z by ring]
    rw [hset_eq] at hest
    have hdist_x : Metric.infDist x (Set.Iic (0 : ℝ)) = x := by
      refine le_antisymm ?_ ?_
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_Iic.mpr le_rfl)).trans_eq
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos])
      · refine (Metric.le_infDist ⟨0, Set.mem_Iic.mpr le_rfl⟩).mpr fun z hz ↦ ?_
        simp only [mem_Iic] at hz; rw [Real.dist_eq]
        exact le_abs.mpr (Or.inl (by linarith))
    rw [hdist_x, max_eq_left (pow_pos hx_pos 3).le] at hest
    have hx_sq : x ^ 2 ≤ 1 / (τ + 1) := by
      calc x ^ 2 = x * x := sq x
        _ ≤ 1 * (1 / (τ + 1)) := mul_le_mul hx_le_one hx_le_inv hx_pos.le zero_le_one
        _ = 1 / (τ + 1) := one_mul _
    have hstrict : τ * (x ^ 3) < x := by
      have h1 : τ * (x ^ 2) ≤ τ * (1 / (τ + 1)) := mul_le_mul_of_nonneg_left hx_sq hτ.le
      have h2 : τ * (1 / (τ + 1)) < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
      have h3 : (τ * x ^ 2) * x < 1 * x := mul_lt_mul_of_pos_right (h1.trans_lt h2) hx_pos
      linarith [show τ * x ^ 3 = (τ * x ^ 2) * x by ring]
    linarith

/-- Multidimensional non-vacuity witness for Theorem 4.5 on `X = EuclideanSpace ℝ (Fin 2)` and
`Y = ℝ`: the unit-disk constraint `g(x) = (x 0) ^ 2 + (x 1) ^ 2 - 1`, `f(y) = (y : EReal)` at
`xBar = EuclideanSpace.single 0 1` satisfies every hypothesis of Theorem 4.5 simultaneously. -/
theorem theorem_four_five_nonvacuous_witness_fin2 :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1
    let f : ℝ → EReal := fun y ↦ (y : EReal)
    let xBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ContDiff ℝ 1 g ∧ Continuous f ∧ VariationalAnalysis.IsProperPotential f ∧
      Convex ℝ (realEpigraph f) ∧ xBar ∈ solSet (f ∘ g) ∧
      IsMetricallyRegularSingleAt g xBar := by
  intro g f xBar
  have hproj0 : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hproj1 : ContDiff ℝ 1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hg : ContDiff ℝ 1 g := ((hproj0.pow 2).add (hproj1.pow 2)).sub contDiff_const
  have hf_cont : Continuous f := EReal.continuous_coe_iff.mpr continuous_id
  have hprop : VariationalAnalysis.IsProperPotential f := by simp [f]
  have hconv : Convex ℝ (realEpigraph f) := by simpa [f] using convex_realEpigraph_coe_sub 0
  have hxBar_g : g xBar = 0 := by simp [g, xBar, EuclideanSpace.single]
  have hxBar_sol : xBar ∈ solSet (f ∘ g) := by simp [mem_solSet_iff, f, hxBar_g]
  have hreg : IsMetricallyRegularSingleAt g xBar := by
    refine isMetricallyRegularSingleAt_iff_ball.mpr
      ⟨2, by positivity, 1 / 2, by positivity, 1 / 2, by positivity, fun x hx y hy ↦ ?_⟩
    rw [hxBar_g] at hy
    simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, sub_zero] at hx hy
    have hcoord0 : |x 0 - 1| ≤ ‖x - xBar‖ := by
      have hle := PiLp.norm_apply_le (x - xBar) (0 : Fin 2)
      simpa [xBar, EuclideanSpace.single, Real.norm_eq_abs] using hle
    have hx0_lo : 1 / 2 < x 0 := by linarith [(abs_lt.mp (hcoord0.trans_lt hx)).1]
    have hx_norm_gt : 1 / 2 < ‖x‖ := by
      have hle := PiLp.norm_apply_le x (0 : Fin 2)
      rw [Real.norm_eq_abs] at hle; linarith [le_abs_self (x 0)]
    have hx_norm_pos : 0 < ‖x‖ := by linarith
    have hy_lo : 1 / 2 < 1 + y := by linarith [(abs_lt.mp hy).1]
    set ry : ℝ := Real.sqrt (1 + y)
    have hry_sq : ry ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
    have hry_gt : 1 / 2 < ry := by
      have : (1 / 2 : ℝ) ^ 2 < ry ^ 2 := by linarith
      nlinarith [Real.sqrt_nonneg (1 + y)]
    let z : EuclideanSpace ℝ (Fin 2) := (ry / ‖x‖) • x
    have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h; exact h
    have hz_eq : g z = y := by
      dsimp [g, z]
      have halg : (ry / ‖x‖ * x 0) ^ 2 + (ry / ‖x‖ * x 1) ^ 2 - 1 =
          (ry ^ 2 / ‖x‖ ^ 2) * ((x 0) ^ 2 + (x 1) ^ 2) - 1 := by ring
      rw [halg, ← hnorm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hx_norm_pos.ne'), hry_sq]; ring
    have hzx_norm : ‖z - x‖ = |ry - ‖x‖| := by
      have hrew : z - x = (ry / ‖x‖ - 1) • x := by dsimp [z]; rw [sub_smul, one_smul]
      rw [hrew, norm_smul, Real.norm_eq_abs]
      calc |ry / ‖x‖ - 1| * ‖x‖ = |ry / ‖x‖ - 1| * |‖x‖| := by rw [abs_of_pos hx_norm_pos]
        _ = |(ry / ‖x‖ - 1) * ‖x‖| := (abs_mul _ _).symm
        _ = |ry - ‖x‖| := by congr 1; field_simp [hx_norm_pos.ne']
    have hdiff_le : |ry - ‖x‖| ≤ 2 * |y - g x| := by
      have hsum_gt : 1 < ry + ‖x‖ := by linarith
      have hsq_diff : ry ^ 2 - ‖x‖ ^ 2 = y - g x := by rw [hry_sq, hnorm_sq]; dsimp [g]; ring
      have hfac : |y - g x| = |ry - ‖x‖| * (ry + ‖x‖) := by
        rw [← hsq_diff, show ry ^ 2 - ‖x‖ ^ 2 = (ry - ‖x‖) * (ry + ‖x‖) by ring,
          abs_mul, abs_of_pos (by linarith : 0 < ry + ‖x‖)]
      rw [hfac]; nlinarith [abs_nonneg (ry - ‖x‖)]
    calc
      Metric.infEDist x (g ⁻¹' {y}) ≤ edist x z := Metric.infEDist_le_edist_of_mem hz_eq
      _ = ENNReal.ofReal |ry - ‖x‖| := by rw [edist_dist, dist_comm, dist_eq_norm, hzx_norm]
      _ ≤ ENNReal.ofReal (2 * |y - g x|) := ENNReal.ofReal_le_ofReal hdiff_le
      _ = ENNReal.ofReal 2 * edist y (g x) := by
          rw [ENNReal.ofReal_mul (by positivity), edist_dist, Real.dist_eq]
  exact ⟨hg, hf_cont, hprop, hconv, hxBar_sol, hreg⟩

end CompositeExamples

end Papers.arxiv_2210_00307
