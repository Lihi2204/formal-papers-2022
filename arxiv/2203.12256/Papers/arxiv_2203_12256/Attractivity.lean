module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Tayyebi, Florian Dörfler, "Hybrid Angle
   Control and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids",
   arXiv:2203.12256 (v1), https://arxiv.org/abs/2203.12256. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12256.Lyapunov
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Forward Existence and Global Attractivity of Equilibria (Theorem 2)

Formalization of Theorem 2 of A. Tayyebi and F. Dörfler, *Hybrid Angle Control
and Almost Global Stability of Non-synchronous Hybrid AC/DC Power Grids* (`arXiv:2203.12256v1`):

1. **Global forward existence and uniqueness**
   (`HybridGrid.existsUnique_globalForward_of_stabilityCond`):
   under `IsRegulated` and the repaired decentralized certificate `HasStabilityCond`, every initial
   state $x_0 \in \mathbb{R}^{11n + m}$ stays inside an a priori compact non-angle sublevel box
   (by `lasalleV (γ t) ≤ lasalleV x₀`), yields uniformly bounded right-hand side on $[0, \infty)$
   by $4\pi$-periodicity in $\delta$, and hence admits a unique global forward solution on
   $[0, \infty)$.
2. **Convergence to the equilibrium set**
   (`HybridGrid.tendsto_liftedEquilibriumSet_of_stabilityCond`,
   `HybridGrid.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond`):
   using Lipschitz dissipation decay (`tendsto_zero_of_lipschitz_dissipation`), every forward
   solution satisfies $\hat{y}(t) \to 0$, $\sin(\hat{\delta}_j(t) / 2) \to 0$, and
   $\mathrm{dist}(x(t), \Omega^\star_{\mathrm{lift}}) \to 0$. By $2\pi$-separation of
   $\Omega^\star_{\mathrm{lift}}$ and continuity of $x(t)$, every trajectory converges pointwise
   to a unique equilibrium $x^\star \in \Omega^\star_{\mathrm{lift}}$ (and its projection on
   $\mathbb{M}^n \times \mathbb{R}^{10n + m}$ converges pointwise to a unique
   $z^\star \in \Omega^\star$).
3. **Manifold attractivity (`HybridGrid.globalAttractivity_of_stabilityCond`,
   `HybridGrid.globalAttractivity_stateManifold_of_stabilityCond`)** and concrete two-grid
   instantiation (`HybridGrid.sampleTwoGridBalanced_globalAttractivity`).

## Main declarations

* `HybridGrid.isIntegralCurveOn_shiftAngle`
* `HybridGrid.eqOn_Ici_of_projectState_eq`
* `HybridGrid.existsUnique_globalForward_of_stabilityCond`
* `HybridGrid.tendsto_liftedEquilibriumSet_of_stabilityCond`
* `HybridGrid.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond`
* `HybridGrid.globalAttractivity_of_stabilityCond`
* `HybridGrid.globalAttractivity_stateManifold_of_stabilityCond`
* `HybridGrid.sampleTwoGridBalanced_globalAttractivity`

## Source correspondence

* `main.tex` (`arXiv:2203.12256v1`), Section III.B:
  - Theorem 2 (proof lines 610–615): global existence and global attractivity of
    $\Omega^\star$.
-/

public section

open Filter Metric Real Set Topology

namespace Papers.arxiv_2203_12256

open scoped Papers.arxiv_2203_12256

namespace HybridGrid

section CompactBoxAndPeriodicity

variable {n m : ℕ} (p : HybridGrid n m)

private lemma isCompact_angleBox_prod_closedBall (Ry : ℝ) :
    IsCompact {x : FullState n m |
      (∀ j : Fin n, deltaOf x j ∈ Icc (0 : ℝ) (4 * Real.pi)) ∧
      nonAnglePart x ∈ closedBall p.refNonAngleEq Ry} := by
  let equivFin : FullState n m ≃L[ℝ] ((Fin n → ℝ) × NonAngleState n m) :=
    { toFun := fun x ↦ (deltaOf x, nonAnglePart x)
      invFun := fun q ↦ toFullState q.1 q.2
      left_inv := fun x ↦ toFullState_deltaOf_nonAnglePart x
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      continuous_toFun := continuous_deltaOf.prodMk continuous_nonAnglePart
      continuous_invFun := continuous_toFullState_uncurry }
  have hprod_comp : IsCompact ((Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) (4 * Real.pi)) ×ˢ
      closedBall p.refNonAngleEq Ry) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall _ _)
  have himg : equivFin.symm '' ((Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) (4 * Real.pi)) ×ˢ
      closedBall p.refNonAngleEq Ry) =
      {x : FullState n m |
        (∀ j : Fin n, deltaOf x j ∈ Icc (0 : ℝ) (4 * Real.pi)) ∧
        nonAnglePart x ∈ closedBall p.refNonAngleEq Ry} := by
    ext x
    constructor
    · rintro ⟨⟨δ, y⟩, ⟨hδ, hy⟩, hxeq⟩
      have hx : x = toFullState δ y := hxeq.symm
      rw [hx]
      exact ⟨fun j ↦ by simpa using hδ j (mem_univ j), by simpa using hy⟩
    · rintro ⟨hδ, hy⟩
      refine ⟨(deltaOf x, nonAnglePart x), ⟨fun j _ ↦ hδ j, hy⟩, ?_⟩
      exact toFullState_deltaOf_nonAnglePart x
  rw [← himg]
  exact hprod_comp.image equivFin.symm.continuous

private lemma norm_vectorField_le_of_nonAnglePart_mem_closedBall (Ry : ℝ) :
    ∃ Mv : ℝ, ∀ x : FullState n m, nonAnglePart x ∈ closedBall p.refNonAngleEq Ry →
      ‖p.vectorField x‖ ≤ Mv := by
  let box : Set (FullState n m) :=
    {x | (∀ j : Fin n, deltaOf x j ∈ Icc (0 : ℝ) (4 * Real.pi)) ∧
      nonAnglePart x ∈ closedBall p.refNonAngleEq Ry}
  obtain ⟨Mv, hMv⟩ :=
    ((p.isCompact_angleBox_prod_closedBall Ry).image
      (p.contDiff_vectorField 1).continuous).isBounded.exists_norm_le
  refine ⟨Mv, fun x hx ↦ ?_⟩
  have h4pi : 0 < 4 * Real.pi := by positivity
  let k : Fin n → ℤ := fun j ↦ -⌊deltaOf x j / (4 * Real.pi)⌋
  let x' : FullState n m := shiftAngle k x
  have hx'_box : x' ∈ box := by
    refine ⟨fun j ↦ ?_, by simpa [x'] using hx⟩
    simp only [x', deltaOf_shiftAngle, k, Int.cast_neg, neg_mul, ← sub_eq_add_neg, mem_Icc]
    have h1 := Int.floor_le (deltaOf x j / (4 * Real.pi))
    have h2 := Int.lt_floor_add_one (deltaOf x j / (4 * Real.pi))
    constructor
    · have : ((⌊deltaOf x j / (4 * Real.pi)⌋ : ℤ) : ℝ) * (4 * Real.pi) ≤ deltaOf x j :=
        (le_div_iff₀ h4pi).mp h1
      linarith
    · have : deltaOf x j < (((⌊deltaOf x j / (4 * Real.pi)⌋ : ℤ) : ℝ) + 1) * (4 * Real.pi) :=
        (div_lt_iff₀ h4pi).mp h2
      linarith
  have hfeq : p.vectorField x' = p.vectorField x := p.vectorField_shiftAngle k x
  rw [← hfeq]
  exact hMv (p.vectorField x') ⟨x', hx'_box, rfl⟩

/-- Shifting a forward integral curve of `p.vectorField` by `k_j * 4π` preserves being an
integral curve on `[0, ∞)`. -/
theorem isIntegralCurveOn_shiftAngle (k : Fin n → ℤ) {γ : ℝ → FullState n m} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) s) :
    IsIntegralCurveOn (fun t ↦ shiftAngle k (γ t)) (fun _ w ↦ p.vectorField w) s := by
  intro t ht
  dsimp only
  rw [p.vectorField_shiftAngle k (γ t)]
  exact hasDerivWithinAt_shiftAngle k (hγ t ht)

/-- Forward solutions starting at two lifts of the same manifold point differ by a constant
`4π`-shift and project identically on `StateManifold n m` for all `t ≥ 0`. -/
theorem eqOn_Ici_of_projectState_eq {γ₁ γ₂ : ℝ → FullState n m}
    (hγ₁ : IsIntegralCurveOn γ₁ (fun _ w ↦ p.vectorField w) (Ici 0))
    (hγ₂ : IsIntegralCurveOn γ₂ (fun _ w ↦ p.vectorField w) (Ici 0))
    (h0 : projectState (γ₁ 0) = projectState (γ₂ 0)) :
    ∃ k : Fin n → ℤ,
      (∀ t ∈ Ici (0 : ℝ), γ₁ t = shiftAngle k (γ₂ t)) ∧
      ∀ t ∈ Ici (0 : ℝ), projectState (γ₁ t) = projectState (γ₂ t) := by
  obtain ⟨k, hk0⟩ := (projectState_eq_iff_exists_shiftAngle (γ₁ 0) (γ₂ 0)).mp h0
  have hV_cont : ContDiffOn ℝ 1 p.vectorField Set.univ := (p.contDiff_vectorField 1).contDiffOn
  have hshift := p.isIntegralCurveOn_shiftAngle k hγ₂
  have heq : EqOn γ₁ (fun t ↦ shiftAngle k (γ₂ t)) (Ici 0) :=
    ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hV_cont
      (fun t ht ↦ ⟨trivial, hγ₁ t ht⟩) (fun t ht ↦ ⟨trivial, hshift t ht⟩) hk0
  exact ⟨k, fun t ht ↦ heq ht, fun t ht ↦ by rw [heq ht, projectState_shiftAngle]⟩

end CompactBoxAndPeriodicity

section CalculusHelpers

private lemma antitoneOn_Icc_of_hasDerivWithinAt_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ r ∈ Ico a b, HasDerivWithinAt f (f' r) (Ici r) r)
    (hnonpos : ∀ r ∈ Ico a b, f' r ≤ 0) :
    AntitoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · exact le_rfl
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (y - x)
  have hε : 0 < ε := div_pos hδ (sub_pos.mpr hxy)
  let S : Set ℝ := {r ∈ Icc x y | f r ≤ f x + ε * (r - x)}
  have hS_ne : S.Nonempty := ⟨x, ⟨le_rfl, hxy.le⟩, by simp⟩
  have hS_bdd : BddAbove S := ⟨y, fun _ hr ↦ hr.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_xy : ContinuousOn (fun r ↦ f r - (f x + ε * (r - x))) (Icc x y) :=
      (hcont.mono (Icc_subset_Icc hx.1 hy.2)).sub
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hsub : S = Icc x y ∩ (fun r ↦ f r - (f x + ε * (r - x))) ⁻¹' Iic 0 := by
      ext r; simp [S]
    rw [hsub]
    exact hcont_xy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set c : ℝ := sSup S
  have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hcy : c = y := by
    by_contra hne
    have hlt : c < y := lt_of_le_of_ne hc_mem.1.2 hne
    have hc_Ico : c ∈ Ico a b := ⟨hx.1.trans hc_mem.1.1, hlt.trans_le hy.2⟩
    have htend := hasDerivWithinAt_iff_tendsto.mp (hderiv c hc_Ico)
    have hev1 : ∀ᶠ r in 𝓝[>] c,
        ‖r - c‖⁻¹ * ‖f r - f c - (r - c) • f' c‖ < ε / 2 :=
      ((Metric.tendsto_nhds.mp htend (ε / 2) (half_pos hε)).filter_mono
        (nhdsWithin_mono c Ioi_subset_Ici_self)).mono fun r hr ↦ by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
            (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))] using hr
    have hev2 : ∀ᶠ r in 𝓝[>] c, r ∈ Ioo c y := Ioo_mem_nhdsGT hlt
    obtain ⟨r, hr_bound, hr_Ioo⟩ := (hev1.and hev2).exists
    have hrc_pos : 0 < r - c := sub_pos.mpr hr_Ioo.1
    rw [Real.norm_eq_abs, abs_of_pos hrc_pos, Real.norm_eq_abs, smul_eq_mul] at hr_bound
    have hr_abs : |f r - f c - (r - c) * f' c| < (ε / 2) * (r - c) := by
      have h1 : |f r - f c - (r - c) * f' c| < (r - c) * (ε / 2) :=
        (inv_mul_lt_iff₀ hrc_pos).mp hr_bound
      linarith [show (r - c) * (ε / 2) = (ε / 2) * (r - c) by ring]
    have hr_upper : f r - f c < (r - c) * f' c + (ε / 2) * (r - c) := by
      linarith [(abs_lt.mp hr_abs).2]
    have hf'c : (r - c) * f' c ≤ 0 := by nlinarith [hrc_pos, hnonpos c hc_Ico]
    have heps : (ε / 2) * (r - c) ≤ ε * (r - c) :=
      mul_le_mul_of_nonneg_right (by linarith) hrc_pos.le
    have hfc : f c ≤ f x + ε * (c - x) := hc_mem.2
    have hr_S : r ∈ S := ⟨⟨hc_mem.1.1.trans hr_Ioo.1.le, hr_Ioo.2.le⟩, by
      linarith [show ε * (c - x) + ε * (r - c) = ε * (r - x) by ring]⟩
    exact absurd (le_csSup hS_bdd hr_S) (not_le_of_gt hr_Ioo.1)
  have hfy : f y ≤ f x + ε * (y - x) := hcy ▸ hc_mem.2
  have heq : ε * (y - x) = δ := div_mul_cancel₀ δ (sub_ne_zero.mpr hxy.ne')
  linarith

private lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {a : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ r ≥ a, HasDerivWithinAt f (f' r) (Ici r) r)
    (hnonpos : ∀ r ≥ a, f' r ≤ 0) :
    AntitoneOn f (Ici a) := by
  intro x hx y hy hxy
  exact antitoneOn_Icc_of_hasDerivWithinAt_nonpos
    (hcont.mono Icc_subset_Ici_self)
    (fun r hr ↦ hderiv r hr.1)
    (fun r hr ↦ hnonpos r hr.1)
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy

private lemma tendsto_zero_of_lipschitz_dissipation {E : Type*} [NormedAddCommGroup E]
    {e : ℝ → E} {V V' : ℝ → ℝ} {Mv cmin : ℝ} (hcmin : 0 < cmin)
    (he_lip : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ‖e b - e a‖ ≤ Mv * |b - a|)
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ V t)
    (hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t)
    (hV_le : ∀ t ≥ (0 : ℝ), V' t ≤ -(cmin * ‖e t‖ ^ 2)) :
    Tendsto e atTop (𝓝 0) := by
  have hMv : 0 ≤ Mv := by
    have h := he_lip 0 le_rfl 1 zero_le_one
    rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at h
    exact (norm_nonneg _).trans h
  have hV_anti : AntitoneOn V (Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hV_cont hV_deriv
      (fun t ht ↦ (hV_le t ht).trans (neg_nonpos.mpr (mul_nonneg hcmin.le (sq_nonneg _))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  set δ : ℝ := ε / (2 * (Mv + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  set η : ℝ := cmin * (ε / 2) ^ 2 * δ
  have hη : 0 < η := by positivity
  have hstep : ∀ N ≥ (0 : ℝ), ∃ t' ≥ (0 : ℝ), V t' ≤ V N - η := fun N hN ↦ by
    obtain ⟨t, htN, ht_dist⟩ := hnot N
    rw [dist_zero_right] at ht_dist
    have ht0 : 0 ≤ t := hN.trans htN
    refine ⟨t + δ, by linarith, ?_⟩
    let g : ℝ → ℝ := fun s ↦ V s + cmin * (ε / 2) ^ 2 * s
    have hsub_ici : Icc t (t + δ) ⊆ Ici 0 := fun s hs ↦ ht0.trans hs.1
    have hg_cont : ContinuousOn g (Icc t (t + δ)) :=
      (hV_cont.mono hsub_ici).add
        (continuousOn_const.mul continuousOn_id)
    have hg_deriv : ∀ r ∈ Ico t (t + δ),
        HasDerivWithinAt g (V' r + cmin * (ε / 2) ^ 2) (Ici r) r := fun r hr ↦
      (hV_deriv r (ht0.trans hr.1)).add
        (((hasDerivWithinAt_id r (Ici r)).const_mul (cmin * (ε / 2) ^ 2)).congr_deriv
          (by simp))
    have hg_nonpos : ∀ r ∈ Ico t (t + δ), V' r + cmin * (ε / 2) ^ 2 ≤ 0 := fun r hr ↦ by
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hdiff : ‖e r - e t‖ ≤ Mv * |r - t| := he_lip t ht0 r hr0
      have hrt : |r - t| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2]
      have hdiff2 : ‖e r - e t‖ ≤ ε / 2 := by
        calc ‖e r - e t‖ ≤ Mv * |r - t| := hdiff
          _ ≤ Mv * δ := mul_le_mul_of_nonneg_left hrt hMv
          _ ≤ (Mv + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
          _ = ε / 2 := by dsimp [δ]; field_simp
      have her : ε / 2 ≤ ‖e r‖ := by
        have htri : ‖e t‖ ≤ ‖e r - e t‖ + ‖e r‖ := by
          calc ‖e t‖ = ‖-(e r - e t) + e r‖ := by simp [sub_eq_add_neg]
            _ ≤ ‖-(e r - e t)‖ + ‖e r‖ := norm_add_le _ _
            _ = ‖e r - e t‖ + ‖e r‖ := by rw [norm_neg]
        linarith
      have hsq : (ε / 2) ^ 2 ≤ ‖e r‖ ^ 2 := pow_le_pow_left₀ (by positivity) her 2
      have := hV_le r hr0
      nlinarith
    have hg_anti : AntitoneOn g (Icc t (t + δ)) :=
      antitoneOn_Icc_of_hasDerivWithinAt_nonpos hg_cont hg_deriv hg_nonpos
    have hgt := hg_anti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith)
    have hVtN : V t ≤ V N := hV_anti hN ht0 htN
    dsimp only [g] at hgt
    linarith [show cmin * (ε / 2) ^ 2 * (t + δ) - cmin * (ε / 2) ^ 2 * t = η by
      dsimp [η]; ring]
  have hseq : ∀ k : ℕ, ∃ t ≥ (0 : ℝ), V t ≤ V 0 - (k : ℝ) * η := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht0, hVt⟩ := ih
      obtain ⟨t', ht'0, hVt'⟩ := hstep t ht0
      refine ⟨t', ht'0, ?_⟩
      linarith [show ((k + 1 : ℕ) : ℝ) * η = (k : ℝ) * η + η by push_cast; ring]
  obtain ⟨K, hK⟩ := exists_nat_gt (V 0 / η)
  obtain ⟨tK, htK0, hVtK⟩ := hseq K
  have hVK_lt : V 0 < (K : ℝ) * η := (div_lt_iff₀ hη).mp hK
  linarith [hV_nonneg tK htK0]

end CalculusHelpers

section GlobalExistenceAndAttractivity

variable {n m : ℕ} (p : HybridGrid n m)

/-- **Global forward existence and uniqueness (`Theorem 2`, compact sublevel trapping)**:
under `p.IsRegulated` and `p.HasStabilityCond`, for every initial state `x₀ : FullState n m`, there
exists a unique forward solution `γ : ℝ → FullState n m` on `[0, ∞)` of `γ' = K⁻¹ f(γ)` with
`γ 0 = x₀` and `lasalleV (γ t) ≤ lasalleV x₀`. -/
theorem existsUnique_globalForward_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) (x₀ : FullState n m) :
    ∃ γ : ℝ → FullState n m,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t) ∧
      (∀ t ∈ Ici (0 : ℝ), p.lasalleV (γ t) ≤ p.lasalleV x₀) ∧
      ∀ δ : ℝ → FullState n m, δ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (p.vectorField (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  obtain ⟨cH, hcH, hH_lower⟩ := p.exists_pos_mul_norm_sq_le_energyH
  obtain ⟨c1, c2, hc1, hc2, hdiss⟩ := p.lasalleDerivExpr_le_neg_dissipation hstab
  have hV_cont : ContDiffOn ℝ 1 p.vectorField Set.univ := (p.contDiff_vectorField 1).contDiffOn
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hV_cont (Set.mem_univ x₀)
  have hdec_Ico : ∀ {T : ℝ} {φ : ℝ → FullState n m}, 0 < T → φ 0 = x₀ →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt φ (p.vectorField (φ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, p.lasalleV (φ t) ≤ p.lasalleV x₀ := by
    intro T φ hT hφ0 hφ t ht
    have hsub : Icc 0 t ⊆ Ico 0 T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hanti : AntitoneOn (fun r ↦ p.lasalleV (φ r)) (Icc 0 t) := by
      refine antitoneOn_Icc_of_hasDerivWithinAt_nonpos
        (p.continuous_lasalleV.comp_continuousOn fun r hr ↦
          ((hφ r (hsub hr)).continuousWithinAt).mono Icc_subset_Ici_self)
        (fun r hr ↦ by
          have hr_Ico : r ∈ Ico 0 T := hsub (Ico_subset_Icc_self hr)
          exact p.hasDerivWithinAt_lasalleV_of_hasDerivWithinAt hreg
            ((hφ r hr_Ico).mono (Ici_subset_Ici.mpr hr.1)))
        (fun r _ ↦ (hdiss (φ r)).trans (by
          have hs0 : 0 ≤ ∑ j : Fin n, (Real.sin ((deltaOf (φ r) j - p.deltaR j) / 2)) ^ 2 :=
            Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          nlinarith [sq_nonneg ‖nonAnglePart (φ r) - p.refNonAngleEq‖]))
    simpa only [hφ0] using hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hy_bound : ∀ y : NonAngleState n m, p.energyH (y - p.refNonAngleEq) ≤ p.lasalleV x₀ →
      ‖y - p.refNonAngleEq‖ ≤ Real.sqrt (p.lasalleV x₀ / cH) := fun y hy ↦ by
    have h1 : cH * ‖y - p.refNonAngleEq‖ ^ 2 ≤ p.lasalleV x₀ := (hH_lower _).trans hy
    have h2 : ‖y - p.refNonAngleEq‖ ^ 2 ≤ p.lasalleV x₀ / cH := (le_div_iff₀ hcH).mpr (by linarith)
    calc ‖y - p.refNonAngleEq‖ = Real.sqrt (‖y - p.refNonAngleEq‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (p.lasalleV x₀ / cH) := Real.sqrt_le_sqrt h2
  set Ry : ℝ := Real.sqrt (p.lasalleV x₀ / cH)
  obtain ⟨Mv, hvf_bound⟩ := p.norm_vectorField_le_of_nonAnglePart_mem_closedBall Ry
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hb_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      have hV_le : ∀ t ∈ Ico 0 (sSup J), p.lasalleV (γ t) ≤ p.lasalleV x₀ :=
        hdec_Ico hb_pos hγ0 fun t ht ↦ (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt
      have hderiv_bd : ∀ t ∈ Ico 0 (sSup J), ‖p.vectorField (γ t)‖ ≤ Mv := fun t ht ↦ by
        have hEt : p.energyH (nonAnglePart (γ t) - p.refNonAngleEq) ≤ p.lasalleV x₀ := by
          have := hV_le t ht
          have hSt := p.anglePotentialS_nonneg (fun j ↦ deltaOf (γ t) j - p.deltaR j)
          rw [p.lasalleV_def] at this
          linarith
        exact hvf_bound (γ t) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy_bound _ hEt))
      have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hderiv_bd 0 ⟨le_rfl, hb_pos⟩)
      have hball_stay : ∀ t ∈ Ico 0 (sSup J), γ t ∈ closedBall x₀ (Mv * sSup J) := fun t ht ↦ by
        have hsub : Icc 0 t ⊆ Ico 0 (sSup J) := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr ↦ ((hγ_sol r (hIco_sub (hsub hr))).2).hasDerivWithinAt)
          (fun r hr ↦ hderiv_bd r (hsub hr)) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
        rw [hγ0, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
        exact mem_closedBall.mpr (by
          rw [dist_eq_norm]
          exact hmv.trans (mul_le_mul_of_nonneg_left ht.2.le hMv0))
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
          (hescape hbdd (closedBall x₀ (Mv * sSup J)) (isCompact_closedBall _ _)
            (subset_univ _))).exists
      exact ht_notK (hball_stay t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ (hγ_sol t (hIci_sub ht)).2, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ ?_⟩
  · exact hdec_Ico (by linarith [mem_Ici.mp ht] : 0 < t + 1) hγ0
      (fun r hr ↦ (hγ_sol r (hIci_sub hr.1)).2.hasDerivWithinAt) t ⟨mem_Ici.mp ht, by linarith⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hV_cont
      (fun t ht ↦ ⟨trivial, hδ t ht⟩)
      (fun t ht ↦ ⟨trivial, (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
      (hδ0.trans hγ0.symm)

/-- **Lifted global attractivity (`Theorem 2`, `FullState n m` form)**:
under `IsRegulated` and `HasStabilityCond`, for any forward solution `γ` on `[0, ∞)`,
1. `nonAnglePart (γ t) → p.refNonAngleEq` as `t → +∞`,
2. `sin ((deltaOf (γ t) j - p.deltaR j) / 2) → 0` for every `j : Fin n`, and
3. `Metric.infDist (γ t) p.liftedEquilibriumSet → 0` as `t → +∞`. -/
theorem tendsto_liftedEquilibriumSet_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {γ : ℝ → FullState n m}
    (hγ : IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0)) :
    Tendsto (fun t ↦ nonAnglePart (γ t)) atTop (𝓝 p.refNonAngleEq) ∧
      (∀ j : Fin n, Tendsto (fun t ↦ Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) p.liftedEquilibriumSet) atTop (𝓝 0) := by
  obtain ⟨cH, hcH, hH_lower⟩ := p.exists_pos_mul_norm_sq_le_energyH
  obtain ⟨c1, c2, hc1, hc2, hdiss⟩ := p.lasalleDerivExpr_le_neg_dissipation hstab
  have hV_cont : ContinuousOn (fun t ↦ p.lasalleV (γ t)) (Ici 0) :=
    p.continuous_lasalleV.comp_continuousOn fun t ht ↦ (hγ t ht).continuousWithinAt
  have hV_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (fun s ↦ p.lasalleV (γ s)) (p.lasalleDerivExpr (γ t)) (Ici t) t :=
    fun t ht ↦ p.hasDerivWithinAt_lasalleV_of_hasDerivWithinAt hreg
      ((hγ t ht).mono (Ici_subset_Ici.mpr ht))
  have hV_nonpos : ∀ t ≥ (0 : ℝ), p.lasalleDerivExpr (γ t) ≤ 0 := fun t _ ↦ by
    have hs0 : 0 ≤ ∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have := hdiss (γ t)
    nlinarith [sq_nonneg ‖nonAnglePart (γ t) - p.refNonAngleEq‖]
  have hV_anti : AntitoneOn (fun t ↦ p.lasalleV (γ t)) (Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV_nonpos
  set V0 : ℝ := p.lasalleV (γ 0)
  have hV_le0 : ∀ t ≥ (0 : ℝ), p.lasalleV (γ t) ≤ V0 := fun t ht ↦ hV_anti le_rfl ht ht
  set Ry : ℝ := Real.sqrt (V0 / cH)
  have hy_bound : ∀ t ≥ (0 : ℝ), ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ≤ Ry := fun t ht ↦ by
    have hE : p.energyH (nonAnglePart (γ t) - p.refNonAngleEq) ≤ V0 := by
      have hVt := hV_le0 t ht
      have hSt := p.anglePotentialS_nonneg (fun j ↦ deltaOf (γ t) j - p.deltaR j)
      rw [p.lasalleV_def] at hVt
      linarith
    have h1 : cH * ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 ≤ V0 := (hH_lower _).trans hE
    have h2 : ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 ≤ V0 / cH :=
      (le_div_iff₀ hcH).mpr (by linarith)
    calc ‖nonAnglePart (γ t) - p.refNonAngleEq‖ =
          Real.sqrt (‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (V0 / cH) := Real.sqrt_le_sqrt h2
  obtain ⟨Mv, hMv_bound⟩ := p.norm_vectorField_le_of_nonAnglePart_mem_closedBall Ry
  have hvf_bound : ∀ t ≥ (0 : ℝ), ‖p.vectorField (γ t)‖ ≤ Mv := fun t ht ↦
    hMv_bound (γ t) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy_bound t ht))
  let e : ℝ → FullState n m := fun t ↦
    toFullState (fun j ↦ Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2))
      (nonAnglePart (γ t) - p.refNonAngleEq)
  let Φ : FullState n m → FullState n m := fun x ↦
    toFullState (fun j ↦ Real.sin ((deltaOf x j - p.deltaR j) / 2))
      (nonAnglePart x - p.refNonAngleEq)
  have hΦ_lip : ∀ x₁ x₂ : FullState n m, ‖Φ x₁ - Φ x₂‖ ≤ ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rcases idx with j | idx
    · change (Real.sin ((deltaOf x₁ j - p.deltaR j) / 2) -
          Real.sin ((deltaOf x₂ j - p.deltaR j) / 2)) ^ 2 ≤ (x₁ (Sum.inl j) - x₂ (Sum.inl j)) ^ 2
      have hsin := Real.abs_sin_sub_sin_le ((deltaOf x₁ j - p.deltaR j) / 2)
        ((deltaOf x₂ j - p.deltaR j) / 2)
      have hsub : |(deltaOf x₁ j - p.deltaR j) / 2 - (deltaOf x₂ j - p.deltaR j) / 2| ≤
          |x₁ (Sum.inl j) - x₂ (Sum.inl j)| := by
        rw [show (deltaOf x₁ j - p.deltaR j) / 2 - (deltaOf x₂ j - p.deltaR j) / 2 =
            (x₁ (Sum.inl j) - x₂ (Sum.inl j)) / 2 by rw [deltaOf_eq, deltaOf_eq]; ring,
          abs_div, abs_two]
        exact div_le_self (abs_nonneg _) one_le_two
      exact sq_le_sq.mpr (by simpa only [Real.norm_eq_abs] using hsin.trans hsub)
    · change ((x₁ (Sum.inr idx) - p.refNonAngleEq idx) -
          (x₂ (Sum.inr idx) - p.refNonAngleEq idx)) ^ 2 ≤ (x₁ (Sum.inr idx) - x₂ (Sum.inr idx)) ^ 2
      ring_nf; rfl
  have hγ_lip : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ‖γ b - γ a‖ ≤ Mv * |b - a| := fun a ha b hb ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hγ r hr) (fun r hr ↦ hvf_bound r hr) ha hb
  have he_lip : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ‖e b - e a‖ ≤ Mv * |b - a| := fun a ha b hb ↦
    (hΦ_lip (γ b) (γ a)).trans (hγ_lip a ha b hb)
  set RK : ℝ := Real.sqrt (n + Ry ^ 2)
  have heK : ∀ t ≥ (0 : ℝ), e t ∈ closedBall 0 RK := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    have hs_le : ∑ j : Fin n, ‖e t (Sum.inl j)‖ ^ 2 ≤ n := by
      calc ∑ j : Fin n, ‖e t (Sum.inl j)‖ ^ 2
          = ∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [e, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
        _ = n := by simp
    have hy_le : ∑ idx : NonAngleIdx n m, ‖e t (Sum.inr idx)‖ ^ 2 ≤ Ry ^ 2 := by
      have heq : ∑ idx : NonAngleIdx n m, ‖e t (Sum.inr idx)‖ ^ 2 =
          ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun idx _ ↦ by simp [e]
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hy_bound t ht) 2
    linarith
  let cmin : ℝ := min c1 c2
  have hcmin : 0 < cmin := lt_min hc1 hc2
  let H : FullState n m → ℝ := fun z ↦ cmin * ‖z‖ ^ 2
  have hVle : ∀ t ≥ (0 : ℝ), p.lasalleDerivExpr (γ t) ≤ -H (e t) := fun t ht ↦ by
    have hnorm_e : ‖e t‖ ^ 2 =
        (∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2) +
        ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
      · rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun idx _ ↦ by simp [e]
    have hd := hdiss (γ t)
    have h1 : 0 ≤ ∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 := sq_nonneg _
    dsimp only [H]
    rw [hnorm_e, mul_add]
    have ha : cmin * ∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2 ≤
        c1 * ∑ j : Fin n, (Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) h1
    have hb : cmin * ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 ≤
        c2 * ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) h2
    linarith
  have he_tend0 : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_of_lipschitz_dissipation hcmin he_lip hV_cont
      (fun t _ ↦ p.lasalleV_nonneg (γ t)) hV_deriv hVle
  have hy_tend : Tendsto (fun t ↦ nonAnglePart (γ t)) atTop (𝓝 p.refNonAngleEq) := by
    have hsub : Tendsto (fun t ↦ nonAnglePart (γ t) - p.refNonAngleEq) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp he_tend0))
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
      refine Finset.sum_le_sum fun idx _ ↦ by simp [e]
    simpa only [sub_add_cancel, zero_add] using hsub.add_const p.refNonAngleEq
  have hsin_tend : ∀ j : Fin n,
      Tendsto (fun t ↦ Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)) atTop (𝓝 0) := fun j ↦ by
    have hproj : Continuous (fun z : FullState n m ↦ z (Sum.inl j)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FullIdx n m ↦ ℝ) (Sum.inl j)).comp
        ((WithLp.linearEquiv 2 ℝ (FullIdx n m → ℝ)).toContinuousLinearEquiv :
          FullState n m →L[ℝ] (FullIdx n m → ℝ))).continuous
    exact ((hproj.tendsto 0).comp he_tend0).congr fun t ↦ by simp [e]
  refine ⟨hy_tend, hsin_tend, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  let scale : ℝ := Real.sqrt (n * Real.pi ^ 2 + 1)
  have hscale : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  set η : ℝ := min (1 / 2) ((ε / 2) / scale)
  have hη : 0 < η := lt_min (by norm_num) (div_pos (half_pos hε) hscale)
  have hy_ev : ∀ᶠ t in atTop, ‖nonAnglePart (γ t) - p.refNonAngleEq‖ < ε / 2 :=
    (Metric.tendsto_nhds.mp hy_tend (ε / 2) (half_pos hε)).mono fun t ht ↦ by
      simpa only [dist_eq_norm] using ht
  have hsin_ev : ∀ j : Fin n,
      ∀ᶠ t in atTop, |Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)| < η := fun j ↦ by
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_atTop.mp (hsin_tend j) η hη
  have hall_sin : ∀ᶠ t in atTop, ∀ j : Fin n,
      |Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)| < η :=
    eventually_all.mpr hsin_ev
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hy_ev.and hall_sin)
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨hy_t, hsin_t⟩ := hT t ht
  have hdist_ang : ∀ j : Fin n, ∃ k : ℤ,
      |(deltaOf (γ t) j - p.deltaR j) - (k : ℝ) * (2 * Real.pi)| ≤
        Real.pi * |Real.sin ((deltaOf (γ t) j - p.deltaR j) / 2)| := fun j ↦ by
    set u : ℝ := (deltaOf (γ t) j - p.deltaR j) / 2
    set k : ℤ := round (u / Real.pi)
    refine ⟨k, ?_⟩
    have hsub_bd : |u - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      have hr := abs_sub_round (u / Real.pi)
      have heq : u - (k : ℝ) * Real.pi = Real.pi * (u / Real.pi - (k : ℝ)) := by
        field_simp [hpi.ne']
      rw [heq, abs_mul, abs_of_pos hpi]
      nlinarith
    have hsin_eq : |Real.sin (u - (k : ℝ) * Real.pi)| = |Real.sin u| := by
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hjordan : (2 / Real.pi) * |u - (k : ℝ) * Real.pi| ≤
        |Real.sin (u - (k : ℝ) * Real.pi)| := Real.mul_abs_le_abs_sin hsub_bd
    rw [hsin_eq] at hjordan
    have h2u : |(deltaOf (γ t) j - p.deltaR j) - (k : ℝ) * (2 * Real.pi)| =
        2 * |u - (k : ℝ) * Real.pi| := by
      rw [show (deltaOf (γ t) j - p.deltaR j) - (k : ℝ) * (2 * Real.pi) =
          2 * (u - (k : ℝ) * Real.pi) by dsimp [u]; ring, abs_mul, abs_of_pos two_pos]
    rw [h2u]
    have hmul := mul_le_mul_of_nonneg_left hjordan hpi.le
    have heq2 : Real.pi * ((2 / Real.pi) * |u - (k : ℝ) * Real.pi|) =
        2 * |u - (k : ℝ) * Real.pi| := by field_simp [hpi.ne']
    linarith
  choose k hk_bd using hdist_ang
  let eqPt : FullState n m :=
    toFullState (fun j ↦ p.deltaR j + (k j : ℝ) * (2 * Real.pi)) p.refNonAngleEq
  have heq_mem : eqPt ∈ p.liftedEquilibriumSet :=
    ⟨fun j ↦ ⟨k j, by simp [eqPt]⟩, by simp [eqPt]⟩
  have hdist_le : dist (γ t) eqPt < ε := by
    rw [dist_eq_norm]
    have hnorm_sq : ‖γ t - eqPt‖ ^ 2 ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      have h_ang : ∑ j : Fin n, ‖(γ t - eqPt) (Sum.inl j)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have h1 : ∀ j : Fin n, ‖(γ t - eqPt) (Sum.inl j)‖ ^ 2 ≤
            (Real.pi * η) ^ 2 := fun j ↦ by
          simp only [Real.norm_eq_abs, sq_abs]
          have hsub : (γ t - eqPt) (Sum.inl j) =
              (deltaOf (γ t) j - p.deltaR j) - (k j : ℝ) * (2 * Real.pi) := by
            simp only [PiLp.sub_apply, eqPt, toFullState_apply_inl, deltaOf_eq]; ring
          rw [hsub]
          have ha : |(deltaOf (γ t) j - p.deltaR j) - (k j : ℝ) * (2 * Real.pi)| ≤
              Real.pi * η := (hk_bd j).trans (mul_le_mul_of_nonneg_left (hsin_t j).le hpi.le)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
        calc ∑ j : Fin n, ‖(γ t - eqPt) (Sum.inl j)‖ ^ 2
            ≤ ∑ _ : Fin n, (Real.pi * η) ^ 2 := Finset.sum_le_sum fun j _ ↦ h1 j
          _ = (n : ℝ) * Real.pi ^ 2 * η ^ 2 := by simp; ring
          _ ≤ (n : ℝ) * Real.pi ^ 2 * ((ε / 2) / scale) ^ 2 := by
              have hη_le : η ≤ (ε / 2) / scale := min_le_right _ _
              have hsq : η ^ 2 ≤ ((ε / 2) / scale) ^ 2 :=
                pow_le_pow_left₀ hη.le hη_le 2
              exact mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (((n : ℝ) * Real.pi ^ 2) / ((n : ℝ) * Real.pi ^ 2 + 1)) * (ε / 2) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.pi ^ 2 + 1)]; ring
          _ ≤ 1 * (ε / 2) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [div_le_one (by positivity)]; linarith
          _ = (ε / 2) ^ 2 := one_mul _
      have h_nonang : ∑ idx : NonAngleIdx n m, ‖(γ t - eqPt) (Sum.inr idx)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have heq : ∑ idx : NonAngleIdx n m, ‖(γ t - eqPt) (Sum.inr idx)‖ ^ 2 =
            ‖nonAnglePart (γ t) - p.refNonAngleEq‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun idx _ ↦ by
            simp only [PiLp.sub_apply, eqPt, toFullState_apply_inr, nonAnglePart_apply]
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hy_t.le 2
      linarith
    have hsqrt_lt : ‖γ t - eqPt‖ ≤ Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) := by
      calc ‖γ t - eqPt‖ = Real.sqrt (‖γ t - eqPt‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    have hε_lt : Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) < ε := by
      rw [Real.sqrt_lt' hε]; nlinarith
    exact hsqrt_lt.trans_lt hε_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem heq_mem).trans_lt hdist_le

/-- **Pointwise convergence to an equilibrium (`Theorem 2`, `FullState n m`)**:
because `p.liftedEquilibriumSet` is `2π`-separated and forward solutions are continuous,
`infDist (γ t) p.liftedEquilibriumSet → 0` forces `γ t` to converge pointwise to a unique
equilibrium `xStar ∈ p.liftedEquilibriumSet` (so `projectState (γ t)` converges pointwise to
`projectState xStar ∈ p.equilibriumSet`). -/
theorem exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond)
    {γ : ℝ → FullState n m}
    (hγ : IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0)) :
    ∃ xStar ∈ p.liftedEquilibriumSet, Tendsto γ atTop (𝓝 xStar) := by
  have hinf := (p.tendsto_liftedEquilibriumSet_of_stabilityCond hreg hstab hγ).2.2
  rw [Metric.tendsto_atTop] at hinf
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  obtain ⟨T0, hT0⟩ := hinf (Real.pi / 2) hpi2
  set T : ℝ := max T0 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hinf_T : ∀ t ≥ T, ∃ eqPt ∈ p.liftedEquilibriumSet, dist (γ t) eqPt < Real.pi / 2 :=
    fun t ht ↦ by
      have hdist : Metric.infDist (γ t) p.liftedEquilibriumSet < Real.pi / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using
          hT0 t ((le_max_left _ _).trans ht)
      exact (Metric.infDist_lt_iff
        ⟨p.liftedDesiredEquilibrium, p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet⟩).mp
        hdist
  obtain ⟨xStar, hxStar, hdx0⟩ := hinf_T T le_rfl
  refine ⟨xStar, hxStar, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hstay : ∀ t ≥ T, dist (γ t) xStar < Real.pi := fun t ht ↦ by
    by_contra hnot
    push Not at hnot
    have hcont : ContinuousOn (fun s ↦ dist (γ s) xStar) (Icc T t) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        fun s hs ↦ ((hγ s (hT_nonneg.trans hs.1)).continuousWithinAt).mono
          (fun _ hr ↦ hT_nonneg.trans hr.1)
    have hmem : Real.pi ∈ Icc (dist (γ T) xStar) (dist (γ t) xStar) :=
      ⟨by linarith, hnot⟩
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont hmem
    obtain ⟨eq₁, heq₁, hds⟩ := hinf_T s hs.1
    have hne : eq₁ ≠ xStar := fun heq ↦ by linarith [heq ▸ hds]
    have hsep := p.dist_ge_two_pi_of_mem_liftedEquilibriumSet_ne heq₁ hxStar hne
    have htri := dist_triangle eq₁ (γ s) xStar
    rw [dist_comm eq₁ (γ s)] at htri
    linarith
  obtain ⟨T1, hT1⟩ := hinf (min ε (Real.pi / 2)) (lt_min hε hpi2)
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have htT1 : T1 ≤ t := (le_max_right _ _).trans ht
  have hlt : Metric.infDist (γ t) p.liftedEquilibriumSet < min ε (Real.pi / 2) := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hT1 t htT1
  obtain ⟨eqt, heqt, hdeqt⟩ := (Metric.infDist_lt_iff
    ⟨p.liftedDesiredEquilibrium, p.liftedDesiredEquilibrium_mem_liftedEquilibriumSet⟩).mp hlt
  have heq : eqt = xStar := by
    by_contra hne
    have hsep := p.dist_ge_two_pi_of_mem_liftedEquilibriumSet_ne heqt hxStar hne
    have htri := dist_triangle eqt (γ t) xStar
    rw [dist_comm eqt (γ t)] at htri
    have := hstay t htT
    have := hdeqt.trans_le (min_le_right _ _)
    linarith
  rw [← heq]
  exact hdeqt.trans_le (min_le_left _ _)

/-- **Theorem 2 (Global attractivity on `FullState n m` and `StateManifold n m`)**:
under `p.IsRegulated` and `p.HasStabilityCond`, for every initial state `x₀ : FullState n m`,
the unique global forward solution `γ` converges pointwise to an equilibrium `xStar ∈
p.liftedEquilibriumSet` (so `projectState (γ t)` converges pointwise to `projectState xStar ∈
p.equilibriumSet`, and both `Metric.infDist` distances converge to `0`). -/
theorem globalAttractivity_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) (x₀ : FullState n m) :
    ∃ γ : ℝ → FullState n m,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t) ∧
      (∃ xStar ∈ p.liftedEquilibriumSet, Tendsto γ atTop (𝓝 xStar)) ∧
      (∃ zStar ∈ p.equilibriumSet, Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) p.liftedEquilibriumSet) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) p.equilibriumSet) atTop (𝓝 0) := by
  obtain ⟨γ, hγ0, hγ_deriv, -, -⟩ :=
    p.existsUnique_globalForward_of_stabilityCond hreg hstab x₀
  have hγ_ic : IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) :=
    fun t ht ↦ (hγ_deriv t ht).hasDerivWithinAt
  have hconv := p.tendsto_liftedEquilibriumSet_of_stabilityCond hreg hstab hγ_ic
  obtain ⟨xStar, hxStar, hpt⟩ :=
    p.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond hreg hstab hγ_ic
  have hzStar : projectState xStar ∈ p.equilibriumSet :=
    (p.projectState_mem_equilibriumSet_iff xStar).mpr hxStar
  have hproj_pt : Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 (projectState xStar)) :=
    continuous_projectState.continuousAt.tendsto.comp hpt
  refine ⟨γ, hγ0, hγ_deriv, ⟨xStar, hxStar, hpt⟩, ⟨projectState xStar, hzStar, hproj_pt⟩,
    hconv.2.2, ?_⟩
  exact squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
    (fun t ↦ Metric.infDist_le_dist_of_mem hzStar)
    (tendsto_iff_dist_tendsto_zero.mp hproj_pt)

/-- **Theorem 2 (`StateManifold n m` form)**: from every initial state `z₀ ∈ 𝕄^n × ℝ^{10n + m}`
and every lift `x₀` of `z₀`, the unique forward solution projects to a unique trajectory on
`𝕄^n × ℝ^{10n + m}` converging pointwise to an equilibrium `zStar ∈ Ω^\star`. -/
theorem globalAttractivity_stateManifold_of_stabilityCond
    (hreg : p.IsRegulated) (hstab : p.HasStabilityCond) (z₀ : StateManifold n m) :
    (∀ x₀ : FullState n m, projectState x₀ = z₀ →
      ∃ γ : ℝ → FullState n m,
        γ 0 = x₀ ∧ (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (p.vectorField (γ t)) t)) ∧
    (∀ γ : ℝ → FullState n m,
      IsIntegralCurveOn γ (fun _ w ↦ p.vectorField w) (Ici 0) →
      projectState (γ 0) = z₀ →
      ∃ zStar ∈ p.equilibriumSet, Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)) := by
  refine ⟨fun x₀ _ ↦ ?_, fun γ hγ _ ↦ ?_⟩
  · obtain ⟨γ, hγ0, hγ_deriv, -, -⟩ :=
      p.existsUnique_globalForward_of_stabilityCond hreg hstab x₀
    exact ⟨γ, hγ0, hγ_deriv⟩
  · obtain ⟨xStar, hxStar, hpt⟩ :=
      p.exists_mem_liftedEquilibriumSet_tendsto_of_stabilityCond hreg hstab hγ
    exact ⟨projectState xStar, (p.projectState_mem_equilibriumSet_iff xStar).mpr hxStar,
      continuous_projectState.continuousAt.tendsto.comp hpt⟩

end GlobalExistenceAndAttractivity

section SampleWitness

/-- Theorem 2 instantiated on the balanced non-synchronous two-grid system
`sampleTwoGridBalanced` (`ω_r = (50, 60)`). -/
theorem sampleTwoGridBalanced_globalAttractivity (x₀ : FullState 2 1) :
    ∃ γ : ℝ → FullState 2 1,
      γ 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt γ (sampleTwoGridBalanced.vectorField (γ t)) t) ∧
      (∃ xStar ∈ sampleTwoGridBalanced.liftedEquilibriumSet, Tendsto γ atTop (𝓝 xStar)) ∧
      (∃ zStar ∈ sampleTwoGridBalanced.equilibriumSet,
        Tendsto (fun t ↦ projectState (γ t)) atTop (𝓝 zStar)) ∧
      Tendsto (fun t ↦ Metric.infDist (γ t) sampleTwoGridBalanced.liftedEquilibriumSet)
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Metric.infDist (projectState (γ t)) sampleTwoGridBalanced.equilibriumSet)
        atTop (𝓝 0) :=
  sampleTwoGridBalanced.globalAttractivity_of_stabilityCond
    sampleTwoGridBalanced_isRegulated sampleTwoGridBalanced_hasStabilityCond x₀

end SampleWitness

end HybridGrid

end Papers.arxiv_2203_12256
