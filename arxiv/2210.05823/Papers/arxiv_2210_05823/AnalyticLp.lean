module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2210_05823.Defs

import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezInterpolation
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Carleson Interpolation in $H^\infty(\mathbb{D})$, Signed Powers, and Duality of $\ell^p_A$

Section 1 (Introduction) and Section 2 (Preliminaries) of Raymond Cheng and
Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.carleson_hInfty_interpolation_iff`,
  `Papers.arxiv_2210_05823.carleson_isBoundedHolomorphicOn_interpolation_iff`: Carleson's
  $H^\infty(\mathbb{D})$ interpolation theorem.
* `Papers.arxiv_2210_05823.continuous_signedPow`, `Papers.arxiv_2210_05823.signedPow_mul`,
  `Papers.arxiv_2210_05823.signedPow_mul_self`, `Papers.arxiv_2210_05823.signedPow_pow`,
  `Papers.arxiv_2210_05823.signedPow_signedPow`: calculus and algebraic laws of
  $\alpha^{\langle s \rangle}$.
* `Papers.arxiv_2210_05823.LpAnalytic.uniformConvexSpace`,
  `Papers.arxiv_2210_05823.LpAnalytic.strictConvexSpace`,
  `Papers.arxiv_2210_05823.LpAnalytic.surjective_inclusionInDoubleDual`: uniform convexity,
  strict convexity, and reflexivity of $\ell^p_A$ for $1 < p < \infty$.
* `Papers.arxiv_2210_05823.LpAnalytic.monomial`, `Papers.arxiv_2210_05823.LpAnalytic.const`,
  `Papers.arxiv_2210_05823.LpAnalytic.evalCLM`, `Papers.arxiv_2210_05823.LpAnalytic.l1Mul`,
  `Papers.arxiv_2210_05823.LpAnalytic.dualEquiv`,
  `Papers.arxiv_2210_05823.LpAnalytic.dualSignedPow`: monomials, point-evaluation functionals,
  $\ell^1_A$ multiplication, $(\ell^p_A)^* \simeq \ell^q_A$ isometric duality, and
  $f^{\langle p - 1 \rangle}$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 1 (Carleson's theorem):
  `carleson_hInfty_interpolation_iff`, `carleson_isBoundedHolomorphicOn_interpolation_iff`.
* `Cheng_Felder_Interpolation.tex`, Section 2, Banach geometry of $\ell^p_A$:
  `LpAnalytic.uniformConvexSpace`, `LpAnalytic.strictConvexSpace`,
  `LpAnalytic.surjective_inclusionInDoubleDual`, `LpAnalytic.l1Mul`, `LpAnalytic.norm_l1Mul_le`.
* `Cheng_Felder_Interpolation.tex`, Section 2, duality pairing and $\Lambda_w$:
  `LpAnalytic.summable_coeff_mul`, `LpAnalytic.norm_pairing_le`, `LpAnalytic.dualEquiv`,
  `LpAnalytic.evalKernel_apply`, `LpAnalytic.norm_evalKernel`, `LpAnalytic.evalCLM`,
  `LpAnalytic.norm_evalCLM`.
* `Cheng_Felder_Interpolation.tex`, Section 2:
  `signedPow_mul`, `signedPow_mul_self`, `signedPow_pow`, `signedPow_signedPow`,
  `LpAnalytic.dualSignedPow`, `LpAnalytic.norm_dualSignedPow`,
  `LpAnalytic.pairing_self_dualSignedPow`, `LpAnalytic.dualSignedPow_dualSignedPow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Section 1: Carleson's $H^\infty(\mathbb{D})$ Interpolation Theorem -/

section CarlesonInterpolation

private lemma pseudoHyperbolicExpr_symm (a b : ℂ) :
    TauCeti.pseudoHyperbolicExpr a b = TauCeti.pseudoHyperbolicExpr b a := by
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]
  congr 1; rw [← norm_conj (1 - starRingEnd ℂ b * a)]
  simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private lemma exists_div_mobius {g : ℂ → ℂ} {a : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ M)
    (ha : a ∈ ball (0 : ℂ) 1) (hga : g a = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - starRingEnd ℂ a * ζ)) * q ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ‖q ζ‖ ≤ M) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hd_ds := (differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr hg_diff
  let q : ℂ → ℂ := fun ζ ↦ (1 - starRingEnd ℂ a * ζ) * dslope g a ζ
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).mul hd_ds
  have hq_fac : ∀ ζ ∈ ball (0 : ℂ) 1, g ζ = ((ζ - a) / (1 - starRingEnd ℂ a * ζ)) * q ζ :=
    fun ζ hζ ↦ by
      have hd := sub_smul_dslope g a ζ; rw [hga, sub_zero, smul_eq_mul] at hd; dsimp [q]
      rw [← mul_assoc, div_mul_cancel₀ _ (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hζ ha), hd]
  refine ⟨q, hq_diff, hq_fac, fun ζ₀ hζ₀ ↦ ?_⟩
  have hζ₀_lt := mem_ball_zero_iff.mp hζ₀; have ha1 : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * ‖q ζ₀‖ ≤ M := fun ε hε0 hε1 ↦ by
    set δ := min (1 - ‖ζ₀‖) (ε * (1 - ‖a‖) / 2); set r := 1 - δ / 2
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hζ₀_lt) (by positivity)
    have hr1 : r < 1 := (by dsimp [r]; linarith)
    have hζ₀_r : ‖ζ₀‖ < r := by dsimp [r]; linarith [min_le_left (1 - ‖ζ₀‖) (ε * (1 - ‖a‖) / 2)]
    have hr0 : 0 < r := (norm_nonneg ζ₀).trans_lt hζ₀_r
    have hd_cl := (hq_diff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball hr1))).diffContOnCl
    have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖q w‖ ≤ M / (1 - ε) := fun w hw ↦ by
      rw [frontier_ball (0 : ℂ) hr0.ne'] at hw
      have hw_norm : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
      have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; exact hr1
      have hden_ge : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ := by
        have htri := norm_sub_le (1 - starRingEnd ℂ a * w) (-(starRingEnd ℂ a * w))
        rw [show (1 - starRingEnd ℂ a * w) - (-(starRingEnd ℂ a * w)) = 1 by ring,
          norm_one, norm_neg, norm_mul, norm_conj, hw_norm] at htri
        linarith [mul_le_mul_of_nonneg_left hr1.le (norm_nonneg a)]
      have hden_pos : 0 < ‖1 - starRingEnd ℂ a * w‖ := ha1.trans_le hden_ge
      have hid : 1 - starRingEnd ℂ a * w = w * starRingEnd ℂ (w - a) + (1 - (r : ℂ) ^ 2) := by
        rw [map_sub, mul_sub, mul_conj', hw_norm]; ring
      have hnum : ‖1 - starRingEnd ℂ a * w‖ ≤ ‖w - a‖ + 2 * (1 - r) := by
        have htri := hid ▸ norm_add_le (w * starRingEnd ℂ (w - a)) (1 - (r : ℂ) ^ 2)
        have h1r2 : ‖(1 - (r : ℂ) ^ 2)‖ = 1 - r ^ 2 := by
          rw [show (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_of_nonneg (by nlinarith)]
        rw [norm_mul, norm_conj, hw_norm, h1r2] at htri
        nlinarith [norm_nonneg (w - a)]
      have hdiv : 2 * (1 - r) / ‖1 - starRingEnd ℂ a * w‖ ≤ ε := by
        rw [div_le_iff₀ hden_pos]; dsimp [r]
        have := min_le_right (1 - ‖ζ₀‖) (ε * (1 - ‖a‖) / 2); nlinarith
      have hb_ge : 1 - ε ≤ ‖(w - a) / (1 - starRingEnd ℂ a * w)‖ := by
        rw [norm_div, le_div_iff₀ hden_pos]
        have : (1 - 2 * (1 - r) / ‖1 - starRingEnd ℂ a * w‖) * ‖1 - starRingEnd ℂ a * w‖ =
            ‖1 - starRingEnd ℂ a * w‖ - 2 * (1 - r) := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']
        nlinarith
      rw [le_div_iff₀' (sub_pos.mpr hε1)]
      calc (1 - ε) * ‖q w‖ ≤ ‖(w - a) / (1 - starRingEnd ℂ a * w)‖ * ‖q w‖ :=
            mul_le_mul_of_nonneg_right hb_ge (norm_nonneg _)
        _ = ‖g w‖ := by rw [← norm_mul, ← hq_fac w hw_ball]
        _ ≤ M := hg_bound w hw_ball
    exact (le_div_iff₀' (sub_pos.mpr hε1)).mp <| norm_le_of_forall_mem_frontier_norm_le
      isBounded_ball hd_cl hfront (subset_closure (mem_ball_zero_iff.mpr hζ₀_r))
  by_contra! hgt
  set ε := (‖q ζ₀‖ - M) / (2 * (‖q ζ₀‖ + 1)); have hq_pos : 0 < ‖q ζ₀‖ := hM.trans_lt hgt
  have hε1 : ε < 1 := by dsimp [ε]; rw [div_lt_one (by positivity)]; linarith
  have hmul : ε * (2 * (‖q ζ₀‖ + 1)) = ‖q ζ₀‖ - M := div_mul_cancel₀ _ (by positivity)
  nlinarith [h_eps ε (div_pos (sub_pos.mpr hgt) (by positivity)) hε1]

private lemma multipliable_and_le_tprod_of_forall_finset {ι : Type*} {r : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hr1 : ∀ i, r i ≤ 1) (hF : ∀ s : Finset ι, δ ≤ ∏ i ∈ s, r i) :
    Multipliable r ∧ δ ≤ ∏' i, r i := by
  have hr_pos : ∀ i, 0 < r i := fun i ↦ hδ.trans_le (by simpa using hF {i})
  have hu_sum : Summable (fun i ↦ -Real.log (r i)) :=
    summable_of_sum_le (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hr_pos i).le (hr1 i)))
      (c := -Real.log δ) fun s ↦ by
      have hlog := Real.log_le_log hδ (hF s)
      rw [Real.log_prod (fun i _ ↦ (hr_pos i).ne')] at hlog; rw [Finset.sum_neg_distrib]; linarith
  have hprod : HasProd r (Real.exp (-∑' i, -Real.log (r i))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hu_sum.neg.hasSum
    rw [tsum_neg] at hexp; refine hexp.congr fun s ↦ ?_; dsimp only [Function.comp_def]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_neg, Real.exp_log (hr_pos i)]
  exact ⟨hprod.multipliable, (ge_of_tendsto hprod (Eventually.of_forall hF)).trans_eq
    hprod.tprod_eq.symm⟩

private lemma exists_uniform_basis_of_hInfty_interp {z : ℕ → ℂ} (hz : ∀ k, z k ∈ ball (0 : ℂ) 1)
    (hinterp : ∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ k : ℕ, ‖w k‖ ≤ B) →
      ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ k : ℕ, f.1 ⟨z k, hz k⟩ = w k) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖f‖ ≤ M ∧ f.1 ⟨z k, hz k⟩ = 1 ∧ ∀ j : ℕ, j ≠ k → f.1 ⟨z j, hz j⟩ = 0 := by
  let A := HInftyBanachAlg (ball (0 : ℂ) 1)
  let evCLM (k : ℕ) : A →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ f.1 ⟨z k, hz k⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun f ↦ by simpa using BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨z k, hz k⟩
  let I_Z : Submodule ℂ A := ⨅ k : ℕ, LinearMap.ker (evCLM k).toLinearMap
  have hIZ_mem (f : A) : f ∈ I_Z ↔ ∀ k : ℕ, f.1 ⟨z k, hz k⟩ = 0 := by
    simp [I_Z, Submodule.mem_iInf, evCLM]
  have hIZ_closed : IsClosed (I_Z : Set A) := by
    rw [show (I_Z : Set A) = ⋂ k : ℕ, {f : A | evCLM k f = 0} by
      ext f; simp [SetLike.mem_coe, hIZ_mem, evCLM]]
    exact isClosed_iInter fun k ↦ isClosed_eq (evCLM k).continuous continuous_const
  choose liftFn hliftFn using fun w : lp (fun _ : ℕ ↦ ℂ) ∞ ↦
    hinterp (fun k ↦ w k) ⟨‖w‖, fun k ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero w k⟩
  let S : lp (fun _ : ℕ ↦ ℂ) ∞ →ₗ[ℂ] A ⧸ I_Z :=
    { toFun := fun w ↦ Submodule.Quotient.mk (liftFn w)
      map_add' := fun w₁ w₂ ↦ by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, hIZ_mem]; intro k
        change (liftFn (w₁ + w₂)).1 ⟨z k, hz k⟩ -
          ((liftFn w₁).1 ⟨z k, hz k⟩ + (liftFn w₂).1 ⟨z k, hz k⟩) = 0
        rw [hliftFn (w₁ + w₂) k, hliftFn w₁ k, hliftFn w₂ k]; simp
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hIZ_mem]; intro k
        change (liftFn (c • w)).1 ⟨z k, hz k⟩ - c * (liftFn w).1 ⟨z k, hz k⟩ = 0
        rw [hliftFn (c • w) k, hliftFn w k]; simp }
  let evQ (k : ℕ) : (A ⧸ I_Z) →L[ℂ] ℂ := LinearMap.mkContinuous
    (I_Z.liftQ (evCLM k).toLinearMap (iInf_le _ k)) 1 fun q ↦ by
      rw [one_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨f, rfl, hf_norm⟩ := Submodule.Quotient.norm_mk_lt q hε
      exact (BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨z k, hz k⟩).trans hf_norm.le
  have hevQ_mk (k : ℕ) (f : A) : evQ k (Submodule.Quotient.mk f) = f.1 ⟨z k, hz k⟩ := rfl
  let S_clm : lp (fun _ : ℕ ↦ ℂ) ∞ →L[ℂ] A ⧸ I_Z :=
    ContinuousLinearMap.ofSeqClosedGraph (g := S) fun u w q hu hSu ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective I_Z q
      change Submodule.Quotient.mk g = Submodule.Quotient.mk (liftFn w)
      rw [Submodule.Quotient.eq, hIZ_mem]; intro k
      have h1 : Tendsto (fun n ↦ evQ k (S (u n))) atTop (𝓝 (g.1 ⟨z k, hz k⟩)) := by
        simpa only [Function.comp_def, hevQ_mk k g] using ((evQ k).continuous.tendsto _).comp hSu
      have h2 : Tendsto (fun n ↦ evQ k (S (u n))) atTop (𝓝 (w k)) := by
        have heq : (fun n ↦ evQ k (S (u n))) = fun n ↦ u n k := funext fun n ↦ hliftFn (u n) k
        rw [heq]; exact ((lp.lipschitzWith_one_eval ∞ k).continuous.tendsto w).comp hu
      change g.1 ⟨z k, hz k⟩ - (liftFn w).1 ⟨z k, hz k⟩ = 0
      rw [tendsto_nhds_unique h1 h2, hliftFn w k, sub_self]
  refine ⟨‖S_clm‖ + 1, by positivity, fun k ↦ ?_⟩
  let ek : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.single ∞ k (1 : ℂ)
  have hek_norm : ‖ek‖ = 1 := by simp [ek, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]
  have hSk_lt : ‖S_clm ek‖ < ‖S_clm‖ + 1 := by
    have hle := S_clm.le_opNorm ek; rw [hek_norm, mul_one] at hle; linarith
  obtain ⟨fk, hfk_mk, hfk_norm⟩ := Submodule.Quotient.norm_mk_lt (S_clm ek) (sub_pos.mpr hSk_lt)
  have hfk_val : ∀ j : ℕ, fk.1 ⟨z j, hz j⟩ = ek j := fun j ↦ by
    have h := congrArg (evQ j) hfk_mk; rw [hevQ_mk j fk] at h; exact h.trans (hliftFn ek j)
  exact ⟨fk, by linarith, by simpa [ek, lp.single_apply] using hfk_val k,
    fun j hj ↦ by simpa [ek, lp.single_apply, hj] using hfk_val j⟩

/-- **Carleson's $H^\infty(\mathbb{D})$ interpolation theorem** (`HInftyBanachAlg` form):
$z : \mathbb{N} \to B(0, 1)$ interpolates every bounded sequence in $\mathbb{C}$ by some
$f \in H^\infty_b(B(0, 1))$ if and only if $z$ is uniformly separated. -/
theorem carleson_hInfty_interpolation_iff {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    (∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ k : ℕ, ‖w k‖ ≤ B) →
      ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1), ∀ k : ℕ, f.1 ⟨z k, hz k⟩ = w k) ↔
    IsUniformlySeparatedSeq z := by
  refine ⟨fun hinterp ↦ ?_, fun hsep w ⟨B, hB⟩ ↦ ?_⟩
  · have hinj : Function.Injective z := fun i j hij ↦ by
      by_contra hne
      obtain ⟨f, hf⟩ := hinterp (fun k ↦ if k = i then 1 else 0) ⟨1, fun _ ↦ by split_ifs <;> simp⟩
      have h1 : f.1 ⟨z i, hz i⟩ = 1 := by simpa using hf i
      have h0 : f.1 ⟨z j, hz j⟩ = 0 := by simpa [Ne.symm hne] using hf j
      exact one_ne_zero (h1.symm.trans ((congrArg f.1 (Subtype.ext hij)).trans h0))
    obtain ⟨M, hM, hbasis⟩ := exists_uniform_basis_of_hInfty_interp hz hinterp
    refine ⟨hz, M⁻¹, inv_pos.mpr hM, fun k ↦ ?_⟩
    obtain ⟨fk, hfk_norm, hfk_one, hfk_zero⟩ := hbasis k; set g₀ : ℂ → ℂ := bcfZeroExtend fk.1
    have hfac : ∀ F : Finset {j : ℕ // j ≠ k}, ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, g₀ ζ = (∏ j ∈ F, ((ζ - z j.1) / (1 - starRingEnd ℂ (z j.1) * ζ))) *
          q ζ) ∧ (∀ ζ ∈ ball (0 : ℂ) 1, ‖q ζ‖ ≤ M) := fun F ↦ by
      classical induction F using Finset.induction_on with
      | empty => exact ⟨g₀, fk.2, fun _ _ ↦ by simp,
          fun ζ _ ↦ (norm_bcfZeroExtend_le_norm fk ζ).trans hfk_norm⟩
      | insert i F hiF ih =>
        obtain ⟨q, hq_diff, hq_eq, hq_le⟩ := ih
        have hgi0 : g₀ (z i.1) = 0 := by
          dsimp [g₀]; rw [bcfZeroExtend_of_mem fk.1 (hz i.1)]; exact hfk_zero i.1 i.2
        have hprod_ne : (∏ j ∈ F, ((z i.1 - z j.1) / (1 - starRingEnd ℂ (z j.1) * z i.1))) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j hjF ↦ div_ne_zero ?_
            (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz i.1) (hz j.1))
          exact sub_ne_zero.mpr fun hzeq ↦ hiF (Subtype.ext (hinj hzeq.symm) ▸ hjF)
        have hqi0 : q (z i.1) = 0 :=
          (mul_eq_zero.mp (hgi0 ▸ hq_eq (z i.1) (hz i.1)).symm).resolve_left hprod_ne
        obtain ⟨q', hq'_diff, hq'_eq, hq'_le⟩ := exists_div_mobius hM.le hq_diff hq_le (hz i.1) hqi0
        exact ⟨q', hq'_diff, fun ζ hζ ↦ by
          rw [hq_eq ζ hζ, hq'_eq ζ hζ, Finset.prod_insert hiF]; ring, hq'_le⟩
    refine multipliable_and_le_tprod_of_forall_finset (inv_pos.mpr hM)
      (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hz j.1)) (mem_ball_zero_iff.mp (hz k))).le) fun F ↦ ?_
    obtain ⟨q, _, hq_eq, hq_le⟩ := hfac F
    have hgk1 : ‖g₀ (z k)‖ = 1 := by
      dsimp [g₀]; rw [bcfZeroExtend_of_mem fk.1 (hz k), hfk_one, norm_one]
    have hprod_eq : ∏ j ∈ F, ‖(z k - z j.1) / (1 - starRingEnd ℂ (z j.1) * z k)‖ =
        ∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_div, ← TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, pseudoHyperbolicExpr_symm]
    rw [inv_le_iff_one_le_mul₀ hM]
    calc (1 : ℝ) = ‖g₀ (z k)‖ := hgk1.symm
      _ = (∏ j ∈ F, ‖(z k - z j.1) / (1 - starRingEnd ℂ (z j.1) * z k)‖) * ‖q (z k)‖ := by
        rw [hq_eq (z k) (hz k), norm_mul, norm_prod]
      _ ≤ (∏ j ∈ F, TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) * M := by
        rw [hprod_eq]; exact mul_le_mul_of_nonneg_left (hq_le (z k) (hz k))
          (Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
  · rcases isUniformlySeparatedSeq_iff.mp hsep with ⟨_, δ, hδ, hprod⟩
    obtain ⟨f, hf, -⟩ := exists_hInfty_apply_eq_of_isUniformlySeparatedSeq hδ (le_max_right B 0) hz
      hprod fun k ↦ (hB k).trans (le_max_left B 0)
    exact ⟨f, hf⟩

/-- Unbundled `IsBoundedHolomorphicOn` form of Carleson's $H^\infty(\mathbb{D})$ interpolation. -/
theorem carleson_isBoundedHolomorphicOn_interpolation_iff {z : ℕ → ℂ} (hz : ∀ k, z k ∈ ball 0 1) :
    (∀ w : ℕ → ℂ, (∃ B : ℝ, ∀ k : ℕ, ‖w k‖ ≤ B) →
      ∃ f : ℂ → ℂ, IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f ∧ ∀ k : ℕ, f (z k) = w k) ↔
    IsUniformlySeparatedSeq z := by
  rw [← carleson_hInfty_interpolation_iff hz]; refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨f, hf, hfw⟩ := h w hw
    exact ⟨toHInftyBanachAlg hf, fun k ↦ by rw [coe_toHInftyBanachAlg_apply, hfw k]⟩
  · obtain ⟨f, hfw⟩ := h w hw; exact ⟨bcfZeroExtend f.1, isBoundedHolomorphicOn_bcfZeroExtend f,
      fun k ↦ by rw [bcfZeroExtend_of_mem f.1 (hz k), hfw k]⟩

end CarlesonInterpolation

/-! ### Section 2A: Algebraic & Topological Laws of `signedPow` -/

section SignedPow

/-- For $\alpha \ne 0$, $\alpha^{\langle s \rangle} = \|\alpha\|^{s - 1} \overline{\alpha}$. -/
theorem signedPow_eq_norm_rpow_sub_one_mul_conj {α : ℂ} (hα : α ≠ 0) (s : ℝ) :
    signedPow α s = ((‖α‖ ^ (s - 1) : ℝ) : ℂ) * starRingEnd ℂ α := by
  rw [signedPow_def, ite_eq_right_iff.mpr (absurd · hα),
    Real.rpow_sub_one (norm_pos_iff.mpr hα).ne', ofReal_div]; ring

/-- On nonnegative reals $x \ge 0$ with $s > 0$, `signedPow (x : ℂ) s = x ^ s`. -/
theorem signedPow_ofReal_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    signedPow (x : ℂ) s = ((x ^ s : ℝ) : ℂ) := by
  rcases hx.eq_or_lt with rfl | hx_pos; · simp [Real.zero_rpow hs.ne']
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx_pos.ne'
  rw [signedPow_def, ite_eq_right_iff.mpr (absurd · hx_ne), Complex.norm_of_nonneg hx_pos.le,
    conj_ofReal, div_self hx_ne, mul_one]

@[simp] theorem signedPow_eq_zero_iff {s : ℝ} (hs : 0 < s) {α : ℂ} : signedPow α s = 0 ↔ α = 0 := by
  rw [← norm_eq_zero, norm_signedPow hs, Real.rpow_eq_zero (norm_nonneg α) hs.ne', norm_eq_zero]

/-- For every $s > 0$, $\alpha \mapsto \alpha^{\langle s \rangle}$ is continuous on $\mathbb{C}$. -/
theorem continuous_signedPow {s : ℝ} (hs : 0 < s) : Continuous (fun α : ℂ ↦ signedPow α s) := by
  rw [continuous_iff_continuousAt]; intro α₀; by_cases hα₀ : α₀ = 0
  · subst hα₀; rw [ContinuousAt, signedPow_zero, tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero, norm_signedPow hs]
    have hn0 : Tendsto (fun α : ℂ ↦ ‖α‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : ℂ)
    simpa [Function.comp_def, Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto 0).comp hn0
  · have heq : (fun α : ℂ ↦ signedPow α s) =ᶠ[𝓝 α₀]
        fun α : ℂ ↦ ((‖α‖ ^ (s - 1) : ℝ) : ℂ) * starRingEnd ℂ α := by
      filter_upwards [isOpen_ne.mem_nhds hα₀] with α hα
      exact signedPow_eq_norm_rpow_sub_one_mul_conj hα s
    exact ContinuousAt.congr ((continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hα₀)))).mul
      continuous_star.continuousAt) heq.symm

/-- Self-pairing identity $\alpha^{\langle s \rangle} \alpha = \|\alpha\|^{s + 1}$ for $s > 0$. -/
theorem signedPow_mul_self {s : ℝ} (hs : 0 < s) (α : ℂ) :
    signedPow α s * α = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) := by
  by_cases hα : α = 0; · simp [hα, Real.zero_rpow (by linarith : s + 1 ≠ 0)]
  rw [signedPow_eq_norm_rpow_sub_one_mul_conj hα, mul_assoc, conj_mul', ← ofReal_pow, ← ofReal_mul,
    ← Real.rpow_natCast ‖α‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hα)]; congr 2; push_cast; ring

/-- Commuted self-pairing identity $\alpha \alpha^{\langle s \rangle} = \|\alpha\|^{s + 1}$. -/
theorem mul_signedPow_self {s : ℝ} (hs : 0 < s) (α : ℂ) :
    α * signedPow α s = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) := by rw [mul_comm, signedPow_mul_self hs]

/-- Multiplicativity $(\alpha \beta)^{\langle s \rangle} = \alpha^{\langle s \rangle}
\beta^{\langle s \rangle}$ for $s > 0$. -/
theorem signedPow_mul {s : ℝ} (hs : 0 < s) (α β : ℂ) :
    signedPow (α * β) s = signedPow α s * signedPow β s := by
  by_cases hα : α = 0; · simp [hα]
  by_cases hβ : β = 0; · simp [hβ]
  refine mul_right_cancel₀ (mul_ne_zero hα hβ) ?_
  calc signedPow (α * β) s * (α * β) = ((‖α * β‖ ^ (s + 1) : ℝ) : ℂ) := signedPow_mul_self hs _
    _ = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) * ((‖β‖ ^ (s + 1) : ℝ) : ℂ) := by
        rw [norm_mul, Real.mul_rpow (norm_nonneg α) (norm_nonneg β), ofReal_mul]
    _ = (signedPow α s * α) * (signedPow β s * β) := by
        rw [signedPow_mul_self hs α, signedPow_mul_self hs β]
    _ = (signedPow α s * signedPow β s) * (α * β) := by ring

/-- Integer-power law $(\alpha^{\langle s \rangle})^n = (\alpha^n)^{\langle s \rangle}$. -/
theorem signedPow_pow {s : ℝ} (hs : 0 < s) (α : ℂ) (n : ℕ) :
    (signedPow α s) ^ n = signedPow (α ^ n) s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, signedPow_mul hs, ih]

/-- Reciprocal-exponent involution $(\alpha^{\langle s \rangle})^{\langle t \rangle} = \alpha$
whenever $s, t > 0$ and $s t = 1$. -/
theorem signedPow_signedPow_of_mul_eq_one {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s * t = 1)
    (α : ℂ) : signedPow (signedPow α s) t = α := by
  by_cases hα : α = 0; · simp [hα]
  refine mul_right_cancel₀ ((signedPow_eq_zero_iff hs).not.mpr hα) ?_
  calc signedPow (signedPow α s) t * signedPow α s
      = ((‖signedPow α s‖ ^ (t + 1) : ℝ) : ℂ) := signedPow_mul_self ht (signedPow α s)
    _ = ((‖α‖ ^ (s + 1) : ℝ) : ℂ) := by
        rw [norm_signedPow hs, ← Real.rpow_mul (norm_nonneg α),
          show s * (t + 1) = s * t + s by ring, hst, add_comm]
    _ = α * signedPow α s := (mul_signedPow_self hs α).symm

/-- Hölder-conjugate involution $(\alpha^{\langle p - 1 \rangle})^{\langle q - 1 \rangle} = \alpha$
for Hölder conjugate $1 < p, q < \infty$. -/
theorem signedPow_signedPow {p q : ℝ} (hpq : p.HolderConjugate q) (α : ℂ) :
    signedPow (signedPow α (p - 1)) (q - 1) = α :=
  signedPow_signedPow_of_mul_eq_one (sub_pos.mpr hpq.lt) (sub_pos.mpr hpq.symm.lt)
    (by linarith [hpq.sub_one_mul_conj]) α

end SignedPow

/-! ### Section 2B: Convexity, Reflexivity, Multipliers, and Duality of `LpAnalytic` -/

namespace LpAnalytic

private lemma toReal_ofReal_pos {p : ℝ} [Fact (1 ≤ p)] : 0 < (ENNReal.ofReal p).toReal := by
  rw [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))]
  exact zero_lt_one.trans_le Fact.out

section UniformConvexAndReflexive

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma memLp_count_and_norm_eq (hp : 1 < p) (f : LpAnalytic p) :
    ∃ ha : MeasureTheory.MemLp f.coeff (ENNReal.ofReal p) MeasureTheory.Measure.count,
      ‖ha.toLp f.coeff‖ = ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmeas : MeasureTheory.AEStronglyMeasurable f.coeff MeasureTheory.Measure.count :=
    (measurable_of_countable _).aestronglyMeasurable
  have hnn : 0 ≤ ∑' n : ℕ, ‖f.coeff n‖ ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have henorm : MeasureTheory.eLpNorm f.coeff (ENNReal.ofReal p) MeasureTheory.Measure.count =
      ENNReal.ofReal ((∑' n : ℕ, ‖f.coeff n‖ ^ p) ^ (1 / p)) := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp0.le, MeasureTheory.lintegral_count,
      ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]; congr 1
    calc ∑' n : ℕ, ‖f.coeff n‖ₑ ^ p
        = ∑' n : ℕ, ENNReal.ofReal (‖f.coeff n‖ ^ p) := tsum_congr fun _ ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      _ = ENNReal.ofReal (∑' n : ℕ, ‖f.coeff n‖ ^ p) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              f.summable_norm_coeff_rpow).symm
  refine ⟨by rw [MeasureTheory.memLp_iff, henorm]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [MeasureTheory.Lp.norm_toLp, henorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    ← f.norm_rpow_eq_tsum, one_div, Real.rpow_rpow_inv (norm_nonneg f) hp0.ne']

/-- For $1 < p < \infty$, $\ell^p_A$ is uniformly convex (via `MeasureTheory.Lp.uniformConvexSpace`
on $(\mathbb{N}, \mathrm{count})$). -/
theorem uniformConvexSpace (hp : 1 < p) : UniformConvexSpace (LpAnalytic p) := by
  have hUC := MeasureTheory.Lp.uniformConvexSpace (α := ℕ) (E := ℂ)
    (μ := MeasureTheory.Measure.count) (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
  refine ⟨fun ε hε ↦ ?_⟩; obtain ⟨δ, hδ, hball⟩ := @UniformConvexSpace.uniform_convex _ _ hUC ε hε
  refine ⟨δ, hδ, fun f hf g hg hfg ↦ ?_⟩
  obtain ⟨hfm, hfn⟩ := memLp_count_and_norm_eq hp f
  obtain ⟨hgm, hgn⟩ := memLp_count_and_norm_eq hp g
  obtain ⟨hsm, hsn⟩ := memLp_count_and_norm_eq hp (f - g)
  obtain ⟨ham, han⟩ := memLp_count_and_norm_eq hp (f + g)
  have hsub_eq : hfm.toLp f.coeff - hgm.toLp g.coeff = hsm.toLp (f - g).coeff :=
    (MeasureTheory.MemLp.toLp_sub hfm hgm).trans (MeasureTheory.MemLp.toLp_congr (hfm.sub hgm) hsm
      (Eventually.of_forall fun n ↦ (coeff_sub f g n).symm))
  have hadd_eq : hfm.toLp f.coeff + hgm.toLp g.coeff = ham.toLp (f + g).coeff :=
    (MeasureTheory.MemLp.toLp_add hfm hgm).trans (MeasureTheory.MemLp.toLp_congr (hfm.add hgm) ham
      (Eventually.of_forall fun n ↦ (coeff_add f g n).symm))
  rw [← han, ← hadd_eq]; exact hball (hfn.trans hf) (hgn.trans hg) (by rwa [hsub_eq, hsn])

/-- For $1 < p < \infty$, $\ell^p_A$ is strictly convex. -/
theorem strictConvexSpace (hp : 1 < p) : StrictConvexSpace ℝ (LpAnalytic p) :=
  let _ := uniformConvexSpace (p := p) hp; UniformConvexSpace.toStrictConvexSpace

/-- For $1 < p < \infty$, $\ell^p_A$ is reflexive: `inclusionInDoubleDual` is surjective. -/
theorem surjective_inclusionInDoubleDual (hp : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (LpAnalytic p)) :=
  let _ := uniformConvexSpace (p := p) hp
  TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end UniformConvexAndReflexive

section MonomialsEvalAndL1Mul

@[simp] theorem shiftPow_zero {p : ℝ} [Fact (1 ≤ p)] (f : LpAnalytic p) : shiftPow 0 f = f := by
  ext z; simp

theorem shiftPow_add {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f g : LpAnalytic p) :
    shiftPow k (f + g) = shiftPow k f + shiftPow k g := by ext z; simp [mul_add]

theorem shiftPow_smul {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (c : ℂ) (f : LpAnalytic p) :
    shiftPow k (c • f) = c • shiftPow k f := by ext z; simp [mul_left_comm]

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The monomial $c z^n \in \ell^p_A$ ($p \ge 1$, extended by zero outside $B(0, 1)$). -/
noncomputable def monomial (n : ℕ) (c : ℂ) : LpAnalytic p :=
  (coeffEquiv p).symm (lp.single (ENNReal.ofReal p) n c)

theorem monomial_def (n : ℕ) (c : ℂ) :
    monomial p n c = (coeffEquiv p).symm (lp.single (ENNReal.ofReal p) n c) := by rfl

@[simp, grind =] theorem monomial_coeff (n : ℕ) (c : ℂ) (k : ℕ) :
    (monomial p n c).coeff k = if k = n then c else 0 := by simp [monomial_def, Pi.single_apply]

@[simp, grind =] theorem monomial_apply_of_mem (n : ℕ) (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    monomial p n c z = c * z ^ n := by rw [← tsum_coeff_mul_pow _ hz]; simp

@[simp] theorem norm_monomial (n : ℕ) (c : ℂ) : ‖monomial p n c‖ = ‖c‖ := by
  rw [monomial_def, LinearIsometryEquiv.norm_map,
    lp.norm_single (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le Fact.out))]

/-- The constant function $z \mapsto c$ on $B(0, 1)$ in $\ell^p_A$ ($p \ge 1$). -/
noncomputable def const (c : ℂ) : LpAnalytic p := monomial p 0 c

theorem const_def (c : ℂ) : const p c = monomial p 0 c := by rfl

@[simp, grind =] theorem const_coeff (c : ℂ) (k : ℕ) :
    (const p c).coeff k = if k = 0 then c else 0 := monomial_coeff p 0 c k

@[simp, grind =] theorem const_apply_of_mem (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    const p c z = c := by simp [const_def, hz]

@[simp] theorem norm_const (c : ℂ) : ‖const p c‖ = ‖c‖ := norm_monomial p 0 c

/-- Continuous linear functional of point evaluation $f \mapsto f(w)$ on $\ell^p_A$ ($p \ge 1$). -/
noncomputable def evalCLM (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : StrongDual ℂ (LpAnalytic p) :=
  LinearMap.mkContinuous
    { toFun := fun f : LpAnalytic p ↦ f w, map_add' := fun f g ↦ add_apply f g w
      map_smul' := fun c f ↦ smul_apply c f w }
    (1 - ‖w‖)⁻¹ fun f ↦ by
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hdom : ∀ n : ℕ, ‖f.coeff n * w ^ n‖ ≤ ‖f‖ * ‖w‖ ^ n := fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (f.norm_coeff_le_norm n) (pow_nonneg (norm_nonneg w) n)
      have hgeom := (summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left ‖f‖
      have hsum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
      change ‖f w‖ ≤ (1 - ‖w‖)⁻¹ * ‖f‖; rw [← f.tsum_coeff_mul_pow hw, mul_comm]
      exact (norm_tsum_le_tsum_norm hsum).trans <| (hsum.tsum_le_tsum hdom hgeom).trans_eq <| by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw_lt]

theorem evalCLM_def (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (f : LpAnalytic p) :
    evalCLM p w hw f = f w := by rfl

@[simp, grind =] theorem evalCLM_apply (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (f : LpAnalytic p) :
    evalCLM p w hw f = f w := by rfl

private lemma exists_l1Mul_tsum (φ : LpAnalytic 1) (f : LpAnalytic p) :
    ∃ g : LpAnalytic p, (∀ z : ℂ, g z = φ z * f z) ∧ ‖g‖ ≤ ‖φ‖ * ‖f‖ := by
  have h1 : Summable (fun j : ℕ ↦ ‖φ.coeff j‖) := by simpa using φ.summable_norm_coeff_rpow
  have hsum_norm : Summable (fun j : ℕ ↦ ‖φ.coeff j • shiftPow j f‖) :=
    (h1.mul_right ‖f‖).congr fun j ↦ by rw [norm_smul, norm_shiftPow]
  have hsum : Summable (fun j : ℕ ↦ φ.coeff j • shiftPow j f) := hsum_norm.of_norm
  let g : LpAnalytic p := ∑' j : ℕ, φ.coeff j • shiftPow j f
  refine ⟨g, fun z ↦ ?_, ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · have hev := (evalCLM p z hz).map_tsum hsum
      simp only [evalCLM_apply, smul_apply, shiftPow_apply] at hev
      dsimp [g]; rw [hev, ← φ.tsum_coeff_mul_pow hz, ← tsum_mul_right]
      exact tsum_congr fun _ ↦ by ring
    · rw [g.eq_zero_of_notMem hz, φ.eq_zero_of_notMem hz, zero_mul]
  · calc ‖g‖ ≤ ∑' j : ℕ, ‖φ.coeff j • shiftPow j f‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = (∑' j : ℕ, ‖φ.coeff j‖) * ‖f‖ := by simp_rw [norm_smul, norm_shiftPow, tsum_mul_right]
      _ = ‖φ‖ * ‖f‖ := by
          have hφ := φ.norm_rpow_eq_tsum; simp only [Real.rpow_one] at hφ; rw [hφ]

/-- Pointwise multiplication $(z \mapsto \varphi(z) f(z))$ of $\varphi \in \ell^1_A$ on
$f \in \ell^p_A$ ($p \ge 1$). -/
noncomputable def l1Mul (φ : LpAnalytic 1) (f : LpAnalytic p) : LpAnalytic p :=
  { toFun := fun z ↦ φ z * f z
    differentiableOn' := φ.differentiableOn.mul f.differentiableOn
    memℓp_maclaurinCoeff' := by
      obtain ⟨g, hg_eq, -⟩ := exists_l1Mul_tsum p φ f
      rw [show (fun z : ℂ ↦ φ z * f z) = g.toFun from funext fun z ↦ (hg_eq z).symm]
      exact g.memℓp_maclaurinCoeff'
    eq_zero_of_notMem' := fun z hz ↦ by rw [φ.eq_zero_of_notMem hz, zero_mul] }

theorem l1Mul_def (φ : LpAnalytic 1) (f : LpAnalytic p) (z : ℂ) :
    l1Mul p φ f z = φ z * f z := by rfl

@[simp, grind =] theorem l1Mul_apply (φ : LpAnalytic 1) (f : LpAnalytic p) (z : ℂ) :
    l1Mul p φ f z = φ z * f z := by rfl

/-- Norm inequality $\|\varphi f\|_p \le \|\varphi\|_1 \|f\|_p$ for $\varphi \in \ell^1_A$ and
$f \in \ell^p_A$ ($p \ge 1$). -/
theorem norm_l1Mul_le (φ : LpAnalytic 1) (f : LpAnalytic p) : ‖l1Mul p φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  obtain ⟨g, hg_eq, hgn⟩ := exists_l1Mul_tsum p φ f
  rwa [show l1Mul p φ f = g from ext fun z ↦ (hg_eq z).symm]

theorem l1Mul_add_left (φ₁ φ₂ : LpAnalytic 1) (f : LpAnalytic p) :
    l1Mul p (φ₁ + φ₂) f = l1Mul p φ₁ f + l1Mul p φ₂ f := by ext z; simp [add_mul]

theorem l1Mul_add_right (φ : LpAnalytic 1) (f₁ f₂ : LpAnalytic p) :
    l1Mul p φ (f₁ + f₂) = l1Mul p φ f₁ + l1Mul p φ f₂ := by ext z; simp [mul_add]

theorem l1Mul_smul_left (c : ℂ) (φ : LpAnalytic 1) (f : LpAnalytic p) :
    l1Mul p (c • φ) f = c • l1Mul p φ f := by ext z; simp [mul_assoc]

theorem l1Mul_smul_right (c : ℂ) (φ : LpAnalytic 1) (f : LpAnalytic p) :
    l1Mul p φ (c • f) = c • l1Mul p φ f := by ext z; simp [mul_left_comm]

end MonomialsEvalAndL1Mul

section PairingAndEvalKernel

variable {p q : ℝ}

/-- Symmetry $\langle f, g \rangle = \langle g, f \rangle$ of the coefficient pairing. -/
theorem pairing_comm (f : LpAnalytic p) (g : LpAnalytic q) : pairing f g = pairing g f := by
  simp_rw [pairing_def]; exact tsum_congr fun k ↦ mul_comm (f.coeff k) (g.coeff k)

@[simp] theorem pairing_zero_left (g : LpAnalytic q) :
    pairing (0 : LpAnalytic p) g = 0 := by simp [pairing_def]
@[simp] theorem pairing_zero_right (f : LpAnalytic p) :
    pairing f (0 : LpAnalytic q) = 0 := by simp [pairing_def]
theorem pairing_smul_left (c : ℂ) (f : LpAnalytic p) (g : LpAnalytic q) :
    pairing (c • f) g = c * pairing f g := by
  simp_rw [pairing_def, coeff_smul, mul_assoc, tsum_mul_left]
theorem pairing_smul_right (c : ℂ) (f : LpAnalytic p) (g : LpAnalytic q) :
    pairing f (c • g) = c * pairing f g := by rw [pairing_comm, pairing_smul_left, pairing_comm]
@[simp] theorem pairing_neg_left (f : LpAnalytic p) (g : LpAnalytic q) :
    pairing (-f) g = -pairing f g := by simp_rw [pairing_def, coeff_neg, neg_mul, tsum_neg]
@[simp] theorem pairing_neg_right (f : LpAnalytic p) (g : LpAnalytic q) :
    pairing f (-g) = -pairing f g := by simp_rw [pairing_def, coeff_neg, mul_neg, tsum_neg]
@[simp] theorem pairing_monomial_left [Fact (1 ≤ p)] (n : ℕ) (c : ℂ) (g : LpAnalytic q) :
    pairing (monomial p n c) g = c * g.coeff n := by simp [pairing_def]
@[simp] theorem pairing_monomial_right [Fact (1 ≤ q)] (f : LpAnalytic p) (n : ℕ) (c : ℂ) :
    pairing f (monomial q n c) = f.coeff n * c := by simp [pairing_def]

/-- Summability of $\sum_{k=0}^\infty f_k g_k$ for Hölder conjugate $1 < p, q < \infty$. -/
theorem summable_coeff_mul (hpq : p.HolderConjugate q) (f : LpAnalytic p) (g : LpAnalytic q) :
    Summable (fun k : ℕ ↦ f.coeff k * g.coeff k) := by
  have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
    rwa [ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
  exact ((lp.summable_mul hpq' f.toLp g.toLp).congr fun k ↦ by
    rw [toLp_apply, toLp_apply, ← norm_mul]).of_norm

/-- Hölder's inequality $\|\langle f, g \rangle\| \le \|f\|_p \|g\|_q$. -/
theorem norm_pairing_le (hpq : p.HolderConjugate q) (f : LpAnalytic p) (g : LpAnalytic q) :
    ‖pairing f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hpq' : (ENNReal.ofReal p).toReal.HolderConjugate (ENNReal.ofReal q).toReal := by
    rwa [ENNReal.toReal_ofReal hpq.pos.le, ENNReal.toReal_ofReal hpq.symm.pos.le]
  have hnorm : Summable (fun k : ℕ ↦ ‖f.coeff k * g.coeff k‖) :=
    (lp.summable_mul hpq' f.toLp g.toLp).congr fun k ↦ by rw [toLp_apply, toLp_apply, ← norm_mul]
  rw [pairing_def]; refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  rw [show (∑' k : ℕ, ‖f.coeff k * g.coeff k‖) = ∑' k : ℕ, ‖(f.toLp : ℕ → ℂ) k‖ *
    ‖(g.toLp : ℕ → ℂ) k‖ from tsum_congr fun k ↦ by rw [toLp_apply, toLp_apply, norm_mul],
    norm_def, norm_def]
  exact lp.tsum_mul_le_mul_norm' hpq' f.toLp g.toLp

theorem pairing_add_left (hpq : p.HolderConjugate q) (f₁ f₂ : LpAnalytic p) (g : LpAnalytic q) :
    pairing (f₁ + f₂) g = pairing f₁ g + pairing f₂ g := by
  simp_rw [pairing_def, coeff_add, add_mul]
  exact (summable_coeff_mul hpq f₁ g).tsum_add (summable_coeff_mul hpq f₂ g)

theorem pairing_add_right (hpq : p.HolderConjugate q) (f : LpAnalytic p) (g₁ g₂ : LpAnalytic q) :
    pairing f (g₁ + g₂) = pairing f g₁ + pairing f g₂ := by
  rw [pairing_comm, pairing_add_left hpq.symm, pairing_comm g₁, pairing_comm g₂]

theorem pairing_sub_left (hpq : p.HolderConjugate q) (f₁ f₂ : LpAnalytic p) (g : LpAnalytic q) :
    pairing (f₁ - f₂) g = pairing f₁ g - pairing f₂ g := by
  rw [sub_eq_add_neg, pairing_add_left hpq, pairing_neg_left, ← sub_eq_add_neg]

theorem pairing_sub_right (hpq : p.HolderConjugate q) (f : LpAnalytic p) (g₁ g₂ : LpAnalytic q) :
    pairing f (g₁ - g₂) = pairing f g₁ - pairing f g₂ := by
  rw [sub_eq_add_neg, pairing_add_right hpq, pairing_neg_right, ← sub_eq_add_neg]

private lemma norm_pow_rpow_eq (w : ℂ) (q : ℝ) (k : ℕ) : ‖w ^ k‖ ^ q = (‖w‖ ^ q) ^ k := by
  rw [norm_pow, ← Real.rpow_natCast ‖w‖ k, ← Real.rpow_mul (norm_nonneg w), mul_comm,
    Real.rpow_mul (norm_nonneg w), Real.rpow_natCast]

/-- Closed-form evaluation $\Lambda_w(z) = (1 - w z)^{-1}$ for $w, z \in B(0, 1)$. -/
@[simp, grind =] theorem evalKernel_apply (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : evalKernel q w hw z = (1 - w * z)⁻¹ := by
  have hwz : ‖w * z‖ < 1 := by
    rw [norm_mul]; calc ‖w‖ * ‖z‖
        ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg w)
      _ < 1 := by linarith [mem_ball_zero_iff.mp hw]
  rw [← (evalKernel q w hw).tsum_coeff_mul_pow hz]; simp_rw [evalKernel_coeff, ← mul_pow]
  exact tsum_geometric_of_norm_lt_one hwz

/-- Exact norm formula $\|\Lambda_w\|_q = \frac{1}{(1 - \|w\|^q)^{1/q}}$ ($q \ge 1$). -/
theorem norm_evalKernel (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖evalKernel q w hw‖ = 1 / (1 - ‖w‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hwq_lt : ‖w‖ ^ q < 1 := Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw) hq0
  have hpow : ‖evalKernel q w hw‖ ^ q = (1 - ‖w‖ ^ q)⁻¹ := by
    rw [norm_rpow_eq_tsum, ← tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg w) q) hwq_lt]
    exact tsum_congr fun k ↦ by rw [evalKernel_coeff, norm_pow_rpow_eq]
  calc ‖evalKernel q w hw‖
      = (‖evalKernel q w hw‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
    _ = ((1 - ‖w‖ ^ q)⁻¹) ^ q⁻¹ := by rw [hpow]
    _ = 1 / (1 - ‖w‖ ^ q) ^ (1 / q) := by
        rw [Real.inv_rpow (sub_pos.mpr hwq_lt).le, ← one_div, ← one_div]

/-- For every $w \in B(0, 1)$, $\Lambda_w \in \ell^q_A$ is nonzero. -/
theorem evalKernel_ne_zero (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    evalKernel q w hw ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun f : LpAnalytic q ↦ f.coeff 0) h
  rw [evalKernel_coeff, pow_zero, coeff_zero_fn] at h0; exact one_ne_zero h0

end PairingAndEvalKernel

section DualEquivAndSignedPow

private lemma ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.pos.le) (inv_nonneg.mpr hpq.symm.pos.le),
    hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩

private noncomputable def strongDualCongr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃ₗᵢ[ℂ] F) : StrongDual ℂ F ≃ₗᵢ[ℂ] StrongDual ℂ E :=
  { toFun := fun φ ↦ φ.comp e.toLinearIsometry.toContinuousLinearMap
    invFun := fun ψ ↦ ψ.comp e.symm.toLinearIsometry.toContinuousLinearMap
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
    norm_map' := fun φ ↦ le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ by
        simpa [e.norm_map] using φ.le_opNorm (e x))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        simpa using (φ.comp e.toLinearIsometry.toContinuousLinearMap).le_opNorm (e.symm y)) }

variable {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Canonical linear isometric identification $\ell^q_A \simeq_{\mathbb{C}} (\ell^p_A)^*$. -/
noncomputable def dualEquiv (hpq : p.HolderConjugate q) :
    LpAnalytic q ≃ₗᵢ[ℂ] StrongDual ℂ (LpAnalytic p) :=
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq.symm
  (coeffEquiv q).trans <|
    (lp.dualEquiv ℂ ℕ (ENNReal.ofReal q) (ENNReal.ofReal p) ENNReal.ofReal_ne_top).trans
      (strongDualCongr (coeffEquiv p))

@[simp, grind =] theorem dualEquiv_apply (hpq : p.HolderConjugate q)
    (g : LpAnalytic q) (f : LpAnalytic p) : dualEquiv hpq g f = pairing f g := by
  let _ : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq.symm
  dsimp [dualEquiv, strongDualCongr]
  simp only [coeffEquiv_apply, lp.dualEquiv_apply, toLp_apply, pairing_comm f g, pairing_def]

@[simp, grind =] theorem dualEquiv_symm_coeff (hpq : p.HolderConjugate q)
    (L : StrongDual ℂ (LpAnalytic p)) (n : ℕ) :
    ((dualEquiv hpq).symm L).coeff n = L (monomial p n 1) := by
  have h := congrArg (fun φ : StrongDual ℂ (LpAnalytic p) ↦ φ (monomial p n 1))
    ((dualEquiv hpq).apply_symm_apply L)
  rwa [dualEquiv_apply, pairing_monomial_left, one_mul] at h

/-- Under `dualEquiv hpq`, $\Lambda_w \in \ell^q_A$ represents `evalCLM p w hw` on $\ell^p_A$. -/
@[simp] theorem dualEquiv_evalKernel (hpq : p.HolderConjugate q) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    dualEquiv hpq (evalKernel q w hw) = evalCLM p w hw := by ext f; simp

/-- Exact operator norm $\|\mathrm{eval}_w\|_{(\ell^p_A)^*} = \frac{1}{(1 - \|w\|^q)^{1/q}}$. -/
theorem norm_evalCLM (hpq : p.HolderConjugate q) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖evalCLM p w hw‖ = 1 / (1 - ‖w‖ ^ q) ^ (1 / q) := by
  rw [← dualEquiv_evalKernel hpq w hw, LinearIsometryEquiv.norm_map, norm_evalKernel]

/-- Coefficientwise signed power $f^{\langle p - 1 \rangle}(z) := \sum_{k=0}^\infty
f_k^{\langle p - 1 \rangle} z^k \in \ell^q_A$ for $f \in \ell^p_A$. -/
noncomputable def dualSignedPow (hpq : p.HolderConjugate q) (f : LpAnalytic p) : LpAnalytic q := by
  let b : ℕ → ℂ := fun k ↦ signedPow (f.coeff k) (p - 1)
  have hb_sum : Summable (fun k : ℕ ↦ ‖b k‖ ^ q) :=
    f.summable_norm_coeff_rpow.congr fun k ↦ by
      dsimp [b]; rw [norm_signedPow (sub_pos.mpr hpq.lt), ← Real.rpow_mul (norm_nonneg _),
        hpq.sub_one_mul_conj]
  have hb_mem : Memℓp b (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff (toReal_ofReal_pos (p := q)), ENNReal.toReal_ofReal hpq.symm.pos.le]
    exact hb_sum
  exact (coeffEquiv q).symm ⟨b, hb_mem⟩

theorem dualSignedPow_def (hpq : p.HolderConjugate q) (f : LpAnalytic p) (k : ℕ) :
    (f.dualSignedPow hpq).coeff k = signedPow (f.coeff k) (p - 1) := by simp [dualSignedPow]
@[simp, grind =] theorem dualSignedPow_coeff (hpq : p.HolderConjugate q) (f : LpAnalytic p)
    (k : ℕ) : (f.dualSignedPow hpq).coeff k = signedPow (f.coeff k) (p - 1) :=
  dualSignedPow_def hpq f k

theorem dualSignedPow_apply_of_mem (hpq : p.HolderConjugate q) (f : LpAnalytic p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    f.dualSignedPow hpq z = ∑' k : ℕ, signedPow (f.coeff k) (p - 1) * z ^ k := by
  rw [← (f.dualSignedPow hpq).tsum_coeff_mul_pow hz]; simp_rw [dualSignedPow_coeff]

@[simp] theorem dualSignedPow_zero (hpq : p.HolderConjugate q) :
    (0 : LpAnalytic p).dualSignedPow hpq = 0 := ext_coeff fun _ ↦ by simp
theorem dualSignedPow_smul (hpq : p.HolderConjugate q) (c : ℂ) (f : LpAnalytic p) :
    (c • f).dualSignedPow hpq = signedPow c (p - 1) • f.dualSignedPow hpq :=
  ext_coeff fun _ ↦ by simp [signedPow_mul (sub_pos.mpr hpq.lt)]

/-- Norm identity $\|f^{\langle p - 1 \rangle}\|_q = \|f\|_p^{p - 1}$. -/
@[simp] theorem norm_dualSignedPow (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    ‖f.dualSignedPow hpq‖ = ‖f‖ ^ (p - 1) := by
  rw [← Real.rpow_left_inj (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg f) _) hpq.symm.ne_zero,
    norm_rpow_eq_tsum, ← Real.rpow_mul (norm_nonneg f), hpq.sub_one_mul_conj, norm_rpow_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [dualSignedPow_coeff, norm_signedPow (sub_pos.mpr hpq.lt),
    ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]

/-- Norming-functional identity $\langle f, f^{\langle p - 1 \rangle} \rangle = \|f\|_p^p$. -/
theorem pairing_self_dualSignedPow (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    pairing f (f.dualSignedPow hpq) = ((‖f‖ ^ p : ℝ) : ℂ) := by
  rw [pairing_def, norm_rpow_eq_tsum, ofReal_tsum]
  exact tsum_congr fun _ ↦ by
    rw [dualSignedPow_coeff, mul_signedPow_self (sub_pos.mpr hpq.lt), sub_add_cancel]

/-- Commuted norming-functional identity $\langle f^{\langle p - 1 \rangle}, f \rangle =
\|f\|_p^p$. -/
theorem pairing_dualSignedPow_self (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    pairing (f.dualSignedPow hpq) f = ((‖f‖ ^ p : ℝ) : ℂ) := by
  rw [pairing_comm, pairing_self_dualSignedPow]

/-- Involution $(f^{\langle p - 1 \rangle})^{\langle q - 1 \rangle} = f$. -/
@[simp] theorem dualSignedPow_dualSignedPow (hpq : p.HolderConjugate q) (f : LpAnalytic p) :
    (f.dualSignedPow hpq).dualSignedPow hpq.symm = f :=
  ext_coeff fun _ ↦ by simp [signedPow_signedPow hpq]
@[simp] theorem dualSignedPow_eq_zero_iff (hpq : p.HolderConjugate q) {f : LpAnalytic p} :
    f.dualSignedPow hpq = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← dualSignedPow_dualSignedPow hpq f, h, dualSignedPow_zero], fun h ↦ by simp [h]⟩

end DualEquivAndSignedPow
end LpAnalytic
end Papers.arxiv_2210_05823
end
