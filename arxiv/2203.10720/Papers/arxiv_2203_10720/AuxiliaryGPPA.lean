module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.JointResolvent
public import PaperLib.Optimization.QuasiFejer.QuasiFejer
public import Papers.arxiv_2203_10720.KrasnoselskiiMann
public import Papers.arxiv_2203_10720.MetricalSubregularity
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Generalized Proximal Point Algorithms — Iteration Scheme and Auxiliary Convergence Results

This module formalizes the generalized proximal point algorithm (GPPA) iteration scheme and the
auxiliary local-linear, asymptotic-regularity, and weak-convergence results of Section 5.1 of Hui
Ouyang, *Linear Convergence of Generalized Proximal Point Algorithms for Monotone Inclusion
Problems* (`arXiv:2203.10720v2`), under standard Lean axioms:

- **Generalized proximal point iteration and companion step quantities** (`gppaIter`,
  `gppaExactStep`, `gppaPerturbError`), specializing the inexact non-stationary
  Krasnosel'skiĭ–Mann scheme to the resolvent family $T_k = J_{c_k A}$ of a maximally monotone
  operator $A$, together with exact Fejér monotonicity (`isFejerMonotone_gppaIter_of_exact`) and
  inexact anchor-distance convergence (`exists_tendsto_norm_gppaIter_sub`).
- **Local and tail $R$-linear convergence of exact proximal and relaxed proximal point methods**
  under metric subregularity of $A$ at $\bar{x} \in \mathrm{zer}\, A$ for $0 \in A\bar{x}$,
  establishing both the sharper $(1 + c_k^2 / \kappa^2)^{-1/2}$ distance contraction for the exact
  proximal point algorithm ($\lambda_k \equiv 1$) and the $\rho_k$ distance contraction and
  $R$-linear convergence for exact GPPA ($\lambda_k \in [0, 2]$) when $x_k \to \bar{x}$.
- **Asymptotic resolvent-residual and step-difference $\ell^2$-summability** under summable step
  errors $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, together with strong vanishing of the scaled
  Yosida-type residual $c_k^{-1}(x_k - J_{c_k A} x_k) \to 0$ when $\inf_{k \in \mathbb{N}} c_k > 0$.
- **Existence and vanishing of $\lim_{k \to \infty} \|x_k - J_{c_k A} x_k\|$** under summable
  relative regularization-parameter variations $\sum_{k=0}^\infty |1 - c_{k+1} / c_k| < \infty$ via
  joint firm nonexpansiveness of $(J_{c_k A})_{k \in \mathbb{N}}$ and deterministic
  Robbins–Siegmund estimates.
- **Weak convergence to $\mathrm{zer}\, A$ on real Hilbert spaces and strong convergence in finite
  dimensions** via weak-strong demiclosedness of maximally monotone graphs and Opial's weak
  sequential cluster-set principle.

## Main declarations

- GPPA scheme and Fejér properties: `gppaIter`, `gppaIter_def`,
  `gppaIter_eq_nonstationaryInexactKM`, `gppaIter_zero`, `gppaIter_succ`, `gppaIter_succ_eq`,
  `gppaIter_eq_zero_of_smul_eq_zero`, `gppaExactStep`, `gppaExactStep_def`, `gppaExactStep_apply`,
  `gppaPerturbError`, `gppaPerturbError_def`, `gppaPerturbError_eq`, `gppaPerturbError_nonneg`,
  `gppaPerturbError_eq_zero_of_zero`, `isFejerMonotone_gppaIter_of_exact`,
  `exists_tendsto_norm_gppaIter_sub`.
- Exact PPA and exact GPPA $R$-linear convergence under metric subregularity:
  `exact_ppa_infDist_zeroSet_le`, `exact_ppa_exists_convergesRLinearlyTo_of_mem_closedBall`,
  `exact_gppa_eventually_infDist_zeroSet_le_subregUpperRho`,
  `exact_gppa_convergesRLinearlyTo_of_tendsto`,
  `exact_gppa_exists_convergesRLinearlyTo_of_tendsto`,
  `exact_ppa_eventually_infDist_zeroSet_le_of_tendsto`,
  `exact_ppa_convergesRLinearlyTo_of_tendsto`,
  `exact_ppa_exists_convergesRLinearlyTo_of_tendsto`.
- Residual and step-difference $\ell^2$-summability and scaled residual vanishing:
  `ereal_liminf_pos_and_limsup_lt_two_iff_real`, `ereal_pos_liminf_iff_pos_iInf_of_pos`,
  `summable_norm_sub_resolvent_sq_of_liminf_limsup`,
  `tendsto_inv_c_smul_sub_resolvent_of_liminf_limsup`,
  `summable_norm_gppaIter_sub_succ_sq_of_iSup_lt`,
  `tendsto_inv_c_smul_sub_resolvent_of_iInf_pos_iSup_lt`.
- Resolvent-residual limit and weak/strong convergence:
  `exists_tendsto_norm_gppaIter_sub_resolvent`,
  `tendsto_gppaIter_sub_resolvent_zero_of_not_summable`,
  `weakSeqClusterSet_subset_zeroSet_of_tendsto_sub_resolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_tendsto_sub_resolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_not_summable`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_liminf_limsup`,
  `exists_mem_zeroSet_and_tendsto_of_finiteDimensional`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v2`, ,
, lines 1388–1583):
-  (`main.tex:1389–1396`, and companion quantities `main.tex:1837–1839`):
  `gppaIter`, `gppaIter_def`, `gppaIter_eq_nonstationaryInexactKM`, `gppaIter_zero`,
  `gppaIter_succ`, `gppaIter_succ_eq`, `gppaIter_eq_zero_of_smul_eq_zero`, `gppaExactStep`,
  `gppaExactStep_def`, `gppaExactStep_apply`, `gppaPerturbError`, `gppaPerturbError_def`,
  `gppaPerturbError_eq`, `gppaPerturbError_nonneg`, `gppaPerturbError_eq_zero_of_zero`,
  `isFejerMonotone_gppaIter_of_exact`, `exists_tendsto_norm_gppaIter_sub`.
-  (`main.tex:1405–1478`, ,
  , ,
  , ,
  , ,
  ; note that `main.tex:1423` omits `\dist` before
  `\lr{x_k, \zer A}` as an obvious typographical slip resolved in proof line `1467`):
  `exact_ppa_infDist_zeroSet_le`, `exact_ppa_exists_convergesRLinearlyTo_of_mem_closedBall`,
  `exact_gppa_eventually_infDist_zeroSet_le_subregUpperRho`,
  `exact_gppa_convergesRLinearlyTo_of_tendsto`,
  `exact_gppa_exists_convergesRLinearlyTo_of_tendsto`,
  `exact_ppa_eventually_infDist_zeroSet_le_of_tendsto`,
  `exact_ppa_convergesRLinearlyTo_of_tendsto`,
  `exact_ppa_exists_convergesRLinearlyTo_of_tendsto`.
-  (`main.tex:1480–1514`, ,
  ): `ereal_liminf_pos_and_limsup_lt_two_iff_real`,
  `ereal_pos_liminf_iff_pos_iInf_of_pos`, `summable_norm_sub_resolvent_sq_of_liminf_limsup`,
  `tendsto_inv_c_smul_sub_resolvent_of_liminf_limsup`,
  `summable_norm_gppaIter_sub_succ_sq_of_iSup_lt`,
  `tendsto_inv_c_smul_sub_resolvent_of_iInf_pos_iSup_lt`.
-  (`main.tex:1516–1534`, ,
  ): `exists_tendsto_norm_gppaIter_sub_resolvent`,
  `tendsto_gppaIter_sub_resolvent_zero_of_not_summable`.
-  (`main.tex:1545–1562`, ,
  ):
  `weakSeqClusterSet_subset_zeroSet_of_tendsto_sub_resolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_tendsto_sub_resolvent`,
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_not_summable`.
-  (`main.tex:1565–1582`, together with finite-dimensional strong
  convergence used in  at `main.tex:1711–1712`):
  `exists_mem_zeroSet_and_tendsto_toWeakSpace_of_liminf_limsup`,
  `exists_mem_zeroSet_and_tendsto_of_finiteDimensional`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2203_10720

/-! ### GPPA Iteration Scheme, Companion Quantities, and Fejér Properties -/

section SchemeAndFejer

section ModuleGPPA

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Generalized proximal point algorithm (GPPA) iteration sequence generated from $x_0 \in H$ by
$x_{k+1} = (1 - \lambda_k) x_k + \lambda_k J_{c_k A} x_k + \eta_k e_k$. -/
noncomputable def gppaIter (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) : ℕ → H :=
  nonstationaryInexactKM (fun k ↦ MonotoneOperator.resolvent A (c k)) lam η e x₀

/-- Definitional unfolding of `gppaIter`. -/
theorem gppaIter_def (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    gppaIter A c lam η e x₀ =
      nonstationaryInexactKM (fun k ↦ MonotoneOperator.resolvent A (c k)) lam η e x₀ :=
  rfl

/-- `gppaIter` coincides with `nonstationaryInexactKM` specialized to the resolvent family
$k \mapsto J_{c_k A}$. -/
theorem gppaIter_eq_nonstationaryInexactKM (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H)
    (x₀ : H) :
    gppaIter A c lam η e x₀ =
      nonstationaryInexactKM (fun k ↦ MonotoneOperator.resolvent A (c k)) lam η e x₀ :=
  rfl

@[simp, grind =]
theorem gppaIter_zero (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) :
    gppaIter A c lam η e x₀ 0 = x₀ :=
  rfl

@[simp, grind =]
theorem gppaIter_succ (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaIter A c lam η e x₀ (k + 1) =
      inexactRelaxedStep (lam k) (η k) (MonotoneOperator.resolvent A (c k))
        (gppaIter A c lam η e x₀ k) (e k) :=
  rfl

/-- Explicit affine-perturbation recursion
$x_{k+1} = (1 - \lambda_k) x_k + \lambda_k J_{c_k A} x_k + \eta_k e_k$ for `gppaIter`. -/
theorem gppaIter_succ_eq (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaIter A c lam η e x₀ (k + 1) =
      (1 - lam k) • gppaIter A c lam η e x₀ k +
        lam k • MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k) +
        η k • e k :=
  rfl

/-- When every perturbation term $\eta_k e_k$ vanishes, `gppaIter A c lam η e x₀` coincides with
the exact trajectory `gppaIter A c lam 0 0 x₀`. -/
theorem gppaIter_eq_zero_of_smul_eq_zero (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (h : ∀ k, η k • e k = 0) :
    gppaIter A c lam η e x₀ = gppaIter A c lam 0 0 x₀ :=
  nonstationaryInexactKM_eq_zero_of_smul_eq_zero _ lam η e x₀ h

/-- Exact relaxed resolvent companion step
$y_k = (1 - \lambda_k) x_k + \lambda_k J_{c_k A} x_k$ along the GPPA trajectory $x_k$. -/
noncomputable def gppaExactStep (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (k : ℕ) : H :=
  kmExactStep (fun i ↦ MonotoneOperator.resolvent A (c i)) lam η e x₀ k

/-- Definitional unfolding of `gppaExactStep`. -/
theorem gppaExactStep_def (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaExactStep A c lam η e x₀ k =
      kmExactStep (fun i ↦ MonotoneOperator.resolvent A (c i)) lam η e x₀ k :=
  rfl

@[simp, grind =]
theorem gppaExactStep_apply (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaExactStep A c lam η e x₀ k =
      (1 - lam k) • gppaIter A c lam η e x₀ k +
        lam k • MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k) :=
  rfl

end ModuleGPPA

section InnerProductGPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared-distance perturbation term
$\varepsilon_k = \eta_k \|e_k\| (2 \|y_k - P_{\mathrm{zer}\, A} x_k\| + \eta_k \|e_k\|)$
associated with the GPPA trajectory and $\mathrm{zer}\, A$. -/
noncomputable def gppaPerturbError (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (k : ℕ) : ℝ :=
  kmPerturbError (MonotoneOperator.zeroSet A)
    (fun i ↦ MonotoneOperator.resolvent A (c i)) lam η e x₀ k

/-- Definitional unfolding of `gppaPerturbError`. -/
theorem gppaPerturbError_def (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaPerturbError A c lam η e x₀ k =
      kmPerturbError (MonotoneOperator.zeroSet A)
        (fun i ↦ MonotoneOperator.resolvent A (c i)) lam η e x₀ k :=
  rfl

/-- Explicit expansion of `gppaPerturbError` in terms of `gppaExactStep` and `gppaIter`. -/
theorem gppaPerturbError_eq (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (k : ℕ) :
    gppaPerturbError A c lam η e x₀ k =
      η k * ‖e k‖ * (2 * ‖gppaExactStep A c lam η e x₀ k -
        Metric.nearestPointProj (MonotoneOperator.zeroSet A) (gppaIter A c lam η e x₀ k)‖ +
        η k * ‖e k‖) :=
  rfl

/-- Nonnegativity of `gppaPerturbError` when $\eta_k \ge 0$. -/
theorem gppaPerturbError_nonneg {A : H → Set H} {c lam η : ℕ → ℝ} {e : ℕ → H} {x₀ : H} {k : ℕ}
    (hη : 0 ≤ η k) :
    0 ≤ gppaPerturbError A c lam η e x₀ k :=
  kmPerturbError_nonneg hη

/-- Vanishing of `gppaPerturbError` at step $k$ when $\eta_k = 0$ or $e_k = 0$. -/
theorem gppaPerturbError_eq_zero_of_zero (A : H → Set H) (c lam η : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {k : ℕ} (h : η k = 0 ∨ e k = 0) :
    gppaPerturbError A c lam η e x₀ k = 0 :=
  kmPerturbError_eq_zero_of_zero _ _ _ _ _ _ h

end InnerProductGPPA

section HilbertFejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma mem_Icc_inv_half {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    t ∈ Set.Icc (0 : ℝ) (1 / (1 / 2 : ℝ)) := by
  simpa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using ht

/-- When $A$ is maximally monotone on a real Hilbert space, $c_k > 0$, $\lambda_k \in [0, 2]$, and
$\eta_k e_k = 0$ for all $k$, `gppaIter` is Fejér monotone with respect to $\mathrm{zer}\, A$. -/
theorem isFejerMonotone_gppaIter_of_exact {A : H → Set H} {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hexact : ∀ k, η k • e k = 0) :
    Metric.IsFejerMonotone (MonotoneOperator.zeroSet A) (gppaIter A c lam η e x₀) := by
  rw [gppaIter_eq_zero_of_smul_eq_zero A c lam η e x₀ hexact, Metric.isFejerMonotone_iff]
  intro z hz k
  have hz_fix : z ∈ Function.fixedPoints (MonotoneOperator.resolvent A (c k)) :=
    (hA.fixedPoints_resolvent (hc k)).symm ▸ hz
  have hlam' := mem_Icc_inv_half (hlam k)
  simpa [gppaIter_succ, inexactRelaxedStep_zero_right, dist_eq_norm] using
    (isAveragedOn_half_resolvent hA (hc k)).norm_krasnoselskiiAvg_sub_le hlam'.1 hlam'.2
      (gppaIter A c lam 0 0 x₀ k) hz_fix

/-- Convergence of the anchor distances $\|x_k - z\|$ to a finite nonnegative limit for every
$z \in \mathrm{zer}\, A$ along an inexact GPPA trajectory with $c_k > 0$, $\lambda_k \in [0, 2]$,
$\eta_k \ge 0$, and $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$. -/
theorem exists_tendsto_norm_gppaIter_sub {A : H → Set H} {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    {z : H} (hA : MonotoneOperator.IsMaximalMonotone A) (hc : ∀ k, 0 < c k)
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hz : z ∈ MonotoneOperator.zeroSet A) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖gppaIter A c lam η e x₀ k - z‖) atTop (𝓝 l) := by
  have hz_inter : z ∈ ⋂ k : ℕ, Function.fixedPoints (MonotoneOperator.resolvent A (c k)) :=
    (hA.iInter_fixedPoints_resolvent hc).symm ▸ hz
  exact exists_tendsto_norm_nonstationaryInexactKM_sub (α := fun _ ↦ (1 / 2 : ℝ)) e x₀
    (fun k ↦ mem_Icc_inv_half (hlam k)) hη (fun k ↦ isAveragedOn_half_resolvent hA (hc k))
    hz_inter he_sum

end HilbertFejer

end SchemeAndFejer

/-! ### Exact PPA and Exact GPPA $R$-Linear Convergence under Metric Subregularity -/

section ExactPPALinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma resolvent_mem_closedBall_of_mem {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {xBar x : H} {δ γ : ℝ}
    (hxBar : xBar ∈ MonotoneOperator.zeroSet A) (hγ : 0 < γ)
    (hx : x ∈ Metric.closedBall xBar δ) :
    MonotoneOperator.resolvent A γ x ∈ Metric.closedBall xBar δ := by
  have hsq : ‖MonotoneOperator.resolvent A γ x - xBar‖ ^ 2 +
      ‖x - MonotoneOperator.resolvent A γ x‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 :=
    norm_resolvent_sub_sq_add_norm_sub_resolvent_sq_le hA hγ x hxBar
  have hle : ‖MonotoneOperator.resolvent A γ x - xBar‖ ≤ ‖x - xBar‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖x - MonotoneOperator.resolvent A γ x‖])
      (norm_nonneg _)
  rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
  exact hle.trans hx

private lemma ppa_rate_sup_bound {c : ℕ → ℝ} {κ : ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hκ : 0 < κ) :
    let μ := 1 / Real.sqrt (1 + (⨅ i, c i) ^ 2 / κ ^ 2)
    0 ≤ μ ∧ μ < 1 ∧ ∀ k, 1 / Real.sqrt (1 + c k ^ 2 / κ ^ 2) ≤ μ := by
  intro μ
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have h1_lt : 1 < 1 + (⨅ i, c i) ^ 2 / κ ^ 2 :=
    lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos hc_inf) (sq_pos_of_pos hκ))
  have hsqrt_gt : 1 < Real.sqrt (1 + (⨅ i, c i) ^ 2 / κ ^ 2) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one h1_lt
  refine ⟨by positivity, (div_lt_one (zero_lt_one.trans hsqrt_gt)).mpr hsqrt_gt, fun k ↦ ?_⟩
  have hc_le : ⨅ i, c i ≤ c k := ciInf_le hc_bdd k
  have hrad_le : 1 + (⨅ i, c i) ^ 2 / κ ^ 2 ≤ 1 + c k ^ 2 / κ ^ 2 :=
    add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc_inf.le hc_le 2)
      (sq_nonneg κ)) 1
  exact one_div_le_one_div_of_le (zero_lt_one.trans hsqrt_gt) (Real.sqrt_le_sqrt hrad_le)

/-- One-step distance contraction for the exact proximal point algorithm ($\lambda_k \equiv 1$,
$e_k \equiv 0$, $\eta_k \equiv 0$) initialized in $\overline{B}(\bar{x}; \delta)$ under metric
subregularity of maximally monotone $A$ at $\bar{x}$ for $0$ with modulus $\kappa$:
$\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A) \le
(1 + c_k^2 / \kappa^2)^{-1/2} \mathrm{infDist}(x_k, \mathrm{zer}\, A)$ for every $k \in \mathbb{N}$.
-/
theorem exact_ppa_infDist_zeroSet_le {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hx₀ : x₀ ∈ Metric.closedBall xBar δ) (hlam1 : ∀ k, lam k = 1) :
    ∀ k, Metric.infDist (gppaIter A c lam η e x₀ (k + 1)) (MonotoneOperator.zeroSet A) ≤
      1 / Real.sqrt (1 + c k ^ 2 / κ ^ 2) *
        Metric.infDist (gppaIter A c lam η e x₀ k) (MonotoneOperator.zeroSet A) := by
  have he' : e = 0 := funext he
  have hη' : η = 0 := funext hη
  have hlam' : lam = fun _ ↦ 1 := funext hlam1
  rw [he', hη', hlam']
  have hfejer : Metric.IsFejerMonotone (MonotoneOperator.zeroSet A)
      (gppaIter A c (fun _ ↦ 1) 0 0 x₀) :=
    isFejerMonotone_gppaIter_of_exact x₀ hA hc (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
      (fun _ ↦ smul_zero _)
  intro k
  have hxk_ball : gppaIter A c (fun _ ↦ 1) 0 0 x₀ k ∈ Metric.closedBall xBar δ := by
    rw [Metric.mem_closedBall] at hx₀ ⊢
    exact (hfejer.dist_le_of_le hsub.mem_zeroSet (Nat.zero_le k)).trans hx₀
  have hJx_ball : MonotoneOperator.resolvent A (c k) (gppaIter A c (fun _ ↦ 1) 0 0 x₀ k) ∈
      Metric.closedBall xBar δ :=
    resolvent_mem_closedBall_of_mem hA hsub.mem_zeroSet (hc k) hxk_ball
  have hstep : gppaIter A c (fun _ ↦ 1) 0 0 x₀ (k + 1) =
      MonotoneOperator.resolvent A (c k) (gppaIter A c (fun _ ↦ 1) 0 0 x₀ k) := by
    simp
  rw [hstep]
  exact infDist_resolvent_zeroSet_le hA hsub (hc k) hJx_ball

/-- Local $R$-linear convergence of the exact proximal point algorithm ($\lambda_k \equiv 1$,
$e_k \equiv 0$, $\eta_k \equiv 0$) initialized in $\overline{B}(\bar{x}; \delta)$ to a zero
$\hat{x} \in \mathrm{zer}\, A$ when $\inf_{k \in \mathbb{N}} c_k > 0$. -/
theorem exact_ppa_exists_convergesRLinearlyTo_of_mem_closedBall {A : H → Set H} {xBar x₀ : H}
    {κ δ : ℝ} {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hx₀ : x₀ ∈ Metric.closedBall xBar δ) (hlam1 : ∀ k, lam k = 1)
    (hc_inf : 0 < ⨅ k, c k) :
    ∃ xHat ∈ MonotoneOperator.zeroSet A,
      Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xHat := by
  have hstep := exact_ppa_infDist_zeroSet_le hA hsub hc he hη hx₀ hlam1
  obtain ⟨hμ0, hμ1, hμ_le⟩ := ppa_rate_sup_bound hc hc_inf hsub.2.1
  have hfejer : Metric.IsFejerMonotone (MonotoneOperator.zeroSet A) (gppaIter A c lam η e x₀) :=
    isFejerMonotone_gppaIter_of_exact x₀ hA hc
      (fun k ↦ by rw [hlam1 k]; exact ⟨zero_le_one, by norm_num⟩)
      (fun k ↦ by rw [he k, smul_zero])
  obtain ⟨xHat, hxHat, hrlin, -⟩ :=
    exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist
      hsub.zeroSet_nonempty hA.isClosed_zeroSet hfejer hμ0 hμ1 (K := 0) fun k _ ↦
        (hstep k).trans (mul_le_mul_of_nonneg_right (hμ_le k) Metric.infDist_nonneg)
  exact ⟨xHat, hxHat, hrlin⟩

/-- Eventual distance contraction for exact GPPA ($e_k \equiv 0$, $\eta_k \equiv 0$,
$\lambda_k \in [0, 2]$) under metric subregularity at $\bar{x}$ when $x_k \to \bar{x}$ strongly:
there exists $K \in \mathbb{N}$ such that
$\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A) \le \rho_k\,\mathrm{infDist}(x_k, \mathrm{zer}\, A)$
for all $k \ge K$, where $\rho_k = `subregUpperRho`(\lambda_k, \kappa, c_k)$. -/
theorem exact_gppa_eventually_infDist_zeroSet_le_subregUpperRho {A : H → Set H} {xBar x₀ : H}
    {κ δ : ℝ} {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar)) :
    ∃ K : ℕ, ∀ k ≥ K,
      Metric.infDist (gppaIter A c lam η e x₀ (k + 1)) (MonotoneOperator.zeroSet A) ≤
        subregUpperRho (lam k) κ (c k) *
          Metric.infDist (gppaIter A c lam η e x₀ k) (MonotoneOperator.zeroSet A) := by
  have he' : e = 0 := funext he
  have hη' : η = 0 := funext hη
  rw [he', hη'] at hlim ⊢
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (hlim.eventually (Metric.closedBall_mem_nhds xBar hsub.2.2.1))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hJx_ball : MonotoneOperator.resolvent A (c k) (gppaIter A c lam 0 0 x₀ k) ∈
      Metric.closedBall xBar δ :=
    resolvent_mem_closedBall_of_mem hA hsub.mem_zeroSet (hc k) (hK k hk)
  simpa only [gppaIter_succ, Pi.zero_apply, inexactRelaxedStep_zero_right] using
    infDist_relaxedResolvent_zeroSet_le_subregUpperRho hA hsub (hc k) (hlam k) hJx_ball

/-- $R$-linear convergence to $\bar{x}$ of exact GPPA ($e_k \equiv 0$, $\eta_k \equiv 0$,
$\lambda_k \in [0, 2]$) when $x_k \to \bar{x}$, $\inf_{k \in \mathbb{N}} c_k > 0$,
$\inf_{k \in \mathbb{N}} \lambda_k > 0$, and $\sup_{k \in \mathbb{N}} \lambda_k < 2$. -/
theorem exact_gppa_convergesRLinearlyTo_of_tendsto {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar))
    (hc_inf : 0 < ⨅ k, c k) (hlam_inf : 0 < ⨅ k, lam k) (hlam_sup : ⨆ k, lam k < 2) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨K, hK⟩ :=
    exact_gppa_eventually_infDist_zeroSet_le_subregUpperRho hA hsub hc hlam he hη hlim
  have hκ : 0 < κ := hsub.2.1
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hlam_bddB : BddBelow (Set.range lam) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hlam k).1⟩
  have hlam_bddA : BddAbove (Set.range lam) := ⟨2, by rintro _ ⟨k, rfl⟩; exact (hlam k).2⟩
  set cInf := ⨅ i, c i
  set lamInf := ⨅ i, lam i
  set lamSup := ⨆ i, lam i
  set μ := Real.sqrt (1 - lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2))
  have hgap_pos : 0 < 2 - lamSup := sub_pos.mpr hlam_sup
  have h1_lt : 1 < 1 + κ / cInf := lt_add_of_pos_right 1 (div_pos hκ hc_inf)
  have hinv_pos : 0 < 1 / (1 + κ / cInf) ^ 2 := by positivity
  have hprod_pos : 0 < lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2) :=
    mul_pos (mul_pos hlam_inf hgap_pos) hinv_pos
  have hρ_le_μ : ∀ k, subregUpperRho (lam k) κ (c k) ≤ μ := fun k ↦ by
    have hlam_prod : lamInf * (2 - lamSup) ≤ lam k * (2 - lam k) :=
      mul_le_mul (ciInf_le hlam_bddB k) (sub_le_sub_left (le_ciSup hlam_bddA k) 2)
        hgap_pos.le (hlam k).1
    have hdiv_le : κ / c k ≤ κ / cInf :=
      div_le_div_of_nonneg_left hκ.le hc_inf (ciInf_le hc_bdd k)
    have hpos_ck : 0 < 1 + κ / c k := by
      linarith [div_pos hκ (hc k)]
    have hsq_le : (1 + κ / c k) ^ 2 ≤ (1 + κ / cInf) ^ 2 :=
      pow_le_pow_left₀ hpos_ck.le (by linarith) 2
    have hinv_le : 1 / (1 + κ / cInf) ^ 2 ≤ 1 / (1 + κ / c k) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hpos_ck 2) hsq_le
    have hmul_le : lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2) ≤
        lam k * (2 - lam k) * (1 / (1 + κ / c k) ^ 2) :=
      mul_le_mul hlam_prod hinv_le hinv_pos.le
        (mul_nonneg (hlam k).1 (sub_nonneg.mpr (hlam k).2))
    rw [subregUpperRho_eq_sqrt]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrad_nn : 0 ≤ 1 - lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2) := by
    have h0_le : lamInf * (2 - lamSup) ≤ lam 0 * (2 - lam 0) :=
      mul_le_mul (ciInf_le hlam_bddB 0) (sub_le_sub_left (le_ciSup hlam_bddA 0) 2)
        hgap_pos.le (hlam 0).1
    have hlam0_le : lam 0 * (2 - lam 0) ≤ 1 := by nlinarith [sq_nonneg (1 - lam 0)]
    have hinv_lt : 1 / (1 + κ / cInf) ^ 2 < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith)
    have hle1 : lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2) ≤ 1 := by
      calc lamInf * (2 - lamSup) * (1 / (1 + κ / cInf) ^ 2)
          ≤ 1 * (1 / (1 + κ / cInf) ^ 2) :=
            mul_le_mul_of_nonneg_right (h0_le.trans hlam0_le) hinv_pos.le
        _ ≤ 1 := by linarith
    linarith
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ1 : μ < 1 :=
    (Real.sqrt_lt_sqrt hrad_nn (by linarith [hprod_pos])).trans_eq Real.sqrt_one
  have hfejer : Metric.IsFejerMonotone (MonotoneOperator.zeroSet A) (gppaIter A c lam η e x₀) :=
    isFejerMonotone_gppaIter_of_exact x₀ hA hc hlam (fun k ↦ by rw [he k, smul_zero])
  obtain ⟨xHat, -, hrlin, -⟩ :=
    exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist
      hsub.zeroSet_nonempty hA.isClosed_zeroSet hfejer hμ0 hμ1 (K := K) fun k hk ↦
        (hK k hk).trans (mul_le_mul_of_nonneg_right (hρ_le_μ k) Metric.infDist_nonneg)
  have hxEq : xHat = xBar := tendsto_nhds_unique hrlin.tendsto hlim
  exact hxEq ▸ hrlin

/-- Existential form of `exact_gppa_convergesRLinearlyTo_of_tendsto`: exact GPPA converges
$R$-linearly to a zero $\hat{x} \in \mathrm{zer}\, A$ under $x_k \to \bar{x}$,
$\inf_{k \in \mathbb{N}} c_k > 0$, $\inf_{k \in \mathbb{N}} \lambda_k > 0$, and
$\sup_{k \in \mathbb{N}} \lambda_k < 2$. -/
theorem exact_gppa_exists_convergesRLinearlyTo_of_tendsto {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2)
    (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar))
    (hc_inf : 0 < ⨅ k, c k) (hlam_inf : 0 < ⨅ k, lam k) (hlam_sup : ⨆ k, lam k < 2) :
    ∃ xHat ∈ MonotoneOperator.zeroSet A,
      Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xHat :=
  ⟨xBar, hsub.mem_zeroSet,
    exact_gppa_convergesRLinearlyTo_of_tendsto hA hsub hc hlam he hη hlim hc_inf hlam_inf hlam_sup⟩

/-- Eventual distance contraction for the exact proximal point algorithm ($\lambda_k \equiv 1$,
$e_k \equiv 0$, $\eta_k \equiv 0$) under metric subregularity at $\bar{x}$ when $x_k \to \bar{x}$:
there exists $K \in \mathbb{N}$ such that
$\mathrm{infDist}(x_{k+1}, \mathrm{zer}\, A) \le
(1 + c_k^2 / \kappa^2)^{-1/2} \mathrm{infDist}(x_k, \mathrm{zer}\, A)$ for all $k \ge K$. -/
theorem exact_ppa_eventually_infDist_zeroSet_le_of_tendsto {A : H → Set H} {xBar x₀ : H}
    {κ δ : ℝ} {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlam1 : ∀ k, lam k = 1)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar)) :
    ∃ K : ℕ, ∀ k ≥ K,
      Metric.infDist (gppaIter A c lam η e x₀ (k + 1)) (MonotoneOperator.zeroSet A) ≤
        1 / Real.sqrt (1 + c k ^ 2 / κ ^ 2) *
          Metric.infDist (gppaIter A c lam η e x₀ k) (MonotoneOperator.zeroSet A) := by
  have he' : e = 0 := funext he
  have hη' : η = 0 := funext hη
  have hlam' : lam = fun _ ↦ 1 := funext hlam1
  rw [he', hη', hlam'] at hlim ⊢
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (hlim.eventually (Metric.closedBall_mem_nhds xBar hsub.2.2.1))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hJx_ball : MonotoneOperator.resolvent A (c k) (gppaIter A c (fun _ ↦ 1) 0 0 x₀ k) ∈
      Metric.closedBall xBar δ :=
    resolvent_mem_closedBall_of_mem hA hsub.mem_zeroSet (hc k) (hK k hk)
  have hstep : gppaIter A c (fun _ ↦ 1) 0 0 x₀ (k + 1) =
      MonotoneOperator.resolvent A (c k) (gppaIter A c (fun _ ↦ 1) 0 0 x₀ k) := by
    simp
  rw [hstep]
  exact infDist_resolvent_zeroSet_le hA hsub (hc k) hJx_ball

/-- $R$-linear convergence to $\bar{x}$ of the exact proximal point algorithm ($\lambda_k \equiv 1$,
$e_k \equiv 0$, $\eta_k \equiv 0$) when $x_k \to \bar{x}$ and $\inf_{k \in \mathbb{N}} c_k > 0$. -/
theorem exact_ppa_convergesRLinearlyTo_of_tendsto {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlam1 : ∀ k, lam k = 1)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar))
    (hc_inf : 0 < ⨅ k, c k) :
    Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xBar := by
  obtain ⟨K, hK⟩ := exact_ppa_eventually_infDist_zeroSet_le_of_tendsto hA hsub hc he hη hlam1 hlim
  obtain ⟨hμ0, hμ1, hμ_le⟩ := ppa_rate_sup_bound hc hc_inf hsub.2.1
  have hfejer : Metric.IsFejerMonotone (MonotoneOperator.zeroSet A) (gppaIter A c lam η e x₀) :=
    isFejerMonotone_gppaIter_of_exact x₀ hA hc
      (fun k ↦ by rw [hlam1 k]; exact ⟨zero_le_one, by norm_num⟩)
      (fun k ↦ by rw [he k, smul_zero])
  obtain ⟨xHat, -, hrlin, -⟩ :=
    exists_mem_and_convergesRLinearlyTo_of_isFejerMonotone_tail_infDist
      hsub.zeroSet_nonempty hA.isClosed_zeroSet hfejer hμ0 hμ1 (K := K) fun k hk ↦
        (hK k hk).trans (mul_le_mul_of_nonneg_right (hμ_le k) Metric.infDist_nonneg)
  have hxEq : xHat = xBar := tendsto_nhds_unique hrlin.tendsto hlim
  exact hxEq ▸ hrlin

/-- Existential form of `exact_ppa_convergesRLinearlyTo_of_tendsto`: the exact proximal point
algorithm converges $R$-linearly to a zero $\hat{x} \in \mathrm{zer}\, A$ under $x_k \to \bar{x}$
and $\inf_{k \in \mathbb{N}} c_k > 0$. -/
theorem exact_ppa_exists_convergesRLinearlyTo_of_tendsto {A : H → Set H} {xBar x₀ : H} {κ δ : ℝ}
    {c lam η : ℕ → ℝ} {e : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hsub : IsSubregularAtZeroOnBall A xBar κ δ)
    (hc : ∀ k, 0 < c k) (he : ∀ k, e k = 0) (hη : ∀ k, η k = 0)
    (hlam1 : ∀ k, lam k = 1)
    (hlim : Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xBar))
    (hc_inf : 0 < ⨅ k, c k) :
    ∃ xHat ∈ MonotoneOperator.zeroSet A,
      Optimization.ConvergesRLinearlyTo (gppaIter A c lam η e x₀) xHat :=
  ⟨xBar, hsub.mem_zeroSet,
    exact_ppa_convergesRLinearlyTo_of_tendsto hA hsub hc he hη hlam1 hlim hc_inf⟩

end ExactPPALinear

/-! ### Residual and Step-Difference Summability and Scaled Residual Vanishing -/

section ResidualAndStepSummability

/-- Equivalence between extended-real and real `Filter.liminf`/`Filter.limsup` strict relaxation
bounds for any sequence $\lambda : \mathbb{N} \to \mathbb{R}$ taking values in $[0, 2]$. -/
theorem ereal_liminf_pos_and_limsup_lt_two_iff_real {lam : ℕ → ℝ}
    (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) :
    ((0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop ∧
        Filter.limsup (fun k ↦ (lam k : EReal)) atTop < 2) ↔
      (0 < Filter.liminf lam atTop ∧ Filter.limsup lam atTop < 2) := by
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop lam := isBoundedUnder_of ⟨0, fun k ↦ (hlam k).1⟩
  have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop lam :=
    IsCoboundedUnder.of_frequently_le (Eventually.of_forall fun k ↦ (hlam k).2).frequently
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop lam := isBoundedUnder_of ⟨2, fun k ↦ (hlam k).2⟩
  have hcobdd_le : IsCoboundedUnder (· ≤ ·) atTop lam :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall fun k ↦ (hlam k).1).frequently
  have hcobdd_ereal_ge : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ (lam k : EReal)) :=
    IsCoboundedUnder.of_frequently_le
      (Eventually.of_forall fun _ ↦ (le_top : _ ≤ (⊤ : EReal))).frequently
  have hcobdd_ereal_le : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (lam k : EReal)) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
  refine and_congr ?_ ?_
  · constructor
    · intro hpos
      generalize hL : Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop = L at hpos
      have hex : ∃ r > (0 : ℝ), (r : EReal) < L := by
        induction L using EReal.rec with
        | bot => exact absurd hpos (not_lt_of_ge bot_le)
        | coe m =>
          have hm : 0 < m := EReal.coe_pos.mp hpos
          exact ⟨m / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
      obtain ⟨r, hr0, hrL⟩ := hex
      rw [← hL] at hrL
      have hev := (Filter.eventually_lt_of_lt_liminf hrL
        (isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
      exact hr0.trans_le (Filter.le_liminf_of_le hcobdd_ge hev)
    · intro hpos
      set r : ℝ := Filter.liminf lam atTop / 2
      have hr0 : 0 < r := half_pos hpos
      have hev := (Filter.eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd_ge).mono
        fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le
      exact (EReal.coe_pos.mpr hr0).trans_le (Filter.le_liminf_of_le hcobdd_ereal_ge hev)
  · constructor
    · intro hlt
      generalize hM : Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop = M at hlt
      have hlt' : M < ((2 : ℝ) : EReal) := hlt
      have hex : ∃ r < (2 : ℝ), M < (r : EReal) := by
        induction M using EReal.rec with
        | bot => exact ⟨1, by norm_num, EReal.bot_lt_coe 1⟩
        | coe m =>
          have hm : m < 2 := EReal.coe_lt_coe_iff.mp hlt'
          exact ⟨(m + 2) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        | top => exact absurd hlt' (not_lt_of_ge le_top)
      obtain ⟨r, hr2, hMr⟩ := hex
      rw [← hM] at hMr
      have hev := (Filter.eventually_lt_of_limsup_lt hMr
        (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)).mono fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
      exact (Filter.limsup_le_of_le hcobdd_le hev).trans_lt hr2
    · intro hlt
      set r : ℝ := (Filter.limsup lam atTop + 2) / 2
      have hr2 : r < 2 := by dsimp only [r]; linarith
      have hr_gt : Filter.limsup lam atTop < r := by dsimp only [r]; linarith
      have hev := (Filter.eventually_lt_of_limsup_lt hr_gt hbdd_le).mono
        fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le
      exact (Filter.limsup_le_of_le hcobdd_ereal_le hev).trans_lt (EReal.coe_lt_coe_iff.mpr hr2)

/-- For any strictly positive sequence $c : \mathbb{N} \to \mathbb{R}$,
$\liminf_{k \to \infty} c_k > 0$ in `EReal` is equivalent to $\inf_{k \in \mathbb{N}} c_k > 0$. -/
theorem ereal_pos_liminf_iff_pos_iInf_of_pos {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) :
    (0 : EReal) < Filter.liminf (fun k ↦ (c k : EReal)) atTop ↔ 0 < ⨅ k, c k := by
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  constructor
  · intro hpos
    generalize hL : Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop = L at hpos
    have hex : ∃ r > (0 : ℝ), (r : EReal) < L := by
      induction L using EReal.rec with
      | bot => exact absurd hpos (not_lt_of_ge bot_le)
      | coe m =>
        have hm : 0 < m := EReal.coe_pos.mp hpos
        exact ⟨m / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
    obtain ⟨r, hr0, hrL⟩ := hex
    rw [← hL] at hrL
    obtain ⟨K, hK⟩ := eventually_atTop.mp <|
      (Filter.eventually_lt_of_lt_liminf hrL (isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩)).mono
        fun _ hk ↦ (EReal.coe_lt_coe_iff.mp hk).le
    let s : Finset ℕ := Finset.range (K + 1)
    have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    let m : ℝ := s.inf' hs c
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hs).mpr fun i _ ↦ hc i
    refine lt_of_lt_of_le (lt_min hm_pos hr0) (le_ciInf fun k ↦ ?_)
    by_cases hk : k ≤ K
    · exact (min_le_left m r).trans
        (Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    · exact (min_le_right m r).trans (hK k (Nat.le_of_not_ge hk))
  · intro hinf
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun k : ℕ ↦ (c k : EReal)) :=
      IsCoboundedUnder.of_frequently_le
        (Eventually.of_forall fun _ ↦ (le_top : _ ≤ (⊤ : EReal))).frequently
    exact (EReal.coe_pos.mpr hinf).trans_le
      (Filter.le_liminf_of_le hcobdd
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hc_bdd k)))

section HilbertResiduals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Summability $\sum_{k=0}^\infty \|x_k - J_{c_k A} x_k\|^2 < \infty$ and vanishing
$\|x_k - J_{c_k A} x_k\| \to 0$ along GPPA when $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$,
$\liminf_{k \to \infty} \lambda_k > 0$, and $\limsup_{k \to \infty} \lambda_k < 2$ in `EReal`. -/
theorem summable_norm_sub_resolvent_sq_of_liminf_limsup {A : H → Set H} {c lam η : ℕ → ℝ}
    {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop < 2) :
    Summable (fun k ↦ ‖gppaIter A c lam η e x₀ k -
        MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gppaIter A c lam η e x₀ k -
        MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)‖) atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  have hα_limsup : Filter.limsup α atTop = 1 / 2 := Filter.limsup_const (1 / 2 : ℝ)
  have hlim_prod := pos_liminf_mul_sub_of_pos_liminf_and_limsup_lt (α := α)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (by rw [hα_limsup]; norm_num) hlam_liminf
    (by rw [hα_limsup, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]; exact hlam_limsup)
  have hfix : (⋂ k, Function.fixedPoints (MonotoneOperator.resolvent A (c k))).Nonempty :=
    (hA.iInter_fixedPoints_resolvent hc).symm ▸ hzer
  exact summable_and_tendsto_km_residual_sq (α := α) e x₀
    (fun k ↦ mem_Icc_inv_half (hlam k)) hη (fun k ↦ isAveragedOn_half_resolvent hA (hc k))
    hfix he_sum hlim_prod

/-- Scaled resolvent-residual vanishing $c_k^{-1}(x_k - J_{c_k A} x_k) \to 0$ along GPPA when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\inf_{k \in \mathbb{N}} c_k > 0$,
$\liminf_{k \to \infty} \lambda_k > 0$, and $\limsup_{k \to \infty} \lambda_k < 2$ in `EReal`. -/
theorem tendsto_inv_c_smul_sub_resolvent_of_liminf_limsup {A : H → Set H} {c lam η : ℕ → ℝ}
    {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop < 2)
    (hc_inf : 0 < ⨅ k, c k) :
    Tendsto (fun k ↦ (1 / c k) • (gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))) atTop (𝓝 0) := by
  have hres := (summable_norm_sub_resolvent_sq_of_liminf_limsup x₀ hA hzer hc hlam hη he_sum
    hlam_liminf hlam_limsup).2
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hres.const_mul (⨅ i, c i)⁻¹)
  rw [norm_smul_of_nonneg (one_div_nonneg.mpr (hc k).le), one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_inf (ciInf_le hc_bdd k)) (norm_nonneg _)

/-- Step-difference $\ell^2$-summability $\sum_{k=0}^\infty \|x_k - x_{k+1}\|^2 < \infty$ and
vanishing $\|x_k - x_{k+1}\| \to 0$ along GPPA when $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$ and
$\sup_{k \in \mathbb{N}} \lambda_k < 2$. -/
theorem summable_norm_gppaIter_sub_succ_sq_of_iSup_lt {A : H → Set H} {c lam η : ℕ → ℝ}
    {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_sup : ⨆ k, lam k < 2) :
    Summable (fun k ↦ ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖)
        atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  have hlam_bdd : BddAbove (Set.range lam) := ⟨2, by rintro _ ⟨k, rfl⟩; exact (hlam k).2⟩
  have hlam_Ico : ∀ k, lam k ∈ Set.Ico (0 : ℝ) (1 / α k) := fun k ↦
    ⟨(hlam k).1, (le_ciSup hlam_bdd k).trans_lt
      (by simpa [α, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using hlam_sup)⟩
  have hα_limsup : Filter.limsup α atTop = 1 / 2 := Filter.limsup_const (1 / 2 : ℝ)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ (lam k : EReal)) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ ↦ (bot_le : (⊥ : EReal) ≤ _)).frequently
  have hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop <
      ((1 / Filter.limsup α atTop : ℝ) : EReal) := by
    have hle : Filter.limsup (fun k ↦ (lam k : EReal)) atTop ≤ ((⨆ i, lam i : ℝ) : EReal) :=
      Filter.limsup_le_of_le hcobdd
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (le_ciSup hlam_bdd k))
    rw [hα_limsup, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr hlam_sup)
  have hfix : (⋂ k, Function.fixedPoints (MonotoneOperator.resolvent A (c k))).Nonempty :=
    (hA.iInter_fixedPoints_resolvent hc).symm ▸ hzer
  obtain ⟨hsum, hlim⟩ := summable_and_tendsto_norm_nonstationaryInexactKM_succ_sub_sq (α := α)
    e x₀ hlam_Ico hη (fun k ↦ isAveragedOn_half_resolvent hA (hc k)) hfix he_sum
    (by rw [hα_limsup]; norm_num) hlam_limsup
  exact ⟨hsum.congr fun k ↦ by rw [gppaIter_def, norm_sub_rev],
    hlim.congr fun k ↦ by rw [gppaIter_def, norm_sub_rev]⟩

/-- Scaled resolvent-residual vanishing $c_k^{-1}(x_k - J_{c_k A} x_k) \to 0$ along GPPA when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\inf_{k \in \mathbb{N}} c_k > 0$,
$\inf_{k \in \mathbb{N}} \lambda_k > 0$, and $\sup_{k \in \mathbb{N}} \lambda_k < 2$. -/
theorem tendsto_inv_c_smul_sub_resolvent_of_iInf_pos_iSup_lt {A : H → Set H} {c lam η : ℕ → ℝ}
    {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hlam_sup : ⨆ k, lam k < 2) (hc_inf : 0 < ⨅ k, c k) (hlam_inf : 0 < ⨅ k, lam k) :
    Tendsto (fun k ↦ (1 / c k) • (gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k))) atTop (𝓝 0) := by
  have hstep_lim :=
    (summable_norm_gppaIter_sub_succ_sq_of_iSup_lt x₀ hA hzer hc hlam hη he_sum hlam_sup).2
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hlam_bdd : BddBelow (Set.range lam) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hlam k).1⟩
  set C_inv : ℝ := 1 / ((⨅ i, c i) * (⨅ i, lam i))
  have hrhs_lim : Tendsto (fun k ↦ C_inv *
      (‖gppaIter A c lam η e x₀ k - gppaIter A c lam η e x₀ (k + 1)‖ + η k * ‖e k‖))
      atTop (𝓝 0) := by
    simpa using (hstep_lim.add he_sum.tendsto_atTop_zero).const_mul C_inv
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hrhs_lim
  set xk := gppaIter A c lam η e x₀ k
  set Jxk := MonotoneOperator.resolvent A (c k) xk
  have hlam_pos : 0 < lam k := hlam_inf.trans_le (ciInf_le hlam_bdd k)
  have hid : lam k • (xk - Jxk) =
      (xk - gppaIter A c lam η e x₀ (k + 1)) + η k • e k := by
    rw [gppaIter_succ_eq]
    module
  have hnorm_lam : lam k * ‖xk - Jxk‖ ≤
      ‖xk - gppaIter A c lam η e x₀ (k + 1)‖ + η k * ‖e k‖ := by
    calc lam k * ‖xk - Jxk‖
        = ‖lam k • (xk - Jxk)‖ := (norm_smul_of_nonneg hlam_pos.le _).symm
      _ = ‖(xk - gppaIter A c lam η e x₀ (k + 1)) + η k • e k‖ := by rw [hid]
      _ ≤ ‖xk - gppaIter A c lam η e x₀ (k + 1)‖ + ‖η k • e k‖ := norm_add_le _ _
      _ = ‖xk - gppaIter A c lam η e x₀ (k + 1)‖ + η k * ‖e k‖ := by
          rw [norm_smul_of_nonneg (hη k)]
  have hprod_ge : (⨅ i, c i) * (⨅ i, lam i) ≤ c k * lam k :=
    mul_le_mul (ciInf_le hc_bdd k) (ciInf_le hlam_bdd k) hlam_inf.le (hc k).le
  have hinv_le : 1 / (c k * lam k) ≤ C_inv :=
    one_div_le_one_div_of_le (mul_pos hc_inf hlam_inf) hprod_ge
  calc ‖(1 / c k) • (xk - Jxk)‖
      = (1 / c k) * ‖xk - Jxk‖ := norm_smul_of_nonneg (one_div_nonneg.mpr (hc k).le) _
    _ = (1 / (c k * lam k)) * (lam k * ‖xk - Jxk‖) := by field_simp [(hc k).ne', hlam_pos.ne']
    _ ≤ C_inv * (‖xk - gppaIter A c lam η e x₀ (k + 1)‖ + η k * ‖e k‖) :=
        mul_le_mul hinv_le hnorm_lam (mul_nonneg hlam_pos.le (norm_nonneg _))
          (by dsimp only [C_inv]; positivity)

end HilbertResiduals

end ResidualAndStepSummability

/-! ### Resolvent-Residual Convergence and Weak/Strong Convergence of GPPA -/

section WeakAndStrongConvergence

section HilbertWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of $\lim_{k \to \infty} \|x_k - J_{c_k A} x_k\|$ in $[0, \infty)$ along GPPA when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$ and
$\sum_{k=0}^\infty |1 - c_{k+1} / c_k| < \infty$. -/
theorem exists_tendsto_norm_gppaIter_sub_resolvent {A : H → Set H} {c lam η : ℕ → ℝ} {e : ℕ → H}
    (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hc_sum : Summable (fun k ↦ |1 - c (k + 1) / c k|)) :
    ∃ l ≥ 0, Tendsto (fun k ↦ ‖gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)‖) atTop (𝓝 l) := by
  let x := gppaIter A c lam η e x₀
  let J : ℕ → H → H := fun k ↦ MonotoneOperator.resolvent A (c k)
  let u : ℕ → ℝ := fun k ↦ ‖x k - J k (x k)‖
  refine robbins_siegmund_exists_tendsto (u := u) (α := fun k ↦ |1 - c (k + 1) / c k|)
    (b := fun _ ↦ 0) (ε := fun k ↦ η k * ‖e k‖)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ le_rfl)
    (fun k ↦ mul_nonneg (hη k) (norm_nonneg _)) (fun k ↦ ?_) hc_sum he_sum
  set yk := gppaExactStep A c lam η e x₀ k
  have hlam' := mem_Icc_inv_half (hlam k)
  have hy_k : ‖yk - J k yk‖ ≤ u k := by
    have havg := (isAveragedOn_half_resolvent hA (hc k)).norm_sub_krasnoselskiiAvg_le
      hlam'.1 hlam'.2 (x k)
    simpa only [yk, gppaExactStep_def, kmExactStep_def, gppaIter_def, J, x, u,
      norm_sub_rev] using havg
  have hc_pert : ‖J k yk - J (k + 1) yk‖ ≤ |1 - c (k + 1) / c k| * ‖yk - J k yk‖ := by
    have hbound := hA.norm_resolvent_sub_resolvent_le (hc k) (hc (k + 1)) yk
    have hrat : |c k - c (k + 1)| / c k = |1 - c (k + 1) / c k| := by
      calc |c k - c (k + 1)| / c k
          = |c k - c (k + 1)| / |c k| := by rw [abs_of_pos (hc k)]
        _ = |(c k - c (k + 1)) / c k| := (abs_div _ _).symm
        _ = |1 - c (k + 1) / c k| := by rw [sub_div, div_self (hc k).ne']
    rwa [hrat] at hbound
  have hy_succ : ‖yk - J (k + 1) yk‖ ≤ (1 + |1 - c (k + 1) / c k|) * u k := by
    have htri : ‖yk - J (k + 1) yk‖ ≤ ‖yk - J k yk‖ + ‖J k yk - J (k + 1) yk‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (yk - J k yk) (J k yk - J (k + 1) yk)
    have h1 : ‖yk - J (k + 1) yk‖ ≤ (1 + |1 - c (k + 1) / c k|) * ‖yk - J k yk‖ := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hy_k (by positivity))
  have hid_ne : IsNonexpansiveOn Set.univ (fun z : H ↦ z - J (k + 1) z) :=
    (Optimization.isFirmlyNonexpansiveOn_sub_id_iff.mpr
      (Optimization.isFirmlyNonexpansiveOn_univ_iff.mpr
        (hA.isFirmlyNonexpansive_resolvent (hc (k + 1))))).isNonexpansiveOn
  have hx_yk : ‖(x (k + 1) - J (k + 1) (x (k + 1))) - (yk - J (k + 1) yk)‖ ≤ η k * ‖e k‖ := by
    have hne := hid_ne (Set.mem_univ (x (k + 1))) (Set.mem_univ yk)
    have hdiff : x (k + 1) - yk = η k • e k := by
      change gppaIter A c lam η e x₀ (k + 1) - gppaExactStep A c lam η e x₀ k = η k • e k
      rw [gppaIter_succ_eq, gppaExactStep_apply, add_sub_cancel_left]
    exact hne.trans_eq (by rw [hdiff, norm_smul_of_nonneg (hη k)])
  have htri_final : u (k + 1) ≤ ‖yk - J (k + 1) yk‖ +
      ‖(x (k + 1) - J (k + 1) (x (k + 1))) - (yk - J (k + 1) yk)‖ := by
    calc ‖x (k + 1) - J (k + 1) (x (k + 1))‖
        = ‖(yk - J (k + 1) yk) + ((x (k + 1) - J (k + 1) (x (k + 1))) - (yk - J (k + 1) yk))‖ := by
          abel_nf
      _ ≤ ‖yk - J (k + 1) yk‖ +
          ‖(x (k + 1) - J (k + 1) (x (k + 1))) - (yk - J (k + 1) yk)‖ := norm_add_le _ _
  linarith

/-- Strong vanishing $x_k - J_{c_k A} x_k \to 0$ along GPPA when
$\mathrm{zer}\, A \neq \varnothing$, $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$,
$\sum_{k=0}^\infty |1 - c_{k+1} / c_k| < \infty$, and
$\sum_{k=0}^\infty \lambda_k (2 - \lambda_k) = \infty$. -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_not_summable {A : H → Set H} {c lam η : ℕ → ℝ}
    {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖))
    (hc_sum : Summable (fun k ↦ |1 - c (k + 1) / c k|))
    (hdiv : ¬ Summable (fun k ↦ lam k * (2 - lam k))) :
    Tendsto (fun k ↦ gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)) atTop (𝓝 0) := by
  obtain ⟨l, hl0, hl_lim⟩ :=
    exists_tendsto_norm_gppaIter_sub_resolvent x₀ hA hc hlam hη he_sum hc_sum
  have hfix : (⋂ k, Function.fixedPoints (MonotoneOperator.resolvent A (c k))).Nonempty :=
    (hA.iInter_fixedPoints_resolvent hc).symm ▸ hzer
  have hw_sum : Summable (fun k ↦ lam k * (2 - lam k) *
      ‖gppaIter A c lam η e x₀ k -
        MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)‖ ^ 2) := by
    have hs := summable_km_residual_weighted_sq (α := fun _ ↦ (1 / 2 : ℝ)) e x₀
      (fun k ↦ mem_Icc_inv_half (hlam k)) hη (fun k ↦ isAveragedOn_half_resolvent hA (hc k))
      hfix he_sum
    simpa only [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, gppaIter_def] using hs
  have hl_eq : l = 0 := by
    rcases hl0.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      obtain ⟨K, hK⟩ := eventually_atTop.mp <|
        (hl_lim.eventually (eventually_gt_nhds (half_lt_self hpos))).mono fun _ hk ↦ hk.le
      have hlam_sum : Summable (fun k ↦ lam k * (2 - lam k)) := by
        rw [← summable_nat_add_iff K]
        refine Summable.of_nonneg_of_le
          (fun m ↦ mul_nonneg (hlam (m + K)).1 (sub_nonneg.mpr (hlam (m + K)).2))
          (fun m ↦ ?_)
          (((summable_nat_add_iff K).mpr hw_sum).mul_left (((l / 2) ^ 2)⁻¹))
        have hu_ge : (l / 2) ^ 2 ≤ ‖gppaIter A c lam η e x₀ (m + K) -
            MonotoneOperator.resolvent A (c (m + K)) (gppaIter A c lam η e x₀ (m + K))‖ ^ 2 :=
          pow_le_pow_left₀ (half_pos hpos).le (hK (m + K) (Nat.le_add_left K m)) 2
        have hmul := mul_le_mul_of_nonneg_left hu_ge
          (mul_nonneg (hlam (m + K)).1 (sub_nonneg.mpr (hlam (m + K)).2))
        exact (le_inv_mul_iff₀ (sq_pos_of_pos (half_pos hpos))).mpr (by linarith)
      exact hdiv hlam_sum
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hl_eq ▸ hl_lim)

/-- Weak sequential cluster-point inclusion $\Omega((x_k)) \subseteq \mathrm{zer}\, A$ for any
sequence $x : \mathbb{N} \to H$ satisfying $\|x_k - J_{c_k A} x_k\| \to 0$ with
$\inf_{k \in \mathbb{N}} c_k > 0$. -/
theorem weakSeqClusterSet_subset_zeroSet_of_tendsto_sub_resolvent {A : H → Set H} {c : ℕ → ℝ}
    {x : ℕ → H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (hres : Tendsto (fun k ↦ ‖x k - MonotoneOperator.resolvent A (c k) (x k)‖) atTop (𝓝 0)) :
    Optimization.weakSeqClusterSet x ⊆ MonotoneOperator.zeroSet A := by
  rintro z hz
  rw [Optimization.mem_weakSeqClusterSet_iff] at hz
  obtain ⟨φ, hφ, hweak_x⟩ := hz
  let y : ℕ → H := fun n ↦ MonotoneOperator.resolvent A (c (φ n)) (x (φ n))
  let u : ℕ → H := fun n ↦ (c (φ n))⁻¹ • (x (φ n) - y n)
  have hres_φ : Tendsto (fun n ↦ ‖x (φ n) - y n‖) atTop (𝓝 0) := hres.comp hφ.tendsto_atTop
  have hdiff_zero : Tendsto (fun n ↦ x (φ n) - y n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hres_φ
  have hweak_y : Tendsto (fun n ↦ toWeakSpace ℝ H (y n)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hfx := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_x) f
    have hf_diff : Tendsto (fun n ↦ f (x (φ n) - y n)) atTop (𝓝 (f 0)) :=
      (f.continuous.tendsto 0).comp hdiff_zero
    rw [map_zero] at hf_diff
    have hsub := hfx.sub hf_diff
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by rw [map_sub, sub_sub_cancel]
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hres_φ.const_mul (⨅ i, c i)⁻¹)
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (hc (φ n)).le)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hc_inf (ciInf_le hc_bdd (φ n))) (norm_nonneg _)
  exact hA.mem_of_tendsto_toWeakSpace_of_tendsto hweak_y hu_zero fun n ↦
    hA.sub_resolvent_mem (hc (φ n)) (x (φ n))

/-- Weak convergence of GPPA to a zero $x^* \in \mathrm{zer}\, A$ when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\inf_{k \in \mathbb{N}} c_k > 0$, and
$\lim_{k \to \infty} \|x_k - J_{c_k A} x_k\| = 0$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_tendsto_sub_resolvent {A : H → Set H}
    {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hc_inf : 0 < ⨅ k, c k)
    (hres : Tendsto (fun k ↦ ‖gppaIter A c lam η e x₀ k -
      MonotoneOperator.resolvent A (c k) (gppaIter A c lam η e x₀ k)‖) atTop (𝓝 0)) :
    ∃ xStar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (gppaIter A c lam η e x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  refine (Optimization.exists_mem_and_tendsto_toWeakSpace_iff_weakSeqClusterSet_subset hzer
    fun z hz ↦ ?_).mpr
    (weakSeqClusterSet_subset_zeroSet_of_tendsto_sub_resolvent hA hc hc_inf hres)
  obtain ⟨l, -, hl⟩ := exists_tendsto_norm_gppaIter_sub x₀ hA hc hlam hη he_sum hz
  exact ⟨l, hl⟩

/-- Weak convergence of GPPA to a zero $x^* \in \mathrm{zer}\, A$ when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\inf_{k \in \mathbb{N}} c_k > 0$,
$\sum_{k=0}^\infty \lambda_k (2 - \lambda_k) = \infty$, and
$\sum_{k=0}^\infty |1 - c_{k+1} / c_k| < \infty$. -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_not_summable {A : H → Set H}
    {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hc_inf : 0 < ⨅ k, c k)
    (hdiv : ¬ Summable (fun k ↦ lam k * (2 - lam k)))
    (hc_sum : Summable (fun k ↦ |1 - c (k + 1) / c k|)) :
    ∃ xStar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (gppaIter A c lam η e x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hres := tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_gppaIter_sub_resolvent_zero_of_not_summable x₀ hA hzer hc hlam hη he_sum hc_sum hdiv)
  exact exists_mem_zeroSet_and_tendsto_toWeakSpace_of_tendsto_sub_resolvent x₀ hA hzer hc hlam hη
    he_sum hc_inf hres

/-- Weak convergence of GPPA to a zero $x^* \in \mathrm{zer}\, A$ when
$\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$, $\inf_{k \in \mathbb{N}} c_k > 0$,
$\liminf_{k \to \infty} \lambda_k > 0$, and $\limsup_{k \to \infty} \lambda_k < 2$ in `EReal`
(without requiring summability of $|1 - c_{k+1} / c_k|$). -/
theorem exists_mem_zeroSet_and_tendsto_toWeakSpace_of_liminf_limsup {A : H → Set H}
    {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hc_inf : 0 < ⨅ k, c k)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop < 2) :
    ∃ xStar ∈ MonotoneOperator.zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (gppaIter A c lam η e x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  exists_mem_zeroSet_and_tendsto_toWeakSpace_of_tendsto_sub_resolvent x₀ hA hzer hc hlam hη he_sum
    hc_inf
    (summable_norm_sub_resolvent_sq_of_liminf_limsup x₀ hA hzer hc hlam hη he_sum
      hlam_liminf hlam_limsup).2

end HilbertWeakConvergence

section FiniteDimensionalStrongConvergence

/-- Strong convergence of GPPA to a zero $x^* \in \mathrm{zer}\, A$ on any finite-dimensional real
inner product space $H$ when $\sum_{k=0}^\infty \eta_k \|e_k\| < \infty$,
$\inf_{k \in \mathbb{N}} c_k > 0$, $\liminf_{k \to \infty} \lambda_k > 0$, and
$\limsup_{k \to \infty} \lambda_k < 2$ in `EReal`. -/
theorem exists_mem_zeroSet_and_tendsto_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {A : H → Set H} {c lam η : ℕ → ℝ} {e : ℕ → H} (x₀ : H)
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hzer : (MonotoneOperator.zeroSet A).Nonempty)
    (hc : ∀ k, 0 < c k) (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2) (hη : ∀ k, 0 ≤ η k)
    (he_sum : Summable (fun k ↦ η k * ‖e k‖)) (hc_inf : 0 < ⨅ k, c k)
    (hlam_liminf : (0 : EReal) < Filter.liminf (fun k ↦ (lam k : EReal)) atTop)
    (hlam_limsup : Filter.limsup (fun k ↦ (lam k : EReal)) atTop < 2) :
    ∃ xStar ∈ MonotoneOperator.zeroSet A,
      Tendsto (gppaIter A c lam η e x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar, hweak⟩ :=
    exists_mem_zeroSet_and_tendsto_toWeakSpace_of_liminf_limsup x₀ hA hzer hc hlam hη he_sum
      hc_inf hlam_liminf hlam_limsup
  refine ⟨xStar, hxStar, ?_⟩
  obtain ⟨w, b, -⟩ := exists_orthonormalBasis ℝ H
  let x := gppaIter A c lam η e x₀
  have hsum_s : ∀ s : Finset w,
      Tendsto (fun k ↦ ∑ i ∈ s, ⟪b i, x k - xStar⟫_ℝ ^ 2) atTop (𝓝 0) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      simp only [Finset.sum_cons]
      have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ (b i))
      have hdiff : Tendsto (fun k ↦ ⟪b i, x k - xStar⟫_ℝ) atTop (𝓝 0) := by
        simpa [inner_sub_right] using hf.sub_const ⟪b i, xStar⟫_ℝ
      simpa using (hdiff.pow 2).add ih
  have hnorm_sq : Tendsto (fun k ↦ ‖x k - xStar‖ ^ 2) atTop (𝓝 0) :=
    (hsum_s Finset.univ).congr fun k ↦ b.sum_sq_inner_right (x k - xStar)
  have hnorm : Tendsto (fun k ↦ ‖x k - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end FiniteDimensionalStrongConvergence

end WeakAndStrongConvergence

end Papers.arxiv_2203_10720
