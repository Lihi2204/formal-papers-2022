module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2205_06515.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Preliminaries: Information Vectors, Local KL Approximation, and Proposition 1 Calculus

This module formalizes Section II (`\label{sec:2}`) and the deterministic calculus core of
Appendix A (`\label{app:2}`) of Xinyi Tong, Jian Xu, and Shao-Lun Huang, *"An Information-theoretic
Method for Collaborative Distributed Learning with Limited Communication"* (`arXiv:2205.06515v1`),
building on `Papers.«arxiv-2205.06515».Defs` under standard Lean axioms. Gaussian-measure
expectation asymptotics for Proposition 1 and the single-node baseline EPR are formalized in
`Papers.«arxiv-2205.06515».GaussianEPR`.

## Main declarations

- Information vectors & empirical distributions (Section II-A, eqs. (2)–(5)): `infoVec_self`,
  `distFromInfoVec_infoVec`, `infoVec_distFromInfoVec`, `sum_sq_refInfoVec`,
  `dotProduct_refInfoVec_infoVec`, `dotProduct_refInfoVec_sub_infoVec_eq_zero`,
  `isDistribution_empDist`, `statMatrix_mulVec_infoVec`, `statMatrix_mulVec_empInfoVec`.
- Local KL approximation (`\label{eq:lc}`) & Gaussian density (`\label{eq:gau}`):
  `chiSqInfoDist_eq_sum_sq_sub_div`, `abs_discreteKLDiv_sub_half_chiSqInfoDist_le`,
  `abs_discreteKLDiv_sub_half_chiSqInfoDist_le_eps_cube`,
  `gaussianInfoDensity_eq_prod_gaussianPDFReal`, `gaussianInfoDensity_pos`,
  `gaussianInfoDensity_le_self`.
- EPR norm matrix & calculus proof of Proposition 1 (`\label{lem:2}`, `\label{app:2}`):
  `eprNormMatrix_eq_mul_covariancePseudoInverse_mul_transpose`, `posSemidef_eprNormMatrix`,
  `isSymm_eprNormMatrix`, `popRisk_eq_dotProduct_refInfoVec`, `perturbedRisk_eq_dotProduct_infoVec`,
  `refInfoVec_vecMul_weightedGradMatrix`, `posSemidef_expectedHessian`, `eprQuadraticForm_nonneg`,
  `secondOrderRisk_firstOrderParamShift_eq_eprNormMatrix`, `fderiv_popRisk_eq_sum`,
  `sum_smul_lossGrad_eq_zero_of_isLocalMin`, `lossEPRNormMatrix_mulVec_refInfoVec`,
  `popRisk_sub_secondOrder_isLittleO`, `ermEstimator_sub_firstOrderParamShift_isLittleO`,
  `proposition1_excessPopRisk_isLittleO`, `proposition1_excessPopRisk_isLittleO_of_isLocalMin`.
- Non-vacuity witness: `exists_posDistribution_localKL_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06515

open Asymptotics Filter Finset Matrix Topology

/-! ### Information vectors and empirical distributions -/

section InformationVectors

variable {X : Type*}

/-- The information vector of the reference distribution $P$ itself is $\boldsymbol{\phi}^*$. -/
theorem infoVec_self {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) : infoVec P P = refInfoVec P := by
  ext x
  rw [infoVec_apply, refInfoVec_apply]
  by_cases h0 : Real.sqrt (P x) = 0
  · simp [h0]
  · exact (div_eq_iff h0).mpr (Real.mul_self_sqrt (hP x)).symm

/-- Reconstructing a distribution from its information vector recovers $Q$ when $P > 0$. -/
@[simp]
theorem distFromInfoVec_infoVec {P : X → ℝ} (hP : ∀ x, 0 < P x) (Q : X → ℝ) :
    distFromInfoVec P (infoVec P Q) = Q := by
  ext x
  simp [distFromInfoVec_apply, infoVec_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hP x)).ne']

/-- Taking the information vector of a reconstructed distribution recovers $\boldsymbol{\phi}$. -/
@[simp]
theorem infoVec_distFromInfoVec {P : X → ℝ} (hP : ∀ x, 0 < P x) (φ : X → ℝ) :
    infoVec P (distFromInfoVec P φ) = φ := by
  ext x
  simp [infoVec_apply, distFromInfoVec_apply, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hP x)).ne']

variable [Fintype X]

/-- The squared Euclidean norm of $\boldsymbol{\phi}^*$ equals $1$ for any positive distribution. -/
theorem sum_sq_refInfoVec {P : X → ℝ} (hP : IsPosDistribution P) :
    ∑ x, refInfoVec P x ^ 2 = 1 := by
  have hsq : ∀ x, refInfoVec P x ^ 2 = P x := fun x ↦ by
    rw [refInfoVec_apply]; exact Real.sq_sqrt (hP.nonneg x)
  simp_rw [hsq]; exact hP.sum_eq_one

/-- The inner product $\langle \boldsymbol{\phi}^*, \boldsymbol{\phi} \rangle = \sum_x Q(x)$. -/
theorem dotProduct_refInfoVec_infoVec {P : X → ℝ} (hP : ∀ x, 0 < P x) (Q : X → ℝ) :
    refInfoVec P ⬝ᵥ infoVec P Q = ∑ x, Q x := by
  simp only [dotProduct, refInfoVec_apply, infoVec_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ (Q x) (Real.sqrt_pos.mpr (hP x)).ne'

/-- The perturbation $\boldsymbol{\phi} - \boldsymbol{\phi}^*$ is orthogonal to
$\boldsymbol{\phi}^*$ whenever $\sum_x Q(x) = 1$. -/
theorem dotProduct_refInfoVec_sub_infoVec_eq_zero {P Q : X → ℝ}
    (hP : IsPosDistribution P) (hQ : ∑ x, Q x = 1) :
    refInfoVec P ⬝ᵥ (infoVec P Q - refInfoVec P) = 0 := by
  rw [dotProduct_sub, dotProduct_refInfoVec_infoVec hP.pos, hQ]
  have hself : refInfoVec P ⬝ᵥ refInfoVec P = 1 := by
    simpa [dotProduct, sq] using sum_sq_refInfoVec hP
  rw [hself, sub_self]

/-- The empirical distribution of $n > 0$ samples is a probability distribution on $\mathcal{X}$. -/
theorem isDistribution_empDist [DecidableEq X] {n : ℕ} (hn : 0 < n) (samples : Fin n → X) :
    IsDistribution (empDist samples) := by
  rw [isDistribution_iff]
  refine ⟨fun x ↦ by rw [empDist_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [empDist_def, ← Finset.sum_div]
  have hcard :
      (∑ x : X, ((Finset.univ.filter fun j : Fin n ↦ samples j = x).card : ℝ)) = (n : ℝ) := by
    norm_cast
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise
        (f := samples) (s := Finset.univ) (t := Finset.univ) (fun j _ ↦ Finset.mem_univ _)).symm
  rw [hcard, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- The matrix-vector product $\boldsymbol{F}_i \boldsymbol{\phi}$ equals $\sum_x Q(x)
\boldsymbol{f}_i(x)$. -/
theorem statMatrix_mulVec_infoVec {m : ℕ} {P : X → ℝ} (hP : ∀ x, 0 < P x)
    (f : X → Fin m → ℝ) (Q : X → ℝ) :
    statMatrix P f *ᵥ infoVec P Q = fun r ↦ ∑ x, Q x * f x r := by
  ext r
  simp only [mulVec, dotProduct, statMatrix_apply, infoVec_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsqrt : Real.sqrt (P x) ≠ 0 := (Real.sqrt_pos.mpr (hP x)).ne'
  calc
    Real.sqrt (P x) * f x r * (Q x / Real.sqrt (P x))
      = (Real.sqrt (P x) * (Q x / Real.sqrt (P x))) * f x r := by ring
    _ = Q x * f x r := by rw [mul_div_cancel₀ (Q x) hsqrt]

/-- Applying $\boldsymbol{F}_i$ to $\hat{\boldsymbol{\phi}}_i$ yields the empirical expectation
$\sum_x \hat{P}_X^{(i)}(x) \boldsymbol{f}_i(x)$. -/
theorem statMatrix_mulVec_empInfoVec [DecidableEq X] {m n : ℕ} {P : X → ℝ}
    (hP : ∀ x, 0 < P x) (f : X → Fin m → ℝ) (samples : Fin n → X) :
    statMatrix P f *ᵥ empInfoVec P samples = fun r ↦ ∑ x, empDist samples x * f x r := by
  rw [empInfoVec_def]
  exact statMatrix_mulVec_infoVec hP f (empDist samples)

end InformationVectors

/-! ### Local KL divergence approximation and Gaussian likelihood -/

section LocalKLAndGaussian

variable {X : Type*} [Fintype X]

/-- For $P > 0$, $\|\boldsymbol{\phi} - \boldsymbol{\phi}^*\|^2 = \sum_x (Q(x) - P(x))^2 / P(x)$. -/
theorem chiSqInfoDist_eq_sum_sq_sub_div {P : X → ℝ} (hP : ∀ x, 0 < P x) (Q : X → ℝ) :
    chiSqInfoDist P Q = ∑ x, (Q x - P x) ^ 2 / P x := by
  simp only [chiSqInfoDist_def, infoVec_apply, refInfoVec_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpos : 0 < P x := hP x
  have hsub : Q x / Real.sqrt (P x) - Real.sqrt (P x) = (Q x - P x) / Real.sqrt (P x) := by
    rw [sub_div]; congr 1
    exact (eq_div_iff (Real.sqrt_pos.mpr hpos).ne').mpr (Real.mul_self_sqrt hpos.le)
  rw [hsub, div_pow, Real.sq_sqrt hpos.le]

/-- Scalar logarithmic remainder bound: $|(1 + u)\log(1 + u) - u - u^2 / 2| \le |u|^3 / 3$ for
$u \ge -1/2$. -/
private lemma abs_one_add_mul_log_sub_quad_le {u : ℝ} (hu : -1 / 2 ≤ u) :
    |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| ≤ |u| ^ 3 / 3 := by
  have hlog_ge : ∀ t : ℝ, -1 / 2 ≤ t → -t ^ 2 ≤ Real.log (1 + t) - t := by
    intro t ht
    let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2
    have hdf : ∀ s : ℝ, -1 / 2 ≤ s → HasDerivAt f (s * (1 + 2 * s) / (1 + s)) s := fun s hs ↦ by
      have hs_pos : 0 < 1 + s := by linarith
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 s := hasDerivAt_id s
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + s)) s :=
        (hid.const_add 1).log hs_pos.ne'
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (h1.fun_sub hid).fun_add h3 using 1
      field_simp [hs_pos.ne']; ring
    have hf0 : f 0 = 0 := by simp [f]
    by_cases ht0 : 0 ≤ t
    · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (hdf s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs ↦
          (hdf s (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(hdf s (by linarith [hs'.1])).deriv]
          exact div_nonneg (mul_nonneg hs'.1 (by linarith [hs'.1])) (by linarith [hs'.1])
      have := hm (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
      linarith [this, hf0]
    · push Not at ht0
      have ha := antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        (fun s hs ↦ (hdf s (by linarith [hs.1])).continuousAt.continuousWithinAt)
        (fun s hs ↦
          (hdf s (by linarith [(interior_subset hs).1])).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' := interior_subset hs
          rw [(hdf s (by linarith [hs'.1])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hs'.2 (by linarith [hs'.1])) (by linarith [hs'.1])
      have := ha (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0.le
      linarith [this, hf0]
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / 2
  have hdg : ∀ t : ℝ, -1 / 2 ≤ t → HasDerivAt g (Real.log (1 + t) - t) t := fun t ht ↦ by
    have ht_pos : 0 < 1 + t := by linarith
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hd_id : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := hid.const_add 1
    have hd_prod := hd_id.fun_mul (hd_id.log ht_pos.ne')
    have hd_quad : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    convert (hd_prod.fun_sub hid).fun_sub hd_quad using 1
    rw [mul_one_div_cancel ht_pos.ne']; ring
  let h : ℝ → ℝ := fun t ↦ g t + t ^ 3 / 3
  have hdh : ∀ t : ℝ, -1 / 2 ≤ t → HasDerivAt h (Real.log (1 + t) - t + t ^ 2) t := fun t ht ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    exact (hdg t ht).fun_add hc
  have hg_anti : AntitoneOn g (Set.Ici (-1 / 2 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : -1 / 2 ≤ t := interior_subset ht
        rw [(hdg t ht').deriv]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)]
  have hh_mono : MonotoneOn h (Set.Ici (-1 / 2 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht ↦ (hdh t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdh t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' : -1 / 2 ≤ t := interior_subset ht
        rw [(hdh t ht').deriv]; linarith [hlog_ge t ht']
  have hg0 : g 0 = 0 := by simp [g]
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have h0mem : (0 : ℝ) ∈ Set.Ici (-1 / 2 : ℝ) := by norm_num
  by_cases hu0 : 0 ≤ u
  · have h1 : g u ≤ 0 := by rw [← hg0]; exact hg_anti h0mem hu hu0
    have h2 : 0 ≤ g u + u ^ 3 / 3 := by simpa [h, hh0] using hh_mono h0mem hu hu0
    dsimp only [g] at h1 h2
    rw [abs_of_nonneg hu0]; exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg u]⟩
  · push Not at hu0
    have h1 : 0 ≤ g u := by rw [← hg0]; exact hg_anti hu h0mem hu0.le
    have h2 : g u + u ^ 3 / 3 ≤ 0 := by simpa [h, hh0] using hh_mono hu h0mem hu0.le
    dsimp only [g] at h1 h2
    rw [abs_of_neg hu0]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg u], by ring_nf at h2 ⊢; linarith⟩

/-- Second-order local Taylor approximation of `InformationTheory.discreteKLDiv` (eq. (4)
`\label{eq:lc}`): when $P > 0$, $\sum_x Q(x) = 1$, and $|Q(x) - P(x)| \le P(x) / 2$,
$$\left|D(Q \| P) - \frac{1}{2} \|\boldsymbol{\phi} - \boldsymbol{\phi}^*\|^2\right|
\le \frac{1}{3} \sum_{x \in \mathcal{X}} \frac{|Q(x) - P(x)|^3}{P(x)^2}.$$ -/
theorem abs_discreteKLDiv_sub_half_chiSqInfoDist_le {P Q : X → ℝ}
    (hP : IsPosDistribution P) (hQ_sum : ∑ x, Q x = 1)
    (hlocal : ∀ x, |Q x - P x| ≤ P x / 2) :
    |InformationTheory.discreteKLDiv Q P - (1 / 2) * chiSqInfoDist P Q| ≤
      (1 / 3) * ∑ x, |Q x - P x| ^ 3 / P x ^ 2 := by
  let u : X → ℝ := fun x ↦ (Q x - P x) / P x
  have hQu : ∀ x, Q x = P x * (1 + u x) := fun x ↦ by
    have hPx := hP.ne_zero x; dsimp [u]; field_simp [hPx]; ring
  have hQdiv : ∀ x, Q x / P x = 1 + u x := fun x ↦ by
    rw [hQu x, mul_div_cancel_left₀ _ (hP.ne_zero x)]
  have hsum_u : ∑ x, P x * u x = 0 := by
    have : (∑ x, P x * u x) = ∑ x, (Q x - P x) :=
      Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ (Q x - P x) (hP.ne_zero x)
    rw [this, Finset.sum_sub_distrib, hQ_sum, hP.sum_eq_one, sub_self]
  have hchi : (1 / 2) * chiSqInfoDist P Q = ∑ x, P x * (u x ^ 2 / 2) := by
    rw [chiSqInfoDist_eq_sum_sq_sub_div hP.pos, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      have hPx := hP.ne_zero x; dsimp [u]; field_simp [hPx]
  have hdiff : InformationTheory.discreteKLDiv Q P - (1 / 2) * chiSqInfoDist P Q =
      ∑ x, P x * ((1 + u x) * Real.log (1 + u x) - u x - u x ^ 2 / 2) := by
    calc
      InformationTheory.discreteKLDiv Q P - (1 / 2) * chiSqInfoDist P Q
        = (∑ x, Q x * Real.log (Q x / P x)) - (∑ x, P x * u x) - ∑ x, P x * (u x ^ 2 / 2) := by
          rw [InformationTheory.discreteKLDiv_eq_sum, hchi, hsum_u, sub_zero]
      _ = ∑ x, (Q x * Real.log (Q x / P x) - P x * u x - P x * (u x ^ 2 / 2)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ x, P x * ((1 + u x) * Real.log (1 + u x) - u x - u x ^ 2 / 2) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hQdiv x, hQu x]; ring
  rw [hdiff]
  calc
    |∑ x, P x * ((1 + u x) * Real.log (1 + u x) - u x - u x ^ 2 / 2)|
      ≤ ∑ x, |P x * ((1 + u x) * Real.log (1 + u x) - u x - u x ^ 2 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, P x * |(1 + u x) * Real.log (1 + u x) - u x - u x ^ 2 / 2| :=
        Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_pos (hP.pos x)]
    _ ≤ ∑ x, P x * (|u x| ^ 3 / 3) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (abs_one_add_mul_log_sub_quad_le <| by
            have := (abs_le.mp (hlocal x)).1
            dsimp [u]; rw [le_div_iff₀ (hP.pos x)]; linarith)
          (hP.nonneg x)
    _ = (1 / 3) * ∑ x, |Q x - P x| ^ 3 / P x ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hPx := hP.ne_zero x
        dsimp [u]; rw [abs_div, abs_of_pos (hP.pos x), div_pow]; field_simp [hPx]

/-- Uniform $\epsilon$-regime KL divergence approximation: if $|Q(x) - P(x)| \le \epsilon \le
P(x) / 2$ for all $x$ with $\sum_x Q(x) = 1$, then
$|D(Q \| P) - \frac{1}{2} \|\boldsymbol{\phi} - \boldsymbol{\phi}^*\|^2| \le
(\frac{1}{3} \sum_x P(x)^{-2}) \epsilon^3$. -/
theorem abs_discreteKLDiv_sub_half_chiSqInfoDist_le_eps_cube {P Q : X → ℝ} {ε : ℝ}
    (hP : IsPosDistribution P) (hQ_sum : ∑ x, Q x = 1)
    (hε_bound : ∀ x, |Q x - P x| ≤ ε) (hε_half : ∀ x, ε ≤ P x / 2) :
    |InformationTheory.discreteKLDiv Q P - (1 / 2) * chiSqInfoDist P Q| ≤
      ((1 / 3) * ∑ x, (1 / P x ^ 2)) * ε ^ 3 := by
  refine (abs_discreteKLDiv_sub_half_chiSqInfoDist_le hP hQ_sum
    fun x ↦ (hε_bound x).trans (hε_half x)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hε_bound x) 3) (sq_nonneg _)

/-- For $n > 0$, `gaussianInfoDensity` (eq. (9) `\label{eq:gau}`) factors as the product of
coordinatewise `ProbabilityTheory.gaussianPDFReal` densities with mean $\boldsymbol{\phi}^*(x)$
and variance $n^{-1}$. -/
theorem gaussianInfoDensity_eq_prod_gaussianPDFReal {n : ℝ} (hn : 0 < n) (φStar φ : X → ℝ) :
    gaussianInfoDensity n φStar φ =
      ∏ x : X, ProbabilityTheory.gaussianPDFReal (φStar x) (Real.toNNReal n⁻¹) (φ x) := by
  have hcast : ((Real.toNNReal n⁻¹ : NNReal) : ℝ) = n⁻¹ :=
    Real.coe_toNNReal n⁻¹ (inv_nonneg.mpr hn.le)
  have hbase_pos : 0 < 2 * Real.pi / n := div_pos (by positivity) hn
  simp only [ProbabilityTheory.gaussianPDFReal_def, hcast, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum, gaussianInfoDensity_def]
  congr 1
  · have hsqrt : (Real.sqrt (2 * Real.pi * n⁻¹))⁻¹ = (2 * Real.pi / n) ^ (-(1 / 2 : ℝ)) := by
      rw [← div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hbase_pos.le]
    rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]; congr 1; ring
  · congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by have hn' := hn.ne'; field_simp [hn']

/-- The Gaussian density `gaussianInfoDensity` is strictly positive for $n > 0$. -/
theorem gaussianInfoDensity_pos {n : ℝ} (hn : 0 < n) (φStar φ : X → ℝ) :
    0 < gaussianInfoDensity n φStar φ := by
  rw [gaussianInfoDensity_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (by positivity) hn) _) (Real.exp_pos _)

/-- The Gaussian density `gaussianInfoDensity` attains its maximum at $\boldsymbol{\phi}^*$. -/
theorem gaussianInfoDensity_le_self {n : ℝ} (hn : 0 < n) (φStar φ : X → ℝ) :
    gaussianInfoDensity n φStar φ ≤ gaussianInfoDensity n φStar φStar := by
  simp only [gaussianInfoDensity_def, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (Real.rpow_pos_of_pos (div_pos (by positivity) hn) _).le ?_
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ x, (φ x - φStar x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

end LocalKLAndGaussian

/-! ### Algebraic properties of the EPR norm matrix -/

section AlgebraicEPR

variable {X : Type*} {D : ℕ}

/-- Factorization $\mathbf{H} =
(\nabla_{\boldsymbol{\theta}} \boldsymbol{l}(\boldsymbol{\theta}^*))
\boldsymbol{\Theta}^\dagger
(\nabla_{\boldsymbol{\theta}} \boldsymbol{l}(\boldsymbol{\theta}^*))^{\mathrm{T}}$. -/
theorem eprNormMatrix_eq_mul_covariancePseudoInverse_mul_transpose
    {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) (gradL : X → Fin D → ℝ) (Θ : Matrix (Fin D) (Fin D) ℝ) :
    eprNormMatrix P gradL Θ =
      weightedGradMatrix P gradL * Θ.covariancePseudoInverse *
        (weightedGradMatrix P gradL).transpose := by
  ext x₁ x₂
  simp only [eprNormMatrix_apply, Matrix.mul_apply, weightedGradMatrix_apply,
    Matrix.transpose_apply, dotProduct, mulVec]
  rw [Real.sqrt_mul (hP x₁), Finset.mul_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₂ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ by ring

/-- The EPR norm matrix $\mathbf{H}$ is positive semidefinite for any nonnegative $P$. -/
theorem posSemidef_eprNormMatrix [Finite X] {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (gradL : X → Fin D → ℝ) (Θ : Matrix (Fin D) (Fin D) ℝ) :
    (eprNormMatrix P gradL Θ).PosSemidef := by
  cases nonempty_fintype X
  rw [eprNormMatrix_eq_mul_covariancePseudoInverse_mul_transpose hP]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Θ.posSemidef_covariancePseudoInverse.mul_mul_conjTranspose_same (weightedGradMatrix P gradL)

/-- The EPR norm matrix $\mathbf{H}$ is symmetric for any nonnegative $P$. -/
theorem isSymm_eprNormMatrix [Finite X] {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (gradL : X → Fin D → ℝ) (Θ : Matrix (Fin D) (Fin D) ℝ) :
    (eprNormMatrix P gradL Θ).IsSymm :=
  (posSemidef_eprNormMatrix hP gradL Θ).isHermitian

variable [Fintype X]

/-- The population risk equals
$\boldsymbol{\phi}^{*\mathrm{T}} \boldsymbol{l}(\boldsymbol{\theta})$. -/
theorem popRisk_eq_dotProduct_refInfoVec {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) :
    popRisk P l θ = refInfoVec P ⬝ᵥ weightedLossVec P l θ := by
  simp only [popRisk_def, dotProduct, refInfoVec_apply, weightedLossVec_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP x)]

/-- The perturbed risk with respect to $Q$ equals $\boldsymbol{\phi}^{\mathrm{T}}
\boldsymbol{l}(\boldsymbol{\theta})$. -/
theorem perturbedRisk_eq_dotProduct_infoVec {P : X → ℝ} (hP : ∀ x, 0 < P x) (Q : X → ℝ)
    (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) :
    perturbedRisk Q l θ = infoVec P Q ⬝ᵥ weightedLossVec P l θ := by
  simp only [perturbedRisk_def, dotProduct, infoVec_apply, weightedLossVec_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsqrt := (Real.sqrt_pos.mpr (hP x)).ne'
  calc
    Q x * l x θ = (Q x / Real.sqrt (P x) * Real.sqrt (P x)) * l x θ := by
      rw [div_mul_cancel₀ (Q x) hsqrt]
    _ = Q x / Real.sqrt (P x) * (Real.sqrt (P x) * l x θ) := by ring

/-- Left-multiplying `weightedGradMatrix` by $\boldsymbol{\phi}^{*\mathrm{T}}$ gives
$\sum_x P(x) \nabla_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}^*)$. -/
theorem refInfoVec_vecMul_weightedGradMatrix {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (gradL : X → Fin D → ℝ) :
    refInfoVec P ᵥ* weightedGradMatrix P gradL = ∑ x, P x • gradL x := by
  ext d
  simp only [vecMul, dotProduct, refInfoVec_apply, weightedGradMatrix_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP x)]

/-- Nonnegative linear combination of PSD sample Hessians yields a PSD expected Hessian. -/
theorem posSemidef_expectedHessian {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    {hessL : X → Matrix (Fin D) (Fin D) ℝ} (hHess : ∀ x, (hessL x).PosSemidef) :
    (expectedHessian P hessL).PosSemidef := by
  rw [expectedHessian_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    PosSemidef.zero (fun x _ ↦ (hHess x).smul (hP x))

/-- The EPR quadratic form $(\boldsymbol{\phi} - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(\boldsymbol{\phi} - \boldsymbol{\phi}^*)$ is nonnegative. -/
theorem eprQuadraticForm_nonneg {P : X → ℝ} (hP : ∀ x, 0 ≤ P x)
    (gradL : X → Fin D → ℝ) (Θ : Matrix (Fin D) (Fin D) ℝ) (φ : X → ℝ) :
    0 ≤ (φ - refInfoVec P) ⬝ᵥ (eprNormMatrix P gradL Θ *ᵥ (φ - refInfoVec P)) := by
  simpa using (posSemidef_eprNormMatrix hP gradL Θ).dotProduct_mulVec_nonneg (φ - refInfoVec P)

/-- Under `firstOrderParamShift`, $\frac{1}{2} \Delta\boldsymbol{\theta}^{\mathrm{T}}
\boldsymbol{\Theta} \Delta\boldsymbol{\theta} = \frac{1}{2} (\boldsymbol{\phi} -
\boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H} (\boldsymbol{\phi} - \boldsymbol{\phi}^*)$. -/
theorem secondOrderRisk_firstOrderParamShift_eq_eprNormMatrix
    {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) (gradL : X → Fin D → ℝ)
    (Θ : Matrix (Fin D) (Fin D) ℝ) (φ : X → ℝ) :
    (1 / 2 : ℝ) *
        (firstOrderParamShift P gradL Θ φ ⬝ᵥ (Θ *ᵥ firstOrderParamShift P gradL Θ φ)) =
      (1 / 2 : ℝ) *
        ((φ - refInfoVec P) ⬝ᵥ (eprNormMatrix P gradL Θ *ᵥ (φ - refInfoVec P))) := by
  congr 1
  set δφ : X → ℝ := φ - refInfoVec P
  set G : Matrix X (Fin D) ℝ := weightedGradMatrix P gradL
  set Θp : Matrix (Fin D) (Fin D) ℝ := Θ.covariancePseudoInverse
  set w : Fin D → ℝ := G.transpose *ᵥ δφ
  have hsymmΘp : Θp.transpose = Θp := Θ.posSemidef_covariancePseudoInverse.isHermitian
  rw [firstOrderParamShift_def, eprNormMatrix_eq_mul_covariancePseudoInverse_mul_transpose hP]
  change (-(Θp *ᵥ w)) ⬝ᵥ (Θ *ᵥ (-(Θp *ᵥ w))) = δφ ⬝ᵥ ((G * Θp * G.transpose) *ᵥ δφ)
  rw [mulVec_neg, neg_dotProduct_neg]
  have hΘpw : Θp *ᵥ w = w ᵥ* Θp := by rw [← vecMul_transpose, hsymmΘp]
  have hw : δφ ᵥ* G = w := by dsimp [w]; rw [mulVec_transpose]
  calc
    (Θp *ᵥ w) ⬝ᵥ (Θ *ᵥ (Θp *ᵥ w))
      = (((Θp *ᵥ w) ᵥ* Θ) ᵥ* Θp) ⬝ᵥ w := by rw [dotProduct_mulVec, dotProduct_mulVec]
    _ = (w ᵥ* (Θp * Θ * Θp)) ⬝ᵥ w := by
        rw [hΘpw, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc]
    _ = w ⬝ᵥ (Θp *ᵥ w) := by rw [Θ.covariancePseudoInverse_mul_self_mul, ← dotProduct_mulVec]
    _ = δφ ⬝ᵥ ((G * Θp * G.transpose) *ᵥ δφ) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec δφ G, hw]

end AlgebraicEPR

/-! ### Fréchet derivatives and calculus proof of Proposition 1 (`\label{lem:2}`) -/

section Proposition1Calculus

private lemma eq_sum_smul_single {D : ℕ} (v : Fin D → ℝ) :
    v = ∑ d : Fin D, v d • Pi.single d (1 : ℝ) := by
  ext d; simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_eq_dotProduct {D : ℕ} (L : (Fin D → ℝ) →L[ℝ] ℝ) (v : Fin D → ℝ) :
    L v = (fun d ↦ L (Pi.single d 1)) ⬝ᵥ v := by
  conv_lhs => rw [eq_sum_smul_single v]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma fderiv_loss_apply {X : Type*} {D : ℕ} (l : X → (Fin D → ℝ) → ℝ) (x : X)
    (θ v : Fin D → ℝ) : fderiv ℝ (l x) θ v = lossGrad l x θ ⬝ᵥ v := by
  simpa [lossGrad_def] using clm_apply_eq_dotProduct (fderiv ℝ (l x) θ) v

private lemma contDiffAt_one_lossGrad_coord {X : Type*} {D : ℕ} {l : X → (Fin D → ℝ) → ℝ}
    {x : X} {θStar : Fin D → ℝ} (hl : ContDiffAt ℝ 2 (l x) θStar) (d₁ : Fin D) :
    ContDiffAt ℝ 1 (fun θ ↦ lossGrad l x θ d₁) θStar := by
  let ev : ((Fin D → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single d₁ (1 : ℝ))
  have heq : (fun θ ↦ lossGrad l x θ d₁) = ev ∘ fderiv ℝ (l x) := by
    ext θ; simp [lossGrad_apply, ev]
  rw [heq]
  exact (ev.contDiff (n := 1)).contDiffAt.comp θStar (hl.fderiv_right (by norm_num))

private lemma hasFDerivAt_lossGrad {X : Type*} {D : ℕ} {l : X → (Fin D → ℝ) → ℝ}
    {x : X} {θStar : Fin D → ℝ} (hl : ContDiffAt ℝ 2 (l x) θStar) :
    HasFDerivAt (lossGrad l x) ((lossHess l x θStar).mulVecLin.toContinuousLinearMap) θStar := by
  have hpi : (lossHess l x θStar).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi fun d₁ ↦ fderiv ℝ (fun θ ↦ lossGrad l x θ d₁) θStar := by
    ext v d₁
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct,
      lossHess_apply, ContinuousLinearMap.pi_apply]
    exact (clm_apply_eq_dotProduct (fderiv ℝ (fun θ ↦ lossGrad l x θ d₁) θStar) v).symm
  rw [hpi, hasFDerivAt_pi]
  exact fun d₁ ↦
    ((contDiffAt_one_lossGrad_coord hl d₁).differentiableAt (by norm_num)).hasFDerivAt

private lemma abs_dotProduct_mulVec_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (∑ i, ∑ j, |A i j|) * ‖u‖ * ‖v‖ := by
  have hexp : u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * A i j * v j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  calc
    |∑ i, ∑ j, u i * A i j * v j|
      ≤ ∑ i, ∑ j, |u i * A i j * v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |A i j| * ‖u‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          have hu : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
          have hv : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
          have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg (A i j))
          have h2 := mul_le_mul h1 hv (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
          rw [mul_comm ‖u‖ |A i j|] at h2
          exact h2
    _ = (∑ i, ∑ j, |A i j|) * ‖u‖ * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma isBigO_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] {α : Type*}
    {l : Filter α} (A : Matrix ι κ ℝ) (v : α → κ → ℝ) :
    (fun a ↦ A *ᵥ v a) =O[l] v := by
  refine Asymptotics.IsBigO.of_bound (∑ i : ι, ∑ j : κ, |A i j|) (Eventually.of_forall fun a ↦ ?_)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc
    |∑ j, A i j * v a j|
      ≤ ∑ j, |A i j| * ‖v a‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (v a) j) (abs_nonneg _))
    _ = (∑ j, |A i j|) * ‖v a‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i', ∑ j, |A i' j|) * ‖v a‖ :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i' ↦ ∑ j, |A i' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)

variable {X : Type*} [Fintype X] {D : ℕ}

/-- The Fréchet derivative of `popRisk P l` at $\boldsymbol{\theta}$ equals the inner product with
$\sum_{x \in \mathcal{X}} P_X(x) \nabla_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta})$. -/
theorem fderiv_popRisk_eq_sum (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ v : Fin D → ℝ)
    (hd : ∀ x, DifferentiableAt ℝ (l x) θ) :
    fderiv ℝ (popRisk P l) θ v = (∑ x, P x • lossGrad l x θ) ⬝ᵥ v := by
  have hhas : HasFDerivAt (popRisk P l) (∑ x : X, P x • fderiv ℝ (l x) θ) θ := by
    rw [show popRisk P l = fun θ' ↦ ∑ x : X, P x * l x θ' from funext (popRisk_def P l)]
    exact HasFDerivAt.fun_sum fun x _ ↦ (hd x).hasFDerivAt.const_mul (P x)
  rw [hhas.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    fderiv_loss_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At any local minimizer $\boldsymbol{\theta}^*$ of `popRisk P l`, the expected gradient vanishes:
$\sum_x P_X(x) \nabla_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}^*) = 0$. -/
theorem sum_smul_lossGrad_eq_zero_of_isLocalMin (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ)
    (θStar : Fin D → ℝ) (hd : ∀ x, DifferentiableAt ℝ (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar) :
    ∑ x, P x • lossGrad l x θStar = 0 := by
  ext d
  have h := fderiv_popRisk_eq_sum P l θStar (Pi.single d 1) hd
  rw [hmin.fderiv_eq_zero] at h
  simpa [dotProduct_single] using h.symm

/-- At a local minimizer $\boldsymbol{\theta}^*$ of `popRisk P l`, $\boldsymbol{\phi}^*$ lies in
the kernel of `lossEPRNormMatrix P l θStar`. -/
theorem lossEPRNormMatrix_mulVec_refInfoVec {P : X → ℝ} (hP : IsPosDistribution P)
    (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hd : ∀ x, DifferentiableAt ℝ (l x) θStar) (hmin : IsLocalMin (popRisk P l) θStar) :
    lossEPRNormMatrix P l θStar *ᵥ refInfoVec P = 0 := by
  rw [lossEPRNormMatrix_def, eprNormMatrix_eq_mul_covariancePseudoInverse_mul_transpose hP.nonneg,
    ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
    refInfoVec_vecMul_weightedGradMatrix hP.nonneg,
    sum_smul_lossGrad_eq_zero_of_isLocalMin P l θStar hd hmin, mulVec_zero, mulVec_zero]

/-- Genuine second-order Taylor expansion of `popRisk P l` around a local minimizer
$\boldsymbol{\theta}^*$ under $C^2$ losses:
$$\sum_x P(x) l(x; \boldsymbol{\theta}) - \sum_x P(x) l(x; \boldsymbol{\theta}^*) -
\frac{1}{2} (\boldsymbol{\theta} - \boldsymbol{\theta}^*)^{\mathrm{T}} \boldsymbol{\Theta}
(\boldsymbol{\theta} - \boldsymbol{\theta}^*) =
o(\|\boldsymbol{\theta} - \boldsymbol{\theta}^*\|^2).$$ -/
theorem popRisk_sub_secondOrder_isLittleO (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ)
    (θStar : Fin D → ℝ) (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar) :
    (fun θ ↦ popRisk P l θ - popRisk P l θStar -
        (1 / 2 : ℝ) *
          ((θ - θStar) ⬝ᵥ (expectedHessian P (fun x ↦ lossHess l x θStar) *ᵥ (θ - θStar))))
      =o[𝓝 θStar] fun θ ↦ ‖θ - θStar‖ ^ 2 := by
  let G : (Fin D → ℝ) → (Fin D → ℝ) := fun θ ↦ ∑ x, P x • lossGrad l x θ
  let H : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ :=
    fun θ ↦ expectedHessian P (fun x ↦ lossHess l x θ)
  have hG0 : G θStar = 0 := sum_smul_lossGrad_eq_zero_of_isLocalMin P l θStar
    (fun x ↦ (hl x).differentiableAt (by norm_num)) hmin
  have hdiff_l : ∀ᶠ θ in 𝓝 θStar, ∀ x, DifferentiableAt ℝ (l x) θ := by
    rw [eventually_all]
    exact fun x ↦ ((hl x).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt (by norm_num)
  have hdiff_g : ∀ᶠ θ in 𝓝 θStar, ∀ x d₁, DifferentiableAt ℝ (fun θ' ↦ lossGrad l x θ' d₁) θ := by
    rw [eventually_all]; intro x; rw [eventually_all]; intro d₁
    exact ((contDiffAt_one_lossGrad_coord (hl x) d₁).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt (by norm_num)
  have htend_H : Tendsto (fun θ ↦ ∑ d₁ : Fin D, ∑ d₂ : Fin D, |H θ d₁ d₂ - H θStar d₁ d₂|)
      (𝓝 θStar) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _d₁ : Fin D, ∑ _d₂ : Fin D, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun d₁ _ ↦ tendsto_finsetSum _ fun d₂ _ ↦ ?_
    have hentry : Tendsto (fun θ ↦ H θ d₁ d₂) (𝓝 θStar) (𝓝 (H θStar d₁ d₂)) := by
      have heq : ∀ θ, H θ d₁ d₂ =
          ∑ x : X, P x * fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) θ (Pi.single d₂ 1) := fun θ ↦ by
        simp [H, expectedHessian_def, Matrix.sum_apply, lossHess_apply]
      simp_rw [heq]
      refine tendsto_finsetSum _ fun x _ ↦ Tendsto.const_mul (P x) ?_
      have hf0 : ContinuousAt (fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁)) θStar :=
        ((contDiffAt_one_lossGrad_coord (hl x) d₁).fderiv_right (m := 0) (by norm_num)).continuousAt
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single d₂ (1 : ℝ))).continuous.tendsto _).comp
        hf0.tendsto
    simpa [sub_self] using (hentry.sub (tendsto_const_nhds (x := H θStar d₁ d₂))).abs
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hH_small := (htend_H.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hdiff_l.and (hdiff_g.and hH_small))
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun θ hθ ↦ ?_⟩
  set h : Fin D → ℝ := θ - θStar
  have hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (θStar + t • h) θStar < r := fun t ht ↦ by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt
      (by simpa [dist_eq_norm] using hθ)
  let φ : ℝ → ℝ := fun t ↦
    popRisk P l (θStar + t • h) - popRisk P l θStar - (t ^ 2 / 2) * (h ⬝ᵥ (H θStar *ᵥ h))
  let ψ : ℝ → ℝ := fun t ↦ G (θStar + t • h) ⬝ᵥ h - t * (h ⬝ᵥ (H θStar *ᵥ h))
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θStar + s • h) h t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const h).const_add θStar
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := fun t ht ↦ by
    have hpt := (hr (hray t ht)).1
    have hdiff_pop : DifferentiableAt ℝ (popRisk P l) (θStar + t • h) := by
      rw [show popRisk P l = fun θ' ↦ ∑ x : X, P x * l x θ' from funext (popRisk_def P l)]
      exact DifferentiableAt.fun_sum fun x _ ↦ (hpt x).const_mul (P x)
    have hpop :
        HasDerivAt (fun s : ℝ ↦ popRisk P l (θStar + s • h)) (G (θStar + t • h) ⬝ᵥ h) t := by
      have h1 := hdiff_pop.hasFDerivAt.comp_hasDerivAt t (hline t)
      rw [fderiv_popRisk_eq_sum P l (θStar + t • h) h hpt] at h1
      exact h1
    have hquad : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * (h ⬝ᵥ (H θStar *ᵥ h)))
        (t * (h ⬝ᵥ (H θStar *ᵥ h))) t :=
      (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring : HasDerivAt _ t t).mul_const _
    exact (hpop.sub_const _).fun_sub hquad
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt ψ (h ⬝ᵥ ((H (θStar + t • h) - H θStar) *ᵥ h)) t := fun t ht ↦ by
    have hpt := (hr (hray t ht)).2.1
    have hGd : ∀ d₁ : Fin D, HasDerivAt (fun s : ℝ ↦ G (θStar + s • h) d₁)
        ((H (θStar + t • h) *ᵥ h) d₁) t := fun d₁ ↦ by
      have hcoord : (fun s : ℝ ↦ G (θStar + s • h) d₁) =
          fun s : ℝ ↦ ∑ x : X, P x * lossGrad l x (θStar + s • h) d₁ := by
        ext s; simp [G, Finset.sum_apply]
      rw [hcoord]
      have hterm_d : ∀ x : X, HasDerivAt (fun s : ℝ ↦ P x * lossGrad l x (θStar + s • h) d₁)
          (P x * fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) (θStar + t • h) h) t := fun x ↦ by
        have hcomp : HasDerivAt (fun s : ℝ ↦ lossGrad l x (θStar + s • h) d₁)
            (fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) (θStar + t • h) h) t := by
          simpa [Function.comp_def] using (hpt x d₁).hasFDerivAt.comp_hasDerivAt t (hline t)
        exact hcomp.const_mul (P x)
      convert HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ hterm_d x using 1
      rw [show H (θStar + t • h) = ∑ x, P x • lossHess l x (θStar + t • h) from
        expectedHessian_def P _]
      simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        lossHess_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [clm_apply_eq_dotProduct (fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) (θStar + t • h)) h,
        dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdot : HasDerivAt (fun s : ℝ ↦ G (θStar + s • h) ⬝ᵥ h)
        (h ⬝ᵥ (H (θStar + t • h) *ᵥ h)) t := by
      have hderiv_eq : (∑ d₁ : Fin D, (H (θStar + t • h) *ᵥ h) d₁ * h d₁) =
          h ⬝ᵥ (H (θStar + t • h) *ᵥ h) := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [← hderiv_eq]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun d₁ _ ↦ (hGd d₁).mul_const (h d₁)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * (h ⬝ᵥ (H θStar *ᵥ h))) (h ⬝ᵥ (H θStar *ᵥ h)) t := by
      simpa using (hasDerivAt_id t).mul_const (h ⬝ᵥ (H θStar *ᵥ h))
    convert hdot.fun_sub hlin using 1
    rw [sub_mulVec, dotProduct_sub]
  have hψ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ t‖ ≤ ε * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (s := Set.Icc (0 : ℝ) 1) (C := ε * ‖h‖ ^ 2)
      (fun s hs ↦ (hψ_deriv s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hle := abs_dotProduct_mulVec_le (H (θStar + s • h) - H θStar) h h
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hr (hray s hs)).2.2 (norm_nonneg h)) (norm_nonneg h)
        simpa [sq, mul_assoc] using hle.trans h1)
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    simp only [show ψ 0 = 0 by simp [ψ, hG0], sub_zero, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hmvt
    rw [Real.norm_eq_abs]
    exact hmvt.trans (mul_le_of_le_one_right (mul_nonneg hε.le (sq_nonneg ‖h‖)) ht.2)
  have hfin := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := ψ) (s := Set.Icc (0 : ℝ) 1) (C := ε * ‖h‖ ^ 2)
    (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hψ_bound
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = popRisk P l θ - popRisk P l θStar - (1 / 2 : ℝ) * (h ⬝ᵥ (H θStar *ᵥ h)) := by
    simp [φ, h]
  rw [show φ 0 = 0 by simp [φ], hφ1, sub_zero] at hfin
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] using hfin

/-- Genuine first-order asymptotic expansion of an ERM estimator $\hat{\boldsymbol{\theta}}$ around
$\boldsymbol{\phi}^*$ (Appendix A `\label{app:2}`, eq. (31)). -/
theorem ermEstimator_sub_firstOrderParamShift_isLittleO {P : X → ℝ}
    (hP : IsPosDistribution P) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar)
    (hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef)
    (θHat : (X → ℝ) → (Fin D → ℝ))
    (hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar))
    (hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0) :
    (fun φ ↦ θHat φ - θStar -
        firstOrderParamShift P (fun x ↦ lossGrad l x θStar)
          (expectedHessian P (fun x ↦ lossHess l x θStar)) φ)
      =o[𝓝 (refInfoVec P)] fun φ ↦ ‖φ - refInfoVec P‖ := by
  set φStar : X → ℝ := refInfoVec P
  set gradL : X → Fin D → ℝ := fun x ↦ lossGrad l x θStar
  set hessL : X → Matrix (Fin D) (Fin D) ℝ := fun x ↦ lossHess l x θStar
  set Θ : Matrix (Fin D) (Fin D) ℝ := expectedHessian P hessL
  set G : Matrix X (Fin D) ℝ := weightedGradMatrix P gradL
  set Δθ : (X → ℝ) → (Fin D → ℝ) := fun φ ↦ firstOrderParamShift P gradL Θ φ
  set δθ : (X → ℝ) → (Fin D → ℝ) := fun φ ↦ θHat φ - θStar
  have hΘp : Θ.covariancePseudoInverse = Θ⁻¹ := Matrix.covariancePseudoInverse_of_posDef hΘ
  have hΘ_inv_mul : Θ⁻¹ * Θ = 1 := Matrix.nonsing_inv_mul Θ (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne')
  have hgrad0 : ∑ x, P x • gradL x = 0 := sum_smul_lossGrad_eq_zero_of_isLocalMin P l θStar
    (fun x ↦ (hl x).differentiableAt (by norm_num)) hmin
  let r : X → (Fin D → ℝ) → (Fin D → ℝ) :=
    fun x θ ↦ lossGrad l x θ - gradL x - hessL x *ᵥ (θ - θStar)
  have hr_o : ∀ x, (fun φ ↦ r x (θHat φ)) =o[𝓝 φStar] δθ := fun x ↦ by
    have h1 := (hasFDerivAt_lossGrad (hl x)).isLittleO.comp_tendsto hcont
    exact h1.congr (fun φ ↦ by simp [r, gradL, hessL]) (fun φ ↦ rfl)
  let E : (X → ℝ) → (Fin D → ℝ) := fun φ ↦
    ∑ x, (Real.sqrt (P x) * φ x) • r x (θHat φ) +
      ∑ x, (Real.sqrt (P x) * (φ x - φStar x)) • (hessL x *ᵥ δθ φ)
  have hE_eq : ∀ᶠ φ in 𝓝 φStar, δθ φ - Δθ φ = -(Θ⁻¹ *ᵥ E φ) := by
    refine hfoc.mono fun φ hφ ↦ ?_
    have hdecomp : Θ *ᵥ δθ φ + G.transpose *ᵥ (φ - φStar) + E φ = 0 := by
      have hterm : ∀ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) =
          P x • gradL x + P x • (hessL x *ᵥ δθ φ) +
            (Real.sqrt (P x) * (φ x - φStar x)) • gradL x +
            (Real.sqrt (P x) * (φ x - φStar x)) • (hessL x *ᵥ δθ φ) +
            (Real.sqrt (P x) * φ x) • r x (θHat φ) := fun x ↦ by
        have hlg : lossGrad l x (θHat φ) = gradL x + hessL x *ᵥ δθ φ + r x (θHat φ) := by
          simp [r, δθ]
        have hsplit : Real.sqrt (P x) * φ x = P x + Real.sqrt (P x) * (φ x - φStar x) := by
          have : Real.sqrt (P x) * φStar x = P x := by
            simpa [φStar, refInfoVec_apply] using Real.mul_self_sqrt (hP.nonneg x)
          linarith
        rw [hlg, smul_add, smul_add, hsplit]; simp only [add_smul]; abel
      have hsum : (∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ)) =
          (∑ x, P x • gradL x) + (∑ x, P x • (hessL x *ᵥ δθ φ)) +
            (∑ x, (Real.sqrt (P x) * (φ x - φStar x)) • gradL x) +
            (∑ x, (Real.sqrt (P x) * (φ x - φStar x)) • (hessL x *ᵥ δθ φ)) +
            (∑ x, (Real.sqrt (P x) * φ x) • r x (θHat φ)) := by
        simp_rw [hterm, Finset.sum_add_distrib]
      have hΘδ : (∑ x, P x • (hessL x *ᵥ δθ φ)) = Θ *ᵥ δθ φ := by
        simp [Θ, expectedHessian_def, sum_mulVec, smul_mulVec]
      have hGδ : (∑ x, (Real.sqrt (P x) * (φ x - φStar x)) • gradL x) =
          G.transpose *ᵥ (φ - φStar) := by
        ext d
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
          Matrix.transpose_apply, G, weightedGradMatrix_apply, Pi.sub_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hφ, hgrad0, zero_add, hΘδ, hGδ] at hsum
      calc
        Θ *ᵥ δθ φ + G.transpose *ᵥ (φ - φStar) + E φ
          = Θ *ᵥ δθ φ + G.transpose *ᵥ (φ - φStar) +
              (∑ x, (Real.sqrt (P x) * (φ x - φStar x)) • (hessL x *ᵥ δθ φ)) +
              (∑ x, (Real.sqrt (P x) * φ x) • r x (θHat φ)) := by dsimp [E]; abel
        _ = 0 := hsum.symm
    have hmul := congrArg (Θ⁻¹ *ᵥ ·) hdecomp
    rw [mulVec_add, mulVec_add, mulVec_mulVec, hΘ_inv_mul, one_mulVec, mulVec_zero] at hmul
    rw [show Δθ φ = -(Θ⁻¹ *ᵥ (G.transpose *ᵥ (φ - φStar))) by
      simp [Δθ, firstOrderParamShift_def, hΘp, φStar, G], sub_neg_eq_add]
    exact eq_neg_of_add_eq_zero_left hmul
  have hE_o : E =o[𝓝 φStar] δθ := by
    have h1 := Asymptotics.IsLittleO.fun_sum (s := Finset.univ) fun x _ ↦ by
      have hbdd : (fun φ : X → ℝ ↦ Real.sqrt (P x) * φ x) =O[𝓝 φStar] (fun _ ↦ (1 : ℝ)) :=
        ((continuous_const.mul (continuous_apply x)).continuousAt.tendsto).isBigO_one ℝ
      simpa only [one_smul] using hbdd.smul_isLittleO (hr_o x)
    have h2 := Asymptotics.IsLittleO.fun_sum (s := Finset.univ) fun x _ ↦ by
      have hzero : (fun φ : X → ℝ ↦ Real.sqrt (P x) * (φ x - φStar x)) =o[𝓝 φStar]
          (fun _ ↦ (1 : ℝ)) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hcont_x : Continuous (fun φ : X → ℝ ↦ Real.sqrt (P x) * (φ x - φStar x)) := by
          fun_prop
        simpa using (hcont_x.continuousAt (x := φStar)).tendsto
      simpa only [one_smul] using hzero.smul_isBigO (isBigO_mulVec (hessL x) δθ)
    exact h1.add h2
  have hinvE_o : (fun φ ↦ -(Θ⁻¹ *ᵥ E φ)) =o[𝓝 φStar] δθ :=
    ((isBigO_mulVec Θ⁻¹ E).trans_isLittleO hE_o).neg_left
  have hΔ_O : Δθ =O[𝓝 φStar] (fun φ ↦ φ - φStar) := by
    rw [show Δθ = fun φ ↦ -((Θ⁻¹ * G.transpose) *ᵥ (φ - φStar)) by
      ext φ d; simp [Δθ, firstOrderParamShift_def, hΘp, G, φStar, mulVec_mulVec]]
    exact (isBigO_mulVec (Θ⁻¹ * G.transpose) (fun φ ↦ φ - φStar)).neg_left
  have hδ_O : δθ =O[𝓝 φStar] (fun φ ↦ φ - φStar) := by
    obtain ⟨C, hC⟩ := hΔ_O.bound
    refine Asymptotics.IsBigO.of_bound (2 * max C 0) ?_
    filter_upwards [hE_eq, hC, hinvE_o.bound (by norm_num : (0 : ℝ) < 1 / 2)] with φ hEq hCφ hEφ
    have htri : ‖δθ φ‖ ≤ ‖Δθ φ‖ + ‖-(Θ⁻¹ *ᵥ E φ)‖ := by
      rw [show δθ φ = Δθ φ + -(Θ⁻¹ *ᵥ E φ) by rw [← hEq]; abel]; exact norm_add_le _ _
    have hCmax := mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (φ - φStar))
    linarith
  exact ((hinvE_o.trans_isBigO hδ_O).congr'
    (hE_eq.mono fun _ h ↦ h.symm) EventuallyEq.rfl).norm_right

/-- **Proposition 1 (`\label{lem:2}`) — Pointwise Asymptotic Expansion**:
$$\sum_x P_X(x) l(x; \hat{\boldsymbol{\theta}}(\boldsymbol{\phi})) -
\sum_x P_X(x) l(x; \boldsymbol{\theta}^*) -
\frac{1}{2} (\boldsymbol{\phi} - \boldsymbol{\phi}^*)^{\mathrm{T}} \mathbf{H}
(\boldsymbol{\phi} - \boldsymbol{\phi}^*) = o(\|\boldsymbol{\phi} - \boldsymbol{\phi}^*\|^2).$$ -/
theorem proposition1_excessPopRisk_isLittleO {P : X → ℝ}
    (hP : IsPosDistribution P) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar)
    (hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef)
    (θHat : (X → ℝ) → (Fin D → ℝ))
    (hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar))
    (hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0) :
    (fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar -
        (1 / 2 : ℝ) *
          ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P))))
      =o[𝓝 (refInfoVec P)] fun φ ↦ ‖φ - refInfoVec P‖ ^ 2 := by
  set φStar : X → ℝ := refInfoVec P
  set gradL : X → Fin D → ℝ := fun x ↦ lossGrad l x θStar
  set Θ : Matrix (Fin D) (Fin D) ℝ := expectedHessian P (fun x ↦ lossHess l x θStar)
  set Δθ : (X → ℝ) → (Fin D → ℝ) := fun φ ↦ firstOrderParamShift P gradL Θ φ
  set δθ : (X → ℝ) → (Fin D → ℝ) := fun φ ↦ θHat φ - θStar
  set err : (X → ℝ) → (Fin D → ℝ) := fun φ ↦ δθ φ - Δθ φ
  have herr_o :=
    ermEstimator_sub_firstOrderParamShift_isLittleO hP l θStar hl hmin hΘ θHat hcont hfoc
  have hΔ_O : Δθ =O[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖) := by
    rw [show Δθ = fun φ ↦
        -((Θ.covariancePseudoInverse * (weightedGradMatrix P gradL).transpose) *ᵥ
          (φ - φStar)) by
      ext φ d; simp [Δθ, firstOrderParamShift_def, φStar, mulVec_mulVec]]
    exact (isBigO_mulVec _ (fun φ ↦ φ - φStar)).neg_left.norm_right
  have hδ_O : δθ =O[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖) := by
    rw [show δθ = fun φ ↦ Δθ φ + err φ from funext fun _ ↦ by simp [err]]
    exact hΔ_O.add herr_o.isBigO
  have htaylor : (fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar -
      (1 / 2 : ℝ) * (δθ φ ⬝ᵥ (Θ *ᵥ δθ φ))) =o[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
    have hcomp := (popRisk_sub_secondOrder_isLittleO P l θStar hl hmin).comp_tendsto hcont
    have hsq : ((fun θ ↦ ‖θ - θStar‖ ^ 2) ∘ θHat) =O[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
      simpa [Function.comp_def, sq, δθ] using hδ_O.norm_left.mul hδ_O.norm_left
    exact hcomp.trans_isBigO hsq
  have hquad : ∀ (A : Matrix (Fin D) (Fin D) ℝ) (u v : (X → ℝ) → (Fin D → ℝ)),
      (u =O[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖)) → (v =o[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖)) →
      (fun φ ↦ u φ ⬝ᵥ (A *ᵥ v φ)) =o[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
    intro A u v hu hv
    have hprod : (fun φ ↦ (∑ d₁, ∑ d₂, |A d₁ d₂|) * ‖u φ‖ * ‖v φ‖) =o[𝓝 φStar]
        (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
      simpa [sq, mul_assoc] using (hu.norm_left.mul_isLittleO hv.norm_left).const_mul_left
        (∑ d₁, ∑ d₂, |A d₁ d₂|)
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ (hprod.bound hε).mono fun φ hφ ↦ ?_
    have hnn : 0 ≤ (∑ d₁, ∑ d₂, |A d₁ d₂|) * ‖u φ‖ * ‖v φ‖ := mul_nonneg (mul_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hφ
    exact (abs_dotProduct_mulVec_le A (u φ) (v φ)).trans hφ
  have hcross : (fun φ ↦ (1 / 2 : ℝ) *
      (Δθ φ ⬝ᵥ (Θ *ᵥ err φ) + err φ ⬝ᵥ (Θ *ᵥ Δθ φ) + err φ ⬝ᵥ (Θ *ᵥ err φ))) =o[𝓝 φStar]
      (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
    have h2 : (fun φ ↦ err φ ⬝ᵥ (Θ *ᵥ Δθ φ)) =o[𝓝 φStar] (fun φ ↦ ‖φ - φStar‖ ^ 2) := by
      refine (hquad Θ.transpose Δθ err hΔ_O herr_o).congr_left fun φ ↦ ?_
      rw [dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
    exact (((hquad Θ Δθ err hΔ_O herr_o).add h2).add
      (hquad Θ err err herr_o.isBigO herr_o)).const_mul_left (1 / 2 : ℝ)
  have hdecomp : ∀ φ, popRisk P l (θHat φ) - popRisk P l θStar -
      (1 / 2 : ℝ) * ((φ - φStar) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - φStar))) =
      (popRisk P l (θHat φ) - popRisk P l θStar - (1 / 2 : ℝ) * (δθ φ ⬝ᵥ (Θ *ᵥ δθ φ))) +
        (1 / 2 : ℝ) *
          (Δθ φ ⬝ᵥ (Θ *ᵥ err φ) + err φ ⬝ᵥ (Θ *ᵥ Δθ φ) + err φ ⬝ᵥ (Θ *ᵥ err φ)) := fun φ ↦ by
    rw [lossEPRNormMatrix_def, ← secondOrderRisk_firstOrderParamShift_eq_eprNormMatrix hP.nonneg]
    have hq : δθ φ ⬝ᵥ (Θ *ᵥ δθ φ) = Δθ φ ⬝ᵥ (Θ *ᵥ Δθ φ) +
        (Δθ φ ⬝ᵥ (Θ *ᵥ err φ) + err φ ⬝ᵥ (Θ *ᵥ Δθ φ) + err φ ⬝ᵥ (Θ *ᵥ err φ)) := by
      conv_lhs => rw [show δθ φ = Δθ φ + err φ by simp [err]]
      simp only [mulVec_add, add_dotProduct, dotProduct_add]; ring
    linarith
  simpa only [hdecomp] using htaylor.add hcross

/-- Variant of `proposition1_excessPopRisk_isLittleO` deriving first-order stationarity from local
optimality of $\hat{\boldsymbol{\theta}}(\boldsymbol{\phi})$ for the perturbed risk. -/
theorem proposition1_excessPopRisk_isLittleO_of_isLocalMin {P : X → ℝ}
    (hP : IsPosDistribution P) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ)
    (hl : ∀ x, ContDiffAt ℝ 2 (l x) θStar)
    (hmin : IsLocalMin (popRisk P l) θStar)
    (hΘ : (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef)
    (θHat : (X → ℝ) → (Fin D → ℝ))
    (hcont : Tendsto θHat (𝓝 (refInfoVec P)) (𝓝 θStar))
    (hmin_hat : ∀ᶠ φ in 𝓝 (refInfoVec P),
      IsLocalMin (perturbedRisk (distFromInfoVec P φ) l) (θHat φ)) :
    (fun φ ↦ popRisk P l (θHat φ) - popRisk P l θStar -
        (1 / 2 : ℝ) *
          ((φ - refInfoVec P) ⬝ᵥ (lossEPRNormMatrix P l θStar *ᵥ (φ - refInfoVec P))))
      =o[𝓝 (refInfoVec P)] fun φ ↦ ‖φ - refInfoVec P‖ ^ 2 := by
  have hdiff_l : ∀ᶠ θ in 𝓝 θStar, ∀ x, DifferentiableAt ℝ (l x) θ :=
    eventually_all.mpr fun x ↦ ((hl x).eventually (by norm_num)).mono
      fun _ h ↦ h.differentiableAt (by norm_num)
  have hfoc : ∀ᶠ φ in 𝓝 (refInfoVec P),
      ∑ x, (Real.sqrt (P x) * φ x) • lossGrad l x (θHat φ) = 0 := by
    filter_upwards [hcont.eventually hdiff_l, hmin_hat] with φ hφ_diff hφ_min
    have hpop : IsLocalMin (popRisk (distFromInfoVec P φ) l) (θHat φ) :=
      hφ_min.mono fun θ hθ ↦ by simpa only [popRisk_def, perturbedRisk_def] using hθ
    simpa only [distFromInfoVec_apply] using
      sum_smul_lossGrad_eq_zero_of_isLocalMin (distFromInfoVec P φ) l (θHat φ) hφ_diff hpop
  exact proposition1_excessPopRisk_isLittleO hP l θStar hl hmin hΘ θHat hcont hfoc

end Proposition1Calculus

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on $\mathrm{Fin}\, 2$ for the local KL approximation bound with
strictly positive $\chi^2$ information distance. -/
theorem exists_posDistribution_localKL_witness :
    ∃ P Q : Fin 2 → ℝ,
      IsPosDistribution P ∧ IsDistribution Q ∧ (∀ x, |Q x - P x| ≤ P x / 2) ∧
        0 < chiSqInfoDist P Q ∧
        |InformationTheory.discreteKLDiv Q P - (1 / 2) * chiSqInfoDist P Q| ≤
          (1 / 3) * ∑ x, |Q x - P x| ^ 3 / P x ^ 2 := by
  let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Q : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  have hP : IsPosDistribution P := isPosDistribution_iff.mpr ⟨fun _ ↦ by norm_num [P], by simp [P]⟩
  have hQ : IsDistribution Q := isDistribution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [Q], by simp [Q, Fin.sum_univ_two]; norm_num⟩
  have hlocal : ∀ x, |Q x - P x| ≤ P x / 2 := fun i ↦ by fin_cases i <;> norm_num [P, Q]
  have hchi : 0 < chiSqInfoDist P Q := by
    rw [chiSqInfoDist_eq_sum_sq_sub_div hP.pos]; simp [P, Q, Fin.sum_univ_two]; norm_num
  exact ⟨P, Q, hP, hQ, hlocal, hchi,
    abs_discreteKLDiv_sub_half_chiSqInfoDist_le hP (isDistribution_iff.mp hQ).2 hlocal⟩

end Witnesses

end Papers.arxiv_2205_06515
