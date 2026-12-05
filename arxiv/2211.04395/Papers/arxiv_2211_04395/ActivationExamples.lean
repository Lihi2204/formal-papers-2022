module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v1), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2211_04395.ConstraintOptimality

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Concrete Generalized Sigmoids, Bregman Divergences, and Intended-Domain Non-Vacuity

This module formalizes the concrete activation families in Table 1 and the soft rectified linear
unit (`SRLU`) example of
`arXiv:2211.04395v1`, together with non-vacuity witnesses on the probability simplex and
hyperbolic tangent under standard Lean axioms:

1. **Exponential (`exp`, Table 1 Row 1)**:
   $\sigma(u) = \phi(u) = \exp(u)$, $u(z) = \log z$, $\psi(z) = z \log z - z$, and the
   unnormalized Kullback–Leibler divergence $B(z \| v) = z \log(z / v) - z + v$ on $(0, \infty)$.
2. **Standard logistic sigmoid (`sig`, Table 1 Row 2)**:
   `logisticSigmoid u = (1 + Real.exp (-u))⁻¹`, `logisticPotential u = Real.log (1 + Real.exp u)`,
   range $(0, 1)$, logit inverse $u(z) = \log(z / (1 - z))$, binary negative entropy
   $\psi(z) = z \log z + (1 - z) \log(1 - z)$, and binary cross-entropy Bregman divergence.
3. **Hyperbolic tangent (`tanh`, Table 1 Row 3)**:
   $\sigma(u) = \tanh u$, `tanhPotential u = Real.log (Real.cosh u)`, range $(-1, 1)$, inverse
   $u(z) = \frac{1}{2} \log\frac{1 + z}{1 - z}$, negative entropy
   $\psi(z) = \frac{1 + z}{2} \log(1 + z) + \frac{1 - z}{2} \log(1 - z)$, and induced Bregman
   divergence on $(-1, 1)$.
4. **Soft rectified linear unit (`SRLU`, Table 1 Row 4)**:
   `softRelu a b` and `softReluPotential a b` for $a, b > 0$, verifying global strict positivity
   of $\sigma'(u)$, $\phi'(u) = \sigma(u)$, and full range $\mathrm{range}(\mathrm{SRLU}_{a,b}) =
   \mathbb{R}$.
5. **Squared $\ell_2$ (`id` / `u ^ 2 / 2`, Table 1 Row 5)** and **non-vacuity witnesses**:
   half squared Euclidean distance $B(z \| v) = \frac{1}{2}(z - v)^2$ and explicit single-layer
   instances (`intended_domain_nonvacuity_simplex`, `intended_domain_nonvacuity_tanh`) jointly
   satisfying all hypotheses and conclusions of the constraint-satisfaction duality theorems.

## Main declarations

- `Papers.arxiv_2211_04395.isGeneralizedSigmoid_exp`,
  `Papers.arxiv_2211_04395.isSigmoidIntegral_exp`,
  `Papers.arxiv_2211_04395.invSigmoid_exp_eq_log`,
  `Papers.arxiv_2211_04395.genNegEntropy_exp_eq`,
  `Papers.arxiv_2211_04395.bregmanDiv_exp_eq`.
- `Papers.arxiv_2211_04395.logisticSigmoid`,
  `Papers.arxiv_2211_04395.logisticSigmoid_eq_sigmoid`,
  `Papers.arxiv_2211_04395.logisticPotential`,
  `Papers.arxiv_2211_04395.isGeneralizedSigmoid_logisticSigmoid`,
  `Papers.arxiv_2211_04395.isSigmoidIntegral_logisticSigmoid`,
  `Papers.arxiv_2211_04395.mem_range_logisticSigmoid_iff`,
  `Papers.arxiv_2211_04395.invSigmoid_logisticSigmoid_eq`,
  `Papers.arxiv_2211_04395.genNegEntropy_logisticSigmoid_eq`,
  `Papers.arxiv_2211_04395.bregmanDiv_logisticSigmoid_eq`.
- `Papers.arxiv_2211_04395.tanhPotential`,
  `Papers.arxiv_2211_04395.isGeneralizedSigmoid_tanh`,
  `Papers.arxiv_2211_04395.isSigmoidIntegral_tanh`,
  `Papers.arxiv_2211_04395.mem_range_tanh_iff`,
  `Papers.arxiv_2211_04395.invSigmoid_tanh_eq`,
  `Papers.arxiv_2211_04395.tanhPotential_invSigmoid_eq`,
  `Papers.arxiv_2211_04395.genNegEntropy_tanh_eq`,
  `Papers.arxiv_2211_04395.bregmanDiv_tanh_eq`,
  `Papers.arxiv_2211_04395.hasDerivAt_deriv_genNegEntropy_tanh`,
  `Papers.arxiv_2211_04395.deriv_deriv_genNegEntropy_tanh_pos`.
- `Papers.arxiv_2211_04395.softRelu`,
  `Papers.arxiv_2211_04395.softReluPotential`,
  `Papers.arxiv_2211_04395.isGeneralizedSigmoid_softRelu`,
  `Papers.arxiv_2211_04395.isGeneralizedSigmoid_softRelu_of_nonneg`,
  `Papers.arxiv_2211_04395.isSigmoidIntegral_softRelu`,
  `Papers.arxiv_2211_04395.range_softRelu_eq_univ`.
- `Papers.arxiv_2211_04395.bregmanDiv_id_eq`,
  `Papers.arxiv_2211_04395.intended_domain_nonvacuity_simplex`,
  `Papers.arxiv_2211_04395.intended_domain_nonvacuity_tanh`,
  `Papers.arxiv_2211_04395.intended_domain_nonvacuity_softRelu`,
  `Papers.arxiv_2211_04395.not_integrableOn_tanh_Iic`,
  `Papers.arxiv_2211_04395.not_isLinearMap_bregmanDivVec_sub_exp`,
  `Papers.arxiv_2211_04395.not_tanhPotential_invSigmoid_eq_half_log`.

## Source correspondence

- `arXiv:2211.04395v1`, Section 3.3, Table 1:
  - Row 1 (`exp`): `isGeneralizedSigmoid_exp`, `isSigmoidIntegral_exp`, `invSigmoid_exp_eq_log`,
    `genNegEntropy_exp_eq`, `bregmanDiv_exp_eq`.
  - Row 2 (`sig`): `logisticSigmoid`, `logisticSigmoid_eq_sigmoid`, `logisticPotential`,
    `isGeneralizedSigmoid_logisticSigmoid`, `isSigmoidIntegral_logisticSigmoid`,
    `invSigmoid_logisticSigmoid_eq`, `genNegEntropy_logisticSigmoid_eq`,
    `bregmanDiv_logisticSigmoid_eq`.
  - Row 3 (`tanh`): `tanhPotential`, `isGeneralizedSigmoid_tanh`, `isSigmoidIntegral_tanh`,
    `invSigmoid_tanh_eq`, `tanhPotential_invSigmoid_eq`, `genNegEntropy_tanh_eq`,
    `bregmanDiv_tanh_eq`, `hasDerivAt_deriv_genNegEntropy_tanh`,
    `deriv_deriv_genNegEntropy_tanh_pos`.
  - Row 4 (`SRLU`): `softRelu`, `softReluPotential`, `isGeneralizedSigmoid_softRelu`,
    `isGeneralizedSigmoid_softRelu_of_nonneg`, `isSigmoidIntegral_softRelu`,
    `range_softRelu_eq_univ`.
  - Row 5 ($\ell_2$): `genNegEntropy_id_eq`, `bregmanDiv_id_eq`.
- `arXiv:2211.04395v1`, Section 3.3, Definition 2, Lemma 3, and
  Table 1 Row 3 counterexamples: `not_integrableOn_tanh_Iic`,
  `not_isLinearMap_bregmanDivVec_sub_exp`, `not_tanhPotential_invSigmoid_eq_half_log`.
-/

public section

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2211_04395

/-! ### Row 1: Exponential Activation (`exp`) -/

section ExponentialExample

/-- The exponential function $\sigma(u) = \exp(u)$ is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_exp : IsGeneralizedSigmoid Real.exp :=
  ⟨Real.differentiable_exp, fun u ↦ by rw [Real.deriv_exp]; exact Real.exp_pos u⟩

/-- The exponential function $\phi(u) = \exp(u)$ is an antiderivative potential for
$\sigma(u) = \exp(u)$. -/
theorem isSigmoidIntegral_exp : IsSigmoidIntegral Real.exp Real.exp :=
  fun u ↦ Real.hasDerivAt_exp u

/-- Range characterization of `Real.exp`: $z \in \mathrm{range}(\exp) \iff 0 < z$. -/
theorem mem_range_exp_iff {z : ℝ} : z ∈ Set.range Real.exp ↔ 0 < z :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u, fun hz ↦ ⟨Real.log z, Real.exp_log hz⟩⟩

/-- **Table 1, Row 1 (inverse sigmoid)**: $u(z) = \log z$ for $\sigma = \exp$ and $z > 0$. -/
theorem invSigmoid_exp_eq_log {z : ℝ} (hz : 0 < z) : invSigmoid Real.exp z = Real.log z :=
  (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_exp
    (mem_range_exp_iff.mpr hz) (Real.log z)).mpr (Real.exp_log hz)

/-- **Table 1, Row 1 (negative entropy)**: $\psi(z) = z \log z - z$ for $\sigma = \phi = \exp$
and $z > 0$. -/
theorem genNegEntropy_exp_eq {z : ℝ} (hz : 0 < z) :
    genNegEntropy Real.exp Real.exp z = z * Real.log z - z := by
  rw [genNegEntropy_def, invSigmoid_exp_eq_log hz, Real.exp_log hz]

/-- **Table 1, Row 1 (Bregman divergence)**: $B(z \| v) = z \log(z / v) - z + v$ for
$\sigma = \phi = \exp$ and $z, v > 0$. -/
theorem bregmanDiv_exp_eq {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    bregmanDivergence (genNegEntropy Real.exp Real.exp) z v = z * Real.log (z / v) - z + v := by
  have hv_mem : v ∈ Set.range Real.exp := mem_range_exp_iff.mpr hv
  rw [bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_exp isSigmoidIntegral_exp hv_mem,
    invSigmoid_exp_eq_log hz, invSigmoid_exp_eq_log hv, Real.exp_log hz, Real.exp_log hv,
    Real.log_div hz.ne' hv.ne']

end ExponentialExample

/-! ### Row 2: Standard Logistic Sigmoid (`sig`) -/

section LogisticExample

/-- The standard logistic sigmoid $\sigma(u) = (1 + \exp(-u))^{-1}$ (Mathlib's `Real.sigmoid`). -/
noncomputable abbrev logisticSigmoid : ℝ → ℝ :=
  Real.sigmoid

theorem logisticSigmoid_def (u : ℝ) :
    logisticSigmoid u = (1 + Real.exp (-u))⁻¹ :=
  Real.sigmoid_def u

@[simp, grind =]
theorem logisticSigmoid_apply (u : ℝ) :
    logisticSigmoid u = (1 + Real.exp (-u))⁻¹ :=
  Real.sigmoid_def u

/-- Identification of `logisticSigmoid` with Mathlib's `Real.sigmoid`. -/
theorem logisticSigmoid_eq_sigmoid : logisticSigmoid = Real.sigmoid :=
  rfl

/-- The softplus potential $\phi(u) = \log(1 + \exp(u))$ associated to `logisticSigmoid`. -/
@[expose] noncomputable def logisticPotential (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp u)

theorem logisticPotential_def (u : ℝ) :
    logisticPotential u = Real.log (1 + Real.exp u) :=
  rfl

@[simp, grind =]
theorem logisticPotential_apply (u : ℝ) :
    logisticPotential u = Real.log (1 + Real.exp u) :=
  rfl

/-- The standard logistic sigmoid $\sigma(u) = (1 + \exp(-u))^{-1}$ is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_logisticSigmoid : IsGeneralizedSigmoid logisticSigmoid := by
  rw [logisticSigmoid_eq_sigmoid]
  refine ⟨differentiable_sigmoid, fun u ↦ ?_⟩
  rw [(Real.hasDerivAt_sigmoid u).deriv]
  exact mul_pos (Real.sigmoid_pos u) (sub_pos.mpr (Real.sigmoid_lt_one u))

/-- The softplus potential $\phi(u) = \log(1 + \exp(u))$ satisfies
`IsSigmoidIntegral logisticSigmoid logisticPotential`. -/
theorem isSigmoidIntegral_logisticSigmoid :
    IsSigmoidIntegral logisticSigmoid logisticPotential := by
  intro u
  have h : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x)) (Real.sigmoid u) u :=
    Real.hasDerivAt_log_one_add_exp u
  rw [← logisticSigmoid_eq_sigmoid] at h
  exact h

/-- Range characterization of `logisticSigmoid`: $z \in \mathrm{range}(\sigma) \iff 0 < z < 1$. -/
theorem mem_range_logisticSigmoid_iff {z : ℝ} :
    z ∈ Set.range logisticSigmoid ↔ 0 < z ∧ z < 1 := by
  rw [logisticSigmoid_eq_sigmoid, Real.range_sigmoid]
  rfl

/-- **Table 1, Row 2 (inverse sigmoid)**: $u(z) = \log\frac{z}{1 - z}$ for `logisticSigmoid`
and $0 < z < 1$. -/
theorem invSigmoid_logisticSigmoid_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    invSigmoid logisticSigmoid z = Real.log (z / (1 - z)) := by
  have hz_mem : z ∈ Set.range logisticSigmoid := mem_range_logisticSigmoid_iff.mpr ⟨hz0, hz1⟩
  refine (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_logisticSigmoid hz_mem _).mpr ?_
  rw [logisticSigmoid_eq_sigmoid]
  exact Real.sigmoid_log_div_one_sub hz0 hz1

private lemma logisticPotential_log_div_one_sub {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    logisticPotential (Real.log (z / (1 - z))) = -Real.log (1 - z) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have hdiv : 0 < z / (1 - z) := div_pos hz0 h1z
  rw [logisticPotential_def, Real.exp_log hdiv]
  have hsum : 1 + z / (1 - z) = (1 - z)⁻¹ := by
    field_simp [h1z.ne']
    ring
  rw [hsum, Real.log_inv]

/-- **Table 1, Row 2 (negative entropy)**:
$\psi(z) = z \log z + (1 - z) \log(1 - z)$ for `logisticSigmoid` and $0 < z < 1$. -/
theorem genNegEntropy_logisticSigmoid_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    genNegEntropy logisticSigmoid logisticPotential z =
      z * Real.log z + (1 - z) * Real.log (1 - z) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  rw [genNegEntropy_def, invSigmoid_logisticSigmoid_eq hz0 hz1,
    logisticPotential_log_div_one_sub hz0 hz1, Real.log_div hz0.ne' h1z.ne']
  ring

/-- **Table 1, Row 2 (Bregman divergence)**:
$B(z \| v) = z \log\frac{z}{v} + (1 - z) \log\frac{1 - z}{1 - v}$ for `logisticSigmoid`
and $z, v \in (0, 1)$. -/
theorem bregmanDiv_logisticSigmoid_eq {z v : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hv0 : 0 < v) (hv1 : v < 1) :
    bregmanDivergence (genNegEntropy logisticSigmoid logisticPotential) z v =
      z * Real.log (z / v) + (1 - z) * Real.log ((1 - z) / (1 - v)) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hv_mem : v ∈ Set.range logisticSigmoid := mem_range_logisticSigmoid_iff.mpr ⟨hv0, hv1⟩
  rw [bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_logisticSigmoid
      isSigmoidIntegral_logisticSigmoid hv_mem,
    invSigmoid_logisticSigmoid_eq hz0 hz1, invSigmoid_logisticSigmoid_eq hv0 hv1,
    logisticPotential_log_div_one_sub hz0 hz1, logisticPotential_log_div_one_sub hv0 hv1,
    Real.log_div hz0.ne' h1z.ne', Real.log_div hv0.ne' h1v.ne',
    Real.log_div hz0.ne' hv0.ne', Real.log_div h1z.ne' h1v.ne']
  ring

end LogisticExample

/-! ### Row 3: Hyperbolic Tangent (`tanh`) -/

section TanhExample

/-- The log-cosh potential $\phi(u) = \log(\cosh u)$ associated to `Real.tanh`. -/
@[expose] noncomputable def tanhPotential (u : ℝ) : ℝ :=
  Real.log (Real.cosh u)

theorem tanhPotential_def (u : ℝ) :
    tanhPotential u = Real.log (Real.cosh u) :=
  rfl

@[simp, grind =]
theorem tanhPotential_apply (u : ℝ) :
    tanhPotential u = Real.log (Real.cosh u) :=
  rfl

/-- The hyperbolic tangent $\sigma(u) = \tanh u$ is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_tanh : IsGeneralizedSigmoid Real.tanh :=
  ⟨fun u ↦ (Real.hasDerivAt_tanh u).differentiableAt, fun u ↦ by
    rw [(Real.hasDerivAt_tanh u).deriv]
    exact one_div_pos.mpr (sq_pos_of_pos (Real.cosh_pos u))⟩

/-- The log-cosh potential $\phi(u) = \log(\cosh u)$ satisfies
`IsSigmoidIntegral Real.tanh tanhPotential`. -/
theorem isSigmoidIntegral_tanh : IsSigmoidIntegral Real.tanh tanhPotential :=
  fun u ↦ Real.hasDerivAt_log_cosh u

/-- Range characterization of `Real.tanh`: $z \in \mathrm{range}(\tanh) \iff -1 < z < 1$. -/
theorem mem_range_tanh_iff {z : ℝ} : z ∈ Set.range Real.tanh ↔ -1 < z ∧ z < 1 :=
  ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.tanh_bijOn.mapsTo (Set.mem_univ u),
    fun hz ↦ ⟨Real.artanh z, Real.tanh_artanh hz⟩⟩

/-- **Table 1, Row 3 (inverse sigmoid)**:
$u(z) = \frac{1}{2} \log\frac{1 + z}{1 - z}$ for `Real.tanh` and $-1 < z < 1$. -/
theorem invSigmoid_tanh_eq {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    invSigmoid Real.tanh z = (1 / 2 : ℝ) * Real.log ((1 + z) / (1 - z)) := by
  have hz_mem : z ∈ Set.range Real.tanh := mem_range_tanh_iff.mpr ⟨hz1, hz2⟩
  rw [← Real.artanh_eq_half_log ⟨hz1.le, hz2.le⟩]
  exact (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_tanh hz_mem _).mpr
    (Real.tanh_artanh ⟨hz1, hz2⟩)

/-- Composition of `tanhPotential` with `invSigmoid Real.tanh` on $(-1, 1)$:
$\phi(u(z)) = -\frac{1}{2} \log(1 - z^2) = -\frac{1}{2}(\log(1 + z) + \log(1 - z))$. -/
theorem tanhPotential_invSigmoid_eq {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    tanhPotential (invSigmoid Real.tanh z) =
      -(1 / 2 : ℝ) * (Real.log (1 + z) + Real.log (1 - z)) := by
  have hz_mem : z ∈ Set.range Real.tanh := mem_range_tanh_iff.mpr ⟨hz1, hz2⟩
  have hu : invSigmoid Real.tanh z = Real.artanh z :=
    (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_tanh hz_mem _).mpr
      (Real.tanh_artanh ⟨hz1, hz2⟩)
  have h1pz : 0 < 1 + z := by linarith
  have h1mz : 0 < 1 - z := by linarith
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
  have hprod : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [tanhPotential_def, hu, Real.cosh_artanh ⟨hz1, hz2⟩, one_div, Real.log_inv,
    Real.log_sqrt h1z2.le, hprod, Real.log_mul h1pz.ne' h1mz.ne']
  ring

/-- **Table 1, Row 3 (negative entropy)**:
$\psi(z) = \frac{1 + z}{2} \log(1 + z) + \frac{1 - z}{2} \log(1 - z)$ for `Real.tanh`
and $-1 < z < 1$. -/
theorem genNegEntropy_tanh_eq {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1) :
    genNegEntropy Real.tanh tanhPotential z =
      ((1 + z) / 2) * Real.log (1 + z) + ((1 - z) / 2) * Real.log (1 - z) := by
  have h1pz : 0 < 1 + z := by linarith
  have h1mz : 0 < 1 - z := by linarith
  rw [genNegEntropy_def, tanhPotential_invSigmoid_eq hz1 hz2, invSigmoid_tanh_eq hz1 hz2,
    Real.log_div h1pz.ne' h1mz.ne']
  ring

/-- **Table 1, Row 3 (Bregman divergence)**:
$B(z \| v) = \frac{1 + z}{2} \log\frac{1 + z}{1 + v} + \frac{1 - z}{2} \log\frac{1 - z}{1 - v}$
for `Real.tanh` and $z, v \in (-1, 1)$. -/
theorem bregmanDiv_tanh_eq {z v : ℝ} (hz1 : -1 < z) (hz2 : z < 1)
    (hv1 : -1 < v) (hv2 : v < 1) :
    bregmanDivergence (genNegEntropy Real.tanh tanhPotential) z v =
      ((1 + z) / 2) * Real.log ((1 + z) / (1 + v)) +
        ((1 - z) / 2) * Real.log ((1 - z) / (1 - v)) := by
  have h1pz : 0 < 1 + z := by linarith
  have h1mz : 0 < 1 - z := by linarith
  have h1pv : 0 < 1 + v := by linarith
  have h1mv : 0 < 1 - v := by linarith
  have hv_mem : v ∈ Set.range Real.tanh := mem_range_tanh_iff.mpr ⟨hv1, hv2⟩
  rw [bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_tanh isSigmoidIntegral_tanh hv_mem,
    tanhPotential_invSigmoid_eq hz1 hz2, tanhPotential_invSigmoid_eq hv1 hv2,
    invSigmoid_tanh_eq hz1 hz2, invSigmoid_tanh_eq hv1 hv2,
    Real.log_div h1pz.ne' h1mz.ne', Real.log_div h1pv.ne' h1mv.ne',
    Real.log_div h1pz.ne' h1pv.ne', Real.log_div h1mz.ne' h1mv.ne']
  ring

/-- Second derivative of the `Real.tanh` negative entropy on $(-1, 1)$:
$\psi''(z) = (1 - z^2)^{-1}$. -/
theorem hasDerivAt_deriv_genNegEntropy_tanh {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (genNegEntropy Real.tanh tanhPotential)) (1 - z ^ 2)⁻¹ z := by
  have hz_mem : z ∈ Set.range Real.tanh := mem_range_tanh_iff.mpr hz
  have h := hasDerivAt_deriv_genNegEntropy isGeneralizedSigmoid_tanh isSigmoidIntegral_tanh hz_mem
  have hu : invSigmoid Real.tanh z = Real.artanh z :=
    (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_tanh hz_mem _).mpr (Real.tanh_artanh hz)
  have hderiv : deriv Real.tanh (invSigmoid Real.tanh z) = 1 - z ^ 2 := by
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    rw [hu, (Real.hasDerivAt_tanh (Real.artanh z)).deriv, Real.cosh_artanh hz, div_pow, one_pow,
      Real.sq_sqrt h1z2.le, one_div_one_div]
  rwa [hderiv] at h

/-- Strict positivity and closed form of the second derivative of the `Real.tanh` negative
entropy on $(-1, 1)$: $\psi''(z) = (1 - z^2)^{-1} > 0$. -/
theorem deriv_deriv_genNegEntropy_tanh_pos {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (genNegEntropy Real.tanh tanhPotential)) z = (1 - z ^ 2)⁻¹ ∧
      0 < deriv (deriv (genNegEntropy Real.tanh tanhPotential)) z := by
  have hval : deriv (deriv (genNegEntropy Real.tanh tanhPotential)) z = (1 - z ^ 2)⁻¹ :=
    (hasDerivAt_deriv_genNegEntropy_tanh hz).deriv
  have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  exact ⟨hval, hval ▸ inv_pos.mpr h1z2⟩

end TanhExample

/-! ### Row 4: Soft Rectified Linear Unit (`SRLU`) -/

section SoftReluExample

/-- The soft rectified linear unit (`SRLU`, Table 1 Row 4):
$\sigma(u) = \frac{a u \exp(a u^2 / 2) + b u \exp(b u^2 / 2)}{\exp(a u^2 / 2) + \exp(b u^2 / 2)}$.
-/
@[expose] noncomputable def softRelu (a b u : ℝ) : ℝ :=
  (a * u * Real.exp (a * u ^ 2 / 2) + b * u * Real.exp (b * u ^ 2 / 2)) /
    (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2))

theorem softRelu_def (a b u : ℝ) :
    softRelu a b u =
      (a * u * Real.exp (a * u ^ 2 / 2) + b * u * Real.exp (b * u ^ 2 / 2)) /
        (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
  rfl

@[simp, grind =]
theorem softRelu_apply (a b u : ℝ) :
    softRelu a b u =
      (a * u * Real.exp (a * u ^ 2 / 2) + b * u * Real.exp (b * u ^ 2 / 2)) /
        (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
  rfl

/-- The log-sum-exp quadratic potential
$\phi(u) = \log(\exp(a u^2 / 2) + \exp(b u^2 / 2))$ associated to `softRelu`. -/
@[expose] noncomputable def softReluPotential (a b u : ℝ) : ℝ :=
  Real.log (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2))

theorem softReluPotential_def (a b u : ℝ) :
    softReluPotential a b u =
      Real.log (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
  rfl

@[simp, grind =]
theorem softReluPotential_apply (a b u : ℝ) :
    softReluPotential a b u =
      Real.log (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
  rfl

private lemma hasDerivAt_exp_half_mul_sq (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t ^ 2 / 2))
      (Real.exp (c * u ^ 2 / 2) * (c * u)) u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa [sq, two_mul] using (hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)
  have harg : HasDerivAt (fun t : ℝ ↦ c * t ^ 2 / 2) (c * u) u := by
    have h1 := (hsq.const_mul c).div_const 2
    refine h1.congr_deriv ?_
    ring
  exact (Real.hasDerivAt_exp (c * u ^ 2 / 2)).comp u harg

private lemma hasDerivAt_mul_exp_half_mul_sq (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t * Real.exp (c * t ^ 2 / 2))
      ((c + c ^ 2 * u ^ 2) * Real.exp (c * u ^ 2 / 2)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
    simpa using (hasDerivAt_id u).const_mul c
  have hprod := hlin.mul (hasDerivAt_exp_half_mul_sq c u)
  refine hprod.congr_deriv ?_
  ring

private lemma hasDerivAt_softRelu (a b u : ℝ) :
    HasDerivAt (softRelu a b)
      (((a * Real.exp (a * u ^ 2 / 2) + b * Real.exp (b * u ^ 2 / 2)) *
          (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) +
        (a - b) ^ 2 * u ^ 2 * Real.exp (a * u ^ 2 / 2) * Real.exp (b * u ^ 2 / 2)) /
        (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) ^ 2) u := by
  have hnum : HasDerivAt
      (fun t : ℝ ↦ a * t * Real.exp (a * t ^ 2 / 2) + b * t * Real.exp (b * t ^ 2 / 2))
      ((a + a ^ 2 * u ^ 2) * Real.exp (a * u ^ 2 / 2) +
        (b + b ^ 2 * u ^ 2) * Real.exp (b * u ^ 2 / 2)) u :=
    (hasDerivAt_mul_exp_half_mul_sq a u).add (hasDerivAt_mul_exp_half_mul_sq b u)
  have hden : HasDerivAt
      (fun t : ℝ ↦ Real.exp (a * t ^ 2 / 2) + Real.exp (b * t ^ 2 / 2))
      (Real.exp (a * u ^ 2 / 2) * (a * u) + Real.exp (b * u ^ 2 / 2) * (b * u)) u :=
    (hasDerivAt_exp_half_mul_sq a u).add (hasDerivAt_exp_half_mul_sq b u)
  have hden_pos : 0 < Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hq : HasDerivAt (softRelu a b) _ u := hnum.div hden hden_pos.ne'
  refine hq.congr_deriv ?_
  congr 1
  ring

/-- **Table 1, Row 4**: for $a > 0$ and $b > 0$, `softRelu a b` is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_softRelu {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGeneralizedSigmoid (softRelu a b) := by
  refine ⟨fun u ↦ (hasDerivAt_softRelu a b u).differentiableAt, fun u ↦ ?_⟩
  rw [(hasDerivAt_softRelu a b u).deriv]
  have he1 : 0 < Real.exp (a * u ^ 2 / 2) := Real.exp_pos _
  have he2 : 0 < Real.exp (b * u ^ 2 / 2) := Real.exp_pos _
  have hnum1 : 0 < (a * Real.exp (a * u ^ 2 / 2) + b * Real.exp (b * u ^ 2 / 2)) *
      (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
    mul_pos (add_pos (mul_pos ha he1) (mul_pos hb he2)) (add_pos he1 he2)
  have hnum2 : 0 ≤ (a - b) ^ 2 * u ^ 2 * Real.exp (a * u ^ 2 / 2) * Real.exp (b * u ^ 2 / 2) := by
    positivity
  exact div_pos (add_pos_of_pos_of_nonneg hnum1 hnum2) (sq_pos_of_pos (add_pos he1 he2))

/-- **Table 1, Row 4 (boundary parameter extension)**: for $a \ge 0$, $b \ge 0$ with $a + b > 0$,
`softRelu a b` is a generalized sigmoid. -/
theorem isGeneralizedSigmoid_softRelu_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) : IsGeneralizedSigmoid (softRelu a b) := by
  refine ⟨fun u ↦ (hasDerivAt_softRelu a b u).differentiableAt, fun u ↦ ?_⟩
  rw [(hasDerivAt_softRelu a b u).deriv]
  have he1 : 0 < Real.exp (a * u ^ 2 / 2) := Real.exp_pos _
  have he2 : 0 < Real.exp (b * u ^ 2 / 2) := Real.exp_pos _
  have hlin : 0 < a * Real.exp (a * u ^ 2 / 2) + b * Real.exp (b * u ^ 2 / 2) := by
    rcases ha.lt_or_eq with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' he1) (mul_nonneg hb he2.le)
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (by simp) (mul_pos hb' he2)
  have hnum1 : 0 < (a * Real.exp (a * u ^ 2 / 2) + b * Real.exp (b * u ^ 2 / 2)) *
      (Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2)) :=
    mul_pos hlin (add_pos he1 he2)
  have hnum2 : 0 ≤ (a - b) ^ 2 * u ^ 2 * Real.exp (a * u ^ 2 / 2) * Real.exp (b * u ^ 2 / 2) := by
    positivity
  exact div_pos (add_pos_of_pos_of_nonneg hnum1 hnum2) (sq_pos_of_pos (add_pos he1 he2))

/-- **Table 1, Row 4**: `softReluPotential a b` is an antiderivative potential for
`softRelu a b`. -/
theorem isSigmoidIntegral_softRelu (a b : ℝ) :
    IsSigmoidIntegral (softRelu a b) (softReluPotential a b) := by
  intro u
  have hden : HasDerivAt
      (fun t : ℝ ↦ Real.exp (a * t ^ 2 / 2) + Real.exp (b * t ^ 2 / 2))
      (Real.exp (a * u ^ 2 / 2) * (a * u) + Real.exp (b * u ^ 2 / 2) * (b * u)) u :=
    (hasDerivAt_exp_half_mul_sq a u).add (hasDerivAt_exp_half_mul_sq b u)
  have hden_pos : 0 < Real.exp (a * u ^ 2 / 2) + Real.exp (b * u ^ 2 / 2) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog : HasDerivAt (softReluPotential a b) _ u :=
    (Real.hasDerivAt_log hden_pos.ne').comp u hden
  refine hlog.congr_deriv ?_
  rw [softRelu_def, div_eq_inv_mul]
  ring

/-- Range characterization of `softRelu`: for $a > 0$ and $b > 0$,
$\mathrm{range}(\mathrm{SRLU}_{a,b}) = \mathbb{R}$. -/
theorem range_softRelu_eq_univ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.range (softRelu a b) = Set.univ := by
  let m : ℝ := min a b
  have hm_pos : 0 < m := lt_min ha hb
  have hma : m ≤ a := min_le_left a b
  have hmb : m ≤ b := min_le_right a b
  have hge : ∀ u : ℝ, 0 ≤ u → m * u ≤ softRelu a b u := fun u hu ↦ by
    rw [softRelu_def, le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h1 : m * u * Real.exp (a * u ^ 2 / 2) ≤ a * u * Real.exp (a * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hma hu) (Real.exp_pos _).le
    have h2 : m * u * Real.exp (b * u ^ 2 / 2) ≤ b * u * Real.exp (b * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmb hu) (Real.exp_pos _).le
    linarith
  have hle : ∀ u : ℝ, u ≤ 0 → softRelu a b u ≤ m * u := fun u hu ↦ by
    rw [softRelu_def, div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have h1 : a * u * Real.exp (a * u ^ 2 / 2) ≤ m * u * Real.exp (a * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right hma hu) (Real.exp_pos _).le
    have h2 : b * u * Real.exp (b * u ^ 2 / 2) ≤ m * u * Real.exp (b * u ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right hmb hu) (Real.exp_pos _).le
    linarith
  have hcont : Continuous (softRelu a b) := (isGeneralizedSigmoid_softRelu ha hb).continuous
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  let u : ℝ := min 0 (z / m)
  let v : ℝ := max 0 (z / m)
  have hzu : softRelu a b u ≤ z := by
    have hu0 : u ≤ 0 := min_le_left 0 (z / m)
    have huz : u ≤ z / m := min_le_right 0 (z / m)
    have hmul : m * u ≤ z := by
      calc
        m * u ≤ m * (z / m) := mul_le_mul_of_nonneg_left huz hm_pos.le
        _ = z := mul_div_cancel₀ z hm_pos.ne'
    exact (hle u hu0).trans hmul
  have hzv : z ≤ softRelu a b v := by
    have hv0 : 0 ≤ v := le_max_left 0 (z / m)
    have hvz : z / m ≤ v := le_max_right 0 (z / m)
    have hmul : z ≤ m * v := by
      calc
        z = m * (z / m) := (mul_div_cancel₀ z hm_pos.ne').symm
        _ ≤ m * v := mul_le_mul_of_nonneg_left hvz hm_pos.le
    exact hmul.trans (hge v hv0)
  exact intermediate_value_univ (a := u) (b := v) hcont ⟨hzu, hzv⟩

end SoftReluExample

/-! ### Row 5: Squared $\ell_2$ (`id` / `u ^ 2 / 2`) -/

section SquaredL2Example

/-- **Table 1, Row 5 (inverse sigmoid)**: $u(z) = z$ for $\sigma(u) = u$. -/
theorem invSigmoid_id_eq (z : ℝ) : invSigmoid id z = z :=
  invSigmoid_apply_sig isGeneralizedSigmoid_id z

/-- **Table 1, Row 5 (negative entropy)**: $\psi(z) = z^2 / 2$ for $\sigma(u) = u$ and
$\phi(u) = u^2 / 2$. -/
theorem genNegEntropy_id_eq (z : ℝ) :
    genNegEntropy id (fun u : ℝ ↦ u ^ 2 / 2) z = z ^ 2 / 2 := by
  have hid : ∀ t : ℝ, invSigmoid id t = t := fun t ↦ invSigmoid_apply_sig isGeneralizedSigmoid_id t
  rw [genNegEntropy_def, hid z]
  ring

/-- **Table 1, Row 5 (Bregman divergence)**: $B(z \| v) = \frac{1}{2}(z - v)^2$ for
$\sigma(u) = u$ and $\phi(u) = u^2 / 2$. -/
theorem bregmanDiv_id_eq (z v : ℝ) :
    bregmanDivergence (genNegEntropy id (fun u : ℝ ↦ u ^ 2 / 2)) z v =
      (1 / 2 : ℝ) * (z - v) ^ 2 := by
  have hv : v ∈ Set.range (id : ℝ → ℝ) := ⟨v, rfl⟩
  have hid : ∀ t : ℝ, invSigmoid id t = t := fun t ↦ invSigmoid_apply_sig isGeneralizedSigmoid_id t
  rw [bregmanDiv_genNegEntropy_eq isGeneralizedSigmoid_id isSigmoidIntegral_half_sq hv,
    hid z, hid v]
  ring

end SquaredL2Example

/-! ### Intended-Domain Non-Vacuity on the Probability Simplex -/

section NonVacuity

/-- **Intended-domain non-vacuity witness**: on the 2-class probability simplex ($K = 2, I = 1,
J = 2$) with $\sigma = \phi = \exp$, constraint $A = [1, 1]$, $b = [1]$, target
$\boldsymbol{y} = (1/2, 1/2)$, weights $W = I_2$, and input $\boldsymbol{x} = (0, 0)$, all
assumptions of the constraint-satisfaction duality theorems hold jointly, the unique optimal
Lagrange multiplier is $\boldsymbol{\lambda}^* = [-\log 2]$, and
$A (\nabla_W \ell(W, \boldsymbol{\lambda}^*))^T = 0$. -/
theorem intended_domain_nonvacuity_simplex :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -Real.log 2
    (IsGeneralizedSigmoid Real.exp ∧ IsSigmoidIntegral Real.exp Real.exp) ∧
      Function.Injective Aᵀ.mulVec ∧
      (A *ᵥ y.ofLp = b.ofLp ∧ y ∈ sigRangeVec Real.exp 2) ∧
      (∃! lam : EuclideanSpace ℝ (Fin 1),
        IsMinOn (fun l ↦ singleLayerLoss Real.exp W A x y l) Set.univ lam ∧
          A *ᵥ (sigVec Real.exp (linearPredictor W A x lam)).ofLp = b.ofLp) ∧
      A * (weightGrad Real.exp W A x y lamStar)ᵀ = 0 := by
  intro A b y W x lamStar
  have hA_inj : Function.Injective Aᵀ.mulVec := by
    intro l₁ l₂ h
    ext i
    fin_cases i
    have h0 := congrFun h 0
    simp only [A, mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul] at h0
    exact h0
  have hAyb : A *ᵥ y.ofLp = b.ofLp := by
    ext i
    fin_cases i
    simp only [A, y, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hy_mem : y ∈ sigRangeVec Real.exp 2 := by
    intro k
    exact mem_range_exp_iff.mpr (by simp [y])
  have hAzb : A *ᵥ (sigVec Real.exp (linearPredictor W A x lamStar)).ofLp = b.ofLp := by
    ext i
    fin_cases i
    have hpred : ∀ k : Fin 2, linearPredictor W A x lamStar k = -Real.log 2 := fun k ↦ by
      simp [linearPredictor_apply, W, x, A, lamStar]
    have hsig : ∀ k : Fin 2, sigVec Real.exp (linearPredictor W A x lamStar) k = 1 / 2 := fun k ↦ by
      rw [sigVec_apply, hpred k, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
    change 1 * sigVec Real.exp (linearPredictor W A x lamStar) 0 +
        1 * sigVec Real.exp (linearPredictor W A x lamStar) 1 = 1
    rw [hsig 0, hsig 1]
    norm_num
  refine ⟨⟨isGeneralizedSigmoid_exp, isSigmoidIntegral_exp⟩, hA_inj, ⟨hAyb, hy_mem⟩, ?_, ?_⟩
  · exact exists_unique_optimal_lam_of_mem_sigRangeVec
      isGeneralizedSigmoid_exp isSigmoidIntegral_exp W A hA_inj x y b hAyb ⟨y, hy_mem, hAyb⟩
  · exact (mul_transpose_weightGrad_eq_zero Real.exp W A x y b hAyb lamStar hAzb).1

/-- **Intended-domain non-vacuity witness for `Real.tanh`**: on $K = 2, I = 1, J = 1$ with
$\sigma = \tanh$, $\phi(u) = \log(\cosh u)$, constraint $A = [1, -1]$, $b = [0]$, target
$\boldsymbol{y} = (1/2, 1/2)$, weights $W = [1, -1]$, input $\boldsymbol{x} = [1]$, and
multiplier $\boldsymbol{\lambda}^* = [-1]$, we have $W^T \boldsymbol{x} = (1, -1) \neq 0$,
$\boldsymbol{\lambda}^* \neq 0$, $W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}^* = (0, 0)$,
and all hypotheses and conclusions of Corollary 4 hold jointly. -/
theorem intended_domain_nonvacuity_tanh :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let W : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    (IsGeneralizedSigmoid Real.tanh ∧ IsSigmoidIntegral Real.tanh tanhPotential) ∧
      Function.Injective Aᵀ.mulVec ∧
      (Wᵀ *ᵥ x.ofLp ≠ 0 ∧ lamStar ≠ 0) ∧
      (A *ᵥ y.ofLp = b.ofLp ∧ y ∈ sigRangeVec Real.tanh 2) ∧
      (IsMinOn (fun l ↦ singleLayerLoss tanhPotential W A x y l) Set.univ lamStar ∧
        A *ᵥ (sigVec Real.tanh (linearPredictor W A x lamStar)).ofLp = b.ofLp) ∧
      (∃! lam : EuclideanSpace ℝ (Fin 1),
        IsMinOn (fun l ↦ singleLayerLoss tanhPotential W A x y l) Set.univ lam ∧
          A *ᵥ (sigVec Real.tanh (linearPredictor W A x lam)).ofLp = b.ofLp) ∧
      A * (weightGrad Real.tanh W A x y lamStar)ᵀ = 0 := by
  intro A b y W x lamStar
  have hA_inj : Function.Injective Aᵀ.mulVec := by
    intro l₁ l₂ h
    ext i
    fin_cases i
    have h0 := congrFun h 0
    simpa [A, mulVec, dotProduct] using h0
  have hWx_ne : Wᵀ *ᵥ x.ofLp ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [W, x, mulVec, dotProduct] at h00
  have hlam_ne : lamStar ≠ 0 := by
    intro h0
    have h00 : lamStar 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [lamStar] at h00
  have hAyb : A *ᵥ y.ofLp = b.ofLp := by
    ext i
    fin_cases i
    simp [A, y, b, mulVec, dotProduct]
  have hy_mem : y ∈ sigRangeVec Real.tanh 2 := by
    intro k
    fin_cases k <;> exact mem_range_tanh_iff.mpr (by norm_num [y])
  have hpred : linearPredictor W A x lamStar = 0 := by
    ext k
    fin_cases k <;> simp [linearPredictor_apply, W, x, A, lamStar]
  have hAzb : A *ᵥ (sigVec Real.tanh (linearPredictor W A x lamStar)).ofLp = b.ofLp := by
    have hsig : sigVec Real.tanh (linearPredictor W A x lamStar) = 0 := by
      ext k
      rw [sigVec_apply, hpred]
      simp
    rw [hsig]
    ext i
    fin_cases i
    simp [A, b, mulVec, dotProduct]
  have hmin : IsMinOn (fun l ↦ singleLayerLoss tanhPotential W A x y l) Set.univ lamStar :=
    (singleLayerLoss_isMinOn_iff_constraint
      isGeneralizedSigmoid_tanh isSigmoidIntegral_tanh W A x y b hAyb lamStar).mpr hAzb
  refine ⟨⟨isGeneralizedSigmoid_tanh, isSigmoidIntegral_tanh⟩, hA_inj, ⟨hWx_ne, hlam_ne⟩,
    ⟨hAyb, hy_mem⟩, ⟨hmin, hAzb⟩, ?_, ?_⟩
  · exact exists_unique_optimal_lam_of_mem_sigRangeVec
      isGeneralizedSigmoid_tanh isSigmoidIntegral_tanh W A hA_inj x y b hAyb ⟨y, hy_mem, hAyb⟩
  · exact (mul_transpose_weightGrad_eq_zero Real.tanh W A x y b hAyb lamStar hAzb).1

/-- **Intended-domain non-vacuity witness for `softRelu 1 2`**: on $K = 2, I = 1, J = 1$ with
$\sigma = \mathrm{SRLU}_{1,2}$, $\phi(u) = \log(\exp(u^2/2) + \exp(u^2))$, constraint
$A = [1, 1]$, $b = [3]$, target $\boldsymbol{y} = (1, 2)$, weights $W = [1, -1]$, and input
$\boldsymbol{x} = [1]$, all hypotheses of Corollary 4 hold jointly, $b$ lies in the image of
`sigRangeVec (softRelu 1 2) 2` under $A$, there is a unique optimal multiplier
$\boldsymbol{\lambda}^* \neq 0$, and $A (\nabla_W \ell(W, \boldsymbol{\lambda}^*))^T = 0$. -/
theorem intended_domain_nonvacuity_softRelu :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let W : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    (IsGeneralizedSigmoid (softRelu 1 2) ∧
      IsSigmoidIntegral (softRelu 1 2) (softReluPotential 1 2)) ∧
      Function.Injective Aᵀ.mulVec ∧
      Wᵀ *ᵥ x.ofLp ≠ 0 ∧
      (A *ᵥ y.ofLp = b.ofLp ∧ y ∈ sigRangeVec (softRelu 1 2) 2 ∧
        b ∈ Matrix.toEuclideanLin A '' sigRangeVec (softRelu 1 2) 2) ∧
      (∃! lamStar : EuclideanSpace ℝ (Fin 1),
        IsMinOn (fun l ↦ singleLayerLoss (softReluPotential 1 2) W A x y l) Set.univ lamStar ∧
          A *ᵥ (sigVec (softRelu 1 2) (linearPredictor W A x lamStar)).ofLp = b.ofLp ∧
          lamStar ≠ 0 ∧
          A * (weightGrad (softRelu 1 2) W A x y lamStar)ᵀ = 0) := by
  intro A b y W x
  have hσ : IsGeneralizedSigmoid (softRelu 1 2) :=
    isGeneralizedSigmoid_softRelu (by norm_num) (by norm_num)
  have hφ : IsSigmoidIntegral (softRelu 1 2) (softReluPotential 1 2) :=
    isSigmoidIntegral_softRelu 1 2
  have hA_inj : Function.Injective Aᵀ.mulVec := by
    intro l₁ l₂ h
    ext i
    fin_cases i
    have h0 := congrFun h 0
    simpa [A, mulVec, dotProduct] using h0
  have hWx_ne : Wᵀ *ᵥ x.ofLp ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [W, x, mulVec, dotProduct] at h00
  have hAyb : A *ᵥ y.ofLp = b.ofLp := by
    ext i
    fin_cases i
    simp [A, y, b, mulVec, dotProduct]
    norm_num
  have hy_mem : y ∈ sigRangeVec (softRelu 1 2) 2 := by
    intro k
    rw [range_softRelu_eq_univ (by norm_num) (by norm_num)]
    trivial
  have hb_img : b ∈ Matrix.toEuclideanLin A '' sigRangeVec (softRelu 1 2) 2 := by
    refine ⟨y, hy_mem, ?_⟩
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin,
      Matrix.toLpLin_apply] using hAyb)
  obtain ⟨lamStar, ⟨hmin, hAzb⟩, huniq⟩ := exists_unique_optimal_lam_of_mem_sigRangeVec
    hσ hφ W A hA_inj x y b hAyb ⟨y, hy_mem, hAyb⟩
  have hlam_ne : lamStar ≠ 0 := by
    intro h0
    have hAzb0 := congrFun hAzb 0
    subst h0
    have hodd : softRelu 1 2 (-1) = -softRelu 1 2 1 := by
      have hsq : (-1 : ℝ) ^ 2 = 1 ^ 2 := by norm_num
      simp only [softRelu_def, hsq]
      ring
    have hpred0 : linearPredictor W A x 0 0 = 1 := by
      simp [linearPredictor_apply, W, x]
    have hpred1 : linearPredictor W A x 0 1 = -1 := by
      simp [linearPredictor_apply, W, x]
    simp only [A, b, mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at hAzb0
    change sigVec (softRelu 1 2) (linearPredictor W A x 0) 0 +
        sigVec (softRelu 1 2) (linearPredictor W A x 0) 1 = 3 at hAzb0
    rw [sigVec_apply, sigVec_apply, hpred0, hpred1, hodd] at hAzb0
    linarith
  have hgrad0 : A * (weightGrad (softRelu 1 2) W A x y lamStar)ᵀ = 0 :=
    (mul_transpose_weightGrad_eq_zero (softRelu 1 2) W A x y b hAyb lamStar hAzb).1
  refine ⟨⟨hσ, hφ⟩, hA_inj, hWx_ne, ⟨hAyb, hy_mem, hb_img⟩, ?_⟩
  refine ⟨lamStar, ⟨hmin, hAzb, hlam_ne, hgrad0⟩, fun l ⟨hlmin, hlAzb, _, _⟩ ↦
    huniq l ⟨hlmin, hlAzb⟩⟩

end NonVacuity

/-! ### Counterexamples for Formalization Notes (`README.md (## Formalization Notes)`) -/

section Counterexamples

/-- **Counterexample for Definition 2**: although `Real.tanh` is a
generalized sigmoid (`isGeneralizedSigmoid_tanh`), it is not Lebesgue integrable on $(-\infty, u]$
for any $u \in \mathbb{R}$, so the improper integral $\int_{-\infty}^u \tanh(t)\,dt$ diverges. -/
theorem not_integrableOn_tanh_Iic (u : ℝ) :
    ¬ MeasureTheory.IntegrableOn Real.tanh (Set.Iic u) := by
  intro hint
  let u₀ : ℝ := min u (-1)
  have hint₀ : MeasureTheory.IntegrableOn Real.tanh (Set.Iic u₀) :=
    hint.mono_set (Set.Iic_subset_Iic.mpr (min_le_left u (-1)))
  have hu₀_neg : u₀ < 0 := lt_of_le_of_lt (min_le_right u (-1)) (by norm_num)
  have htanh_neg : Real.tanh u₀ < 0 := by
    simpa [Real.tanh_zero] using isGeneralizedSigmoid_tanh.strictMono hu₀_neg
  have hc_pos : 0 < -Real.tanh u₀ := neg_pos.mpr htanh_neg
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ -Real.tanh u₀) (Set.Iic u₀) := by
    refine hint₀.norm.mono' MeasureTheory.aestronglyMeasurable_const ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with t ht
    have hle : Real.tanh t ≤ Real.tanh u₀ := isGeneralizedSigmoid_tanh.strictMono.monotone ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc_pos,
      abs_of_nonpos (le_trans hle htanh_neg.le)]
    exact neg_le_neg hle
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Iic u₀)) :=
    (MeasureTheory.integrable_const_iff_isFiniteMeasure hc_pos.ne').mp hconst
  have hlt := hfin.measure_univ_lt_top
  simp at hlt

/-- **Counterexample for Lemma 3**: for $\sigma = \phi = \exp$ ($J = K = 1$), the unreduced
difference of Bregman divergences $F(W) = B_{\mathrm{gensig}}(\boldsymbol{y} \|
\boldsymbol{\sigma}(W^T \boldsymbol{x})) - B_{\mathrm{gensig}}(\boldsymbol{z} \|
\boldsymbol{\sigma}(W^T \boldsymbol{x}))$ does not vanish at $W = 0$ when $\boldsymbol{y} \neq
\boldsymbol{z}$, so $F$ is affine rather than literally linear in $W$. -/
theorem not_isLinearMap_bregmanDivVec_sub_exp :
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    ¬ IsLinearMap ℝ (fun W : Matrix (Fin 1) (Fin 1) ℝ ↦
      bregmanDivergence (genNegEntropyVec Real.exp Real.exp) y
          (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp))) -
        bregmanDivergence (genNegEntropyVec Real.exp Real.exp) z
          (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)))) := by
  intro x y z hlin
  have h0 := hlin.map_zero
  rw [bregmanDivVec_sub_at_sigVec_transpose_mulVec
    isGeneralizedSigmoid_exp isSigmoidIntegral_exp 0 x y z] at h0
  have hdot : (z.ofLp - y.ofLp) ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ x.ofLp) = 0 := by
    simp
  have hy : genNegEntropyVec Real.exp Real.exp y = (1 / 2 : ℝ) * Real.log (1 / 2) - 1 / 2 := by
    simp only [genNegEntropyVec_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, y, genNegEntropy_exp_eq (by norm_num : (0 : ℝ) < 1 / 2)]
  have hz : genNegEntropyVec Real.exp Real.exp z = -1 := by
    simp only [genNegEntropyVec_def, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, z, genNegEntropy_exp_eq (by norm_num : (0 : ℝ) < 1),
      Real.log_one, mul_zero, zero_sub]
  rw [hdot, hy, hz, one_div, Real.log_inv] at h0
  have hlog2 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  linarith

/-- **Counterexample for Table 1, Row 3 (`main.tex:808`)**: for $\sigma = \tanh$ and
$\phi(u) = \log(\cosh u)$, the composite potential is
$\phi(u(z)) = -\frac{1}{2}\log(1 - z^2)$, so at $z = 1/2$ it does not equal
$\frac{1}{2}\log(1 - z^2)$ (missing minus sign in `main.tex:808`). -/
theorem not_tanhPotential_invSigmoid_eq_half_log :
    tanhPotential (invSigmoid Real.tanh (1 / 2 : ℝ)) ≠
      (1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) ^ 2) := by
  rw [tanhPotential_invSigmoid_eq (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)]
  have hprod : (1 + (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) = 3 / 4 := by norm_num
  have hsq : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
  have hlog : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [hprod, hsq]
  linarith

end Counterexamples

end Papers.arxiv_2211_04395
