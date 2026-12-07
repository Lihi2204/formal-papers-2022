module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Gong, Desmond J. Higham, Konstantinos
   Zygalakis, "Generative Hypergraph Models and Spectral Embedding", arXiv:2207.13895 (v2),
   https://arxiv.org/abs/2207.13895. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2207_13895.Defs
public import Papers.arxiv_2207_13895.LaplacianDefs
public import Papers.arxiv_2207_13895.SpectralEmbedding

import Mathlib.Analysis.Complex.Exponential

/-!
# Periodic Hypergraph Spectral Embedding

Formalizes Section 4 (, lines 306–410) and the Laplacian weight
scaling and dyadic-reduction identities (lines 683 and 687) of Gong, Higham, and Zygalakis
(`arXiv:2207.13895v2`) on canonical Mathlib `Hypergraph V` carriers: Proposition 4.1, Eq. (10),
complex Rayleigh–Ritz on
`1ᗮ`, odd-order unit-circle obstruction, third eigenpair `(λ₃, v^{[3]})`, phase angles, and
Algorithm 2.
-/

public section

namespace Papers.arxiv_2207_13895

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Complex Quadratic Form and Proposition 4.1 -/

section PeriodicQuadForm

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma re_complexQuadForm (A : Matrix V V ℝ) (ψ : V → ℂ) :
    Complex.re (star ψ ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ ψ)) =
      (fun i ↦ (ψ i).re) ⬝ᵥ (A *ᵥ (fun i ↦ (ψ i).re)) +
        (fun i ↦ (ψ i).im) ⬝ᵥ (A *ᵥ (fun i ↦ (ψ i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [DecidableEq V] in
private lemma im_complexQuadForm_of_symm {A : Matrix V V ℝ} (hA : A.IsHermitian) (ψ : V → ℂ) :
    Complex.im (star ψ ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ ψ)) = 0 := by
  have hsym : ∀ i j : V, A j i = A i j := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA i) j
  have hexp : Complex.im (star ψ ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ ψ)) =
      (∑ i : V, ∑ j : V, A i j * (ψ i).re * (ψ j).im) -
        ∑ i : V, ∑ j : V, A i j * (ψ i).im * (ψ j).re := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.im_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hexp, Finset.sum_comm (f := fun i j ↦ A i j * (ψ i).im * (ψ j).re)]
  have hswap : (∑ x : V, ∑ y : V, A y x * (ψ y).im * (ψ x).re) =
      ∑ i : V, ∑ j : V, A i j * (ψ i).re * (ψ j).im :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym j i]; ring
  rw [hswap, sub_self]

/-- Real part of `ψᴴ L ψ` splits into the real quadratic forms of `Re(ψ)` and `Im(ψ)`. -/
theorem complexQuadForm_hypergraphLaplacian_re (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (ψ : V → ℂ) :
    Complex.re (star ψ ⬝ᵥ ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ ψ)) =
      (fun i ↦ (ψ i).re) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ (fun i ↦ (ψ i).re)) +
        (fun i ↦ (ψ i).im) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ (fun i ↦ (ψ i).im)) :=
  re_complexQuadForm (hypergraphLaplacian G T c) ψ

/-- Imaginary part of `ψᴴ L ψ` vanishes because `hypergraphLaplacian G T c` is real symmetric. -/
theorem complexQuadForm_hypergraphLaplacian_im_eq_zero (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (ψ : V → ℂ) :
    Complex.im (star ψ ⬝ᵥ ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ ψ)) = 0 :=
  im_complexQuadForm_of_symm (isHermitian_hypergraphLaplacian G T c) ψ

/-- Complex quadratic-form identity for `orderLaplacian G t` on `ψ_j = exp(i θ_j)`. -/
theorem complexQuadForm_orderLaplacian (G : Hypergraph V) (t : ℕ) (θ : V → ℝ) :
    let ψ : V → ℂ := fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)
    star ψ ⬝ᵥ (((orderLaplacian G t).map (algebraMap ℝ ℂ)) *ᵥ ψ) =
      (((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, orderAdjMatrix G t i j *
        ‖Complex.exp ((θ i : ℂ) * Complex.I) - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 : ℝ) :
        ℂ) := by
  intro ψ
  have hre_fn : (fun i ↦ (ψ i).re) = fun i ↦ Real.cos (θ i) :=
    funext fun i ↦ Complex.exp_ofReal_mul_I_re (θ i)
  have him_fn : (fun i ↦ (ψ i).im) = fun i ↦ Real.sin (θ i) :=
    funext fun i ↦ Complex.exp_ofReal_mul_I_im (θ i)
  have hnorm_sq : ∀ i j : V,
      ‖Complex.exp ((θ i : ℂ) * Complex.I) - Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 =
        (Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2 := by
    intro i j
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  apply Complex.ext
  · rw [re_complexQuadForm, hre_fn, him_fn, orderLaplacian_quadForm, orderLaplacian_quadForm]
    simp only [Complex.ofReal_re]
    simp_rw [hnorm_sq, mul_add, Finset.sum_add_distrib]; ring
  · rw [im_complexQuadForm_of_symm (isHermitian_orderLaplacian G t), Complex.ofReal_im]

/-- **Equation (10)**: total periodic incoherence expressed via real
quadratic forms in `cos θ` and `sin θ`. -/
theorem totalPeriodicIncoherence_eq_two_sum_cos_sin (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (θ : V → ℝ) :
    totalPeriodicIncoherence G T c θ =
      2 * ((fun i ↦ Real.cos (θ i)) ⬝ᵥ
          (hypergraphLaplacian G T c *ᵥ (fun i ↦ Real.cos (θ i))) +
        (fun i ↦ Real.sin (θ i)) ⬝ᵥ
          (hypergraphLaplacian G T c *ᵥ (fun i ↦ Real.sin (θ i)))) := by
  have hper : ∀ R : Finset V, periodicIncoherence θ R =
      linearIncoherence (fun i ↦ Real.cos (θ i)) R +
        linearIncoherence (fun i ↦ Real.sin (θ i)) R := by
    intro R
    rw [periodicIncoherence_def, linearIncoherence_def, linearIncoherence_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [quadForm_hypergraphLaplacian, quadForm_hypergraphLaplacian, totalPeriodicIncoherence_def,
    totalLinearIncoherence_def, totalLinearIncoherence_def, totalIncoherence_def,
    totalIncoherence_def, totalIncoherence_def]
  simp_rw [hper, mul_add, Finset.sum_add_distrib]; ring

/-- Simple-graph (`T = 2`, `c = fun _ ↦ 1`) case of Equation (10)
(`[GrindrodPeter2010Pr, eq. (3.1)]`). -/
theorem totalPeriodicIncoherence_two_eq_two_sum_cos_sin (G : Hypergraph V) (θ : V → ℝ) :
    totalPeriodicIncoherence G 2 (fun _ ↦ 1) θ =
      2 * ((fun i ↦ Real.cos (θ i)) ⬝ᵥ
          ((orderDegMatrix G 2 - orderAdjMatrix G 2) *ᵥ (fun i ↦ Real.cos (θ i))) +
        (fun i ↦ Real.sin (θ i)) ⬝ᵥ
          ((orderDegMatrix G 2 - orderAdjMatrix G 2) *ᵥ (fun i ↦ Real.sin (θ i)))) := by
  rw [totalPeriodicIncoherence_eq_two_sum_cos_sin]
  have hL2 : hypergraphLaplacian G 2 (fun _ ↦ 1) = orderDegMatrix G 2 - orderAdjMatrix G 2 := by
    rw [hypergraphLaplacian_def, show (Finset.Icc 2 2 : Finset ℕ) = {2} by decide,
      Finset.sum_singleton, one_smul, orderLaplacian_def]
  rw [hL2]

/-- Direct trigonometric sum form of Equation (10) (, `main.tex:383-389`):
`∑_{i,j} W^{[2]}_{ij} ((cos θ_i - cos θ_j)^2 + (sin θ_i - sin θ_j)^2) =
  2 * (u ⬝ᵥ ((D^{[2]} - W^{[2]}) *ᵥ u) + z ⬝ᵥ ((D^{[2]} - W^{[2]}) *ᵥ z))`. -/
theorem sum_adj2_cos_sin_eq (G : Hypergraph V) (θ : V → ℝ) :
    ∑ i : V, ∑ j : V, orderAdjMatrix G 2 i j *
        ((Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2) =
      2 * ((fun i ↦ Real.cos (θ i)) ⬝ᵥ
          ((orderDegMatrix G 2 - orderAdjMatrix G 2) *ᵥ (fun i ↦ Real.cos (θ i))) +
        (fun i ↦ Real.sin (θ i)) ⬝ᵥ
          ((orderDegMatrix G 2 - orderAdjMatrix G 2) *ᵥ (fun i ↦ Real.sin (θ i)))) := by
  rw [← orderLaplacian_def G 2, orderLaplacian_quadForm, orderLaplacian_quadForm]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- Direct equality between `totalPeriodicIncoherence G 2 (fun _ ↦ 1) θ` and the pairwise
trigonometric sum (, `main.tex:383`). -/
theorem totalPeriodicIncoherence_two_eq_sum_adj2_cos_sin (G : Hypergraph V) (θ : V → ℝ) :
    totalPeriodicIncoherence G 2 (fun _ ↦ 1) θ =
      ∑ i : V, ∑ j : V, orderAdjMatrix G 2 i j *
        ((Real.cos (θ i) - Real.cos (θ j)) ^ 2 + (Real.sin (θ i) - Real.sin (θ j)) ^ 2) :=
  (totalPeriodicIncoherence_two_eq_two_sum_cos_sin G θ).trans (sum_adj2_cos_sin_eq G θ).symm

/-- Simple-graph Equation (10) (, `main.tex:380-390`,
`[GrindrodPeter2010Pr, eq. (3.1)]`): for `G : SimpleGraph V`, `η_per(G.toHypergraph, θ)`
equals `2 * (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) + z ⬝ᵥ (G.lapMatrix ℝ *ᵥ z))` where
`u = cos ∘ θ`, `z = sin ∘ θ`. -/
theorem totalPeriodicIncoherence_simpleGraph_toHypergraph (G : SimpleGraph V)
    [DecidableRel G.Adj] (θ : V → ℝ) :
    totalPeriodicIncoherence G.toHypergraph 2 (fun _ ↦ 1) θ =
      2 * ((fun i ↦ Real.cos (θ i)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun i ↦ Real.cos (θ i))) +
        (fun i ↦ Real.sin (θ i)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun i ↦ Real.sin (θ i)))) := by
  rw [totalPeriodicIncoherence_two_eq_two_sum_cos_sin, ← orderLaplacian_def G.toHypergraph 2,
    orderLaplacian_simpleGraph_toHypergraph]

/-- **Proposition 4.1**: for `ψ_j = exp(i θ_j)`,
`ψᴴ L ψ = (1 / 2) * η_per(G, θ)`. -/
theorem complexQuadForm_hypergraphLaplacian (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (θ : V → ℝ) :
    let ψ : V → ℂ := fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)
    star ψ ⬝ᵥ (((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ)) *ᵥ ψ) =
      (((1 / 2 : ℝ) * totalPeriodicIncoherence G T c θ : ℝ) : ℂ) := by
  intro ψ
  have hre_fn : (fun i ↦ (ψ i).re) = fun i ↦ Real.cos (θ i) :=
    funext fun i ↦ Complex.exp_ofReal_mul_I_re (θ i)
  have him_fn : (fun i ↦ (ψ i).im) = fun i ↦ Real.sin (θ i) :=
    funext fun i ↦ Complex.exp_ofReal_mul_I_im (θ i)
  apply Complex.ext
  · rw [complexQuadForm_hypergraphLaplacian_re, hre_fn, him_fn,
      totalPeriodicIncoherence_eq_two_sum_cos_sin]
    simp only [Complex.ofReal_re]; ring
  · rw [complexQuadForm_hypergraphLaplacian_im_eq_zero, Complex.ofReal_im]

/-- Edge-sum corollary of Proposition 4.1 when `HasEdgeCardRange G T`. -/
theorem complexQuadForm_hypergraphLaplacian_eq_half_sum_edges {G : Hypergraph V} {T : ℕ}
    (hT : HasEdgeCardRange G T) (c : ℕ → ℝ) (θ : V → ℝ) :
    let ψ : V → ℂ := fun j ↦ Complex.exp ((θ j : ℂ) * Complex.I)
    star ψ ⬝ᵥ (((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ)) *ᵥ ψ) =
      (((1 / 2 : ℝ) * ∑ R ∈ G.edgeFinset, c R.card * periodicIncoherence θ R : ℝ) : ℂ) := by
  intro ψ
  rw [complexQuadForm_hypergraphLaplacian, totalPeriodicIncoherence_def,
    totalIncoherence_eq_sum_edges hT]

end PeriodicQuadForm

/-! ### 2. Complex Rayleigh–Ritz on `1ᗮ` and Unit-Circle Non-Proportionality -/

section ComplexRayleighRitz

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Homogeneous complex Rayleigh–Ritz bound on `1ᗮ`: for `∑ i, star (ψ i) = 0`,
`λ₂ * ∑ i, ‖ψ i‖^2 ≤ Re(ψᴴ L ψ)`. -/
theorem fiedlerEigenvalue_mul_norm_sq_le_re_complexQuadForm {G : Hypergraph V} {T : ℕ}
    {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V)
    {ψ : V → ℂ} (hψ0 : (∑ i : V, star (ψ i)) = 0) :
    fiedlerEigenvalue G T c hcard * (∑ i : V, ‖ψ i‖ ^ 2) ≤
      Complex.re (star ψ ⬝ᵥ ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ ψ)) := by
  let u : V → ℝ := fun i ↦ (ψ i).re
  let v : V → ℝ := fun i ↦ (ψ i).im
  have hu0 : u ⬝ᵥ (1 : V → ℝ) = 0 := by
    simpa [u, dotProduct, Complex.re_sum] using congrArg Complex.re hψ0
  have hv0 : v ⬝ᵥ (1 : V → ℝ) = 0 := by
    simpa [v, dotProduct, Complex.im_sum] using congrArg Complex.im hψ0
  have hnorm : (∑ i : V, ‖ψ i‖ ^ 2) = u ⬝ᵥ u + v ⬝ᵥ v := by
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [u, v, dotProduct, ← Finset.sum_add_distrib]
  have hru := fiedlerEigenvalue_mul_dotProduct_le_quadForm (G := G) hc hcard hu0
  have hrv := fiedlerEigenvalue_mul_dotProduct_le_quadForm (G := G) hc hcard hv0
  rw [complexQuadForm_hypergraphLaplacian_re, hnorm]
  change fiedlerEigenvalue G T c hcard * (u ⬝ᵥ u + v ⬝ᵥ v) ≤
    u ⬝ᵥ (hypergraphLaplacian G T c *ᵥ u) + v ⬝ᵥ (hypergraphLaplacian G T c *ᵥ v)
  linarith

/-- **Complex Rayleigh–Ritz Theorem on `1ᗮ`** (lines 354–363): for any unit complex vector
`ψ : V → ℂ` with `∑ i, star (ψ i) = 0`, `λ₂ ≤ Re(ψᴴ L ψ)`. -/
theorem fiedlerEigenvalue_le_re_complexQuadForm_of_orth_one {G : Hypergraph V} {T : ℕ}
    {c : ℕ → ℝ} (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hcard : 2 ≤ Fintype.card V)
    {ψ : V → ℂ} (hψ1 : (∑ i : V, ‖ψ i‖ ^ 2) = 1)
    (hψ0 : (∑ i : V, star (ψ i)) = 0) :
    fiedlerEigenvalue G T c hcard ≤
      Complex.re (star ψ ⬝ᵥ ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ ψ)) := by
  have h := fiedlerEigenvalue_mul_norm_sq_le_re_complexQuadForm (G := G) hc hcard hψ0
  rwa [hψ1, mul_one] at h

/-- Embedding the real Fiedler eigenvector `v^{[2]}` into `V → ℂ` attains `λ₂`. -/
theorem re_complexQuadForm_ofReal_fiedlerVector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    Complex.re (star (fun i ↦ (fiedlerVector G T c hcard i : ℂ)) ⬝ᵥ
      ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ
        (fun i ↦ (fiedlerVector G T c hcard i : ℂ)))) =
      fiedlerEigenvalue G T c hcard := by
  rw [complexQuadForm_hypergraphLaplacian_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  rw [quadForm_fiedlerVector]
  have h0 : (fun _ : V ↦ (0 : ℝ)) ⬝ᵥ (hypergraphLaplacian G T c *ᵥ fun _ : V ↦ (0 : ℝ)) = 0 := by
    simp [dotProduct]
  linarith

/-- Full complex quadratic-form value `ψᴴ L ψ = (λ₂ : ℂ)` when `ψ_j = (v^{[2]}_j : ℂ)`. -/
theorem complexQuadForm_ofReal_fiedlerVector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (hcard : 2 ≤ Fintype.card V) :
    star (fun i ↦ (fiedlerVector G T c hcard i : ℂ)) ⬝ᵥ
      ((hypergraphLaplacian G T c).map (algebraMap ℝ ℂ) *ᵥ
        (fun i ↦ (fiedlerVector G T c hcard i : ℂ))) =
      (fiedlerEigenvalue G T c hcard : ℂ) := by
  apply Complex.ext
  · exact (re_complexQuadForm_ofReal_fiedlerVector G T c hcard).trans (Complex.ofReal_re _).symm
  · exact (complexQuadForm_hypergraphLaplacian_im_eq_zero G T c _).trans
      (Complex.ofReal_im _).symm

omit [DecidableEq V] in
/-- When `|V|` is odd, no unit real vector `x : V → ℝ` orthogonal to `1` can be proportional to a
unit-circle vector `j ↦ exp(i θ_j)` (lines 364–366). -/
theorem not_exists_const_mul_exp_of_odd_card (hodd : Odd (Fintype.card V)) {x : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx0 : x ⬝ᵥ (1 : V → ℝ) = 0) :
    ¬ ∃ (α : ℂ) (θ : V → ℝ), ∀ j : V, (x j : ℂ) = α * Complex.exp ((θ j : ℂ) * Complex.I) := by
  classical
  rintro ⟨α, θ, h⟩
  have habs : ∀ j : V, |x j| = ‖α‖ := fun j ↦ by
    have hj := congrArg norm (h j)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at hj
    exact hj
  have hα_ne : ‖α‖ ≠ 0 := fun h0 ↦ by
    have hx_zero : ∀ j : V, x j = 0 := fun j ↦ abs_eq_zero.mp (habs j ▸ h0)
    have hdot0 : x ⬝ᵥ x = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hx_zero j]
    linarith
  let p : V → Prop := fun j ↦ x j = ‖α‖
  have hsum_split : (∑ j : V, x j) =
      ((Finset.univ.filter p).card : ℝ) * ‖α‖ +
        ((Finset.univ.filter fun j ↦ ¬ p j).card : ℝ) * (-‖α‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p x]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    · have hneg : ∀ j ∈ Finset.univ.filter (fun j ↦ ¬ p j), x j = -‖α‖ := fun j hj ↦ by
        rcases (abs_eq (norm_nonneg α)).mp (habs j) with hp | hn
        · exact absurd hp (Finset.mem_filter.mp hj).2
        · exact hn
      rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul]
  have hsum0 : (∑ j : V, x j) = 0 := by simpa [dotProduct] using hx0
  have hcard_eq : (Finset.univ.filter p).card = (Finset.univ.filter fun j ↦ ¬ p j).card := by
    have hmul : (((Finset.univ.filter p).card : ℝ) -
        ((Finset.univ.filter fun j ↦ ¬ p j).card : ℝ)) * ‖α‖ = 0 := by linarith
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hα_ne))
  have hpart : (Finset.univ.filter p).card + (Finset.univ.filter fun j ↦ ¬ p j).card =
      Fintype.card V := by
    simpa [Finset.sum_filter] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) p (fun _ ↦ (1 : ℕ)))
  obtain ⟨k, hk⟩ := hodd
  omega

/-- When `|V|` is odd, `hc` holds, and `binarizedGraph G T c` is connected, `v^{[2]}` cannot be
proportional to a unit-circle vector `j ↦ exp(i θ_j)` (lines 364–366). -/
theorem fiedlerVector_not_const_mul_exp_of_odd_card {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (hcard : 2 ≤ Fintype.card V) (hodd : Odd (Fintype.card V)) :
    ¬ ∃ (α : ℂ) (θ : V → ℝ),
      ∀ j : V, (fiedlerVector G T c hcard j : ℂ) = α * Complex.exp ((θ j : ℂ) * Complex.I) :=
  not_exists_const_mul_exp_of_odd_card hodd
    (fiedlerVector_dotProduct_self G T c hcard)
    (fiedlerVector_dotProduct_one hc hconn hcard)

end ComplexRayleighRitz

/-! ### 3. Third Eigenpair, Phase Angles, Algorithm 2, and Weight Scaling -/

section PhaseAngles

variable {V : Type*}

/-- Principal phase angles `θ_i = angle(v^{[2]}_i + i v^{[3]}_i) ∈ (-π, π]`. -/
noncomputable def periodicPhaseAngles (v2 v3 : V → ℝ) : V → ℝ :=
  fun i ↦ Complex.arg ((v2 i : ℂ) + (v3 i : ℂ) * Complex.I)

/-- Unfolding lemma for `periodicPhaseAngles`. -/
lemma periodicPhaseAngles_def (v2 v3 : V → ℝ) :
    periodicPhaseAngles v2 v3 = fun i ↦ Complex.arg ((v2 i : ℂ) + (v3 i : ℂ) * Complex.I) := by
  unfold periodicPhaseAngles; rfl

/-- Every phase angle produced by `periodicPhaseAngles v2 v3` lies in `(-π, π]`. -/
theorem periodicPhaseAngles_mem_Ioc (v2 v3 : V → ℝ) (i : V) :
    periodicPhaseAngles v2 v3 i ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [periodicPhaseAngles_def]; exact Complex.arg_mem_Ioc _

/-- Polar decomposition `|v^{[2]}_i + i v^{[3]}_i| * exp(i θ_i) = v^{[2]}_i + i v^{[3]}_i`. -/
theorem polar_decomp_periodicPhaseAngles (v2 v3 : V → ℝ) (i : V) :
    (‖(v2 i : ℂ) + (v3 i : ℂ) * Complex.I‖ : ℂ) *
        Complex.exp ((periodicPhaseAngles v2 v3 i : ℂ) * Complex.I) =
      (v2 i : ℂ) + (v3 i : ℂ) * Complex.I := by
  rw [periodicPhaseAngles_def]; exact Complex.norm_mul_exp_arg_mul_I _

/-- Every phase angle produced by `periodicPhaseAngles v2 v3` lies in `[-π, π]`
(, `main.tex:373`). -/
theorem periodicPhaseAngles_mem_Icc (v2 v3 : V → ℝ) (i : V) :
    periodicPhaseAngles v2 v3 i ∈ Set.Icc (-Real.pi) Real.pi :=
  Set.Ioc_subset_Icc_self (periodicPhaseAngles_mem_Ioc v2 v3 i)

end PhaseAngles

section ThirdEigenpairAndAlgo2

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def laplacianBasis (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace

private lemma laplacianBasis_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) :
    laplacianBasis G T c = (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace := rfl

private lemma hypergraphLaplacian_mulVec_laplacianBasis
    (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (k : Fin (Fintype.card V)) :
    hypergraphLaplacian G T c *ᵥ (laplacianBasis G T c k).ofLp =
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc k.rev •
        (laplacianBasis G T c k).ofLp := by
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hypergraphLaplacian G T c)
  have h := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k)
  ext v; have hv := congr_fun h v
  simp only [laplacianBasis, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, Fin.rev_rev,
    PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hv ⊢
  exact hv

/-- The third smallest ascending eigenvalue `λ₃` of `hypergraphLaplacian G T c`. -/
noncomputable def thirdEigenvalue (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) : ℝ :=
  (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩

/-- Unfolding lemma for `thirdEigenvalue`. -/
lemma thirdEigenvalue_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    thirdEigenvalue G T c h3 =
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ := by
  unfold thirdEigenvalue; rfl

/-- The unit third eigenvector `v^{[3]}` corresponding to `λ₃`. -/
noncomputable def thirdEigenvector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) : V → ℝ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
    (⟨2, h3⟩ : Fin (Fintype.card V)).rev).ofLp

/-- Unfolding lemma for `thirdEigenvector`. -/
lemma thirdEigenvector_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    thirdEigenvector G T c h3 =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_hypergraphLaplacian G T c)).eigenvectorBasis finrank_euclideanSpace
        (⟨2, h3⟩ : Fin (Fintype.card V)).rev).ofLp := by
  unfold thirdEigenvector; rfl

/-- `thirdEigenvector` is an eigenvector of `hypergraphLaplacian G T c` with eigenvalue `λ₃`. -/
theorem hypergraphLaplacian_mulVec_thirdEigenvector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    hypergraphLaplacian G T c *ᵥ thirdEigenvector G T c h3 =
      thirdEigenvalue G T c h3 • thirdEigenvector G T c h3 := by
  rw [thirdEigenvector_def, ← laplacianBasis_def, hypergraphLaplacian_mulVec_laplacianBasis,
    Fin.rev_rev, thirdEigenvalue_def]

/-- `thirdEigenvector` has unit Euclidean norm (`v^{[3]} ⬝ᵥ v^{[3]} = 1`). -/
theorem thirdEigenvector_dotProduct_self (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    thirdEigenvector G T c h3 ⬝ᵥ thirdEigenvector G T c h3 = 1 := by
  set idx₂ : Fin (Fintype.card V) := ⟨2, h3⟩
  have hsq : ‖laplacianBasis G T c idx₂.rev‖ ^ 2 = 1 := by
    rw [(laplacianBasis G T c).orthonormal.1 idx₂.rev, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [thirdEigenvector_def, laplacianBasis, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    using hsq

/-- Under `hc` and connectedness, `thirdEigenvector` is orthogonal to `1`. -/
theorem thirdEigenvector_dotProduct_one {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.Icc 2 T, 0 ≤ c t) (hconn : (binarizedGraph G T c).Connected)
    (h3 : 3 ≤ Fintype.card V) : thirdEigenvector G T c h3 ⬝ᵥ (1 : V → ℝ) = 0 :=
  eigenvector_dotProduct_one_eq_zero G T c (hypergraphLaplacian_mulVec_thirdEigenvector G T c h3)
    (eigenvaluesInc_hypergraphLaplacian_pos_of_one_le hc hconn (k := ⟨2, h3⟩)
      (show 1 ≤ 2 from by decide)).ne'

/-- `fiedlerVector` and `thirdEigenvector` are orthogonal (`v^{[2]} ⬝ᵥ v^{[3]} = 0`). -/
theorem fiedlerVector_dotProduct_thirdEigenvector (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    fiedlerVector G T c (Nat.le_of_succ_le h3) ⬝ᵥ thirdEigenvector G T c h3 = 0 := by
  set idx₁ : Fin (Fintype.card V) := ⟨1, Nat.lt_of_lt_of_le (by decide) (Nat.le_of_succ_le h3)⟩
  set idx₂ : Fin (Fintype.card V) := ⟨2, h3⟩
  have hne : idx₁.rev ≠ idx₂.rev := fun h ↦ by
    have := congrArg Fin.rev h
    simp only [idx₁, idx₂, Fin.rev_rev, Fin.mk.injEq] at this; omega
  have horth : ⟪laplacianBasis G T c idx₁.rev, laplacianBasis G T c idx₂.rev⟫_ℝ = 0 :=
    (laplacianBasis G T c).orthonormal.2 hne
  simpa [fiedlerVector_def, thirdEigenvector_def, laplacianBasis, PiLp.inner_apply, dotProduct,
    mul_comm] using horth

/-- **Algorithm 2**: Periodic Hypergraph Embedding assigning each
node `i : V` its phase angle `θ_i ∈ [0, 2π)` from `v^{[2]}_i + i v^{[3]}_i`. -/
noncomputable def periodicSpectralEmbedding (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) : V → ℝ :=
  fun i ↦
    let φ := periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
      (thirdEigenvector G T c h3) i
    if φ < 0 then φ + 2 * Real.pi else φ

/-- Unfolding lemma for `periodicSpectralEmbedding`. -/
lemma periodicSpectralEmbedding_def (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) :
    periodicSpectralEmbedding G T c h3 = fun i ↦
      let φ := periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
        (thirdEigenvector G T c h3) i
      if φ < 0 then φ + 2 * Real.pi else φ := by
  unfold periodicSpectralEmbedding; rfl

/-- Every angle in `periodicSpectralEmbedding G T c h3` lies in `[0, 2π)`. -/
theorem periodicSpectralEmbedding_mem_Ico (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) (i : V) :
    periodicSpectralEmbedding G T c h3 i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [periodicSpectralEmbedding_def]; dsimp only
  set v2 := fiedlerVector G T c (Nat.le_of_succ_le h3)
  set v3 := thirdEigenvector G T c h3
  obtain ⟨hgt, hle⟩ := periodicPhaseAngles_mem_Ioc v2 v3 i
  split_ifs with hneg
  · exact ⟨by linarith [Real.pi_pos], by linarith⟩
  · exact ⟨by linarith, by linarith [Real.pi_pos]⟩

/-- Polar decomposition for `periodicSpectralEmbedding`:
`|v^{[2]}_i + i v^{[3]}_i| * exp(i θ_i) = v^{[2]}_i + i v^{[3]}_i`. -/
theorem polar_decomp_periodicSpectralEmbedding (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) (i : V) :
    (‖(fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I‖ : ℂ) *
        Complex.exp ((periodicSpectralEmbedding G T c h3 i : ℂ) * Complex.I) =
      (fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I := by
  rw [periodicSpectralEmbedding_def]; dsimp only
  set v2 := fiedlerVector G T c (Nat.le_of_succ_le h3)
  set v3 := thirdEigenvector G T c h3
  set φ := periodicPhaseAngles v2 v3 i
  split_ifs
  · rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact polar_decomp_periodicPhaseAngles v2 v3 i
  · exact polar_decomp_periodicPhaseAngles v2 v3 i

/-- Real and imaginary parts of `polar_decomp_periodicSpectralEmbedding`:
`r_i * cos θ_i = v^{[2]}_i` and `r_i * sin θ_i = v^{[3]}_i` where
`r_i = ‖v^{[2]}_i + i v^{[3]}_i‖`. -/
theorem cos_sin_periodicSpectralEmbedding (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) (i : V) :
    ‖(fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I‖ *
        Real.cos (periodicSpectralEmbedding G T c h3 i) =
      fiedlerVector G T c (Nat.le_of_succ_le h3) i ∧
    ‖(fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I‖ *
        Real.sin (periodicSpectralEmbedding G T c h3 i) =
      thirdEigenvector G T c h3 i := by
  have h := polar_decomp_periodicSpectralEmbedding G T c h3 i
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] at hre
  simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.add_im,
    Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at him
  exact ⟨hre, him⟩

/-- `periodicSpectralEmbedding` (`[0, 2π)`) and `periodicPhaseAngles` (`(-π, π]`) determine the
same unit-circle point `exp(i θ_j)` at every vertex `j` (`main.tex:373, 396`). -/
theorem exp_periodicSpectralEmbedding_eq_phaseAngles (G : Hypergraph V) (T : ℕ) (c : ℕ → ℝ)
    (h3 : 3 ≤ Fintype.card V) (i : V) :
    Complex.exp ((periodicSpectralEmbedding G T c h3 i : ℂ) * Complex.I) =
      Complex.exp ((periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
        (thirdEigenvector G T c h3) i : ℂ) * Complex.I) := by
  rw [periodicSpectralEmbedding_def]
  dsimp only
  split_ifs
  · rw [show ((periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
        (thirdEigenvector G T c h3) i + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
          (thirdEigenvector G T c h3) i : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rfl

/-- Periodic incoherence `I_per(·, R)` agrees on `periodicSpectralEmbedding` and
`periodicPhaseAngles` (`main.tex:373, 396`). -/
theorem periodicIncoherence_periodicSpectralEmbedding_eq_phaseAngles (G : Hypergraph V) (T : ℕ)
    (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) (R : Finset V) :
    periodicIncoherence (periodicSpectralEmbedding G T c h3) R =
      periodicIncoherence (periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
        (thirdEigenvector G T c h3)) R := by
  simp only [periodicIncoherence_def, exp_periodicSpectralEmbedding_eq_phaseAngles]

/-- Total periodic incoherence `η_per(G, ·)` agrees on `periodicSpectralEmbedding` and
`periodicPhaseAngles` (`main.tex:373, 396`). -/
theorem totalPeriodicIncoherence_periodicSpectralEmbedding_eq_phaseAngles (G : Hypergraph V)
    (T : ℕ) (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    totalPeriodicIncoherence G T c (periodicSpectralEmbedding G T c h3) =
      totalPeriodicIncoherence G T c
        (periodicPhaseAngles (fiedlerVector G T c (Nat.le_of_succ_le h3))
          (thirdEigenvector G T c h3)) := by
  simp only [totalPeriodicIncoherence_def, totalIncoherence_def,
    periodicIncoherence_periodicSpectralEmbedding_eq_phaseAngles]

/-- Scaling all hyperedge weights `c` by `α : ℝ` scales `hypergraphLaplacian` by `α`
(line 683: only the relative weights matter). -/
theorem hypergraphLaplacian_smul_weights (G : Hypergraph V) (T : ℕ) (α : ℝ) (c : ℕ → ℝ) :
    hypergraphLaplacian G T (fun t ↦ α * c t) = α • hypergraphLaplacian G T c := by
  rw [hypergraphLaplacian_def, hypergraphLaplacian_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]

/-- Scaling weights `c` by `α ≥ 0` scales `thirdEigenvalue` by `α` (`main.tex:683`). -/
theorem thirdEigenvalue_smul_weights (G : Hypergraph V) (T : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (c : ℕ → ℝ) (h3 : 3 ≤ Fintype.card V) :
    thirdEigenvalue G T (fun t ↦ α * c t) h3 = α * thirdEigenvalue G T c h3 := by
  rw [thirdEigenvalue_def, thirdEigenvalue_def,
    eigenvaluesInc_hypergraphLaplacian_smul_weights G T hα c]

/-- Under `SpectralConnectedAssump G T c` and simplicity of `λ₃`, any unit eigenvector
`x : V → ℝ` of `hypergraphLaplacian G T c` with eigenvalue `λ₃` equals `±thirdEigenvector`. -/
theorem eq_or_eq_neg_thirdEigenvector_of_mulVec_eq {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) (h3 : 3 ≤ Fintype.card V)
    (h3_simple : ∀ h4 : 4 ≤ Fintype.card V,
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ <
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨3, h4⟩)
    {x : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (heig : hypergraphLaplacian G T c *ᵥ x = thirdEigenvalue G T c h3 • x) :
    x = thirdEigenvector G T c h3 ∨ x = -thirdEigenvector G T c h3 := by
  set hL := isHermitian_hypergraphLaplacian G T c
  set b := laplacianBasis G T c
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 x
  set idx₂ : Fin (Fintype.card V) := ⟨2, h3⟩
  set i₂ : Fin (Fintype.card V) := idx₂.rev
  have hT : (hypergraphLaplacian G T c).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  have hu_eig : (hypergraphLaplacian G T c).toEuclideanLin u = hL.eigenvalues₀ i₂ • u := by
    apply WithLp.ofLp_injective 2
    have hlam : hL.eigenvalues₀ i₂ = thirdEigenvalue G T c h3 := by
      rw [thirdEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    simpa [u, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hlam] using heig
  have hrepr_zero : ∀ i : Fin (Fintype.card V), i ≠ i₂ → b.repr u i = 0 := fun i hi ↦ by
    have hmul : (hL.eigenvalues₀ i - hL.eigenvalues₀ i₂) * b.repr u i = 0 := by
      have hsym : ⟪(hypergraphLaplacian G T c).toEuclideanLin (b i), u⟫_ℝ =
          ⟪b i, (hypergraphLaplacian G T c).toEuclideanLin u⟫_ℝ := hT (b i) u
      have hlhs : ⟪(hypergraphLaplacian G T c).toEuclideanLin (b i), u⟫_ℝ =
          hL.eigenvalues₀ i * b.repr u i := by
        have hb := hT.apply_eigenvectorBasis finrank_euclideanSpace i
        rw [← laplacianBasis_def] at hb
        dsimp only [b]
        rw [hb, inner_smul_left, RCLike.conj_to_real, ← (laplacianBasis G T c).repr_apply_apply]
        rfl
      have hrhs : ⟪b i, (hypergraphLaplacian G T c).toEuclideanLin u⟫_ℝ =
          hL.eigenvalues₀ i₂ * b.repr u i := by
        rw [hu_eig, inner_smul_right, ← b.repr_apply_apply]
      linarith
    have hi_rev_ne : i.rev.1 ≠ 2 := fun h2 ↦ hi (by
      have hrev : i.rev = idx₂ := Fin.ext h2
      simpa only [Fin.rev_rev] using congrArg Fin.rev hrev)
    have hne : hL.eigenvalues₀ i ≠ hL.eigenvalues₀ i₂ := by
      rw [show hL.eigenvalues₀ i = hL.eigenvaluesInc i.rev by
            rw [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev],
          show hL.eigenvalues₀ i₂ = hL.eigenvaluesInc idx₂ by
            rw [Matrix.IsHermitian.eigenvaluesInc_def]]
      by_cases h0 : i.rev.1 = 0
      · have hi0 : i.rev = ⟨0, by omega⟩ := Fin.ext h0
        have hlam0 : hL.eigenvaluesInc i.rev = 0 := by
          rw [hi0]
          exact eigenvaluesInc_hypergraphLaplacian_zero hassump.weights_nonneg (by omega)
        have hpos : 0 < hL.eigenvaluesInc idx₂ :=
          eigenvaluesInc_hypergraphLaplacian_pos_of_one_le hassump.weights_nonneg
            hassump.connected (k := idx₂) (by dsimp [idx₂]; decide)
        linarith
      · by_cases h1 : i.rev.1 = 1
        · have hi1 : i.rev = ⟨1, by omega⟩ := Fin.ext h1
          have hlt := hassump.fiedler_simple h3
          rw [← hi1] at hlt
          exact hlt.ne
        · have hge3 : 3 ≤ i.rev.1 := by omega
          have h4 : 4 ≤ Fintype.card V := by have := i.rev.2; omega
          have hlt := h3_simple h4
          have hmono := hL.eigenvaluesInc_mono
            (show (⟨3, h4⟩ : Fin (Fintype.card V)) ≤ i.rev by
              rw [Fin.le_def]; dsimp only; exact hge3)
          exact (lt_of_lt_of_le hlt hmono).ne'
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hu_eq : u = (b.repr u i₂) • b i₂ := by
    conv_lhs => rw [← b.sum_repr u]
    exact Finset.sum_eq_single i₂ (fun i _ hi ↦ by simp [hrepr_zero i hi])
      (fun hi ↦ (hi (Finset.mem_univ i₂)).elim)
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [u, dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self] using hx1
  have hcoeff_sq : (b.repr u i₂) ^ 2 = 1 := by
    have hnorm : ‖u‖ ^ 2 = (b.repr u i₂) ^ 2 := by
      conv_lhs => rw [hu_eq]
      rw [norm_smul, b.orthonormal.1 i₂, mul_one, Real.norm_eq_abs, sq_abs]
    linarith
  rcases sq_eq_one_iff.mp hcoeff_sq with hc1 | hcm1
  · left
    have hvec := congrArg WithLp.ofLp hu_eq
    rw [hc1, one_smul] at hvec
    rw [thirdEigenvector_def, ← laplacianBasis_def]
    exact hvec
  · right
    have hvec := congrArg WithLp.ofLp hu_eq
    rw [hcm1, neg_one_smul] at hvec
    rw [thirdEigenvector_def, ← laplacianBasis_def]
    exact hvec

/-- Under `SpectralConnectedAssump G T c` and simplicity of `λ₃`, scaling weights `c` by
`α > 0` leaves `thirdEigenvector` invariant up to sign (`main.tex:683`). -/
theorem thirdEigenvector_smul_weights {G : Hypergraph V} {T : ℕ} {c : ℕ → ℝ}
    (hassump : SpectralConnectedAssump G T c) (h3 : 3 ≤ Fintype.card V)
    (h3_simple : ∀ h4 : 4 ≤ Fintype.card V,
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ <
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨3, h4⟩)
    {α : ℝ} (hα : 0 < α) :
    thirdEigenvector G T (fun t ↦ α * c t) h3 = thirdEigenvector G T c h3 ∨
      thirdEigenvector G T (fun t ↦ α * c t) h3 = -thirdEigenvector G T c h3 := by
  let c' : ℕ → ℝ := fun t ↦ α * c t
  have hx1 : thirdEigenvector G T c' h3 ⬝ᵥ thirdEigenvector G T c' h3 = 1 :=
    thirdEigenvector_dotProduct_self G T c' h3
  have heig' := hypergraphLaplacian_mulVec_thirdEigenvector G T c' h3
  rw [hypergraphLaplacian_smul_weights G T α c, thirdEigenvalue_smul_weights G T hα.le c h3,
    Matrix.smul_mulVec, mul_smul] at heig'
  exact eq_or_eq_neg_thirdEigenvector_of_mulVec_eq hassump h3 h3_simple hx1
    ((smul_right_inj hα.ne').mp heig')

omit [Fintype V] [DecidableEq V] in
private lemma periodicIncoherence_periodicPhaseAngles_sign_inv
    (v2 v3 v2' v3' : V → ℝ) (hv2 : v2' = v2 ∨ v2' = -v2) (hv3 : v3' = v3 ∨ v3' = -v3)
    (hnz : ∀ i : V, (v2 i : ℂ) + (v3 i : ℂ) * Complex.I ≠ 0) (R : Finset V) :
    periodicIncoherence (periodicPhaseAngles v2' v3') R =
      periodicIncoherence (periodicPhaseAngles v2 v3) R := by
  have exp_arg : ∀ z : ℂ, z ≠ 0 →
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := fun z hz ↦ by
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact eq_div_of_mul_eq hnorm (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I z)
  let z : V → ℂ := fun i ↦ (v2 i : ℂ) + (v3 i : ℂ) * Complex.I
  have hunit : ∀ i : V, Complex.exp ((periodicPhaseAngles v2 v3 i : ℂ) * Complex.I) =
      z i / (‖z i‖ : ℂ) := fun i ↦ by
    rw [periodicPhaseAngles_def]
    exact exp_arg (z i) (hnz i)
  rcases hv2 with hv2 | hv2 <;> rcases hv3 with hv3 | hv3
  · rw [hv2, hv3]
  · rw [hv2, hv3]
    have hunit' : ∀ i : V,
        Complex.exp ((periodicPhaseAngles v2 (-v3) i : ℂ) * Complex.I) =
          star (z i / (‖z i‖ : ℂ)) := fun i ↦ by
      let z' : ℂ := (v2 i : ℂ) + ((-v3 i : ℝ) : ℂ) * Complex.I
      have hz' : z' = star (z i) := by
        simp [z, z', Complex.conj_I]
      have hne' : z' ≠ 0 := by rw [hz']; exact star_ne_zero.mpr (hnz i)
      rw [periodicPhaseAngles_def]
      calc Complex.exp ((Complex.arg z' : ℂ) * Complex.I)
          = z' / (‖z'‖ : ℂ) := exp_arg z' hne'
        _ = star (z i) / (‖z i‖ : ℂ) := by rw [hz', norm_star]
        _ = star (z i / (‖z i‖ : ℂ)) := by
            rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
    simp only [periodicIncoherence_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hunit' i, hunit' j, hunit i, hunit j, ← star_sub, norm_star]
  · rw [hv2, hv3]
    have hunit' : ∀ i : V,
        Complex.exp ((periodicPhaseAngles (-v2) v3 i : ℂ) * Complex.I) =
          -star (z i / (‖z i‖ : ℂ)) := fun i ↦ by
      let z' : ℂ := ((-v2 i : ℝ) : ℂ) + (v3 i : ℂ) * Complex.I
      have hz' : z' = -star (z i) := by
        simp [z, z', Complex.conj_I]
        ring
      have hne' : z' ≠ 0 := by rw [hz', neg_ne_zero]; exact star_ne_zero.mpr (hnz i)
      rw [periodicPhaseAngles_def]
      calc Complex.exp ((Complex.arg z' : ℂ) * Complex.I)
          = z' / (‖z'‖ : ℂ) := exp_arg z' hne'
        _ = -star (z i) / (‖z i‖ : ℂ) := by rw [hz', norm_neg, norm_star]
        _ = -star (z i / (‖z i‖ : ℂ)) := by
            rw [neg_div, Complex.star_def, map_div₀, Complex.conj_ofReal]
    simp only [periodicIncoherence_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hunit' i, hunit' j, hunit i, hunit j, neg_sub_neg, ← star_sub, norm_star, norm_sub_rev]
  · rw [hv2, hv3]
    have hunit' : ∀ i : V,
        Complex.exp ((periodicPhaseAngles (-v2) (-v3) i : ℂ) * Complex.I) =
          -(z i / (‖z i‖ : ℂ)) := fun i ↦ by
      let z' : ℂ := ((-v2 i : ℝ) : ℂ) + ((-v3 i : ℝ) : ℂ) * Complex.I
      have hz' : z' = -z i := by
        simp [z, z']
        ring
      have hne' : z' ≠ 0 := by rw [hz', neg_ne_zero]; exact hnz i
      rw [periodicPhaseAngles_def]
      calc Complex.exp ((Complex.arg z' : ℂ) * Complex.I)
          = z' / (‖z'‖ : ℂ) := exp_arg z' hne'
        _ = -(z i / (‖z i‖ : ℂ)) := by rw [hz', norm_neg, neg_div]
    simp only [periodicIncoherence_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hunit' i, hunit' j, hunit i, hunit j, neg_sub_neg, norm_sub_rev]

/-- Under `SpectralConnectedAssump G T c`, simplicity of `λ₃`, and non-vanishing of
`v^{[2]}_i + i v^{[3]}_i`, scaling all weights `c` by `α > 0` leaves `periodicIncoherence` of
`periodicSpectralEmbedding` invariant (`main.tex:683`). -/
theorem periodicIncoherence_periodicSpectralEmbedding_smul_weights {G : Hypergraph V} {T : ℕ}
    {c : ℕ → ℝ} (hassump : SpectralConnectedAssump G T c) (h3 : 3 ≤ Fintype.card V)
    (h3_simple : ∀ h4 : 4 ≤ Fintype.card V,
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ <
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨3, h4⟩)
    {α : ℝ} (hα : 0 < α)
    (hnz : ∀ i : V,
      (fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I ≠ 0)
    (R : Finset V) :
    periodicIncoherence (periodicSpectralEmbedding G T (fun t ↦ α * c t) h3) R =
      periodicIncoherence (periodicSpectralEmbedding G T c h3) R := by
  rw [periodicIncoherence_periodicSpectralEmbedding_eq_phaseAngles,
    periodicIncoherence_periodicSpectralEmbedding_eq_phaseAngles]
  have hv2 := linearSpectralEmbedding_smul_weights hassump hα
  simp only [linearSpectralEmbedding_def] at hv2
  have hv3 := thirdEigenvector_smul_weights hassump h3 h3_simple hα
  exact periodicIncoherence_periodicPhaseAngles_sign_inv
    (fiedlerVector G T c (Nat.le_of_succ_le h3)) (thirdEigenvector G T c h3)
    (fiedlerVector G T (fun t ↦ α * c t) (Nat.le_of_succ_le h3))
    (thirdEigenvector G T (fun t ↦ α * c t) h3) hv2 hv3 hnz R

/-- Under `SpectralConnectedAssump G T c`, simplicity of `λ₃`, and non-vanishing of
`v^{[2]}_i + i v^{[3]}_i`, scaling all weights `c` by `α > 0` scales
`totalPeriodicIncoherence` of `periodicSpectralEmbedding` by `α` (`main.tex:683`). -/
theorem totalPeriodicIncoherence_periodicSpectralEmbedding_smul_weights {G : Hypergraph V}
    {T : ℕ} {c : ℕ → ℝ} (hassump : SpectralConnectedAssump G T c) (h3 : 3 ≤ Fintype.card V)
    (h3_simple : ∀ h4 : 4 ≤ Fintype.card V,
      (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨2, h3⟩ <
        (isHermitian_hypergraphLaplacian G T c).eigenvaluesInc ⟨3, h4⟩)
    {α : ℝ} (hα : 0 < α)
    (hnz : ∀ i : V,
      (fiedlerVector G T c (Nat.le_of_succ_le h3) i : ℂ) +
        (thirdEigenvector G T c h3 i : ℂ) * Complex.I ≠ 0) :
    totalPeriodicIncoherence G T (fun t ↦ α * c t)
        (periodicSpectralEmbedding G T (fun t ↦ α * c t) h3) =
      α * totalPeriodicIncoherence G T c (periodicSpectralEmbedding G T c h3) := by
  simp only [totalPeriodicIncoherence_def, totalIncoherence_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [periodicIncoherence_periodicSpectralEmbedding_smul_weights hassump h3 h3_simple hα hnz R]
  ring

/-- Setting `c 3 = 0` in the dyadic–triadic hypergraph Laplacian (`T = 3`) eliminates triangles
and reduces to `c 2 • orderLaplacian G 2` (line 687). -/
theorem hypergraphLaplacian_three_of_weight_three_zero (G : Hypergraph V) {c : ℕ → ℝ}
    (hc3 : c 3 = 0) :
    hypergraphLaplacian G 3 c = c 2 • orderLaplacian G 2 := by
  have hIcc : (Finset.Icc 2 3 : Finset ℕ) = {2, 3} := by decide
  rw [hypergraphLaplacian_def, hIcc,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, hc3, zero_smul, add_zero]

end ThirdEigenpairAndAlgo2

end Papers.arxiv_2207_13895
