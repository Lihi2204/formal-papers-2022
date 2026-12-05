module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Peng Chen,
Umberto Villa, and Omar Ghattas, "Derivative-Informed Neural Operator: An Efficient Framework
for High-Dimensional Parametric Derivative Learning", arXiv:2206.10745 (v2),
https://arxiv.org/abs/2206.10745. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2206_10745.InverseMetrics

import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Smooth Softplus Neural Operators and Coupled Lognormal Cubic Reaction-Diffusion PDE

Formalizes smooth `Real.softplus` neural operators on `NeuralNetwork.ANNChain` architectures
(Section 3.2: `softplusChainEval`, `contDiff_softplusChainEval_uncurry`,
`contDiff_softplusChainEval`, `exists_frobenius_paramJacobian_softplusChainEval_le`,
`memBochnerH1_softplusChainEval_of_isGaussian`) and constructs a non-degenerate coupled
three-parameter lognormal cubic reaction-diffusion PDE (`d_M = 3`, `d_U = 2`, `d_Q = 2`,
Section 3.1.1: `cardanoRoot`, `cardanoRadicand_add_pos`, `cardanoRadicand_sub_pos`,
`cardanoRadicand_mul`, `cardanoRoot_cubic_eq`, `eq_cardanoRoot_iff`, `contDiff_cardanoRoot_comp`,
`rdiffResidual`, `rdiffState`, `contDiff_rdiffResidual`, `contDiff_rdiffState`,
`rdiffResidual_eq_zero_iff`, `isUnit_paramJacobian_rdiffResidual_u`, `paramJacobian_rdiffState_eq`,
`exists_frobenius_paramJacobian_rdiffState_le`, `memBochnerH1_rdiffState_of_isGaussian`,
`singularValue_one_paramJacobian_rdiffState_pos`, `singularValue_zero_paramJacobian_rdiffState_pos`)
for Thomas O'Leary-Roseberry, Peng Chen, Umberto Villa, and Omar Ghattas, *Derivative-Informed
Neural Operator* (`jcp_dino_rev2.tex`, `arXiv:2206.10745v2`).
Errata: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10745

open Matrix MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix Matrix.Norms.Frobenius NNReal

/-! ### 1. Smooth Multi-Layer `Real.softplus` Neural Operators on `NeuralNetwork.ANNChain` -/

/-- Euclidean evaluation of a feedforward neural network with template `c₀`, flat parameter vector
`w : EuclideanSpace ℝ (Fin c₀.paramCount)`, and smooth activation `Real.softplus`. -/
def softplusChainEval {r_M r_Q : ℕ} (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) (z : EuclideanSpace ℝ (Fin r_M)) :
    EuclideanSpace ℝ (Fin r_Q) :=
  WithLp.toLp 2 (((c₀.ofParams w.ofLp).realize Real.softplus) z.ofLp)

/-- Definitional unfolding of `softplusChainEval`. -/
theorem softplusChainEval_def {r_M r_Q : ℕ} (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) (z : EuclideanSpace ℝ (Fin r_M)) :
    softplusChainEval c₀ w z =
      WithLp.toLp 2 (((c₀.ofParams w.ofLp).realize Real.softplus) z.ofLp) := by rfl

/-- Underlying coordinate vector of `softplusChainEval c₀ w z`. -/
@[simp, grind =] theorem ofLp_softplusChainEval {r_M r_Q : ℕ} (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) (z : EuclideanSpace ℝ (Fin r_M)) :
    (softplusChainEval c₀ w z).ofLp = ((c₀.ofParams w.ofLp).realize Real.softplus) z.ofLp := by rfl

private lemma contDiff_eval_ofParams (m n : ℕ) : ContDiff ℝ ⊤
    (fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
      (NeuralNetwork.AffineLayer.ofParams p.1).eval p.2) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ ⊤ fun p : (Fin (n * (m + 1)) → ℝ) × (Fin m → ℝ) ↦
    (∑ j : Fin m, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
      p.1 (finProdFinEquiv (i, Fin.last m))
  exact (ContDiff.sum fun j _ ↦
    ((contDiff_apply ℝ (fun _ ↦ ℝ) (finProdFinEquiv (i, j.castSucc))).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_snd)).add
    ((contDiff_apply ℝ (fun _ ↦ ℝ) (finProdFinEquiv (i, Fin.last m))).comp contDiff_fst)

/-- Joint $C^\infty$ smoothness of `(w, z) ↦ softplusChainEval c₀ w z` in both `(w, z)`. -/
theorem contDiff_softplusChainEval_uncurry {r_M r_Q : ℕ} (c₀ : NeuralNetwork.ANNChain r_M r_Q) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin c₀.paramCount) × EuclideanSpace ℝ (Fin r_M) ↦
      softplusChainEval c₀ p.1 p.2) := by
  have hsp : ContDiff ℝ ⊤ Real.softplus :=
    (funext fun z ↦ (Real.rescaledSoftplus_one z).symm) ▸ Real.contDiff_rescaledSoftplus 1
  have hreal {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
      ContDiff ℝ ⊤ (fun p : (Fin c.paramCount → ℝ) × (Fin m → ℝ) ↦
        (c.ofParams p.1).realize Real.softplus p.2) := by
    induction c with
    | single _ => exact contDiff_eval_ofParams _ _
    | @cons m k n _ tail₀ ih =>
      let P := (Fin (k * (m + 1) + tail₀.paramCount) → ℝ) × (Fin m → ℝ)
      have hhead : ContDiff ℝ ⊤ (fun p : P ↦ fun i : Fin (k * (m + 1)) ↦ p.1 (Fin.castAdd _ i)) :=
        contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.castAdd _ i)).comp contDiff_fst
      have htail : ContDiff ℝ ⊤ (fun p : P ↦ fun i : Fin tail₀.paramCount ↦ p.1 (Fin.natAdd _ i)) :=
        contDiff_pi.mpr fun i ↦ (contDiff_apply ℝ (fun _ ↦ ℝ) (Fin.natAdd _ i)).comp contDiff_fst
      have hact : ContDiff ℝ ⊤ (NeuralNetwork.multidimAct Real.softplus (d := k)) :=
        contDiff_pi.mpr fun i ↦ hsp.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)
      exact ih.comp (htail.prodMk (hact.comp
        ((contDiff_eval_ofParams m k).comp (hhead.prodMk contDiff_snd))))
  let eW := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin c₀.paramCount ↦ ℝ)
  let eM := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r_M ↦ ℝ)
  let eQ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r_Q ↦ ℝ)
  exact eQ.symm.contDiff.comp ((hreal c₀).comp
    ((eW.contDiff.comp contDiff_fst).prodMk (eM.contDiff.comp contDiff_snd)))

/-- Smoothness ($C^\infty$) of `softplusChainEval c₀ w` on `EuclideanSpace ℝ (Fin r_M)`. -/
theorem contDiff_softplusChainEval {r_M r_Q : ℕ} (c₀ : NeuralNetwork.ANNChain r_M r_Q)
    (w : EuclideanSpace ℝ (Fin c₀.paramCount)) : ContDiff ℝ ⊤ (softplusChainEval c₀ w) :=
  (contDiff_softplusChainEval_uncurry c₀).comp (contDiff_const.prodMk contDiff_id)

/-- Uniform Frobenius norm bound on `paramJacobian (softplusChainEval c₀ w) z` across all `z`. -/
theorem exists_frobenius_paramJacobian_softplusChainEval_le {r_M r_Q : ℕ}
    (c₀ : NeuralNetwork.ANNChain r_M r_Q) (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    ∃ C ≥ 0, ∀ z : EuclideanSpace ℝ (Fin r_M),
      ‖paramJacobian (softplusChainEval c₀ w) z‖ ≤ C := by
  have hact (d : ℕ) : LipschitzWith 1 (NeuralNetwork.multidimAct Real.softplus (d := d)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun i ↦
      (Real.lipschitzWith_softplus.dist_le_mul (x i) (y i)).trans
        (by simpa using dist_le_pi_dist x y i)
  have haff {a b : ℕ} (L : NeuralNetwork.AffineLayer a b) : ∃ K, LipschitzWith K L.eval := by
    let T := (Matrix.mulVecLin L.weight).toContinuousLinearMap
    refine ⟨‖T‖₊, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    have hd : dist (L.eval x) (L.eval y) = dist (T x) (T y) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; ext i; simp [NeuralNetwork.AffineLayer.eval_def, T]
    exact hd ▸ T.lipschitzWith.dist_le_mul x y
  have hchain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
      ∃ K : ℝ≥0, LipschitzWith K (c.realize Real.softplus) := by
    induction c with
    | single L => exact haff L
    | @cons m k n head _ ih =>
      obtain ⟨K_t, hK_t⟩ := ih; obtain ⟨K_h, hK_h⟩ := haff head
      exact ⟨K_t * (1 * K_h), hK_t.comp ((hact k).comp hK_h)⟩
  let eM := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r_M ↦ ℝ)).toContinuousLinearMap
  let eQ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r_Q ↦ ℝ)).symm.toContinuousLinearMap
  obtain ⟨K, hK⟩ := hchain (c₀.ofParams w.ofLp); set g := softplusChainEval c₀ w
  have hlip : LipschitzWith (‖eQ‖₊ * (K * ‖eM‖₊)) g :=
    eQ.lipschitzWith.comp (hK.comp eM.lipschitzWith)
  refine ⟨√(r_M : ℝ) * ↑(‖eQ‖₊ * (K * ‖eM‖₊)), by positivity, fun z ↦ ?_⟩
  have hsq : ‖paramJacobian g z‖ ^ 2 ≤ (√(r_M : ℝ) * ‖fderiv ℝ g z‖) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simp_rw [paramJacobian_apply]
    have hcol (j : Fin r_M) :
        (∑ i : Fin r_Q, ((fderiv ℝ g z (EuclideanSpace.single j 1)).ofLp i) ^ 2) =
          ‖fderiv ℝ g z (EuclideanSpace.single j 1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
    simp_rw [hcol]
    have hle : (∑ j : Fin r_M, ‖fderiv ℝ g z (EuclideanSpace.single j 1)‖ ^ 2) ≤
        ∑ _ : Fin r_M, ‖fderiv ℝ g z‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
      have hop := (fderiv ℝ g z).le_opNorm (EuclideanSpace.single j (1 : ℝ))
      rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin r_M)).1 j, mul_one] at hop
      exact pow_le_pow_left₀ (norm_nonneg _) hop 2
    refine hle.trans_eq ?_; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg r_M)]
  have hfrob : ‖paramJacobian g z‖ ≤ √(r_M : ℝ) * ‖fderiv ℝ g z‖ := by
    nlinarith [norm_nonneg (paramJacobian g z),
      mul_nonneg (Real.sqrt_nonneg (r_M : ℝ)) (norm_nonneg (fderiv ℝ g z))]
  exact hfrob.trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hlip) (Real.sqrt_nonneg _))

/-- Every multi-layer `Real.softplus` neural operator `softplusChainEval c₀ w` belongs to
`MemBochnerH1 ν` under any Gaussian measure `ν` on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem memBochnerH1_softplusChainEval_of_isGaussian {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsGaussian ν]
    (c₀ : NeuralNetwork.ANNChain d_M d_Q) (w : EuclideanSpace ℝ (Fin c₀.paramCount)) :
    MemBochnerH1 ν (softplusChainEval c₀ w) :=
  MemBochnerH1.of_contDiff_bounded_jacobian ((memLp_two_iff_integrable_sq_norm
    measurable_id.aestronglyMeasurable).mp (IsGaussian.memLp_id ν 2 (by norm_num)))
    ((contDiff_softplusChainEval c₀ w).of_le le_top)
    (exists_frobenius_paramJacobian_softplusChainEval_le c₀ w)

/-! ### 2. Smooth Cardano Cubic Solver -/

/-- Explicit real Cardano root `(Δ + b / 2) ^ (1 / 3) - (Δ - b / 2) ^ (1 / 3)` with
`Δ = √(b ^ 2 / 4 + a ^ 3 / 27)` for the depressed cubic `a * x + x ^ 3 = b` (`0 < a`). -/
def cardanoRoot (a b : ℝ) : ℝ :=
  let Δ := √(b ^ 2 / 4 + a ^ 3 / 27)
  (Δ + b / 2) ^ ((1 : ℝ) / 3) - (Δ - b / 2) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `cardanoRoot`. -/
theorem cardanoRoot_def (a b : ℝ) : cardanoRoot a b =
    (√(b ^ 2 / 4 + a ^ 3 / 27) + b / 2) ^ ((1 : ℝ) / 3) -
      (√(b ^ 2 / 4 + a ^ 3 / 27) - b / 2) ^ ((1 : ℝ) / 3) := by rfl

private lemma abs_half_lt_cardanoDiscriminant {a : ℝ} (ha : 0 < a) (b : ℝ) :
    |b / 2| < √(b ^ 2 / 4 + a ^ 3 / 27) := by
  rw [← Real.sqrt_sq_eq_abs, show (b / 2) ^ 2 = b ^ 2 / 4 by ring]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith [pow_pos ha 3])

/-- Positivity of the upper Cardano radicand `√(b ^ 2 / 4 + a ^ 3 / 27) + b / 2` for `0 < a`. -/
theorem cardanoRadicand_add_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < √(b ^ 2 / 4 + a ^ 3 / 27) + b / 2 := by
  linarith [(abs_lt.mp (abs_half_lt_cardanoDiscriminant ha b)).1]

/-- Positivity of the lower Cardano radicand `√(b ^ 2 / 4 + a ^ 3 / 27) - b / 2` for `0 < a`. -/
theorem cardanoRadicand_sub_pos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    0 < √(b ^ 2 / 4 + a ^ 3 / 27) - b / 2 := by
  linarith [(abs_lt.mp (abs_half_lt_cardanoDiscriminant ha b)).2]

/-- Conjugate product identity `(Δ + b / 2) * (Δ - b / 2) = a ^ 3 / 27` for `0 < a` and `b : ℝ`. -/
theorem cardanoRadicand_mul {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (√(b ^ 2 / 4 + a ^ 3 / 27) + b / 2) * (√(b ^ 2 / 4 + a ^ 3 / 27) - b / 2) = a ^ 3 / 27 := by
  linarith [Real.sq_sqrt (by positivity : 0 ≤ b ^ 2 / 4 + a ^ 3 / 27),
    show (√(b ^ 2 / 4 + a ^ 3 / 27) + b / 2) * (√(b ^ 2 / 4 + a ^ 3 / 27) - b / 2) =
      √(b ^ 2 / 4 + a ^ 3 / 27) ^ 2 - b ^ 2 / 4 by ring]

/-- Depressed cubic identity `a * cardanoRoot a b + cardanoRoot a b ^ 3 = b` for `0 < a`. -/
theorem cardanoRoot_cubic_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a * cardanoRoot a b + cardanoRoot a b ^ 3 = b := by
  set p := √(b ^ 2 / 4 + a ^ 3 / 27) + b / 2; set q := √(b ^ 2 / 4 + a ^ 3 / 27) - b / 2
  have hp : 0 < p := cardanoRadicand_add_pos ha b; have hq : 0 < q := cardanoRadicand_sub_pos ha b
  set P := p ^ ((1 : ℝ) / 3); set Q := q ^ ((1 : ℝ) / 3)
  have hP3 : P ^ 3 = p := by rw [← Real.rpow_natCast P 3, ← Real.rpow_mul hp.le]; norm_num
  have hQ3 : Q ^ 3 = q := by rw [← Real.rpow_natCast Q 3, ← Real.rpow_mul hq.le]; norm_num
  have hPQ3 : (P * Q) ^ 3 = (a / 3) ^ 3 := by
    rw [mul_pow, hP3, hQ3, cardanoRadicand_mul ha b]; ring
  have hPQ : P * Q = a / 3 := by
    have hfac : (P * Q - a / 3) * ((P * Q) ^ 2 + P * Q * (a / 3) + (a / 3) ^ 2) = 0 := by linarith
    have hpos : 0 < (P * Q) ^ 2 + P * Q * (a / 3) + (a / 3) ^ 2 := by
      nlinarith [sq_nonneg (P * Q),
        mul_nonneg (Real.rpow_nonneg hp.le ((1 : ℝ) / 3)) (Real.rpow_nonneg hq.le ((1 : ℝ) / 3))]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  have hsub : p - q = b := by dsimp only [p, q]; ring
  change a * (P - Q) + (P - Q) ^ 3 = b; linear_combination -3 * (P - Q) * hPQ + hP3 - hQ3 + hsub

/-- Unique real root characterization of the depressed cubic `a * x + x ^ 3 = b` when `0 < a`. -/
theorem eq_cardanoRoot_iff {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    a * x + x ^ 3 = b ↔ x = cardanoRoot a b := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ cardanoRoot_cubic_eq ha b⟩
  set y := cardanoRoot a b
  have hfac : (x - y) * (a + (x + y / 2) ^ 2 + 3 / 4 * y ^ 2) = 0 := by
    linear_combination hx - cardanoRoot_cubic_eq ha b
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]))

/-- Strict positivity of `cardanoRoot a b` for `0 < a` and `0 < b`. -/
theorem cardanoRoot_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < cardanoRoot a b := by
  by_contra! hx; nlinarith [cardanoRoot_cubic_eq ha b, sq_nonneg (cardanoRoot a b)]

/-- Linear upper bound `cardanoRoot a b < b / a` for `0 < a` and `0 < b`. -/
theorem cardanoRoot_lt_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : cardanoRoot a b < b / a :=
  (lt_div_iff₀ ha).mpr (by linarith [cardanoRoot_cubic_eq ha b, pow_pos (cardanoRoot_pos ha hb) 3])

/-- Cube-root upper bound `cardanoRoot a b ≤ b ^ (1 / 3)` for `0 < a` and `0 < b`. -/
theorem cardanoRoot_le_rpow_one_third {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cardanoRoot a b ≤ b ^ ((1 : ℝ) / 3) := by
  have hx : 0 < cardanoRoot a b := cardanoRoot_pos ha hb
  have hpow : (cardanoRoot a b ^ 3) ^ ((1 : ℝ) / 3) = cardanoRoot a b := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx.le]; norm_num
  exact hpow ▸ Real.rpow_le_rpow (by positivity)
    (by nlinarith [cardanoRoot_cubic_eq ha b]) (by positivity)

/-- $C^\infty$ smoothness of `m ↦ cardanoRoot (f m) (g m)` for $C^\infty$ `f, g` with `0 < f`. -/
theorem contDiff_cardanoRoot_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf_pos : ∀ m, 0 < f m) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun m ↦ cardanoRoot (f m) (g m)) := by
  rw [contDiff_iff_contDiffAt]; intro m
  have hΔ : ContDiffAt ℝ ⊤ (fun x ↦ √(g x ^ 2 / 4 + f x ^ 3 / 27)) m :=
    (((hg.contDiffAt.pow 2).div_const 4).add ((hf.contDiffAt.pow 3).div_const 27)).sqrt
      (by have := hf_pos m; positivity)
  exact ((hΔ.add (hg.contDiffAt.div_const 2)).rpow_const_of_ne
      (cardanoRadicand_add_pos (hf_pos m) (g m)).ne').sub
    ((hΔ.sub (hg.contDiffAt.div_const 2)).rpow_const_of_ne
      (cardanoRadicand_sub_pos (hf_pos m) (g m)).ne')

/-! ### 3. Coupled 3-Parameter, 2-State Lognormal Cubic Reaction-Diffusion PDE -/

private lemma forall_fin2 (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1
private lemma forall_fin3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-- Coupled two-cell PDE residual $R(u, m) \in \mathbb{R}^2$ for the three-parameter lognormal cubic
reaction-diffusion system: $R_0 = (e^{m_0} + e^{m_1}) u_0 + u_0^3 - 2$ and
$R_1 = -e^{m_1} u_0 + (e^{m_1} + e^{m_2}) u_1 + u_1^3 - 1$. -/
def rdiffResidual (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦
  if i = 0 then (Real.exp (p.2.ofLp 0) + Real.exp (p.2.ofLp 1)) * p.1.ofLp 0 + p.1.ofLp 0 ^ 3 - 2
  else -Real.exp (p.2.ofLp 1) * p.1.ofLp 0 +
    (Real.exp (p.2.ofLp 1) + Real.exp (p.2.ofLp 2)) * p.1.ofLp 1 + p.1.ofLp 1 ^ 3 - 1

/-- Definitional unfolding of `rdiffResidual`. -/
theorem rdiffResidual_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :
    rdiffResidual p = WithLp.toLp 2 fun i ↦ if i = 0 then
      (Real.exp (p.2.ofLp 0) + Real.exp (p.2.ofLp 1)) * p.1.ofLp 0 + p.1.ofLp 0 ^ 3 - 2
    else -Real.exp (p.2.ofLp 1) * p.1.ofLp 0 +
      (Real.exp (p.2.ofLp 1) + Real.exp (p.2.ofLp 2)) * p.1.ofLp 1 + p.1.ofLp 1 ^ 3 - 1 := by rfl

/-- First coordinate of `rdiffResidual p`. -/
@[simp, grind =] theorem ofLp_rdiffResidual_zero
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) : (rdiffResidual p).ofLp 0 =
      (Real.exp (p.2.ofLp 0) + Real.exp (p.2.ofLp 1)) * p.1.ofLp 0 + p.1.ofLp 0 ^ 3 - 2 := by rfl

/-- Second coordinate of `rdiffResidual p`. -/
@[simp, grind =] theorem ofLp_rdiffResidual_one
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) :
    (rdiffResidual p).ofLp 1 = -Real.exp (p.2.ofLp 1) * p.1.ofLp 0 +
      (Real.exp (p.2.ofLp 1) + Real.exp (p.2.ofLp 2)) * p.1.ofLp 1 + p.1.ofLp 1 ^ 3 - 1 := by rfl

/-- Exact forward state-observable map $m \mapsto u(m) \in \mathbb{R}^2$ of the coupled
three-parameter lognormal cubic reaction-diffusion PDE, defined sequentially via `cardanoRoot`. -/
def rdiffState (m : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  let u₀ := cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2
  let u₁ := cardanoRoot (Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2)) (1 + Real.exp (m.ofLp 1) * u₀)
  WithLp.toLp 2 fun i ↦ if i = 0 then u₀ else u₁

/-- Definitional unfolding of `rdiffState`. -/
theorem rdiffState_def (m : EuclideanSpace ℝ (Fin 3)) : rdiffState m = WithLp.toLp 2 fun i ↦
    if i = 0 then cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2
    else cardanoRoot (Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2)) (1 + Real.exp (m.ofLp 1) *
      cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2) := by rfl

/-- First state coordinate `(rdiffState m).ofLp 0`. -/
@[simp, grind =] theorem ofLp_rdiffState_zero (m : EuclideanSpace ℝ (Fin 3)) :
    (rdiffState m).ofLp 0 = cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2 := by rfl

/-- Second state coordinate `(rdiffState m).ofLp 1`. -/
@[simp, grind =] theorem ofLp_rdiffState_one (m : EuclideanSpace ℝ (Fin 3)) :
    (rdiffState m).ofLp 1 = cardanoRoot (Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2))
      (1 + Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0) := by rfl

/-- Joint $C^\infty$ smoothness of the discretized reaction-diffusion residual `rdiffResidual`. -/
theorem contDiff_rdiffResidual : ContDiff ℝ ⊤ rdiffResidual := by
  let eU := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hu (i : Fin 2) : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ p.1.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hm (k : Fin 3) : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ Real.exp (p.2.ofLp k)) :=
    Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd)
  exact eU.symm.contDiff.comp (contDiff_pi.mpr (forall_fin2 _
    (((((hm 0).add (hm 1)).mul (hu 0)).add ((hu 0).pow 3)).sub contDiff_const)
    (((((hm 1).neg.mul (hu 0)).add (((hm 1).add (hm 2)).mul (hu 1))).add ((hu 1).pow 3)).sub
      contDiff_const)))

/-- $C^\infty$ smoothness of the forward reaction-diffusion state map `rdiffState`. -/
theorem contDiff_rdiffState : ContDiff ℝ ⊤ rdiffState := by
  let eU := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hm (k : Fin 3) : ContDiff ℝ ⊤ (fun m : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (m.ofLp k)) :=
    Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hu0 : ContDiff ℝ ⊤ (fun m : EuclideanSpace ℝ (Fin 3) ↦
      cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2) :=
    contDiff_cardanoRoot_comp (fun _ ↦ by positivity) ((hm 0).add (hm 1)) contDiff_const
  have hu1 : ContDiff ℝ ⊤ (fun m : EuclideanSpace ℝ (Fin 3) ↦
      cardanoRoot (Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2))
        (1 + Real.exp (m.ofLp 1) * cardanoRoot (Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1)) 2)) :=
    contDiff_cardanoRoot_comp (fun _ ↦ by positivity) ((hm 1).add (hm 2))
      (contDiff_const.add ((hm 1).mul hu0))
  exact eU.symm.contDiff.comp (contDiff_pi.mpr (forall_fin2 _ hu0 hu1))

/-- The exact state map `rdiffState m` satisfies the PDE residual equation everywhere. -/
@[simp] theorem rdiffResidual_rdiffState (m : EuclideanSpace ℝ (Fin 3)) :
    rdiffResidual (rdiffState m, m) = 0 := by
  have ha0 : 0 < Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1) := by positivity
  have ha1 : 0 < Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2) := by positivity
  ext i; refine forall_fin2 (fun k ↦ (rdiffResidual (rdiffState m, m)).ofLp k =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp k) ?_ ?_ i
  · rw [ofLp_rdiffResidual_zero, WithLp.ofLp_zero, Pi.zero_apply, ofLp_rdiffState_zero]
    linarith [cardanoRoot_cubic_eq ha0 2]
  · rw [ofLp_rdiffResidual_one, WithLp.ofLp_zero, Pi.zero_apply, ofLp_rdiffState_one]
    linarith [cardanoRoot_cubic_eq ha1 (1 + Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0)]

/-- Unique state characterization: `rdiffResidual (u, m) = 0` if and only if `u = rdiffState m`. -/
theorem rdiffResidual_eq_zero_iff (u : EuclideanSpace ℝ (Fin 2)) (m : EuclideanSpace ℝ (Fin 3)) :
    rdiffResidual (u, m) = 0 ↔ u = rdiffState m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rdiffResidual_rdiffState m⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
  simp only [ofLp_rdiffResidual_zero, ofLp_rdiffResidual_one, WithLp.ofLp_zero,
    Pi.zero_apply] at h0 h1
  have hu0 : u.ofLp 0 = (rdiffState m).ofLp 0 :=
    (eq_cardanoRoot_iff (by positivity) 2 (u.ofLp 0)).mp (by linarith)
  have hu1 : u.ofLp 1 = (rdiffState m).ofLp 1 := by
    rw [ofLp_rdiffState_one, ← hu0]
    exact (eq_cardanoRoot_iff (by positivity) _ (u.ofLp 1)).mp (by linarith)
  ext i; exact forall_fin2 (fun k ↦ u.ofLp k = (rdiffState m).ofLp k) hu0 hu1 i

/-- Strict positivity of the first state coordinate `(rdiffState m).ofLp 0`. -/
theorem rdiffState_zero_pos (m : EuclideanSpace ℝ (Fin 3)) : 0 < (rdiffState m).ofLp 0 :=
  cardanoRoot_pos (by positivity) (by norm_num)

/-- Uniform upper bound `(rdiffState m).ofLp 0 < 2` for all parameters `m`. -/
theorem rdiffState_zero_lt_two (m : EuclideanSpace ℝ (Fin 3)) : (rdiffState m).ofLp 0 < 2 := by
  have ha0 : 0 < Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1) := by positivity
  have hcub := cardanoRoot_cubic_eq ha0 2; rw [← ofLp_rdiffState_zero m] at hcub
  by_contra! hge; nlinarith [rdiffState_zero_pos m, sq_nonneg ((rdiffState m).ofLp 0)]

/-- Uniform flux coupling bound `e^{m_1} * u_0(m) < 2` for all parameters `m`. -/
theorem exp_mul_rdiffState_zero_lt_two (m : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0 < 2 := by
  have ha0 : 0 < Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1) := by positivity
  have hlt := (lt_div_iff₀ ha0).mp (cardanoRoot_lt_div ha0 (by norm_num : (0 : ℝ) < 2))
  rw [← ofLp_rdiffState_zero m] at hlt; nlinarith [Real.exp_pos (m.ofLp 0), rdiffState_zero_pos m]

/-- Strict positivity of the second state coordinate `(rdiffState m).ofLp 1`. -/
theorem rdiffState_one_pos (m : EuclideanSpace ℝ (Fin 3)) : 0 < (rdiffState m).ofLp 1 := by
  have hb1 : 0 < 1 + Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0 := by
    have := rdiffState_zero_pos m; positivity
  exact cardanoRoot_pos (by positivity) hb1

/-- Uniform upper bound `(rdiffState m).ofLp 1 < 3` for all parameters `m`. -/
theorem rdiffState_one_lt_three (m : EuclideanSpace ℝ (Fin 3)) : (rdiffState m).ofLp 1 < 3 := by
  have ha1 : 0 < Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2) := by positivity
  have hcub := cardanoRoot_cubic_eq ha1 (1 + Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0)
  rw [← ofLp_rdiffState_one m] at hcub; by_contra! hge
  nlinarith [rdiffState_one_pos m, exp_mul_rdiffState_zero_lt_two m,
    sq_nonneg ((rdiffState m).ofLp 1)]

private lemma paramJacobian_entry_of_hasDerivAt {d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)} {x : EuclideanSpace ℝ (Fin d₁)}
    (hf : DifferentiableAt ℝ f x) (i : Fin d₂) (j : Fin d₁) {c : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ (f (x + t • EuclideanSpace.single j 1)).ofLp i) c 0) :
    paramJacobian f x i j = c := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    rwa [one_smul] at h1
  have hx0 : x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) :=
    hx0.symm ▸ hf.hasFDerivAt
  exact paramJacobian_apply f x i j ▸ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt
    0 (hf0.comp_hasDerivAt 0 hγ)).unique h
private lemma ofLp_add_single_same {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp j = x.ofLp j + t := by
  simp [EuclideanSpace.single]
private lemma ofLp_add_single_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) {j k : Fin d}
    (h : k ≠ j) : (x + t • EuclideanSpace.single j (1 : ℝ)).ofLp k = x.ofLp k := by
  simp [EuclideanSpace.single, h]
private abbrev rdiffDiag₀ (m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (m.ofLp 0) + Real.exp (m.ofLp 1) + 3 * (rdiffState m).ofLp 0 ^ 2
private abbrev rdiffDiag₁ (m : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (m.ofLp 1) + Real.exp (m.ofLp 2) + 3 * (rdiffState m).ofLp 1 ^ 2
private abbrev rdiffJacU (m : EuclideanSpace ℝ (Fin 3)) :=
  paramJacobian (fun u ↦ rdiffResidual (u, m)) (rdiffState m)
private abbrev rdiffJacM (m : EuclideanSpace ℝ (Fin 3)) :=
  paramJacobian (fun m' ↦ rdiffResidual (rdiffState m, m')) m
private lemma hasDerivAt_add_id (x : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 :=
  (hasDerivAt_id (0 : ℝ)).const_add x
private lemma hasDerivAt_exp_add (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (x + t)) (Real.exp x) 0 := by
  have hexp0 : HasDerivAt Real.exp (Real.exp x) (x + 0) := by
    rw [add_zero]; exact Real.hasDerivAt_exp x
  have hcomp := hexp0.comp (0 : ℝ) (hasDerivAt_add_id x); rwa [mul_one] at hcomp
private lemma paramJacobian_rdiffResidual_u_entries (m : EuclideanSpace ℝ (Fin 3)) :
    rdiffJacU m 0 0 = rdiffDiag₀ m ∧ rdiffJacU m 0 1 = 0 ∧
      rdiffJacU m 1 0 = -Real.exp (m.ofLp 1) ∧ rdiffJacU m 1 1 = rdiffDiag₁ m := by
  have hf : DifferentiableAt ℝ (fun u ↦ rdiffResidual (u, m)) (rdiffState m) :=
    (contDiff_rdiffResidual.comp (contDiff_id.prodMk contDiff_const)).differentiable
      WithTop.top_ne_zero (rdiffState m)
  refine ⟨paramJacobian_entry_of_hasDerivAt hf 0 0 ?_, paramJacobian_entry_of_hasDerivAt hf 0 1 ?_,
    paramJacobian_entry_of_hasDerivAt hf 1 0 ?_, paramJacobian_entry_of_hasDerivAt hf 1 1 ?_⟩
  · simp_rw [ofLp_rdiffResidual_zero, ofLp_add_single_same]
    have hid := hasDerivAt_add_id ((rdiffState m).ofLp 0)
    convert (((hid.const_mul _).add (hid.pow 3)).sub_const 2) using 1; ring
  · simp_rw [ofLp_rdiffResidual_zero, ofLp_add_single_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]
    exact hasDerivAt_const 0 _
  · simp_rw [ofLp_rdiffResidual_one, ofLp_add_single_same,
      ofLp_add_single_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    have hid := hasDerivAt_add_id ((rdiffState m).ofLp 0)
    convert (((hid.const_mul _).add_const _).add_const _).sub_const 1 using 1; ring
  · simp_rw [ofLp_rdiffResidual_one, ofLp_add_single_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
      ofLp_add_single_same]
    have hid := hasDerivAt_add_id ((rdiffState m).ofLp 1)
    convert (((hid.const_mul _).const_add _).add (hid.pow 3)).sub_const 1 using 1; ring

/-- The partial state Jacobian $J_u(m) = \frac{\partial R}{\partial u}(u(m), m)$ of `rdiffResidual`
at `rdiffState m` is invertible for every parameter `m : EuclideanSpace ℝ (Fin 3)`. -/
theorem isUnit_paramJacobian_rdiffResidual_u (m : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (paramJacobian (fun u ↦ rdiffResidual (u, m)) (rdiffState m)) := by
  obtain ⟨h00, h01, h10, h11⟩ := paramJacobian_rdiffResidual_u_entries m
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  change rdiffJacU m 0 0 * rdiffJacU m 1 1 - rdiffJacU m 0 1 * rdiffJacU m 1 0 ≠ 0
  rw [h00, h01, h10, h11, zero_mul, sub_zero]; positivity

/-- Implicit state differentiation identity $\nabla u(m) = - J_u(m)^{-1} J_m(m)$ everywhere. -/
theorem paramJacobian_rdiffState_eq (m : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian rdiffState m = -((paramJacobian (fun u ↦ rdiffResidual (u, m)) (rdiffState m))⁻¹ *
      paramJacobian (fun m' ↦ rdiffResidual (rdiffState m, m')) m) :=
  paramJacobian_implicit_state_solution (Filter.Eventually.of_forall rdiffResidual_rdiffState)
    (contDiff_rdiffState.differentiable WithTop.top_ne_zero m)
    (contDiff_rdiffResidual.differentiable WithTop.top_ne_zero (rdiffState m, m))
    (isUnit_paramJacobian_rdiffResidual_u m)

private lemma paramJacobian_rdiffResidual_m_entries (m : EuclideanSpace ℝ (Fin 3)) :
    rdiffJacM m 0 0 = Real.exp (m.ofLp 0) * (rdiffState m).ofLp 0 ∧
    rdiffJacM m 0 1 = Real.exp (m.ofLp 1) * (rdiffState m).ofLp 0 ∧
    rdiffJacM m 0 2 = 0 ∧ rdiffJacM m 1 0 = 0 ∧
    rdiffJacM m 1 1 = Real.exp (m.ofLp 1) * ((rdiffState m).ofLp 1 - (rdiffState m).ofLp 0) ∧
    rdiffJacM m 1 2 = Real.exp (m.ofLp 2) * (rdiffState m).ofLp 1 := by
  have hf : DifferentiableAt ℝ (fun m' ↦ rdiffResidual (rdiffState m, m')) m :=
    (contDiff_rdiffResidual.comp (contDiff_const.prodMk contDiff_id)).differentiable
      WithTop.top_ne_zero m
  refine ⟨paramJacobian_entry_of_hasDerivAt hf 0 0 ?_, paramJacobian_entry_of_hasDerivAt hf 0 1 ?_,
    paramJacobian_entry_of_hasDerivAt hf 0 2 ?_, paramJacobian_entry_of_hasDerivAt hf 1 0 ?_,
    paramJacobian_entry_of_hasDerivAt hf 1 1 ?_, paramJacobian_entry_of_hasDerivAt hf 1 2 ?_⟩
  · simp_rw [ofLp_rdiffResidual_zero, ofLp_add_single_same,
      ofLp_add_single_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
    exact ((((hasDerivAt_exp_add (m.ofLp 0)).add_const _).mul_const _).add_const _).sub_const 2
  · simp_rw [ofLp_rdiffResidual_zero, ofLp_add_single_ne _ _ (by decide : (0 : Fin 3) ≠ 1),
      ofLp_add_single_same]
    exact ((((hasDerivAt_exp_add (m.ofLp 1)).const_add _).mul_const _).add_const _).sub_const 2
  · simp_rw [ofLp_rdiffResidual_zero, ofLp_add_single_ne _ _ (by decide : (0 : Fin 3) ≠ 2),
      ofLp_add_single_ne _ _ (by decide : (1 : Fin 3) ≠ 2)]; exact hasDerivAt_const 0 _
  · simp_rw [ofLp_rdiffResidual_one, ofLp_add_single_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
      ofLp_add_single_ne _ _ (by decide : (2 : Fin 3) ≠ 0)]; exact hasDerivAt_const 0 _
  · simp_rw [ofLp_rdiffResidual_one, ofLp_add_single_same,
      ofLp_add_single_ne _ _ (by decide : (2 : Fin 3) ≠ 1)]
    have he1 := hasDerivAt_exp_add (m.ofLp 1)
    convert ((((he1.neg.mul_const _).add ((he1.add_const _).mul_const _)).add_const _).sub_const 1)
      using 1; ring
  · simp_rw [ofLp_rdiffResidual_one, ofLp_add_single_ne _ _ (by decide : (1 : Fin 3) ≠ 2),
      ofLp_add_single_same]
    exact (((((hasDerivAt_exp_add (m.ofLp 2)).const_add _).mul_const _).const_add _).add_const
      _).sub_const 1
private lemma paramJacobian_rdiffState_rows (m : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    paramJacobian rdiffState m 0 j = -rdiffJacM m 0 j / rdiffDiag₀ m ∧
    paramJacobian rdiffState m 1 j =
      (Real.exp (m.ofLp 1) * paramJacobian rdiffState m 0 j - rdiffJacM m 1 j) / rdiffDiag₁ m := by
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det (rdiffJacU m)).mp (isUnit_paramJacobian_rdiffResidual_u m)
  have hmul : rdiffJacU m * paramJacobian rdiffState m = -rdiffJacM m := by
    rw [paramJacobian_rdiffState_eq, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (rdiffJacU m) hdet, Matrix.one_mul]
  obtain ⟨h00, h01, h10, h11⟩ := paramJacobian_rdiffResidual_u_entries m
  have hrow0 := congrFun (congrFun hmul 0) j; have hrow1 := congrFun (congrFun hmul 1) j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hrow0 hrow1
  rw [h00, h01, zero_mul, add_zero] at hrow0; rw [h10, h11] at hrow1
  exact ⟨eq_div_of_mul_eq (by positivity) (by linarith),
    eq_div_of_mul_eq (by positivity) (by linarith)⟩

/-- Entry `(0, 0)` of `paramJacobian rdiffState m` is strictly negative for all `m`. -/
theorem paramJacobian_rdiffState_zero_zero_neg (m : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian rdiffState m 0 0 < 0 := by
  rw [(paramJacobian_rdiffState_rows m 0).1, (paramJacobian_rdiffResidual_m_entries m).1]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (Real.exp_pos _) (rdiffState_zero_pos m))) (by positivity)

/-- Entry `(0, 2)` of `paramJacobian rdiffState m` vanishes identically. -/
theorem paramJacobian_rdiffState_zero_two (m : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian rdiffState m 0 2 = 0 := by
  rw [(paramJacobian_rdiffState_rows m 2).1, (paramJacobian_rdiffResidual_m_entries m).2.2.1,
    neg_zero, zero_div]

/-- Entry `(1, 2)` of `paramJacobian rdiffState m` is strictly negative for all `m`. -/
theorem paramJacobian_rdiffState_one_two_neg (m : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian rdiffState m 1 2 < 0 := by
  rw [(paramJacobian_rdiffState_rows m 2).2, paramJacobian_rdiffState_zero_two, mul_zero, zero_sub,
    (paramJacobian_rdiffResidual_m_entries m).2.2.2.2.2]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (Real.exp_pos _) (rdiffState_one_pos m))) (by positivity)

/-- Uniform Frobenius norm bound on `paramJacobian rdiffState m` across all parameters `m`. -/
theorem exists_frobenius_paramJacobian_rdiffState_le :
    ∃ C ≥ 0, ∀ m : EuclideanSpace ℝ (Fin 3), ‖paramJacobian rdiffState m‖ ≤ C := by
  refine ⟨13, by norm_num, fun m ↦ ?_⟩
  have hd0 : 0 < rdiffDiag₀ m := by positivity
  have hd1 : 0 < rdiffDiag₁ m := by positivity
  have hu0_pos := rdiffState_zero_pos m; have hu0_lt := rdiffState_zero_lt_two m
  have hu1_pos := rdiffState_one_pos m; have hu1_lt := rdiffState_one_lt_three m
  have he0 := Real.exp_pos (m.ofLp 0); have he1 := Real.exp_pos (m.ofLp 1)
  have he2 := Real.exp_pos (m.ofLp 2)
  have hsq0 := sq_nonneg ((rdiffState m).ofLp 0); have hsq1 := sq_nonneg ((rdiffState m).ofLp 1)
  obtain ⟨hm00, hm01, hm02, hm10, hm11, hm12⟩ := paramJacobian_rdiffResidual_m_entries m
  have hrow0 (l : Fin 3) : |paramJacobian rdiffState m 0 l| ≤ 2 := by
    rw [(paramJacobian_rdiffState_rows m l).1, neg_div, abs_neg, abs_div, abs_of_pos hd0,
      div_le_iff₀ hd0]
    refine forall_fin3 (fun k ↦ |rdiffJacM m 0 k| ≤ 2 * rdiffDiag₀ m) ?_ ?_ ?_ l
    · rw [hm00, abs_of_pos (by positivity)]; nlinarith
    · rw [hm01, abs_of_pos (by positivity)]; nlinarith
    · rw [hm02, abs_zero]; positivity
  have hentry (i : Fin 2) (j : Fin 3) : |paramJacobian rdiffState m i j| ≤ 5 := by
    refine forall_fin2 (fun k ↦ |paramJacobian rdiffState m k j| ≤ 5) (by linarith [hrow0 j]) ?_ i
    rw [(paramJacobian_rdiffState_rows m j).2, abs_div, abs_of_pos hd1, div_le_iff₀ hd1]
    have htri := (abs_sub (Real.exp (m.ofLp 1) * paramJacobian rdiffState m 0 j)
      (rdiffJacM m 1 j)).trans_eq (by rw [abs_mul, abs_of_pos he1])
    have hm1 : |rdiffJacM m 1 j| ≤ 3 * rdiffDiag₁ m := by
      refine forall_fin3 (fun k ↦ |rdiffJacM m 1 k| ≤ 3 * rdiffDiag₁ m) ?_ ?_ ?_ j
      · rw [hm10, abs_zero]; positivity
      · rw [hm11, abs_mul, abs_of_pos he1]
        have : |(rdiffState m).ofLp 1 - (rdiffState m).ofLp 0| ≤ 3 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith
      · rw [hm12, abs_of_pos (by positivity)]; nlinarith
    nlinarith [hrow0 j]
  have hsq : ‖paramJacobian rdiffState m‖ ^ 2 ≤ 13 ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_sq]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 3, paramJacobian rdiffState m i j ^ 2) ≤
        ∑ _ : Fin 2, ∑ _ : Fin 3, (5 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    exact hsum.trans (by norm_num)
  nlinarith [norm_nonneg (paramJacobian rdiffState m)]

/-- The coupled reaction-diffusion forward map `rdiffState` belongs to `MemBochnerH1 ν` for every
Gaussian parameter measure `ν` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem memBochnerH1_rdiffState_of_isGaussian (ν : Measure (EuclideanSpace ℝ (Fin 3)))
    [IsGaussian ν] : MemBochnerH1 ν rdiffState :=
  MemBochnerH1.of_contDiff_bounded_jacobian ((memLp_two_iff_integrable_sq_norm
    measurable_id.aestronglyMeasurable).mp (IsGaussian.memLp_id ν 2 (by norm_num)))
    (contDiff_rdiffState.of_le le_top) exists_frobenius_paramJacobian_rdiffState_le

/-- The state observable `rdiffState m` is nonzero at every parameter `m`. -/
theorem rdiffState_ne_zero (m : EuclideanSpace ℝ (Fin 3)) : rdiffState m ≠ 0 := fun h ↦ by
  linarith [rdiffState_zero_pos m, congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h,
    show (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 from rfl]

/-- The parametric Jacobian `paramJacobian rdiffState m` is nonzero at every parameter `m`. -/
theorem paramJacobian_rdiffState_ne_zero (m : EuclideanSpace ℝ (Fin 3)) :
    paramJacobian rdiffState m ≠ 0 := fun h ↦ by
  linarith [paramJacobian_rdiffState_zero_zero_neg m, congrFun (congrFun h 0) 0,
    show (0 : Matrix (Fin 2) (Fin 3) ℝ) 0 0 = 0 from rfl]

/-- The Gauss–Newton Hessian `gaussNewtonHessian rdiffState m` is nonzero at every parameter `m`. -/
theorem gaussNewtonHessian_rdiffState_ne_zero (m : EuclideanSpace ℝ (Fin 3)) :
    gaussNewtonHessian rdiffState m ≠ 0 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0
  rw [gaussNewtonHessian_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.transpose_apply] at h00
  nlinarith [paramJacobian_rdiffState_zero_zero_neg m, sq_nonneg (paramJacobian rdiffState m 1 0),
    show (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 from rfl]

/-- Strict positivity of `σ_1(∇ u(m))` everywhere, proving full rank `2` of `∇ u(m)`. -/
theorem singularValue_one_paramJacobian_rdiffState_pos (m : EuclideanSpace ℝ (Fin 3)) :
    0 < (paramJacobian rdiffState m).singularValue 1 := by
  let J := paramJacobian rdiffState m
  refine lt_of_le_of_ne (Matrix.singularValue_nonneg J 1) fun hzero ↦ ?_
  obtain ⟨U_1, S_1, V_1, hSVD⟩ := exists_isTruncatedSVD J (by decide : 1 ≤ min 2 3)
  have htail : ∀ i ∈ Finset.Ico 1 (min 2 3), J.singularValue i = 0 := fun i hi ↦ by
    obtain rfl : i = 1 := by have := Finset.mem_Ico.mp hi; omega
    exact hzero.symm
  have h0 : J 0 0 * J 1 2 - J 0 2 * J 1 0 = 0 := by
    rw [hSVD.eq_mul_sigma_mul_transpose_of_tail_zero htail]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]; ring
  have hpos : 0 < paramJacobian rdiffState m 0 0 * paramJacobian rdiffState m 1 2 -
      paramJacobian rdiffState m 0 2 * paramJacobian rdiffState m 1 0 := by
    rw [paramJacobian_rdiffState_zero_two, zero_mul, sub_zero]
    exact mul_pos_of_neg_of_neg (paramJacobian_rdiffState_zero_zero_neg m)
      (paramJacobian_rdiffState_one_two_neg m)
  linarith [show J 0 0 * J 1 2 - J 0 2 * J 1 0 = _ from rfl, hpos]

/-- Strict positivity of the leading singular value `σ_0(∇ u(m))` at every parameter `m`. -/
theorem singularValue_zero_paramJacobian_rdiffState_pos (m : EuclideanSpace ℝ (Fin 3)) :
    0 < (paramJacobian rdiffState m).singularValue 0 :=
  (singularValue_one_paramJacobian_rdiffState_pos m).trans_le
    (Matrix.singularValue_antitone (paramJacobian rdiffState m) (by decide : 0 ≤ 1))

end Papers.arxiv_2206_10745
