module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v2, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12901.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Complex Feedforward Networks, Activations, Hyperparameters, and Witnesses

Analytical properties of the core activations (`halfTanhOne`, `componentReLU`) and real-to-complex
embeddings (`realToComplex`, `pairToComplex`), parameter-positivity, continuity, and smoothness
(`ContDiff`) theorems for `ComplexAffineLayer`, `ComplexANNChain`, `ComplexANN`, and
`HybridComplexANN`, Section 3.2 hyperparameter positivity/range bounds, and concrete non-vacuity
architecture witnesses from `arXiv:2206.12901` (`method.tex` lines 23–51,
`result.tex` lines 51–58, 72–78).
-/

public section

namespace Papers.arxiv_2206_12901

open NeuralNetwork

/-! ### 1. Activations and Real-to-Complex Embeddings -/

section ActivationsAndEmbeddings

/-- Evaluation of `halfTanhOne` at `0`: `halfTanhOne 0 = 1 / 2`. -/
@[grind =]
theorem halfTanhOne_zero : halfTanhOne 0 = 1 / 2 := by
  rw [halfTanhOne_def, Real.tanh_zero]
  norm_num

/-- Exact identity relating `halfTanhOne` to the logistic sigmoid:
`halfTanhOne x = Real.sigmoid (2 * x)`. -/
theorem halfTanhOne_eq_sigmoid_two_mul (x : ℝ) : halfTanhOne x = Real.sigmoid (2 * x) := by
  rw [halfTanhOne_def, Real.tanh_eq, Real.sigmoid_def]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have htwo : Real.exp (-(2 * x)) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add, hneg]
  rw [hneg, htwo]
  field_simp [hexp.ne']
  ring

/-- `halfTanhOne x` is strictly positive for all `x : ℝ`. -/
theorem halfTanhOne_pos (x : ℝ) : 0 < halfTanhOne x := by
  rw [halfTanhOne_def]
  linarith [Real.neg_one_lt_tanh x]

/-- `halfTanhOne x` is strictly less than `1` for all `x : ℝ`. -/
theorem halfTanhOne_lt_one (x : ℝ) : halfTanhOne x < 1 := by
  rw [halfTanhOne_def]
  linarith [Real.tanh_lt_one x]

/-- `halfTanhOne x` lies in the open unit interval `(0, 1)` for all `x : ℝ`. -/
theorem halfTanhOne_mem_Ioo (x : ℝ) : halfTanhOne x ∈ Set.Ioo 0 1 :=
  ⟨halfTanhOne_pos x, halfTanhOne_lt_one x⟩

/-- `halfTanhOne` is strictly increasing on `ℝ`. -/
theorem halfTanhOne_strictMono : StrictMono halfTanhOne := by
  intro a b hab
  rw [halfTanhOne_eq_sigmoid_two_mul, halfTanhOne_eq_sigmoid_two_mul]
  exact Real.sigmoid_strictMono (by linarith)

/-- Reflection identity `halfTanhOne (-x) = 1 - halfTanhOne x`. -/
theorem halfTanhOne_neg (x : ℝ) : halfTanhOne (-x) = 1 - halfTanhOne x := by
  rw [halfTanhOne_def, halfTanhOne_def, Real.tanh_neg]
  ring

/-- `halfTanhOne` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_halfTanhOne {k : WithTop ℕ∞} : ContDiff ℝ k halfTanhOne := by
  have hfun : halfTanhOne = fun x ↦ (Real.tanh x + 1) / 2 := funext halfTanhOne_def
  rw [hfun]
  exact (NeuralNetwork.contDiff_tanh.add contDiff_const).div_const 2

/-- `halfTanhOne` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_halfTanhOne : Continuous halfTanhOne :=
  (contDiff_halfTanhOne (k := 0)).continuous

/-- Derivative of `halfTanhOne` in logistic form `2 * halfTanhOne x * (1 - halfTanhOne x)`. -/
theorem hasDerivAt_halfTanhOne (x : ℝ) :
    HasDerivAt halfTanhOne (2 * halfTanhOne x * (1 - halfTanhOne x)) x := by
  have hfun : halfTanhOne = fun y ↦ Real.sigmoid (2 * y) :=
    funext halfTanhOne_eq_sigmoid_two_mul
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2 := (Real.hasDerivAt_sigmoid (2 * x)).comp x h1
  convert h2 using 1
  · rfl
  · dsimp only
    rw [← halfTanhOne_eq_sigmoid_two_mul]
    ring

/-- Algebraic identity equating `2 * halfTanhOne x * (1 - halfTanhOne x)` and
`1 / (2 * Real.cosh x ^ 2)`. -/
theorem two_mul_halfTanhOne_mul_one_sub (x : ℝ) :
    2 * halfTanhOne x * (1 - halfTanhOne x) = 1 / (2 * Real.cosh x ^ 2) := by
  rw [halfTanhOne_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hcosh]
  have hsq := Real.cosh_sq_sub_sinh_sq x
  linarith

/-- Derivative of `halfTanhOne` in hyperbolic form `1 / (2 * Real.cosh x ^ 2)`. -/
theorem hasDerivAt_halfTanhOne_cosh (x : ℝ) :
    HasDerivAt halfTanhOne (1 / (2 * Real.cosh x ^ 2)) x :=
  two_mul_halfTanhOne_mul_one_sub x ▸ hasDerivAt_halfTanhOne x

/-- `componentReLU 0 = 0`. -/
@[simp, grind =]
theorem componentReLU_zero : componentReLU 0 = 0 := by
  apply Complex.ext <;> simp

/-- `componentReLU` is idempotent on `ℂ`. -/
@[simp, grind =]
theorem componentReLU_idempotent (z : ℂ) : componentReLU (componentReLU z) = componentReLU z := by
  apply Complex.ext <;> simp

/-- `componentReLU` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_componentReLU : Continuous componentReLU := by
  have hfun : componentReLU =
      fun z : ℂ ↦ Complex.equivRealProdCLM.symm (max z.re 0, max z.im 0) := by
    funext z
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [hfun]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.max continuous_const).prodMk
      (Complex.continuous_im.max continuous_const))

/-- `realToComplex` is continuous from `Fin d → ℝ` to `Fin d → ℂ`. -/
@[fun_prop]
theorem continuous_realToComplex {d : ℕ} : Continuous (realToComplex (d := d)) := by
  have hfun : (realToComplex (d := d)) = fun v i ↦ (v i : ℂ) := funext realToComplex_def
  rw [hfun]
  exact continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

/-- `realToComplex` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_realToComplex {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (realToComplex (d := d)) := by
  have hfun : (realToComplex (d := d)) = fun v i ↦ (v i : ℂ) := funext realToComplex_def
  rw [hfun]
  exact contDiff_pi.mpr fun i ↦
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)

/-- `pairToComplex` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
theorem contDiff_pairToComplex {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (pairToComplex (d := d)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun v : Fin (2 * d) → ℝ ↦ pairToComplex v i) =
      fun v ↦ Complex.equivRealProdCLM.symm
        (v ((Fin.castAdd d i).cast (two_mul d).symm),
          v ((Fin.natAdd d i).cast (two_mul d).symm)) := by
    funext v
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  rw [hfun]
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_apply ℝ (fun _ : Fin (2 * d) ↦ ℝ) _).prodMk
      (contDiff_apply ℝ (fun _ : Fin (2 * d) ↦ ℝ) _))

/-- `pairToComplex` is continuous from `Fin (2 * d) → ℝ` to `Fin d → ℂ`. -/
@[fun_prop]
theorem continuous_pairToComplex {d : ℕ} : Continuous (pairToComplex (d := d)) :=
  (contDiff_pairToComplex (k := 0)).continuous

end ActivationsAndEmbeddings

/-! ### 2. Complex Feedforward Layers, Chains, and Hybrid Networks -/

section ComplexNetworks

/-- Naive complex matrix-vector multiplication expands into real and imaginary bilinear sums:
`((W.mulVec z) i).re = ∑ j, ((W i j).re * (z j).re - (W i j).im * (z j).im)` and
`((W.mulVec z) i).im = ∑ j, ((W i j).re * (z j).im + (W i j).im * (z j).re)`. -/
theorem complexMulVec_re_im {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℂ) (z : Fin m → ℂ)
    (i : Fin n) :
    ((W.mulVec z) i).re = ∑ j : Fin m, ((W i j).re * (z j).re - (W i j).im * (z j).im) ∧
    ((W.mulVec z) i).im = ∑ j : Fin m, ((W i j).re * (z j).im + (W i j).im * (z j).re) := by
  constructor
  · simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
  · simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

namespace ComplexAffineLayer

/-- Zero-input evaluation `L.eval 0 = L.bias`. -/
@[simp, grind =]
theorem eval_zero {m n : ℕ} (L : ComplexAffineLayer m n) : L.eval 0 = L.bias := by
  ext i
  simp

/-- Strict positivity of `L.realParamCount` whenever `0 < n`. -/
theorem realParamCount_pos {m n : ℕ} (L : ComplexAffineLayer m n) (hn : 0 < n) :
    0 < L.realParamCount := by
  rw [realParamCount_eq]
  exact Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.succ_pos m)

/-- Real part of `L.eval z i` via naive complex matrix-vector multiplication. -/
theorem eval_re {m n : ℕ} (L : ComplexAffineLayer m n) (z : Fin m → ℂ) (i : Fin n) :
    (L.eval z i).re =
      (∑ j : Fin m, ((L.weight i j).re * (z j).re - (L.weight i j).im * (z j).im)) +
        (L.bias i).re := by
  rw [eval_apply, Complex.add_re, (complexMulVec_re_im L.weight z i).1]

/-- Imaginary part of `L.eval z i` via naive complex matrix-vector multiplication. -/
theorem eval_im {m n : ℕ} (L : ComplexAffineLayer m n) (z : Fin m → ℂ) (i : Fin n) :
    (L.eval z i).im =
      (∑ j : Fin m, ((L.weight i j).re * (z j).im + (L.weight i j).im * (z j).re)) +
        (L.bias i).im := by
  rw [eval_apply, Complex.add_im, (complexMulVec_re_im L.weight z i).2]

/-- Every complex affine layer evaluation is continuous on `Fin m → ℂ`. -/
@[fun_prop]
theorem continuous_eval {m n : ℕ} (L : ComplexAffineLayer m n) : Continuous L.eval := by
  refine continuous_pi fun i ↦ ?_
  have hfun : (fun z : Fin m → ℂ ↦ L.eval z i) =
      fun z ↦ (∑ j : Fin m, L.weight i j * z j) + L.bias i := funext fun z ↦ by
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  fun_prop

/-- Every complex affine layer evaluation is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_eval {m n : ℕ} (L : ComplexAffineLayer m n) {k : WithTop ℕ∞} :
    ContDiff ℝ k L.eval := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun z : Fin m → ℂ ↦ L.eval z i) =
      fun z ↦ (∑ j : Fin m, L.weight i j * z j) + L.bias i := funext fun z ↦ by
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℂ) j)).add contDiff_const

end ComplexAffineLayer

namespace ComplexANNChain

/-- Every `ComplexANNChain` has at least one layer. -/
theorem one_le_length {m n : ℕ} (c : ComplexANNChain m n) : 1 ≤ c.length := by
  cases c with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Every `ComplexANNChain` has strictly positive layer count. -/
theorem length_pos {m n : ℕ} (c : ComplexANNChain m n) : 0 < c.length :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one c.one_le_length

/-- Length of `c.dims` equals `c.length + 1`. -/
@[simp, grind =]
theorem length_dims {m n : ℕ} (c : ComplexANNChain m n) : c.dims.length = c.length + 1 := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

/-- Positive-dimension characterization for a single-layer chain. -/
@[simp, grind =]
theorem hasPosDims_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by
  rw [hasPosDims_def, dims_single]
  simp

/-- Positive-dimension characterization for `cons head tail`. -/
@[simp, grind =]
theorem hasPosDims_cons {m k n : ℕ} (head : ComplexAffineLayer m k)
    (tail : ComplexANNChain k n) :
    (cons head tail).HasPosDims ↔ 0 < m ∧ tail.HasPosDims := by
  rw [hasPosDims_def, dims_cons, hasPosDims_def]
  simp

/-- Input dimension positivity from `c.HasPosDims`. -/
theorem inDim_pos_of_hasPosDims {m n : ℕ} {c : ComplexANNChain m n} (h : c.HasPosDims) :
    0 < m := by
  cases c with
  | single L => exact ((hasPosDims_single L).mp h).1
  | cons head tail => exact ((hasPosDims_cons head tail).mp h).1

/-- Output dimension positivity from `c.HasPosDims`. -/
theorem outDim_pos_of_hasPosDims {m n : ℕ} {c : ComplexANNChain m n} (h : c.HasPosDims) :
    0 < n := by
  induction c with
  | single L => exact ((hasPosDims_single L).mp h).2
  | cons head tail ih => exact ih ((hasPosDims_cons head tail).mp h).2

/-- Strict positivity of `c.realParamCount` whenever `c.HasPosDims`. -/
theorem realParamCount_pos_of_hasPosDims {m n : ℕ} {c : ComplexANNChain m n}
    (h : c.HasPosDims) : 0 < c.realParamCount := by
  cases c with
  | single L =>
    rw [realParamCount_single]
    have hn : 0 < n := ((hasPosDims_single L).mp h).2
    exact Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.succ_pos m)
  | cons head tail =>
    have hk : 0 < _ := tail.inDim_pos_of_hasPosDims ((hasPosDims_cons head tail).mp h).2
    rw [realParamCount_cons]
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.succ_pos m)) _

/-- For every continuous activation `a : ℂ → ℂ`, `c.realize a` is continuous. -/
@[fun_prop]
theorem continuous_realize {m n : ℕ} (c : ComplexANNChain m n) {a : ℂ → ℂ}
    (ha : Continuous a) : Continuous (c.realize a) := by
  induction c with
  | single L =>
    have hfun : (single L).realize a = L.eval := funext (realize_single L a)
    rw [hfun]
    exact L.continuous_eval
  | cons head tail ih =>
    have hfun : (cons head tail).realize a =
        fun z ↦ tail.realize a (fun i ↦ a (head.eval z i)) :=
      funext (realize_cons head tail a)
    rw [hfun]
    exact ih.comp ((continuous_pi fun i ↦ ha.comp (continuous_apply i)).comp head.continuous_eval)

/-- If `a : ℂ → ℂ` is `ContDiff ℝ k`, then `c.realize a` is `ContDiff ℝ k`. -/
theorem contDiff_realize {m n : ℕ} (c : ComplexANNChain m n) {a : ℂ → ℂ} {k : WithTop ℕ∞}
    (ha : ContDiff ℝ k a) : ContDiff ℝ k (c.realize a) := by
  induction c with
  | single L =>
    have hfun : (single L).realize a = L.eval := funext (realize_single L a)
    rw [hfun]
    exact L.contDiff_eval
  | cons head tail ih =>
    have hfun : (cons head tail).realize a =
        fun z ↦ tail.realize a (fun i ↦ a (head.eval z i)) :=
      funext (realize_cons head tail a)
    rw [hfun]
    exact ih.comp ((contDiff_pi.mpr fun i ↦
      ha.comp (contDiff_apply ℝ (fun _ : Fin _ ↦ ℂ) i)).comp head.contDiff_eval)

end ComplexANNChain

namespace ComplexANN

/-- Unfolding lemma for `ComplexANN.length`. -/
theorem length_def (Φ : ComplexANN) : Φ.length = Φ.chain.length := rfl

/-- Single-layer network has length `1`. -/
@[simp, grind =]
theorem length_single {m n : ℕ} (L : ComplexAffineLayer m n) : (single L).length = 1 := rfl

/-- Every `ComplexANN` has at least one complex affine layer. -/
theorem one_le_length (Φ : ComplexANN) : 1 ≤ Φ.length := Φ.chain.one_le_length

/-- Unfolding lemma for `ComplexANN.dims`. -/
theorem dims_def (Φ : ComplexANN) : Φ.dims = Φ.chain.dims := rfl

/-- Layer dimension tuple of a single-layer `ComplexANN`. -/
@[simp, grind =]
theorem dims_single {m n : ℕ} (L : ComplexAffineLayer m n) : (single L).dims = [m, n] := rfl

/-- Length of `Φ.dims` equals `Φ.length + 1`. -/
@[simp, grind =]
theorem length_dims (Φ : ComplexANN) : Φ.dims.length = Φ.length + 1 := Φ.chain.length_dims

/-- Characterization of `ComplexANN.HasPosDims`. -/
theorem hasPosDims_def (Φ : ComplexANN) : Φ.HasPosDims ↔ Φ.chain.HasPosDims := Iff.rfl

/-- Positive-dimension characterization for a single-layer `ComplexANN`. -/
@[simp, grind =]
theorem hasPosDims_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := ComplexANNChain.hasPosDims_single L

/-- Unfolding lemma for `ComplexANN.realParamCount`. -/
theorem realParamCount_def (Φ : ComplexANN) : Φ.realParamCount = Φ.chain.realParamCount := rfl

/-- Real parameter count of a single-layer `ComplexANN`. -/
@[simp, grind =]
theorem realParamCount_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).realParamCount = 2 * n * (m + 1) := rfl

/-- Strict positivity of `Φ.realParamCount` whenever `Φ.HasPosDims`. -/
theorem realParamCount_pos_of_hasPosDims {Φ : ComplexANN} (h : Φ.HasPosDims) :
    0 < Φ.realParamCount :=
  Φ.chain.realParamCount_pos_of_hasPosDims h

/-- Unfolding lemma for `ComplexANN.realize`. -/
theorem realize_def (Φ : ComplexANN) (a : ℂ → ℂ) (z : Fin Φ.inDim → ℂ) :
    Φ.realize a z = Φ.chain.realize a z := rfl

/-- Realization of a single-layer `ComplexANN`. -/
@[simp, grind =]
theorem realize_single {m n : ℕ} (L : ComplexAffineLayer m n) (a : ℂ → ℂ) (z : Fin m → ℂ) :
    (single L).realize a z = L.eval z := rfl

/-- For every continuous activation `a : ℂ → ℂ`, `Φ.realize a` is continuous. -/
@[fun_prop]
theorem continuous_realize (Φ : ComplexANN) {a : ℂ → ℂ} (ha : Continuous a) :
    Continuous (Φ.realize a) :=
  Φ.chain.continuous_realize ha

/-- If `a : ℂ → ℂ` is `ContDiff ℝ k`, then `Φ.realize a` is `ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : ComplexANN) {a : ℂ → ℂ} {k : WithTop ℕ∞}
    (ha : ContDiff ℝ k a) : ContDiff ℝ k (Φ.realize a) :=
  Φ.chain.contDiff_realize ha

end ComplexANN

namespace HybridComplexANN

/-- Characterization of `HybridComplexANN.HasPosDims`. -/
theorem hasPosDims_def (Φ : HybridComplexANN) :
    Φ.HasPosDims ↔ 0 < Φ.inDim ∧ 0 < Φ.compHalf ∧ 0 < Φ.outDim ∧ Φ.complexTail.HasPosDims :=
  Iff.rfl

/-- Unfolding lemma for `HybridComplexANN.realParamCount`. -/
theorem realParamCount_def (Φ : HybridComplexANN) :
    Φ.realParamCount = Φ.realHead.paramCount + Φ.complexTail.realParamCount := rfl

/-- Strict positivity of `Φ.realParamCount` whenever `Φ.HasPosDims`. -/
theorem realParamCount_pos_of_hasPosDims {Φ : HybridComplexANN} (h : Φ.HasPosDims) :
    0 < Φ.realParamCount := by
  rw [realParamCount_def]
  exact Nat.add_pos_right _
    (Φ.complexTail.realParamCount_pos_of_hasPosDims ((hasPosDims_def Φ).mp h).2.2.2)

/-- Unfolding lemma for `HybridComplexANN.realize`. -/
theorem realize_def (Φ : HybridComplexANN) (aReal : ℝ → ℝ) (aComp : ℂ → ℂ)
    (x : Fin Φ.inDim → ℝ) :
    Φ.realize aReal aComp x =
      Φ.complexTail.realize aComp
        (pairToComplex (NeuralNetwork.multidimAct aReal (Φ.realHead.eval x))) := rfl

/-- Coordinatewise evaluation of `HybridComplexANN.realize`. -/
@[simp, grind =]
theorem realize_apply (Φ : HybridComplexANN) (aReal : ℝ → ℝ) (aComp : ℂ → ℂ)
    (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    Φ.realize aReal aComp x i =
      Φ.complexTail.realize aComp
        (pairToComplex (NeuralNetwork.multidimAct aReal (Φ.realHead.eval x))) i := rfl

/-- If both `aReal : ℝ → ℝ` and `aComp : ℂ → ℂ` are continuous, then `Φ.realize aReal aComp`
is continuous. -/
@[fun_prop]
theorem continuous_realize (Φ : HybridComplexANN) {aReal : ℝ → ℝ} {aComp : ℂ → ℂ}
    (hReal : Continuous aReal) (hComp : Continuous aComp) :
    Continuous (Φ.realize aReal aComp) :=
  (Φ.complexTail.continuous_realize hComp).comp
    (continuous_pairToComplex.comp
      ((NeuralNetwork.continuous_multidimAct hReal).comp Φ.realHead.continuous_eval))

/-- If `aReal : ℝ → ℝ` and `aComp : ℂ → ℂ` are `ContDiff ℝ k`, then `Φ.realize aReal aComp`
is `ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : HybridComplexANN) {aReal : ℝ → ℝ} {aComp : ℂ → ℂ}
    {k : WithTop ℕ∞} (hReal : ContDiff ℝ k aReal) (hComp : ContDiff ℝ k aComp) :
    ContDiff ℝ k (Φ.realize aReal aComp) :=
  (Φ.complexTail.contDiff_realize hComp).comp
    (contDiff_pairToComplex.comp
      ((NeuralNetwork.contDiff_multidimAct hReal).comp Φ.realHead.contDiff_eval))

end HybridComplexANN

end ComplexNetworks

/-! ### 3. Section 3.2 Hyperparameter Bounds -/

section HyperparameterBounds

/-- Every canonical PDE has strictly positive gate threshold initializer `0 < gateInitKappa p`. -/
theorem gateInitKappa_pos (p : CanonicalPDE) : 0 < gateInitKappa p := by
  cases p <;> rw [gateInitKappa_def] <;> norm_num

/-- Every canonical PDE has gate threshold initializer strictly below `1`. -/
theorem gateInitKappa_lt_one (p : CanonicalPDE) : gateInitKappa p < 1 := by
  cases p <;> rw [gateInitKappa_def] <;> norm_num

/-- Every canonical PDE has strictly positive unsupervised sample ratio. -/
theorem unsupervisedRatio_pos (p : CanonicalPDE) : 0 < unsupervisedRatio p := by
  cases p <;> rw [unsupervisedRatio_def] <;> norm_num

/-- Every canonical PDE has nonnegative dropout rate `0 ≤ dropoutRate p`. -/
theorem dropoutRate_nonneg (p : CanonicalPDE) : 0 ≤ dropoutRate p := by
  cases p <;> rw [dropoutRate_def] <;> norm_num

/-- Every canonical PDE has dropout rate strictly below `1`. -/
theorem dropoutRate_lt_one (p : CanonicalPDE) : dropoutRate p < 1 := by
  cases p <;> rw [dropoutRate_def] <;> norm_num

/-- Every canonical PDE has strictly positive preselector learning rate `0 < preselectorLR p`. -/
theorem preselectorLR_pos (p : CanonicalPDE) : 0 < preselectorLR p := by
  cases p <;> rw [preselectorLR_def] <;> norm_num

/-- Every canonical PDE has strictly positive initial denoising scale `0 < denoiseScaleInit p`. -/
theorem denoiseScaleInit_pos (p : CanonicalPDE) : 0 < denoiseScaleInit p := by
  cases p <;> rw [denoiseScaleInit_def] <;> norm_num

/-- `defaultLambda2` is strictly positive. -/
theorem defaultLambda2_pos : 0 < defaultLambda2 := by
  rw [defaultLambda2_def]
  norm_num

/-- `defaultDftAlpha` is strictly positive. -/
theorem defaultDftAlpha_pos : 0 < defaultDftAlpha := by
  rw [defaultDftAlpha_def]
  norm_num

/-- `defaultDftAlpha` is strictly less than `1`. -/
theorem defaultDftAlpha_lt_one : defaultDftAlpha < 1 := by
  rw [defaultDftAlpha_def]
  norm_num

/-- `defaultSolverLR` is strictly positive. -/
theorem defaultSolverLR_pos : 0 < defaultSolverLR := by
  rw [defaultSolverLR_def]
  norm_num

/-- `defaultPrebiasInit` is strictly positive. -/
theorem defaultPrebiasInit_pos : 0 < defaultPrebiasInit := by
  rw [defaultPrebiasInit_def]
  norm_num

/-- Every derivative-order penalty weight `derivativeOrderWeight d` is strictly positive. -/
theorem derivativeOrderWeight_pos (d : ℕ) : 0 < derivativeOrderWeight d := by
  cases d with
  | zero => rw [derivativeOrderWeight_zero]; exact Nat.one_pos
  | succ d => rw [derivativeOrderWeight_succ]; exact Nat.succ_pos d

end HyperparameterBounds

/-! ### 4. Non-Vacuity Concrete Witnesses -/

section Witnesses

private def sparseRealLayer (m n : ℕ) (w b : ℝ) : NeuralNetwork.AffineLayer m n where
  weight := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then w else 0
  bias := fun i ↦ if i.1 = 0 then b else 0

private lemma sparseRealLayer_eval_zero {m n : ℕ} [NeZero m] [NeZero n] (w b : ℝ)
    (x : Fin m → ℝ) :
    (sparseRealLayer m n w b).eval x 0 = w * x 0 + b := by
  rw [NeuralNetwork.AffineLayer.eval_apply]
  have hsum : ((sparseRealLayer m n w b).weight.mulVec x) 0 = w * x 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single (0 : Fin m) (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
    · simp [sparseRealLayer, hj]
    · exact absurd (Finset.mem_univ _) hmem
    · simp [sparseRealLayer]
  rw [hsum]
  simp [sparseRealLayer]

private def sparseComplexLayer (m n : ℕ) (w b : ℂ) : ComplexAffineLayer m n where
  weight := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then w else 0
  bias := fun i ↦ if i.1 = 0 then b else 0

private lemma sparseComplexLayer_eval_zero {m n : ℕ} [NeZero m] [NeZero n] (w b : ℂ)
    (z : Fin m → ℂ) :
    (sparseComplexLayer m n w b).eval z 0 = w * z 0 + b := by
  rw [ComplexAffineLayer.eval_apply]
  have hsum : ((sparseComplexLayer m n w b).weight.mulVec z) 0 = w * z 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single (0 : Fin m) (fun j _ hj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
    · simp [sparseComplexLayer, hj]
    · exact absurd (Finset.mem_univ _) hmem
    · simp [sparseComplexLayer]
  rw [hsum]
  simp [sparseComplexLayer]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  refine div_pos (sub_pos.mpr ?_) (add_pos (Real.exp_pos x) (Real.exp_pos (-x)))
  exact Real.exp_lt_exp.mpr (by linarith)

private lemma realLayer_act_step {m : ℕ} (n : ℕ) [NeZero m] [NeZero n] {x : Fin m → ℝ}
    (hx : 0 < x 0) :
    0 < NeuralNetwork.multidimAct Real.tanh ((sparseRealLayer m n 1 0).eval x) 0 := by
  rw [NeuralNetwork.multidimAct_apply, sparseRealLayer_eval_zero, one_mul, add_zero]
  exact tanh_pos_of_pos hx

private lemma complexLayer_step_unit {m : ℕ} (n : ℕ) [NeZero m] [NeZero n] (z : Fin m → ℂ)
    (hre : 0 < (z 0).re) (him : 0 < (z 0).im) :
    componentReLU ((sparseComplexLayer m n 1 0).eval z 0) = z 0 := by
  rw [sparseComplexLayer_eval_zero, one_mul, add_zero]
  apply Complex.ext <;> simp [max_eq_left hre.le, max_eq_left him.le]

/-- Non-vacuity witness for the real solver architecture (`solverHiddenLayers = 6`,
`solverHiddenWidth = 50`, `inDim = 2`, `outDim = 1`, depth `7`): there exists a `NeuralNetwork.ANN`
with positive layer dimensions whose `Real.tanh`-activated realization at `(1, 0)` is strictly
positive and nonzero. -/
theorem exists_nontrivial_realSolverANN :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 2 ∧ Φ.outDim = 1 ∧ Φ.length = solverHiddenLayers + 1 ∧ Φ.HasPosDims ∧
      ∃ (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim),
        0 < Φ.realize Real.tanh x i ∧ Φ.realize Real.tanh x ≠ 0 := by
  let L0 := sparseRealLayer 2 50 1 0
  let Lmid := sparseRealLayer 50 50 1 0
  let Lout := sparseRealLayer 50 1 1 0
  let c : NeuralNetwork.ANNChain 2 1 :=
    .cons L0 (.cons Lmid (.cons Lmid (.cons Lmid (.cons Lmid (.cons Lmid (.single Lout))))))
  let Φ : NeuralNetwork.ANN := ⟨2, 1, c⟩
  let x : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  have hx0 : (0 : ℝ) < x 0 := by simp [x]
  have h1 := realLayer_act_step 50 hx0
  have h2 := realLayer_act_step 50 h1
  have h3 := realLayer_act_step 50 h2
  have h4 := realLayer_act_step 50 h3
  have h5 := realLayer_act_step 50 h4
  have h6 := realLayer_act_step 50 h5
  have hpos : (0 : ℝ) < Φ.realize Real.tanh x 0 := by
    have hval : Φ.realize Real.tanh x 0 =
        Lout.eval (NeuralNetwork.multidimAct Real.tanh
          (Lmid.eval (NeuralNetwork.multidimAct Real.tanh
            (Lmid.eval (NeuralNetwork.multidimAct Real.tanh
              (Lmid.eval (NeuralNetwork.multidimAct Real.tanh
                (Lmid.eval (NeuralNetwork.multidimAct Real.tanh
                  (Lmid.eval (NeuralNetwork.multidimAct Real.tanh
                    (L0.eval x)))))))))))) 0 := by
      simp [Φ, c]
    rw [hval, sparseRealLayer_eval_zero, one_mul, add_zero]
    exact h6
  refine ⟨Φ, rfl, rfl, by rw [solverHiddenLayers_def]; rfl, by simp [Φ, c], x, 0, hpos, ?_⟩
  intro hzero
  exact absurd (congrFun hzero 0) hpos.ne'

/-- Non-vacuity witness for `ComplexANN` matching the complex preselector tail
(`preselectorTailLayers = 3`, `inDim = 25`, `outDim = 25`): `componentReLU`-activated evaluation
is nontrivial with strictly positive real and imaginary output components. -/
theorem exists_nontrivial_complexANN :
    ∃ Φ : ComplexANN,
      Φ.inDim = 25 ∧ Φ.outDim = 25 ∧ Φ.length = preselectorTailLayers ∧
      ∃ (z : Fin Φ.inDim → ℂ) (i : Fin Φ.outDim),
        0 < (Φ.realize componentReLU z i).re ∧
        0 < (Φ.realize componentReLU z i).im ∧
        Φ.realize componentReLU z ≠ 0 := by
  let L := sparseComplexLayer 25 25 1 0
  let Llast := sparseComplexLayer 25 25 1 Complex.I
  let c : ComplexANNChain 25 25 := .cons L (.cons L (.single Llast))
  let Φ : ComplexANN := ⟨25, 25, c⟩
  let z : Fin 25 → ℂ := fun j ↦ if j.1 = 0 then ⟨1, 1⟩ else 0
  have hz0 : z 0 = ⟨1, 1⟩ := by simp [z]
  have h1 : componentReLU (L.eval z 0) = ⟨1, 1⟩ := by
    rw [complexLayer_step_unit 25 z (by simp [hz0]) (by simp [hz0]), hz0]
  have heval : Φ.realize componentReLU z 0 = ⟨1, 2⟩ := by
    change Llast.eval (fun i ↦ componentReLU (L.eval (fun j ↦ componentReLU (L.eval z j)) i))
        0 = ⟨1, 2⟩
    rw [sparseComplexLayer_eval_zero]
    have hinner : componentReLU (L.eval (fun j ↦ componentReLU (L.eval z j)) 0) = ⟨1, 1⟩ := by
      rw [complexLayer_step_unit 25 _ (by rw [h1]; norm_num) (by rw [h1]; norm_num), h1]
    rw [hinner, one_mul]
    apply Complex.ext <;> norm_num
  refine ⟨Φ, rfl, rfl, by rw [preselectorTailLayers_def]; rfl, z, 0, ?_, ?_, ?_⟩
  · simp [heval]
  · simp [heval]
  · intro hzero
    have hre : (Φ.realize componentReLU z 0).re = 0 := congrArg Complex.re (congrFun hzero 0)
    simp [heval] at hre

/-- Non-vacuity witness for `HybridComplexANN` matching the canonical complex PDE solver
architecture (`inDim = 2`, `compHalf = 100`, `outDim = 1`, `complexTail.length = 5`,
`complexSolverWidth = 200`): there exists a `HybridComplexANN` whose `Real.tanh` /
`componentReLU` realization at `(1, 0)` has strictly positive real and imaginary parts. -/
theorem exists_nontrivial_hybridComplexSolver :
    ∃ Φ : HybridComplexANN,
      Φ.inDim = 2 ∧ Φ.compHalf = 100 ∧ Φ.outDim = 1 ∧
      2 * Φ.compHalf = complexSolverWidth ∧
      Φ.complexTail.length = complexSolverComplexLayers ∧
      ∃ (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim),
        0 < (Φ.realize Real.tanh componentReLU x i).re ∧
        0 < (Φ.realize Real.tanh componentReLU x i).im ∧
        Φ.realize Real.tanh componentReLU x ≠ 0 := by
  let rHead : NeuralNetwork.AffineLayer 2 (2 * 100) :=
    { weight := Matrix.of fun i j ↦ if (i.1 = 0 ∨ i.1 = 100) ∧ j.1 = 0 then 1 else 0
      bias := 0 }
  let Lc := sparseComplexLayer 100 100 1 0
  let Lout := sparseComplexLayer 100 1 (2 + Complex.I) 0
  let tail : ComplexANNChain 100 1 :=
    .cons Lc (.cons Lc (.cons Lc (.cons Lc (.single Lout))))
  let Φ : HybridComplexANN := ⟨2, 100, 1, rHead, tail⟩
  let x : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  let z0 : Fin 100 → ℂ := pairToComplex (NeuralNetwork.multidimAct Real.tanh (rHead.eval x))
  have hr0 : rHead.eval x ((Fin.castAdd 100 (0 : Fin 100)).cast (two_mul 100).symm) = 1 := by
    rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    dsimp [rHead]; simp [x]
  have hr100 : rHead.eval x ((Fin.natAdd 100 (0 : Fin 100)).cast (two_mul 100).symm) = 1 := by
    rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    dsimp [rHead]; simp [x]
  have hz0_eq : z0 0 = ⟨Real.tanh 1, Real.tanh 1⟩ := by
    change pairToComplex (NeuralNetwork.multidimAct Real.tanh (rHead.eval x)) 0 =
      ⟨Real.tanh 1, Real.tanh 1⟩
    rw [pairToComplex_apply, NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply,
      hr0, hr100]
  have htanh : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
  have hz_re : 0 < (z0 0).re := by rw [hz0_eq]; exact htanh
  have hz_im : 0 < (z0 0).im := by rw [hz0_eq]; exact htanh
  have hs1 := complexLayer_step_unit 100 z0 hz_re hz_im
  have hs2 := complexLayer_step_unit 100 (fun i ↦ componentReLU (Lc.eval z0 i))
    (by rw [hs1]; exact hz_re) (by rw [hs1]; exact hz_im)
  have hs3 := complexLayer_step_unit 100
    (fun i ↦ componentReLU (Lc.eval (fun j ↦ componentReLU (Lc.eval z0 j)) i))
    (by rw [hs2, hs1]; exact hz_re) (by rw [hs2, hs1]; exact hz_im)
  have hs4 := complexLayer_step_unit 100
    (fun i ↦ componentReLU (Lc.eval
      (fun j ↦ componentReLU (Lc.eval (fun k ↦ componentReLU (Lc.eval z0 k)) j)) i))
    (by rw [hs3, hs2, hs1]; exact hz_re) (by rw [hs3, hs2, hs1]; exact hz_im)
  have heval : Φ.realize Real.tanh componentReLU x 0 =
      (2 + Complex.I) * ⟨Real.tanh 1, Real.tanh 1⟩ := by
    change Lout.eval _ 0 = (2 + Complex.I) * ⟨Real.tanh 1, Real.tanh 1⟩
    rw [sparseComplexLayer_eval_zero, add_zero, hs4, hs3, hs2, hs1, hz0_eq]
  refine ⟨Φ, rfl, rfl, rfl, by rw [complexSolverWidth_def]; rfl,
    by rw [complexSolverComplexLayers_def]; rfl, x, 0, ?_, ?_, ?_⟩
  · rw [heval]; simp [Complex.mul_re, htanh]
  · rw [heval]; simp [Complex.mul_im]; linarith
  · intro hzero
    have him : (Φ.realize Real.tanh componentReLU x 0).im = 0 :=
      congrArg Complex.im (congrFun hzero 0)
    rw [heval] at him
    simp [Complex.mul_im] at him
    linarith

end Witnesses

end Papers.arxiv_2206_12901
