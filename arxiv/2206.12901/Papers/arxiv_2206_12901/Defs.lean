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

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Noise-Aware Physics-Informed Machine Learning (nPIML): Core Definitions

Core activations (`halfTanhOne`, `componentReLU`), real-to-complex embeddings (`realToComplex`,
`pairToComplex`), complex and hybrid neural-network architectures (`ComplexAffineLayer`,
`ComplexANNChain`, `ComplexANN`, `HybridComplexANN`), canonical PDE taxonomy (`CanonicalPDE`),
derivative-order weights (`derivativeOrderWeight`), and Section 3.2 experimental hyperparameters
from `arXiv:2206.12901` (`method.tex` lines 31–51, `result.tex` lines 51–58, 72–78).
-/

public section

namespace Papers.arxiv_2206_12901

open NeuralNetwork

section ActivationsAndEmbeddings

/-- Shifted hyperbolic tangent activation `(Real.tanh x + 1) / 2` mapping `ℝ` onto `(0, 1)`. -/
@[expose] noncomputable def halfTanhOne (x : ℝ) : ℝ := (Real.tanh x + 1) / 2
lemma halfTanhOne_def (x : ℝ) : halfTanhOne x = (Real.tanh x + 1) / 2 := rfl
@[simp, grind =] lemma halfTanhOne_apply (x : ℝ) : halfTanhOne x = (Real.tanh x + 1) / 2 := rfl

/-- Componentwise complex ReLU activation `z ↦ ⟨max z.re 0, max z.im 0⟩`. -/
@[expose] def componentReLU (z : ℂ) : ℂ := ⟨max z.re 0, max z.im 0⟩
lemma componentReLU_def (z : ℂ) : componentReLU z = ⟨max z.re 0, max z.im 0⟩ := rfl
@[simp, grind =] lemma componentReLU_re (z : ℂ) : (componentReLU z).re = max z.re 0 := rfl
@[simp, grind =] lemma componentReLU_im (z : ℂ) : (componentReLU z).im = max z.im 0 := rfl

/-- Canonical coordinatewise embedding `(Fin d → ℝ) → (Fin d → ℂ)`. -/
@[expose] def realToComplex {d : ℕ} (v : Fin d → ℝ) : Fin d → ℂ := fun i ↦ (v i : ℂ)
lemma realToComplex_def {d : ℕ} (v : Fin d → ℝ) : realToComplex v = fun i ↦ (v i : ℂ) := rfl
@[simp, grind =] lemma realToComplex_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    realToComplex v i = (v i : ℂ) := rfl

/-- Pair real vector `(Fin (2 * d) → ℝ)` into `Fin d → ℂ` (first `d` real, last `d` imag). -/
@[expose] def pairToComplex {d : ℕ} (v : Fin (2 * d) → ℝ) : Fin d → ℂ :=
  fun i ↦ ⟨v ((Fin.castAdd d i).cast (two_mul d).symm),
    v ((Fin.natAdd d i).cast (two_mul d).symm)⟩
lemma pairToComplex_def {d : ℕ} (v : Fin (2 * d) → ℝ) :
    pairToComplex v = fun i ↦ ⟨v ((Fin.castAdd d i).cast (two_mul d).symm),
      v ((Fin.natAdd d i).cast (two_mul d).symm)⟩ := rfl
@[simp, grind =] lemma pairToComplex_apply {d : ℕ} (v : Fin (2 * d) → ℝ) (i : Fin d) :
    pairToComplex v i = ⟨v ((Fin.castAdd d i).cast (two_mul d).symm),
      v ((Fin.natAdd d i).cast (two_mul d).symm)⟩ := rfl
lemma pairToComplex_re {d : ℕ} (v : Fin (2 * d) → ℝ) (i : Fin d) :
    (pairToComplex v i).re = v ((Fin.castAdd d i).cast (two_mul d).symm) := rfl
lemma pairToComplex_im {d : ℕ} (v : Fin (2 * d) → ℝ) (i : Fin d) :
    (pairToComplex v i).im = v ((Fin.natAdd d i).cast (two_mul d).symm) := rfl

end ActivationsAndEmbeddings

section ComplexArchitectures

/-- A complex-valued affine layer mapping `ℂ^inDim` to `ℂ^outDim` via `z ↦ weight *ᵥ z + bias`. -/
@[ext]
structure ComplexAffineLayer (inDim outDim : ℕ) where
  /-- Complex weight matrix `W ∈ ℂ^{outDim × inDim}`. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℂ
  /-- Complex bias vector `b ∈ ℂ^{outDim}`. -/
  bias : Fin outDim → ℂ

namespace ComplexAffineLayer

/-- Affine evaluation `z ↦ L.weight.mulVec z + L.bias` of a complex affine layer. -/
@[expose] def eval {m n : ℕ} (L : ComplexAffineLayer m n) (z : Fin m → ℂ) : Fin n → ℂ :=
  L.weight.mulVec z + L.bias
lemma eval_def {m n : ℕ} (L : ComplexAffineLayer m n) (z : Fin m → ℂ) :
    L.eval z = L.weight.mulVec z + L.bias := rfl
@[simp, grind =] lemma eval_apply {m n : ℕ} (L : ComplexAffineLayer m n) (z : Fin m → ℂ)
    (i : Fin n) : L.eval z i = (L.weight.mulVec z) i + L.bias i := rfl

/-- Total count `2 * outDim * (inDim + 1)` of real scalar parameters in a complex affine layer. -/
@[expose] def realParamCount {m n : ℕ} : ComplexAffineLayer m n → ℕ | _ => 2 * n * (m + 1)
lemma realParamCount_def {m n : ℕ} (L : ComplexAffineLayer m n) :
    L.realParamCount = 2 * n * (m + 1) := rfl
@[simp, grind =] lemma realParamCount_eq {m n : ℕ} (L : ComplexAffineLayer m n) :
    L.realParamCount = 2 * n * (m + 1) := rfl

end ComplexAffineLayer

/-- A nonempty chain of dimension-compatible complex affine layers mapping `ℂ^m` to `ℂ^n`. -/
inductive ComplexANNChain : ℕ → ℕ → Type
  | single {m n : ℕ} (layer : ComplexAffineLayer m n) : ComplexANNChain m n
  | cons {m k n : ℕ} (head : ComplexAffineLayer m k) (tail : ComplexANNChain k n) :
      ComplexANNChain m n

namespace ComplexANNChain

/-- Number of complex affine layers (`≥ 1`) in a `ComplexANNChain`. -/
@[expose] def length : {m n : ℕ} → ComplexANNChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1
@[simp, grind =] lemma length_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).length = 1 := rfl
@[simp, grind =] lemma length_cons {m k n : ℕ} (head : ComplexAffineLayer m k)
    (tail : ComplexANNChain k n) : (cons head tail).length = tail.length + 1 := rfl

/-- Layer dimension list `[l₀, l₁, ..., l_L]` of a `ComplexANNChain`. -/
@[expose] def dims : {m n : ℕ} → ComplexANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims
@[simp, grind =] lemma dims_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).dims = [m, n] := rfl
@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : ComplexAffineLayer m k)
    (tail : ComplexANNChain k n) : (cons head tail).dims = m :: tail.dims := rfl

/-- Predicate asserting that every layer dimension in `c.dims` is strictly positive. -/
@[expose] def HasPosDims {m n : ℕ} (c : ComplexANNChain m n) : Prop := ∀ d ∈ c.dims, 0 < d
lemma hasPosDims_def {m n : ℕ} (c : ComplexANNChain m n) :
    c.HasPosDims ↔ ∀ d ∈ c.dims, 0 < d := Iff.rfl

/-- Total real scalar parameter count of a `ComplexANNChain`. -/
@[expose] def realParamCount : {m n : ℕ} → ComplexANNChain m n → ℕ
  | _, _, single L => L.realParamCount
  | _, _, cons head tail => head.realParamCount + tail.realParamCount
@[simp, grind =] lemma realParamCount_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).realParamCount = 2 * n * (m + 1) := rfl
@[simp, grind =] lemma realParamCount_cons {m k n : ℕ} (head : ComplexAffineLayer m k)
    (tail : ComplexANNChain k n) :
    (cons head tail).realParamCount = 2 * k * (m + 1) + tail.realParamCount := rfl

/-- Complex realization `(Fin m → ℂ) → (Fin n → ℂ)` of a `ComplexANNChain` with activation `a`. -/
@[expose] def realize {m n : ℕ} : ComplexANNChain m n → (ℂ → ℂ) → (Fin m → ℂ) → (Fin n → ℂ)
  | single L, _, z => L.eval z
  | cons head tail, a, z => tail.realize a (fun i ↦ a (head.eval z i))
@[simp, grind =] lemma realize_single {m n : ℕ} (L : ComplexAffineLayer m n) (a : ℂ → ℂ)
    (z : Fin m → ℂ) : (single L).realize a z = L.eval z := rfl
@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : ComplexAffineLayer m k)
    (tail : ComplexANNChain k n) (a : ℂ → ℂ) (z : Fin m → ℂ) :
    (cons head tail).realize a z = tail.realize a (fun i ↦ a (head.eval z i)) := rfl

end ComplexANNChain

/-- Bundled complex feedforward neural network with `inDim`, `outDim`, and layer chain. -/
@[ext]
structure ComplexANN where
  /-- Input complex dimension. -/
  inDim : ℕ
  /-- Output complex dimension. -/
  outDim : ℕ
  /-- Chain of complex affine layers from `ℂ^inDim` to `ℂ^outDim`. -/
  chain : ComplexANNChain inDim outDim

namespace ComplexANN

/-- Construct a single-layer `ComplexANN` from a `ComplexAffineLayer`. -/
@[expose] def single {m n : ℕ} (L : ComplexAffineLayer m n) : ComplexANN :=
  ⟨m, n, ComplexANNChain.single L⟩
@[simp, grind =] lemma inDim_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).inDim = m := rfl
@[simp, grind =] lemma outDim_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).outDim = n := rfl
@[simp, grind =] lemma chain_single {m n : ℕ} (L : ComplexAffineLayer m n) :
    (single L).chain = ComplexANNChain.single L := rfl

/-- Number of complex affine layers (`≥ 1`) of a `ComplexANN`. -/
@[expose] def length (Φ : ComplexANN) : ℕ := Φ.chain.length
@[simp, grind =] lemma length_mk (m n : ℕ) (c : ComplexANNChain m n) :
    (ComplexANN.mk m n c).length = c.length := rfl
/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `ComplexANN`. -/
@[expose] def dims (Φ : ComplexANN) : List ℕ := Φ.chain.dims
@[simp, grind =] lemma dims_mk (m n : ℕ) (c : ComplexANNChain m n) :
    (ComplexANN.mk m n c).dims = c.dims := rfl
/-- Predicate asserting that all layer dimensions of `Φ` are strictly positive. -/
@[expose] def HasPosDims (Φ : ComplexANN) : Prop := Φ.chain.HasPosDims
@[simp, grind =] lemma hasPosDims_mk (m n : ℕ) (c : ComplexANNChain m n) :
    (ComplexANN.mk m n c).HasPosDims ↔ c.HasPosDims := Iff.rfl
/-- Total real scalar parameter count of a `ComplexANN`. -/
@[expose] def realParamCount (Φ : ComplexANN) : ℕ := Φ.chain.realParamCount
@[simp, grind =] lemma realParamCount_mk (m n : ℕ) (c : ComplexANNChain m n) :
    (ComplexANN.mk m n c).realParamCount = c.realParamCount := rfl
/-- Complex realization `(Fin Φ.inDim → ℂ) → (Fin Φ.outDim → ℂ)` of a `ComplexANN`. -/
@[expose] def realize (Φ : ComplexANN) (a : ℂ → ℂ) (z : Fin Φ.inDim → ℂ) : Fin Φ.outDim → ℂ :=
  Φ.chain.realize a z
@[simp, grind =] lemma realize_mk (m n : ℕ) (c : ComplexANNChain m n) (a : ℂ → ℂ)
    (z : Fin m → ℂ) : (ComplexANN.mk m n c).realize a z = c.realize a z := rfl

end ComplexANN

/-- Hybrid real-head / complex-tail neural network mapping `ℝ^inDim` to `ℂ^outDim`. -/
@[ext]
structure HybridComplexANN where
  /-- Real input dimension (e.g., `2` for spatio-temporal `(x, t)`). -/
  inDim : ℕ
  /-- Number of complex hidden units formed by pairing the `2 * compHalf` real head outputs. -/
  compHalf : ℕ
  /-- Complex output dimension. -/
  outDim : ℕ
  /-- Initial real affine layer mapping `ℝ^inDim` to `ℝ^(2 * compHalf)`. -/
  realHead : NeuralNetwork.AffineLayer inDim (2 * compHalf)
  /-- Complex affine layer chain mapping `ℂ^compHalf` to `ℂ^outDim`. -/
  complexTail : ComplexANNChain compHalf outDim

namespace HybridComplexANN

/-- Predicate asserting that input, paired hidden, and all complex tail dimensions are positive. -/
@[expose] def HasPosDims (Φ : HybridComplexANN) : Prop :=
  0 < Φ.inDim ∧ 0 < Φ.compHalf ∧ 0 < Φ.outDim ∧ Φ.complexTail.HasPosDims
@[simp, grind =] lemma hasPosDims_mk (m c n : ℕ) (r : NeuralNetwork.AffineLayer m (2 * c))
    (t : ComplexANNChain c n) :
    (HybridComplexANN.mk m c n r t).HasPosDims ↔ 0 < m ∧ 0 < c ∧ 0 < n ∧ t.HasPosDims :=
  Iff.rfl
/-- Total real scalar parameter count of a `HybridComplexANN`. -/
@[expose] def realParamCount (Φ : HybridComplexANN) : ℕ :=
  Φ.realHead.paramCount + Φ.complexTail.realParamCount
@[simp, grind =] lemma realParamCount_mk (m c n : ℕ) (r : NeuralNetwork.AffineLayer m (2 * c))
    (t : ComplexANNChain c n) :
    (HybridComplexANN.mk m c n r t).realParamCount = r.paramCount + t.realParamCount := rfl
/-- Realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℂ)` of a `HybridComplexANN`. -/
@[expose] def realize (Φ : HybridComplexANN) (aReal : ℝ → ℝ) (aComp : ℂ → ℂ)
    (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℂ :=
  Φ.complexTail.realize aComp (pairToComplex (NeuralNetwork.multidimAct aReal (Φ.realHead.eval x)))
@[simp, grind =] lemma realize_mk (m c n : ℕ) (r : NeuralNetwork.AffineLayer m (2 * c))
    (t : ComplexANNChain c n) (aReal : ℝ → ℝ) (aComp : ℂ → ℂ) (x : Fin m → ℝ) :
    (HybridComplexANN.mk m c n r t).realize aReal aComp x =
      t.realize aComp (pairToComplex (NeuralNetwork.multidimAct aReal (r.eval x))) := rfl

end HybridComplexANN

end ComplexArchitectures

section CanonicalPDEs

/-- The 5 canonical PDE benchmarks studied in `result.tex` Section 3. -/
inductive CanonicalPDE
  | burgers | kdv | ks | qho | nls
  deriving DecidableEq, Repr

/-- Derivative-order penalty weight `w_j` (`method.tex` lines 50–51). -/
@[expose] def derivativeOrderWeight : ℕ → ℕ
  | 0 => 1
  | d + 1 => d + 1
@[simp, grind =] lemma derivativeOrderWeight_zero : derivativeOrderWeight 0 = 1 := rfl
@[simp, grind =] lemma derivativeOrderWeight_succ (d : ℕ) :
    derivativeOrderWeight (d + 1) = d + 1 := rfl

/-- Ratio `N_r / N_f` of unsupervised to supervised samples (`result.tex` line 52). -/
@[expose] def unsupervisedRatio : CanonicalPDE → ℝ
  | .burgers => 1 | .kdv => 1 | .ks => 0.5 | .qho => 0.5 | .nls => 1
lemma unsupervisedRatio_def (p : CanonicalPDE) :
    unsupervisedRatio p = match p with
      | .burgers => 1 | .kdv => 1 | .ks => 0.5 | .qho => 0.5 | .nls => 1 := by cases p <;> rfl
@[simp, grind =] lemma unsupervisedRatio_burgers : unsupervisedRatio .burgers = 1 := rfl
@[simp, grind =] lemma unsupervisedRatio_kdv : unsupervisedRatio .kdv = 1 := rfl
@[simp, grind =] lemma unsupervisedRatio_ks : unsupervisedRatio .ks = 0.5 := rfl
@[simp, grind =] lemma unsupervisedRatio_qho : unsupervisedRatio .qho = 0.5 := rfl
@[simp, grind =] lemma unsupervisedRatio_nls : unsupervisedRatio .nls = 1 := rfl

/-- Preselector tail dropout probability (`result.tex` line 52). -/
@[expose] def dropoutRate : CanonicalPDE → ℝ
  | .burgers => 0 | .kdv => 0.1 | .ks => 0.1 | .qho => 0 | .nls => 0
lemma dropoutRate_def (p : CanonicalPDE) :
    dropoutRate p = match p with
      | .burgers => 0 | .kdv => 0.1 | .ks => 0.1 | .qho => 0 | .nls => 0 := by cases p <;> rfl
@[simp, grind =] lemma dropoutRate_burgers : dropoutRate .burgers = 0 := rfl
@[simp, grind =] lemma dropoutRate_kdv : dropoutRate .kdv = 0.1 := rfl
@[simp, grind =] lemma dropoutRate_ks : dropoutRate .ks = 0.1 := rfl
@[simp, grind =] lemma dropoutRate_qho : dropoutRate .qho = 0 := rfl
@[simp, grind =] lemma dropoutRate_nls : dropoutRate .nls = 0 := rfl

/-- Threshold initialization scale `κ` (`result.tex` line 54). -/
@[expose] def gateInitKappa : CanonicalPDE → ℝ
  | .burgers => 0.75 | .kdv => 0.7 | .ks => 0.8 | .qho => 0.9 | .nls => 0.9
lemma gateInitKappa_def (p : CanonicalPDE) :
    gateInitKappa p = match p with
      | .burgers => 0.75 | .kdv => 0.7 | .ks => 0.8 | .qho => 0.9 | .nls => 0.9 := by
  cases p <;> rfl
@[simp, grind =] lemma gateInitKappa_burgers : gateInitKappa .burgers = 0.75 := rfl
@[simp, grind =] lemma gateInitKappa_kdv : gateInitKappa .kdv = 0.7 := rfl
@[simp, grind =] lemma gateInitKappa_ks : gateInitKappa .ks = 0.8 := rfl
@[simp, grind =] lemma gateInitKappa_qho : gateInitKappa .qho = 0.9 := rfl
@[simp, grind =] lemma gateInitKappa_nls : gateInitKappa .nls = 0.9 := rfl

/-- Learning rate for preselector parameters `θ_s` (`result.tex` line 54). -/
@[expose] noncomputable def preselectorLR : CanonicalPDE → ℝ
  | .burgers => 10 ^ (-2 : ℤ) | .kdv => 10 ^ (-2 : ℤ) | .ks => 10 ^ (-3 : ℤ)
  | .qho => 10 ^ (-1 : ℤ) | .nls => 10 ^ (-1 : ℤ)
lemma preselectorLR_def (p : CanonicalPDE) :
    preselectorLR p = match p with
      | .burgers => 10 ^ (-2 : ℤ) | .kdv => 10 ^ (-2 : ℤ) | .ks => 10 ^ (-3 : ℤ)
      | .qho => 10 ^ (-1 : ℤ) | .nls => 10 ^ (-1 : ℤ) := by cases p <;> rfl
@[simp, grind =] lemma preselectorLR_burgers : preselectorLR .burgers = 10 ^ (-2 : ℤ) := rfl
@[simp, grind =] lemma preselectorLR_kdv : preselectorLR .kdv = 10 ^ (-2 : ℤ) := rfl
@[simp, grind =] lemma preselectorLR_ks : preselectorLR .ks = 10 ^ (-3 : ℤ) := rfl
@[simp, grind =] lemma preselectorLR_qho : preselectorLR .qho = 10 ^ (-1 : ℤ) := rfl
@[simp, grind =] lemma preselectorLR_nls : preselectorLR .nls = 10 ^ (-1 : ℤ) := rfl

/-- Initial value of denoising scale parameters `β'_{(x,t)}` and `β'_u` (`result.tex` line 52). -/
@[expose] noncomputable def denoiseScaleInit : CanonicalPDE → ℝ
  | .burgers => 10 ^ (-3 : ℤ) | .kdv => 10 ^ (-3 : ℤ) | .ks => 10 ^ (-3 : ℤ)
  | .qho => 10 ^ (-5 : ℤ) | .nls => 10 ^ (-5 : ℤ)
lemma denoiseScaleInit_def (p : CanonicalPDE) :
    denoiseScaleInit p = match p with
      | .burgers => 10 ^ (-3 : ℤ) | .kdv => 10 ^ (-3 : ℤ) | .ks => 10 ^ (-3 : ℤ)
      | .qho => 10 ^ (-5 : ℤ) | .nls => 10 ^ (-5 : ℤ) := by cases p <;> rfl
@[simp, grind =] lemma denoiseScaleInit_burgers : denoiseScaleInit .burgers = 10 ^ (-3 : ℤ) := rfl
@[simp, grind =] lemma denoiseScaleInit_kdv : denoiseScaleInit .kdv = 10 ^ (-3 : ℤ) := rfl
@[simp, grind =] lemma denoiseScaleInit_ks : denoiseScaleInit .ks = 10 ^ (-3 : ℤ) := rfl
@[simp, grind =] lemma denoiseScaleInit_qho : denoiseScaleInit .qho = 10 ^ (-5 : ℤ) := rfl
@[simp, grind =] lemma denoiseScaleInit_nls : denoiseScaleInit .nls = 10 ^ (-5 : ℤ) := rfl

/-- Boolean flag indicating whether a canonical PDE is complex-valued (`qho` and `nls`). -/
@[expose] def isComplexValued : CanonicalPDE → Bool
  | .burgers => false | .kdv => false | .ks => false | .qho => true | .nls => true
lemma isComplexValued_def (p : CanonicalPDE) :
    isComplexValued p = match p with
      | .burgers => false | .kdv => false | .ks => false | .qho => true | .nls => true := by
  cases p <;> rfl
@[simp, grind =] lemma isComplexValued_burgers : isComplexValued .burgers = false := rfl
@[simp, grind =] lemma isComplexValued_kdv : isComplexValued .kdv = false := rfl
@[simp, grind =] lemma isComplexValued_ks : isComplexValued .ks = false := rfl
@[simp, grind =] lemma isComplexValued_qho : isComplexValued .qho = true := rfl
@[simp, grind =] lemma isComplexValued_nls : isComplexValued .nls = true := rfl

/-- Shared derivative-order balancing weight `λ₂ = 0.1` (`result.tex` line 52). -/
@[expose] def defaultLambda2 : ℝ := 0.1
lemma defaultLambda2_def : defaultLambda2 = 0.1 := rfl
/-- Shared denoising DFT threshold fraction `α = 0.1` (`result.tex` line 58). -/
@[expose] def defaultDftAlpha : ℝ := 0.1
lemma defaultDftAlpha_def : defaultDftAlpha = 0.1 := rfl
/-- Shared solver learning rate `10⁻⁷` during joint training (`result.tex` line 54). -/
@[expose] def defaultSolverLR : ℝ := 1e-7
lemma defaultSolverLR_def : defaultSolverLR = 1e-7 := rfl
/-- Shared initial bias `0.01` for hidden layers (`result.tex` line 52). -/
@[expose] def defaultPrebiasInit : ℝ := 0.01
lemma defaultPrebiasInit_def : defaultPrebiasInit = 0.01 := rfl
/-- Number of hidden layers (`6`) in the real solver network (`result.tex` line 52). -/
@[expose] def solverHiddenLayers : ℕ := 6
lemma solverHiddenLayers_def : solverHiddenLayers = 6 := rfl
/-- Hidden layer width (`50`) of the real solver network (`result.tex` line 52). -/
@[expose] def solverHiddenWidth : ℕ := 50
lemma solverHiddenWidth_def : solverHiddenWidth = 50 := rfl
/-- Number of complex linear layers (`5`) in the complex solver (`result.tex` line 73). -/
@[expose] def complexSolverComplexLayers : ℕ := 5
lemma complexSolverComplexLayers_def : complexSolverComplexLayers = 5 := rfl
/-- Total real/imag width (`200`) of the complex solver (`result.tex` line 73). -/
@[expose] def complexSolverWidth : ℕ := 200
lemma complexSolverWidth_def : complexSolverWidth = 200 := rfl
/-- Number of hidden layers (`3`) in the preselector tail (`result.tex` line 52). -/
@[expose] def preselectorTailLayers : ℕ := 3
lemma preselectorTailLayers_def : preselectorTailLayers = 3 := rfl
/-- Hidden width (`50`) of the preselector (`result.tex` lines 52, 77). -/
@[expose] def preselectorWidth : ℕ := 50
lemma preselectorWidth_def : preselectorWidth = 50 := rfl
/-- Number of hidden layers (`2`) in projection networks (`result.tex` line 52). -/
@[expose] def projectionHiddenLayers : ℕ := 2
lemma projectionHiddenLayers_def : projectionHiddenLayers = 2 := rfl
/-- Hidden width (`32`) of projection networks (`result.tex` line 52). -/
@[expose] def projectionHiddenWidth : ℕ := 32
lemma projectionHiddenWidth_def : projectionHiddenWidth = 32 := rfl

end CanonicalPDEs

end Papers.arxiv_2206_12901
