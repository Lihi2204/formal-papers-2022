module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Xuan, Kris T. Delaney, Hector D.
   Ceniceros, Glenn H. Fredrickson, "Machine Learning and Polymer Self-Consistent Field Theory
   in Two Spatial Dimensions", arXiv:2212.10478 (v1), https://arxiv.org/abs/2212.10478, DOI:
   https://doi.org/10.1063/5.0142608. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogSumExpActivation.Activations
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.ResidualStability
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.StridedConv2D
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Papers.arxiv_2212_10478.SobolevTraining

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ScftGAN Architectures, Distributional Objectives, and Algorithm 1 Selection

This module formalizes the generative adversarial network architectures, measure-theoretic
expected objectives, and minimum-gradient saddle-point selection pipeline of Xuan, Delaney,
Ceniceros, and Fredrickson (`arXiv:2212.10478v1`, Section 4 Eqs. (14)–(18), Algorithm 1
, and Appendix A.1–A.2):

1. **Multi-channel transposed and strided 2D convolutions and full `ScftGenerator` /
   `ScftDiscriminator` networks (Eqs. (16)–(17), Appendix A.2 Table 5)**:
   - Guarded spatial output-size formula `convTranspose2dOutSize` alongside canonical
     `NeuralNetwork.convOutSize`.
   - Multi-channel `ConvTranspose2dLayer` together with canonical
     `NeuralNetwork.StridedConv2DLayer`, `NeuralNetwork.BatchNorm2DParams`
     (`NeuralNetwork.featureBatchNorm2D` via `NeuralNetwork.feature2DPixelEquiv`),
     `NeuralNetwork.concatChannels2D` (`NeuralNetwork.constFeature2D`), and
     `SpecialActivation.leakyReluFn`.
   - Complete 11-layer `ScftGenerator` (`1 × 1 → 4 × 4 → 8 × 8 → 16 × 16 → 32 × 32`, channel
     widths `(16+5 → 512 → 256 → 128 → 64^7 → 1)`, `Sigmoid` output) and 5-layer
     `ScftDiscriminator` (`32 × 32 → 32 × 32 → 16 × 16 → 8 × 8 → 4 × 4 → 1 × 1`, channel widths
     `(1+5 → 64 → 128 → 256 → 512 → 1)`, `LeakyReLU` + `Sigmoid` output), proving strict `(0, 1)`
     range bounds on `ScftGenerator.eval` and `ScftDiscriminator.eval` plus concrete non-trivial
     instances `ScftGenerator.unit` and `ScftDiscriminator.unit`.
2. **Measure-theoretic Vanilla GAN (Eq. (14)) and ScftGAN (Eq. (15)) minimax objectives**:
   - Bochner-integral value functions `vanillaGanValue` and
     `scftGanValue` integrating over real data pairs, latent noise `z`,
     shuffled parameter pairings `S(y)`, and the surrogate Hamiltonian penalty
     `λ (H(y) - H̃(y, G(y, z)))²`.
   - Direct optimal-discriminator upper bounds `vanillaGanValue_le_optimal` (bridging
     `vanillaGanValue` under `ν.withDensity` to `D*(x) = pData(x) / (pData(x) + pGen(x))`) and
     `scftGanValue_le_optimal` (bridging `scftGanValue ... D G` directly with `ScftDiscriminator`
     and `ScftGenerator` via `ScftDiscriminator.eval_mem_Ioo` to `D*(ρ, y) = 2 pData(ρ, y) /
     (2 pData(ρ, y) + pGen(ρ, y) + pShuf(ρ, y))` plus the `D`-independent `λ` Hamiltonian penalty).
3. **Algorithm 1, GD fine-tuning (Eq. (18)), and Appendix A.1 early stopping**:
   - `surrogateGradGrid2D` (`gradGrid2D (surrogateHamiltonian net ...)`), proving automatic shift
     equivariance `surrogateGradGrid2D_shiftGrid2D` and Frobenius-norm shift invariance
     `surrogateGradNorm_shift_invariant` with **zero** callback hypotheses.
   - `densityGradientDescentStep`, `selectMinGradDensity`, `predictHamiltonianML`,
     and coupled validation-MSE early stopping `selectEarlyStoppingCheckpoint` (Appendix A.1,
     Eq. (A.1)).

## Main declarations

- `Papers.arxiv_2212_10478.ConvTranspose2dLayer`,
  `Papers.arxiv_2212_10478.concatParamChannels2D`,
  `Papers.arxiv_2212_10478.batchNormFeatureMap2D`,
  `Papers.arxiv_2212_10478.ScftGenerator`, `Papers.arxiv_2212_10478.ScftDiscriminator`
- `Papers.arxiv_2212_10478.ScftGenerator.eval_mem_Ioo`,
  `Papers.arxiv_2212_10478.ScftDiscriminator.eval_mem_Ioo`
- `Papers.arxiv_2212_10478.vanillaGanValue`,
  `Papers.arxiv_2212_10478.vanillaGanValue_le_optimal`,
  `Papers.arxiv_2212_10478.scftGanValue`, `Papers.arxiv_2212_10478.scftGanValue_le_optimal`
- `Papers.arxiv_2212_10478.surrogateGradGrid2D`,
  `Papers.arxiv_2212_10478.surrogateGradNorm_shift_invariant`,
  `Papers.arxiv_2212_10478.densityGradientDescentStep`,
  `Papers.arxiv_2212_10478.selectMinGradDensity`,
  `Papers.arxiv_2212_10478.predictHamiltonianML`,
  `Papers.arxiv_2212_10478.validationHamiltonianMSE`,
  `Papers.arxiv_2212_10478.selectEarlyStoppingCheckpoint`

## Source correspondence

From `XDCF2020_v3.tex`
(`arXiv:2212.10478v1`, Section 4 and Appendix A.1–A.2):

- Section 4.1, Eq. (14) (, line 350): `vanillaGanValue`,
  `vanillaGanValue_le_optimal`, `vanillaGanValue_equilibrium`.
- Section 4.2, Eq. (15) (, lines 380–381): `scftGanValue`,
  `scftGanValue_le_optimal`.
- Section 4.2, Eqs. (16)–(17) and
  Appendix A.2 (, Table 5 & line 758): `ConvTranspose2dLayer`,
  `NeuralNetwork.StridedConv2DLayer`, `NeuralNetwork.BatchNorm2DParams`,
  `NeuralNetwork.featureBatchNorm2D`, `NeuralNetwork.concatChannels2D`,
  `NeuralNetwork.constFeature2D`, `NeuralNetwork.convOutSize`, `ScftGenerator`,
  `ScftDiscriminator`, `ScftGenerator.eval_mem_Ioo`, `ScftDiscriminator.eval_mem_Ioo`.
- Section 4.3–4.4, Eq. (18) (, line 430) & Algorithm 1 (,
  lines 456–480): `surrogateGradGrid2D`, `densityGradientDescentStep`, `selectMinGradDensity`,
  `predictHamiltonianML`, `surrogateGradNorm_shift_invariant`.
- Appendix A.1, Eq. (A.1) (line 724): `validationHamiltonianMSE`,
  `selectEarlyStoppingCheckpoint`, `selectEarlyStoppingCheckpoint_lt_of_exists`.

## Formalization notes

None in this module (Section 4.2 line 403 contains a minor prose typo writing `ConvT_{4,1,0}`
when describing the stride-2 doubling layers `ConvT_{4,2,1}` of Eq. (16); `ScftGenerator`
formalizes Eq. (16) directly).
-/

public section

namespace Papers.arxiv_2212_10478

open MeasureTheory PaperLib

/-! ### Multi-Channel Transposed/Strided Convolutions and `ScftGenerator` / `ScftDiscriminator` -/

section Architectures

/-- Spatial output dimension `(hIn - 1) * stride + kSize - 2 * pad` of a 2D transposed
convolution `ConvT_{kSize, stride, pad}`, guarded by `1 ≤ hIn`, `0 < stride`, and
`2 * pad ≤ (hIn - 1) * stride + kSize`. -/
def convTranspose2dOutSize (hIn kSize stride pad : ℕ) (_hh : 1 ≤ hIn) (_hs : 0 < stride)
    (_hp : 2 * pad ≤ (hIn - 1) * stride + kSize) : ℕ :=
  (hIn - 1) * stride + kSize - 2 * pad

/-- Exact guarded spatial progressions `1 → 4 → 8 → 16 → 32 → 32` for `G` (Eq. (16)) and
`32 → 32 → 16 → 8 → 4 → 1` for `D` (Eq. (17), using canonical `NeuralNetwork.convOutSize`). -/
theorem scftgan_layer_outSizes :
    convTranspose2dOutSize 1 4 1 0 (by decide) (by decide) (by decide) = 4 ∧
    convTranspose2dOutSize 4 4 2 1 (by decide) (by decide) (by decide) = 8 ∧
    convTranspose2dOutSize 8 4 2 1 (by decide) (by decide) (by decide) = 16 ∧
    convTranspose2dOutSize 16 4 2 1 (by decide) (by decide) (by decide) = 32 ∧
    convTranspose2dOutSize 32 5 1 2 (by decide) (by decide) (by decide) = 32 ∧
    NeuralNetwork.convOutSize 32 1 3 1 = 32 ∧
    NeuralNetwork.convOutSize 32 1 4 2 = 16 ∧
    NeuralNetwork.convOutSize 16 1 4 2 = 8 ∧
    NeuralNetwork.convOutSize 8 1 4 2 = 4 ∧
    NeuralNetwork.convOutSize 4 0 4 1 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [NeuralNetwork.convOutSize_def]

/-- Append each parameter `y_j` (`j : Fin P`) as a spatially constant `H × W` channel to an
`inChannels`-channel feature map (`"concat with y"`, Section 4.2, line 403), using canonical
`NeuralNetwork.concatChannels2D` and `NeuralNetwork.constFeature2D`. -/
def concatParamChannels2D {inChannels P H W : ℕ}
    (X : FeatureMap2D inChannels H W) (y : Fin P → ℝ) : FeatureMap2D (inChannels + P) H W :=
  NeuralNetwork.concatChannels2D X (NeuralNetwork.constFeature2D H W y)

@[simp]
lemma concatParamChannels2D_left {inChannels P H W : ℕ}
    (X : FeatureMap2D inChannels H W) (y : Fin P → ℝ) (c : Fin inChannels) :
    concatParamChannels2D X y (Fin.castAdd P c) = X c :=
  NeuralNetwork.concatChannels2D_castAdd X (NeuralNetwork.constFeature2D H W y) c

@[simp]
lemma concatParamChannels2D_right {inChannels P H W : ℕ}
    (X : FeatureMap2D inChannels H W) (y : Fin P → ℝ) (j : Fin P) (r : Fin H) (col : Fin W) :
    concatParamChannels2D X y (Fin.natAdd inChannels j) r col = y j := by
  simp [concatParamChannels2D, NeuralNetwork.constFeature2D_apply]

/-- Apply canonical 2D batch normalization `NeuralNetwork.featureBatchNorm2D` to a channel-first
`FeatureMap2D C H W` via `NeuralNetwork.feature2DPixelEquiv`. -/
noncomputable def batchNormFeatureMap2D {C H W : ℕ}
    (bn : NeuralNetwork.BatchNorm2DParams C) (X : FeatureMap2D C H W) : FeatureMap2D C H W :=
  (NeuralNetwork.feature2DPixelEquiv C H W).symm
    (NeuralNetwork.featureBatchNorm2D bn (NeuralNetwork.feature2DPixelEquiv C H W X))

@[simp]
lemma batchNormFeatureMap2D_apply {C H W : ℕ}
    (bn : NeuralNetwork.BatchNorm2DParams C) (X : FeatureMap2D C H W)
    (c : Fin C) (r : Fin H) (col : Fin W) :
    batchNormFeatureMap2D bn X c r col =
      bn.scale c * ((X c r col - bn.mean c) / Real.sqrt (bn.var c + bn.eps)) + bn.shift c := by
  simp [batchNormFeatureMap2D, NeuralNetwork.featureBatchNorm2D_apply]

/-- Multi-channel 2D zero-padded transposed convolutional layer `ConvT_{kSize, stride, pad}`. -/
@[ext]
structure ConvTranspose2dLayer (inChannels outChannels kSize stride pad : ℕ) where
  /-- Transposed convolution kernel `W[cin, cout, u, v]`. -/
  weight : Fin inChannels → Fin outChannels → Fin kSize → Fin kSize → ℝ
  /-- Per-output-channel bias `b[cout]`. -/
  bias : Fin outChannels → ℝ

namespace ConvTranspose2dLayer

/-- Evaluate `ConvT_{kSize, stride, pad}` mapping an `inChannels × hIn × wIn` feature map to an
`outChannels × hOut × wOut` feature map. -/
def eval {inCh outCh kSize stride pad hIn wIn hOut wOut : ℕ}
    (L : ConvTranspose2dLayer inCh outCh kSize stride pad)
    (X : FeatureMap2D inCh hIn wIn) : FeatureMap2D outCh hOut wOut :=
  fun cout ↦ Matrix.of fun rOut cOut ↦
    L.bias cout +
      ∑ cin : Fin inCh, ∑ rIn : Fin hIn, ∑ cIn : Fin wIn, ∑ u : Fin kSize, ∑ v : Fin kSize,
        if rIn.1 * stride + u.1 = rOut.1 + pad ∧ cIn.1 * stride + v.1 = cOut.1 + pad then
          L.weight cin cout u v * X cin rIn cIn
        else 0

end ConvTranspose2dLayer

/-- **ScftGAN Generator `G` (, Eq. (16) & Appendix A.2 line 758)**:
maps `16`-dimensional latent noise `z` and `5` diblock parameters `y = (χN, l₁, l₂, θ, f)` to a
`32 × 32` monomer density field via 11 transposed convolutional layers with output channels
`(512, 256, 128, 64, 64, 64, 64, 64, 64, 64, 1)`, canonical `NeuralNetwork.BatchNorm2DParams`,
repeated parameter channel concatenation, `ReLU`, and final `Sigmoid` activation. -/
structure ScftGenerator where
  /-- Stage 1: `ConvT_{4,1,0}` (`16 + 5 = 21 → 512`, spatial `1 × 1 → 4 × 4`) + `Bnorm`. -/
  deconv1 : ConvTranspose2dLayer 21 512 4 1 0
  /-- Batch normalization after `deconv1`. -/
  bn1 : NeuralNetwork.BatchNorm2DParams 512
  /-- Stage 2: `ConvT_{4,2,1}` (`512 + 5 = 517 → 256`, spatial `4 × 4 → 8 × 8`) + `Bnorm`. -/
  deconv2 : ConvTranspose2dLayer 517 256 4 2 1
  /-- Batch normalization after `deconv2`. -/
  bn2 : NeuralNetwork.BatchNorm2DParams 256
  /-- Stage 3: `ConvT_{4,2,1}` (`256 → 128`, spatial `8 × 8 → 16 × 16`) + `Bnorm`. -/
  deconv3 : ConvTranspose2dLayer 256 128 4 2 1
  /-- Batch normalization after `deconv3`. -/
  bn3 : NeuralNetwork.BatchNorm2DParams 128
  /-- Stage 4: `ConvT_{4,2,1}` (`128 + 5 = 133 → 64`, spatial `16 × 16 → 32 × 32`) + `Bnorm`. -/
  deconv4 : ConvTranspose2dLayer 133 64 4 2 1
  /-- Batch normalization after `deconv4`. -/
  bn4 : NeuralNetwork.BatchNorm2DParams 64
  /-- Stage 5 (`ConvT_{5,1,2}` #1 after `concat y`): `64 + 5 = 69 → 64`, `32 × 32`. -/
  deconv5 : ConvTranspose2dLayer 69 64 5 1 2
  /-- Batch normalization after `deconv5`. -/
  bn5 : NeuralNetwork.BatchNorm2DParams 64
  /-- Stages 6–10 (`ConvT_{5,1,2}` #2–#6): five `64 → 64` layers on `32 × 32`. -/
  deconv6_10 : Fin 5 → ConvTranspose2dLayer 64 64 5 1 2
  /-- Batch normalizations for stages 6–10. -/
  bn6_10 : Fin 5 → NeuralNetwork.BatchNorm2DParams 64
  /-- Stage 11: final `ConvT_{5,1,2}` (`64 → 1`, `32 × 32`) before `Sigmoid`. -/
  deconv11 : ConvTranspose2dLayer 64 1 5 1 2

namespace ScftGenerator

/-- Zero-initialized `ScftGenerator` witnessing non-emptiness of the generator architecture
(with `eps = 1` so `√(var + eps) = 1 > 0`). -/
def zero : ScftGenerator where
  deconv1 := { weight := 0, bias := 0 }
  bn1 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv2 := { weight := 0, bias := 0 }
  bn2 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv3 := { weight := 0, bias := 0 }
  bn3 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv4 := { weight := 0, bias := 0 }
  bn4 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv5 := { weight := 0, bias := 0 }
  bn5 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv6_10 := fun _ ↦ { weight := 0, bias := 0 }
  bn6_10 := fun _ ↦ { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  deconv11 := { weight := 0, bias := 0 }

/-- Non-trivial unit-weight `ScftGenerator` witness (`unit ≠ zero`). -/
def unit : ScftGenerator where
  deconv1 := { weight := 1, bias := 0 }
  bn1 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv2 := { weight := 1, bias := 0 }
  bn2 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv3 := { weight := 1, bias := 0 }
  bn3 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv4 := { weight := 1, bias := 0 }
  bn4 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv5 := { weight := 1, bias := 0 }
  bn5 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv6_10 := fun _ ↦ { weight := 1, bias := 0 }
  bn6_10 := fun _ ↦ { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  deconv11 := { weight := 1, bias := 0 }

/-- `ScftGenerator.unit` is distinct from `ScftGenerator.zero`. -/
theorem unit_ne_zero : ScftGenerator.unit ≠ ScftGenerator.zero := by
  intro h
  have hs : ScftGenerator.unit.bn1.scale 0 = ScftGenerator.zero.bn1.scale 0 :=
    congrFun (congrArg (fun g : ScftGenerator ↦ g.bn1.scale) h) 0
  norm_num [unit, zero] at hs

/-- Evaluate the 11-layer ScftGAN generator `G(z | y)` producing a `32 × 32` density grid. -/
noncomputable def eval (G : ScftGenerator) (y : Fin 5 → ℝ) (z : Fin 16 → ℝ) : Grid2D 32 32 :=
  let zMap : FeatureMap2D 16 1 1 := fun c ↦ Matrix.of fun _ _ ↦ z c
  let h1 : FeatureMap2D 512 4 4 :=
    actFeatureMap2D NeuralNetwork.relu
      (batchNormFeatureMap2D G.bn1 (G.deconv1.eval (concatParamChannels2D zMap y)))
  let h2 : FeatureMap2D 256 8 8 :=
    actFeatureMap2D NeuralNetwork.relu
      (batchNormFeatureMap2D G.bn2 (G.deconv2.eval (concatParamChannels2D h1 y)))
  let h3 : FeatureMap2D 128 16 16 :=
    actFeatureMap2D NeuralNetwork.relu (batchNormFeatureMap2D G.bn3 (G.deconv3.eval h2))
  let h4 : FeatureMap2D 64 32 32 :=
    actFeatureMap2D NeuralNetwork.relu
      (batchNormFeatureMap2D G.bn4 (G.deconv4.eval (concatParamChannels2D h3 y)))
  let h5 : FeatureMap2D 64 32 32 :=
    actFeatureMap2D NeuralNetwork.relu
      (batchNormFeatureMap2D G.bn5 (G.deconv5.eval (concatParamChannels2D h4 y)))
  let h10 : FeatureMap2D 64 32 32 :=
    Fin.foldl 5
      (fun cur idx ↦ actFeatureMap2D NeuralNetwork.relu
        (batchNormFeatureMap2D (G.bn6_10 idx) ((G.deconv6_10 idx).eval cur)))
      h5
  let out : FeatureMap2D 1 32 32 := actFeatureMap2D Real.sigmoid (G.deconv11.eval h10)
  out 0

/-- Every generated monomer density entry `G.eval y z r c` lies strictly in `(0, 1)`. -/
theorem eval_mem_Ioo (G : ScftGenerator) (y : Fin 5 → ℝ) (z : Fin 16 → ℝ)
    (r c : Fin 32) :
    0 < G.eval y z r c ∧ G.eval y z r c < 1 := by
  dsimp only [eval]
  rw [actFeatureMap2D_apply]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

end ScftGenerator

/-- **ScftGAN Discriminator `D` (, Eq. (17) & Appendix A.2 line 758)**:
maps a `32 × 32` density field `ρ` and `5` parameters `y = (χN, l₁, l₂, θ, f)` to a probability
in `(0, 1)` via 5 canonical `NeuralNetwork.StridedConv2DLayer` layers with output channels
`(64, 128, 256, 512, 1)`, `SpecialActivation.leakyReluFn`, canonical
`NeuralNetwork.BatchNorm2DParams`, and `Real.sigmoid`. -/
structure ScftDiscriminator where
  /-- Negative-slope parameter `α` for `LeakyReLU`. -/
  leakySlope : ℝ
  /-- Layer 1: `Conv_{3,1,1}` (`1 + 5 = 6 → 64`, `32 × 32 → 32 × 32`). -/
  conv1 : NeuralNetwork.StridedConv2DLayer 6 64 32 32 3 3 1 1 1 1 32 32
  /-- Layer 2: `Conv_{4,2,1}` (`64 → 128`, `32 × 32 → 16 × 16`) + `Bnorm`. -/
  conv2 : NeuralNetwork.StridedConv2DLayer 64 128 32 32 4 4 1 1 2 2 16 16
  /-- Batch normalization after `conv2`. -/
  bn2 : NeuralNetwork.BatchNorm2DParams 128
  /-- Layer 3: `Conv_{4,2,1}` (`128 → 256`, `16 × 16 → 8 × 8`) + `Bnorm`. -/
  conv3 : NeuralNetwork.StridedConv2DLayer 128 256 16 16 4 4 1 1 2 2 8 8
  /-- Batch normalization after `conv3`. -/
  bn3 : NeuralNetwork.BatchNorm2DParams 256
  /-- Layer 4: `Conv_{4,2,1}` (`256 → 512`, `8 × 8 → 4 × 4`) + `Bnorm`. -/
  conv4 : NeuralNetwork.StridedConv2DLayer 256 512 8 8 4 4 1 1 2 2 4 4
  /-- Batch normalization after `conv4`. -/
  bn4 : NeuralNetwork.BatchNorm2DParams 512
  /-- Layer 5: `Conv_{4,1,0}` (`512 → 1`, `4 × 4 → 1 × 1`) before `Sigmoid`. -/
  conv5 : NeuralNetwork.StridedConv2DLayer 512 1 4 4 4 4 0 0 1 1 1 1

namespace ScftDiscriminator

/-- Zero-initialized `ScftDiscriminator` witnessing non-emptiness of the discriminator
(with `eps = 1` so `√(var + eps) = 1 > 0`). -/
def zero : ScftDiscriminator where
  leakySlope := 0
  conv1 := { weight := 0, bias := 0 }
  conv2 := { weight := 0, bias := 0 }
  bn2 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  conv3 := { weight := 0, bias := 0 }
  bn3 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  conv4 := { weight := 0, bias := 0 }
  bn4 := { mean := 0, var := 0, scale := 0, shift := 0, eps := 1 }
  conv5 := { weight := 0, bias := 0 }

/-- Non-trivial unit-weight `ScftDiscriminator` witness with `α = 0.2` (`unit ≠ zero`). -/
def unit : ScftDiscriminator where
  leakySlope := 0.2
  conv1 := { weight := 1, bias := 0 }
  conv2 := { weight := 1, bias := 0 }
  bn2 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  conv3 := { weight := 1, bias := 0 }
  bn3 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  conv4 := { weight := 1, bias := 0 }
  bn4 := { mean := 0, var := 0, scale := 1, shift := 0, eps := 1 }
  conv5 := { weight := 1, bias := 0 }

/-- `ScftDiscriminator.unit` is distinct from `ScftDiscriminator.zero`. -/
theorem unit_ne_zero : ScftDiscriminator.unit ≠ ScftDiscriminator.zero := by
  intro h
  have ha : ScftDiscriminator.unit.leakySlope = ScftDiscriminator.zero.leakySlope :=
    congrArg ScftDiscriminator.leakySlope h
  norm_num [unit, zero] at ha

/-- Evaluate `ScftDiscriminator` `D(ρ | y) ∈ (0, 1)` using canonical
`SpecialActivation.leakyReluFn`, `NeuralNetwork.StridedConv2DLayer.eval`, and
`NeuralNetwork.featureBatchNorm2D`. -/
noncomputable def eval (D : ScftDiscriminator) (y : Fin 5 → ℝ) (rho : Grid2D 32 32) : ℝ :=
  let x0 : FeatureMap2D 6 32 32 := concatParamChannels2D (fun _ : Fin 1 ↦ rho) y
  let h1 : FeatureMap2D 64 32 32 :=
    actFeatureMap2D (SpecialActivation.leakyReluFn D.leakySlope) (D.conv1.eval x0)
  let h2 : FeatureMap2D 128 16 16 :=
    actFeatureMap2D (SpecialActivation.leakyReluFn D.leakySlope)
      (batchNormFeatureMap2D D.bn2 (D.conv2.eval h1))
  let h3 : FeatureMap2D 256 8 8 :=
    actFeatureMap2D (SpecialActivation.leakyReluFn D.leakySlope)
      (batchNormFeatureMap2D D.bn3 (D.conv3.eval h2))
  let h4 : FeatureMap2D 512 4 4 :=
    actFeatureMap2D (SpecialActivation.leakyReluFn D.leakySlope)
      (batchNormFeatureMap2D D.bn4 (D.conv4.eval h3))
  let out : FeatureMap2D 1 1 1 := actFeatureMap2D Real.sigmoid (D.conv5.eval h4)
  out 0 0 0

/-- Every `ScftDiscriminator` score `D.eval y rho` lies strictly in `(0, 1)` (Section 4.2,
line 411). -/
theorem eval_mem_Ioo (D : ScftDiscriminator) (y : Fin 5 → ℝ) (rho : Grid2D 32 32) :
    0 < D.eval y rho ∧ D.eval y rho < 1 := by
  dsimp only [eval]
  rw [actFeatureMap2D_apply]
  exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

end ScftDiscriminator

end Architectures

/-! ### Measure-Theoretic Vanilla GAN (Eq. (14)) and ScftGAN (Eq. (15)) Objectives -/

section DistributionalGAN

/-- Pointwise binary cross-entropy integrand `a log d + b log (1 - d)`. -/
noncomputable def ganPointwiseIntegrand (a b d : ℝ) : ℝ :=
  a * Real.log d + b * Real.log (1 - d)

lemma ganPointwiseIntegrand_def (a b d : ℝ) :
    ganPointwiseIntegrand a b d = a * Real.log d + b * Real.log (1 - d) := by
  rfl

/-- **Optimal discriminator pointwise inequality (Goodfellow et al. 2014)**:
for `a, b ≥ 0` with `0 < a + b` and any `d ∈ (0, 1)`,
`a log d + b log (1 - d) ≤ a log (a / (a + b)) + b log (b / (a + b))`. -/
theorem ganPointwiseIntegrand_le_optimal {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hd0 : 0 < d) (hd1 : d < 1) :
    ganPointwiseIntegrand a b d ≤ ganPointwiseIntegrand a b (a / (a + b)) := by
  rcases eq_or_lt_of_le ha with rfl | haPos
  · have hbPos : 0 < b := by linarith
    have hdiv : (0 : ℝ) / (0 + b) = 0 := by simp
    rw [hdiv]
    simp only [ganPointwiseIntegrand_def, zero_mul, zero_add, sub_zero, Real.log_one, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hbPos.le (Real.log_nonpos (by linarith) (by linarith))
  · rcases eq_or_lt_of_le hb with rfl | hbPos
    · have hdiv : a / (a + 0) = 1 := by
        rw [add_zero]
        exact div_self (ne_of_gt haPos)
      rw [hdiv]
      simp only [ganPointwiseIntegrand_def, zero_mul, add_zero, Real.log_one, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos haPos.le (Real.log_nonpos hd0.le hd1.le)
    · have hdStarPos : 0 < a / (a + b) := div_pos haPos hab
      have h1SubStar : 1 - a / (a + b) = b / (a + b) := by
        field_simp [ne_of_gt hab]
        ring
      have hdStar1Pos : 0 < 1 - a / (a + b) := by
        rw [h1SubStar]
        exact div_pos hbPos hab
      have h1dPos : 0 < 1 - d := sub_pos.mpr hd1
      have hlog1 : Real.log d - Real.log (a / (a + b)) ≤ d / (a / (a + b)) - 1 := by
        rw [← Real.log_div (ne_of_gt hd0) (ne_of_gt hdStarPos)]
        exact Real.log_le_sub_one_of_pos (div_pos hd0 hdStarPos)
      have hlog2 : Real.log (1 - d) - Real.log (1 - a / (a + b)) ≤
          (1 - d) / (1 - a / (a + b)) - 1 := by
        rw [← Real.log_div (ne_of_gt h1dPos) (ne_of_gt hdStar1Pos)]
        exact Real.log_le_sub_one_of_pos (div_pos h1dPos hdStar1Pos)
      have hlin : a * (d / (a / (a + b)) - 1) + b * ((1 - d) / (1 - a / (a + b)) - 1) = 0 := by
        rw [h1SubStar]
        field_simp [ne_of_gt haPos, ne_of_gt hbPos, ne_of_gt hab]
        ring
      simp only [ganPointwiseIntegrand_def]
      have hmul := add_le_add (mul_le_mul_of_nonneg_left hlog1 haPos.le)
        (mul_le_mul_of_nonneg_left hlog2 hbPos.le)
      linarith

/-- **Measure-theoretic Vanilla GAN value function `V(D, G)` (Eq. (14), ,
line 350)**: `E_{x ~ μData}[log D(x)] + E_{z ~ μNoise}[log (1 - D(G(z)))]`. -/
noncomputable def vanillaGanValue {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μData : Measure X) (μNoise : Measure Z) (D : X → ℝ) (G : Z → X) : ℝ :=
  (∫ x, Real.log (D x) ∂μData) + ∫ z, Real.log (1 - D (G z)) ∂μNoise

/-- **Bayes-optimal Vanilla GAN value bound (Eq. (14), )**:
when `μData = ν.withDensity (ENNReal.ofReal ∘ pData)` and the generator pushforward `μNoise.map G`
equals `ν.withDensity (ENNReal.ofReal ∘ pGen)` with respect to a reference measure `ν`,
`vanillaGanValue μData μNoise D G` is bounded above by the Bayes-optimal discriminator
`D*(x) = pData(x) / (pData(x) + pGen(x))` for every `D : X → (0, 1)`. -/
theorem vanillaGanValue_le_optimal {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) (μNoise : Measure Z) (pData pGen D : X → ℝ) (G : Z → X)
    (hpDataMeas : AEMeasurable pData ν) (hpGenMeas : AEMeasurable pGen ν)
    (hpData : ∀ x, 0 ≤ pData x) (hpGen : ∀ x, 0 ≤ pGen x)
    (hSumPos : ∀ x, 0 < pData x + pGen x)
    (hD0 : ∀ x, 0 < D x) (hD1 : ∀ x, D x < 1)
    (hGMeas : AEMeasurable G μNoise)
    (hPush : Measure.map G μNoise = ν.withDensity (fun x ↦ ENNReal.ofReal (pGen x)))
    (hLogAEStronglyMeas : AEStronglyMeasurable (fun x ↦ Real.log (1 - D x)) (Measure.map G μNoise))
    (hInt1 : Integrable (fun x ↦ pData x * Real.log (D x)) ν)
    (hInt2 : Integrable (fun x ↦ pGen x * Real.log (1 - D x)) ν)
    (hIntOpt : Integrable
      (fun x ↦ ganPointwiseIntegrand (pData x) (pGen x) (pData x / (pData x + pGen x))) ν) :
    vanillaGanValue (ν.withDensity (fun x ↦ ENNReal.ofReal (pData x))) μNoise D G ≤
      ∫ x, ganPointwiseIntegrand (pData x) (pGen x) (pData x / (pData x + pGen x)) ∂ν := by
  have hterm1 :
      (∫ x, Real.log (D x) ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (pData x)))) =
        ∫ x, pData x * Real.log (D x) ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hpDataMeas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpData x), smul_eq_mul]
  have hterm2 :
      (∫ z, Real.log (1 - D (G z)) ∂μNoise) = ∫ x, pGen x * Real.log (1 - D x) ∂ν := by
    rw [← integral_map hGMeas hLogAEStronglyMeas, hPush,
      integral_withDensity_eq_integral_toReal_smul₀ hpGenMeas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpGen x), smul_eq_mul]
  have hval :
      vanillaGanValue (ν.withDensity (fun x ↦ ENNReal.ofReal (pData x))) μNoise D G =
        ∫ x, ganPointwiseIntegrand (pData x) (pGen x) (D x) ∂ν := by
    rw [vanillaGanValue, hterm1, hterm2, ← integral_add hInt1 hInt2]
    rfl
  rw [hval]
  refine integral_mono (hInt1.add hInt2) hIntOpt fun x ↦ ?_
  exact ganPointwiseIntegrand_le_optimal (hpData x) (hpGen x) (hSumPos x) (hD0 x) (hD1 x)

/-- At `pGen = pData` on a probability density (`∫ pData ∂ν = 1`), the Bayes-optimal Vanilla GAN
discriminator is `D* = 1 / 2` with integrated value `-2 log 2`. -/
theorem vanillaGanValue_equilibrium {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (pData : X → ℝ) (hpPos : ∀ x, 0 < pData x)
    (hProb : ∫ x, pData x ∂ν = 1) :
    (∀ x, pData x / (pData x + pData x) = 1 / 2) ∧
      (∫ x, ganPointwiseIntegrand (pData x) (pData x) (1 / 2) ∂ν) = -(2 * Real.log 2) := by
  have hhalf : ∀ x, pData x / (pData x + pData x) = 1 / 2 := fun x ↦ by
    field_simp [ne_of_gt (hpPos x)]
    ring
  refine ⟨hhalf, ?_⟩
  have hrew : (fun x ↦ ganPointwiseIntegrand (pData x) (pData x) (1 / 2)) =
      fun x ↦ (-(2 * Real.log 2)) * pData x := by
    ext x
    rw [ganPointwiseIntegrand_def]
    have h1 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    have h2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  rw [hrew, integral_const_mul, hProb, mul_one]

/-- Parameter tuple `(χN, a₁, a₂, hArea, f)` for conditional ScftGAN training (Section 4.2). -/
structure ScftConditionParams where
  /-- Segregation strength `χN`. -/
  chiN : ℝ
  /-- First cell vector `a₁ ∈ ℝ²`. -/
  a₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second cell vector `a₂ ∈ ℝ²`. -/
  a₂ : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy of the cell parallelogram `0 < |a₁ × a₂|`. -/
  hArea : 0 < cellArea2D a₁ a₂
  /-- Component-A volume fraction `f`. -/
  f : ℝ

namespace ScftConditionParams

/-- Invariant 5-tuple `(χN, l₁, l₂, θ, f)` passed to `ScftGenerator` and `ScftDiscriminator`. -/
noncomputable def toVec5 (y : ScftConditionParams) : Fin 5 → ℝ :=
  ![y.chiN, cellLength1 y.a₁, cellLength2 y.a₂, cellAngle y.a₁ y.a₂, y.f]

end ScftConditionParams

/-- **Measure-theoretic ScftGAN value function `V(D, G)` (Section 4.2, Eq. (15),
, lines 380–382)**:
`2 E_{(ρ,y) ~ μData}[log D(ρ | y)] + E_{(y,z) ~ μGen}[log (1 - D(G(z|y) | y))]`
`+ E_{(ρ,y') ~ μShuf}[log (1 - D(ρ | y'))]`
`+ λ E_{(y,z) ~ μGen}[(H(y) - H̃(y, G(z|y)))²]`,
coupled directly to `surrogateHamiltonian net`, `ScftGenerator.eval`, and `ScftDiscriminator.eval`
on `32 × 32` density grids. -/
noncomputable def scftGanValue {ΩData ΩGen ΩShuf : Type*}
    [MeasurableSpace ΩData] [MeasurableSpace ΩGen] [MeasurableSpace ΩShuf]
    (μData : Measure ΩData) (μGen : Measure ΩGen) (μShuf : Measure ΩShuf)
    (realSample : ΩData → Grid2D 32 32 × ScftConditionParams)
    (genInput : ΩGen → ScftConditionParams × (Fin 16 → ℝ))
    (shufSample : ΩShuf → Grid2D 32 32 × ScftConditionParams)
    (net : ScftHamiltonianCNN) (hTrue : ScftConditionParams → ℝ) (lam : ℝ)
    (D : ScftDiscriminator) (G : ScftGenerator) : ℝ :=
  2 * (∫ ω, Real.log (D.eval (realSample ω).2.toVec5 (realSample ω).1) ∂μData) +
    (∫ ω, Real.log (1 - D.eval (genInput ω).1.toVec5
      (G.eval (genInput ω).1.toVec5 (genInput ω).2)) ∂μGen) +
    (∫ ω, Real.log (1 - D.eval (shufSample ω).2.toVec5 (shufSample ω).1) ∂μShuf) +
    lam * ∫ ω,
      (hTrue (genInput ω).1 -
        surrogateHamiltonian net (genInput ω).1.chiN (genInput ω).1.a₁ (genInput ω).1.a₂
          (genInput ω).1.hArea (genInput ω).1.f
          (G.eval (genInput ω).1.toVec5 (genInput ω).2)) ^ 2 ∂μGen

/-- **Bayes-optimal conditional discriminator bound for `scftGanValue` (Section 4.2, Eq. (15))**:
under pushforward joint densities `pData`, `pGen`, and `pShuf` on `Grid2D 32 32 × (Fin 5 → ℝ)`
with respect to a reference measure `ν`, any `D : ScftDiscriminator` satisfies
`0 < D.eval y ρ < 1` (`ScftDiscriminator.eval_mem_Ioo`) and therefore achieves `scftGanValue` at
most that of the Bayes-optimal conditional discriminator
`D*(ρ | y) = 2 pData(ρ, y) / (2 pData(ρ, y) + pGen(ρ, y) + pShuf(ρ, y))` plus the
`D`-independent `λ` Hamiltonian penalty term. -/
theorem scftGanValue_le_optimal {ΩData ΩGen ΩShuf : Type*}
    [MeasurableSpace ΩData] [MeasurableSpace ΩGen] [MeasurableSpace ΩShuf]
    (ν : Measure (Grid2D 32 32 × (Fin 5 → ℝ)))
    (μData : Measure ΩData) (μGen : Measure ΩGen) (μShuf : Measure ΩShuf)
    (realSample : ΩData → Grid2D 32 32 × ScftConditionParams)
    (genInput : ΩGen → ScftConditionParams × (Fin 16 → ℝ))
    (shufSample : ΩShuf → Grid2D 32 32 × ScftConditionParams)
    (net : ScftHamiltonianCNN) (hTrue : ScftConditionParams → ℝ) (lam : ℝ)
    (D : ScftDiscriminator) (G : ScftGenerator)
    (pData pGen pShuf : Grid2D 32 32 × (Fin 5 → ℝ) → ℝ)
    (hpDataMeas : AEMeasurable pData ν) (hpGenMeas : AEMeasurable pGen ν)
    (hpShufMeas : AEMeasurable pShuf ν)
    (hpData : ∀ u, 0 ≤ pData u) (hpGen : ∀ u, 0 ≤ pGen u) (hpShuf : ∀ u, 0 ≤ pShuf u)
    (hPos : ∀ u, 0 < 2 * pData u + (pGen u + pShuf u))
    (hDataMap : Measure.map (fun ω ↦ ((realSample ω).1, (realSample ω).2.toVec5)) μData =
      ν.withDensity (fun u ↦ ENNReal.ofReal (pData u)))
    (hGenMap : Measure.map
      (fun ω ↦ (G.eval (genInput ω).1.toVec5 (genInput ω).2, (genInput ω).1.toVec5)) μGen =
      ν.withDensity (fun u ↦ ENNReal.ofReal (pGen u)))
    (hShufMap : Measure.map (fun ω ↦ ((shufSample ω).1, (shufSample ω).2.toVec5)) μShuf =
      ν.withDensity (fun u ↦ ENNReal.ofReal (pShuf u)))
    (hMeas1 : AEMeasurable (fun ω ↦ ((realSample ω).1, (realSample ω).2.toVec5)) μData)
    (hMeas2 : AEMeasurable
      (fun ω ↦ (G.eval (genInput ω).1.toVec5 (genInput ω).2, (genInput ω).1.toVec5)) μGen)
    (hMeas3 : AEMeasurable (fun ω ↦ ((shufSample ω).1, (shufSample ω).2.toVec5)) μShuf)
    (hLog1 : AEStronglyMeasurable (fun u : Grid2D 32 32 × (Fin 5 → ℝ) ↦ Real.log (D.eval u.2 u.1))
      (Measure.map (fun ω ↦ ((realSample ω).1, (realSample ω).2.toVec5)) μData))
    (hLog2 : AEStronglyMeasurable
      (fun u : Grid2D 32 32 × (Fin 5 → ℝ) ↦ Real.log (1 - D.eval u.2 u.1))
      (Measure.map
        (fun ω ↦ (G.eval (genInput ω).1.toVec5 (genInput ω).2, (genInput ω).1.toVec5)) μGen))
    (hLog3 : AEStronglyMeasurable
      (fun u : Grid2D 32 32 × (Fin 5 → ℝ) ↦ Real.log (1 - D.eval u.2 u.1))
      (Measure.map (fun ω ↦ ((shufSample ω).1, (shufSample ω).2.toVec5)) μShuf))
    (hInt1 : Integrable (fun u ↦ (2 * pData u) * Real.log (D.eval u.2 u.1)) ν)
    (hInt2 : Integrable (fun u ↦ pGen u * Real.log (1 - D.eval u.2 u.1)) ν)
    (hInt3 : Integrable (fun u ↦ pShuf u * Real.log (1 - D.eval u.2 u.1)) ν)
    (hIntOpt : Integrable
      (fun u ↦ ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u)
        ((2 * pData u) / (2 * pData u + (pGen u + pShuf u)))) ν) :
    scftGanValue μData μGen μShuf realSample genInput shufSample net hTrue lam D G ≤
      (∫ u, ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u)
        ((2 * pData u) / (2 * pData u + (pGen u + pShuf u))) ∂ν) +
      lam * ∫ ω,
        (hTrue (genInput ω).1 -
          surrogateHamiltonian net (genInput ω).1.chiN (genInput ω).1.a₁ (genInput ω).1.a₂
            (genInput ω).1.hArea (genInput ω).1.f
            (G.eval (genInput ω).1.toVec5 (genInput ω).2)) ^ 2 ∂μGen := by
  have h1 : 2 * (∫ ω, Real.log (D.eval (realSample ω).2.toVec5 (realSample ω).1) ∂μData) =
      ∫ u, (2 * pData u) * Real.log (D.eval u.2 u.1) ∂ν := by
    rw [← integral_map hMeas1 hLog1, hDataMap,
      integral_withDensity_eq_integral_toReal_smul₀ hpDataMeas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpData u), smul_eq_mul]
    ring
  have h2 :
      (∫ ω, Real.log (1 - D.eval (genInput ω).1.toVec5
        (G.eval (genInput ω).1.toVec5 (genInput ω).2)) ∂μGen) =
      ∫ u, pGen u * Real.log (1 - D.eval u.2 u.1) ∂ν := by
    rw [← integral_map hMeas2 hLog2, hGenMap,
      integral_withDensity_eq_integral_toReal_smul₀ hpGenMeas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpGen u), smul_eq_mul]
  have h3 : (∫ ω, Real.log (1 - D.eval (shufSample ω).2.toVec5 (shufSample ω).1) ∂μShuf) =
      ∫ u, pShuf u * Real.log (1 - D.eval u.2 u.1) ∂ν := by
    rw [← integral_map hMeas3 hLog3, hShufMap,
      integral_withDensity_eq_integral_toReal_smul₀ hpShufMeas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hpShuf u), smul_eq_mul]
  have hadvEq :
      2 * (∫ ω, Real.log (D.eval (realSample ω).2.toVec5 (realSample ω).1) ∂μData) +
        (∫ ω, Real.log (1 - D.eval (genInput ω).1.toVec5
          (G.eval (genInput ω).1.toVec5 (genInput ω).2)) ∂μGen) +
        (∫ ω, Real.log (1 - D.eval (shufSample ω).2.toVec5 (shufSample ω).1) ∂μShuf) =
      ∫ u, ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u) (D.eval u.2 u.1) ∂ν := by
    rw [h1, h2, h3, ← integral_add hInt1 hInt2]
    have h12 : Integrable
        (fun u ↦ 2 * pData u * Real.log (D.eval u.2 u.1) +
          pGen u * Real.log (1 - D.eval u.2 u.1)) ν :=
      hInt1.add hInt2
    rw [← integral_add h12 hInt3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [ganPointwiseIntegrand_def]
    ring
  have hIntAdv :
      Integrable (fun u ↦ ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u)
        (D.eval u.2 u.1)) ν := by
    refine ((hInt1.add hInt2).add hInt3).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    change (2 * pData u * Real.log (D.eval u.2 u.1) +
        pGen u * Real.log (1 - D.eval u.2 u.1)) +
        pShuf u * Real.log (1 - D.eval u.2 u.1) =
      ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u) (D.eval u.2 u.1)
    simp only [ganPointwiseIntegrand_def]
    ring
  have hadvLe :
      (∫ u, ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u) (D.eval u.2 u.1) ∂ν) ≤
      ∫ u, ganPointwiseIntegrand (2 * pData u) (pGen u + pShuf u)
        ((2 * pData u) / (2 * pData u + (pGen u + pShuf u))) ∂ν := by
    refine integral_mono hIntAdv hIntOpt fun u ↦ ?_
    obtain ⟨hD0, hD1⟩ := D.eval_mem_Ioo u.2 u.1
    exact ganPointwiseIntegrand_le_optimal
      (mul_nonneg (by norm_num) (hpData u))
      (add_nonneg (hpGen u) (hpShuf u))
      (hPos u) hD0 hD1
  rw [scftGanValue, hadvEq]
  exact add_le_add hadvLe le_rfl

end DistributionalGAN

/-! ### Algorithm 1, GD Fine-Tuning Eq. (18), and Appendix A.1 Early Stopping -/

section AlgorithmOne

/-- Concrete surrogate Hamiltonian coordinate gradient `∇_ρ H̃(x*, ρ)` on an `H × W` grid
(connecting `gradGrid2D` directly to `surrogateHamiltonian net`). -/
noncomputable def surrogateGradGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) : Grid2D H W :=
  gradGrid2D (surrogateHamiltonian net chiN a₁ a₂ hArea f) rho

lemma surrogateGradGrid2D_def {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) :
    surrogateGradGrid2D net chiN a₁ a₂ hArea f rho =
      gradGrid2D (surrogateHamiltonian net chiN a₁ a₂ hArea f) rho := by
  rfl

/-- **Automatic shift equivariance of `∇_ρ H̃`** (proved from `surrogateHamiltonian_shift_invariant`
and `gradGrid2D_shiftGrid2D` with zero callback hypotheses). -/
theorem surrogateGradGrid2D_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    surrogateGradGrid2D net chiN a₁ a₂ hArea f (shiftGrid2D s rho) =
      shiftGrid2D s (surrogateGradGrid2D net chiN a₁ a₂ hArea f rho) :=
  gradGrid2D_shiftGrid2D (surrogateHamiltonian net chiN a₁ a₂ hArea f) s
    (surrogateHamiltonian_shift_invariant net chiN a₁ a₂ hArea f s) rho

/-- **Translation invariance of the Algorithm 1 selection criterion**: the Frobenius gradient norm
`‖∇_ρ H̃(x*, 𝒯_s ρ)‖_F` is strictly invariant under periodic spatial translations `𝒯_s`. -/
theorem surrogateGradNorm_shift_invariant {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    Matrix.matrixFrobNorm (surrogateGradGrid2D net chiN a₁ a₂ hArea f (shiftGrid2D s rho)) =
      Matrix.matrixFrobNorm (surrogateGradGrid2D net chiN a₁ a₂ hArea f rho) := by
  rw [surrogateGradGrid2D_shiftGrid2D, frobeniusNorm_shiftGrid2D]

/-- Gradient-descent density fine-tuning step `ρ^{n+1} = ρ^n - ε ∇_ρ H̃(x*, ρ^n)`
(Section 4.3, Eq. (18), , line 430). -/
noncomputable def densityGradientDescentStep {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f eps : ℝ) (rho : Grid2D H W) : Grid2D H W :=
  rho - eps • surrogateGradGrid2D net chiN a₁ a₂ hArea f rho

/-- Critical points `∇_ρ H̃(x*, ρ) = 0` are fixed points of `densityGradientDescentStep`. -/
theorem densityGradientDescentStep_fixed_of_critical {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f eps : ℝ) {rho : Grid2D H W}
    (hcrit : surrogateGradGrid2D net chiN a₁ a₂ hArea f rho = 0) :
    densityGradientDescentStep net chiN a₁ a₂ hArea f eps rho = rho := by
  simp [densityGradientDescentStep, hcrit]

/-- Gradient-descent fine-tuning on `H̃` commutes with periodic spatial translations `𝒯_s`
(with zero callback hypotheses). -/
theorem densityGradientDescentStep_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f eps : ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    densityGradientDescentStep net chiN a₁ a₂ hArea f eps (shiftGrid2D s rho) =
      shiftGrid2D s (densityGradientDescentStep net chiN a₁ a₂ hArea f eps rho) := by
  ext r c
  simp only [densityGradientDescentStep, surrogateGradGrid2D_shiftGrid2D, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, shiftGrid2D_apply]

/-- Index `i* ∈ argmin_{i : Fin N} ‖∇_ρ H̃(x*, G(z_i | y*))‖_F` selecting the generated density
candidate with minimal surrogate Hamiltonian gradient Frobenius norm (Algorithm 1 Step 4,
, lines 470–473). -/
noncomputable def selectMinGradIdx {N : ℕ} [NeZero N]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (y : ScftConditionParams)
    (noises : Fin N → Fin 16 → ℝ) : Fin N :=
  (Finset.exists_min_image Finset.univ
    (fun i : Fin N ↦
      Matrix.matrixFrobNorm
        (surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f (G.eval y.toVec5 (noises i))))
    Finset.univ_nonempty).choose

/-- **Algorithm 1 Step 4**: selected `ScftGenerator` density field
`ρ^ML = argmin_{ρ_i = G(y*, n_i)} ‖∇_ρ H̃(y*, ρ_i)‖_F`. -/
noncomputable def selectMinGradDensity {N : ℕ} [NeZero N]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (y : ScftConditionParams)
    (noises : Fin N → Fin 16 → ℝ) : Grid2D 32 32 :=
  G.eval y.toVec5 (noises (selectMinGradIdx net G y noises))

/-- **Algorithm 1 Step 5**: end-to-end ML Hamiltonian prediction
`H^ML = H̃(y*, ρ^ML)` evaluated at the selected generator candidate `ρ^ML`. -/
noncomputable def predictHamiltonianML {N : ℕ} [NeZero N]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (y : ScftConditionParams)
    (noises : Fin N → Fin 16 → ℝ) : ℝ :=
  surrogateHamiltonian net y.chiN y.a₁ y.a₂ y.hArea y.f (selectMinGradDensity net G y noises)

/-- **Algorithm 1 selection optimality and `(0, 1)` pixel bounds**: `ρ^ML` has pixel values
strictly in `(0, 1)`, achieves Frobenius gradient norm `≤ ‖∇_ρ H̃(y*, G(y*, n_i))‖_F` for every
sampled noise `n_i`, and evaluates `predictHamiltonianML` at a critical point whenever any sampled
noise produces a critical point. -/
theorem selectMinGradDensity_properties {N : ℕ} [NeZero N]
    (net : ScftHamiltonianCNN) (G : ScftGenerator) (y : ScftConditionParams)
    (noises : Fin N → Fin 16 → ℝ) :
    (∀ r c : Fin 32, 0 < selectMinGradDensity net G y noises r c ∧
      selectMinGradDensity net G y noises r c < 1) ∧
    (∀ i : Fin N,
      Matrix.matrixFrobNorm
        (surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f
          (selectMinGradDensity net G y noises)) ≤
      Matrix.matrixFrobNorm
        (surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f
          (G.eval y.toVec5 (noises i)))) ∧
    ((∃ i : Fin N,
        surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f
          (G.eval y.toVec5 (noises i)) = 0) →
      surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f
        (selectMinGradDensity net G y noises) = 0 ∧
      predictHamiltonianML net G y noises =
        surrogateHamiltonian net y.chiN y.a₁ y.a₂ y.hArea y.f
          (selectMinGradDensity net G y noises)) := by
  refine ⟨fun r c ↦ G.eval_mem_Ioo y.toVec5 _ r c, fun i ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hspec := (Finset.exists_min_image Finset.univ
      (fun j : Fin N ↦
        Matrix.matrixFrobNorm
          (surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f (G.eval y.toVec5 (noises j))))
      Finset.univ_nonempty).choose_spec
    exact hspec.2 i (Finset.mem_univ i)
  · have hspec := (Finset.exists_min_image Finset.univ
      (fun j : Fin N ↦
        Matrix.matrixFrobNorm
          (surrogateGradGrid2D net y.chiN y.a₁ y.a₂ y.hArea y.f (G.eval y.toVec5 (noises j))))
      Finset.univ_nonempty).choose_spec
    have hle := hspec.2 i (Finset.mem_univ i)
    rw [hi, Matrix.matrixFrobNorm_zero] at hle
    have h0 := le_antisymm hle (Matrix.matrixFrobNorm_nonneg _)
    exact ⟨Matrix.matrixFrobNorm_eq_zero_iff.mp h0, rfl⟩

/-- Validation-set mean squared Hamiltonian discrepancy (Appendix A.1, Eq. (A.1), line 724):
`(1 / N_V) ∑_{i=1}^{N_V} (H̃(y_i, G(z_i | y_i)) - H_i)²`, guarded by `[NeZero N_V]`. -/
noncomputable def validationHamiltonianMSE {N_V : ℕ} [NeZero N_V]
    (net : ScftHamiltonianCNN) (G : ScftGenerator)
    (valData : Fin N_V → ScftConditionParams × (Fin 16 → ℝ) × ℝ) : ℝ :=
  (1 / posDenom N_V) * ∑ i : Fin N_V,
    (surrogateHamiltonian net (valData i).1.chiN (valData i).1.a₁ (valData i).1.a₂
        (valData i).1.hArea (valData i).1.f
        (G.eval (valData i).1.toVec5 (valData i).2.1) -
      (valData i).2.2) ^ 2

/-- Select the generator checkpoint `G_{e*}` among `K ≥ 1` sampled epochs minimizing
`validationHamiltonianMSE` (Appendix A.1, Eq. (A.1), lines 722–726). -/
noncomputable def selectEarlyStoppingCheckpoint {K N_V : ℕ} [NeZero K] [NeZero N_V]
    (net : ScftHamiltonianCNN) (checkpoints : Fin K → ScftGenerator)
    (valData : Fin N_V → ScftConditionParams × (Fin 16 → ℝ) × ℝ) : ScftGenerator :=
  checkpoints
    (Finset.exists_min_image Finset.univ
      (fun k : Fin K ↦ validationHamiltonianMSE net (checkpoints k) valData)
      Finset.univ_nonempty).choose

/-- **Appendix A.1 early-stopping guarantee (Eq. (A.1), line 724)**: `validationHamiltonianMSE`
is nonnegative, and if any sampled epoch `k` achieves validation MSE `< eps`, the selected
checkpoint `selectEarlyStoppingCheckpoint` satisfies `validationHamiltonianMSE < eps`. -/
theorem selectEarlyStoppingCheckpoint_lt_of_exists {K N_V : ℕ} [NeZero K] [NeZero N_V]
    (net : ScftHamiltonianCNN) (checkpoints : Fin K → ScftGenerator)
    (valData : Fin N_V → ScftConditionParams × (Fin 16 → ℝ) × ℝ) (eps : ℝ)
    (hex : ∃ k : Fin K, validationHamiltonianMSE net (checkpoints k) valData < eps) :
    0 ≤ validationHamiltonianMSE net
          (selectEarlyStoppingCheckpoint net checkpoints valData) valData ∧
      validationHamiltonianMSE net
        (selectEarlyStoppingCheckpoint net checkpoints valData) valData < eps := by
  have hnonneg :
      0 ≤ validationHamiltonianMSE net
        (selectEarlyStoppingCheckpoint net checkpoints valData) valData := by
    simp only [validationHamiltonianMSE, posDenom_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rcases hex with ⟨k, hk⟩
  have hspec := (Finset.exists_min_image Finset.univ
    (fun j : Fin K ↦ validationHamiltonianMSE net (checkpoints j) valData)
    Finset.univ_nonempty).choose_spec
  exact ⟨hnonneg, lt_of_le_of_lt (hspec.2 k (Finset.mem_univ k)) hk⟩

end AlgorithmOne

end Papers.arxiv_2212_10478
