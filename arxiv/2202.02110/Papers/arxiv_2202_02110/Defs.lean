module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2202_02110.GaussianFunctions

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Notation

/-!
# System Model, Kernels, Codes, and Power Constraints for the HB-GBC

This module defines the canonical channel kernels, finite-blocklength heterogeneous-blocklength
Gaussian broadcast channel (HB-GBC) codes, power-constrained input sets (`spcSet`, `ipcSet`),
shell and composite shell codeword sets (`shellSet`, `compositeShellSet`), error probabilities,
and achievable rate/message-size regions from Section 2 and Section 4.1 of Marcel Mross,
Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian Broadcast
Channels with Heterogeneous Blocklength Constraints* (`arXiv:2202.02110v2`).

## Main declarations

- **Product & HB-GBC kernels**: `kernelPi`, `kernelPi_apply`, `kernelPi_map_eval`,
  `kernelPi_congr`, `kernelPi_map_comp`, `awgnSingleKernel`, `hbgbcSingleKernel`,
  `hbChannelKernel`, `hbChannelKernel_map_fst`, `hbChannelKernel_map_snd`.
- **Codes & power constraint sets**: `HBCode`, `HBCode.messageSizes_pos`, `spcSet`,
  `zeroPadRight`, `norm_sq_zeroPadRight`, `ipcSet`, `shellSet`, `compositeShellSet`.
- **Error probabilities & achievable sets**: `errProb₁`, `errProb₂`, `jointErrProb`,
  `sysErrProb`, `AchievableMessageSizes`, `SecondOrderAchievableRates`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Section 2.2 (`\eqref{eq:system_model}`): `kernelPi`, `awgnSingleKernel`, `hbgbcSingleKernel`,
  `hbChannelKernel`.
- Section 2.2 (`\eqref{eq:total_error_prob}`, `\eqref{eq:max_power_constraint}`,
  `\eqref{eq:ipc}`, line 140): `HBCode`, `spcSet`, `zeroPadRight`, `ipcSet`, `errProb₁`,
  `errProb₂`, `jointErrProb`, `sysErrProb`, `AchievableMessageSizes`,
  `SecondOrderAchievableRates`.
- Section 4.1 (equations (11)–(12), lines 227, 234): `shellSet`, `compositeShellSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Finite product kernels and HB-GBC transition kernels -/

/-- Finite product of Markov kernels `κ : ∀ i, Kernel α (β i)` over a finite index type `ι`. -/
@[expose] def kernelPi {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel α (∀ i, β i) where
  toFun a := Measure.pi (fun i ↦ κ i a)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hs
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod Finset.univ fun i _ ↦ (κ i).measurable_coe (hs i)

/-- The finite product kernel `kernelPi κ` is a Markov kernel. -/
instance instIsMarkovKernelKernelPi {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi κ) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (Measure.pi fun i ↦ κ i a); infer_instance

/-- Evaluation of `kernelPi κ` at `a` equals `Measure.pi (fun i ↦ κ i a)`. -/
@[simp]
theorem kernelPi_apply {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] (a : α) :
    kernelPi κ a = Measure.pi (fun i ↦ κ i a) := rfl

/-- Marginal of `kernelPi κ` at coordinate `i` equals `κ i`. -/
@[simp]
theorem kernelPi_map_eval {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel α (β i)) [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (kernelPi κ).map (Function.eval i) = κ i := by
  ext a
  rw [Kernel.map_apply _ (measurable_pi_apply i), kernelPi_apply,
    (measurePreserving_eval (fun j ↦ κ j a) i).map_eq]

/-- Congruence for `kernelPi` under coordinatewise equality of kernels. -/
theorem kernelPi_congr {ι : Type*} [Fintype ι] {α : Type*} {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)]
    {κ₁ κ₂ : ∀ i, Kernel α (β i)} [∀ i, IsMarkovKernel (κ₁ i)] [∀ i, IsMarkovKernel (κ₂ i)]
    (h : ∀ i, κ₁ i = κ₂ i) : kernelPi κ₁ = kernelPi κ₂ := by
  have hfun : κ₁ = κ₂ := funext h; subst hfun; rfl

/-- Marginal of `kernelPi κ` onto an injective coordinate map `g : ι' → ι`. -/
theorem kernelPi_map_comp {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)]
    {g : ι' → ι} (hg : Function.Injective g) :
    (kernelPi κ).map (fun ω j ↦ ω (g j)) = kernelPi (fun j ↦ κ (g j)) := by
  classical
  ext1 a
  rw [Kernel.map_apply _ (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (g j)),
    kernelPi_apply, kernelPi_apply]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (g j))
    (MeasurableSet.univ_pi hs)]
  let t : ι → Set β := fun i ↦ if h : ∃ j, g j = i then s h.choose else Set.univ
  have hpre : (fun (ω : ι → β) j ↦ ω (g j)) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
    · split_ifs with hex
      · rcases hex with ⟨j, rfl⟩
        have hex' : ∃ j', g j' = g j := ⟨j, rfl⟩
        simpa [hex', hg hex'.choose_spec] using h j
      · exact Set.mem_univ _
    · have hex : ∃ j', g j' = g j := ⟨j, rfl⟩
      simpa [hex, hg hex.choose_spec] using h (g j)
  rw [hpre, Measure.pi_pi]
  have hsub : ∏ i : ι, κ i a (t i) = ∏ i ∈ Finset.univ.image g, κ i a (t i) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ ∃ j, g j = i := by simpa using hi
    simp [t, hnot]
  rw [hsub, Finset.prod_image (fun j₁ _ j₂ _ h ↦ hg h)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hex : ∃ j', g j' = g j := ⟨j, rfl⟩
  simp [t, hex, hg hex.choose_spec]

/-- Single-user real AWGN transition kernel mapping channel input `x : ℝ` to
$\mathcal{N}(\sqrt{h}\,x, 1)$. -/
@[expose] def awgnSingleKernel (h : ℝ) : Kernel ℝ ℝ where
  toFun x := gaussianReal (Real.sqrt h * x) 1
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

/-- Evaluation of `awgnSingleKernel h` at `x` is `gaussianReal (Real.sqrt h * x) 1`. -/
@[simp]
theorem awgnSingleKernel_apply (h x : ℝ) :
    awgnSingleKernel h x = gaussianReal (Real.sqrt h * x) 1 := rfl

/-- `awgnSingleKernel h` is a Markov kernel. -/
instance instIsMarkovKernelAwgnSingleKernel (h : ℝ) : IsMarkovKernel (awgnSingleKernel h) where
  isProbabilityMeasure x := by rw [awgnSingleKernel_apply]; infer_instance

/-- Single-letter HB-GBC Markov kernel `Kernel ℝ (ℝ × ℝ)` modeling
$Y_k = \sqrt{h_k} X + Z_k$ ($k = 1, 2$) with independent $Z_1, Z_2 \sim \mathcal{N}(0, 1)$. -/
@[expose] def hbgbcSingleKernel (h₁ h₂ : ℝ) : Kernel ℝ (ℝ × ℝ) :=
  (awgnSingleKernel h₁) ×ₖ (awgnSingleKernel h₂)

/-- Defining product form for `hbgbcSingleKernel`. -/
theorem hbgbcSingleKernel_def (h₁ h₂ : ℝ) :
    hbgbcSingleKernel h₁ h₂ = (awgnSingleKernel h₁) ×ₖ (awgnSingleKernel h₂) := rfl

/-- `hbgbcSingleKernel h₁ h₂` is a Markov kernel. -/
instance instIsMarkovKernelHbgbcSingleKernel (h₁ h₂ : ℝ) :
    IsMarkovKernel (hbgbcSingleKernel h₁ h₂) := by
  rw [hbgbcSingleKernel_def]; infer_instance

/-- Evaluation of `hbgbcSingleKernel h₁ h₂` at `x` is the product of the two conditional Gaussian
laws. -/
theorem hbgbcSingleKernel_apply (h₁ h₂ x : ℝ) :
    hbgbcSingleKernel h₁ h₂ x =
      (gaussianReal (Real.sqrt h₁ * x) 1).prod (gaussianReal (Real.sqrt h₂ * x) 1) := by
  rw [hbgbcSingleKernel_def, Kernel.prod_apply, awgnSingleKernel_apply, awgnSingleKernel_apply]

/-- First conditional marginal of `hbgbcSingleKernel h₁ h₂` is `awgnSingleKernel h₁`. -/
@[simp]
theorem hbgbcSingleKernel_map_fst (h₁ h₂ : ℝ) :
    (hbgbcSingleKernel h₁ h₂).map Prod.fst = awgnSingleKernel h₁ := by
  rw [← Kernel.fst_eq, hbgbcSingleKernel_def, Kernel.fst_prod]

/-- Second conditional marginal of `hbgbcSingleKernel h₁ h₂` is `awgnSingleKernel h₂`. -/
@[simp]
theorem hbgbcSingleKernel_map_snd (h₁ h₂ : ℝ) :
    (hbgbcSingleKernel h₁ h₂).map Prod.snd = awgnSingleKernel h₂ := by
  rw [← Kernel.snd_eq, hbgbcSingleKernel_def, Kernel.snd_prod]

private lemma measurable_euclideanSpace_coord (n : ℕ) (i : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

private lemma measurable_hbChannelProj (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    Measurable (fun ω : Fin n₁ → ℝ × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2)) :=
  ((WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))).prodMk
    ((WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply (Fin.castLE hn j))))

/-- $(n_1, n_2)$-use heterogeneous-blocklength broadcast channel transition kernel induced by
single-letter Markov kernel `W : Kernel ℝ (ℝ × ℝ)`, mapping $x^{n_1} \in \mathbb{R}^{n_1}$ to
the joint distribution of $(Y_1^{n_1}, Y_2^{n_2}) \in \mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$.
-/
@[expose] def hbChannelKernel (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    Kernel (EuclideanSpace ℝ (Fin n₁))
      (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
  (kernelPi fun i : Fin n₁ ↦
    W.comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
    (fun ω : Fin n₁ → ℝ × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2))

/-- Defining formula for `hbChannelKernel`. -/
theorem hbChannelKernel_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    hbChannelKernel W n₁ n₂ hn =
      (kernelPi fun i : Fin n₁ ↦
        W.comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
        (fun ω : Fin n₁ → ℝ × ℝ ↦
          (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
           WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2)) := rfl

/-- `hbChannelKernel W n₁ n₂ hn` is a Markov kernel. -/
instance instIsMarkovKernelHbChannelKernel (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    IsMarkovKernel (hbChannelKernel W n₁ n₂ hn) := by
  rw [hbChannelKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_hbChannelProj n₁ n₂ hn)

/-- Marginal factorization of `hbChannelKernel W n₁ n₂ hn` onto user 1's output
`EuclideanSpace ℝ (Fin n₁)`. -/
theorem hbChannelKernel_map_fst (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    (hbChannelKernel W n₁ n₂ hn).map Prod.fst =
      (kernelPi fun i : Fin n₁ ↦
        (Kernel.fst W).comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))).map
        (WithLp.toLp 2) := by
  ext x s hs
  have h1 : Measurable (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ (ω i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  rw [Kernel.map_apply' _ measurable_fst _ hs,
    Kernel.map_apply' _ (WithLp.measurable_toLp 2 _) _ hs,
    hbChannelKernel_def, Kernel.map_apply' _ (measurable_hbChannelProj n₁ n₂ hn) _
      (measurable_fst hs),
    kernelPi_apply, kernelPi_apply]
  have hpre : (fun ω : Fin n₁ → ℝ × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2)) ⁻¹' (Prod.fst ⁻¹' s) =
      (fun ω : Fin n₁ → ℝ × ℝ ↦ fun i : Fin n₁ ↦ (ω i).1) ⁻¹' ((WithLp.toLp 2) ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply h1 ((WithLp.measurable_toLp 2 _) hs),
    Measure.pi_map_pi (μ := fun i : Fin n₁ ↦
      (W.comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x i)
        (measurable_euclideanSpace_coord n₁ i)) x)
      (fun _ ↦ measurable_fst.aemeasurable)]
  congr 2

/-- Marginal factorization of `hbChannelKernel W n₁ n₂ hn` onto user 2's output
`EuclideanSpace ℝ (Fin n₂)`. -/
theorem hbChannelKernel_map_snd (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) :
    (hbChannelKernel W n₁ n₂ hn).map Prod.snd =
      (kernelPi fun j : Fin n₂ ↦
        (Kernel.snd W).comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x (Fin.castLE hn j))
          ((measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _))).map
        (WithLp.toLp 2) := by
  ext x s hs
  have h1 : Measurable (fun ω : Fin n₁ → ℝ × ℝ ↦ fun j : Fin n₂ ↦ ω (Fin.castLE hn j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hn j)
  have h2 : Measurable (fun ω : Fin n₂ → ℝ × ℝ ↦ fun j : Fin n₂ ↦ (ω j).2) :=
    measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  rw [Kernel.map_apply' _ measurable_snd _ hs,
    Kernel.map_apply' _ (WithLp.measurable_toLp 2 _) _ hs,
    hbChannelKernel_def, Kernel.map_apply' _ (measurable_hbChannelProj n₁ n₂ hn) _
      (measurable_snd hs)]
  have hpre : (fun ω : Fin n₁ → ℝ × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n₁ ↦ (ω i).1,
       WithLp.toLp 2 fun j : Fin n₂ ↦ (ω (Fin.castLE hn j)).2)) ⁻¹' (Prod.snd ⁻¹' s) =
      (fun ω : Fin n₁ → ℝ × ℝ ↦ fun j : Fin n₂ ↦ ω (Fin.castLE hn j)) ⁻¹'
        ((fun ω : Fin n₂ → ℝ × ℝ ↦ fun j : Fin n₂ ↦ (ω j).2) ⁻¹'
          ((WithLp.toLp 2) ⁻¹' s)) := rfl
  rw [hpre, ← Measure.map_apply h1 (h2 ((WithLp.measurable_toLp 2 _) hs)),
    ← Kernel.map_apply _ h1, kernelPi_map_comp _ (Fin.castLE_injective hn), kernelPi_apply,
    ← Measure.map_apply h2 ((WithLp.measurable_toLp 2 _) hs),
    Measure.pi_map_pi (μ := fun j : Fin n₂ ↦
      (W.comap (fun x : EuclideanSpace ℝ (Fin n₁) ↦ x (Fin.castLE hn j))
        (measurable_euclideanSpace_coord n₁ (Fin.castLE hn j))) x)
      (fun _ ↦ measurable_snd.aemeasurable),
    kernelPi_apply]
  congr 2

/-! ### Codes, power constraints, shell sets, error probabilities, and achievable regions -/

/-- An $(n_1, n_2, \mathsf{M}_1, \mathsf{M}_2, \mathcal{F}^{n_1})$-code for a two-user
heterogeneous-blocklength broadcast channel, consisting of an encoder into the feasible input set
`F` and measurable decoders at both receivers. -/
@[ext]
public structure HBCode (n₁ n₂ M₁ M₂ : ℕ) (F : Set (EuclideanSpace ℝ (Fin n₁))) where
  /-- Encoder mapping message pairs `(m₁, m₂)` to channel input codewords in `F`. -/
  enc : Fin M₁ → Fin M₂ → EuclideanSpace ℝ (Fin n₁)
  /-- Every encoded codeword belongs to the feasible codeword set `F`. -/
  enc_mem : ∀ m₁ m₂, enc m₁ m₂ ∈ F
  /-- Measurable decoder at user 1 mapping `n₁` received symbols to `Fin M₁`. -/
  dec₁ : EuclideanSpace ℝ (Fin n₁) → Fin M₁
  /-- Measurability of user 1's decoder. -/
  dec₁_measurable : Measurable dec₁
  /-- Measurable decoder at user 2 mapping `n₂` received symbols to `Fin M₂`. -/
  dec₂ : EuclideanSpace ℝ (Fin n₂) → Fin M₂
  /-- Measurability of user 2's decoder. -/
  dec₂_measurable : Measurable dec₂

/-- Any `HBCode` has positive message-set sizes `0 < M₁` and `0 < M₂`. -/
theorem HBCode.messageSizes_pos {n₁ n₂ M₁ M₂ : ℕ} {F : Set (EuclideanSpace ℝ (Fin n₁))}
    (code : HBCode n₁ n₂ M₁ M₂ F) : 0 < M₁ ∧ 0 < M₂ :=
  ⟨(Nat.zero_le _).trans_lt (code.dec₁ 0).isLt, (Nat.zero_le _).trans_lt (code.dec₂ 0).isLt⟩

/-- Sum/maximum power constraint (SPC) feasible codeword set
$\mathcal{F}_{\mathrm{max}}^{n_1}(\mathsf{P}) = \{x^{n_1} : \|x^{n_1}\|^2 \le n_1 \mathsf{P}\}$. -/
@[expose] def spcSet (n₁ : ℕ) (P : ℝ) : Set (EuclideanSpace ℝ (Fin n₁)) :=
  {x | ‖x‖ ^ 2 ≤ (n₁ : ℝ) * P}

/-- Defining formula for `spcSet`. -/
theorem spcSet_def (n₁ : ℕ) (P : ℝ) :
    spcSet n₁ P = {x : EuclideanSpace ℝ (Fin n₁) | ‖x‖ ^ 2 ≤ (n₁ : ℝ) * P} := rfl

/-- Membership characterization for `spcSet`. -/
@[simp]
theorem mem_spcSet_iff {n₁ : ℕ} {P : ℝ} {x : EuclideanSpace ℝ (Fin n₁)} :
    x ∈ spcSet n₁ P ↔ ‖x‖ ^ 2 ≤ (n₁ : ℝ) * P := Iff.rfl

/-- The zero vector belongs to `spcSet n₁ P` whenever `0 ≤ P`. -/
theorem zero_mem_spcSet {n₁ : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    (0 : EuclideanSpace ℝ (Fin n₁)) ∈ spcSet n₁ P := by
  rw [mem_spcSet_iff, norm_zero, sq, mul_zero]; positivity

/-- Zero-pads an `n₂`-dimensional vector on the right with `n₁ - n₂` zeros to form
$[x_2^{n_2}, \mathbf{0}^{n_1 - n_2}]$ when `hn : n₂ ≤ n₁`. -/
@[expose] def zeroPadRight {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 (Function.extend (Fin.castLE hn) x₂ 0)

/-- Coordinate evaluation of `zeroPadRight`. -/
theorem zeroPadRight_apply {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₂ : EuclideanSpace ℝ (Fin n₂))
    (i : Fin n₁) :
    zeroPadRight hn x₂ i = Function.extend (Fin.castLE hn) x₂ 0 i := rfl

/-- On indices `Fin.castLE hn j` with `j : Fin n₂`, `zeroPadRight hn x₂` agrees with `x₂ j`. -/
@[simp]
theorem zeroPadRight_castLE {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₂ : EuclideanSpace ℝ (Fin n₂))
    (j : Fin n₂) :
    zeroPadRight hn x₂ (Fin.castLE hn j) = x₂ j := by
  rw [zeroPadRight_apply]
  exact (Fin.castLE_injective hn).extend_apply x₂ 0 j

/-- On indices `i : Fin n₁` with `n₂ ≤ i`, `zeroPadRight hn x₂ i = 0`. -/
@[simp]
theorem zeroPadRight_of_le {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₂ : EuclideanSpace ℝ (Fin n₂))
    {i : Fin n₁} (hi : n₂ ≤ (i : ℕ)) :
    zeroPadRight hn x₂ i = 0 := by
  simp only [zeroPadRight_apply, Function.extend_def]
  split_ifs with h
  · exact absurd (h.choose_spec ▸ h.choose.isLt) (not_lt.mpr hi)
  · rfl

/-- Zero-padding preserves the squared Euclidean norm: `‖zeroPadRight hn x₂‖ ^ 2 = ‖x₂‖ ^ 2`. -/
@[simp]
theorem norm_sq_zeroPadRight {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    ‖zeroPadRight hn x₂‖ ^ 2 = ‖x₂‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hsub : ∑ i : Fin n₁, (zeroPadRight hn x₂ i) ^ 2 =
      ∑ i ∈ Finset.univ.image (Fin.castLE hn), (zeroPadRight hn x₂ i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hge : n₂ ≤ (i : ℕ) := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [zeroPadRight_of_le hn x₂ hge]
  rw [hsub, Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.castLE_injective hn h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [zeroPadRight_castLE]

/-- Zero-padding the zero vector yields zero. -/
@[simp]
theorem zeroPadRight_zero {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) :
    zeroPadRight hn (0 : EuclideanSpace ℝ (Fin n₂)) = 0 := by
  ext i; simp [zeroPadRight_apply, Function.extend_def]

/-- Measurability of `zeroPadRight hn`. -/
theorem measurable_zeroPadRight {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) :
    Measurable (zeroPadRight hn) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases hi : (i : ℕ) < n₂
  · have heq : (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
        Function.extend (Fin.castLE hn) x₂ 0 i) =
        fun x₂ ↦ x₂ (⟨i, hi⟩ : Fin n₂) := by
      ext x₂
      rw [← zeroPadRight_apply]
      simpa using zeroPadRight_castLE hn x₂ ⟨i, hi⟩
    rw [heq]
    exact (measurable_pi_apply (⟨i, hi⟩ : Fin n₂)).comp (WithLp.measurable_ofLp 2 _)
  · have heq : (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
        Function.extend (Fin.castLE hn) x₂ 0 i) = fun _ ↦ 0 := by
      ext x₂
      exact zeroPadRight_of_le hn x₂ (not_lt.mp hi)
    rw [heq]
    exact measurable_const

/-- Individual power constraint (IPC) feasible codeword set
$\mathcal{F}_{\mathrm{max}}^{n_1, n_2}(\mathsf{P}_1, \mathsf{P}_2) =
\{x_1^{n_1} + [x_2^{n_2}, \mathbf{0}^{n_1 - n_2}] :
\|x_k^{n_k}\|^2 \le n_k \mathsf{P}_k,\, k = 1, 2\}$. -/
@[expose] def ipcSet (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (P₁ P₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n₁)) :=
  {x | ∃ (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)),
    ‖x₁‖ ^ 2 ≤ (n₁ : ℝ) * P₁ ∧ ‖x₂‖ ^ 2 ≤ (n₂ : ℝ) * P₂ ∧ x = x₁ + zeroPadRight hn x₂}

/-- Defining formula for `ipcSet`. -/
theorem ipcSet_def (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (P₁ P₂ : ℝ) :
    ipcSet n₁ n₂ hn P₁ P₂ =
      {x | ∃ (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)),
        ‖x₁‖ ^ 2 ≤ (n₁ : ℝ) * P₁ ∧ ‖x₂‖ ^ 2 ≤ (n₂ : ℝ) * P₂ ∧ x = x₁ + zeroPadRight hn x₂} := rfl

/-- Membership characterization for `ipcSet`. -/
theorem mem_ipcSet_iff {n₁ n₂ : ℕ} {hn : n₂ ≤ n₁} {P₁ P₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin n₁)} :
    x ∈ ipcSet n₁ n₂ hn P₁ P₂ ↔
      ∃ (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)),
        ‖x₁‖ ^ 2 ≤ (n₁ : ℝ) * P₁ ∧ ‖x₂‖ ^ 2 ≤ (n₂ : ℝ) * P₂ ∧ x = x₁ + zeroPadRight hn x₂ :=
  Iff.rfl

/-- If `x₁ ∈ spcSet n₁ P₁` and `x₂ ∈ spcSet n₂ P₂`, then `x₁ + zeroPadRight hn x₂` belongs to
`ipcSet n₁ n₂ hn P₁ P₂`. -/
theorem add_mem_ipcSet {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {P₁ P₂ : ℝ}
    {x₁ : EuclideanSpace ℝ (Fin n₁)} {x₂ : EuclideanSpace ℝ (Fin n₂)}
    (hx₁ : x₁ ∈ spcSet n₁ P₁) (hx₂ : x₂ ∈ spcSet n₂ P₂) :
    x₁ + zeroPadRight hn x₂ ∈ ipcSet n₁ n₂ hn P₁ P₂ :=
  ⟨x₁, x₂, hx₁, hx₂, rfl⟩

/-- The zero vector belongs to `ipcSet n₁ n₂ hn P₁ P₂` whenever `0 ≤ P₁` and `0 ≤ P₂`. -/
theorem zero_mem_ipcSet {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    (0 : EuclideanSpace ℝ (Fin n₁)) ∈ ipcSet n₁ n₂ hn P₁ P₂ := by
  simpa using add_mem_ipcSet hn (zero_mem_spcSet (n₁ := n₁) hP₁) (zero_mem_spcSet (n₁ := n₂) hP₂)

/-- Shell codeword set $\mathcal{S}^{(n)}(\mathsf{P}) = \{x^n : \|x^n\|^2 = n \mathsf{P}\}$
(`main.tex:227`). -/
@[expose] def shellSet (n : ℕ) (P : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ ^ 2 = (n : ℝ) * P}

/-- Membership characterization for `shellSet`. -/
@[simp]
theorem mem_shellSet_iff {n : ℕ} {P : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ shellSet n P ↔ ‖x‖ ^ 2 = (n : ℝ) * P := Iff.rfl

/-- Any shell codeword satisfies the sum power constraint `spcSet n P`. -/
theorem shellSet_subset_spcSet (n : ℕ) (P : ℝ) : shellSet n P ⊆ spcSet n P :=
  fun _ hx ↦ le_of_eq hx

/-- Composite shell codeword set
$\mathcal{S}^{(n_2, n_1)}(\mathsf{P}) = \{x^{n_1} : \|x_1^{n_2}\|^2 = n_2\mathsf{P},\,
\|x_{n_2+1}^{n_1}\|^2 = (n_1 - n_2)\mathsf{P}\}$ (`main.tex:234`). -/
@[expose] def compositeShellSet (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁) (P : ℝ) :
    Set (EuclideanSpace ℝ (Fin n₁)) :=
  {x | (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2 = (n₂ : ℝ) * P) ∧
       (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k, by omega⟩ ^ 2 = ((n₁ - n₂ : ℕ) : ℝ) * P)}

/-- Membership characterization for `compositeShellSet`. -/
@[simp]
theorem mem_compositeShellSet_iff {n₂ n₁ : ℕ} {hn : n₂ ≤ n₁} {P : ℝ}
    {x : EuclideanSpace ℝ (Fin n₁)} :
    x ∈ compositeShellSet n₂ n₁ hn P ↔
      (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2 = (n₂ : ℝ) * P) ∧
      (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k, by omega⟩ ^ 2 = ((n₁ - n₂ : ℕ) : ℝ) * P) :=
  Iff.rfl

/-- Every composite shell codeword lies on the full power shell `shellSet n₁ P`. -/
theorem compositeShellSet_subset_shellSet {n₂ n₁ : ℕ} (hn : n₂ ≤ n₁) (P : ℝ) :
    compositeShellSet n₂ n₁ hn P ⊆ shellSet n₁ P := by
  intro x hx
  rw [mem_shellSet_iff, EuclideanSpace.real_norm_sq_eq]
  have hsplit : ∑ i : Fin n₁, x i ^ 2 =
      (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2) +
      (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k, by omega⟩ ^ 2) := by
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [← Fintype.sum_equiv fEquiv (fun u ↦ x (fEquiv u) ^ 2) (fun i ↦ x i ^ 2) (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    congr 1
  rw [hsplit, hx.1, hx.2, ← add_mul]
  congr 1
  exact_mod_cast Nat.add_sub_cancel' hn

/-- Every composite shell codeword satisfies `spcSet n₁ P`. -/
theorem compositeShellSet_subset_spcSet {n₂ n₁ : ℕ} (hn : n₂ ≤ n₁) (P : ℝ) :
    compositeShellSet n₂ n₁ hn P ⊆ spcSet n₁ P :=
  (compositeShellSet_subset_shellSet hn P).trans (shellSet_subset_spcSet n₁ P)

/-- Individual average error probability $\epsilon_1^{(n_1)} = \Pr[\hat{M}_1 \neq M_1]$ at user 1
for code `code` over single-letter channel `W`. -/
@[expose] def errProb₁ (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
      {y | code.dec₁ y.1 ≠ m₁}) / ((M₁ : ℝ) * (M₂ : ℝ))

/-- Defining formula for `errProb₁`. -/
theorem errProb₁_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₁ W hn code =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
          {y | code.dec₁ y.1 ≠ m₁}) / ((M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Individual average error probability $\epsilon_2^{(n_2)} = \Pr[\hat{M}_2 \neq M_2]$ at user 2
for code `code` over single-letter channel `W`. -/
@[expose] def errProb₂ (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
      {y | code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ))

/-- Defining formula for `errProb₂`. -/
theorem errProb₂_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    errProb₂ W hn code =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
          {y | code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Simultaneous decoding error probability
$\epsilon_{1 \land 2}^{(n_1, n_2)} =
\Pr[\hat{M}_1 \neq M_1 \text{ and } \hat{M}_2 \neq M_2]$
for code `code` over single-letter channel `W`. -/
@[expose] def jointErrProb (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
      {y | code.dec₁ y.1 ≠ m₁ ∧ code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ))

/-- Defining formula for `jointErrProb`. -/
theorem jointErrProb_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    jointErrProb W hn code =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
          {y | code.dec₁ y.1 ≠ m₁ ∧ code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Average system error probability
$\epsilon^{(n_1, n_2)} = \Pr[\hat{M}_1 \neq M_1 \text{ or } \hat{M}_2 \neq M_2]$
for code `code` over single-letter channel `W`. -/
@[expose] def sysErrProb (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ} (hn : n₂ ≤ n₁)
    {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) : ℝ :=
  (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
    (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
      {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ))

/-- Defining formula for `sysErrProb`. -/
theorem sysErrProb_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W] {n₁ n₂ M₁ M₂ : ℕ}
    (hn : n₂ ≤ n₁) {F : Set (EuclideanSpace ℝ (Fin n₁))} (code : HBCode n₁ n₂ M₁ M₂ F) :
    sysErrProb W hn code =
      (∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
        (hbChannelKernel W n₁ n₂ hn (code.enc m₁ m₂)).real
          {y | code.dec₁ y.1 ≠ m₁ ∨ code.dec₂ y.2 ≠ m₂}) / ((M₁ : ℝ) * (M₂ : ℝ)) := rfl

/-- Set of achievable message-size pairs $(\mathsf{M}_1, \mathsf{M}_2) \in \mathbb{N}^2$
at blocklengths `(n₁, n₂)`, feasible codeword set `F`, and error threshold `ε` for channel `W`. -/
@[expose] def AchievableMessageSizes (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (F : Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    Set (ℕ × ℕ) :=
  {p | ∃ code : HBCode n₁ n₂ p.1 p.2 F, sysErrProb W hn code ≤ ε}

/-- Defining predicate for `AchievableMessageSizes`. -/
theorem achievableMessageSizes_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (n₁ n₂ : ℕ) (hn : n₂ ≤ n₁) (F : Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    AchievableMessageSizes W n₁ n₂ hn F ε =
      {p : ℕ × ℕ | ∃ code : HBCode n₁ n₂ p.1 p.2 F, sysErrProb W hn code ≤ ε} := rfl

/-- Membership characterization for `AchievableMessageSizes`. -/
@[simp]
theorem mem_achievableMessageSizes_iff {W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel W]
    {n₁ n₂ M₁ M₂ : ℕ} {hn : n₂ ≤ n₁} {F : Set (EuclideanSpace ℝ (Fin n₁))} {ε : ℝ} :
    (M₁, M₂) ∈ AchievableMessageSizes W n₁ n₂ hn F ε ↔
      ∃ code : HBCode n₁ n₂ M₁ M₂ F, sysErrProb W hn code ≤ ε := Iff.rfl

/-- Set of second-order achievable rate-dispersion pairs `((C₁, V₁), (C₂, V₂))` (`main.tex:140`)
with positive constants `Cₖ, Vₖ > 0` admitting `(n₁, n₂, M₁, M₂, ε, F)`-codes satisfying
$\log_2(\mathsf{M}_k) = n_k \mathsf{C}_k + \sqrt{n_k \mathsf{V}_k} + o(\sqrt{n_k})$ ($k = 1, 2$)
as blocklengths tend to infinity. -/
@[expose] def SecondOrderAchievableRates (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (F : ∀ n₁ : ℕ, Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {r | 0 < r.1.1 ∧ 0 < r.1.2 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧
    ∃ (n₁ n₂ M₁ M₂ : ℕ → ℕ) (hn : ∀ k, n₂ k ≤ n₁ k),
      Filter.Tendsto n₁ Filter.atTop Filter.atTop ∧
      Filter.Tendsto n₂ Filter.atTop Filter.atTop ∧
      (fun k ↦ Real.logb 2 (M₁ k) - (n₁ k * r.1.1 + Real.sqrt (n₁ k * r.1.2))) =o[Filter.atTop]
        (fun k ↦ Real.sqrt (n₁ k)) ∧
      (fun k ↦ Real.logb 2 (M₂ k) - (n₂ k * r.2.1 + Real.sqrt (n₂ k * r.2.2))) =o[Filter.atTop]
        (fun k ↦ Real.sqrt (n₂ k)) ∧
      ∀ k, (M₁ k, M₂ k) ∈ AchievableMessageSizes W (n₁ k) (n₂ k) (hn k) (F (n₁ k)) ε}

/-- Defining predicate for `SecondOrderAchievableRates`. -/
theorem secondOrderAchievableRates_def (W : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel W]
    (F : ∀ n₁ : ℕ, Set (EuclideanSpace ℝ (Fin n₁))) (ε : ℝ) :
    SecondOrderAchievableRates W F ε =
      {r : (ℝ × ℝ) × (ℝ × ℝ) | 0 < r.1.1 ∧ 0 < r.1.2 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧
        ∃ (n₁ n₂ M₁ M₂ : ℕ → ℕ) (hn : ∀ k, n₂ k ≤ n₁ k),
          Filter.Tendsto n₁ Filter.atTop Filter.atTop ∧
          Filter.Tendsto n₂ Filter.atTop Filter.atTop ∧
          (fun k ↦ Real.logb 2 (M₁ k) - (n₁ k * r.1.1 + Real.sqrt (n₁ k * r.1.2)))
            =o[Filter.atTop] (fun k ↦ Real.sqrt (n₁ k)) ∧
          (fun k ↦ Real.logb 2 (M₂ k) - (n₂ k * r.2.1 + Real.sqrt (n₂ k * r.2.2)))
            =o[Filter.atTop] (fun k ↦ Real.sqrt (n₂ k)) ∧
          ∀ k, (M₁ k, M₂ k) ∈ AchievableMessageSizes W (n₁ k) (n₂ k) (hn k) (F (n₁ k)) ε} := rfl

/-- Membership characterization for `SecondOrderAchievableRates`. -/
theorem mem_secondOrderAchievableRates_iff {W : Kernel ℝ (ℝ × ℝ)} [IsMarkovKernel W]
    {F : ∀ n₁ : ℕ, Set (EuclideanSpace ℝ (Fin n₁))} {ε : ℝ}
    {C₁ V₁ C₂ V₂ : ℝ} :
    ((C₁, V₁), (C₂, V₂)) ∈ SecondOrderAchievableRates W F ε ↔
      0 < C₁ ∧ 0 < V₁ ∧ 0 < C₂ ∧ 0 < V₂ ∧
      ∃ (n₁ n₂ M₁ M₂ : ℕ → ℕ) (hn : ∀ k, n₂ k ≤ n₁ k),
        Filter.Tendsto n₁ Filter.atTop Filter.atTop ∧
        Filter.Tendsto n₂ Filter.atTop Filter.atTop ∧
        (fun k ↦ Real.logb 2 (M₁ k) - (n₁ k * C₁ + Real.sqrt (n₁ k * V₁)))
          =o[Filter.atTop] (fun k ↦ Real.sqrt (n₁ k)) ∧
        (fun k ↦ Real.logb 2 (M₂ k) - (n₂ k * C₂ + Real.sqrt (n₂ k * V₂)))
          =o[Filter.atTop] (fun k ↦ Real.sqrt (n₂ k)) ∧
        ∀ k, (M₁ k, M₂ k) ∈ AchievableMessageSizes W (n₁ k) (n₂ k) (hn k) (F (n₁ k)) ε :=
  Iff.rfl

end Papers.arxiv_2202_02110
