module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Das, Bernhard Schölkopf, Michael
   Muehlebach, "Sampling without Replacement Leads to Faster Rates in Finite-Sum Minimax
   Optimization", arXiv:2206.02953, https://arxiv.org/abs/2206.02953. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02953.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Without-Replacement Algorithms, Reverse Operator Products, and Uniform Expectation

Iterative algorithms (full-batch and without-replacement GDA, PPM, and AGDA), reverse operator
product algebra, summation by parts, and finite uniform expectations over permutations for the
formalization of `arXiv:2206.02953`.

## Main declarations

- **GDA and PPM algorithms**:
  `batchGdaStep`, `batchGdaIter`, `gdaInnerIter`, `gdaEpoch`, `gdaWorRun`, `gdaSoIter`,
  `ppmImplicitStep`, `existsUnique_ppm_update`, `ppmImplicitStep_eq`, `batchPpmIter`,
  `ppmInnerIter`, `ppmEpoch`, `ppmWorRun`, `ppmSoIter`.
- **AGDA algorithms**:
  `agdaXInner`, `agdaXEpoch`, `agdaYInner`, `agdaYEpoch`, `agdaEpoch`, `agdaWorRun`.
- **Reverse operator products & summation by parts**:
  `revProd`, `revProd_norm_le`, `revProd_add_smul_sub_id_norm_le`, `summation_by_parts_clm`,
  `sum_revProd_add_smul_eq`, `pow_one_add_sub_one_sub_mul_le`.
- **Uniform expectation over permutations**:
  `unifExpect`, `unifExpect_eq_average`, `unifExpect_comp_equiv`, `unifExpect_eval_coord`,
  `unifExpect_fin_succ`, `revPerm`, `revPermEquiv`, `unifExpect_revPerm`.

## Source correspondence

From `arXiv:2206.02953` (`neurips_2022.tex`, Algorithms 1–4; `supplement.tex`, Section A):

- , : `gdaEpoch`, `gdaWorRun`, `gdaSoIter`,
  `ppmImplicitStep`, `ppmEpoch`, `ppmWorRun`, `ppmSoIter`.
- , : `agdaXEpoch`, `agdaYEpoch`, `agdaEpoch`,
  `agdaWorRun`.
- : `revProd`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Set
open scoped NNReal

namespace Papers.arxiv_2206_02953

/-! ### Iterative Algorithms: GDA and PPM (Full-Batch, RR, SO, AS) -/

section GdaAlgorithms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One step of full-batch GDA: `z ↦ z - α • ν z`. -/
def batchGdaStep (ν : E → E) (α : ℝ) (z : E) : E :=
  z - α • ν z

/-- Evaluation of `batchGdaStep`. -/
@[simp, grind =]
theorem batchGdaStep_apply (ν : E → E) (α : ℝ) (z : E) :
    batchGdaStep ν α z = z - α • ν z :=
  rfl

/-- `k`-th iterate of full-batch GDA initialized at `z₀`. -/
def batchGdaIter (ν : E → E) (α : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => batchGdaStep ν α (batchGdaIter ν α z₀ k)

/-- Base case of `batchGdaIter`. -/
@[simp]
theorem batchGdaIter_zero (ν : E → E) (α : ℝ) (z₀ : E) :
    batchGdaIter ν α z₀ 0 = z₀ :=
  rfl

/-- Successor step of `batchGdaIter`. -/
@[simp]
theorem batchGdaIter_succ (ν : E → E) (α : ℝ) (z₀ : E) (k : ℕ) :
    batchGdaIter ν α z₀ (k + 1) = batchGdaIter ν α z₀ k - α • ν (batchGdaIter ν α z₀ k) :=
  rfl

/-- Inner iterate `z_i` within one without-replacement GDA epoch along permutation `τ`. -/
def gdaInnerIter {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) : ℕ → E
  | 0 => z₀
  | i + 1 =>
    if h : i < n then
      gdaInnerIter ω α τ z₀ i - α • ω (τ ⟨i, h⟩) (gdaInnerIter ω α τ z₀ i)
    else
      gdaInnerIter ω α τ z₀ i

/-- Base case of `gdaInnerIter`. -/
@[simp]
theorem gdaInnerIter_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    gdaInnerIter ω α τ z₀ 0 = z₀ :=
  rfl

/-- In-bounds successor step of `gdaInnerIter`. -/
theorem gdaInnerIter_succ_of_lt {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n))
    (z₀ : E) {i : ℕ} (hi : i < n) :
    gdaInnerIter ω α τ z₀ (i + 1) =
      gdaInnerIter ω α τ z₀ i - α • ω (τ ⟨i, hi⟩) (gdaInnerIter ω α τ z₀ i) := by
  simp [gdaInnerIter, hi]

/-- One complete without-replacement GDA epoch along permutation `τ`. -/
def gdaEpoch {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) : E :=
  gdaInnerIter ω α τ z₀ n

/-- Definitional equality for `gdaEpoch`. -/
theorem gdaEpoch_def {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    gdaEpoch ω α τ z₀ = gdaInnerIter ω α τ z₀ n :=
  rfl

/-- `K`-epoch without-replacement GDA run along permutation schedule `τs : Fin K → Perm (Fin n)`. -/
def gdaWorRun {n : ℕ} (ω : Fin n → E → E) (α : ℝ) :
    ∀ {K : ℕ}, (Fin K → Equiv.Perm (Fin n)) → E → E
  | 0, _, z₀ => z₀
  | K + 1, τs, z₀ => gdaEpoch ω α (τs (Fin.last K)) (gdaWorRun ω α (fun j ↦ τs j.castSucc) z₀)

/-- Zero-epoch `gdaWorRun` equals the initialization. -/
@[simp]
theorem gdaWorRun_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τs : Fin 0 → Equiv.Perm (Fin n))
    (z₀ : E) : gdaWorRun ω α τs z₀ = z₀ :=
  rfl

/-- Successor-epoch recursion for `gdaWorRun`. -/
theorem gdaWorRun_succ {n K : ℕ} (ω : Fin n → E → E) (α : ℝ)
    (τs : Fin (K + 1) → Equiv.Perm (Fin n)) (z₀ : E) :
    gdaWorRun ω α τs z₀ =
      gdaEpoch ω α (τs (Fin.last K)) (gdaWorRun ω α (fun j ↦ τs j.castSucc) z₀) :=
  rfl

/-- `K`-epoch GDA-SO iterate using a single fixed permutation `τ`. -/
def gdaSoIter {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) (K : ℕ) : E :=
  gdaWorRun ω α (fun _ : Fin K ↦ τ) z₀

/-- Base case of `gdaSoIter`. -/
@[simp]
theorem gdaSoIter_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    gdaSoIter ω α τ z₀ 0 = z₀ :=
  rfl

/-- Successor step of `gdaSoIter`. -/
@[simp]
theorem gdaSoIter_succ {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E)
    (K : ℕ) :
    gdaSoIter ω α τ z₀ (K + 1) = gdaEpoch ω α τ (gdaSoIter ω α τ z₀ K) :=
  rfl

/-- Implicit proximal point step: the unique solution `w` to `w = z - α • ω w` when it exists
(guaranteed by Banach's fixed point theorem whenever `ω` is `l`-Lipschitz and `0 ≤ α * l < 1`). -/
noncomputable def ppmImplicitStep (ω : E → E) (α : ℝ) (z : E) : E := by
  classical
  exact if h : ∃! w : E, w = z - α • ω w then Classical.choose h else z

/-- `k`-th iterate of full-batch PPM initialized at `z₀`. -/
noncomputable def batchPpmIter (ν : E → E) (α : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => ppmImplicitStep ν α (batchPpmIter ν α z₀ k)

/-- Base case of `batchPpmIter`. -/
@[simp]
theorem batchPpmIter_zero (ν : E → E) (α : ℝ) (z₀ : E) :
    batchPpmIter ν α z₀ 0 = z₀ :=
  rfl

/-- Successor step of `batchPpmIter`. -/
@[simp]
theorem batchPpmIter_succ (ν : E → E) (α : ℝ) (z₀ : E) (k : ℕ) :
    batchPpmIter ν α z₀ (k + 1) = ppmImplicitStep ν α (batchPpmIter ν α z₀ k) :=
  rfl

/-- Inner iterate `z_i` within one without-replacement PPM epoch along permutation `τ`. -/
noncomputable def ppmInnerIter {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n))
    (z₀ : E) : ℕ → E
  | 0 => z₀
  | i + 1 =>
    if h : i < n then
      ppmImplicitStep (ω (τ ⟨i, h⟩)) α (ppmInnerIter ω α τ z₀ i)
    else
      ppmInnerIter ω α τ z₀ i

/-- Base case of `ppmInnerIter`. -/
@[simp]
theorem ppmInnerIter_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ppmInnerIter ω α τ z₀ 0 = z₀ :=
  rfl

/-- In-bounds successor step of `ppmInnerIter`. -/
theorem ppmInnerIter_succ_of_lt {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n))
    (z₀ : E) {i : ℕ} (hi : i < n) :
    ppmInnerIter ω α τ z₀ (i + 1) =
      ppmImplicitStep (ω (τ ⟨i, hi⟩)) α (ppmInnerIter ω α τ z₀ i) := by
  simp [ppmInnerIter, hi]

/-- One complete without-replacement PPM epoch along permutation `τ`. -/
noncomputable def ppmEpoch {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    E :=
  ppmInnerIter ω α τ z₀ n

/-- Definitional equality for `ppmEpoch`. -/
theorem ppmEpoch_def {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ppmEpoch ω α τ z₀ = ppmInnerIter ω α τ z₀ n :=
  rfl

/-- `K`-epoch without-replacement PPM run along permutation schedule `τs : Fin K → Perm (Fin n)`. -/
noncomputable def ppmWorRun {n : ℕ} (ω : Fin n → E → E) (α : ℝ) :
    ∀ {K : ℕ}, (Fin K → Equiv.Perm (Fin n)) → E → E
  | 0, _, z₀ => z₀
  | K + 1, τs, z₀ => ppmEpoch ω α (τs (Fin.last K)) (ppmWorRun ω α (fun j ↦ τs j.castSucc) z₀)

/-- Zero-epoch `ppmWorRun` equals the initialization. -/
@[simp]
theorem ppmWorRun_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τs : Fin 0 → Equiv.Perm (Fin n))
    (z₀ : E) : ppmWorRun ω α τs z₀ = z₀ :=
  rfl

/-- Successor-epoch recursion for `ppmWorRun`. -/
theorem ppmWorRun_succ {n K : ℕ} (ω : Fin n → E → E) (α : ℝ)
    (τs : Fin (K + 1) → Equiv.Perm (Fin n)) (z₀ : E) :
    ppmWorRun ω α τs z₀ =
      ppmEpoch ω α (τs (Fin.last K)) (ppmWorRun ω α (fun j ↦ τs j.castSucc) z₀) :=
  rfl

/-- `K`-epoch PPM-SO iterate using a single fixed permutation `τ`. -/
noncomputable def ppmSoIter {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E)
    (K : ℕ) : E :=
  ppmWorRun ω α (fun _ : Fin K ↦ τ) z₀

/-- Base case of `ppmSoIter`. -/
@[simp]
theorem ppmSoIter_zero {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E) :
    ppmSoIter ω α τ z₀ 0 = z₀ :=
  rfl

/-- Successor step of `ppmSoIter`. -/
@[simp]
theorem ppmSoIter_succ {n : ℕ} (ω : Fin n → E → E) (α : ℝ) (τ : Equiv.Perm (Fin n)) (z₀ : E)
    (K : ℕ) :
    ppmSoIter ω α τ z₀ (K + 1) = ppmEpoch ω α τ (ppmSoIter ω α τ z₀ K) :=
  rfl

end GdaAlgorithms

section PpmBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Existence and uniqueness of the implicit PPM update via Banach's fixed point theorem. -/
theorem existsUnique_ppm_update {l : ℝ≥0} {ω : E → E} (hω : LipschitzWith l ω)
    {α : ℝ} (hα0 : 0 ≤ α) (hαl : α * l < 1) (z : E) :
    ∃! w : E, w = z - α • ω w := by
  let K : ℝ≥0 := ⟨α * l, mul_nonneg hα0 l.2⟩
  have hK : K < 1 := by
    exact_mod_cast hαl
  have hlip : LipschitzWith K (fun w : E ↦ z - α • ω w) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro u v
    have hsub : (z - α • ω u) - (z - α • ω v) = -(α • (ω u - ω v)) := by module
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hα0]
    have h1 := (lipschitzWith_iff_norm_sub_le.1 hω) u v
    calc α * ‖ω u - ω v‖ ≤ α * ((l : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left h1 hα0
      _ = (K : ℝ) * ‖u - v‖ := by
          change α * ((l : ℝ) * ‖u - v‖) = (α * (l : ℝ)) * ‖u - v‖
          ring
  have hcon : ContractingWith K (fun w : E ↦ z - α • ω w) := ⟨hK, hlip⟩
  refine ⟨hcon.fixedPoint _, (hcon.fixedPoint_isFixedPt).symm, fun y hy ↦ ?_⟩
  exact hcon.fixedPoint_unique hy.symm

/-- Fixed-point equation satisfied by `ppmImplicitStep` when `ω` is `l`-Lipschitz and
`0 ≤ α`, `α * l < 1`. -/
theorem ppmImplicitStep_eq {l : ℝ≥0} {ω : E → E} (hω : LipschitzWith l ω)
    {α : ℝ} (hα0 : 0 ≤ α) (hαl : α * l < 1) (z : E) :
    ppmImplicitStep ω α z = z - α • ω (ppmImplicitStep ω α z) := by
  have h := existsUnique_ppm_update hω hα0 hαl z
  unfold ppmImplicitStep
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Uniqueness characterization of `ppmImplicitStep`. -/
theorem eq_ppmImplicitStep_of_eq {l : ℝ≥0} {ω : E → E} (hω : LipschitzWith l ω)
    {α : ℝ} (hα0 : 0 ≤ α) (hαl : α * l < 1) {z w : E} (hw : w = z - α • ω w) :
    w = ppmImplicitStep ω α z := by
  have h := existsUnique_ppm_update hω hα0 hαl z
  unfold ppmImplicitStep
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2 w hw

end PpmBanach

/-! ### Alternating Gradient Descent-Ascent (AGDA-RR and AGDA-AS) -/

section AgdaAlgorithms

section AgdaX

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]

/-- Inner `x`-descent iterates within one AGDA epoch (holding `y₀` fixed). -/
def agdaXInner {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ) (τ : Equiv.Perm (Fin n))
    (x₀ : E₁) (y₀ : E₂) : ℕ → E₁
  | 0 => x₀
  | i + 1 =>
    if h : i < n then
      agdaXInner gx α τ x₀ y₀ i -
        α • gx (τ ⟨i, h⟩) (WithLp.toLp 2 (agdaXInner gx α τ x₀ y₀ i, y₀))
    else
      agdaXInner gx α τ x₀ y₀ i

/-- Base case of `agdaXInner`. -/
@[simp]
theorem agdaXInner_zero {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    agdaXInner gx α τ x₀ y₀ 0 = x₀ :=
  rfl

/-- In-bounds successor step of `agdaXInner`. -/
theorem agdaXInner_succ_of_lt {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) {i : ℕ} (hi : i < n) :
    agdaXInner gx α τ x₀ y₀ (i + 1) =
      agdaXInner gx α τ x₀ y₀ i -
        α • gx (τ ⟨i, hi⟩) (WithLp.toLp 2 (agdaXInner gx α τ x₀ y₀ i, y₀)) := by
  simp [agdaXInner, hi]

/-- Complete `x`-pass of one AGDA epoch. -/
def agdaXEpoch {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ) (τ : Equiv.Perm (Fin n))
    (x₀ : E₁) (y₀ : E₂) : E₁ :=
  agdaXInner gx α τ x₀ y₀ n

/-- Definitional equality for `agdaXEpoch`. -/
theorem agdaXEpoch_def {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁) (α : ℝ)
    (τ : Equiv.Perm (Fin n)) (x₀ : E₁) (y₀ : E₂) :
    agdaXEpoch gx α τ x₀ y₀ = agdaXInner gx α τ x₀ y₀ n :=
  rfl

end AgdaX

section AgdaY

variable {E₁ E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]

/-- Inner `y`-ascent iterates within one AGDA epoch (holding `x₁` fixed). -/
def agdaYInner {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ) (π : Equiv.Perm (Fin n))
    (x₁ : E₁) (y₀ : E₂) : ℕ → E₂
  | 0 => y₀
  | i + 1 =>
    if h : i < n then
      agdaYInner gy β π x₁ y₀ i +
        β • gy (π ⟨i, h⟩) (WithLp.toLp 2 (x₁, agdaYInner gy β π x₁ y₀ i))
    else
      agdaYInner gy β π x₁ y₀ i

/-- Base case of `agdaYInner`. -/
@[simp]
theorem agdaYInner_zero {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    agdaYInner gy β π x₁ y₀ 0 = y₀ :=
  rfl

/-- In-bounds successor step of `agdaYInner`. -/
theorem agdaYInner_succ_of_lt {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) {i : ℕ} (hi : i < n) :
    agdaYInner gy β π x₁ y₀ (i + 1) =
      agdaYInner gy β π x₁ y₀ i +
        β • gy (π ⟨i, hi⟩) (WithLp.toLp 2 (x₁, agdaYInner gy β π x₁ y₀ i)) := by
  simp [agdaYInner, hi]

/-- Complete `y`-pass of one AGDA epoch. -/
def agdaYEpoch {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ) (π : Equiv.Perm (Fin n))
    (x₁ : E₁) (y₀ : E₂) : E₂ :=
  agdaYInner gy β π x₁ y₀ n

/-- Definitional equality for `agdaYEpoch`. -/
theorem agdaYEpoch_def {n : ℕ} (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (β : ℝ)
    (π : Equiv.Perm (Fin n)) (x₁ : E₁) (y₀ : E₂) :
    agdaYEpoch gy β π x₁ y₀ = agdaYInner gy β π x₁ y₀ n :=
  rfl

end AgdaY

section AgdaFull

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- One complete alternating AGDA epoch along permutation pair `(τ, π)`. -/
def agdaEpoch {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (α β : ℝ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (z₀ : WithLp 2 (E₁ × E₂)) :
    WithLp 2 (E₁ × E₂) :=
  let x₁ := agdaXEpoch gx α p.1 (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2
  WithLp.toLp 2 (x₁, agdaYEpoch gy β p.2 x₁ (WithLp.ofLp z₀).2)

/-- Definitional equality for `agdaEpoch`. -/
theorem agdaEpoch_def {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (α β : ℝ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (z₀ : WithLp 2 (E₁ × E₂)) :
    agdaEpoch gx gy α β p z₀ =
      WithLp.toLp 2
        (agdaXEpoch gx α p.1 (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2,
          agdaYEpoch gy β p.2
            (agdaXEpoch gx α p.1 (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2)
            (WithLp.ofLp z₀).2) :=
  rfl

/-- `K`-epoch without-replacement AGDA run along schedule
`ps : Fin K → Perm (Fin n) × Perm (Fin n)`. -/
def agdaWorRun {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (α β : ℝ) :
    ∀ {K : ℕ}, (Fin K → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) →
      WithLp 2 (E₁ × E₂) → WithLp 2 (E₁ × E₂)
  | 0, _, z₀ => z₀
  | K + 1, ps, z₀ =>
      agdaEpoch gx gy α β (ps (Fin.last K)) (agdaWorRun gx gy α β (fun j ↦ ps j.castSucc) z₀)

/-- Zero-epoch `agdaWorRun` equals the initialization. -/
@[simp]
theorem agdaWorRun_zero {n : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (α β : ℝ)
    (ps : Fin 0 → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (z₀ : WithLp 2 (E₁ × E₂)) :
    agdaWorRun gx gy α β ps z₀ = z₀ :=
  rfl

/-- Successor-epoch recursion for `agdaWorRun`. -/
theorem agdaWorRun_succ {n K : ℕ} (gx : Fin n → WithLp 2 (E₁ × E₂) → E₁)
    (gy : Fin n → WithLp 2 (E₁ × E₂) → E₂) (α β : ℝ)
    (ps : Fin (K + 1) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) (z₀ : WithLp 2 (E₁ × E₂)) :
    agdaWorRun gx gy α β ps z₀ =
      agdaEpoch gx gy α β (ps (Fin.last K)) (agdaWorRun gx gy α β (fun j ↦ ps j.castSucc) z₀) :=
  rfl

end AgdaFull

end AgdaAlgorithms

/-! ### Reverse Operator Products, Summation by Parts, and Perturbation Bounds -/

section ReverseProducts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reverse-ordered product of continuous linear operators over `[a, b)`:
`revProd M a b = M (b - 1) ∘ ... ∘ M a` for `a ≤ b`, and `id` for `b ≤ a`. -/
def revProd (M : ℕ → E →L[ℝ] E) (a : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | b + 1 => if a ≤ b then (M b).comp (revProd M a b) else ContinuousLinearMap.id ℝ E

/-- Empty reverse product when `b ≤ a`. -/
theorem revProd_of_le (M : ℕ → E →L[ℝ] E) {a b : ℕ} (h : b ≤ a) :
    revProd M a b = ContinuousLinearMap.id ℝ E := by
  cases b with
  | zero => rfl
  | succ b =>
    have hlt : ¬ a ≤ b := by omega
    simp [revProd, hlt]

/-- Reverse product over `[a, a)` is the identity. -/
@[simp]
theorem revProd_self (M : ℕ → E →L[ℝ] E) (a : ℕ) :
    revProd M a a = ContinuousLinearMap.id ℝ E :=
  revProd_of_le M le_rfl

/-- Right-extension identity: `revProd M a (b + 1) = M b ∘ revProd M a b` for `a ≤ b`. -/
theorem revProd_succ_right (M : ℕ → E →L[ℝ] E) {a b : ℕ} (h : a ≤ b) :
    revProd M a (b + 1) = (M b).comp (revProd M a b) := by
  simp [revProd, h]

/-- Left-extension identity: `revProd M a b = revProd M (a + 1) b ∘ M a` for `a < b`. -/
theorem revProd_succ_left (M : ℕ → E →L[ℝ] E) {a b : ℕ} (h : a < b) :
    revProd M a b = (revProd M (a + 1) b).comp (M a) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hab : a = b
    · subst hab
      simp [revProd_succ_right M le_rfl]
    · have hlt : a < b := by omega
      rw [revProd_succ_right M hlt.le, revProd_succ_right M hlt, ih hlt,
        ContinuousLinearMap.comp_assoc]

/-- Submultiplicative operator norm bound for `revProd`. -/
theorem revProd_norm_le (M : ℕ → E →L[ℝ] E) (a b : ℕ) :
    ‖revProd M a b‖ ≤ ∏ t ∈ Finset.Ico a b, ‖M t‖ := by
  induction b with
  | zero =>
    simp [revProd_of_le M (Nat.zero_le a), ContinuousLinearMap.norm_id_le]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [revProd_succ_right M h, Finset.prod_Ico_succ_top h]
      calc ‖(M b).comp (revProd M a b)‖
          ≤ ‖M b‖ * ‖revProd M a b‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖M b‖ * ∏ t ∈ Finset.Ico a b, ‖M t‖ :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        _ = (∏ t ∈ Finset.Ico a b, ‖M t‖) * ‖M b‖ := mul_comm _ _
    · have hle : b + 1 ≤ a := by omega
      rw [revProd_of_le M hle, Finset.Ico_eq_empty (by omega), Finset.prod_empty]
      exact ContinuousLinearMap.norm_id_le

/-- Uniform operator norm bound `‖revProd M a b‖ ≤ C ^ (b - a)` when `‖M t‖ ≤ C`. -/
theorem revProd_norm_le_pow {M : ℕ → E →L[ℝ] E} {C : ℝ} {a b : ℕ}
    (hM : ∀ t, a ≤ t → t < b → ‖M t‖ ≤ C) :
    ‖revProd M a b‖ ≤ C ^ (b - a) := by
  calc ‖revProd M a b‖ ≤ ∏ t ∈ Finset.Ico a b, ‖M t‖ := revProd_norm_le M a b
    _ ≤ ∏ _t ∈ Finset.Ico a b, C :=
        Finset.prod_le_prod₀ (fun t _ ↦ norm_nonneg _) (fun t ht ↦ hM t (Finset.mem_Ico.1 ht).1
          (Finset.mem_Ico.1 ht).2)
    _ = C ^ (b - a) := by simp

/-- Perturbation bound for reverse products of `I + c • A t`:
`‖revProd (fun t ↦ id + c • A t) a b - id‖ ≤ (1 + |c| * l) ^ (b - a) - 1`. -/
theorem revProd_add_smul_sub_id_norm_le {A : ℕ → E →L[ℝ] E} {c l : ℝ} (hl : 0 ≤ l) {a b : ℕ}
    (hA : ∀ t, a ≤ t → t < b → ‖A t‖ ≤ l) :
    ‖revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • A t) a b -
        ContinuousLinearMap.id ℝ E‖ ≤ (1 + |c| * l) ^ (b - a) - 1 := by
  induction b with
  | zero =>
    rw [revProd_of_le _ (Nat.zero_le a), sub_self, norm_zero, Nat.zero_sub, pow_zero, sub_self]
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hih := ih (fun t ht1 ht2 ↦ hA t ht1 (Nat.lt_succ_of_lt ht2))
      set P := revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • A t) a b
      have hP_norm : ‖P‖ ≤ (1 + |c| * l) ^ (b - a) := by
        refine revProd_norm_le_pow fun t ht1 ht2 ↦ ?_
        calc ‖ContinuousLinearMap.id ℝ E + c • A t‖
            ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖c • A t‖ := norm_add_le _ _
          _ ≤ 1 + |c| * ‖A t‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
          _ ≤ 1 + |c| * l := by
              gcongr
              exact hA t ht1 (Nat.lt_succ_of_lt ht2)
      have hdecomp :
          revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • A t) a (b + 1) -
              ContinuousLinearMap.id ℝ E =
            (P - ContinuousLinearMap.id ℝ E) + c • ((A b).comp P) := by
        rw [revProd_succ_right _ hab]
        ext v
        simp [P]
        abel
      have hAb : ‖A b‖ ≤ l := hA b hab (Nat.lt_succ_self b)
      have hstep : ‖c • ((A b).comp P)‖ ≤ |c| * l * (1 + |c| * l) ^ (b - a) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |c| * ‖(A b).comp P‖ ≤ |c| * (‖A b‖ * ‖P‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
          _ ≤ |c| * (l * (1 + |c| * l) ^ (b - a)) := by
              gcongr
          _ = |c| * l * (1 + |c| * l) ^ (b - a) := by ring
      rw [hdecomp, Nat.succ_sub hab, pow_succ']
      calc ‖(P - ContinuousLinearMap.id ℝ E) + c • ((A b).comp P)‖
          ≤ ‖P - ContinuousLinearMap.id ℝ E‖ + ‖c • ((A b).comp P)‖ := norm_add_le _ _
        _ ≤ ((1 + |c| * l) ^ (b - a) - 1) + |c| * l * (1 + |c| * l) ^ (b - a) :=
            add_le_add hih hstep
        _ = (1 + |c| * l) * (1 + |c| * l) ^ (b - a) - 1 := by ring
    · have hle : b + 1 ≤ a := by omega
      rw [revProd_of_le _ hle, sub_self, norm_zero, Nat.sub_eq_zero_of_le hle, pow_zero, sub_self]

/-- Discrete summation by parts for operator-valued weights `a : ℕ → (E →L[ℝ] E)` and vector
summands `b : ℕ → E`. -/
theorem summation_by_parts_clm (a : ℕ → E →L[ℝ] E) (b : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, a j (b j) =
      a (n - 1) (∑ j ∈ Finset.range n, b j) -
        ∑ i ∈ Finset.range (n - 1), (a (i + 1) - a i) (∑ j ∈ Finset.range (i + 1), b j) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hih := ih hk
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [Finset.sum_range_succ (fun j ↦ a j (b j)) (k + 1), hih,
        Finset.sum_range_succ (fun i ↦ (a (i + 1) - a i) (∑ j ∈ Finset.range (i + 1), b j)) k,
        Finset.sum_range_succ b (k + 1), map_add, sub_apply]
      abel

/-- Reverse-product summation by parts for `M t = id + c • J t` (covering both `c = -α` for GDA
and `c = α` for PPM/AGDA-y). -/
theorem sum_revProd_add_smul_eq (J : ℕ → E →L[ℝ] E) (b : ℕ → E) (c : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n,
        revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • J t) (j + 1) n (b j) =
      (∑ j ∈ Finset.range n, b j) +
        c • ∑ i ∈ Finset.range (n - 1),
          revProd (fun t ↦ ContinuousLinearMap.id ℝ E + c • J t) (i + 2) n
            (J (i + 1) (∑ j ∈ Finset.range (i + 1), b j)) := by
  cases n with
  | zero => simp
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    let M : ℕ → E →L[ℝ] E := fun t ↦ ContinuousLinearMap.id ℝ E + c • J t
    have hsbp := summation_by_parts_clm (fun j ↦ revProd M (j + 1) (m + 1)) b hn
    simp only [Nat.add_sub_cancel, revProd_self, ContinuousLinearMap.id_apply] at hsbp
    rw [hsbp, sub_eq_add_neg, ← neg_one_smul ℝ, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.1 hi
    have hlt : i + 1 < m + 1 := Nat.succ_lt_succ him
    have hdiff :
        revProd M (i + 2) (m + 1) - revProd M (i + 1) (m + 1) =
          (-c) • ((revProd M (i + 2) (m + 1)).comp (J (i + 1))) := by
      rw [revProd_succ_left M hlt]
      ext v
      simp [M]
    rw [hdiff, smul_apply, ContinuousLinearMap.comp_apply, smul_smul, neg_one_mul, neg_neg]

end ReverseProducts

/-- Elementary geometric/binomial remainder bound used in Step 2 of GDA-RR/SO/AS and PPM-RR/SO/AS:
for `0 ≤ x` and `n * x ≤ 1 / 5`, `(1 + x) ^ n - 1 - n * x ≤ (5 / 4) * (n * x) ^ 2`. -/
theorem pow_one_add_sub_one_sub_mul_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hsmall : (n : ℝ) * x ≤ 1 / 5) :
    (1 + x) ^ n - 1 - (n : ℝ) * x ≤ (5 / 4 : ℝ) * ((n : ℝ) * x) ^ 2 := by
  have hexp : (1 + x) ^ n ≤ Real.exp ((n : ℝ) * x) := by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
  set t : ℝ := (n : ℝ) * x
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hx
  have ht1 : t ≤ 1 := by linarith
  have hbound : Real.exp t ≤ 1 + t + t ^ 2 := by
    have hq := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by omega)
    rw [abs_le] at hq
    have hsum : ∑ m ∈ Finset.range 2, t ^ m / (m.factorial : ℝ) = 1 + t := by
      simp [Finset.sum_range_succ]
    rw [hsum] at hq
    have hrem : |t| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) = (3 / 4 : ℝ) * t ^ 2 := by
      rw [abs_of_nonneg ht0]
      norm_num
      ring
    linarith [hq.2, hrem, sq_nonneg t]
  nlinarith [sq_nonneg t]

/-! ### Finite Uniform Expectation and Reversed Permutations -/

section UniformExpectation

/-- Expectation with respect to the uniform probability measure `ProbabilityTheory.uniformOn univ`
on a finite type `Ω` (equipped with its discrete σ-algebra `⊤`). -/
noncomputable def unifExpect {Ω : Type*} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Ω → F) : F :=
  let _ : MeasurableSpace Ω := ⊤
  ∫ ω, f ω ∂(ProbabilityTheory.uniformOn Set.univ)

/-- Evaluation of `unifExpect` as the normalized finite sum `(card Ω)⁻¹ • ∑ ω, f ω`. -/
theorem unifExpect_eq_average {Ω : Type*} [Fintype Ω] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : Ω → F) :
    unifExpect f = (Fintype.card Ω : ℝ)⁻¹ • ∑ ω : Ω, f ω := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  exact TauCeti.Probability.integral_uniformOn_univ f

/-- Real-valued `unifExpect` equals `(card Ω)⁻¹ * ∑ ω, f ω`. -/
theorem unifExpect_real_eq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    unifExpect f = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rw [unifExpect_eq_average, smul_eq_mul]

/-- `unifExpect` of a constant function on a nonempty finite type is that constant. -/
theorem unifExpect_const {Ω : Type*} [Finite Ω] [Nonempty Ω] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : F) :
    unifExpect (fun _ : Ω ↦ c) = c := by
  let _ := Fintype.ofFinite Ω
  rw [unifExpect_eq_average, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- Linearity of `unifExpect` under addition. -/
theorem unifExpect_add {Ω : Type*} [Finite Ω] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f g : Ω → F) :
    unifExpect (fun ω ↦ f ω + g ω) = unifExpect f + unifExpect g := by
  let _ := Fintype.ofFinite Ω
  simp only [unifExpect_eq_average, Finset.sum_add_distrib, smul_add]

/-- Linearity of `unifExpect` under scalar multiplication. -/
theorem unifExpect_const_smul {Ω : Type*} [Finite Ω] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : ℝ) (f : Ω → F) :
    unifExpect (fun ω ↦ c • f ω) = c • unifExpect f := by
  let _ := Fintype.ofFinite Ω
  rw [unifExpect_eq_average, unifExpect_eq_average, ← Finset.smul_sum, smul_comm]

/-- Linearity of real `unifExpect` under multiplication by a constant. -/
theorem unifExpect_const_mul {Ω : Type*} [Finite Ω] (c : ℝ) (f : Ω → ℝ) :
    unifExpect (fun ω ↦ c * f ω) = c * unifExpect f := by
  simpa [smul_eq_mul] using unifExpect_const_smul c f

/-- Linearity of `unifExpect` over finite sums. -/
theorem unifExpect_finset_sum {Ω ι : Type*} [Finite Ω] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (s : Finset ι) (f : ι → Ω → F) :
    unifExpect (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, unifExpect (f i) := by
  let _ := Fintype.ofFinite Ω
  simp only [unifExpect_eq_average, Finset.sum_comm (s := Finset.univ), Finset.smul_sum]

/-- Monotonicity of real-valued `unifExpect`. -/
theorem unifExpect_mono {Ω : Type*} [Finite Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    unifExpect f ≤ unifExpect g := by
  let _ := Fintype.ofFinite Ω
  rw [unifExpect_real_eq, unifExpect_real_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ h ω) (by positivity)

/-- Invariance of `unifExpect` under reindexing by a bijection `e : Ω₁ ≃ Ω₂`. -/
theorem unifExpect_comp_equiv {Ω₁ Ω₂ : Type*} [Finite Ω₁] [Finite Ω₂] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (e : Ω₁ ≃ Ω₂) (f : Ω₂ → F) :
    unifExpect (fun ω ↦ f (e ω)) = unifExpect f := by
  let _ := Fintype.ofFinite Ω₁
  let _ := Fintype.ofFinite Ω₂
  rw [unifExpect_eq_average, unifExpect_eq_average, Fintype.card_congr e, Equiv.sum_comp e f]

/-- Marginalization of `unifExpect` on a product `Fin K → S` to a single coordinate `k : Fin K`. -/
theorem unifExpect_eval_coord {K : ℕ} {S : Type*} [Finite S] [Nonempty S] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : Fin K) (g : S → F) :
    unifExpect (fun τs : Fin K → S ↦ g (τs k)) = unifExpect g := by
  classical
  let _ := Fintype.ofFinite S
  let e : (Fin K → S) ≃ S × ({j : Fin K // j ≠ k} → S) :=
    { toFun := fun f ↦ (f k, fun j ↦ f j.1)
      invFun := fun p j ↦ if h : j = k then p.1 else p.2 ⟨j, h⟩
      left_inv := fun f ↦ by
        funext j
        by_cases h : j = k
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨s, r⟩ ↦ by
        ext
        · simp
        · rename_i j
          simp [j.2] }
  have h1 : unifExpect (fun τs : Fin K → S ↦ g (τs k)) =
      unifExpect (fun p : S × ({j : Fin K // j ≠ k} → S) ↦ g p.1) := by
    simpa [e] using unifExpect_comp_equiv e (fun p : S × ({j : Fin K // j ≠ k} → S) ↦ g p.1)
  rw [h1, unifExpect_eq_average, unifExpect_eq_average, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  have hcard : (Fintype.card ({j : Fin K // j ≠ k} → S) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum,
    smul_smul]
  congr 1
  field_simp

/-- Law of iterated expectation splitting the last epoch off `Fin (K + 1) → S`. -/
theorem unifExpect_fin_succ {K : ℕ} {S : Type*} [Finite S] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : (Fin (K + 1) → S) → F) :
    unifExpect f =
      unifExpect (fun prev : Fin K → S ↦
        unifExpect (fun last : S ↦ f (Fin.snoc prev last))) := by
  let _ := Fintype.ofFinite S
  let e : (Fin K → S) × S ≃ (Fin (K + 1) → S) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun g ↦ (fun j ↦ g j.castSucc, g (Fin.last K))
      left_inv := fun ⟨prev, last⟩ ↦ by
        ext j
        · simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      right_inv := fun g ↦ by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j
          simp [Fin.snoc_castSucc] }
  rw [← unifExpect_comp_equiv e f]
  simp only [unifExpect_eq_average, e, Equiv.coe_fn_mk, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_inv]

/-- Reversed (transposed) permutation `revPerm τ i = τ (Fin.rev i)`, matching
`\tilde{\tau}(i) = \tau(n + 1 - i)` in PPM-RR/SO/AS. -/
def revPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans τ

/-- Evaluation of `revPerm`. -/
@[simp, grind =]
theorem revPerm_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    revPerm τ i = τ i.rev :=
  rfl

/-- `revPerm` is an involution on `Equiv.Perm (Fin n)`, hence a bijection preserving uniform law. -/
def revPermEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := revPerm
  invFun := revPerm
  left_inv τ := by
    ext i
    simp
  right_inv τ := by
    ext i
    simp

/-- `unifExpect` over `Equiv.Perm (Fin n)` is invariant under permutation reversal `revPerm`. -/
theorem unifExpect_revPerm {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Equiv.Perm (Fin n) → F) :
    unifExpect (fun τ : Equiv.Perm (Fin n) ↦ g (revPerm τ)) = unifExpect g :=
  unifExpect_comp_equiv (revPermEquiv n) g

end UniformExpectation

end Papers.arxiv_2206_02953
