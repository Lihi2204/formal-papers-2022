module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Abbasi, Ebrahim Bedeer, "Deep
   Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection",
   arXiv:2204.07569 (v1), https://arxiv.org/abs/2204.07569. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07569.BayesLLR

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# List Sphere Decoding (LSD), Candidate Pruning, and Approximate LLR

This module formalizes Section III.A of Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List
Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection"* (`arXiv:2204.07569v1`), under
standard Lean axioms.

Because the conditional Gaussian likelihood $p(\bm{y} \mid \bm{x})$ decreases monotonically in
the squared Euclidean distance $\|\bm{y} - \bm{H}\bm{a}(\bm{x})\|^2$, list sphere decoding (LSD)
restricts the exact a posteriori LLR sum over all $2^N$ lattice points $\bm{\mathcal{X}}$ to a
candidate list $\bm{\mathcal{L}}$ containing the $N_{\mathrm{L}}$ closest skewed lattice points
inside a hypersphere of radius $d$, reducing the per-block operation count from $O(2^N N^2)$ to
$O(N_{\mathrm{L}} N^2)$.

## Main declarations

* `Papers.arxiv_2204_07569.skewedLatticeDist`,
  `Papers.arxiv_2204_07569.skewedLatticeDistSq`,
  `Papers.arxiv_2204_07569.conditionalLikelihood_le_iff_distSq_ge`,
  `Papers.arxiv_2204_07569.conditionalLikelihood_le_iff_dist_ge`: Euclidean distance to a
  skewed lattice point and exact monotonicity equivalence with the Gaussian likelihood.
* `Papers.arxiv_2204_07569.sphereCandidates`,
  `Papers.arxiv_2204_07569.listMaxRadius`,
  `Papers.arxiv_2204_07569.closestCandidates`,
  `Papers.arxiv_2204_07569.skewedLatticeDist_le_of_mem_closestCandidates`,
  `Papers.arxiv_2204_07569.lsdUpdateList`,
  `Papers.arxiv_2204_07569.lsdUpdateList_discarded_ge`: hypersphere candidate set, list radius,
  canonical $N_{\mathrm{L}}$-closest subset extraction, and single-step LSD list-pruning update.
* `Papers.arxiv_2204_07569.listSetPos`,
  `Papers.arxiv_2204_07569.listSetNeg`,
  `Papers.arxiv_2204_07569.listBitPriorProb`,
  `Papers.arxiv_2204_07569.approxLLR`,
  `Papers.arxiv_2204_07569.approxLLR_univ_eq_posteriorLLR`,
  `Papers.arxiv_2204_07569.approxLLR_eq_unnormalized_log_ratio`: approximate LLR over a
  candidate list $\bm{\mathcal{L}}$ and exact recovery when $\bm{\mathcal{L}} = \bm{\mathcal{X}}$.
* `Papers.arxiv_2204_07569.exactLLROpCount`,
  `Papers.arxiv_2204_07569.approxLLROpCount`,
  `Papers.arxiv_2204_07569.approxLLROpCount_lt_exactLLROpCount`,
  `Papers.arxiv_2204_07569.complexity_example_arithmetic_discrepancy`: per-block operation
  counts $2^N N^2$ vs $N_{\mathrm{L}} N^2$, strict reduction for $N_{\mathrm{L}} < 2^N$, and
  verification of the Section III.A numerical illustrations.

## Source correspondence

* Section III.A (`main.tex`, lines 201–216, ): `skewedLatticeDist`,
  `skewedLatticeDistSq`, `conditionalLikelihood_le_iff_distSq_ge`, `sphereCandidates`,
  `listMaxRadius`, `closestCandidates`, `lsdUpdateList`, `listSetPos`, `listSetNeg`,
  `listBitPriorProb`, `approxLLR`, `approxLLR_univ_eq_posteriorLLR`, `exactLLROpCount`,
  `approxLLROpCount`, `approxLLROpCount_lt_exactLLROpCount`.

## Formalization Notes

See `README.md#formalization-notes` (Sections 3 and 4) for the arithmetic illustrations at
lines 202 and 215 and the empty-half-list boundary condition in .
-/

public section

noncomputable section

namespace Papers.arxiv_2204_07569

open Matrix Real
open scoped BigOperators

/-! ### 1. Skewed Lattice Distance and Exponential Monotonicity of Likelihood -/

/-- Euclidean distance $\|\bm{y} - \bm{H}\bm{a}(\bm{x})\|$ between received vector $\bm{y}$ and
skewed lattice point $\bm{H}\bm{a}(\bm{x})$. -/
def skewedLatticeDist {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) : ℝ :=
  ‖y - skewedLatticePoint H x‖

theorem skewedLatticeDist_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    skewedLatticeDist H y x = ‖y - skewedLatticePoint H x‖ := by rfl

@[simp, grind =]
theorem skewedLatticeDist_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    skewedLatticeDist H y x = ‖y - skewedLatticePoint H x‖ := by rfl

theorem skewedLatticeDist_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    0 ≤ skewedLatticeDist H y x :=
  norm_nonneg _

/-- Squared Euclidean distance $\|\bm{y} - \bm{H}\bm{a}(\bm{x})\|^2$ appearing in the Gaussian
likelihood . -/
def skewedLatticeDistSq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) : ℝ :=
  ‖y - skewedLatticePoint H x‖ ^ 2

theorem skewedLatticeDistSq_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    skewedLatticeDistSq H y x = ‖y - skewedLatticePoint H x‖ ^ 2 := by rfl

@[simp, grind =]
theorem skewedLatticeDistSq_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    skewedLatticeDistSq H y x = ‖y - skewedLatticePoint H x‖ ^ 2 := by rfl

theorem skewedLatticeDistSq_eq_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    skewedLatticeDistSq H y x = (skewedLatticeDist H y x) ^ 2 := by rfl

theorem skewedLatticeDistSq_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) :
    0 ≤ skewedLatticeDistSq H y x :=
  sq_nonneg _

theorem skewedLatticeDistSq_le_iff {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x : Fin N → Bool) {d : ℝ} (hd : 0 ≤ d) :
    skewedLatticeDistSq H y x ≤ d ^ 2 ↔ skewedLatticeDist H y x ≤ d := by
  rw [skewedLatticeDistSq_eq_sq, sq_le_sq₀ (skewedLatticeDist_nonneg H y x) hd]

theorem skewedLatticeDistSq_le_iff_dist_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (x₁ x₂ : Fin N → Bool) :
    skewedLatticeDistSq H y x₁ ≤ skewedLatticeDistSq H y x₂ ↔
      skewedLatticeDist H y x₁ ≤ skewedLatticeDist H y x₂ :=
  skewedLatticeDistSq_le_iff H y x₁ (skewedLatticeDist_nonneg H y x₂)

/-- Monotonicity of Gaussian conditional likelihood with respect to squared lattice distance:
for $\sigma \ne 0$, $p(\bm{y} \mid \bm{x}_1) \le p(\bm{y} \mid \bm{x}_2)$ if and only if
$\|\bm{y} - \bm{H}\bm{a}(\bm{x}_2)\|^2 \le \|\bm{y} - \bm{H}\bm{a}(\bm{x}_1)\|^2$. -/
theorem conditionalLikelihood_le_iff_distSq_ge {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (x₁ x₂ : Fin N → Bool) :
    conditionalLikelihood σ H y x₁ ≤ conditionalLikelihood σ H y x₂ ↔
      skewedLatticeDistSq H y x₂ ≤ skewedLatticeDistSq H y x₁ := by
  have hZ : 0 < (2 * Real.pi * σ ^ 2) ^ N := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  have hcoef : 0 < 1 / (2 * σ ^ 2) := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  rw [conditionalLikelihood_def, conditionalLikelihood_def, div_le_div_iff_of_pos_right hZ,
    Real.exp_le_exp, skewedLatticeDistSq_def, skewedLatticeDistSq_def]
  constructor <;> intro h <;> nlinarith

/-- Strict monotonicity of conditional likelihood with respect to squared lattice distance. -/
theorem conditionalLikelihood_lt_iff_distSq_gt {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (x₁ x₂ : Fin N → Bool) :
    conditionalLikelihood σ H y x₁ < conditionalLikelihood σ H y x₂ ↔
      skewedLatticeDistSq H y x₂ < skewedLatticeDistSq H y x₁ := by
  have hZ : 0 < (2 * Real.pi * σ ^ 2) ^ N := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  have hcoef : 0 < 1 / (2 * σ ^ 2) := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    positivity
  rw [conditionalLikelihood_def, conditionalLikelihood_def, div_lt_div_iff_of_pos_right hZ,
    Real.exp_lt_exp, skewedLatticeDistSq_def, skewedLatticeDistSq_def]
  constructor <;> intro h <;> nlinarith

/-- Distance form of likelihood monotonicity: closer skewed lattice points have higher Gaussian
likelihood. -/
theorem conditionalLikelihood_le_iff_dist_ge {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (x₁ x₂ : Fin N → Bool) :
    conditionalLikelihood σ H y x₁ ≤ conditionalLikelihood σ H y x₂ ↔
      skewedLatticeDist H y x₂ ≤ skewedLatticeDist H y x₁ :=
  (conditionalLikelihood_le_iff_distSq_ge hσ H y x₁ x₂).trans
    (skewedLatticeDistSq_le_iff_dist_le H y x₂ x₁)

/-! ### 2. Sphere Candidate Sets, List Radii, Closest Selection, and LSD Pruning -/

/-- Hypersphere candidate set $\mathrm{LSD}(\bm{H}, \bm{y}, d) = \{\bm{x} \in \bm{\mathcal{X}}
\mid \|\bm{y} - \bm{H}\bm{a}(\bm{x})\| \le d\}$ of skewed lattice points within radius $d$
around $\bm{y}$. -/
def sphereCandidates {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d : ℝ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun x ↦ skewedLatticeDist H y x ≤ d

theorem sphereCandidates_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (d : ℝ) :
    sphereCandidates H y d = Finset.univ.filter fun x ↦ skewedLatticeDist H y x ≤ d := by rfl

@[simp, grind =]
theorem mem_sphereCandidates_iff {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N)} {d : ℝ} {x : Fin N → Bool} :
    x ∈ sphereCandidates H y d ↔ skewedLatticeDist H y x ≤ d := by
  simp only [sphereCandidates_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sphereCandidates_mono {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    sphereCandidates H y d₁ ⊆ sphereCandidates H y d₂ := by
  intro x hx
  rw [mem_sphereCandidates_iff] at hx ⊢
  exact hx.trans hd

theorem sphereCandidates_empty_of_neg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {d : ℝ} (hd : d < 0) :
    sphereCandidates H y d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sphereCandidates_iff] at hx
  exact not_lt_of_ge (hx.trans' (skewedLatticeDist_nonneg H y x)) hd

theorem sphereCandidates_eq_univ_of_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {d : ℝ} (hd : ∀ x : Fin N → Bool, skewedLatticeDist H y x ≤ d) :
    sphereCandidates H y d = Finset.univ := by
  ext x
  simp only [mem_sphereCandidates_iff, Finset.mem_univ, iff_true]
  exact hd x

theorem exists_radius_sphereCandidates_eq_univ {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ∃ R : ℝ, 0 ≤ R ∧ sphereCandidates H y R = Finset.univ := by
  have hne : (Finset.univ : Finset (Fin N → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  let R : ℝ := Finset.univ.sup' hne (skewedLatticeDist H y)
  refine ⟨R, ?_, sphereCandidates_eq_univ_of_le H y fun x ↦ Finset.le_sup' (skewedLatticeDist H y)
    (Finset.mem_univ x)⟩
  exact (skewedLatticeDist_nonneg H y (fun _ ↦ false)).trans
    (Finset.le_sup' (skewedLatticeDist H y) (Finset.mem_univ _))

/-- Maximum Euclidean distance from $\bm{y}$ among points in a candidate list $\bm{\mathcal{L}}$,
corresponding to the training target radius $R^{(i)}$ and the updated LSD sphere radius (defaulting
to `0` when $\bm{\mathcal{L}}$ is empty). -/
def listMaxRadius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (L : Finset (Fin N → Bool)) : ℝ :=
  if h : L.Nonempty then L.sup' h (skewedLatticeDist H y) else 0

theorem listMaxRadius_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (L : Finset (Fin N → Bool)) :
    listMaxRadius H y L = if h : L.Nonempty then L.sup' h (skewedLatticeDist H y) else 0 := by rfl

@[simp]
theorem listMaxRadius_empty {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    listMaxRadius H y ∅ = 0 := by
  simp [listMaxRadius]

theorem listMaxRadius_of_nonempty {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {L : Finset (Fin N → Bool)} (hL : L.Nonempty) :
    listMaxRadius H y L = L.sup' hL (skewedLatticeDist H y) := by
  simp [listMaxRadius_def, hL]

theorem listMaxRadius_nonneg {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (L : Finset (Fin N → Bool)) :
    0 ≤ listMaxRadius H y L := by
  by_cases hL : L.Nonempty
  · rw [listMaxRadius_of_nonempty H y hL]
    obtain ⟨x, hx⟩ := hL
    exact (skewedLatticeDist_nonneg H y x).trans (Finset.le_sup' (skewedLatticeDist H y) hx)
  · simp [listMaxRadius, hL]

theorem skewedLatticeDist_le_listMaxRadius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {L : Finset (Fin N → Bool)} {x : Fin N → Bool}
    (hx : x ∈ L) :
    skewedLatticeDist H y x ≤ listMaxRadius H y L := by
  have hL : L.Nonempty := ⟨x, hx⟩
  rw [listMaxRadius_of_nonempty H y hL]
  exact Finset.le_sup' (skewedLatticeDist H y) hx

theorem exists_mem_skewedLatticeDist_eq_listMaxRadius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {L : Finset (Fin N → Bool)} (hL : L.Nonempty) :
    ∃ x ∈ L, skewedLatticeDist H y x = listMaxRadius H y L := by
  rw [listMaxRadius_of_nonempty H y hL]
  obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hL (skewedLatticeDist H y)
  exact ⟨x, hx, hxeq.symm⟩

theorem listMaxRadius_mono {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {L₁ L₂ : Finset (Fin N → Bool)} (h₁ : L₁.Nonempty)
    (hsub : L₁ ⊆ L₂) :
    listMaxRadius H y L₁ ≤ listMaxRadius H y L₂ := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_skewedLatticeDist_eq_listMaxRadius H y h₁
  rw [← hxeq]
  exact skewedLatticeDist_le_listMaxRadius H y (hsub hx)

theorem subset_sphereCandidates_listMaxRadius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (L : Finset (Fin N → Bool)) :
    L ⊆ sphereCandidates H y (listMaxRadius H y L) := by
  intro x hx
  rw [mem_sphereCandidates_iff]
  exact skewedLatticeDist_le_listMaxRadius H y hx

theorem le_card_sphereCandidates_listMaxRadius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (L : Finset (Fin N → Bool)) :
    L.card ≤ (sphereCandidates H y (listMaxRadius H y L)).card :=
  Finset.card_le_card (subset_sphereCandidates_listMaxRadius H y L)

/-- Canonical integer binary encoding of a bit vector `x : Fin N → Bool` used as a
deterministic tie-breaker when sorting lattice candidates by distance. -/
def bitVecCode {N : ℕ} (x : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if x i then 2 ^ i.1 else 0

private lemma bitVecCode_lt_two_pow {N : ℕ} (x : Fin N → Bool) : bitVecCode x < 2 ^ N := by
  induction N with
  | zero =>
    simp [bitVecCode]
  | succ N ih =>
    have hsum : bitVecCode x =
        (∑ i : Fin N, if x i.castSucc then 2 ^ i.1 else 0) +
          (if x (Fin.last N) then 2 ^ N else 0) := by
      simp [bitVecCode, Fin.sum_univ_castSucc]
    rw [hsum]
    have hlt := ih (fun i ↦ x i.castSucc)
    dsimp [bitVecCode] at hlt
    cases x (Fin.last N) <;> simp [pow_succ] <;> omega

private lemma bitVecCode_mod_two_pow {N : ℕ} (x : Fin (N + 1) → Bool) :
    bitVecCode x % 2 ^ N = bitVecCode (fun i : Fin N ↦ x i.castSucc) ∧
      bitVecCode x / 2 ^ N = if x (Fin.last N) then 1 else 0 := by
  have hsum : bitVecCode x =
      bitVecCode (fun i : Fin N ↦ x i.castSucc) +
        (if x (Fin.last N) then 2 ^ N else 0) := by
    simp [bitVecCode, Fin.sum_univ_castSucc]
  have hlt : bitVecCode (fun i : Fin N ↦ x i.castSucc) < 2 ^ N := bitVecCode_lt_two_pow _
  rw [hsum]
  cases x (Fin.last N)
  · simp [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  · simp only [↓reduceIte, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, true_and]
    calc (bitVecCode (fun i : Fin N ↦ x i.castSucc) + 2 ^ N) / 2 ^ N
        = (bitVecCode (fun i : Fin N ↦ x i.castSucc) + 2 ^ N * 1) / 2 ^ N := by rw [mul_one]
      _ = bitVecCode (fun i : Fin N ↦ x i.castSucc) / 2 ^ N + 1 :=
          Nat.add_mul_div_left _ 1 (Nat.pow_pos (by decide : 0 < 2))
      _ = 1 := by rw [Nat.div_eq_of_lt hlt, zero_add]

private lemma bitVecCode_injective {N : ℕ} : Function.Injective (bitVecCode (N := N)) := by
  induction N with
  | zero =>
    intro x₁ x₂ _
    ext i
    exact i.elim0
  | succ N ih =>
    intro x₁ x₂ h
    have hm₁ := bitVecCode_mod_two_pow x₁
    have hm₂ := bitVecCode_mod_two_pow x₂
    have hmod : bitVecCode (fun i : Fin N ↦ x₁ i.castSucc) =
        bitVecCode (fun i : Fin N ↦ x₂ i.castSucc) := by
      rw [← hm₁.1, ← hm₂.1, h]
    have hdiv : (if x₁ (Fin.last N) then 1 else 0) = if x₂ (Fin.last N) then 1 else 0 := by
      rw [← hm₁.2, ← hm₂.2, h]
    have hinit : ∀ i : Fin N, x₁ i.castSucc = x₂ i.castSucc := fun i ↦ congr_fun (ih hmod) i
    have hlast : x₁ (Fin.last N) = x₂ (Fin.last N) := by
      cases h1 : x₁ (Fin.last N) <;> cases h2 : x₂ (Fin.last N) <;> simp_all
    ext i
    refine Fin.lastCases hlast hinit i

/-- Distance-first, lexicographic tie-broken linear preorder comparator on `Fin N → Bool`. -/
def distRel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (a b : Fin N → Bool) : Prop :=
  skewedLatticeDist H y a < skewedLatticeDist H y b ∨
    (skewedLatticeDist H y a = skewedLatticeDist H y b ∧ bitVecCode a ≤ bitVecCode b)

/-- Classical decidability instance for `distRel`. -/
local instance instDecidableDistRel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : DecidableRel (distRel H y) :=
  Classical.decRel _

local instance instIsTransDistRel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : IsTrans (Fin N → Bool) (distRel H y) where
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hbc with hbc | ⟨hbc1, hbc2⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hbc1 ▸ hab)
    · exact Or.inl (hab1 ▸ hbc)
    · exact Or.inr ⟨hab1.trans hbc1, hab2.trans hbc2⟩

local instance instAntisymmDistRel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : Std.Antisymm (distRel H y) where
  antisymm a b hab hba := by
    rcases hab with hab | ⟨hab1, hab2⟩ <;> rcases hba with hba | ⟨hba1, hba2⟩
    · exact absurd (hab.trans hba) (lt_irrefl _)
    · exact absurd (hba1 ▸ hab) (lt_irrefl _)
    · exact absurd (hab1 ▸ hba) (lt_irrefl _)
    · exact bitVecCode_injective (le_antisymm hab2 hba2)

local instance instTotalDistRel {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : Std.Total (distRel H y) where
  total a b := by
    rcases lt_trichotomy (skewedLatticeDist H y a) (skewedLatticeDist H y b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (bitVecCode a) (bitVecCode b) with hc | hc
      · exact Or.inl (Or.inr ⟨heq, hc⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hc⟩)
    · exact Or.inr (Or.inl hgt)

private lemma distRel_dist_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {y : EuclideanSpace ℝ (Fin N)} {a b : Fin N → Bool} (h : distRel H y a b) :
    skewedLatticeDist H y a ≤ skewedLatticeDist H y b := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Canonical extraction of the `min L.card N_L` closest lattice points to $\bm{y}$ from a
candidate list $\bm{\mathcal{L}}$ (corresponding to $\bm{\mathcal{L}}(1:N_{\mathrm{L}})$ in
Algorithm 1), breaking distance ties deterministically by `bitVecCode`. -/
def closestCandidates {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool)) :
    Finset (Fin N → Bool) :=
  ((L.sort (distRel H y)).take N_L).toFinset

theorem closestCandidates_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool)) :
    closestCandidates H y N_L L = ((L.sort (distRel H y)).take N_L).toFinset := by rfl

theorem closestCandidates_subset {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool)) :
    closestCandidates H y N_L L ⊆ L := by
  intro x hx
  rw [closestCandidates_def, List.mem_toFinset] at hx
  exact (Finset.mem_sort (distRel H y)).mp (List.mem_of_mem_take hx)

@[simp]
theorem card_closestCandidates {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool)) :
    (closestCandidates H y N_L L).card = min L.card N_L := by
  rw [closestCandidates_def, List.toFinset_card_of_nodup ((L.sort_nodup (distRel H y)).take),
    List.length_take, Finset.length_sort, Nat.min_comm]

theorem card_closestCandidates_of_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {N_L : ℕ} {L : Finset (Fin N → Bool)} (h : N_L ≤ L.card) :
    (closestCandidates H y N_L L).card = N_L := by
  rw [card_closestCandidates, min_eq_right h]

/-- Every selected point in `closestCandidates H y N_L L` is at least as close to $\bm{y}$ as
every rejected point in `L \ closestCandidates H y N_L L`. -/
theorem skewedLatticeDist_le_of_mem_closestCandidates {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    {u v : Fin N → Bool} (hu : u ∈ closestCandidates H y N_L L) (hv : v ∈ L)
    (hv_not : v ∉ closestCandidates H y N_L L) :
    skewedLatticeDist H y u ≤ skewedLatticeDist H y v := by
  let s : List (Fin N → Bool) := L.sort (distRel H y)
  have hu_take : u ∈ s.take N_L := by
    simpa [closestCandidates_def, s] using hu
  have hv_mem : v ∈ s := (Finset.mem_sort (distRel H y)).mpr hv
  have hv_not_take : v ∉ s.take N_L := by
    simpa [closestCandidates_def, s] using hv_not
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hu_take
  rw [List.length_take] at hi_len
  have hi_s : i < s.length := lt_of_lt_of_le hi_len (min_le_right N_L s.length)
  have hi_N : i < N_L := lt_of_lt_of_le hi_len (min_le_left N_L s.length)
  have hsi : s[i] = u := by
    simpa [List.getElem_take] using hi_eq
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hv_mem
  have hij : i < j := by
    by_contra hji
    push Not at hji
    have hj_take_len : j < (s.take N_L).length := by
      rw [List.length_take]
      exact lt_min (lt_of_le_of_lt hji hi_N) hj_len
    have htake : (s.take N_L)[j]'hj_take_len = s[j]'hj_len := List.getElem_take
    have hj_in_take : v ∈ s.take N_L := by
      rw [← hj_eq, ← htake]
      exact List.getElem_mem _
    exact hv_not_take hj_in_take
  have hrel : distRel H y (s.get ⟨i, hi_s⟩) (s.get ⟨j, hj_len⟩) :=
    (L.pairwise_sort (distRel H y)).rel_get_of_le (Fin.le_def.mpr hij.le)
  have hsi' : s.get ⟨i, hi_s⟩ = u := hsi
  have hsj' : s.get ⟨j, hj_len⟩ = v := hj_eq
  rw [hsi', hsj'] at hrel
  exact distRel_dist_le hrel

/-- Single-step LSD list-pruning insertion from Section III.A: inserts candidate `x` into `L` and,
if the list size exceeds capacity `N_L`, drops a furthest candidate from `y` so at most `N_L`
points remain. -/
def lsdUpdateList {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) : Finset (Fin N → Bool) :=
  let L' := insert x L
  if L'.card ≤ N_L then L' else closestCandidates H y N_L L'

theorem lsdUpdateList_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) :
    lsdUpdateList H y N_L L x =
      if (insert x L).card ≤ N_L then insert x L
      else closestCandidates H y N_L (insert x L) := by rfl

theorem lsdUpdateList_subset {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) :
    lsdUpdateList H y N_L L x ⊆ insert x L := by
  rw [lsdUpdateList_def]
  split_ifs
  · exact Finset.Subset.rfl
  · exact closestCandidates_subset H y N_L (insert x L)

theorem card_lsdUpdateList {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) :
    (lsdUpdateList H y N_L L x).card = min (insert x L).card N_L := by
  rw [lsdUpdateList_def]
  split_ifs with h
  · exact (min_eq_left h).symm
  · rw [card_closestCandidates]

theorem listMaxRadius_lsdUpdateList_le_insert {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) :
    listMaxRadius H y (lsdUpdateList H y N_L L x) ≤ listMaxRadius H y (insert x L) := by
  by_cases hne : (lsdUpdateList H y N_L L x).Nonempty
  · exact listMaxRadius_mono H y hne (lsdUpdateList_subset H y N_L L x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, listMaxRadius_empty]
    exact listMaxRadius_nonneg H y (insert x L)

theorem listMaxRadius_lsdUpdateList_le_of_le {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    {x : Fin N → Bool} (hx : skewedLatticeDist H y x ≤ listMaxRadius H y L) :
    listMaxRadius H y (lsdUpdateList H y N_L L x) ≤ listMaxRadius H y L := by
  refine (listMaxRadius_lsdUpdateList_le_insert H y N_L L x).trans ?_
  by_cases hne : (insert x L).Nonempty
  · obtain ⟨u, hu, hu_eq⟩ := exists_mem_skewedLatticeDist_eq_listMaxRadius H y hne
    rw [← hu_eq]
    rcases Finset.mem_insert.mp hu with rfl | huL
    · exact hx
    · exact skewedLatticeDist_le_listMaxRadius H y huL
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, listMaxRadius_empty]
    exact listMaxRadius_nonneg H y L

theorem lsdUpdateList_discarded_ge {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (N_L : ℕ) (L : Finset (Fin N → Bool))
    (x : Fin N → Bool) {u v : Fin N → Bool} (hu : u ∈ lsdUpdateList H y N_L L x)
    (hv : v ∈ insert x L) (hv_not : v ∉ lsdUpdateList H y N_L L x) :
    skewedLatticeDist H y u ≤ skewedLatticeDist H y v := by
  rw [lsdUpdateList_def] at hu hv_not
  split_ifs at hu hv_not with h
  · exact absurd hv hv_not
  · exact skewedLatticeDist_le_of_mem_closestCandidates H y N_L (insert x L) hu hv hv_not

/-! ### 3. Approximate LLR on Candidate List (Equation (12)) and Complexity Counts -/

/-- Positive candidate-list half-set
$\bm{\mathcal{L}}_{k,+1} = \{\bm{x} \in \bm{\mathcal{L}} \mid x_k = +1\}$. -/
def listSetPos {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) : Finset (Fin N → Bool) :=
  L.filter fun x ↦ x k = true

theorem listSetPos_def {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) :
    listSetPos L k = L.filter fun x ↦ x k = true := by rfl

@[simp, grind =]
theorem mem_listSetPos_iff {N : ℕ} {L : Finset (Fin N → Bool)} {k : Fin N} {x : Fin N → Bool} :
    x ∈ listSetPos L k ↔ x ∈ L ∧ x k = true := by
  simp [listSetPos]

/-- Negative candidate-list half-set
$\bm{\mathcal{L}}_{k,-1} = \{\bm{x} \in \bm{\mathcal{L}} \mid x_k = -1\}$. -/
def listSetNeg {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) : Finset (Fin N → Bool) :=
  L.filter fun x ↦ x k = false

theorem listSetNeg_def {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) :
    listSetNeg L k = L.filter fun x ↦ x k = false := by rfl

@[simp, grind =]
theorem mem_listSetNeg_iff {N : ℕ} {L : Finset (Fin N → Bool)} {k : Fin N} {x : Fin N → Bool} :
    x ∈ listSetNeg L k ↔ x ∈ L ∧ x k = false := by
  simp [listSetNeg]

@[simp]
theorem listSetPos_univ {N : ℕ} (k : Fin N) :
    listSetPos (Finset.univ : Finset (Fin N → Bool)) k = bpskSetPos k := by
  rw [listSetPos_def, bpskSetPos_def]

@[simp]
theorem listSetNeg_univ {N : ℕ} (k : Fin N) :
    listSetNeg (Finset.univ : Finset (Fin N → Bool)) k = bpskSetNeg k := by
  rw [listSetNeg_def, bpskSetNeg_def]

theorem listSetPos_disjoint_listSetNeg {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) :
    Disjoint (listSetPos L k) (listSetNeg L k) := by
  rw [listSetPos_def, listSetNeg_def, Finset.disjoint_filter]
  intro x _ h1 h2
  rw [h1] at h2
  cases h2

@[simp]
theorem listSetPos_union_listSetNeg {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) :
    listSetPos L k ∪ listSetNeg L k = L := by
  ext x
  simp only [Finset.mem_union, mem_listSetPos_iff, mem_listSetNeg_iff]
  cases x k <;> simp

theorem card_listSetPos_add_card_listSetNeg {N : ℕ} (L : Finset (Fin N → Bool)) (k : Fin N) :
    (listSetPos L k).card + (listSetNeg L k).card = L.card := by
  rw [← Finset.card_union_of_disjoint (listSetPos_disjoint_listSetNeg L k),
    listSetPos_union_listSetNeg]

/-- Empirical bit prior probability $P_{\bm{\mathcal{L}}}(x_j = 1) = |\bm{\mathcal{L}}_{j,+1}| /
|\bm{\mathcal{L}}|$ induced by restricting counts to the candidate list $\bm{\mathcal{L}}$
(Section III.A). -/
def listBitPriorProb {N : ℕ} (L : Finset (Fin N → Bool)) (j : Fin N) : ℝ :=
  ((listSetPos L j).card : ℝ) / (L.card : ℝ)

theorem listBitPriorProb_def {N : ℕ} (L : Finset (Fin N → Bool)) (j : Fin N) :
    listBitPriorProb L j = ((listSetPos L j).card : ℝ) / (L.card : ℝ) := by rfl

@[simp, grind =]
theorem listBitPriorProb_apply {N : ℕ} (L : Finset (Fin N → Bool)) (j : Fin N) :
    listBitPriorProb L j = ((listSetPos L j).card : ℝ) / (L.card : ℝ) := by rfl

theorem listBitPriorProb_univ {N : ℕ} (j : Fin N) :
    listBitPriorProb (Finset.univ : Finset (Fin N → Bool)) j = 1 / 2 := by
  have hN : 1 ≤ N := Fin.pos j
  rw [listBitPriorProb_def, listSetPos_univ, card_bpskSetPos, Finset.card_univ,
    card_bpskCandidateSpace]
  have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have hne : (2 : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [hpow]
  field_simp [hne]

theorem listBitPriorProb_mem_Ioo {N : ℕ} {L : Finset (Fin N → Bool)} {j : Fin N}
    (hpos : (listSetPos L j).Nonempty) (hneg : (listSetNeg L j).Nonempty) :
    0 < listBitPriorProb L j ∧ listBitPriorProb L j < 1 := by
  have hpos_pos : 0 < ((listSetPos L j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hpos)
  have hneg_pos : 0 < ((listSetNeg L j).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hneg)
  have hsum : ((listSetPos L j).card : ℝ) + ((listSetNeg L j).card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast card_listSetPos_add_card_listSetNeg L j
  have hL_pos : 0 < (L.card : ℝ) := by linarith
  rw [listBitPriorProb_def]
  exact ⟨div_pos hpos_pos hL_pos, (div_lt_one hL_pos).mpr (by linarith)⟩

theorem priorLLR_listBitPriorProb_eq_log_card_div {N : ℕ} {L : Finset (Fin N → Bool)}
    {j : Fin N} (hL : L.Nonempty) :
    priorLLR (listBitPriorProb L) j =
      Real.log (((listSetPos L j).card : ℝ) / ((listSetNeg L j).card : ℝ)) := by
  have hL_ne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hL).ne'
  have hsum : ((listSetPos L j).card : ℝ) + ((listSetNeg L j).card : ℝ) = (L.card : ℝ) := by
    exact_mod_cast card_listSetPos_add_card_listSetNeg L j
  have h1 : 1 - listBitPriorProb L j = ((listSetNeg L j).card : ℝ) / (L.card : ℝ) := by
    rw [listBitPriorProb_def, one_sub_div hL_ne, ← hsum, add_sub_cancel_left]
  rw [priorLLR_def, h1, listBitPriorProb_def, div_div_div_cancel_right₀ hL_ne]

/-- **Equation (12)**: approximate a posteriori log-likelihood ratio
$\tilde{L}_D(x_k \mid \bm{y})$ computed over a candidate list $\bm{\mathcal{L}}$ with list-level
prior probabilities $p_{\bm{\mathcal{L}}}$,
$$\tilde{L}_D(x_k \mid \bm{y}) = \tilde{L}_A(x_k) + \ln \frac{
  \sum_{\bm{x} \in \bm{\mathcal{L}}_{k,+1}} p(\bm{y} \mid \bm{x})
    \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} \tilde{L}_A(x_j)\right)}{
  \sum_{\bm{x} \in \bm{\mathcal{L}}_{k,-1}} p(\bm{y} \mid \bm{x})
    \exp\left(\sum_{j \in \mathcal{J}_{k,\bm{x}}} \tilde{L}_A(x_j)\right)}.$$ -/
def approxLLR {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ)
    (L : Finset (Fin N → Bool)) (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) : ℝ :=
  priorLLR pL k +
    Real.log
      ((∑ x ∈ listSetPos L k,
          conditionalLikelihood σ H y x *
            Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)) /
        (∑ x ∈ listSetNeg L k,
          conditionalLikelihood σ H y x *
            Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)))

theorem approxLLR_def {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ)
    (L : Finset (Fin N → Bool)) (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    approxLLR σ H pL L y k =
      priorLLR pL k +
        Real.log
          ((∑ x ∈ listSetPos L k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)) /
            (∑ x ∈ listSetNeg L k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j))) := by rfl

@[simp, grind =]
theorem approxLLR_apply {N : ℕ} (σ : ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ)
    (L : Finset (Fin N → Bool)) (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    approxLLR σ H pL L y k =
      priorLLR pL k +
        Real.log
          ((∑ x ∈ listSetPos L k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)) /
            (∑ x ∈ listSetNeg L k,
              conditionalLikelihood σ H y x *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j))) := by rfl

/-- When the candidate list covers the full BPSK lattice $\bm{\mathcal{L}} = \bm{\mathcal{X}}$,
the approximate LLR coincides exactly with the Bayes posterior LLR. -/
theorem approxLLR_univ_eq_posteriorLLR {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) {p : Fin N → ℝ} (hp : ∀ j : Fin N, 0 < p j ∧ p j < 1)
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    approxLLR σ H p Finset.univ y k = posteriorLLR σ H p y k := by
  rw [approxLLR_def, listSetPos_univ, listSetNeg_univ,
    ← posteriorLLR_eq_priorLLR_add_log_ratio hσ H hp y k]

/-- Using empirical list priors on $\bm{\mathcal{L}} = \bm{\mathcal{X}}$ recovers the exact
uniform-prior posterior LLR. -/
theorem approxLLR_univ_empirical_eq_posteriorLLR {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    approxLLR σ H (listBitPriorProb Finset.univ) Finset.univ y k =
      posteriorLLR σ H (fun _ : Fin N ↦ (1 / 2 : ℝ)) y k := by
  have hprob : listBitPriorProb (Finset.univ : Finset (Fin N → Bool)) = fun _ ↦ (1 / 2 : ℝ) := by
    ext j; exact listBitPriorProb_univ j
  rw [hprob]
  exact approxLLR_univ_eq_posteriorLLR hσ H (fun _ ↦ by norm_num) y k

/-- Cancellation of the Gaussian normalization factor $(2\pi\sigma^2)^N$ in Equation (12). -/
theorem approxLLR_eq_unnormalized_log_ratio {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (H : Matrix (Fin N) (Fin N) ℝ) (pL : Fin N → ℝ) (L : Finset (Fin N → Bool))
    (y : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    approxLLR σ H pL L y k =
      priorLLR pL k +
        Real.log
          ((∑ x ∈ listSetPos L k,
              Real.exp (-(1 / (2 * σ ^ 2)) * skewedLatticeDistSq H y x) *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)) /
            (∑ x ∈ listSetNeg L k,
              Real.exp (-(1 / (2 * σ ^ 2)) * skewedLatticeDistSq H y x) *
                Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j))) := by
  rw [approxLLR_def]
  congr 2
  set Z : ℝ := (2 * Real.pi * σ ^ 2) ^ N
  have hZ : Z ≠ 0 := by have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ; positivity
  have hscale (S : Finset (Fin N → Bool)) :
      (∑ x ∈ S, conditionalLikelihood σ H y x *
        Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j)) =
      Z⁻¹ * ∑ x ∈ S,
        Real.exp (-(1 / (2 * σ ^ 2)) * skewedLatticeDistSq H y x) *
          Real.exp (∑ j ∈ activeOtherIndices k x, priorLLR pL j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [conditionalLikelihood_def, skewedLatticeDistSq_def]; dsimp [Z]; ring
  rw [hscale (listSetPos L k), hscale (listSetNeg L k), mul_div_mul_left _ _ (inv_ne_zero hZ)]

/-- Exact LLR operation-count model $2^N N^2$ (Section III.A, line 202). -/
def exactLLROpCount (N : ℕ) : ℕ := 2 ^ N * N ^ 2

theorem exactLLROpCount_def (N : ℕ) : exactLLROpCount N = 2 ^ N * N ^ 2 := by rfl

/-- Approximate LLR operation-count model $N_{\mathrm{L}} N^2$ (Section III.A, line 215). -/
def approxLLROpCount (N_L N : ℕ) : ℕ := N_L * N ^ 2

theorem approxLLROpCount_def (N_L N : ℕ) : approxLLROpCount N_L N = N_L * N ^ 2 := by rfl

/-- Complexity reduction from exact LLR to list-based LLR: for $N > 0$ and $N_{\mathrm{L}} <
2^N$, `approxLLROpCount N_L N < exactLLROpCount N`. -/
theorem approxLLROpCount_lt_exactLLROpCount {N_L N : ℕ} (hN : 0 < N) (hNL : N_L < 2 ^ N) :
    approxLLROpCount N_L N < exactLLROpCount N := by
  rw [approxLLROpCount_def, exactLLROpCount_def]
  exact Nat.mul_lt_mul_of_pos_right hNL (sq_pos_of_pos hN)

/-- Concrete Section III.A complexity benchmark ($N = 25$, $N_{\mathrm{L}} = 32$). -/
theorem approxLLROpCount_benchmark_thirty_two_twenty_five :
    approxLLROpCount 32 25 = 20000 ∧ approxLLROpCount 32 25 < exactLLROpCount 25 := by
  refine ⟨by norm_num [approxLLROpCount], approxLLROpCount_lt_exactLLROpCount (by norm_num) ?_⟩
  norm_num

/-- Arithmetic check for the Section III.A complexity illustrations (`main.tex`, lines 202 and
215): $25 \cdot 2^{25} < 10^9$ whereas $2^{25} \cdot 25^2 = 20{,}971{,}520{,}000$; and for
$N_{\mathrm{L}} = 32, N = 25$, $32 \cdot 25^2 = 20{,}000$ while $25 \cdot 25^2 = 15{,}625$. -/
theorem complexity_example_arithmetic_discrepancy :
    (exactLLROpCount 25 = 20971520000 ∧ 25 * 2 ^ 25 < 10 ^ 9) ∧
      (approxLLROpCount 32 25 = 20000 ∧ 25 * 25 ^ 2 = 15625) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num [exactLLROpCount, approxLLROpCount]

end Papers.arxiv_2204_07569
