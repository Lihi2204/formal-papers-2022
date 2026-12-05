/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.NonlinearCutOperator

/-!
# Contraction Mappings and Local Resolution of the Interior Backus Problem

This module formalizes Section 4.3 (`main.tex`, lines 1913–2041) and the main result
**Theorem 1.1** (, `main.tex`, lines 275–311) of Kan–Magnanini–Onodera:

* `Papers.arxiv_2212_00413.backusFixedPtOp`: the fixed-point operator
  $\Psi_g[\varphi] = \tfrac{1}{2}(g^2 - 1 - \mathcal{T}[\varphi])$ on
  $C^{1+\alpha}_{\mathrm{even}}(\overline{B})$.
* `Papers.arxiv_2212_00413.backusCutFixedPtOp`: the modified fixed-point operator
  $\tilde{\Psi}_{g,h}[\varphi] = \tfrac{1}{2}(g^2 - 1 - \tilde{\mathcal{T}}_h[\varphi])$ on
  $C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$.
* `Papers.arxiv_2212_00413.backusFixedPtSet`,
  `Papers.arxiv_2212_00413.backusCutFixedPtSet`: the closed balls $X_g$ and $\tilde{X}_{g,h}$
  in $C^{1+\alpha}(\overline{B})$.
* `exists_fixedPt_backusOperators`: **Lemma 4.6**, proving existence and uniqueness of fixed
  points of $\Psi_g$ in
  $X_g$ and $\tilde{\Psi}_{g,h}$ in $\tilde{X}_{g,h}$ via the Banach contraction principle.
* `exists_interiorBackus_local_solution`: **Theorem 1.1**, proving local existence of classical
  solutions
  $u \in C^2(B) \cap C^{1+\alpha}_{\mathrm{odd}}(\overline{B})$ (for even boundary data $g$)
  and $u \in C^2(B) \cap C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ with $u = h$ on $\mathcal{E}$
  (for axially symmetric boundary data $g$) near the laminar height potential $f(x) = x_N$.
* `Papers.arxiv_2212_00413.nonvacuity_interiorBackus_dim3`: joint non-vacuity witness on
  $B \subset \mathbb{R}^3$ ($\alpha = 1/2$) using a non-constant symmetric perturbation
  $g(x) = 1 + \varepsilon x_3^2$ and nonzero equatorial value $h = 1$.
-/

public section

namespace Papers.arxiv_2212_00413

open Metric Set
open scoped ContDiff Laplacian Real Topology

variable {N : ℕ}

/-! ### Fixed-Point Operators $\Psi_g$, $\tilde{\Psi}_{g,h}$ and Sets $X_g$, $\tilde{X}_{g,h}$ -/

/-- The contraction operator
$\Psi_g[\varphi](x) = \frac{1}{2}(g(x)^2 - 1 - \mathcal{T}[\varphi](x))$
from Section 4.3 (`main.tex`, line 1918). -/
noncomputable def backusFixedPtOp (hN : 3 ≤ N) (g φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusNonlinOp hN φ x)

/-- The modified contraction operator
$\tilde{\Psi}_{g,h}[\varphi](x) = \frac{1}{2}(g(x)^2 - 1 - \tilde{\mathcal{T}}_h[\varphi](x))$
from Section 4.3 (`main.tex`, line 1920). -/
noncomputable def backusCutFixedPtOp (hN : 3 ≤ N) (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusCutNonlinOp hN (fun _ ↦ h) φ x)

/-- The closed ball $X_g = \{\varphi \in C^{1+\alpha}_{\mathrm{even}}(\overline{B}) :
|\varphi|_{1+\alpha,\overline{B}} \le |g^2 - 1|_{1+\alpha,\overline{B}}\}$. -/
def backusFixedPtSet (hN : 1 ≤ N) (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    Set (EuclideanSpace ℝ (Fin N) → ℝ) :=
  {φ | MemCkHolderClosedBall 1 1 α φ ∧ IsEvenLast hN φ ∧
    ckHolderNorm 1 1 α φ ≤ ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1)}

/-- The closed ball $\tilde{X}_{g,h} = \{\varphi \in C^{1+\alpha}_{\mathrm{ax}}(\overline{B}) :
|\varphi|_{1+\alpha,\overline{B}} \le |g^2 - 1|_{1+\alpha,\overline{B}} + |h|\}$. -/
def backusCutFixedPtSet (hN : 2 ≤ N) (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) → ℝ) :=
  {φ | MemCkHolderClosedBall 1 1 α φ ∧ IsAxiallySymmetric hN φ ∧
    ckHolderNorm 1 1 α φ ≤ ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) + |h|}

theorem backusFixedPtOp_def (hN : 3 ≤ N) (g φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    backusFixedPtOp hN g φ = fun x ↦ (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusNonlinOp hN φ x) := by
  rfl

@[simp]
theorem backusFixedPtOp_apply (hN : 3 ≤ N) (g φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    backusFixedPtOp hN g φ x = (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusNonlinOp hN φ x) := by rfl

theorem backusCutFixedPtOp_def (hN : 3 ≤ N) (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    backusCutFixedPtOp hN g h φ =
      fun x ↦ (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusCutNonlinOp hN (fun _ ↦ h) φ x) := by rfl

@[simp]
theorem backusCutFixedPtOp_apply (hN : 3 ≤ N) (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    backusCutFixedPtOp hN g h φ x =
      (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusCutNonlinOp hN (fun _ ↦ h) φ x) := by rfl

@[simp]
theorem mem_backusFixedPtSet_iff (hN : 1 ≤ N) (α : ℝ) (g φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    φ ∈ backusFixedPtSet hN α g ↔
      MemCkHolderClosedBall 1 1 α φ ∧ IsEvenLast hN φ ∧
        ckHolderNorm 1 1 α φ ≤ ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) := by rfl

@[simp]
theorem mem_backusCutFixedPtSet_iff (hN : 2 ≤ N) (α : ℝ) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (h : ℝ) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    φ ∈ backusCutFixedPtSet hN α g h ↔
      MemCkHolderClosedBall 1 1 α φ ∧ IsAxiallySymmetric hN φ ∧
        ckHolderNorm 1 1 α φ ≤ ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) + |h| := by rfl

/-! ### Private Algebraic, Symmetry, and Boundary-Condition Helpers -/

private theorem memRealHolderClosedBall_three_halves_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (c : ℝ) : MemRealHolderClosedBall (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ c) := by
  rw [show (3 / 2 : ℝ) + α = ((1 : ℕ) : ℝ) + (1 / 2 + α) by ring]
  by_cases hhalf : α < 1 / 2
  · rw [memRealHolderClosedBall_nat_add 1 (by linarith) (by linarith)]
    exact memCkHolderClosedBall_const (by linarith) (by linarith) c
  · rw [show ((1 : ℕ) : ℝ) + (1 / 2 + α) = ((2 : ℕ) : ℝ) + (α - 1 / 2) by ring,
      memRealHolderClosedBall_nat_add 2 (by linarith) (by linarith)]
    exact memCkHolderClosedBall_const (by linarith) (by linarith) c

private theorem realHolderNorm_three_halves_const {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c : ℝ) :
    realHolderNorm (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ c) = |c| := by
  rw [show (3 / 2 : ℝ) + α = ((1 : ℕ) : ℝ) + (1 / 2 + α) by ring]
  by_cases hhalf : α < 1 / 2
  · rw [realHolderNorm_nat_add 1 1 (by linarith) (by linarith), ckHolderNorm_const]
  · rw [show ((1 : ℕ) : ℝ) + (1 / 2 + α) = ((2 : ℕ) : ℝ) + (α - 1 / 2) by ring,
      realHolderNorm_nat_add 1 2 (by linarith) (by linarith), ckHolderNorm_const]

private theorem isEvenLast_sq_sub_one (hN : 1 ≤ N) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsEvenLast hN g) : IsEvenLast hN (fun x ↦ g x ^ 2 - 1) := by
  have hsq : IsEvenLast hN (fun x ↦ g x * g x) := isEvenLast_mul hN hg hg
  have heq : Set.EqOn (fun x ↦ g x * g x - 1) (fun x ↦ g x ^ 2 - 1) (Metric.closedBall 0 1) :=
    fun x _ ↦ by dsimp only; ring
  exact isEvenLast_congr hN heq (isEvenLast_sub hN hsq (isEvenLast_const hN 1))

private theorem isAxiallySymmetric_sq_sub_one (hN : 2 ≤ N) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : IsAxiallySymmetric hN g) : IsAxiallySymmetric hN (fun x ↦ g x ^ 2 - 1) := by
  have hsq : IsAxiallySymmetric hN (fun x ↦ g x * g x) := isAxiallySymmetric_mul hN hg hg
  have heq : Set.EqOn (fun x ↦ g x * g x - 1) (fun x ↦ g x ^ 2 - 1) (Metric.closedBall 0 1) :=
    fun x _ ↦ by dsimp only; ring
  exact isAxiallySymmetric_congr hN heq
    (isAxiallySymmetric_sub hN hsq (isAxiallySymmetric_const hN 1))

private theorem memCkHolderClosedBall_heightPotential (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    MemCkHolderClosedBall 1 1 α (heightPotential hN) := by
  have hcd : ContDiffOn ℝ 2 (heightPotential hN) (Metric.closedBall 0 1) :=
    (contDiff_heightPotential hN).contDiffOn
  rw [memCkHolderClosedBall_def]
  refine ⟨hα0.le, hα1, hcd.of_le (by norm_num), fun _ γ hγ ↦ ?_⟩
  rw [multiIndicesEq_one_eq_image, Finset.mem_image] at hγ
  obtain ⟨i, _, rfl⟩ := hγ
  have hconst : Set.EqOn (multiDerivWithin (Pi.single i 1) (heightPotential hN)
      (Metric.closedBall 0 1)) (fun _ ↦ if i = lastIdx hN then (1 : ℝ) else 0)
      (Metric.closedBall 0 1) := fun x hx ↦ by
    rw [multiDerivWithin_closedBall_single i one_pos (hcd.of_le (by norm_num)) hx,
      fderivWithin_heightPotential hN (uniqueDiffOn_closedBall one_pos) hx,
      lastCoordCLM_apply]
    by_cases hi : i = lastIdx hN
    · subst hi; simp [lastCoord_single_lastIdx]
    · simp [hi, lastCoord_single_ne hN hi]
  refine ⟨0, fun x hx y hy ↦ ?_⟩
  rw [hconst hx, hconst hy, edist_self]
  exact zero_le

private theorem isOddLast_heightPotential (hN : 1 ≤ N) :
    IsOddLast hN (heightPotential hN) := by
  rw [isOddLast_def]
  intro x _
  rw [heightPotential_apply, heightPotential_apply, lastCoord_reflectLast]

private theorem isOddLast_add (hN : 1 ≤ N) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsOddLast hN u) (hv : IsOddLast hN v) :
    IsOddLast hN (fun x ↦ u x + v x) := by
  rw [isOddLast_def] at hu hv ⊢
  intro x hx
  simp only [hu x hx, hv x hx]
  ring

private theorem isAxiallySymmetric_heightPotential (hN : 2 ≤ N) :
    IsAxiallySymmetric hN (heightPotential (by omega)) := by
  rw [isAxiallySymmetric_def]
  intro x _
  rw [heightPotential_apply, heightPotential_apply, lastCoord_axialProj]

private theorem abs_sub_one_le_ckHolderNorm {α : ℝ} (hα0 : 0 < α)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : MemCkHolderClosedBall 1 1 α g)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    |g x - 1| ≤ ckHolderNorm 1 1 α (fun y ↦ g y - 1) := by
  have hgm1 : MemCkHolderClosedBall 1 1 α (fun y ↦ g y - 1) :=
    memCkHolderClosedBall_sub hg (memCkHolderClosedBall_const hα0.le
      ((memCkHolderClosedBall_def 1 1 α g).mp hg).2.1 1)
  have hcont : ContinuousOn (fun y ↦ g y - 1) (Metric.closedBall 0 1) :=
    ((memCkHolderClosedBall_def 1 1 α _).mp hgm1).2.2.1.continuousOn
  have hsup : |g x - 1| ≤ supNormOn (Metric.closedBall 0 1) (fun y ↦ g y - 1) :=
    abs_le_supNormOn (bddAbove_abs_image_of_continuousOn (isCompact_closedBall 0 1) hcont) hx
  rw [ckHolderNorm_one_order_of_pos 1 hα0]
  have hsum_nn : 0 ≤ ∑ i : Fin N, holderNormOn α (Metric.closedBall 0 1)
      (multiDerivWithin (Pi.single i 1) (fun y ↦ g y - 1) (Metric.closedBall 0 1)) :=
    Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
  linarith

private theorem norm_fderivWithin_sq_add_heightPotential (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiffOn ℝ 1 v (Metric.closedBall 0 1))
    (h : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.closedBall 0 1) :
    ‖fderivWithin ℝ (fun y ↦ h + heightPotential hN y + v y) (Metric.closedBall 0 1) x‖ ^ 2 =
      1 + 2 * partialLastClosedBall hN v x + gradSqClosedBall v x := by
  have hcd_h : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) (Metric.closedBall 0 1) :=
    contDiffOn_const
  have hcd_f : ContDiffOn ℝ 1 (heightPotential hN) (Metric.closedBall 0 1) :=
    (contDiff_heightPotential hN).contDiffOn
  have hcd_u : ContDiffOn ℝ 1 (fun y ↦ h + heightPotential hN y + v y) (Metric.closedBall 0 1) :=
    (hcd_h.add hcd_f).add hv
  rw [← gradSqClosedBall_eq_norm_fderivWithin_sq hcd_u hx, gradSqClosedBall_apply,
    gradSqClosedBall_apply]
  have hS := uniqueDiffOn_closedBall (x₀ := (0 : EuclideanSpace ℝ (Fin N))) one_pos
  have hmd_f : ∀ i : Fin N,
      multiDerivWithin (Pi.single i 1) (heightPotential hN) (Metric.closedBall 0 1) x =
        if i = lastIdx hN then 1 else 0 := fun i ↦ by
    rw [multiDerivWithin_closedBall_single i one_pos hcd_f hx,
      fderivWithin_heightPotential hN hS hx, lastCoordCLM_apply]
    by_cases hi : i = lastIdx hN
    · subst hi; simp [lastCoord_single_lastIdx]
    · simp [hi, lastCoord_single_ne hN hi]
  have hmd_u : ∀ i : Fin N,
      multiDerivWithin (Pi.single i 1) (fun y ↦ h + heightPotential hN y + v y)
        (Metric.closedBall 0 1) x =
        (if i = lastIdx hN then 1 else 0) +
          multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x := fun i ↦ by
    have h1 := multiDerivWithin_add (Pi.single i 1) hS
      (by rw [multiOrder_single]; exact hcd_h.add hcd_f)
      (by rw [multiOrder_single]; exact hv) hx
    have h2 := multiDerivWithin_add (Pi.single i 1) hS
      (by rw [multiOrder_single]; exact hcd_h)
      (by rw [multiOrder_single]; exact hcd_f) hx
    have h0 : multiDerivWithin (Pi.single i 1) (fun _ : EuclideanSpace ℝ (Fin N) ↦ h)
        (Metric.closedBall 0 1) x = 0 := by
      rw [multiDerivWithin_closedBall_single i one_pos hcd_h hx, fderivWithin_const_apply]
      rfl
    change multiDerivWithin (Pi.single i 1) ((fun y ↦ h + heightPotential hN y) + v)
      (Metric.closedBall 0 1) x = _
    rw [h1]
    change multiDerivWithin (Pi.single i 1) ((fun _ ↦ h) + heightPotential hN)
      (Metric.closedBall 0 1) x + _ = _
    rw [h2, h0, zero_add, hmd_f i]
  have hp_eq : multiDerivWithin (Pi.single (lastIdx hN) 1) v (Metric.closedBall 0 1) x =
      partialLastClosedBall hN v x := by
    have hpeq := (memC1LastClosedBall_of_contDiffOn hN hv).2 hx
    rw [hpeq, partialLastExt_def, multiDerivWithin_closedBall_single (lastIdx hN) one_pos hv hx,
      eLast_def]
  have hsum :
      ∑ i : Fin N,
          ((if i = lastIdx hN then (1 : ℝ) else 0) +
            multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2 =
        ∑ i : Fin N,
          ((if i = lastIdx hN then (1 : ℝ) else 0) +
            2 * (if i = lastIdx hN then (1 : ℝ) else 0) *
              multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x +
            (multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  calc ∑ i : Fin N, (multiDerivWithin (Pi.single i 1)
          (fun y ↦ h + heightPotential hN y + v y) (Metric.closedBall 0 1) x) ^ 2
      = ∑ i : Fin N, ((if i = lastIdx hN then (1 : ℝ) else 0) +
          multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hmd_u i]
    _ = ∑ i : Fin N, ((if i = lastIdx hN then (1 : ℝ) else 0) +
          2 * (if i = lastIdx hN then (1 : ℝ) else 0) *
            multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x +
          (multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2) := hsum
    _ = (∑ i : Fin N, if i = lastIdx hN then (1 : ℝ) else 0) +
          (∑ i : Fin N, 2 * (if i = lastIdx hN then (1 : ℝ) else 0) *
            multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) +
          ∑ i : Fin N, (multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2 := by
        simp only [Finset.sum_add_distrib]
    _ = 1 + 2 * partialLastClosedBall hN v x +
          ∑ i : Fin N, (multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x) ^ 2 := by
        rw [Finset.sum_ite_eq' Finset.univ (lastIdx hN) (fun _ ↦ (1 : ℝ))]
        have hmid :
            ∑ i : Fin N, 2 * (if i = lastIdx hN then (1 : ℝ) else 0) *
                multiDerivWithin (Pi.single i 1) v (Metric.closedBall 0 1) x =
              2 * multiDerivWithin (Pi.single (lastIdx hN) 1) v (Metric.closedBall 0 1) x := by
          rw [Finset.sum_eq_single (lastIdx hN)]
          · simp
          · intro i _ hi; simp [hi]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp only [Finset.mem_univ, ↓reduceIte, hmid, hp_eq]

private theorem laplacian_add_const_heightPotential (hN : 1 ≤ N)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cd : ContDiffOn ℝ 2 v (Metric.ball 0 1))
    (hv_harm : ∀ x ∈ Metric.ball 0 1, Δ v x = 0) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.ball 0 1) :
    Δ (fun y ↦ h + heightPotential hN y + v y) x = 0 := by
  have hcd_h : ContDiffOn ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) (Metric.ball 0 1) :=
    contDiffOn_const
  have hcd_f : ContDiffOn ℝ 2 (heightPotential hN) (Metric.ball 0 1) :=
    (contDiff_heightPotential hN).contDiffOn
  have hca_hf : ContDiffAt ℝ 2 (fun y ↦ h + heightPotential hN y) x :=
    (hcd_h.add hcd_f).contDiffAt (isOpen_ball.mem_nhds hx)
  have hca_h : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) x := contDiffAt_const
  have hca_f : ContDiffAt ℝ 2 (heightPotential hN) x :=
    (contDiff_heightPotential hN).contDiffAt
  have hca_v : ContDiffAt ℝ 2 v x := hv_cd.contDiffAt (isOpen_ball.mem_nhds hx)
  have hlap_const : Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) x = 0 := by
    rw [laplacian_eq_sum_multiDeriv _ x]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 := multiDeriv_add_single (Pi.single i 1) i
      (show ContDiffAt ℝ (↑(multiOrder (Pi.single i 1)) + 1)
          (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) x from contDiffAt_const)
    have h2 : multiDeriv (Pi.single i 1) (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ by
      rw [show (Pi.single i 1 : Fin N → ℕ) = 0 + Pi.single i 1 from (zero_add _).symm,
        multiDeriv_add_single 0 i
          (show ContDiffAt ℝ (↑(multiOrder (0 : Fin N → ℕ)) + 1)
            (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) y from contDiffAt_const)]
      have hz : multiDeriv (0 : Fin N → ℕ) (fun _ : EuclideanSpace ℝ (Fin N) ↦ h) = fun _ ↦ h :=
        funext fun z ↦ multiDeriv_zero _ z
      rw [hz, fderiv_const_apply]
      rfl
    rw [two_smul, h1, h2, fderiv_const_apply]
    rfl
  have hlap_add : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ},
      ContDiffAt ℝ 2 u₁ x → ContDiffAt ℝ 2 u₂ x →
      Δ (fun y ↦ u₁ y + u₂ y) x = Δ u₁ x + Δ u₂ x := fun {u₁ u₂} h₁ h₂ ↦ by
    rw [laplacian_eq_sum_multiDeriv, laplacian_eq_sum_multiDeriv, laplacian_eq_sum_multiDeriv,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hord : (multiOrder (2 • Pi.single i 1) : ℕ∞ω) ≤ 2 := by
      rw [two_smul, multiOrder_add, multiOrder_single]; norm_num
    exact multiDeriv_add (2 • Pi.single i 1) (h₁.of_le hord) (h₂.of_le hord)
  rw [hlap_add hca_hf hca_v, hlap_add hca_h hca_f, hlap_const, laplacian_heightPotential hN x,
    hv_harm x hx]
  ring

/-! ### Lemma 4.6: Contraction Fixed Points for $\Psi_g$ and $\tilde{\Psi}_{g,h}$ -/

/-- **Lemma 4.6** (, `main.tex`, lines 1944–1987):
for $N \ge 3$ and $\alpha \in (0, 1)$, there exist positive constants $\delta_1$ and $\delta_2$
depending only on $N$ and $\alpha$ such that:
1. If $g \in C^{1+\alpha}_{\mathrm{even}}(\overline{B})$ satisfies
   $|g^2 - 1|_{1+\alpha,\overline{B}} \le \delta_1$, then $\Psi_g$ has a unique fixed point
   in $X_g$ (up to equality on $\overline{B}$).
2. If $g \in C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ and $h \in \mathbb{R}$ satisfy
   $|g^2 - 1|_{1+\alpha,\overline{B}} + |h| \le \delta_2$, then $\tilde{\Psi}_{g,h}$ has a
   unique fixed point in $\tilde{X}_{g,h}$ (up to equality on $\overline{B}$). -/
theorem exists_fixedPt_backusOperators (hN : 3 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ₁ > 0, ∃ δ₂ > 0,
      (∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
        MemCkHolderClosedBall 1 1 α g → IsEvenLast (by omega) g →
        ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) ≤ δ₁ →
          ∃ φ ∈ backusFixedPtSet (by omega) α g,
            Set.EqOn (backusFixedPtOp hN g φ) φ (Metric.closedBall 0 1) ∧
            ∀ φ' ∈ backusFixedPtSet (by omega) α g,
              Set.EqOn (backusFixedPtOp hN g φ') φ' (Metric.closedBall 0 1) →
              Set.EqOn φ' φ (Metric.closedBall 0 1)) ∧
      (∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ),
        MemCkHolderClosedBall 1 1 α g → IsAxiallySymmetric (by omega) g →
        ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) + |h| ≤ δ₂ →
          ∃ φ ∈ backusCutFixedPtSet (by omega) α g h,
            Set.EqOn (backusCutFixedPtOp hN g h φ) φ (Metric.closedBall 0 1) ∧
            ∀ φ' ∈ backusCutFixedPtSet (by omega) α g h,
              Set.EqOn (backusCutFixedPtOp hN g h φ') φ' (Metric.closedBall 0 1) →
              Set.EqOn φ' φ (Metric.closedBall 0 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hT_map, hT_lip⟩ :=
    exists_backusNonlinOp_estimates (N := N) hN hα0 hα1
  obtain ⟨C₃, hC₃_pos, C₄, hC₄_pos, hCut⟩ :=
    exists_backusCutNonlinOp_estimates (N := N) hN hα0 hα1
  obtain ⟨_, _, hsq_bound⟩ := exists_ckHolderNorm_sq_sub_one_le (N := N) hα0 hα1
  -- Fix contraction factor $\lambda = 1/2 \in (0, 1)$
  set lam : ℝ := 1 / 2
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam < 1 := by dsimp only [lam]; norm_num
  set δ₁ : ℝ := min (1 / C₁) (lam / C₂)
  set δ₂ : ℝ := min (1 / (2 * C₃)) (2 * lam / (3 * C₄))
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hC₁δ₁ : C₁ * δ₁ ≤ 1 := by
    have hle : δ₁ ≤ 1 / C₁ := min_le_left _ _
    exact (mul_le_mul_of_nonneg_left hle hC₁_pos.le).trans_eq (mul_one_div_cancel hC₁_pos.ne')
  have hC₂δ₁ : C₂ * δ₁ ≤ lam := by
    have hle : δ₁ ≤ lam / C₂ := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hC₂_pos.le).trans_eq (mul_div_cancel₀ lam hC₂_pos.ne')
  have hC₃δ₂ : 2 * C₃ * δ₂ ≤ 1 := by
    have hle : δ₂ ≤ 1 / (2 * C₃) := min_le_left _ _
    have h2C3 : 0 < 2 * C₃ := by positivity
    exact (mul_le_mul_of_nonneg_left hle h2C3.le).trans_eq (mul_one_div_cancel h2C3.ne')
  have hC₄δ₂ : 3 / 2 * C₄ * δ₂ ≤ lam := by
    have hle : δ₂ ≤ 2 * lam / (3 * C₄) := min_le_right _ _
    calc 3 / 2 * C₄ * δ₂
        ≤ 3 / 2 * C₄ * (2 * lam / (3 * C₄)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = lam := by field_simp [hC₄_pos.ne']
  refine ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, ?_, ?_⟩
  · -- Part (i): contraction of $\Psi_g$ on $X_g$
    intro g hg hg_ev hg_small
    set R : ℝ := ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1)
    have hR_nn : 0 ≤ R := ckHolderNorm_nonneg 1 1 α _
    have hg2_mem : MemCkHolderClosedBall 1 1 α (fun x ↦ g x ^ 2 - 1) := (hsq_bound g hg).1
    have hg2_ev : IsEvenLast hN1 (fun x ↦ g x ^ 2 - 1) := isEvenLast_sq_sub_one hN1 hg_ev
    set trunc : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun u ↦ Set.indicator (Metric.closedBall 0 1) u
    set Φ : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun u ↦ backusFixedPtOp hN g (trunc u)
    have hΦ_eq_op : ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, MemCkHolderClosedBall 1 1 α u →
        Set.EqOn (Φ u) (backusFixedPtOp hN g u) (Metric.closedBall 0 1) := fun {u} hu x hx ↦ by
      have hu_c : ContinuousOn u (Metric.sphere 0 1) :=
        ((memCkHolderClosedBall_def 1 1 α u).mp hu).2.2.1.continuousOn.mono sphere_subset_closedBall
      have htr : Set.EqOn u (trunc u) (Metric.closedBall 0 1) := fun y hy ↦
        (Set.indicator_of_mem hy u).symm
      simp only [Φ, backusFixedPtOp_apply]
      rw [(backusNonlinOp_congr hN hu_c htr hx).symm]
    have hcongr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) →
        Set.EqOn (Φ u₁) (Φ u₂) (Metric.closedBall 0 1) := fun u₁ u₂ hu ↦ by
      have ht : trunc u₁ = trunc u₂ := Set.indicator_congr hu
      intro x _; simp only [Φ, ht]
    have hmaps : ∀ u, MemCkHolderClosedBall 1 1 α u → IsEvenLast hN1 u →
        ckHolderNorm 1 1 α u ≤ R →
        MemCkHolderClosedBall 1 1 α (Φ u) ∧
          IsEvenLast hN1 (Φ u) ∧
          ckHolderNorm 1 1 α (Φ u) ≤ R := fun u hu hu_ev hu_le ↦ by
      have hEq := hΦ_eq_op hu
      obtain ⟨hTu_m, hTu_ev, hTu_le⟩ := hT_map hu hu_ev
      have hdiff_m : MemCkHolderClosedBall 1 1 α
          (fun x ↦ (g x ^ 2 - 1) - backusNonlinOp hN u x) :=
        memCkHolderClosedBall_sub hg2_mem hTu_m
      have hdiff_ev : IsEvenLast hN1 (fun x ↦ (g x ^ 2 - 1) - backusNonlinOp hN u x) :=
        isEvenLast_sub hN1 hg2_ev hTu_ev
      have hOp_m : MemCkHolderClosedBall 1 1 α (backusFixedPtOp hN g u) :=
        memCkHolderClosedBall_smul (1 / 2) hdiff_m
      have hOp_ev : IsEvenLast hN1 (backusFixedPtOp hN g u) :=
        isEvenLast_smul hN1 (1 / 2) hdiff_ev
      refine ⟨(memCkHolderClosedBall_congr hEq.symm).mp hOp_m,
        isEvenLast_congr hN1 hEq.symm hOp_ev, ?_⟩
      rw [ckHolderNorm_congr hEq, backusFixedPtOp_def, ckHolderNorm_smul (1 / 2 : ℝ) hdiff_m]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hhalf]
      have hsub := ckHolderNorm_sub_le hg2_mem hTu_m
      have hu_sq : (ckHolderNorm 1 1 α u) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (ckHolderNorm_nonneg 1 1 α u) hu_le 2
      have hTu_R : ckHolderNorm 1 1 α (backusNonlinOp hN u) ≤ C₁ * δ₁ * R := by
        calc ckHolderNorm 1 1 α (backusNonlinOp hN u)
            ≤ C₁ * (ckHolderNorm 1 1 α u) ^ 2 := hTu_le
          _ ≤ C₁ * R ^ 2 := mul_le_mul_of_nonneg_left hu_sq hC₁_pos.le
          _ = C₁ * R * R := by ring
          _ ≤ C₁ * δ₁ * R := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hg_small hC₁_pos.le) hR_nn
      nlinarith [hsub, hTu_R, hC₁δ₁, hR_nn]
    have hlip : ∀ u₁ u₂,
        MemCkHolderClosedBall 1 1 α u₁ → IsEvenLast hN1 u₁ → ckHolderNorm 1 1 α u₁ ≤ R →
        MemCkHolderClosedBall 1 1 α u₂ → IsEvenLast hN1 u₂ → ckHolderNorm 1 1 α u₂ ≤ R →
          ckHolderNorm 1 1 α (fun x ↦ Φ u₁ x - Φ u₂ x) ≤
            lam * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
      fun u₁ u₂ hu₁ hu₁_ev hu₁_le hu₂ hu₂_ev hu₂_le ↦ by
        obtain ⟨hTu₁_m, _, _⟩ := hT_map hu₁ hu₁_ev
        obtain ⟨hTu₂_m, _, _⟩ := hT_map hu₂ hu₂_ev
        have hEq : Set.EqOn
            (fun x ↦ Φ u₁ x - Φ u₂ x)
            (fun x ↦ (-1 / 2 : ℝ) * (backusNonlinOp hN u₁ x - backusNonlinOp hN u₂ x))
            (Metric.closedBall 0 1) := fun x hx ↦ by
          dsimp only
          rw [hΦ_eq_op hu₁ hx, hΦ_eq_op hu₂ hx, backusFixedPtOp_apply, backusFixedPtOp_apply]
          ring
        rw [ckHolderNorm_congr hEq,
          ckHolderNorm_smul (-1 / 2 : ℝ) (memCkHolderClosedBall_sub hTu₁_m hTu₂_m)]
        have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [habs]
        have hTdiff := hT_lip hu₁ hu₁_ev hu₂ hu₂_ev
        have hdiff_nn : 0 ≤ ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
          ckHolderNorm_nonneg 1 1 α _
        have hsum_le : ckHolderNorm 1 1 α u₁ + ckHolderNorm 1 1 α u₂ ≤ 2 * δ₁ := by
          linarith
        calc (1 / 2 : ℝ) * ckHolderNorm 1 1 α
                (fun x ↦ backusNonlinOp hN u₁ x - backusNonlinOp hN u₂ x)
            ≤ (1 / 2 : ℝ) * (C₂ * (ckHolderNorm 1 1 α u₁ + ckHolderNorm 1 1 α u₂) *
                ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :=
              mul_le_mul_of_nonneg_left hTdiff (by positivity)
          _ ≤ (1 / 2 : ℝ) * (C₂ * (2 * δ₁) * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum_le hC₂_pos.le) hdiff_nn) (by positivity)
          _ = (C₂ * δ₁) * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) := by ring
          _ ≤ lam * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
              mul_le_mul_of_nonneg_right hC₂δ₁ hdiff_nn
    obtain ⟨φ, hφ_m, hφ_ev, hφ_le, hφ_fix, hφ_uniq⟩ :=
      existsUnique_fixedPt_closed_ckHolderBall_even hN1 hα0 hα1 hR_nn hlam0 hlam1
        hcongr hmaps hlip
    refine ⟨φ, ⟨hφ_m, hφ_ev, hφ_le⟩,
      fun x hx ↦ ((hΦ_eq_op hφ_m hx).symm).trans (hφ_fix hx),
      fun φ' hφ' hfix' ↦ hφ_uniq φ' hφ'.1 hφ'.2.1 hφ'.2.2
        (fun x hx ↦ (hΦ_eq_op hφ'.1 hx).trans (hfix' hx))⟩
  · -- Part (ii): contraction of $\tilde{\Psi}_{g,h}$ on $\tilde{X}_{g,h}$
    intro g h hg hg_ax hgh_small
    set R : ℝ := ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) + |h|
    have hR_nn : 0 ≤ R := add_nonneg (ckHolderNorm_nonneg 1 1 α _) (abs_nonneg h)
    have hg2_mem : MemCkHolderClosedBall 1 1 α (fun x ↦ g x ^ 2 - 1) := (hsq_bound g hg).1
    have hg2_ax : IsAxiallySymmetric hN2 (fun x ↦ g x ^ 2 - 1) :=
      isAxiallySymmetric_sq_sub_one hN2 hg_ax
    have hψ_mem : MemRealHolderClosedBall (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ h) :=
      memRealHolderClosedBall_three_halves_const hα0 hα1 h
    have hψ_norm : realHolderNorm (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ h) = |h| :=
      realHolderNorm_three_halves_const hα0 hα1 h
    obtain ⟨hCut_map, hCut_lip⟩ := hCut hψ_mem
    set trunc : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun u ↦ Set.indicator (Metric.closedBall 0 1) u
    set Φ : (EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun u ↦ backusCutFixedPtOp hN g h (trunc u)
    have hΦ_eq_op : ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ}, MemCkHolderClosedBall 1 1 α u →
        Set.EqOn (Φ u) (backusCutFixedPtOp hN g h u) (Metric.closedBall 0 1) := fun {u} hu x hx ↦ by
      have hu_c : ContinuousOn u (Metric.sphere 0 1) :=
        ((memCkHolderClosedBall_def 1 1 α u).mp hu).2.2.1.continuousOn.mono sphere_subset_closedBall
      have htr : Set.EqOn u (trunc u) (Metric.closedBall 0 1) := fun y hy ↦
        (Set.indicator_of_mem hy u).symm
      simp only [Φ, backusCutFixedPtOp_apply]
      rw [(backusCutNonlinOp_congr hN continuousOn_const hu_c htr hx).symm]
    have hcongr : ∀ u₁ u₂, Set.EqOn u₁ u₂ (Metric.closedBall 0 1) →
        Set.EqOn (Φ u₁) (Φ u₂) (Metric.closedBall 0 1) := fun u₁ u₂ hu ↦ by
      have ht : trunc u₁ = trunc u₂ := Set.indicator_congr hu
      intro x _; simp only [Φ, ht]
    have hmaps : ∀ u, MemCkHolderClosedBall 1 1 α u → IsAxiallySymmetric hN2 u →
        ckHolderNorm 1 1 α u ≤ R →
        MemCkHolderClosedBall 1 1 α (Φ u) ∧
          IsAxiallySymmetric hN2 (Φ u) ∧
          ckHolderNorm 1 1 α (Φ u) ≤ R := fun u hu hu_ax hu_le ↦ by
      have hEq := hΦ_eq_op hu
      obtain ⟨hTu_m, hTu_le⟩ := hCut_map hu
      obtain ⟨_, hTu_ax, _⟩ := backusCutNonlinOp_axiallySymmetric hN hα0 hα1 h hu hu_ax
      have hdiff_m : MemCkHolderClosedBall 1 1 α
          (fun x ↦ (g x ^ 2 - 1) - backusCutNonlinOp hN (fun _ ↦ h) u x) :=
        memCkHolderClosedBall_sub hg2_mem hTu_m
      have hdiff_ax : IsAxiallySymmetric hN2
          (fun x ↦ (g x ^ 2 - 1) - backusCutNonlinOp hN (fun _ ↦ h) u x) :=
        isAxiallySymmetric_sub hN2 hg2_ax hTu_ax
      have hOp_m : MemCkHolderClosedBall 1 1 α (backusCutFixedPtOp hN g h u) :=
        memCkHolderClosedBall_smul (1 / 2) hdiff_m
      have hOp_ax : IsAxiallySymmetric hN2 (backusCutFixedPtOp hN g h u) :=
        isAxiallySymmetric_smul hN2 (1 / 2) hdiff_ax
      refine ⟨(memCkHolderClosedBall_congr hEq.symm).mp hOp_m,
        isAxiallySymmetric_congr hN2 hEq.symm hOp_ax, ?_⟩
      rw [ckHolderNorm_congr hEq, backusCutFixedPtOp_def, ckHolderNorm_smul (1 / 2 : ℝ) hdiff_m]
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [hhalf]
      have hsub := ckHolderNorm_sub_le hg2_mem hTu_m
      have hu_sq : (ckHolderNorm 1 1 α u) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (ckHolderNorm_nonneg 1 1 α u) hu_le 2
      have hh_le : |h| ≤ R := by
        dsimp only [R]; linarith [ckHolderNorm_nonneg 1 1 α (fun x ↦ g x ^ 2 - 1)]
      have hh_sq : |h| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hh_le 2
      have hTu_R : ckHolderNorm 1 1 α (backusCutNonlinOp hN (fun _ ↦ h) u) ≤
          2 * C₃ * δ₂ * R := by
        rw [hψ_norm] at hTu_le
        calc ckHolderNorm 1 1 α (backusCutNonlinOp hN (fun _ ↦ h) u)
            ≤ C₃ * ((ckHolderNorm 1 1 α u) ^ 2 + |h| ^ 2) := hTu_le
          _ ≤ C₃ * (R ^ 2 + R ^ 2) := mul_le_mul_of_nonneg_left (add_le_add hu_sq hh_sq) hC₃_pos.le
          _ = 2 * C₃ * R * R := by ring
          _ ≤ 2 * C₃ * δ₂ * R :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgh_small (by positivity)) hR_nn
      have hg2_le_R : ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) ≤ R := by
        dsimp only [R]; linarith [abs_nonneg h]
      nlinarith [hsub, hTu_R, hC₃δ₂, hg2_le_R, hR_nn]
    have hlip : ∀ u₁ u₂,
        MemCkHolderClosedBall 1 1 α u₁ → IsAxiallySymmetric hN2 u₁ → ckHolderNorm 1 1 α u₁ ≤ R →
        MemCkHolderClosedBall 1 1 α u₂ → IsAxiallySymmetric hN2 u₂ → ckHolderNorm 1 1 α u₂ ≤ R →
          ckHolderNorm 1 1 α (fun x ↦ Φ u₁ x - Φ u₂ x) ≤
            lam * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
      fun u₁ u₂ hu₁ _ hu₁_le hu₂ _ hu₂_le ↦ by
        obtain ⟨hTu₁_m, _⟩ := hCut_map hu₁
        obtain ⟨hTu₂_m, _⟩ := hCut_map hu₂
        have hEq : Set.EqOn
            (fun x ↦ Φ u₁ x - Φ u₂ x)
            (fun x ↦ (-1 / 2 : ℝ) *
              (backusCutNonlinOp hN (fun _ ↦ h) u₁ x - backusCutNonlinOp hN (fun _ ↦ h) u₂ x))
            (Metric.closedBall 0 1) := fun x hx ↦ by
          dsimp only
          rw [hΦ_eq_op hu₁ hx, hΦ_eq_op hu₂ hx, backusCutFixedPtOp_apply, backusCutFixedPtOp_apply]
          ring
        rw [ckHolderNorm_congr hEq,
          ckHolderNorm_smul (-1 / 2 : ℝ) (memCkHolderClosedBall_sub hTu₁_m hTu₂_m)]
        have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
        rw [habs]
        have hTdiff := hCut_lip hu₁ hu₂
        rw [hψ_norm] at hTdiff
        have hdiff_nn : 0 ≤ ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
          ckHolderNorm_nonneg 1 1 α _
        have hh_le : |h| ≤ R := by
          dsimp only [R]; linarith [ckHolderNorm_nonneg 1 1 α (fun x ↦ g x ^ 2 - 1)]
        have hsum_le : ckHolderNorm 1 1 α u₁ + ckHolderNorm 1 1 α u₂ + |h| ≤ 3 * δ₂ := by
          linarith
        calc (1 / 2 : ℝ) * ckHolderNorm 1 1 α
                (fun x ↦ backusCutNonlinOp hN (fun _ ↦ h) u₁ x -
                  backusCutNonlinOp hN (fun _ ↦ h) u₂ x)
            ≤ (1 / 2 : ℝ) * (C₄ * (ckHolderNorm 1 1 α u₁ + ckHolderNorm 1 1 α u₂ + |h|) *
                ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :=
              mul_le_mul_of_nonneg_left hTdiff (by positivity)
          _ ≤ (1 / 2 : ℝ) * (C₄ * (3 * δ₂) * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum_le hC₄_pos.le) hdiff_nn) (by positivity)
          _ = (3 / 2 * C₄ * δ₂) * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) := by ring
          _ ≤ lam * ckHolderNorm 1 1 α (fun x ↦ u₁ x - u₂ x) :=
              mul_le_mul_of_nonneg_right hC₄δ₂ hdiff_nn
    obtain ⟨φ, hφ_m, hφ_ax, hφ_le, hφ_fix, hφ_uniq⟩ :=
      existsUnique_fixedPt_closed_ckHolderBall_axiallySymmetric hN2 hα0 hα1 hR_nn hlam0 hlam1
        hcongr hmaps hlip
    refine ⟨φ, ⟨hφ_m, hφ_ax, hφ_le⟩,
      fun x hx ↦ ((hΦ_eq_op hφ_m hx).symm).trans (hφ_fix hx),
      fun φ' hφ' hfix' ↦ hφ_uniq φ' hφ'.1 hφ'.2.1 hφ'.2.2
        (fun x hx ↦ (hΦ_eq_op hφ'.1 hx).trans (hfix' hx))⟩

/-! ### Theorem 1.1: Local Existence for the Interior Backus Problem -/

/-- **Theorem 1.1** (, `main.tex`, lines 275–306, proof lines 1989–2041):
let $N \ge 3$ and $\alpha \in (0, 1)$, and let $f(x) = x_N$ be the laminar height potential on
the unit ball $B \subset \mathbb{R}^N$. There exist positive constants $\delta_0$ and $C$
depending only on $N$ and $\alpha$ such that:
1. For every $g \in C^{1+\alpha}_{\mathrm{even}}(\overline{B})$ with
   $|g - 1|_{1+\alpha,\overline{B}} \le \delta_0$, the interior Backus problem (1.1) has a
   classical solution $u \in C^2(B) \cap C^{1+\alpha}_{\mathrm{odd}}(\overline{B})$ satisfying
   $|u - f|_{1+\alpha,\overline{B}} \le C |g - 1|_{1+\alpha,\overline{B}}$.
2. For every $g \in C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ and $h \in \mathbb{R}$ with
   $|g - 1|_{1+\alpha,\overline{B}} \le \delta_0$, the interior Backus problem (1.1) has a
   classical solution $u \in C^2(B) \cap C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$ satisfying
   $u = h$ on $\mathcal{E}$ and
   $|u - h - f|_{1+\alpha,\overline{B}} \le C |g - 1|_{1+\alpha,\overline{B}}$. -/
theorem exists_interiorBackus_local_solution (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ δ₀ > 0, ∃ C > 0,
      (∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
        MemCkHolderClosedBall 1 1 α g →
        IsEvenLast (by omega) g →
        ckHolderNorm 1 1 α (fun x ↦ g x - 1) ≤ δ₀ →
          ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
            IsInteriorBackusSolution g u ∧
            MemCkHolderClosedBall 1 1 α u ∧
            IsOddLast (by omega) u ∧
            ckHolderNorm 1 1 α (fun x ↦ u x - heightPotential (by omega) x) ≤
              C * ckHolderNorm 1 1 α (fun x ↦ g x - 1)) ∧
      (∀ (g : EuclideanSpace ℝ (Fin N) → ℝ) (h : ℝ),
        MemCkHolderClosedBall 1 1 α g →
        IsAxiallySymmetric (by omega) g →
        ckHolderNorm 1 1 α (fun x ↦ g x - 1) ≤ δ₀ →
          ∃ u : EuclideanSpace ℝ (Fin N) → ℝ,
            IsInteriorBackusSolution g u ∧
            MemCkHolderClosedBall 1 1 α u ∧
            IsAxiallySymmetric (by omega) u ∧
            (∀ x ∈ unitEquator (by omega), u x = h) ∧
            ckHolderNorm 1 1 α (fun x ↦ u x - h - heightPotential (by omega) x) ≤
              C * ckHolderNorm 1 1 α (fun x ↦ g x - 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos, hFix_even, hFix_ax⟩ :=
    exists_fixedPt_backusOperators (N := N) hN hα0 hα1
  obtain ⟨C₀, hC₀_pos, hsq_bound⟩ := exists_ckHolderNorm_sq_sub_one_le (N := N) hα0 hα1
  obtain ⟨C_lin, hC_lin_pos, hlin⟩ := exists_obliqueEquatorSol_apriori_estimate (N := N) hN hα0 hα1
  have hψ0_mem : MemRealHolderClosedBall (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ (0 : ℝ)) :=
    memRealHolderClosedBall_three_halves_const hα0 hα1 0
  have hψ0_norm : realHolderNorm (N := N - 1) 1 (3 / 2 + α) (fun _ ↦ (0 : ℝ)) = 0 := by
    rw [realHolderNorm_three_halves_const hα0 hα1 0, abs_zero]
  have hlift0 : liftEquatorialFn (N := N) (fun _ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ liftEquatorialFn_apply _ _
  have hr1_pos : 0 < Real.sqrt (1 + δ₁ / C₀) - 1 := by
    have h1 : (1 : ℝ) < 1 + δ₁ / C₀ := by linarith [div_pos hδ₁_pos hC₀_pos]
    linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : (1 : ℝ) ^ 2 < 1 + δ₁ / C₀)]
  have hr2_pos : 0 < Real.sqrt (1 + δ₂ / C₀) - 1 := by
    have h1 : (1 : ℝ) < 1 + δ₂ / C₀ := by linarith [div_pos hδ₂_pos hC₀_pos]
    linarith [Real.lt_sqrt_of_sq_lt (by nlinarith : (1 : ℝ) ^ 2 < 1 + δ₂ / C₀)]
  set δ₀ : ℝ := min (1 / 2) (min (Real.sqrt (1 + δ₁ / C₀) - 1) (Real.sqrt (1 + δ₂ / C₀) - 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (lt_min hr1_pos hr2_pos)
  set C : ℝ := C_lin * C₀ * (δ₀ + 2)
  have hC_pos : 0 < C := by positivity
  have hf_mem : MemCkHolderClosedBall 1 1 α (heightPotential hN1) :=
    memCkHolderClosedBall_heightPotential hN1 hα0 hα1
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_r1 : δ₀ ≤ Real.sqrt (1 + δ₁ / C₀) - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_r2 : δ₀ ≤ Real.sqrt (1 + δ₂ / C₀) - 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ₀, hδ₀_pos, C, hC_pos, ?_, ?_⟩
  · -- Part (i): even data $g \in C^{1+\alpha}_{\mathrm{even}}(\overline{B})$
    intro g hg hg_ev hg_small
    obtain ⟨_, hsq_le⟩ := hsq_bound g hg
    have hg2_le_δ₁ : ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) ≤ δ₁ :=
      hsq_le.trans (mul_add_two_le_of_le_sqrt_sub_one hC₀_pos hδ₁_pos.le
        (ckHolderNorm_nonneg 1 1 α _) (hg_small.trans hδ₀_r1))
    obtain ⟨φ, hφ_mem_set, hφ_fix, _⟩ := hFix_even g hg hg_ev hg2_le_δ₁
    obtain ⟨hφ_m, hφ_ev, hφ_norm_le⟩ := (mem_backusFixedPtSet_iff hN1 α g φ).mp hφ_mem_set
    set v : EuclideanSpace ℝ (Fin N) → ℝ := obliqueEquatorSol hN φ (fun _ ↦ 0)
    have hv_eq_lift : v = obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ 0)) := by
      rw [hlift0]
    obtain ⟨hv_m, _, _, hv_apriori⟩ := hlin hφ_m hψ0_mem
    rw [← hv_eq_lift] at hv_m hv_apriori
    rw [hψ0_norm, add_zero] at hv_apriori
    have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ).mp hφ_m).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hv_sol : IsObliqueEquatorSolution hN1 φ (fun _ ↦ 0) v :=
      isObliqueEquatorSolution_obliqueEquatorSol hN hφ_cont continuousOn_const
    have hv_odd : IsOddLast hN1 v :=
      isOddLast_of_isObliqueEquatorSolution_of_isEvenLast hN2 hv_sol hφ_ev
    have hv_cd1 : ContDiffOn ℝ 1 v (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v).mp hv_m).2.2.1
    have hv_cd2 : ContDiffOn ℝ 2 v (Metric.ball 0 1) :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.1
    have hv_harm : ∀ x ∈ Metric.ball 0 1, Δ v x = 0 :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.2.1
    have hv_bdry : ∀ x ∈ Metric.sphere 0 1, partialLastClosedBall hN1 v x = φ x :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.2.2.1
    set u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ heightPotential hN1 x + v x
    have hu_eq_zero_add : u = fun y ↦ (0 : ℝ) + heightPotential hN1 y + v y :=
      funext fun y ↦ by dsimp only [u]; ring
    have hu_backus : IsInteriorBackusSolution g u := by
      rw [isInteriorBackusSolution_def]
      refine ⟨((contDiff_heightPotential hN1).contDiffOn).add hv_cd1,
        ((contDiff_heightPotential hN1).contDiffOn).add hv_cd2, ?_, ?_⟩
      · intro x hx
        rw [hu_eq_zero_add]
        exact laplacian_add_const_heightPotential hN1 hv_cd2 hv_harm 0 hx
      · intro x hx
        have hgx_nn : 0 ≤ g x := by
          have habs := abs_sub_one_le_ckHolderNorm hα0 hg (sphere_subset_closedBall hx)
          have h1 : |g x - 1| ≤ 1 / 2 := habs.trans (hg_small.trans hδ₀_half)
          linarith [(abs_le.mp h1).1]
        have hsq_eq : ‖fderivWithin ℝ u (Metric.closedBall 0 1) x‖ ^ 2 = g x ^ 2 := by
          rw [hu_eq_zero_add,
            norm_fderivWithin_sq_add_heightPotential hN1 hv_cd1 0 (sphere_subset_closedBall hx),
            hv_bdry x hx]
          have hfix_x : (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusNonlinOp hN φ x) = φ x := by
            simpa only [backusFixedPtOp_apply] using hφ_fix (sphere_subset_closedBall hx)
          have hT_eq : gradSqClosedBall v x = backusNonlinOp hN φ x := by
            rw [backusNonlinOp_def]
          rw [hT_eq]
          linarith
        exact (sq_eq_sq₀ (norm_nonneg _) hgx_nn).mp hsq_eq
    have hu_m : MemCkHolderClosedBall 1 1 α u := memCkHolderClosedBall_add hf_mem hv_m
    have hu_odd : IsOddLast hN1 u := isOddLast_add hN1 (isOddLast_heightPotential hN1) hv_odd
    have huf_eq : (fun x ↦ u x - heightPotential hN1 x) = v :=
      funext fun x ↦ by dsimp only [u]; ring
    have hv_norm_le : ckHolderNorm 1 1 α v ≤ C_lin * ckHolderNorm 1 1 α φ := by
      have h1 : 0 ≤ ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) :=
        ckHolderNorm_nonneg 1 1 α _
      have h2 : 0 ≤ weightedEqHessHolderNorm hN1 α v := by
        rw [weightedEqHessHolderNorm_def]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
      linarith
    have hu_est : ckHolderNorm 1 1 α (fun x ↦ u x - heightPotential hN1 x) ≤
        C * ckHolderNorm 1 1 α (fun x ↦ g x - 1) := by
      rw [huf_eq]
      calc ckHolderNorm 1 1 α v
          ≤ C_lin * ckHolderNorm 1 1 α φ := hv_norm_le
        _ ≤ C_lin * ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) :=
            mul_le_mul_of_nonneg_left hφ_norm_le hC_lin_pos.le
        _ ≤ C_lin * (C₀ * (ckHolderNorm 1 1 α (fun x ↦ g x - 1) + 2) *
              ckHolderNorm 1 1 α (fun x ↦ g x - 1)) :=
            mul_le_mul_of_nonneg_left hsq_le hC_lin_pos.le
        _ ≤ C_lin * (C₀ * (δ₀ + 2) * ckHolderNorm 1 1 α (fun x ↦ g x - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
                (ckHolderNorm_nonneg 1 1 α _)) hC_lin_pos.le
        _ = C * ckHolderNorm 1 1 α (fun x ↦ g x - 1) := by dsimp only [C]; ring
    exact ⟨u, hu_backus, hu_m, hu_odd, hu_est⟩
  · -- Part (ii): axially symmetric data $g \in C^{1+\alpha}_{\mathrm{ax}}(\overline{B})$, $h$
    intro g h hg hg_ax hg_small
    obtain ⟨_, hsq_le⟩ := hsq_bound g hg
    have hg2_le_δ₂ : ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) + |(0 : ℝ)| ≤ δ₂ := by
      rw [abs_zero, add_zero]
      exact hsq_le.trans (mul_add_two_le_of_le_sqrt_sub_one hC₀_pos hδ₂_pos.le
        (ckHolderNorm_nonneg 1 1 α _) (hg_small.trans hδ₀_r2))
    obtain ⟨φ, hφ_mem_set, hφ_fix, _⟩ := hFix_ax g 0 hg hg_ax hg2_le_δ₂
    obtain ⟨hφ_m, hφ_ax, hφ_norm_le⟩ := (mem_backusCutFixedPtSet_iff hN2 α g 0 φ).mp hφ_mem_set
    rw [abs_zero, add_zero] at hφ_norm_le
    set v : EuclideanSpace ℝ (Fin N) → ℝ := obliqueEquatorSol hN φ (fun _ ↦ 0)
    have hv_eq_lift : v = obliqueEquatorSol hN φ (liftEquatorialFn (fun _ ↦ 0)) := by
      rw [hlift0]
    obtain ⟨hv_m, _, _, hv_apriori⟩ := hlin hφ_m hψ0_mem
    rw [← hv_eq_lift] at hv_m hv_apriori
    rw [hψ0_norm, add_zero] at hv_apriori
    have hφ_cont : ContinuousOn φ (Metric.sphere 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α φ).mp hφ_m).2.2.1.continuousOn.mono sphere_subset_closedBall
    have hv_sol : IsObliqueEquatorSolution hN1 φ (fun _ ↦ 0) v :=
      isObliqueEquatorSolution_obliqueEquatorSol hN hφ_cont continuousOn_const
    have hv_ax : IsAxiallySymmetric hN2 v :=
      isAxiallySymmetric_of_isObliqueEquatorSolution_const hN2 0 hv_sol hφ_ax
    have hv_cd1 : ContDiffOn ℝ 1 v (Metric.closedBall 0 1) :=
      ((memCkHolderClosedBall_def 1 1 α v).mp hv_m).2.2.1
    have hv_cd2 : ContDiffOn ℝ 2 v (Metric.ball 0 1) :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.1
    have hv_harm : ∀ x ∈ Metric.ball 0 1, Δ v x = 0 :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.2.1
    have hv_bdry : ∀ x ∈ Metric.sphere 0 1, partialLastClosedBall hN1 v x = φ x :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.2.2.1
    have hv_eq : ∀ x ∈ unitEquator hN1, v x = 0 :=
      ((isObliqueEquatorSolution_def hN1 _ _ _).mp hv_sol).2.2.2.2
    obtain ⟨_, _, hTcut_sphere⟩ := backusCutNonlinOp_axiallySymmetric hN hα0 hα1 0 hφ_m hφ_ax
    set u : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ h + heightPotential hN1 x + v x
    have hu_backus : IsInteriorBackusSolution g u := by
      rw [isInteriorBackusSolution_def]
      refine ⟨(contDiffOn_const.add (contDiff_heightPotential hN1).contDiffOn).add hv_cd1,
        (contDiffOn_const.add (contDiff_heightPotential hN1).contDiffOn).add hv_cd2, ?_, ?_⟩
      · intro x hx
        exact laplacian_add_const_heightPotential hN1 hv_cd2 hv_harm h hx
      · intro x hx
        have hgx_nn : 0 ≤ g x := by
          have habs := abs_sub_one_le_ckHolderNorm hα0 hg (sphere_subset_closedBall hx)
          have h1 : |g x - 1| ≤ 1 / 2 := habs.trans (hg_small.trans hδ₀_half)
          linarith [(abs_le.mp h1).1]
        have hsq_eq : ‖fderivWithin ℝ u (Metric.closedBall 0 1) x‖ ^ 2 = g x ^ 2 := by
          rw [norm_fderivWithin_sq_add_heightPotential hN1 hv_cd1 h (sphere_subset_closedBall hx),
            hv_bdry x hx]
          have hfix_x :
              (1 / 2 : ℝ) * (g x ^ 2 - 1 - backusCutNonlinOp hN (fun _ ↦ 0) φ x) = φ x := by
            simpa only [backusCutFixedPtOp_apply] using hφ_fix (sphere_subset_closedBall hx)
          have hgrad_eq : gradSqClosedBall v x = backusCutNonlinOp hN (fun _ ↦ 0) φ x := by
            rw [hv_eq_lift]
            exact (hTcut_sphere hx).symm
          rw [hgrad_eq]
          linarith
        exact (sq_eq_sq₀ (norm_nonneg _) hgx_nn).mp hsq_eq
    have hu_m : MemCkHolderClosedBall 1 1 α u :=
      memCkHolderClosedBall_add
        (memCkHolderClosedBall_add (memCkHolderClosedBall_const hα0.le hα1 h) hf_mem) hv_m
    have hu_ax : IsAxiallySymmetric hN2 u :=
      isAxiallySymmetric_add hN2
        (isAxiallySymmetric_add hN2 (isAxiallySymmetric_const hN2 h)
          (isAxiallySymmetric_heightPotential hN2)) hv_ax
    have hu_eq : ∀ x ∈ unitEquator hN1, u x = h := fun x hx ↦ by
      dsimp only [u]
      rw [heightPotential_apply, ((mem_unitEquator_iff hN1).mp hx).2, hv_eq x hx]
      ring
    have huf_eq : (fun x ↦ u x - h - heightPotential hN1 x) = v :=
      funext fun x ↦ by dsimp only [u]; ring
    have hv_norm_le : ckHolderNorm 1 1 α v ≤ C_lin * ckHolderNorm 1 1 α φ := by
      have h1 : 0 ≤ ckHolderNorm 1 1 α (partialLastClosedBall hN1 v) :=
        ckHolderNorm_nonneg 1 1 α _
      have h2 : 0 ≤ weightedEqHessHolderNorm hN1 α v := by
        rw [weightedEqHessHolderNorm_def]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ holderNormOn_nonneg _ _ _
      linarith
    have hu_est : ckHolderNorm 1 1 α (fun x ↦ u x - h - heightPotential hN1 x) ≤
        C * ckHolderNorm 1 1 α (fun x ↦ g x - 1) := by
      rw [huf_eq]
      calc ckHolderNorm 1 1 α v
          ≤ C_lin * ckHolderNorm 1 1 α φ := hv_norm_le
        _ ≤ C_lin * ckHolderNorm 1 1 α (fun x ↦ g x ^ 2 - 1) :=
            mul_le_mul_of_nonneg_left hφ_norm_le hC_lin_pos.le
        _ ≤ C_lin * (C₀ * (ckHolderNorm 1 1 α (fun x ↦ g x - 1) + 2) *
              ckHolderNorm 1 1 α (fun x ↦ g x - 1)) :=
            mul_le_mul_of_nonneg_left hsq_le hC_lin_pos.le
        _ ≤ C_lin * (C₀ * (δ₀ + 2) * ckHolderNorm 1 1 α (fun x ↦ g x - 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
                (ckHolderNorm_nonneg 1 1 α _)) hC_lin_pos.le
        _ = C * ckHolderNorm 1 1 α (fun x ↦ g x - 1) := by dsimp only [C]; ring
    exact ⟨u, hu_backus, hu_m, hu_ax, hu_eq, hu_est⟩

/-- Remark following Theorem 1.1 (`main.tex`, lines 308–310): any $x_N$-odd solution $u$ obtained
in Theorem 1.1 (i) automatically vanishes on the equator $\mathcal{E}$. -/
theorem eq_zero_on_unitEquator_of_isOddLast (hN : 1 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsOddLast hN u) : ∀ x ∈ unitEquator hN, u x = 0 :=
  fun _ hx ↦ isOddLast_eq_zero_on_unitEquator hN hu hx

/-! ### Intended-Domain Non-Vacuity Witness ($N = 3$, $\alpha = 1/2$) -/

/-- Joint non-vacuity witness for **Theorem 1.1** in the physical dimension $N = 3$ with
$\alpha = 1/2$: there exist a non-constant boundary datum
$g \in C^{3/2}_{\mathrm{even}}(\overline{B}) \cap C^{3/2}_{\mathrm{ax}}(\overline{B})$
(with $g(e_3) \ne g(0)$) and classical Backus solutions $u_{\mathrm{odd}}$ (odd in $x_3$,
vanishing on $\mathcal{E}$) and $u_{\mathrm{ax}}$ (axially symmetric, equal to $1$ on
$\mathcal{E}$) both satisfying the interior Backus problem on the unit ball $B \subset \mathbb{R}^3$
and the quantitative stability estimates of Theorem 1.1. -/
theorem nonvacuity_interiorBackus_dim3 :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
      g (eLast (N := 3) (by omega)) ≠ g 0 ∧
      MemCkHolderClosedBall 1 1 (1 / 2) g ∧
      IsEvenLast (by omega) g ∧
      IsAxiallySymmetric (by omega) g ∧
      (∃ u_odd : EuclideanSpace ℝ (Fin 3) → ℝ,
        IsInteriorBackusSolution g u_odd ∧
        MemCkHolderClosedBall 1 1 (1 / 2) u_odd ∧
        IsOddLast (by omega) u_odd ∧
        ∀ x ∈ unitEquator (N := 3) (by omega), u_odd x = 0) ∧
      (∃ u_ax : EuclideanSpace ℝ (Fin 3) → ℝ,
        IsInteriorBackusSolution g u_ax ∧
        MemCkHolderClosedBall 1 1 (1 / 2) u_ax ∧
        IsAxiallySymmetric (by omega) u_ax ∧
        ∀ x ∈ unitEquator (N := 3) (by omega), u_ax x = 1) := by
  have hN3 : (3 : ℕ) ≤ 3 := le_rfl
  have hN1 : (1 : ℕ) ≤ 3 := by omega
  have hN2 : (2 : ℕ) ≤ 3 := by omega
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨δ₀, hδ₀_pos, C, _, hEven, hAx⟩ :=
    exists_interiorBackus_local_solution (N := 3) hN3 hα0 hα1
  set p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ heightPotential hN1 x * heightPotential hN1 x
  have hf_m : MemCkHolderClosedBall 1 1 (1 / 2) (heightPotential hN1) :=
    memCkHolderClosedBall_heightPotential hN1 hα0 hα1
  have hp_m : MemCkHolderClosedBall 1 1 (1 / 2) p := memCkHolderClosedBall_one_mul hf_m hf_m
  have hp_ev : IsEvenLast hN1 p := by
    rw [isEvenLast_def]
    intro x _
    dsimp only [p]
    rw [heightPotential_apply, heightPotential_apply, lastCoord_reflectLast]
    ring
  have hp_ax : IsAxiallySymmetric hN2 p :=
    isAxiallySymmetric_mul hN2 (isAxiallySymmetric_heightPotential hN2)
      (isAxiallySymmetric_heightPotential hN2)
  set ε : ℝ := δ₀ / (ckHolderNorm 1 1 (1 / 2) p + 1)
  have hε_pos : 0 < ε := div_pos hδ₀_pos (by linarith [ckHolderNorm_nonneg 1 1 (1 / 2) p])
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + ε * p x
  have hg_m : MemCkHolderClosedBall 1 1 (1 / 2) g :=
    memCkHolderClosedBall_add (memCkHolderClosedBall_const hα0.le hα1 1)
      (memCkHolderClosedBall_smul ε hp_m)
  have hg_ev : IsEvenLast hN1 g :=
    isEvenLast_add hN1 (isEvenLast_const hN1 1) (isEvenLast_smul hN1 ε hp_ev)
  have hg_ax : IsAxiallySymmetric hN2 g :=
    isAxiallySymmetric_add hN2 (isAxiallySymmetric_const hN2 1)
      (isAxiallySymmetric_smul hN2 ε hp_ax)
  have hgm1_eq : (fun x ↦ g x - 1) = fun x ↦ ε * p x := funext fun x ↦ by dsimp only [g]; ring
  have hg_small : ckHolderNorm 1 1 (1 / 2) (fun x ↦ g x - 1) ≤ δ₀ := by
    rw [hgm1_eq, ckHolderNorm_smul ε hp_m, abs_of_pos hε_pos]
    have hden_pos : 0 < ckHolderNorm 1 1 (1 / 2) p + 1 := by
      linarith [ckHolderNorm_nonneg 1 1 (1 / 2) p]
    have hfrac : ckHolderNorm 1 1 (1 / 2) p / (ckHolderNorm 1 1 (1 / 2) p + 1) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    calc ε * ckHolderNorm 1 1 (1 / 2) p
        = δ₀ * (ckHolderNorm 1 1 (1 / 2) p / (ckHolderNorm 1 1 (1 / 2) p + 1)) := by
          dsimp only [ε]; ring
      _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left hfrac hδ₀_pos.le
      _ = δ₀ := mul_one δ₀
  have hg_nonconst : g (eLast hN1) ≠ g 0 := by
    dsimp only [g, p]
    rw [heightPotential_apply, heightPotential_apply, lastCoord_eLast, lastCoord_def]
    simp only [PiLp.zero_apply]
    linarith
  obtain ⟨u_odd, huo_sol, huo_m, huo_odd, _⟩ := hEven g hg_m hg_ev hg_small
  obtain ⟨u_ax, hua_sol, hua_m, hua_ax, hua_eq, _⟩ := hAx g 1 hg_m hg_ax hg_small
  exact ⟨g, hg_nonconst, hg_m, hg_ev, hg_ax,
    ⟨u_odd, huo_sol, huo_m, huo_odd, eq_zero_on_unitEquator_of_isOddLast hN1 huo_odd⟩,
    ⟨u_ax, hua_sol, hua_m, hua_ax, hua_eq⟩⟩

end Papers.arxiv_2212_00413
