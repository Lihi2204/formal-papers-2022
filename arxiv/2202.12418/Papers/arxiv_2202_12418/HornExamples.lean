module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Zorii, "On the role of the point at
   infinity in Deny's principle of positivity of mass for Riesz potentials",
   arXiv:2202.12418 (v1), https://arxiv.org/abs/2202.12418. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12418.PositivityOfMass

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Horn-Shaped Rotation Bodies, Example 1.9, Corollary 4.6(b), and Example 4.7

This module builds on `Papers.arxiv_2202_12418.PositivityOfMass` to formalize the explicit
three-dimensional Newtonian ($\alpha = 2$, $n = 3$) rotation-body examples and the general
infinite-capacity thin set of Natalia Zorii's paper in Lean with standard axioms:
1. **Rotation bodies $F_1$ and $F_2$ (`Example 1.9`,
   Eqs. `\label{descr}`–`\label{ex2}`)**:
   definition of `hornSet`, the algebraic horn `algebraicHornSet` ($F_1$ with
   $\varrho_1(x_1) = x_1^{-s}$, $s \in [0, \infty)$), and the exponential horn
   `exponentialHornSet` ($F_2$ with $\varrho_2(x_1) = \exp(-x_1^s)$, $s \in (0, \infty)$).
2. **Thinness at infinity dichotomy (`Example 1.9`)**:
   - $F_1$ is **not** inner $2$-thin at infinity in $\mathbb{R}^3$ for any $s \in [0, \infty)$, so
     Deny's strengthened principle of positivity of mass (`Theorem 1.2`) holds on $F_1$.
   - $F_2$ **is** inner $2$-thin at infinity in $\mathbb{R}^3$ for every $s \in (0, \infty)$, so
     by `Theorem 1.4` there exist $\mu_0, \nu_0 \in \mathfrak{M}^+$ with $\kappa_2 \mu_0 =
     \kappa_2 \nu_0$ nearly everywhere on $F_2$ and $\nu_0(\mathbb{R}^3) < \mu_0(\mathbb{R}^3)$.
3. **Newtonian capacity dichotomy for $F_2$ (`Example 4.7`)**:
   $c_2(F_2) = \infty$ for $0 < s \le 1$, whereas $c_2(F_2) < \infty$ for $s > 1$; hence
   $c_2(F_2) < \infty \iff s > 1$.
4. **Existence of an $\alpha$-thin set at infinity of infinite capacity (`Corollary 4.6(b)`)**:
   for every $0 < \alpha \le 2$ with $\alpha < n$, there exists $A_0 \subseteq \mathbb{R}^n$ that is
   inner $\alpha$-thin at infinity with $c_\alpha(A_0) = \infty$ (witnessed in general dimension by
   a dyadic sequence of unit balls $\bigcup_{k \ge 1} \overline{B}(2^k e_1, 1)$ and in
   $\mathbb{R}^3$ for $\alpha = 2$ by $F_2$ at $s = 1$).

## Main declarations
* `hornSet`, `algebraicHornSet`, `exponentialHornSet`
* `not_isInnerRieszThinAtInfinity_algebraicHornSet`,
  `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn_algebraicHornSet`
* `isInnerRieszThinAtInfinity_exponentialHornSet`,
  `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_exponentialHornSet`
* `Papers.arxiv_2202_12418.innerRieszCapacity_exponentialHornSet_eq_top`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_exponentialHornSet_lt_top`,
  `Papers.arxiv_2202_12418.innerRieszCapacity_exponentialHornSet_lt_top_iff`
* `Papers.arxiv_2202_12418.exists_isInnerRieszThinAtInfinity_and_innerRieszCapacity_eq_top`

## Source correspondence
* Section 1, Example 1.9 (`\label{ex}`, Eqs. `\label{descr}`):
  `hornSet`, `algebraicHornSet`, `exponentialHornSet`,
  `not_isInnerRieszThinAtInfinity_algebraicHornSet`,
  `measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn_algebraicHornSet`,
  `isInnerRieszThinAtInfinity_exponentialHornSet`,
  `exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_exponentialHornSet`.
* Section 4, Corollary 4.6(b):
  `exists_isInnerRieszThinAtInfinity_and_innerRieszCapacity_eq_top`.
* Section 4, Example 4.7:
  `innerRieszCapacity_exponentialHornSet_eq_top`,
  `innerRieszCapacity_exponentialHornSet_lt_top`,
  `innerRieszCapacity_exponentialHornSet_lt_top_iff`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12418

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Rotation bodies $F_1$ and $F_2$ (Example 1.9 `\label{ex}`,
Eqs. `\label{descr}`–`\label{ex2}`) -/

/-- The rotation body $\{x \in \mathbb{R}^3 : 0 \le x_1 < \infty,\ x_2^2 + x_3^2 \le
\varrho(x_1)^2\}$ around the first coordinate axis with profile
$\varrho : \mathbb{R} \to \mathbb{R}$ (Section 1, Example 1.9, Eq. `\label{descr}`). -/
@[expose] def hornSet (ϱ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ (ϱ (x 0)) ^ 2}

theorem hornSet_def (ϱ : ℝ → ℝ) :
    hornSet ϱ = {x | 0 ≤ x 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ (ϱ (x 0)) ^ 2} := rfl

@[simp, grind =] theorem mem_hornSet_iff {ϱ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hornSet ϱ ↔ 0 ≤ x 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ (ϱ (x 0)) ^ 2 := Iff.rfl

/-- The algebraic horn $F_1 \subseteq \mathbb{R}^3$ with profile $\varrho_1(x_1) := x_1^{-s}$ for
$s \in [0, \infty)$ (Section 1, Example 1.9, Eq. `\label{descr}`). -/
@[expose] def algebraicHornSet (s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  hornSet (fun t ↦ t ^ (-s))

theorem algebraicHornSet_def (s : ℝ) :
    algebraicHornSet s = hornSet (fun t ↦ t ^ (-s)) := rfl

@[simp, grind =] theorem mem_algebraicHornSet_iff {s : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ algebraicHornSet s ↔ 0 ≤ x 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ (x 0 ^ (-s)) ^ 2 := Iff.rfl

/-- The exponential horn $F_2 \subseteq \mathbb{R}^3$ with profile $\varrho_2(x_1) := \exp(-x_1^s)$
for $s \in (0, \infty)$ (Section 1, Example 1.9, Eq. `\label{ex2}`). -/
@[expose] def exponentialHornSet (s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  hornSet (fun t ↦ Real.exp (-(t ^ s)))

theorem exponentialHornSet_def (s : ℝ) :
    exponentialHornSet s = hornSet (fun t ↦ Real.exp (-(t ^ s))) := rfl

@[simp, grind =] theorem mem_exponentialHornSet_iff {s : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ exponentialHornSet s ↔ 0 ≤ x 0 ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ (Real.exp (-(x 0 ^ s))) ^ 2 :=
  Iff.rfl

/-! ### 2. Auxiliary geometric capacity, harmonic-sum, and coordinate helpers -/

private noncomputable def r3Pt (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x₀, x₁, x₂]

@[simp] private lemma r3Pt_apply_zero (x₀ x₁ x₂ : ℝ) : r3Pt x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] private lemma r3Pt_apply_one (x₀ x₁ x₂ : ℝ) : r3Pt x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] private lemma r3Pt_apply_two (x₀ x₁ x₂ : ℝ) : r3Pt x₀ x₁ x₂ 2 = x₂ := rfl

private lemma euclidean3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma euclidean3_coord_abs_le_norm (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x i| ≤ ‖x‖ :=
  (Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)

private lemma sum_inv_image_le {s t : Finset ℕ} {f : ℕ → ℕ}
    (hinj : Set.InjOn f (s : Set ℕ)) (hmem : ∀ k ∈ s, f k ∈ t) :
    ∑ k ∈ s, (1 : ℝ) / (f k : ℝ) ≤ ∑ d ∈ t, (1 : ℝ) / (d : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
      simp only [Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hfa_mem : f a ∈ t := hmem a (Finset.mem_insert_self a s)
      have hsub_mem : ∀ k ∈ s, f k ∈ t.erase (f a) := by
        intro k hk
        refine Finset.mem_erase.mpr ⟨fun heq ↦ ha ?_, hmem k (Finset.mem_insert_of_mem hk)⟩
        have hka := hinj (Finset.mem_insert_of_mem hk) (Finset.mem_insert_self a s) heq
        rwa [hka] at hk
      have ih' := ih (hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))) hsub_mem
      calc (1 : ℝ) / (f a : ℝ) + ∑ k ∈ s, (1 : ℝ) / (f k : ℝ)
          ≤ (1 : ℝ) / (f a : ℝ) + ∑ d ∈ t.erase (f a), (1 : ℝ) / (d : ℝ) :=
            add_le_add_right ih' _
        _ = ∑ d ∈ t, (1 : ℝ) / (d : ℝ) :=
            Finset.add_sum_erase t (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hfa_mem

private lemma sum_inv_le_one_add_log : ∀ M : ℕ, 1 ≤ M →
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (M : ℝ)
  | 0, hM => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have hm1 : 1 ≤ m + 1 := by omega
      have ih := sum_inv_le_one_add_log (m + 1) hm1
      have h_split : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h_split, Finset.sum_insert (by simp)]
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hratio_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hpos2 hpos1
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hratio_pos
        rw [Real.log_div hpos2.ne' hpos1.ne', inv_div] at h1
        have heq : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma innerRieszCapacity_translate_of_isCompact {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (p : EuclideanSpace ℝ (Fin n)) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    innerRieszCapacity n α ((fun x ↦ p + x) '' K) = innerRieszCapacity n α K := by
  have h1 : innerRieszCapacity n α ((fun x ↦ p + x) '' K) ≤
      ENNReal.ofReal ((1 : ℝ) ^ ((n : ℝ) - α)) * innerRieszCapacity n α K :=
    innerRieszCapacity_image_le_of_lipschitzOn_isSigmaCompact hαn zero_lt_one hK.isSigmaCompact
      (continuous_const.add continuous_id).continuousOn fun x _ z _ ↦ by
        simp [add_sub_add_left_eq_sub]
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
  have hK_eq : K = (fun x ↦ (-p) + x) '' ((fun x ↦ p + x) '' K) := by
    ext x; simp [add_left_comm]
  have h2 : innerRieszCapacity n α ((fun x ↦ (-p) + x) '' ((fun x ↦ p + x) '' K)) ≤
      ENNReal.ofReal ((1 : ℝ) ^ ((n : ℝ) - α)) *
        innerRieszCapacity n α ((fun x ↦ p + x) '' K) :=
    innerRieszCapacity_image_le_of_lipschitzOn_isSigmaCompact hαn zero_lt_one
      (hK.image (continuous_const.add continuous_id)).isSigmaCompact
      (continuous_const.add continuous_id).continuousOn fun x _ z _ ↦ by
        simp [add_sub_add_left_eq_sub]
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul, ← hK_eq] at h2
  exact le_antisymm h1 h2

private lemma innerRieszCapacity_closedBall_unit {n : ℕ} {α : ℝ} (hαn : α < (n : ℝ))
    (p : EuclideanSpace ℝ (Fin n)) :
    innerRieszCapacity n α (closedBall p 1) = innerRieszCapacity n α (closedBall 0 1) := by
  have himg : closedBall p 1 = (fun x ↦ p + x) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp only [mem_closedBall, dist_eq_norm, sub_zero, mem_image]
    exact ⟨fun hx ↦ ⟨x - p, by simpa [norm_sub_rev] using hx, add_sub_cancel p x⟩,
      by rintro ⟨z, hz, rfl⟩; simpa using hz⟩
  rw [himg]
  exact innerRieszCapacity_translate_of_isCompact hαn p (isCompact_closedBall 0 1)

private lemma innerRieszCapacity_closedBall_unit_pos {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) :
    0 < innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (innerRieszCapacity_ball_pos hα0 hαn 0 zero_lt_one).trans_le
    (innerRieszCapacity_mono ball_subset_closedBall)

private lemma exists_unit_vector_euclid {n : ℕ} (hn : 0 < n) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 := by
  let v : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ 1)
  have hv0 : v ≠ 0 := fun h ↦ by
    have := congr_fun (congr_arg (WithLp.equiv 2 (Fin n → ℝ)) h) ⟨0, hn⟩
    simp [v] at this
  exact ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩

/-! ### 3. Shell capacity bounds for rotation bodies $F_1$ and $F_2$ -/

private lemma hornSet_shell_capacity_lower_bound {ϱ : ℝ → ℝ} {j : ℕ} (hj : 2 ≤ j)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hϱ : ∀ t : ℝ, (2 : ℝ) ^ j ≤ t → t ≤ (2 : ℝ) ^ j + (2 : ℝ) ^ (j - 1) → r ≤ ϱ t) :
    let c₀ := (innerRieszCapacity 3 2 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal
    let M := Nat.ceil ((2 : ℝ) ^ (j - 1) / r)
    (c₀ * (2 : ℝ) ^ (j - 1) / 4) / (1 + c₀ * (1 + Real.log (M : ℝ))) ≤
      (innerRieszCapacity 3 2
        (hornSet ϱ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  set B₀ : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
  have hc₀_pos_enn : 0 < innerRieszCapacity 3 2 B₀ := innerRieszCapacity_closedBall_unit_pos hα0 hαn
  have hc₀_lt_enn : innerRieszCapacity 3 2 B₀ < ⊤ :=
    innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))
  set c₀ : ℝ := (innerRieszCapacity 3 2 B₀).toReal
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos hc₀_pos_enn.ne' hc₀_lt_enn.ne
  obtain ⟨γ₀, hγ₀_eq, hγ₀_mem, _, hγ₀_cap⟩ :=
    isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn (isBounded_closedBall (x := 0) (r := 1))
  have := (mem_equilibriumSuperharmonicClass_iff.mp
    (isInnerRieszEquilibriumMeasure_iff.mp hγ₀_eq).1).1.isLocallyFiniteMeasure
  have hγ₀_conc : IsConcentratedOn γ₀ B₀ := by
    have hc := hγ₀_mem.isConcentratedOn_closure hα0 hαn
    rwa [isClosed_closedBall.closure_eq] at hc
  have hγ₀_univ : γ₀ univ = ENNReal.ofReal c₀ := by
    rw [hγ₀_cap, ENNReal.ofReal_toReal hc₀_lt_enn.ne]
  have hγ₀_pot : ∀ z, rieszPotential 3 2 γ₀ z ≤ 1 :=
    rieszPotential_le_one_of_isInnerRieszEquilibriumMeasure hα0 hα2 hαn hγ₀_eq
  set L : ℝ := (2 : ℝ) ^ (j - 1)
  have hL_pos : 0 < L := by positivity
  set M : ℕ := Nat.ceil (L / r)
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hL_pos hr0)).ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hLr_le_M : L / r ≤ (M : ℝ) := Nat.le_ceil (L / r)
  set δ : ℝ := L / (4 * (M : ℝ))
  have hδ_pos : 0 < δ := div_pos hL_pos (by positivity)
  have hδ_le_r4 : δ ≤ r / 4 := by
    have h1 : L ≤ r * (M : ℝ) := mul_comm (M : ℝ) r ▸ (div_le_iff₀ hr0).mp hLr_le_M
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ_le_1 : δ ≤ 1 := by linarith
  let p : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦
    r3Pt ((2 : ℝ) ^ j + ((k : ℝ) + 1 / 2) * (L / (M : ℝ))) 0 0
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦ closedBall (p k) δ
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    hornSet ϱ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)}
  have hB_sub_S : ∀ k < M, B k ⊆ S := by
    intro k hk x hxB
    rw [mem_closedBall, dist_eq_norm] at hxB
    have hx0_diff : |x 0 - p k 0| ≤ δ := by
      have h := euclidean3_coord_abs_le_norm (x - p k) 0
      simpa only [PiLp.sub_apply] using h.trans hxB
    have hx1_diff : |x 1| ≤ δ := by
      have h := euclidean3_coord_abs_le_norm (x - p k) 1
      simp only [PiLp.sub_apply, p, r3Pt_apply_one, sub_zero] at h
      exact h.trans hxB
    have hx2_diff : |x 2| ≤ δ := by
      have h := euclidean3_coord_abs_le_norm (x - p k) 2
      simp only [PiLp.sub_apply, p, r3Pt_apply_two, sub_zero] at h
      exact h.trans hxB
    rw [abs_le] at hx0_diff
    simp only [p, r3Pt_apply_zero] at hx0_diff
    have hk_ge : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_le : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
    have hstep_pos : 0 < L / (M : ℝ) := div_pos hL_pos hM_pos
    have hx0_lo : (2 : ℝ) ^ j ≤ x 0 := by
      have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1 / 4) * (L / (M : ℝ)) := by positivity
      dsimp only [δ] at hx0_diff
      have h2 : ((k : ℝ) + 1 / 2) * (L / (M : ℝ)) - L / (4 * (M : ℝ)) =
          ((k : ℝ) + 1 / 4) * (L / (M : ℝ)) := by ring
      linarith
    have hx0_hi : x 0 ≤ (2 : ℝ) ^ j + L := by
      dsimp only [δ] at hx0_diff
      have h1 : ((k : ℝ) + 1 / 2) * (L / (M : ℝ)) + L / (4 * (M : ℝ)) ≤
          (M : ℝ) * (L / (M : ℝ)) := by
        have h2 : ((k : ℝ) + 1 / 2) * (L / (M : ℝ)) + L / (4 * (M : ℝ)) =
            ((k : ℝ) + 3 / 4) * (L / (M : ℝ)) := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le
      rw [mul_div_cancel₀ _ hM_pos.ne'] at h1
      linarith
    have hx0_nn : 0 ≤ x 0 := le_trans (by positivity) hx0_lo
    have hr_le_ϱx : r ≤ ϱ (x 0) := hϱ (x 0) hx0_lo hx0_hi
    have hx1_sq : (x 1) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ_pos])
    have hx2_sq : (x 2) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hδ_pos])
    have hrad_sq : (x 1) ^ 2 + (x 2) ^ 2 ≤ (ϱ (x 0)) ^ 2 := by
      have h2δ_le_r : δ ^ 2 + δ ^ 2 ≤ r ^ 2 := by nlinarith
      refine (add_le_add hx1_sq hx2_sq).trans (h2δ_le_r.trans (sq_le_sq.mpr ?_))
      rw [abs_of_pos hr0, abs_of_pos (hr0.trans_le hr_le_ϱx)]
      exact hr_le_ϱx
    refine ⟨⟨hx0_nn, hrad_sq⟩, ?_, ?_⟩
    · rw [sub_zero]
      have h0 : |x 0| ≤ ‖x‖ := euclidean3_coord_abs_le_norm x 0
      rw [abs_of_nonneg hx0_nn] at h0
      exact hx0_lo.trans h0
    · rw [sub_zero]
      have h2j : (2 : ℝ) ^ j = 2 * L := by
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1 + 1) := by congr 1; omega
        rw [hpow, pow_succ']
      have h2j1 : (2 : ℝ) ^ (j + 1) = 4 * L := by rw [pow_succ', h2j]; ring
      have hnorm_sq : ‖x‖ ^ 2 < ((2 : ℝ) ^ (j + 1)) ^ 2 := by
        rw [euclidean3_norm_sq, h2j1]
        have hx0_sq : (x 0) ^ 2 ≤ (3 * L) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hx0_nn, abs_of_pos (by positivity)]; linarith)
        have h2δ1 : 2 * δ ^ 2 ≤ 1 := by nlinarith
        have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith [norm_nonneg x, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))]
  let T : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun k z ↦ p k + δ • z
  have hT_cont : ∀ k, Continuous (T k) := fun _ ↦
    continuous_const.add (continuous_id.const_smul δ)
  let γ : ℕ → Measure (EuclideanSpace ℝ (Fin 3)) := fun k ↦
    ENNReal.ofReal δ • γ₀.map (T k)
  have hγ_univ : ∀ k, γ k univ = ENNReal.ofReal (δ * c₀) := fun k ↦ by
    rw [_root_.smul_apply, Measure.map_apply (hT_cont k).measurable MeasurableSet.univ,
      preimage_univ, hγ₀_univ, smul_eq_mul, ENNReal.ofReal_mul hδ_pos.le]
  have hγ_conc : ∀ k, IsConcentratedOn (γ k) (B k) := fun k ↦ by
    rw [isConcentratedOn_iff, _root_.smul_apply,
      Measure.map_apply (hT_cont k).measurable measurableSet_closedBall.compl, smul_eq_mul]
    have hpre : T k ⁻¹' (B k)ᶜ ⊆ B₀ᶜ := fun z hz ↦ by
      simp only [mem_compl_iff, mem_preimage, B, B₀, mem_closedBall, dist_eq_norm, T,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ_pos.le, sub_zero] at hz ⊢
      intro hz1
      exact hz (mul_le_of_le_one_right hδ_pos.le hz1)
    rw [measure_mono_null hpre (isConcentratedOn_iff.mp hγ₀_conc), mul_zero]
  have hγ_pot_le1 : ∀ k x, rieszPotential 3 2 (γ k) x ≤ 1 := fun k x ↦ by
    rw [rieszPotential_smul, rieszPotential_def,
      lintegral_map (measurable_rieszKernel 3 2).of_uncurry_left (hT_cont k).measurable]
    let z₀ : EuclideanSpace ℝ (Fin 3) := δ⁻¹ • (x - p k)
    have hker_eq : ∀ z, rieszKernel 3 2 x (T k z) =
        (ENNReal.ofReal δ)⁻¹ * rieszKernel 3 2 z₀ z := fun z ↦ by
      have hdiff : x - T k z = δ • (z₀ - z) := by
        simp only [T, z₀, smul_sub, smul_inv_smul₀ hδ_pos.ne']
        abel
      by_cases hxz : z₀ = z
      · have hxTk : x = T k z := by
          dsimp only [T]
          rw [← hxz]
          dsimp only [z₀]
          rw [smul_inv_smul₀ hδ_pos.ne', add_sub_cancel]
        rw [hxTk, hxz, rieszKernel_diag_eq_top hαn, rieszKernel_diag_eq_top hαn,
          ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
      · have hxTk : x ≠ T k z := fun h ↦ hxz (by
          dsimp only [z₀]; rw [h, add_sub_cancel_left, inv_smul_smul₀ hδ_pos.ne'])
        rw [rieszKernel_of_ne hxTk, rieszKernel_of_ne hxz, hdiff, norm_smul,
          Real.norm_of_nonneg hδ_pos.le]
        rw [show (2 : ℝ) - ((3 : ℕ) : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one,
          Real.rpow_neg_one, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
          ENNReal.ofReal_inv_of_pos hδ_pos]
    simp_rw [hker_eq]
    rw [lintegral_const_mul _ (measurable_rieszKernel 3 2).of_uncurry_left, ← rieszPotential_def,
      ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hδ_pos).ne' ENNReal.ofReal_ne_top,
      one_mul]
    exact hγ₀_pot z₀
  have hγ_pot_off : ∀ m k, m ≠ k → ∀ x ∈ B m,
      rieszPotential 3 2 (γ k) x ≤ ENNReal.ofReal (c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) := by
    intro m k hmk x hxB
    rw [rieszPotential_smul, rieszPotential_def,
      lintegral_map (measurable_rieszKernel 3 2).of_uncurry_left (hT_cont k).measurable]
    have hae_B₀ : ∀ᵐ z ∂γ₀, z ∈ B₀ := ae_iff.mpr (isConcentratedOn_iff.mp hγ₀_conc)
    have hx_diff : |x 0 - p m 0| ≤ δ := by
      rw [mem_closedBall, dist_eq_norm] at hxB
      have h0 : |x 0 - p m 0| ≤ ‖x - p m‖ := by
        simpa only [PiLp.sub_apply] using euclidean3_coord_abs_le_norm (x - p m) 0
      exact h0.trans hxB
    have hker_bd : ∀ᵐ z ∂γ₀,
        rieszKernel 3 2 x (T k z) ≤ ENNReal.ofReal (2 * (M : ℝ) / (|(m : ℝ) - (k : ℝ)| * L)) := by
      filter_upwards [hae_B₀] with z hzB
      rw [mem_closedBall, dist_zero_right] at hzB
      have hz0 : |z 0| ≤ 1 := (euclidean3_coord_abs_le_norm z 0).trans hzB
      have hcoord : (1 / 2 : ℝ) * (|(m : ℝ) - (k : ℝ)| * (L / (M : ℝ))) ≤ ‖x - T k z‖ := by
        have h0 : |x 0 - T k z 0| ≤ ‖x - T k z‖ := by
          simpa only [PiLp.sub_apply] using euclidean3_coord_abs_le_norm (x - T k z) 0
        refine le_trans ?_ h0
        simp only [T, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r3Pt_apply_zero]
        have hmk_pos : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
          have : (m : ℤ) ≠ (k : ℤ) := by exact_mod_cast hmk
          have h1 : (1 : ℤ) ≤ |(m : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr this)
          exact_mod_cast h1
        have hstep : 0 < L / (M : ℝ) := div_pos hL_pos hM_pos
        rw [abs_le] at hx_diff hz0
        simp only [p, r3Pt_apply_zero] at hx_diff
        have hcenter_diff : |((m : ℝ) - (k : ℝ)) * (L / (M : ℝ))| =
            |(m : ℝ) - (k : ℝ)| * (L / (M : ℝ)) := by
          rw [abs_mul, abs_of_pos hstep]
        have h_eq : x 0 - ((2 : ℝ) ^ j + ((k : ℝ) + 1 / 2) * (L / (M : ℝ)) + δ * z 0) =
            ((m : ℝ) - (k : ℝ)) * (L / (M : ℝ)) +
              (x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))) - δ * z 0 := by ring
        rw [h_eq]
        have hδz : |δ * z 0| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ_pos]
          exact mul_le_of_le_one_right hδ_pos.le (abs_le.mpr hz0)
        have habs_sub : |((m : ℝ) - (k : ℝ)) * (L / (M : ℝ))| -
            |x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))| - |δ * z 0| ≤
            |((m : ℝ) - (k : ℝ)) * (L / (M : ℝ)) +
              (x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))) - δ * z 0| := by
          have ha1 := abs_sub_abs_le_abs_sub
            (((m : ℝ) - (k : ℝ)) * (L / (M : ℝ)))
            (-(x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))))
          rw [sub_neg_eq_add, abs_neg] at ha1
          have ha2 := abs_sub_abs_le_abs_sub
            (((m : ℝ) - (k : ℝ)) * (L / (M : ℝ)) +
              (x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))))
            (δ * z 0)
          linarith
        rw [hcenter_diff] at habs_sub
        dsimp only [δ] at hx_diff hδz
        have h1 : |x 0 - ((2 : ℝ) ^ j + ((m : ℝ) + 1 / 2) * (L / (M : ℝ)))| ≤
            L / (4 * (M : ℝ)) := abs_le.mpr hx_diff
        have h3 : (1 / 2 : ℝ) * (L / (M : ℝ)) ≤
            (1 / 2 : ℝ) * (|(m : ℝ) - (k : ℝ)| * (L / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hstep.le hmk_pos) (by norm_num)
        linarith [show L / (4 * (M : ℝ)) + L / (4 * (M : ℝ)) = (1 / 2 : ℝ) * (L / (M : ℝ)) by ring]
      have hmk_ne : (m : ℝ) ≠ (k : ℝ) := by exact_mod_cast hmk
      have hmk_pos : 0 < |(m : ℝ) - (k : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hmk_ne)
      have hdist_pos : 0 < ‖x - T k z‖ := lt_of_lt_of_le (by positivity) hcoord
      have hne : x ≠ T k z := fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist_pos; exact lt_irrefl 0 hdist_pos
      rw [rieszKernel_of_ne hne, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -(1 : ℝ) by norm_num,
        Real.rpow_neg_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_le_comm₀ hdist_pos (by positivity), inv_div]
      calc |(m : ℝ) - (k : ℝ)| * L / (2 * (M : ℝ))
          = (1 / 2 : ℝ) * (|(m : ℝ) - (k : ℝ)| * (L / (M : ℝ))) := by ring
        _ ≤ ‖x - T k z‖ := hcoord
    calc ENNReal.ofReal δ * ∫⁻ z, rieszKernel 3 2 x (T k z) ∂γ₀
        ≤ ENNReal.ofReal δ *
            ∫⁻ _, ENNReal.ofReal (2 * (M : ℝ) / (|(m : ℝ) - (k : ℝ)| * L)) ∂γ₀ :=
          mul_le_mul_of_nonneg_left (lintegral_mono_ae hker_bd) zero_le
      _ = ENNReal.ofReal δ *
            (ENNReal.ofReal (2 * (M : ℝ) / (|(m : ℝ) - (k : ℝ)| * L)) * γ₀ univ) := by
          rw [lintegral_const]
      _ = ENNReal.ofReal (c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) := by
          rw [hγ₀_univ, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ_pos.le]
          congr 1
          dsimp only [δ]
          field_simp [hM_pos.ne', hL_pos.ne']
          ring
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) := ∑ k ∈ Finset.range M, γ k
  have hsum_meas : ∀ (s : Finset ℕ) (E : Set (EuclideanSpace ℝ (Fin 3))),
      (∑ k ∈ s, γ k) E = ∑ k ∈ s, γ k E := by
    intro s E
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hν_univ : ν univ = ENNReal.ofReal (c₀ * L / 4) := by
    dsimp only [ν]
    rw [hsum_meas]
    simp only [hγ_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    congr 1
    dsimp only [δ]
    field_simp [hM_pos.ne']
  have hν_conc : IsConcentratedOn ν S := by
    rw [isConcentratedOn_iff]
    dsimp only [ν]
    rw [hsum_meas]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < M := Finset.mem_range.mp hk
    exact measure_mono_null (compl_subset_compl.mpr (hB_sub_S k hk_lt))
      (isConcentratedOn_iff.mp (hγ_conc k))
  let U : ℝ := 1 + c₀ * (1 + Real.log (M : ℝ))
  have hU_pos : 0 < U := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_ge1)
    dsimp only [U]; positivity
  have hν_pot_on : ∀ m ∈ Finset.range M, ∀ x ∈ B m, rieszPotential 3 2 ν x ≤ ENNReal.ofReal U := by
    intro m hm x hxB
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hpot_sum : rieszPotential 3 2 ν x = ∑ k ∈ Finset.range M, rieszPotential 3 2 (γ k) x := by
      dsimp only [ν]
      induction Finset.range M using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, rieszPotential_add, Finset.sum_insert ha, ih]
    rw [hpot_sum]
    have hterm_le : ∀ k ∈ Finset.range M,
        rieszPotential 3 2 (γ k) x ≤
          ENNReal.ofReal (if k = m then 1 else c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) := by
      intro k _
      split_ifs with hkm
      · subst hkm; simpa using hγ_pot_le1 k x
      · exact hγ_pot_off m k (Ne.symm hkm) x hxB
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range M) (p := (· = m))]
    have hdiag : ∑ k ∈ (Finset.range M).filter (· = m),
        (if k = m then (1 : ℝ) else c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) = 1 := by
      have hfeq : (Finset.range M).filter (· = m) = {m} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hm_lt, h⟩⟩
      rw [hfeq, Finset.sum_singleton]; simp
    rw [hdiag]
    have hoff : ∑ k ∈ (Finset.range M).filter (fun k ↦ ¬ (k = m)),
        (if k = m then (1 : ℝ) else c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) ≤
        c₀ * (1 + Real.log (M : ℝ)) := by
      have hsimpl : ∑ k ∈ (Finset.range M).filter (fun k ↦ ¬ (k = m)),
          (if k = m then (1 : ℝ) else c₀ / (2 * |(m : ℝ) - (k : ℝ)|)) =
          ∑ k ∈ (Finset.range M).filter (· ≠ m), c₀ / (2 * |(m : ℝ) - (k : ℝ)|) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≠ m := (Finset.mem_filter.mp hk).2
        simp [hkm]
      rw [hsimpl]
      have hsplit2 :
          ∑ k ∈ (Finset.range M).filter (· ≠ m), c₀ / (2 * |(m : ℝ) - (k : ℝ)|) =
          (∑ k ∈ (Finset.range M).filter (· < m), c₀ / (2 * ((m - k : ℕ) : ℝ))) +
          (∑ k ∈ (Finset.range M).filter (m < ·), c₀ / (2 * ((k - m : ℕ) : ℝ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (s := (Finset.range M).filter (· ≠ m)) (p := (· < m))]
        congr 1
        · have hfeq : ((Finset.range M).filter (· ≠ m)).filter (· < m) =
              (Finset.range M).filter (· < m) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
          rw [hfeq]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := (Finset.mem_filter.mp hk).2
          have habs : |(m : ℝ) - (k : ℝ)| = ((m - k : ℕ) : ℝ) := by
            rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hkm)), Nat.cast_sub hkm.le]
          rw [habs]
        · have hfeq : ((Finset.range M).filter (· ≠ m)).filter (fun k ↦ ¬ (k < m)) =
              (Finset.range M).filter (m < ·) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfeq]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hmk : m < k := (Finset.mem_filter.mp hk).2
          have habs : |(m : ℝ) - (k : ℝ)| = ((k - m : ℕ) : ℝ) := by
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hmk)), Nat.cast_sub hmk.le]
          rw [habs]
      rw [hsplit2]
      have hleft_le :
          ∑ k ∈ (Finset.range M).filter (· < m), c₀ / (2 * ((m - k : ℕ) : ℝ)) ≤
          (c₀ / 2) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
        have hrew : ∀ k : ℕ, c₀ / (2 * ((m - k : ℕ) : ℝ)) =
            (c₀ / 2) * ((1 : ℝ) / ((m - k : ℕ) : ℝ)) := fun k ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_inv_image_le ?_ ?_) (by positivity)
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ < m := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
          have hk₂' : k₂ < m := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
          omega
        · intro k hk
          have hkm : k < m := (Finset.mem_filter.mp hk).2
          refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
          have : m < M := hm_lt
          omega
      have hright_le :
          ∑ k ∈ (Finset.range M).filter (m < ·), c₀ / (2 * ((k - m : ℕ) : ℝ)) ≤
          (c₀ / 2) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
        have hrew : ∀ k : ℕ, c₀ / (2 * ((k - m : ℕ) : ℝ)) =
            (c₀ / 2) * ((1 : ℝ) / ((k - m : ℕ) : ℝ)) := fun k ↦ by ring
        simp_rw [hrew, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_inv_image_le ?_ ?_) (by positivity)
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : m < k₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
          have hk₂' : m < k₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
          dsimp only at heq
          omega
        · intro k hk
          have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hmk : m < k := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hlog := sum_inv_le_one_add_log M hM_ge1
      nlinarith
    dsimp only [U]
    linarith
  have hν_energy_le : rieszEnergy 3 2 ν ≤ ENNReal.ofReal (U * (c₀ * L / 4)) := by
    rw [rieszEnergy_def, rieszMutualEnergy_def]
    have hsum_int : ∫⁻ x, rieszPotential 3 2 ν x ∂ν =
        ∑ m ∈ Finset.range M, ∫⁻ x, rieszPotential 3 2 ν x ∂(γ m) := by
      have haux : ∀ s : Finset ℕ,
          ∫⁻ x, rieszPotential 3 2 ν x ∂(∑ m ∈ s, γ m) =
            ∑ m ∈ s, ∫⁻ x, rieszPotential 3 2 ν x ∂(γ m) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, lintegral_add_measure, Finset.sum_insert ha, ih]
      exact haux (Finset.range M)
    rw [hsum_int]
    have hterm_int : ∀ m ∈ Finset.range M,
        ∫⁻ x, rieszPotential 3 2 ν x ∂(γ m) ≤ ENNReal.ofReal (U * (δ * c₀)) := by
      intro m hm
      have hae_Bm : ∀ᵐ x ∂(γ m), x ∈ B m := ae_iff.mpr (isConcentratedOn_iff.mp (hγ_conc m))
      calc ∫⁻ x, rieszPotential 3 2 ν x ∂(γ m)
          ≤ ∫⁻ _, ENNReal.ofReal U ∂(γ m) :=
            lintegral_mono_ae (hae_Bm.mono fun x hx ↦ hν_pot_on m hm x hx)
        _ = ENNReal.ofReal U * γ m univ := by rw [lintegral_const]
        _ = ENNReal.ofReal (U * (δ * c₀)) := by
            rw [hγ_univ m, ← ENNReal.ofReal_mul hU_pos.le]
    refine (Finset.sum_le_sum hterm_int).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [δ]
    have : (M : ℝ) * (U * (L / (4 * (M : ℝ)) * c₀)) = U * (c₀ * L / 4) := by
      field_simp [hM_pos.ne']
    exact le_of_eq this
  have hν_pos : 0 < ν univ := by
    rw [hν_univ]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hν_top : ν univ ≠ ⊤ := by rw [hν_univ]; exact ENNReal.ofReal_ne_top
  have hν_fin : IsFiniteRieszEnergy 3 2 ν :=
    ⟨⟨fun x ↦ ⟨univ, univ_mem, hν_top.lt_top⟩⟩,
      hν_energy_le.trans_lt ENNReal.ofReal_lt_top⟩
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := (ν univ)⁻¹ • ν
  have hμ_fin : IsFiniteRieszEnergy 3 2 μ := hν_fin.smul (ENNReal.inv_ne_top.mpr hν_pos.ne')
  have hμ_conc : IsConcentratedOn μ S := by
    rw [isConcentratedOn_iff, _root_.smul_apply, isConcentratedOn_iff.mp hν_conc, smul_eq_mul,
      mul_zero]
  have hμ_1 : μ univ = 1 := by
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν_pos.ne' hν_top]
  have hμ_E_le : rieszEnergy 3 2 μ ≤ ENNReal.ofReal (U / (c₀ * L / 4)) := by
    have hE_eq : rieszEnergy 3 2 μ = ((ν univ)⁻¹ * (ν univ)⁻¹) * rieszEnergy 3 2 ν := by
      simp only [μ, rieszEnergy_def, rieszMutualEnergy_smul_left,
        rieszMutualEnergy_smul_right, mul_assoc]
    rw [hE_eq]
    calc ((ν univ)⁻¹ * (ν univ)⁻¹) * rieszEnergy 3 2 ν
        ≤ ((ν univ)⁻¹ * (ν univ)⁻¹) * ENNReal.ofReal (U * (c₀ * L / 4)) :=
          mul_le_mul_of_nonneg_left hν_energy_le zero_le
      _ = ENNReal.ofReal (U / (c₀ * L / 4)) := by
          rw [hν_univ]
          have hmass_pos : 0 < c₀ * L / 4 := by positivity
          have hid : U * (c₀ * L / 4) =
              (c₀ * L / 4) * ((c₀ * L / 4) * (U / (c₀ * L / 4))) := by
            field_simp [hmass_pos.ne']
          rw [hid, ENNReal.ofReal_mul hmass_pos.le, ENNReal.ofReal_mul hmass_pos.le]
          have hcan : (ENNReal.ofReal (c₀ * L / 4))⁻¹ * ENNReal.ofReal (c₀ * L / 4) = 1 :=
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hmass_pos).ne' ENNReal.ofReal_ne_top
          calc (ENNReal.ofReal (c₀ * L / 4))⁻¹ * (ENNReal.ofReal (c₀ * L / 4))⁻¹ *
                (ENNReal.ofReal (c₀ * L / 4) *
                  (ENNReal.ofReal (c₀ * L / 4) * ENNReal.ofReal (U / (c₀ * L / 4))))
              = (ENNReal.ofReal (c₀ * L / 4))⁻¹ *
                  (((ENNReal.ofReal (c₀ * L / 4))⁻¹ * ENNReal.ofReal (c₀ * L / 4)) *
                    ENNReal.ofReal (c₀ * L / 4)) * ENNReal.ofReal (U / (c₀ * L / 4)) := by ring
            _ = ENNReal.ofReal (U / (c₀ * L / 4)) := by rw [hcan, one_mul, hcan, one_mul]
  have hcap_ge : ENNReal.ofReal ((c₀ * L / 4) / U) ≤ innerRieszCapacity 3 2 S := by
    have hinv_eq : (ENNReal.ofReal (U / (c₀ * L / 4)))⁻¹ =
        ENNReal.ofReal ((c₀ * L / 4) / U) := by
      rw [← ENNReal.ofReal_inv_of_pos (div_pos hU_pos (by positivity)), inv_div]
    rw [← hinv_eq]
    exact (ENNReal.inv_le_inv.mpr hμ_E_le).trans
      (le_iSup_of_le μ (le_iSup_of_le hμ_fin (le_iSup_of_le hμ_conc (le_iSup_of_le hμ_1 le_rfl))))
  have hS_bdd : Bornology.IsBounded S :=
    (isBounded_closedBall (x := 0) (r := (2 : ℝ) ^ (j + 1))).subset fun _ hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le
  have hS_lt : innerRieszCapacity 3 2 S < ⊤ := innerRieszCapacity_lt_top_of_isBounded hαn hS_bdd
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hS_lt.ne).mpr hcap_ge
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) hU_pos.le)] at hreal
  exact hreal

private lemma exponentialHornSet_shell_capacity_upper_bound {s : ℝ} (hs : 0 < s)
    {j : ℕ} (hj : 2 ≤ j) :
    (innerRieszCapacity 3 2
      (exponentialHornSet s ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal ≤
      (2 : ℝ) ^ ((4 : ℝ) + s) * (2 : ℝ) ^ ((j : ℝ) * (1 - s)) := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    exponentialHornSet s ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)}
  set a : ℝ := (2 : ℝ) ^ (j - 1)
  have ha_pos : 0 < a := by positivity
  set r : ℝ := Real.exp (-(a ^ s))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hS_geom : ∀ x ∈ S, a ≤ x 0 ∧ x 0 ≤ (2 : ℝ) ^ (j + 1) ∧ (x 1) ^ 2 + (x 2) ^ 2 ≤ r ^ 2 := by
    intro x ⟨hxF, hxlo, hxhi⟩
    rw [sub_zero] at hxlo hxhi
    have hx0_nn : 0 ≤ x 0 := hxF.1
    have hrad0 : (x 1) ^ 2 + (x 2) ^ 2 ≤ (Real.exp (-(x 0 ^ s))) ^ 2 := hxF.2
    have hrad_le1 : (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 := by
      have hexp1 : Real.exp (-(x 0 ^ s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hx0_nn s))
      nlinarith [Real.exp_pos (-(x 0 ^ s))]
    have hx0_ge_a : a ≤ x 0 := by
      by_contra hlt; push Not at hlt
      have h2j_eq : (2 : ℝ) ^ j = 2 * a := by
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1 + 1) := by congr 1; omega
        rw [hpow, pow_succ']
      have hxlo_sq : (2 * a) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← h2j_eq]
        exact pow_le_pow_left₀ (by positivity) hxlo 2
      have hsq : ‖x‖ ^ 2 < (2 * a) ^ 2 := by
        rw [euclidean3_norm_sq]
        have hx0_sq : (x 0) ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hx0_nn, abs_of_pos ha_pos]; exact hlt.le)
        have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
        nlinarith
      linarith
    have hx0_le : x 0 ≤ (2 : ℝ) ^ (j + 1) := by
      have h0 : |x 0| ≤ ‖x‖ := euclidean3_coord_abs_le_norm x 0
      rw [abs_of_nonneg hx0_nn] at h0
      exact h0.trans hxhi.le
    have hrad_r : (x 1) ^ 2 + (x 2) ^ 2 ≤ r ^ 2 := by
      have hexp_le : Real.exp (-(x 0 ^ s)) ≤ r :=
        Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow ha_pos.le hx0_ge_a hs.le))
      nlinarith [Real.exp_pos (-(x 0 ^ s))]
    exact ⟨hx0_ge_a, hx0_le, hrad_r⟩
  let ι : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ r3Pt t 0 0
  have hι_eq : ι = fun t : ℝ ↦ t • r3Pt 1 0 0 := by
    ext t i
    fin_cases i <;> simp [ι, r3Pt]
  have hι_cont : Continuous ι := by
    rw [hι_eq]
    exact continuous_id.smul continuous_const
  set I : Set ℝ := Icc (a - 1) ((2 : ℝ) ^ (j + 1) + 1)
  set lam : ℝ := 2 / (a ^ s)
  have hlam_pos : 0 < lam := div_pos two_pos (by positivity)
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal lam • (volume.restrict I).map ι
  have hI_vol : volume I = ENNReal.ofReal ((2 : ℝ) ^ (j + 1) + 1 - (a - 1)) := by
    rw [Real.volume_Icc]
  have hlen_pos : 0 < (2 : ℝ) ^ (j + 1) + 1 - (a - 1) := by
    have : a ≤ (2 : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hν_univ : ν univ = ENNReal.ofReal (lam * ((2 : ℝ) ^ (j + 1) + 1 - (a - 1))) := by
    rw [_root_.smul_apply, Measure.map_apply hι_cont.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, hI_vol, smul_eq_mul,
      ENNReal.ofReal_mul hlam_pos.le]
  have hν_top : ν univ ≠ ⊤ := by rw [hν_univ]; exact ENNReal.ofReal_ne_top
  have hν_adm : IsRieszAdmissible 3 2 ν := by
    refine ⟨⟨fun x ↦ ⟨univ, univ_mem, hν_top.lt_top⟩⟩, ?_⟩
    let xfar : EuclideanSpace ℝ (Fin 3) := r3Pt ((2 : ℝ) ^ (j + 1) + 2) 0 0
    refine ⟨xfar, ?_⟩
    rw [rieszPotential_smul, rieszPotential_def,
      lintegral_map (measurable_rieszKernel 3 2).of_uncurry_left hι_cont.measurable]
    have hker_le1 : ∀ t ∈ I, rieszKernel 3 2 xfar (ι t) ≤ 1 := by
      intro t ht
      have hdist : 1 ≤ ‖xfar - ι t‖ := by
        have h0 : |xfar 0 - ι t 0| ≤ ‖xfar - ι t‖ := by
          simpa only [PiLp.sub_apply] using euclidean3_coord_abs_le_norm (xfar - ι t) 0
        simp only [xfar, ι, r3Pt_apply_zero] at h0
        have ht_hi : t ≤ (2 : ℝ) ^ (j + 1) + 1 := ht.2
        rw [abs_of_nonneg (by linarith)] at h0
        linarith
      have hne : xfar ≠ ι t := fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist; linarith
      rw [rieszKernel_of_ne hne, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -(1 : ℝ) by norm_num,
        Real.rpow_neg_one]
      calc ENNReal.ofReal (‖xfar - ι t‖⁻¹)
          ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hdist)
        _ = 1 := ENNReal.ofReal_one
    have hlint_le : ∫⁻ t in I, rieszKernel 3 2 xfar (ι t) ∂volume ≤ volume I := by
      calc ∫⁻ t in I, rieszKernel 3 2 xfar (ι t) ∂volume
          ≤ ∫⁻ _ in I, (1 : ℝ≥0∞) ∂volume :=
            setLIntegral_mono' (μ := volume) measurableSet_Icc hker_le1
        _ = volume I := by simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
    calc ENNReal.ofReal lam * ∫⁻ t in I, rieszKernel 3 2 xfar (ι t) ∂volume
        ≤ ENNReal.ofReal lam * volume I := mul_le_mul_of_nonneg_left hlint_le zero_le
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [hI_vol]; exact ENNReal.ofReal_lt_top)
  have hν_ge1 : ∀ x ∈ S, (1 : ℝ≥0∞) ≤ rieszPotential 3 2 ν x := by
    intro x hxS
    obtain ⟨hx0_lo, hx0_hi, hrad_r⟩ := hS_geom x hxS
    rw [rieszPotential_smul, rieszPotential_def,
      lintegral_map (measurable_rieszKernel 3 2).of_uncurry_left hι_cont.measurable]
    let J : Set ℝ := Icc (x 0 + r) (x 0 + 1)
    have hJ_sub_I : J ⊆ I := fun t ⟨ht1, ht2⟩ ↦ ⟨by linarith, by linarith⟩
    have hker_J : ∀ t ∈ J, ENNReal.ofReal ((2 * (t - x 0))⁻¹) ≤ rieszKernel 3 2 x (ι t) := by
      intro t ⟨ht1, _⟩
      have hu_pos : 0 < t - x 0 := by linarith
      have hdist_le : ‖x - ι t‖ ≤ 2 * (t - x 0) := by
        have hsq : ‖x - ι t‖ ^ 2 ≤ (2 * (t - x 0)) ^ 2 := by
          rw [euclidean3_norm_sq]
          simp only [PiLp.sub_apply, ι, r3Pt_apply_zero, r3Pt_apply_one, r3Pt_apply_two, sub_zero]
          have hr_le_u : r ^ 2 ≤ (t - x 0) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos hu_pos]; linarith)
          nlinarith
        nlinarith [norm_nonneg (x - ι t)]
      by_cases hxit : x = ι t
      · rw [hxit, rieszKernel_diag_eq_top hαn]; exact le_top
      · rw [rieszKernel_of_ne hxit, show (2 : ℝ) - ((3 : ℕ) : ℝ) = -(1 : ℝ) by norm_num,
          Real.rpow_neg_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos_norm : 0 < ‖x - ι t‖ := norm_sub_pos_iff.mpr hxit
        exact inv_anti₀ hpos_norm hdist_le
    have hset_mono : ∫⁻ t in J, ENNReal.ofReal ((2 * (t - x 0))⁻¹) ∂volume ≤
        ∫⁻ t in I, rieszKernel 3 2 x (ι t) ∂volume :=
      (setLIntegral_mono' measurableSet_Icc hker_J).trans (lintegral_mono_set hJ_sub_I)
    have hint_J : ∫⁻ t in J, ENNReal.ofReal ((2 * (t - x 0))⁻¹) ∂volume =
        ENNReal.ofReal ((a ^ s) / 2) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (2 * (t - x 0))⁻¹) (Icc (x 0 + r) (x 0 + 1)) := by
        refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
        have : 0 < t - x 0 := by linarith [ht.1]
        positivity
      have hae_nn : ∀ᵐ t ∂(volume.restrict J), 0 ≤ (2 * (t - x 0))⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have : 0 < t - x 0 := by linarith [ht.1]
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hae_nn]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : x 0 + r ≤ x 0 + 1),
        intervalIntegral.integral_comp_sub_right (fun u ↦ (2 * u)⁻¹) (x 0)]
      simp only [add_sub_cancel_left, mul_inv, intervalIntegral.integral_const_mul]
      rw [integral_inv_of_pos hr_pos zero_lt_one, one_div, Real.log_inv,
        show r = Real.exp (-(a ^ s)) from rfl, Real.log_exp, neg_neg]
      ring
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal lam * ENNReal.ofReal ((a ^ s) / 2) := by
            rw [← ENNReal.ofReal_mul hlam_pos.le]
            dsimp only [lam]
            have h1 : 2 / a ^ s * (a ^ s / 2) = 1 := by field_simp [(by positivity : a ^ s ≠ 0)]
            rw [h1, ENNReal.ofReal_one]
      _ = ENNReal.ofReal lam * ∫⁻ t in J, ENNReal.ofReal ((2 * (t - x 0))⁻¹) ∂volume := by
            rw [hint_J]
      _ ≤ ENNReal.ofReal lam * ∫⁻ t in I, rieszKernel 3 2 x (ι t) ∂volume :=
            mul_le_mul_of_nonneg_left hset_mono zero_le
  have hS_bdd : Bornology.IsBounded S :=
    (isBounded_closedBall (x := 0) (r := (2 : ℝ) ^ (j + 1))).subset fun _ hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le
  obtain ⟨γS, hγS_eq, _, _, hγS_cap⟩ :=
    isInnerRieszEquilibriumMeasure_of_isBounded hα0 hα2 hαn hS_bdd
  have := (mem_equilibriumSuperharmonicClass_iff.mp
    (isInnerRieszEquilibriumMeasure_iff.mp hγS_eq).1).1.isLocallyFiniteMeasure
  have hν_mem : ν ∈ EquilibriumSuperharmonicClass 3 2 S := by
    rw [mem_equilibriumSuperharmonicClass_iff]
    refine ⟨hν_adm, ?_⟩
    rw [nearlyEverywhereOn_iff]
    have hemp : {x ∈ S | ¬ ((1 : ℝ≥0∞) ≤ rieszPotential 3 2 ν x)} = ∅ := by
      ext x; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hxS ↦ hν_ge1 x hxS
    rw [hemp, innerRieszCapacity_empty]
  have hγS_le_ν : γS univ ≤ ν univ :=
    measure_univ_le_of_rieszPotential_le hα0 hαn fun x ↦
      (isInnerRieszEquilibriumMeasure_iff.mp hγS_eq).2 ν hν_mem x
  have hcap_le_ν : innerRieszCapacity 3 2 S ≤ ν univ := by
    rwa [← hγS_cap]
  have hreal := (ENNReal.toReal_le_toReal (innerRieszCapacity_lt_top_of_isBounded hαn hS_bdd).ne
    hν_top).mpr hcap_le_ν
  rw [hν_univ, ENNReal.toReal_ofReal (mul_nonneg hlam_pos.le hlen_pos.le)] at hreal
  refine hreal.trans ?_
  dsimp only [lam, a]
  have hlen_le : (2 : ℝ) ^ (j + 1) + 1 - ((2 : ℝ) ^ (j - 1) - 1) ≤ 2 * (2 : ℝ) ^ (j + 1) := by
    have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    have h2j1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    linarith
  have has_eq : ((2 : ℝ) ^ (j - 1)) ^ s = (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * s) := by
    rw [← Real.rpow_natCast (2 : ℝ) (j - 1), ← Real.rpow_mul (by norm_num)]
  have hj1_eq : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) :=
    (Real.rpow_natCast (2 : ℝ) (j + 1)).symm
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub (by omega : 1 ≤ j)
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  calc (2 / ((2 : ℝ) ^ (j - 1)) ^ s) * ((2 : ℝ) ^ (j + 1) + 1 - ((2 : ℝ) ^ (j - 1) - 1))
      ≤ (2 / ((2 : ℝ) ^ (j - 1)) ^ s) * (2 * (2 : ℝ) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hlen_le (by positivity)
    _ = (2 : ℝ) ^ ((3 : ℝ) + s) * (2 : ℝ) ^ ((j : ℝ) * (1 - s)) := by
        rw [has_eq, hj1_eq, hj_cast]
        push_cast
        rw [div_eq_mul_inv, ← Real.rpow_neg h2_pos.le]
        have h2_one : ∀ x : ℝ, (2 : ℝ) * x = (2 : ℝ) ^ (1 : ℝ) * x := fun x ↦ by
          rw [Real.rpow_one]
        rw [h2_one ((2 : ℝ) ^ (-(((j : ℝ) - 1) * s))),
          h2_one ((2 : ℝ) ^ ((j : ℝ) + 1)),
          ← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos,
          ← Real.rpow_add h2_pos]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ ((4 : ℝ) + s) * (2 : ℝ) ^ ((j : ℝ) * (1 - s)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)

/-! ### 4. Example 1.9: Thinness dichotomy and positivity of mass on $F_1, F_2$ -/

/-- **Example 1.9**: For every $s \in [0, \infty)$, the algebraic horn
$F_1 = \{x \in \mathbb{R}^3 : 0 \le x_1 < \infty,\ x_2^2 + x_3^2 \le x_1^{-2s}\}$ is **not**
inner $2$-thin at infinity in $\mathbb{R}^3$. -/
theorem not_isInnerRieszThinAtInfinity_algebraicHornSet {s : ℝ} (hs : 0 ≤ s) :
    ¬ IsInnerRieszThinAtInfinity 3 2 (algebraicHornSet s) := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  intro hthin
  obtain ⟨γ, hγ⟩ :=
    (isInnerRieszThinAtInfinity_iff_exists_isInnerRieszEquilibriumMeasure hα0 hα2 hαn _).mp hthin
  have htfae := thinAtInfinity_tfae hα0 hα2 hαn (algebraicHornSet s)
  have hsum : Summable (fun j : ℕ ↦
      (innerRieszCapacity 3 2
        (algebraicHornSet s ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal /
        (2 : ℝ) ^ ((j : ℝ) * (((3 : ℕ) : ℝ) - 2))) :=
    ((htfae.out 1 4 rfl rfl).mp ⟨γ, hγ⟩) 0 2 (by norm_num)
  set c₀ := (innerRieszCapacity 3 2 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos
    (innerRieszCapacity_closedBall_unit_pos hα0 hαn).ne'
    (innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))).ne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (c₀ / 8) / (1 + c₀ * (1 + (s + 2) * Real.log 2))
  have hC_pos : 0 < C := by
    dsimp only [C]; positivity
  have hterm_ge : ∀ j : ℕ, 2 ≤ j →
      C * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
        (innerRieszCapacity 3 2
          (algebraicHornSet s ∩
            {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal /
          (2 : ℝ) ^ ((j : ℝ) * (((3 : ℕ) : ℝ) - 2)) := by
    intro j hj
    set rj : ℝ := ((2 : ℝ) ^ (j + 1)) ^ (-s)
    have hrj_pos : 0 < rj := by positivity
    have hrj_le1 : rj ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num))
      (neg_nonpos.mpr hs)
    have hϱ_bd : ∀ t : ℝ, (2 : ℝ) ^ j ≤ t → t ≤ (2 : ℝ) ^ j + (2 : ℝ) ^ (j - 1) →
        rj ≤ t ^ (-s) := by
      intro t ht1 ht2
      have ht_le : t ≤ (2 : ℝ) ^ (j + 1) := by
        have h2j1 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ']; ring
        have hle2 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) ht1) ht_le
        (neg_nonpos.mpr hs)
    have hlow := hornSet_shell_capacity_lower_bound (ϱ := fun t ↦ t ^ (-s)) hj hrj_pos hrj_le1 hϱ_bd
    set M : ℕ := Nat.ceil ((2 : ℝ) ^ (j - 1) / rj)
    have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1)) := by
      have hceil : (M : ℝ) ≤ (2 : ℝ) ^ (j - 1) / rj + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2_pos : (0 : ℝ) < 2 := by norm_num
      have hdiv_eq : (2 : ℝ) ^ (j - 1) / rj =
          (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) * s) := by
        dsimp only [rj]
        rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast (2 : ℝ) (j - 1), ← Real.rpow_natCast (2 : ℝ) (j + 1),
          ← Real.rpow_mul h2_pos.le, ← Real.rpow_add h2_pos]
      have hpow_le : (2 : ℝ) ^ (j - 1) / rj + 1 ≤
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1)) := by
        have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1) - 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1) - 1) := by
                refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                have hj1 : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show 3 ≤ j + 1 by omega)
                nlinarith
        have hsplit : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1)) =
            2 * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1) - 1) := by
          conv_lhs =>
            rw [show ((j + 1 : ℕ) : ℝ) * (s + 1) =
              1 + (((j + 1 : ℕ) : ℝ) * (s + 1) - 1) by ring,
              Real.rpow_add h2_pos, Real.rpow_one]
        have hsub_le : (2 : ℝ) ^ (j - 1) / rj ≤
            (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1) - 1) := by
          rw [hdiv_eq]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - ((1 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega : 1 ≤ j)
          rw [hj_cast]; push_cast; nlinarith
        linarith
      exact hceil.trans hpow_le
    have hlogM_le : Real.log (M : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (s + 2) * Real.log 2 := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by
        have : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        positivity
      calc Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * (s + 1))) :=
            Real.log_le_log hM_pos hM_le
        _ = ((j + 1 : ℕ) : ℝ) * (s + 1) * Real.log 2 := Real.log_rpow (by norm_num) _
        _ ≤ ((j + 1 : ℕ) : ℝ) * (s + 2) * Real.log 2 := by
            gcongr; linarith
    have hden_le : 1 + c₀ * (1 + Real.log (M : ℝ)) ≤
        ((j + 1 : ℕ) : ℝ) * (1 + c₀ * (1 + (s + 2) * Real.log 2)) := by
      have hj1_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
      nlinarith
    have hden_pos : 0 < 1 + c₀ * (1 + Real.log (M : ℝ)) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by
        have : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        exact_mod_cast this)
      positivity
    have hexp_eq : (2 : ℝ) ^ ((j : ℝ) * (((3 : ℕ) : ℝ) - 2)) = 2 * (2 : ℝ) ^ (j - 1) := by
      have h1 : (j : ℝ) * (((3 : ℕ) : ℝ) - 2) = (j : ℝ) := by norm_num
      rw [h1, Real.rpow_natCast]
      have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1 + 1) := by congr 1; omega
      rw [hpow, pow_succ']
    rw [hexp_eq, le_div_iff₀ (by positivity)]
    have h1 : C * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ (j - 1)) =
        (c₀ * (2 : ℝ) ^ (j - 1) / 4) /
          (((j + 1 : ℕ) : ℝ) * (1 + c₀ * (1 + (s + 2) * Real.log 2))) := by
      dsimp only [C]
      have hd1 : 1 + c₀ * (1 + (s + 2) * Real.log 2) ≠ 0 := by positivity
      have hd2 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2]
      ring
    rw [h1]
    exact (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le).trans hlow
  have hsum_shift : Summable (fun k : ℕ ↦
      (innerRieszCapacity 3 2
        (algebraicHornSet s ∩
          {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 2 + 1)})).toReal /
        (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2))) :=
    (summable_nat_add_iff 2).mpr hsum
  have hsum_harm : Summable (fun k : ℕ ↦ C * ((1 : ℝ) / ((k + 3 : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by simpa [Nat.add_assoc] using hterm_ge (k + 2) (by omega)) hsum_shift
  have hsum_harm' : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ)) := by
    have h := hsum_harm.mul_left C⁻¹
    exact h.congr fun k ↦ by rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp hsum_harm')

/-- **Example 1.9**: By `Theorem 1.2`, for every $s \in [0, \infty)$ and any
$\mu, \nu \in \mathfrak{M}^+$ on $\mathbb{R}^3$ satisfying $\kappa_2 \mu \le \kappa_2 \nu$ nearly
everywhere on $F_1$, we have $\mu(\mathbb{R}^3) \le \nu(\mathbb{R}^3)$. -/
theorem measure_univ_le_of_rieszPotential_le_nearlyEverywhereOn_algebraicHornSet
    {s : ℝ} (hs : 0 ≤ s) {μ ν : Measure (EuclideanSpace ℝ (Fin 3))}
    (hμ : IsRieszAdmissible 3 2 μ) (hν : IsRieszAdmissible 3 2 ν)
    (hle : NearlyEverywhereOn 3 2 (algebraicHornSet s)
      (fun x ↦ rieszPotential 3 2 μ x ≤ rieszPotential 3 2 ν x)) :
    μ univ ≤ ν univ :=
  measure_univ_le_of_not_isInnerRieszThinAtInfinity (by norm_num) le_rfl (by norm_num)
    (not_isInnerRieszThinAtInfinity_algebraicHornSet hs) hμ hν hle

private lemma innerRieszCapacity_lt_top_of_summable_dyadic {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hsum : Summable (fun j : ℕ ↦
      (innerRieszCapacity n α
        (A ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal)) :
    innerRieszCapacity n α A < ⊤ := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    if j = 0 then {x | ‖x - 0‖ < 1}
    else {x | (2 : ℝ) ^ (j - 1) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ j}
  have hB_meas : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦ by
    dsimp only [B]; split_ifs
    · exact (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    · exact (isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).measurableSet.inter
        ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
          continuous_const).measurableSet)
  have hcov : A ⊆ ⋃ j : ℕ, A ∩ B j := by
    intro x hxA
    by_cases hlt1 : ‖x - 0‖ < 1
    · refine mem_iUnion.mpr ⟨0, hxA, ?_⟩
      simpa [B] using hlt1
    · push Not at hlt1
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x - 0‖
      have hk_pow : (k : ℝ) < (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (Nat.lt_two_pow_self (n := k + 1)).le
      have hex : ∃ m : ℕ, ‖x - 0‖ < (2 : ℝ) ^ (m + 1) := ⟨k, hk.trans hk_pow⟩
      classical
      let m₀ := Nat.find hex
      refine mem_iUnion.mpr ⟨m₀ + 1, hxA, ?_⟩
      simp only [B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine ⟨?_, Nat.find_spec hex⟩
      rcases eq_or_ne m₀ 0 with hm0 | hm0
      · simpa [hm0] using hlt1
      · have hnot := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one)
        rw [show m₀ - 1 + 1 = m₀ by omega] at hnot
        exact not_lt.mp hnot
  have hsubadd := innerRieszCapacity_iUnion_inter_borel_le_tsum hα0 hαn A B hB_meas
  have hB0_lt : innerRieszCapacity n α (A ∩ B 0) < ⊤ :=
    innerRieszCapacity_lt_top_of_isBounded hαn
      ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).subset
        fun _ hx ↦ by rw [mem_closedBall, dist_eq_norm]; simp [B] at hx; simpa using hx.2.le)
  have hBj_lt : ∀ j : ℕ, innerRieszCapacity n α (A ∩ B (j + 1)) < ⊤ := fun j ↦
    innerRieszCapacity_lt_top_of_isBounded hαn
      ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := (2 : ℝ) ^ (j + 1))).subset fun _ hx ↦ by
          rw [mem_closedBall, dist_eq_norm]; simp [B] at hx; simpa using hx.2.2.le)
  have htail_eq : (∑' j : ℕ, innerRieszCapacity n α (A ∩ B (j + 1))) =
      ENNReal.ofReal (∑' j : ℕ, (innerRieszCapacity n α (A ∩ B (j + 1))).toReal) := by
    have hcongr : (fun j : ℕ ↦ innerRieszCapacity n α (A ∩ B (j + 1))) =
        fun j : ℕ ↦ ENNReal.ofReal (innerRieszCapacity n α (A ∩ B (j + 1))).toReal :=
      funext fun j ↦ (ENNReal.ofReal_toReal (hBj_lt j).ne).symm
    rw [hcongr]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum).symm
  have htsum_le : ∑' j : ℕ, innerRieszCapacity n α (A ∩ B j) ≤
      innerRieszCapacity n α (A ∩ B 0) +
        ENNReal.ofReal (∑' j : ℕ, (innerRieszCapacity n α (A ∩ B (j + 1))).toReal) := by
    rw [← htail_eq, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hsub : ∑ j ∈ s, innerRieszCapacity n α (A ∩ B j) ≤
        innerRieszCapacity n α (A ∩ B 0) +
          ∑ j ∈ s.erase 0, innerRieszCapacity n α (A ∩ B j) := by
      by_cases h0 : (0 : ℕ) ∈ s
      · rw [← Finset.add_sum_erase s _ h0]
      · rw [Finset.erase_eq_of_notMem h0]; exact le_add_of_nonneg_left zero_le
    refine hsub.trans (add_le_add_right ?_ _)
    have hinj : ∑ j ∈ s.erase 0, innerRieszCapacity n α (A ∩ B j) ≤
        ∑ k ∈ (s.erase 0).image (· - 1), innerRieszCapacity n α (A ∩ B (k + 1)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
      · intro a ha b hb hab
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        dsimp only at hab; omega
    exact hinj.trans (sum_le_tsum _)
  exact ((innerRieszCapacity_mono hcov).trans (hsubadd.trans htsum_le)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hB0_lt, ENNReal.ofReal_lt_top⟩)

/-- **Example 1.9**: For every $s \in (0, \infty)$, the exponential horn
$F_2 = \{x \in \mathbb{R}^3 : 0 \le x_1 < \infty,\ x_2^2 + x_3^2 \le \exp(-2 x_1^s)\}$ **is**
inner $2$-thin at infinity in $\mathbb{R}^3$. -/
theorem isInnerRieszThinAtInfinity_exponentialHornSet {s : ℝ} (hs : 0 < s) :
    IsInnerRieszThinAtInfinity 3 2 (exponentialHornSet s) := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  rw [isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular hα0 hα2 hαn]
  refine ⟨0, (not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn
    (by norm_num : (1 : ℝ) < 2) 0 (exponentialHornSet s)).mpr ?_⟩
  rw [← summable_nat_add_iff 2]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  set C : ℝ := (2 : ℝ) ^ ((4 : ℝ) + s)
  let r : ℝ := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg ENNReal.toReal_nonneg (by positivity))
    (fun k ↦ ?_) (((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left C).comp_injective
      (add_left_injective 2))
  have hup := exponentialHornSet_shell_capacity_upper_bound hs (j := k + 2) (by omega)
  have hexp_eq : (2 : ℝ) ^ (((k + 2 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2)) =
      (2 : ℝ) ^ ((k + 2 : ℕ) : ℝ) := by
    congr 1; norm_num
  rw [hexp_eq, div_le_iff₀ (by positivity)]
  refine hup.trans_eq ?_
  dsimp only [C, r, Function.comp_def]
  rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) (k + 2), ← Real.rpow_mul h2_pos.le,
    ← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos, ← Real.rpow_add h2_pos]
  congr 1; ring

/-- **Example 1.9**: By `Theorem 1.4`, since $F_2$ is inner $2$-thin at infinity
for every $s \in (0, \infty)$, there exist $\mu_0, \nu_0 \in \mathfrak{M}^+$ on $\mathbb{R}^3$
such that $\kappa_2 \mu_0 = \kappa_2 \nu_0$ nearly everywhere on $F_2$, yet
$\nu_0(\mathbb{R}^3) < \mu_0(\mathbb{R}^3)$. -/
theorem exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_exponentialHornSet
    {s : ℝ} (hs : 0 < s) :
    ∃ μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin 3)),
      IsRieszAdmissible 3 2 μ₀ ∧ IsRieszAdmissible 3 2 ν₀ ∧
      NearlyEverywhereOn 3 2 (exponentialHornSet s)
        (fun x ↦ rieszPotential 3 2 μ₀ x = rieszPotential 3 2 ν₀ x) ∧
      ν₀ univ < μ₀ univ :=
  exists_rieszPotential_eq_nearlyEverywhereOn_and_measure_univ_gt_of_isInnerRieszThinAtInfinity
    (by norm_num) le_rfl (by norm_num) (isInnerRieszThinAtInfinity_exponentialHornSet hs)

/-! ### 5. Example 4.7 and Corollary 4.6(b) -/

/-- **Example 4.7 (`\label{exx}`, infinite-capacity case)**: For $0 < s \le 1$, the exponential
horn $F_2 \subseteq \mathbb{R}^3$ has infinite Newtonian capacity $c_2(F_2) = \infty$. -/
theorem innerRieszCapacity_exponentialHornSet_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    innerRieszCapacity 3 2 (exponentialHornSet s) = ⊤ := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hα2 : (2 : ℝ) ≤ 2 := le_rfl
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  by_contra hlt
  have hlt' : innerRieszCapacity 3 2 (exponentialHornSet s) < ⊤ := lt_top_iff_ne_top.mpr hlt
  have htfae := finiteCapacity_tfae hα0 hα2 hαn (exponentialHornSet s)
  have hsum : Summable (fun j : ℕ ↦
      (innerRieszCapacity 3 2
        (exponentialHornSet s ∩
          {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal) :=
    ((htfae.out 1 2 rfl rfl).mp hlt') 0 2 (by norm_num)
  set c₀ := (innerRieszCapacity 3 2 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos
    (innerRieszCapacity_closedBall_unit_pos hα0 hαn).ne'
    (innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))).ne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (c₀ / 16) / (1 + c₀ * (1 + Real.log 2) + c₀ * 2)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hterm_ge : ∀ j : ℕ, 2 ≤ j →
      C ≤ (innerRieszCapacity 3 2
        (exponentialHornSet s ∩
          {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal := by
    intro j hj
    set a : ℝ := (2 : ℝ) ^ (j + 1)
    set rj : ℝ := Real.exp (-(a ^ s))
    have hrj_pos : 0 < rj := Real.exp_pos _
    have hrj_le1 : rj ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hϱ_bd : ∀ t : ℝ, (2 : ℝ) ^ j ≤ t → t ≤ (2 : ℝ) ^ j + (2 : ℝ) ^ (j - 1) →
        rj ≤ Real.exp (-(t ^ s)) := by
      intro t ht1 ht2
      have ht_le : t ≤ a := by
        have h2j1 : a = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by dsimp only [a]; rw [pow_succ']; ring
        have hle2 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact Real.exp_le_exp.mpr
        (neg_le_neg (Real.rpow_le_rpow (lt_of_lt_of_le (by positivity) ht1).le ht_le hs0.le))
    have hlow := hornSet_shell_capacity_lower_bound
      (ϱ := fun t ↦ Real.exp (-(t ^ s))) hj hrj_pos hrj_le1 hϱ_bd
    set M : ℕ := Nat.ceil ((2 : ℝ) ^ (j - 1) / rj)
    have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have has_le_a : a ^ s ≤ a := by
      have ha1 : (1 : ℝ) ≤ a := one_le_pow₀ (by norm_num)
      exact Real.rpow_le_self_of_one_le ha1 hs1
    have hM_le : (M : ℝ) ≤ 2 * Real.exp (2 * a) := by
      have hceil : (M : ℝ) ≤ (2 : ℝ) ^ (j - 1) / rj + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv_eq : (2 : ℝ) ^ (j - 1) / rj = (2 : ℝ) ^ (j - 1) * Real.exp (a ^ s) := by
        dsimp only [rj]; rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      have h2_le_exp : (2 : ℝ) ^ (j - 1) ≤ Real.exp a := by
        have ha_ge2 : (2 : ℝ) ^ (j - 1) ≤ a := pow_le_pow_right₀ (by norm_num) (by omega)
        exact ha_ge2.trans (by linarith [Real.add_one_le_exp a])
      have hexp_prod : (2 : ℝ) ^ (j - 1) * Real.exp (a ^ s) ≤ Real.exp (2 * a) := by
        calc (2 : ℝ) ^ (j - 1) * Real.exp (a ^ s)
            ≤ Real.exp a * Real.exp a :=
              mul_le_mul h2_le_exp (Real.exp_le_exp.mpr has_le_a)
                (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (2 * a) := by rw [← Real.exp_add]; ring_nf
      have h1_le : (1 : ℝ) ≤ Real.exp (2 * a) := Real.one_le_exp (by positivity)
      linarith
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log 2 + 2 * a := by
      calc Real.log (M : ℝ) ≤ Real.log (2 * Real.exp (2 * a)) :=
            Real.log_le_log hM_pos hM_le
        _ = Real.log 2 + Real.log (Real.exp (2 * a)) :=
            Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 2 + 2 * a := by rw [Real.log_exp]
    have ha_eq : a = 4 * (2 : ℝ) ^ (j - 1) := by
      dsimp only [a]
      have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j - 1 + 2) := by congr 1; omega
      rw [hpow, pow_add]; ring
    have hden_le : 1 + c₀ * (1 + Real.log (M : ℝ)) ≤
        (2 : ℝ) ^ (j - 1) * (1 + c₀ * (1 + Real.log 2) + c₀ * 8) := by
      have hL1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      have hlogM_le' : Real.log (M : ℝ) ≤ Real.log 2 + 8 * (2 : ℝ) ^ (j - 1) := by
        linarith [hlogM_le, ha_eq]
      have hcM : c₀ * Real.log (M : ℝ) ≤ c₀ * (Real.log 2 + 8 * (2 : ℝ) ^ (j - 1)) :=
        mul_le_mul_of_nonneg_left hlogM_le' hc₀_pos.le
      nlinarith [mul_nonneg hc₀_pos.le hlog2_pos.le]
    have hden_pos : 0 < 1 + c₀ * (1 + Real.log (M : ℝ)) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_ge1)
      positivity
    let C' : ℝ := (c₀ / 4) / (1 + c₀ * (1 + Real.log 2) + c₀ * 8)
    have hC'_le : C' ≤ (c₀ * (2 : ℝ) ^ (j - 1) / 4) / (1 + c₀ * (1 + Real.log (M : ℝ))) := by
      have h1 : C' = (c₀ * (2 : ℝ) ^ (j - 1) / 4) /
          ((2 : ℝ) ^ (j - 1) * (1 + c₀ * (1 + Real.log 2) + c₀ * 8)) := by
        dsimp only [C']
        field_simp [(by positivity : (2 : ℝ) ^ (j - 1) ≠ 0)]
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hCC' : C ≤ C' := by
      dsimp only [C, C']
      have hnum : c₀ / 16 = (c₀ / 4) / 4 := by ring
      rw [hnum, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [mul_pos hc₀_pos hlog2_pos])
    exact hCC'.trans (hC'_le.trans hlow)
  have hsum_shift : Summable (fun k : ℕ ↦
      (innerRieszCapacity 3 2
        (exponentialHornSet s ∩
          {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 2 + 1)})).toReal) :=
    (summable_nat_add_iff 2).mpr hsum
  have hconst_sum : Summable (fun _ : ℕ ↦ C) :=
    Summable.of_nonneg_of_le (fun _ ↦ hC_pos.le) (fun k ↦ hterm_ge (k + 2) (by omega)) hsum_shift
  have h0 : C = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_sum.tendsto_atTop_zero
  exact hC_pos.ne' h0

/-- **Example 4.7 (`\label{exx}`, finite-capacity case)**: For $s > 1$, the exponential horn
$F_2 \subseteq \mathbb{R}^3$ has finite Newtonian capacity $c_2(F_2) < \infty$. -/
theorem innerRieszCapacity_exponentialHornSet_lt_top {s : ℝ} (hs : 1 < s) :
    innerRieszCapacity 3 2 (exponentialHornSet s) < ⊤ := by
  have hα0 : (0 : ℝ) < 2 := by norm_num
  have hαn : (2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  refine innerRieszCapacity_lt_top_of_summable_dyadic hα0 hαn (exponentialHornSet s) ?_
  rw [← summable_nat_add_iff 2]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  set C : ℝ := (2 : ℝ) ^ ((4 : ℝ) + s)
  let r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun k ↦ ?_) (((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left C).comp_injective
      (add_left_injective 2))
  have hup := exponentialHornSet_shell_capacity_upper_bound (zero_lt_one.trans hs) (j := k + 2)
    (by omega)
  refine hup.trans_eq ?_
  dsimp only [C, r, Function.comp_def]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) (k + 2), ← Real.rpow_mul h2_pos.le]
  congr 2; ring

/-- **Example 4.7**: For $s \in (0, \infty)$, the exponential horn
$F_2 \subseteq \mathbb{R}^3$ satisfies $c_2(F_2) < \infty \iff s > 1$. -/
theorem innerRieszCapacity_exponentialHornSet_lt_top_iff {s : ℝ} (hs : 0 < s) :
    innerRieszCapacity 3 2 (exponentialHornSet s) < ⊤ ↔ 1 < s := by
  refine ⟨fun hlt ↦ ?_, innerRieszCapacity_exponentialHornSet_lt_top⟩
  by_contra hle; push Not at hle
  rw [innerRieszCapacity_exponentialHornSet_eq_top hs hle] at hlt
  exact lt_irrefl ⊤ hlt

/-- **Corollary 4.6(b)**: For every $n \in \mathbb{N}$ and $\alpha \in \mathbb{R}$
with $0 < \alpha \le 2$ and $\alpha < n$, there exists $A_0 \subseteq \mathbb{R}^n$ that is
inner $\alpha$-thin at infinity, yet has infinite inner $\alpha$-Riesz capacity
$c_\alpha(A_0) = \infty$. -/
theorem exists_isInnerRieszThinAtInfinity_and_innerRieszCapacity_eq_top {n : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαn : α < (n : ℝ)) :
    ∃ A₀ : Set (EuclideanSpace ℝ (Fin n)),
      IsInnerRieszThinAtInfinity n α A₀ ∧ innerRieszCapacity n α A₀ = ⊤ := by
  have hn_pos : 0 < n := Nat.cast_pos.mp (hα0.trans hαn)
  obtain ⟨u, hu⟩ := exists_unit_vector_euclid hn_pos
  let c : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ ((2 : ℝ) ^ (k + 2) + 2) • u
  let A₀ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : ℕ, closedBall (c k) 1
  have hc_norm : ∀ k : ℕ, ‖c k‖ = (2 : ℝ) ^ (k + 2) + 2 := fun k ↦ by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
  have hball_in_shell : ∀ k : ℕ, closedBall (c k) 1 ⊆
      A₀ ∩ {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 3)} := by
    intro k x hxk
    refine ⟨mem_iUnion.mpr ⟨k, hxk⟩, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hxk
      rw [sub_zero]
      have htri : ‖c k‖ ≤ ‖c k - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (c k - x) x
      rw [norm_sub_rev, hc_norm k] at htri
      linarith
    · rw [mem_closedBall, dist_eq_norm] at hxk
      rw [sub_zero]
      have htri : ‖x‖ ≤ ‖x - c k‖ + ‖c k‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - c k) (c k)
      rw [hc_norm k] at htri
      have h2k3 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ']
      have h2k2 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [← h4]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hshell_sub : ∀ j : ℕ,
      A₀ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)} ⊆
        if 2 ≤ j then closedBall (c (j - 2)) 1 else ∅ := by
    intro j x ⟨hxA, hxlo, hxhi⟩
    rw [sub_zero] at hxlo hxhi
    obtain ⟨k, hxk⟩ := mem_iUnion.mp hxA
    obtain ⟨_, hin2⟩ := hball_in_shell k hxk
    dsimp only [mem_ofPred_eq] at hin2
    rw [sub_zero] at hin2
    have hkj : k + 2 = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [hin2.2]
      · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [hin2.1]
    have hj2 : 2 ≤ j := by omega
    simp only [hj2, ↓reduceIte]
    have hk_eq : j - 2 = k := by omega
    rwa [hk_eq]
  set c₀ := (innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hc₀_pos : 0 < c₀ := ENNReal.toReal_pos
    (innerRieszCapacity_closedBall_unit_pos hα0 hαn).ne'
    (innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))).ne
  have hshell_cap_le : ∀ j : ℕ,
      (innerRieszCapacity n α
        (A₀ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal ≤ c₀ := by
    intro j
    have hcap_le : innerRieszCapacity n α
        (A₀ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)}) ≤
        innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      refine (innerRieszCapacity_mono (hshell_sub j)).trans ?_
      split_ifs
      · exact (innerRieszCapacity_closedBall_unit hαn (c (j - 2))).le
      · simp
    have hS_lt : innerRieszCapacity n α
        (A₀ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)}) < ⊤ :=
      innerRieszCapacity_lt_top_of_isBounded hαn
        ((isBounded_closedBall (x := 0) (r := (2 : ℝ) ^ (j + 1))).subset fun _ hx ↦ by
          rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le)
    have h1_lt : innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
      innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))
    exact (ENNReal.toReal_le_toReal hS_lt.ne h1_lt.ne).mpr hcap_le
  refine ⟨A₀, ?_, ?_⟩
  · rw [isInnerRieszThinAtInfinity_iff_exists_not_isInnerRieszRegular hα0 hα2 hαn]
    refine ⟨0, (not_isInnerRieszRegular_invertedSet_iff_summable hα0 hα2 hαn
      (by norm_num : (1 : ℝ) < 2) 0 A₀).mpr ?_⟩
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    let r : ℝ := (2 : ℝ) ^ (-((n : ℝ) - α))
    have hr_pos : 0 < r := by positivity
    have hr_lt1 : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (sub_pos.mpr hαn))
    refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg ENNReal.toReal_nonneg (by positivity))
      (fun j ↦ ?_) ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left c₀)
    have hr_pow : r ^ j = (2 : ℝ) ^ (-((j : ℝ) * ((n : ℝ) - α))) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((n : ℝ) - α))), ← Real.rpow_mul h2_pos.le]
      congr 1; ring
    rw [div_eq_mul_inv, ← Real.rpow_neg h2_pos.le, ← hr_pow]
    exact mul_le_mul_of_nonneg_right (hshell_cap_le j) (by positivity)
  · by_contra hlt
    have hlt' : innerRieszCapacity n α A₀ < ⊤ := lt_top_iff_ne_top.mpr hlt
    have htfae := finiteCapacity_tfae hα0 hα2 hαn A₀
    have hsum : Summable (fun j : ℕ ↦
        (innerRieszCapacity n α
          (A₀ ∩ {x | (2 : ℝ) ^ j ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (j + 1)})).toReal) :=
      ((htfae.out 1 2 rfl rfl).mp hlt') 0 2 (by norm_num)
    have hterm_ge : ∀ k : ℕ,
        c₀ ≤ (innerRieszCapacity n α
          (A₀ ∩ {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 3)})).toReal := by
      intro k
      have hcap_ge : innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
          innerRieszCapacity n α
            (A₀ ∩ {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 3)}) := by
        rw [← innerRieszCapacity_closedBall_unit hαn (c k)]
        exact innerRieszCapacity_mono (hball_in_shell k)
      have h1_lt : innerRieszCapacity n α (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
        innerRieszCapacity_lt_top_of_isBounded hαn (isBounded_closedBall (x := 0) (r := 1))
      have hS_lt : innerRieszCapacity n α
          (A₀ ∩ {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 3)}) < ⊤ :=
        innerRieszCapacity_lt_top_of_isBounded hαn
          ((isBounded_closedBall (x := 0) (r := (2 : ℝ) ^ (k + 3))).subset fun _ hx ↦ by
            rw [mem_closedBall, dist_eq_norm]; exact hx.2.2.le)
      exact (ENNReal.toReal_le_toReal h1_lt.ne hS_lt.ne).mpr hcap_ge
    have hsum_shift : Summable (fun k : ℕ ↦
        (innerRieszCapacity n α
          (A₀ ∩ {x | (2 : ℝ) ^ (k + 2) ≤ ‖x - 0‖ ∧ ‖x - 0‖ < (2 : ℝ) ^ (k + 2 + 1)})).toReal) :=
      (summable_nat_add_iff 2).mpr hsum
    have hconst_sum : Summable (fun _ : ℕ ↦ c₀) :=
      Summable.of_nonneg_of_le (fun _ ↦ hc₀_pos.le)
        (fun k ↦ by simpa [Nat.add_assoc] using hterm_ge k) hsum_shift
    have h0 : c₀ = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_sum.tendsto_atTop_zero
    exact hc₀_pos.ne' h0

end Papers.arxiv_2202_12418

