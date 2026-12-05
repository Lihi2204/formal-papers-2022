module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nikos Tsirivas,
"Simultaneous approximation of translation operators", arXiv:2202.09654 (v1),
https://arxiv.org/abs/2202.09654v1. Original paper copyright (c) 2022 Nikos Tsirivas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.Mergelyan
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Directional Phases, Disjoint Translated Discs, and Simultaneous Polynomial Approximation

This module develops the planar disc-separation geometry and Mergelyan simultaneous polynomial
approximation step underlying simultaneous approximation of directional translation operators on
entire functions:

1. **Unit-circle directional phases**: `Papers.arxiv_2202_09654.dirPhase` maps an angle parameter
   $\theta \in \mathbb{R}$ to $\exp(2\pi i \theta)$ on the unit circle, with injectivity on
   $[0, 1)$ and strict positivity of chord lengths $\|\exp(2\pi i (\theta_2 - \theta_1)) - 1\|$ for
   distinct $\theta_1, \theta_2 \in [0, 1)$.
2. **Disjointness of directionally shifted closed discs**: sufficient norm bounds on $w \in
   \mathbb{C}$ ensuring that $\overline{B}(0, r)$ and $\overline{B}(w e^{2\pi i \theta_j}, r)$ are
   pairwise disjoint.
3. **Topology of finite unions of pairwise-disjoint closed discs**: compactness and connectedness
   of the planar complement $\bigl(\bigcup_{i \in s} \overline{B}(c_i, r_i)\bigr)^c$.
4. **Simultaneous polynomial approximation on translated discs**: given distinct angles $\theta_1,
   \dots, \theta_{n_0} \in [0, 1)$ and radius $r \ge 0$, there exists a threshold $R \ge 0$ such
   that whenever $\|w\| > R$, any two entire functions $h, g : \mathbb{C} \to \mathbb{C}$ can be
   simultaneously approximated on $\overline{B}(0, r)$ by $P(z)$ and by $P(z + w e^{2\pi i
   \theta_j})$ for a single complex polynomial $P \in \mathbb{C}[X]$.

## Main declarations

* `Papers.arxiv_2202_09654.dirPhase`, `Papers.arxiv_2202_09654.dirPhase_def`,
  `Papers.arxiv_2202_09654.norm_dirPhase`, `Papers.arxiv_2202_09654.dirPhase_zero`,
  `Papers.arxiv_2202_09654.dirPhase_ne_of_mem_Ico`,
  `Papers.arxiv_2202_09654.norm_dirPhase_sub_one_pos_of_mem_Ico`.
* `Papers.arxiv_2202_09654.image_add_right_closedBall_zero`,
  `Papers.arxiv_2202_09654.disjoint_closedBall_zero_translate_of_two_mul_lt_norm`,
  `Papers.arxiv_2202_09654.disjoint_closedBall_translate_of_div_lt_norm`.
* `Papers.arxiv_2202_09654.isCompact_biUnion_closedBall`,
  `Papers.arxiv_2202_09654.isConnected_compl_biUnion_closedBall`.
* `Papers.arxiv_2202_09654.exists_threshold_forall_norm_gt_exists_polynomial_approx_translates`.

## Source correspondence

In `arXiv:2202.09654v1`, Section 2, proof of Proposition 2.1:
* Equations (3)–(4):
  `Papers.arxiv_2202_09654.disjoint_closedBall_zero_translate_of_two_mul_lt_norm`.
* Equations (5)–(8):
  `Papers.arxiv_2202_09654.dirPhase_ne_of_mem_Ico`,
  `Papers.arxiv_2202_09654.norm_dirPhase_sub_one_pos_of_mem_Ico`,
  `Papers.arxiv_2202_09654.disjoint_closedBall_translate_of_div_lt_norm`.
* Equation (9) and compact connected-complement property of $L$:
  `Papers.arxiv_2202_09654.isCompact_biUnion_closedBall`,
  `Papers.arxiv_2202_09654.isConnected_compl_biUnion_closedBall`.
* Equations (9)–(11):
  `Papers.arxiv_2202_09654.exists_threshold_forall_norm_gt_exists_polynomial_approx_translates`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2202_09654

/-! ### 1. Unit-circle directional phases -/

/-- The unit-circle directional phase $\exp(2\pi i \theta) \in \mathbb{C}$ associated with a real
angle parameter $\theta \in \mathbb{R}$. -/
noncomputable def dirPhase (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

/-- Explicit exponential formula for `Papers.arxiv_2202_09654.dirPhase`. -/
theorem dirPhase_def (θ : ℝ) :
    dirPhase θ = Complex.exp (2 * Real.pi * Complex.I * θ) :=
  rfl

/-- Every directional phase `Papers.arxiv_2202_09654.dirPhase θ` has unit modulus. -/
@[simp, grind =]
theorem norm_dirPhase (θ : ℝ) : ‖dirPhase θ‖ = 1 := by
  rw [dirPhase_def,
    show (2 : ℂ) * Real.pi * Complex.I * θ = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- At angle $\theta = 0$, the directional phase equals $1$. -/
@[simp]
theorem dirPhase_zero : dirPhase 0 = 1 := by
  simp [dirPhase_def]

private lemma dirPhase_mul_sub (θ₁ θ₂ : ℝ) :
    dirPhase θ₁ * dirPhase (θ₂ - θ₁) = dirPhase θ₂ := by
  rw [dirPhase_def, dirPhase_def, dirPhase_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Distinct angle parameters $\theta_1, \theta_2 \in [0, 1)$ determine distinct unit-circle
directional phases $\exp(2\pi i \theta_1) \neq \exp(2\pi i \theta_2)$. -/
theorem dirPhase_ne_of_mem_Ico {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) 1)
    (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) 1) (hne : θ₁ ≠ θ₂) :
    dirPhase θ₁ ≠ dirPhase θ₂ := by
  intro heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul :
      ((2 : ℂ) * Real.pi * Complex.I) * (θ₁ : ℂ) =
        ((2 : ℂ) * Real.pi * Complex.I) * ((θ₂ : ℂ) + (n : ℂ)) := by
    calc ((2 : ℂ) * Real.pi * Complex.I) * (θ₁ : ℂ)
        = 2 * Real.pi * Complex.I * θ₁ := by ring
      _ = 2 * Real.pi * Complex.I * θ₂ + n * (2 * Real.pi * Complex.I) := hn
      _ = ((2 : ℂ) * Real.pi * Complex.I) * ((θ₂ : ℂ) + (n : ℂ)) := by ring
  have hre : θ₁ = θ₂ + (n : ℝ) := by
    simpa using congrArg Complex.re (mul_left_cancel₀ h2piI hmul)
  have hn_gt : (-1 : ℤ) < n := by
    exact_mod_cast (by linarith [h₁.1, h₂.2] : (-1 : ℝ) < (n : ℝ))
  have hn_lt : n < (1 : ℤ) := by
    exact_mod_cast (by linarith [h₁.2, h₂.1] : (n : ℝ) < (1 : ℝ))
  have hn0 : n = 0 := by omega
  apply hne
  rw [hre, hn0]
  simp

/-- For distinct angle parameters $\theta_1, \theta_2 \in [0, 1)$, the chord length
$\|\exp(2\pi i (\theta_2 - \theta_1)) - 1\|$ is strictly positive. -/
theorem norm_dirPhase_sub_one_pos_of_mem_Ico {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) 1)
    (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) 1) (hne : θ₁ ≠ θ₂) :
    0 < ‖dirPhase (θ₂ - θ₁) - 1‖ := by
  rw [norm_pos_iff, sub_ne_zero]
  intro h1
  apply dirPhase_ne_of_mem_Ico h₁ h₂ hne
  rw [← dirPhase_mul_sub θ₁ θ₂, h1, mul_one]

/-! ### 2. Disjointness of closed discs under directional shifts -/

/-- Translating the origin-centered closed disc $\overline{B}(0, r) \subseteq \mathbb{C}$ on the
right by $c \in \mathbb{C}$ yields the closed disc $\overline{B}(c, r)$. -/
theorem image_add_right_closedBall_zero (c : ℂ) (r : ℝ) :
    (fun z : ℂ ↦ z + c) '' Metric.closedBall (0 : ℂ) r = Metric.closedBall c r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  · intro hw
    refine ⟨w - c, ?_, sub_add_cancel w c⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw

private lemma disjoint_closedBall_of_two_mul_lt_norm {c₁ c₂ : ℂ} {r : ℝ}
    (h : 2 * r < ‖c₁ - c₂‖) :
    Disjoint (Metric.closedBall c₁ r) (Metric.closedBall c₂ r) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have h₁ : ‖z - c₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
  have h₂ : ‖z - c₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
  have htri : ‖c₁ - c₂‖ ≤ ‖c₁ - z‖ + ‖z - c₂‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (c₁ - z) (z - c₂)
  rw [norm_sub_rev c₁ z] at htri
  linarith

/-- Whenever $2 r < \|w\|$, the origin-centered closed disc $\overline{B}(0, r)$ is disjoint from
its directional translate $\overline{B}(w e^{2\pi i \theta}, r)$. -/
theorem disjoint_closedBall_zero_translate_of_two_mul_lt_norm {r : ℝ} {w : ℂ} (θ : ℝ)
    (hw : 2 * r < ‖w‖) :
    Disjoint (Metric.closedBall (0 : ℂ) r) (Metric.closedBall (w * dirPhase θ) r) := by
  refine disjoint_closedBall_of_two_mul_lt_norm ?_
  simpa using hw

/-- For distinct $\theta_1, \theta_2 \in [0, 1)$, whenever
$2 r / \|\exp(2\pi i (\theta_2 - \theta_1)) - 1\| < \|w\|$, the directionally shifted closed discs
$\overline{B}(w e^{2\pi i \theta_1}, r)$ and $\overline{B}(w e^{2\pi i \theta_2}, r)$ are
disjoint. -/
theorem disjoint_closedBall_translate_of_div_lt_norm {r : ℝ} {w : ℂ} {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) 1) (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) 1) (hne : θ₁ ≠ θ₂)
    (hw : 2 * r / ‖dirPhase (θ₂ - θ₁) - 1‖ < ‖w‖) :
    Disjoint (Metric.closedBall (w * dirPhase θ₁) r) (Metric.closedBall (w * dirPhase θ₂) r) := by
  have hpos : 0 < ‖dirPhase (θ₂ - θ₁) - 1‖ :=
    norm_dirPhase_sub_one_pos_of_mem_Ico h₁ h₂ hne
  have hlt : 2 * r < ‖w‖ * ‖dirPhase (θ₂ - θ₁) - 1‖ := (div_lt_iff₀ hpos).mp hw
  refine disjoint_closedBall_of_two_mul_lt_norm ?_
  have hdiff :
      w * dirPhase θ₂ - w * dirPhase θ₁ = w * dirPhase θ₁ * (dirPhase (θ₂ - θ₁) - 1) := by
    rw [← dirPhase_mul_sub θ₁ θ₂]
    ring
  rw [norm_sub_rev, hdiff, norm_mul, norm_mul, norm_dirPhase, mul_one]
  exact hlt

/-! ### 3. Compactness and connected complement of finite pairwise-disjoint closed discs -/

/-- Any finite union of closed discs in $\mathbb{C}$ is compact. -/
theorem isCompact_biUnion_closedBall {ι : Type*} (s : Finset ι) (c : ι → ℂ) (r : ι → ℝ) :
    IsCompact (⋃ i ∈ s, Metric.closedBall (c i) (r i)) :=
  s.isCompact_biUnion fun i _ ↦ isCompact_closedBall (c i) (r i)

private lemma isConnected_of_isOpen_union_inter {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (hU : IsPreconnected (A ∪ B))
    (hI : IsConnected (A ∩ B)) :
    IsConnected A := by
  refine ⟨hI.nonempty.mono Set.inter_subset_left, ?_⟩
  intro u v hu hv hAuv hAu hAv
  by_contra hcon
  have hAuv_empty : A ∩ (u ∩ v) = ∅ := Set.not_nonempty_iff_eq_empty.mp hcon
  let w₁ : Set X := A ∩ u
  let w₂ : Set X := A ∩ v
  have hw₁ : IsOpen w₁ := hA.inter hu
  have hw₂ : IsOpen w₂ := hA.inter hv
  have hw_union : w₁ ∪ w₂ = A := by
    dsimp [w₁, w₂]
    rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left hAuv]
  have hw_inter : w₁ ∩ w₂ = ∅ := by
    ext x
    simp only [w₁, w₂, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    intro ⟨⟨hxA, hxu⟩, _, hxv⟩
    have hx_empty : x ∈ (∅ : Set X) := hAuv_empty ▸ ⟨hxA, hxu, hxv⟩
    exact hx_empty
  have hsep :
      ∀ {u₁ u₂ : Set X}, IsOpen u₁ → IsOpen u₂ → A = u₁ ∪ u₂ →
        u₁.Nonempty → u₂.Nonempty → u₁ ∩ u₂ = ∅ → ¬ (B ∩ u₁).Nonempty → False := by
    intro u₁ u₂ hu₁ hu₂ hAu₁₂ hne₁ hne₂ hdisj₁₂ hBu₁
    have hAB_cov : A ∪ B ⊆ u₁ ∪ (u₂ ∪ B) := by
      rw [hAu₁₂, Set.union_assoc]
    have hAB_u₁ : ((A ∪ B) ∩ u₁).Nonempty :=
      hne₁.mono fun x hx ↦ ⟨Or.inl (hAu₁₂ ▸ Or.inl hx), hx⟩
    have hAB_u₂ : ((A ∪ B) ∩ (u₂ ∪ B)).Nonempty :=
      hne₂.mono fun x hx ↦ ⟨Or.inl (hAu₁₂ ▸ Or.inr hx), Or.inl hx⟩
    obtain ⟨x, -, hxu₁, hxu₂B⟩ := hU u₁ (u₂ ∪ B) hu₁ (hu₂.union hB) hAB_cov hAB_u₁ hAB_u₂
    rcases hxu₂B with hxu₂ | hxB
    · have hx_empty : x ∈ (∅ : Set X) := hdisj₁₂ ▸ ⟨hxu₁, hxu₂⟩
      exact hx_empty
    · exact hBu₁ ⟨x, hxB, hxu₁⟩
  by_cases hBw₁ : (B ∩ w₁).Nonempty
  · by_cases hBw₂ : (B ∩ w₂).Nonempty
    · have hAB_w₁ : ((A ∩ B) ∩ w₁).Nonempty :=
        let ⟨x, hxB, hxw₁⟩ := hBw₁; ⟨x, ⟨hxw₁.1, hxB⟩, hxw₁⟩
      have hAB_w₂ : ((A ∩ B) ∩ w₂).Nonempty :=
        let ⟨x, hxB, hxw₂⟩ := hBw₂; ⟨x, ⟨hxw₂.1, hxB⟩, hxw₂⟩
      obtain ⟨x, -, hxw₁₂⟩ :=
        hI.isPreconnected w₁ w₂ hw₁ hw₂ (hw_union.symm ▸ Set.inter_subset_left) hAB_w₁ hAB_w₂
      have hx_empty : x ∈ (∅ : Set X) := hw_inter ▸ hxw₁₂
      exact hx_empty
    · exact hsep hw₂ hw₁ (Set.union_comm w₁ w₂ ▸ hw_union.symm) hAv hAu
        (Set.inter_comm w₁ w₂ ▸ hw_inter) hBw₂
  · exact hsep hw₁ hw₂ hw_union.symm hAu hAv hw_inter hBw₁

private lemma isConnected_openAnnulus (c : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    IsConnected (Metric.ball c r₂ \ Metric.closedBall c r₁) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hEq :
      φ '' (Set.Ioo r₁ r₂ ×ˢ (Set.univ : Set ℝ)) =
        Metric.ball c r₂ \ Metric.closedBall c r₁ := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ₁, hρ₂⟩, -⟩, rfl⟩
      simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_eq_norm, φ,
        add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr₁.trans_lt hρ₁), Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
      exact ⟨hρ₂, hρ₁⟩
    · rintro ⟨hz₂, hz₁⟩
      have hlt₂ : ‖z - c‖ < r₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂
      have hgt₁ : r₁ < ‖z - c‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hz₁
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨hgt₁, hlt₂⟩, trivial⟩, ?_⟩
      dsimp [φ]
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
  rw [← hEq]
  exact ((isConnected_Ioo hlt).prod isConnected_univ).image φ (by fun_prop)

private lemma add_lt_norm_sub_of_disjoint_closedBall {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hd : Disjoint (Metric.closedBall c₁ r₁) (Metric.closedBall c₂ r₂)) :
    r₁ + r₂ < ‖c₁ - c₂‖ := by
  by_contra hle
  push Not at hle
  rw [Set.disjoint_left] at hd
  set d : ℝ := ‖c₂ - c₁‖
  have hd_eq : ‖c₁ - c₂‖ = d := norm_sub_rev c₁ c₂
  by_cases hd_le : d ≤ r₁
  · exact hd (show c₂ ∈ Metric.closedBall c₁ r₁ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hd_le)
      (Metric.mem_closedBall_self hr₂)
  · push Not at hd_le
    have hd_pos : 0 < d := hr₁.trans_lt hd_le
    let t : ℝ := r₁ / d
    have ht_nonneg : 0 ≤ t := div_nonneg hr₁ hd_pos.le
    have ht_lt_one : t < 1 := (div_lt_one hd_pos).mpr hd_le
    let z : ℂ := c₁ + (t : ℂ) * (c₂ - c₁)
    have hz₁ : z ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : z - c₁ = (t : ℂ) * (c₂ - c₁) := add_sub_cancel_left _ _
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nonneg,
        div_mul_cancel₀ r₁ hd_pos.ne']
    have hz₂ : z ∈ Metric.closedBall c₂ r₂ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : z - c₂ = (((t - 1 : ℝ) : ℂ)) * (c₂ - c₁) := by
        dsimp [z]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht_lt_one)]
      have hcalc : -(t - 1) * d = d - r₁ := by
        dsimp [t]
        field_simp [hd_pos.ne']
        ring
      linarith [hd_eq]
    exact hd hz₁ hz₂

/-- For any finite family of pairwise-disjoint closed discs in $\mathbb{C}$ with nonnegative radii,
the complement $\bigl(\bigcup_{i \in s} \overline{B}(c_i, r_i)\bigr)^c$ is connected. -/
theorem isConnected_compl_biUnion_closedBall {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Metric.closedBall (c i) (r i)) :
    IsConnected (⋃ i ∈ s, Metric.closedBall (c i) (r i))ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have huniv :
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
          ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = (Set.univ : Set ℂ) :=
      Set.eq_univ_of_forall fun z ↦
        ⟨(z.re, z.im), ⟨trivial, trivial⟩, Complex.ext (by simp) (by simp)⟩
    simpa [← huniv] using
      (isConnected_univ.prod isConnected_univ).image
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop)
  | @insert i₀ s hi₀ ih =>
    have hr₀ : 0 ≤ r i₀ := hr i₀ (Finset.mem_insert_self i₀ s)
    have hr_s : ∀ i ∈ s, 0 ≤ r i := fun i hi ↦ hr i (Finset.mem_insert_of_mem hi)
    have hdisj_s : (s : Set ι).PairwiseDisjoint fun i ↦ Metric.closedBall (c i) (r i) :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s))
    let U : Set ℂ := (⋃ i ∈ s, Metric.closedBall (c i) (r i))ᶜ
    have hUo : IsOpen U := (isCompact_biUnion_closedBall s c r).isClosed.isOpen_compl
    have hUc : IsConnected U := ih hr_s hdisj_s
    have hgap : ∀ j ∈ s, r i₀ + r j < ‖c i₀ - c j‖ := fun j hj ↦ by
      have hne : i₀ ≠ j := fun heq ↦ hi₀ (heq ▸ hj)
      exact add_lt_norm_sub_of_disjoint_closedBall hr₀ (hr_s j hj)
        (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self i₀ s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) hne)
    let gapSet : Finset ℝ :=
      insert 1 (s.image fun j ↦ (‖c i₀ - c j‖ - (r i₀ + r j)) / 2)
    let δ : ℝ := gapSet.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact one_pos
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_img
        linarith [hgap j hj]
    let B : Set ℂ := Metric.ball (c i₀) (r i₀ + δ)
    have hBU : B ⊆ U := by
      intro z hz hz_in
      simp only [Set.mem_iUnion, exists_prop] at hz_in
      obtain ⟨j, hj, hzj⟩ := hz_in
      have hδ_le : δ ≤ (‖c i₀ - c j‖ - (r i₀ + r j)) / 2 :=
        Finset.min'_le gapSet _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
      have hz_lt : ‖z - c i₀‖ < r i₀ + δ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
      have hzj_le : ‖z - c j‖ ≤ r j := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hzj
      have htri : ‖c i₀ - c j‖ ≤ ‖c i₀ - z‖ + ‖z - c j‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (c i₀ - z) (z - c j)
      rw [norm_sub_rev (c i₀) z] at htri
      linarith [hgap j hj]
    let A : Set ℂ := U \ Metric.closedBall (c i₀) (r i₀)
    have hA_eq : (⋃ i ∈ insert i₀ s, Metric.closedBall (c i) (r i))ᶜ = A := by
      ext z
      simp [A, U, and_comm]
    rw [hA_eq]
    have hAo : IsOpen A := hUo.sdiff isClosed_closedBall
    have hBo : IsOpen B := Metric.isOpen_ball
    have hAB_union : A ∪ B = U := by
      refine Set.Subset.antisymm (Set.union_subset sdiff_subset hBU) fun z hzU ↦ ?_
      by_cases hz₀ : z ∈ Metric.closedBall (c i₀) (r i₀)
      · exact Or.inr (Metric.closedBall_subset_ball (by linarith) hz₀)
      · exact Or.inl ⟨hzU, hz₀⟩
    have hAB_inter : A ∩ B = B \ Metric.closedBall (c i₀) (r i₀) := by
      ext z
      exact ⟨fun ⟨⟨_, hz₀⟩, hzB⟩ ↦ ⟨hzB, hz₀⟩, fun ⟨hzB, hz₀⟩ ↦ ⟨⟨hBU hzB, hz₀⟩, hzB⟩⟩
    refine isConnected_of_isOpen_union_inter hAo hBo
      (hAB_union.symm ▸ hUc.isPreconnected) ?_
    rw [hAB_inter]
    exact isConnected_openAnnulus (c i₀) hr₀ (by linarith)

/-! ### 4. Simultaneous polynomial approximation on origin and translated discs -/

/-- Given distinct directional angles $\theta_1, \dots, \theta_{n_0} \in [0, 1)$ and a radius
$r \ge 0$, there exists a threshold $R \ge 0$ such that for every shift parameter $w \in \mathbb{C}$
with $\|w\| > R$, every pair of complex-differentiable entire functions $h, g : \mathbb{C} \to
\mathbb{C}$, and every tolerance $\eta > 0$, there exists a single complex polynomial $P \in
\mathbb{C}[X]$ satisfying $\|P(z) - h(z)\| < \eta$ and $\|P(z + w e^{2\pi i \theta_j}) - g(z)\| <
\eta$ simultaneously for all $z \in \overline{B}(0, r)$ and all $j$. -/
theorem exists_threshold_forall_norm_gt_exists_polynomial_approx_translates
    {n₀ : ℕ} {θ : Fin n₀ → ℝ} (hθ_mem : ∀ j, θ j ∈ Set.Ico (0 : ℝ) 1)
    (hθ_inj : Function.Injective θ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {w : ℂ}, R < ‖w‖ →
      ∀ {h g : ℂ → ℂ}, Differentiable ℂ h → Differentiable ℂ g →
      ∀ {η : ℝ}, 0 < η →
        ∃ P : Polynomial ℂ,
          (∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖P.eval z - h z‖ < η) ∧
          (∀ (j : Fin n₀) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) r →
            ‖P.eval (z + w * dirPhase (θ j)) - g z‖ < η) := by
  classical
  let bounds : Finset ℝ :=
    insert (2 * r)
      ((Finset.univ : Finset (Fin n₀)).offDiag.image fun p : Fin n₀ × Fin n₀ ↦
        2 * r / ‖dirPhase (θ p.2 - θ p.1) - 1‖)
  let R : ℝ := bounds.max' (Finset.insert_nonempty _ _)
  have h2r_le : 2 * r ≤ R := Finset.le_max' bounds (2 * r) (Finset.mem_insert_self _ _)
  refine ⟨R, by linarith, ?_⟩
  intro w hw h g hh hg η hη
  let c : Option (Fin n₀) → ℂ
    | none => 0
    | some j => w * dirPhase (θ j)
  let idx : Finset (Option (Fin n₀)) := Finset.univ
  have hdisj :
      (idx : Set (Option (Fin n₀))).PairwiseDisjoint fun o ↦ Metric.closedBall (c o) r := by
    intro o₁ _ o₂ _ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some j =>
        exact disjoint_closedBall_zero_translate_of_two_mul_lt_norm (θ j) (h2r_le.trans_lt hw)
    | some j₁ =>
      cases o₂ with
      | none =>
        exact (disjoint_closedBall_zero_translate_of_two_mul_lt_norm (θ j₁)
          (h2r_le.trans_lt hw)).symm
      | some j₂ =>
        have hj : j₁ ≠ j₂ := fun heq ↦ hne (congrArg some heq)
        have hθ_ne : θ j₁ ≠ θ j₂ := fun heq ↦ hj (hθ_inj heq)
        have hmem_off : (j₁, j₂) ∈ (Finset.univ : Finset (Fin n₀)).offDiag :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hj⟩
        have hle_R : 2 * r / ‖dirPhase (θ j₂ - θ j₁) - 1‖ ≤ R :=
          Finset.le_max' bounds _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem_off))
        exact disjoint_closedBall_translate_of_div_lt_norm (hθ_mem j₁) (hθ_mem j₂) hθ_ne
          (hle_R.trans_lt hw)
  let L : Set ℂ := ⋃ o ∈ idx, Metric.closedBall (c o) r
  have hL_compact : IsCompact L := isCompact_biUnion_closedBall idx c (fun _ ↦ r)
  have hL_conn : IsConnected Lᶜ :=
    isConnected_compl_biUnion_closedBall idx c (fun _ ↦ r) (fun _ _ ↦ hr) hdisj
  have hsep : ∀ {o₁ o₂ : Option (Fin n₀)}, o₁ ≠ o₂ → 2 * r < ‖c o₁ - c o₂‖ := by
    intro o₁ o₂ hne
    have hlt := add_lt_norm_sub_of_disjoint_closedBall hr hr
      (hdisj (Finset.mem_coe.mpr (Finset.mem_univ _))
        (Finset.mem_coe.mpr (Finset.mem_univ _)) hne)
    linarith
  let sepSet : Finset ℝ :=
    insert 1 (idx.offDiag.image fun p : Option (Fin n₀) × Option (Fin n₀) ↦
      (‖c p.1 - c p.2‖ - 2 * r) / 3)
  let δ : ℝ := sepSet.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact one_pos
    · obtain ⟨⟨o₁, o₂⟩, hp, rfl⟩ := Finset.mem_image.mp hx_img
      have hne : o₁ ≠ o₂ := (Finset.mem_offDiag.mp hp).2.2
      linarith [hsep hne]
  let U : Option (Fin n₀) → Set ℂ := fun o ↦ Metric.ball (c o) (r + δ)
  have hU_disj : ∀ {o₁ o₂ : Option (Fin n₀)}, o₁ ≠ o₂ → Disjoint (U o₁) (U o₂) := by
    intro o₁ o₂ hne
    have hmem_off : (o₁, o₂) ∈ idx.offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
    have hδ_le : δ ≤ (‖c o₁ - c o₂‖ - 2 * r) / 3 :=
      Finset.min'_le sepSet _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem_off))
    have hlt : 2 * (r + δ) < ‖c o₁ - c o₂‖ := by linarith [hsep hne]
    exact (disjoint_closedBall_of_two_mul_lt_norm hlt).mono
      Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  let Floc : Option (Fin n₀) → ℂ → ℂ
    | none => h
    | some j => fun z ↦ g (z - w * dirPhase (θ j))
  have hFloc_diff : ∀ o : Option (Fin n₀), Differentiable ℂ (Floc o)
    | none => hh
    | some j => hg.comp (differentiable_id.sub (differentiable_const _))
  let F : ℂ → ℂ := fun z ↦
    if hex : ∃ o : Option (Fin n₀), z ∈ U o then Floc hex.choose z else 0
  have hF_eqOn : ∀ (o : Option (Fin n₀)), Set.EqOn F (Floc o) (U o) := by
    intro o z hz
    have hex : ∃ o' : Option (Fin n₀), z ∈ U o' := ⟨o, hz⟩
    have hchoose : hex.choose = o := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_disj hne) hex.choose_spec hz
    dsimp [F]
    rw [dite_eq_left hex, hchoose]
  let Ω : Set ℂ := ⋃ o : Option (Fin n₀), U o
  have hF_diffOn : DifferentiableOn ℂ F Ω := by
    intro z hz
    obtain ⟨o, hzo⟩ := Set.mem_iUnion.mp hz
    have hev : F =ᶠ[𝓝 z] Floc o :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzo) (hF_eqOn o)
    exact ((hFloc_diff o z).congr_of_eventuallyEq hev).differentiableWithinAt
  have hL_sub : L ⊆ Ω := by
    intro z hz
    simp only [L, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨o, -, hzo⟩ := hz
    exact Set.mem_iUnion.mpr ⟨o, Metric.closedBall_subset_ball (by linarith) hzo⟩
  have hF_cont : ContinuousOn F L := hF_diffOn.continuousOn.mono hL_sub
  have hF_int : DifferentiableOn ℂ F (interior L) :=
    hF_diffOn.mono (interior_subset.trans hL_sub)
  obtain ⟨P, hP⟩ :=
    Complex.mergelyan_polynomial_approx_of_isConnected_compl hL_compact hL_conn hF_cont hF_int hη
  refine ⟨P, fun z hz ↦ ?_, fun j z hz ↦ ?_⟩
  · have hz_none : z ∈ Metric.closedBall (c none) r := hz
    have hz_L : z ∈ L := Set.mem_biUnion (Finset.mem_univ none) hz_none
    have hz_U : z ∈ U none := Metric.closedBall_subset_ball (by linarith) hz_none
    have hFz : F z = h z := hF_eqOn none hz_U
    rw [norm_sub_rev, ← hFz]
    exact hP z hz_L
  · let z' : ℂ := z + w * dirPhase (θ j)
    have hz'_some : z' ∈ Metric.closedBall (c (some j)) r := by
      rw [← image_add_right_closedBall_zero]
      exact ⟨z, hz, rfl⟩
    have hz'_L : z' ∈ L := Set.mem_biUnion (Finset.mem_univ (some j)) hz'_some
    have hz'_U : z' ∈ U (some j) := Metric.closedBall_subset_ball (by linarith) hz'_some
    have hFz' : F z' = g z := by
      simpa [Floc, z', add_sub_cancel_right] using hF_eqOn (some j) hz'_U
    rw [norm_sub_rev, ← hFz']
    exact hP z' hz'_L

end Papers.arxiv_2202_09654
