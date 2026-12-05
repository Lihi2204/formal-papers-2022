module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Sanjay Kumar Pant, "A note on
   squeezing function and its generalizations", arXiv:2211.14971,
   https://arxiv.org/abs/2211.14971. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14971.Defs
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $d$-Balanced Domains, $d$-Minkowski Functional, and $d$-Balanced Squeezing Function

Definitions and foundational results from Sections 1 and 3 of Naveen Gupta and Sanjay Kumar Pant,
*A note on squeezing function and its generalizations* (`arXiv:2211.14971`):

* Weighted $d$-dilations $\delta_c^d$, $d$-balanced domains (`IsDBalanced`), the $d$-Minkowski
  functional $h_{d,\Omega}$ (`dMinkowskiFunction`), sublevel sets $\Omega^d(r)$
  (`dMinkowskiSublevel`), and the $d$-balanced squeezing function $S_{d,D}^\Omega$
  (`dBalancedSqueezingFunction`, Definition 1.1).
* Result 3.1: sublevel characterization
  $\Omega = \{ z \in \mathbb{C}^n : h_{d,\Omega}(z) < 1 \}$, weighted homogeneity
  $h_{d,\Omega}(\delta_\lambda^d(z)) = |\lambda| h_{d,\Omega}(z)$, and upper semicontinuity of
  $h_{d,\Omega}$.
* Lemma 3.5: sublevel rescaling identity
  $h_{d, \Omega^d(r)} = r^{-1} h_{d,\Omega}$.

## Main declarations

* `Papers.arxiv_2211_14971.dBalancedDilate`, `Papers.arxiv_2211_14971.IsDBalanced`,
  `Papers.arxiv_2211_14971.dMinkowskiFunction`, `Papers.arxiv_2211_14971.dMinkowskiSublevel`,
  `Papers.arxiv_2211_14971.dBalancedSqueezingFunction`,
  `Papers.arxiv_2211_14971.IsDBalancedHHR`: weighted $d$-balanced geometry and Definition 1.1.
* `Papers.arxiv_2211_14971.mem_iff_dMinkowskiFunction_lt_one`,
  `Papers.arxiv_2211_14971.dMinkowskiFunction_dBalancedDilate`,
  `Papers.arxiv_2211_14971.upperSemicontinuous_dMinkowskiFunction`: Result 3.1.
* `Papers.arxiv_2211_14971.dMinkowskiFunction_dMinkowskiSublevel`: Lemma 3.5.

## Source correspondence

In `main.tex`:

* Section 1 (`\section{introduction}`, lines 101–130):
  - Weighted $d$-balanced domains, $h_{d,\Omega}(z)$, $\Omega^d(r)$, and Definition 1.1:
    `dBalancedDilate`, `IsDBalanced`, `isDBalanced_one_iff_balanced`,
    `dMinkowskiFunction`, `dMinkowskiSublevel`, `dBalancedSqueezingFunction`, `IsDBalancedHHR`.
* Section 3 (`\section{$S_D$ and $S_{d,D}^{\Omega}$}`):
  - Result 3.1 (, lines 287–297): `mem_iff_dMinkowskiFunction_lt_one`,
    `dMinkowskiFunction_dBalancedDilate`, `upperSemicontinuous_dMinkowskiFunction`.
  - Lemma 3.5 (, lines 407–417): `dMinkowskiFunction_dMinkowskiSublevel`.

## Formalization notes

None.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

private lemma real_sInf_image_mul_dbal {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hne : S.Nonempty)
    (hbdd : BddBelow S) : sInf ((fun s ↦ c * s) '' S) = c * sInf S := by
  have himg_ne : ((fun s ↦ c * s) '' S).Nonempty := hne.image _
  obtain ⟨m, hm⟩ := hbdd
  have himg_bdd : BddBelow ((fun s ↦ c * s) '' S) := by
    refine ⟨c * m, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (hm hs) hc.le
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc]
    refine le_csInf hne fun t ht ↦ ?_
    rw [div_le_iff₀' hc]
    exact csInf_le himg_bdd ⟨t, ht, rfl⟩
  · refine le_csInf himg_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ hs) hc.le

section DBalancedSqueezing

variable {n : ℕ}

/-- The weighted $d$-dilation $\delta_c^d(z) := (c^{d_1} z_1, \dots, c^{d_n} z_n)$ on
$\mathbb{C}^n$ for a weight vector $d : \mathrm{Fin}\, n \to \mathbb{N}$ and $c \in \mathbb{C}$. -/
@[expose]
noncomputable def dBalancedDilate (d : Fin n → ℕ) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ c ^ d i * z i)

/-- Coordinate evaluation of `dBalancedDilate`. -/
@[simp, grind =]
lemma dBalancedDilate_apply (d : Fin n → ℕ) (c : ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    dBalancedDilate d c z i = c ^ d i * z i :=
  rfl

/-- Multiplication law $\delta_a^d(\delta_b^d(z)) = \delta_{ab}^d(z)$. -/
theorem dBalancedDilate_mul (d : Fin n → ℕ) (a b : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedDilate d a (dBalancedDilate d b z) = dBalancedDilate d (a * b) z := by
  ext i
  simp [mul_pow, mul_assoc]

/-- `dBalancedDilate` by `1` is the identity. -/
@[simp]
theorem dBalancedDilate_one_scalar (d : Fin n → ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedDilate d 1 z = z := by
  ext i
  simp

/-- `dBalancedDilate` fixes the origin `0`. -/
@[simp]
theorem dBalancedDilate_zero_vec (d : Fin n → ℕ) (c : ℂ) :
    dBalancedDilate d c 0 = 0 := by
  ext i
  simp

/-- When all weights $d_i \ge 1$, `dBalancedDilate` by scalar `0` maps every vector to `0`. -/
theorem dBalancedDilate_zero_scalar {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedDilate d 0 z = 0 := by
  ext i
  have hne : d i ≠ 0 := by have := hd i; omega
  simp [zero_pow hne]

/-- For fixed $c \in \mathbb{C}$, $z \mapsto \delta_c^d(z)$ is complex differentiable on
$\mathbb{C}^n$. -/
theorem differentiable_dBalancedDilate_vec (d : Fin n → ℕ) (c : ℂ) :
    Differentiable ℂ (dBalancedDilate d c) := by
  have hpi : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ fun i : Fin n ↦ c ^ d i * z i) :=
    differentiable_pi.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) i).differentiable).const_mul (c ^ d i)
  exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv.differentiable.comp hpi

/-- For fixed $z \in \mathbb{C}^n$, $c \mapsto \delta_c^d(z)$ is complex differentiable on
$\mathbb{C}$. -/
theorem differentiable_dBalancedDilate_scalar (d : Fin n → ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (fun c : ℂ ↦ dBalancedDilate d c z) := by
  have hpi : Differentiable ℂ (fun c : ℂ ↦ fun i : Fin n ↦ c ^ d i * z i) :=
    differentiable_pi.mpr fun i ↦ (differentiable_id.pow (d i)).mul_const (z i)
  exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv.differentiable.comp hpi

/-- Joint continuity of `(c, z) ↦ dBalancedDilate d c z`. -/
theorem continuous_dBalancedDilate (d : Fin n → ℕ) :
    Continuous (fun p : ℂ × EuclideanSpace ℂ (Fin n) ↦ dBalancedDilate d p.1 p.2) := by
  have hpi : Continuous (fun p : ℂ × EuclideanSpace ℂ (Fin n) ↦
      fun i : Fin n ↦ p.1 ^ d i * p.2 i) :=
    continuous_pi fun i ↦
      (continuous_fst.pow (d i)).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_snd)
  exact (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv.continuous.comp hpi

/-- A subset $\Omega \subseteq \mathbb{C}^n$ is *$d$-balanced* if $\delta_c^d(z) \in \Omega$ for
every $z \in \Omega$ and every $c \in \mathbb{C}$ with $\|c\| \le 1$. -/
@[expose]
def IsDBalanced (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ ≤ 1 → dBalancedDilate d c z ∈ Ω

/-- Definitional unfolding of `IsDBalanced`. -/
lemma isDBalanced_def (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsDBalanced d Ω = ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ ≤ 1 → dBalancedDilate d c z ∈ Ω :=
  rfl

/-- Equivalence characterization of `IsDBalanced`. -/
lemma isDBalanced_iff (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsDBalanced d Ω ↔ ∀ z ∈ Ω, ∀ c : ℂ, ‖c‖ ≤ 1 → dBalancedDilate d c z ∈ Ω :=
  Iff.rfl

/-- Balanced domains coincide with $(1, 1, \dots, 1)$-balanced domains. -/
theorem isDBalanced_one_iff_balanced (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsDBalanced (fun _ ↦ 1) Ω ↔ Balanced ℂ Ω := by
  refine ⟨fun h c hc w hw ↦ ?_, fun h z hz c hc ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_smul_set.mp hw
    have h1 := h z hz c hc
    have heq : dBalancedDilate (fun _ : Fin n ↦ 1) c z = c • z := by
      ext i; simp
    rwa [heq] at h1
  · have h1 := h c hc (smul_mem_smul_set hz)
    have heq : dBalancedDilate (fun _ : Fin n ↦ 1) c z = c • z := by
      ext i; simp
    rwa [heq]

/-- Every nonempty $d$-balanced set with $d_i \ge 1$ contains the origin `0`. -/
theorem zero_mem_of_isDBalanced {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hne : Ω.Nonempty) (hbal : IsDBalanced d Ω) :
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := by
  obtain ⟨w, hw⟩ := hne
  have h1 := hbal w hw 0 (by simp)
  rwa [dBalancedDilate_zero_scalar hd] at h1

/-- The $d$-Minkowski functional
$h_{d,\Omega}(z) := \inf \{ t > 0 : (z_1 / t^{d_1}, \dots, z_n / t^{d_n}) \in \Omega \}$. -/
@[expose]
noncomputable def dMinkowskiFunction (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) z ∈ Ω}

/-- Definitional unfolding of `dMinkowskiFunction`. -/
lemma dMinkowskiFunction_def (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    dMinkowskiFunction d Ω z = sInf {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) z ∈ Ω} :=
  rfl

/-- The $d$-Minkowski sublevel set
$\Omega^d(r) := \{ z \in \mathbb{C}^n : h_{d,\Omega}(z) < r \}$. -/
@[expose]
def dMinkowskiSublevel (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | dMinkowskiFunction d Ω z < r}

/-- Definitional unfolding of `dMinkowskiSublevel`. -/
lemma dMinkowskiSublevel_def (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    dMinkowskiSublevel d Ω r = {z | dMinkowskiFunction d Ω z < r} :=
  rfl

/-- Membership characterization for `dMinkowskiSublevel`. -/
@[simp, grind =]
lemma mem_dMinkowskiSublevel_iff {d : Fin n → ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {r : ℝ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ dMinkowskiSublevel d Ω r ↔ dMinkowskiFunction d Ω z < r :=
  Iff.rfl

/-- The $d$-Minkowski functional is always nonnegative. -/
theorem dMinkowskiFunction_nonneg (d : Fin n → ℕ) (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ dMinkowskiFunction d Ω z :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- When $0 \in \Omega$, $h_{d,\Omega}(0) = 0$. -/
theorem dMinkowskiFunction_zero (d : Fin n → ℕ) {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω) :
    dMinkowskiFunction d Ω 0 = 0 := by
  rw [dMinkowskiFunction_def]
  have hset : {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) 0 ∈ Ω} = Ioi 0 := by
    ext t
    simp [h0]
  rw [hset, csInf_Ioi]

/-- When $\Omega$ is open, nonempty, and $d$-balanced with $d_i \ge 1$, the admissible set for
$h_{d,\Omega}(z)$ is nonempty for every $z \in \mathbb{C}^n$. -/
theorem dMinkowskiFunction_set_nonempty {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (z : EuclideanSpace ℂ (Fin n)) :
    {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) z ∈ Ω}.Nonempty := by
  have h0 := zero_mem_of_isDBalanced hd hne hbal
  have hcont : Tendsto (fun t : ℝ ↦ dBalancedDilate d ((t : ℂ)⁻¹) z) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
      simpa using h1
    have hcomp := ((differentiable_dBalancedDilate_scalar d z).continuous.tendsto 0).comp hinv
    rwa [dBalancedDilate_zero_scalar hd] at hcomp
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hcont.eventually (hopen.mem_nhds h0))
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), hM _ (le_max_left M 1)⟩

/-- For an open, nonempty, $d$-balanced set $\Omega \subseteq \mathbb{C}^n$ with
$d_i \ge 1$, $\Omega = \{ z \in \mathbb{C}^n : h_{d,\Omega}(z) < 1 \}$. -/
theorem mem_iff_dMinkowskiFunction_lt_one {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ Ω ↔ dMinkowskiFunction d Ω z < 1 := by
  refine ⟨fun hz ↦ ?_, fun hlt ↦ ?_⟩
  · have hcont1 : ContinuousAt (fun t : ℝ ↦ dBalancedDilate d ((t : ℂ)⁻¹) z) 1 := by
      have hinv1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ)⁻¹) 1 :=
        Complex.continuous_ofReal.continuousAt.inv₀ (by simp)
      exact ((differentiable_dBalancedDilate_scalar d z).continuous.tendsto _).comp hinv1
    have hmem1 : dBalancedDilate d ((1 : ℂ)⁻¹) z ∈ Ω := by simpa using hz
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      (hcont1.tendsto.eventually (hopen.mem_nhds hmem1))
    let t0 : ℝ := 1 - min (ε / 2) (1 / 2)
    have ht0_pos : 0 < t0 := by
      have : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have ht0_lt : t0 < 1 := by
      have : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε_pos) (by norm_num)
      linarith
    have ht0_dist : dist t0 1 < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      linarith
    have hle : dMinkowskiFunction d Ω z ≤ t0 :=
      csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht0_pos, hε ht0_dist⟩
    linarith
  · obtain ⟨t, ⟨ht_pos, htw⟩, ht_lt⟩ := exists_lt_of_csInf_lt
      (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) hlt
    have heq : z = dBalancedDilate d (t : ℂ) (dBalancedDilate d ((t : ℂ)⁻¹) z) := by
      rw [dBalancedDilate_mul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
        dBalancedDilate_one_scalar]
    rw [heq]
    refine hbal _ htw (t : ℂ) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt.le

/-- Sublevel at radius `1` equals the set: $\Omega^d(1) = \Omega$. -/
theorem dMinkowskiSublevel_one_eq {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) :
    dMinkowskiSublevel d Ω 1 = Ω := by
  ext z
  exact (mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal z).symm

/-- Weighted $d$-homogeneity of the $d$-Minkowski functional on an open, nonempty, $d$-balanced
set $\Omega \subseteq \mathbb{C}^n$ ($d_i \ge 1$):
$h_{d,\Omega}(\delta_\lambda^d(z)) = |\lambda| h_{d,\Omega}(z)$. -/
theorem dMinkowskiFunction_dBalancedDilate {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    dMinkowskiFunction d Ω (dBalancedDilate d c z) = ‖c‖ * dMinkowskiFunction d Ω z := by
  by_cases hc : c = 0
  · subst hc
    rw [dBalancedDilate_zero_scalar hd, norm_zero, zero_mul,
      dMinkowskiFunction_zero d (zero_mem_of_isDBalanced hd hne hbal)]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self hc_pos.ne']
    have hu_ne : u ≠ 0 := by simp [u, hc]
    have hu_inv_norm : ‖u⁻¹‖ = 1 := by simp [hu_norm]
    have hrot : ∀ w : EuclideanSpace ℂ (Fin n), dBalancedDilate d u w ∈ Ω ↔ w ∈ Ω := by
      intro w
      refine ⟨fun h ↦ ?_, fun h ↦ hbal w h u hu_norm.le⟩
      have hback := hbal _ h u⁻¹ hu_inv_norm.le
      rwa [dBalancedDilate_mul, inv_mul_cancel₀ hu_ne, dBalancedDilate_one_scalar] at hback
    rw [dMinkowskiFunction_def, dMinkowskiFunction_def]
    have hset : {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) (dBalancedDilate d c z) ∈ Ω} =
        (fun s : ℝ ↦ ‖c‖ * s) ''
          {s : ℝ | 0 < s ∧ dBalancedDilate d ((s : ℂ)⁻¹) z ∈ Ω} := by
      ext t
      simp only [mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨ht, hmem⟩ ↦ ?_, ?_⟩
      · refine ⟨t / ‖c‖, ⟨div_pos ht hc_pos, ?_⟩, mul_div_cancel₀ t hc_pos.ne'⟩
        have heq : dBalancedDilate d ((t : ℂ)⁻¹) (dBalancedDilate d c z) =
            dBalancedDilate d u (dBalancedDilate d (((t / ‖c‖ : ℝ) : ℂ)⁻¹) z) := by
          rw [dBalancedDilate_mul, dBalancedDilate_mul]
          congr 1
          simp only [u, Complex.ofReal_div, inv_div]
          field_simp [hc_pos.ne', Complex.ofReal_ne_zero.mpr ht.ne']
        rwa [heq, hrot] at hmem
      · rintro ⟨s, ⟨hs, hmem⟩, rfl⟩
        refine ⟨mul_pos hc_pos hs, ?_⟩
        have heq : dBalancedDilate d (((‖c‖ * s : ℝ) : ℂ)⁻¹) (dBalancedDilate d c z) =
            dBalancedDilate d u (dBalancedDilate d ((s : ℂ)⁻¹) z) := by
          rw [dBalancedDilate_mul, dBalancedDilate_mul]
          congr 1
          simp only [u, Complex.ofReal_mul]
          field_simp [hc_pos.ne', Complex.ofReal_ne_zero.mpr hs.ne']
        rw [heq, hrot]
        exact hmem
    rw [hset]
    exact real_sInf_image_mul_dbal hc_pos (dMinkowskiFunction_set_nonempty hd hopen hne hbal z)
      ⟨0, fun _ h ↦ h.1.le⟩

/-- For an open, nonempty, $d$-balanced set $\Omega \subseteq \mathbb{C}^n$ with $d_i \ge 1$, the
$d$-Minkowski functional $h_{d,\Omega}$ is upper semicontinuous. -/
theorem upperSemicontinuous_dMinkowskiFunction {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) :
    UpperSemicontinuous (dMinkowskiFunction d Ω) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  by_cases hr : r ≤ 0
  · have hemp : dMinkowskiFunction d Ω ⁻¹' Iio r = ∅ := by
      ext z
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (dMinkowskiFunction_nonneg d Ω z)
    rw [hemp]
    exact isOpen_empty
  · push Not at hr
    have hpre : dMinkowskiFunction d Ω ⁻¹' Iio r =
        (dBalancedDilate d ((r : ℂ)⁻¹)) ⁻¹' Ω := by
      ext z
      simp only [mem_preimage, mem_Iio]
      rw [mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal,
        dMinkowskiFunction_dBalancedDilate hd hopen hne hbal ((r : ℂ)⁻¹) z,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
    rw [hpre]
    exact hopen.preimage (differentiable_dBalancedDilate_vec d ((r : ℂ)⁻¹)).continuous

/-- Every sublevel set $\Omega^d(r)$ of an open, nonempty, $d$-balanced set is open. -/
theorem isOpen_dMinkowskiSublevel {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (r : ℝ) :
    IsOpen (dMinkowskiSublevel d Ω r) :=
  (upperSemicontinuous_iff_isOpen_preimage.mp
    (upperSemicontinuous_dMinkowskiFunction hd hopen hne hbal)) r

/-- Every sublevel set $\Omega^d(r)$ of an open, nonempty, $d$-balanced set ($d_i \ge 1$) is
$d$-balanced. -/
theorem isDBalanced_dMinkowskiSublevel {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (r : ℝ) :
    IsDBalanced d (dMinkowskiSublevel d Ω r) := by
  intro z hz c hc
  rw [mem_dMinkowskiSublevel_iff] at hz ⊢
  rw [dMinkowskiFunction_dBalancedDilate hd hopen hne hbal c z]
  calc ‖c‖ * dMinkowskiFunction d Ω z
      ≤ 1 * dMinkowskiFunction d Ω z :=
        mul_le_mul_of_nonneg_right hc (dMinkowskiFunction_nonneg d Ω z)
    _ < r := by simpa using hz

/-- Sublevel rescaling of the $d$-Minkowski functional: for an open, nonempty, $d$-balanced set
$\Omega \subseteq \mathbb{C}^n$ ($d_i \ge 1$) and $0 < r$,
$h_{d,\Omega^d(r)}(z) = r^{-1} h_{d,\Omega}(z)$. -/
theorem dMinkowskiFunction_dMinkowskiSublevel {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℂ (Fin n)) :
    dMinkowskiFunction d (dMinkowskiSublevel d Ω r) z =
      r⁻¹ * dMinkowskiFunction d Ω z := by
  rw [dMinkowskiFunction_def, dMinkowskiFunction_def]
  have hset : {t : ℝ | 0 < t ∧ dBalancedDilate d ((t : ℂ)⁻¹) z ∈ dMinkowskiSublevel d Ω r} =
      (fun s : ℝ ↦ r⁻¹ * s) '' {s : ℝ | 0 < s ∧ dBalancedDilate d ((s : ℂ)⁻¹) z ∈ Ω} := by
    ext t
    simp only [mem_ofPred_eq, mem_dMinkowskiSublevel_iff, mem_image]
    refine ⟨fun ⟨ht, hlt⟩ ↦ ?_, ?_⟩
    · refine ⟨r * t, ⟨mul_pos hr ht, ?_⟩, inv_mul_cancel_left₀ hr.ne' t⟩
      rw [dMinkowskiFunction_dBalancedDilate hd hopen hne hbal ((t : ℂ)⁻¹) z,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht] at hlt
      rw [mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal,
        dMinkowskiFunction_dBalancedDilate hd hopen hne hbal (((r * t : ℝ) : ℂ)⁻¹) z,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hr ht).le,
        inv_mul_lt_iff₀ (mul_pos hr ht), mul_one, mul_comm r t]
      exact hlt
    · rintro ⟨s, ⟨hs, hmem⟩, rfl⟩
      refine ⟨mul_pos (inv_pos.mpr hr) hs, ?_⟩
      rw [mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal,
        dMinkowskiFunction_dBalancedDilate hd hopen hne hbal ((s : ℂ)⁻¹) z,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, mul_one] at hmem
      rw [dMinkowskiFunction_dBalancedDilate hd hopen hne hbal (((r⁻¹ * s : ℝ) : ℂ)⁻¹) z,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos (inv_pos.mpr hr) hs).le,
        inv_mul_lt_iff₀ (mul_pos (inv_pos.mpr hr) hs)]
      calc dMinkowskiFunction d Ω z < s := hmem
        _ = (r⁻¹ * s) * r := by field_simp [hr.ne']
  rw [hset]
  exact real_sInf_image_mul_dbal (inv_pos.mpr hr)
    (dMinkowskiFunction_set_nonempty hd hopen hne hbal z) ⟨0, fun _ h ↦ h.1.le⟩

/-- The $d$-balanced squeezing function $S_{d,D}^\Omega(z)$ of a set $D \subseteq \mathbb{C}^n$
corresponding to a target set $\Omega \subseteq \mathbb{C}^n$ at $z$:
the supremum of $r > 0$ such that $\Omega^d(r) \subseteq f(D)$ for some
$f \in \mathcal{O}_u(D, \Omega)$ with $f(z) = 0$. -/
@[expose]
noncomputable def dBalancedSqueezingFunction (d : Fin n → ℕ)
    (Ω D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
    f z = 0 ∧ dMinkowskiSublevel d Ω r ⊆ f '' D}

/-- Definitional unfolding of `dBalancedSqueezingFunction`. -/
lemma dBalancedSqueezingFunction_def (d : Fin n → ℕ)
    (Ω D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedSqueezingFunction d Ω D z =
      sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
        f z = 0 ∧ dMinkowskiSublevel d Ω r ⊆ f '' D} :=
  rfl

/-- A subset $D \subseteq \mathbb{C}^n$ has the uniform $d$-balanced squeezing property with
respect to $\Omega$ if $S_{d,D}^\Omega$ has a strictly positive uniform lower bound on $D$. -/
@[expose]
def IsDBalancedHHR (d : Fin n → ℕ) (Ω D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ dBalancedSqueezingFunction d Ω D z

/-- Definitional unfolding of `IsDBalancedHHR`. -/
lemma isDBalancedHHR_def (d : Fin n → ℕ) (Ω D : Set (EuclideanSpace ℂ (Fin n))) :
    IsDBalancedHHR d Ω D =
      ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ dBalancedSqueezingFunction d Ω D z :=
  rfl

/-- Equivalence characterization of `IsDBalancedHHR`. -/
lemma isDBalancedHHR_iff (d : Fin n → ℕ) (Ω D : Set (EuclideanSpace ℂ (Fin n))) :
    IsDBalancedHHR d Ω D ↔
      ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ dBalancedSqueezingFunction d Ω D z :=
  Iff.rfl

private lemma dBalancedSqueezingFunction_radius_le_one {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hproper : Ω ≠ univ) {D : Set (EuclideanSpace ℂ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : r ∈ {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
      f z = 0 ∧ dMinkowskiSublevel d Ω r ⊆ f '' D}) : r ≤ 1 := by
  rcases hr with ⟨hr, f, hf, -, hsub⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Ω := by
    by_contra hall
    push Not at hall
    exact hproper (eq_univ_of_forall hall)
  have hx_ge : 1 ≤ dMinkowskiFunction d Ω x := by
    by_contra hlt
    push Not at hlt
    exact hx ((mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal x).mpr hlt)
  have hx_pos : 0 < dMinkowskiFunction d Ω x := lt_of_lt_of_le zero_lt_one hx_ge
  let s : ℝ := (1 + r) / (2 * dMinkowskiFunction d Ω x)
  have hs_pos : 0 < s := by positivity
  let y : EuclideanSpace ℂ (Fin n) := dBalancedDilate d (s : ℂ) x
  have hy_val : dMinkowskiFunction d Ω y = (1 + r) / 2 := by
    rw [dMinkowskiFunction_dBalancedDilate hd hopen hne hbal (s : ℂ) x, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le]
    dsimp [s]
    field_simp [hx_pos.ne']
  have hy_mem : y ∈ dMinkowskiSublevel d Ω r := by
    rw [mem_dMinkowskiSublevel_iff, hy_val]
    linarith
  obtain ⟨w, hwD, hfw⟩ := hsub hy_mem
  have hw_omega := hf.2.1 hwD
  rw [hfw, mem_iff_dMinkowskiFunction_lt_one hd hopen hne hbal, hy_val] at hw_omega
  linarith

/-- When $\Omega \ne \mathbb{C}^n$ is open, nonempty, and $d$-balanced ($d_i \ge 1$), every
admissible radius for `dBalancedSqueezingFunction d Ω D z` is bounded above by `1`. -/
theorem dBalancedSqueezingFunction_set_bddAbove {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hproper : Ω ≠ univ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
      f z = 0 ∧ dMinkowskiSublevel d Ω r ⊆ f '' D} :=
  ⟨1, fun _ hr ↦ dBalancedSqueezingFunction_radius_le_one hd hopen hne hbal hproper hr⟩

/-- The $d$-balanced squeezing function is always nonnegative. -/
theorem dBalancedSqueezingFunction_nonneg (d : Fin n → ℕ)
    (Ω D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ dBalancedSqueezingFunction d Ω D z :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- When $\Omega \ne \mathbb{C}^n$ is open, nonempty, and $d$-balanced ($d_i \ge 1$),
$S_{d,D}^\Omega(z) \le 1$. -/
theorem dBalancedSqueezingFunction_le_one {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hproper : Ω ≠ univ) (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    dBalancedSqueezingFunction d Ω D z ≤ 1 := by
  rw [dBalancedSqueezingFunction_def]
  exact Real.sSup_le
    (fun _ hr ↦ dBalancedSqueezingFunction_radius_le_one hd hopen hne hbal hproper hr)
    zero_le_one

/-- Lower bound on `dBalancedSqueezingFunction` from an explicit univalent holomorphic map. -/
theorem dBalancedSqueezingFunction_ge_of_subset_image {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {Ω D : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    (hbal : IsDBalanced d Ω) (hproper : Ω ≠ univ) {z : EuclideanSpace ℂ (Fin n)}
    {r : ℝ} (hr : 0 < r) {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : f ∈ univalentHolomorphicMaps D Ω) (hfz : f z = 0)
    (hsub : dMinkowskiSublevel d Ω r ⊆ f '' D) :
    r ≤ dBalancedSqueezingFunction d Ω D z :=
  le_csSup (dBalancedSqueezingFunction_set_bddAbove hd hopen hne hbal hproper D z)
    ⟨hr, f, hf, hfz, hsub⟩

end DBalancedSqueezing

end Papers.arxiv_2211_14971
