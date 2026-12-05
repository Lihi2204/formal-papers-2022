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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2

public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall

/-!
# Squeezing Function, Minkowski Gauge, and Generalized Squeezing Function

Core definitions and basic bounds from Section 1 of Naveen Gupta and Sanjay Kumar Pant,
*A note on squeezing function and its generalizations* (`arXiv:2211.14971`):

* Univalent holomorphic maps $\mathcal{O}_u(D, \Omega)$ on subsets of $\mathbb{C}^n$
  (`EuclideanSpace ℂ (Fin n)`), the classical squeezing function $S_D$, holomorphic homogeneous
  regularity (`IsHHR`), and exact evaluation $S_{\mathbb{B}^n}(z) = 1$ on the unit ball via
  Rudin's ball automorphisms (`Complex.unitBallMobius`).
* Balanced domains, the Minkowski functional $h_\Omega$, sublevel sets $\Omega(r)$, and the
  generalized squeezing function $S_D^\Omega$ with uniform regularity `IsGeneralizedHHR`.

## Main declarations

* `Papers.arxiv_2211_14971.univalentHolomorphicMaps`: univalent holomorphic maps
  $\mathcal{O}_u(D, \Omega)$.
* `Papers.arxiv_2211_14971.squeezingFunction`, `Papers.arxiv_2211_14971.IsHHR`,
  `Papers.arxiv_2211_14971.squeezingFunction_ball_eq_one`: classical squeezing function $S_D$,
  holomorphic homogeneous regularity, and $S_{\mathbb{B}^n}(z) = 1$.
* `Papers.arxiv_2211_14971.minkowskiFunction`, `Papers.arxiv_2211_14971.minkowskiSublevel`,
  `Papers.arxiv_2211_14971.generalizedSqueezingFunction`,
  `Papers.arxiv_2211_14971.IsGeneralizedHHR`: Minkowski gauge $h_\Omega$, sublevels
  $\Omega(r)$, and generalized squeezing function $S_D^\Omega$.

## Source correspondence

In `main.tex`, Section 1 (`\section{introduction}`, lines 65–100):

* $\mathcal{O}_u(D, \Omega)$: `univalentHolomorphicMaps`.
* $S_D(z)$ and HHR: `squeezingFunction`, `IsHHR`, `squeezingFunction_ball_eq_one`.
* $h_\Omega(z)$, $\Omega(r)$, and $S_D^\Omega(z)$: `minkowskiFunction`, `minkowskiSublevel`,
  `minkowskiFunction_eq_gauge`, `generalizedSqueezingFunction`, `IsGeneralizedHHR`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2211_14971

section UnivalentHolomorphic

variable {n : ℕ}

/-- The set $\mathcal{O}_u(D, \Omega)$ of injective holomorphic maps from $D \subseteq \mathbb{C}^n$
into $\Omega \subseteq \mathbb{C}^n$. -/
def univalentHolomorphicMaps (D Ω : Set (EuclideanSpace ℂ (Fin n))) :
    Set (EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :=
  {f | DifferentiableOn ℂ f D ∧ MapsTo f D Ω ∧ InjOn f D}

/-- Definitional unfolding of `univalentHolomorphicMaps`. -/
lemma univalentHolomorphicMaps_def (D Ω : Set (EuclideanSpace ℂ (Fin n))) :
    univalentHolomorphicMaps D Ω =
      {f | DifferentiableOn ℂ f D ∧ MapsTo f D Ω ∧ InjOn f D} :=
  rfl

/-- Membership characterization for `univalentHolomorphicMaps`. -/
@[simp, grind =]
lemma mem_univalentHolomorphicMaps_iff {D Ω : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    f ∈ univalentHolomorphicMaps D Ω ↔
      DifferentiableOn ℂ f D ∧ MapsTo f D Ω ∧ InjOn f D :=
  Iff.rfl

/-- Composition of univalent holomorphic maps is univalent holomorphic. -/
theorem univalentHolomorphicMaps_comp {D Ω₁ Ω₂ : Set (EuclideanSpace ℂ (Fin n))}
    {f g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : f ∈ univalentHolomorphicMaps D Ω₁) (hg : g ∈ univalentHolomorphicMaps Ω₁ Ω₂) :
    g ∘ f ∈ univalentHolomorphicMaps D Ω₂ :=
  ⟨hg.1.comp hf.1 hf.2.1, hg.2.1.comp hf.2.1, hg.2.2.comp hf.2.2 hf.2.1⟩

/-- The identity map belongs to `univalentHolomorphicMaps D D`. -/
theorem id_mem_univalentHolomorphicMaps (D : Set (EuclideanSpace ℂ (Fin n))) :
    id ∈ univalentHolomorphicMaps D D :=
  ⟨differentiableOn_id, mapsTo_id D, injOn_id D⟩

end UnivalentHolomorphic

/-! ### Classical Squeezing Function and Holomorphic Homogeneous Regularity -/

section ClassicalSqueezing

variable {n : ℕ}

/-- The classical squeezing function $S_D(z)$ of a subset $D \subseteq \mathbb{C}^n$ at $z$:
the supremum of radii $r > 0$ such that $\mathbb{B}^n(0, r) \subseteq f(D)$ for some injective
holomorphic map $f : D \to \mathbb{B}^n$ with $f(z) = 0$. -/
noncomputable def squeezingFunction (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D (ball 0 1),
    f z = 0 ∧ ball 0 r ⊆ f '' D}

/-- Definitional unfolding of `squeezingFunction`. -/
lemma squeezingFunction_def (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    squeezingFunction D z =
      sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D (ball 0 1),
        f z = 0 ∧ ball 0 r ⊆ f '' D} :=
  rfl

/-- A subset $D \subseteq \mathbb{C}^n$ is *holomorphic homogeneous regular* (HHR) if its
squeezing function has a strictly positive uniform lower bound on $D$. -/
def IsHHR (D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ squeezingFunction D z

/-- Definitional unfolding of `IsHHR`. -/
lemma isHHR_def (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsHHR D = ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ squeezingFunction D z :=
  rfl

/-- Equivalence characterization of `IsHHR`. -/
@[simp, grind =]
lemma isHHR_iff (D : Set (EuclideanSpace ℂ (Fin n))) :
    IsHHR D ↔ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ squeezingFunction D z :=
  Iff.rfl

private lemma squeezingFunction_radius_le_one [NeZero n] {D : Set (EuclideanSpace ℂ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : r ∈ {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D (ball 0 1),
      f z = 0 ∧ ball 0 r ⊆ f '' D}) : r ≤ 1 := by
  rcases hr with ⟨hr, f, hf, -, hsub⟩
  by_contra hgt
  push Not at hgt
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let y : EuclideanSpace ℂ (Fin n) := (((1 + r) / 2 : ℝ) : ℂ) • e
  have hy_norm : ‖y‖ = (1 + r) / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_norm, mul_one]
  have hy_mem : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r := by
    rw [mem_ball_zero_iff, hy_norm]
    linarith
  obtain ⟨w, hwD, hfw⟩ := hsub hy_mem
  have h1 := hf.2.1 hwD
  rw [hfw, mem_ball_zero_iff, hy_norm] at h1
  linarith

/-- Every admissible radius for `squeezingFunction` on $\mathbb{C}^n$ ($n \ge 1$) is bounded
above by `1`. -/
theorem squeezingFunction_set_bddAbove [NeZero n] (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D (ball 0 1),
      f z = 0 ∧ ball 0 r ⊆ f '' D} :=
  ⟨1, fun _ hr ↦ squeezingFunction_radius_le_one hr⟩

/-- The classical squeezing function is always nonnegative. -/
theorem squeezingFunction_nonneg (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ squeezingFunction D z :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- The classical squeezing function on $\mathbb{C}^n$ ($n \ge 1$) is bounded above by `1`. -/
theorem squeezingFunction_le_one [NeZero n] (D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : squeezingFunction D z ≤ 1 := by
  rw [squeezingFunction_def]
  exact Real.sSup_le (fun _ hr ↦ squeezingFunction_radius_le_one hr) zero_le_one

/-- Lower bound on `squeezingFunction` from an explicit univalent holomorphic map into
`ball 0 1`. -/
theorem squeezingFunction_ge_of_subset_image [NeZero n] {D : Set (EuclideanSpace ℂ (Fin n))}
    {z : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : f ∈ univalentHolomorphicMaps D (ball 0 1)) (hfz : f z = 0)
    (hsub : ball 0 r ⊆ f '' D) : r ≤ squeezingFunction D z :=
  le_csSup (squeezingFunction_set_bddAbove D z) ⟨hr, f, hf, hfz, hsub⟩

/-- Rudin's Möbius automorphism `Complex.unitBallMobius z` belongs to
`univalentHolomorphicMaps (ball 0 1) (ball 0 1)` whenever `z ∈ ball 0 1`. -/
theorem unitBallMobius_mem_univalentHolomorphicMaps
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Complex.unitBallMobius z ∈
      univalentHolomorphicMaps (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball 0 1) := by
  have h := Complex.isBiholomorphicOn_unitBallMobius hz
  rw [Complex.isBiholomorphicOn_def] at h
  obtain ⟨hdiff, hbij, -⟩ := h
  exact ⟨hdiff, hbij.mapsTo, hbij.injOn⟩

/-- `Complex.unitBallMobius z` maps `ball 0 1` onto `ball 0 1`. -/
theorem image_unitBallMobius_ball {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    Complex.unitBallMobius z '' ball (0 : EuclideanSpace ℂ (Fin n)) 1 = ball 0 1 := by
  have h := Complex.isBiholomorphicOn_unitBallMobius hz
  rw [Complex.isBiholomorphicOn_def] at h
  obtain ⟨-, hbij, -⟩ := h
  exact hbij.image_eq

/-- The classical squeezing function of the unit ball $\mathbb{B}^n$ ($n \ge 1$) is
identically `1`. -/
theorem squeezingFunction_ball_eq_one [NeZero n] {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    squeezingFunction (ball (0 : EuclideanSpace ℂ (Fin n)) 1) z = 1 := by
  refine le_antisymm (squeezingFunction_le_one _ _) ?_
  refine squeezingFunction_ge_of_subset_image zero_lt_one
    (unitBallMobius_mem_univalentHolomorphicMaps hz) (Complex.unitBallMobius_self z) ?_
  rw [image_unitBallMobius_ball hz]

end ClassicalSqueezing

/-! ### Balanced Domains, Minkowski Gauge, and Generalized Squeezing Function -/

section GeneralizedSqueezing

variable {n : ℕ}

/-- The Minkowski functional $h_\Omega(z) := \inf \{ t > 0 : z / t \in \Omega \}$ on
$\mathbb{C}^n$. -/
noncomputable def minkowskiFunction (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹ • z) ∈ Ω}

/-- Definitional unfolding of `minkowskiFunction`. -/
lemma minkowskiFunction_def (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    minkowskiFunction Ω z = sInf {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹ • z) ∈ Ω} :=
  rfl

/-- The Minkowski sublevel set $\Omega(r) := \{ z \in \mathbb{C}^n : h_\Omega(z) < r \}$. -/
def minkowskiSublevel (Ω : Set (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {z | minkowskiFunction Ω z < r}

/-- Definitional unfolding of `minkowskiSublevel`. -/
lemma minkowskiSublevel_def (Ω : Set (EuclideanSpace ℂ (Fin n))) (r : ℝ) :
    minkowskiSublevel Ω r = {z | minkowskiFunction Ω z < r} :=
  rfl

/-- Membership characterization for `minkowskiSublevel`. -/
@[simp, grind =]
lemma mem_minkowskiSublevel_iff {Ω : Set (EuclideanSpace ℂ (Fin n))} {r : ℝ}
    {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ minkowskiSublevel Ω r ↔ minkowskiFunction Ω z < r :=
  Iff.rfl

/-- `minkowskiFunction Ω` coincides with Mathlib's `gauge Ω` on `EuclideanSpace ℂ (Fin n)`. -/
theorem minkowskiFunction_eq_gauge (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    minkowskiFunction Ω z = gauge Ω z := by
  rw [minkowskiFunction_def, gauge_def']
  congr 1 with t
  simp only [mem_Ioi, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ?_
  have hsmul : ((t : ℂ)⁻¹ • z) = (t⁻¹ : ℝ) • z := by
    ext i; simp
  rw [hsmul]

/-- The Minkowski function is always nonnegative. -/
theorem minkowskiFunction_nonneg (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ minkowskiFunction Ω z := by
  rw [minkowskiFunction_eq_gauge]
  exact gauge_nonneg z

/-- The Minkowski function vanishes at the origin. -/
@[simp]
theorem minkowskiFunction_zero (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    minkowskiFunction Ω 0 = 0 := by
  rw [minkowskiFunction_eq_gauge, gauge_zero]

private lemma real_sInf_image_mul {c : ℝ} (hc : 0 < c) {S : Set ℝ} (hne : S.Nonempty)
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

/-- For a balanced set $\Omega \subseteq \mathbb{C}^n$, $h_\Omega(c z) = \|c\| h_\Omega(z)$ for all
$c \in \mathbb{C}$ and $z \in \mathbb{C}^n$. -/
theorem minkowskiFunction_smul {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbal : Balanced ℂ Ω)
    (c : ℂ) (z : EuclideanSpace ℂ (Fin n)) :
    minkowskiFunction Ω (c • z) = ‖c‖ * minkowskiFunction Ω z := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by simp [u, div_self hc_pos.ne']
    have hu_inv_norm : ‖u⁻¹‖ = 1 := by simp [hu_norm]
    have hrot : ∀ w : EuclideanSpace ℂ (Fin n), (u • w) ∈ Ω ↔ w ∈ Ω := by
      intro w
      refine ⟨fun h ↦ ?_, fun h ↦ hbal.smul_mem hu_norm.le h⟩
      have hback := hbal.smul_mem hu_inv_norm.le h
      rwa [inv_smul_smul₀ (by simp [u, hc])] at hback
    rw [minkowskiFunction_def, minkowskiFunction_def]
    have hset : {t : ℝ | 0 < t ∧ ((t : ℂ)⁻¹ • (c • z)) ∈ Ω} =
        (fun s : ℝ ↦ ‖c‖ * s) '' {s : ℝ | 0 < s ∧ ((s : ℂ)⁻¹ • z) ∈ Ω} := by
      ext t
      simp only [mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨ht, hmem⟩ ↦ ?_, ?_⟩
      · refine ⟨t / ‖c‖, ⟨div_pos ht hc_pos, ?_⟩, mul_div_cancel₀ t hc_pos.ne'⟩
        have heq : ((t : ℂ)⁻¹ • (c • z)) = u • (((t / ‖c‖ : ℝ) : ℂ)⁻¹ • z) := by
          rw [smul_smul, smul_smul]
          congr 1
          simp only [u, Complex.ofReal_div, inv_div]
          field_simp [hc_pos.ne', Complex.ofReal_ne_zero.mpr ht.ne']
        rwa [heq, hrot] at hmem
      · rintro ⟨s, ⟨hs, hmem⟩, rfl⟩
        refine ⟨mul_pos hc_pos hs, ?_⟩
        have heq : (((‖c‖ * s : ℝ) : ℂ)⁻¹ • (c • z)) = u • ((s : ℂ)⁻¹ • z) := by
          rw [smul_smul, smul_smul]
          congr 1
          simp only [u, Complex.ofReal_mul]
          field_simp [hc_pos.ne', Complex.ofReal_ne_zero.mpr hs.ne']
        rw [heq, hrot]
        exact hmem
    rw [hset]
    by_cases hne : {s : ℝ | 0 < s ∧ ((s : ℂ)⁻¹ • z) ∈ Ω}.Nonempty
    · exact real_sInf_image_mul hc_pos hne ⟨0, fun _ h ↦ h.1.le⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]

/-- For an open, nonempty, balanced set $\Omega \subseteq \mathbb{C}^n$,
$z \in \Omega \iff h_\Omega(z) < 1$. -/
theorem mem_iff_minkowskiFunction_lt_one {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω)
    (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ Ω ↔ minkowskiFunction Ω z < 1 := by
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := by
    obtain ⟨w, hw⟩ := hne
    have hsm : (0 : ℂ) • w ∈ Ω := hbal.smul_mem (by simp) hw
    simpa using hsm
  have habs : Absorbent ℝ Ω := absorbent_nhds_zero (hopen.mem_nhds h0)
  rw [minkowskiFunction_eq_gauge]
  refine ⟨fun hz ↦ ?_, fun hlt ↦ ?_⟩
  · have hcont1 : ContinuousAt (fun t : ℝ ↦ (t : ℂ)⁻¹ • z) 1 :=
      (Complex.continuous_ofReal.continuousAt.inv₀ (by simp)).smul continuousAt_const
    have hmem1 : (fun t : ℝ ↦ (t : ℂ)⁻¹ • z) 1 ∈ Ω := by simpa using hz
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
    have ht0_mem : ((t0 : ℂ)⁻¹ • z) ∈ Ω := hε ht0_dist
    have hle : gauge Ω z ≤ t0 := by
      rw [← minkowskiFunction_eq_gauge, minkowskiFunction_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨ht0_pos, ht0_mem⟩
    linarith
  · obtain ⟨b, hb_pos, hb_lt, hbz⟩ := exists_lt_of_gauge_lt habs hlt
    rw [mem_smul_set_iff_inv_smul_mem₀ hb_pos.ne'] at hbz
    have heq : z = ((b : ℂ) • ((b⁻¹ : ℝ) • z)) := by
      ext i
      simp [hb_pos.ne']
    rw [heq]
    refine hbal.smul_mem ?_ hbz
    rw [Complex.norm_real, Real.norm_of_nonneg hb_pos.le]
    exact hb_lt.le

/-- For an open, nonempty, balanced set $\Omega \subseteq \mathbb{C}^n$, $\Omega(1) = \Omega$. -/
theorem minkowskiSublevel_one_eq {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) :
    minkowskiSublevel Ω 1 = Ω := by
  ext z
  exact (mem_iff_minkowskiFunction_lt_one hopen hne hbal z).symm

/-- For $c > 0$ and a balanced set $\Omega \subseteq \mathbb{C}^n$,
$(c : \mathbb{C}) \cdot \Omega(r) = \Omega(c r)$. -/
theorem smul_minkowskiSublevel_of_pos {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbal : Balanced ℂ Ω)
    {c r : ℝ} (hc : 0 < c) :
    ((c : ℂ) • minkowskiSublevel Ω r) = minkowskiSublevel Ω (c * r) := by
  ext z
  simp only [mem_smul_set, mem_minkowskiSublevel_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [minkowskiFunction_smul hbal (c : ℂ) w, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_lt_mul_of_pos_left hw hc
  · refine ⟨(c⁻¹ : ℂ) • z, ?_, ?_⟩
    · rw [minkowskiFunction_smul hbal (c⁻¹ : ℂ) z, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc]
      exact hz
    · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]

/-- The generalized squeezing function $S_D^\Omega(z)$ of a subset $D \subseteq \mathbb{C}^n$
relative to a target set $\Omega \subseteq \mathbb{C}^n$ at $z$:
the supremum of $r > 0$ such that $\Omega(r) \subseteq f(D)$ for some
$f \in \mathcal{O}_u(D, \Omega)$ with $f(z) = 0$. -/
noncomputable def generalizedSqueezingFunction (Ω D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
    f z = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D}

/-- Definitional unfolding of `generalizedSqueezingFunction`. -/
lemma generalizedSqueezingFunction_def (Ω D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) :
    generalizedSqueezingFunction Ω D z =
      sSup {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
        f z = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D} :=
  rfl

/-- A subset $D \subseteq \mathbb{C}^n$ has the uniform generalized squeezing property with
respect to $\Omega$ if $S_D^\Omega$ has a strictly positive uniform lower bound on $D$. -/
def IsGeneralizedHHR (Ω D : Set (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ generalizedSqueezingFunction Ω D z

/-- Definitional unfolding of `IsGeneralizedHHR`. -/
lemma isGeneralizedHHR_def (Ω D : Set (EuclideanSpace ℂ (Fin n))) :
    IsGeneralizedHHR Ω D = ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ generalizedSqueezingFunction Ω D z :=
  rfl

/-- Equivalence characterization of `IsGeneralizedHHR`. -/
@[simp, grind =]
lemma isGeneralizedHHR_iff (Ω D : Set (EuclideanSpace ℂ (Fin n))) :
    IsGeneralizedHHR Ω D ↔ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ D, c ≤ generalizedSqueezingFunction Ω D z :=
  Iff.rfl

private lemma generalizedSqueezingFunction_radius_le_one {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) (hproper : Ω ≠ univ)
    {D : Set (EuclideanSpace ℂ (Fin n))} {z : EuclideanSpace ℂ (Fin n)} {r : ℝ}
    (hr : r ∈ {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
      f z = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D}) : r ≤ 1 := by
  rcases hr with ⟨hr, f, hf, -, hsub⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Ω := by
    by_contra hall
    push Not at hall
    exact hproper (eq_univ_of_forall hall)
  have hx_ge : 1 ≤ minkowskiFunction Ω x := by
    by_contra hlt
    push Not at hlt
    exact hx ((mem_iff_minkowskiFunction_lt_one hopen hne hbal x).mpr hlt)
  have hx_pos : 0 < minkowskiFunction Ω x := lt_of_lt_of_le zero_lt_one hx_ge
  let s : ℝ := (1 + r) / (2 * minkowskiFunction Ω x)
  have hs_pos : 0 < s := by positivity
  let y : EuclideanSpace ℂ (Fin n) := (s : ℂ) • x
  have hy_val : minkowskiFunction Ω y = (1 + r) / 2 := by
    rw [minkowskiFunction_smul hbal (s : ℂ) x, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le]
    dsimp [s]
    field_simp [hx_pos.ne']
  have hy_mem : y ∈ minkowskiSublevel Ω r := by
    rw [mem_minkowskiSublevel_iff, hy_val]
    linarith
  obtain ⟨w, hwD, hfw⟩ := hsub hy_mem
  have hw_omega := hf.2.1 hwD
  rw [hfw, mem_iff_minkowskiFunction_lt_one hopen hne hbal, hy_val] at hw_omega
  linarith

/-- When $\Omega \ne \mathbb{C}^n$ is open, nonempty, and balanced, every admissible radius for
`generalizedSqueezingFunction Ω D z` is bounded above by `1`. -/
theorem generalizedSqueezingFunction_set_bddAbove {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) (hproper : Ω ≠ univ)
    (D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    BddAbove {r : ℝ | 0 < r ∧ ∃ f ∈ univalentHolomorphicMaps D Ω,
      f z = 0 ∧ minkowskiSublevel Ω r ⊆ f '' D} :=
  ⟨1, fun _ hr ↦ generalizedSqueezingFunction_radius_le_one hopen hne hbal hproper hr⟩

/-- The generalized squeezing function is always nonnegative. -/
theorem generalizedSqueezingFunction_nonneg (Ω D : Set (EuclideanSpace ℂ (Fin n)))
    (z : EuclideanSpace ℂ (Fin n)) : 0 ≤ generalizedSqueezingFunction Ω D z :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.le

/-- When $\Omega \ne \mathbb{C}^n$ is open, nonempty, and balanced, $S_D^\Omega(z) \le 1$. -/
theorem generalizedSqueezingFunction_le_one {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) (hproper : Ω ≠ univ)
    (D : Set (EuclideanSpace ℂ (Fin n))) (z : EuclideanSpace ℂ (Fin n)) :
    generalizedSqueezingFunction Ω D z ≤ 1 := by
  rw [generalizedSqueezingFunction_def]
  exact Real.sSup_le
    (fun _ hr ↦ generalizedSqueezingFunction_radius_le_one hopen hne hbal hproper hr)
    zero_le_one

/-- Lower bound on `generalizedSqueezingFunction` from an explicit univalent holomorphic map. -/
theorem generalizedSqueezingFunction_ge_of_subset_image {Ω D : Set (EuclideanSpace ℂ (Fin n))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbal : Balanced ℂ Ω) (hproper : Ω ≠ univ)
    {z : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : f ∈ univalentHolomorphicMaps D Ω) (hfz : f z = 0)
    (hsub : minkowskiSublevel Ω r ⊆ f '' D) :
    r ≤ generalizedSqueezingFunction Ω D z :=
  le_csSup (generalizedSqueezingFunction_set_bddAbove hopen hne hbal hproper D z)
    ⟨hr, f, hf, hfz, hsub⟩

end GeneralizedSqueezing

end Papers.arxiv_2211_14971
