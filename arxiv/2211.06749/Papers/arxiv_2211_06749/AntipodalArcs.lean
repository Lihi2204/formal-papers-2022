module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2211_06749.QuadrantSums

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Antipodal Arcs, Subarc Approximations, and Perturbed Long-Chord Arcs

Formalization of the antipodal arc operators $\{a\}^{\mathrm{ap}}$, $\{a\}^{\mathrm{ap},d}$,
$X^{\cap}$, $X^{\cup}$, $X^{\cup,d}$, the subarcs $C_i$ and $C_I$, the index-interval box
identities $C_i^{\cap}(n) = C_{L(i,k)}(n)$ and $C_i^{\cup}(n) = C_{L'(i,k)}(n)$, and the
$O(1)$ box-difference bound for $C_i^{\cup,d}(n) \setminus C_i^{\cup}(n)$ at
$d = \sqrt{3} - 2\sqrt{2}/n$ from Section 3 of Martin Klazar, "Bertrand's paradox on a monitor"
(`arXiv:2211.06749v1`), under standard Lean axioms.

## Main declarations

* `antipodalArc`, `antipodalArcDist`, `antipodalInter`, `antipodalUnion`, `antipodalUnionDist`,
  `antipodalArcDist_circlePoint`, `antipodalArc_circlePoint`,
  `dist_gt_sqrt_three_of_mem_antipodalInter`, `antipodalInter_subset_antipodalUnion`,
  `antipodalUnion_subset_antipodalUnionDist`, `mem_antipodalUnionDist_of_dist_gt`:
  antipodal arcs and perturbed antipodal arcs on `unitCircle` and their angular characterizations.
* `subArc`, `subArcSet`, `boxApprox_subArcSet`, `boxApprox_subArcSet_eq_arcBoxes_Icc`,
  `antipodalInter_subArc_eq_Icc`, `boxApprox_antipodalInter_subArc`,
  `antipodalUnion_subArc_eq_openCircleArc`, `boxApprox_antipodalUnion_subArc`:
  equal-length subarcs $C_i$, subarc unions $C_I$, and the box-approximation identities
  $C_i^{\cap}(n) = C_{L(i,k)}(n)$ and $C_i^{\cup}(n) = C_{L'(i,k)}(n)$.
* `antipodalUnionDist_subArc_eq_openCircleArc`, `two_pi_div_three_sub_arccos_le`,
  `antipodalUnionDist_subArc_sdiff_subset`, `circleApproxBoxes`,
  `card_circleApproxBoxes_antipodalUnionDist_sdiff_le`,
  `boxApprox_antipodalUnionDist_sdiff_subset_arcBoxes`:
  angular expansion of $C_i^{\cup,d}$, Lipschitz bound on $2\pi/3 - \arccos(1 - d^2/2)$, and the
  uniform $O(1)$ bound $|X_{i,n}| \le 1682$ at $d = \sqrt{3} - 2\sqrt{2}/n$.

## Source correspondence

* `main.tex`, Section 3:
  * Lines 476–503: `antipodalArc`, `antipodalArc_circlePoint`, `antipodalInter`,
    `dist_gt_sqrt_three_of_mem_antipodalInter`, `antipodalArcDist`, `antipodalUnion`,
    `antipodalUnionDist`, `antipodalInter_subset_antipodalUnion`,
    `antipodalUnion_subset_antipodalUnionDist`, `mem_antipodalUnionDist_of_dist_gt`.
  * Lines 526–561: `subArc`, `subArcSet`, `boxApprox_subArcSet`,
    `boxApprox_subArcSet_eq_arcBoxes_Icc`, `antipodalInter_subArc_eq_Icc`,
    `boxApprox_antipodalInter_subArc`, `antipodalUnion_subArc_eq_openCircleArc`,
    `boxApprox_antipodalUnion_subArc`.
  * Lines 582–608 (Proof of Theorem 3.1, Step 1, $X_{i,n}$ bound):
    `antipodalUnionDist_subArc_eq_openCircleArc`, `two_pi_div_three_sub_arccos_le`,
    `antipodalUnionDist_subArc_sdiff_subset`, `circleApproxBoxes`,
    `card_circleApproxBoxes_antipodalUnionDist_sdiff_le`,
    `boxApprox_antipodalUnionDist_sdiff_subset_arcBoxes`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2211_06749

/-! ### Antipodal arcs and distance-perturbed antipodal arcs on `unitCircle` -/

/-- The open arc $\{a\}^{\mathrm{ap}} = \{b \in C \mid |ab| > \sqrt{3}\}$ antipodal to $a$. -/
noncomputable def antipodalArc (a : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {b ∈ unitCircle | √3 < dist a b}

/-- Definitional formula for `antipodalArc`. -/
theorem antipodalArc_def (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArc a = {b ∈ unitCircle | √3 < dist a b} := by rfl

/-- Membership characterization for `antipodalArc`. -/
@[simp, grind =]
theorem mem_antipodalArc_iff {a b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ antipodalArc a ↔ b ∈ unitCircle ∧ √3 < dist a b := by rfl

/-- Every point of `antipodalArc a` lies on `unitCircle`. -/
theorem antipodalArc_subset_unitCircle (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArc a ⊆ unitCircle := fun _ hb ↦ hb.1

/-- The $d$-perturbed antipodal arc $\{a\}^{\mathrm{ap},d} = \{b \in C \mid |ab| > d\}$. -/
def antipodalArcDist (d : ℝ) (a : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {b ∈ unitCircle | d < dist a b}

/-- Definitional formula for `antipodalArcDist`. -/
theorem antipodalArcDist_def (d : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArcDist d a = {b ∈ unitCircle | d < dist a b} := by rfl

/-- Membership characterization for `antipodalArcDist`. -/
@[simp, grind =]
theorem mem_antipodalArcDist_iff {d : ℝ} {a b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ antipodalArcDist d a ↔ b ∈ unitCircle ∧ d < dist a b := by rfl

/-- Every point of `antipodalArcDist d a` lies on `unitCircle`. -/
theorem antipodalArcDist_subset_unitCircle (d : ℝ) (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArcDist d a ⊆ unitCircle := fun _ hb ↦ hb.1

/-- At threshold $d = \sqrt{3}$, `antipodalArcDist √3 a` coincides with `antipodalArc a`. -/
@[simp]
theorem antipodalArcDist_sqrt_three (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArcDist √3 a = antipodalArc a := by rfl

/-- Antitonicity of `antipodalArcDist d a` in the threshold $d$. -/
theorem antipodalArcDist_anti {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) (a : EuclideanSpace ℝ (Fin 2)) :
    antipodalArcDist d₂ a ⊆ antipodalArcDist d₁ a := fun _ hb ↦ ⟨hb.1, lt_of_le_of_lt hd hb.2⟩

/-- Evaluation $\arccos(-1/2) = 2\pi/3$. -/
theorem arccos_neg_half : Real.arccos (-1 / 2 : ℝ) = 2 * π / 3 := by
  refine Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private theorem cos_lt_one_sub_sq_div_two_iff {d u : ℝ} (hd0 : 0 ≤ d) (hd2 : d < 2)
    (hu0 : 0 ≤ u) (hu2 : u < 2 * π) :
    Real.cos u < 1 - d ^ 2 / 2 ↔
      Real.arccos (1 - d ^ 2 / 2) < u ∧ u < 2 * π - Real.arccos (1 - d ^ 2 / 2) := by
  have hd_sq : d ^ 2 < 4 := by nlinarith
  set x := 1 - d ^ 2 / 2
  set δ := Real.arccos x
  have hx1 : -1 < x := by dsimp [x]; linarith
  have hx2 : x ≤ 1 := by dsimp [x]; nlinarith [sq_nonneg d]
  have hcos_δ : Real.cos δ = x := Real.cos_arccos hx1.le hx2
  have hδ0 : 0 ≤ δ := Real.arccos_nonneg _
  have hδ_lt_pi : δ < π := Real.arccos_lt_pi.mpr hx1
  rw [← hcos_δ]
  rcases le_or_gt u π with hu_pi | hu_pi
  · have hiff : Real.cos u < Real.cos δ ↔ δ < u :=
      Real.strictAntiOn_cos.lt_iff_gt ⟨hu0, hu_pi⟩ ⟨hδ0, hδ_lt_pi.le⟩
    refine hiff.trans ⟨fun h ↦ ⟨h, by linarith⟩, fun h ↦ h.1⟩
  · have hv0 : 0 ≤ 2 * π - u := by linarith
    have hv_pi : 2 * π - u ≤ π := by linarith
    have hcos_v : Real.cos u = Real.cos (2 * π - u) := (Real.cos_two_pi_sub u).symm
    rw [hcos_v]
    have hiff : Real.cos (2 * π - u) < Real.cos δ ↔ δ < 2 * π - u :=
      Real.strictAntiOn_cos.lt_iff_gt ⟨hv0, hv_pi⟩ ⟨hδ0, hδ_lt_pi.le⟩
    refine hiff.trans ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2]⟩

/-- Angular characterization of $\{(\cos \alpha, \sin \alpha)\}^{\mathrm{ap},d}$ for
$0 \le d < 2$. -/
theorem antipodalArcDist_circlePoint {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d < 2) (α : ℝ) :
    antipodalArcDist d (circlePoint α) =
      openCircleArc (α + Real.arccos (1 - d ^ 2 / 2))
        (α + (2 * π - Real.arccos (1 - d ^ 2 / 2))) := by
  have hd_sq : d ^ 2 < 4 := by nlinarith
  set δ := Real.arccos (1 - d ^ 2 / 2)
  have hδ_pos : 0 ≤ δ := Real.arccos_nonneg _
  have hδ_lt_pi : δ < π := Real.arccos_lt_pi.mpr (by linarith)
  ext b
  rw [mem_antipodalArcDist_iff, openCircleArc_def, mem_image]
  refine ⟨fun ⟨hbC, hdist⟩ ↦ ?_, fun ⟨t, ⟨ht1, ht2⟩, htb⟩ ↦ ?_⟩
  · obtain ⟨t₀, rfl⟩ : b ∈ range circlePoint := by rwa [range_circlePoint]
    have htwo_pi : 0 < 2 * π := by positivity
    set m : ℤ := ⌊(t₀ - α) / (2 * π)⌋
    set t : ℝ := t₀ + 2 * π * (-m : ℤ)
    have ht_eq : circlePoint t = circlePoint t₀ := circlePoint_add_two_pi_mul_int t₀ (-m)
    have hm_le : (m : ℝ) ≤ (t₀ - α) / (2 * π) := Int.floor_le _
    have hm_lt : (t₀ - α) / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hu0 : 0 ≤ t - α := by
      have h1 : (m : ℝ) * (2 * π) ≤ t₀ - α := (le_div_iff₀ htwo_pi).mp hm_le
      dsimp [t]; push_cast; linarith
    have hu2 : t - α < 2 * π := by
      have h2 : t₀ - α < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ htwo_pi).mp hm_lt
      dsimp [t]; push_cast; linarith
    have hsq : d ^ 2 < dist (circlePoint α) (circlePoint t) ^ 2 := by
      rw [ht_eq]; exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hd0, abs_of_nonneg dist_nonneg])
    rw [dist_circlePoint_sq, show α - t = -(t - α) by ring, Real.cos_neg] at hsq
    have hcos : Real.cos (t - α) < 1 - d ^ 2 / 2 := by linarith
    obtain ⟨hu_lo, hu_hi⟩ := (cos_lt_one_sub_sq_div_two_iff hd0 hd2 hu0 hu2).mp hcos
    exact ⟨t, ⟨by linarith, by linarith⟩, ht_eq⟩
  · subst htb
    refine ⟨circlePoint_mem_unitCircle t, ?_⟩
    have hu0 : 0 ≤ t - α := by linarith [Real.pi_pos]
    have hu2 : t - α < 2 * π := by linarith [Real.pi_pos]
    have hcos : Real.cos (t - α) < 1 - d ^ 2 / 2 :=
      (cos_lt_one_sub_sq_div_two_iff hd0 hd2 hu0 hu2).mpr ⟨by linarith, by linarith⟩
    have hsq : d ^ 2 < dist (circlePoint α) (circlePoint t) ^ 2 := by
      rw [dist_circlePoint_sq, show α - t = -(t - α) by ring, Real.cos_neg]; linarith
    have habs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg hd0, abs_of_nonneg dist_nonneg] at habs

/-- Exact open-arc formula $\{(\cos \alpha, \sin \alpha)\}^{\mathrm{ap}} =
C_{\alpha + 2\pi/3,\, \alpha + 4\pi/3}$. -/
theorem antipodalArc_circlePoint (α : ℝ) :
    antipodalArc (circlePoint α) = openCircleArc (α + 2 * π / 3) (α + 4 * π / 3) := by
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h2 : √3 < 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hval : (1 : ℝ) - (√3) ^ 2 / 2 = -1 / 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [← antipodalArcDist_sqrt_three, antipodalArcDist_circlePoint h0 h2 α, hval,
    arccos_neg_half]
  congr 1
  ring

/-- The common antipodal arc $X^{\cap} = \bigcap_{a \in X} \{a\}^{\mathrm{ap}}$. -/
noncomputable def antipodalInter (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ a ∈ X, antipodalArc a

/-- Definitional formula for `antipodalInter`. -/
theorem antipodalInter_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalInter X = ⋂ a ∈ X, antipodalArc a := by rfl

/-- Membership characterization for `antipodalInter`. -/
@[simp, grind =]
theorem mem_antipodalInter_iff {X : Set (EuclideanSpace ℝ (Fin 2))}
    {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ antipodalInter X ↔ ∀ a ∈ X, b ∈ antipodalArc a := by
  simp [antipodalInter_def]

/-- When $X$ is nonempty, $X^{\cap} \subseteq C$. -/
theorem antipodalInter_subset_unitCircle {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Nonempty) :
    antipodalInter X ⊆ unitCircle := by
  obtain ⟨a, ha⟩ := hX
  intro b hb
  exact ((mem_antipodalInter_iff.mp hb) a ha).1

/-- Any $a \in X$ and $b \in X^{\cap}$ satisfy $|ab| > \sqrt{3}$. -/
theorem dist_gt_sqrt_three_of_mem_antipodalInter {X : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ X) (hb : b ∈ antipodalInter X) :
    √3 < dist a b :=
  ((mem_antipodalInter_iff.mp hb) a ha).2

/-- The union of antipodal arcs $X^{\cup} = \bigcup_{a \in X} \{a\}^{\mathrm{ap}}$. -/
noncomputable def antipodalUnion (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ a ∈ X, antipodalArc a

/-- Definitional formula for `antipodalUnion`. -/
theorem antipodalUnion_def (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnion X = ⋃ a ∈ X, antipodalArc a := by rfl

/-- Membership characterization for `antipodalUnion`. -/
@[simp, grind =]
theorem mem_antipodalUnion_iff {X : Set (EuclideanSpace ℝ (Fin 2))}
    {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ antipodalUnion X ↔ ∃ a ∈ X, b ∈ antipodalArc a := by
  simp only [antipodalUnion_def, mem_iUnion, exists_prop]

/-- Every point of `antipodalUnion X` lies on `unitCircle`. -/
theorem antipodalUnion_subset_unitCircle (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnion X ⊆ unitCircle := by
  rintro b hb
  obtain ⟨a, _, hba⟩ := mem_antipodalUnion_iff.mp hb
  exact hba.1

/-- The $d$-perturbed antipodal union $X^{\cup,d} = \bigcup_{a \in X} \{a\}^{\mathrm{ap},d}$. -/
def antipodalUnionDist (d : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ a ∈ X, antipodalArcDist d a

/-- Definitional formula for `antipodalUnionDist`. -/
theorem antipodalUnionDist_def (d : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnionDist d X = ⋃ a ∈ X, antipodalArcDist d a := by rfl

/-- Membership characterization for `antipodalUnionDist`. -/
@[simp, grind =]
theorem mem_antipodalUnionDist_iff {d : ℝ} {X : Set (EuclideanSpace ℝ (Fin 2))}
    {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ antipodalUnionDist d X ↔ ∃ a ∈ X, b ∈ antipodalArcDist d a := by
  simp only [antipodalUnionDist_def, mem_iUnion, exists_prop]

/-- Every point of `antipodalUnionDist d X` lies on `unitCircle`. -/
theorem antipodalUnionDist_subset_unitCircle (d : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnionDist d X ⊆ unitCircle := by
  rintro b hb
  obtain ⟨a, _, hba⟩ := mem_antipodalUnionDist_iff.mp hb
  exact hba.1

/-- At $d = \sqrt{3}$, `antipodalUnionDist √3 X` equals `antipodalUnion X`. -/
@[simp]
theorem antipodalUnionDist_sqrt_three (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnionDist √3 X = antipodalUnion X := by
  simp [antipodalUnionDist_def, antipodalUnion_def]

/-- Inclusion $X^{\cap} \subseteq X^{\cup}$ when $X$ is nonempty. -/
theorem antipodalInter_subset_antipodalUnion {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : X.Nonempty) :
    antipodalInter X ⊆ antipodalUnion X := by
  obtain ⟨a, ha⟩ := hX
  intro b hb
  exact mem_antipodalUnion_iff.mpr ⟨a, ha, mem_antipodalInter_iff.mp hb a ha⟩

/-- Inclusion $X^{\cup} \subseteq X^{\cup,d}$ when $d \le \sqrt{3}$. -/
theorem antipodalUnion_subset_antipodalUnionDist {d : ℝ} (hd : d ≤ √3)
    (X : Set (EuclideanSpace ℝ (Fin 2))) :
    antipodalUnion X ⊆ antipodalUnionDist d X := by
  intro b hb
  obtain ⟨a, ha, hba⟩ := mem_antipodalUnion_iff.mp hb
  exact mem_antipodalUnionDist_iff.mpr ⟨a, ha, antipodalArcDist_anti hd a hba⟩

/-- Witness membership: $a \in X \wedge b \in C \wedge |ab| > d \implies b \in X^{\cup,d}$. -/
theorem mem_antipodalUnionDist_of_dist_gt {d : ℝ} {X : Set (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ X) (hb : b ∈ unitCircle) (hdist : d < dist a b) :
    b ∈ antipodalUnionDist d X :=
  mem_antipodalUnionDist_iff.mpr ⟨a, ha, hb, hdist⟩

/-! ### Subarcs $C_i$, $C_I$, and the antipodal index-interval identities -/

/-- The $i$-th equal subarc $C_i = C_{(i-1)\gamma(k),\, i\gamma(k)}$ where
$\gamma(k) = \pi/(6k)$. -/
noncomputable def subArc (k i : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  openCircleArc (((i - 1 : ℕ) : ℝ) * subArcStep k) ((i : ℝ) * subArcStep k)

/-- Definitional formula for `subArc`. -/
theorem subArc_def (k i : ℕ) :
    subArc k i = openCircleArc (((i - 1 : ℕ) : ℝ) * subArcStep k) ((i : ℝ) * subArcStep k) := by
  rfl

/-- Every subarc $C_i$ is a subset of `unitCircle`. -/
theorem subArc_subset_unitCircle (k i : ℕ) : subArc k i ⊆ unitCircle :=
  openCircleArc_subset_unitCircle _ _

/-- Union $C_I = \bigcup_{i \in I} C_i$ of subarcs indexed by $I \subseteq \mathbb{N}$. -/
noncomputable def subArcSet (k : ℕ) (I : Finset ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i ∈ I, subArc k i

/-- Definitional formula for `subArcSet`. -/
theorem subArcSet_def (k : ℕ) (I : Finset ℕ) :
    subArcSet k I = ⋃ i ∈ I, subArc k i := by rfl

/-- Membership characterization for `subArcSet`. -/
@[simp, grind =]
theorem mem_subArcSet_iff {k : ℕ} {I : Finset ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ subArcSet k I ↔ ∃ i ∈ I, p ∈ subArc k i := by
  simp only [subArcSet_def, mem_iUnion, exists_prop]

/-- Every subarc union $C_I$ is a subset of `unitCircle`. -/
theorem subArcSet_subset_unitCircle (k : ℕ) (I : Finset ℕ) :
    subArcSet k I ⊆ unitCircle := by
  rintro p hp
  obtain ⟨i, _, hpi⟩ := mem_subArcSet_iff.mp hp
  exact subArc_subset_unitCircle k i hpi

/-- Box approximation distributes over $C_I = \bigcup_{i \in I} C_i$. -/
theorem boxApprox_subArcSet (n k : ℕ) (I : Finset ℕ) :
    boxApprox n (subArcSet k I) = ⋃ i ∈ I, boxApprox n (subArc k i) := by
  ext B
  simp only [subArcSet_def, mem_boxApprox_iff, mem_iUnion, inter_iUnion, nonempty_iUnion,
    exists_prop]
  exact ⟨fun ⟨hB, i, hi, hp⟩ ↦ ⟨i, hi, hB, hp⟩, fun ⟨i, hi, hB, hp⟩ ↦ ⟨hB, i, hi, hp⟩⟩

/-- Box approximation of $C_{[a, b]_{\mathbb{Z}}}$ equals `arcBoxes n ((a - 1)γ) (bγ)` for $n > 0$,
$1 \le a$, and $a - 1 \le b$. -/
theorem boxApprox_subArcSet_eq_arcBoxes_Icc {n : ℕ} (hn : 0 < n) (k : ℕ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    boxApprox n (subArcSet k (Finset.Icc a b)) =
      (arcBoxes n (((a - 1 : ℕ) : ℝ) * subArcStep k) ((b : ℝ) * subArcStep k) :
        Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  ext B
  simp only [boxApprox_subArcSet, mem_iUnion, exists_prop, subArc_def, ← coe_arcBoxes hn,
    Finset.mem_coe]
  rw [← Finset.mem_biUnion, biUnion_Icc_arcBoxes_subArcStep hn ha hab]

private theorem subArc_endpoints_lt {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    ((i - 1 : ℕ) : ℝ) * subArcStep k < (i : ℝ) * subArcStep k := by
  have hγ : 0 < subArcStep k := subArcStep_pos hk
  rw [Nat.cast_sub hi, Nat.cast_one]
  nlinarith

private theorem circlePoint_mem_subArc {k i : ℕ} {t : ℝ}
    (ht1 : ((i - 1 : ℕ) : ℝ) * subArcStep k < t) (ht2 : t < (i : ℝ) * subArcStep k) :
    circlePoint t ∈ subArc k i := by
  rw [subArc_def, openCircleArc_def]
  exact ⟨t, ⟨ht1, ht2⟩, rfl⟩

private theorem eq_of_circlePoint_eq_of_abs_sub_lt_two_pi {s t : ℝ}
    (hpt : circlePoint s = circlePoint t) (hdiff : |s - t| < 2 * π) : s = t := by
  obtain ⟨m, hm⟩ := circlePoint_eq_iff.mp hpt
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm_neg | hm_pos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
      rw [hm, show t + 2 * π * (m : ℝ) - t = 2 * π * (m : ℝ) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hdiff
      nlinarith [abs_of_neg (by linarith : (m : ℝ) < 0), Real.pi_pos]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
      rw [hm, show t + 2 * π * (m : ℝ) - t = 2 * π * (m : ℝ) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hdiff
      nlinarith [abs_of_pos (by linarith : (0 : ℝ) < m), Real.pi_pos]
  subst hm0
  simpa using hm

/-- Exact closed-arc formula for $C_i^{\cap}$ when $1 \le k$ and $i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem antipodalInter_subArc_eq_Icc {k i : ℕ} (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 (3 * k)) :
    antipodalInter (subArc k i) =
      circlePoint '' Set.Icc ((4 * k + i : ℝ) * subArcStep k)
        ((8 * k + i - 1 : ℝ) * subArcStep k) := by
  rw [Finset.mem_Icc] at hi
  set γ := subArcStep k
  have hγ : 0 < γ := subArcStep_pos hk
  set α₀ : ℝ := ((i - 1 : ℕ) : ℝ) * γ
  set β₀ : ℝ := (i : ℝ) * γ
  have hα₀_eq : α₀ = ((i : ℝ) - 1) * γ := by
    dsimp [α₀]; rw [Nat.cast_sub hi.1, Nat.cast_one]
  have hα₀_lt_β₀ : α₀ < β₀ := subArc_endpoints_lt hk hi.1
  have hβ₀_sub_α₀ : β₀ - α₀ = γ := by dsimp [β₀]; rw [hα₀_eq]; ring
  have hγ_le_pi_div_six : γ ≤ π / 6 := by
    have h1 := natCast_mul_subArcStep hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [show (k : ℝ) * γ = π / 6 from h1]
  have h4k : 2 * π / 3 = (4 * (k : ℝ)) * γ := by
    have h := four_mul_subArcStep hk; push_cast at h; exact h.symm
  have h8k : 4 * π / 3 = (8 * (k : ℝ)) * γ := by
    have h := eight_mul_subArcStep hk; push_cast at h; exact h.symm
  have hα₀_def : ((i - 1 : ℕ) : ℝ) * subArcStep k = α₀ := rfl
  have hβ₀_def : (i : ℝ) * subArcStep k = β₀ := rfl
  rw [show (4 * (k : ℝ) + (i : ℝ)) * γ = β₀ + 2 * π / 3 by rw [h4k]; dsimp [β₀]; ring,
    show (8 * (k : ℝ) + (i : ℝ) - 1) * γ = α₀ + 4 * π / 3 by rw [h8k, hα₀_eq]; ring]
  ext p
  rw [mem_antipodalInter_iff, mem_image]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · set αm : ℝ := (α₀ + β₀) / 2
    have hp_m := hp (circlePoint αm)
      (circlePoint_mem_subArc (by rw [hα₀_def]; dsimp [αm]; linarith)
        (by rw [hβ₀_def]; dsimp [αm]; linarith))
    rw [antipodalArc_circlePoint, openCircleArc_def, mem_image] at hp_m
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩ := hp_m
    dsimp [αm] at ht_lo ht_hi
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra! ht_lt
      set α : ℝ := ((t - 2 * π / 3) + β₀) / 2
      have hα_gt : α₀ < α := by dsimp [α] at ht_lo ⊢; linarith
      have hα_lt : α < β₀ := by dsimp [α]; linarith
      have hp_α := hp (circlePoint α)
        (circlePoint_mem_subArc (by rw [hα₀_def]; exact hα_gt) (by rw [hβ₀_def]; exact hα_lt))
      rw [antipodalArc_circlePoint, openCircleArc_def, mem_image] at hp_α
      obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_eq⟩ := hp_α
      have hdiff : |s - t| < 2 * π :=
        abs_sub_lt_iff.mpr ⟨by linarith [hβ₀_sub_α₀, hγ_le_pi_div_six, Real.pi_pos],
          by linarith [hβ₀_sub_α₀, hγ_le_pi_div_six, Real.pi_pos]⟩
      have hst := eq_of_circlePoint_eq_of_abs_sub_lt_two_pi hs_eq hdiff
      dsimp [α] at hs_lo; linarith
    · by_contra! ht_gt
      set α : ℝ := (α₀ + (t - 4 * π / 3)) / 2
      have hα_gt : α₀ < α := by dsimp [α]; linarith
      have hα_lt : α < β₀ := by dsimp [α] at ht_hi ⊢; linarith
      have hp_α := hp (circlePoint α)
        (circlePoint_mem_subArc (by rw [hα₀_def]; exact hα_gt) (by rw [hβ₀_def]; exact hα_lt))
      rw [antipodalArc_circlePoint, openCircleArc_def, mem_image] at hp_α
      obtain ⟨s, ⟨hs_lo, hs_hi⟩, hs_eq⟩ := hp_α
      have hdiff : |s - t| < 2 * π :=
        abs_sub_lt_iff.mpr ⟨by linarith [hβ₀_sub_α₀, hγ_le_pi_div_six, Real.pi_pos],
          by linarith [hβ₀_sub_α₀, hγ_le_pi_div_six, Real.pi_pos]⟩
      have hst := eq_of_circlePoint_eq_of_abs_sub_lt_two_pi hs_eq hdiff
      dsimp [α] at hs_hi; linarith
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ a ha
    rw [subArc_def, openCircleArc_def, mem_image] at ha
    obtain ⟨α, ⟨hα1, hα2⟩, rfl⟩ := ha
    rw [antipodalArc_circlePoint, openCircleArc_def, mem_image]
    exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

/-- First half of equation `\eqref{pruAsjedn}`: $C_i^{\cap}(n) = C_{L(i,k)}(n)$ for $n > 0$,
$1 \le k$, and $i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem boxApprox_antipodalInter_subArc {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    boxApprox n (antipodalInter (subArc k i)) = boxApprox n (subArcSet k (idxL i k)) := by
  have hi' := Finset.mem_Icc.mp hi
  set γ := subArcStep k
  have hγ : 0 < γ := subArcStep_pos hk
  set A : ℝ := (4 * (k : ℝ) + (i : ℝ)) * γ
  set B : ℝ := (8 * (k : ℝ) + (i : ℝ) - 1) * γ
  have hAB : A < B := by
    dsimp [A, B]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hcl : circlePoint '' Set.Icc A B = closure (openCircleArc A B) := by
    refine Subset.antisymm ?_ ?_
    · rw [← closure_Ioo hAB.ne, openCircleArc_def]
      exact image_closure_subset_closure_image continuous_circlePoint
    · refine closure_minimal ?_ ((isCompact_Icc.image continuous_circlePoint).isClosed)
      rw [openCircleArc_def]
      exact image_mono Ioo_subset_Icc_self
  rw [antipodalInter_subArc_eq_Icc hk hi, hcl, boxApprox_closure_eq, ← coe_arcBoxes hn,
    idxL_def, boxApprox_subArcSet_eq_arcBoxes_Icc hn k (by omega) (by omega)]
  have ha_eq : (((4 * k + i + 1 - 1 : ℕ) : ℝ) * γ) = A := by
    have : 4 * k + i + 1 - 1 = 4 * k + i := by omega
    rw [this]; dsimp [A]; push_cast; ring
  have hb_eq : (((8 * k + i - 1 : ℕ) : ℝ) * γ) = B := by
    rw [Nat.cast_sub (by omega : 1 ≤ 8 * k + i), Nat.cast_one]
    dsimp [B]; push_cast; ring
  rw [ha_eq, hb_eq]

private theorem iUnion_Ioo_openCircleArc_add {α₀ β₀ c₁ c₂ : ℝ} (hαβ : α₀ < β₀) (hc : c₁ < c₂) :
    (⋃ α ∈ Ioo α₀ β₀, openCircleArc (α + c₁) (α + c₂)) =
      openCircleArc (α₀ + c₁) (β₀ + c₂) := by
  ext p
  simp only [mem_iUnion, mem_Ioo, openCircleArc_def, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, ⟨hα1, hα2⟩, t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    set lo := max α₀ (t - c₂)
    set hi := min β₀ (t - c₁)
    have hlohi : lo < hi := by
      dsimp [lo, hi]
      exact max_lt (lt_min hαβ (by linarith)) (lt_min (by linarith) (by linarith))
    set α := (lo + hi) / 2
    have hα_lo : lo < α := by dsimp [α]; linarith
    have hα_hi : α < hi := by dsimp [α]; linarith
    refine ⟨α, ⟨lt_of_le_of_lt (le_max_left _ _) hα_lo,
      lt_of_lt_of_le hα_hi (min_le_left _ _)⟩, t, ⟨?_, ?_⟩, rfl⟩
    · have : α < t - c₁ := lt_of_lt_of_le hα_hi (min_le_right _ _)
      linarith
    · have : t - c₂ < α := lt_of_le_of_lt (le_max_right _ _) hα_lo
      linarith

/-- Exact open-arc formula for $C_i^{\cup,d}$ when $0 \le d < 2$, $1 \le k$, and $1 \le i$. -/
theorem antipodalUnionDist_subArc_eq_openCircleArc {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d < 2)
    {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    antipodalUnionDist d (subArc k i) =
      openCircleArc (((i - 1 : ℕ) : ℝ) * subArcStep k + Real.arccos (1 - d ^ 2 / 2))
        ((i : ℝ) * subArcStep k + (2 * π - Real.arccos (1 - d ^ 2 / 2))) := by
  have hd_sq : d ^ 2 < 4 := by nlinarith
  set α₀ : ℝ := ((i - 1 : ℕ) : ℝ) * subArcStep k
  set β₀ : ℝ := (i : ℝ) * subArcStep k
  set δ := Real.arccos (1 - d ^ 2 / 2)
  have hδ_lt_pi : δ < π := Real.arccos_lt_pi.mpr (by linarith)
  have hunion : antipodalUnionDist d (subArc k i) =
      ⋃ α ∈ Ioo α₀ β₀, openCircleArc (α + δ) (α + (2 * π - δ)) := by
    ext p
    simp only [antipodalUnionDist_def, subArc_def, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hα_mem, hp_mem⟩
      rw [openCircleArc_def, mem_image] at hα_mem
      obtain ⟨α, hα, rfl⟩ := hα_mem
      rw [antipodalArcDist_circlePoint hd0 hd2] at hp_mem
      exact ⟨α, hα, hp_mem⟩
    · rintro ⟨α, hα, hp_mem⟩
      refine ⟨circlePoint α, ?_, ?_⟩
      · rw [openCircleArc_def, mem_image]; exact ⟨α, hα, rfl⟩
      · rw [antipodalArcDist_circlePoint hd0 hd2]; exact hp_mem
  rw [hunion, iUnion_Ioo_openCircleArc_add (subArc_endpoints_lt hk hi) (by linarith)]

/-- Exact open-arc formula for $C_i^{\cup}$ when $1 \le k$ and $i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem antipodalUnion_subArc_eq_openCircleArc {k i : ℕ} (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    antipodalUnion (subArc k i) =
      openCircleArc (((4 * k + i - 1 : ℕ) : ℝ) * subArcStep k)
        (((8 * k + i : ℕ) : ℝ) * subArcStep k) := by
  rw [Finset.mem_Icc] at hi
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h2 : √3 < 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hval : (1 : ℝ) - (√3) ^ 2 / 2 = -1 / 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have h4k : 2 * π / 3 = (4 * (k : ℝ)) * subArcStep k := by
    have h := four_mul_subArcStep hk; push_cast at h; exact h.symm
  have h8k : 4 * π / 3 = (8 * (k : ℝ)) * subArcStep k := by
    have h := eight_mul_subArcStep hk; push_cast at h; exact h.symm
  rw [← antipodalUnionDist_sqrt_three, antipodalUnionDist_subArc_eq_openCircleArc h0 h2 hk hi.1,
    hval, arccos_neg_half]
  congr 1
  · rw [Nat.cast_sub (by omega : 1 ≤ 4 * k + i), Nat.cast_one,
      Nat.cast_sub hi.1, Nat.cast_one, h4k]
    push_cast; ring
  · rw [show 2 * π - 2 * π / 3 = 4 * π / 3 by ring, h8k]; push_cast; ring

/-- Second half of equation `\eqref{pruAsjedn}`: $C_i^{\cup}(n) = C_{L'(i,k)}(n)$ for $n > 0$,
$1 \le k$, and $i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem boxApprox_antipodalUnion_subArc {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    boxApprox n (antipodalUnion (subArc k i)) = boxApprox n (subArcSet k (idxL' i k)) := by
  rw [antipodalUnion_subArc_eq_openCircleArc hk hi, ← coe_arcBoxes hn, idxL'_def,
    boxApprox_subArcSet_eq_arcBoxes_Icc hn k (by omega) (by omega)]

/-! ### Perturbed antipodal union $C_i^{\cup,d}$ and uniform $O(1)$ difference bound -/

/-- Angular perturbation bound $2\pi/3 - \arccos(1 - d^2/2) \le 4(\sqrt{3} - d)$ for
$1 \le d \le \sqrt{3}$. -/
theorem two_pi_div_three_sub_arccos_le {d : ℝ} (hd1 : 1 ≤ d) (hd3 : d ≤ √3) :
    2 * π / 3 - Real.arccos (1 - d ^ 2 / 2) ≤ 4 * (√3 - d) := by
  have hd_sq_lo : 1 ≤ d ^ 2 := by nlinarith
  have hd_sq_hi : d ^ 2 ≤ 3 := by
    have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  set δ := Real.arccos (1 - d ^ 2 / 2)
  have hδ_le : δ ≤ 2 * π / 3 := by
    rw [← arccos_neg_half]
    exact Real.arccos_le_arccos (by linarith)
  have hδ_ge : π / 3 ≤ δ := by
    have hhalf : Real.arccos (1 / 2 : ℝ) = π / 3 := by
      refine Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_
      exact Real.cos_pi_div_three.symm
    rw [← hhalf]
    exact Real.arccos_le_arccos (by linarith)
  have hsin1 : √3 / 2 ≤ Real.sin ((2 * π / 3 + δ) / 2) := by
    have h1 : π / 3 ≤ π - (2 * π / 3 + δ) / 2 := by linarith
    have h2 : π - (2 * π / 3 + δ) / 2 ≤ π / 2 := by linarith
    have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 3) h2 h1
    rwa [Real.sin_pi_sub, Real.sin_pi_div_three] at hle
  have hsin2 : (2 * π / 3 - δ) / π ≤ Real.sin ((2 * π / 3 - δ) / 2) := by
    have h := Real.mul_le_sin (by linarith : 0 ≤ (2 * π / 3 - δ) / 2)
      (by linarith [Real.pi_pos] : (2 * π / 3 - δ) / 2 ≤ π / 2)
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have heq : 2 / π * ((2 * π / 3 - δ) / 2) = (2 * π / 3 - δ) / π := by field_simp [hpi]
    rwa [heq] at h
  have hcos_id : Real.cos δ - Real.cos (2 * π / 3) =
      2 * Real.sin ((2 * π / 3 + δ) / 2) * Real.sin ((2 * π / 3 - δ) / 2) := by
    have h := Real.cos_sub_cos (2 * π / 3) δ
    linarith
  have hcos_val : Real.cos δ - Real.cos (2 * π / 3) = (3 - d ^ 2) / 2 := by
    have hcos_δ : Real.cos δ = 1 - d ^ 2 / 2 := Real.cos_arccos (by linarith) (by linarith)
    have hcos_two_thirds : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [hcos_δ, hcos_two_thirds]; ring
  have hprod_ge : √3 * ((2 * π / 3 - δ) / π) ≤ (3 - d ^ 2) / 2 := by
    have hsin1_nn : 0 ≤ Real.sin ((2 * π / 3 + δ) / 2) := by linarith [Real.sqrt_nonneg 3]
    have hsin2_nn : 0 ≤ (2 * π / 3 - δ) / π := div_nonneg (by linarith) Real.pi_pos.le
    nlinarith
  have h3_sub : (3 - d ^ 2) / 2 ≤ √3 * (√3 - d) := by
    have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv_le : (2 * π / 3 - δ) / π ≤ √3 - d := by
    nlinarith
  have hpi_le : 2 * π / 3 - δ ≤ (√3 - d) * π := (div_le_iff₀ Real.pi_pos).mp hdiv_le
  nlinarith [Real.pi_le_four]

/-- Open-arc cover of the boundary difference $C_i^{\cup,d} \setminus C_i^{\cup}$ for $n > 0$,
$0 \le d \le \sqrt{3}$, $1 \le k$, and $i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem antipodalUnionDist_subArc_sdiff_subset {d : ℝ} (hd0 : 0 ≤ d) (hd3 : d ≤ √3)
    {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hi : i ∈ Finset.Icc 1 (3 * k)) :
    antipodalUnionDist d (subArc k i) \ antipodalUnion (subArc k i) ⊆
      openCircleArc (((i - 1 : ℕ) : ℝ) * subArcStep k + Real.arccos (1 - d ^ 2 / 2))
        (((i - 1 : ℕ) : ℝ) * subArcStep k + 2 * π / 3 + 1 / (n : ℝ)) ∪
      openCircleArc ((i : ℝ) * subArcStep k + 4 * π / 3 - 1 / (n : ℝ))
        ((i : ℝ) * subArcStep k + (2 * π - Real.arccos (1 - d ^ 2 / 2))) := by
  have hi' := Finset.mem_Icc.mp hi
  have hsqrt3_lt_two : √3 < 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : 0 < 1 / (n : ℝ) := div_pos one_pos hnR
  set γ := subArcStep k
  set α₀ : ℝ := ((i - 1 : ℕ) : ℝ) * γ
  set β₀ : ℝ := (i : ℝ) * γ
  have h4k : 2 * π / 3 = (4 * (k : ℝ)) * γ := by
    have h := four_mul_subArcStep hk; push_cast at h; exact h.symm
  have h8k : 4 * π / 3 = (8 * (k : ℝ)) * γ := by
    have h := eight_mul_subArcStep hk; push_cast at h; exact h.symm
  have hunion_eq : antipodalUnion (subArc k i) =
      openCircleArc (α₀ + 2 * π / 3) (β₀ + 4 * π / 3) := by
    rw [antipodalUnion_subArc_eq_openCircleArc hk hi]
    congr 1
    · dsimp [α₀]
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * k + i), Nat.cast_one,
        Nat.cast_sub hi'.1, Nat.cast_one, h4k]
      push_cast; ring
    · rw [h8k]; dsimp [β₀]; push_cast; ring
  rw [antipodalUnionDist_subArc_eq_openCircleArc hd0 (hd3.trans_lt hsqrt3_lt_two) hk hi'.1,
    hunion_eq]
  rintro p ⟨hp_dist, hp_not⟩
  rw [openCircleArc_def, mem_image] at hp_dist
  obtain ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩ := hp_dist
  rcases le_or_gt t (α₀ + 2 * π / 3) with hle | hgt
  · refine Or.inl ?_
    rw [openCircleArc_def, mem_image]
    exact ⟨t, ⟨ht_lo, by linarith⟩, rfl⟩
  · have hge : β₀ + 4 * π / 3 ≤ t := by
      by_contra! hlt
      apply hp_not
      rw [openCircleArc_def, mem_image]
      exact ⟨t, ⟨hgt, hlt⟩, rfl⟩
    refine Or.inr ?_
    rw [openCircleArc_def, mem_image]
    exact ⟨t, ⟨by linarith, ht_hi⟩, rfl⟩

/-- Finite set of circle boxes in `circleBoxes n` whose interiors intersect $X$. -/
noncomputable def circleApproxBoxes (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact (circleBoxes n).filter fun B ↦ (interior B ∩ X).Nonempty

/-- Definitional formula for `circleApproxBoxes`. -/
theorem circleApproxBoxes_def (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    circleApproxBoxes n X =
      by classical exact (circleBoxes n).filter fun B ↦ (interior B ∩ X).Nonempty := by
  rfl

/-- Coercion of `circleApproxBoxes n X` equals `boxApprox n X` for $n > 0$ and
$X \subseteq C$. -/
@[simp]
theorem coe_circleApproxBoxes {n : ℕ} (hn : 0 < n) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : X ⊆ unitCircle) :
    (circleApproxBoxes n X : Set (Set (EuclideanSpace ℝ (Fin 2)))) = boxApprox n X := by
  classical
  ext B
  simp only [circleApproxBoxes_def, Finset.mem_coe, Finset.mem_filter, mem_circleBoxes_iff hn,
    mem_boxApprox_iff]
  exact ⟨fun ⟨⟨hB, _⟩, hBX⟩ ↦ ⟨hB, hBX⟩,
    fun ⟨hB, hBX⟩ ↦ ⟨⟨hB, hBX.mono (inter_subset_inter_right _ hX)⟩, hBX⟩⟩

/-- Membership characterization for `circleApproxBoxes n X` when $n > 0$ and $X \subseteq C$. -/
theorem mem_circleApproxBoxes_iff {n : ℕ} (hn : 0 < n) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : X ⊆ unitCircle) {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ circleApproxBoxes n X ↔ B ∈ boxApprox n X := by
  rw [← Finset.mem_coe, coe_circleApproxBoxes hn hX]

/-- On an open circular arc, `circleApproxBoxes n` agrees with `arcBoxes n` for $n > 0$. -/
@[simp]
theorem circleApproxBoxes_openCircleArc {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    circleApproxBoxes n (openCircleArc α β) = arcBoxes n α β := by
  apply Finset.coe_inj.mp
  rw [coe_circleApproxBoxes hn (openCircleArc_subset_unitCircle α β), coe_arcBoxes hn]

/-- Finite-set version of the first half of `\eqref{pruAsjedn}`:
`circleApproxBoxes n (subArc k i)ᑉ = circleApproxBoxes n (subArcSet k (idxL i k))`. -/
theorem circleApproxBoxes_antipodalInter_subArc {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    circleApproxBoxes n (antipodalInter (subArc k i)) =
      circleApproxBoxes n (subArcSet k (idxL i k)) := by
  have hi' := Finset.mem_Icc.mp hi
  have hγ : 0 < subArcStep k := subArcStep_pos hk
  have hne : (subArc k i).Nonempty := by
    refine ⟨circlePoint (((i - 1 : ℕ) : ℝ) * subArcStep k + subArcStep k / 2), ?_⟩
    refine circlePoint_mem_subArc (by linarith) ?_
    rw [Nat.cast_sub hi'.1, Nat.cast_one]; nlinarith
  apply Finset.coe_inj.mp
  rw [coe_circleApproxBoxes hn (antipodalInter_subset_unitCircle hne),
    coe_circleApproxBoxes hn (subArcSet_subset_unitCircle k _),
    boxApprox_antipodalInter_subArc hn hk hi]

/-- Finite-set version of the second half of `\eqref{pruAsjedn}`:
`circleApproxBoxes n (subArc k i)ᵁ = circleApproxBoxes n (subArcSet k (idxL' i k))`. -/
theorem circleApproxBoxes_antipodalUnion_subArc {n k i : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    circleApproxBoxes n (antipodalUnion (subArc k i)) =
      circleApproxBoxes n (subArcSet k (idxL' i k)) := by
  apply Finset.coe_inj.mp
  rw [coe_circleApproxBoxes hn (antipodalUnion_subset_unitCircle _),
    coe_circleApproxBoxes hn (subArcSet_subset_unitCircle k _),
    boxApprox_antipodalUnion_subArc hn hk hi]

private theorem sdiff_boxApprox_subset_boxApprox_sdiff (n : ℕ)
    (U V : Set (EuclideanSpace ℝ (Fin 2))) :
    boxApprox n U \ boxApprox n V ⊆ boxApprox n (U \ V) := by
  rintro B ⟨hBU, hBV⟩
  rw [mem_boxApprox_iff] at hBU hBV ⊢
  obtain ⟨hBg, p, hpB, hpU⟩ := hBU
  refine ⟨hBg, p, hpB, hpU, fun hpV ↦ hBV ⟨hBg, p, hpB, hpV⟩⟩

private theorem card_Icc_floor_ceil_le_twenty_nine (x : ℝ) :
    (Finset.Icc ⌊x - 14⌋ ⌈x + 13⌉).card ≤ 29 := by
  rw [Int.card_Icc]
  have h1 : (x - 14) - 1 < (⌊x - 14⌋ : ℝ) := by linarith [Int.lt_floor_add_one (x - 14)]
  have h2 : (⌈x + 13⌉ : ℝ) < (x + 13) + 1 := Int.ceil_lt_add_one (x + 13)
  have hle : ⌈x + 13⌉ + 1 - ⌊x - 14⌋ ≤ 29 := by
    have hlt : ((⌈x + 13⌉ + 1 - ⌊x - 14⌋ : ℤ) : ℝ) < ((30 : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat]
      linarith
    have := Int.cast_lt.mp hlt
    omega
  omega

private theorem card_arcBoxes_le_of_sub_le_thirteen_div {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hspan : β - α ≤ 13 / (n : ℝ)) :
    (arcBoxes n α β).card ≤ 841 := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  set I₀ := Finset.Icc ⌊(n : ℝ) * Real.cos α - 14⌋ ⌈(n : ℝ) * Real.cos α + 13⌉
  set J₀ := Finset.Icc ⌊(n : ℝ) * Real.sin α - 14⌋ ⌈(n : ℝ) * Real.sin α + 13⌉
  set S := (I₀ ×ˢ J₀).image (fun p : ℤ × ℤ ↦ gridBox n p.1 p.2)
  have hsub : arcBoxes n α β ⊆ S := by
    intro B hB
    rw [mem_arcBoxes_iff hn0, mem_boxApprox_iff] at hB
    obtain ⟨hBg, p, hpB, hpArc⟩ := hB
    obtain ⟨i, j, rfl⟩ := mem_gridBoxes_iff.mp hBg
    rw [openCircleArc_def, mem_image] at hpArc
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hpArc
    rw [mem_interior_gridBox_iff hn0, circlePoint_apply_zero, circlePoint_apply_one] at hpB
    have hi_lo : (i : ℝ) < (n : ℝ) * Real.cos t := by
      have h := (div_lt_iff₀ hnR).mp hpB.1; linarith
    have hi_hi : (n : ℝ) * Real.cos t < (i : ℝ) + 1 := by
      have h := (lt_div_iff₀ hnR).mp hpB.2.1; linarith
    have hj_lo : (j : ℝ) < (n : ℝ) * Real.sin t := by
      have h := (div_lt_iff₀ hnR).mp hpB.2.2.1; linarith
    have hj_hi : (n : ℝ) * Real.sin t < (j : ℝ) + 1 := by
      have h := (lt_div_iff₀ hnR).mp hpB.2.2.2; linarith
    have hcos_diff : |(n : ℝ) * Real.cos t - (n : ℝ) * Real.cos α| ≤ 13 := by
      rw [← mul_sub, abs_mul, abs_of_pos hnR]
      have h1 : |Real.cos t - Real.cos α| ≤ 13 / (n : ℝ) :=
        (Real.abs_cos_sub_cos_le t α).trans
          (by rw [abs_of_nonneg (sub_nonneg.mpr ht1.le)]; linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hnR.le
      rwa [mul_div_cancel₀ _ hnR.ne'] at h2
    have hsin_diff : |(n : ℝ) * Real.sin t - (n : ℝ) * Real.sin α| ≤ 13 := by
      rw [← mul_sub, abs_mul, abs_of_pos hnR]
      have h1 : |Real.sin t - Real.sin α| ≤ 13 / (n : ℝ) :=
        (Real.abs_sin_sub_sin_le t α).trans
          (by rw [abs_of_nonneg (sub_nonneg.mpr ht1.le)]; linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 hnR.le
      rwa [mul_div_cancel₀ _ hnR.ne'] at h2
    obtain ⟨hcos_lo, hcos_hi⟩ := abs_sub_le_iff.mp hcos_diff
    obtain ⟨hsin_lo, hsin_hi⟩ := abs_sub_le_iff.mp hsin_diff
    have hi_mem : i ∈ I₀ := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have hlt : (⌊(n : ℝ) * Real.cos α - 14⌋ : ℝ) < (i : ℝ) :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith)
        exact (Int.cast_lt.mp hlt).le
      · have hlt : (i : ℝ) < (⌈(n : ℝ) * Real.cos α + 13⌉ : ℝ) :=
          lt_of_lt_of_le (by linarith) (Int.le_ceil _)
        exact (Int.cast_lt.mp hlt).le
    have hj_mem : j ∈ J₀ := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have hlt : (⌊(n : ℝ) * Real.sin α - 14⌋ : ℝ) < (j : ℝ) :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith)
        exact (Int.cast_lt.mp hlt).le
      · have hlt : (j : ℝ) < (⌈(n : ℝ) * Real.sin α + 13⌉ : ℝ) :=
          lt_of_lt_of_le (by linarith) (Int.le_ceil _)
        exact (Int.cast_lt.mp hlt).le
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi_mem, hj_mem⟩, rfl⟩
  calc (arcBoxes n α β).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ (I₀ ×ˢ J₀).card := Finset.card_image_le
    _ = I₀.card * J₀.card := Finset.card_product I₀ J₀
    _ ≤ 29 * 29 := Nat.mul_le_mul (card_Icc_floor_ceil_le_twenty_nine _)
        (card_Icc_floor_ceil_le_twenty_nine _)
    _ = 841 := by norm_num

/-- Uniform $O(1)$ upper bound $|X_{i,n}| \le 1682$ on the box difference between
$C_i^{\cup,d}(n)$ and $C_i^{\cup}(n)$ for $n > 6$, $d = \sqrt{3} - 2\sqrt{2}/n$, $1 \le k$, and
$i \in [1, 3k]_{\mathbb{Z}}$. -/
theorem card_circleApproxBoxes_antipodalUnionDist_sdiff_le {n k i : ℕ} (hn : 6 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    (circleApproxBoxes n (antipodalUnionDist (√3 - 2 * √2 / (n : ℝ)) (subArc k i)) \
      circleApproxBoxes n (antipodalUnion (subArc k i))).card ≤ 1682 := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast (by omega : 7 ≤ n)
  set d : ℝ := √3 - 2 * √2 / (n : ℝ)
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt : √2 < 3 / 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  have hsqrt3_gt : 3 / 2 < √3 := by
    have h32 : (3 / 2 : ℝ) ^ 2 < 3 := by norm_num
    have h := Real.sqrt_lt_sqrt (by positivity) h32
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
  have hd1 : 1 ≤ d := by
    dsimp [d]
    have hstep : 2 * √2 / (n : ℝ) ≤ 3 / 7 := by
      rw [div_le_iff₀ hnR]; nlinarith
    linarith
  have hd0 : 0 ≤ d := by linarith
  have hd3 : d ≤ √3 := by
    dsimp [d]; linarith [div_pos (mul_pos zero_lt_two hsqrt2_pos) hnR]
  set δ := Real.arccos (1 - d ^ 2 / 2)
  have hδ_le : 2 * π / 3 - δ ≤ 8 * √2 / (n : ℝ) := by
    have h := two_pi_div_three_sub_arccos_le hd1 hd3
    have hd_sub : √3 - d = 2 * √2 / (n : ℝ) := by dsimp [d]; ring
    rw [hd_sub] at h
    have h2 : 4 * (2 * √2 / (n : ℝ)) = 8 * √2 / (n : ℝ) := by ring
    exact h.trans_eq h2
  set α₀ : ℝ := ((i - 1 : ℕ) : ℝ) * subArcStep k
  set β₀ : ℝ := (i : ℝ) * subArcStep k
  set A₁ := α₀ + δ
  set B₁ := α₀ + 2 * π / 3 + 1 / (n : ℝ)
  set A₂ := β₀ + 4 * π / 3 - 1 / (n : ℝ)
  set B₂ := β₀ + (2 * π - δ)
  have hspan₁_le : B₁ - A₁ ≤ 13 / (n : ℝ) := by
    have h1 : B₁ - A₁ = (2 * π / 3 - δ) + 1 / (n : ℝ) := by dsimp [A₁, B₁]; ring
    rw [h1]
    have h2 : (8 * √2 + 1) / (n : ℝ) ≤ 13 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith [show 8 * √2 / (n : ℝ) + 1 / (n : ℝ) = (8 * √2 + 1) / (n : ℝ) by ring]
  have hspan₂_le : B₂ - A₂ ≤ 13 / (n : ℝ) := by
    have h1 : B₂ - A₂ = (2 * π / 3 - δ) + 1 / (n : ℝ) := by dsimp [A₂, B₂]; ring
    rw [h1]
    have h2 : (8 * √2 + 1) / (n : ℝ) ≤ 13 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith [show 8 * √2 / (n : ℝ) + 1 / (n : ℝ) = (8 * √2 + 1) / (n : ℝ) by ring]
  have hsub : circleApproxBoxes n (antipodalUnionDist d (subArc k i)) \
      circleApproxBoxes n (antipodalUnion (subArc k i)) ⊆
      arcBoxes n A₁ B₁ ∪ arcBoxes n A₂ B₂ := by
    rw [← Finset.coe_subset, Finset.coe_sdiff, Finset.coe_union,
      coe_circleApproxBoxes hn0 (antipodalUnionDist_subset_unitCircle _ _),
      coe_circleApproxBoxes hn0 (antipodalUnion_subset_unitCircle _),
      coe_arcBoxes hn0, coe_arcBoxes hn0, ← boxApprox_union]
    exact (sdiff_boxApprox_subset_boxApprox_sdiff n _ _).trans
      (boxApprox_mono (antipodalUnionDist_subArc_sdiff_subset hd0 hd3 hn0 hk hi))
  have hcard₁ := card_arcBoxes_le_of_sub_le_thirteen_div hn1 hspan₁_le
  have hcard₂ := card_arcBoxes_le_of_sub_le_thirteen_div hn1 hspan₂_le
  calc (circleApproxBoxes n (antipodalUnionDist d (subArc k i)) \
        circleApproxBoxes n (antipodalUnion (subArc k i))).card
      ≤ (arcBoxes n A₁ B₁ ∪ arcBoxes n A₂ B₂).card := Finset.card_le_card hsub
    _ ≤ (arcBoxes n A₁ B₁).card + (arcBoxes n A₂ B₂).card := Finset.card_union_le _ _
    _ ≤ 841 + 841 := Nat.add_le_add hcard₁ hcard₂
    _ = 1682 := by norm_num

/-- Set-level corollary of `card_circleApproxBoxes_antipodalUnionDist_sdiff_le`: the difference
$C_i^{\cup,d}(n) \setminus C_i^{\cup}(n)$ is covered by a `Finset` of at most $1682$ grid boxes. -/
theorem boxApprox_antipodalUnionDist_sdiff_subset_arcBoxes {n k i : ℕ} (hn : 6 < n) (hk : 1 ≤ k)
    (hi : i ∈ Finset.Icc 1 (3 * k)) :
    ∃ (S : Finset (Set (EuclideanSpace ℝ (Fin 2)))), S.card ≤ 1682 ∧
      boxApprox n (antipodalUnionDist (√3 - 2 * √2 / (n : ℝ)) (subArc k i)) \
        boxApprox n (antipodalUnion (subArc k i)) ⊆
        (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hn0 : 0 < n := by omega
  refine ⟨circleApproxBoxes n (antipodalUnionDist (√3 - 2 * √2 / (n : ℝ)) (subArc k i)) \
      circleApproxBoxes n (antipodalUnion (subArc k i)),
    card_circleApproxBoxes_antipodalUnionDist_sdiff_le hn hk hi, ?_⟩
  rw [Finset.coe_sdiff, coe_circleApproxBoxes hn0 (antipodalUnionDist_subset_unitCircle _ _),
    coe_circleApproxBoxes hn0 (antipodalUnion_subset_unitCircle _)]

end Papers.arxiv_2211_06749
