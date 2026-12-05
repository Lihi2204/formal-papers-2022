module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, "On Lipschitz functions on
   groups equipped with conjugation-invariant norms", arXiv:2204.09373,
   https://arxiv.org/abs/2204.09373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09373.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_09373.Homogenisation

/-!
# Main Theorem: Lipschitz Functions, Partial Quasimorphisms, and Undistorted Elements

Formalization of Theorem  from Jarek Kędra,
*On Lipschitz functions on groups equipped with conjugation-invariant norms* (`arXiv:2204.09373`),
under standard Lean axioms.

## Main declarations

* Theorem  Part 1 (`2023-08-03-lqm-lipschitz.tex:135-138, 542-573`):
  - `refutation_theorem_main_part1_without_map_one`: counterexample showing that `f 1 = 0`
    (or subtracting `f 1`) is necessary for a Lipschitz function to be a partial quasimorphism.
  - `isNormLipschitz_of_isPartialQuasimorphism_bddOn`,
    `isLipschitzOnGroup_of_isPartialQuasimorphism_bddOn`,
    `isPartialQuasimorphism_and_bddOn_of_isLipschitzOnGroup`,
    `theorem_main_part1_iff`, `theorem_main_part1_sub_one_iff`.
* Theorem  Part 2 (`2023-08-03-lqm-lipschitz.tex:138-142, 575-624`):
  - `isUndistorted_of_exists_semiHomogeneous_pqm`: reverse direction (`←`).
  - `mcShaneExtension`, `mcShaneExtension_def`, `mcShaneExtension_zpow`,
    `abs_mcShaneExtension_sub_le`, `antisymmetrise`, `antisymmetrise_def`,
    `antisymmetrise_isAntisymmetric`, `antisymmetrise_isLipschitzOnGroup`,
    `antisymmetrise_mcShaneExtension_zpow`: McShane–Whitney extension and antisymmetrization.
  - `theorem_main_part2_iff`: full characterization of undistorted elements via antisymmetric
    homogeneous partial quasimorphisms bounded on `S`, proved using logarithmic Cesàro
    homogenisation (`logCesaroHomogenisation`).
* `theorem_main_nonvacuity`: joint intended-domain non-vacuity witness on `Multiplicative ℤ`
  with `Group.intSymmetricGenSet`.

## Formalization Notes

* In Theorem  Part 1 (`2023-08-03-lqm-lipschitz.tex:135-138, 560-573`), the
  reverse implication asserts that every Lipschitz function `f : G → ℝ` is a partial
  quasimorphism, omitting the normalization `f 1 = 0` (every partial quasimorphism satisfies
  `f 1 = 0`, whereas nonzero constant functions are Lipschitz; see
  `refutation_theorem_main_part1_without_map_one`). Both the normalized equivalence
  (`theorem_main_part1_iff`) and the unnormalized shifted form (`theorem_main_part1_sub_one_iff`)
  are proved.
* In Theorem  Part 2 (`2023-08-03-lqm-lipschitz.tex:612-624`), the source paper
  invokes Proposition  (whose ultralimit homogenisation fails homogeneity;
  see `Homogenisation.lean`). Here the theorem itself is true and is proved using the
  logarithmic Cesàro homogenisation `logCesaroHomogenisation`.
-/

public section

open Filter Set

namespace Papers.arxiv_2204_09373

/-! ### 1. Theorem  Part 1: Lipschitz Functions and Partial Quasimorphisms -/

section MainTheoremPart1

/-- Counterexample to the literal unnormalized reverse implication of Theorem
Part 1: on `Multiplicative ℤ` with its canonical bi-invariant word metric, the constant function
`1` is Lipschitz yet fails to be a partial quasimorphism relative to `biInvariantNorm`. -/
theorem refutation_theorem_main_part1_without_map_one :
    IsLipschitzOnGroup (fun _ : Multiplicative ℤ ↦ (1 : ℝ)) ∧
      ¬ Group.IsPartialQuasimorphism (biInvariantNorm (G := Multiplicative ℤ))
        (fun _ : Multiplicative ℤ ↦ (1 : ℝ)) := by
  refine ⟨isLipschitzOnGroup_iff.mpr ⟨1, zero_lt_one, fun g h ↦ by simp [dist_nonneg]⟩, ?_⟩
  intro hf
  have h1 := hf.map_one biInvariantNorm_one
  norm_num at h1

variable {G : Type*} [Group G] [MetricSpace G]

private theorem abs_le_of_isPartialQuasimorphismWith_bddOn {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {f : G → ℝ} {D σ : ℝ}
    (hf : Group.IsPartialQuasimorphismWith (biInvariantNorm (G := G)) D f)
    (hσ : ∀ s ∈ S, |f s| ≤ σ) (h : G) :
    |f h| ≤ (σ + D) * biInvariantNorm h := by
  have hD0 : 0 < D := (Group.isPartialQuasimorphismWith_iff.mp hf).1
  have hdef := (Group.isPartialQuasimorphismWith_iff.mp hf).2
  have hf1 : f 1 = 0 := hf.isPartialQuasimorphism.map_one biInvariantNorm_one
  have hlist : ∀ w : List G, (∀ s ∈ w, s ∈ S) → |f w.prod| ≤ (σ + D) * (w.length : ℝ) := by
    intro w
    induction w with
    | nil => intro _; simp [hf1]
    | cons s t ih =>
      intro hw
      have hs : s ∈ S := hw s List.mem_cons_self
      have iht := ih fun a ha ↦ hw a (List.mem_cons_of_mem s ha)
      have hstep : |f (s * t.prod) - f s - f t.prod| ≤ D := by
        calc |f (s * t.prod) - f s - f t.prod|
            ≤ D * min (biInvariantNorm s) (biInvariantNorm t.prod) := hdef s t.prod
          _ ≤ D * biInvariantNorm s := mul_le_mul_of_nonneg_left (min_le_left _ _) hD0.le
          _ ≤ D * 1 := mul_le_mul_of_nonneg_left (hW.norm_le_one_of_mem hs) hD0.le
          _ = D := mul_one D
      have htri : |f (s * t.prod)| ≤ |f (s * t.prod) - f s - f t.prod| + |f s| + |f t.prod| := by
        have h1 := abs_add_le (f (s * t.prod) - f s - f t.prod) (f s + f t.prod)
        have h2 := abs_add_le (f s) (f t.prod)
        rw [show (f (s * t.prod) - f s - f t.prod) + (f s + f t.prod) = f (s * t.prod) by ring]
          at h1
        linarith
      have hfs : |f s| ≤ σ := hσ s hs
      simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hS : Group.IsSymmetricGeneratingSet S :=
    (isBiInvariantWordMetric_iff.mp hW).1.isSymmetricGeneratingSet
  have hsub : h ∈ Submonoid.closure S := by
    have hcl : Submonoid.closure S = (Subgroup.closure S).toSubmonoid := by
      rw [Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
    rw [hcl, hS.closure_eq_top]; trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hsub
  rw [hW.norm_eq_wordLength, Group.wordLength_eq_setWordLength_of_symm hS.inv_eq, ← hlen, ← hw.2]
  exact hlist w hw.1

/-- Theorem  Part 1 (quantitative norm-Lipschitz step): if `f` is a partial
quasimorphism relative to a bi-invariant word metric with generating set `S` and `f` is bounded on
`S`, then `f` is Lipschitz with respect to `biInvariantNorm` (`IsNormLipschitz`). -/
theorem isNormLipschitz_of_isPartialQuasimorphism_bddOn {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {f : G → ℝ}
    (hf : Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f)
    (hbdd : ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ) :
    IsNormLipschitz (biInvariantNorm (G := G)) f := by
  obtain ⟨D, hD0, hdef⟩ := Group.isPartialQuasimorphism_iff.mp hf
  obtain ⟨σ, hσ0, hσ⟩ := hbdd
  exact isNormLipschitz_iff.mpr ⟨σ + D, by linarith,
    abs_le_of_isPartialQuasimorphismWith_bddOn hW
      (Group.isPartialQuasimorphismWith_iff.mpr ⟨hD0, hdef⟩) hσ⟩

/-- Theorem  Part 1 (forward direction): a partial quasimorphism relative to a
bi-invariant word metric that is bounded on the generating set `S` is Lipschitz on `G`. -/
theorem isLipschitzOnGroup_of_isPartialQuasimorphism_bddOn {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {f : G → ℝ}
    (hf : Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f)
    (hbdd : ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ) :
    IsLipschitzOnGroup f := by
  obtain ⟨D, hD0, hdef⟩ := Group.isPartialQuasimorphism_iff.mp hf
  have hD : Group.IsPartialQuasimorphismWith (biInvariantNorm (G := G)) D f :=
    Group.isPartialQuasimorphismWith_iff.mpr ⟨hD0, hdef⟩
  obtain ⟨σ, hσ0, hσ⟩ := hbdd
  rw [isLipschitzOnGroup_iff]
  refine ⟨σ + 2 * D, by linarith, fun g h ↦ ?_⟩
  have hdist : biInvariantNorm (h⁻¹ * g) = dist g h := by
    rw [← hW.isBiInvariantMetric.dist_eq_norm_inv_mul, dist_comm]
  have h1 : |f g - f h - f (h⁻¹ * g)| ≤ D * dist g h := by
    have hmul := hdef h (h⁻¹ * g)
    rw [mul_inv_cancel_left] at hmul
    exact hmul.trans <|
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hD0.le).trans_eq (by rw [hdist])
  have h2 : |f (h⁻¹ * g)| ≤ (σ + D) * dist g h := by
    rw [← hdist]
    exact abs_le_of_isPartialQuasimorphismWith_bddOn hW hD hσ (h⁻¹ * g)
  have htri := abs_add_le (f g - f h - f (h⁻¹ * g)) (f (h⁻¹ * g))
  rw [sub_add_cancel] at htri
  linarith

/-- Theorem  Part 1 (reverse direction, with sharp normalization `f 1 = 0`):
every Lipschitz function `f : G → ℝ` with `f 1 = 0` on a group with a bi-invariant word metric is
a partial quasimorphism bounded on `S`. -/
theorem isPartialQuasimorphism_and_bddOn_of_isLipschitzOnGroup {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) (hf1 : f 1 = 0) :
    Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f ∧
      ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ := by
  refine ⟨hf.isPartialQuasimorphism hW.isBiInvariantMetric hf1, ?_⟩
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  refine ⟨C, hC.le, fun s hs ↦ ?_⟩
  have h1 : |f s| ≤ C * biInvariantNorm s := by
    simpa [hf1, biInvariantNorm_def] using hflip s 1
  exact h1.trans <| (mul_le_mul_of_nonneg_left (hW.norm_le_one_of_mem hs) hC.le).trans_eq
    (mul_one C)

/-- Theorem  Part 1 (normalized equivalence): on a group equipped with a
bi-invariant word metric with generating set `S`, `f` is Lipschitz with `f 1 = 0` if and only if
`f` is a partial quasimorphism relative to `biInvariantNorm` and bounded on `S`. -/
theorem theorem_main_part1_iff {S : Set G} (hW : IsBiInvariantWordMetric G S) (f : G → ℝ) :
    (IsLipschitzOnGroup f ∧ f 1 = 0) ↔
      (Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ) :=
  ⟨fun ⟨hf, hf1⟩ ↦ isPartialQuasimorphism_and_bddOn_of_isLipschitzOnGroup hW hf hf1,
    fun ⟨hf, hbdd⟩ ↦
      ⟨isLipschitzOnGroup_of_isPartialQuasimorphism_bddOn hW hf hbdd,
        hf.map_one biInvariantNorm_one⟩⟩

/-- Theorem  Part 1 (shifted equivalence for arbitrary `f : G → ℝ`): `f` is
Lipschitz if and only if `g ↦ f g - f 1` is a partial quasimorphism bounded on `S`. -/
theorem theorem_main_part1_sub_one_iff {S : Set G} (hW : IsBiInvariantWordMetric G S) (f : G → ℝ) :
    IsLipschitzOnGroup f ↔
      (Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) (fun g ↦ f g - f 1) ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s - f 1| ≤ σ) := by
  have hshift : IsLipschitzOnGroup f ↔ IsLipschitzOnGroup (fun g ↦ f g - f 1) := by
    simp only [isLipschitzOnGroup_iff, sub_sub_sub_cancel_right]
  rw [hshift, ← theorem_main_part1_iff hW (fun g ↦ f g - f 1)]
  simp

end MainTheoremPart1

/-! ### 2. Theorem  Part 2: McShane–Whitney Extension and Undistorted Elements -/

section MainTheoremPart2

variable {G : Type*} [Group G] [MetricSpace G]

/-- Theorem  Part 2 (reverse direction `←`): if there exists a homogeneous partial
quasimorphism `f` bounded on `S` with `f g > 0`, then `g` is undistorted. -/
theorem isUndistorted_of_exists_semiHomogeneous_pqm {S : Set G}
    (hW : IsBiInvariantWordMetric G S) {g : G} {f : G → ℝ}
    (hhom : Group.IsSemiHomogeneous f)
    (hpqm : Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f)
    (hpos : 0 < f g) (hbdd : ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ) :
    IsUndistorted (biInvariantNorm (G := G)) g := by
  obtain ⟨K, hK, hlip⟩ := isNormLipschitz_iff.mp
    (isNormLipschitz_of_isPartialQuasimorphism_bddOn hW hpqm hbdd)
  rw [isUndistorted_iff]
  refine ⟨f g / K, div_pos hpos hK, fun n ↦ ?_⟩
  have hfn : (n : ℝ) * f g ≤ K * biInvariantNorm (g ^ n) := by
    rw [← Group.isSemiHomogeneous_iff.mp hhom g n]
    exact (le_abs_self _).trans (hlip (g ^ n))
  rw [div_mul_eq_mul_div, div_le_iff₀ hK]
  linarith

/-- McShane–Whitney 1-Lipschitz extension of the linear functional `g ^ n ↦ c * n` on the cyclic
subgroup `⟨g⟩` to the whole metric group `G`. -/
noncomputable def mcShaneExtension (g : G) (c : ℝ) (h : G) : ℝ :=
  ⨅ n : ℤ, (c * (n : ℝ) + dist h (g ^ n))

/-- Definitional unfolding of `mcShaneExtension`. -/
theorem mcShaneExtension_def (g : G) (c : ℝ) (h : G) :
    mcShaneExtension g c h = ⨅ n : ℤ, (c * (n : ℝ) + dist h (g ^ n)) := by rfl

private theorem mul_abs_zpow_le_norm (hbi : IsBiInvariantMetric G) {g : G} {c : ℝ}
    (hdist : ∀ n : ℕ, c * (n : ℝ) ≤ biInvariantNorm (g ^ n)) (k : ℤ) :
    c * |(k : ℝ)| ≤ biInvariantNorm (g ^ k) := by
  cases k with
  | ofNat n =>
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hdist n
  | negSucc n =>
    have hcast : |(Int.negSucc n : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    rw [hcast, zpow_negSucc, hbi.norm_inv]
    exact hdist (n + 1)

private theorem mcShaneExtension_bddBelow (hbi : IsBiInvariantMetric G) {g : G} {c : ℝ}
    (hc : 0 ≤ c) (hdist : ∀ n : ℕ, c * (n : ℝ) ≤ biInvariantNorm (g ^ n)) (h : G) :
    BddBelow (Set.range fun n : ℤ ↦ c * (n : ℝ) + dist h (g ^ n)) := by
  refine ⟨-biInvariantNorm h, ?_⟩
  rintro _ ⟨n, rfl⟩
  have htri : biInvariantNorm (g ^ n) ≤ biInvariantNorm h + dist h (g ^ n) := by
    rw [biInvariantNorm_def, biInvariantNorm_def, dist_comm h 1, dist_comm (g ^ n) 1]
    exact dist_triangle 1 h (g ^ n)
  have h1 := mul_abs_zpow_le_norm hbi hdist n
  have h2 : 0 ≤ c * ((n : ℝ) + |(n : ℝ)|) := mul_nonneg hc (by linarith [neg_le_abs (n : ℝ)])
  linarith

/-- On the cyclic subgroup `⟨g⟩`, `mcShaneExtension g c` restricts to `g ^ k ↦ c * k`. -/
theorem mcShaneExtension_zpow (hbi : IsBiInvariantMetric G) {g : G} {c : ℝ} (hc : 0 ≤ c)
    (hdist : ∀ n : ℕ, c * (n : ℝ) ≤ biInvariantNorm (g ^ n)) (k : ℤ) :
    mcShaneExtension g c (g ^ k) = c * (k : ℝ) := by
  rw [mcShaneExtension_def]
  refine le_antisymm ?_ ?_
  · exact (ciInf_le (mcShaneExtension_bddBelow hbi hc hdist (g ^ k)) k).trans_eq (by simp)
  · refine le_ciInf fun n ↦ ?_
    have hdiff : c * |(k : ℝ) - (n : ℝ)| ≤ dist (g ^ k) (g ^ n) := by
      have h1 := mul_abs_zpow_le_norm hbi hdist (k - n)
      rwa [Int.cast_sub, zpow_sub, ← hbi.dist_eq_norm_mul_inv] at h1
    have hle : c * ((k : ℝ) - (n : ℝ)) ≤ c * |(k : ℝ) - (n : ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hc
    linarith

/-- `mcShaneExtension g c` is 1-Lipschitz on `G`. -/
theorem abs_mcShaneExtension_sub_le (hbi : IsBiInvariantMetric G) {g : G} {c : ℝ} (hc : 0 ≤ c)
    (hdist : ∀ n : ℕ, c * (n : ℝ) ≤ biInvariantNorm (g ^ n)) (h₁ h₂ : G) :
    |mcShaneExtension g c h₁ - mcShaneExtension g c h₂| ≤ dist h₁ h₂ := by
  have hle : ∀ x y : G, mcShaneExtension g c x - mcShaneExtension g c y ≤ dist x y := by
    intro x y
    have h1 : mcShaneExtension g c x - dist x y ≤ mcShaneExtension g c y := by
      rw [mcShaneExtension_def, mcShaneExtension_def]
      refine le_ciInf fun n ↦ ?_
      have h2 := ciInf_le (mcShaneExtension_bddBelow hbi hc hdist x) n
      linarith [dist_triangle x y (g ^ n)]
    linarith
  rw [abs_le]
  exact ⟨by linarith [hle h₂ h₁, dist_comm h₁ h₂], hle h₁ h₂⟩

/-- Antisymmetrization `f̃(h) = (f(h) - f(h⁻¹)) / 2` of a real-valued function on a group `G`. -/
noncomputable def antisymmetrise {H : Type*} [Group H] (f : H → ℝ) (h : H) : ℝ :=
  (f h - f h⁻¹) / 2

/-- Definitional unfolding of `antisymmetrise`. -/
theorem antisymmetrise_def {H : Type*} [Group H] (f : H → ℝ) (h : H) :
    antisymmetrise f h = (f h - f h⁻¹) / 2 := by rfl

/-- `antisymmetrise f` is always antisymmetric. -/
theorem antisymmetrise_isAntisymmetric {H : Type*} [Group H] (f : H → ℝ) :
    IsAntisymmetric (antisymmetrise f) := by
  rw [isAntisymmetric_iff]; intro h
  rw [antisymmetrise_def, antisymmetrise_def, inv_inv]; ring

/-- If `f` is `C`-Lipschitz on a bi-invariant metric group, then `antisymmetrise f` is also
`C`-Lipschitz. -/
theorem abs_antisymmetrise_sub_le (hbi : IsBiInvariantMetric G) {f : G → ℝ} {C : ℝ}
    (hf : ∀ x y : G, |f x - f y| ≤ C * dist x y) (x y : G) :
    |antisymmetrise f x - antisymmetrise f y| ≤ C * dist x y := by
  rw [antisymmetrise_def, antisymmetrise_def,
    show (f x - f x⁻¹) / 2 - (f y - f y⁻¹) / 2 = ((f x - f y) - (f x⁻¹ - f y⁻¹)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 := hf x y
  have h2 := hf x⁻¹ y⁻¹
  rw [hbi.dist_inv_inv] at h2
  linarith [abs_sub (f x - f y) (f x⁻¹ - f y⁻¹)]

/-- Antisymmetrization preserves `IsLipschitzOnGroup` on any bi-invariant metric group. -/
theorem antisymmetrise_isLipschitzOnGroup (hbi : IsBiInvariantMetric G) {f : G → ℝ}
    (hf : IsLipschitzOnGroup f) : IsLipschitzOnGroup (antisymmetrise f) := by
  obtain ⟨C, hC, hflip⟩ := isLipschitzOnGroup_iff.mp hf
  exact isLipschitzOnGroup_iff.mpr ⟨C, hC, abs_antisymmetrise_sub_le hbi hflip⟩

/-- On the cyclic subgroup `⟨g⟩`, `antisymmetrise (mcShaneExtension g c)` agrees with
`g ^ k ↦ c * k`. -/
theorem antisymmetrise_mcShaneExtension_zpow (hbi : IsBiInvariantMetric G) {g : G} {c : ℝ}
    (hc : 0 ≤ c) (hdist : ∀ n : ℕ, c * (n : ℝ) ≤ biInvariantNorm (g ^ n)) (k : ℤ) :
    antisymmetrise (mcShaneExtension g c) (g ^ k) = c * (k : ℝ) := by
  rw [antisymmetrise_def, ← zpow_neg, mcShaneExtension_zpow hbi hc hdist k,
    mcShaneExtension_zpow hbi hc hdist (-k), Int.cast_neg]
  ring

/-- Theorem  Part 2: on a group equipped with a bi-invariant word metric with
generating set `S`, an element `g : G` is undistorted if and only if there exists an
antisymmetric, homogeneous partial quasimorphism `f : G → ℝ` relative to `biInvariantNorm` that is
bounded on `S` and satisfies `f g > 0`. -/
theorem theorem_main_part2_iff {S : Set G} (hW : IsBiInvariantWordMetric G S) (g : G) :
    IsUndistorted (biInvariantNorm (G := G)) g ↔
      ∃ f : G → ℝ, IsAntisymmetric f ∧ Group.IsSemiHomogeneous f ∧
        Group.IsPartialQuasimorphism (biInvariantNorm (G := G)) f ∧
        0 < f g ∧ ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ S, |f s| ≤ σ := by
  constructor
  · intro hund
    obtain ⟨c, hc, hdist⟩ := isUndistorted_iff.mp hund
    have hbi := hW.isBiInvariantMetric
    obtain ⟨ω, hω⟩ := exists_isLinearUltrafilter
    have hωfree : ω.IsFree := (isLinearUltrafilter_iff.mp hω).1
    let f₀ : G → ℝ := antisymmetrise (mcShaneExtension g c)
    have hf₀_anti : IsAntisymmetric f₀ := antisymmetrise_isAntisymmetric _
    have hf₀_lip1 : ∀ x y : G, |f₀ x - f₀ y| ≤ 1 * dist x y := fun x y ↦
      abs_antisymmetrise_sub_le hbi
        (fun u v ↦ by simpa using abs_mcShaneExtension_sub_le hbi hc.le hdist u v) x y
    have hf₀_lip : IsLipschitzOnGroup f₀ := isLipschitzOnGroup_iff.mpr ⟨1, zero_lt_one, hf₀_lip1⟩
    refine ⟨logCesaroHomogenisation ω f₀,
      logCesaroHomogenisation_isAntisymmetric hbi hf₀_lip hf₀_anti ω,
      logCesaroHomogenisation_isSemiHomogeneous hbi hf₀_lip hωfree,
      logCesaroHomogenisation_isPartialQuasimorphism hbi hf₀_lip hωfree, ?_, ?_⟩
    · have hval : logCesaroHomogenisation ω f₀ g = c :=
        logCesaroHomogenisation_eq_of_pow_linear hωfree fun m _ ↦ by
          simpa using antisymmetrise_mcShaneExtension_zpow hbi hc.le hdist (m : ℤ)
      linarith
    · refine ⟨1, zero_le_one, fun s hs ↦ ?_⟩
      have hbd := logCesaroHomogenisation_abs_le hbi hωfree hf₀_lip1 hf₀_anti.map_one s
      linarith [hW.norm_le_one_of_mem hs]
  · rintro ⟨f, _, hhom, hpqm, hpos, hbdd⟩
    exact isUndistorted_of_exists_semiHomogeneous_pqm hW hhom hpqm hpos hbdd

end MainTheoremPart2

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness for Theorem  Parts 1 and 2 on `Multiplicative ℤ`
equipped with its canonical bi-invariant word metric `Group.intSymmetricGenSet`. -/
theorem theorem_main_nonvacuity :
    IsBiInvariantWordMetric (Multiplicative ℤ) Group.intSymmetricGenSet ∧
      IsUndistorted (biInvariantNorm (G := Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ)) ∧
      (let f : Multiplicative ℤ → ℝ := fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ)
      (IsLipschitzOnGroup f ∧ f 1 = 0) ∧
        IsAntisymmetric f ∧ Group.IsSemiHomogeneous f ∧
        Group.IsPartialQuasimorphism (biInvariantNorm (G := Multiplicative ℤ)) f ∧
        0 < f (Multiplicative.ofAdd (1 : ℤ)) ∧
        ∃ σ : ℝ, 0 ≤ σ ∧ ∀ s ∈ Group.intSymmetricGenSet, |f s| ≤ σ) := by
  refine ⟨isBiInvariantWordMetric_multiplicative_int, ?_, ?_⟩
  · rw [isUndistorted_iff]
    refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    rw [biInvariantNorm_multiplicative_int, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), one_mul]
  · dsimp only
    let f : Multiplicative ℤ → ℝ := fun x ↦ ((Multiplicative.toAdd x : ℤ) : ℝ)
    have hlip : IsLipschitzOnGroup f :=
      isLipschitzOnGroup_iff.mpr ⟨1, zero_lt_one, fun x y ↦ by
        simp only [f, dist_multiplicative_int, one_mul, le_refl]⟩
    have hf1 : f 1 = 0 := by simp [f]
    obtain ⟨hpqm, hbdd⟩ :=
      (theorem_main_part1_iff isBiInvariantWordMetric_multiplicative_int f).mp ⟨hlip, hf1⟩
    refine ⟨⟨hlip, hf1⟩, ?_, ?_, hpqm, by simp, hbdd⟩
    · rw [isAntisymmetric_iff]; intro x; simp
    · rw [Group.isSemiHomogeneous_iff]; intro x n; simp

end NonVacuity

end Papers.arxiv_2204_09373
