module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.CentralUniform

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Centralized Mechanism Corollary 2 and Illustrative Example

Formalization of Corollary 2 and the centralized illustrative example from `arXiv:2202.01806v2`
(Section IV-B):

- Zero-EAE regimes under uniform i.i.d. genomic sequences
  (`centralEAE_centralMech_uniform_of_disjoint`, `centralEAE_centralMech_uniform_of_card_eq_one`,
  `centralEAE_centralMech_uniform_of_overlapMismatchProb_lt_half`,
  `centralEAE_centralMech_uniform_of_three_le_card`).
- Exact minimum conditional probability `centralMinCondProb_uniform_eq` and repaired closed-form
  expected absolute error `centralEAE_centralMech_uniform_eq`.
- Centralized Illustrative Example ($K = 3$, $N = 2$, `GenomicBase`): binomial law of $A$
  (`centralExample_aggAnsPMF_toReal`) and product-of-conditionals formula (,
  Equation `(16)`, `centralExample_centralCondProb_eq_sum`).

## Source correspondence

- `main.tex`: Section IV-B, Illustrative Example
  (`main.tex:506-538`, Equations `(15)`–`(18)`,  = Eq. `(16)`) and Corollary 2
  (`main.tex:546-549`).

## Formalization Notes

- Corollary 2 (`main.tex:547-548`) states $\mathrm{EAE} = 0$ for $\mathcal{E} \le 0.5$ (failing at
  $\mathcal{E} = 1/2$, i.e. $|\mathcal{X}| = 2, |\mathcal{L} \cap \mathcal{S}| = 1$) and gives
  an inaccurate closed form; the repaired exact closed form for $K \ge 1$,
  $\mathcal{L} \cap \mathcal{S} \ne \emptyset$, $|\mathcal{X}| \ge 2$ is formalized in
  `centralEAE_centralMech_uniform_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

/-! ### Corollary 2: Expected Absolute Error under Uniform Marginals -/

section UniformCorollaries

variable {K N : ℕ} {𝒳 : Type*}

/-- When queried and sensitive locations are disjoint, `centralEAE` of `centralMech` vanishes
identically under the uniform i.i.d. prior. -/
theorem centralEAE_centralMech_uniform_of_disjoint [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    {L S : Finset (Fin N)} (hLS : Disjoint L S) (v : L → 𝒳) :
    centralEAE (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
      (centralMech
        (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) = 0 := by
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let P := fun _ : Fin K ↦ P0
  have hmatch : ∀ xS : Fin K → (S → 𝒳), matchCount L S v xS = K := fun xS ↦ by
    have hem : IsEmpty (overlapLocs L S) := by
      refine ⟨fun i ↦ ?_⟩
      have hi := mem_overlapLocs.mp i.2
      exact Finset.disjoint_left.mp hLS hi.1 hi.2
    rw [matchCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_fin]
    intro k _; exact Subsingleton.elim _ _
  have hLbar : nonSensitiveQueryLocs L S = L := by
    rw [nonSensitiveQueryLocs_def, Finset.sdiff_eq_self_iff_disjoint]
    exact hLS
  have hmin : ∀ a : Fin (K + 1), centralMinCondProb P L S v a = (aggAnsPMF P L v a).toReal := by
    intro a
    rw [centralMinCondProb_def]
    have hcon : ∀ xS ∈ centralSupportFinset P S,
        centralCondProb P L S v a xS = (aggAnsPMF P L v a).toReal := fun xS _ ↦ by
      rw [centralCondProb_uniform_eq_binomial, toReal_aggAnsPMF_uniform_eq_binomial, hmatch xS]
      simp [hLbar]
    exact (Finset.inf'_congr (centralSupportFinset_nonempty P S) rfl hcon).trans
      (Finset.inf'_const _ _)
  rw [centralEAE_centralMech_eq]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [hmin a, sub_self, mul_zero]

/-- On a singleton alphabet (`Fintype.card 𝒳 = 1`), `centralEAE` of `centralMech` vanishes
identically under the uniform i.i.d. prior. -/
theorem centralEAE_centralMech_uniform_of_card_eq_one [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (hcard : Fintype.card 𝒳 = 1) (L S : Finset (Fin N)) (v : L → 𝒳) :
    centralEAE (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
      (centralMech
        (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) = 0 := by
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let P := fun _ : Fin K ↦ P0
  have hsub : Subsingleton 𝒳 := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hsub_mat : Subsingleton (Fin K → (S → 𝒳)) := inferInstance
  obtain ⟨xS0⟩ := (inferInstance : Nonempty (Fin K → (S → 𝒳)))
  have hsupp : centralSupportFinset P S = {xS0} := by
    ext xS
    rw [mem_centralSupportFinset_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ Subsingleton.elim xS xS0,
      fun h ↦ h ▸ sensitiveMatrixPMF_uniform_ne_zero S xS0⟩
  have hmin : ∀ a : Fin (K + 1), centralMinCondProb P L S v a = (aggAnsPMF P L v a).toReal := by
    intro a
    have hmatch : matchCount L S v xS0 = K := by
      rw [matchCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_fin]
      intro k _; exact Subsingleton.elim _ _
    have h1 : centralMinCondProb P L S v a = centralCondProb P L S v a xS0 := by
      rw [centralMinCondProb_def]
      simp [hsupp]
    rw [h1, centralCondProb_uniform_eq_binomial, toReal_aggAnsPMF_uniform_eq_binomial, hmatch]
    simp [hcard]
  rw [centralEAE_centralMech_eq]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [hmin a, sub_self, mul_zero]

/-- Under the uniform i.i.d. prior, strict inequality $\mathcal{E} < 1/2$ forces either
$|\mathcal{X}| = 1$ or $\mathcal{L} \cap \mathcal{S} = \emptyset$, so `centralEAE = 0`. -/
theorem centralEAE_centralMech_uniform_of_overlapMismatchProb_lt_half
    [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳] (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb (prodPMF fun _ : Fin N ↦ PMF.uniformFintype 𝒳) L S v < 1 / 2) :
    centralEAE (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
      (centralMech
        (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) = 0 := by
  rw [overlapMismatchProb_uniform_eq] at hE
  have hinv : (1 / 2 : ℝ) < ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by linarith
  have hpos : (0 : ℝ) < (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card := by positivity
  have hlt2 : (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card < 2 := by
    rw [lt_inv_comm₀ (by norm_num) hpos] at hinv
    norm_num at hinv
    exact hinv
  have hlt2_nat : Fintype.card 𝒳 ^ (overlapLocs L S).card < 2 := by
    exact_mod_cast hlt2
  have hge1 : 1 ≤ Fintype.card 𝒳 ^ (overlapLocs L S).card :=
    Nat.one_le_pow _ _ Fintype.card_pos
  have heq1 : Fintype.card 𝒳 ^ (overlapLocs L S).card = 1 := by omega
  rcases Nat.pow_eq_one.mp heq1 with hcard | hem
  · exact centralEAE_centralMech_uniform_of_card_eq_one hcard L S v
  · have hLS : Disjoint L S := by
      rw [← overlapLocs_eq_empty_iff, Finset.card_eq_zero.mp hem]
    exact centralEAE_centralMech_uniform_of_disjoint hLS v

/-- Under the uniform i.i.d. prior, when $|\mathcal{X}| \ge 3$, $\mathcal{E} \le 1/2$ forces
$\mathcal{E} < 1/2$ and hence `centralEAE = 0`. -/
theorem centralEAE_centralMech_uniform_of_three_le_card
    [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳] (hcard : 3 ≤ Fintype.card 𝒳)
    (L S : Finset (Fin N)) (v : L → 𝒳)
    (hE : overlapMismatchProb (prodPMF fun _ : Fin N ↦ PMF.uniformFintype 𝒳) L S v ≤ 1 / 2) :
    centralEAE (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
      (centralMech
        (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) = 0 := by
  rw [overlapMismatchProb_uniform_eq] at hE
  have hinv : (1 / 2 : ℝ) ≤ ((Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card)⁻¹ := by linarith
  have hpos : (0 : ℝ) < (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card := by positivity
  have hle2 : (Fintype.card 𝒳 : ℝ) ^ (overlapLocs L S).card ≤ 2 := by
    rw [le_inv_comm₀ (by norm_num) hpos] at hinv
    norm_num at hinv
    exact hinv
  have hle2_nat : Fintype.card 𝒳 ^ (overlapLocs L S).card ≤ 2 := by
    exact_mod_cast hle2
  have hem : (overlapLocs L S).card = 0 := by
    by_contra hne
    have h3 : 3 ≤ Fintype.card 𝒳 ^ (overlapLocs L S).card :=
      le_trans hcard (Nat.le_self_pow hne (Fintype.card 𝒳))
    omega
  have hLS : Disjoint L S := by
    rw [← overlapLocs_eq_empty_iff, Finset.card_eq_zero.mp hem]
  exact centralEAE_centralMech_uniform_of_disjoint hLS v

/-- Minimum conditional probability under the uniform i.i.d. prior: when
$\mathcal{L} \cap \mathcal{S} \ne \emptyset$ and $|\mathcal{X}| \ge 2$,
$\min_w P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid w)$ equals $(1 - q)^K$ at $a = 0$ and
$0$ for $a \ge 1$, where $q = |\mathcal{X}|^{-|\bar{\mathcal{L}}|}$. -/
theorem centralMinCondProb_uniform_eq [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    {L S : Finset (Fin N)} (hLS : ¬ Disjoint L S) (hcard : 2 ≤ Fintype.card 𝒳)
    (v : L → 𝒳) (a : Fin (K + 1)) :
    centralMinCondProb
        (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v a =
      if a.1 = 0 then
        (1 - ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹) ^ K
      else 0 := by
  let P0 := prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let P := fun _ : Fin K ↦ P0
  have hne_ov : (overlapLocs L S).Nonempty :=
    Finset.nonempty_of_ne_empty (overlapLocs_eq_empty_iff.not.mpr hLS)
  obtain ⟨i0, hi0⟩ := hne_ov
  have hi0L : i0 ∈ L := (mem_overlapLocs.mp hi0).1
  obtain ⟨c1, hc1⟩ :=
    Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card 𝒳) (v ⟨i0, hi0L⟩)
  let w0 : S → 𝒳 := fun i ↦ if i.1 = i0 then c1 else Classical.arbitrary 𝒳
  let w1 : S → 𝒳 := fun i ↦ if h : i.1 ∈ L then v ⟨i.1, h⟩ else Classical.arbitrary 𝒳
  let xS0 : Fin K → (S → 𝒳) := fun _ ↦ w0
  let xS1 : Fin K → (S → 𝒳) := fun _ ↦ w1
  have hxS0_match : matchCount L S v xS0 = 0 := by
    rw [matchCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ heq
    have hpt := congrFun heq ⟨i0, hi0⟩
    simp only [xS0, w0, restrictRefOverlap_apply, ↓reduceIte] at hpt
    exact hc1 hpt
  have hxS1_match : matchCount L S v xS1 = K := by
    rw [matchCount_def, Finset.filter_eq_self.mpr, Finset.card_univ, Fintype.card_fin]
    intro k _
    ext ⟨i, hi⟩
    simp [xS1, w1, (mem_overlapLocs.mp hi).1]
  by_cases ha : a.1 = 0
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
    have hq_mem := inv_card_pow_mem_Icc (𝒳 := 𝒳) (nonSensitiveQueryLocs L S).card
    refine le_antisymm ?_ ?_
    · have hle := centralMinCondProb_le_of_ne_zero (P := P) L S v a
        (sensitiveMatrixPMF_uniform_ne_zero S xS1)
      rw [centralCondProb_uniform_eq_binomial, hxS1_match, ha,
        ProbabilityTheory.binomial_real_zero] at hle
      simpa using hle
    · rw [centralMinCondProb_def, Finset.le_inf'_iff]
      intro xS _
      rw [centralCondProb_uniform_eq_binomial, ha, ProbabilityTheory.binomial_real_zero]
      dsimp only
      exact pow_le_pow_of_le_one (sub_nonneg.mpr hq_mem.2) (sub_le_self _ hq_mem.1)
        (matchCount_le L S v xS)
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp ha]
    have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha
    have hle := centralMinCondProb_le_of_ne_zero (P := P) L S v a
      (sensitiveMatrixPMF_uniform_ne_zero S xS0)
    rw [centralCondProb_uniform_eq_binomial, hxS0_match,
      ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt ha_pos] at hle
    simp only [Nat.cast_zero, zero_mul] at hle
    exact le_antisymm hle (centralMinCondProb_nonneg P L S v a)

private lemma sum_abs_sub_mul_eq_cdf_formula {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∑ a : Fin (K + 1), p a = 1) :
    (∑ a : Fin (K + 1), ∑ y : Fin (K + 1), |(y : ℝ) - (a : ℝ)| * p y * p a) =
      2 * ∑ a : Fin (K + 1), (a : ℝ) * p a *
        ((∑ y : Fin (K + 1) with y < a, p y) + (∑ y : Fin (K + 1) with y ≤ a, p y) - 1) := by
  have hsplit : ∀ a : Fin (K + 1),
      (∑ y : Fin (K + 1), |(y : ℝ) - (a : ℝ)| * p y * p a) =
        (∑ y : Fin (K + 1) with y < a, ((a : ℝ) - (y : ℝ)) * p y * p a) +
          (∑ y : Fin (K + 1) with a < y, ((y : ℝ) - (a : ℝ)) * p y * p a) := fun a ↦ by
    have hterm : ∀ y : Fin (K + 1),
        |(y : ℝ) - (a : ℝ)| * p y * p a =
          (if y < a then ((a : ℝ) - (y : ℝ)) * p y * p a else 0) +
            (if a < y then ((y : ℝ) - (a : ℝ)) * p y * p a else 0) := fun y ↦ by
      rcases lt_trichotomy y a with hy | rfl | hy
      · have hya : (y : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hy
        have hn : ¬ a < y := not_lt_of_gt hy
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn, abs_of_neg (sub_neg.mpr hya)]
        ring
      · simp
      · have hay : (a : ℝ) < (y : ℝ) := Nat.cast_lt.mpr hy
        have hn : ¬ y < a := not_lt_of_gt hy
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          ite_eq_left_iff.mpr fun h ↦ absurd hy h, abs_of_nonneg (sub_nonneg.mpr hay.le)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_filter]
  have hswap :
      (∑ a : Fin (K + 1), ∑ y : Fin (K + 1) with a < y, ((y : ℝ) - (a : ℝ)) * p y * p a) =
        ∑ a : Fin (K + 1), ∑ y : Fin (K + 1) with y < a, ((a : ℝ) - (y : ℝ)) * p y * p a := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  have hlt_decomp :
      (∑ a : Fin (K + 1), ∑ y : Fin (K + 1) with y < a, ((a : ℝ) - (y : ℝ)) * p y * p a) =
        (∑ a : Fin (K + 1), (a : ℝ) * p a * ∑ y : Fin (K + 1) with y < a, p y) -
          ∑ a : Fin (K + 1), ∑ y : Fin (K + 1) with y < a, (y : ℝ) * p y * p a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hgt_sum :
      (∑ a : Fin (K + 1), ∑ y : Fin (K + 1) with y < a, (y : ℝ) * p y * p a) =
        ∑ y : Fin (K + 1), (y : ℝ) * p y * (1 - ∑ a : Fin (K + 1) with a ≤ y, p a) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcomp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (K + 1)))
      (fun a ↦ a ≤ y) p
    rw [hp] at hcomp
    have hnotle : (Finset.univ.filter fun a : Fin (K + 1) ↦ ¬ a ≤ y) =
        Finset.univ.filter fun a : Fin (K + 1) ↦ y < a := by
      ext a; simp [not_le]
    rw [hnotle] at hcomp
    have htail : (∑ a : Fin (K + 1) with y < a, p a) =
        1 - ∑ a : Fin (K + 1) with a ≤ y, p a := by linarith
    calc (∑ a : Fin (K + 1), if y < a then (y : ℝ) * p y * p a else 0)
        = ∑ a : Fin (K + 1) with y < a, (y : ℝ) * p y * p a := by rw [Finset.sum_filter]
      _ = (y : ℝ) * p y * ∑ a : Fin (K + 1) with y < a, p a := by rw [Finset.mul_sum]
      _ = (y : ℝ) * p y * (1 - ∑ a : Fin (K + 1) with a ≤ y, p a) := by rw [htail]
      _ = (y : ℝ) * p y * (1 - ∑ a : Fin (K + 1), if a ≤ y then p a else 0) := by
          rw [Finset.sum_filter]
  simp_rw [hsplit, Finset.sum_add_distrib, hswap, ← two_mul, hlt_decomp, hgt_sum]
  rw [← Finset.sum_sub_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl fun a _ ↦ by ring)

private lemma sum_val_mul_binomial [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    (L : Finset (Fin N)) (v : L → 𝒳) :
    (∑ y : Fin (K + 1), (y : ℝ) *
        (aggAnsPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳))
          L v y).toReal) =
      (K : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹ := by
  let p : Set.Icc (0 : ℝ) 1 :=
    ⟨((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹, inv_card_pow_mem_Icc (𝒳 := 𝒳) L.card⟩
  have hbin : ∀ y : Fin (K + 1),
      (aggAnsPMF (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v y).toReal =
        (ProbabilityTheory.binomial K p).real {y.1} := fun y ↦
    toReal_aggAnsPMF_uniform_eq_binomial L v y
  simp_rw [hbin]
  rw [Fin.sum_univ_eq_sum_range
      (f := fun k : ℕ ↦ (k : ℝ) * (ProbabilityTheory.binomial K p).real {k}),
    Nat.range_succ_eq_Iic]
  have hint1 :
      (∑ k ∈ Finset.Iic K, (k : ℝ) * (ProbabilityTheory.binomial K p).real {k}) =
        ∫ x : ℕ, (x : ℝ) ∂ProbabilityTheory.binomial K p := by
    rw [ProbabilityTheory.integral_binomial (fun k : ℕ ↦ (k : ℝ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ProbabilityTheory.binomial_real_singleton, smul_eq_mul]
    ring
  have hlaw : HasLaw (Nat.cast : ℕ → ℝ)
      ((ProbabilityTheory.binomial K p).map (Nat.cast : ℕ → ℝ))
      (ProbabilityTheory.binomial K p) :=
    { aemeasurable := Measurable.of_discrete.aemeasurable, map_eq := rfl }
  have hint2 := ProbabilityTheory.integral_of_hasLaw_binomial hlaw
  rw [hint1, hint2]
  simp [p, mul_comm]

/-- Exact closed-form expected absolute error of `centralMech` under the uniform i.i.d. prior
when $\mathcal{L} \cap \mathcal{S} \ne \emptyset$ and $|\mathcal{X}| \ge 2$, expressed in
terms of `aggAnsPMF` and its cumulative sums. -/
theorem centralEAE_centralMech_uniform_eq [Fintype 𝒳] [Nonempty 𝒳] [DecidableEq 𝒳]
    {L S : Finset (Fin N)} (hLS : ¬ Disjoint L S) (hcard : 2 ≤ Fintype.card 𝒳)
    (v : L → 𝒳) :
    centralEAE (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v
        (centralMech
          (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L S v) =
      2 * ∑ a : Fin (K + 1), (a : ℝ) *
          (aggAnsPMF
            (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v a).toReal *
          ((∑ y : Fin (K + 1) with y < a,
              (aggAnsPMF
                (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)) L v y).toReal) +
            (∑ y : Fin (K + 1) with y ≤ a,
              (aggAnsPMF
                (fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳))
                L v y).toReal) - 1) -
        (1 - ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹) ^ K *
          ((K : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹) := by
  let P := fun _ : Fin K ↦ prodPMF (fun _ : Fin N ↦ PMF.uniformFintype 𝒳)
  let q : ℝ := ((Fintype.card 𝒳 : ℝ) ^ (nonSensitiveQueryLocs L S).card)⁻¹
  rw [centralEAE_centralMech_eq_sum (P := P)]
  have hterm : ∀ a y : Fin (K + 1),
      |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
          ((aggAnsPMF P L v a).toReal - centralMinCondProb P L S v a) =
        |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal * (aggAnsPMF P L v a).toReal -
          |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal *
            centralMinCondProb P L S v a := fun a y ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hT1 := sum_abs_sub_mul_eq_cdf_formula (fun a ↦ (aggAnsPMF P L v a).toReal)
    (PMF.sum_toReal_eq_one (aggAnsPMF P L v))
  have hT2 :
      (∑ a : Fin (K + 1), ∑ y : Fin (K + 1),
          |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal * centralMinCondProb P L S v a) =
        (1 - q) ^ K * ((K : ℝ) * ((Fintype.card 𝒳 : ℝ) ^ L.card)⁻¹) := by
    have hzero : ∀ a : Fin (K + 1),
        (∑ y : Fin (K + 1),
            |(y : ℝ) - (a : ℝ)| * (aggAnsPMF P L v y).toReal * centralMinCondProb P L S v a) =
          if a = 0 then
            (1 - q) ^ K * ∑ y : Fin (K + 1), (y : ℝ) * (aggAnsPMF P L v y).toReal
          else 0 := fun a ↦ by
      rw [centralMinCondProb_uniform_eq hLS hcard v a]
      by_cases ha : a = 0
      · subst ha
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, CharP.cast_eq_zero, sub_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        ring
      · have ha1 : a.1 ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
        simp [ha, ha1]
    simp_rw [hzero]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ 0) h,
      sum_val_mul_binomial]
  rw [hT1, hT2]

end UniformCorollaries

/-! ### Centralized Illustrative Example (`main.tex:506-538`) -/

section IllustrativeExample

local instance instNonemptyGenomicBase : Nonempty GenomicBase := ⟨.A⟩

/-- Binomial law of the aggregate count $A \sim \mathrm{Bin}(3, 1/4)$ for $K = 3$, $N = 2$,
uniform independent `GenomicBase` users, $\mathcal{L} = \{1\}$ (1-based $\{2\}$), and $v = T$. -/
theorem centralExample_aggAnsPMF_toReal (a : Fin 4) :
    (aggAnsPMF
      (fun _ : Fin 3 ↦ prodPMF (fun _ : Fin 2 ↦ PMF.uniformFintype GenomicBase))
      ({1} : Finset (Fin 2)) (fun _ ↦ GenomicBase.T) a).toReal =
      (ProbabilityTheory.binomial 3 ⟨1 / 4, by norm_num⟩).real {a.1} := by
  rw [toReal_aggAnsPMF_uniform_eq_binomial]
  congr 2
  ext
  norm_num

/-- Conditional count probability $P_{A \mid \mathbf{X}_{\mathcal{S}}}(a \mid x_{\mathcal{S}})$
for $K = 3$, $N = 2$, `GenomicBase`, $\mathcal{L} = \{1\}$, $\mathcal{S} = \{0\}$ (1-based
$\mathcal{L} = \{2\}$, $\mathcal{S} = \{1\}$), and $v = T$, decomposed as the subset sum over
$\mathcal{B} = \{x_2 \in \mathcal{X}^3 : \sum_{k=1}^3 \mathbbm{1}_{x_2^{(k)} = T} = a\}$ of
products of single-user conditional probabilities. -/
theorem centralExample_centralCondProb_eq_sum (P : Fin 3 → PMF (Fin 2 → GenomicBase))
    (a : Fin 4) (xS : Fin 3 → (({0} : Finset (Fin 2)) → GenomicBase)) :
    centralCondProb P ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
        (fun _ ↦ GenomicBase.T) a xS =
      ∑ x2 : Fin 3 → GenomicBase with
          (∑ k : Fin 3, if x2 k = GenomicBase.T then (1 : ℕ) else 0) = a.1,
        ∏ k : Fin 3,
          condBlockProb (P k) ({1} : Finset (Fin 2)) ({0} : Finset (Fin 2))
            (fun _ ↦ x2 k) (xS k) := by
  classical
  let L : Finset (Fin 2) := {1}
  let S : Finset (Fin 2) := {0}
  let v : L → GenomicBase := fun _ ↦ GenomicBase.T
  have hS_prod :
      (sensitiveMatrixPMF P S xS).toReal = ∏ k : Fin 3, blockProb (P k) S (xS k) := by
    rw [toReal_sensitiveMatrixPMF_apply]
    have h1 :
        (∑ X : Fin 3 → (Fin 2 → GenomicBase),
            if sensitiveMatrix S X = xS then (datasetPMF P X).toReal else 0) =
          ∑ X : Fin 3 → (Fin 2 → GenomicBase),
            ∏ k : Fin 3, if S.restrict (X k) = xS k then (P k (X k)).toReal else 0 := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hX : sensitiveMatrix S X = xS
      · have hk : ∀ k : Fin 3, S.restrict (X k) = xS k := fun k ↦ by
          rw [← congrFun hX k]; simp [sensitiveMatrix_def]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hX hn, toReal_datasetPMF_apply]
        exact Finset.prod_congr rfl fun k _ ↦ by simp [hk k]
      · have hnk : ¬ ∀ k : Fin 3, S.restrict (X k) = xS k := fun hk ↦
          hX (by rw [sensitiveMatrix_def]; exact funext hk)
        obtain ⟨k0, hk0⟩ := not_forall.mp hnk
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hX]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k0) (by simp [hk0])
    have hprod_sum :
        (∏ k : Fin 3, ∑ x : Fin 2 → GenomicBase,
            if S.restrict x = xS k then (P k x).toReal else 0) =
          ∑ X : Fin 3 → (Fin 2 → GenomicBase),
            ∏ k : Fin 3, if S.restrict (X k) = xS k then (P k (X k)).toReal else 0 := by
      rw [Fintype.prod_sum]
    rw [h1, ← hprod_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact (P k).apply_ne_top x; exact ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : S.restrict x = xS k
    · simp [← hx]
    · simp [hx, Ne.symm hx]
  let φ : (Fin 3 → GenomicBase) → Fin 3 → (Fin 2 → GenomicBase) :=
    fun x2 k i ↦ if i = 1 then x2 k else xS k ⟨0, by simp⟩
  have hφ_inj : Function.Injective φ := fun x2 y2 h ↦ by
    ext k
    have h' := congrFun (congrFun h k) 1
    simpa [φ] using h'
  have hφ_S : ∀ x2, sensitiveMatrix S (φ x2) = xS := fun x2 ↦ by
    rw [sensitiveMatrix_def]
    ext k ⟨i, hi⟩
    have hi0 : i = 0 := by simpa [S] using hi
    subst hi0
    simp [φ]
  have hφ_surj : ∀ X : Fin 3 → (Fin 2 → GenomicBase),
      sensitiveMatrix S X = xS → ∃ x2, φ x2 = X := fun X hX ↦ by
    refine ⟨fun k ↦ X k 1, funext fun k ↦ funext fun i ↦ ?_⟩
    fin_cases i
    · have hk := congrFun hX k
      have hk0 :=
        congrFun (by simpa [sensitiveMatrix_def] using hk) (⟨0, Finset.mem_singleton_self 0⟩ : S)
      simpa [φ, Finset.restrict_def] using hk0.symm
    · simp [φ]
  have hφ_agg : ∀ x2 : Fin 3 → GenomicBase,
      aggQueryAns L v (φ x2) = a ↔
        (∑ k : Fin 3, if x2 k = GenomicBase.T then (1 : ℕ) else 0) = a.1 := fun x2 ↦ by
    rw [Fin.ext_iff, val_aggQueryAns]
    refine iff_of_eq (congrArg (· = a.1) ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [localQueryAnsNat_def, localQueryAns_def]
    have hL : L.restrict (φ x2 k) = v ↔ x2 k = GenomicBase.T := by
      constructor
      · intro h
        have h1 := congrFun h ⟨1, by simp [L]⟩
        simpa [Finset.restrict_def, φ, v] using h1
      · intro h
        ext ⟨i, hi⟩
        have hi1 : i = 1 := by simpa [L] using hi
        subst hi1
        simpa [Finset.restrict_def, φ, v] using h
    by_cases hx2 : x2 k = GenomicBase.T
    · simp [hx2, hL.mpr hx2]
    · simp [hx2, mt hL.mp hx2]
  have hjoint_single : ∀ (k : Fin 3) (b : GenomicBase),
      (jointMarginalPMF (P k) L S (fun _ ↦ b, xS k)).toReal =
        (P k (fun i : Fin 2 ↦ if i = 1 then b else xS k ⟨0, by simp⟩)).toReal := fun k b ↦ by
    let x0 : Fin 2 → GenomicBase := fun i ↦ if i = 1 then b else xS k ⟨0, by simp⟩
    have hiff : ∀ x : Fin 2 → GenomicBase,
        (L.restrict x = (fun _ ↦ b) ∧ S.restrict x = xS k) ↔ x = x0 := fun x ↦ by
      constructor
      · rintro ⟨hL, hS⟩
        ext i
        fin_cases i
        · have h0 := congrFun hS ⟨0, by simp [S]⟩
          simpa [Finset.restrict_def, x0] using h0
        · have h1 := congrFun hL ⟨1, by simp [L]⟩
          simpa [Finset.restrict_def, x0] using h1
      · rintro rfl
        refine ⟨funext fun ⟨i, hi⟩ ↦ ?_, funext fun ⟨i, hi⟩ ↦ ?_⟩
        · have hi1 : i = 1 := by simpa [L] using hi
          subst hi1; simp [x0]
        · have hi0 : i = 0 := by simpa [S] using hi
          subst hi0; simp [x0]
    rw [jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ ↦ by
        split_ifs <;> [exact (P k).apply_ne_top x; exact ENNReal.zero_ne_top]]
    rw [Finset.sum_eq_single x0]
    · have hmatch : (fun _ : L ↦ b, xS k) = (L.restrict x0, S.restrict x0) := by
        have h := (hiff x0).mpr rfl
        exact Prod.ext h.1.symm h.2.symm
      simp [hmatch, x0]
    · intro x _ hx
      have hne : (fun _ : L ↦ b, xS k) ≠ (L.restrict x, S.restrict x) := fun heq ↦
        hx ((hiff x).mp ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjoint_sum :
      (aggSensitiveJointPMF P L S v (a, xS)).toReal =
        ∑ x2 : Fin 3 → GenomicBase with
            (∑ k : Fin 3, if x2 k = GenomicBase.T then (1 : ℕ) else 0) = a.1,
          ∏ k : Fin 3, (jointMarginalPMF (P k) L S (fun _ ↦ x2 k, xS k)).toReal := by
    rw [toReal_aggSensitiveJointPMF_apply]
    have hfilt :
        (∑ X : Fin 3 → (Fin 2 → GenomicBase),
            if aggQueryAns L v X = a ∧ sensitiveMatrix S X = xS then
              (datasetPMF P X).toReal
            else 0) =
          ∑ X ∈ Finset.univ.filter (fun X : Fin 3 → (Fin 2 → GenomicBase) ↦
              sensitiveMatrix S X = xS),
            if aggQueryAns L v X = a then (datasetPMF P X).toReal else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hA : aggQueryAns L v X = a <;> by_cases hS : sensitiveMatrix S X = xS <;>
        simp [hA, hS]
    rw [hfilt]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun x2 _ ↦ φ x2)
      (fun x2 _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_S x2⟩)
      (fun x2 _ y2 _ h ↦ hφ_inj h) ?_ ?_
    · intro X hX
      obtain ⟨x2, rfl⟩ := hφ_surj X (Finset.mem_filter.mp hX).2
      exact ⟨x2, Finset.mem_univ _, rfl⟩
    · intro x2 _
      have hiff := hφ_agg x2
      by_cases hB : (∑ k : Fin 3, if x2 k = GenomicBase.T then (1 : ℕ) else 0) = a.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hB) h, toReal_datasetPMF_apply]
        exact Finset.prod_congr rfl fun k _ ↦ hjoint_single k (x2 k)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hB]
  rw [centralCondProb_def, hjoint_sum, hS_prod, Finset.sum_div]
  refine Finset.sum_congr rfl fun x2 _ ↦ ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ (condBlockProb_def (P k) L S (fun _ ↦ x2 k) (xS k)).symm

end IllustrativeExample

end Papers.arxiv_2202_01806
end
end
