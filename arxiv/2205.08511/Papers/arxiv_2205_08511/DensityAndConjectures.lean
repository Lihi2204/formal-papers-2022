module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08511.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Counting Lemmas, Density Bridges, Chen's Conjectures, and Open Question

Counting properties, real-variable asymptotic density bridges, Romanov sumset monotonicity and
conjecture equivalences, Ding's counting decomposition, and Section 3 open-question
characterizations for Yuchen Ding's paper *"A counterexample of two Romanov type conjectures"*
(`arXiv:2205.08511v1`, `main.tex`), all under
`Papers.arxiv_2205_08511`.

## Main declarations

* Counting properties: `Papers.arxiv_2205_08511.posCount_eq_ncard_Icc_real`,
  `Papers.arxiv_2205_08511.posCount_eq_card_filter`,
  `Papers.arxiv_2205_08511.eventually_posCount_pos_of_nonempty`.
* Density bridges: `Papers.arxiv_2205_08511.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div`,
  `Papers.arxiv_2205_08511.lowerAsymptoticDensity_eq_liminf_posCount_div`,
  `Papers.arxiv_2205_08511.upperNaturalDensity_eq_limsup_posCount_div`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_iff_tendsto_posCount_div`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_zero_iff_posCount_isLittleO`.
* Romanov sumset and Chen's conjectures: `Papers.arxiv_2205_08511.romanovSumset_union_right`,
  `Papers.arxiv_2205_08511.chenConjectureA_iff_nat`,
  `Papers.arxiv_2205_08511.chenConjectureB_iff_nat_infinite`.
* Counting decomposition: `Papers.arxiv_2205_08511.dingS1_eq_ncard`,
  `Papers.arxiv_2205_08511.dingS2_eq_ncard`,
  `Papers.arxiv_2205_08511.posCount_dingSetC_le_dingS1_add_dingS2`.
* Open question: `Papers.arxiv_2205_08511.limsup_ennreal_posCount_div_eq_top_iff`,
  `Papers.arxiv_2205_08511.dingOpenQuestion_iff_forall_frequently`.

## Source correspondence

Corresponds to `main.tex`:
* Line 95 ($A(x) = |A \cap [1, x]|$): `posCount_eq_ncard_Icc_real`,
  `lowerAsymptoticDensity_eq_liminf_posCount_div`,
  `upperNaturalDensity_eq_limsup_posCount_div`,
  `hasAsymptoticDensity_zero_iff_posCount_isLittleO`.
*  (lines 97–99) and  (lines 101–103): `chenConjectureA_iff_nat`,
  `chenConjectureB_iff_nat_infinite`.
* , ,  (lines 139–149): `posCount_dingSetC_eq_ncard`,
  `dingS1_eq_ncard`, `dingS2_eq_ncard`, `posCount_dingSetC_le_dingS1_add_dingS2`.
* Lines 180–182 (Section 3 open question): `limsup_ennreal_posCount_div_eq_top_iff`,
  `dingOpenQuestion_iff_forall_frequently`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Part 1: Positive-integer interval counting function $A(x) = |A \cap [1, x]|$ -/

section PosCount

/-- For $x < 1$, the interval $[1, x]$ contains no positive integers, so `posCount A x = 0`. -/
theorem posCount_of_lt_one {A : Set ℕ} {x : ℝ} (hx : x < 1) : posCount A x = 0 := by
  rw [posCount_def, Nat.floor_eq_zero.mpr hx, Dynamics.prefixCardIcc_zero]

/-- Monotonicity of `posCount` under set inclusion $A \subseteq B$. -/
theorem posCount_mono_set {A B : Set ℕ} (h : A ⊆ B) (x : ℝ) :
    posCount A x ≤ posCount B x := by
  rw [posCount_def, posCount_def]
  exact Dynamics.prefixCardIcc_mono h ⌊x⌋₊

/-- Monotonicity of `posCount A` with respect to the real cutoff $x \le y$. -/
theorem posCount_mono (A : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    posCount A x ≤ posCount A y := by
  rw [posCount_def, posCount_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
  exact Set.ncard_le_ncard
    (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right (Nat.floor_mono hxy)))
    ((Set.finite_Icc 1 ⌊y⌋₊).subset Set.inter_subset_right)

/-- Subadditivity of `posCount` over binary set unions. -/
theorem posCount_union_le (A B : Set ℕ) (x : ℝ) :
    posCount (A ∪ B) x ≤ posCount A x + posCount B x := by
  rw [posCount_def, posCount_def, posCount_def, Dynamics.prefixCardIcc_def,
    Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- For every $A \subseteq \mathbb{N}$ and $x \in \mathbb{R}$, `posCount A x ≤ ⌊x⌋₊`. -/
theorem posCount_le_floor (A : Set ℕ) (x : ℝ) : posCount A x ≤ ⌊x⌋₊ := by
  rw [posCount_def]
  exact Dynamics.prefixCardIcc_le A ⌊x⌋₊

/-- For $0 \le x$, the real cast `(posCount A x : ℝ)` never exceeds $x$. -/
theorem posCount_le_self (A : Set ℕ) {x : ℝ} (hx : 0 ≤ x) : (posCount A x : ℝ) ≤ x :=
  (Nat.cast_le.mpr (posCount_le_floor A x)).trans (Nat.floor_le hx)

/-- The set `Set.Ici 1` of positive integers has `posCount (Set.Ici 1) x = ⌊x⌋₊` for every
$x \in \mathbb{R}$. -/
@[simp, grind =]
theorem posCount_Ici_one (x : ℝ) : posCount (Set.Ici 1) x = ⌊x⌋₊ := by
  have hinter : Set.Ici 1 ∩ Set.Icc 1 ⌊x⌋₊ = Set.univ ∩ Set.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_univ, true_and]; tauto
  rw [posCount_def, Dynamics.prefixCardIcc_def, hinter, ← Dynamics.prefixCardIcc_def,
    Dynamics.prefixCardIcc_univ]

/-- Counting formula $\mathscr{A}(x) = \lfloor x \rfloor_+$ for `dingSetA`. -/
@[simp, grind =]
theorem posCount_dingSetA (x : ℝ) : posCount dingSetA x = ⌊x⌋₊ := by
  rw [dingSetA_def]
  exact posCount_Ici_one x

/-- Junk-free real-interval characterization: for every $A \subseteq \mathbb{N}$ and every
$x \in \mathbb{R}$ (including $x < 1$ and $x < 0$), `posCount A x` equals the cardinality of
$\{n \in \mathbb{N} \mid n \in A \land 1 \le (n : \mathbb{R}) \land (n : \mathbb{R}) \le x\}$. -/
theorem posCount_eq_ncard_Icc_real (A : Set ℕ) (x : ℝ) :
    posCount A x = {n : ℕ | n ∈ A ∧ (1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x}.ncard := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [posCount_of_lt_one hx]
    have hempty : {n : ℕ | n ∈ A ∧ (1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 hnx; linarith
    rw [hempty, Set.ncard_empty]
  · have hx0 : 0 ≤ x := by linarith
    have hset : A ∩ Set.Icc 1 ⌊x⌋₊ = {n : ℕ | n ∈ A ∧ (1 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ x} := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Nat.one_le_cast,
        Nat.le_floor_iff hx0]
    rw [posCount_def, Dynamics.prefixCardIcc_def, hset]

/-- When membership in $A$ is decidable, `posCount A x` equals the cardinality of
`((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A))`. -/
theorem posCount_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (x : ℝ) :
    posCount A x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card := by
  rw [posCount_def, Dynamics.prefixCardIcc_eq_card_filter]

/-- If $B \subseteq [1, \infty)$ is nonempty, then `posCount B x` is eventually positive as
$x \to \infty$. -/
theorem eventually_posCount_pos_of_nonempty {B : Set ℕ} (hB : B ⊆ Set.Ici 1) (hne : B.Nonempty) :
    ∀ᶠ x : ℝ in Filter.atTop, 0 < posCount B x := by
  obtain ⟨b₀, hb₀⟩ := hne
  have hb1 : 1 ≤ b₀ := hB hb₀
  filter_upwards [Filter.eventually_ge_atTop (b₀ : ℝ)] with x hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg b₀).trans hx
  have hmem : b₀ ∈ B ∩ Set.Icc 1 ⌊x⌋₊ := ⟨hb₀, hb1, (Nat.le_floor_iff hx0).mpr hx⟩
  rw [posCount_def, Dynamics.prefixCardIcc_def]
  exact (Set.ncard_pos ((Set.finite_Icc 1 ⌊x⌋₊).subset Set.inter_subset_right)).mpr ⟨b₀, hmem⟩

end PosCount

/-! ### Part 2: Real-variable bridges to canonical PaperLib densities -/

section DensityBridges

/-- For every $S \subseteq \mathbb{N}$ and $x \in \mathbb{R}$, `(posCount S x : ℝ) / x` is
nonnegative (for $x < 1$, `posCount S x = 0`). -/
theorem posCount_div_nonneg (S : Set ℕ) (x : ℝ) : 0 ≤ (posCount S x : ℝ) / x := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [posCount_of_lt_one hx, Nat.cast_zero, zero_div]
  · exact div_nonneg (Nat.cast_nonneg _) (by linarith)

/-- For every $S \subseteq \mathbb{N}$ and $x \in \mathbb{R}$, `(posCount S x : ℝ) / x ≤ 1`. -/
theorem posCount_div_le_one (S : Set ℕ) (x : ℝ) : (posCount S x : ℝ) / x ≤ 1 := by
  rcases lt_or_ge x 1 with hx | hx
  · rw [posCount_of_lt_one hx, Nat.cast_zero, zero_div]; exact zero_le_one
  · have hxpos : 0 < x := by linarith
    exact (div_le_one hxpos).mpr (posCount_le_self S hxpos.le)

/-- Explicit upper-boundedness guard for `Filter.limsup` of `(posCount S x : ℝ) / x` on `ℝ`. -/
theorem isBoundedUnder_le_posCount_div (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun x : ℝ ↦ (posCount S x : ℝ) / x) :=
  Filter.isBoundedUnder_of ⟨1, posCount_div_le_one S⟩

/-- Explicit coboundedness guard for `Filter.limsup` of `(posCount S x : ℝ) / x` on `ℝ`. -/
theorem isCoboundedUnder_le_posCount_div (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun x : ℝ ↦ (posCount S x : ℝ) / x) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (posCount_div_nonneg S)

/-- Explicit lower-boundedness guard for `Filter.liminf` of `(posCount S x : ℝ) / x` on `ℝ`. -/
theorem isBoundedUnder_ge_posCount_div (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun x : ℝ ↦ (posCount S x : ℝ) / x) :=
  Filter.isBoundedUnder_of ⟨0, posCount_div_nonneg S⟩

/-- Explicit coboundedness guard for `Filter.liminf` of `(posCount S x : ℝ) / x` on `ℝ`. -/
theorem isCoboundedUnder_ge_posCount_div (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun x : ℝ ↦ (posCount S x : ℝ) / x) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (posCount_div_le_one S)

/-- Explicit lower-boundedness guard for `Filter.liminf` of
`(Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)` on `ℝ`. -/
theorem isBoundedUnder_ge_prefixCardIcc_div (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) :=
  Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg S⟩

/-- Explicit coboundedness guard for `Filter.liminf` of
`(Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)` on `ℝ`. -/
theorem isCoboundedUnder_ge_prefixCardIcc_div (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (Dynamics.prefixCardIcc_div_le_one S)

private lemma natInitialCount_eq_prefixCard_local (S : Set ℕ) (N : ℕ) :
    ProbabilityTheory.natInitialCount S N = Dynamics.prefixCard S N := by
  classical
  rw [ProbabilityTheory.natInitialCount_eq_card_filter, Dynamics.prefixCard_eq_card_filter]

private lemma tendsto_prefixCardIcc_div_sub_natInitialDensity (S : Set ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ) - ProbabilityTheory.natInitialDensity S N)
      Filter.atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε),
    Filter.eventually_gt_atTop 0] with N hN _
  have hden : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [Real.dist_eq, sub_zero, ProbabilityTheory.natInitialDensity_def,
    natInitialCount_eq_prefixCard_local, ← sub_div, abs_div, hden, abs_sub_comm]
  exact (div_le_div_of_nonneg_right (Dynamics.abs_prefixCard_sub_prefixCardIcc_le_one S N)
    (Nat.cast_nonneg N)).trans_lt hN

/-- One-based integer bridge for lower asymptotic density:
$\underline{d}(S) = \liminf_{N \to \infty} |S \cap \{1, \dots, N\}| / N$. -/
theorem lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div (S : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity S =
      Filter.liminf (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop := by
  let g : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
  have he : Filter.Tendsto (fun N ↦ g N - ProbabilityTheory.natInitialDensity S N)
      Filter.atTop (𝓝 0) := tendsto_prefixCardIcc_div_sub_natInitialDensity S
  have he_neg : Filter.Tendsto (fun N ↦ ProbabilityTheory.natInitialDensity S N - g N)
      Filter.atTop (𝓝 0) := by simpa only [neg_sub, neg_zero] using he.neg
  rw [ProbabilityTheory.lowerAsymptoticDensity_def]
  refine le_antisymm ?_ ?_
  · have hle := liminf_add_le he_neg.isBoundedUnder_ge he_neg.isBoundedUnder_le
      (isBoundedUnder_ge_prefixCardIcc_div S) (isCoboundedUnder_ge_prefixCardIcc_div S)
    rw [he_neg.limsup_eq, zero_add] at hle
    rwa [show (fun N ↦ ProbabilityTheory.natInitialDensity S N - g N) + g =
      ProbabilityTheory.natInitialDensity S by funext N; simp] at hle
  · have hle := liminf_add_le he.isBoundedUnder_ge he.isBoundedUnder_le
      (ProbabilityTheory.isBoundedUnder_ge_natInitialDensity S)
      (ProbabilityTheory.isCoboundedUnder_ge_natInitialDensity S)
    rw [he.limsup_eq, zero_add] at hle
    rwa [show (fun N ↦ g N - ProbabilityTheory.natInitialDensity S N) +
      ProbabilityTheory.natInitialDensity S = g by funext N; simp] at hle

private lemma prefixCardIcc_floor_div_sub_posCount_div_bounds (S : Set ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) - (posCount S x : ℝ) / x ∧
      (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) - (posCount S x : ℝ) / x ≤ 1 / x := by
  have hx0 : 0 ≤ x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr hN1
  have hxpos : 0 < x := by linarith
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxlt : x - (⌊x⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one x]
  have hc_le : (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Dynamics.prefixCardIcc_le S ⌊x⌋₊)
  rw [posCount_def]
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNpos hNle), ?_⟩
  have hident : (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) -
      (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / x =
      ((Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) * (x - (⌊x⌋₊ : ℝ))) / ((⌊x⌋₊ : ℝ) * x) := by
    field_simp
  rw [hident, div_le_div_iff₀ (mul_pos hNpos hxpos) hxpos]
  have hmul : (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) * (x - (⌊x⌋₊ : ℝ)) ≤ (⌊x⌋₊ : ℝ) * 1 :=
    mul_le_mul hc_le hxlt (sub_nonneg.mpr hNle) hNpos.le
  nlinarith

private lemma tendsto_prefixCardIcc_floor_div_sub_posCount_div (S : Set ℕ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ) - (posCount S x : ℝ) / x)
      Filter.atTop (𝓝 0) := by
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact (prefixCardIcc_floor_div_sub_posCount_div_bounds S hx).1
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact (prefixCardIcc_floor_div_sub_posCount_div_bounds S hx).2

/-- Real-variable bridge for lower asymptotic density:
$\underline{d}(S) = \liminf_{x \to \infty} |S \cap [1, x]| / x$. -/
theorem lowerAsymptoticDensity_eq_liminf_posCount_div (S : Set ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity S =
      Filter.liminf (fun x : ℝ ↦ (posCount S x : ℝ) / x) Filter.atTop := by
  rw [lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div]
  let u : ℝ → ℝ := fun x ↦ (posCount S x : ℝ) / x
  let v : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
  change Filter.liminf v Filter.atTop = Filter.liminf u Filter.atTop
  refine le_antisymm ?_ ?_
  · have hfloor : Filter.Tendsto (Nat.floor : ℝ → ℕ) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop
    have hcomp : Filter.liminf v Filter.atTop ≤ Filter.liminf (v ∘ Nat.floor) Filter.atTop :=
      hfloor.liminf_le_liminf_comp
        (Filter.isCoboundedUnder_ge_of_le (Filter.map Nat.floor Filter.atTop)
          (Dynamics.prefixCardIcc_div_le_one S))
        (isBoundedUnder_ge_prefixCardIcc_div S)
    have herr : Filter.Tendsto (fun x : ℝ ↦ v ⌊x⌋₊ - u x) Filter.atTop (𝓝 0) :=
      tendsto_prefixCardIcc_floor_div_sub_posCount_div S
    have hadd := liminf_add_le herr.isBoundedUnder_ge herr.isBoundedUnder_le
      (isBoundedUnder_ge_posCount_div S) (isCoboundedUnder_ge_posCount_div S)
    rw [herr.limsup_eq, zero_add] at hadd
    have hsum : (fun x : ℝ ↦ v ⌊x⌋₊ - u x) + u = v ∘ Nat.floor := by funext x; simp [Function.comp]
    rw [hsum] at hadd
    exact hcomp.trans hadd
  · have hcast : v = u ∘ Nat.cast := by funext N; simp [u, v]
    rw [hcast]
    exact tendsto_natCast_atTop_atTop.liminf_le_liminf_comp
      (Filter.isCoboundedUnder_ge_of_le (Filter.map (Nat.cast : ℕ → ℝ) Filter.atTop)
        (posCount_div_le_one S))
      (isBoundedUnder_ge_posCount_div S)

/-- Real-variable bridge for upper natural density:
$\overline{d}(S) = \limsup_{x \to \infty} |S \cap [1, x]| / x$. -/
theorem upperNaturalDensity_eq_limsup_posCount_div (S : Set ℕ) :
    Dynamics.upperNaturalDensity S =
      Filter.limsup (fun x : ℝ ↦ (posCount S x : ℝ) / x) Filter.atTop := by
  rw [Dynamics.upperNaturalDensity_def]
  let u : ℝ → ℝ := fun x ↦ (posCount S x : ℝ) / x
  let v : ℕ → ℝ := fun N ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)
  change Filter.limsup v Filter.atTop = Filter.limsup u Filter.atTop
  refine le_antisymm ?_ ?_
  · have hcast : v = u ∘ Nat.cast := by funext N; simp [u, v]
    rw [hcast]
    exact tendsto_natCast_atTop_atTop.limsup_comp_le_limsup
      (Filter.isCoboundedUnder_le_of_le (Filter.map (Nat.cast : ℕ → ℝ) Filter.atTop)
        (posCount_div_nonneg S))
      (isBoundedUnder_le_posCount_div S)
  · have hle : ∀ᶠ x : ℝ in Filter.atTop, u x ≤ (v ∘ Nat.floor) x := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      exact sub_nonneg.mp (prefixCardIcc_floor_div_sub_posCount_div_bounds S hx).1
    have hfloor : Filter.Tendsto (Nat.floor : ℝ → ℕ) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop
    have hb_comp : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (v ∘ Nat.floor) :=
      hfloor.isBoundedUnder_comp (Dynamics.isBoundedUnder_prefixCardIcc_div S)
    exact (Filter.limsup_le_limsup hle (isCoboundedUnder_le_posCount_div S) hb_comp).trans
      (hfloor.limsup_comp_le_limsup
        (Filter.isCoboundedUnder_le_of_le (Filter.map Nat.floor Filter.atTop)
          (Dynamics.prefixCardIcc_div_nonneg S))
        (Dynamics.isBoundedUnder_prefixCardIcc_div S))

/-- $S \subseteq \mathbb{N}$ has asymptotic natural density $d$ if and only if
$(|S \cap [1, x]| : \mathbb{R}) / x \to d$ as $x \to \infty$ in $\mathbb{R}$. -/
theorem hasAsymptoticDensity_iff_tendsto_posCount_div {S : Set ℕ} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity S d ↔
      Filter.Tendsto (fun x : ℝ ↦ (posCount S x : ℝ) / x) Filter.atTop (𝓝 d) := by
  refine ⟨fun hS ↦ ?_, fun hreal ↦ ?_⟩
  · have hIcc : Filter.Tendsto
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop (𝓝 d) := by
      have hsum := (ProbabilityTheory.hasAsymptoticDensity_iff.mp hS).add
        (tendsto_prefixCardIcc_div_sub_natInitialDensity S)
      simpa only [add_sub_cancel, add_zero] using hsum
    have hfloor : Filter.Tendsto
        (fun x : ℝ ↦ (Dynamics.prefixCardIcc S ⌊x⌋₊ : ℝ) / (⌊x⌋₊ : ℝ)) Filter.atTop (𝓝 d) :=
      hIcc.comp tendsto_nat_floor_atTop
    simpa only [sub_sub_cancel, sub_zero] using
      hfloor.sub (tendsto_prefixCardIcc_floor_div_sub_posCount_div S)
  · have hIcc : Filter.Tendsto
        (fun N : ℕ ↦ (Dynamics.prefixCardIcc S N : ℝ) / (N : ℝ)) Filter.atTop (𝓝 d) := by
      simpa only [Function.comp_def, posCount_natCast] using
        hreal.comp tendsto_natCast_atTop_atTop
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    simpa only [sub_sub_cancel, sub_zero] using
      hIcc.sub (tendsto_prefixCardIcc_div_sub_natInitialDensity S)

/-- $S \subseteq \mathbb{N}$ has asymptotic natural density $0$ if and only if
$|S \cap [1, x]| = o(x)$ as $x \to \infty$ in $\mathbb{R}$. -/
theorem hasAsymptoticDensity_zero_iff_posCount_isLittleO {S : Set ℕ} :
    ProbabilityTheory.HasAsymptoticDensity S 0 ↔
      (fun x : ℝ ↦ (posCount S x : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
  rw [hasAsymptoticDensity_iff_tendsto_posCount_div]
  refine (Asymptotics.isLittleO_iff_tendsto fun x hx ↦ ?_).symm
  rw [hx, posCount_of_lt_one zero_lt_one, Nat.cast_zero]

end DensityBridges

/-! ### Part 3: Romanov sumset and Chen's Conjectures -/

section RomanovSumsetAndConjectures

/-- Every element of `romanovSumset A B` is a positive integer ($c \ge 1$), since $2^a \ge 1$. -/
theorem romanovSumset_subset_Ici_one (A B : Set ℕ) : romanovSumset A B ⊆ Set.Ici 1 := by
  intro c hc
  rcases mem_romanovSumset_iff.mp hc with ⟨a, -, b, -, rfl⟩
  exact Set.mem_Ici.mpr (Nat.le_add_right_of_le Nat.one_le_two_pow)

/-- `dingSetC` is contained in the positive integers `[1, ∞)`. -/
theorem dingSetC_subset_Ici_one : dingSetC ⊆ Set.Ici 1 := by
  rw [dingSetC_def]
  exact romanovSumset_subset_Ici_one dingSetA dingSetB

/-- Joint monotonicity of `romanovSumset` in both set arguments. -/
theorem romanovSumset_mono {A₁ A₂ B₁ B₂ : Set ℕ} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    romanovSumset A₁ B₁ ⊆ romanovSumset A₂ B₂ := by
  intro c hc
  rcases mem_romanovSumset_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
  exact mem_romanovSumset_iff.mpr ⟨a, hA ha, b, hB hb, rfl⟩

/-- Left monotonicity of `romanovSumset`. -/
theorem romanovSumset_mono_left {A₁ A₂ : Set ℕ} (hA : A₁ ⊆ A₂) (B : Set ℕ) :
    romanovSumset A₁ B ⊆ romanovSumset A₂ B :=
  romanovSumset_mono hA Subset.rfl

/-- Right monotonicity of `romanovSumset`. -/
theorem romanovSumset_mono_right (A : Set ℕ) {B₁ B₂ : Set ℕ} (hB : B₁ ⊆ B₂) :
    romanovSumset A B₁ ⊆ romanovSumset A B₂ :=
  romanovSumset_mono Subset.rfl hB

/-- Right-distributivity of `romanovSumset` over binary unions. -/
theorem romanovSumset_union_right (A B₁ B₂ : Set ℕ) :
    romanovSumset A (B₁ ∪ B₂) = romanovSumset A B₁ ∪ romanovSumset A B₂ := by
  ext c
  simp only [mem_romanovSumset_iff, Set.mem_union]
  exact ⟨fun ⟨a, ha, b, hb, hc⟩ ↦ hb.elim (fun h ↦ Or.inl ⟨a, ha, b, h, hc⟩)
    (fun h ↦ Or.inr ⟨a, ha, b, h, hc⟩),
    fun h ↦ h.elim (fun ⟨a, ha, b, hb, hc⟩ ↦ ⟨a, ha, b, Or.inl hb, hc⟩)
      (fun ⟨a, ha, b, hb, hc⟩ ↦ ⟨a, ha, b, Or.inr hb, hc⟩)⟩

private lemma posCount_log_mul_mono (A B : Set ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ) ≤
      (posCount A (Real.log y / Real.log 2) : ℝ) * (posCount B y : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log hx hxy) hlog2.le
  exact mul_le_mul (Nat.cast_le.mpr (posCount_mono A hlog))
    (Nat.cast_le.mpr (posCount_mono B hxy)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Equivalence between real-variable eventual growth and natural-number eventual growth for the
product counting condition $A(\log x / \log 2) B(x) > c x$. -/
theorem exists_eventually_lt_posCount_mul_iff_nat (A B : Set ℕ) :
    (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
      c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) ↔
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) <
        (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) * (posCount B (n : ℝ) : ℝ)) := by
  refine ⟨fun ⟨c, hc, hev⟩ ↦ ⟨c, hc, tendsto_natCast_atTop_atTop.eventually hev⟩,
    fun ⟨c, hc, hev⟩ ↦ ⟨c / 2, half_pos hc, ?_⟩⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine Filter.eventually_atTop.mpr ⟨max (N₀ : ℝ) 1, fun x hx ↦ ?_⟩
  have hxN : (N₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  let n : ℕ := ⌊x⌋₊
  have hn1 : 1 ≤ n := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx1)
  have hnN : N₀ ≤ n := (Nat.le_floor_iff hx0).mpr hxN
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hx_le_two_n : x ≤ 2 * (n : ℝ) := by
    have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    linarith
  calc (c / 2) * x ≤ (c / 2) * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hx_le_two_n (half_pos hc).le
    _ = c * (n : ℝ) := by ring
    _ < (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) * (posCount B (n : ℝ) : ℝ) := hN₀ n hnN
    _ ≤ (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ) :=
        posCount_log_mul_mono A B hn_pos hnx

/-- Equivalent formulation of `ChenConjectureA` quantifying the growth bound over sufficiently
large natural numbers $n \in \mathbb{N}$. -/
theorem chenConjectureA_iff_nat :
    ChenConjectureA ↔
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) <
            (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) * (posCount B (n : ℝ) : ℝ)) →
        0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B) := by
  rw [chenConjectureA_iff]
  exact forall₄_congr fun A B _ _ ↦ imp_congr_left (exists_eventually_lt_posCount_mul_iff_nat A B)

/-- Equivalence between real-variable frequent growth ($\exists^\infty x \to \infty$) and existence
of infinitely many positive integers $n$ satisfying $A(\log n / \log 2) B(n) > c n$. -/
theorem exists_frequently_lt_posCount_mul_iff_nat_infinite (A B : Set ℕ) :
    (∃ c > (0 : ℝ), ∃ᶠ x : ℝ in Filter.atTop,
      c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) ↔
    (∃ c > (0 : ℝ),
      {n : ℕ | 0 < n ∧ c * (n : ℝ) <
        (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) *
          (posCount B (n : ℝ) : ℝ)}.Infinite) := by
  constructor
  · rintro ⟨c, hc, hfreq⟩
    refine ⟨c / 2, half_pos hc, Set.infinite_iff_exists_gt.mpr fun N ↦ ?_⟩
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨x, hx, hcx⟩ := hfreq (max (N : ℝ) 1 + 1)
    have hx1 : 1 ≤ x := by linarith [le_max_right (N : ℝ) 1]
    have hxN : (N : ℝ) < x := by linarith [le_max_left (N : ℝ) 1]
    let n : ℕ := ⌈x⌉₊
    have hxn : x ≤ (n : ℝ) := Nat.le_ceil x
    have hn_gt : N < n := Nat.cast_lt.mp (hxN.trans_le hxn)
    have hn_lt_two_x : (n : ℝ) < 2 * x := by
      have hlt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    refine ⟨n, ⟨Nat.zero_lt_of_lt hn_gt, ?_⟩, hn_gt⟩
    calc (c / 2) * (n : ℝ) < (c / 2) * (2 * x) :=
          mul_lt_mul_of_pos_left hn_lt_two_x (half_pos hc)
      _ = c * x := by ring
      _ < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ) := hcx
      _ ≤ (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) * (posCount B (n : ℝ) : ℝ) :=
          posCount_log_mul_mono A B (by linarith) hxn
  · rintro ⟨c, hc, hinf⟩
    refine ⟨c, hc, Filter.frequently_atTop.mpr fun R ↦ ?_⟩
    obtain ⟨n, ⟨_, hcn⟩, hngt⟩ := hinf.exists_gt ⌈max R 0⌉₊
    exact ⟨(n : ℝ), (le_max_left R 0).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hngt.le)), hcn⟩

/-- Equivalent formulation of `ChenConjectureB` via infinitely many positive integers $n$. -/
theorem chenConjectureB_iff_nat_infinite :
    ChenConjectureB ↔
      ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ),
          {n : ℕ | 0 < n ∧ c * (n : ℝ) <
            (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) *
              (posCount B (n : ℝ) : ℝ)}.Infinite) →
        0 < Dynamics.upperNaturalDensity (romanovSumset A B) := by
  rw [chenConjectureB_iff]
  exact forall₄_congr fun A B _ _ ↦
    imp_congr_left (exists_frequently_lt_posCount_mul_iff_nat_infinite A B)

end RomanovSumsetAndConjectures

/-! ### Part 4: Counting decomposition for Ding's sumset -/

section DingDecomposition

/-- Explicit `Set.ncard` formula for $\mathscr{C}(x)$ valid for every $x \in \mathbb{R}$. -/
theorem posCount_dingSetC_eq_ncard (x : ℝ) :
    posCount dingSetC x =
      {c : ℕ | 1 ≤ c ∧ (c : ℝ) ≤ x ∧ ∃ a ∈ dingSetA, ∃ b ∈ dingSetB, c = 2 ^ a + b}.ncard := by
  rw [posCount_eq_ncard_Icc_real]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, dingSetC_def, mem_romanovSumset_iff, Nat.one_le_cast]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Explicit `Set.ncard` formula for $S_1(x)$ valid for every $x \in \mathbb{R}$. -/
theorem dingS1_eq_ncard (x : ℝ) :
    dingS1 x =
      {c : ℕ | 1 ≤ c ∧ (c : ℝ) ≤ x ∧
        ∃ a ∈ dingSetA, ∃ b ∈ dingBlock (dingIndex x), c = 2 ^ a + b}.ncard := by
  rw [dingS1_def, posCount_eq_ncard_Icc_real]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, mem_romanovSumset_iff, Nat.one_le_cast]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Explicit `Set.ncard` formula for $S_2(x)$ valid for every $x \in \mathbb{R}$. -/
theorem dingS2_eq_ncard (x : ℝ) :
    dingS2 x =
      {c : ℕ | 1 ≤ c ∧ (c : ℝ) ≤ x ∧
        ∃ a ∈ dingSetA, ∃ b, (b ∈ dingSetB ∧ b ∉ dingBlock (dingIndex x)) ∧
          c = 2 ^ a + b}.ncard := by
  rw [dingS2_def, posCount_eq_ncard_Icc_real]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, mem_romanovSumset_iff, Set.mem_sdiff, Nat.one_le_cast]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Subadditive decomposition $\mathscr{C}(x) \le S_1(x) + S_2(x)$ valid for all
$x \in \mathbb{R}$. -/
theorem posCount_dingSetC_le_dingS1_add_dingS2 (x : ℝ) :
    posCount dingSetC x ≤ dingS1 x + dingS2 x := by
  have hsubB : dingSetB ⊆ dingBlock (dingIndex x) ∪ (dingSetB \ dingBlock (dingIndex x)) :=
    fun b hb ↦ by
      by_cases h : b ∈ dingBlock (dingIndex x) <;> [exact Or.inl h; exact Or.inr ⟨hb, h⟩]
  have hsubC : dingSetC ⊆
      romanovSumset dingSetA (dingBlock (dingIndex x)) ∪
        romanovSumset dingSetA (dingSetB \ dingBlock (dingIndex x)) := by
    rw [dingSetC_def, ← romanovSumset_union_right]
    exact romanovSumset_mono_right dingSetA hsubB
  rw [dingS1_def, dingS2_def]
  exact (posCount_mono_set hsubC x).trans (posCount_union_le _ _ x)

end DingDecomposition

/-! ### Part 5: Ding's open question on $\limsup_{x \to \infty} \mathscr{C}(x) / \mathscr{B}(x)$ -/

section OpenQuestion

/-- For any nonempty subset $B \subseteq [1, \infty)$, the `ENNReal` ratio `C(x) / B(x)` has upper
limit `⊤` if and only if the real ratio `(C(x) : ℝ) / (B(x) : ℝ)` exceeds every bound $M \in
\mathbb{R}$ frequently as $x \to \infty$. -/
theorem limsup_ennreal_posCount_div_eq_top_iff {B : Set ℕ} (hB : B ⊆ Set.Ici 1)
    (hne : B.Nonempty) :
    Filter.limsup
      (fun x : ℝ ↦
        (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
      Filter.atTop = ⊤ ↔
    ∀ M : ℝ, ∃ᶠ x : ℝ in Filter.atTop,
      M ≤ (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ) := by
  let r : ℝ → ℝ := fun x ↦ (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ)
  let rE : ℝ → ENNReal :=
    fun x ↦ (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal)
  have hev_eq : ∀ᶠ x : ℝ in Filter.atTop, rE x = ENNReal.ofReal (r x) := by
    filter_upwards [eventually_posCount_pos_of_nonempty hB hne] with x hpos
    dsimp only [r, rE]
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hpos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  constructor
  · intro htop M
    let K : ℝ := max M 0 + 1
    have hlt_top : ENNReal.ofReal K < Filter.limsup rE Filter.atTop :=
      htop ▸ ENNReal.ofReal_lt_top
    have hfreq := (Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ bot_le) hlt_top).and_eventually
      hev_eq
    refine hfreq.mono fun x ⟨hlt, heq⟩ ↦ ?_
    rw [heq] at hlt
    have hrx_pos : 0 < r x := by
      by_contra! hle
      rw [ENNReal.ofReal_eq_zero.mpr hle] at hlt; exact not_lt_zero hlt
    have hK_lt : K < r x := (ENNReal.ofReal_lt_ofReal_iff hrx_pos).mp hlt
    have hMK : M ≤ K := by dsimp [K]; linarith [le_max_left M 0]
    exact hMK.trans hK_lt.le
  · intro hforall
    by_contra hne_top
    let L : ENNReal := Filter.limsup rE Filter.atTop
    have hL : L ≠ ⊤ := hne_top
    let M : ℝ := L.toReal + 1
    have hfreqE : ∃ᶠ x : ℝ in Filter.atTop, ENNReal.ofReal M ≤ rE x :=
      ((hforall M).and_eventually hev_eq).mono fun x ⟨hMx, heq⟩ ↦ heq ▸ ENNReal.ofReal_le_ofReal hMx
    have hle_L : ENNReal.ofReal M ≤ L :=
      Filter.le_limsup_of_frequently_le hfreqE (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    rw [← ENNReal.ofReal_toReal hL] at hle_L
    have hM_le : M ≤ L.toReal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_L
    dsimp [M] at hM_le; linarith

/-- Real-ratio unboundedness characterization of `DingOpenQuestion`. -/
theorem dingOpenQuestion_iff_forall_frequently :
    DingOpenQuestion ↔
      ∀ B : Set ℕ, B ⊆ Set.Ici 1 → B.Nonempty →
        ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) →
        ∀ M : ℝ, ∃ᶠ x : ℝ in Filter.atTop,
          M ≤ (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ) := by
  rw [dingOpenQuestion_def]
  refine forall_congr' fun B ↦ imp_congr_right fun hB ↦ imp_congr_right fun hne ↦ ?_
  exact imp_congr_right fun _ ↦ limsup_ennreal_posCount_div_eq_top_iff hB hne

end OpenQuestion

end Papers.arxiv_2205_08511
